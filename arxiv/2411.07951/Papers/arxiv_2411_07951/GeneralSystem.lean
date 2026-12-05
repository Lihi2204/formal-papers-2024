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

public import Papers.arxiv_2411_07951.NonlinearTheory
public import Papers.arxiv_2411_07951.SelfInteractionIntegrals

/-!
# Nonlocal Symmetry Reduction, Separation, and Componentwise Distinctness for `m ≥ 3`

Formalizes the first half of Section `\ref{S.generalcase}` of Fernández–Medina–Pistoia
(*Blowing-up solutions to competitive critical systems in dimension 3*, `arXiv:2411.07951`):
the reduction from the `m`-component system `\eqref{1}` to the 2-component nonlocal system
`\eqref{2222}`, Remark `\ref{R.3}` (including positivity `\eqref{E.problem+}`, inter-polygon bubble
separation `\eqref{E.separation}`, and pairwise distinctness `u_{i,β} ≠ u_{j,β}`), the symmetry
subspace identity `\tilde{X}_k = X_{(m-1)k}`, and uniform separated-bubble cross-integrals
between rotated polygons.

## Main declarations

* `Papers.arxiv_2411_07951.uVec`, `isWeakSysM_of_isWeakNonlocalSys`,
  `isWeakNonlocalSys_of_posPart`, `tildeXk_eq_Xk_mul`:
  nonlocal-to-`m`-component reduction (`\eqref{E.reduction}`, Remark `\ref{R.3}`(i),(v)) and
  symmetry identity `\tilde{X}_k = X_{(m-1)k}` (Remark L1497).
* `xiRot`, `xiRot_sep_ge`, `integral_separated_bubble_rpow_mul_le`,
  `integral_V_rpow_mul_V_rotPoly_rpow_le`, `uVec_ansatz_pairwise_ne`:
  inter-polygon vertex separation (`\eqref{E.separation}`, Remark `\ref{R.3}`(ii)), separated
  bubble cross-integrals, and componentwise distinctness `u_i ≠ u_j`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Section `\ref{S.generalcase}` L1413–1508, `\eqref{E.reduction}`, Remark `\ref{R.3}`,
    `\eqref{E.separation}`, Remark L1497: `uVec`, `isWeakSysM_of_isWeakNonlocalSys`,
    `isWeakNonlocalSys_of_posPart`, `xiRot_sep_ge`, `uVec_ansatz_pairwise_ne`,
    `tildeXk_eq_Xk_mul`, `integral_V_rpow_mul_V_rotPoly_rpow_le`.

## Formalization Notes

None in this module (uses the body indexing `u_{q+1} = u` from L593, L1443, L1476; see
`Errata.lean` and `README.md` (`## Formalization Notes`) for `\ref{T.mainResultIntro}` L515).
-/

public section

noncomputable section

open ContinuousLinearMap EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Real Set
open TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Fractional Polygon Rotations, `\tilde{X}_k = X_{(m-1)k}`, and Nonlocal Reduction -/

private lemma fact_dual_gs : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
  ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩

private lemma embVal_d1p0Comp_gs (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : DotH1) :
    embVal (Sobolev.d1p0CompLinearIsometryEquiv T u) =ᵐ[volume] fun x ↦ embVal u (T x) := by
  simpa only [embVal_def, emb6_def] using
    Sobolev.sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae (n := 3) (by omega) T u

private lemma d1p0Comp_comp_gs (T₁ T₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : DotH1) :
    Sobolev.d1p0CompLinearIsometryEquiv T₁ (Sobolev.d1p0CompLinearIsometryEquiv T₂ u) =
      Sobolev.d1p0CompLinearIsometryEquiv (T₁.trans T₂) u := by
  apply eq_of_embVal_ae_eq
  filter_upwards [embVal_d1p0Comp_gs T₁ (Sobolev.d1p0CompLinearIsometryEquiv T₂ u),
    T₁.measurePreserving.quasiMeasurePreserving.ae_eq_comp (embVal_d1p0Comp_gs T₂ u),
    embVal_d1p0Comp_gs (T₁.trans T₂) u] with x hx1 hx2 hx3
  simp only [Function.comp_apply, LinearIsometryEquiv.trans_apply] at hx2 hx3
  rw [hx1, hx2, hx3]

private lemma d1p0Comp_refl_gs (u : DotH1) :
    Sobolev.d1p0CompLinearIsometryEquiv
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) u = u := by
  apply eq_of_embVal_ae_eq
  filter_upwards [embVal_d1p0Comp_gs
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) u] with x hx
  simpa only [LinearIsometryEquiv.coe_refl, id_eq] using hx

private lemma d1p0Comp_eq_self_iff_embVal_ae
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (u : DotH1) :
    Sobolev.d1p0CompLinearIsometryEquiv T u = u ↔
      (fun x ↦ embVal u (T x)) =ᵐ[volume] embVal u := by
  constructor
  · intro h
    refine (embVal_d1p0Comp_gs T u).symm.trans ?_
    rw [h]
  · intro h
    exact eq_of_embVal_ae_eq ((embVal_d1p0Comp_gs T u).trans h)

private lemma d1p0Comp_symm_gs (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : DotH1) :
    (Sobolev.d1p0CompLinearIsometryEquiv T).symm u =
      Sobolev.d1p0CompLinearIsometryEquiv T.symm u := by
  apply (Sobolev.d1p0CompLinearIsometryEquiv T).injective
  rw [LinearIsometryEquiv.apply_symm_apply, d1p0Comp_comp_gs]
  have htr : T.trans T.symm = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
    ext x; simp
  rw [htr, d1p0Comp_refl_gs]

/-- Fast `LinearMap` addition rule for `DotH1 ≃ₗᵢ[ℝ] DotH1` avoiding instance unfolding. -/
theorem lie_d1p0_map_add (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (x y : DotH1) :
    L (x + y) = L x + L y :=
  map_add L.toLinearMap x y

/-- Fast `LinearMap` subtraction rule for `DotH1 ≃ₗᵢ[ℝ] DotH1` avoiding instance unfolding. -/
theorem lie_d1p0_map_sub (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (x y : DotH1) :
    L (x - y) = L x - L y :=
  map_sub L.toLinearMap x y

/-- Fast `LinearMap` scalar-multiplication rule for `DotH1 ≃ₗᵢ[ℝ] DotH1`. -/
theorem lie_d1p0_map_smul (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (c : ℝ) (x : DotH1) :
    L (c • x) = c • L x :=
  map_smul L.toLinearMap c x

private lemma ae_nonneg_of_eq_rieszInv_gs {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume) {a : DotH1}
    (heq : ∀ w : DotH1, ⟪a, w⟫_ℝ = ∫ x, f x * embVal w x)
    (hzero : ∀ x, embVal a x ≤ 0 → f x = 0) :
    ∀ᵐ x ∂volume, 0 ≤ embVal a x := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) := fact_dual_gs
  have hemb : (TauCeti.D1p0.sobolevEmbeddingL inv_sobolevConjugate_three a :
      EuclideanSpace ℝ (Fin 3) → ℝ) = embVal a := by
    rw [embVal_def, emb6_def]
  have hsign : ∀ᵐ x ∂volume, 0 ≤ (hf.toLp f : EuclideanSpace ℝ (Fin 3) → ℝ) x *
      max (-(TauCeti.D1p0.sobolevEmbeddingL inv_sobolevConjugate_three a :
        EuclideanSpace ℝ (Fin 3) → ℝ) x) 0 := by
    rw [hemb]
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    rcases le_or_gt (embVal a x) 0 with hle | hgt
    · rw [hzero x hle, zero_mul]
    · rw [max_eq_right (by linarith : -embVal a x ≤ 0), mul_zero]
  have h0 := Sobolev.ae_nonneg_of_eq_rieszInverseLaplacian_of_mul_negPart_nonneg (n := 3)
    (by omega) (by rw [← rieszInv_def]; exact (eq_rieszInv_toLp_iff hf).mpr heq) hsign
  rwa [hemb] at h0

/-- Shorthand for precomposition by `\mathscr{R}_{r,k}` (`r : Fin (m - 1)`) on `\dot{H}^1(ℝ³)`. -/
def rotPolyOp (m k : ℕ) (r : Fin (m - 1)) : DotH1 ≃ₗᵢ[ℝ] DotH1 :=
  Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r)

/-- Unfolding lemma for `rotPolyOp`. -/
theorem rotPolyOp_def (m k : ℕ) (r : Fin (m - 1)) :
    rotPolyOp m k r = Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) := by rfl

@[simp]
theorem rotPolyOp_zero {m k : ℕ} [NeZero (m - 1)] (u : DotH1) :
    rotPolyOp m k 0 u = u := by
  rw [rotPolyOp, rotPoly_zero, d1p0Comp_refl_gs]

/-- Addition law `(rotPoly q k r) ∘ (rotPoly q k i) = rotPoly q k (r + i)` on `2π/k`-invariant
elements of `\dot{H}^1(ℝ³)`. -/
theorem d1p0Comp_rotPoly_add {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) {v : DotH1}
    (hv : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ))) v = v)
    (r i : Fin q) :
    Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k i)
      (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v) =
      Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k (r + i)) v := by
  have _ := hk
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply eq_of_embVal_ae_eq
  have hv_ae : (fun y ↦ embVal v (rot (2 * Real.pi / (k : ℝ)) y)) =ᵐ[volume] embVal v :=
    (d1p0Comp_eq_self_iff_embVal_ae _ v).mp hv
  have h_lhs : embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k i)
      (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v)) =ᵐ[volume]
      fun x ↦ embVal v (rotPoly q k r (rotPoly q k i x)) := by
    filter_upwards [embVal_d1p0Comp_gs (rotPoly q k i)
        (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v),
      (rotPoly q k i).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (embVal_d1p0Comp_gs (rotPoly q k r) v)] with x hx1 hx2
    simp only [Function.comp_apply] at hx2
    exact hx1.trans hx2
  have h_mid : (fun x ↦ embVal v (rotPoly q k r (rotPoly q k i x))) =ᵐ[volume]
      fun x ↦ embVal v (rotPoly q k (r + i) x) := by
    rcases lt_or_ge ((r : ℕ) + (i : ℕ)) q with hlt | hge
    · have hval : ((r + i : Fin q) : ℕ) = (r : ℕ) + (i : ℕ) := by
        rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
      refine ae_of_all _ fun x ↦ ?_
      dsimp only
      rw [rotPoly_def, rotPoly_def, rotPoly_def, rot_add]
      have hang : ((r : ℕ) : ℝ) / q * (2 * Real.pi / k) +
          ((i : ℕ) : ℝ) / q * (2 * Real.pi / k) =
          (((r + i : Fin q) : ℕ) : ℝ) / q * (2 * Real.pi / k) := by
        rw [hval, Nat.cast_add]; ring
      rw [hang]
    · have hlt2 : (r : ℕ) + (i : ℕ) - q < q := by omega
      have hval : ((r + i : Fin q) : ℕ) = (r : ℕ) + (i : ℕ) - q := by
        rw [Fin.val_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      have h_shift := (rotPoly q k (r + i)).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        hv_ae
      filter_upwards [h_shift] with x hx
      simp only [Function.comp_apply] at hx
      rw [← hx, rotPoly_def, rotPoly_def, rotPoly_def, rot_add, rot_add]
      have hang : ((r : ℕ) : ℝ) / q * (2 * Real.pi / k) +
          ((i : ℕ) : ℝ) / q * (2 * Real.pi / k) =
          2 * Real.pi / k + (((r + i : Fin q) : ℕ) : ℝ) / q * (2 * Real.pi / k) := by
        rw [hval, Nat.cast_sub hge, Nat.cast_add]
        field_simp [hq_ne]; ring
      rw [hang]
  exact h_lhs.trans (h_mid.trans (embVal_d1p0Comp_gs (rotPoly q k (r + i)) v).symm)

/-- Remark L1497 (`arXiv:2411.07951`): for `m ≥ 3` and `k ≥ 1`, `\tilde{X}_k` coincides with
`X_{(m-1)k}` as a submodule of `\dot{H}^1(ℝ³)`. -/
theorem tildeXk_eq_Xk_mul {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) :
    tildeXk m k = Xk ((m - 1) * k) := by
  let q := m - 1
  have hq : 2 ≤ q := by omega
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine le_antisymm (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
  · rw [mem_tildeXk_iff] at hφ
    rcases hφ with ⟨hφ_X, hrot⟩
    obtain ⟨h1, h2, _, hK⟩ := mem_Xk_iff.mp hφ_X
    rw [mem_Xk_iff]
    refine ⟨h1, h2, ?_, hK⟩
    have hr1 := (d1p0Comp_eq_self_iff_embVal_ae _ φ).mp (hrot ⟨1, by omega⟩)
    rw [d1p0Comp_eq_self_iff_embVal_ae]
    have hang : 2 * Real.pi / (((q * k : ℕ) : ℝ)) =
        (((⟨1, by omega⟩ : Fin q) : ℕ) : ℝ) / q * (2 * Real.pi / k) := by
      dsimp; rw [Nat.cast_mul]; field_simp [hq_ne, hk_ne]; norm_num
    refine hr1.mono fun x hx ↦ ?_
    dsimp only at hx ⊢
    rwa [hang, ← rotPoly_def]
  · obtain ⟨h1, h2, hrot_qk, hK⟩ := mem_Xk_iff.mp hφ
    have hrot_ae := (d1p0Comp_eq_self_iff_embVal_ae _ φ).mp hrot_qk
    have h_iter : ∀ n : ℕ,
        (fun x ↦ embVal φ (rot ((n : ℝ) * (2 * Real.pi / (((q * k : ℕ) : ℝ)))) x)) =ᵐ[volume]
          embVal φ := by
      intro n
      induction n with
      | zero =>
        exact ae_of_all _ fun x ↦ by simp [rot_zero]
      | succ n ih =>
        have h_step := (rot ((n : ℝ) * (2 * Real.pi / (((q * k : ℕ) : ℝ))))
          ).measurePreserving.quasiMeasurePreserving.ae_eq_comp hrot_ae
        filter_upwards [h_step, ih] with x hx1 hx2
        simp only [Function.comp_apply] at hx1
        have hang : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi / ((q * k : ℕ) : ℝ)) =
            2 * Real.pi / ((q * k : ℕ) : ℝ) +
              (n : ℝ) * (2 * Real.pi / ((q * k : ℕ) : ℝ)) := by push_cast; ring
        rw [hang, ← rot_add]
        exact hx1.trans hx2
    rw [mem_tildeXk_iff, mem_Xk_iff]
    refine ⟨⟨h1, h2, ?_, hK⟩, fun r ↦ ?_⟩
    · rw [d1p0Comp_eq_self_iff_embVal_ae]
      have hang : 2 * Real.pi / (k : ℝ) =
          (q : ℝ) * (2 * Real.pi / (((q * k : ℕ) : ℝ))) := by
        rw [Nat.cast_mul]; field_simp [hq_ne, hk_ne]
      exact (h_iter q).mono fun x hx ↦ by dsimp only at hx ⊢; rwa [hang]
    · rw [d1p0Comp_eq_self_iff_embVal_ae]
      have hang : ((r : ℕ) : ℝ) / q * (2 * Real.pi / k) =
          ((r : ℕ) : ℝ) * (2 * Real.pi / (((q * k : ℕ) : ℝ))) := by
        rw [Nat.cast_mul]; field_simp [hq_ne, hk_ne]
      exact (h_iter (r : ℕ)).mono fun x hx ↦ by dsimp only at hx ⊢; rwa [rotPoly_def, hang]

/-- `m`-component vector `(u_1, ..., u_m)` associated to `(u, v)` (`\eqref{E.sim}`–L1443 &
Remark `\ref{R.3}`(i), L1476): `u_i(x) = v(\mathscr{R}_{i,k} x)` for `0 ≤ i < m - 1`, and
`u_{m - 1} = u`. -/
def uVec (m k : ℕ) (u v : DotH1) (i : Fin m) : DotH1 :=
  if hi : (i : ℕ) < m - 1 then
    Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k ⟨(i : ℕ), hi⟩) v
  else u

/-- Unfolding lemma for `uVec` on polygon components `i < m - 1`. -/
theorem uVec_of_lt {m k : ℕ} (u v : DotH1) {i : Fin m} (hi : (i : ℕ) < m - 1) :
    uVec m k u v i =
      Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k ⟨(i : ℕ), hi⟩) v := by
  rw [uVec, dite_eq_left hi]

/-- Unfolding lemma for `uVec` on the last component `i = m - 1`. -/
theorem uVec_last {m k : ℕ} (hm : 1 ≤ m) (u v : DotH1) :
    uVec m k u v ⟨m - 1, by omega⟩ = u := by
  rw [uVec, dite_eq_right (by dsimp; omega)]

private lemma sum_couplingMatrix_polygon_eq {m : ℕ} (hm : 3 ≤ m) (α β : ℝ)
    (F : Fin m → ℝ) {i : Fin m} (hi : (i : ℕ) < m - 1) (val_u : ℝ)
    (hlast : F ⟨m - 1, by omega⟩ = val_u)
    (G : Fin (m - 1) → ℝ)
    (hshift : ∀ r : Fin (m - 1),
      G r = F ⟨((r + ⟨(i : ℕ), hi⟩ : Fin (m - 1)) : ℕ),
        (r + ⟨(i : ℕ), hi⟩).isLt.trans_le (by omega)⟩) :
    F i ^ 5 + β * val_u ^ 3 * F i ^ 2 +
      α * F i ^ 2 *
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0), G r ^ 3 =
      ∑ j : Fin m, couplingMatrix m α β i j * F i ^ 2 * F j ^ 3 := by
  classical
  let q := m - 1
  let _ : NeZero q := ⟨by omega⟩
  let i' : Fin q := ⟨(i : ℕ), hi⟩
  have h_sum_m : (∑ j : Fin m, couplingMatrix m α β i j * F i ^ 2 * F j ^ 3) =
      couplingMatrix m α β i ⟨q, by omega⟩ * F i ^ 2 * val_u ^ 3 +
        ∑ j' : Fin q, couplingMatrix m α β i ⟨(j' : ℕ), j'.isLt.trans_le (by omega)⟩ *
          F i ^ 2 * F ⟨(j' : ℕ), j'.isLt.trans_le (by omega)⟩ ^ 3 := by
    have h_split : (∑ j : Fin m, couplingMatrix m α β i j * F i ^ 2 * F j ^ 3) =
        couplingMatrix m α β i ⟨q, by omega⟩ * F i ^ 2 * F ⟨q, by omega⟩ ^ 3 +
          ∑ j ∈ Finset.univ.erase (⟨q, by omega⟩ : Fin m),
            couplingMatrix m α β i j * F i ^ 2 * F j ^ 3 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    rw [h_split, hlast]
    congr 1
    symm
    refine Finset.sum_bij
      (fun (j' : Fin q) _ ↦ (⟨(j' : ℕ), j'.isLt.trans_le (by omega)⟩ : Fin m))
      (fun j' _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
        have := Fin.mk.inj h; omega, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ by
        have hj_ne : (j : ℕ) ≠ q := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        exact ⟨⟨(j : ℕ), by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have h_cm_last : couplingMatrix m α β i ⟨q, by omega⟩ = β := by
    rw [couplingMatrix_def,
      ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
      ite_eq_left (Or.inr (by dsimp; omega))]
  have h_sum_q : (∑ j' : Fin q,
        couplingMatrix m α β i ⟨(j' : ℕ), j'.isLt.trans_le (by omega)⟩ *
          F i ^ 2 * F ⟨(j' : ℕ), j'.isLt.trans_le (by omega)⟩ ^ 3) =
      F i ^ 5 + α * F i ^ 2 *
        ∑ j' ∈ Finset.univ.erase i', F ⟨(j' : ℕ), j'.isLt.trans_le (by omega)⟩ ^ 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i')]
    have h_ii : (⟨(i' : ℕ), i'.isLt.trans_le (by omega)⟩ : Fin m) = i := Fin.ext rfl
    have h_diag : couplingMatrix m α β i i * F i ^ 2 * F i ^ 3 = F i ^ 5 := by
      rw [couplingMatrix_def, ite_eq_left rfl]; ring
    rw [h_ii, h_diag, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hj'_ne : j' ≠ i' := (Finset.mem_erase.mp hj').1
    have h_ij_ne : i ≠ ⟨(j' : ℕ), j'.isLt.trans_le (by omega)⟩ := fun h ↦
      hj'_ne (Fin.ext (congrArg Fin.val h).symm)
    have h_cm : couplingMatrix m α β i ⟨(j' : ℕ), j'.isLt.trans_le (by omega)⟩ = α := by
      rw [couplingMatrix_def, ite_eq_right h_ij_ne, ite_eq_right (by
        rintro (h | h)
        · omega
        · have := j'.isLt; dsimp at h; omega)]
    rw [h_cm]
  have h_bij_r : (∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ (r : ℕ) ≠ 0), G r ^ 3) =
      ∑ j' ∈ Finset.univ.erase i', F ⟨(j' : ℕ), j'.isLt.trans_le (by omega)⟩ ^ 3 := by
    refine Finset.sum_bij (fun r _ ↦ r + i') ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
      (fun r _ ↦ by rw [hshift r])
    · intro r hr
      have hr0 : r ≠ 0 := fun h ↦ (Finset.mem_filter.mp hr).2 (by simp [h])
      exact Finset.mem_erase.mpr ⟨fun h ↦ hr0 (add_eq_right.mp h), Finset.mem_univ _⟩
    · intro j' hj'
      have hj'_ne : j' ≠ i' := (Finset.mem_erase.mp hj').1
      refine ⟨j' - i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hj'_ne ?_⟩,
        sub_add_cancel j' i'⟩
      exact sub_eq_zero.mp (Fin.ext h)
  rw [h_sum_m, h_cm_last, h_sum_q, h_bij_r]; ring

private lemma sum_couplingMatrix_last_eq {m : ℕ} (hm : 3 ≤ m) (α β : ℝ)
    (F : Fin m → ℝ) (val_u : ℝ) (hlast : F ⟨m - 1, by omega⟩ = val_u)
    (G : Fin (m - 1) → ℝ)
    (hpoly : ∀ r : Fin (m - 1), F ⟨(r : ℕ), r.isLt.trans_le (by omega)⟩ = G r) :
    val_u ^ 5 + β * val_u ^ 2 * (∑ r : Fin (m - 1), G r ^ 3) =
      ∑ j : Fin m, couplingMatrix m α β ⟨m - 1, by omega⟩ j * val_u ^ 2 * F j ^ 3 := by
  classical
  let q := m - 1
  have h_split : (∑ j : Fin m, couplingMatrix m α β ⟨q, by omega⟩ j * val_u ^ 2 * F j ^ 3) =
      couplingMatrix m α β ⟨q, by omega⟩ ⟨q, by omega⟩ * val_u ^ 2 * F ⟨q, by omega⟩ ^ 3 +
        ∑ r : Fin q,
          couplingMatrix m α β ⟨q, by omega⟩ ⟨(r : ℕ), r.isLt.trans_le (by omega)⟩ *
            val_u ^ 2 * F ⟨(r : ℕ), r.isLt.trans_le (by omega)⟩ ^ 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨q, by omega⟩ : Fin m))]
    congr 1
    symm
    refine Finset.sum_bij (fun (r : Fin q) _ ↦ (⟨(r : ℕ), r.isLt.trans_le (by omega)⟩ : Fin m))
      (fun r _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by have := Fin.mk.inj h; omega, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ by
        have hj_ne : (j : ℕ) ≠ q := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        exact ⟨⟨(j : ℕ), by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h_split, hlast]
  have h_qq : couplingMatrix m α β ⟨q, by omega⟩ ⟨q, by omega⟩ = 1 := by
    rw [couplingMatrix_def, ite_eq_left rfl]
  rw [h_qq, Finset.mul_sum]
  have h_each : ∀ r : Fin q,
      couplingMatrix m α β ⟨q, by omega⟩ ⟨(r : ℕ), r.isLt.trans_le (by omega)⟩ *
          val_u ^ 2 * F ⟨(r : ℕ), r.isLt.trans_le (by omega)⟩ ^ 3 =
        β * val_u ^ 2 * G r ^ 3 := fun r ↦ by
    have h_ne : (⟨q, by omega⟩ : Fin m) ≠ ⟨(r : ℕ), r.isLt.trans_le (by omega)⟩ := fun h ↦ by
      have := Fin.mk.inj h; omega
    have h_cm :
        couplingMatrix m α β ⟨q, by omega⟩ ⟨(r : ℕ), r.isLt.trans_le (by omega)⟩ = β := by
      rw [couplingMatrix_def, ite_eq_right h_ne, ite_eq_left (Or.inl (by dsimp; omega))]
    rw [h_cm, hpoly r]
  simp_rw [h_each]; ring

/-- Nonlocal reduction (`\eqref{E.reduction}` L1447 & Remark `\ref{R.3}`(i) L1472–1478): if
`(u, v)` solves the 2-component nonlocal system `\eqref{2222}` and satisfies `\eqref{E.sim}`, then
`uVec m k u v` solves the `m`-component system `\eqref{1}` with `couplingMatrix m α β`. -/
theorem isWeakSysM_of_isWeakNonlocalSys {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) {α β : ℝ}
    {u v : DotH1} (hsys : IsWeakNonlocalSys m k α β u v)
    (hu_sym : ∀ r : Fin (m - 1),
      Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) u = u)
    (hv_sym : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ))) v = v) :
    IsWeakSysM (couplingMatrix m α β) (uVec m k u v) := by
  classical
  let q := m - 1
  have hq : 2 ≤ q := by omega
  let _ : NeZero (m - 1) := ⟨by omega⟩
  let _ : NeZero q := ⟨by omega⟩
  rw [isWeakNonlocalSys_def] at hsys
  obtain ⟨hu_nn, hu_ne, hv_nn, hv_ne, hu_eq, hv_eq⟩ := hsys
  rw [isWeakSysM_def]
  intro i
  by_cases hi : (i : ℕ) < q
  · let i' : Fin q := ⟨(i : ℕ), hi⟩
    let Ri := rotPoly q k i'
    let Li : DotH1 ≃ₗᵢ[ℝ] DotH1 := Sobolev.d1p0CompLinearIsometryEquiv Ri
    have hui : uVec m k u v i = Li v := uVec_of_lt u v hi
    have hui_nn : ∀ᵐ x ∂volume, 0 ≤ embVal (uVec m k u v i) x := by
      rw [hui]
      filter_upwards [embVal_d1p0Comp_gs Ri v,
        Ri.measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (hv_nn.mono fun x hx ↦ max_eq_left hx)] with x hx1 hx2
      simp only [Function.comp_apply] at hx2
      rw [hx1, ← hx2]
      exact le_max_right _ _
    have hui_ne : uVec m k u v i ≠ 0 := by
      rw [hui]; intro h0; exact hv_ne (Li.map_eq_zero_iff.mp h0)
    refine ⟨hui_nn, hui_ne, fun w ↦ ?_⟩
    have h_inner : ⟪uVec m k u v i, w⟫_ℝ = ⟪v, Li.symm w⟫_ℝ := by
      rw [hui, ← Li.inner_map_map v (Li.symm w), Li.apply_symm_apply]
    rw [h_inner, hv_eq (Li.symm w)]
    have h_mp := (Ri.measurePreserving.integral_comp Ri.toHomeomorph.measurableEmbedding
      (fun y ↦ (embVal v y ^ 5 + β * embVal u y ^ 3 * embVal v y ^ 2 +
        α * embVal v y ^ 2 *
          ∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ (r : ℕ) ≠ 0),
            embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v) y ^ 3) *
        embVal (Li.symm w) y)).symm
    rw [h_mp]
    have hw_ae : (fun x ↦ embVal (Li.symm w) (Ri x)) =ᵐ[volume] embVal w := by
      have hsymm : Li.symm w = Sobolev.d1p0CompLinearIsometryEquiv Ri.symm w :=
        d1p0Comp_symm_gs Ri w
      rw [hsymm]
      filter_upwards [Ri.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (embVal_d1p0Comp_gs Ri.symm w)] with x hx
      simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at hx
      exact hx
    have hu_ae : (fun x ↦ embVal u (Ri x)) =ᵐ[volume] embVal u := by
      have h1 := embVal_d1p0Comp_gs Ri u
      rw [hu_sym i'] at h1
      exact h1.symm
    have hv_ae : (fun x ↦ embVal v (Ri x)) =ᵐ[volume] embVal (uVec m k u v i) := by
      rw [hui]; exact (embVal_d1p0Comp_gs Ri v).symm
    have hvr_ae : ∀ r : Fin q,
        (fun x ↦ embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v) (Ri x)) =ᵐ[volume]
          embVal (uVec m k u v ⟨((r + i' : Fin q) : ℕ), (r + i').isLt.trans_le (by omega)⟩) :=
      fun r ↦ by
        have h_add := d1p0Comp_rotPoly_add hq hk hv_sym r i'
        have h_emb := (embVal_d1p0Comp_gs Ri
          (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v)).symm
        rw [h_add] at h_emb
        have h_uvec : uVec m k u v ⟨((r + i' : Fin q) : ℕ), (r + i').isLt.trans_le (by omega)⟩ =
            Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k (r + i')) v :=
          uVec_of_lt (m := m) (k := k) u v (by dsimp; exact (r + i').isLt)
        rwa [h_uvec]
    have hall_vr : ∀ᵐ x ∂volume, ∀ r : Fin q,
        embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v) (Ri x) =
          embVal (uVec m k u v ⟨((r + i' : Fin q) : ℕ), (r + i').isLt.trans_le (by omega)⟩) x :=
      ae_all_iff.mpr hvr_ae
    have h_last : uVec m k u v ⟨q, by omega⟩ = u := uVec_last (by omega) u v
    refine integral_congr_ae ?_
    filter_upwards [hw_ae, hu_ae, hv_ae, hall_vr] with x hwx hux hvx hvrx
    change ((embVal v (Ri x) ^ 5 + β * embVal u (Ri x) ^ 3 * embVal v (Ri x) ^ 2 +
        α * embVal v (Ri x) ^ 2 *
          ∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ (r : ℕ) ≠ 0),
            embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v) (Ri x) ^ 3) *
        embVal (Li.symm w) (Ri x)) = _
    rw [hwx, hux, hvx]
    congr 1
    exact sum_couplingMatrix_polygon_eq hm α β (fun j ↦ embVal (uVec m k u v j) x) hi
      (embVal u x) (congrArg (fun z ↦ embVal z x) h_last)
      (fun r ↦ embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v) (Ri x)) hvrx
  · have hi_eq : i = ⟨q, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
    rw [hi_eq]
    have hu_last : uVec m k u v ⟨q, by omega⟩ = u := uVec_last (by omega) u v
    rw [hu_last]
    refine ⟨hu_nn, hu_ne, fun w ↦ ?_⟩
    rw [hu_eq w]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    exact sum_couplingMatrix_last_eq hm α β (fun j ↦ embVal (uVec m k u v j) x) (embVal u x)
      (congrArg (fun z ↦ embVal z x) hu_last)
      (fun r ↦ embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) v) x)
      (fun r ↦ congrArg (fun z ↦ embVal z x) (uVec_of_lt (m := m) (k := k) u v r.isLt))

private lemma memLp_nonlocal_rhs_u (m k : ℕ) (β : ℝ) (u v : DotH1) :
    MemLp (fun x ↦ max (embVal u x) 0 ^ 5 + β * max (embVal u x) 0 ^ 2 *
      ∑ r : Fin (m - 1),
        max (embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3)
      (Sobolev.sobolevDualExp 3) volume := by
  have hu6 := memLp_posPart_six (memLp_embVal u)
  have hvr6 (r : Fin (m - 1)) :=
    memLp_posPart_six (memLp_embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v))
  have h1 := memLp_dual_of_five_memLp_six hu6 hu6 hu6 hu6 hu6
  have h2 := memLp_finset_sum_fn Finset.univ fun r _ ↦
    (memLp_dual_of_five_memLp_six hu6 hu6 (hvr6 r) (hvr6 r) (hvr6 r)).const_mul β
  exact (h1.add h2).ae_eq (ae_of_all _ fun x ↦ by
    dsimp only [Pi.add_apply]
    rw [Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma memLp_nonlocal_rhs_v (m k : ℕ) (α β : ℝ) (u v : DotH1) :
    MemLp (fun x ↦ max (embVal v x) 0 ^ 5 + β * max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 2 +
      α * max (embVal v x) 0 ^ 2 *
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          max (embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3)
      (Sobolev.sobolevDualExp 3) volume := by
  have hu6 := memLp_posPart_six (memLp_embVal u)
  have hv6 := memLp_posPart_six (memLp_embVal v)
  have hvr6 (r : Fin (m - 1)) :=
    memLp_posPart_six (memLp_embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v))
  have h1 := memLp_comb5_of_memLp_six 1 β hv6 hu6
  have h2 := memLp_finset_sum_fn
    (Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0)) fun r _ ↦
      (memLp_dual_of_five_memLp_six hv6 hv6 (hvr6 r) (hvr6 r) (hvr6 r)).const_mul α
  exact (h1.add h2).ae_eq (ae_of_all _ fun x ↦ by
    dsimp only [Pi.add_apply]
    rw [Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma zero_rhs_u_gs (β h S : ℝ) (hh : h = 0) :
    h ^ 5 + β * h ^ 2 * S = 0 := by rw [hh]; ring

private lemma zero_rhs_v_gs (α β h a S : ℝ) (hh : h = 0) :
    h ^ 5 + β * a ^ 3 * h ^ 2 + α * h ^ 2 * S = 0 := by rw [hh]; ring

private lemma pos_rhs_u_gs (β u₀ w₀ : ℝ) {u_max S₁ S₂ : ℝ}
    (hu : u_max = u₀) (hS : S₁ = S₂) :
    (u_max ^ 5 + β * u_max ^ 2 * S₁) * w₀ = (u₀ ^ 5 + β * u₀ ^ 2 * S₂) * w₀ := by
  rw [hu, hS]

private lemma pos_rhs_v_gs (α β u₀ v₀ w₀ : ℝ) {u_max v_max S₁ S₂ : ℝ}
    (hu : u_max = u₀) (hv : v_max = v₀) (hS : S₁ = S₂) :
    (v_max ^ 5 + β * u_max ^ 3 * v_max ^ 2 + α * v_max ^ 2 * S₁) * w₀ =
      (v₀ ^ 5 + β * u₀ ^ 3 * v₀ ^ 2 + α * v₀ ^ 2 * S₂) * w₀ := by
  rw [hu, hv, hS]

/-- Remark `\ref{R.3}`(v) (`arXiv:2411.07951`, L1482–1489): any nontrivial weak solution `(u, v)`
(`u ≠ 0`, `v ≠ 0`) of the truncated nonlocal system `\eqref{E.problem+}` is nonnegative and solves
`\eqref{2222}`. -/
theorem isWeakNonlocalSys_of_posPart {m k : ℕ} {α β : ℝ} {u v : DotH1}
    (h : IsWeakNonlocalSysPosPart m k α β u v) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    IsWeakNonlocalSys m k α β u v := by
  rw [isWeakNonlocalSysPosPart_def] at h
  rw [isWeakNonlocalSys_def]
  have hunn : ∀ᵐ x ∂volume, 0 ≤ embVal u x :=
    ae_nonneg_of_eq_rieszInv_gs (memLp_nonlocal_rhs_u m k β u v) h.1
      (fun _ hle ↦ zero_rhs_u_gs β _ _ (max_eq_right hle))
  have hvnn : ∀ᵐ x ∂volume, 0 ≤ embVal v x :=
    ae_nonneg_of_eq_rieszInv_gs (memLp_nonlocal_rhs_v m k α β u v) h.2
      (fun _ hle ↦ zero_rhs_v_gs α β _ _ _ (max_eq_right hle))
  have hvr_nn : ∀ᵐ x ∂volume, ∀ r : Fin (m - 1),
      0 ≤ embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x := by
    refine ae_all_iff.mpr fun r ↦ ?_
    let R := rotPoly (m - 1) k r
    filter_upwards [embVal_d1p0Comp_gs R v,
      R.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (hvnn.mono fun x hx ↦ max_eq_left hx)] with x hx1 hx2
    simp only [Function.comp_apply] at hx2
    rw [hx1, ← hx2]; exact le_max_right _ _
  refine ⟨hunn, hu0, hvnn, hv0, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [h.1 w]
    refine integral_congr_ae ?_
    filter_upwards [hunn, hvr_nn] with x hux hvrx
    exact pos_rhs_u_gs β _ _ (max_eq_left hux)
      (Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 3) (max_eq_left (hvrx r)))
  · rw [h.2 w]
    refine integral_congr_ae ?_
    filter_upwards [hunn, hvnn, hvr_nn] with x hux hvx hvrx
    exact pos_rhs_v_gs α β _ _ _ (max_eq_left hux) (max_eq_left hvx)
      (Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 3) (max_eq_left (hvrx r)))

/-! ### 2. Inter-Polygon Separation (`\eqref{E.separation}`), Cross-Integrals, and Distinctness -/

/-- Rotated polygon centers `\xi_{r,t,j} = \mathscr{R}_{r,k}^{-1} \xi_{t,j}` (L1527) such that
`U_{t,j}(\mathscr{R}_{r,k} x) = bubble (t δ_β) (xiRot m k t β r j) x`. -/
def xiRot (m k : ℕ) (t β : ℝ) (r : Fin (m - 1)) (j : Fin k) : EuclideanSpace ℝ (Fin 3) :=
  (rotPoly (m - 1) k r).symm (xi k t β j)

/-- Pointwise identity `Utj k t β j (rotPoly (m - 1) k r x) =
bubble (t * deltaBeta β) (xiRot m k t β r j) x`. -/
theorem Utj_rotPoly_eq {m k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (r : Fin (m - 1)) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    Utj k t β j (rotPoly (m - 1) k r x) =
      bubble (t * deltaBeta β) (xiRot m k t β r j) x := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  rw [Utj_def, bubble_eq_sqrt_div htd, bubble_eq_sqrt_div htd, xiRot,
    show ‖rotPoly (m - 1) k r x - xi k t β j‖ = ‖x - (rotPoly (m - 1) k r).symm (xi k t β j)‖ by
      rw [← (rotPoly (m - 1) k r).norm_map (x - (rotPoly (m - 1) k r).symm (xi k t β j)),
        map_sub, LinearIsometryEquiv.apply_symm_apply]]

private lemma xiRot_eq_xi_mul {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) (t β : ℝ)
    (r : Fin (m - 1)) (j : Fin k) :
    ∃ idx : Fin ((m - 1) * k),
      (idx : ℕ) = ((m - 1) * (j : ℕ) + ((m - 1) * k - (r : ℕ))) % ((m - 1) * k) ∧
      xiRot m k t β r j = xi ((m - 1) * k) t β idx := by
  let q := m - 1
  have hq : 2 ≤ q := by omega
  have hqk_pos : 0 < q * k := Nat.mul_pos (by omega) hk
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let N_raw : ℕ := q * (j : ℕ) + (q * k - (r : ℕ))
  let idx : Fin (q * k) := ⟨N_raw % (q * k), Nat.mod_lt _ hqk_pos⟩
  refine ⟨idx, rfl, ?_⟩
  have hr_le : (r : ℕ) ≤ q * k := le_trans r.isLt.le (Nat.le_mul_of_pos_right q hk)
  let θ₁ := -(((r : ℕ) : ℝ) / q * (2 * Real.pi / k))
  let θ₂ := 2 * Real.pi * (j : ℕ) / k
  let Q_div : ℕ := N_raw / (q * k)
  let m_int : ℤ := (Q_div : ℤ) - 1
  have hθ_sum : θ₁ + θ₂ =
      2 * Real.pi * ((idx : ℕ) : ℝ) / ((q * k : ℕ) : ℝ) +
        (m_int : ℝ) * (2 * Real.pi) := by
    have hdiv : N_raw = q * k * Q_div + (idx : ℕ) := (Nat.div_add_mod N_raw (q * k)).symm
    have hN_cast : (N_raw : ℝ) = (q : ℝ) * (k : ℝ) * (Q_div : ℝ) + ((idx : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have hN_def : (N_raw : ℝ) = (q : ℝ) * (j : ℕ) + ((q : ℝ) * (k : ℝ) - (r : ℕ)) := by
      dsimp only [N_raw]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr_le, Nat.cast_mul]
    have hm_cast : (m_int : ℝ) = (Q_div : ℝ) - 1 := by dsimp only [m_int]; push_cast; rfl
    have h_lhs_eq : θ₁ + θ₂ = (2 * Real.pi / ((q : ℝ) * k)) * ((q : ℝ) * j - r) := by
      dsimp only [θ₁, θ₂]; field_simp [hq_ne, hk_ne]; ring
    have h_rhs_eq : 2 * Real.pi * ((idx : ℕ) : ℝ) / ((q * k : ℕ) : ℝ) +
        (m_int : ℝ) * (2 * Real.pi) =
        (2 * Real.pi / ((q : ℝ) * k)) * ((idx : ℕ) + (q : ℝ) * k * ((Q_div : ℝ) - 1)) := by
      rw [Nat.cast_mul, hm_cast]; field_simp [hq_ne, hk_ne]
    rw [h_lhs_eq, h_rhs_eq]
    congr 1
    have h_eq := hN_def.symm.trans hN_cast
    linear_combination h_eq
  have hcos : Real.cos (θ₁ + θ₂) = Real.cos (2 * Real.pi * (idx : ℕ) / ((q * k : ℕ) : ℝ)) := by
    rw [hθ_sum, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (θ₁ + θ₂) = Real.sin (2 * Real.pi * (idx : ℕ) / ((q * k : ℕ) : ℝ)) := by
    rw [hθ_sum, Real.sin_add_int_mul_two_pi]
  rw [xiRot, rotPoly_def, rot_symm]
  ext c; fin_cases c <;> dsimp
  · simp only [rot_apply_zero, xi_apply_zero, xi_apply_one]
    change Real.cos θ₁ * (_ * Real.cos θ₂) - Real.sin θ₁ * (_ * Real.sin θ₂) = _
    rw [show Real.cos θ₁ * (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.cos θ₂) -
          Real.sin θ₁ * (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.sin θ₂) =
        Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) *
          (Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂) by ring,
      ← Real.cos_add, hcos]
  · simp only [rot_apply_one, xi_apply_zero, xi_apply_one]
    change Real.sin θ₁ * (_ * Real.cos θ₂) + Real.cos θ₁ * (_ * Real.sin θ₂) = _
    rw [show Real.sin θ₁ * (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.cos θ₂) +
          Real.cos θ₁ * (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.sin θ₂) =
        Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) *
          (Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂) by ring,
      ← Real.sin_add, hsin]
  · simp

/-- `\eqref{E.separation}` & Remark `\ref{R.3}`(ii) (`arXiv:2411.07951`, L1479–1480, L1690):
for `m ≥ 3`, `k ≥ 2`, and `|t δ_β| ≤ 1 / 2`, distinct rotated polygon centers `(r, j) ≠ (s, i)`
satisfy `2 √3 / ((m - 1) k) ≤ ‖ξ_{r,t,j} - ξ_{s,t,i}‖` (in particular, there are no concentric
bubbles and minimum distance is of order `((m - 1) k)⁻¹`). -/
theorem xiRot_sep_ge {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) {t β : ℝ}
    (htδ : |t * deltaBeta β| ≤ 1 / 2) {r s : Fin (m - 1)} {j i : Fin k}
    (hne : (r, j) ≠ (s, i)) :
    2 * Real.sqrt 3 / (((m - 1) * k : ℕ) : ℝ) ≤
      ‖xiRot m k t β r j - xiRot m k t β s i‖ := by
  let q := m - 1
  have hq : 2 ≤ q := by omega
  obtain ⟨idx₁, hval₁, heq₁⟩ := xiRot_eq_xi_mul hm (by omega) t β r j
  obtain ⟨idx₂, hval₂, heq₂⟩ := xiRot_eq_xi_mul hm (by omega) t β s i
  rw [heq₁, heq₂]
  refine xi_dist_ge_two_sqrt_three_div htδ fun h_idx ↦ hne ?_
  have hmod : (q * (j : ℕ) + (q * k - (r : ℕ))) % (q * k) =
      (q * (i : ℕ) + (q * k - (s : ℕ))) % (q * k) := by
    rw [← hval₁, ← hval₂, h_idx]
  have hmod_q : (q * (j : ℕ) + (q * k - (r : ℕ))) % q =
      (q * (i : ℕ) + (q * k - (s : ℕ))) % q := by
    have h1 := Nat.mod_mod_of_dvd (q * (j : ℕ) + (q * k - (r : ℕ))) (dvd_mul_right q k)
    have h2 := Nat.mod_mod_of_dvd (q * (i : ℕ) + (q * k - (s : ℕ))) (dvd_mul_right q k)
    rw [← h1, ← h2, hmod]
  have hr_mod : (q * (j : ℕ) + (q * k - (r : ℕ))) % q = (q - (r : ℕ)) % q := by
    have hr_le_q : (r : ℕ) ≤ q := r.isLt.le
    have hr_le_qk : (r : ℕ) ≤ q * k := hr_le_q.trans (Nat.le_mul_of_pos_right q (by omega))
    have hsplit : q * (j : ℕ) + (q * k - (r : ℕ)) =
        q * ((j : ℕ) + (k - 1)) + (q - (r : ℕ)) := by
      zify [hr_le_q, hr_le_qk, (by omega : 1 ≤ k)]; ring
    rw [hsplit, Nat.mul_add_mod]
  have hs_mod : (q * (i : ℕ) + (q * k - (s : ℕ))) % q = (q - (s : ℕ)) % q := by
    have hs_le_q : (s : ℕ) ≤ q := s.isLt.le
    have hs_le_qk : (s : ℕ) ≤ q * k := hs_le_q.trans (Nat.le_mul_of_pos_right q (by omega))
    have hsplit : q * (i : ℕ) + (q * k - (s : ℕ)) =
        q * ((i : ℕ) + (k - 1)) + (q - (s : ℕ)) := by
      zify [hs_le_q, hs_le_qk, (by omega : 1 ≤ k)]; ring
    rw [hsplit, Nat.mul_add_mod]
  rw [hr_mod, hs_mod] at hmod_q
  have hrs_eq : r = s := by
    by_cases hr0 : (r : ℕ) = 0
    · by_cases hs0 : (s : ℕ) = 0
      · exact Fin.ext (hr0.trans hs0.symm)
      · rw [hr0, Nat.sub_zero, Nat.mod_self,
          Nat.mod_eq_of_lt (by have := s.isLt; omega)] at hmod_q
        have := s.isLt; omega
    · by_cases hs0 : (s : ℕ) = 0
      · rw [hs0, Nat.sub_zero, Nat.mod_self,
          Nat.mod_eq_of_lt (by have := r.isLt; omega)] at hmod_q
        have := r.isLt; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_q
        have := r.isLt; have := s.isLt
        exact Fin.ext (by omega)
  subst hrs_eq
  have hji_eq : j = i := by
    by_cases hr0 : (r : ℕ) = 0
    · rw [hr0, Nat.sub_zero, add_comm (q * (j : ℕ)), add_comm (q * (i : ℕ)),
        Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left j.isLt (by omega)),
        Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left i.isLt (by omega))] at hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) hmod)
    · have h_eval : ∀ l : Fin k,
          (q * (l : ℕ) + (q * k - (r : ℕ))) % (q * k) =
            if (l : ℕ) = 0 then q * k - (r : ℕ) else q * (l : ℕ) - (r : ℕ) := fun l ↦ by
        have hr_lt_q : (r : ℕ) < q := r.isLt
        have hql_lt : q * (l : ℕ) < q * k := Nat.mul_lt_mul_of_pos_left l.isLt (by omega)
        split_ifs with hl0
        · rw [hl0, mul_zero, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        · have hq_le_ql : q ≤ q * (l : ℕ) :=
            Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hl0)
          have hge : q * k ≤ q * (l : ℕ) + (q * k - (r : ℕ)) := by omega
          have hsub : q * (l : ℕ) + (q * k - (r : ℕ)) - q * k = q * (l : ℕ) - (r : ℕ) := by omega
          rw [Nat.mod_eq_sub_mod hge, hsub, Nat.mod_eq_of_lt (by omega)]
      rw [h_eval j, h_eval i] at hmod
      have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr0
      have hr_lt_q : (r : ℕ) < q := r.isLt
      have hqj_lt : q * (j : ℕ) < q * k := Nat.mul_lt_mul_of_pos_left j.isLt (by omega)
      have hqi_lt : q * (i : ℕ) < q * k := Nat.mul_lt_mul_of_pos_left i.isLt (by omega)
      split_ifs at hmod with hj0 hi0 hi0
      · exact Fin.ext (hj0.trans hi0.symm)
      · have hqi_ge : q ≤ q * (i : ℕ) := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hi0)
        omega
      · have hqj_ge : q ≤ q * (j : ℕ) := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hj0)
        omega
      · have hqj_ge : q ≤ q * (j : ℕ) := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hj0)
        have hqi_ge : q ≤ q * (i : ℕ) := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hi0)
        have hmul : q * (j : ℕ) = q * (i : ℕ) := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) hmul)
  exact Prod.ext rfl hji_eq

private lemma rpow_le_one_add_pow_six {u p : ℝ} (hu : 0 ≤ u) (hp0 : 0 ≤ p) (hp6 : p ≤ 6) :
    u ^ p ≤ 1 + u ^ (6 : ℝ) := by
  rcases le_or_gt u 1 with hle | hgt
  · exact (Real.rpow_le_one hu hle hp0).trans (by linarith [Real.rpow_nonneg hu 6])
  · exact (Real.rpow_le_rpow_of_exponent_le hgt.le hp6).trans (by linarith)

private lemma finset_sum_rpow_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hp : 0 < p) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, f i ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hp.ne']
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f hne
    have hsum_le : ∑ i ∈ s, f i ≤ (s.card : ℝ) * f i₀ := by
      calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, f i₀ := Finset.sum_le_sum fun i hi ↦ hmax i hi
        _ = (s.card : ℝ) * f i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (∑ i ∈ s, f i) ^ p
        ≤ ((s.card : ℝ) * f i₀) ^ p :=
          Real.rpow_le_rpow (Finset.sum_nonneg hf) hsum_le hp.le
      _ = (s.card : ℝ) ^ p * f i₀ ^ p := Real.mul_rpow (Nat.cast_nonneg _) (hf i₀ hi₀)
      _ ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, f i ^ p :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (hf i hi) p) hi₀)
            (Real.rpow_nonneg (Nat.cast_nonneg _) p)

/-- Cross-integral bound for any pair of separated 3D bubbles with `p + q = 6`:
`∫_{ℝ³} bubble ε ξ₁ x ^ p * bubble ε ξ₂ x ^ q dx ≤ C(r₀) (ε^{p/2} + ε^{q/2})`. -/
theorem integral_separated_bubble_rpow_mul_le {r₀ p q : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hp0 : 0 ≤ p) (hp6 : p ≤ 6) (hq0 : 0 ≤ q) (hq6 : q ≤ 6) (hpq : p + q = 6) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ r₀ → ∀ {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3)},
      ‖ξ₁‖ ≤ 1 → ‖ξ₂‖ ≤ 1 → 2 * r₀ ≤ ‖ξ₁ - ξ₂‖ →
      Integrable (fun x ↦ bubble ε ξ₁ x ^ p * bubble ε ξ₂ x ^ q) volume ∧
        ∫ x, bubble ε ξ₁ x ^ p * bubble ε ξ₂ x ^ q ≤ C * (ε ^ (p / 2) + ε ^ (q / 2)) := by
  have hi3 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖x‖ ^ 2) ^ (-3 : ℝ)) volume := by
    have h := TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 0) (q := 2) (τ := 3)
      (by omega) two_pos (by norm_num) (by norm_num)
    simpa only [Real.rpow_zero, one_mul, Real.rpow_two] using h
  let I3 : ℝ := ∫ x : EuclideanSpace ℝ (Fin 3), (1 + ‖x‖ ^ 2) ^ (-3 : ℝ)
  have hI3_nn : 0 ≤ I3 := integral_nonneg fun _ ↦ by positivity
  let M_b : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) +
    ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ (6 : ℝ)
  have hMb_pos : 0 < M_b := by
    dsimp only [M_b]
    have h1 : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := ENNReal.toReal_nonneg
    have h2 : 0 < ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ (6 : ℝ) := by
      rw [integral_U_pow_six_eq_norm_sq]
      have hS := TauCeti.sharpSobolevConst_pos
        (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
      rw [← integral_U_pow_six_eq_norm_sq, integral_U_pow_six]
      exact Real.rpow_pos_of_pos hS _
    linarith
  let A₀ : ℝ := max ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀) 1
  have hA₀_ge1 : 1 ≤ A₀ := le_max_right _ _
  let K_ball : ℝ := A₀ ^ (6 : ℝ) * M_b
  let K_out : ℝ := (4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀) ^ 6 * I3
  refine ⟨K_ball + K_out + 1, by dsimp only [K_ball, K_out]; positivity,
    fun {ε} hε hε_le {ξ₁ ξ₂} hξ₁ hξ₂ hsep ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε_le.trans hr₀1
  have h_out_bound : ∀ {ξ x : EuclideanSpace ℝ (Fin 3)}, ‖ξ‖ ≤ 1 → r₀ ≤ ‖x - ξ‖ →
      bubble ε ξ x ≤ (4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀) * Real.sqrt ε *
        (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := fun {ξ x} hξ hx_ge ↦ by
    have h_cmp : r₀ / 4 * Real.sqrt (1 + ‖x‖ ^ 2) ≤ ‖x - ξ‖ := by
      by_cases hx2 : ‖x‖ ≤ 2
      · have hs4 : Real.sqrt (1 + ‖x‖ ^ 2) ≤ 4 := by
          rw [show (4 : ℝ) = Real.sqrt 16 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])
        calc r₀ / 4 * Real.sqrt (1 + ‖x‖ ^ 2) ≤ r₀ / 4 * 4 := by gcongr
          _ = r₀ := by ring
          _ ≤ ‖x - ξ‖ := hx_ge
      · push Not at hx2
        have htr : ‖x‖ ≤ ‖x - ξ‖ + ‖ξ‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x - ξ) ξ
        have hs2x : Real.sqrt (1 + ‖x‖ ^ 2) ≤ 2 * ‖x‖ := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖x‖)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        calc r₀ / 4 * Real.sqrt (1 + ‖x‖ ^ 2)
            ≤ 1 / 4 * (2 * ‖x‖) := mul_le_mul (by linarith) hs2x (by positivity) (by norm_num)
          _ = ‖x‖ / 2 := by ring
          _ ≤ ‖x - ξ‖ := by linarith
    have h_sq : (r₀ / 4) ^ 2 * (1 + ‖x‖ ^ 2) ≤ ε ^ 2 + ‖x - ξ‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) h_cmp 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith [sq_nonneg ε]
    have h_rpow := Real.rpow_le_rpow_of_nonpos (by positivity) h_sq
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (r₀ / 4) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_div] at h_rpow
    rw [bubble_eq_sqrt_div hε]
    calc (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ε * (ε ^ 2 + ‖x - ξ‖ ^ 2) ^ (-(1 / 2 : ℝ))
        ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ε * ((4 / r₀) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h_rpow (by positivity)
      _ = (4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀) * Real.sqrt ε *
            (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by ring
  let ind₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (ball ξ₁ r₀).indicator fun x ↦ 1 + bubble ε ξ₁ x ^ (6 : ℝ)
  let ind₂ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (ball ξ₂ r₀).indicator fun x ↦ 1 + bubble ε ξ₂ x ^ (6 : ℝ)
  have h_b6_int : ∀ ξ : EuclideanSpace ℝ (Fin 3),
      Integrable (fun x ↦ bubble ε ξ x ^ (6 : ℝ)) volume ∧
        ∫ x, bubble ε ξ x ^ (6 : ℝ) = ∫ y, U y ^ (6 : ℝ) := fun ξ ↦ by
    have hm := memLp_bubble hε ξ
    have hi : Integrable (fun x ↦ bubble ε ξ x ^ (6 : ℝ)) volume :=
      (integrable_six_L6 hm hm hm hm hm hm).congr
        (ae_of_all _ fun x ↦ by
          dsimp only
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring)
    refine ⟨hi, ?_⟩
    have hpt : ∀ x, bubble ε ξ x ^ (6 : ℝ) = ε ^ (-3 : ℝ) * U (ε⁻¹ • (x - ξ)) ^ (6 : ℝ) :=
      fun x ↦ by
      rw [bubble_def, Real.mul_rpow (by positivity) (U_nonneg _), ← Real.rpow_mul hε.le]; norm_num
    simp_rw [hpt, integral_const_mul, TauCeti.integral_comp_inv_smul_sub hε ξ
      (fun y ↦ U y ^ (6 : ℝ)), ← mul_assoc, ← Real.rpow_add hε]
    norm_num
  have h_ind_int : ∀ ξ : EuclideanSpace ℝ (Fin 3),
      Integrable ((ball ξ r₀).indicator fun x ↦ 1 + bubble ε ξ x ^ (6 : ℝ)) volume ∧
        ∫ x, (ball ξ r₀).indicator (fun x ↦ 1 + bubble ε ξ x ^ (6 : ℝ)) x ≤ M_b := fun ξ ↦ by
    have hc_on : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) (ball ξ r₀) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hb_on := (h_b6_int ξ).1.integrableOn (s := ball ξ r₀)
    have h_int := (integrable_indicator_iff measurableSet_ball).mpr (hc_on.add hb_on)
    refine ⟨h_int, ?_⟩
    rw [integral_indicator measurableSet_ball, integral_add hc_on hb_on, setIntegral_const,
      smul_eq_mul, mul_one]
    have hvol : volume.real (ball ξ r₀) ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      have htr : ball ξ r₀ = (fun y ↦ y + -ξ) ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) r₀ := by
        ext y; simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
      rw [Measure.real, Measure.real, htr, measure_preimage_add_right]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hr₀1))
    have hb_le : (∫ x in ball ξ r₀, bubble ε ξ x ^ (6 : ℝ)) ≤ ∫ y, U y ^ (6 : ℝ) :=
      (setIntegral_le_integral (h_b6_int ξ).1
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (bubble_nonneg hε.le _ _) _)).trans
        (h_b6_int ξ).2.le
    dsimp only [M_b]; linarith
  let dom : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    (A₀ ^ (6 : ℝ) * ε ^ (q / 2)) * ind₁ x +
      (A₀ ^ (6 : ℝ) * ε ^ (p / 2)) * ind₂ x +
      ((4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀) ^ 6 * ε ^ 3) * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ)
  have h_dom_int : Integrable dom volume :=
    (((h_ind_int ξ₁).1.const_mul _).add ((h_ind_int ξ₂).1.const_mul _)).add (hi3.const_mul _)
  have h_pt : ∀ x, bubble ε ξ₁ x ^ p * bubble ε ξ₂ x ^ q ≤ dom x := fun x ↦ by
    have hd1_nn : 0 ≤ (A₀ ^ (6 : ℝ) * ε ^ (q / 2)) * ind₁ x :=
      mul_nonneg (by positivity) (indicator_nonneg (fun y _ ↦
        add_nonneg zero_le_one (Real.rpow_nonneg (bubble_nonneg hε.le ξ₁ y) 6)) x)
    have hd2_nn : 0 ≤ (A₀ ^ (6 : ℝ) * ε ^ (p / 2)) * ind₂ x :=
      mul_nonneg (by positivity) (indicator_nonneg (fun y _ ↦
        add_nonneg zero_le_one (Real.rpow_nonneg (bubble_nonneg hε.le ξ₂ y) 6)) x)
    have hd3_nn : 0 ≤ ((4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀) ^ 6 * ε ^ 3) *
        (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) := by positivity
    by_cases hx1 : x ∈ ball ξ₁ r₀
    · have hx2_ge : r₀ ≤ ‖x - ξ₂‖ := by
        have hx1_lt : ‖x - ξ₁‖ < r₀ := by simpa only [Metric.mem_ball, dist_eq_norm] using hx1
        have htr : ‖ξ₁ - ξ₂‖ ≤ ‖ξ₁ - x‖ + ‖x - ξ₂‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (ξ₁ - x) (x - ξ₂)
        rw [norm_sub_rev ξ₁ x] at htr; linarith
      have hb2 : bubble ε ξ₂ x ≤ A₀ * ε ^ (1 / 2 : ℝ) := by
        rw [bubble_eq_sqrt_div hε, Real.sqrt_eq_rpow]
        have h_den : (ε ^ 2 + ‖x - ξ₂‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ r₀⁻¹ := by
          have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr₀)
            (show r₀ ^ 2 ≤ ε ^ 2 + ‖x - ξ₂‖ ^ 2 by nlinarith [sq_nonneg ε])
            (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          rwa [← Real.rpow_natCast r₀ 2, ← Real.rpow_mul hr₀.le,
            show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h1
        calc (3 : ℝ) ^ (1 / 4 : ℝ) * ε ^ (1 / 2 : ℝ) * (ε ^ 2 + ‖x - ξ₂‖ ^ 2) ^ (-(1 / 2 : ℝ))
            ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * ε ^ (1 / 2 : ℝ) * r₀⁻¹ :=
              mul_le_mul_of_nonneg_left h_den (by positivity)
          _ = ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀) * ε ^ (1 / 2 : ℝ) := by ring
          _ ≤ A₀ * ε ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hb2_q : bubble ε ξ₂ x ^ q ≤ A₀ ^ (6 : ℝ) * ε ^ (q / 2) := by
        calc bubble ε ξ₂ x ^ q
            ≤ (A₀ * ε ^ (1 / 2 : ℝ)) ^ q := Real.rpow_le_rpow (bubble_nonneg hε.le _ _) hb2 hq0
          _ = A₀ ^ q * ε ^ (q / 2) := by
              rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hε.le]
              congr 2; ring
          _ ≤ A₀ ^ (6 : ℝ) * ε ^ (q / 2) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hA₀_ge1 hq6)
                (by positivity)
      have hb1_p : bubble ε ξ₁ x ^ p ≤ ind₁ x := by
        dsimp only [ind₁]; rw [indicator_of_mem hx1]
        exact rpow_le_one_add_pow_six (bubble_nonneg hε.le _ _) hp0 hp6
      have h_main : bubble ε ξ₁ x ^ p * bubble ε ξ₂ x ^ q ≤
          (A₀ ^ (6 : ℝ) * ε ^ (q / 2)) * ind₁ x := by
        rw [mul_comm (A₀ ^ (6 : ℝ) * ε ^ (q / 2))]
        exact mul_le_mul hb1_p hb2_q (Real.rpow_nonneg (bubble_nonneg hε.le _ _) _)
          (indicator_nonneg (fun y _ ↦
            add_nonneg zero_le_one (Real.rpow_nonneg (bubble_nonneg hε.le ξ₁ y) 6)) x)
      dsimp only [dom]; linarith
    · by_cases hx2 : x ∈ ball ξ₂ r₀
      · have hx1_ge : r₀ ≤ ‖x - ξ₁‖ := by
          simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hx1
        have hb1 : bubble ε ξ₁ x ≤ A₀ * ε ^ (1 / 2 : ℝ) := by
          rw [bubble_eq_sqrt_div hε, Real.sqrt_eq_rpow]
          have h_den : (ε ^ 2 + ‖x - ξ₁‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ r₀⁻¹ := by
            have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr₀)
              (show r₀ ^ 2 ≤ ε ^ 2 + ‖x - ξ₁‖ ^ 2 by nlinarith [sq_nonneg ε])
              (by norm_num : -(1 / 2 : ℝ) ≤ 0)
            rwa [← Real.rpow_natCast r₀ 2, ← Real.rpow_mul hr₀.le,
              show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h1
          calc (3 : ℝ) ^ (1 / 4 : ℝ) * ε ^ (1 / 2 : ℝ) * (ε ^ 2 + ‖x - ξ₁‖ ^ 2) ^ (-(1 / 2 : ℝ))
              ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * ε ^ (1 / 2 : ℝ) * r₀⁻¹ :=
                mul_le_mul_of_nonneg_left h_den (by positivity)
            _ = ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀) * ε ^ (1 / 2 : ℝ) := by ring
            _ ≤ A₀ * ε ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have hb1_p : bubble ε ξ₁ x ^ p ≤ A₀ ^ (6 : ℝ) * ε ^ (p / 2) := by
          calc bubble ε ξ₁ x ^ p
              ≤ (A₀ * ε ^ (1 / 2 : ℝ)) ^ p := Real.rpow_le_rpow (bubble_nonneg hε.le _ _) hb1 hp0
            _ = A₀ ^ p * ε ^ (p / 2) := by
                rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hε.le]
                congr 2; ring
            _ ≤ A₀ ^ (6 : ℝ) * ε ^ (p / 2) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hA₀_ge1 hp6)
                  (by positivity)
        have hb2_q : bubble ε ξ₂ x ^ q ≤ ind₂ x := by
          dsimp only [ind₂]; rw [indicator_of_mem hx2]
          exact rpow_le_one_add_pow_six (bubble_nonneg hε.le _ _) hq0 hq6
        have h_main : bubble ε ξ₁ x ^ p * bubble ε ξ₂ x ^ q ≤
            (A₀ ^ (6 : ℝ) * ε ^ (p / 2)) * ind₂ x :=
          mul_le_mul hb1_p hb2_q (Real.rpow_nonneg (bubble_nonneg hε.le _ _) _) (by positivity)
        dsimp only [dom]; linarith
      · have hx1_ge : r₀ ≤ ‖x - ξ₁‖ := by
          simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hx1
        have hx2_ge : r₀ ≤ ‖x - ξ₂‖ := by
          simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hx2
        let C_o := 4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀
        have ho1 := Real.rpow_le_rpow (bubble_nonneg hε.le _ _) (h_out_bound hξ₁ hx1_ge) hp0
        have ho2 := Real.rpow_le_rpow (bubble_nonneg hε.le _ _) (h_out_bound hξ₂ hx2_ge) hq0
        have h_prod : ((C_o * Real.sqrt ε) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ p *
            ((C_o * Real.sqrt ε) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ q =
            (C_o ^ 6 * ε ^ 3) * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) := by
          rw [← Real.rpow_add (by dsimp only [C_o]; positivity), hpq,
            Real.mul_rpow (by dsimp only [C_o]; positivity) (by positivity),
            Real.mul_rpow (by dsimp only [C_o]; positivity) (Real.sqrt_nonneg ε),
            Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le,
            ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖x‖ ^ 2),
            show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        have h_main := (mul_le_mul ho1 ho2 (Real.rpow_nonneg (bubble_nonneg hε.le _ _) _)
          (by positivity)).trans_eq h_prod
        dsimp only [dom, C_o] at h_main ⊢
        linarith
  have hmeas_b (ξ : EuclideanSpace ℝ (Fin 3)) : Measurable (bubble ε ξ) := by
    have : bubble ε ξ = fun x ↦ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ε *
        (ε ^ 2 + ‖x - ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) := funext (bubble_eq_sqrt_div hε ξ)
    rw [this]
    exact measurable_const.mul
      ((measurable_const.add ((continuous_id.sub continuous_const).measurable.norm.pow_const 2)
        ).pow_const _)
  have hint_prod : Integrable (fun x ↦ bubble ε ξ₁ x ^ p * bubble ε ξ₂ x ^ q) volume :=
    h_dom_int.mono'
      (((hmeas_b ξ₁).pow_const p).mul ((hmeas_b ξ₂).pow_const q)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bubble_nonneg hε.le _ _) _)
          (Real.rpow_nonneg (bubble_nonneg hε.le _ _) _))]
        exact h_pt x)
  refine ⟨hint_prod, ?_⟩
  have h_int_le : (∫ x, bubble ε ξ₁ x ^ p * bubble ε ξ₂ x ^ q) ≤ ∫ x, dom x :=
    integral_mono hint_prod h_dom_int h_pt
  refine h_int_le.trans ?_
  dsimp only [dom]
  have hd12 : Integrable
      (fun x ↦ (A₀ ^ (6 : ℝ) * ε ^ (q / 2)) * ind₁ x + (A₀ ^ (6 : ℝ) * ε ^ (p / 2)) * ind₂ x)
      volume := ((h_ind_int ξ₁).1.const_mul _).add ((h_ind_int ξ₂).1.const_mul _)
  rw [integral_add hd12 (hi3.const_mul _),
    integral_add ((h_ind_int ξ₁).1.const_mul _) ((h_ind_int ξ₂).1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hi1 := (h_ind_int ξ₁).2
  have hi2 := (h_ind_int ξ₂).2
  have hε3_le : ε ^ 3 ≤ ε ^ (p / 2) + ε ^ (q / 2) := by
    rcases le_or_gt p 3 with hp3 | hp3
    · have h1 : ε ^ (3 : ℝ) ≤ ε ^ (p / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      linarith [Real.rpow_nonneg hε.le (q / 2)]
    · have hq3 : q ≤ 3 := by linarith
      have h1 : ε ^ (3 : ℝ) ≤ ε ^ (q / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      linarith [Real.rpow_nonneg hε.le (p / 2)]
  have h1 := mul_le_mul_of_nonneg_left hi1 (by positivity : 0 ≤ A₀ ^ (6 : ℝ) * ε ^ (q / 2))
  have h2 := mul_le_mul_of_nonneg_left hi2 (by positivity : 0 ≤ A₀ ^ (6 : ℝ) * ε ^ (p / 2))
  have h3 : (4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀) ^ 6 * ε ^ 3 * I3 ≤
      K_out * (ε ^ (p / 2) + ε ^ (q / 2)) := by
    dsimp only [K_out]
    calc (4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀) ^ 6 * ε ^ 3 * I3
        = ((4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀) ^ 6 * I3) * ε ^ 3 := by ring
      _ ≤ ((4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀) ^ 6 * I3) * (ε ^ (p / 2) + ε ^ (q / 2)) :=
          mul_le_mul_of_nonneg_left hε3_le (by positivity)
  have h_nn : 0 ≤ ε ^ (p / 2) + ε ^ (q / 2) := by positivity
  dsimp only [K_ball]
  linarith

/-- Cross-integral bound between `V k t β` and `V k t β ∘ rotPoly (m - 1) k r` (`r ≠ 0`) on
`[a, b]` for any `p, q > 0` with `p + q = 6`. -/
theorem integral_V_rpow_mul_V_rotPoly_rpow_le {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k)
    {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 6) (ha : 0 < a) (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ r : Fin (m - 1), (r : ℕ) ≠ 0 →
        ∫ x, V k t β x ^ p * V k t β (rotPoly (m - 1) k r x) ^ q ≤
          C * (deltaBeta β ^ (p / 2) + deltaBeta β ^ (q / 2)) := by
  have hb : 0 < b := ha.trans hab
  let r₀ : ℝ := Real.sqrt 3 / (((m - 1) * k : ℕ) : ℝ)
  have hr₀_pos : 0 < r₀ := by
    have : 0 < (m - 1) * k := Nat.mul_pos (by omega) (by omega)
    dsimp only [r₀]; positivity
  have hr₀1 : r₀ ≤ 1 := by
    dsimp only [r₀]
    have h4 : (4 : ℝ) ≤ ((m - 1) * k : ℕ) := by
      exact_mod_cast Nat.mul_le_mul (by omega : 2 ≤ m - 1) hk
    have hs3 : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨C_sep, hCsep, h_sep⟩ := integral_separated_bubble_rpow_mul_le hr₀_pos hr₀1
    hp.le (by linarith) hq.le (by linarith) hpq
  obtain ⟨B_δ, hB_δ⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (min r₀ (1 / 2) / b) (by positivity))
  let β₀ : ℝ := min B_δ (-Real.sqrt 2 - 1)
  have hβ₀_lt : β₀ < -Real.sqrt 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let M_b : ℝ := max (b ^ (p / 2)) (b ^ (q / 2))
  have hMb : 0 < M_b := lt_max_of_lt_left (Real.rpow_pos_of_pos hb _)
  let K_tot : ℝ := (k : ℝ) ^ p * (k : ℝ) ^ q * (k : ℝ) ^ 2 * C_sep * M_b
  refine ⟨β₀, hβ₀_lt, K_tot + 1, by dsimp only [K_tot]; positivity,
    fun {β} hβ_le {t} ht r hr_ne ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ₀_lt
  have hδ := deltaBeta_pos hβ
  have ht0 : 0 < t := ha.trans_le ht.1
  let ε := t * deltaBeta β
  have hε : 0 < ε := mul_pos ht0 hδ
  have hδ_lt : deltaBeta β < min r₀ (1 / 2) / b := by
    have h0 := hB_δ β (hβ_le.trans (min_le_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδ] at h0
  have hbδ : b * deltaBeta β ≤ min r₀ (1 / 2) := (lt_div_iff₀' hb).mp hδ_lt |>.le
  have hε_r₀ : ε ≤ r₀ :=
    ((mul_le_mul_of_nonneg_right ht.2 hδ.le).trans hbδ).trans (min_le_left _ _)
  have htδ_half : |t * deltaBeta β| ≤ 1 / 2 := by
    rw [abs_of_pos hε]
    exact ((mul_le_mul_of_nonneg_right ht.2 hδ.le).trans hbδ).trans (min_le_right _ _)
  have hsq1 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) htδ_half 2
    rw [sq_abs, mul_pow] at this; linarith
  let _ : NeZero (m - 1) := ⟨by omega⟩
  have h_pair : ∀ i j : Fin k,
      Integrable (fun x ↦ bubble ε (xiRot m k t β 0 i) x ^ p *
        bubble ε (xiRot m k t β r j) x ^ q) volume ∧
      ∫ x, bubble ε (xiRot m k t β 0 i) x ^ p * bubble ε (xiRot m k t β r j) x ^ q ≤
        C_sep * M_b * (deltaBeta β ^ (p / 2) + deltaBeta β ^ (q / 2)) := fun i j ↦ by
    have hne_pair : ((0 : Fin (m - 1)), i) ≠ (r, j) := fun h ↦
      hr_ne (congrArg (Fin.val ∘ Prod.fst) h).symm
    have h_dist : 2 * r₀ ≤ ‖xiRot m k t β 0 i - xiRot m k t β r j‖ := by
      have hd := xiRot_sep_ge hm hk htδ_half hne_pair
      dsimp only [r₀]
      rw [← mul_div_assoc]
      exact hd
    have hξ_norm : ∀ s : Fin (m - 1), ∀ l : Fin k, ‖xiRot m k t β s l‖ ≤ 1 := fun s l ↦ by
      rw [xiRot, LinearIsometryEquiv.norm_map, ← Real.sqrt_sq (norm_nonneg _), norm_sq_xi hsq1 l]
      exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (t * deltaBeta β)])
    obtain ⟨hint_ij, hbd_ij⟩ := h_sep hε hε_r₀ (hξ_norm 0 i) (hξ_norm r j) h_dist
    refine ⟨hint_ij, hbd_ij.trans ?_⟩
    have hε_le_b : ε ≤ b * deltaBeta β := mul_le_mul_of_nonneg_right ht.2 hδ.le
    have hp_le : ε ^ (p / 2) ≤ M_b * deltaBeta β ^ (p / 2) := by
      calc ε ^ (p / 2) ≤ (b * deltaBeta β) ^ (p / 2) :=
            Real.rpow_le_rpow hε.le hε_le_b (by positivity)
        _ = b ^ (p / 2) * deltaBeta β ^ (p / 2) := Real.mul_rpow hb.le hδ.le
        _ ≤ M_b * deltaBeta β ^ (p / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hq_le : ε ^ (q / 2) ≤ M_b * deltaBeta β ^ (q / 2) := by
      calc ε ^ (q / 2) ≤ (b * deltaBeta β) ^ (q / 2) :=
            Real.rpow_le_rpow hε.le hε_le_b (by positivity)
        _ = b ^ (q / 2) * deltaBeta β ^ (q / 2) := Real.mul_rpow hb.le hδ.le
        _ ≤ M_b * deltaBeta β ^ (q / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc C_sep * (ε ^ (p / 2) + ε ^ (q / 2))
        ≤ C_sep * (M_b * deltaBeta β ^ (p / 2) + M_b * deltaBeta β ^ (q / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hp_le hq_le) hCsep.le
      _ = C_sep * M_b * (deltaBeta β ^ (p / 2) + deltaBeta β ^ (q / 2)) := by ring
  have h_pt_dom : ∀ x, V k t β x ^ p * V k t β (rotPoly (m - 1) k r x) ^ q ≤
      (k : ℝ) ^ p * (k : ℝ) ^ q *
        ∑ i : Fin k, ∑ j : Fin k,
          bubble ε (xiRot m k t β 0 i) x ^ p * bubble ε (xiRot m k t β r j) x ^ q := fun x ↦ by
    have hV0 : V k t β x = ∑ i : Fin k, bubble ε (xiRot m k t β 0 i) x := by
      rw [V_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 := Utj_rotPoly_eq (m := m) ht0 hβ 0 i x
      rwa [rotPoly_zero, LinearIsometryEquiv.coe_refl, id_eq] at h0
    have hVr : V k t β (rotPoly (m - 1) k r x) =
        ∑ j : Fin k, bubble ε (xiRot m k t β r j) x := by
      rw [V_def]; exact Finset.sum_congr rfl fun j _ ↦ Utj_rotPoly_eq ht0 hβ r j x
    rw [hV0, hVr]
    have hp1 := finset_sum_rpow_le (Finset.univ : Finset (Fin k))
      (f := fun i ↦ bubble ε (xiRot m k t β 0 i) x)
      (fun i _ ↦ bubble_nonneg hε.le (xiRot m k t β 0 i) x) hp
    have hq1 := finset_sum_rpow_le (Finset.univ : Finset (Fin k))
      (f := fun j ↦ bubble ε (xiRot m k t β r j) x)
      (fun j _ ↦ bubble_nonneg hε.le (xiRot m k t β r j) x) hq
    rw [Finset.card_univ, Fintype.card_fin] at hp1 hq1
    calc (∑ i : Fin k, bubble ε (xiRot m k t β 0 i) x) ^ p *
            (∑ j : Fin k, bubble ε (xiRot m k t β r j) x) ^ q
        ≤ ((k : ℝ) ^ p * ∑ i : Fin k, bubble ε (xiRot m k t β 0 i) x ^ p) *
            ((k : ℝ) ^ q * ∑ j : Fin k, bubble ε (xiRot m k t β r j) x ^ q) :=
          mul_le_mul hp1 hq1 (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
            bubble_nonneg hε.le _ x) _)
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) p)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (bubble_nonneg hε.le _ x) p))
      _ = (k : ℝ) ^ p * (k : ℝ) ^ q *
            ∑ i : Fin k, ∑ j : Fin k,
              bubble ε (xiRot m k t β 0 i) x ^ p *
                bubble ε (xiRot m k t β r j) x ^ q := by
          rw [show ((k : ℝ) ^ p * ∑ i : Fin k, bubble ε (xiRot m k t β 0 i) x ^ p) *
                ((k : ℝ) ^ q * ∑ j : Fin k, bubble ε (xiRot m k t β r j) x ^ q) =
              (k : ℝ) ^ p * (k : ℝ) ^ q *
                ((∑ i : Fin k, bubble ε (xiRot m k t β 0 i) x ^ p) *
                  ∑ j : Fin k, bubble ε (xiRot m k t β r j) x ^ q) by ring,
            Finset.sum_mul]
          simp_rw [Finset.mul_sum]
  have h_dom_sum : Integrable (fun x ↦ (k : ℝ) ^ p * (k : ℝ) ^ q *
      ∑ i : Fin k, ∑ j : Fin k,
        bubble ε (xiRot m k t β 0 i) x ^ p *
          bubble ε (xiRot m k t β r j) x ^ q) volume :=
    (integrable_finset_sum_fn _ fun i _ ↦
      integrable_finset_sum_fn _ fun j _ ↦ (h_pair i j).1).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_nonneg
      (Real.rpow_nonneg (V_nonneg ht0.le hβ x) _) (Real.rpow_nonneg (V_nonneg ht0.le hβ _) _))
    h_dom_sum (ae_of_all _ h_pt_dom)).trans ?_
  rw [integral_const_mul,
    integral_finset_sum_fn _ fun i _ ↦ integrable_finset_sum_fn _ fun j _ ↦ (h_pair i j).1]
  have h_sum_le : (∑ i : Fin k, ∫ x, ∑ j : Fin k,
        bubble ε (xiRot m k t β 0 i) x ^ p * bubble ε (xiRot m k t β r j) x ^ q) ≤
      (k : ℝ) ^ 2 * (C_sep * M_b * (deltaBeta β ^ (p / 2) + deltaBeta β ^ (q / 2))) := by
    have hi_le : ∀ i : Fin k, (∫ x, ∑ j : Fin k,
          bubble ε (xiRot m k t β 0 i) x ^ p * bubble ε (xiRot m k t β r j) x ^ q) ≤
        (k : ℝ) * (C_sep * M_b * (deltaBeta β ^ (p / 2) + deltaBeta β ^ (q / 2))) := fun i ↦ by
      rw [integral_finset_sum_fn _ fun j _ ↦ (h_pair i j).1]
      refine (Finset.sum_le_sum fun j _ ↦ (h_pair i j).2).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (Finset.sum_le_sum fun i _ ↦ hi_le i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc (k : ℝ) ^ p * (k : ℝ) ^ q *
          ∑ i : Fin k, ∫ x, ∑ j : Fin k,
            bubble ε (xiRot m k t β 0 i) x ^ p * bubble ε (xiRot m k t β r j) x ^ q
      ≤ (k : ℝ) ^ p * (k : ℝ) ^ q *
          ((k : ℝ) ^ 2 * (C_sep * M_b * (deltaBeta β ^ (p / 2) + deltaBeta β ^ (q / 2)))) :=
        mul_le_mul_of_nonneg_left h_sum_le (by positivity)
    _ ≤ (K_tot + 1) * (deltaBeta β ^ (p / 2) + deltaBeta β ^ (q / 2)) := by
        dsimp only [K_tot]
        nlinarith [Real.rpow_nonneg hδ.le (p / 2), Real.rpow_nonneg hδ.le (q / 2)]

private lemma sqrt_two_mul_norm_U_le_norm_VD1p0 {k : ℕ} (hk : 2 ≤ k) {t β : ℝ}
    (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    2 * ‖U_D1p0‖ ^ 2 ≤ ‖VD1p0 k t β‖ ^ 2 ∧ Real.sqrt 2 * ‖U_D1p0‖ ≤ ‖VD1p0 k t β‖ := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have h_sq : 2 * ‖U_D1p0‖ ^ 2 ≤ ‖VD1p0 k t β‖ ^ 2 := by
    have h_k : (k : ℝ) * ‖U_D1p0‖ ^ 2 ≤ ‖VD1p0 k t β‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (VD1p0 k t β), VD1p0_def, sum_inner]
      have h_each : ∀ j : Fin k, ‖U_D1p0‖ ^ 2 ≤
          ⟪UtjD1p0 k t β j, ∑ l : Fin k, UtjD1p0 k t β l⟫_ℝ := fun j ↦ by
        classical
        have h_self : ‖UtjD1p0 k t β j‖ ^ 2 = ‖U_D1p0‖ ^ 2 := by
          rw [UtjD1p0_def, norm_bubbleD1p0 htd]
        rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq,
          h_self]
        have hoff : 0 ≤ ∑ l ∈ Finset.univ.erase j, ⟪UtjD1p0 k t β j, UtjD1p0 k t β l⟫_ℝ :=
          Finset.sum_nonneg fun l _ ↦ by
            rw [UtjD1p0_def, UtjD1p0_def, inner_bubbleD1p0 htd]
            have heq_i : (∫ x, bubble (t * deltaBeta β) (xi k t β j) x ^ 5 *
                  embVal (bubbleD1p0 (t * deltaBeta β) (xi k t β l)) x) =
                ∫ x, bubble (t * deltaBeta β) (xi k t β j) x ^ 5 *
                  bubble (t * deltaBeta β) (xi k t β l) x :=
              integral_congr_ae
                ((embVal_bubbleD1p0_ae htd (xi k t β l)).mono fun x hx ↦ by
                  dsimp only; rw [hx])
            rw [heq_i]
            exact integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (bubble_nonneg htd.le _ x) 5)
              (bubble_nonneg htd.le _ x)
        linarith only [hoff]
      refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦ h_each j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    nlinarith only [h_k, hk2, sq_nonneg ‖U_D1p0‖]
  refine ⟨h_sq, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (VD1p0 k t β)),
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * ‖U_D1p0‖)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt two_pos.le]
  exact h_sq

private lemma inner_VD1p0_rotPoly_le {q k : ℕ} {t β M : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (r : Fin q)
    (h_cr : ∫ x, V k t β x ^ (5 : ℝ) * V k t β (rotPoly q k r x) ^ (1 : ℝ) ≤ M) :
    ⟪VD1p0 k t β, Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r) (VD1p0 k t β)⟫_ℝ ≤
      (k : ℝ) * M := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  let Lr : DotH1 ≃ₗᵢ[ℝ] DotH1 := Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r)
  have h_emb_Lr : embVal (Lr (VD1p0 k t β)) =ᵐ[volume]
      fun x ↦ V k t β (rotPoly q k r x) := by
    filter_upwards [embVal_d1p0Comp_gs (rotPoly q k r) (VD1p0 k t β),
      (rotPoly q k r).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (embVal_VD1p0_ae ht hβ)] with x hx1 hx2
    simp only [Function.comp_apply] at hx2
    exact hx1.trans hx2
  have hm_Lr : MemLp (fun x ↦ V k t β (rotPoly q k r x)) 6 volume :=
    (memLp_embVal (Lr (VD1p0 k t β))).ae_eq h_emb_Lr
  have hm_V : MemLp (V k t β) 6 volume := memLp_V ht hβ
  have hint_V5Vr : Integrable
      (fun x ↦ V k t β x ^ (5 : ℝ) * V k t β (rotPoly q k r x) ^ (1 : ℝ)) volume :=
    (integrable_six_L6 hm_V hm_V hm_V hm_V hm_V hm_Lr).congr
      (ae_of_all _ fun x ↦ by
        dsimp only
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
        ring)
  have h_in_sum : ⟪VD1p0 k t β, Lr (VD1p0 k t β)⟫_ℝ =
      ∑ j : Fin k, ∫ x, Utj k t β j x ^ 5 * V k t β (rotPoly q k r x) := by
    have h_lhs : ⟪∑ j : Fin k, UtjD1p0 k t β j, Lr (VD1p0 k t β)⟫_ℝ =
        ∑ j : Fin k, ∫ x, Utj k t β j x ^ 5 * V k t β (rotPoly q k r x) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [UtjD1p0_def, inner_bubbleD1p0 htd]
      refine integral_congr_ae (h_emb_Lr.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, Utj_def]
    rw [← h_lhs, ← VD1p0_def]
  have hj_le : ∀ j : Fin k,
      (∫ x, Utj k t β j x ^ 5 * V k t β (rotPoly q k r x)) ≤ M := fun j ↦ by
    have hm_j : MemLp (Utj k t β j) 6 volume := by
      have : Utj k t β j = bubble (t * deltaBeta β) (xi k t β j) := funext (Utj_def k t β j)
      rw [this]; exact memLp_bubble htd _
    have hint_j : Integrable (fun x ↦ Utj k t β j x ^ 5 * V k t β (rotPoly q k r x)) volume :=
      (integrable_six_L6 hm_j hm_j hm_j hm_j hm_j hm_Lr).congr
        (ae_of_all _ fun _ ↦ by dsimp only; ring)
    refine (integral_mono hint_j hint_V5Vr fun x ↦ ?_).trans h_cr
    dsimp only
    have h_u_le_v : Utj k t β j x ≤ V k t β x := by
      rw [V_def]
      exact Finset.single_le_sum (fun i _ ↦ Utj_nonneg ht.le hβ i x) (Finset.mem_univ j)
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Utj_nonneg ht.le hβ j x) h_u_le_v 5) (V_nonneg ht.le hβ _)
  change ⟪VD1p0 k t β, Lr (VD1p0 k t β)⟫_ℝ ≤ (k : ℝ) * M
  rw [h_in_sum]
  refine (Finset.sum_le_sum fun j _ ↦ hj_le j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Remark `\ref{R.3}`(ii) (`arXiv:2411.07951`, L1479–1480): for any family `(t_β, φ_β, ψ_β)` with
`t_β ∈ [a, b]` and `‖φ_β‖ + ‖ψ_β‖ → 0` as `β → -∞`, the `m` components of
`uVec m k (U_D1p0 + φ_β) (VD1p0 k t_β β + ψ_β)` are pairwise distinct (`u_i ≠ u_j` for `i ≠ j`)
for all sufficiently negative `β`. -/
theorem uVec_ansatz_pairwise_ne {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {tFn : ℝ → ℝ} (ht_mem : ∀ᶠ β in atBot, tFn β ∈ Icc a b)
    {φFn ψFn : ℝ → DotH1} (h_norm : Tendsto (fun β ↦ ‖φFn β‖ + ‖ψFn β‖) atBot (𝓝 0)) :
    ∀ᶠ β in atBot, Function.Injective
      (uVec m k (U_D1p0 + φFn β) (VD1p0 k (tFn β) β + ψFn β)) := by
  let q := m - 1
  have hq : 2 ≤ q := by omega
  let _ : NeZero (m - 1) := ⟨by omega⟩
  let _ : NeZero q := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  obtain ⟨β_cr, hβ_cr, C_cr, hCcr, h_cr⟩ := integral_V_rpow_mul_V_rotPoly_rpow_le hm hk
    (p := 5) (q := 1) (by norm_num) (by norm_num) (by norm_num) ha hab
  have hU_pos : 0 < ‖U_D1p0‖ := by
    have hS := TauCeti.sharpSobolevConst_pos
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    have hsq : 0 < ‖U_D1p0‖ ^ 2 := by
      rw [← integral_U_pow_six_eq_norm_sq, integral_U_pow_six]
      exact Real.rpow_pos_of_pos hS _
    exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hsq
  have hk_pos : (0 : ℝ) < k := by positivity
  let gap_u : ℝ := (Real.sqrt 2 - 1) * ‖U_D1p0‖
  have hgap_pos : 0 < gap_u := by
    have hs2 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [gap_u]; exact mul_pos (by linarith) hU_pos
  let η : ℝ := min (gap_u / 3) (‖U_D1p0‖ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have h_δ_lim : Tendsto
      (fun β ↦ C_cr * (deltaBeta β ^ (5 / 2 : ℝ) + deltaBeta β ^ (1 / 2 : ℝ))) atBot (𝓝 0) := by
    have h1 : Tendsto (fun β ↦ deltaBeta β ^ (5 / 2 : ℝ)) atBot (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (5 / 2) (Or.inr (by norm_num))).tendsto.comp
          tendsto_deltaBeta_atBot
    have h2 : Tendsto (fun β ↦ deltaBeta β ^ (1 / 2 : ℝ)) atBot (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto.comp
          tendsto_deltaBeta_atBot
    simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (h1.add h2)
  filter_upwards [eventually_le_atBot β_cr, ht_mem,
    (Metric.tendsto_nhds.mp h_norm) η hη_pos,
    (Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (1 / (2 * b)) (by positivity),
    (Metric.tendsto_nhds.mp h_δ_lim) (‖U_D1p0‖ ^ 2 / (2 * (k : ℝ))) (by positivity)] with
    β hβ_le ht hφψ hδ_b hcr_lt i₁ i₂ heq
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ_cr
  have ht0 : 0 < tFn β := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hφψ hδ_b hcr_lt
  have htδ1 : tFn β * deltaBeta β ≤ 1 := by
    have h1 : tFn β * deltaBeta β ≤ b * deltaBeta β := mul_le_mul_of_nonneg_right ht.2 hδ.le
    have h2 : b * deltaBeta β < b * (1 / (2 * b)) := mul_lt_mul_of_pos_left hδ_b hb
    have h3 : b * (1 / (2 * b)) = 1 / 2 := by field_simp [hb.ne']
    linarith only [h1, h2, h3]
  let V₀ := VD1p0 k (tFn β) β
  let u := U_D1p0 + φFn β
  let v := V₀ + ψFn β
  obtain ⟨hV_norm_sq, hV_norm⟩ := sqrt_two_mul_norm_U_le_norm_VD1p0 hk ht0 hβ
  have hu_lt_v : ‖u‖ < ‖v‖ := by
    have hu_hi : ‖u‖ < ‖U_D1p0‖ + η := by
      have h1 : ‖u‖ ≤ ‖U_D1p0‖ + ‖φFn β‖ := norm_add_le _ _
      have h2 : ‖φFn β‖ < η := (le_add_of_nonneg_right (norm_nonneg _)).trans_lt hφψ
      linarith only [h1, h2]
    have hv_lo : Real.sqrt 2 * ‖U_D1p0‖ - η < ‖v‖ := by
      have h1 : ‖V₀‖ ≤ ‖v‖ + ‖ψFn β‖ := by
        have hv_sub : V₀ = v - ψFn β := by dsimp only [v]; rw [add_sub_cancel_right]
        rw [hv_sub]
        exact norm_sub_le v (ψFn β)
      have h2 : ‖ψFn β‖ < η := (le_add_of_nonneg_left (norm_nonneg _)).trans_lt hφψ
      linarith only [hV_norm, h1, h2]
    have hη_gap : η ≤ gap_u / 3 := min_le_left _ _
    dsimp only [gap_u] at hη_gap hgap_pos
    linarith only [hu_hi, hv_lo, hη_gap, hgap_pos]
  by_cases h1 : (i₁ : ℕ) < m - 1 <;> by_cases h2 : (i₂ : ℕ) < m - 1
  · by_contra hne
    let r₁ : Fin q := ⟨i₁, h1⟩
    let r₂ : Fin q := ⟨i₂, h2⟩
    have hr_ne_fin : r₁ ≠ r₂ := fun hr ↦ hne (Fin.ext (by
      have := congrArg Fin.val hr
      simpa only [r₁, r₂] using this))
    let r : Fin q := r₁ - r₂
    have hr_val_ne : (r : ℕ) ≠ 0 := fun h0 ↦ hr_ne_fin (sub_eq_zero.mp (Fin.ext h0))
    have h_eq_rot : Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r₁) v =
        Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r₂) v := by
      have e1 : uVec m k u v i₁ = Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r₁) v :=
        uVec_of_lt u v h1
      have e2 : uVec m k u v i₂ = Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r₂) v :=
        uVec_of_lt u v h2
      exact e1.symm.trans (heq.trans e2)
    have hV_Xk : V₀ ∈ Xk k := VD1p0_mem_Xk hk ht0 hβ htδ1
    have hV_rot : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ))) V₀ = V₀ :=
      (mem_Xk_iff.mp hV_Xk).2.2.1
    let L₁ : DotH1 ≃ₗᵢ[ℝ] DotH1 := Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r₁)
    let L₂ : DotH1 ≃ₗᵢ[ℝ] DotH1 := Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r₂)
    let Lr : DotH1 ≃ₗᵢ[ℝ] DotH1 := Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k r)
    have hL_add : L₂ (Lr V₀) = L₁ V₀ := by
      have h := d1p0Comp_rotPoly_add hq (by omega) hV_rot r r₂
      simpa only [L₁, L₂, Lr, r, sub_add_cancel] using h
    have h_diff_norm : ‖Lr V₀ - V₀‖ < ‖U_D1p0‖ := by
      have h_id : L₂ (Lr V₀ - V₀) = L₂ (ψFn β) - L₁ (ψFn β) := by
        rw [lie_d1p0_map_sub, hL_add]
        have hlin : L₁ V₀ + L₁ (ψFn β) = L₂ (ψFn β) + L₂ V₀ := by
          dsimp only [v] at h_eq_rot
          rw [lie_d1p0_map_add, lie_d1p0_map_add, add_comm (L₂ V₀)] at h_eq_rot
          exact h_eq_rot
        exact sub_eq_sub_iff_add_eq_add.mpr hlin
      rw [← L₂.norm_map (Lr V₀ - V₀), h_id]
      have htri : ‖L₂ (ψFn β) - L₁ (ψFn β)‖ ≤ 2 * ‖ψFn β‖ := by
        calc ‖L₂ (ψFn β) - L₁ (ψFn β)‖ ≤ ‖L₂ (ψFn β)‖ + ‖L₁ (ψFn β)‖ := norm_sub_le _ _
          _ = 2 * ‖ψFn β‖ := by rw [L₂.norm_map, L₁.norm_map]; ring
      have hψ_lt : ‖ψFn β‖ < η := (le_add_of_nonneg_left (norm_nonneg _)).trans_lt hφψ
      have hη_u : η ≤ ‖U_D1p0‖ / 2 := min_le_right _ _
      linarith only [htri, hψ_lt, hη_u]
    have h_inner_le : ⟪V₀, Lr V₀⟫_ℝ ≤ ‖U_D1p0‖ ^ 2 / 2 := by
      have hsum_le := inner_VD1p0_rotPoly_le ht0 hβ r (h_cr hβ_le ht r hr_val_ne)
      have h_prod_lt : (k : ℝ) *
          (C_cr * (deltaBeta β ^ (5 / 2 : ℝ) + deltaBeta β ^ (1 / 2 : ℝ))) <
          ‖U_D1p0‖ ^ 2 / 2 := by
        have h1 := mul_lt_mul_of_pos_left hcr_lt hk_pos
        have h2 : (k : ℝ) * (‖U_D1p0‖ ^ 2 / (2 * (k : ℝ))) = ‖U_D1p0‖ ^ 2 / 2 := by
          field_simp [hk_pos.ne']
        linarith only [h1, h2]
      exact hsum_le.trans h_prod_lt.le
    have h_sq_ge : 3 * ‖U_D1p0‖ ^ 2 ≤ ‖Lr V₀ - V₀‖ ^ 2 := by
      have h_exp : ‖Lr V₀ - V₀‖ ^ 2 = ‖V₀‖ ^ 2 - 2 * ⟪V₀, Lr V₀⟫_ℝ + ‖V₀‖ ^ 2 := by
        rw [norm_sub_sq_real, Lr.norm_map, real_inner_comm]
      linarith only [h_exp, hV_norm_sq, h_inner_le]
    have h_sq_lt : ‖Lr V₀ - V₀‖ ^ 2 < ‖U_D1p0‖ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h_diff_norm
    linarith only [h_sq_ge, h_sq_lt, sq_pos_of_pos hU_pos]
  · exfalso
    have e1 : uVec m k u v i₁ = Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k ⟨i₁, h1⟩) v :=
      uVec_of_lt u v h1
    have hi₂_eq : i₂ = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := i₂.isLt; omega)
    have e2 : uVec m k u v i₂ = u := by rw [hi₂_eq]; exact uVec_last (by omega) u v
    have hnorm_eq : ‖v‖ = ‖u‖ := by
      have h0 := congrArg norm (e1.symm.trans (heq.trans e2))
      rwa [LinearIsometryEquiv.norm_map] at h0
    linarith only [hu_lt_v, hnorm_eq]
  · exfalso
    have hi₁_eq : i₁ = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := i₁.isLt; omega)
    have e1 : uVec m k u v i₁ = u := by rw [hi₁_eq]; exact uVec_last (by omega) u v
    have e2 : uVec m k u v i₂ = Sobolev.d1p0CompLinearIsometryEquiv (rotPoly q k ⟨i₂, h2⟩) v :=
      uVec_of_lt u v h2
    have hnorm_eq : ‖u‖ = ‖v‖ := by
      have h0 := congrArg norm (e1.symm.trans (heq.trans e2))
      rwa [LinearIsometryEquiv.norm_map] at h0
    linarith only [hu_lt_v, hnorm_eq]
  · exact Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)

end Papers.arxiv_2411_07951
