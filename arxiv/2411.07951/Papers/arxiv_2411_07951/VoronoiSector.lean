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

public import Papers.arxiv_2411_07951.Defs
public import Papers.arxiv_2411_07951.SymmetryAndProjections

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Voronoi Sector Decomposition, Rotational Reduction, and Weights

Voronoi sector `Ω₁`, rotational integral reduction `∫_{ℝ³} f = k ∫_{Ω₁} f`, and piecewise
Premoselli–Vétois weight functions `f₁, f₂` for Fernández–Medina–Pistoia (*Blowing-up solutions to
competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.Omega1`, `mem_Omega1_iff`, `isOpen_Omega1`, `measurableSet_Omega1`:
  Voronoi sector `Ω₁ = {x ∈ ℝ³ : ∀ j ≠ 0, ‖x - ξ_{t,0}‖ < ‖x - ξ_{t,j}‖}`.
* `xi_dist_eq`, `xi_ne_of_ne`, `U_rot_eq`, `Utj_rot_eq`, `V_rot_eq`, `Zkt_rot_eq`,
  `sum_Utj_rpow_rot_eq`:
  rotational action on polygon vertices and ansatz profiles.
* `lintegral_rot_symm_eq_mul_Omega1`, `integral_rot_symm_eq_mul_Omega1_ae`,
  `integral_rot_symm_eq_mul_Omega1`, `integrable_iff_integrableOn_Omega1_of_rot_symm`,
  `integral_rot_symm_eq_mul_Omega1_of_integrable`, `integral_Utj_Omega1_symm`,
  `integral_V_pow_four_mul_sq_Omega1_symm`:
  rotational symmetry reduction `∫_{ℝ³} f = k ∫_{Ω₁} f`.
* `f1`, `f2`, `f1_pos`, `f2_pos`:
  piecewise weight functions from Lemma A.1.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.Omega1}` (L814–816): `Omega1`, `measurableSet_Omega1`,
    `integral_rot_symm_eq_mul_Omega1`.
  * Lemma `\ref{L.PremoselliVetois}` (L823–839): `f1`, `f2`.

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Voronoi Sector `Ω₁` and Rotational Symmetry -/

/-- Voronoi sector `Ω₁ = {x ∈ ℝ³ : ∀ j ≠ 0, ‖x - ξ_{t,0}‖ < ‖x - ξ_{t,j}‖}`. -/
def Omega1 (k : ℕ) (t β : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ (hk : 0 < k) (j : Fin k), j ≠ ⟨0, hk⟩ →
    ‖x - xi k t β ⟨0, hk⟩‖ < ‖x - xi k t β j‖}

/-- Unfolding lemma for `Omega1`. -/
theorem Omega1_def (k : ℕ) (t β : ℝ) :
    Omega1 k t β = {x | ∀ (hk : 0 < k) (j : Fin k), j ≠ ⟨0, hk⟩ →
      ‖x - xi k t β ⟨0, hk⟩‖ < ‖x - xi k t β j‖} := by rfl

/-- Membership characterization for `Omega1` when `[NeZero k]`. -/
@[simp]
theorem mem_Omega1_iff {k : ℕ} [NeZero k] {t β : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ Omega1 k t β ↔ ∀ j : Fin k, j ≠ 0 → ‖x - xi k t β 0‖ < ‖x - xi k t β j‖ := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h0 : (⟨0, hk⟩ : Fin k) = 0 := Fin.ext (Nat.zero_mod k).symm
  simp only [Omega1, mem_ofPred_eq, h0]; exact ⟨fun h ↦ h hk, fun h _ ↦ h⟩

private def omegaCell (k : ℕ) (t β : ℝ) (i : Fin k) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j : Fin k, j ≠ i → ‖x - xi k t β i‖ < ‖x - xi k t β j‖}

private lemma omegaCell_zero (k : ℕ) [NeZero k] (t β : ℝ) :
    omegaCell k t β 0 = Omega1 k t β := by ext x; simp [omegaCell]

private lemma isOpen_omegaCell (k : ℕ) (t β : ℝ) (i : Fin k) :
    IsOpen (omegaCell k t β i) := by
  have heq : omegaCell k t β i =
      ⋂ j ∈ Finset.univ.erase i,
        {x : EuclideanSpace ℝ (Fin 3) | ‖x - xi k t β i‖ < ‖x - xi k t β j‖} := by
    ext x; simp [omegaCell, Finset.mem_erase]
  rw [heq]; refine isOpen_biInter_finset fun j _ ↦ isOpen_lt ?_ ?_ <;>
    exact (continuous_id.sub continuous_const).norm

/-- `Omega1 k t β` is an open set in `ℝ³`. -/
theorem isOpen_Omega1 (k : ℕ) (t β : ℝ) : IsOpen (Omega1 k t β) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Omega1 0 t β = univ := by ext x; simp [Omega1_def]
    rw [this]; exact isOpen_univ
  · have : NeZero k := ⟨hk.ne'⟩; rw [← omegaCell_zero k t β]; exact isOpen_omegaCell k t β 0

/-- `Omega1 k t β` is Lebesgue measurable. -/
theorem measurableSet_Omega1 (k : ℕ) (t β : ℝ) : MeasurableSet (Omega1 k t β) :=
  (isOpen_Omega1 k t β).measurableSet

private lemma pairwiseDisjoint_omegaCell (k : ℕ) (t β : ℝ) :
    Pairwise fun i j ↦ Disjoint (omegaCell k t β i) (omegaCell k t β j) := fun i j hij ↦
  Set.disjoint_left.mpr fun _ hxi hxj ↦ lt_asymm (hxi j hij.symm) (hxj i hij)

private lemma rot_xi {k : ℕ} (hk : 1 ≤ k) (t β : ℝ) (i j : Fin k) :
    rot (2 * Real.pi * (i : ℕ) / k) (xi k t β j) = xi k t β (j + i) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  let q : ℕ := ((j : ℕ) + (i : ℕ)) / k
  have hdiv : (k : ℝ) * q + (((j + i : Fin k) : ℕ) : ℝ) = (j : ℕ) + (i : ℕ) := by
    exact_mod_cast Nat.div_add_mod ((j : ℕ) + (i : ℕ)) k
  have hang : 2 * Real.pi * ((j + i : Fin k) : ℕ) / k =
      (2 * Real.pi * (j : ℕ) / k + 2 * Real.pi * (i : ℕ) / k) + (-q : ℤ) * (2 * Real.pi) := by
    have : (((j + i : Fin k) : ℕ) : ℝ) = (j : ℕ) + (i : ℕ) - (k : ℝ) * q := by linarith
    rw [this, Int.cast_neg, Int.cast_natCast]; field_simp [hk0]; ring
  ext l; fin_cases l
  · dsimp; rw [rot_apply_zero, xi_apply_zero, xi_apply_one, xi_apply_zero, hang,
      Real.cos_add_int_mul_two_pi, Real.cos_add]; ring
  · dsimp; rw [rot_apply_one, xi_apply_zero, xi_apply_one, xi_apply_one, hang,
      Real.sin_add_int_mul_two_pi, Real.sin_add]; ring
  · simp

private lemma rot_step_xi {k : ℕ} (hk : 1 ≤ k) (t β : ℝ) (j : Fin k) :
    rot (2 * Real.pi / k) (xi k t β j) = xi k t β (j + ⟨1 % k, Nat.mod_lt _ hk⟩) := by
  rcases eq_or_lt_of_le hk with rfl | hk1
  · have hj : j = 0 := Subsingleton.elim _ _; subst hj
    have h0 : (⟨1 % 1, Nat.mod_lt _ (by omega)⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    rw [h0, zero_add]
    simpa using congrFun (congrArg DFunLike.coe (rot_two_pi_mul_int 1)) (xi 1 t β 0)
  · simpa only [Nat.cast_one, mul_one, Nat.mod_eq_of_lt hk1] using rot_xi hk t β ⟨1, hk1⟩ j

private lemma rot_mul_iter (θ : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (rot θ)^[m] x = rot (θ * m) x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, rot_add]; congr 2; push_cast; ring

/-- Distance between `ξ_{t,0}` and `ξ_{t,j}` when `t² δ_β² ≤ 1`. -/
theorem xi_dist_eq {k : ℕ} (_hk : 1 ≤ k) [NeZero k] {t β : ℝ}
    (_htδ : t ^ 2 * deltaBeta β ^ 2 ≤ 1) (j : Fin k) :
    ‖xi k t β 0 - xi k t β j‖ =
      2 * Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * |Real.sin (Real.pi * (j : ℕ) / k)| := by
  set R := Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2)
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, xi_apply_zero, xi_apply_one, xi_apply_two, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, Real.sin_zero,
    sub_self, norm_zero, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  have hc2 : Real.cos (Real.pi * (j : ℕ) / k) ^ 2 = 1 - Real.sin (Real.pi * (j : ℕ) / k) ^ 2 :=
    eq_sub_of_add_eq (Real.cos_sq_add_sin_sq _)
  rw [show 2 * Real.pi * (j : ℕ) / k = 2 * (Real.pi * (j : ℕ) / k) by ring,
    Real.cos_two_mul, Real.sin_two_mul, zero_sub, neg_sq]
  simp only [mul_pow, sq_abs]; rw [hc2]; dsimp only [R]; ring

/-- Distinct polygon centers `ξ_{t,i} ≠ ξ_{t,j}` when `2 ≤ k`, `0 < t`, `β < -√2`, `t δ_β < 1`. -/
theorem xi_ne_of_ne {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β < 1) {i j : Fin k} (hij : i ≠ j) :
    xi k t β i ≠ xi k t β j := by
  have hk1 : 1 ≤ k := by omega
  let _ : NeZero k := ⟨by omega⟩
  have htδ2 : t ^ 2 * deltaBeta β ^ 2 < 1 := by
    nlinarith [mul_self_lt_mul_self (mul_nonneg ht.le (deltaBeta_pos hβ).le) htδ]
  have hR : 0 < Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) := Real.sqrt_pos.mpr (by linarith)
  let l : Fin k := j - i
  have hl0 : l ≠ 0 := fun h ↦ hij (sub_eq_zero.mp h).symm
  have hl_pos : (0 : ℝ) < Real.pi * (l : ℕ) / k := by
    have : 0 < (l : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hl0); positivity
  have hl_lt : Real.pi * (l : ℕ) / k < Real.pi := by
    have hlt : ((l : ℕ) : ℝ) < k := by exact_mod_cast l.isLt
    rw [mul_div_assoc]
    exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one (by positivity)).mpr hlt)
  have hsin : 0 < Real.sin (Real.pi * (l : ℕ) / k) := Real.sin_pos_of_pos_of_lt_pi hl_pos hl_lt
  have hdist : 0 < ‖xi k t β 0 - xi k t β l‖ := by
    rw [xi_dist_eq hk1 htδ2.le l, abs_of_pos hsin]; positivity
  have hisom : ‖xi k t β i - xi k t β j‖ = ‖xi k t β 0 - xi k t β l‖ := by
    rw [show xi k t β i = rot (2 * Real.pi * (i : ℕ) / k) (xi k t β 0) by rw [rot_xi hk1, zero_add],
      show xi k t β j = rot (2 * Real.pi * (i : ℕ) / k) (xi k t β l) by
        rw [rot_xi hk1, sub_add_cancel], ← map_sub, LinearIsometryEquiv.norm_map]
  intro heq; rw [heq, sub_self, norm_zero] at hisom; linarith

private lemma hyperplane_measure_zero {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1) {i j : Fin k} (hij : i ≠ j) :
    volume {x : EuclideanSpace ℝ (Fin 3) | ‖x - xi k t β i‖ = ‖x - xi k t β j‖} = 0 := by
  have htδ2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
    nlinarith [mul_self_lt_mul_self (mul_nonneg ht.le (deltaBeta_pos hβ).le) htδ]
  let v : EuclideanSpace ℝ (Fin 3) := xi k t β j - xi k t β i
  have hv : v ≠ 0 := sub_ne_zero.mpr (xi_ne_of_ne hk ht hβ htδ hij).symm
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hK : K ≠ ⊤ := fun htop ↦ by
    have hmem : v ∈ K := Submodule.eq_top_iff'.mp htop v
    rw [LinearMap.mem_ker] at hmem
    change innerSL ℝ v v = 0 at hmem
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hmem
    exact hv hmem
  refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_submodule volume K hK)
  have hsq : ‖x - xi k t β i‖ ^ 2 = ‖x - xi k t β j‖ ^ 2 := by rw [hx]
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sq_xi htδ2 i, norm_sq_xi htδ2 j] at hsq
  rw [SetLike.mem_coe, LinearMap.mem_ker]; change innerSL ℝ v x = 0
  rw [innerSL_apply_apply, real_inner_comm, inner_sub_right]; linarith

private lemma omegaCell_ae_univ {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1) :
    (⋃ i : Fin k, omegaCell k t β i) =ᵐ[volume] univ := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [ae_eq_univ]
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_iUnion_null fun i : Fin k ↦ measure_iUnion_null fun j : Fin k ↦
      measure_iUnion_null fun (hj : j ∈ Finset.univ.erase i) ↦
        hyperplane_measure_zero hk ht hβ htδ (Finset.ne_of_mem_erase hj).symm)
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i : Fin k ↦ ‖x - xi k t β i‖)
    Finset.univ_nonempty
  have hni := hx i; simp only [omegaCell, mem_ofPred_eq, not_forall, not_lt] at hni
  obtain ⟨j, hji, hle⟩ := hni
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_erase.mpr
    ⟨hji, Finset.mem_univ _⟩, le_antisymm (hi j (Finset.mem_univ _)) hle⟩⟩⟩

private lemma preimage_rot_omegaCell {k : ℕ} (hk : 1 ≤ k) (t β : ℝ) (i : Fin k) :
    let _ : NeZero k := ⟨by omega⟩
    rot (2 * Real.pi * (i : ℕ) / k) ⁻¹' omegaCell k t β i = omegaCell k t β 0 := by
  let _ : NeZero k := ⟨by omega⟩
  have h0 : xi k t β i = rot (2 * Real.pi * (i : ℕ) / k) (xi k t β 0) := by rw [rot_xi hk, zero_add]
  ext x; simp only [mem_preimage, omegaCell, mem_ofPred_eq]
  refine ⟨fun hx j hj0 ↦ ?_, fun hx j hji ↦ ?_⟩
  · have h := hx (j + i) fun h ↦ hj0 (by simpa using congrArg (· - i) h)
    rwa [h0, (rot_xi hk t β i j).symm, ← map_sub, ← map_sub,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
  · have h := hx (j - i) (sub_ne_zero.mpr hji)
    have hj : xi k t β j = rot (2 * Real.pi * (i : ℕ) / k) (xi k t β (j - i)) := by
      rw [rot_xi hk, sub_add_cancel]
    rwa [h0, hj, ← map_sub, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- `U` is invariant under planar rotations `rot θ`. -/
theorem U_rot_eq (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : U (rot θ x) = U x := by
  simp only [U_def, LinearIsometryEquiv.norm_map]

/-- Rotational shift `U_{t,j}(rot (2π/k) x) = U_{t, j - 1}(x)` for `1 ≤ k`. -/
theorem Utj_rot_eq {k : ℕ} (hk : 1 ≤ k) (t β : ℝ) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    let _ : NeZero k := ⟨by omega⟩
    Utj k t β j (rot (2 * Real.pi / k) x) =
      Utj k t β (j - ⟨1 % k, Nat.mod_lt _ hk⟩) x := by
  let _ : NeZero k := ⟨by omega⟩
  simp only [Utj_def, bubble_def, U_def, norm_smul]
  have h := rot_step_xi hk t β (j - ⟨1 % k, Nat.mod_lt _ hk⟩)
  rw [sub_add_cancel] at h; rw [← h, ← map_sub, LinearIsometryEquiv.norm_map]

private lemma sum_fin_shift {k : ℕ} [NeZero k] (hk : 1 ≤ k) (g : Fin k → ℝ) :
    (∑ j : Fin k, g (j - ⟨1 % k, Nat.mod_lt _ hk⟩)) = ∑ j : Fin k, g j := by
  let a : Fin k := ⟨1 % k, Nat.mod_lt _ hk⟩
  exact Equiv.sum_comp (Equiv.mk (· - a) (· + a) (fun j ↦ sub_add_cancel j a)
    (fun j ↦ add_sub_cancel_right j a)) g

/-- Multi-bubble sum `V` is invariant under `rot (2π / k)`. -/
theorem V_rot_eq {k : ℕ} (hk : 1 ≤ k) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    V k t β (rot (2 * Real.pi / k) x) = V k t β x := by
  let _ : NeZero k := ⟨by omega⟩
  simp only [V_def, Utj_rot_eq hk]; exact sum_fin_shift hk (fun j ↦ Utj k t β j x)

private lemma Z0tj_rot_eq {k : ℕ} (hk : 1 ≤ k) (t β : ℝ) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    let _ : NeZero k := ⟨by omega⟩
    Z0tj k t β j (rot (2 * Real.pi / k) x) =
      Z0tj k t β (j - ⟨1 % k, Nat.mod_lt _ hk⟩) x := by
  let _ : NeZero k := ⟨by omega⟩
  simp only [Z0tj_def, Z0Bubble_def, Z0_def, norm_smul]
  have h := rot_step_xi hk t β (j - ⟨1 % k, Nat.mod_lt _ hk⟩)
  rw [sub_add_cancel] at h; rw [← h, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Total kernel mode `Z_{k,t}` is invariant under `rot (2π / k)`. -/
theorem Zkt_rot_eq {k : ℕ} (hk : 1 ≤ k) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Zkt k t β (rot (2 * Real.pi / k) x) = Zkt k t β x := by
  let _ : NeZero k := ⟨by omega⟩
  simp only [Zkt_def, Z0tj_rot_eq hk]; exact sum_fin_shift hk (fun j ↦ Z0tj k t β j x)

/-- Power sum `∑ j, U_{t,j}(x)^p` is invariant under `rot (2π / k)`. -/
theorem sum_Utj_rpow_rot_eq {k : ℕ} (hk : 1 ≤ k) (t β p : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ j : Fin k, Utj k t β j (rot (2 * Real.pi / k) x) ^ p) =
      ∑ j : Fin k, Utj k t β j x ^ p := by
  let _ : NeZero k := ⟨by omega⟩
  simp_rw [Utj_rot_eq hk]; exact sum_fin_shift hk (fun j ↦ Utj k t β j x ^ p)

private lemma ae_symm_iter {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}
    (hT : MeasurePreserving T μ μ) {g : α → ℝ≥0∞} (hg : ∀ᵐ x ∂μ, g (T x) = g x) (m : ℕ) :
    ∀ᵐ x ∂μ, g (T^[m] x) = g x := by
  induction m with
  | zero => exact ae_of_all _ fun _ ↦ rfl
  | succ m ih =>
    filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp ih, hg] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx1
    rw [Function.iterate_succ_apply, hx1, hx2]

/-- Rotational symmetry reduction in `lintegral`: `∫⁻ f = k * ∫⁻_{Ω₁} f`. -/
theorem lintegral_rot_symm_eq_mul_Omega1 {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hg_symm : ∀ᵐ x ∂volume, g (rot (2 * Real.pi / k) x) = g x) :
    ∫⁻ x, g x = (k : ℝ≥0∞) * ∫⁻ x in Omega1 k t β, g x := by
  have hk1 : 1 ≤ k := by omega
  let _ : NeZero k := ⟨by omega⟩
  calc ∫⁻ x, g x
      = ∫⁻ x in (⋃ i : Fin k, omegaCell k t β i), g x := by
        rw [← setLIntegral_univ]; exact setLIntegral_congr (omegaCell_ae_univ hk ht hβ htδ).symm
    _ = ∑ i : Fin k, ∫⁻ x in omegaCell k t β i, g x := by
        rw [lintegral_iUnion (fun i ↦ (isOpen_omegaCell k t β i).measurableSet)
          (pairwiseDisjoint_omegaCell k t β), tsum_fintype]
    _ = ∑ _i : Fin k, ∫⁻ x in Omega1 k t β, g x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let e := rot (2 * Real.pi * (i : ℕ) / k)
        rw [← e.measurePreserving.setLIntegral_comp_preimage_emb
          e.toHomeomorph.measurableEmbedding g (omegaCell k t β i),
          preimage_rot_omegaCell hk1 t β i, omegaCell_zero]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        refine (ae_symm_iter (rot (2 * Real.pi / k)).measurePreserving hg_symm i.val).mono
          fun x hx ↦ ?_
        change g (rot (2 * Real.pi * (i : ℕ) / k) x) = g x
        have hrot : rot (2 * Real.pi * (i : ℕ) / k) x = (rot (2 * Real.pi / k))^[i.val] x := by
          rw [rot_mul_iter]; congr 2; ring
        rw [hrot, hx]
    _ = (k : ℝ≥0∞) * ∫⁻ x in Omega1 k t β, g x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Rotational symmetry reduction on `Ω₁` for nonnegative `a.e.`-invariant functions. -/
theorem integral_rot_symm_eq_mul_Omega1_ae {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_nonneg : 0 ≤ᵐ[volume] f) (hf_meas : AEStronglyMeasurable f volume)
    (hf_symm : ∀ᵐ x ∂volume, f (rot (2 * Real.pi / k) x) = f x) :
    ∫ x, f x = (k : ℝ) * ∫ x in Omega1 k t β, f x := by
  rw [integral_eq_lintegral_of_nonneg_ae hf_nonneg hf_meas,
    integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Omega1 k t β))
      (ae_restrict_of_ae hf_nonneg) hf_meas.restrict,
    lintegral_rot_symm_eq_mul_Omega1 hk ht hβ htδ (hf_symm.mono fun x hx ↦ by rw [hx]),
    ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Rotational symmetry reduction on `Ω₁` for nonnegative `rot (2π/k)`-invariant functions. -/
theorem integral_rot_symm_eq_mul_Omega1 {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hf_symm : ∀ x, f (rot (2 * Real.pi / k) x) = f x) :
    ∫ x, f x = (k : ℝ) * ∫ x in Omega1 k t β, f x :=
  integral_rot_symm_eq_mul_Omega1_ae hk ht hβ htδ (ae_of_all _ hf_nonneg) hf_meas
    (ae_of_all _ hf_symm)

/-- Integrability equivalence `Integrable f ↔ IntegrableOn f (Omega1 k t β)` under symmetry. -/
theorem integrable_iff_integrableOn_Omega1_of_rot_symm {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_symm : ∀ᵐ x ∂volume, f (rot (2 * Real.pi / k) x) = f x) :
    Integrable f volume ↔ IntegrableOn f (Omega1 k t β) volume := by
  have hl := lintegral_rot_symm_eq_mul_Omega1 hk ht hβ htδ
    (g := fun x ↦ (‖f x‖ₑ : ℝ≥0∞)) (hf_symm.mono fun x hx ↦ by rw [hx])
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by positivity
  simp only [Integrable, IntegrableOn, hf_meas, hf_meas.restrict, true_and,
    hasFiniteIntegral_iff_eNorm, hl, ENNReal.mul_lt_top_iff]
  exact ⟨by rintro (⟨_, h⟩ | h | h); exacts [h, (hk0 h).elim, h ▸ ENNReal.zero_lt_top],
    fun h ↦ Or.inl ⟨ENNReal.natCast_lt_top k, h⟩⟩

/-- Signed rotational symmetry reduction on `Ω₁` for integrable `rot (2π/k)`-invariant functions. -/
theorem integral_rot_symm_eq_mul_Omega1_of_integrable {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_int : Integrable f volume)
    (hf_symm : ∀ᵐ x ∂volume, f (rot (2 * Real.pi / k) x) = f x) :
    ∫ x, f x = (k : ℝ) * ∫ x in Omega1 k t β, f x := by
  have hf_on := (integrable_iff_integrableOn_Omega1_of_rot_symm hk ht hβ htδ
    hf_int.aestronglyMeasurable hf_symm).mp hf_int
  have hp := integral_rot_symm_eq_mul_Omega1_ae hk ht hβ htδ
    (ae_of_all _ fun x ↦ le_max_right (f x) 0) hf_int.pos_part.aestronglyMeasurable
    (hf_symm.mono fun x hx ↦ by rw [hx])
  have hm := integral_rot_symm_eq_mul_Omega1_ae hk ht hβ htδ
    (ae_of_all _ fun x ↦ le_max_right (-f x) 0) hf_int.neg_part.aestronglyMeasurable
    (hf_symm.mono fun x hx ↦ by rw [hx])
  have hsub : f = fun x ↦ max (f x) 0 - max (-f x) 0 :=
    funext fun x ↦ (max_zero_sub_max_neg_zero_eq_self (f x)).symm
  conv_lhs => rw [hsub]
  rw [integral_sub hf_int.pos_part hf_int.neg_part, hp, hm, ← mul_sub,
    ← integral_sub hf_on.pos_part hf_on.neg_part]
  conv_rhs => rw [hsub]

/-- Decomposition `V = U_{t,0} + ∑_{j ≠ 0} U_{t,j}` for `1 ≤ k`. -/
theorem V_eq_Utj_zero_add_sum {k : ℕ} [NeZero k] (t β : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    V k t β x = Utj k t β 0 x + ∑ j ∈ Finset.univ.erase 0, Utj k t β j x := by
  rw [V_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k))]

/-- Nonnegativity `0 ≤ Utj k t β j x` for `0 ≤ t` and `β < -√2`. -/
theorem Utj_nonneg {k : ℕ} {t β : ℝ} (ht : 0 ≤ t) (hβ : β < -Real.sqrt 2)
    (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ Utj k t β j x := by
  rw [Utj_def]; exact bubble_nonneg (mul_nonneg ht (deltaBeta_pos hβ).le) (xi k t β j) x

/-- Measurability of `Utj k t β j`. -/
theorem measurable_Utj (k : ℕ) (t β : ℝ) (j : Fin k) : Measurable (Utj k t β j) := by
  have heq : Utj k t β j = fun x ↦ (t * deltaBeta β) ^ (-(1 / 2 : ℝ)) *
      U ((t * deltaBeta β)⁻¹ • (x - xi k t β j)) := funext fun x ↦ by rw [Utj_def, bubble_def]
  rw [heq]; exact measurable_const.mul ((contDiff_U.continuous.measurable).comp (by fun_prop))

/-- Measurability of `V k t β`. -/
theorem measurable_V (k : ℕ) (t β : ℝ) : Measurable (V k t β) := by
  have heq : V k t β = fun x ↦ ∑ j : Fin k, Utj k t β j x := funext (V_def k t β)
  rw [heq]; exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_Utj k t β j

/-- Symmetry reduction `∫ U^p V^q = k ∫_{Ω₁} U^p V^q` for `2 ≤ k`, `t δ_β < 1`. -/
theorem integral_Utj_Omega1_symm {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1) (p q : ℝ) :
    ∫ x, U x ^ p * V k t β x ^ q = (k : ℝ) * ∫ x in Omega1 k t β, U x ^ p * V k t β x ^ q :=
  integral_rot_symm_eq_mul_Omega1 hk ht hβ htδ
    (fun x ↦ mul_nonneg (Real.rpow_nonneg (U_nonneg x) p)
      (Real.rpow_nonneg (V_nonneg ht.le hβ x) q))
    (((contDiff_U.continuous.measurable).pow_const p).mul
      ((measurable_V k t β).pow_const q)).aestronglyMeasurable
    (fun x ↦ by rw [U_rot_eq, V_rot_eq (by omega)])

/-- Symmetry reduction `∫ V^4 g² = k ∫_{Ω₁} V^4 g²` for `rot (2π / k)`-invariant `g`. -/
theorem integral_V_pow_four_mul_sq_Omega1_symm {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_symm : ∀ᵐ x ∂volume, g (rot (2 * Real.pi / k) x) = g x) :
    ∫ x, V k t β x ^ 4 * g x ^ 2 = (k : ℝ) * ∫ x in Omega1 k t β, V k t β x ^ 4 * g x ^ 2 :=
  integral_rot_symm_eq_mul_Omega1_ae hk ht hβ htδ (ae_of_all _ fun _ ↦ by positivity)
    ((((measurable_V k t β).pow_const 4).aestronglyMeasurable).mul (hg_meas.pow 2))
    (hg_symm.mono fun x hx ↦ by rw [V_rot_eq (by omega), hx])

/-! ### 2. Piecewise Functions `f₁`, `f₂` -/

/-- Piecewise polynomial-logarithmic factor `f₁(k, ν, γ)` from Lemma A.1. -/
def f1 (k : ℕ) (ν γ : ℝ) : ℝ :=
  if ν < 2 then (k : ℝ) ^ (γ - 1)
  else if ν = 2 then (k : ℝ) ^ (γ - 1) * Real.log k ^ (γ + 1)
  else (k : ℝ) ^ (ν + γ - 3) * Real.log k ^ γ

/-- Unfolding lemma for `f1`. -/
theorem f1_def (k : ℕ) (ν γ : ℝ) :
    f1 k ν γ = if ν < 2 then (k : ℝ) ^ (γ - 1)
      else if ν = 2 then (k : ℝ) ^ (γ - 1) * Real.log k ^ (γ + 1)
      else (k : ℝ) ^ (ν + γ - 3) * Real.log k ^ γ := by rfl

/-- Strict positivity `0 < f1 k ν γ` for `2 ≤ k`. -/
theorem f1_pos {k : ℕ} (hk : 2 ≤ k) (ν γ : ℝ) : 0 < f1 k ν γ := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  rw [f1_def]; split_ifs <;> positivity

/-- Piecewise concentration factor `f₂(δ, k, ν, γ)` from Lemma A.1. -/
def f2 (δ : ℝ) (k : ℕ) (ν γ : ℝ) : ℝ :=
  if ν < 3 then δ ^ ((ν + γ) / 2) * (k : ℝ) ^ (ν - 3)
  else if ν = 3 then δ ^ ((3 + γ) / 2) * |Real.log δ|
  else δ ^ (3 + (γ - ν) / 2)

/-- Unfolding lemma for `f2`. -/
theorem f2_def (δ : ℝ) (k : ℕ) (ν γ : ℝ) :
    f2 δ k ν γ = if ν < 3 then δ ^ ((ν + γ) / 2) * (k : ℝ) ^ (ν - 3)
      else if ν = 3 then δ ^ ((3 + γ) / 2) * |Real.log δ|
      else δ ^ (3 + (γ - ν) / 2) := by rfl

/-- Strict positivity `0 < f2 (deltaBeta β) k ν γ` for `2 ≤ k` and `β < -√2`. -/
theorem f2_pos {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : β < -Real.sqrt 2) (ν γ : ℝ) :
    0 < f2 (deltaBeta β) k ν γ := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hδ : 0 < deltaBeta β := deltaBeta_pos hβ
  have hlog : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  rw [f2_def]; split_ifs <;> positivity

end Papers.arxiv_2411_07951
