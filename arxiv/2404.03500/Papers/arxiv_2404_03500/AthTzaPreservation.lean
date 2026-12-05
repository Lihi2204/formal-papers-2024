module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v1),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03500.HMatrixCentrosymmetry

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization

/-!
# Preservation of Athanasiadis–Tzanaki Inequalities and Cone-Boundary Non-`TP_2` Example

Formalization under standard Lean axioms of Proposition 2.2 (`\label{pro:preserve}`, `main.tex`
lines 276–341) and Example 2.8 (`\label{ex:notp}`, `main.tex` lines 395–421) from Section 2 of
Lili Mu and Volkmar Welker, *Total positivity and two inequalities by Athanasiadis and Tzanaki*
(`arXiv:2404.03500v1`).

## Main declarations

* Interior diagonal positivity and boundary rows of `H_F`:
  `Papers.«arxiv-2404.03500».FaceUniformTriangulation.f_self_pos`,
  `Papers.«arxiv-2404.03500».interiorFaceCount_self`,
  `Papers.«arxiv-2404.03500».interiorFaceCount_diag_pos`,
  `Papers.«arxiv-2404.03500».hMatrix_zero_row`, `Papers.«arxiv-2404.03500».hMatrix_last_row`
* Proposition 2.2 (`\label{pro:preserve}`):
  `Papers.«arxiv-2404.03500».SatisfiesAthTzaOne.mulVec_hMatrix`,
  `Papers.«arxiv-2404.03500».SatisfiesAthTzaTwo.mulVec_hMatrix`,
  `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaOne_of_subdivision`,
  `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaTwo_of_subdivision`
* Example 2.8 (`\label{ex:notp}`):
  `Papers.«arxiv-2404.03500».coneBoundaryFaceCount`,
  `Papers.«arxiv-2404.03500».coneBoundaryTriangulation`,
  `Papers.«arxiv-2404.03500».f_coneBoundaryTriangulation`,
  `Papers.«arxiv-2404.03500».f_coneBoundaryTriangulation_top_ne_zero`,
  `Papers.«arxiv-2404.03500».interiorFaceCount_coneBoundaryTriangulation`,
  `Papers.«arxiv-2404.03500».hMatrix_coneBoundaryTriangulation`,
  `Papers.«arxiv-2404.03500».not_isTotallyNonnegOfOrder_two_coneBoundaryTriangulation`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v1`):
  - Proposition 2.2 (`\label{pro:preserve}`, lines 276–341) ->
    `SatisfiesAthTzaOne.mulVec_hMatrix`, `SatisfiesAthTzaTwo.mulVec_hMatrix`,
    `complexSatisfiesAthTzaOne_of_subdivision`, `complexSatisfiesAthTzaTwo_of_subdivision`
  - Example 2.8 (`\label{ex:notp}`, lines 395–421) ->
    `coneBoundaryTriangulation`, `hMatrix_coneBoundaryTriangulation`,
    `not_isTotallyNonnegOfOrder_two_coneBoundaryTriangulation`

-/

public section

open scoped Matrix BigOperators

universe u

namespace Papers.arxiv_2404_03500

/-! ### 4. Preservation of the Athanasiadis–Tzanaki ratio inequalities under `TP_2` subdivisions -/

section Preservation

/-- Every `u`-vertex face of the `(d - 1)`-simplex (`1 ≤ u ≤ d`) contains at least one
`(u - 1)`-dimensional simplex in any geometric face-uniform triangulation `F`. -/
theorem FaceUniformTriangulation.f_self_pos {d : ℕ} (F : FaceUniformTriangulation d) {u : ℕ}
    (hu1 : 1 ≤ u) (hud : u ≤ d) : 1 ≤ F.f (u - 1) (u - 1) := by
  classical
  by_contra! hlt
  have hf0 : F.f (u - 1) (u - 1) = 0 := by omega
  obtain ⟨s₀, -, hs₀_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin d))) (n := u) (by simp [hud])
  have hs₀_ne : s₀.Nonempty := Finset.card_pos.mp (by omega)
  let e : Fin u ≃ s₀ :=
    (finCongr ((Fintype.card_coe s₀).trans hs₀_card)).symm.trans (Fintype.equivFin s₀).symm
  let Δs₀ : Set (Fin d →₀ ℝ) :=
    convexHull ℝ ((s₀.image (stdFinsuppVertex d) : Finset (Fin d →₀ ℝ)) : Set (Fin d →₀ ℝ))
  let faces_u : Finset (Finset (Fin d →₀ ℝ)) :=
    F.finite_model.toFinset.filter fun τ ↦ convexHull ℝ (τ : Set (Fin d →₀ ℝ)) ⊆ Δs₀
  have hcard_lt : ∀ τ ∈ faces_u, τ.card < u := fun τ hτ ↦ by
    have hne := F.model.nonempty_of_mem_faces (F.finite_model.mem_toFinset.mp
      (Finset.mem_filter.mp hτ).1)
    have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hne
    have hpos_f : 0 < F.f (τ.card - 1) (u - 1) := by
      have heq_set : ((faces_u.filter fun η ↦ η.card = τ.card) : Set _) =
          {η | η ∈ F.model.faces ∧ convexHull ℝ (η : Set _) ⊆ Δs₀ ∧
            η.card = τ.card - 1 + 1} := by
        ext η; simp [faces_u, Nat.sub_add_cancel hpos, and_assoc]
      rw [← hs₀_card, ← F.face_uniform hs₀_ne (τ.card - 1)]
      change 0 < {η | η ∈ F.model.faces ∧ convexHull ℝ (η : Set _) ⊆ Δs₀ ∧
        η.card = τ.card - 1 + 1}.ncard
      rw [← heq_set, Set.ncard_coe_finset]
      exact Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, rfl⟩⟩
    by_contra! hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq] at hpos_f; omega
    · have := F.f_eq_zero_of_lt (i := τ.card - 1) (j := u - 1) (by omega) (by omega); omega
  have hex_vec : ∀ τ ∈ faces_u, ∃ c : Fin u → ℝ, c ≠ 0 ∧
      ∀ z ∈ convexHull ℝ (τ : Set (Fin d →₀ ℝ)),
        ∑ k : Fin u, c k * z (e k).1 = 0 := fun τ hτ ↦ by
    let L : (Fin u → ℝ) →ₗ[ℝ] (τ → ℝ) :=
      { toFun := fun c y ↦ ∑ k : Fin u, c k * y.1 (e k).1
        map_add' := fun c₁ c₂ ↦ funext fun y ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ funext fun y ↦ by simp [mul_assoc, ← Finset.mul_sum] }
    have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      exact hcard_lt τ hτ)
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let φ : (Fin d →₀ ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ ∑ k : Fin u, c k * z (e k).1
        map_add' := fun z₁ z₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r z ↦ by
          simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring }
    have hsub_ker : (τ : Set (Fin d →₀ ℝ)) ⊆ (LinearMap.ker φ : Set (Fin d →₀ ℝ)) :=
      fun y hy ↦ congrFun (LinearMap.mem_ker.mp hc_mem) ⟨y, hy⟩
    exact ⟨c, hc_ne, fun z hz ↦ convexHull_min hsub_ker (LinearMap.ker φ).convex hz⟩
  choose c_τ hc_τ using hex_vec
  let polyOf (c : Fin u → ℝ) : Polynomial ℝ :=
    ∑ k : Fin u, Polynomial.C (c k) * Polynomial.X ^ k.val
  have hpoly_ne : ∀ {c : Fin u → ℝ}, c ≠ 0 → polyOf c ≠ 0 := fun {c} hc ↦ by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hc
    intro h0
    have hc0 : (polyOf c).coeff k₀.val = c k₀ := by
      simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k₀ (fun k' _ hne ↦ ite_eq_right (Fin.val_ne_of_ne hne.symm))
        (by simp), ite_eq_left rfl]
    exact hk₀ (by rw [← hc0, h0, Polynomial.coeff_zero]; rfl)
  let P : Polynomial ℝ := ∏ τ ∈ faces_u, if h : τ ∈ faces_u then polyOf (c_τ τ h) else 1
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ hτ ↦ by
    rw [dite_eq_left hτ]; exact hpoly_ne (hc_τ τ hτ).1
  have hroot : Set.range (fun n : ℕ ↦ (n : ℝ) + 1) ⊆ {x : ℝ | P.IsRoot x} := by
    rintro _ ⟨n, rfl⟩
    let t : ℝ := (n : ℝ) + 1
    have ht : 0 < t := by positivity
    let S : ℝ := ∑ k : Fin u, t ^ k.val
    have hS : 0 < S := Finset.sum_pos (fun k _ ↦ pow_pos ht _)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hu1⟩⟩)
    let z : Fin d →₀ ℝ := ∑ k : Fin u, (S⁻¹ * t ^ k.val) • stdFinsuppVertex d (e k).1
    have hz_Δ : z ∈ Δs₀ := (convex_convexHull ℝ _).sum_mem
      (fun k _ ↦ by positivity)
      (by simp_rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS.ne')
      fun k _ ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (e k).2))
    dsimp only [Δs₀] at hz_Δ; rw [F.face_union hs₀_ne] at hz_Δ
    obtain ⟨τ, hτM, hsub_u⟩ := Set.mem_iUnion₂.mp hz_Δ
    obtain ⟨hτ_Δ, hz_τ⟩ := Set.mem_iUnion.mp hsub_u
    have hτ : τ ∈ faces_u := Finset.mem_filter.mpr ⟨F.finite_model.mem_toFinset.mpr hτM, hτ_Δ⟩
    have hz_coord : ∀ k : Fin u, z (e k).1 = S⁻¹ * t ^ k.val := fun k ↦ by
      simp only [z, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, stdFinsuppVertex_apply]
      rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by
        rw [ite_eq_right (fun h ↦ hk' (e.injective (Subtype.ext h))), mul_zero]) (by simp),
        ite_eq_left rfl, mul_one]
    have hvan := (hc_τ τ hτ).2 z hz_τ
    simp_rw [hz_coord, ← mul_assoc, mul_comm _ S⁻¹, mul_assoc, ← Finset.mul_sum] at hvan
    have heval_zero : (polyOf (c_τ τ hτ)).eval t = 0 := by
      have h0 := (mul_eq_zero.mp hvan).resolve_left (inv_ne_zero hS.ne')
      change Polynomial.evalRingHom t (polyOf (c_τ τ hτ)) = 0
      simpa [polyOf] using h0
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hτ (by rw [dite_eq_left hτ]; exact heval_zero)
  have hinf : (Set.range fun n : ℕ ↦ (n : ℝ) + 1).Infinite :=
    Set.infinite_range_of_injective fun a b h ↦ Nat.cast_injective (add_right_cancel h)
  exact hinf ((Polynomial.finite_setOfPred_isRoot hP_ne).subset hroot)

theorem interiorFaceCount_self {d : ℕ} (F : FaceUniformTriangulation d) {u : ℕ}
    (hu1 : 1 ≤ u) (hud : u ≤ d) :
    interiorFaceCount F u u = (F.f (u - 1) (u - 1) : ℤ) := by
  have hsum := sum_choose_mul_interiorFaceCount F hu1 hu1
  rw [Finset.sum_eq_single u (fun k hk hku ↦ by
      obtain ⟨_, hkle⟩ := Finset.mem_Icc.mp hk
      rw [interiorFaceCount_eq_zero_of_lt F (by omega) (by omega), mul_zero])
    (fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨hu1, le_rfl⟩) hm),
    Nat.choose_self, Nat.cast_one, one_mul] at hsum
  exact hsum

theorem interiorFaceCount_diag_pos {d : ℕ} (F : FaceUniformTriangulation d) (r : Fin (d + 1)) :
    1 ≤ interiorFaceCount F r.val r.val := by
  by_cases hr0 : r.val = 0
  · rw [hr0, interiorFaceCount_zero_zero]
  · rw [interiorFaceCount_self F (Nat.pos_of_ne_zero hr0) (Nat.lt_succ_iff.mp r.isLt)]
    exact_mod_cast F.f_self_pos (Nat.pos_of_ne_zero hr0) (Nat.lt_succ_iff.mp r.isLt)

theorem hMatrix_zero_row {d : ℕ} (F : FaceUniformTriangulation d) (j : Fin (d + 1)) :
    hMatrix F 0 j = if j = 0 then 1 else 0 := by
  suffices hint : intHMatrix F 0 j = if j = 0 then 1 else 0 by
    rw [hMatrix_apply, hint]; split_ifs <;> simp
  have h1 : ∀ m : Fin (d + 1), (fToHMatrix d * fcMatrix F) 0 m = if m = 0 then 1 else 0 :=
    fun m ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0
        (fun r _ hr0 ↦ by simp [hr0])
        (by simp)]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0))
        simp [hm0, hm']
  rw [intHMatrix_def, Matrix.mul_apply]
  simp_rw [h1, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single 0 (fun m _ hm0 ↦ ite_eq_right hm0) (by simp), ite_eq_left rfl]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · simp [hj0]

theorem hMatrix_last_row {d : ℕ} (F : FaceUniformTriangulation d) (j : Fin (d + 1)) :
    hMatrix F (Fin.last d) j = if j = Fin.last d then 1 else 0 := by
  rw [← hMatrix_rev_eq, Fin.rev_last, hMatrix_zero_row]
  simp [Fin.rev_eq_iff]

private theorem exists_ne_last_hMatrix_ne_zero {d : ℕ} (F : FaceUniformTriangulation d)
    {i : Fin (d + 1)} (hi : i ≠ Fin.last d) :
    ∃ j : Fin (d + 1), j ≠ Fin.last d ∧ hMatrix F i j ≠ 0 := by
  by_contra! hall
  let c : ℝ := hMatrix F i (Fin.last d)
  let v : Fin (d + 1) → ℝ := fun r ↦
    if r = i then 1 else if r = Fin.last d then -c else 0
  have hv_mul : v ᵥ* hMatrix F = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hsplit : ∑ r : Fin (d + 1), v r * hMatrix F r j =
        v i * hMatrix F i j + v (Fin.last d) * hMatrix F (Fin.last d) j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩),
        Finset.sum_eq_zero (fun r hr ↦ by
          obtain ⟨hr_last, hri⟩ := Finset.mem_erase.mp hr
          have hri' := (Finset.mem_erase.mp hri).1
          simp [v, hri', hr_last]), add_zero]
    rw [hsplit, hMatrix_last_row]
    by_cases hj : j = Fin.last d
    · subst hj; simp [v, hi.symm, c]
    · simp only [v, ite_true, hi.symm, ite_false, hj, mul_zero, add_zero, hall j hj]
  let FH : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (fToHMatrix d).map Int.cast
  let HF : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (hToFMatrix d).map Int.cast
  let FC : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (fcMatrix F).map Int.cast
  have hHF_FH : HF * FH = 1 := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) (hToFMatrix_mul_fToHMatrix d)
    rwa [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
  have hFH_HF : FH * HF = 1 := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) (fToHMatrix_mul_hToFMatrix d)
    rwa [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
  have hH_fac : hMatrix F = FH * FC * HF := by
    simp only [hMatrix_def, intHMatrix_def, FH, FC, HF]
    change ((fToHMatrix d * fcMatrix F * hToFMatrix d).map (Int.castRingHom ℝ)) = _
    rw [Matrix.map_mul, Matrix.map_mul]; rfl
  let w : Fin (d + 1) → ℝ := v ᵥ* FH
  have hw_FC : w ᵥ* FC = 0 := by
    have h0 := congrArg (· ᵥ* FH) hv_mul
    rw [Matrix.zero_vecMul, hH_fac, Matrix.vecMul_vecMul, Matrix.mul_assoc, hHF_FH,
      Matrix.mul_one, ← Matrix.vecMul_vecMul] at h0
    exact h0
  have hw_zero : ∀ n : ℕ, ∀ m : Fin (d + 1), m.val = n → w m = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hm_eq
      have hcol : ∑ r : Fin (d + 1), w r * FC r m = 0 := congrFun hw_FC m
      rw [Finset.sum_eq_single m (fun r _ hrm ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrm) with hlt | hgt
        · rw [ih r.val (hm_eq ▸ hlt) r rfl, zero_mul]
        · have h0 : FC r m = 0 := by
            simp only [FC, Matrix.map_apply, fcMatrix_apply]
            rw [interiorFaceCount_eq_zero_of_lt F (Nat.lt_succ_iff.mp m.isLt) hgt, Int.cast_zero]
          rw [h0, mul_zero]) (by simp)] at hcol
      have hpos : (0 : ℝ) < FC m m := by
        simp only [FC, Matrix.map_apply, fcMatrix_apply]
        have := interiorFaceCount_diag_pos F m
        exact_mod_cast lt_of_lt_of_le zero_lt_one this
      exact (mul_eq_zero.mp hcol).resolve_right hpos.ne'
  have hw_eq : w = 0 := funext fun m ↦ hw_zero m.val m rfl
  have hv_eq : v = 0 := by
    calc v = v ᵥ* (FH * HF) := by rw [hFH_HF, Matrix.vecMul_one]
      _ = w ᵥ* HF := (Matrix.vecMul_vecMul v FH HF).symm
      _ = 0 := by rw [hw_eq, Matrix.zero_vecMul]
  have hvi : v i = 1 := by simp [v]
  rw [hv_eq] at hvi; norm_num at hvi

/-- Vector-level preservation of the first Athanasiadis–Tzanaki ratio condition: if `H_F` is `TP_2`
and `h : Fin (d + 1) → ℝ` satisfies `SatisfiesAthTzaOne`, then so does `H_F *ᵥ h`. -/
theorem SatisfiesAthTzaOne.mulVec_hMatrix {d : ℕ} {F : FaceUniformTriangulation d}
    (hH : (hMatrix F).IsTotallyNonnegOfOrder 2) {h : Fin (d + 1) → ℝ}
    (hh : SatisfiesAthTzaOne h) :
    SatisfiesAthTzaOne (hMatrix F *ᵥ h) := by
  rw [satisfiesAthTzaOne_iff_consecutive_mul] at hh ⊢
  obtain ⟨hpos, hstep⟩ := hh
  have hH_nn : ∀ i j, 0 ≤ hMatrix F i j := hH.entry_nonneg (by decide)
  let h' := hMatrix F *ᵥ h
  have h'_pos : ∀ i : Fin (d + 1), 0 < h' i := fun i ↦ by
    by_cases hi : i = Fin.last d
    · subst hi
      simp only [h', Matrix.mulVec, dotProduct, hMatrix_last_row, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (Fin.last d) (fun j _ hj ↦ ite_eq_right hj) (by simp),
        ite_eq_left rfl]
      exact hpos _
    · obtain ⟨j₀, _, hj₀_ne⟩ := exists_ne_last_hMatrix_ne_zero F hi
      have hj₀_pos : 0 < hMatrix F i j₀ := (hH_nn i j₀).lt_of_ne' hj₀_ne
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hH_nn i j) (hpos j).le)
        ⟨j₀, Finset.mem_univ _, mul_pos hj₀_pos (hpos j₀)⟩
  let A : Matrix (Fin (d + 1)) (Fin 2) ℝ :=
    Matrix.of fun i c ↦ if c = 0 then h i.rev else h i
  have hA_tp2 : A.IsTotallyNonnegOfOrder 2 := by
    rw [isTotallyNonnegOfOrder_two_succ_two_col_iff_consecutive A
      (fun i c ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> exact (hpos _).le)
      (fun i _ _ ↦ Or.inl (by simp [A, hpos]))]
    intro i
    simp only [A, Matrix.of_apply, ite_true, show ¬ ((1 : Fin 2) = 0) by decide, ite_false]
    linarith [hstep i]
  let B := hMatrix F * A
  have hB_tp2 : B.IsTotallyNonnegOfOrder 2 := isTotallyNonnegOfOrder_two_mul hH hA_tp2
  have hB_col0 : ∀ i : Fin (d + 1), B i 0 = h' i.rev := fun i ↦ by
    simp only [B, Matrix.mul_apply, A, Matrix.of_apply, ite_true, h', Matrix.mulVec, dotProduct]
    calc ∑ j : Fin (d + 1), hMatrix F i j * h j.rev
        = ∑ j : Fin (d + 1), hMatrix F i.rev j.rev * h j.rev :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hMatrix_rev_eq]
      _ = ∑ k : Fin (d + 1), hMatrix F i.rev k * h k :=
          Equiv.sum_comp Fin.revPerm fun k ↦ hMatrix F i.rev k * h k
  have hB_col1 : ∀ i : Fin (d + 1), B i 1 = h' i := fun i ↦ by
    simp [B, Matrix.mul_apply, A, show ¬ ((1 : Fin 2) = 0) by decide, h', Matrix.mulVec,
      dotProduct]
  refine ⟨h'_pos, fun i ↦ ?_⟩
  have hminor := pairMinor_nonneg_of_isTotallyNonnegOfOrder_two hB_tp2
    i.castSucc_lt_succ (show (0 : Fin 2) < 1 by decide)
  rw [Matrix.pairMinor_eq, hB_col0, hB_col1, hB_col1, hB_col0] at hminor
  linarith

/-- Vector-level preservation of the second Athanasiadis–Tzanaki ratio condition: if `H_F` is `TP_2`
and `h : Fin (d + 1) → ℝ` satisfies `SatisfiesAthTzaTwo`, then so does `H_F *ᵥ h`. -/
theorem SatisfiesAthTzaTwo.mulVec_hMatrix {d : ℕ} {F : FaceUniformTriangulation d}
    (hH : (hMatrix F).IsTotallyNonnegOfOrder 2) {h : Fin (d + 1) → ℝ}
    (hh : SatisfiesAthTzaTwo h) :
    SatisfiesAthTzaTwo (hMatrix F *ᵥ h) := by
  rw [satisfiesAthTzaTwo_iff_consecutive_mul] at hh ⊢
  obtain ⟨h0, hint, hlast, hstep⟩ := hh
  by_cases hd0 : d = 0
  · subst hd0
    have : (0 : Fin 1) = Fin.last 0 := rfl
    rw [← this] at hlast; linarith
  have hH_nn : ∀ i j, 0 ≤ hMatrix F i j := hH.entry_nonneg (by decide)
  have hh_nn : ∀ j : Fin (d + 1), 0 ≤ h j := fun j ↦ by
    by_cases hj0 : j = 0
    · exact hj0 ▸ h0.le
    · by_cases hjl : j = Fin.last d
      · exact hjl ▸ hlast.symm.le
      · exact (hint j (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0))
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (Fin.val_ne_of_ne hjl))).le
  have hh_pos_lt : ∀ j : Fin (d + 1), j ≠ Fin.last d → 0 < h j := fun j hjl ↦ by
    by_cases hj0 : j = 0
    · exact hj0 ▸ h0
    · exact hint j (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0))
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (Fin.val_ne_of_ne hjl))
  let h' := hMatrix F *ᵥ h
  have h'0 : 0 < h' 0 := by
    simp only [h', Matrix.mulVec, dotProduct, hMatrix_zero_row, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ ite_eq_right hj) (by simp), ite_eq_left rfl]
    exact h0
  have h'last : h' (Fin.last d) = 0 := by
    simp only [h', Matrix.mulVec, dotProduct, hMatrix_last_row, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (Fin.last d) (fun j _ hj ↦ ite_eq_right hj) (by simp),
      ite_eq_left rfl, hlast]
  have h'int : ∀ i : Fin (d + 1), 0 < i.val → i.val < d → 0 < h' i := fun i _ hid ↦ by
    have hi_ne : i ≠ Fin.last d := fun h ↦ by rw [h, Fin.val_last] at hid; omega
    obtain ⟨j₀, hj₀_last, hj₀_ne⟩ := exists_ne_last_hMatrix_ne_zero F hi_ne
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hH_nn i j) (hh_nn j))
      ⟨j₀, Finset.mem_univ _, mul_pos ((hH_nn i j₀).lt_of_ne' hj₀_ne) (hh_pos_lt j₀ hj₀_last)⟩
  let A : Matrix (Fin (d + 1)) (Fin 2) ℝ :=
    Matrix.of fun i c ↦ if c = 0 then h i else h i.rev
  have hA_tp2 : A.IsTotallyNonnegOfOrder 2 := by
    rw [isTotallyNonnegOfOrder_two_succ_two_col_iff_consecutive A
      (fun i c ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> exact hh_nn _)
      (fun i hi0 hid ↦ Or.inl (by simp [A, hint i hi0 (by omega)]))]
    intro i
    simp only [A, Matrix.of_apply, ite_true, show ¬ ((1 : Fin 2) = 0) by decide, ite_false]
    by_cases hi0 : i.val = 0
    · have hcs0 : i.castSucc = 0 := Fin.ext (by simp [hi0])
      rw [hcs0, Fin.rev_zero, hlast, zero_mul, sub_zero]
      exact mul_nonneg h0.le (hh_nn _)
    · by_cases hid : i.val + 1 = d
      · have hs_last : i.succ = Fin.last d := Fin.ext (by simp [hid])
        rw [hs_last, hlast, mul_zero, sub_zero]
        exact mul_nonneg (hh_nn _) (hh_nn _)
      · have := hstep i (Nat.pos_of_ne_zero hi0) (by omega)
        linarith
  let B := hMatrix F * A
  have hB_tp2 : B.IsTotallyNonnegOfOrder 2 := isTotallyNonnegOfOrder_two_mul hH hA_tp2
  have hB_col0 : ∀ i : Fin (d + 1), B i 0 = h' i := fun i ↦ by
    simp [B, Matrix.mul_apply, A, h', Matrix.mulVec, dotProduct]
  have hB_col1 : ∀ i : Fin (d + 1), B i 1 = h' i.rev := fun i ↦ by
    simp only [B, Matrix.mul_apply, A, Matrix.of_apply, show ¬ ((1 : Fin 2) = 0) by decide,
      ite_false, h', Matrix.mulVec, dotProduct]
    calc ∑ j : Fin (d + 1), hMatrix F i j * h j.rev
        = ∑ j : Fin (d + 1), hMatrix F i.rev j.rev * h j.rev :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hMatrix_rev_eq]
      _ = ∑ k : Fin (d + 1), hMatrix F i.rev k * h k :=
          Equiv.sum_comp Fin.revPerm fun k ↦ hMatrix F i.rev k * h k
  refine ⟨h'0, h'int, h'last, fun i _ _ ↦ ?_⟩
  have hminor := pairMinor_nonneg_of_isTotallyNonnegOfOrder_two hB_tp2
    i.castSucc_lt_succ (show (0 : Fin 2) < 1 by decide)
  rw [Matrix.pairMinor_eq, hB_col0, hB_col1, hB_col1, hB_col0] at hminor
  linarith

/-- Every face-uniform subdivision `F` whose `h`-transformation matrix `H_F` is `TP_2` preserves
the first Athanasiadis–Tzanaki ratio condition `ComplexSatisfiesAthTzaOne`. -/
theorem complexSatisfiesAthTzaOne_of_subdivision {d : ℕ} {ι ι' : Type u}
    (F : FaceUniformTriangulation d) (hH : (hMatrix F).IsTotallyNonnegOfOrder 2)
    {K : PreAbstractSimplicialComplex ι} {K' : PreAbstractSimplicialComplex ι'}
    (hsub : IsFaceUniformSubdivisionOf F K K') (hK : ComplexSatisfiesAthTzaOne K d) :
    ComplexSatisfiesAthTzaOne K' d := by
  rw [complexSatisfiesAthTzaOne_def] at hK ⊢
  rw [hVec_eq_hMatrix_mulVec F hsub]
  exact hK.mulVec_hMatrix hH

/-- Every face-uniform subdivision `F` whose `h`-transformation matrix `H_F` is `TP_2` preserves
the second Athanasiadis–Tzanaki ratio condition `ComplexSatisfiesAthTzaTwo`. -/
theorem complexSatisfiesAthTzaTwo_of_subdivision {d : ℕ} {ι ι' : Type u}
    (F : FaceUniformTriangulation d) (hH : (hMatrix F).IsTotallyNonnegOfOrder 2)
    {K : PreAbstractSimplicialComplex ι} {K' : PreAbstractSimplicialComplex ι'}
    (hsub : IsFaceUniformSubdivisionOf F K K') (hK : ComplexSatisfiesAthTzaTwo K d) :
    ComplexSatisfiesAthTzaTwo K' d := by
  rw [complexSatisfiesAthTzaTwo_iff_satisfiesAthTzaTwo] at hK ⊢
  rw [hVec_eq_hMatrix_mulVec F hsub]
  exact hK.mulVec_hMatrix hH

end Preservation

/-! ### 5. Cone-over-boundary face-uniform subdivision whose `H_F` is not `TP_2` -/

section ConeBoundaryExample

private def coneBoundaryASC (d : ℕ) (hd : 1 ≤ d) :
    AbstractSimplicialComplex (Option (Fin (d + 1))) where
  faces := {ρ | ρ.Nonempty ∧ ¬ ∀ k : Fin (d + 1), some k ∈ ρ}
  isRelLowerSet_faces := fun _ hρ ↦
    ⟨hρ.1, fun _ hsub hne ↦ ⟨hne, fun hall ↦ hρ.2 fun k ↦ hsub (hall k)⟩⟩
  singleton_mem := fun w ↦
    ⟨Finset.singleton_nonempty w, fun hall ↦ by
      have h0 : some (0 : Fin (d + 1)) = w := Finset.mem_singleton.mp (hall 0)
      have h1 : some (⟨1, by omega⟩ : Fin (d + 1)) = w :=
        Finset.mem_singleton.mp (hall ⟨1, by omega⟩)
      have heq := Option.some.inj (h0.trans h1.symm)
      exact absurd (congrArg Fin.val heq) (by simp)⟩

private noncomputable def coneBoundaryVertex (d : ℕ) :
    Option (Fin (d + 1)) → (Fin (d + 1) →₀ ℝ)
  | some k => stdFinsuppVertex (d + 1) k
  | none => ∑ k : Fin (d + 1), ((d + 1 : ℝ)⁻¹) • stdFinsuppVertex (d + 1) k

private lemma coneBoundaryVertex_apply (d : ℕ) (w : Option (Fin (d + 1))) (c : Fin (d + 1)) :
    coneBoundaryVertex d w c =
      match w with
      | some k => if k = c then 1 else 0
      | none => (d + 1 : ℝ)⁻¹ := by
  cases w with
  | some k => simp [coneBoundaryVertex, stdFinsuppVertex_apply]
  | none =>
    simp only [coneBoundaryVertex, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
      stdFinsuppVertex_apply]
    rw [Finset.sum_eq_single c (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero]) (by simp),
      ite_eq_left rfl, mul_one]

private lemma coneBoundaryVertex_support_none (d : ℕ) :
    (coneBoundaryVertex d none).support = Finset.univ := by
  ext c
  simp only [Finsupp.mem_support_iff, coneBoundaryVertex_apply, Finset.mem_univ, iff_true]
  positivity

private lemma coneBoundaryVertex_support_some (d : ℕ) (k : Fin (d + 1)) :
    (coneBoundaryVertex d (some k)).support = {k} := by
  ext c; simp [Finsupp.mem_support_iff, coneBoundaryVertex_apply, eq_comm]

private lemma linearCombination_coneBoundaryVertex_apply (d : ℕ)
    (z : Option (Fin (d + 1)) →₀ ℝ) (c : Fin (d + 1)) :
    Finsupp.linearCombination ℝ (coneBoundaryVertex d) z c =
      z (some c) + z none * (d + 1 : ℝ)⁻¹ := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option,
    Finsupp.add_apply, Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul, coneBoundaryVertex_apply]
  rw [Finset.sum_eq_single c (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero]) (by simp),
    ite_eq_left rfl, mul_one, add_comm]

/-- Closed face-count table of the cone-over-boundary triangulation of the `d`-simplex. -/
def coneBoundaryFaceCount (d i j : ℕ) : ℕ :=
  if j < d then (j + 1).choose (i + 1)
  else if j = d then (d + 2).choose (i + 1) - (if i = d ∨ i = d + 1 then 1 else 0)
  else 0

theorem coneBoundaryFaceCount_def (d i j : ℕ) :
    coneBoundaryFaceCount d i j =
      if j < d then (j + 1).choose (i + 1)
      else if j = d then (d + 2).choose (i + 1) - (if i = d ∨ i = d + 1 then 1 else 0)
      else 0 := by rfl

/-- Genuine geometric face-uniform triangulation of `d`-dimensional simplicial complexes (`d ≥ 1`)
which replaces each `d`-simplex (`d + 1` vertices) by the cone from its barycenter over its
boundary. -/
noncomputable def coneBoundaryTriangulation (d : ℕ) (hd : 1 ≤ d) :
    FaceUniformTriangulation (d + 1) :=
  faceUniformTriangulationOfBijectivePlacement (d + 1) (coneBoundaryFaceCount d)
    (coneBoundaryASC d hd) (coneBoundaryVertex d) (Set.toFinite _)
    (fun w c ↦ by
      cases w <;> simp only [coneBoundaryVertex_apply] <;> [positivity; split_ifs <;> norm_num])
    (fun x₁ x₂ h ↦ by
      have hmin : ∀ x : AbstractSimplicialComplex.Realization (coneBoundaryASC d hd),
          Finset.univ.inf' Finset.univ_nonempty
            (fun c : Fin (d + 1) ↦ Finsupp.linearCombination ℝ (coneBoundaryVertex d) x.1 c) =
          x.1 none * (d + 1 : ℝ)⁻¹ := fun x ↦ by
        simp_rw [linearCombination_coneBoundaryVertex_apply]
        refine le_antisymm ?_ (Finset.le_inf' _ _ fun c _ ↦
          le_add_of_nonneg_left (AbstractSimplicialComplex.Realization.nonneg _ x (some c)))
        have hnot := (AbstractSimplicialComplex.support_mem (coneBoundaryASC d hd) x).2
        push Not at hnot
        obtain ⟨k₀, hk₀⟩ := hnot
        have hx0 : x.1 (some k₀) = 0 := Finsupp.notMem_support_iff.mp hk₀
        exact le_trans (Finset.inf'_le _ (Finset.mem_univ k₀)) (by rw [hx0, zero_add])
      have hnone_eq : x₁.1 none = x₂.1 none := by
        have h1 := hmin x₁; have h2 := hmin x₂
        dsimp only at h; rw [h, h2] at h1
        have hd_ne : (d + 1 : ℝ) ≠ 0 := by positivity
        exact mul_right_cancel₀ (inv_ne_zero hd_ne) h1.symm
      refine Subtype.ext (Finsupp.ext fun w ↦ ?_)
      cases w with
      | none => exact hnone_eq
      | some c =>
        have hc := congrArg (fun f : Fin (d + 1) →₀ ℝ ↦ f c) h
        dsimp only at hc
        rw [linearCombination_coneBoundaryVertex_apply,
          linearCombination_coneBoundaryVertex_apply, hnone_eq] at hc
        linarith)
    (by
      ext y; simp only [Set.mem_range,
        Geometry.SimplicialComplex.mem_space_onFinsupp_iff,
        PreAbstractSimplicialComplex.mem_simplex,
        Finset.subset_univ, and_true]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨hy_nn, hy_sum, _⟩ ↦ ?_⟩
      · subst hx
        have hsum1 := AbstractSimplicialComplex.Realization.sum_eq_one (coneBoundaryASC d hd) x
        rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option] at hsum1
        have hnn : ∀ c, 0 ≤ Finsupp.linearCombination ℝ (coneBoundaryVertex d) x.1 c := fun c ↦ by
          rw [linearCombination_coneBoundaryVertex_apply]
          have h1 := AbstractSimplicialComplex.Realization.nonneg _ x (some c)
          have h2 := AbstractSimplicialComplex.Realization.nonneg _ x none
          positivity
        have hysum : (Finsupp.linearCombination ℝ (coneBoundaryVertex d) x.1).sum
            (fun _ r ↦ r) = 1 := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp_rw [linearCombination_coneBoundaryVertex_apply]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have hd_ne : (d : ℝ) + 1 ≠ 0 := by positivity
          calc (∑ x_1, x.1 (some x_1)) + ((d : ℝ) + 1) * (x.1 none * ((d : ℝ) + 1)⁻¹)
              = x.1 none + ∑ x_1, x.1 (some x_1) := by field_simp; ring
            _ = 1 := hsum1
        exact ⟨hnn, hysum, Finsupp.support_nonempty_iff.mpr fun h0 ↦ by simp [h0] at hysum⟩
      · let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun c : Fin (d + 1) ↦ y c)
        have hμ_nn : 0 ≤ μ := Finset.le_inf' _ _ fun c _ ↦ hy_nn c
        obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun c : Fin (d + 1) ↦ y c)
        let w : Option (Fin (d + 1)) → ℝ
          | none => (d + 1 : ℝ) * μ
          | some c => y c - μ
        let z : Option (Fin (d + 1)) →₀ ℝ := Finsupp.equivFunOnFinite.symm w
        have hz_apply : ∀ q, z q = w q := fun _ ↦ rfl
        have hz_nn : ∀ q, 0 ≤ z q := fun q ↦ by
          rw [hz_apply]; cases q with
          | none => positivity
          | some c => exact sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ c))
        have hz_sum : z.sum (fun _ r ↦ r) = 1 := by
          rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
          simp only [hz_apply, w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          rw [Finsupp.sum_fintype _ _ (by simp)] at hy_sum
          linarith
        have hz_mem : z.support ∈ coneBoundaryASC d hd :=
          ⟨Finsupp.support_nonempty_iff.mpr fun h0 ↦ by simp [h0] at hz_sum, fun hall ↦ by
            have := Finsupp.mem_support_iff.mp (hall k₀)
            simp [hz_apply, w, μ, hk₀] at this⟩
        have hz_space : z ∈
            (AbstractSimplicialComplex.standardGeometricComplex (coneBoundaryASC d hd)).space :=
          TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨hz_nn, hz_sum, hz_mem⟩
        refine ⟨⟨z, hz_space⟩, Finsupp.ext fun c ↦ ?_⟩
        rw [linearCombination_coneBoundaryVertex_apply, hz_apply, hz_apply]
        dsimp only [w]
        have hd_ne : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring)
    (fun s hs i ↦ by
      classical
      have hsc_pos : 1 ≤ s.card := Finset.card_pos.mpr hs
      have hsc_le : s.card ≤ d + 1 :=
        le_trans (Finset.card_le_univ s) (by simp)
      rcases lt_or_eq_of_le hsc_le with hlt | heq
      · obtain ⟨c₀, -, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := s) (t := Finset.univ) (by simpa using hlt)
        have heq_set : {ρ : Finset (Option (Fin (d + 1))) | ρ ∈ coneBoundaryASC d hd ∧
            (∀ w ∈ ρ, (coneBoundaryVertex d w).support ⊆ s) ∧ ρ.card = i + 1} =
            ((s.map ⟨some, Option.some_injective _⟩).powersetCard (i + 1) : Set _) := by
          ext ρ; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨fun ⟨_, hsupp, hc⟩ ↦ ⟨fun w hw ↦ ?_, hc⟩, fun ⟨hsub, hc⟩ ↦ ?_⟩
          · cases w with
            | none =>
              have := hsupp none hw
              rw [coneBoundaryVertex_support_none] at this
              exact absurd (this (Finset.mem_univ c₀)) hc₀_not
            | some k =>
              have := hsupp (some k) hw
              rw [coneBoundaryVertex_support_some, Finset.singleton_subset_iff] at this
              exact Finset.mem_map.mpr ⟨k, this, rfl⟩
          · refine ⟨⟨Finset.card_pos.mp (by omega), fun hall ↦ hc₀_not ?_⟩, fun w hw ↦ ?_, hc⟩
            · obtain ⟨k, hks, hkeq⟩ := Finset.mem_map.mp (hsub (hall c₀))
              exact Option.some.inj hkeq ▸ hks
            · obtain ⟨k, hks, rfl⟩ := Finset.mem_map.mp (hsub hw)
              rw [Function.Embedding.coeFn_mk, coneBoundaryVertex_support_some,
                Finset.singleton_subset_iff]
              exact hks
        rw [heq_set, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_map,
          coneBoundaryFaceCount, ite_eq_left (by omega), Nat.sub_add_cancel hsc_pos]
      · have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using heq)
        subst hs_univ
        simp only [Finset.card_univ, Fintype.card_fin] at heq ⊢
        let U : Finset (Option (Fin (d + 1))) := Finset.univ
        let P := U.powersetCard (i + 1)
        let B := P.filter fun ρ ↦ ∀ k : Fin (d + 1), some k ∈ ρ
        have heq_set : {ρ : Finset (Option (Fin (d + 1))) | ρ ∈ coneBoundaryASC d hd ∧
            (∀ w ∈ ρ, (coneBoundaryVertex d w).support ⊆ Finset.univ) ∧ ρ.card = i + 1} =
            ((P.filter fun ρ ↦ ¬ ∀ k : Fin (d + 1), some k ∈ ρ) : Set _) := by
          ext ρ; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, P, U,
            Finset.mem_powersetCard, Finset.subset_univ, implies_true, true_and]
          exact ⟨fun ⟨⟨_, hnot⟩, hc⟩ ↦ ⟨hc, hnot⟩,
            fun ⟨hc, hnot⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hnot⟩, hc⟩⟩
        have hB_card : B.card = if i = d ∨ i = d + 1 then 1 else 0 := by
          let S_some : Finset (Option (Fin (d + 1))) :=
            (Finset.univ : Finset (Fin (d + 1))).map ⟨some, Option.some_injective _⟩
          have hchar : ∀ ρ : Finset (Option (Fin (d + 1))),
              (∀ k : Fin (d + 1), some k ∈ ρ) ↔ ρ = S_some ∨ ρ = Finset.univ := fun ρ ↦ by
            refine ⟨fun hall ↦ ?_, fun hor k ↦ ?_⟩
            · by_cases hnone : none ∈ ρ
              · exact Or.inr (Finset.eq_univ_iff_forall.mpr fun w ↦ by
                  cases w <;> [exact hnone; exact hall _])
              · exact Or.inl (Finset.Subset.antisymm
                  (fun w hw ↦ by cases w with
                    | none => exact absurd hw hnone
                    | some k => exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
                  (fun w hw ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hw; exact hall k))
            · rcases hor with rfl | rfl
              · exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
              · exact Finset.mem_univ _
          have hS_card : S_some.card = d + 1 := by simp [S_some]
          by_cases hi_d : i = d
          · subst hi_d
            have hB_eq : B = {S_some} := by
              ext ρ; simp only [B, P, U, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_univ, true_and, hchar, Finset.mem_singleton]
              refine ⟨fun ⟨hc, hor⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hS_card, Or.inl rfl⟩⟩
              rcases hor with rfl | rfl
              · rfl
              · simp [Fintype.card_option] at hc
            rw [hB_eq, Finset.card_singleton, ite_eq_left (Or.inl rfl)]
          · by_cases hi_d1 : i = d + 1
            · subst hi_d1
              have hB_eq : B = {Finset.univ} := by
                ext ρ; simp only [B, P, U, Finset.mem_filter, Finset.mem_powersetCard,
                  Finset.subset_univ, true_and, hchar, Finset.mem_singleton]
                refine ⟨fun ⟨hc, hor⟩ ↦ ?_, fun h ↦ by
                  subst h; exact ⟨by simp [Fintype.card_option], Or.inr rfl⟩⟩
                rcases hor with rfl | rfl
                · omega
                · rfl
              rw [hB_eq, Finset.card_singleton, ite_eq_left (Or.inr rfl)]
            · have hB_eq : B = ∅ := by
                ext ρ; simp only [B, P, U, Finset.mem_filter, Finset.mem_powersetCard,
                  Finset.subset_univ, true_and, hchar, Finset.notMem_empty, iff_false]
                rintro ⟨hc, rfl | rfl⟩
                · omega
                · simp [Fintype.card_option] at hc; omega
              rw [hB_eq, Finset.card_empty, ite_eq_right (by tauto)]
        have hP_card : P.card = (d + 2).choose (i + 1) := by
          simp [P, U, Fintype.card_option]
        have hcompl_card : (P.filter fun ρ ↦ ¬ ∀ k : Fin (d + 1), some k ∈ ρ).card =
            P.card - B.card := by
          have := Finset.card_filter_add_card_filter_not
            (s := P) (p := fun ρ ↦ ∀ k : Fin (d + 1), some k ∈ ρ)
          change B.card + _ = P.card at this; omega
        rw [heq_set, Set.ncard_coe_finset, hcompl_card, hP_card, hB_card,
          Nat.add_sub_cancel, coneBoundaryFaceCount, ite_eq_right (lt_irrefl d), ite_eq_left rfl])

@[simp, grind =]
theorem f_coneBoundaryTriangulation (d : ℕ) (hd : 1 ≤ d) (i j : ℕ) :
    (coneBoundaryTriangulation d hd).f i j = coneBoundaryFaceCount d i j :=
  congrFun (congrFun (f_faceUniformTriangulationOfBijectivePlacement _ _ _ _ _ _ _ _ _) i) j

/-- Closed top-dimensional face count `(coneBoundaryTriangulation d hd).f d d = d + 1 ≠ 0`,
contrasting closed simplex face counts with relative-interior face counts on the top simplex. -/
theorem f_coneBoundaryTriangulation_top_ne_zero (d : ℕ) (hd : 1 ≤ d) :
    (coneBoundaryTriangulation d hd).f d d = d + 1 ∧
      (coneBoundaryTriangulation d hd).f d d ≠ 0 := by
  have h : (coneBoundaryTriangulation d hd).f d d = d + 1 := by
    rw [f_coneBoundaryTriangulation, coneBoundaryFaceCount, ite_eq_right (lt_irrefl d),
      ite_eq_left rfl, ite_eq_left (Or.inl rfl), show d + 2 = (d + 1) + 1 from rfl,
      Nat.choose_succ_self_right]
    omega
  exact ⟨h, by omega⟩

/-- Carrier-interior face counts of `coneBoundaryTriangulation d hd`: `1` on the proper diagonal
`1 ≤ r = u ≤ d`, `0` off-diagonal for `u ≤ d`, and `\binom{d + 1}{r - 1}` on the top simplex
`u = d + 1` for `1 ≤ r ≤ d + 1`. -/
theorem interiorFaceCount_coneBoundaryTriangulation {d : ℕ} (hd : 1 ≤ d) {r u : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (hu1 : 1 ≤ u) (hud : u ≤ d + 1) :
    interiorFaceCount (coneBoundaryTriangulation d hd) r u =
      if u ≤ d then (if r = u then 1 else 0) else ((d + 1).choose (r - 1) : ℤ) := by
  have hlow : ∀ m : ℕ, 1 ≤ m → m ≤ d →
      interiorFaceCount (coneBoundaryTriangulation d hd) r m = if r = m then 1 else 0 := by
    intro m hm1 hmd
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    simp only [interiorFaceCount_succ_succ, f_coneBoundaryTriangulation]
    have hrew : ∀ k ∈ Finset.Icc 1 (m' + 1),
        (coneBoundaryFaceCount d r' (k - 1) : ℤ) = (k.choose (r' + 1) : ℤ) := fun k hk ↦ by
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      rw [coneBoundaryFaceCount, ite_eq_left (by omega), Nat.sub_add_cancel hk1]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hrew k hk]]
    by_cases hle : r' + 1 ≤ m' + 1
    · have hsplit : Finset.Icc 1 (m' + 1) =
          Finset.Icc 1 r' ∪ Finset.Icc (r' + 1) (m' + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega),
        Finset.sum_eq_zero (fun k hk ↦ by
          rw [Nat.choose_eq_zero_of_lt (n := k) (k := r' + 1)
            (by have := Finset.mem_Icc.mp hk; omega)]; simp),
        zero_add, sum_signed_choose_mul_choose hle]
      simp only [eq_comm]
    · rw [ite_eq_right (by omega)]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [Nat.choose_eq_zero_of_lt (n := k) (k := r' + 1)
          (by have := Finset.mem_Icc.mp hk; omega)]; simp
  by_cases hud' : u ≤ d
  · rw [ite_eq_left hud']; exact hlow u hu1 hud'
  · have hu_eq : u = d + 1 := by omega
    subst hu_eq; rw [ite_eq_right (by omega)]
    have hsum := sum_choose_mul_interiorFaceCount (coneBoundaryTriangulation d hd) hr1
      (by omega : 1 ≤ d + 1)
    rw [show Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.choose_self, Nat.cast_one, one_mul,
      Finset.sum_congr rfl fun k hk ↦ by
        obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
        rw [hlow k hk1 hkd],
      f_coneBoundaryTriangulation, Nat.add_sub_cancel] at hsum
    rcases lt_or_eq_of_le hrd with hr_lt | rfl
    · have hsub_sum : ∑ k ∈ Finset.Icc 1 d,
          ((d + 1).choose k : ℤ) * (if r = k then 1 else 0) = ((d + 1).choose r : ℤ) := by
        rw [Finset.sum_eq_single r
          (fun k _ hkr ↦ by rw [ite_eq_right hkr.symm, mul_zero])
          (fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨hr1, by omega⟩) hm), ite_eq_left rfl, mul_one]
      rw [hsub_sum, coneBoundaryFaceCount, ite_eq_right (lt_irrefl d), ite_eq_left rfl,
        ite_eq_right (by omega), Nat.sub_zero, Nat.sub_add_cancel hr1] at hsum
      obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
      have hpasc : (d + 2).choose (r' + 1) = (d + 1).choose r' + (d + 1).choose (r' + 1) :=
        Nat.choose_succ_succ (d + 1) r'
      have hpasc_z : ((d + 2).choose (r' + 1) : ℤ) =
          ((d + 1).choose r' : ℤ) + ((d + 1).choose (r' + 1) : ℤ) := by exact_mod_cast hpasc
      rw [Nat.add_sub_cancel]; linarith
    · have hsub_sum : ∑ k ∈ Finset.Icc 1 d,
          ((d + 1).choose k : ℤ) * (if d + 1 = k then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [ite_eq_right (by have := Finset.mem_Icc.mp hk; omega), mul_zero]
      rw [hsub_sum, add_zero, Nat.add_sub_cancel, coneBoundaryFaceCount,
        ite_eq_right (lt_irrefl d), ite_eq_left rfl, ite_eq_left (Or.inl rfl),
        show d + 2 = (d + 1) + 1 by omega, Nat.choose_succ_self_right] at hsum
      have hc2 := Nat.choose_succ_self_right d
      exact hsum.trans (by exact_mod_cast (by omega : (d + 1) + 1 - 1 = (d + 1).choose d))

/-- Exact entrywise formula for `H_F` of `coneBoundaryTriangulation d hd`: row `0` is
`[1, 0, …, 0]`, row `d + 1` is `[0, …, 0, 1]`, and each interior row `1 ≤ i ≤ d` has `2` on the
diagonal and `1` elsewhere. -/
theorem hMatrix_coneBoundaryTriangulation {d : ℕ} (hd : 1 ≤ d) (i j : Fin (d + 2)) :
    hMatrix (coneBoundaryTriangulation d hd) i j =
      (if i = j then 1 else 0) + (if 1 ≤ i.val ∧ i.val ≤ d then 1 else 0) := by
  by_cases hi0 : i = 0
  · subst hi0; rw [hMatrix_zero_row]; simp [eq_comm]
  · by_cases hil : i = Fin.last (d + 1)
    · subst hil; rw [hMatrix_last_row]; simp [eq_comm]
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
      have hid : i.val ≤ d := by
        have := i.isLt; have := Fin.val_ne_of_ne hil; simp at this; omega
      rw [ite_eq_left (c := 1 ≤ i.val ∧ i.val ≤ d) ⟨hi1, hid⟩]
      suffices hint : intHMatrix (coneBoundaryTriangulation d hd) i j =
          (if i = j then 1 else 0) + 1 by
        rw [hMatrix_apply, hint]; split_ifs <;> norm_num
      let D := d + 1
      let ΔFC : Matrix (Fin (D + 1)) (Fin (D + 1)) ℤ :=
        fcMatrix (coneBoundaryTriangulation d hd) - 1
      have hΔFC : ∀ r m : Fin (D + 1), ΔFC r m =
          if m = Fin.last D then
            (if r = 0 then 0 else if r = Fin.last D then (d : ℤ)
              else ((d + 1).choose (r.val - 1) : ℤ))
          else 0 := fun r m ↦ by
        simp only [ΔFC, Matrix.sub_apply, fcMatrix_apply, Matrix.one_apply]
        by_cases hmD : m = Fin.last D
        · subst hmD; rw [ite_eq_left rfl]
          by_cases hr0 : r = 0
          · subst hr0; simp [D]
          · rw [ite_eq_right hr0, interiorFaceCount_coneBoundaryTriangulation hd
                (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0)) (Nat.lt_succ_iff.mp r.isLt)
                (by simp [D]) (by simp [D]),
              ite_eq_right (by simp [D])]
            by_cases hrD : r = Fin.last D
            · subst hrD; simp [D]
            · rw [ite_eq_right hrD, ite_eq_right hrD, sub_zero]
        · rw [ite_eq_right hmD]
          by_cases hr0 : r = 0
          · subst hr0
            by_cases hm0 : m = 0
            · subst hm0; simp
            · obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le'
                (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0))
              simp [hm', Fin.ext_iff]
          · by_cases hm0 : m = 0
            · subst hm0
              obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le'
                (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0))
              simp [hr', Fin.ext_iff]
            · have hmd : m.val ≤ d := by
                have := m.isLt; have := Fin.val_ne_of_ne hmD; simp [D] at this ⊢; omega
              rw [interiorFaceCount_coneBoundaryTriangulation hd
                  (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0)) (Nat.lt_succ_iff.mp r.isLt)
                  (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0)) (by omega),
                ite_eq_left hmd]
              by_cases hrm : r = m
              · subst hrm; simp
              · simp [hrm, Fin.val_ne_of_ne hrm]
      have hdecomp : intHMatrix (coneBoundaryTriangulation d hd) =
          1 + fToHMatrix D * ΔFC * hToFMatrix D := by
        have hfc : fcMatrix (coneBoundaryTriangulation d hd) = 1 + ΔFC := by simp [ΔFC]
        rw [intHMatrix_def, hfc, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
          fToHMatrix_mul_hToFMatrix]
      change (intHMatrix (coneBoundaryTriangulation d hd)) i j = _
      rw [hdecomp, Matrix.add_apply, Matrix.one_apply]
      congr 1
      have hmul1 : (fToHMatrix D * ΔFC * hToFMatrix D) i j =
          (fToHMatrix D * ΔFC) i (Fin.last D) * hToFMatrix D (Fin.last D) j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last D)
          (fun m _ hm ↦ by
            have h0 : (fToHMatrix D * ΔFC) i m = 0 := by
              rw [Matrix.mul_apply]
              exact Finset.sum_eq_zero fun r _ ↦ by rw [hΔFC, ite_eq_right hm, mul_zero]
            rw [h0, zero_mul]) (by simp)]
      have hlast_hToF : hToFMatrix D (Fin.last D) j = 1 := by
        rw [hToFMatrix_apply, Fin.val_last, ite_eq_left (Nat.lt_succ_iff.mp j.isLt)]
        simp
      rw [hmul1, hlast_hToF, mul_one, Matrix.mul_apply]
      have hsum_i : ∑ r : Fin (D + 1), fToHMatrix D i r * ΔFC r (Fin.last D) =
          ∑ k ∈ Finset.range i.val,
            (-1 : ℤ) ^ (i.val - 1 - k) * ((d - k).choose (i.val - 1 - k) : ℤ) *
              ((d + 1).choose k : ℤ) := by
        have hterm : ∀ r : Fin (D + 1), fToHMatrix D i r * ΔFC r (Fin.last D) =
            if 1 ≤ r.val ∧ r.val ≤ i.val then
              (-1 : ℤ) ^ (i.val - r.val) * ((d + 1 - r.val).choose (i.val - r.val) : ℤ) *
                ((d + 1).choose (r.val - 1) : ℤ) else 0 := fun r ↦ by
          rw [hΔFC, ite_eq_left rfl, fToHMatrix_apply]
          by_cases hr0 : r = 0
          · subst hr0; simp
          · have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0)
            rw [ite_eq_right hr0]
            by_cases hri : r.val ≤ i.val
            · have hrD : r ≠ Fin.last D := fun h ↦ by rw [h, Fin.val_last] at hri; omega
              rw [ite_eq_left hri, ite_eq_right hrD, ite_eq_left ⟨hr1, hri⟩]
            · rw [ite_eq_right hri, zero_mul, ite_eq_right (by omega)]
        simp_rw [hterm, ← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ ↦ r.val - 1)
          (fun r hr ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
          (fun r₁ hr₁ r₂ hr₂ _ ↦ Fin.ext (by
            have := (Finset.mem_filter.mp hr₁).2; have := (Finset.mem_filter.mp hr₂).2; omega))
          (fun k hk ↦ ⟨⟨k + 1, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; have := Finset.mem_range.mp hk; omega⟩, by simp⟩)
          fun r hr ↦ ?_
        obtain ⟨_, hr1, hri⟩ := Finset.mem_filter.mp hr
        rw [show i.val - 1 - (r.val - 1) = i.val - r.val by omega,
          show d - (r.val - 1) = d + 1 - r.val by omega]
      rw [hsum_i]
      -- Generating function identity: `(1 - X) * Q(X) = 1 - X^(d + 1)`, so `[X^m] Q(X) = 1`
      -- for `m = i.val - 1 ≤ d - 1 < d + 1`.
      let m := i.val - 1
      have hmd : m < d := by omega
      let Q : Polynomial ℤ := ∑ k ∈ Finset.range (d + 1),
        Polynomial.C ((d + 1).choose k : ℤ) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k)
      have hQ_mul : (1 - Polynomial.X) * Q = 1 - Polynomial.X ^ (d + 1) := by
        have hstep : (1 - Polynomial.X) * Q = ∑ k ∈ Finset.range (d + 1),
            Polynomial.C ((d + 1).choose k : ℤ) * Polynomial.X ^ k *
              (1 - Polynomial.X) ^ (d + 1 - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show d + 1 - k = (d - k) + 1 by omega, pow_succ]; ring
        have hbinom : (Polynomial.X + (1 - Polynomial.X) : Polynomial ℤ) ^ (d + 1) =
            ∑ k ∈ Finset.range (d + 1 + 1),
              Polynomial.C ((d + 1).choose k : ℤ) * Polynomial.X ^ k *
                (1 - Polynomial.X) ^ (d + 1 - k) := by
          rw [(Commute.all (Polynomial.X : Polynomial ℤ) (1 - Polynomial.X)).add_pow]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Polynomial.C_eq_natCast]; ring
        rw [show (Polynomial.X + (1 - Polynomial.X) : Polynomial ℤ) = 1 by ring, one_pow,
          Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Polynomial.C_1, one_mul,
          Nat.sub_self, pow_zero, mul_one] at hbinom
        rw [hstep]; linear_combination -hbinom
      have hQ_eq : Q = ∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k := by
        have hgeom : (1 - Polynomial.X : Polynomial ℤ) *
            (∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k) = 1 - Polynomial.X ^ (d + 1) := by
          have := geom_sum_mul_neg (Polynomial.X : Polynomial ℤ) (d + 1)
          linear_combination this
        have hdiff : (1 - Polynomial.X : Polynomial ℤ) *
            (Q - ∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k) = 0 := by
          rw [mul_sub, hQ_mul, hgeom, sub_self]
        have hne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
          intro h0; have := congrArg (fun p ↦ p.coeff 1) h0; simp [Polynomial.coeff_one] at this
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
      have hQ_coeff1 : Q.coeff m = 1 := by
        rw [hQ_eq, Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single m (fun k _ hkm ↦ ite_eq_right (Ne.symm hkm))
          (fun hm' ↦ absurd (Finset.mem_range.mpr (by omega)) hm'), ite_eq_left rfl]
      refine Eq.trans ?_ hQ_coeff1; symm
      have h1mX : ∀ n r : ℕ, ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff r =
          if r ≤ n then (-1 : ℤ) ^ r * (n.choose r : ℤ) else 0 := fun n r ↦ by
        have hrew : (1 - Polynomial.X : Polynomial ℤ) ^ n =
            ∑ s ∈ Finset.range (n + 1),
              Polynomial.C ((-1 : ℤ) ^ s * (n.choose s : ℤ)) * Polynomial.X ^ s := by
          rw [show (1 - Polynomial.X : Polynomial ℤ) = (-Polynomial.X) + 1 by ring,
            (Commute.all (-Polynomial.X : Polynomial ℤ) 1).add_pow]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [one_pow, mul_one,
            show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X by simp,
            mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_comm _ (Polynomial.C _),
            ← mul_assoc, ← Polynomial.C_mul, mul_comm ((n.choose s : ℤ))]
        rw [hrew, Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hrn : r ≤ n
        · rw [ite_eq_left hrn, Finset.sum_eq_single r
            (fun s _ hsr ↦ ite_eq_right (Ne.symm hsr))
            (fun hm' ↦ absurd (Finset.mem_range.mpr (by omega)) hm'), ite_eq_left rfl]
        · rw [ite_eq_right hrn]; exact Finset.sum_eq_zero fun s hs ↦
            ite_eq_right (by have := Finset.mem_range.mp hs; omega)
      simp only [Q, Polynomial.finsetSum_coeff]
      have hterm_Q : ∀ k ∈ Finset.range (d + 1),
          (Polynomial.C ((d + 1).choose k : ℤ) * Polynomial.X ^ k *
            (1 - Polynomial.X) ^ (d - k)).coeff m =
          if k ≤ m then
            (-1 : ℤ) ^ (m - k) * ((d - k).choose (m - k) : ℤ) * ((d + 1).choose k : ℤ)
          else 0 := fun k hk ↦ by
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.X_pow_mul,
          Polynomial.coeff_mul_X_pow']
        by_cases hkm : k ≤ m
        · rw [ite_eq_left hkm, ite_eq_left hkm, h1mX, ite_eq_left (by omega)]; ring
        · rw [ite_eq_right hkm, ite_eq_right hkm, mul_zero]
      rw [Finset.sum_congr rfl hterm_Q, ← Finset.sum_filter,
        show (Finset.range (d + 1)).filter (fun k ↦ k ≤ m) = Finset.range i.val by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, m]; omega]

private def conePerturbMatrix (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Matrix.of fun i _ ↦ if 1 ≤ i.val ∧ i.val ≤ d then 1 else 0

private def conePowerCoeff (d : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (d + 1 : ℝ) * conePowerCoeff d n + 1

private lemma conePowerCoeff_ge_nat (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    (n : ℝ) ≤ conePowerCoeff d n := by
  induction n with
  | zero => simp [conePowerCoeff]
  | succ n ih =>
    simp only [conePowerCoeff, Nat.cast_add, Nat.cast_one]
    have hd1 : (2 : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hd
    have hnn : (0 : ℝ) ≤ conePowerCoeff d n := le_trans (Nat.cast_nonneg n) ih
    nlinarith

private lemma hMatrix_coneBoundary_pow {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (hMatrix (coneBoundaryTriangulation d hd)) ^ n =
      1 + conePowerCoeff d n • conePerturbMatrix d := by
  have hH_eq : hMatrix (coneBoundaryTriangulation d hd) = 1 + conePerturbMatrix d := by
    ext i j
    rw [hMatrix_coneBoundaryTriangulation hd, Matrix.add_apply, Matrix.one_apply,
      conePerturbMatrix, Matrix.of_apply]
  have hP_sq : conePerturbMatrix d * conePerturbMatrix d = (d : ℝ) • conePerturbMatrix d := by
    ext i j
    simp only [Matrix.mul_apply, conePerturbMatrix, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hi : 1 ≤ i.val ∧ i.val ≤ d
    · simp only [ite_eq_left hi, one_mul, mul_one]
      rw [Finset.sum_boole]
      have heq_f : (Finset.univ.filter fun k : Fin (d + 2) ↦ 1 ≤ k.val ∧ k.val ≤ d).card =
          (Finset.Icc 1 d).card := Finset.card_bij (fun k _ ↦ k.val)
        (fun k hk ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, by have := Finset.mem_Icc.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hm⟩, rfl⟩)
      rw [heq_f, Nat.card_Icc]; simp
    · simp [ite_eq_right hi]
  rw [hH_eq]
  induction n with
  | zero => simp [conePowerCoeff]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.smul_mul, hP_sq, smul_smul, conePowerCoeff]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- For every `d ≥ 2`, the `h`-transformation matrix `H_F` of `coneBoundaryTriangulation d` has
negative `2 × 2` minor `-1` on rows `(1, 2)` and columns `(2, 3)`, so `H_F` is not `TP_2`;
moreover, the powers `H_F ^ n` have `2 × 2` minors `-conePowerCoeff d n ≤ -n` tending to `-∞`. -/
theorem not_isTotallyNonnegOfOrder_two_coneBoundaryTriangulation {d : ℕ} (hd : 2 ≤ d) :
    let F := coneBoundaryTriangulation d (by omega)
    (hMatrix F).pairMinor (⟨1, by omega⟩, ⟨2, by omega⟩) (⟨2, by omega⟩, ⟨3, by omega⟩) = -1 ∧
      ¬ (hMatrix F).IsTotallyNonnegOfOrder 2 ∧
      ∀ M : ℝ, ∃ n : ℕ,
        ((hMatrix F) ^ n).pairMinor (⟨1, by omega⟩, ⟨2, by omega⟩)
          (⟨2, by omega⟩, ⟨3, by omega⟩) < -M := by
  have hd1 : 1 ≤ d := by omega
  let F := coneBoundaryTriangulation d hd1
  let r₁ : Fin (d + 2) := ⟨1, by omega⟩
  let r₂ : Fin (d + 2) := ⟨2, by omega⟩
  let c₁ : Fin (d + 2) := ⟨2, by omega⟩
  let c₂ : Fin (d + 2) := ⟨3, by omega⟩
  have hr1_bd : 1 ≤ r₁.val ∧ r₁.val ≤ d := ⟨le_rfl, by simp [r₁]; omega⟩
  have hr2_bd : 1 ≤ r₂.val ∧ r₂.val ≤ d := ⟨by simp [r₂], hd⟩
  have hpm1 : (hMatrix F).pairMinor (r₁, r₂) (c₁, c₂) = -1 := by
    rw [Matrix.pairMinor_eq, hMatrix_coneBoundaryTriangulation hd1,
      hMatrix_coneBoundaryTriangulation hd1, hMatrix_coneBoundaryTriangulation hd1,
      hMatrix_coneBoundaryTriangulation hd1,
      ite_eq_left (c := 1 ≤ r₁.val ∧ r₁.val ≤ d) hr1_bd,
      ite_eq_left (c := 1 ≤ r₂.val ∧ r₂.val ≤ d) hr2_bd]
    simp only [r₁, r₂, c₁, c₂, Fin.ext_iff]
    norm_num
  refine ⟨hpm1, fun htp ↦ ?_, fun M ↦ ?_⟩
  · have hnn := pairMinor_nonneg_of_isTotallyNonnegOfOrder_two htp
      (show r₁ < r₂ by simp [r₁, r₂, Fin.lt_def])
      (show c₁ < c₂ by simp [c₁, c₂, Fin.lt_def])
    linarith
  · let n : ℕ := Nat.ceil (max M 0) + 1
    refine ⟨n, ?_⟩
    have hpm_pow : ((hMatrix F) ^ n).pairMinor (r₁, r₂) (c₁, c₂) = -conePowerCoeff d n := by
      rw [Matrix.pairMinor_eq, hMatrix_coneBoundary_pow hd1 n]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, conePerturbMatrix,
        Matrix.of_apply, smul_eq_mul, r₁, r₂, c₁, c₂, Fin.ext_iff, hd, hd1]
      norm_num
      ring
    rw [hpm_pow]
    have hge := conePowerCoeff_ge_nat d hd1 n
    have hceil : M ≤ Nat.ceil (max M 0) :=
      le_trans (le_max_left M 0) (Nat.le_ceil _)
    have hn_gt : M < (n : ℝ) := by
      simp only [n, Nat.cast_add, Nat.cast_one]; linarith
    linarith

end ConeBoundaryExample

end Papers.arxiv_2404_03500
