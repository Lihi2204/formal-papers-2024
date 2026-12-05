module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević,
   "Hyers-Ulam stability for finite-dimensional nonautonomous dynamics",
   arXiv:2401.04516 (v1), https://arxiv.org/abs/2401.04516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2401_04516.DiscreteAdmissibility

/-!
# Discrete-Time Backward Half-Line Exponential Dichotomy

This module constructs an exponential dichotomy on the backward discrete half-line
$\mathbb{Z}^- = (-\infty, 0] \cap \mathbb{Z}$ from Hyers–Ulam stability, uniqueness of the
bounded backward zero solution, and a complement of the unstable subspace in a finite-dimensional
real normed space.

## Main declarations

- `hasDiscreteExpDichotomyOn_Iic_of_isCompl`: Hyers–Ulam stability,
  `HasUniqueBackwardBoundedZero A`, and a complement `Z'` of `discreteUnstableSubspace A` yield an
  exponential dichotomy on `Set.Iic 0` with initial range `Z'` and initial kernel
  `discreteUnstableSubspace A`.

## Source correspondence

Corresponds to the backward half-line admissibility-to-dichotomy bridge in Section 2 (via the
unlabelled backward half-line lemma on $\mathbb{Z}^-$ and Henry / Sasu–Sasu) of Davor Dragičević,
*Hyers-Ulam stability for finite-dimensional nonautonomous dynamics* (`arXiv:2401.04516v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_04516

open Dynamics Filter Set Topology
open scoped BoundedContinuousFunction

/-! ### Backward half-line admissibility to exponential dichotomy on $\mathbb{Z}^-$ -/

section DichotomyIic

section SubspacesIic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def discreteZ'SubspaceAt (A : ℤ → E →L[ℝ] E) (Z' : Submodule ℝ E) (n : ℤ) :
    Submodule ℝ E :=
  Z'.comap (discreteCocycle A 0 n : E →ₗ[ℝ] E)

private def discreteUnstableSubspaceAt (A : ℤ → E →L[ℝ] E) (n : ℤ) : Submodule ℝ E where
  carrier := {v : E | ∃ x : ℤ → E, x n = v ∧ (∀ k : ℤ, k ≤ n - 1 → x (k + 1) = A k (x k)) ∧
    ∃ C : ℝ, ∀ k : ℤ, k ≤ n → ‖x k‖ ≤ C}
  add_mem' := by
    rintro u v ⟨xu, hxu0, hxustep, Cu, hCu⟩ ⟨xv, hxv0, hxvstep, Cv, hCv⟩
    exact ⟨fun k ↦ xu k + xv k, by simp [hxu0, hxv0], fun k hk ↦ by
      simp [hxustep k hk, hxvstep k hk, map_add],
      Cu + Cv, fun k hk ↦ (norm_add_le _ _).trans (add_le_add (hCu k hk) (hCv k hk))⟩
  zero_mem' := ⟨0, rfl, fun _ _ ↦ by simp, 0, fun _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c v ⟨x, hx0, hxstep, C, hC⟩
    exact ⟨fun k ↦ c • x k, by simp [hx0], fun k hk ↦ by simp [hxstep k hk, map_smul],
      ‖c‖ * C, fun k hk ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC k hk) (norm_nonneg c)⟩

private lemma step_mem_discreteZ'SubspaceAt {A : ℤ → E →L[ℝ] E} {Z' : Submodule ℝ E} {n : ℤ}
    (hn : n ≤ -1) {v : E} (hv : v ∈ discreteZ'SubspaceAt A Z' n) :
    A n v ∈ discreteZ'SubspaceAt A Z' (n + 1) := by
  change discreteCocycle A 0 (n + 1) (A n v) ∈ Z'
  have h1 := DFunLike.congr_fun (discreteCocycle_succ_right A (by omega : n + 1 ≤ 0)) v
  rw [ContinuousLinearMap.comp_apply] at h1; rw [h1]; exact hv

private lemma step_mem_discreteUnstableSubspaceAt {A : ℤ → E →L[ℝ] E} {n : ℤ} {v : E}
    (hv : v ∈ discreteUnstableSubspaceAt A n) :
    A n v ∈ discreteUnstableSubspaceAt A (n + 1) := by
  rcases hv with ⟨x, hxn, hxstep, C, hC⟩
  let x' : ℤ → E := fun k ↦ if k ≤ n then x k else A n v
  refine ⟨x', by simp [x', show ¬ (n + 1 ≤ n) by omega], fun k _ ↦ ?_,
    max C ‖A n v‖, fun k _ ↦ ?_⟩
  · by_cases hkn : k ≤ n - 1
    · simp only [x', show k + 1 ≤ n by omega, show k ≤ n by omega, ↓reduceIte, hxstep k hkn]
    · have hkeq : k = n := by omega
      subst hkeq; simp only [x', show ¬ (k + 1 ≤ k) by omega, le_refl, ↓reduceIte, hxn]
  · by_cases hkn : k ≤ n
    · simp only [x', hkn, ↓reduceIte]; exact (hC k hkn).trans (le_max_left _ _)
    · simp only [x', hkn, ↓reduceIte]; exact le_max_right _ _

end SubspacesIic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isCompl_discreteZ'SubspaceAt_discreteUnstableSubspaceAt {A : ℤ → E →L[ℝ] E}
    {Z' : Submodule ℝ E} (hHU : IsDiscreteHyersUlamStable A)
    (huniq0 : HasUniqueBackwardBoundedZero A)
    (hcompl : IsCompl Z' (discreteUnstableSubspace A)) {n : ℤ} (hn : n ≤ 0) :
    IsCompl (discreteZ'SubspaceAt A Z' n) (discreteUnstableSubspaceAt A n) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]; rintro v ⟨hvZ', ⟨x, hxn, hxstep, C, hC⟩⟩
    let y : ℤ → E := fun k ↦ if k ≤ n then x k else discreteCocycle A k n v
    have hy0_eq : y 0 = discreteCocycle A 0 n v := by
      rcases eq_or_lt_of_le hn with rfl | hnneg
      · simp [y, hxn]
      · simp [y, show ¬ ((0 : ℤ) ≤ n) by omega]
    have hy_step : ∀ k : ℤ, k ≤ -1 → y (k + 1) = A k (y k) := fun k hk ↦ by
      by_cases hk1 : k + 1 ≤ n
      · simp only [y, hk1, show k ≤ n by omega, ↓reduceIte, hxstep k (by omega)]
      · by_cases hkn : k = n
        · subst hkn
          simp only [y, show ¬ (k + 1 ≤ k) by omega, le_refl, ↓reduceIte,
            discreteCocycle_succ_self, hxn]
        · simp only [y, hk1, show ¬ (k ≤ n) by omega, ↓reduceIte,
            discreteCocycle_succ_left A (by omega : n ≤ k), ContinuousLinearMap.comp_apply]
    obtain ⟨C₀, hC₀⟩ := bdd_of_support_Icc
      (fun k : ℤ ↦ if n < k ∧ k ≤ 0 then discreteCocycle A k n v else 0) (n + 1) 0
      fun k hk ↦ by simp [show ¬ (n < k ∧ k ≤ 0) by omega]
    have hy_bd : ∃ C' : ℝ, ∀ k : ℤ, k ≤ 0 → ‖y k‖ ≤ C' := ⟨max C C₀, fun k hk ↦ by
      by_cases hkn : k ≤ n
      · simp only [y, hkn, ↓reduceIte]; exact (hC k hkn).trans (le_max_left _ _)
      · simp only [y, hkn, ↓reduceIte]
        have h1 := hC₀ k
        simp only [show n < k ∧ k ≤ 0 by omega, and_self, ↓reduceIte] at h1
        exact h1.trans (le_max_right _ _)⟩
    have hy0_zero : y 0 = 0 := by
      have hmem : y 0 ∈ Z' ⊓ discreteUnstableSubspace A :=
        ⟨hy0_eq ▸ hvZ', mem_discreteUnstableSubspace_iff.mpr ⟨y, rfl, hy_step, hy_bd⟩⟩
      rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hyn := huniq0 y hy0_zero hy_step hy_bd n hn; simpa [y, hxn] using hyn
  · rw [eq_top_iff]; intro v _
    let w : ℤ → E := fun k ↦ if k = n - 1 then v else 0
    obtain ⟨x, ⟨_, hx0, ⟨Cx, hCx⟩, hxstep⟩, _⟩ :=
      existsUnique_bounded_inhomogeneous_Iic_of_isCompl hHU huniq0 hcompl w ⟨‖v‖, fun k _ ↦ by
        by_cases hk : k = n - 1 <;> simp [w, hk]⟩
    have hxn_Z' : x n ∈ discreteZ'SubspaceAt A Z' n := by
      change discreteCocycle A 0 n (x n) ∈ Z'
      have hcoc : x 0 = discreteCocycle A 0 n (x n) :=
        discreteCocycle_apply_eq_of_step (fun k hk1 _ ↦ by
          simpa [w, show k ≠ n - 1 by omega] using hxstep k (by omega)) hn
      rwa [← hcoc]
    have hxnm1_U : x (n - 1) ∈ discreteUnstableSubspaceAt A (n - 1) :=
      ⟨x, rfl, fun k hk ↦ by simpa [w, show k ≠ n - 1 by omega] using hxstep k (by omega),
        Cx, fun k hk ↦ hCx k (by omega)⟩
    have hv_eq : v = x n + -(A (n - 1) (x (n - 1))) := by
      have hstep := hxstep (n - 1) (by omega)
      simp only [show n - 1 + 1 = n by omega, w, ↓reduceIte] at hstep; rw [hstep]; abel
    have hstep_mem : A (n - 1) (x (n - 1)) ∈ discreteUnstableSubspaceAt A n := by
      have h1 := step_mem_discreteUnstableSubspaceAt hxnm1_U
      rwa [show n - 1 + 1 = n by omega] at h1
    rw [hv_eq]; exact Submodule.add_mem_sup hxn_Z' (Submodule.neg_mem _ hstep_mem)

private noncomputable def dichotomyProjIic (A : ℤ → E →L[ℝ] E) (Z' : Submodule ℝ E)
    (hHU : IsDiscreteHyersUlamStable A) (huniq0 : HasUniqueBackwardBoundedZero A)
    (hcompl : IsCompl Z' (discreteUnstableSubspace A)) (n : ℤ) : E →L[ℝ] E :=
  if hn : n ≤ 0 then
    submoduleProjCLM (isCompl_discreteZ'SubspaceAt_discreteUnstableSubspaceAt hHU huniq0 hcompl hn)
  else 0

omit [FiniteDimensional ℝ E] in
private lemma greenOpIic_singleNat_formula {A : ℤ → E →L[ℝ] E} {Z' : Submodule ℝ E}
    {P : ℤ → E →L[ℝ] E} {G : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)}
    (hrange : ∀ n : ℤ, n ≤ 0 → LinearMap.range (P n : E →ₗ[ℝ] E) = discreteZ'SubspaceAt A Z' n)
    (hker : ∀ n : ℤ, n ≤ 0 → LinearMap.ker (P n : E →ₗ[ℝ] E) = discreteUnstableSubspaceAt A n)
    (hidem : ∀ n : ℤ, n ≤ 0 → IsIdempotentElem (P n))
    (hcomm : ∀ n : ℤ, n ≤ -1 → (P (n + 1)).comp (A n) = (A n).comp (P n))
    (hiso : ∀ n : ℤ, n ≤ -1 → Dynamics.IsKerIsomorphism (A n) (P n) (P (n + 1)))
    (hG_eq : ∀ f g : ℕ →ᵇ E, g 0 ∈ Z' →
      (∀ k : ℕ, g k = A (-(k : ℤ) - 1) (g (k + 1)) + f k) → G f = g)
    (m : ℕ) (v : E) (k : ℕ) :
    G (singleNat m v) k =
      if k ≤ m then discreteCocycle A (-(k : ℤ)) (-(m : ℤ)) (P (-(m : ℤ)) v)
      else - discreteCocycleBack A P (-(k : ℤ)) (-(m : ℤ)) v := by
  have hm0 : -(m : ℤ) ≤ 0 := by omega
  have hiso_all : ∀ a b : ℤ, a ≤ 0 → b ≤ 0 → a ≤ b →
      Dynamics.IsKerIsomorphism (discreteCocycle A b a) (P a) (P b) :=
    fun a b ha hb hab ↦ discreteCocycle_isKerIsomorphism_of_ordConnected
      (fun r _ hr1 ↦ hiso r (by have := Set.mem_Iic.mp hr1; omega))
      (Set.mem_Iic.mpr ha) (Set.mem_Iic.mpr hb) hab
  obtain ⟨C₁, hC₁⟩ := bdd_of_support_Icc
    (fun j : ℤ ↦ if 0 ≤ j ∧ j ≤ m then
      discreteCocycle A (-j) (-(m : ℤ)) (P (-(m : ℤ)) v) else 0)
    0 m (fun j hj ↦ by simp [show ¬ (0 ≤ j ∧ j ≤ m) by omega])
  have hubd : (ContinuousLinearMap.id ℝ E - P (-(m : ℤ))) v ∈
      discreteUnstableSubspaceAt A (-(m : ℤ)) := by
    rw [← hker _ hm0, LinearMap.mem_ker]
    change P (-(m : ℤ)) (v - P (-(m : ℤ)) v) = 0
    have hidem_m : P (-(m : ℤ)) (P (-(m : ℤ)) v) = P (-(m : ℤ)) v :=
      DFunLike.congr_fun (hidem _ hm0).eq v
    rw [map_sub, hidem_m, sub_self]
  rcases hubd with ⟨t, htm, htstep, C₂, hC₂⟩
  let gFun : ℕ → E := fun j ↦
    if j ≤ m then discreteCocycle A (-(j : ℤ)) (-(m : ℤ)) (P (-(m : ℤ)) v)
    else - discreteCocycleBack A P (-(j : ℤ)) (-(m : ℤ)) v
  let g : ℕ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    gFun (max C₁ C₂) fun j ↦ by
      dsimp only [gFun]
      by_cases hj : j ≤ m
      · simp only [hj, ↓reduceIte]
        have h1 := hC₁ (j : ℤ)
        simp only [show (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (m : ℤ) by omega, and_self,
          ↓reduceIte] at h1
        exact h1.trans (le_max_left _ _)
      · simp only [hj, ↓reduceIte, norm_neg]
        have hjm : -(j : ℤ) ≤ -(m : ℤ) := by omega
        have ht_ker : t (-(j : ℤ)) ∈ LinearMap.ker (P (-(j : ℤ)) : E →ₗ[ℝ] E) := by
          rw [hker _ (by omega)]
          exact ⟨t, rfl, fun r hr ↦ htstep r (by omega), C₂, fun r hr ↦ hC₂ r (by omega)⟩
        have hcoc_t : discreteCocycle A (-(m : ℤ)) (-(j : ℤ)) (t (-(j : ℤ))) =
            (ContinuousLinearMap.id ℝ E - P (-(m : ℤ))) v := by
          rw [← htm]; exact (discreteCocycle_apply_eq_of_step (fun r _ hr2 ↦
            htstep r (by omega)) hjm).symm
        have hcomm_jm := discreteCocycle_commute_proj_of_ordConnected
          (fun r _ hr1 ↦ hcomm r (by have := Set.mem_Iic.mp hr1; omega))
          (Set.mem_Iic.mpr (by omega : -(j : ℤ) ≤ 0)) (Set.mem_Iic.mpr hm0) hjm
        have hback1 := discreteCocycleBack_apply_discreteCocycle_of_mem_ker hjm
          (hidem _ hm0) (hiso_all (-(j : ℤ)) (-(m : ℤ)) (by omega) hm0 hjm) hcomm_jm ht_ker
        have hback2 := DFunLike.congr_fun (discreteCocycleBack_comp_id_sub_proj hjm
          (hidem _ hm0) (hiso_all (-(j : ℤ)) (-(m : ℤ)) (by omega) hm0 hjm)) v
        rw [hcoc_t, ← ContinuousLinearMap.comp_apply, hback2] at hback1
        rw [hback1]; exact (hC₂ (-(j : ℤ)) hjm).trans (le_max_right _ _)
  have hG_sing : G (singleNat m v) = g := by
    refine hG_eq (singleNat m v) g ?_ fun r ↦ ?_
    · change gFun 0 ∈ Z'; simp only [gFun, Nat.zero_le, ↓reduceIte]
      have hmem : P (-(m : ℤ)) v ∈ discreteZ'SubspaceAt A Z' (-(m : ℤ)) := by
        rw [← hrange _ hm0]; exact LinearMap.mem_range_self _ v
      exact hmem
    · change gFun r = A (-(r : ℤ) - 1) (gFun (r + 1)) + singleNat m v r
      dsimp only [gFun]; rw [singleNat_apply]
      have hr1_eq : -((r + 1 : ℕ) : ℤ) = -(r : ℤ) - 1 := by push_cast; ring
      have hsucc : discreteCocycle A (-(r : ℤ)) (-(r : ℤ) - 1) = A (-(r : ℤ) - 1) := by
        nth_rw 1 [show -(r : ℤ) = (-(r : ℤ) - 1) + 1 by ring]
        exact discreteCocycle_succ_self A (-(r : ℤ) - 1)
      by_cases hrm1 : r + 1 ≤ m
      · simp only [hrm1, show r ≤ m by omega, show r ≠ m by omega, ↓reduceIte, add_zero, hr1_eq]
        have h1 := discreteCocycle_succ_left A (by omega : -(m : ℤ) ≤ -(r : ℤ) - 1)
        rw [show -(r : ℤ) - 1 + 1 = -(r : ℤ) by ring] at h1
        rw [h1, ContinuousLinearMap.comp_apply]
      · by_cases hrm : r = m
        · subst hrm
          simp only [le_rfl, show ¬ (r + 1 ≤ r) by omega, ↓reduceIte, discreteCocycle_self,
            ContinuousLinearMap.id_apply, map_neg, hr1_eq]
          have hcomp := discreteCocycle_comp_discreteCocycleBack
            (by omega : -(r : ℤ) - 1 ≤ -(r : ℤ)) (hidem _ hm0)
            (hiso_all (-(r : ℤ) - 1) (-(r : ℤ)) (by omega) hm0 (by omega))
          rw [hsucc] at hcomp
          have h1 := DFunLike.congr_fun hcomp v
          simp only [ContinuousLinearMap.comp_apply, sub_apply,
            ContinuousLinearMap.id_apply] at h1
          rw [h1]; abel
        · simp only [hrm1, show ¬ (r ≤ m) by omega, hrm, ↓reduceIte, add_zero, map_neg, hr1_eq]
          have hr1_le : -(r : ℤ) - 1 ≤ -(r : ℤ) := by omega
          have hcomp_back := discreteCocycleBack_comp hr1_le (by omega : -(r : ℤ) ≤ -(m : ℤ))
            (hidem _ (by omega)) (hidem _ hm0)
            (hiso_all (-(r : ℤ) - 1) (-(r : ℤ)) (by omega) (by omega) hr1_le)
            (hiso_all (-(r : ℤ)) (-(m : ℤ)) (by omega) hm0 (by omega))
          have hleft := discreteCocycle_comp_discreteCocycleBack hr1_le
            (hidem _ (by omega))
            (hiso_all (-(r : ℤ) - 1) (-(r : ℤ)) (by omega) (by omega) hr1_le)
          rw [hsucc] at hleft
          have hker_r : P (-(r : ℤ)) (discreteCocycleBack A P (-(r : ℤ)) (-(m : ℤ)) v) = 0 :=
            discreteCocycleBack_apply_mem_ker (by omega : -(r : ℤ) ≤ -(m : ℤ))
              (hidem _ hm0) (hiso_all (-(r : ℤ)) (-(m : ℤ)) (by omega) hm0 (by omega)) v
          have h1 := DFunLike.congr_fun hleft (discreteCocycleBack A P (-(r : ℤ)) (-(m : ℤ)) v)
          have h2 := DFunLike.congr_fun hcomp_back v
          simp only [ContinuousLinearMap.comp_apply, sub_apply,
            ContinuousLinearMap.id_apply] at h1 h2
          rw [h2, hker_r, sub_zero] at h1; exact congrArg Neg.neg h1.symm
  rw [hG_sing]; rfl

omit [FiniteDimensional ℝ E] in
private lemma dichotomyOn_Iic_of_green {A : ℤ → E →L[ℝ] E}
    (P : ℤ → E →L[ℝ] E) (G : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E))
    (hidem : ∀ n : ℤ, n ≤ 0 → IsIdempotentElem (P n))
    (hcomm : ∀ n : ℤ, n ≤ -1 → (P (n + 1)).comp (A n) = (A n).comp (P n))
    (hiso : ∀ n : ℤ, n ≤ -1 → Dynamics.IsKerIsomorphism (A n) (P n) (P (n + 1)))
    (hG_sing : ∀ (m : ℕ) (v : E) (k : ℕ), G (singleNat m v) k =
      if k ≤ m then discreteCocycle A (-(k : ℤ)) (-(m : ℤ)) (P (-(m : ℤ)) v)
      else - discreteCocycleBack A P (-(k : ℤ)) (-(m : ℤ)) v) :
    HasDiscreteExpDichotomyOn (Set.Iic 0) A P := by
  let M : ℝ := max ‖G‖ 1
  let K₁ : ℝ := max M 2
  let K₂ : ℝ := max (M + 1) 2
  let lam₁ : ℝ := Real.log (K₁ / (K₁ - 1))
  let lam₂ : ℝ := Real.log (K₂ / (K₂ - 1))
  let D : ℝ := max (K₁ * Real.exp lam₁ * M) (K₂ * (1 + M))
  let lam : ℝ := min lam₁ lam₂
  have hK₁ : 2 ≤ K₁ := le_max_right _ _
  have hK₂ : 2 ≤ K₂ := le_max_right _ _
  have hlam₁_pos : 0 < lam₁ := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hlam₂_pos : 0 < lam₂ := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hlam_pos : 0 < lam := lt_min hlam₁_pos hlam₂_pos
  have hiso_all : ∀ a b : ℤ, a ≤ 0 → b ≤ 0 → a ≤ b →
      Dynamics.IsKerIsomorphism (discreteCocycle A b a) (P a) (P b) :=
    fun a b ha hb hab ↦ discreteCocycle_isKerIsomorphism_of_ordConnected
      (fun r _ hr1 ↦ hiso r (by have := Set.mem_Iic.mp hr1; omega))
      (Set.mem_Iic.mpr ha) (Set.mem_Iic.mpr hb) hab
  have hP_bd : ∀ n : ℤ, n ≤ 0 → ‖P n‖ ≤ M := fun n hn ↦ by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    rw [show n = -(m : ℤ) by omega]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have heq : P (-(m : ℤ)) v = G (singleNat m v) m := by
      rw [hG_sing, ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl)]; simp [discreteCocycle_self]
    rw [heq]
    calc ‖G (singleNat m v) m‖ ≤ ‖G‖ * ‖singleNat m v‖ :=
          ((G (singleNat m v)).norm_coe_le_norm m).trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ M * ‖v‖ := mul_le_mul (le_max_left _ _) (norm_singleNat_le m v)
          (norm_nonneg _) (by positivity)
  have hAP_bd : ∀ n : ℤ, n ≤ -1 → ‖(A n).comp (P n)‖ ≤ M := fun n hn ↦ by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
    rw [show n = -((m + 1 : ℕ) : ℤ) by omega]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have heq : ((A (-((m + 1 : ℕ) : ℤ))).comp (P (-((m + 1 : ℕ) : ℤ)))) v =
        G (singleNat (m + 1) v) m := by
      rw [hG_sing, ite_eq_left_iff.mpr fun h ↦ by omega, ContinuousLinearMap.comp_apply,
        show -(m : ℤ) = (-((m + 1 : ℕ) : ℤ)) + 1 by push_cast; ring, discreteCocycle_succ_self]
    rw [heq]
    calc ‖G (singleNat (m + 1) v) m‖ ≤ ‖G‖ * ‖singleNat (m + 1) v‖ :=
          ((G (singleNat (m + 1) v)).norm_coe_le_norm m).trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ M * ‖v‖ := mul_le_mul (le_max_left _ _) (norm_singleNat_le (m + 1) v)
          (norm_nonneg _) (by positivity)
  refine ⟨D, lam, hD_pos, hlam_pos, fun n hn ↦ hidem n hn,
    fun n _ hn1 ↦ ⟨hcomm n (by have := Set.mem_Iic.mp hn1; omega),
      hiso n (by have := Set.mem_Iic.mp hn1; omega)⟩,
    fun m hm n hn hnm ↦ ?_, fun m hm n hn hmn ↦ ?_⟩
  · have hm' : m ≤ 0 := Set.mem_Iic.mp hm
    have hn' : n ≤ 0 := Set.mem_Iic.mp hn
    have hmn0 : (0 : ℝ) ≤ ((m - n : ℤ) : ℝ) := Int.cast_nonneg (sub_nonneg.mpr hnm)
    have hexp : Real.exp (-lam₁ * ((m - n : ℤ) : ℝ)) ≤ Real.exp (-lam * ((m - n : ℤ) : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left lam₁ lam₂])
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
    have hmeq : m = -(m₀ : ℤ) := by omega
    have hneq : n = -(m₀ : ℤ) - (d : ℤ) := by omega
    rw [show ((m - n : ℤ) : ℝ) = (d : ℝ) by rw [hmeq, hneq]; push_cast; ring, hneq, hmeq,
      ContinuousLinearMap.comp_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [Nat.cast_zero, sub_zero, discreteCocycle_self, ContinuousLinearMap.id_apply,
        mul_zero, Real.exp_zero, mul_one]
      have h1 : ‖P (-(m₀ : ℤ)) v‖ ≤ M * ‖v‖ := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hP_bd _ (by omega)) (norm_nonneg v))
      have h2 : 1 ≤ K₁ * Real.exp lam₁ := by nlinarith [Real.one_le_exp hlam₁_pos.le]
      calc ‖P (-(m₀ : ℤ)) v‖ ≤ 1 * (M * ‖v‖) := by ring_nf; exact h1
        _ ≤ (K₁ * Real.exp lam₁) * (M * ‖v‖) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (K₁ * Real.exp lam₁ * M) * ‖v‖ := by ring
    · let n₁ : ℤ := -(m₀ : ℤ) - (d : ℤ)
      let a : ℕ → ℝ := fun k ↦ ‖discreteCocycle A (n₁ + (k + 1 : ℕ)) n₁ (P n₁ v)‖
      have hcast_d : n₁ + ((d - 1 + 1 : ℕ) : ℤ) = -(m₀ : ℤ) := by omega
      have hdec := exp_decay_of_green_partial G a (d - 1) (M * ‖v‖) (by positivity)
        (fun _ _ ↦ norm_nonneg _)
        (by
          dsimp only [a]
          rw [show n₁ + ((0 + 1 : ℕ) : ℤ) = n₁ + 1 by push_cast; ring,
            discreteCocycle_succ_self, ← ContinuousLinearMap.comp_apply]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hAP_bd _ (by omega)) (norm_nonneg v)))
        (fun k hkd hk0 ↦ by
          dsimp only [a] at hk0 ⊢
          have hcomp := DFunLike.congr_fun (discreteCocycle_comp A
            (by omega : n₁ + (k + 1 : ℕ) ≤ n₁ + (d - 1 + 1 : ℕ))
            (by omega : n₁ ≤ n₁ + (k + 1 : ℕ))).symm (P n₁ v)
          rw [hcomp, ContinuousLinearMap.comp_apply, norm_eq_zero.mp hk0, map_zero, norm_zero])
        (fun r hr1 hrd ha'_pos ↦ by
          let u : ℕ → E := fun i ↦ (a i)⁻¹ • discreteCocycle A (n₁ + (i + 1 : ℕ)) n₁ (P n₁ v)
          refine ⟨Finset.range (r + 1), fun i ↦ m₀ + d - 1 - i, u, m₀ + d - (r + 1),
            fun i₁ hi₁ i₂ hi₂ h ↦ by
              simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂; dsimp only at h; omega,
            fun i hi ↦ ?_, ?_⟩
          · simp only [Finset.mem_range] at hi
            have hai : 0 < a i := ha'_pos i (by omega)
            simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hai]
            exact (inv_mul_cancel₀ hai.ne').le
          · have hGf_eq : G (∑ i ∈ Finset.range (r + 1), singleNat (m₀ + d - 1 - i) (u i))
                (m₀ + d - (r + 1)) =
                (∑ i ∈ Finset.range (r + 1), (a i)⁻¹) •
                  discreteCocycle A (n₁ + (r + 1 : ℕ)) n₁ (P n₁ v) := by
              rw [map_sum G, FunLike.coe_sum, Finset.sum_apply, Finset.sum_smul]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp only [Finset.mem_range] at hi
              rw [hG_sing, ite_eq_left_iff.mpr fun h ↦ by omega]
              have hid_eq : -((m₀ + d - 1 - i : ℕ) : ℤ) = n₁ + (i + 1 : ℕ) := by omega
              have hj_eq : -((m₀ + d - (r + 1) : ℕ) : ℤ) = n₁ + (r + 1 : ℕ) := by omega
              rw [hid_eq, hj_eq]
              have h1 := DFunLike.congr_fun (discreteCocycle_commute_proj_of_ordConnected
                (fun j _ hj1 ↦ hcomm j (by have := Set.mem_Iic.mp hj1; omega))
                (Set.mem_Iic.mpr (by omega : n₁ ≤ 0))
                (Set.mem_Iic.mpr (by omega : n₁ + (i + 1 : ℕ) ≤ 0)) (by omega)) (P n₁ v)
              have hidem0 : P n₁ (P n₁ v) = P n₁ v :=
                DFunLike.congr_fun (hidem n₁ (by omega)).eq v
              simp only [ContinuousLinearMap.comp_apply] at h1; rw [hidem0] at h1
              have hcomp := DFunLike.congr_fun (discreteCocycle_comp A
                (by omega : n₁ + (i + 1 : ℕ) ≤ n₁ + (r + 1 : ℕ))
                (by omega : n₁ ≤ n₁ + (i + 1 : ℕ))) (P n₁ v)
              simp only [u, map_smul, h1]
              rw [← ContinuousLinearMap.comp_apply, hcomp]
            rw [hGf_eq, norm_smul,
              Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (norm_nonneg _))])
      have hexp_shift : Real.exp (-lam₁ * ((d - 1 : ℕ) : ℝ)) =
          Real.exp lam₁ * Real.exp (-lam₁ * (d : ℝ)) := by
        rw [← Real.exp_add]; congr 1
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd_pos
        rw [hcast]; ring
      calc ‖discreteCocycle A (-(m₀ : ℤ)) (-(m₀ : ℤ) - (d : ℤ)) (P (-(m₀ : ℤ) - (d : ℤ)) v)‖
          = a (d - 1) := by dsimp only [a, n₁]; rw [hcast_d]
        _ ≤ K₁ * Real.exp (-lam₁ * ((d - 1 : ℕ) : ℝ)) * (M * ‖v‖) := hdec
        _ = (K₁ * Real.exp lam₁ * M) * Real.exp (-lam₁ * (d : ℝ)) * ‖v‖ := by
            rw [hexp_shift]; ring
  · have hm' : m ≤ 0 := Set.mem_Iic.mp hm
    have hn' : n ≤ 0 := Set.mem_Iic.mp hn
    have hnm0 : (0 : ℝ) ≤ ((n - m : ℤ) : ℝ) := Int.cast_nonneg (sub_nonneg.mpr hmn)
    have hexp : Real.exp (-lam₂ * ((n - m : ℤ) : ℝ)) ≤ Real.exp (-lam * ((n - m : ℤ) : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right lam₁ lam₂])
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    obtain ⟨n₀, hn₀⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn)
    have hneq : n = -(n₀ : ℤ) := by omega
    have hmeq : m = -(n₀ : ℤ) - (d : ℤ) := by omega
    rw [show ((n - m : ℤ) : ℝ) = (d : ℝ) by rw [hneq, hmeq]; push_cast; ring, hmeq, hneq]
    let b : ℕ → ℝ := fun j ↦ ‖discreteCocycleBack A P (-(n₀ : ℤ) - j) (-(n₀ : ℤ)) v‖
    have hdec := exp_decay_of_green_partial_plus_one G b d ((1 + M) * ‖v‖) (by positivity)
      (fun _ _ ↦ norm_nonneg _)
      (by
        dsimp only [b]
        rw [Nat.cast_zero, sub_zero, discreteCocycleBack_self (hidem _ (by omega))]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg v))).trans
          (mul_le_mul_of_nonneg_right (add_le_add ContinuousLinearMap.norm_id_le
            (hP_bd _ (by omega))) (norm_nonneg v)))
      (fun j hjd hj0 ↦ by
        dsimp only [b] at hj0 ⊢
        have h1 := DFunLike.congr_fun
          (discreteCocycleBack_comp (by omega : -(n₀ : ℤ) - (d : ℤ) ≤ -(n₀ : ℤ) - j)
            (by omega : -(n₀ : ℤ) - j ≤ -(n₀ : ℤ))
            (hidem _ (by omega)) (hidem _ (by omega))
            (hiso_all (-(n₀ : ℤ) - (d : ℤ)) (-(n₀ : ℤ) - j) (by omega) (by omega) (by omega))
            (hiso_all (-(n₀ : ℤ) - j) (-(n₀ : ℤ)) (by omega) (by omega) (by omega))) v
        rw [← h1, ContinuousLinearMap.comp_apply, norm_eq_zero.mp hj0, map_zero, norm_zero])
      (fun r hr1 hrd hb_pos ↦ by
        let u : ℕ → E := fun i ↦ - (b i)⁻¹ • discreteCocycleBack A P (-(n₀ : ℤ) - i) (-(n₀ : ℤ)) v
        refine ⟨Finset.range r, fun i ↦ n₀ + i, u, n₀ + r,
          fun _ _ _ _ h ↦ by dsimp only at h; omega, fun i hi ↦ ?_, ?_⟩
        · simp only [Finset.mem_range] at hi
          have hbi : 0 < b i := hb_pos i (by omega)
          simp only [u, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hbi]
          exact (inv_mul_cancel₀ hbi.ne').le
        · have hGf_eq : G (∑ i ∈ Finset.range r, singleNat (n₀ + i) (u i)) (n₀ + r) =
              (∑ i ∈ Finset.range r, (b i)⁻¹) •
                discreteCocycleBack A P (-(n₀ : ℤ) - r) (-(n₀ : ℤ)) v := by
            rw [map_sum G, FunLike.coe_sum, Finset.sum_apply, Finset.sum_smul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_range] at hi
            rw [hG_sing, ite_eq_right_iff.mpr fun h ↦ by omega]
            have hi_eq : -((n₀ + i : ℕ) : ℤ) = -(n₀ : ℤ) - i := by push_cast; ring
            have hr_eq : -((n₀ + r : ℕ) : ℤ) = -(n₀ : ℤ) - r := by push_cast; ring
            rw [hi_eq, hr_eq]
            have hcomp_apply := DFunLike.congr_fun
              (discreteCocycleBack_comp (by omega : -(n₀ : ℤ) - r ≤ -(n₀ : ℤ) - i)
                (by omega : -(n₀ : ℤ) - i ≤ -(n₀ : ℤ))
                (hidem _ (by omega)) (hidem _ (by omega))
                (hiso_all (-(n₀ : ℤ) - r) (-(n₀ : ℤ) - i) (by omega) (by omega) (by omega))
                (hiso_all (-(n₀ : ℤ) - i) (-(n₀ : ℤ)) (by omega) (by omega) (by omega))) v
            dsimp only [u]
            rw [neg_smul, map_neg, map_smul, neg_neg, ← ContinuousLinearMap.comp_apply, hcomp_apply]
          rw [hGf_eq, norm_smul,
            Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (norm_nonneg _))])
    change b d ≤ (K₂ * (1 + M)) * Real.exp (-lam₂ * (d : ℝ)) * ‖v‖
    exact hdec.trans_eq (by ring)

/-- In a finite-dimensional real normed space, if `x_{n+1} = A_n x_n` is Hyers–Ulam stable,
satisfies `HasUniqueBackwardBoundedZero A`, and `Z'` complements `discreteUnstableSubspace A`,
then `x_{n+1} = A_n x_n` admits an exponential dichotomy on `ℤ⁻ = Iic 0` whose projection at `0`
has range `Z'` and kernel `discreteUnstableSubspace A`. -/
theorem hasDiscreteExpDichotomyOn_Iic_of_isCompl {A : ℤ → E →L[ℝ] E}
    (hHU : IsDiscreteHyersUlamStable A) (huniq0 : HasUniqueBackwardBoundedZero A)
    {Z' : Submodule ℝ E} (hcompl : IsCompl Z' (discreteUnstableSubspace A)) :
    ∃ P : ℤ → E →L[ℝ] E,
      HasDiscreteExpDichotomyOn (Set.Iic 0) A P ∧
      LinearMap.range (P 0 : E →ₗ[ℝ] E) = Z' ∧
      LinearMap.ker (P 0 : E →ₗ[ℝ] E) = discreteUnstableSubspace A := by
  classical
  have huniq : ∀ f : ℕ →ᵇ E, ∃! g : ℕ →ᵇ E,
      g 0 ∈ Z' ∧ ∀ k : ℕ, g k = A (-(k : ℤ) - 1) (g (k + 1)) + f k := by
    intro f
    let w : ℤ → E := fun k ↦ if k ≤ -1 then f (-k - 1).toNat else 0
    obtain ⟨x, ⟨_, hx0, ⟨Cx, hCx⟩, hx_step⟩, hx_uniq⟩ :=
      existsUnique_bounded_inhomogeneous_Iic_of_isCompl hHU huniq0 hcompl w ⟨‖f‖, fun k hk ↦ by
        simp only [w, hk, ↓reduceIte]; exact f.norm_coe_le_norm (-k - 1).toNat⟩
    let g : ℕ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun k : ℕ ↦ x (-(k : ℤ))) Cx (fun k ↦ hCx (-(k : ℤ)) (by omega))
    refine ⟨g, ⟨hx0, fun k ↦ by
      have hk_le : -(k : ℤ) - 1 ≤ -1 := by omega
      have hwk : w (-(k : ℤ) - 1) = f k := by
        simp only [w, hk_le, ↓reduceIte, show (-(-(k : ℤ) - 1) - 1).toNat = k by omega]
      have hstep := hx_step (-(k : ℤ) - 1) hk_le
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, hwk] at hstep
      change x (-(k : ℤ)) = A (-(k : ℤ) - 1) (x (-((k + 1 : ℕ) : ℤ))) + f k
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring]; exact hstep⟩,
      fun g' ⟨hg'0, hg'_step⟩ ↦ ?_⟩
    let y : ℤ → E := fun k ↦ if k ≤ 0 then g' (-k).toNat else 0
    have hyx : y = x := hx_uniq y ⟨fun k hk ↦ by simp [y, not_le.mpr hk], by simpa [y] using hg'0,
      ⟨‖g'‖, fun k hk ↦ by simp only [y, hk, ↓reduceIte]; exact g'.norm_coe_le_norm (-k).toNat⟩,
      fun k hk ↦ by
        let r : ℕ := (-k - 1).toNat
        have hkeq : k = -(r : ℤ) - 1 := by omega
        have hwk : w k = f r := by simp [w, hk, r]
        have hyk : y k = g' (r + 1) := by
          simp only [y, show k ≤ 0 by omega, ↓reduceIte, show (-k).toNat = r + 1 by omega]
        have hyk1 : y (k + 1) = g' r := by
          simp only [y, show k + 1 ≤ 0 by omega, ↓reduceIte, show (-(k + 1)).toNat = r by omega]
        rw [hyk1, hyk, hwk, hkeq]; exact hg'_step r⟩
    ext k; simpa [y, g, show -(k : ℤ) ≤ 0 by omega] using congrFun hyx (-(k : ℤ))
  have hP_eq : ∀ {n : ℤ} (hn : n ≤ 0), dichotomyProjIic A Z' hHU huniq0 hcompl n =
      submoduleProjCLM
        (isCompl_discreteZ'SubspaceAt_discreteUnstableSubspaceAt hHU huniq0 hcompl hn) :=
    fun hn ↦ by simp only [dichotomyProjIic, hn, ↓reduceDIte]
  have hrange : ∀ n : ℤ, n ≤ 0 →
      LinearMap.range (dichotomyProjIic A Z' hHU huniq0 hcompl n : E →ₗ[ℝ] E) =
        discreteZ'SubspaceAt A Z' n := fun _ hn ↦ by rw [hP_eq hn, range_submoduleProjCLM]
  have hker : ∀ n : ℤ, n ≤ 0 →
      LinearMap.ker (dichotomyProjIic A Z' hHU huniq0 hcompl n : E →ₗ[ℝ] E) =
        discreteUnstableSubspaceAt A n := fun _ hn ↦ by rw [hP_eq hn, ker_submoduleProjCLM]
  have hidem : ∀ n : ℤ, n ≤ 0 →
      IsIdempotentElem (dichotomyProjIic A Z' hHU huniq0 hcompl n) := fun _ hn ↦ by
    rw [hP_eq hn]; exact isIdempotentElem_submoduleProjCLM _
  have hcomm : ∀ n : ℤ, n ≤ -1 →
      (dichotomyProjIic A Z' hHU huniq0 hcompl (n + 1)).comp (A n) =
        (A n).comp (dichotomyProjIic A Z' hHU huniq0 hcompl n) := fun n hn ↦ by
    rw [hP_eq (by omega), hP_eq (by omega)]
    exact submoduleProjCLM_comm_of_invariant _ _
      (fun _ hu ↦ step_mem_discreteZ'SubspaceAt hn hu)
      (fun _ hv ↦ step_mem_discreteUnstableSubspaceAt hv)
  have hiso : ∀ n : ℤ, n ≤ -1 →
      Dynamics.IsKerIsomorphism (A n)
        (dichotomyProjIic A Z' hHU huniq0 hcompl n)
        (dichotomyProjIic A Z' hHU huniq0 hcompl (n + 1)) := fun n hn ↦ by
    let f : discreteUnstableSubspaceAt A n →ₗ[ℝ] discreteUnstableSubspaceAt A (n + 1) :=
      { toFun := fun u ↦ ⟨A n u.1, step_mem_discreteUnstableSubspaceAt u.2⟩
        map_add' := fun u v ↦ Subtype.ext (map_add (A n) u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul (A n) c u.1) }
    have hbij : Function.Bijective f := by
      refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
      · have hsub : A n (u.1 - v.1) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val huv
        rcases (discreteUnstableSubspaceAt A n).sub_mem u.2 v.2 with ⟨x, hxn, hxstep, C, hC⟩
        let y : ℤ → E := fun k ↦ if k ≤ n then x k else 0
        have hy0 : y 0 = 0 := by simp [y, show ¬ ((0 : ℤ) ≤ n) by omega]
        have hystep : ∀ k : ℤ, k ≤ -1 → y (k + 1) = A k (y k) := fun k hk ↦ by
          by_cases hk1 : k + 1 ≤ n
          · simp only [y, hk1, show k ≤ n by omega, ↓reduceIte, hxstep k (by omega)]
          · by_cases hkn : k = n
            · subst hkn; simp [y, hxn, hsub]
            · simp [y, hk1, show ¬ (k ≤ n) by omega]
        have hybd : ∃ C' : ℝ, ∀ k : ℤ, k ≤ 0 → ‖y k‖ ≤ C' := ⟨max C 0, fun k _ ↦ by
          by_cases hkn : k ≤ n
          · simp only [y, hkn, ↓reduceIte]; exact (hC k hkn).trans (le_max_left _ _)
          · simp [y, hkn]⟩
        have hyn := huniq0 y hy0 hystep hybd n (by omega)
        simp only [y, le_refl, ↓reduceIte, hxn] at hyn
        exact Subtype.ext (sub_eq_zero.mp hyn)
      · rcases w.2 with ⟨x, hxn1, hxstep, C, hC⟩
        refine ⟨⟨x n, ⟨x, rfl, fun k hk ↦ hxstep k (by omega), C, fun k hk ↦ hC k (by omega)⟩⟩,
          Subtype.ext ?_⟩
        change A n (x n) = w.1; rw [← hxstep n (by omega), hxn1]
    exact isKerIsomorphism_of_ker_equiv (hker n (by omega)) (hker (n + 1) (by omega))
      (LinearEquiv.ofBijective f hbij) (fun _ ↦ rfl)
  refine ⟨dichotomyProjIic A Z' hHU huniq0 hcompl,
    dichotomyOn_Iic_of_green (dichotomyProjIic A Z' hHU huniq0 hcompl)
      (greenOpOfUnique Z' (fun k ↦ A (-(k : ℤ) - 1)) id (fun k ↦ k + 1) huniq) hidem hcomm hiso
      (greenOpIic_singleNat_formula hrange hker hidem hcomm hiso (greenOpOfUnique_eq huniq)),
    ?_, ?_⟩
  · have h1 := hrange 0 le_rfl
    have hz0 : discreteZ'SubspaceAt A Z' 0 = Z' := by ext u; simp [discreteZ'SubspaceAt]
    rwa [hz0] at h1
  · have h1 := hker 0 le_rfl
    have hu0 : discreteUnstableSubspaceAt A 0 = discreteUnstableSubspace A := by
      ext u; simp [discreteUnstableSubspaceAt, mem_discreteUnstableSubspace_iff]
    rwa [hu0] at h1

end DichotomyIic

end Papers.arxiv_2401_04516
