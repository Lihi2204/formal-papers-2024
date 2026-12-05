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
# Discrete-Time Forward Half-Line Exponential Dichotomy

This module constructs an exponential dichotomy on the forward discrete half-line
$\mathbb{Z}^+ = [0, \infty) \cap \mathbb{Z}$ from Hyers–Ulam stability and a complement of the
stable subspace in a finite-dimensional real normed space.

## Main declarations

- `hasDiscreteExpDichotomyOn_Ici_of_isCompl`: Hyers–Ulam stability and a complement `Z` of
  `discreteStableSubspace A` yield an exponential dichotomy on `Set.Ici 0` with initial range
  `discreteStableSubspace A` and initial kernel `Z`.

## Source correspondence

Corresponds to the forward half-line admissibility-to-dichotomy bridge in Section 2 (via
`\label{L3}` and Henry / Sasu–Sasu) of Davor Dragičević,
*Hyers-Ulam stability for finite-dimensional nonautonomous dynamics* (`arXiv:2401.04516v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_04516

open Dynamics Filter Set Topology
open scoped BoundedContinuousFunction

/-! ### Forward half-line admissibility to exponential dichotomy on $\mathbb{Z}^+$ -/

section DichotomyIci

section SubspacesIci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def discreteStableSubspaceAt (A : ℤ → E →L[ℝ] E) (n : ℤ) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ m : ℤ, n ≤ m → ‖discreteCocycle A m n v‖ ≤ C}
  add_mem' := by
    rintro u v ⟨Cu, hCu⟩ ⟨Cv, hCv⟩
    exact ⟨Cu + Cv, fun m hm ↦ by
      rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hCu m hm) (hCv m hm))⟩
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c v ⟨C, hC⟩
    exact ⟨‖c‖ * C, fun m hm ↦ by
      rw [map_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (hC m hm) (norm_nonneg c)⟩

private def discreteZSubspaceAt (A : ℤ → E →L[ℝ] E) (Z : Submodule ℝ E) (n : ℤ) :
    Submodule ℝ E :=
  Z.map (discreteCocycle A n 0 : E →ₗ[ℝ] E)

private lemma step_mem_discreteStableSubspaceAt {A : ℤ → E →L[ℝ] E} {n : ℤ} {v : E}
    (hv : v ∈ discreteStableSubspaceAt A n) :
    A n v ∈ discreteStableSubspaceAt A (n + 1) := by
  rcases hv with ⟨C, hC⟩
  exact ⟨C, fun m hm ↦ by
    rw [← ContinuousLinearMap.comp_apply, discreteCocycle_succ_right A hm]; exact hC m (by omega)⟩

private lemma step_mem_discreteZSubspaceAt {A : ℤ → E →L[ℝ] E} {Z : Submodule ℝ E} {n : ℤ}
    (hn : 0 ≤ n) {v : E} (hv : v ∈ discreteZSubspaceAt A Z n) :
    A n v ∈ discreteZSubspaceAt A Z (n + 1) := by
  rcases Submodule.mem_map.mp hv with ⟨z, hz, rfl⟩
  refine Submodule.mem_map.mpr ⟨z, hz, ?_⟩
  change discreteCocycle A (n + 1) 0 z = A n (discreteCocycle A n 0 z)
  rw [discreteCocycle_succ_left A hn, ContinuousLinearMap.comp_apply]

end SubspacesIci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isCompl_discreteStableSubspaceAt_discreteZSubspaceAt {A : ℤ → E →L[ℝ] E}
    {Z : Submodule ℝ E} (hHU : IsDiscreteHyersUlamStable A)
    (hcompl : IsCompl (discreteStableSubspace A) Z) {n : ℤ} (hn : 0 ≤ n) :
    IsCompl (discreteStableSubspaceAt A n) (discreteZSubspaceAt A Z n) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]; rintro v ⟨⟨C, hC⟩, hvZ⟩
    rcases Submodule.mem_map.mp hvZ with ⟨z, hz, rfl⟩
    change discreteCocycle A n 0 z = 0
    have hz_S : z ∈ discreteStableSubspace A := by
      let f : ℤ → E := fun m ↦ if 0 ≤ m ∧ m < n then discreteCocycle A m 0 z else 0
      obtain ⟨C₀, hC₀⟩ := bdd_of_support_Icc f 0 (n - 1) fun m hm ↦ by
        simp [f, show ¬ (0 ≤ m ∧ m < n) by omega]
      refine mem_discreteStableSubspace_iff.mpr ⟨max C C₀, fun m hm ↦ ?_⟩
      by_cases hmn : n ≤ m
      · rw [← discreteCocycle_comp A hmn hn, ContinuousLinearMap.comp_apply]
        exact (hC m hmn).trans (le_max_left C C₀)
      · have hfm : f m = discreteCocycle A m 0 z := by simp [f, hm, not_le.mp hmn]
        rw [← hfm]; exact (hC₀ m).trans (le_max_right C C₀)
    have hz0 : z = 0 := by
      have hmem : z ∈ discreteStableSubspace A ⊓ Z := ⟨hz_S, hz⟩
      rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    simp [hz0]
  · rw [eq_top_iff]; intro v _
    rcases eq_or_lt_of_le hn with rfl | hnpos
    · have hs0 : discreteStableSubspaceAt A 0 = discreteStableSubspace A := by
        ext u; simp [discreteStableSubspaceAt, mem_discreteStableSubspace_iff]
      have hz0 : discreteZSubspaceAt A Z 0 = Z := by ext u; simp [discreteZSubspaceAt]
      rw [hs0, hz0, hcompl.sup_eq_top]; exact Submodule.mem_top
    · let w : ℤ → E := fun k ↦ if k = n - 1 then v else 0
      obtain ⟨x, ⟨_, hx0, ⟨Cx, hCx⟩, hx_step⟩, _⟩ :=
        existsUnique_bounded_inhomogeneous_Ici_of_isCompl hHU hcompl w ⟨‖v‖, fun k _ ↦ by
          by_cases hk : k = n - 1 <;> simp [w, hk]⟩
      have hxn_S : x n ∈ discreteStableSubspaceAt A n := ⟨Cx, fun m hm ↦ by
        have hcoc : x m = discreteCocycle A m n (x n) :=
          discreteCocycle_apply_eq_of_step (fun k hk1 _ ↦ by
            simpa [w, show k ≠ n - 1 by omega] using hx_step k (by omega)) hm
        rw [← hcoc]; exact hCx m (by omega)⟩
      have hxnm1 : x (n - 1) = discreteCocycle A (n - 1) 0 (x 0) :=
        discreteCocycle_apply_eq_of_step (fun k hk1 _ ↦ by
          simpa [w, show k ≠ n - 1 by omega] using hx_step k hk1) (by omega)
      have hAxnm1_Z : A (n - 1) (x (n - 1)) ∈ discreteZSubspaceAt A Z n := by
        refine Submodule.mem_map.mpr ⟨x 0, hx0, ?_⟩
        change discreteCocycle A n 0 (x 0) = A (n - 1) (x (n - 1))
        nth_rw 1 [show n = (n - 1) + 1 by omega]
        rw [discreteCocycle_succ_left A (by omega), ContinuousLinearMap.comp_apply, hxnm1]
      have hv_eq : v = x n + -(A (n - 1) (x (n - 1))) := by
        have hstep := hx_step (n - 1) (by omega)
        simp only [show n - 1 + 1 = n by omega, w, ↓reduceIte] at hstep; rw [hstep]; abel
      rw [hv_eq]; exact Submodule.add_mem_sup hxn_S (Submodule.neg_mem _ hAxnm1_Z)

private noncomputable def dichotomyProjIci (A : ℤ → E →L[ℝ] E) (Z : Submodule ℝ E)
    (hHU : IsDiscreteHyersUlamStable A) (hcompl : IsCompl (discreteStableSubspace A) Z)
    (n : ℤ) : E →L[ℝ] E :=
  if hn : 0 ≤ n then
    submoduleProjCLM (isCompl_discreteStableSubspaceAt_discreteZSubspaceAt hHU hcompl hn)
  else 0

omit [FiniteDimensional ℝ E] in
private lemma greenOpIci_singleNat_formula {A : ℤ → E →L[ℝ] E} {Z : Submodule ℝ E}
    {P : ℤ → E →L[ℝ] E} {G : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)}
    (hrange : ∀ n : ℤ, 0 ≤ n → LinearMap.range (P n : E →ₗ[ℝ] E) = discreteStableSubspaceAt A n)
    (hker0 : LinearMap.ker (P 0 : E →ₗ[ℝ] E) = Z)
    (hidem : ∀ n : ℤ, 0 ≤ n → IsIdempotentElem (P n))
    (hiso : ∀ n : ℤ, 0 ≤ n → Dynamics.IsKerIsomorphism (A n) (P n) (P (n + 1)))
    (hG_eq : ∀ f g : ℕ →ᵇ E, g 0 ∈ Z → (∀ k : ℕ, g (k + 1) = A k (g k) + f k) → G f = g)
    (m : ℕ) (v : E) (k : ℕ) :
    G (singleNat m v) k =
      if m + 1 ≤ k then discreteCocycle A k (m + 1) (P (m + 1) v)
      else - discreteCocycleBack A P k (m + 1) v := by
  have hm1 : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
  have hiso_all : ∀ a b : ℤ, 0 ≤ a → a ≤ b →
      Dynamics.IsKerIsomorphism (discreteCocycle A b a) (P a) (P b) :=
    fun a b ha hab ↦ discreteCocycle_isKerIsomorphism_of_ordConnected
      (fun r hr _ ↦ hiso r (Set.mem_Ici.mp hr))
      (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (le_trans ha hab)) hab
  rcases (show P ((m : ℤ) + 1) v ∈ discreteStableSubspaceAt A ((m : ℤ) + 1) by
    rw [← hrange _ hm1]; exact LinearMap.mem_range_self _ v) with ⟨C₁, hC₁⟩
  obtain ⟨C₂, hC₂⟩ := bdd_of_support_Icc
    (fun j : ℤ ↦ if 0 ≤ j ∧ j ≤ m then - discreteCocycleBack A P j ((m : ℤ) + 1) v else 0)
    0 m (fun j hj ↦ by simp [show ¬ (0 ≤ j ∧ j ≤ m) by omega])
  let gFun : ℕ → E := fun j ↦
    if m + 1 ≤ j then discreteCocycle A j ((m : ℤ) + 1) (P ((m : ℤ) + 1) v)
    else - discreteCocycleBack A P j ((m : ℤ) + 1) v
  let g : ℕ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    gFun (max C₁ C₂) fun j ↦ by
      dsimp only [gFun]
      by_cases hj : m + 1 ≤ j
      · simp only [hj, ↓reduceIte]; exact (hC₁ j (by omega)).trans (le_max_left C₁ C₂)
      · simp only [hj, ↓reduceIte]
        have h1 := hC₂ (j : ℤ)
        simp only [show (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (m : ℤ) by omega, and_self,
          ↓reduceIte] at h1
        exact h1.trans (le_max_right C₁ C₂)
  have hG_sing : G (singleNat m v) = g := by
    refine hG_eq (singleNat m v) g ?_ fun j ↦ ?_
    · change gFun 0 ∈ Z; simp only [gFun, show ¬ (m + 1 ≤ 0) by omega, ↓reduceIte]
      exact (SetLike.ext_iff.mp hker0 _).mp ((LinearMap.ker (P 0 : E →ₗ[ℝ] E)).neg_mem
        (discreteCocycleBack_apply_mem_ker hm1 (hidem _ hm1)
          (hiso_all 0 ((m : ℤ) + 1) le_rfl hm1) v))
    · change gFun (j + 1) = A j (gFun j) + singleNat m v j
      dsimp only [gFun]; rw [singleNat_apply]
      by_cases hjm : m + 1 ≤ j
      · simp only [hjm, show m + 1 ≤ j + 1 by omega, show j ≠ m by omega, ↓reduceIte, add_zero]
        push_cast; rw [discreteCocycle_succ_left A (by omega), ContinuousLinearMap.comp_apply]
      · by_cases hjeq : j = m
        · subst hjeq; push_cast
          simp only [le_rfl, show ¬ (j + 1 ≤ j) by omega, ↓reduceIte, discreteCocycle_self,
            ContinuousLinearMap.id_apply, map_neg]
          have hcomp := discreteCocycle_comp_discreteCocycleBack
            (by omega : (j : ℤ) ≤ (j : ℤ) + 1) (hidem _ hm1)
            (hiso_all j ((j : ℤ) + 1) (Int.natCast_nonneg j) (by omega))
          rw [discreteCocycle_succ_self] at hcomp
          have h1 := DFunLike.congr_fun hcomp v
          simp only [ContinuousLinearMap.comp_apply, sub_apply,
            ContinuousLinearMap.id_apply] at h1
          rw [h1]; abel
        · simp only [hjm, show ¬ (m + 1 ≤ j + 1) by omega, hjeq, ↓reduceIte, add_zero, map_neg]
          have hj1 : (0 : ℤ) ≤ (j : ℤ) + 1 := by omega
          have hcomp_back := discreteCocycleBack_comp (by omega : (j : ℤ) ≤ (j : ℤ) + 1)
            (by omega : (j : ℤ) + 1 ≤ (m : ℤ) + 1) (hidem _ hj1) (hidem _ hm1)
            (hiso_all j ((j : ℤ) + 1) (Int.natCast_nonneg j) (by omega))
            (hiso_all ((j : ℤ) + 1) ((m : ℤ) + 1) hj1 (by omega))
          have hleft := discreteCocycle_comp_discreteCocycleBack
            (by omega : (j : ℤ) ≤ (j : ℤ) + 1) (hidem _ hj1)
            (hiso_all j ((j : ℤ) + 1) (Int.natCast_nonneg j) (by omega))
          rw [discreteCocycle_succ_self] at hleft
          have hker : P ((j : ℤ) + 1)
              (discreteCocycleBack A P ((j : ℤ) + 1) ((m : ℤ) + 1) v) = 0 :=
            discreteCocycleBack_apply_mem_ker (by omega : (j : ℤ) + 1 ≤ (m : ℤ) + 1)
              (hidem _ hm1) (hiso_all ((j : ℤ) + 1) ((m : ℤ) + 1) hj1 (by omega)) v
          have h1 := DFunLike.congr_fun hleft
            (discreteCocycleBack A P ((j : ℤ) + 1) ((m : ℤ) + 1) v)
          have h2 := DFunLike.congr_fun hcomp_back v
          simp only [ContinuousLinearMap.comp_apply, sub_apply,
            ContinuousLinearMap.id_apply] at h1 h2
          rw [h2, hker, sub_zero] at h1; exact congrArg Neg.neg h1.symm
  rw [hG_sing]; rfl

omit [FiniteDimensional ℝ E] in
private lemma dichotomyOn_Ici_of_green {A : ℤ → E →L[ℝ] E}
    (P : ℤ → E →L[ℝ] E) (G : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E))
    (hidem : ∀ n : ℤ, 0 ≤ n → IsIdempotentElem (P n))
    (hcomm : ∀ n : ℤ, 0 ≤ n → (P (n + 1)).comp (A n) = (A n).comp (P n))
    (hiso : ∀ n : ℤ, 0 ≤ n → Dynamics.IsKerIsomorphism (A n) (P n) (P (n + 1)))
    (hG_sing : ∀ (m : ℕ) (v : E) (k : ℕ), G (singleNat m v) k =
      if m + 1 ≤ k then discreteCocycle A k (m + 1) (P (m + 1) v)
      else - discreteCocycleBack A P k (m + 1) v) :
    HasDiscreteExpDichotomyOn (Set.Ici 0) A P := by
  let K₁ : ℝ := max (max ‖G‖ 1) 2
  let K₂ : ℝ := max (max ‖G‖ 1 + 1) 2
  let M_P : ℝ := max ‖P 0‖ (max ‖G‖ 1)
  let M_1 : ℝ := max (‖A 0‖ * ‖P 0‖) (max ‖G‖ 1)
  let M_tot : ℝ := max M_P M_1
  let lam₁ : ℝ := Real.log (K₁ / (K₁ - 1))
  let lam₂ : ℝ := Real.log (K₂ / (K₂ - 1))
  let D : ℝ := max (K₁ * Real.exp lam₁ * M_tot) (K₂ * (1 + M_P))
  let lam : ℝ := min lam₁ lam₂
  have hK₁ : 2 ≤ K₁ := le_max_right _ _
  have hK₂ : 2 ≤ K₂ := le_max_right _ _
  have hlam₁_pos : 0 < lam₁ := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hlam₂_pos : 0 < lam₂ := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hlam_pos : 0 < lam := lt_min hlam₁_pos hlam₂_pos
  have hiso_all : ∀ a b : ℤ, 0 ≤ a → a ≤ b →
      Dynamics.IsKerIsomorphism (discreteCocycle A b a) (P a) (P b) :=
    fun a b ha hab ↦ discreteCocycle_isKerIsomorphism_of_ordConnected
      (fun r hr _ ↦ hiso r (Set.mem_Ici.mp hr))
      (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (le_trans ha hab)) hab
  have hP_bd : ∀ n : ℤ, 0 ≤ n → ‖P n‖ ≤ M_P := fun n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hnpos
    · exact le_max_left _ _
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - 1 by omega)
      rw [show n = (m : ℤ) + 1 by omega]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have heq : P ((m : ℤ) + 1) v = G (singleNat m v) (m + 1) := by
        rw [hG_sing, ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl)]; simp [discreteCocycle_self]
      rw [heq]
      calc ‖G (singleNat m v) (m + 1)‖ ≤ ‖G‖ * ‖singleNat m v‖ :=
            ((G (singleNat m v)).norm_coe_le_norm (m + 1)).trans (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ M_P * ‖v‖ := mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
            (norm_singleNat_le m v) (norm_nonneg _) (by positivity)
  have hAP_bd : ∀ n : ℤ, 0 ≤ n → ‖(A n).comp (P n)‖ ≤ M_1 := fun n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hnpos
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_max_left _ _)
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - 1 by omega)
      rw [show n = (m : ℤ) + 1 by omega]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have heq : ((A ((m : ℤ) + 1)).comp (P ((m : ℤ) + 1))) v = G (singleNat m v) (m + 2) := by
        rw [hG_sing, ite_eq_left_iff.mpr fun h ↦ by omega, ContinuousLinearMap.comp_apply]
        push_cast; rw [show (m : ℤ) + 2 = ((m : ℤ) + 1) + 1 by ring, discreteCocycle_succ_self]
      rw [heq]
      calc ‖G (singleNat m v) (m + 2)‖ ≤ ‖G‖ * ‖singleNat m v‖ :=
            ((G (singleNat m v)).norm_coe_le_norm (m + 2)).trans (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ M_1 * ‖v‖ := mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
            (norm_singleNat_le m v) (norm_nonneg _) (by positivity)
  refine ⟨D, lam, hD_pos, hlam_pos, fun n hn ↦ hidem n hn,
    fun n hn _ ↦ ⟨hcomm n hn, hiso n hn⟩, fun m _ n hn hnm ↦ ?_, fun m hm n _ hmn ↦ ?_⟩
  · have hmn0 : (0 : ℝ) ≤ ((m - n : ℤ) : ℝ) := Int.cast_nonneg (sub_nonneg.mpr hnm)
    have hexp : Real.exp (-lam₁ * ((m - n : ℤ) : ℝ)) ≤ Real.exp (-lam * ((m - n : ℤ) : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left lam₁ lam₂])
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    obtain ⟨n₀, hn₀⟩ := Int.eq_ofNat_of_zero_le hn
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
    have hneq : n = (n₀ : ℤ) := by omega
    have hmeq : m = (n₀ : ℤ) + (d : ℤ) := by omega
    rw [show ((m - n : ℤ) : ℝ) = (d : ℝ) by rw [hmeq, hneq]; push_cast; ring, hneq, hmeq,
      ContinuousLinearMap.comp_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [Nat.cast_zero, add_zero, discreteCocycle_self, ContinuousLinearMap.id_apply,
        mul_zero, Real.exp_zero, mul_one]
      have h1 : ‖P n₀ v‖ ≤ M_tot * ‖v‖ := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hP_bd _ (Int.natCast_nonneg n₀)).trans (le_max_left _ _))
          (norm_nonneg v))
      have h2 : 1 ≤ K₁ * Real.exp lam₁ := by nlinarith [Real.one_le_exp hlam₁_pos.le]
      calc ‖P n₀ v‖ ≤ 1 * (M_tot * ‖v‖) := by ring_nf; exact h1
        _ ≤ (K₁ * Real.exp lam₁) * (M_tot * ‖v‖) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (K₁ * Real.exp lam₁ * M_tot) * ‖v‖ := by ring
    · let a : ℕ → ℝ := fun k ↦ ‖discreteCocycle A ((n₀ : ℤ) + (k + 1 : ℕ)) n₀ (P n₀ v)‖
      have hcast_d : (n₀ : ℤ) + ((d - 1 + 1 : ℕ) : ℤ) = (n₀ : ℤ) + (d : ℤ) := by omega
      have hdec := exp_decay_of_green_partial G a (d - 1) (M_tot * ‖v‖) (by positivity)
        (fun _ _ ↦ norm_nonneg _)
        (by
          dsimp only [a]
          rw [show (n₀ : ℤ) + ((0 + 1 : ℕ) : ℤ) = (n₀ : ℤ) + 1 by push_cast; ring,
            discreteCocycle_succ_self, ← ContinuousLinearMap.comp_apply]
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            ((hAP_bd _ (Int.natCast_nonneg n₀)).trans (le_max_right _ _)) (norm_nonneg v)))
        (fun k hkd hk0 ↦ by
          dsimp only [a] at hk0 ⊢
          have hcomp := DFunLike.congr_fun (discreteCocycle_comp A
            (by omega : (n₀ : ℤ) + (k + 1 : ℕ) ≤ (n₀ : ℤ) + (d - 1 + 1 : ℕ))
            (by omega : (n₀ : ℤ) ≤ (n₀ : ℤ) + (k + 1 : ℕ))).symm (P n₀ v)
          rw [hcomp, ContinuousLinearMap.comp_apply, norm_eq_zero.mp hk0, map_zero, norm_zero])
        (fun r hr1 hrd ha'_pos ↦ by
          let u : ℕ → E := fun i ↦ (a (i - n₀))⁻¹ • discreteCocycle A ((i : ℤ) + 1) n₀ (P n₀ v)
          refine ⟨Finset.Icc n₀ (n₀ + r), fun i ↦ i, u, n₀ + (r + 1), fun _ _ _ _ h ↦ h,
            fun i hi ↦ ?_, ?_⟩
          · simp only [Finset.mem_Icc] at hi
            have hai : 0 < a (i - n₀) := ha'_pos (i - n₀) (by omega)
            simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hai]
            have heq_a : ‖discreteCocycle A ((i : ℤ) + 1) n₀ (P n₀ v)‖ = a (i - n₀) := by
              dsimp only [a]; rw [show (n₀ : ℤ) + ((i - n₀ + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega]
            rw [heq_a, inv_mul_cancel₀ hai.ne']
          · have hGf_eq : G (∑ i ∈ Finset.Icc n₀ (n₀ + r), singleNat i (u i)) (n₀ + (r + 1)) =
                (∑ k ∈ Finset.range (r + 1), (a k)⁻¹) •
                  discreteCocycle A ((n₀ : ℤ) + (r + 1 : ℕ)) n₀ (P n₀ v) := by
              rw [map_sum G, FunLike.coe_sum, Finset.sum_apply]
              have hshift : ∑ i ∈ Finset.Icc n₀ (n₀ + r), (a (i - n₀))⁻¹ =
                  ∑ k ∈ Finset.range (r + 1), (a k)⁻¹ :=
                Finset.sum_bij (fun i _ ↦ i - n₀)
                  (fun i hi ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega)
                  (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
                  (fun k hk ↦ by
                    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
                    exact ⟨n₀ + k, ⟨by omega, by omega⟩, by omega⟩)
                  (fun _ _ ↦ rfl)
              rw [← hshift, Finset.sum_smul]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp only [Finset.mem_Icc] at hi
              rw [hG_sing, ite_eq_left_iff.mpr fun h ↦ by omega]
              have h1 := DFunLike.congr_fun (discreteCocycle_commute_proj_of_ordConnected
                (fun j hj _ ↦ hcomm j (Set.mem_Ici.mp hj))
                (Set.mem_Ici.mpr (Int.natCast_nonneg n₀))
                (Set.mem_Ici.mpr (by omega : (0 : ℤ) ≤ (i : ℤ) + 1)) (by omega)) (P n₀ v)
              have hidem0 : P n₀ (P n₀ v) = P n₀ v :=
                DFunLike.congr_fun (hidem n₀ (Int.natCast_nonneg n₀)).eq v
              simp only [ContinuousLinearMap.comp_apply] at h1; rw [hidem0] at h1
              have hcomp := DFunLike.congr_fun (discreteCocycle_comp A
                (by omega : (i : ℤ) + 1 ≤ (n₀ : ℤ) + (r + 1 : ℕ))
                (by omega : (n₀ : ℤ) ≤ (i : ℤ) + 1)) (P n₀ v)
              simp only [u, map_smul, h1]
              rw [Nat.cast_add, ← ContinuousLinearMap.comp_apply, hcomp]
            rw [hGf_eq, norm_smul,
              Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (norm_nonneg _))])
      have hexp_shift : Real.exp (-lam₁ * ((d - 1 : ℕ) : ℝ)) =
          Real.exp lam₁ * Real.exp (-lam₁ * (d : ℝ)) := by
        rw [← Real.exp_add]; congr 1
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd_pos
        rw [hcast]; ring
      rw [← hcast_d]
      calc a (d - 1) ≤ K₁ * Real.exp (-lam₁ * ((d - 1 : ℕ) : ℝ)) * (M_tot * ‖v‖) := hdec
        _ = (K₁ * Real.exp lam₁ * M_tot) * Real.exp (-lam₁ * (d : ℝ)) * ‖v‖ := by
            rw [hexp_shift]; ring
  · have hnm0 : (0 : ℝ) ≤ ((n - m : ℤ) : ℝ) := Int.cast_nonneg (sub_nonneg.mpr hmn)
    have hexp : Real.exp (-lam₂ * ((n - m : ℤ) : ℝ)) ≤ Real.exp (-lam * ((n - m : ℤ) : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right lam₁ lam₂])
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le hm
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn)
    have hmeq : m = (m₀ : ℤ) := by omega
    have hneq : n = (m₀ : ℤ) + (d : ℤ) := by omega
    rw [show ((n - m : ℤ) : ℝ) = (d : ℝ) by rw [hneq, hmeq]; push_cast; ring, hmeq, hneq]
    let b : ℕ → ℝ := fun j ↦ ‖discreteCocycleBack A P ((m₀ : ℤ) + d - j) ((m₀ : ℤ) + d) v‖
    have hdec := exp_decay_of_green_partial_plus_one G b d ((1 + M_P) * ‖v‖) (by positivity)
      (fun _ _ ↦ norm_nonneg _)
      (by
        dsimp only [b]
        rw [Nat.cast_zero, sub_zero, discreteCocycleBack_self
          (hidem _ (by omega : (0 : ℤ) ≤ (m₀ : ℤ) + d))]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg v))).trans
          (mul_le_mul_of_nonneg_right (add_le_add ContinuousLinearMap.norm_id_le
            (hP_bd _ (by omega : (0 : ℤ) ≤ (m₀ : ℤ) + d))) (norm_nonneg v)))
      (fun j hjd hj0 ↦ by
        dsimp only [b] at hj0 ⊢; rw [add_sub_cancel_right]
        have h1 := DFunLike.congr_fun
          (discreteCocycleBack_comp (by omega : (m₀ : ℤ) ≤ (m₀ : ℤ) + d - j)
            (by omega : (m₀ : ℤ) + d - j ≤ (m₀ : ℤ) + d)
            (hidem _ (by omega : (0 : ℤ) ≤ (m₀ : ℤ) + d - j))
            (hidem _ (by omega : (0 : ℤ) ≤ (m₀ : ℤ) + d))
            (hiso_all m₀ ((m₀ : ℤ) + d - j) (Int.natCast_nonneg m₀) (by omega))
            (hiso_all ((m₀ : ℤ) + d - j) ((m₀ : ℤ) + d) (by omega) (by omega))) v
        rw [← h1, ContinuousLinearMap.comp_apply, norm_eq_zero.mp hj0, map_zero, norm_zero])
      (fun r hr1 hrd hb_pos ↦ by
        let m' : ℕ := m₀ + d - r
        have hm'_eq : (m' : ℤ) + r = (m₀ : ℤ) + d := by omega
        let u : ℕ → E := fun i ↦
          - (b (m' + r - (i + 1)))⁻¹ • discreteCocycleBack A P ((i : ℤ) + 1) ((m' : ℤ) + r) v
        refine ⟨Finset.Icc m' (m' + r - 1), fun i ↦ i, u, m', fun _ _ _ _ h ↦ h,
          fun i hi ↦ ?_, ?_⟩
        · simp only [Finset.mem_Icc] at hi; dsimp only [m'] at hi
          have hbi : 0 < b (m' + r - (i + 1)) := hb_pos (m' + r - (i + 1)) (by omega)
          simp only [u, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hbi]
          have heq_b : ‖discreteCocycleBack A P ((i : ℤ) + 1) ((m' : ℤ) + r) v‖ =
              b (m' + r - (i + 1)) := by
            dsimp only [b]
            rw [hm'_eq, show (i : ℤ) + 1 = (m₀ : ℤ) + d - ((m' + r - (i + 1) : ℕ) : ℤ) by omega]
          rw [heq_b, inv_mul_cancel₀ hbi.ne']
        · have hGf_eq : G (∑ i ∈ Finset.Icc m' (m' + r - 1), singleNat i (u i)) m' =
              (∑ j ∈ Finset.range r, (b j)⁻¹) • discreteCocycleBack A P m' ((m' : ℤ) + r) v := by
            rw [map_sum G, FunLike.coe_sum, Finset.sum_apply]
            have hshift : ∑ i ∈ Finset.Icc m' (m' + r - 1), (b (m' + r - (i + 1)))⁻¹ =
                ∑ j ∈ Finset.range r, (b j)⁻¹ :=
              Finset.sum_bij (fun i _ ↦ m' + r - (i + 1))
                (fun i hi ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega)
                (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
                (fun j hj ↦ by
                  simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
                  exact ⟨m' + r - 1 - j, ⟨by omega, by omega⟩, by omega⟩)
                (fun _ _ ↦ rfl)
            rw [← hshift, Finset.sum_smul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_Icc] at hi; dsimp only [m'] at hi
            rw [hG_sing, ite_eq_right_iff.mpr fun h ↦ by dsimp only [m'] at h; omega]
            have hcomp_apply := DFunLike.congr_fun
              (discreteCocycleBack_comp (by omega : (m' : ℤ) ≤ (i : ℤ) + 1)
                (by omega : (i : ℤ) + 1 ≤ (m' : ℤ) + r)
                (hidem _ (by omega : (0 : ℤ) ≤ (i : ℤ) + 1))
                (hidem _ (by omega : (0 : ℤ) ≤ (m' : ℤ) + r))
                (hiso_all m' ((i : ℤ) + 1) (Int.natCast_nonneg m') (by omega))
                (hiso_all ((i : ℤ) + 1) ((m' : ℤ) + r) (by omega) (by omega))) v
            dsimp only [u]
            rw [neg_smul, map_neg, map_smul, neg_neg, ← ContinuousLinearMap.comp_apply, hcomp_apply]
          have hbr_eq : ‖discreteCocycleBack A P m' ((m' : ℤ) + r) v‖ = b r := by
            dsimp only [b]
            rw [hm'_eq, show (m' : ℤ) = (m₀ : ℤ) + d - r by omega]
          rw [hGf_eq, norm_smul,
            Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (norm_nonneg _)),
            hbr_eq])
    have hbd_eq : ‖discreteCocycleBack A P (m₀ : ℤ) ((m₀ : ℤ) + (d : ℤ)) v‖ = b d := by
      dsimp only [b]; rw [add_sub_cancel_right]
    rw [hbd_eq]
    exact hdec.trans_eq (by ring)

/-- In a finite-dimensional real normed space, if `x_{n+1} = A_n x_n` is Hyers–Ulam stable and `Z`
complements `discreteStableSubspace A`, then `x_{n+1} = A_n x_n` admits an exponential dichotomy on
`ℤ⁺ = Ici 0` whose projection at `0` has range `discreteStableSubspace A` and kernel `Z`. -/
theorem hasDiscreteExpDichotomyOn_Ici_of_isCompl {A : ℤ → E →L[ℝ] E}
    (hHU : IsDiscreteHyersUlamStable A) {Z : Submodule ℝ E}
    (hcompl : IsCompl (discreteStableSubspace A) Z) :
    ∃ P : ℤ → E →L[ℝ] E,
      HasDiscreteExpDichotomyOn (Set.Ici 0) A P ∧
      LinearMap.range (P 0 : E →ₗ[ℝ] E) = discreteStableSubspace A ∧
      LinearMap.ker (P 0 : E →ₗ[ℝ] E) = Z := by
  classical
  have huniq : ∀ f : ℕ →ᵇ E, ∃! g : ℕ →ᵇ E, g 0 ∈ Z ∧ ∀ k : ℕ, g (k + 1) = A k (g k) + f k := by
    intro f
    let w : ℤ → E := fun k ↦ if 0 ≤ k then f k.toNat else 0
    obtain ⟨x, ⟨_, hx0, ⟨Cx, hCx⟩, hx_step⟩, hx_uniq⟩ :=
      existsUnique_bounded_inhomogeneous_Ici_of_isCompl hHU hcompl w ⟨‖f‖, fun k hk ↦ by
        simp only [w, hk, ↓reduceIte]; exact f.norm_coe_le_norm k.toNat⟩
    let g : ℕ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun k : ℕ ↦ x (k : ℤ)) Cx (fun k ↦ hCx (k : ℤ) (Int.natCast_nonneg k))
    refine ⟨g, ⟨hx0, fun k ↦ by
      have hwk : w (k : ℤ) = f k := by simp [w]
      simpa [g, hwk] using hx_step (k : ℤ) (Int.natCast_nonneg k)⟩, fun g' ⟨hg'0, hg'_step⟩ ↦ ?_⟩
    let y : ℤ → E := fun k ↦ if 0 ≤ k then g' k.toNat else 0
    have hyx : y = x := hx_uniq y ⟨fun k hk ↦ by simp [y, not_le.mpr hk], by simpa [y] using hg'0,
      ⟨‖g'‖, fun k hk ↦ by simp only [y, hk, ↓reduceIte]; exact g'.norm_coe_le_norm k.toNat⟩,
      fun k hk ↦ by
        have hkeq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
        simp only [y, w, hk, show 0 ≤ k + 1 by omega, ↓reduceIte,
          show (k + 1).toNat = k.toNat + 1 by omega, hg'_step k.toNat, hkeq]⟩
    ext k; simpa [y, g] using congrFun hyx (k : ℤ)
  have hP_eq : ∀ {n : ℤ} (hn : 0 ≤ n), dichotomyProjIci A Z hHU hcompl n =
      submoduleProjCLM (isCompl_discreteStableSubspaceAt_discreteZSubspaceAt hHU hcompl hn) :=
    fun hn ↦ by simp only [dichotomyProjIci, hn, ↓reduceDIte]
  have hrange : ∀ n : ℤ, 0 ≤ n →
      LinearMap.range (dichotomyProjIci A Z hHU hcompl n : E →ₗ[ℝ] E) =
        discreteStableSubspaceAt A n := fun _ hn ↦ by rw [hP_eq hn, range_submoduleProjCLM]
  have hker : ∀ n : ℤ, 0 ≤ n →
      LinearMap.ker (dichotomyProjIci A Z hHU hcompl n : E →ₗ[ℝ] E) =
        discreteZSubspaceAt A Z n := fun _ hn ↦ by rw [hP_eq hn, ker_submoduleProjCLM]
  have hker0 : LinearMap.ker (dichotomyProjIci A Z hHU hcompl 0 : E →ₗ[ℝ] E) = Z := by
    have h1 := hker 0 le_rfl
    have hz0 : discreteZSubspaceAt A Z 0 = Z := by ext u; simp [discreteZSubspaceAt]
    rwa [hz0] at h1
  have hidem : ∀ n : ℤ, 0 ≤ n → IsIdempotentElem (dichotomyProjIci A Z hHU hcompl n) :=
    fun _ hn ↦ by rw [hP_eq hn]; exact isIdempotentElem_submoduleProjCLM _
  have hcomm : ∀ n : ℤ, 0 ≤ n →
      (dichotomyProjIci A Z hHU hcompl (n + 1)).comp (A n) =
        (A n).comp (dichotomyProjIci A Z hHU hcompl n) := fun n hn ↦ by
    rw [hP_eq hn, hP_eq (by omega)]
    exact submoduleProjCLM_comm_of_invariant _ _
      (fun _ hu ↦ step_mem_discreteStableSubspaceAt hu)
      (fun _ hv ↦ step_mem_discreteZSubspaceAt hn hv)
  have hiso : ∀ n : ℤ, 0 ≤ n →
      Dynamics.IsKerIsomorphism (A n)
        (dichotomyProjIci A Z hHU hcompl n)
        (dichotomyProjIci A Z hHU hcompl (n + 1)) := fun n hn ↦ by
    have hn1 : 0 ≤ n + 1 := by omega
    let f : discreteZSubspaceAt A Z n →ₗ[ℝ] discreteZSubspaceAt A Z (n + 1) :=
      { toFun := fun u ↦ ⟨A n u.1, step_mem_discreteZSubspaceAt hn u.2⟩
        map_add' := fun u v ↦ Subtype.ext (map_add (A n) u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul (A n) c u.1) }
    have hbij : Function.Bijective f := by
      refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
      · have hsub : A n (u.1 - v.1) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val huv
        rcases Submodule.mem_map.mp ((discreteZSubspaceAt A Z n).sub_mem u.2 v.2) with
          ⟨z, hz, hzeq⟩
        have hzeq' : discreteCocycle A n 0 z = u.1 - v.1 := hzeq
        have hzn1 : discreteCocycle A (n + 1) 0 z = 0 := by
          rw [discreteCocycle_succ_left A hn, ContinuousLinearMap.comp_apply, hzeq', hsub]
        have hz_S : z ∈ discreteStableSubspace A := by
          let g : ℤ → E := fun m ↦ if 0 ≤ m ∧ m ≤ n then discreteCocycle A m 0 z else 0
          obtain ⟨C₀, hC₀⟩ := bdd_of_support_Icc g 0 n fun m hm ↦ by
            simp [g, show ¬ (0 ≤ m ∧ m ≤ n) by omega]
          refine mem_discreteStableSubspace_iff.mpr ⟨max C₀ 0, fun m hm ↦ ?_⟩
          by_cases hmn : m ≤ n
          · have hgm : g m = discreteCocycle A m 0 z := by simp [g, hm, hmn]
            rw [← hgm]; exact (hC₀ m).trans (le_max_left C₀ 0)
          · rw [← discreteCocycle_comp A (by omega : n + 1 ≤ m) hn1,
              ContinuousLinearMap.comp_apply, hzn1, map_zero, norm_zero]
            exact le_max_right C₀ 0
        have hz0 : z = 0 := by
          have hmem : z ∈ discreteStableSubspace A ⊓ Z := ⟨hz_S, hz⟩
          rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
        exact Subtype.ext (sub_eq_zero.mp (by rw [← hzeq', hz0, map_zero]))
      · rcases Submodule.mem_map.mp w.2 with ⟨z, hz, hzeq⟩
        refine ⟨⟨discreteCocycle A n 0 z, Submodule.mem_map.mpr ⟨z, hz, rfl⟩⟩, Subtype.ext ?_⟩
        change A n (discreteCocycle A n 0 z) = w.1; rw [← hzeq]
        change A n (discreteCocycle A n 0 z) = discreteCocycle A (n + 1) 0 z
        rw [discreteCocycle_succ_left A hn, ContinuousLinearMap.comp_apply]
    exact isKerIsomorphism_of_ker_equiv (hker n hn) (hker (n + 1) hn1)
      (LinearEquiv.ofBijective f hbij) (fun _ ↦ rfl)
  refine ⟨dichotomyProjIci A Z hHU hcompl,
    dichotomyOn_Ici_of_green (dichotomyProjIci A Z hHU hcompl)
      (greenOpOfUnique Z (fun k ↦ A k) (fun k ↦ k + 1) id huniq) hidem hcomm hiso
      (greenOpIci_singleNat_formula hrange hker0 hidem hiso (greenOpOfUnique_eq huniq)),
    ?_, hker0⟩
  have h1 := hrange 0 le_rfl
  have hs0 : discreteStableSubspaceAt A 0 = discreteStableSubspace A := by
    ext u; simp [discreteStableSubspaceAt, mem_discreteStableSubspace_iff]
  rwa [hs0] at h1

end DichotomyIci

end Papers.arxiv_2401_04516
