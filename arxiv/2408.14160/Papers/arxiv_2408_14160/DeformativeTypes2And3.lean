module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarina Shermatova, "Transposed Poisson
   structures on the extended Schr\"odinger-Virasoro and the original deformative
   Schr\"odinger-Virasoro algebras", arXiv:2408.14160, https://arxiv.org/abs/2408.14160v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14160/README.md.
-/

public import PaperLib.Algebra.Virasoro.HalfDerivations
public import Papers.arxiv_2408_14160.DeformativeFamilies
public import Papers.arxiv_2408_14160.Preliminaries

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\frac{1}{2}$-Derivations and Transposed Poisson Structures on $\widetilde{L_{-3,\mu}}^2$ and
# $\widetilde{L_{-1,\mu}}^3$

Formalizes the classification of $\frac{1}{2}$-derivations and transposed Poisson algebra
structures on `DeformativeSV2 K mu` ($\widetilde{L_{-3,\mu}}^2$) and `DeformativeSV3 K mu`
($\widetilde{L_{-1,\mu}}^3$) for $\mu = t - 2^{-1}$ ($t \in \mathbb{Z}$) over any field `K`
of characteristic zero (`main.tex:782-812, 851-854, 1152-1163`), including the Erratum 4
disproof of Theorem `\ref{maini4}` and its Corollary on `DeformativeSV2` and confirmation on
`DeformativeSV3`.
-/

public section

namespace Papers.arxiv_2408_14160

open scoped DirectSum

section SharedHelpers

private lemma algebraMap_inv_two {K : Type*} [Field K] [CharZero K] :
    algebraMap ℚ K (2⁻¹) = (2 : K)⁻¹ := by
  rw [map_inv₀, map_ofNat]

private lemma exists_pair_add_succ_eq (k : ℤ) : ∃ m n : ℤ, m + n + 1 = k ∧ m ≠ n := by
  by_cases hk : k = 1
  · subst hk; exact ⟨1, -1, by omega, by omega⟩
  · exact ⟨0, k - 1, by omega, by omega⟩

private lemma exists_mem_ne_three {a b c : ℤ} : ∃ n : ℤ, n ≠ a ∧ n ≠ b ∧ n ≠ c :=
  ⟨1 + max a (-a) + max b (-b) + max c (-c), by omega, by omega, by omega⟩

private lemma two_smul_half {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    {φ : L →ₗ[K] L} (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) (x y : L) :
    (2 : K) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆ :=
  (isDeltaDerivation_inv_two_iff two_ne_zero).mp hφ x y

private lemma central_proj_eq_of_isDeltaDerivation_vir {K Z₀ : Type*} [Field K] [CharZero K]
    [AddCommGroup Z₀] [Module K Z₀] {lam mu : K} (κ : DeformativeCocycle K lam mu (K × Z₀))
    (hLL : ∀ m n : ℤ, κ.LL m n =
      (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0))
    (hLM : ∀ m n : ℤ, (κ.LM m n).1 = 0) (hLY : ∀ m n : ℤ, (κ.LY m n).1 = 0)
    (hMY : ∀ m n : ℤ, (κ.MY m n).1 = 0) (hYY : ∀ m n : ℤ, (κ.YY m n).1 = 0)
    {φ : DeformativeExt κ →ₗ[K] DeformativeExt κ}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c : K, (∀ n : ℤ, (φ (dfL κ n)).modeL = c • Finsupp.single n 1 ∧
        (φ (dfL κ n)).central.1 = 0) ∧
      (φ (dfCentral κ (1, 0))).modeL = 0 ∧ (φ (dfCentral κ (1, 0))).central.1 = c := by
  let projL : DeformativeExt κ →ₗ[K] LieAlgebra.Virasoro K :=
    { toFun := fun x ↦ ⟨x.modeL, x.central.1⟩
      map_add' := fun _ _ ↦ LieAlgebra.Virasoro.ext rfl rfl
      map_smul' := fun _ _ ↦ LieAlgebra.Virasoro.ext rfl rfl }
  have hpL (m : ℤ) : projL (dfL κ m) = LieAlgebra.Virasoro.d K m :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpC (z : K × Z₀) : projL (dfCentral κ z) = z.1 • LieAlgebra.Virasoro.c K :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hproj : ∀ x y : DeformativeExt κ, projL ⁅x, y⁆ = ⁅projL x, projL y⁆ := by
    let B : DeformativeExt κ →ₗ[K] DeformativeExt κ →ₗ[K] LieAlgebra.Virasoro K :=
      { toFun := fun x ↦
          { toFun := fun y ↦ projL ⁅x, y⁆ - ⁅projL x, projL y⁆
            map_add' := fun _ _ ↦ by simp [lie_add]; abel
            map_smul' := fun _ _ ↦ by simp [lie_smul, smul_sub] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_lie]; abel
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_lie, smul_sub] }
    have hB : B = 0 := by
      refine linearMap_ext
        (fun m ↦ linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun z ↦ ?_))
        (fun m ↦ linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun z ↦ ?_))
        (fun m ↦ linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun z ↦ ?_))
        (fun z ↦ linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun w ↦ ?_))
      all_goals
        simp only [B, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, sub_eq_zero,
          df_lie_L_L, df_lie_L_M, df_lie_L_Y, df_lie_M_L, df_lie_M_M, df_lie_M_Y, df_lie_Y_L,
          df_lie_Y_M, df_lie_Y_Y, df_lie_central_left, df_lie_central_right, map_neg, map_add,
          map_smul, map_zero, hpL, hpC,
          show ∀ k : ℤ, projL (dfM κ k) = 0 from fun _ ↦ LieAlgebra.Virasoro.ext
            (by simp [projL]) (by simp [projL]),
          show ∀ k : ℤ, projL (dfY κ k) = 0 from fun _ ↦ LieAlgebra.Virasoro.ext
            (by simp [projL]) (by simp [projL]),
          LieAlgebra.Virasoro.lie_d, LieAlgebra.Virasoro.lie_c_left,
          LieAlgebra.Virasoro.lie_c_right, smul_lie, lie_smul, zero_lie, lie_zero, zero_smul,
          smul_zero, add_zero, neg_zero, hLL, hLM, hLY, hMY, hYY]
      split_ifs <;> simp only [zero_smul, add_zero, Int.cast_smul_eq_zsmul K]
    exact fun x y ↦ sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hB x) y)
  have hLL' : ∀ m n : ℤ, κ.LL m n =
      if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) • ((1 : K), (0 : Z₀))
      else 0 := fun m n ↦ by rw [hLL m n]; split_ifs <;> simp
  have hcL : ∀ r : K, r • ((1 : K), (0 : Z₀)) = 0 → r = 0 := fun r h ↦ by
    have h1 := congrArg Prod.fst h
    simpa using h1
  let eqv := virSubalgebraEquiv κ (1, (0 : Z₀)) hcL hLL'
  let liftL : LieAlgebra.Virasoro K →ₗ⁅K⁆ DeformativeExt κ :=
    (virSubalgebra κ (1, (0 : Z₀)) hLL').incl.comp eqv.symm.toLieHom
  have hd (n : ℤ) : liftL (LieAlgebra.Virasoro.d K n) = dfL κ n := by
    change (eqv.symm (LieAlgebra.Virasoro.d K n) : DeformativeExt κ) = dfL κ n
    rw [← virSubalgebraEquiv_dfL κ (1, (0 : Z₀)) hcL hLL' n, LieEquiv.symm_apply_apply]
  have hc : liftL (LieAlgebra.Virasoro.c K) = dfCentral κ (1, 0) := by
    change (eqv.symm (LieAlgebra.Virasoro.c K) : DeformativeExt κ) = dfCentral κ (1, 0)
    rw [← virSubalgebraEquiv_cL κ (1, (0 : Z₀)) hcL hLL', LieEquiv.symm_apply_apply]
  have hpl : projL ∘ₗ (liftL : LieAlgebra.Virasoro K →ₗ[K] DeformativeExt κ) = LinearMap.id :=
    LieAlgebra.Virasoro.linearMap_ext_d_c
      (fun n ↦ by simp [LieHom.coe_toLinearMap, hd, hpL])
      (by simp [LieHom.coe_toLinearMap, hc, hpC])
  have hpl_apply (w : LieAlgebra.Virasoro K) : projL (liftL w) = w :=
    LinearMap.congr_fun hpl w
  let Φ : LieAlgebra.Virasoro K →ₗ[K] LieAlgebra.Virasoro K := projL ∘ₗ φ ∘ₗ liftL.toLinearMap
  have hΦ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) Φ := fun u v ↦ by
    simp only [Φ, LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
      hφ (liftL u) (liftL v), map_smul, map_add, hproj, hpl_apply]
  obtain ⟨c, hΦc⟩ := LieAlgebra.Virasoro.exists_eq_smul_id_of_isDeltaDerivation_inv_two hΦ
  have h0 : projL (φ (dfCentral κ (1, 0))) = c • LieAlgebra.Virasoro.c K := by
    simpa [Φ, LieHom.coe_toLinearMap, hc] using
      LinearMap.congr_fun hΦc (LieAlgebra.Virasoro.c K)
  refine ⟨c, fun n ↦ ?_, by simpa [projL] using congrArg LieAlgebra.Virasoro.mode h0,
    by simpa [projL] using congrArg LieAlgebra.Virasoro.central h0⟩
  have hn : projL (φ (dfL κ n)) = c • LieAlgebra.Virasoro.d K n := by
    simpa [Φ, LieHom.coe_toLinearMap, hd n] using
      LinearMap.congr_fun hΦc (LieAlgebra.Virasoro.d K n)
  exact ⟨by simpa [projL] using congrArg LieAlgebra.Virasoro.mode hn,
    by simpa [projL] using congrArg LieAlgebra.Virasoro.central hn⟩

private lemma eq_zero_on_vir_of_range_center {K Z₀ : Type*} [Field K] [CharZero K]
    [AddCommGroup Z₀] [Module K Z₀] {lam mu : K} (κ : DeformativeCocycle K lam mu (K × Z₀))
    (hLL : ∀ m n : ℤ, κ.LL m n =
      (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0))
    {ψ : DeformativeExt κ →ₗ[K] DeformativeExt κ}
    (hψ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ)
    (hcent : ∀ n : ℤ, ψ (dfL κ n) ∈ LieAlgebra.center K (DeformativeExt κ)) :
    (∀ n : ℤ, ψ (dfL κ n) = 0) ∧ ψ (dfCentral κ (1, 0)) = 0 := by
  have hbr : ∀ p q : ℤ, ψ ⁅dfL κ p, dfL κ q⁆ = 0 := fun p q ↦ by
    have h := two_smul_half hψ (dfL κ p) (dfL κ q)
    have hp := hcent p; rw [LieModule.mem_maxTrivSubmodule] at hp
    have hq := hcent q; rw [LieModule.mem_maxTrivSubmodule] at hq
    rw [← lie_skew (ψ (dfL κ p)) (dfL κ q), hp (dfL κ q), neg_zero, hq (dfL κ p), add_zero] at h
    exact smul_right_injective (DeformativeExt κ) (two_ne_zero : (2 : K) ≠ 0)
      (h.trans (smul_zero (2 : K)).symm)
  have hL0 : ψ (dfL κ 0) = 0 := by
    have h1 := hbr (-1) 1
    rw [df_lie_L_L, hLL (-1) 1, show (-1 : ℤ) + 1 = 0 by omega] at h1
    simp only [↓reduceIte, LieAlgebra.Virasoro.centralCoeff_neg_one, map_zero, Prod.mk_zero_zero,
      dfCentral_zero, add_zero, map_smul] at h1
    simpa [show ((1 - (-1 : ℤ) : ℤ) : K) = 2 by norm_num] using h1
  have hLall : ∀ n : ℤ, ψ (dfL κ n) = 0 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; exact hL0
    · have h0n := hbr 0 n
      rw [df_lie_L_L, hLL 0 n, zero_add] at h0n
      simp only [LieAlgebra.Virasoro.centralCoeff_zero, map_zero, ite_self, Prod.mk_zero_zero,
        dfCentral_zero, add_zero, map_smul, sub_zero] at h0n
      exact (smul_eq_zero.mp h0n).resolve_left (Int.cast_ne_zero.mpr hn)
  refine ⟨hLall, ?_⟩
  have h2 := hbr 2 (-2)
  rw [df_lie_L_L, hLL 2 (-2), show (2 : ℤ) + -2 = 0 by omega] at h2
  simp only [↓reduceIte, LieAlgebra.Virasoro.centralCoeff_two, map_div₀, map_one, map_ofNat,
    map_add, map_smul, hL0, smul_zero, zero_add] at h2
  have hsm : (1 / 2 : K) • dfCentral κ (1, 0) = dfCentral κ (1 / 2, 0) := by ext <;> simp
  rw [← hsm, map_smul] at h2
  exact smul_right_injective _ (by norm_num : (1 / 2 : K) ≠ 0) (by simpa using h2)

private lemma sub_smul_mem_center_of_generators {K Z : Type*} [Field K] [CharZero K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    {ψ : DeformativeExt κ →ₗ[K] DeformativeExt κ}
    (hψ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ) (c : K)
    (hL : ∀ n : ℤ, ψ (dfL κ n) - c • dfL κ n ∈ LieAlgebra.center K (DeformativeExt κ))
    (hM : ∀ n : ℤ, ψ (dfM κ n) - c • dfM κ n ∈ LieAlgebra.center K (DeformativeExt κ))
    (hY : ∀ n : ℤ, ψ (dfY κ n) - c • dfY κ n ∈ LieAlgebra.center K (DeformativeExt κ))
    (z : DeformativeExt κ) :
    ψ z - c • z ∈ LieAlgebra.center K (DeformativeExt κ) := by
  rw [eq_sum_generators z, Finsupp.sum, Finsupp.sum, Finsupp.sum, map_add, map_add, map_add,
    map_sum, map_sum, map_sum, smul_add, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum, add_sub_add_comm, add_sub_add_comm, add_sub_add_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sum_mem _ fun n _ ↦ ?_) (Submodule.sum_mem _ fun n _ ↦ ?_))
    (Submodule.sum_mem _ fun n _ ↦ ?_))
    (Submodule.sub_mem _ (mem_center_of_mem_inv_two two_ne_zero hψ (dfCentral_mem_center _))
      (Submodule.smul_mem _ _ (dfCentral_mem_center _)))
  · rw [map_smul, smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (hL n)
  · rw [map_smul, smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (hM n)
  · rw [map_smul, smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (hY n)

private lemma alpha_eq_zero {K : Type*} [Field K] [CharZero K] (lam s : ℤ)
    (hlam : lam = -3 ∨ lam = -1) (α : ℤ → K)
    (hLL : ∀ m n : ℤ, 2 * ((n : K) - m) * α (m + n) =
      ((n : K) - (lam : K) * m + s) * α n - ((m : K) - (lam : K) * n + s) * α m) :
    ∀ n : ℤ, α n = 0 := by
  have hrel0 : ∀ n : ℤ, ((n : K) - s) * α n = -((-(lam : K) * n + s) * α 0) := fun n ↦ by
    have h := hLL 0 n
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at h
    linear_combination h
  have ha0 : α 0 = 0 := by
    let m : ℤ := 10 * max s (-s) + 10
    let n : ℤ := m + 1
    have hcomb : (((n : K) - lam * m + s) * (m - s) * (m + n - s) * ((n - s) * α n) -
        ((m : K) - lam * n + s) * (n - s) * (m + n - s) * ((m - s) * α m) -
        2 * (n - m) * (m - s) * (n - s) * ((m + n - s) * α (m + n))) = 0 := by
      have hmn := hLL m n
      linear_combination -(((m : K) - s) * ((n : K) - s) * ((m : K) + n - s)) * hmn
    have hm0 := hrel0 m; have hn0 := hrel0 n; have hmn0 := hrel0 (m + n)
    push_cast at hm0 hn0 hmn0
    rw [hm0, hn0, hmn0] at hcomb
    have hid : (((n : K) - lam * m + s) * (m - s) * (m + n - s) * -((-(lam : K) * n + s) * α 0) -
        ((m : K) - lam * n + s) * (n - s) * (m + n - s) * -((-(lam : K) * m + s) * α 0) -
        2 * (n - m) * (m - s) * (n - s) * -((-(lam : K) * (m + n) + s) * α 0)) =
        (1 - (lam : K)) * m * n * (n - m) *
          (-(lam : K) * (m + n) + ((lam : K) + 2) * s) * α 0 := by ring
    rw [hid] at hcomb
    have hne : (1 - (lam : K)) * m * n * (n - m) *
        (-(lam : K) * (m + n) + ((lam : K) + 2) * s) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
      · rcases hlam with rfl | rfl <;> norm_num
      · exact Int.cast_ne_zero.mpr (by omega)
      · exact Int.cast_ne_zero.mpr (by omega)
      · exact_mod_cast (by omega : n - m ≠ 0)
      · rcases hlam with rfl | rfl <;> exact_mod_cast (by omega)
    exact (mul_eq_zero.mp hcomb).resolve_left hne
  have hne : ∀ n : ℤ, n ≠ s → α n = 0 := fun n hns ↦ by
    have h := hrel0 n; rw [ha0, mul_zero, neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (by omega : n - s ≠ 0))
  intro n
  rcases eq_or_ne n s with rfl | hns
  · let m : ℤ := 10 * max n (-n) + 1
    have hE := hLL m n
    rw [hne m (by omega), hne (m + n) (by omega), mul_zero, mul_zero, sub_zero] at hE
    have hc : (n : K) - (lam : K) * m + n ≠ 0 := by
      rcases hlam with rfl | rfl <;> exact_mod_cast (by omega)
    exact (mul_eq_zero.mp hE.symm).resolve_left hc
  · exact hne n hns

private lemma modeShape_odd_Y {K Z₀ : Type*} [Field K] [CharZero K]
    [AddCommGroup Z₀] [Module K Z₀] {lam mu : K} (κ : DeformativeCocycle K lam mu (K × Z₀))
    (GZ : ℤ → Submodule K (K × Z₀)) (hGZ1 : ∀ g : ℤ, g ≠ 0 → ∀ z ∈ GZ g, z.1 = 0)
    {k : ℤ} {x : DeformativeExt κ} (hx : x ∈ intGrading κ GZ (2 * k + 1)) :
    x = x.modeY k • dfY κ k + dfCentral κ (0, x.central.2) := by
  obtain ⟨hLMg, hYg, hZg⟩ := (mem_extGrading_iff κ _ _ GZ).mp hx
  refine DeformativeExt.ext (by ext m; simp [(hLMg m (by omega)).1])
    (by ext m; simp [(hLMg m (by omega)).2]) (by ext m; by_cases hm : m = k <;> simp [hm,
      Finsupp.single_eq_of_ne, fun h ↦ hYg m (by omega)])
    (Prod.ext (by simp [hGZ1 _ (by omega) _ hZg]) (by simp))

private lemma modeShape_even {K Z₀ : Type*} [Field K] [CharZero K]
    [AddCommGroup Z₀] [Module K Z₀] {lam mu : K} (κ : DeformativeCocycle K lam mu (K × Z₀))
    (GZ : ℤ → Submodule K (K × Z₀)) {k : ℤ} {x : DeformativeExt κ}
    (hx : x ∈ intGrading κ GZ (2 * k)) :
    x = x.modeL k • dfL κ k + x.modeM k • dfM κ k + dfCentral κ x.central := by
  obtain ⟨hLMg, hYg, _⟩ := (mem_extGrading_iff κ _ _ GZ).mp hx
  refine DeformativeExt.ext
    (by ext m; by_cases hm : m = k <;>
      simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMg m (by omega)).1])
    (by ext m; by_cases hm : m = k <;>
      simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMg m (by omega)).2])
    (by ext m; simp [hYg m (by omega)]) (by simp)

private lemma homog_even_core {K Z₀ : Type*} [Field K] [CharZero K]
    [AddCommGroup Z₀] [Module K Z₀] {lamK : K} {lam : ℤ} (hlamK : lamK = (lam : K))
    (hlam : lam = -3 ∨ lam = -1) (t j : ℤ)
    (κ : DeformativeCocycle K lamK ((t : K) - (2 : K)⁻¹) (K × Z₀))
    (hLL : ∀ m n : ℤ, κ.LL m n =
      (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0))
    (hLM : ∀ m n : ℤ, κ.LM m n = 0) (hLY1 : ∀ m n : ℤ, (κ.LY m n).1 = 0)
    (hMY1 : ∀ m n : ℤ, (κ.MY m n).1 = 0) (hYY : ∀ m n : ℤ, κ.YY m n = 0)
    (GZ : ℤ → Submodule K (K × Z₀)) [GradedLieAlgebra (intGrading κ GZ)]
    (hGZ1 : ∀ g : ℤ, g ≠ 0 → ∀ z ∈ GZ g, z.1 = 0)
    {ψ : DeformativeExt κ →ₗ[K] DeformativeExt κ}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (intGrading κ GZ) ((2 : K)⁻¹) (2 * j) ψ) :
    ∃ c₀ : K, (j ≠ 0 → c₀ = 0) ∧
      (ψ (dfCentral κ (1, 0))).modeL = 0 ∧ (ψ (dfCentral κ (1, 0))).central.1 = c₀ ∧
      (∀ n : ℤ, ψ (dfL κ n) = c₀ • dfL κ n + dfCentral κ (0, (ψ (dfL κ n)).central.2)) ∧
      (∀ n : ℤ, ψ (dfM κ n) =
        (if j = 0 then c₀ else 0) • dfM κ (n + j) +
          dfCentral κ (0, (ψ (dfM κ n)).central.2)) ∧
      (∀ n : ℤ, ψ (dfY κ n) =
        (if j = 0 then c₀ else 0) • dfY κ (n + j) +
          dfCentral κ (0, (ψ (dfY κ n)).central.2)) := by
  classical
  subst hlamK
  have h2ψ := two_smul_half hψ.1
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have hlam_ne : (lam : K) ≠ 0 := by rcases hlam with rfl | rfl <;> norm_num
  have hL_mem (n : ℤ) : ψ (dfL κ n) ∈ intGrading κ GZ (2 * (n + j)) :=
    (show 2 * (n + j) = 2 * j + 2 * n by omega) ▸
      hψ.map_mem (dfL_mem_extGrading κ _ _ GZ n)
  have hM_mem (n : ℤ) : ψ (dfM κ n) ∈ intGrading κ GZ (2 * (n + j)) :=
    (show 2 * (n + j) = 2 * j + 2 * n by omega) ▸
      hψ.map_mem (dfM_mem_extGrading κ _ _ GZ n)
  have hY_mem (n : ℤ) : ψ (dfY κ n) ∈ intGrading κ GZ (2 * (n + j) + 1) :=
    (show 2 * (n + j) + 1 = 2 * j + (2 * n + 1) by omega) ▸
      hψ.map_mem (dfY_mem_extGrading κ _ _ GZ n)
  obtain ⟨c₀, hcL, hCL_modeL, hCL_cent1⟩ := central_proj_eq_of_isDeltaDerivation_vir κ
    hLL (fun m n ↦ by rw [hLM m n]; rfl) hLY1 hMY1 (fun m n ↦ by rw [hYY m n]; rfl) hψ.1
  have hc₀_ne : j ≠ 0 → c₀ = 0 := fun hj ↦ by
    have h0 := ((mem_extGrading_iff κ _ _ GZ).mp (hL_mem 0)).1 0 (by omega)
    have h0L := congrArg (fun f : ℤ →₀ K ↦ f 0) (hcL 0).1
    simp only [h0.1, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h0L
    exact h0L.symm
  let σ : ℤ → K := fun n ↦ (ψ (dfY κ n)).modeY (n + j)
  have hY_eq (n : ℤ) : ψ (dfY κ n) =
      σ n • dfY κ (n + j) + dfCentral κ (0, (ψ (dfY κ n)).central.2) :=
    modeShape_odd_Y κ GZ hGZ1 (hY_mem n)
  have hM_modeL (k : ℤ) : (ψ (dfM κ k)).modeL (k + j) = 0 ∧
      (k + j = 0 → (ψ (dfM κ k)).central.1 = 0) := by
    obtain ⟨m, n, hmn, _⟩ := exists_pair_add_succ_eq k
    have hbr := h2ψ (dfY κ m) (dfY κ n)
    rw [df_lie_Y_Y, hYY m n, dfCentral_zero, add_zero, hmn, map_smul, hY_eq m, hY_eq n] at hbr
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      df_lie_Y_Y, hYY, dfCentral_zero, add_zero] at hbr
    have hL := congrArg (fun u : DeformativeExt κ ↦ u.modeL (k + j)) hbr
    have hC := congrArg (fun u : DeformativeExt κ ↦ u.central.1) hbr
    simp only [smul_modeL, add_modeL, dfM_modeL, Finsupp.smul_apply, Finsupp.zero_apply, smul_zero,
      add_zero, smul_central, add_central, dfM_central, Prod.fst_zero, Prod.smul_fst,
      smul_eq_mul] at hL hC
    have h2nm : (2 : K) * ((n : K) - m) ≠ 0 := by exact_mod_cast (by omega : 2 * (n - m) ≠ 0)
    push_cast at hL hC
    rw [← mul_assoc, mul_eq_zero] at hL hC
    exact ⟨hL.resolve_left h2nm, fun _ ↦ hC.resolve_left h2nm⟩
  let δ : ℤ → K := fun n ↦ (ψ (dfM κ n)).modeM (n + j)
  have hM_eq (n : ℤ) : ψ (dfM κ n) =
      δ n • dfM κ (n + j) + dfCentral κ (0, (ψ (dfM κ n)).central.2) := by
    have hs := modeShape_even κ GZ (hM_mem n)
    have hZ := ((mem_extGrading_iff κ _ _ GZ).mp (hM_mem n)).2.2
    have h1 : (ψ (dfM κ n)).central.1 = 0 := by
      by_cases hnj : n + j = 0
      · exact (hM_modeL n).2 hnj
      · exact hGZ1 _ (by omega) _ hZ
    rw [(hM_modeL n).1, zero_smul, zero_add] at hs
    conv_lhs =>
      rw [hs, show (ψ (dfM κ n)).central = (0, (ψ (dfM κ n)).central.2) from Prod.ext h1 rfl]
  let α : ℤ → K := fun n ↦ (ψ (dfL κ n)).modeM (n + j)
  have hL_tmp (n : ℤ) : ψ (dfL κ n) =
      c₀ • dfL κ n + α n • dfM κ (n + j) + dfCentral κ (0, (ψ (dfL κ n)).central.2) := by
    have hs := modeShape_even κ GZ (hL_mem n)
    have h1 : (ψ (dfL κ n)).modeL (n + j) • dfL κ (n + j) = c₀ • dfL κ n := by
      by_cases hj : j = 0
      · subst hj; simp [congrArg (fun f : ℤ →₀ K ↦ f n) (hcL n).1]
      · have hc := hc₀_ne hj
        simp [congrArg (fun f : ℤ →₀ K ↦ f (n + j)) (hcL n).1, hc]
    conv_lhs =>
      rw [hs, h1,
        show (ψ (dfL κ n)).central = (0, (ψ (dfL κ n)).central.2) from Prod.ext (hcL n).2 rfl]
  have hα : ∀ n : ℤ, α n = 0 := alpha_eq_zero lam (j + 2 * t - 1) hlam α fun m n ↦ by
    have hbr := h2ψ (dfL κ m) (dfL κ n)
    rw [df_lie_L_L, map_add, map_smul, hL_tmp (m + n)] at hbr
    conv_rhs at hbr => rw [hL_tmp m, hL_tmp n]
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      df_lie_L_L, df_lie_M_L, df_lie_L_M, hLM, dfCentral_zero, add_zero] at hbr
    have hψc : (ψ (dfCentral κ (κ.LL m n))).modeM (m + n + j) = 0 := by
      have hcm := ((mem_center_iff_of_lam_ne_zero hlam_ne).mp
        (mem_center_of_mem_inv_two two_ne_zero hψ.1 (dfCentral_mem_center (κ.LL m n)))).2.1
      simp [hcm]
    have hm := congrArg (fun u : DeformativeExt κ ↦ u.modeM (m + n + j)) hbr
    simp only [add_modeM, smul_modeM, dfL_modeM, dfM_modeM, dfCentral_modeM, add_zero, smul_zero,
      zero_add, hψc, Finsupp.add_apply, Finsupp.smul_apply,
      show n + (m + j) = m + n + j by omega, show m + (n + j) = m + n + j by omega,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, neg_modeM, Finsupp.neg_apply] at hm
    push_cast at hm ⊢
    linear_combination hm - (α m - α n) * h2inv
  have hL_eq (n : ℤ) : ψ (dfL κ n) =
      c₀ • dfL κ n + dfCentral κ (0, (ψ (dfL κ n)).central.2) := by
    conv_lhs => rw [hL_tmp n, hα n, zero_smul, add_zero]
  have hLM_eq (m n : ℤ) : 2 * ((n : K) - (lam : K) * m + 2 * t - 1) * δ (m + n) =
      c₀ * ((n : K) - (lam : K) * m + 2 * t - 1) +
        ((n : K) + j - (lam : K) * m + 2 * t - 1) * δ n := by
    have hmu : (2 : K) * ((t : K) - (2 : K)⁻¹) = 2 * (t : K) - 1 := by
      linear_combination -h2inv
    have hbr := h2ψ (dfL κ m) (dfM κ n)
    rw [df_lie_L_M, hLM m n, dfCentral_zero, add_zero, map_smul, hM_eq (m + n)] at hbr
    conv_rhs at hbr => rw [hL_eq m, hM_eq n]
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      df_lie_L_M, hLM, dfCentral_zero, add_zero] at hbr
    have hm := congrArg (fun u : DeformativeExt κ ↦ u.modeM (m + n + j)) hbr
    by_cases hj : j = 0
    · subst hj
      simp only [add_zero, add_modeM, smul_modeM, dfM_modeM, dfCentral_modeM, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hm
      push_cast at hm ⊢; rw [hmu] at hm; linear_combination hm
    · simp only [hc₀_ne hj, zero_smul, zero_add, add_zero, add_modeM, smul_modeM, dfM_modeM,
        dfCentral_modeM, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        show m + (n + j) = m + n + j by omega] at hm
      rw [hc₀_ne hj, zero_mul, zero_add]
      push_cast at hm ⊢; rw [hmu] at hm; linear_combination hm
  have hYY_eq (m n : ℤ) : 2 * ((n : K) - m) * δ (m + n + 1) =
      ((n : K) - m - j) * σ m + ((n : K) - m + j) * σ n := by
    have hbr := h2ψ (dfY κ m) (dfY κ n)
    rw [df_lie_Y_Y, hYY m n, dfCentral_zero, add_zero, map_smul, hM_eq (m + n + 1)] at hbr
    conv_rhs at hbr => rw [hY_eq m, hY_eq n]
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      add_zero, df_lie_Y_Y, hYY, dfCentral_zero] at hbr
    have hm := congrArg (fun u : DeformativeExt κ ↦ u.modeM (m + n + j + 1)) hbr
    simp only [add_modeM, smul_modeM, dfM_modeM, dfCentral_modeM, add_zero, Finsupp.smul_apply,
      Finsupp.add_apply, show m + n + 1 + j = m + n + j + 1 by omega,
      show m + j + n + 1 = m + n + j + 1 by omega,
      show m + (n + j) + 1 = m + n + j + 1 by omega, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at hm
    push_cast at hm ⊢
    linear_combination hm
  have hδ (n : ℤ) : δ n = if j = 0 then c₀ else 0 := by
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte]
      have hne : ∀ n : ℤ, n ≠ 1 - 2 * t → δ n = c₀ := fun n hn ↦ by
        have h := hLM_eq 0 n; simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at h
        have hmul : ((n : K) + 2 * t - 1) * (δ n - c₀) = 0 := by linear_combination h
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
          (by exact_mod_cast (by omega : n + 2 * t - 1 ≠ 0)))
      by_cases hn : n = 1 - 2 * t
      · subst hn
        have h1 := hLM_eq 1 (1 - 2 * t); rw [hne (1 + (1 - 2 * t)) (by omega)] at h1
        have hmul : (-(lam : K)) * (δ (1 - 2 * t) - c₀) = 0 := by
          push_cast at h1 ⊢; linear_combination -h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hlam_ne))
      · exact hne n hn
    · simp only [hj, ↓reduceIte]; have hc0 := hc₀_ne hj
      have hne : ∀ n : ℤ, n ≠ j - 2 * t + 1 → δ n = 0 := fun n hn ↦ by
        have h := hLM_eq 0 n
        rw [hc0, zero_mul, zero_add, Int.cast_zero, mul_zero, sub_zero, zero_add] at h
        have hmul : ((n : K) - j + 2 * t - 1) * δ n = 0 := by linear_combination h
        exact (mul_eq_zero.mp hmul).resolve_left
          (by exact_mod_cast (by omega : n - j + 2 * t - 1 ≠ 0))
      by_cases hn : n = j - 2 * t + 1
      · subst hn
        have h1 := hLM_eq 1 (j - 2 * t + 1)
        rw [hne (1 + (j - 2 * t + 1)) (by omega), hc0, mul_zero, zero_mul, zero_add] at h1
        have hne_c : ((j - 2 * t + 1 : ℤ) : K) + j - (lam : K) * (1 : ℤ) + 2 * t - 1 ≠ 0 := by
          rcases hlam with rfl | rfl <;> exact_mod_cast (by omega)
        exact (mul_eq_zero.mp h1.symm).resolve_left hne_c
      · exact hne n hn
  have hσ (m : ℤ) : σ m = if j = 0 then c₀ else 0 := by
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte]
      have hsum : ∀ p q : ℤ, p ≠ q → σ p + σ q = 2 * c₀ := fun p q hpq ↦ by
        have h := hYY_eq p q
        rw [hδ (p + q + 1), ite_eq_left_iff.mpr (by intro h; exact absurd rfl h)] at h
        have hmul : ((q : K) - p) * (σ p + σ q - 2 * c₀) = 0 := by
          push_cast at h ⊢; linear_combination -h
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
          (by exact_mod_cast (by omega : q - p ≠ 0)))
      have h2eq : (2 : K) * (σ m - c₀) = 0 := by
        linear_combination hsum m (m + 1) (by omega) - hsum (m + 1) (m + 2) (by omega) +
          hsum m (m + 2) (by omega)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left two_ne_zero)
    · simp only [hj, ↓reduceIte]
      have h := hYY_eq m (m - j)
      rw [hδ (m + (m - j) + 1), ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_zero] at h
      have hmul : (-2 * (j : K)) * σ m = 0 := by push_cast at h ⊢; linear_combination -h
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hj))
  refine ⟨c₀, hc₀_ne, hCL_modeL, hCL_cent1, hL_eq,
    fun n ↦ by simpa only [hδ n] using hM_eq n, fun n ↦ by simpa only [hσ n] using hY_eq n⟩

private lemma homog_odd_core {K Z₀ : Type*} [Field K] [CharZero K]
    [AddCommGroup Z₀] [Module K Z₀] {lamK : K} {lam : ℤ} (hlamK : lamK = (lam : K))
    (hlam : lam = -3 ∨ lam = -1) (t j : ℤ)
    (κ : DeformativeCocycle K lamK ((t : K) - (2 : K)⁻¹) (K × Z₀))
    (hLM : ∀ m n : ℤ, κ.LM m n = 0) (hYY : ∀ m n : ℤ, κ.YY m n = 0)
    (GZ : ℤ → Submodule K (K × Z₀)) [GradedLieAlgebra (intGrading κ GZ)]
    (hGZ1 : ∀ g : ℤ, g ≠ 0 → ∀ z ∈ GZ g, z.1 = 0)
    (hEvenNe : ∀ g : ℤ, g ≠ 0 → Even g → ∀ Θ : DeformativeExt κ →ₗ[K] DeformativeExt κ,
      LieAlgebra.IsHomogeneousDeltaDerivation (intGrading κ GZ) ((2 : K)⁻¹) g Θ → Θ = 0)
    {ψ : DeformativeExt κ →ₗ[K] DeformativeExt κ}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (intGrading κ GZ) ((2 : K)⁻¹) (2 * j + 1) ψ) :
    (∀ n : ℤ, ψ (dfL κ n) = dfCentral κ (0, (ψ (dfL κ n)).central.2)) ∧
    (∀ n : ℤ, ψ (dfM κ n) = dfCentral κ (0, (ψ (dfM κ n)).central.2)) ∧
    (∀ n : ℤ, ψ (dfY κ n) = dfCentral κ (ψ (dfY κ n)).central) := by
  classical
  subst hlamK
  let mu : K := (t : K) - (2 : K)⁻¹
  have h2ψ := two_smul_half hψ.1
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have hlam_ne : (lam : K) ≠ 0 := by rcases hlam with rfl | rfl <;> norm_num
  let α : ℤ → K := fun n ↦ (ψ (dfL κ n)).modeY (n + j)
  let β : ℤ → K := fun n ↦ (ψ (dfM κ n)).modeY (n + j)
  let γ : ℤ → K := fun n ↦ (ψ (dfY κ n)).modeL (n + j + 1)
  let δ : ℤ → K := fun n ↦ (ψ (dfY κ n)).modeM (n + j + 1)
  have hL_shape (n : ℤ) : ψ (dfL κ n) =
      α n • dfY κ (n + j) + dfCentral κ (0, (ψ (dfL κ n)).central.2) :=
    modeShape_odd_Y κ GZ hGZ1 <| (show 2 * (n + j) + 1 = (2 * j + 1) + 2 * n by omega) ▸
      hψ.map_mem (dfL_mem_extGrading κ _ _ GZ n)
  have hM_shape (n : ℤ) : ψ (dfM κ n) =
      β n • dfY κ (n + j) + dfCentral κ (0, (ψ (dfM κ n)).central.2) :=
    modeShape_odd_Y κ GZ hGZ1 <| (show 2 * (n + j) + 1 = (2 * j + 1) + 2 * n by omega) ▸
      hψ.map_mem (dfM_mem_extGrading κ _ _ GZ n)
  have hY_shape (n : ℤ) : ψ (dfY κ n) =
      γ n • dfL κ (n + j + 1) + δ n • dfM κ (n + j + 1) +
        dfCentral κ (ψ (dfY κ n)).central :=
    modeShape_even κ GZ <| (show 2 * (n + j + 1) = (2 * j + 1) + (2 * n + 1) by omega) ▸
      hψ.map_mem (dfY_mem_extGrading κ _ _ GZ n)
  have hcomm_ne : ∀ n : ℤ, n ≠ -j - 1 → ∀ x : DeformativeExt κ,
      ψ ⁅x, dfY κ n⁆ = ⁅ψ x, dfY κ n⁆ ∧ ψ ⁅x, dfY κ n⁆ = ⁅x, ψ (dfY κ n)⁆ := fun n hn x ↦ by
    have hΘ := isHomogeneousDeltaDerivation_commutator_ad (intGrading κ GZ)
      (dfY_mem_extGrading κ _ _ GZ n) hψ
    rw [show (2 * j + 1) + (2 * n + 1) = 2 * (j + n + 1) by omega] at hΘ
    have hqx := LinearMap.congr_fun
      (hEvenNe (2 * (j + n + 1)) (by omega) ⟨j + n + 1, by omega⟩ _ hΘ) x
    rw [commutator_ad_apply, LinearMap.zero_apply, sub_eq_zero] at hqx
    refine ⟨hqx, ?_⟩
    have h2 := h2ψ x (dfY κ n)
    rw [← hqx, two_smul] at h2
    exact add_left_cancel h2
  have hβ (m : ℤ) : β m = 0 := by
    obtain ⟨n, hn1, _, _⟩ := exists_mem_ne_three (a := -j - 1) (b := m + j) (c := 0)
    have h1 := (hcomm_ne n hn1 (dfM κ m)).1
    rw [df_lie_M_Y, hM_shape m] at h1
    simp only [add_lie, smul_lie, df_lie_central_left, add_zero, df_lie_Y_Y, hYY,
      dfCentral_zero] at h1
    have hcm : (ψ (dfCentral κ (κ.MY m n))).modeM = 0 :=
      ((mem_center_iff_of_lam_ne_zero hlam_ne).mp
        (mem_center_of_mem_inv_two two_ne_zero hψ.1 (dfCentral_mem_center _))).2.1
    have hm := congrArg (fun u : DeformativeExt κ ↦ u.modeM (m + j + n + 1)) h1
    simp only [hcm, Finsupp.zero_apply, smul_modeM, dfM_modeM, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hm
    push_cast at hm
    exact (mul_eq_zero.mp hm.symm).resolve_right (by exact_mod_cast (by omega : n - (m + j) ≠ 0))
  have hγ (m : ℤ) : γ m = 0 := by
    obtain ⟨n, hn1, _, _⟩ := exists_mem_ne_three (a := -j - 1) (b := -m - j - 1 - t) (c := -t)
    have h1 := (hcomm_ne n hn1 (dfY κ m)).1
    rw [df_lie_Y_Y, hYY m n, dfCentral_zero, add_zero, map_smul, hM_shape (m + n + 1), hβ,
      zero_smul, zero_add, hY_shape m] at h1
    simp only [add_lie, smul_lie, df_lie_L_Y, df_lie_M_Y, df_lie_central_left, add_zero] at h1
    have hy := congrArg (fun u : DeformativeExt κ ↦ u.modeY (m + j + 1 + n)) h1
    simp only [smul_modeY, add_modeY, dfY_modeY, dfCentral_modeY,
      Finsupp.smul_apply, Finsupp.zero_apply, smul_zero, add_zero, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hy
    have hcoeff : ((n : K) + (2 : K)⁻¹ - ((lam : K) + 1) * (2 : K)⁻¹ * ((m + j + 1 : ℤ) : K) +
        mu) ≠ 0 := by
      rcases hlam with rfl | rfl
      · have hne : ((n : K) + m + j + 1 + t) ≠ 0 := by
          exact_mod_cast (by omega : n + m + j + 1 + t ≠ 0)
        simp only [mu]; push_cast; intro heq; apply hne; linear_combination heq - h2inv
      · have hne : ((n : K) + t) ≠ 0 := by exact_mod_cast (by omega : n + t ≠ 0)
        simp only [mu]; push_cast; intro heq; apply hne; linear_combination heq
    exact (mul_eq_zero.mp hy.symm).resolve_right hcoeff
  have hLY_eq {m n : ℤ} (hn : n ≠ -j - 1) :
      ((n : K) + (2 : K)⁻¹ - ((lam : K) + 1) * (2 : K)⁻¹ * (m : K) + mu) * δ (m + n) =
        ((n : K) + j - (lam : K) * m + 2 * t) * δ n ∧
      ((n : K) + (2 : K)⁻¹ - ((lam : K) + 1) * (2 : K)⁻¹ * (m : K) + mu) * δ (m + n) =
        α m * ((n : K) - m - j) := by
    obtain ⟨h1, h2⟩ := hcomm_ne n hn (dfL κ m)
    have hcmM : (ψ (dfCentral κ (κ.LY m n))).modeM = 0 :=
      ((mem_center_iff_of_lam_ne_zero hlam_ne).mp
        (mem_center_of_mem_inv_two two_ne_zero hψ.1 (dfCentral_mem_center _))).2.1
    have hLHS : (ψ ⁅dfL κ m, dfY κ n⁆).modeM (m + n + j + 1) =
        ((n : K) + (2 : K)⁻¹ - ((lam : K) + 1) * (2 : K)⁻¹ * (m : K) + mu) * δ (m + n) := by
      rw [df_lie_L_Y, map_add ψ, map_smul ψ, add_modeM, smul_modeM, hcmM, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.zero_apply, add_zero, smul_eq_mul]
    have hm1 := congrArg (fun u : DeformativeExt κ ↦ u.modeM (m + n + j + 1)) h1
    have hm2 := congrArg (fun u : DeformativeExt κ ↦ u.modeM (m + n + j + 1)) h2
    rw [hLHS, hL_shape m] at hm1
    rw [hLHS, hY_shape n, hγ n, zero_smul, zero_add] at hm2
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      add_zero, df_lie_Y_Y, hYY, df_lie_L_M, hLM, dfCentral_zero, smul_modeM, dfM_modeM,
      Finsupp.smul_apply, show m + j + n + 1 = m + n + j + 1 by omega,
      show m + (n + j + 1) = m + n + j + 1 by omega, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at hm1 hm2
    push_cast at hm1 hm2 ⊢
    refine ⟨by linear_combination hm2 - δ n * h2inv, by linear_combination hm1⟩
  have hδα : (∀ k : ℤ, δ k = 0) ∧ (∀ m : ℤ, α m = 0) := by
    rcases hlam with rfl | rfl
    · have hL3 {m n : ℤ} (hn : n ≠ -j - 1) : ((m : K) + n + t) * δ (m + n) =
          ((n : K) + j + 3 * m + 2 * t) * δ n ∧
          ((m : K) + n + t) * δ (m + n) = α m * ((n : K) - m - j) := by
        obtain ⟨h1, h2⟩ := hLY_eq hn
        have hc : ((n : K) + (2 : K)⁻¹ - ((-3 : ℤ) + 1) * (2 : K)⁻¹ * (m : K) + mu) =
            (m : K) + n + t := by simp only [mu]; push_cast; linear_combination h2inv
        rw [hc] at h1 h2; push_cast at h1 h2
        have h1' : ((m : K) + n + t) * δ (m + n) = ((n : K) + j + 3 * m + 2 * t) * δ n := by
          linear_combination h1
        exact ⟨h1', h2⟩
      have hδ_ne : ∀ k : ℤ, k ≠ -t → δ k = 0 := fun k hk ↦ by
        have h_kill : ∀ n : ℤ, n ≠ -j - 1 → 2 * n ≠ j - t → δ n = 0 := fun n hnj hn ↦ by
          have h := (hL3 (m := -n - t) hnj).1
          rw [show ((-n - t : ℤ) : K) + n + t = 0 by push_cast; ring, zero_mul] at h
          have hm : ((j : K) - t - 2 * n) * δ n = 0 := by push_cast at h; linear_combination -h
          exact (mul_eq_zero.mp hm).resolve_left (by exact_mod_cast (by omega : j - t - 2 * n ≠ 0))
        let n : ℤ := 1 + max (j - t) (-(j - t)) + max (-j - 1) (-(-j - 1))
        have hn1 : n ≠ -j - 1 := by dsimp [n]; omega
        have hn2 : 2 * n ≠ j - t := by dsimp [n]; omega
        have hk' := (hL3 (m := k - n) hn1).1
        rw [h_kill n hn1 hn2, mul_zero, show k - n + n = k by omega] at hk'
        exact (mul_eq_zero.mp hk').resolve_left (by exact_mod_cast (by omega : k - n + n + t ≠ 0))
      have hα (m : ℤ) : α m = 0 := by
        obtain ⟨n, hn1, hn2, hn3⟩ := exists_mem_ne_three (a := -m - t) (b := m + j) (c := -j - 1)
        have h := (hL3 (m := m) hn3).2; rw [hδ_ne (m + n) (by omega), mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_right (by exact_mod_cast (by omega : n - m - j ≠ 0))
      refine ⟨fun k ↦ ?_, hα⟩
      by_cases hk : k = -t
      · subst hk
        let m : ℤ := if j + t + 3 = 0 then 2 else 1
        have hbr := h2ψ (dfL κ m) (dfY κ (-t))
        have hc : ((-t : ℤ) : K) + (2 : K)⁻¹ - ((-3 : ℤ) + 1) * (2 : K)⁻¹ * (m : K) + mu = m := by
          simp only [mu]; push_cast; linear_combination h2inv
        rw [df_lie_L_Y, hc, show m + -t = m - t by omega, map_add, map_smul, hL_shape m, hα m,
          zero_smul, zero_add, df_lie_central_left, zero_add, hY_shape (-t), hγ (-t), zero_smul,
          zero_add, lie_add, lie_smul, df_lie_central_right, add_zero, df_lie_L_M, hLM,
          dfCentral_zero, add_zero] at hbr
        have hcmM : (ψ (dfCentral κ (κ.LY m (-t)))).modeM (m - t + j + 1) = 0 := by
          have hcm := ((mem_center_iff_of_lam_ne_zero hlam_ne).mp
            (mem_center_of_mem_inv_two two_ne_zero hψ.1
              (dfCentral_mem_center (κ := κ) (κ.LY m (-t))))).2.1
          simp [hcm]
        have hm := congrArg (fun u : DeformativeExt κ ↦ u.modeM (m - t + j + 1)) hbr
        rw [hY_shape (m - t), hγ (m - t), zero_smul, zero_add] at hm
        simp only [add_modeM, smul_modeM, dfM_modeM, dfCentral_modeM, add_zero, Finsupp.add_apply,
          Finsupp.smul_apply, hcmM, Finsupp.single_eq_same, smul_eq_mul, mul_one,
          show δ (m - t) = 0 from hδ_ne (m - t) (by omega), mul_zero,
          show m + (-t + j + 1) = m - t + j + 1 by omega] at hm
        have hcoeff : (((-t + j + 1 : ℤ) : K) - (-3 : ℤ) * m + 2 * mu) ≠ 0 := by
          have hne : ((j : K) + t + 3 * m) ≠ 0 := by
            dsimp [m]; split_ifs
            · exact_mod_cast (by omega : j + t + 3 * 2 ≠ 0)
            · exact_mod_cast (by omega : j + t + 3 * 1 ≠ 0)
          simp only [mu]; push_cast; intro heq; apply hne; linear_combination heq + h2inv
        exact (mul_eq_zero.mp hm.symm).resolve_right hcoeff
      · exact hδ_ne k hk
    · have hL1 {m n : ℤ} (hn : n ≠ -j - 1) : ((n : K) + t) * δ (m + n) =
          ((m : K) + n + j + 2 * t) * δ n ∧
          ((n : K) + t) * δ (m + n) = α m * ((n : K) - m - j) := by
        obtain ⟨h1, h2⟩ := hLY_eq hn
        have hc : ((n : K) + (2 : K)⁻¹ - ((-1 : ℤ) + 1) * (2 : K)⁻¹ * (m : K) + mu) =
            (n : K) + t := by simp only [mu]; push_cast; ring
        rw [hc] at h1 h2; push_cast at h1 h2
        rw [show (n : K) + j - -1 * (m : K) + 2 * t = m + n + j + 2 * t by ring] at h1
        exact ⟨h1, h2⟩
      have hδ : ∀ k : ℤ, δ k = 0 := by
        by_cases hjt : j + t = 0
        · have hj_eq : j = -t := by omega
          subst hj_eq
          let n₀ : ℤ := if t = 1 then 1 else 1 - t
          have hn₀_ne : n₀ ≠ -(-t) - 1 := by dsimp [n₀]; split_ifs <;> omega
          have hn₀_t : ((n₀ : K) + t) ≠ 0 := by
            dsimp [n₀]; split_ifs
            · exact_mod_cast (by omega : (1 : ℤ) + t ≠ 0)
            · exact_mod_cast (by omega : (1 - t) + t ≠ 0)
          have hk_rel (k : ℤ) : ((n₀ : K) + t) * δ k = ((k : K) + t) * δ n₀ := by
            have h := (hL1 (m := k - n₀) hn₀_ne).1
            rw [show k - n₀ + n₀ = k by omega] at h
            push_cast at h ⊢; linear_combination h
          have h12 := (hL1 (m := n₀ + t) hn₀_ne).2
          have hz : ((n₀ : K) - (n₀ + t : ℤ) - (-t : ℤ)) = 0 := by push_cast; ring
          rw [hz, mul_zero, hk_rel (n₀ + t + n₀)] at h12
          have h2nt : ((n₀ + t + n₀ : ℤ) : K) + t = 2 * ((n₀ : K) + t) := by push_cast; ring
          rw [h2nt] at h12
          have hd0 : δ n₀ = 0 := (mul_eq_zero.mp h12).resolve_left
            (mul_ne_zero two_ne_zero hn₀_t)
          intro k; have h := hk_rel k; rw [hd0, mul_zero] at h
          exact (mul_eq_zero.mp h).resolve_left hn₀_t
        · have hne : ∀ n : ℤ, n ≠ -j - 1 → δ n = 0 := fun n hn ↦ by
            have h := (hL1 (m := 0) hn).1; rw [zero_add, Int.cast_zero, zero_add] at h
            have hm : ((j : K) + t) * δ n = 0 := by linear_combination -h
            exact (mul_eq_zero.mp hm).resolve_left (by exact_mod_cast hjt)
          let n₀ : ℤ := 1 + max (-j - 1) (-(-j - 1)) + max (-t) (-(-t))
          have hn₀_ne : n₀ ≠ -j - 1 := by dsimp [n₀]; omega
          have hn₀_t : n₀ + t ≠ 0 := by dsimp [n₀]; omega
          have hn₀ : δ n₀ = 0 := hne n₀ hn₀_ne
          intro k; by_cases hk : k = -j - 1
          · subst hk; have h := (hL1 (m := -j - 1 - n₀) hn₀_ne).1
            rw [hn₀, mul_zero, show -j - 1 - n₀ + n₀ = -j - 1 by omega] at h
            exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn₀_t)
          · exact hne k hk
      refine ⟨hδ, fun m ↦ ?_⟩
      obtain ⟨n, _, hn2, hn3⟩ := exists_mem_ne_three (a := 0) (b := m + j) (c := -j - 1)
      have h := (hL1 (m := m) hn3).2; rw [hδ (m + n), mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_right (by exact_mod_cast (by omega : n - m - j ≠ 0))
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa only [hδα.2 n, zero_smul, zero_add] using hL_shape n
  · simpa only [hβ n, zero_smul, zero_add] using hM_shape n
  · simpa only [hγ n, hδα.1 n, zero_smul, zero_add] using hY_shape n

end SharedHelpers

/-! ### 1. Type-2 Central Extension $\widetilde{L_{-3,\mu}}^2$ (`DeformativeSV2`) -/

section Type2SV2

section SV2Defs

variable (K : Type*) [Field K] [CharZero K] [DecidableEq K] (t : ℤ)

/-- Two-parameter family of nontrivial `2⁻¹`-derivations on `DeformativeSV2 K ((t : K) - 2⁻¹)`,
mapping `dfY _ (-t)` to `dfCentral _ (w₁, w₂)` and annihilating all other basis vectors. -/
noncomputable def sv2CentralDeriv (w₁ w₂ : K) :
    DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV2 K ((t : K) - (2 : K)⁻¹) where
  toFun x := x.modeY (-t) • dfCentral (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) (w₁, w₂)
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [smul_smul]

/-- Evaluation formula for `sv2CentralDeriv`. -/
@[simp, grind =]
theorem sv2CentralDeriv_apply (w₁ w₂ : K) (x : DeformativeSV2 K ((t : K) - (2 : K)⁻¹)) :
    sv2CentralDeriv K t w₁ w₂ x =
      x.modeY (-t) • dfCentral (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) (w₁, w₂) := by rfl

/-- Two-parameter family of nontrivial transposed Poisson multiplications on
`DeformativeSV2 K ((t : K) - 2⁻¹)`. -/
noncomputable def sv2TPMul (a b : K) :
    DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K]
      DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV2 K ((t : K) - (2 : K)⁻¹) :=
  LinearMap.mk₂ K
    (fun x y ↦ (x.modeY (-t) * y.modeY (-t)) •
      dfCentral (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) (a, b))
    (fun x₁ x₂ y ↦ by simp [add_mul, add_smul])
    (fun r x y ↦ by simp [mul_assoc, smul_smul])
    (fun x y₁ y₂ ↦ by simp [mul_add, add_smul])
    (fun r x y ↦ by simp [mul_left_comm, smul_smul])

/-- Evaluation formula for `sv2TPMul`. -/
@[simp, grind =]
theorem sv2TPMul_apply (a b : K) (x y : DeformativeSV2 K ((t : K) - (2 : K)⁻¹)) :
    sv2TPMul K t a b x y =
      (x.modeY (-t) * y.modeY (-t)) •
        dfCentral (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) (a, b) := by rfl

end SV2Defs

section SV2Derivations

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {t : ℤ}

private lemma sv2_bracket_modeY_neg (x y : DeformativeSV2 K ((t : K) - (2 : K)⁻¹)) :
    ⁅x, y⁆.modeY (-t) = 0 := by
  let f : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K]
      DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] K :=
    LinearMap.mk₂ K (fun u v ↦ ⁅u, v⁆.modeY (-t))
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have hf0 : f = 0 := by
    refine linearMap_ext (fun m ↦ linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
        (fun z ↦ ?_))
      (fun m ↦ linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun z ↦ ?_))
      (fun m ↦ linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun z ↦ ?_))
      (fun z ↦ linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun w ↦ ?_))
    all_goals
      simp only [f, LinearMap.mk₂_apply, LinearMap.zero_apply, df_lie_L_L, df_lie_L_M, df_lie_L_Y,
        df_lie_M_L, df_lie_M_M, df_lie_M_Y, df_lie_Y_L, df_lie_Y_M, df_lie_Y_Y,
        df_lie_central_left, df_lie_central_right, add_modeY, smul_modeY, neg_modeY, zero_modeY,
        dfL_modeY, dfM_modeY, dfY_modeY, dfCentral_modeY, Finsupp.zero_apply, Finsupp.neg_apply,
        Finsupp.smul_apply, smul_zero, add_zero, neg_zero, smul_eq_mul, neg_eq_zero]
    · by_cases hmn : m + n = -t
      · have ht : (m : K) + n + t = 0 := by exact_mod_cast (by omega : m + n + t = 0)
        rw [show ((n : K) + (2 : K)⁻¹ - (-3 + 1) * (2 : K)⁻¹ * (m : K) +
          ((t : K) - (2 : K)⁻¹)) = 0 by linear_combination ht + m * h2inv, zero_mul]
      · simp [Finsupp.single_eq_of_ne (by omega : (-t : ℤ) ≠ m + n)]
    · by_cases hmn : n + m = -t
      · have ht : (n : K) + m + t = 0 := by exact_mod_cast (by omega : n + m + t = 0)
        rw [show ((m : K) + (2 : K)⁻¹ - (-3 + 1) * (2 : K)⁻¹ * (n : K) +
          ((t : K) - (2 : K)⁻¹)) = 0 by linear_combination ht + n * h2inv, zero_mul]
      · simp [Finsupp.single_eq_of_ne (by omega : (-t : ℤ) ≠ n + m)]
  exact LinearMap.congr_fun (LinearMap.congr_fun hf0 x) y

/-- Every `sv2CentralDeriv K t w₁ w₂` is a `(2 : K)⁻¹`-derivation of
`DeformativeSV2 K ((t : K) - 2⁻¹)`. -/
theorem isDeltaDerivation_sv2CentralDeriv (w₁ w₂ : K) :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (sv2CentralDeriv K t w₁ w₂) := fun x y ↦ by
  simp only [sv2CentralDeriv_apply, sv2_bracket_modeY_neg, zero_smul, smul_lie, lie_smul,
    df_lie_central_left, df_lie_central_right, smul_zero, add_zero]

private lemma sv2_bracket_L1_Y (n : ℤ) :
    ⁅dfL (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) 1,
      dfY (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) (n - 1)⁆ =
      ((n + t : ℤ) : K) • dfY (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) n +
        (if n + t = 0 then dfCentral (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) (0, 1) else 0) := by
  let mu : K := (t : K) - (2 : K)⁻¹
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  rw [df_lie_L_Y, show (1 : ℤ) + (n - 1) = n by omega,
    show ((n - 1 : ℤ) : K) + (2 : K)⁻¹ - (-3 + 1) * (2 : K)⁻¹ * (1 : ℤ) + mu =
      ((n + t : ℤ) : K) by simp only [mu]; push_cast; linear_combination h2inv]
  congr 1; rw [cocycleSV2_LY]
  by_cases hnt : n + t = 0
  · have htK : (n : K) + t = 0 := by exact_mod_cast hnt
    have hcond : ((1 : ℤ) : K) + ((n - 1 : ℤ) : K) + mu + algebraMap ℚ K (2⁻¹) = 0 := by
      simp only [mu, algebraMap_inv_two]; push_cast; linear_combination htK
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, ite_eq_left_iff.mpr fun h ↦ absurd hnt h]
  · have htK : (n : K) + t ≠ 0 := by exact_mod_cast hnt
    have hcond : ((1 : ℤ) : K) + ((n - 1 : ℤ) : K) + mu + algebraMap ℚ K (2⁻¹) ≠ 0 := by
      simp only [mu, algebraMap_inv_two]; push_cast; intro h; apply htK; linear_combination h
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, ite_eq_right_iff.mpr fun h ↦ absurd h hnt]
    ext <;> simp

private lemma sv2_homog_even {j : ℤ}
    {ψ : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV2 K ((t : K) - (2 : K)⁻¹)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv2Grading K ((t : K) - (2 : K)⁻¹))
      ((2 : K)⁻¹) (2 * j) ψ) :
    (j ≠ 0 → ψ = 0) ∧
      (j = 0 → ∃ c w₂ : K, ψ = c • LinearMap.id + sv2CentralDeriv K t 0 w₂) := by
  let mu : K := (t : K) - (2 : K)⁻¹
  let κ := cocycleSV2 K mu
  have hoff : intDegOffset (mu + algebraMap ℚ K (2⁻¹)) = t :=
    intDegOffset_eq (by rw [algebraMap_inv_two]; simp [mu])
  have hGZ1 : ∀ g : ℤ, g ≠ 0 → ∀ z ∈ sv2CentralGrading K mu g, z.1 = 0 := fun g hg z hz ↦ by
    rw [sv2CentralGrading_def, mem_prodGrading_iff, scalarGrading_of_ne K hg,
      Submodule.mem_bot] at hz
    exact hz.1
  have hc2 (g : ℤ) (hg : 2 * j + g ≠ 1 - 2 * t) {x : DeformativeSV2 K mu}
      (hx : x ∈ sv2Grading K mu g) : (ψ x).central.2 = 0 := by
    have hmem := ((mem_extGrading_iff κ _ _ (sv2CentralGrading K mu)).mp (hψ.map_mem hx)).2.2
    rw [sv2CentralGrading_def, hoff, mem_prodGrading_iff, scalarGrading_of_ne K hg,
      Submodule.mem_bot] at hmem
    exact hmem.2
  have hL_c2 (n : ℤ) := hc2 (2 * n) (by omega) (dfL_mem_extGrading κ _ _ (sv2CentralGrading K mu) n)
  have hM_c2 (n : ℤ) := hc2 (2 * n) (by omega) (dfM_mem_extGrading κ _ _ (sv2CentralGrading K mu) n)
  obtain ⟨c₀, hc₀_ne, _, hCL_c1, hL_eq, hM_eq, hY_eq⟩ := homog_even_core
    (show (-3 : K) = ((-3 : ℤ) : K) by norm_num) (Or.inl rfl) t j κ
    (fun m n ↦ by simp [κ, cocycleSV2_LL]) (fun _ _ ↦ by simp [κ])
    (fun _ _ ↦ by simp [κ]) (fun _ _ ↦ by simp [κ]) (fun _ _ ↦ by simp [κ])
    (sv2CentralGrading K mu) hGZ1 hψ
  have hCL_eq : ψ (dfCentral κ (1, 0)) = c₀ • dfCentral κ (1, 0) := by
    have hzc := (mem_center_iff_of_lam_ne_zero (by norm_num : (-3 : K) ≠ 0)).mp
      (mem_center_of_mem_inv_two two_ne_zero hψ.1 (dfCentral_mem_center (1, 0)))
    have h0 := hc2 0 (by omega) (dfCentral_mem_extGrading κ _ _ (sv2CentralGrading K mu)
      (g := 0) (z := (1, 0)) (by simp [sv2CentralGrading_def]))
    dsimp only [κ, mu]
    exact DeformativeExt.ext (by simp [hzc.1]) (by simp [hzc.2.1]) (by simp [hzc.2.2])
      (Prod.ext (by simpa using hCL_c1) (by simpa using h0))
  have h2ψ := two_smul_half hψ.1
  have hZ0 : dfCentral κ (0, 0) = 0 := by ext <;> simp
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hc0 := hc₀_ne hj
    have hY_zero (n : ℤ) : ψ (dfY κ n) = 0 := by
      have hYn : ψ (dfY κ n) = dfCentral κ (0, (ψ (dfY κ n)).central.2) := by
        simpa [hj, hc0] using hY_eq n
      by_cases hnj : n + j = -t
      · have hbr := h2ψ (dfL κ 0) (dfY κ n)
        have hLY0 : κ.LY 0 n = 0 := by
          rw [cocycleSV2_LY, Int.cast_zero, zero_add, algebraMap_inv_two]
          rw [ite_eq_right_iff.mpr fun heq ↦ by
            have : (n : K) + t = 0 := by simp only [mu] at heq; linear_combination heq
            have : n + t = 0 := Int.cast_injective (by simpa using this)
            omega]; rfl
        rw [df_lie_L_Y, hLY0, dfCentral_zero, add_zero, hL_eq 0, hc0, hL_c2 0, hZ0, zero_smul,
          add_zero, zero_lie, zero_add] at hbr
        conv_rhs at hbr => rw [hYn]
        rw [df_lie_central_right, map_smul] at hbr
        have hcoeff : ((n : K) + (2 : K)⁻¹ - (-3 + 1) * (2 : K)⁻¹ * (0 : ℤ) + mu) ≠ 0 := by
          simp only [mu, Int.cast_zero, mul_zero, sub_zero]
          have hnt : ((n : K) + t) ≠ 0 := by exact_mod_cast (by omega : n + t ≠ 0)
          intro heq; apply hnt; linear_combination heq
        rw [add_zero, smul_smul, smul_eq_zero] at hbr
        exact hbr.resolve_left (mul_ne_zero two_ne_zero hcoeff)
      · rw [hYn, hc2 (2 * n + 1) (by omega)
          (dfY_mem_extGrading κ _ _ (sv2CentralGrading K mu) n), hZ0]
    have hCLY_zero : ψ (dfCentral κ (0, 1)) = 0 := by
      have hzc := (mem_center_iff_of_lam_ne_zero (by norm_num : (-3 : K) ≠ 0)).mp
        (mem_center_of_mem_inv_two two_ne_zero hψ.1 (dfCentral_mem_center (κ := κ) (0, 1)))
      have hmem := ((mem_extGrading_iff κ _ _ (sv2CentralGrading K mu)).mp
        (hψ.map_mem (dfCentral_mem_extGrading κ _ _ (sv2CentralGrading K mu) (g := 1 - 2 * t)
          (z := (0, 1)) (by rw [sv2CentralGrading_def, hoff]; simp)))).2.2
      rw [sv2CentralGrading_def, hoff, mem_prodGrading_iff, scalarGrading_of_ne K (by omega),
        scalarGrading_of_ne K (by omega), Submodule.mem_bot, Submodule.mem_bot] at hmem
      exact DeformativeExt.ext (by simp [hzc.1]) (by simp [hzc.2.1]) (by simp [hzc.2.2])
        (Prod.ext (by simpa using hmem.1) (by simpa using hmem.2))
    refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) fun ⟨z₁, z₂⟩ ↦ ?_
    · simpa [κ, mu, hc0, hL_c2 n, hZ0] using hL_eq n
    · simpa [κ, mu, hj, hM_c2 n, hZ0] using hM_eq n
    · exact hY_zero n
    · rw [show (z₁, z₂) = z₁ • (1, 0) + z₂ • (0, 1) by ext <;> simp, dfCentral_add, dfCentral_smul,
        dfCentral_smul, map_add, map_smul, map_smul]
      dsimp only [κ, mu] at hCL_eq hCLY_zero
      rw [hCL_eq, hc0, hCLY_zero]; simp
  · subst hj
    have hY_ne (n : ℤ) (hn : n ≠ -t) : ψ (dfY κ n) = c₀ • dfY κ n := by
      have hc := hc2 (2 * n + 1) (by omega)
        (dfY_mem_extGrading κ _ _ (sv2CentralGrading K mu) n)
      simpa [hc, hZ0] using hY_eq n
    have hCLY_eq : ψ (dfCentral κ (0, 1)) = c₀ • dfCentral κ (0, 1) := by
      have hbr := h2ψ (dfL κ 1) (dfY κ (-t - 1))
      have hLY := sv2_bracket_L1_Y (K := K) (t := t) (-t)
      simp only [neg_add_cancel, Int.cast_zero, zero_smul, zero_add, ↓reduceIte] at hLY
      rw [hLY, hL_eq 1, hL_c2 1, hZ0, add_zero, hY_ne (-t - 1) (by omega), smul_lie,
        lie_smul, hLY, ← two_smul K] at hbr
      exact smul_right_injective _ two_ne_zero hbr
    refine ⟨c₀, (ψ (dfY κ (-t))).central.2, linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
      fun ⟨z₁, z₂⟩ ↦ ?_⟩
    · simpa [κ, mu, hL_c2 n, hZ0] using hL_eq n
    · simpa [κ, mu, hM_c2 n, hZ0] using hM_eq n
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sv2CentralDeriv_apply]
      by_cases hn : n = -t
      · subst hn; simpa [κ, mu] using hY_eq (-t)
      · rw [dfY_modeY, Finsupp.single_eq_of_ne (by omega : (-t : ℤ) ≠ n), zero_smul, add_zero]
        exact hY_ne n hn
    · rw [show (z₁, z₂) = z₁ • (1, 0) + z₂ • (0, 1) by ext <;> simp, dfCentral_add, dfCentral_smul,
        dfCentral_smul, map_add, map_smul, map_smul]
      dsimp only [κ, mu] at hCL_eq hCLY_eq
      rw [hCL_eq, hCLY_eq]
      simp [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, sv2CentralDeriv_apply,
        smul_comm c₀]

private lemma sv2_homog_odd {j : ℤ}
    {ψ : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV2 K ((t : K) - (2 : K)⁻¹)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv2Grading K ((t : K) - (2 : K)⁻¹))
      ((2 : K)⁻¹) (2 * j + 1) ψ) :
    (j ≠ t - 1 → ψ = 0) ∧ (j = t - 1 → ∃ w₁ : K, ψ = sv2CentralDeriv K t w₁ 0) := by
  let mu : K := (t : K) - (2 : K)⁻¹
  let κ := cocycleSV2 K mu
  have hoff : intDegOffset (mu + algebraMap ℚ K (2⁻¹)) = t :=
    intDegOffset_eq (by rw [algebraMap_inv_two]; simp [mu])
  have hGZ1 : ∀ g : ℤ, g ≠ 0 → ∀ z ∈ sv2CentralGrading K mu g, z.1 = 0 := fun g hg z hz ↦ by
    rw [sv2CentralGrading_def, mem_prodGrading_iff, scalarGrading_of_ne K hg,
      Submodule.mem_bot] at hz
    exact hz.1
  have hEvenNe : ∀ g : ℤ, g ≠ 0 → Even g → ∀ Θ : DeformativeSV2 K mu →ₗ[K] DeformativeSV2 K mu,
      LieAlgebra.IsHomogeneousDeltaDerivation (sv2Grading K mu) ((2 : K)⁻¹) g Θ → Θ = 0 := by
    rintro g hg ⟨k, rfl⟩ Θ hΘ
    rw [show k + k = 2 * k by omega] at hΘ
    exact (sv2_homog_even hΘ).1 (by omega)
  obtain ⟨hL_cent, _, hY_cent⟩ := homog_odd_core
    (show (-3 : K) = ((-3 : ℤ) : K) by norm_num) (Or.inl rfl) t j κ
    (fun _ _ ↦ by simp [κ]) (fun _ _ ↦ by simp [κ]) (sv2CentralGrading K mu) hGZ1 hEvenNe hψ
  obtain ⟨hL_zero, hCL_zero⟩ := eq_zero_on_vir_of_range_center κ
    (fun m n ↦ by simp [κ, cocycleSV2_LL]) hψ.1 fun n ↦ hL_cent n ▸ dfCentral_mem_center _
  have h2ψ := two_smul_half hψ.1
  have hM_zero (k : ℤ) : ψ (dfM κ k) = 0 := by
    obtain ⟨p, q, hpq, _⟩ := exists_pair_add_succ_eq k
    have hbr := h2ψ (dfY κ p) (dfY κ q)
    rw [df_lie_Y_Y, cocycleSV2_YY, dfCentral_zero, add_zero, hpq, map_smul, hY_cent p,
      hY_cent q, df_lie_central_left, df_lie_central_right, add_zero, smul_smul] at hbr
    exact (smul_eq_zero.mp hbr).resolve_left (by exact_mod_cast (by omega : 2 * (q - p) ≠ 0))
  have hY_ne (n : ℤ) (hn : n ≠ -t) : ψ (dfY κ n) = 0 := by
    have hcm := h2ψ (dfL κ 1) (dfY κ (n - 1))
    have hLY := sv2_bracket_L1_Y (K := K) (t := t) n
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : n + t ≠ 0), add_zero] at hLY
    rw [hLY, hL_zero 1, zero_lie, zero_add, hY_cent (n - 1), df_lie_central_right, map_smul,
      smul_smul] at hcm
    exact (smul_eq_zero.mp hcm).resolve_left
      (mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : n + t ≠ 0)))
  have hCLY_zero : ψ (dfCentral κ (0, 1)) = 0 := by
    have hbr := h2ψ (dfL κ 1) (dfY κ (-t - 1))
    have hLY := sv2_bracket_L1_Y (K := K) (t := t) (-t)
    simp only [neg_add_cancel, Int.cast_zero, zero_smul, zero_add, ↓reduceIte] at hLY
    rw [hLY, hL_zero 1, zero_lie, zero_add, hY_cent (-t - 1), df_lie_central_right] at hbr
    exact (smul_eq_zero.mp hbr).resolve_left (two_ne_zero : (2 : K) ≠ 0)
  have hYt_c2 : (ψ (dfY κ (-t))).central.2 = 0 := by
    have hmem := ((mem_extGrading_iff κ _ _ (sv2CentralGrading K mu)).mp
      (hψ.map_mem (dfY_mem_extGrading κ _ _ (sv2CentralGrading K mu) (-t)))).2.2
    rw [sv2CentralGrading_def, hoff, mem_prodGrading_iff,
      scalarGrading_of_ne K (by omega : (2 * j + 1) + (2 * (-t) + 1) ≠ 1 - 2 * t),
      Submodule.mem_bot] at hmem
    exact hmem.2
  have hZ0 : dfCentral κ (0, 0) = 0 := by ext <;> simp
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hYt0 : ψ (dfY κ (-t)) = 0 := by
      have hmem := ((mem_extGrading_iff κ _ _ (sv2CentralGrading K mu)).mp
        (hψ.map_mem (dfY_mem_extGrading κ _ _ (sv2CentralGrading K mu) (-t)))).2.2
      rw [sv2CentralGrading_def, mem_prodGrading_iff,
        scalarGrading_of_ne K (by omega : (2 * j + 1) + (2 * (-t) + 1) ≠ 0),
        Submodule.mem_bot] at hmem
      rw [hY_cent (-t), show (ψ (dfY κ (-t))).central = (0, 0) from Prod.ext hmem.1 hYt_c2, hZ0]
    refine linearMap_ext hL_zero hM_zero (fun n ↦ ?_) fun ⟨z₁, z₂⟩ ↦ ?_
    · by_cases hn : n = -t
      · subst hn; exact hYt0
      · exact hY_ne n hn
    · rw [show (z₁, z₂) = z₁ • (1, 0) + z₂ • (0, 1) by ext <;> simp, dfCentral_add, dfCentral_smul,
        dfCentral_smul, map_add, map_smul, map_smul]
      dsimp only [κ, mu] at hCL_zero hCLY_zero
      rw [hCL_zero, hCLY_zero]; simp
  · dsimp only [κ, mu] at hL_zero hM_zero hY_cent hY_ne hCL_zero hCLY_zero hYt_c2
    refine ⟨(ψ (dfY κ (-t))).central.1, linearMap_ext ?_ ?_ (fun n ↦ ?_) fun ⟨z₁, z₂⟩ ↦ ?_⟩
    · intro n; simp [hL_zero n]
    · intro n; simp [hM_zero n]
    · by_cases hn : n = -t
      · subst hn
        rw [hY_cent (-t),
          show (ψ (dfY κ (-t))).central = ((ψ (dfY κ (-t))).central.1, 0) from
            Prod.ext rfl hYt_c2]
        simp [κ, mu]
      · simpa [κ, mu, Finsupp.single_eq_of_ne (by omega : (-t : ℤ) ≠ n)] using hY_ne n hn
    · rw [show (z₁, z₂) = z₁ • (1, 0) + z₂ • (0, 1) by ext <;> simp, dfCentral_add, dfCentral_smul,
        dfCentral_smul, map_add, map_smul, map_smul]
      rw [hCL_zero, hCLY_zero]; simp [κ, mu]

/-- **Full classification of `2⁻¹`-derivations on `DeformativeSV2 K ((t : K) - 2⁻¹)`**:
every `(2 : K)⁻¹`-derivation has the form `c • LinearMap.id + sv2CentralDeriv K t w₁ w₂`. -/
theorem sv2_isDeltaDerivation_inv_two_iff
    {φ : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV2 K ((t : K) - (2 : K)⁻¹)} :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ↔
      ∃ c w₁ w₂ : K, φ = c • LinearMap.id + sv2CentralDeriv K t w₁ w₂ := by
  classical
  refine ⟨fun hφ ↦ ?_, fun ⟨c, w₁, w₂, h⟩ ↦ h ▸
    (LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one
      (mul_inv_cancel₀ two_ne_zero) c).add (isDeltaDerivation_sv2CentralDeriv w₁ w₂)⟩
  obtain ⟨S, hS⟩ := exists_finset_lieSpan_eq_top_SV2 K ((t : K) - (2 : K)⁻¹)
  obtain ⟨T, hT⟩ := hφ.exists_finset_sum_gradeProj (sv2Grading K ((t : K) - (2 : K)⁻¹)) hS
  let f := fun g ↦ LieAlgebra.gradeProj (sv2Grading K ((t : K) - (2 : K)⁻¹)) φ g
  have hzero : ∀ g : ℤ, g ≠ 0 → g ≠ 2 * t - 1 → f g = 0 := fun g hg0 hg1 ↦ by
    have hhom := hφ.isHomogeneousDeltaDerivation_gradeProj (sv2Grading K ((t : K) - (2 : K)⁻¹)) g
    rcases Int.even_or_odd g with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · dsimp only [f]
      rw [show j + j = 2 * j by omega] at hhom ⊢
      exact (sv2_homog_even hhom).1 (by omega)
    · exact (sv2_homog_odd hhom).1 (by omega)
  have hsplit : φ = (if 0 ∈ T then f 0 else 0) +
      (if 2 * t - 1 ∈ T then f (2 * t - 1) else 0) := by
    calc φ = ∑ g ∈ T, f g := hT
      _ = ∑ g ∈ T, ((if g = 0 then f 0 else 0) +
          (if g = 2 * t - 1 then f (2 * t - 1) else 0)) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases hg0 : g = 0
        · subst hg0; simp [show (0 : ℤ) ≠ 2 * t - 1 by omega]
        · by_cases hg1 : g = 2 * t - 1
          · subst hg1; simp [hg0]
          · simp [hg0, hg1, hzero g hg0 hg1]
      _ = (if 0 ∈ T then f 0 else 0) + (if 2 * t - 1 ∈ T then f (2 * t - 1) else 0) := by
        simp [Finset.sum_add_distrib]
  have h0 : ∃ c w₂ : K, (if 0 ∈ T then f 0 else 0) =
      c • LinearMap.id + sv2CentralDeriv K t 0 w₂ := by
    by_cases hmem : 0 ∈ T
    · have hhom := hφ.isHomogeneousDeltaDerivation_gradeProj (sv2Grading K ((t : K) - (2 : K)⁻¹)) 0
      rw [show (0 : ℤ) = 2 * 0 by omega] at hhom
      simpa [hmem] using (sv2_homog_even hhom).2 rfl
    · refine ⟨0, 0, ?_⟩; ext x <;> simp [hmem]
  have h1 : ∃ w₁ : K, (if 2 * t - 1 ∈ T then f (2 * t - 1) else 0) =
      sv2CentralDeriv K t w₁ 0 := by
    by_cases hmem : 2 * t - 1 ∈ T
    · have hhom := hφ.isHomogeneousDeltaDerivation_gradeProj
        (sv2Grading K ((t : K) - (2 : K)⁻¹)) (2 * t - 1)
      rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega] at hhom
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, show 2 * t - 1 = 2 * (t - 1) + 1 by omega]
      exact (sv2_homog_odd hhom).2 rfl
    · refine ⟨0, ?_⟩; ext x <;> simp [hmem]
  obtain ⟨c, w₂, hc⟩ := h0; obtain ⟨w₁, hw₁⟩ := h1
  refine ⟨c, w₁, w₂, ?_⟩
  rw [hsplit, hc, hw₁]; ext x <;> simp [add_assoc]

/-- `sv2CentralDeriv K t w₁ w₂` is scalar if and only if `(w₁, w₂) = (0, 0)`. -/
theorem sv2CentralDeriv_not_eq_smul_id {w₁ w₂ : K} (hw : w₁ ≠ 0 ∨ w₂ ≠ 0) :
    ¬ ∃ c : K, sv2CentralDeriv K t w₁ w₂ = c • LinearMap.id := by
  rintro ⟨c, hc⟩
  have hL := LinearMap.congr_fun hc (dfL (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) 0)
  simp only [sv2CentralDeriv_apply, dfL_modeY, Finsupp.zero_apply, zero_smul, LinearMap.smul_apply,
    LinearMap.id_apply] at hL
  have hc0 : c = 0 := by
    have h0 := congrArg (fun u : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) ↦ u.modeL 0) hL
    simpa using h0.symm
  subst hc0
  have hY := LinearMap.congr_fun hc (dfY (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) (-t))
  simp only [sv2CentralDeriv_apply, dfY_modeY, Finsupp.single_eq_same, one_smul, zero_smul] at hY
  have h1 := congrArg (fun u : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) ↦ u.central.1) hY
  have h2 := congrArg (fun u : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) ↦ u.central.2) hY
  simp only [dfCentral_central] at h1 h2
  rcases hw with ha | hb <;> contradiction

/-- **Erratum 4 (`main.tex:1153-1155`, Theorem `\ref{maini4}` on `SV2`)**: for every `t : ℤ`,
`DeformativeSV2 K ((t : K) - 2⁻¹)` admits a non-scalar `(2 : K)⁻¹`-derivation, namely
`sv2CentralDeriv K t 1 0`. -/
theorem sv2_exists_isDeltaDerivation_inv_two_not_smul_id (t : ℤ) :
    ∃ φ : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV2 K ((t : K) - (2 : K)⁻¹),
      LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ∧ ¬ ∃ c : K, φ = c • LinearMap.id :=
  ⟨sv2CentralDeriv K t 1 0, isDeltaDerivation_sv2CentralDeriv 1 0,
    sv2CentralDeriv_not_eq_smul_id (Or.inl one_ne_zero)⟩

end SV2Derivations

section SV2TransposedPoisson

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {t : ℤ}

/-- Every `sv2TPMul K t a b` is a transposed Poisson multiplication on
`DeformativeSV2 K ((t : K) - 2⁻¹)`. -/
theorem isTransposedPoissonMul_sv2TPMul (a b : K) :
    LieAlgebra.IsTransposedPoissonMul (sv2TPMul K t a b) := by
  rw [isTransposedPoissonMul_iff_two_smul]
  exact ⟨fun x y ↦ by simp [mul_comm], fun x y z ↦ by simp [dfCentral_modeY],
    fun x y z ↦ by simp [sv2_bracket_modeY_neg, smul_lie, lie_smul]⟩

/-- `sv2TPMul K t a b` defines a nontrivial transposed Poisson algebra structure on
`DeformativeSV2 K ((t : K) - 2⁻¹)` if and only if `a ≠ 0 ∨ b ≠ 0`. -/
theorem isTransposedPoissonAlgebra_sv2TPMul_iff (a b : K) :
    LieAlgebra.IsTransposedPoissonAlgebra (sv2TPMul K t a b) ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [LieAlgebra.isTransposedPoissonAlgebra_iff]
  refine ⟨fun ⟨hne, _, _⟩ ↦ ?_, fun hab ↦ ?_⟩
  · by_contra h; push Not at h; apply hne; ext x y <;> simp [h.1, h.2]
  · refine ⟨fun h0 ↦ ?_, deformativeSV2_nonabelian K _, isTransposedPoissonMul_sv2TPMul a b⟩
    have hy := LinearMap.congr_fun (LinearMap.congr_fun h0
      (dfY (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) (-t)))
      (dfY (cocycleSV2 K ((t : K) - (2 : K)⁻¹)) (-t))
    simp only [sv2TPMul_apply, dfY_modeY, Finsupp.single_eq_same, mul_one, one_smul,
      LinearMap.zero_apply] at hy
    have h1 := congrArg (fun u : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) ↦ u.central.1) hy
    have h2 := congrArg (fun u : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) ↦ u.central.2) hy
    simp only [dfCentral_central, zero_central, Prod.fst_zero, Prod.snd_zero] at h1 h2
    rcases hab with ha | hb <;> contradiction

/-- **Full classification of transposed Poisson structures on `DeformativeSV2 K ((t : K) - 2⁻¹)`**:
every transposed Poisson multiplication has the form `sv2TPMul K t a b`. -/
theorem sv2_isTransposedPoissonMul_iff
    {mul : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K]
      DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV2 K ((t : K) - (2 : K)⁻¹)} :
    LieAlgebra.IsTransposedPoissonMul mul ↔ ∃ a b : K, mul = sv2TPMul K t a b := by
  refine ⟨fun hmul ↦ ?_, fun ⟨a, b, h⟩ ↦ h ▸ isTransposedPoissonMul_sv2TPMul a b⟩
  let κ := cocycleSV2 K ((t : K) - (2 : K)⁻¹)
  have hderiv : ∀ z, ∃ c w₁ w₂ : K, mul z = c • LinearMap.id + sv2CentralDeriv K t w₁ w₂ :=
    fun z ↦ sv2_isDeltaDerivation_inv_two_iff.mp
      (isDeltaDerivation_inv_two_mulLeft two_ne_zero hmul z)
  have hc_zero (z : DeformativeSV2 K ((t : K) - (2 : K)⁻¹)) :
      ∃ w₁ w₂ : K, mul z = sv2CentralDeriv K t w₁ w₂ := by
    obtain ⟨c, w₁, w₂, hz⟩ := hderiv z
    obtain ⟨c₀, w₁₀, w₂₀, hL0⟩ := hderiv (dfL κ 0)
    obtain ⟨c₁, w₁₁, w₂₁, hL1⟩ := hderiv (dfL κ 1)
    have h01 := hmul.mul_comm (dfL κ 0) (dfL κ 1)
    rw [hL0, hL1] at h01
    have hc0 : c₀ = 0 := by
      have hm := congrArg (fun u : DeformativeSV2 K _ ↦ u.modeL 1) h01; simpa using hm
    have hcomm0 := hmul.mul_comm z (dfL κ 0)
    rw [hz, hL0, hc0, zero_smul, zero_add] at hcomm0
    have hc_z : c = 0 := by
      have hm := congrArg (fun u : DeformativeSV2 K _ ↦ u.modeL 0) hcomm0; simpa using hm
    rw [hc_z, zero_smul, zero_add] at hz
    exact ⟨w₁, w₂, hz⟩
  obtain ⟨a, b, hYt⟩ := hc_zero (dfY κ (-t))
  refine ⟨a, b, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨w₁, w₂, hx⟩ := hc_zero x
  have hcomm := hmul.mul_comm x (dfY κ (-t))
  rw [hx, hYt] at hcomm
  simp only [sv2CentralDeriv_apply, dfY_modeY, Finsupp.single_eq_same, one_smul] at hcomm
  rw [hx, sv2CentralDeriv_apply, hcomm, smul_smul, mul_comm (y.modeY (-t)), sv2TPMul_apply]

/-- `sv2TPMul K t 1 0` is a nontrivial transposed Poisson algebra structure on
`DeformativeSV2 K ((t : K) - 2⁻¹)`. -/
theorem isTransposedPoissonAlgebra_sv2TPMul_one_zero (t : ℤ) :
    LieAlgebra.IsTransposedPoissonAlgebra (sv2TPMul K t 1 0) :=
  (isTransposedPoissonAlgebra_sv2TPMul_iff 1 0).mpr (Or.inl one_ne_zero)

/-- **Erratum 4 (`main.tex:1161-1163`, Corollary on `SV2`)**: for every `t : ℤ`,
`DeformativeSV2 K ((t : K) - 2⁻¹)` admits a nontrivial transposed Poisson algebra structure. -/
theorem sv2_exists_isTransposedPoissonAlgebra (t : ℤ) :
    ∃ mul : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K]
        DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV2 K ((t : K) - (2 : K)⁻¹),
      LieAlgebra.IsTransposedPoissonAlgebra mul :=
  ⟨sv2TPMul K t 1 0, isTransposedPoissonAlgebra_sv2TPMul_one_zero (K := K) t⟩

/-- Negated-universal form of the **Erratum 4** refutation of the Corollary (`main.tex:1161-1163`)
on `DeformativeSV2 K ((t : K) - 2⁻¹)`. -/
theorem sv2_not_forall_not_isTransposedPoissonAlgebra (t : ℤ) :
    ¬ ∀ mul : DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K]
        DeformativeSV2 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV2 K ((t : K) - (2 : K)⁻¹),
      ¬ LieAlgebra.IsTransposedPoissonAlgebra mul := fun h ↦
  let ⟨mul, hm⟩ := sv2_exists_isTransposedPoissonAlgebra (K := K) t
  h mul hm

end SV2TransposedPoisson

/-- Non-vacuity of the standing hypotheses for `DeformativeSV2 K ((t : K) - 2⁻¹)`: over `ℚ` with
`t = 0`, the Lie algebra is inhabited and non-abelian. -/
theorem sv2_standing_nonvacuous :
    Nonempty (DeformativeSV2 ℚ (((0 : ℤ) : ℚ) - (2 : ℚ)⁻¹)) ∧
      ∃ x y : DeformativeSV2 ℚ (((0 : ℤ) : ℚ) - (2 : ℚ)⁻¹), ⁅x, y⁆ ≠ 0 :=
  ⟨⟨0⟩, deformativeSV2_nonabelian ℚ _⟩

end Type2SV2

/-! ### 2. Type-3 Central Extension $\widetilde{L_{-1,\mu}}^3$ (`DeformativeSV3`) -/

section Type3SV3

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {t : ℤ}

/-- The type-3 central extension `DeformativeSV3 K ((t : K) - 2⁻¹)` is perfect:
`derivedSeries K _ 1 = ⊤`. -/
theorem sv3_derivedSeries_one_eq_top (t : ℤ) :
    LieAlgebra.derivedSeries K (DeformativeSV3 K ((t : K) - (2 : K)⁻¹)) 1 = ⊤ := by
  let mu : K := (t : K) - (2 : K)⁻¹
  let κ := cocycleSV3 K mu
  let D := LieAlgebra.derivedSeries K (DeformativeSV3 K mu) 1
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have hmem : ∀ a b : DeformativeSV3 K mu, ⁅a, b⁆ ∈ D := fun a b ↦ by
    change ⁅a, b⁆ ∈ D.toSubmodule
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨a, b, rfl⟩
  have hL (n : ℤ) : dfL κ n ∈ D := by
    by_cases hn : n = 0
    · subst hn
      have hbr : ⁅dfL κ (-1), dfL κ 1⁆ = (2 : K) • dfL κ 0 := by
        rw [df_lie_L_L]; simp [κ, cocycleSV3_LL, LieAlgebra.Virasoro.centralCoeff_neg_one,
          Prod.mk_zero_zero]
      rw [show dfL κ 0 = (2 : K)⁻¹ • ⁅dfL κ (-1), dfL κ 1⁆ by
        rw [hbr, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]]
      exact D.smul_mem _ (hmem _ _)
    · have hbr : ⁅dfL κ 0, dfL κ n⁆ = (n : K) • dfL κ n := by
        rw [df_lie_L_L]; simp [κ, cocycleSV3_LL, LieAlgebra.Virasoro.centralCoeff_zero,
          Prod.mk_zero_zero]
      rw [show dfL κ n = (n : K)⁻¹ • ⁅dfL κ 0, dfL κ n⁆ by
        rw [hbr, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]]
      exact D.smul_mem _ (hmem _ _)
  have hM (k : ℤ) : dfM κ k ∈ D := by
    obtain ⟨m, n, hmn, _⟩ := exists_pair_add_succ_eq k
    have hbr : ⁅dfY κ m, dfY κ n⁆ = ((n - m : ℤ) : K) • dfM κ k := by
      rw [df_lie_Y_Y, hmn, cocycleSV3_YY, dfCentral_zero, add_zero]
    rw [show dfM κ k = (((n - m : ℤ) : K))⁻¹ • ⁅dfY κ m, dfY κ n⁆ by
      rw [hbr, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr (by omega)), one_smul]]
    exact D.smul_mem _ (hmem _ _)
  have hY (k : ℤ) : dfY κ k ∈ D := by
    by_cases hk : k = 1 - t
    · subst hk
      have hbr : ⁅dfL κ 0, dfY κ (1 - t)⁆ = dfY κ (1 - t) := by
        rw [df_lie_L_Y, show ((1 - t : ℤ) : K) + (2 : K)⁻¹ - (-1 + 1) * (2 : K)⁻¹ * (0 : ℤ) +
          mu = 1 by simp only [mu]; push_cast; ring]
        simp [κ, cocycleSV3_LY, Prod.mk_zero_zero]
      exact hbr ▸ hmem _ _
    · have hbr : ⁅dfL κ 1, dfY κ (k - 1)⁆ = ((k + t - 1 : ℤ) : K) • dfY κ k := by
        rw [df_lie_L_Y, show (1 : ℤ) + (k - 1) = k by omega,
          show ((k - 1 : ℤ) : K) + (2 : K)⁻¹ - (-1 + 1) * (2 : K)⁻¹ * (1 : ℤ) + mu =
            ((k + t - 1 : ℤ) : K) by simp only [mu]; push_cast; ring]
        simp [κ, cocycleSV3_LY, Prod.mk_zero_zero]
      rw [show dfY κ k = (((k + t - 1 : ℤ) : K))⁻¹ • ⁅dfL κ 1, dfY κ (k - 1)⁆ by
        rw [hbr, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr (by omega)), one_smul]]
      exact D.smul_mem _ (hmem _ _)
  have hCL : dfCentral κ (1, 0, 0) ∈ D := by
    have hbr : ⁅dfL κ 2, dfL κ (-2)⁆ + (4 : K) • dfL κ 0 = (2 : K)⁻¹ • dfCentral κ (1, 0, 0) := by
      rw [df_lie_L_L]
      have hcc : (cocycleSV3 K mu).LL 2 (-2) = ((2 : K)⁻¹ • (1, 0, 0) : K × K × K) := by
        simp [cocycleSV3_LL, LieAlgebra.Virasoro.centralCoeff_two, map_ofNat]
      rw [show (2 : ℤ) + -2 = 0 by omega, hcc, dfCentral_smul, add_assoc]
      push_cast; module
    rw [show dfCentral κ (1, 0, 0) = (2 : K) • (⁅dfL κ 2, dfL κ (-2)⁆ + (4 : K) • dfL κ 0) by
      rw [hbr, smul_smul, h2inv, one_smul]]
    exact D.smul_mem _ (D.add_mem (hmem _ _) (D.smul_mem _ (hL 0)))
  have hCLY : dfCentral κ (0, 1, 0) ∈ D := by
    have h1 : ⁅dfL κ 1, dfY κ (-t - 1)⁆ = -dfY κ (-t) := by
      rw [df_lie_L_Y, show ((-t - 1 : ℤ) : K) + (2 : K)⁻¹ - (-1 + 1) * (2 : K)⁻¹ * (1 : ℤ) +
        mu = -1 by simp only [mu]; push_cast; ring]
      simp [κ, cocycleSV3_LY, show (1 : ℤ) + (-t - 1) = -t by omega, Prod.mk_zero_zero]
    have h2 : ⁅dfL κ 2, dfY κ (-t - 2)⁆ = (-2 : K) • dfY κ (-t) + dfCentral κ (0, 1, 0) := by
      rw [df_lie_L_Y, show (2 : ℤ) + (-t - 2) = -t by omega,
        show ((-t - 2 : ℤ) : K) + (2 : K)⁻¹ - (-1 + 1) * (2 : K)⁻¹ * (2 : ℤ) + mu = -2 by
          simp only [mu]; push_cast; ring]
      have hcond : ((2 : ℤ) : K) + ((-t - 2 : ℤ) : K) + mu + algebraMap ℚ K (2⁻¹) = 0 := by
        simp only [mu, algebraMap_inv_two]; push_cast; ring
      have hLY1 : κ.LY 2 (-t - 2) = (0, 1, 0) := by
        simp only [κ, cocycleSV3_LY]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        rw [algebraMap_inv_two]; push_cast; linear_combination h2inv
      rw [hLY1]
    have heq : dfCentral κ (0, 1, 0) =
        ⁅dfL κ 2, dfY κ (-t - 2)⁆ - (2 : K) • ⁅dfL κ 1, dfY κ (-t - 1)⁆ := by
      rw [h2, h1]; module
    rw [heq]; exact D.sub_mem (hmem _ _) (D.smul_mem _ (hmem _ _))
  have hCMY : dfCentral κ (0, 0, 1) ∈ D := by
    have hbr : ⁅dfM κ 0, dfY κ (1 - 3 * t)⁆ = dfCentral κ (0, 0, 1) := by
      rw [df_lie_M_Y]
      have hcond : ((0 : ℤ) : K) + ((1 - 3 * t : ℤ) : K) + 3 * mu + algebraMap ℚ K (2⁻¹) = 0 := by
        simp only [mu, algebraMap_inv_two]; push_cast; linear_combination h2inv
      simp only [κ, cocycleSV3_MY]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    exact hbr ▸ hmem _ _
  rw [eq_top_iff]; intro x _
  rw [eq_sum_generators x, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  refine D.add_mem (D.add_mem (D.add_mem
    (sum_mem fun n _ ↦ D.smul_mem _ (hL n)) (sum_mem fun n _ ↦ D.smul_mem _ (hM n)))
    (sum_mem fun n _ ↦ D.smul_mem _ (hY n))) ?_
  rcases x.central with ⟨z₁, z₂, z₃⟩
  rw [show (z₁, z₂, z₃) = z₁ • (1, 0, 0) + z₂ • (0, 1, 0) + z₃ • (0, 0, 1) by ext <;> simp,
    dfCentral_add, dfCentral_add, dfCentral_smul, dfCentral_smul, dfCentral_smul]
  exact D.add_mem (D.add_mem (D.smul_mem _ hCL) (D.smul_mem _ hCLY)) (D.smul_mem _ hCMY)

private lemma sv3_homog_even {j : ℤ}
    {ψ : DeformativeSV3 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV3 K ((t : K) - (2 : K)⁻¹)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv3Grading K ((t : K) - (2 : K)⁻¹))
      ((2 : K)⁻¹) (2 * j) ψ) :
    (j ≠ 0 → ψ = 0) ∧ (j = 0 → ∃ c : K, ψ = c • LinearMap.id) := by
  let mu : K := (t : K) - (2 : K)⁻¹
  let κ := cocycleSV3 K mu
  have hGZ1 : ∀ g : ℤ, g ≠ 0 → ∀ z ∈ sv3CentralGrading K mu g, z.1 = 0 := fun g hg z hz ↦ by
    rw [sv3CentralGrading_def, mem_prodGrading_iff, scalarGrading_of_ne K hg,
      Submodule.mem_bot] at hz
    exact hz.1
  obtain ⟨c₀, hc₀_ne, _, _, hL_eq, hM_eq, hY_eq⟩ := homog_even_core
    (show (-1 : K) = ((-1 : ℤ) : K) by norm_num) (Or.inr rfl) t j κ
    (fun m n ↦ by dsimp only [κ]; simp [cocycleSV3_LL, Prod.mk_zero_zero])
    (fun _ _ ↦ by dsimp only [κ]; simp) (fun _ _ ↦ by dsimp only [κ]; simp)
    (fun _ _ ↦ by dsimp only [κ]; simp) (fun _ _ ↦ by dsimp only [κ]; simp)
    (sv3CentralGrading K mu) hGZ1 hψ
  have hder := sv3_derivedSeries_one_eq_top (K := K) t
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · refine eq_zero_of_isDeltaDerivation_of_range_subset_center_of_derived_eq_top two_ne_zero hder
      hψ.1 fun z ↦ by
        simpa only [zero_smul, sub_zero] using sub_smul_mem_center_of_generators κ hψ.1 0
          (fun n ↦ by
            rw [hL_eq n, hc₀_ne hj, zero_smul, zero_add, sub_zero]; exact dfCentral_mem_center _)
          (fun n ↦ by
            rw [hM_eq n]; simp only [hj, ↓reduceIte, zero_smul, zero_add, sub_zero]
            exact dfCentral_mem_center _)
          (fun n ↦ by
            rw [hY_eq n]; simp only [hj, ↓reduceIte, zero_smul, zero_add, sub_zero]
            exact dfCentral_mem_center _) z
  · subst hj
    refine ⟨c₀, eq_smul_id_of_sub_mem_center_of_derived_eq_top two_ne_zero hder hψ.1
      (sub_smul_mem_center_of_generators κ hψ.1 c₀
        (fun n ↦ by rw [hL_eq n, add_sub_cancel_left]; exact dfCentral_mem_center _)
        (fun n ↦ by
          rw [hM_eq n]; simp only [↓reduceIte, Int.add_zero, add_sub_cancel_left]
          exact dfCentral_mem_center (κ := κ) _)
        (fun n ↦ by
          rw [hY_eq n]; simp only [↓reduceIte, Int.add_zero, add_sub_cancel_left]
          exact dfCentral_mem_center (κ := κ) _))⟩

private lemma sv3_homog_odd {j : ℤ}
    {ψ : DeformativeSV3 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV3 K ((t : K) - (2 : K)⁻¹)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv3Grading K ((t : K) - (2 : K)⁻¹))
      ((2 : K)⁻¹) (2 * j + 1) ψ) : ψ = 0 := by
  let mu : K := (t : K) - (2 : K)⁻¹
  let κ := cocycleSV3 K mu
  have hGZ1 : ∀ g : ℤ, g ≠ 0 → ∀ z ∈ sv3CentralGrading K mu g, z.1 = 0 := fun g hg z hz ↦ by
    rw [sv3CentralGrading_def, mem_prodGrading_iff, scalarGrading_of_ne K hg,
      Submodule.mem_bot] at hz
    exact hz.1
  have hEvenNe : ∀ g : ℤ, g ≠ 0 → Even g → ∀ Θ : DeformativeSV3 K mu →ₗ[K] DeformativeSV3 K mu,
      LieAlgebra.IsHomogeneousDeltaDerivation (sv3Grading K mu) ((2 : K)⁻¹) g Θ → Θ = 0 := by
    rintro g hg ⟨k, rfl⟩ Θ hΘ
    rw [show k + k = 2 * k by omega] at hΘ
    exact (sv3_homog_even hΘ).1 (by omega)
  obtain ⟨hL_cent, hM_cent, hY_cent⟩ := homog_odd_core
    (show (-1 : K) = ((-1 : ℤ) : K) by norm_num) (Or.inr rfl) t j κ
    (fun _ _ ↦ by dsimp only [κ]; simp) (fun _ _ ↦ by dsimp only [κ]; simp)
    (sv3CentralGrading K mu) hGZ1 hEvenNe hψ
  refine eq_zero_of_isDeltaDerivation_of_range_subset_center_of_derived_eq_top
    two_ne_zero (sv3_derivedSeries_one_eq_top t) hψ.1 fun z ↦ by
    simpa only [zero_smul, sub_zero] using sub_smul_mem_center_of_generators κ hψ.1 0
      (fun n ↦ by rw [hL_cent n, zero_smul, sub_zero]; exact dfCentral_mem_center (κ := κ) _)
      (fun n ↦ by rw [hM_cent n, zero_smul, sub_zero]; exact dfCentral_mem_center (κ := κ) _)
      (fun n ↦ by rw [hY_cent n, zero_smul, sub_zero]; exact dfCentral_mem_center (κ := κ) _) z

/-- **Rigidity of `2⁻¹`-derivations on `DeformativeSV3 K ((t : K) - 2⁻¹)`** (confirming Theorem
`\ref{maini4}` on `SV3`): every `(2 : K)⁻¹`-derivation is a scalar multiple of `LinearMap.id`. -/
theorem sv3_forall_isDeltaDerivation_inv_two
    (φ : DeformativeSV3 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV3 K ((t : K) - (2 : K)⁻¹))
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c : K, φ = c • LinearMap.id :=
  exists_eq_smul_id_of_gradeProj (sv3Grading K ((t : K) - (2 : K)⁻¹))
    (exists_finset_lieSpan_eq_top_SV3 K ((t : K) - (2 : K)⁻¹))
    (fun g hg ψ hψ ↦ by
      rcases Int.even_or_odd g with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by omega] at hψ
        exact (sv3_homog_even hψ).1 (by omega)
      · exact sv3_homog_odd hψ)
    (fun ψ hψ ↦ by
      rw [show (0 : ℤ) = 2 * 0 by omega] at hψ
      exact (sv3_homog_even hψ).2 rfl)
    hφ

/-- Full `iff` characterization of `2⁻¹`-derivations on `DeformativeSV3 K ((t : K) - 2⁻¹)`. -/
theorem sv3_isDeltaDerivation_inv_two_iff
    {φ : DeformativeSV3 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV3 K ((t : K) - (2 : K)⁻¹)} :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ↔ ∃ c : K, φ = c • LinearMap.id :=
  ⟨sv3_forall_isDeltaDerivation_inv_two φ, fun ⟨c, hc⟩ ↦ hc ▸
    LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one (mul_inv_cancel₀ two_ne_zero) c⟩

/-- Every transposed Poisson multiplication on `DeformativeSV3 K ((t : K) - 2⁻¹)` is identically
zero. -/
theorem sv3_eq_zero_of_isTransposedPoissonMul
    {mul : DeformativeSV3 K ((t : K) - (2 : K)⁻¹) →ₗ[K]
      DeformativeSV3 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV3 K ((t : K) - (2 : K)⁻¹)}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  eq_zero_of_isTransposedPoissonMul_of_nonabelian_of_forall_inv_two two_ne_zero
    (deformativeSV3_nonabelian K _) sv3_forall_isDeltaDerivation_inv_two hmul

/-- **Transposed Poisson rigidity of `DeformativeSV3 K ((t : K) - 2⁻¹)`** (confirming Corollary
`L1161` on `SV3`): `DeformativeSV3 K ((t : K) - 2⁻¹)` admits no nontrivial transposed Poisson
algebra structure. -/
theorem sv3_not_isTransposedPoissonAlgebra
    (mul : DeformativeSV3 K ((t : K) - (2 : K)⁻¹) →ₗ[K]
      DeformativeSV3 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV3 K ((t : K) - (2 : K)⁻¹)) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  not_isTransposedPoissonAlgebra_of_forall_inv_two two_ne_zero
    sv3_forall_isDeltaDerivation_inv_two mul

end Type3SV3

end Papers.arxiv_2408_14160
