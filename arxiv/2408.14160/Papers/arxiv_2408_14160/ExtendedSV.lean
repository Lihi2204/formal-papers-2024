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

public import Papers.arxiv_2408_14160.ExtendedSVDefs
public import Papers.arxiv_2408_14160.Preliminaries

import Papers.arxiv_2408_14160.ExtendedSWRigidity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigidity of $\frac{1}{2}$-Derivations and Transposed Poisson Structures on $\hat{\mathfrak{so}}$

Formalizes the classification of $\frac{1}{2}$-derivations and transposed Poisson algebra
structures on the extended Schrödinger-Virasoro Lie algebra `ExtendedSV K` ($\hat{\mathfrak{so}}$)
over any field `K` of characteristic zero (`main.tex:558-711`):

1. **Quotient-projection bridge to `TwistedHV K` (`main.tex:570`)**: projects homogeneous
   even-degree `2⁻¹`-derivations via `esvProjHV : ExtendedSV K →ₗ⁅K⁆ TwistedHV K` and invokes
   Theorem `tr` (`twistedHV_homog_ne_zero`, `twistedHV_homog_zero_eq_smul_id`).
2. **Even-degree rigidity (Lemma `even`, `main.tex:558-641`)**:
   `esv_homog_even_eq_zero` and `esv_homog_zero_eq_smul_id`.
3. **Odd-degree rigidity (Lemma `lemm10`, `main.tex:642-701`)**:
   `esv_homog_odd_eq_zero`.
4. **Main theorem and corollary (`main.tex:705-711`)**:
   `esv_forall_isDeltaDerivation_inv_two`, `esv_not_isTransposedPoissonAlgebra`, and
   `esv_eq_zero_of_isTransposedPoissonMul`.

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Section 2, Lemmas `\ref{even}`
  and `\ref{lemm10}`, Theorem, and Corollary, lines 558–711).

## Formalization Notes

None for the $\hat{\mathfrak{so}}$ classification in this module.
-/

public section

namespace Papers.arxiv_2408_14160

section AlgebraicHelpers

private lemma two_smul_half_deriv {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] {φ : L →ₗ[K] L} (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ)
    (x y : L) : (2 : K) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆ :=
  (isDeltaDerivation_inv_two_iff two_ne_zero).mp hφ x y

private lemma eq_zero_of_vir_shift_eq {K : Type*} [Field K] [CharZero K] {j : ℤ} {f : ℤ → K}
    (hf : ∀ m n : ℤ,
      (2 : K) * ((n : K) - m) * f (m + n) = ((n : K) + j) * f n - ((m : K) + j) * f m) :
    ∀ m : ℤ, f m = 0 := by
  by_cases hj : j = 0
  · subst hj
    have hnz : ∀ n : ℤ, n ≠ 0 → f n = 0 := fun n hn ↦ by
      have h := hf 0 n
      simp only [Int.cast_zero, sub_zero, zero_add, add_zero, zero_mul] at h
      have hsub : (n : K) * f n = 0 := by linear_combination h
      exact mul_eq_zero.mp hsub |>.resolve_left (Int.cast_ne_zero.mpr hn)
    intro m
    by_cases hm : m = 0
    · subst hm
      have h := hf 1 (-1)
      rw [hnz 1 (by omega), hnz (-1) (by omega)] at h
      have h4 : (4 : K) * f 0 = 0 := by push_cast at h; linear_combination -h
      exact mul_eq_zero.mp h4 |>.resolve_left (by norm_num)
    · exact hnz m hm
  · have hf0 : f 0 = 0 := by
      have h := hf j 0; rw [add_zero] at h
      have h2 : (j : K) * f 0 = 0 := by push_cast at h; linear_combination -h
      exact mul_eq_zero.mp h2 |>.resolve_left (Int.cast_ne_zero.mpr hj)
    have hne : ∀ m : ℤ, m ≠ j → f m = 0 := fun m hmj ↦ by
      by_cases hm0 : m = 0
      · subst hm0; exact hf0
      · have h := hf m 0; rw [add_zero, hf0] at h
        have hsub : ((j : K) - m) * f m = 0 := by push_cast at h; linear_combination h
        exact mul_eq_zero.mp hsub |>.resolve_left
          (sub_ne_zero.mpr fun hc ↦ hmj (Int.cast_injective hc.symm))
    intro m
    by_cases hmj : m = j
    · subst hmj
      have h := hf m (-2 * m)
      rw [show m + -2 * m = -m by omega, hne (-m) (by omega), hne (-2 * m) (by omega)] at h
      have h2 : (2 * (m : K)) * f m = 0 := by push_cast at h; linear_combination h
      exact mul_eq_zero.mp h2 |>.resolve_left (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj))
    · exact hne m hmj

private lemma eq_zero_of_act_shift_eq {K : Type*} [Field K] [CharZero K] {j : ℤ} {f : ℤ → K}
    (hf : ∀ m n : ℤ, (2 : K) * (n : K) * f (m + n) = ((n : K) + j) * f n) :
    ∀ m : ℤ, f m = 0 := by
  by_cases hj : j = 0
  · subst hj
    have hnz : ∀ n : ℤ, n ≠ 0 → f n = 0 := fun n hn ↦ by
      have h := hf 0 n; rw [zero_add] at h
      have hsub : (n : K) * f n = 0 := by push_cast at h; linear_combination h
      exact mul_eq_zero.mp hsub |>.resolve_left (Int.cast_ne_zero.mpr hn)
    intro m
    by_cases hm : m = 0
    · subst hm
      have h := hf (-1) 1; rw [hnz 1 (by omega)] at h
      have h2 : (2 : K) * f 0 = 0 := by push_cast at h; linear_combination h
      exact mul_eq_zero.mp h2 |>.resolve_left two_ne_zero
    · exact hnz m hm
  · have hf0 : f 0 = 0 := by
      have h := hf 0 0
      have h1 : (j : K) * f 0 = 0 := by push_cast at h; linear_combination -h
      exact mul_eq_zero.mp h1 |>.resolve_left (Int.cast_ne_zero.mpr hj)
    have hne : ∀ n : ℤ, n ≠ -j → f n = 0 := fun n hnj ↦ by
      have h := hf (-n) n; rw [neg_add_cancel, hf0] at h
      have hsub : ((n : K) + j) * f n = 0 := by linear_combination -h
      exact mul_eq_zero.mp hsub |>.resolve_left (fun hc ↦ hnj (Int.cast_injective
        (by push_cast; exact add_eq_zero_iff_eq_neg.mp hc)))
    intro n
    by_cases hnj : n = -j
    · subst hnj
      have h := hf (-2 * j) j
      rw [hne j (by omega), show -2 * j + j = -j by omega] at h
      have h2 : (2 * (j : K)) * f (-j) = 0 := by linear_combination h
      exact mul_eq_zero.mp h2 |>.resolve_left (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj))
    · exact hne n hnj

private lemma eq_const_of_yy_eq {K : Type*} [Field K] [CharZero K] {j : ℤ} {c : K}
    (hjc : j ≠ 0 → c = 0) {s : ℤ → K}
    (hs : ∀ m n : ℤ, (2 : K) * ((m : K) - n) * c =
      ((m : K) - n + j) * s m + ((m : K) - n - j) * s n) :
    ∀ m : ℤ, s m = c := by
  by_cases hj : j = 0
  · subst hj
    have h01 := hs 0 1; have h02 := hs 0 2; have h12 := hs 1 2
    have hs0 : s 0 = c := by
      push_cast at h01 h02 h12
      have h2 : (2 : K) * (s 0 - c) = 0 := by linear_combination h01 - h12 + (1 / 2 : K) * h02
      exact sub_eq_zero.mp (mul_eq_zero.mp h2 |>.resolve_left two_ne_zero)
    intro m
    by_cases hm : m = 0
    · subst hm; exact hs0
    · have h := hs m 0; rw [hs0] at h
      have hmul : (m : K) * (s m - c) = 0 := by push_cast at h; linear_combination -h
      exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_left (Int.cast_ne_zero.mpr hm))
  · have hc0 := hjc hj
    intro m
    have h := hs m (m - j); rw [hc0] at h
    have h2 : (2 * (j : K)) * s m = 0 := by push_cast at h; linear_combination -h
    rw [hc0]
    exact mul_eq_zero.mp h2 |>.resolve_left (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj))

end AlgebraicHelpers

section ExtendedSVRigidity

open ExtendedSV

variable {K : Type*} [Field K] [CharZero K]

private noncomputable def esvProjHVLin : ExtendedSV K →ₗ[K] TwistedHV K where
  toFun x := ⟨⟨x.modeL, 0, x.modeN, 0, x.centralL, x.centralLN, x.centralN⟩,
    mem_hvSubalgebra_iff.mpr ⟨rfl, rfl⟩⟩
  map_add' _ _ := Subtype.ext <| ExtendedSV.ext rfl (by simp) rfl (by simp) rfl rfl rfl
  map_smul' _ _ := Subtype.ext <| ExtendedSV.ext rfl (by simp) rfl (by simp) rfl rfl rfl

private lemma esvProjHVLin_coe (u : TwistedHV K) : esvProjHVLin (u : ExtendedSV K) = u :=
  Subtype.ext <| ExtendedSV.ext rfl (mem_hvSubalgebra_iff.mp u.2).1.symm rfl
    (mem_hvSubalgebra_iff.mp u.2).2.symm rfl rfl rfl

private lemma esvProjHVLin_map_lie (x y : ExtendedSV K) :
    esvProjHVLin ⁅x, y⁆ = ⁅esvProjHVLin x, esvProjHVLin y⁆ := by
  let sx : ExtendedSV K := x - (esvProjHVLin x : ExtendedSV K)
  let sy : ExtendedSV K := y - (esvProjHVLin y : ExtendedSV K)
  have hsx : sx ∈ twoStepIdeal K :=
    mem_twoStepIdeal_iff.mpr ⟨sub_self _, sub_self _, sub_self _, sub_self _, sub_self _⟩
  have hsy : sy ∈ twoStepIdeal K :=
    mem_twoStepIdeal_iff.mpr ⟨sub_self _, sub_self _, sub_self _, sub_self _, sub_self _⟩
  have hx : x = (esvProjHVLin x : ExtendedSV K) + sx := by dsimp only [sx]; abel
  have hy : y = (esvProjHVLin y : ExtendedSV K) + sy := by dsimp only [sy]; abel
  let s : ExtendedSV K :=
    ⁅(esvProjHVLin x : ExtendedSV K), sy⁆ + ⁅sx, (esvProjHVLin y : ExtendedSV K)⁆ + ⁅sx, sy⁆
  have hs : s ∈ twoStepIdeal K := (twoStepIdeal K).add_mem
    ((twoStepIdeal K).add_mem ((twoStepIdeal K).lie_mem hsy)
      (by rw [← lie_skew]; exact (twoStepIdeal K).neg_mem ((twoStepIdeal K).lie_mem hsx)))
    ((twoStepIdeal K).lie_mem hsy)
  have hs0 : esvProjHVLin s = 0 := by
    have hs' := mem_twoStepIdeal_iff.mp hs
    exact Subtype.ext <| ExtendedSV.ext hs'.1 rfl hs'.2.1 rfl hs'.2.2.1 hs'.2.2.2.1 hs'.2.2.2.2
  calc esvProjHVLin ⁅x, y⁆
      = esvProjHVLin (⁅(esvProjHVLin x : ExtendedSV K), (esvProjHVLin y : ExtendedSV K)⁆ +
          s) := by
        conv_lhs => rw [hx, hy, add_lie, lie_add, lie_add]
        congr 1; dsimp only [s]; abel
    _ = ⁅esvProjHVLin x, esvProjHVLin y⁆ := by
        rw [map_add, hs0, add_zero, ← LieSubalgebra.coe_bracket, esvProjHVLin_coe]

private noncomputable def esvProjHV : ExtendedSV K →ₗ⁅K⁆ TwistedHV K :=
  { esvProjHVLin with map_lie' := fun {x y} ↦ esvProjHVLin_map_lie x y }

private lemma esvProjHV_val (x : ExtendedSV K) :
    (esvProjHV x : ExtendedSV K) =
      ⟨x.modeL, 0, x.modeN, 0, x.centralL, x.centralLN, x.centralN⟩ := rfl

private lemma esvProjHV_coe (u : TwistedHV K) : esvProjHV (u : ExtendedSV K) = u :=
  esvProjHVLin_coe u

private lemma esvProjHV_mem_hvGrading {k : ℤ} {x : ExtendedSV K}
    (hx : x ∈ esvGrading K (2 * k)) : esvProjHV x ∈ TwistedHV.hvGrading K k := by
  obtain ⟨hLMN, _, hC⟩ := mem_esvGrading_iff.mp hx
  exact TwistedHV.mem_hvGrading_iff.mpr
    ⟨fun m hm ↦ ⟨(hLMN m (by omega)).1, (hLMN m (by omega)).2.2⟩,
      fun hk ↦ hC (by omega)⟩

private lemma hv_coe_mem_esvGrading {k : ℤ} {u : TwistedHV K}
    (hu : u ∈ TwistedHV.hvGrading K k) : (u : ExtendedSV K) ∈ esvGrading K (2 * k) := by
  obtain ⟨hLN, hC⟩ := TwistedHV.mem_hvGrading_iff.mp hu
  have hu_hv := mem_hvSubalgebra_iff.mp u.2
  exact mem_esvGrading_iff.mpr
    ⟨fun m hm ↦ ⟨(hLN m (by omega)).1, by simp [hu_hv.1], (hLN m (by omega)).2⟩,
      fun m _ ↦ by simp [hu_hv.2], fun hk ↦ hC (by omega)⟩

omit [CharZero K] in
private lemma eq_of_mem_esvGrading_even {k : ℤ} {x : ExtendedSV K}
    (hx : x ∈ esvGrading K (2 * k)) :
    x = x.modeL k • esvL K k + x.modeM k • esvM K k + x.modeN k • esvN K k +
      x.centralL • esvCL K + x.centralLN • esvCLN K + x.centralN • esvCN K := by
  obtain ⟨hLMN, hY, _⟩ := mem_esvGrading_iff.mp hx
  refine ExtendedSV.ext (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
    (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_) (by simp) (by simp) (by simp)
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMN m (by omega)).1]
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMN m (by omega)).2.1]
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMN m (by omega)).2.2]
  · simp [hY m (by omega)]

omit [CharZero K] in
private lemma eq_of_mem_esvGrading_odd {k : ℤ} {x : ExtendedSV K}
    (hx : x ∈ esvGrading K (2 * k + 1)) :
    x = x.modeY k • esvY K k := by
  obtain ⟨hLMN, hY, hC⟩ := mem_esvGrading_iff.mp hx
  obtain ⟨hcL, hcLN, hcN⟩ := hC (by omega)
  refine ExtendedSV.ext (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
    (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_) (by simp [hcL]) (by simp [hcLN])
    (by simp [hcN])
  · simp [(hLMN m (by omega)).1]
  · simp [(hLMN m (by omega)).2.1]
  · simp [(hLMN m (by omega)).2.2]
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ hY m (by omega)]

private lemma esvProjHV_homog_even_exists {j : ℤ} {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (esvGrading K) ((2 : K)⁻¹) (2 * j) φ) :
    ∃ lam : K, (j ≠ 0 → lam = 0) ∧
      (esvProjHV (K := K)).toLinearMap ∘ₗ φ ∘ₗ (hvSubalgebra K).incl.toLinearMap =
        lam • LinearMap.id := by
  let Φ : TwistedHV K →ₗ[K] TwistedHV K :=
    (esvProjHV (K := K)).toLinearMap ∘ₗ φ ∘ₗ (hvSubalgebra K).incl.toLinearMap
  have hΦ : LieAlgebra.IsHomogeneousDeltaDerivation (TwistedHV.hvGrading K) ((2 : K)⁻¹) j Φ := by
    refine ⟨fun u v ↦ ?_, fun k u hu ↦ ?_⟩
    · dsimp only [Φ, LinearMap.comp_apply]
      change esvProjHV (φ ⁅u.1, v.1⁆) =
        (2 : K)⁻¹ • (⁅esvProjHV (φ u.1), v⁆ + ⁅u, esvProjHV (φ v.1)⁆)
      rw [hφ.1 u.1 v.1, map_smul, map_add, esvProjHV.map_lie, esvProjHV.map_lie,
        esvProjHV_coe, esvProjHV_coe]
    · dsimp only [Φ, LinearMap.comp_apply]
      change esvProjHV (φ u.1) ∈ TwistedHV.hvGrading K (j + k)
      refine esvProjHV_mem_hvGrading ?_
      rw [show 2 * (j + k) = 2 * j + 2 * k by omega]
      exact hφ.map_mem (hv_coe_mem_esvGrading hu)
  by_cases hj : j = 0
  · subst hj
    obtain ⟨lam, hlam⟩ := twistedHV_homog_zero_eq_smul_id hΦ
    exact ⟨lam, fun h ↦ absurd rfl h, hlam⟩
  · have h0 := twistedHV_homog_ne_zero hj hΦ
    dsimp only [Φ] at h0
    exact ⟨0, fun _ ↦ rfl, by rw [h0, zero_smul]⟩

private lemma esv_homog_even_L {j : ℤ} {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (esvGrading K) ((2 : K)⁻¹) (2 * j) φ)
    {lam : K}
    (hΦ : (esvProjHV (K := K)).toLinearMap ∘ₗ φ ∘ₗ (hvSubalgebra K).incl.toLinearMap =
      lam • LinearMap.id)
    (n : ℤ) :
    φ (esvL K n) = lam • esvL K n + (φ (esvL K n)).modeM (n + j) • esvM K (n + j) := by
  have hmem : φ (esvL K n) ∈ esvGrading K (2 * (n + j)) := by
    rw [show 2 * (n + j) = 2 * j + 2 * n by omega]; exact hφ.map_mem (esvL_mem_esvGrading n)
  have hhv := DFunLike.congr_fun hΦ (TwistedHV.hvL K n)
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
    TwistedHV.hvL_coe, LinearMap.smul_apply, LinearMap.id_apply] at hhv
  have hL := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).modeL) hhv
  have hN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).modeN) hhv
  have hcL := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralL) hhv
  have hcLN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralLN) hhv
  have hcN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralN) hhv
  simp only [esvProjHV_val, SetLike.val_smul, smul_modeL, smul_modeN, smul_centralL,
    smul_centralLN, smul_centralN, TwistedHV.hvL_coe, esvL_modeL, esvL_modeN, esvL_centralL,
    esvL_centralLN, esvL_centralN, smul_zero] at hL hN hcL hcLN hcN
  obtain ⟨hLMN, hY, _⟩ := mem_esvGrading_iff.mp hmem
  refine ExtendedSV.ext (by simp [hL]) (Finsupp.ext fun m ↦ ?_) (by simp [hN])
    (Finsupp.ext fun m ↦ ?_) (by simp [hcL]) (by simp [hcLN]) (by simp [hcN])
  · by_cases hm : m = n + j <;>
      simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMN m (by omega)).2.1]
  · simp [hY m (by omega)]

private lemma esv_homog_even_N {j : ℤ} {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (esvGrading K) ((2 : K)⁻¹) (2 * j) φ)
    {lam : K}
    (hΦ : (esvProjHV (K := K)).toLinearMap ∘ₗ φ ∘ₗ (hvSubalgebra K).incl.toLinearMap =
      lam • LinearMap.id)
    (n : ℤ) :
    φ (esvN K n) = lam • esvN K n + (φ (esvN K n)).modeM (n + j) • esvM K (n + j) := by
  have hmem : φ (esvN K n) ∈ esvGrading K (2 * (n + j)) := by
    rw [show 2 * (n + j) = 2 * j + 2 * n by omega]; exact hφ.map_mem (esvN_mem_esvGrading n)
  have hhv := DFunLike.congr_fun hΦ (TwistedHV.hvN K n)
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
    TwistedHV.hvN_coe, LinearMap.smul_apply, LinearMap.id_apply] at hhv
  have hL := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).modeL) hhv
  have hN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).modeN) hhv
  have hcL := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralL) hhv
  have hcLN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralLN) hhv
  have hcN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralN) hhv
  simp only [esvProjHV_val, SetLike.val_smul, smul_modeL, smul_modeN, smul_centralL,
    smul_centralLN, smul_centralN, TwistedHV.hvN_coe, esvN_modeL, esvN_modeN, esvN_centralL,
    esvN_centralLN, esvN_centralN, smul_zero] at hL hN hcL hcLN hcN
  obtain ⟨hLMN, hY, _⟩ := mem_esvGrading_iff.mp hmem
  refine ExtendedSV.ext (by simp [hL]) (Finsupp.ext fun m ↦ ?_) (by simp [hN])
    (Finsupp.ext fun m ↦ ?_) (by simp [hcL]) (by simp [hcLN]) (by simp [hcN])
  · by_cases hm : m = n + j <;>
      simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMN m (by omega)).2.1]
  · simp [hY m (by omega)]

private lemma esv_homog_even_M {j : ℤ} {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (esvGrading K) ((2 : K)⁻¹) (2 * j) φ)
    (n : ℤ) :
    φ (esvM K n) = (φ (esvM K n)).modeL (n + j) • esvL K (n + j) +
      (φ (esvM K n)).modeM (n + j) • esvM K (n + j) +
      (φ (esvM K n)).modeN (n + j) • esvN K (n + j) +
      (φ (esvM K n)).centralL • esvCL K + (φ (esvM K n)).centralLN • esvCLN K +
      (φ (esvM K n)).centralN • esvCN K := eq_of_mem_esvGrading_even <| by
  rw [show 2 * (n + j) = 2 * j + 2 * n by omega]; exact hφ.map_mem (esvM_mem_esvGrading n)

private lemma esv_homog_even_Y {j : ℤ} {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (esvGrading K) ((2 : K)⁻¹) (2 * j) φ)
    (n : ℤ) :
    φ (esvY K n) = (φ (esvY K n)).modeY (n + j) • esvY K (n + j) := eq_of_mem_esvGrading_odd <| by
  rw [show 2 * (n + j) + 1 = 2 * j + (2 * n + 1) by omega]
  exact hφ.map_mem (esvY_mem_esvGrading n)

private lemma esv_homog_even_central {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) {lam : K}
    (hΦ : (esvProjHV (K := K)).toLinearMap ∘ₗ φ ∘ₗ (hvSubalgebra K).incl.toLinearMap =
      lam • LinearMap.id) :
    φ (esvCL K) = lam • esvCL K ∧ φ (esvCLN K) = lam • esvCLN K ∧
      φ (esvCN K) = lam • esvCN K := by
  have hcenter : ∀ z ∈ LieAlgebra.center K (ExtendedSV K),
      (φ z).modeL = 0 ∧ (φ z).modeM = 0 ∧ (φ z).modeN = 0 ∧ (φ z).modeY = 0 := fun z hz ↦
    mem_center_iff.mp (mem_center_of_mem_inv_two two_ne_zero hφ hz)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hL, hM, hN, hY⟩ := hcenter (esvCL K) esvCL_mem_center
    have hhv := DFunLike.congr_fun hΦ (TwistedHV.hvCL K)
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
      TwistedHV.hvCL_coe, LinearMap.smul_apply, LinearMap.id_apply] at hhv
    have hcL := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralL) hhv
    have hcLN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralLN) hhv
    have hcN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralN) hhv
    simp only [esvProjHV_val, SetLike.val_smul, smul_centralL, smul_centralLN, smul_centralN,
      TwistedHV.hvCL_coe, esvCL_centralL, esvCL_centralLN, esvCL_centralN, smul_eq_mul, mul_one,
      mul_zero] at hcL hcLN hcN
    exact ExtendedSV.ext (by simp [hL]) (by simp [hM]) (by simp [hN]) (by simp [hY])
      (by simp [hcL]) (by simp [hcLN]) (by simp [hcN])
  · obtain ⟨hL, hM, hN, hY⟩ := hcenter (esvCLN K) esvCLN_mem_center
    have hhv := DFunLike.congr_fun hΦ (TwistedHV.hvCLN K)
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
      TwistedHV.hvCLN_coe, LinearMap.smul_apply, LinearMap.id_apply] at hhv
    have hcL := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralL) hhv
    have hcLN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralLN) hhv
    have hcN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralN) hhv
    simp only [esvProjHV_val, SetLike.val_smul, smul_centralL, smul_centralLN, smul_centralN,
      TwistedHV.hvCLN_coe, esvCLN_centralL, esvCLN_centralLN, esvCLN_centralN, smul_eq_mul,
      mul_one, mul_zero] at hcL hcLN hcN
    exact ExtendedSV.ext (by simp [hL]) (by simp [hM]) (by simp [hN]) (by simp [hY])
      (by simp [hcL]) (by simp [hcLN]) (by simp [hcN])
  · obtain ⟨hL, hM, hN, hY⟩ := hcenter (esvCN K) esvCN_mem_center
    have hhv := DFunLike.congr_fun hΦ (TwistedHV.hvCN K)
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
      TwistedHV.hvCN_coe, LinearMap.smul_apply, LinearMap.id_apply] at hhv
    have hcL := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralL) hhv
    have hcLN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralLN) hhv
    have hcN := congrArg (fun v : TwistedHV K ↦ (v : ExtendedSV K).centralN) hhv
    simp only [esvProjHV_val, SetLike.val_smul, smul_centralL, smul_centralLN, smul_centralN,
      TwistedHV.hvCN_coe, esvCN_centralL, esvCN_centralLN, esvCN_centralN, smul_eq_mul, mul_one,
      mul_zero] at hcL hcLN hcN
    exact ExtendedSV.ext (by simp [hL]) (by simp [hM]) (by simp [hN]) (by simp [hY])
      (by simp [hcL]) (by simp [hcLN]) (by simp [hcN])

private lemma esv_homog_even_aux {j : ℤ} {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (esvGrading K) ((2 : K)⁻¹) (2 * j) φ) :
    ∃ lam : K, (j ≠ 0 → lam = 0) ∧ φ = lam • LinearMap.id := by
  obtain ⟨lam, hlam, hΦ⟩ := esvProjHV_homog_even_exists hφ
  obtain ⟨hCL, hCLN, hCN⟩ := esv_homog_even_central hφ.1 hΦ
  let a : ℤ → K := fun n ↦ (φ (esvL K n)).modeM (n + j)
  let b : ℤ → K := fun n ↦ (φ (esvN K n)).modeM (n + j)
  let c1 : ℤ → K := fun n ↦ (φ (esvM K n)).modeL (n + j)
  let c2 : ℤ → K := fun n ↦ (φ (esvM K n)).modeM (n + j)
  let c3 : ℤ → K := fun n ↦ (φ (esvM K n)).modeN (n + j)
  let cL : ℤ → K := fun n ↦ (φ (esvM K n)).centralL
  let cLN : ℤ → K := fun n ↦ (φ (esvM K n)).centralLN
  let cN : ℤ → K := fun n ↦ (φ (esvM K n)).centralN
  let d : ℤ → K := fun n ↦ (φ (esvY K n)).modeY (n + j)
  have ha : ∀ m : ℤ, a m = 0 := eq_zero_of_vir_shift_eq (j := j) fun m n ↦ by
    have hbr := two_smul_half_deriv hφ.1 (esvL K m) (esvL K n)
    rw [lie_esvL_esvL, map_add, map_smul, map_smul, esv_homog_even_L hφ hΦ m,
      esv_homog_even_L hφ hΦ n, esv_homog_even_L hφ hΦ (m + n), hCL] at hbr
    have hM := congrArg (fun v : ExtendedSV K ↦ v.modeM (m + n + j)) hbr
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_esvL_esvL, lie_esvM_esvL, lie_esvL_esvM,
      add_modeM, smul_modeM, esvL_modeM, esvM_modeM, esvCL_modeM, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_zero,
      mul_one, add_zero, zero_add, show m + j + n = m + n + j by omega,
      show m + (n + j) = m + n + j by omega] at hM
    dsimp only [a]; push_cast at hM ⊢; linear_combination hM
  have hL_simp : ∀ n : ℤ, φ (esvL K n) = lam • esvL K n := fun n ↦ by
    rw [esv_homog_even_L hφ hΦ n, show (φ (esvL K n)).modeM (n + j) = a n from rfl, ha n,
      zero_smul, add_zero]
  have hb : ∀ m : ℤ, b m = 0 := eq_zero_of_act_shift_eq (j := j) fun m n ↦ by
    have hbr := two_smul_half_deriv hφ.1 (esvL K m) (esvN K n)
    rw [lie_esvL_esvN, map_add, map_smul, map_smul, hL_simp m, esv_homog_even_N hφ hΦ n,
      esv_homog_even_N hφ hΦ (m + n), hCLN] at hbr
    have hM := congrArg (fun v : ExtendedSV K ↦ v.modeM (m + n + j)) hbr
    simp only [lie_add, smul_lie, lie_smul, lie_esvL_esvN, lie_esvL_esvM, add_modeM,
      smul_modeM, esvN_modeM, esvM_modeM, esvCLN_modeM, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_zero, mul_one, add_zero,
      zero_add, show m + (n + j) = m + n + j by omega] at hM
    dsimp only [b]; push_cast at hM ⊢; linear_combination hM
  have hN_simp : ∀ n : ℤ, φ (esvN K n) = lam • esvN K n := fun n ↦ by
    rw [esv_homog_even_N hφ hΦ n, show (φ (esvN K n)).modeM (n + j) = b n from rfl, hb n,
      zero_smul, add_zero]
  have hNM : ∀ m n : ℤ,
      (4 : K) • φ (esvM K (m + n)) =
        lam • (2 : K) • esvM K (m + n) + ⁅esvN K m, φ (esvM K n)⁆ := fun m n ↦ by
    have hbr := two_smul_half_deriv hφ.1 (esvN K m) (esvM K n)
    rw [lie_esvN_esvM, map_smul, smul_smul, hN_simp m, smul_lie, lie_esvN_esvM] at hbr
    rw [show (2 : K) * 2 = 4 by norm_num] at hbr
    exact hbr
  have hc13_rel : ∀ m n : ℤ,
      c1 (m + n) = 0 ∧ 4 * c3 (m + n) = -(m : K) * c1 n ∧
        2 * c2 (m + n) = lam + c2 n := fun m n ↦ by
    have hbr := hNM m n
    rw [esv_homog_even_M hφ (m + n), esv_homog_even_M hφ n] at hbr
    simp only [lie_add, lie_smul, lie_esvN_esvL, lie_esvN_esvM, lie_esvN_esvN,
      lie_esvCL_right, lie_esvCLN_right, lie_esvCN_right, smul_zero, add_zero] at hbr
    have hL := congrArg (fun v : ExtendedSV K ↦ v.modeL (m + n + j)) hbr
    have hN := congrArg (fun v : ExtendedSV K ↦ v.modeN (m + n + j)) hbr
    have hM := congrArg (fun v : ExtendedSV K ↦ v.modeM (m + n + j)) hbr
    have hL' : c1 (m + n) = 0 := by
      simp only [add_modeL, smul_modeL, esvL_modeL, esvM_modeL, esvN_modeL, esvCL_modeL,
        esvCLN_modeL, esvCN_modeL, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_zero, mul_one, add_zero] at hL
      exact mul_eq_zero.mp hL |>.resolve_left (by norm_num)
    have hN' : 4 * c3 (m + n) = -(m : K) * c1 n := by
      simp only [add_modeN, smul_modeN, esvL_modeN, esvM_modeN, esvN_modeN, esvCL_modeN,
        esvCLN_modeN, esvCN_modeN, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply,
        show m + (n + j) = m + n + j by omega, Finsupp.single_eq_same, smul_eq_mul, mul_zero,
        mul_one, add_zero, zero_add] at hN
      dsimp only [c1, c3]; linear_combination hN
    have hM' : 2 * c2 (m + n) = lam + c2 n := by
      by_cases hj : j = 0
      · subst hj
        simp only [add_zero, add_modeM, smul_modeM, esvL_modeM, esvM_modeM, esvN_modeM,
          esvCL_modeM, esvCLN_modeM, esvCN_modeM, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_zero, mul_one, add_zero,
          zero_add] at hM
        have h2 : (2 : K) * (2 * c2 (m + n) - (lam + c2 n)) = 0 := by
          dsimp only [c2]; simp only [add_zero]; linear_combination hM
        exact sub_eq_zero.mp (mul_eq_zero.mp h2 |>.resolve_left two_ne_zero)
      · have hlam0 : lam = 0 := hlam hj
        rw [hlam0, zero_smul, zero_add] at hM
        simp only [add_modeM, smul_modeM, esvL_modeM, esvM_modeM, esvN_modeM, esvCL_modeM,
          esvCLN_modeM, esvCN_modeM, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply,
          show m + (n + j) = m + n + j by omega, Finsupp.single_eq_same, smul_eq_mul, mul_zero,
          mul_one, add_zero, zero_add] at hM
        have h2 : (2 : K) * (2 * c2 (m + n) - (lam + c2 n)) = 0 := by
          rw [hlam0]; dsimp only [c2]; linear_combination hM
        exact sub_eq_zero.mp (mul_eq_zero.mp h2 |>.resolve_left two_ne_zero)
    exact ⟨hL', hN', hM'⟩
  have hc1 : ∀ n : ℤ, c1 n = 0 := fun n ↦ by simpa using (hc13_rel 0 n).1
  have hc3 : ∀ n : ℤ, c3 n = 0 := fun n ↦ by
    have h := (hc13_rel 0 n).2.1
    rw [zero_add, Int.cast_zero, neg_zero, zero_mul] at h
    exact mul_eq_zero.mp h |>.resolve_left (by norm_num)
  have hc2 : ∀ n : ℤ, c2 n = lam := fun n ↦ by
    have h := (hc13_rel 0 n).2.2; rw [zero_add] at h; linear_combination h
  have hc_cent : ∀ n : ℤ, cL n = 0 ∧ cLN n = 0 ∧ cN n = 0 := fun n ↦ by
    by_cases hnj : n + j = 0
    · have hn : n = -j := by omega
      subst hn
      have hc1j : (φ (esvM K (-j))).modeL 0 = 0 := by
        have h := hc1 (-j); dsimp only [c1] at h; rwa [neg_add_cancel] at h
      have hc3j : (φ (esvM K (-j))).modeN 0 = 0 := by
        have h := hc3 (-j); dsimp only [c3] at h; rwa [neg_add_cancel] at h
      have hbr := hNM 0 (-j)
      rw [zero_add, esv_homog_even_M hφ (-j), show (-j : ℤ) + j = 0 by omega,
        hc1j, hc3j, zero_smul, zero_smul, zero_add, add_zero] at hbr
      have h4L : (4 : K) * cL (-j) = 0 := by
        simpa [cL, smul_smul] using congrArg (fun v : ExtendedSV K ↦ v.centralL) hbr
      have h4LN : (4 : K) * cLN (-j) = 0 := by
        simpa [cLN, smul_smul] using congrArg (fun v : ExtendedSV K ↦ v.centralLN) hbr
      have h4N : (4 : K) * cN (-j) = 0 := by
        simpa [cN, smul_smul] using congrArg (fun v : ExtendedSV K ↦ v.centralN) hbr
      refine ⟨mul_eq_zero.mp h4L |>.resolve_left (by norm_num),
        mul_eq_zero.mp h4LN |>.resolve_left (by norm_num),
        mul_eq_zero.mp h4N |>.resolve_left (by norm_num)⟩
    · have hmem := hφ.map_mem (esvM_mem_esvGrading n)
      rw [show 2 * j + 2 * n = 2 * (n + j) by omega] at hmem
      exact (mem_esvGrading_iff.mp hmem).2.2 (by omega)
  have hM_simp : ∀ n : ℤ, φ (esvM K n) = lam • esvM K (n + j) := fun n ↦ by
    rw [esv_homog_even_M hφ n, show (φ (esvM K n)).modeL (n + j) = c1 n from rfl,
      show (φ (esvM K n)).modeM (n + j) = c2 n from rfl,
      show (φ (esvM K n)).modeN (n + j) = c3 n from rfl,
      show (φ (esvM K n)).centralL = cL n from rfl,
      show (φ (esvM K n)).centralLN = cLN n from rfl,
      show (φ (esvM K n)).centralN = cN n from rfl,
      hc1 n, hc2 n, hc3 n, (hc_cent n).1, (hc_cent n).2.1, (hc_cent n).2.2]
    simp
  have hd : ∀ m : ℤ, d m = lam := eq_const_of_yy_eq hlam fun m n ↦ by
    have hbr := two_smul_half_deriv hφ.1 (esvY K m) (esvY K n)
    rw [lie_esvY_esvY, map_smul, hM_simp, esv_homog_even_Y hφ m, esv_homog_even_Y hφ n] at hbr
    have hM0 : 2 * (((m : K) - n) * lam) =
        d m * (((m : K) + j) - n) + d n * ((m : K) - (n + j)) := by
      simpa [d, smul_smul, mul_assoc, show m + j + n + 1 = m + n + 1 + j by omega,
        show m + (n + j) + 1 = m + n + 1 + j by omega] using
        congrArg (fun v : ExtendedSV K ↦ v.modeM (m + n + 1 + j)) hbr
    linear_combination hM0
  refine ⟨lam, hlam, ExtendedSV.linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
    (by simp [hCL]) (by simp [hCLN]) (by simp [hCN])⟩
  · simp [hL_simp n]
  · rw [hM_simp n, LinearMap.smul_apply, LinearMap.id_apply]
    by_cases hj : j = 0 <;> simp [hj, hlam]
  · simp [hN_simp n]
  · rw [esv_homog_even_Y hφ n, show (φ (esvY K n)).modeY (n + j) = d n from rfl, hd n,
      LinearMap.smul_apply, LinearMap.id_apply]
    by_cases hj : j = 0 <;> simp [hj, hlam]

/-- Every homogeneous `(2 : K)⁻¹`-derivation of `ExtendedSV K` of nonzero even degree `2 * j`
vanishes (`main.tex:558-615`). -/
theorem esv_homog_even_eq_zero {j : ℤ} (hj : j ≠ 0) {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (esvGrading K) ((2 : K)⁻¹) (2 * j) φ) :
    φ = 0 := by
  obtain ⟨lam, hlam, hφ_eq⟩ := esv_homog_even_aux hφ
  rw [hφ_eq, hlam hj, zero_smul]

/-- Every degree-`0` homogeneous `(2 : K)⁻¹`-derivation of `ExtendedSV K` is a scalar multiple of
`LinearMap.id` (`main.tex:558-641`). -/
theorem esv_homog_zero_eq_smul_id {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (esvGrading K) ((2 : K)⁻¹) 0 φ) :
    ∃ c₀ : K, φ = c₀ • LinearMap.id := by
  obtain ⟨lam, _, hφ_eq⟩ := esv_homog_even_aux (j := 0) hφ
  exact ⟨lam, hφ_eq⟩

/-- Every homogeneous `(2 : K)⁻¹`-derivation of `ExtendedSV K` of odd degree `2 * j + 1` vanishes
(`main.tex:642-701`). -/
theorem esv_homog_odd_eq_zero {j : ℤ} {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (esvGrading K) ((2 : K)⁻¹) (2 * j + 1) φ) :
    φ = 0 := by
  have hcent_zero : ∀ z : ExtendedSV K, z ∈ LieAlgebra.center K (ExtendedSV K) →
      z ∈ esvGrading K 0 → φ z = 0 := fun z hz hzg ↦ by
    obtain ⟨hL, hM, hN, hY⟩ := mem_center_iff.mp (mem_center_of_mem_inv_two two_ne_zero hφ.1 hz)
    have hmem : φ z ∈ esvGrading K (2 * j + 1) := by
      simpa only [add_zero] using hφ.map_mem hzg
    obtain ⟨hcL, hcLN, hcN⟩ := (mem_esvGrading_iff.mp hmem).2.2 (by omega)
    exact ExtendedSV.ext (by simp [hL]) (by simp [hM]) (by simp [hN]) (by simp [hY])
      (by simp [hcL]) (by simp [hcLN]) (by simp [hcN])
  have hCL0 : φ (esvCL K) = 0 := hcent_zero (esvCL K) esvCL_mem_center esvCL_mem_esvGrading
  have hCLN0 : φ (esvCLN K) = 0 :=
    hcent_zero (esvCLN K) esvCLN_mem_center esvCLN_mem_esvGrading
  have hCN0 : φ (esvCN K) = 0 := hcent_zero (esvCN K) esvCN_mem_center esvCN_mem_esvGrading
  let α : ℤ → K := fun m ↦ (φ (esvL K m)).modeY (m + j)
  let γ : ℤ → K := fun m ↦ (φ (esvM K m)).modeY (m + j)
  let β : ℤ → K := fun m ↦ (φ (esvN K m)).modeY (m + j)
  let σ : ℤ → K := fun m ↦ (φ (esvY K m)).modeL (m + j + 1)
  let τ : ℤ → K := fun m ↦ (φ (esvY K m)).modeM (m + j + 1)
  let μ : ℤ → K := fun m ↦ (φ (esvY K m)).modeN (m + j + 1)
  let cYL : ℤ → K := fun m ↦ (φ (esvY K m)).centralL
  let cYLN : ℤ → K := fun m ↦ (φ (esvY K m)).centralLN
  let cYN : ℤ → K := fun m ↦ (φ (esvY K m)).centralN
  have hL_eq : ∀ m : ℤ, φ (esvL K m) = α m • esvY K (m + j) := fun m ↦
    eq_of_mem_esvGrading_odd <| by
      rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]
      exact hφ.map_mem (esvL_mem_esvGrading m)
  have hM_eq : ∀ m : ℤ, φ (esvM K m) = γ m • esvY K (m + j) := fun m ↦
    eq_of_mem_esvGrading_odd <| by
      rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]
      exact hφ.map_mem (esvM_mem_esvGrading m)
  have hN_eq : ∀ m : ℤ, φ (esvN K m) = β m • esvY K (m + j) := fun m ↦
    eq_of_mem_esvGrading_odd <| by
      rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]
      exact hφ.map_mem (esvN_mem_esvGrading m)
  have hY_eq : ∀ m : ℤ, φ (esvY K m) =
      σ m • esvL K (m + j + 1) + τ m • esvM K (m + j + 1) + μ m • esvN K (m + j + 1) +
        cYL m • esvCL K + cYLN m • esvCLN K + cYN m • esvCN K := fun m ↦
    eq_of_mem_esvGrading_even <| by
      rw [show 2 * (m + j + 1) = (2 * j + 1) + (2 * m + 1) by omega]
      exact hφ.map_mem (esvY_mem_esvGrading m)
  have hcomm0 : ∀ n : ℤ, n ≠ -1 - j → ∀ y : ExtendedSV K,
      φ ⁅y, esvY K n⁆ - ⁅φ y, esvY K n⁆ = 0 := fun n hn y ↦ by
    have hψ :=
      isHomogeneousDeltaDerivation_commutator_ad (esvGrading K) (esvY_mem_esvGrading n) hφ
    rw [show (2 * j + 1) + (2 * n + 1) = 2 * (j + n + 1) by omega] at hψ
    have hy := DFunLike.congr_fun (esv_homog_even_eq_zero (by omega) hψ) y
    rwa [commutator_ad_apply] at hy
  have cast_sub_ne : ∀ a b : ℤ, a ≠ b → ((a : K) - b) ≠ 0 := fun a b hab hc ↦
    hab (Int.cast_injective (sub_eq_zero.mp hc))
  have hγ : ∀ m : ℤ, γ m = 0 := fun m ↦ by
    let n : ℤ := max (m + j) (-1 - j) + 1
    have hval := hcomm0 n (by omega) (esvM K m)
    rw [lie_esvM_esvY, map_zero, zero_sub, hM_eq m, smul_lie, lie_esvY_esvY, smul_smul,
      neg_eq_zero] at hval
    have hM : γ m * (((m : K) + j) - n) = 0 := by
      simpa [γ, neg_eq_zero, smul_smul] using
        congrArg (fun v : ExtendedSV K ↦ v.modeM (m + j + n + 1)) hval
    exact mul_eq_zero.mp hM |>.resolve_right (by simpa using cast_sub_ne (m + j) n (by omega))
  have hN_rel : ∀ m n : ℤ, n ≠ -1 - j →
      σ (m + n) = 0 ∧ μ (m + n) = 0 ∧ cYL (m + n) = 0 ∧ cYLN (m + n) = 0 ∧
        cYN (m + n) = 0 ∧ τ (m + n) = ((m : K) + j - n) * β m := fun m n hn ↦ by
    have hval := hcomm0 n hn (esvN K m)
    rw [lie_esvN_esvY, hY_eq (m + n), hN_eq m, smul_lie, lie_esvY_esvY, smul_smul,
      show m + n + j + 1 = m + j + n + 1 by omega] at hval
    have hL := congrArg (fun v : ExtendedSV K ↦ v.modeL (m + j + n + 1)) hval
    have hN := congrArg (fun v : ExtendedSV K ↦ v.modeN (m + j + n + 1)) hval
    have hcL := congrArg (fun v : ExtendedSV K ↦ v.centralL) hval
    have hcLN := congrArg (fun v : ExtendedSV K ↦ v.centralLN) hval
    have hcN := congrArg (fun v : ExtendedSV K ↦ v.centralN) hval
    have hM := congrArg (fun v : ExtendedSV K ↦ v.modeM (m + j + n + 1)) hval
    refine ⟨by simpa using hL, by simpa using hN, by simpa using hcL, by simpa using hcLN,
      by simpa using hcN, ?_⟩
    have hM' : τ (m + n) - β m * ((m : K) + j - n) = 0 := by dsimp only [τ, β]; simpa using hM
    linear_combination hM'
  have hβ10 : β 1 = β 0 := by
    have ha1 := (hN_rel 1 (-j) (by omega)).2.2.2.2.2
    have hb1 := (hN_rel 0 (1 - j) (by omega)).2.2.2.2.2
    have ha2 := (hN_rel 1 (1 - j) (by omega)).2.2.2.2.2
    have hb2 := (hN_rel 0 (2 - j) (by omega)).2.2.2.2.2
    rw [zero_add] at hb1 hb2
    rw [show (1 : ℤ) + -j = 1 - j by omega] at ha1
    rw [show (1 : ℤ) + (1 - j) = 2 - j by omega] at ha2
    push_cast at ha1 hb1 ha2 hb2; linear_combination -(ha1 - hb1) + (ha2 - hb2)
  have hβ0 : β 0 = 0 := by
    have ha1 := (hN_rel 1 (-j) (by omega)).2.2.2.2.2
    have hb1 := (hN_rel 0 (1 - j) (by omega)).2.2.2.2.2
    rw [zero_add] at hb1; rw [show (1 : ℤ) + -j = 1 - j by omega, hβ10] at ha1
    have h2 : (2 : K) * β 0 = 0 := by push_cast at ha1 hb1; linear_combination hb1 - ha1
    exact mul_eq_zero.mp h2 |>.resolve_left two_ne_zero
  have hβ1 : β 1 = 0 := hβ10.trans hβ0
  have hτ : ∀ k : ℤ, τ k = 0 := fun k ↦ by
    by_cases hk : k = -1 - j
    · subst hk; have h := (hN_rel 1 (-2 - j) (by omega)).2.2.2.2.2
      rw [show (1 : ℤ) + (-2 - j) = -1 - j by omega, hβ1, mul_zero] at h; exact h
    · have h := (hN_rel 0 k hk).2.2.2.2.2; rw [zero_add, hβ0, mul_zero] at h; exact h
  have hY0 : ∀ k : ℤ, φ (esvY K k) = 0 := fun k ↦ by
    have hsplit : ∀ P : ℤ → Prop, (∀ m n : ℤ, n ≠ -1 - j → P (m + n)) → P k := fun P hP ↦ by
      by_cases hk : k = -1 - j
      · subst hk; simpa [show (-1 : ℤ) + (-j) = -1 - j by omega] using hP (-1) (-j) (by omega)
      · simpa using hP 0 k hk
    have hσk : σ k = 0 := hsplit (fun r ↦ σ r = 0) fun m n hn ↦ (hN_rel m n hn).1
    have hμk : μ k = 0 := hsplit (fun r ↦ μ r = 0) fun m n hn ↦ (hN_rel m n hn).2.1
    have hcLk : cYL k = 0 := hsplit (fun r ↦ cYL r = 0) fun m n hn ↦ (hN_rel m n hn).2.2.1
    have hcLNk : cYLN k = 0 := hsplit (fun r ↦ cYLN r = 0) fun m n hn ↦ (hN_rel m n hn).2.2.2.1
    have hcNk : cYN k = 0 := hsplit (fun r ↦ cYN r = 0) fun m n hn ↦ (hN_rel m n hn).2.2.2.2.1
    rw [hY_eq k, hσk, hτ k, hμk, hcLk, hcLNk, hcNk]
    simp
  have hβ : ∀ m : ℤ, β m = 0 := fun m ↦ by
    let n : ℤ := max (m + j) (-1 - j) + 1
    have h := (hN_rel m n (by omega)).2.2.2.2.2; rw [hτ (m + n)] at h
    exact mul_eq_zero.mp h.symm |>.resolve_left (by simpa using cast_sub_ne (m + j) n (by omega))
  have hα : ∀ m : ℤ, α m = 0 := fun m ↦ by
    let n : ℤ := max (m + j) (-1 - j) + 1
    have hval := hcomm0 n (by omega) (esvL K m)
    rw [lie_esvL_esvY, map_smul, hY0 (m + n), smul_zero, zero_sub, hL_eq m,
      smul_lie, lie_esvY_esvY, smul_smul, neg_eq_zero] at hval
    have hM : α m * (((m : K) + j) - n) = 0 := by
      simpa [α, neg_eq_zero, smul_smul] using
        congrArg (fun v : ExtendedSV K ↦ v.modeM (m + j + n + 1)) hval
    exact mul_eq_zero.mp hM |>.resolve_right (by simpa using cast_sub_ne (m + j) n (by omega))
  refine ExtendedSV.linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
    (by simp [hCL0]) (by simp [hCLN0]) (by simp [hCN0])
  · rw [hL_eq n, hα n, zero_smul, LinearMap.zero_apply]
  · rw [hM_eq n, hγ n, zero_smul, LinearMap.zero_apply]
  · rw [hN_eq n, hβ n, zero_smul, LinearMap.zero_apply]
  · rw [hY0 n, LinearMap.zero_apply]

/-- Every `(2 : K)⁻¹`-derivation of `ExtendedSV K` is a scalar multiple of `LinearMap.id`
(`main.tex:705-707`). -/
theorem esv_forall_isDeltaDerivation_inv_two {φ : ExtendedSV K →ₗ[K] ExtendedSV K}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c₀ : K, φ = c₀ • LinearMap.id := by
  classical
  refine exists_eq_smul_id_of_gradeProj (esvGrading K) ?_ (fun g hg ψ hψ ↦ ?_)
    (fun _ hψ ↦ esv_homog_zero_eq_smul_id hψ) hφ
  · refine ⟨{esvL K (-2), esvL K (-1), esvL K 1, esvL K 2, esvN K 1, esvM K 1, esvY K 0}, ?_⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using lieSpan_esv_eq_top
  · rcases Int.even_or_odd' g with ⟨j, rfl | rfl⟩
    · exact esv_homog_even_eq_zero (fun hj ↦ hg (by subst hj; rfl)) hψ
    · exact esv_homog_odd_eq_zero hψ

/-- `ExtendedSV K` admits no nontrivial transposed Poisson algebra structure
(`main.tex:709-711`). -/
theorem esv_not_isTransposedPoissonAlgebra
    (mul : ExtendedSV K →ₗ[K] ExtendedSV K →ₗ[K] ExtendedSV K) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  not_isTransposedPoissonAlgebra_of_forall_inv_two two_ne_zero
    (fun _ h ↦ esv_forall_isDeltaDerivation_inv_two h) mul

/-- Every transposed Poisson multiplication on `ExtendedSV K` is zero (`main.tex:709-711`). -/
theorem esv_eq_zero_of_isTransposedPoissonMul
    {mul : ExtendedSV K →ₗ[K] ExtendedSV K →ₗ[K] ExtendedSV K}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  eq_zero_of_isTransposedPoissonMul_of_nonabelian_of_forall_inv_two two_ne_zero
    (esv_nonabelian (K := K)) (fun _ h ↦ esv_forall_isDeltaDerivation_inv_two h) hmul

end ExtendedSVRigidity

end Papers.arxiv_2408_14160
