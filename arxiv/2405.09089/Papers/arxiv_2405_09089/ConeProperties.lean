module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.Defs
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt

/-!
# Homogeneity and Block-Cholesky Transitivity of Ishi Cones

This module proves the core structural properties of the matrix realization `S.cone` of an
Ishi system `S : IshiSystem r` (Nakashima, arXiv:2405.09089v1, Section 2), using standard Lean
axioms only:

1. Closure of lower-triangular block matrices `S.IsLowerMat` under multiplication and inversion,
   forming the subgroup `S.lowerGroup`.
2. The congruence representation `S.rho : S.lowerGroup →* (S.ambientSpace ≃ₗ[ℝ] S.ambientSpace)`
   given by `x ↦ h * x * hᵀ`, preserving `S.cone`.
3. Open regular convexity of `S.cone`, the trailing subsystem `S.tail`, block-Cholesky
   transitivity (`exists_lowerMat_rho_idElem`), and homogeneity (`isHomogeneousCone_cone`).
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

namespace IshiSystem

variable {r : ℕ} (S : IshiSystem r)

/-! ### Section 1: Lower-Triangular Matrix Group -/

/-- Diagonal coefficients multiply under product of matrices satisfying `S.IsLowerMat`. -/
theorem diagCoeff_mul_of_isLowerMat {h₁ h₂ : Matrix S.BlockIdx S.BlockIdx ℝ}
    (hh₁ : S.IsLowerMat h₁) (hh₂ : S.IsLowerMat h₂) (i : Fin r) :
    S.diagCoeff (h₁ * h₂) i = S.diagCoeff h₁ i * S.diagCoeff h₂ i := by
  have hh₁' := S.isLowerMat_iff.mp hh₁
  have hh₂' := S.isLowerMat_iff.mp hh₂
  have hblk : blockMat (h₁ * h₂) i i =
      (S.diagCoeff h₁ i * S.diagCoeff h₂ i) •
        (1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ) := by
    rw [blockMat_mul, Finset.sum_eq_single i]
    · rw [S.blockMat_diag_eq_of_isLowerMat hh₁ i, S.blockMat_diag_eq_of_isLowerMat hh₂ i]
      simp [smul_smul, mul_comm]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [hh₂'.2.1 j i hlt, Matrix.mul_zero]
      · rw [hh₁'.2.1 i j hgt, Matrix.zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [diagCoeff_def, hblk]
  simp

/-- `S.IsLowerMat` is closed under matrix multiplication. -/
theorem isLowerMat_mul {h₁ h₂ : Matrix S.BlockIdx S.BlockIdx ℝ}
    (hh₁ : S.IsLowerMat h₁) (hh₂ : S.IsLowerMat h₂) :
    S.IsLowerMat (h₁ * h₂) := by
  have hh₁' := S.isLowerMat_iff.mp hh₁
  have hh₂' := S.isLowerMat_iff.mp hh₂
  rw [S.isLowerMat_iff]
  refine ⟨fun i => ?_, fun k j hkj => ?_, fun k j hjk => ?_⟩
  · refine ⟨S.diagCoeff h₁ i * S.diagCoeff h₂ i,
      mul_ne_zero (S.diagCoeff_ne_zero_of_isLowerMat hh₁ i)
        (S.diagCoeff_ne_zero_of_isLowerMat hh₂ i), ?_⟩
    rw [blockMat_mul, Finset.sum_eq_single i]
    · rw [S.blockMat_diag_eq_of_isLowerMat hh₁ i, S.blockMat_diag_eq_of_isLowerMat hh₂ i]
      simp [smul_smul, mul_comm]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [hh₂'.2.1 j i hlt, Matrix.mul_zero]
      · rw [hh₁'.2.1 i j hgt, Matrix.zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [blockMat_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hki : k < i
    · rw [hh₁'.2.1 k i hki, Matrix.zero_mul]
    · have hij : i < j := lt_of_le_of_lt (not_lt.mp hki) hkj
      rw [hh₂'.2.1 i j hij, Matrix.mul_zero]
  · rw [blockMat_mul]
    refine (S.space k j hjk).sum_mem fun i _ => ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hh₂'.2.1 i j hij, Matrix.mul_zero]
      exact (S.space k j hjk).zero_mem
    · rw [S.blockMat_diag_eq_of_isLowerMat hh₂ i, Matrix.mul_smul, Matrix.mul_one]
      exact (S.space k i hjk).smul_mem _ (hh₁'.2.2 k i hjk)
    · rcases lt_trichotomy i k with hik | rfl | hki
      · exact S.v1 hji hik (hh₁'.2.2 k i hik) (hh₂'.2.2 i j hji)
      · rw [S.blockMat_diag_eq_of_isLowerMat hh₁ i, Matrix.smul_mul, Matrix.one_mul]
        exact (S.space i j hjk).smul_mem _ (hh₂'.2.2 i j hjk)
      · rw [hh₁'.2.1 k i hki, Matrix.zero_mul]
        exact (S.space k j hjk).zero_mem

private theorem pow_strictLower_props {N : Matrix S.BlockIdx S.BlockIdx ℝ}
    (hupper : ∀ k j : Fin r, k ≤ j → blockMat N k j = 0)
    (hlower : ∀ (k j : Fin r) (hjk : j < k), blockMat N k j ∈ S.space k j hjk) :
    ∀ m : ℕ,
      (∀ k j : Fin r, (k : ℕ) < (j : ℕ) + m → blockMat (N ^ m) k j = 0) ∧
      (0 < m → ∀ (k j : Fin r) (hjk : j < k), blockMat (N ^ m) k j ∈ S.space k j hjk) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun k j hlt => ?_, fun h0 => (lt_irrefl 0 h0).elim⟩
    rw [pow_zero]
    exact blockMat_one_of_ne (ne_of_lt (by simpa using hlt))
  | succ m ih =>
    refine ⟨fun k j hlt => ?_, fun _ k j hjk => ?_⟩
    · rw [pow_succ, blockMat_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hij : i ≤ j
      · rw [hupper i j hij, Matrix.mul_zero]
      · have hki : (k : ℕ) < (i : ℕ) + m := by
          have : (j : ℕ) < (i : ℕ) := not_le.mp hij
          omega
        rw [ih.1 k i hki, Matrix.zero_mul]
    · cases m with
      | zero =>
        simpa using hlower k j hjk
      | succ m' =>
        rw [pow_succ, blockMat_mul]
        refine (S.space k j hjk).sum_mem fun i _ => ?_
        by_cases hij : i ≤ j
        · rw [hupper i j hij, Matrix.mul_zero]
          exact (S.space k j hjk).zero_mem
        · have hji : j < i := not_le.mp hij
          by_cases hki : (k : ℕ) < (i : ℕ) + (m' + 1)
          · rw [ih.1 k i hki, Matrix.zero_mul]
            exact (S.space k j hjk).zero_mem
          · have hik : i < k := by
              rw [Fin.lt_def]
              omega
            exact S.v1 hji hik (ih.2 (Nat.succ_pos m') k i hik) (hlower i j hji)

private theorem blockMat_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix S.BlockIdx S.BlockIdx ℝ) (k j : Fin r) :
    blockMat (∑ a ∈ s, f a) k j = ∑ a ∈ s, blockMat (f a) k j := by
  ext a b
  simp [blockMat_apply, Matrix.sum_apply]

/-- Every matrix satisfying `S.IsLowerMat` has a two-sided inverse satisfying `S.IsLowerMat`. -/
theorem isLowerMat_inv {h : Matrix S.BlockIdx S.BlockIdx ℝ} (hh : S.IsLowerMat h) :
    ∃ h' : Matrix S.BlockIdx S.BlockIdx ℝ, S.IsLowerMat h' ∧ h * h' = 1 ∧ h' * h = 1 := by
  let D : Matrix S.BlockIdx S.BlockIdx ℝ := S.mkLower (S.diagCoeff h) (fun _ => 0)
  let Dinv : Matrix S.BlockIdx S.BlockIdx ℝ :=
    S.mkLower (fun i => (S.diagCoeff h i)⁻¹) (fun _ => 0)
  have hDinv : S.IsLowerMat Dinv :=
    (S.isLowerMat_mkLower_iff _ _).mpr fun i => inv_ne_zero (S.diagCoeff_ne_zero_of_isLowerMat hh i)
  have hD_mul : D * Dinv = 1 := by
    apply matrix_ext_blockMat
    intro k j
    rw [blockMat_mul]
    by_cases hkj : k = j
    · subst hkj
      rw [blockMat_one_diag, Finset.sum_eq_single k]
      · rw [S.blockMat_mkLower_diag, S.blockMat_mkLower_diag]
        simp [smul_smul, S.diagCoeff_ne_zero_of_isLowerMat hh k]
      · intro i _ hik
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · rw [S.blockMat_mkLower_lower _ _ hlt]; simp
        · rw [S.blockMat_mkLower_upper _ _ hgt]; simp
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · rw [blockMat_one_of_ne hkj]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hki : k = i
      · subst hki
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [S.blockMat_mkLower_upper _ _ hlt]; simp
        · rw [S.blockMat_mkLower_lower _ _ hgt]; simp
      · rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [S.blockMat_mkLower_upper _ _ hlt]; simp
        · rw [S.blockMat_mkLower_lower _ _ hgt]; simp
  let h1 : Matrix S.BlockIdx S.BlockIdx ℝ := Dinv * h
  have hh1 : S.IsLowerMat h1 := S.isLowerMat_mul hDinv hh
  have hh1' := S.isLowerMat_iff.mp hh1
  have hh1_diag : ∀ i, S.diagCoeff h1 i = 1 := by
    intro i
    rw [S.diagCoeff_mul_of_isLowerMat hDinv hh i, S.diagCoeff_mkLower,
      inv_mul_cancel₀ (S.diagCoeff_ne_zero_of_isLowerMat hh i)]
  let N : Matrix S.BlockIdx S.BlockIdx ℝ := 1 - h1
  have hN_upper : ∀ k j : Fin r, k ≤ j → blockMat N k j = 0 := by
    intro k j hkj
    rw [blockMat_sub]
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · rw [blockMat_one_diag, S.blockMat_diag_eq_of_isLowerMat hh1 k, hh1_diag k, one_smul,
        sub_self]
    · rw [blockMat_one_of_ne (ne_of_lt hlt), hh1'.2.1 k j hlt, sub_self]
  have hN_lower : ∀ (k j : Fin r) (hjk : j < k), blockMat N k j ∈ S.space k j hjk := by
    intro k j hjk
    rw [blockMat_sub, blockMat_one_of_ne (ne_of_gt hjk), zero_sub]
    exact (S.space k j hjk).neg_mem (hh1'.2.2 k j hjk)
  have hpow := S.pow_strictLower_props hN_upper hN_lower
  have hNr : N ^ (r + 1) = 0 := by
    apply matrix_ext_blockMat
    intro k j
    rw [blockMat_zero]
    exact (hpow (r + 1)).1 k j (by omega)
  let U : Matrix S.BlockIdx S.BlockIdx ℝ := ∑ m ∈ Finset.range (r + 1), N ^ m
  have hU_eq : U = 1 + ∑ m ∈ Finset.range r, N ^ (m + 1) := by
    dsimp only [U]
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  have hU_lower : S.IsLowerMat U := by
    rw [hU_eq, S.isLowerMat_iff]
    refine ⟨fun i => ⟨1, one_ne_zero, ?_⟩, fun k j hkj => ?_, fun k j hjk => ?_⟩
    · rw [blockMat_add, blockMat_one_diag, S.blockMat_finset_sum,
        Finset.sum_eq_zero fun m _ => (hpow (m + 1)).1 i i (by omega), add_zero, one_smul]
    · rw [blockMat_add, blockMat_one_of_ne (ne_of_lt hkj), S.blockMat_finset_sum,
        Finset.sum_eq_zero fun m _ => (hpow (m + 1)).1 k j (by
          have : (k : ℕ) < (j : ℕ) := hkj; omega), add_zero]
    · rw [blockMat_add, blockMat_one_of_ne (ne_of_gt hjk), zero_add, S.blockMat_finset_sum]
      exact (S.space k j hjk).sum_mem fun m _ => (hpow (m + 1)).2 (Nat.succ_pos m) k j hjk
  have hU_mul_left : h1 * U = 1 := by
    have h1eq : h1 = 1 - N := by simp [N]
    rw [h1eq, sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ m ∈ Finset.range (r + 1), N * N ^ m =
        ∑ m ∈ Finset.range (r + 1), N ^ (m + 1) :=
      Finset.sum_congr rfl fun m _ => (pow_succ' N m).symm
    rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun m => N ^ m) (r + 1),
      pow_zero, hNr, sub_zero]
  have hU_mul_right : U * h1 = 1 := by
    have h1eq : h1 = 1 - N := by simp [N]
    rw [h1eq, mul_sub, mul_one, Finset.sum_mul]
    have hshift : ∑ m ∈ Finset.range (r + 1), N ^ m * N =
        ∑ m ∈ Finset.range (r + 1), N ^ (m + 1) :=
      Finset.sum_congr rfl fun m _ => (pow_succ N m).symm
    rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun m => N ^ m) (r + 1),
      pow_zero, hNr, sub_zero]
  have hDh1 : D * h1 = h := by
    calc D * h1 = (D * Dinv) * h := by simp [h1, Matrix.mul_assoc]
      _ = h := by rw [hD_mul, Matrix.one_mul]
  refine ⟨U * Dinv, S.isLowerMat_mul hU_lower hDinv, ?_, ?_⟩
  · calc h * (U * Dinv) = (D * h1) * (U * Dinv) := by rw [hDh1]
      _ = D * ((h1 * U) * Dinv) := by simp [Matrix.mul_assoc]
      _ = D * Dinv := by rw [hU_mul_left, Matrix.one_mul]
      _ = 1 := hD_mul
  · calc (U * Dinv) * h = U * h1 := by simp [h1, Matrix.mul_assoc]
      _ = 1 := hU_mul_right

/-- Every matrix satisfying `S.IsLowerMat` is a unit. -/
theorem isUnit_of_isLowerMat {h : Matrix S.BlockIdx S.BlockIdx ℝ} (hh : S.IsLowerMat h) :
    IsUnit h := by
  obtain ⟨h', _, h1, h2⟩ := S.isLowerMat_inv hh
  exact ⟨⟨h, h', h1, h2⟩, rfl⟩

/-- The inverse of a unit matrix satisfying `S.IsLowerMat` also satisfies `S.IsLowerMat`. -/
theorem isLowerMat_inv_of_unit (u : (Matrix S.BlockIdx S.BlockIdx ℝ)ˣ)
    (hu : S.IsLowerMat (u : Matrix S.BlockIdx S.BlockIdx ℝ)) :
    S.IsLowerMat ((u⁻¹ : (Matrix S.BlockIdx S.BlockIdx ℝ)ˣ) :
      Matrix S.BlockIdx S.BlockIdx ℝ) := by
  obtain ⟨h', hh', _, hmul⟩ := S.isLowerMat_inv hu
  have heq : ((u⁻¹ : (Matrix S.BlockIdx S.BlockIdx ℝ)ˣ) : Matrix S.BlockIdx S.BlockIdx ℝ) = h' := by
    calc ((u⁻¹ : (Matrix S.BlockIdx S.BlockIdx ℝ)ˣ) : Matrix S.BlockIdx S.BlockIdx ℝ)
        = (h' * (u : Matrix S.BlockIdx S.BlockIdx ℝ)) *
            ((u⁻¹ : (Matrix S.BlockIdx S.BlockIdx ℝ)ˣ) : Matrix S.BlockIdx S.BlockIdx ℝ) := by
          rw [hmul, Matrix.one_mul]
      _ = h' * ((u : Matrix S.BlockIdx S.BlockIdx ℝ) *
            ((u⁻¹ : (Matrix S.BlockIdx S.BlockIdx ℝ)ˣ) : Matrix S.BlockIdx S.BlockIdx ℝ)) := by
          rw [Matrix.mul_assoc]
      _ = h' := by rw [Units.mul_inv, Matrix.mul_one]
  rwa [heq]

/-- The lower-triangular group `H` of `S` as a subgroup of invertible block matrices. -/
def lowerGroup : Subgroup (Matrix S.BlockIdx S.BlockIdx ℝ)ˣ where
  carrier := {u | S.IsLowerMat (u : Matrix S.BlockIdx S.BlockIdx ℝ)}
  mul_mem' hu hv := S.isLowerMat_mul hu hv
  one_mem' := S.isLowerMat_one
  inv_mem' hu := S.isLowerMat_inv_of_unit _ hu

/-- Membership characterization for `S.lowerGroup`. -/
@[simp]
theorem mem_lowerGroup_iff {u : (Matrix S.BlockIdx S.BlockIdx ℝ)ˣ} :
    u ∈ S.lowerGroup ↔ S.IsLowerMat (u : Matrix S.BlockIdx S.BlockIdx ℝ) := by
  rfl

/-! ### Section 2: The Congruence Representation `ρ(h) x = h x hᵀ` -/

/-- Polarized form of condition (V3): `X * Yᵀ + Y * Xᵀ ∈ ℝ · I_{n_k}`. -/
theorem v3_polarize {j k : Fin r} (hjk : j < k) {X Y : Matrix (Fin (S.n k)) (Fin (S.n j)) ℝ}
    (hX : X ∈ S.space k j hjk) (hY : Y ∈ S.space k j hjk) :
    ∃ c : ℝ, X * Yᵀ + Y * Xᵀ = c • (1 : Matrix (Fin (S.n k)) (Fin (S.n k)) ℝ) := by
  obtain ⟨cXY, hcXY⟩ := S.v3 hjk ((S.space k j hjk).add_mem hX hY)
  obtain ⟨cX, hcX⟩ := S.v3 hjk hX
  obtain ⟨cY, hcY⟩ := S.v3 hjk hY
  refine ⟨cXY - cX - cY, ?_⟩
  have hexp : (X + Y) * (X + Y)ᵀ = X * Xᵀ + (X * Yᵀ + Y * Xᵀ) + Y * Yᵀ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  have hsub : X * Yᵀ + Y * Xᵀ = (X + Y) * (X + Y)ᵀ - X * Xᵀ - Y * Yᵀ := by
    rw [hexp]; abel
  rw [hsub, hcXY, hcX, hcY, sub_smul, sub_smul]

/-- Congruence `x ↦ h * x * hᵀ` by `h ∈ H` preserves `S.ambientSpace`. -/
theorem mul_ambient_mul_transpose_mem {h x : Matrix S.BlockIdx S.BlockIdx ℝ}
    (hh : S.IsLowerMat h) (hx : x ∈ S.ambientSpace) :
    h * x * hᵀ ∈ S.ambientSpace := by
  have hh' := S.isLowerMat_iff.mp hh
  have hx' := S.mem_ambientSpace_iff.mp hx
  let xs : S.ambientSpace := ⟨x, hx⟩
  have hx_sym : xᵀ = x := hx'.1
  have hmul_mem : ∀ {p q b : Fin r} (hbq : b < q) (hqp : q ≤ p),
      blockMat h p q * blockMat x q b ∈ S.space p b (lt_of_lt_of_le hbq hqp) := by
    intro p q b hbq hqp
    rcases eq_or_lt_of_le hqp with rfl | hlt
    · rw [S.blockMat_diag_eq_of_isLowerMat hh q, Matrix.smul_mul, Matrix.one_mul]
      exact (S.space q b hbq).smul_mem _ (hx'.2.2 q b hbq)
    · exact S.v1 hbq hlt (hh'.2.2 p q hlt) (hx'.2.2 q b hbq)
  rw [S.mem_ambientSpace_iff]
  refine ⟨?_, fun i => ?_, fun k j hjk => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hx_sym,
      Matrix.mul_assoc]
  · let f : Fin r → Fin r → Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ :=
      fun a b => blockMat h i a * blockMat x a b * (blockMat h i b)ᵀ
    have hblk : blockMat (h * x * hᵀ) i i = ∑ a : Fin r, ∑ b : Fin r, f a b := by
      rw [blockMat_mul]
      calc ∑ b : Fin r, blockMat (h * x) i b * blockMat hᵀ b i
          = ∑ b : Fin r, ∑ a : Fin r, f a b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [blockMat_mul, blockMat_transpose, Matrix.sum_mul]
        _ = ∑ a : Fin r, ∑ b : Fin r, f a b := Finset.sum_comm
    have hsym_f : ∀ a b : Fin r,
        f a b + f b a ∈ Submodule.span ℝ {(1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ)} := by
      intro a b
      have hpair : ∀ {p q : Fin r}, p ≤ q →
          f p q + f q p ∈ Submodule.span ℝ {(1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ)} := by
        intro p q hpq
        by_cases hiq : i < q
        · have h0 : blockMat h i q = 0 := hh'.2.1 i q hiq
          simp [f, h0]
        · have hqi : q ≤ i := not_lt.mp hiq
          rcases eq_or_lt_of_le hpq with rfl | hlt
          · have hfp : f p p ∈
                Submodule.span ℝ {(1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ)} := by
              dsimp only [f]
              rw [S.blockMat_diag_eq xs p, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
              rcases eq_or_lt_of_le hqi with rfl | hpi
              · rw [S.blockMat_diag_eq_of_isLowerMat hh p, Matrix.transpose_smul,
                  Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
                  smul_smul, smul_smul]
                exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
              · obtain ⟨c, hc⟩ := S.v3 hpi (hh'.2.2 i p hpi)
                rw [hc, smul_smul]
                exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            exact Submodule.add_mem _ hfp hfp
          · have hpi : p < i := lt_of_lt_of_le hlt hqi
            have hY : blockMat h i q * blockMat x q p ∈ S.space i p hpi := hmul_mem hlt hqi
            have hX : blockMat h i p ∈ S.space i p hpi := hh'.2.2 i p hpi
            obtain ⟨c, hc⟩ := S.v3_polarize hpi hY hX
            have hsum_eq : f p q + f q p =
                (blockMat h i q * blockMat x q p) * (blockMat h i p)ᵀ +
                blockMat h i p * (blockMat h i q * blockMat x q p)ᵀ := by
              dsimp only [f]
              have hxpq : blockMat x p q = (blockMat x q p)ᵀ := by
                rw [← blockMat_transpose, hx_sym]
              rw [hxpq, Matrix.transpose_mul, Matrix.mul_assoc, add_comm]
            rw [hsum_eq, hc]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      rcases le_total a b with hab | hba
      · exact hpair hab
      · rw [add_comm]; exact hpair hba
    have hdouble : ∑ a : Fin r, ∑ b : Fin r, f a b =
        (1 / 2 : ℝ) • ∑ a : Fin r, ∑ b : Fin r, (f a b + f b a) := by
      have hcomm : ∑ a : Fin r, ∑ b : Fin r, f b a = ∑ a : Fin r, ∑ b : Fin r, f a b :=
        Finset.sum_comm
      have hadd : ∑ a : Fin r, ∑ b : Fin r, (f a b + f b a) =
          (2 : ℝ) • ∑ a : Fin r, ∑ b : Fin r, f a b := by
        simp only [Finset.sum_add_distrib, hcomm, two_smul]
      rw [hadd, smul_smul]
      norm_num
    have hspan : blockMat (h * x * hᵀ) i i ∈
        Submodule.span ℝ {(1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ)} := by
      rw [hblk, hdouble]
      exact Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => hsym_f a b)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    exact ⟨c, hc.symm⟩
  · rw [blockMat_mul]
    refine (S.space k j hjk).sum_mem fun b _ => ?_
    rw [blockMat_mul, blockMat_transpose, Matrix.sum_mul]
    refine (S.space k j hjk).sum_mem fun a _ => ?_
    by_cases hka : k < a
    · rw [hh'.2.1 k a hka, Matrix.zero_mul, Matrix.zero_mul]
      exact (S.space k j hjk).zero_mem
    · by_cases hjb : j < b
      · rw [hh'.2.1 j b hjb, Matrix.transpose_zero, Matrix.mul_zero]
        exact (S.space k j hjk).zero_mem
      · have hak : a ≤ k := not_lt.mp hka
        have hbj : b ≤ j := not_lt.mp hjb
        rcases lt_trichotomy a b with hab | rfl | hba
        · have hYb : blockMat h j b * blockMat x b a ∈ S.space j a (lt_of_lt_of_le hab hbj) :=
            hmul_mem hab hbj
          have hka' : a < k := lt_trans (lt_of_lt_of_le hab hbj) hjk
          have hxab : blockMat x a b = (blockMat x b a)ᵀ := by
            rw [← blockMat_transpose, hx_sym]
          have hrew : blockMat h k a * blockMat x a b * (blockMat h j b)ᵀ =
              blockMat h k a * (blockMat h j b * blockMat x b a)ᵀ := by
            rw [hxab, Matrix.transpose_mul, Matrix.mul_assoc]
          rw [hrew]
          exact S.v2 (lt_of_lt_of_le hab hbj) hjk (hh'.2.2 k a hka') hYb
        · rw [S.blockMat_diag_eq xs a, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          rcases eq_or_lt_of_le hbj with rfl | haj
          · rw [S.blockMat_diag_eq_of_isLowerMat hh a, Matrix.transpose_smul,
              Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one]
            exact (S.space k a hjk).smul_mem _ ((S.space k a hjk).smul_mem _ (hh'.2.2 k a hjk))
          · exact (S.space k j hjk).smul_mem _
              (S.v2 haj hjk (hh'.2.2 k a (haj.trans hjk)) (hh'.2.2 j a haj))
        · have hYa : blockMat h k a * blockMat x a b ∈ S.space k b (lt_of_lt_of_le hba hak) :=
            hmul_mem hba hak
          rcases eq_or_lt_of_le hbj with rfl | hbj'
          · rw [S.blockMat_diag_eq_of_isLowerMat hh b, Matrix.transpose_smul,
              Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one]
            exact (S.space k b hjk).smul_mem _ hYa
          · exact S.v2 hbj' hjk hYa (hh'.2.2 j b hbj')

/-- The linear representation `ρ : H →* GL(V)` given by `ρ(h)(x) = h * x * hᵀ`. -/
def rho : S.lowerGroup →* (S.ambientSpace ≃ₗ[ℝ] S.ambientSpace) where
  toFun h :=
    let H : Matrix S.BlockIdx S.BlockIdx ℝ := h.1
    let Hi : Matrix S.BlockIdx S.BlockIdx ℝ := (h⁻¹ : S.lowerGroup).1
    { toFun := fun x => ⟨H * x.1 * Hᵀ, S.mul_ambient_mul_transpose_mem h.2 x.2⟩
      map_add' := fun x y => by apply Subtype.ext; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by apply Subtype.ext; simp
      invFun := fun x => ⟨Hi * x.1 * Hiᵀ, S.mul_ambient_mul_transpose_mem h⁻¹.2 x.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        have h1 : Hi * H = 1 := Units.inv_mul h.1
        have h2 : Hᵀ * Hiᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
        change Hi * (H * x.1 * Hᵀ) * Hiᵀ = x.1
        calc Hi * (H * x.1 * Hᵀ) * Hiᵀ = (Hi * H) * x.1 * (Hᵀ * Hiᵀ) := by
              simp [Matrix.mul_assoc]
          _ = x.1 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun x => by
        apply Subtype.ext
        have h1 : H * Hi = 1 := Units.mul_inv h.1
        have h2 : Hiᵀ * Hᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
        change H * (Hi * x.1 * Hiᵀ) * Hᵀ = x.1
        calc H * (Hi * x.1 * Hiᵀ) * Hᵀ = (H * Hi) * x.1 * (Hiᵀ * Hᵀ) := by
              simp [Matrix.mul_assoc]
          _ = x.1 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one] }
  map_one' := by
    apply LinearEquiv.ext; intro x; apply Subtype.ext
    simp
  map_mul' h₁ h₂ := by
    apply LinearEquiv.ext; intro x; apply Subtype.ext
    let H₁ : Matrix S.BlockIdx S.BlockIdx ℝ := h₁.1
    let H₂ : Matrix S.BlockIdx S.BlockIdx ℝ := h₂.1
    change (H₁ * H₂) * x.1 * (H₁ * H₂)ᵀ = H₁ * (H₂ * x.1 * H₂ᵀ) * H₁ᵀ
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Explicit matrix formula for `S.rho h x`. -/
@[simp]
theorem coe_rho_apply (h : S.lowerGroup) (x : S.ambientSpace) :
    (S.rho h x : Matrix S.BlockIdx S.BlockIdx ℝ) =
      (h.1 : Matrix S.BlockIdx S.BlockIdx ℝ) * x.1 *
        (h.1 : Matrix S.BlockIdx S.BlockIdx ℝ)ᵀ := by
  rfl

private theorem posDef_mul_mul_transpose_of_isUnit {M B : Matrix S.BlockIdx S.BlockIdx ℝ}
    (hM : M.PosDef) (hB : IsUnit B) : (B * M * Bᵀ).PosDef := by
  obtain ⟨u, rfl⟩ := hB
  have hinj : Function.Injective (u : Matrix S.BlockIdx S.BlockIdx ℝ).vecMul := by
    intro v w hvw
    have h1 := congrArg (fun z => z ᵥ* (u⁻¹ : (Matrix S.BlockIdx S.BlockIdx ℝ)ˣ).1) hvw
    simpa [Matrix.vecMul_vecMul] using h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same hinj

/-- Congruence by `S.rho h` preserves membership in `S.cone`. -/
theorem rho_mem_cone_iff (h : S.lowerGroup) (x : S.ambientSpace) :
    S.rho h x ∈ S.cone ↔ x ∈ S.cone := by
  constructor
  · intro hx
    have hinv : S.rho h⁻¹ (S.rho h x) ∈ S.cone := by
      rw [mem_cone_iff, coe_rho_apply]
      exact S.posDef_mul_mul_transpose_of_isUnit (S.mem_cone_iff.mp hx) h⁻¹.1.isUnit
    have heq : S.rho h⁻¹ (S.rho h x) = x := by
      change (S.rho h⁻¹ * S.rho h) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rwa [heq] at hinv
  · intro hx
    rw [mem_cone_iff, coe_rho_apply]
    exact S.posDef_mul_mul_transpose_of_isUnit (S.mem_cone_iff.mp hx) h.1.isUnit

/-- Every `S.rho h` lies in the cone automorphism group `coneAutGroup S.cone`. -/
theorem rho_mem_coneAutGroup (h : S.lowerGroup) : S.rho h ∈ coneAutGroup S.cone := by
  rw [mem_coneAutGroup_iff]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (S.rho_mem_cone_iff h x).mpr hx
  · intro hy
    refine ⟨S.rho h⁻¹ y, (S.rho_mem_cone_iff h⁻¹ y).mpr hy, ?_⟩
    change (S.rho h * S.rho h⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl

/-! ### Section 3: Open Regular Convexity and Block-Cholesky Transitivity -/

/-- The positive definite cone `S.cone` is open in `S.ambientSpace`. -/
theorem isOpen_cone : IsOpen S.cone := by
  rw [isOpen_iff_mem_nhds]
  intro M hM
  have hM' : M.1.PosDef := S.mem_cone_iff.mp hM
  by_cases hne : Nonempty S.BlockIdx
  · let S₁ : Set (S.BlockIdx → ℝ) := Metric.sphere 0 1
    have hcomp : IsCompact S₁ := isCompact_sphere 0 1
    have hS₁ne : S₁.Nonempty := by
      refine ⟨fun _ => 1, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
      have hsup : Finset.univ.sup (fun _ : S.BlockIdx => ‖(1 : ℝ)‖₊) = 1 := by
        apply le_antisymm
        · exact Finset.sup_le fun _ _ => by simp
        · obtain ⟨i₀⟩ := hne
          exact le_trans (by simp) (Finset.le_sup (f := fun _ : S.BlockIdx => ‖(1 : ℝ)‖₊)
            (Finset.mem_univ i₀))
      simpa using congrArg NNReal.toReal hsup
    let q : (S.BlockIdx → ℝ) → ℝ := fun v => v ⬝ᵥ M.1 *ᵥ v
    have hq_cont : Continuous q := by
      have : q = fun v => ∑ i : S.BlockIdx, ∑ j : S.BlockIdx, v i * M.1 i j * v j := by
        ext v
        simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [this]
      fun_prop
    obtain ⟨v₀, hv₀, hmin⟩ := hcomp.exists_isMinOn hS₁ne hq_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, h0, dist_self] at hv₀
      norm_num at hv₀
    have hm_pos : 0 < q v₀ := by
      simpa [q] using hM'.dotProduct_mulVec_pos hv₀_ne
    let Ncard : ℝ := (Fintype.card S.BlockIdx : ℝ)
    have hNpos : 0 < Ncard := Nat.cast_pos.mpr Fintype.card_pos
    let δ : ℝ := q v₀ / (2 * Ncard ^ 2)
    have hδ_pos : 0 < δ := div_pos hm_pos (by positivity)
    let U : Set S.ambientSpace :=
      ⋂ i : S.BlockIdx, ⋂ j : S.BlockIdx,
        {N : S.ambientSpace | N.1 i j ∈ Set.Ioo (M.1 i j - δ) (M.1 i j + δ)}
    have hU_open : IsOpen U := by
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      have hcoord : Continuous (fun N : S.ambientSpace => N.1 i j) :=
        continuous_subtype_val.matrix_elem i j
      exact isOpen_Ioo.preimage hcoord
    have hM_mem : M ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Ioo]
      intro i j
      constructor <;> linarith
    refine Filter.mem_of_superset (hU_open.mem_nhds hM_mem) ?_
    intro N hN
    rw [mem_cone_iff]
    have hN_close : ∀ i j, |N.1 i j - M.1 i j| < δ := by
      intro i j
      have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hN i) j
      rw [Set.mem_ofPred_eq, Set.mem_Ioo] at hmem
      rw [abs_lt]
      constructor <;> linarith
    have hN_herm : N.1.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (S.mem_ambientSpace_iff.mp N.2).1
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hN_herm, fun w hw => ?_⟩
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let v : S.BlockIdx → ℝ := ‖w‖⁻¹ • w
    have hv_mem : v ∈ S₁ := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hwnorm.ne']
    have hv_le : ∀ i, |v i| ≤ 1 := by
      intro i
      have h1 : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
      rw [Metric.mem_sphere, dist_zero_right] at hv_mem
      simpa [Real.norm_eq_abs, hv_mem] using h1
    have hdiff : |(v ⬝ᵥ N.1 *ᵥ v) - q v| ≤ Ncard ^ 2 * δ := by
      have hsub : (v ⬝ᵥ N.1 *ᵥ v) - q v =
          ∑ i : S.BlockIdx, ∑ j : S.BlockIdx, v i * (N.1 i j - M.1 i j) * v j := by
        simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsub]
      calc |∑ i : S.BlockIdx, ∑ j : S.BlockIdx, v i * (N.1 i j - M.1 i j) * v j|
          ≤ ∑ i : S.BlockIdx, |∑ j : S.BlockIdx, v i * (N.1 i j - M.1 i j) * v j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : S.BlockIdx, ∑ j : S.BlockIdx, |v i * (N.1 i j - M.1 i j) * v j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : S.BlockIdx, ∑ _j : S.BlockIdx, δ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have h1 : |v i| * |N.1 i j - M.1 i j| ≤ 1 * δ :=
              mul_le_mul (hv_le i) (hN_close i j).le (abs_nonneg _) zero_le_one
            have h2 : |v i| * |N.1 i j - M.1 i j| * |v j| ≤ (1 * δ) * 1 :=
              mul_le_mul h1 (hv_le j) (abs_nonneg _) (by positivity)
            linarith
        _ = Ncard ^ 2 * δ := by simp [Ncard, sq, mul_assoc]
    have hqv : q v₀ ≤ q v := hmin hv_mem
    have hNv_pos : 0 < v ⬝ᵥ N.1 *ᵥ v := by
      have h1 : Ncard ^ 2 * δ = q v₀ / 2 := by
        dsimp only [δ]
        field_simp [hNpos.ne']
      have h2 := (abs_le.mp hdiff).1
      linarith
    have hscale : w ⬝ᵥ N.1 *ᵥ w = ‖w‖ ^ 2 * (v ⬝ᵥ N.1 *ᵥ v) := by
      have hw_eq : w = ‖w‖ • v := by simp [v, smul_smul, hwnorm.ne']
      conv_lhs => rw [hw_eq]
      simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]
    simpa [hscale] using mul_pos (sq_pos_of_pos hwnorm) hNv_pos
  · have hEmpty : IsEmpty S.BlockIdx := not_nonempty_iff.mp hne
    have huniv : S.cone = Set.univ := by
      ext N
      simp only [mem_cone_iff, Set.mem_univ, iff_true, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w hw => (hw (Subsingleton.elim w 0)).elim⟩
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (S.mem_ambientSpace_iff.mp N.2).1
    rw [huniv]
    exact Filter.univ_mem

/-- `S.cone` is an open regular convex cone for `0 < r`. -/
theorem isOpenRegularConvexCone_cone (hr : 0 < r) : IsOpenRegularConvexCone S.cone := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [isOpenRegularConvexCone_iff, containsNoLine_iff]
  refine ⟨S.isOpen_cone, ⟨S.idElem, S.idElem_mem_cone⟩, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    rw [mem_cone_iff] at hx hy ⊢
    change (a • x.1 + b • y.1).PosDef
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hx
      · exact (hx.smul ha').add (hy.smul hb')
  · intro c hc x hx
    rw [mem_cone_iff] at hx ⊢
    exact hx.smul hc
  · intro x v hline
    have hquad : ∀ w : S.BlockIdx → ℝ, w ⬝ᵥ v.1 *ᵥ w = 0 := by
      intro w
      by_cases hw : w = 0
      · subst hw; simp
      · by_contra hne
        let t : ℝ := -(w ⬝ᵥ x.1 *ᵥ w) / (w ⬝ᵥ v.1 *ᵥ w)
        have hpos : 0 < w ⬝ᵥ (x + t • v).1 *ᵥ w := by
          simpa using (S.mem_cone_iff.mp (hline t)).dotProduct_mulVec_pos hw
        have hcalc : w ⬝ᵥ (x + t • v).1 *ᵥ w = 0 := by
          have : w ⬝ᵥ (x.1 + t • v.1) *ᵥ w =
              w ⬝ᵥ x.1 *ᵥ w + t * (w ⬝ᵥ v.1 *ᵥ w) := by
            simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
          change w ⬝ᵥ (x.1 + t • v.1) *ᵥ w = 0
          rw [this]
          dsimp only [t]
          field_simp [hne]
          ring
        linarith
    apply Subtype.ext
    ext i j
    have hv_sym : v.1ᵀ = v.1 := (S.mem_ambientSpace_iff.mp v.2).1
    have hdiag : ∀ k : S.BlockIdx, v.1 k k = 0 := by
      intro k
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hquad (Pi.single k 1)
    have hij := hquad (Pi.single i 1 + Pi.single j 1)
    have hexp : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ v.1 *ᵥ
        (Pi.single i 1 + Pi.single j 1) =
        v.1 i i + v.1 i j + v.1 j i + v.1 j j := by
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      ring
    have hsym_ij : v.1 j i = v.1 i j := by
      simpa using congrFun (congrFun hv_sym i) j
    rw [hexp, hdiag i, hdiag j, hsym_ij] at hij
    change v.1 i j = 0
    linarith

/-- The trailing Ishi subsystem obtained by dropping block `0`. -/
@[expose] def tail {r : ℕ} (S : IshiSystem (r + 1)) : IshiSystem r where
  n i := S.n i.succ
  hn i := S.hn i.succ
  space k j hjk := S.space k.succ j.succ (Fin.succ_lt_succ_iff.mpr hjk)
  v1 := fun {_ _ _} hij hjk {_ _} hX hY =>
    S.v1 (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjk) hX hY
  v2 := fun {_ _ _} hij hjk {_ _} hX hY =>
    S.v2 (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjk) hX hY
  v3 := fun {_ _} hjk {_} hX => S.v3 (Fin.succ_lt_succ_iff.mpr hjk) hX

@[simp]
theorem tail_n {r : ℕ} (S : IshiSystem (r + 1)) (i : Fin r) : S.tail.n i = S.n i.succ := by
  rfl

@[simp]
theorem tail_space {r : ℕ} (S : IshiSystem (r + 1)) {k j : Fin r} (hjk : j < k) :
    S.tail.space k j hjk = S.space k.succ j.succ (Fin.succ_lt_succ_iff.mpr hjk) := by
  rfl

/-- Block-Cholesky factorization: every `x ∈ S.cone` is of the form `h * I * hᵀ` for a
lower-triangular `h` with strictly positive diagonal coefficients. -/
theorem exists_lowerMat_rho_idElem :
    ∀ {r : ℕ} (S : IshiSystem r) {x : S.ambientSpace}, x ∈ S.cone →
      ∃ h : Matrix S.BlockIdx S.BlockIdx ℝ,
        S.IsLowerMat h ∧ (∀ i, 0 < S.diagCoeff h i) ∧
        h * (S.idElem : Matrix S.BlockIdx S.BlockIdx ℝ) * hᵀ = x.1
  | 0, S, x, _ => by
    refine ⟨1, S.isLowerMat_one, fun i => Fin.elim0 i, ?_⟩
    ext ⟨i, _⟩; exact Fin.elim0 i
  | r + 1, S, x, hx => by
    have hx_pd : x.1.PosDef := S.mem_cone_iff.mp hx
    let x0 : ℝ := S.diagVal x 0
    have hx0 : 0 < x0 := by
      let e0 : S.BlockIdx → ℝ := Pi.single ⟨0, ⟨0, S.hn 0⟩⟩ 1
      have he0 : e0 ≠ 0 := by
        intro h
        have := congrFun h ⟨0, ⟨0, S.hn 0⟩⟩
        simp [e0] at this
      have hpos := hx_pd.dotProduct_mulVec_pos he0
      simpa [e0, x0, diagVal_def, blockMat_apply, dotProduct, Matrix.mulVec,
        Pi.single_apply] using hpos
    let uT : ∀ {k j : Fin (r + 1)} (hjk : j < k), S.space k j hjk := fun {k j} hjk =>
      if j = 0 then x0⁻¹ • S.offBlock x hjk else 0
    let uInvT : ∀ {k j : Fin (r + 1)} (hjk : j < k), S.space k j hjk := fun {k j} hjk =>
      if j = 0 then (-x0⁻¹) • S.offBlock x hjk else 0
    let u : Matrix S.BlockIdx S.BlockIdx ℝ := S.mkLower (fun _ => 1) uT
    let uInv : Matrix S.BlockIdx S.BlockIdx ℝ := S.mkLower (fun _ => 1) uInvT
    have hu : S.IsLowerMat u := (S.isLowerMat_mkLower_iff _ _).mpr fun _ => one_ne_zero
    have huInv : S.IsLowerMat uInv := (S.isLowerMat_mkLower_iff _ _).mpr fun _ => one_ne_zero
    have hu_mul_uInv : u * uInv = 1 := by
      apply matrix_ext_blockMat
      intro k j
      rw [blockMat_mul]
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [blockMat_one_of_ne (ne_of_gt hjk)]
        have hterm : ∀ i : Fin (r + 1), i ≠ j → i ≠ k →
            blockMat u k i * blockMat uInv i j = 0 := by
          intro i hij hik
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [S.blockMat_mkLower_upper _ _ hlt, Matrix.mul_zero]
          · rcases lt_or_gt_of_ne hik with hlt' | hgt'
            · have hi0 : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hgt)
              rw [S.blockMat_mkLower_lower _ _ hlt']
              simp [uT, hi0]
            · rw [S.blockMat_mkLower_upper _ _ hgt', Matrix.zero_mul]
        rw [Finset.sum_eq_add j k (ne_of_lt hjk)
          (fun i _ hne => hterm i hne.1 hne.2)
          (fun h => (h (Finset.mem_univ j)).elim)
          (fun h => (h (Finset.mem_univ k)).elim)]
        rw [S.blockMat_mkLower_lower _ _ hjk, S.blockMat_mkLower_diag,
          S.blockMat_mkLower_diag, S.blockMat_mkLower_lower _ _ hjk]
        by_cases hj : j = 0 <;> simp [uT, uInvT, hj]
      · rw [blockMat_one_diag, Finset.sum_eq_single j]
        · rw [S.blockMat_mkLower_diag, S.blockMat_mkLower_diag]; simp
        · intro i _ hij
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [S.blockMat_mkLower_upper _ _ hlt, Matrix.mul_zero]
          · rw [S.blockMat_mkLower_upper _ _ hgt, Matrix.zero_mul]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · rw [blockMat_one_of_ne (ne_of_lt hkj)]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hki : k < i
        · rw [S.blockMat_mkLower_upper _ _ hki, Matrix.zero_mul]
        · rw [S.blockMat_mkLower_upper _ _ (lt_of_le_of_lt (not_lt.mp hki) hkj), Matrix.mul_zero]
    let y : S.ambientSpace := ⟨uInv * x.1 * uInvᵀ, S.mul_ambient_mul_transpose_mem huInv x.2⟩
    have hy_pd : y.1.PosDef :=
      S.posDef_mul_mul_transpose_of_isUnit hx_pd (S.isUnit_of_isLowerMat huInv)
    have hy_right : ∀ k : Fin (r + 1), blockMat y.1 k 0 = blockMat (uInv * x.1) k 0 := by
      intro k
      change blockMat (uInv * x.1 * uInvᵀ) k 0 = blockMat (uInv * x.1) k 0
      rw [blockMat_mul, Finset.sum_eq_single 0]
      · rw [blockMat_transpose, S.blockMat_mkLower_diag]; simp
      · intro j _ hj0
        rw [blockMat_transpose, S.blockMat_mkLower_upper _ _ (Fin.pos_of_ne_zero hj0),
          Matrix.transpose_zero, Matrix.mul_zero]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hy0 : blockMat y.1 0 0 = x0 • 1 := by
      rw [hy_right 0, blockMat_mul, Finset.sum_eq_single 0]
      · rw [S.blockMat_mkLower_diag, S.blockMat_diag_eq x 0]; simp [x0]
      · intro i _ hi0
        rw [S.blockMat_mkLower_upper _ _ (Fin.pos_of_ne_zero hi0), Matrix.zero_mul]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hy_k0 : ∀ k : Fin r, blockMat y.1 k.succ 0 = 0 := by
      intro k
      rw [hy_right k.succ, blockMat_mul]
      have hkpos : 0 < k.succ := Fin.succ_pos k
      have hterm : ∀ i : Fin (r + 1), i ≠ 0 → i ≠ k.succ →
          blockMat uInv k.succ i * blockMat x.1 i 0 = 0 := by
        intro i hi0 hik
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · rw [S.blockMat_mkLower_lower _ _ hlt]; simp [uInvT, hi0]
        · rw [S.blockMat_mkLower_upper _ _ hgt, Matrix.zero_mul]
      rw [Finset.sum_eq_add 0 k.succ (ne_of_lt hkpos)
        (fun i _ hne => hterm i hne.1 hne.2)
        (fun h => (h (Finset.mem_univ 0)).elim)
        (fun h => (h (Finset.mem_univ k.succ)).elim)]
      rw [S.blockMat_mkLower_lower _ _ hkpos, S.blockMat_diag_eq x 0, S.blockMat_mkLower_diag]
      simp only [uInvT, ↓reduceIte, coe_offBlock, one_smul, Matrix.one_mul,
        Submodule.coe_smul_of_tower, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      have hcoef : S.diagVal x 0 * -x0⁻¹ = -1 := by
        dsimp only [x0]
        rw [mul_neg, mul_inv_cancel₀ hx0.ne']
      rw [hcoef, neg_one_smul, neg_add_cancel]
    have hy_0j : ∀ j : Fin r, blockMat y.1 0 j.succ = 0 := by
      intro j
      rw [← (S.mem_ambientSpace_iff.mp y.2).1, blockMat_transpose, hy_k0 j, Matrix.transpose_zero]
    let x'Off : ∀ {k j : Fin r} (hjk : j < k), S.tail.space k j hjk :=
      fun {k j} hjk => S.offBlock y (Fin.succ_lt_succ_iff.mpr hjk)
    let x' : S.tail.ambientSpace := S.tail.mkAmbient (fun i => S.diagVal y i.succ) x'Off
    have hx'_blk : ∀ k j : Fin r, blockMat x'.1 k j = blockMat y.1 k.succ j.succ := by
      intro k j
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [← S.tail.coe_offBlock x' hjk]
        dsimp only [x']
        rw [S.tail.offBlock_mkAmbient]
        exact S.coe_offBlock y (Fin.succ_lt_succ_iff.mpr hjk)
      · rw [S.tail.blockMat_diag_eq x' j]
        dsimp only [x']
        rw [S.tail.diagVal_mkAmbient, S.blockMat_diag_eq y j.succ]; rfl
      · rw [S.tail.blockMat_upper_eq x' hkj]
        dsimp only [x']
        rw [S.tail.offBlock_mkAmbient, S.blockMat_upper_eq y (Fin.succ_lt_succ_iff.mpr hkj)]; rfl
    have hx'_pos : x' ∈ S.tail.cone := by
      rw [mem_cone_iff, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
                 exact (S.tail.mem_ambientSpace_iff.mp x'.2).1, fun w hw => ?_⟩
      let wFull : S.BlockIdx → ℝ := fun ⟨i, a⟩ =>
        Fin.cases (motive := fun i => Fin (S.n i) → ℝ) (fun _ => 0) (fun i' a' => w ⟨i', a'⟩) i a
      have hwFull_ne : wFull ≠ 0 := by
        intro h0
        apply hw
        ext ⟨i', a'⟩
        simpa [wFull] using congrFun h0 ⟨i'.succ, a'⟩
      have hquad : wFull ⬝ᵥ y.1 *ᵥ wFull = w ⬝ᵥ x'.1 *ᵥ w := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Fintype.sum_sigma, Fin.sum_univ_succ]
        have h0 : ∑ a : Fin (S.n 0),
            ∑ idx : S.BlockIdx, wFull ⟨0, a⟩ * (y.1 ⟨0, a⟩ idx * wFull idx) = 0 := by
          simp [wFull]
        rw [h0, zero_add, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_sigma, Fin.sum_univ_succ]
        have h0' : ∑ b : Fin (S.n 0),
            wFull ⟨k.succ, a⟩ * (y.1 ⟨k.succ, a⟩ ⟨0, b⟩ * wFull ⟨0, b⟩) = 0 := by
          simp [wFull]
        rw [h0', zero_add, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
        have hbij : y.1 ⟨k.succ, a⟩ ⟨j.succ, b⟩ = x'.1 ⟨k, a⟩ ⟨j, b⟩ := by
          have h1 : blockMat y.1 k.succ j.succ a b = y.1 ⟨k.succ, a⟩ ⟨j.succ, b⟩ :=
            blockMat_apply y.1 k.succ j.succ a b
          have h2 : blockMat x'.1 k j a b = x'.1 ⟨k, a⟩ ⟨j, b⟩ :=
            blockMat_apply x'.1 k j a b
          rw [← h1, ← h2, hx'_blk k j]
        simp [wFull, hbij]
      rw [star_trivial, ← hquad]
      exact hy_pd.dotProduct_mulVec_pos hwFull_ne
    obtain ⟨h', hh', hh'_pos, hh'_eq⟩ := exists_lowerMat_rho_idElem S.tail hx'_pos
    have hh'' := S.tail.isLowerMat_iff.mp hh'
    rw [S.tail.coe_idElem, Matrix.mul_one] at hh'_eq
    let dT : ∀ {k j : Fin (r + 1)} (hjk : j < k), S.space k j hjk := fun {k j} hjk =>
      Fin.cases (motive := fun k => ∀ (h : j < k), S.space k j h)
        (fun h => (Fin.not_lt_zero j h).elim)
        (fun k' hjk' =>
          Fin.cases (motive := fun j => ∀ (h : j < k'.succ), S.space k'.succ j h)
            (fun _ => 0)
            (fun j' hjk'' =>
              ⟨blockMat h' k' j', by
                change blockMat h' k' j' ∈ S.tail.space k' j' (Fin.succ_lt_succ_iff.mp hjk'')
                exact hh''.2.2 k' j' (Fin.succ_lt_succ_iff.mp hjk'')⟩)
            j hjk')
        k hjk
    let dt : Fin (r + 1) → ℝ := Fin.cases (Real.sqrt x0) (S.tail.diagCoeff h')
    have hdt_pos : ∀ i, 0 < dt i :=
      Fin.cases (Real.sqrt_pos.mpr hx0) (fun i' => hh'_pos i')
    let d : Matrix S.BlockIdx S.BlockIdx ℝ := S.mkLower dt dT
    have hd_pos : ∀ i, 0 < S.diagCoeff d i := fun i => by
      rw [S.diagCoeff_mkLower]; exact hdt_pos i
    have hd : S.IsLowerMat d :=
      (S.isLowerMat_mkLower_iff _ _).mpr fun i => (hdt_pos i).ne'
    have hd_blk0 : ∀ k : Fin r, blockMat d k.succ 0 = 0 := by
      intro k
      rw [S.blockMat_mkLower_lower _ _ (Fin.succ_pos k)]
      rfl
    have hd_blk_succ : ∀ k j : Fin r, blockMat d k.succ j.succ = blockMat h' k j := by
      intro k j
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [S.blockMat_mkLower_lower _ _ (Fin.succ_lt_succ_iff.mpr hjk)]; rfl
      · rw [S.blockMat_mkLower_diag, S.tail.blockMat_diag_eq_of_isLowerMat hh' j]; rfl
      · rw [S.blockMat_mkLower_upper _ _ (Fin.succ_lt_succ_iff.mpr hkj), hh''.2.1 k j hkj]; rfl
    have hd_mul : d * dᵀ = y.1 := by
      apply matrix_ext_blockMat
      intro k j
      rw [blockMat_mul, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun k' => ?_) k <;> refine Fin.cases ?_ (fun j' => ?_) j
      · have htail0 : ∑ i : Fin r, blockMat d 0 i.succ * blockMat dᵀ i.succ 0 = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [S.blockMat_mkLower_upper _ _ (Fin.succ_pos i), Matrix.zero_mul]
        rw [htail0, add_zero, blockMat_transpose, S.blockMat_mkLower_diag, hy0]
        simp [dt, smul_smul, Real.mul_self_sqrt hx0.le]
      · have h0 : blockMat d 0 0 * blockMat dᵀ 0 j'.succ = 0 := by
          rw [blockMat_transpose, hd_blk0 j', Matrix.transpose_zero, Matrix.mul_zero]
        have htail0 : ∑ i : Fin r, blockMat d 0 i.succ * blockMat dᵀ i.succ j'.succ = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [S.blockMat_mkLower_upper _ _ (Fin.succ_pos i), Matrix.zero_mul]
        rw [h0, htail0, add_zero, hy_0j j']
      · have h0 : blockMat d k'.succ 0 * blockMat dᵀ 0 0 = 0 := by
          rw [hd_blk0 k', Matrix.zero_mul]
        have htail0 : ∑ i : Fin r, blockMat d k'.succ i.succ * blockMat dᵀ i.succ 0 = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [blockMat_transpose, S.blockMat_mkLower_upper _ _ (Fin.succ_pos i),
              Matrix.transpose_zero, Matrix.mul_zero]
        rw [h0, htail0, add_zero, hy_k0 k']
      · have h0 : blockMat d k'.succ 0 * blockMat dᵀ 0 j'.succ = 0 := by
          rw [hd_blk0 k', Matrix.zero_mul]
        rw [h0, zero_add, ← hx'_blk k' j', ← hh'_eq, blockMat_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [blockMat_transpose, blockMat_transpose, hd_blk_succ k' i, hd_blk_succ j' i]; rfl
    refine ⟨u * d, S.isLowerMat_mul hu hd, fun i => ?_, ?_⟩
    · rw [S.diagCoeff_mul_of_isLowerMat hu hd i, S.diagCoeff_mkLower, one_mul]
      exact hd_pos i
    · rw [S.coe_idElem, Matrix.mul_one]
      have hu_mul_uInvT : uInvᵀ * uᵀ = 1 := by
        rw [← Matrix.transpose_mul, hu_mul_uInv, Matrix.transpose_one]
      calc (u * d) * (u * d)ᵀ = u * (d * dᵀ) * uᵀ := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = u * (uInv * x.1 * uInvᵀ) * uᵀ := by rw [hd_mul]
        _ = (u * uInv) * x.1 * (uInvᵀ * uᵀ) := by simp [Matrix.mul_assoc]
        _ = x.1 := by rw [hu_mul_uInv, hu_mul_uInvT, Matrix.one_mul, Matrix.mul_one]

/-- Transitivity of `S.lowerGroup` acting via `S.rho` from `S.idElem`. -/
theorem exists_lowerGroup_rho_idElem {x : S.ambientSpace} (hx : x ∈ S.cone) :
    ∃ h : S.lowerGroup, S.rho h S.idElem = x := by
  obtain ⟨H, hH, _, heq⟩ := S.exists_lowerMat_rho_idElem hx
  obtain ⟨u, rfl⟩ := S.isUnit_of_isLowerMat hH
  refine ⟨⟨u, hH⟩, Subtype.ext heq⟩

/-- Every Ishi cone `S.cone` (with `0 < r`) is a homogeneous cone. -/
theorem isHomogeneousCone_cone (hr : 0 < r) : IsHomogeneousCone S.cone := by
  rw [isHomogeneousCone_iff]
  refine ⟨S.isOpenRegularConvexCone_cone hr, fun x hx y hy => ?_⟩
  obtain ⟨hx', hxe⟩ := S.exists_lowerGroup_rho_idElem hx
  obtain ⟨hy', hye⟩ := S.exists_lowerGroup_rho_idElem hy
  refine ⟨S.rho (hy' * hx'⁻¹), S.rho_mem_coneAutGroup (hy' * hx'⁻¹), ?_⟩
  rw [map_mul]
  change S.rho hy' (S.rho hx'⁻¹ x) = y
  rw [← hxe]
  have hcancel : S.rho hx'⁻¹ (S.rho hx' S.idElem) = S.idElem := by
    change (S.rho hx'⁻¹ * S.rho hx') S.idElem = S.idElem
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hcancel, hye]

end IshiSystem

end Papers.arxiv_2405_09089
