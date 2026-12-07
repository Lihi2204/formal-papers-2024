module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Mohammed
   Mouniane, "Hyperstability of some functional equations in modular spaces", arXiv:2410.09082,
   https://arxiv.org/abs/2410.09082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09082.Quadratic
public import Papers.arxiv_2410_09082.MultiQuadratic

import Papers.arxiv_2410_09082.GeneralLinear
import Papers.arxiv_2410_09082.QuadraticToMultiQuadratic
import Papers.arxiv_2410_09082.MultiQuadraticRestricted

/-!
# Joint Non-Vacuity Witnesses for `arXiv:2410.09082`

Constructive non-vacuity checks confirming that all joint hypotheses of the main theorems of
`arXiv:2410.09082` are simultaneously satisfiable on concrete, non-trivial mathematical objects:

1. **Non-homogeneous mixed-power modular space (`ℝ × ℝ`, `ρ(x, y) = |x| + |y|²`, `τ = 4`)**:
   - Quadratic map `φ(x) = (x², 0)` (`φ(1) ≠ 0`) satisfies all hypotheses of
     `hyperstability_quadratic` (Theorem 1), `hyperstability_quadratic_rpow` (Corollary 1),
     `hyperstability_multi_quadratic` (Theorem 3), `hyperstability_multi_quadratic_rpow`
     (Corollary 3), and `hyperstability_multi_quadratic_rpow_ne_zero` (Corollary 3 on `E \ {0}`).
   - Affine map `ψ(x) = (3x + 1, 0)` (`ψ(0) ≠ 0`) satisfies all hypotheses of
     `hyperstability_general_linear` (Theorem 2), `hyperstability_general_linear_global`, and
     `hyperstability_general_linear_rpow` (Corollary 2).
2. **Banach space (`ℝ`, `CompleteSpace ℝ`)**:
   - Quadratic map `φ(x) = x²` (`φ(1) ≠ 0`) satisfies all hypotheses of
     `hyperstability_multi_quadratic_banach` (Theorem 4),
     `hyperstability_multi_quadratic_banach_rpow` (Corollary 4), and
     `hyperstability_multi_quadratic_banach_rpow_ne_zero` (Corollary 4 on `E \ {0}`).
-/

public section

open Filter Set
open NormedSpace
open scoped Topology

namespace Papers.arxiv_2410_09082

section Witnesses

/-- Non-trivial quadratic witness `φ(x) = (x², 0)` in the non-homogeneous mixed-power modular
space `(ℝ × ℝ, prodPowerModular)` (`τ = 4`), jointly satisfying all hypotheses of
`hyperstability_quadratic`, `hyperstability_quadratic_rpow`, `hyperstability_multi_quadratic`,
`hyperstability_multi_quadratic_rpow`, and `hyperstability_multi_quadratic_rpow_ne_zero`. -/
theorem witness_prodPowerModular_quadratic :
    ∃ (φ : ℝ → ℝ × ℝ), φ 1 ≠ 0 ∧
      IsQuadraticOn (Set.univ : Set ℝ) φ ∧
      IsMultiQuadraticOn 3 (Set.univ : Set ℝ) φ := by
  let φ : ℝ → ℝ × ℝ := fun x ↦ (x ^ 2, 0)
  have hne : φ 1 ≠ 0 := by
    intro h
    have h1 := congr_arg Prod.fst h
    norm_num [φ] at h1
  have hq : IsQuadraticOn (Set.univ : Set ℝ) φ := by
    refine hyperstability_quadratic_rpow (𝕜 := ℝ) (𝕜' := ℝ) (isSymmetricLinearClosed_univ ℝ)
      ⟨1, Set.mem_univ 1, one_ne_zero⟩ isConvexModular_prodPowerModular
      hasDeltaCondition_two_prodPowerModular (θ := 1) (p := -1) (q := -1)
      (by norm_num) ?_
    intro x _ _ y _ _
    have hdef : quadraticDefect φ x y = 0 := by
      rw [quadraticDefect_def]
      dsimp only [φ]
      ext <;> simp
      ring
    rw [hdef, isConvexModular_prodPowerModular.map_zero]
    positivity
  have hmq_full : IsMultiQuadraticOn 3 (Set.univ : Set ℝ) φ := by
    refine hyperstability_multi_quadratic_rpow (𝕜 := ℝ) (𝕜' := ℝ) (isSymmetricLinearClosed_univ ℝ)
      isConvexModular_prodPowerModular hasDeltaCondition_two_prodPowerModular (by omega : 2 ≤ 3)
      (θ := 1) (p := -1) (by norm_num) ?_
    intro x _
    have hdef : multiQuadraticDefect 3 φ x = 0 :=
      (isMultiQuadraticOn_iff_multiQuadraticDefect_eq_zero 3 Set.univ φ).mp
        (isMultiQuadraticOn_of_isQuadraticOn (𝕜 := ℝ) (𝕜' := ℝ)
          (isSymmetricLinearClosed_univ ℝ) hq 3) x (fun _ ↦ Set.mem_univ _)
    rw [hdef, isConvexModular_prodPowerModular.map_zero]
    positivity
  have hmq_res : IsMultiQuadraticOn 3 (Set.univ : Set ℝ) φ := by
    refine hyperstability_multi_quadratic_rpow_ne_zero (𝕜 := ℝ) (𝕜' := ℝ)
      (isSymmetricLinearClosed_univ ℝ) ⟨1, Set.mem_univ 1, one_ne_zero⟩
      isConvexModular_prodPowerModular hasDeltaCondition_two_prodPowerModular (by omega : 2 ≤ 3)
      (θ := 1) (p := -1) (by norm_num) ?_
    intro x _
    have hdef : multiQuadraticDefect 3 φ x = 0 := by
      rw [isMultiQuadraticOn_iff_multiQuadraticDefect_eq_zero] at hmq_full
      exact hmq_full x (fun _ ↦ Set.mem_univ _)
    rw [hdef, isConvexModular_prodPowerModular.map_zero]
    positivity
  exact ⟨φ, hne, hq, hmq_res⟩

/-- Non-trivial affine witness `ψ(x) = (3x + 1, 0)` (`ψ(0) = (1, 0) ≠ 0`) in `(ℝ × ℝ,
prodPowerModular)` (`τ = 4`), jointly satisfying all hypotheses of `hyperstability_general_linear`
and `hyperstability_general_linear_rpow`. -/
theorem witness_prodPowerModular_generalLinear :
    ∃ (ψ : ℝ → ℝ × ℝ), ψ 0 ≠ 0 ∧
      (∀ x y : ℝ, ψ (((1 / 2 : ℝ)) • x + ((1 / 3 : ℝ)) • y) =
        ((1 / 2 : ℝ)) • ψ x + ((1 / 3 : ℝ)) • ψ y + ((1 / 6 : ℝ)) • ψ 0) ∧
      (∀ x : ℝ, ((5 / 6 : ℝ)) • ψ 0 =
        ((1 / 2 : ℝ)) • ψ x + ((1 / 3 : ℝ)) • ψ ((-(1 / 2 : ℝ) * (1 / 3 : ℝ)⁻¹) • x)) := by
  let ψ : ℝ → ℝ × ℝ := fun x ↦ (3 * x + 1, 0)
  have hne : ψ 0 ≠ 0 := by
    intro h
    have h1 := congr_arg Prod.fst h
    norm_num [ψ] at h1
  have hgl := hyperstability_general_linear_rpow (𝕜 := ℝ) (𝕜' := ℝ)
    (isSymmetricLinearClosed_univ ℝ) ⟨1, Set.mem_univ 1, one_ne_zero⟩
    isConvexModular_prodPowerModular hasDeltaCondition_two_prodPowerModular
    (a := (1 / 2 : ℝ)) (b := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    (A := 1 / 2) (B := 1 / 3) (by norm_num) (by norm_num) (C := ((1 / 6 : ℝ), (0 : ℝ)))
    (α₀ := 0) (θ := 1) (θ' := 1) (p := -1) (q := -1) (r := 0)
    (φ := ψ)
    (Or.inr (Or.inl ⟨by norm_num, fun x _ _ y _ _ _ _ ↦ by
      have hdef : generalLinearDefect (𝕜' := ℝ) (1 / 2 : ℝ) (1 / 3 : ℝ)
          (1 / 2) (1 / 3) ((1 / 6 : ℝ), (0 : ℝ)) ψ x y = 0 := by
        rw [generalLinearDefect_def]
        dsimp only [ψ]
        ext <;> simp
        ring
      rw [hdef, isConvexModular_prodPowerModular.map_zero]
      positivity⟩))
  refine ⟨ψ, hne, fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h1 := hgl.1 x (Set.mem_univ x) y (Set.mem_univ y)
    have hC : ((1 / 6 : ℝ), (0 : ℝ)) = (1 / 6 : ℝ) • ψ 0 := by
      ext <;> simp [ψ]
    rwa [hC] at h1
  · have h2 := hgl.2.1 x (Set.mem_univ x)
    have hsum : ((1 / 2 + 1 / 3 : ℝ) : ℝ) = 5 / 6 := by norm_num
    rwa [hsum] at h2

/-- Non-trivial Banach-space witness `φ(x) = x²` on `ℝ`, jointly satisfying all hypotheses of
`hyperstability_multi_quadratic_banach`, `hyperstability_multi_quadratic_banach_rpow`, and
`hyperstability_multi_quadratic_banach_rpow_ne_zero`. -/
theorem witness_banach_multiQuadratic :
    CompleteSpace ℝ ∧ ∃ (φ : ℝ → ℝ), φ 1 ≠ 0 ∧ IsMultiQuadraticOn 3 (Set.univ : Set ℝ) φ := by
  refine ⟨inferInstance, fun x ↦ x ^ 2, by norm_num, ?_⟩
  refine hyperstability_multi_quadratic_banach_rpow_ne_zero (𝕜 := ℝ)
    (isSymmetricLinearClosed_univ ℝ) ⟨1, Set.mem_univ 1, one_ne_zero⟩ (by omega : 2 ≤ 3)
    (θ := 1) (p := -1) (by norm_num) ?_
  intro x _
  have hdef : multiQuadraticDefect 3 (fun z : ℝ ↦ z ^ 2) x = 0 := by
    have hq : IsQuadraticOn (Set.univ : Set ℝ) (fun z : ℝ ↦ z ^ 2) := by
      intro u _ v _
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    exact (isMultiQuadraticOn_iff_multiQuadraticDefect_eq_zero 3 Set.univ (fun z : ℝ ↦ z ^ 2)).mp
      (isMultiQuadraticOn_of_isQuadraticOn (𝕜 := ℝ) (𝕜' := ℝ)
        (isSymmetricLinearClosed_univ ℝ) hq 3) x (fun _ ↦ Set.mem_univ _)
  rw [hdef, norm_zero]
  positivity

end Witnesses

end Papers.arxiv_2410_09082
