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
public import Papers.arxiv_2408_14160.DeformativeGrading

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Original Deformative Families `L_{λ,μ}` and `\widetilde{L_{λ,μ}}^1` .. `\widetilde{L_{λ,μ}}^5`

Instantiates the original deformative Schrödinger-Witt algebra `DeformativeSW K lam mu`
(`L_{λ,μ}`) and its five central extension families `DeformativeSV1` .. `DeformativeSV5`
(`\widetilde{L_{λ,μ}}^1` .. `\widetilde{L_{λ,μ}}^5`) via `DeformativeCocycle` / `DeformativeExt`:

1. **Concrete 2-cocycles**: `cocycleSW`, `cocycleSV1`, `cocycleSV2`, `cocycleSV3`, repaired
   `cocycleSV4`, and `cocycleSV5`, together with `@[simp]` evaluation lemmas on central
   generators, Virasoro subalgebra isomorphisms (`virSubalgebraEquiv`), `ℤ`-gradings, `ZMod 2`
   parity gradings, finite generation, non-abelianity, and center characterizations.
2. **Source Erratum 2 (`rawSV4_jacobi_fails`)**: defines the unshifted bracket `rawSV4Bracket`
   from `main.tex:815-826` (using `δ_{m+n+2μ,0}` in `[Y_{m+1/2}, Y_{n+1/2}]`) and proves that it
   violates the Jacobi identity for every `μ ∈ 1/2 + ℤ`, justifying the repaired
   `δ_{m+n+2μ+1,0}` and `-(m+μ+1/2)((m+μ+1/2)^2-1) C_M` formula in `cocycleSV4`.

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Section 3, lines 754–887).

## Formalization Notes

* **Erratum 2 (`main.tex:815-826`)**: The source formula for `[Y_{m+1/2}, Y_{n+1/2}]` in
  `\widetilde{L_{1,μ}}^4` uses `-(m+μ)((m+μ)^2-1) δ_{m+n+2μ,0} C_M`, which fails the Jacobi
  identity on `(L_0, Y_{-t+1/2}, Y_{1-t+1/2})` for every `μ = t - 1/2` (`rawSV4_jacobi_fails`).
  Shifting to `δ_{m+n+2μ+1,0}` and `-(m+μ+1/2)((m+μ+1/2)^2-1) C_M` restores all Jacobi axioms.
-/

public section

namespace Papers.arxiv_2408_14160

open scoped DirectSum

section SharedHelpers

private def dfHalf (K : Type*) [CommRing K] [Algebra ℚ K] : K :=
  algebraMap ℚ K (2⁻¹)

private lemma two_mul_dfHalf {K : Type*} [CommRing K] [Algebra ℚ K] :
    (2 : K) * dfHalf K = 1 := by
  rw [dfHalf, ← map_ofNat (algebraMap ℚ K) 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]

private lemma virCoeff_skew (K : Type*) [CommRing K] [Algebra ℚ K] (m n : ℤ) :
    (if n + m = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff n) else 0) =
      -(if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) := by
  by_cases h : m + n = 0
  · have hne : n = -m := by omega
    simp [hne, LieAlgebra.Virasoro.centralCoeff_neg]
  · have hnm : n + m ≠ 0 := by omega
    simp [h, hnm]

private lemma virCoeff_jacobi (K : Type*) [CommRing K] [Algebra ℚ K] (k m n : ℤ) :
    ((n - m : ℤ) : K) *
        (if k + (m + n) = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff k) else 0) +
      ((k - n : ℤ) : K) *
        (if m + (n + k) = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) +
      ((m - k : ℤ) : K) * (if n + (k + m) = 0 then
        algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff n) else 0) = 0 := by
  by_cases h : k + m + n = 0
  · have h1 : k + (m + n) = 0 := by omega
    have h2 : m + (n + k) = 0 := by omega
    have h3 : n + (k + m) = 0 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    have hj := LieAlgebra.Virasoro.centralCoeff_jacobi (show k + m + n = 0 by omega)
    have hmap := congrArg (algebraMap ℚ K) hj
    simp only [map_add, map_mul, map_sub, map_intCast, map_zero] at hmap
    push_cast
    linear_combination -hmap
  · have h1 : k + (m + n) ≠ 0 := by omega
    have h2 : m + (n + k) ≠ 0 := by omega
    have h3 : n + (k + m) ≠ 0 := by omega
    simp [h1, h2, h3]

private lemma virLL_jacobi {K Z : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup Z] [Module K Z]
    (cL : Z) (k m n : ℤ) :
    ((n - m : ℤ) : K) •
        ((if k + (m + n) = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff k) else 0) •
          cL) +
      ((k - n : ℤ) : K) •
        ((if m + (n + k) = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) •
          cL) +
      ((m - k : ℤ) : K) •
        ((if n + (k + m) = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff n) else 0) •
          cL) = 0 := by
  simp only [smul_smul, ← add_smul]
  rw [virCoeff_jacobi K k m n, zero_smul]

private lemma scalar_ne_zero_of_one_smul {K : Type*} [CommRing K] (r : K) (h : r • (1 : K) = 0) :
    r = 0 := by
  simpa using h

end SharedHelpers

/-! ### 1. Unextended Deformative Algebra `L_{λ,μ}` (`DeformativeSW`) -/

section FamilySW

/-- Zero 2-cocycle defining `DeformativeSW K lam mu` (`L_{λ,μ}`). -/
def cocycleSW (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    DeformativeCocycle K lam mu PUnit where
  LL _ _ := PUnit.unit
  LM _ _ := PUnit.unit
  LY _ _ := PUnit.unit
  MY _ _ := PUnit.unit
  YY _ _ := PUnit.unit
  LL_skew _ _ := rfl
  YY_skew _ _ := rfl
  jacobi_LLL _ _ _ := rfl; jacobi_LLM _ _ _ := rfl; jacobi_LLY _ _ _ := rfl
  jacobi_LMY _ _ _ := rfl; jacobi_LYY _ _ _ := rfl; jacobi_YYY _ _ _ := rfl

/-- The unextended original deformative Schrödinger-Witt algebra `L_{λ,μ}` over `K`. -/
abbrev DeformativeSW (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :=
  DeformativeExt (cocycleSW K lam mu)

/-- Scaled `ℤ`-grading on `DeformativeSW K lam mu`. -/
abbrev swDeformativeGrading (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    ℤ → Submodule K (DeformativeSW K lam mu) :=
  intGrading (cocycleSW K lam mu) (punitGrading K ℤ)

/-- `GradedLieAlgebra` instance for `swDeformativeGrading`. -/
noncomputable instance instGradedLieAlgebraSWDeformative (K : Type*) [CommRing K] [Algebra ℚ K]
    (lam mu : K) : GradedLieAlgebra (swDeformativeGrading K lam mu) :=
  intGradedLieAlgebra (cocycleSW K lam mu) (punitGrading K ℤ)
    (fun _ _ ↦ Submodule.zero_mem _) (fun _ _ ↦ Submodule.zero_mem _)
    (fun _ _ ↦ Submodule.zero_mem _) (fun _ _ ↦ Submodule.zero_mem _)
    (fun _ _ ↦ Submodule.zero_mem _)

/-- `ZMod 2`-parity grading on `DeformativeSW K lam mu`. -/
abbrev swDeformativeParityGrading (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    ZMod 2 → Submodule K (DeformativeSW K lam mu) :=
  extParityGrading (cocycleSW K lam mu) (punitGrading K (ZMod 2))

/-- `GradedLieAlgebra` instance for `swDeformativeParityGrading`. -/
noncomputable instance instGradedLieAlgebraSWDeformativeParity (K : Type*) [CommRing K]
    [Algebra ℚ K] (lam mu : K) : GradedLieAlgebra (swDeformativeParityGrading K lam mu) :=
  extParityGradedLieAlgebra (cocycleSW K lam mu) (punitGrading K (ZMod 2))
    (fun _ _ ↦ Submodule.zero_mem _) (fun _ _ ↦ Submodule.zero_mem _)
    (fun _ _ ↦ Submodule.zero_mem _) (fun _ _ ↦ Submodule.zero_mem _)
    (fun _ _ ↦ Submodule.zero_mem _)

/-- `DeformativeSW K lam mu` is finitely generated as a `K`-Lie algebra. -/
theorem exists_finset_lieSpan_eq_top_SW (K : Type*) [Field K] [CharZero K] (lam mu : K) :
    ∃ S : Finset (DeformativeSW K lam mu),
      LieSubalgebra.lieSpan K (DeformativeSW K lam mu) (S : Set (DeformativeSW K lam mu)) = ⊤ :=
  exists_finset_lieSpan_eq_top (cocycleSW K lam mu) ∅ (by ext x; simp)

/-- `DeformativeSW K lam mu` is non-abelian over any nontrivial `ℚ`-algebra `K`. -/
theorem deformativeSW_nonabelian (K : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K]
    (lam mu : K) : ∃ x y : DeformativeSW K lam mu, ⁅x, y⁆ ≠ 0 :=
  df_nonabelian (cocycleSW K lam mu)

end FamilySW

/-! ### 2. Type-1 Central Extension `\widetilde{L_{λ,μ}}^1` (`DeformativeSV1`) -/

section FamilySV1

/-- 2-cocycle defining `\widetilde{L_{λ,μ}}^1` (`DeformativeSV1 K lam mu`). -/
noncomputable def cocycleSV1 (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    DeformativeCocycle K lam mu K where
  LL m n := if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0
  LM _ _ := 0
  LY _ _ := 0
  MY _ _ := 0
  YY _ _ := 0
  LL_skew m n := virCoeff_skew K m n
  YY_skew _ _ := neg_zero.symm
  jacobi_LLL k m n := by simpa using virLL_jacobi (K := K) (1 : K) k m n
  jacobi_LLM _ _ _ := by simp
  jacobi_LLY _ _ _ := by simp
  jacobi_LMY _ _ _ := by simp
  jacobi_LYY _ _ _ := by simp
  jacobi_YYY _ _ _ := by simp

@[simp, grind =] theorem cocycleSV1_LL (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K)
    (m n : ℤ) :
    (cocycleSV1 K lam mu).LL m n =
      if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0 := by rfl
@[simp, grind =] theorem cocycleSV1_LM (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K)
    (m n : ℤ) : (cocycleSV1 K lam mu).LM m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV1_LY (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K)
    (m n : ℤ) : (cocycleSV1 K lam mu).LY m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV1_MY (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K)
    (m n : ℤ) : (cocycleSV1 K lam mu).MY m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV1_YY (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K)
    (m n : ℤ) : (cocycleSV1 K lam mu).YY m n = 0 := by rfl

/-- The type-1 central extension `\widetilde{L_{λ,μ}}^1` over `K`. -/
abbrev DeformativeSV1 (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :=
  DeformativeExt (cocycleSV1 K lam mu)

/-- Canonical central generator `C_L` of `DeformativeSV1 K lam mu`. -/
noncomputable def sv1CL (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    DeformativeSV1 K lam mu :=
  dfCentral (cocycleSV1 K lam mu) 1

theorem sv1CL_def (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    sv1CL K lam mu = dfCentral (cocycleSV1 K lam mu) 1 := by rfl
@[simp, grind =] theorem sv1CL_modeL (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    (sv1CL K lam mu).modeL = 0 := by rw [sv1CL_def]; simp
@[simp, grind =] theorem sv1CL_modeM (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    (sv1CL K lam mu).modeM = 0 := by rw [sv1CL_def]; simp
@[simp, grind =] theorem sv1CL_modeY (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    (sv1CL K lam mu).modeY = 0 := by rw [sv1CL_def]; simp
@[simp, grind =] theorem sv1CL_central (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    (sv1CL K lam mu).central = 1 := by rw [sv1CL_def]; simp
@[simp, grind =] theorem lie_sv1CL_left (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K)
    (x : DeformativeSV1 K lam mu) : ⁅sv1CL K lam mu, x⁆ = 0 := by
  rw [sv1CL_def]; exact df_lie_central_left (1 : K) x
@[simp, grind =] theorem lie_sv1CL_right (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K)
    (x : DeformativeSV1 K lam mu) : ⁅x, sv1CL K lam mu⁆ = 0 := by
  rw [sv1CL_def]; exact df_lie_central_right x (1 : K)

/-- Virasoro subalgebra of `DeformativeSV1 K lam mu`. -/
noncomputable def sv1VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    LieSubalgebra K (DeformativeSV1 K lam mu) :=
  virSubalgebra (cocycleSV1 K lam mu) (1 : K) fun m n ↦ by simp

theorem sv1VirSubalgebra_def (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    sv1VirSubalgebra K lam mu =
      virSubalgebra (cocycleSV1 K lam mu) (1 : K) fun m n ↦ by simp := by rfl

@[simp, grind =] theorem mem_sv1VirSubalgebra_iff (K : Type*) [CommRing K] [Algebra ℚ K]
    (lam mu : K) {x : DeformativeSV1 K lam mu} :
    x ∈ sv1VirSubalgebra K lam mu ↔ x.modeM = 0 ∧ x.modeY = 0 := by
  rw [sv1VirSubalgebra_def, mem_virSubalgebra_iff]
  refine ⟨fun ⟨hM, hY, _⟩ ↦ ⟨hM, hY⟩, fun ⟨hM, hY⟩ ↦ ⟨hM, hY, ?_⟩⟩
  exact Submodule.mem_span_singleton.mpr ⟨x.central, by simp⟩

theorem dfL_mem_sv1VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) (n : ℤ) :
    dfL (cocycleSV1 K lam mu) n ∈ sv1VirSubalgebra K lam mu := by simp

theorem sv1CL_mem_sv1VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    sv1CL K lam mu ∈ sv1VirSubalgebra K lam mu := by simp

/-- Lie isomorphism from `sv1VirSubalgebra K lam mu` to `LieAlgebra.Virasoro K`. -/
noncomputable def sv1VirSubalgebraEquiv (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    sv1VirSubalgebra K lam mu ≃ₗ⁅K⁆ LieAlgebra.Virasoro K :=
  virSubalgebraEquiv (cocycleSV1 K lam mu) (1 : K) scalar_ne_zero_of_one_smul
    fun m n ↦ by simp

@[simp, grind =] theorem sv1VirSubalgebraEquiv_dfL (K : Type*) [CommRing K] [Algebra ℚ K]
    (lam mu : K) (n : ℤ) :
    sv1VirSubalgebraEquiv K lam mu
        ⟨dfL (cocycleSV1 K lam mu) n, dfL_mem_sv1VirSubalgebra K lam mu n⟩ =
      LieAlgebra.Virasoro.d K n := by
  exact virSubalgebraEquiv_dfL _ _ _ _ n

@[simp, grind =] theorem sv1VirSubalgebraEquiv_CL (K : Type*) [CommRing K] [Algebra ℚ K]
    (lam mu : K) :
    sv1VirSubalgebraEquiv K lam mu ⟨sv1CL K lam mu, sv1CL_mem_sv1VirSubalgebra K lam mu⟩ =
      LieAlgebra.Virasoro.c K :=
  virSubalgebraEquiv_cL _ _ _ _

@[simp, grind =] theorem sv1VirSubalgebraEquiv_symm_d (K : Type*) [CommRing K] [Algebra ℚ K]
    (lam mu : K) (n : ℤ) :
    ((sv1VirSubalgebraEquiv K lam mu).symm (LieAlgebra.Virasoro.d K n) : DeformativeSV1 K lam mu) =
      dfL (cocycleSV1 K lam mu) n := by
  rw [← sv1VirSubalgebraEquiv_dfL K lam mu n, LieEquiv.symm_apply_apply]

@[simp, grind =] theorem sv1VirSubalgebraEquiv_symm_c (K : Type*) [CommRing K] [Algebra ℚ K]
    (lam mu : K) :
    ((sv1VirSubalgebraEquiv K lam mu).symm (LieAlgebra.Virasoro.c K) : DeformativeSV1 K lam mu) =
      sv1CL K lam mu := by
  rw [← sv1VirSubalgebraEquiv_CL K lam mu, LieEquiv.symm_apply_apply]

/-- Scaled `ℤ`-grading on `DeformativeSV1 K lam mu`. -/
noncomputable abbrev sv1Grading (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    ℤ → Submodule K (DeformativeSV1 K lam mu) :=
  intGrading (cocycleSV1 K lam mu) (scalarGrading K (0 : ℤ))

/-- `GradedLieAlgebra` instance for `sv1Grading`. -/
noncomputable instance instGradedLieAlgebraSV1 (K : Type*) [CommRing K] [Algebra ℚ K]
    (lam mu : K) : GradedLieAlgebra (sv1Grading K lam mu) :=
  intGradedLieAlgebra (cocycleSV1 K lam mu) (scalarGrading K (0 : ℤ))
    (fun m n ↦ by
      rw [cocycleSV1_LL]; split_ifs with h
      · rw [show 2 * m + 2 * n = 0 by omega, scalarGrading_self]; trivial
      · exact Submodule.zero_mem _)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- `ZMod 2`-parity grading on `DeformativeSV1 K lam mu`. -/
noncomputable abbrev sv1ParityGrading (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K) :
    ZMod 2 → Submodule K (DeformativeSV1 K lam mu) :=
  extParityGrading (cocycleSV1 K lam mu) (scalarGrading K (0 : ZMod 2))

/-- `GradedLieAlgebra` instance for `sv1ParityGrading`. -/
noncomputable instance instGradedLieAlgebraSV1Parity (K : Type*) [CommRing K] [Algebra ℚ K]
    (lam mu : K) : GradedLieAlgebra (sv1ParityGrading K lam mu) :=
  extParityGradedLieAlgebra (cocycleSV1 K lam mu) (scalarGrading K (0 : ZMod 2))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- `DeformativeSV1 K lam mu` is finitely generated as a `K`-Lie algebra. -/
theorem exists_finset_lieSpan_eq_top_SV1 (K : Type*) [Field K] [CharZero K] (lam mu : K) :
    ∃ S : Finset (DeformativeSV1 K lam mu),
      LieSubalgebra.lieSpan K (DeformativeSV1 K lam mu) (S : Set (DeformativeSV1 K lam mu)) = ⊤ :=
  exists_finset_lieSpan_eq_top (cocycleSV1 K lam mu) {1}
    (by ext r; simp)

/-- `DeformativeSV1 K lam mu` is non-abelian over any nontrivial `ℚ`-algebra `K`. -/
theorem deformativeSV1_nonabelian (K : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K]
    (lam mu : K) : ∃ x y : DeformativeSV1 K lam mu, ⁅x, y⁆ ≠ 0 :=
  df_nonabelian (cocycleSV1 K lam mu)

end FamilySV1

/-! ### 3. Type-2 Central Extension `\widetilde{L_{-3,μ}}^2` (`DeformativeSV2`) -/

section FamilySV2

/-- 2-cocycle defining `\widetilde{L_{-3,μ}}^2` (`DeformativeSV2 K mu`). -/
noncomputable def cocycleSV2 (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeCocycle K (-3) mu (K × K) where
  LL m n := (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0)
  LM _ _ := 0
  LY m n := (0, if (m : K) + n + mu + dfHalf K = 0 then 1 else 0)
  MY _ _ := 0
  YY _ _ := 0
  LL_skew m n := Prod.ext (virCoeff_skew K m n) neg_zero.symm
  YY_skew _ _ := neg_zero.symm
  jacobi_LLL k m n := by
    have h1 := virLL_jacobi (K := K) (1 : K) k m n
    simp only [smul_eq_mul, mul_one] at h1
    exact Prod.ext (by simpa using h1) (by simp)
  jacobi_LLM _ _ _ := by simp
  jacobi_LLY k m n := by
    change ((n : K) + dfHalf K - (-3 + 1) * dfHalf K * m + mu) •
        (0, if (k : K) + (m + n : ℤ) + mu + dfHalf K = 0 then (1 : K) else 0) =
      ((m - k : ℤ) : K) • (0, if (k + m : ℤ) + n + mu + dfHalf K = 0 then (1 : K) else 0) +
        ((n : K) + dfHalf K - (-3 + 1) * dfHalf K * k + mu) •
          (0, if (m : K) + (k + n : ℤ) + mu + dfHalf K = 0 then (1 : K) else 0)
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Int.cast_add]
    have h2 : (2 : K) * dfHalf K = 1 := two_mul_dfHalf
    by_cases h : (k : K) + m + n + mu + dfHalf K = 0
    · have h1 : (k : K) + (m + n) + mu + dfHalf K = 0 := by linear_combination h
      have h2' : (k : K) + m + n + mu + dfHalf K = 0 := h
      have h3 : (m : K) + (k + n) + mu + dfHalf K = 0 := by linear_combination h
      simp only [h1, h2', h3, ↓reduceIte, mul_one]
      push_cast
      linear_combination ((m : K) - k) * h2
    · have h1 : (k : K) + (m + n) + mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      have h3 : (m : K) + (k + n) + mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h1, h, h3]
  jacobi_LMY _ _ _ := by simp
  jacobi_LYY _ _ _ := by simp
  jacobi_YYY _ _ _ := by simp

@[simp, grind =] theorem cocycleSV2_LL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV2 K mu).LL m n =
      (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0) := by rfl
@[simp, grind =] theorem cocycleSV2_LM (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) : (cocycleSV2 K mu).LM m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV2_LY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV2 K mu).LY m n =
      (0, if (m : K) + n + mu + algebraMap ℚ K (2⁻¹) = 0 then 1 else 0) := by rfl
@[simp, grind =] theorem cocycleSV2_MY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) : (cocycleSV2 K mu).MY m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV2_YY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) : (cocycleSV2 K mu).YY m n = 0 := by rfl

/-- The type-2 central extension `\widetilde{L_{-3,μ}}^2` over `K`. -/
abbrev DeformativeSV2 (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :=
  DeformativeExt (cocycleSV2 K mu)

/-- Central generator `C_L` of `DeformativeSV2 K mu`. -/
noncomputable def sv2CL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV2 K mu := dfCentral (cocycleSV2 K mu) (1, 0)

theorem sv2CL_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv2CL K mu = dfCentral (cocycleSV2 K mu) (1, 0) := by rfl
@[simp, grind =] theorem sv2CL_modeL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : (sv2CL K mu).modeL = 0 := by rw [sv2CL_def]; simp
@[simp, grind =] theorem sv2CL_modeM (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : (sv2CL K mu).modeM = 0 := by rw [sv2CL_def]; simp
@[simp, grind =] theorem sv2CL_modeY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : (sv2CL K mu).modeY = 0 := by rw [sv2CL_def]; simp
@[simp, grind =] theorem sv2CL_central (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : (sv2CL K mu).central = (1, 0) := by rw [sv2CL_def]; simp

/-- Central generator `C_{LY}` of `DeformativeSV2 K mu`. -/
noncomputable def sv2CLY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV2 K mu := dfCentral (cocycleSV2 K mu) (0, 1)

theorem sv2CLY_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv2CLY K mu = dfCentral (cocycleSV2 K mu) (0, 1) := by rfl
@[simp, grind =] theorem sv2CLY_modeL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : (sv2CLY K mu).modeL = 0 := by rw [sv2CLY_def]; simp
@[simp, grind =] theorem sv2CLY_modeM (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : (sv2CLY K mu).modeM = 0 := by rw [sv2CLY_def]; simp
@[simp, grind =] theorem sv2CLY_modeY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : (sv2CLY K mu).modeY = 0 := by rw [sv2CLY_def]; simp
@[simp, grind =] theorem sv2CLY_central (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : (sv2CLY K mu).central = (0, 1) := by rw [sv2CLY_def]; simp

/-- Virasoro subalgebra of `DeformativeSV2 K mu`. -/
noncomputable def sv2VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : LieSubalgebra K (DeformativeSV2 K mu) :=
  virSubalgebra (cocycleSV2 K mu) (1, 0) fun m n ↦ by
    simp only [cocycleSV2_LL, Prod.smul_mk, smul_eq_mul, mul_one]
    split_ifs <;> simp

theorem sv2VirSubalgebra_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv2VirSubalgebra K mu = virSubalgebra (cocycleSV2 K mu) (1, 0) fun m n ↦ by
      simp only [cocycleSV2_LL, Prod.smul_mk, smul_eq_mul, mul_one]
      split_ifs <;> simp := by rfl

@[simp, grind =] theorem mem_sv2VirSubalgebra_iff (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) {x : DeformativeSV2 K mu} :
    x ∈ sv2VirSubalgebra K mu ↔ x.modeM = 0 ∧ x.modeY = 0 ∧ x.central.2 = 0 := by
  rw [sv2VirSubalgebra_def, mem_virSubalgebra_iff]
  refine ⟨fun ⟨hM, hY, hc⟩ ↦ ⟨hM, hY, ?_⟩, fun ⟨hM, hY, hc⟩ ↦ ⟨hM, hY, ?_⟩⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hc
    have h2 := congrArg Prod.snd hr; simpa using h2.symm
  · exact Submodule.mem_span_singleton.mpr ⟨x.central.1, Prod.ext (by simp) (by simp [hc])⟩

theorem dfL_mem_sv2VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K)
    (n : ℤ) : dfL (cocycleSV2 K mu) n ∈ sv2VirSubalgebra K mu := by simp

theorem sv2CL_mem_sv2VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : sv2CL K mu ∈ sv2VirSubalgebra K mu := by simp

/-- Lie isomorphism from `sv2VirSubalgebra K mu` to `LieAlgebra.Virasoro K`. -/
noncomputable def sv2VirSubalgebraEquiv (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : sv2VirSubalgebra K mu ≃ₗ⁅K⁆ LieAlgebra.Virasoro K :=
  virSubalgebraEquiv (cocycleSV2 K mu) (1, 0)
    (fun r h ↦ by simpa using congrArg Prod.fst h)
    fun m n ↦ by
      simp only [cocycleSV2_LL, Prod.smul_mk, smul_eq_mul, mul_one]
      split_ifs <;> simp

@[simp, grind =] theorem sv2VirSubalgebraEquiv_dfL (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) (n : ℤ) :
    sv2VirSubalgebraEquiv K mu
        ⟨dfL (cocycleSV2 K mu) n, dfL_mem_sv2VirSubalgebra K mu n⟩ =
      LieAlgebra.Virasoro.d K n := by
  exact virSubalgebraEquiv_dfL _ _ _ _ n

@[simp, grind =] theorem sv2VirSubalgebraEquiv_CL (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) :
    sv2VirSubalgebraEquiv K mu ⟨sv2CL K mu, sv2CL_mem_sv2VirSubalgebra K mu⟩ =
      LieAlgebra.Virasoro.c K :=
  virSubalgebraEquiv_cL _ _ _ _

@[simp, grind =] theorem sv2VirSubalgebraEquiv_symm_d (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) (n : ℤ) :
    ((sv2VirSubalgebraEquiv K mu).symm (LieAlgebra.Virasoro.d K n) : DeformativeSV2 K mu) =
      dfL (cocycleSV2 K mu) n := by
  rw [← sv2VirSubalgebraEquiv_dfL K mu n, LieEquiv.symm_apply_apply]

@[simp, grind =] theorem sv2VirSubalgebraEquiv_symm_c (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) :
    ((sv2VirSubalgebraEquiv K mu).symm (LieAlgebra.Virasoro.c K) : DeformativeSV2 K mu) =
      sv2CL K mu := by
  rw [← sv2VirSubalgebraEquiv_CL K mu, LieEquiv.symm_apply_apply]

/-- Central-module `ℤ`-grading for `DeformativeSV2 K mu`. -/
noncomputable abbrev sv2CentralGrading (K : Type*) [CommRing K] [Algebra ℚ K] (mu : K) :
    ℤ → Submodule K (K × K) :=
  prodGrading (scalarGrading K (0 : ℤ))
    (scalarGrading K (1 - 2 * intDegOffset (mu + algebraMap ℚ K (2⁻¹))))

/-- Definitional unfolding of `sv2CentralGrading`. -/
theorem sv2CentralGrading_def (K : Type*) [CommRing K] [Algebra ℚ K] (mu : K) :
    sv2CentralGrading K mu = prodGrading (scalarGrading K (0 : ℤ))
      (scalarGrading K (1 - 2 * intDegOffset (mu + algebraMap ℚ K (2⁻¹)))) := rfl

/-- Scaled `ℤ`-grading on `DeformativeSV2 K mu`. -/
noncomputable abbrev sv2Grading (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    ℤ → Submodule K (DeformativeSV2 K mu) :=
  intGrading (cocycleSV2 K mu) (sv2CentralGrading K mu)

/-- `GradedLieAlgebra` instance for `sv2Grading`. -/
noncomputable instance instGradedLieAlgebraSV2 (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (mu : K) : GradedLieAlgebra (sv2Grading K mu) :=
  intGradedLieAlgebra (cocycleSV2 K mu) (sv2CentralGrading K mu)
    (fun m n ↦ by
      rw [cocycleSV2_LL, mem_prodGrading_iff]; split_ifs with h
      · exact ⟨by rw [show 2 * m + 2 * n = 0 by omega, scalarGrading_self]; trivial,
          Submodule.zero_mem _⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    (fun _ _ ↦ by simp)
    (fun m n ↦ by
      rw [cocycleSV2_LY, mem_prodGrading_iff]; split_ifs with h
      · have hmu : mu + algebraMap ℚ K (2⁻¹) = ((-(m + n) : ℤ) : K) := by
          push_cast; linear_combination h
        rw [intDegOffset_eq hmu, show 1 - 2 * -(m + n) = 2 * m + (2 * n + 1) by omega]
        exact ⟨Submodule.zero_mem _, by rw [scalarGrading_self]; trivial⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Central-module `ZMod 2`-parity grading for `DeformativeSV2 K mu`. -/
abbrev sv2ParityCentralGrading (K : Type*) [CommRing K] : ZMod 2 → Submodule K (K × K) :=
  prodGrading (scalarGrading K (0 : ZMod 2)) (scalarGrading K (1 : ZMod 2))

/-- `ZMod 2`-parity grading on `DeformativeSV2 K mu`. -/
noncomputable abbrev sv2ParityGrading (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : ZMod 2 → Submodule K (DeformativeSV2 K mu) :=
  extParityGrading (cocycleSV2 K mu) (sv2ParityCentralGrading K)

/-- `GradedLieAlgebra` instance for `sv2ParityGrading`. -/
noncomputable instance instGradedLieAlgebraSV2Parity (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) : GradedLieAlgebra (sv2ParityGrading K mu) :=
  extParityGradedLieAlgebra (cocycleSV2 K mu) (sv2ParityCentralGrading K)
    (fun _ _ ↦ by rw [cocycleSV2_LL, mem_prodGrading_iff]; simp)
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by rw [cocycleSV2_LY, mem_prodGrading_iff]; simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- `DeformativeSV2 K mu` is finitely generated as a `K`-Lie algebra. -/
theorem exists_finset_lieSpan_eq_top_SV2 (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (mu : K) : ∃ S : Finset (DeformativeSV2 K mu),
      LieSubalgebra.lieSpan K (DeformativeSV2 K mu) (S : Set (DeformativeSV2 K mu)) = ⊤ := by
  refine exists_finset_lieSpan_eq_top (cocycleSV2 K mu) {(1, 0), (0, 1)} ?_
  rw [eq_top_iff]; rintro ⟨a, b⟩ _
  rw [show (a, b) = a • (1, 0) + b • (0, 1) by ext <;> simp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- `DeformativeSV2 K mu` is non-abelian over any nontrivial `ℚ`-algebra `K`. -/
theorem deformativeSV2_nonabelian (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    [Nontrivial K] (mu : K) : ∃ x y : DeformativeSV2 K mu, ⁅x, y⁆ ≠ 0 :=
  df_nonabelian (cocycleSV2 K mu)

end FamilySV2

/-! ### 4. Type-3 Central Extension `\widetilde{L_{-1,μ}}^3` (`DeformativeSV3`) -/

section FamilySV3

/-- 2-cocycle defining `\widetilde{L_{-1,μ}}^3` (`DeformativeSV3 K mu`). -/
noncomputable def cocycleSV3 (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeCocycle K (-1) mu (K × K × K) where
  LL m n :=
    (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0, 0)
  LM _ _ := 0
  LY m n :=
    (0, if (m : K) + n + mu + dfHalf K = 0 then (m : K) * (m - 1) * dfHalf K else 0, 0)
  MY m n := (0, 0, if (m : K) + n + 3 * mu + dfHalf K = 0 then 1 else 0)
  YY _ _ := 0
  LL_skew m n := Prod.ext (virCoeff_skew K m n) (Prod.ext neg_zero.symm neg_zero.symm)
  YY_skew _ _ := neg_zero.symm
  jacobi_LLL k m n := by
    have h1 := virLL_jacobi (K := K) (1 : K) k m n
    simp only [smul_eq_mul, mul_one] at h1
    exact Prod.ext (by simpa using h1) (Prod.ext (by simp) (by simp))
  jacobi_LLM _ _ _ := by simp
  jacobi_LLY k m n := by
    change ((n : K) + dfHalf K - (-1 + 1) * dfHalf K * m + mu) •
        (0, if (k : K) + (m + n : ℤ) + mu + dfHalf K = 0 then
          (k : K) * (k - 1) * dfHalf K else 0, 0) =
      ((m - k : ℤ) : K) • (0, if (k + m : ℤ) + n + mu + dfHalf K = 0 then
          ((k + m : ℤ) : K) * ((k + m : ℤ) - 1) * dfHalf K else 0, 0) +
        ((n : K) + dfHalf K - (-1 + 1) * dfHalf K * k + mu) •
          (0, if (m : K) + (k + n : ℤ) + mu + dfHalf K = 0 then
            (m : K) * (m - 1) * dfHalf K else 0, 0)
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      Int.cast_add]
    by_cases h : (k : K) + m + n + mu + dfHalf K = 0
    · have h1 : (k : K) + (m + n) + mu + dfHalf K = 0 := by linear_combination h
      have h3 : (m : K) + (k + n) + mu + dfHalf K = 0 := by linear_combination h
      simp only [h1, h, h3, ↓reduceIte]
      have hn : (n : K) + mu + dfHalf K = -(k : K) - m := by linear_combination h
      push_cast
      linear_combination ((k : K) * (k - 1) * dfHalf K - m * (m - 1) * dfHalf K) * hn
    · have h1 : (k : K) + (m + n) + mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      have h3 : (m : K) + (k + n) + mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h1, h, h3]
  jacobi_LMY k m n := by
    change ((m : K) - (-1 : K) * k + 2 * mu) •
        (0, 0, if (k + m : ℤ) + n + 3 * mu + dfHalf K = 0 then (1 : K) else 0) +
      ((n : K) + dfHalf K - (-1 + 1) * dfHalf K * k + mu) •
        (0, 0, if (m : K) + (k + n : ℤ) + 3 * mu + dfHalf K = 0 then (1 : K) else 0) = 0
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, Int.cast_add]
    by_cases h : (k : K) + m + n + 3 * mu + dfHalf K = 0
    · have h3 : (m : K) + (k + n) + 3 * mu + dfHalf K = 0 := by linear_combination h
      simp only [h, h3, ↓reduceIte, mul_one]
      linear_combination h
    · have h3 : (m : K) + (k + n) + 3 * mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h, h3]
  jacobi_LYY _ _ _ := by simp
  jacobi_YYY k m n := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, Int.cast_add, Int.cast_one]
    by_cases h : (k : K) + m + n + 1 + 3 * mu + dfHalf K = 0
    · have h1 : (m : K) + n + 1 + k + 3 * mu + dfHalf K = 0 := by linear_combination h
      have h2 : (n : K) + k + 1 + m + 3 * mu + dfHalf K = 0 := by linear_combination h
      have h3 : (k : K) + m + 1 + n + 3 * mu + dfHalf K = 0 := by linear_combination h
      simp only [h1, h2, h3, ↓reduceIte, mul_one]
      push_cast; ring
    · have h1 : (m : K) + n + 1 + k + 3 * mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      have h2 : (n : K) + k + 1 + m + 3 * mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      have h3 : (k : K) + m + 1 + n + 3 * mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h1, h2, h3]

@[simp, grind =] theorem cocycleSV3_LL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV3 K mu).LL m n =
      (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0, 0) := by
  rfl
@[simp, grind =] theorem cocycleSV3_LM (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) : (cocycleSV3 K mu).LM m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV3_LY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV3 K mu).LY m n =
      (0, if (m : K) + n + mu + algebraMap ℚ K (2⁻¹) = 0 then
        (m : K) * (m - 1) * algebraMap ℚ K (2⁻¹) else 0, 0) := by rfl
@[simp, grind =] theorem cocycleSV3_MY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV3 K mu).MY m n =
      (0, 0, if (m : K) + n + 3 * mu + algebraMap ℚ K (2⁻¹) = 0 then 1 else 0) := by rfl
@[simp, grind =] theorem cocycleSV3_YY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) : (cocycleSV3 K mu).YY m n = 0 := by rfl

/-- The type-3 central extension `\widetilde{L_{-1,μ}}^3` over `K`. -/
abbrev DeformativeSV3 (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :=
  DeformativeExt (cocycleSV3 K mu)

/-- Central generator `C_L` of `DeformativeSV3 K mu`. -/
noncomputable def sv3CL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV3 K mu := dfCentral (cocycleSV3 K mu) (1, 0, 0)

theorem sv3CL_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv3CL K mu = dfCentral (cocycleSV3 K mu) (1, 0, 0) := by rfl

/-- Central generator `C_{LY}` of `DeformativeSV3 K mu`. -/
noncomputable def sv3CLY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV3 K mu := dfCentral (cocycleSV3 K mu) (0, 1, 0)

theorem sv3CLY_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv3CLY K mu = dfCentral (cocycleSV3 K mu) (0, 1, 0) := by rfl

/-- Central generator `C_{MY}` of `DeformativeSV3 K mu`. -/
noncomputable def sv3CMY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV3 K mu := dfCentral (cocycleSV3 K mu) (0, 0, 1)

theorem sv3CMY_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv3CMY K mu = dfCentral (cocycleSV3 K mu) (0, 0, 1) := by rfl

/-- Virasoro subalgebra of `DeformativeSV3 K mu`. -/
noncomputable def sv3VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : LieSubalgebra K (DeformativeSV3 K mu) :=
  virSubalgebra (cocycleSV3 K mu) (1, 0, 0) fun m n ↦ by
    simp only [cocycleSV3_LL, Prod.smul_mk, smul_eq_mul, mul_one]
    split_ifs <;> simp

theorem sv3VirSubalgebra_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv3VirSubalgebra K mu = virSubalgebra (cocycleSV3 K mu) (1, 0, 0) fun m n ↦ by
      simp only [cocycleSV3_LL, Prod.smul_mk, smul_eq_mul, mul_one]
      split_ifs <;> simp := by rfl

@[simp, grind =] theorem mem_sv3VirSubalgebra_iff (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) {x : DeformativeSV3 K mu} :
    x ∈ sv3VirSubalgebra K mu ↔
      x.modeM = 0 ∧ x.modeY = 0 ∧ x.central.2.1 = 0 ∧ x.central.2.2 = 0 := by
  rw [sv3VirSubalgebra_def, mem_virSubalgebra_iff]
  refine ⟨fun ⟨hM, hY, hc⟩ ↦ ⟨hM, hY, ?_⟩, fun ⟨hM, hY, hc1, hc2⟩ ↦ ⟨hM, hY, ?_⟩⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hc
    exact ⟨by simpa using (congrArg (fun p : K × K × K ↦ p.2.1) hr).symm,
      by simpa using (congrArg (fun p : K × K × K ↦ p.2.2) hr).symm⟩
  · exact Submodule.mem_span_singleton.mpr
      ⟨x.central.1, Prod.ext (by simp) (Prod.ext (by simp [hc1]) (by simp [hc2]))⟩

theorem dfL_mem_sv3VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K)
    (n : ℤ) : dfL (cocycleSV3 K mu) n ∈ sv3VirSubalgebra K mu := by simp

theorem sv3CL_mem_sv3VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : sv3CL K mu ∈ sv3VirSubalgebra K mu := by simp [sv3CL_def]

/-- Lie isomorphism from `sv3VirSubalgebra K mu` to `LieAlgebra.Virasoro K`. -/
noncomputable def sv3VirSubalgebraEquiv (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : sv3VirSubalgebra K mu ≃ₗ⁅K⁆ LieAlgebra.Virasoro K :=
  virSubalgebraEquiv (cocycleSV3 K mu) (1, 0, 0)
    (fun r h ↦ by simpa using congrArg Prod.fst h)
    fun m n ↦ by
      simp only [cocycleSV3_LL, Prod.smul_mk, smul_eq_mul, mul_one]
      split_ifs <;> simp

@[simp, grind =] theorem sv3VirSubalgebraEquiv_dfL (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) (n : ℤ) :
    sv3VirSubalgebraEquiv K mu
        ⟨dfL (cocycleSV3 K mu) n, dfL_mem_sv3VirSubalgebra K mu n⟩ =
      LieAlgebra.Virasoro.d K n :=
  virSubalgebraEquiv_dfL _ _ _ _ n

@[simp, grind =] theorem sv3VirSubalgebraEquiv_CL (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) :
    sv3VirSubalgebraEquiv K mu ⟨sv3CL K mu, sv3CL_mem_sv3VirSubalgebra K mu⟩ =
      LieAlgebra.Virasoro.c K :=
  virSubalgebraEquiv_cL _ _ _ _

@[simp, grind =] theorem sv3VirSubalgebraEquiv_symm_d (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) (n : ℤ) :
    ((sv3VirSubalgebraEquiv K mu).symm (LieAlgebra.Virasoro.d K n) : DeformativeSV3 K mu) =
      dfL (cocycleSV3 K mu) n := by
  rw [← sv3VirSubalgebraEquiv_dfL K mu n, LieEquiv.symm_apply_apply]

@[simp, grind =] theorem sv3VirSubalgebraEquiv_symm_c (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) :
    ((sv3VirSubalgebraEquiv K mu).symm (LieAlgebra.Virasoro.c K) : DeformativeSV3 K mu) =
      sv3CL K mu := by
  rw [← sv3VirSubalgebraEquiv_CL K mu, LieEquiv.symm_apply_apply]

/-- Central-module `ℤ`-grading for `DeformativeSV3 K mu`. -/
noncomputable abbrev sv3CentralGrading (K : Type*) [CommRing K] [Algebra ℚ K] (mu : K) :
    ℤ → Submodule K (K × K × K) :=
  prodGrading (scalarGrading K (0 : ℤ))
    (prodGrading
      (scalarGrading K (1 - 2 * intDegOffset (mu + algebraMap ℚ K (2⁻¹))))
      (scalarGrading K (1 - 2 * intDegOffset (3 * mu + algebraMap ℚ K (2⁻¹)))))

/-- Definitional unfolding of `sv3CentralGrading`. -/
theorem sv3CentralGrading_def (K : Type*) [CommRing K] [Algebra ℚ K] (mu : K) :
    sv3CentralGrading K mu = prodGrading (scalarGrading K (0 : ℤ))
      (prodGrading
        (scalarGrading K (1 - 2 * intDegOffset (mu + algebraMap ℚ K (2⁻¹))))
        (scalarGrading K (1 - 2 * intDegOffset (3 * mu + algebraMap ℚ K (2⁻¹))))) := rfl

/-- Scaled `ℤ`-grading on `DeformativeSV3 K mu`. -/
noncomputable abbrev sv3Grading (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    ℤ → Submodule K (DeformativeSV3 K mu) :=
  intGrading (cocycleSV3 K mu) (sv3CentralGrading K mu)

/-- `GradedLieAlgebra` instance for `sv3Grading`. -/
noncomputable instance instGradedLieAlgebraSV3 (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (mu : K) : GradedLieAlgebra (sv3Grading K mu) :=
  intGradedLieAlgebra (cocycleSV3 K mu) (sv3CentralGrading K mu)
    (fun m n ↦ by
      rw [cocycleSV3_LL, mem_prodGrading_iff]; split_ifs with h
      · exact ⟨by rw [show 2 * m + 2 * n = 0 by omega, scalarGrading_self]; trivial,
          Submodule.zero_mem _⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    (fun _ _ ↦ by simp)
    (fun m n ↦ by
      rw [cocycleSV3_LY, mem_prodGrading_iff]; split_ifs with h
      · have hmu : mu + algebraMap ℚ K (2⁻¹) = ((-(m + n) : ℤ) : K) := by
          push_cast; linear_combination h
        rw [intDegOffset_eq hmu, show 1 - 2 * -(m + n) = 2 * m + (2 * n + 1) by omega]
        exact ⟨Submodule.zero_mem _,
          (by rw [mem_prodGrading_iff, scalarGrading_self]; exact ⟨trivial, Submodule.zero_mem _⟩)⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    (fun m n ↦ by
      rw [cocycleSV3_MY, mem_prodGrading_iff]; split_ifs with h
      · have hmu : 3 * mu + algebraMap ℚ K (2⁻¹) = ((-(m + n) : ℤ) : K) := by
          push_cast; linear_combination h
        rw [intDegOffset_eq hmu, show 1 - 2 * -(m + n) = 2 * m + (2 * n + 1) by omega]
        exact ⟨Submodule.zero_mem _,
          (by rw [mem_prodGrading_iff]; exact ⟨Submodule.zero_mem _,
            by rw [scalarGrading_self]; trivial⟩)⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    (fun _ _ ↦ by simp)

/-- Central-module `ZMod 2`-parity grading for `DeformativeSV3 K mu`. -/
abbrev sv3ParityCentralGrading (K : Type*) [CommRing K] :
    ZMod 2 → Submodule K (K × K × K) :=
  prodGrading (scalarGrading K (0 : ZMod 2))
    (prodGrading (scalarGrading K (1 : ZMod 2)) (scalarGrading K (1 : ZMod 2)))

/-- `ZMod 2`-parity grading on `DeformativeSV3 K mu`. -/
noncomputable abbrev sv3ParityGrading (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : ZMod 2 → Submodule K (DeformativeSV3 K mu) :=
  extParityGrading (cocycleSV3 K mu) (sv3ParityCentralGrading K)

/-- `GradedLieAlgebra` instance for `sv3ParityGrading`. -/
noncomputable instance instGradedLieAlgebraSV3Parity (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) : GradedLieAlgebra (sv3ParityGrading K mu) :=
  extParityGradedLieAlgebra (cocycleSV3 K mu) (sv3ParityCentralGrading K)
    (fun _ _ ↦ by rw [cocycleSV3_LL, mem_prodGrading_iff]; simp)
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by rw [cocycleSV3_LY, mem_prodGrading_iff, mem_prodGrading_iff]; simp)
    (fun _ _ ↦ by rw [cocycleSV3_MY, mem_prodGrading_iff, mem_prodGrading_iff]; simp)
    (fun _ _ ↦ by simp)

/-- `DeformativeSV3 K mu` is finitely generated as a `K`-Lie algebra. -/
theorem exists_finset_lieSpan_eq_top_SV3 (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (mu : K) : ∃ S : Finset (DeformativeSV3 K mu),
      LieSubalgebra.lieSpan K (DeformativeSV3 K mu) (S : Set (DeformativeSV3 K mu)) = ⊤ := by
  refine exists_finset_lieSpan_eq_top (cocycleSV3 K mu) {(1, 0, 0), (0, 1, 0), (0, 0, 1)} ?_
  rw [eq_top_iff]; rintro ⟨a, b, c⟩ _
  rw [show (a, b, c) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) by ext <;> simp]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- `DeformativeSV3 K mu` is non-abelian over any nontrivial `ℚ`-algebra `K`. -/
theorem deformativeSV3_nonabelian (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    [Nontrivial K] (mu : K) : ∃ x y : DeformativeSV3 K mu, ⁅x, y⁆ ≠ 0 :=
  df_nonabelian (cocycleSV3 K mu)

end FamilySV3

/-! ### 5. Repaired Type-4 Extension and Source Erratum 2 -/

section FamilySV4

private lemma cubic_jacobi_id {K : Type*} [CommRing K] (u v x y : K) (h : x + y + v = 0)
    (hu : u = x + y) :
    (v - y) * (-(x * (x ^ 2 - 1))) =
      (y - x) * (-(u * (u ^ 2 - 1))) + (v - x) * (-(y * (y ^ 2 - 1))) := by
  subst hu
  have hv : v = -x - y := by linear_combination h
  rw [hv]; ring

private lemma sv4_LYY_jacobi_id {K : Type*} [CommRing K] (k a b : K) (h : k + a + b = 0) :
    (b - a) * (-((k : K) * (k ^ 2 - 1))) =
      (a - k) * (-((k + a) * ((k + a) ^ 2 - 1))) + (b - k) * (-(a * (a ^ 2 - 1))) := by
  have hb : b = -k - a := by linear_combination h
  rw [hb]; ring

/-- Repaired 2-cocycle defining `\widetilde{L_{1,μ}}^4` (`DeformativeSV4 K mu`), correcting
`[Y_{m+1/2}, Y_{n+1/2}]` to `δ_{m+n+2μ+1,0}` and `-(m+μ+1/2)((m+μ+1/2)^2-1) C_M`. -/
noncomputable def cocycleSV4 (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeCocycle K 1 mu (K × K × K) where
  LL m n :=
    (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0, 0)
  LM m n :=
    (0, 0, if (m : K) + n + 2 * mu = 0 then -((m : K) * ((m : K) ^ 2 - 1)) else 0)
  LY m n :=
    (0, if (m : K) + n + mu + dfHalf K = 0 then -((m : K) * ((m : K) ^ 2 - 1)) else 0, 0)
  MY _ _ := 0
  YY m n :=
    (0, 0, if (m : K) + n + 2 * mu + 1 = 0 then
      -(((m : K) + mu + dfHalf K) * (((m : K) + mu + dfHalf K) ^ 2 - 1)) else 0)
  LL_skew m n := Prod.ext (virCoeff_skew K m n) (Prod.ext neg_zero.symm neg_zero.symm)
  YY_skew m n := by
    refine Prod.ext neg_zero.symm (Prod.ext neg_zero.symm ?_)
    have h2 : (2 : K) * dfHalf K = 1 := two_mul_dfHalf
    by_cases h : (m : K) + n + 2 * mu + 1 = 0
    · have hnm : (n : K) + m + 2 * mu + 1 = 0 := by linear_combination h
      simp only [h, hnm, ↓reduceIte, Prod.snd_neg]
      have hsum : ((m : K) + mu + dfHalf K) + ((n : K) + mu + dfHalf K) = 0 := by
        linear_combination h + h2
      have hneg : (n : K) + mu + dfHalf K = -((m : K) + mu + dfHalf K) := by
        linear_combination hsum
      rw [hneg]; ring
    · have hnm : (n : K) + m + 2 * mu + 1 ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h, hnm]
  jacobi_LLL k m n := by
    have h1 := virLL_jacobi (K := K) (1 : K) k m n
    simp only [smul_eq_mul, mul_one] at h1
    exact Prod.ext (by simpa using h1) (Prod.ext (by simp) (by simp))
  jacobi_LLM k m n := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Int.cast_add, Int.cast_sub, one_mul]
    by_cases h : (k : K) + m + n + 2 * mu = 0
    · have h1 : (k : K) + (m + n) + 2 * mu = 0 := by linear_combination h
      have h3 : (m : K) + (k + n) + 2 * mu = 0 := by linear_combination h
      simp only [h1, h, h3, ↓reduceIte]
      have hc := cubic_jacobi_id ((k : K) + m) ((n : K) + 2 * mu) (k : K) (m : K)
        (by linear_combination h) rfl
      linear_combination hc
    · have h1 : (k : K) + (m + n) + 2 * mu ≠ 0 := fun e ↦ h (by linear_combination e)
      have h3 : (m : K) + (k + n) + 2 * mu ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h1, h, h3]
  jacobi_LLY k m n := by
    change ((n : K) + dfHalf K - (1 + 1) * dfHalf K * m + mu) •
        (0, if (k : K) + (m + n : ℤ) + mu + dfHalf K = 0 then
          -((k : K) * ((k : K) ^ 2 - 1)) else 0, 0) =
      ((m - k : ℤ) : K) •
        (0, if (k + m : ℤ) + n + mu + dfHalf K = 0 then
          -(((k + m : ℤ) : K) * (((k + m : ℤ) : K) ^ 2 - 1)) else 0, 0) +
      ((n : K) + dfHalf K - (1 + 1) * dfHalf K * k + mu) •
        (0, if (m : K) + (k + n : ℤ) + mu + dfHalf K = 0 then
          -((m : K) * ((m : K) ^ 2 - 1)) else 0, 0)
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      Int.cast_add, Int.cast_sub]
    have h2 : (2 : K) * dfHalf K = 1 := two_mul_dfHalf
    have hc : (1 + 1 : K) * dfHalf K = 1 := by simpa only [one_add_one_eq_two] using h2
    rw [hc, one_mul, one_mul]
    by_cases h : (k : K) + m + n + mu + dfHalf K = 0
    · have h1 : (k : K) + (m + n) + mu + dfHalf K = 0 := by linear_combination h
      have h3 : (m : K) + (k + n) + mu + dfHalf K = 0 := by linear_combination h
      simp only [h1, h, h3, ↓reduceIte]
      have hid := cubic_jacobi_id ((k : K) + m) ((n : K) + mu + dfHalf K) (k : K) (m : K)
        (by linear_combination h) rfl
      linear_combination hid
    · have h1 : (k : K) + (m + n) + mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      have h3 : (m : K) + (k + n) + mu + dfHalf K ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h1, h, h3]
  jacobi_LMY _ _ _ := by simp
  jacobi_LYY k m n := by
    change ((n - m : ℤ) : K) •
        (0, 0, if (k : K) + (m + n + 1 : ℤ) + 2 * mu = 0 then
          -((k : K) * ((k : K) ^ 2 - 1)) else 0) =
      ((m : K) + dfHalf K - (1 + 1) * dfHalf K * k + mu) •
        (0, 0, if (k + m : ℤ) + n + 2 * mu + 1 = 0 then
          -((((k + m : ℤ) : K) + mu + dfHalf K) *
            ((((k + m : ℤ) : K) + mu + dfHalf K) ^ 2 - 1)) else 0) +
      ((n : K) + dfHalf K - (1 + 1) * dfHalf K * k + mu) •
        (0, 0, if (m : K) + (k + n : ℤ) + 2 * mu + 1 = 0 then
          -(((m : K) + mu + dfHalf K) * (((m : K) + mu + dfHalf K) ^ 2 - 1)) else 0)
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_one]
    have h2 : (2 : K) * dfHalf K = 1 := two_mul_dfHalf
    have hc : (1 + 1 : K) * dfHalf K = 1 := by simpa only [one_add_one_eq_two] using h2
    rw [hc, one_mul]
    by_cases h : (k : K) + m + n + 2 * mu + 1 = 0
    · have h1 : (k : K) + (m + n + 1) + 2 * mu = 0 := by linear_combination h
      have h2' : (k : K) + m + n + 2 * mu + 1 = 0 := h
      have h3 : (m : K) + (k + n) + 2 * mu + 1 = 0 := by linear_combination h
      simp only [h1, h2', h3, ↓reduceIte]
      have hsum : (k : K) + ((m : K) + mu + dfHalf K) + ((n : K) + mu + dfHalf K) = 0 := by
        linear_combination h + h2
      have hid := sv4_LYY_jacobi_id (k : K) ((m : K) + mu + dfHalf K) ((n : K) + mu + dfHalf K)
        hsum
      have hba : ((n : K) + mu + dfHalf K) - ((m : K) + mu + dfHalf K) = (n : K) - m := by ring
      have hka : (k : K) + ((m : K) + mu + dfHalf K) = (k : K) + m + mu + dfHalf K := by ring
      have hak : ((m : K) + mu + dfHalf K) - k = (m : K) + dfHalf K - k + mu := by ring
      have hbk : ((n : K) + mu + dfHalf K) - k = (n : K) + dfHalf K - k + mu := by ring
      rw [hba, hka, hak, hbk] at hid
      exact hid
    · have h1 : (k : K) + (m + n + 1) + 2 * mu ≠ 0 := fun e ↦ h (by linear_combination e)
      have h3 : (m : K) + (k + n) + 2 * mu + 1 ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h1, h, h3]
  jacobi_YYY _ _ _ := by simp

@[simp, grind =] theorem cocycleSV4_LL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV4 K mu).LL m n =
      (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0, 0) := by
  rfl
@[simp, grind =] theorem cocycleSV4_LM (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV4 K mu).LM m n =
      (0, 0, if (m : K) + n + 2 * mu = 0 then -((m : K) * ((m : K) ^ 2 - 1)) else 0) := by rfl
@[simp, grind =] theorem cocycleSV4_LY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV4 K mu).LY m n =
      (0, if (m : K) + n + mu + algebraMap ℚ K (2⁻¹) = 0 then
        -((m : K) * ((m : K) ^ 2 - 1)) else 0, 0) := by rfl
@[simp, grind =] theorem cocycleSV4_MY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) : (cocycleSV4 K mu).MY m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV4_YY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV4 K mu).YY m n =
      (0, 0, if (m : K) + n + 2 * mu + 1 = 0 then
        -(((m : K) + mu + algebraMap ℚ K (2⁻¹)) *
          (((m : K) + mu + algebraMap ℚ K (2⁻¹)) ^ 2 - 1)) else 0) := by rfl

/-- The repaired type-4 central extension `\widetilde{L_{1,μ}}^4` over `K`. -/
abbrev DeformativeSV4 (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :=
  DeformativeExt (cocycleSV4 K mu)

/-- Central generator `C_L` of `DeformativeSV4 K mu`. -/
noncomputable def sv4CL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV4 K mu := dfCentral (cocycleSV4 K mu) (1, 0, 0)

theorem sv4CL_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv4CL K mu = dfCentral (cocycleSV4 K mu) (1, 0, 0) := by rfl

/-- Central generator `C_{LY}` of `DeformativeSV4 K mu`. -/
noncomputable def sv4CLY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV4 K mu := dfCentral (cocycleSV4 K mu) (0, 1, 0)

theorem sv4CLY_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv4CLY K mu = dfCentral (cocycleSV4 K mu) (0, 1, 0) := by rfl

/-- Central generator `C_M` of `DeformativeSV4 K mu`. -/
noncomputable def sv4CM (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV4 K mu := dfCentral (cocycleSV4 K mu) (0, 0, 1)

theorem sv4CM_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv4CM K mu = dfCentral (cocycleSV4 K mu) (0, 0, 1) := by rfl

/-- Virasoro subalgebra of `DeformativeSV4 K mu`. -/
noncomputable def sv4VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : LieSubalgebra K (DeformativeSV4 K mu) :=
  virSubalgebra (cocycleSV4 K mu) (1, 0, 0) fun m n ↦ by
    simp only [cocycleSV4_LL, Prod.smul_mk, smul_eq_mul, mul_one]; split_ifs <;> simp

theorem sv4VirSubalgebra_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv4VirSubalgebra K mu = virSubalgebra (cocycleSV4 K mu) (1, 0, 0) fun m n ↦ by
      simp only [cocycleSV4_LL, Prod.smul_mk, smul_eq_mul, mul_one]; split_ifs <;> simp := by
  rfl

@[simp, grind =] theorem mem_sv4VirSubalgebra_iff (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) {x : DeformativeSV4 K mu} :
    x ∈ sv4VirSubalgebra K mu ↔
      x.modeM = 0 ∧ x.modeY = 0 ∧ x.central.2.1 = 0 ∧ x.central.2.2 = 0 := by
  rw [sv4VirSubalgebra_def, mem_virSubalgebra_iff]
  refine ⟨fun ⟨hM, hY, hc⟩ ↦ ⟨hM, hY, ?_⟩, fun ⟨hM, hY, hc1, hc2⟩ ↦ ⟨hM, hY, ?_⟩⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hc
    exact ⟨by simpa using (congrArg (fun p : K × K × K ↦ p.2.1) hr).symm,
      by simpa using (congrArg (fun p : K × K × K ↦ p.2.2) hr).symm⟩
  · exact Submodule.mem_span_singleton.mpr
      ⟨x.central.1, Prod.ext (by simp) (Prod.ext (by simp [hc1]) (by simp [hc2]))⟩

theorem dfL_mem_sv4VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K)
    (n : ℤ) : dfL (cocycleSV4 K mu) n ∈ sv4VirSubalgebra K mu := by simp

theorem sv4CL_mem_sv4VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv4CL K mu ∈ sv4VirSubalgebra K mu := by simp [sv4CL_def]

/-- Lie isomorphism from `sv4VirSubalgebra K mu` to `LieAlgebra.Virasoro K`. -/
noncomputable def sv4VirSubalgebraEquiv (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : sv4VirSubalgebra K mu ≃ₗ⁅K⁆ LieAlgebra.Virasoro K :=
  virSubalgebraEquiv (cocycleSV4 K mu) (1, 0, 0) (fun r h ↦ by simpa using congrArg Prod.fst h)
    fun m n ↦ by simp only [cocycleSV4_LL, Prod.smul_mk, smul_eq_mul, mul_one]; split_ifs <;> simp

@[simp, grind =] theorem sv4VirSubalgebraEquiv_dfL (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) (n : ℤ) :
    sv4VirSubalgebraEquiv K mu ⟨dfL (cocycleSV4 K mu) n, dfL_mem_sv4VirSubalgebra K mu n⟩ =
      LieAlgebra.Virasoro.d K n := virSubalgebraEquiv_dfL _ _ _ _ n

@[simp, grind =] theorem sv4VirSubalgebraEquiv_CL (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) :
    sv4VirSubalgebraEquiv K mu ⟨sv4CL K mu, sv4CL_mem_sv4VirSubalgebra K mu⟩ =
      LieAlgebra.Virasoro.c K := virSubalgebraEquiv_cL _ _ _ _

@[simp, grind =] theorem sv4VirSubalgebraEquiv_symm_d (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) (n : ℤ) :
    ((sv4VirSubalgebraEquiv K mu).symm (LieAlgebra.Virasoro.d K n) : DeformativeSV4 K mu) =
      dfL (cocycleSV4 K mu) n := by
  rw [← sv4VirSubalgebraEquiv_dfL K mu n, LieEquiv.symm_apply_apply]

@[simp, grind =] theorem sv4VirSubalgebraEquiv_symm_c (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) :
    ((sv4VirSubalgebraEquiv K mu).symm (LieAlgebra.Virasoro.c K) : DeformativeSV4 K mu) =
      sv4CL K mu := by
  rw [← sv4VirSubalgebraEquiv_CL K mu, LieEquiv.symm_apply_apply]

/-- Central-module `ℤ`-grading for `DeformativeSV4 K mu`. -/
noncomputable abbrev sv4CentralGrading (K : Type*) [CommRing K] [Algebra ℚ K] (mu : K) :
    ℤ → Submodule K (K × K × K) :=
  prodGrading (scalarGrading K (0 : ℤ))
    (prodGrading (scalarGrading K (1 - 2 * intDegOffset (mu + algebraMap ℚ K (2⁻¹))))
      (scalarGrading K (-2 * intDegOffset (2 * mu))))

/-- Definitional unfolding of `sv4CentralGrading`. -/
theorem sv4CentralGrading_def (K : Type*) [CommRing K] [Algebra ℚ K] (mu : K) :
    sv4CentralGrading K mu = prodGrading (scalarGrading K (0 : ℤ))
      (prodGrading (scalarGrading K (1 - 2 * intDegOffset (mu + algebraMap ℚ K (2⁻¹))))
        (scalarGrading K (-2 * intDegOffset (2 * mu)))) := rfl

/-- Scaled `ℤ`-grading on `DeformativeSV4 K mu`. -/
noncomputable abbrev sv4Grading (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    ℤ → Submodule K (DeformativeSV4 K mu) :=
  intGrading (cocycleSV4 K mu) (sv4CentralGrading K mu)

/-- `GradedLieAlgebra` instance for `sv4Grading`. -/
noncomputable instance instGradedLieAlgebraSV4 (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (mu : K) : GradedLieAlgebra (sv4Grading K mu) :=
  intGradedLieAlgebra (cocycleSV4 K mu) (sv4CentralGrading K mu)
    (fun m n ↦ by
      rw [cocycleSV4_LL, mem_prodGrading_iff]; split_ifs with h
      · exact ⟨by rw [show 2 * m + 2 * n = 0 by omega, scalarGrading_self]; trivial,
          Submodule.zero_mem _⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    (fun m n ↦ by
      rw [cocycleSV4_LM, mem_prodGrading_iff]; split_ifs with h
      · have hmu : 2 * mu = ((-(m + n) : ℤ) : K) := by push_cast; linear_combination h
        rw [intDegOffset_eq hmu, show -2 * -(m + n) = 2 * m + 2 * n by omega]
        exact ⟨Submodule.zero_mem _,
          (by rw [mem_prodGrading_iff]; exact ⟨Submodule.zero_mem _,
            by rw [scalarGrading_self]; trivial⟩)⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    (fun m n ↦ by
      rw [cocycleSV4_LY, mem_prodGrading_iff]; split_ifs with h
      · have hmu : mu + algebraMap ℚ K (2⁻¹) = ((-(m + n) : ℤ) : K) := by
          push_cast; linear_combination h
        rw [intDegOffset_eq hmu, show 1 - 2 * -(m + n) = 2 * m + (2 * n + 1) by omega]
        exact ⟨Submodule.zero_mem _,
          (by rw [mem_prodGrading_iff, scalarGrading_self]; exact ⟨trivial, Submodule.zero_mem _⟩)⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    (fun _ _ ↦ by simp)
    (fun m n ↦ by
      rw [cocycleSV4_YY, mem_prodGrading_iff]; split_ifs with h
      · have hmu : 2 * mu = ((-(m + n + 1) : ℤ) : K) := by push_cast; linear_combination h
        rw [intDegOffset_eq hmu, show -2 * -(m + n + 1) = (2 * m + 1) + (2 * n + 1) by omega]
        exact ⟨Submodule.zero_mem _,
          (by rw [mem_prodGrading_iff]; exact ⟨Submodule.zero_mem _,
            by rw [scalarGrading_self]; trivial⟩)⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)

/-- Central-module `ZMod 2`-parity grading for `DeformativeSV4 K mu`. -/
abbrev sv4ParityCentralGrading (K : Type*) [CommRing K] :
    ZMod 2 → Submodule K (K × K × K) :=
  prodGrading (scalarGrading K (0 : ZMod 2))
    (prodGrading (scalarGrading K (1 : ZMod 2)) (scalarGrading K (0 : ZMod 2)))

/-- `ZMod 2`-parity grading on `DeformativeSV4 K mu`. -/
noncomputable abbrev sv4ParityGrading (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : ZMod 2 → Submodule K (DeformativeSV4 K mu) :=
  extParityGrading (cocycleSV4 K mu) (sv4ParityCentralGrading K)

/-- `GradedLieAlgebra` instance for `sv4ParityGrading`. -/
noncomputable instance instGradedLieAlgebraSV4Parity (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) : GradedLieAlgebra (sv4ParityGrading K mu) :=
  extParityGradedLieAlgebra (cocycleSV4 K mu) (sv4ParityCentralGrading K)
    (fun _ _ ↦ by rw [cocycleSV4_LL, mem_prodGrading_iff]; simp)
    (fun _ _ ↦ by rw [cocycleSV4_LM, mem_prodGrading_iff, mem_prodGrading_iff]; simp)
    (fun _ _ ↦ by rw [cocycleSV4_LY, mem_prodGrading_iff, mem_prodGrading_iff]; simp)
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by rw [cocycleSV4_YY, mem_prodGrading_iff, mem_prodGrading_iff]; simp)

/-- `DeformativeSV4 K mu` is finitely generated as a `K`-Lie algebra. -/
theorem exists_finset_lieSpan_eq_top_SV4 (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (mu : K) : ∃ S : Finset (DeformativeSV4 K mu),
      LieSubalgebra.lieSpan K (DeformativeSV4 K mu) (S : Set (DeformativeSV4 K mu)) = ⊤ := by
  refine exists_finset_lieSpan_eq_top (cocycleSV4 K mu) {(1, 0, 0), (0, 1, 0), (0, 0, 1)} ?_
  rw [eq_top_iff]; rintro ⟨a, b, c⟩ _
  rw [show (a, b, c) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) by ext <;> simp]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- `DeformativeSV4 K mu` is non-abelian over any nontrivial `ℚ`-algebra `K`. -/
theorem deformativeSV4_nonabelian (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    [Nontrivial K] (mu : K) : ∃ x y : DeformativeSV4 K mu, ⁅x, y⁆ ≠ 0 :=
  df_nonabelian (cocycleSV4 K mu)

/-- Raw central `[Y_{m+1/2}, Y_{n+1/2}]` term from `main.tex:824-825`. -/
private noncomputable def rawSV4YYCentral {K : Type*} [CommRing K] [DecidableEq K] (mu : K)
    (m n : ℤ) : K × K × K :=
  (0, 0, if (m : K) + n + 2 * mu = 0 then
    -(((m : K) + mu) * (((m : K) + mu) ^ 2 - 1)) else 0)

/-- The raw bilinear bracket on `\widetilde{L_{1,μ}}^4` transcribed verbatim from
`main.tex:815-826`, differing from `cocycleSV4` in the `[Y_{m+1/2}, Y_{n+1/2}]` central term. -/
noncomputable def rawSV4Bracket {K : Type*} [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K)
    (x y : DeformativeSV4 K mu) : DeformativeSV4 K mu :=
  ⁅x, y⁆ + dfCentral (cocycleSV4 K mu)
    (x.modeY.sum fun m a ↦ y.modeY.sum fun n b ↦
      (a * b) • (rawSV4YYCentral mu m n - (cocycleSV4 K mu).YY m n))

/-- Evaluation of `rawSV4Bracket` on `(L_m, Y_{n+1/2})`, matching `main.tex:818-819`. -/
theorem rawSV4Bracket_L_Y {K : Type*} [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K)
    (m n : ℤ) :
    rawSV4Bracket mu (dfL (cocycleSV4 K mu) m) (dfY (cocycleSV4 K mu) n) =
      ⁅dfL (cocycleSV4 K mu) m, dfY (cocycleSV4 K mu) n⁆ := by
  simp [rawSV4Bracket]

/-- Evaluation of `rawSV4Bracket` on `(Y_{m+1/2}, L_n)`. -/
theorem rawSV4Bracket_Y_L {K : Type*} [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K)
    (m n : ℤ) :
    rawSV4Bracket mu (dfY (cocycleSV4 K mu) m) (dfL (cocycleSV4 K mu) n) =
      ⁅dfY (cocycleSV4 K mu) m, dfL (cocycleSV4 K mu) n⁆ := by
  simp [rawSV4Bracket]

/-- Evaluation of `rawSV4Bracket` on `(L_m, M_n)`, matching `main.tex:821-822`. -/
theorem rawSV4Bracket_L_M {K : Type*} [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K)
    (m n : ℤ) :
    rawSV4Bracket mu (dfL (cocycleSV4 K mu) m) (dfM (cocycleSV4 K mu) n) =
      ⁅dfL (cocycleSV4 K mu) m, dfM (cocycleSV4 K mu) n⁆ := by
  simp [rawSV4Bracket]

/-- Evaluation of `rawSV4Bracket` on `(Y_{m+1/2}, Y_{n+1/2})`, matching `main.tex:824-825`. -/
theorem rawSV4Bracket_Y_Y {K : Type*} [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K)
    (m n : ℤ) :
    rawSV4Bracket mu (dfY (cocycleSV4 K mu) m) (dfY (cocycleSV4 K mu) n) =
      ((n - m : ℤ) : K) • dfM (cocycleSV4 K mu) (m + n + 1) +
        dfCentral (cocycleSV4 K mu)
          (0, 0, if (m : K) + n + 2 * mu = 0 then
            -(((m : K) + mu) * (((m : K) + mu) ^ 2 - 1)) else 0) := by
  rw [rawSV4Bracket, df_lie_Y_Y, dfY_modeY, dfY_modeY, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), one_mul, one_smul,
    sub_eq_add_neg (rawSV4YYCentral mu m n), dfCentral_add, dfCentral_neg, rawSV4YYCentral]
  abel

/-- **Erratum 2 (`main.tex:815-826`)**: for every `μ = t - 1/2 ∈ 1/2 + ℤ` over any
characteristic-zero field `K`, the raw `\widetilde{L_{1,μ}}^4` bracket fails the Jacobi identity on
`(L_0, Y_{-t+1/2}, Y_{1-t+1/2})`, with `C_M` component `+3/8 ≠ 0`. -/
theorem rawSV4_jacobi_fails {K : Type*} [Field K] [CharZero K] [DecidableEq K] {mu : K} (t : ℤ)
    (hmu : mu = (t : K) - (2 : K)⁻¹) :
    rawSV4Bracket mu (dfL (cocycleSV4 K mu) 0)
        (rawSV4Bracket mu (dfY (cocycleSV4 K mu) (-t)) (dfY (cocycleSV4 K mu) (1 - t))) +
      rawSV4Bracket mu (dfY (cocycleSV4 K mu) (-t))
        (rawSV4Bracket mu (dfY (cocycleSV4 K mu) (1 - t)) (dfL (cocycleSV4 K mu) 0)) +
      rawSV4Bracket mu (dfY (cocycleSV4 K mu) (1 - t))
        (rawSV4Bracket mu (dfL (cocycleSV4 K mu) 0) (dfY (cocycleSV4 K mu) (-t))) ≠ 0 := by
  let κ := cocycleSV4 K mu
  have hLY_zero : ∀ n : ℤ, κ.LY 0 n = 0 := fun n ↦ by
    simp only [κ, cocycleSV4_LY, Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
      neg_zero, ite_self]; rfl
  have hzeroLY : rawSV4Bracket mu (dfL κ 0) (dfY κ (-t)) = 0 := by
    rw [rawSV4Bracket_L_Y, df_lie_L_Y, hLY_zero]
    have hcoeff : ((-t : ℤ) : K) + (2 : K)⁻¹ - (1 + 1) * (2 : K)⁻¹ * ((0 : ℤ) : K) + mu = 0 := by
      push_cast; rw [hmu]; ring
    rw [hcoeff, zero_smul, dfCentral_zero, add_zero]
  have honeYL : rawSV4Bracket mu (dfY κ (1 - t)) (dfL κ 0) = -dfY κ (1 - t) := by
    rw [rawSV4Bracket_Y_L, df_lie_Y_L, hLY_zero]
    have hcoeff : ((1 - t : ℤ) : K) + (2 : K)⁻¹ -
        (1 + 1) * (2 : K)⁻¹ * ((0 : ℤ) : K) + mu = 1 := by
      push_cast; rw [hmu]; ring
    rw [hcoeff, one_smul, zero_add, dfCentral_zero, add_zero]
  have hYY : rawSV4Bracket mu (dfY κ (-t)) (dfY κ (1 - t)) =
      dfM κ (2 - 2 * t) + dfCentral κ (0, 0, -(3 / 8 : K)) := by
    rw [rawSV4Bracket_Y_Y]
    have hidx : (-t : ℤ) + (1 - t) + 1 = 2 - 2 * t := by omega
    have hsub : ((1 - t - (-t) : ℤ) : K) = 1 := by push_cast; ring
    have hcond : ((-t : ℤ) : K) + (1 - t : ℤ) + 2 * mu = 0 := by push_cast; rw [hmu]; ring
    have hval : -((((-t : ℤ) : K) + mu) * ((((-t : ℤ) : K) + mu) ^ 2 - 1)) = -(3 / 8 : K) := by
      push_cast; rw [hmu]; ring
    rw [hidx, hsub, one_smul, ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), hval]
  have hLM_0 : rawSV4Bracket mu (dfL κ 0) (dfM κ (2 - 2 * t)) = dfM κ (2 - 2 * t) := by
    rw [rawSV4Bracket_L_M, df_lie_L_M]
    have hcoeff : ((2 - 2 * t : ℤ) : K) - 1 * (0 : ℤ) + 2 * mu = 1 := by
      push_cast; rw [hmu]; ring
    have hLM0 : κ.LM 0 (2 - 2 * t) = 0 := by
      simp only [κ, cocycleSV4_LM, Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
        neg_zero, ite_self]; rfl
    rw [hcoeff, one_smul, zero_add, hLM0, dfCentral_zero, add_zero]
  have hL_YY : rawSV4Bracket mu (dfL κ 0) (rawSV4Bracket mu (dfY κ (-t)) (dfY κ (1 - t))) =
      dfM κ (2 - 2 * t) := by
    rw [hYY]
    change ⁅dfL κ 0, dfM κ (2 - 2 * t) + dfCentral κ (0, 0, -(3 / 8 : K))⁆ +
        dfCentral κ _ = dfM κ (2 - 2 * t)
    have hY0 : (dfL κ 0).modeY = 0 := dfL_modeY κ 0
    rw [hY0, Finsupp.sum_zero_index, dfCentral_zero, add_zero, lie_add, df_lie_central_right,
      add_zero]
    rw [← rawSV4Bracket_L_M (mu := mu) 0 (2 - 2 * t), hLM_0]
  have hY_neg : rawSV4Bracket mu (dfY κ (-t)) (-dfY κ (1 - t)) =
      -rawSV4Bracket mu (dfY κ (-t)) (dfY κ (1 - t)) := by
    dsimp only [rawSV4Bracket]
    have hsum : ((dfY κ (-t)).modeY.sum fun m a ↦ (-dfY κ (1 - t)).modeY.sum fun n b ↦
          (a * b) • (rawSV4YYCentral mu m n - κ.YY m n)) =
        -((dfY κ (-t)).modeY.sum fun m a ↦ (dfY κ (1 - t)).modeY.sum fun n b ↦
          (a * b) • (rawSV4YYCentral mu m n - κ.YY m n)) := by
      rw [neg_modeY, ← Finsupp.sum_neg]
      refine Finsupp.sum_congr fun m _ ↦ ?_
      rw [Finsupp.sum_neg_index (fun _ ↦ by simp), ← Finsupp.sum_neg]
      exact Finsupp.sum_congr fun n _ ↦ by rw [mul_neg, neg_smul]
    rw [lie_neg, hsum, dfCentral_neg, neg_add]
  have hY_0 : rawSV4Bracket mu (dfY κ (1 - t)) 0 = 0 := by
    simp [rawSV4Bracket]
  intro htot
  rw [hzeroLY, honeYL, hL_YY, hY_neg, hYY, hY_0, add_zero] at htot
  have hcent := congrArg (fun u : DeformativeSV4 K mu ↦ u.central.2.2) htot
  simp only [add_central, neg_central, dfM_central, dfCentral_central,
    Prod.snd_neg, Prod.snd_zero, zero_add, neg_neg, zero_central] at hcent
  norm_num at hcent

end FamilySV4

/-! ### 6. Type-5 Central Extension `\widetilde{L_{-1,μ}}^5` (`DeformativeSV5`) -/

section FamilySV5

/-- 2-cocycle defining `\widetilde{L_{-1,μ}}^5` (`DeformativeSV5 K mu`). -/
noncomputable def cocycleSV5 (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeCocycle K (-1) mu (K × K) where
  LL m n := (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0)
  LM _ _ := 0
  LY _ _ := 0
  MY _ _ := 0
  YY m n := (0, if (m : K) + n + 2 * mu + 1 = 0 then -((m : K) + mu + dfHalf K) else 0)
  LL_skew m n := Prod.ext (virCoeff_skew K m n) neg_zero.symm
  YY_skew m n := by
    refine Prod.ext neg_zero.symm ?_
    have h2 : (2 : K) * dfHalf K = 1 := two_mul_dfHalf
    by_cases h : (m : K) + n + 2 * mu + 1 = 0
    · have hnm : (n : K) + m + 2 * mu + 1 = 0 := by linear_combination h
      simp only [h, hnm, ↓reduceIte, Prod.snd_neg]
      linear_combination -h - h2
    · have hnm : (n : K) + m + 2 * mu + 1 ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h, hnm]
  jacobi_LLL k m n := by
    have h1 := virLL_jacobi (K := K) (1 : K) k m n
    simp only [smul_eq_mul, mul_one] at h1
    exact Prod.ext (by simpa using h1) (by simp)
  jacobi_LLM _ _ _ := by simp
  jacobi_LLY _ _ _ := by simp
  jacobi_LMY _ _ _ := by simp
  jacobi_LYY k m n := by
    change ((n - m : ℤ) : K) • (0 : K × K) =
      ((m : K) + dfHalf K - (-1 + 1) * dfHalf K * k + mu) •
        (0, if (k + m : ℤ) + n + 2 * mu + 1 = 0 then
          -(((k + m : ℤ) : K) + mu + dfHalf K) else 0) +
      ((n : K) + dfHalf K - (-1 + 1) * dfHalf K * k + mu) •
        (0, if (m : K) + (k + n : ℤ) + 2 * mu + 1 = 0 then
          -((m : K) + mu + dfHalf K) else 0)
    rw [smul_zero]; symm; refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, Int.cast_add]
    have h2 : (2 : K) * dfHalf K = 1 := two_mul_dfHalf
    by_cases h : (k : K) + m + n + 2 * mu + 1 = 0
    · have h3 : (m : K) + (k + n) + 2 * mu + 1 = 0 := by linear_combination h
      simp only [h, h3, ↓reduceIte]
      linear_combination -(((m : K) + mu + dfHalf K) * (h + h2))
    · have h3 : (m : K) + (k + n) + 2 * mu + 1 ≠ 0 := fun e ↦ h (by linear_combination e)
      simp [h, h3]
  jacobi_YYY _ _ _ := by simp

@[simp, grind =] theorem cocycleSV5_LL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV5 K mu).LL m n =
      (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0, 0) := by
  rfl
@[simp, grind =] theorem cocycleSV5_LM (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) : (cocycleSV5 K mu).LM m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV5_LY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) : (cocycleSV5 K mu).LY m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV5_MY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) : (cocycleSV5 K mu).MY m n = 0 := by rfl
@[simp, grind =] theorem cocycleSV5_YY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) (m n : ℤ) :
    (cocycleSV5 K mu).YY m n =
      (0, if (m : K) + n + 2 * mu + 1 = 0 then
        -((m : K) + mu + algebraMap ℚ K (2⁻¹)) else 0) := by rfl

/-- The type-5 central extension `\widetilde{L_{-1,μ}}^5` over `K`. -/
abbrev DeformativeSV5 (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :=
  DeformativeExt (cocycleSV5 K mu)

/-- Central generator `C_L` of `DeformativeSV5 K mu`. -/
noncomputable def sv5CL (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV5 K mu := dfCentral (cocycleSV5 K mu) (1, 0)

theorem sv5CL_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv5CL K mu = dfCentral (cocycleSV5 K mu) (1, 0) := by rfl

/-- Central generator `C_Y` of `DeformativeSV5 K mu`. -/
noncomputable def sv5CY (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    DeformativeSV5 K mu := dfCentral (cocycleSV5 K mu) (0, 1)

theorem sv5CY_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv5CY K mu = dfCentral (cocycleSV5 K mu) (0, 1) := by rfl

/-- Virasoro subalgebra of `DeformativeSV5 K mu`. -/
noncomputable def sv5VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : LieSubalgebra K (DeformativeSV5 K mu) :=
  virSubalgebra (cocycleSV5 K mu) (1, 0) fun m n ↦ by
    simp only [cocycleSV5_LL, Prod.smul_mk, smul_eq_mul, mul_one]; split_ifs <;> simp

theorem sv5VirSubalgebra_def (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv5VirSubalgebra K mu = virSubalgebra (cocycleSV5 K mu) (1, 0) fun m n ↦ by
      simp only [cocycleSV5_LL, Prod.smul_mk, smul_eq_mul, mul_one]; split_ifs <;> simp := by
  rfl

@[simp, grind =] theorem mem_sv5VirSubalgebra_iff (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) {x : DeformativeSV5 K mu} :
    x ∈ sv5VirSubalgebra K mu ↔ x.modeM = 0 ∧ x.modeY = 0 ∧ x.central.2 = 0 := by
  rw [sv5VirSubalgebra_def, mem_virSubalgebra_iff]
  refine ⟨fun ⟨hM, hY, hc⟩ ↦ ⟨hM, hY, ?_⟩, fun ⟨hM, hY, hc⟩ ↦ ⟨hM, hY, ?_⟩⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hc
    exact by simpa using (congrArg Prod.snd hr).symm
  · exact Submodule.mem_span_singleton.mpr ⟨x.central.1, Prod.ext (by simp) (by simp [hc])⟩

theorem dfL_mem_sv5VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K)
    (n : ℤ) : dfL (cocycleSV5 K mu) n ∈ sv5VirSubalgebra K mu := by simp

theorem sv5CL_mem_sv5VirSubalgebra (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    sv5CL K mu ∈ sv5VirSubalgebra K mu := by simp [sv5CL_def]

/-- Lie isomorphism from `sv5VirSubalgebra K mu` to `LieAlgebra.Virasoro K`. -/
noncomputable def sv5VirSubalgebraEquiv (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : sv5VirSubalgebra K mu ≃ₗ⁅K⁆ LieAlgebra.Virasoro K :=
  virSubalgebraEquiv (cocycleSV5 K mu) (1, 0) (fun r h ↦ by simpa using congrArg Prod.fst h)
    fun m n ↦ by simp only [cocycleSV5_LL, Prod.smul_mk, smul_eq_mul, mul_one]; split_ifs <;> simp

@[simp, grind =] theorem sv5VirSubalgebraEquiv_dfL (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) (n : ℤ) :
    sv5VirSubalgebraEquiv K mu ⟨dfL (cocycleSV5 K mu) n, dfL_mem_sv5VirSubalgebra K mu n⟩ =
      LieAlgebra.Virasoro.d K n := virSubalgebraEquiv_dfL _ _ _ _ n

@[simp, grind =] theorem sv5VirSubalgebraEquiv_CL (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) :
    sv5VirSubalgebraEquiv K mu ⟨sv5CL K mu, sv5CL_mem_sv5VirSubalgebra K mu⟩ =
      LieAlgebra.Virasoro.c K := virSubalgebraEquiv_cL _ _ _ _

@[simp, grind =] theorem sv5VirSubalgebraEquiv_symm_d (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) (n : ℤ) :
    ((sv5VirSubalgebraEquiv K mu).symm (LieAlgebra.Virasoro.d K n) : DeformativeSV5 K mu) =
      dfL (cocycleSV5 K mu) n := by
  rw [← sv5VirSubalgebraEquiv_dfL K mu n, LieEquiv.symm_apply_apply]

@[simp, grind =] theorem sv5VirSubalgebraEquiv_symm_c (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) :
    ((sv5VirSubalgebraEquiv K mu).symm (LieAlgebra.Virasoro.c K) : DeformativeSV5 K mu) =
      sv5CL K mu := by
  rw [← sv5VirSubalgebraEquiv_CL K mu, LieEquiv.symm_apply_apply]

/-- Central-module `ℤ`-grading for `DeformativeSV5 K mu`. -/
noncomputable abbrev sv5CentralGrading (K : Type*) [CommRing K] (mu : K) :
    ℤ → Submodule K (K × K) :=
  prodGrading (scalarGrading K (0 : ℤ)) (scalarGrading K (-2 * intDegOffset (2 * mu)))

/-- Definitional unfolding of `sv5CentralGrading`. -/
theorem sv5CentralGrading_def (K : Type*) [CommRing K] (mu : K) :
    sv5CentralGrading K mu =
      prodGrading (scalarGrading K (0 : ℤ)) (scalarGrading K (-2 * intDegOffset (2 * mu))) := rfl

/-- Scaled `ℤ`-grading on `DeformativeSV5 K mu`. -/
noncomputable abbrev sv5Grading (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K] (mu : K) :
    ℤ → Submodule K (DeformativeSV5 K mu) :=
  intGrading (cocycleSV5 K mu) (sv5CentralGrading K mu)

/-- `GradedLieAlgebra` instance for `sv5Grading`. -/
noncomputable instance instGradedLieAlgebraSV5 (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (mu : K) : GradedLieAlgebra (sv5Grading K mu) :=
  intGradedLieAlgebra (cocycleSV5 K mu) (sv5CentralGrading K mu)
    (fun m n ↦ by
      rw [cocycleSV5_LL, mem_prodGrading_iff]; split_ifs with h
      · exact ⟨by rw [show 2 * m + 2 * n = 0 by omega, scalarGrading_self]; trivial,
          Submodule.zero_mem _⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun m n ↦ by
      rw [cocycleSV5_YY, mem_prodGrading_iff]; split_ifs with h
      · have hmu : 2 * mu = ((-(m + n + 1) : ℤ) : K) := by push_cast; linear_combination h
        rw [intDegOffset_eq hmu, show -2 * -(m + n + 1) = (2 * m + 1) + (2 * n + 1) by omega]
        exact ⟨Submodule.zero_mem _, by rw [scalarGrading_self]; trivial⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)

/-- Central-module `ZMod 2`-parity grading for `DeformativeSV5 K mu`. -/
abbrev sv5ParityCentralGrading (K : Type*) [CommRing K] : ZMod 2 → Submodule K (K × K) :=
  prodGrading (scalarGrading K (0 : ZMod 2)) (scalarGrading K (0 : ZMod 2))

/-- `ZMod 2`-parity grading on `DeformativeSV5 K mu`. -/
noncomputable abbrev sv5ParityGrading (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    (mu : K) : ZMod 2 → Submodule K (DeformativeSV5 K mu) :=
  extParityGrading (cocycleSV5 K mu) (sv5ParityCentralGrading K)

/-- `GradedLieAlgebra` instance for `sv5ParityGrading`. -/
noncomputable instance instGradedLieAlgebraSV5Parity (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq K] (mu : K) : GradedLieAlgebra (sv5ParityGrading K mu) :=
  extParityGradedLieAlgebra (cocycleSV5 K mu) (sv5ParityCentralGrading K)
    (fun _ _ ↦ by rw [cocycleSV5_LL, mem_prodGrading_iff]; simp)
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by rw [cocycleSV5_YY, mem_prodGrading_iff]; simp)

/-- `DeformativeSV5 K mu` is finitely generated as a `K`-Lie algebra. -/
theorem exists_finset_lieSpan_eq_top_SV5 (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (mu : K) : ∃ S : Finset (DeformativeSV5 K mu),
      LieSubalgebra.lieSpan K (DeformativeSV5 K mu) (S : Set (DeformativeSV5 K mu)) = ⊤ := by
  refine exists_finset_lieSpan_eq_top (cocycleSV5 K mu) {(1, 0), (0, 1)} ?_
  rw [eq_top_iff]; rintro ⟨a, b⟩ _
  rw [show (a, b) = a • (1, 0) + b • (0, 1) by ext <;> simp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- `DeformativeSV5 K mu` is non-abelian over any nontrivial `ℚ`-algebra `K`. -/
theorem deformativeSV5_nonabelian (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq K]
    [Nontrivial K] (mu : K) : ∃ x y : DeformativeSV5 K mu, ⁅x, y⁆ ≠ 0 :=
  df_nonabelian (cocycleSV5 K mu)

end FamilySV5

end Papers.arxiv_2408_14160
