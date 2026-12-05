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

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Finsupp.Single

import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Carrier and 2-Cocycle Parameterization for Original Deformative Schrödinger-Virasoro Algebras

Defines the unified 2-cocycle structure `DeformativeCocycle`, the central-extension carrier
`DeformativeExt κ` (`(ℤ →₀ K)^3 × Z`) over any `ℚ`-algebra `K` and `K`-module `Z`, its additive
and `K`-module structures, basis generators (`dfL`, `dfM`, `dfY`, `dfCentral`), and generator
extensionality `linearMap_ext`.

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Section 3, lines 754–887).

## Formalization Notes

None for the carrier and cocycle axioms in this module.
-/

public section

namespace Papers.arxiv_2408_14160

/-- Central-extension 2-cocycle for the original deformative Schrödinger-Witt algebra
`L_{λ,μ}` with values in a `K`-module `Z`. -/
@[ext]
structure DeformativeCocycle (K : Type*) [CommRing K] [Algebra ℚ K] (lam mu : K)
    (Z : Type*) [AddCommGroup Z] [Module K Z] where
  /-- Central component of `[L_m, L_n]`. -/
  LL : ℤ → ℤ → Z
  /-- Central component of `[L_m, M_n]`. -/
  LM : ℤ → ℤ → Z
  /-- Central component of `[L_m, Y_{n + 1/2}]`. -/
  LY : ℤ → ℤ → Z
  /-- Central component of `[M_m, Y_{n + 1/2}]`. -/
  MY : ℤ → ℤ → Z
  /-- Central component of `[Y_{m + 1/2}, Y_{n + 1/2}]`. -/
  YY : ℤ → ℤ → Z
  /-- Antisymmetry of `LL`. -/
  LL_skew : ∀ m n : ℤ, LL n m = -LL m n
  /-- Antisymmetry of `YY`. -/
  YY_skew : ∀ m n : ℤ, YY n m = -YY m n
  /-- Jacobi 2-cocycle identity on `(L_k, L_m, L_n)`. -/
  jacobi_LLL : ∀ k m n : ℤ,
    ((n - m : ℤ) : K) • LL k (m + n) + ((k - n : ℤ) : K) • LL m (n + k) +
      ((m - k : ℤ) : K) • LL n (k + m) = 0
  /-- Jacobi 2-cocycle identity on `(L_k, L_m, M_n)`. -/
  jacobi_LLM : ∀ k m n : ℤ,
    ((n : K) - lam * m + 2 * mu) • LM k (m + n) =
      ((m - k : ℤ) : K) • LM (k + m) n + ((n : K) - lam * k + 2 * mu) • LM m (k + n)
  /-- Jacobi 2-cocycle identity on `(L_k, L_m, Y_{n + 1/2})`. -/
  jacobi_LLY : ∀ k m n : ℤ,
    ((n : K) + algebraMap ℚ K (2⁻¹) - (lam + 1) * algebraMap ℚ K (2⁻¹) * m + mu) •
        LY k (m + n) =
      ((m - k : ℤ) : K) • LY (k + m) n +
        ((n : K) + algebraMap ℚ K (2⁻¹) - (lam + 1) * algebraMap ℚ K (2⁻¹) * k + mu) •
          LY m (k + n)
  /-- Jacobi 2-cocycle identity on `(L_k, M_m, Y_{n + 1/2})`. -/
  jacobi_LMY : ∀ k m n : ℤ,
    ((m : K) - lam * k + 2 * mu) • MY (k + m) n +
      ((n : K) + algebraMap ℚ K (2⁻¹) - (lam + 1) * algebraMap ℚ K (2⁻¹) * k + mu) •
        MY m (k + n) = 0
  /-- Jacobi 2-cocycle identity on `(L_k, Y_{m + 1/2}, Y_{n + 1/2})`. -/
  jacobi_LYY : ∀ k m n : ℤ,
    ((n - m : ℤ) : K) • LM k (m + n + 1) =
      ((m : K) + algebraMap ℚ K (2⁻¹) - (lam + 1) * algebraMap ℚ K (2⁻¹) * k + mu) •
          YY (k + m) n +
        ((n : K) + algebraMap ℚ K (2⁻¹) - (lam + 1) * algebraMap ℚ K (2⁻¹) * k + mu) •
          YY m (k + n)
  /-- Jacobi 2-cocycle identity on `(Y_{k + 1/2}, Y_{m + 1/2}, Y_{n + 1/2})`. -/
  jacobi_YYY : ∀ k m n : ℤ,
    ((n - m : ℤ) : K) • MY (m + n + 1) k + ((k - n : ℤ) : K) • MY (n + k + 1) m +
      ((m - k : ℤ) : K) • MY (k + m + 1) n = 0

/-- Central extension of `L_{λ,μ}` specified by a 2-cocycle `κ`, realized on
`(ℤ →₀ K) × (ℤ →₀ K) × (ℤ →₀ K) × Z`. -/
@[ext]
structure DeformativeExt {K Z : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z) where
  /-- Coefficient function on the Witt modes `L_n` (`n ∈ ℤ`). -/
  modeL : ℤ →₀ K
  /-- Coefficient function on the tensor-density modes `M_n` (`n ∈ ℤ`). -/
  modeM : ℤ →₀ K
  /-- Coefficient function on the half-integer modes `Y_{n + 1/2}` (`n ∈ ℤ`). -/
  modeY : ℤ →₀ K
  /-- Component in the central module `Z`. -/
  central : Z

section LinearStructure

variable {K Z : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup Z] [Module K Z]
variable {lam mu : K} {κ : DeformativeCocycle K lam mu Z}

/-- Componentwise additive commutative group structure on `DeformativeExt κ`. -/
noncomputable instance instAddCommGroupDeformativeExt : AddCommGroup (DeformativeExt κ) where
  zero := ⟨0, 0, 0, 0⟩
  add x y := ⟨x.modeL + y.modeL, x.modeM + y.modeM, x.modeY + y.modeY, x.central + y.central⟩
  neg x := ⟨-x.modeL, -x.modeM, -x.modeY, -x.central⟩
  sub x y := ⟨x.modeL - y.modeL, x.modeM - y.modeM, x.modeY - y.modeY, x.central - y.central⟩
  nsmul n x := ⟨n • x.modeL, n • x.modeM, n • x.modeY, n • x.central⟩
  zsmul z x := ⟨z • x.modeL, z • x.modeM, z • x.modeY, z • x.central⟩
  add_assoc _ _ _ := DeformativeExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := DeformativeExt.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := DeformativeExt.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero _ := DeformativeExt.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := DeformativeExt.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
    (succ_nsmul _ _)
  zsmul_zero' _ := DeformativeExt.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := DeformativeExt.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := DeformativeExt.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := DeformativeExt.ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := DeformativeExt.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := DeformativeExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

/-- Inhabited instance on `DeformativeExt κ`, given by `0`. -/
noncomputable instance instInhabitedDeformativeExt : Inhabited (DeformativeExt κ) := ⟨0⟩

/-- Componentwise `K`-module structure on `DeformativeExt κ`. -/
noncomputable instance instModuleDeformativeExt : Module K (DeformativeExt κ) where
  smul r x := ⟨r • x.modeL, r • x.modeM, r • x.modeY, r • x.central⟩
  one_smul _ := DeformativeExt.ext (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := DeformativeExt.ext (mul_smul _ _ _) (mul_smul _ _ _)
    (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := DeformativeExt.ext (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := DeformativeExt.ext (smul_add _ _ _) (smul_add _ _ _)
    (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := DeformativeExt.ext (add_smul _ _ _) (add_smul _ _ _)
    (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := DeformativeExt.ext (zero_smul _ _) (zero_smul _ _)
    (zero_smul _ _) (zero_smul _ _)

section
variable (x y : DeformativeExt κ) (r : K) (z : ℤ)
@[simp, grind =] theorem zero_modeL : (0 : DeformativeExt κ).modeL = 0 := by rfl
@[simp, grind =] theorem zero_modeM : (0 : DeformativeExt κ).modeM = 0 := by rfl
@[simp, grind =] theorem zero_modeY : (0 : DeformativeExt κ).modeY = 0 := by rfl
@[simp, grind =] theorem zero_central : (0 : DeformativeExt κ).central = 0 := by rfl
@[simp, grind =] theorem add_modeL : (x + y).modeL = x.modeL + y.modeL := by rfl
@[simp, grind =] theorem add_modeM : (x + y).modeM = x.modeM + y.modeM := by rfl
@[simp, grind =] theorem add_modeY : (x + y).modeY = x.modeY + y.modeY := by rfl
@[simp, grind =] theorem add_central : (x + y).central = x.central + y.central := by rfl
@[simp, grind =] theorem neg_modeL : (-x).modeL = -x.modeL := by rfl
@[simp, grind =] theorem neg_modeM : (-x).modeM = -x.modeM := by rfl
@[simp, grind =] theorem neg_modeY : (-x).modeY = -x.modeY := by rfl
@[simp, grind =] theorem neg_central : (-x).central = -x.central := by rfl
@[simp, grind =] theorem sub_modeL : (x - y).modeL = x.modeL - y.modeL := by rfl
@[simp, grind =] theorem sub_modeM : (x - y).modeM = x.modeM - y.modeM := by rfl
@[simp, grind =] theorem sub_modeY : (x - y).modeY = x.modeY - y.modeY := by rfl
@[simp, grind =] theorem sub_central : (x - y).central = x.central - y.central := by rfl
@[simp, grind =] theorem smul_modeL : (r • x).modeL = r • x.modeL := by rfl
@[simp, grind =] theorem smul_modeM : (r • x).modeM = r • x.modeM := by rfl
@[simp, grind =] theorem smul_modeY : (r • x).modeY = r • x.modeY := by rfl
@[simp, grind =] theorem smul_central : (r • x).central = r • x.central := by rfl
@[simp, grind =] theorem zsmul_modeL : (z • x).modeL = z • x.modeL := by rfl
@[simp, grind =] theorem zsmul_modeM : (z • x).modeM = z • x.modeM := by rfl
@[simp, grind =] theorem zsmul_modeY : (z • x).modeY = z • x.modeY := by rfl
@[simp, grind =] theorem zsmul_central : (z • x).central = z • x.central := by rfl
end

variable (κ)

/-- The Witt mode generator `L_n` (`n ∈ ℤ`) of `DeformativeExt κ`. -/
noncomputable def dfL (n : ℤ) : DeformativeExt κ := ⟨Finsupp.single n 1, 0, 0, 0⟩
theorem dfL_def (n : ℤ) : dfL κ n = ⟨Finsupp.single n 1, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem dfL_modeL (n : ℤ) : (dfL κ n).modeL = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem dfL_modeM (n : ℤ) : (dfL κ n).modeM = 0 := by rfl
@[simp, grind =] theorem dfL_modeY (n : ℤ) : (dfL κ n).modeY = 0 := by rfl
@[simp, grind =] theorem dfL_central (n : ℤ) : (dfL κ n).central = 0 := by rfl

/-- The tensor-density mode generator `M_n` (`n ∈ ℤ`) of `DeformativeExt κ`. -/
noncomputable def dfM (n : ℤ) : DeformativeExt κ := ⟨0, Finsupp.single n 1, 0, 0⟩
theorem dfM_def (n : ℤ) : dfM κ n = ⟨0, Finsupp.single n 1, 0, 0⟩ := by rfl
@[simp, grind =] theorem dfM_modeL (n : ℤ) : (dfM κ n).modeL = 0 := by rfl
@[simp, grind =] theorem dfM_modeM (n : ℤ) : (dfM κ n).modeM = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem dfM_modeY (n : ℤ) : (dfM κ n).modeY = 0 := by rfl
@[simp, grind =] theorem dfM_central (n : ℤ) : (dfM κ n).central = 0 := by rfl

/-- The half-integer mode generator `Y_{n + 1/2}` (`n ∈ ℤ`) of `DeformativeExt κ`. -/
noncomputable def dfY (n : ℤ) : DeformativeExt κ := ⟨0, 0, Finsupp.single n 1, 0⟩
theorem dfY_def (n : ℤ) : dfY κ n = ⟨0, 0, Finsupp.single n 1, 0⟩ := by rfl
@[simp, grind =] theorem dfY_modeL (n : ℤ) : (dfY κ n).modeL = 0 := by rfl
@[simp, grind =] theorem dfY_modeM (n : ℤ) : (dfY κ n).modeM = 0 := by rfl
@[simp, grind =] theorem dfY_modeY (n : ℤ) : (dfY κ n).modeY = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem dfY_central (n : ℤ) : (dfY κ n).central = 0 := by rfl

/-- Embedding of a central element `z : Z` into `DeformativeExt κ`. -/
noncomputable def dfCentral (z : Z) : DeformativeExt κ := ⟨0, 0, 0, z⟩
theorem dfCentral_def (z : Z) : dfCentral κ z = ⟨0, 0, 0, z⟩ := by rfl
@[simp, grind =] theorem dfCentral_modeL (z : Z) : (dfCentral κ z).modeL = 0 := by rfl
@[simp, grind =] theorem dfCentral_modeM (z : Z) : (dfCentral κ z).modeM = 0 := by rfl
@[simp, grind =] theorem dfCentral_modeY (z : Z) : (dfCentral κ z).modeY = 0 := by rfl
@[simp, grind =] theorem dfCentral_central (z : Z) : (dfCentral κ z).central = z := by rfl

@[simp, grind =] theorem dfCentral_zero : dfCentral κ 0 = 0 := by rfl
@[simp, grind =] theorem dfCentral_add (z₁ z₂ : Z) :
    dfCentral κ (z₁ + z₂) = dfCentral κ z₁ + dfCentral κ z₂ :=
  DeformativeExt.ext (by simp) (by simp) (by simp) rfl
@[simp, grind =] theorem dfCentral_neg (z : Z) : dfCentral κ (-z) = -dfCentral κ z :=
  DeformativeExt.ext (by simp) (by simp) (by simp) rfl
@[simp, grind =] theorem dfCentral_smul (r : K) (z : Z) :
    dfCentral κ (r • z) = r • dfCentral κ z :=
  DeformativeExt.ext (by simp) (by simp) (by simp) rfl

/-- `DeformativeExt κ` is nontrivial whenever `K` is nontrivial. -/
instance instNontrivialDeformativeExt [Nontrivial K] : Nontrivial (DeformativeExt κ) :=
  ⟨⟨dfL κ 0, 0, fun h ↦ one_ne_zero (α := K) <| by
    simpa [dfL_modeL, zero_modeL] using congrArg (fun x : DeformativeExt κ ↦ x.modeL 0) h⟩⟩

variable {κ}

/-- `modeL` commutes with finite sums. -/
@[simp, grind =] theorem sum_modeL {ι : Type*} (s : Finset ι) (f : ι → DeformativeExt κ) :
    (∑ i ∈ s, f i).modeL = ∑ i ∈ s, (f i).modeL :=
  map_sum (⟨⟨DeformativeExt.modeL, rfl⟩, fun _ _ ↦ rfl⟩ : DeformativeExt κ →+ (ℤ →₀ K)) f s

/-- `modeM` commutes with finite sums. -/
@[simp, grind =] theorem sum_modeM {ι : Type*} (s : Finset ι) (f : ι → DeformativeExt κ) :
    (∑ i ∈ s, f i).modeM = ∑ i ∈ s, (f i).modeM :=
  map_sum (⟨⟨DeformativeExt.modeM, rfl⟩, fun _ _ ↦ rfl⟩ : DeformativeExt κ →+ (ℤ →₀ K)) f s

/-- `modeY` commutes with finite sums. -/
@[simp, grind =] theorem sum_modeY {ι : Type*} (s : Finset ι) (f : ι → DeformativeExt κ) :
    (∑ i ∈ s, f i).modeY = ∑ i ∈ s, (f i).modeY :=
  map_sum (⟨⟨DeformativeExt.modeY, rfl⟩, fun _ _ ↦ rfl⟩ : DeformativeExt κ →+ (ℤ →₀ K)) f s

/-- `central` commutes with finite sums. -/
@[simp, grind =] theorem sum_central {ι : Type*} (s : Finset ι) (f : ι → DeformativeExt κ) :
    (∑ i ∈ s, f i).central = ∑ i ∈ s, (f i).central :=
  map_sum (⟨⟨DeformativeExt.central, rfl⟩, fun _ _ ↦ rfl⟩ : DeformativeExt κ →+ Z) f s

private lemma modeL_finset_sum {ι : Type*} (s : Finset ι) (f : ι → DeformativeExt κ) :
    (∑ i ∈ s, f i).modeL = ∑ i ∈ s, (f i).modeL := sum_modeL s f

private lemma modeM_finset_sum {ι : Type*} (s : Finset ι) (f : ι → DeformativeExt κ) :
    (∑ i ∈ s, f i).modeM = ∑ i ∈ s, (f i).modeM := sum_modeM s f

private lemma modeY_finset_sum {ι : Type*} (s : Finset ι) (f : ι → DeformativeExt κ) :
    (∑ i ∈ s, f i).modeY = ∑ i ∈ s, (f i).modeY := sum_modeY s f

private lemma central_finset_sum {ι : Type*} (s : Finset ι) (f : ι → DeformativeExt κ) :
    (∑ i ∈ s, f i).central = ∑ i ∈ s, (f i).central := sum_central s f

/-- Every element `x : DeformativeExt κ` is a finite `K`-linear combination of `dfL`, `dfM`,
`dfY`, and `dfCentral x.central`. -/
theorem eq_sum_generators (x : DeformativeExt κ) :
    x = x.modeL.sum (fun n r ↦ r • dfL κ n) + x.modeM.sum (fun n r ↦ r • dfM κ n) +
      x.modeY.sum (fun n r ↦ r • dfY κ n) + dfCentral κ x.central := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_
  · rw [add_modeL, add_modeL, add_modeL, dfCentral_modeL, add_zero, Finsupp.sum, Finsupp.sum,
      Finsupp.sum, modeL_finset_sum, modeL_finset_sum, modeL_finset_sum]
    simp only [smul_modeL, dfM_modeL, dfY_modeL, smul_zero, Finset.sum_const_zero, add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.modeL, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · rw [add_modeM, add_modeM, add_modeM, dfCentral_modeM, add_zero, Finsupp.sum, Finsupp.sum,
      Finsupp.sum, modeM_finset_sum, modeM_finset_sum, modeM_finset_sum]
    simp only [smul_modeM, dfL_modeM, dfY_modeM, smul_zero, Finset.sum_const_zero, zero_add,
      add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.modeM, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · rw [add_modeY, add_modeY, add_modeY, dfCentral_modeY, add_zero, Finsupp.sum, Finsupp.sum,
      Finsupp.sum, modeY_finset_sum, modeY_finset_sum, modeY_finset_sum]
    simp only [smul_modeY, dfL_modeY, dfM_modeY, smul_zero, Finset.sum_const_zero, zero_add]
    conv_lhs => rw [← Finsupp.sum_single x.modeY, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · rw [add_central, add_central, add_central, dfCentral_central, Finsupp.sum, Finsupp.sum,
      Finsupp.sum, central_finset_sum, central_finset_sum, central_finset_sum]
    simp

/-- Two `K`-linear maps out of `DeformativeExt κ` agree if they agree on all generators `dfL`,
`dfM`, `dfY`, and `dfCentral`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : DeformativeExt κ →ₗ[K] M}
    (hL : ∀ n : ℤ, f (dfL κ n) = g (dfL κ n)) (hM : ∀ n : ℤ, f (dfM κ n) = g (dfM κ n))
    (hY : ∀ n : ℤ, f (dfY κ n) = g (dfY κ n))
    (hC : ∀ z : Z, f (dfCentral κ z) = g (dfCentral κ z)) :
    f = g := by
  ext x
  conv_lhs => rw [eq_sum_generators x]
  conv_rhs => rw [eq_sum_generators x]
  simp only [map_add, Finsupp.sum, map_sum, map_smul, hL, hM, hY, hC]

end LinearStructure

end Papers.arxiv_2408_14160
