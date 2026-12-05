module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NilpotentCount
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2403_09909.Defs

import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Finite-Dimensional $F[\![T]\!]$-Modules and Parabolic Matrix Model

Formalization of the finite-dimensional $F[\![T]\!]$-module correspondence and the parabolic
matrix coordinate model in Section 5.1 of Yifeng Huang, *Cokernels of
random matrix products and flag Cohen--Lenstra heuristic* (`arXiv:2403.09909`), proved under
standard Lean axioms:

- **Finite-dimensional $F[\![T]\!]$-modules and nilpotent endomorphisms**: every
  $F$-finite-dimensional $F[\![T]\!]$-module has nilpotent $T$-action
  (`isNilpotent_smulX_of_isFiniteDimF`); conversely every nilpotent matrix induces a unique
  $F[\![T]\!]$-module structure (`modulePowerSeriesOfNilpotent`,
  `modulePowerSeries_eq_of_smulX_eq`).
- **Parabolic coordinate model**: $k$-step block-lower-triangular matrices (`ParabolicMat`),
  invertible matrices (`ParabolicGL`), and nilpotent matrices (`ParabolicNilp`) correspond to
  maps preserving the standard coordinate flag of kernels (`coordKer`,
  `blockTriangular_toDual_blockOf_iff_mapsTo_coordKer`). Conjugation orbits of `ParabolicGL` on
  `ParabolicNilp` correspond to isomorphism classes of flags (`exists_smul_eq_iff_toFlagClass_eq`,
  `exists_parabolicNilp_of_surjFlag`), with stabilizers isomorphic to flag automorphism groups
  (`stabilizerParabolicEquivAut`).

## Main declarations

- `finDimF`, `IsFiniteDimF`, `smulXLin`, `isNilpotent_smulX_of_isFiniteDimF`,
  `evalPowerSeriesOfNilpotent`, `modulePowerSeriesOfNilpotent`, `modulePowerSeries_eq_of_smulX_eq`.
- `ParabolicMat`, `ParabolicGL`, `ParabolicNilp`, `coordKer`,
  `blockTriangular_toDual_blockOf_iff_mapsTo_coordKer`, `NilpMod`, `coordKerPS`,
  `flagOfParabolicNilp`, `flagOfParabolicNilp_isFiniteDimF`, `flagOfParabolicNilp_dimVec_step`,
  `exists_smul_eq_iff_toFlagClass_eq`, `stabilizerParabolicEquivAut`,
  `exists_parabolicNilp_of_surjFlag`.

## Source correspondence

- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`):
  - Section 5.1: `ParabolicMat`, `ParabolicGL`, `ParabolicNilp`,
    `flagOfParabolicNilp`, `exists_smul_eq_iff_toFlagClass_eq`, `stabilizerParabolicEquivAut`,
    `exists_parabolicNilp_of_surjFlag`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09909

universe u v w

/-! ### 1. Finite-Dimensional `F⟦X⟧`-Modules and Nilpotent Endomorphisms -/

section PowerSeriesModules

/-- The $F$-vector-space dimension $\dim_F M$ of a `PowerSeries F`-module $M$, computed via
restriction of scalars along `PowerSeries.C : F →+* PowerSeries F`. -/
noncomputable def finDimF (F : Type u) [Field F] (M : Type v) [AddCommGroup M]
    [Module (PowerSeries F) M] : ℕ :=
  @Module.finrank F M _ _ (Module.compHom M (PowerSeries.C (R := F)))

/-- Predicate that a `PowerSeries F`-module $M$ is finite-dimensional over $F$. -/
def IsFiniteDimF (F : Type u) [Field F] (M : Type v) [AddCommGroup M]
    [Module (PowerSeries F) M] : Prop :=
  @Module.Finite F M _ _ (Module.compHom M (PowerSeries.C (R := F)))

/-- Multiplication by `PowerSeries.X` as an $F$-linear endomorphism of a `PowerSeries F`-module
$M$ (with $F$-action via `PowerSeries.C`). -/
@[expose] noncomputable def smulXLin (F : Type u) [Field F] (M : Type v) [AddCommGroup M]
    [Module (PowerSeries F) M] :
    @Module.End F M _ _ (Module.compHom M (PowerSeries.C (R := F))) :=
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  { toFun := fun v ↦ (PowerSeries.X : PowerSeries F) • v
    map_add' := fun x y ↦ smul_add _ x y
    map_smul' := fun c x ↦ by
      change (PowerSeries.X : PowerSeries F) • (PowerSeries.C c • x) =
        PowerSeries.C c • ((PowerSeries.X : PowerSeries F) • x)
      rw [smul_smul, smul_smul, mul_comm] }

@[simp] theorem smulXLin_apply {F : Type u} [Field F] {M : Type v} [AddCommGroup M]
    [Module (PowerSeries F) M] (v : M) :
    smulXLin F M v = (PowerSeries.X : PowerSeries F) • v := rfl

private noncomputable def linearEquivRestrictF {F : Type u} [Field F] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module (PowerSeries F) M] [AddCommGroup N] [Module (PowerSeries F) N]
    (e : M ≃ₗ[PowerSeries F] N) :
    @LinearEquiv F F _ _ (RingHom.id F) (RingHom.id F) _ _ M N _ _
      (Module.compHom M (PowerSeries.C (R := F))) (Module.compHom N (PowerSeries.C (R := F))) :=
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  let _ : Module F N := Module.compHom N (PowerSeries.C (R := F))
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := fun c x ↦ e.map_smul (PowerSeries.C c) x }

private noncomputable def linearMapRestrictF {F : Type u} [Field F] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module (PowerSeries F) M] [AddCommGroup N] [Module (PowerSeries F) N]
    (f : M →ₗ[PowerSeries F] N) :
    @LinearMap F F _ _ (RingHom.id F) M N _ _
      (Module.compHom M (PowerSeries.C (R := F))) (Module.compHom N (PowerSeries.C (R := F))) :=
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  let _ : Module F N := Module.compHom N (PowerSeries.C (R := F))
  { toFun := f, map_add' := f.map_add, map_smul' := fun c x ↦ f.map_smul (PowerSeries.C c) x }

theorem finDimF_congr {F : Type u} [Field F] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module (PowerSeries F) M] [AddCommGroup N] [Module (PowerSeries F) N]
    (e : M ≃ₗ[PowerSeries F] N) : finDimF F M = finDimF F N := by
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  let _ : Module F N := Module.compHom N (PowerSeries.C (R := F))
  exact (linearEquivRestrictF e).finrank_eq

theorem isFiniteDimF_congr {F : Type u} [Field F] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module (PowerSeries F) M] [AddCommGroup N] [Module (PowerSeries F) N]
    (e : M ≃ₗ[PowerSeries F] N) : IsFiniteDimF F M ↔ IsFiniteDimF F N := by
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  let _ : Module F N := Module.compHom N (PowerSeries.C (R := F))
  exact ⟨fun h ↦ @Module.Finite.equiv F M N _ _ _ _ _ h (linearEquivRestrictF e),
    fun h ↦ @Module.Finite.equiv F N M _ _ _ _ _ h (linearEquivRestrictF e).symm⟩

theorem isFiniteDimF_of_surjective {F : Type u} [Field F] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module (PowerSeries F) M] [AddCommGroup N] [Module (PowerSeries F) N]
    (hM : IsFiniteDimF F M) (f : M →ₗ[PowerSeries F] N) (hf : Function.Surjective f) :
    IsFiniteDimF F N := by
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  let _ : Module F N := Module.compHom N (PowerSeries.C (R := F))
  have _ : Module.Finite F M := hM
  exact Module.Finite.of_surjective (linearMapRestrictF f) hf

theorem moduleFinite_powerSeries_of_isFiniteDimF {F : Type u} [Field F] {M : Type v}
    [AddCommGroup M] [Module (PowerSeries F) M] (hM : IsFiniteDimF F M) :
    Module.Finite (PowerSeries F) M := by
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  have _ : Module.Finite F M := hM
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := M)
  refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : x ∈ Submodule.span F (s : Set M) := by rw [hs]; trivial
  exact Submodule.span_induction (fun _ hy ↦ Submodule.subset_span hy) (zero_mem _)
    (fun _ _ _ _ hy hz ↦ add_mem hy hz)
    (fun c _ _ hy ↦ Submodule.smul_mem _ (PowerSeries.C c) hy) hx

theorem finite_of_isFiniteDimF {F : Type u} [Field F] [Finite F] {M : Type v}
    [AddCommGroup M] [Module (PowerSeries F) M] (hM : IsFiniteDimF F M) : Finite M := by
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  have _ : Module.Finite F M := hM
  exact Module.finite_of_finite F

private lemma smulXLin_pow_apply {F : Type u} [Field F] {M : Type v} [AddCommGroup M]
    [Module (PowerSeries F) M] (n : ℕ) (v : M) :
    let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
    (smulXLin F M ^ n) v = ((PowerSeries.X : PowerSeries F) ^ n) • v := by
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  dsimp only
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, smulXLin_apply, pow_succ', mul_smul]

private lemma aeval_smulXLin_apply {F : Type u} [Field F] {M : Type v} [AddCommGroup M]
    [Module (PowerSeries F) M] (p : Polynomial F) (v : M) :
    let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
    (Polynomial.aeval (smulXLin F M) p) v = (p : PowerSeries F) • v := by
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  dsimp only
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.coe_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, mul_apply_eq_comp, smulXLin_pow_apply,
      Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, mul_smul]
    rfl

/-- Multiplication by `PowerSeries.X` on any $F$-finite-dimensional `PowerSeries F`-module is
nilpotent. -/
theorem isNilpotent_smulX_of_isFiniteDimF {F : Type u} [Field F] {M : Type v}
    [AddCommGroup M] [Module (PowerSeries F) M] (hfin : IsFiniteDimF F M) :
    let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
    IsNilpotent (smulXLin F M) := by
  let _ : Module F M := Module.compHom M (PowerSeries.C (R := F))
  have _ : Module.Finite F M := hfin
  have _ : Module.Finite F (Module.End F M) := Module.Finite.linearMap F F M M
  obtain ⟨P, hPmonic, hPaeval⟩ := IsIntegral.of_finite F (smulXLin F M)
  let m : ℕ := P.natTrailingDegree
  let Q : Polynomial F :=
    ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (P.coeff (j + m))
  have hQcoeff : ∀ j : ℕ, Q.coeff j = P.coeff (j + m) := fun j ↦ by
    change Polynomial.lcoeff F j Q = P.coeff (j + m); rw [map_sum]
    by_cases hj : j < P.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
      · intro habs; exact absurd (Finset.mem_range.mpr hj) habs
    · rw [Finset.sum_eq_zero fun i hi ↦ by
          have hij : i ≠ j := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) (not_lt.mp hj))
          simp [Polynomial.coeff_monomial, hij]]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hPQ : Polynomial.X ^ m * Q = P := by
    ext k; rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hmk
    · rw [hQcoeff, Nat.sub_add_cancel hmk]
    · exact (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hmk)).symm
  have hQunit : IsUnit (Q : PowerSeries F) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, hQcoeff, zero_add]
    exact isUnit_iff_ne_zero.mpr (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hPmonic.ne_zero)
  obtain ⟨u, hu⟩ := hQunit
  refine ⟨m, LinearMap.ext fun v ↦ ?_⟩
  rw [LinearMap.zero_apply, smulXLin_pow_apply]
  have h0 : ((P : PowerSeries F) • v) = 0 := by
    rw [← aeval_smulXLin_apply P v, Polynomial.aeval_def, hPaeval, LinearMap.zero_apply]
  have hmul : (u : PowerSeries F) • (((PowerSeries.X : PowerSeries F) ^ m) • v) = 0 := by
    rw [hu, ← mul_smul, mul_comm (Q : PowerSeries F), ← Polynomial.coe_X, ← Polynomial.coe_pow,
      ← Polynomial.coe_mul, hPQ, h0]
  simpa [Units.smul_def, smul_smul] using congrArg (fun w : M ↦ (u⁻¹ : (PowerSeries F)ˣ) • w) hmul

private lemma aeval_eq_sum_range_of_pow_eq_zero {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {a : A} {m : ℕ} (hm : a ^ m = 0) (p : Polynomial F) :
    Polynomial.aeval a p = ∑ j ∈ Finset.range m, p.coeff j • a ^ j := by
  rw [Polynomial.aeval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right m _))]
  symm
  refine Finset.sum_subset (Finset.range_mono (le_max_left m _)) fun j _ hj ↦ ?_
  rw [pow_eq_zero_of_le (not_lt.mp (Finset.mem_range.not.mp hj)) hm, smul_zero]

/-- Ring homomorphism `PowerSeries F →+* A` evaluating a formal power series at a nilpotent element
`a : A` of an `F`-algebra `A`. -/
noncomputable def evalPowerSeriesOfNilpotent {F : Type u} {A : Type v} [Field F] [Ring A]
    [Algebra F A] {a : A} (ha : IsNilpotent a) : PowerSeries F →+* A where
  toFun f := Polynomial.aeval a (PowerSeries.trunc ha.choose f)
  map_one' := by
    have hspec : a ^ ha.choose = 0 := ha.choose_spec
    rcases hm : ha.choose with _ | m
    · rw [hm, pow_zero] at hspec
      have _ : Subsingleton A := subsingleton_of_zero_eq_one hspec.symm
      exact Subsingleton.elim _ _
    · rw [PowerSeries.trunc_one, map_one]
  map_mul' f g := by
    have hm : a ^ ha.choose = 0 := ha.choose_spec
    rw [← map_mul, aeval_eq_sum_range_of_pow_eq_zero hm, aeval_eq_sum_range_of_pow_eq_zero hm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < ha.choose := Finset.mem_range.mp hj
    rw [PowerSeries.coeff_trunc, ite_eq_left hjm, ← Polynomial.coeff_coe, Polynomial.coe_mul,
      ← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hjm]
  map_zero' := by simp
  map_add' f g := by simp

theorem evalPowerSeriesOfNilpotent_eq_sum {F : Type u} {A : Type v} [Field F] [Ring A]
    [Algebra F A] {a : A} (ha : IsNilpotent a) {n : ℕ} (hn : a ^ n = 0) (f : PowerSeries F) :
    evalPowerSeriesOfNilpotent ha f = ∑ j ∈ Finset.range n, (PowerSeries.coeff j f) • a ^ j := by
  let m := ha.choose
  have hm : a ^ m = 0 := ha.choose_spec
  change Polynomial.aeval a (PowerSeries.trunc m f) = _
  rw [aeval_eq_sum_range_of_pow_eq_zero hm,
    Finset.sum_congr rfl fun j hj ↦ by
      rw [PowerSeries.coeff_trunc, ite_eq_left (Finset.mem_range.mp hj)]]
  exact (Finset.sum_subset (Finset.range_mono (le_max_left m n)) fun j _ hj ↦ by
      rw [pow_eq_zero_of_le (not_lt.mp (Finset.mem_range.not.mp hj)) hm, smul_zero]).trans
    (Finset.sum_subset (Finset.range_mono (le_max_right m n)) fun j _ hj ↦ by
      rw [pow_eq_zero_of_le (not_lt.mp (Finset.mem_range.not.mp hj)) hn, smul_zero]).symm

@[simp] theorem evalPowerSeriesOfNilpotent_C {F : Type u} {A : Type v} [Field F] [Ring A]
    [Algebra F A] {a : A} (ha : IsNilpotent a) (c : F) :
    evalPowerSeriesOfNilpotent ha (PowerSeries.C c) = algebraMap F A c := by
  rw [evalPowerSeriesOfNilpotent_eq_sum ha (n := ha.choose + 1)
    (pow_eq_zero_of_le (Nat.le_add_right _ 1) ha.choose_spec), Finset.sum_eq_single 0]
  · simp [Algebra.algebraMap_eq_smul_one]
  · intro j _ hj0; rw [PowerSeries.coeff_C, ite_eq_right hj0, zero_smul]
  · intro habs; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) habs

@[simp] theorem evalPowerSeriesOfNilpotent_X {F : Type u} {A : Type v} [Field F] [Ring A]
    [Algebra F A] {a : A} (ha : IsNilpotent a) :
    evalPowerSeriesOfNilpotent ha (PowerSeries.X : PowerSeries F) = a := by
  rw [evalPowerSeriesOfNilpotent_eq_sum ha (n := ha.choose + 2)
    (pow_eq_zero_of_le (Nat.le_add_right _ 2) ha.choose_spec), Finset.sum_eq_single 1]
  · simp
  · intro j _ hj1; rw [PowerSeries.coeff_X (R := F), ite_eq_right hj1, zero_smul]
  · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs

/-- The canonical `PowerSeries F`-module structure on `Fin N → F` induced by a nilpotent matrix
`M : Matrix (Fin N) (Fin N) F`, with `PowerSeries.C c • v = c • v` and
`PowerSeries.X • v = M.mulVec v`. -/
@[instance_reducible] noncomputable def modulePowerSeriesOfNilpotent {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} (hM : IsNilpotent M) :
    Module (PowerSeries F) (Fin N → F) :=
  Module.compHom (Fin N → F)
    (Matrix.toLinAlgEquiv'.toRingHom.comp (evalPowerSeriesOfNilpotent hM))

theorem modulePowerSeriesOfNilpotent_smul {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} (hM : IsNilpotent M) {m : ℕ} (hm : M ^ m = 0)
    (f : PowerSeries F) (v : Fin N → F) :
    (modulePowerSeriesOfNilpotent hM).smul f v =
      (∑ j ∈ Finset.range m, (PowerSeries.coeff j f) • (M ^ j)).mulVec v := by
  change (evalPowerSeriesOfNilpotent hM f).mulVec v = _
  rw [evalPowerSeriesOfNilpotent_eq_sum hM hm f]

theorem modulePowerSeriesOfNilpotent_smul_C {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} (hM : IsNilpotent M) (c : F) (v : Fin N → F) :
    (modulePowerSeriesOfNilpotent hM).smul (PowerSeries.C c) v = c • v := by
  change (evalPowerSeriesOfNilpotent hM (PowerSeries.C c)).mulVec v = c • v
  rw [evalPowerSeriesOfNilpotent_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]

theorem modulePowerSeriesOfNilpotent_smul_X {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} (hM : IsNilpotent M) (v : Fin N → F) :
    (modulePowerSeriesOfNilpotent hM).smul PowerSeries.X v = M.mulVec v := by
  change (evalPowerSeriesOfNilpotent hM (PowerSeries.X : PowerSeries F)).mulVec v = M.mulVec v
  rw [evalPowerSeriesOfNilpotent_X]

theorem modulePowerSeriesOfNilpotent_compHom_C {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} (hM : IsNilpotent M) :
    (let _ : Module (PowerSeries F) (Fin N → F) := modulePowerSeriesOfNilpotent hM;
      Module.compHom (Fin N → F) (PowerSeries.C (R := F))) =
      (inferInstance : Module F (Fin N → F)) :=
  Module.ext' _ _ fun c v ↦ modulePowerSeriesOfNilpotent_smul_C hM c v

theorem isFiniteDimF_modulePowerSeriesOfNilpotent {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} (hM : IsNilpotent M) :
    @IsFiniteDimF F _ (Fin N → F) _ (modulePowerSeriesOfNilpotent hM) := by
  unfold IsFiniteDimF; rw [modulePowerSeriesOfNilpotent_compHom_C hM]; infer_instance

theorem finDimF_modulePowerSeriesOfNilpotent {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} (hM : IsNilpotent M) :
    @finDimF F _ (Fin N → F) _ (modulePowerSeriesOfNilpotent hM) = N := by
  unfold finDimF; rw [modulePowerSeriesOfNilpotent_compHom_C hM]; exact Module.finrank_fin_fun F

/-- Two `PowerSeries F`-module structures on an $F$-finite-dimensional space that agree on
`PowerSeries.C` and `PowerSeries.X` are equal. -/
theorem modulePowerSeries_eq_of_smulX_eq {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] (m₁ m₂ : Module (PowerSeries F) V)
    (hfin : @IsFiniteDimF F _ V _ m₁)
    (hC : ∀ (c : F) (v : V), m₁.smul (PowerSeries.C c) v = m₂.smul (PowerSeries.C c) v)
    (hX : ∀ v : V, m₁.smul PowerSeries.X v = m₂.smul PowerSeries.X v) :
    m₁ = m₂ := by
  have hone₁ (v : V) : m₁.smul 1 v = v := m₁.one_smul v
  have hone₂ (v : V) : m₂.smul 1 v = v := m₂.one_smul v
  have hmul₁ (a b : PowerSeries F) (v : V) : m₁.smul (a * b) v = m₁.smul a (m₁.smul b v) :=
    m₁.mul_smul a b v
  have hmul₂ (a b : PowerSeries F) (v : V) : m₂.smul (a * b) v = m₂.smul a (m₂.smul b v) :=
    m₂.mul_smul a b v
  have hadd₁ (a b : PowerSeries F) (v : V) : m₁.smul (a + b) v = m₁.smul a v + m₁.smul b v :=
    m₁.add_smul a b v
  have hadd₂ (a b : PowerSeries F) (v : V) : m₂.smul (a + b) v = m₂.smul a v + m₂.smul b v :=
    m₂.add_smul a b v
  have hXpow : ∀ (n : ℕ) (v : V),
      m₁.smul ((PowerSeries.X : PowerSeries F) ^ n) v =
        m₂.smul ((PowerSeries.X : PowerSeries F) ^ n) v := fun n ↦ by
    induction n with
    | zero => intro v; rw [pow_zero, hone₁, hone₂]
    | succ n ih => intro v; rw [pow_succ', hmul₁, hmul₂, ih, hX]
  have hpoly : ∀ (p : Polynomial F) (v : V),
      m₁.smul (p : PowerSeries F) v = m₂.smul (p : PowerSeries F) v := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro v; rw [Polynomial.coe_add, hadd₁, hadd₂, hp, hq]
    | monomial n c =>
      intro v
      rw [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, hmul₁, hmul₂, hXpow, hC]
  obtain ⟨n, hn⟩ := @isNilpotent_smulX_of_isFiniteDimF F _ V _ m₁ hfin
  have hkill₁ : ∀ v : V, m₁.smul ((PowerSeries.X : PowerSeries F) ^ n) v = 0 := fun v ↦
    (@smulXLin_pow_apply F _ V _ m₁ n v).symm.trans (by rw [hn]; rfl)
  have hkill₂ : ∀ v : V, m₂.smul ((PowerSeries.X : PowerSeries F) ^ n) v = 0 := fun v ↦ by
    rw [← hXpow n v, hkill₁ v]
  refine Module.ext' m₁ m₂ fun f v ↦ ?_
  change m₁.smul f v = m₂.smul f v
  rw [PowerSeries.eq_X_pow_mul_shift_add_trunc n f, hadd₁, hadd₂, hmul₁, hmul₂,
    hkill₁, hkill₂, zero_add, zero_add, hpoly]

private lemma linearMapPowerSeries_smul_of_comm_smulX {F : Type u} [Field F]
    {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
    [Module (PowerSeries F) M] [Module (PowerSeries F) N]
    (hfin : IsFiniteDimF F M) (φ : M →+ N)
    (hC : ∀ (c : F) (x : M), φ (PowerSeries.C c • x) = PowerSeries.C c • φ x)
    (hX : ∀ x : M, φ ((PowerSeries.X : PowerSeries F) • x) =
      (PowerSeries.X : PowerSeries F) • φ x) :
    ∀ (f : PowerSeries F) (x : M), φ (f • x) = f • φ x := by
  have hXpow : ∀ (n : ℕ) (x : M),
      φ (((PowerSeries.X : PowerSeries F) ^ n) • x) =
        ((PowerSeries.X : PowerSeries F) ^ n) • φ x := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', mul_smul, mul_smul, hX, ih]
  have hpoly : ∀ (p : Polynomial F) (x : M),
      φ ((p : PowerSeries F) • x) = (p : PowerSeries F) • φ x := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro x; rw [Polynomial.coe_add, add_smul, add_smul, map_add, hp, hq]
    | monomial n c =>
      intro x
      rw [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, mul_smul, mul_smul, hC,
        hXpow]
  obtain ⟨n, hn⟩ := isNilpotent_smulX_of_isFiniteDimF hfin
  have hkillM : ∀ x : M, ((PowerSeries.X : PowerSeries F) ^ n) • x = 0 := fun x ↦
    (smulXLin_pow_apply (F := F) n x).symm.trans (by rw [hn]; rfl)
  intro f x
  rw [PowerSeries.eq_X_pow_mul_shift_add_trunc n f, add_smul, add_smul, map_add, mul_smul,
    hkillM, map_zero, zero_add]
  have hkillN : ((PowerSeries.X : PowerSeries F) ^ n *
      PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) f) • φ x = 0 := by
    rw [mul_comm, mul_smul, ← hXpow, hkillM, map_zero, smul_zero]
  rw [hkillN, zero_add, hpoly]

end PowerSeriesModules

/-! ### 2. Parabolic Subalgebra, Parabolic Subgroup, and Flag Parametrization -/

section ParabolicModel

/-- Block-lower-triangular $N \times N$ matrices (`Mat_{n_1,...,n_k}(F)`) with block sizes
`dims : Fin k → ℕ` and $N = \sum_j \text{dims}(j)$. -/
abbrev ParabolicMat (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) :=
  {M : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F //
    M.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf dims)}

/-- The parabolic subgroup `GL_{n_1,...,n_k}(F)` of invertible block-lower-triangular matrices. -/
@[ext]
structure ParabolicGL (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) where
  /-- Underlying $N \times N$ matrix. -/
  val : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F
  /-- Block-lower-triangularity along `Matrix.blockOf dims`. -/
  blockTriangular : val.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf dims)
  /-- Invertibility of the underlying matrix. -/
  isUnit : IsUnit val

/-- Nilpotent block-lower-triangular matrices `Nilp_{n_1,...,n_k}(F)`. -/
@[ext]
structure ParabolicNilp (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) where
  /-- Underlying $N \times N$ matrix. -/
  val : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F
  /-- Block-lower-triangularity along `Matrix.blockOf dims`. -/
  blockTriangular : val.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf dims)
  /-- Nilpotency of the underlying matrix. -/
  isNilpotent : IsNilpotent val

/-- Canonical equivalence between `ParabolicGL F dims` and the subtype of invertible
block-lower-triangular matrices. -/
def ParabolicGL.equivSubtype (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) :
    ParabolicGL F dims ≃
      {P : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F //
        P.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf dims) ∧ IsUnit P} where
  toFun P := ⟨P.val, P.blockTriangular, P.isUnit⟩
  invFun P := ⟨P.1, P.2.1, P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence between `ParabolicNilp F dims` and the subtype of nilpotent
block-lower-triangular matrices. -/
def ParabolicNilp.equivSubtype (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) :
    ParabolicNilp F dims ≃
      {M : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F //
        M.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf dims) ∧ IsNilpotent M} where
  toFun M := ⟨M.val, M.blockTriangular, M.isNilpotent⟩
  invFun M := ⟨M.1, M.2.1, M.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group instance on the parabolic subgroup `ParabolicGL F dims` under matrix multiplication. -/
noncomputable instance instGroupParabolicGL (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) :
    Group (ParabolicGL F dims) where
  one := ⟨1, Matrix.blockTriangular_one, isUnit_one⟩
  mul P Q := ⟨P.val * Q.val, P.blockTriangular.mul Q.blockTriangular, P.isUnit.mul Q.isUnit⟩
  inv P :=
    have hdet : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit
    let _ : Invertible P.val := Matrix.invertibleOfIsUnitDet P.val hdet
    ⟨P.val⁻¹, Matrix.blockTriangular_inv_of_blockTriangular P.blockTriangular,
      ⟨⟨P.val⁻¹, P.val, Matrix.nonsing_inv_mul P.val hdet, Matrix.mul_nonsing_inv P.val hdet⟩,
        rfl⟩⟩
  mul_assoc _ _ _ := ParabolicGL.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := ParabolicGL.ext (Matrix.one_mul _)
  mul_one _ := ParabolicGL.ext (Matrix.mul_one _)
  inv_mul_cancel P :=
    ParabolicGL.ext
      (Matrix.nonsing_inv_mul P.val ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit))

@[simp] theorem ParabolicGL.one_val {F : Type u} [Field F] {k : ℕ} {dims : Fin k → ℕ} :
    (1 : ParabolicGL F dims).val = 1 := rfl

@[simp] theorem ParabolicGL.mul_val {F : Type u} [Field F] {k : ℕ} {dims : Fin k → ℕ}
    (P Q : ParabolicGL F dims) : (P * Q).val = P.val * Q.val := rfl

@[simp] theorem ParabolicGL.inv_val {F : Type u} [Field F] {k : ℕ} {dims : Fin k → ℕ}
    (P : ParabolicGL F dims) : (P⁻¹).val = P.val⁻¹ := rfl

theorem ParabolicGL.mul_inv_val {F : Type u} [Field F] {k : ℕ} {dims : Fin k → ℕ}
    (P : ParabolicGL F dims) : P.val * P.val⁻¹ = 1 :=
  Matrix.mul_nonsing_inv P.val ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit)

theorem ParabolicGL.inv_mul_val {F : Type u} [Field F] {k : ℕ} {dims : Fin k → ℕ}
    (P : ParabolicGL F dims) : P.val⁻¹ * P.val = 1 :=
  Matrix.nonsing_inv_mul P.val ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit)

instance instFiniteParabolicGL (F : Type u) [Field F] [Finite F] {k : ℕ} (dims : Fin k → ℕ) :
    Finite (ParabolicGL F dims) :=
  Finite.of_equiv _ (ParabolicGL.equivSubtype F dims).symm

instance instFiniteParabolicNilp (F : Type u) [Field F] [Finite F] {k : ℕ} (dims : Fin k → ℕ) :
    Finite (ParabolicNilp F dims) :=
  Finite.of_equiv _ (ParabolicNilp.equivSubtype F dims).symm

/-- Conjugation action `P • M = P * M * P⁻¹` of `ParabolicGL F dims` on `ParabolicNilp F dims`. -/
noncomputable instance instMulActionParabolicGLParabolicNilp (F : Type u) [Field F] {k : ℕ}
    (dims : Fin k → ℕ) : MulAction (ParabolicGL F dims) (ParabolicNilp F dims) where
  smul P M :=
    ⟨P.val * M.val * P.val⁻¹, (P.blockTriangular.mul M.blockTriangular).mul (P⁻¹).blockTriangular,
      by
        obtain ⟨n, hn⟩ := M.isNilpotent
        refine ⟨n, ?_⟩
        have hpow : ∀ r : ℕ, (P.val * M.val * P.val⁻¹) ^ r = P.val * M.val ^ r * P.val⁻¹ := by
          intro r
          induction r with
          | zero => simp [ParabolicGL.mul_inv_val]
          | succ r ih =>
            rw [pow_succ, ih, pow_succ]
            calc P.val * M.val ^ r * P.val⁻¹ * (P.val * M.val * P.val⁻¹)
                = P.val * M.val ^ r * (P.val⁻¹ * P.val) * M.val * P.val⁻¹ := by
                    simp [Matrix.mul_assoc]
              _ = P.val * (M.val ^ r * M.val) * P.val⁻¹ := by
                    rw [ParabolicGL.inv_mul_val]; simp [Matrix.mul_assoc]
        rw [hpow n, hn, Matrix.mul_zero, Matrix.zero_mul]⟩
  one_smul M := ParabolicNilp.ext (by
    change (1 : Matrix _ _ F) * M.val * (1 : Matrix _ _ F)⁻¹ = M.val
    have h1 := ParabolicGL.mul_inv_val (1 : ParabolicGL F dims)
    rw [ParabolicGL.one_val, Matrix.one_mul] at h1
    rw [h1, Matrix.one_mul, Matrix.mul_one])
  mul_smul P Q M := ParabolicNilp.ext (by
    change (P * Q).val * M.val * ((P * Q)⁻¹).val = P.val * (Q.val * M.val * Q.val⁻¹) * P.val⁻¹
    rw [mul_inv_rev, ParabolicGL.mul_val, ParabolicGL.mul_val, ParabolicGL.inv_val,
      ParabolicGL.inv_val]
    simp [Matrix.mul_assoc])

@[simp] theorem parabolicGL_smul_val {F : Type u} [Field F] {k : ℕ} {dims : Fin k → ℕ}
    (P : ParabolicGL F dims) (M : ParabolicNilp F dims) :
    (P • M).val = P.val * M.val * P.val⁻¹ := rfl

/-- Standard coordinate kernel subspace $W_i \le F^N$ consisting of vectors vanishing on the first
$i$ coordinate blocks (`(Matrix.blockOf dims m).1 < i.1`). -/
def coordKer (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) (i : Fin (k + 1)) :
    Submodule F (Fin (∑ j : Fin k, dims j) → F) where
  carrier := {v | ∀ m, (Matrix.blockOf dims m).1 < i.1 → v m = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb m hm := by simp [ha m hm, hb m hm]
  smul_mem' c _ hv m hm := by simp [hv m hm]

@[simp] theorem mem_coordKer {F : Type u} [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (i : Fin (k + 1)) (v : Fin (∑ j : Fin k, dims j) → F) :
    v ∈ coordKer F dims i ↔ ∀ m, (Matrix.blockOf dims m).1 < i.1 → v m = 0 := Iff.rfl

theorem coordKer_zero (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) :
    coordKer F dims 0 = ⊤ := by ext v; simp

theorem coordKer_last (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) :
    coordKer F dims (Fin.last k) = ⊥ := by
  ext v; simp only [mem_coordKer, Submodule.mem_bot, Fin.val_last]
  exact ⟨fun h ↦ funext fun m ↦ h m (Matrix.blockOf dims m).2, fun h m _ ↦ by simp [h]⟩

theorem coordKer_antitone (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) :
    Antitone (coordKer F dims) := fun _ _ hij _ hv m hm ↦ hv m (lt_of_lt_of_le hm hij)

/-- A matrix `M` is block-lower-triangular with block sizes `dims` iff `M.mulVec` preserves every
standard coordinate kernel subspace `coordKer F dims i`. -/
theorem blockTriangular_toDual_blockOf_iff_mapsTo_coordKer {F : Type u} [Field F] {k : ℕ}
    (dims : Fin k → ℕ)
    (M : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F) :
    M.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf dims) ↔
      ∀ (i : Fin (k + 1)) (v : Fin (∑ j : Fin k, dims j) → F),
        v ∈ coordKer F dims i → M.mulVec v ∈ coordKer F dims i := by
  rw [Matrix.blockTriangular_toDual_blockOf_iff]
  constructor
  · intro hBT i v hv r hr
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : (Matrix.blockOf dims c).1 < i.1
    · rw [hv c hc, mul_zero]
    · rw [hBT (Fin.lt_def.mpr (lt_of_lt_of_le hr (not_lt.mp hc))), zero_mul]
  · intro hinv r c hrc
    let i : Fin (k + 1) := (Matrix.blockOf dims c).castSucc
    have hv : Pi.single c (1 : F) ∈ coordKer F dims i := fun m hm ↦
      Pi.single_eq_of_ne (fun h ↦ by subst h; exact lt_irrefl _ hm) 1
    simpa [Matrix.mulVec_single] using hinv i (Pi.single c 1) hv r (Fin.lt_def.mp hrc)

private lemma finrank_quot_coordKer (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (i : Fin (k + 1)) :
    Module.finrank F ((Fin (∑ j : Fin k, dims j) → F) ⧸ coordKer F dims i) =
      Fintype.card {m : Fin (∑ j : Fin k, dims j) // (Matrix.blockOf dims m).1 < i.1} := by
  let proj : (Fin (∑ j : Fin k, dims j) → F) →ₗ[F]
      ({m : Fin (∑ j : Fin k, dims j) // (Matrix.blockOf dims m).1 < i.1} → F) :=
    { toFun := fun v m ↦ v m.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker proj = coordKer F dims i := by
    ext v; simp only [LinearMap.mem_ker, mem_coordKer, proj, LinearMap.coe_mk, AddHom.coe_mk,
      funext_iff, Pi.zero_apply, Subtype.forall]
  have hsurj : Function.Surjective proj := fun w ↦ by
    classical
    exact ⟨fun m ↦ if h : (Matrix.blockOf dims m).1 < i.1 then w ⟨m, h⟩ else 0,
      funext fun ⟨m, hm⟩ ↦ by simp [proj, hm]⟩
  rw [((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (proj.quotKerEquivOfSurjective hsurj)).finrank_eq, Module.finrank_fintype_fun_eq_card]

private lemma finrank_quot_coordKer_step (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (j : Fin k) :
    Module.finrank F ((Fin (∑ l : Fin k, dims l) → F) ⧸ coordKer F dims j.succ) =
      Module.finrank F ((Fin (∑ l : Fin k, dims l) → F) ⧸ coordKer F dims j.castSucc) +
        dims j := by
  rw [finrank_quot_coordKer, finrank_quot_coordKer, ← Matrix.card_subtype_blockOf_eq dims j]
  let e : {m : Fin (∑ l : Fin k, dims l) // (Matrix.blockOf dims m).1 < j.succ.1} ≃
      {m : Fin (∑ l : Fin k, dims l) // (Matrix.blockOf dims m).1 < j.castSucc.1} ⊕
        {m : Fin (∑ l : Fin k, dims l) // Matrix.blockOf dims m = j} :=
    { toFun := fun ⟨m, hm⟩ ↦
        if h : (Matrix.blockOf dims m).1 < j.1 then Sum.inl ⟨m, h⟩
        else Sum.inr ⟨m, Fin.ext (by have h1 : (Matrix.blockOf dims m).1 < j.1 + 1 := hm; omega)⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨m, hm⟩ => ⟨m, Nat.lt_succ_of_lt hm⟩
        | Sum.inr ⟨m, hm⟩ => ⟨m, by rw [hm]; exact Nat.lt_succ_self _⟩
      left_inv := fun ⟨m, hm⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact dite_eq_left hm
        · exact dite_eq_right (by rw [hm]; exact lt_irrefl _) }
  rw [Fintype.card_congr e, Fintype.card_sum]

/-- Tagged copy of `Fin N → F` carrying the canonical `PowerSeries F`-module structure induced by
a nilpotent matrix `M`, avoiding typeclass clashes between distinct matrices on `Fin N → F`. -/
@[ext]
structure NilpMod {F : Type u} [Field F] {N : ℕ} (M : Matrix (Fin N) (Fin N) F)
    (_hM : IsNilpotent M) where
  /-- Underlying coordinate vector in `Fin N → F`. -/
  val : Fin N → F

instance instAddCommGroupNilpMod {F : Type u} [Field F] {N : ℕ} {M : Matrix (Fin N) (Fin N) F}
    {hM : IsNilpotent M} : AddCommGroup (NilpMod M hM) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := NilpMod.ext (add_assoc _ _ _)
  zero_add _ := NilpMod.ext (zero_add _)
  add_zero _ := NilpMod.ext (add_zero _)
  add_comm _ _ := NilpMod.ext (add_comm _ _)
  sub_eq_add_neg _ _ := NilpMod.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := NilpMod.ext (neg_add_cancel _)
  nsmul_zero _ := NilpMod.ext (zero_nsmul _)
  nsmul_succ _ _ := NilpMod.ext (succ_nsmul _ _)
  zsmul_zero' _ := NilpMod.ext (zero_zsmul _)
  zsmul_succ' n x := NilpMod.ext (by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := NilpMod.ext (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])

noncomputable instance instModulePowerSeriesNilpMod {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} {hM : IsNilpotent M} :
    Module (PowerSeries F) (NilpMod M hM) where
  smul f x := ⟨(modulePowerSeriesOfNilpotent hM).smul f x.val⟩
  one_smul x := NilpMod.ext ((modulePowerSeriesOfNilpotent hM).one_smul x.val)
  mul_smul f g x := NilpMod.ext ((modulePowerSeriesOfNilpotent hM).mul_smul f g x.val)
  smul_zero f := NilpMod.ext ((modulePowerSeriesOfNilpotent hM).smul_zero f)
  smul_add f x y := NilpMod.ext ((modulePowerSeriesOfNilpotent hM).smul_add f x.val y.val)
  add_smul f g x := NilpMod.ext ((modulePowerSeriesOfNilpotent hM).add_smul f g x.val)
  zero_smul x := NilpMod.ext ((modulePowerSeriesOfNilpotent hM).zero_smul x.val)

@[simp] private lemma NilpMod.smul_C_val {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} {hM : IsNilpotent M} (c : F) (x : NilpMod M hM) :
    (PowerSeries.C c • x).val = c • x.val :=
  modulePowerSeriesOfNilpotent_smul_C hM c x.val

@[simp] private lemma NilpMod.smul_X_val {F : Type u} [Field F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) F} {hM : IsNilpotent M} (x : NilpMod M hM) :
    ((PowerSeries.X : PowerSeries F) • x).val = M.mulVec x.val :=
  modulePowerSeriesOfNilpotent_smul_X hM x.val

private lemma isFiniteDimF_nilpMod {F : Type u} [Field F] {N : ℕ} {M : Matrix (Fin N) (Fin N) F}
    (hM : IsNilpotent M) : IsFiniteDimF F (NilpMod M hM) := by
  let _ : Module F (NilpMod M hM) := Module.compHom (NilpMod M hM) (PowerSeries.C (R := F))
  let e : (Fin N → F) ≃ₗ[F] NilpMod M hM :=
    { toFun := NilpMod.mk, invFun := NilpMod.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun c v ↦ NilpMod.ext (NilpMod.smul_C_val c ⟨v⟩).symm }
  exact Module.Finite.equiv e

/-- The standard coordinate kernel $W_i$ as a `PowerSeries F`-submodule of `NilpMod M.val`. -/
noncomputable def coordKerPS (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) (i : Fin (k + 1)) :
    Submodule (PowerSeries F) (NilpMod M.val M.isNilpotent) where
  carrier := {x | x.val ∈ coordKer F dims i}
  zero_mem' := (coordKer F dims i).zero_mem
  add_mem' ha hb := (coordKer F dims i).add_mem ha hb
  smul_mem' f x hx := by
    obtain ⟨n, hn⟩ := M.isNilpotent
    change (modulePowerSeriesOfNilpotent M.isNilpotent).smul f x.val ∈ coordKer F dims i
    rw [modulePowerSeriesOfNilpotent_smul M.isNilpotent hn f x.val, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [Matrix.smul_mulVec]
    refine Submodule.smul_mem _ _ ?_
    have hpow : ∀ r : ℕ, (M.val ^ r).mulVec x.val ∈ coordKer F dims i := fun r ↦ by
      induction r with
      | zero => simpa using hx
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact (blockTriangular_toDual_blockOf_iff_mapsTo_coordKer dims M.val).mp
          M.blockTriangular i _ ih
    exact hpow r

private lemma coordKerPS_zero (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) : coordKerPS F dims M 0 = ⊤ := by
  ext x; change x.val ∈ coordKer F dims 0 ↔ True; rw [coordKer_zero]; simp

private lemma coordKerPS_last (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) : coordKerPS F dims M (Fin.last k) = ⊥ := by
  ext x; change x.val ∈ coordKer F dims (Fin.last k) ↔ x = 0
  rw [coordKer_last, Submodule.mem_bot, NilpMod.ext_iff]; rfl

private lemma coordKerPS_antitone (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) {i j : Fin (k + 1)} (hij : i ≤ j) :
    coordKerPS F dims M j ≤ coordKerPS F dims M i := fun _ hx ↦ coordKer_antitone F dims hij hx

/-- The canonical $k$-surjective flag of `PowerSeries F`-modules associated to a nilpotent
block-lower-triangular matrix `M : ParabolicNilp F dims`. -/
noncomputable def flagOfParabolicNilp (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) : SurjFlag.{u, u} (PowerSeries F) k where
  obj i := NilpMod M.val M.isNilpotent ⧸ coordKerPS F dims M i
  addCommGroup _ := inferInstance
  module _ := inferInstance
  finite i :=
    moduleFinite_powerSeries_of_isFiniteDimF
      (isFiniteDimF_of_surjective (isFiniteDimF_nilpMod M.isNilpotent)
        (coordKerPS F dims M i).mkQ (Submodule.mkQ_surjective _))
  subsingleton_zero := by
    rw [coordKerPS_zero F dims M]
    exact ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective ⊤ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective ⊤ y
      exact (Submodule.Quotient.eq ⊤).mpr trivial⟩
  map j := Submodule.factor (coordKerPS_antitone F dims M (Fin.castSucc_le_succ j))
  surjective _ := Submodule.factor_surjective _

private lemma flagOfParabolicNilp_compMap (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) {i j : Fin (k + 1)} (hij : i ≤ j) :
    (flagOfParabolicNilp F dims M).compMap hij =
      Submodule.factor (coordKerPS_antitone F dims M hij) := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    obtain rfl : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hij)
    apply LinearMap.ext; intro x; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [SurjFlag.compMap_refl]; rfl
  | succ j ih =>
    by_cases hEq : i.1 = j + 1
    · obtain rfl : i = ⟨j + 1, hj⟩ := Fin.ext hEq
      apply LinearMap.ext; intro x; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [SurjFlag.compMap_refl]; rfl
    · have hile : i ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Nat.le_of_lt_succ (lt_of_le_of_ne hij hEq)
      have h1 := (flagOfParabolicNilp F dims M).compMap_succ
        (m := (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin k)) hile
      rw [h1, ih (Nat.lt_of_succ_lt hj) hile]
      apply LinearMap.ext; intro x; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl

private lemma flagOfParabolicNilp_toObj (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) (i : Fin (k + 1)) :
    (flagOfParabolicNilp F dims M).toObj i =
      Submodule.factor (coordKerPS_antitone F dims M (Fin.le_last i)) := by
  rw [SurjFlag.toObj_def, flagOfParabolicNilp_compMap]

private noncomputable def flagOfParabolicNilpLastEquiv (F : Type u) [Field F] {k : ℕ}
    (dims : Fin k → ℕ) (M : ParabolicNilp F dims) :
    NilpMod M.val M.isNilpotent ≃ₗ[PowerSeries F]
      (flagOfParabolicNilp F dims M).obj (Fin.last k) :=
  (Submodule.quotEquivOfEqBot (coordKerPS F dims M (Fin.last k)) (coordKerPS_last F dims M)).symm

private lemma flagOfParabolicNilp_toObj_lastEquiv_eq_zero_iff (F : Type u) [Field F] {k : ℕ}
    (dims : Fin k → ℕ) (M : ParabolicNilp F dims) (i : Fin (k + 1))
    (x : NilpMod M.val M.isNilpotent) :
    (flagOfParabolicNilp F dims M).toObj i (flagOfParabolicNilpLastEquiv F dims M x) = 0 ↔
      x.val ∈ coordKer F dims i := by
  rw [flagOfParabolicNilp_toObj F dims M i]
  exact Submodule.Quotient.mk_eq_zero (coordKerPS F dims M i)

theorem flagOfParabolicNilp_isFiniteDimF (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) :
    IsFiniteDimF F ((flagOfParabolicNilp F dims M).obj (Fin.last k)) :=
  (isFiniteDimF_congr (flagOfParabolicNilpLastEquiv F dims M)).mp
    (isFiniteDimF_nilpMod M.isNilpotent)

private lemma flagOfParabolicNilp_finDimF_obj (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) (i : Fin (k + 1)) :
    finDimF F ((flagOfParabolicNilp F dims M).obj i) =
      Module.finrank F ((Fin (∑ j : Fin k, dims j) → F) ⧸ coordKer F dims i) := by
  let _ : Module F ((flagOfParabolicNilp F dims M).obj i) :=
    Module.compHom _ (PowerSeries.C (R := F))
  let fwd : ((Fin (∑ j : Fin k, dims j) → F) ⧸ coordKer F dims i) →ₗ[F]
      (flagOfParabolicNilp F dims M).obj i :=
    Submodule.liftQ (coordKer F dims i)
      { toFun := fun v ↦
          (Submodule.Quotient.mk (NilpMod.mk v) : (flagOfParabolicNilp F dims M).obj i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c v ↦ by
          change (Submodule.Quotient.mk (NilpMod.mk (c • v)) :
              (flagOfParabolicNilp F dims M).obj i) =
            (PowerSeries.C c : PowerSeries F) • Submodule.Quotient.mk (NilpMod.mk v)
          rw [← Submodule.Quotient.mk_smul]
          exact congrArg Submodule.Quotient.mk (NilpMod.ext (NilpMod.smul_C_val c ⟨v⟩).symm) }
      fun v hv ↦ (Submodule.Quotient.mk_eq_zero (coordKerPS F dims M i)).mpr hv
  have hbij : Function.Bijective fwd := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h0 : (Submodule.Quotient.mk (NilpMod.mk u - NilpMod.mk v) :
          (flagOfParabolicNilp F dims M).obj i) = 0 := by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]; exact hxy
      exact (Submodule.Quotient.eq (coordKer F dims i)).mpr
        ((Submodule.Quotient.mk_eq_zero (coordKerPS F dims M i)).mp h0)
    · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (coordKerPS F dims M i) y
      exact ⟨Submodule.Quotient.mk u.val, rfl⟩
  exact (LinearEquiv.ofBijective fwd hbij).symm.finrank_eq

theorem flagOfParabolicNilp_dimVec_step (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (M : ParabolicNilp F dims) (j : Fin k) :
    finDimF F ((flagOfParabolicNilp F dims M).obj j.succ) -
      finDimF F ((flagOfParabolicNilp F dims M).obj j.castSucc) = dims j := by
  rw [flagOfParabolicNilp_finDimF_obj, flagOfParabolicNilp_finDimF_obj,
    finrank_quot_coordKer_step F dims j, Nat.add_sub_cancel_left]

private noncomputable def nilpModLinearMap {F : Type u} [Field F] {N : ℕ}
    {M₁ M₂ : Matrix (Fin N) (Fin N) F} {h₁ : IsNilpotent M₁} {h₂ : IsNilpotent M₂}
    (P : Matrix (Fin N) (Fin N) F) (hcomm : P * M₁ = M₂ * P) :
    NilpMod M₁ h₁ →ₗ[PowerSeries F] NilpMod M₂ h₂ :=
  let φ : NilpMod M₁ h₁ →+ NilpMod M₂ h₂ :=
    { toFun := fun x ↦ ⟨P.mulVec x.val⟩
      map_zero' := NilpMod.ext (Matrix.mulVec_zero P)
      map_add' := fun x y ↦ NilpMod.ext (P.mulVec_add x.val y.val) }
  { toFun := φ, map_add' := φ.map_add,
    map_smul' := fun f x ↦ linearMapPowerSeries_smul_of_comm_smulX (isFiniteDimF_nilpMod h₁) φ
      (fun c y ↦ NilpMod.ext (by
        change P.mulVec (PowerSeries.C c • y).val = (PowerSeries.C c • φ y).val
        rw [NilpMod.smul_C_val, NilpMod.smul_C_val, Matrix.mulVec_smul]; rfl))
      (fun y ↦ NilpMod.ext (by
        change P.mulVec ((PowerSeries.X : PowerSeries F) • y).val =
          ((PowerSeries.X : PowerSeries F) • φ y).val
        rw [NilpMod.smul_X_val, NilpMod.smul_X_val]
        change P.mulVec (M₁.mulVec y.val) = M₂.mulVec (P.mulVec y.val)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]))
      f x }

private noncomputable def surjFlagEquivOfParabolicGL {F : Type u} [Field F] {k : ℕ}
    {dims : Fin k → ℕ} {M₁ M₂ : ParabolicNilp F dims} (P : ParabolicGL F dims)
    (hPM : P • M₁ = M₂) :
    SurjFlagEquiv (flagOfParabolicNilp F dims M₁) (flagOfParabolicNilp F dims M₂) :=
  have hcomm : P.val * M₁.val = M₂.val * P.val := by
    have hval : P.val * M₁.val * P.val⁻¹ = M₂.val := congrArg ParabolicNilp.val hPM
    rw [← hval, Matrix.mul_assoc, ParabolicGL.inv_mul_val, Matrix.mul_one]
  have hcommInv : P.val⁻¹ * M₂.val = M₁.val * P.val⁻¹ := by
    calc P.val⁻¹ * M₂.val = P.val⁻¹ * (M₂.val * P.val) * P.val⁻¹ := by
          simp [Matrix.mul_assoc, ParabolicGL.mul_inv_val]
      _ = P.val⁻¹ * (P.val * M₁.val) * P.val⁻¹ := by rw [← hcomm]
      _ = M₁.val * P.val⁻¹ := by simp [← Matrix.mul_assoc, ParabolicGL.inv_mul_val]
  let fwdLin := nilpModLinearMap (h₁ := M₁.isNilpotent) (h₂ := M₂.isNilpotent) P.val hcomm
  let invLin := nilpModLinearMap (h₁ := M₂.isNilpotent) (h₂ := M₁.isNilpotent) P.val⁻¹ hcommInv
  have hmaps : ∀ i, coordKerPS F dims M₁ i ≤ (coordKerPS F dims M₂ i).comap fwdLin := fun i x hx ↦
    (blockTriangular_toDual_blockOf_iff_mapsTo_coordKer dims P.val).mp P.blockTriangular i x.val hx
  have hmapsInv : ∀ i, coordKerPS F dims M₂ i ≤ (coordKerPS F dims M₁ i).comap invLin :=
    fun i x hx ↦ (blockTriangular_toDual_blockOf_iff_mapsTo_coordKer dims P.val⁻¹).mp
      (P⁻¹).blockTriangular i x.val hx
  { equiv := fun i ↦
      LinearEquiv.ofLinearMap
        (Submodule.mapQ (coordKerPS F dims M₁ i) (coordKerPS F dims M₂ i) fwdLin (hmaps i))
        (Submodule.mapQ (coordKerPS F dims M₂ i) (coordKerPS F dims M₁ i) invLin (hmapsInv i))
        (LinearMap.ext fun y ↦ by
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (coordKerPS F dims M₂ i) y
          change (Submodule.Quotient.mk (NilpMod.mk (P.val.mulVec (P.val⁻¹.mulVec v.val))) :
              (flagOfParabolicNilp F dims M₂).obj i) = Submodule.Quotient.mk v
          rw [Matrix.mulVec_mulVec, ParabolicGL.mul_inv_val, Matrix.one_mulVec])
        (LinearMap.ext fun x ↦ by
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (coordKerPS F dims M₁ i) x
          change (Submodule.Quotient.mk (NilpMod.mk (P.val⁻¹.mulVec (P.val.mulVec v.val))) :
              (flagOfParabolicNilp F dims M₁).obj i) = Submodule.Quotient.mk v
          rw [Matrix.mulVec_mulVec, ParabolicGL.inv_mul_val, Matrix.one_mulVec])
    comm := fun j x ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (coordKerPS F dims M₁ j.succ) x; rfl }

private noncomputable def parabolicGLOfSurjFlagEquiv {F : Type u} [Field F] {k : ℕ}
    {dims : Fin k → ℕ} {M₁ M₂ : ParabolicNilp F dims}
    (e : SurjFlagEquiv (flagOfParabolicNilp F dims M₁) (flagOfParabolicNilp F dims M₂)) :
    {P : ParabolicGL F dims // P • M₁ = M₂} :=
  let ψPS : NilpMod M₁.val M₁.isNilpotent ≃ₗ[PowerSeries F] NilpMod M₂.val M₂.isNilpotent :=
    ((flagOfParabolicNilpLastEquiv F dims M₁).trans (e.equiv (Fin.last k))).trans
      (flagOfParabolicNilpLastEquiv F dims M₂).symm
  let ψF : (Fin (∑ j : Fin k, dims j) → F) ≃ₗ[F] (Fin (∑ j : Fin k, dims j) → F) :=
    { toFun := fun v ↦ (ψPS ⟨v⟩).val
      invFun := fun v ↦ (ψPS.symm ⟨v⟩).val
      left_inv := fun v ↦ congrArg NilpMod.val (ψPS.left_inv ⟨v⟩)
      right_inv := fun v ↦ congrArg NilpMod.val (ψPS.right_inv ⟨v⟩)
      map_add' := fun u v ↦ congrArg NilpMod.val (ψPS.map_add ⟨u⟩ ⟨v⟩)
      map_smul' := fun c v ↦ by
        have h1 : (⟨c • v⟩ : NilpMod M₁.val M₁.isNilpotent) = PowerSeries.C c • ⟨v⟩ :=
          NilpMod.ext (NilpMod.smul_C_val c ⟨v⟩).symm
        change (ψPS ⟨c • v⟩).val = c • (ψPS ⟨v⟩).val
        rw [h1, ψPS.map_smul, NilpMod.smul_C_val] }
  let P := LinearMap.toMatrix' ψF.toLinearMap
  let Q := LinearMap.toMatrix' ψF.symm.toLinearMap
  have hPmulVec : ∀ v, P.mulVec v = (ψPS ⟨v⟩).val := fun v ↦ by
    change (Matrix.toLin' (LinearMap.toMatrix' ψF.toLinearMap)) v = (ψPS ⟨v⟩).val
    rw [Matrix.toLin'_toMatrix']; rfl
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hBT : P.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf dims) := by
    rw [blockTriangular_toDual_blockOf_iff_mapsTo_coordKer]
    intro i v hv
    rw [hPmulVec, ← flagOfParabolicNilp_toObj_lastEquiv_eq_zero_iff F dims M₂ i (ψPS ⟨v⟩)]
    have h1 := (flagOfParabolicNilp_toObj_lastEquiv_eq_zero_iff F dims M₁ i ⟨v⟩).mpr hv
    have h2 : flagOfParabolicNilpLastEquiv F dims M₂ (ψPS ⟨v⟩) =
        e.equiv (Fin.last k) (flagOfParabolicNilpLastEquiv F dims M₁ ⟨v⟩) :=
      (flagOfParabolicNilpLastEquiv F dims M₂).apply_symm_apply _
    rw [h2, ← e.comm_toObj i, h1, map_zero]
  let Pgl : ParabolicGL F dims := ⟨P, hBT, ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩⟩
  have hconj : Pgl • M₁ = M₂ := by
    have hcomm : P * M₁.val = M₂.val * P := by
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      change (P * M₁.val).mulVec v = (M₂.val * P).mulVec v
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPmulVec, hPmulVec]
      have hX1 : (⟨M₁.val.mulVec v⟩ : NilpMod M₁.val M₁.isNilpotent) =
          (PowerSeries.X : PowerSeries F) • ⟨v⟩ := NilpMod.ext (NilpMod.smul_X_val ⟨v⟩).symm
      rw [hX1, ψPS.map_smul, NilpMod.smul_X_val]
    apply ParabolicNilp.ext
    rw [parabolicGL_smul_val, hcomm, Matrix.mul_assoc, ParabolicGL.mul_inv_val Pgl, Matrix.mul_one]
  ⟨Pgl, hconj⟩

/-- Two nilpotent block-lower-triangular matrices lie in the same `ParabolicGL F dims`-orbit iff
their associated surjective flags define the same isomorphism class in
`FlagClass (PowerSeries F) k`. -/
theorem exists_smul_eq_iff_toFlagClass_eq {F : Type u} [Field F] {k : ℕ} {dims : Fin k → ℕ}
    (M₁ M₂ : ParabolicNilp F dims) :
    (∃ P : ParabolicGL F dims, P • M₁ = M₂) ↔
      toFlagClass (flagOfParabolicNilp F dims M₁) =
        toFlagClass (flagOfParabolicNilp F dims M₂) := by
  rw [toFlagClass_eq_iff]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨surjFlagEquivOfParabolicGL P hP⟩,
    fun ⟨e⟩ ↦ let r := parabolicGLOfSurjFlagEquiv e; ⟨r.1, r.2⟩⟩

/-- The stabilizer of `M : ParabolicNilp F dims` in `ParabolicGL F dims` is isomorphic as a group
to the flag automorphism group `SurjFlagAut (flagOfParabolicNilp F dims M)`. -/
noncomputable def stabilizerParabolicEquivAut {F : Type u} [Field F] {k : ℕ} {dims : Fin k → ℕ}
    (M : ParabolicNilp F dims) :
    MulAction.stabilizer (ParabolicGL F dims) M ≃* SurjFlagAut (flagOfParabolicNilp F dims M) where
  toFun P := surjFlagEquivOfParabolicGL P.1 (MulAction.mem_stabilizer_iff.mp P.2)
  invFun σ := let r := parabolicGLOfSurjFlagEquiv σ; ⟨r.1, MulAction.mem_stabilizer_iff.mpr r.2⟩
  left_inv P := by
    apply Subtype.ext; apply ParabolicGL.ext; apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    change (Matrix.toLin' (LinearMap.toMatrix' _)) v = P.1.val.mulVec v
    rw [Matrix.toLin'_toMatrix']
    change ((flagOfParabolicNilpLastEquiv F dims M).symm
      ((surjFlagEquivOfParabolicGL P.1 (MulAction.mem_stabilizer_iff.mp P.2)).equiv (Fin.last k)
        (flagOfParabolicNilpLastEquiv F dims M ⟨v⟩))).val =
      (NilpMod.mk (P.1.val.mulVec v) : NilpMod M.val M.isNilpotent).val
    refine congrArg NilpMod.val ((flagOfParabolicNilpLastEquiv F dims M).injective ?_)
    exact (flagOfParabolicNilpLastEquiv F dims M).apply_symm_apply _
  right_inv σ := by
    apply SurjFlagEquiv.ext_last; apply LinearEquiv.ext; intro y
    obtain ⟨v, rfl⟩ := (flagOfParabolicNilpLastEquiv F dims M).surjective y
    have hmv : (NilpMod.mk ((parabolicGLOfSurjFlagEquiv σ).1.val.mulVec v.val) :
          NilpMod M.val M.isNilpotent) =
        (flagOfParabolicNilpLastEquiv F dims M).symm
          (σ.equiv (Fin.last k) (flagOfParabolicNilpLastEquiv F dims M v)) := by
      apply NilpMod.ext
      change (Matrix.toLin' (LinearMap.toMatrix' _)) v.val = _
      rw [Matrix.toLin'_toMatrix']; rfl
    change flagOfParabolicNilpLastEquiv F dims M
        (NilpMod.mk ((parabolicGLOfSurjFlagEquiv σ).1.val.mulVec v.val)) = _
    rw [hmv, (flagOfParabolicNilpLastEquiv F dims M).apply_symm_apply]
  map_mul' P Q := by
    apply SurjFlagEquiv.ext_last; apply LinearEquiv.ext; intro y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (coordKerPS F dims M (Fin.last k)) y
    rw [SurjFlagAut.mul_equiv]
    change (Submodule.Quotient.mk (NilpMod.mk ((P.1.val * Q.1.val).mulVec v.val)) :
        (flagOfParabolicNilp F dims M).obj (Fin.last k)) =
      Submodule.Quotient.mk (NilpMod.mk (P.1.val.mulVec (Q.1.val.mulVec v.val)))
    rw [Matrix.mulVec_mulVec]

private def coordSplitEquiv (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) :
    (Fin (∑ j : Fin k, dims j) → F) ≃ₗ[F] ((j : Fin k) → (Fin (dims j) → F)) where
  toFun v j t := v (finSigmaFinEquiv ⟨j, t⟩)
  invFun c m := c (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2
  left_inv v := funext fun m ↦ congrArg v (Equiv.apply_symm_apply _ m)
  right_inv c := funext fun j ↦ funext fun t ↦ by
    change c (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, t⟩)).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, t⟩)).2 = c j t
    rw [Equiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma exists_adapted_coord_equiv {F : Type u} [Field F] {V : Type v} [AddCommGroup V]
    [Module F V] [Module.Finite F V] {k : ℕ} (dims : Fin k → ℕ)
    (W : Fin (k + 1) → Submodule F V) (hW0 : W 0 = ⊤) (hWk : W (Fin.last k) = ⊥)
    (hWanti : Antitone W)
    (hWstep : ∀ j : Fin k, Module.finrank F (W j.castSucc) = Module.finrank F (W j.succ) + dims j) :
    ∃ e : V ≃ₗ[F] (Fin (∑ j : Fin k, dims j) → F),
      ∀ (i : Fin (k + 1)) (v : V), v ∈ W i ↔ e v ∈ coordKer F dims i := by
  have hexU : ∀ j : Fin k, ∃ U : Submodule F V,
      U ≤ W j.castSucc ∧ Disjoint (W j.succ) U ∧ W j.succ ⊔ U = W j.castSucc := fun j ↦ by
    let K : Submodule F (W j.castSucc) := (W j.succ).comap (W j.castSucc).subtype
    obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
    refine ⟨C.map (W j.castSucc).subtype, by rintro _ ⟨u, _, rfl⟩; exact u.2, ?_, le_antisymm
      (sup_le (hWanti (Fin.castSucc_le_succ j)) (by rintro _ ⟨u, _, rfl⟩; exact u.2)) ?_⟩
    · rw [Submodule.disjoint_def]; rintro _ hxW ⟨u, huC, rfl⟩
      simp [Submodule.disjoint_def.mp hKC.disjoint u hxW huC]
    · intro x hx
      obtain ⟨a, b, ha, hb, hab⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.mp hKC.codisjoint ⟨x, hx⟩
      have hxab : x = (a : V) + (b : V) := (congrArg Subtype.val hab).symm
      rw [hxab]; exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  choose U hUle hUdisj hUsup using hexU
  have hUdim : ∀ j : Fin k, Module.finrank F (U j) = dims j := fun j ↦ by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W j.succ) (U j)
    rw [hUsup j, (hUdisj j).eq_bot, finrank_bot F V, add_zero, hWstep j] at h1; omega
  let eU : ∀ j : Fin k, (Fin (dims j) → F) ≃ₗ[F] U j := fun j ↦
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun F, hUdim j])
  let Ψ : ((j : Fin k) → (Fin (dims j) → F)) →ₗ[F] V :=
    { toFun := fun c ↦ ∑ j : Fin k, (eU j (c j) : V)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  have hΨ_mem : ∀ (i : Fin (k + 1)) (c : (j : Fin k) → (Fin (dims j) → F)),
      (∀ j : Fin k, j.1 < i.1 → c j = 0) → Ψ c ∈ W i := fun i c hc ↦ by
    change ∑ j : Fin k, (eU j (c j) : V) ∈ W i
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hji : j.1 < i.1
    · rw [hc j hji, map_zero, Submodule.coe_zero]; exact (W i).zero_mem
    · exact hWanti (Fin.le_def.mpr (not_lt.mp hji)) (hUle j (eU j (c j)).2)
  have hΨ_iff : ∀ (i : Fin (k + 1)) (c : (j : Fin k) → (Fin (dims j) → F)),
      Ψ c ∈ W i → ∀ j : Fin k, j.1 < i.1 → c j = 0 := by
    intro ⟨i, hi⟩
    induction i with
    | zero => intro _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ i ih =>
      intro c hc
      let j₀ : Fin k := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      have hcPrev : ∀ l : Fin k, l.1 < i → c l = 0 :=
        ih (Nat.lt_of_succ_lt hi) c (hWanti (Fin.castSucc_le_succ j₀) hc)
      have htail : ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ i < l.1), (eU l (c l) : V) ∈
          W j₀.succ := Submodule.sum_mem _ fun l hl ↦
        hWanti (Fin.le_def.mpr (Nat.succ_le_of_lt (Finset.mem_filter.mp hl).2))
          (hUle l (eU l (c l)).2)
      have hsplit : Ψ c = (eU j₀ (c j₀) : V) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ i < l.1), (eU l (c l) : V) := by
        change ∑ l : Fin k, (eU l (c l) : V) = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; congr 1
        refine (Finset.sum_subset (fun l hl ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hl).2, Finset.mem_univ l⟩)
          (fun l hl hnot ↦ ?_)).symm
        have hne : l.1 ≠ i := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
        have hnotgt : ¬ i < l.1 := fun hgt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hgt⟩)
        rw [hcPrev l (by omega), map_zero, Submodule.coe_zero]
      have hj₀mem : (eU j₀ (c j₀) : V) ∈ W j₀.succ := by
        have hsub := Submodule.sub_mem _ hc htail; rwa [hsplit, add_sub_cancel_right] at hsub
      have hj₀zero : c j₀ = 0 := (eU j₀).injective (Subtype.ext (by
        simpa using Submodule.disjoint_def.mp (hUdisj j₀) _ hj₀mem (eU j₀ (c j₀)).2))
      intro l hl; change l.1 < i + 1 at hl
      by_cases hli : l.1 < i
      · exact hcPrev l hli
      · obtain rfl : l = j₀ := Fin.ext (show l.1 = j₀.1 by dsimp [j₀]; omega); exact hj₀zero
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]; intro c hc
    have hmem : Ψ c ∈ W (Fin.last k) := by rw [hWk, Submodule.mem_bot]; exact hc
    exact funext fun j ↦ hΨ_iff (Fin.last k) c hmem j j.2
  have hdimV : Module.finrank F ((j : Fin k) → (Fin (dims j) → F)) = Module.finrank F V := by
    have htelesc : ∀ m (hm : m ≤ k),
        Module.finrank F (W 0) = Module.finrank F (W ⟨m, Nat.lt_succ_of_le hm⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), dims j := fun m ↦ by
      induction m with
      | zero => intro _; simp; rfl
      | succ m ih =>
        intro hm; let j₀ : Fin k := ⟨m, hm⟩
        have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]; omega
        rw [hfilt, Finset.sum_insert (by simp [j₀]), ih (Nat.le_of_succ_le hm),
          show (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (k + 1)) = j₀.castSucc from rfl,
          show (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = j₀.succ from rfl, hWstep j₀]; omega
    have h0 := htelesc k le_rfl
    have hall : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.2
    rw [hW0, finrank_top, show (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k from rfl,
      hWk, finrank_bot F V, zero_add, hall] at h0
    rw [Module.finrank_pi_fintype, h0]
    exact Finset.sum_congr rfl fun j _ ↦ Module.finrank_fin_fun F
  let eΨ : ((j : Fin k) → (Fin (dims j) → F)) ≃ₗ[F] V := LinearEquiv.ofBijective Ψ
    ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimV).mp hΨ_inj⟩
  refine ⟨eΨ.symm.trans (coordSplitEquiv F dims).symm, fun i v ↦ ?_⟩
  let c := eΨ.symm v; have hvc : Ψ c = v := eΨ.apply_symm_apply v
  refine ⟨fun hv m hm ↦ ?_, fun he ↦ ?_⟩
  · have hcm := hΨ_iff i c (hvc.symm ▸ hv) (Matrix.blockOf dims m) hm
    change c (Matrix.blockOf dims m) (finSigmaFinEquiv.symm m).2 = 0; rw [hcm]; rfl
  · rw [← hvc]
    refine hΨ_mem i c fun j hj ↦ funext fun t ↦ ?_
    have hm := he (finSigmaFinEquiv ⟨j, t⟩) (by simpa using hj)
    change c (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, t⟩)).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, t⟩)).2 = 0 at hm
    rwa [Equiv.symm_apply_apply] at hm

/-- Every $F$-finite-dimensional $k$-surjective flag `G` of `PowerSeries F`-modules with step
dimensions `dims` is isomorphic to `flagOfParabolicNilp F dims M` for some nilpotent
block-lower-triangular matrix `M : ParabolicNilp F dims`. -/
theorem exists_parabolicNilp_of_surjFlag {F : Type u} [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (G : SurjFlag.{u, v} (PowerSeries F) k) (hfin : IsFiniteDimF F (G.obj (Fin.last k)))
    (hdims : ∀ j : Fin k, finDimF F (G.obj j.succ) - finDimF F (G.obj j.castSucc) = dims j) :
    ∃ M : ParabolicNilp F dims, Nonempty (SurjFlagEquiv (flagOfParabolicNilp F dims M) G) := by
  let _ : Module F (G.obj (Fin.last k)) := Module.compHom _ (PowerSeries.C (R := F))
  have _ : Module.Finite F (G.obj (Fin.last k)) := hfin
  let W : Fin (k + 1) → Submodule F (G.obj (Fin.last k)) := fun i ↦
    { carrier := {v | G.toObj i v = 0}
      zero_mem' := map_zero _
      add_mem' := fun ha hb ↦ by
        change G.toObj i (_ + _) = 0
        rw [map_add, show G.toObj i _ = 0 from ha, show G.toObj i _ = 0 from hb, add_zero]
      smul_mem' := fun c v hv ↦ by
        change G.toObj i (PowerSeries.C c • v) = 0
        rw [map_smul, show G.toObj i v = 0 from hv, smul_zero] }
  have hW0 : W 0 = ⊤ := by
    ext v; exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim (α := G.obj 0) _ 0⟩
  have hWk : W (Fin.last k) = ⊥ := by ext v; change G.toObj (Fin.last k) v = 0 ↔ v = 0; simp
  have hWanti : Antitone W := fun i j hij v hv ↦ by
    change G.toObj i v = 0
    have hcomp : G.toObj i = (G.compMap hij).comp (G.toObj j) := by
      rw [SurjFlag.toObj_def, SurjFlag.toObj_def, SurjFlag.compMap_comp]
    rw [hcomp, LinearMap.comp_apply, show G.toObj j v = 0 from hv, map_zero]
  have hWdim : ∀ i : Fin (k + 1),
      Module.finrank F (W i) + finDimF F (G.obj i) = finDimF F (G.obj (Fin.last k)) := by
    intro i
    let _ : Module F (G.obj i) := Module.compHom (G.obj i) (PowerSeries.C (R := F))
    have hker : LinearMap.ker (linearMapRestrictF (G.toObj i)) = W i := by ext v; rfl
    have hrg : LinearMap.range (linearMapRestrictF (G.toObj i)) = ⊤ :=
      LinearMap.range_eq_top.mpr (G.toObj_surjective i)
    have hrr := LinearMap.finrank_range_add_finrank_ker (linearMapRestrictF (G.toObj i))
    rw [hrg, finrank_top, hker] at hrr
    change Module.finrank F (W i) + Module.finrank F (G.obj i) =
      Module.finrank F (G.obj (Fin.last k))
    omega
  have hWstep : ∀ j : Fin k, Module.finrank F (W j.castSucc) =
      Module.finrank F (W j.succ) + dims j := fun j ↦ by
    have h1 := hWdim j.castSucc; have h2 := hWdim j.succ; have hd := hdims j
    have hle : finDimF F (G.obj j.castSucc) ≤ finDimF F (G.obj j.succ) := by
      let _ : Module F (G.obj j.succ) := Module.compHom _ (PowerSeries.C (R := F))
      let _ : Module F (G.obj j.castSucc) := Module.compHom _ (PowerSeries.C (R := F))
      have _ : Module.Finite F (G.obj j.succ) :=
        isFiniteDimF_of_surjective hfin (G.toObj j.succ) (G.toObj_surjective j.succ)
      exact LinearMap.finrank_le_finrank_of_surjective (f := linearMapRestrictF (G.map j))
        (G.surjective j)
    omega
  obtain ⟨e, he⟩ := exists_adapted_coord_equiv dims W hW0 hWk hWanti hWstep
  let T : Module.End F (Fin (∑ j : Fin k, dims j) → F) :=
    e.toLinearMap.comp ((smulXLin F (G.obj (Fin.last k))).comp e.symm.toLinearMap)
  let M := LinearMap.toMatrix' T
  have hMmulVec : ∀ v : G.obj (Fin.last k),
      M.mulVec (e v) = e ((PowerSeries.X : PowerSeries F) • v) := fun v ↦ by
    change (Matrix.toLin' (LinearMap.toMatrix' T)) (e v) = _; rw [Matrix.toLin'_toMatrix']; simp [T]
  have hMnilp : IsNilpotent M := by
    obtain ⟨n, hn⟩ := isNilpotent_smulX_of_isFiniteDimF hfin; refine ⟨n, ?_⟩
    have hTpow : ∀ r : ℕ, T ^ r =
        e.toLinearMap.comp ((smulXLin F (G.obj (Fin.last k)) ^ r).comp e.symm.toLinearMap) := by
      intro r; induction r with
      | zero => ext u; simp
      | succ r ih => rw [pow_succ, ih, pow_succ]; ext u; simp [T]
    have hTn : T ^ n = 0 := by rw [hTpow n, hn]; ext u; simp
    have hMn : (LinearMap.toMatrixAlgEquiv' : Module.End F _ ≃ₐ[F] Matrix _ _ F) (T ^ n) = 0 := by
      rw [hTn, map_zero]
    rwa [map_pow] at hMn
  have hMBT : M.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf dims) := by
    rw [blockTriangular_toDual_blockOf_iff_mapsTo_coordKer]; intro i u hu
    have hvW : e.symm u ∈ W i := (he i (e.symm u)).mpr (by simpa using hu)
    have hXvW : (PowerSeries.X : PowerSeries F) • e.symm u ∈ W i := by
      change G.toObj i ((PowerSeries.X : PowerSeries F) • e.symm u) = 0
      rw [map_smul, show G.toObj i (e.symm u) = 0 from hvW, smul_zero]
    rw [← e.apply_symm_apply u, hMmulVec (e.symm u)]; exact (he i _).mp hXvW
  let Mnilp : ParabolicNilp F dims := ⟨M, hMBT, hMnilp⟩
  let φ : G.obj (Fin.last k) →+ NilpMod Mnilp.val Mnilp.isNilpotent :=
    { toFun := fun v ↦ ⟨e v⟩, map_zero' := NilpMod.ext (map_zero e),
      map_add' := fun a b ↦ NilpMod.ext (e.map_add a b) }
  let ePS : G.obj (Fin.last k) ≃ₗ[PowerSeries F] NilpMod Mnilp.val Mnilp.isNilpotent :=
    { toFun := φ, invFun := fun u ↦ e.symm u.val, left_inv := e.left_inv,
      right_inv := fun u ↦ NilpMod.ext (e.apply_symm_apply u.val), map_add' := φ.map_add,
      map_smul' := fun f v ↦ linearMapPowerSeries_smul_of_comm_smulX hfin φ
        (fun c x ↦ NilpMod.ext (by
          change e (PowerSeries.C c • x) = (PowerSeries.C c • φ x).val
          rw [NilpMod.smul_C_val]; exact e.map_smul c x))
        (fun x ↦ NilpMod.ext (by
          change e ((PowerSeries.X : PowerSeries F) • x) =
            ((PowerSeries.X : PowerSeries F) • φ x).val
          rw [NilpMod.smul_X_val]; exact (hMmulVec x).symm))
        f v }
  have hmaps1 : ∀ i, coordKerPS F dims Mnilp i ≤
      (LinearMap.ker (G.toObj i)).comap ePS.symm.toLinearMap := fun i u hu ↦
    (he i (e.symm u.val)).mpr (by rw [e.apply_symm_apply]; exact hu)
  have hmaps2 : ∀ i, LinearMap.ker (G.toObj i) ≤
      (coordKerPS F dims Mnilp i).comap ePS.toLinearMap := fun i v hv ↦ (he i v).mp hv
  let eqQ (i : Fin (k + 1)) :
      ((flagOfParabolicNilp F dims Mnilp).obj i) ≃ₗ[PowerSeries F]
        (G.obj (Fin.last k) ⧸ LinearMap.ker (G.toObj i)) :=
    let q1 := Submodule.mapQ (coordKerPS F dims Mnilp i) (LinearMap.ker (G.toObj i))
      ePS.symm.toLinearMap (hmaps1 i)
    let q2 := Submodule.mapQ (LinearMap.ker (G.toObj i)) (coordKerPS F dims Mnilp i)
      ePS.toLinearMap (hmaps2 i)
    { toFun := q1
      invFun := q2
      map_add' := q1.map_add
      map_smul' := q1.map_smul
      left_inv := fun y ↦ by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (coordKerPS F dims Mnilp i) y
        change (Submodule.Quotient.mk (NilpMod.mk (e (e.symm u.val))) :
            (flagOfParabolicNilp F dims Mnilp).obj i) = Submodule.Quotient.mk u
        rw [e.apply_symm_apply]
      right_inv := fun x ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (e.symm (e v)) = Submodule.Quotient.mk v
        rw [e.symm_apply_apply] }
  exact ⟨Mnilp, ⟨{
    equiv := fun i ↦ (eqQ i).trans ((G.toObj i).quotKerEquivOfSurjective (G.toObj_surjective i))
    comm := fun j x ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (coordKerPS F dims Mnilp j.succ) x
      change G.toObj j.castSucc (e.symm u.val) = G.map j (G.toObj j.succ (e.symm u.val))
      exact (G.map_toObj j (e.symm u.val)).symm }⟩⟩

end ParabolicModel

end Papers.arxiv_2403_09909
