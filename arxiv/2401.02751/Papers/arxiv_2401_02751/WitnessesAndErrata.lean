module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2401_02751.MainTheorem

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Concrete Non-Vacuity Witnesses and Section 6 Proof-Step Errata Counterexamples

This module provides:
1. Standard `ℕ`-gradings on multivariate polynomial algebras `MvPolynomial σ A` (`mvPolyGrade`) and
   canonical `ℤ`-gradings on `ℕ`-graded algebras viewed as modules over themselves (`algIntGrade`).
2. **Concrete Intended-Domain Non-Vacuity Witness** (`witness_catA_strict_inclusion`):
   Exhibits the quotient `X = ℚ[X_0, X_1] ⧸ ℚ[X_0]` over `R = ℚ[X_0]` and local Noetherian base
   ring `A = ℚ`, proving `InCatA1 ℛ 𝒳`, `InCatA ℛ 𝒳`, finite `ℚ`-length of all graded pieces
   (satisfying every hypothesis of `main_theorem_catA`), `Nontrivial X`, and `¬ InGMod ℛ 𝒳`
   (confirming `gmod(ℛ) ⊊ 𝔄(ℛ)(1) ⊆ 𝔄(ℛ)`).
3. **Counterexample 1 (`erratum_sec6_line625_irrelevantTorsion_ne`)**:
   Refutes the literal intermediate proof-step equality `H^0_{ℛ_+}(X)_n = H^0_{ℛ_+}(𝒮)_n` for
   `n ≫ 0` stated on line 625 of Section 6 for `X = N / M ∈ 𝔄(ℛ)(1)`, using `R = ℚ[X_0]`,
   `S = ℚ[X_0, X_1]`, `M = 0`, and `N = S ⧸ (X_0) ∈ gmod(𝒮)`: for every `n : ℕ`,
   `H^0_{ℛ_+}(X)_n` is nontrivial while `H^0_{ℛ_+}(S)_n` is subsingleton (`= 0`).
4. **Counterexample 2 (`erratum_sec6_line651_depth_eq_num_generators`)**:
   Refutes the literal off-by-one intermediate bound `r ≤ m - 1` written on line 651 of Section 6
   for an `m`-generated ideal `J = (a_1, …, a_m)` with `grade(J, X_n) = r < ∞`, using
   `A = ℚ[T]`, `J = (T)` (`m = 1`), and `X = A[X_0] ∈ 𝔄(ℛ)`: for every `n : ℕ`,
   `J.depth (ModuleCat.of A (𝒳 n)) = 1 > 0 = m - 1`.
-/

public section

namespace Papers.arxiv_2401_02751

open DirectSum Pointwise
open scoped Papers.arxiv_2401_02751

universe u

/-! ### Standard `ℕ`-Grading on `MvPolynomial σ A` and Self `ℤ`-Grading `algIntGrade` -/

section PolynomialGradings

/-- Standard total-degree `ℕ`-grading on `MvPolynomial σ A`. -/
noncomputable abbrev mvPolyGrade (σ A : Type u) [CommRing A] :
    ℕ → Submodule A (MvPolynomial σ A) :=
  MvPolynomial.homogeneousSubmodule σ A

/-- Scoped `GradedAlgebra` instance on `mvPolyGrade σ A`. -/
noncomputable scoped instance instGradedAlgebraMvPolyGrade (σ A : Type u) [CommRing A] :
    GradedAlgebra (mvPolyGrade σ A) :=
  MvPolynomial.gradedAlgebra

/-- For finite `σ`, `MvPolynomial σ A` with `mvPolyGrade σ A` is a standard `ℕ`-graded
`A`-algebra. -/
scoped instance instIsStandardGradedMvPolyGrade (σ A : Type u) [CommRing A] [Finite σ] :
    IsStandardGraded A (mvPolyGrade σ A) where
  grade_zero_le x hx := by
    rw [mvPolyGrade, MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hx
    rcases hx with ⟨a, rfl⟩
    exact Algebra.mem_bot.mpr ⟨a, rfl⟩
  injective_algebraMap := by
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.C_injective σ A
  adjoin_grade_one := by
    have hmem : ∀ p : MvPolynomial σ A,
        p ∈ Algebra.adjoin A (mvPolyGrade σ A 1 : Set (MvPolynomial σ A)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq]
        exact Subalgebra.algebraMap_mem _ a
      | add p q hp hq => exact add_mem hp hq
      | mul_X p i hp =>
        exact mul_mem hp (Algebra.subset_adjoin (MvPolynomial.isHomogeneous_X A i))
    rw [eq_top_iff]
    intro p _
    exact hmem p
  finite_grade_one := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ A 1)

/-- Canonical `ℤ`-grading on an `ℕ`-graded `A`-algebra `R` viewed as a graded module over itself
(supported in nonnegative degrees). -/
def algIntGrade {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) : ℤ → Submodule A R :=
  fun z ↦ if 0 ≤ z then ℛ z.toNat else ⊥

@[simp]
theorem algIntGrade_natCast {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) (n : ℕ) :
    algIntGrade ℛ (n : ℤ) = ℛ n := by
  simp [algIntGrade]

theorem algIntGrade_of_neg {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) {z : ℤ} (hz : z < 0) :
    algIntGrade ℛ z = ⊥ := by
  simp [algIntGrade, not_le.mpr hz]

/-- Every `ℕ`-graded `A`-algebra `R` is an internally `ℤ`-graded `R`-module via `algIntGrade ℛ`. -/
theorem isGradedMod_algIntGrade {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] :
    IsGradedMod ℛ (algIntGrade ℛ) where
  isInternal := by
    classical
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_def]
      intro n
      rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hx0 ↦ ?_⟩
      · by_cases hn : 0 ≤ n
        · let k : ℕ := n.toNat
          have hxn : x ∈ ℛ k := by simpa [algIntGrade, hn, k] using hx1
          let projK : R →ₗ[A] ℛ k :=
            (DFinsupp.lapply k).comp (DirectSum.decomposeLinearEquiv ℛ).toLinearMap
          have hker : (⨆ m ≠ n, algIntGrade ℛ m) ≤ LinearMap.ker projK := by
            refine iSup₂_le fun m hmn y hym ↦ LinearMap.mem_ker.mpr (Subtype.ext ?_)
            by_cases hm : 0 ≤ m
            · have hym' : y ∈ ℛ m.toNat := by simpa [algIntGrade, hm] using hym
              have hmk : m.toNat ≠ k := by omega
              exact DirectSum.decompose_of_mem_ne ℛ hym' hmk
            · have hy0 : y = 0 := by simpa [algIntGrade, hm] using hym
              rw [hy0, map_zero, Submodule.coe_zero]
          have hx0 : (DirectSum.decompose ℛ x k : R) = 0 :=
            congrArg Subtype.val (LinearMap.mem_ker.mp (hker hx2))
          rwa [DirectSum.decompose_of_mem_same ℛ hxn] at hx0
        · simpa [algIntGrade, hn] using hx1
      · rw [hx0]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [eq_top_iff]
      intro r _
      rw [← DirectSum.sum_support_decompose ℛ r]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      refine Submodule.mem_iSup_of_mem (k : ℤ) ?_
      rw [algIntGrade_natCast]
      exact SetLike.coe_mem _
  graded_smul :=
    { smul_mem := fun m n r x hr hx ↦ by
        rw [nat_vadd_int]
        by_cases hn : 0 ≤ n
        · have hmn : 0 ≤ (m : ℤ) + n := by omega
          have htoNat : ((m : ℤ) + n).toNat = m + n.toNat := by omega
          have hx' : x ∈ ℛ n.toNat := by simpa [algIntGrade, hn] using hx
          simp only [algIntGrade, hmn, htoNat]
          exact SetLike.GradedMul.mul_mem hr hx'
        · have hx0 : x = 0 := by simpa [algIntGrade, hn] using hx
          rw [hx0, smul_zero]
          exact Submodule.zero_mem _ }

/-- Every `ℕ`-graded `A`-algebra `R` belongs to `gmod(ℛ)` via `algIntGrade ℛ`. -/
theorem inGMod_algIntGrade {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] :
    InGMod ℛ (algIntGrade ℛ) :=
  InGMod.mk (isGradedMod_algIntGrade ℛ) inferInstance

/-- Homogeneous projection of `algIntGrade ℛ` in nonnegative degrees agrees with `decompose ℛ`. -/
theorem decompose_algIntGrade_eq {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] (r : R) (z : ℤ) :
    let _ := (isGradedMod_algIntGrade ℛ).decomposition
    (DirectSum.decompose (algIntGrade ℛ) r z : R) =
      if 0 ≤ z then (DirectSum.decompose ℛ r z.toNat : R) else 0 := by
  classical
  dsimp only
  let _ := (isGradedMod_algIntGrade ℛ).decomposition
  conv_lhs => rw [← DirectSum.sum_support_decompose ℛ r]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  split_ifs with hz
  · by_cases hmem : z.toNat ∈ (DirectSum.decompose ℛ r).support
    · rw [Finset.sum_eq_single z.toNat]
      · have hk : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
        have hmem_z : (DirectSum.decompose ℛ r z.toNat : R) ∈ algIntGrade ℛ z := by
          rw [← hk, algIntGrade_natCast]; exact SetLike.coe_mem _
        exact DirectSum.decompose_of_mem_same (algIntGrade ℛ) hmem_z
      · intro k _ hkz
        have hmem_k : (DirectSum.decompose ℛ r k : R) ∈ algIntGrade ℛ (k : ℤ) := by
          rw [algIntGrade_natCast]; exact SetLike.coe_mem _
        exact DirectSum.decompose_of_mem_ne (algIntGrade ℛ) hmem_k (by omega)
      · intro hnot; exact absurd hmem hnot
    · rw [DFinsupp.notMem_support_iff.mp hmem, Submodule.coe_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hmem_k : (DirectSum.decompose ℛ r k : R) ∈ algIntGrade ℛ (k : ℤ) := by
        rw [algIntGrade_natCast]; exact SetLike.coe_mem _
      exact DirectSum.decompose_of_mem_ne (algIntGrade ℛ) hmem_k fun heq ↦ hmem (by
        have hkz : k = z.toNat := by omega
        rwa [← hkz])
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmem_k : (DirectSum.decompose ℛ r k : R) ∈ algIntGrade ℛ (k : ℤ) := by
      rw [algIntGrade_natCast]; exact SetLike.coe_mem _
    exact DirectSum.decompose_of_mem_ne (algIntGrade ℛ) hmem_k (by omega)

end PolynomialGradings

/-! ### Non-Vacuity Witness: `ℚ[X_0, X_1] ⧸ ℚ[X_0] ∈ 𝔄(ℚ[X_0]) \ gmod(ℚ[X_0])` -/

section NonVacuityWitness

/-- Standard graded `ℚ`-algebra embedding `ℚ[X_0] →ₐ[ℚ] ℚ[X_0, X_1]` mapping `X_0 ↦ X_0`. -/
noncomputable abbrev polyEmbed12 : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.rename (Fin.castLE (by decide : 1 ≤ 2))

theorem polyEmbed12_injective : Function.Injective polyEmbed12 :=
  MvPolynomial.rename_injective _ (Fin.castLE_injective _)

theorem polyEmbed12_graded (n : ℕ) (r : MvPolynomial (Fin 1) ℚ)
    (hr : r ∈ mvPolyGrade (Fin 1) ℚ n) :
    polyEmbed12 r ∈ mvPolyGrade (Fin 2) ℚ n :=
  hr.rename_isHomogeneous

private lemma degreeOf_one_polyEmbed12 (r : MvPolynomial (Fin 1) ℚ) :
    MvPolynomial.degreeOf (1 : Fin 2) (polyEmbed12 r) = 0 := by
  classical
  rw [MvPolynomial.degreeOf_def,
    MvPolynomial.degrees_rename_of_injective (Fin.castLE_injective _),
    Multiset.count_eq_zero]
  intro hmem
  rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
  fin_cases j
  exact absurd hj (by decide)

/-- **Concrete Intended-Domain Non-Vacuity Witness**: Over the local Noetherian ring `A = ℚ` and
`R = ℚ[X_0]`, the graded quotient `X = ℚ[X_0, X_1] ⧸ ℚ[X_0]` lies in `𝔄(ℛ)(1) ⊆ 𝔄(ℛ)`, has
finite-length graded pieces over `ℚ` (satisfying all hypotheses of `main_theorem_catA`), is
nontrivial, and does *not* belong to `gmod(ℛ)`, witnessing the strict inclusion
`gmod(ℛ) ⊊ 𝔄(ℛ)(1) ⊆ 𝔄(ℛ)`. -/
theorem witness_catA_strict_inclusion :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module (MvPolynomial (Fin 1) ℚ) X)
      (_ : Module ℚ X) (_ : IsScalarTower ℚ (MvPolynomial (Fin 1) ℚ) X)
      (𝒳 : ℤ → Submodule ℚ X),
      InCatA1 (mvPolyGrade (Fin 1) ℚ) 𝒳 ∧
      InCatA (mvPolyGrade (Fin 1) ℚ) 𝒳 ∧
      (∀ n : ℤ, IsFiniteLength ℚ (𝒳 n)) ∧
      Nontrivial X ∧
      ¬ InGMod (mvPolyGrade (Fin 1) ℚ) 𝒳 := by
  classical
  let R := MvPolynomial (Fin 1) ℚ
  let S := MvPolynomial (Fin 2) ℚ
  let ℛ := mvPolyGrade (Fin 1) ℚ
  let 𝒮 := mvPolyGrade (Fin 2) ℚ
  let _ : Module R S := Module.compHom S polyEmbed12.toRingHom
  let _ : IsScalarTower ℚ R S := scalarTower_of_algHom polyEmbed12
  let ℳ := algIntGrade ℛ
  let 𝒩 := algIntGrade 𝒮
  have hM : InGMod ℛ ℳ := inGMod_algIntGrade ℛ
  have hN : InGMod 𝒮 𝒩 := inGMod_algIntGrade 𝒮
  let _ := hM.isGradedMod
  let _ : IsGradedMod ℛ 𝒩 :=
    ⟨hN.isGradedMod.isInternal, ⟨fun m k r v hr hv ↦
      @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩 hN.isGradedMod.graded_smul m k
        (polyEmbed12 r) v (polyEmbed12_graded m r hr) hv⟩⟩
  let ι : R →ₗ[R] S :=
    { toFun := polyEmbed12
      map_add' := map_add polyEmbed12
      map_smul' r m := map_mul polyEmbed12 r m }
  have hι_inj : Function.Injective ι := polyEmbed12_injective
  have hι_gr : IsGradedHom ℳ 𝒩 ι := (isGradedHom_iff ℳ 𝒩 ι).mpr fun z r hr ↦ by
    change polyEmbed12 r ∈ 𝒩 z
    by_cases hz : 0 ≤ z
    · have hr' : r ∈ ℛ z.toNat := by simpa [ℳ, algIntGrade, hz] using hr
      have hφr : polyEmbed12 r ∈ 𝒮 z.toNat := polyEmbed12_graded z.toNat r hr'
      simpa [𝒩, algIntGrade, hz] using hφr
    · have hr0 : r = 0 := by simpa [ℳ, algIntGrade, hz] using hr
      rw [hr0, map_zero]; exact Submodule.zero_mem _
  let X := S ⧸ LinearMap.range ι
  let 𝒬 := quotientGrade 𝒩 (LinearMap.range ι)
  let _ : IsGradedMod ℛ 𝒬 := isGradedMod_quotientGrade (IsHomogeneousSubmodule.range hι_gr)
  have hQ_A1 : InCatA1 ℛ 𝒬 := by
    rw [inCatA1_iff]
    exact ⟨inferInstance, S, inferInstance, inferInstance, 𝒮, inferInstance, inferInstance,
      polyEmbed12, polyEmbed12_injective, polyEmbed12_graded,
      R, inferInstance, inferInstance, inferInstance, inferInstance, ℳ,
      S, inferInstance, inferInstance, inferInstance, inferInstance, 𝒩,
      hM, hN, ι, hι_inj, hι_gr, LinearEquiv.refl R _,
      (isGradedEquiv_iff _ _ _).mpr fun _ _ ↦ Iff.rfl⟩
  have hQ_catA : InCatA ℛ 𝒬 := hQ_A1.inCatA
  have hfl : ∀ n : ℤ, IsFiniteLength ℚ (𝒬 n) := fun n ↦ by
    have _ : Module.Finite ℚ (𝒬 n) := hQ_catA.inLModF.finite_grade n
    apply Module.length_ne_top_iff.mp
    rw [Module.length_eq_finrank ℚ (𝒬 n)]
    exact ENat.natCast_ne_top _
  have hnontriv : Nontrivial X := by
    refine ⟨⟨0, (LinearMap.range ι).mkQ (MvPolynomial.X 1), fun h ↦ ?_⟩⟩
    have hmem : (MvPolynomial.X 1 : S) ∈ LinearMap.range ι :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range ι)).mp h.symm
    rcases hmem with ⟨r, hr⟩
    change polyEmbed12 r = MvPolynomial.X 1 at hr
    have hd := congrArg (MvPolynomial.degreeOf (1 : Fin 2)) hr
    rw [degreeOf_one_polyEmbed12 r, MvPolynomial.degreeOf_X_self] at hd
    exact zero_ne_one hd
  have hnot_gmod : ¬ InGMod ℛ 𝒬 := by
    intro hgmod
    have _ : Module.Finite R X := hgmod.finite
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := X)
    choose g hg using fun t : X ↦ Submodule.mkQ_surjective (LinearMap.range ι) t
    let B : ℕ := T.sup fun t ↦ MvPolynomial.degreeOf (1 : Fin 2) (g t)
    let y : S := (MvPolynomial.X (1 : Fin 2)) ^ (B + 1)
    have hy_mem : (LinearMap.range ι).mkQ y ∈ Submodule.span R (T : Set X) :=
      hT ▸ Submodule.mem_top
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hy_mem
    have hmk_sum : ∑ t ∈ T, c t • t =
        (LinearMap.range ι).mkQ (∑ t ∈ T, polyEmbed12 (c t) * g t) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      conv_lhs =>
        arg 2
        rw [← hg t]
      rfl
    rw [hmk_sum] at hc
    have hdiff : y - ∑ t ∈ T, polyEmbed12 (c t) * g t ∈ LinearMap.range ι :=
      (Submodule.Quotient.eq (p := LinearMap.range ι)).mp hc.symm
    rcases hdiff with ⟨r₀, hr₀⟩
    have hy_eq : y = polyEmbed12 r₀ + ∑ t ∈ T, polyEmbed12 (c t) * g t := by
      change polyEmbed12 r₀ = y - ∑ t ∈ T, polyEmbed12 (c t) * g t at hr₀
      exact eq_add_of_sub_eq hr₀.symm
    have hsum_deg : MvPolynomial.degreeOf (1 : Fin 2)
        (∑ t ∈ T, polyEmbed12 (c t) * g t) ≤ B := by
      refine (MvPolynomial.degreeOf_sum_le (1 : Fin 2) T _).trans (Finset.sup_le fun t ht ↦ ?_)
      refine (MvPolynomial.degreeOf_mul_le (1 : Fin 2) _ _).trans ?_
      rw [degreeOf_one_polyEmbed12 (c t), zero_add]
      exact Finset.le_sup (f := fun t ↦ MvPolynomial.degreeOf (1 : Fin 2) (g t)) ht
    have hy_deg_le : MvPolynomial.degreeOf (1 : Fin 2) y ≤ B := by
      rw [hy_eq]
      refine (MvPolynomial.degreeOf_add_le (1 : Fin 2) _ _).trans ?_
      rw [degreeOf_one_polyEmbed12 r₀]
      exact max_le (Nat.zero_le B) hsum_deg
    have hy_deg_eq : MvPolynomial.degreeOf (1 : Fin 2) y = B + 1 :=
      MvPolynomial.degreeOf_X_self_pow (1 : Fin 2) (B + 1)
    omega
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, 𝒬,
    hQ_A1, hQ_catA, hfl, hnontriv, hnot_gmod⟩

end NonVacuityWitness

/-! ### Section 6 Proof-Step Errata Counterexamples -/

section ErrataCounterexamples

private lemma homogeneousSubmodule_ideal_span_X0 :
    let 𝒮 := mvPolyGrade (Fin 2) ℚ
    let _ := (isGradedMod_algIntGrade 𝒮).decomposition
    IsHomogeneousSubmodule (algIntGrade 𝒮)
      (Ideal.span ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))) := by
  let S := MvPolynomial (Fin 2) ℚ
  let 𝒮 := mvPolyGrade (Fin 2) ℚ
  let _ := (isGradedMod_algIntGrade 𝒮).decomposition
  let I : Ideal S := Ideal.span {MvPolynomial.X (0 : Fin 2)}
  rw [isHomogeneousSubmodule_iff]
  intro p hp z
  rw [decompose_algIntGrade_eq 𝒮 p z]
  split_ifs with hz
  · change (MvPolynomial.decomposition.decompose' p z.toNat : S) ∈ I
    rw [MvPolynomial.decomposition.decompose'_apply]
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    have hmul : ∀ u : S, MvPolynomial.homogeneousComponent z.toNat (u * MvPolynomial.X 0) ∈ I := by
      intro u
      induction u using MvPolynomial.induction_on' with
      | monomial d c =>
        have hmon : MvPolynomial.monomial d c * MvPolynomial.X (0 : Fin 2) =
            MvPolynomial.monomial (d + Finsupp.single 0 1) c := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        have hhom : (MvPolynomial.monomial d c * MvPolynomial.X (0 : Fin 2)).IsHomogeneous
            ((d + Finsupp.single 0 1).degree) := by
          rw [hmon]
          exact MvPolynomial.isHomogeneous_monomial c rfl
        rw [MvPolynomial.homogeneousComponent_of_mem hhom]
        split_ifs
        · exact Ideal.mem_span_singleton'.mpr ⟨MvPolynomial.monomial d c, rfl⟩
        · exact I.zero_mem
      | add u₁ u₂ hu₁ hu₂ =>
        rw [add_mul, map_add]
        exact I.add_mem hu₁ hu₂
    exact hmul q
  · exact I.zero_mem

/-- **Counterexample 1 (`main.tex` Section 6, line 625)**: Over `A = ℚ`, `R = ℚ[X_0]`, and
`S = ℚ[X_0, X_1]`, there exists `X = N ⧸ M ∈ 𝔄(ℛ)(1)` (with `M = 0 ∈ gmod(ℛ)` and
`N = S ⧸ (X_0) ∈ gmod(𝒮)`) such that for *every* `n : ℕ`, `H^0_{ℛ_+}(X)_n` is nontrivial while
`H^0_{ℛ_+}(S)_n` is subsingleton (`= 0`), refuting the literal intermediate proof assertion
`H^0_{ℛ_+}(X)_n = H^0_{ℛ_+}(𝒮)_n` for `n ≫ 0`. -/
theorem erratum_sec6_line625_irrelevantTorsion_ne :
    let R := MvPolynomial (Fin 1) ℚ
    let S := MvPolynomial (Fin 2) ℚ
    let ℛ := mvPolyGrade (Fin 1) ℚ
    let 𝒮 := mvPolyGrade (Fin 2) ℚ
    let _ : Module R S := Module.compHom S polyEmbed12.toRingHom
    let _ : IsScalarTower ℚ R S := scalarTower_of_algHom polyEmbed12
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module R X) (_ : Module ℚ X)
      (_ : IsScalarTower ℚ R X) (𝒳 : ℤ → Submodule ℚ X),
      InCatA1 ℛ 𝒳 ∧
      ∀ n : ℕ,
        Nontrivial (submoduleGrade 𝒳 (irrelevantTorsion ℛ X) (n : ℤ)) ∧
        Subsingleton (submoduleGrade (algIntGrade 𝒮) (irrelevantTorsion ℛ S) (n : ℤ)) := by
  dsimp only
  let R := MvPolynomial (Fin 1) ℚ
  let S := MvPolynomial (Fin 2) ℚ
  let ℛ := mvPolyGrade (Fin 1) ℚ
  let 𝒮 := mvPolyGrade (Fin 2) ℚ
  let _ : Module R S := Module.compHom S polyEmbed12.toRingHom
  let _ : IsScalarTower ℚ R S := scalarTower_of_algHom polyEmbed12
  let I : Ideal S := Ideal.span {MvPolynomial.X (0 : Fin 2)}
  have hS_gmod : InGMod 𝒮 (algIntGrade 𝒮) := inGMod_algIntGrade 𝒮
  let N := S ⧸ I
  let 𝒩 := quotientGrade (algIntGrade 𝒮) I
  have hN_gmod : InGMod 𝒮 𝒩 := InGMod.quotient hS_gmod homogeneousSubmodule_ideal_span_X0
  let _ : IsGradedMod 𝒮 𝒩 := hN_gmod.isGradedMod
  let _ : Module R N := Module.compHom N polyEmbed12.toRingHom
  let _ : IsScalarTower ℚ R N := scalarTower_of_algHom polyEmbed12
  let _ : IsGradedMod ℛ 𝒩 :=
    ⟨hN_gmod.isGradedMod.isInternal, ⟨fun m k r v hr hv ↦
      @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩 hN_gmod.isGradedMod.graded_smul m k
        (polyEmbed12 r) v (polyEmbed12_graded m r hr) hv⟩⟩
  have hN_A1 : InCatA1 ℛ 𝒩 := by
    let M := PUnit.{1}
    let ℳ : ℤ → Submodule ℚ M := fun _ ↦ ⊥
    have hM_gr : IsGradedMod ℛ ℳ :=
      { isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
          (by rw [iSupIndep_def]; intro n; rw [disjoint_iff]; ext ⟨⟩; simp [ℳ])
          (by rw [eq_top_iff]; rintro ⟨⟩ _; exact Submodule.zero_mem _)
        graded_smul := { smul_mem := fun _ _ _ _ _ _ ↦ Submodule.zero_mem _ } }
    have hM_gmod : InGMod ℛ ℳ := InGMod.mk hM_gr inferInstance
    let ι : M →ₗ[R] N := 0
    have hrange : LinearMap.range ι = ⊥ := LinearMap.range_zero
    let e : (N ⧸ LinearMap.range ι) ≃ₗ[R] N := Submodule.quotEquivOfEqBot _ hrange
    rw [inCatA1_iff]
    refine ⟨inferInstance, S, inferInstance, inferInstance, 𝒮, inferInstance, inferInstance,
      polyEmbed12, polyEmbed12_injective, polyEmbed12_graded,
      M, inferInstance, inferInstance, inferInstance, inferInstance, ℳ,
      N, inferInstance, inferInstance, inferInstance, inferInstance, 𝒩,
      hM_gmod, hN_gmod, ι, fun x y _ ↦ Subsingleton.elim x y, IsGradedHom.zero (R := R) _ _,
      e, (isGradedEquiv_iff _ _ _).mpr fun z q ↦ ?_⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.mkQ _ v ∈ quotientGrade 𝒩 _ z ↔ v ∈ 𝒩 z
    rw [mem_quotientGrade]
    refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
    have hdiff : v - w ∈ LinearMap.range ι :=
      (Submodule.Quotient.eq (p := LinearMap.range ι)).mp hwv.symm
    rw [hrange, Submodule.mem_bot, sub_eq_zero] at hdiff
    rwa [hdiff]
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, 𝒩, hN_A1, fun n ↦ ⟨?_, ?_⟩⟩
  · -- `H^0_{ℛ_+}(N)_n` contains the nonzero element `mkQ (X_1 ^ n)` of degree `n`
    let y : N := I.mkQ ((MvPolynomial.X (1 : Fin 2)) ^ n)
    have hy_deg : y ∈ 𝒩 (n : ℤ) := by
      refine mem_quotientGrade.mpr ⟨(MvPolynomial.X (1 : Fin 2)) ^ n, ?_, rfl⟩
      rw [algIntGrade_natCast]
      exact MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) n
    have hy_tors : y ∈ irrelevantTorsion ℛ N := by
      refine mem_irrelevantTorsion_iff_grade.mpr ⟨1, fun r hr ↦ ?_⟩
      have hr_span : r ∈ Submodule.span ℚ (Set.range (MvPolynomial.X : Fin 1 → R)) := by
        rwa [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      have hφr_I : polyEmbed12 r ∈ I := by
        refine Submodule.span_induction ?_
          (by rw [map_zero]; exact I.zero_mem)
          (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact I.add_mem hu hv)
          (fun a _ _ hu ↦ by rw [map_smul, Algebra.smul_def]; exact I.mul_mem_left _ hu)
          hr_span
        rintro _ ⟨i, rfl⟩
        fin_cases i
        change polyEmbed12 (MvPolynomial.X 0) ∈ I
        rw [MvPolynomial.rename_X]
        exact Ideal.subset_span rfl
      change polyEmbed12 r • I.mkQ ((MvPolynomial.X (1 : Fin 2)) ^ n) = 0
      rw [← map_smul, smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right _ I hφr_I
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hmemI : ((MvPolynomial.X (1 : Fin 2) : S) ^ n) ∈ I :=
        (Submodule.Quotient.mk_eq_zero I).mp hy0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hmemI
      have hev :=
        congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1)) hq
      simp at hev
    exact ⟨⟨0, ⟨⟨y, hy_tors⟩, mem_submoduleGrade.mpr hy_deg⟩,
      fun h ↦ hy_ne (congrArg (fun z ↦ z.1.1) h.symm)⟩⟩
  · -- `H^0_{ℛ_+}(S)_n = 0` because `S = ℚ[X_0, X_1]` is a domain and `X_0^k ≠ 0`
    refine ⟨fun u v ↦ ?_⟩
    have hzero : ∀ w : submoduleGrade (algIntGrade 𝒮) (irrelevantTorsion ℛ S) (n : ℤ), w = 0 := by
      intro w
      obtain ⟨k, hk⟩ := mem_irrelevantTorsion_iff_grade.mp w.1.2
      have hXk_mem : (MvPolynomial.X (0 : Fin 1) : R) ^ k ∈ ℛ k :=
        MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) k
      have hprod0 : polyEmbed12 ((MvPolynomial.X (0 : Fin 1) : R) ^ k) * w.1.1 = 0 :=
        hk _ hXk_mem
      have hφXk : polyEmbed12 ((MvPolynomial.X (0 : Fin 1) : R) ^ k) =
          (MvPolynomial.X (0 : Fin 2) : S) ^ k := by
        rw [map_pow, MvPolynomial.rename_X]; rfl
      rw [hφXk] at hprod0
      have hX0_ne : ((MvPolynomial.X (0 : Fin 2) : S) ^ k) ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℚ))) h0
        simp at hev
      have hw0 : w.1.1 = 0 := (mul_eq_zero.mp hprod0).resolve_left hX0_ne
      exact Subtype.ext (Subtype.ext hw0)
    rw [hzero u, hzero v]

private noncomputable def fin1HomogeneousEquiv (A : Type) [CommRing A] (n : ℕ) :
    A ≃ₗ[A] mvPolyGrade (Fin 1) A n where
  toFun a := ⟨MvPolynomial.C a * (MvPolynomial.X (0 : Fin 1)) ^ n,
    (MvPolynomial.mem_homogeneousSubmodule n _).mpr
      (MvPolynomial.isHomogeneous_C_mul_X_pow a 0 n)⟩
  invFun p := p.1.coeff (Finsupp.single 0 n)
  left_inv a := by
    change (MvPolynomial.C a * (MvPolynomial.X (0 : Fin 1)) ^ n).coeff (Finsupp.single 0 n) = a
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    simp
  right_inv p := by
    apply Subtype.ext
    ext d
    change (MvPolynomial.C (p.1.coeff (Finsupp.single 0 n)) *
      (MvPolynomial.X (0 : Fin 1)) ^ n).coeff d = p.1.coeff d
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    by_cases hd : Finsupp.single (0 : Fin 1) n = d
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have hdeg_ne : d.degree ≠ n := by
        intro hdeg
        apply hd
        apply Finsupp.ext
        intro i
        have hsum : d.degree = d 0 := by
          rw [Finsupp.degree_apply]
          by_cases h0 : (0 : Fin 1) ∈ d.support
          · have hsup : d.support = {0} := by
              ext j; rw [Subsingleton.elim j 0]; simp [h0]
            rw [hsup, Finset.sum_singleton]
          · have hd0 : d 0 = 0 := Finsupp.notMem_support_iff.mp h0
            have hsup : d.support = ∅ := by
              ext j; rw [Subsingleton.elim j 0]; simp [h0]
            rw [hsup, Finset.sum_empty, hd0]
        rw [Subsingleton.elim i 0, Finsupp.single_eq_same, ← hsum, hdeg]
      exact (p.2.coeff_eq_zero hdeg_ne).symm
  map_add' a b := Subtype.ext (by
    change MvPolynomial.C (a + b) * _ = MvPolynomial.C a * _ + MvPolynomial.C b * _
    rw [map_add, add_mul])
  map_smul' r a := Subtype.ext (by
    change MvPolynomial.C (r * a) * _ = r • (MvPolynomial.C a * _)
    rw [map_mul, mul_assoc, Algebra.smul_def, MvPolynomial.algebraMap_eq])

/-- **Counterexample 2 (`main.tex` Section 6, line 651)**: Over the Noetherian ring `A = ℚ[T]` with
the 1-generated ideal `J = (T) = Ideal.span s` (`s = {T}`, `m = s.card = 1`), the graded polynomial
module `X = A[X_0] ∈ 𝔄(ℛ)` satisfies `J.depth (ModuleCat.of A (𝒳 n)) = 1` (`< ⊤`) for *every*
`n : ℕ`, refuting the literal off-by-one bound `r ≤ m - 1 = 0` on line 651 and showing that the
sharp generator bound `ideal_depth_le_card_generators` (`r ≤ m = 1`) is attained. -/
theorem erratum_sec6_line651_depth_eq_num_generators :
    let A := Polynomial ℚ
    let s : Finset A := {Polynomial.X}
    let J : Ideal A := Ideal.span (s : Set A)
    let ℛ := mvPolyGrade (Fin 1) A
    let 𝒳 := algIntGrade ℛ
    InCatA ℛ 𝒳 ∧
      s.card = 1 ∧
      ∀ n : ℕ,
        J.depth (ModuleCat.of A (𝒳 (n : ℤ))) = 1 ∧
        ((s.card - 1 : ℕ) : ℕ∞) < J.depth (ModuleCat.of A (𝒳 (n : ℤ))) := by
  dsimp only
  let A := Polynomial ℚ
  let s : Finset A := {Polynomial.X}
  let J : Ideal A := Ideal.span (s : Set A)
  let ℛ := mvPolyGrade (Fin 1) A
  let 𝒳 := algIntGrade ℛ
  have hX_catA : InCatA ℛ 𝒳 := (inGMod_algIntGrade ℛ).inCatA1.inCatA
  have hcard : s.card = 1 := Finset.card_singleton Polynomial.X
  have hJ_ne_top : J • (⊤ : Submodule A A) ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ J • (⊤ : Submodule A A) :=
      htop.symm ▸ (Submodule.mem_top : (1 : A) ∈ (⊤ : Submodule A A))
    have hle : J • (⊤ : Submodule A A) ≤ J := by
      rw [Submodule.smul_le]
      intro r hr a _
      exact J.mul_mem_right a hr
    have h1J : (1 : A) ∈ Ideal.span ({Polynomial.X} : Set A) := by
      simpa [J, s] using hle h1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h1J
    have hev := congrArg (Polynomial.eval 0) hq
    rw [Polynomial.eval_mul, Polynomial.eval_X, mul_zero, Polynomial.eval_one] at hev
    exact zero_ne_one hev
  have hdepth_A : J.depth (ModuleCat.of A A) = 1 := by
    apply le_antisymm
    · have hle := ideal_depth_le_card_generators (E := A) s hJ_ne_top
      simpa [J, hcard] using hle
    · rw [Ideal.depth_eq_sSup_length_isRegular J (ModuleCat.of A A) hJ_ne_top.lt_top]
      refine le_sSup ⟨[Polynomial.X], ?_, ?_, rfl⟩
      · refine ⟨⟨fun i hi ↦ ?_⟩, ?_⟩
        · have hi0 : i = 0 := by simpa using hi
          subst hi0
          intro q₁ q₂ hq
          obtain ⟨a₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
          obtain ⟨a₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
          have hbot : Ideal.ofList ([(Polynomial.X : A)].take 0) • (⊤ : Submodule A A) = ⊥ := by
            simp
          change Polynomial.X • Submodule.mkQ _ a₁ = Polynomial.X • Submodule.mkQ _ a₂ at hq
          rw [← map_smul, ← map_smul] at hq
          have hdiff : Polynomial.X • a₁ - Polynomial.X • a₂ ∈
              Ideal.ofList ([(Polynomial.X : A)].take 0) • (⊤ : Submodule A A) :=
            (Submodule.Quotient.eq _).mp hq
          rw [hbot, Submodule.mem_bot, sub_eq_zero, smul_eq_mul, smul_eq_mul] at hdiff
          rw [mul_left_cancel₀ Polynomial.X_ne_zero hdiff]
        · have hlist : Ideal.ofList [Polynomial.X] = J := by
            rw [Ideal.ofList_singleton]
            dsimp only [J, s]
            rw [Finset.coe_singleton]
          rw [hlist]
          exact hJ_ne_top.symm
      · intro r hr
        have hrX : r = Polynomial.X := List.mem_singleton.mp hr
        subst hrX
        exact Ideal.subset_span (by simp [s])
  refine ⟨hX_catA, hcard, fun n ↦ ?_⟩
  have heqv_n : A ≃ₗ[A] 𝒳 (n : ℤ) :=
    (fin1HomogeneousEquiv A n).trans (LinearEquiv.ofEq _ _ (algIntGrade_natCast ℛ n).symm)
  have hdepth_n : J.depth (ModuleCat.of A (𝒳 (n : ℤ))) = 1 := by
    rw [← Ideal.depth_eq_of_linearEquiv J heqv_n, hdepth_A]
  refine ⟨hdepth_n, ?_⟩
  rw [hcard, hdepth_n]
  decide

end ErrataCounterexamples

end Papers.arxiv_2401_02751
