module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Bivariate
public import Papers.arxiv_2402_14613.Orbits

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bivariate $\phi$-Products and the Two Key Coefficient-Polynomial Lemmas

This module formalizes bivariate polynomial diamond products ($\phi$-products), the separable sum
representation $\phi(X, Y) = \sum_{s=1}^r u_s(X) v_s(Y)$, the two key lemmas of Subsection 3.1
(`Lma:Coeff-Polys` and `Lma:Main-Lemma`), Remark 3.3(ii), and the prime-divisor characterization
of subfield generation from Kölsch, Krompholz, and Kyureghyan (*Factorization and irreducibility of
composed products*, `arXiv:2402.14613v1`).

## Main declarations

- `Papers.arxiv_2402_14613.phiOp`, `isDiamondProduct_phiOp`: the bivariate $\phi$-product
  $\phi(\alpha, \beta) = \mathrm{aevalAeval}\,\alpha\,\beta\,\phi$ for $\phi \in F[X][Y]$ and its
  diamond-product invariance on arbitrary subsets $A, B \subseteq K$.
- `Papers.arxiv_2402_14613.bivariateTensorSum`, `aevalAeval_bivariateTensorSum`: the tensor-sum
  representation $\sum_{s} u_s(X) v_s(Y) \in F[X][Y]$.
- `Papers.arxiv_2402_14613.phiOp_frobZPow_left_eq_iff`,
  `Papers.arxiv_2402_14613.phiOp_frobZPow_right_eq_iff`: Lemma 3.1 (both left and right forms).
- `Papers.arxiv_2402_14613.forall_phiOp_frobZPow_left_imp_iff`,
  `Papers.arxiv_2402_14613.forall_phiOp_frobZPow_right_imp_iff`: Lemma 3.2 (both left and right
  forms).
- `Papers.arxiv_2402_14613.injOn_phiOp_conjugates_left`: Remark 3.3(ii), pairwise distinctness of
  $\phi(\alpha, \beta), \phi(\alpha^q, \beta), \dots, \phi(\alpha^{q^{m-1}}, \beta)$.
- `Papers.arxiv_2402_14613.adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd`: prime-divisor
  criterion $\mathbb{F}_q(z_1, \dots, z_r) = \mathbb{F}_{q^m} \iff \forall p \mid m\text{ prime},\;
  \exists s,\; z_s^{q^{m/p}} \neq z_s$.

## Source correspondence

- `conjugate-cancellation.tex` lines 464–544: $\phi$-products, Lemma 3.1,
  Lemma 3.2, and Remark 3.3(ii).
- `conjugate-cancellation.tex` lines 610–612: prime-divisor criterion for
  $\mathbb{F}_q(u_1(\alpha), \dots, u_r(\alpha)) = \mathbb{F}_{q^m}$.

## Formalization Notes

None in this module.
-/

public section

open scoped IntermediateField Polynomial Polynomial.Bivariate
open Polynomial

namespace Papers.arxiv_2402_14613

/-! ### 1. Bivariate $\phi$-Products and Tensor-Sum Representations -/

section PhiProductDefs

/-- The diamond-product operation on `K` induced by a bivariate polynomial `φ : F[X][Y]`, evaluating
`X` (inner variable) at `α` and `Y` (outer variable) at `β` via `Polynomial.aevalAeval α β φ`. -/
noncomputable def phiOp (F K : Type*) [Field F] [Field K] [Algebra F K] (φ : F[X][Y]) :
    K → K → K :=
  fun α β ↦ Polynomial.aevalAeval α β φ

/-- Definitional unfolding of `phiOp`. -/
theorem phiOp_def (F K : Type*) [Field F] [Field K] [Algebra F K] (φ : F[X][Y]) :
    phiOp F K φ = fun α β ↦ Polynomial.aevalAeval α β φ := by
  rfl

/-- Pointwise evaluation of `phiOp F K φ` at `(α, β)` via `Polynomial.aevalAeval`. -/
theorem phiOp_apply (F K : Type*) [Field F] [Field K] [Algebra F K] (φ : F[X][Y]) (α β : K) :
    phiOp F K φ α β = Polynomial.aevalAeval α β φ := by
  rfl

/-- Every bivariate polynomial `φ : F[X][Y]` commutes with any `F`-algebra endomorphism of `K`. -/
theorem algHom_phiOp {F K : Type*} [Field F] [Field K] [Algebra F K] (σ : K →ₐ[F] K)
    (φ : F[X][Y]) (α β : K) :
    σ (phiOp F K φ α β) = phiOp F K φ (σ α) (σ β) := by
  rw [phiOp_apply, phiOp_apply]
  let h₁ : F[X][Y] →ₐ[F] K := σ.comp (Polynomial.aevalAeval α β)
  let h₂ : F[X][Y] →ₐ[F] K := Polynomial.aevalAeval (σ α) (σ β)
  have heq : h₁ = h₂ := by
    apply Polynomial.aevalAevalEquiv F K |>.symm.injective
    ext <;> simp [h₁, h₂]
  exact DFunLike.congr_fun heq φ

/-- Every bivariate polynomial `φ : F[X][Y]` induces a diamond product on any subsets `A, B ⊆ K`. -/
theorem isDiamondProduct_phiOp (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (A B : Set K) (φ : F[X][Y]) :
    IsDiamondProduct F K A B (phiOp F K φ) := by
  rw [isDiamondProduct_def]
  intro α _ β _
  let instF : Fintype F := Fintype.ofFinite F
  have h := algHom_phiOp (FiniteField.frobeniusAlgHom F K) φ α β
  simpa [FiniteField.frobeniusAlgHom_apply, Nat.card_eq_fintype_card] using h

/-- Integer Frobenius powers commute with `phiOp F K φ` unconditionally on algebraic `K / F`. -/
@[simp]
theorem frobZPow_phiOp {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (φ : F[X][Y]) (k : ℤ) (α β : K) :
    frobZPow F K k (phiOp F K φ α β) =
      phiOp F K φ (frobZPow F K k α) (frobZPow F K k β) :=
  algHom_phiOp (frobZPow F K k).toAlgHom φ α β

/-- The tensor-sum bivariate polynomial $\sum_{s \in \iota} u_s(X) v_s(Y) \in F[X][Y]$ indexed by a
finite type `ι`. -/
noncomputable def bivariateTensorSum {F ι : Type*} [Field F] [Fintype ι]
    (u v : ι → F[X]) : F[X][Y] :=
  ∑ s : ι, Polynomial.C (u s) * (v s).map Polynomial.C

/-- Definitional unfolding of `bivariateTensorSum`. -/
theorem bivariateTensorSum_def {F ι : Type*} [Field F] [Fintype ι] (u v : ι → F[X]) :
    bivariateTensorSum u v = ∑ s : ι, Polynomial.C (u s) * (v s).map Polynomial.C := by
  rfl

private lemma aevalAeval_map_C {F K : Type*} [Field F] [Field K] [Algebra F K]
    (α β : K) (q : F[X]) :
    Polynomial.aevalAeval α β (q.map Polynomial.C) = Polynomial.aeval β q := by
  rw [← Polynomial.Bivariate.swap_C, Polynomial.Bivariate.aevalAeval_swap,
    Polynomial.aevalAeval_C]

/-- Evaluating `bivariateTensorSum u v` at `(α, β)` produces
`∑ s, aeval α (u s) * aeval β (v s)`. -/
@[simp]
theorem phiOp_bivariateTensorSum {F K ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (u v : ι → F[X]) (α β : K) :
    phiOp F K (bivariateTensorSum u v) α β =
      ∑ s : ι, Polynomial.aeval α (u s) * Polynomial.aeval β (v s) := by
  rw [phiOp_apply, bivariateTensorSum_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, Polynomial.aevalAeval_C, aevalAeval_map_C]

/-- Swapping `X` and `Y` in `bivariateTensorSum u v` exchanges `u` and `v`. -/
theorem swap_bivariateTensorSum {F ι : Type*} [Field F] [Fintype ι] (u v : ι → F[X]) :
    Polynomial.Bivariate.swap (bivariateTensorSum u v) = bivariateTensorSum v u := by
  rw [bivariateTensorSum_def, bivariateTensorSum_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, Polynomial.Bivariate.swap_C, Polynomial.Bivariate.swap_map_C, mul_comm]

end PhiProductDefs

/-! ### 2. Two Key Lemmas (`Lma:Coeff-Polys` and `Lma:Main-Lemma`) and Remark 3.3(ii) -/

section TwoKeyLemmas

private lemma aeval_frobZPow {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (k : ℤ) (α : K) (p : F[X]) :
    Polynomial.aeval (frobZPow F K k α) p = frobZPow F K k (Polynomial.aeval α p) := by
  simpa using Polynomial.aeval_algHom_apply (frobZPow F K k).toAlgHom α p

/-- **Lemma 3.1** (right-sided cancellation form): if
`φ = bivariateTensorSum u v`, `α ∈ IntermediateField.frobeniusPow F K m`, and `(v s)(β)` is
linearly independent over `frobeniusPow F K m`, then for every `k : ℕ`,
`φ(α^{q^k}, β) = φ(α, β)` holds iff `aeval α (u s) ∈ frobeniusPow F K k` for all `s`. -/
theorem phiOp_frobZPow_left_eq_iff {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {r m : ℕ} (k : ℕ) {u v : Fin r → F[X]} {α β : K}
    (hα : α ∈ IntermediateField.frobeniusPow F K m)
    (hv_lin : LinearIndependent ↥(IntermediateField.frobeniusPow F K m)
      (fun s : Fin r ↦ Polynomial.aeval β (v s))) :
    phiOp F K (bivariateTensorSum u v) (α ^ Nat.card F ^ k) β =
      phiOp F K (bivariateTensorSum u v) α β ↔
      ∀ s : Fin r, Polynomial.aeval α (u s) ∈ IntermediateField.frobeniusPow F K k := by
  let E := IntermediateField.frobeniusPow F K m
  have hu_mem : ∀ s : Fin r, Polynomial.aeval α (u s) ∈ E := by
    intro s
    have hval : E.val (Polynomial.aeval (⟨α, hα⟩ : E) (u s)) = Polynomial.aeval α (u s) :=
      (Polynomial.aeval_algHom_apply E.val (⟨α, hα⟩ : E) (u s)).symm
    rw [← hval]
    exact (Polynomial.aeval (⟨α, hα⟩ : E) (u s)).2
  have hu_pow_eq : ∀ s : Fin r,
      Polynomial.aeval (α ^ Nat.card F ^ k) (u s) =
        (Polynomial.aeval α (u s)) ^ Nat.card F ^ k := by
    intro s
    let instF : Fintype F := Fintype.ofFinite F
    have h := (Polynomial.aeval_algHom_apply (FiniteField.frobeniusAlgHom F K ^ k) α (u s)).symm
    simpa [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card] using h.symm
  rw [phiOp_bivariateTensorSum, phiOp_bivariateTensorSum]
  constructor
  · intro heq
    have hsub0 : ∑ s : Fin r,
        (Polynomial.aeval α (u s) - (Polynomial.aeval α (u s)) ^ Nat.card F ^ k) *
          Polynomial.aeval β (v s) = 0 := by
      have h1 : ∑ s : Fin r,
          (Polynomial.aeval α (u s) - Polynomial.aeval (α ^ Nat.card F ^ k) (u s)) *
            Polynomial.aeval β (v s) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, heq, sub_self]
      simpa only [hu_pow_eq] using h1
    let c : Fin r → E := fun s ↦
      ⟨Polynomial.aeval α (u s) - (Polynomial.aeval α (u s)) ^ Nat.card F ^ k,
        sub_mem (hu_mem s) (pow_mem (hu_mem s) _)⟩
    have hlin0 : ∑ s : Fin r, c s • Polynomial.aeval β (v s) = 0 := by
      simpa [c, Algebra.smul_def] using hsub0
    have hc0 := Fintype.linearIndependent_iff.mp hv_lin c hlin0
    intro s
    rw [IntermediateField.mem_frobeniusPow]
    have hs0 : (c s : K) = 0 := congrArg Subtype.val (hc0 s)
    exact sub_eq_zero.mp hs0 |>.symm
  · intro hmem
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hu_pow_eq s, IntermediateField.mem_frobeniusPow.mp (hmem s)]

/-- Symmetric left-sided version of Lemma 3.1: under `F_{q^n}`-linear
independence of `(u s)(α)`, `φ(α, β^{q^k}) = φ(α, β)` iff `aeval β (v s) ∈ frobeniusPow F K k`
for all `s`. -/
theorem phiOp_frobZPow_right_eq_iff {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {r n : ℕ} (k : ℕ) {u v : Fin r → F[X]} {α β : K}
    (hβ : β ∈ IntermediateField.frobeniusPow F K n)
    (hu_lin : LinearIndependent ↥(IntermediateField.frobeniusPow F K n)
      (fun s : Fin r ↦ Polynomial.aeval α (u s))) :
    phiOp F K (bivariateTensorSum u v) α (β ^ Nat.card F ^ k) =
      phiOp F K (bivariateTensorSum u v) α β ↔
      ∀ s : Fin r, Polynomial.aeval β (v s) ∈ IntermediateField.frobeniusPow F K k := by
  have hswap : ∀ x y : K,
      phiOp F K (bivariateTensorSum u v) x y = phiOp F K (bivariateTensorSum v u) y x := by
    intro x y
    rw [phiOp_bivariateTensorSum, phiOp_bivariateTensorSum]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [hswap, hswap α β]
  exact phiOp_frobZPow_left_eq_iff k hβ hu_lin

/-- **Lemma 3.2** (right-sided cancellation form): for `0 < m`,
`α ∈ primitiveElements F K m`, and `(v s)(β)` linearly independent over `frobeniusPow F K m`,
`(∀ k : ℤ, φ(α, β) = φ(frobZPow F K k α, β) → α = frobZPow F K k α)` holds if and only if
`IntermediateField.adjoin F (Set.range fun s ↦ aeval α (u s)) = frobeniusPow F K m`. -/
theorem forall_phiOp_frobZPow_left_imp_iff
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K]
    {r m : ℕ} (hm : 0 < m) {u v : Fin r → F[X]} {α β : K}
    (hα : α ∈ primitiveElements F K m)
    (hv_lin : LinearIndependent ↥(IntermediateField.frobeniusPow F K m)
      (fun s : Fin r ↦ Polynomial.aeval β (v s))) :
    (∀ k : ℤ,
      phiOp F K (bivariateTensorSum u v) α β =
        phiOp F K (bivariateTensorSum u v) (frobZPow F K k α) β →
      α = frobZPow F K k α) ↔
      IntermediateField.adjoin F (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)) =
        IntermediateField.frobeniusPow F K m := by
  let E := IntermediateField.frobeniusPow F K m
  let L := IntermediateField.adjoin F (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s))
  have hα_mem : α ∈ E := (mem_primitiveElements.mp hα).1
  have hu_mem : ∀ s : Fin r, Polynomial.aeval α (u s) ∈ E := by
    intro s
    have hval : E.val (Polynomial.aeval (⟨α, hα_mem⟩ : E) (u s)) = Polynomial.aeval α (u s) :=
      (Polynomial.aeval_algHom_apply E.val (⟨α, hα_mem⟩ : E) (u s)).symm
    rw [← hval]
    exact (Polynomial.aeval (⟨α, hα_mem⟩ : E) (u s)).2
  have hLE : L ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hu_mem)
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hm
  constructor
  · intro himp
    have hfdL : FiniteDimensional F L := by
      have : Module.Finite F ↥E.toSubalgebra.toSubmodule := hfdE
      exact Submodule.finiteDimensional_of_le
        (show L.toSubalgebra.toSubmodule ≤ E.toSubalgebra.toSubmodule from hLE)
    let k := Module.finrank F L
    have hk_pos : 0 < k := Module.finrank_pos
    have hk_le : k ≤ m := by
      have hle := finrank_le_of_intermediateField_le hLE
      rwa [finrank_frobeniusPow_eq hm] at hle
    have hu_in_k :
        ∀ s : Fin r, Polynomial.aeval α (u s) ∈ IntermediateField.frobeniusPow F K k := by
      intro s
      have hsL : Polynomial.aeval α (u s) ∈ L :=
        IntermediateField.subset_adjoin F _ ⟨s, rfl⟩
      rw [IntermediateField.mem_frobeniusPow]
      have hfixL : (⟨Polynomial.aeval α (u s), hsL⟩ : L) ^ Nat.card F ^ k =
          ⟨Polynomial.aeval α (u s), hsL⟩ := by
        let instF : Fintype F := Fintype.ofFinite F
        have hfinL : Finite L := Module.finite_of_finite F
        let instL : Fintype L := Fintype.ofFinite L
        have hcardL : Fintype.card L = Nat.card F ^ k := by
          rw [Nat.card_eq_fintype_card]
          exact Module.card_eq_pow_finrank
        rw [← hcardL]
        exact FiniteField.pow_card _
      exact congrArg Subtype.val hfixL
    have hphi_eq : phiOp F K (bivariateTensorSum u v) α β =
        phiOp F K (bivariateTensorSum u v) (frobZPow F K (k : ℤ) α) β := by
      rw [frobZPow_natCast]
      exact ((phiOp_frobZPow_left_eq_iff k hα_mem hv_lin).mpr hu_in_k).symm
    have hα_eq := himp (k : ℤ) hphi_eq
    have hmod : (0 : ℤ) ≡ (k : ℤ) [ZMOD m] := by
      rw [← frobZPow_eq_iff_modEq hm hα, frobZPow_zero]
      exact hα_eq
    have hdvd : m ∣ k := by
      rw [Int.modEq_iff_dvd, sub_zero] at hmod
      exact Int.ofNat_dvd.mp hmod
    have hkm : k = m := Nat.le_antisymm hk_le (Nat.le_of_dvd hk_pos hdvd)
    apply IntermediateField.eq_of_le_of_finrank_eq hLE
    rw [finrank_frobeniusPow_eq hm]
    exact hkm
  · intro hL_eq k hphi_eq
    let sNat : ℕ := Int.natAbs k + 1
    have hnonneg : 0 ≤ k + (sNat * m : ℕ) := by
      have h1 : -((Int.natAbs k : ℕ) : ℤ) ≤ k := neg_le_of_abs_le (by simp)
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hs : (sNat : ℤ) ≤ (sNat : ℤ) * (m : ℤ) :=
        le_mul_of_one_le_right (Int.natCast_nonneg sNat) hm1
      push_cast
      dsimp [sNat] at *
      linarith
    let N := (k + (sNat * m : ℕ)).toNat
    have hN_cast : (N : ℤ) = k + (sNat : ℤ) * (m : ℤ) := by
      change ((k + (sNat * m : ℕ)).toNat : ℤ) = k + (sNat : ℤ) * (m : ℤ)
      rw [Int.toNat_of_nonneg hnonneg]
      push_cast
      rfl
    have hN_pos : 1 ≤ N := by
      have h1 : -((Int.natAbs k : ℕ) : ℤ) ≤ k := neg_le_of_abs_le (by simp)
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hs : (sNat : ℤ) ≤ (sNat : ℤ) * (m : ℤ) :=
        le_mul_of_one_le_right (Int.natCast_nonneg sNat) hm1
      have hgt : (1 : ℤ) ≤ (N : ℤ) := by
        rw [hN_cast]
        dsimp [sNat] at *
        linarith
      exact_mod_cast hgt
    have hNk : (N : ℤ) ≡ k [ZMOD m] := by
      rw [hN_cast, Int.modEq_iff_dvd]
      refine ⟨-(sNat : ℤ), ?_⟩
      ring
    have hfrobN : frobZPow F K k α = α ^ Nat.card F ^ N := by
      rw [← frobZPow_eq_of_modEq hα_mem hNk, frobZPow_natCast]
    rw [hfrobN] at hphi_eq
    have hu_in_N := (phiOp_frobZPow_left_eq_iff N hα_mem hv_lin).mp hphi_eq.symm
    have hE_le_N : E ≤ IntermediateField.frobeniusPow F K N := by
      change IntermediateField.frobeniusPow F K m ≤ IntermediateField.frobeniusPow F K N
      rw [← hL_eq]
      exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hu_in_N)
    have hfdN : FiniteDimensional F ↥(IntermediateField.frobeniusPow F K N) :=
      finiteDimensional_frobeniusPow_of_pos F K hN_pos
    have hinf_eq : E ⊓ IntermediateField.frobeniusPow F K N = E := inf_eq_left.mpr hE_le_N
    have hgcd_eq : IntermediateField.frobeniusPow F K (Nat.gcd m N) = E := by
      rw [← frobeniusPow_inf_eq_gcd, hinf_eq]
    have hgcd_pos : 0 < Nat.gcd m N := Nat.gcd_pos_of_pos_left N hm
    have hm_gcd : Nat.gcd m N = m := by
      have hfr := congrArg (fun S : IntermediateField F K ↦ Module.finrank F S) hgcd_eq
      rwa [finrank_frobeniusPow_eq hgcd_pos, finrank_frobeniusPow_eq hm] at hfr
    have hm_dvd_N : m ∣ N := hm_gcd ▸ Nat.gcd_dvd_right m N
    have h0N : (0 : ℤ) ≡ (N : ℤ) [ZMOD m] := by
      rw [Int.modEq_iff_dvd, sub_zero]
      exact_mod_cast hm_dvd_N
    have h0k : (0 : ℤ) ≡ k [ZMOD m] := h0N.trans hNk
    nth_rw 1 [← frobZPow_zero F K α]
    exact frobZPow_eq_of_modEq hα_mem h0k

/-- Symmetric left-sided version of Lemma 3.2: for `0 < n`,
`β ∈ primitiveElements F K n`, and `(u s)(α)` linearly independent over `frobeniusPow F K n`,
`(∀ k : ℤ, φ(α, β) = φ(α, frobZPow F K k β) → β = frobZPow F K k β)` holds iff
`IntermediateField.adjoin F (Set.range fun s ↦ aeval β (v s)) = frobeniusPow F K n`. -/
theorem forall_phiOp_frobZPow_right_imp_iff
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K]
    {r n : ℕ} (hn : 0 < n) {u v : Fin r → F[X]} {α β : K}
    (hβ : β ∈ primitiveElements F K n)
    (hu_lin : LinearIndependent ↥(IntermediateField.frobeniusPow F K n)
      (fun s : Fin r ↦ Polynomial.aeval α (u s))) :
    (∀ k : ℤ,
      phiOp F K (bivariateTensorSum u v) α β =
        phiOp F K (bivariateTensorSum u v) α (frobZPow F K k β) →
      β = frobZPow F K k β) ↔
      IntermediateField.adjoin F (Set.range fun s : Fin r ↦ Polynomial.aeval β (v s)) =
        IntermediateField.frobeniusPow F K n := by
  have hswap : ∀ x y : K,
      phiOp F K (bivariateTensorSum u v) x y = phiOp F K (bivariateTensorSum v u) y x := by
    intro x y
    rw [phiOp_bivariateTensorSum, phiOp_bivariateTensorSum]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  simp_rw [hswap]
  exact forall_phiOp_frobZPow_left_imp_iff hn hβ hu_lin

/-- **Remark 3.3(ii)**: if `α ∈ primitiveElements F K m` (`0 < m`), `(v s)(β)` is linearly
independent over `frobeniusPow F K m`, and `F(u₁(α), ..., uᵣ(α)) = frobeniusPow F K m`, then the
`m` values `φ(α^{q^i}, β)` for `0 ≤ i < m` are pairwise distinct. -/
theorem injOn_phiOp_conjugates_left
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K]
    {r m : ℕ} (hm : 0 < m) {u v : Fin r → F[X]} {α β : K}
    (hα : α ∈ primitiveElements F K m)
    (hv_lin : LinearIndependent ↥(IntermediateField.frobeniusPow F K m)
      (fun s : Fin r ↦ Polynomial.aeval β (v s)))
    (hadj : IntermediateField.adjoin F (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)) =
      IntermediateField.frobeniusPow F K m) :
    Set.InjOn (fun i : ℕ ↦ phiOp F K (bivariateTensorSum u v) (α ^ Nat.card F ^ i) β)
      (Finset.range m : Set ℕ) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hα_i : α ^ Nat.card F ^ i ∈ primitiveElements F K m :=
    (isFrobeniusInvariant_primitiveElements F K m).pow_natCard_pow hα i
  have hadj_i :
      IntermediateField.adjoin F
        (Set.range fun s : Fin r ↦ Polynomial.aeval (α ^ Nat.card F ^ i) (u s)) =
      IntermediateField.frobeniusPow F K m := by
    rw [← frobZPow_natCast F K i α]
    have hmap :
        (Set.range fun s : Fin r ↦ Polynomial.aeval (frobZPow F K (i : ℤ) α) (u s)) =
          (frobZPow F K (i : ℤ)) '' (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)) := by
      ext x
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨Polynomial.aeval α (u s), ⟨s, rfl⟩, (aeval_frobZPow (i : ℤ) α (u s)).symm⟩
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨s, aeval_frobZPow (i : ℤ) α (u s)⟩
    rw [hmap]
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy_mem : y ∈ IntermediateField.frobeniusPow F K m := by
        rw [← hadj]
        exact IntermediateField.subset_adjoin F _ hy
      exact (isFrobeniusInvariant_frobeniusPow F K m).frobZPow_mem hy_mem (i : ℤ)
    · intro x hx
      have hx_pre : frobZPow F K (-(i : ℤ)) x ∈
          IntermediateField.adjoin F (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)) := by
        rw [hadj]
        exact (isFrobeniusInvariant_frobeniusPow F K m).frobZPow_mem hx (-(i : ℤ))
      have himg : ∀ z ∈ IntermediateField.adjoin F
          (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)),
          frobZPow F K (i : ℤ) z ∈ IntermediateField.adjoin F
            ((frobZPow F K (i : ℤ)) '' (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s))) := by
        intro z hz
        have hle : IntermediateField.adjoin F
            (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)) ≤
            (IntermediateField.adjoin F
              ((frobZPow F K (i : ℤ)) ''
                (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)))).comap
              (frobZPow F K (i : ℤ)).toAlgHom := by
          rw [IntermediateField.adjoin_le_iff]
          intro w hw
          exact IntermediateField.subset_adjoin F _ ⟨w, hw, rfl⟩
        exact hle hz
      have hx' := himg _ hx_pre
      rwa [← frobZPow_add, add_neg_cancel, frobZPow_zero] at hx'
  have himp := (forall_phiOp_frobZPow_left_imp_iff hm hα_i hv_lin).mpr hadj_i
  have heq_frob : phiOp F K (bivariateTensorSum u v) (α ^ Nat.card F ^ i) β =
      phiOp F K (bivariateTensorSum u v)
        (frobZPow F K ((j : ℤ) - (i : ℤ)) (α ^ Nat.card F ^ i)) β := by
    dsimp at hij
    nth_rw 2 [← frobZPow_natCast F K i α]
    rw [← frobZPow_add, sub_add_cancel, frobZPow_natCast]
    exact hij
  have hα_eq := himp ((j : ℤ) - (i : ℤ)) heq_frob
  rw [← frobZPow_natCast F K i α, ← frobZPow_add, sub_add_cancel] at hα_eq
  have hmod := (frobZPow_eq_iff_modEq hm hα (i : ℤ) (j : ℤ)).mp hα_eq
  rw [Int.modEq_iff_dvd] at hmod
  obtain ⟨q, hq⟩ := hmod
  have hq0 : q = 0 := by
    by_contra hq_ne
    rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
    · have hle : (m : ℤ) * q ≤ (m : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg m)
      linarith
    · have hge : (m : ℤ) * 1 ≤ (m : ℤ) * q :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg m)
      linarith
  rw [hq0, mul_zero] at hq
  omega

/-- **Prime-Divisor Subfield Criterion**: for `0 < m` and a finite family `z : ι → K` with each
`z s ∈ frobeniusPow F K m`, `adjoin F (Set.range z) = frobeniusPow F K m` holds iff for every prime
divisor `p` of `m`, there exists `s : ι` with `z s ^ Nat.card F ^ (m / p) ≠ z s`. -/
theorem adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd
    {F K ι : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K]
    {m : ℕ} (hm : 0 < m) {z : ι → K}
    (hz : ∀ s : ι, z s ∈ IntermediateField.frobeniusPow F K m) :
    IntermediateField.adjoin F (Set.range z) = IntermediateField.frobeniusPow F K m ↔
      ∀ p : ℕ, p.Prime → p ∣ m → ∃ s : ι, z s ^ Nat.card F ^ (m / p) ≠ z s := by
  let E := IntermediateField.frobeniusPow F K m
  let L := IntermediateField.adjoin F (Set.range z)
  have hLE : L ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hz)
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hm
  constructor
  · intro h_eq p hp hpm
    by_contra h_all
    push Not at h_all
    have hmp_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
    have hmp_lt : m / p < m := Nat.div_lt_self hm hp.one_lt
    have hz_mp : ∀ s : ι, z s ∈ IntermediateField.frobeniusPow F K (m / p) :=
      fun s ↦ IntermediateField.mem_frobeniusPow.mpr (h_all s)
    have hL_le_mp : IntermediateField.frobeniusPow F K m ≤
        IntermediateField.frobeniusPow F K (m / p) := by
      rw [← h_eq]
      exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hz_mp)
    have hfd_mp : FiniteDimensional F ↥(IntermediateField.frobeniusPow F K (m / p)) :=
      finiteDimensional_frobeniusPow_of_pos F K hmp_pos
    have hfin_le := finrank_le_of_intermediateField_le hL_le_mp
    rw [finrank_frobeniusPow_eq hm, finrank_frobeniusPow_eq hmp_pos] at hfin_le
    omega
  · intro h_primes
    have hfdL : FiniteDimensional F L := by
      have : Module.Finite F ↥E.toSubalgebra.toSubmodule := hfdE
      exact Submodule.finiteDimensional_of_le
        (show L.toSubalgebra.toSubmodule ≤ E.toSubalgebra.toSubmodule from hLE)
    let k := Module.finrank F L
    have hk_pos : 0 < k := Module.finrank_pos
    have hk_dvd_m : k ∣ m := by
      let L_in_E : IntermediateField F E := L.comap E.val
      have htower := Module.finrank_mul_finrank F ↥L_in_E E
      have hequiv : ↥L_in_E ≃ₐ[F] L :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hLE x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      rw [LinearEquiv.finrank_eq hequiv.toLinearEquiv, finrank_frobeniusPow_eq hm] at htower
      exact ⟨Module.finrank ↥L_in_E E, htower.symm⟩
    by_contra hne
    have hkm_ne : k ≠ m := fun hkm ↦ hne (by
      apply IntermediateField.eq_of_le_of_finrank_eq hLE
      rw [finrank_frobeniusPow_eq hm]
      exact hkm)
    have hq_gt_one : 1 < m / k := by
      have hmul : k * (m / k) = m := Nat.mul_div_cancel' hk_dvd_m
      rcases Nat.eq_zero_or_pos (m / k) with h0 | hpos
      · rw [h0, mul_zero] at hmul; omega
      · by_contra hle1
        have h1 : m / k = 1 := by omega
        rw [h1, mul_one] at hmul
        exact hkm_ne hmul
    let p := (m / k).minFac
    have hp : p.Prime := Nat.minFac_prime hq_gt_one.ne'
    have hp_dvd_mk : p ∣ m / k := Nat.minFac_dvd (m / k)
    have hpm : p ∣ m := by
      obtain ⟨u, hu⟩ := hp_dvd_mk
      refine ⟨k * u, ?_⟩
      calc
        m = k * (m / k) := (Nat.mul_div_cancel' hk_dvd_m).symm
        _ = k * (p * u) := by rw [hu]
        _ = p * (k * u) := by ring
    have hk_dvd_mp : k ∣ m / p := by
      obtain ⟨u, hu⟩ := hp_dvd_mk
      have hmul : m = p * (k * u) := by
        calc
          m = k * (m / k) := (Nat.mul_div_cancel' hk_dvd_m).symm
          _ = k * (p * u) := by rw [hu]
          _ = p * (k * u) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
      exact dvd_mul_right k u
    obtain ⟨s, hs_ne⟩ := h_primes p hp hpm
    have hsL : z s ∈ L := IntermediateField.subset_adjoin F _ ⟨s, rfl⟩
    have hfix_k : z s ^ Nat.card F ^ k = z s := by
      let instF : Fintype F := Fintype.ofFinite F
      have hfinL : Finite L := Module.finite_of_finite F
      let instL : Fintype L := Fintype.ofFinite L
      have hcardL : Fintype.card L = Nat.card F ^ k := by
        rw [Nat.card_eq_fintype_card]
        exact Module.card_eq_pow_finrank
      have hsub : (⟨z s, hsL⟩ : L) ^ Fintype.card L = ⟨z s, hsL⟩ := FiniteField.pow_card _
      rw [hcardL] at hsub
      exact congrArg Subtype.val hsub
    have hmem_k : z s ∈ IntermediateField.frobeniusPow F K k :=
      IntermediateField.mem_frobeniusPow.mpr hfix_k
    have hmem_mp : z s ∈ IntermediateField.frobeniusPow F K (m / p) :=
      IntermediateField.frobeniusPow_le_of_dvd hk_dvd_mp hmem_k
    exact hs_ne (IntermediateField.mem_frobeniusPow.mp hmem_mp)

end TwoKeyLemmas

end Papers.arxiv_2402_14613
