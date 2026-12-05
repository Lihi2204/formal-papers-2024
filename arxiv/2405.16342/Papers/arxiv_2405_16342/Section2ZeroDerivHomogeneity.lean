module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jooyoung Shin, "Jacobson radicals of Ore
   extensions", arXiv:2405.16342, https://arxiv.org/abs/2405.16342v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16342.Defs

import PaperLib.RingTheory.Jacobson.NormalizingBasis
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Section 2 (Part 2a): Homogeneity of $J(R[x;\sigma,0])$

This module formalizes the $D = 0$ scaling automorphisms and the homogeneity theorem for
$J(R[x;\sigma,0])$ over an arbitrary field $F$ of any characteristic (Bedi–Ram 1980, background
cited in `main.tex:64,171`).

## Main definitions and results

- `zeroDerivScaleXAlgHom`, `zeroDerivScaleXAlgEquiv`: scaling $X \mapsto u \cdot X$ for $D = 0$.
- `monomial_coeff_mem_jacobson_zeroDeriv`: homogeneity of $J(R[x;\sigma,0])$ via Vandermonde
  interpolation (and finite-dimensional base change over finite fields).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_16342

open TauCeti TauCeti.OreExtension
open scoped TensorProduct BigOperators

/-! ### Scaling Automorphisms and Homogeneity for $D = 0$ -/

section ZeroDerivHomogeneity

/-- For $D = 0$ and any unit `u : Kˣ`, scaling $X \mapsto u \cdot X$ is a $K$-algebra
automorphism of `OreExtension σ 0`. -/
noncomputable def zeroDerivScaleXAlgHom {K S : Type*} [CommSemiring K] [Semiring S] [Algebra K S]
    (σ : S →ₐ[K] S) (u : Kˣ) : OreExtension σ 0 →ₐ[K] OreExtension σ 0 :=
  liftAlgHom CAlgHom ((u : K) • X) fun a ↦ by
    simp only [CAlgHom_eq_C, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    rw [smul_mul_assoc, X_mul_C_zero, mul_smul_comm]

@[simp]
theorem zeroDerivScaleXAlgHom_C {K S : Type*} [CommSemiring K] [Semiring S] [Algebra K S]
    (σ : S →ₐ[K] S) (u : Kˣ) (a : S) :
    zeroDerivScaleXAlgHom σ u (C a) = C a := by
  simp [zeroDerivScaleXAlgHom]

@[simp]
theorem zeroDerivScaleXAlgHom_X {K S : Type*} [CommSemiring K] [Semiring S] [Algebra K S]
    (σ : S →ₐ[K] S) (u : Kˣ) :
    zeroDerivScaleXAlgHom σ u X = (u : K) • X := by
  simp [zeroDerivScaleXAlgHom]

/-- The $K$-algebra automorphism of `OreExtension σ 0` scaling $X \mapsto u \cdot X$
(inverse $X \mapsto u^{-1} \cdot X$). -/
noncomputable def zeroDerivScaleXAlgEquiv {K S : Type*} [CommSemiring K] [Semiring S]
    [Algebra K S] (σ : S →ₐ[K] S) (u : Kˣ) : OreExtension σ 0 ≃ₐ[K] OreExtension σ 0 :=
  AlgEquiv.ofAlgHom
    (zeroDerivScaleXAlgHom σ u)
    (zeroDerivScaleXAlgHom σ u⁻¹)
    (algHom_ext
      (fun a ↦ by simp)
      (by simp [smul_smul]))
    (algHom_ext
      (fun a ↦ by simp)
      (by simp [smul_smul]))

theorem zeroDerivScaleXAlgEquiv_monomial {K S : Type*} [CommSemiring K] [Semiring S]
    [Algebra K S] (σ : S →ₐ[K] S) (u : Kˣ) (j : ℕ) (a : S) :
    zeroDerivScaleXAlgEquiv σ u (monomial j a) = (u : K) ^ j • monomial j a := by
  change zeroDerivScaleXAlgHom σ u (monomial j a) = _
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, zeroDerivScaleXAlgHom_C,
    zeroDerivScaleXAlgHom_X, smul_pow, mul_smul_comm]

/-- Vandermonde homogeneity lemma: if a field `K` has `n + 1` distinct units, then for every
$f \in J(S[x;\sigma,0])$ with $\deg f \le n$ and every $k \le n$, the monomial
$C(\mathrm{coeff}\ f\ k) X^k$ lies in $J(S[x;\sigma,0])$. -/
private theorem monomial_coeff_mem_jacobson_of_inj_units {K S : Type*} [Field K] [Ring S]
    [Algebra K S] {σ : S →ₐ[K] S} {f : OreExtension σ 0}
    (hf : f ∈ Ring.jacobson (OreExtension σ 0)) {n : ℕ} (hdeg : f.natDegree ≤ n)
    (β : Fin (n + 1) → Kˣ) (hβ : Function.Injective β) (k : Fin (n + 1)) :
    monomial (k : ℕ) (coeff f k) ∈ Ring.jacobson (OreExtension σ 0) := by
  have hf_sum : f = ∑ j : Fin (n + 1), monomial (j : ℕ) (coeff f j) := by
    ext m
    rw [finsetSum_coeff]
    simp only [coeff_monomial]
    by_cases hm : m < n + 1
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (n + 1))]
      · simp
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h ↦ (hj (Fin.ext h)).elim
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < m)]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.vandermonde (fun i ↦ (β i : K))
  have hdet : V.det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (Units.val_injective.comp hβ)
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet)
  have hmem_sum : ∑ i : Fin (n + 1), V⁻¹ k i • zeroDerivScaleXAlgEquiv σ (β i) f ∈
      Ring.jacobson (OreExtension σ 0) := by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi : zeroDerivScaleXAlgEquiv σ (β i) f ∈ Ring.jacobson (OreExtension σ 0) :=
      (RingEquiv.mem_jacobson_iff (zeroDerivScaleXAlgEquiv σ (β i)).toRingEquiv).mpr hf
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hi
  have hcalc : ∑ i : Fin (n + 1), V⁻¹ k i • zeroDerivScaleXAlgEquiv σ (β i) f =
      monomial (k : ℕ) (coeff f k) := by
    have hstep : ∀ i : Fin (n + 1),
        V⁻¹ k i • zeroDerivScaleXAlgEquiv σ (β i) f =
        ∑ j : Fin (n + 1), (V⁻¹ k i * V i j) • monomial (j : ℕ) (coeff f j) := fun i ↦ by
      conv_lhs => rw [hf_sum]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zeroDerivScaleXAlgEquiv_monomial, smul_smul]
      rfl
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (n + 1),
        ∑ i : Fin (n + 1), (V⁻¹ k i * V i j) • monomial (σ := σ) (δ := 0) (j : ℕ) (coeff f j) =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) k j •
          monomial (σ := σ) (δ := 0) (j : ℕ) (coeff f j) :=
      fun j ↦ by
        rw [← Finset.sum_smul]
        congr 1
        exact congrFun (congrFun hinv k) j
    simp_rw [hinner]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Ne.symm hjk]
    · intro hnot
      exact (hnot (Finset.mem_univ k)).elim
  rwa [hcalc] at hmem_sum

/-- Every infinite field has `n + 1` distinct units for every `n : ℕ`. -/
private theorem exists_inj_units_of_infinite (F : Type*) [Field F] [Infinite F] (n : ℕ) :
    ∃ β : Fin (n + 1) → Fˣ, Function.Injective β := by
  let e : ℕ ↪ F := Infinite.natEmbedding F
  have hshift : ∃ k₀ : ℕ, ∀ m : ℕ, e (k₀ + m) ≠ 0 := by
    by_cases h0 : ∃ j : ℕ, e j = 0
    · obtain ⟨j, hj⟩ := h0
      refine ⟨j + 1, fun m hm ↦ ?_⟩
      have heq := e.injective (hm.trans hj.symm)
      omega
    · exact ⟨0, fun m hm ↦ h0 ⟨m, by simpa using hm⟩⟩
  obtain ⟨k₀, hk₀⟩ := hshift
  refine ⟨fun i ↦ Units.mk0 (e (k₀ + i)) (hk₀ i), fun i j hij ↦ ?_⟩
  have hval : e (k₀ + i) = e (k₀ + j) := congrArg Units.val hij
  have hnat := e.injective hval
  exact Fin.ext (by omega)

private theorem xPowSubX_separable {F : Type*} [Field F] {p : ℕ} [CharP F p] (n : ℕ) :
    (Polynomial.X ^ (p ^ (n + 2)) - Polynomial.X : Polynomial F).Separable := by
  refine ⟨0, -1, ?_⟩
  have hderiv :
      Polynomial.derivative (Polynomial.X ^ (p ^ (n + 2)) - Polynomial.X : Polynomial F) = -1 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hN0 : ((p ^ (n + 2) : ℕ) : F) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow (Nat.succ_ne_zero _)]
    rw [hN0, map_zero, zero_mul, zero_sub]
  rw [hderiv, zero_mul, zero_add, neg_mul_neg, one_mul]

private theorem xPowSubX_natDegree {F : Type*} [Field F] {N : ℕ} (hN : 2 ≤ N) :
    (Polynomial.X ^ N - Polynomial.X : Polynomial F).natDegree = N := by
  have hlt :
      (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ N : Polynomial F).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem exists_inj_units_of_separable_splits {F K : Type*} [Field F] [Field K] [Algebra F K]
    {P : Polynomial F} {N n : ℕ} (hN : n + 2 ≤ N) (hdeg : P.natDegree = N) (hsep : P.Separable)
    (hsplits : (P.map (algebraMap F K)).Splits) :
    ∃ β : Fin (n + 1) → Kˣ, Function.Injective β := by
  classical
  have hsepK : (P.map (algebraMap F K)).Separable := hsep.map
  have hnatDegK : (P.map (algebraMap F K)).natDegree = N := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hdeg]
  have hroots_card : (P.map (algebraMap F K)).roots.card = N := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hnatDegK]
  have hnodup : (P.map (algebraMap F K)).roots.Nodup := Polynomial.nodup_roots hsepK
  let s : Finset K := (P.map (algebraMap F K)).roots.toFinset.erase 0
  have hcard_s : n + 1 ≤ s.card := by
    have htoFinset : (P.map (algebraMap F K)).roots.toFinset.card = N := by
      rw [Multiset.toFinset_card_of_nodup hnodup, hroots_card]
    have herase : (P.map (algebraMap F K)).roots.toFinset.card - 1 ≤ s.card :=
      Finset.pred_card_le_card_erase
    omega
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨fun i ↦ Units.mk0 (e (Fin.castLE hcard_s i)).1
    (Finset.ne_of_mem_erase
      (show (e (Fin.castLE hcard_s i)).1 ∈ (P.map (algebraMap F K)).roots.toFinset.erase 0
        from (e _).2)),
    fun i j hij ↦ ?_⟩
  have hval : (e (Fin.castLE hcard_s i) : s) = e (Fin.castLE hcard_s j) :=
    Subtype.ext (congrArg Units.val hij)
  exact Fin.castLE_injective hcard_s (e.injective hval)

/-- For any finite field `F` and `n : ℕ`, there exists a finite-dimensional field extension `K`
of `F` (the splitting field of $X^{p^{n+2}} - X$) having `n + 1` distinct units. -/
private theorem exists_finite_ext_inj_units.{u} (F : Type u) [Field F] [Finite F] (n : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K),
      ∃ β : Fin (n + 1) → Kˣ, Function.Injective β := by
  classical
  obtain ⟨p, hp_char⟩ := CharP.exists F
  have : CharP F p := hp_char
  have hp_pos : p ≠ 0 := by
    intro hp0
    subst hp0
    have : CharZero F := CharP.charP_to_charZero F
    have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    exact not_finite F
  have : NeZero p := ⟨hp_pos⟩
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_of_pos F p).out
  have hN_ge : n + 2 ≤ p ^ (n + 2) := by
    have h2 : 2 ≤ p := hp_prime.two_le
    have h1 : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
    have h3 : 2 ^ (n + 2) ≤ p ^ (n + 2) := Nat.pow_le_pow_left h2 (n + 2)
    omega
  let P : Polynomial F := Polynomial.X ^ (p ^ (n + 2)) - Polynomial.X
  let K := P.SplittingField
  obtain ⟨β, hβ⟩ := exists_inj_units_of_separable_splits (K := K) hN_ge
    (xPowSubX_natDegree (by omega)) (xPowSubX_separable n)
    (Polynomial.SplittingField.splits P)
  exact ⟨K, inferInstance, inferInstance, inferInstance, β, hβ⟩

private theorem linearIndepOn_singleton_one (F K : Type*) [Field F] [Field K] [Algebra F K] :
    LinearIndepOn F id ({(1 : K)} : Set K) := by
  have hli : LinearIndependent F (fun _ : ({(1 : K)} : Set K) ↦ (1 : K)) := by
    rw [linearIndependent_iff']
    intro s g hsum i _
    have h1 : (∑ j ∈ s, g j) • (1 : K) = 0 := by
      simpa [Finset.sum_smul] using hsum
    have h2 : ∑ j ∈ s, g j = 0 := by
      simpa using (smul_eq_zero.mp h1).resolve_right one_ne_zero
    have hs : s = {i} := by
      ext j
      constructor
      · intro hj
        simp only [Finset.mem_singleton]
        exact Subtype.ext (by
          have hj1 := j.2
          have hi1 := i.2
          simp only [Set.mem_singleton_iff] at hj1 hi1
          exact hj1.trans hi1.symm)
      · intro hj
        rw [Finset.mem_singleton.mp hj]
        exact ‹i ∈ s›
    simpa [hs] using h2
  rw [LinearIndepOn]
  convert hli using 1
  ext ⟨x, hx⟩
  exact hx

private noncomputable def tensorCoordMap {F K R : Type*} {d : ℕ} [Field F] [Field K] [Algebra F K]
    [Ring R] [Algebra F R] (b : Module.Basis (Fin d) F K) : K ⊗[F] R →ₗ[F] (Fin d → R) :=
  TensorProduct.lift
    { toFun := fun k ↦
        { toFun := fun r i ↦ b.repr k i • r
          map_add' := fun r₁ r₂ ↦ funext fun i ↦ smul_add _ _ _
          map_smul' := fun c r ↦ funext fun i ↦ smul_comm _ _ _ }
      map_add' := fun k₁ k₂ ↦ LinearMap.ext fun r ↦ funext fun i ↦ by
        simp [map_add, add_smul]
      map_smul' := fun c k ↦ LinearMap.ext fun r ↦ funext fun i ↦ by
        simp [map_smul, mul_smul] }

private theorem tensorCoordMap_tmul {F K R : Type*} {d : ℕ} [Field F] [Field K] [Algebra F K]
    [Ring R] [Algebra F R] (b : Module.Basis (Fin d) F K) (k : K) (r : R) (i : Fin d) :
    tensorCoordMap b (k ⊗ₜ[F] r) i = b.repr k i • r :=
  rfl

private theorem tensor_sum_coordMap {F K R : Type*} {d : ℕ} [Field F] [Field K] [Algebra F K]
    [Ring R] [Algebra F R] (b : Module.Basis (Fin d) F K) (s : K ⊗[F] R) :
    ∑ i : Fin d, (1 ⊗ₜ[F] tensorCoordMap b s i) * (b i ⊗ₜ[F] (1 : R)) = s := by
  induction s using TensorProduct.inductionOn with
  | tmul k r =>
    have hterm : ∀ i : Fin d,
        (1 ⊗ₜ[F] tensorCoordMap b (k ⊗ₜ[F] r) i) * (b i ⊗ₜ[F] (1 : R)) =
          (b.repr k i • b i) ⊗ₜ[F] r := fun i ↦ by
      rw [tensorCoordMap_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp_rw [hterm]
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  | add x y ihx ihy =>
    simp only [map_add, Pi.add_apply, TensorProduct.tmul_add, add_mul, Finset.sum_add_distrib,
      ihx, ihy]

private theorem tensorCoordMap_sum {F K R : Type*} {d : ℕ} [Field F] [Field K] [Algebra F K]
    [Ring R] [Algebra F R] (b : Module.Basis (Fin d) F K) (c : Fin d → R) (j : Fin d) :
    tensorCoordMap b (∑ i : Fin d, (1 ⊗ₜ[F] c i) * (b i ⊗ₜ[F] (1 : R))) j = c j := by
  rw [map_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin d,
      tensorCoordMap b ((1 ⊗ₜ[F] c i) * (b i ⊗ₜ[F] (1 : R))) j = if i = j then c j else 0 :=
    fun i ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, tensorCoordMap_tmul,
        b.repr_self, Finsupp.single_apply]
      split_ifs with h
      · subst h; simp
      · simp
  simp_rw [hterm]
  simp

private noncomputable def tensorNormalizingBasis {F K R : Type*} {d : ℕ} [Field F] [Field K]
    [Algebra F K] [Ring R] [Algebra F R] (b : Module.Basis (Fin d) F K) (i₀ : Fin d)
    (hb : b i₀ = 1) :
    ((Algebra.TensorProduct.includeRight : R →ₐ[F] K ⊗[F] R).range.toSubring).NormalizingBasis d :=
  let Rsub : Subalgebra F (K ⊗[F] R) :=
    (Algebra.TensorProduct.includeRight : R →ₐ[F] K ⊗[F] R).range
  { basis := fun i ↦ b i ⊗ₜ[F] (1 : R)
    aut := fun _ ↦ RingEquiv.refl Rsub.toSubring
    has_one := ⟨i₀, by rw [hb]; rfl⟩
    norm_mul := fun i ⟨_, r, rfl⟩ ↦ by
      change (b i ⊗ₜ[F] (1 : R)) * (1 ⊗ₜ[F] r) = (1 ⊗ₜ[F] r) * (b i ⊗ₜ[F] (1 : R))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, one_mul, mul_one]
    existsUnique_repr := fun s ↦ by
      classical
      refine ⟨fun i ↦ ⟨1 ⊗ₜ[F] tensorCoordMap b s i, ⟨tensorCoordMap b s i, rfl⟩⟩,
        (tensor_sum_coordMap b s).symm, ?_⟩
      intro c' hc'
      choose r' hr' using fun i ↦ (c' i).2
      have hc_eq : s = ∑ i : Fin d, (1 ⊗ₜ[F] r' i) * (b i ⊗ₜ[F] (1 : R)) := by
        rw [hc']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hr' i]
        rfl
      funext i
      apply Subtype.ext
      change (c' i : K ⊗[F] R) = 1 ⊗ₜ[F] tensorCoordMap b s i
      rw [← hr' i]
      change 1 ⊗ₜ[F] r' i = 1 ⊗ₜ[F] tensorCoordMap b s i
      rw [hc_eq, tensorCoordMap_sum] }

/-- Base change of `R` to `S := K ⊗[F] R` for a finite-dimensional field extension `K / F`:
constructs a normalizing basis of `S` over `(Algebra.TensorProduct.includeRight).range`. -/
private theorem exists_normalizingBasis_tensorProduct {F K R : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [Ring R] [Algebra F R] :
    ∃ (d : ℕ) (B :
      ((Algebra.TensorProduct.includeRight : R →ₐ[F] K ⊗[F] R).range.toSubring).NormalizingBasis d),
      (∀ i : Fin d, ∃ k : K, B.basis i = k ⊗ₜ[F] (1 : R)) ∧
      Function.Injective (Algebra.TensorProduct.includeRight : R →ₐ[F] K ⊗[F] R) := by
  classical
  have hli1 := linearIndepOn_singleton_one F K
  let b0 := Module.Basis.extend hli1
  let ι := hli1.extend (Set.subset_univ ({(1 : K)} : Set K))
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b0
  let d : ℕ := Fintype.card ι
  let eι : ι ≃ Fin d := Fintype.equivFin ι
  let b : Module.Basis (Fin d) F K := b0.reindex eι
  have h1_mem : (1 : K) ∈ ι :=
    hli1.subset_extend (Set.subset_univ ({(1 : K)} : Set K)) (Set.mem_singleton 1)
  let i₀ : Fin d := eι ⟨1, h1_mem⟩
  have hb_i₀ : b i₀ = 1 := by
    simp [b, b0, i₀]
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : R →ₐ[F] K ⊗[F] R) := by
    intro r₁ r₂ h
    have hc := congrArg (fun x : K ⊗[F] R ↦ tensorCoordMap b x i₀) h
    simp only [Algebra.TensorProduct.includeRight_apply, tensorCoordMap_tmul, ← hb_i₀, b.repr_self,
      Finsupp.single_eq_same, one_smul] at hc
    exact hc
  exact ⟨d, tensorNormalizingBasis b i₀ hb_i₀, fun i ↦ ⟨b i, rfl⟩, hinj⟩

private theorem monomial_coeff_mem_jacobson_of_finiteExt {F K R : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [Ring R] [Algebra F R] {σ : R →ₐ[F] R}
    {f : OreExtension σ 0} (hf : f ∈ Ring.jacobson (OreExtension σ 0)) {k : ℕ}
    (hk : k ≤ f.natDegree) (β : Fin (f.natDegree + 1) → Kˣ) (hβ : Function.Injective β) :
    monomial k (coeff f k) ∈ Ring.jacobson (OreExtension σ 0) := by
  obtain ⟨d, B, hB_tmul, hinj⟩ :=
    exists_normalizingBasis_tensorProduct (F := F) (K := K) (R := R)
  let S := K ⊗[F] R
  let Rsub : Subalgebra F S := (Algebra.TensorProduct.includeRight : R →ₐ[F] S).range
  let σK : S →ₐ[K] S := Algebra.TensorProduct.lTensor (S := K) K σ
  have hσK_tmul : ∀ (c : K) (r : R), σK (c ⊗ₜ[F] r) = c ⊗ₜ[F] σ r := fun c r ↦
    Algebra.TensorProduct.map_tmul (AlgHom.id K K) σ c r
  have hσB : ∀ i : Fin d, σK (B.basis i) = B.basis i := fun i ↦ by
    obtain ⟨c, hc⟩ := hB_tmul i
    rw [hc, hσK_tmul, map_one]
  let eR : R ≃ₐ[F] Rsub :=
    AlgEquiv.ofBijective
      ((Algebra.TensorProduct.includeRight : R →ₐ[F] S).codRestrict Rsub fun r ↦ ⟨r, rfl⟩)
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩
  let σRsub : Rsub →ₐ[F] Rsub := (eR.toAlgHom.comp σ).comp eR.symm.toAlgHom
  have hσRsub : ∀ r : Rsub, (σRsub r : S) = σK r := by
    rintro ⟨_, r, rfl⟩
    have hsymm : eR.symm ⟨1 ⊗ₜ[F] r, ⟨r, rfl⟩⟩ = r := eR.symm_apply_apply r
    change (eR (σ (eR.symm ⟨1 ⊗ₜ[F] r, ⟨r, rfl⟩⟩)) : S) = σK (1 ⊗ₜ[F] r)
    rw [hsymm, hσK_tmul]
    rfl
  have hσK_F : ∀ r : Rsub, (σRsub r : S) = (σK.restrictScalars F) r := hσRsub
  let eOre1 : OreExtension σ 0 ≃ₐ[F] OreExtension σRsub 0 :=
    TauCeti.OreExtension.mapAlgEquiv eR
      (fun a ↦ by simp [σRsub])
      (fun _ ↦ by simp)
  let eOre2 := Rsub.oreExtensionEquiv (σ := σK.restrictScalars F) (δ := 0)
    (σR := σRsub) (δR := 0) hσK_F (fun _ ↦ rfl)
  let eOre : OreExtension σ 0 ≃+*
      Rsub.toSubring.oreCoeffSubring (σK.restrictScalars F) 0
        (fun r ↦ hσK_F ⟨r.1, r.2⟩ ▸ (σRsub ⟨r.1, r.2⟩).2)
        (fun _ ↦ Rsub.toSubring.zero_mem) :=
    eOre1.toRingEquiv.trans eOre2
  have hσ_sc : ∀ a : S,
      (RingEquiv.refl S) ((σK.restrictScalars F) a) = σK ((RingEquiv.refl S) a) := fun _ ↦ rfl
  have hδ_sc : ∀ a : S,
      (RingEquiv.refl S) ((0 : SigmaDerivation (σK.restrictScalars F)) a) =
        (0 : SigmaDerivation σK) ((RingEquiv.refl S) a) := fun _ ↦ rfl
  let eScalars : OreExtension (σK.restrictScalars F) 0 ≃+* OreExtension σK 0 :=
    TauCeti.OreExtension.mapRingEquiv (RingEquiv.refl S) hσ_sc hδ_sc
  let fO := eOre f
  have hfO : fO ∈ Ring.jacobson _ := (RingEquiv.mem_jacobson_iff eOre).mpr hf
  have hfK_F : (fO : OreExtension (σK.restrictScalars F) 0) ∈
      Ring.jacobson (OreExtension (σK.restrictScalars F) 0) :=
    (B.oreExtension (σK.restrictScalars F) 0
      (fun r ↦ hσK_F ⟨r.1, r.2⟩ ▸ (σRsub ⟨r.1, r.2⟩).2)
      (fun _ ↦ Rsub.toSubring.zero_mem) hσB (fun _ ↦ rfl)).map_jacobson_le
        (Ideal.mem_map_of_mem _ hfO)
  have hfK : eScalars fO.1 ∈ Ring.jacobson (OreExtension σK 0) :=
    (RingEquiv.mem_jacobson_iff eScalars).mpr hfK_F
  have hcoeff_fK : ∀ m : ℕ, coeff (eScalars fO.1) m = 1 ⊗ₜ[F] coeff f m := fun m ↦ by
    dsimp only [eScalars]
    rw [TauCeti.OreExtension.coeff_mapRingEquiv, RingEquiv.refl_apply]
    change (eOre2 (eOre1 f) : OreExtension (σK.restrictScalars F) 0).coeff m = _
    rw [Subalgebra.oreExtensionEquiv_apply_coeff, TauCeti.OreExtension.coeff_mapAlgEquiv]
    rfl
  have hdegK : (eScalars fO.1).natDegree ≤ f.natDegree := by
    apply natDegree_le_iff.mpr
    intro m hm
    rw [hcoeff_fK, coeff_eq_zero_of_natDegree_lt hm, TensorProduct.tmul_zero]
  have hmonK : monomial k (1 ⊗ₜ[F] coeff f k) ∈ Ring.jacobson (OreExtension σK 0) := by
    simpa only [hcoeff_fK] using
      monomial_coeff_mem_jacobson_of_inj_units hfK hdegK β hβ ⟨k, Nat.lt_succ_of_le hk⟩
  have hmon_eq :
      eScalars (eOre (monomial k (coeff f k))).1 = monomial k (1 ⊗ₜ[F] coeff f k) := by
    ext m
    dsimp only [eScalars]
    rw [TauCeti.OreExtension.coeff_mapRingEquiv, RingEquiv.refl_apply]
    change (eOre2 (eOre1 (monomial k (coeff f k))) :
      OreExtension (σK.restrictScalars F) 0).coeff m = _
    rw [Subalgebra.oreExtensionEquiv_apply_coeff, TauCeti.OreExtension.coeff_mapAlgEquiv,
      coeff_monomial, coeff_monomial]
    split_ifs
    · rfl
    · simp
  rw [← hmon_eq] at hmonK
  have hmonF : (eOre (monomial k (coeff f k))).1 ∈
      Ring.jacobson (OreExtension (σK.restrictScalars F) 0) :=
    (RingEquiv.mem_jacobson_iff eScalars).mp hmonK
  have hmonO : eOre (monomial k (coeff f k)) ∈ Ring.jacobson _ :=
    (B.oreExtension (σK.restrictScalars F) 0
      (fun r ↦ hσK_F ⟨r.1, r.2⟩ ▸ (σRsub ⟨r.1, r.2⟩).2)
      (fun _ ↦ Rsub.toSubring.zero_mem) hσB (fun _ ↦ rfl)).jacobson_comap_le hmonF
  exact (RingEquiv.mem_jacobson_iff eOre).mp hmonO

private theorem monomial_coeff_mem_jacobson_zeroDeriv_finite {F R : Type*} [Field F] [Finite F]
    [Ring R] [Algebra F R] {σ : R →ₐ[F] R} {f : OreExtension σ 0}
    (hf : f ∈ Ring.jacobson (OreExtension σ 0)) {k : ℕ} (hk : k ≤ f.natDegree) :
    monomial k (coeff f k) ∈ Ring.jacobson (OreExtension σ 0) := by
  obtain ⟨K, _, _, _, β, hβ⟩ := exists_finite_ext_inj_units F f.natDegree
  exact monomial_coeff_mem_jacobson_of_finiteExt (K := K) hf hk β hβ

/-- **Homogeneity of $J(R[x;\sigma,0])$ (sharp $D = 0$ Bedi–Ram theorem, arbitrary field `F`)**:
for any field `F` (of any characteristic), any $F$-algebra ring `R`, any $\sigma : R \to_F R$,
every $f \in J(R[x;\sigma,0])$, and every $k \in \mathbb{N}$, the monomial $C(\mathrm{coeff}\ f\ k)
\cdot X^k$ lies in $J(R[x;\sigma,0])$. -/
theorem monomial_coeff_mem_jacobson_zeroDeriv {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {f : OreExtension σ 0} (hf : f ∈ Ring.jacobson (OreExtension σ 0)) (k : ℕ) :
    C (coeff f k) * X ^ k ∈ Ring.jacobson (OreExtension σ 0) := by
  by_cases hk : k ≤ f.natDegree
  · rw [C_mul_X_pow_eq_monomial]
    by_cases hinf : Infinite F
    · obtain ⟨β, hβ⟩ := exists_inj_units_of_infinite F f.natDegree
      exact monomial_coeff_mem_jacobson_of_inj_units hf le_rfl β hβ ⟨k, Nat.lt_succ_of_le hk⟩
    · have : Finite F := not_infinite_iff_finite.mp hinf
      exact monomial_coeff_mem_jacobson_zeroDeriv_finite hf hk
  · have h0 : coeff f k = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk)
    simp [h0]

end ZeroDerivHomogeneity

end Papers.arxiv_2405_16342
