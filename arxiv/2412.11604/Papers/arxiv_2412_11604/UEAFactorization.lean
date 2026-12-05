module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11604.OscillatorCommutators

/-!
# UEA Ore-Localization Factorization for `𝔥𝔤𝔩_{ℓ+1}` and `𝔥𝔤𝔩₁` (Lemma 4.1)

This file proves **Lemma 4.1 (`\label{LEM}`, `main.tex` L1023–1081)** and the
algebraic rank-one decoupling (`\label{EQUNIV}`, `main.tex` L870–886) of Gerasimov–Lebedev–Oblezin
(`arXiv:2412.11604`):

1. `hglUEAFactorizationEquiv`: the canonical `R`-algebra isomorphism
   `LocalizedHglUEA R n ≃ₐ[R] UniversalEnvelopingAlgebra R (Mat_n(R) × Mat_n(R)) ⊗[R]
     LocalizedHeisUEA R n`.
2. `hglTensorRep` and `hglDecomposeRep`: the induced representation correspondence between
   `𝔥𝔤𝔩_n`-modules with invertible central element `C` and pairs of commuting `𝔤𝔩_n × 𝔤𝔩_n` and
   `ℋ^{(n)}` representations.
3. `hgl1HTilde`: the rank-one decoupling generator `H̃ = H + (1/2) C⁻¹ (XY + YX)` commuting with
   `X` and `Y` in `LocalizedHgl1UEA K`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604`):
- Section 3 (`\label{EQUNIV}`, L870–886): `hgl1HTilde`, `hgl1HTilde_comm_X`, `hgl1HTilde_comm_Y`.
- Section 4 (`\label{LEM}`, L1023–1081):
  `hglUEAFactorizationEquiv`, `hglTensorRep`, `hglDecomposeRep`.
-/

public section

namespace Papers.arxiv_2412_11604

open Matrix Algebra.TensorProduct OreLocalization
open scoped TensorProduct

section OscillatorAndFactorization

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) (n : ℕ) [CommRing R]

/-! ### 1. Construction of Lemma 4.1 -/

/-- Target tensor-product algebra `U(𝔤𝔩_n × 𝔤𝔩_n) ⊗[R] U(ℋ^{(n)})[C⁻¹]` of Lemma `LEM`. -/
abbrev HglFactorizedUEA :=
  UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) ⊗[R]
    LocalizedHeisUEA R n

private lemma sum_lie' {L : Type*} [LieRing L] {ι : Type*} (s : Finset ι)
    (a : ι → L) (b : L) : ⁅∑ i ∈ s, a i, b⁆ = ∑ i ∈ s, ⁅a i, b⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_lie, ih, Finset.sum_insert hi]

private lemma lie_sum' {L : Type*} [LieRing L] {ι : Type*} (s : Finset ι)
    (a : L) (b : ι → L) : ⁅a, ∑ i ∈ s, b i⁆ = ∑ i ∈ s, ⁅a, b i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, lie_add, ih, Finset.sum_insert hi]

private lemma linear_map_lie_sum_left {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] {ι : Type*} (s : Finset ι) (f : L₁ →ₗ[R] L₂)
    (a : ι → L₁) (b : L₁) (h : ∀ i ∈ s, f ⁅a i, b⁆ = ⁅f (a i), f b⁆) :
    f ⁅∑ i ∈ s, a i, b⁆ = ⁅f (∑ i ∈ s, a i), f b⁆ := by
  rw [sum_lie', map_sum, map_sum, sum_lie']
  exact Finset.sum_congr rfl h

private lemma linear_map_lie_sum_right {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] {ι : Type*} (s : Finset ι) (f : L₁ →ₗ[R] L₂)
    (a : L₁) (b : ι → L₁) (h : ∀ i ∈ s, f ⁅a, b i⁆ = ⁅f a, f (b i)⁆) :
    f ⁅a, ∑ i ∈ s, b i⁆ = ⁅f a, f (∑ i ∈ s, b i)⁆ := by
  rw [lie_sum', map_sum, map_sum, lie_sum']
  exact Finset.sum_congr rfl h

private lemma linear_map_lie_add_left {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ[R] L₂) {a₁ a₂ b : L₁}
    (h1 : f ⁅a₁, b⁆ = ⁅f a₁, f b⁆) (h2 : f ⁅a₂, b⁆ = ⁅f a₂, f b⁆) :
    f ⁅a₁ + a₂, b⁆ = ⁅f (a₁ + a₂), f b⁆ := by
  rw [add_lie, map_add, map_add, add_lie, h1, h2]

private lemma linear_map_lie_add_right {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ[R] L₂) {a b₁ b₂ : L₁}
    (h1 : f ⁅a, b₁⁆ = ⁅f a, f b₁⁆) (h2 : f ⁅a, b₂⁆ = ⁅f a, f b₂⁆) :
    f ⁅a, b₁ + b₂⁆ = ⁅f a, f (b₁ + b₂)⁆ := by
  rw [lie_add, map_add, map_add, lie_add, h1, h2]

private lemma linear_map_lie_smul_left {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ[R] L₂) (r : R) {a b : L₁}
    (h : f ⁅a, b⁆ = ⁅f a, f b⁆) : f ⁅r • a, b⁆ = ⁅f (r • a), f b⁆ := by
  rw [smul_lie, map_smul, map_smul, smul_lie, h]

private lemma linear_map_lie_smul_right {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ[R] L₂) (r : R) {a b : L₁}
    (h : f ⁅a, b⁆ = ⁅f a, f b⁆) : f ⁅a, r • b⁆ = ⁅f a, f (r • b)⁆ := by
  rw [lie_smul, map_smul, map_smul, lie_smul, h]

private lemma matrix_prod_decomp (p : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) :
    p = (∑ i : Fin n, ∑ j : Fin n,
          p.1 i j • (Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R))) +
        (∑ i : Fin n, ∑ j : Fin n,
          p.2 i j • ((0 : Matrix (Fin n) (Fin n) R), Matrix.single i j (1 : R))) := by
  have hM : ∀ A : Matrix (Fin n) (Fin n) R,
      A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : R) := by
    intro A; ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  ext a b
  · conv_lhs => rw [hM p.1]
    simp [Prod.fst_sum]
  · conv_lhs => rw [hM p.2]
    simp [Prod.snd_sum]

/-- Oscillator representation of `𝔤𝔩_n × 𝔤𝔩_n` inside `LocalizedHeisUEA R n` (`main.tex`
eqs. `(1063)`–`(1067)`). -/
noncomputable def heisOscillatorLieHom :
    (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ⁅R⁆ LocalizedHeisUEA R n :=
  let φ : (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ[R] LocalizedHeisUEA R n :=
    { toFun := fun p ↦
        (∑ i : Fin n, ∑ j : Fin n,
          p.1 i j • (heisCInv R n * ∑ k : Fin n, locHeisX R n j k * locHeisY R n i k)) -
        (∑ i : Fin n, ∑ j : Fin n,
          p.2 i j • (heisCInv R n * ∑ k : Fin n, locHeisX R n k i * locHeisY R n k j))
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, smul_sub, RingHom.id_apply] }
  have hφ_L : ∀ i j : Fin n,
      φ (Matrix.single i j 1, 0) =
        heisCInv R n * ∑ k : Fin n, locHeisX R n j k * locHeisY R n i k := by
    intro i j; dsimp [φ]
    simp only [zero_smul, Finset.sum_const_zero, sub_zero]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hφ_R : ∀ i j : Fin n,
      φ (0, Matrix.single i j 1) =
        -(heisCInv R n * ∑ k : Fin n, locHeisX R n k i * locHeisY R n k j) := by
    intro i j; dsimp [φ]
    simp only [zero_smul, Finset.sum_const_zero, zero_sub]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hgen_LL : ∀ i j k l : Fin n,
      φ ⁅(Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R)),
          (Matrix.single k l (1 : R), (0 : Matrix (Fin n) (Fin n) R))⁆ =
        ⁅φ (Matrix.single i j 1, 0), φ (Matrix.single k l 1, 0)⁆ := by
    intro i j k l
    have hrhs : ⁅φ (Matrix.single i j 1, 0), φ (Matrix.single k l 1, 0)⁆ =
        (if j = k then heisCInv R n * ∑ m : Fin n, locHeisX R n l m * locHeisY R n i m else 0) -
          (if l = i then
            heisCInv R n * ∑ m : Fin n, locHeisX R n j m * locHeisY R n k m else 0) := by
      rw [hφ_L, hφ_L, LieRing.of_associative_ring_bracket,
        osc_comm_L_L (heisCInv_mul_locHeisC R n) (locHeisC_commute R n) (heisCInv_commute R n)
          (locHeis_comm_X_X R n) (locHeis_comm_Y_Y R n) (locHeis_comm_X_Y R n)]
    have hbr : ⁅(Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R)),
        (Matrix.single k l (1 : R), (0 : Matrix (Fin n) (Fin n) R))⁆ =
        (if j = k then (Matrix.single i l (1 : R), (0 : Matrix (Fin n) (Fin n) R)) else 0) -
          (if l = i then (Matrix.single k j (1 : R), (0 : Matrix (Fin n) (Fin n) R)) else 0) := by
      rw [LieAlgebra.Prod.bracket_apply, LieRing.of_associative_ring_bracket,
        LieRing.of_associative_ring_bracket, single_mul_single_eq_ite, single_mul_single_eq_ite]
      by_cases h1 : j = k <;> by_cases h2 : l = i <;> ext a b <;> simp [h1, h2]
    rw [hbr, hrhs, map_sub]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2, hφ_L]
  have hgen_RR : ∀ i j k l : Fin n,
      φ ⁅((0 : Matrix (Fin n) (Fin n) R), Matrix.single i j (1 : R)),
          ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k l (1 : R))⁆ =
        ⁅φ (0, Matrix.single i j 1), φ (0, Matrix.single k l 1)⁆ := by
    intro i j k l
    have hrhs : ⁅φ (0, Matrix.single i j 1), φ (0, Matrix.single k l 1)⁆ =
        (if j = k then -(heisCInv R n * ∑ m : Fin n, locHeisX R n m i * locHeisY R n m l) else 0) -
          (if l = i then
            -(heisCInv R n * ∑ m : Fin n, locHeisX R n m k * locHeisY R n m j) else 0) := by
      rw [hφ_R, hφ_R, LieRing.of_associative_ring_bracket,
        osc_comm_R_R (heisCInv_mul_locHeisC R n) (locHeisC_commute R n) (heisCInv_commute R n)
          (locHeis_comm_X_X R n) (locHeis_comm_Y_Y R n) (locHeis_comm_X_Y R n)]
    have hbr : ⁅((0 : Matrix (Fin n) (Fin n) R), Matrix.single i j (1 : R)),
        ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k l (1 : R))⁆ =
        (if j = k then ((0 : Matrix (Fin n) (Fin n) R), Matrix.single i l (1 : R)) else 0) -
          (if l = i then ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k j (1 : R)) else 0) := by
      rw [LieAlgebra.Prod.bracket_apply, LieRing.of_associative_ring_bracket,
        LieRing.of_associative_ring_bracket, single_mul_single_eq_ite, single_mul_single_eq_ite]
      by_cases h1 : j = k <;> by_cases h2 : l = i <;> ext a b <;> simp [h1, h2]
    rw [hbr, hrhs, map_sub]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2, hφ_R]
  have hgen_LR : ∀ i j k l : Fin n,
      φ ⁅(Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R)),
          ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k l (1 : R))⁆ =
        ⁅φ (Matrix.single i j 1, 0), φ (0, Matrix.single k l 1)⁆ := by
    intro i j k l
    have hrhs : ⁅φ (Matrix.single i j 1, 0), φ (0, Matrix.single k l 1)⁆ = 0 := by
      rw [hφ_L, hφ_R, LieRing.of_associative_ring_bracket,
        osc_comm_L_R (heisCInv_mul_locHeisC R n) (locHeisC_commute R n) (heisCInv_commute R n)
          (locHeis_comm_X_X R n) (locHeis_comm_Y_Y R n) (locHeis_comm_X_Y R n)]
    have hbr : ⁅(Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R)),
        ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k l (1 : R))⁆ = 0 := by
      ext a b <;> simp
    rw [hbr, hrhs, map_zero]
  have hgen_RL : ∀ i j k l : Fin n,
      φ ⁅((0 : Matrix (Fin n) (Fin n) R), Matrix.single i j (1 : R)),
          (Matrix.single k l (1 : R), (0 : Matrix (Fin n) (Fin n) R))⁆ =
        ⁅φ (0, Matrix.single i j 1), φ (Matrix.single k l 1, 0)⁆ := by
    intro i j k l
    rw [← lie_skew, map_neg, hgen_LR, lie_skew]
  { φ with
    map_lie' := fun {p q} ↦ by
      rw [matrix_prod_decomp R n p, matrix_prod_decomp R n q]
      refine linear_map_lie_add_left R φ ?_ ?_
      · refine linear_map_lie_sum_left R _ φ _ _ fun i _ ↦
          linear_map_lie_sum_left R _ φ _ _ fun j _ ↦
          linear_map_lie_smul_left R φ _ <|
          linear_map_lie_add_right R φ
            (linear_map_lie_sum_right R _ φ _ _ fun k _ ↦
              linear_map_lie_sum_right R _ φ _ _ fun l _ ↦
              linear_map_lie_smul_right R φ _ (hgen_LL i j k l))
            (linear_map_lie_sum_right R _ φ _ _ fun k _ ↦
              linear_map_lie_sum_right R _ φ _ _ fun l _ ↦
              linear_map_lie_smul_right R φ _ (hgen_LR i j k l))
      · refine linear_map_lie_sum_left R _ φ _ _ fun i _ ↦
          linear_map_lie_sum_left R _ φ _ _ fun j _ ↦
          linear_map_lie_smul_left R φ _ <|
          linear_map_lie_add_right R φ
            (linear_map_lie_sum_right R _ φ _ _ fun k _ ↦
              linear_map_lie_sum_right R _ φ _ _ fun l _ ↦
              linear_map_lie_smul_right R φ _ (hgen_RL i j k l))
            (linear_map_lie_sum_right R _ φ _ _ fun k _ ↦
              linear_map_lie_sum_right R _ φ _ _ fun l _ ↦
              linear_map_lie_smul_right R φ _ (hgen_RR i j k l)) }

theorem heisOscillatorLieHom_single_left (i j : Fin n) :
    heisOscillatorLieHom R n (Matrix.single i j 1, 0) =
      heisCInv R n * ∑ k : Fin n, locHeisX R n j k * locHeisY R n i k := by
  change (∑ a : Fin n, ∑ b : Fin n,
      (Matrix.single i j (1 : R)) a b •
        (heisCInv R n * ∑ k : Fin n, locHeisX R n b k * locHeisY R n a k)) -
    (∑ a : Fin n, ∑ b : Fin n,
      ((0 : Matrix (Fin n) (Fin n) R) a b) •
        (heisCInv R n * ∑ k : Fin n, locHeisX R n k a * locHeisY R n k b)) = _
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem heisOscillatorLieHom_single_right (i j : Fin n) :
    heisOscillatorLieHom R n (0, Matrix.single i j 1) =
      -(heisCInv R n * ∑ k : Fin n, locHeisX R n k i * locHeisY R n k j) := by
  change (∑ a : Fin n, ∑ b : Fin n,
      ((0 : Matrix (Fin n) (Fin n) R) a b) •
        (heisCInv R n * ∑ k : Fin n, locHeisX R n b k * locHeisY R n a k)) -
    (∑ a : Fin n, ∑ b : Fin n,
      (Matrix.single i j (1 : R)) a b •
        (heisCInv R n * ∑ k : Fin n, locHeisX R n k a * locHeisY R n k b)) = _
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_sub]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The oscillator action of `𝔤𝔩_n × 𝔤𝔩_n` inside `U(ℋ^{(n)})[C⁻¹]` implements
`glProdDerivation`. -/
theorem heisOscillatorLieHom_bracket_iota
    (p : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) (u : MatrixHeisenberg R n) :
    ⁅heisOscillatorLieHom R n p, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (glProdDerivation R n p u) := by
  have hgen_L_X : ∀ i j k l : Fin n,
      ⁅heisOscillatorLieHom R n (Matrix.single i j 1, 0),
        localizedUEAIota R (heisCentralPowers R n) (heisX k l)⁆ =
      localizedUEAIota R (heisCentralPowers R n)
        (glProdDerivation R n (Matrix.single i j 1, 0) (heisX k l)) := by
    intro i j k l
    rw [heisOscillatorLieHom_single_left, LieRing.of_associative_ring_bracket, ← locHeisX_def]
    rw [osc_comm_sum_X_left (heisCInv_mul_locHeisC R n) (locHeisC_commute R n)
      (heisCInv_commute R n) (locHeis_comm_X_X R n) (locHeis_comm_X_Y R n)]
    have hdrv : glProdDerivation R n (Matrix.single i j 1, 0) (heisX k l) =
        if i = k then -heisX j l else 0 := by
      ext
      · simp only [glProdDerivation_apply_X, Matrix.transpose_zero, mul_zero, add_zero, heisX_X,
          Matrix.transpose_single, single_mul_single_eq_ite]
        by_cases h : i = k <;> simp [h]
      · simp; split_ifs <;> simp
      · simp; split_ifs <;> simp
    rw [hdrv]
    by_cases h : i = k <;> simp [h, locHeisX_def]
  have hgen_L_Y : ∀ i j k l : Fin n,
      ⁅heisOscillatorLieHom R n (Matrix.single i j 1, 0),
        localizedUEAIota R (heisCentralPowers R n) (heisY k l)⁆ =
      localizedUEAIota R (heisCentralPowers R n)
        (glProdDerivation R n (Matrix.single i j 1, 0) (heisY k l)) := by
    intro i j k l
    rw [heisOscillatorLieHom_single_left, LieRing.of_associative_ring_bracket, ← locHeisY_def]
    rw [osc_comm_sum_Y_left (heisCInv_mul_locHeisC R n) (heisCInv_commute R n)
      (locHeis_comm_Y_Y R n) (locHeis_comm_X_Y R n)]
    have hdrv : glProdDerivation R n (Matrix.single i j 1, 0) (heisY k l) =
        if j = k then heisY i l else 0 := by
      ext
      · simp; split_ifs <;> simp
      · simp only [glProdDerivation_apply_Y, mul_zero, sub_zero, heisY_Y, single_mul_single_eq_ite]
        by_cases h : j = k <;> simp [h]
      · simp; split_ifs <;> simp
    rw [hdrv]
    by_cases h : j = k <;> simp [h, locHeisY_def]
  have hgen_R_X : ∀ i j k l : Fin n,
      ⁅heisOscillatorLieHom R n (0, Matrix.single i j 1),
        localizedUEAIota R (heisCentralPowers R n) (heisX k l)⁆ =
      localizedUEAIota R (heisCentralPowers R n)
        (glProdDerivation R n (0, Matrix.single i j 1) (heisX k l)) := by
    intro i j k l
    rw [heisOscillatorLieHom_single_right, LieRing.of_associative_ring_bracket, ← locHeisX_def]
    rw [osc_comm_sum_X_right (heisCInv_mul_locHeisC R n) (locHeisC_commute R n)
      (heisCInv_commute R n) (locHeis_comm_X_X R n) (locHeis_comm_X_Y R n)]
    have hdrv : glProdDerivation R n (0, Matrix.single i j 1) (heisX k l) =
        if j = l then heisX k i else 0 := by
      ext
      · simp only [glProdDerivation_apply_X, Matrix.transpose_zero, zero_mul, neg_zero, zero_add,
          heisX_X, Matrix.transpose_single, single_mul_single_eq_ite]
        by_cases h : j = l <;> simp [h, eq_comm]
      · simp; split_ifs <;> simp
      · simp; split_ifs <;> simp
    rw [hdrv]
    by_cases h : j = l <;> simp [h, locHeisX_def]
  have hgen_R_Y : ∀ i j k l : Fin n,
      ⁅heisOscillatorLieHom R n (0, Matrix.single i j 1),
        localizedUEAIota R (heisCentralPowers R n) (heisY k l)⁆ =
      localizedUEAIota R (heisCentralPowers R n)
        (glProdDerivation R n (0, Matrix.single i j 1) (heisY k l)) := by
    intro i j k l
    rw [heisOscillatorLieHom_single_right, LieRing.of_associative_ring_bracket, ← locHeisY_def]
    rw [osc_comm_sum_Y_right (heisCInv_mul_locHeisC R n) (heisCInv_commute R n)
      (locHeis_comm_Y_Y R n) (locHeis_comm_X_Y R n)]
    have hdrv : glProdDerivation R n (0, Matrix.single i j 1) (heisY k l) =
        if i = l then -heisY k j else 0 := by
      ext
      · simp; split_ifs <;> simp
      · simp only [glProdDerivation_apply_Y, zero_mul, zero_sub, heisY_Y, single_mul_single_eq_ite]
        by_cases h : i = l <;> simp [h, eq_comm]
      · simp; split_ifs <;> simp
    rw [hdrv]
    by_cases h : i = l <;> simp [h, locHeisY_def]
  have hgen_C : ∀ q : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R,
      ⁅heisOscillatorLieHom R n q, localizedUEAIota R (heisCentralPowers R n) heisC⁆ =
      localizedUEAIota R (heisCentralPowers R n) (glProdDerivation R n q heisC) := by
    intro q
    have h0 : glProdDerivation R n q heisC = 0 := by ext <;> simp
    rw [h0, map_zero, LieRing.of_associative_ring_bracket, ← locHeisC_def]
    exact sub_eq_zero.mpr (locHeisC_commute R n _).symm.eq
  have hgen_L : ∀ i j : Fin n,
      ⁅heisOscillatorLieHom R n (Matrix.single i j 1, 0),
        localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n)
        (glProdDerivation R n (Matrix.single i j 1, 0) u) := by
    intro i j
    rw [MatrixHeisenberg.eq_sum_generators u]
    simp only [map_add, map_sum, map_smul, lie_add, lie_sum', lie_smul]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hgen_L_X]
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hgen_L_Y]
    · rw [hgen_C]
  have hgen_R : ∀ i j : Fin n,
      ⁅heisOscillatorLieHom R n (0, Matrix.single i j 1),
        localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n)
        (glProdDerivation R n (0, Matrix.single i j 1) u) := by
    intro i j
    rw [MatrixHeisenberg.eq_sum_generators u]
    simp only [map_add, map_sum, map_smul, lie_add, lie_sum', lie_smul]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hgen_R_X]
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hgen_R_Y]
    · rw [hgen_C]
  have hsum_der : ∀ (s : Finset (Fin n))
      (f : Fin n → LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n)),
      (∑ k ∈ s, f k) u = ∑ k ∈ s, f k u := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hL_sum : ⁅heisOscillatorLieHom R n
        (∑ i : Fin n, ∑ j : Fin n,
          p.1 i j • (Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R))),
      localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n)
        (glProdDerivation R n
          (∑ i : Fin n, ∑ j : Fin n,
            p.1 i j • (Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R))) u) := by
    simp only [map_sum, map_smul, sum_lie', smul_lie]
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
          p.1 i j • glProdDerivation R n (Matrix.single i j (1 : R), 0)) u =
        ∑ i : Fin n, ∑ j : Fin n,
          p.1 i j • glProdDerivation R n (Matrix.single i j (1 : R), 0) u := by
      rw [hsum_der]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_der]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rfl
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hgen_L]
  have hR_sum : ⁅heisOscillatorLieHom R n
        (∑ i : Fin n, ∑ j : Fin n,
          p.2 i j • ((0 : Matrix (Fin n) (Fin n) R), Matrix.single i j (1 : R))),
      localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n)
        (glProdDerivation R n
          (∑ i : Fin n, ∑ j : Fin n,
            p.2 i j • ((0 : Matrix (Fin n) (Fin n) R), Matrix.single i j (1 : R))) u) := by
    simp only [map_sum, map_smul, sum_lie', smul_lie]
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
          p.2 i j • glProdDerivation R n (0, Matrix.single i j (1 : R))) u =
        ∑ i : Fin n, ∑ j : Fin n,
          p.2 i j • glProdDerivation R n (0, Matrix.single i j (1 : R)) u := by
      rw [hsum_der]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_der]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rfl
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hgen_R]
  conv_lhs => rw [matrix_prod_decomp R n p]
  conv_rhs => rw [matrix_prod_decomp R n p]
  rw [map_add, add_lie, map_add, LieDerivation.add_apply, map_add, hL_sum, hR_sum]

/-- Left factor inclusion `U(𝔤𝔩_n × 𝔤𝔩_n) →ₐ[R] HglFactorizedUEA R n`. -/
noncomputable abbrev hglFacLeft :
    UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₐ[R]
      HglFactorizedUEA R n :=
  Algebra.TensorProduct.includeLeft (R := R) (S := R)
    (A := UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R))
    (B := LocalizedHeisUEA R n)

/-- Right factor inclusion `U(ℋ^{(n)})[C⁻¹] →ₐ[R] HglFactorizedUEA R n`. -/
noncomputable abbrev hglFacRight :
    LocalizedHeisUEA R n →ₐ[R] HglFactorizedUEA R n :=
  Algebra.TensorProduct.includeRight (R := R)
    (A := UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R))
    (B := LocalizedHeisUEA R n)

private lemma hglFacLeft_lie_hglFacRight
    (a : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R))
    (b : LocalizedHeisUEA R n) :
    ⁅hglFacLeft R n a, hglFacRight R n b⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket]
  change (a ⊗ₜ[R] (1 : LocalizedHeisUEA R n)) * ((1 : UniversalEnvelopingAlgebra R _) ⊗ₜ[R] b) -
    ((1 : UniversalEnvelopingAlgebra R _) ⊗ₜ[R] b) * (a ⊗ₜ[R] (1 : LocalizedHeisUEA R n)) = 0
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sub_self]

private lemma hglFacRight_lie_hglFacLeft
    (b : LocalizedHeisUEA R n)
    (a : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R)) :
    ⁅hglFacRight R n b, hglFacLeft R n a⁆ = 0 := by
  rw [← lie_skew, hglFacLeft_lie_hglFacRight, neg_zero]

private lemma hglFacLeft_lie
    (x y : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R)) :
    ⁅hglFacLeft R n x, hglFacLeft R n y⁆ = hglFacLeft R n ⁅x, y⁆ := by
  simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]

private lemma hglFacRight_lie (x y : LocalizedHeisUEA R n) :
    ⁅hglFacRight R n x, hglFacRight R n y⁆ = hglFacRight R n ⁅x, y⁆ := by
  simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]

/-- Lie algebra homomorphism `𝔥𝔤𝔩_n →ₗ⁅R⁆ U(𝔤𝔩_n × 𝔤𝔩_n) ⊗[R] U(ℋ^{(n)})[C⁻¹]` (`main.tex`
Lemma `LEM`, eq. `(1027)`–`(1067)`). -/
noncomputable def hglToFactorizedLieHom :
    HglLieAlgebra R n →ₗ⁅R⁆ HglFactorizedUEA R n where
  toFun z :=
    hglFacRight R n (localizedUEAIota R (heisCentralPowers R n) z.left) +
      hglFacLeft R n (UniversalEnvelopingAlgebra.ι R z.right) +
      hglFacRight R n (heisOscillatorLieHom R n z.right)
  map_add' z₁ z₂ := by
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk, map_add]
    abel
  map_smul' r z := by
    simp only [LieAlgebra.SemiDirectSum.smul_eq_mk, map_smul, RingHom.id_apply, smul_add]
  map_lie' {z₁ z₂} := by
    set u₁ := z₁.left; set p₁ := z₁.right; set u₂ := z₂.left; set p₂ := z₂.right
    set ιH := localizedUEAIota R (heisCentralPowers R n)
    set ιG := UniversalEnvelopingAlgebra.ι R
      (L := Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R)
    set φ := heisOscillatorLieHom R n
    have h1 : ⁅hglFacRight R n (ιH u₁) + hglFacLeft R n (ιG p₁) + hglFacRight R n (φ p₁),
        hglFacRight R n (ιH u₂) + hglFacLeft R n (ιG p₂) + hglFacRight R n (φ p₂)⁆ =
        hglFacRight R n ⁅ιH u₁, ιH u₂⁆ + hglFacRight R n ⁅φ p₁, ιH u₂⁆ +
          hglFacRight R n ⁅ιH u₁, φ p₂⁆ + hglFacLeft R n ⁅ιG p₁, ιG p₂⁆ +
          hglFacRight R n ⁅φ p₁, φ p₂⁆ := by
      simp only [add_lie, lie_add, hglFacLeft_lie_hglFacRight, hglFacRight_lie_hglFacLeft,
        hglFacLeft_lie, hglFacRight_lie, add_zero, zero_add]
      abel
    have h_u1u2 : ⁅ιH u₁, ιH u₂⁆ = ιH ⁅u₁, u₂⁆ := (ιH.map_lie u₁ u₂).symm
    have h_p1u2 : ⁅φ p₁, ιH u₂⁆ = ιH (glProdDerivation R n p₁ u₂) :=
      heisOscillatorLieHom_bracket_iota R n p₁ u₂
    have h_u1p2 : ⁅ιH u₁, φ p₂⁆ = -ιH (glProdDerivation R n p₂ u₁) := by
      rw [← lie_skew, heisOscillatorLieHom_bracket_iota]
    have h_p1p2_L : ⁅ιG p₁, ιG p₂⁆ = ιG ⁅p₁, p₂⁆ := (ιG.map_lie p₁ p₂).symm
    have h_p1p2_R : ⁅φ p₁, φ p₂⁆ = φ ⁅p₁, p₂⁆ := (φ.map_lie p₁ p₂).symm
    have hlhs : hglFacRight R n (ιH ⁅z₁, z₂⁆.left) + hglFacLeft R n (ιG ⁅z₁, z₂⁆.right) +
          hglFacRight R n (φ ⁅z₁, z₂⁆.right) =
        hglFacRight R n (ιH ⁅u₁, u₂⁆) + hglFacRight R n (ιH (glProdDerivation R n p₁ u₂)) +
          hglFacRight R n (-ιH (glProdDerivation R n p₂ u₁)) +
          hglFacLeft R n (ιG ⁅p₁, p₂⁆) + hglFacRight R n (φ ⁅p₁, p₂⁆) := by
      have hleft : ⁅z₁, z₂⁆.left =
          ⁅u₁, u₂⁆ + glProdDerivation R n p₁ u₂ - glProdDerivation R n p₂ u₁ := by
        simp [LieAlgebra.SemiDirectSum.lie_eq_mk, u₁, u₂, p₁, p₂]
      have hright : ⁅z₁, z₂⁆.right = ⁅p₁, p₂⁆ := by
        simp [LieAlgebra.SemiDirectSum.lie_eq_mk, p₁, p₂]
      rw [hleft, hright, map_sub, map_add, map_sub, map_add, map_neg]
      abel
    rw [h1, h_u1u2, h_p1u2, h_u1p2, h_p1p2_L, h_p1p2_R]
    exact hlhs

/-- Forward algebra homomorphism `U(𝔥𝔤𝔩_n)[C⁻¹] →ₐ[R] U(𝔤𝔩_n × 𝔤𝔩_n) ⊗[R] U(ℋ^{(n)})[C⁻¹]`. -/
noncomputable def hglUEAFactorizationHom :
    LocalizedHglUEA R n →ₐ[R] HglFactorizedUEA R n :=
  let f : UniversalEnvelopingAlgebra R (HglLieAlgebra R n) →ₐ[R] HglFactorizedUEA R n :=
    UniversalEnvelopingAlgebra.lift R (hglToFactorizedLieHom R n)
  let uC : (HglFactorizedUEA R n)ˣ := Units.map (hglFacRight R n).toMonoidHom (locHeisCUnit R n)
  have hfC : f (hglUEACentral R n) = uC := by
    rw [hglUEACentral_def]
    change UniversalEnvelopingAlgebra.lift R (hglToFactorizedLieHom R n)
      (UniversalEnvelopingAlgebra.ι R hglC) =
      hglFacRight R n (locHeisCUnit R n : LocalizedHeisUEA R n)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, locHeisCUnit_val]
    simp [hglToFactorizedLieHom, hglC_def, locHeisC_def]
  centralOreLiftAlgHom R f (centralPowersUnitHom f.toMonoidHom uC hfC)
    (fun s ↦ (centralPowersUnitHom_coe f.toMonoidHom uC hfC s).symm)

/-- Oscillator-shifted Lie homomorphism `𝔤𝔩_n × 𝔤𝔩_n →ₗ⁅R⁆ U(𝔥𝔤𝔩_n)[C⁻¹]` sending
`(E_{ij}, 0) ↦ ê^L_{ij}` and `(0, E_{ij}) ↦ ê^R_{ij}` (`main.tex` eqs. `(1063)`–`(1067)`). -/
noncomputable def glProdToLocalizedHglLieHom :
    (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ⁅R⁆ LocalizedHglUEA R n :=
  let ψ : (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ[R] LocalizedHglUEA R n :=
    { toFun := fun p ↦
        (∑ i : Fin n, ∑ j : Fin n, p.1 i j • hglOscillatorELHat R n i j) +
        (∑ i : Fin n, ∑ j : Fin n, p.2 i j • hglOscillatorERHat R n i j)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, smul_add, RingHom.id_apply] }
  have hψ_L : ∀ i j : Fin n, ψ (Matrix.single i j 1, 0) = hglOscillatorELHat R n i j := by
    intro i j; dsimp [ψ]
    simp only [zero_smul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hψ_R : ∀ i j : Fin n, ψ (0, Matrix.single i j 1) = hglOscillatorERHat R n i j := by
    intro i j; dsimp [ψ]
    simp only [zero_smul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hgen_LL : ∀ i j k l : Fin n,
      ψ ⁅(Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R)),
          (Matrix.single k l (1 : R), (0 : Matrix (Fin n) (Fin n) R))⁆ =
        ⁅ψ (Matrix.single i j 1, 0), ψ (Matrix.single k l 1, 0)⁆ := by
    intro i j k l
    have hrhs : ⁅ψ (Matrix.single i j 1, 0), ψ (Matrix.single k l 1, 0)⁆ =
        (if j = k then (1 : R) else 0) • hglOscillatorELHat R n i l -
          (if l = i then (1 : R) else 0) • hglOscillatorELHat R n k j := by
      rw [hψ_L, hψ_L, LieRing.of_associative_ring_bracket, hglOscillatorELHat_comm_ELHat]
    have hbr : ⁅(Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R)),
        (Matrix.single k l (1 : R), (0 : Matrix (Fin n) (Fin n) R))⁆ =
        (if j = k then (Matrix.single i l (1 : R), (0 : Matrix (Fin n) (Fin n) R)) else 0) -
          (if l = i then (Matrix.single k j (1 : R), (0 : Matrix (Fin n) (Fin n) R)) else 0) := by
      rw [LieAlgebra.Prod.bracket_apply, LieRing.of_associative_ring_bracket,
        LieRing.of_associative_ring_bracket, single_mul_single_eq_ite, single_mul_single_eq_ite]
      by_cases h1 : j = k <;> by_cases h2 : l = i <;> ext a b <;> simp [h1, h2]
    rw [hbr, hrhs, map_sub]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2, hψ_L]
  have hgen_RR : ∀ i j k l : Fin n,
      ψ ⁅((0 : Matrix (Fin n) (Fin n) R), Matrix.single i j (1 : R)),
          ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k l (1 : R))⁆ =
        ⁅ψ (0, Matrix.single i j 1), ψ (0, Matrix.single k l 1)⁆ := by
    intro i j k l
    have hrhs : ⁅ψ (0, Matrix.single i j 1), ψ (0, Matrix.single k l 1)⁆ =
        (if j = k then (1 : R) else 0) • hglOscillatorERHat R n i l -
          (if l = i then (1 : R) else 0) • hglOscillatorERHat R n k j := by
      rw [hψ_R, hψ_R, LieRing.of_associative_ring_bracket, hglOscillatorERHat_comm_ERHat]
    have hbr : ⁅((0 : Matrix (Fin n) (Fin n) R), Matrix.single i j (1 : R)),
        ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k l (1 : R))⁆ =
        (if j = k then ((0 : Matrix (Fin n) (Fin n) R), Matrix.single i l (1 : R)) else 0) -
          (if l = i then ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k j (1 : R)) else 0) := by
      rw [LieAlgebra.Prod.bracket_apply, LieRing.of_associative_ring_bracket,
        LieRing.of_associative_ring_bracket, single_mul_single_eq_ite, single_mul_single_eq_ite]
      by_cases h1 : j = k <;> by_cases h2 : l = i <;> ext a b <;> simp [h1, h2]
    rw [hbr, hrhs, map_sub]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2, hψ_R]
  have hgen_LR : ∀ i j k l : Fin n,
      ψ ⁅(Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R)),
          ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k l (1 : R))⁆ =
        ⁅ψ (Matrix.single i j 1, 0), ψ (0, Matrix.single k l 1)⁆ := by
    intro i j k l
    have hrhs : ⁅ψ (Matrix.single i j 1, 0), ψ (0, Matrix.single k l 1)⁆ = 0 := by
      rw [hψ_L, hψ_R, LieRing.of_associative_ring_bracket, hglOscillatorELHat_comm_ERHat]
    have hbr : ⁅(Matrix.single i j (1 : R), (0 : Matrix (Fin n) (Fin n) R)),
        ((0 : Matrix (Fin n) (Fin n) R), Matrix.single k l (1 : R))⁆ = 0 := by
      ext a b <;> simp
    rw [hbr, hrhs, map_zero]
  have hgen_RL : ∀ i j k l : Fin n,
      ψ ⁅((0 : Matrix (Fin n) (Fin n) R), Matrix.single i j (1 : R)),
          (Matrix.single k l (1 : R), (0 : Matrix (Fin n) (Fin n) R))⁆ =
        ⁅ψ (0, Matrix.single i j 1), ψ (Matrix.single k l 1, 0)⁆ := by
    intro i j k l
    rw [← lie_skew, map_neg, hgen_LR, lie_skew]
  { ψ with
    map_lie' := fun {p q} ↦ by
      rw [matrix_prod_decomp R n p, matrix_prod_decomp R n q]
      refine linear_map_lie_add_left R ψ ?_ ?_
      · refine linear_map_lie_sum_left R _ ψ _ _ fun i _ ↦
          linear_map_lie_sum_left R _ ψ _ _ fun j _ ↦
          linear_map_lie_smul_left R ψ _ <|
          linear_map_lie_add_right R ψ
            (linear_map_lie_sum_right R _ ψ _ _ fun k _ ↦
              linear_map_lie_sum_right R _ ψ _ _ fun l _ ↦
              linear_map_lie_smul_right R ψ _ (hgen_LL i j k l))
            (linear_map_lie_sum_right R _ ψ _ _ fun k _ ↦
              linear_map_lie_sum_right R _ ψ _ _ fun l _ ↦
              linear_map_lie_smul_right R ψ _ (hgen_LR i j k l))
      · refine linear_map_lie_sum_left R _ ψ _ _ fun i _ ↦
          linear_map_lie_sum_left R _ ψ _ _ fun j _ ↦
          linear_map_lie_smul_left R ψ _ <|
          linear_map_lie_add_right R ψ
            (linear_map_lie_sum_right R _ ψ _ _ fun k _ ↦
              linear_map_lie_sum_right R _ ψ _ _ fun l _ ↦
              linear_map_lie_smul_right R ψ _ (hgen_RL i j k l))
            (linear_map_lie_sum_right R _ ψ _ _ fun k _ ↦
              linear_map_lie_sum_right R _ ψ _ _ fun l _ ↦
              linear_map_lie_smul_right R ψ _ (hgen_RR i j k l)) }

theorem glProdToLocalizedHglLieHom_single_left (i j : Fin n) :
    glProdToLocalizedHglLieHom R n (Matrix.single i j 1, 0) = hglOscillatorELHat R n i j := by
  change (∑ a : Fin n, ∑ b : Fin n,
      (Matrix.single i j (1 : R)) a b • hglOscillatorELHat R n a b) +
    (∑ a : Fin n, ∑ b : Fin n,
      ((0 : Matrix (Fin n) (Fin n) R) a b) • hglOscillatorERHat R n a b) = _
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem glProdToLocalizedHglLieHom_single_right (i j : Fin n) :
    glProdToLocalizedHglLieHom R n (0, Matrix.single i j 1) = hglOscillatorERHat R n i j := by
  change (∑ a : Fin n, ∑ b : Fin n,
      ((0 : Matrix (Fin n) (Fin n) R) a b) • hglOscillatorELHat R n a b) +
    (∑ a : Fin n, ∑ b : Fin n,
      (Matrix.single i j (1 : R)) a b • hglOscillatorERHat R n a b) = _
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Canonical algebra inclusion `U(ℋ^{(n)})[C⁻¹] →ₐ[R] U(𝔥𝔤𝔩_n)[C⁻¹]`. -/
noncomputable def localizedHeisToHglAlgHom :
    LocalizedHeisUEA R n →ₐ[R] LocalizedHglUEA R n :=
  let f : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n) →ₐ[R] LocalizedHglUEA R n :=
    UniversalEnvelopingAlgebra.lift R
      ((localizedUEAIota R (hglCentralPowers R n)).comp
        (LieAlgebra.SemiDirectSum.inl (glProdDerivation R n)))
  have hfC : f (heisUEACentral R n) = locHglCUnit R n := by
    rw [heisUEACentral_def, locHglCUnit_val]
    change UniversalEnvelopingAlgebra.lift R _ (UniversalEnvelopingAlgebra.ι R heisC) = locHglC R n
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, locHglC_def, hglC_def]
    rfl
  centralOreLiftAlgHom R f (centralPowersUnitHom f.toMonoidHom (locHglCUnit R n) hfC)
    (fun s ↦ (centralPowersUnitHom_coe f.toMonoidHom (locHglCUnit R n) hfC s).symm)

theorem localizedHeisToHglAlgHom_commute_glProd
    (a : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R))
    (b : LocalizedHeisUEA R n) :
    Commute (UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) a)
      (localizedHeisToHglAlgHom R n b) := by
  have hgen : ∀ p : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R,
      ∀ u : MatrixHeisenberg R n,
        Commute (glProdToLocalizedHglLieHom R n p)
          (localizedUEAIota R (hglCentralPowers R n)
            (LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) u)) := by
    intro p u
    set ιu := localizedUEAIota R (hglCentralPowers R n)
      (LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) u)
    have hι : ιu = (∑ a : Fin n, ∑ b : Fin n, u.X a b • locHglX R n a b) +
        (∑ a : Fin n, ∑ b : Fin n, u.Y a b • locHglY R n a b) + u.C • locHglC R n := by
      have h1 : LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) u =
          (∑ a : Fin n, ∑ b : Fin n, u.X a b • hglX a b) +
          (∑ a : Fin n, ∑ b : Fin n, u.Y a b • hglY a b) + u.C • hglC := by
        conv_lhs => rw [MatrixHeisenberg.eq_sum_generators u]
        simp only [map_add, map_sum, map_smul, hglX_def, hglY_def, hglC_def]
      calc
        ιu = localizedUEAIota R (hglCentralPowers R n)
              ((∑ a : Fin n, ∑ b : Fin n, u.X a b • hglX a b) +
                (∑ a : Fin n, ∑ b : Fin n, u.Y a b • hglY a b) + u.C • hglC) :=
            congrArg (localizedUEAIota R (hglCentralPowers R n)) h1
        _ = _ := by
            simp only [map_add, map_sum, map_smul, locHglX_def, locHglY_def, locHglC_def]
    have hL : ∀ i j : Fin n, Commute (hglOscillatorELHat R n i j) ιu := by
      intro i j
      rw [hι]
      refine Commute.add_right (Commute.add_right ?_ ?_) ?_
      · exact Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦
          Commute.smul_right (sub_eq_zero.mp (hglOscillatorELHat_comm_X R n i j a b)) _
      · exact Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦
          Commute.smul_right (sub_eq_zero.mp (hglOscillatorELHat_comm_Y R n i j a b)) _
      · exact (locHglC_commute R n _).symm.smul_right _
    have hR : ∀ i j : Fin n, Commute (hglOscillatorERHat R n i j) ιu := by
      intro i j
      rw [hι]
      refine Commute.add_right (Commute.add_right ?_ ?_) ?_
      · exact Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦
          Commute.smul_right (sub_eq_zero.mp (hglOscillatorERHat_comm_X R n i j a b)) _
      · exact Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦
          Commute.smul_right (sub_eq_zero.mp (hglOscillatorERHat_comm_Y R n i j a b)) _
      · exact (locHglC_commute R n _).symm.smul_right _
    change Commute
      ((∑ i : Fin n, ∑ j : Fin n, p.1 i j • hglOscillatorELHat R n i j) +
        (∑ i : Fin n, ∑ j : Fin n, p.2 i j • hglOscillatorERHat R n i j)) ιu
    refine Commute.add_left ?_ ?_
    · exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦
        (hL i j).smul_left _
    · exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦
        (hR i j).smul_left _
  have h1 : ∀ a' : UniversalEnvelopingAlgebra R
      (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R),
      ∀ u : MatrixHeisenberg R n,
        Commute (UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) a')
          (localizedUEAIota R (hglCentralPowers R n)
            (LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) u)) := by
    intro a' u
    refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R
      (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R)
      (p := fun x ↦ Commute (UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) x)
        (localizedUEAIota R (hglCentralPowers R n)
          (LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) u)))
      (fun p ↦ by rw [UniversalEnvelopingAlgebra.lift_ι_apply]; exact hgen p u)
      (fun r ↦ by rw [AlgHom.commutes]; exact Algebra.commutes r _)
      (fun x y hx hy ↦ by rw [map_add]; exact hx.add_left hy)
      (fun x y hx hy ↦ by rw [map_mul]; exact hx.mul_left hy)
      a'
  have h2 : ∀ y : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n),
      Commute (UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) a)
        (localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom y)) := by
    intro y
    refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R (MatrixHeisenberg R n)
      (p := fun z ↦ Commute (UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) a)
        (localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom z)))
      (fun u ↦ by
        simp only [localizedHeisToHglAlgHom, centralOreLiftAlgHom_numerator,
          UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]
        exact h1 a u)
      (fun r ↦ by
        have hmap : localizedHeisToHglAlgHom R n
            (OreLocalization.numeratorRingHom (algebraMap R _ r)) =
            algebraMap R (LocalizedHglUEA R n) r :=
          (localizedHeisToHglAlgHom R n).commutes r
        rw [hmap]; exact (Algebra.commutes r _).symm)
      (fun x z hx hz ↦ by rw [map_add, map_add]; exact hx.add_right hz)
      (fun x z hx hz ↦ by rw [map_mul, map_mul]; exact hx.mul_right hz)
      y
  induction b using OreLocalization.ind with | _ y s =>
  have hnum : localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom (s : _)) *
      localizedHeisToHglAlgHom R n (y /ₒ s) =
      localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom y) := by
    rw [← map_mul, OreLocalization.numeratorRingHom_apply, OreLocalization.mul_cancel,
      ← OreLocalization.numeratorRingHom_apply]
  have hs_unit : IsUnit (localizedHeisToHglAlgHom R n
      (OreLocalization.numeratorRingHom (S := heisCentralPowers R n) (s : _))) :=
    ((OreLocalization.numeratorUnit s).isUnit).map (localizedHeisToHglAlgHom R n).toMonoidHom
  refine hs_unit.mul_right_inj.mp ?_
  calc
    localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom (s : _)) *
        (UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) a *
          localizedHeisToHglAlgHom R n (y /ₒ s))
        = UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) a *
            (localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom (s : _)) *
              localizedHeisToHglAlgHom R n (y /ₒ s)) := by
          rw [← mul_assoc, ← (h2 (s : _)).eq, mul_assoc]
    _ = UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) a *
          localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom y) := by rw [hnum]
    _ = localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom y) *
          UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) a := (h2 y).eq
    _ = localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom (s : _)) *
          (localizedHeisToHglAlgHom R n (y /ₒ s) *
            UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) a) := by
          rw [← hnum, mul_assoc]

/-- Inverse algebra homomorphism `U(𝔤𝔩_n × 𝔤𝔩_n) ⊗[R] U(ℋ^{(n)})[C⁻¹] →ₐ[R] U(𝔥𝔤𝔩_n)[C⁻¹]`. -/
noncomputable def hglUEAFactorizationInvHom :
    HglFactorizedUEA R n →ₐ[R] LocalizedHglUEA R n :=
  Algebra.TensorProduct.lift
    (UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n))
    (localizedHeisToHglAlgHom R n)
    (localizedHeisToHglAlgHom_commute_glProd R n)

/-- **Lemma 4.1 (`\label{LEM}`, `main.tex` L1023–1081)**:
The localized universal enveloping algebra of `𝔥𝔤𝔩_n = (𝔤𝔩_n ⊕ 𝔤𝔩_n) ⋊ ℋ^{(n)}` at powers of
the central generator `C` factors canonically as an `R`-algebra isomorphism
`U(𝔥𝔤𝔩_n)[C⁻¹] ≃ₐ[R] U(𝔤𝔩_n × 𝔤𝔩_n) ⊗[R] U(ℋ^{(n)})[C⁻¹]`. -/
noncomputable def hglUEAFactorizationEquiv :
    LocalizedHglUEA R n ≃ₐ[R] HglFactorizedUEA R n :=
  AlgEquiv.ofAlgHom (hglUEAFactorizationHom R n) (hglUEAFactorizationInvHom R n)
    (by
      apply Algebra.TensorProduct.ext
      · apply UniversalEnvelopingAlgebra.hom_ext
        apply LieHom.ext
        intro p
        have hstep : ((((hglUEAFactorizationHom R n).comp (hglUEAFactorizationInvHom R n)).comp
            (hglFacLeft R n)).toLieHom.comp (UniversalEnvelopingAlgebra.ι R)) p =
            hglUEAFactorizationHom R n (glProdToLocalizedHglLieHom R n p) := by
          simp [hglUEAFactorizationInvHom, hglFacLeft]
        change ((((hglUEAFactorizationHom R n).comp (hglUEAFactorizationInvHom R n)).comp
            (hglFacLeft R n)).toLieHom.comp (UniversalEnvelopingAlgebra.ι R)) p =
          hglFacLeft R n (UniversalEnvelopingAlgebra.ι R p)
        rw [hstep]
        have hCinv : hglUEAFactorizationHom R n (hglCInv R n) =
            hglFacRight R n (heisCInv R n) := by
          have hu : IsUnit (hglUEAFactorizationHom R n (locHglC R n)) := by
            rw [← locHglCUnit_val]
            exact (locHglCUnit R n).isUnit.map (hglUEAFactorizationHom R n).toMonoidHom
          refine hu.mul_right_inj.mp ?_
          rw [← map_mul, locHglC_mul_hglCInv, map_one]
          have hC : hglUEAFactorizationHom R n (locHglC R n) =
              hglFacRight R n (locHeisC R n) := by
            simp [hglUEAFactorizationHom, locHglC_def, hglToFactorizedLieHom, hglC_def,
              locHeisC_def]
          rw [hC, ← map_mul, locHeisC_mul_heisCInv, map_one]
        have hX : ∀ a b : Fin n,
            hglUEAFactorizationHom R n (locHglX R n a b) =
              hglFacRight R n (locHeisX R n a b) := by
          intro a b
          simp [hglUEAFactorizationHom, locHglX_def, hglToFactorizedLieHom, hglX_def,
            locHeisX_def]
        have hY : ∀ a b : Fin n,
            hglUEAFactorizationHom R n (locHglY R n a b) =
              hglFacRight R n (locHeisY R n a b) := by
          intro a b
          simp [hglUEAFactorizationHom, locHglY_def, hglToFactorizedLieHom, hglY_def,
            locHeisY_def]
        have hL : ∀ i j : Fin n,
            hglUEAFactorizationHom R n (hglOscillatorELHat R n i j) =
              hglFacLeft R n (UniversalEnvelopingAlgebra.ι R (Matrix.single i j 1, 0)) := by
          intro i j
          rw [hglOscillatorELHat_def, map_sub, map_mul, map_sum]
          have hEL : hglUEAFactorizationHom R n (locHglEL R n i j) =
              hglFacLeft R n (UniversalEnvelopingAlgebra.ι R (Matrix.single i j 1, 0)) +
                hglFacRight R n (heisCInv R n *
                  ∑ k : Fin n, locHeisX R n j k * locHeisY R n i k) := by
            simp [hglUEAFactorizationHom, locHglEL_def, hglToFactorizedLieHom, hglEL_def,
              heisOscillatorLieHom_single_left]
          simp_rw [map_mul, hX, hY, hCinv, hEL, ← map_mul, ← map_sum, ← map_mul]
          abel
        have hR : ∀ i j : Fin n,
            hglUEAFactorizationHom R n (hglOscillatorERHat R n i j) =
              hglFacLeft R n (UniversalEnvelopingAlgebra.ι R (0, Matrix.single i j 1)) := by
          intro i j
          rw [hglOscillatorERHat_def, map_add, map_mul, map_sum]
          have hER : hglUEAFactorizationHom R n (locHglER R n i j) =
              hglFacLeft R n (UniversalEnvelopingAlgebra.ι R (0, Matrix.single i j 1)) -
                hglFacRight R n (heisCInv R n *
                  ∑ k : Fin n, locHeisX R n k i * locHeisY R n k j) := by
            rw [sub_eq_add_neg, ← map_neg]
            simp [hglUEAFactorizationHom, locHglER_def, hglToFactorizedLieHom, hglER_def,
              heisOscillatorLieHom_single_right]
          simp_rw [map_mul, hX, hY, hCinv, hER, ← map_mul, ← map_sum, ← map_mul]
          abel
        conv_lhs => rw [matrix_prod_decomp R n p]
        conv_rhs => rw [matrix_prod_decomp R n p]
        simp only [map_add, map_sum, map_smul, glProdToLocalizedHglLieHom_single_left,
          glProdToLocalizedHglLieHom_single_right, hL, hR]
      · apply centralOreLiftAlgHom_ext R
        intro a
        change hglUEAFactorizationHom R n
            (hglUEAFactorizationInvHom R n
              (hglFacRight R n (OreLocalization.numeratorRingHom a))) =
          hglFacRight R n (OreLocalization.numeratorRingHom a)
        have hinvR : ∀ y : LocalizedHeisUEA R n,
            hglUEAFactorizationInvHom R n (hglFacRight R n y) =
              localizedHeisToHglAlgHom R n y := fun y ↦ by
          simp [hglUEAFactorizationInvHom, hglFacRight]
        rw [hinvR]
        refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R (MatrixHeisenberg R n)
          (p := fun x ↦ hglUEAFactorizationHom R n
            (localizedHeisToHglAlgHom R n (OreLocalization.numeratorRingHom x)) =
              hglFacRight R n (OreLocalization.numeratorRingHom x))
          (fun u ↦ by
            simp [localizedHeisToHglAlgHom, hglUEAFactorizationHom, hglToFactorizedLieHom])
          (fun r ↦ by
            have h1 : localizedHeisToHglAlgHom R n
                (OreLocalization.numeratorRingHom (algebraMap R _ r)) =
                algebraMap R _ r := (localizedHeisToHglAlgHom R n).commutes r
            rw [h1, AlgHom.commutes]
            exact ((hglFacRight R n).commutes r).symm)
          (fun x y hx hy ↦ by simp only [map_add, hx, hy])
          (fun x y hx hy ↦ by simp only [map_mul, hx, hy])
          a)
    (by
      apply centralOreLiftAlgHom_ext R
      intro a
      change hglUEAFactorizationInvHom R n (hglUEAFactorizationHom R n
          (OreLocalization.numeratorRingHom a)) = OreLocalization.numeratorRingHom a
      refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R (HglLieAlgebra R n)
        (p := fun x ↦ hglUEAFactorizationInvHom R n
          (hglUEAFactorizationHom R n (OreLocalization.numeratorRingHom x)) =
            OreLocalization.numeratorRingHom x)
        (fun z ↦ by
          have hinvL : ∀ x : UniversalEnvelopingAlgebra R
              (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R),
              hglUEAFactorizationInvHom R n (hglFacLeft R n x) =
                UniversalEnvelopingAlgebra.lift R (glProdToLocalizedHglLieHom R n) x := fun x ↦ by
            simp [hglUEAFactorizationInvHom, hglFacLeft]
          have hinvR : ∀ y : LocalizedHeisUEA R n,
              hglUEAFactorizationInvHom R n (hglFacRight R n y) =
                localizedHeisToHglAlgHom R n y := fun y ↦ by
            simp [hglUEAFactorizationInvHom, hglFacRight]
          have hCinv : localizedHeisToHglAlgHom R n (heisCInv R n) = hglCInv R n := by
            have hu : IsUnit (localizedHeisToHglAlgHom R n (locHeisC R n)) := by
              rw [← locHeisCUnit_val]
              exact (locHeisCUnit R n).isUnit.map (localizedHeisToHglAlgHom R n).toMonoidHom
            refine hu.mul_right_inj.mp ?_
            rw [← map_mul, locHeisC_mul_heisCInv, map_one]
            have hC : localizedHeisToHglAlgHom R n (locHeisC R n) = locHglC R n := by
              simp [localizedHeisToHglAlgHom, locHeisC_def, locHglC_def, hglC_def]
            rw [hC, locHglC_mul_hglCInv]
          have hX : ∀ a b : Fin n,
              localizedHeisToHglAlgHom R n (locHeisX R n a b) = locHglX R n a b := by
            intro a b
            simp [localizedHeisToHglAlgHom, locHeisX_def, locHglX_def, hglX_def]
          have hY : ∀ a b : Fin n,
              localizedHeisToHglAlgHom R n (locHeisY R n a b) = locHglY R n a b := by
            intro a b
            simp [localizedHeisToHglAlgHom, locHeisY_def, locHglY_def, hglY_def]
          have hEL : ∀ i j : Fin n,
              hglUEAFactorizationInvHom R n
                (hglUEAFactorizationHom R n (locHglEL R n i j)) = locHglEL R n i j := by
            intro i j
            have h1 : hglUEAFactorizationHom R n (locHglEL R n i j) =
                hglFacLeft R n (UniversalEnvelopingAlgebra.ι R (Matrix.single i j 1, 0)) +
                  hglFacRight R n (heisCInv R n *
                    ∑ k : Fin n, locHeisX R n j k * locHeisY R n i k) := by
              simp [hglUEAFactorizationHom, locHglEL_def, hglToFactorizedLieHom, hglEL_def,
                heisOscillatorLieHom_single_left]
            rw [h1, map_add, hinvL, hinvR]
            simp only [UniversalEnvelopingAlgebra.lift_ι_apply,
              glProdToLocalizedHglLieHom_single_left, map_mul, map_sum, hCinv, hX, hY]
            rw [hglOscillatorELHat_def]
            abel
          have hER : ∀ i j : Fin n,
              hglUEAFactorizationInvHom R n
                (hglUEAFactorizationHom R n (locHglER R n i j)) = locHglER R n i j := by
            intro i j
            have h1 : hglUEAFactorizationHom R n (locHglER R n i j) =
                hglFacLeft R n (UniversalEnvelopingAlgebra.ι R (0, Matrix.single i j 1)) +
                  hglFacRight R n (-(heisCInv R n *
                    ∑ k : Fin n, locHeisX R n k i * locHeisY R n k j)) := by
              simp [hglUEAFactorizationHom, locHglER_def, hglToFactorizedLieHom, hglER_def,
                heisOscillatorLieHom_single_right]
            rw [h1, map_add, hinvL, hinvR]
            simp only [UniversalEnvelopingAlgebra.lift_ι_apply,
              glProdToLocalizedHglLieHom_single_right, map_neg, map_mul, map_sum, hCinv, hX, hY]
            rw [hglOscillatorERHat_def]
            abel
          have hH : ∀ u : MatrixHeisenberg R n,
              hglUEAFactorizationInvHom R n
                (hglUEAFactorizationHom R n
                  (localizedUEAIota R (hglCentralPowers R n)
                    (LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) u))) =
                localizedUEAIota R (hglCentralPowers R n)
                  (LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) u) := by
            intro u
            have h1 : hglUEAFactorizationHom R n
                (localizedUEAIota R (hglCentralPowers R n)
                  (LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) u)) =
                hglFacRight R n (localizedUEAIota R (heisCentralPowers R n) u) := by
              simp [hglUEAFactorizationHom, hglToFactorizedLieHom]
            rw [h1, hinvR]
            simp [localizedHeisToHglAlgHom]
          have hX' : ∀ i j, hglUEAFactorizationInvHom R n
              (hglUEAFactorizationHom R n (localizedUEAIota R (hglCentralPowers R n) (hglX i j))) =
              localizedUEAIota R (hglCentralPowers R n) (hglX i j) := by
            intro i j; rw [hglX_def]; exact hH (heisX i j)
          have hY' : ∀ i j, hglUEAFactorizationInvHom R n
              (hglUEAFactorizationHom R n (localizedUEAIota R (hglCentralPowers R n) (hglY i j))) =
              localizedUEAIota R (hglCentralPowers R n) (hglY i j) := by
            intro i j; rw [hglY_def]; exact hH (heisY i j)
          have hC' : hglUEAFactorizationInvHom R n
              (hglUEAFactorizationHom R n (localizedUEAIota R (hglCentralPowers R n) hglC)) =
              localizedUEAIota R (hglCentralPowers R n) hglC := by
            rw [hglC_def]; exact hH heisC
          have hEL' : ∀ i j, hglUEAFactorizationInvHom R n
              (hglUEAFactorizationHom R n (localizedUEAIota R (hglCentralPowers R n) (hglEL i j))) =
              localizedUEAIota R (hglCentralPowers R n) (hglEL i j) := by
            intro i j
            have h := hEL i j
            rwa [locHglEL_def] at h
          have hER' : ∀ i j, hglUEAFactorizationInvHom R n
              (hglUEAFactorizationHom R n (localizedUEAIota R (hglCentralPowers R n) (hglER i j))) =
              localizedUEAIota R (hglCentralPowers R n) (hglER i j) := by
            intro i j
            have h := hER i j
            rwa [locHglER_def] at h
          rw [← localizedUEAIota_apply]
          let Φ : HglLieAlgebra R n →ₗ[R] LocalizedHglUEA R n :=
            { toFun := fun w ↦ hglUEAFactorizationInvHom R n (hglUEAFactorizationHom R n
                (localizedUEAIota R (hglCentralPowers R n) w))
              map_add' := fun x y ↦ by simp only [map_add]
              map_smul' := fun r x ↦ by simp only [map_smul, RingHom.id_apply] }
          let Ψ : HglLieAlgebra R n →ₗ[R] LocalizedHglUEA R n :=
            (localizedUEAIota R (hglCentralPowers R n)).toLinearMap
          change Φ z = Ψ z
          rw [HglLieAlgebra.eq_sum_generators z]
          simp only [map_add, map_sum, map_smul]
          congr 1
          · congr 1
            · congr 1
              · congr 1
                · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  exact congrArg (z.left.X i j • ·) (hX' i j)
                · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  exact congrArg (z.left.Y i j • ·) (hY' i j)
              · exact congrArg (z.left.C • ·) hC'
            · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              exact congrArg (z.right.1 i j • ·) (hEL' i j)
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            exact congrArg (z.right.2 i j • ·) (hER' i j))
        (fun r ↦ by
          have h1 : hglUEAFactorizationHom R n
              (OreLocalization.numeratorRingHom (algebraMap R _ r)) = algebraMap R _ r :=
            (hglUEAFactorizationHom R n).commutes r
          rw [h1, AlgHom.commutes]
          rfl)
        (fun x y hx hy ↦ by simp only [map_add, hx, hy])
        (fun x y hx hy ↦ by simp only [map_mul, hx, hy])
        a)

/-- Formula for `hglUEAFactorizationEquiv` on `ê^L_{ij}` (`main.tex` eq. `(1063)`). -/
@[simp]
theorem hglUEAFactorizationEquiv_oscillatorELHat (i j : Fin n) :
    hglUEAFactorizationEquiv R n (hglOscillatorELHat R n i j) =
      UniversalEnvelopingAlgebra.ι R (Matrix.single i j 1, 0) ⊗ₜ[R] (1 : LocalizedHeisUEA R n) := by
  have h := congrArg (hglUEAFactorizationEquiv R n)
    (show (hglUEAFactorizationEquiv R n).symm
        (UniversalEnvelopingAlgebra.ι R (Matrix.single i j 1, 0) ⊗ₜ[R]
          (1 : LocalizedHeisUEA R n)) = hglOscillatorELHat R n i j by
      change hglUEAFactorizationInvHom R n
        (UniversalEnvelopingAlgebra.ι R (Matrix.single i j 1, 0) ⊗ₜ[R] 1) = _
      simp [hglUEAFactorizationInvHom, glProdToLocalizedHglLieHom_single_left])
  simpa using h.symm

/-- Formula for `hglUEAFactorizationEquiv` on `ê^R_{ij}` (`main.tex` eq. `(1066)`). -/
@[simp]
theorem hglUEAFactorizationEquiv_oscillatorERHat (i j : Fin n) :
    hglUEAFactorizationEquiv R n (hglOscillatorERHat R n i j) =
      UniversalEnvelopingAlgebra.ι R (0, Matrix.single i j 1) ⊗ₜ[R] (1 : LocalizedHeisUEA R n) := by
  have h := congrArg (hglUEAFactorizationEquiv R n)
    (show (hglUEAFactorizationEquiv R n).symm
        (UniversalEnvelopingAlgebra.ι R (0, Matrix.single i j 1) ⊗ₜ[R]
          (1 : LocalizedHeisUEA R n)) = hglOscillatorERHat R n i j by
      change hglUEAFactorizationInvHom R n
        (UniversalEnvelopingAlgebra.ι R (0, Matrix.single i j 1) ⊗ₜ[R] 1) = _
      simp [hglUEAFactorizationInvHom, glProdToLocalizedHglLieHom_single_right])
  simpa using h.symm

/-! ### 4. Representation correspondence of Lemma 4.1 (`main.tex` L1035–1081) -/

/-- Lifting a `𝔤𝔩_n × 𝔤𝔩_n`-representation `M` and a central-invertible `ℋ^{(n)}`-representation `W`
to an `𝔥𝔤𝔩_n`-representation on `M ⊗[R] W` via Lemma `LEM`. -/
noncomputable def hglTensorRep {M W : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup W] [Module R W]
    (ρG : (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC) :
    HglLieAlgebra R n →ₗ⁅R⁆ Module.End R (M ⊗[R] W) :=
  let liftG : UniversalEnvelopingAlgebra R
      (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₐ[R] Module.End R M :=
    UniversalEnvelopingAlgebra.lift R ρG
  let liftH0 : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n) →ₐ[R] Module.End R W :=
    UniversalEnvelopingAlgebra.lift R ρH
  have hC0 : liftH0 (heisUEACentral R n) = uC := by
    simp [liftH0, heisUEACentral_def, hC]
  let liftH : LocalizedHeisUEA R n →ₐ[R] Module.End R W :=
    centralOreLiftAlgHom R liftH0 (centralPowersUnitHom liftH0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe liftH0.toMonoidHom uC hC0 s).symm)
  let actL : UniversalEnvelopingAlgebra R
      (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₐ[R] Module.End R (M ⊗[R] W) :=
    { toFun := fun a ↦ TensorProduct.map (liftG a) LinearMap.id
      map_one' := by ext m w; simp
      map_mul' := fun a b ↦ by ext m w; simp [mul_apply_eq_comp, map_mul]
      map_zero' := by ext m w; simp
      map_add' := fun a b ↦ by ext m w; simp [TensorProduct.add_tmul]
      commutes' := fun r ↦ by
        ext m w; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] }
  let actR : LocalizedHeisUEA R n →ₐ[R] Module.End R (M ⊗[R] W) :=
    { toFun := fun b ↦ TensorProduct.map LinearMap.id (liftH b)
      map_one' := by ext m w; simp
      map_mul' := fun a b ↦ by ext m w; simp [mul_apply_eq_comp, map_mul]
      map_zero' := by ext m w; simp
      map_add' := fun a b ↦ by ext m w; simp [TensorProduct.tmul_add]
      commutes' := fun r ↦ by
        ext m w; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul] }
  have hcomm : ∀ a b, Commute (actL a) (actR b) := fun a b ↦ by
    ext m w; simp [actL, actR, mul_apply_eq_comp]
  let algAct : LocalizedHglUEA R n →ₐ[R] Module.End R (M ⊗[R] W) :=
    (Algebra.TensorProduct.lift actL actR hcomm).comp (hglUEAFactorizationEquiv R n).toAlgHom
  (algAct : LocalizedHglUEA R n →ₗ⁅R⁆ Module.End R (M ⊗[R] W)).comp
    (localizedUEAIota R (hglCentralPowers R n))

/-- Explicit action of `hglTensorRep` on the Heisenberg ideal `ℋ^{(n)}`. -/
theorem hglTensorRep_inl {M W : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup W] [Module R W]
    (ρG : (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (u : MatrixHeisenberg R n) (m : M) (w : W) :
    hglTensorRep R n ρG ρH uC hC (LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) u) (m ⊗ₜ w) =
      m ⊗ₜ (ρH u w) := by
  simp [hglTensorRep, hglUEAFactorizationEquiv, hglUEAFactorizationHom, hglToFactorizedLieHom,
    hglFacRight]

/-- Explicit action of `hglTensorRep` on `e^L_{ij}` (`main.tex` eqs. `(1063)`, `(1104)`). -/
theorem hglTensorRep_EL {M W : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup W] [Module R W]
    (ρG : (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (i j : Fin n) (m : M) (w : W) :
    hglTensorRep R n ρG ρH uC hC (hglEL i j) (m ⊗ₜ w) =
      (ρG (Matrix.single i j 1, 0) m) ⊗ₜ w +
        m ⊗ₜ (((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W)
          (∑ k : Fin n, ρH (heisX j k) (ρH (heisY i k) w))) := by
  let liftG : UniversalEnvelopingAlgebra R
      (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₐ[R] Module.End R M :=
    UniversalEnvelopingAlgebra.lift R ρG
  let liftH0 : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n) →ₐ[R] Module.End R W :=
    UniversalEnvelopingAlgebra.lift R ρH
  have hC0 : liftH0 (heisUEACentral R n) = uC := by
    simp [liftH0, heisUEACentral_def, hC]
  let F : LocalizedHeisUEA R n →ₐ[R] Module.End R W :=
    centralOreLiftAlgHom R liftH0 (centralPowersUnitHom liftH0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe liftH0.toMonoidHom uC hC0 s).symm)
  let actL : UniversalEnvelopingAlgebra R
      (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₐ[R] Module.End R (M ⊗[R] W) :=
    { toFun := fun a ↦ TensorProduct.map (liftG a) LinearMap.id
      map_one' := by ext m' w'; simp
      map_mul' := fun a b ↦ by ext m' w'; simp [mul_apply_eq_comp, map_mul]
      map_zero' := by ext m' w'; simp
      map_add' := fun a b ↦ by ext m' w'; simp [TensorProduct.add_tmul]
      commutes' := fun r ↦ by
        ext m' w'; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] }
  let actR : LocalizedHeisUEA R n →ₐ[R] Module.End R (M ⊗[R] W) :=
    { toFun := fun b ↦ TensorProduct.map LinearMap.id (F b)
      map_one' := by ext m' w'; simp
      map_mul' := fun a b ↦ by ext m' w'; simp [mul_apply_eq_comp, map_mul]
      map_zero' := by ext m' w'; simp
      map_add' := fun a b ↦ by ext m' w'; simp [TensorProduct.tmul_add]
      commutes' := fun r ↦ by
        ext m' w'; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul] }
  have hcomm : ∀ a b, Commute (actL a) (actR b) := fun a b ↦ by
    ext m' w'; simp [actL, actR, mul_apply_eq_comp]
  have hFC : F (locHeisC R n) = uC := by
    simp [F, liftH0, locHeisC_def, hC]
  have hCinv : F (heisCInv R n) = ((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W) := by
    refine uC.isUnit.mul_right_inj.mp ?_
    calc
      (uC : Module.End R W) * F (heisCInv R n) = F (locHeisC R n) * F (heisCInv R n) := by
        rw [hFC]
      _ = F (locHeisC R n * heisCInv R n) := (map_mul F _ _).symm
      _ = 1 := by rw [locHeisC_mul_heisCInv, map_one]
      _ = (uC : Module.End R W) * ((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W) :=
        (Units.mul_inv uC).symm
  have hEL_fac : hglUEAFactorizationEquiv R n (locHglEL R n i j) =
      hglFacLeft R n (UniversalEnvelopingAlgebra.ι R (Matrix.single i j 1, 0)) +
        hglFacRight R n (heisCInv R n * ∑ k : Fin n, locHeisX R n j k * locHeisY R n i k) := by
    simp [hglUEAFactorizationEquiv, hglUEAFactorizationHom, locHglEL_def, hglToFactorizedLieHom,
      hglEL_def, heisOscillatorLieHom_single_left]
  have hFX : ∀ a b : Fin n, F (locHeisX R n a b) = ρH (heisX a b) := fun a b ↦ by
    simp [F, liftH0, locHeisX_def]
  have hFY : ∀ a b : Fin n, F (locHeisY R n a b) = ρH (heisY a b) := fun a b ↦ by
    simp [F, liftH0, locHeisY_def]
  have hmain : hglTensorRep R n ρG ρH uC hC (hglEL i j) (m ⊗ₜ w) =
      (ρG (Matrix.single i j 1, 0) m) ⊗ₜ w +
        m ⊗ₜ (F (heisCInv R n * ∑ k : Fin n, locHeisX R n j k * locHeisY R n i k) w) := by
    have hstep : hglTensorRep R n ρG ρH uC hC (hglEL i j) (m ⊗ₜ w) =
        (Algebra.TensorProduct.lift actL actR hcomm
          (hglUEAFactorizationEquiv R n (locHglEL R n i j))) (m ⊗ₜ w) := by
      simp only [hglTensorRep, locHglEL_def]
      rfl
    rw [hstep, hEL_fac, map_add]
    simp [actL, actR, hglFacLeft, hglFacRight, liftG]
  rw [hmain, map_mul, map_sum, hCinv]
  simp [hFX, hFY, mul_apply_eq_comp]

/-- Conversely, every `𝔥𝔤𝔩_n`-representation `ρ` on which `C` acts invertibly canonically splits
into a commuting pair `(ρ̂_G, ρ_H)` of `𝔤𝔩_n × 𝔤𝔩_n` and `ℋ^{(n)}` representations on `V`
(`main.tex` Lemma `LEM` proof, L1069–1081). -/
noncomputable def hglDecomposeRep {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : HglLieAlgebra R n →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ hglC = uC) :
    ((Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ⁅R⁆ Module.End R V) ×
      (MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R V) :=
  let lift0 : UniversalEnvelopingAlgebra R (HglLieAlgebra R n) →ₐ[R] Module.End R V :=
    UniversalEnvelopingAlgebra.lift R ρ
  have hC0 : lift0 (hglUEACentral R n) = uC := by simp [lift0, hglUEACentral_def, hC]
  let liftLoc : LocalizedHglUEA R n →ₐ[R] Module.End R V :=
    centralOreLiftAlgHom R lift0 (centralPowersUnitHom lift0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe lift0.toMonoidHom uC hC0 s).symm)
  let compFac : HglFactorizedUEA R n →ₐ[R] Module.End R V :=
    liftLoc.comp (hglUEAFactorizationEquiv R n).symm.toAlgHom
  ( (compFac.comp (hglFacLeft R n) : _ →ₗ⁅R⁆ Module.End R V).comp (UniversalEnvelopingAlgebra.ι R),
    (compFac.comp (hglFacRight R n) : _ →ₗ⁅R⁆ Module.End R V).comp
      (localizedUEAIota R (heisCentralPowers R n)) )

/-- The two factor representations extracted by `hglDecomposeRep` commute on `V`. -/
theorem hglDecomposeRep_commute {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : HglLieAlgebra R n →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ hglC = uC)
    (p : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) (u : MatrixHeisenberg R n) :
    Commute ((hglDecomposeRep R n ρ uC hC).1 p) ((hglDecomposeRep R n ρ uC hC).2 u) := by
  let lift0 : UniversalEnvelopingAlgebra R (HglLieAlgebra R n) →ₐ[R] Module.End R V :=
    UniversalEnvelopingAlgebra.lift R ρ
  have hC0 : lift0 (hglUEACentral R n) = uC := by simp [lift0, hglUEACentral_def, hC]
  let liftLoc : LocalizedHglUEA R n →ₐ[R] Module.End R V :=
    centralOreLiftAlgHom R lift0 (centralPowersUnitHom lift0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe lift0.toMonoidHom uC hC0 s).symm)
  let compFac : HglFactorizedUEA R n →ₐ[R] Module.End R V :=
    liftLoc.comp (hglUEAFactorizationEquiv R n).symm.toAlgHom
  have htmul : Commute
      (hglFacLeft R n (UniversalEnvelopingAlgebra.ι R p))
      (hglFacRight R n (localizedUEAIota R (heisCentralPowers R n) u)) := by
    change _ * _ = _ * _
    simp only [hglFacLeft, hglFacRight, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  exact htmul.map compFac

/-! ### 5. Repaired rank-one `𝔥𝔤𝔩₁` decoupling element (`main.tex` Section 3, eq. `(885)`) -/

private lemma comm_add_smul_mul {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (H d Q Z : A) (s : K) (hd : Z * (d * Q) = d * (Z * Q)) :
    (H + s • (d * Q)) * Z - Z * (H + s • (d * Q)) =
      (H * Z - Z * H) + s • (d * (Q * Z - Z * Q)) := by
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hd, mul_sub, mul_assoc, smul_sub]
  abel

/-- The repaired rank-one decoupling generator `H̃ = H + (1/2) C⁻¹ (X Y + Y X)` in
`LocalizedHgl1UEA K` over any commutative ring `K` with `2` invertible, repairing the sign in
`main.tex` eq. `(885)`. -/
noncomputable def hgl1HTilde {K : Type*} [CommRing K] [Invertible (2 : K)] :
    LocalizedHgl1UEA K :=
  locHgl1H K + (⅟(2 : K)) • (hgl1CInv K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K))

theorem hgl1HTilde_def {K : Type*} [CommRing K] [Invertible (2 : K)] :
    hgl1HTilde (K := K) =
      locHgl1H K +
        (⅟(2 : K)) • (hgl1CInv K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K)) := by
  rfl

/-- `[H̃, X] = 0` in `U(𝔥𝔤𝔩₁)[C⁻¹]` (`main.tex` eq. `(879)`). -/
theorem hgl1HTilde_comm_X {K : Type*} [CommRing K] [Invertible (2 : K)] :
    hgl1HTilde (K := K) * locHgl1X K - locHgl1X K * hgl1HTilde (K := K) = 0 := by
  have hHX : locHgl1H K * locHgl1X K - locHgl1X K * locHgl1H K = locHgl1X K := by
    rw [locHgl1H_def, locHgl1X_def, localizedUEAIota_comm, hgl1_lie_H_X]
  have hXY : locHgl1X K * locHgl1Y K - locHgl1Y K * locHgl1X K = locHgl1C K := by
    rw [locHgl1X_def, locHgl1Y_def, locHgl1C_def, localizedUEAIota_comm, hgl1_lie_X_Y]
  have hYX : locHgl1Y K * locHgl1X K - locHgl1X K * locHgl1Y K = -locHgl1C K := by
    rw [← hXY]; abel
  have hCinvC : hgl1CInv K * locHgl1C K = 1 := hgl1CInv_mul_locHgl1C K
  have hquad :
      (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K) * locHgl1X K -
        locHgl1X K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K) =
      -((2 : K) • (locHgl1C K * locHgl1X K)) := by
    have h1 : locHgl1X K * locHgl1Y K * locHgl1X K - locHgl1X K * (locHgl1X K * locHgl1Y K) =
        -(locHgl1C K * locHgl1X K) := by
      calc
        locHgl1X K * locHgl1Y K * locHgl1X K - locHgl1X K * (locHgl1X K * locHgl1Y K)
            = locHgl1X K * (locHgl1Y K * locHgl1X K - locHgl1X K * locHgl1Y K) := by
                simp only [mul_sub, mul_assoc]
        _ = -(locHgl1X K * locHgl1C K) := by rw [hYX, mul_neg]
        _ = -(locHgl1C K * locHgl1X K) := by rw [(locHgl1C_commute K _).eq]
    have h2 : locHgl1Y K * locHgl1X K * locHgl1X K - locHgl1X K * (locHgl1Y K * locHgl1X K) =
        -(locHgl1C K * locHgl1X K) := by
      calc
        locHgl1Y K * locHgl1X K * locHgl1X K - locHgl1X K * (locHgl1Y K * locHgl1X K)
            = (locHgl1Y K * locHgl1X K - locHgl1X K * locHgl1Y K) * locHgl1X K := by
                simp only [sub_mul, mul_assoc]
        _ = -(locHgl1C K * locHgl1X K) := by rw [hYX, neg_mul]
    calc
      (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K) * locHgl1X K -
          locHgl1X K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K)
          = (locHgl1X K * locHgl1Y K * locHgl1X K - locHgl1X K * (locHgl1X K * locHgl1Y K)) +
            (locHgl1Y K * locHgl1X K * locHgl1X K - locHgl1X K * (locHgl1Y K * locHgl1X K)) := by
              simp only [add_mul, mul_add]; abel
      _ = -(locHgl1C K * locHgl1X K) + -(locHgl1C K * locHgl1X K) := by rw [h1, h2]
      _ = -((2 : K) • (locHgl1C K * locHgl1X K)) := by rw [two_smul]; abel
  rw [hgl1HTilde]
  have hd : locHgl1X K * (hgl1CInv K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K)) =
      hgl1CInv K * (locHgl1X K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K)) := by
    rw [← mul_assoc, ← (hgl1CInv_commute K _).eq, mul_assoc]
  rw [comm_add_smul_mul (locHgl1H K) (hgl1CInv K)
    (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K) (locHgl1X K) (⅟(2 : K)) hd, hHX, hquad,
    mul_neg, mul_smul_comm, ← mul_assoc, hCinvC, one_mul, smul_neg, smul_smul, invOf_mul_self,
    one_smul, add_neg_cancel]

/-- `[H̃, Y] = 0` in `U(𝔥𝔤𝔩₁)[C⁻¹]` (`main.tex` eq. `(879)`). -/
theorem hgl1HTilde_comm_Y {K : Type*} [CommRing K] [Invertible (2 : K)] :
    hgl1HTilde (K := K) * locHgl1Y K - locHgl1Y K * hgl1HTilde (K := K) = 0 := by
  have hHY : locHgl1H K * locHgl1Y K - locHgl1Y K * locHgl1H K = -locHgl1Y K := by
    rw [locHgl1H_def, locHgl1Y_def, localizedUEAIota_comm, hgl1_lie_H_Y, map_neg]
  have hXY : locHgl1X K * locHgl1Y K - locHgl1Y K * locHgl1X K = locHgl1C K := by
    rw [locHgl1X_def, locHgl1Y_def, locHgl1C_def, localizedUEAIota_comm, hgl1_lie_X_Y]
  have hCinvC : hgl1CInv K * locHgl1C K = 1 := hgl1CInv_mul_locHgl1C K
  have hquad :
      (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K) * locHgl1Y K -
        locHgl1Y K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K) =
      (2 : K) • (locHgl1C K * locHgl1Y K) := by
    have h1 : locHgl1X K * locHgl1Y K * locHgl1Y K - locHgl1Y K * (locHgl1X K * locHgl1Y K) =
        locHgl1C K * locHgl1Y K := by
      calc
        locHgl1X K * locHgl1Y K * locHgl1Y K - locHgl1Y K * (locHgl1X K * locHgl1Y K)
            = (locHgl1X K * locHgl1Y K - locHgl1Y K * locHgl1X K) * locHgl1Y K := by
                simp only [sub_mul, mul_assoc]
        _ = locHgl1C K * locHgl1Y K := by rw [hXY]
    have h2 : locHgl1Y K * locHgl1X K * locHgl1Y K - locHgl1Y K * (locHgl1Y K * locHgl1X K) =
        locHgl1C K * locHgl1Y K := by
      calc
        locHgl1Y K * locHgl1X K * locHgl1Y K - locHgl1Y K * (locHgl1Y K * locHgl1X K)
            = locHgl1Y K * (locHgl1X K * locHgl1Y K - locHgl1Y K * locHgl1X K) := by
                simp only [mul_sub, mul_assoc]
        _ = locHgl1Y K * locHgl1C K := by rw [hXY]
        _ = locHgl1C K * locHgl1Y K := (locHgl1C_commute K _).symm.eq
    calc
      (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K) * locHgl1Y K -
          locHgl1Y K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K)
          = (locHgl1X K * locHgl1Y K * locHgl1Y K - locHgl1Y K * (locHgl1X K * locHgl1Y K)) +
            (locHgl1Y K * locHgl1X K * locHgl1Y K - locHgl1Y K * (locHgl1Y K * locHgl1X K)) := by
              simp only [add_mul, mul_add]; abel
      _ = locHgl1C K * locHgl1Y K + locHgl1C K * locHgl1Y K := by rw [h1, h2]
      _ = (2 : K) • (locHgl1C K * locHgl1Y K) := by rw [two_smul]
  rw [hgl1HTilde]
  have hd : locHgl1Y K * (hgl1CInv K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K)) =
      hgl1CInv K * (locHgl1Y K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K)) := by
    rw [← mul_assoc, ← (hgl1CInv_commute K _).eq, mul_assoc]
  rw [comm_add_smul_mul (locHgl1H K) (hgl1CInv K)
    (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K) (locHgl1Y K) (⅟(2 : K)) hd, hHY, hquad,
    mul_smul_comm, ← mul_assoc, hCinvC, one_mul, smul_smul, invOf_mul_self, one_smul,
    neg_add_cancel]

end OscillatorAndFactorization

end Papers.arxiv_2412_11604
