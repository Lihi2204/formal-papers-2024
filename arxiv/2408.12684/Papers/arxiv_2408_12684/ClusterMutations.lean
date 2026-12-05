module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Egorov, "Virtual Braids and Cluster
   Algebras", arXiv:2408.12684v1 (https://arxiv.org/abs/2408.12684). Copyright © 2024 Andrey
   Egorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12684.RatFunBirational
public import PaperLib.Algebra.ClusterAlgebra.Seed
public import Mathlib.LinearAlgebra.TensorProduct.Associator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cluster Mutations, Hikami–Inoue Quivers, and Rational R-Operators

This module formalizes Section 2 of Andrey Egorov, *"Virtual braids and cluster algebras"*
(`arXiv:2408.12684v1`), over an arbitrary ground field `K` under standard Lean axioms:

1. **R-operators and the Yang–Baxter equation**: `tensorLeftOp`, `tensorRightOp`, and
   `IsROperator`, instantiated on `LinearEquiv.refl` and `TensorProduct.comm`.
2. **Rational cluster seeds, mutations, and $y$-variables**: `IsRationalClusterSeed`,
   `initialClusterSeed`, Egorov's piecewise matrix-mutation formula `matrixMutation_eq_egorov`,
   seed preservation under mutation, `seedYVar`, `fieldYMutate`, and `seedYVar_mutate`.
3. **Hikami–Inoue quiver and exchange matrix**: `hikamiInoueQuiverEdge`, `hikamiInoueMatrix`,
   skew-symmetry for general $n$, and the explicit $7 \times 7$ matrix for $n = 2$.
4. **Birational operators $\Phi, \Psi$ on $x$-variables ($n = 2$) and Erratum 1**: derivation of
   repaired $\Phi$ from cluster mutations `[3, 1, 5, 3]` and index permutation
   `(1 ↦ 2 ↦ 5 ↦ 4 ↦ 1)`, birational automorphisms `phiXOp` and `psiXOp`, and a rational-point
   counterexample to the printed line-306 numerator of $\Phi_5$.
5. **Birational operators $\varphi, \psi$ on $y$-variables ($n = 2$), Erratum 2, and Lemma 2.1**:
   `phiYOp`, `psiYOp`, the $x$-to-$y$ intertwining identity in `RatFun K 7`, a rational-point
   counterexample to the printed line-351 numerator of $\varphi_3$, and the 4-variable reduction
   fixing $y_1 = y_4 = y_7 = -1$.
-/

public section

namespace Papers.arxiv_2408_12684

open PaperLib
open scoped TensorProduct

/-! ### 1. R-Operators and the Yang–Baxter Equation -/

section ROperator

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Left tensor factor action $R \otimes \mathrm{Id}_V$ on $(V \otimes_R V) \otimes_R V$. -/
def tensorLeftOp (op : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) :
    ((V ⊗[R] V) ⊗[R] V) →ₗ[R] ((V ⊗[R] V) ⊗[R] V) :=
  TensorProduct.map op.toLinearMap LinearMap.id

/-- Definitional unfolding of `tensorLeftOp`. -/
theorem tensorLeftOp_def (op : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) :
    tensorLeftOp op = TensorProduct.map op.toLinearMap LinearMap.id := by rfl

/-- Action of `tensorLeftOp` on pure tensors `u ⊗ₜ z`. -/
@[simp, grind =]
theorem tensorLeftOp_tmul (op : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) (u : V ⊗[R] V) (z : V) :
    tensorLeftOp op (u ⊗ₜ[R] z) = op u ⊗ₜ[R] z := by rfl

/-- Right tensor factor action $\mathrm{Id}_V \otimes R$ transported to
$(V \otimes_R V) \otimes_R V$ via `TensorProduct.assoc R V V V`. -/
def tensorRightOp (op : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) :
    ((V ⊗[R] V) ⊗[R] V) →ₗ[R] ((V ⊗[R] V) ⊗[R] V) :=
  (TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id op.toLinearMap ∘ₗ
    (TensorProduct.assoc R V V V).toLinearMap

/-- Definitional unfolding of `tensorRightOp`. -/
theorem tensorRightOp_def (op : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) :
    tensorRightOp op =
      (TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id op.toLinearMap ∘ₗ
        (TensorProduct.assoc R V V V).toLinearMap := by rfl

/-- A linear automorphism `op` of $V \otimes_R V$ is an *R-operator* if it satisfies the
Yang–Baxter equation $(R \otimes \mathrm{Id})(\mathrm{Id} \otimes R)(R \otimes \mathrm{Id}) =
(\mathrm{Id} \otimes R)(R \otimes \mathrm{Id})(\mathrm{Id} \otimes R)$ on
$(V \otimes_R V) \otimes_R V$. -/
def IsROperator (op : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) : Prop :=
  tensorLeftOp op ∘ₗ tensorRightOp op ∘ₗ tensorLeftOp op =
    tensorRightOp op ∘ₗ tensorLeftOp op ∘ₗ tensorRightOp op

/-- Definitional unfolding of `IsROperator`. -/
theorem isROperator_def (op : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) :
    IsROperator op =
      (tensorLeftOp op ∘ₗ tensorRightOp op ∘ₗ tensorLeftOp op =
        tensorRightOp op ∘ₗ tensorLeftOp op ∘ₗ tensorRightOp op) := by rfl

/-- Equivalence characterization of `IsROperator`. -/
@[simp, grind =]
theorem isROperator_iff (op : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) :
    IsROperator op ↔
      tensorLeftOp op ∘ₗ tensorRightOp op ∘ₗ tensorLeftOp op =
        tensorRightOp op ∘ₗ tensorLeftOp op ∘ₗ tensorRightOp op := by rfl

private lemma threeTensor_hom_ext {f g : ((V ⊗[R] V) ⊗[R] V) →ₗ[R] ((V ⊗[R] V) ⊗[R] V)}
    (h : ∀ x y z : V, f ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = g ((x ⊗ₜ[R] y) ⊗ₜ[R] z)) : f = g := by
  refine TensorProduct.ext' fun u z ↦ TensorProduct.inductionOn u (fun x y ↦ h x y z) ?_
  intro u₁ u₂ hu₁ hu₂; simp [TensorProduct.add_tmul, map_add, hu₁, hu₂]

/-- The identity automorphism of $V \otimes_R V$ is an R-operator. -/
theorem isROperator_refl : IsROperator (LinearEquiv.refl R (V ⊗[R] V)) := by
  rw [isROperator_iff]; exact threeTensor_hom_ext fun x y z ↦ by simp [tensorRightOp_def]

/-- The tensor swap `TensorProduct.comm R V V` is an R-operator. -/
theorem isROperator_comm : IsROperator (TensorProduct.comm R V V) := by
  rw [isROperator_iff]; exact threeTensor_hom_ext fun x y z ↦ by simp [tensorRightOp_def]

end ROperator

/-! ### 2. Cluster Seeds, Mutations, and $y$-Variables -/

section ClusterSeedsAndYVars

private lemma isSkewSymmetrizer_one_iff {ι : Type*} {B : Matrix ι ι ℤ} :
    B.IsSkewSymmetrizer (fun _ ↦ 1) ↔ B.transpose = -B := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ ⟨fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩⟩
  · rw [Matrix.transpose_apply, Matrix.neg_apply]; have hm := h.mul_apply j i; omega
  · have hij : B j i = -B i j := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun h i) j
    omega

/-- A rational cluster seed over `K` on `Fin N` is a pair `(x, B)` where `x` is a family of `N`
algebraically independent elements of `RatFun K N` and `B` is an antisymmetric `N × N` integer
matrix. -/
def IsRationalClusterSeed (K : Type*) [Field K] {N : ℕ}
    (s : TauCeti.ClusterSeed (Fin N) (RatFun K N)) : Prop :=
  AlgebraicIndependent K s.x ∧ s.B.transpose = -s.B

/-- Equivalence characterization of `IsRationalClusterSeed`. -/
@[simp, grind =]
theorem isRationalClusterSeed_iff (K : Type*) [Field K] {N : ℕ}
    (s : TauCeti.ClusterSeed (Fin N) (RatFun K N)) :
    IsRationalClusterSeed K s ↔ AlgebraicIndependent K s.x ∧ s.B.transpose = -s.B := by rfl

/-- The canonical initial cluster seed `(rfX K N, B)` in `RatFun K N`. -/
noncomputable def initialClusterSeed (K : Type*) [Field K] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℤ) : TauCeti.ClusterSeed (Fin N) (RatFun K N) :=
  ⟨rfX K N, B⟩

/-- Definitional unfolding of `initialClusterSeed`. -/
theorem initialClusterSeed_def (K : Type*) [Field K] {N : ℕ} (B : Matrix (Fin N) (Fin N) ℤ) :
    initialClusterSeed K B = ⟨rfX K N, B⟩ := by rfl

/-- Cluster variable tuple of `initialClusterSeed K B`. -/
@[simp, grind =]
theorem initialClusterSeed_x (K : Type*) [Field K] {N : ℕ} (B : Matrix (Fin N) (Fin N) ℤ) :
    (initialClusterSeed K B).x = rfX K N := by rfl

/-- Exchange matrix of `initialClusterSeed K B`. -/
@[simp, grind =]
theorem initialClusterSeed_B (K : Type*) [Field K] {N : ℕ} (B : Matrix (Fin N) (Fin N) ℤ) :
    (initialClusterSeed K B).B = B := by rfl

/-- Whenever `B` is skew-symmetric, `initialClusterSeed K B` is a rational cluster seed. -/
theorem isRationalClusterSeed_initialClusterSeed (K : Type*) [Field K] {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℤ} (hB : B.transpose = -B) :
    IsRationalClusterSeed K (initialClusterSeed K B) :=
  ⟨algebraicIndependent_rfX K N, hB⟩

/-- For any integers `a, b`, `|a| * b + a * |b|` is even. -/
theorem even_abs_mul_add_mul_abs (a b : ℤ) : 2 ∣ (|a| * b + a * |b|) := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact ⟨a * b, by ring⟩
  · rw [abs_of_nonneg ha, abs_of_neg hb]; exact ⟨0, by ring⟩
  · rw [abs_of_neg ha, abs_of_nonneg hb]; exact ⟨0, by ring⟩
  · rw [abs_of_neg ha, abs_of_neg hb]; exact ⟨-(a * b), by ring⟩

/-- Egorov's piecewise integer formula (`B-mute`) for matrix mutation coincides with
`TauCeti.matrixMutation`. -/
theorem matrixMutation_eq_egorov {N : ℕ} (B : Matrix (Fin N) (Fin N) ℤ) (k i j : Fin N) :
    TauCeti.matrixMutation (Function.Embedding.refl (Fin N)) B k i j =
      if i = k ∨ j = k then -B i j
      else B i j + (|B i k| * B k j + B i k * |B k j|) / 2 := by
  rw [TauCeti.matrixMutation_apply]
  change (if i = k ∨ j = k then -B i j
      else B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻) = _
  split_ifs with h
  · rfl
  · rcases le_or_gt 0 (B i k) with ha | ha <;> rcases le_or_gt 0 (B k j) with hb | hb
    · rw [posPart_eq_self.mpr ha, negPart_eq_zero.mpr ha, posPart_eq_self.mpr hb,
        negPart_eq_zero.mpr hb, abs_of_nonneg ha, abs_of_nonneg hb]; omega
    · rw [posPart_eq_self.mpr ha, negPart_eq_zero.mpr ha, posPart_eq_zero.mpr hb.le,
        negPart_eq_neg.mpr hb.le, abs_of_nonneg ha, abs_of_neg hb,
        show B i k * B k j + B i k * -B k j = 0 by ring]; omega
    · rw [posPart_eq_zero.mpr ha.le, negPart_eq_neg.mpr ha.le, posPart_eq_self.mpr hb,
        negPart_eq_zero.mpr hb, abs_of_neg ha, abs_of_nonneg hb,
        show -B i k * B k j + B i k * B k j = 0 by ring]; omega
    · rw [posPart_eq_zero.mpr ha.le, negPart_eq_neg.mpr ha.le, posPart_eq_zero.mpr hb.le,
        negPart_eq_neg.mpr hb.le, abs_of_neg ha, abs_of_neg hb,
        show -B i k * B k j + B i k * -B k j = 2 * -(B i k * B k j) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]; ring

private noncomputable def exchangeBinomialPoly (K : Type*) [CommSemiring K] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℤ) (k : Fin N) : MvPolynomial (Fin N) K :=
  (∏ i : Fin N, MvPolynomial.X i ^ (B i k)⁺.toNat) +
    (∏ i : Fin N, MvPolynomial.X i ^ (B i k)⁻.toNat)

private lemma aeval_exchangeBinomialPoly {K Ω : Type*} [CommSemiring K] [CommSemiring Ω]
    [Algebra K Ω] {N : ℕ} (x : Fin N → Ω) (B : Matrix (Fin N) (Fin N) ℤ) (k : Fin N) :
    MvPolynomial.aeval x (exchangeBinomialPoly K B k) =
      TauCeti.clusterExchangeBinomial x B k := by
  simp [exchangeBinomialPoly, TauCeti.clusterExchangeBinomial_def,
    TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, map_prod]

/-- Seed preservation under cluster mutation whenever the exchange binomial at `k` is nonzero. -/
theorem IsRationalClusterSeed.mutate_of_exchangeBinomial_ne_zero {K : Type*} [Field K] {N : ℕ}
    {s : TauCeti.ClusterSeed (Fin N) (RatFun K N)} (hs : IsRationalClusterSeed K s) {k : Fin N}
    (hE : TauCeti.clusterExchangeBinomial s.x s.B k ≠ 0) :
    IsRationalClusterSeed K (s.mutate k) := by
  rcases hs with ⟨hIndep, hSkew⟩
  have hd : s.B.IsSkewSymmetrizer (fun _ ↦ 1) := isSkewSymmetrizer_one_iff.mpr hSkew
  refine ⟨?_, isSkewSymmetrizer_one_iff.mp (s.isSkewSymmetrizer_mutate hd k)⟩
  have hPolyNe : exchangeBinomialPoly K s.B k ≠ 0 := fun h0 ↦
    hE (by rw [← aeval_exchangeBinomialPoly (K := K), h0, map_zero])
  set B' := TauCeti.matrixMutation (Function.Embedding.refl (Fin N)) s.B k
  let s₀ : TauCeti.ClusterSeed (Fin N) (RatFun K N) := initialClusterSeed K s.B
  let F : Fin N → RatFun K N := (s₀.mutate k).x
  let G : Fin N → RatFun K N := ((initialClusterSeed K B').mutate k).x
  let N_F : Fin N → MvPolynomial (Fin N) K :=
    fun i ↦ if i = k then exchangeBinomialPoly K s.B k else MvPolynomial.X i
  let D_F : Fin N → MvPolynomial (Fin N) K :=
    fun i ↦ if i = k then MvPolynomial.X k else 1
  have hD_F (i : Fin N) : D_F i ≠ 0 := by
    by_cases hik : i = k <;> simp [D_F, hik, MvPolynomial.X_ne_zero]
  have hF_div (i : Fin N) : F i = algebraMap (MvPolynomial (Fin N) K) (RatFun K N) (N_F i) /
      algebraMap (MvPolynomial (Fin N) K) (RatFun K N) (D_F i) := by
    by_cases hik : i = k
    · subst hik
      simp only [F, s₀, TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply,
        ↓reduceIte, initialClusterSeed_x, N_F, D_F, ← aeval_rfX, aeval_exchangeBinomialPoly]
      simp [div_eq_inv_mul, mul_comm]
    · simp [F, s₀, N_F, D_F, hik, ← aeval_rfX]
  have hE₀ : TauCeti.clusterExchangeBinomial (rfX K N) s.B k ≠ 0 := by
    rw [← aeval_exchangeBinomialPoly (K := K), aeval_rfX]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hPolyNe
  have hEB' : TauCeti.clusterExchangeBinomial (rfX K N) B' k ≠ 0 := by simpa [B'] using hE₀
  have hGk_ne : G k ≠ 0 := by
    simp only [G, TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply, ↓reduceIte,
      initialClusterSeed_x]
    exact mul_ne_zero (inv_ne_zero (rfX_ne_zero K N k)) hEB'
  have hDG (i : Fin N) : MvPolynomial.aeval G (D_F i) ≠ 0 := by
    by_cases hik : i = k
    · subst hik; simpa [D_F] using hGk_ne
    · simp [D_F, hik]
  have hinv_seed : ((initialClusterSeed K B').mutate k).mutate k = initialClusterSeed K B' :=
    TauCeti.ClusterSeed.mutate_mutate ((s.isSkewSymmetrizer_mutate hd k).apply_self k)
      (rfX_ne_zero K N k) hEB'
  have hFG (i : Fin N) : MvPolynomial.aeval G (N_F i) / MvPolynomial.aeval G (D_F i) =
      rfX K N i := by
    have hmut_B' : TauCeti.matrixMutation (Function.Embedding.refl (Fin N)) B' k = s.B :=
      TauCeti.matrixMutation_matrixMutation (Function.Embedding.refl (Fin N)) s.B k
    have hx_eq : TauCeti.clusterTupleMutation G s.B k i = rfX K N i := by
      have h1 := congr_fun (congr_arg TauCeti.ClusterSeed.x hinv_seed) i
      simpa [G, TauCeti.ClusterSeed.mutate_x, hmut_B'] using h1
    by_cases hik : i = k
    · subst hik; rw [← hx_eq]; simp [N_F, D_F, aeval_exchangeBinomialPoly, div_eq_inv_mul]
    · simp [N_F, D_F, hik, G, TauCeti.ClusterSeed.mutate_x]
  have hIndepF : AlgebraicIndependent K F :=
    BirationalOp.algebraicIndependent_of_rational_left_inv F G N_F D_F hD_F hF_div hDG hFG
  let ι := MvPolynomial.fractionRingLiftOfAlgIndep hIndep
  have hι_x (i : Fin N) : ι (rfX K N i) = s.x i := by
    rw [rfX_def, MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX]
  have hι_x_comp : ι ∘ rfX K N = s.x := funext hι_x
  have hι_F : ι ∘ F = (s.mutate k).x := by
    ext i; simp only [Function.comp_apply, F, s₀]
    by_cases hik : i = k
    · subst hik
      rw [TauCeti.ClusterSeed.mutate_x_same, TauCeti.ClusterSeed.mutate_x_same,
        initialClusterSeed_x, initialClusterSeed_B, map_mul, map_inv₀, hι_x i,
        TauCeti.map_clusterExchangeBinomial, hι_x_comp]
    · rw [TauCeti.ClusterSeed.mutate_x_of_ne _ hik, TauCeti.ClusterSeed.mutate_x_of_ne _ hik,
        initialClusterSeed_x, hι_x i]
  rw [← hι_F, algebraicIndependent_iff_injective_aeval]
  have hcomp : MvPolynomial.aeval (ι ∘ F) = ι.comp (MvPolynomial.aeval F) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  rw [hcomp]
  exact (MvPolynomial.fractionRingLiftOfAlgIndep_injective hIndep).comp
    (algebraicIndependent_iff_injective_aeval.mp hIndepF)

/-- Over any characteristic-zero field `K` (such as `ℂ` or `ℚ`), mutating any rational cluster
seed in direction `k` yields a rational cluster seed. -/
theorem IsRationalClusterSeed.mutate {K : Type*} [Field K] [CharZero K] {N : ℕ}
    {s : TauCeti.ClusterSeed (Fin N) (RatFun K N)} (hs : IsRationalClusterSeed K s) (k : Fin N) :
    IsRationalClusterSeed K (s.mutate k) := by
  refine hs.mutate_of_exchangeBinomial_ne_zero ?_
  rw [← aeval_exchangeBinomialPoly (K := K)]
  intro h0
  have hp0 : exchangeBinomialPoly K s.B k = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp hs.1) (by simpa using h0)
  have hev : MvPolynomial.aeval (fun _ : Fin N ↦ (1 : K)) (exchangeBinomialPoly K s.B k) = 2 := by
    simp [exchangeBinomialPoly, one_add_one_eq_two]
  rw [hp0, map_zero] at hev; exact two_ne_zero hev.symm

/-- Over an arbitrary field `K` of any characteristic, mutating a rational cluster seed at any
non-isolated vertex `k` (`∃ i, s.B i k ≠ 0`) yields a rational cluster seed. -/
theorem IsRationalClusterSeed.mutate_of_exists_ne_zero {K : Type*} [Field K] {N : ℕ}
    {s : TauCeti.ClusterSeed (Fin N) (RatFun K N)} (hs : IsRationalClusterSeed K s) {k : Fin N}
    (hk : ∃ i : Fin N, s.B i k ≠ 0) :
    IsRationalClusterSeed K (s.mutate k) := by
  rcases hk with ⟨i₀, hi₀⟩
  refine hs.mutate_of_exchangeBinomial_ne_zero ?_
  rw [← aeval_exchangeBinomialPoly (K := K)]
  intro h0
  have hp0 : exchangeBinomialPoly K s.B k = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp hs.1) (by simpa using h0)
  let w : Fin N → K := fun i ↦ if i = i₀ then 0 else 1
  have hev1 : MvPolynomial.aeval w (exchangeBinomialPoly K s.B k) = 1 := by
    by_cases hpos : 0 < s.B i₀ k
    · have hp_eq : (s.B i₀ k)⁺ = s.B i₀ k := posPart_eq_self.mpr hpos.le
      have hn_eq : (s.B i₀ k)⁻ = 0 := negPart_eq_zero.mpr hpos.le
      have h1 : ∏ i : Fin N, w i ^ (s.B i k)⁺.toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp [w, zero_pow (by rw [hp_eq]; omega : (s.B i₀ k)⁺.toNat ≠ 0)])
      have h2 : ∏ i : Fin N, w i ^ (s.B i k)⁻.toNat = 1 :=
        Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = i₀ <;> simp [w, hi, hn_eq]
      simp [exchangeBinomialPoly, map_prod, h1, h2]
    · have hneg : s.B i₀ k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi₀
      have hp_eq : (s.B i₀ k)⁺ = 0 := posPart_eq_zero.mpr hneg.le
      have hn_eq : (s.B i₀ k)⁻ = -s.B i₀ k := negPart_eq_neg.mpr hneg.le
      have h1 : ∏ i : Fin N, w i ^ (s.B i k)⁺.toNat = 1 :=
        Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = i₀ <;> simp [w, hi, hp_eq]
      have h2 : ∏ i : Fin N, w i ^ (s.B i k)⁻.toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp [w, zero_pow (by rw [hn_eq]; omega : (s.B i₀ k)⁻.toNat ≠ 0)])
      simp [exchangeBinomialPoly, map_prod, h1, h2]
  rw [hp0, map_zero] at hev1; exact one_ne_zero hev1.symm

/-- Secondary ($y$-)cluster variables $y_j = \prod_{k=0}^{N-1} x_k^{B_{k, j}}$ (`eq. y-def`). -/
noncomputable def seedYVar {N : ℕ} {F : Type*} [Field F]
    (s : TauCeti.ClusterSeed (Fin N) F) (j : Fin N) : F :=
  ∏ k : Fin N, s.x k ^ s.B k j

/-- Definitional unfolding of `seedYVar` as a function. -/
theorem seedYVar_def {N : ℕ} {F : Type*} [Field F] (s : TauCeti.ClusterSeed (Fin N) F) :
    seedYVar s = fun j ↦ ∏ k : Fin N, s.x k ^ s.B k j := by rfl

/-- Coordinate formula for `seedYVar s j`. -/
@[simp, grind =]
theorem seedYVar_apply {N : ℕ} {F : Type*} [Field F]
    (s : TauCeti.ClusterSeed (Fin N) F) (j : Fin N) :
    seedYVar s j = ∏ k : Fin N, s.x k ^ s.B k j := by rfl

/-- Field-level $y$-variable mutation in direction `k` (`eq. y-mute`). -/
noncomputable def fieldYMutate {N : ℕ} {F : Type*} [Field F]
    (y : Fin N → F) (B : Matrix (Fin N) (Fin N) ℤ) (k : Fin N) : Fin N → F :=
  fun i ↦
    if i = k then (y k)⁻¹
    else if 0 ≤ B k i then y i * (1 + (y k)⁻¹) ^ (-B k i)
    else y i * (1 + y k) ^ (-B k i)

/-- Definitional unfolding of `fieldYMutate`. -/
theorem fieldYMutate_def {N : ℕ} {F : Type*} [Field F]
    (y : Fin N → F) (B : Matrix (Fin N) (Fin N) ℤ) (k : Fin N) :
    fieldYMutate y B k = fun i ↦
      if i = k then (y k)⁻¹
      else if 0 ≤ B k i then y i * (1 + (y k)⁻¹) ^ (-B k i)
      else y i * (1 + y k) ^ (-B k i) := by rfl

/-- Coordinate formula for `fieldYMutate y B k i`. -/
@[simp, grind =]
theorem fieldYMutate_apply {N : ℕ} {F : Type*} [Field F]
    (y : Fin N → F) (B : Matrix (Fin N) (Fin N) ℤ) (k i : Fin N) :
    fieldYMutate y B k i =
      if i = k then (y k)⁻¹
      else if 0 ≤ B k i then y i * (1 + (y k)⁻¹) ^ (-B k i)
      else y i * (1 + y k) ^ (-B k i) := by rfl

/-- Compatibility of `seedYVar` with `ClusterSeed.mutate`: for any skew-symmetric `s.B` with
nonzero cluster coordinates and nonzero exchange binomial at `k`, `seedYVar (s.mutate k)` matches
`fieldYMutate (seedYVar s) s.B k`. -/
theorem seedYVar_mutate {N : ℕ} {F : Type*} [Field F]
    {s : TauCeti.ClusterSeed (Fin N) F} {k : Fin N}
    (hSkew : s.B.transpose = -s.B) (hx : ∀ i : Fin N, s.x i ≠ 0)
    (hE : TauCeti.clusterExchangeBinomial s.x s.B k ≠ 0) :
    seedYVar (s.mutate k) = fieldYMutate (seedYVar s) s.B k := by
  let E : F := TauCeti.clusterExchangeBinomial s.x s.B k
  have hBkk : s.B k k = 0 := (isSkewSymmetrizer_one_iff.mpr hSkew).apply_self k
  let Ppos : F := TauCeti.clusterPosMonomial s.x s.B k
  let Pneg : F := TauCeti.clusterNegMonomial s.x s.B k
  have hPpos_ne : Ppos ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hx i)
  have hyk_ratio : seedYVar s k * Pneg = Ppos := by
    simp only [seedYVar_apply, Ppos, Pneg, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx m)]; congr 1
    have hpn := posPart_sub_negPart (s.B m k)
    have hp0 := posPart_nonneg (s.B m k); have hn0 := negPart_nonneg (s.B m k); omega
  have hyk_ne : seedYVar s k ≠ 0 := fun h0 ↦ hPpos_ne (by rw [← hyk_ratio, h0, zero_mul])
  have hE_pos : E = Ppos * (1 + (seedYVar s k)⁻¹) := by
    change Ppos + Pneg = Ppos * (1 + (seedYVar s k)⁻¹)
    refine mul_right_cancel₀ hyk_ne ?_
    calc (Ppos + Pneg) * seedYVar s k
        = Ppos * seedYVar s k + seedYVar s k * Pneg := by ring
      _ = Ppos * seedYVar s k + Ppos * ((seedYVar s k)⁻¹ * seedYVar s k) := by
          rw [hyk_ratio, inv_mul_cancel₀ hyk_ne, mul_one]
      _ = Ppos * (1 + (seedYVar s k)⁻¹) * seedYVar s k := by ring
  have hE_neg : E = Pneg * (1 + seedYVar s k) := by
    change Ppos + Pneg = Pneg * (1 + seedYVar s k); rw [← hyk_ratio]; ring
  have hE_cancel (n : ℤ) : E ^ (-n) * E ^ n = 1 := by
    rw [← zpow_add₀ hE, neg_add_cancel, zpow_zero]
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [fieldYMutate_apply, ↓reduceIte, seedYVar_apply, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    by_cases hmk : m = i
    · subst hmk; rw [TauCeti.ClusterSeed.mutate_B, TauCeti.matrixMutation_apply_col, hBkk]; simp
    · rw [TauCeti.ClusterSeed.mutate_x_of_ne s hmk, TauCeti.ClusterSeed.mutate_B,
        TauCeti.matrixMutation_apply_col, zpow_neg]
  · simp only [fieldYMutate_apply, hik, ↓reduceIte]
    rw [seedYVar_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_term : (s.mutate k).x k ^ (s.mutate k).B k i = s.x k ^ s.B k i * E ^ (-s.B k i) := by
      rw [TauCeti.ClusterSeed.mutate_x_same, TauCeti.ClusterSeed.mutate_B,
        TauCeti.matrixMutation_refl_apply_row, mul_zpow, inv_zpow, ← zpow_neg, neg_neg]
    rw [hk_term]
    have hyi : s.x k ^ s.B k i * (∏ m ∈ Finset.univ.erase k, s.x m ^ s.B m i) = seedYVar s i := by
      rw [seedYVar_apply]
      exact Finset.mul_prod_erase Finset.univ (fun m ↦ s.x m ^ s.B m i) (Finset.mem_univ k)
    split_ifs with hBki
    · have hPpos_erase : Ppos = ∏ m ∈ Finset.univ.erase k, s.x m ^ (s.B m k)⁺.toNat := by
        change (∏ m : Fin N, s.x m ^ (s.B m k)⁺.toNat) = _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; simp [hBkk]
      have hrest : (∏ m ∈ Finset.univ.erase k, (s.mutate k).x m ^ (s.mutate k).B m i) =
          (∏ m ∈ Finset.univ.erase k, s.x m ^ s.B m i) * Ppos ^ s.B k i := by
        rw [hPpos_erase, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hmk : m ≠ k := Finset.ne_of_mem_erase hm
        rw [TauCeti.ClusterSeed.mutate_x_of_ne s hmk, TauCeti.ClusterSeed.mutate_B,
          TauCeti.matrixMutation_refl_apply_of_ne hmk hik, posPart_eq_self.mpr hBki,
          negPart_eq_zero.mpr hBki, mul_zero, sub_zero, zpow_add₀ (hx m), ← zpow_natCast,
          ← zpow_mul, Int.toNat_of_nonneg (posPart_nonneg (s.B m k))]
      have h1_ne : 1 + (seedYVar s k)⁻¹ ≠ 0 :=
        right_ne_zero_of_mul (by rw [← hE_pos]; exact hE)
      have hPpos_eq : Ppos = E * (1 + (seedYVar s k)⁻¹)⁻¹ := by
        rw [hE_pos, mul_inv_cancel_right₀ h1_ne]
      rw [hrest, hPpos_eq, mul_zpow, inv_zpow, ← zpow_neg]
      calc s.x k ^ s.B k i * E ^ (-s.B k i) * ((∏ m ∈ Finset.univ.erase k, s.x m ^ s.B m i) *
            (E ^ s.B k i * (1 + (seedYVar s k)⁻¹) ^ (-s.B k i)))
          = (s.x k ^ s.B k i * ∏ m ∈ Finset.univ.erase k, s.x m ^ s.B m i) *
              (E ^ (-s.B k i) * E ^ s.B k i) * (1 + (seedYVar s k)⁻¹) ^ (-s.B k i) := by ring
        _ = seedYVar s i * (1 + (seedYVar s k)⁻¹) ^ (-s.B k i) := by
            rw [hyi, hE_cancel, mul_one]
    · have hBki_lt : s.B k i < 0 := not_le.mp hBki
      have hPneg_erase : Pneg = ∏ m ∈ Finset.univ.erase k, s.x m ^ (s.B m k)⁻.toNat := by
        change (∏ m : Fin N, s.x m ^ (s.B m k)⁻.toNat) = _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; simp [hBkk]
      have hrest : (∏ m ∈ Finset.univ.erase k, (s.mutate k).x m ^ (s.mutate k).B m i) =
          (∏ m ∈ Finset.univ.erase k, s.x m ^ s.B m i) * Pneg ^ s.B k i := by
        rw [hPneg_erase, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hmk : m ≠ k := Finset.ne_of_mem_erase hm
        rw [TauCeti.ClusterSeed.mutate_x_of_ne s hmk, TauCeti.ClusterSeed.mutate_B,
          TauCeti.matrixMutation_refl_apply_of_ne hmk hik, posPart_eq_zero.mpr hBki_lt.le,
          negPart_eq_neg.mpr hBki_lt.le, mul_zero, add_zero, mul_neg, sub_neg_eq_add,
          zpow_add₀ (hx m), ← zpow_natCast, ← zpow_mul,
          Int.toNat_of_nonneg (negPart_nonneg (s.B m k))]
      have h1p_ne : 1 + seedYVar s k ≠ 0 := right_ne_zero_of_mul (by rw [← hE_neg]; exact hE)
      have hPneg_eq : Pneg = E * (1 + seedYVar s k)⁻¹ := by
        rw [hE_neg, mul_inv_cancel_right₀ h1p_ne]
      rw [hrest, hPneg_eq, mul_zpow, inv_zpow, ← zpow_neg]
      calc s.x k ^ s.B k i * E ^ (-s.B k i) * ((∏ m ∈ Finset.univ.erase k, s.x m ^ s.B m i) *
            (E ^ s.B k i * (1 + seedYVar s k) ^ (-s.B k i)))
          = (s.x k ^ s.B k i * ∏ m ∈ Finset.univ.erase k, s.x m ^ s.B m i) *
              (E ^ (-s.B k i) * E ^ s.B k i) * (1 + seedYVar s k) ^ (-s.B k i) := by ring
        _ = seedYVar s i * (1 + seedYVar s k) ^ (-s.B k i) := by rw [hyi, hE_cancel, mul_one]

end ClusterSeedsAndYVars

/-! ### 3. Hikami–Inoue Quiver $\Gamma$ and Exchange Matrix $\mathbf{B}$ -/

section HikamiInoueQuiver

/-- Directed edge relation of the Hikami–Inoue quiver $\Gamma$ on $3n + 1$ vertices (`Figure 1`),
given as the union of oriented 4-cycles `3 * m → 3 * m + 1 → 3 * m + 3 → 3 * m + 2 → 3 * m`. -/
def hikamiInoueQuiverEdge (n : ℕ) (i j : Fin (3 * n + 1)) : Prop :=
  ∃ m : Fin n,
    (i.1 = 3 * m.1 ∧ j.1 = 3 * m.1 + 1) ∨ (i.1 = 3 * m.1 + 1 ∧ j.1 = 3 * m.1 + 3) ∨
    (i.1 = 3 * m.1 + 3 ∧ j.1 = 3 * m.1 + 2) ∨ (i.1 = 3 * m.1 + 2 ∧ j.1 = 3 * m.1)

/-- Definitional unfolding of `hikamiInoueQuiverEdge`. -/
theorem hikamiInoueQuiverEdge_def (n : ℕ) (i j : Fin (3 * n + 1)) :
    hikamiInoueQuiverEdge n i j ↔ ∃ m : Fin n,
      (i.1 = 3 * m.1 ∧ j.1 = 3 * m.1 + 1) ∨ (i.1 = 3 * m.1 + 1 ∧ j.1 = 3 * m.1 + 3) ∨
      (i.1 = 3 * m.1 + 3 ∧ j.1 = 3 * m.1 + 2) ∨ (i.1 = 3 * m.1 + 2 ∧ j.1 = 3 * m.1) := by rfl

/-- Decidability of `hikamiInoueQuiverEdge`. -/
instance instDecidableHikamiInoueQuiverEdge (n : ℕ) (i j : Fin (3 * n + 1)) :
    Decidable (hikamiInoueQuiverEdge n i j) :=
  decidable_of_iff _ (hikamiInoueQuiverEdge_def n i j).symm

private lemma hikamiInoueQuiverEdge_asymm {n : ℕ} {i j : Fin (3 * n + 1)}
    (h : hikamiInoueQuiverEdge n i j) : ¬ hikamiInoueQuiverEdge n j i := by
  rcases h with ⟨m, h⟩; rintro ⟨m', h'⟩; omega

/-- Signed adjacency matrix $\mathbf{B}$ of the Hikami–Inoue quiver $\Gamma$ on $3n + 1$
vertices. -/
def hikamiInoueMatrix (n : ℕ) : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℤ :=
  Matrix.of fun i j ↦
    if hikamiInoueQuiverEdge n i j then 1 else if hikamiInoueQuiverEdge n j i then -1 else 0

/-- Entrywise formula for `hikamiInoueMatrix`. -/
@[simp, grind =]
theorem hikamiInoueMatrix_apply (n : ℕ) (i j : Fin (3 * n + 1)) :
    hikamiInoueMatrix n i j =
      if hikamiInoueQuiverEdge n i j then 1
      else if hikamiInoueQuiverEdge n j i then -1 else 0 := by rfl

/-- `hikamiInoueMatrix n` is antisymmetric (`Bᵀ = -B`) for every `n : ℕ`. -/
@[simp]
theorem hikamiInoueMatrix_transpose (n : ℕ) :
    (hikamiInoueMatrix n).transpose = -hikamiInoueMatrix n := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, hikamiInoueMatrix_apply, hikamiInoueMatrix_apply]
  split_ifs with h1 h2
  · exact absurd h2 (hikamiInoueQuiverEdge_asymm h1)
  · rfl
  · rfl
  · rfl

/-- `hikamiInoueMatrix n` admits the constant unit skew-symmetrizer `fun _ ↦ 1`. -/
theorem isSkewSymmetrizer_hikamiInoueMatrix (n : ℕ) :
    (hikamiInoueMatrix n).IsSkewSymmetrizer (fun _ ↦ 1) :=
  isSkewSymmetrizer_one_iff.mpr (hikamiInoueMatrix_transpose n)

/-- Explicit $7 \times 7$ Hikami–Inoue exchange matrix for $n = 2$ (`eq. matrixB`). -/
theorem hikamiInoueMatrix_two :
    hikamiInoueMatrix 2 =
      Matrix.of ![![0, 1, -1, 0, 0, 0, 0], ![-1, 0, 0, 1, 0, 0, 0],
                  ![1, 0, 0, -1, 0, 0, 0], ![0, -1, 1, 0, 1, -1, 0],
                  ![0, 0, 0, -1, 0, 0, 1], ![0, 0, 0, 1, 0, 0, -1],
                  ![0, 0, 0, 0, -1, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hikamiInoueMatrix_apply, hikamiInoueQuiverEdge_def]

end HikamiInoueQuiver

/-! ### 4. Operators $\Phi, \Psi$ on $x$-Variables ($n = 2$) and Erratum 1 -/

section XOperators

private lemma mvPoly_ne_zero_of_aeval_eq_one {K : Type*} [Field K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} (w : Fin n → K) (hw : MvPolynomial.aeval w P = 1) : P ≠ 0 := by
  intro h0; rw [h0, map_zero] at hw; exact one_ne_zero hw.symm

private lemma aeval_rfX_ne_zero_of_ne_zero {K : Type*} [Field K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} (hP : P ≠ 0) : MvPolynomial.aeval (rfX K n) P ≠ 0 := by
  rw [aeval_rfX]; exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hP

/-- Index permutation `(1 ↦ 2 ↦ 5 ↦ 4 ↦ 1)` on `Fin 7` relating `[3, 1, 5, 3]` mutation to
$\Phi$. -/
def hikamiInouePerm : Equiv.Perm (Fin 7) where
  toFun := ![0, 2, 5, 3, 1, 4, 6]
  invFun := ![0, 4, 1, 3, 5, 2, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Numerator polynomials of the repaired $x$-variable operator $\Phi$ ($n = 2$). -/
noncomputable def phiXNum (K : Type*) [CommSemiring K] : Fin 7 → MvPolynomial (Fin 7) K :=
  let x : Fin 7 → MvPolynomial (Fin 7) K := MvPolynomial.X
  ![x 0, x 4, x 0 * x 2 * x 4 + x 2 * x 3 * x 4 + x 0 * x 1 * x 5,
    x 0 * x 2 * x 3 * x 4 + x 2 * x 3 ^ 2 * x 4 + x 0 * x 2 * x 4 * x 6 +
      x 2 * x 3 * x 4 * x 6 + x 0 * x 1 * x 5 * x 6,
    x 2 * x 3 * x 4 + x 2 * x 4 * x 6 + x 1 * x 5 * x 6, x 2, x 6]

/-- Denominator polynomials of the repaired $x$-variable operator $\Phi$ ($n = 2$). -/
noncomputable def phiXDen (K : Type*) [CommSemiring K] : Fin 7 → MvPolynomial (Fin 7) K :=
  let x : Fin 7 → MvPolynomial (Fin 7) K := MvPolynomial.X
  ![1, 1, x 1 * x 3, x 1 * x 3 * x 5, x 3 * x 5, 1, 1]

/-- Numerator polynomials of the inverse $x$-variable operator $\Psi$ ($n = 2$). -/
noncomputable def psiXNum (K : Type*) [CommSemiring K] : Fin 7 → MvPolynomial (Fin 7) K :=
  let x : Fin 7 → MvPolynomial (Fin 7) K := MvPolynomial.X
  ![x 0, x 0 * x 2 * x 4 + x 0 * x 1 * x 5 + x 1 * x 3 * x 5, x 5,
    x 0 * x 1 * x 3 * x 5 + x 1 * x 3 ^ 2 * x 5 + x 0 * x 2 * x 4 * x 6 +
      x 0 * x 1 * x 5 * x 6 + x 1 * x 3 * x 5 * x 6,
    x 1, x 1 * x 3 * x 5 + x 2 * x 4 * x 6 + x 1 * x 5 * x 6, x 6]

/-- Denominator polynomials of the inverse $x$-variable operator $\Psi$ ($n = 2$). -/
noncomputable def psiXDen (K : Type*) [CommSemiring K] : Fin 7 → MvPolynomial (Fin 7) K :=
  let x : Fin 7 → MvPolynomial (Fin 7) K := MvPolynomial.X
  ![1, x 2 * x 3, 1, x 2 * x 3 * x 4, 1, x 3 * x 4, 1]

private lemma phiXDen_ne_zero (K : Type*) [Field K] (i : Fin 7) : phiXDen K i ≠ 0 :=
  mvPoly_ne_zero_of_aeval_eq_one (fun _ ↦ 1) (by fin_cases i <;> dsimp [phiXDen] <;> simp)

private lemma psiXDen_ne_zero (K : Type*) [Field K] (i : Fin 7) : psiXDen K i ≠ 0 :=
  mvPoly_ne_zero_of_aeval_eq_one (fun _ ↦ 1) (by fin_cases i <;> dsimp [psiXDen] <;> simp)

private lemma phiXNum_ne_zero (K : Type*) [Field K] (i : Fin 7) : phiXNum K i ≠ 0 := by
  fin_cases i <;> dsimp [phiXNum] <;>
    solve
    | (refine mvPoly_ne_zero_of_aeval_eq_one (fun _ ↦ 1) ?_; simp)
    | (refine mvPoly_ne_zero_of_aeval_eq_one ![1, 0, 1, 0, 1, 0, 1] ?_; simp)

private lemma psiXNum_ne_zero (K : Type*) [Field K] (i : Fin 7) : psiXNum K i ≠ 0 := by
  fin_cases i <;> dsimp [psiXNum] <;>
    solve
    | (refine mvPoly_ne_zero_of_aeval_eq_one (fun _ ↦ 1) ?_; simp)
    | (refine mvPoly_ne_zero_of_aeval_eq_one ![1, 0, 1, 0, 1, 0, 1] ?_; simp)

private noncomputable def phiXCoord (K : Type*) [Field K] (i : Fin 7) : RatFun K 7 :=
  MvPolynomial.aeval (rfX K 7) (phiXNum K i) / MvPolynomial.aeval (rfX K 7) (phiXDen K i)

private noncomputable def psiXCoord (K : Type*) [Field K] (i : Fin 7) : RatFun K 7 :=
  MvPolynomial.aeval (rfX K 7) (psiXNum K i) / MvPolynomial.aeval (rfX K 7) (psiXDen K i)

private lemma phiXCoord_ne_zero (K : Type*) [Field K] (i : Fin 7) : phiXCoord K i ≠ 0 :=
  div_ne_zero (aeval_rfX_ne_zero_of_ne_zero (phiXNum_ne_zero K i))
    (aeval_rfX_ne_zero_of_ne_zero (phiXDen_ne_zero K i))

private lemma psiXCoord_ne_zero (K : Type*) [Field K] (i : Fin 7) : psiXCoord K i ≠ 0 :=
  div_ne_zero (aeval_rfX_ne_zero_of_ne_zero (psiXNum_ne_zero K i))
    (aeval_rfX_ne_zero_of_ne_zero (psiXDen_ne_zero K i))

private lemma phiX_num234_ne_zero (K : Type*) [Field K] :
    let x := rfX K 7
    x 0 * x 2 * x 4 + x 2 * x 3 * x 4 + x 0 * x 1 * x 5 ≠ 0 ∧
    x 0 * x 2 * x 3 * x 4 + x 2 * x 3 ^ 2 * x 4 + x 0 * x 2 * x 4 * x 6 +
      x 2 * x 3 * x 4 * x 6 + x 0 * x 1 * x 5 * x 6 ≠ 0 ∧
    x 2 * x 3 * x 4 + x 2 * x 4 * x 6 + x 1 * x 5 * x 6 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := aeval_rfX_ne_zero_of_ne_zero (phiXNum_ne_zero K 2); dsimp [phiXNum] at h
    simp only [map_add, map_mul, MvPolynomial.aeval_X] at h; exact h
  · have h := aeval_rfX_ne_zero_of_ne_zero (phiXNum_ne_zero K 3); dsimp [phiXNum] at h
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X] at h; exact h
  · have h := aeval_rfX_ne_zero_of_ne_zero (phiXNum_ne_zero K 4); dsimp [phiXNum] at h
    simp only [map_add, map_mul, MvPolynomial.aeval_X] at h; exact h

private lemma phiXCoord_eq (K : Type*) [Field K] :
    let x := rfX K 7
    phiXCoord K = ![x 0, x 4, (x 0 * x 2 * x 4 + x 2 * x 3 * x 4 + x 0 * x 1 * x 5) / (x 1 * x 3),
      (x 0 * x 2 * x 3 * x 4 + x 2 * x 3 ^ 2 * x 4 + x 0 * x 2 * x 4 * x 6 +
        x 2 * x 3 * x 4 * x 6 + x 0 * x 1 * x 5 * x 6) / (x 1 * x 3 * x 5),
      (x 2 * x 3 * x 4 + x 2 * x 4 * x 6 + x 1 * x 5 * x 6) / (x 3 * x 5), x 2, x 6] := by
  ext i; fin_cases i <;>
    (dsimp [phiXCoord, phiXNum, phiXDen]
     simp only [map_one, map_add, map_mul, map_pow, MvPolynomial.aeval_X, div_one])

private lemma psiXCoord_eq (K : Type*) [Field K] :
    let x := rfX K 7
    psiXCoord K = ![x 0, (x 0 * x 2 * x 4 + x 0 * x 1 * x 5 + x 1 * x 3 * x 5) / (x 2 * x 3), x 5,
      (x 0 * x 1 * x 3 * x 5 + x 1 * x 3 ^ 2 * x 5 + x 0 * x 2 * x 4 * x 6 +
        x 0 * x 1 * x 5 * x 6 + x 1 * x 3 * x 5 * x 6) / (x 2 * x 3 * x 4),
      x 1, (x 1 * x 3 * x 5 + x 2 * x 4 * x 6 + x 1 * x 5 * x 6) / (x 3 * x 4), x 6] := by
  ext i; fin_cases i <;>
    (dsimp [psiXCoord, psiXNum, psiXDen]
     simp only [map_one, map_add, map_mul, map_pow, MvPolynomial.aeval_X, div_one])

private lemma phiX_comp_psiX (K : Type*) [Field K] (i : Fin 7) :
    MvPolynomial.aeval (psiXCoord K) (phiXNum K i) /
      MvPolynomial.aeval (psiXCoord K) (phiXDen K i) = rfX K 7 i := by
  have hx2 := rfX_ne_zero K 7 2; have hx3 := rfX_ne_zero K 7 3; have hx4 := rfX_ne_zero K 7 4
  let g1v := rfX K 7 0 * rfX K 7 2 * rfX K 7 4 + rfX K 7 0 * rfX K 7 1 * rfX K 7 5 +
    rfX K 7 1 * rfX K 7 3 * rfX K 7 5
  let g3v := rfX K 7 0 * rfX K 7 1 * rfX K 7 3 * rfX K 7 5 +
    rfX K 7 1 * rfX K 7 3 ^ 2 * rfX K 7 5 + rfX K 7 0 * rfX K 7 2 * rfX K 7 4 * rfX K 7 6 +
    rfX K 7 0 * rfX K 7 1 * rfX K 7 5 * rfX K 7 6 + rfX K 7 1 * rfX K 7 3 * rfX K 7 5 * rfX K 7 6
  let g5v := rfX K 7 1 * rfX K 7 3 * rfX K 7 5 + rfX K 7 2 * rfX K 7 4 * rfX K 7 6 +
    rfX K 7 1 * rfX K 7 5 * rfX K 7 6
  have hG1 : g1v ≠ 0 := by
    have h := aeval_rfX_ne_zero_of_ne_zero (psiXNum_ne_zero K 1); dsimp [psiXNum] at h
    simp only [map_add, map_mul, MvPolynomial.aeval_X] at h; exact h
  have hG3 : g3v ≠ 0 := by
    have h := aeval_rfX_ne_zero_of_ne_zero (psiXNum_ne_zero K 3); dsimp [psiXNum] at h
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X] at h; exact h
  have hG5 : g5v ≠ 0 := by
    have h := aeval_rfX_ne_zero_of_ne_zero (psiXNum_ne_zero K 5); dsimp [psiXNum] at h
    simp only [map_add, map_mul, MvPolynomial.aeval_X] at h; exact h
  have hmain : ∀ g1 g3 g5 : RatFun K 7, g1 ≠ 0 → g3 ≠ 0 → g5 ≠ 0 →
      g1 = g1v → g3 = g3v → g5 = g5v →
      MvPolynomial.aeval (psiXCoord K) (phiXNum K i) /
        MvPolynomial.aeval (psiXCoord K) (phiXDen K i) = rfX K 7 i := by
    intro g1 g3 g5 hg1 hg3 hg5 hg1_eq hg3_eq hg5_eq
    have hG : psiXCoord K =
        ![rfX K 7 0, g1 / (rfX K 7 2 * rfX K 7 3), rfX K 7 5,
          g3 / (rfX K 7 2 * rfX K 7 3 * rfX K 7 4), rfX K 7 1,
          g5 / (rfX K 7 3 * rfX K 7 4), rfX K 7 6] := by
      rw [hg1_eq, hg3_eq, hg5_eq]; exact psiXCoord_eq K
    (fin_cases i <;>
      (dsimp [phiXNum, phiXDen]
       simp only [map_one, map_add, map_mul, map_pow, MvPolynomial.aeval_X]
       rw [hG]; dsimp; field_simp [hg1, hg3, hg5, hx2, hx3, hx4]))
    all_goals (rw [hg1_eq, hg3_eq, hg5_eq]; ring)
  exact hmain _ _ _ hG1 hG3 hG5 rfl rfl rfl

private lemma psiX_comp_phiX (K : Type*) [Field K] (i : Fin 7) :
    MvPolynomial.aeval (phiXCoord K) (psiXNum K i) /
      MvPolynomial.aeval (phiXCoord K) (psiXDen K i) = rfX K 7 i := by
  have hx1 := rfX_ne_zero K 7 1; have hx3 := rfX_ne_zero K 7 3; have hx5 := rfX_ne_zero K 7 5
  let f2v := rfX K 7 0 * rfX K 7 2 * rfX K 7 4 + rfX K 7 2 * rfX K 7 3 * rfX K 7 4 +
    rfX K 7 0 * rfX K 7 1 * rfX K 7 5
  let f3v := rfX K 7 0 * rfX K 7 2 * rfX K 7 3 * rfX K 7 4 +
    rfX K 7 2 * rfX K 7 3 ^ 2 * rfX K 7 4 + rfX K 7 0 * rfX K 7 2 * rfX K 7 4 * rfX K 7 6 +
    rfX K 7 2 * rfX K 7 3 * rfX K 7 4 * rfX K 7 6 + rfX K 7 0 * rfX K 7 1 * rfX K 7 5 * rfX K 7 6
  let f4v := rfX K 7 2 * rfX K 7 3 * rfX K 7 4 + rfX K 7 2 * rfX K 7 4 * rfX K 7 6 +
    rfX K 7 1 * rfX K 7 5 * rfX K 7 6
  rcases phiX_num234_ne_zero K with ⟨hF2, hF3, hF4⟩
  have hmain : ∀ f2 f3 f4 : RatFun K 7, f2 ≠ 0 → f3 ≠ 0 → f4 ≠ 0 →
      f2 = f2v → f3 = f3v → f4 = f4v →
      MvPolynomial.aeval (phiXCoord K) (psiXNum K i) /
        MvPolynomial.aeval (phiXCoord K) (psiXDen K i) = rfX K 7 i := by
    intro f2 f3 f4 hf2 hf3 hf4 hf2_eq hf3_eq hf4_eq
    have hF : phiXCoord K =
        ![rfX K 7 0, rfX K 7 4, f2 / (rfX K 7 1 * rfX K 7 3),
          f3 / (rfX K 7 1 * rfX K 7 3 * rfX K 7 5), f4 / (rfX K 7 3 * rfX K 7 5),
          rfX K 7 2, rfX K 7 6] := by
      rw [hf2_eq, hf3_eq, hf4_eq]; exact phiXCoord_eq K
    (fin_cases i <;>
      (dsimp [psiXNum, psiXDen]
       simp only [map_one, map_add, map_mul, map_pow, MvPolynomial.aeval_X]
       rw [hF]; dsimp; field_simp [hf2, hf3, hf4, hx1, hx3, hx5]))
    all_goals (rw [hf2_eq, hf3_eq, hf4_eq]; ring)
  exact hmain _ _ _ hF2 hF3 hF4 rfl rfl rfl

/-- Repaired Hikami–Inoue birational R-operator $\Phi$ on $x$-variables (`RatFun K 7`). -/
noncomputable def phiXOp (K : Type*) [Field K] : BirationalOp K 7 :=
  BirationalOp.ofInverseFractions (phiXNum K) (phiXDen K) (psiXNum K) (psiXDen K)
    (phiXDen_ne_zero K) (psiXDen_ne_zero K) (phiXCoord K) (psiXCoord K)
    (fun i ↦ by simp [phiXCoord, aeval_rfX]) (fun i ↦ by simp [psiXCoord, aeval_rfX])
    (fun i ↦ by fin_cases i <;> dsimp [phiXDen] <;> simp [psiXCoord_ne_zero])
    (fun i ↦ by fin_cases i <;> dsimp [psiXDen] <;> simp [phiXCoord_ne_zero])
    (phiX_comp_psiX K) (psiX_comp_phiX K)

/-- Inverse birational operator $\Psi = \Phi^{-1}$ on $x$-variables (`RatFun K 7`). -/
noncomputable def psiXOp (K : Type*) [Field K] : BirationalOp K 7 := (phiXOp K)⁻¹

/-- Definitional unfolding of `psiXOp`. -/
theorem psiXOp_def (K : Type*) [Field K] : psiXOp K = (phiXOp K)⁻¹ := by rfl

/-- Rational fraction presentation of `(phiXOp K).coord i`. -/
@[simp]
theorem phiXOp_coord_eq_div (K : Type*) [Field K] (i : Fin 7) :
    (phiXOp K).coord i = algebraMap (MvPolynomial (Fin 7) K) (RatFun K 7) (phiXNum K i) /
      algebraMap (MvPolynomial (Fin 7) K) (RatFun K 7) (phiXDen K i) := by
  dsimp only [phiXOp]; rw [BirationalOp.ofInverseFractions_coord]; simp [phiXCoord, aeval_rfX]

/-- Rational fraction presentation of `(psiXOp K).coord i`. -/
@[simp]
theorem psiXOp_coord_eq_div (K : Type*) [Field K] (i : Fin 7) :
    (psiXOp K).coord i = algebraMap (MvPolynomial (Fin 7) K) (RatFun K 7) (psiXNum K i) /
      algebraMap (MvPolynomial (Fin 7) K) (RatFun K 7) (psiXDen K i) := by
  dsimp only [psiXOp, phiXOp]; rw [BirationalOp.ofInverseFractions_inv_coord]
  simp [psiXCoord, aeval_rfX]

/-- Explicit 7-tuple coordinate formula for `phiXOp K` (repaired eqs. 301–309). -/
theorem phiXOp_coord (K : Type*) [Field K] :
    (phiXOp K).coord =
      let x := rfX K 7
      ![x 0, x 4, (x 0 * x 2 * x 4 + x 2 * x 3 * x 4 + x 0 * x 1 * x 5) / (x 1 * x 3),
        (x 0 * x 2 * x 3 * x 4 + x 2 * x 3 ^ 2 * x 4 + x 0 * x 2 * x 4 * x 6 +
          x 2 * x 3 * x 4 * x 6 + x 0 * x 1 * x 5 * x 6) / (x 1 * x 3 * x 5),
        (x 2 * x 3 * x 4 + x 2 * x 4 * x 6 + x 1 * x 5 * x 6) / (x 3 * x 5), x 2, x 6] := by
  ext i; rw [phiXOp_coord_eq_div, ← aeval_rfX, ← aeval_rfX]; exact congr_fun (phiXCoord_eq K) i

/-- Explicit 7-tuple coordinate formula for `psiXOp K` (eqs. 324–332). -/
theorem psiXOp_coord (K : Type*) [Field K] :
    (psiXOp K).coord =
      let x := rfX K 7
      ![x 0, (x 0 * x 2 * x 4 + x 0 * x 1 * x 5 + x 1 * x 3 * x 5) / (x 2 * x 3), x 5,
        (x 0 * x 1 * x 3 * x 5 + x 1 * x 3 ^ 2 * x 5 + x 0 * x 2 * x 4 * x 6 +
          x 0 * x 1 * x 5 * x 6 + x 1 * x 3 * x 5 * x 6) / (x 2 * x 3 * x 4),
        x 1, (x 1 * x 3 * x 5 + x 2 * x 4 * x 6 + x 1 * x 5 * x 6) / (x 3 * x 4), x 6] := by
  ext i; rw [psiXOp_coord_eq_div, ← aeval_rfX, ← aeval_rfX]; exact congr_fun (psiXCoord_eq K) i

private def hikamiInoueMat1 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![0, 1, -1, 0, 0, 0, 0], ![-1, 0, 1, -1, 1, 0, 0],
    ![1, -1, 0, 1, 0, -1, 0], ![0, 1, -1, 0, -1, 1, 0],
    ![0, -1, 0, 1, 0, -1, 1], ![0, 0, 1, -1, 1, 0, -1], ![0, 0, 0, 0, -1, 1, 0]]

private def hikamiInoueMat2 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![0, -1, 0, 0, 1, 0, 0], ![1, 0, -1, 1, -1, 0, 0],
    ![0, 1, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1, 0],
    ![-1, 1, 0, 0, 0, -1, 1], ![0, 0, 1, -1, 1, 0, -1], ![0, 0, 0, 0, -1, 1, 0]]

private def hikamiInoueMat3 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![0, -1, 0, 0, 1, 0, 0], ![1, 0, -1, 1, -1, 0, 0],
    ![0, 1, 0, -1, 0, 1, -1], ![0, -1, 1, 0, 1, -1, 0],
    ![-1, 1, 0, -1, 0, 1, 0], ![0, 0, -1, 1, -1, 0, 1], ![0, 0, 1, 0, 0, -1, 0]]

private def hikamiInoueMat4 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![0, -1, 0, 0, 1, 0, 0], ![1, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, -1], ![0, 1, -1, 0, -1, 1, 0],
    ![-1, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 1], ![0, 0, 1, 0, 0, -1, 0]]

private lemma hikamiInoueMat1_eq :
    TauCeti.matrixMutation (Function.Embedding.refl (Fin 7)) (hikamiInoueMatrix 2) 3 =
      hikamiInoueMat1 := by
  rw [hikamiInoueMatrix_two]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [hikamiInoueMat1, TauCeti.matrixMutation_apply]

private lemma hikamiInoueMat2_eq :
    TauCeti.matrixMutation (Function.Embedding.refl (Fin 7)) hikamiInoueMat1 1 =
      hikamiInoueMat2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hikamiInoueMat1, hikamiInoueMat2, TauCeti.matrixMutation_apply]

private lemma hikamiInoueMat3_eq :
    TauCeti.matrixMutation (Function.Embedding.refl (Fin 7)) hikamiInoueMat2 5 =
      hikamiInoueMat3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hikamiInoueMat2, hikamiInoueMat3, TauCeti.matrixMutation_apply]

private lemma hikamiInoueMat4_eq :
    TauCeti.matrixMutation (Function.Embedding.refl (Fin 7)) hikamiInoueMat3 3 =
      hikamiInoueMat4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hikamiInoueMat3, hikamiInoueMat4, TauCeti.matrixMutation_apply]

private lemma hikamiInoueMat4_perm :
    hikamiInoueMat4.submatrix hikamiInouePerm.symm hikamiInouePerm.symm =
      hikamiInoueMatrix 2 := by
  rw [hikamiInoueMatrix_two]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [hikamiInoueMat4, hikamiInouePerm]

/-- Mutating `initialClusterSeed K (hikamiInoueMatrix 2)` along `[3, 1, 5, 3]` and permuting by
`hikamiInouePerm` (`1 ↦ 2 ↦ 5 ↦ 4 ↦ 1`) preserves `hikamiInoueMatrix 2` and produces the repaired
coordinate tuple `(phiXOp K).coord`. -/
theorem mutateWord_hikamiInoue_two (K : Type*) [Field K] :
    ((initialClusterSeed K (hikamiInoueMatrix 2)).mutateWord [3, 1, 5, 3]).reindex
      hikamiInouePerm = ⟨(phiXOp K).coord, hikamiInoueMatrix 2⟩ := by
  have hB₀_col3 : (fun i : Fin 7 ↦ hikamiInoueMatrix 2 i 3) = ![0, 1, -1, 0, -1, 1, 0] := by
    rw [hikamiInoueMatrix_two]; ext i; fin_cases i <;> simp
  have hB₁_col1 : (fun i : Fin 7 ↦ hikamiInoueMat1 i 1) = ![1, 0, -1, 1, -1, 0, 0] := by
    ext i; fin_cases i <;> simp [hikamiInoueMat1]
  have hB₂_col5 : (fun i : Fin 7 ↦ hikamiInoueMat2 i 5) = ![0, 0, -1, 1, -1, 0, 1] := by
    ext i; fin_cases i <;> simp [hikamiInoueMat2]
  have hB₃_col3 : (fun i : Fin 7 ↦ hikamiInoueMat3 i 3) = ![0, 1, -1, 0, -1, 1, 0] := by
    ext i; fin_cases i <;> simp [hikamiInoueMat3]
  refine TauCeti.ClusterSeed.ext ?_ ?_
  · rw [phiXOp_coord]
    let s₀ := initialClusterSeed K (hikamiInoueMatrix 2)
    have hx1 := rfX_ne_zero K 7 1; have hx3 := rfX_ne_zero K 7 3; have hx5 := rfX_ne_zero K 7 5
    have hs1_ne {k : Fin 7} (hk : k ≠ 3) : (s₀.mutate 3).x k = rfX K 7 k := by
      rw [TauCeti.ClusterSeed.mutate_x_of_ne _ hk, initialClusterSeed_x]
    have hs1_3 : (s₀.mutate 3).x 3 =
        (rfX K 7 1 * rfX K 7 5 + rfX K 7 2 * rfX K 7 4) / rfX K 7 3 := by
      rw [TauCeti.ClusterSeed.mutate_x_same, initialClusterSeed_x, initialClusterSeed_B,
        TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def, Fin.prod_univ_seven, Fin.prod_univ_seven]
      simp only [congr_fun hB₀_col3]; norm_num; field_simp [hx3]
    have hs2_1 : ((s₀.mutate 3).mutate 1).x 1 =
        (rfX K 7 0 * rfX K 7 2 * rfX K 7 4 + rfX K 7 2 * rfX K 7 3 * rfX K 7 4 +
          rfX K 7 0 * rfX K 7 1 * rfX K 7 5) / (rfX K 7 1 * rfX K 7 3) := by
      rw [TauCeti.ClusterSeed.mutate_x_same, TauCeti.ClusterSeed.mutate_B, initialClusterSeed_B,
        hikamiInoueMat1_eq, TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def, Fin.prod_univ_seven, Fin.prod_univ_seven]
      simp only [congr_fun hB₁_col1, hs1_3, hs1_ne (by decide : (0 : Fin 7) ≠ 3),
        hs1_ne (by decide : (1 : Fin 7) ≠ 3), hs1_ne (by decide : (2 : Fin 7) ≠ 3),
        hs1_ne (by decide : (4 : Fin 7) ≠ 3), hs1_ne (by decide : (5 : Fin 7) ≠ 3),
        hs1_ne (by decide : (6 : Fin 7) ≠ 3)]
      norm_num; field_simp [hx1, hx3]; ring
    have hs2_3 : ((s₀.mutate 3).mutate 1).x 3 =
        (rfX K 7 1 * rfX K 7 5 + rfX K 7 2 * rfX K 7 4) / rfX K 7 3 := by
      rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide), hs1_3]
    have hs2_ne {k : Fin 7} (hk1 : k ≠ 1) (hk3 : k ≠ 3) :
        ((s₀.mutate 3).mutate 1).x k = rfX K 7 k := by
      rw [TauCeti.ClusterSeed.mutate_x_of_ne _ hk1, hs1_ne hk3]
    have hs3_5 : (((s₀.mutate 3).mutate 1).mutate 5).x 5 =
        (rfX K 7 2 * rfX K 7 3 * rfX K 7 4 + rfX K 7 2 * rfX K 7 4 * rfX K 7 6 +
          rfX K 7 1 * rfX K 7 5 * rfX K 7 6) / (rfX K 7 3 * rfX K 7 5) := by
      rw [TauCeti.ClusterSeed.mutate_x_same, TauCeti.ClusterSeed.mutate_B,
        TauCeti.ClusterSeed.mutate_B, initialClusterSeed_B, hikamiInoueMat1_eq,
        hikamiInoueMat2_eq, TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def, Fin.prod_univ_seven, Fin.prod_univ_seven]
      simp only [congr_fun hB₂_col5, hs2_1, hs2_3,
        hs2_ne (by decide : (0 : Fin 7) ≠ 1) (by decide),
        hs2_ne (by decide : (2 : Fin 7) ≠ 1) (by decide),
        hs2_ne (by decide : (4 : Fin 7) ≠ 1) (by decide),
        hs2_ne (by decide : (5 : Fin 7) ≠ 1) (by decide),
        hs2_ne (by decide : (6 : Fin 7) ≠ 1) (by decide)]
      norm_num; field_simp [hx3, hx5]; ring
    have hs3_1 : (((s₀.mutate 3).mutate 1).mutate 5).x 1 = ((s₀.mutate 3).mutate 1).x 1 :=
      TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide)
    have hs3_ne {k : Fin 7} (hk5 : k ≠ 5) (hk1 : k ≠ 1) (hk3 : k ≠ 3) :
        (((s₀.mutate 3).mutate 1).mutate 5).x k = rfX K 7 k := by
      rw [TauCeti.ClusterSeed.mutate_x_of_ne _ hk5, hs2_ne hk1 hk3]
    have hsum : rfX K 7 1 * rfX K 7 5 + rfX K 7 2 * rfX K 7 4 ≠ 0 := by
      have hp := aeval_rfX_ne_zero_of_ne_zero (K := K) (n := 7)
        (P := MvPolynomial.X 1 * MvPolynomial.X 5 + MvPolynomial.X 2 * MvPolynomial.X 4)
        (mvPoly_ne_zero_of_aeval_eq_one ![0, 1, 0, 0, 0, 1, 0] (by simp))
      simp only [map_add, map_mul, MvPolynomial.aeval_X] at hp; exact hp
    have hs4_main : ∀ d : RatFun K 7, d ≠ 0 →
        d = rfX K 7 1 * rfX K 7 5 + rfX K 7 2 * rfX K 7 4 →
        ((((s₀.mutate 3).mutate 1).mutate 5).mutate 3).x 3 =
          (rfX K 7 0 * rfX K 7 2 * rfX K 7 3 * rfX K 7 4 +
            rfX K 7 2 * rfX K 7 3 ^ 2 * rfX K 7 4 +
            rfX K 7 0 * rfX K 7 2 * rfX K 7 4 * rfX K 7 6 +
            rfX K 7 2 * rfX K 7 3 * rfX K 7 4 * rfX K 7 6 +
            rfX K 7 0 * rfX K 7 1 * rfX K 7 5 * rfX K 7 6) /
          (rfX K 7 1 * rfX K 7 3 * rfX K 7 5) := by
      intro d hd_ne hd_eq
      have hs3_3 : (((s₀.mutate 3).mutate 1).mutate 5).x 3 = d / rfX K 7 3 := by
        rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide), hs2_3, hd_eq]
      rw [TauCeti.ClusterSeed.mutate_x_same, TauCeti.ClusterSeed.mutate_B,
        TauCeti.ClusterSeed.mutate_B, TauCeti.ClusterSeed.mutate_B, initialClusterSeed_B,
        hikamiInoueMat1_eq, hikamiInoueMat2_eq, hikamiInoueMat3_eq,
        TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def, Fin.prod_univ_seven, Fin.prod_univ_seven]
      simp only [congr_fun hB₃_col3, hs3_1, hs2_1, hs3_3, hs3_5,
        hs3_ne (by decide : (0 : Fin 7) ≠ 5) (by decide) (by decide),
        hs3_ne (by decide : (2 : Fin 7) ≠ 5) (by decide) (by decide),
        hs3_ne (by decide : (4 : Fin 7) ≠ 5) (by decide) (by decide),
        hs3_ne (by decide : (6 : Fin 7) ≠ 5) (by decide) (by decide)]
      norm_num; field_simp [hx1, hx3, hx5, hd_ne]; rw [hd_eq]; ring
    have hs4_3 := hs4_main _ hsum rfl
    have hs4_ne {k : Fin 7} (hk3 : k ≠ 3) (hk5 : k ≠ 5) (hk1 : k ≠ 1) :
        ((((s₀.mutate 3).mutate 1).mutate 5).mutate 3).x k = rfX K 7 k := by
      rw [TauCeti.ClusterSeed.mutate_x_of_ne _ hk3, hs3_ne hk5 hk1 hk3]
    ext i
    simp only [TauCeti.ClusterSeed.reindex_x, Function.comp_apply,
      TauCeti.ClusterSeed.mutateWord_def, List.foldl]
    fin_cases i
    · change ((((s₀.mutate 3).mutate 1).mutate 5).mutate 3).x 0 = rfX K 7 0
      exact hs4_ne (by decide) (by decide) (by decide)
    · change ((((s₀.mutate 3).mutate 1).mutate 5).mutate 3).x 4 = rfX K 7 4
      exact hs4_ne (by decide) (by decide) (by decide)
    · change ((((s₀.mutate 3).mutate 1).mutate 5).mutate 3).x 1 = _
      rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide), hs3_1, hs2_1]; rfl
    · change ((((s₀.mutate 3).mutate 1).mutate 5).mutate 3).x 3 = _; rw [hs4_3]; rfl
    · change ((((s₀.mutate 3).mutate 1).mutate 5).mutate 3).x 5 = _
      rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide), hs3_5]; rfl
    · change ((((s₀.mutate 3).mutate 1).mutate 5).mutate 3).x 2 = rfX K 7 2
      exact hs4_ne (by decide) (by decide) (by decide)
    · change ((((s₀.mutate 3).mutate 1).mutate 5).mutate 3).x 6 = rfX K 7 6
      exact hs4_ne (by decide) (by decide) (by decide)
  · simp only [TauCeti.ClusterSeed.reindex_B, TauCeti.ClusterSeed.mutateWord_def, List.foldl,
      TauCeti.ClusterSeed.mutate_B, initialClusterSeed_B, hikamiInoueMat1_eq, hikamiInoueMat2_eq,
      hikamiInoueMat3_eq, hikamiInoueMat4_eq, hikamiInoueMat4_perm]

/-- Unedited tuple map $\Phi_{\mathrm{raw}}$ with the printed line-306 numerator
$x_1 x_3 x_5 + x_3 x_4 x_5 + x_1 x_2 x_6$ for $\Phi_5$. -/
def phiXRawTuple {L : Type*} [Field L] (x : Fin 7 → L) : Fin 7 → L :=
  ![x 0, x 4, (x 0 * x 2 * x 4 + x 2 * x 3 * x 4 + x 0 * x 1 * x 5) / (x 1 * x 3),
    (x 0 * x 2 * x 3 * x 4 + x 2 * x 3 ^ 2 * x 4 + x 0 * x 2 * x 4 * x 6 +
      x 2 * x 3 * x 4 * x 6 + x 0 * x 1 * x 5 * x 6) / (x 1 * x 3 * x 5),
    (x 0 * x 2 * x 4 + x 2 * x 3 * x 4 + x 0 * x 1 * x 5) / (x 3 * x 5), x 2, x 6]

/-- Rational test point `(1, 1, 1, 1, 1, 1, 2)` for Erratum 1. -/
def erratum1Point : Fin 7 → ℚ := ![1, 1, 1, 1, 1, 1, 2]

/-- All coordinates of `erratum1Point` are nonzero. -/
theorem erratum1Point_ne_zero (i : Fin 7) : erratum1Point i ≠ 0 := by fin_cases i <;> decide

/-- Evaluating `phiXRawTuple` at `erratum1Point` gives `![1, 1, 3, 8, 3, 1, 2]`, and applying
`psiXOp ℚ` maps it to `![1, 3 / 4, 1, 3 / 2, 1, 7 / 6, 2]`, whose coordinate `5` is `7 / 6 ≠ 1`. -/
theorem erratum1_psiXOp_phiXRawTuple :
    MapsPoint (psiXOp ℚ) (phiXRawTuple erratum1Point)
      ![1, 3 / 4, 1, 3 / 2, 1, 7 / 6, 2] ∧
    ¬ MapsPoint (psiXOp ℚ) (phiXRawTuple erratum1Point) erratum1Point := by
  have hraw : phiXRawTuple erratum1Point = ![1, 1, 3, 8, 3, 1, 2] := by
    ext i; fin_cases i <;> dsimp [phiXRawTuple, erratum1Point] <;> norm_num
  have hmaps : MapsPoint (psiXOp ℚ) (phiXRawTuple erratum1Point)
      ![1, 3 / 4, 1, 3 / 2, 1, 7 / 6, 2] := by
    rw [mapsPoint_def]; intro i; rw [psiXOp_coord_eq_div, hraw]
    have hden : MvPolynomial.aeval (![1, 1, 3, 8, 3, 1, (2 : ℚ)]) (psiXDen ℚ i) ≠ 0 := by
      fin_cases i <;> dsimp [psiXDen] <;> simp
    convert evalAt_poly_div (K := ℚ) (L := ℚ) (psiXNum ℚ i) hden using 1
    fin_cases i <;> dsimp [psiXNum, psiXDen] <;> simp <;> norm_num
  refine ⟨hmaps, fun hbad ↦ ?_⟩
  have heq := congr_fun (hmaps.unique hbad) 5
  dsimp [erratum1Point] at heq; norm_num at heq

end XOperators

/-! ### 5. Operators $\varphi, \psi$ on $y$-Variables ($n = 2$), Erratum 2, and Lemma 2.1 -/

section YOperators

/-- Numerator polynomials of the repaired $y$-variable operator $\varphi$ (eq. `ytrans`). -/
noncomputable def phiYNum (K : Type*) [CommSemiring K] : Fin 7 → MvPolynomial (Fin 7) K :=
  let y : Fin 7 → MvPolynomial (Fin 7) K := MvPolynomial.X
  let C' := 1 + y 1 + y 5 + y 1 * y 5 + y 1 * y 3 * y 5
  ![y 0 * (1 + y 1 + y 1 * y 3), y 1 * y 3 * y 4 * y 5, C', y 3, C',
    y 1 * y 2 * y 3 * y 5, (1 + y 5 + y 3 * y 5) * y 6]

/-- Denominator polynomials of the repaired $y$-variable operator $\varphi$ (eq. `ytrans`). -/
noncomputable def phiYDen (K : Type*) [CommSemiring K] : Fin 7 → MvPolynomial (Fin 7) K :=
  let y : Fin 7 → MvPolynomial (Fin 7) K := MvPolynomial.X
  let C' := 1 + y 1 + y 5 + y 1 * y 5 + y 1 * y 3 * y 5
  ![1, C', y 1 * y 3, (1 + y 1 + y 1 * y 3) * (1 + y 5 + y 3 * y 5), y 3 * y 5, C', 1]

/-- Numerator polynomials of the inverse $y$-variable operator $\psi$ (eq. `y-1trans`). -/
noncomputable def psiYNum (K : Type*) [CommSemiring K] : Fin 7 → MvPolynomial (Fin 7) K :=
  let y : Fin 7 → MvPolynomial (Fin 7) K := MvPolynomial.X
  let C := 1 + y 3 + y 2 * y 3 + y 3 * y 4 + y 2 * y 3 * y 4
  ![y 0 * y 2 * y 3, y 4, C * y 5, (1 + y 3 + y 2 * y 3) * (1 + y 3 + y 3 * y 4),
    y 1 * C, y 2, y 3 * y 4 * y 6]

/-- Denominator polynomials of the inverse $y$-variable operator $\psi$ (eq. `y-1trans`). -/
noncomputable def psiYDen (K : Type*) [CommSemiring K] : Fin 7 → MvPolynomial (Fin 7) K :=
  let y : Fin 7 → MvPolynomial (Fin 7) K := MvPolynomial.X
  let C := 1 + y 3 + y 2 * y 3 + y 3 * y 4 + y 2 * y 3 * y 4
  ![1 + y 3 + y 2 * y 3, C, 1, y 2 * y 3 * y 4, 1, C, 1 + y 3 + y 3 * y 4]

private lemma phiYDen_ne_zero (K : Type*) [Field K] (i : Fin 7) : phiYDen K i ≠ 0 := by
  fin_cases i <;> dsimp [phiYDen] <;>
    solve
    | (refine mvPoly_ne_zero_of_aeval_eq_one 0 ?_; simp)
    | (refine mvPoly_ne_zero_of_aeval_eq_one (fun _ ↦ 1) ?_; simp)

private lemma psiYDen_ne_zero (K : Type*) [Field K] (i : Fin 7) : psiYDen K i ≠ 0 := by
  fin_cases i <;> dsimp [psiYDen] <;>
    solve
    | (refine mvPoly_ne_zero_of_aeval_eq_one 0 ?_; simp)
    | (refine mvPoly_ne_zero_of_aeval_eq_one (fun _ ↦ 1) ?_; simp)

private noncomputable def phiYCoord (K : Type*) [Field K] (i : Fin 7) : RatFun K 7 :=
  MvPolynomial.aeval (rfX K 7) (phiYNum K i) / MvPolynomial.aeval (rfX K 7) (phiYDen K i)

private noncomputable def psiYCoord (K : Type*) [Field K] (i : Fin 7) : RatFun K 7 :=
  MvPolynomial.aeval (rfX K 7) (psiYNum K i) / MvPolynomial.aeval (rfX K 7) (psiYDen K i)

private lemma psiYCoord_eq (K : Type*) [Field K] :
    let y := rfX K 7
    let A := 1 + y 3 + y 2 * y 3
    let B := 1 + y 3 + y 3 * y 4
    let C := 1 + y 3 + y 2 * y 3 + y 3 * y 4 + y 2 * y 3 * y 4
    psiYCoord K = ![y 0 * y 2 * y 3 / A, y 4 / C, C * y 5, A * B / (y 2 * y 3 * y 4),
      y 1 * C, y 2 / C, y 3 * y 4 * y 6 / B] := by
  ext i; fin_cases i <;>
    (dsimp [psiYCoord, psiYNum, psiYDen]
     simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X, div_one])

private lemma phiYCoord_eq (K : Type*) [Field K] :
    let y := rfX K 7
    let C' := 1 + y 1 + y 5 + y 1 * y 5 + y 1 * y 3 * y 5
    phiYCoord K = ![y 0 * (1 + y 1 + y 1 * y 3), (y 1 * y 3 * y 4 * y 5) / C', C' / (y 1 * y 3),
      y 3 / ((1 + y 1 + y 1 * y 3) * (1 + y 5 + y 3 * y 5)), C' / (y 3 * y 5),
      (y 1 * y 2 * y 3 * y 5) / C', (1 + y 5 + y 3 * y 5) * y 6] := by
  ext i; fin_cases i <;>
    (dsimp [phiYCoord, phiYNum, phiYDen]
     simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X, div_one])

private lemma psiY_factors (K : Type*) [Field K] :
    let y := rfX K 7
    let A := 1 + y 3 + y 2 * y 3
    let B := 1 + y 3 + y 3 * y 4
    let C := 1 + y 3 + y 2 * y 3 + y 3 * y 4 + y 2 * y 3 * y 4
    let G := psiYCoord K
    A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
    1 + G 1 + G 1 * G 3 = A / (y 2 * y 3) ∧
    1 + G 5 + G 3 * G 5 = B / (y 3 * y 4) ∧
    1 + G 1 + G 5 + G 1 * G 5 + G 1 * G 3 * G 5 = (A * B) / (C * y 3) := by
  have hy2 := rfX_ne_zero K 7 2; have hy3 := rfX_ne_zero K 7 3; have hy4 := rfX_ne_zero K 7 4
  let av := 1 + rfX K 7 3 + rfX K 7 2 * rfX K 7 3
  let bv := 1 + rfX K 7 3 + rfX K 7 3 * rfX K 7 4
  let cv := 1 + rfX K 7 3 + rfX K 7 2 * rfX K 7 3 + rfX K 7 3 * rfX K 7 4 +
    rfX K 7 2 * rfX K 7 3 * rfX K 7 4
  have hA : av ≠ 0 := by
    have h := aeval_rfX_ne_zero_of_ne_zero (psiYDen_ne_zero K 0); dsimp [psiYDen] at h
    simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X] at h; exact h
  have hB : bv ≠ 0 := by
    have h := aeval_rfX_ne_zero_of_ne_zero (psiYDen_ne_zero K 6); dsimp [psiYDen] at h
    simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X] at h; exact h
  have hC : cv ≠ 0 := by
    have h := aeval_rfX_ne_zero_of_ne_zero (psiYDen_ne_zero K 1); dsimp [psiYDen] at h
    simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X] at h; exact h
  refine ⟨hA, hB, hC, ?_⟩
  have hG3 : psiYCoord K 3 = av * bv / (rfX K 7 2 * rfX K 7 3 * rfX K 7 4) := by
    rw [psiYCoord_eq]; rfl
  have hmain : ∀ c : RatFun K 7, c ≠ 0 → c = cv →
      (1 + psiYCoord K 1 + psiYCoord K 1 * psiYCoord K 3 = av / (rfX K 7 2 * rfX K 7 3)) ∧
      (1 + psiYCoord K 5 + psiYCoord K 3 * psiYCoord K 5 = bv / (rfX K 7 3 * rfX K 7 4)) ∧
      (1 + psiYCoord K 1 + psiYCoord K 5 + psiYCoord K 1 * psiYCoord K 5 +
        psiYCoord K 1 * psiYCoord K 3 * psiYCoord K 5 = av * bv / (c * rfX K 7 3)) := by
    intro c hc_ne hc_eq
    have hG1 : psiYCoord K 1 = rfX K 7 4 / c := by rw [hc_eq, psiYCoord_eq]; rfl
    have hG5 : psiYCoord K 5 = rfX K 7 2 / c := by rw [hc_eq, psiYCoord_eq]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hG1, hG3]; field_simp [hy2, hy3, hy4, hc_ne]; rw [hc_eq]; ring
    · rw [hG5, hG3]; field_simp [hy2, hy3, hy4, hc_ne]; rw [hc_eq]; ring
    · rw [hG1, hG5, hG3]; field_simp [hy2, hy3, hy4, hc_ne]; rw [hc_eq]; ring
  exact hmain _ hC rfl

private lemma phiY_factors (K : Type*) [Field K] :
    let y := rfX K 7
    let A' := 1 + y 1 + y 1 * y 3
    let B' := 1 + y 5 + y 3 * y 5
    let C' := 1 + y 1 + y 5 + y 1 * y 5 + y 1 * y 3 * y 5
    let F := phiYCoord K
    A' ≠ 0 ∧ B' ≠ 0 ∧ C' ≠ 0 ∧
    1 + F 3 + F 2 * F 3 = C' / (y 1 * B') ∧
    1 + F 3 + F 3 * F 4 = C' / (y 5 * A') ∧
    1 + F 3 + F 2 * F 3 + F 3 * F 4 + F 2 * F 3 * F 4 = C' / (y 1 * y 3 * y 5) := by
  have hy1 := rfX_ne_zero K 7 1; have hy3 := rfX_ne_zero K 7 3; have hy5 := rfX_ne_zero K 7 5
  let a'v := 1 + rfX K 7 1 + rfX K 7 1 * rfX K 7 3
  let b'v := 1 + rfX K 7 5 + rfX K 7 3 * rfX K 7 5
  let c'v := 1 + rfX K 7 1 + rfX K 7 5 + rfX K 7 1 * rfX K 7 5 +
    rfX K 7 1 * rfX K 7 3 * rfX K 7 5
  have hA' : a'v ≠ 0 := by
    have h := aeval_rfX_ne_zero_of_ne_zero (K := K) (n := 7)
      (P := 1 + MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 3)
      (mvPoly_ne_zero_of_aeval_eq_one 0 (by simp))
    simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X] at h; exact h
  have hB' : b'v ≠ 0 := by
    have h := aeval_rfX_ne_zero_of_ne_zero (K := K) (n := 7)
      (P := 1 + MvPolynomial.X 5 + MvPolynomial.X 3 * MvPolynomial.X 5)
      (mvPoly_ne_zero_of_aeval_eq_one 0 (by simp))
    simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X] at h; exact h
  have hC' : c'v ≠ 0 := by
    have h := aeval_rfX_ne_zero_of_ne_zero (phiYDen_ne_zero K 1); dsimp [phiYDen] at h
    simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X] at h; exact h
  refine ⟨hA', hB', hC', ?_⟩
  have hF2 : phiYCoord K 2 = c'v / (rfX K 7 1 * rfX K 7 3) := by rw [phiYCoord_eq]; rfl
  have hF4 : phiYCoord K 4 = c'v / (rfX K 7 3 * rfX K 7 5) := by rw [phiYCoord_eq]; rfl
  have hmain : ∀ a' b' : RatFun K 7, a' ≠ 0 → b' ≠ 0 → a' = a'v → b' = b'v →
      (1 + phiYCoord K 3 + phiYCoord K 2 * phiYCoord K 3 = c'v / (rfX K 7 1 * b')) ∧
      (1 + phiYCoord K 3 + phiYCoord K 3 * phiYCoord K 4 = c'v / (rfX K 7 5 * a')) ∧
      (1 + phiYCoord K 3 + phiYCoord K 2 * phiYCoord K 3 + phiYCoord K 3 * phiYCoord K 4 +
        phiYCoord K 2 * phiYCoord K 3 * phiYCoord K 4 =
        c'v / (rfX K 7 1 * rfX K 7 3 * rfX K 7 5)) := by
    intro a' b' ha'_ne hb'_ne ha'_eq hb'_eq
    have hF3 : phiYCoord K 3 = rfX K 7 3 / (a' * b') := by
      rw [ha'_eq, hb'_eq, phiYCoord_eq]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hF2, hF3]; field_simp [hy1, hy3, ha'_ne, hb'_ne]; rw [ha'_eq, hb'_eq]; ring
    · rw [hF4, hF3]; field_simp [hy3, hy5, ha'_ne, hb'_ne]; rw [ha'_eq, hb'_eq]; ring
    · rw [hF2, hF4, hF3]; field_simp [hy1, hy3, hy5, ha'_ne, hb'_ne]; rw [ha'_eq, hb'_eq]; ring
  exact hmain _ _ hA' hB' rfl rfl

private lemma aeval_psiY_phiYDen_ne_zero (K : Type*) [Field K] (i : Fin 7) :
    MvPolynomial.aeval (psiYCoord K) (phiYDen K i) ≠ 0 := by
  rcases psiY_factors K with ⟨hA, hB, hC, hf1, hf2, hf3⟩
  have hy2 := rfX_ne_zero K 7 2; have hy3 := rfX_ne_zero K 7 3; have hy4 := rfX_ne_zero K 7 4
  fin_cases i <;> dsimp [phiYDen] <;> simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
  · exact one_ne_zero
  · rw [hf3]; exact div_ne_zero (mul_ne_zero hA hB) (mul_ne_zero hC hy3)
  · rw [psiYCoord_eq]; dsimp; exact mul_ne_zero (div_ne_zero hy4 hC)
      (div_ne_zero (mul_ne_zero hA hB) (mul_ne_zero (mul_ne_zero hy2 hy3) hy4))
  · rw [hf1, hf2]; exact mul_ne_zero
      (div_ne_zero hA (mul_ne_zero hy2 hy3)) (div_ne_zero hB (mul_ne_zero hy3 hy4))
  · rw [psiYCoord_eq]; dsimp; exact mul_ne_zero
      (div_ne_zero (mul_ne_zero hA hB) (mul_ne_zero (mul_ne_zero hy2 hy3) hy4))
      (div_ne_zero hy2 hC)
  · rw [hf3]; exact div_ne_zero (mul_ne_zero hA hB) (mul_ne_zero hC hy3)
  · exact one_ne_zero

private lemma aeval_phiY_psiYDen_ne_zero (K : Type*) [Field K] (i : Fin 7) :
    MvPolynomial.aeval (phiYCoord K) (psiYDen K i) ≠ 0 := by
  rcases phiY_factors K with ⟨hA', hB', hC', hf1, hf2, hf3⟩
  have hy1 := rfX_ne_zero K 7 1; have hy3 := rfX_ne_zero K 7 3; have hy5 := rfX_ne_zero K 7 5
  fin_cases i <;> dsimp [psiYDen] <;> simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
  · rw [hf1]; exact div_ne_zero hC' (mul_ne_zero hy1 hB')
  · rw [hf3]; exact div_ne_zero hC' (mul_ne_zero (mul_ne_zero hy1 hy3) hy5)
  · exact one_ne_zero
  · rw [phiYCoord_eq]; dsimp; exact mul_ne_zero (mul_ne_zero
      (div_ne_zero hC' (mul_ne_zero hy1 hy3)) (div_ne_zero hy3 (mul_ne_zero hA' hB')))
      (div_ne_zero hC' (mul_ne_zero hy3 hy5))
  · exact one_ne_zero
  · rw [hf3]; exact div_ne_zero hC' (mul_ne_zero (mul_ne_zero hy1 hy3) hy5)
  · rw [hf2]; exact div_ne_zero hC' (mul_ne_zero hy5 hA')

private lemma phiY_comp_psiY (K : Type*) [Field K] (i : Fin 7) :
    MvPolynomial.aeval (psiYCoord K) (phiYNum K i) /
      MvPolynomial.aeval (psiYCoord K) (phiYDen K i) = rfX K 7 i := by
  rcases psiY_factors K with ⟨hA, hB, hC, hf1, hf2, hf3⟩
  have hy2 := rfX_ne_zero K 7 2; have hy3 := rfX_ne_zero K 7 3; have hy4 := rfX_ne_zero K 7 4
  let av := 1 + rfX K 7 3 + rfX K 7 2 * rfX K 7 3
  let bv := 1 + rfX K 7 3 + rfX K 7 3 * rfX K 7 4
  let cv := 1 + rfX K 7 3 + rfX K 7 2 * rfX K 7 3 + rfX K 7 3 * rfX K 7 4 +
    rfX K 7 2 * rfX K 7 3 * rfX K 7 4
  have hmain : ∀ a b c : RatFun K 7, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a = av → b = bv → c = cv →
      MvPolynomial.aeval (psiYCoord K) (phiYNum K i) /
        MvPolynomial.aeval (psiYCoord K) (phiYDen K i) = rfX K 7 i := by
    intro a b c ha hb hc ha_eq hb_eq hc_eq
    have hG : psiYCoord K =
        ![rfX K 7 0 * rfX K 7 2 * rfX K 7 3 / a, rfX K 7 4 / c, c * rfX K 7 5,
          a * b / (rfX K 7 2 * rfX K 7 3 * rfX K 7 4), rfX K 7 1 * c, rfX K 7 2 / c,
          rfX K 7 3 * rfX K 7 4 * rfX K 7 6 / b] := by
      rw [ha_eq, hb_eq, hc_eq]; exact psiYCoord_eq K
    have hf1' : 1 + psiYCoord K 1 + psiYCoord K 1 * psiYCoord K 3 =
        a / (rfX K 7 2 * rfX K 7 3) := by rw [ha_eq]; exact hf1
    have hf2' : 1 + psiYCoord K 5 + psiYCoord K 3 * psiYCoord K 5 =
        b / (rfX K 7 3 * rfX K 7 4) := by rw [hb_eq]; exact hf2
    have hf3' : 1 + psiYCoord K 1 + psiYCoord K 5 + psiYCoord K 1 * psiYCoord K 5 +
        psiYCoord K 1 * psiYCoord K 3 * psiYCoord K 5 = a * b / (c * rfX K 7 3) := by
      rw [ha_eq, hb_eq, hc_eq]; exact hf3
    fin_cases i <;>
      (dsimp [phiYNum, phiYDen]
       simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
       (try rw [hf3']); (try rw [hf1']); (try rw [hf2'])
       rw [hG]; dsimp; field_simp [ha, hb, hc, hy2, hy3, hy4])
  exact hmain _ _ _ hA hB hC rfl rfl rfl

private lemma psiY_comp_phiY (K : Type*) [Field K] (i : Fin 7) :
    MvPolynomial.aeval (phiYCoord K) (psiYNum K i) /
      MvPolynomial.aeval (phiYCoord K) (psiYDen K i) = rfX K 7 i := by
  rcases phiY_factors K with ⟨hA', hB', hC', hf1, hf2, hf3⟩
  have hy1 := rfX_ne_zero K 7 1; have hy3 := rfX_ne_zero K 7 3; have hy5 := rfX_ne_zero K 7 5
  let a'v := 1 + rfX K 7 1 + rfX K 7 1 * rfX K 7 3
  let b'v := 1 + rfX K 7 5 + rfX K 7 3 * rfX K 7 5
  let c'v := 1 + rfX K 7 1 + rfX K 7 5 + rfX K 7 1 * rfX K 7 5 +
    rfX K 7 1 * rfX K 7 3 * rfX K 7 5
  have hmain : ∀ a' b' c' : RatFun K 7, a' ≠ 0 → b' ≠ 0 → c' ≠ 0 →
      a' = a'v → b' = b'v → c' = c'v →
      MvPolynomial.aeval (phiYCoord K) (psiYNum K i) /
        MvPolynomial.aeval (phiYCoord K) (psiYDen K i) = rfX K 7 i := by
    intro a' b' c' ha' hb' hc' ha'_eq hb'_eq hc'_eq
    have hF : phiYCoord K =
        ![rfX K 7 0 * a', (rfX K 7 1 * rfX K 7 3 * rfX K 7 4 * rfX K 7 5) / c',
          c' / (rfX K 7 1 * rfX K 7 3), rfX K 7 3 / (a' * b'),
          c' / (rfX K 7 3 * rfX K 7 5), (rfX K 7 1 * rfX K 7 2 * rfX K 7 3 * rfX K 7 5) / c',
          b' * rfX K 7 6] := by
      rw [ha'_eq, hb'_eq, hc'_eq]; exact phiYCoord_eq K
    have hf1' : 1 + phiYCoord K 3 + phiYCoord K 2 * phiYCoord K 3 =
        c' / (rfX K 7 1 * b') := by rw [hb'_eq, hc'_eq]; exact hf1
    have hf2' : 1 + phiYCoord K 3 + phiYCoord K 3 * phiYCoord K 4 =
        c' / (rfX K 7 5 * a') := by rw [ha'_eq, hc'_eq]; exact hf2
    have hf3' : 1 + phiYCoord K 3 + phiYCoord K 2 * phiYCoord K 3 + phiYCoord K 3 * phiYCoord K 4
        + phiYCoord K 2 * phiYCoord K 3 * phiYCoord K 4 =
        c' / (rfX K 7 1 * rfX K 7 3 * rfX K 7 5) := by rw [hc'_eq]; exact hf3
    fin_cases i <;>
      (dsimp [psiYNum, psiYDen]
       simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
       (try rw [hf3']); (try rw [hf1']); (try rw [hf2'])
       rw [hF]; dsimp; field_simp [ha', hb', hc', hy1, hy3, hy5])
  exact hmain _ _ _ hA' hB' hC' rfl rfl rfl

/-- Repaired Hikami–Inoue birational R-operator $\varphi$ on $y$-variables (`RatFun K 7`). -/
noncomputable def phiYOp (K : Type*) [Field K] : BirationalOp K 7 :=
  BirationalOp.ofInverseFractions (phiYNum K) (phiYDen K) (psiYNum K) (psiYDen K)
    (phiYDen_ne_zero K) (psiYDen_ne_zero K) (phiYCoord K) (psiYCoord K)
    (fun i ↦ by simp [phiYCoord, aeval_rfX]) (fun i ↦ by simp [psiYCoord, aeval_rfX])
    (aeval_psiY_phiYDen_ne_zero K) (aeval_phiY_psiYDen_ne_zero K)
    (phiY_comp_psiY K) (psiY_comp_phiY K)

/-- Inverse birational operator $\psi = \varphi^{-1}$ on $y$-variables (`RatFun K 7`). -/
noncomputable def psiYOp (K : Type*) [Field K] : BirationalOp K 7 := (phiYOp K)⁻¹

/-- Definitional unfolding of `psiYOp`. -/
theorem psiYOp_def (K : Type*) [Field K] : psiYOp K = (phiYOp K)⁻¹ := by rfl

/-- Rational fraction presentation of `(phiYOp K).coord i`. -/
@[simp]
theorem phiYOp_coord_eq_div (K : Type*) [Field K] (i : Fin 7) :
    (phiYOp K).coord i = algebraMap (MvPolynomial (Fin 7) K) (RatFun K 7) (phiYNum K i) /
      algebraMap (MvPolynomial (Fin 7) K) (RatFun K 7) (phiYDen K i) := by
  dsimp only [phiYOp]; rw [BirationalOp.ofInverseFractions_coord]; simp [phiYCoord, aeval_rfX]

/-- Rational fraction presentation of `(psiYOp K).coord i`. -/
@[simp]
theorem psiYOp_coord_eq_div (K : Type*) [Field K] (i : Fin 7) :
    (psiYOp K).coord i = algebraMap (MvPolynomial (Fin 7) K) (RatFun K 7) (psiYNum K i) /
      algebraMap (MvPolynomial (Fin 7) K) (RatFun K 7) (psiYDen K i) := by
  dsimp only [psiYOp, phiYOp]; rw [BirationalOp.ofInverseFractions_inv_coord]
  simp [psiYCoord, aeval_rfX]

/-- Explicit 7-tuple coordinate formula for `phiYOp K` (repaired eq. `ytrans`). -/
theorem phiYOp_coord (K : Type*) [Field K] :
    (phiYOp K).coord =
      let y := rfX K 7
      let C' := 1 + y 1 + y 5 + y 1 * y 5 + y 1 * y 3 * y 5
      ![y 0 * (1 + y 1 + y 1 * y 3), (y 1 * y 3 * y 4 * y 5) / C', C' / (y 1 * y 3),
        y 3 / ((1 + y 1 + y 1 * y 3) * (1 + y 5 + y 3 * y 5)), C' / (y 3 * y 5),
        (y 1 * y 2 * y 3 * y 5) / C', (1 + y 5 + y 3 * y 5) * y 6] := by
  ext i; rw [phiYOp_coord_eq_div, ← aeval_rfX, ← aeval_rfX]; exact congr_fun (phiYCoord_eq K) i

/-- Explicit 7-tuple coordinate formula for `psiYOp K` (eq. `y-1trans`). -/
theorem psiYOp_coord (K : Type*) [Field K] :
    (psiYOp K).coord =
      let y := rfX K 7
      let C := 1 + y 3 + y 2 * y 3 + y 3 * y 4 + y 2 * y 3 * y 4
      ![(y 0 * y 2 * y 3) / (1 + y 3 + y 2 * y 3), y 4 / C, C * y 5,
        ((1 + y 3 + y 2 * y 3) * (1 + y 3 + y 3 * y 4)) / (y 2 * y 3 * y 4),
        y 1 * C, y 2 / C, (y 3 * y 4 * y 6) / (1 + y 3 + y 3 * y 4)] := by
  ext i; rw [psiYOp_coord_eq_div, ← aeval_rfX, ← aeval_rfX]; exact congr_fun (psiYCoord_eq K) i

/-- Intertwining identity from $x$-variables to $y$-variables in `RatFun K 7`: for
`s₀ = initialClusterSeed K (hikamiInoueMatrix 2)`, `(phiXOp K).toEquiv` transforms `seedYVar s₀ j`
according to `phiYNum K j / phiYDen K j` with non-vanishing denominator. -/
theorem phiXOp_intertwines_seedYVar (K : Type*) [Field K] (j : Fin 7) :
    let s₀ := initialClusterSeed K (hikamiInoueMatrix 2)
    MvPolynomial.aeval (seedYVar s₀) (phiYDen K j) ≠ 0 ∧
      (phiXOp K).toEquiv (seedYVar s₀ j) =
        MvPolynomial.aeval (seedYVar s₀) (phiYNum K j) /
          MvPolynomial.aeval (seedYVar s₀) (phiYDen K j) := by
  let s₀ := initialClusterSeed K (hikamiInoueMatrix 2)
  have hy_eq : seedYVar s₀ =
      let x := rfX K 7
      ![x 2 / x 1, x 0 / x 3, x 3 / x 0, (x 1 * x 5) / (x 2 * x 4),
        x 3 / x 6, x 6 / x 3, x 4 / x 5] := by
    ext i
    rw [seedYVar_apply, initialClusterSeed_x, initialClusterSeed_B, hikamiInoueMatrix_two,
      Fin.prod_univ_seven]
    fin_cases i <;> simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have h0 := rfX_ne_zero K 7 0; have h1 := rfX_ne_zero K 7 1; have h2 := rfX_ne_zero K 7 2
  have h3 := rfX_ne_zero K 7 3; have h4 := rfX_ne_zero K 7 4; have h5 := rfX_ne_zero K 7 5
  have h6 := rfX_ne_zero K 7 6
  let p2v := rfX K 7 0 * rfX K 7 2 * rfX K 7 4 + rfX K 7 2 * rfX K 7 3 * rfX K 7 4 +
    rfX K 7 0 * rfX K 7 1 * rfX K 7 5
  let p3v := rfX K 7 0 * rfX K 7 2 * rfX K 7 3 * rfX K 7 4 +
    rfX K 7 2 * rfX K 7 3 ^ 2 * rfX K 7 4 + rfX K 7 0 * rfX K 7 2 * rfX K 7 4 * rfX K 7 6 +
    rfX K 7 2 * rfX K 7 3 * rfX K 7 4 * rfX K 7 6 + rfX K 7 0 * rfX K 7 1 * rfX K 7 5 * rfX K 7 6
  let p4v := rfX K 7 2 * rfX K 7 3 * rfX K 7 4 + rfX K 7 2 * rfX K 7 4 * rfX K 7 6 +
    rfX K 7 1 * rfX K 7 5 * rfX K 7 6
  rcases phiX_num234_ne_zero K with ⟨hP2, hP3, hP4⟩
  have hA_eq : 1 + seedYVar s₀ 1 + seedYVar s₀ 1 * seedYVar s₀ 3 =
      p2v / (rfX K 7 2 * rfX K 7 3 * rfX K 7 4) := by
    rw [hy_eq]; dsimp [p2v]; field_simp [h2, h3, h4]; ring
  have hB_eq : 1 + seedYVar s₀ 5 + seedYVar s₀ 3 * seedYVar s₀ 5 =
      p4v / (rfX K 7 2 * rfX K 7 3 * rfX K 7 4) := by
    rw [hy_eq]; dsimp [p4v]; field_simp [h2, h3, h4]
  have hC_eq : 1 + seedYVar s₀ 1 + seedYVar s₀ 5 + seedYVar s₀ 1 * seedYVar s₀ 5 +
      seedYVar s₀ 1 * seedYVar s₀ 3 * seedYVar s₀ 5 =
      p3v / (rfX K 7 2 * rfX K 7 3 ^ 2 * rfX K 7 4) := by
    rw [hy_eq]; dsimp [p3v]; field_simp [h2, h3, h4]; ring
  have hden_ne : MvPolynomial.aeval (seedYVar s₀) (phiYDen K j) ≠ 0 := by
    fin_cases j <;> dsimp [phiYDen] <;> simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
    · exact one_ne_zero
    · rw [hC_eq]; exact div_ne_zero hP3 (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 h3)) h4)
    · rw [hy_eq]; dsimp; exact mul_ne_zero (div_ne_zero h0 h3)
        (div_ne_zero (mul_ne_zero h1 h5) (mul_ne_zero h2 h4))
    · rw [hA_eq, hB_eq]; exact mul_ne_zero (div_ne_zero hP2 (mul_ne_zero (mul_ne_zero h2 h3) h4))
        (div_ne_zero hP4 (mul_ne_zero (mul_ne_zero h2 h3) h4))
    · rw [hy_eq]; dsimp; exact mul_ne_zero
        (div_ne_zero (mul_ne_zero h1 h5) (mul_ne_zero h2 h4)) (div_ne_zero h6 h3)
    · rw [hC_eq]; exact div_ne_zero hP3 (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 h3)) h4)
    · exact one_ne_zero
  refine ⟨hden_ne, ?_⟩
  have htoEquiv (m : Fin 7) : (phiXOp K).toEquiv (rfX K 7 m) = (phiXOp K).coord m :=
    (BirationalOp.coord_def (phiXOp K) m).symm
  have hmain : ∀ (p2 p3 p4 : RatFun K 7), p2 ≠ 0 → p3 ≠ 0 → p4 ≠ 0 →
      ((phiXOp K).coord =
        let x := rfX K 7
        ![x 0, x 4, p2 / (x 1 * x 3), p3 / (x 1 * x 3 * x 5), p4 / (x 3 * x 5), x 2, x 6]) →
      1 + seedYVar s₀ 1 + seedYVar s₀ 1 * seedYVar s₀ 3 =
        p2 / (rfX K 7 2 * rfX K 7 3 * rfX K 7 4) →
      1 + seedYVar s₀ 5 + seedYVar s₀ 3 * seedYVar s₀ 5 =
        p4 / (rfX K 7 2 * rfX K 7 3 * rfX K 7 4) →
      1 + seedYVar s₀ 1 + seedYVar s₀ 5 + seedYVar s₀ 1 * seedYVar s₀ 5 +
          seedYVar s₀ 1 * seedYVar s₀ 3 * seedYVar s₀ 5 =
        p3 / (rfX K 7 2 * rfX K 7 3 ^ 2 * rfX K 7 4) →
      (phiXOp K).toEquiv (seedYVar s₀ j) =
        MvPolynomial.aeval (seedYVar s₀) (phiYNum K j) /
          MvPolynomial.aeval (seedYVar s₀) (phiYDen K j) := by
    intro p2 p3 p4 hp2 hp3 hp4 hcoord hA' hB' hC'
    fin_cases j <;>
      (dsimp [phiYNum, phiYDen]
       simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
       (try rw [hC']); (try rw [hA']); (try rw [hB'])
       rw [hy_eq]; dsimp
       simp only [map_div₀, map_mul, htoEquiv, hcoord]; dsimp
       field_simp [h0, h1, h2, h3, h4, h5, h6, hp2, hp3, hp4])
  exact hmain _ _ _ hP2 hP3 hP4 (phiXOp_coord K) hA_eq hB_eq hC_eq

/-- Unedited tuple map $\varphi_{\mathrm{raw}}$ with the printed line-351 numerator
$1 + y_2 + y_4 + y_2 y_6 + y_2 y_4 y_6$ for $\varphi_3$. -/
def phiYRawTuple {L : Type*} [Field L] (y : Fin 7 → L) : Fin 7 → L :=
  let C' := 1 + y 1 + y 5 + y 1 * y 5 + y 1 * y 3 * y 5
  ![y 0 * (1 + y 1 + y 1 * y 3), (y 1 * y 3 * y 4 * y 5) / C',
    (1 + y 1 + y 3 + y 1 * y 5 + y 1 * y 3 * y 5) / (y 1 * y 3),
    y 3 / ((1 + y 1 + y 1 * y 3) * (1 + y 5 + y 3 * y 5)), C' / (y 3 * y 5),
    (y 1 * y 2 * y 3 * y 5) / C', (1 + y 5 + y 3 * y 5) * y 6]

/-- Rational test point `(1, 1, 1, 2, 1, 1, 1)` for Erratum 2. -/
def erratum2Point : Fin 7 → ℚ := ![1, 1, 1, 2, 1, 1, 1]

/-- Evaluating `phiYRawTuple` at `erratum2Point` gives `![4, 1 / 3, 7 / 2, 1 / 8, 3, 1 / 3, 4]`,
and applying `psiYOp ℚ` maps it to `![28 / 25, 12 / 13, 13 / 12, 25 / 14, 13 / 12, 14 / 13, 1]`,
refuting $\psi \circ \varphi_{\mathrm{raw}} = \mathrm{id}$. -/
theorem erratum2_psiYOp_phiYRawTuple :
    MapsPoint (psiYOp ℚ) (phiYRawTuple erratum2Point)
      ![28 / 25, 12 / 13, 13 / 12, 25 / 14, 13 / 12, 14 / 13, 1] ∧
    ¬ MapsPoint (psiYOp ℚ) (phiYRawTuple erratum2Point) erratum2Point := by
  have hraw : phiYRawTuple erratum2Point = ![4, 1 / 3, 7 / 2, 1 / 8, 3, 1 / 3, 4] := by
    ext i; fin_cases i <;> dsimp [phiYRawTuple, erratum2Point] <;> norm_num
  have hmaps : MapsPoint (psiYOp ℚ) (phiYRawTuple erratum2Point)
      ![28 / 25, 12 / 13, 13 / 12, 25 / 14, 13 / 12, 14 / 13, 1] := by
    rw [mapsPoint_def]; intro i; rw [psiYOp_coord_eq_div, hraw]
    have hden : MvPolynomial.aeval (![4, 1 / 3, 7 / 2, 1 / 8, 3, 1 / 3, (4 : ℚ)])
        (psiYDen ℚ i) ≠ 0 := by
      fin_cases i <;> dsimp [psiYDen] <;> simp <;> norm_num
    convert evalAt_poly_div (K := ℚ) (L := ℚ) (psiYNum ℚ i) hden using 1
    fin_cases i <;> dsimp [psiYNum, psiYDen] <;> simp <;> norm_num
  refine ⟨hmaps, fun hbad ↦ ?_⟩
  have heq := congr_fun (hmaps.unique hbad) 0
  dsimp [erratum2Point] at heq; norm_num at heq

/-- Lemma 2.1 & 4-variable reduction for `phiYOp K`: setting $y_1 = y_4 = y_7 = -1$ preserves
$-1$ in coordinates `0, 3, 6` and acts by the 4-variable rational formula on `(z 0..z 3)`. -/
theorem mapsPoint_phiYOp_reduced {K L : Type*} [Field K] [Field L] [Algebra K L]
    {z : Fin 4 → L} (hz0 : z 0 ≠ 0) (hz3 : z 3 ≠ 0) (hden : 1 + z 0 + z 3 ≠ 0) :
    MapsPoint (phiYOp K) ![-1, z 0, z 1, -1, z 2, z 3, -1]
      ![-1, -(z 0 * z 2 * z 3) / (1 + z 0 + z 3), -(1 + z 0 + z 3) / z 0, -1,
        -(1 + z 0 + z 3) / z 3, -(z 0 * z 1 * z 3) / (1 + z 0 + z 3), -1] := by
  let u : Fin 7 → L := ![-1, z 0, z 1, -1, z 2, z 3, -1]
  have hC : 1 + z 0 + z 3 + z 0 * z 3 + z 0 * -1 * z 3 = 1 + z 0 + z 3 := by ring
  have hA : (1 : L) + z 0 + z 0 * -1 = 1 := by ring
  have hB : (1 : L) + z 3 + -1 * z 3 = 1 := by ring
  rw [mapsPoint_def]; intro i; rw [phiYOp_coord_eq_div]
  have hdi : MvPolynomial.aeval u (phiYDen K i) ≠ 0 := by
    fin_cases i <;> dsimp [phiYDen] <;>
      simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
    · exact one_ne_zero
    · dsimp [u]; rwa [hC]
    · dsimp [u]; exact mul_ne_zero hz0 (neg_ne_zero.mpr one_ne_zero)
    · dsimp [u]; rw [hA, hB, mul_one]; exact one_ne_zero
    · dsimp [u]; exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hz3
    · dsimp [u]; rwa [hC]
    · exact one_ne_zero
  convert evalAt_poly_div (K := K) (L := L) (u := u) (phiYNum K i) hdi using 1
  have hmain : ∀ d : L, d ≠ 0 → d = 1 + z 0 + z 3 →
      MvPolynomial.aeval u (phiYNum K i) / MvPolynomial.aeval u (phiYDen K i) =
        ![-1, -(z 0 * z 2 * z 3) / d, -d / z 0, -1, -d / z 3, -(z 0 * z 1 * z 3) / d, -1] i := by
    intro d hd_ne hd_eq
    fin_cases i <;>
      (dsimp [phiYNum, phiYDen]; simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
       dsimp [u]; (try rw [hC, ← hd_eq]); (try rw [hA]); (try rw [hB])
       field_simp [hz0, hz3, hd_ne])
  exact (hmain (1 + z 0 + z 3) hden rfl).symm

/-- Lemma 2.1 & 4-variable reduction for `psiYOp K`: setting $y_1 = y_4 = y_7 = -1$ preserves
$-1$ in coordinates `0, 3, 6` and acts by the inverse 4-variable rational formula on
`(z 0..z 3)`. -/
theorem mapsPoint_psiYOp_reduced {K L : Type*} [Field K] [Field L] [Algebra K L]
    {z : Fin 4 → L} (hz1 : z 1 ≠ 0) (hz2 : z 2 ≠ 0) (hden : z 1 + z 2 + z 1 * z 2 ≠ 0) :
    MapsPoint (psiYOp K) ![-1, z 0, z 1, -1, z 2, z 3, -1]
      ![-1, -z 2 / (z 1 + z 2 + z 1 * z 2), -(z 1 + z 2 + z 1 * z 2) * z 3, -1,
        -z 0 * (z 1 + z 2 + z 1 * z 2), -z 1 / (z 1 + z 2 + z 1 * z 2), -1] := by
  let u : Fin 7 → L := ![-1, z 0, z 1, -1, z 2, z 3, -1]
  have hC : (1 : L) + -1 + z 1 * -1 + -1 * z 2 + z 1 * -1 * z 2 = -(z 1 + z 2 + z 1 * z 2) := by
    ring
  have hA : (1 : L) + -1 + z 1 * -1 = -z 1 := by ring
  have hB : (1 : L) + -1 + -1 * z 2 = -z 2 := by ring
  rw [mapsPoint_def]; intro i; rw [psiYOp_coord_eq_div]
  have hdi : MvPolynomial.aeval u (psiYDen K i) ≠ 0 := by
    fin_cases i <;> dsimp [psiYDen] <;>
      simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
    · dsimp [u]; rw [hA]; exact neg_ne_zero.mpr hz1
    · dsimp [u]; rw [hC]; exact neg_ne_zero.mpr hden
    · exact one_ne_zero
    · dsimp [u]; exact mul_ne_zero (mul_ne_zero hz1 (neg_ne_zero.mpr one_ne_zero)) hz2
    · exact one_ne_zero
    · dsimp [u]; rw [hC]; exact neg_ne_zero.mpr hden
    · dsimp [u]; rw [hB]; exact neg_ne_zero.mpr hz2
  convert evalAt_poly_div (K := K) (L := L) (u := u) (psiYNum K i) hdi using 1
  have hmain : ∀ d : L, d ≠ 0 → d = z 1 + z 2 + z 1 * z 2 →
      MvPolynomial.aeval u (psiYNum K i) / MvPolynomial.aeval u (psiYDen K i) =
        ![-1, -z 2 / d, -d * z 3, -1, -z 0 * d, -z 1 / d, -1] i := by
    intro d hd_ne hd_eq
    fin_cases i <;>
      (dsimp [psiYNum, psiYDen]; simp only [map_one, map_add, map_mul, MvPolynomial.aeval_X]
       dsimp [u]; (try rw [hC, ← hd_eq]); (try rw [hA]); (try rw [hB])
       field_simp [hz1, hz2, hd_ne])
  exact (hmain (z 1 + z 2 + z 1 * z 2) hden rfl).symm

/-- Direct statement of Lemma 2.1 (`arXiv:2408.12684v1`, lines 382–387): any specialization image
of `![-1, z 0, z 1, -1, z 2, z 3, -1]` under `phiYOp K` or `psiYOp K` has coordinates `0, 3, 6`
equal to `-1`. -/
theorem lemma_two_one_fixed_neg_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    {z : Fin 4 → L} {v w : Fin 7 → L}
    (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) (hz2 : z 2 ≠ 0) (hz3 : z 3 ≠ 0)
    (hdenφ : 1 + z 0 + z 3 ≠ 0) (hdenψ : z 1 + z 2 + z 1 * z 2 ≠ 0)
    (hφ : MapsPoint (phiYOp K) ![-1, z 0, z 1, -1, z 2, z 3, -1] v)
    (hψ : MapsPoint (psiYOp K) ![-1, z 0, z 1, -1, z 2, z 3, -1] w) :
    (v 0 = -1 ∧ v 3 = -1 ∧ v 6 = -1) ∧ (w 0 = -1 ∧ w 3 = -1 ∧ w 6 = -1) := by
  have hv := hφ.unique (mapsPoint_phiYOp_reduced hz0 hz3 hdenφ)
  have hw := hψ.unique (mapsPoint_psiYOp_reduced hz1 hz2 hdenψ)
  subst hv; subst hw; simp

end YOperators

end Papers.arxiv_2408_12684
