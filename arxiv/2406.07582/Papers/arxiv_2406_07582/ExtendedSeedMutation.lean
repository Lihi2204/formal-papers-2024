module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakanishi,
"Addendum to 'Structure of seeds in generalized cluster algebras'",
arXiv:2406.07582 (v1), https://arxiv.org/abs/2406.07582v1.
Original paper copyright (c) 2024 Tomoki Nakanishi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2406_07582.SemifieldProjection

/-!
# Extended $Y$-Seed and Cluster-Variable Mutation (`24n2.tex`, Lines 42–79)

Formalizes the replacement of mutation formulas `(2.5)` and `(2.6)` in Tomoki Nakanishi,
*Addendum to "Structure of seeds in generalized cluster algebras"* (`arXiv:2406.07582v1`,
`24n2.tex`, lines 42–79):

1. **Extended $Y$-seed mutation (`addendumYTupleMutationAux`, `addendumYTupleMutation`,
   `AddendumYSeed`)**:
   Proves independence of the sign parameter $\varepsilon \in \{1, -1\}$, specialization to
   ordinary $Y$-seed mutation when $d_k = 1$, equivariance along `CoefficientSemifieldHom`, and
   unconditional involutivity $\mu_k(\mu_k(y, B)) = (y, B)$.
2. **Extended cluster-variable mutation (`addendumYHat`, `addendumExchangePoly`,
   `addendumXTupleMutationAux`, `addendumXTupleMutation`, `AddendumSeed`)**:
   Proves sign independence in $\varepsilon \in \{1, -1\}$, the polynomial-numerator clearing
   identity, $\hat y$-mutation compatibility (`[Nak15, Prop. 2.7]`), and seed involutivity
   $\mu_k(\mu_k(x, y, B)) = (x, y, B)$.
3. **Canonical ambient field (`ClusterAmbientField K ℙ`)**:
   Constructs $\mathcal{F} = \mathrm{Frac}(\mathbb{Z}[\mathbb{P}][\mathbf{x}])$ with free
   initial generators `ambientCluster` and proves unconditional one-step seed involutivity at
   `AddendumSeed.initial`.

## Main declarations

- `Papers.arxiv_2406_07582.addendumYTupleMutationAux`,
  `Papers.arxiv_2406_07582.addendumYTupleMutationAux_neg_one`,
  `Papers.arxiv_2406_07582.addendumYTupleMutation`,
  `Papers.arxiv_2406_07582.addendumYTupleMutation_eq_yTupleMutation`,
  `Papers.arxiv_2406_07582.addendumYTupleMutation_addendumYTupleMutation`,
  `Papers.arxiv_2406_07582.AddendumYSeed`
- `Papers.arxiv_2406_07582.addendumYHat`,
  `Papers.arxiv_2406_07582.addendumExchangePoly`,
  `Papers.arxiv_2406_07582.monomial_mul_sum_addendumYHat_eq_addendumExchangePoly`,
  `Papers.arxiv_2406_07582.addendumXTupleMutationAux`,
  `Papers.arxiv_2406_07582.addendumXTupleMutationAux_neg_one`,
  `Papers.arxiv_2406_07582.addendumXTupleMutation`,
  `Papers.arxiv_2406_07582.addendumYHat_mutate_same`,
  `Papers.arxiv_2406_07582.addendumYHat_mutate_of_ne`,
  `Papers.arxiv_2406_07582.AddendumSeed`
- `Papers.arxiv_2406_07582.ClusterAmbientField`,
  `Papers.arxiv_2406_07582.ambientConeHom`,
  `Papers.arxiv_2406_07582.ambientSemifieldHom`,
  `Papers.arxiv_2406_07582.ambientCluster`,
  `Papers.arxiv_2406_07582.AddendumSeed.mutate_mutate_initial`

## Source correspondence

- `24n2.tex`, lines 42–79 (replacing `(2.5)` and `(2.6)` of `[Nak15]`):
  `addendumYTupleMutationAux`, `addendumYTupleMutation`, `AddendumYSeed`, `addendumYHat`,
  `addendumExchangePoly`, `addendumXTupleMutationAux`, `addendumXTupleMutation`, `AddendumSeed`,
  `ClusterAmbientField`, `AddendumSeed.mutate_mutate_initial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07582

open TauCeti

/-! ### 1. Extended $Y$-Seed Mutation (`24n2.tex` lines 44–59) -/

section AddendumYMutation
variable {K ℙ ℚ' : Type*} [DecidableEq K] [CoefficientSemifield ℙ] [CoefficientSemifield ℚ']
  (D : AddendumExchangeData K ℙ)

/-- Sign-indexed extended $Y$-tuple mutation in direction `k : K` (`24n2.tex`, lines 44–59). -/
noncomputable def addendumYTupleMutationAux (ε : ℤ) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    K → ℙ := fun i ↦ if i = k then (y k)⁻¹
  else y i * (y k ^ ((ε * B k i)⁺)) ^ D.d k * (addendumYDenom D y k ε) ^ (-B k i)
/-- Definitional unfolding of `addendumYTupleMutationAux`. -/
theorem addendumYTupleMutationAux_def (ε : ℤ) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    addendumYTupleMutationAux D ε y B k = fun i ↦ if i = k then (y k)⁻¹
      else y i * (y k ^ ((ε * B k i)⁺)) ^ D.d k * (addendumYDenom D y k ε) ^ (-B k i) := rfl
/-- At the mutated index `k`, `addendumYTupleMutationAux` inverts `y k`. -/
@[simp, grind =] theorem addendumYTupleMutationAux_apply_same (ε : ℤ) (y : K → ℙ)
    (B : Matrix K K ℤ) (k : K) : addendumYTupleMutationAux D ε y B k k = (y k)⁻¹ := by
  simp [addendumYTupleMutationAux_def]
/-- Off the mutated index `k`, evaluation formula for `addendumYTupleMutationAux`. -/
theorem addendumYTupleMutationAux_apply_of_ne (ε : ℤ) (y : K → ℙ) (B : Matrix K K ℤ) {k i : K}
    (hik : i ≠ k) : addendumYTupleMutationAux D ε y B k i =
      y i * (y k ^ ((ε * B k i)⁺)) ^ D.d k * (addendumYDenom D y k ε) ^ (-B k i) := by
  simp [addendumYTupleMutationAux_def, hik]

/-- Sign independence of extended $Y$-tuple mutation: `ε = -1` equals `ε = 1`. -/
@[simp, grind =] theorem addendumYTupleMutationAux_neg_one (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    addendumYTupleMutationAux D (-1) y B k = addendumYTupleMutationAux D 1 y B k := by
  funext i; obtain rfl | hik := eq_or_ne i k; · simp
  rw [addendumYTupleMutationAux_apply_of_ne D (-1) y B hik,
    addendumYTupleMutationAux_apply_of_ne D 1 y B hik, addendumYDenom_neg_one, mul_zpow,
    ← zpow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  simp only [neg_one_mul, one_mul, posPart_neg]
  have hsum : (B k i)⁻ + B k i = (B k i)⁺ := by have := posPart_sub_negPart (B k i); omega
  have hexp : (B k i)⁻ * (D.d k : ℤ) + -(D.d k : ℤ) * -B k i = (B k i)⁺ * (D.d k : ℤ) := by
    calc _ = ((B k i)⁻ + B k i) * (D.d k : ℤ) := by ring
      _ = _ := by rw [hsum]
  rw [← mul_assoc, mul_assoc (y i), ← zpow_add, hexp]

/-- Canonical sign-independent extended $Y$-tuple mutation in direction `k : K`. -/
noncomputable def addendumYTupleMutation (y : K → ℙ) (B : Matrix K K ℤ) (k : K) : K → ℙ :=
  addendumYTupleMutationAux D 1 y B k
/-- Definitional unfolding of `addendumYTupleMutation`. -/
theorem addendumYTupleMutation_def (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    addendumYTupleMutation D y B k = addendumYTupleMutationAux D 1 y B k := rfl
/-- Sign independence for any `ε ∈ {1, -1}` on `addendumYTupleMutationAux`. -/
theorem addendumYTupleMutationAux_eq_of_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (y : K → ℙ)
    (B : Matrix K K ℤ) (k : K) :
    addendumYTupleMutationAux D ε y B k = addendumYTupleMutation D y B k := by
  rcases hε with rfl | rfl; · rfl
  exact addendumYTupleMutationAux_neg_one D y B k
/-- At `k`, `addendumYTupleMutation` equals `(y k)⁻¹`. -/
@[simp, grind =] theorem addendumYTupleMutation_apply_same (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    addendumYTupleMutation D y B k k = (y k)⁻¹ := by simp [addendumYTupleMutation_def]
/-- Off `k`, evaluation formula for `addendumYTupleMutation`. -/
theorem addendumYTupleMutation_apply_of_ne (y : K → ℙ) (B : Matrix K K ℤ) {k i : K} (hik : i ≠ k) :
    addendumYTupleMutation D y B k i =
      y i * (y k ^ ((B k i)⁺)) ^ D.d k * (addendumYDenom D y k 1) ^ (-B k i) := by
  simp [addendumYTupleMutation_def, addendumYTupleMutationAux_apply_of_ne D 1 y B hik]

/-- When `D.d k = 1`, `addendumYTupleMutation` specializes to `TauCeti.yTupleMutation`. -/
theorem addendumYTupleMutation_eq_yTupleMutation (y : K → ℙ) (B : Matrix K K ℤ) {k : K}
    (hd : D.d k = 1) : addendumYTupleMutation D y B k = yTupleMutation y B k := by
  funext i; obtain rfl | hik := eq_or_ne i k; · simp
  rw [addendumYTupleMutation_apply_of_ne D y B hik, yTupleMutation_apply_of_ne y B hik,
    addendumYDenom_eq_one_add D y hd, hd, pow_one]

/-- `CoefficientSemifieldHom` equivariance of `addendumYTupleMutation`. -/
theorem map_addendumYTupleMutation (φ : CoefficientSemifieldHom ℙ ℚ') (y : K → ℙ)
    (B : Matrix K K ℤ) (k : K) :
    φ ∘ addendumYTupleMutation D y B k = addendumYTupleMutation (D.map φ) (φ ∘ y) B k := by
  funext i; obtain rfl | hik := eq_or_ne i k; · simp
  simp [Function.comp_apply, addendumYTupleMutation_apply_of_ne _ _ _ hik, map_mul, map_pow,
    map_zpow]

/-- Extended $Y$-tuple mutation is unconditionally involutive under `generalizedMatrixMutation`. -/
@[simp, grind =] theorem addendumYTupleMutation_addendumYTupleMutation (y : K → ℙ)
    (B : Matrix K K ℤ) (k : K) :
    addendumYTupleMutation D (addendumYTupleMutation D y B k)
      (generalizedMatrixMutation D.d B k) k = y := by
  funext i; obtain rfl | hik := eq_or_ne i k; · simp
  have hden : addendumYDenom D (addendumYTupleMutation D y B k) k 1 =
      y k ^ (-(D.d k : ℤ)) * addendumYDenom D y k 1 := by
    rw [addendumYDenom_of_inv D (addendumYTupleMutation_apply_same D y B k) 1,
      addendumYDenom_neg_one]
  rw [addendumYTupleMutation_apply_of_ne D _ _ hik, addendumYTupleMutation_apply_same,
    addendumYTupleMutation_apply_of_ne D y B hik, generalizedMatrixMutation_apply_row,
    posPart_neg, neg_neg, hden, mul_zpow, inv_zpow, ← zpow_natCast, ← zpow_natCast,
    inv_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_neg]
  have hzero : (B k i)⁺ - (B k i)⁻ - B k i = 0 := by have := posPart_sub_negPart (B k i); omega
  have hexp : (B k i)⁺ * (D.d k : ℤ) + -((B k i)⁻ * (D.d k : ℤ)) + -(D.d k : ℤ) * B k i = 0 := by
    calc _ = ((B k i)⁺ - (B k i)⁻ - B k i) * (D.d k : ℤ) := by ring
      _ = 0 := by rw [hzero, zero_mul]
  let a := y k ^ ((B k i)⁺ * (D.d k : ℤ)); let b := y k ^ (-((B k i)⁻ * (D.d k : ℤ)))
  let c := y k ^ (-(D.d k : ℤ) * B k i); let u := addendumYDenom D y k 1 ^ (-B k i)
  let v := addendumYDenom D y k 1 ^ B k i; change y i * a * u * b * (c * v) = y i
  have hcomm : y i * a * u * b * (c * v) = y i * (a * b * c) * (u * v) := by
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hcomm]; dsimp only [a, b, c, u, v]
  rw [← zpow_add, ← zpow_add, ← zpow_add, hexp, neg_add_cancel, zpow_zero, zpow_zero, mul_one,
    mul_one]
end AddendumYMutation

/-- Bundled extended $Y$-seed `(y, B)` on index type `K` over a coefficient semifield `ℙ`. -/
@[ext]
structure AddendumYSeed (K ℙ : Type*) where
  /-- The `K`-indexed tuple of semifield coefficients $y_i \in \mathbb{P}$. -/
  y : K → ℙ
  /-- The `K × K` integer exchange matrix $B$. -/
  B : Matrix K K ℤ

namespace AddendumYSeed
section Mutation
variable {K ℙ : Type*} [DecidableEq K] [CoefficientSemifield ℙ]
  (s : AddendumYSeed K ℙ) (D : AddendumExchangeData K ℙ)
/-- Mutate an extended $Y$-seed `s = (y, B)` in direction `k` with respect to `D`. -/
noncomputable def mutate (k : K) : AddendumYSeed K ℙ :=
  ⟨addendumYTupleMutation D s.y s.B k, generalizedMatrixMutation D.d s.B k⟩
/-- Definitional unfolding of `AddendumYSeed.mutate`. -/
theorem mutate_def (k : K) :
    s.mutate D k = ⟨addendumYTupleMutation D s.y s.B k, generalizedMatrixMutation D.d s.B k⟩ := rfl
/-- Coefficient tuple of `s.mutate D k`. -/
@[simp, grind =] theorem mutate_y (k : K) : (s.mutate D k).y = addendumYTupleMutation D s.y s.B k :=
  rfl
/-- Exchange matrix of `s.mutate D k`. -/
@[simp, grind =] theorem mutate_B (k : K) :
    (s.mutate D k).B = generalizedMatrixMutation D.d s.B k := rfl
/-- Mutating an extended $Y$-seed twice in the same direction `k` recovers `s` unconditionally. -/
@[simp, grind =] theorem mutate_mutate (k : K) : (s.mutate D k).mutate D k = s :=
  AddendumYSeed.ext (addendumYTupleMutation_addendumYTupleMutation D s.y s.B k)
    (generalizedMatrixMutation_generalizedMatrixMutation D.d s.B k)
/-- Mutate an extended $Y$-seed `s` left-to-right along a finite word `w : List K`. -/
noncomputable def mutateWord (w : List K) : AddendumYSeed K ℙ :=
  w.foldl (fun s' k ↦ s'.mutate D k) s
/-- Definitional unfolding of `AddendumYSeed.mutateWord`. -/
theorem mutateWord_def (w : List K) : s.mutateWord D w = w.foldl (fun s' k ↦ s'.mutate D k) s := rfl
/-- Empty-word mutation leaves `s` unchanged. -/
@[simp, grind =] theorem mutateWord_nil : s.mutateWord D [] = s := rfl
/-- Left-cons decomposition of `AddendumYSeed.mutateWord`. -/
@[simp, grind =] theorem mutateWord_cons (k : K) (w : List K) :
    s.mutateWord D (k :: w) = (s.mutate D k).mutateWord D w := rfl
/-- Singleton-word mutation agrees with `AddendumYSeed.mutate`. -/
@[simp, grind =] theorem mutateWord_singleton (k : K) : s.mutateWord D [k] = s.mutate D k := rfl
/-- Word concatenation law for `AddendumYSeed.mutateWord`. -/
@[simp, grind =] theorem mutateWord_append (w₁ w₂ : List K) :
    s.mutateWord D (w₁ ++ w₂) = (s.mutateWord D w₁).mutateWord D w₂ := List.foldl_append
/-- Appending a single step `k` on the right mutates by `k`. -/
theorem mutateWord_append_singleton (w : List K) (k : K) :
    s.mutateWord D (w ++ [k]) = (s.mutateWord D w).mutate D k := by
  rw [mutateWord_append, mutateWord_singleton]
/-- The exchange matrix of `s.mutateWord D w` depends only on `D.d` and `s.B`. -/
@[simp, grind =] theorem mutateWord_B (w : List K) :
    (s.mutateWord D w).B = w.foldl (generalizedMatrixMutation D.d) s.B := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    rw [mutateWord_append_singleton, mutate_B, ih, List.foldl_append]; rfl
end Mutation

section Map
variable {K ℙ ℚ' : Type*} [CoefficientSemifield ℙ] [CoefficientSemifield ℚ']
  (φ : CoefficientSemifieldHom ℙ ℚ') (s : AddendumYSeed K ℙ)
/-- Push an `AddendumYSeed` forward along a `CoefficientSemifieldHom ℙ ℚ'`. -/
def map : AddendumYSeed K ℚ' := ⟨φ ∘ s.y, s.B⟩
/-- Definitional unfolding of `AddendumYSeed.map`. -/
theorem map_def : s.map φ = ⟨φ ∘ s.y, s.B⟩ := rfl
/-- Coefficient tuple of `s.map φ`. -/
@[simp, grind =] theorem map_y : (s.map φ).y = φ ∘ s.y := rfl
/-- Exchange matrix of `s.map φ`. -/
@[simp, grind =] theorem map_B : (s.map φ).B = s.B := rfl
/-- Mutation of `AddendumYSeed` commutes with `CoefficientSemifieldHom`. -/
@[simp, grind =] theorem map_mutate [DecidableEq K] (D : AddendumExchangeData K ℙ) (k : K) :
    (s.mutate D k).map φ = (s.map φ).mutate (D.map φ) k :=
  AddendumYSeed.ext (map_addendumYTupleMutation D φ s.y s.B k) rfl
/-- Iterated word mutation of `AddendumYSeed` commutes with `CoefficientSemifieldHom`. -/
@[simp, grind =] theorem map_mutateWord [DecidableEq K] (D : AddendumExchangeData K ℙ)
    (w : List K) : (s.mutateWord D w).map φ = (s.map φ).mutateWord (D.map φ) w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => rw [mutateWord_cons, mutateWord_cons, ← map_mutate, ih]
end Map
end AddendumYSeed

/-! ### 2. Extended Cluster-Variable Mutation (`24n2.tex` lines 61–79) and Ambient Field -/

section AddendumYHatBase
variable {K ℙ F : Type*} [Fintype K] [CoefficientSemifield ℙ] [Field F]

/-- Auxiliary variable $\hat y_k = \iota_{\mathbb{P}}(y_k) \prod_{j \in K} x_j^{B_{j, k}} \in F$. -/
def addendumYHat (ιP : ℙ →* Fˣ) (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) : F :=
  (ιP (y k) : F) * ∏ j : K, x j ^ (B j k)
/-- Definitional unfolding of `addendumYHat`. -/
theorem addendumYHat_def (ιP : ℙ →* Fˣ) (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    addendumYHat ιP x y B k = (ιP (y k) : F) * ∏ j : K, x j ^ (B j k) := rfl
/-- When all `x j ≠ 0`, `addendumYHat ιP x y B k` is nonzero. -/
theorem addendumYHat_ne_zero (ιP : ℙ →* Fˣ) {x : K → F} (hx : ∀ j, x j ≠ 0) (y : K → ℙ)
    (B : Matrix K K ℤ) (k : K) : addendumYHat ιP x y B k ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hx j))
end AddendumYHatBase

section AddendumExchangePoly
variable {K ℙ F : Type*} [Fintype K] [CoefficientSemifield ℙ] [Field F]
  (D : AddendumExchangeData K ℙ) (ι : MonoidAlgebra ℕ ℙ →+* F) (ιP : ℙ →* Fˣ)

/-- Homogeneous exchange polynomial
$\sum_{s=0}^{d_k} \iota(z_{k, s}) \iota_{\mathbb{P}}(y_k)^s M_-^{d_k - s} M_+^s \in F$. -/
def addendumExchangePoly (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) : F :=
  ∑ s : Fin (D.d k + 1), ι (D.z k s) * (ιP (y k) : F) ^ s.1 *
    clusterNegMonomial x B k ^ (D.d k - s.1) * clusterPosMonomial x B k ^ s.1
/-- Definitional unfolding of `addendumExchangePoly`. -/
theorem addendumExchangePoly_def (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    addendumExchangePoly D ι ιP x y B k = ∑ s : Fin (D.d k + 1),
      ι (D.z k s) * (ιP (y k) : F) ^ s.1 *
        clusterNegMonomial x B k ^ (D.d k - s.1) * clusterPosMonomial x B k ^ s.1 := rfl

/-- Polynomial-numerator identity clearing negative powers when `∀ j, x j ≠ 0`. -/
theorem monomial_mul_sum_addendumYHat_eq_addendumExchangePoly {x : K → F} (hx : ∀ j, x j ≠ 0)
    (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    (∏ j : K, x j ^ ((-B j k)⁺).toNat) ^ D.d k *
        (∑ s : Fin (D.d k + 1), ι (D.z k s) * (addendumYHat ιP x y B k) ^ (s.1 : ℤ)) =
      addendumExchangePoly D ι ιP x y B k := by
  have hneg : (∏ j : K, x j ^ ((-B j k)⁺).toNat) = clusterNegMonomial x B k := by
    simp [clusterNegMonomial_def]
  have hmul : clusterNegMonomial x B k * addendumYHat ιP x y B k =
      (ιP (y k) : F) * clusterPosMonomial x B k := by
    rw [clusterNegMonomial_def, addendumYHat_def, clusterPosMonomial_def, mul_left_comm,
      ← Finset.prod_mul_distrib]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx j)]; congr 1
    have hp := posPart_nonneg (B j k); have hn := negPart_nonneg (B j k)
    have := posPart_sub_negPart (B j k); rw [Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hn]; omega
  rw [hneg, addendumExchangePoly_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : s.1 ≤ D.d k := Nat.le_of_lt_succ s.2
  have hsplit : clusterNegMonomial x B k ^ D.d k =
      clusterNegMonomial x B k ^ (D.d k - s.1) * clusterNegMonomial x B k ^ s.1 := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [hsplit, zpow_natCast]
  calc _ = ι (D.z k s) * clusterNegMonomial x B k ^ (D.d k - s.1) *
          (clusterNegMonomial x B k * addendumYHat ιP x y B k) ^ s.1 := by rw [mul_pow]; ring
    _ = _ := by rw [hmul, mul_pow]; ring
end AddendumExchangePoly

section AddendumXMutation
variable {K ℙ F : Type*} [Fintype K] [DecidableEq K] [CoefficientSemifield ℙ] [Field F]
  (D : AddendumExchangeData K ℙ) (ι : MonoidAlgebra ℕ ℙ →+* F) (ιP : ℙ →* Fˣ)

/-- Sign-indexed extended cluster-variable tuple mutation (`24n2.tex`, lines 61–79). -/
noncomputable def addendumXTupleMutationAux (ε : ℤ) (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ)
    (k : K) : K → F := fun i ↦
  if i = k then (x k)⁻¹ * (∏ j : K, x j ^ ((-ε * B j k)⁺).toNat) ^ D.d k *
    ((∑ s : Fin (D.d k + 1), ι (D.z k s) * (addendumYHat ιP x y B k) ^ (ε * (s.1 : ℤ))) /
      (ιP (addendumYDenom D y k ε) : F)) else x i
/-- Definitional unfolding of `addendumXTupleMutationAux`. -/
theorem addendumXTupleMutationAux_def (ε : ℤ) (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    addendumXTupleMutationAux D ι ιP ε x y B k = fun i ↦
      if i = k then (x k)⁻¹ * (∏ j : K, x j ^ ((-ε * B j k)⁺).toNat) ^ D.d k *
        ((∑ s : Fin (D.d k + 1), ι (D.z k s) * (addendumYHat ιP x y B k) ^ (ε * (s.1 : ℤ))) /
          (ιP (addendumYDenom D y k ε) : F)) else x i := rfl
/-- At `k`, evaluation formula for `addendumXTupleMutationAux`. -/
@[simp, grind =] theorem addendumXTupleMutationAux_apply_same (ε : ℤ) (x : K → F) (y : K → ℙ)
    (B : Matrix K K ℤ) (k : K) : addendumXTupleMutationAux D ι ιP ε x y B k k =
      (x k)⁻¹ * (∏ j : K, x j ^ ((-ε * B j k)⁺).toNat) ^ D.d k *
        ((∑ s : Fin (D.d k + 1), ι (D.z k s) * (addendumYHat ιP x y B k) ^ (ε * (s.1 : ℤ))) /
          (ιP (addendumYDenom D y k ε) : F)) := by simp [addendumXTupleMutationAux_def]
/-- Off `k`, `addendumXTupleMutationAux` leaves `x i` unchanged. -/
theorem addendumXTupleMutationAux_apply_of_ne (ε : ℤ) (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ)
    {k i : K} (hik : i ≠ k) : addendumXTupleMutationAux D ι ιP ε x y B k i = x i := by
  simp [addendumXTupleMutationAux_def, hik]

/-- Sign independence of extended cluster-variable mutation when `∀ j, x j ≠ 0`. -/
theorem addendumXTupleMutationAux_neg_one {x : K → F} (hx : ∀ j, x j ≠ 0) (y : K → ℙ)
    (B : Matrix K K ℤ) (k : K) :
    addendumXTupleMutationAux D ι ιP (-1) x y B k = addendumXTupleMutationAux D ι ιP 1 x y B k := by
  funext i; obtain rfl | hik := eq_or_ne i k
  · rw [addendumXTupleMutationAux_apply_same, addendumXTupleMutationAux_apply_same]
    simp only [neg_neg, one_mul, neg_one_mul]
    have hyHat_ne : addendumYHat ιP x y B i ≠ 0 := addendumYHat_ne_zero ιP hx y B i
    have hsum_rev :
        (∑ s : Fin (D.d i + 1), ι (D.z i s) * addendumYHat ιP x y B i ^ (-(s.1 : ℤ))) =
          addendumYHat ιP x y B i ^ (-(D.d i : ℤ)) *
            ∑ s : Fin (D.d i + 1), ι (D.z i s) * addendumYHat ιP x y B i ^ (s.1 : ℤ) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : s.1 ≤ D.d i := Nat.le_of_lt_succ s.2
      have hrev : -(s.rev.1 : ℤ) = -(D.d i : ℤ) + (s.1 : ℤ) := by simp only [Fin.val_rev]; omega
      rw [Fin.revPerm_apply, D.z_rev, hrev, zpow_add₀ hyHat_ne, mul_left_comm]
    have hden : (ιP (addendumYDenom D y i (-1)) : F) =
        (ιP (y i) : F) ^ (-(D.d i : ℤ)) * (ιP (addendumYDenom D y i 1) : F) := by
      rw [addendumYDenom_neg_one, map_mul, Units.val_mul, map_zpow, Units.val_zpow_eq_zpow_val]
    have hmon : (∏ j : K, x j ^ (B j i)⁺.toNat) ^ D.d i *
        (addendumYHat ιP x y B i ^ (-(D.d i : ℤ)) / (ιP (y i) : F) ^ (-(D.d i : ℤ))) =
          (∏ j : K, x j ^ ((-B j i)⁺).toNat) ^ D.d i := by
      have hquot : addendumYHat ιP x y B i / (ιP (y i) : F) = ∏ j : K, x j ^ B j i :=
        mul_div_cancel_left₀ _ (Units.ne_zero _)
      rw [← div_zpow, hquot, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]; congr 1
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← zpow_neg, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx j)]; congr 1
      rw [posPart_neg, Int.toNat_of_nonneg (posPart_nonneg _),
        Int.toNat_of_nonneg (negPart_nonneg _)]
      have := posPart_sub_negPart (B j i); omega
    rw [hsum_rev, hden, ← div_mul_div_comm, ← mul_assoc ((x i)⁻¹ * _), mul_assoc (x i)⁻¹, hmon]
  · rw [addendumXTupleMutationAux_apply_of_ne D ι ιP (-1) x y B hik,
      addendumXTupleMutationAux_apply_of_ne D ι ιP 1 x y B hik]

/-- Canonical sign-independent extended cluster-variable tuple mutation in direction `k : K`. -/
noncomputable def addendumXTupleMutation (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    K → F := addendumXTupleMutationAux D ι ιP 1 x y B k
/-- Definitional unfolding of `addendumXTupleMutation`. -/
theorem addendumXTupleMutation_def (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    addendumXTupleMutation D ι ιP x y B k = addendumXTupleMutationAux D ι ιP 1 x y B k := rfl
/-- Sign independence for any `ε ∈ {1, -1}` when `∀ j, x j ≠ 0`. -/
theorem addendumXTupleMutationAux_eq_of_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {x : K → F} (hx : ∀ j, x j ≠ 0) (y : K → ℙ) (B : Matrix K K ℤ) (k : K) :
    addendumXTupleMutationAux D ι ιP ε x y B k = addendumXTupleMutation D ι ιP x y B k := by
  rcases hε with rfl | rfl; · rfl
  exact addendumXTupleMutationAux_neg_one D ι ιP hx y B k
/-- At `k`, evaluation formula for `addendumXTupleMutation`. -/
@[simp, grind =] theorem addendumXTupleMutation_apply_same (x : K → F) (y : K → ℙ)
    (B : Matrix K K ℤ) (k : K) : addendumXTupleMutation D ι ιP x y B k k =
      (x k)⁻¹ * (∏ j : K, x j ^ ((-B j k)⁺).toNat) ^ D.d k *
        ((∑ s : Fin (D.d k + 1), ι (D.z k s) * (addendumYHat ιP x y B k) ^ (s.1 : ℤ)) /
          (ιP (addendumYDenom D y k 1) : F)) := by simp [addendumXTupleMutation_def]
/-- Off `k`, `addendumXTupleMutation` leaves `x i` unchanged. -/
theorem addendumXTupleMutation_apply_of_ne (x : K → F) (y : K → ℙ) (B : Matrix K K ℤ) {k i : K}
    (hik : i ≠ k) : addendumXTupleMutation D ι ιP x y B k i = x i := by
  simp [addendumXTupleMutation_def, addendumXTupleMutationAux_apply_of_ne D ι ιP 1 x y B hik]

/-- Polynomial-numerator form of `addendumXTupleMutation` at `k` when `∀ j, x j ≠ 0`. -/
theorem addendumXTupleMutation_apply_same_eq_div {x : K → F} (hx : ∀ j, x j ≠ 0)
    (y : K → ℙ) (B : Matrix K K ℤ) (k : K) : addendumXTupleMutation D ι ιP x y B k k =
      (x k)⁻¹ * (addendumExchangePoly D ι ιP x y B k / (ιP (addendumYDenom D y k 1) : F)) := by
  rw [addendumXTupleMutation_apply_same, mul_assoc, ← mul_div_assoc,
    monomial_mul_sum_addendumYHat_eq_addendumExchangePoly D ι ιP hx y B k]

/-- When `∀ j, x j ≠ 0` and `addendumExchangePoly ≠ 0`, every mutated coordinate is nonzero. -/
theorem addendumXTupleMutation_ne_zero {x : K → F} (hx : ∀ j, x j ≠ 0) {y : K → ℙ}
    {B : Matrix K K ℤ} {k : K} (hE : addendumExchangePoly D ι ιP x y B k ≠ 0) (j : K) :
    addendumXTupleMutation D ι ιP x y B k j ≠ 0 := by
  obtain rfl | hjk := eq_or_ne j k
  · rw [addendumXTupleMutation_apply_same_eq_div D ι ιP hx y B j]
    exact mul_ne_zero (inv_ne_zero (hx j)) (div_ne_zero hE (Units.ne_zero _))
  · rw [addendumXTupleMutation_apply_of_ne D ι ιP x y B hjk]; exact hx j

/-- At the mutated index `k` with `B k k = 0`, `addendumYHat` inverts: `yHat'_k = (yHat_k)⁻¹`. -/
theorem addendumYHat_mutate_same (x : K → F) (y : K → ℙ) {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) : addendumYHat ιP (addendumXTupleMutation D ι ιP x y B k)
      (addendumYTupleMutation D y B k) (generalizedMatrixMutation D.d B k) k =
      (addendumYHat ιP x y B k)⁻¹ := by
  rw [addendumYHat_def, addendumYHat_def, addendumYTupleMutation_apply_same, map_inv,
    Units.val_inv_eq_inv_val, mul_inv, ← Finset.prod_inv_distrib]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [generalizedMatrixMutation_apply_col]
  obtain rfl | hjk := eq_or_ne j k
  · rw [hB, neg_zero, zpow_zero, zpow_zero, inv_one]
  · rw [addendumXTupleMutation_apply_of_ne D ι ιP x y B hjk, zpow_neg]

/-- Off `k`, `addendumYHat` mutates by the $Y$-seed recurrence with $\tilde z_{k, s}$ replaced by
$\iota(z_{k, s})$ (`[Nak15, Prop. 2.7]`). -/
theorem addendumYHat_mutate_of_ne {x : K → F} (hx : ∀ j, x j ≠ 0) (y : K → ℙ) {B : Matrix K K ℤ}
    {k i : K} (hB : B k k = 0) (hE : addendumExchangePoly D ι ιP x y B k ≠ 0) (hik : i ≠ k) :
    addendumYHat ιP (addendumXTupleMutation D ι ιP x y B k)
      (addendumYTupleMutation D y B k) (generalizedMatrixMutation D.d B k) i =
      addendumYHat ιP x y B i * (addendumYHat ιP x y B k ^ ((B k i)⁺).toNat) ^ D.d k *
        (∑ s : Fin (D.d k + 1), ι (D.z k s) * (addendumYHat ιP x y B k) ^ s.1) ^ (-B k i) := by
  let S_sum : F := ∑ s : Fin (D.d k + 1), ι (D.z k s) * (addendumYHat ιP x y B k) ^ s.1
  have hS_eq : (∏ j : K, x j ^ ((-B j k)⁺).toNat) ^ D.d k * S_sum =
      addendumExchangePoly D ι ιP x y B k := by
    simpa only [S_sum, zpow_natCast] using
      monomial_mul_sum_addendumYHat_eq_addendumExchangePoly D ι ιP hx y B k
  have hS_ne : S_sum ≠ 0 := fun h0 ↦ hE (by rw [← hS_eq, h0, mul_zero])
  apply mul_right_cancel₀ (zpow_ne_zero (B k i) hS_ne)
  have hS_cancel : S_sum ^ (-B k i) * S_sum ^ (B k i) = 1 := by
    rw [← zpow_add₀ hS_ne, neg_add_cancel, zpow_zero]
  have hy' : (ιP (addendumYTupleMutation D y B k i) : F) = (ιP (y i) : F) *
      ((ιP (y k) : F) ^ ((B k i)⁺).toNat) ^ D.d k *
      (ιP (addendumYDenom D y k 1) : F) ^ (-B k i) := by
    have hp : (ιP (y k) : F) ^ (B k i)⁺ = (ιP (y k) : F) ^ (B k i)⁺.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (posPart_nonneg _)]
    rw [addendumYTupleMutation_apply_of_ne D y B hik, map_mul, map_mul, Units.val_mul,
      Units.val_mul, map_pow, Units.val_pow_eq_pow_val, map_zpow, Units.val_zpow_eq_zpow_val,
      map_zpow, Units.val_zpow_eq_zpow_val, hp]
  have hprod_split : (∏ j : K, addendumXTupleMutation D ι ιP x y B k j ^
      generalizedMatrixMutation D.d B k j i) = addendumXTupleMutation D ι ιP x y B k k ^ (-B k i) *
        ∏ j ∈ Finset.univ.erase k, x j ^ (generalizedMatrixMutation D.d B k j i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      generalizedMatrixMutation_apply_row]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [addendumXTupleMutation_apply_of_ne D ι ιP x y B (Finset.ne_of_mem_erase hj)]
  have hx'k_clear : (ιP (addendumYDenom D y k 1) : F) ^ (-B k i) *
      addendumXTupleMutation D ι ιP x y B k k ^ (-B k i) * S_sum ^ (B k i) =
      x k ^ (B k i) * ∏ j : K, x j ^ ((-B j k)⁺ * (-B k i) * (D.d k : ℤ)) := by
    have hmul : (ιP (addendumYDenom D y k 1) : F) * addendumXTupleMutation D ι ιP x y B k k =
        (x k)⁻¹ * (∏ j : K, x j ^ ((-B j k)⁺).toNat) ^ D.d k * S_sum := by
      have hsame : addendumXTupleMutation D ι ιP x y B k k =
          ((x k)⁻¹ * (∏ j : K, x j ^ ((-B j k)⁺).toNat) ^ D.d k) *
            (S_sum / (ιP (addendumYDenom D y k 1) : F)) := by
        rw [addendumXTupleMutation_apply_same]; simp only [zpow_natCast]; rfl
      rw [hsame, mul_left_comm, mul_div_cancel₀ _ (Units.ne_zero _)]
    rw [← mul_zpow, hmul, mul_zpow, mul_zpow, mul_assoc _ (S_sum ^ (-B k i)), hS_cancel, mul_one,
      inv_zpow, ← zpow_neg, neg_neg, ← zpow_natCast, ← zpow_mul, ← Finset.prod_zpow]; congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg (posPart_nonneg _)]; congr 1; ring
  have hprod_combine : x k ^ B k i * (∏ j : K, x j ^ ((-B j k)⁺ * (-B k i) * (D.d k : ℤ))) *
      (∏ j ∈ Finset.univ.erase k, x j ^ generalizedMatrixMutation D.d B k j i) =
      (∏ j : K, x j ^ B j i) * (∏ j : K, x j ^ (B j k)) ^ ((B k i)⁺.toNat * D.d k) := by
    have herase : x k ^ B k i *
        (∏ j ∈ Finset.univ.erase k, x j ^ generalizedMatrixMutation D.d B k j i) =
        ∏ j : K, x j ^ (B j i + (D.d k : ℤ) * ((B j k)⁺ * (B k i)⁺ - (B j k)⁻ * (B k i)⁻)) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ x j ^ (B j i + (D.d k : ℤ) * ((B j k)⁺ * (B k i)⁺ - (B j k)⁻ * (B k i)⁻)))
        (Finset.mem_univ k)]; congr 1; · simp [hB]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [generalizedMatrixMutation_apply_of_ne D.d B (Finset.ne_of_mem_erase hj) hik]
    rw [mul_right_comm, herase, ← Finset.prod_mul_distrib, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← zpow_add₀ (hx j), ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hx j)]; congr 1
    rw [posPart_neg, Nat.cast_mul, Int.toNat_of_nonneg (posPart_nonneg _)]
    have hj_sub := posPart_sub_negPart (B j k)
    have hsum : (B k i)⁻ + B k i = (B k i)⁺ := by have := posPart_sub_negPart (B k i); omega
    calc _ = B j i + ((B j k)⁺ * (B k i)⁺ - (B j k)⁻ * ((B k i)⁻ + B k i)) * (D.d k : ℤ) := by ring
      _ = B j i + ((B j k)⁺ - (B j k)⁻) * ((B k i)⁺ * (D.d k : ℤ)) := by rw [hsum]; ring
      _ = B j i + B j k * ((B k i)⁺ * (D.d k : ℤ)) := by rw [hj_sub]
  change ((ιP (addendumYTupleMutation D y B k i) : F) *
      ∏ j : K, addendumXTupleMutation D ι ιP x y B k j ^ generalizedMatrixMutation D.d B k j i) *
      S_sum ^ B k i = (addendumYHat ιP x y B i * (addendumYHat ιP x y B k ^ ((B k i)⁺).toNat) ^
        D.d k * S_sum ^ (-B k i)) * S_sum ^ B k i
  rw [mul_assoc (addendumYHat ιP x y B i * _), hS_cancel, mul_one, hy', hprod_split]
  let P_rem : F := ∏ j ∈ Finset.univ.erase k, x j ^ generalizedMatrixMutation D.d B k j i
  change ((ιP (y i) : F) * ((ιP (y k) : F) ^ ((B k i)⁺).toNat) ^ D.d k *
      (ιP (addendumYDenom D y k 1) : F) ^ (-B k i) *
      (addendumXTupleMutation D ι ιP x y B k k ^ (-B k i) * P_rem)) * S_sum ^ B k i = _
  calc _ = (ιP (y i) : F) * ((ιP (y k) : F) ^ ((B k i)⁺).toNat) ^ D.d k *
          (((ιP (addendumYDenom D y k 1) : F) ^ (-B k i) *
            addendumXTupleMutation D ι ιP x y B k k ^ (-B k i) * S_sum ^ B k i) * P_rem) := by ring
    _ = _ := by
        rw [hx'k_clear, hprod_combine]; simp only [addendumYHat_def, mul_pow, ← pow_mul]; ring

private theorem addendumExchangePoly_mutate_same (x : K → F) (y : K → ℙ) {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) : addendumExchangePoly D ι ιP (addendumXTupleMutation D ι ιP x y B k)
      (addendumYTupleMutation D y B k) (generalizedMatrixMutation D.d B k) k =
      ((ιP (y k) : F) ^ D.d k)⁻¹ * addendumExchangePoly D ι ιP x y B k := by
  have hB' : generalizedMatrixMutation D.d B k k k = 0 := by simp [hB]
  have hx_ne : ∀ i, i ≠ k → addendumXTupleMutation D ι ιP x y B k i = x i :=
    fun i hi ↦ addendumXTupleMutation_apply_of_ne D ι ιP x y B hi
  have hpos : clusterPosMonomial (addendumXTupleMutation D ι ιP x y B k)
      (generalizedMatrixMutation D.d B k) k = clusterNegMonomial x B k := by
    rw [clusterPosMonomial_congr_of_diag_eq_zero hB' hx_ne,
      clusterPosMonomial_generalizedMatrixMutation_same]
  have hneg : clusterNegMonomial (addendumXTupleMutation D ι ιP x y B k)
      (generalizedMatrixMutation D.d B k) k = clusterPosMonomial x B k := by
    rw [clusterNegMonomial_congr_of_diag_eq_zero hB' hx_ne,
      clusterNegMonomial_generalizedMatrixMutation_same]
  rw [addendumExchangePoly_def, addendumExchangePoly_def, hpos, hneg,
    addendumYTupleMutation_apply_same, map_inv, Units.val_inv_eq_inv_val, Finset.mul_sum,
    ← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : s.1 ≤ D.d k := Nat.le_of_lt_succ s.2
  have hrev1 : s.rev.1 = D.d k - s.1 := by simp only [Fin.val_rev]; omega
  have hrev2 : D.d k - s.rev.1 = s.1 := by simp only [Fin.val_rev]; omega
  rw [Fin.revPerm_apply, D.z_rev, hrev2, hrev1]
  have hd : (ιP (y k) : F) ^ D.d k = (ιP (y k) : F) ^ (D.d k - s.1) * (ιP (y k) : F) ^ s.1 := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have hy_split : ((ιP (y k) : F)⁻¹) ^ (D.d k - s.1) =
      ((ιP (y k) : F) ^ D.d k)⁻¹ * (ιP (y k) : F) ^ s.1 := by
    rw [inv_pow, hd, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero s.1 (Units.ne_zero _)),
      mul_one]
  rw [hy_split]; ring

/-- Involutivity of `addendumXTupleMutation` when `B k k = 0`, `∀ j, x j ≠ 0`, and
`addendumExchangePoly D ι ιP x y B k ≠ 0`. -/
theorem addendumXTupleMutation_addendumXTupleMutation {x : K → F} (hx : ∀ j, x j ≠ 0) (y : K → ℙ)
    {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) (hE : addendumExchangePoly D ι ιP x y B k ≠ 0) :
    addendumXTupleMutation D ι ιP (addendumXTupleMutation D ι ιP x y B k)
      (addendumYTupleMutation D y B k) (generalizedMatrixMutation D.d B k) k = x := by
  funext i; obtain rfl | hik := eq_or_ne i k
  · have hx' : ∀ j, addendumXTupleMutation D ι ιP x y B i j ≠ 0 :=
      addendumXTupleMutation_ne_zero D ι ιP hx hE
    have hden' : (ιP (addendumYDenom D (addendumYTupleMutation D y B i) i 1) : F) =
        ((ιP (y i) : F) ^ D.d i)⁻¹ * (ιP (addendumYDenom D y i 1) : F) := by
      rw [addendumYDenom_of_inv D (addendumYTupleMutation_apply_same D y B i) 1,
        addendumYDenom_neg_one, map_mul, Units.val_mul, map_zpow, Units.val_zpow_eq_zpow_val,
        zpow_neg, zpow_natCast]
    have hinv_ne : ((ιP (y i) : F) ^ D.d i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Units.ne_zero _))
    have hmul_same : x i * addendumXTupleMutation D ι ιP x y B i i =
        addendumExchangePoly D ι ιP x y B i / (ιP (addendumYDenom D y i 1) : F) := by
      rw [addendumXTupleMutation_apply_same_eq_div D ι ιP hx y B i, mul_inv_cancel_left₀ (hx i)]
    rw [addendumXTupleMutation_apply_same_eq_div D ι ιP hx' _ _ i,
      addendumExchangePoly_mutate_same D ι ιP x y hB, hden', mul_div_mul_left _ _ hinv_ne,
      ← hmul_same, mul_comm (x i), inv_mul_cancel_left₀ (hx' i)]
  · rw [addendumXTupleMutation_apply_of_ne D ι ιP _ _ _ hik,
      addendumXTupleMutation_apply_of_ne D ι ιP x y B hik]
end AddendumXMutation

/-! ### 3. Bundled Extended Seeds `AddendumSeed` and Canonical `ClusterAmbientField` -/

/-- Full labeled extended generalized cluster seed `(x, y, B)` on index type `K`. -/
@[ext]
structure AddendumSeed (K ℙ F : Type*) where
  /-- The `K`-indexed tuple of cluster variables $x_i \in F$. -/
  x : K → F
  /-- The `K`-indexed tuple of semifield coefficients $y_i \in \mathbb{P}$. -/
  y : K → ℙ
  /-- The `K × K` integer exchange matrix $B$. -/
  B : Matrix K K ℤ

namespace AddendumSeed
section Mutation
variable {K ℙ F : Type*} [Fintype K] [DecidableEq K] [CoefficientSemifield ℙ] [Field F]
  (s : AddendumSeed K ℙ F) (D : AddendumExchangeData K ℙ)
  (ι : MonoidAlgebra ℕ ℙ →+* F) (ιP : ℙ →* Fˣ)
/-- Mutate an extended seed `s = (x, y, B)` in direction `k : K`. -/
noncomputable def mutate (k : K) : AddendumSeed K ℙ F :=
  ⟨addendumXTupleMutation D ι ιP s.x s.y s.B k, addendumYTupleMutation D s.y s.B k,
    generalizedMatrixMutation D.d s.B k⟩
/-- Definitional unfolding of `AddendumSeed.mutate`. -/
theorem mutate_def (k : K) : s.mutate D ι ιP k = ⟨addendumXTupleMutation D ι ιP s.x s.y s.B k,
    addendumYTupleMutation D s.y s.B k, generalizedMatrixMutation D.d s.B k⟩ := rfl
/-- Cluster variables of `s.mutate D ι ιP k`. -/
@[simp, grind =] theorem mutate_x (k : K) :
    (s.mutate D ι ιP k).x = addendumXTupleMutation D ι ιP s.x s.y s.B k := rfl
/-- Coefficient tuple of `s.mutate D ι ιP k`. -/
@[simp, grind =] theorem mutate_y (k : K) :
    (s.mutate D ι ιP k).y = addendumYTupleMutation D s.y s.B k := rfl
/-- Exchange matrix of `s.mutate D ι ιP k`. -/
@[simp, grind =] theorem mutate_B (k : K) :
    (s.mutate D ι ιP k).B = generalizedMatrixMutation D.d s.B k := rfl
/-- Mutate an extended seed `s` left-to-right along a finite word `w : List K`. -/
noncomputable def mutateWord (w : List K) : AddendumSeed K ℙ F :=
  w.foldl (fun s' k ↦ s'.mutate D ι ιP k) s
/-- Definitional unfolding of `AddendumSeed.mutateWord`. -/
theorem mutateWord_def (w : List K) :
    s.mutateWord D ι ιP w = w.foldl (fun s' k ↦ s'.mutate D ι ιP k) s := rfl
/-- Empty-word mutation leaves `s` unchanged. -/
@[simp, grind =] theorem mutateWord_nil : s.mutateWord D ι ιP [] = s := rfl
/-- Left-cons decomposition of `AddendumSeed.mutateWord`. -/
@[simp, grind =] theorem mutateWord_cons (k : K) (w : List K) :
    s.mutateWord D ι ιP (k :: w) = (s.mutate D ι ιP k).mutateWord D ι ιP w := rfl
/-- Singleton-word mutation agrees with `AddendumSeed.mutate`. -/
@[simp, grind =] theorem mutateWord_singleton (k : K) :
    s.mutateWord D ι ιP [k] = s.mutate D ι ιP k := rfl
/-- Word concatenation law for `AddendumSeed.mutateWord`. -/
@[simp, grind =] theorem mutateWord_append (w₁ w₂ : List K) :
    s.mutateWord D ι ιP (w₁ ++ w₂) = (s.mutateWord D ι ιP w₁).mutateWord D ι ιP w₂ :=
  List.foldl_append
/-- Appending a single step `k` on the right mutates by `k`. -/
theorem mutateWord_append_singleton (w : List K) (k : K) :
    s.mutateWord D ι ιP (w ++ [k]) = (s.mutateWord D ι ιP w).mutate D ι ιP k := by
  rw [mutateWord_append, mutateWord_singleton]
/-- The `(y, B)` projection of `s.mutateWord D ι ιP w` agrees with `AddendumYSeed.mutateWord`. -/
theorem toAddendumYSeed_mutateWord (w : List K) :
    (⟨(s.mutateWord D ι ιP w).y, (s.mutateWord D ι ιP w).B⟩ : AddendumYSeed K ℙ) =
      (⟨s.y, s.B⟩ : AddendumYSeed K ℙ).mutateWord D w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    rw [mutateWord_append_singleton, AddendumYSeed.mutateWord_append_singleton, mutate_y, mutate_B]
    exact congrArg (fun ys ↦ ys.mutate D k) ih
end Mutation

/-- Involutivity of extended seed mutation $\mu_k(\mu_k(s)) = s$. -/
theorem mutate_mutate {K ℙ F : Type*} [Fintype K] [DecidableEq K] [CoefficientSemifield ℙ]
    [Field F] {s : AddendumSeed K ℙ F} (D : AddendumExchangeData K ℙ)
    (ι : MonoidAlgebra ℕ ℙ →+* F) (ιP : ℙ →* Fˣ) {k : K} (hB : s.B k k = 0) (hx : ∀ j, s.x j ≠ 0)
    (hE : addendumExchangePoly D ι ιP s.x s.y s.B k ≠ 0) :
    (s.mutate D ι ιP k).mutate D ι ιP k = s :=
  AddendumSeed.ext
    (addendumXTupleMutation_addendumXTupleMutation D ι ιP hx s.y hB hE)
    (addendumYTupleMutation_addendumYTupleMutation D s.y s.B k)
    (generalizedMatrixMutation_generalizedMatrixMutation D.d s.B k)
end AddendumSeed

section ClusterAmbientField
variable (K ℙ : Type*) [CoefficientSemifield ℙ]
/-- Canonical ambient field $\mathcal{F} = \mathrm{Frac}(\mathbb{Z}[\mathbb{P}][\mathbf{x}])$. -/
def ClusterAmbientField : Type _ := FractionRing (MvPolynomial K (MonoidAlgebra ℤ ℙ))
/-- Field structure on `ClusterAmbientField K ℙ`. -/
noncomputable instance instFieldClusterAmbientField : Field (ClusterAmbientField K ℙ) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial K (MonoidAlgebra ℤ ℙ))))
/-- Algebra structure over `MvPolynomial K (MonoidAlgebra ℤ ℙ)` on `ClusterAmbientField K ℙ`. -/
noncomputable instance instAlgebraClusterAmbientField :
    Algebra (MvPolynomial K (MonoidAlgebra ℤ ℙ)) (ClusterAmbientField K ℙ) :=
  inferInstanceAs (Algebra (MvPolynomial K (MonoidAlgebra ℤ ℙ))
    (FractionRing (MvPolynomial K (MonoidAlgebra ℤ ℙ))))
/-- Fraction-ring witness for `ClusterAmbientField K ℙ`. -/
instance instIsFractionRingClusterAmbientField :
    IsFractionRing (MvPolynomial K (MonoidAlgebra ℤ ℙ)) (ClusterAmbientField K ℙ) :=
  inferInstanceAs (IsFractionRing (MvPolynomial K (MonoidAlgebra ℤ ℙ))
    (FractionRing (MvPolynomial K (MonoidAlgebra ℤ ℙ))))
/-- Canonical semiring embedding $\mathbb{Z}_{\ge 0}\mathbb{P} \to \mathcal{F}$. -/
noncomputable def ambientConeHom : MonoidAlgebra ℕ ℙ →+* ClusterAmbientField K ℙ :=
  (algebraMap (MvPolynomial K (MonoidAlgebra ℤ ℙ)) (ClusterAmbientField K ℙ)).comp
    (MvPolynomial.C.comp coneToGroupRing)
/-- Definitional unfolding of `ambientConeHom`. -/
theorem ambientConeHom_def :
    ambientConeHom K ℙ = (algebraMap (MvPolynomial K (MonoidAlgebra ℤ ℙ))
      (ClusterAmbientField K ℙ)).comp (MvPolynomial.C.comp coneToGroupRing) := rfl
/-- Multiplicative embedding $\mathbb{P} \to^\times \mathcal{F}^\times$ into units of
`ClusterAmbientField K ℙ`. -/
noncomputable def ambientSemifieldHom : ℙ →* (ClusterAmbientField K ℙ)ˣ where
  toFun p :=
    ⟨algebraMap (MvPolynomial K (MonoidAlgebra ℤ ℙ)) (ClusterAmbientField K ℙ)
        (MvPolynomial.C (MonoidAlgebra.single p 1)),
     algebraMap (MvPolynomial K (MonoidAlgebra ℤ ℙ)) (ClusterAmbientField K ℙ)
        (MvPolynomial.C (MonoidAlgebra.single p⁻¹ 1)),
     by rw [← map_mul, ← MvPolynomial.C_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel,
          one_mul, ← MonoidAlgebra.one_def, MvPolynomial.C_1, map_one],
     by rw [← map_mul, ← MvPolynomial.C_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel,
          one_mul, ← MonoidAlgebra.one_def, MvPolynomial.C_1, map_one]⟩
  map_one' := by ext; simp [← MonoidAlgebra.one_def]
  map_mul' p q := by ext; simp only [Units.val_mul, ← map_mul, MonoidAlgebra.single_mul_single,
    one_mul]
/-- Underlying field value of `ambientSemifieldHom K ℙ p`. -/
@[simp, grind =] theorem val_ambientSemifieldHom_apply (p : ℙ) :
    ((ambientSemifieldHom K ℙ p : (ClusterAmbientField K ℙ)ˣ) : ClusterAmbientField K ℙ) =
      algebraMap (MvPolynomial K (MonoidAlgebra ℤ ℙ)) (ClusterAmbientField K ℙ)
        (MvPolynomial.C (MonoidAlgebra.single p 1)) := rfl
/-- Exact compatibility between `ambientConeHom` and `ambientSemifieldHom` on `single p 1`. -/
@[simp, grind =] theorem ambientConeHom_single_one (p : ℙ) :
    ambientConeHom K ℙ (MonoidAlgebra.single p 1) =
      (ambientSemifieldHom K ℙ p : ClusterAmbientField K ℙ) := by simp [ambientConeHom_def]
/-- Initial free generating cluster tuple `x_i = X_i` in `ClusterAmbientField K ℙ`. -/
noncomputable def ambientCluster (i : K) : ClusterAmbientField K ℙ :=
  algebraMap (MvPolynomial K (MonoidAlgebra ℤ ℙ)) (ClusterAmbientField K ℙ) (MvPolynomial.X i)
/-- Definitional unfolding of `ambientCluster`. -/
theorem ambientCluster_def (i : K) :
    ambientCluster K ℙ i = algebraMap (MvPolynomial K (MonoidAlgebra ℤ ℙ))
      (ClusterAmbientField K ℙ) (MvPolynomial.X i) := rfl
private noncomputable def ambientAugmentation : MvPolynomial K (MonoidAlgebra ℤ ℙ) →+* ℤ :=
  MvPolynomial.eval₂Hom (MonoidAlgebra.lift ℤ ℤ ℙ (1 : ℙ →* ℤ)).toRingHom (fun _ ↦ 1)
private theorem ambientAugmentation_C_cone_nonneg (z : MonoidAlgebra ℕ ℙ) :
    0 ≤ ambientAugmentation K ℙ (MvPolynomial.C (coneToGroupRing z)) := by
  have hz : z = ∑ p ∈ z.coeff.support, MonoidAlgebra.single p (z.coeff p) :=
    z.sum_coeff_single.symm
  rw [hz, map_sum, map_sum, map_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by simp [ambientAugmentation]
/-- Every initial generator `ambientCluster K ℙ j` is nonzero in `ClusterAmbientField K ℙ`. -/
theorem ambientCluster_ne_zero (j : K) : ambientCluster K ℙ j ≠ 0 := by
  rw [ambientCluster_def, map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h0; have h1 := congr_arg (ambientAugmentation K ℙ) h0; simp [ambientAugmentation] at h1
/-- Canonical initial extended seed `(ambientCluster K ℙ, y, B)` in `ClusterAmbientField K ℙ`. -/
noncomputable def AddendumSeed.initial (y : K → ℙ) (B : Matrix K K ℤ) :
    AddendumSeed K ℙ (ClusterAmbientField K ℙ) := ⟨ambientCluster K ℙ, y, B⟩
/-- Definitional unfolding of `AddendumSeed.initial`. -/
theorem AddendumSeed.initial_def (y : K → ℙ) (B : Matrix K K ℤ) :
    AddendumSeed.initial K ℙ y B = ⟨ambientCluster K ℙ, y, B⟩ := rfl
/-- Initial cluster tuple of `AddendumSeed.initial`. -/
@[simp, grind =] theorem AddendumSeed.initial_x (y : K → ℙ) (B : Matrix K K ℤ) :
    (AddendumSeed.initial K ℙ y B).x = ambientCluster K ℙ := rfl
/-- Initial coefficient tuple of `AddendumSeed.initial`. -/
@[simp, grind =] theorem AddendumSeed.initial_y (y : K → ℙ) (B : Matrix K K ℤ) :
    (AddendumSeed.initial K ℙ y B).y = y := rfl
/-- Initial exchange matrix of `AddendumSeed.initial`. -/
@[simp, grind =] theorem AddendumSeed.initial_B (y : K → ℙ) (B : Matrix K K ℤ) :
    (AddendumSeed.initial K ℙ y B).B = B := rfl

section FiniteAmbient
variable {K ℙ} [Fintype K]
/-- At `ambientCluster K ℙ`, `addendumExchangePoly` is unconditionally nonzero. -/
theorem addendumExchangePoly_ambientCluster_ne_zero (D : AddendumExchangeData K ℙ) (y : K → ℙ)
    (B : Matrix K K ℤ) (k : K) :
    addendumExchangePoly D (ambientConeHom K ℙ) (ambientSemifieldHom K ℙ)
      (ambientCluster K ℙ) y B k ≠ 0 := by
  let term : Fin (D.d k + 1) → MvPolynomial K (MonoidAlgebra ℤ ℙ) := fun s ↦
    MvPolynomial.C (coneToGroupRing (D.z k s)) *
      MvPolynomial.C (MonoidAlgebra.single (y k) 1) ^ s.1 *
      (∏ j : K, MvPolynomial.X j ^ (B j k)⁻.toNat) ^ (D.d k - s.1) *
      (∏ j : K, MvPolynomial.X j ^ (B j k)⁺.toNat) ^ s.1
  have halg : algebraMap (MvPolynomial K (MonoidAlgebra ℤ ℙ)) (ClusterAmbientField K ℙ)
      (∑ s : Fin (D.d k + 1), term s) = addendumExchangePoly D (ambientConeHom K ℙ)
        (ambientSemifieldHom K ℙ) (ambientCluster K ℙ) y B k := by
    rw [map_sum, addendumExchangePoly_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [term, ambientConeHom_def, clusterNegMonomial_def, clusterPosMonomial_def,
      ambientCluster_def, map_prod]
  rw [← halg, map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h0; have haug0 := congr_arg (ambientAugmentation K ℙ) h0; rw [map_sum, map_zero] at haug0
  have hterm_nonneg : ∀ s : Fin (D.d k + 1), 0 ≤ ambientAugmentation K ℙ (term s) := fun s ↦ by
    have h1 : ambientAugmentation K ℙ (MvPolynomial.C (MonoidAlgebra.single (y k) 1)) = 1 := by
      simp [ambientAugmentation]
    have hX : ∀ j : K, ambientAugmentation K ℙ (MvPolynomial.X j) = 1 := fun j ↦ by
      simp [ambientAugmentation]
    simp only [term, map_mul, map_pow, map_prod, h1, hX, one_pow, Finset.prod_const_one, mul_one]
    exact ambientAugmentation_C_cone_nonneg K ℙ (D.z k s)
  have hterm0 : ambientAugmentation K ℙ (term 0) = 1 := by simp [term, ambientAugmentation]
  have hle := Finset.single_le_sum (fun s _ ↦ hterm_nonneg s) (Finset.mem_univ 0)
  omega
/-- Unconditional one-step seed mutation involutivity at `AddendumSeed.initial K ℙ y B` in
`ClusterAmbientField K ℙ` whenever `B k k = 0`. -/
@[simp, grind =] theorem AddendumSeed.mutate_mutate_initial [DecidableEq K]
    (D : AddendumExchangeData K ℙ) (y : K → ℙ) {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) :
    ((AddendumSeed.initial K ℙ y B).mutate D (ambientConeHom K ℙ) (ambientSemifieldHom K ℙ)
        k).mutate D (ambientConeHom K ℙ) (ambientSemifieldHom K ℙ) k =
      AddendumSeed.initial K ℙ y B :=
  AddendumSeed.mutate_mutate D (ambientConeHom K ℙ) (ambientSemifieldHom K ℙ) hB
    (ambientCluster_ne_zero K ℙ) (addendumExchangePoly_ambientCluster_ne_zero D y B k)
end FiniteAmbient
end ClusterAmbientField

end Papers.arxiv_2406_07582
