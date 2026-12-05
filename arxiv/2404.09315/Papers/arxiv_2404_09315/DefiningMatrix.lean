module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_09315.Foundations
public import Papers.arxiv_2404_09315.SkewSymmMatrices

/-!
# Defining Matrices of Binary Bi-Braces

This module formalizes the defining-matrix representation of a binary bi-brace on the canonical
split space $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ with $\ker(\lambda) = \mathrm{Soc}(R) =
0 \oplus \mathbb{F}_2^d$, the characterization theorem for defining-matrix families
$\Theta = [\Theta_1 \dots \Theta_m]$, the equivalence with the `BAA` defining-matrix formulation
over $B_1, \dots, B_d \in \Lambda_m$, an explicit counterexample and repair for the index typo
$\Theta_1, \dots, \Theta_d$ in the `BAA` restatement, and the concrete $4 \times 16$ example on
$\mathbb{F}_2^4 \oplus \mathbb{F}_2^4$.

## Main declarations

- **Canonical split space**: `inlBasis`, `inrBasis`, `mem_range_inr_iff`, `coe_range_inr_eq`,
  `span_inrBasis_eq_range_inr`.
- **$\lambda$-map and defining-matrix blocks**: `lambdaMap_circ`, `lambdaMap_eq_refl_iff_mem_socle`,
  `setOf_lambdaMap_eq_refl_eq_socle`, `mul_mem_socle`, `socle_eq_range_inr_iff_lambdaMap_ker`,
  `thetaBilin`, `thetaBilin_self`, `thetaBilin_comm`, `mul_inl_eq_zero_thetaBilin`,
  `mul_eq_zero_thetaBilin`, `lambdaMap_eq_thetaBilin`, `lambdaMap_eq_thetaBilin_of_ker`,
  `thetaBlock`, `thetaBlock_diag`, `thetaBlock_symm`, `thetaBlock_eq_snd_lambdaMap`,
  `thetaBilin_eq_sum_thetaBlock`, `lambdaMap_inlBasis_eq_fromBlocks`.
- **Defining-matrix characterization**: `IsDefiningMatrix`, `isDefiningMatrix_iff`,
  `phiOfDefiningMatrix`, `altAlgOfDefiningMatrix`, `braceOfDefiningMatrix`,
  `thetaBlock_braceOfDefiningMatrix`, `mem_socle_braceOfDefiningMatrix_iff`,
  `socle_braceOfDefiningMatrix_eq_range_inr_iff`, `eq_braceOfDefiningMatrix_of_socle_eq`,
  `exists_brace_thetaBlock_eq_iff`, `existsUnique_brace_thetaBlock_eq_iff`,
  `exists_brace_lambdaMap_ker_span_inrBasis_iff`.
- **`BAA` defining-matrix bridge**: `thetaFromDefiningMatrices`, `definingMatricesFromTheta`,
  `definingMatricesEquivTheta`, `concatDefiningMatrices`, `diag_and_symm_iff_mem_altBinSubmodule`,
  `phiOfDefiningMatrix_eq_dotProduct_mulVec`, `linearIndependent_iff_nondegenerate_of_symm`,
  `linearIndependent_iff_rank_concatDefiningMatrices_of_symm`,
  `isDefiningMatrix_iff_altBinSubmodule_and_nondegenerate`,
  `isDefiningMatrix_iff_altBinSubmodule_and_rank_eq`, `lambdaMap_eq_fromBlocks_definingMatrices`.
- **Erratum counterexample and $4 \times 16$ example**: `thetaPrefixCounterexample`,
  `thetaPrefixCounterexampleBrace`, `thetaPrefixCounterexample_prefix_linearIndependent`,
  `thetaPrefixCounterexample_not_linearIndependent`, `thetaPrefixCounterexample_no_socle_brace`,
  `thetaPrefixCounterexample_inlBasis_two_mem_socle`, `ex56B`, `ex56Theta`, `ex56Theta_eq_blocks`,
  `isDefiningMatrix_ex56Theta`, `ex56Brace`, `ex56Brace_socle`, `thetaBlock_ex56Brace`.

## Source correspondence

- `arXiv:2404.09315v1`, `AutBiMinimalU.tex`:
  - Section 3.4 (`\label{lambda}`, `\label{theta}`): `lambdaMap_circ`, `thetaBilin`, `thetaBlock`,
    `lambdaMap_inlBasis_eq_fromBlocks`, `IsDefiningMatrix`, `braceOfDefiningMatrix`,
    `exists_brace_thetaBlock_eq_iff`, `existsUnique_brace_thetaBlock_eq_iff`,
    `exists_brace_lambdaMap_ker_span_inrBasis_iff`.
  - Section 5.3 (`BAA` version of `\label{theta}` and $4 \times 16$ Example 5.6):
    `thetaFromDefiningMatrices`, `definingMatricesFromTheta`, `definingMatricesEquivTheta`,
    `concatDefiningMatrices`, `isDefiningMatrix_iff_altBinSubmodule_and_nondegenerate`,
    `isDefiningMatrix_iff_altBinSubmodule_and_rank_eq`, `lambdaMap_eq_fromBlocks_definingMatrices`,
    `ex56B`, `ex56Theta`, `ex56Theta_eq_blocks`, `isDefiningMatrix_ex56Theta`, `ex56Brace`,
    `ex56Brace_socle`, `thetaBlock_ex56Brace`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2404_09315

/-! ### 1. Canonical split space and basis vectors -/

section SplitSpace
variable {m d : ℕ}

/-- The `i`-th canonical left basis vector `(Pi.single i 1, 0)` of `𝔽₂^m × 𝔽₂^d`. -/
def inlBasis (i : Fin m) : (Fin m → ZMod 2) × (Fin d → ZMod 2) := (Pi.single i 1, 0)
/-- Definitional formula for `inlBasis`. -/
theorem inlBasis_def :
    (inlBasis (m := m) (d := d) : Fin m → (Fin m → ZMod 2) × (Fin d → ZMod 2)) =
      fun i ↦ (Pi.single i 1, 0) := rfl
/-- Evaluation of `inlBasis`. -/
@[simp, grind =] theorem inlBasis_apply (i : Fin m) :
    (inlBasis i : (Fin m → ZMod 2) × (Fin d → ZMod 2)) = (Pi.single i 1, 0) := rfl

/-- The `k`-th canonical right basis vector `(0, Pi.single k 1)` of `𝔽₂^m × 𝔽₂^d`. -/
def inrBasis (k : Fin d) : (Fin m → ZMod 2) × (Fin d → ZMod 2) := (0, Pi.single k 1)
/-- Definitional formula for `inrBasis`. -/
theorem inrBasis_def :
    (inrBasis (m := m) (d := d) : Fin d → (Fin m → ZMod 2) × (Fin d → ZMod 2)) =
      fun k ↦ (0, Pi.single k 1) := rfl
/-- Evaluation of `inrBasis`. -/
@[simp, grind =] theorem inrBasis_apply (k : Fin d) :
    (inrBasis k : (Fin m → ZMod 2) × (Fin d → ZMod 2)) = (0, Pi.single k 1) := rfl

private lemma pi_eq_sum_single {n : ℕ} (x : Fin n → ZMod 2) :
    x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
  ext a; simp [Finset.sum_apply, Pi.single_apply]

/-- Membership in `LinearMap.range (LinearMap.inr ...)` is equivalent to `z.1 = 0`. -/
@[grind =] theorem mem_range_inr_iff {z : (Fin m → ZMod 2) × (Fin d → ZMod 2)} :
    z ∈ LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)) ↔
      z.1 = 0 :=
  ⟨fun ⟨_, hw⟩ ↦ by rw [← hw]; rfl, fun hz ↦ ⟨z.2, Prod.ext hz.symm rfl⟩⟩

/-- The underlying set of `LinearMap.range (LinearMap.inr ...)` is `Set.range (fun w ↦ (0, w))`. -/
theorem coe_range_inr_eq :
    (LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)) :
      Set ((Fin m → ZMod 2) × (Fin d → ZMod 2))) =
      Set.range (fun w : Fin d → ZMod 2 ↦ ((0 : Fin m → ZMod 2), w)) := by
  ext z; simp only [SetLike.mem_coe, mem_range_inr_iff, Set.mem_range]
  exact ⟨fun hz ↦ ⟨z.2, Prod.ext hz.symm rfl⟩, fun ⟨_, hw⟩ ↦ by rw [← hw]⟩

/-- The span of `inrBasis` equals `LinearMap.range (LinearMap.inr ...)`. -/
theorem span_inrBasis_eq_range_inr (m d : ℕ) :
    Submodule.span (ZMod 2) (Set.range (inrBasis (m := m) (d := d))) =
      LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact mem_range_inr_iff.mpr rfl
  · rintro _ ⟨w, rfl⟩
    have hsum : ((0 : Fin m → ZMod 2), w) = ∑ k : Fin d, w k • inrBasis k :=
      Prod.ext (by simp [Prod.fst_sum]) (by rw [Prod.snd_sum]; exact pi_eq_sum_single w)
    rw [LinearMap.inr_apply, hsum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end SplitSpace

/-! ### 2. Kernel of `lambdaMap`, `thetaBilin`, `thetaBlock`, and block form of `λ_{e_i}` -/

section LambdaGeneral
variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (s : BinaryBiBraceStr R)

/-- The $\lambda$-map is a homomorphism from `(R, ∘)` to `GL(R, +)`:
`s.lambdaMap (s.circ y z) = (s.lambdaMap y).trans (s.lambdaMap z)`. -/
theorem lambdaMap_circ (y z : R) :
    s.lambdaMap (s.circ y z) = (s.lambdaMap y).trans (s.lambdaMap z) := by
  ext x
  simp only [LinearEquiv.trans_apply, s.lambdaMap_eq_add_mul, s.circ_eq_add_add_mul,
    s.mul_add, s.add_mul, s.mul_mul_left, s.mul_mul_right, add_zero, add_assoc]

/-- `s.lambdaMap y` is the identity if and only if `y ∈ s.socle`. -/
theorem lambdaMap_eq_refl_iff_mem_socle (y : R) :
    s.lambdaMap y = LinearEquiv.refl (ZMod 2) R ↔ y ∈ s.socle := by
  rw [s.mem_socle_iff_mul_eq_zero, LinearEquiv.ext_iff]; simp [s.lambdaMap_eq_add_mul]

/-- The kernel `{y | s.lambdaMap y = LinearEquiv.refl _ _}` coincides with `s.socle`. -/
theorem setOf_lambdaMap_eq_refl_eq_socle :
    {y : R | s.lambdaMap y = LinearEquiv.refl (ZMod 2) R} = (s.socle : Set R) := by
  ext y; exact lambdaMap_eq_refl_iff_mem_socle s y

/-- Every product `s.mul a b` belongs to `s.socle`. -/
theorem mul_mem_socle (a b : R) : s.mul a b ∈ s.socle :=
  s.mem_socle_iff_mul_eq_zero.mpr fun x ↦ s.mul_mul_right x a b

end LambdaGeneral

section LambdaBlock
variable {m d : ℕ} (s : BinaryBiBraceStr ((Fin m → ZMod 2) × (Fin d → ZMod 2)))

/-- Equivalence between `s.socle = 0 ⊕ 𝔽₂^d` and `ker(λ) = Set.range (fun w ↦ (0, w))`. -/
theorem socle_eq_range_inr_iff_lambdaMap_ker :
    s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)) ↔
      {y | s.lambdaMap y = LinearEquiv.refl (ZMod 2) ((Fin m → ZMod 2) × (Fin d → ZMod 2))} =
        Set.range (fun w : Fin d → ZMod 2 ↦ ((0 : Fin m → ZMod 2), w)) := by
  rw [setOf_lambdaMap_eq_refl_eq_socle, ← coe_range_inr_eq, SetLike.coe_set_eq]

/-- The $\mathbb{F}_2$-bilinear map extracted from the second component of
`s.mul (x₁, 0) (x₂, 0)`. -/
def thetaBilin : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) where
  toFun x₁ :=
    { toFun := fun x₂ ↦ (s.mul (x₁, 0) (x₂, 0)).2
      map_add' := fun x₂ x₃ ↦ by
        change (s.mul (x₁, 0) ((x₂, 0) + (x₃, 0))).2 = _; rw [s.mul_add]; rfl
      map_smul' := fun δ x₂ ↦ by
        change (s.mul (x₁, 0) (δ • (x₂, 0))).2 = _; rw [s.mul_smul]; rfl }
  map_add' x₁ x₁' := LinearMap.ext fun x₂ ↦ by
    change (s.mul ((x₁, 0) + (x₁', 0)) (x₂, 0)).2 = _; rw [s.add_mul]; rfl
  map_smul' δ x₁ := LinearMap.ext fun x₂ ↦ by
    change (s.mul (δ • (x₁, 0)) (x₂, 0)).2 = _; rw [s.smul_mul]; rfl

/-- Definitional formula for `thetaBilin`. -/
theorem thetaBilin_def (x₁ x₂ : Fin m → ZMod 2) :
    thetaBilin s x₁ x₂ = (s.mul (x₁, 0) (x₂, 0)).2 := rfl
/-- Evaluation of `thetaBilin`. -/
@[simp, grind =] theorem thetaBilin_apply (x₁ x₂ : Fin m → ZMod 2) :
    thetaBilin s x₁ x₂ = (s.mul (x₁, 0) (x₂, 0)).2 := rfl
/-- `thetaBilin s` is alternating (`thetaBilin s x x = 0`). -/
theorem thetaBilin_self (x : Fin m → ZMod 2) : thetaBilin s x x = 0 := by
  rw [thetaBilin_apply, s.mul_self]; rfl
/-- `thetaBilin s` is symmetric (`thetaBilin s x₁ x₂ = thetaBilin s x₂ x₁`). -/
theorem thetaBilin_comm (x₁ x₂ : Fin m → ZMod 2) : thetaBilin s x₁ x₂ = thetaBilin s x₂ x₁ := by
  rw [thetaBilin_apply, thetaBilin_apply, s.mul_comm]

/-- The `i`-th `m × d` defining-matrix block `Θ_i` of `s`. -/
def thetaBlock (i : Fin m) : Matrix (Fin m) (Fin d) (ZMod 2) :=
  Matrix.of fun j k ↦ thetaBilin s (Pi.single j 1) (Pi.single i 1) k
/-- Definitional formula for `thetaBlock`. -/
theorem thetaBlock_def (i : Fin m) :
    thetaBlock s i = Matrix.of fun j k ↦ thetaBilin s (Pi.single j 1) (Pi.single i 1) k := rfl
/-- Entrywise evaluation of `thetaBlock`. -/
@[simp, grind =] theorem thetaBlock_apply (i j : Fin m) (k : Fin d) :
    thetaBlock s i j k = thetaBilin s (Pi.single j 1) (Pi.single i 1) k := rfl
/-- Zero diagonal row property `thetaBlock s i i = 0`. -/
theorem thetaBlock_diag (i : Fin m) : thetaBlock s i i = 0 := by
  ext k; exact congrFun (thetaBilin_self s (Pi.single i 1)) k
/-- Inter-block symmetry `thetaBlock s i j = thetaBlock s j i`. -/
theorem thetaBlock_symm (i j : Fin m) : thetaBlock s i j = thetaBlock s j i := by
  ext k; exact congrFun (thetaBilin_comm s (Pi.single j 1) (Pi.single i 1)) k

/-- Coordinate expansion of `thetaBilin s` in terms of `thetaBlock s`. -/
theorem thetaBilin_eq_sum_thetaBlock (x₁ x₂ : Fin m → ZMod 2) (k : Fin d) :
    thetaBilin s x₁ x₂ k = ∑ i : Fin m, ∑ j : Fin m, x₁ j * x₂ i * thetaBlock s i j k := by
  conv_lhs => rw [pi_eq_sum_single x₁, pi_eq_sum_single x₂]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [thetaBlock_apply, ← mul_assoc, mul_comm (x₂ i) (x₁ j)]

variable {s}

/-- When `s.socle = 0 ⊕ 𝔽₂^d`, `s.mul (x₁, 0) (x₂, 0) = (0, thetaBilin s x₁ x₂)`. -/
theorem mul_inl_eq_zero_thetaBilin
    (hs : s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)))
    (x₁ x₂ : Fin m → ZMod 2) : s.mul (x₁, 0) (x₂, 0) = (0, thetaBilin s x₁ x₂) := by
  have hmem := mul_mem_socle s (x₁, 0) (x₂, 0)
  rw [hs, mem_range_inr_iff] at hmem; exact Prod.ext hmem rfl

/-- When `s.socle = 0 ⊕ 𝔽₂^d`, `s.mul (x₁, y₁) (x₂, y₂) = (0, thetaBilin s x₁ x₂)`. -/
theorem mul_eq_zero_thetaBilin
    (hs : s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)))
    (x₁ x₂ : Fin m → ZMod 2) (y₁ y₂ : Fin d → ZMod 2) :
    s.mul (x₁, y₁) (x₂, y₂) = (0, thetaBilin s x₁ x₂) := by
  have hy₁ : (0, y₁) ∈ s.socle := by rw [hs]; exact mem_range_inr_iff.mpr rfl
  have hy₂ : (0, y₂) ∈ s.socle := by rw [hs]; exact mem_range_inr_iff.mpr rfl
  have hsplit : ∀ (x : Fin m → ZMod 2) (y : Fin d → ZMod 2), (x, y) = (x, 0) + (0, y) :=
    fun x y ↦ Prod.ext (add_zero x).symm (zero_add y).symm
  rw [hsplit x₁ y₁, hsplit x₂ y₂, s.add_mul, s.mul_add, s.mul_add,
    s.mem_socle_iff_mul_eq_zero.mp hy₂ (x₁, 0), s.mem_socle_iff_mul_eq_zero.mp hy₂ (0, y₁),
    s.mul_comm (0, y₁) (x₂, 0), s.mem_socle_iff_mul_eq_zero.mp hy₁ (x₂, 0),
    add_zero, add_zero, add_zero]
  exact mul_inl_eq_zero_thetaBilin hs x₁ x₂

/-- Block formula for `s.lambdaMap` when `s.socle = 0 ⊕ 𝔽₂^d`. -/
theorem lambdaMap_eq_thetaBilin
    (hs : s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)))
    (x₁ x₂ : Fin m → ZMod 2) (y₁ y₂ : Fin d → ZMod 2) :
    s.lambdaMap (x₂, y₂) (x₁, y₁) = (x₁, y₁ + thetaBilin s x₁ x₂) := by
  rw [s.lambdaMap_eq_add_mul, mul_eq_zero_thetaBilin hs]; exact Prod.ext (add_zero x₁) rfl

/-- Block formula for `s.lambdaMap` under `{y | s.lambdaMap y = refl} = 0 ⊕ 𝔽₂^d`. -/
theorem lambdaMap_eq_thetaBilin_of_ker
    (hker : {y | s.lambdaMap y = LinearEquiv.refl (ZMod 2) ((Fin m → ZMod 2) × (Fin d → ZMod 2))}
      = Set.range (fun w : Fin d → ZMod 2 ↦ ((0 : Fin m → ZMod 2), w)))
    (x₁ x₂ : Fin m → ZMod 2) (y₁ y₂ : Fin d → ZMod 2) :
    s.lambdaMap (x₂, y₂) (x₁, y₁) = (x₁, y₁ + thetaBilin s x₁ x₂) :=
  lambdaMap_eq_thetaBilin ((socle_eq_range_inr_iff_lambdaMap_ker s).mpr hker) x₁ x₂ y₁ y₂

/-- When `s.socle = 0 ⊕ 𝔽₂^d`, row `j` of `thetaBlock s i` equals
`(s.lambdaMap (inlBasis i) (inlBasis j)).2`. -/
theorem thetaBlock_eq_snd_lambdaMap
    (hs : s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)))
    (i j : Fin m) : thetaBlock s i j = (s.lambdaMap (inlBasis i) (inlBasis j)).2 := by
  ext k; rw [thetaBlock_apply, inlBasis_apply, inlBasis_apply, lambdaMap_eq_thetaBilin hs, zero_add]

/-- Block matrix representation of `λ_{e_i}` as `[[1_m, Θ_i], [0, 1_d]]` under `vecMul`. -/
theorem lambdaMap_inlBasis_eq_fromBlocks
    (hs : s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)))
    (i : Fin m) (x₁ : Fin m → ZMod 2) (y₁ : Fin d → ZMod 2) :
    Sum.elim (s.lambdaMap (inlBasis i) (x₁, y₁)).1 (s.lambdaMap (inlBasis i) (x₁, y₁)).2 =
      Sum.elim x₁ y₁ ᵥ*
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) (ZMod 2)) (thetaBlock s i)
          0 (1 : Matrix (Fin d) (Fin d) (ZMod 2)) := by
  rw [inlBasis_apply, lambdaMap_eq_thetaBilin hs, Matrix.vecMul_fromBlocks]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.vecMul_one, Matrix.vecMul_zero,
    add_zero]
  congr 1; ext k
  change y₁ k + thetaBilin s x₁ (Pi.single i 1) k = (x₁ ᵥ* thetaBlock s i) k + y₁ k
  rw [add_comm (y₁ k)]; congr 1; rw [Matrix.vecMul, dotProduct]
  conv_lhs => rw [pi_eq_sum_single x₁]
  simp [Finset.sum_apply]

end LambdaBlock

/-! ### 3. Defining-matrix characterization and bi-brace reconstruction -/

section DefiningMatrixChar
variable {m d : ℕ} (Θ : Fin m → Matrix (Fin m) (Fin d) (ZMod 2))

/-- A family `Θ : Fin m → Matrix (Fin m) (Fin d) (ZMod 2)` is a **defining matrix** family if
`Θ i i = 0`, `Θ i j = Θ j i`, and `Θ` is `ZMod 2`-linearly independent. -/
def IsDefiningMatrix : Prop :=
  (∀ i : Fin m, Θ i i = 0) ∧ (∀ i j : Fin m, Θ i j = Θ j i) ∧ LinearIndependent (ZMod 2) Θ
/-- Definitional equality for `IsDefiningMatrix`. -/
theorem isDefiningMatrix_def :
    IsDefiningMatrix Θ = ((∀ i : Fin m, Θ i i = 0) ∧ (∀ i j : Fin m, Θ i j = Θ j i) ∧
      LinearIndependent (ZMod 2) Θ) := rfl
/-- Unfolding characterization of `IsDefiningMatrix`. -/
@[simp, grind =] theorem isDefiningMatrix_iff {Θ : Fin m → Matrix (Fin m) (Fin d) (ZMod 2)} :
    IsDefiningMatrix Θ ↔ (∀ i : Fin m, Θ i i = 0) ∧ (∀ i j : Fin m, Θ i j = Θ j i) ∧
      LinearIndependent (ZMod 2) Θ := Iff.rfl

/-- The $\mathbb{F}_2$-bilinear map `(x₁, x₂) ↦ fun k ↦ ∑ i, ∑ j, x₁ j * x₂ i * Θ i j k`
associated to a block family `Θ`. -/
def phiOfDefiningMatrix :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) where
  toFun x₁ :=
    { toFun := fun x₂ k ↦ ∑ i : Fin m, ∑ j : Fin m, x₁ j * x₂ i * Θ i j k
      map_add' := fun x₂ x₃ ↦ funext fun k ↦ by
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun δ x₂ ↦ funext fun k ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_left_comm (x₁ j) δ, mul_assoc, mul_assoc] }
  map_add' x₁ x₁' := LinearMap.ext fun x₂ ↦ funext fun k ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' δ x₁ := LinearMap.ext fun x₂ ↦ funext fun k ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, mul_assoc, ← mul_assoc (x₁ j) (x₂ i)]

/-- Definitional formula for `phiOfDefiningMatrix`. -/
theorem phiOfDefiningMatrix_def (x₁ x₂ : Fin m → ZMod 2) (k : Fin d) :
    phiOfDefiningMatrix Θ x₁ x₂ k = ∑ i : Fin m, ∑ j : Fin m, x₁ j * x₂ i * Θ i j k := rfl
/-- Coordinate evaluation of `phiOfDefiningMatrix`. -/
@[simp, grind =] theorem phiOfDefiningMatrix_apply (x₁ x₂ : Fin m → ZMod 2) (k : Fin d) :
    phiOfDefiningMatrix Θ x₁ x₂ k = ∑ i : Fin m, ∑ j : Fin m, x₁ j * x₂ i * Θ i j k := rfl

/-- The binary alternating algebra on `𝔽₂^m × 𝔽₂^d` determined by `Θ` satisfying `Θ i i = 0` and
`Θ i j = Θ j i`. -/
def altAlgOfDefiningMatrix (hdiag : ∀ i : Fin m, Θ i i = 0)
    (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) :
    BinaryAltAlgStr ((Fin m → ZMod 2) × (Fin d → ZMod 2)) where
  mul u v := (0, phiOfDefiningMatrix Θ u.1 v.1)
  add_mul u v w := Prod.ext (add_zero 0).symm (by simp)
  mul_add u v w := Prod.ext (add_zero 0).symm (by simp)
  smul_mul δ u v := Prod.ext (smul_zero δ).symm (by simp)
  mul_smul δ u v := Prod.ext (smul_zero δ).symm (by simp)
  mul_mul_left _ _ _ := Prod.ext rfl (by simp)
  mul_mul_right _ _ _ := Prod.ext rfl (by simp)
  mul_self u := Prod.ext rfl (funext fun k ↦ by
    let B : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun j i ↦ Θ i j k
    have hB : B ∈ Matrix.altMatrixSubmodule (Fin m) (ZMod 2) := by
      rw [Matrix.mem_altMatrixSubmodule_iff]
      refine ⟨?_, fun i ↦ congrFun (hdiag i) k⟩
      ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply, CharTwo.neg_eq]
      exact congrFun (hsymm i j) k
    have halt := (Matrix.mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp hB) u.1
    rw [Matrix.toBilin'_apply] at halt
    change phiOfDefiningMatrix Θ u.1 u.1 k = 0
    rw [phiOfDefiningMatrix_apply, Finset.sum_comm]
    simpa [B, mul_right_comm] using halt)

/-- Product formula for `altAlgOfDefiningMatrix`. -/
@[simp, grind =] theorem altAlgOfDefiningMatrix_mul (hdiag : ∀ i : Fin m, Θ i i = 0)
    (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) (u v : (Fin m → ZMod 2) × (Fin d → ZMod 2)) :
    (altAlgOfDefiningMatrix Θ hdiag hsymm).mul u v = (0, phiOfDefiningMatrix Θ u.1 v.1) := rfl

/-- The binary bi-brace on `𝔽₂^m × 𝔽₂^d` constructed from `Θ` satisfying `Θ i i = 0` and
`Θ i j = Θ j i`. -/
def braceOfDefiningMatrix (hdiag : ∀ i : Fin m, Θ i i = 0)
    (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) :
    BinaryBiBraceStr ((Fin m → ZMod 2) × (Fin d → ZMod 2)) :=
  (altAlgOfDefiningMatrix Θ hdiag hsymm).toBinaryBiBraceStr

/-- Circle operation of `braceOfDefiningMatrix`. -/
@[simp, grind =] theorem braceOfDefiningMatrix_circ (hdiag : ∀ i : Fin m, Θ i i = 0)
    (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) (u v : (Fin m → ZMod 2) × (Fin d → ZMod 2)) :
    (braceOfDefiningMatrix Θ hdiag hsymm).circ u v =
      (u.1 + v.1, u.2 + v.2 + phiOfDefiningMatrix Θ u.1 v.1) := Prod.ext (add_zero _) rfl

/-- Associated product of `braceOfDefiningMatrix`. -/
@[simp, grind =] theorem braceOfDefiningMatrix_mul (hdiag : ∀ i : Fin m, Θ i i = 0)
    (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) (u v : (Fin m → ZMod 2) × (Fin d → ZMod 2)) :
    (braceOfDefiningMatrix Θ hdiag hsymm).mul u v = (0, phiOfDefiningMatrix Θ u.1 v.1) := by
  rw [BinaryBiBraceStr.mul_apply, braceOfDefiningMatrix_circ]
  refine Prod.ext (funext fun i ↦ CharTwo.add_self_eq_zero (u.1 i + v.1 i)) (funext fun k ↦ ?_)
  change (u.2 k + v.2 k) + ((u.2 k + v.2 k) + phiOfDefiningMatrix Θ u.1 v.1 k) = _
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Recovering `Θ` as `thetaBlock (braceOfDefiningMatrix Θ hdiag hsymm)`. -/
@[simp, grind =] theorem thetaBlock_braceOfDefiningMatrix (hdiag : ∀ i : Fin m, Θ i i = 0)
    (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) :
    thetaBlock (braceOfDefiningMatrix Θ hdiag hsymm) = Θ := by
  ext i j k
  rw [thetaBlock_apply, thetaBilin_apply, braceOfDefiningMatrix_mul]
  change phiOfDefiningMatrix Θ (Pi.single j 1) (Pi.single i 1) k = Θ i j k
  rw [phiOfDefiningMatrix_apply]; simp [Pi.single_apply]

/-- `(x, y)` lies in `(braceOfDefiningMatrix Θ hdiag hsymm).socle` iff `∑ i, x i • Θ i = 0`. -/
theorem mem_socle_braceOfDefiningMatrix_iff (hdiag : ∀ i : Fin m, Θ i i = 0)
    (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) (x : Fin m → ZMod 2) (y : Fin d → ZMod 2) :
    (x, y) ∈ (braceOfDefiningMatrix Θ hdiag hsymm).socle ↔ ∑ i : Fin m, x i • Θ i = 0 := by
  rw [BinaryBiBraceStr.mem_socle_iff_mul_eq_zero]
  constructor
  · intro h; ext j k
    have hj := congrArg (fun z : (Fin m → ZMod 2) × (Fin d → ZMod 2) ↦ z.2 k)
      (h (Pi.single j 1, 0))
    rw [braceOfDefiningMatrix_mul] at hj
    change phiOfDefiningMatrix Θ (Pi.single j 1) x k = 0 at hj
    rw [phiOfDefiningMatrix_apply] at hj
    simpa [Matrix.sum_apply, Matrix.smul_apply, Pi.single_apply] using hj
  · intro hsum u; rw [braceOfDefiningMatrix_mul]
    refine Prod.ext rfl (funext fun k ↦ ?_)
    have hrow : ∀ j : Fin m, ∑ i : Fin m, x i * Θ i j k = 0 := fun j ↦ by
      simpa [Matrix.sum_apply, Matrix.smul_apply] using congrFun (congrFun hsum j) k
    change phiOfDefiningMatrix Θ u.1 x k = 0
    rw [phiOfDefiningMatrix_apply, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc ∑ i : Fin m, u.1 j * x i * Θ i j k
        = u.1 j * ∑ i : Fin m, x i * Θ i j k := by simp [Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [hrow j, mul_zero]

/-- For `braceOfDefiningMatrix Θ hdiag hsymm`, the socle equals `0 ⊕ 𝔽₂^d` if and only if `Θ` is
`ZMod 2`-linearly independent. -/
theorem socle_braceOfDefiningMatrix_eq_range_inr_iff (hdiag : ∀ i : Fin m, Θ i i = 0)
    (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) :
    (braceOfDefiningMatrix Θ hdiag hsymm).socle =
      LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)) ↔
        LinearIndependent (ZMod 2) Θ := by
  rw [Fintype.linearIndependent_iff, SetLike.ext_iff]
  refine ⟨fun h g hg i ↦ congrFun (mem_range_inr_iff.mp ((h (g, 0)).mp
    ((mem_socle_braceOfDefiningMatrix_iff Θ hdiag hsymm g 0).mpr hg))) i, fun hli z ↦ ?_⟩
  rw [mem_socle_braceOfDefiningMatrix_iff, mem_range_inr_iff]
  exact ⟨fun hz ↦ funext (hli z.1 hz), fun hz ↦ by simp [hz]⟩

/-- Any binary bi-brace `s` with `s.socle = 0 ⊕ 𝔽₂^d` equals `braceOfDefiningMatrix` applied to
`thetaBlock s`. -/
theorem eq_braceOfDefiningMatrix_of_socle_eq
    (s : BinaryBiBraceStr ((Fin m → ZMod 2) × (Fin d → ZMod 2)))
    (hs : s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2))) :
    s = braceOfDefiningMatrix (thetaBlock s) (thetaBlock_diag s) (thetaBlock_symm s) := by
  apply BinaryBiBraceStr.ext; funext u v
  rw [s.circ_eq_add_add_mul, mul_eq_zero_thetaBilin hs u.1 v.1, braceOfDefiningMatrix_circ]
  refine Prod.ext (add_zero (u.1 + v.1)) (funext fun k ↦ ?_)
  change u.2 k + v.2 k + thetaBilin s u.1 v.1 k =
    u.2 k + v.2 k + phiOfDefiningMatrix (thetaBlock s) u.1 v.1 k
  rw [thetaBilin_eq_sum_thetaBlock, phiOfDefiningMatrix_apply]

/-- Defining-matrix characterization: `Θ` arises as `thetaBlock s` for some binary bi-brace `s`
with `s.socle = 0 ⊕ 𝔽₂^d` if and only if `IsDefiningMatrix Θ`. -/
theorem exists_brace_thetaBlock_eq_iff :
    (∃ s : BinaryBiBraceStr ((Fin m → ZMod 2) × (Fin d → ZMod 2)),
      s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)) ∧
        thetaBlock s = Θ) ↔ IsDefiningMatrix Θ := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' := hs
    conv_lhs at hs' => rw [eq_braceOfDefiningMatrix_of_socle_eq s hs]
    exact ⟨thetaBlock_diag s, thetaBlock_symm s,
      (socle_braceOfDefiningMatrix_eq_range_inr_iff _ _ _).mp hs'⟩
  · rintro ⟨hdiag, hsymm, hli⟩
    exact ⟨braceOfDefiningMatrix Θ hdiag hsymm,
      (socle_braceOfDefiningMatrix_eq_range_inr_iff Θ hdiag hsymm).mpr hli,
      thetaBlock_braceOfDefiningMatrix Θ hdiag hsymm⟩

/-- Existence and uniqueness of the binary bi-brace `s` with `s.socle = 0 ⊕ 𝔽₂^d` and
`thetaBlock s = Θ`. -/
theorem existsUnique_brace_thetaBlock_eq_iff :
    (∃! s : BinaryBiBraceStr ((Fin m → ZMod 2) × (Fin d → ZMod 2)),
      s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)) ∧
        thetaBlock s = Θ) ↔ IsDefiningMatrix Θ := by
  refine ⟨fun ⟨s, hs, _⟩ ↦ (exists_brace_thetaBlock_eq_iff Θ).mp ⟨s, hs⟩, fun hdef ↦ ?_⟩
  obtain ⟨s, hs, hθ⟩ := (exists_brace_thetaBlock_eq_iff Θ).mpr hdef
  refine ⟨s, ⟨hs, hθ⟩, fun s' ⟨hs', hθ'⟩ ↦ ?_⟩
  rw [eq_braceOfDefiningMatrix_of_socle_eq s' hs', eq_braceOfDefiningMatrix_of_socle_eq s hs]
  simp only [hθ, hθ']

/-- Equivalent formulation in terms of `ker(λ) = ⟨e_{m+1}, ..., e_{m+d}⟩`. -/
theorem exists_brace_lambdaMap_ker_span_inrBasis_iff :
    (∃ s : BinaryBiBraceStr ((Fin m → ZMod 2) × (Fin d → ZMod 2)),
      {y | s.lambdaMap y = LinearEquiv.refl (ZMod 2) ((Fin m → ZMod 2) × (Fin d → ZMod 2))} =
        (Submodule.span (ZMod 2) (Set.range (inrBasis (m := m) (d := d))) :
          Set ((Fin m → ZMod 2) × (Fin d → ZMod 2))) ∧
        thetaBlock s = Θ) ↔ IsDefiningMatrix Θ := by
  have hiff : ∀ s : BinaryBiBraceStr ((Fin m → ZMod 2) × (Fin d → ZMod 2)),
      ({y | s.lambdaMap y = LinearEquiv.refl (ZMod 2) ((Fin m → ZMod 2) × (Fin d → ZMod 2))} =
        (Submodule.span (ZMod 2) (Set.range (inrBasis (m := m) (d := d))) :
          Set ((Fin m → ZMod 2) × (Fin d → ZMod 2)))) ↔
      (s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2))) :=
    fun s ↦ by
      rw [setOf_lambdaMap_eq_refl_eq_socle, span_inrBasis_eq_range_inr, SetLike.coe_set_eq]
  simp_rw [hiff]; exact exists_brace_thetaBlock_eq_iff Θ

end DefiningMatrixChar

/-! ### 4. Bridge to `BAA` defining matrices `B_1, ..., B_d` -/

section BAABridge
variable {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2))
  (Θ : Fin m → Matrix (Fin m) (Fin d) (ZMod 2))

/-- Convert `d` square `m × m` matrices `B` to `m` rectangular `m × d` blocks `Θ_i` via
`Θ_i[j, k] = B_k[j, i]`. -/
def thetaFromDefiningMatrices (i : Fin m) : Matrix (Fin m) (Fin d) (ZMod 2) :=
  Matrix.of fun j k ↦ B k j i
/-- Definitional formula for `thetaFromDefiningMatrices`. -/
theorem thetaFromDefiningMatrices_def (i : Fin m) :
    thetaFromDefiningMatrices B i = Matrix.of fun j k ↦ B k j i := rfl
/-- Entrywise evaluation of `thetaFromDefiningMatrices`. -/
@[simp, grind =] theorem thetaFromDefiningMatrices_apply (i j : Fin m) (k : Fin d) :
    thetaFromDefiningMatrices B i j k = B k j i := rfl

/-- Extract the `d` square `m × m` defining matrices `B_k` from `Θ` via `B_k[j, i] = Θ_i[j, k]`. -/
def definingMatricesFromTheta (k : Fin d) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun j i ↦ Θ i j k
/-- Definitional formula for `definingMatricesFromTheta`. -/
theorem definingMatricesFromTheta_def (k : Fin d) :
    definingMatricesFromTheta Θ k = Matrix.of fun j i ↦ Θ i j k := rfl
/-- Entrywise evaluation of `definingMatricesFromTheta`. -/
@[simp, grind =] theorem definingMatricesFromTheta_apply (k : Fin d) (j i : Fin m) :
    definingMatricesFromTheta Θ k j i = Θ i j k := rfl

/-- The $\mathbb{F}_2$-linear equivalence between `d`-tuples of `m × m` matrices and `m`-tuples
of `m × d` blocks. -/
def definingMatricesEquivTheta (m d : ℕ) :
    (Fin d → Matrix (Fin m) (Fin m) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin m → Matrix (Fin m) (Fin d) (ZMod 2)) where
  toFun := thetaFromDefiningMatrices
  invFun := definingMatricesFromTheta
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
/-- Forward application of `definingMatricesEquivTheta`. -/
@[simp, grind =] theorem definingMatricesEquivTheta_apply :
    definingMatricesEquivTheta m d B = thetaFromDefiningMatrices B := rfl
/-- Inverse application of `definingMatricesEquivTheta`. -/
@[simp, grind =] theorem definingMatricesEquivTheta_symm_apply :
    (definingMatricesEquivTheta m d).symm Θ = definingMatricesFromTheta Θ := rfl

/-- Horizontal concatenation `[B_0 ... B_{d-1}]` as an `m × (d * m)` matrix over `ZMod 2`. -/
def concatDefiningMatrices : Matrix (Fin m) (Fin d × Fin m) (ZMod 2) :=
  Matrix.of fun i p ↦ B p.1 i p.2
/-- Definitional formula for `concatDefiningMatrices`. -/
theorem concatDefiningMatrices_def :
    concatDefiningMatrices B = Matrix.of fun i p ↦ B p.1 i p.2 := rfl
/-- Entrywise evaluation of `concatDefiningMatrices`. -/
@[simp, grind =] theorem concatDefiningMatrices_apply (i : Fin m) (p : Fin d × Fin m) :
    concatDefiningMatrices B i p = B p.1 i p.2 := rfl

/-- `Θ i i = 0` and `Θ i j = Θ j i` hold iff every `definingMatricesFromTheta Θ k` lies in
`altBinSubmodule m`. -/
theorem diag_and_symm_iff_mem_altBinSubmodule :
    ((∀ i : Fin m, Θ i i = 0) ∧ (∀ i j : Fin m, Θ i j = Θ j i)) ↔
      ∀ k : Fin d, definingMatricesFromTheta Θ k ∈ altBinSubmodule m := by
  simp only [mem_altBinSubmodule_iff, Matrix.IsSymm]
  refine ⟨fun ⟨hdiag, hsymm⟩ k ↦ ⟨?_, fun i ↦ congrFun (hdiag i) k⟩,
    fun hB ↦ ⟨fun i ↦ funext fun k ↦ (hB k).2 i, fun i j ↦ funext fun k ↦ ?_⟩⟩
  · ext i j; rw [Matrix.transpose_apply]; exact congrFun (hsymm i j) k
  · simpa [Matrix.transpose_apply] using congrFun (congrFun (hB k).1 i) j

/-- Coordinate evaluation of `phiOfDefiningMatrix` via `definingMatricesFromTheta`. -/
theorem phiOfDefiningMatrix_eq_dotProduct_mulVec (x₁ x₂ : Fin m → ZMod 2) (k : Fin d) :
    phiOfDefiningMatrix Θ x₁ x₂ k = x₁ ⬝ᵥ (definingMatricesFromTheta Θ k *ᵥ x₂) := by
  rw [phiOfDefiningMatrix_apply, Finset.sum_comm, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [definingMatricesFromTheta_apply, mul_assoc, mul_comm (x₂ i)]

private lemma linearIndependent_iff_right_nondegenerate :
    LinearIndependent (ZMod 2) Θ ↔
      ∀ x : Fin m → ZMod 2,
        (∀ (y : Fin m → ZMod 2) (k : Fin d),
          y ⬝ᵥ (definingMatricesFromTheta Θ k *ᵥ x) = 0) → x = 0 := by
  rw [Fintype.linearIndependent_iff]
  have hiff : ∀ x : Fin m → ZMod 2, (∑ i : Fin m, x i • Θ i = 0) ↔
      (∀ (y : Fin m → ZMod 2) (k : Fin d), y ⬝ᵥ (definingMatricesFromTheta Θ k *ᵥ x) = 0) :=
    fun x ↦ ⟨fun hsum y k ↦ by
      have hmul : definingMatricesFromTheta Θ k *ᵥ x = 0 := funext fun j ↦ by
        simpa [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, mul_comm] using
          congrFun (congrFun hsum j) k
      rw [hmul, dotProduct_zero], fun hy ↦ by
      ext j k; have hj := hy (Pi.single j 1) k
      rw [single_dotProduct, one_mul, Matrix.mulVec, dotProduct] at hj
      simpa [Matrix.sum_apply, Matrix.smul_apply, mul_comm] using hj⟩
  exact ⟨fun h x hx ↦ funext (h x ((hiff x).mpr hx)),
    fun h x hx i ↦ congrFun (h x ((hiff x).mp hx)) i⟩

variable {Θ}

/-- Under `Θ i j = Θ j i`, linear independence of `Θ` is equivalent to nondegeneracy of the
bilinear map defined by `definingMatricesFromTheta Θ`. -/
theorem linearIndependent_iff_nondegenerate_of_symm (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) :
    LinearIndependent (ZMod 2) Θ ↔
      ∀ x : Fin m → ZMod 2,
        (∀ (y : Fin m → ZMod 2) (k : Fin d),
          x ⬝ᵥ (definingMatricesFromTheta Θ k *ᵥ y) = 0) → x = 0 := by
  rw [linearIndependent_iff_right_nondegenerate]
  have hsymmB : ∀ k : Fin d, (definingMatricesFromTheta Θ k)ᵀ = definingMatricesFromTheta Θ k :=
    fun k ↦ by ext i j; rw [Matrix.transpose_apply]; exact congrFun (hsymm i j) k
  have heq : ∀ (x y : Fin m → ZMod 2) (k : Fin d),
      x ⬝ᵥ (definingMatricesFromTheta Θ k *ᵥ y) =
        y ⬝ᵥ (definingMatricesFromTheta Θ k *ᵥ x) := fun x y k ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymmB k, dotProduct_comm]
  simp_rw [heq]

/-- Under `Θ i j = Θ j i`, linear independence of `Θ` is equivalent to
`(concatDefiningMatrices (definingMatricesFromTheta Θ)).rank = m`. -/
theorem linearIndependent_iff_rank_concatDefiningMatrices_of_symm
    (hsymm : ∀ i j : Fin m, Θ i j = Θ j i) :
    LinearIndependent (ZMod 2) Θ ↔
      (concatDefiningMatrices (definingMatricesFromTheta Θ)).rank = m := by
  let M := (concatDefiningMatrices (definingMatricesFromTheta Θ))ᵀ
  have hrank_ker : M.rank = m ↔ LinearMap.ker M.mulVecLin = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at h
    change M.rank + Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = m at h
    rw [← Submodule.finrank_eq_zero (R := ZMod 2)]; omega
  rw [← Matrix.rank_transpose, hrank_ker, LinearMap.ker_eq_bot', Fintype.linearIndependent_iff]
  have hmul : ∀ x : Fin m → ZMod 2, M.mulVecLin x = 0 ↔ ∑ i : Fin m, x i • Θ i = 0 := fun x ↦ by
    rw [Matrix.mulVecLin_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · ext j k; simpa [M, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        congrFun (hsymm j _) k, mul_comm] using congrFun hx (k, j)
    · ext ⟨k, j⟩; simpa [M, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        congrFun (hsymm j _) k, mul_comm] using congrFun (congrFun hx j) k
  exact ⟨fun h x hx ↦ funext (h x ((hmul x).mp hx)),
    fun h x hx i ↦ congrFun (h x ((hmul x).mpr hx)) i⟩

/-- `BAA` characterization of defining matrices via `altBinSubmodule m` and nondegeneracy. -/
theorem isDefiningMatrix_iff_altBinSubmodule_and_nondegenerate
    (Θ : Fin m → Matrix (Fin m) (Fin d) (ZMod 2)) :
    IsDefiningMatrix Θ ↔
      (∀ k : Fin d, definingMatricesFromTheta Θ k ∈ altBinSubmodule m) ∧
        ∀ x : Fin m → ZMod 2,
          (∀ (y : Fin m → ZMod 2) (k : Fin d),
            x ⬝ᵥ (definingMatricesFromTheta Θ k *ᵥ y) = 0) → x = 0 :=
  ⟨fun ⟨hdiag, hsymm, hli⟩ ↦ ⟨(diag_and_symm_iff_mem_altBinSubmodule Θ).mp ⟨hdiag, hsymm⟩,
    (linearIndependent_iff_nondegenerate_of_symm hsymm).mp hli⟩,
   fun ⟨hB, hnd⟩ ↦ by
    obtain ⟨hdiag, hsymm⟩ := (diag_and_symm_iff_mem_altBinSubmodule Θ).mpr hB
    exact ⟨hdiag, hsymm, (linearIndependent_iff_nondegenerate_of_symm hsymm).mpr hnd⟩⟩

/-- Rank form of the `BAA` characterization: every `B_k ∈ altBinSubmodule m` and
`rank [B_0 ... B_{d-1}] = m`. -/
theorem isDefiningMatrix_iff_altBinSubmodule_and_rank_eq
    (Θ : Fin m → Matrix (Fin m) (Fin d) (ZMod 2)) :
    IsDefiningMatrix Θ ↔
      (∀ k : Fin d, definingMatricesFromTheta Θ k ∈ altBinSubmodule m) ∧
        (concatDefiningMatrices (definingMatricesFromTheta Θ)).rank = m :=
  ⟨fun ⟨hdiag, hsymm, hli⟩ ↦ ⟨(diag_and_symm_iff_mem_altBinSubmodule Θ).mp ⟨hdiag, hsymm⟩,
    (linearIndependent_iff_rank_concatDefiningMatrices_of_symm hsymm).mp hli⟩,
   fun ⟨hB, hrk⟩ ↦ by
    obtain ⟨hdiag, hsymm⟩ := (diag_and_symm_iff_mem_altBinSubmodule Θ).mpr hB
    exact ⟨hdiag, hsymm, (linearIndependent_iff_rank_concatDefiningMatrices_of_symm hsymm).mpr hrk⟩⟩

/-- Block matrix representation of `λ_{(x₂, y₂)}` in terms of
`definingMatricesFromTheta (thetaBlock s)`. -/
theorem lambdaMap_eq_fromBlocks_definingMatrices
    {s : BinaryBiBraceStr ((Fin m → ZMod 2) × (Fin d → ZMod 2))}
    (hs : s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2)))
    (x₁ x₂ : Fin m → ZMod 2) (y₁ y₂ : Fin d → ZMod 2) :
    Sum.elim (s.lambdaMap (x₂, y₂) (x₁, y₁)).1 (s.lambdaMap (x₂, y₂) (x₁, y₁)).2 =
      Sum.elim x₁ y₁ ᵥ* Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) (ZMod 2))
        (Matrix.of fun j k ↦ (definingMatricesFromTheta (thetaBlock s) k *ᵥ x₂) j)
        0 (1 : Matrix (Fin d) (Fin d) (ZMod 2)) := by
  rw [lambdaMap_eq_thetaBilin hs, Matrix.vecMul_fromBlocks]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.vecMul_one, Matrix.vecMul_zero,
    add_zero]
  congr 1; ext k
  change y₁ k + thetaBilin s x₁ x₂ k =
    (x₁ ᵥ* Matrix.of fun j k ↦ (definingMatricesFromTheta (thetaBlock s) k *ᵥ x₂) j) k + y₁ k
  rw [add_comm (y₁ k), thetaBilin_eq_sum_thetaBlock, ← phiOfDefiningMatrix_apply,
    phiOfDefiningMatrix_eq_dotProduct_mulVec]
  rfl

end BAABridge

/-! ### 5. Counterexample to the index typo in the `BAA` theorem -/

/-- Counterexample at `m = 4, d = 1` corresponding to `B_0 = diag(J_2, 0_2)`: `Θ_0` and `Θ_1`
span the rank-2 hyperbolic pair while `Θ_2 = Θ_3 = 0`. -/
def thetaPrefixCounterexample : Fin 4 → Matrix (Fin 4) (Fin 1) (ZMod 2)
  | 0 => Matrix.of fun j _ ↦ if j = 1 then 1 else 0
  | 1 => Matrix.of fun j _ ↦ if j = 0 then 1 else 0
  | 2 => 0
  | 3 => 0

/-- `thetaPrefixCounterexample` satisfies `Θ i i = 0` for all `i : Fin 4`. -/
theorem thetaPrefixCounterexample_diag (i : Fin 4) : thetaPrefixCounterexample i i = 0 := by
  ext k; fin_cases i <;> fin_cases k <;> rfl

/-- `thetaPrefixCounterexample` satisfies `Θ i j = Θ j i` for all `i, j : Fin 4`. -/
theorem thetaPrefixCounterexample_symm (i j : Fin 4) :
    thetaPrefixCounterexample i j = thetaPrefixCounterexample j i := by
  ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- The binary bi-brace on `𝔽₂^4 × 𝔽₂^1` constructed from `thetaPrefixCounterexample`. -/
def thetaPrefixCounterexampleBrace : BinaryBiBraceStr ((Fin 4 → ZMod 2) × (Fin 1 → ZMod 2)) :=
  braceOfDefiningMatrix thetaPrefixCounterexample
    thetaPrefixCounterexample_diag thetaPrefixCounterexample_symm

/-- The length-`d` (`d = 1`) prefix `fun r : Fin 1 ↦ thetaPrefixCounterexample ⟨r.1, ...⟩` is
linearly independent over `ZMod 2`. -/
theorem thetaPrefixCounterexample_prefix_linearIndependent :
    LinearIndependent (ZMod 2) (fun r : Fin 1 ↦ thetaPrefixCounterexample ⟨r.1, by omega⟩) := by
  rw [Fintype.linearIndependent_iff]; intro c hc r; fin_cases r
  have h10 := congrFun (congrFun hc 1) 0
  have hval : thetaPrefixCounterexample 0 1 0 = 1 := rfl
  simpa [hval] using h10

/-- The full family `thetaPrefixCounterexample` (`i : Fin 4`) is NOT linearly independent. -/
theorem thetaPrefixCounterexample_not_linearIndependent :
    ¬ LinearIndependent (ZMod 2) thetaPrefixCounterexample := by
  rw [Fintype.linearIndependent_iff]; intro h
  have h0 := h (Pi.single 2 1) (by ext j k; fin_cases j <;> fin_cases k <;> rfl) 2
  simp at h0

/-- No binary bi-brace `s` with `s.socle = 0 ⊕ 𝔽₂^1` has `thetaBlock s = thetaPrefixCounterexample`.
-/
theorem thetaPrefixCounterexample_no_socle_brace :
    ¬ ∃ s : BinaryBiBraceStr ((Fin 4 → ZMod 2) × (Fin 1 → ZMod 2)),
      s.socle = LinearMap.range (LinearMap.inr (ZMod 2) (Fin 4 → ZMod 2) (Fin 1 → ZMod 2)) ∧
        thetaBlock s = thetaPrefixCounterexample := by
  rw [exists_brace_thetaBlock_eq_iff]; rintro ⟨_, _, hli⟩
  exact thetaPrefixCounterexample_not_linearIndependent hli

/-- In `thetaPrefixCounterexampleBrace`, `inlBasis 2 = (e_2, 0)` belongs to `socle` (and `ker(λ)`)
even though `inlBasis 2 ∉ 0 ⊕ 𝔽₂^1`. -/
theorem thetaPrefixCounterexample_inlBasis_two_mem_socle :
    inlBasis (m := 4) (d := 1) 2 ∈ thetaPrefixCounterexampleBrace.socle ∧
      thetaPrefixCounterexampleBrace.lambdaMap (inlBasis (m := 4) (d := 1) 2) =
        LinearEquiv.refl (ZMod 2) ((Fin 4 → ZMod 2) × (Fin 1 → ZMod 2)) ∧
      inlBasis (m := 4) (d := 1) 2 ∉
        LinearMap.range (LinearMap.inr (ZMod 2) (Fin 4 → ZMod 2) (Fin 1 → ZMod 2)) := by
  have hmem : inlBasis (m := 4) (d := 1) 2 ∈ thetaPrefixCounterexampleBrace.socle := by
    rw [inlBasis_apply, thetaPrefixCounterexampleBrace, mem_socle_braceOfDefiningMatrix_iff]
    ext j k; fin_cases j <;> fin_cases k <;> rfl
  refine ⟨hmem, (lambdaMap_eq_refl_iff_mem_socle _ _).mpr hmem, fun hnot ↦ ?_⟩
  have h2 := congrFun (mem_range_inr_iff.mp hnot) 2
  simp [inlBasis_apply] at h2

/-! ### 6. Concrete `4 × 16` defining-matrix example -/

/-- The four `4 × 4` alternating defining matrices `(B_1, B_2, B_3, B_4)` of the concrete
`8`-dimensional binary bi-brace example on `𝔽₂^4 ⊕ 𝔽₂^4`. -/
def ex56B : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)
  | 0 => Matrix.of ![![0, 0, 1, 1], ![0, 0, 1, 0], ![1, 1, 0, 1], ![1, 0, 1, 0]]
  | 1 => Matrix.of ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 0, 0]]
  | 2 => Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 0]]
  | 3 => Matrix.of ![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]

/-- The `4 × 16` defining matrix `Θ = [Θ_1 Θ_2 Θ_3 Θ_4]` associated to `ex56B`. -/
def ex56Theta : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) := thetaFromDefiningMatrices ex56B

/-- Explicit block entries of `ex56Theta` matching `[Θ_1 Θ_2 Θ_3 Θ_4]`. -/
theorem ex56Theta_eq_blocks :
    ex56Theta 0 = Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 1], ![1, 0, 1, 1]] ∧
    ex56Theta 1 = Matrix.of ![![0, 0, 0, 1], ![0, 0, 0, 0], ![1, 1, 1, 1], ![0, 1, 1, 1]] ∧
    ex56Theta 2 = Matrix.of ![![1, 0, 0, 1], ![1, 1, 1, 1], ![0, 0, 0, 0], ![1, 0, 0, 1]] ∧
    ex56Theta 3 = Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 0, 0, 1], ![0, 0, 0, 0]] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j k <;> fin_cases j <;> fin_cases k <;> rfl

/-- `ex56Theta` satisfies all three defining-matrix conditions (`IsDefiningMatrix ex56Theta`). -/
theorem isDefiningMatrix_ex56Theta : IsDefiningMatrix ex56Theta := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
  · ext k; fin_cases i <;> fin_cases k <;> rfl
  · ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · rw [Fintype.linearIndependent_iff]; intro c hc
    have hrow : ∀ j : Fin 4,
        c 0 * ex56Theta 0 j 0 + c 1 * ex56Theta 1 j 0 + c 2 * ex56Theta 2 j 0 +
          c 3 * ex56Theta 3 j 0 = 0 := fun j ↦ by
      simpa [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_four] using
        congrFun (congrFun hc j) 0
    have h2 : c 2 = 0 := by simpa [ex56Theta, ex56B] using hrow 1
    have h3 : c 3 = 0 := by simpa [ex56Theta, ex56B, h2] using hrow 0
    have h0 : c 0 = 0 := by simpa [ex56Theta, ex56B, h2] using hrow 3
    have h1 : c 1 = 0 := by simpa [ex56Theta, ex56B, h0, h3] using hrow 2
    intro i; fin_cases i <;> assumption

/-- The concrete `8`-dimensional binary bi-brace on `𝔽₂^4 ⊕ 𝔽₂^4` determined by `ex56Theta`. -/
def ex56Brace : BinaryBiBraceStr ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) :=
  braceOfDefiningMatrix ex56Theta isDefiningMatrix_ex56Theta.1 isDefiningMatrix_ex56Theta.2.1

/-- The socle of `ex56Brace` equals `0 ⊕ 𝔽₂^4`. -/
theorem ex56Brace_socle :
    ex56Brace.socle =
      LinearMap.range (LinearMap.inr (ZMod 2) (Fin 4 → ZMod 2) (Fin 4 → ZMod 2)) :=
  (socle_braceOfDefiningMatrix_eq_range_inr_iff ex56Theta
    isDefiningMatrix_ex56Theta.1 isDefiningMatrix_ex56Theta.2.1).mpr
    isDefiningMatrix_ex56Theta.2.2

/-- The defining-matrix blocks of `ex56Brace` recover `ex56Theta`. -/
theorem thetaBlock_ex56Brace : thetaBlock ex56Brace = ex56Theta :=
  thetaBlock_braceOfDefiningMatrix ex56Theta
    isDefiningMatrix_ex56Theta.1 isDefiningMatrix_ex56Theta.2.1

end Papers.arxiv_2404_09315
