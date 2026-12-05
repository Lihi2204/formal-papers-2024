module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Rane, "Joint spectrum of matrix and
   operator tuples on spaces over bi complex numbers", arXiv:2409.09038 (v1),
   https://arxiv.org/abs/2409.09038v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09038.BicomplexAlgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Bicomplex Operators, Bicomplex Adjoints, and Infinite-Dimensional Hilbert Models

Formalization of bounded `BC`-linear operator decomposition, bicomplex adjoints, and
infinite-dimensional canonical bicomplex Hilbert space models (`lp (fun _ : ℕ ↦ BC) 2`,
`BicomplexHilbertSum H₁ H₂`, and `WithLp 2 (H₁ × H₂)`) from Akshay Rane, *Joint spectrum of matrix
and operator tuples on spaces over bi complex numbers* (`arXiv:2409.09038v1`, Sections 1 and 3).

## Main declarations

- `idemOp₁`, `idemOp₂`, `idemAssemble`, `idemLift₁`, `idemLift₂`, `bcOperatorEquiv`: idempotent
  decomposition `T = e₁ T₁ + e₂ T₂` of bounded `BC`-linear operators and algebra isomorphism
  `H →L[BC] H ≃ₐ[ℂ] (H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂)`.
- `conj_idemEquivProdL2_eq_blockOp`, `opNorm_restrictScalars_eq_max`, `isUnit_iff_idemOp`,
  `exists_restrictScalars_eq_iff_comm_idemProj₁`, `isUnit_iff_isUnit_restrictScalars`: block
  conjugation, operator norm, and unit criteria.
- `bcAdjoint`, `bcInner_bcAdjoint_right`, `eq_bcAdjoint_iff`, `bcAdjoint_idem_decomp`: bicomplex
  adjoint `T^*` and its idempotent decomposition `T^* = e₁ T₁^* + e₂ T₂^*`.
- `instBicomplexHilbertSpaceLp2`, `BicomplexHilbertSum`, `instBicomplexHilbertSpaceBicomplexSum`,
  `instBicomplexHilbertSpaceProdL2`: canonical sequence and direct-sum bicomplex Hilbert spaces.
- `bicomplex_algebra_witness`, `bicomplex_euclidean_witness`, `bicomplex_infinite_dim_witness`:
  non-degenerate algebraic, finite-dimensional, and infinite-dimensional witnesses.

## Source correspondence

- Section 1 (`arXiv:2409.09038v1`): Definition 1.1 (`bcAdjoint`) and `T^* = e₁ T₁^* + e₂ T₂^*`
  (`bcAdjoint_idem_decomp`).
- Section 3 (`arXiv:2409.09038v1`): idempotent decomposition `T_j = e₁ T_j' + e₂ T_j''`
  (`bcOperator_idem_decomp`) and Hilbert direct sums `H₁ ⊕ H₂` (`BicomplexHilbertSum`).

## Formalization Notes

Typographical formula slips in the preprint are handled silently in the formal definitions: the
adjoint domain in Definition 1.1 is `T : H₁ → H₂` (`bcAdjoint`), and the Euclidean norm on
`BicomplexHilbertSum` carries the outer square root (`bicomplexSum_norm_eq`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_09038

/-! ### Bounded `BC`-Linear Operators, Idempotent Splitting, and Bicomplex Adjoint -/

section BicomplexOperators

section SingleSpaceOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Module BC H] [IsScalarTower ℂ BC H] [BicomplexHilbertSpace H]

/-- Restriction of a bounded `BC`-linear operator `T : H →L[BC] H` to `H₁ = idemSubspace₁ H`. -/
def idemOp₁ (T : H →L[BC] H) : idemSubspace₁ H →L[ℂ] idemSubspace₁ H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨T u.1, by rw [mem_idemSubspace₁_iff, ← T.map_smul,
        (mem_idemSubspace₁_iff u.1).mp u.2]⟩
      map_add' := fun u v ↦ Subtype.ext (T.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (by
        change T (c • u.1) = c • T u.1
        rw [← smul_one_smul BC c u.1, T.map_smul, smul_one_smul]) }
    ‖T.restrictScalars ℂ‖ (fun u ↦ (T.restrictScalars ℂ).le_opNorm u.1)

/-- Restriction of a bounded `BC`-linear operator `T : H →L[BC] H` to `H₂ = idemSubspace₂ H`. -/
def idemOp₂ (T : H →L[BC] H) : idemSubspace₂ H →L[ℂ] idemSubspace₂ H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨T u.1, by rw [mem_idemSubspace₂_iff, ← T.map_smul,
        (mem_idemSubspace₂_iff u.1).mp u.2]⟩
      map_add' := fun u v ↦ Subtype.ext (T.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (by
        change T (c • u.1) = c • T u.1
        rw [← smul_one_smul BC c u.1, T.map_smul, smul_one_smul]) }
    ‖T.restrictScalars ℂ‖ (fun u ↦ (T.restrictScalars ℂ).le_opNorm u.1)

variable (H) in
/-- Assemble a bounded `BC`-linear operator from `ℂ`-linear operators on `H₁` and `H₂`. -/
def idemAssemble (T₁ : idemSubspace₁ H →L[ℂ] idemSubspace₁ H)
    (T₂ : idemSubspace₂ H →L[ℂ] idemSubspace₂ H) : H →L[BC] H where
  toFun x := (T₁ ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ : H) +
    (T₂ ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ : H)
  map_add' x y := by
    rw [show (⟨e₁ • (x + y), e₁_smul_mem_idemSubspace₁ (x + y)⟩ : idemSubspace₁ H) =
        ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ + ⟨e₁ • y, e₁_smul_mem_idemSubspace₁ y⟩ from
      Subtype.ext (smul_add e₁ x y),
      show (⟨e₂ • (x + y), e₂_smul_mem_idemSubspace₂ (x + y)⟩ : idemSubspace₂ H) =
        ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ + ⟨e₂ • y, e₂_smul_mem_idemSubspace₂ y⟩ from
      Subtype.ext (smul_add e₂ x y), T₁.map_add, T₂.map_add]
    simp only [Submodule.coe_add]; abel
  map_smul' α x := by
    have h1 : (⟨e₁ • (α • x), e₁_smul_mem_idemSubspace₁ (α • x)⟩ : idemSubspace₁ H) =
        idem₁ α • ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ := Subtype.ext (by
      change e₁ • (α • x) = idem₁ α • (e₁ • x)
      rw [← smul_assoc, smul_eq_mul, e₁_mul_eq α, smul_assoc])
    have h2 : (⟨e₂ • (α • x), e₂_smul_mem_idemSubspace₂ (α • x)⟩ : idemSubspace₂ H) =
        idem₂ α • ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ := Subtype.ext (by
      change e₂ • (α • x) = idem₂ α • (e₂ • x)
      rw [← smul_assoc, smul_eq_mul, e₂_mul_eq α, smul_assoc])
    rw [h1, h2, T₁.map_smul, T₂.map_smul]; simp only [RingHom.id_apply, SetLike.val_smul]
    set u₁ : H := (T₁ ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ : H)
    set u₂ : H := (T₂ ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ : H)
    have hu₁ : e₁ • u₁ = u₁ := (mem_idemSubspace₁_iff u₁).mp (T₁ _).2
    have hu₂ : e₂ • u₂ = u₂ := (mem_idemSubspace₂_iff u₂).mp (T₂ _).2
    rw [smul_add, show α • u₁ = idem₁ α • u₁ by
        rw [← hu₁, ← smul_assoc, smul_eq_mul, mul_e₁_eq, smul_assoc],
      show α • u₂ = idem₂ α • u₂ by
        rw [← hu₂, ← smul_assoc, smul_eq_mul, mul_e₂_eq, smul_assoc]]
  cont := (continuous_subtype_val.comp (T₁.continuous.comp
    ((continuous_const_smul e₁).subtype_mk (fun x ↦ e₁_smul_mem_idemSubspace₁ x)))).add
    (continuous_subtype_val.comp (T₂.continuous.comp
      ((continuous_const_smul e₂).subtype_mk (fun x ↦ e₂_smul_mem_idemSubspace₂ x))))

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
@[simp, grind =] theorem idemOp₁_apply (T : H →L[BC] H) (u : idemSubspace₁ H) :
    (idemOp₁ T u : H) = T u.1 := rfl
omit [CompleteSpace H] [BicomplexHilbertSpace H] in
@[simp, grind =] theorem idemOp₂_apply (T : H →L[BC] H) (u : idemSubspace₂ H) :
    (idemOp₂ T u : H) = T u.1 := rfl
@[simp, grind =] theorem idemAssemble_apply (T₁ : idemSubspace₁ H →L[ℂ] idemSubspace₁ H)
    (T₂ : idemSubspace₂ H →L[ℂ] idemSubspace₂ H) (x : H) :
    idemAssemble H T₁ T₂ x = (T₁ ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ : H) +
      (T₂ ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ : H) := rfl
@[simp, grind =] theorem idemOp₁_idemAssemble (T₁ : idemSubspace₁ H →L[ℂ] idemSubspace₁ H)
    (T₂ : idemSubspace₂ H →L[ℂ] idemSubspace₂ H) : idemOp₁ (idemAssemble H T₁ T₂) = T₁ := by
  ext u : 2; change (T₁ ⟨e₁ • u.1, _⟩ : H) + (T₂ ⟨e₂ • u.1, _⟩ : H) = (T₁ u : H)
  rw [show (⟨e₁ • u.1, e₁_smul_mem_idemSubspace₁ u.1⟩ : idemSubspace₁ H) = u from
      Subtype.ext ((mem_idemSubspace₁_iff u.1).mp u.2),
    show (⟨e₂ • u.1, e₂_smul_mem_idemSubspace₂ u.1⟩ : idemSubspace₂ H) = 0 from
      Subtype.ext (e₂_smul_eq_zero_of_mem_idemSubspace₁ u.2),
    map_zero, ZeroMemClass.coe_zero, add_zero]
@[simp, grind =] theorem idemOp₂_idemAssemble (T₁ : idemSubspace₁ H →L[ℂ] idemSubspace₁ H)
    (T₂ : idemSubspace₂ H →L[ℂ] idemSubspace₂ H) : idemOp₂ (idemAssemble H T₁ T₂) = T₂ := by
  ext u : 2; change (T₁ ⟨e₁ • u.1, _⟩ : H) + (T₂ ⟨e₂ • u.1, _⟩ : H) = (T₂ u : H)
  rw [show (⟨e₁ • u.1, e₁_smul_mem_idemSubspace₁ u.1⟩ : idemSubspace₁ H) = 0 from
      Subtype.ext (e₁_smul_eq_zero_of_mem_idemSubspace₂ u.2),
    show (⟨e₂ • u.1, e₂_smul_mem_idemSubspace₂ u.1⟩ : idemSubspace₂ H) = u from
      Subtype.ext ((mem_idemSubspace₂_iff u.1).mp u.2),
    map_zero, ZeroMemClass.coe_zero, zero_add]
@[simp, grind =] theorem idemAssemble_idemOp (T : H →L[BC] H) :
    idemAssemble H (idemOp₁ T) (idemOp₂ T) = T := by
  ext x; rw [idemAssemble_apply, idemOp₁_apply, idemOp₂_apply, ← T.map_add, ← add_smul,
    e₁_add_e₂, one_smul]

variable (H) in
/-- Extension of an operator on `idemSubspace₁ H` to `H` by zero on `idemSubspace₂ H`. -/
def idemLift₁ (T₁ : idemSubspace₁ H →L[ℂ] idemSubspace₁ H) : H →L[BC] H := idemAssemble H T₁ 0

variable (H) in
/-- Extension of an operator on `idemSubspace₂ H` to `H` by zero on `idemSubspace₁ H`. -/
def idemLift₂ (T₂ : idemSubspace₂ H →L[ℂ] idemSubspace₂ H) : H →L[BC] H := idemAssemble H 0 T₂

/-- Idempotent operator decomposition `T = e₁ • T₁ + e₂ • T₂`. -/
theorem bcOperator_idem_decomp (T : H →L[BC] H) :
    T = e₁ • idemLift₁ H (idemOp₁ T) + e₂ • idemLift₂ H (idemOp₂ T) := by
  ext x; simp only [add_apply, smul_apply, idemLift₁, idemLift₂, idemAssemble_apply, zero_apply,
    ZeroMemClass.coe_zero, add_zero, zero_add, idemOp₁_apply, idemOp₂_apply]
  rw [← T.map_smul, ← T.map_smul, ← smul_assoc, smul_eq_mul, e₁_mul_self, ← smul_assoc,
    smul_eq_mul, e₂_mul_self, ← T.map_add, ← add_smul, e₁_add_e₂, one_smul]

variable (H) in
/-- Canonical `ℂ`-algebra isomorphism decomposing `H →L[BC] H` into pairs of operators on
`idemSubspace₁ H` and `idemSubspace₂ H`. -/
def bcOperatorEquiv :
    (H →L[BC] H) ≃ₐ[ℂ]
      (↥(idemSubspace₁ H) →L[ℂ] ↥(idemSubspace₁ H)) ×
        (↥(idemSubspace₂ H) →L[ℂ] ↥(idemSubspace₂ H)) where
  toFun T := (idemOp₁ T, idemOp₂ T)
  invFun p := idemAssemble H p.1 p.2
  left_inv T := idemAssemble_idemOp T
  right_inv p := Prod.ext (idemOp₁_idemAssemble p.1 p.2) (idemOp₂_idemAssemble p.1 p.2)
  map_mul' S T := by ext u : 3 <;> rfl
  map_add' S T := by ext u : 3 <;> rfl
  commutes' c := by ext u : 3 <;> · change (c • u.1) = ((c • u).1); rfl

/-- Conjugating `T.restrictScalars ℂ` by `idemEquivProdL2 H` yields the block-diagonal operator
`blockOp (idemOp₁ T) 0 0 (idemOp₂ T)`. -/
theorem conj_idemEquivProdL2_eq_blockOp (T : H →L[BC] H) :
    (idemEquivProdL2 H).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        T.restrictScalars ℂ ∘L
        (idemEquivProdL2 H).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.blockOp (idemOp₁ T) 0 0 (idemOp₂ T) := by
  ext p; apply WithLp.ofLp_injective 2
  have h11 : e₁ • T p.fst.1 = T p.fst.1 := by
    rw [← T.map_smul, (mem_idemSubspace₁_iff p.fst.1).mp p.fst.2]
  have h12 : e₁ • T p.snd.1 = 0 := by
    rw [← T.map_smul, e₁_smul_eq_zero_of_mem_idemSubspace₂ p.snd.2, T.map_zero]
  have h21 : e₂ • T p.fst.1 = 0 := by
    rw [← T.map_smul, e₂_smul_eq_zero_of_mem_idemSubspace₁ p.fst.2, T.map_zero]
  have h22 : e₂ • T p.snd.1 = T p.snd.1 := by
    rw [← T.map_smul, (mem_idemSubspace₂_iff p.snd.1).mp p.snd.2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.blockOp_apply, zero_apply, add_zero, zero_add, WithLp.ofLp_toLp]
  ext
  · change e₁ • T (p.fst.1 + p.snd.1) = T p.fst.1; rw [T.map_add, smul_add, h11, h12, add_zero]
  · change e₂ • T (p.fst.1 + p.snd.1) = T p.snd.1; rw [T.map_add, smul_add, h21, h22, zero_add]

/-- Operator norm identity `‖T.restrictScalars ℂ‖ = max ‖idemOp₁ T‖ ‖idemOp₂ T‖`. -/
theorem opNorm_restrictScalars_eq_max (T : H →L[BC] H) :
    ‖T.restrictScalars ℂ‖ = max ‖idemOp₁ T‖ ‖idemOp₂ T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (T.restrictScalars ℂ x)),
      ← Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg x))]
    apply Real.sqrt_le_sqrt
    change ‖T x‖ ^ 2 ≤ (max ‖idemOp₁ T‖ ‖idemOp₂ T‖ * ‖x‖) ^ 2
    rw [norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq (T x), ← T.map_smul, ← T.map_smul]
    have h1n : ‖T (e₁ • x)‖ ≤ ‖idemOp₁ T‖ * ‖e₁ • x‖ := by
      simpa [idemOp₁_apply] using (idemOp₁ T).le_opNorm ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩
    have h2n : ‖T (e₂ • x)‖ ≤ ‖idemOp₂ T‖ * ‖e₂ • x‖ := by
      simpa [idemOp₂_apply] using (idemOp₂ T).le_opNorm ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩
    have h1sq : ‖T (e₁ • x)‖ ^ 2 ≤ max ‖idemOp₁ T‖ ‖idemOp₂ T‖ ^ 2 * ‖e₁ • x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1n 2).trans
        (by rw [mul_pow]; gcongr; exact le_max_left _ _)
    have h2sq : ‖T (e₂ • x)‖ ^ 2 ≤ max ‖idemOp₁ T‖ ‖idemOp₂ T‖ ^ 2 * ‖e₂ • x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h2n 2).trans
        (by rw [mul_pow]; gcongr; exact le_max_right _ _)
    rw [mul_pow, norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq x]; linarith
  · apply max_le <;> refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦
      (T.restrictScalars ℂ).le_opNorm u.1

/-- Invertibility criterion `IsUnit T ↔ IsUnit (idemOp₁ T) ∧ IsUnit (idemOp₂ T)`. -/
theorem isUnit_iff_idemOp (T : H →L[BC] H) :
    IsUnit T ↔ IsUnit (idemOp₁ T) ∧ IsUnit (idemOp₂ T) := by
  rw [← MulEquiv.isUnit_map (bcOperatorEquiv H).toMulEquiv (x := T)]
  exact Prod.isUnit_iff

/-- A bounded `ℂ`-linear operator lifts to `H →L[BC] H` iff it commutes with `idemProj₁ H`. -/
theorem exists_restrictScalars_eq_iff_comm_idemProj₁ (S : H →L[ℂ] H) :
    (∃ T : H →L[BC] H, T.restrictScalars ℂ = S) ↔ S ∘L idemProj₁ H = idemProj₁ H ∘L S := by
  constructor
  · rintro ⟨T, rfl⟩; ext x; simp [T.map_smul]
  · intro hcomm
    have he1 : ∀ x : H, S (e₁ • x) = e₁ • S x := fun x ↦ by
      simpa [ContinuousLinearMap.comp_apply, idemProj₁_apply] using DFunLike.congr_fun hcomm x
    have he2 : ∀ x : H, S (e₂ • x) = e₂ • S x := fun x ↦ by
      have hx : ∀ y : H, e₂ • y = y - e₁ • y := fun y ↦ by
        have hs : e₁ • y + e₂ • y = y := by rw [← add_smul, e₁_add_e₂, one_smul]
        calc e₂ • y = (e₁ • y + e₂ • y) - e₁ • y := by abel
          _ = y - e₁ • y := by rw [hs]
      rw [hx x, hx (S x), map_sub, he1]
    refine ⟨{
      toFun := S, map_add' := S.map_add, cont := S.continuous
      map_smul' := fun α x ↦ by
        simp only [RingHom.id_apply]
        calc S (α • x) = S (idem₁ α • (e₁ • x) + idem₂ α • (e₂ • x)) := by
              conv_lhs => rw [bc_idem_decomp α, add_smul, smul_assoc, smul_assoc]
          _ = idem₁ α • (e₁ • S x) + idem₂ α • (e₂ • S x) := by
              rw [S.map_add, S.map_smul, S.map_smul, he1, he2]
          _ = α • S x := by
              conv_rhs => rw [bc_idem_decomp α, add_smul, smul_assoc, smul_assoc] }, rfl⟩

/-- Invertibility in `H →L[BC] H` coincides with invertibility of `T.restrictScalars ℂ`. -/
theorem isUnit_iff_isUnit_restrictScalars (T : H →L[BC] H) :
    IsUnit T ↔ IsUnit (T.restrictScalars ℂ) := by
  constructor
  · rintro ⟨u, hu⟩
    have hmul : (u : H →L[BC] H).restrictScalars ℂ * (↑u⁻¹ : H →L[BC] H).restrictScalars ℂ = 1 := by
      ext x; exact DFunLike.congr_fun u.mul_inv x
    have hinv : (↑u⁻¹ : H →L[BC] H).restrictScalars ℂ * (u : H →L[BC] H).restrictScalars ℂ = 1 := by
      ext x; exact DFunLike.congr_fun u.inv_mul x
    exact ⟨⟨(u : H →L[BC] H).restrictScalars ℂ, (↑u⁻¹ : H →L[BC] H).restrictScalars ℂ,
      hmul, hinv⟩, congrArg (ContinuousLinearMap.restrictScalars ℂ) hu⟩
  · rintro ⟨u, hu⟩
    have hUcomm : (↑u⁻¹ : H →L[ℂ] H) ∘L idemProj₁ H = idemProj₁ H ∘L (↑u⁻¹ : H →L[ℂ] H) := by
      have hTcomm : (u : H →L[ℂ] H) ∘L idemProj₁ H = idemProj₁ H ∘L (u : H →L[ℂ] H) := by
        rw [hu]; ext x; simp [T.map_smul]
      calc (↑u⁻¹ : H →L[ℂ] H) ∘L idemProj₁ H
          = (↑u⁻¹ : H →L[ℂ] H) ∘L idemProj₁ H ∘L ((u : H →L[ℂ] H) * (↑u⁻¹ : H →L[ℂ] H)) := by
            rw [u.mul_inv]; rfl
        _ = ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) ∘L idemProj₁ H ∘L (↑u⁻¹ : H →L[ℂ] H) := by
            change (↑u⁻¹ : H →L[ℂ] H) ∘L (idemProj₁ H ∘L (u : H →L[ℂ] H)) ∘L (↑u⁻¹ : H →L[ℂ] H) = _
            rw [← hTcomm]; rfl
        _ = idemProj₁ H ∘L (↑u⁻¹ : H →L[ℂ] H) := by rw [u.inv_mul]; rfl
    obtain ⟨U, hU⟩ := (exists_restrictScalars_eq_iff_comm_idemProj₁ (↑u⁻¹ : H →L[ℂ] H)).mpr hUcomm
    refine ⟨⟨T, U, ?_, ?_⟩, rfl⟩
    · ext x
      have h1 : (u : H →L[ℂ] H) ((↑u⁻¹ : H →L[ℂ] H) x) = x := DFunLike.congr_fun u.mul_inv x
      change (T.restrictScalars ℂ) ((U.restrictScalars ℂ) x) = x; rw [← hu, hU]; exact h1
    · ext x
      have h1 : (↑u⁻¹ : H →L[ℂ] H) ((u : H →L[ℂ] H) x) = x := DFunLike.congr_fun u.inv_mul x
      change (U.restrictScalars ℂ) ((T.restrictScalars ℂ) x) = x; rw [← hu, hU]; exact h1

end SingleSpaceOperators

section BicomplexAdjoint

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [Module BC H₁] [IsScalarTower ℂ BC H₁] [BicomplexHilbertSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [Module BC H₂] [IsScalarTower ℂ BC H₂] [BicomplexHilbertSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
  [Module BC H₃] [IsScalarTower ℂ BC H₃] [BicomplexHilbertSpace H₃]

/-- Bicomplex adjoint operator `T^* : H₂ →L[BC] H₁` satisfying
`bcInner (T x) y = bcInner x (T^* y)`. -/
def bcAdjoint (T : H₁ →L[BC] H₂) : H₂ →L[BC] H₁ where
  toFun := (T.restrictScalars ℂ).adjoint
  map_add' := (T.restrictScalars ℂ).adjoint.map_add
  map_smul' α y := by
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_starConj_smul_left α]
    have h1 : (T.restrictScalars ℂ) (starConj α • x) = starConj α • (T.restrictScalars ℂ) x :=
      T.map_smul (starConj α) x
    rw [← h1, ← ContinuousLinearMap.adjoint_inner_right, inner_starConj_smul_left]; rfl
  cont := (T.restrictScalars ℂ).adjoint.continuous

@[simp, grind =] theorem restrictScalars_bcAdjoint (T : H₁ →L[BC] H₂) :
    (bcAdjoint T).restrictScalars ℂ = (T.restrictScalars ℂ).adjoint := rfl
@[simp, grind =] theorem bcAdjoint_apply (T : H₁ →L[BC] H₂) (y : H₂) :
    bcAdjoint T y = (T.restrictScalars ℂ).adjoint y := rfl

private lemma idem₁_bcInner_eq_two_mul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Module BC K] [IsScalarTower ℂ BC K] [BicomplexHilbertSpace K] (u v : K) :
    idem₁ (bcInner u v) = 2 * ⟪e₁ • v, e₁ • u⟫_ℂ := by
  rw [inner_eq_bcInner, bcInner_e₁_left, bcInner_e₁_right]
  simp only [map_mul, idem₁_e₁, idem₂_e₁]; ring

private lemma idem₂_bcInner_eq_two_mul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Module BC K] [IsScalarTower ℂ BC K] [BicomplexHilbertSpace K] (u v : K) :
    idem₂ (bcInner u v) = 2 * ⟪e₂ • v, e₂ • u⟫_ℂ := by
  rw [inner_eq_bcInner, bcInner_e₂_left, bcInner_e₂_right]
  simp only [map_mul, idem₁_e₂, idem₂_e₂]; ring

/-- Defining identity `⟨T x, y⟩ = ⟨x, bcAdjoint T y⟩` for the bicomplex adjoint. -/
theorem bcInner_bcAdjoint_right (T : H₁ →L[BC] H₂) (x : H₁) (y : H₂) :
    bcInner (T x) y = bcInner x (bcAdjoint T y) := by
  apply bc_idem_ext
  · rw [idem₁_bcInner_eq_two_mul, idem₁_bcInner_eq_two_mul, ← T.map_smul,
      ← (bcAdjoint T).map_smul]
    change 2 * ⟪e₁ • y, (T.restrictScalars ℂ) (e₁ • x)⟫_ℂ =
      2 * ⟪(T.restrictScalars ℂ).adjoint (e₁ • y), e₁ • x⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
  · rw [idem₂_bcInner_eq_two_mul, idem₂_bcInner_eq_two_mul, ← T.map_smul,
      ← (bcAdjoint T).map_smul]
    change 2 * ⟪e₂ • y, (T.restrictScalars ℂ) (e₂ • x)⟫_ℂ =
      2 * ⟪(T.restrictScalars ℂ).adjoint (e₂ • y), e₂ • x⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]

/-- Symmetrized identity `⟨bcAdjoint T y, x⟩ = ⟨y, T x⟩`. -/
theorem bcInner_bcAdjoint_left (T : H₁ →L[BC] H₂) (x : H₁) (y : H₂) :
    bcInner (bcAdjoint T y) x = bcInner y (T x) := by
  rw [bcInner_symm, ← bcInner_bcAdjoint_right, ← bcInner_symm]

/-- Characterization of `bcAdjoint T` via `∀ x y, ⟨T x, y⟩ = ⟨x, S y⟩`. -/
theorem eq_bcAdjoint_iff (T : H₁ →L[BC] H₂) (S : H₂ →L[BC] H₁) :
    S = bcAdjoint T ↔ ∀ (x : H₁) (y : H₂), bcInner (T x) y = bcInner x (S y) := by
  constructor
  · rintro rfl; exact bcInner_bcAdjoint_right T
  · intro h; ext y; exact sub_eq_zero.mp ((bcInner_self_eq_zero_iff _).mp
      (by rw [bcInner_sub_right, ← h, ← bcInner_bcAdjoint_right, sub_self]))

@[simp, grind =] theorem bcAdjoint_bcAdjoint (T : H₁ →L[BC] H₂) : bcAdjoint (bcAdjoint T) = T := by
  symm; rw [eq_bcAdjoint_iff]; intro x y; exact bcInner_bcAdjoint_left T y x
@[simp, grind =] theorem bcAdjoint_zero : bcAdjoint (0 : H₁ →L[BC] H₂) = 0 := by
  symm; rw [eq_bcAdjoint_iff]; simp
@[simp, grind =] theorem bcAdjoint_id : bcAdjoint (ContinuousLinearMap.id BC H₁) =
    ContinuousLinearMap.id BC H₁ := by symm; rw [eq_bcAdjoint_iff]; simp
@[simp, grind =] theorem bcAdjoint_one : bcAdjoint (1 : H₁ →L[BC] H₁) = 1 := bcAdjoint_id
@[simp, grind =] theorem bcAdjoint_add (S T : H₁ →L[BC] H₂) :
    bcAdjoint (S + T) = bcAdjoint S + bcAdjoint T := by
  symm; rw [eq_bcAdjoint_iff]; intro x y
  simp [bcInner_add_left, bcInner_add_right, bcInner_bcAdjoint_right]
@[simp, grind =] theorem bcAdjoint_neg (T : H₁ →L[BC] H₂) : bcAdjoint (-T) = -bcAdjoint T := by
  symm; rw [eq_bcAdjoint_iff]; intro x y; simp [bcInner_bcAdjoint_right]
@[simp, grind =] theorem bcAdjoint_sub (S T : H₁ →L[BC] H₂) :
    bcAdjoint (S - T) = bcAdjoint S - bcAdjoint T := by
  rw [sub_eq_add_neg, bcAdjoint_add, bcAdjoint_neg, sub_eq_add_neg]
@[simp, grind =] theorem bcAdjoint_smul (α : BC) (T : H₁ →L[BC] H₂) :
    bcAdjoint (α • T) = starConj α • bcAdjoint T := by
  symm; rw [eq_bcAdjoint_iff]; intro x y
  rw [smul_apply, smul_apply, bcInner_smul_left, bcInner_smul_right, starConj_involutive,
    bcInner_bcAdjoint_right]
@[simp, grind =] theorem bcAdjoint_smul_complex (c : ℂ) (T : H₁ →L[BC] H₂) :
    bcAdjoint (c • T) = star c • bcAdjoint T := by
  symm; rw [eq_bcAdjoint_iff]; intro x y
  rw [smul_apply, smul_apply, ← smul_one_smul BC c (T x),
    ← smul_one_smul BC (star c) (bcAdjoint T y), bcInner_smul_left, bcInner_smul_right,
    starConj_complex_smul, map_one, star_star, bcInner_bcAdjoint_right]
@[simp, grind =] theorem bcAdjoint_comp (S : H₂ →L[BC] H₃) (T : H₁ →L[BC] H₂) :
    bcAdjoint (S ∘L T) = bcAdjoint T ∘L bcAdjoint S := by
  symm; rw [eq_bcAdjoint_iff]; intro x y; simp [bcInner_bcAdjoint_right]
@[simp, grind =] theorem idemOp₁_bcAdjoint (T : H₁ →L[BC] H₁) :
    idemOp₁ (bcAdjoint T) = (idemOp₁ T).adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff (idemOp₁ (bcAdjoint T)) (idemOp₁ T)).mpr fun u v ↦ ?_
  change ⟪(T.restrictScalars ℂ).adjoint u.1, v.1⟫_ℂ = ⟪u.1, (T.restrictScalars ℂ) v.1⟫_ℂ
  exact ContinuousLinearMap.adjoint_inner_left (T.restrictScalars ℂ) v.1 u.1
@[simp, grind =] theorem idemOp₂_bcAdjoint (T : H₁ →L[BC] H₁) :
    idemOp₂ (bcAdjoint T) = (idemOp₂ T).adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff (idemOp₂ (bcAdjoint T)) (idemOp₂ T)).mpr fun u v ↦ ?_
  change ⟪(T.restrictScalars ℂ).adjoint u.1, v.1⟫_ℂ = ⟪u.1, (T.restrictScalars ℂ) v.1⟫_ℂ
  exact ContinuousLinearMap.adjoint_inner_left (T.restrictScalars ℂ) v.1 u.1
@[simp, grind =] theorem bcAdjoint_idemAssemble (T₁ : idemSubspace₁ H₁ →L[ℂ] idemSubspace₁ H₁)
    (T₂ : idemSubspace₂ H₁ →L[ℂ] idemSubspace₂ H₁) :
    bcAdjoint (idemAssemble H₁ T₁ T₂) = idemAssemble H₁ T₁.adjoint T₂.adjoint := by
  apply (bcOperatorEquiv H₁).injective; ext u : 3
  · change (idemOp₁ (bcAdjoint (idemAssemble H₁ T₁ T₂)) u : H₁) =
      (idemOp₁ (idemAssemble H₁ T₁.adjoint T₂.adjoint) u : H₁)
    rw [idemOp₁_bcAdjoint, idemOp₁_idemAssemble, idemOp₁_idemAssemble]
  · change (idemOp₂ (bcAdjoint (idemAssemble H₁ T₁ T₂)) u : H₁) =
      (idemOp₂ (idemAssemble H₁ T₁.adjoint T₂.adjoint) u : H₁)
    rw [idemOp₂_bcAdjoint, idemOp₂_idemAssemble, idemOp₂_idemAssemble]

/-- Idempotent decomposition of the bicomplex adjoint `T^* = e₁ • T₁^* + e₂ • T₂^*`. -/
theorem bcAdjoint_idem_decomp (T : H₁ →L[BC] H₁) :
    bcAdjoint T = e₁ • idemLift₁ H₁ (idemOp₁ T).adjoint +
      e₂ • idemLift₂ H₁ (idemOp₂ T).adjoint := by
  rw [bcOperator_idem_decomp (bcAdjoint T), idemOp₁_bcAdjoint, idemOp₂_bcAdjoint]

end BicomplexAdjoint

end BicomplexOperators

/-! ### Infinite-Dimensional and Direct-Sum Canonical Bicomplex Hilbert Models -/

section InfiniteAndDirectSumModels

private lemma star_mul_self_eq_norm_sq' (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma mul_star_self_eq_norm_sq' (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq']

private lemma half_add_norm_sq_coe' (a b : ℝ) :
    (1 / 2 : ℂ) * (((a ^ 2 : ℝ) : ℂ) + ((b ^ 2 : ℝ) : ℂ)) = (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) := by
  push_cast; ring

section L2SequenceModel

private def bcMulContinuous (α : BC) : BC →L[ℂ] BC :=
  LinearMap.mkContinuous
    ({ toFun := fun Z ↦ α * Z
       map_add' := mul_add α
       map_smul' := fun c Z ↦ by simp [Algebra.smul_def, mul_left_comm] } : BC →ₗ[ℂ] BC)
    (Real.sqrt 2 * ‖α‖) fun Z ↦ by
      rw [bc_norm_eq_bcEuclidNorm, bc_norm_eq_bcEuclidNorm, bc_norm_eq_bcEuclidNorm]
      exact bcEuclidNorm_mul_le α Z

private def starConjCLM : BC →L[ℝ] BC :=
  LinearMap.mkContinuous
    ({ toFun := starConj
       map_add' := starConj.map_add
       map_smul' := fun r Z ↦ map_smul starConj r Z } : BC →ₗ[ℝ] BC)
    1 fun Z ↦ by
      rw [one_mul, bc_norm_eq_bcEuclidNorm, bc_norm_eq_bcEuclidNorm]
      change bcEuclidNorm (starConj Z) ≤ bcEuclidNorm Z; rw [bcEuclidNorm_starConj]

private def idemCLM (π : BC →ₐ[ℂ] ℂ) (hπ : ∀ Z : BC, ‖π Z‖ ≤ Real.sqrt 2 * ‖Z‖) : BC →L[ℂ] ℂ :=
  LinearMap.mkContinuous π.toLinearMap (Real.sqrt 2) hπ

private lemma idem₁_norm_le (Z : BC) : ‖idem₁ Z‖ ≤ Real.sqrt 2 * ‖Z‖ := by
  rw [bc_norm_eq_bcEuclidNorm, bcEuclidNorm_def, ← Real.sqrt_sq (norm_nonneg (idem₁ Z)),
    ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt; rw [Real.sq_sqrt (sq_nonneg _)]; linarith [sq_nonneg ‖idem₂ Z‖]

private lemma idem₂_norm_le (Z : BC) : ‖idem₂ Z‖ ≤ Real.sqrt 2 * ‖Z‖ := by
  rw [bc_norm_eq_bcEuclidNorm, bcEuclidNorm_def, ← Real.sqrt_sq (norm_nonneg (idem₂ Z)),
    ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt; rw [Real.sq_sqrt (sq_nonneg _)]; linarith [sq_nonneg ‖idem₁ Z‖]

/-- Scaling a square-summable bicomplex sequence by `α : BC` preserves `Memℓp · 2`. -/
lemma mem_lp2_smul_bc (α : BC) (f : lp (fun _ : ℕ ↦ BC) 2) : Memℓp (fun n ↦ α * f n) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hs : Summable fun n ↦ (2 * ‖α‖ ^ 2) * ‖f n‖ ^ (2 : ℝ≥0∞).toReal :=
    (f.2.summable (by norm_num)).mul_left (2 * ‖α‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
  have hle : ‖α * f n‖ ≤ Real.sqrt 2 * ‖α‖ * ‖f n‖ := by
    rw [bc_norm_eq_bcEuclidNorm, bc_norm_eq_bcEuclidNorm, bc_norm_eq_bcEuclidNorm]
    exact bcEuclidNorm_mul_le α (f n)
  have hsq : ‖α * f n‖ ^ (2 : ℕ) ≤ (Real.sqrt 2 * ‖α‖ * ‖f n‖) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    hsq.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)])

/-- Pointwise `BC` scalar multiplication on `lp (fun _ : ℕ ↦ BC) 2`. -/
scoped instance instSMulBCLp2 : SMul BC (lp (fun _ : ℕ ↦ BC) 2) where
  smul α f := ⟨fun n ↦ α * f n, mem_lp2_smul_bc α f⟩

/-- Coordinate evaluation of `BC` scalar multiplication on `lp (fun _ : ℕ ↦ BC) 2`. -/
@[scoped simp] theorem lp2_bc_smul_apply (α : BC) (f : lp (fun _ : ℕ ↦ BC) 2) (n : ℕ) :
    (α • f) n = α * f n := rfl

/-- `BC`-module structure on `lp (fun _ : ℕ ↦ BC) 2`. -/
scoped instance instModuleBCLp2 : Module BC (lp (fun _ : ℕ ↦ BC) 2) where
  one_smul f := by apply lp.ext; funext n; simp
  mul_smul α β f := by apply lp.ext; funext n; simp [mul_assoc]
  smul_zero α := by apply lp.ext; funext n; simp
  smul_add α f g := by apply lp.ext; funext n; simp [mul_add]
  add_smul α β f := by apply lp.ext; funext n; simp [add_mul]
  zero_smul f := by apply lp.ext; funext n; simp

/-- Compatibility of `ℂ` and `BC` scalar actions on `lp (fun _ : ℕ ↦ BC) 2`. -/
scoped instance instIsScalarTowerComplexBCLp2 : IsScalarTower ℂ BC (lp (fun _ : ℕ ↦ BC) 2) where
  smul_assoc c α f := by
    apply lp.ext; funext n; change (c • α) * f n = c • (α * f n); simp [Algebra.smul_def, mul_assoc]

private lemma summable_lp2_bc_inner (f g : lp (fun _ : ℕ ↦ BC) 2) :
    Summable fun n : ℕ ↦ f n * starConj (g n) := by
  have hnorm : Summable fun n : ℕ ↦ Real.sqrt 2 * (‖f n‖ * ‖g n‖) :=
    (lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) f g).mul_left (Real.sqrt 2)
  refine Summable.of_norm_bounded hnorm fun n ↦ ?_
  simpa [bc_norm_eq_bcEuclidNorm, mul_assoc] using bcEuclidNorm_mul_le (f n) (starConj (g n))

private lemma summable_lp2_idem_sq (π : BC →ₐ[ℂ] ℂ)
    (hπ : ∀ Z : BC, ‖π Z‖ ≤ Real.sqrt 2 * ‖Z‖) (f : lp (fun _ : ℕ ↦ BC) 2) :
    Summable fun n : ℕ ↦ ‖π (f n)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    ((f.2.summable (by norm_num)).mul_left 2)
  have hsq : ‖π (f n)‖ ^ 2 ≤ (Real.sqrt 2 * ‖f n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hπ (f n)) 2
  simpa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hsq

private lemma lp2_idem_tsum_self (π : BC →ₐ[ℂ] ℂ) (hπ : ∀ Z : BC, ‖π Z‖ ≤ Real.sqrt 2 * ‖Z‖)
    (hπ_star : ∀ Z : BC, π (starConj Z) = star (π Z)) (f : lp (fun _ : ℕ ↦ BC) 2) :
    π (∑' n : ℕ, f n * starConj (f n)) = ((∑' n : ℕ, ‖π (f n)‖ ^ 2 : ℝ) : ℂ) := by
  have hmap := (idemCLM π hπ).map_tsum (summable_lp2_bc_inner f f)
  change π (∑' n : ℕ, f n * starConj (f n)) = ∑' n : ℕ, π (f n * starConj (f n)) at hmap
  have hterm : (fun n : ℕ ↦ π (f n * starConj (f n))) =
      fun n : ℕ ↦ Complex.ofRealCLM (‖π (f n)‖ ^ 2) := by
    funext n; rw [map_mul, hπ_star, mul_star_self_eq_norm_sq']; rfl
  rw [hmap, hterm, ← Complex.ofRealCLM.map_tsum (summable_lp2_idem_sq π hπ f)]; rfl

/-- Infinite-dimensional bicomplex Hilbert sequence space `lp (fun _ : ℕ ↦ BC) 2`. -/
instance instBicomplexHilbertSpaceLp2 : BicomplexHilbertSpace (lp (fun _ : ℕ ↦ BC) 2) where
  bcInner f g := ∑' n : ℕ, f n * starConj (g n)
  bcInner_add_right f g h := by
    have hsum : (fun n ↦ f n * starConj ((g + h) n)) =
        fun n ↦ f n * starConj (g n) + f n * starConj (h n) := by funext n; simp [map_add, mul_add]
    rw [hsum, (summable_lp2_bc_inner f g).tsum_add (summable_lp2_bc_inner f h)]
  bcInner_smul_left α f g := by
    have hsum : (fun n ↦ (α • f) n * starConj (g n)) =
        fun n ↦ bcMulContinuous α (f n * starConj (g n)) := by
      funext n; change α * f n * starConj (g n) = α * (f n * starConj (g n)); rw [mul_assoc]
    have hmap := (bcMulContinuous α).map_tsum (summable_lp2_bc_inner f g)
    change α * (∑' n, f n * starConj (g n)) = ∑' n, bcMulContinuous α (f n * starConj (g n))
      at hmap
    rw [hsum, ← hmap]
  bcInner_symm f g := by
    have hmap := starConjCLM.map_tsum (summable_lp2_bc_inner g f)
    change starConj (∑' n, g n * starConj (f n)) = _ at hmap
    rw [hmap]; congr 1; funext n; simp [starConjCLM, map_mul, mul_comm]
  bcInner_self_nonneg f := by
    have hm : (∑' n : ℕ, f n * starConj (f n)) ∈ hypSubalgebra := by
      rw [Multicomplex.mem_multiperplex_iff]
      change starConj (∑' n : ℕ, f n * starConj (f n)) = _
      have hmap := starConjCLM.map_tsum (summable_lp2_bc_inner f f)
      change starConj (∑' n, f n * starConj (f n)) = _ at hmap
      rw [hmap]; congr 1; funext n; simp [starConjCLM, map_mul, mul_comm]
    have hp1 : hypIdem₁ ⟨∑' n : ℕ, f n * starConj (f n), hm⟩ =
        ∑' n : ℕ, ‖idem₁ (f n)‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [← idem₁_hyp_coe]
      exact lp2_idem_tsum_self idem₁ idem₁_norm_le idem₁_starConj f
    have hp2 : hypIdem₂ ⟨∑' n : ℕ, f n * starConj (f n), hm⟩ =
        ∑' n : ℕ, ‖idem₂ (f n)‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [← idem₂_hyp_coe]
      exact lp2_idem_tsum_self idem₂ idem₂_norm_le idem₂_starConj f
    rw [hyp_nonneg_iff, hp1, hp2]
    exact ⟨tsum_nonneg fun _ ↦ sq_nonneg _, tsum_nonneg fun _ ↦ sq_nonneg _⟩
  bcInner_self_eq_zero_iff f := by
    constructor
    · intro h
      have h1 : (∑' n : ℕ, ‖idem₁ (f n)‖ ^ 2) = 0 := by
        have hz := congrArg (fun W ↦ (idem₁ W).re) h
        change (idem₁ (∑' n : ℕ, f n * starConj (f n))).re = (idem₁ 0).re at hz
        rw [lp2_idem_tsum_self idem₁ idem₁_norm_le idem₁_starConj f, Complex.ofReal_re, map_zero,
          Complex.zero_re] at hz; exact hz
      have h2 : (∑' n : ℕ, ‖idem₂ (f n)‖ ^ 2) = 0 := by
        have hz := congrArg (fun W ↦ (idem₂ W).re) h
        change (idem₂ (∑' n : ℕ, f n * starConj (f n))).re = (idem₂ 0).re at hz
        rw [lp2_idem_tsum_self idem₂ idem₂_norm_le idem₂_starConj f, Complex.ofReal_re, map_zero,
          Complex.zero_re] at hz; exact hz
      apply lp.ext; funext n
      have h01 : idem₁ (f n) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (((summable_lp2_idem_sq idem₁ idem₁_norm_le f).le_tsum n
          (fun _ _ ↦ sq_nonneg _)).trans_eq h1) (sq_nonneg _)))
      have h02 : idem₂ (f n) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (((summable_lp2_idem_sq idem₂ idem₂_norm_le f).le_tsum n
          (fun _ _ ↦ sq_nonneg _)).trans_eq h2) (sq_nonneg _)))
      change f n = 0; apply bc_idem_ext <;> simp [h01, h02]
    · rintro rfl; simp
  inner_eq_bcInner f g := by
    change ∑' n : ℕ, ⟪f n, g n⟫_ℂ =
      (1 / 2 : ℂ) * (idem₁ (∑' n : ℕ, g n * starConj (f n)) +
        idem₂ (∑' n : ℕ, g n * starConj (f n)))
    have hm1 := (idemCLM idem₁ idem₁_norm_le).map_tsum (summable_lp2_bc_inner g f)
    have hm2 := (idemCLM idem₂ idem₂_norm_le).map_tsum (summable_lp2_bc_inner g f)
    have hs1 := (idemCLM idem₁ idem₁_norm_le).summable (summable_lp2_bc_inner g f)
    have hs2 := (idemCLM idem₂ idem₂_norm_le).summable (summable_lp2_bc_inner g f)
    change idem₁ (∑' n, g n * starConj (f n)) = ∑' n, idem₁ (g n * starConj (f n)) at hm1
    change idem₂ (∑' n, g n * starConj (f n)) = ∑' n, idem₂ (g n * starConj (f n)) at hm2
    change Summable fun n ↦ idem₁ (g n * starConj (f n)) at hs1
    change Summable fun n ↦ idem₂ (g n * starConj (f n)) at hs2
    rw [hm1, hm2, ← hs1.tsum_add hs2, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [bc_inner_eq, map_mul, map_mul, idem₁_starConj, idem₂_starConj]; ring

end L2SequenceModel

section DirectSumModels

/-- External idempotent direct sum `e₁ H₁ + e₂ H₂` of two complex Hilbert spaces `H₁` and `H₂`,
endowed with the normalized Euclidean norm `‖(x₁, x₂)‖ = (1 / √2) √(‖x₁‖² + ‖x₂‖²)`. -/
@[ext] structure BicomplexHilbertSum (H₁ H₂ : Type*) where
  /-- First complex idempotent component in `H₁`. -/
  fst : H₁
  /-- Second complex idempotent component in `H₂`. -/
  snd : H₂

section BicomplexHilbertSumInsts

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Additive group structure on `BicomplexHilbertSum H₁ H₂`. -/
instance instAddCommGroupBicomplexSum : AddCommGroup (BicomplexHilbertSum H₁ H₂) :=
  Equiv.addCommGroup ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Complex module structure on `BicomplexHilbertSum H₁ H₂`. -/
instance instModuleComplexBicomplexSum : Module ℂ (BicomplexHilbertSum H₁ H₂) where
  smul c x := ⟨c • x.fst, c • x.snd⟩
  one_smul x := by ext <;> exact one_smul ℂ _
  mul_smul c d x := by ext <;> exact mul_smul c d _
  smul_zero c := by ext <;> exact smul_zero c
  smul_add c x y := by ext <;> exact smul_add c _ _
  add_smul c d x := by ext <;> exact add_smul c d _
  zero_smul x := by ext <;> exact zero_smul ℂ _

/-- Bicomplex module structure on `BicomplexHilbertSum H₁ H₂` via `idem₁` and `idem₂`. -/
instance instModuleBCBicomplexSum : Module BC (BicomplexHilbertSum H₁ H₂) where
  smul α x := ⟨idem₁ α • x.fst, idem₂ α • x.snd⟩
  one_smul x := by ext <;> [change idem₁ 1 • x.fst = x.fst; change idem₂ 1 • x.snd = x.snd] <;> simp
  mul_smul α β x := by
    ext <;> [change idem₁ (α * β) • x.fst = idem₁ α • idem₁ β • x.fst;
      change idem₂ (α * β) • x.snd = idem₂ α • idem₂ β • x.snd] <;> simp [mul_smul]
  smul_zero α := by ext <;> [change idem₁ α • (0 : H₁) = 0; change idem₂ α • (0 : H₂) = 0] <;> simp
  smul_add α x y := by
    ext <;> [change idem₁ α • (x + y).fst = idem₁ α • x.fst + idem₁ α • y.fst;
      change idem₂ α • (x + y).snd = idem₂ α • x.snd + idem₂ α • y.snd] <;>
      exact smul_add _ _ _
  add_smul α β x := by
    ext <;> [change idem₁ (α + β) • x.fst = idem₁ α • x.fst + idem₁ β • x.fst;
      change idem₂ (α + β) • x.snd = idem₂ α • x.snd + idem₂ β • x.snd] <;>
      simp [add_smul]
  zero_smul x := by
    ext <;> [change idem₁ 0 • x.fst = 0; change idem₂ 0 • x.snd = 0] <;> simp

/-- Compatibility of `ℂ` and `BC` scalar actions on `BicomplexHilbertSum H₁ H₂`. -/
instance instIsScalarTowerComplexBCBicomplexSum :
    IsScalarTower ℂ BC (BicomplexHilbertSum H₁ H₂) where
  smul_assoc c α x := by
    ext <;> [change idem₁ (c • α) • x.fst = c • idem₁ α • x.fst;
      change idem₂ (c • α) • x.snd = c • idem₂ α • x.snd] <;> simp [mul_smul]

/-- Complex inner-product core on `BicomplexHilbertSum H₁ H₂`. -/
@[instance_reducible]
def bicomplexSumCore : InnerProductSpace.Core ℂ (BicomplexHilbertSum H₁ H₂) where
  inner x y := (1 / 2 : ℂ) * (⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, y.snd⟫_ℂ)
  conj_inner_symm x y := by
    simp only [map_mul, map_add, inner_conj_symm, map_div₀, map_one, map_ofNat]
  re_inner_nonneg x := by
    have h1 : ⟪x.fst, x.fst⟫_ℂ = ((‖x.fst‖ ^ 2 : ℝ) : ℂ) := by simp
    have h2 : ⟪x.snd, x.snd⟫_ℂ = ((‖x.snd‖ ^ 2 : ℝ) : ℂ) := by simp
    rw [h1, h2, half_add_norm_sq_coe']
    change 0 ≤ (((‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) / 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]; positivity
  add_left x y z := by
    change (1 / 2 : ℂ) * (⟪x.fst + y.fst, z.fst⟫_ℂ + ⟪x.snd + y.snd, z.snd⟫_ℂ) = _
    simp only [inner_add_left]; ring
  smul_left x y c := by
    change (1 / 2 : ℂ) * (⟪c • x.fst, y.fst⟫_ℂ + ⟪c • x.snd, y.snd⟫_ℂ) = _
    simp only [inner_smul_left, starRingEnd_apply]; ring
  definite x hx := by
    have h1 : ⟪x.fst, x.fst⟫_ℂ = ((‖x.fst‖ ^ 2 : ℝ) : ℂ) := by simp
    have h2 : ⟪x.snd, x.snd⟫_ℂ = ((‖x.snd‖ ^ 2 : ℝ) : ℂ) := by simp
    rw [h1, h2, half_add_norm_sq_coe', Complex.ofReal_eq_zero] at hx
    have hf : x.fst = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd‖]))
    have hs : x.snd = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd‖]))
    ext <;> [exact hf; exact hs]

/-- Normed additive group instance on `BicomplexHilbertSum H₁ H₂`. -/
instance instNormedAddCommGroupBicomplexSum : NormedAddCommGroup (BicomplexHilbertSum H₁ H₂) :=
  bicomplexSumCore.toNormedAddCommGroup

/-- Complex inner product space instance on `BicomplexHilbertSum H₁ H₂`. -/
instance instInnerProductSpaceBicomplexSum : InnerProductSpace ℂ (BicomplexHilbertSum H₁ H₂) :=
  InnerProductSpace.ofCore bicomplexSumCore.toCore

/-- Exact norm formula `‖x‖ = (1 / √2) √(‖x.fst‖² + ‖x.snd‖²)` on `BicomplexHilbertSum H₁ H₂`. -/
theorem bicomplexSum_norm_eq (x : BicomplexHilbertSum H₁ H₂) :
    ‖x‖ = (1 / Real.sqrt 2) * Real.sqrt (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  change Real.sqrt ((1 / 2 : ℂ) * (⟪x.fst, x.fst⟫_ℂ + ⟪x.snd, x.snd⟫_ℂ)).re = _
  have hc : (1 / 2 : ℂ) * (⟪x.fst, x.fst⟫_ℂ + ⟪x.snd, x.snd⟫_ℂ) =
      (((‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) / 2 : ℝ) : ℂ) := by
    have h1 : ⟪x.fst, x.fst⟫_ℂ = ((‖x.fst‖ ^ 2 : ℝ) : ℂ) := by simp
    have h2 : ⟪x.snd, x.snd⟫_ℂ = ((‖x.snd‖ ^ 2 : ℝ) : ℂ) := by simp
    rw [h1, h2, half_add_norm_sq_coe']
  rw [hc, Complex.ofReal_re, div_eq_mul_inv, mul_comm, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, one_div]

/-- Completeness of `BicomplexHilbertSum H₁ H₂` when `H₁` and `H₂` are complete. -/
instance instCompleteSpaceBicomplexSum [CompleteSpace H₁] [CompleteSpace H₂] :
    CompleteSpace (BicomplexHilbertSum H₁ H₂) := by
  let f : BicomplexHilbertSum H₁ H₂ →L[ℂ] WithLp 2 (H₁ × H₂) :=
    LinearMap.mkContinuous
      { toFun := fun (x : BicomplexHilbertSum H₁ H₂) ↦ WithLp.toLp 2 (x.fst, x.snd)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } (Real.sqrt 2) fun x ↦ by
      change ‖WithLp.toLp 2 (x.fst, x.snd)‖ ≤ Real.sqrt 2 * ‖x‖
      rw [bicomplexSum_norm_eq, ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (x.fst, x.snd))),
        WithLp.prod_norm_sq_eq_of_L2]
      have h2 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by field_simp
      change Real.sqrt (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) ≤
        Real.sqrt 2 * ((1 / Real.sqrt 2) * Real.sqrt (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2))
      rw [← mul_assoc, h2, one_mul]
  let g : WithLp 2 (H₁ × H₂) →L[ℂ] BicomplexHilbertSum H₁ H₂ :=
    LinearMap.mkContinuous
      { toFun := fun (p : WithLp 2 (H₁ × H₂)) ↦ ⟨p.fst, p.snd⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } (1 / Real.sqrt 2) fun p ↦ by
      change ‖(⟨p.fst, p.snd⟩ : BicomplexHilbertSum H₁ H₂)‖ ≤ (1 / Real.sqrt 2) * ‖p‖
      rw [bicomplexSum_norm_eq, ← Real.sqrt_sq (norm_nonneg p), WithLp.prod_norm_sq_eq_of_L2]
  let u : BicomplexHilbertSum H₁ H₂ ≃ᵤ WithLp 2 (H₁ × H₂) :=
    { toFun := f, invFun := g, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      uniformContinuous_toFun := f.uniformContinuous,
      uniformContinuous_invFun := g.uniformContinuous }
  exact u.completeSpace_iff.mpr inferInstance

/-- Bicomplex Hilbert space instance on `BicomplexHilbertSum H₁ H₂`. -/
instance instBicomplexHilbertSpaceBicomplexSum [CompleteSpace H₁] [CompleteSpace H₂] :
    BicomplexHilbertSpace (BicomplexHilbertSum H₁ H₂) where
  bcInner x y := ⟪y.fst, x.fst⟫_ℂ • e₁ + ⟪y.snd, x.snd⟫_ℂ • e₂
  bcInner_add_right x y z := by
    change ⟪(y + z).fst, x.fst⟫_ℂ • e₁ + ⟪(y + z).snd, x.snd⟫_ℂ • e₂ = _
    have h1 : (y + z).fst = y.fst + z.fst := rfl
    have h2 : (y + z).snd = y.snd + z.snd := rfl
    rw [h1, h2, inner_add_left, inner_add_left, add_smul, add_smul]; abel
  bcInner_smul_left α x y := by
    change ⟪y.fst, idem₁ α • x.fst⟫_ℂ • e₁ + ⟪y.snd, idem₂ α • x.snd⟫_ℂ • e₂ =
      α * (⟪y.fst, x.fst⟫_ℂ • e₁ + ⟪y.snd, x.snd⟫_ℂ • e₂)
    simp only [inner_smul_right]; apply bc_idem_ext <;> simp [mul_comm]
  bcInner_symm x y := by simp only [map_add, starConj_complex_smul, starConj_e₁, starConj_e₂]; simp
  bcInner_self_nonneg x := by
    have hm : (⟪x.fst, x.fst⟫_ℂ • e₁ + ⟪x.snd, x.snd⟫_ℂ • e₂) ∈ hypSubalgebra := by
      rw [Multicomplex.mem_multiperplex_iff]
      change starConj (⟪x.fst, x.fst⟫_ℂ • e₁ + ⟪x.snd, x.snd⟫_ℂ • e₂) = _; simp
    have hp1 : hypIdem₁ ⟨_, hm⟩ = ‖x.fst‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [← idem₁_hyp_coe]; simp
    have hp2 : hypIdem₂ ⟨_, hm⟩ = ‖x.snd‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [← idem₂_hyp_coe]; simp
    rw [hyp_nonneg_iff, hp1, hp2]; exact ⟨sq_nonneg _, sq_nonneg _⟩
  bcInner_self_eq_zero_iff x := by
    constructor
    · intro h
      have h1 : (‖x.fst‖ ^ 2 : ℂ) = 0 := by have hz := congrArg idem₁ h; simpa using hz
      have h2 : (‖x.snd‖ ^ 2 : ℂ) = 0 := by have hz := congrArg idem₂ h; simpa using hz
      norm_cast at h1 h2
      ext <;> [exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1);
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)]
    · rintro rfl; change (⟪(0 : H₁), 0⟫_ℂ • e₁ + ⟪(0 : H₂), 0⟫_ℂ • e₂) = 0; simp
  inner_eq_bcInner x y := by
    change (1 / 2 : ℂ) * (⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, y.snd⟫_ℂ) =
      (1 / 2 : ℂ) * (idem₁ (⟪x.fst, y.fst⟫_ℂ • e₁ + ⟪x.snd, y.snd⟫_ℂ • e₂) +
        idem₂ (⟪x.fst, y.fst⟫_ℂ • e₁ + ⟪x.snd, y.snd⟫_ℂ • e₂))
    simp

end BicomplexHilbertSumInsts

section ProdDirectSum

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [Module BC H₁] [IsScalarTower ℂ BC H₁] [BicomplexHilbertSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [Module BC H₂] [IsScalarTower ℂ BC H₂] [BicomplexHilbertSpace H₂]

/-- Bicomplex Hilbert space structure on the orthogonal `L²` sum `WithLp 2 (H₁ × H₂)` of two
bicomplex Hilbert spaces. -/
instance instBicomplexHilbertSpaceProdL2 : BicomplexHilbertSpace (WithLp 2 (H₁ × H₂)) where
  bcInner x y := bcInner x.fst y.fst + bcInner x.snd y.snd
  bcInner_add_right x y z := by simp only [WithLp.add_fst, WithLp.add_snd, bcInner_add_right]; abel
  bcInner_smul_left α x y := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, bcInner_smul_left, mul_add]
  bcInner_symm x y := by rw [map_add, ← bcInner_symm, ← bcInner_symm]
  bcInner_self_nonneg x := by
    have hm : bcInner x.fst x.fst + bcInner x.snd x.snd ∈ hypSubalgebra :=
      hypSubalgebra.add_mem (bcInner_self_mem_hyp x.fst) (bcInner_self_mem_hyp x.snd)
    have hp1 : hypIdem₁ ⟨_, hm⟩ = bcNormSq₁ x.fst + bcNormSq₁ x.snd := by
      apply Complex.ofReal_injective; rw [← idem₁_hyp_coe]; simp
    have hp2 : hypIdem₂ ⟨_, hm⟩ = bcNormSq₂ x.fst + bcNormSq₂ x.snd := by
      apply Complex.ofReal_injective; rw [← idem₂_hyp_coe]; simp
    rw [hyp_nonneg_iff, hp1, hp2]
    exact ⟨add_nonneg (bcNormSq₁_nonneg _) (bcNormSq₁_nonneg _),
      add_nonneg (bcNormSq₂_nonneg _) (bcNormSq₂_nonneg _)⟩
  bcInner_self_eq_zero_iff x := by
    constructor
    · intro h
      have h1 : bcNormSq₁ x.fst + bcNormSq₁ x.snd = 0 := by
        have hz := congrArg (fun W ↦ (idem₁ W).re) h; simpa using hz
      have h2 : bcNormSq₂ x.fst + bcNormSq₂ x.snd = 0 := by
        have hz := congrArg (fun W ↦ (idem₂ W).re) h; simpa using hz
      have hf : bcInner x.fst x.fst = 0 := by
        apply bc_idem_ext <;> simp [show bcNormSq₁ x.fst = 0 by
          linarith [bcNormSq₁_nonneg x.fst, bcNormSq₁_nonneg x.snd],
          show bcNormSq₂ x.fst = 0 by
          linarith [bcNormSq₂_nonneg x.fst, bcNormSq₂_nonneg x.snd]]
      have hs : bcInner x.snd x.snd = 0 := by
        apply bc_idem_ext <;> simp [show bcNormSq₁ x.snd = 0 by
          linarith [bcNormSq₁_nonneg x.fst, bcNormSq₁_nonneg x.snd],
          show bcNormSq₂ x.snd = 0 by
          linarith [bcNormSq₂_nonneg x.fst, bcNormSq₂_nonneg x.snd]]
      apply WithLp.ofLp_injective 2
      exact Prod.ext ((bcInner_self_eq_zero_iff _).mp hf) ((bcInner_self_eq_zero_iff _).mp hs)
    · rintro rfl; simp
  inner_eq_bcInner x y := by
    rw [WithLp.prod_inner_apply, inner_eq_bcInner, inner_eq_bcInner]
    change (1 / 2 : ℂ) * (idem₁ (bcInner y.fst x.fst) + idem₂ (bcInner y.fst x.fst)) +
        (1 / 2 : ℂ) * (idem₁ (bcInner y.snd x.snd) + idem₂ (bcInner y.snd x.snd)) =
      (1 / 2 : ℂ) * (idem₁ (bcInner y.fst x.fst + bcInner y.snd x.snd) +
        idem₂ (bcInner y.fst x.fst + bcInner y.snd x.snd))
    simp only [map_add]; ring

end ProdDirectSum

end DirectSumModels

section NonVacuityWitnesses

/-- Non-degenerate algebraic witness in `BC` verifying imaginary/hyperbolic units and norms. -/
theorem bicomplex_algebra_witness :
    iUnit ^ 2 = -1 ∧ jUnit ^ 2 = -1 ∧ kUnit ^ 2 = 1 ∧ e₁ * e₂ = 0 ∧
      bcEuclidNorm e₁ = 1 / Real.sqrt 2 ∧ bcEuclidNorm (1 + kUnit) = Real.sqrt 2 := by
  refine ⟨iUnit_sq, jUnit_sq, kUnit_sq, e₁_mul_e₂, bcEuclidNorm_e₁, ?_⟩
  have h : 1 + kUnit = (2 : ℝ) • e₁ := by
    rw [e₁_eq, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (by norm_num), one_smul]
  rw [h, ← bc_norm_eq_bcEuclidNorm, norm_smul, Real.norm_of_nonneg (by norm_num),
    bc_norm_eq_bcEuclidNorm, bcEuclidNorm_e₁, mul_one_div, div_eq_iff (by positivity),
    Real.mul_self_sqrt (by norm_num)]

/-- Concrete non-degenerate finite-dimensional bicomplex Hilbert witness on
`WithLp 2 (Fin 2 → BC)`. -/
theorem bicomplex_euclidean_witness :
    ∃ (x : WithLp 2 (Fin 2 → BC)) (T : WithLp 2 (Fin 2 → BC) →L[BC] WithLp 2 (Fin 2 → BC)),
      ‖x‖ = 1 ∧
      idemNorm₁ ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ = Real.sqrt 2 ∧
      idemNorm₂ ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ = 0 ∧
      idemOp₁ T ≠ 0 ∧ idemOp₂ T ≠ 0 ∧
      bcInner (T x) x = bcInner x (bcAdjoint T x) := by
  let x : WithLp 2 (Fin 2 → BC) := WithLp.toLp 2 ![(Real.sqrt 2 : ℝ) • e₁, 0]
  let T : WithLp 2 (Fin 2 → BC) →L[BC] WithLp 2 (Fin 2 → BC) :=
    idemAssemble (WithLp 2 (Fin 2 → BC)) 1 ((2 : ℂ) • 1)
  have hxnorm : ‖x‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2]
    simp only [x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, sq,
      mul_zero, add_zero]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), bc_norm_eq_bcEuclidNorm,
      bcEuclidNorm_e₁]; field_simp
  have hx1 : e₁ • x = x := by
    apply WithLp.ofLp_injective 2; funext i; fin_cases i
    · change e₁ • ((Real.sqrt 2 : ℝ) • e₁) = (Real.sqrt 2 : ℝ) • e₁
      rw [smul_comm, smul_eq_mul, e₁_mul_self]
    · simp [x]
  have hx2 : e₂ • x = 0 := by
    apply WithLp.ofLp_injective 2; funext i; fin_cases i
    · change e₂ • ((Real.sqrt 2 : ℝ) • e₁) = 0; rw [smul_comm, smul_eq_mul, e₂_mul_e₁, smul_zero]
    · simp [x]
  have hin1 : idemNorm₁ ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ = Real.sqrt 2 := by
    rw [idemNorm₁_eq_sqrt_two_mul_norm]
    have hnx : ‖(⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ : idemSubspace₁ _)‖ = 1 := by
      change ‖e₁ • x‖ = 1; rw [hx1, hxnorm]
    rw [hnx, mul_one]
  have hin2 : idemNorm₂ ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ = 0 := by
    rw [idemNorm₂_eq_sqrt_two_mul_norm]
    have hnx : ‖(⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ : idemSubspace₂ _)‖ = 0 := by
      change ‖e₂ • x‖ = 0; rw [hx2, norm_zero]
    rw [hnx, mul_zero]
  have hT1 : idemOp₁ T ≠ 0 := by
    rw [idemOp₁_idemAssemble]; intro h0
    have h := DFunLike.congr_fun h0 ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩
    have hne : (⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ :
        idemSubspace₁ (WithLp 2 (Fin 2 → BC))) ≠ 0 := by
      intro hz; have : e₁ • x = 0 := congrArg Subtype.val hz
      rw [hx1] at this
      have hn : (1 : ℝ) = 0 := by simpa [hxnorm] using congrArg norm this
      exact one_ne_zero hn
    exact hne (by simpa using h)
  have hT2 : idemOp₂ T ≠ 0 := by
    rw [idemOp₂_idemAssemble]; intro h0
    let y : WithLp 2 (Fin 2 → BC) := WithLp.toLp 2 ![e₂, 0]
    have hy2 : e₂ • y = y := by
      apply WithLp.ofLp_injective 2; funext i; fin_cases i
      · change e₂ * e₂ = e₂; exact e₂_mul_self
      · simp [y]
    have hyne : y ≠ 0 := by
      intro hz; exact e₂_ne_zero (by simpa [y] using congrFun (congrArg WithLp.ofLp hz) 0)
    have h := congrArg Subtype.val (DFunLike.congr_fun h0 ⟨y, (mem_idemSubspace₂_iff y).mpr hy2⟩)
    change (2 : ℂ) • y = 0 at h
    exact hyne (smul_eq_zero.mp h |>.resolve_left (by norm_num))
  exact ⟨x, T, hxnorm, hin1, hin2, hT1, hT2, bcInner_bcAdjoint_right T x x⟩

/-- Concrete non-degenerate infinite-dimensional witness on `lp (fun _ : ℕ ↦ BC) 2` and
`BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)`. -/
theorem bicomplex_infinite_dim_witness :
    ∃ (f : lp (fun _ : ℕ ↦ BC) 2) (T : lp (fun _ : ℕ ↦ BC) 2 →L[BC] lp (fun _ : ℕ ↦ BC) 2)
      (g : BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)),
      f ≠ 0 ∧ ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ bcInner (T f) f = bcInner f (bcAdjoint T f) := by
  let f : lp (fun _ : ℕ ↦ BC) 2 := lp.single 2 0 (1 : BC)
  let T : lp (fun _ : ℕ ↦ BC) 2 →L[BC] lp (fun _ : ℕ ↦ BC) 2 :=
    (e₁ + (2 : ℝ) • e₂) • ContinuousLinearMap.id BC (lp (fun _ : ℕ ↦ BC) 2)
  let g0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let g : BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨g0, g0⟩
  have hfnorm : ‖f‖ = 1 := by simp [f, lp.norm_single, bc_norm_eq_bcEuclidNorm]
  have hfne : f ≠ 0 := by
    intro h; have hn : (1 : ℝ) = 0 := by simpa [hfnorm] using congrArg norm h
    exact one_ne_zero hn
  have hg0norm : ‖g0‖ = 1 := by simp [g0, lp.norm_single]
  have hgnorm : ‖g‖ = 1 := by
    rw [bicomplexSum_norm_eq]
    change (1 / Real.sqrt 2) * Real.sqrt (‖g0‖ ^ 2 + ‖g0‖ ^ 2) = 1
    rw [hg0norm]; norm_num
  exact ⟨f, T, g, hfne, hfnorm, hgnorm, bcInner_bcAdjoint_right T f f⟩

end NonVacuityWitnesses

end InfiniteAndDirectSumModels

end Papers.arxiv_2409_09038
