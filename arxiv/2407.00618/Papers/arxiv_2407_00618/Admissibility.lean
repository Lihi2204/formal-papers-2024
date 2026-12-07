module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sami Mabrouk, Othmen Ncib, "Superalgebras
   with Homogeneous structures of Lie type", arXiv:2407.00618, https://arxiv.org/abs/2407.00618.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2407_00618.Defs

/-!
# Super-Lie Superalgebras, Admissibility, and Concrete Examples

Formalization of Section 2 of Mabrouk and Ncib (`arXiv:2407.00618v1`):

- Remark 2.2: `IsSuperLieSuperalgebra.isLeftSuperLeibnizSuper`,
  `IsSuperLieSuperalgebra.isRightSuperLeibnizSuper`, `IsSuperLieSuperalgebra.toLieSuperalgebra`,
  `isSuperLieSuperalgebra_zero_iff`.
- Remark 2.3, Theorem 2.1 & Corollary 2.1: `IsSuperAssociativeSuper.isSuperLeftSymmetricSuper`,
  `IsSuperAssociativeSuper.isSuperRightSymmetricSuper`,
  `IsSuperLeftSymmetricSuper.isSuperLieAdmissibleSuper`,
  `IsSuperRightSymmetricSuper.isSuperLieAdmissibleSuper`,
  `IsSuperAssociativeSuper.isSuperLieAdmissibleSuper`.
- Propositions 2.1–2.2 & Remark 2.4:
  `IsSuperLeftSymmetricSuper.isSuperRightSymmetricSuper_oppSuperMul`,
  `IsSuperLeftSymmetricSuper.isSuperFlexibleSuper`,
  `IsSuperFlexibleSuper.isSuperLieAdmissibleSuper`,
  `IsSuperAssociativeSuper.isSuperFlexibleSuper`.
- Examples 2.1–2.3: `coordGrading`, `decompositionCoordGrading`, `coordBilin`, `ex21Mul`,
  `ex21Mul_isSuperLeftSymmetricSuper`, `ex21Mul_not_isSuperRightSymmetricSuper`,
  `ex21Mul_not_isSuperFlexibleSuper`, `ex21Mul_isSuperLieAdmissibleSuper`, `ex21RepairedMul`,
  `ex21Bracket_isSuperLieSuperalgebra`, `ex22Mul`, `ex23Bracket`.
-/

public section

namespace Papers.arxiv_2407_00618

open Superalgebra

/-! ### Private sign and scalar helpers -/

private lemma zmod2_add_self_cancel (a b c : ZMod 2) : a + b + c + c = a + b := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl <;>
    rcases eq_zero_or_eq_one c with rfl | rfl <;> decide

private lemma shiftedKoszulSign_add_right (γ i j k : ZMod 2) :
    shiftedKoszulSign γ i (j + k + γ) = shiftedKoszulSign γ i j * shiftedKoszulSign γ i k := by
  have h : j + k + γ + γ = (j + γ) + (k + γ) := by
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
      rcases eq_zero_or_eq_one γ with rfl | rfl <;> decide
  simpa [shiftedKoszulSign_def, h] using koszulSign_add_right (i + γ) (j + γ) (k + γ)

private lemma shiftedKoszulSign_add_left (γ i j k : ZMod 2) :
    shiftedKoszulSign γ (i + j + γ) k = shiftedKoszulSign γ i k * shiftedKoszulSign γ j k := by
  rw [shiftedKoszulSign_comm γ _ k, shiftedKoszulSign_add_right,
    shiftedKoszulSign_comm γ k i, shiftedKoszulSign_comm γ k j]

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> [simpa using hx; simpa using S.neg_mem hx]

private lemma zunits_sq_cancel (a b : ℤˣ) : a * b * (a * b) = 1 := by
  rw [mul_assoc a, mul_left_comm b, ← mul_assoc a, Int.units_mul_self, one_mul, Int.units_mul_self]

/-! ### Remark 2.2: Super-Lie, Super-Leibniz, and even Lie superalgebras -/

section Remark22
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M}

/-- Remark 2.2 (left Leibniz): every Super-Lie superalgebra of parity `γ` satisfies the left
Super-Leibniz identity `[x, [y, z]] = [[x, y], z] + (-1)^((i+γ)(j+γ)) [y, [x, z]]`. -/
theorem IsSuperLieSuperalgebra.isLeftSuperLeibnizSuper (h : IsSuperLieSuperalgebra ℳ γ br) :
    IsLeftSuperLeibnizSuper ℳ γ br := by
  refine ⟨h.1, fun {i j} {x y} z hx hy ↦ ?_⟩
  have hhom : ∀ {k : ZMod 2} {w : M}, w ∈ ℳ k →
      br x (br y w) = br (br x y) w + shiftedKoszulSign γ i j • br y (br x w) := by
    intro k w hw
    have hcyc := congrArg (fun a ↦ shiftedKoszulSign γ i k • a) (h.2.2 hx hy hw)
    simp only [smul_add, smul_zero, smul_smul, shiftedKoszulSign_mul_self, one_smul] at hcyc
    have h2 : (shiftedKoszulSign γ i k * shiftedKoszulSign γ j i) • br y (br w x) =
        -(shiftedKoszulSign γ i j • br y (br x w)) := by
      rw [h.2.1 hw hx, map_neg, map_units_smul, smul_neg, smul_smul, shiftedKoszulSign_comm γ k i,
        shiftedKoszulSign_comm γ j i, mul_right_comm, shiftedKoszulSign_mul_self, one_mul]
    have h3 : (shiftedKoszulSign γ i k * shiftedKoszulSign γ k j) • br w (br x y) =
        -br (br x y) w := by
      rw [h.2.1 hw (h.1 hx hy), smul_neg, smul_smul, shiftedKoszulSign_add_right,
        shiftedKoszulSign_comm γ k i, ← mul_assoc, mul_right_comm (shiftedKoszulSign γ i k),
        shiftedKoszulSign_mul_self, one_mul, shiftedKoszulSign_mul_self, one_smul]
    rw [h2, h3] at hcyc; exact eq_of_sub_eq_zero
      (by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hcyc)
  rw [← proj_zero_add_proj_one ℳ z, map_add, map_add, map_add, map_add, map_add, smul_add,
    hhom (proj_mem ℳ 0 z), hhom (proj_mem ℳ 1 z)]; abel

/-- Remark 2.2 (right Leibniz): every Super-Lie superalgebra of parity `γ` satisfies the right
Super-Leibniz identity `[[x, y], z] = [x, [y, z]] + (-1)^((j+γ)(k+γ)) [[x, z], y]`. -/
theorem IsSuperLieSuperalgebra.isRightSuperLeibnizSuper (h : IsSuperLieSuperalgebra ℳ γ br) :
    IsRightSuperLeibnizSuper ℳ γ br := by
  refine ⟨h.1, fun {j k} x {y z} hy hz ↦ ?_⟩
  have hhom : ∀ {i : ZMod 2} {w : M}, w ∈ ℳ i →
      br (br w y) z = br w (br y z) + shiftedKoszulSign γ j k • br (br w z) y := by
    intro i w hw
    have hl := (h.isLeftSuperLeibnizSuper).2 w hy hz
    rw [h.2.1 hz hw, map_neg, map_units_smul, h.2.1 hy (h.1 hw hz), h.2.1 (h.1 hy hz) hw,
      h.2.1 hy hw, map_neg, map_units_smul, h.2.1 hz (h.1 hw hy)] at hl
    simp only [smul_neg, neg_neg, smul_smul, shiftedKoszulSign_add_right,
      shiftedKoszulSign_add_left, shiftedKoszulSign_comm γ j i, shiftedKoszulSign_comm γ k i,
      shiftedKoszulSign_comm γ k j] at hl
    have hl' := congrArg (fun a ↦ (shiftedKoszulSign γ i j * shiftedKoszulSign γ i k) • a) hl
    simp only [smul_add, smul_neg, smul_smul] at hl'
    have hs2 := zunits_sq_cancel (shiftedKoszulSign γ i j) (shiftedKoszulSign γ i k)
    have hs1 : shiftedKoszulSign γ i j * shiftedKoszulSign γ i k * (shiftedKoszulSign γ i k *
        (shiftedKoszulSign γ i j * shiftedKoszulSign γ j k)) = shiftedKoszulSign γ j k := by
      rw [mul_left_comm (shiftedKoszulSign γ i k), ← mul_assoc (shiftedKoszulSign γ i j),
        ← mul_assoc (shiftedKoszulSign γ i j * _), hs2, one_mul]
    have hs3 : shiftedKoszulSign γ i j * shiftedKoszulSign γ i k * (shiftedKoszulSign γ j k *
        (shiftedKoszulSign γ i j * (shiftedKoszulSign γ i k * shiftedKoszulSign γ j k))) = 1 := by
      rw [← mul_assoc (shiftedKoszulSign γ i j), mul_comm (shiftedKoszulSign γ i j * _),
        ← mul_assoc (shiftedKoszulSign γ j k), mul_right_comm _ _ (shiftedKoszulSign γ j k),
        shiftedKoszulSign_mul_self, one_mul, hs2]
    rw [hs1, hs2, hs3, one_smul, one_smul, add_comm (-br w (br y z)), ← sub_eq_add_neg] at hl'
    exact sub_eq_iff_eq_add'.mp hl'.symm
  rw [← proj_zero_add_proj_one ℳ x]; simp only [map_add, LinearMap.add_apply, smul_add,
    hhom (proj_mem ℳ 0 x), hhom (proj_mem ℳ 1 x)]; abel

/-- Remark 2.2 (even parity `γ = 0`): a Super-Lie superalgebra of parity `0` defines an even
`LieSuperalgebra R ℳ`. -/
@[expose, instance_reducible] def IsSuperLieSuperalgebra.toLieSuperalgebra
    (h : IsSuperLieSuperalgebra ℳ 0 br) : LieSuperalgebra R ℳ where
  bracket := br
  bracket_mem_grading {i j x y} hx hy := by simpa [add_zero] using h.1 hx hy
  bracket_skew {i j x y} hx hy := by simpa [shiftedKoszulSign_zero] using h.2.1 hx hy
  bracket_jacobi {i j x y} z hx hy := by
    simpa [shiftedKoszulSign_zero] using (h.isLeftSuperLeibnizSuper).2 z hx hy

@[simp] theorem IsSuperLieSuperalgebra.toLieSuperalgebra_bracket
    (h : IsSuperLieSuperalgebra ℳ 0 br) : (h.toLieSuperalgebra).bracket = br := rfl

variable (ℳ) in
/-- Remark 2.2 (converse at parity `0`): the superbracket of any `LieSuperalgebra R ℳ` is a
Super-Lie superalgebra of parity `0`. -/
theorem lieSuperalgebra_isSuperLieSuperalgebra_bracket [LieSuperalgebra R ℳ] :
    IsSuperLieSuperalgebra ℳ 0 (LieSuperalgebra.bracket ℳ) :=
  ⟨fun {_ _} {_ _} hx hy ↦ by simpa [add_zero] using
      LieSuperalgebra.bracket_mem_grading (ℒ := ℳ) hx hy,
    fun {_ _} {_ _} hx hy ↦ by simpa [shiftedKoszulSign_zero] using
      LieSuperalgebra.bracket_skew (ℒ := ℳ) hx hy,
    fun {_ _ _} {_ _ _} hx hy hz ↦ by simpa [shiftedKoszulSign_zero] using
      LieSuperalgebra.bracket_jacobi_cyclic (ℒ := ℳ) hx hy hz⟩

/-- Remark 2.2 (equivalence at parity `0`): `IsSuperLieSuperalgebra ℳ 0 br` holds if and only if
`br` is the superbracket of a `LieSuperalgebra R ℳ` structure. -/
theorem isSuperLieSuperalgebra_zero_iff :
    IsSuperLieSuperalgebra ℳ 0 br ↔
      ∃ inst : LieSuperalgebra R ℳ, @LieSuperalgebra.bracket _ _ _ _ _ ℳ _ inst = br :=
  ⟨fun h ↦ ⟨h.toLieSuperalgebra, rfl⟩,
    fun ⟨inst, hbr⟩ ↦ hbr ▸ @lieSuperalgebra_isSuperLieSuperalgebra_bracket _ _ _ _ _ ℳ _ inst⟩

end Remark22

/-! ### Remark 2.3, Theorem 2.1, Corollary 2.1, Proposition 2.1, Proposition 2.2, Remark 2.4 -/

section AdmissibilityTheorems
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] {γ : ZMod 2} {mul : M →ₗ[R] M →ₗ[R] M}

omit [DirectSum.Decomposition ℳ] in
/-- Remark 2.3: any Super-associative superalgebra is
Super-left-symmetric. -/
theorem IsSuperAssociativeSuper.isSuperLeftSymmetricSuper (h : IsSuperAssociativeSuper ℳ γ mul) :
    IsSuperLeftSymmetricSuper ℳ γ mul :=
  ⟨h.1, fun {_ _} {x y} z _ _ ↦ by
    have ha (a b c : M) : LinearMap.mulAssociator mul a b c = 0 := sub_eq_zero.mpr (h.2 a b c)
    rw [ha x y z, ha y x z, smul_zero]⟩

omit [DirectSum.Decomposition ℳ] in
/-- Remark 2.3: any Super-associative superalgebra is
Super-right-symmetric. -/
theorem IsSuperAssociativeSuper.isSuperRightSymmetricSuper (h : IsSuperAssociativeSuper ℳ γ mul) :
    IsSuperRightSymmetricSuper ℳ γ mul :=
  ⟨h.1, fun {_ _} x {y z} _ _ ↦ by
    have ha (a b c : M) : LinearMap.mulAssociator mul a b c = 0 := sub_eq_zero.mpr (h.2 a b c)
    rw [ha x y z, ha x z y, smul_zero]⟩

/-- The parity-shifted supercommutator `superLieAdmissibleBracket ℳ γ mul` has parity `γ` whenever
`mul` has parity `γ`. -/
theorem isHomogeneousBilinearMap_superLieAdmissibleBracket
    (hmul : IsHomogeneousBilinearMap ℳ γ mul) :
    IsHomogeneousBilinearMap ℳ γ (superLieAdmissibleBracket ℳ γ mul) := fun {i j} {x y} hx hy ↦ by
  rw [superLieAdmissibleBracket_apply_of_mem ℳ γ mul hx hy]
  refine sub_mem (hmul hx hy) (units_smul_mem (ℳ (i + j + γ)) (shiftedKoszulSign γ i j) ?_)
  simpa only [add_comm j i] using hmul hy hx

/-- The parity-shifted supercommutator `superLieAdmissibleBracket ℳ γ mul` is graded
super-skewsymmetric on homogeneous elements. -/
theorem superLieAdmissibleBracket_skew (mul : M →ₗ[R] M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    superLieAdmissibleBracket ℳ γ mul x y =
      -(shiftedKoszulSign γ i j • superLieAdmissibleBracket ℳ γ mul y x) := by
  rw [superLieAdmissibleBracket_apply_of_mem ℳ γ mul hx hy,
    superLieAdmissibleBracket_apply_of_mem ℳ γ mul hy hx, smul_sub, smul_smul,
    shiftedKoszulSign_comm γ i j, shiftedKoszulSign_mul_self, one_smul, neg_sub]

/-- Expansion of the cyclic graded super-Jacobi sum of `superLieAdmissibleBracket ℳ γ mul` in
terms of the associator `LinearMap.mulAssociator mul`. -/
theorem superLieAdmissibleBracket_jacobi_eq_associators
    (hmul : IsHomogeneousBilinearMap ℳ γ mul) {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    let br := superLieAdmissibleBracket ℳ γ mul
    shiftedKoszulSign γ i k • br x (br y z) + shiftedKoszulSign γ j i • br y (br z x) +
        shiftedKoszulSign γ k j • br z (br x y) =
      -(shiftedKoszulSign γ i k • (LinearMap.mulAssociator mul x y z -
          shiftedKoszulSign γ i j • LinearMap.mulAssociator mul y x z)) -
        shiftedKoszulSign γ i j • (LinearMap.mulAssociator mul y z x -
          shiftedKoszulSign γ j k • LinearMap.mulAssociator mul z y x) -
        shiftedKoszulSign γ j k • (LinearMap.mulAssociator mul z x y -
          shiftedKoszulSign γ k i • LinearMap.mulAssociator mul x z y) := by
  dsimp only; have hbr := isHomogeneousBilinearMap_superLieAdmissibleBracket hmul
  have expand (a b c : ZMod 2) (u v w : M) (hu : u ∈ ℳ a) (hv : v ∈ ℳ b) (hw : w ∈ ℳ c) :
      shiftedKoszulSign γ a c •
          superLieAdmissibleBracket ℳ γ mul u (superLieAdmissibleBracket ℳ γ mul v w) =
        shiftedKoszulSign γ a c • mul u (mul v w) -
          (shiftedKoszulSign γ a c * shiftedKoszulSign γ b c) • mul u (mul w v) -
          shiftedKoszulSign γ a b • mul (mul v w) u +
          (shiftedKoszulSign γ a b * shiftedKoszulSign γ b c) • mul (mul w v) u := by
    rw [superLieAdmissibleBracket_apply_of_mem ℳ γ mul hu (hbr hv hw),
      superLieAdmissibleBracket_apply_of_mem ℳ γ mul hv hw, map_sub, map_units_smul, map_sub,
      LinearMap.sub_apply, map_units_smul, units_smul_linearMap_apply]
    simp only [shiftedKoszulSign_add_right, smul_sub, smul_smul]
    have hs1 : shiftedKoszulSign γ a c * (shiftedKoszulSign γ a b * shiftedKoszulSign γ a c) =
        shiftedKoszulSign γ a b := by rw [mul_left_comm, shiftedKoszulSign_mul_self, mul_one]
    have hs2 : shiftedKoszulSign γ a c * (shiftedKoszulSign γ a b * shiftedKoszulSign γ a c *
        shiftedKoszulSign γ b c) = shiftedKoszulSign γ a b * shiftedKoszulSign γ b c := by
      rw [← mul_assoc (shiftedKoszulSign γ a c), hs1]
    rw [hs1, hs2]; abel
  rw [expand i j k x y z hx hy hz, expand j k i y z x hy hz hx, expand k i j z x y hz hx hy]
  simp only [LinearMap.mulAssociator_apply, smul_sub, smul_smul,
    shiftedKoszulSign_comm γ k i, shiftedKoszulSign_comm γ j i, shiftedKoszulSign_comm γ k j,
    mul_comm (shiftedKoszulSign γ i k) (shiftedKoszulSign γ j k),
    mul_comm (shiftedKoszulSign γ i j) (shiftedKoszulSign γ i k),
    mul_comm (shiftedKoszulSign γ j k) (shiftedKoszulSign γ i j)]; abel

private lemma isSuperLieAdmissibleSuper_of_jacobi (hmul : IsHomogeneousBilinearMap ℳ γ mul)
    (hjac : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      shiftedKoszulSign γ i k • superLieAdmissibleBracket ℳ γ mul x
          (superLieAdmissibleBracket ℳ γ mul y z) + shiftedKoszulSign γ j i •
          superLieAdmissibleBracket ℳ γ mul y (superLieAdmissibleBracket ℳ γ mul z x) +
        shiftedKoszulSign γ k j • superLieAdmissibleBracket ℳ γ mul z
          (superLieAdmissibleBracket ℳ γ mul x y) = 0) : IsSuperLieAdmissibleSuper ℳ γ mul :=
  ⟨hmul, isHomogeneousBilinearMap_superLieAdmissibleBracket hmul,
    fun {_ _} {_ _} hx hy ↦ superLieAdmissibleBracket_skew mul hx hy, hjac⟩

/-- Theorem 2.1 (left-symmetric case): every
Super-left-symmetric superalgebra of parity `γ` is Super-Lie admissible. -/
theorem IsSuperLeftSymmetricSuper.isSuperLieAdmissibleSuper
    (h : IsSuperLeftSymmetricSuper ℳ γ mul) : IsSuperLieAdmissibleSuper ℳ γ mul :=
  isSuperLieAdmissibleSuper_of_jacobi h.1 fun {i j k} {x y z} hx hy hz ↦ by
    rw [superLieAdmissibleBracket_jacobi_eq_associators h.1 hx hy hz,
      h.2 z hx hy, h.2 x hy hz, h.2 y hz hx]; simp

/-- Theorem 2.1 (right-symmetric case): every
Super-right-symmetric superalgebra of parity `γ` is Super-Lie admissible. -/
theorem IsSuperRightSymmetricSuper.isSuperLieAdmissibleSuper
    (h : IsSuperRightSymmetricSuper ℳ γ mul) : IsSuperLieAdmissibleSuper ℳ γ mul :=
  isSuperLieAdmissibleSuper_of_jacobi h.1 fun {i j k} {x y z} hx hy hz ↦ by
    rw [superLieAdmissibleBracket_jacobi_eq_associators h.1 hx hy hz, h.2 x hy hz, h.2 y hz hx,
      h.2 z hx hy]; simp only [smul_sub, smul_smul, shiftedKoszulSign_comm γ k i,
      mul_comm (shiftedKoszulSign γ i k) (shiftedKoszulSign γ j k),
      mul_comm (shiftedKoszulSign γ i k) (shiftedKoszulSign γ i j),
      mul_comm (shiftedKoszulSign γ i j) (shiftedKoszulSign γ j k)]; abel

/-- Corollary 2.1: every Super-associative superalgebra of
parity `γ` is Super-Lie admissible. -/
theorem IsSuperAssociativeSuper.isSuperLieAdmissibleSuper (h : IsSuperAssociativeSuper ℳ γ mul) :
    IsSuperLieAdmissibleSuper ℳ γ mul :=
  h.isSuperLeftSymmetricSuper.isSuperLieAdmissibleSuper

/-- Proposition 2.1: if `(M, mul)` is a Super-left-symmetric superalgebra of parity `γ`, then its
parity-twisted opposite multiplication `oppSuperMul ℳ γ mul` defines a Super-right-symmetric
superalgebra of parity `γ`. -/
theorem IsSuperLeftSymmetricSuper.isSuperRightSymmetricSuper_oppSuperMul
    (h : IsSuperLeftSymmetricSuper ℳ γ mul) :
    IsSuperRightSymmetricSuper ℳ γ (oppSuperMul ℳ γ mul) := by
  have hopp : IsHomogeneousBilinearMap ℳ γ (oppSuperMul ℳ γ mul) := fun {i j} {x y} hx hy ↦ by
    rw [oppSuperMul_apply_of_mem ℳ γ mul hx hy]
    exact units_smul_mem (ℳ (i + j + γ)) (shiftedKoszulSign γ i j)
      (by simpa only [add_comm j i] using h.1 hy hx)
  refine ⟨hopp, fun {j k} x {y z} hy hz ↦ ?_⟩
  have hhom : ∀ {i : ZMod 2} {w : M}, w ∈ ℳ i →
      LinearMap.mulAssociator (oppSuperMul ℳ γ mul) w y z =
        shiftedKoszulSign γ j k • LinearMap.mulAssociator (oppSuperMul ℳ γ mul) w z y := by
    intro i w hw
    have hass (a b c : ZMod 2) (u v t : M) (hu : u ∈ ℳ a) (hv : v ∈ ℳ b) (ht : t ∈ ℳ c) :
        LinearMap.mulAssociator (oppSuperMul ℳ γ mul) u v t =
          -((shiftedKoszulSign γ a b * shiftedKoszulSign γ a c * shiftedKoszulSign γ b c) •
            LinearMap.mulAssociator mul t v u) := by
      rw [LinearMap.mulAssociator_apply, oppSuperMul_apply_of_mem ℳ γ mul hu hv,
        map_units_smul (oppSuperMul ℳ γ mul), units_smul_linearMap_apply,
        oppSuperMul_apply_of_mem ℳ γ mul (h.1 hv hu) ht, oppSuperMul_apply_of_mem ℳ γ mul hv ht,
        map_units_smul, oppSuperMul_apply_of_mem ℳ γ mul hu (h.1 ht hv),
        shiftedKoszulSign_add_left, shiftedKoszulSign_add_right, smul_smul, smul_smul,
        LinearMap.mulAssociator_apply, smul_sub]
      have hs1 : shiftedKoszulSign γ a b * (shiftedKoszulSign γ b c * shiftedKoszulSign γ a c) =
          shiftedKoszulSign γ a b * shiftedKoszulSign γ a c * shiftedKoszulSign γ b c := by
        simp only [mul_assoc, mul_comm]
      have hs2 : shiftedKoszulSign γ b c * (shiftedKoszulSign γ a c * shiftedKoszulSign γ a b) =
          shiftedKoszulSign γ a b * shiftedKoszulSign γ a c * shiftedKoszulSign γ b c := by
        simp only [mul_assoc, mul_comm]
      rw [hs1, hs2, neg_sub]
    rw [hass i j k w y z hw hy hz, hass i k j w z y hw hz hy, h.2 w hz hy]
    simp only [smul_neg, smul_smul]; congr 2; simp only [mul_left_comm, mul_comm]
  rw [← proj_zero_add_proj_one ℳ x]; simp only [LinearMap.mulAssociator_apply, map_add,
    LinearMap.add_apply]; have h0 := hhom (proj_mem ℳ 0 x); have h1 := hhom (proj_mem ℳ 1 x)
  simp only [LinearMap.mulAssociator_apply, smul_sub] at h0 h1
  rw [add_sub_add_comm, h0, h1, smul_sub, smul_add, smul_add]; abel

omit [DirectSum.Decomposition ℳ] in
/-- Proposition 2.2 (part 1): any superalgebra that is both Super-left-symmetric and
Super-right-symmetric is Super-flexible. -/
theorem IsSuperLeftSymmetricSuper.isSuperFlexibleSuper
    (hl : IsSuperLeftSymmetricSuper ℳ γ mul) (hr : IsSuperRightSymmetricSuper ℳ γ mul) :
    IsSuperFlexibleSuper ℳ γ mul := by
  refine ⟨hl.1, fun {i j k} {x y z} hx hy hz ↦ ?_⟩
  rw [hl.2 z hx hy, hr.2 y hx hz, hl.2 x hy hz, smul_smul, smul_smul,
    ← shiftedKoszulSign_add_right, shiftedKoszulSign_def, shiftedKoszulSign_def,
    zmod2_add_self_cancel]

/-- Proposition 2.2 (part 2): every Super-flexible superalgebra of parity `γ` is Super-Lie
admissible. -/
theorem IsSuperFlexibleSuper.isSuperLieAdmissibleSuper (h : IsSuperFlexibleSuper ℳ γ mul) :
    IsSuperLieAdmissibleSuper ℳ γ mul :=
  isSuperLieAdmissibleSuper_of_jacobi h.1 fun {i j k} {x y z} hx hy hz ↦ by
    rw [superLieAdmissibleBracket_jacobi_eq_associators h.1 hx hy hz,
      h.2 hx hy hz, h.2 hy hz hx, h.2 hz hx hy]
    have hs (a b c : ZMod 2) :
        shiftedKoszulSign γ a c * (koszulSign (a + γ) (b + c) * koszulSign (b + γ) (c + γ)) =
          shiftedKoszulSign γ a b * shiftedKoszulSign γ b c := by
      have h1 : koszulSign (a + γ) (b + c) = shiftedKoszulSign γ a b * shiftedKoszulSign γ a c := by
        rw [← zmod2_add_self_cancel b c γ]; exact shiftedKoszulSign_add_right γ a b c
      rw [h1, ← mul_assoc, ← mul_assoc (shiftedKoszulSign γ a c),
        mul_right_comm (shiftedKoszulSign γ a c) (shiftedKoszulSign γ a b),
        shiftedKoszulSign_mul_self, one_mul]; rfl
    simp only [smul_sub, smul_smul]
    rw [shiftedKoszulSign_comm γ i j, shiftedKoszulSign_comm γ j k, hs i j k, hs j k i, hs k i j]
    simp only [shiftedKoszulSign_comm γ j i, shiftedKoszulSign_comm γ k j,
      shiftedKoszulSign_comm γ k i]; abel

omit [DirectSum.Decomposition ℳ] in
/-- Remark 2.4: every Super-associative superalgebra is Super-flexible. -/
theorem IsSuperAssociativeSuper.isSuperFlexibleSuper (h : IsSuperAssociativeSuper ℳ γ mul) :
    IsSuperFlexibleSuper ℳ γ mul :=
  h.isSuperLeftSymmetricSuper.isSuperFlexibleSuper h.isSuperRightSymmetricSuper

end AdmissibilityTheorems

/-! ### Coordinate superspace grading on `Fin n → R` and Section 2 examples -/

section CoordinateGrading

/-- The `ZMod 2`-grading on `Fin n → R` induced by a parity assignment `p : Fin n → ZMod 2`,
where degree `i` consists of vectors supported on coordinates `a` with `p a = i`. -/
def coordGrading (R : Type*) [Semiring R] {n : ℕ} (p : Fin n → ZMod 2) (i : ZMod 2) :
    Submodule R (Fin n → R) where
  carrier := {v | ∀ a, p a ≠ i → v a = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv a ha := by simp [hu a ha, hv a ha]
  smul_mem' r _ hv a ha := by simp [hv a ha]

theorem mem_coordGrading_iff {R : Type*} [Semiring R] {n : ℕ} {p : Fin n → ZMod 2}
    {i : ZMod 2} {v : Fin n → R} : v ∈ coordGrading R p i ↔ ∀ a, p a ≠ i → v a = 0 := Iff.rfl

/-- A standard basis vector `Pi.single a c` lies in `coordGrading R p (p a)`. -/
theorem pi_single_mem_coordGrading {R : Type*} [Semiring R] {n : ℕ} (p : Fin n → ZMod 2)
    (a : Fin n) (c : R) : Pi.single a c ∈ coordGrading R p (p a) := fun b hb ↦ by
  rw [Pi.single_apply]; split_ifs with h <;> [exact absurd (congrArg p h) hb; rfl]

/-- Coordinate-wise homogeneous projection onto `coordGrading R p i`. -/
@[expose]
def coordProj (R : Type*) [Semiring R] {n : ℕ} (p : Fin n → ZMod 2) (i : ZMod 2) :
    (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun v a := if p a = i then v a else 0
  map_add' u v := by ext a; by_cases h : p a = i <;> simp [h]
  map_smul' r v := by ext a; by_cases h : p a = i <;> simp [h]

@[simp] theorem coordProj_apply {R : Type*} [Semiring R] {n : ℕ} (p : Fin n → ZMod 2)
    (i : ZMod 2) (v : Fin n → R) (a : Fin n) :
    coordProj R p i v a = if p a = i then v a else 0 := rfl

theorem coordProj_mem {R : Type*} [Semiring R] {n : ℕ} (p : Fin n → ZMod 2) (i : ZMod 2)
    (v : Fin n → R) : coordProj R p i v ∈ coordGrading R p i := fun _ ha ↦ by simp [ha]

theorem coordProj_of_mem_same {R : Type*} [Semiring R] {n : ℕ} {p : Fin n → ZMod 2}
    {i : ZMod 2} {v : Fin n → R} (hv : v ∈ coordGrading R p i) : coordProj R p i v = v := by
  ext a; by_cases h : p a = i <;> simp [h, hv a]

theorem coordProj_of_mem_ne {R : Type*} [Semiring R] {n : ℕ} {p : Fin n → ZMod 2}
    {i j : ZMod 2} {v : Fin n → R} (hv : v ∈ coordGrading R p i) (hij : i ≠ j) :
    coordProj R p j v = 0 := by
  ext a; by_cases h : p a = j <;> [simp [h, hv a (h ▸ hij).symm]; simp [h]]

/-- Internal `ZMod 2` direct-sum decomposition of `Fin n → R` along `coordGrading R p`. -/
@[instance_reducible]
noncomputable def decompositionCoordGrading (R : Type*) [Ring R] {n : ℕ} (p : Fin n → ZMod 2) :
    DirectSum.Decomposition (coordGrading R p) :=
  let pr (i : ZMod 2) := (coordProj R p i).codRestrict (coordGrading R p i) (coordProj_mem p i)
  DirectSum.Decomposition.ofLinearMap (coordGrading R p)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(coordGrading R p i)) 0).comp (pr 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(coordGrading R p i)) 1).comp (pr 1))
    (LinearMap.ext fun v ↦ by
      ext a; simp only [pr, LinearMap.comp_apply, LinearMap.add_apply, map_add, Pi.add_apply,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply,
        coordProj_apply]
      rcases eq_zero_or_eq_one (p a) with h | h <;> simp [h])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [pr, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [show pr 0 y = y from Subtype.ext (coordProj_of_mem_same y.2), show pr 1 y = 0 from
          Subtype.ext (coordProj_of_mem_ne y.2 (by decide)), map_zero, add_zero]
      · rw [show pr 0 y = 0 from Subtype.ext (coordProj_of_mem_ne y.2 (by decide)), show pr 1 y = y
          from Subtype.ext (coordProj_of_mem_same y.2), map_zero, zero_add])

/-- Bilinear map on `Fin n → R` defined by structure constants `c : Fin n → Fin n → Fin n → R`. -/
@[expose]
def coordBilin (R : Type*) [CommRing R] {n : ℕ} (c : Fin n → Fin n → Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R (fun u v k ↦ ∑ a : Fin n, ∑ b : Fin n, u a * v b * c a b k)
    (fun _ _ _ ↦ by ext k; simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by ext k; simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by ext k; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by ext k; simp [mul_left_comm, mul_assoc, Finset.mul_sum])

@[simp] theorem coordBilin_apply {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → Fin n → Fin n → R)
    (u v : Fin n → R) (k : Fin n) :
    coordBilin R c u v k = ∑ a : Fin n, ∑ b : Fin n, u a * v b * c a b k := rfl

/-- If every nonzero structure constant `c a b k` satisfies `p a + p b + γ = p k`, then
`coordBilin R c` is homogeneous of parity `γ` with respect to `coordGrading R p`. -/
theorem isHomogeneousBilinearMap_coordBilin {R : Type*} [CommRing R] {n : ℕ}
    {p : Fin n → ZMod 2} {γ : ZMod 2} {c : Fin n → Fin n → Fin n → R}
    (hc : ∀ a b k, c a b k ≠ 0 → p a + p b + γ = p k) :
    IsHomogeneousBilinearMap (coordGrading R p) γ (coordBilin R c) := by
  intro i j u v hu hv k hk; simp only [coordBilin_apply]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases ha : p a = i
  · by_cases hb : p b = j
    · have hcab : c a b k = 0 := by_contra fun hne ↦
        hk ((hc a b k hne).symm.trans (by rw [ha, hb]))
      simp [hcab]
    · simp [hv b hb]
  · simp [hu a ha]

private lemma coord_hom_two {n : ℕ} {p : Fin n → ZMod 2} {a₁ b₁ k₁ a₂ b₂ k₂ : Fin n}
    (hp₁ : p a₁ + p b₁ + 1 = p k₁) (hp₂ : p a₂ + p b₂ + 1 = p k₂) {R : Type*} [Ring R]
    (c₁ c₂ : R) (a b k : Fin n) (h : (if a = a₁ ∧ b = b₁ ∧ k = k₁ then c₁
      else if a = a₂ ∧ b = b₂ ∧ k = k₂ then c₂ else 0) ≠ 0) : p a + p b + 1 = p k := by
  by_cases h1 : a = a₁ ∧ b = b₁ ∧ k = k₁; · rcases h1 with ⟨rfl, rfl, rfl⟩; exact hp₁
  by_cases h2 : a = a₂ ∧ b = b₂ ∧ k = k₂; · rcases h2 with ⟨rfl, rfl, rfl⟩; exact hp₂
  simp [h1, h2] at h

/-! #### Example 2.1, its repaired associative product, and its induced odd Lie superalgebra -/

/-- Parity assignment `p = ![0, 1]` on `Fin 2 → R` for Example 2.1 (`e₁` even, `e₂` odd). -/
def ex21Parity : Fin 2 → ZMod 2 := ![0, 1]
/-- Superspace direct-sum decomposition for `ex21Parity`. -/
noncomputable scoped instance instDecompositionEx21 (R : Type*) [Ring R] :
    DirectSum.Decomposition (coordGrading R ex21Parity) := decompositionCoordGrading R ex21Parity

/-- Product `μ(e₁, e₂) = -μ(e₂, e₁) = e₁`, `μ(e₂, e₂) = e₂`, `μ(e₁, e₁) = 0` from Example 2.1. -/
def ex21Mul (R : Type*) [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  coordBilin R fun a b k ↦ if a = 0 ∧ b = 1 ∧ k = 0 then 1 else if a = 1 ∧ b = 0 ∧ k = 0
    then -1 else if a = 1 ∧ b = 1 ∧ k = 1 then 1 else 0

/-- The product `ex21Mul R` has parity `1` with respect to `coordGrading R ex21Parity`. -/
theorem ex21Mul_isHomogeneousBilinearMap (R : Type*) [CommRing R] :
    IsHomogeneousBilinearMap (coordGrading R ex21Parity) 1 (ex21Mul R) :=
  isHomogeneousBilinearMap_coordBilin fun a b k ↦ by
    by_cases h1 : a = 0 ∧ b = 1 ∧ k = 0; · rcases h1 with ⟨rfl, rfl, rfl⟩; intro _; decide
    by_cases h2 : a = 1 ∧ b = 0 ∧ k = 0; · rcases h2 with ⟨rfl, rfl, rfl⟩; intro _; decide
    by_cases h3 : a = 1 ∧ b = 1 ∧ k = 1; · rcases h3 with ⟨rfl, rfl, rfl⟩; intro _; decide
    simp [h1, h2, h3]

/-- Example 2.1 associator defect: `ass_μ(e₂, e₂, e₁) = -2 • e₁`. -/
theorem ex21Mul_associator_e2_e2_e1 (R : Type*) [CommRing R] :
    LinearMap.mulAssociator (ex21Mul R) (Pi.single 1 1) (Pi.single 1 1) (Pi.single 0 1) =
      -((2 : R) • Pi.single 0 1) := by
  ext k; fin_cases k <;>
    simp [LinearMap.mulAssociator_apply, ex21Mul, Fin.sum_univ_two, two_smul, sub_eq_add_neg]

/-- Example 2.1 fails super-associativity whenever `(2 : R) ≠ 0`. -/
theorem ex21Mul_not_isSuperAssociativeSuper (R : Type*) [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ IsSuperAssociativeSuper (coordGrading R ex21Parity) 1 (ex21Mul R) := by
  intro ⟨_, hass⟩
  have hass0 := sub_eq_zero.mpr (hass (Pi.single 1 1) (Pi.single 1 1) (Pi.single 0 1))
  rw [← LinearMap.mulAssociator_apply, ex21Mul_associator_e2_e2_e1] at hass0
  have h0 := congrFun hass0 0; simp [h2] at h0

/-- Example 2.1 (`ex21Mul R`) is a Super-left-symmetric superalgebra of parity `1`. -/
theorem ex21Mul_isSuperLeftSymmetricSuper (R : Type*) [CommRing R] :
    IsSuperLeftSymmetricSuper (coordGrading R ex21Parity) 1 (ex21Mul R) := by
  refine ⟨ex21Mul_isHomogeneousBilinearMap R, fun {i j} {x y} z hx hy ↦ ?_⟩
  have hk11 : koszulSign (1 + 1 : ZMod 2) (1 + 1) = 1 := by decide
  have hk12 : koszulSign (1 : ZMod 2) (1 + 1) = 1 := by decide
  have hk21 : koszulSign (1 + 1 : ZMod 2) 1 = 1 := by decide
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · have hx1 := hx 1 (by decide : ex21Parity 1 ≠ 0)
    have hy1 := hy 1 (by decide : ex21Parity 1 ≠ 0)
    ext k; fin_cases k <;> simp [LinearMap.mulAssociator_apply, ex21Mul, Fin.sum_univ_two,
      shiftedKoszulSign_def, hx1, hy1]
  · have hx1 := hx 1 (by decide : ex21Parity 1 ≠ 0)
    have hy0 := hy 0 (by decide : ex21Parity 0 ≠ 1)
    ext k; (fin_cases k <;> simp [LinearMap.mulAssociator_apply, ex21Mul, Fin.sum_univ_two,
      shiftedKoszulSign_def, hx1, hy0, hk12]); ring
  · have hx0 := hx 0 (by decide : ex21Parity 0 ≠ 1)
    have hy1 := hy 1 (by decide : ex21Parity 1 ≠ 0)
    ext k; (fin_cases k <;> simp [LinearMap.mulAssociator_apply, ex21Mul, Fin.sum_univ_two,
      shiftedKoszulSign_def, hx0, hy1, hk21]); ring
  · have hx0 := hx 0 (by decide : ex21Parity 0 ≠ 1)
    have hy0 := hy 0 (by decide : ex21Parity 0 ≠ 1)
    ext k; fin_cases k <;> simp [LinearMap.mulAssociator_apply, ex21Mul, Fin.sum_univ_two,
      shiftedKoszulSign_def, hx0, hy0, hk11] <;> ring

/-- Example 2.1 fails Super-right-symmetry whenever `(2 : R) ≠ 0`
(`ass_μ(e₂, e₂, e₁) = -2 • e₁ ≠ 0 = ass_μ(e₂, e₁, e₂)`). -/
theorem ex21Mul_not_isSuperRightSymmetricSuper (R : Type*) [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ IsSuperRightSymmetricSuper (coordGrading R ex21Parity) 1 (ex21Mul R) := by
  intro ⟨_, hrs⟩
  have h := hrs (Pi.single 1 1)
    (pi_single_mem_coordGrading ex21Parity 1 (1 : R))
    (pi_single_mem_coordGrading ex21Parity 0 (1 : R))
  rw [ex21Mul_associator_e2_e2_e1] at h
  have h0 := congrFun h 0
  simp [LinearMap.mulAssociator_apply, ex21Mul, Fin.sum_univ_two, h2] at h0

/-- Example 2.1 fails Super-flexibility whenever `(2 : R) ≠ 0`
(`ass_μ(e₂, e₂, e₁) = -2 • e₁ ≠ 0 = ±ass_μ(e₁, e₂, e₂)`). -/
theorem ex21Mul_not_isSuperFlexibleSuper (R : Type*) [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ IsSuperFlexibleSuper (coordGrading R ex21Parity) 1 (ex21Mul R) := by
  intro ⟨_, hfl⟩
  have h := hfl
    (pi_single_mem_coordGrading ex21Parity 1 (1 : R))
    (pi_single_mem_coordGrading ex21Parity 1 (1 : R))
    (pi_single_mem_coordGrading ex21Parity 0 (1 : R))
  rw [ex21Mul_associator_e2_e2_e1] at h
  have h0 := congrFun h 0
  simp [LinearMap.mulAssociator_apply, ex21Mul, Fin.sum_univ_two, h2] at h0

/-- By Theorem 2.1 (left-symmetric case), `ex21Mul R` is Super-Lie admissible of parity `1`. -/
theorem ex21Mul_isSuperLieAdmissibleSuper (R : Type*) [CommRing R] :
    IsSuperLieAdmissibleSuper (coordGrading R ex21Parity) 1 (ex21Mul R) :=
  (ex21Mul_isSuperLeftSymmetricSuper R).isSuperLieAdmissibleSuper

/-- Repaired odd product `μ'(e₁, e₂) = e₁`, `μ'(e₂, e₂) = e₂`, and `0` on other basis pairs. -/
def ex21RepairedMul (R : Type*) [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  coordBilin R fun a b k ↦
    if a = 0 ∧ b = 1 ∧ k = 0 then 1 else if a = 1 ∧ b = 1 ∧ k = 1 then 1 else 0

/-- The repaired product `ex21RepairedMul R` is a Super-associative superalgebra of parity `1`. -/
theorem ex21RepairedMul_isSuperAssociativeSuper (R : Type*) [CommRing R] :
    IsSuperAssociativeSuper (coordGrading R ex21Parity) 1 (ex21RepairedMul R) :=
  ⟨isHomogeneousBilinearMap_coordBilin (coord_hom_two (by decide) (by decide) (1 : R) 1),
    fun u v w ↦ by ext k; fin_cases k <;> simp [ex21RepairedMul, Fin.sum_univ_two] <;> ring⟩

/-- Over any nontrivial commutative ring `R`, `ex21RepairedMul R` is not supercommutative of
parity `1` (`μ'(e₁, e₂) = e₁ ≠ 0 = μ'(e₂, e₁)`). -/
theorem ex21RepairedMul_not_isSuperCommutativeSuper (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsSuperCommutativeSuper (coordGrading R ex21Parity) 1 (ex21RepairedMul R) := by
  intro ⟨_, hcomm⟩
  have h0 := congrFun (hcomm (pi_single_mem_coordGrading ex21Parity 0 (1 : R))
    (pi_single_mem_coordGrading ex21Parity 1 (1 : R))) 0
  simp [ex21RepairedMul, Fin.sum_univ_two] at h0

/-- The induced parity-shifted supercommutator of `ex21Mul R` satisfies `[e₁, e₂]_μ = 2 • e₁`. -/
theorem ex21Bracket_e1_e2 (R : Type*) [CommRing R] : superLieAdmissibleBracket
    (coordGrading R ex21Parity) 1 (ex21Mul R) (Pi.single 0 1) (Pi.single 1 1) =
    (2 : R) • Pi.single 0 1 := by
  have hk12 : koszulSign (1 : ZMod 2) 2 = 1 := by decide
  rw [superLieAdmissibleBracket_apply_of_mem _ 1 _ (pi_single_mem_coordGrading ex21Parity 0 (1 : R))
    (pi_single_mem_coordGrading ex21Parity 1 (1 : R))]
  ext k; fin_cases k <;> simp [ex21Mul, Fin.sum_univ_two, shiftedKoszulSign_def, ex21Parity,
    hk12, sub_eq_add_neg, one_add_one_eq_two]

/-- The induced bracket `[·, ·]_μ` of `ex21Mul R` defines an odd `IsSuperLieSuperalgebra` on
`Fin 2 → R` even though `ex21Mul R` itself fails super-associativity when `(2 : R) ≠ 0`. -/
theorem ex21Bracket_isSuperLieSuperalgebra (R : Type*) [CommRing R] :
    IsSuperLieSuperalgebra (coordGrading R ex21Parity) 1
      (superLieAdmissibleBracket (coordGrading R ex21Parity) 1 (ex21Mul R)) := by
  refine ⟨isHomogeneousBilinearMap_superLieAdmissibleBracket (ex21Mul_isHomogeneousBilinearMap R),
    fun {_ _} {_ _} hx hy ↦ superLieAdmissibleBracket_skew (ex21Mul R) hx hy,
    fun {_ _ _} {_ _ _} hx hy hz ↦ ?_⟩
  have hk : koszulSign (1 + 1 : ZMod 2) (1 + 1) = 1 ∧ koszulSign (1 + 1 : ZMod 2) 1 = 1 ∧
      koszulSign (1 : ZMod 2) (1 + 1) = 1 ∧ koszulSign (1 + 1 : ZMod 2) (1 + 1 + 1) = 1 := by
    decide
  have hbr :=
    isHomogeneousBilinearMap_superLieAdmissibleBracket (ex21Mul_isHomogeneousBilinearMap R)
  have hb (p : Fin 2) := pi_single_mem_coordGrading ex21Parity p (1 : R)
  have br_eq {p q : ZMod 2} {u v : Fin 2 → R} (hu : u ∈ coordGrading R ex21Parity p)
      (hv : v ∈ coordGrading R ex21Parity q) :=
    superLieAdmissibleBracket_apply_of_mem (coordGrading R ex21Parity) 1 (ex21Mul R) hu hv
  have hbasis (a b c : Fin 2) :
      let br := superLieAdmissibleBracket (coordGrading R ex21Parity) 1 (ex21Mul R)
      shiftedKoszulSign 1 (ex21Parity a) (ex21Parity c) • br (Pi.single a 1)
          (br (Pi.single b 1) (Pi.single c 1)) + shiftedKoszulSign 1 (ex21Parity b)
          (ex21Parity a) • br (Pi.single b 1) (br (Pi.single c 1) (Pi.single a 1)) +
        shiftedKoszulSign 1 (ex21Parity c) (ex21Parity b) •
          br (Pi.single c 1) (br (Pi.single a 1) (Pi.single b 1)) = 0 := by
    dsimp only; rw [br_eq (hb a) (hbr (hb b) (hb c)), br_eq (hb b) (hb c),
      br_eq (hb b) (hbr (hb c) (hb a)), br_eq (hb c) (hb a),
      br_eq (hb c) (hbr (hb a) (hb b)), br_eq (hb a) (hb b)]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> (ext m; fin_cases m <;> simp [ex21Mul,
      Fin.sum_univ_two, shiftedKoszulSign_def, ex21Parity, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2])
  have decomp {l : ZMod 2} {u : Fin 2 → R} (hu : u ∈ coordGrading R ex21Parity l) :
      ∃ (a : Fin 2) (c : R), ex21Parity a = l ∧ u = c • Pi.single a 1 := by
    rcases eq_zero_or_eq_one l with rfl | rfl
    · exact ⟨0, u 0, rfl, by ext m; fin_cases m <;> simp [hu 1 (by decide : ex21Parity 1 ≠ 0)]⟩
    · exact ⟨1, u 1, rfl, by ext m; fin_cases m <;> simp [hu 0 (by decide : ex21Parity 0 ≠ 1)]⟩
  rcases decomp hx with ⟨a, cx, rfl, rfl⟩; rcases decomp hy with ⟨b, cy, rfl, rfl⟩; rcases
    decomp hz with ⟨c, cz, rfl, rfl⟩
  have h := congrArg (fun v ↦ (cx * cy * cz) • v) (hbasis a b c); simp only [smul_add,
    smul_zero, map_smul, LinearMap.smul_apply] at h ⊢
  simpa only [smul_smul, mul_assoc, mul_left_comm, mul_comm, smul_comm (cx * (cy * cz))] using h

/-- By Corollary 2.1, `ex21RepairedMul R` is also Super-Lie admissible of parity `1`. -/
theorem ex21RepairedMul_isSuperLieAdmissibleSuper (R : Type*) [CommRing R] :
    IsSuperLieAdmissibleSuper (coordGrading R ex21Parity) 1 (ex21RepairedMul R) :=
  (ex21RepairedMul_isSuperAssociativeSuper R).isSuperLieAdmissibleSuper

/-! #### Example 2.2: Supercommutative odd associative superalgebra -/

/-- Parity assignment `p = ![0, 0, 1]` on `Fin 3 → R` for Example 2.2 (`e₁, e₂` even, `e₃` odd). -/
def ex22Parity : Fin 3 → ZMod 2 := ![0, 0, 1]
/-- Superspace direct-sum decomposition for `ex22Parity`. -/
noncomputable scoped instance instDecompositionEx22 (R : Type*) [Ring R] :
    DirectSum.Decomposition (coordGrading R ex22Parity) := decompositionCoordGrading R ex22Parity

/-- Odd bilinear product `μ(e₁, e₂) = -μ(e₂, e₁) = e₃` on `Fin 3 → R` from Example 2.2. -/
def ex22Mul (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  coordBilin R fun a b k ↦ if a = 0 ∧ b = 1 ∧ k = 2 then 1
    else if a = 1 ∧ b = 0 ∧ k = 2 then -1 else 0

/-- Example 2.2 defines a Super-associative superalgebra of parity `1`. -/
theorem ex22Mul_isSuperAssociativeSuper (R : Type*) [CommRing R] :
    IsSuperAssociativeSuper (coordGrading R ex22Parity) 1 (ex22Mul R) :=
  ⟨isHomogeneousBilinearMap_coordBilin (coord_hom_two (by decide) (by decide) (1 : R) (-1)),
    fun u v w ↦ by ext k; fin_cases k <;> simp [ex22Mul, Fin.sum_univ_three]⟩

/-- Example 2.2 defines a supercommutative superalgebra of parity `1`. -/
theorem ex22Mul_isSuperCommutativeSuper (R : Type*) [CommRing R] :
    IsSuperCommutativeSuper (coordGrading R ex22Parity) 1 (ex22Mul R) := by
  refine ⟨(ex22Mul_isSuperAssociativeSuper R).1, fun {i j} {x y} hx hy ↦ ?_⟩
  have h1 {u v : Fin 3 → R}
      (h : u ∈ coordGrading R ex22Parity 1 ∨ v ∈ coordGrading R ex22Parity 1) :
      ex22Mul R u v = 0 := by
    rcases h with h | h <;> (ext k; fin_cases k <;> simp [ex22Mul, Fin.sum_univ_three,
      h 0 (by decide : ex22Parity 0 ≠ 1), h 1 (by decide : ex22Parity 1 ≠ 1)])
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · ext k; fin_cases k <;> simp [ex22Mul, Fin.sum_univ_three, shiftedKoszulSign_def]; ring
  · simp [h1 (.inr hy), h1 (.inl hy)]
  · simp [h1 (.inl hx), h1 (.inr hx)]
  · rw [h1 (.inl hx), h1 (.inl hy), smul_zero]

/-! #### Example 2.3: Odd Super-Lie superalgebra -/

/-- Parity assignment `p = ![0, 1, 1]` on `Fin 3 → R` for Example 2.3 (`e₁` even, `e₂, e₃` odd). -/
def ex23Parity : Fin 3 → ZMod 2 := ![0, 1, 1]
/-- Superspace direct-sum decomposition for `ex23Parity`. -/
noncomputable scoped instance instDecompositionEx23 (R : Type*) [Ring R] :
    DirectSum.Decomposition (coordGrading R ex23Parity) := decompositionCoordGrading R ex23Parity

/-- Odd super-skewsymmetric bracket `[e₂, e₃] = -[e₃, e₂] = e₂` on `Fin 3 → R` from
Example 2.3. -/
def ex23Bracket (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  coordBilin R fun a b k ↦ if a = 1 ∧ b = 2 ∧ k = 1 then 1
    else if a = 2 ∧ b = 1 ∧ k = 1 then -1 else 0

/-- Example 2.3 defines an odd Super-Lie superalgebra (`IsSuperLieSuperalgebra` of parity `1`). -/
theorem ex23Bracket_isSuperLieSuperalgebra (R : Type*) [CommRing R] :
    IsSuperLieSuperalgebra (coordGrading R ex23Parity) 1 (ex23Bracket R) := by
  have hk11 : koszulSign (1 + 1 : ZMod 2) (1 + 1) = 1 := by decide
  have h0 {u v : Fin 3 → R}
      (h : u ∈ coordGrading R ex23Parity 0 ∨ v ∈ coordGrading R ex23Parity 0) :
      ex23Bracket R u v = 0 := by
    rcases h with h | h <;> (ext a; fin_cases a <;> simp [ex23Bracket, Fin.sum_univ_three,
      h 1 (by decide : ex23Parity 1 ≠ 0), h 2 (by decide : ex23Parity 2 ≠ 0)])
  refine ⟨isHomogeneousBilinearMap_coordBilin (coord_hom_two (by decide) (by decide) (1 : R) (-1)),
    fun {i j} {x y} hx hy ↦ ?_, fun {i j k} {x y z} hx hy hz ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [h0 (.inl hx), h0 (.inl hy)]
    · simp [h0 (.inl hx), h0 (.inr hx)]
    · simp [h0 (.inr hy), h0 (.inl hy)]
    · ext a; fin_cases a <;>
        simp [ex23Bracket, Fin.sum_univ_three, shiftedKoszulSign_def, hk11]; ring
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    all_goals try simp [h0, hx, hy, hz]
    ext a; fin_cases a <;>
      simp [ex23Bracket, Fin.sum_univ_three, shiftedKoszulSign_def, hk11]; ring

end CoordinateGrading

end Papers.arxiv_2407_00618
