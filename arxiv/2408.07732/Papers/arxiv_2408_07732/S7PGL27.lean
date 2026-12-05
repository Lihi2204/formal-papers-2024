module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "A note about solvable and
   non-solvable finite groups of the same order type", arXiv:2408.07732 (v1),
   https://arxiv.org/abs/2408.07732v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderType
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Cardinality, Non-Solvability, and Exponent Type of $S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$

This module establishes the group-theoretic invariants of the seventh building-block group
$S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$ (realized canonically as `PGL(2, ZMod 7)`, corresponding to
`SmallGroup(336, 208)`) in Peter Müller's counterexample (`arXiv:2408.07732v1`) to John G.
Thompson's order-type solvability question:

1. **Cardinality and derived subgroup**: $|S_7| = 336$, the derived subgroup $[S_7, S_7]$ equals
   the image of $\mathrm{PSL}_2(\mathbb{F}_7) \hookrightarrow \mathrm{PGL}_2(\mathbb{F}_7)$ and is
   isomorphic to the simple perfect group $\mathrm{PSL}_2(\mathbb{F}_7)$, and $S_7$ is not solvable.
2. **Cayley–Hamilton Lucas-alpha parametrization of $\mathrm{PGL}_2(K)$**: for every $2 \times 2$
   matrix $M$ over a commutative ring, $M^n = \alpha_n(\mathrm{tr}\,M, \det M)\,M +
   \beta_n(\mathrm{tr}\,M, \det M)\,I_2$ where $(\alpha_n, \beta_n)$ satisfies the linear
   recurrence $(\alpha_0, \beta_0) = (0, 1)$, $(\alpha_{n+1}, \beta_{n+1}) =
   (t \alpha_n + \beta_n, -\delta \alpha_n)$. Over any field $K$, a non-scalar element
   $[M] \in \mathrm{PGL}_2(K)$ satisfies $[M]^n = 1$ if and only if $\alpha_n(\mathrm{tr}\,M,
   \det M) = 0$, and normalizing upper-triangular versus non-upper-triangular coset representatives
   yields a canonical bijection $\mathrm{PGL}_2(K) \simeq (K^\times \times K) \oplus
   (K \times K \times K^\times)$.
3. **Exponent and exponent type of $S_7$**: every $g \in S_7$ satisfies $g^{168} = 1$, $S_7$
   contains an element of order $8$ and has group exponent $168$, and $e_{S_7}(n) =
   \mathrm{tableExpS7}(\gcd(n, 168))$ for every $n \in \mathbb{N}$.

## Main declarations

- `MullerOrderType.S7`: canonical realization $S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$.
- `MullerOrderType.s7_natCard`: $|S_7| = 336$.
- `MullerOrderType.s7_commutator_eq_range_toPGL`: $[S_7, S_7]$ equals the range of
  `Matrix.ProjectiveSpecialLinearGroup.toPGL`.
- `MullerOrderType.s7DerivedEquivPSL`: multiplicative isomorphism
  $\mathrm{PSL}_2(\mathbb{F}_7) \simeq^* [S_7, S_7]$.
- `MullerOrderType.s7_derived_isPerfect`: the derived subgroup $[S_7, S_7]$ is perfect.
- `MullerOrderType.s7_not_isSolvable`: $S_7$ is not solvable.
- `MullerOrderType.tableExpS7`: tabular values of $e_{S_7}(d)$ across divisors $d \mid 168$.
- `MullerOrderType.s7_pow_168`: every $g \in S_7$ satisfies $g^{168} = 1$.
- `MullerOrderType.s7_exponentType`: $e_{S_7}(n) = \mathrm{tableExpS7}(\gcd(n, 168))$ for all
  $n \in \mathbb{N}$.
- `MullerOrderType.s7_exists_orderOf_eight`: $S_7$ contains an element of order $8$.
- `MullerOrderType.s7_exponent`: $\mathrm{exp}(S_7) = 168$.

## Source correspondence

- `order_type.tex`:
  - Table 1, row $S_7$ (line 78, `(336, 208)`, $\mathrm{PGL}_2(7)$): `MullerOrderType.S7`,
    `MullerOrderType.s7_natCard`.
  - Section 2, non-solvability via perfection of $S_7' = \mathrm{PSL}_2(7)$ (lines 101–102):
    `MullerOrderType.s7_commutator_eq_range_toPGL`, `MullerOrderType.s7DerivedEquivPSL`,
    `MullerOrderType.s7_derived_isPerfect`, `MullerOrderType.s7_not_isSolvable`.
  - Section 2, exponent $168$ and divisor values $e_{S_7}(d)$ (lines 96–98, 104–110, 121–136):
    `MullerOrderType.tableExpS7`, `MullerOrderType.s7_pow_168`, `MullerOrderType.s7_exponentType`,
    `MullerOrderType.s7_exists_orderOf_eight`, `MullerOrderType.s7_exponent`.

## Formalization Notes

None.
-/

public section

open scoped MatrixGroups commutatorElement

namespace MullerOrderType

/-! ### 1. Carrier, Cardinality, Perfect Derived Subgroup, and Non-Solvability -/

/-- The seventh building-block group $S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$ of order $336$,
corresponding to `SmallGroup(336, 208)`. -/
abbrev S7 : Type := PGL(2, ZMod 7)

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The projective general linear group $S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$ has order $336$. -/
theorem s7_natCard : Nat.card S7 = 336 := by
  rw [TauCeti.natCard_PGL_fin_two (ZMod 7), ZMod.card 7]
  decide

private lemma psl27_isPerfect : Group.IsPerfect PSL(2, ZMod 7) := by
  have hSL : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) :=
    ⟨Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard
      (by rw [Nat.card_zmod]; decide)⟩
  infer_instance

/-- The derived subgroup $[S_7, S_7]$ equals the image of the canonical embedding
$\mathrm{PSL}_2(\mathbb{F}_7) \hookrightarrow \mathrm{PGL}_2(\mathbb{F}_7)$. -/
theorem s7_commutator_eq_range_toPGL :
    _root_.commutator S7 =
      (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range := by
  let ι := Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)
  have hPerfect : Group.IsPerfect PSL(2, ZMod 7) := psl27_isPerfect
  apply le_antisymm
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g₁, g₂, rfl⟩
    induction g₁ using Matrix.ProjGenLinGroup.induction_on with | mk A₁ =>
    induction g₂ using Matrix.ProjGenLinGroup.induction_on with | mk A₂ =>
    rw [← map_commutatorElement]
    have hdet : ((⁅A₁, A₂⁆ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
        Matrix (Fin 2) (Fin 2) (ZMod 7)).det = 1 := by
      have hd : Matrix.GeneralLinearGroup.det ⁅A₁, A₂⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
      exact congrArg Units.val hd
    refine ⟨QuotientGroup.mk' _ ⟨(⁅A₁, A₂⁆ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)).1, hdet⟩,
      ?_⟩
    change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL _) = _
    congr 1
    ext i j
    rfl
  · rw [MonoidHom.range_eq_map, ← Group.IsPerfect.commutator_eq_top (G := PSL(2, ZMod 7)),
      _root_.commutator, _root_.commutator, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top

/-- Canonical multiplicative isomorphism $\mathrm{PSL}_2(\mathbb{F}_7) \simeq^* [S_7, S_7]$. -/
noncomputable def s7DerivedEquivPSL : PSL(2, ZMod 7) ≃* ↥(_root_.commutator S7) :=
  (MonoidHom.ofInjective
    (Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (n := Fin 2) (R := ZMod 7))).trans
    { toFun := fun x ↦ ⟨x.1, s7_commutator_eq_range_toPGL.symm ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, s7_commutator_eq_range_toPGL ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- The derived subgroup $[S_7, S_7] \cong \mathrm{PSL}_2(\mathbb{F}_7)$ is perfect. -/
theorem s7_derived_isPerfect : Group.IsPerfect ↥(_root_.commutator S7) := by
  have hPerfect : Group.IsPerfect PSL(2, ZMod 7) := psl27_isPerfect
  exact Group.IsPerfect.ofSurjective (f := s7DerivedEquivPSL.toMonoidHom)
    s7DerivedEquivPSL.surjective

/-- The group $S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$ is not solvable. -/
theorem s7_not_isSolvable : ¬ Group.IsSolvable S7 := by
  intro hSolv
  have hPerfect : Group.IsPerfect PSL(2, ZMod 7) := psl27_isPerfect
  have hSimple : IsSimpleGroup PSL(2, ZMod 7) :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard
      (by rw [Nat.card_zmod]; decide)
  have hPSL : Group.IsSolvable PSL(2, ZMod 7) :=
    Group.isSolvable_of_isSolvable_injective
      (Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (n := Fin 2) (R := ZMod 7))
  exact Group.IsPerfect.not_isSolvable PSL(2, ZMod 7) hPSL

/-! ### 2. Cayley–Hamilton Lucas-Alpha Recurrence for $2 \times 2$ Matrices -/

private def lucasAlpha {R : Type*} [CommRing R] (t δ : R) : ℕ → R × R
  | 0 => (0, 1)
  | n + 1 =>
    let p := lucasAlpha t δ n
    (t * p.1 + p.2, -δ * p.1)

private lemma cayley_hamilton_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma matrix_pow_eq_lucasAlpha {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (n : ℕ) :
    M ^ n = (lucasAlpha M.trace M.det n).1 • M +
      (lucasAlpha M.trace M.det n).2 • (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction n with
  | zero => simp [lucasAlpha]
  | succ k ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, ← sq, cayley_hamilton_fin_two,
      one_mul, smul_sub, smul_smul, smul_smul]
    ext i j
    simp only [lucasAlpha, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private def IsScalarMat2 {R : Type*} [Zero R] (M : Matrix (Fin 2) (Fin 2) R) : Prop :=
  M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1

private lemma mk_pow_eq_one_iff_lucasAlpha {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K)
    (hns : ¬ IsScalarMat2 (g : Matrix (Fin 2) (Fin 2) K)) (n : ℕ) :
    (Matrix.ProjGenLinGroup.mk g) ^ n = 1 ↔
      (lucasAlpha (g : Matrix (Fin 2) (Fin 2) K).trace
        (g : Matrix (Fin 2) (Fin 2) K).det n).1 = 0 := by
  let M : Matrix (Fin 2) (Fin 2) K := g
  let a : K := (lucasAlpha M.trace M.det n).1
  let b : K := (lucasAlpha M.trace M.det n).2
  have hpow : ((g ^ n : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      a • M + b • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [Units.val_pow_eq_pow_val]
    exact matrix_pow_eq_lucasAlpha M n
  rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ha0 ↦ ?_⟩
  · by_contra ha
    have hmat : Matrix.scalar (Fin 2) (u : K) = a • M + b • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [← hpow, ← hu]; rfl
    have h01 : M 0 1 = 0 := by
      have e := congrFun (congrFun hmat 0) 1
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_eq_mul, mul_zero, add_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left ha
    have h10 : M 1 0 = 0 := by
      have e := congrFun (congrFun hmat 1) 0
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_zero, add_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left ha
    have hdiag : M 0 0 = M 1 1 := by
      have e0 := congrFun (congrFun hmat 0) 0
      have e1 := congrFun (congrFun hmat 1) 1
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e0 e1
      exact mul_left_cancel₀ ha (by linear_combination e1 - e0)
    exact hns ⟨h01, h10, hdiag⟩
  · have hb_mat : ((g ^ n : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        b • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [hpow, show a = 0 from ha0, zero_smul, zero_add]
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hdet0 : ((g ^ n : Matrix.GeneralLinearGroup (Fin 2) K) :
          Matrix (Fin 2) (Fin 2) K).det = 0 := by
        rw [hb_mat, hb0, zero_smul, Matrix.det_zero]
      exact (g ^ n).det_ne_zero hdet0
    refine ⟨Units.mk0 b hb_ne, Units.ext ?_⟩
    rw [hb_mat, Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-! ### 3. Explicit Coset Parametrization of $\mathrm{PGL}_2(K)$ -/

private def upperMat {R : Type*} [Zero R] [One R] (u p : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then u else p) else (if j = 0 then 0 else 1)

private def lowerOneMat {R : Type*} [Ring R] (a t δ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else a * (t - a) - δ) else (if j = 0 then 1 else t - a)

private lemma det_upperMat {R : Type*} [CommRing R] (u p : R) :
    (upperMat u p).det = u := by
  rw [Matrix.det_fin_two]
  simp [upperMat]

private lemma trace_upperMat {R : Type*} [AddCommMonoid R] [Zero R] [One R] (u p : R) :
    (upperMat u p).trace = u + 1 := by
  rw [Matrix.trace_fin_two]
  simp [upperMat]

private lemma det_lowerOneMat {R : Type*} [CommRing R] (a t δ : R) :
    (lowerOneMat a t δ).det = δ := by
  rw [Matrix.det_fin_two]
  simp only [lowerOneMat, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

private lemma trace_lowerOneMat {R : Type*} [CommRing R] (a t δ : R) :
    (lowerOneMat a t δ).trace = t := by
  rw [Matrix.trace_fin_two]
  simp only [lowerOneMat, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

private def upperGL {K : Type*} [Field K] (u : Kˣ) (p : K) :
    Matrix.GeneralLinearGroup (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (upperMat (u : K) p)
    (by rw [det_upperMat]; exact u.ne_zero)

private def lowerOneGL {K : Type*} [Field K] (a t : K) (δ : Kˣ) :
    Matrix.GeneralLinearGroup (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (lowerOneMat a t (δ : K))
    (by rw [det_lowerOneMat]; exact δ.ne_zero)

@[simp]
private lemma coe_upperGL {K : Type*} [Field K] (u : Kˣ) (p : K) :
    (upperGL u p : Matrix (Fin 2) (Fin 2) K) = upperMat (u : K) p := rfl

@[simp]
private lemma coe_lowerOneGL {K : Type*} [Field K] (a t : K) (δ : Kˣ) :
    (lowerOneGL a t δ : Matrix (Fin 2) (Fin 2) K) = lowerOneMat a t (δ : K) := rfl

private def pgl2Param {K : Type*} [Field K] : (Kˣ × K) ⊕ (K × K × Kˣ) → PGL(2, K)
  | Sum.inl (u, p) => Matrix.ProjGenLinGroup.mk (upperGL u p)
  | Sum.inr (a, t, δ) => Matrix.ProjGenLinGroup.mk (lowerOneGL a t δ)

private lemma mul_scalar_apply {K : Type*} [Field K] (g : Matrix.GeneralLinearGroup (Fin 2) K)
    (c : Kˣ) (i j : Fin 2) :
    ((g * Matrix.GeneralLinearGroup.scalar (Fin 2) c : Matrix.GeneralLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) i j = (g : Matrix (Fin 2) (Fin 2) K) i j * (c : K) := by
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.mul_diagonal]

private lemma pgl2Param_injective {K : Type*} [Field K] :
    Function.Injective (pgl2Param (K := K)) := by
  rintro (⟨u₁, p₁⟩ | ⟨a₁, t₁, δ₁⟩) (⟨u₂, p₂⟩ | ⟨a₂, t₂, δ₂⟩) h
  · rw [pgl2Param, pgl2Param, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    have hc1 : (c : K) = 1 := by
      have e := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hc 1 1
      rw [mul_scalar_apply] at e
      simpa [upperMat] using e
    have hu : u₁ = u₂ := Units.ext <| by
      have e := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hc 0 0
      rw [mul_scalar_apply, hc1, mul_one] at e
      simpa [upperMat] using e
    have hp : p₁ = p₂ := by
      have e := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hc 0 1
      rw [mul_scalar_apply, hc1, mul_one] at e
      simpa [upperMat] using e
    rw [hu, hp]
  · rw [pgl2Param, pgl2Param, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    have e := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hc 1 0
    rw [mul_scalar_apply] at e
    simp [upperMat, lowerOneMat] at e
  · rw [pgl2Param, pgl2Param, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    have e := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hc 1 0
    rw [mul_scalar_apply] at e
    simp only [coe_lowerOneGL, coe_upperGL, lowerOneMat, upperMat, Matrix.of_apply, Fin.isValue,
      one_ne_zero, ↓reduceIte, one_mul] at e
    exact False.elim (c.ne_zero e)
  · rw [pgl2Param, pgl2Param, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    have hc1 : (c : K) = 1 := by
      have e := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hc 1 0
      rw [mul_scalar_apply] at e
      simpa [lowerOneMat] using e
    have ha : a₁ = a₂ := by
      have e := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hc 0 0
      rw [mul_scalar_apply, hc1, mul_one] at e
      simpa [lowerOneMat] using e
    have ht : t₁ = t₂ := by
      have e := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hc 1 1
      rw [mul_scalar_apply, hc1, mul_one] at e
      simp only [coe_lowerOneGL, lowerOneMat, Matrix.of_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte, ha] at e
      exact sub_left_inj.mp e
    have hδ : δ₁ = δ₂ := Units.ext <| by
      have e := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hc 0 1
      rw [mul_scalar_apply, hc1, mul_one] at e
      simp only [coe_lowerOneGL, lowerOneMat, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero, ha, ht] at e
      exact sub_right_inj.mp e
    rw [ha, ht, hδ]

private lemma pgl2Param_surjective {K : Type*} [Field K] :
    Function.Surjective (pgl2Param (K := K)) := by
  intro x
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  let M : Matrix (Fin 2) (Fin 2) K := g
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]; exact g.det_ne_zero
  by_cases h10 : M 1 0 = 0
  · have hprod : M 0 0 * M 1 1 ≠ 0 := by rwa [h10, mul_zero, sub_zero] at hdet
    have h00 : M 0 0 ≠ 0 := left_ne_zero_of_mul hprod
    have h11 : M 1 1 ≠ 0 := right_ne_zero_of_mul hprod
    refine ⟨Sum.inl (Units.mk0 (M 0 0 * (M 1 1)⁻¹) (mul_ne_zero h00 (inv_ne_zero h11)),
      M 0 1 * (M 1 1)⁻¹), ?_⟩
    rw [pgl2Param, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨Units.mk0 (M 1 1) h11, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
    rw [mul_scalar_apply]
    fin_cases i <;> fin_cases j <;>
      simp [upperMat, M, h10, inv_mul_cancel_right₀ h11]
  · let c : Kˣ := Units.mk0 (M 1 0) h10
    refine ⟨Sum.inr (M 0 0 * (M 1 0)⁻¹, (M 0 0 + M 1 1) * (M 1 0)⁻¹, c⁻¹ ^ 2 * g.det), ?_⟩
    rw [pgl2Param, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨c, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
    rw [mul_scalar_apply]
    fin_cases i <;> fin_cases j
    · simp [lowerOneMat, c, M, inv_mul_cancel_right₀ h10]
    · simp only [Fin.zero_eta, Fin.mk_one, coe_lowerOneGL, lowerOneMat, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, Units.val_mk0, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_fin_two, c]
      change _ = M 0 1
      change (M 0 0 * (M 1 0)⁻¹ * ((M 0 0 + M 1 1) * (M 1 0)⁻¹ - M 0 0 * (M 1 0)⁻¹) -
        ((M 1 0)⁻¹ ^ 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))) * M 1 0 = M 0 1
      field_simp [h10]
      ring
    · simp [lowerOneMat, c, M]
    · simp only [Fin.mk_one, coe_lowerOneGL, lowerOneMat, Matrix.of_apply, Fin.isValue,
        one_ne_zero, ↓reduceIte, Units.val_mk0, c]
      change ((M 0 0 + M 1 1) * (M 1 0)⁻¹ - M 0 0 * (M 1 0)⁻¹) * M 1 0 = M 1 1
      field_simp [h10]
      ring

private noncomputable def pgl2Equiv (K : Type*) [Field K] :
    ((Kˣ × K) ⊕ (K × K × Kˣ)) ≃ PGL(2, K) :=
  Equiv.ofBijective pgl2Param ⟨pgl2Param_injective, pgl2Param_surjective⟩

private lemma pgl2Param_inl_pow_eq_one_iff {K : Type*} [Field K] (u : Kˣ) (p : K) (n : ℕ) :
    (pgl2Param (Sum.inl (u, p))) ^ n = 1 ↔
      (u = 1 ∧ p = 0) ∨ (lucasAlpha ((u : K) + 1) (u : K) n).1 = 0 := by
  by_cases hup : u = 1 ∧ p = 0
  · rcases hup with ⟨rfl, rfl⟩
    have hone : upperGL (1 : Kˣ) (0 : K) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat]
    simp [pgl2Param, hone]
  · have hns : ¬ IsScalarMat2 (upperGL u p : Matrix (Fin 2) (Fin 2) K) := by
      rintro ⟨h01, _, hdiag⟩
      simp only [coe_upperGL, upperMat, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero] at h01 hdiag
      exact hup ⟨Units.ext hdiag, h01⟩
    rw [pgl2Param, mk_pow_eq_one_iff_lucasAlpha (upperGL u p) hns n]
    simp only [coe_upperGL, trace_upperMat, det_upperMat, hup, false_or]

private lemma pgl2Param_inr_pow_eq_one_iff {K : Type*} [Field K] (a t : K) (δ : Kˣ) (n : ℕ) :
    (pgl2Param (Sum.inr (a, t, δ))) ^ n = 1 ↔ (lucasAlpha t (δ : K) n).1 = 0 := by
  have hns : ¬ IsScalarMat2 (lowerOneGL a t δ : Matrix (Fin 2) (Fin 2) K) := by
    rintro ⟨_, h10, _⟩
    simp [lowerOneMat] at h10
  rw [pgl2Param, mk_pow_eq_one_iff_lucasAlpha (lowerOneGL a t δ) hns n]
  simp [trace_lowerOneMat, det_lowerOneMat]

private lemma natCard_subtype_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : Nat.card {x : α // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma pgl2_exponentType {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    Monoid.exponentType PGL(2, K) n =
      (Finset.univ.filter fun q : K × K ↦
        q.1 ≠ 0 ∧ ((q.1 = 1 ∧ q.2 = 0) ∨ (lucasAlpha (q.1 + 1) q.1 n).1 = 0)).card +
      Fintype.card K *
        (Finset.univ.filter fun q : K × K ↦ q.2 ≠ 0 ∧ (lucasAlpha q.1 q.2 n).1 = 0).card := by
  let P₁ : Kˣ × K → Prop := fun q ↦
    (q.1 = 1 ∧ q.2 = 0) ∨ (lucasAlpha ((q.1 : K) + 1) (q.1 : K) n).1 = 0
  let P₂ : K × K × Kˣ → Prop := fun r ↦ (lucasAlpha r.2.1 (r.2.2 : K) n).1 = 0
  let e0 : Monoid.powSolSet n PGL(2, K) ≃
      {s : (Kˣ × K) ⊕ (K × K × Kˣ) // (pgl2Param s) ^ n = 1} :=
    { toFun := fun x ↦ ⟨(pgl2Equiv K).symm x.1, by
        have hx : pgl2Param ((pgl2Equiv K).symm x.1) = x.1 := (pgl2Equiv K).apply_symm_apply x.1
        rw [hx]
        exact Monoid.mem_powSolSet_iff.mp x.2⟩
      invFun := fun s ↦ ⟨pgl2Equiv K s.1, Monoid.mem_powSolSet_iff.mpr s.2⟩
      left_inv := fun x ↦ Subtype.ext ((pgl2Equiv K).apply_symm_apply x.1)
      right_inv := fun s ↦ Subtype.ext ((pgl2Equiv K).symm_apply_apply s.1) }
  let eSum : {s : (Kˣ × K) ⊕ (K × K × Kˣ) // (pgl2Param s) ^ n = 1} ≃
      {q : Kˣ × K // P₁ q} ⊕ {r : K × K × Kˣ // P₂ r} :=
    { toFun
        | ⟨Sum.inl q, hq⟩ => Sum.inl ⟨q, (pgl2Param_inl_pow_eq_one_iff q.1 q.2 n).mp hq⟩
        | ⟨Sum.inr r, hr⟩ => Sum.inr ⟨r, (pgl2Param_inr_pow_eq_one_iff r.1 r.2.1 r.2.2 n).mp hr⟩
      invFun
        | Sum.inl ⟨q, hq⟩ => ⟨Sum.inl q, (pgl2Param_inl_pow_eq_one_iff q.1 q.2 n).mpr hq⟩
        | Sum.inr ⟨r, hr⟩ => ⟨Sum.inr r, (pgl2Param_inr_pow_eq_one_iff r.1 r.2.1 r.2.2 n).mpr hr⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun | Sum.inl ⟨_, _⟩ => rfl | Sum.inr ⟨_, _⟩ => rfl }
  let eInl : {q : Kˣ × K // P₁ q} ≃
      {q : K × K // q.1 ≠ 0 ∧ ((q.1 = 1 ∧ q.2 = 0) ∨ (lucasAlpha (q.1 + 1) q.1 n).1 = 0)} :=
    { toFun := fun ⟨⟨u, p⟩, h⟩ ↦ ⟨((u : K), p), u.ne_zero, by
        rcases h with ⟨rfl, rfl⟩ | h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr h⟩
      invFun := fun ⟨⟨x, p⟩, hx, h⟩ ↦ ⟨(Units.mk0 x hx, p), by
        rcases h with ⟨rfl, rfl⟩ | h
        · exact Or.inl ⟨Units.ext rfl, rfl⟩
        · exact Or.inr h⟩
      left_inv := fun ⟨⟨u, p⟩, _⟩ ↦ Subtype.ext (Prod.ext (Units.ext rfl) rfl)
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  let eInr : {r : K × K × Kˣ // P₂ r} ≃
      K × {q : K × K // q.2 ≠ 0 ∧ (lucasAlpha q.1 q.2 n).1 = 0} :=
    { toFun := fun ⟨⟨a, t, δ⟩, h⟩ ↦ ⟨a, ⟨(t, (δ : K)), δ.ne_zero, h⟩⟩
      invFun := fun ⟨a, ⟨⟨t, y⟩, hy, h⟩⟩ ↦ ⟨(a, t, Units.mk0 y hy), h⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl (Units.ext rfl)))
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _, _⟩⟩ ↦ rfl }
  rw [Monoid.exponentType_def, Nat.card_congr (e0.trans eSum), Nat.card_sum, Nat.card_congr eInl,
    Nat.card_congr eInr, Nat.card_prod, Nat.card_eq_fintype_card (α := K),
    natCard_subtype_eq_card_filter, natCard_subtype_eq_card_filter]

/-! ### 4. Exponent, Element of Order $8$, and Full Exponent Type of $S_7$ -/

/-- Tabular values of the exponent type $e_{S_7}(d)$ across the divisors $d \mid 168$
(evaluating to $|S_7| = 336$ at $d = 168$ and outside proper divisors). -/
@[expose] def tableExpS7 : ℕ → ℕ
  | 1 => 1
  | 2 => 50
  | 3 => 57
  | 4 => 92
  | 6 => 162
  | 7 => 49
  | 8 => 176
  | 12 => 204
  | 14 => 98
  | 21 => 105
  | 24 => 288
  | 28 => 140
  | 42 => 210
  | 56 => 224
  | 84 => 252
  | _ => 336

private def lucasMod7 (t d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := lucasMod7 t d n
    ((t * p.1 + p.2) % 7, (6 * d * p.1) % 7)

private lemma lucasMod7_fst_lt (t d n : ℕ) : (lucasMod7 t d n).1 < 7 := by
  cases n with
  | zero => simp [lucasMod7]
  | succ _ => exact Nat.mod_lt _ (by decide)

private lemma lucasAlpha_zmod7 (t δ : ZMod 7) (n : ℕ) :
    lucasAlpha t δ n = (((lucasMod7 t.val δ.val n).1 : ZMod 7),
      ((lucasMod7 t.val δ.val n).2 : ZMod 7)) := by
  induction n with
  | zero => simp [lucasAlpha, lucasMod7]
  | succ k ih =>
    simp only [lucasAlpha, lucasMod7, ih, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val, Prod.mk.injEq, true_and]
    have h6 : ((6 : ℕ) : ZMod 7) = -1 := by decide
    rw [h6]
    ring

private lemma lucasAlpha_zmod7_fst_eq_zero_iff (t δ : ZMod 7) (n : ℕ) :
    (lucasAlpha t δ n).1 = 0 ↔ (lucasMod7 t.val δ.val n).1 = 0 := by
  rw [congrArg Prod.fst (lucasAlpha_zmod7 t δ n)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.cast_zero]⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (lucasMod7_fst_lt t.val δ.val n), ZMod.val_zero] at hv

private def sum7 (g : ℕ → ℕ) : ℕ :=
  g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + g 6)))))

private def countGrid7 (B : ℕ → ℕ → Bool) : ℕ :=
  sum7 fun i ↦ sum7 fun j ↦ if B i j then 1 else 0

private lemma sum_zmod7_val (g : ℕ → ℕ) : (∑ a : ZMod 7, g a.val) = sum7 g := by
  change (∑ a : Fin 7, g a.val) = sum7 g
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  rfl

private lemma card_filter_zmod7_prod (P : ZMod 7 × ZMod 7 → Prop) [DecidablePred P]
    (B : ℕ → ℕ → Bool) (hB : ∀ a b : ZMod 7, P (a, b) ↔ B a.val b.val = true) :
    (Finset.univ.filter P).card = countGrid7 B := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hterm : ∀ a : ZMod 7, (∑ b : ZMod 7, if P (a, b) then 1 else 0) =
      sum7 fun j ↦ if B a.val j then 1 else 0 := fun a ↦ by
    rw [← sum_zmod7_val]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [hB a b]
  simp_rw [hterm]
  exact sum_zmod7_val (fun i ↦ sum7 fun j ↦ if B i j then 1 else 0)

private def allLucas678Zero : Bool :=
  (List.range 7).all fun t ↦ (List.range 7).all fun d ↦
    (d == 0) || ((lucasMod7 t d 6).1 == 0) ||
      ((lucasMod7 t d 7).1 == 0) || ((lucasMod7 t d 8).1 == 0)

private lemma allLucas678Zero_eq_true : allLucas678Zero = true := by decide

private lemma zmod7_lucasAlpha_678 (t δ : ZMod 7) (hδ : δ ≠ 0) :
    (lucasAlpha t δ 6).1 = 0 ∨ (lucasAlpha t δ 7).1 = 0 ∨ (lucasAlpha t δ 8).1 = 0 := by
  simp only [lucasAlpha_zmod7_fst_eq_zero_iff]
  have hall := allLucas678Zero_eq_true
  simp only [allLucas678Zero, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall t.val (ZMod.val_lt t) δ.val (ZMod.val_lt δ) with ((hd0 | h6) | h7) | h8
  · exact False.elim (hδ ((ZMod.val_eq_zero δ).mp hd0))
  · exact Or.inl h6
  · exact Or.inr (Or.inl h7)
  · exact Or.inr (Or.inr h8)

private lemma s7_pow_6_or_7_or_8 (g : S7) : g ^ 6 = 1 ∨ g ^ 7 = 1 ∨ g ^ 8 = 1 := by
  obtain ⟨⟨u, p⟩ | ⟨a, t, δ⟩, rfl⟩ := pgl2Param_surjective g
  · simp only [pgl2Param_inl_pow_eq_one_iff]
    rcases zmod7_lucasAlpha_678 ((u : ZMod 7) + 1) (u : ZMod 7) u.ne_zero with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))
  · simp only [pgl2Param_inr_pow_eq_one_iff]
    exact zmod7_lucasAlpha_678 t (δ : ZMod 7) δ.ne_zero

/-- Every element $g \in S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$ satisfies $g^{168} = 1$. -/
theorem s7_pow_168 : ∀ g : S7, g ^ 168 = 1 := fun g ↦ by
  rcases s7_pow_6_or_7_or_8 g with h | h | h
  · rw [show (168 : ℕ) = 6 * 28 by decide, pow_mul, h, one_pow]
  · rw [show (168 : ℕ) = 7 * 24 by decide, pow_mul, h, one_pow]
  · rw [show (168 : ℕ) = 8 * 21 by decide, pow_mul, h, one_pow]

private def inlPred7 (n u p : ℕ) : Bool :=
  !(u == 0) && (((u == 1) && (p == 0)) || ((lucasMod7 ((u + 1) % 7) u n).1 == 0))

private def inrPred7 (n t d : ℕ) : Bool :=
  !(d == 0) && ((lucasMod7 t d n).1 == 0)

private lemma zmod7_eq_one_iff_val {x : ZMod 7} : x = 1 ↔ x.val = 1 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ ZMod.val_injective 7 (h.trans (rfl : (1 : ZMod 7).val = 1).symm)⟩

private lemma zmod7_val_add_one (x : ZMod 7) : (x + 1).val = (x.val + 1) % 7 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_one, ← Nat.cast_add]
  exact ZMod.val_natCast (n := 7) (x.val + 1)

private lemma s7_exponentType_eq_countGrid7 (n : ℕ) :
    Monoid.exponentType S7 n = countGrid7 (inlPred7 n) + 7 * countGrid7 (inrPred7 n) := by
  rw [pgl2_exponentType, ZMod.card 7]
  congr 1
  · refine card_filter_zmod7_prod _ (inlPred7 n) fun a b ↦ ?_
    simp only [inlPred7, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq, ne_eq, ZMod.val_eq_zero, zmod7_eq_one_iff_val, lucasAlpha_zmod7_fst_eq_zero_iff,
      zmod7_val_add_one]
  · congr 1
    refine card_filter_zmod7_prod _ (inrPred7 n) fun a b ↦ ?_
    simp only [inrPred7, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
      ne_eq, ZMod.val_eq_zero, lucasAlpha_zmod7_fst_eq_zero_iff]

private def tableOrderS7 : ℕ → ℕ
  | 1 => 1
  | 2 => 49
  | 3 => 56
  | 4 => 42
  | 6 => 56
  | 7 => 48
  | 8 => 84
  | _ => 0

private lemma dvd_6_7_8_mem {m : ℕ} (hpos : 0 < m) (h : m ∣ 6 ∨ m ∣ 7 ∨ m ∣ 8) :
    m ∈ ({1, 2, 3, 4, 6, 7, 8} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h with hd | hd | hd
  · have hle := Nat.le_of_dvd (by decide) hd
    have h4 : m ≠ 4 := by rintro rfl; exact (by decide : ¬ 4 ∣ 6) hd
    have h5 : m ≠ 5 := by rintro rfl; exact (by decide : ¬ 5 ∣ 6) hd
    omega
  · have hle := Nat.le_of_dvd (by decide) hd
    have h2 : m ≠ 2 := by rintro rfl; exact (by decide : ¬ 2 ∣ 7) hd
    have h3 : m ≠ 3 := by rintro rfl; exact (by decide : ¬ 3 ∣ 7) hd
    have h4 : m ≠ 4 := by rintro rfl; exact (by decide : ¬ 4 ∣ 7) hd
    have h5 : m ≠ 5 := by rintro rfl; exact (by decide : ¬ 5 ∣ 7) hd
    have h6 : m ≠ 6 := by rintro rfl; exact (by decide : ¬ 6 ∣ 7) hd
    omega
  · have hle := Nat.le_of_dvd (by decide) hd
    have h3 : m ≠ 3 := by rintro rfl; exact (by decide : ¬ 3 ∣ 8) hd
    have h5 : m ≠ 5 := by rintro rfl; exact (by decide : ¬ 5 ∣ 8) hd
    have h6 : m ≠ 6 := by rintro rfl; exact (by decide : ¬ 6 ∣ 8) hd
    have h7 : m ≠ 7 := by rintro rfl; exact (by decide : ¬ 7 ∣ 8) hd
    omega

private lemma s7_orderOf_mem (x : S7) : orderOf x ∈ ({1, 2, 3, 4, 6, 7, 8} : Finset ℕ) :=
  dvd_6_7_8_mem (orderOf_pos x) <| by
    rcases s7_pow_6_or_7_or_8 x with h | h | h
    · exact Or.inl (orderOf_dvd_of_pow_eq_one h)
    · exact Or.inr (Or.inl (orderOf_dvd_of_pow_eq_one h))
    · exact Or.inr (Or.inr (orderOf_dvd_of_pow_eq_one h))

private lemma s7_orderType_of_not_mem {k : ℕ}
    (hk : k ∉ ({1, 2, 3, 4, 6, 7, 8} : Finset ℕ)) : Monoid.orderType S7 k = 0 := by
  rw [Monoid.orderType_def]
  have hemp : Monoid.orderSlice k S7 = ∅ := by
    ext x
    simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hk (hx ▸ s7_orderOf_mem x)
  rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

private lemma s7_orderType_eq_tableOrderS7 (k : ℕ) :
    Monoid.orderType S7 k = tableOrderS7 k := by
  have he2 : Monoid.exponentType S7 2 = 50 := by rw [s7_exponentType_eq_countGrid7]; decide
  have he3 : Monoid.exponentType S7 3 = 57 := by rw [s7_exponentType_eq_countGrid7]; decide
  have he4 : Monoid.exponentType S7 4 = 92 := by rw [s7_exponentType_eq_countGrid7]; decide
  have he6 : Monoid.exponentType S7 6 = 162 := by rw [s7_exponentType_eq_countGrid7]; decide
  have he7 : Monoid.exponentType S7 7 = 49 := by rw [s7_exponentType_eq_countGrid7]; decide
  have he8 : Monoid.exponentType S7 8 = 176 := by rw [s7_exponentType_eq_countGrid7]; decide
  rw [Monoid.exponentType_eq_sum_divisors (by decide),
    show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    Monoid.orderType_one] at he2
  rw [Monoid.exponentType_eq_sum_divisors (by decide),
    show Nat.divisors 3 = {1, 3} by decide, Finset.sum_pair (by decide),
    Monoid.orderType_one] at he3
  rw [Monoid.exponentType_eq_sum_divisors (by decide),
    show Nat.divisors 4 = {1, 2, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), Monoid.orderType_one] at he4
  rw [Monoid.exponentType_eq_sum_divisors (by decide),
    show Nat.divisors 6 = {1, 2, 3, 6} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), Monoid.orderType_one] at he6
  rw [Monoid.exponentType_eq_sum_divisors (by decide),
    show Nat.divisors 7 = {1, 7} by decide, Finset.sum_pair (by decide),
    Monoid.orderType_one] at he7
  rw [Monoid.exponentType_eq_sum_divisors (by decide),
    show Nat.divisors 8 = {1, 2, 4, 8} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), Monoid.orderType_one] at he8
  have ho1 : Monoid.orderType S7 1 = 1 := Monoid.orderType_one S7
  match k with
  | 1 | 2 | 3 | 4 | 6 | 7 | 8 => simp only [tableOrderS7]; omega
  | 0 | 5 => simp only [tableOrderS7]; exact s7_orderType_of_not_mem (by decide)
  | _ + 9 => simp only [tableOrderS7]; exact s7_orderType_of_not_mem (by simp)

private lemma s7_exponentType_of_ne_zero {d : ℕ} (hd0 : d ≠ 0) :
    Monoid.exponentType S7 d =
      1 + (if 2 ∣ d then 49 else 0) + (if 3 ∣ d then 56 else 0) +
        (if 4 ∣ d then 42 else 0) + (if 6 ∣ d then 56 else 0) +
        (if 7 ∣ d then 48 else 0) + (if 8 ∣ d then 84 else 0) := by
  let S : Finset ℕ := {1, 2, 3, 4, 6, 7, 8}
  rw [Monoid.exponentType_eq_sum_divisors hd0]
  simp_rw [s7_orderType_eq_tableOrderS7]
  rw [← Finset.sum_filter_add_sum_filter_not d.divisors (· ∈ S)]
  have hzero : ∑ k ∈ d.divisors.filter (fun k ↦ k ∉ S), tableOrderS7 k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkS := (Finset.mem_filter.mp hk).2
      match k with
      | 1 | 2 | 3 | 4 | 6 | 7 | 8 => exact False.elim (hkS (by simp [S]))
      | 0 | 5 | _ + 9 => rfl
  have hfilt : d.divisors.filter (· ∈ S) = S.filter (· ∈ d.divisors) := by
    ext k; simp [and_comm]
  rw [hzero, add_zero, hfilt, Finset.sum_filter]
  dsimp only [S]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Nat.mem_divisors, hd0, ne_eq, not_false_eq_true, and_true, one_dvd, ↓reduceIte,
    tableOrderS7]
  omega

private lemma dvd_168_cases {d : ℕ} (hd : d ∣ 168) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 12 ∨
      d = 14 ∨ d = 21 ∨ d = 24 ∨ d = 28 ∨ d = 42 ∨ d = 56 ∨ d = 84 ∨ d = 168 := by
  have hlt : d < 169 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
  have hmem : d ∈ (List.range 169).filter (fun k ↦ 168 % k == 0) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hlt, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩
  have hlist : (List.range 169).filter (fun k ↦ 168 % k == 0) =
      [1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56, 84, 168] := rfl
  rw [hlist] at hmem
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hmem

private lemma s7_exponentType_of_dvd {d : ℕ} (hd : d ∣ 168) :
    Monoid.exponentType S7 d = tableExpS7 d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact (by decide : ¬ (0 : ℕ) ∣ 168) hd
  rw [s7_exponentType_of_ne_zero hd0]
  rcases dvd_168_cases hd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Closed-form exponent type of $S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$ for all $n \in \mathbb{N}$:
$e_{S_7}(n) = \mathrm{tableExpS7}(\gcd(n, 168))$. -/
theorem s7_exponentType (n : ℕ) : Monoid.exponentType S7 n = tableExpS7 (n.gcd 168) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s7_pow_168 n]
  exact s7_exponentType_of_dvd (Nat.gcd_dvd_right n 168)

/-- The group $S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$ contains an element of exact order $8$
(witnessed by the projective class of the Fibonacci matrix $\begin{pmatrix} 0 & 1 \\ 1 & 1
\end{pmatrix}$). -/
theorem s7_exists_orderOf_eight : ∃ g : S7, orderOf g = 8 := by
  let g : S7 := pgl2Param (Sum.inr (0, 1, -1))
  have hg8 : g ^ 8 = 1 := by
    rw [pgl2Param_inr_pow_eq_one_iff, lucasAlpha_zmod7_fst_eq_zero_iff]
    change (lucasMod7 1 6 8).1 = 0
    decide
  have hg4 : g ^ 4 ≠ 1 := by
    rw [Ne, pgl2Param_inr_pow_eq_one_iff, lucasAlpha_zmod7_fst_eq_zero_iff]
    change (lucasMod7 1 6 4).1 ≠ 0
    decide
  have hdvd8 : orderOf g ∣ 8 := orderOf_dvd_of_pow_eq_one hg8
  have hndvd4 : ¬ orderOf g ∣ 4 := mt orderOf_dvd_iff_pow_eq_one.mp hg4
  have hle8 : orderOf g ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
  refine ⟨g, ?_⟩
  have hpos : 0 < orderOf g := orderOf_pos g
  rcases (show orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4 ∨
      orderOf g = 5 ∨ orderOf g = 6 ∨ orderOf g = 7 ∨ orderOf g = 8 by omega) with
    h | h | h | h | h | h | h | h
  all_goals first
    | exact h
    | (exfalso; rw [h] at hndvd4; exact hndvd4 (by decide))
    | (exfalso; rw [h] at hdvd8; exact (by decide : ¬ _ ∣ 8) hdvd8)

/-- The group exponent of $S_7 = \mathrm{PGL}_2(\mathbb{F}_7)$ equals $168$. -/
theorem s7_exponent : Monoid.exponent S7 = 168 := by
  have hEdvd : Monoid.exponent S7 ∣ 168 := Monoid.exponent_dvd_of_forall_pow_eq_one s7_pow_168
  have hEcard : Monoid.exponentType S7 (Monoid.exponent S7) = 336 := by
    rw [Monoid.exponentType_def]
    have huniv : Monoid.powSolSet (Monoid.exponent S7) S7 = Set.univ := by
      ext x
      simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
      exact Monoid.pow_exponent_eq_one x
    rw [huniv, Nat.card_congr (Equiv.Set.univ S7), s7_natCard]
  rw [s7_exponentType_of_dvd hEdvd] at hEcard
  rcases dvd_168_cases hEdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first | exact h | (exfalso; rw [h] at hEcard; revert hEcard; decide)

end MullerOrderType
