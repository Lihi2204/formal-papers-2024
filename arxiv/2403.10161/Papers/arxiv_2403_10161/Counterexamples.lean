module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Lande and Anil Khairnar,
   "Generalized zero-divisor graph of *-rings", arXiv:2403.10161 (2024-03-15),
   https://arxiv.org/abs/2403.10161. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2403_10161.Defs
public import Papers.arxiv_2403_10161.Neighborhoods

/-!
# Generalized Zero-Divisor Graphs: Counterexamples to Unrepaired Paper Claims

This module constructs explicit counterexamples and witnesses on canonical rings showing why each
missing hypothesis repaired in `Neighborhoods.lean` and the companion modules is necessary in
Anita Lande and Anil Khairnar, *Generalized zero-divisor graph of $*$-rings*
(`Generalized_zero_divisor_graph_of_star_rings.tex`,
`arXiv:2403.10161`), strictly inside `namespace Papers.arxiv_2403_10161`:

1. **Auxiliary algebraic rings**: `ConjDual` (commutative dual-number $*$-ring $R[\varepsilon]$
   with $(a + b\varepsilon)^* = a - b\varepsilon$) and `ToeplitzRing` (the integral monoid
   $*$-ring on `Semigroup.BicyclicMonoid`).
2. **Neighborhood and power-adjacency counterexamples**: $\mathbb{Z}_8$, $\mathbb{Z}_4$, and
   `SwapProd (ZMod 3)` for the neighborhood lemma (`lines 140–159`) and `\label{lem5.2}(2)`
   (`line 164`).
3. **Diameter, girth, and finiteness counterexamples**: $\mathbb{Z}_2$, $\mathbb{Z}_4$,
   $\mathbb{Z}_2 \times \mathbb{Z}_2$, and $\mathbb{Z}_2^3$ for `\label{thm 1}` (`line 221`);
   $M_1(\mathbb{Z}_2)$, $M_1(\mathbb{Z}_4)$, and $M_2(\mathbb{Z}_1)$ for `\label{thm 2.10}`
   (`line 228`); $\mathbb{Z}_2 \times \mathbb{Z}_2$ and `ConjDual (ZMod 3)` for
   `\label{prop 1}` (`lines 255, 257`); and $\mathbb{Z}$ for the finiteness lemma (`line 311`).
4. **Completeness, star graph, and direct product counterexamples**: `SwapProd (ZMod 2)` for the
   completeness theorem (`line 334`), `ConjDual (ZMod 3)` for `\label{lem 2.3}` (`line 348`),
   and `ToeplitzRing × ToeplitzRing` for Patil–Waphare's `\label{thm5.9}` (`line 388`).

## Main declarations

* `Papers.arxiv_2403_10161.ConjDual`, `Papers.arxiv_2403_10161.ToeplitzRing`.
* `Papers.arxiv_2403_10161.neighborSet_genZeroDivisorGraph_zmod_eight_not_subset`,
  `Papers.arxiv_2403_10161.neighborSet_genZeroDivisorGraph_zmod_four_ne_univ`,
  `Papers.arxiv_2403_10161.neighborSet_genZeroDivisorGraph_swapProd_zmod_three_ne`,
  `Papers.arxiv_2403_10161.not_adj_sq_zmod_eight`.
* `Papers.arxiv_2403_10161.not_connected_genZeroDivisorGraph_zmod_two`,
  `Papers.arxiv_2403_10161.ediam_genZeroDivisorGraph_zmod_four`,
  `Papers.arxiv_2403_10161.ediam_genZeroDivisorGraph_zmod_two_prod`,
  `Papers.arxiv_2403_10161.ediam_genZeroDivisorGraph_zmod_two_cube`.
* `Papers.arxiv_2403_10161.not_connected_genZeroDivisorGraph_mat_one_zmod_two`,
  `Papers.arxiv_2403_10161.ediam_egirth_genZeroDivisorGraph_mat_one_zmod_four`,
  `Papers.arxiv_2403_10161.not_connected_genZeroDivisorGraph_mat_two_zmod_one`.
* `Papers.arxiv_2403_10161.egirth_genZeroDivisorGraph_zmod_two_prod`,
  `Papers.arxiv_2403_10161.one_add_eps_isUnit_conjDual_zmod_three`,
  `Papers.arxiv_2403_10161.infinite_int_and_finite_neighborSet_genZeroDivisorGraph`.
* `Papers.arxiv_2403_10161.swapProd_zmod_two_abelian_ringEquiv_prod_and_not_complete`,
  `Papers.arxiv_2403_10161.genZeroDivisorGraph_conjDual_zmod_three_eq_starGraph_and_star_ne`,
  `Papers.arxiv_2403_10161.not_connected_starZeroDivisorGraph_toeplitzRing_prod`.

## Source correspondence

* Neighborhood lemma (`lines 140–159`): `neighborSet_genZeroDivisorGraph_zmod_eight_not_subset`,
  `neighborSet_genZeroDivisorGraph_zmod_four_ne_univ`,
  `posPow_one_self_zmod_four_and_sq_notMem`,
  `neighborSet_genZeroDivisorGraph_swapProd_zmod_three_ne`.
* `\label{lem5.2}(2)` (`line 164`): `not_adj_sq_zmod_eight`.
* `\label{thm 1}` (`line 221`): `not_connected_genZeroDivisorGraph_zmod_two`,
  `ediam_genZeroDivisorGraph_zmod_four`, `ediam_genZeroDivisorGraph_zmod_two_prod`,
  `edist_witness_zmod_two_cube`, `ediam_genZeroDivisorGraph_zmod_two_cube`.
* `\label{thm 2.10}` (`line 228`): `not_connected_genZeroDivisorGraph_mat_one_zmod_two`,
  `ediam_egirth_genZeroDivisorGraph_mat_one_zmod_four`,
  `not_connected_genZeroDivisorGraph_mat_two_zmod_one`.
* `\label{prop 1}` (`lines 255, 257`): `egirth_genZeroDivisorGraph_zmod_two_prod`,
  `one_add_eps_isUnit_conjDual_zmod_three`.
* Finiteness lemma (`line 311`): `infinite_int_and_finite_neighborSet_genZeroDivisorGraph`.
* Completeness theorem (`line 334`): `swapProd_zmod_two_abelian_ringEquiv_prod_and_not_complete`.
* `\label{lem 2.3}` (`line 348`):
  `genZeroDivisorGraph_conjDual_zmod_three_eq_starGraph_and_star_ne`.
* `\label{thm5.9}` (`line 388`, Patil–Waphare Thm 2.4):
  `not_connected_starZeroDivisorGraph_toeplitzRing_prod`.

## Formalization Notes

All counterexamples in this module correspond directly to the omissions and overstatements in the
source paper documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_10161

open SimpleGraph

/-! ### 1. Auxiliary Algebraic Counterexample Rings -/

section AlgebraicConstructions

/-- Dual numbers `re + im * ε` (`ε^2 = 0`) over a commutative ring `R`, equipped with the
conjugation involution `(a + b * ε)* = a - b * ε`. -/
@[ext]
structure ConjDual (R : Type*) where
  /-- Constant part `a` of `a + b * ε`. -/
  re : R
  /-- Nilpotent part `b` of `a + b * ε`. -/
  im : R

namespace ConjDual

section Basic

variable {R : Type*}

/-- Extensionality characterization for `ConjDual R`. -/
theorem ext_iff' {x y : ConjDual R} : x = y ↔ x.re = y.re ∧ x.im = y.im :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ ConjDual.ext h1 h2⟩

/-- Decidable equality on `ConjDual R` inherited from `R`. -/
instance instDecidableEq [DecidableEq R] : DecidableEq (ConjDual R) :=
  fun x y ↦ decidable_of_iff (x.re = y.re ∧ x.im = y.im) ext_iff'.symm

/-- Finiteness of `ConjDual R` inherited from `R`. -/
instance instFinite [Finite R] : Finite (ConjDual R) :=
  Finite.of_injective (fun z : ConjDual R ↦ (z.re, z.im)) fun _ _ h ↦
    ConjDual.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Conjugation involution `(a + b * ε)* = a - b * ε`. -/
instance instStar [Neg R] : Star (ConjDual R) where
  star z := ⟨z.re, -z.im⟩

@[simp, grind =]
theorem re_star [Neg R] (z : ConjDual R) : (star z).re = z.re :=
  rfl

@[simp, grind =]
theorem im_star [Neg R] (z : ConjDual R) : (star z).im = -z.im :=
  rfl

end Basic

section CommRing

variable {R : Type*} [CommRing R]

instance instZero : Zero (ConjDual R) := ⟨⟨0, 0⟩⟩
instance instOne : One (ConjDual R) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (ConjDual R) := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance instNeg : Neg (ConjDual R) := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance instSub : Sub (ConjDual R) := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance instMul : Mul (ConjDual R) :=
  ⟨fun x y ↦ ⟨x.re * y.re, x.re * y.im + x.im * y.re⟩⟩
instance instNatCast : NatCast (ConjDual R) := ⟨fun n ↦ ⟨n, 0⟩⟩
instance instIntCast : IntCast (ConjDual R) := ⟨fun z ↦ ⟨z, 0⟩⟩

@[simp, grind =] theorem re_zero : (0 : ConjDual R).re = 0 := rfl
@[simp, grind =] theorem im_zero : (0 : ConjDual R).im = 0 := rfl
@[simp, grind =] theorem re_one : (1 : ConjDual R).re = 1 := rfl
@[simp, grind =] theorem im_one : (1 : ConjDual R).im = 0 := rfl
@[simp, grind =] theorem re_add (x y : ConjDual R) : (x + y).re = x.re + y.re := rfl
@[simp, grind =] theorem im_add (x y : ConjDual R) : (x + y).im = x.im + y.im := rfl
@[simp, grind =] theorem re_neg (x : ConjDual R) : (-x).re = -x.re := rfl
@[simp, grind =] theorem im_neg (x : ConjDual R) : (-x).im = -x.im := rfl
@[simp, grind =] theorem re_sub (x y : ConjDual R) : (x - y).re = x.re - y.re := rfl
@[simp, grind =] theorem im_sub (x y : ConjDual R) : (x - y).im = x.im - y.im := rfl
@[simp, grind =] theorem re_mul (x y : ConjDual R) : (x * y).re = x.re * y.re := rfl
@[simp, grind =] theorem im_mul (x y : ConjDual R) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp, grind =] theorem re_natCast (n : ℕ) : (n : ConjDual R).re = n := rfl
@[simp, grind =] theorem im_natCast (n : ℕ) : (n : ConjDual R).im = 0 := rfl
@[simp, grind =] theorem re_intCast (z : ℤ) : (z : ConjDual R).re = z := rfl
@[simp, grind =] theorem im_intCast (z : ℤ) : (z : ConjDual R).im = 0 := rfl

/-- Commutative ring structure on `ConjDual R`. -/
instance instCommRing : CommRing (ConjDual R) where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  sub_eq_add_neg x y := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.cast_negSucc]
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

/-- Conjugation involution `StarRing` instance on `ConjDual R`. -/
instance instStarRing : StarRing (ConjDual R) where
  star_involutive x := by ext <;> simp
  star_mul x y := by ext <;> simp <;> ring
  star_add x y := by ext <;> simp [add_comm]

/-- Canonical ring isomorphism `ConjDual R ≃+* DualNumber R` forgetting the star involution. -/
@[expose] def ringEquivDualNumber : ConjDual R ≃+* DualNumber R where
  toFun z := TrivSqZeroExt.inl z.re + TrivSqZeroExt.inr z.im
  invFun w := ⟨w.fst, w.snd⟩
  left_inv z := by cases z; simp
  right_inv w := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp

@[simp]
theorem ringEquivDualNumber_apply (z : ConjDual R) :
    ringEquivDualNumber z = TrivSqZeroExt.inl z.re + TrivSqZeroExt.inr z.im :=
  rfl

@[simp]
theorem ringEquivDualNumber_symm_apply (w : DualNumber R) :
    ringEquivDualNumber.symm w = ⟨w.fst, w.snd⟩ :=
  rfl

end CommRing

end ConjDual

/-- The integral monoid $*$-ring `ℤ[Semigroup.BicyclicMonoid]` (algebraic Toeplitz ring),
wrapped as a dedicated type carrying the involution induced by `(a, b)* = (b, a)`. -/
@[ext]
structure ToeplitzRing where
  /-- Underlying element of `MonoidAlgebra ℤ Semigroup.BicyclicMonoid`. -/
  toAlg : MonoidAlgebra ℤ Semigroup.BicyclicMonoid

namespace ToeplitzRing

theorem toAlg_injective : Function.Injective toAlg := by
  intro x y h
  cases x; cases y; cases h; rfl

@[simp]
theorem toAlg_inj {x y : ToeplitzRing} : x.toAlg = y.toAlg ↔ x = y :=
  toAlg_injective.eq_iff

noncomputable instance instZero : Zero ToeplitzRing := ⟨⟨0⟩⟩
noncomputable instance instOne : One ToeplitzRing := ⟨⟨1⟩⟩
noncomputable instance instAdd : Add ToeplitzRing := ⟨fun x y ↦ ⟨x.toAlg + y.toAlg⟩⟩
noncomputable instance instMul : Mul ToeplitzRing := ⟨fun x y ↦ ⟨x.toAlg * y.toAlg⟩⟩
noncomputable instance instNeg : Neg ToeplitzRing := ⟨fun x ↦ ⟨-x.toAlg⟩⟩
noncomputable instance instSub : Sub ToeplitzRing := ⟨fun x y ↦ ⟨x.toAlg - y.toAlg⟩⟩
noncomputable instance instSMulNat : SMul ℕ ToeplitzRing := ⟨fun n x ↦ ⟨n • x.toAlg⟩⟩
noncomputable instance instSMulInt : SMul ℤ ToeplitzRing := ⟨fun z x ↦ ⟨z • x.toAlg⟩⟩
noncomputable instance instPow : Pow ToeplitzRing ℕ := ⟨fun x n ↦ ⟨x.toAlg ^ n⟩⟩
noncomputable instance instNatCast : NatCast ToeplitzRing := ⟨fun n ↦ ⟨n⟩⟩
noncomputable instance instIntCast : IntCast ToeplitzRing := ⟨fun z ↦ ⟨z⟩⟩

/-- Ring structure on `ToeplitzRing` transferred from
`MonoidAlgebra ℤ Semigroup.BicyclicMonoid`. -/
noncomputable instance instRing : Ring ToeplitzRing :=
  Function.Injective.ring toAlg toAlg_injective
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Star operation on `ToeplitzRing` induced by `Semigroup.BicyclicMonoid.instStarMul`. -/
noncomputable instance instStar : Star ToeplitzRing where
  star x := ⟨x.toAlg.mapDomain Star.star⟩

@[simp, grind =] theorem toAlg_zero : (0 : ToeplitzRing).toAlg = 0 := rfl
@[simp, grind =] theorem toAlg_one : (1 : ToeplitzRing).toAlg = 1 := rfl
@[simp, grind =] theorem toAlg_add (x y : ToeplitzRing) :
    (x + y).toAlg = x.toAlg + y.toAlg := rfl
@[simp, grind =] theorem toAlg_neg (x : ToeplitzRing) : (-x).toAlg = -x.toAlg := rfl
@[simp, grind =] theorem toAlg_sub (x y : ToeplitzRing) :
    (x - y).toAlg = x.toAlg - y.toAlg := rfl
@[simp, grind =] theorem toAlg_mul (x y : ToeplitzRing) :
    (x * y).toAlg = x.toAlg * y.toAlg := rfl
@[simp, grind =] theorem toAlg_star (x : ToeplitzRing) :
    (star x).toAlg = x.toAlg.mapDomain Star.star := rfl

private lemma mapDomain_star_involutive_aux (a : MonoidAlgebra ℤ Semigroup.BicyclicMonoid) :
    (a.mapDomain Star.star).mapDomain Star.star = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [MonoidAlgebra.mapDomain_add, hx, hy]
  | single m r => simp

private lemma mapDomain_star_mul_aux (a b : MonoidAlgebra ℤ Semigroup.BicyclicMonoid) :
    (a * b).mapDomain Star.star = b.mapDomain Star.star * a.mapDomain Star.star := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, mul_add, MonoidAlgebra.mapDomain_add, hx, hy]
  | single m₁ r₁ =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [add_mul, mul_add, MonoidAlgebra.mapDomain_add, hu, hv]
    | single m₂ r₂ => simp [star_mul, mul_comm r₁ r₂]

/-- Involution `StarRing` structure on `ToeplitzRing`. -/
noncomputable instance instStarRing : StarRing ToeplitzRing where
  star_involutive x := toAlg_injective (by
    change (x.toAlg.mapDomain Star.star).mapDomain Star.star = x.toAlg
    exact mapDomain_star_involutive_aux x.toAlg)
  star_mul x y := toAlg_injective (by
    change (x.toAlg * y.toAlg).mapDomain Star.star =
      y.toAlg.mapDomain Star.star * x.toAlg.mapDomain Star.star
    exact mapDomain_star_mul_aux x.toAlg y.toAlg)
  star_add x y := toAlg_injective (MonoidAlgebra.mapDomain_add Star.star x.toAlg y.toAlg)

/-- Basis monomial `r * m` in `ToeplitzRing`. -/
@[expose] noncomputable def single (m : Semigroup.BicyclicMonoid) (r : ℤ) : ToeplitzRing :=
  ⟨MonoidAlgebra.single m r⟩

/-- Definitional unfolding of `ToeplitzRing.single`. -/
theorem single_def (m : Semigroup.BicyclicMonoid) (r : ℤ) :
    single m r = ⟨MonoidAlgebra.single m r⟩ :=
  rfl

@[simp, grind =]
theorem toAlg_single (m : Semigroup.BicyclicMonoid) (r : ℤ) :
    (single m r).toAlg = MonoidAlgebra.single m r :=
  rfl

@[simp]
theorem single_mul_single (m₁ m₂ : Semigroup.BicyclicMonoid) (r₁ r₂ : ℤ) :
    single m₁ r₁ * single m₂ r₂ = single (m₁ * m₂) (r₁ * r₂) := by
  ext; simp

@[simp]
theorem star_single (m : Semigroup.BicyclicMonoid) (r : ℤ) :
    star (single m r) = single (star m) r := by
  ext; simp

@[simp]
theorem single_eq_zero_iff (m : Semigroup.BicyclicMonoid) (r : ℤ) :
    single m r = 0 ↔ r = 0 := by
  rw [← toAlg_inj]
  simp

theorem single_left_inj {r : ℤ} (hr : r ≠ 0) (m₁ m₂ : Semigroup.BicyclicMonoid) :
    single m₁ r = single m₂ r ↔ m₁ = m₂ := by
  rw [← toAlg_inj]
  simpa using MonoidAlgebra.single_left_inj hr (m₁ := m₁) (m₂ := m₂)

/-- The unilateral shift `s = single Semigroup.BicyclicMonoid.q 1` in `ToeplitzRing`. -/
@[expose] noncomputable def shift : ToeplitzRing :=
  single Semigroup.BicyclicMonoid.q 1

/-- The adjoint shift `ℓ = single Semigroup.BicyclicMonoid.p 1` in `ToeplitzRing`. -/
@[expose] noncomputable def coShift : ToeplitzRing :=
  single Semigroup.BicyclicMonoid.p 1

theorem shift_def : shift = single Semigroup.BicyclicMonoid.q 1 :=
  rfl

theorem coShift_def : coShift = single Semigroup.BicyclicMonoid.p 1 :=
  rfl

theorem coShift_eq_star_shift : coShift = star shift := by
  rw [coShift_def, shift_def, star_single, Semigroup.BicyclicMonoid.star_q]

theorem shift_ne_zero : shift ≠ 0 := by
  rw [shift_def, ne_eq, single_eq_zero_iff]
  decide

theorem coShift_mul_shift : coShift * shift = 1 := by
  rw [coShift_def, shift_def, single_mul_single, Semigroup.BicyclicMonoid.p_mul_q, one_mul,
    ← toAlg_inj, toAlg_single, toAlg_one, MonoidAlgebra.one_def]

theorem shift_mul_coShift_eq : shift * coShift = single ⟨1, 1⟩ 1 := by
  rw [shift_def, coShift_def, single_mul_single, Semigroup.BicyclicMonoid.q_mul_p, one_mul]

theorem shift_mul_coShift_ne_one : shift * coShift ≠ 1 := by
  rw [shift_def, coShift_def, single_mul_single, one_mul]
  intro h
  have h1 : single (1 : Semigroup.BicyclicMonoid) 1 = (1 : ToeplitzRing) := by
    rw [← toAlg_inj, toAlg_single, toAlg_one, MonoidAlgebra.one_def]
  rw [← h1, single_left_inj (by decide : (1 : ℤ) ≠ 0)] at h
  exact Semigroup.BicyclicMonoid.q_mul_p_ne_one h

theorem one_sub_shift_mul_coShift_mul_shift : (1 - shift * coShift) * shift = 0 := by
  rw [sub_mul, one_mul, mul_assoc, coShift_mul_shift, mul_one, sub_self]

theorem shift_mem_nonZeroTwoSidedZeroDivisors :
    shift ∈ nonZeroTwoSidedZeroDivisors ToeplitzRing := by
  refine ⟨shift_ne_zero, 1 - shift * coShift, sub_ne_zero.mpr shift_mul_coShift_ne_one.symm,
    Or.inr one_sub_shift_mul_coShift_mul_shift⟩

theorem nonempty_nonZeroTwoSidedZeroDivisors :
    (nonZeroTwoSidedZeroDivisors ToeplitzRing).Nonempty :=
  ⟨shift, shift_mem_nonZeroTwoSidedZeroDivisors⟩

end ToeplitzRing

end AlgebraicConstructions

/-! ### 2. Neighborhood and Power-Adjacency Counterexamples -/

section NeighborhoodAndPowerCounterexamples

section ZModNeighborhoods

open scoped Papers.arxiv_2403_10161.ZModStar

/-- `2 ∈ Z^*(ZMod 8)`. -/
theorem two_mem_zmod_eight : (2 : ZMod 8) ∈ nonZeroTwoSidedZeroDivisors (ZMod 8) :=
  ⟨by decide, 4, by decide, Or.inl (by decide)⟩

/-- `4 ∈ Z^*(ZMod 8)`. -/
theorem four_mem_zmod_eight : (4 : ZMod 8) ∈ nonZeroTwoSidedZeroDivisors (ZMod 8) :=
  ⟨by decide, 2, by decide, Or.inl (by decide)⟩

/-- `6 ∈ Z^*(ZMod 8)`. -/
theorem six_mem_zmod_eight : (6 : ZMod 8) ∈ nonZeroTwoSidedZeroDivisors (ZMod 8) :=
  ⟨by decide, 4, by decide, Or.inl (by decide)⟩

/-- `2 ∈ Z^*(ZMod 4)`. -/
theorem two_mem_zmod_four : (2 : ZMod 4) ∈ nonZeroTwoSidedZeroDivisors (ZMod 4) :=
  ⟨by decide, 2, by decide, Or.inl (by decide)⟩

/-- Counterexample to the unguarded neighborhood inclusions (`lines 140–159`, parts (1)–(2)):
in $\Gamma'(\mathbb{Z}_8)$, `4 = 2^2` lies in `N(2)` but not in `N(4)`, so
`¬ N(2) ⊆ N(4)`. -/
theorem neighborSet_genZeroDivisorGraph_zmod_eight_not_subset :
    let v2 : nonZeroTwoSidedZeroDivisors (ZMod 8) := ⟨2, two_mem_zmod_eight⟩
    let v4 : nonZeroTwoSidedZeroDivisors (ZMod 8) := ⟨4, four_mem_zmod_eight⟩
    posPow v2.1 2 = v4.1 ∧
      v4 ∈ (genZeroDivisorGraph (ZMod 8)).neighborSet v2 ∧
      v4 ∉ (genZeroDivisorGraph (ZMod 8)).neighborSet v4 ∧
      ¬ (genZeroDivisorGraph (ZMod 8)).neighborSet v2 ⊆
        (genZeroDivisorGraph (ZMod 8)).neighborSet v4 := by
  intro v2 v4
  have hpow : posPow v2.1 2 = v4.1 := by
    rw [posPow_eq_pow]
    decide
  have hmem : v4 ∈ (genZeroDivisorGraph (ZMod 8)).neighborSet v2 := by
    rw [mem_neighborSet, genZeroDivisorGraph_adj_iff_pow]
    refine ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 2, by omega, Or.inl ?_⟩
    rw [star_trivial]
    change (2 : ZMod 8) ^ 2 * 4 = 0
    decide
  have hnot : v4 ∉ (genZeroDivisorGraph (ZMod 8)).neighborSet v4 :=
    (genZeroDivisorGraph (ZMod 8)).notMem_neighborSet_self
  exact ⟨hpow, hmem, hnot, fun hsub ↦ hnot (hsub hmem)⟩

/-- Counterexample to `N(x) = Z^*(R)` for nonzero nilpotents (`lines 140–159`, part (3)):
in $\mathbb{Z}_4$, `2` is nonzero nilpotent (`2^2 = 0`), yet `v2 ∉ N(v2)`, so
`N(v2) ≠ Set.univ`. -/
theorem neighborSet_genZeroDivisorGraph_zmod_four_ne_univ :
    let v2 : nonZeroTwoSidedZeroDivisors (ZMod 4) := ⟨2, two_mem_zmod_four⟩
    (2 : ZMod 4) ≠ 0 ∧ IsNilpotent (2 : ZMod 4) ∧ (2 : ZMod 4) ^ 2 = 0 ∧
      v2 ∉ (genZeroDivisorGraph (ZMod 4)).neighborSet v2 ∧
      (genZeroDivisorGraph (ZMod 4)).neighborSet v2 ≠ Set.univ := by
  intro v2
  have hnot : v2 ∉ (genZeroDivisorGraph (ZMod 4)).neighborSet v2 :=
    (genZeroDivisorGraph (ZMod 4)).notMem_neighborSet_self
  refine ⟨by decide, ⟨2, by decide⟩, by decide, hnot, fun huniv ↦ hnot ?_⟩
  rw [huniv]
  trivial

/-- Witness for the missing `m ≥ 2` guard (`lines 140–159`, part (4)):
in $\mathbb{Z}_4$, `2^1 = 2` holds trivially for `m = 1`, yet `2^2 = 0 ∉ Z^*(\mathbb{Z}_4)`. -/
theorem posPow_one_self_zmod_four_and_sq_notMem :
    posPow (2 : ZMod 4) 1 = 2 ∧
      (2 : ZMod 4) ∈ nonZeroTwoSidedZeroDivisors (ZMod 4) ∧
      posPow (2 : ZMod 4) 2 = 0 ∧
      posPow (2 : ZMod 4) 2 ∉ nonZeroTwoSidedZeroDivisors (ZMod 4) := by
  have hsq0 : posPow (2 : ZMod 4) 2 = 0 := by
    rw [posPow_eq_pow]
    decide
  refine ⟨posPow_one 2, two_mem_zmod_four, hsq0, ?_⟩
  rw [hsq0]
  exact zero_notMem_nonZeroTwoSidedZeroDivisors

/-- Counterexample to `\label{lem5.2}(2)` (`line 164`): in $\Gamma'(\mathbb{Z}_8)$, `2` and `6`
are adjacent, yet `(2 : ZMod 8)^2 = (6 : ZMod 8)^2 = 4`, so `v2^2` and `v6^2` are equal and hence
not adjacent. -/
theorem not_adj_sq_zmod_eight :
    let v2 : nonZeroTwoSidedZeroDivisors (ZMod 8) := ⟨2, two_mem_zmod_eight⟩
    let v6 : nonZeroTwoSidedZeroDivisors (ZMod 8) := ⟨6, six_mem_zmod_eight⟩
    let v2Sq : nonZeroTwoSidedZeroDivisors (ZMod 8) := ⟨4, four_mem_zmod_eight⟩
    let v6Sq : nonZeroTwoSidedZeroDivisors (ZMod 8) := ⟨4, four_mem_zmod_eight⟩
    (genZeroDivisorGraph (ZMod 8)).Adj v2 v6 ∧
      (2 : ZMod 8) ^ 2 = 4 ∧ (6 : ZMod 8) ^ 2 = 4 ∧
      v2Sq = v6Sq ∧ ¬ (genZeroDivisorGraph (ZMod 8)).Adj v2Sq v6Sq := by
  intro v2 v6 v2Sq v6Sq
  have hadj : (genZeroDivisorGraph (ZMod 8)).Adj v2 v6 := by
    rw [genZeroDivisorGraph_adj_iff_pow]
    refine ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 3, by omega, Or.inl ?_⟩
    rw [star_trivial]
    change (2 : ZMod 8) ^ 3 * 6 = 0
    decide
  exact ⟨hadj, by decide, by decide, rfl, (genZeroDivisorGraph (ZMod 8)).loopless.irrefl v2Sq⟩

end ZModNeighborhoods

/-- `⟨(2, 0)⟩ ∈ Z^*(SwapProd (ZMod 3))`. -/
theorem two_zero_mem_swapProd_zmod_three :
    (⟨(2, 0)⟩ : SwapProd (ZMod 3)) ∈ nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 3)) := by
  rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
  exact ⟨Or.inl (by decide), 0, 1, Or.inr (by decide), by decide, by decide⟩

/-- `⟨(1, 0)⟩ ∈ Z^*(SwapProd (ZMod 3))`. -/
theorem one_zero_mem_swapProd_zmod_three :
    (⟨(1, 0)⟩ : SwapProd (ZMod 3)) ∈ nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 3)) := by
  rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
  exact ⟨Or.inl (by decide), 0, 1, Or.inr (by decide), by decide, by decide⟩

/-- Counterexample to `N(x) = N(x^k)` without excluding `x^k` and `x` (`lines 140–159`,
part (4)): in `SwapProd (ZMod 3)`, `x = ⟨(2, 0)⟩` satisfies `x^3 = x` (`m = 3`) and
`x^2 = ⟨(1, 0)⟩`, yet `x^2 ∈ N(x)` and `x^2 ∉ N(x^2)`. -/
theorem neighborSet_genZeroDivisorGraph_swapProd_zmod_three_ne :
    let x : SwapProd (ZMod 3) := ⟨(2, 0)⟩
    let vx : nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 3)) :=
      ⟨x, two_zero_mem_swapProd_zmod_three⟩
    let vx2 : nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 3)) :=
      ⟨⟨(1, 0)⟩, one_zero_mem_swapProd_zmod_three⟩
    posPow x 3 = x ∧ posPow x 2 = ⟨(1, 0)⟩ ∧
      vx2 ∈ (genZeroDivisorGraph (SwapProd (ZMod 3))).neighborSet vx ∧
      vx2 ∉ (genZeroDivisorGraph (SwapProd (ZMod 3))).neighborSet vx2 ∧
      (genZeroDivisorGraph (SwapProd (ZMod 3))).neighborSet vx ≠
        (genZeroDivisorGraph (SwapProd (ZMod 3))).neighborSet vx2 := by
  intro x vx vx2
  have hpow3 : posPow x 3 = x := by
    rw [posPow_eq_pow]
    ext <;> simp only [PNat.val_ofNat, SwapProd.fst_pow, SwapProd.snd_pow] <;>
      dsimp [x] <;> decide
  have hpow2 : posPow x 2 = ⟨(1, 0)⟩ := by
    rw [posPow_eq_pow]
    ext <;> simp only [PNat.val_ofNat, SwapProd.fst_pow, SwapProd.snd_pow] <;>
      dsimp [x] <;> decide
  have hadj : vx2 ∈ (genZeroDivisorGraph (SwapProd (ZMod 3))).neighborSet vx := by
    rw [mem_neighborSet, genZeroDivisorGraph_adj_iff_pow]
    refine ⟨fun h ↦ absurd (congrArg (fun z ↦ z.1.fst) h) (by decide), 1, le_rfl, Or.inl ?_⟩
    ext <;> simp [vx, vx2, x]
  have hnot : vx2 ∉ (genZeroDivisorGraph (SwapProd (ZMod 3))).neighborSet vx2 :=
    (genZeroDivisorGraph (SwapProd (ZMod 3))).notMem_neighborSet_self
  refine ⟨hpow3, hpow2, hadj, hnot, fun heq ↦ hnot ?_⟩
  rw [← heq]
  exact hadj

end NeighborhoodAndPowerCounterexamples

/-! ### 3. Diameter, Girth, Small-Dimension, and Finiteness Counterexamples -/

section DiameterGirthAndFinitenessCounterexamples

section ZModDiamGirth

open scoped Papers.arxiv_2403_10161.ZModStar

/-- Counterexample to `\label{thm 1}` (`line 221`) for `ZMod 2`: `Z^*(ZMod 2)` is empty, so
`¬ Connected` and `ediam = 0`. -/
theorem not_connected_genZeroDivisorGraph_zmod_two :
    ¬ (genZeroDivisorGraph (ZMod 2)).Connected ∧
      (genZeroDivisorGraph (ZMod 2)).ediam = 0 := by
  have hnozd : NoZeroDivisors (ZMod 2) := ⟨fun {a b} hab ↦ by revert a b hab; decide⟩
  have hempty : IsEmpty (nonZeroTwoSidedZeroDivisors (ZMod 2)) :=
    instIsEmptyNonZeroTwoSidedZeroDivisors
  exact ⟨fun hc ↦ hempty.false hc.nonempty.some, ediam_eq_zero_of_subsingleton⟩

/-- Counterexample to `\label{thm 1}` (`line 221`) for `ZMod 4`: `Z^*(ZMod 4) = {2}` is a
singleton, so `ediam = 0` and `diam = 0` (not `2`). -/
theorem ediam_genZeroDivisorGraph_zmod_four :
    (genZeroDivisorGraph (ZMod 4)).ediam = 0 ∧
      (genZeroDivisorGraph (ZMod 4)).diam = 0 := by
  have hsub : Subsingleton (nonZeroTwoSidedZeroDivisors (ZMod 4)) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hmem : ∀ z : nonZeroTwoSidedZeroDivisors (ZMod 4), z.1 = 2 := by
      rintro ⟨a, ha0, b, hb0, hab | hba⟩
      · exact (by decide : ∀ x y : ZMod 4, x ≠ 0 → y ≠ 0 → x * y = 0 → x = 2) a b ha0 hb0 hab
      · exact (by decide : ∀ x y : ZMod 4, x ≠ 0 → y ≠ 0 → y * x = 0 → x = 2) a b ha0 hb0 hba
    rw [hmem x, hmem y]
  exact ⟨ediam_eq_zero_of_subsingleton, diam_eq_zero.mpr (Or.inr hsub)⟩

private lemma zmod_two_prod_mem_iff (x : ZMod 2 × ZMod 2) :
    x ∈ nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2) ↔ x = (1, 0) ∨ x = (0, 1) := by
  rw [mem_nonZeroTwoSidedZeroDivisors_iff]
  constructor
  · rintro ⟨hx0, y, hy0, hxy | hyx⟩
    · rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
      revert a b c d hx0 hy0 hxy; decide
    · rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
      revert a b c d hx0 hy0 hyx; decide
  · rintro (rfl | rfl)
    · exact ⟨by decide, (0, 1), by decide, Or.inl (by decide)⟩
    · exact ⟨by decide, (1, 0), by decide, Or.inl (by decide)⟩

/-- Counterexample to `\label{thm 1}` (`line 221`) for `ZMod 2 × ZMod 2`: `Γ'(ZMod 2 × ZMod 2)`
is isomorphic to `K_2`, so `ediam = 1` and `diam = 1` (not `2`). -/
theorem ediam_genZeroDivisorGraph_zmod_two_prod :
    (genZeroDivisorGraph (ZMod 2 × ZMod 2)).ediam = 1 ∧
      (genZeroDivisorGraph (ZMod 2 × ZMod 2)).diam = 1 := by
  have h10 : (1, (0 : ZMod 2)) ∈ nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2) :=
    (zmod_two_prod_mem_iff _).mpr (Or.inl rfl)
  have h01 : (0, (1 : ZMod 2)) ∈ nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2) :=
    (zmod_two_prod_mem_iff _).mpr (Or.inr rfl)
  have hnontriv : Nontrivial (nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2)) :=
    ⟨⟨⟨(1, 0), h10⟩, ⟨(0, 1), h01⟩, fun h ↦
      (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun z ↦ z.1.1) h)⟩⟩
  have htop : genZeroDivisorGraph (ZMod 2 × ZMod 2) = ⊤ := by
    ext x y
    rw [genZeroDivisorGraph_adj_iff_pow, top_adj]
    refine ⟨And.left, fun hne ↦ ⟨hne, 1, le_rfl, Or.inl ?_⟩⟩
    have hx := (zmod_two_prod_mem_iff x.1).mp x.2
    have hy := (zmod_two_prod_mem_iff y.1).mp y.2
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (Subtype.ext (hx.trans hy.symm)) hne
    · rw [pow_one, star_trivial, hx, hy]; decide
    · rw [pow_one, star_trivial, hx, hy]; decide
    · exact absurd (Subtype.ext (hx.trans hy.symm)) hne
  rw [htop]
  exact ⟨ediam_top, diam_top⟩

private lemma zmod_two_cube_mul_self (a : ZMod 2 × ZMod 2 × ZMod 2) : a * a = a := by
  rcases a with ⟨x, y, z⟩
  ext <;> dsimp
  · revert x; decide
  · revert y; decide
  · revert z; decide

private lemma zmod_two_cube_posPow_eq (a : ZMod 2 × ZMod 2 × ZMod 2) (n : ℕ+) :
    posPow a n = a := by
  induction n using PNat.recOn with
  | one => rfl
  | succ k hk => rw [posPow_succ, hk, zmod_two_cube_mul_self]

private lemma zmod_two_cube_adj_iff
    {x y : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2)} :
    (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).Adj x y ↔ x ≠ y ∧ x.1 * y.1 = 0 := by
  rw [genZeroDivisorGraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨1, Or.inl (by simpa [star_trivial] using h)⟩⟩
  rintro ⟨n, hn | hn⟩
  · rwa [zmod_two_cube_posPow_eq, star_trivial] at hn
  · rw [zmod_two_cube_posPow_eq, star_trivial, mul_comm] at hn
    exact hn

/-- `(1, 1, 0) ∈ Z^*(ZMod 2 × ZMod 2 × ZMod 2)`. -/
theorem one_one_zero_mem_zmod_two_cube :
    ((1 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) ∈
      nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) :=
  ⟨by decide, (0, 0, 1), by decide, Or.inl (by decide)⟩

/-- `(0, 1, 1) ∈ Z^*(ZMod 2 × ZMod 2 × ZMod 2)`. -/
theorem zero_one_one_mem_zmod_two_cube :
    ((0 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2)) ∈
      nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) :=
  ⟨by decide, (1, 0, 0), by decide, Or.inl (by decide)⟩

/-- Explicit distance-3 witness in `Γ'(ZMod 2 × ZMod 2 × ZMod 2)`: `(1, 1, 0)` and `(0, 1, 1)`
have `edist = 3`. -/
theorem edist_witness_zmod_two_cube :
    let u : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) :=
      ⟨(1, 1, 0), one_one_zero_mem_zmod_two_cube⟩
    let v : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) :=
      ⟨(0, 1, 1), zero_one_one_mem_zmod_two_cube⟩
    (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).edist u v = 3 := by
  intro u v
  have he3 : ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)) ∈
      nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) :=
    ⟨by decide, (1, 0, 0), by decide, Or.inl (by decide)⟩
  have he1 : ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) ∈
      nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) :=
    ⟨by decide, (0, 0, 1), by decide, Or.inl (by decide)⟩
  let e3 : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) := ⟨(0, 0, 1), he3⟩
  let e1 : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) := ⟨(1, 0, 0), he1⟩
  have h1 : (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).Adj u e3 :=
    zmod_two_cube_adj_iff.mpr
      ⟨fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun p ↦ p.1.1) h),
        by ext <;> simp [u, e3]⟩
  have h2 : (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).Adj e3 e1 :=
    zmod_two_cube_adj_iff.mpr
      ⟨fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) (congrArg (fun p ↦ p.1.1) h),
        by ext <;> simp [e3, e1]⟩
  have h3 : (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).Adj e1 v :=
    zmod_two_cube_adj_iff.mpr
      ⟨fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun p ↦ p.1.1) h),
        by ext <;> simp [e1, v]⟩
  have hle : (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).edist u v ≤ 3 :=
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).edist_le
  have hgt : 2 < (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).edist u v := by
    rw [two_lt_edist_iff]
    refine ⟨fun h ↦ absurd (congrArg (fun p ↦ p.1.1) h) (by decide), ?_, ?_⟩
    · intro hadj
      rw [zmod_two_cube_adj_iff] at hadj
      have hmid := congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 ↦ p.2.1) hadj.2
      simp [u, v] at hmid
    · ext w
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
      intro hwu hwv
      rw [zmod_two_cube_adj_iff] at hwu hwv
      have hw1 : w.1.1 = 0 := by
        have hfst := congrArg Prod.fst hwu.2
        simpa [u] using hfst
      have hw2 : w.1.2.1 = 0 := by
        have hsnd := congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 ↦ p.2.1) hwu.2
        simpa [u] using hsnd
      have hw3 : w.1.2.2 = 0 := by
        have hthd := congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 ↦ p.2.2) hwv.2
        simpa [v] using hthd
      exact w.2.1 (Prod.ext hw1 (Prod.ext hw2 hw3))
  exact le_antisymm hle (Order.add_one_le_of_lt hgt)

private lemma zmod_two_cube_exists_basis_adj
    (x : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2)) :
    ∃ i : Fin 3,
      let e : Fin 3 → nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) :=
        ![⟨(1, 0, 0), ⟨by decide, (0, 0, 1), by decide, Or.inl (by decide)⟩⟩,
          ⟨(0, 1, 0), ⟨by decide, (0, 0, 1), by decide, Or.inl (by decide)⟩⟩,
          ⟨(0, 0, 1), ⟨by decide, (1, 0, 0), by decide, Or.inl (by decide)⟩⟩]
      (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).Adj x (e i) := by
  have hx1 : x.1 ≠ 1 := fun h ↦
    not_isUnit_of_mem_twoSidedZeroDivisors x.2.2 (h ▸ isUnit_one)
  rcases x with ⟨⟨a, b, c⟩, hxmem⟩
  have hzero : a = 0 ∨ b = 0 ∨ c = 0 :=
    (by decide : ∀ x y z : ZMod 2, (x, y, z) ≠ (1, 1, 1) → x = 0 ∨ y = 0 ∨ z = 0)
      a b c hx1
  rcases hzero with rfl | rfl | rfl
  · refine ⟨0, zmod_two_cube_adj_iff.mpr ⟨fun h ↦ ?_, ?_⟩⟩
    · have h0 := congrArg (fun p ↦ p.1.1) h; simp at h0
    · ext <;> simp
  · refine ⟨1, zmod_two_cube_adj_iff.mpr ⟨fun h ↦ ?_, ?_⟩⟩
    · have h0 := congrArg (fun p ↦ p.1.2.1) h; simp at h0
    · ext <;> simp
  · refine ⟨2, zmod_two_cube_adj_iff.mpr ⟨fun h ↦ ?_, ?_⟩⟩
    · have h0 := congrArg (fun p ↦ p.1.2.2) h; simp at h0
    · ext <;> simp

/-- Counterexample to `\label{thm 1}` (`line 221`) for `ZMod 2 × ZMod 2 × ZMod 2`:
`ediam = 3` and `diam = 3` (not `2`). -/
theorem ediam_genZeroDivisorGraph_zmod_two_cube :
    (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).ediam = 3 ∧
      (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).diam = 3 := by
  have hle : (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).ediam ≤ 3 := by
    refine ediam_le_of_edist_le fun x y ↦ ?_
    let e : Fin 3 → nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) :=
      ![⟨(1, 0, 0), ⟨by decide, (0, 0, 1), by decide, Or.inl (by decide)⟩⟩,
        ⟨(0, 1, 0), ⟨by decide, (0, 0, 1), by decide, Or.inl (by decide)⟩⟩,
        ⟨(0, 0, 1), ⟨by decide, (1, 0, 0), by decide, Or.inl (by decide)⟩⟩]
    obtain ⟨i, hi⟩ := zmod_two_cube_exists_basis_adj x
    obtain ⟨j, hj⟩ := zmod_two_cube_exists_basis_adj y
    by_cases hij : i = j
    · subst hij
      calc (genZeroDivisorGraph _).edist x y
          ≤ (Walk.cons hi (Walk.cons hj.symm Walk.nil)).length := Walk.edist_le _
        _ = (2 : ℕ∞) := by simp
        _ ≤ 3 := by decide
    · have heij : (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).Adj (e i) (e j) := by
        rw [zmod_two_cube_adj_iff]
        refine ⟨fun h ↦ hij ?_, ?_⟩
        · have hv := congrArg Subtype.val h
          fin_cases i <;> fin_cases j <;> simp [e] at hv ⊢
        · fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
            (ext <;> simp [e])
      exact (Walk.cons hi (Walk.cons heij (Walk.cons hj.symm Walk.nil))).edist_le
  have hge : 3 ≤ (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).ediam :=
    edist_witness_zmod_two_cube ▸ edist_le_ediam
  have hed : (genZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2)).ediam = 3 :=
    le_antisymm hle hge
  exact ⟨hed, by simp [diam, hed]⟩

/-- Counterexample to `\label{thm 2.10}` (`line 228`) in dimension `n = 1` over `ZMod 2`:
$M_1(\mathbb{Z}_2)$ has no nonzero zero divisors, so `¬ Connected` and `ediam = 0`. -/
theorem not_connected_genZeroDivisorGraph_mat_one_zmod_two :
    ¬ (genZeroDivisorGraph (Matrix (Fin 1) (Fin 1) (ZMod 2))).Connected ∧
      (genZeroDivisorGraph (Matrix (Fin 1) (Fin 1) (ZMod 2))).ediam = 0 := by
  have hnozd : NoZeroDivisors (Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
    refine ⟨fun {A B} hAB ↦ ?_⟩
    have h00 : A 0 0 * B 0 0 = 0 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hAB 0) 0
    have hdisj : A 0 0 = 0 ∨ B 0 0 = 0 :=
      (by decide : ∀ a b : ZMod 2, a * b = 0 → a = 0 ∨ b = 0) (A 0 0) (B 0 0) h00
    rcases hdisj with hA | hB
    · left; ext i j; fin_cases i; fin_cases j; exact hA
    · right; ext i j; fin_cases i; fin_cases j; exact hB
  have hempty : IsEmpty (nonZeroTwoSidedZeroDivisors (Matrix (Fin 1) (Fin 1) (ZMod 2))) :=
    instIsEmptyNonZeroTwoSidedZeroDivisors
  exact ⟨fun hc ↦ hempty.false hc.nonempty.some, ediam_eq_zero_of_subsingleton⟩

/-- Counterexample to `\label{thm 2.10}` (`line 228`) in dimension `n = 1` over `ZMod 4`:
$Z^*(M_1(\mathbb{Z}_4))$ is a singleton, so `ediam = 0` and `egirth = ⊤`. -/
theorem ediam_egirth_genZeroDivisorGraph_mat_one_zmod_four :
    (genZeroDivisorGraph (Matrix (Fin 1) (Fin 1) (ZMod 4))).ediam = 0 ∧
      (genZeroDivisorGraph (Matrix (Fin 1) (Fin 1) (ZMod 4))).egirth = ⊤ := by
  have hsub : Subsingleton (nonZeroTwoSidedZeroDivisors (Matrix (Fin 1) (Fin 1) (ZMod 4))) := by
    refine ⟨fun A B ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    fin_cases i; fin_cases j
    have hmem : ∀ X : nonZeroTwoSidedZeroDivisors (Matrix (Fin 1) (Fin 1) (ZMod 4)),
        X.1 0 0 = 2 := by
      rintro ⟨X, hX0, Y, hY0, hXY | hYX⟩
      · have hX0' : X 0 0 ≠ 0 := fun h ↦
          hX0 (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; exact h)
        have hY0' : Y 0 0 ≠ 0 := fun h ↦
          hY0 (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; exact h)
        have h00 : X 0 0 * Y 0 0 = 0 := by
          simpa [Matrix.mul_apply] using congrFun (congrFun hXY 0) 0
        exact (by decide : ∀ a b : ZMod 4, a ≠ 0 → b ≠ 0 → a * b = 0 → a = 2)
          (X 0 0) (Y 0 0) hX0' hY0' h00
      · have hX0' : X 0 0 ≠ 0 := fun h ↦
          hX0 (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; exact h)
        have hY0' : Y 0 0 ≠ 0 := fun h ↦
          hY0 (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; exact h)
        have h00 : Y 0 0 * X 0 0 = 0 := by
          simpa [Matrix.mul_apply] using congrFun (congrFun hYX 0) 0
        exact (by decide : ∀ a b : ZMod 4, a ≠ 0 → b ≠ 0 → b * a = 0 → a = 2)
          (X 0 0) (Y 0 0) hX0' hY0' h00
    change A.1 0 0 = B.1 0 0
    rw [hmem A, hmem B]
  exact ⟨ediam_eq_zero_of_subsingleton, (IsAcyclic.of_subsingleton).egirth_eq_top⟩

/-- Counterexample to `\label{thm 2.10}` (`line 228`) over `ZMod 1`:
$M_2(\mathbb{Z}_1)$ is a subsingleton, so `Z^*` is empty, `¬ Connected`, and `ediam = 0`. -/
theorem not_connected_genZeroDivisorGraph_mat_two_zmod_one :
    ¬ (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 1))).Connected ∧
      (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 1))).ediam = 0 := by
  have hempty : IsEmpty (nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 1))) := by
    refine ⟨fun x ↦ x.2.1 (Matrix.ext fun i j ↦ Subsingleton.elim _ _)⟩
  exact ⟨fun hc ↦ hempty.false hc.nonempty.some, ediam_eq_zero_of_subsingleton⟩

/-- Witness for the proof note in `\label{prop 1}` (`line 255`):
for $D_1 = D_2 = \mathbb{Z}_2$, $|D_1| = |D_2| = 2 \ge 2$, yet
$\mathrm{egirth}(\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_2)) = \top$ (not `4`). -/
theorem egirth_genZeroDivisorGraph_zmod_two_prod :
    Fintype.card (ZMod 2) = 2 ∧
      (genZeroDivisorGraph (ZMod 2 × ZMod 2)).egirth = ⊤ := by
  refine ⟨ZMod.card 2, ?_⟩
  have hcard : ENat.card (nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2)) ≤ 2 := by
    let f : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2) → Bool := fun x ↦ decide (x.1 = (1, 0))
    have hinj : Function.Injective f := by
      intro x y hxy
      have hx := (zmod_two_prod_mem_iff x.1).mp x.2
      have hy := (zmod_two_prod_mem_iff y.1).mp y.2
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Subtype.ext (hx.trans hy.symm)
      · simp [f, hx, hy] at hxy
      · simp [f, hx, hy] at hxy
      · exact Subtype.ext (hx.trans hy.symm)
    calc ENat.card (nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2))
        ≤ ENat.card Bool := ENat.card_le_card_of_injective hinj
      _ = 2 := by simp
  exact (IsAcyclic.of_card_le_two hcard).egirth_eq_top

end ZModDiamGirth

/-- Witness for the proof note in `\label{prop 1}` (`line 257`):
in `ConjDual (ZMod 3)` (`ZMod 3[x]/(x^2)`), `a = ε = ⟨0, 1⟩` has `a^2 = 0`, yet `1 + a` and
`1 - a` are units (`(1 + a)(1 - a) = 1`) and therefore do not lie in `Z^*(R)`. -/
theorem one_add_eps_isUnit_conjDual_zmod_three :
    let a : ConjDual (ZMod 3) := ⟨0, 1⟩
    a ≠ 0 ∧ a ^ 2 = 0 ∧ IsUnit (1 + a) ∧ IsUnit (1 - a) ∧
      1 + a ∉ nonZeroTwoSidedZeroDivisors (ConjDual (ZMod 3)) ∧
      1 - a ∉ nonZeroTwoSidedZeroDivisors (ConjDual (ZMod 3)) := by
  intro a
  have ha0 : a ≠ 0 := by
    intro h
    exact absurd (congrArg ConjDual.im h) (by decide)
  have ha2 : a ^ 2 = 0 := by
    rw [sq]
    ext <;> simp [a]
  have hmul : (1 + a) * (1 - a) = 1 := by
    ext <;> simp [a]
  have hmul' : (1 - a) * (1 + a) = 1 := by
    rw [mul_comm, hmul]
  have hu1 : IsUnit (1 + a) := ⟨⟨1 + a, 1 - a, hmul, hmul'⟩, rfl⟩
  have hu2 : IsUnit (1 - a) := ⟨⟨1 - a, 1 + a, hmul', hmul⟩, rfl⟩
  exact ⟨ha0, ha2, hu1, hu2,
    fun h ↦ not_isUnit_of_mem_twoSidedZeroDivisors h.2 hu1,
    fun h ↦ not_isUnit_of_mem_twoSidedZeroDivisors h.2 hu2⟩

/-- Counterexample to the finiteness lemma (`line 311`): in `ℤ` with `starRingOfComm`, every
vertex of $\Gamma'(\mathbb{Z})$ trivially has finite neighborhood (`Z^*(ℤ)` is empty), yet `ℤ` is
infinite. -/
theorem infinite_int_and_finite_neighborSet_genZeroDivisorGraph :
    Infinite ℤ ∧ IsEmpty (nonZeroTwoSidedZeroDivisors ℤ) ∧
      ∀ v : nonZeroTwoSidedZeroDivisors ℤ,
        ((genZeroDivisorGraph ℤ).neighborSet v).Finite := by
  have hempty : IsEmpty (nonZeroTwoSidedZeroDivisors ℤ) :=
    instIsEmptyNonZeroTwoSidedZeroDivisors
  exact ⟨inferInstance, hempty, fun v ↦ hempty.elim v⟩

end DiameterGirthAndFinitenessCounterexamples

/-! ### 4. Completeness, Star Graph, and Direct Product Counterexamples -/

section CompletenessStarAndDirectProductCounterexamples

/-- Counterexample to the completeness characterization (`line 334`):
`SwapProd (ZMod 2)` is an abelian unital $*$-ring that is ring-isomorphic to
`ZMod 2 × ZMod 2` (`SwapProd.ringEquivProd`), has non-nilpotent elements in `Z^*`, yet
$\Gamma'(\mathrm{SwapProd}(\mathbb{Z}_2))$ is not complete (`⟨(1, 0)⟩` and `⟨(0, 1)⟩` are
non-adjacent). -/
theorem swapProd_zmod_two_abelian_ringEquiv_prod_and_not_complete :
    Ring.IsIdempotentCentral (SwapProd (ZMod 2)) ∧
      Nonempty (SwapProd (ZMod 2) ≃+* ZMod 2 × ZMod 2) ∧
      (∃ x ∈ nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 2)), ¬ IsNilpotent x) ∧
      genZeroDivisorGraph (SwapProd (ZMod 2)) ≠ ⊤ := by
  have h10 : (⟨(1, 0)⟩ : SwapProd (ZMod 2)) ∈
      nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 2)) := by
    rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
    exact ⟨Or.inl (by decide), 0, 1, Or.inr (by decide), by decide, by decide⟩
  have h01 : (⟨(0, 1)⟩ : SwapProd (ZMod 2)) ∈
      nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 2)) := by
    rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
    exact ⟨Or.inr (by decide), 1, 0, Or.inl (by decide), by decide, by decide⟩
  have hpow10 : ∀ n : ℕ, (⟨(1, 0)⟩ : SwapProd (ZMod 2)) ^ n ≠ 0 := by
    intro n h
    have hfst := congrArg SwapProd.fst h
    rw [SwapProd.fst_pow, SwapProd.fst_zero, one_pow] at hfst
    exact absurd hfst (by decide)
  have hnot_nil : ¬ IsNilpotent (⟨(1, 0)⟩ : SwapProd (ZMod 2)) := by
    rintro ⟨n, hn⟩
    exact hpow10 n hn
  have hnot_adj : ¬ (genZeroDivisorGraph (SwapProd (ZMod 2))).Adj ⟨⟨(1, 0)⟩, h10⟩
      ⟨⟨(0, 1)⟩, h01⟩ := by
    rw [genZeroDivisorGraph_adj_iff_pow]
    rintro ⟨_, n, _, h | h⟩
    · have hfst := congrArg SwapProd.fst h
      rw [SwapProd.fst_mul, SwapProd.fst_pow, SwapProd.fst_star, SwapProd.fst_zero] at hfst
      change (1 : ZMod 2) ^ n * (1 : ZMod 2) = 0 at hfst
      simp at hfst
    · have hsnd := congrArg SwapProd.snd h
      rw [SwapProd.snd_mul, SwapProd.snd_pow, SwapProd.snd_star, SwapProd.snd_zero] at hsnd
      change (1 : ZMod 2) ^ n * (1 : ZMod 2) = 0 at hsnd
      simp at hsnd
  refine ⟨inferInstance, ⟨SwapProd.ringEquivProd⟩, ⟨⟨(1, 0)⟩, h10, hnot_nil⟩, fun htop ↦ ?_⟩
  apply hnot_adj
  rw [htop, top_adj]
  intro heq
  have hf : (1 : ZMod 2) = 0 := congrArg (fun z ↦ z.1.fst) heq
  exact absurd hf (by decide)

/-- `⟨0, 1⟩ ∈ Z^*(ConjDual (ZMod 3))`. -/
theorem eps_mem_conjDual_zmod_three :
    (⟨0, 1⟩ : ConjDual (ZMod 3)) ∈ nonZeroTwoSidedZeroDivisors (ConjDual (ZMod 3)) := by
  refine ⟨fun h ↦ absurd (congrArg ConjDual.im h) (by decide), ⟨0, 1⟩,
    fun h ↦ absurd (congrArg ConjDual.im h) (by decide), Or.inl ?_⟩
  ext <;> simp

/-- Counterexample to `\label{lem 2.3}` (`line 348`) when $|Z^*(R)| = 2$:
for `R = ConjDual (ZMod 3)` and `e = ⟨0, 1⟩`, `e^2 = 0` and $\Gamma'(R)$ is a star graph
centered at `e`, yet `star e = ⟨0, 2⟩ ≠ e`. -/
theorem genZeroDivisorGraph_conjDual_zmod_three_eq_starGraph_and_star_ne :
    let e : ConjDual (ZMod 3) := ⟨0, 1⟩
    let ve : nonZeroTwoSidedZeroDivisors (ConjDual (ZMod 3)) := ⟨e, eps_mem_conjDual_zmod_three⟩
    e ^ 2 = 0 ∧
      genZeroDivisorGraph (ConjDual (ZMod 3)) = SimpleGraph.starGraph ve ∧
      star e ≠ e := by
  intro e ve
  have he2 : e ^ 2 = 0 := by
    rw [sq]
    ext <;> simp [e]
  have hmem : ∀ x : nonZeroTwoSidedZeroDivisors (ConjDual (ZMod 3)),
      x.1 = ⟨0, 1⟩ ∨ x.1 = ⟨0, 2⟩ := by
    rintro ⟨⟨a, b⟩, hx0, hx⟩
    have ha0 : a = 0 := by
      by_contra ha
      have ha_cases : a = 1 ∨ a = 2 :=
        (by decide : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = 2) a ha
      have ha_sq : a * a = 1 := by
        rcases ha_cases with rfl | rfl <;> decide
      have hinv1 : (⟨a, b⟩ : ConjDual (ZMod 3)) * ⟨a, -b⟩ = 1 := by
        ext <;> simp [ha_sq]; ring
      have hinv2 : (⟨a, -b⟩ : ConjDual (ZMod 3)) * ⟨a, b⟩ = 1 := by
        rw [mul_comm, hinv1]
      exact not_isUnit_of_mem_twoSidedZeroDivisors hx ⟨⟨⟨a, b⟩, ⟨a, -b⟩, hinv1, hinv2⟩, rfl⟩
    subst ha0
    have hb0 : b ≠ 0 := fun hb ↦ hx0 (by subst hb; rfl)
    have hb_cases : b = 1 ∨ b = 2 :=
      (by decide : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = 2) b hb0
    rcases hb_cases with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hstar_eq : genZeroDivisorGraph (ConjDual (ZMod 3)) = SimpleGraph.starGraph ve := by
    ext x y
    rw [starGraph_adj]
    constructor
    · intro hxy
      refine ⟨hxy.ne, ?_⟩
      rcases hmem x with hx | hx <;> rcases hmem y with hy | hy
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hy)
      · exact absurd (Subtype.ext (hx.trans hy.symm)) hxy.ne
    · rintro ⟨hne, rfl | rfl⟩
      · exact IsNilpotent.isUniversal_genZeroDivisorGraph ⟨2, he2⟩ hne
      · exact (IsNilpotent.isUniversal_genZeroDivisorGraph ⟨2, he2⟩ hne.symm).symm
  have hstar_ne : star e ≠ e := by
    intro h
    have him : (-1 : ZMod 3) = 1 := congrArg ConjDual.im h
    exact (by decide : (-1 : ZMod 3) ≠ 1) him
  exact ⟨he2, hstar_eq, hstar_ne⟩

/-- `(ToeplitzRing.shift, (1 : ToeplitzRing)) ∈ Z^*(ToeplitzRing × ToeplitzRing)`. -/
theorem shift_one_mem_toeplitzRing_prod :
    (ToeplitzRing.shift, (1 : ToeplitzRing)) ∈
      nonZeroTwoSidedZeroDivisors (ToeplitzRing × ToeplitzRing) := by
  refine ⟨fun h ↦ ToeplitzRing.shift_ne_zero (congrArg Prod.fst h),
    (1 - ToeplitzRing.shift * ToeplitzRing.coShift, 0), fun h ↦ ?_, Or.inr ?_⟩
  · exact sub_ne_zero.mpr ToeplitzRing.shift_mul_coShift_ne_one.symm (congrArg Prod.fst h)
  · ext <;> simp [ToeplitzRing.one_sub_shift_mul_coShift_mul_shift]

/-- `((0 : ToeplitzRing), (1 : ToeplitzRing)) ∈ Z^*(ToeplitzRing × ToeplitzRing)`. -/
theorem zero_one_mem_toeplitzRing_prod :
    ((0 : ToeplitzRing), (1 : ToeplitzRing)) ∈
      nonZeroTwoSidedZeroDivisors (ToeplitzRing × ToeplitzRing) := by
  refine ⟨fun h ↦ ?_, (1, 0), fun h ↦ ?_, Or.inl (by ext <;> simp)⟩
  · have h1 := congrArg Prod.snd h
    exact absurd h1 (by
      intro h0
      have hc := congrArg (fun z : ToeplitzRing ↦ z.toAlg.coeff 1) h0
      simp at hc)
  · have h1 := congrArg Prod.fst h
    exact absurd h1 (by
      intro h0
      have hc := congrArg (fun z : ToeplitzRing ↦ z.toAlg.coeff 1) h0
      simp at hc)

/-- Counterexample to Patil–Waphare's Theorem 2.4 (`\label{thm5.9}`, `line 388`):
`Z^*(ToeplitzRing)` is nonempty, yet in `ToeplitzRing × ToeplitzRing` the vertex `(s, 1)` has no
neighbors in $\Gamma^*(\mathrm{ToeplitzRing} \times \mathrm{ToeplitzRing})$, so
$\Gamma^*(\mathrm{ToeplitzRing} \times \mathrm{ToeplitzRing})$ is disconnected. -/
theorem not_connected_starZeroDivisorGraph_toeplitzRing_prod :
    let v : nonZeroTwoSidedZeroDivisors (ToeplitzRing × ToeplitzRing) :=
      ⟨(ToeplitzRing.shift, 1), shift_one_mem_toeplitzRing_prod⟩
    (nonZeroTwoSidedZeroDivisors ToeplitzRing).Nonempty ∧
      (ToeplitzRing.shift, (1 : ToeplitzRing)) ∈
        nonZeroTwoSidedZeroDivisors (ToeplitzRing × ToeplitzRing) ∧
      ((0 : ToeplitzRing), (1 : ToeplitzRing)) ∈
        nonZeroTwoSidedZeroDivisors (ToeplitzRing × ToeplitzRing) ∧
      (starZeroDivisorGraph (ToeplitzRing × ToeplitzRing)).neighborSet v = ∅ ∧
      ¬ (starZeroDivisorGraph (ToeplitzRing × ToeplitzRing)).Connected := by
  intro v
  let w : nonZeroTwoSidedZeroDivisors (ToeplitzRing × ToeplitzRing) :=
    ⟨(0, 1), zero_one_mem_toeplitzRing_prod⟩
  have hneighbor : (starZeroDivisorGraph (ToeplitzRing × ToeplitzRing)).neighborSet v = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborSet, starZeroDivisorGraph_adj] at hy
    have hfst : ToeplitzRing.shift * star y.1.1 = 0 := by
      simpa [v] using congrArg Prod.fst hy.2
    have hsnd : (1 : ToeplitzRing) * star y.1.2 = 0 := by
      simpa [v] using congrArg Prod.snd hy.2
    have hy1_star : star y.1.1 = 0 := by
      calc star y.1.1
          = (ToeplitzRing.coShift * ToeplitzRing.shift) * star y.1.1 := by
              rw [ToeplitzRing.coShift_mul_shift, one_mul]
        _ = ToeplitzRing.coShift * (ToeplitzRing.shift * star y.1.1) := by rw [mul_assoc]
        _ = 0 := by rw [hfst, mul_zero]
    have hy1 : y.1.1 = 0 := star_eq_zero.mp hy1_star
    have hy2 : y.1.2 = 0 := star_eq_zero.mp (by simpa using hsnd)
    exact y.2.1 (Prod.ext hy1 hy2)
  have hne : v ≠ w := by
    intro h
    exact ToeplitzRing.shift_ne_zero (congrArg (fun z ↦ z.1.1) h)
  have hreach : ∀ {a b : nonZeroTwoSidedZeroDivisors (ToeplitzRing × ToeplitzRing)},
      (starZeroDivisorGraph (ToeplitzRing × ToeplitzRing)).Walk a b → a = v → b = v := by
    intro a b p ha
    cases p with
    | nil => exact ha
    | cons hadj _ =>
      subst ha
      have hmem : _ ∈ (starZeroDivisorGraph (ToeplitzRing × ToeplitzRing)).neighborSet v :=
        (mem_neighborSet _ _ _).mpr hadj
      rw [hneighbor] at hmem
      exact False.elim hmem
  have hnot_conn : ¬ (starZeroDivisorGraph (ToeplitzRing × ToeplitzRing)).Connected := by
    intro hc
    obtain ⟨p⟩ := hc v w
    exact hne (hreach p rfl).symm
  exact ⟨ToeplitzRing.nonempty_nonZeroTwoSidedZeroDivisors,
    shift_one_mem_toeplitzRing_prod, zero_one_mem_toeplitzRing_prod, hneighbor, hnot_conn⟩

end CompletenessStarAndDirectProductCounterexamples

end Papers.arxiv_2403_10161
