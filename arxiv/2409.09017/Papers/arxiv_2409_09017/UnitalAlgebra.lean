module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Invariant Metrics on
   Nilpotent Lie algebras", arXiv:2409.09017, https://arxiv.org/abs/2409.09017. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.InvariantForm.Basic

/-!
# Invariant Bilinear Forms and Unital Non-Associative Algebras on Nilpotent Lie Algebras

This module formalizes Section 4 (`\label{definicion de varrho}` and `\label{teorema 2}`) of
R. García-Delgado, *Invariant Metrics on Nilpotent Lie algebras* (`arXiv:2409.09017`).

For a finite-dimensional nontrivial nilpotent Lie algebra `L` over a field `𝔽`, we define the
adjoint action `bilinAdAction` on bilinear forms (`\eqref{definicion de varrho}`), prove the
existence of a nonzero symmetric `L`-invariant bilinear form
(`exists_nonzero_invariant_symm_bilinForm`), construct the unital non-associative algebra
`BilinExtension f = 𝔽 × L` with product `(ξ, x) * (η, y) = (ξ * η + f(x, y), ξ • y + η • x +
(1/2) • [x, y])` (`\eqref{definicion de producto en A}`), and prove both parts of Theorem 4.1:
1. When `dim L > 1`, `f` is non-degenerate if and only if `BilinExtension f` is a simple algebra
   (`nondegenerate_iff_isSimpleUnitalAlgebra`).
2. The quotient `(BilinExtension f) / 𝔽(1, 0)` equipped with the commutator bracket is
   Lie-isomorphic to `L` (`quotientUnitLieEquiv`).

## Main declarations

* `Papers.arxiv_2409_09017.bilinAdAction`: adjoint representation `\varrho` on bilinear forms.
* `Papers.arxiv_2409_09017.exists_nonzero_invariant_symm_bilinForm`: existence of a nonzero
  symmetric invariant bilinear form on any finite-dimensional nontrivial nilpotent Lie algebra.
* `Papers.arxiv_2409_09017.BilinExtension`: unital non-associative algebra `A_f = 𝔽 × L`.
* `Papers.arxiv_2409_09017.IsTwoSidedIdeal`, `Papers.arxiv_2409_09017.IsSimpleUnitalAlgebra`:
  two-sided ideals and simplicity for unital non-associative algebras.
* `Papers.arxiv_2409_09017.nondegenerate_iff_isSimpleUnitalAlgebra`: Theorem 4.1(i).
* `Papers.arxiv_2409_09017.CommutatorLie`, `Papers.arxiv_2409_09017.quotientUnitLieEquiv`:
  Theorem 4.1(ii).

## Source correspondence

* Section 4, equation `\eqref{definicion de varrho}` and existence of a nonzero symmetric invariant
  bilinear form: `bilinAdAction`, `bilinAdAction_eq_zero_iff_lieInvariant`,
  `exists_nonzero_invariant_symm_bilinForm`.
* Section 4, equation `\eqref{definicion de producto en A}` and Theorem 4.1:
  `BilinExtension`, `nondegenerate_iff_isSimpleUnitalAlgebra`, `CommutatorLie`,
  `quotientUnitLieEquiv`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2409_09017

open LieAlgebra LieSubmodule
open Module (Dual)

section ExistenceInvariantForm

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Adjoint action `\varrho(x)(f)(y, z) = -f([x, y], z) - f(y, [x, z])` of `L` on bilinear forms
`\eqref{definicion de varrho}`. -/
def bilinAdAction (x : L) (f : LinearMap.BilinForm R L) : LinearMap.BilinForm R L :=
  LinearMap.mk₂ R
    (fun y z ↦ -f ⁅x, y⁆ z - f y ⁅x, z⁆)
    (fun y₁ y₂ z ↦ by simp only [lie_add, map_add, LinearMap.add_apply]; abel)
    (fun r y z ↦ by simp only [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun y z₁ z₂ ↦ by simp only [lie_add, map_add]; abel)
    (fun r y z ↦ by simp only [lie_smul, map_smul, smul_eq_mul]; ring)

@[simp]
theorem bilinAdAction_apply (x : L) (f : LinearMap.BilinForm R L) (y z : L) :
    bilinAdAction x f y z = -f ⁅x, y⁆ z - f y ⁅x, z⁆ := rfl

/-- `bilinAdAction x f = 0` for all `x` if and only if `f` is `L`-invariant. -/
theorem bilinAdAction_eq_zero_iff_lieInvariant (f : LinearMap.BilinForm R L) :
    (∀ x : L, bilinAdAction x f = 0) ↔ f.lieInvariant L := by
  constructor
  · intro h x y z
    have h0 := congrArg (fun B : LinearMap.BilinForm R L ↦ B y z) (h x)
    simp only [bilinAdAction_apply, LinearMap.zero_apply] at h0
    exact eq_neg_of_add_eq_zero_left (by linear_combination -h0)
  · intro hinv x
    ext y z
    simp only [bilinAdAction_apply, LinearMap.zero_apply]
    rw [hinv x y z]
    abel

end ExistenceInvariantForm

/-- Every finite-dimensional nontrivial nilpotent Lie algebra over a field admits a nonzero
symmetric `L`-invariant bilinear form. -/
theorem exists_nonzero_invariant_symm_bilinForm {𝔽 L : Type*} [Field 𝔽]
    [LieRing L] [LieAlgebra 𝔽 L] [FiniteDimensional 𝔽 L] [Nontrivial L]
    [LieModule.IsNilpotent L L] :
    ∃ f : LinearMap.BilinForm 𝔽 L, f ≠ 0 ∧ f.IsSymm ∧ f.lieInvariant L := by
  have hder_lt : (LieModule.lowerCentralSeries 𝔽 L L 1).toSubmodule < ⊤ := by
    rw [lt_iff_le_and_ne]
    refine ⟨le_top, fun htop ↦ ?_⟩
    have hall : ∀ k : ℕ, LieModule.lowerCentralSeries 𝔽 L L k = ⊤ := by
      intro k
      induction k with
      | zero => exact LieModule.lowerCentralSeries_zero 𝔽 L L
      | succ k ih =>
        rw [LieModule.lowerCentralSeries_succ, ih]
        exact LieSubmodule.toSubmodule_injective htop
    obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent 𝔽 L L
    have hbot_top : (⊥ : LieIdeal 𝔽 L) = ⊤ := hn.symm.trans (hall n)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne L
    have hx : x ∈ (⊥ : LieIdeal 𝔽 L) := hbot_top ▸ LieSubmodule.mem_top x
    have hy : y ∈ (⊥ : LieIdeal 𝔽 L) := hbot_top ▸ LieSubmodule.mem_top y
    rw [LieSubmodule.mem_bot] at hx hy
    exact hxy (hx.trans hy.symm)
  have hquot_nt : Nontrivial (L ⧸ (LieModule.lowerCentralSeries 𝔽 L L 1).toSubmodule) :=
    Submodule.Quotient.nontrivial_iff.mpr hder_lt.ne
  obtain ⟨q0, hq0⟩ := @exists_ne _ hquot_nt 0
  have hex_ψ : ∃ ψ : Dual 𝔽 (L ⧸ (LieModule.lowerCentralSeries 𝔽 L L 1).toSubmodule), ψ q0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq0 ((Module.forall_dual_apply_eq_zero_iff 𝔽 q0).mp hall)
  obtain ⟨ψ, hψ⟩ := hex_ψ
  let α : Dual 𝔽 L := ψ.comp (LieModule.lowerCentralSeries 𝔽 L L 1).toSubmodule.mkQ
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hψ
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q0
    exact congrArg (fun g : Dual 𝔽 L ↦ g x) h0
  have hα_bracket : ∀ x y : L, α ⁅x, y⁆ = 0 := by
    intro x y
    change ψ ((LieModule.lowerCentralSeries 𝔽 L L 1).toSubmodule.mkQ ⁅x, y⁆) = 0
    have hmem : ⁅x, y⁆ ∈ (LieModule.lowerCentralSeries 𝔽 L L 1).toSubmodule := by
      rw [LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
        LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
  let f : LinearMap.BilinForm 𝔽 L :=
    LinearMap.mk₂ 𝔽 (fun x y ↦ α x * α y)
      (fun x₁ x₂ y ↦ by simp [map_add, add_mul])
      (fun r x y ↦ by simp [map_smul, smul_eq_mul]; ring)
      (fun x y₁ y₂ ↦ by simp [map_add, mul_add])
      (fun r x y ↦ by simp [map_smul, smul_eq_mul]; ring)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hf0
    apply hα_ne
    ext x
    have hx2 : α x * α x = 0 := congrArg (fun B : LinearMap.BilinForm 𝔽 L ↦ B x x) hf0
    exact mul_self_eq_zero.mp hx2
  · exact ⟨fun x y ↦ mul_comm (α x) (α y)⟩
  · intro x y z
    change α ⁅x, y⁆ * α z = -(α y * α ⁅x, z⁆)
    rw [hα_bracket x y, hα_bracket x z, zero_mul, mul_zero, neg_zero]

section UnitalNonAssocAlgebra

/-- A submodule `I ≤ A` of a non-associative `𝔽`-algebra is a two-sided ideal if it is closed under
left and right multiplication by elements of `A`. -/
def IsTwoSidedIdeal (𝔽 : Type*) {A : Type*} [Field 𝔽] [NonAssocRing A] [Module 𝔽 A]
    (I : Submodule 𝔽 A) : Prop :=
  ∀ a : A, ∀ x ∈ I, a * x ∈ I ∧ x * a ∈ I

/-- A unital non-associative `𝔽`-algebra `A` is simple if it is nontrivial and its only two-sided
ideals are `⊥` and `⊤`. -/
def IsSimpleUnitalAlgebra (𝔽 A : Type*) [Field 𝔽] [NonAssocRing A] [Module 𝔽 A] : Prop :=
  Nontrivial A ∧ ∀ I : Submodule 𝔽 A, IsTwoSidedIdeal 𝔽 I → I = ⊥ ∨ I = ⊤

/-- Carrier `A_f = 𝔽 × L` of the unital non-associative algebra attached to a bilinear form `f` on
`L` (`\eqref{definicion de producto en A}`). -/
@[ext]
structure BilinExtension {𝔽 L : Type*} [Field 𝔽] [LieRing L] [LieAlgebra 𝔽 L]
    (f : LinearMap.BilinForm 𝔽 L) where
  /-- Scalar component in `𝔽`. -/
  fst : 𝔽
  /-- Lie algebra component in `L`. -/
  snd : L

section BilinExtensionInst

variable {𝔽 L : Type*} [Field 𝔽] [LieRing L] [LieAlgebra 𝔽 L]
  {f : LinearMap.BilinForm 𝔽 L}

instance : Zero (BilinExtension f) where zero := ⟨0, 0⟩
instance : One (BilinExtension f) where one := ⟨1, 0⟩
instance : Add (BilinExtension f) where add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
instance : Neg (BilinExtension f) where neg a := ⟨-a.fst, -a.snd⟩
instance : Sub (BilinExtension f) where sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
instance : SMul ℕ (BilinExtension f) where smul n a := ⟨n • a.fst, n • a.snd⟩
instance : SMul ℤ (BilinExtension f) where smul n a := ⟨n • a.fst, n • a.snd⟩
instance : SMul 𝔽 (BilinExtension f) where smul r a := ⟨r * a.fst, r • a.snd⟩

instance : Nontrivial (BilinExtension f) where
  exists_pair_ne := ⟨1, 0, fun h ↦ one_ne_zero (congrArg BilinExtension.fst h)⟩

instance : AddCommGroup (BilinExtension f) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n a := n • a
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Multiplication operation on `BilinExtension f` (`\eqref{definicion de producto en A}`). -/
def mulBilin (a b : BilinExtension f) : BilinExtension f :=
  ⟨a.fst * b.fst + f a.snd b.snd,
    a.fst • b.snd + b.fst • a.snd + (2 : 𝔽)⁻¹ • ⁅a.snd, b.snd⁆⟩

instance : NonAssocRing (BilinExtension f) where
  mul := mulBilin
  left_distrib a b c := by
    apply BilinExtension.ext
    · change a.fst * (b.fst + c.fst) + f a.snd (b.snd + c.snd) =
        (a.fst * b.fst + f a.snd b.snd) + (a.fst * c.fst + f a.snd c.snd)
      simp only [mul_add, map_add]
      ring
    · change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd +
          (2 : 𝔽)⁻¹ • ⁅a.snd, b.snd + c.snd⁆ =
        (a.fst • b.snd + b.fst • a.snd + (2 : 𝔽)⁻¹ • ⁅a.snd, b.snd⁆) +
        (a.fst • c.snd + c.fst • a.snd + (2 : 𝔽)⁻¹ • ⁅a.snd, c.snd⁆)
      simp only [smul_add, add_smul, lie_add]
      abel
  right_distrib a b c := by
    apply BilinExtension.ext
    · change (a.fst + b.fst) * c.fst + f (a.snd + b.snd) c.snd =
        (a.fst * c.fst + f a.snd c.snd) + (b.fst * c.fst + f b.snd c.snd)
      simp only [add_mul, map_add, LinearMap.add_apply]
      ring
    · change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) +
          (2 : 𝔽)⁻¹ • ⁅a.snd + b.snd, c.snd⁆ =
        (a.fst • c.snd + c.fst • a.snd + (2 : 𝔽)⁻¹ • ⁅a.snd, c.snd⁆) +
        (b.fst • c.snd + c.fst • b.snd + (2 : 𝔽)⁻¹ • ⁅b.snd, c.snd⁆)
      simp only [add_smul, smul_add, add_lie]
      abel
  zero_mul a := by
    apply BilinExtension.ext
    · change (0 : 𝔽) * a.fst + f 0 a.snd = 0; simp
    · change (0 : 𝔽) • a.snd + a.fst • (0 : L) + (2 : 𝔽)⁻¹ • ⁅(0 : L), a.snd⁆ = 0; simp
  mul_zero a := by
    apply BilinExtension.ext
    · change a.fst * (0 : 𝔽) + f a.snd 0 = 0; simp
    · change a.fst • (0 : L) + (0 : 𝔽) • a.snd + (2 : 𝔽)⁻¹ • ⁅a.snd, (0 : L)⁆ = 0; simp
  one_mul a := by
    apply BilinExtension.ext
    · change (1 : 𝔽) * a.fst + f 0 a.snd = a.fst; simp
    · change (1 : 𝔽) • a.snd + a.fst • (0 : L) + (2 : 𝔽)⁻¹ • ⁅(0 : L), a.snd⁆ = a.snd; simp
  mul_one a := by
    apply BilinExtension.ext
    · change a.fst * (1 : 𝔽) + f a.snd 0 = a.fst; simp
    · change a.fst • (0 : L) + (1 : 𝔽) • a.snd + (2 : 𝔽)⁻¹ • ⁅a.snd, (0 : L)⁆ = a.snd; simp
  natCast n := ⟨n, 0⟩
  natCast_zero := by
    apply BilinExtension.ext
    · exact Nat.cast_zero
    · rfl
  natCast_succ n := by
    apply BilinExtension.ext
    · exact Nat.cast_succ n
    · exact (add_zero (0 : L)).symm
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by
    apply BilinExtension.ext
    · exact Int.cast_natCast n
    · rfl
  intCast_negSucc n := by
    apply BilinExtension.ext
    · exact Int.cast_negSucc n
    · exact (neg_zero (G := L)).symm

@[simp] theorem BilinExtension.zero_fst : (0 : BilinExtension f).fst = 0 := rfl
@[simp] theorem BilinExtension.zero_snd : (0 : BilinExtension f).snd = 0 := rfl
@[simp] theorem BilinExtension.one_fst : (1 : BilinExtension f).fst = 1 := rfl
@[simp] theorem BilinExtension.one_snd : (1 : BilinExtension f).snd = 0 := rfl
@[simp] theorem BilinExtension.add_fst (a b : BilinExtension f) :
    (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem BilinExtension.add_snd (a b : BilinExtension f) :
    (a + b).snd = a.snd + b.snd := rfl
@[simp] theorem BilinExtension.neg_fst (a : BilinExtension f) : (-a).fst = -a.fst := rfl
@[simp] theorem BilinExtension.neg_snd (a : BilinExtension f) : (-a).snd = -a.snd := rfl
@[simp] theorem BilinExtension.sub_fst (a b : BilinExtension f) :
    (a - b).fst = a.fst - b.fst := rfl
@[simp] theorem BilinExtension.sub_snd (a b : BilinExtension f) :
    (a - b).snd = a.snd - b.snd := rfl
@[simp] theorem BilinExtension.smul_fst (r : 𝔽) (a : BilinExtension f) :
    (r • a).fst = r * a.fst := rfl
@[simp] theorem BilinExtension.smul_snd (r : 𝔽) (a : BilinExtension f) :
    (r • a).snd = r • a.snd := rfl
@[simp] theorem BilinExtension.mul_fst (a b : BilinExtension f) :
    (a * b).fst = a.fst * b.fst + f a.snd b.snd := rfl
@[simp] theorem BilinExtension.mul_snd (a b : BilinExtension f) :
    (a * b).snd = a.fst • b.snd + b.fst • a.snd + (2 : 𝔽)⁻¹ • ⁅a.snd, b.snd⁆ := rfl

instance : Module 𝔽 (BilinExtension f) where
  one_smul a := by
    apply BilinExtension.ext
    · change (1 : 𝔽) * a.fst = a.fst; exact one_mul a.fst
    · change (1 : 𝔽) • a.snd = a.snd; exact one_smul 𝔽 a.snd
  mul_smul r s a := by
    apply BilinExtension.ext
    · change (r * s) * a.fst = r * (s * a.fst); exact mul_assoc r s a.fst
    · change (r * s) • a.snd = r • (s • a.snd); exact mul_smul r s a.snd
  smul_zero r := by
    apply BilinExtension.ext
    · change r * (0 : 𝔽) = 0; exact mul_zero r
    · change r • (0 : L) = 0; exact smul_zero r
  smul_add r a b := by
    apply BilinExtension.ext
    · change r * (a.fst + b.fst) = r * a.fst + r * b.fst; exact mul_add r a.fst b.fst
    · change r • (a.snd + b.snd) = r • a.snd + r • b.snd; exact smul_add r a.snd b.snd
  add_smul r s a := by
    apply BilinExtension.ext
    · change (r + s) * a.fst = r * a.fst + s * a.fst; exact add_mul r s a.fst
    · change (r + s) • a.snd = r • a.snd + s • a.snd; exact add_smul r s a.snd
  zero_smul a := by
    apply BilinExtension.ext
    · change (0 : 𝔽) * a.fst = 0; exact zero_mul a.fst
    · change (0 : 𝔽) • a.snd = 0; exact zero_smul 𝔽 a.snd

end BilinExtensionInst

section Theorem2Part1

variable {𝔽 L : Type*} [Field 𝔽] [NeZero (2 : 𝔽)]
  [LieRing L] [LieAlgebra 𝔽 L] [FiniteDimensional 𝔽 L] [LieModule.IsNilpotent L L]

private lemma two_ne_zero_alg : (2 : 𝔽) ≠ 0 := NeZero.ne (2 : 𝔽)

omit [NeZero (2 : 𝔽)] [FiniteDimensional 𝔽 L] in
private lemma nilpotent_ad_cube_eq_smul_ad_imp_zero (x z : L) (c : 𝔽) (hc : c ≠ 0)
    (heig : ⁅x, ⁅x, ⁅x, z⁆⁆⁆ = c • ⁅x, z⁆) : ⁅x, z⁆ = 0 := by
  obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent 𝔽 L L
  have hmem : ∀ k : ℕ, (c ^ k) • ⁅x, z⁆ ∈ LieModule.lowerCentralSeries 𝔽 L L (2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_smul]
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top z)
    | succ k ih =>
      have h1 : ⁅x, (c ^ k) • ⁅x, z⁆⁆ ∈ LieModule.lowerCentralSeries 𝔽 L L (2 * k + 2) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ih
      have h2 : ⁅x, ⁅x, (c ^ k) • ⁅x, z⁆⁆⁆ ∈ LieModule.lowerCentralSeries 𝔽 L L (2 * k + 3) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) h1
      have hstep : ⁅x, ⁅x, (c ^ k) • ⁅x, z⁆⁆⁆ = (c ^ (k + 1)) • ⁅x, z⁆ := by
        simp only [lie_smul, heig, smul_smul, pow_succ]
      rw [hstep, show 2 * k + 3 = 2 * (k + 1) + 1 by omega] at h2
      exact h2
  have hle : LieModule.lowerCentralSeries 𝔽 L L (2 * n + 1) = ⊥ := by
    refine le_bot_iff.mp (le_trans ?_ hn.le)
    exact antitone_nat_of_succ_le (fun k ↦ by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_le_right _ _) (by omega)
  have h0 : (c ^ n) • ⁅x, z⁆ = 0 := by
    have hm := hmem n
    rw [hle, LieSubmodule.mem_bot] at hm
    exact hm
  exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero n hc)

omit [FiniteDimensional 𝔽 L] in
/-- **Theorem 4.1(i)**: Let `L` be a finite-dimensional nilpotent Lie algebra
over a field `𝔽` with `2 ≠ 0` and `dim L > 1`, and let `f` be a nonzero symmetric `L`-invariant
bilinear form on `L`. Then `f` is non-degenerate if and only if the unital non-associative algebra
`A_f = BilinExtension f` is simple. -/
theorem nondegenerate_iff_isSimpleUnitalAlgebra
    (f : LinearMap.BilinForm 𝔽 L) (hf_symm : f.IsSymm)
    (hf_inv : f.lieInvariant L) (hdim : 1 < Module.finrank 𝔽 L) :
    f.Nondegenerate ↔ IsSimpleUnitalAlgebra 𝔽 (BilinExtension f) := by
  constructor
  · intro hf_nd
    refine ⟨inferInstance, fun I hI ↦ ?_⟩
    by_cases hI_bot : I = ⊥
    · exact Or.inl hI_bot
    · right
      suffices hone : (1 : BilinExtension f) ∈ I by
        rw [eq_top_iff]
        intro a _
        have ha1 := (hI a 1 hone).1
        rwa [mul_one] at ha1
      obtain ⟨q, hqI, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_bot
      have hex_fst : ∃ p ∈ I, p.fst ≠ 0 := by
        by_cases hq1 : q.fst ≠ 0
        · exact ⟨q, hqI, hq1⟩
        · push Not at hq1
          have hq2 : q.snd ≠ 0 := by
            intro h2
            apply hq0
            apply BilinExtension.ext
            · exact hq1
            · exact h2
          have hnot_orth : ¬ ∀ y : L, f q.snd y = 0 := fun hall ↦ hq2 (hf_nd.1 q.snd hall)
          push Not at hnot_orth
          obtain ⟨y, hy⟩ := hnot_orth
          refine ⟨q * ⟨0, y⟩, (hI ⟨0, y⟩ q hqI).2, ?_⟩
          simp [hq1, hy]
      by_cases hnot_null : ∃ p ∈ I, -p.fst ^ 2 + f p.snd p.snd ≠ 0
      · obtain ⟨p, hpI, hdisc⟩ := hnot_null
        have hprod : p * ⟨-p.fst, p.snd⟩ ∈ I := (hI ⟨-p.fst, p.snd⟩ p hpI).2
        have hprod_eq :
            p * ⟨-p.fst, p.snd⟩ = (-p.fst ^ 2 + f p.snd p.snd) • (1 : BilinExtension f) := by
          ext
          · simp only [BilinExtension.mul_fst, BilinExtension.smul_fst, BilinExtension.one_fst]
            ring
          · simp only [BilinExtension.mul_snd, BilinExtension.smul_snd, BilinExtension.one_snd,
              lie_self, smul_zero, add_zero]
            module
        rw [hprod_eq] at hprod
        have h1 := Submodule.smul_mem I (-p.fst ^ 2 + f p.snd p.snd)⁻¹ hprod
        rwa [smul_smul, inv_mul_cancel₀ hdisc, one_smul] at h1
      · push Not at hnot_null
        exfalso
        obtain ⟨⟨ξ, x⟩, hξxI, hξ⟩ := hex_fst
        have hnull : ∀ p ∈ I, p.fst ^ 2 = f p.snd p.snd := by
          intro p hp
          have h0 := hnot_null p hp
          calc p.fst ^ 2 = p.fst ^ 2 + (-p.fst ^ 2 + f p.snd p.snd) := by rw [h0, add_zero]
            _ = f p.snd p.snd := by ring
        have hx0 : x ≠ 0 := by
          intro hx0
          have h := hnull ⟨ξ, x⟩ hξxI
          rw [hx0, map_zero] at h
          exact hξ ((pow_eq_zero_iff two_ne_zero).mp h)
        have hquad : ∀ y : L, (f x y) ^ 2 = ξ ^ 2 * f y y + ((2 : 𝔽)⁻¹) ^ 2 * f ⁅x, y⁆ ⁅x, y⁆ := by
          intro y
          have hprod : (⟨ξ, x⟩ : BilinExtension f) * ⟨0, y⟩ ∈ I := (hI ⟨0, y⟩ ⟨ξ, x⟩ hξxI).2
          have h0 := hnull _ hprod
          simp only [BilinExtension.mul_fst, BilinExtension.mul_snd, mul_zero, zero_add,
            zero_smul, add_zero] at h0
          have horth : f y ⁅x, y⁆ = 0 := by
            have h1 := hf_inv x y y
            have h2 := hf_symm.eq y ⁅x, y⁆
            have hdouble : 2 * f y ⁅x, y⁆ = 0 := by linear_combination h1 + h2
            exact (mul_eq_zero.mp hdouble).resolve_left two_ne_zero_alg
          have horth' : f ⁅x, y⁆ y = 0 := (hf_symm.eq ⁅x, y⁆ y).trans horth
          have hexp : f (ξ • y + (2 : 𝔽)⁻¹ • ⁅x, y⁆) (ξ • y + (2 : 𝔽)⁻¹ • ⁅x, y⁆) =
              ξ ^ 2 * f y y + ((2 : 𝔽)⁻¹) ^ 2 * f ⁅x, y⁆ ⁅x, y⁆ := by
            simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              horth, horth', mul_zero, add_zero, zero_add]
            ring
          exact h0.trans hexp
        have hpol : ∀ y z : L,
            f x y * f x z = ξ ^ 2 * f y z - ((2 : 𝔽)⁻¹) ^ 2 * f y ⁅x, ⁅x, z⁆⁆ := by
          intro y z
          have hyz := hquad (y + z)
          have hy := hquad y
          have hz := hquad z
          simp only [map_add, lie_add, LinearMap.add_apply] at hyz
          have h2 : (2 : 𝔽) ≠ 0 := two_ne_zero_alg
          have hsym_yz : f z y = f y z := hf_symm.eq z y
          have hsym_br : f ⁅x, z⁆ ⁅x, y⁆ = f ⁅x, y⁆ ⁅x, z⁆ := hf_symm.eq _ _
          rw [hsym_yz, hsym_br] at hyz
          have hstep : 2 * (f x y * f x z) =
              2 * (ξ ^ 2 * f y z + ((2 : 𝔽)⁻¹) ^ 2 * f ⁅x, y⁆ ⁅x, z⁆) := by
            ring_nf at hyz hy hz ⊢
            linear_combination hyz - hy - hz
          have hdiv : f x y * f x z = ξ ^ 2 * f y z + ((2 : 𝔽)⁻¹) ^ 2 * f ⁅x, y⁆ ⁅x, z⁆ :=
            mul_left_cancel₀ h2 hstep
          have hbr : f ⁅x, y⁆ ⁅x, z⁆ = -f y ⁅x, ⁅x, z⁆⁆ := hf_inv x y ⁅x, z⁆
          rw [hbr] at hdiv
          ring_nf at hdiv ⊢
          exact hdiv
        have hvec : ∀ z : L,
            f x z • x = ξ ^ 2 • z - ((2 : 𝔽)⁻¹) ^ 2 • ⁅x, ⁅x, z⁆⁆ := by
          intro z
          apply sub_eq_zero.mp
          apply hf_nd.2
          intro y
          have hp := hpol y z
          have hsym_xy : f y x = f x y := hf_symm.eq y x
          simp only [map_sub, map_smul, smul_eq_mul, hsym_xy]
          linear_combination hp
        have heig : ∀ z : L, ⁅x, ⁅x, ⁅x, z⁆⁆⁆ = (2 * ξ) ^ 2 • ⁅x, z⁆ := by
          intro z
          have hv := congrArg (fun w : L ↦ ⁅x, w⁆) (hvec z)
          simp only [lie_smul, lie_self, smul_zero, lie_sub] at hv
          have h2 : (2 : 𝔽) ≠ 0 := two_ne_zero_alg
          have h1 : ((2 : 𝔽)⁻¹) ^ 2 • ⁅x, ⁅x, ⁅x, z⁆⁆⁆ = ξ ^ 2 • ⁅x, z⁆ :=
            (sub_eq_zero.mp hv.symm).symm
          have h2' := congrArg (fun w : L ↦ (2 : 𝔽) ^ 2 • w) h1
          simp only [smul_smul] at h2'
          have hcancel : (2 : 𝔽) ^ 2 * ((2 : 𝔽)⁻¹) ^ 2 = 1 := by field_simp
          rw [hcancel, one_smul, ← mul_pow] at h2'
          exact h2'
        have had_zero : ∀ z : L, ⁅x, z⁆ = 0 := by
          intro z
          exact nilpotent_ad_cube_eq_smul_ad_imp_zero x z ((2 * ξ) ^ 2)
            (pow_ne_zero 2 (mul_ne_zero two_ne_zero_alg hξ)) (heig z)
        have hspan : (⊤ : Submodule 𝔽 L) ≤ Submodule.span 𝔽 ({x} : Set L) := by
          intro z _
          have hv := hvec z
          rw [had_zero z, lie_zero, smul_zero, sub_zero] at hv
          have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
          have hz_eq : z = ((ξ ^ 2)⁻¹ * f x z) • x := by
            rw [mul_smul, hv, ← mul_smul, inv_mul_cancel₀ hξ2, one_smul]
          rw [hz_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
        have hfin : Module.finrank 𝔽 L ≤ 1 := by
          calc Module.finrank 𝔽 L = Module.finrank 𝔽 (⊤ : Submodule 𝔽 L) :=
                (finrank_top 𝔽 L).symm
            _ ≤ Module.finrank 𝔽 (Submodule.span 𝔽 ({x} : Set L)) :=
                Submodule.finrank_mono hspan
            _ ≤ 1 := (finrank_span_singleton hx0).le
        omega
  · rintro ⟨_, hsimple⟩
    let R : Submodule 𝔽 L := LinearMap.ker f
    let IR : Submodule 𝔽 (BilinExtension f) :=
      { carrier := {p | p.fst = 0 ∧ p.snd ∈ R}
        zero_mem' := ⟨rfl, zero_mem R⟩
        add_mem' := fun {p q} hp hq ↦
          ⟨by simp only [BilinExtension.add_fst, hp.1, hq.1, add_zero], add_mem hp.2 hq.2⟩
        smul_mem' := fun r {p} hp ↦
          ⟨by simp only [BilinExtension.smul_fst, hp.1, mul_zero], Submodule.smul_mem R r hp.2⟩ }
    have hIR_ideal : IsTwoSidedIdeal 𝔽 IR := by
      rintro ⟨η, y⟩ ⟨ξ, x⟩ ⟨hξ0, hxR⟩
      change ξ = 0 at hξ0
      change x ∈ R at hxR
      have hx_all : ∀ z : L, f x z = 0 := fun z ↦
        congrArg (fun g : Dual 𝔽 L ↦ g z) (LinearMap.mem_ker.mp hxR)
      have hyx : f y x = 0 := (hf_symm.eq y x).trans (hx_all y)
      have hbr_mem : ⁅x, y⁆ ∈ R := by
        rw [LinearMap.mem_ker]
        ext z
        simp only [LinearMap.zero_apply]
        rw [← lie_skew x y, map_neg, LinearMap.neg_apply, hf_inv y x z, hx_all ⁅y, z⁆,
          neg_zero, neg_zero]
      have hbr_mem' : ⁅y, x⁆ ∈ R := by
        have hskew : ⁅y, x⁆ = -⁅x, y⁆ := (lie_skew y x).symm
        rw [hskew]
        exact neg_mem hbr_mem
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [BilinExtension.mul_fst, hξ0, mul_zero, hyx, add_zero]
      · simp only [BilinExtension.mul_snd, hξ0, zero_smul]
        rw [add_zero]
        exact add_mem (Submodule.smul_mem R η hxR) (Submodule.smul_mem R (2 : 𝔽)⁻¹ hbr_mem')
      · simp only [BilinExtension.mul_fst, hξ0, zero_mul, hx_all y, add_zero]
      · simp only [BilinExtension.mul_snd, hξ0, zero_smul]
        rw [zero_add]
        exact add_mem (Submodule.smul_mem R η hxR) (Submodule.smul_mem R (2 : 𝔽)⁻¹ hbr_mem)
    have hIR_ne_top : IR ≠ ⊤ := by
      intro htop
      have h1 : (1 : BilinExtension f) ∈ IR := htop ▸ Submodule.mem_top
      exact one_ne_zero h1.1
    have hIR_bot : IR = ⊥ := (hsimple IR hIR_ideal).resolve_right hIR_ne_top
    have hleft : f.SeparatingLeft := by
      intro x hx
      have hxIR : (⟨0, x⟩ : BilinExtension f) ∈ IR := by
        refine ⟨rfl, LinearMap.mem_ker.mpr ?_⟩
        ext y
        exact hx y
      rw [hIR_bot, Submodule.mem_bot] at hxIR
      exact congrArg BilinExtension.snd hxIR
    exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ (hf_symm.eq y x).trans (hy x)⟩

end Theorem2Part1

section Theorem2Part2

variable {𝔽 L : Type*} [Field 𝔽] [NeZero (2 : 𝔽)] [LieRing L] [LieAlgebra 𝔽 L]

/-- Commutator Lie algebra `(A_f, [·, ·]_f)` of `BilinExtension f`. -/
@[ext]
structure CommutatorLie (f : LinearMap.BilinForm 𝔽 L) where
  /-- Underlying element of `BilinExtension f`. -/
  toExt : BilinExtension f

section CommutatorLieInst

variable {f : LinearMap.BilinForm 𝔽 L}

instance : Zero (CommutatorLie f) where zero := ⟨0⟩
instance : Add (CommutatorLie f) where add a b := ⟨a.toExt + b.toExt⟩
instance : Neg (CommutatorLie f) where neg a := ⟨-a.toExt⟩
instance : Sub (CommutatorLie f) where sub a b := ⟨a.toExt - b.toExt⟩
instance : SMul ℕ (CommutatorLie f) where smul n a := ⟨n • a.toExt⟩
instance : SMul ℤ (CommutatorLie f) where smul n a := ⟨n • a.toExt⟩
instance : SMul 𝔽 (CommutatorLie f) where smul r a := ⟨r • a.toExt⟩

instance : Bracket (CommutatorLie f) (CommutatorLie f) where
  bracket a b := ⟨a.toExt * b.toExt - b.toExt * a.toExt⟩

omit [NeZero (2 : 𝔽)] in
@[simp]
theorem CommutatorLie.zero_toExt : (0 : CommutatorLie f).toExt = 0 := rfl

omit [NeZero (2 : 𝔽)] in
@[simp]
theorem CommutatorLie.add_toExt (a b : CommutatorLie f) :
    (a + b).toExt = a.toExt + b.toExt := rfl

omit [NeZero (2 : 𝔽)] in
@[simp]
theorem CommutatorLie.smul_toExt (r : 𝔽) (a : CommutatorLie f) :
    (r • a).toExt = r • a.toExt := rfl

omit [NeZero (2 : 𝔽)] in
@[simp]
theorem CommutatorLie.bracket_toExt (a b : CommutatorLie f) :
    ⁅a, b⁆.toExt = a.toExt * b.toExt - b.toExt * a.toExt := rfl

instance : AddCommGroup (CommutatorLie f) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n a := n • a
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

instance : Module 𝔽 (CommutatorLie f) where
  one_smul a := by
    apply CommutatorLie.ext; apply BilinExtension.ext
    · change (1 : 𝔽) * a.toExt.fst = a.toExt.fst; exact one_mul a.toExt.fst
    · change (1 : 𝔽) • a.toExt.snd = a.toExt.snd; exact one_smul 𝔽 a.toExt.snd
  mul_smul r s a := by
    apply CommutatorLie.ext; apply BilinExtension.ext
    · change (r * s) * a.toExt.fst = r * (s * a.toExt.fst); exact mul_assoc r s a.toExt.fst
    · change (r * s) • a.toExt.snd = r • (s • a.toExt.snd); exact mul_smul r s a.toExt.snd
  smul_zero r := by
    apply CommutatorLie.ext; apply BilinExtension.ext
    · change r * (0 : 𝔽) = 0; exact mul_zero r
    · change r • (0 : L) = 0; exact smul_zero r
  smul_add r a b := by
    apply CommutatorLie.ext; apply BilinExtension.ext
    · change r * (a.toExt.fst + b.toExt.fst) = r * a.toExt.fst + r * b.toExt.fst
      exact mul_add r a.toExt.fst b.toExt.fst
    · change r • (a.toExt.snd + b.toExt.snd) = r • a.toExt.snd + r • b.toExt.snd
      exact smul_add r a.toExt.snd b.toExt.snd
  add_smul r s a := by
    apply CommutatorLie.ext; apply BilinExtension.ext
    · change (r + s) * a.toExt.fst = r * a.toExt.fst + s * a.toExt.fst
      exact add_mul r s a.toExt.fst
    · change (r + s) • a.toExt.snd = r • a.toExt.snd + s • a.toExt.snd
      exact add_smul r s a.toExt.snd
  zero_smul a := by
    apply CommutatorLie.ext; apply BilinExtension.ext
    · change (0 : 𝔽) * a.toExt.fst = 0; exact zero_mul a.toExt.fst
    · change (0 : 𝔽) • a.toExt.snd = 0; exact zero_smul 𝔽 a.toExt.snd

private lemma commutator_eq (hf_symm : f.IsSymm) (a b : CommutatorLie f) :
    ⁅a, b⁆ = ⟨⟨0, ⁅a.toExt.snd, b.toExt.snd⁆⟩⟩ := by
  apply CommutatorLie.ext
  apply BilinExtension.ext
  · simp only [CommutatorLie.bracket_toExt, BilinExtension.sub_fst, BilinExtension.mul_fst,
      hf_symm.eq a.toExt.snd b.toExt.snd]
    ring
  · simp only [CommutatorLie.bracket_toExt, BilinExtension.sub_snd, BilinExtension.mul_snd]
    have hskew : ⁅b.toExt.snd, a.toExt.snd⁆ = -⁅a.toExt.snd, b.toExt.snd⁆ :=
      (lie_skew b.toExt.snd a.toExt.snd).symm
    rw [hskew, smul_neg]
    have h2 : (2 : 𝔽) ≠ 0 := two_ne_zero_alg
    have hhalf : (2 : 𝔽)⁻¹ + (2 : 𝔽)⁻¹ = 1 := by field_simp; ring
    have hdiff :
        a.toExt.fst • b.toExt.snd + b.toExt.fst • a.toExt.snd +
          (2 : 𝔽)⁻¹ • ⁅a.toExt.snd, b.toExt.snd⁆ -
          (b.toExt.fst • a.toExt.snd + a.toExt.fst • b.toExt.snd +
            -((2 : 𝔽)⁻¹ • ⁅a.toExt.snd, b.toExt.snd⁆)) =
          ((2 : 𝔽)⁻¹ + (2 : 𝔽)⁻¹) • ⁅a.toExt.snd, b.toExt.snd⁆ := by
      rw [add_smul]
      abel
    rw [hdiff, hhalf, one_smul]

/-- When `f` is symmetric, the commutator bracket makes `CommutatorLie f` a Lie ring. -/
@[instance_reducible]
def commutatorLieRing (hf_symm : f.IsSymm) : LieRing (CommutatorLie f) where
  add_lie a b c := by
    simp only [commutator_eq hf_symm, CommutatorLie.add_toExt, BilinExtension.add_snd, add_lie]
    apply CommutatorLie.ext
    apply BilinExtension.ext
    · exact (add_zero (0 : 𝔽)).symm
    · rfl
  lie_add a b c := by
    simp only [commutator_eq hf_symm, CommutatorLie.add_toExt, BilinExtension.add_snd, lie_add]
    apply CommutatorLie.ext
    apply BilinExtension.ext
    · exact (add_zero (0 : 𝔽)).symm
    · rfl
  lie_self a := by
    simp only [commutator_eq hf_symm, lie_self]
    rfl
  leibniz_lie a b c := by
    simp only [commutator_eq hf_symm]
    apply CommutatorLie.ext
    apply BilinExtension.ext
    · change (0 : 𝔽) = 0 + 0; ring
    · change ⁅a.toExt.snd, ⁅b.toExt.snd, c.toExt.snd⁆⁆ =
        ⁅⁅a.toExt.snd, b.toExt.snd⁆, c.toExt.snd⁆ + ⁅b.toExt.snd, ⁅a.toExt.snd, c.toExt.snd⁆⁆
      exact leibniz_lie _ _ _

/-- When `f` is symmetric, the commutator bracket makes `CommutatorLie f` a Lie algebra over `𝔽`. -/
@[instance_reducible]
def commutatorLieAlgebra (hf_symm : f.IsSymm) :
    let _ := commutatorLieRing hf_symm
    LieAlgebra 𝔽 (CommutatorLie f) := by
  let _ := commutatorLieRing hf_symm
  exact
    { toModule := inferInstance
      lie_smul := fun r a b ↦ by
        change ⁅a, r • b⁆ = r • ⁅a, b⁆
        simp only [commutator_eq hf_symm, CommutatorLie.smul_toExt, BilinExtension.smul_snd,
          lie_smul]
        apply CommutatorLie.ext
        apply BilinExtension.ext
        · exact (mul_zero r).symm
        · rfl }

/-- The scalar ideal `𝔽(1, 0)` inside `CommutatorLie f`. -/
def unitIdeal (f : LinearMap.BilinForm 𝔽 L) (hf_symm : f.IsSymm) :
    let _ := commutatorLieRing hf_symm
    let _ := commutatorLieAlgebra hf_symm
    LieIdeal 𝔽 (CommutatorLie f) := by
  let _ := commutatorLieRing hf_symm
  let _ := commutatorLieAlgebra hf_symm
  exact
    { carrier := {a | a.toExt.snd = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.toExt.snd = 0 at ha
        change b.toExt.snd = 0 at hb
        change a.toExt.snd + b.toExt.snd = 0
        rw [ha, hb, add_zero]
      smul_mem' := fun r {a} ha ↦ by
        change a.toExt.snd = 0 at ha
        change r • a.toExt.snd = 0
        rw [ha, smul_zero]
      lie_mem := fun {a b} hb ↦ by
        change b.toExt.snd = 0 at hb
        change ⁅a, b⁆.toExt.snd = 0
        simp [commutator_eq hf_symm, hb] }

/-- **Theorem 4.1(ii)**: The quotient `(A_f / 𝔽(1, 0), [·, ·]_f)` is
Lie-isomorphic to `L` via `(ξ, x) + 𝔽(1, 0) ↦ x`. -/
noncomputable def quotientUnitLieEquiv (f : LinearMap.BilinForm 𝔽 L) (hf_symm : f.IsSymm) :
    let _ := commutatorLieRing hf_symm
    let _ := commutatorLieAlgebra hf_symm
    (CommutatorLie f ⧸ unitIdeal f hf_symm) ≃ₗ⁅𝔽⁆ L := by
  let _ := commutatorLieRing hf_symm
  let _ := commutatorLieAlgebra hf_symm
  let π : CommutatorLie f →ₗ⁅𝔽⁆ L :=
    { toFun := fun a ↦ a.toExt.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {a b} ↦ by
        change ⁅a, b⁆.toExt.snd = ⁅a.toExt.snd, b.toExt.snd⁆
        simp [commutator_eq hf_symm] }
  exact
    { toFun := Submodule.liftQ (unitIdeal f hf_symm).toSubmodule π.toLinearMap
        (fun a ha ↦ by
          change a.toExt.snd = 0 at ha
          exact ha)
      invFun := fun x ↦ LieSubmodule.Quotient.mk ⟨⟨0, x⟩⟩
      left_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H a =>
          apply (Submodule.Quotient.eq _).mpr
          change a.toExt.snd - a.toExt.snd = 0
          exact sub_self _
      right_inv := fun _ ↦ rfl
      map_add' := fun q₁ q₂ ↦ by
        induction q₁ using Submodule.Quotient.induction_on
        induction q₂ using Submodule.Quotient.induction_on
        rfl
      map_smul' := fun r q ↦ by
        induction q using Submodule.Quotient.induction_on
        rfl
      map_lie' := fun {q₁ q₂} ↦ by
        induction q₁ using Submodule.Quotient.induction_on with
        | H a =>
          induction q₂ using Submodule.Quotient.induction_on with
          | H b =>
            rw [← LieSubmodule.Quotient.mk_bracket]
            change ⁅a, b⁆.toExt.snd = ⁅a.toExt.snd, b.toExt.snd⁆
            simp [commutator_eq hf_symm] }

end CommutatorLieInst

end Theorem2Part2

end UnitalNonAssocAlgebra

end Papers.arxiv_2409_09017
