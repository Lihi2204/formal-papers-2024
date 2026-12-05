module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2404_09315.BraceEquivalences

/-!
# Nilpotent Algebras of Class Two, Bi-Skew $F$-Braces, and Defining Matrices

This module formalizes the direct-sum structure of nilpotent $F$-algebras of class two via
two-sided nondegenerate vector-valued bilinear maps, their correspondence with two-sided bi-skew
$F$-braces, and the coordinate representation by sequences of defining $m \times m$ matrices over
an arbitrary field $F$.

## Main declarations

- **Annihilators, bilinear maps, and direct sums**: `squareSubmodule_le_annihilator`,
  `squareSubmodule_ne_bot`, `annihilator_ne_bot`, `IsNondegenerateBilinMap`, `assocBilinMapFull`,
  `assocBilinMap`, `isNondegenerateBilinMap_assocBilinMap`, `BilinProdAlg`,
  `BilinProdAlg.equivProd`, `BilinProdAlg.instModuleFinite`, `mem_annihilator_bilinProdAlg_iff`,
  `annihilator_bilinProdAlg`, `isNilpotentClassTwo_bilinProdAlg`, `bilinProdAlgEquivOfIsCompl`.
- **Two-sided bi-skew $F$-brace correspondence**: `IsTwoSidedFieldBrace`,
  `isTwoSidedFieldBrace_of_mul_comm`, `instIsTwoSidedFieldBraceZMod2`, `NilpotentCircleBrace`
  (with `LeftBrace`, `IsTwoSidedBrace`, `IsBiSkewBrace`, `IsFieldBrace`, `IsTwoSidedFieldBrace`
  instances), and `BraceRing` instances (`IsNilpotentClassAtMostTwo`, `Module`, `linearEquiv`,
  `instModuleFinite`, `SMulCommClass`, `IsScalarTower`).
- **Defining matrices and rank criterion**: `matrixSeqBilin`, `MatrixSeqAlg`, `horizConcat`,
  `bothConcat`, `isNondegenerateBilinMap_matrixSeqBilin_iff_rank_bothConcat`,
  `isNondegenerateBilinMap_matrixSeqBilin_iff_rank_horizConcat`, `nonSymmNondegB`,
  `isNondegenerateBilinMap_nonSymmNondegB`, `rank_horizConcat_nonSymmNondegB`,
  `finrank_squareSubmodule_matrixSeqAlg`.

## Source correspondence

- `arXiv:2404.09315v1`, `AutBiMinimalU.tex`, Section 4
  (`\label{sec:algebras}`):
  - `\label{th1}`, `\label{product}`: `squareSubmodule_le_annihilator`, `squareSubmodule_ne_bot`,
    `annihilator_ne_bot`, `IsNondegenerateBilinMap`, `assocBilinMap`,
    `isNondegenerateBilinMap_assocBilinMap`, `BilinProdAlg`, `mem_annihilator_bilinProdAlg_iff`,
    `annihilator_bilinProdAlg`, `isNilpotentClassTwo_bilinProdAlg`, `bilinProdAlgEquivOfIsCompl`.
  - `\label{fdsb}`: `IsTwoSidedFieldBrace`, `NilpotentCircleBrace`, `BraceRing`,
    `BraceRing.linearEquiv`, `BraceRing.instModuleFinite`.
  - `\label{R2}` and matrix-space preliminaries: `matrixSeqBilin`, `MatrixSeqAlg`, `horizConcat`,
    `bothConcat`, `isNondegenerateBilinMap_matrixSeqBilin_iff_rank_bothConcat`,
    `isNondegenerateBilinMap_matrixSeqBilin_iff_rank_horizConcat`,
    `finrank_squareSubmodule_matrixSeqAlg`.
-/

@[expose] public section

open scoped Matrix NonUnitalAlgEquiv

namespace Papers.arxiv_2404_09315

/-! ### 1. Annihilators, Nondegenerate Bilinear Maps, and Direct-Sum Algebras -/

section AnnihilatorAndBilin

/-- In any algebra of nilpotency class at most two, $R^2 \le \mathrm{Ann}(R)$. -/
theorem squareSubmodule_le_annihilator {F R : Type*} [CommSemiring F] [NonUnitalNonAssocRing R]
    [Module F R] [IsScalarTower F R R] [SMulCommClass F R R] [IsNilpotentClassAtMostTwo R] :
    NonAssocAlgebra.squareSubmodule F R ≤ NonAssocAlgebra.annihilator F R := by
  rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
  exact fun x _ y _ z ↦ ⟨IsNilpotentClassAtMostTwo.mul_mul_eq_zero x y z,
    IsNilpotentClassAtMostTwo.mul_mul_eq_zero' z x y⟩

/-- In a nilpotent algebra of class two, the square ideal $R^2$ is nonzero. -/
theorem squareSubmodule_ne_bot {F R : Type*} [CommSemiring F] [NonUnitalNonAssocRing R]
    [Module F R] [IsNilpotentClassTwo R] :
    NonAssocAlgebra.squareSubmodule F R ≠ ⊥ := fun hbot ↦ by
  obtain ⟨x, y, hxy⟩ := IsNilpotentClassTwo.exists_mul_ne_zero (R := R)
  exact hxy ((Submodule.mem_bot F).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule x y))

/-- In a nilpotent algebra of class two, the annihilator $\mathrm{Ann}(R)$ is nonzero. -/
theorem annihilator_ne_bot {F R : Type*} [CommSemiring F] [NonUnitalNonAssocRing R] [Module F R]
    [IsScalarTower F R R] [SMulCommClass F R R] [IsNilpotentClassTwo R] :
    NonAssocAlgebra.annihilator F R ≠ ⊥ :=
  fun hbot ↦ squareSubmodule_ne_bot (F := F) (R := R)
    (le_bot_iff.mp (hbot ▸ squareSubmodule_le_annihilator (F := F) (R := R)))

end AnnihilatorAndBilin

section NondegenerateBilinDef

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- A bilinear map $\varphi : V \times V \to W$ is **nondegenerate** (two-sided) if every
$x \in V$ satisfying $\varphi(x, y) = 0 = \varphi(y, x)$ for all $y \in V$ is $0$. -/
def IsNondegenerateBilinMap (φ : V →ₗ[F] V →ₗ[F] W) : Prop :=
  ∀ x : V, (∀ y : V, φ x y = 0 ∧ φ y x = 0) → x = 0

/-- Definitional equality for `IsNondegenerateBilinMap`. -/
theorem isNondegenerateBilinMap_def (φ : V →ₗ[F] V →ₗ[F] W) :
    IsNondegenerateBilinMap φ = (∀ x : V, (∀ y : V, φ x y = 0 ∧ φ y x = 0) → x = 0) := rfl

@[simp, grind =]
theorem isNondegenerateBilinMap_iff {φ : V →ₗ[F] V →ₗ[F] W} :
    IsNondegenerateBilinMap φ ↔ ∀ x : V, (∀ y : V, φ x y = 0 ∧ φ y x = 0) → x = 0 := Iff.rfl

end NondegenerateBilinDef

section AssocBilinMap

variable {F R : Type*} [Field F] [NonUnitalNonAssocRing R] [Module F R]
  [IsScalarTower F R R] [SMulCommClass F R R] [IsNilpotentClassAtMostTwo R]

/-- The full bilinear product map $\widehat{\varphi} : R \times R \to \mathrm{Ann}(R)$,
$(x, y) \mapsto x \cdot y$, for a nilpotent $F$-algebra $R$ of class at most two. -/
def assocBilinMapFull : R →ₗ[F] R →ₗ[F] NonAssocAlgebra.annihilator F R where
  toFun x :=
    { toFun := fun y ↦
        ⟨x * y, squareSubmodule_le_annihilator (NonAssocAlgebra.mul_mem_squareSubmodule x y)⟩,
      map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add x y₁ y₂),
      map_smul' := fun c y ↦ Subtype.ext (mul_smul_comm c x y) }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ Subtype.ext (add_mul x₁ x₂ y)
  map_smul' c x := LinearMap.ext fun y ↦ Subtype.ext (smul_mul_assoc c x y)

/-- Definitional evaluation formula for `assocBilinMapFull`. -/
theorem assocBilinMapFull_def (x y : R) : (assocBilinMapFull (F := F) x y : R) = x * y := rfl

@[simp, grind =]
theorem assocBilinMapFull_apply_coe (x y : R) :
    (assocBilinMapFull (F := F) x y : R) = x * y := rfl

/-- The bilinear map $\varphi : V \times V \to \mathrm{Ann}(R)$ associated with a nilpotent
$F$-algebra $R$ of class at most two relative to a subspace $V \le R$ (typically a complement of
$\mathrm{Ann}(R)$). -/
def assocBilinMap (V : Submodule F R) : V →ₗ[F] V →ₗ[F] NonAssocAlgebra.annihilator F R where
  toFun x :=
    { toFun := fun y ↦ assocBilinMapFull (F := F) (x : R) (y : R),
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Definitional evaluation formula for `assocBilinMap`. -/
theorem assocBilinMap_def (V : Submodule F R) (x y : V) :
    (assocBilinMap V x y : R) = (x : R) * (y : R) := rfl

@[simp, grind =]
theorem assocBilinMap_apply_coe (V : Submodule F R) (x y : V) :
    (assocBilinMap V x y : R) = (x : R) * (y : R) := rfl

/-- If $V$ is a complement of $\mathrm{Ann}(R)$ in a nilpotent $F$-algebra $R$ of class at most
two, then `assocBilinMap V` is nondegenerate. -/
theorem isNondegenerateBilinMap_assocBilinMap {V : Submodule F R}
    (hV : IsCompl V (NonAssocAlgebra.annihilator F R)) :
    IsNondegenerateBilinMap (assocBilinMap V) := fun x hx ↦ by
  have hx_ann : (x : R) ∈ NonAssocAlgebra.annihilator F R := fun z ↦ by
    obtain ⟨v, hv, w, hw, rfl⟩ :=
      Submodule.mem_sup.mp (hV.sup_eq_top ▸ Submodule.mem_top (x := z))
    have hxv : (x : R) * v = 0 := by simpa using congrArg Subtype.val (hx ⟨v, hv⟩).1
    have hvx : v * (x : R) = 0 := by simpa using congrArg Subtype.val (hx ⟨v, hv⟩).2
    rw [mul_add, add_mul, hxv, hvx, (hw (x : R)).2, (hw (x : R)).1, add_zero]
    exact ⟨rfl, rfl⟩
  exact Subtype.ext ((Submodule.mem_bot F).mp (hV.inf_eq_bot ▸ ⟨x.2, hx_ann⟩))

end AssocBilinMap

section BilinProdAlgSection

/-- The nilpotent $F$-algebra of class at most two on $V \oplus W$ induced by a bilinear map
$\varphi : V \times V \to W$, with product $(x_1, y_1) \cdot (x_2, y_2) = (0, \varphi(x_1, x_2))$.
-/
structure BilinProdAlg {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (φ : V →ₗ[F] V →ₗ[F] W) where
  /-- The component in $V$. -/
  fst : V
  /-- The component in $W$. -/
  snd : W

namespace BilinProdAlg

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {φ : V →ₗ[F] V →ₗ[F] W}

/-- Extensionality for `BilinProdAlg`. -/
@[ext]
theorem ext {a b : BilinProdAlg φ} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h₁; cases h₂; rfl

/-- Additive and multiplicative `NonUnitalRing` structure on `BilinProdAlg φ`, with product
$(x_1, y_1) \cdot (x_2, y_2) = (0, \varphi(x_1, x_2))$. -/
instance instNonUnitalRing : NonUnitalRing (BilinProdAlg φ) where
  zero := ⟨0, 0⟩; add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩; neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩; nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul n a := ⟨n • a.fst, n • a.snd⟩; mul a b := ⟨0, φ a.fst b.fst⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _); add_zero _ := ext (add_zero _) (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  left_distrib a b c := ext (zero_add 0).symm (map_add (φ a.fst) b.fst c.fst)
  right_distrib a b c := ext (zero_add 0).symm (by
    change φ (a.fst + b.fst) c.fst = φ a.fst c.fst + φ b.fst c.fst
    rw [map_add, LinearMap.add_apply])
  zero_mul a := ext rfl (by change φ 0 a.fst = 0; rw [map_zero, LinearMap.zero_apply])
  mul_zero a := ext rfl (by change φ a.fst 0 = 0; rw [map_zero])
  mul_assoc a _ c := ext rfl (by change φ 0 c.fst = φ a.fst 0; simp)

@[simp, grind =] theorem fst_zero : (0 : BilinProdAlg φ).fst = 0 := rfl
@[simp, grind =] theorem snd_zero : (0 : BilinProdAlg φ).snd = 0 := rfl
@[simp, grind =] theorem fst_add (a b : BilinProdAlg φ) : (a + b).fst = a.fst + b.fst := rfl
@[simp, grind =] theorem snd_add (a b : BilinProdAlg φ) : (a + b).snd = a.snd + b.snd := rfl
@[simp, grind =] theorem fst_neg (a : BilinProdAlg φ) : (-a).fst = -a.fst := rfl
@[simp, grind =] theorem snd_neg (a : BilinProdAlg φ) : (-a).snd = -a.snd := rfl
@[simp, grind =] theorem fst_sub (a b : BilinProdAlg φ) : (a - b).fst = a.fst - b.fst := rfl
@[simp, grind =] theorem snd_sub (a b : BilinProdAlg φ) : (a - b).snd = a.snd - b.snd := rfl
@[simp, grind =] theorem fst_mul (a b : BilinProdAlg φ) : (a * b).fst = 0 := rfl
@[simp, grind =] theorem snd_mul (a b : BilinProdAlg φ) : (a * b).snd = φ a.fst b.fst := rfl

/-- The $F$-vector space structure on `BilinProdAlg φ`. -/
instance instModule : Module F (BilinProdAlg φ) where
  smul c a := ⟨c • a.fst, c • a.snd⟩
  one_smul _ := ext (one_smul F _) (one_smul F _)
  mul_smul c₁ c₂ _ := ext (smul_smul c₁ c₂ _).symm (smul_smul c₁ c₂ _).symm
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add c _ _ := ext (smul_add c _ _) (smul_add c _ _)
  add_smul c₁ c₂ _ := ext (add_smul c₁ c₂ _) (add_smul c₁ c₂ _)
  zero_smul _ := ext (zero_smul F _) (zero_smul F _)

@[simp, grind =] theorem fst_smul (c : F) (a : BilinProdAlg φ) : (c • a).fst = c • a.fst := rfl
@[simp, grind =] theorem snd_smul (c : F) (a : BilinProdAlg φ) : (c • a).snd = c • a.snd := rfl

/-- Left scalar associativity for `BilinProdAlg φ`. -/
instance instIsScalarTower : IsScalarTower F (BilinProdAlg φ) (BilinProdAlg φ) where
  smul_assoc _ _ _ := ext (by simp) (by simp)

/-- Right scalar commutativity for `BilinProdAlg φ`. -/
instance instSMulCommClass : SMulCommClass F (BilinProdAlg φ) (BilinProdAlg φ) where
  smul_comm _ _ _ := ext (by simp) (by simp)

/-- Every `BilinProdAlg φ` is nilpotent of class at most two. -/
instance instIsNilpotentClassAtMostTwo : IsNilpotentClassAtMostTwo (BilinProdAlg φ) where
  mul_mul_eq_zero _ _ _ := ext rfl (by simp)
  mul_mul_eq_zero' _ _ _ := ext rfl (by simp)

/-- Canonical $F$-linear equivalence `BilinProdAlg φ ≃ₗ[F] V × W`. -/
def equivProd (φ : V →ₗ[F] V →ₗ[F] W) : BilinProdAlg φ ≃ₗ[F] V × W where
  toFun a := (a.fst, a.snd); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional formula for `BilinProdAlg.equivProd`. -/
theorem equivProd_def (φ : V →ₗ[F] V →ₗ[F] W) (a : BilinProdAlg φ) :
    equivProd φ a = (a.fst, a.snd) := rfl

@[simp, grind =]
theorem equivProd_apply (φ : V →ₗ[F] V →ₗ[F] W) (a : BilinProdAlg φ) :
    equivProd φ a = (a.fst, a.snd) := rfl

@[simp, grind =]
theorem equivProd_symm_apply (φ : V →ₗ[F] V →ₗ[F] W) (p : V × W) :
    (equivProd φ).symm p = ⟨p.1, p.2⟩ := rfl

/-- Decidable equality on `BilinProdAlg φ` when `V` and `W` have decidable equality. -/
instance instDecidableEq [DecidableEq V] [DecidableEq W] : DecidableEq (BilinProdAlg φ) :=
  (equivProd φ).toEquiv.decidableEq

/-- `Fintype` instance on `BilinProdAlg φ` when `V` and `W` are finite. -/
instance instFintype [Fintype V] [Fintype W] : Fintype (BilinProdAlg φ) :=
  Fintype.ofEquiv (V × W) (equivProd φ).toEquiv.symm

/-- Finite-dimensionality of `BilinProdAlg φ` over $F$ when `V` and `W` are finite-dimensional. -/
instance instModuleFinite [Module.Finite F V] [Module.Finite F W] :
    Module.Finite F (BilinProdAlg φ) :=
  Module.Finite.equiv (equivProd φ).symm

end BilinProdAlg

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- For a nondegenerate bilinear map $\varphi : V \times V \to W$, an element of `BilinProdAlg φ`
lies in the annihilator if and only if its first component is $0$. -/
theorem mem_annihilator_bilinProdAlg_iff {φ : V →ₗ[F] V →ₗ[F] W}
    (hφ : IsNondegenerateBilinMap φ) (a : BilinProdAlg φ) :
    a ∈ NonAssocAlgebra.annihilator F (BilinProdAlg φ) ↔ a.fst = 0 := by
  refine ⟨fun ha ↦ hφ a.fst fun y ↦ ?_, fun ha b ↦ ⟨BilinProdAlg.ext rfl (by simp [ha]),
    BilinProdAlg.ext rfl (by simp [ha])⟩⟩
  exact ⟨congrArg BilinProdAlg.snd (ha ⟨y, 0⟩).1, congrArg BilinProdAlg.snd (ha ⟨y, 0⟩).2⟩

/-- For a nondegenerate bilinear map $\varphi : V \times V \to W$, the annihilator of
`BilinProdAlg φ` is precisely $0 \oplus W$. -/
theorem annihilator_bilinProdAlg {φ : V →ₗ[F] V →ₗ[F] W} (hφ : IsNondegenerateBilinMap φ) :
    NonAssocAlgebra.annihilator F (BilinProdAlg φ) =
      LinearMap.range ((BilinProdAlg.equivProd φ).symm.toLinearMap.comp (LinearMap.inr F V W)) := by
  ext a; rw [mem_annihilator_bilinProdAlg_iff hφ, LinearMap.mem_range]
  exact ⟨fun ha ↦ ⟨a.snd, BilinProdAlg.ext ha.symm rfl⟩, fun ⟨_, hw⟩ ↦ by rw [← hw]; rfl⟩

/-- For a nondegenerate bilinear map $\varphi : V \times V \to W$ on a nontrivial space $V$, the
induced algebra `BilinProdAlg φ` is nilpotent of class two ($R^3 = 0$ and $R^2 \neq 0$). -/
theorem isNilpotentClassTwo_bilinProdAlg {φ : V →ₗ[F] V →ₗ[F] W}
    (hφ : IsNondegenerateBilinMap φ) [Nontrivial V] :
    IsNilpotentClassTwo (BilinProdAlg φ) where
  exists_mul_ne_zero := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hnot : ¬ ∀ y : V, φ x y = 0 ∧ φ y x = 0 := fun hall ↦ hx (hφ x hall)
    push Not at hnot; obtain ⟨y, hy⟩ := hnot
    by_cases hxy : φ x y = 0
    · exact ⟨⟨y, 0⟩, ⟨x, 0⟩, fun h0 ↦ hy hxy (congrArg BilinProdAlg.snd h0)⟩
    · exact ⟨⟨x, 0⟩, ⟨y, 0⟩, fun h0 ↦ hxy (congrArg BilinProdAlg.snd h0)⟩

end BilinProdAlgSection

section ComplementIso

variable {F R : Type*} [Field F] [NonUnitalNonAssocRing R] [Module F R]
  [IsScalarTower F R R] [SMulCommClass F R R] [IsNilpotentClassAtMostTwo R]

/-- Given a complement $V$ of $\mathrm{Ann}(R)$ in a nilpotent $F$-algebra $R$ of class at most
two, `BilinProdAlg (assocBilinMap V)` is isomorphic as an $F$-algebra to $R$. -/
noncomputable def bilinProdAlgEquivOfIsCompl {V : Submodule F R}
    (hV : IsCompl V (NonAssocAlgebra.annihilator F R)) :
    BilinProdAlg (assocBilinMap (F := F) V) ≃ₙₐ[F] R :=
  let e := (BilinProdAlg.equivProd _).trans (Submodule.prodEquivOfIsCompl V _ hV)
  { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply, right_inv := e.apply_symm_apply,
    map_add' := e.map_add, map_smul' := e.map_smul,
    map_mul' := fun a b ↦ by
      change (0 : R) + ((a.fst : R) * (b.fst : R)) =
        ((a.fst : R) + (a.snd : R)) * ((b.fst : R) + (b.snd : R))
      have ha2 : ∀ z : R, (a.snd : R) * z = 0 := fun z ↦ (a.snd.2 z).1
      have hb2 : ∀ z : R, z * (b.snd : R) = 0 := fun z ↦ (b.snd.2 z).2
      rw [add_mul, mul_add, mul_add, ha2, hb2, hb2, zero_add, add_zero, add_zero, add_zero] }

@[simp, grind =]
theorem bilinProdAlgEquivOfIsCompl_apply {V : Submodule F R}
    (hV : IsCompl V (NonAssocAlgebra.annihilator F R))
    (a : BilinProdAlg (assocBilinMap (F := F) V)) :
    bilinProdAlgEquivOfIsCompl hV a = (a.fst : R) + (a.snd : R) := rfl

end ComplementIso

/-! ### 2. Two-Sided Bi-Skew $F$-Braces and Nilpotent Algebras of Class Two -/

section BraceCorrespondence

/-- A **two-sided $F$-brace** satisfies both the left $F$-brace scalar law
$\delta(a \circ b) = a \circ (\delta b) + (\delta - 1)a$ and its right counterpart
$\delta(a \circ b) = (\delta a) \circ b + (\delta - 1)b$. -/
class IsTwoSidedFieldBrace (F B : Type*) [Field F] [LeftBrace B] [Module F B] : Prop extends
    IsFieldBrace F B where
  /-- Right scalar law $\delta(a \circ b) = (\delta a) \circ b + (\delta - 1)b$. -/
  smul_mul_right : ∀ (δ : F) (a b : B), δ • (a * b) = (δ • a) * b + (δ - 1) • b

@[simp, grind =]
theorem isTwoSidedFieldBrace_iff {F B : Type*} [Field F] [LeftBrace B] [Module F B] :
    IsTwoSidedFieldBrace F B ↔
      IsFieldBrace F B ∧ ∀ (δ : F) (a b : B), δ • (a * b) = (δ • a) * b + (δ - 1) • b :=
  ⟨fun h ↦ ⟨h.toIsFieldBrace, h.smul_mul_right⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsFieldBrace := h₁, smul_mul_right := h₂ }⟩

/-- Every left $F$-brace with commutative circle operation is automatically a two-sided
$F$-brace. -/
theorem isTwoSidedFieldBrace_of_mul_comm {F B : Type*} [Field F] [LeftBrace B] [Module F B]
    [IsFieldBrace F B] (hcomm : ∀ a b : B, a * b = b * a) :
    IsTwoSidedFieldBrace F B where
  smul_mul_right δ a b := by
    rw [hcomm a b, IsFieldBrace.smul_mul, hcomm b (δ • a)]

/-- Every left $\mathbb{F}_2$-brace is automatically a two-sided $\mathbb{F}_2$-brace. -/
instance instIsTwoSidedFieldBraceZMod2 {B : Type*} [LeftBrace B] [Module (ZMod 2) B]
    [IsFieldBrace (ZMod 2) B] : IsTwoSidedFieldBrace (ZMod 2) B where
  smul_mul_right δ a b := by
    fin_cases δ
    · change (0 : ZMod 2) • (a * b) = ((0 : ZMod 2) • a) * b + ((0 : ZMod 2) - 1) • b
      have h01 : (0 : ZMod 2) - 1 = -1 := by decide
      rw [zero_smul, zero_smul, LeftBrace.zero_mul, h01, neg_smul, one_smul, add_neg_cancel]
    · change (1 : ZMod 2) • (a * b) = ((1 : ZMod 2) • a) * b + ((1 : ZMod 2) - 1) • b
      rw [one_smul, one_smul, sub_self, zero_smul, add_zero]

/-- Type wrapper equipping a nilpotent ring $R$ of class at most two with the computable circle
operation $x \circ y = x + y + x \cdot y$ and inverse $-x + x \cdot x$ as a two-sided bi-skew
brace. -/
structure NilpotentCircleBrace (R : Type*) where
  /-- Wrap an element of $R$ into `NilpotentCircleBrace R`. -/
  ofRing ::
  /-- Extract the underlying element of $R$. -/
  toRing : R

namespace NilpotentCircleBrace

variable {F R : Type*}

/-- Extensionality for `NilpotentCircleBrace`. -/
@[ext]
theorem ext {x y : NilpotentCircleBrace R} (h : x.toRing = y.toRing) : x = y := by
  cases x; cases y; cases h; rfl

/-- Equivalence between `NilpotentCircleBrace R` and $R$. -/
def equiv (R : Type*) : NilpotentCircleBrace R ≃ R := ⟨toRing, ofRing, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `NilpotentCircleBrace.equiv`. -/
theorem equiv_def (R : Type*) : equiv R = ⟨toRing, ofRing, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (x : NilpotentCircleBrace R) : equiv R x = x.toRing := rfl

@[simp, grind =]
theorem equiv_symm_apply (x : R) : (equiv R).symm x = ofRing x := rfl

section NilpotentRingBase

variable [NonUnitalRing R]

/-- Additive commutative group structure on `NilpotentCircleBrace R` inherited from $R$. -/
instance instAddCommGroup : AddCommGroup (NilpotentCircleBrace R) where
  zero := ofRing 0; add x y := ofRing (x.toRing + y.toRing); neg x := ofRing (-x.toRing)
  sub x y := ofRing (x.toRing - y.toRing); nsmul n x := ofRing (n • x.toRing)
  zsmul n x := ofRing (n • x.toRing)
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _); zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := ext (add_comm _ _)

/-- Multiplicative group structure on `NilpotentCircleBrace R` given by
$x \circ y = x + y + x \cdot y$ with inverse $x^{-1} = -x + x \cdot x$. -/
instance instGroup [IsNilpotentClassAtMostTwo R] : Group (NilpotentCircleBrace R) where
  one := ofRing 0; mul x y := ofRing (circleMul x.toRing y.toRing)
  inv x := ofRing (-x.toRing + x.toRing * x.toRing)
  mul_assoc x y z := ext (circleMul_assoc x.toRing y.toRing z.toRing)
  one_mul x := ext (zero_circleMul x.toRing); mul_one x := ext (circleMul_zero x.toRing)
  inv_mul_cancel x := ext (by
    change circleMul (-x.toRing + x.toRing * x.toRing) x.toRing = 0
    simp only [circleMul_apply, add_mul, neg_mul, IsNilpotentClassAtMostTwo.mul_mul_eq_zero]
    abel)

@[simp, grind =] theorem toRing_zero : (0 : NilpotentCircleBrace R).toRing = 0 := rfl
@[grind =] theorem toRing_one [IsNilpotentClassAtMostTwo R] :
    (1 : NilpotentCircleBrace R).toRing = 0 := rfl
@[simp, grind =] theorem toRing_add (x y : NilpotentCircleBrace R) :
    (x + y).toRing = x.toRing + y.toRing := rfl
@[simp, grind =] theorem toRing_neg (x : NilpotentCircleBrace R) : (-x).toRing = -x.toRing := rfl
@[simp, grind =] theorem toRing_sub (x y : NilpotentCircleBrace R) :
    (x - y).toRing = x.toRing - y.toRing := rfl
@[simp, grind =] theorem toRing_mul [IsNilpotentClassAtMostTwo R] (x y : NilpotentCircleBrace R) :
    (x * y).toRing = x.toRing + y.toRing + x.toRing * y.toRing := rfl
@[simp, grind =] theorem toRing_inv [IsNilpotentClassAtMostTwo R] (x : NilpotentCircleBrace R) :
    x⁻¹.toRing = -x.toRing + x.toRing * x.toRing := rfl

/-- Every nilpotent ring of class at most two induces a left brace under the circle operation. -/
instance instLeftBrace [IsNilpotentClassAtMostTwo R] : LeftBrace (NilpotentCircleBrace R) where
  mul_add_add_self _ _ _ := ext (by simp only [toRing_add, toRing_mul, mul_add]; abel)

/-- Every nilpotent ring of class at most two induces a two-sided brace under the circle
operation. -/
instance instIsTwoSidedBrace [IsNilpotentClassAtMostTwo R] :
    IsTwoSidedBrace (NilpotentCircleBrace R) where
  add_mul_right _ _ _ := ext (by simp only [toRing_add, toRing_sub, toRing_mul, add_mul]; abel)

/-- Every nilpotent ring of class at most two induces a bi-skew brace under the circle operation:
$a + b \circ c = (a + b) \circ a^{-1} \circ (a + c)$. -/
instance instIsBiSkewBrace [IsNilpotentClassAtMostTwo R] :
    IsBiSkewBrace (NilpotentCircleBrace R) where
  add_mul a b c := ext (by
    simp only [toRing_add, toRing_mul, toRing_inv]
    have h1 : (a.toRing + b.toRing) + (-a.toRing + a.toRing * a.toRing) +
        (a.toRing + b.toRing) * (-a.toRing + a.toRing * a.toRing) =
        b.toRing - b.toRing * a.toRing := by
      simp only [add_mul, mul_add, mul_neg, IsNilpotentClassAtMostTwo.mul_mul_eq_zero']; abel
    rw [h1]; simp only [sub_mul, mul_add, IsNilpotentClassAtMostTwo.mul_mul_eq_zero]; abel)

end NilpotentRingBase

section NilpotentAlgebra

variable [Field F] [NonUnitalRing R] [Module F R]

/-- Vector space structure on `NilpotentCircleBrace R` inherited from `Module F R`. -/
instance instModule : Module F (NilpotentCircleBrace R) where
  smul δ x := ofRing (δ • x.toRing); one_smul x := ext (one_smul F x.toRing)
  mul_smul δ₁ δ₂ x := ext (smul_smul δ₁ δ₂ x.toRing).symm; smul_zero δ := ext (smul_zero δ)
  smul_add δ x y := ext (smul_add δ x.toRing y.toRing)
  add_smul δ₁ δ₂ x := ext (add_smul δ₁ δ₂ x.toRing); zero_smul x := ext (zero_smul F x.toRing)

@[simp, grind =]
theorem toRing_smul (δ : F) (x : NilpotentCircleBrace R) :
    (δ • x).toRing = δ • x.toRing := rfl

/-- A nilpotent $F$-algebra of class at most two induces a left $F$-brace under the circle
operation. -/
instance instIsFieldBrace [IsNilpotentClassAtMostTwo R] [SMulCommClass F R R] :
    IsFieldBrace F (NilpotentCircleBrace R) where
  smul_mul δ a b := ext (by
    change δ • (a.toRing + b.toRing + a.toRing * b.toRing) =
      a.toRing + δ • b.toRing + a.toRing * (δ • b.toRing) + (δ - 1) • a.toRing
    simp only [smul_add, mul_smul_comm, sub_smul, one_smul]; abel)

/-- A nilpotent $F$-algebra of class at most two induces a two-sided $F$-brace under the circle
operation. -/
instance instIsTwoSidedFieldBrace [IsNilpotentClassAtMostTwo R]
    [IsScalarTower F R R] [SMulCommClass F R R] :
    IsTwoSidedFieldBrace F (NilpotentCircleBrace R) where
  smul_mul_right δ a b := ext (by
    change δ • (a.toRing + b.toRing + a.toRing * b.toRing) =
      δ • a.toRing + b.toRing + (δ • a.toRing) * b.toRing + (δ - 1) • b.toRing
    simp only [smul_add, smul_mul_assoc, sub_smul, one_smul]; abel)

end NilpotentAlgebra

end NilpotentCircleBrace

namespace BraceRing

variable {F B : Type*}

section TwoSidedBrace

variable [LeftBrace B]

/-- In any two-sided bi-skew brace, the associated ring `BraceRing B` satisfies $R^3 = 0$
(nilpotency of class at most two), without any finite-dimensionality hypothesis. -/
instance instIsNilpotentClassAtMostTwo [IsTwoSidedBrace B] [IsBiSkewBrace B] :
    IsNilpotentClassAtMostTwo (BraceRing B) := by
  have htriple : ∀ y x z : BraceRing B, y * x * z = 0 := fun y x z ↦ by
    let u : BraceRing B := ofBrace x.toBrace⁻¹
    have hu_inv : u.toBrace⁻¹ = x.toBrace := inv_inv x.toBrace
    have hux : u * x = -u - x := ext (by
      rw [toBrace_mul, toBrace_sub, toBrace_neg]
      have hm : u.toBrace * x.toBrace = 0 := by
        change x.toBrace⁻¹ * x.toBrace = 0; rw [inv_mul_cancel, LeftBrace.one_eq_zero]
      rw [hm]; abel)
    have hxu : x * u = -u - x := ext (by
      rw [toBrace_mul, toBrace_sub, toBrace_neg]
      have hm : x.toBrace * u.toBrace = 0 := by
        change x.toBrace * x.toBrace⁻¹ = 0; rw [mul_inv_cancel, LeftBrace.one_eq_zero]
      rw [hm]; abel)
    have hbi' : u + (y + z + y * z) =
        ((u + y) + x + (u + y) * x) + (u + z) + ((u + y) + x + (u + y) * x) * (u + z) := by
      apply ext
      rw [toBrace_add, toBrace_add, toBrace_add, ← mul_toBrace_eq_add y z]
      have h2a : ((u + y) + x + (u + y) * x).toBrace =
          (u.toBrace + y.toBrace) * u.toBrace⁻¹ := by
        rw [toBrace_add, toBrace_add, ← mul_toBrace_eq_add (u + y) x, toBrace_add, hu_inv]
      rw [toBrace_add, toBrace_add, ← mul_toBrace_eq_add ((u + y) + x + (u + y) * x) (u + z),
        h2a, toBrace_add, IsBiSkewBrace.add_mul]
    have h_yxu : y * x * u = -y * u - y * x := by rw [mul_assoc, hxu, mul_sub, mul_neg, neg_mul]
    have hexp : ((u + y) + x + (u + y) * x) + (u + z) +
        ((u + y) + x + (u + y) * x) * (u + z) - (u + (y + z + y * z)) = y * x * z := by
      simp only [add_mul, mul_add, hux, hxu, neg_mul, sub_mul, h_yxu]; abel
    rw [← hexp, ← hbi', sub_self]
  exact ⟨fun x y z ↦ htriple x y z, fun x y z ↦ by rw [← mul_assoc]; exact htriple x y z⟩

end TwoSidedBrace

section FieldBrace

variable [Field F] [LeftBrace B] [IsTwoSidedBrace B] [Module F B]

/-- Vector space structure on `BraceRing B` inherited from `Module F B`. -/
instance instModule : Module F (BraceRing B) where
  smul δ x := ofBrace (δ • x.toBrace); one_smul x := ext (one_smul F x.toBrace)
  mul_smul δ₁ δ₂ x := ext (smul_smul δ₁ δ₂ x.toBrace).symm; smul_zero δ := ext (smul_zero δ)
  smul_add δ x y := ext (smul_add δ x.toBrace y.toBrace)
  add_smul δ₁ δ₂ x := ext (add_smul δ₁ δ₂ x.toBrace); zero_smul x := ext (zero_smul F x.toBrace)

@[simp, grind =]
theorem toBrace_smul (δ : F) (x : BraceRing B) : (δ • x).toBrace = δ • x.toBrace := rfl

/-- Canonical $F$-linear equivalence between `BraceRing B` and $B$. -/
def linearEquiv : BraceRing B ≃ₗ[F] B where
  toFun := toBrace
  invFun := ofBrace
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `BraceRing.linearEquiv`. -/
theorem linearEquiv_def (x : BraceRing B) : linearEquiv (F := F) x = x.toBrace := rfl

@[simp, grind =]
theorem linearEquiv_apply (x : BraceRing B) : linearEquiv (F := F) x = x.toBrace := rfl

@[simp, grind =]
theorem linearEquiv_symm_apply (x : B) : (linearEquiv (F := F)).symm x = ofBrace x := rfl

/-- Finite-dimensionality of `BraceRing B` over $F$ transferred from `Module.Finite F B`. -/
instance instModuleFinite [Module.Finite F B] : Module.Finite F (BraceRing B) :=
  Module.Finite.equiv (linearEquiv (F := F) (B := B)).symm

/-- Right $F$-linearity of multiplication in `BraceRing B` from `IsFieldBrace F B`. -/
instance instSMulCommClass [IsFieldBrace F B] : SMulCommClass F (BraceRing B) (BraceRing B) where
  smul_comm δ x y := ext (by
    change δ • (x.toBrace * y.toBrace - x.toBrace - y.toBrace) =
      x.toBrace * (δ • y.toBrace) - x.toBrace - δ • y.toBrace
    rw [smul_sub, smul_sub, IsFieldBrace.smul_mul, sub_smul, one_smul]; abel)

/-- Left $F$-linearity of multiplication in `BraceRing B` from `IsTwoSidedFieldBrace F B`. -/
instance instIsScalarTower [IsTwoSidedFieldBrace F B] :
    IsScalarTower F (BraceRing B) (BraceRing B) where
  smul_assoc δ x y := ext (by
    change (δ • x.toBrace) * y.toBrace - δ • x.toBrace - y.toBrace =
      δ • (x.toBrace * y.toBrace - x.toBrace - y.toBrace)
    rw [smul_sub, smul_sub, IsTwoSidedFieldBrace.smul_mul_right, sub_smul, one_smul]; abel)

end FieldBrace

end BraceRing

end BraceCorrespondence

/-! ### 3. Defining Matrices, Rank Criterion, and $\dim R^2$ -/

section DefiningMatrices

/-- The bilinear map $(x_1, x_2) \mapsto (x_1 B_0 x_2^t, \dots, x_1 B_{d-1} x_2^t)$ associated to
a sequence of $m \times m$ matrices $B : \mathrm{Fin}\, d \to M_m(F)$. -/
def matrixSeqBilin {F : Type*} [Field F] {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) F) :
    (Fin m → F) →ₗ[F] (Fin m → F) →ₗ[F] (Fin d → F) where
  toFun x₁ :=
    { toFun := fun x₂ k ↦ dotProduct x₁ (B k *ᵥ x₂)
      map_add' := fun x₂ x₃ ↦ funext fun k ↦ by
        simp only [Pi.add_apply, Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c x₂ ↦ funext fun k ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul] }
  map_add' x₁ x₂ := LinearMap.ext fun x₃ ↦ funext fun k ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      add_dotProduct]
  map_smul' c x₁ := LinearMap.ext fun x₂ ↦ funext fun k ↦ by
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Pi.smul_apply, smul_dotProduct]

/-- Definitional coordinate evaluation formula for `matrixSeqBilin`. -/
theorem matrixSeqBilin_def {F : Type*} [Field F] {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) F) (x₁ x₂ : Fin m → F) (k : Fin d) :
    matrixSeqBilin B x₁ x₂ k = dotProduct x₁ (B k *ᵥ x₂) :=
  rfl

@[simp, grind =]
theorem matrixSeqBilin_apply {F : Type*} [Field F] {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) F) (x₁ x₂ : Fin m → F) (k : Fin d) :
    matrixSeqBilin B x₁ x₂ k = dotProduct x₁ (B k *ᵥ x₂) :=
  rfl

/-- The nilpotent $F$-algebra of class at most two on $F^m \oplus F^d$ determined by a sequence
of defining matrices $B : \mathrm{Fin}\, d \to M_m(F)$. -/
abbrev MatrixSeqAlg {F : Type*} [Field F] {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) F) : Type _ :=
  BilinProdAlg (matrixSeqBilin B)

/-- The $m \times (d \cdot m)$ horizontal concatenation matrix $[B_0 \dots B_{d-1}]$. -/
def horizConcat {F : Type*} {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F) :
    Matrix (Fin m) (Fin d × Fin m) F :=
  fun i kj ↦ B kj.1 i kj.2

/-- Definitional entry formula for `horizConcat`. -/
theorem horizConcat_def {F : Type*} {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F)
    (i : Fin m) (kj : Fin d × Fin m) :
    horizConcat B i kj = B kj.1 i kj.2 :=
  rfl

@[simp, grind =]
theorem horizConcat_apply {F : Type*} {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F)
    (i : Fin m) (k : Fin d) (j : Fin m) :
    horizConcat B i (k, j) = B k i j :=
  rfl

/-- The $m \times (2 d m)$ horizontal concatenation matrix
$[B_0 \dots B_{d-1}\ B_0^t \dots B_{d-1}^t]$ capturing both left and right radicals. -/
def bothConcat {F : Type*} {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F) :
    Matrix (Fin m) ((Fin d × Fin m) ⊕ (Fin d × Fin m)) F :=
  fun i c ↦ match c with
    | Sum.inl (k, j) => B k i j
    | Sum.inr (k, j) => (B k)ᵀ i j

@[simp, grind =]
theorem bothConcat_apply_inl {F : Type*} {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F)
    (i : Fin m) (k : Fin d) (j : Fin m) :
    bothConcat B i (Sum.inl (k, j)) = B k i j :=
  rfl

@[simp, grind =]
theorem bothConcat_apply_inr {F : Type*} {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F)
    (i : Fin m) (k : Fin d) (j : Fin m) :
    bothConcat B i (Sum.inr (k, j)) = B k j i :=
  rfl

private lemma vecMul_horizConcat_eq_zero_iff {F : Type*} [Field F] {m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) F} {x : Fin m → F} :
    x ᵥ* horizConcat B = 0 ↔ ∀ y : Fin m → F, matrixSeqBilin B x y = 0 := by
  refine ⟨fun hx y ↦ funext fun k ↦ ?_, fun hx ↦ funext fun ⟨k, j⟩ ↦ ?_⟩
  · have hx' : x ᵥ* B k = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, horizConcat_apply] using congrFun hx (k, j)
    change dotProduct x (B k *ᵥ y) = 0
    rw [Matrix.dotProduct_mulVec, hx', zero_dotProduct]
  · simpa [Matrix.vecMul, dotProduct, Matrix.mulVec_single, horizConcat_apply] using
      congrFun (hx (Pi.single j 1)) k

private lemma vecMul_bothConcat_eq_zero_iff {F : Type*} [Field F] {m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) F} {x : Fin m → F} :
    x ᵥ* bothConcat B = 0 ↔
      ∀ y : Fin m → F, matrixSeqBilin B x y = 0 ∧ matrixSeqBilin B y x = 0 := by
  refine ⟨fun hx y ↦ ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩, fun hx ↦ funext fun c ↦ ?_⟩
  · have hx' : x ᵥ* B k = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, bothConcat_apply_inl] using congrFun hx (Sum.inl (k, j))
    change dotProduct x (B k *ᵥ y) = 0; rw [Matrix.dotProduct_mulVec, hx', zero_dotProduct]
  · have hx' : B k *ᵥ x = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, bothConcat_apply_inr, mul_comm] using
        congrFun hx (Sum.inr (k, j))
    change dotProduct y (B k *ᵥ x) = 0; rw [hx', dotProduct_zero]
  · rcases c with ⟨k, j⟩ | ⟨k, j⟩
    · simpa [Matrix.vecMul, dotProduct, Matrix.mulVec_single, bothConcat_apply_inl] using
        congrFun (hx (Pi.single j 1)).1 k
    · simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, bothConcat_apply_inr,
        mul_comm] using congrFun (hx (Pi.single j 1)).2 k

private lemma rank_eq_card_iff_vecMul_eq_zero_imp {F : Type*} [Field F] {m n : Type*}
    [Fintype m] [Fintype n] (M : Matrix m n F) :
    M.rank = Fintype.card m ↔ ∀ x : m → F, x ᵥ* M = 0 → x = 0 := by
  classical
  have hrange : LinearMap.range Mᵀ.mulVecLin = LinearMap.range (Matrix.vecMulLinear M) := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.vecMulLinear_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by rwa [Matrix.mulVec_transpose] at hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, by rwa [← Matrix.mulVec_transpose] at hx⟩⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear M)
  rw [← hrange, ← Matrix.rank, Matrix.rank_transpose, Module.finrank_pi] at hrk
  have hker : LinearMap.ker (Matrix.vecMulLinear M) = ⊥ ↔ ∀ x : m → F, x ᵥ* M = 0 → x = 0 := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]; rfl
  rw [← hker, ← Submodule.finrank_eq_zero (R := F)]; omega

/-- Exact rank criterion for two-sided nondegeneracy: `matrixSeqBilin B` is nondegenerate if
and only if `[B_0 ... B_{d-1} B_0ᵀ ... B_{d-1}ᵀ]` has rank `m`. -/
theorem isNondegenerateBilinMap_matrixSeqBilin_iff_rank_bothConcat {F : Type*} [Field F]
    {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F) :
    IsNondegenerateBilinMap (matrixSeqBilin B) ↔ (bothConcat B).rank = m := by
  have hr := rank_eq_card_iff_vecMul_eq_zero_imp (bothConcat B); rw [Fintype.card_fin] at hr
  rw [isNondegenerateBilinMap_iff, hr]; simp only [vecMul_bothConcat_eq_zero_iff]

/-- When every matrix $B_k$ is symmetric or skew-symmetric, `matrixSeqBilin B` is nondegenerate
if and only if the horizontal concatenation `[B_0 ... B_{d-1}]` has rank `m`. -/
theorem isNondegenerateBilinMap_matrixSeqBilin_iff_rank_horizConcat {F : Type*} [Field F]
    {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F)
    (hrefl : ∀ k : Fin d, (B k)ᵀ = B k ∨ (B k)ᵀ = -B k) :
    IsNondegenerateBilinMap (matrixSeqBilin B) ↔ (horizConcat B).rank = m := by
  have hr := rank_eq_card_iff_vecMul_eq_zero_imp (horizConcat B); rw [Fintype.card_fin] at hr
  rw [isNondegenerateBilinMap_iff, hr]; simp only [vecMul_horizConcat_eq_zero_iff]
  refine ⟨fun h x hx ↦ h x fun y ↦ ⟨hx y, funext fun k ↦ ?_⟩, fun h x hx ↦ h x fun y ↦ (hx y).1⟩
  have hxy := congrFun (hx y) k; simp only [matrixSeqBilin_apply, Pi.zero_apply] at hxy ⊢
  rcases hrefl k with hk | hk
  · have hc : dotProduct y (B k *ᵥ x) = dotProduct x (B k *ᵥ y) := by
      rw [dotProduct_comm y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hk]
    rw [hc, hxy]
  · have hc : dotProduct y (B k *ᵥ x) = -dotProduct x (B k *ᵥ y) := by
      rw [dotProduct_comm y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hk,
        Matrix.neg_mulVec, neg_dotProduct, neg_neg]
    rw [hc, hxy, neg_zero]

/-- Counterexample matrix `[[0, 1], [0, 0]]` over `ZMod 2`: its induced bilinear map is two-sided
nondegenerate while `horizConcat` has rank `1 < 2`. -/
def nonSymmNondegB : Fin 1 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

@[simp, grind =]
theorem nonSymmNondegB_apply (k : Fin 1) (i j : Fin 2) :
    nonSymmNondegB k i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- `matrixSeqBilin nonSymmNondegB` is two-sided nondegenerate. -/
theorem isNondegenerateBilinMap_nonSymmNondegB :
    IsNondegenerateBilinMap (matrixSeqBilin nonSymmNondegB) := by
  intro x hx
  have hx0 : x 0 = 0 := by
    simpa [matrixSeqBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      nonSymmNondegB_apply] using congrFun (hx ![0, 1]).1 0
  have hx1 : x 1 = 0 := by
    simpa [matrixSeqBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      nonSymmNondegB_apply] using congrFun (hx ![1, 0]).2 0
  ext i; fin_cases i <;> assumption

/-- Yet `horizConcat nonSymmNondegB` has rank `1 ≠ 2`. -/
theorem rank_horizConcat_nonSymmNondegB : (horizConcat nonSymmNondegB).rank = 1 := by
  have hrow1 : (horizConcat nonSymmNondegB).row 1 = 0 := by
    ext ⟨k, j⟩; simp [Matrix.row, horizConcat_apply, nonSymmNondegB_apply]
  have hle1 : (horizConcat nonSymmNondegB).rank ≤ 1 :=
    Matrix.rank_le_card_of_support_subset _ {0} fun i hi ↦ by
      fin_cases i
      · exact Finset.mem_singleton_self 0
      · exact absurd hrow1 hi
  have hpos : 0 < (horizConcat nonSymmNondegB).rank := by
    by_contra h0
    have hrank0 : (horizConcat nonSymmNondegB).rank = 0 := by omega
    rw [Matrix.rank_eq_finrank_span_row, Submodule.finrank_eq_zero,
      Submodule.span_eq_bot] at hrank0
    have h01 := congrFun (hrank0 _ ⟨0, rfl⟩) (0, 1)
    simp [Matrix.row, horizConcat_apply, nonSymmNondegB_apply] at h01
  omega

/-- For any defining matrices $B : \mathrm{Fin}\, d \to M_m(F)$, the dimension of $R^2$ in
`MatrixSeqAlg B` equals $\dim_F \langle B_0, \dots, B_{d-1} \rangle$. -/
theorem finrank_squareSubmodule_matrixSeqAlg {F : Type*} [Field F] {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) F) :
    Module.finrank F (NonAssocAlgebra.squareSubmodule F (MatrixSeqAlg B)) =
      Module.finrank F (Submodule.span F (Set.range B)) := by
  let coeffMap : (Fin m × Fin m) → (Fin d → F) := fun ij k ↦ B k ij.1 ij.2
  let inrMap : (Fin d → F) →ₗ[F] MatrixSeqAlg B :=
    (BilinProdAlg.equivProd (matrixSeqBilin B)).symm.toLinearMap.comp
      (LinearMap.inr F (Fin m → F) (Fin d → F))
  have hinr_inj : Function.Injective inrMap := fun _ _ h ↦ by
    simpa [inrMap] using congrArg BilinProdAlg.snd h
  have hsq_eq : NonAssocAlgebra.squareSubmodule F (MatrixSeqAlg B) =
      (Submodule.span F (Set.range coeffMap)).map inrMap := by
    refine le_antisymm ?_ ?_
    · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
      intro a _ b _
      refine Submodule.mem_map.mpr ⟨matrixSeqBilin B a.fst b.fst, ?_, BilinProdAlg.ext rfl rfl⟩
      have hexp : matrixSeqBilin B a.fst b.fst =
          ∑ i : Fin m, ∑ j : Fin m, (a.fst i * b.fst j) • coeffMap (i, j) := by
        ext k; change dotProduct a.fst (B k *ᵥ b.fst) = _
        simp only [dotProduct, Matrix.mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          coeffMap]
        simp_rw [Finset.mul_sum, mul_assoc]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          congrArg (a.fst i * ·) (mul_comm _ _)
      rw [hexp]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
      have hmul : (⟨Pi.single i 1, 0⟩ : MatrixSeqAlg B) * ⟨Pi.single j 1, 0⟩ =
          ⟨0, coeffMap (i, j)⟩ := BilinProdAlg.ext rfl (funext fun k ↦ by
        simp [BilinProdAlg.snd_mul, matrixSeqBilin_apply, Matrix.mulVec_single, coeffMap])
      change (⟨0, coeffMap (i, j)⟩ : MatrixSeqAlg B) ∈
        NonAssocAlgebra.squareSubmodule F (MatrixSeqAlg B)
      rw [← hmul]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
  have hfin1 : Module.finrank F (NonAssocAlgebra.squareSubmodule F (MatrixSeqAlg B)) =
      Module.finrank F (Submodule.span F (Set.range coeffMap)) := by
    rw [hsq_eq]; exact (Submodule.equivMapOfInjective inrMap hinr_inj _).finrank_eq.symm
  let M : Matrix (Fin m × Fin m) (Fin d) F := fun ij k ↦ B k ij.1 ij.2
  let matEquiv : Matrix (Fin m) (Fin m) F ≃ₗ[F] (Fin m × Fin m → F) :=
    { toFun := fun A ij ↦ A ij.1 ij.2, invFun := fun v i j ↦ v (i, j),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hM_col : (Submodule.span F (Set.range B)).map matEquiv.toLinearMap =
      Submodule.span F (Set.range M.col) := by
    rw [Submodule.map_span]; congr 1; ext v
    simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨B k, ⟨k, rfl⟩, h⟩⟩
  rw [hfin1, show Submodule.span F (Set.range coeffMap) = Submodule.span F (Set.range M.row)
      from rfl, ← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
    ← hM_col, LinearEquiv.finrank_map_eq]

end DefiningMatrices

end Papers.arxiv_2404_09315
