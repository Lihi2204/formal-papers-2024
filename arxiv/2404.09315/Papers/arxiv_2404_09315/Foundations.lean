module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import PaperLib.Algebra.LeftBrace.Basic
public import PaperLib.Algebra.YangBaxter.SkewBrace

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Foundations for Binary Bi-Braces and Alternative Differential Cryptanalysis

This module formalizes the cryptographic preliminaries on substitution-permutation networks (SPNs)
and differential propagation together with the core algebraic definitions of bi-skew braces,
right and two-sided braces, $F$-braces, radical rings, nilpotent rings/algebras of class at most
two (and class two), and the three binary families of cryptographic structures over an
$\mathbb{F}_2$-vector space $(R, +)$: binary bi-braces (`BinaryBiBraceStr`), binary alternating
algebras (`BinaryAltAlgStr`), and dual-normalized elementary abelian regular subgroups of
$\mathrm{AGL}(R)$ (`DualNormEARS`).

## Main declarations

- **Translation, linear, and affine groups**: `addTranslation`, `addTranslationGroup`,
  `IsRegularSubgroup`, `IsElementaryAbelianTwo`, `addTranslationGroup_isRegular`,
  `addTranslationGroup_isElementaryAbelianTwo`, `aglSubgroup`, `mem_aglSubgroup_iff`,
  `glSubgroup`, `mem_glSubgroup_iff`, `addTranslationGroup_le_aglSubgroup`,
  `aglSubgroup_le_normalizer_addTranslationGroup`.
- **SPN block ciphers and classical differential propagation**: `parallelPerm`, `spnRound`,
  `spnEncrypt`, `diffProb`, `linear_diff_eq_iff`, `diffProb_linear`, `keyAdd_diff_eq`.
- **Braces, radical rings, and nilpotent rings of class two**: `IsBiSkewBrace`, `IsRightBrace`,
  `IsTwoSidedBrace`, `isTwoSidedBrace_of_mul_comm`, `IsFieldBrace`, `circleMul`, `IsRadicalRing`,
  `circleInv`, `IsNilpotentClassAtMostTwo`, `IsNilpotentClassAtMostTwo.toNonUnitalRing`,
  `IsNilpotentClassAtMostTwo.toIsRadicalRing`, `IsNilpotentClassTwo`.
- **Binary cryptographic families**: `BinaryBiBraceStr` (with `circ_comm`, `zero_circ`,
  `circ_zero`, `circ_add_left`, `smul_add_dual`, `mul`, `key_add_diff_circ`, `socle`,
  `lambdaMap`, `tauPerm`, `toDualNormEARS`), `BinaryAltAlgStr` (with `mul_comm`, `zero_mul`,
  `mul_zero`, `WithAlg`, `annihilatorSubmodule`, `squareSubmodule`,
  `squareSubmodule_le_annihilatorSubmodule`, `toBinaryBiBraceStr`), and `DualNormEARS` (with `tau`,
  `tau_mem`, `tau_zero_apply`, `tau_eq_of_mem_of_apply_zero`).
- **Concrete non-vacuity witness on $\mathbb{F}_2^3$**: `heisenbergF2Alg`,
  `heisenbergF2Alg_annihilatorSubmodule`, `heisenbergF2Alg_squareSubmodule`,
  `heisenbergF2Alg_annihilator_eq_square`, `heisenbergF2Brace`, `heisenbergF2EARS`, showing that
  `BinaryAltAlgStr`, `BinaryBiBraceStr`, `DualNormEARS`, `IsNilpotentClassTwo`, and
  `IsRadicalRing` are all inhabited by nontrivial structures.

## Source correspondence

- `arXiv:2404.09315v1`, `AutBiMinimalU.tex`:
  - `def:cipher`, `eq:diffdiff`, `eq:keydiff`: `addTranslation`, `addTranslationGroup`,
    `parallelPerm`, `spnRound`, `spnEncrypt`, `diffProb`, `linear_diff_eq_iff`, `diffProb_linear`,
    `keyAdd_diff_eq`.
  - `sec:crittoreq`, `eq:keydiffcirc`, `eq:infoprod`, `eq:Uone`, `eq:triple`, `eq:nox`:
    `IsRegularSubgroup`, `IsElementaryAbelianTwo`, `aglSubgroup`, `glSubgroup`,
    `BinaryBiBraceStr.mul`, `BinaryBiBraceStr.key_add_diff_circ`.
  - `sec:braces`, `sbdistr`, `def:fbra`, `fbrace`: `IsBiSkewBrace`, `IsRightBrace`,
    `IsTwoSidedBrace`, `isTwoSidedBrace_of_mul_comm`, `IsFieldBrace`, `circleMul`,
    `IsRadicalRing`, `IsNilpotentClassAtMostTwo`, `IsNilpotentClassTwo`.
  - `def:families`, `eq:comm-circ`, `eq:alter`: `BinaryBiBraceStr`, `BinaryAltAlgStr`,
    `DualNormEARS`, `BinaryBiBraceStr.smul_add_dual`, `BinaryBiBraceStr.socle`,
    `BinaryBiBraceStr.lambdaMap`, `BinaryAltAlgStr.annihilatorSubmodule`,
    `BinaryAltAlgStr.squareSubmodule`, `BinaryAltAlgStr.squareSubmodule_le_annihilatorSubmodule`.
  - `ex:ann`: `heisenbergF2Alg`, `instIsNilpotentClassTwoHeisenbergF2`,
    `heisenbergF2Alg_annihilatorSubmodule`, `heisenbergF2Alg_squareSubmodule`,
    `heisenbergF2Alg_annihilator_eq_square`, `heisenbergF2Brace`, `heisenbergF2EARS`.
-/

@[expose] public section

namespace Papers.arxiv_2404_09315

/-! ### 1. Characteristic-two vector space helper lemmas -/

private lemma add_self_eq_zero {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (x : R) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    change (0 : ZMod 2) • x = 0; exact zero_smul (ZMod 2) x
  simpa [add_smul, one_smul] using h

private lemma neg_eq_self {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (x : R) : -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_eq_zero x)

/-! ### 2. Translation groups, regularity, and affine general linear groups -/

section PermSubgroups

/-- The right-translation permutation $\sigma_y : x \mapsto x + y$ on an additive group $R$. -/
def addTranslation {R : Type*} [AddGroup R] (y : R) : Equiv.Perm R := Equiv.addRight y

/-- Definitional equality for `addTranslation`. -/
theorem addTranslation_def {R : Type*} [AddGroup R] (y : R) :
    addTranslation y = Equiv.addRight y := rfl

@[simp, grind =] theorem addTranslation_apply {R : Type*} [AddGroup R] (y x : R) :
    addTranslation y x = x + y := rfl
@[simp, grind =] theorem addTranslation_symm_apply {R : Type*} [AddGroup R] (y x : R) :
    (addTranslation y).symm x = x - y := by simp [addTranslation, sub_eq_add_neg]
@[simp, grind =] theorem addTranslation_zero {R : Type*} [AddGroup R] :
    addTranslation (0 : R) = 1 := by ext x; simp [addTranslation_apply]
@[simp, grind =] theorem addTranslation_mul {R : Type*} [AddCommGroup R] (y z : R) :
    addTranslation y * addTranslation z = addTranslation (y + z) := by
  ext x; simp [Equiv.Perm.mul_apply, add_assoc, add_comm y z]
@[simp, grind =] theorem addTranslation_inv {R : Type*} [AddGroup R] (y : R) :
    (addTranslation y)⁻¹ = addTranslation (-y) := by
  ext x; simp [Equiv.Perm.inv_def, sub_eq_add_neg]

/-- The additive translation subgroup $T_+(R) = \{\sigma_y \mid y \in R\} \le \mathrm{Sym}(R)$
of an additive group $R$. -/
def addTranslationGroup (R : Type*) [AddGroup R] : Subgroup (Equiv.Perm R) where
  carrier := {σ | ∃ y : R, σ = addTranslation y}
  one_mem' := ⟨0, addTranslation_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨z + y, by ext x; simp [Equiv.Perm.mul_apply, add_assoc]⟩
  inv_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, addTranslation_inv y⟩

theorem addTranslationGroup_def (R : Type*) [AddGroup R] :
    (addTranslationGroup R : Set (Equiv.Perm R)) = {σ | ∃ y : R, σ = addTranslation y} := rfl
@[simp, grind =] theorem mem_addTranslationGroup_iff {R : Type*} [AddGroup R] {σ : Equiv.Perm R} :
    σ ∈ addTranslationGroup R ↔ ∃ y : R, σ = addTranslation y := Iff.rfl
/-- Every additive translation `addTranslation y` belongs to `addTranslationGroup R`. -/
theorem addTranslation_mem_addTranslationGroup {R : Type*} [AddGroup R] (y : R) :
    addTranslation y ∈ addTranslationGroup R := ⟨y, rfl⟩

/-- A subgroup $G \le \mathrm{Sym}(X)$ is **regular** (sharply transitive) if for all $x, y \in X$
there is a unique $g \in G$ satisfying $g(x) = y$. -/
def IsRegularSubgroup {X : Type*} (G : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ x y : X, ∃! g : G, g.1 x = y

theorem isRegularSubgroup_def {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    IsRegularSubgroup G = (∀ x y : X, ∃! g : G, g.1 x = y) := rfl
@[simp, grind =] theorem isRegularSubgroup_iff {X : Type*} {G : Subgroup (Equiv.Perm X)} :
    IsRegularSubgroup G ↔ ∀ x y : X, ∃! g : G, g.1 x = y := Iff.rfl

/-- A subgroup $G \le \mathrm{Sym}(X)$ is **elementary abelian of exponent dividing $2$** if it is
abelian and every element $g \in G$ satisfies $g^2 = 1$. -/
def IsElementaryAbelianTwo {X : Type*} (G : Subgroup (Equiv.Perm X)) : Prop :=
  (∀ g h : G, g * h = h * g) ∧ (∀ g : G, g * g = 1)

theorem isElementaryAbelianTwo_def {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    IsElementaryAbelianTwo G = ((∀ g h : G, g * h = h * g) ∧ (∀ g : G, g * g = 1)) := rfl
@[simp, grind =] theorem isElementaryAbelianTwo_iff {X : Type*} {G : Subgroup (Equiv.Perm X)} :
    IsElementaryAbelianTwo G ↔ (∀ g h : G, g * h = h * g) ∧ (∀ g : G, g * g = 1) := Iff.rfl

/-- The additive translation subgroup $T_+(R)$ is a regular subgroup of $\mathrm{Sym}(R)$ for any
additive group $R$. -/
theorem addTranslationGroup_isRegular (R : Type*) [AddGroup R] :
    IsRegularSubgroup (addTranslationGroup R) := by
  intro x y
  refine ⟨⟨addTranslation (-x + y), addTranslation_mem_addTranslationGroup (-x + y)⟩,
    by simp [addTranslation_apply], ?_⟩
  rintro ⟨σ, ⟨z, rfl⟩⟩ hz; apply Subtype.ext
  have hz_eq : z = -x + y := eq_neg_add_of_add_eq hz
  rw [hz_eq]

/-- Over an $\mathbb{F}_2$-vector space $(R, +)$, the additive translation subgroup $T_+(R)$ is
elementary abelian of exponent dividing $2$. -/
theorem addTranslationGroup_isElementaryAbelianTwo (R : Type*)
    [AddCommGroup R] [Module (ZMod 2) R] : IsElementaryAbelianTwo (addTranslationGroup R) := by
  constructor
  · rintro ⟨_, ⟨y, rfl⟩⟩ ⟨_, ⟨z, rfl⟩⟩; apply Subtype.ext
    change addTranslation y * addTranslation z = addTranslation z * addTranslation y
    rw [addTranslation_mul, addTranslation_mul, add_comm]
  · rintro ⟨_, ⟨y, rfl⟩⟩; apply Subtype.ext
    change addTranslation y * addTranslation y = 1
    rw [addTranslation_mul, add_self_eq_zero, addTranslation_zero]

section AffineGroup

variable (F R : Type*) [Field F] [AddCommGroup R] [Module F R]

/-- The affine general linear group $\mathrm{AGL}(R)$ as the subgroup of $\mathrm{Sym}(R)$
consisting of all permutations of the form $x \mapsto L(x) + b$ with $L \in \mathrm{GL}_F(R)$ and
$b \in R$. -/
def aglSubgroup : Subgroup (Equiv.Perm R) where
  carrier := {f | ∃ (L : R ≃ₗ[F] R) (b : R), ∀ x : R, f x = L x + b}
  one_mem' := ⟨LinearEquiv.refl F R, 0, fun x ↦ by simp⟩
  mul_mem' := by
    rintro f g ⟨L₁, b₁, hf⟩ ⟨L₂, b₂, hg⟩
    exact ⟨L₂.trans L₁, L₁ b₂ + b₁,
      fun x ↦ by simp [Equiv.Perm.mul_apply, hf, hg, map_add, add_assoc]⟩
  inv_mem' := by
    rintro f ⟨L, b, hf⟩; refine ⟨L.symm, -L.symm b, fun x ↦ ?_⟩
    have hfx : f (L.symm x + -L.symm b) = x := by
      rw [hf, map_add, map_neg, L.apply_symm_apply, L.apply_symm_apply, neg_add_cancel_right]
    exact f.injective (by simpa [Equiv.Perm.inv_def] using hfx.symm)

theorem aglSubgroup_def : (aglSubgroup F R : Set (Equiv.Perm R)) =
    {f | ∃ (L : R ≃ₗ[F] R) (b : R), ∀ x : R, f x = L x + b} := rfl

variable {F R} in
@[simp, grind =]
theorem mem_aglSubgroup_iff {f : Equiv.Perm R} :
    f ∈ aglSubgroup F R ↔ ∃ (L : R ≃ₗ[F] R) (b : R), ∀ x : R, f x = L x + b := Iff.rfl

variable {F R} in
/-- Characterization of `aglSubgroup` as the exact image of `AffineEquiv F R R` via
`AffineEquiv.toEquiv`. -/
theorem mem_aglSubgroup_iff_exists_affineEquiv {f : Equiv.Perm R} :
    f ∈ aglSubgroup F R ↔ ∃ e : R ≃ᵃ[F] R, e.toEquiv = f := by
  constructor
  · rintro ⟨L, b, hf⟩
    exact ⟨L.toAffineEquiv.trans (AffineEquiv.vaddConst F b), by ext x; simp [hf, add_comm]⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.linear, e 0, fun x ↦ by simpa [vadd_eq_add, add_comm] using e.map_vadd 0 x⟩

/-- The general linear group $\mathrm{GL}_F(R)$ as the subgroup of $\mathrm{Sym}(R)$ consisting of
all $F$-linear automorphisms of $R$. -/
def glSubgroup : Subgroup (Equiv.Perm R) where
  carrier := {f | ∃ L : R ≃ₗ[F] R, ∀ x : R, f x = L x}
  one_mem' := ⟨LinearEquiv.refl F R, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨L₁, hf⟩ ⟨L₂, hg⟩
    exact ⟨L₂.trans L₁, fun x ↦ by simp [Equiv.Perm.mul_apply, hf, hg]⟩
  inv_mem' := by
    rintro f ⟨L, hf⟩
    refine ⟨L.symm, fun x ↦ ?_⟩
    have hfx : f (L.symm x) = x := by rw [hf, L.apply_symm_apply]
    exact f.injective (by simpa [Equiv.Perm.inv_def] using hfx.symm)

theorem glSubgroup_def :
    (glSubgroup F R : Set (Equiv.Perm R)) = {f | ∃ L : R ≃ₗ[F] R, ∀ x : R, f x = L x} := rfl
variable {F R} in
@[simp, grind =] theorem mem_glSubgroup_iff {f : Equiv.Perm R} :
    f ∈ glSubgroup F R ↔ ∃ L : R ≃ₗ[F] R, ∀ x : R, f x = L x := Iff.rfl

variable {F R} in
/-- A permutation belongs to $\mathrm{GL}_F(R)$ if and only if it belongs to $\mathrm{AGL}(R)$ and
fixes $0$. -/
theorem mem_glSubgroup_iff_mem_aglSubgroup_and_apply_zero {f : Equiv.Perm R} :
    f ∈ glSubgroup F R ↔ f ∈ aglSubgroup F R ∧ f 0 = 0 := by
  constructor
  · rintro ⟨L, hf⟩; exact ⟨⟨L, 0, fun x ↦ by simp [hf]⟩, by simp [hf]⟩
  · rintro ⟨⟨L, b, hf⟩, h0⟩
    have hb : b = 0 := by simpa [hf] using h0
    subst hb; exact ⟨L, fun x ↦ by simp [hf]⟩

/-- The additive translation subgroup $T_+(R)$ is contained in $\mathrm{AGL}(R)$. -/
theorem addTranslationGroup_le_aglSubgroup : addTranslationGroup R ≤ aglSubgroup F R := by
  rintro _ ⟨y, rfl⟩; exact ⟨LinearEquiv.refl F R, y, fun _ ↦ rfl⟩

/-- The affine general linear group $\mathrm{AGL}(R)$ normalizes the additive translation subgroup
$T_+(R)$. -/
theorem aglSubgroup_le_normalizer_addTranslationGroup :
    aglSubgroup F R ≤ Subgroup.normalizer (addTranslationGroup R) := by
  rintro f ⟨L, b, hf⟩
  have hinv : ∀ u : R, f⁻¹ u = L.symm (u - b) := by
    intro u; apply f.injective
    have h1 : f (f⁻¹ u) = u := f.apply_symm_apply u
    rw [h1, hf, L.apply_symm_apply, sub_add_cancel]
  rw [Subgroup.mem_normalizer_iff]; intro σ; constructor
  · rintro ⟨y, rfl⟩; refine ⟨L y, ?_⟩; ext x
    calc (f * addTranslation y * f⁻¹) x = f (f⁻¹ x + y) := rfl
      _ = L (L.symm (x - b) + y) + b := by rw [hf, hinv]
      _ = x + L y := by rw [map_add, L.apply_symm_apply]; abel
  · rintro ⟨z, hz⟩; refine ⟨L.symm z, ?_⟩
    have h_eq : σ = f⁻¹ * addTranslation z * f := by
      calc σ = f⁻¹ * (f * σ * f⁻¹) * f := by group
        _ = f⁻¹ * addTranslation z * f := by rw [hz]
    rw [h_eq]; ext x
    calc (f⁻¹ * addTranslation z * f) x = f⁻¹ (f x + z) := rfl
      _ = L.symm (L x + b + z - b) := by rw [hinv, hf]
      _ = x + L.symm z := by
        have hsub : L x + b + z - b = L x + z := by abel
        rw [hsub, map_add, L.symm_apply_apply]

end AffineGroup
end PermSubgroups

/-! ### 3. SPN block ciphers and classical differential propagation -/
section SPN

/-- The parallel confusion layer $\gamma \in \mathrm{Sym}(R^h)$ applying an s-box
$\gamma' \in \mathrm{Sym}(R)$ independently to each of the $h$ bricks. -/
def parallelPerm {R : Type*} (h : ℕ) (γ' : Equiv.Perm R) : Equiv.Perm (Fin h → R) where
  toFun x i := γ' (x i)
  invFun x i := γ'.symm (x i)
  left_inv x := funext fun i ↦ γ'.symm_apply_apply (x i)
  right_inv x := funext fun i ↦ γ'.apply_symm_apply (x i)

theorem parallelPerm_def {R : Type*} (h : ℕ) (γ' : Equiv.Perm R) (x : Fin h → R) :
    parallelPerm h γ' x = fun i ↦ γ' (x i) := rfl
@[simp, grind =] theorem parallelPerm_apply {R : Type*} (h : ℕ) (γ' : Equiv.Perm R)
    (x : Fin h → R) (i : Fin h) : parallelPerm h γ' x i = γ' (x i) := rfl
@[simp, grind =] theorem parallelPerm_symm_apply {R : Type*} (h : ℕ) (γ' : Equiv.Perm R)
    (x : Fin h → R) (i : Fin h) : (parallelPerm h γ').symm x i = γ'.symm (x i) := rfl

/-- One round $E_{k,i} = \gamma \mu \sigma_k$ of a substitution-permutation network on
$M = R^h$, applying `parallelPerm h γ'`, then the $\mathbb{F}_2$-linear diffusion layer $\mu$,
and finally key addition by $k$. -/
def spnRound {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] {h : ℕ}
    (γ' : Equiv.Perm R) (μ : (Fin h → R) ≃ₗ[ZMod 2] (Fin h → R)) (k : Fin h → R) :
    Equiv.Perm (Fin h → R) :=
  (parallelPerm h γ').trans (μ.toEquiv.trans (addTranslation k))

theorem spnRound_def {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] {h : ℕ}
    (γ' : Equiv.Perm R) (μ : (Fin h → R) ≃ₗ[ZMod 2] (Fin h → R)) (k : Fin h → R) :
    spnRound γ' μ k = (parallelPerm h γ').trans (μ.toEquiv.trans (addTranslation k)) := rfl
@[simp, grind =] theorem spnRound_apply {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] {h : ℕ}
    (γ' : Equiv.Perm R) (μ : (Fin h → R) ≃ₗ[ZMod 2] (Fin h → R)) (k x : Fin h → R) :
    spnRound γ' μ k x = μ (parallelPerm h γ' x) + k := rfl

/-- The $r$-round SPN encryption permutation $E_k = E_{k,1} E_{k,2} \cdots E_{k,r}$ obtained by
composing $r$ round functions from round $0$ through round $r - 1$ in right-action order. -/
def spnEncrypt {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] {h : ℕ} :
    {r : ℕ} → Equiv.Perm R → ((Fin h → R) ≃ₗ[ZMod 2] (Fin h → R)) →
      (Fin r → (Fin h → R)) → Equiv.Perm (Fin h → R)
  | 0, _, _, _ => Equiv.refl (Fin h → R)
  | _ + 1, γ', μ, keys => (spnRound γ' μ (keys 0)).trans (spnEncrypt γ' μ (fun i ↦ keys i.succ))

@[simp, grind =] theorem spnEncrypt_zero {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] {h : ℕ}
    (γ' : Equiv.Perm R) (μ : (Fin h → R) ≃ₗ[ZMod 2] (Fin h → R)) (keys : Fin 0 → (Fin h → R)) :
    spnEncrypt γ' μ keys = Equiv.refl (Fin h → R) := rfl
@[simp, grind =] theorem spnEncrypt_succ {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] {h r : ℕ}
    (γ' : Equiv.Perm R) (μ : (Fin h → R) ≃ₗ[ZMod 2] (Fin h → R))
    (keys : Fin (r + 1) → (Fin h → R)) :
    spnEncrypt γ' μ keys =
      (spnRound γ' μ (keys 0)).trans (spnEncrypt γ' μ (fun i ↦ keys i.succ)) := rfl

/-- The classical XOR differential probability
$\mathbb{P}_x(f(x) + f(x + \Delta_I) = \Delta_O)$ of a map $f : M \to M$ over a finite
$\mathbb{F}_2$-vector space $M$, valued in $\mathbb{Q}$. -/
noncomputable def diffProb {M : Type*} [AddCommGroup M] [Fintype M]
    (f : M → M) (Δ_I Δ_O : M) : ℚ := by
  classical
  exact ((Finset.univ.filter (fun x : M ↦ f x + f (x + Δ_I) = Δ_O)).card : ℚ) /
    (Fintype.card M : ℚ)

theorem diffProb_def {M : Type*} [AddCommGroup M] [Fintype M] [DecidableEq M]
    (f : M → M) (Δ_I Δ_O : M) :
    diffProb f Δ_I Δ_O =
      ((Finset.univ.filter (fun x : M ↦ f x + f (x + Δ_I) = Δ_O)).card : ℚ) /
        (Fintype.card M : ℚ) := by
  unfold diffProb; congr 2; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- For an $\mathbb{F}_2$-linear automorphism $\mu$, the XOR output difference
$\mu(x) + \mu(x + \Delta_I)$ equals $\Delta_O$ if and only if $\mu(\Delta_I) = \Delta_O$,
independently of $x$. -/
theorem linear_diff_eq_iff {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (μ : M ≃ₗ[ZMod 2] M) (x Δ_I Δ_O : M) : μ x + μ (x + Δ_I) = Δ_O ↔ μ Δ_I = Δ_O := by
  rw [map_add, ← add_assoc, add_self_eq_zero, zero_add]

/-- Classical differential propagation through an $\mathbb{F}_2$-linear diffusion layer $\mu$:
the differential probability of $(\Delta_I, \Delta_O)$ is $1$ if $\mu(\Delta_I) = \Delta_O$ and
$0$ otherwise. -/
theorem diffProb_linear {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Fintype M]
    [DecidableEq M] (μ : M ≃ₗ[ZMod 2] M) (Δ_I Δ_O : M) :
    diffProb μ Δ_I Δ_O = if μ Δ_I = Δ_O then 1 else 0 := by
  rw [diffProb_def]
  have hcard : (Fintype.card M : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : μ Δ_I = Δ_O
  · simp only [h, ↓reduceIte]
    have hfilt : Finset.univ.filter (fun x : M ↦ μ x + μ (x + Δ_I) = Δ_O) = Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, linear_diff_eq_iff, h]
    rw [hfilt, Finset.card_univ, div_self hcard]
  · simp only [h, ↓reduceIte]
    have hfilt : Finset.univ.filter (fun x : M ↦ μ x + μ (x + Δ_I) = Δ_O) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, linear_diff_eq_iff, h,
        Finset.notMem_empty]
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Classical XOR differentials propagate deterministically through key addition:
$(x + k) + ((x + \Delta) + k) = \Delta$ for all $x, k, \Delta$ in an $\mathbb{F}_2$-vector space. -/
theorem keyAdd_diff_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x k Δ : M) :
    (x + k) + ((x + Δ) + k) = Δ := by
  calc (x + k) + ((x + Δ) + k) = (x + x) + (k + k) + Δ := by abel
    _ = Δ := by rw [add_self_eq_zero, add_self_eq_zero, add_zero, zero_add]

end SPN
/-! ### 4. Bi-skew braces, two-sided braces, $F$-braces, radical rings, and nilpotent rings -/
section GeneralAlgebraDefs

/-- A skew left brace $(B, +, \cdot)$ is a **bi-skew brace** if the dual triple $(B, \cdot, +)$
also satisfies the skew left brace law $a + b \cdot c = (a + b) \cdot a^{-1} \cdot (a + c)$. -/
class IsBiSkewBrace (B : Type*) [SkewLeftBrace B] : Prop where
  /-- Dual skew distributivity $a + b \cdot c = (a + b) \cdot a^{-1} \cdot (a + c)$. -/
  add_mul : ∀ a b c : B, a + b * c = (a + b) * a⁻¹ * (a + c)

/-- Unfolding characterization of `IsBiSkewBrace`. -/
@[simp, grind =]
theorem isBiSkewBrace_iff {B : Type*} [SkewLeftBrace B] :
    IsBiSkewBrace B ↔ ∀ a b c : B, a + b * c = (a + b) * a⁻¹ * (a + c) :=
  ⟨fun h ↦ h.add_mul, fun h ↦ ⟨h⟩⟩

/-- A **right brace** is a type $B$ equipped with an abelian additive group $(B, +)$ and a
multiplicative group $(B, \cdot)$ satisfying $(a + b) \cdot c = a \cdot c - c + b \cdot c$. -/
class IsRightBrace (B : Type*) [AddCommGroup B] [Group B] : Prop where
  /-- Right brace distributivity $(a + b) \cdot c = a \cdot c - c + b \cdot c$. -/
  add_mul_right : ∀ a b c : B, (a + b) * c = a * c - c + b * c

/-- Unfolding characterization of `IsRightBrace`. -/
@[simp, grind =]
theorem isRightBrace_iff {B : Type*} [AddCommGroup B] [Group B] :
    IsRightBrace B ↔ ∀ a b c : B, (a + b) * c = a * c - c + b * c :=
  ⟨fun h ↦ h.add_mul_right, fun h ↦ ⟨h⟩⟩

/-- A **two-sided brace** is a left brace $(B, +, \cdot)$ that is also a right brace. -/
class IsTwoSidedBrace (B : Type*) [LeftBrace B] : Prop extends IsRightBrace B

/-- Unfolding characterization of `IsTwoSidedBrace`. -/
@[simp, grind =]
theorem isTwoSidedBrace_iff {B : Type*} [LeftBrace B] :
    IsTwoSidedBrace B ↔ ∀ a b c : B, (a + b) * c = a * c - c + b * c :=
  ⟨fun h ↦ h.add_mul_right, fun h ↦ { add_mul_right := h }⟩

/-- Every left brace with commutative multiplication is a two-sided brace. -/
theorem isTwoSidedBrace_of_mul_comm {B : Type*} [LeftBrace B]
    (hcomm : ∀ a b : B, a * b = b * a) : IsTwoSidedBrace B where
  add_mul_right a b c := by
    rw [hcomm (a + b) c, LeftBrace.mul_add, hcomm c a, hcomm c b]
    abel

/-- A left brace $(B, +, \cdot)$ whose additive group carries a vector space structure over a field
$F$ is an **$F$-brace** if $\delta \cdot (a \circ b) = a \circ (\delta \cdot b) + (\delta - 1) a$
for all $\delta \in F$ and $a, b \in B$. -/
class IsFieldBrace (F B : Type*) [Field F] [LeftBrace B] [Module F B] : Prop where
  /-- Scalar law $\delta \cdot (a \circ b) = a \circ (\delta \cdot b) + (\delta - 1) a$. -/
  smul_mul : ∀ (δ : F) (a b : B), δ • (a * b) = a * (δ • b) + (δ - 1) • a

/-- Unfolding characterization of `IsFieldBrace`. -/
@[simp, grind =]
theorem isFieldBrace_iff {F B : Type*} [Field F] [LeftBrace B] [Module F B] :
    IsFieldBrace F B ↔ ∀ (δ : F) (a b : B), δ • (a * b) = a * (δ • b) + (δ - 1) • a :=
  ⟨fun h ↦ h.smul_mul, fun h ↦ ⟨h⟩⟩

/-- The circle (Jacobson) operation $x \circ y = x + y + x \cdot y$ on a type equipped with
addition and multiplication. -/
def circleMul {R : Type*} [Add R] [Mul R] (x y : R) : R :=
  x + y + x * y

/-- Definitional equality for `circleMul`. -/
theorem circleMul_def {R : Type*} [Add R] [Mul R] (x y : R) : circleMul x y = x + y + x * y := rfl
@[grind =] theorem circleMul_apply {R : Type*} [Add R] [Mul R] (x y : R) :
    circleMul x y = x + y + x * y := rfl

/-- Associativity of `circleMul` in any non-unital ring. -/
theorem circleMul_assoc {R : Type*} [NonUnitalRing R] (x y z : R) :
    circleMul (circleMul x y) z = circleMul x (circleMul y z) := by
  simp only [circleMul_apply, add_mul, mul_add, mul_assoc]; abel

@[simp, grind =] theorem zero_circleMul {R : Type*} [NonUnitalNonAssocRing R] (x : R) :
    circleMul 0 x = x := by simp [circleMul_apply]
@[simp, grind =] theorem circleMul_zero {R : Type*} [NonUnitalNonAssocRing R] (x : R) :
    circleMul x 0 = x := by simp [circleMul_apply]

/-- A non-unital ring $R$ is a **radical ring** (Jacobson radical ring) if every element $x \in R$
has a two-sided inverse with respect to the circle operation $x \circ y = x + y + x \cdot y$. -/
class IsRadicalRing (R : Type*) [NonUnitalRing R] : Prop where
  /-- Every element has a two-sided inverse under `circleMul`. -/
  exists_circleInv : ∀ x : R, ∃ y : R, circleMul x y = 0 ∧ circleMul y x = 0

@[simp, grind =] theorem isRadicalRing_iff {R : Type*} [NonUnitalRing R] :
    IsRadicalRing R ↔ ∀ x : R, ∃ y : R, circleMul x y = 0 ∧ circleMul y x = 0 :=
  ⟨fun h ↦ h.exists_circleInv, fun h ↦ ⟨h⟩⟩

/-- In a radical ring, the two-sided circle inverse of $x$ is unique. -/
theorem circleInv_unique {R : Type*} [NonUnitalRing R] {x y₁ y₂ : R}
    (h₁ : circleMul y₁ x = 0) (h₂ : circleMul x y₂ = 0) : y₁ = y₂ := by
  calc
    y₁ = circleMul y₁ 0 := (circleMul_zero y₁).symm
    _ = circleMul y₁ (circleMul x y₂) := by rw [h₂]
    _ = circleMul (circleMul y₁ x) y₂ := (circleMul_assoc y₁ x y₂).symm
    _ = circleMul 0 y₂ := by rw [h₁]
    _ = y₂ := zero_circleMul y₂

/-- The unique two-sided circle inverse of an element $x$ in a radical ring $R$. -/
noncomputable def circleInv {R : Type*} [NonUnitalRing R] [IsRadicalRing R] (x : R) : R :=
  Classical.choose (IsRadicalRing.exists_circleInv x)

@[simp, grind =] theorem circleMul_circleInv {R : Type*} [NonUnitalRing R] [IsRadicalRing R]
    (x : R) : circleMul x (circleInv x) = 0 :=
  (Classical.choose_spec (IsRadicalRing.exists_circleInv x)).1
@[simp, grind =] theorem circleInv_circleMul {R : Type*} [NonUnitalRing R] [IsRadicalRing R]
    (x : R) : circleMul (circleInv x) x = 0 :=
  (Classical.choose_spec (IsRadicalRing.exists_circleInv x)).2

/-- Characterization of `circleInv`: any right circle inverse of $x$ equals `circleInv x`. -/
theorem circleInv_eq_of_circleMul_eq_zero {R : Type*} [NonUnitalRing R] [IsRadicalRing R]
    {x y : R} (h : circleMul x y = 0) : circleInv x = y :=
  circleInv_unique (circleInv_circleMul x) h

/-- A non-unital, not necessarily associative ring $R$ is **nilpotent of class at most two** if
all triple products vanish: $(x \cdot y) \cdot z = 0$ and $x \cdot (y \cdot z) = 0$. -/
class IsNilpotentClassAtMostTwo (R : Type*) [NonUnitalNonAssocRing R] : Prop where
  /-- Left-associated triple products vanish: $(x \cdot y) \cdot z = 0$. -/
  mul_mul_eq_zero : ∀ x y z : R, (x * y) * z = 0
  /-- Right-associated triple products vanish: $x \cdot (y \cdot z) = 0$. -/
  mul_mul_eq_zero' : ∀ x y z : R, x * (y * z) = 0

@[simp, grind =] theorem isNilpotentClassAtMostTwo_iff {R : Type*} [NonUnitalNonAssocRing R] :
    IsNilpotentClassAtMostTwo R ↔
      (∀ x y z : R, (x * y) * z = 0) ∧ (∀ x y z : R, x * (y * z) = 0) :=
  ⟨fun h ↦ ⟨h.mul_mul_eq_zero, h.mul_mul_eq_zero'⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Any ring satisfying `IsNilpotentClassAtMostTwo` is associative (a `NonUnitalRing`). -/
@[instance_reducible]
def IsNilpotentClassAtMostTwo.toNonUnitalRing (R : Type*) [NonUnitalNonAssocRing R]
    [IsNilpotentClassAtMostTwo R] : NonUnitalRing R where
  mul_assoc x y z := by
    rw [IsNilpotentClassAtMostTwo.mul_mul_eq_zero, IsNilpotentClassAtMostTwo.mul_mul_eq_zero']

/-- Any associative ring satisfying `IsNilpotentClassAtMostTwo` is a radical ring, with explicit
circle inverse $-x + x \cdot x$. -/
theorem IsNilpotentClassAtMostTwo.toIsRadicalRing (R : Type*) [NonUnitalRing R]
    [IsNilpotentClassAtMostTwo R] : IsRadicalRing R where
  exists_circleInv x := by
    refine ⟨-x + x * x, ?_, ?_⟩
    · simp only [circleMul_apply, mul_add, mul_neg, IsNilpotentClassAtMostTwo.mul_mul_eq_zero']
      abel
    · simp only [circleMul_apply, add_mul, neg_mul, IsNilpotentClassAtMostTwo.mul_mul_eq_zero]
      abel

/-- A ring $R$ is **nilpotent of class two** if $R^3 = 0$ and $R^2 \neq 0$, i.e., all triple
products vanish and there exist $x, y \in R$ with $x \cdot y \neq 0$. -/
class IsNilpotentClassTwo (R : Type*) [NonUnitalNonAssocRing R] : Prop extends
    IsNilpotentClassAtMostTwo R where
  /-- Non-vanishing of $R^2$: there exist $x, y \in R$ with $x \cdot y \neq 0$. -/
  exists_mul_ne_zero : ∃ x y : R, x * y ≠ 0

@[simp, grind =] theorem isNilpotentClassTwo_iff {R : Type*} [NonUnitalNonAssocRing R] :
    IsNilpotentClassTwo R ↔ IsNilpotentClassAtMostTwo R ∧ ∃ x y : R, x * y ≠ 0 :=
  ⟨fun h ↦ ⟨h.toIsNilpotentClassAtMostTwo, h.exists_mul_ne_zero⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsNilpotentClassAtMostTwo := h₁, exists_mul_ne_zero := h₂ }⟩

end GeneralAlgebraDefs

/-! ### 5. The three binary families: `BBB`, `BAA`, and `EARS` -/

section BinaryFamilies

/-- A **binary bi-brace** structure (`BBB`) on a fixed $\mathbb{F}_2$-vector space $(R, +)$: a
binary operation $\circ : R \times R \to R$ making $(R, \circ)$ an elementary abelian group of
exponent dividing $2$ satisfying the right brace law, the dual bi-skew brace law, and
$\mathbb{F}_2$-scalar compatibility. -/
@[ext]
structure BinaryBiBraceStr (R : Type*) [AddCommGroup R] [Module (ZMod 2) R] where
  /-- The circle operation $\circ : R \to R \to R$. -/
  circ : R → R → R
  /-- Associativity of $\circ$. -/
  circ_assoc : ∀ x y z : R, circ (circ x y) z = circ x (circ y z)
  /-- Exponent-two identity $x \circ x = 0$. -/
  circ_self : ∀ x : R, circ x x = 0
  /-- Right brace distributivity $(x + y) \circ z = x \circ z + z + y \circ z$. -/
  add_circ : ∀ x y z : R, circ (x + y) z = circ x z + z + circ y z
  /-- Dual skew distributivity $x \circ y + z = ((x + z) \circ z) \circ (y + z)$. -/
  circ_add_right : ∀ x y z : R, circ x y + z = circ (circ (x + z) z) (y + z)
  /-- Scalar compatibility $\delta (x \circ y) = x \circ (\delta y) + (\delta + 1) x$. -/
  smul_circ : ∀ (δ : ZMod 2) (x y : R), δ • circ x y = circ x (δ • y) + (δ + 1) • x

namespace BinaryBiBraceStr
variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (s : BinaryBiBraceStr R)

/-- Left identity $0 \circ z = z$ in a binary bi-brace. -/
@[simp, grind =] theorem zero_circ (z : R) : s.circ 0 z = z := by
  have h := s.add_circ 0 0 z; rw [add_zero] at h
  have h1 : s.circ 0 z + z + s.circ 0 z = z := by
    calc s.circ 0 z + z + s.circ 0 z = (s.circ 0 z + s.circ 0 z) + z := by abel
      _ = z := by rw [add_self_eq_zero, zero_add]
  exact h.trans h1

/-- Right identity $z \circ 0 = z$ in a binary bi-brace. -/
@[simp, grind =] theorem circ_zero (z : R) : s.circ z 0 = z := by
  calc s.circ z 0 = s.circ z (s.circ z z) := by rw [s.circ_self]
    _ = s.circ (s.circ z z) z := (s.circ_assoc z z z).symm
    _ = z := by rw [s.circ_self, s.zero_circ]

/-- Commutativity of $\circ$ in a binary bi-brace (every group of exponent dividing $2$ is
abelian). -/
theorem circ_comm (x y : R) : s.circ x y = s.circ y x := by
  have hmid : s.circ (s.circ y x) (s.circ x y) = 0 := by
    calc s.circ (s.circ y x) (s.circ x y) = s.circ y (s.circ (s.circ x x) y) := by
          simp only [s.circ_assoc]
      _ = 0 := by rw [s.circ_self, s.zero_circ, s.circ_self]
  calc s.circ x y = s.circ (s.circ y x) (s.circ (s.circ y x) (s.circ x y)) := by
        rw [← s.circ_assoc, s.circ_self, s.zero_circ]
    _ = s.circ y x := by rw [hmid, s.circ_zero]

/-- Left brace distributivity $x \circ (y + z) = x \circ y + x + x \circ z$ in a binary bi-brace. -/
theorem circ_add_left (x y z : R) : s.circ x (y + z) = s.circ x y + x + s.circ x z := by
  rw [s.circ_comm x (y + z), s.add_circ, s.circ_comm y x, s.circ_comm z x]

/-- The associated product $x \cdot y = x + y + x \circ y$ of a binary bi-brace. -/
def mul (x y : R) : R := x + y + s.circ x y
theorem mul_def (x y : R) : s.mul x y = x + y + s.circ x y := rfl
@[grind =] theorem mul_apply (x y : R) : s.mul x y = x + y + s.circ x y := rfl

/-- Recovery of $\circ$ from `BinaryBiBraceStr.mul`: $x \circ y = x + y + x \cdot y$. -/
theorem circ_eq_add_add_mul (x y : R) : s.circ x y = x + y + s.mul x y := by
  rw [mul_apply]
  calc s.circ x y = (x + x) + (y + y) + s.circ x y := by
        rw [add_self_eq_zero, add_self_eq_zero, add_zero, zero_add]
    _ = x + y + (x + y + s.circ x y) := by abel

/-- Commutativity of `BinaryBiBraceStr.mul`. -/
theorem mul_comm (x y : R) : s.mul x y = s.mul y x := by
  rw [mul_apply, mul_apply, add_comm x y, s.circ_comm]
@[simp, grind =] theorem mul_self (x : R) : s.mul x x = 0 := by
  rw [mul_apply, add_self_eq_zero, s.circ_self, add_zero]
@[simp, grind =] theorem zero_mul (y : R) : s.mul 0 y = 0 := by
  rw [mul_apply, zero_add, s.zero_circ, add_self_eq_zero]
@[simp, grind =] theorem mul_zero (x : R) : s.mul x 0 = 0 := by rw [mul_comm, zero_mul]

/-- Left distributivity $(x + y) \cdot z = x \cdot z + y \cdot z$ for `BinaryBiBraceStr.mul`. -/
theorem add_mul (x y z : R) : s.mul (x + y) z = s.mul x z + s.mul y z := by
  simp only [mul_apply, s.add_circ]; abel

/-- Right distributivity $x \cdot (y + z) = x \cdot y + x \cdot z$ for `BinaryBiBraceStr.mul`. -/
theorem mul_add (x y z : R) : s.mul x (y + z) = s.mul x y + s.mul x z := by
  rw [s.mul_comm, s.add_mul, s.mul_comm y, s.mul_comm z]

private lemma mul_mul_add_mul_mul_self (a b c : R) :
    s.mul (s.mul a b) c + s.mul (s.mul a b) b = 0 := by
  have ha := s.circ_add_right a c b
  have h1a : s.circ (a + b) b = a + s.mul a b := by
    rw [s.circ_eq_add_add_mul, s.add_mul, s.mul_self, add_zero]
    calc a + b + b + s.mul a b = a + (b + b) + s.mul a b := by abel
      _ = a + s.mul a b := by rw [add_self_eq_zero, add_zero]
  rw [h1a] at ha
  have hl : s.circ a c + b = a + c + b + s.mul a c := by rw [s.circ_eq_add_add_mul]; abel
  have hr : s.circ (a + s.mul a b) (c + b) = a + s.mul a b + (c + b) +
      (s.mul a c + s.mul a b + (s.mul (s.mul a b) c + s.mul (s.mul a b) b)) := by
    rw [s.circ_eq_add_add_mul, s.add_mul, s.mul_add, s.mul_add]
  have heq : a + c + b + s.mul a c = a + s.mul a b + (c + b) +
      (s.mul a c + s.mul a b + (s.mul (s.mul a b) c + s.mul (s.mul a b) b)) := by
    rw [← hl, ← hr, ha]
  have hsum : (a + c + b + s.mul a c) + (a + s.mul a b + (c + b) +
      (s.mul a c + s.mul a b + (s.mul (s.mul a b) c + s.mul (s.mul a b) b))) =
      s.mul (s.mul a b) c + s.mul (s.mul a b) b := by
    calc (a + c + b + s.mul a c) + (a + s.mul a b + (c + b) +
          (s.mul a c + s.mul a b + (s.mul (s.mul a b) c + s.mul (s.mul a b) b)))
        = (a + a) + (c + c) + (b + b) + (s.mul a c + s.mul a c) +
          (s.mul a b + s.mul a b) + (s.mul (s.mul a b) c + s.mul (s.mul a b) b) := by abel
      _ = s.mul (s.mul a b) c + s.mul (s.mul a b) b := by simp only [add_self_eq_zero, zero_add]
  rw [← hsum, ← heq, add_self_eq_zero]

/-- Left-associated triple products vanish for `BinaryBiBraceStr.mul`: $(x \cdot y) \cdot z = 0$. -/
theorem mul_mul_left (x y z : R) : s.mul (s.mul x y) z = 0 := by
  have hyy : s.mul (s.mul x y) y = 0 := by
    have h0 := s.mul_mul_add_mul_mul_self x y 0; rw [s.mul_zero, zero_add] at h0; exact h0
  have h := s.mul_mul_add_mul_mul_self x y z; rw [hyy, add_zero] at h; exact h

/-- Right-associated triple products vanish for `BinaryBiBraceStr.mul`:
$x \cdot (y \cdot z) = 0$. -/
theorem mul_mul_right (x y z : R) : s.mul x (s.mul y z) = 0 := by rw [s.mul_comm x, s.mul_mul_left]

/-- Scalar compatibility on the right for `BinaryBiBraceStr.mul`. -/
theorem mul_smul (δ : ZMod 2) (x y : R) : s.mul x (δ • y) = δ • s.mul x y := by
  fin_cases δ
  · change s.mul x ((0 : ZMod 2) • y) = (0 : ZMod 2) • s.mul x y
    rw [zero_smul, zero_smul, s.mul_zero]
  · change s.mul x ((1 : ZMod 2) • y) = (1 : ZMod 2) • s.mul x y; rw [one_smul, one_smul]

/-- Scalar compatibility on the left for `BinaryBiBraceStr.mul`. -/
theorem smul_mul (δ : ZMod 2) (x y : R) : s.mul (δ • x) y = δ • s.mul x y := by
  rw [s.mul_comm, s.mul_smul, s.mul_comm]

/-- Dual $\mathbb{F}_2$-brace scalar compatibility for $(R, \circ, +)$:
$\delta(x + y) = (x + \delta y) \circ ((\delta + 1) x)$. -/
theorem smul_add_dual (δ : ZMod 2) (x y : R) :
    δ • (x + y) = s.circ (x + δ • y) ((δ + 1) • x) := by
  have hδ : δ * (δ + 1) = 0 := by fin_cases δ <;> decide
  rw [s.circ_eq_add_add_mul, s.add_mul, s.mul_smul, s.mul_self, smul_zero, zero_add,
    s.smul_mul, s.mul_smul, smul_smul, hδ, zero_smul, add_zero, add_smul, one_smul, smul_add]
  calc δ • x + δ • y = (x + x) + δ • x + δ • y := by rw [add_self_eq_zero, zero_add]
    _ = x + δ • y + (δ • x + x) := by abel

/-- Key-addition $\circ$-differential propagation identity:
$(x + k) \circ ((x \circ \Delta) + k) = \Delta + k \cdot \Delta$, independent of $x$. -/
theorem key_add_diff_circ (x k Δ : R) : s.circ (x + k) (s.circ x Δ + k) = Δ + s.mul k Δ := by
  have h_eq : s.circ (x + k) (s.circ x Δ + k) = x + k + (x + Δ + s.mul x Δ + k) +
      (s.mul x Δ + s.mul x k + (s.mul x k + s.mul k Δ)) := by
    rw [s.circ_eq_add_add_mul x Δ, s.circ_eq_add_add_mul (x + k)]
    simp only [s.add_mul, s.mul_add, s.mul_self, s.mul_mul_right, add_zero, zero_add]
    rw [s.mul_comm k x]
  rw [h_eq]
  calc x + k + (x + Δ + s.mul x Δ + k) + (s.mul x Δ + s.mul x k + (s.mul x k + s.mul k Δ))
      = (x + x) + (k + k) + (s.mul x Δ + s.mul x Δ) + (s.mul x k + s.mul x k) +
        (Δ + s.mul k Δ) := by abel
    _ = Δ + s.mul k Δ := by simp only [add_self_eq_zero, zero_add]

/-- The **socle** $\mathrm{Soc}(R) = \{y \in R \mid \forall x \in R,\ x \circ y = x + y\}$ of a
binary bi-brace as an $\mathbb{F}_2$-submodule of $R$. -/
def socle : Submodule (ZMod 2) R where
  carrier := {y | ∀ x : R, s.circ x y = x + y}
  zero_mem' x := by rw [s.circ_zero, add_zero]
  add_mem' {y z} hy hz x := by
    rw [s.circ_add_left, hy x, hz x]
    calc x + y + x + (x + z) = (x + x) + x + (y + z) := by abel
      _ = x + (y + z) := by rw [add_self_eq_zero, zero_add]
  smul_mem' δ {y} hy x := by
    fin_cases δ
    · change s.circ x ((0 : ZMod 2) • y) = x + (0 : ZMod 2) • y
      rw [zero_smul, s.circ_zero, add_zero]
    · change s.circ x ((1 : ZMod 2) • y) = x + (1 : ZMod 2) • y; rw [one_smul]; exact hy x

theorem socle_def : (s.socle : Set R) = {y : R | ∀ x : R, s.circ x y = x + y} := rfl
@[simp, grind =] theorem mem_socle_iff {y : R} :
    y ∈ s.socle ↔ ∀ x : R, s.circ x y = x + y := Iff.rfl

/-- An element $y$ lies in the socle of a binary bi-brace if and only if $x \cdot y = 0$ for all
$x \in R$. -/
theorem mem_socle_iff_mul_eq_zero {y : R} : y ∈ s.socle ↔ ∀ x : R, s.mul x y = 0 := by
  constructor
  · intro hy x; rw [mul_apply, hy x, add_self_eq_zero]
  · intro hy x; rw [s.circ_eq_add_add_mul, hy x, add_zero]

/-- For each $y \in R$, the linear automorphism $\lambda_y : x \mapsto x \circ y + y$ of the
underlying $\mathbb{F}_2$-vector space $(R, +)$. -/
def lambdaMap (y : R) : R ≃ₗ[ZMod 2] R where
  toFun x := s.circ x y + y
  invFun x := s.circ x y + y
  map_add' x₁ x₂ := by rw [s.add_circ]; abel
  map_smul' δ x := by
    simp only [RingHom.id_apply]; fin_cases δ
    · change s.circ ((0 : ZMod 2) • x) y + y = (0 : ZMod 2) • (s.circ x y + y)
      rw [zero_smul, zero_smul, s.zero_circ, add_self_eq_zero]
    · change s.circ ((1 : ZMod 2) • x) y + y = (1 : ZMod 2) • (s.circ x y + y)
      rw [one_smul, one_smul]
  left_inv x := by
    dsimp only
    have h : s.circ (s.circ x y + y) y = x + y := by
      rw [s.add_circ, s.circ_assoc, s.circ_self, s.circ_zero, add_zero]
    rw [h, add_assoc, add_self_eq_zero, add_zero]
  right_inv x := by
    dsimp only
    have h : s.circ (s.circ x y + y) y = x + y := by
      rw [s.add_circ, s.circ_assoc, s.circ_self, s.circ_zero, add_zero]
    rw [h, add_assoc, add_self_eq_zero, add_zero]

theorem lambdaMap_def (y x : R) : s.lambdaMap y x = s.circ x y + y := rfl
@[simp, grind =] theorem lambdaMap_apply (y x : R) : s.lambdaMap y x = s.circ x y + y := rfl
@[simp, grind =] theorem lambdaMap_symm_apply (y x : R) :
    (s.lambdaMap y).symm x = s.circ x y + y := rfl

/-- In a binary bi-brace, $\lambda_y(x) = x + x \cdot y$. -/
theorem lambdaMap_eq_add_mul (y x : R) : s.lambdaMap y x = x + s.mul x y := by
  rw [lambdaMap_apply, s.circ_eq_add_add_mul]
  calc x + y + s.mul x y + y = x + (y + y) + s.mul x y := by abel
    _ = x + s.mul x y := by rw [add_self_eq_zero, add_zero]

end BinaryBiBraceStr

/-- A **binary alternating algebra** structure (`BAA`) on a fixed $\mathbb{F}_2$-vector space
$(R, +)$: an $\mathbb{F}_2$-bilinear product $\cdot : R \times R \to R$ that is nilpotent of class
at most two (all triple products vanish) and alternating ($x \cdot x = 0$). -/
@[ext]
structure BinaryAltAlgStr (R : Type*) [AddCommGroup R] [Module (ZMod 2) R] where
  /-- The algebra product $\cdot : R \to R \to R$. -/
  mul : R → R → R
  /-- Right distributivity $(x + y) \cdot z = x \cdot z + y \cdot z$. -/
  add_mul : ∀ x y z : R, mul (x + y) z = mul x z + mul y z
  /-- Left distributivity $x \cdot (y + z) = x \cdot y + x \cdot z$. -/
  mul_add : ∀ x y z : R, mul x (y + z) = mul x y + mul x z
  /-- Left $\mathbb{F}_2$-linearity $(\delta x) \cdot y = \delta (x \cdot y)$. -/
  smul_mul : ∀ (δ : ZMod 2) (x y : R), mul (δ • x) y = δ • mul x y
  /-- Right $\mathbb{F}_2$-linearity $x \cdot (\delta y) = \delta (x \cdot y)$. -/
  mul_smul : ∀ (δ : ZMod 2) (x y : R), mul x (δ • y) = δ • mul x y
  /-- Left-associated triple products vanish: $(x \cdot y) \cdot z = 0$. -/
  mul_mul_left : ∀ x y z : R, mul (mul x y) z = 0
  /-- Right-associated triple products vanish: $x \cdot (y \cdot z) = 0$. -/
  mul_mul_right : ∀ x y z : R, mul x (mul y z) = 0
  /-- Alternating property $x \cdot x = 0$. -/
  mul_self : ∀ x : R, mul x x = 0

namespace BinaryAltAlgStr
variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (A : BinaryAltAlgStr R)

/-- Commutativity of multiplication in a binary alternating algebra. -/
theorem mul_comm (x y : R) : A.mul x y = A.mul y x := by
  have h : A.mul (x + y) (x + y) = 0 := A.mul_self (x + y)
  rw [A.add_mul, A.mul_add, A.mul_add, A.mul_self, A.mul_self, zero_add, add_zero] at h
  have h1 : A.mul x y + A.mul y x + A.mul y x = A.mul y x := by rw [h, zero_add]
  simpa [add_assoc, add_self_eq_zero] using h1

@[simp, grind =] theorem zero_mul (y : R) : A.mul 0 y = 0 := by
  have h := A.smul_mul 0 0 y; simpa using h
@[simp, grind =] theorem mul_zero (x : R) : A.mul x 0 = 0 := by rw [A.mul_comm, A.zero_mul]

/-- The annihilator $\mathrm{Ann}(R) = \{x \in R \mid \forall y \in R,\ x \cdot y = 0\}$ of a
binary alternating algebra as an $\mathbb{F}_2$-submodule of $R$. -/
def annihilatorSubmodule : Submodule (ZMod 2) R where
  carrier := {x | ∀ y : R, A.mul x y = 0}
  zero_mem' y := A.zero_mul y
  add_mem' {x₁ x₂} hx₁ hx₂ y := by rw [A.add_mul, hx₁ y, hx₂ y, add_zero]
  smul_mem' δ {x} hx y := by rw [A.smul_mul, hx y, smul_zero]

theorem annihilatorSubmodule_def :
    (A.annihilatorSubmodule : Set R) = {x : R | ∀ y : R, A.mul x y = 0} := rfl
@[simp, grind =] theorem mem_annihilatorSubmodule_iff {x : R} :
    x ∈ A.annihilatorSubmodule ↔ ∀ y : R, A.mul x y = 0 := Iff.rfl

/-- The square subspace $R^2 = \langle x \cdot y \mid x, y \in R \rangle$ of a binary alternating
algebra as an $\mathbb{F}_2$-submodule of $R$. -/
def squareSubmodule : Submodule (ZMod 2) R :=
  Submodule.span (ZMod 2) {z : R | ∃ x y : R, z = A.mul x y}

theorem squareSubmodule_def :
    A.squareSubmodule = Submodule.span (ZMod 2) {z : R | ∃ x y : R, z = A.mul x y} := rfl
/-- Every product $x \cdot y$ belongs to `BinaryAltAlgStr.squareSubmodule`. -/
theorem mul_mem_squareSubmodule (x y : R) : A.mul x y ∈ A.squareSubmodule :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- Because all triple products vanish, $R^2 \le \mathrm{Ann}(R)$ in every binary alternating
algebra. -/
theorem squareSubmodule_le_annihilatorSubmodule :
    A.squareSubmodule ≤ A.annihilatorSubmodule := by
  rw [squareSubmodule_def, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩ z; exact A.mul_mul_left x y z

end BinaryAltAlgStr

/-- Type wrapper equipping $R$ with the `NonUnitalCommRing` and $\mathbb{F}_2$-algebra instances
induced by a `BinaryAltAlgStr R`. -/
structure BinaryAltAlgStr.WithAlg {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    (A : BinaryAltAlgStr R) where
  /-- Wrap an element of $R$ into `WithAlg A`. -/ ofR ::
  /-- Unwrap an element of `WithAlg A` to $R$. -/ toR : R

namespace BinaryAltAlgStr.WithAlg
variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] {A : BinaryAltAlgStr R}

@[ext] theorem ext {x y : WithAlg A} (h : x.toR = y.toR) : x = y := by
  cases x; cases y; cases h; rfl

/-- Equivalence between `WithAlg A` and $R$. -/
def equiv (A : BinaryAltAlgStr R) : WithAlg A ≃ R := ⟨toR, ofR, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem equiv_def (A : BinaryAltAlgStr R) :
    equiv A = ⟨toR, ofR, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp, grind =] theorem equiv_apply (x : WithAlg A) : equiv A x = x.toR := rfl
@[simp, grind =] theorem equiv_symm_apply (x : R) : (equiv A).symm x = ofR x := rfl

/-- `NonUnitalCommRing` structure on `WithAlg A`. -/
instance instNonUnitalCommRing : NonUnitalCommRing (WithAlg A) where
  zero := ofR 0; add x y := ofR (x.toR + y.toR); neg x := ofR (-x.toR)
  sub x y := ofR (x.toR - y.toR); nsmul n x := ofR (n • x.toR); zsmul n x := ofR (n • x.toR)
  mul x y := ofR (A.mul x.toR y.toR)
  add_assoc x y z := ext (add_assoc x.toR y.toR z.toR); zero_add x := ext (zero_add x.toR)
  add_zero x := ext (add_zero x.toR); neg_add_cancel x := ext (neg_add_cancel x.toR)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toR y.toR); nsmul_zero x := ext (zero_nsmul x.toR)
  nsmul_succ n x := ext (succ_nsmul x.toR n); zsmul_zero' x := ext (zero_zsmul x.toR)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toR)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toR)
  add_comm x y := ext (add_comm x.toR y.toR)
  left_distrib x y z := ext (A.mul_add x.toR y.toR z.toR)
  right_distrib x y z := ext (A.add_mul x.toR y.toR z.toR)
  zero_mul x := ext (A.zero_mul x.toR); mul_zero x := ext (A.mul_zero x.toR)
  mul_assoc x y z := ext (by
    change A.mul (A.mul x.toR y.toR) z.toR = A.mul x.toR (A.mul y.toR z.toR)
    rw [A.mul_mul_left, A.mul_mul_right])
  mul_comm x y := ext (A.mul_comm x.toR y.toR)

@[simp, grind =] theorem toR_zero : (0 : WithAlg A).toR = 0 := rfl
@[simp, grind =] theorem toR_add (x y : WithAlg A) : (x + y).toR = x.toR + y.toR := rfl
@[simp, grind =] theorem toR_neg (x : WithAlg A) : (-x).toR = -x.toR := rfl
@[simp, grind =] theorem toR_sub (x y : WithAlg A) : (x - y).toR = x.toR - y.toR := rfl
@[simp, grind =] theorem toR_mul (x y : WithAlg A) : (x * y).toR = A.mul x.toR y.toR := rfl

/-- $\mathbb{F}_2$-module structure on `WithAlg A`. -/
instance instModule : Module (ZMod 2) (WithAlg A) where
  smul δ x := ofR (δ • x.toR); one_smul x := ext (one_smul (ZMod 2) x.toR)
  mul_smul δ₁ δ₂ x := ext (smul_smul δ₁ δ₂ x.toR).symm; smul_zero δ := ext (smul_zero δ)
  smul_add δ x y := ext (smul_add δ x.toR y.toR); add_smul δ₁ δ₂ x := ext (add_smul δ₁ δ₂ x.toR)
  zero_smul x := ext (zero_smul (ZMod 2) x.toR)

@[simp, grind =] theorem toR_smul (δ : ZMod 2) (x : WithAlg A) : (δ • x).toR = δ • x.toR := rfl
/-- Left scalar associativity for `WithAlg A`. -/
instance instIsScalarTower : IsScalarTower (ZMod 2) (WithAlg A) (WithAlg A) where
  smul_assoc δ x y := ext (A.smul_mul δ x.toR y.toR)
/-- Right scalar commutativity for `WithAlg A`. -/
instance instSMulCommClass : SMulCommClass (ZMod 2) (WithAlg A) (WithAlg A) where
  smul_comm δ x y := ext (A.mul_smul δ x.toR y.toR).symm
/-- Every `WithAlg A` is nilpotent of class at most two. -/
instance instIsNilpotentClassAtMostTwo : IsNilpotentClassAtMostTwo (WithAlg A) where
  mul_mul_eq_zero x y z := ext (A.mul_mul_left x.toR y.toR z.toR)
  mul_mul_eq_zero' x y z := ext (A.mul_mul_right x.toR y.toR z.toR)
/-- Every `WithAlg A` is a radical ring. -/
instance instIsRadicalRing : IsRadicalRing (WithAlg A) :=
  IsNilpotentClassAtMostTwo.toIsRadicalRing (WithAlg A)
end BinaryAltAlgStr.WithAlg

/-- A **dual-normalized elementary abelian regular subgroup** (`EARS`) of $\mathrm{AGL}(R)$ on a
fixed $\mathbb{F}_2$-vector space $(R, +)$: a subgroup $T_\circ(R) \le \mathrm{AGL}(R)$ which is
elementary abelian of exponent dividing $2$, regular on $R$, and normalized by $T_+(R)$. -/
@[ext]
structure DualNormEARS (R : Type*) [AddCommGroup R] [Module (ZMod 2) R] where
  /-- The underlying regular subgroup $T_\circ(R) \le \mathrm{Sym}(R)$. -/
  subgroup : Subgroup (Equiv.Perm R)
  /-- Containment in the affine general linear group $\mathrm{AGL}(R)$. -/
  le_agl : subgroup ≤ aglSubgroup (ZMod 2) R
  /-- $T_\circ(R)$ is elementary abelian of exponent dividing $2$. -/
  isElemAbelian : IsElementaryAbelianTwo subgroup
  /-- $T_\circ(R)$ acts regularly on $R$. -/
  isRegular : IsRegularSubgroup subgroup
  /-- Dual normalization: $T_+(R) \le N_{\mathrm{Sym}(R)}(T_\circ(R))$. -/
  norm_by_add : addTranslationGroup R ≤ Subgroup.normalizer subgroup

namespace DualNormEARS
variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (T : DualNormEARS R)

/-- For $y \in R$, `T.tau y` is the unique permutation $\tau_y \in T_\circ(R)$ mapping
$0 \mapsto y$. -/
noncomputable def tau (y : R) : Equiv.Perm R := (Classical.choose (T.isRegular 0 y)).1
/-- Membership `T.tau y ∈ T.subgroup`. -/
theorem tau_mem (y : R) : T.tau y ∈ T.subgroup := (Classical.choose (T.isRegular 0 y)).2
@[simp, grind =] theorem tau_zero_apply (y : R) : T.tau y 0 = y :=
  (Classical.choose_spec (T.isRegular 0 y)).1
/-- Uniqueness characterization of `DualNormEARS.tau`: any element $\sigma \in T_\circ(R)$ sending
$0$ to $y$ equals $\tau_y$. -/
theorem tau_eq_of_mem_of_apply_zero {σ : Equiv.Perm R} {y : R}
    (hmem : σ ∈ T.subgroup) (h0 : σ 0 = y) : σ = T.tau y :=
  congrArg Subtype.val ((Classical.choose_spec (T.isRegular 0 y)).2 ⟨σ, hmem⟩ h0)
@[simp, grind =] theorem tau_zero : T.tau 0 = 1 :=
  (T.tau_eq_of_mem_of_apply_zero T.subgroup.one_mem rfl).symm
/-- Every element $\sigma \in T_\circ(R)$ equals $\tau_{\sigma(0)}$. -/
theorem eq_tau_apply_zero {σ : Equiv.Perm R} (hmem : σ ∈ T.subgroup) : σ = T.tau (σ 0) :=
  T.tau_eq_of_mem_of_apply_zero hmem rfl
end DualNormEARS
end BinaryFamilies

/-! ### 6. Concrete non-vacuity witness on $\mathbb{F}_2^3$ -/
section ConcreteWitness

/-- The $3$-dimensional binary alternating algebra on $\mathbb{F}_2^3$ with canonical basis product
$e_1 \cdot e_2 = e_2 \cdot e_1 = e_3$ and all other basis products zero. -/
def heisenbergF2Alg : BinaryAltAlgStr (Fin 3 → ZMod 2) where
  mul x y := fun i ↦ if i = 2 then x 0 * y 1 + x 1 * y 0 else 0
  add_mul x y z := by
    ext i; fin_cases i
    · simp
    · simp
    · change (x 0 + y 0) * z 1 + (x 1 + y 1) * z 0 =
        (x 0 * z 1 + x 1 * z 0) + (y 0 * z 1 + y 1 * z 0); ring
  mul_add x y z := by
    ext i; fin_cases i
    · simp
    · simp
    · change x 0 * (y 1 + z 1) + x 1 * (y 0 + z 0) =
        (x 0 * y 1 + x 1 * y 0) + (x 0 * z 1 + x 1 * z 0); ring
  smul_mul δ x y := by
    ext i; fin_cases i
    · simp
    · simp
    · change (δ * x 0) * y 1 + (δ * x 1) * y 0 = δ * (x 0 * y 1 + x 1 * y 0); ring
  mul_smul δ x y := by
    ext i; fin_cases i
    · simp
    · simp
    · change x 0 * (δ * y 1) + x 1 * (δ * y 0) = δ * (x 0 * y 1 + x 1 * y 0); ring
  mul_mul_left x y z := by ext i; fin_cases i <;> simp
  mul_mul_right x y z := by ext i; fin_cases i <;> simp
  mul_self x := by
    ext i; fin_cases i
    · simp
    · simp
    · simp [mul_comm (x 1) (x 0), add_self_eq_zero]

@[simp, grind =] theorem heisenbergF2Alg_mul_apply (x y : Fin 3 → ZMod 2) (i : Fin 3) :
    heisenbergF2Alg.mul x y i = if i = 2 then x 0 * y 1 + x 1 * y 0 else 0 := rfl

/-- `BinaryAltAlgStr.WithAlg heisenbergF2Alg` is a nontrivial nilpotent ring of class two (and hence
also a nontrivial radical ring). -/
instance instIsNilpotentClassTwoHeisenbergF2 :
    IsNilpotentClassTwo (BinaryAltAlgStr.WithAlg heisenbergF2Alg) where
  exists_mul_ne_zero := by
    refine ⟨BinaryAltAlgStr.WithAlg.ofR ![1, 0, 0], BinaryAltAlgStr.WithAlg.ofR ![0, 1, 0], ?_⟩
    intro h
    have h2 : (BinaryAltAlgStr.WithAlg.ofR ![1, 0, 0] *
        BinaryAltAlgStr.WithAlg.ofR ![0, 1, 0] :
        BinaryAltAlgStr.WithAlg heisenbergF2Alg).toR 2 = 0 := by rw [h]; rfl
    simp [heisenbergF2Alg_mul_apply] at h2

/-- The annihilator of `heisenbergF2Alg` on $\mathbb{F}_2^3$ is spanned by $e_3 = (0, 0, 1)$. -/
theorem heisenbergF2Alg_annihilatorSubmodule :
    heisenbergF2Alg.annihilatorSubmodule =
      Submodule.span (ZMod 2) ({![0, 0, 1]} : Set (Fin 3 → ZMod 2)) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hx0 : x 0 = 0 := by simpa [heisenbergF2Alg_mul_apply] using congrFun (hx ![0, 1, 0]) 2
    have hx1 : x 1 = 0 := by simpa [heisenbergF2Alg_mul_apply] using congrFun (hx ![1, 0, 0]) 2
    refine Submodule.mem_span_singleton.mpr ⟨x 2, ?_⟩
    ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro _ rfl y; ext i; fin_cases i <;> simp [heisenbergF2Alg_mul_apply]

/-- The square subspace $R^2$ of `heisenbergF2Alg` on $\mathbb{F}_2^3$ is spanned by
$e_3 = (0, 0, 1)$. -/
theorem heisenbergF2Alg_squareSubmodule :
    heisenbergF2Alg.squareSubmodule =
      Submodule.span (ZMod 2) ({![0, 0, 1]} : Set (Fin 3 → ZMod 2)) := by
  refine le_antisymm
    (heisenbergF2Alg.squareSubmodule_le_annihilatorSubmodule.trans
      heisenbergF2Alg_annihilatorSubmodule.le)
    (Submodule.span_le.mpr ?_)
  rintro _ rfl
  have h12 : heisenbergF2Alg.mul ![1, 0, 0] ![0, 1, 0] = ![0, 0, 1] := by
    ext i; fin_cases i <;> decide
  rw [← h12]
  exact heisenbergF2Alg.mul_mem_squareSubmodule ![1, 0, 0] ![0, 1, 0]

/-- In `heisenbergF2Alg`, the annihilator and square subspaces coincide:
$\mathrm{Ann}(R) = R^2$. -/
theorem heisenbergF2Alg_annihilator_eq_square :
    heisenbergF2Alg.annihilatorSubmodule = heisenbergF2Alg.squareSubmodule := by
  rw [heisenbergF2Alg_annihilatorSubmodule, heisenbergF2Alg_squareSubmodule]

/-- Any binary alternating algebra structure `A` induces a binary bi-brace `A.toBinaryBiBraceStr`
via $x \circ y = x + y + x \cdot y$. -/
def BinaryAltAlgStr.toBinaryBiBraceStr {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    (A : BinaryAltAlgStr R) : BinaryBiBraceStr R where
  circ x y := x + y + A.mul x y
  circ_assoc x y z := by
    simp only [A.add_mul, A.mul_add, A.mul_mul_left, A.mul_mul_right, add_zero]; abel
  circ_self x := by rw [add_self_eq_zero, A.mul_self, add_zero]
  add_circ x y z := by
    simp only [A.add_mul]
    calc x + y + z + (A.mul x z + A.mul y z)
        = x + y + (z + z + z) + (A.mul x z + A.mul y z) := by
          rw [add_assoc z z z, add_self_eq_zero, add_zero]
      _ = x + z + A.mul x z + z + (y + z + A.mul y z) := by abel
  circ_add_right x y z := by
    simp only [A.add_mul, A.mul_add, A.mul_self, A.mul_mul_left, add_zero]
    calc x + y + A.mul x y + z
        = x + y + A.mul x y + z +
          ((z + z) + (A.mul x z + A.mul x z) + (A.mul z y + A.mul z y)) := by
          simp only [add_self_eq_zero, add_zero]
      _ = x + z + z + A.mul x z + (y + z) +
          (A.mul x y + A.mul x z + A.mul z y + A.mul z y) := by abel
  smul_circ δ x y := by
    fin_cases δ
    · change (0 : ZMod 2) • (x + y + A.mul x y) =
        x + (0 : ZMod 2) • y + A.mul x ((0 : ZMod 2) • y) + (0 + 1 : ZMod 2) • x
      rw [zero_smul, zero_smul, A.mul_zero, add_zero, add_zero, zero_add, one_smul,
        add_self_eq_zero]
    · change (1 : ZMod 2) • (x + y + A.mul x y) =
        x + (1 : ZMod 2) • y + A.mul x ((1 : ZMod 2) • y) + (1 + 1 : ZMod 2) • x
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [one_smul, one_smul, h11, zero_smul, add_zero]

@[simp, grind =] theorem BinaryAltAlgStr.toBinaryBiBraceStr_circ {R : Type*} [AddCommGroup R]
    [Module (ZMod 2) R] (A : BinaryAltAlgStr R) (x y : R) :
    A.toBinaryBiBraceStr.circ x y = x + y + A.mul x y := rfl

/-- Any binary bi-brace `s` induces a right-translation permutation
$\tau_y : x \mapsto x \circ y$. -/
def BinaryBiBraceStr.tauPerm {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    (s : BinaryBiBraceStr R) (y : R) : Equiv.Perm R where
  toFun x := s.circ x y
  invFun x := s.circ x y
  left_inv x := by dsimp only; rw [s.circ_assoc, s.circ_self, s.circ_zero]
  right_inv x := by dsimp only; rw [s.circ_assoc, s.circ_self, s.circ_zero]

@[simp, grind =] theorem BinaryBiBraceStr.tauPerm_apply {R : Type*} [AddCommGroup R]
    [Module (ZMod 2) R] (s : BinaryBiBraceStr R) (y x : R) :
    s.tauPerm y x = s.circ x y := rfl

/-- Any binary bi-brace `s` induces a dual-normalized elementary abelian regular subgroup
`s.toDualNormEARS`. -/
def BinaryBiBraceStr.toDualNormEARS {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    (s : BinaryBiBraceStr R) : DualNormEARS R where
  subgroup :=
    { carrier := {σ | ∃ y : R, σ = s.tauPerm y}
      one_mem' := ⟨0, by ext x; simp⟩
      mul_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩; refine ⟨s.circ z y, ?_⟩
        ext x; change s.circ (s.circ x z) y = s.circ x (s.circ z y); rw [s.circ_assoc]
      inv_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨y, rfl⟩ }
  le_agl := by
    rintro _ ⟨y, rfl⟩; refine ⟨s.lambdaMap y, y, fun x ↦ ?_⟩
    change s.circ x y = s.circ x y + y + y; rw [add_assoc, add_self_eq_zero, add_zero]
  isElemAbelian := by
    constructor
    · rintro ⟨_, ⟨y, rfl⟩⟩ ⟨_, ⟨z, rfl⟩⟩; apply Subtype.ext; ext x
      change s.circ (s.circ x z) y = s.circ (s.circ x y) z
      rw [s.circ_assoc, s.circ_assoc, s.circ_comm z y]
    · rintro ⟨_, ⟨y, rfl⟩⟩; apply Subtype.ext; ext x
      change s.circ (s.circ x y) y = x; rw [s.circ_assoc, s.circ_self, s.circ_zero]
  isRegular := by
    intro x y; refine ⟨⟨s.tauPerm (s.circ x y), ⟨_, rfl⟩⟩, ?_, ?_⟩
    · change s.circ x (s.circ x y) = y; rw [← s.circ_assoc, s.circ_self, s.zero_circ]
    · rintro ⟨σ, ⟨z, rfl⟩⟩ hz; apply Subtype.ext
      have hxz : s.circ x z = y := hz
      have hz_eq : z = s.circ x y := by rw [← hxz, ← s.circ_assoc, s.circ_self, s.zero_circ]
      rw [hz_eq]
  norm_by_add := by
    rintro _ ⟨k, rfl⟩; rw [Subgroup.mem_normalizer_iff]; intro σ
    have hconj : ∀ y : R, addTranslation k * s.tauPerm y * (addTranslation k)⁻¹ =
        s.tauPerm (y + s.mul k y) := by
      intro y; ext x
      have hinv : (addTranslation k)⁻¹ x = x + k := by
        rw [addTranslation_inv, addTranslation_apply, neg_eq_self]
      have h_lhs : (addTranslation k * s.tauPerm y * (addTranslation k)⁻¹) x =
          s.circ (x + k) y + k := by
        change addTranslation k ((s.tauPerm y) ((addTranslation k)⁻¹ x)) = s.circ (x + k) y + k
        rw [hinv, BinaryBiBraceStr.tauPerm_apply, addTranslation_apply]
      have hmain : s.circ (x + k) y + k = s.circ x (y + s.mul k y) := by
        rw [s.circ_eq_add_add_mul, s.circ_eq_add_add_mul, s.add_mul, s.mul_add, s.mul_mul_right,
          add_zero]
        calc x + k + y + (s.mul x y + s.mul k y) + k
            = x + y + s.mul k y + s.mul x y + (k + k) := by abel
          _ = x + (y + s.mul k y) + s.mul x y := by rw [add_self_eq_zero, add_zero]; abel
      rw [h_lhs, BinaryBiBraceStr.tauPerm_apply, hmain]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y + s.mul k y, hconj y⟩
    · rintro ⟨z, hz⟩; refine ⟨z + s.mul k z, ?_⟩
      have hkz : s.mul k (z + s.mul k z) = s.mul k z := by
        rw [s.mul_add, s.mul_mul_right, add_zero]
      have hconj2 := hconj (z + s.mul k z)
      rw [hkz, add_assoc, add_self_eq_zero, add_zero] at hconj2
      exact mul_left_cancel (mul_right_cancel (by rw [hz, hconj2]))

/-- The concrete binary bi-brace on $\mathbb{F}_2^3$ associated to `heisenbergF2Alg`. -/
def heisenbergF2Brace : BinaryBiBraceStr (Fin 3 → ZMod 2) := heisenbergF2Alg.toBinaryBiBraceStr
/-- The concrete dual-normalized elementary abelian regular subgroup of
$\mathrm{AGL}(\mathbb{F}_2^3)$ associated to `heisenbergF2Brace`. -/
def heisenbergF2EARS : DualNormEARS (Fin 3 → ZMod 2) := heisenbergF2Brace.toDualNormEARS

end ConcreteWitness
end Papers.arxiv_2404_09315
