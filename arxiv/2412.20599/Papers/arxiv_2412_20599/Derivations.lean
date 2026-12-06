module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bouzid Mosbahi, Ahmed Zahari, "An
   Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel Algebras",
   arXiv:2412.20599, https://arxiv.org/abs/2412.20599. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra

/-!
# Derivations and Multiplication Operators of Zinbiel Algebras

This module formalizes the definitions and structural results on derivations and left/right
multiplication operators of Zinbiel algebras from Section 2 of Mosbahi and Zahari,
*An Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel Algebras*
(`arXiv:2412.20599`).

## Main declarations

- `Papers.arxiv_2412_20599.leftMul`, `Papers.arxiv_2412_20599.rightMul`:
  left and right multiplication endomorphisms $L_u(v) = u \prec v$ and $R_u(v) = v \prec u$
  associated to an element $u$ of a `ZinbielAlgebra R A` (Definition 2.1).
- `Papers.arxiv_2412_20599.commBracket`:
  the commutator bracket $[u, v] = u \prec v - v \prec u$ on a Zinbiel algebra (Definition 2.2).
- `Papers.arxiv_2412_20599.IsZinbielDerivation`,
  `Papers.arxiv_2412_20599.derivationSubmodule`,
  `Papers.arxiv_2412_20599.derivationLieSubalgebra`:
  derivations of a Zinbiel algebra and their Lie subalgebra structure inside `Module.End R A`
  (Definition 2.3).
- `Papers.arxiv_2412_20599.isZinbielDerivation_iff_lie_leftMul`,
  `Papers.arxiv_2412_20599.isZinbielDerivation_iff_lie_rightMul`:
  characterization of Zinbiel derivations via commutation relations with $L_u$ and $R_u$
  (Proposition 2.4).
- `Papers.arxiv_2412_20599.IsZinbielDerivation.map_commBracket`:
  every derivation of a Zinbiel algebra is a derivation with respect to the commutator bracket
  (Theorem 2.5).
- `Papers.arxiv_2412_20599.rightMul_comp_rightMul`,
  `Papers.arxiv_2412_20599.lie_rightMul_rightMul`,
  `Papers.arxiv_2412_20599.rightMulLieSubalgebra`,
  `Papers.arxiv_2412_20599.IsTwoStepNilpotent`,
  `Papers.arxiv_2412_20599.isZinbielDerivation_leftMul_of_isTwoStepNilpotent`,
  `Papers.arxiv_2412_20599.isZinbielDerivation_rightMul_of_isTwoStepNilpotent`:
  algebraic identities and subalgebra closure of multiplication operators (Lemma 2.6).

## Source correspondence

- `main.tex`:
  - Definition 2.1 (`main.tex:149-160`): `ZinbielAlgebra` (from
    `PaperLib.RingTheory.RotaBaxter.Tridendriform`), `leftMul`, `rightMul`.
  - Definition 2.2 (`main.tex:162-180`): `ZinbielHom` (from
    `PaperLib.RingTheory.RotaBaxter.Tridendriform`), `commBracket`.
  - Definition 2.3 (`main.tex:182-190`): `IsZinbielDerivation`, `derivationSubmodule`,
    `derivationLieSubalgebra`.
  - Proposition 2.4 (`main.tex:192-236`): `isZinbielDerivation_iff_lie_leftMul`,
    `isZinbielDerivation_iff_lie_rightMul`.
  - Theorem 2.5 (`main.tex:239-280`): `IsZinbielDerivation.map_commBracket`.
  - Lemma 2.6 (`main.tex:283-314`): `rightMul_comp_rightMul`, `lie_rightMul_rightMul`,
    `rightMulLieSubalgebra`, `isZinbielDerivation_leftMul_of_isTwoStepNilpotent`,
    `isZinbielDerivation_rightMul_of_isTwoStepNilpotent`.

In Proposition 2.4 (`main.tex:196-197`), the commutator order is written $[L_u, L_d] = L_{d(u)}$
and $[R_u, R_d] = R_{d(u)}$ with $L_d, R_d$ denoting $d$; the exact identity is
$[d, L_u] = L_{d(u)}$ and $[d, R_u] = R_{d(u)}$ in `Module.End R A`. In Lemma 2.6
(`main.tex:283-314`), right multiplication operators satisfy
$R_u \circ R_v = R_{u \prec v + v \prec u}$ and $[R_u, R_v] = 0$ rather than $R_{[u, v]}$, and
$L_u, R_u$ are derivations in general only when three-fold products vanish; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_20599

attribute [local instance] LieRing.ofAssociativeRing

section Semiring

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Left multiplication operator $L_u : A \to_R A$, $v \mapsto u \prec v$, on a Zinbiel
algebra $Z$. -/
def leftMul (Z : ZinbielAlgebra R A) (u : A) : Module.End R A :=
  Z.prec u

theorem leftMul_def (Z : ZinbielAlgebra R A) (u : A) :
    leftMul Z u = Z.prec u := by rfl

@[simp] theorem leftMul_apply (Z : ZinbielAlgebra R A) (u v : A) :
    leftMul Z u v = Z.prec u v := by rfl

/-- Right multiplication operator $R_u : A \to_R A$, $v \mapsto v \prec u$, on a Zinbiel
algebra $Z$. -/
def rightMul (Z : ZinbielAlgebra R A) (u : A) : Module.End R A :=
  Z.prec.flip u

theorem rightMul_def (Z : ZinbielAlgebra R A) (u : A) :
    rightMul Z u = Z.prec.flip u := by rfl

@[simp] theorem rightMul_apply (Z : ZinbielAlgebra R A) (u v : A) :
    rightMul Z u v = Z.prec v u := by rfl

/-- The $R$-linear map sending $u \in A$ to the left multiplication operator $L_u$. -/
def leftMulLinear (Z : ZinbielAlgebra R A) : A →ₗ[R] Module.End R A :=
  Z.prec

@[simp] theorem leftMulLinear_apply (Z : ZinbielAlgebra R A) (u : A) :
    leftMulLinear Z u = leftMul Z u := by rfl

/-- The $R$-linear map sending $u \in A$ to the right multiplication operator $R_u$. -/
def rightMulLinear (Z : ZinbielAlgebra R A) : A →ₗ[R] Module.End R A :=
  Z.prec.flip

@[simp] theorem rightMulLinear_apply (Z : ZinbielAlgebra R A) (u : A) :
    rightMulLinear Z u = rightMul Z u := by rfl

/-- Predicate asserting that an $R$-linear endomorphism $d : A \to_R A$ is a derivation of the
Zinbiel algebra $Z$, i.e., $d(u \prec v) = d(u) \prec v + u \prec d(v)$ for all $u, v \in A$. -/
def IsZinbielDerivation (Z : ZinbielAlgebra R A) (d : Module.End R A) : Prop :=
  ∀ u v : A, d (Z.prec u v) = Z.prec (d u) v + Z.prec u (d v)

theorem isZinbielDerivation_def (Z : ZinbielAlgebra R A) (d : Module.End R A) :
    IsZinbielDerivation Z d = ∀ u v : A, d (Z.prec u v) = Z.prec (d u) v + Z.prec u (d v) := by
  rfl

@[simp] theorem isZinbielDerivation_iff {Z : ZinbielAlgebra R A} {d : Module.End R A} :
    IsZinbielDerivation Z d ↔ ∀ u v : A, d (Z.prec u v) = Z.prec (d u) v + Z.prec u (d v) :=
  Iff.rfl

theorem isZinbielDerivation_zero (Z : ZinbielAlgebra R A) :
    IsZinbielDerivation Z 0 := by
  intro u v
  simp

theorem IsZinbielDerivation.add {Z : ZinbielAlgebra R A} {d₁ d₂ : Module.End R A}
    (h₁ : IsZinbielDerivation Z d₁) (h₂ : IsZinbielDerivation Z d₂) :
    IsZinbielDerivation Z (d₁ + d₂) := by
  intro u v
  simp only [LinearMap.add_apply, h₁ u v, h₂ u v, map_add]
  abel

theorem IsZinbielDerivation.smul {Z : ZinbielAlgebra R A} {d : Module.End R A}
    (h : IsZinbielDerivation Z d) (c : R) :
    IsZinbielDerivation Z (c • d) := by
  intro u v
  simp only [LinearMap.smul_apply, h u v, map_smul, smul_add]

/-- The $R$-submodule of derivations of a Zinbiel algebra $Z$ inside `Module.End R A`. -/
def derivationSubmodule (Z : ZinbielAlgebra R A) : Submodule R (Module.End R A) where
  carrier := {d | IsZinbielDerivation Z d}
  zero_mem' := isZinbielDerivation_zero Z
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

@[simp] theorem mem_derivationSubmodule {Z : ZinbielAlgebra R A} {d : Module.End R A} :
    d ∈ derivationSubmodule Z ↔ IsZinbielDerivation Z d := Iff.rfl

/-- Composition of right multiplication operators on a Zinbiel algebra satisfies
$R_u \circ R_v = R_{u \prec v + v \prec u} = R_{Z.\mathrm{totalMul}\ u\ v}$. -/
theorem rightMul_comp_rightMul (Z : ZinbielAlgebra R A) (u v : A) :
    (rightMul Z u).comp (rightMul Z v) = rightMul Z (Z.totalMul u v) := by
  ext w
  simp only [LinearMap.comp_apply, rightMul_apply, ZinbielAlgebra.totalMul_apply]
  rw [Z.prec_prec w v u, add_comm (Z.prec v u) (Z.prec u v), map_add]

/-- Right multiplication operators on a Zinbiel algebra commute under composition:
$R_u \circ R_v = R_v \circ R_u$. -/
theorem rightMul_comp_comm (Z : ZinbielAlgebra R A) (u v : A) :
    (rightMul Z u).comp (rightMul Z v) = (rightMul Z v).comp (rightMul Z u) := by
  rw [rightMul_comp_rightMul, rightMul_comp_rightMul, Z.totalMul_comm u v]

/-- Predicate asserting that all three-fold Zinbiel products $(u \prec v) \prec w$ and
$u \prec (v \prec w)$ vanish (2-step nilpotency). -/
def IsTwoStepNilpotent (Z : ZinbielAlgebra R A) : Prop :=
  (∀ u v w : A, Z.prec (Z.prec u v) w = 0) ∧ (∀ u v w : A, Z.prec u (Z.prec v w) = 0)

theorem isTwoStepNilpotent_def (Z : ZinbielAlgebra R A) :
    IsTwoStepNilpotent Z =
      ((∀ u v w : A, Z.prec (Z.prec u v) w = 0) ∧ (∀ u v w : A, Z.prec u (Z.prec v w) = 0)) := by
  rfl

@[simp] theorem isTwoStepNilpotent_iff {Z : ZinbielAlgebra R A} :
    IsTwoStepNilpotent Z ↔
      (∀ u v w : A, Z.prec (Z.prec u v) w = 0) ∧ (∀ u v w : A, Z.prec u (Z.prec v w) = 0) :=
  Iff.rfl

/-- In a 2-step nilpotent Zinbiel algebra, every left multiplication operator $L_w$ is a
derivation. -/
theorem isZinbielDerivation_leftMul_of_isTwoStepNilpotent {Z : ZinbielAlgebra R A}
    (hZ : IsTwoStepNilpotent Z) (w : A) :
    IsZinbielDerivation Z (leftMul Z w) := by
  intro u v
  simp only [leftMul_apply, (isTwoStepNilpotent_iff.1 hZ).2 w u v,
    (isTwoStepNilpotent_iff.1 hZ).1 w u v, (isTwoStepNilpotent_iff.1 hZ).2 u w v, add_zero]

/-- In a 2-step nilpotent Zinbiel algebra, every right multiplication operator $R_w$ is a
derivation. -/
theorem isZinbielDerivation_rightMul_of_isTwoStepNilpotent {Z : ZinbielAlgebra R A}
    (hZ : IsTwoStepNilpotent Z) (w : A) :
    IsZinbielDerivation Z (rightMul Z w) := by
  intro u v
  simp only [rightMul_apply, (isTwoStepNilpotent_iff.1 hZ).1 u v w,
    (isTwoStepNilpotent_iff.1 hZ).1 u w v, (isTwoStepNilpotent_iff.1 hZ).2 u v w, add_zero]

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The commutator bracket $[u, v] = u \prec v - v \prec u$ on a Zinbiel algebra $Z$. -/
def commBracket (Z : ZinbielAlgebra R A) (u v : A) : A :=
  Z.prec u v - Z.prec v u

theorem commBracket_def (Z : ZinbielAlgebra R A) (u v : A) :
    commBracket Z u v = Z.prec u v - Z.prec v u := by rfl

@[simp] theorem commBracket_apply (Z : ZinbielAlgebra R A) (u v : A) :
    commBracket Z u v = Z.prec u v - Z.prec v u := by rfl

theorem commBracket_self (Z : ZinbielAlgebra R A) (u : A) :
    commBracket Z u u = 0 :=
  sub_self (Z.prec u u)

theorem commBracket_skew (Z : ZinbielAlgebra R A) (u v : A) :
    commBracket Z u v = -commBracket Z v u := by
  simp only [commBracket_apply, neg_sub]

/-- Bundled $R$-bilinear commutator bracket $[u, v] = u \prec v - v \prec u$ on $Z$. -/
def commBracketBilinear (Z : ZinbielAlgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  Z.prec - Z.prec.flip

@[simp] theorem commBracketBilinear_apply (Z : ZinbielAlgebra R A) (u v : A) :
    commBracketBilinear Z u v = commBracket Z u v := by rfl

/-- The commutator of two derivations of a Zinbiel algebra is again a derivation. -/
theorem IsZinbielDerivation.lie {Z : ZinbielAlgebra R A} {d₁ d₂ : Module.End R A}
    (h₁ : IsZinbielDerivation Z d₁) (h₂ : IsZinbielDerivation Z d₂) :
    IsZinbielDerivation Z ⁅d₁, d₂⁆ := by
  intro u v
  change d₁ (d₂ (Z.prec u v)) - d₂ (d₁ (Z.prec u v)) =
    Z.prec (d₁ (d₂ u) - d₂ (d₁ u)) v + Z.prec u (d₁ (d₂ v) - d₂ (d₁ v))
  rw [h₂ u v, h₁ u v, map_add, map_add, h₁ (d₂ u) v, h₁ u (d₂ v), h₂ (d₁ u) v, h₂ u (d₁ v)]
  simp only [map_sub, LinearMap.sub_apply]
  abel

/-- The Lie subalgebra $\mathrm{Der}(Z) \subseteq \mathrm{End}_R(A)$ of all derivations of a
Zinbiel algebra $Z$ under the commutator bracket $[d_1, d_2] = d_1 \circ d_2 - d_2 \circ d_1$. -/
def derivationLieSubalgebra (Z : ZinbielAlgebra R A) :
    LieSubalgebra R (Module.End R A) where
  toSubmodule := derivationSubmodule Z
  lie_mem' h₁ h₂ := h₁.lie h₂

@[simp] theorem mem_derivationLieSubalgebra {Z : ZinbielAlgebra R A} {d : Module.End R A} :
    d ∈ derivationLieSubalgebra Z ↔ IsZinbielDerivation Z d := Iff.rfl

@[simp] theorem toSubmodule_derivationLieSubalgebra (Z : ZinbielAlgebra R A) :
    (derivationLieSubalgebra Z).toSubmodule = derivationSubmodule Z := by rfl

/-- Characterization of Zinbiel derivations via left multiplication operators:
$d$ is a derivation of $Z$ if and only if $[d, L_u] = L_{d(u)}$ in $\mathrm{End}_R(A)$ for all
$u \in A$. -/
theorem isZinbielDerivation_iff_lie_leftMul (Z : ZinbielAlgebra R A) (d : Module.End R A) :
    IsZinbielDerivation Z d ↔ ∀ u : A, ⁅d, leftMul Z u⁆ = leftMul Z (d u) := by
  refine ⟨fun hd u ↦ ?_, fun h u v ↦ ?_⟩
  · ext v
    change d (Z.prec u v) - Z.prec u (d v) = Z.prec (d u) v
    rw [hd u v, add_sub_cancel_right]
  · have hv := DFunLike.congr_fun (h u) v
    change d (Z.prec u v) - Z.prec u (d v) = Z.prec (d u) v at hv
    exact eq_add_of_sub_eq hv

/-- Characterization of Zinbiel derivations via right multiplication operators:
$d$ is a derivation of $Z$ if and only if $[d, R_u] = R_{d(u)}$ in $\mathrm{End}_R(A)$ for all
$u \in A$. -/
theorem isZinbielDerivation_iff_lie_rightMul (Z : ZinbielAlgebra R A) (d : Module.End R A) :
    IsZinbielDerivation Z d ↔ ∀ u : A, ⁅d, rightMul Z u⁆ = rightMul Z (d u) := by
  refine ⟨fun hd u ↦ ?_, fun h u v ↦ ?_⟩
  · ext v
    change d (Z.prec v u) - Z.prec (d v) u = Z.prec v (d u)
    rw [hd v u, add_sub_cancel_left]
  · have hu := DFunLike.congr_fun (h v) u
    change d (Z.prec u v) - Z.prec (d u) v = Z.prec u (d v) at hu
    rw [add_comm]
    exact eq_add_of_sub_eq hu

/-- Every derivation $d$ of a Zinbiel algebra $Z$ is a derivation with respect to the
commutator bracket $[u, v] = u \prec v - v \prec u$, i.e.,
$d([u, v]) = [d(u), v] + [u, d(v)]$. -/
theorem IsZinbielDerivation.map_commBracket {Z : ZinbielAlgebra R A} {d : Module.End R A}
    (hd : IsZinbielDerivation Z d) (u v : A) :
    d (commBracket Z u v) = commBracket Z (d u) v + commBracket Z u (d v) := by
  simp only [commBracket_apply, map_sub, hd u v, hd v u]
  abel

/-- The commutator bracket of any two right multiplication operators on a Zinbiel algebra
vanishes: $[R_u, R_v] = 0$. -/
theorem lie_rightMul_rightMul (Z : ZinbielAlgebra R A) (u v : A) :
    ⁅rightMul Z u, rightMul Z v⁆ = 0 := by
  change (rightMul Z u).comp (rightMul Z v) - (rightMul Z v).comp (rightMul Z u) = 0
  rw [rightMul_comp_comm, sub_self]

/-- The set $R(A) = \{R_u \mid u \in A\}$ of right multiplication operators forms an abelian
Lie subalgebra of $\mathrm{End}_R(A)$. -/
def rightMulLieSubalgebra (Z : ZinbielAlgebra R A) : LieSubalgebra R (Module.End R A) where
  toSubmodule := LinearMap.range (rightMulLinear Z)
  lie_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    simp only [rightMulLinear_apply, lie_rightMul_rightMul]
    exact Submodule.zero_mem _

@[simp] theorem mem_rightMulLieSubalgebra {Z : ZinbielAlgebra R A} {f : Module.End R A} :
    f ∈ rightMulLieSubalgebra Z ↔ ∃ u : A, rightMul Z u = f := Iff.rfl

end Ring

end Papers.arxiv_2412_20599
