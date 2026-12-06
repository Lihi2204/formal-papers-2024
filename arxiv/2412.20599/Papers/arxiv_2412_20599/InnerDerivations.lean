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

public import Papers.arxiv_2412_20599.Derivations
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Inner Derivations, Annihilators, and Matrix Representation for Zinbiel Algebras

This module formalizes the definitions and structural results on inner derivations, annihilators,
and structure-constant matrix representations from Section 3 and the opening algorithm of Section 4
of Mosbahi and Zahari, *An Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel
Algebras* (`arXiv:2412.20599`).

## Main declarations

- `Papers.arxiv_2412_20599.innerAd`, `Papers.arxiv_2412_20599.adLeft`,
  `Papers.arxiv_2412_20599.innerAdSubmodule`:
  the adjoint endomorphisms $\mathrm{ad}_w(u) = u \prec w - w \prec u$ and
  $\mathrm{ad}^L_w(u) = w \prec u - u \prec w$, together with the inner derivation submodule
  $\mathrm{Inn}(Z)$ (Definition 3.1, Proposition 3.6).
- `Papers.arxiv_2412_20599.rightAnnihilator`,
  `Papers.arxiv_2412_20599.leftAnnihilator`,
  `Papers.arxiv_2412_20599.twoSidedAnnihilator`,
  `Papers.arxiv_2412_20599.commAnnihilator`:
  right, left, two-sided, and commutator annihilators of a Zinbiel algebra (Definition 3.2).
- `Papers.arxiv_2412_20599.rightAnnihilator_mul_right`,
  `Papers.arxiv_2412_20599.leftAnnihilator_mul_left`,
  `Papers.arxiv_2412_20599.leftAnnihilator_mul_right`,
  `Papers.arxiv_2412_20599.twoSidedAnnihilator_mul_right`,
  `Papers.arxiv_2412_20599.twoSidedAnnihilator_mul_left`,
  `Papers.arxiv_2412_20599.prec_mem_twoSidedAnnihilator_of_isTwoStepNilpotent`:
  ideal closure properties of annihilators in a Zinbiel algebra (Lemma 3.3).
- `Papers.arxiv_2412_20599.lie_derivation_innerAd`,
  `Papers.arxiv_2412_20599.lie_derivation_mem_innerAdSubmodule`,
  `Papers.arxiv_2412_20599.innerDerLieIdeal`,
  `Papers.arxiv_2412_20599.isZinbielDerivation_innerAd_iff`,
  `Papers.arxiv_2412_20599.isZinbielDerivation_innerAd_of_isTwoStepNilpotent`,
  `Papers.arxiv_2412_20599.innerAdSubmodule_le_derivationSubmodule_of_isTwoStepNilpotent`,
  `Papers.arxiv_2412_20599.lie_innerAd_innerAd_of_isTwoStepNilpotent`:
  adjoint stability under derivations, the Lie ideal $\mathrm{Inn}(Z) \cap \mathrm{Der}(Z)$,
  and characterization of when $\mathrm{ad}_w$ is a derivation (Lemma 3.4, Proposition 3.5).
- `Papers.arxiv_2412_20599.innerAd_sum`:
  linearity of inner derivations under $R$-linear combinations (Proposition 3.6).
- `Papers.arxiv_2412_20599.structureCoeff`,
  `Papers.arxiv_2412_20599.innerAd_toMatrix_apply`:
  matrix entries of $\mathrm{ad}_w$ in a finite basis in terms of structure constants
  (Section 4 algorithm, `main.tex:564`).
- `Papers.arxiv_2412_20599.finrank_innerAdSubmodule_le_pred_of_twoSidedAnnihilator_ne_bot`:
  dimension bound $\dim_K \mathrm{Inn}(Z) \le \dim_K A - 1$ whenever $Z$ has nontrivial
  two-sided annihilator (Corollary 4.7).

## Source correspondence

- `main.tex`:
  - Definition 3.1 (`main.tex:319-326`): `innerAd`, `innerAdSubmodule`.
  - Definition 3.2 (`main.tex:328-339`): `rightAnnihilator`, `leftAnnihilator`,
    `twoSidedAnnihilator`, `commAnnihilator`.
  - Lemma 3.3 (`main.tex:341-385`): `rightAnnihilator_mul_right`, `leftAnnihilator_mul_left`,
    `leftAnnihilator_mul_right`, `twoSidedAnnihilator_mul_right`,
    `twoSidedAnnihilator_mul_left`, `prec_mem_twoSidedAnnihilator_of_isTwoStepNilpotent`.
  - Lemma 3.4 (`main.tex:388-449`): `lie_derivation_innerAd`, `lie_derivation_mem_innerAdSubmodule`,
    `innerDerLieIdeal`, `lie_innerAd_innerAd_of_isTwoStepNilpotent`.
  - Proposition 3.5 (`main.tex:452-505`): `adLeft`, `isZinbielDerivation_innerAd_iff`,
    `isZinbielDerivation_innerAd_of_isTwoStepNilpotent`,
    `innerAdSubmodule_le_derivationSubmodule_of_isTwoStepNilpotent`.
  - Proposition 3.6 (`main.tex:508-538`): `innerAd_sum`.
  - Section 4 algorithm (`main.tex:543-567`): `structureCoeff`, `innerAd_toMatrix_apply`.

In Lemma 3.3 (`main.tex:341-385`), `leftAnnihilator` $\{u \mid \forall w,\, w \prec u = 0\}$
and `twoSidedAnnihilator` are unconditionally two-sided ideals, while `rightAnnihilator`
$\{u \mid \forall w,\, u \prec w = 0\}$ is unconditionally a right ideal but need not be closed
under left multiplication unless triple products vanish. In Lemma 3.4 (`main.tex:388-449`) and
Proposition 3.5 (`main.tex:452-505`), $[d, \mathrm{ad}_w] = \mathrm{ad}_{d(w)}$ holds
unconditionally for every derivation $d$ (so $\mathrm{Inn}(Z) \cap \mathrm{Der}(Z)$ is
unconditionally a Lie ideal of $\mathrm{Der}(Z)$), whereas $\mathrm{ad}_w$ is a Zinbiel
derivation and $[\mathrm{ad}_w, \mathrm{ad}_{w'}] = 0$ hold in general under 2-step nilpotency
(failing on $A_3^7$ and $A_4^1$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_20599

attribute [local instance] LieRing.ofAssociativeRing

section Ring

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The $R$-linear adjoint map $\mathrm{ad} : A \to_R \mathrm{End}_R(A)$ sending $w \in A$ to
$\mathrm{ad}_w(u) = u \prec w - w \prec u$ (Definition 3.1 and Section 4). -/
def innerAd (Z : ZinbielAlgebra R A) : A →ₗ[R] Module.End R A :=
  rightMulLinear Z - leftMulLinear Z

theorem innerAd_def (Z : ZinbielAlgebra R A) :
    innerAd Z = rightMulLinear Z - leftMulLinear Z := by rfl

@[simp] theorem innerAd_apply (Z : ZinbielAlgebra R A) (w u : A) :
    innerAd Z w u = Z.prec u w - Z.prec w u := by
  change (rightMulLinear Z - leftMulLinear Z) w u = Z.prec u w - Z.prec w u
  simp

theorem innerAd_eq_commBracket (Z : ZinbielAlgebra R A) (w u : A) :
    innerAd Z w u = commBracket Z u w := by
  simp

/-- The left-signed adjoint map $\mathrm{ad}^L : A \to_R \mathrm{End}_R(A)$ sending $w \in A$ to
$\mathrm{ad}^L_w(u) = w \prec u - u \prec w = -\mathrm{ad}_w(u)$ (Proposition 3.5). -/
def adLeft (Z : ZinbielAlgebra R A) : A →ₗ[R] Module.End R A :=
  leftMulLinear Z - rightMulLinear Z

theorem adLeft_def (Z : ZinbielAlgebra R A) :
    adLeft Z = leftMulLinear Z - rightMulLinear Z := by rfl

@[simp] theorem adLeft_apply (Z : ZinbielAlgebra R A) (w u : A) :
    adLeft Z w u = Z.prec w u - Z.prec u w := by
  change (leftMulLinear Z - rightMulLinear Z) w u = Z.prec w u - Z.prec u w
  simp

theorem adLeft_eq_neg_innerAd (Z : ZinbielAlgebra R A) (w : A) :
    adLeft Z w = -innerAd Z w := by
  ext u
  simp [neg_sub]

/-- The $R$-submodule $\mathrm{Inn}(Z) = \{\mathrm{ad}_w \mid w \in A\} \subseteq \mathrm{End}_R(A)$
of inner derivations of a Zinbiel algebra $Z$. -/
def innerAdSubmodule (Z : ZinbielAlgebra R A) : Submodule R (Module.End R A) :=
  LinearMap.range (innerAd Z)

theorem innerAdSubmodule_def (Z : ZinbielAlgebra R A) :
    innerAdSubmodule Z = LinearMap.range (innerAd Z) := by rfl

@[simp] theorem mem_innerAdSubmodule {Z : ZinbielAlgebra R A} {f : Module.End R A} :
    f ∈ innerAdSubmodule Z ↔ ∃ w : A, innerAd Z w = f := Iff.rfl

theorem range_adLeft_eq_innerAdSubmodule (Z : ZinbielAlgebra R A) :
    LinearMap.range (adLeft Z) = innerAdSubmodule Z := by
  rw [innerAdSubmodule_def]
  ext f
  simp only [LinearMap.mem_range, adLeft_eq_neg_innerAd]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨-w, by simpa using hw⟩, fun ⟨w, hw⟩ ↦ ⟨-w, by simpa using hw⟩⟩

/-- Right annihilator $\mathrm{Ann}_R(Z) = \{u \in A \mid \forall w \in A,\, u \prec w = 0\}$
of a Zinbiel algebra $Z$ (Definition 3.2, `main.tex:351`). -/
def rightAnnihilator (Z : ZinbielAlgebra R A) : Submodule R A where
  carrier := {u | ∀ w : A, Z.prec u w = 0}
  zero_mem' w := by simp
  add_mem' hu hv w := by simp [hu w, hv w]
  smul_mem' c _ hu w := by simp [hu w]

@[simp] theorem mem_rightAnnihilator {Z : ZinbielAlgebra R A} {u : A} :
    u ∈ rightAnnihilator Z ↔ ∀ w : A, Z.prec u w = 0 := Iff.rfl

/-- Left annihilator $\mathrm{Ann}_L(Z) = \{u \in A \mid \forall w \in A,\, w \prec u = 0\}$
of a Zinbiel algebra $Z$ (Definition 3.2, `main.tex:361`). -/
def leftAnnihilator (Z : ZinbielAlgebra R A) : Submodule R A where
  carrier := {u | ∀ w : A, Z.prec w u = 0}
  zero_mem' w := by simp
  add_mem' hu hv w := by simp [hu w, hv w]
  smul_mem' c _ hu w := by simp [hu w]

@[simp] theorem mem_leftAnnihilator {Z : ZinbielAlgebra R A} {u : A} :
    u ∈ leftAnnihilator Z ↔ ∀ w : A, Z.prec w u = 0 := Iff.rfl

/-- Two-sided annihilator $\mathrm{Ann}(Z) = \mathrm{Ann}_R(Z) \cap \mathrm{Ann}_L(Z)$ of a
Zinbiel algebra $Z$. -/
def twoSidedAnnihilator (Z : ZinbielAlgebra R A) : Submodule R A :=
  rightAnnihilator Z ⊓ leftAnnihilator Z

@[simp] theorem mem_twoSidedAnnihilator {Z : ZinbielAlgebra R A} {u : A} :
    u ∈ twoSidedAnnihilator Z ↔ (∀ w : A, Z.prec u w = 0) ∧ (∀ w : A, Z.prec w u = 0) :=
  Iff.rfl

/-- Commutator annihilator $\{u \in A \mid \forall a \in A,\, [a, u] = 0\} = \ker(\mathrm{ad})$
of a Zinbiel algebra $Z$ (Definition 3.2, `main.tex:338`). -/
def commAnnihilator (Z : ZinbielAlgebra R A) : Submodule R A :=
  LinearMap.ker (innerAd Z)

@[simp] theorem mem_commAnnihilator {Z : ZinbielAlgebra R A} {u : A} :
    u ∈ commAnnihilator Z ↔ ∀ a : A, commBracket Z a u = 0 := by
  simp [commAnnihilator, LinearMap.ext_iff, commBracket_apply]

theorem twoSidedAnnihilator_le_commAnnihilator (Z : ZinbielAlgebra R A) :
    twoSidedAnnihilator Z ≤ commAnnihilator Z := by
  intro u hu
  rw [mem_commAnnihilator]
  intro a
  simp only [commBracket_apply, hu.1 a, hu.2 a, sub_self]

/-- The right annihilator $\mathrm{Ann}_R(Z)$ is closed under right Zinbiel multiplication
(Lemma 3.3, right-ideal closure). -/
theorem rightAnnihilator_mul_right {Z : ZinbielAlgebra R A} {u : A}
    (hu : u ∈ rightAnnihilator Z) (v : A) :
    Z.prec u v ∈ rightAnnihilator Z := by
  rw [hu v]
  exact (rightAnnihilator Z).zero_mem

/-- The left annihilator $\mathrm{Ann}_L(Z) = \{u \mid \forall w,\, w \prec u = 0\}$ is closed
under left Zinbiel multiplication (Lemma 3.3). -/
theorem leftAnnihilator_mul_left {Z : ZinbielAlgebra R A} {u : A}
    (hu : u ∈ leftAnnihilator Z) (v : A) :
    Z.prec v u ∈ leftAnnihilator Z := by
  rw [hu v]
  exact (leftAnnihilator Z).zero_mem

/-- The left annihilator $\mathrm{Ann}_L(Z) = \{u \mid \forall w,\, w \prec u = 0\}$ is
unconditionally closed under right Zinbiel multiplication, hence is always a two-sided ideal
(Lemma 3.3): $w \prec (u \prec v) = (w \prec u) \prec v - w \prec (v \prec u) = 0$. -/
theorem leftAnnihilator_mul_right {Z : ZinbielAlgebra R A} {u : A}
    (hu : u ∈ leftAnnihilator Z) (v : A) :
    Z.prec u v ∈ leftAnnihilator Z := by
  intro w
  have h := Z.prec_prec w u v
  rw [hu w, map_zero, LinearMap.zero_apply, hu v, add_zero] at h
  exact h.symm

/-- The two-sided annihilator $\mathrm{Ann}(Z)$ is closed under both left and right Zinbiel
multiplication (Lemma 3.3, two-sided ideal closure). -/
theorem twoSidedAnnihilator_mul_right {Z : ZinbielAlgebra R A} {u : A}
    (hu : u ∈ twoSidedAnnihilator Z) (v : A) :
    Z.prec u v ∈ twoSidedAnnihilator Z := by
  rw [hu.1 v]
  exact (twoSidedAnnihilator Z).zero_mem

/-- The two-sided annihilator $\mathrm{Ann}(Z)$ is closed under left Zinbiel multiplication. -/
theorem twoSidedAnnihilator_mul_left {Z : ZinbielAlgebra R A} {u : A}
    (hu : u ∈ twoSidedAnnihilator Z) (v : A) :
    Z.prec v u ∈ twoSidedAnnihilator Z := by
  rw [hu.2 v]
  exact (twoSidedAnnihilator Z).zero_mem

/-- In a 2-step nilpotent Zinbiel algebra, every product $u \prec v$ lies in the two-sided
annihilator $\mathrm{Ann}(Z)$, so in particular $\mathrm{Ann}_R(Z)$ is a two-sided ideal. -/
theorem prec_mem_twoSidedAnnihilator_of_isTwoStepNilpotent {Z : ZinbielAlgebra R A}
    (hZ : IsTwoStepNilpotent Z) (u v : A) :
    Z.prec u v ∈ twoSidedAnnihilator Z :=
  ⟨fun w ↦ (isTwoStepNilpotent_iff.1 hZ).1 u v w, fun w ↦ (isTwoStepNilpotent_iff.1 hZ).2 w u v⟩

/-- For every derivation $d$ of a Zinbiel algebra $Z$ and every $w \in A$, the commutator in
$\mathrm{End}_R(A)$ satisfies $[d, \mathrm{ad}_w] = \mathrm{ad}_{d(w)}$ (Lemma 3.4). -/
theorem lie_derivation_innerAd {Z : ZinbielAlgebra R A} {d : Module.End R A}
    (hd : IsZinbielDerivation Z d) (w : A) :
    ⁅d, innerAd Z w⁆ = innerAd Z (d w) := by
  ext u
  change d (innerAd Z w u) - innerAd Z w (d u) = innerAd Z (d w) u
  simp only [innerAd_eq_commBracket, hd.map_commBracket u w, add_sub_cancel_left]

/-- For every derivation $d$ of $Z$ and every $w \in A$,
$[d, \mathrm{ad}^L_w] = \mathrm{ad}^L_{d(w)}$. -/
theorem lie_derivation_adLeft {Z : ZinbielAlgebra R A} {d : Module.End R A}
    (hd : IsZinbielDerivation Z d) (w : A) :
    ⁅d, adLeft Z w⁆ = adLeft Z (d w) := by
  simp only [adLeft_eq_neg_innerAd, lie_neg, lie_derivation_innerAd hd]

/-- The submodule $\mathrm{Inn}(Z)$ is stable under the adjoint action $[d, -]$ of every
derivation $d \in \mathrm{Der}(Z)$ (Lemma 3.4). -/
theorem lie_derivation_mem_innerAdSubmodule {Z : ZinbielAlgebra R A} {d f : Module.End R A}
    (hd : IsZinbielDerivation Z d) (hf : f ∈ innerAdSubmodule Z) :
    ⁅d, f⁆ ∈ innerAdSubmodule Z := by
  rcases mem_innerAdSubmodule.1 hf with ⟨w, rfl⟩
  exact mem_innerAdSubmodule.2 ⟨d w, (lie_derivation_innerAd hd w).symm⟩

/-- Exact characterization of when $\mathrm{ad}_w$ is a derivation of a Zinbiel algebra $Z$
(Proposition 3.5). -/
theorem isZinbielDerivation_innerAd_iff (Z : ZinbielAlgebra R A) (w : A) :
    IsZinbielDerivation Z (innerAd Z w) ↔
      ∀ u v : A, Z.prec (Z.prec u v) w - Z.prec w (Z.prec u v) =
        Z.prec (Z.prec u w - Z.prec w u) v + Z.prec u (Z.prec v w - Z.prec w v) := by
  simp [isZinbielDerivation_iff]

/-- In a 2-step nilpotent Zinbiel algebra, $\mathrm{ad}_w$ is a Zinbiel derivation for every
$w \in A$ (Proposition 3.5). -/
theorem isZinbielDerivation_innerAd_of_isTwoStepNilpotent {Z : ZinbielAlgebra R A}
    (hZ : IsTwoStepNilpotent Z) (w : A) :
    IsZinbielDerivation Z (innerAd Z w) := by
  rw [isZinbielDerivation_iff]
  intro u v
  rcases isTwoStepNilpotent_iff.1 hZ with ⟨h1, h2⟩
  simp only [innerAd_apply, map_sub, LinearMap.sub_apply, h1 u v w, h2 w u v,
    h1 u w v, h1 w u v, h2 u v w, h2 u w v, sub_self, add_zero]

/-- In a 2-step nilpotent Zinbiel algebra, every element of $\mathrm{Inn}(Z)$ is a Zinbiel
derivation, i.e., $\mathrm{Inn}(Z) \subseteq \mathrm{Der}(Z)$ (Proposition 3.5). -/
theorem innerAdSubmodule_le_derivationSubmodule_of_isTwoStepNilpotent {Z : ZinbielAlgebra R A}
    (hZ : IsTwoStepNilpotent Z) :
    innerAdSubmodule Z ≤ derivationSubmodule Z := by
  rintro _ ⟨w, rfl⟩
  exact mem_derivationSubmodule.2 (isZinbielDerivation_innerAd_of_isTwoStepNilpotent hZ w)

/-- In a 2-step nilpotent Zinbiel algebra, any two inner derivations commute under the Lie
bracket: $[\mathrm{ad}_w, \mathrm{ad}_{w'}] = 0$ (Lemma 3.4). -/
theorem lie_innerAd_innerAd_of_isTwoStepNilpotent {Z : ZinbielAlgebra R A}
    (hZ : IsTwoStepNilpotent Z) (w w' : A) :
    ⁅innerAd Z w, innerAd Z w'⁆ = 0 := by
  rcases isTwoStepNilpotent_iff.1 hZ with ⟨h1, h2⟩
  ext u
  change innerAd Z w (innerAd Z w' u) - innerAd Z w' (innerAd Z w u) = 0
  simp only [innerAd_apply, map_sub, h1 u w' w, h1 w' u w,
    h2 w u w', h2 w w' u, h1 u w w', h1 w u w', h2 w' u w, h2 w' w u, sub_self]

/-- The intersection $\mathrm{Inn}(Z) \cap \mathrm{Der}(Z)$ is unconditionally a Lie ideal of
the derivation Lie algebra $\mathrm{Der}(Z)$ (Lemma 3.4). When $Z$ is 2-step nilpotent,
`innerAdSubmodule_le_derivationSubmodule_of_isTwoStepNilpotent` shows this ideal equals
$\mathrm{Inn}(Z)$. -/
def innerDerLieIdeal (Z : ZinbielAlgebra R A) :
    LieIdeal R (derivationLieSubalgebra Z) where
  carrier := {d | (d : Module.End R A) ∈ innerAdSubmodule Z}
  zero_mem' := Submodule.zero_mem (innerAdSubmodule Z)
  add_mem' h₁ h₂ := (innerAdSubmodule Z).add_mem h₁ h₂
  smul_mem' c _ h := (innerAdSubmodule Z).smul_mem c h
  lie_mem {d _} hf := lie_derivation_mem_innerAdSubmodule (mem_derivationLieSubalgebra.1 d.2) hf

@[simp] theorem mem_innerDerLieIdeal {Z : ZinbielAlgebra R A}
    {d : derivationLieSubalgebra Z} :
    d ∈ innerDerLieIdeal Z ↔ (d : Module.End R A) ∈ innerAdSubmodule Z := Iff.rfl

/-- Any finite $R$-linear combination of inner derivations of a Zinbiel algebra $Z$ is again an
inner derivation (Proposition 3.6). -/
theorem innerAd_sum {ι : Type*} (Z : ZinbielAlgebra R A) (s : Finset ι)
    (α : ι → R) (w : ι → A) :
    (∑ i ∈ s, α i • innerAd Z (w i)) = innerAd Z (∑ i ∈ s, α i • w i) := by
  simp only [map_sum, map_smul]

section BasisMatrix

variable {n : ℕ}

/-- Structure constants $\gamma_{it}^j \in R$ of a Zinbiel algebra $Z$ with respect to a basis
$b = \{e_1, \dots, e_n\}$, defined by $e_i \prec e_t = \sum_{j} \gamma_{it}^j e_j$. -/
noncomputable def structureCoeff (Z : ZinbielAlgebra R A) (b : Module.Basis (Fin n) R A)
    (i t j : Fin n) : R :=
  b.repr (Z.prec (b i) (b t)) j

theorem structureCoeff_def (Z : ZinbielAlgebra R A) (b : Module.Basis (Fin n) R A)
    (i t j : Fin n) :
    structureCoeff Z b i t j = b.repr (Z.prec (b i) (b t)) j := by rfl

/-- Matrix representation of $\mathrm{ad}_w$ in a finite basis $b = \{e_1, \dots, e_n\}$ in
terms of the structure constants $\gamma_{it}^j$ and coordinates $a_t$ of $w$
(Section 4 algorithm, `main.tex:564`):
$$(\mathrm{ad}_w)_{ji} = \sum_{t=1}^n a_t \gamma_{it}^j - \sum_{t=1}^n a_t \gamma_{ti}^j.$$ -/
theorem innerAd_toMatrix_apply (Z : ZinbielAlgebra R A) (b : Module.Basis (Fin n) R A)
    (w : A) (j i : Fin n) :
    LinearMap.toMatrix b b (innerAd Z w) j i =
      ∑ t : Fin n, b.repr w t * structureCoeff Z b i t j -
        ∑ t : Fin n, b.repr w t * structureCoeff Z b t i j := by
  rw [LinearMap.toMatrix_apply, innerAd_apply, map_sub, Finsupp.sub_apply]
  have hw : w = ∑ t : Fin n, b.repr w t • b t := (b.sum_repr w).symm
  congr 1
  · change b.coord j (Z.prec (b i) w) = _
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, structureCoeff_def]
  · change b.coord j (Z.prec.flip (b i) w) = _
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, LinearMap.flip_apply,
      structureCoeff_def]

end BasisMatrix

end Ring

section Field

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Rank-nullity identity $\dim_K \mathrm{Inn}(Z) + \dim_K \ker(\mathrm{ad}) = \dim_K A$ for a
finite-dimensional Zinbiel algebra $Z$ over a field $K$. -/
theorem finrank_innerAdSubmodule_add_finrank_ker [FiniteDimensional K A]
    (Z : ZinbielAlgebra K A) :
    Module.finrank K (innerAdSubmodule Z) + Module.finrank K (LinearMap.ker (innerAd Z)) =
      Module.finrank K A :=
  LinearMap.finrank_range_add_finrank_ker (innerAd Z)

/-- If $\ker(\mathrm{ad}) \ne \{0\}$, then $\dim_K \mathrm{Inn}(Z) \le \dim_K A - 1$. -/
theorem finrank_innerAdSubmodule_le_pred_of_ker_ne_bot [FiniteDimensional K A]
    (Z : ZinbielAlgebra K A) (hker : LinearMap.ker (innerAd Z) ≠ ⊥) :
    Module.finrank K (innerAdSubmodule Z) ≤ Module.finrank K A - 1 := by
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hpos : 0 < Module.finrank K (LinearMap.ker (innerAd Z)) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, hx⟩, Subtype.coe_ne_coe.1 hne⟩
  have hrk := finrank_innerAdSubmodule_add_finrank_ker Z
  omega

/-- If a finite-dimensional Zinbiel algebra $Z$ has a nonzero two-sided annihilator
$\mathrm{Ann}(Z) \ne \{0\}$, then $\dim_K \mathrm{Inn}(Z) \le \dim_K A - 1$. -/
theorem finrank_innerAdSubmodule_le_pred_of_twoSidedAnnihilator_ne_bot [FiniteDimensional K A]
    (Z : ZinbielAlgebra K A) (hann : twoSidedAnnihilator Z ≠ ⊥) :
    Module.finrank K (innerAdSubmodule Z) ≤ Module.finrank K A - 1 := by
  refine finrank_innerAdSubmodule_le_pred_of_ker_ne_bot Z fun hker ↦ hann ?_
  rw [eq_bot_iff] at hker ⊢
  exact (twoSidedAnnihilator_le_commAnnihilator Z).trans hker

end Field

end Papers.arxiv_2412_20599
