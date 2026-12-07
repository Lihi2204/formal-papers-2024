module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín García, Alberto G.
   Raggi-Cárdenas, "On fibered Burnside rings, fiber change maps and cyclic fiber groups",
   arXiv:2406.14513, https://arxiv.org/abs/2406.14513v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Abelianization.ExponentResidual
public import PaperLib.GroupTheory.Abelianization.TorsionDuality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Section 1: Abelianization and $n$-Torsion

This module formalizes Section 1 of Benjamín García and Alberto G. Raggi-Cárdenas,
*On fibered Burnside rings, fiber change maps and cyclic fiber groups* (`arXiv:2406.14513`):

1. The $n$-torsion subgroup $A_n = \{a \in A \mid a^n = 1\}$ of an abelian group $A$, $n$-torsion
   groups ($A_n = A$), closure under quotients and products, and the minimal normal subgroup
   $G^{[n]} \trianglelefteq G$ with $n$-torsion abelian quotient $G / G^{[n]}$, constructed as
   $\langle G', \{g^n \mid g \in G\} \rangle$, together with its universal property.
2. **Lemma 1.1 (`lemma1`)**: Basic properties of $G^{[n]}$ for a finite group $G$ and
   $m, n \in \mathbb{N}$: $G^{[\exp(G)]} = G'$ and $G^{[1]} = G$, antitonicity under divisibility,
   monotonicity under subgroup inclusion, compatibility with abelianization
   $(G / G')^{[n]} = G^{[n]} / G'$, and reduction
   $G^{[n]} = G^{[\gcd(n, \exp(G))]} = G^{[\gcd(n, \exp(G / G'))]}$.
3. **Lemma 1.2 (`lemma2`)**: Natural isomorphisms
   $\mathrm{Hom}(G, A)_n \cong \mathrm{Hom}(G, A_n) \cong \mathrm{Hom}(G / G^{[n]}, A_n)
   \cong \mathrm{Hom}(G / G^{[n]}, A)$.
4. **Lemma 1.3 (`lemma3`)**: Pontryagin duality identifications for finite groups $G$ and
   $n \ge 1$: $\mathrm{Hom}(G, C_n) \cong G / G^{[n]}$,
   $\mathrm{Hom}(\mathrm{Hom}(G, C_n), \mathbb{C}^\times) \cong G / G^{[n]}$, and
   $\mathrm{Hom}(\mathrm{Hom}(G, \mathbb{K}^\times), \mathbb{C}^\times) \cong G / G^{[n]}$ for any
   field $\mathbb{K}$ with $n = |(\mathbb{K}^\times)_{\exp(G / G')}|$.

## Main declarations

- `nTorsion`, `IsNTorsionGroup`, `exponentResidual`, `exponentResidual_universal`: Section 1
  definitions and universal property of $G / G^{[n]}$.
- `lemma1_part1`, `lemma1_part2`, `lemma1_part3`, `lemma1_part4`, `lemma1_part5`, `lemma1`:
  the five assertions of Lemma 1.1 (`\thlabel{lemma1}`).
- `lemma2_iso1`, `lemma2_iso2`, `lemma2_iso3`, `lemma2_comp`: the natural isomorphisms of
  Lemma 1.2.
- `lemma3_part1`, `lemma3_part2`, `lemma3_part2_naturality`, `lemma3_part3`: the three
  Pontryagin duality isomorphisms of Lemma 1.3.

## Source correspondence

- `main.tex` (`\S 1`, lines 131–174):
  - Paragraph 1 (line 133): `nTorsion`, `IsNTorsionGroup`, `isNTorsionGroup_quotient`,
    `isNTorsionGroup_pi`.
  - Paragraph 2 (line 135): `exponentResidual`, `exponentResidual_eq_closure`,
    `exponentResidual_minimal_normal`, `exponentResidual_universal`.
  - Lemma 1.1 (`\thlabel{lemma1}`, lines 137–151): `lemma1_part1`, `lemma1_part2`,
    `lemma1_part3`, `lemma1_part4`, `lemma1_part5`, `lemma1`.
  - Lemma 1.2 (lines 153–159): `lemma2_iso1`, `lemma2_iso2`, `lemma2_iso3`, `lemma2_comp`.
  - Lemma 1.3 (lines 163–173): `lemma3_part1`, `lemma3_part2`, `lemma3_part3`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped commutatorElement

namespace Papers.arxiv_2406_14513

/-! ### 1. $n$-Torsion Subgroups and Exponent Residuals $G^{[n]}$ -/

section TorsionAndResidual

/-- The $n$-torsion subgroup $A_n = \{a \in A \mid a^n = 1\}$ of an abelian group $A$. -/
abbrev nTorsion (A : Type*) [CommGroup A] (n : ℕ) : Subgroup A :=
  Subgroup.nTorsion A n

/-- An abelian group $A$ is an $n$-torsion group if $A_n = A$. -/
def IsNTorsionGroup (A : Type*) [CommGroup A] (n : ℕ) : Prop :=
  Subgroup.nTorsion A n = ⊤

/-- Unfolding lemma for `IsNTorsionGroup`. -/
lemma isNTorsionGroup_def (A : Type*) [CommGroup A] (n : ℕ) :
    IsNTorsionGroup A n = (Subgroup.nTorsion A n = ⊤) := rfl

/-- Elementwise characterization of `IsNTorsionGroup A n`. -/
@[simp, grind =]
lemma isNTorsionGroup_iff {A : Type*} [CommGroup A] {n : ℕ} :
    IsNTorsionGroup A n ↔ ∀ a : A, a ^ n = 1 :=
  Subgroup.nTorsion_eq_top_iff A

/-- Any quotient of an $n$-torsion abelian group is an $n$-torsion abelian group. -/
theorem isNTorsionGroup_quotient {A : Type*} [CommGroup A] {n : ℕ}
    (hA : IsNTorsionGroup A n) (N : Subgroup A) : IsNTorsionGroup (A ⧸ N) n :=
  Subgroup.nTorsion_quotient_eq_top N hA

/-- Any product of $n$-torsion abelian groups is an $n$-torsion abelian group. -/
theorem isNTorsionGroup_pi {ι : Type*} {A : ι → Type*} [∀ i, CommGroup (A i)] {n : ℕ}
    (hA : ∀ i, IsNTorsionGroup (A i) n) : IsNTorsionGroup (∀ i, A i) n := by
  rw [isNTorsionGroup_iff]
  intro f; ext i; exact isNTorsionGroup_iff.mp (hA i) (f i)

/-- The minimal normal subgroup $G^{[n]} \trianglelefteq G$ such that $G / G^{[n]}$ is an
$n$-torsion abelian group, constructed as $\langle G', \{g^n \mid g \in G\} \rangle$. -/
abbrev exponentResidual (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  Subgroup.exponentResidual G n

/-- Explicit generation $G^{[n]} = [G, G] \vee \langle g^n \mid g \in G \rangle$. -/
theorem exponentResidual_eq_closure (G : Type*) [Group G] (n : ℕ) :
    Subgroup.exponentResidual G n =
      _root_.commutator G ⊔ Subgroup.closure (Set.range (· ^ n : G → G)) :=
  Subgroup.exponentResidual_def G n

/-- Minimality characterization: a normal subgroup $N \trianglelefteq G$ satisfies $G^{[n]} \le N$
if and only if $G / N$ is commutative and $n$-torsion. -/
theorem exponentResidual_minimal_normal {G : Type*} [Group G] (n : ℕ)
    (N : Subgroup G) [N.Normal] :
    Subgroup.exponentResidual G n ≤ N ↔ IsMulCommutative (G ⧸ N) ∧ ∀ q : G ⧸ N, q ^ n = 1 :=
  Subgroup.exponentResidual_le_iff_of_normal

/-- Universal property of $G / G^{[n]}$: every group homomorphism $\phi : G \to^* A$ into an
$n$-torsion abelian group $A$ factors uniquely through $\pi : G \twoheadrightarrow G / G^{[n]}$. -/
theorem exponentResidual_universal {G A : Type*} [Group G] [CommGroup A] {n : ℕ}
    (hA : IsNTorsionGroup A n) (φ : G →* A) :
    ∃! ψ : (G ⧸ Subgroup.exponentResidual G n) →* A,
      ψ.comp (QuotientGroup.mk' (Subgroup.exponentResidual G n)) = φ := by
  have hker : Subgroup.exponentResidual G n ≤ φ.ker :=
    (Subgroup.exponentResidual_le_ker_iff φ).mpr fun g ↦ isNTorsionGroup_iff.mp hA (φ g)
  refine ⟨QuotientGroup.lift (Subgroup.exponentResidual G n) φ hker, ?_, ?_⟩
  · ext g; rfl
  · intro ψ hψ
    ext g
    exact DFunLike.congr_fun hψ g

end TorsionAndResidual

/-! ### 2. Lemma 1.1 (`\thlabel{lemma1}`) -/

section Lemma1

variable (G : Type*) [Group G]

/-- **Lemma 1.1 (1)**: For a group $G$, $G^{[\exp(G)]} = G'$ and $G^{[1]} = G$. -/
theorem lemma1_part1 :
    Subgroup.exponentResidual G (Monoid.exponent G) = _root_.commutator G ∧
      Subgroup.exponentResidual G 1 = ⊤ :=
  ⟨Subgroup.exponentResidual_exponent G, Subgroup.exponentResidual_one G⟩

/-- **Lemma 1.1 (2)**: If $n \mid m$, then $G^{[m]} \le G^{[n]}$. -/
theorem lemma1_part2 {n m : ℕ} (hnm : n ∣ m) :
    Subgroup.exponentResidual G m ≤ Subgroup.exponentResidual G n :=
  Subgroup.exponentResidual_antitone_dvd G hnm

/-- **Lemma 1.1 (3)**: If $H \le G$, then $H^{[n]} \le G^{[n]}$ (via canonical embedding of $H$
into $G$). -/
theorem lemma1_part3 (H : Subgroup G) (n : ℕ) :
    (Subgroup.exponentResidual H n).map H.subtype ≤ Subgroup.exponentResidual G n :=
  Subgroup.exponentResidual_mono H n

/-- **Lemma 1.1 (4)**: $(G / G')^{[n]} = G^{[n]} / G'$. -/
theorem lemma1_part4 (n : ℕ) :
    Subgroup.exponentResidual (G ⧸ _root_.commutator G) n =
      (Subgroup.exponentResidual G n).map (QuotientGroup.mk' (_root_.commutator G)) :=
  (Subgroup.map_mk'_exponentResidual (_root_.commutator G) n).symm

/-- **Lemma 1.1 (5)**: $G^{[n]} = G^{[n']} = G^{[n'']}$, where $n' = \gcd(n, \exp(G))$ and
$n'' = \gcd(n, \exp(G / G'))$. -/
theorem lemma1_part5 (n : ℕ) :
    Subgroup.exponentResidual G n = Subgroup.exponentResidual G (n.gcd (Monoid.exponent G)) ∧
      Subgroup.exponentResidual G n =
        Subgroup.exponentResidual G (n.gcd (Monoid.exponent (Group.Abelianization G))) :=
  ⟨(Subgroup.exponentResidual_gcd_exponent G n).symm,
   (Subgroup.exponentResidual_gcd_exponent_abelianization G n).symm⟩

/-- Combined statement of **Lemma 1.1 (`\thlabel{lemma1}`)**. -/
theorem lemma1 (n m : ℕ) :
    (Subgroup.exponentResidual G (Monoid.exponent G) = _root_.commutator G ∧
        Subgroup.exponentResidual G 1 = ⊤) ∧
      (n ∣ m → Subgroup.exponentResidual G m ≤ Subgroup.exponentResidual G n) ∧
      (∀ H : Subgroup G,
        (Subgroup.exponentResidual H n).map H.subtype ≤ Subgroup.exponentResidual G n) ∧
      Subgroup.exponentResidual (G ⧸ _root_.commutator G) n =
        (Subgroup.exponentResidual G n).map (QuotientGroup.mk' (_root_.commutator G)) ∧
      (Subgroup.exponentResidual G n = Subgroup.exponentResidual G (n.gcd (Monoid.exponent G)) ∧
        Subgroup.exponentResidual G n =
          Subgroup.exponentResidual G (n.gcd (Monoid.exponent (Group.Abelianization G)))) :=
  ⟨lemma1_part1 G, fun h ↦ lemma1_part2 G h, fun H ↦ lemma1_part3 G H n,
   lemma1_part4 G n, lemma1_part5 G n⟩

end Lemma1

/-! ### 3. Lemma 1.2 -/

section Lemma2

variable (G : Type*) [Group G] (A : Type*) [CommGroup A] (n : ℕ)

/-- **Lemma 1.2 (first isomorphism)**: $\mathrm{Hom}(G, A)_n \simeq^* \mathrm{Hom}(G, A_n)$. -/
def lemma2_iso1 : ↥(Subgroup.nTorsion (G →* A) n) ≃* (G →* ↥(Subgroup.nTorsion A n)) :=
  MonoidHom.nTorsionEquivMonoidHomNTorsion G A n

/-- **Lemma 1.2 (second isomorphism)**:
$\mathrm{Hom}(G, A_n) \simeq^* \mathrm{Hom}(G / G^{[n]}, A_n)$. -/
def lemma2_iso2 :
    (G →* ↥(Subgroup.nTorsion A n)) ≃*
      ((G ⧸ Subgroup.exponentResidual G n) →* ↥(Subgroup.nTorsion A n)) :=
  MonoidHom.monoidHomNTorsionEquivQuotient G A n

/-- **Lemma 1.2 (third isomorphism)**:
$\mathrm{Hom}(G / G^{[n]}, A_n) \simeq^* \mathrm{Hom}(G / G^{[n]}, A)$. -/
def lemma2_iso3 :
    ((G ⧸ Subgroup.exponentResidual G n) →* ↥(Subgroup.nTorsion A n)) ≃*
      ((G ⧸ Subgroup.exponentResidual G n) →* A) :=
  MonoidHom.quotientNTorsionEquivQuotient G A n

/-- Composite isomorphism of **Lemma 1.2**:
$\mathrm{Hom}(G, A)_n \simeq^* \mathrm{Hom}(G / G^{[n]}, A)$. -/
def lemma2_comp :
    ↥(Subgroup.nTorsion (G →* A) n) ≃* ((G ⧸ Subgroup.exponentResidual G n) →* A) :=
  (lemma2_iso1 G A n).trans ((lemma2_iso2 G A n).trans (lemma2_iso3 G A n))

end Lemma2

/-! ### 4. Lemma 1.3 (Pontryagin Duality for $G / G^{[n]}$) -/

section Lemma3

/-- **Lemma 1.3 (1)**: For a finite group $G$, a positive integer $n \ge 1$, and a cyclic group $C$
of order $n$, $\mathrm{Hom}(G, C)$ and $G / G^{[n]}$ are isomorphic. -/
theorem lemma3_part1 (G : Type*) [Group G] [Finite G] (C : Type*) [CommGroup C] [IsCyclic C]
    {n : ℕ} (hn : 0 < n) (hC : Nat.card C = n) :
    Nonempty ((G →* C) ≃* (G ⧸ Subgroup.exponentResidual G n)) := by
  have hne : NeZero n := ⟨hn.ne'⟩
  exact MonoidHom.nonempty_monoidHom_cyclic_mulEquiv_quotientExponentResidual G C hC

/-- **Lemma 1.3 (2)**: For a finite group $G$, a positive integer $n \ge 1$, and
$C_n = (\mathbb{C}^\times)_n$, $\mathrm{Hom}(\mathrm{Hom}(G, C_n), \mathbb{C}^\times)$ and
$G / G^{[n]}$ are naturally isomorphic via evaluation. -/
noncomputable def lemma3_part2 (G : Type*) [Group G] [Finite G] (n : ℕ) [NeZero n] :
    (G ⧸ Subgroup.exponentResidual G n) ≃* ((G →* ↥(Subgroup.nTorsion ℂˣ n)) →* ℂˣ) :=
  have : HasEnoughRootsOfUnity ℂ n := IsSepClosed.hasEnoughRootsOfUnity ℂ n
  QuotientGroup.evalNTorsionDualMulEquiv G ℂ n

/-- Naturality of **Lemma 1.3 (2)** with respect to group homomorphisms $f : G \to^* H$. -/
theorem lemma3_part2_naturality {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (n : ℕ) [NeZero n] (f : G →* H) (q : G ⧸ Subgroup.exponentResidual G n)
    (ψ : H →* ↥(Subgroup.nTorsion ℂˣ n)) :
    lemma3_part2 H n (QuotientGroup.mapExponentResidual f n q) ψ =
      lemma3_part2 G n q (ψ.comp f) := by
  have : HasEnoughRootsOfUnity ℂ n := IsSepClosed.hasEnoughRootsOfUnity ℂ n
  exact QuotientGroup.evalNTorsionDualMulEquiv_naturality ℂ n f q ψ

/-- **Lemma 1.3 (3)**: For a finite group $G$ and any field $\mathbb{K}$, letting
$n = |(\mathbb{K}^\times)_{\exp(G / G')}|$, the double dual
$\mathrm{Hom}(\mathrm{Hom}(G, \mathbb{K}^\times), \mathbb{C}^\times)$ is naturally isomorphic to
$G / G^{[n]}$ via evaluation. -/
noncomputable def lemma3_part3 (G : Type*) [Group G] [Finite G] (K : Type*) [Field K] :
    (G ⧸ Subgroup.exponentResidual G
        (Nat.card ↥(Subgroup.nTorsion Kˣ (Monoid.exponent (Group.Abelianization G))))) ≃*
      ((G →* Kˣ) →* ℂˣ) := by
  let n := Nat.card ↥(Subgroup.nTorsion Kˣ (Monoid.exponent (Group.Abelianization G)))
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  have hℂ : HasEnoughRootsOfUnity ℂ n := IsSepClosed.hasEnoughRootsOfUnity ℂ n
  have hcard_ℂ : Nat.card ↥(Subgroup.nTorsion ℂˣ n) = n :=
    Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity ℂ n
  have hcyc_ℂ : IsCyclic ↥(Subgroup.nTorsion ℂˣ n) :=
    Subgroup.isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity ℂ n
  exact QuotientGroup.evalUnitsDualMulEquiv G K ℂ hℂ (mulEquivOfCyclicCardEq hcard_ℂ.symm)

/-- Non-vacuity witness for Section 1 on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ at $n = 2$:
$S_3^{[2]} = A_3$ and $S_3 / S_3^{[2]}$ has order $2$. -/
theorem section1_perm_fin_three_witness :
    Subgroup.exponentResidual (Equiv.Perm (Fin 3)) 2 = alternatingGroup (Fin 3) ∧
      Nat.card (Equiv.Perm (Fin 3) ⧸ Subgroup.exponentResidual (Equiv.Perm (Fin 3)) 2) = 2 := by
  refine ⟨Subgroup.exponentResidual_two_perm_fin_three, ?_⟩
  rw [Subgroup.exponentResidual_two_perm_fin_three]
  exact alternatingGroup.index_eq_two

end Lemma3

end Papers.arxiv_2406_14513
