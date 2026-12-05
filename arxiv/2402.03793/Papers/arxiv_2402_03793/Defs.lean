module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanu Bera, Sugata Mandal, Soumendu Nandy,
   "Quantum Heisenberg Enveloping Algebra", arXiv:2402.03793, https://arxiv.org/abs/2402.03793.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Noetherian
public import PaperLib.RingTheory.OreLocalization.Basic
public import PaperLib.RingTheory.OreLocalization.NormalElement
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.SMul
import TauCeti.Algebra.OreExtension.Triangular

/-!
# Quantum Heisenberg Enveloping Algebras: Torsion Modules, Iterated Ore Presentation, and Identities

This module formalizes Subsections 2.1–2.2 of Bera, Mandal, and Nandy (*Quantum Heisenberg
Enveloping Algebras at roots of unity*, `arXiv:2402.03793v1`) in Lean with standard axioms:
right Ore torsion and normal-element dichotomy on simple right modules; $\mathcal{H}_{p,q}$
(`QuantumHeisenberg`), right modules, iterated `TauCeti.OreExtension` presentation, and PBW basis;
and normal elements $z, \theta$, $(p,q)$-numbers, commutation powers, and root-of-unity centers.

## Main declarations
- `rightOreTorsion`, `IsRightOreTorsion`, `IsRightOreTorsionFree`, `IsElemRightTorsion`,
  `IsElemRightTorsionFree`, `isSimpleModule_normal_dichotomy`, `normalRightActLinearEquiv`.
- `QuantumHeisenberg`, `qhX`, `qhY`, `qhZ`, `qhLiftAlgHom`, `qhRightModuleOfEnd`,
  `qhOreExtensionAlgEquiv`, `qhPBWBasis`, `qhTheta`, `pqNumber`, `qhY_mul_qhX_pow`,
  `qhY_pow_mul_qhX`, `qhZ_pow_mem_center`, `qhX_pow_mem_center`, `qhY_pow_mem_center`.

## Source correspondence
- Subsection 2.1 and Lemma 2.1: `rightOreTorsion`–`normalRightActLinearEquiv`.
- Subsection 2.2 and Proposition 2.2: `QuantumHeisenberg`–`qhPBWBasis`.
- Subsection 2.2, Lemma 2.3, Corollary 2.5: `qhTheta`–center.

## Formalization Notes
None in Subsections 2.1–2.2 (Corollary 2.5 uses the standing hypothesis $p q \ne 1$, Section 1).
-/

public noncomputable section

namespace Papers.arxiv_2402_03793

/-! ### 1. Right Ore torsion submodules and normal elements on simple right modules -/

section RightOreTorsion
variable {A : Type*} [Ring A]
/-- Right $S$-torsion submodule $\mathrm{tor}_S(M) = \{m \in M \mid \exists s \in S, m s = 0\}$. -/
def rightOreTorsion (S : Submonoid A) (hS : OreLocalization.SatisfiesRightOre S)
    (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] : Submodule Aᵐᵒᵖ M where
  carrier := { m : M | ∃ s ∈ S, MulOpposite.op s • m = 0 }
  zero_mem' := ⟨1, S.one_mem, smul_zero _⟩
  add_mem' := by
    rintro m₁ m₂ ⟨s₁, hs₁, hm₁⟩ ⟨s₂, hs₂, hm₂⟩
    obtain ⟨a', s', hEq⟩ := hS s₁ ⟨s₂, hs₂⟩; change s₁ * (s' : A) = s₂ * a' at hEq
    refine ⟨s₁ * (s' : A), S.mul_mem hs₁ s'.2, ?_⟩
    rw [smul_add, MulOpposite.op_mul, mul_smul, hm₁, smul_zero, zero_add, ← MulOpposite.op_mul,
      hEq, MulOpposite.op_mul, mul_smul, hm₂, smul_zero]
  smul_mem' := by
    rintro c m ⟨s, hs, hm⟩
    obtain ⟨a', s', hEq⟩ := hS c.unop ⟨s, hs⟩; change c.unop * (s' : A) = s * a' at hEq
    have hmul : MulOpposite.op (s' : A) * c = MulOpposite.op (c.unop * (s' : A)) := by
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
    exact ⟨(s' : A), s'.2,
      by rw [← mul_smul, hmul, hEq, MulOpposite.op_mul, mul_smul, hm, smul_zero]⟩

/-- Definitional unfolding of the carrier of `rightOreTorsion`. -/
theorem rightOreTorsion_def (S : Submonoid A) (hS : OreLocalization.SatisfiesRightOre S)
    (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    (rightOreTorsion S hS M : Set M) = { m : M | ∃ s ∈ S, MulOpposite.op s • m = 0 } := (rfl)

/-- A right $A$-module $M$ is $S$-torsion if $\mathrm{tor}_S(M) = M$. -/
def IsRightOreTorsion (S : Submonoid A) (hS : OreLocalization.SatisfiesRightOre S)
    (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] : Prop := rightOreTorsion S hS M = ⊤

/-- Definitional unfolding of `IsRightOreTorsion`. -/
theorem isRightOreTorsion_def (S : Submonoid A) (hS : OreLocalization.SatisfiesRightOre S)
    (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    IsRightOreTorsion S hS M = (rightOreTorsion S hS M = ⊤) := (rfl)

/-- A right $A$-module $M$ is $S$-torsionfree if $\mathrm{tor}_S(M) = 0$. -/
def IsRightOreTorsionFree (S : Submonoid A) (hS : OreLocalization.SatisfiesRightOre S)
    (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] : Prop := rightOreTorsion S hS M = ⊥

/-- Definitional unfolding of `IsRightOreTorsionFree`. -/
theorem isRightOreTorsionFree_def (S : Submonoid A) (hS : OreLocalization.SatisfiesRightOre S)
    (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    IsRightOreTorsionFree S hS M = (rightOreTorsion S hS M = ⊥) := (rfl)

/-- Elementwise $x$-power right torsion predicate: every $m \in M$ satisfies $m x^i = 0$. -/
def IsElemRightTorsion (x : A) (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] : Prop :=
  ∀ m : M, ∃ i : ℕ, MulOpposite.op (x ^ i) • m = 0

/-- Definitional unfolding of `IsElemRightTorsion`. -/
theorem isElemRightTorsion_def (x : A) (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    IsElemRightTorsion x M = ∀ m : M, ∃ i : ℕ, MulOpposite.op (x ^ i) • m = 0 := (rfl)

/-- Elementwise $x$-power right torsionfree predicate: $m x^i = 0$ implies $m = 0$. -/
def IsElemRightTorsionFree (x : A) (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] : Prop :=
  ∀ m : M, (∃ i : ℕ, MulOpposite.op (x ^ i) • m = 0) → m = 0

/-- Definitional unfolding of `IsElemRightTorsionFree`. -/
theorem isElemRightTorsionFree_def (x : A) (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    IsElemRightTorsionFree x M = ∀ m : M, (∃ i : ℕ, MulOpposite.op (x ^ i) • m = 0) → m = 0 :=
  (rfl)

section TorsionAPI
variable {M : Type*} [AddCommGroup M] [Module Aᵐᵒᵖ M]
/-- Membership in `rightOreTorsion S hS M`. -/
@[simp, grind =] theorem mem_rightOreTorsion_iff {S : Submonoid A}
    {hS : OreLocalization.SatisfiesRightOre S} {m : M} :
    m ∈ rightOreTorsion S hS M ↔ ∃ s ∈ S, MulOpposite.op s • m = 0 := (Iff.rfl)

/-- Characterization of `IsRightOreTorsion` by elementwise annihilation by $S$. -/
@[simp, grind =] theorem isRightOreTorsion_iff {S : Submonoid A}
    {hS : OreLocalization.SatisfiesRightOre S} :
    IsRightOreTorsion S hS M ↔ ∀ m : M, ∃ s ∈ S, MulOpposite.op s • m = 0 := by
  rw [IsRightOreTorsion, Submodule.eq_top_iff']; rfl

/-- Characterization of `IsRightOreTorsionFree` by triviality of $S$-torsion elements. -/
@[simp, grind =] theorem isRightOreTorsionFree_iff {S : Submonoid A}
    {hS : OreLocalization.SatisfiesRightOre S} :
    IsRightOreTorsionFree S hS M ↔ ∀ m : M, (∃ s ∈ S, MulOpposite.op s • m = 0) → m = 0 := by
  rw [IsRightOreTorsionFree, Submodule.eq_bot_iff]; rfl

/-- Unfolding equivalence for `IsElemRightTorsion`. -/
@[grind =] theorem isElemRightTorsion_iff {x : A} :
    IsElemRightTorsion x M ↔ ∀ m : M, ∃ i : ℕ, MulOpposite.op (x ^ i) • m = 0 := (Iff.rfl)

/-- Unfolding equivalence for `IsElemRightTorsionFree`. -/
@[grind =] theorem isElemRightTorsionFree_iff {x : A} :
    IsElemRightTorsionFree x M ↔ ∀ m : M, (∃ i : ℕ, MulOpposite.op (x ^ i) • m = 0) → m = 0 :=
  (Iff.rfl)

/-- Agreement of `IsElemRightTorsion` with `IsRightOreTorsion` on `Submonoid.powers x`. -/
theorem isElemRightTorsion_iff_isRightOreTorsion {x : A}
    (hpow : OreLocalization.SatisfiesRightOre (Submonoid.powers x)) :
    IsElemRightTorsion x M ↔ IsRightOreTorsion (Submonoid.powers x) hpow M := by
  simp only [isRightOreTorsion_iff, isElemRightTorsion_iff, Submonoid.mem_powers_iff]
  refine forall_congr' fun m ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨x ^ i, ⟨i, rfl⟩, hi⟩, ?_⟩
  rintro ⟨s, ⟨i, hs⟩, hi⟩; subst hs; exact ⟨i, hi⟩

/-- Agreement of `IsElemRightTorsionFree` and `IsRightOreTorsionFree` on `Submonoid.powers x`. -/
theorem isElemRightTorsionFree_iff_isRightOreTorsionFree {x : A}
    (hpow : OreLocalization.SatisfiesRightOre (Submonoid.powers x)) :
    IsElemRightTorsionFree x M ↔ IsRightOreTorsionFree (Submonoid.powers x) hpow M := by
  simp only [isRightOreTorsionFree_iff, isElemRightTorsionFree_iff, Submonoid.mem_powers_iff]
  refine forall_congr' fun m ↦ ⟨?_, fun h ⟨i, hi⟩ ↦ h ⟨x ^ i, ⟨i, rfl⟩, hi⟩⟩
  rintro h ⟨s, ⟨i, hs⟩, hi⟩; subst hs; exact h ⟨i, hi⟩
end TorsionAPI

/-- Every natural power $x^n$ of a normal element $x$ is normal. -/
theorem isNormalElement_pow {R : Type*} [Monoid R] {x : R} (hx : Ring.IsNormalElement x) (n : ℕ) :
    Ring.IsNormalElement (x ^ n) := by
  induction n with
  | zero => simpa using Ring.IsNormalElement.one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- The submonoid `Submonoid.powers x` generated by a normal element $x$ satisfies right Ore. -/
theorem satisfiesRightOre_powers_of_isNormalElement {x : A} (hx : Ring.IsNormalElement x) :
    OreLocalization.SatisfiesRightOre (Submonoid.powers x) := by
  rintro a ⟨s, n, rfl⟩; obtain ⟨c, hc⟩ := (isNormalElement_pow hx n).2 a
  exact ⟨c, ⟨x ^ n, ⟨n, rfl⟩⟩, hc⟩

/-- If $u^l$ is central in a $k$-algebra $A$ for $l > 0$, then `Submonoid.powers u` is right Ore. -/
theorem satisfiesRightOre_powers_of_pow_mem_center {k : Type*} [CommSemiring k] [Algebra k A]
    {u : A} {l : ℕ} (hl : 0 < l) (hu : u ^ l ∈ Subalgebra.center k A) :
    OreLocalization.SatisfiesRightOre (Submonoid.powers u) := by
  rintro a ⟨s, i, rfl⟩
  have hcomm : Commute a (u ^ l) := Subalgebra.mem_center_iff.mp hu a
  have hpow : a * u ^ (l * i) = u ^ (l * i) * a := by
    simpa only [← pow_mul] using (hcomm.pow_right i).eq
  have hexp : l * i = i + (l - 1) * i := by
    cases l with | zero => omega | succ m => simp [add_mul, add_comm]
  exact ⟨u ^ ((l - 1) * i) * a, ⟨u ^ (l * i), ⟨l * i, rfl⟩⟩,
    by rw [hpow, hexp, pow_add, mul_assoc]⟩
private def normalRightKerSubmodule {x : A} (hx : Ring.IsNormalElement x)
    (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] : Submodule Aᵐᵒᵖ M where
  carrier := { m : M | MulOpposite.op x • m = 0 }
  zero_mem' := smul_zero _
  add_mem' hm₁ hm₂ := by change MulOpposite.op x • _ = 0; rw [smul_add, hm₁, hm₂, add_zero]
  smul_mem' c m hm := by
    change MulOpposite.op x • (c • m) = 0; obtain ⟨b, hb⟩ := hx.2 c.unop
    have hmul : MulOpposite.op x * c = MulOpposite.op (c.unop * x) := by
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
    rw [← mul_smul, hmul, hb, MulOpposite.op_mul, mul_smul, hm, smul_zero]
private def normalRightRangeSubmodule {x : A} (hx : Ring.IsNormalElement x)
    (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M] : Submodule Aᵐᵒᵖ M where
  carrier := { n : M | ∃ m : M, MulOpposite.op x • m = n }
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩; exact ⟨m₁ + m₂, smul_add _ m₁ m₂⟩
  smul_mem' := by
    rintro c _ ⟨m, rfl⟩; obtain ⟨b, hb⟩ := hx.1 c.unop
    have hmul : c * MulOpposite.op x = MulOpposite.op (x * c.unop) := by
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
    exact ⟨MulOpposite.op b • m, by rw [← mul_smul, ← MulOpposite.op_mul, ← hb, ← hmul, mul_smul]⟩
private theorem exists_ne_zero_of_isSimpleModule {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [IsSimpleModule R M] : ∃ m : M, m ≠ 0 := by
  by_contra! hAll
  exact bot_ne_top (Submodule.eq_top_iff'.mpr fun m ↦ (Submodule.mem_bot R).mpr (hAll m))

section SimpleModuleDichotomy
variable {M : Type*} [AddCommGroup M] [Module Aᵐᵒᵖ M] [IsSimpleModule Aᵐᵒᵖ M]
/-- Dichotomy for normal $x \in A$ on simple right $M$: $M x = 0$ or $m \mapsto m x$ bijective. -/
theorem isSimpleModule_normal_dichotomy {x : A} (hx : Ring.IsNormalElement x) :
    (IsElemRightTorsion x M ∧ ∀ m : M, MulOpposite.op x • m = 0) ∨
      (IsElemRightTorsionFree x M ∧ Function.Bijective (fun m : M ↦ MulOpposite.op x • m)) := by
  rcases eq_bot_or_eq_top (normalRightKerSubmodule hx M) with hker | hker
  · right
    have hinj_zero : ∀ m : M, MulOpposite.op x • m = 0 → m = 0 := fun m hm ↦ by
      have hmem : m ∈ normalRightKerSubmodule hx M := hm; rwa [hker, Submodule.mem_bot] at hmem
    have hpow_zero : ∀ (i : ℕ) (m : M), MulOpposite.op (x ^ i) • m = 0 → m = 0 := by
      intro i; induction i with
      | zero => intro m hm; simpa using hm
      | succ i ih =>
        intro m hm; rw [pow_succ, MulOpposite.op_mul, mul_smul] at hm; exact ih m (hinj_zero _ hm)
    have hinj : Function.Injective (fun m : M ↦ MulOpposite.op x • m) := fun m₁ m₂ hEq ↦ by
      dsimp only at hEq; exact sub_eq_zero.mp (hinj_zero _ (by rw [smul_sub, hEq, sub_self]))
    have hsurj : Function.Surjective (fun m : M ↦ MulOpposite.op x • m) := by
      rcases eq_bot_or_eq_top (normalRightRangeSubmodule hx M) with hran | hran
      · exfalso; obtain ⟨m₀, hm₀⟩ := exists_ne_zero_of_isSimpleModule (R := Aᵐᵒᵖ) (M := M)
        have hmem : MulOpposite.op x • m₀ ∈ normalRightRangeSubmodule hx M := ⟨m₀, rfl⟩
        rw [hran, Submodule.mem_bot] at hmem; exact hm₀ (hinj_zero m₀ hmem)
      · intro n; have hmem : n ∈ normalRightRangeSubmodule hx M := by rw [hran]; trivial
        exact hmem
    exact ⟨fun m ⟨i, hi⟩ ↦ hpow_zero i m hi, hinj, hsurj⟩
  · left
    have hzero : ∀ m : M, MulOpposite.op x • m = 0 := fun m ↦ by
      have hmem : m ∈ normalRightKerSubmodule hx M := by rw [hker]; trivial
      exact hmem
    exact ⟨fun m ↦ ⟨1, by simpa only [pow_one] using hzero m⟩, hzero⟩

/-- On a simple right $A$-module, $x$-torsion for normal $x$ is equivalent to $M x = 0$. -/
theorem isElemRightTorsion_iff_forall_smul_eq_zero {x : A} (hx : Ring.IsNormalElement x) :
    IsElemRightTorsion x M ↔ ∀ m : M, MulOpposite.op x • m = 0 := by
  rcases isSimpleModule_normal_dichotomy (M := M) hx with ⟨ht, hz⟩ | ⟨htf, _⟩
  · exact ⟨fun _ ↦ hz, fun _ ↦ ht⟩
  · refine ⟨fun ht ↦ ?_, fun hz m ↦ ⟨1, by simpa only [pow_one] using hz m⟩⟩
    obtain ⟨m₀, hm₀⟩ := exists_ne_zero_of_isSimpleModule (R := Aᵐᵒᵖ) (M := M)
    exact absurd (htf m₀ (ht m₀)) hm₀

/-- On a simple right $A$-module, $x$-torsionfreeness for normal $x$ is `¬ IsElemRightTorsion`. -/
theorem isElemRightTorsionFree_iff_not_isElemRightTorsion {x : A} (hx : Ring.IsNormalElement x) :
    IsElemRightTorsionFree x M ↔ ¬ IsElemRightTorsion x M := by
  rcases isSimpleModule_normal_dichotomy (M := M) hx with ⟨ht, _⟩ | ⟨htf, _⟩
  · refine ⟨fun htf _ ↦ ?_, fun hnot ↦ absurd ht hnot⟩
    obtain ⟨m₀, hm₀⟩ := exists_ne_zero_of_isSimpleModule (R := Aᵐᵒᵖ) (M := M)
    exact hm₀ (htf m₀ (ht m₀))
  · refine ⟨fun _ ht ↦ ?_, fun _ ↦ htf⟩
    obtain ⟨m₀, hm₀⟩ := exists_ne_zero_of_isSimpleModule (R := Aᵐᵒᵖ) (M := M)
    exact hm₀ (htf m₀ (ht m₀))

/-- On a simple right $A$-module, $x$-torsionfreeness for normal $x$ is bijectivity of $x_M$. -/
theorem isElemRightTorsionFree_iff_bijective {x : A} (hx : Ring.IsNormalElement x) :
    IsElemRightTorsionFree x M ↔ Function.Bijective (fun m : M ↦ MulOpposite.op x • m) := by
  rcases isSimpleModule_normal_dichotomy (M := M) hx with ⟨_, hz⟩ | ⟨htf, hbij⟩
  · refine ⟨fun htf ↦ ?_, fun hbij ↦ ?_⟩ <;>
      obtain ⟨m₀, hm₀⟩ := exists_ne_zero_of_isSimpleModule (R := Aᵐᵒᵖ) (M := M)
    · exact absurd (htf m₀ ⟨1, by simpa only [pow_one] using hz m₀⟩) hm₀
    · exact absurd (hbij.1 ((hz m₀).trans (hz 0).symm)) hm₀
  · exact ⟨fun _ ↦ hbij, fun _ ↦ htf⟩
end SimpleModuleDichotomy

/-- Right multiplication $m \mapsto m x$ bundled as a $k$-linear endomorphism of $M$. -/
def normalRightActLinearMap (k : Type*) [CommSemiring k] [Algebra k A] (x : A)
    (M : Type*) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M] :
    M →ₗ[k] M where
  toFun m := MulOpposite.op x • m
  map_add' := smul_add (MulOpposite.op x)
  map_smul' c m := by
    calc MulOpposite.op x • (c • m)
        = (MulOpposite.op x * algebraMap k Aᵐᵒᵖ c) • m := by
          rw [← smul_one_smul Aᵐᵒᵖ c m, Algebra.algebraMap_eq_smul_one, mul_smul]
      _ = c • (MulOpposite.op x • m) := by
          rw [← Algebra.commutes c (MulOpposite.op x), Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, IsScalarTower.smul_assoc]

/-- $k$-linear automorphism $m \mapsto m x$ on an $x$-torsionfree simple right $A$-module $M$. -/
def normalRightActLinearEquiv (k : Type*) [CommSemiring k] [Algebra k A]
    {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
    [IsSimpleModule Aᵐᵒᵖ M] {x : A} (hx : Ring.IsNormalElement x)
    (htf : IsElemRightTorsionFree x M) : M ≃ₗ[k] M :=
  LinearEquiv.ofBijective (normalRightActLinearMap k x M)
    ((isElemRightTorsionFree_iff_bijective hx).mp htf)

/-- Evaluation of `normalRightActLinearEquiv`. -/
@[simp, grind =] theorem normalRightActLinearEquiv_apply (k : Type*) [CommSemiring k] [Algebra k A]
    {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
    [IsSimpleModule Aᵐᵒᵖ M] {x : A} (hx : Ring.IsNormalElement x)
    (htf : IsElemRightTorsionFree x M) (m : M) :
    normalRightActLinearEquiv k hx htf m = MulOpposite.op x • m := (rfl)
end RightOreTorsion

/-! ### 2. The quantum Heisenberg enveloping algebra $\mathcal{H}_{p,q}$ and right modules -/

/-- Defining relations of $\mathcal{H}_{p,q}$ on `FreeAlgebra k (Fin 3)` (`0:x, 1:y, 2:z`). -/
inductive QuantumHeisenbergRel (k : Type*) [Field k] (p q : k) :
    FreeAlgebra k (Fin 3) → FreeAlgebra k (Fin 3) → Prop
  | z_mul_x : QuantumHeisenbergRel k p q
      (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0) (p⁻¹ • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2))
  | z_mul_y : QuantumHeisenbergRel k p q
      (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1) (p • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2))
  | y_mul_x_sub : QuantumHeisenbergRel k p q
      (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0 - q • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1))
      (FreeAlgebra.ι k 2)

/-- The two-parameter quantum Heisenberg enveloping algebra $\mathcal{H}_{p,q}$ over a field $k$. -/
def QuantumHeisenberg (k : Type*) [Field k] (p q : k) : Type _ :=
  RingQuot (QuantumHeisenbergRel k p q)

/-- Ring structure on `QuantumHeisenberg k p q`. -/
instance instRingQuantumHeisenberg (k : Type*) [Field k] (p q : k) :
    Ring (QuantumHeisenberg k p q) :=
  inferInstanceAs (Ring (RingQuot (QuantumHeisenbergRel k p q)))

/-- $k$-algebra structure on `QuantumHeisenberg k p q`. -/
instance instAlgebraQuantumHeisenberg (k : Type*) [Field k] (p q : k) :
    Algebra k (QuantumHeisenberg k p q) :=
  inferInstanceAs (Algebra k (RingQuot (QuantumHeisenbergRel k p q)))

/-- Canonical quotient algebra homomorphism from `FreeAlgebra k (Fin 3)`. -/
def qhMkAlgHom (k : Type*) [Field k] (p q : k) :
    FreeAlgebra k (Fin 3) →ₐ[k] QuantumHeisenberg k p q :=
  RingQuot.mkAlgHom k (QuantumHeisenbergRel k p q)

/-- Generator $x$ of $\mathcal{H}_{p,q}$ (index `0 : Fin 3`). -/
def qhX (k : Type*) [Field k] (p q : k) : QuantumHeisenberg k p q :=
  qhMkAlgHom k p q (FreeAlgebra.ι k 0)

/-- Generator $y$ of $\mathcal{H}_{p,q}$ (index `1 : Fin 3`). -/
def qhY (k : Type*) [Field k] (p q : k) : QuantumHeisenberg k p q :=
  qhMkAlgHom k p q (FreeAlgebra.ι k 1)

/-- Generator $z$ of $\mathcal{H}_{p,q}$ (index `2 : Fin 3`). -/
def qhZ (k : Type*) [Field k] (p q : k) : QuantumHeisenberg k p q :=
  qhMkAlgHom k p q (FreeAlgebra.ι k 2)

/-- The normal element $\theta := y x - p^{-1} x y$ in `QuantumHeisenberg k p q`. -/
def qhTheta (k : Type*) [Field k] (p q : k) : QuantumHeisenberg k p q :=
  qhY k p q * qhX k p q - p⁻¹ • (qhX k p q * qhY k p q)

/-- Definitional unfolding of `qhTheta`. -/
theorem qhTheta_def (k : Type*) [Field k] (p q : k) :
    qhTheta k p q = qhY k p q * qhX k p q - p⁻¹ • (qhX k p q * qhY k p q) := (rfl)

/-- The $(p, q)$-number $[n]_{p,q} := \sum_{i=0}^{n-1} q^i p^{-(n-1-i)}$. -/
def pqNumber {k : Type*} [Field k] (p q : k) (n : ℕ) : k :=
  ∑ i ∈ Finset.range n, q ^ i * (p⁻¹) ^ (n - 1 - i)

section BasicRelations
variable {k : Type*} [Field k] {p q : k}
/-- Defining relation $z x = p^{-1} x z$ in $\mathcal{H}_{p,q}$. -/
@[simp] theorem qhZ_mul_qhX : qhZ k p q * qhX k p q = p⁻¹ • (qhX k p q * qhZ k p q) := by
  have h : qhMkAlgHom k p q (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0) =
      qhMkAlgHom k p q (p⁻¹ • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2)) :=
    RingQuot.mkAlgHom_rel k QuantumHeisenbergRel.z_mul_x
  simpa only [map_mul, map_smul, qhX, qhZ] using h

/-- Defining relation $z y = p y z$ in $\mathcal{H}_{p,q}$. -/
@[simp] theorem qhZ_mul_qhY : qhZ k p q * qhY k p q = p • (qhY k p q * qhZ k p q) := by
  have h : qhMkAlgHom k p q (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1) =
      qhMkAlgHom k p q (p • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2)) :=
    RingQuot.mkAlgHom_rel k QuantumHeisenbergRel.z_mul_y
  simpa only [map_mul, map_smul, qhY, qhZ] using h

/-- Defining relation $y x - q x y = z$ in $\mathcal{H}_{p,q}$. -/
@[simp] theorem qhY_mul_qhX_sub :
    qhY k p q * qhX k p q - q • (qhX k p q * qhY k p q) = qhZ k p q := by
  have h : qhMkAlgHom k p q
        (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0 - q • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1)) =
      qhMkAlgHom k p q (FreeAlgebra.ι k 2) :=
    RingQuot.mkAlgHom_rel k QuantumHeisenbergRel.y_mul_x_sub
  simpa only [map_sub, map_mul, map_smul, qhX, qhY, qhZ] using h

/-- Rearranged defining relation $y x = q x y + z$ in $\mathcal{H}_{p,q}$. -/
theorem qhY_mul_qhX : qhY k p q * qhX k p q = q • (qhX k p q * qhY k p q) + qhZ k p q :=
  eq_add_of_sub_eq' qhY_mul_qhX_sub

/-- Inverted commutation relation $x z = p z x$ when $p \ne 0$. -/
theorem qhX_mul_qhZ (hp : p ≠ 0) : qhX k p q * qhZ k p q = p • (qhZ k p q * qhX k p q) := by
  rw [qhZ_mul_qhX, smul_smul, mul_inv_cancel₀ hp, one_smul]

/-- Inverted commutation relation $y z = p^{-1} z y$ when $p \ne 0$. -/
theorem qhY_mul_qhZ (hp : p ≠ 0) : qhY k p q * qhZ k p q = p⁻¹ • (qhZ k p q * qhY k p q) := by
  rw [qhZ_mul_qhY, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- Inverted commutator relation $x y = q^{-1} (y x - z)$ when $q \ne 0$. -/
theorem qhX_mul_qhY (hq : q ≠ 0) :
    qhX k p q * qhY k p q = q⁻¹ • (qhY k p q * qhX k p q - qhZ k p q) := by
  rw [qhY_mul_qhX, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hq, one_smul]
private def qhGenFun {A : Type*} (x y z : A) : Fin 3 → A :=
  fun i ↦ if i = 0 then x else if i = 1 then y else z

/-- Universal $k$-algebra homomorphism out of `QuantumHeisenberg k p q`. -/
def qhLiftAlgHom {A : Type*} [Ring A] [Algebra k A] (x y z : A)
    (hzx : z * x = p⁻¹ • (x * z)) (hzy : z * y = p • (y * z))
    (hyx : y * x - q • (x * y) = z) : QuantumHeisenberg k p q →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (qhGenFun x y z), by
    rintro _ _ (h | h | h) <;>
      simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    exacts [hzx, hzy, hyx]⟩

/-- `qhLiftAlgHom` maps `qhX` to `x`. -/
@[simp, grind =] theorem qhLiftAlgHom_qhX {A : Type*} [Ring A] [Algebra k A] (x y z : A)
    (hzx : z * x = p⁻¹ • (x * z)) (hzy : z * y = p • (y * z)) (hyx : y * x - q • (x * y) = z) :
    qhLiftAlgHom x y z hzx hzy hyx (qhX k p q) = x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ 0)

/-- `qhLiftAlgHom` maps `qhY` to `y`. -/
@[simp, grind =] theorem qhLiftAlgHom_qhY {A : Type*} [Ring A] [Algebra k A] (x y z : A)
    (hzx : z * x = p⁻¹ • (x * z)) (hzy : z * y = p • (y * z)) (hyx : y * x - q • (x * y) = z) :
    qhLiftAlgHom x y z hzx hzy hyx (qhY k p q) = y :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ 1)

/-- `qhLiftAlgHom` maps `qhZ` to `z`. -/
@[simp, grind =] theorem qhLiftAlgHom_qhZ {A : Type*} [Ring A] [Algebra k A] (x y z : A)
    (hzx : z * x = p⁻¹ • (x * z)) (hzy : z * y = p • (y * z)) (hyx : y * x - q • (x * y) = z) :
    qhLiftAlgHom x y z hzx hzy hyx (qhZ k p q) = z :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ 2)

/-- Extensionality for $k$-algebra homomorphisms out of `QuantumHeisenberg k p q`. -/
@[ext] theorem qhAlgHom_ext {A : Type*} [Ring A] [Algebra k A]
    {F G : QuantumHeisenberg k p q →ₐ[k] A}
    (hx : F (qhX k p q) = G (qhX k p q)) (hy : F (qhY k p q) = G (qhY k p q))
    (hz : F (qhZ k p q) = G (qhZ k p q)) : F = G := by
  apply RingQuot.ringQuot_ext' k F G
  apply FreeAlgebra.hom_ext; funext i; fin_cases i; exacts [hx, hy, hz]

/-- Structural induction principle for `QuantumHeisenberg k p q`. -/
theorem qhInduction {P : QuantumHeisenberg k p q → Prop}
    (hAlg : ∀ c : k, P (algebraMap k (QuantumHeisenberg k p q) c))
    (hX : P (qhX k p q)) (hY : P (qhY k p q)) (hZ : P (qhZ k p q))
    (hAdd : ∀ a b, P a → P b → P (a + b)) (hMul : ∀ a b, P a → P b → P (a * b))
    (u : QuantumHeisenberg k p q) : P u := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (QuantumHeisenbergRel k p q) u
  change P (qhMkAlgHom k p q x)
  induction x using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact hAlg c
  | grade1 i => fin_cases i; exacts [hX, hY, hZ]
  | mul _ _ ha hb => rw [map_mul]; exact hMul _ _ ha hb
  | add _ _ ha hb => rw [map_add]; exact hAdd _ _ ha hb

/-- The generators `qhX`, `qhY`, `qhZ` generate `QuantumHeisenberg k p q` as a $k$-algebra. -/
theorem qhAdjoin_eq_top :
    Algebra.adjoin k ({qhX k p q, qhY k p q, qhZ k p q} : Set (QuantumHeisenberg k p q)) = ⊤ := by
  suffices h : ∀ u, u ∈ Algebra.adjoin k ({qhX k p q, qhY k p q, qhZ k p q} : Set _) from
    eq_top_iff.mpr fun u _ ↦ h u
  intro u; induction u using qhInduction with
  | hAlg c => exact Subalgebra.algebraMap_mem _ c
  | hX => exact Algebra.subset_adjoin (by simp)
  | hY => exact Algebra.subset_adjoin (by simp)
  | hZ => exact Algebra.subset_adjoin (by simp)
  | hAdd _ _ ha hb => exact Subalgebra.add_mem _ ha hb
  | hMul _ _ ha hb => exact Subalgebra.mul_mem _ ha hb

/-- Characterization of the center of `QuantumHeisenberg k p q` on generators. -/
theorem qhMemCenter_iff {w : QuantumHeisenberg k p q} :
    w ∈ Subalgebra.center k (QuantumHeisenberg k p q) ↔
      w * qhX k p q = qhX k p q * w ∧
        w * qhY k p q = qhY k p q * w ∧ w * qhZ k p q = qhZ k p q * w := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun h ↦ ⟨(h _).symm, (h _).symm, (h _).symm⟩, fun ⟨hx, hy, hz⟩ u ↦ ?_⟩
  induction u using qhInduction with
  | hAlg c => exact Algebra.commutes c w
  | hX => exact hx.symm
  | hY => exact hy.symm
  | hZ => exact hz.symm
  | hAdd _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | hMul _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
end BasicRelations

/-- `QuantumHeisenberg k p q` is a finitely generated $k$-algebra. -/
instance instFiniteTypeQuantumHeisenberg (k : Type*) [Field k] (p q : k) :
    Algebra.FiniteType k (QuantumHeisenberg k p q) := by
  classical
  exact ⟨⟨{qhX k p q, qhY k p q, qhZ k p q}, by simpa using qhAdjoin_eq_top (k := k)⟩⟩

/-- `QuantumHeisenberg k p q` is nontrivial over every field $k$ and for all parameters $p, q$. -/
instance instNontrivialQuantumHeisenberg (k : Type*) [Field k] (p q : k) :
    Nontrivial (QuantumHeisenberg k p q) :=
  (qhLiftAlgHom (k := k) (p := p) (q := q)
    (0 : k) 0 0 (by simp) (by simp) (by simp)).domain_nontrivial

section RightModules
variable {k : Type*} [Field k] {p q : k} {V : Type*} [AddCommGroup V] [Module k V]
  (X Y Z : Module.End k V) (hXZ : X ∘ₗ Z = p⁻¹ • (Z ∘ₗ X)) (hYZ : Y ∘ₗ Z = p • (Z ∘ₗ Y))
  (hXY : X ∘ₗ Y - q • (Y ∘ₗ X) = Z)

/-- Universal right-action homomorphism `(QuantumHeisenberg k p q)ᵐᵒᵖ →ₐ[k] Module.End k V`. -/
def qhRightActionAlgHom : (QuantumHeisenberg k p q)ᵐᵒᵖ →ₐ[k] Module.End k V :=
  let φ : QuantumHeisenberg k p q →ₐ[k] (Module.End k V)ᵐᵒᵖ :=
    qhLiftAlgHom (MulOpposite.op X) (MulOpposite.op Y) (MulOpposite.op Z)
      (MulOpposite.unop_injective (by
        simp only [MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_op]; exact hXZ))
      (MulOpposite.unop_injective (by
        simp only [MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_op]; exact hYZ))
      (MulOpposite.unop_injective (by
        simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_smul,
          MulOpposite.unop_op]; exact hXY))
  { toFun := fun u ↦ (φ u.unop).unop, map_one' := by simp, map_mul' := fun _ _ ↦ by simp
    map_zero' := by simp, map_add' := fun _ _ ↦ by simp, commutes' := fun c ↦ by
      change (φ (algebraMap k (QuantumHeisenberg k p q) c)).unop = algebraMap k (Module.End k V) c
      rw [φ.commutes c]; rfl }

/-- `qhRightActionAlgHom` sends `op qhX` to `X`. -/
@[simp, grind =] theorem qhRightActionAlgHom_op_qhX :
    qhRightActionAlgHom X Y Z hXZ hYZ hXY (MulOpposite.op (qhX k p q)) = X := by
  simp [qhRightActionAlgHom]

/-- `qhRightActionAlgHom` sends `op qhY` to `Y`. -/
@[simp, grind =] theorem qhRightActionAlgHom_op_qhY :
    qhRightActionAlgHom X Y Z hXZ hYZ hXY (MulOpposite.op (qhY k p q)) = Y := by
  simp [qhRightActionAlgHom]

/-- `qhRightActionAlgHom` sends `op qhZ` to `Z`. -/
@[simp, grind =] theorem qhRightActionAlgHom_op_qhZ :
    qhRightActionAlgHom X Y Z hXZ hYZ hXY (MulOpposite.op (qhZ k p q)) = Z := by
  simp [qhRightActionAlgHom]

/-- Constructor for `Module (QuantumHeisenberg k p q)ᵐᵒᵖ V` from endomorphisms `X, Y, Z`. -/
@[instance_reducible] def qhRightModuleOfEnd : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V :=
  Module.compHom V (qhRightActionAlgHom X Y Z hXZ hYZ hXY).toRingHom

/-- Scalar-tower compatibility for `qhRightModuleOfEnd`. -/
theorem qhRightScalarTowerOfEnd :
    let _ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V := qhRightModuleOfEnd X Y Z hXZ hYZ hXY
    IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V := by
  let _ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V := qhRightModuleOfEnd X Y Z hXZ hYZ hXY
  refine ⟨fun c u v ↦ ?_⟩
  change qhRightActionAlgHom X Y Z hXZ hYZ hXY (c • u) v =
    c • qhRightActionAlgHom X Y Z hXZ hYZ hXY u v
  rw [map_smul, LinearMap.smul_apply]

/-- Right action of `qhX` under `qhRightModuleOfEnd` evaluates to `X v`. -/
@[simp] theorem qhRightModuleOfEnd_op_qhX_smul (v : V) :
    let _ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V := qhRightModuleOfEnd X Y Z hXZ hYZ hXY
    MulOpposite.op (qhX k p q) • v = X v :=
  DFunLike.congr_fun (qhRightActionAlgHom_op_qhX X Y Z hXZ hYZ hXY) v

/-- Right action of `qhY` under `qhRightModuleOfEnd` evaluates to `Y v`. -/
@[simp] theorem qhRightModuleOfEnd_op_qhY_smul (v : V) :
    let _ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V := qhRightModuleOfEnd X Y Z hXZ hYZ hXY
    MulOpposite.op (qhY k p q) • v = Y v :=
  DFunLike.congr_fun (qhRightActionAlgHom_op_qhY X Y Z hXZ hYZ hXY) v

/-- Right action of `qhZ` under `qhRightModuleOfEnd` evaluates to `Z v`. -/
@[simp] theorem qhRightModuleOfEnd_op_qhZ_smul (v : V) :
    let _ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V := qhRightModuleOfEnd X Y Z hXZ hYZ hXY
    MulOpposite.op (qhZ k p q) • v = Z v :=
  DFunLike.congr_fun (qhRightActionAlgHom_op_qhZ X Y Z hXZ hYZ hXY) v
end RightModules

/-! ### 3. Iterated skew polynomial (`OreExtension`) presentation and PBW basis -/

/-- Twist $\alpha : k[z] \to_k k[z]$ defined by $\alpha(z) = p z$. -/
def qhBaseTwist (k : Type*) [Field k] (p : k) : Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval (Polynomial.C p * Polynomial.X)

/-- First skew polynomial extension $R = k[z][x; \alpha]$. -/
abbrev qhZXSubalg (k : Type*) [Field k] (p : k) : Type _ :=
  TauCeti.OreExtension (qhBaseTwist k p) 0
private theorem mul_aeval_qhBaseTwist {k A : Type*} [Field k] [Ring A] [Algebra k A] {a b : A}
    {c : k} (hab : a * b = c • (b * a)) (f : Polynomial k) :
    a * Polynomial.aeval b f = Polynomial.aeval b (qhBaseTwist k c f) * a := by
  have hsemi : SemiconjBy a b (algebraMap k A c * b) := by
    rw [SemiconjBy, mul_assoc, ← Algebra.smul_def]; exact hab
  rw [qhBaseTwist, ← Polynomial.aeval_algHom_apply, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  induction f using Polynomial.induction_on' with
  | add _ _ hf₁ hf₂ => rw [map_add, map_add, mul_add, add_mul, hf₁, hf₂]
  | monomial n s =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.left_comm,
      (hsemi.pow_right n).eq, mul_assoc]

/-- Canonical $k$-algebra isomorphism $R = k[z][x; \alpha] \simeq_k \mathcal{O}_p(k^2)$. -/
def qhZXSubalgEquivQuantumPlane (k : Type*) [Field k] (p : k) :
    qhZXSubalg k p ≃ₐ[k] TauCeti.QuantumPlane p :=
  let toQP : qhZXSubalg k p →ₐ[k] TauCeti.QuantumPlane p :=
    TauCeti.OreExtension.liftAlgHom (Polynomial.aeval (TauCeti.QuantumPlane.y p))
      (TauCeti.QuantumPlane.x p) fun f ↦ by
        rw [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
        exact mul_aeval_qhBaseTwist (TauCeti.QuantumPlane.x_mul_y p) f
  let fromQP : TauCeti.QuantumPlane p →ₐ[k] qhZXSubalg k p :=
    TauCeti.QuantumPlane.lift TauCeti.OreExtension.X (TauCeti.OreExtension.C Polynomial.X) (by
      have h := TauCeti.OreExtension.X_mul_C (σ := qhBaseTwist k p) (δ := 0) Polynomial.X
      have htw : qhBaseTwist k p Polynomial.X = p • Polynomial.X := by
        rw [qhBaseTwist, Polynomial.aeval_X, Polynomial.smul_eq_C_mul]
      rwa [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, htw,
        map_smul, smul_mul_assoc] at h)
  AlgEquiv.ofAlgHom toQP fromQP
    (TauCeti.QuantumPlane.algHom_ext (by simp [toQP, fromQP]) (by simp [toQP, fromQP]))
    (TauCeti.OreExtension.algHom_ext
      (fun f ↦ by
        have h : (fromQP.comp toQP).comp TauCeti.OreExtension.CAlgHom =
            TauCeti.OreExtension.CAlgHom := Polynomial.algHom_ext (by simp [toQP, fromQP])
        simpa using DFunLike.congr_fun h f)
      (by simp [toQP, fromQP]))

section OrePresentation
variable {k : Type*} [Field k] {p q : k}
/-- `qhBaseTwist` sends $z$ (`Polynomial.X`) to $p z$. -/
@[simp, grind =] theorem qhBaseTwist_X : qhBaseTwist k p Polynomial.X = p • Polynomial.X := by
  rw [qhBaseTwist, Polynomial.aeval_X, Polynomial.smul_eq_C_mul]

/-- `qhBaseTwist` fixes scalar constants. -/
@[simp, grind =] theorem qhBaseTwist_C (c : k) :
    qhBaseTwist k p (Polynomial.C c) = Polynomial.C c := by
  rw [Polynomial.C_eq_algebraMap, AlgHom.commutes]
private theorem qhBaseTwist_comp_inv_apply (hp : p ≠ 0) (f : Polynomial k) :
    qhBaseTwist k p⁻¹ (qhBaseTwist k p f) = f := by
  have h : (qhBaseTwist k p⁻¹).comp (qhBaseTwist k p) = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext; simp [smul_smul, mul_inv_cancel₀ hp]
  exact DFunLike.congr_fun h f
private theorem qhBaseTwist_inv_comp_apply (hp : p ≠ 0) (f : Polynomial k) :
    qhBaseTwist k p (qhBaseTwist k p⁻¹ f) = f := by
  have h : (qhBaseTwist k p).comp (qhBaseTwist k p⁻¹) = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext; simp [smul_smul, inv_mul_cancel₀ hp]
  exact DFunLike.congr_fun h f

/-- When $p \ne 0$, `qhBaseTwist k p` is bijective. -/
theorem qhBaseTwist_bijective (hp : p ≠ 0) : Function.Bijective (qhBaseTwist k p) :=
  ⟨Function.LeftInverse.injective (qhBaseTwist_comp_inv_apply hp),
    Function.RightInverse.surjective (qhBaseTwist_inv_comp_apply hp)⟩

/-- `qhZXSubalgEquivQuantumPlane` sends `X` ($x$) to `QuantumPlane.x p`. -/
@[simp, grind =] theorem qhZXSubalgEquivQuantumPlane_X :
    qhZXSubalgEquivQuantumPlane k p TauCeti.OreExtension.X = TauCeti.QuantumPlane.x p :=
  TauCeti.OreExtension.liftAlgHom_X _ _ _

/-- `qhZXSubalgEquivQuantumPlane` sends `C Polynomial.X` ($z$) to `QuantumPlane.y p`. -/
@[simp, grind =] theorem qhZXSubalgEquivQuantumPlane_z :
    qhZXSubalgEquivQuantumPlane k p (TauCeti.OreExtension.C Polynomial.X) =
      TauCeti.QuantumPlane.y p :=
  (TauCeti.OreExtension.liftAlgHom_C _ _ _ Polynomial.X).trans
    (Polynomial.aeval_X (TauCeti.QuantumPlane.y p))
private def qhZXRescale (cx cz : k) : qhZXSubalg k p →ₐ[k] qhZXSubalg k p :=
  TauCeti.OreExtension.liftAlgHom
    (TauCeti.OreExtension.CAlgHom.comp (qhBaseTwist k cz)) (cx • TauCeti.OreExtension.X) fun f ↦ by
      rw [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
      have hcomm : (qhBaseTwist k p).comp (qhBaseTwist k cz) =
          (qhBaseTwist k cz).comp (qhBaseTwist k p) := Polynomial.algHom_ext (by
        simp only [AlgHom.comp_apply, qhBaseTwist_X, map_smul, smul_smul, mul_comm p cz])
      have hXC := TauCeti.OreExtension.X_mul_C (σ := qhBaseTwist k p) (δ := 0) (qhBaseTwist k cz f)
      rw [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero] at hXC
      simp only [AlgHom.comp_apply, TauCeti.OreExtension.CAlgHom_eq_C, smul_mul_assoc,
        mul_smul_comm, hXC]
      congr 3; exact DFunLike.congr_fun hcomm f

/-- Automorphism $\beta$ of $R = k[z][x; \alpha]$ with $\beta(z) = p^{-1} z, \beta(x) = q x$. -/
def qhSecondAut (hp : p ≠ 0) (hq : q ≠ 0) : qhZXSubalg k p ≃ₐ[k] qhZXSubalg k p :=
  AlgEquiv.ofAlgHom (qhZXRescale q p⁻¹) (qhZXRescale q⁻¹ p)
    (TauCeti.OreExtension.algHom_ext
      (fun f ↦ by simp [qhZXRescale, qhBaseTwist_comp_inv_apply hp])
      (by simp [qhZXRescale, smul_smul, inv_mul_cancel₀ hq]))
    (TauCeti.OreExtension.algHom_ext
      (fun f ↦ by simp [qhZXRescale, qhBaseTwist_inv_comp_apply hp])
      (by simp [qhZXRescale, smul_smul, mul_inv_cancel₀ hq]))

/-- Algebra endomorphism $\beta : R \to_k R$ underlying `qhSecondAut hp hq`. -/
def qhSecondTwist (hp : p ≠ 0) (hq : q ≠ 0) : qhZXSubalg k p →ₐ[k] qhZXSubalg k p :=
  (qhSecondAut hp hq).toAlgHom

/-- `qhSecondTwist hp hq` is bijective. -/
theorem qhSecondTwist_bijective (hp : p ≠ 0) (hq : q ≠ 0) :
    Function.Bijective (qhSecondTwist hp hq) := (qhSecondAut hp hq).bijective

/-- $\beta(x) = q x$ on the variable $x$ (`OreExtension.X`) of $R$. -/
@[simp, grind =] theorem qhSecondTwist_X (hp : p ≠ 0) (hq : q ≠ 0) :
    qhSecondTwist hp hq TauCeti.OreExtension.X = q • TauCeti.OreExtension.X :=
  TauCeti.OreExtension.liftAlgHom_X _ _ _

/-- On any $f(z) \in k[z]$, $\beta(f(z)) = f(p^{-1} z)$. -/
@[simp, grind =] theorem qhSecondTwist_C (hp : p ≠ 0) (hq : q ≠ 0) (f : Polynomial k) :
    qhSecondTwist hp hq (TauCeti.OreExtension.C f) =
      TauCeti.OreExtension.C (qhBaseTwist k p⁻¹ f) :=
  (TauCeti.OreExtension.liftAlgHom_C _ _ _ f).trans (by simp)

/-- $\beta(z) = p^{-1} z$ on $z$ (`OreExtension.C Polynomial.X`). -/
@[grind =] theorem qhSecondTwist_z (hp : p ≠ 0) (hq : q ≠ 0) :
    qhSecondTwist hp hq (TauCeti.OreExtension.C Polynomial.X) =
      p⁻¹ • TauCeti.OreExtension.C Polynomial.X := by rw [qhSecondTwist_C, qhBaseTwist_X, map_smul]
private def qhDiagonalMap (hp : p ≠ 0) (hq : q ≠ 0) :
    qhZXSubalg k p →ₐ[k] Matrix (Fin 2) (Fin 2) (qhZXSubalg k p) :=
  (Matrix.diagonalAlgHom k).comp (AlgHom.pi ![qhSecondTwist hp hq, AlgHom.id k _])
private theorem qhDiagonalMap_apply (hp : p ≠ 0) (hq : q ≠ 0) (r : qhZXSubalg k p) :
    qhDiagonalMap hp hq r = Matrix.diagonal ![qhSecondTwist hp hq r, r] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
private def qhXMatrix (p q : k) : Matrix (Fin 2) (Fin 2) (qhZXSubalg k p) :=
  fun i j ↦ if i = 0 then
    if j = 0 then q • TauCeti.OreExtension.X else TauCeti.OreExtension.C Polynomial.X
  else if j = 0 then 0 else TauCeti.OreExtension.X
private def qhTriangularMap (hp : p ≠ 0) (hq : q ≠ 0) :
    qhZXSubalg k p →ₐ[k] Matrix (Fin 2) (Fin 2) (qhZXSubalg k p) :=
  TauCeti.OreExtension.liftAlgHom
    ((qhDiagonalMap hp hq).comp TauCeti.OreExtension.CAlgHom) (qhXMatrix p q) fun f ↦ by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [qhXMatrix, qhDiagonalMap_apply, Matrix.mul_apply, Fin.sum_univ_two,
          TauCeti.OreExtension.X_mul_C, ← TauCeti.OreExtension.C_mul, mul_comm Polynomial.X,
          qhBaseTwist_comp_inv_apply hp, qhBaseTwist_inv_comp_apply hp]
private theorem qhTriangularMap_shape (hp : p ≠ 0) (hq : q ≠ 0) (r : qhZXSubalg k p) :
    qhTriangularMap hp hq r 0 0 = qhSecondTwist hp hq r ∧
      qhTriangularMap hp hq r 1 0 = 0 ∧ qhTriangularMap hp hq r 1 1 = r := by
  induction r using TauCeti.OreExtension.induction_on_mul with
  | C f => simp [qhTriangularMap, qhDiagonalMap_apply]
  | X => simp [qhTriangularMap, qhXMatrix]
  | add _ _ hr₁ hr₂ => simp [hr₁.1, hr₁.2.1, hr₁.2.2, hr₂.1, hr₂.2.1, hr₂.2.2]
  | mul _ _ hr₁ hr₂ =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hr₁.1, hr₁.2.1, hr₁.2.2, hr₂.1, hr₂.2.1, hr₂.2.2]

/-- The $\beta$-derivation $\delta$ on $R = k[z][x; \alpha]$ with $\delta(z) = 0, \delta(x) = z$. -/
def qhSecondDeriv (hp : p ≠ 0) (hq : q ≠ 0) : TauCeti.SigmaDerivation (qhSecondTwist hp hq) :=
  TauCeti.SigmaDerivation.ofMatrix (qhTriangularMap hp hq)
    (fun r ↦ (qhTriangularMap_shape hp hq r).1) (fun r ↦ (qhTriangularMap_shape hp hq r).2.2)

/-- $\delta(x) = z$ on the generator $x$ (`OreExtension.X`) of $R$. -/
@[simp, grind =] theorem qhSecondDeriv_X (hp : p ≠ 0) (hq : q ≠ 0) :
    qhSecondDeriv hp hq TauCeti.OreExtension.X = TauCeti.OreExtension.C Polynomial.X := by
  simp [qhSecondDeriv, qhTriangularMap, qhXMatrix]

/-- $\delta$ vanishes identically on $k[z] \subseteq R$. -/
@[simp, grind =] theorem qhSecondDeriv_C (hp : p ≠ 0) (hq : q ≠ 0) (f : Polynomial k) :
    qhSecondDeriv hp hq (TauCeti.OreExtension.C f) = 0 := by
  simp [qhSecondDeriv, qhTriangularMap, qhDiagonalMap_apply]
private def qhToOreExtension (hp : p ≠ 0) (hq : q ≠ 0) : QuantumHeisenberg k p q →ₐ[k]
      TauCeti.OreExtension (qhSecondTwist hp hq) (qhSecondDeriv hp hq) :=
  qhLiftAlgHom (TauCeti.OreExtension.C TauCeti.OreExtension.X) TauCeti.OreExtension.X
    (TauCeti.OreExtension.C (TauCeti.OreExtension.C Polynomial.X))
    (by simp [← TauCeti.OreExtension.C_mul, TauCeti.OreExtension.X_mul_C, smul_smul,
          inv_mul_cancel₀ hp])
    (by simp [TauCeti.OreExtension.X_mul_C, smul_smul, mul_inv_cancel₀ hp])
    (by simp [TauCeti.OreExtension.X_mul_C])
private def qhFromZXSubalg (hp : p ≠ 0) : qhZXSubalg k p →ₐ[k] QuantumHeisenberg k p q :=
  TauCeti.OreExtension.liftAlgHom (Polynomial.aeval (qhZ k p q)) (qhX k p q) fun f ↦ by
    simpa using mul_aeval_qhBaseTwist (qhX_mul_qhZ hp) f
private def qhFromOreExtension (hp : p ≠ 0) (hq : q ≠ 0) :
    TauCeti.OreExtension (qhSecondTwist hp hq) (qhSecondDeriv hp hq) →ₐ[k]
      QuantumHeisenberg k p q :=
  TauCeti.OreExtension.liftAlgHom (qhFromZXSubalg hp) (qhY k p q) fun r ↦ by
    induction r using TauCeti.OreExtension.induction_on_mul with
    | C f => simpa [qhFromZXSubalg] using mul_aeval_qhBaseTwist (qhY_mul_qhZ hp) f
    | X => simp [qhFromZXSubalg, qhY_mul_qhX]
    | add _ _ hr₁ hr₂ => simp only [map_add, mul_add, add_mul, hr₁, hr₂]; abel
    | mul _ _ hr₁ hr₂ =>
      rw [map_mul, TauCeti.SigmaDerivation.leibniz, map_add, map_mul, map_mul, map_mul, map_mul,
        ← mul_assoc, hr₁, add_mul, mul_assoc, hr₂, mul_add, ← mul_assoc]; abel

/-- Iterated skew polynomial isomorphism $\mathcal{H}_{p,q} \simeq_k R[y; \beta, \delta]$. -/
def qhOreExtensionAlgEquiv (hp : p ≠ 0) (hq : q ≠ 0) : QuantumHeisenberg k p q ≃ₐ[k]
      TauCeti.OreExtension (qhSecondTwist hp hq) (qhSecondDeriv hp hq) :=
  AlgEquiv.ofAlgHom (qhToOreExtension hp hq) (qhFromOreExtension hp hq)
    (TauCeti.OreExtension.algHom_ext
      (fun r ↦ by
        have hP : ((qhToOreExtension hp hq).comp (qhFromZXSubalg hp)).comp
            TauCeti.OreExtension.CAlgHom =
            TauCeti.OreExtension.CAlgHom.comp TauCeti.OreExtension.CAlgHom :=
          Polynomial.algHom_ext (by simp [qhToOreExtension, qhFromZXSubalg])
        have hZX : (qhToOreExtension hp hq).comp (qhFromZXSubalg hp) =
            TauCeti.OreExtension.CAlgHom :=
          TauCeti.OreExtension.algHom_ext (fun f ↦ by simpa using DFunLike.congr_fun hP f)
            (by simp [qhToOreExtension, qhFromZXSubalg])
        simpa [qhFromOreExtension] using DFunLike.congr_fun hZX r)
      (by simp [qhToOreExtension, qhFromOreExtension]))
    (qhAlgHom_ext (by simp [qhToOreExtension, qhFromOreExtension, qhFromZXSubalg])
      (by simp [qhToOreExtension, qhFromOreExtension])
      (by simp [qhToOreExtension, qhFromOreExtension, qhFromZXSubalg]))

/-- `qhOreExtensionAlgEquiv` sends `qhX` to `C X`. -/
@[simp, grind =] theorem qhOreExtensionAlgEquiv_qhX (hp : p ≠ 0) (hq : q ≠ 0) :
    qhOreExtensionAlgEquiv hp hq (qhX k p q) = TauCeti.OreExtension.C TauCeti.OreExtension.X := by
  simp [qhOreExtensionAlgEquiv, qhToOreExtension]

/-- `qhOreExtensionAlgEquiv` sends `qhY` to `X`. -/
@[simp, grind =] theorem qhOreExtensionAlgEquiv_qhY (hp : p ≠ 0) (hq : q ≠ 0) :
    qhOreExtensionAlgEquiv hp hq (qhY k p q) = TauCeti.OreExtension.X := by
  simp [qhOreExtensionAlgEquiv, qhToOreExtension]

/-- `qhOreExtensionAlgEquiv` sends `qhZ` to `C (C Polynomial.X)`. -/
@[simp, grind =] theorem qhOreExtensionAlgEquiv_qhZ (hp : p ≠ 0) (hq : q ≠ 0) :
    qhOreExtensionAlgEquiv hp hq (qhZ k p q) =
      TauCeti.OreExtension.C (TauCeti.OreExtension.C Polynomial.X) := by
  simp [qhOreExtensionAlgEquiv, qhToOreExtension]

/-- PBW $k$-basis $\{z^i x^j y^m \mid (i, j, m) \in \mathbb{N}^3\}$ of `QuantumHeisenberg k p q`. -/
def qhPBWBasis (hp : p ≠ 0) (hq : q ≠ 0) : Module.Basis (ℕ × ℕ × ℕ) k (QuantumHeisenberg k p q) :=
  ((((Polynomial.basisMonomials k).smulTower
      (TauCeti.OreExtension.monomialBasis (σ := qhBaseTwist k p) (δ := 0))).smulTower
      (TauCeti.OreExtension.monomialBasis
        (σ := qhSecondTwist hp hq) (δ := qhSecondDeriv hp hq))).map
      (qhOreExtensionAlgEquiv hp hq).symm.toLinearEquiv).reindex (Equiv.prodAssoc ℕ ℕ ℕ)

/-- The PBW basis element indexed by `ijk : ℕ × ℕ × ℕ` is $z^{ijk.1} x^{ijk.2.1} y^{ijk.2.2}$. -/
@[simp, grind =] theorem qhPBWBasis_apply (hp : p ≠ 0) (hq : q ≠ 0) (ijk : ℕ × ℕ × ℕ) :
    qhPBWBasis hp hq ijk = qhZ k p q ^ ijk.1 * qhX k p q ^ ijk.2.1 * qhY k p q ^ ijk.2.2 := by
  rw [qhPBWBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  change (qhOreExtensionAlgEquiv hp hq).symm
      ((((Polynomial.basisMonomials k).smulTower TauCeti.OreExtension.monomialBasis).smulTower
        TauCeti.OreExtension.monomialBasis) ((ijk.1, ijk.2.1), ijk.2.2)) = _
  rw [Module.Basis.smulTower_apply, Module.Basis.smulTower_apply, Polynomial.coe_basisMonomials,
    TauCeti.OreExtension.monomialBasis_apply, TauCeti.OreExtension.monomialBasis_apply,
    TauCeti.OreExtension.smul_eq_C_mul, TauCeti.OreExtension.smul_eq_C_mul,
    ← TauCeti.OreExtension.X_pow_eq_monomial, ← TauCeti.OreExtension.X_pow_eq_monomial]
  dsimp only; rw [← Polynomial.X_pow_eq_monomial,
    ← TauCeti.OreExtension.CAlgHom_eq_C, ← TauCeti.OreExtension.CAlgHom_eq_C]
  simp only [map_mul, map_pow, TauCeti.OreExtension.CAlgHom_eq_C,
    ← qhOreExtensionAlgEquiv_qhZ hp hq, ← qhOreExtensionAlgEquiv_qhX hp hq,
    ← qhOreExtensionAlgEquiv_qhY hp hq, AlgEquiv.symm_apply_apply]

/-- For $p \ne 0$ and $q \ne 0$, `QuantumHeisenberg k p q` is a domain. -/
theorem qh_isDomain (hp : p ≠ 0) (hq : q ≠ 0) : IsDomain (QuantumHeisenberg k p q) := by
  have _ : IsDomain (qhZXSubalg k p) :=
    TauCeti.OreExtension.isDomain (qhBaseTwist_bijective hp).injective
  have _ : IsDomain (TauCeti.OreExtension (qhSecondTwist hp hq) (qhSecondDeriv hp hq)) :=
    TauCeti.OreExtension.isDomain (qhSecondTwist_bijective hp hq).injective
  exact MulEquiv.isDomain _ (qhOreExtensionAlgEquiv hp hq).toMulEquiv

/-- For $p \ne 0$ and $q \ne 0$, `QuantumHeisenberg k p q` is a prime ring. -/
theorem qh_isPrimeRing (hp : p ≠ 0) (hq : q ≠ 0) : IsPrimeRing (QuantumHeisenberg k p q) :=
  @isPrimeRing_of_isDomain _ _ (qh_isDomain hp hq)

/-- For $p \ne 0$ and $q \ne 0$, `QuantumHeisenberg k p q` is left Noetherian. -/
theorem qh_isNoetherianRing (hp : p ≠ 0) (hq : q ≠ 0) :
    IsNoetherianRing (QuantumHeisenberg k p q) := by
  have _ : IsNoetherianRing (qhZXSubalg k p) :=
    TauCeti.OreExtension.isNoetherianRing_of_bijective (qhBaseTwist_bijective hp)
  have _ : IsNoetherianRing
      (TauCeti.OreExtension (qhSecondTwist hp hq) (qhSecondDeriv hp hq)) :=
    TauCeti.OreExtension.isNoetherianRing_of_bijective (qhSecondTwist_bijective hp hq)
  exact isNoetherianRing_of_ringEquiv _ (qhOreExtensionAlgEquiv hp hq).symm.toRingEquiv

/-- For $p \ne 0$ and $q \ne 0$, `(QuantumHeisenberg k p q)ᵐᵒᵖ` is left Noetherian. -/
theorem qh_isNoetherianRing_mulOpposite (hp : p ≠ 0) (hq : q ≠ 0) :
    IsNoetherianRing (QuantumHeisenberg k p q)ᵐᵒᵖ := by
  let ePolyOp : Polynomial k ≃+* (Polynomial k)ᵐᵒᵖ :=
    { MulOpposite.opAddEquiv with map_mul' := fun a b ↦ by simp [mul_comm] }
  have _ : IsNoetherianRing (Polynomial k)ᵐᵒᵖ := isNoetherianRing_of_ringEquiv _ ePolyOp
  have _ : IsNoetherianRing (qhZXSubalg k p)ᵐᵒᵖ :=
    TauCeti.OreExtension.isNoetherianRing_mulOpposite_of_bijective (qhBaseTwist_bijective hp)
  have _ : IsNoetherianRing
      (TauCeti.OreExtension (qhSecondTwist hp hq) (qhSecondDeriv hp hq))ᵐᵒᵖ :=
    TauCeti.OreExtension.isNoetherianRing_mulOpposite_of_bijective (qhSecondTwist_bijective hp hq)
  exact isNoetherianRing_of_ringEquiv _ (qhOreExtensionAlgEquiv hp hq).toRingEquiv.op.symm
end OrePresentation

/-! ### 4. Normal elements $z, \theta$, $(p, q)$-numbers, commutation powers, and central powers -/

section NormalAndCommutation
variable {k : Type*} [Field k] {p q : k}
private theorem qh_isNormalElement_of_generators {w : QuantumHeisenberg k p q}
    (hx : (∃ b, w * qhX k p q = b * w) ∧ (∃ c, qhX k p q * w = w * c))
    (hy : (∃ b, w * qhY k p q = b * w) ∧ (∃ c, qhY k p q * w = w * c))
    (hz : (∃ b, w * qhZ k p q = b * w) ∧ (∃ c, qhZ k p q * w = w * c)) :
    Ring.IsNormalElement w := by
  have hAll : ∀ a : QuantumHeisenberg k p q,
      (∃ b, w * a = b * w) ∧ (∃ c, a * w = w * c) := fun a ↦ by
    induction a using qhInduction with
    | hAlg s =>
      exact ⟨⟨algebraMap k _ s, (Algebra.commutes s w).symm⟩,
        ⟨algebraMap k _ s, Algebra.commutes s w⟩⟩
    | hX => exact hx | hY => exact hy | hZ => exact hz | hAdd _ _ ha₁ ha₂ =>
      rcases ha₁ with ⟨⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩⟩; rcases ha₂ with ⟨⟨b₂, hb₂⟩, ⟨c₂, hc₂⟩⟩
      exact ⟨⟨b₁ + b₂, by rw [mul_add, hb₁, hb₂, add_mul]⟩,
        ⟨c₁ + c₂, by rw [add_mul, hc₁, hc₂, mul_add]⟩⟩
    | hMul _ _ ha₁ ha₂ =>
      rcases ha₁ with ⟨⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩⟩; rcases ha₂ with ⟨⟨b₂, hb₂⟩, ⟨c₂, hc₂⟩⟩
      exact ⟨⟨b₁ * b₂, by rw [← mul_assoc, hb₁, mul_assoc, hb₂, ← mul_assoc]⟩,
        ⟨c₁ * c₂, by rw [mul_assoc, hc₂, ← mul_assoc, hc₁, mul_assoc]⟩⟩
  exact ⟨fun a ↦ (hAll a).1, fun a ↦ (hAll a).2⟩

/-- Right action of `qhTheta` on a right `QuantumHeisenberg k p q`-module $M$. -/
theorem op_qhTheta_smul {M : Type*} [AddCommGroup M] [Module k M]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ M] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ M]
    (m : M) : MulOpposite.op (qhTheta k p q) • m =
      MulOpposite.op (qhX k p q) • (MulOpposite.op (qhY k p q) • m) -
        p⁻¹ • (MulOpposite.op (qhY k p q) • (MulOpposite.op (qhX k p q) • m)) := by
  rw [qhTheta, MulOpposite.op_sub, sub_smul, MulOpposite.op_mul, mul_smul, MulOpposite.op_smul,
    IsScalarTower.smul_assoc, MulOpposite.op_mul, mul_smul]

/-- Decomposition $\theta = (q - p^{-1}) x y + z$ in `QuantumHeisenberg k p q`. -/
theorem qhTheta_eq_xy_add_z : qhTheta k p q = (q - p⁻¹) • (qhX k p q * qhY k p q) + qhZ k p q := by
  rw [qhTheta, qhY_mul_qhX, sub_smul]; abel

/-- Decomposition $\theta = (1 - p^{-1} q^{-1}) y x + p^{-1} q^{-1} z$ when $q \ne 0$. -/
theorem qhTheta_eq_yx_add_z (hq : q ≠ 0) : qhTheta k p q =
      (1 - p⁻¹ * q⁻¹) • (qhY k p q * qhX k p q) + (p⁻¹ * q⁻¹) • qhZ k p q := by
  rw [qhTheta, qhX_mul_qhY hq, smul_sub, smul_sub, smul_smul, smul_smul, sub_smul, one_smul]; abel

/-- Commutation relation $\theta z = z \theta$ when $p \ne 0$. -/
theorem qhTheta_mul_qhZ (hp : p ≠ 0) : qhTheta k p q * qhZ k p q = qhZ k p q * qhTheta k p q := by
  have hxy : qhZ k p q * (qhX k p q * qhY k p q) = (qhX k p q * qhY k p q) * qhZ k p q := by
    rw [← mul_assoc, qhZ_mul_qhX, smul_mul_assoc, mul_assoc, qhZ_mul_qhY, mul_smul_comm, smul_smul,
      inv_mul_cancel₀ hp, one_smul, mul_assoc]
  rw [qhTheta_eq_xy_add_z, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hxy]

/-- Commutation relation $\theta x = q x \theta$ in `QuantumHeisenberg k p q`. -/
theorem qhTheta_mul_qhX : qhTheta k p q * qhX k p q = q • (qhX k p q * qhTheta k p q) := by
  rw [qhTheta_eq_xy_add_z, add_mul, mul_add, smul_mul_assoc, mul_assoc, qhY_mul_qhX, mul_add,
    mul_smul_comm, qhZ_mul_qhX, smul_add, smul_smul, mul_smul_comm (q - p⁻¹), smul_add, smul_smul,
    ← mul_assoc, add_assoc, ← add_smul, sub_add_cancel, mul_comm (q - p⁻¹) q]

/-- Inverted commutation relation $x \theta = q^{-1} \theta x$ when $q \ne 0$. -/
theorem qhX_mul_qhTheta (hq : q ≠ 0) :
    qhX k p q * qhTheta k p q = q⁻¹ • (qhTheta k p q * qhX k p q) := by
  rw [qhTheta_mul_qhX, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Commutation relation $y \theta = q \theta y$ when $p \ne 0$. -/
theorem qhY_mul_qhTheta (hp : p ≠ 0) :
    qhY k p q * qhTheta k p q = q • (qhTheta k p q * qhY k p q) := by
  rw [qhTheta_eq_xy_add_z, mul_add, add_mul, mul_smul_comm, ← mul_assoc, qhY_mul_qhX, add_mul,
    smul_mul_assoc, qhY_mul_qhZ hp, smul_add, smul_smul, smul_mul_assoc (q - p⁻¹), smul_add,
    smul_smul, add_assoc, ← add_smul, sub_add_cancel, mul_comm (q - p⁻¹) q]

/-- Commutation relation $\theta y = q^{-1} y \theta$ when $p \ne 0$ and $q \ne 0$. -/
theorem qhTheta_mul_qhY (hp : p ≠ 0) (hq : q ≠ 0) :
    qhTheta k p q * qhY k p q = q⁻¹ • (qhY k p q * qhTheta k p q) := by
  rw [qhY_mul_qhTheta hp, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- For $p \ne 0$ and $q \ne 0$, the generator $z$ is nonzero in `QuantumHeisenberg k p q`. -/
theorem qhZ_ne_zero (hp : p ≠ 0) (hq : q ≠ 0) : qhZ k p q ≠ 0 := by
  have hEq : qhPBWBasis hp hq (1, 0, 0) = qhZ k p q := by simp
  exact hEq ▸ (qhPBWBasis hp hq).ne_zero (1, 0, 0)

/-- For $p \ne 0$ and $q \ne 0$, the element $\theta$ is nonzero in `QuantumHeisenberg k p q`. -/
theorem qhTheta_ne_zero (hp : p ≠ 0) (hq : q ≠ 0) : qhTheta k p q ≠ 0 := by
  intro hzero
  have hTheta : qhTheta k p q =
      (q - p⁻¹) • qhPBWBasis hp hq (0, 1, 1) + qhPBWBasis hp hq (1, 0, 0) := by
    simp [qhTheta_eq_xy_add_z]
  have hcoord := congrArg (fun u ↦ (qhPBWBasis hp hq).repr u (1, 0, 0)) (hTheta.symm.trans hzero)
  simp only [map_add, map_smul, Module.Basis.repr_self, map_zero, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hcoord
  rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, mul_zero, zero_add] at hcoord
  exact one_ne_zero hcoord

/-- When $p \ne 0$, the generator $z$ is a normal element of `QuantumHeisenberg k p q`. -/
theorem isNormalElement_qhZ (hp : p ≠ 0) : Ring.IsNormalElement (qhZ k p q) :=
  qh_isNormalElement_of_generators
    ⟨⟨p⁻¹ • qhX k p q, by rw [qhZ_mul_qhX, smul_mul_assoc]⟩,
      ⟨p • qhX k p q, by rw [qhX_mul_qhZ hp, mul_smul_comm]⟩⟩
    ⟨⟨p • qhY k p q, by rw [qhZ_mul_qhY, smul_mul_assoc]⟩,
      ⟨p⁻¹ • qhY k p q, by rw [qhY_mul_qhZ hp, mul_smul_comm]⟩⟩
    ⟨⟨qhZ k p q, rfl⟩, ⟨qhZ k p q, rfl⟩⟩

/-- When $p \ne 0$ and $q \ne 0$, $\theta$ is a normal element of `QuantumHeisenberg k p q`. -/
theorem isNormalElement_qhTheta (hp : p ≠ 0) (hq : q ≠ 0) : Ring.IsNormalElement (qhTheta k p q) :=
  qh_isNormalElement_of_generators
    ⟨⟨q • qhX k p q, by rw [qhTheta_mul_qhX, smul_mul_assoc]⟩,
      ⟨q⁻¹ • qhX k p q, by rw [qhX_mul_qhTheta hq, mul_smul_comm]⟩⟩
    ⟨⟨q⁻¹ • qhY k p q, by rw [qhTheta_mul_qhY hp hq, smul_mul_assoc]⟩,
      ⟨q • qhY k p q, by rw [qhY_mul_qhTheta hp, mul_smul_comm]⟩⟩
    ⟨⟨qhZ k p q, qhTheta_mul_qhZ (q := q) hp⟩, ⟨qhZ k p q, (qhTheta_mul_qhZ (q := q) hp).symm⟩⟩

/-- Definitional unfolding of `pqNumber`. -/
theorem pqNumber_def (p q : k) (n : ℕ) :
    pqNumber p q n = ∑ i ∈ Finset.range n, q ^ i * (p⁻¹) ^ (n - 1 - i) := (rfl)

/-- $[0]_{p,q} = 0$. -/
@[simp, grind =] theorem pqNumber_zero (p q : k) : pqNumber p q 0 = 0 := by simp [pqNumber]

/-- $[1]_{p,q} = 1$. -/
@[simp, grind =] theorem pqNumber_one (p q : k) : pqNumber p q 1 = 1 := by simp [pqNumber]

/-- Lower-end recurrence $[n + 1]_{p,q} = p^{-n} + q [n]_{p,q}$. -/
theorem pqNumber_succ (p q : k) (n : ℕ) :
    pqNumber p q (n + 1) = (p⁻¹) ^ n + q * pqNumber p q n := by
  rw [pqNumber, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, add_comm]; congr 1
  rw [pqNumber, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
  rw [hsub, pow_succ', mul_assoc]

/-- Upper-end recurrence $[n + 1]_{p,q} = q^n + p^{-1} [n]_{p,q}$. -/
theorem pqNumber_succ' (p q : k) (n : ℕ) :
    pqNumber p q (n + 1) = q ^ n + p⁻¹ * pqNumber p q n := by
  rw [pqNumber, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    add_comm]; congr 1
  rw [pqNumber, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < n := Finset.mem_range.mp hi
  have hsub : n - i = n - 1 - i + 1 := by omega
  rw [hsub, pow_succ']; ring

/-- Polynomial telescoping identity $(q - p^{-1}) [n]_{p,q} = q^n - p^{-n}$. -/
theorem mul_pqNumber_eq_sub (p q : k) (n : ℕ) :
    (q - p⁻¹) * pqNumber p q n = q ^ n - (p⁻¹) ^ n := by
  have hEq := (pqNumber_succ p q n).symm.trans (pqNumber_succ' p q n)
  calc (q - p⁻¹) * pqNumber p q n
      = ((p⁻¹) ^ n + q * pqNumber p q n) - p⁻¹ * pqNumber p q n - (p⁻¹) ^ n := by ring
    _ = (q ^ n + p⁻¹ * pqNumber p q n) - p⁻¹ * pqNumber p q n - (p⁻¹) ^ n := by rw [hEq]
    _ = q ^ n - (p⁻¹) ^ n := by ring

/-- Closed fraction formula $[n]_{p,q} = (q^n - p^{-n}) / (q - p^{-1})$ for $p \ne 0, p q \ne 1$. -/
theorem pqNumber_eq_div (hp : p ≠ 0) (hpq : p * q ≠ 1) (n : ℕ) :
    pqNumber p q n = (q ^ n - (p⁻¹) ^ n) / (q - p⁻¹) := by
  have hne : q - p⁻¹ ≠ 0 := fun hsub ↦ hpq (by rw [sub_eq_zero.mp hsub, mul_inv_cancel₀ hp])
  rw [eq_div_iff hne, mul_comm, mul_pqNumber_eq_sub]

/-- Inverse-parameter specialization $[n]_{q^{-1}, q} = n q^{n-1}$ for all $n \in \mathbb{N}$. -/
theorem pqNumber_inv_left (q : k) (n : ℕ) : pqNumber q⁻¹ q n = (n : k) * q ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [pqNumber, inv_inv, Nat.add_sub_cancel]
    have hsum : ∀ i ∈ Finset.range (m + 1), q ^ i * q ^ (m - i) = q ^ m := fun i hi ↦ by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]

/-- Root-of-unity vanishing: for $p \ne 0, p q \ne 1$, $[n]_{p,q} = 0 \iff (p q)^n = 1$. -/
theorem pqNumber_eq_zero_iff (hp : p ≠ 0) (hpq : p * q ≠ 1) {n : ℕ} :
    pqNumber p q n = 0 ↔ (p * q) ^ n = 1 := by
  have hne : q - p⁻¹ ≠ 0 := fun hsub ↦ hpq (by rw [sub_eq_zero.mp hsub, mul_inv_cancel₀ hp])
  rw [pqNumber_eq_div hp hpq n, div_eq_zero_iff, or_iff_left hne, sub_eq_zero]
  exact ⟨fun h ↦ by rw [mul_pow, h, ← mul_pow, mul_inv_cancel₀ hp, one_pow], fun h ↦
    mul_left_cancel₀ (pow_ne_zero n hp)
      (by rw [← mul_pow, h, ← mul_pow, mul_inv_cancel₀ hp, one_pow])⟩

/-- Scalar skew-commutation power rule: if $a b = c (b a)$, then $a b^n = c^n (b^n a)$. -/
theorem qh_smul_pow_comm {a b : QuantumHeisenberg k p q} {c : k}
    (h : a * b = c • (b * a)) (n : ℕ) : a * b ^ n = c ^ n • (b ^ n * a) := by
  have hs : SemiconjBy a b (c • b) := by rw [SemiconjBy, smul_mul_assoc, h]
  rw [(hs.pow_right n).eq, smul_pow, smul_mul_assoc]

/-- Commutation identity $y x^n = q^n x^n y + [n]_{p,q} x^{n-1} z$ for all $n \in \mathbb{N}$. -/
theorem qhY_mul_qhX_pow (n : ℕ) : qhY k p q * qhX k p q ^ n =
      q ^ n • (qhX k p q ^ n * qhY k p q) +
        pqNumber p q n • (qhX k p q ^ (n - 1) * qhZ k p q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [qhY_mul_qhX] | succ m =>
      rw [pow_succ (qhX k p q) (m + 1), ← mul_assoc, ih, add_mul, smul_mul_assoc, smul_mul_assoc,
        mul_assoc (qhX k p q ^ (m + 1)), qhY_mul_qhX, mul_add, mul_smul_comm, smul_add, smul_smul,
        ← pow_succ q (m + 1), ← mul_assoc (qhX k p q ^ (m + 1)), ← pow_succ (qhX k p q) (m + 1),
        Nat.add_sub_cancel, mul_assoc (qhX k p q ^ m), qhZ_mul_qhX, mul_smul_comm, smul_smul,
        ← mul_assoc (qhX k p q ^ m), ← pow_succ (qhX k p q) m, add_assoc, ← add_smul,
        mul_comm (pqNumber p q (m + 1)) p⁻¹, ← pqNumber_succ', Nat.add_sub_cancel]

/-- Commutation identity $y^n x = q^n x y^n + [n]_{p,q} z y^{n-1}$ when $p \ne 0$. -/
theorem qhY_pow_mul_qhX (hp : p ≠ 0) (n : ℕ) : qhY k p q ^ n * qhX k p q =
      q ^ n • (qhX k p q * qhY k p q ^ n) +
        pqNumber p q n • (qhZ k p q * qhY k p q ^ (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [qhY_mul_qhX] | succ m =>
      rw [pow_succ' (qhY k p q) (m + 1), mul_assoc, ih, mul_add, mul_smul_comm, mul_smul_comm,
        ← mul_assoc (qhY k p q), qhY_mul_qhX, add_mul, smul_mul_assoc, smul_add, smul_smul,
        ← pow_succ q (m + 1), mul_assoc (qhX k p q), ← pow_succ' (qhY k p q) (m + 1),
        Nat.add_sub_cancel, ← mul_assoc (qhY k p q), qhY_mul_qhZ hp, smul_mul_assoc, smul_smul,
        mul_assoc (qhZ k p q), ← pow_succ' (qhY k p q) m, add_assoc, ← add_smul,
        mul_comm (pqNumber p q (m + 1)) p⁻¹, ← pqNumber_succ', Nat.add_sub_cancel]

/-- If $p \ne 0$ and $p^l = 1$, then $z^l$ lies in the center of `QuantumHeisenberg k p q`. -/
theorem qhZ_pow_mem_center {l : ℕ} (hp : p ≠ 0) (hlp : p ^ l = 1) :
    qhZ k p q ^ l ∈ Subalgebra.center k (QuantumHeisenberg k p q) := by
  rw [qhMemCenter_iff]; exact ⟨by rw [qh_smul_pow_comm (qhX_mul_qhZ hp) l, hlp, one_smul],
    by rw [qh_smul_pow_comm (qhY_mul_qhZ hp) l, inv_pow, hlp, inv_one, one_smul],
    by rw [← pow_succ, ← pow_succ']⟩

/-- If $p \ne 0, q \ne 0, q^n = 1$, then $\theta^n$ is central in $\mathcal{H}_{p,q}$. -/
theorem qhTheta_pow_mem_center {n : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hnq : q ^ n = 1) :
    qhTheta k p q ^ n ∈ Subalgebra.center k (QuantumHeisenberg k p q) := by
  rw [qhMemCenter_iff]
  have hcomm : Commute (qhTheta k p q) (qhZ k p q) := qhTheta_mul_qhZ hp
  exact ⟨by rw [qh_smul_pow_comm (qhX_mul_qhTheta hq) n, inv_pow, hnq, inv_one, one_smul],
    by rw [qh_smul_pow_comm (qhY_mul_qhTheta hp) n, hnq, one_smul], (hcomm.pow_left n).eq⟩

/-- If $p \ne 0, p q \ne 1, p^l = 1, q^l = 1$, then $x^l$ is central in $\mathcal{H}_{p,q}$. -/
theorem qhX_pow_mem_center {l : ℕ}
    (hp : p ≠ 0) (hpq : p * q ≠ 1) (hlp : p ^ l = 1) (hlq : q ^ l = 1) :
    qhX k p q ^ l ∈ Subalgebra.center k (QuantumHeisenberg k p q) := by
  have hlpq : pqNumber p q l = 0 :=
    (pqNumber_eq_zero_iff hp hpq).mpr (by rw [mul_pow, hlp, hlq, mul_one])
  rw [qhMemCenter_iff]; exact ⟨by rw [← pow_succ, ← pow_succ'],
    by rw [qhY_mul_qhX_pow, hlq, hlpq, one_smul, zero_smul, add_zero],
    by rw [qh_smul_pow_comm qhZ_mul_qhX l, inv_pow, hlp, inv_one, one_smul]⟩

/-- If $p \ne 0, p q \ne 1, p^l = 1, q^l = 1$, then $y^l$ is central in $\mathcal{H}_{p,q}$. -/
theorem qhY_pow_mem_center {l : ℕ}
    (hp : p ≠ 0) (hpq : p * q ≠ 1) (hlp : p ^ l = 1) (hlq : q ^ l = 1) :
    qhY k p q ^ l ∈ Subalgebra.center k (QuantumHeisenberg k p q) := by
  have hlpq : pqNumber p q l = 0 :=
    (pqNumber_eq_zero_iff hp hpq).mpr (by rw [mul_pow, hlp, hlq, mul_one])
  rw [qhMemCenter_iff]
  exact ⟨by rw [qhY_pow_mul_qhX hp, hlq, hlpq, one_smul, zero_smul, add_zero],
    by rw [← pow_succ, ← pow_succ'], by rw [qh_smul_pow_comm qhZ_mul_qhY l, hlp, one_smul]⟩
end NormalAndCommutation
end Papers.arxiv_2402_03793
