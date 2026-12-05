module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wajid Mannan, "Periodic cohomology",
   arXiv:2401.03355, https://arxiv.org/abs/2401.03355v1, DOI:
   https://doi.org/10.4310/HHA.2008.v10.n2.a6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Homological.PeriodicCohomology

import Mathlib.Data.ZMod.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Projective.Basic

/-!
# Cohomological Period and Period-Two Cyclicity

This module formalizes Section 2 of Wajid Mannan's paper *Periodic cohomology*
(`arXiv:2401.03355v1`, *Homology, Homotopy and Applications* 10(2), 2008, 135–137):

1. **Equivalent characterizations of cohomological period `n > 0`** for a finite group `G`
   (`ConditionC1`, `ConditionC2`, `ConditionC3`, and `IsCohomologicalPeriod`).
2. **Periodicity transfer and homology consequences**: `ConditionC2 G n → ConditionC1 G n`,
   iterated periodicity `Ĥ^{a n + k}(G; ℤ) ≃ₗ[ℤ] Ĥ^{b n + k}(G; ℤ)` for all `a, b, k : ℤ`,
   `ConditionC1 G n → ConditionC3 G n`, `Ĥ^{-n}(G; ℤ) ≃ₗ[ℤ] ZMod |G|`, and
   `H_{n-1}(G; ℤ) ≃ₗ[ℤ] ZMod |G|` for `2 ≤ n`.
3. **Theorem 2.1 (`theorem_2_1`)**: if `2` is a cohomological period of a finite group `G` (under
   any of `ConditionC1 G 2`, `ConditionC2 G 2`, or `ConditionC3 G 2`), then `G` is cyclic.
4. **Joint non-vacuity witness** on the nontrivial cyclic group `Multiplicative (ZMod 2)`.

## Main declarations

- `Papers.arxiv_2401_03355.ConditionC1`, `Papers.arxiv_2401_03355.ConditionC2`,
  `Papers.arxiv_2401_03355.ConditionC3`, `Papers.arxiv_2401_03355.IsCohomologicalPeriod`:
  the three conditions $\mathcal{C}_1(n)$, $\mathcal{C}_2(n)$, $\mathcal{C}_3(n)$ and the
  predicate that `n > 0` is a cohomological period of `G`.
- `Papers.arxiv_2401_03355.conditionC2_implies_conditionC1`,
  `Papers.arxiv_2401_03355.conditionC1_tateCohomology_mul_add`,
  `Papers.arxiv_2401_03355.conditionC1_implies_conditionC3`,
  `Papers.arxiv_2401_03355.conditionC1_tateCohomology_neg`,
  `Papers.arxiv_2401_03355.conditionC1_groupHomology_pred`,
  `Papers.arxiv_2401_03355.conditionC2_groupHomology_pred`:
  implications among $\mathcal{C}_1(n)$, $\mathcal{C}_2(n)$, $\mathcal{C}_3(n)$ and integral
  homology at degree `n - 1`.
- `Papers.arxiv_2401_03355.theorem_2_1`,
  `Papers.arxiv_2401_03355.theorem_2_1_of_conditionC1`,
  `Papers.arxiv_2401_03355.theorem_2_1_of_conditionC2`,
  `Papers.arxiv_2401_03355.theorem_2_1_of_conditionC3`:
  Theorem 2.1 (if `2` is a cohomological period of a finite group `G`, then `G` is cyclic).
- `Papers.arxiv_2401_03355.isCohomologicalPeriod_multiplicative_zmod_two`:
  explicit non-vacuity witness on `Multiplicative (ZMod 2)` at period `2`.

## Source correspondence

In `main.tex` (Section 2, *Cohomological Period*):

* Condition $\mathcal{C}_1(n)$ (lines 146–150): `ConditionC1`,
  `conditionC1_tateCohomology_mul_add`.
* Condition $\mathcal{C}_2(n)$ (lines 152–155): `ConditionC2`, `conditionC2_implies_conditionC1`.
* Condition $\mathcal{C}_3(n)$ and homology remark (lines 156–161): `ConditionC3`,
  `conditionC1_implies_conditionC3`, `conditionC1_tateCohomology_neg`,
  `conditionC1_groupHomology_pred`, `conditionC2_groupHomology_pred`.
* Theorem 2.1 (lines 165–170): `theorem_2_1`, `theorem_2_1_of_conditionC1`,
  `theorem_2_1_of_conditionC2`, `theorem_2_1_of_conditionC3`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Rep TauCeti.TateCohomology

namespace Papers.arxiv_2401_03355

section Definitions

variable (G : Type) [Group G]

/-- Condition $\mathcal{C}_1(n)$ of Mannan (§2): `0 < n` and integral Tate cohomology of `G` with
trivial coefficients satisfies `Ĥ^{k+n}(G; ℤ) ≃ₗ[ℤ] Ĥ^k(G; ℤ)` for all `k : ℤ`. -/
def ConditionC1 [Finite G] (n : ℕ) : Prop :=
  let _ : Fintype G := Fintype.ofFinite G
  Rep.HasPeriodicTrivialTateCohomology G n

/-- Definitional unfolding of `ConditionC1`. -/
theorem conditionC1_def [Finite G] (n : ℕ) :
    ConditionC1 G n =
      (let _ : Fintype G := Fintype.ofFinite G
       0 < n ∧ ∀ k : ℤ,
         Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (k + n) ≃ₗ[ℤ]
           tateCohomology (Rep.trivial ℤ G ℤ) k)) :=
  rfl

/-- Logical characterization of `ConditionC1`. -/
@[simp, grind =]
theorem conditionC1_iff [Finite G] {n : ℕ} :
    ConditionC1 G n ↔
      0 < n ∧ ∀ k : ℤ,
        let _ : Fintype G := Fintype.ofFinite G
        Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (k + n) ≃ₗ[ℤ]
          tateCohomology (Rep.trivial ℤ G ℤ) k) :=
  Iff.rfl

/-- Condition $\mathcal{C}_2(n)$ of Mannan (§2): `0 < n` and there exists an exact sequence
`0 → ℤ → P_{n-1} → ⋯ → P_0 → ℤ → 0` of length `n` with `ℤ[G]`-projective middle terms `P_i`. -/
def ConditionC2 (n : ℕ) : Prop :=
  Rep.HasPeriodicProjectiveResolution G n

/-- Definitional unfolding of `ConditionC2`. -/
theorem conditionC2_def (n : ℕ) :
    ConditionC2 G n =
      (0 < n ∧ Nonempty (Rep.PeriodicProjectiveSequence (Rep.trivial ℤ G ℤ) n)) :=
  rfl

/-- Logical characterization of `ConditionC2`. -/
@[simp, grind =]
theorem conditionC2_iff {n : ℕ} :
    ConditionC2 G n ↔
      0 < n ∧ Nonempty (Rep.PeriodicProjectiveSequence (Rep.trivial ℤ G ℤ) n) :=
  Iff.rfl

/-- Condition $\mathcal{C}_3(n)$ of Mannan (§2): `0 < n` and
`Ĥ^n(G; ℤ) ≃ₗ[ℤ] ZMod (Nat.card G)`. -/
def ConditionC3 [Finite G] (n : ℕ) : Prop :=
  let _ : Fintype G := Fintype.ofFinite G
  Rep.HasCyclicTateCohomologyAt G n

/-- Definitional unfolding of `ConditionC3`. -/
theorem conditionC3_def [Finite G] (n : ℕ) :
    ConditionC3 G n =
      (let _ : Fintype G := Fintype.ofFinite G
       0 < n ∧ Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) n ≃ₗ[ℤ] ZMod (Nat.card G))) :=
  rfl

/-- Logical characterization of `ConditionC3`. -/
@[simp, grind =]
theorem conditionC3_iff [Finite G] {n : ℕ} :
    ConditionC3 G n ↔
      0 < n ∧
        let _ : Fintype G := Fintype.ofFinite G
        Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) n ≃ₗ[ℤ] ZMod (Nat.card G)) :=
  Iff.rfl

/-- `IsCohomologicalPeriod G n` asserts that `n > 0` is a cohomological period of the finite
group `G`, i.e., one of $\mathcal{C}_1(n)$, $\mathcal{C}_2(n)$, or $\mathcal{C}_3(n)$ holds. -/
def IsCohomologicalPeriod [Finite G] (n : ℕ) : Prop :=
  ConditionC1 G n ∨ ConditionC2 G n ∨ ConditionC3 G n

/-- Definitional unfolding of `IsCohomologicalPeriod`. -/
theorem isCohomologicalPeriod_def [Finite G] (n : ℕ) :
    IsCohomologicalPeriod G n = (ConditionC1 G n ∨ ConditionC2 G n ∨ ConditionC3 G n) :=
  rfl

/-- Logical characterization of `IsCohomologicalPeriod`. -/
@[simp, grind =]
theorem isCohomologicalPeriod_iff [Finite G] {n : ℕ} :
    IsCohomologicalPeriod G n ↔ ConditionC1 G n ∨ ConditionC2 G n ∨ ConditionC3 G n :=
  Iff.rfl

end Definitions

section Implications

variable {G : Type} [Group G] [Finite G]

/-- $\mathcal{C}_2(n) \implies \mathcal{C}_1(n)$: a periodic projective resolution of length `n`
implies `n`-periodicity of integral Tate cohomology in every degree. -/
theorem conditionC2_implies_conditionC1 {n : ℕ} (h : ConditionC2 G n) : ConditionC1 G n := by
  let _ : Fintype G := Fintype.ofFinite G
  exact Rep.HasPeriodicProjectiveResolution.hasPeriodicTrivialTateCohomology h

/-- Under $\mathcal{C}_1(n)$, integral Tate cohomology satisfies
`Ĥ^{a n + k}(G; ℤ) ≃ₗ[ℤ] Ĥ^{b n + k}(G; ℤ)` for all integers `a, b, k`. -/
theorem conditionC1_tateCohomology_mul_add {n : ℕ} (h : ConditionC1 G n) (a b k : ℤ) :
    let _ : Fintype G := Fintype.ofFinite G
    Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (a * n + k) ≃ₗ[ℤ]
      tateCohomology (Rep.trivial ℤ G ℤ) (b * n + k)) := by
  let _ : Fintype G := Fintype.ofFinite G
  exact Rep.HasPeriodicTrivialTateCohomology.nonempty_linearEquiv_mul_add h a b k

/-- $\mathcal{C}_1(n) \implies \mathcal{C}_3(n)$: `n`-periodicity of integral Tate cohomology
implies `Ĥ^n(G; ℤ) ≃ₗ[ℤ] ZMod (Nat.card G)`. -/
theorem conditionC1_implies_conditionC3 {n : ℕ} (h : ConditionC1 G n) : ConditionC3 G n := by
  let _ : Fintype G := Fintype.ofFinite G
  exact Rep.HasPeriodicTrivialTateCohomology.hasCyclicTateCohomologyAt h

/-- Under $\mathcal{C}_1(n)$, degree-`(-n)` Tate cohomology satisfies
`Ĥ^{-n}(G; ℤ) ≃ₗ[ℤ] ZMod (Nat.card G)`. -/
theorem conditionC1_tateCohomology_neg {n : ℕ} (h : ConditionC1 G n) :
    let _ : Fintype G := Fintype.ofFinite G
    Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) (-(n : ℤ)) ≃ₗ[ℤ] ZMod (Nat.card G)) := by
  let _ : Fintype G := Fintype.ofFinite G
  exact Rep.HasPeriodicTrivialTateCohomology.nonempty_tateCohomology_neg_linearEquiv_zmod_card h

/-- Under $\mathcal{C}_1(n)$ with `2 ≤ n`, integral group homology in degree `n - 1` satisfies
`H_{n-1}(G; ℤ) ≃ₗ[ℤ] ZMod (Nat.card G)`. -/
theorem conditionC1_groupHomology_pred {n : ℕ} (h : ConditionC1 G n) (hn2 : 2 ≤ n) :
    Nonempty (groupHomology (Rep.trivial ℤ G ℤ) (n - 1) ≃ₗ[ℤ] ZMod (Nat.card G)) := by
  let _ : Fintype G := Fintype.ofFinite G
  exact Rep.HasPeriodicTrivialTateCohomology.nonempty_groupHomology_pred_linearEquiv_zmod_card h hn2

/-- Under $\mathcal{C}_2(n)$ with `2 ≤ n`, integral group homology in degree `n - 1` satisfies
`H_{n-1}(G; ℤ) ≃ₗ[ℤ] ZMod (Nat.card G)`. -/
theorem conditionC2_groupHomology_pred {n : ℕ} (h : ConditionC2 G n) (hn2 : 2 ≤ n) :
    Nonempty (groupHomology (Rep.trivial ℤ G ℤ) (n - 1) ≃ₗ[ℤ] ZMod (Nat.card G)) :=
  conditionC1_groupHomology_pred (conditionC2_implies_conditionC1 h) hn2

end Implications

section Theorem21

variable {G : Type} [Group G] [Finite G]

/-- **Theorem 2.1 (under $\mathcal{C}_1(2)$)**: if `Ĥ^{k+2}(G; ℤ) ≃ₗ[ℤ] Ĥ^k(G; ℤ)` for all
`k : ℤ`, then the finite group `G` is cyclic. -/
theorem theorem_2_1_of_conditionC1 (h : ConditionC1 G 2) : IsCyclic G := by
  let _ : Fintype G := Fintype.ofFinite G
  exact Rep.isCyclic_of_hasPeriodicTrivialTateCohomology_two h

/-- **Theorem 2.1 (under $\mathcal{C}_2(2)$)**: if `G` admits an exact sequence
`0 → ℤ → P₁ → P₀ → ℤ → 0` with `P₁, P₀` projective over `ℤ[G]`, then the finite group `G` is
cyclic. -/
theorem theorem_2_1_of_conditionC2 (h : ConditionC2 G 2) : IsCyclic G :=
  Rep.isCyclic_of_hasPeriodicProjectiveResolution_two h

/-- **Theorem 2.1 (under $\mathcal{C}_3(2)$)**: if `Ĥ^2(G; ℤ) ≃ₗ[ℤ] ZMod (Nat.card G)`, then the
finite group `G` is cyclic. -/
theorem theorem_2_1_of_conditionC3 (h : ConditionC3 G 2) : IsCyclic G := by
  let _ : Fintype G := Fintype.ofFinite G
  exact Rep.isCyclic_of_hasCyclicTateCohomologyAt_two h

/-- **Theorem 2.1** (Mannan, *Periodic cohomology*, §2): if `2` is a cohomological period of a
finite group `G`, then `G` is cyclic. -/
theorem theorem_2_1 (h : IsCohomologicalPeriod G 2) : IsCyclic G := by
  rcases h with h1 | h2 | h3
  · exact theorem_2_1_of_conditionC1 h1
  · exact theorem_2_1_of_conditionC2 h2
  · exact theorem_2_1_of_conditionC3 h3

end Theorem21

section NonVacuity

private abbrev C2 := Multiplicative (ZMod 2)

private abbrev ΛC2 := MonoidAlgebra ℤ C2

private abbrev ZC2 := (Rep.trivial ℤ C2 ℤ).ρ.asModule

private def zc2ToInt (z : ZC2) : ℤ := z

private def intToZC2 (n : ℤ) : ZC2 := n

private lemma c2_cases (g : C2) :
    g = Multiplicative.ofAdd 0 ∨ g = Multiplicative.ofAdd 1 := by
  decide +revert

private lemma c2_zero_ne_one :
    Multiplicative.ofAdd (0 : ZMod 2) ≠ Multiplicative.ofAdd 1 := by
  decide

private lemma c2_one_ne_zero :
    Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd 0 := by
  decide

private def c2e₀ : ΛC2 := MonoidAlgebra.single (Multiplicative.ofAdd 0) 1

private def c2e₁ : ΛC2 := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

private lemma c2e₀_mul_e₀ : c2e₀ * c2e₀ = c2e₀ := by
  dsimp [c2e₀]; rw [MonoidAlgebra.single_mul_single]; rfl

private lemma c2e₀_mul_e₁ : c2e₀ * c2e₁ = c2e₁ := by
  dsimp [c2e₀, c2e₁]; rw [MonoidAlgebra.single_mul_single]; rfl

private lemma c2e₁_mul_e₀ : c2e₁ * c2e₀ = c2e₁ := by
  dsimp [c2e₀, c2e₁]; rw [MonoidAlgebra.single_mul_single]; rfl

private lemma c2e₁_mul_e₁ : c2e₁ * c2e₁ = c2e₀ := by
  dsimp [c2e₀, c2e₁]; rw [MonoidAlgebra.single_mul_single]; rfl

private lemma c2_coeff_e₀_zero : c2e₀.coeff (Multiplicative.ofAdd 0) = 1 := by
  dsimp [c2e₀]; simp

private lemma c2_coeff_e₀_one : c2e₀.coeff (Multiplicative.ofAdd 1) = 0 := by
  dsimp [c2e₀]; simp

private lemma c2_coeff_e₁_zero : c2e₁.coeff (Multiplicative.ofAdd 0) = 0 := by
  dsimp [c2e₁]; simp

private lemma c2_coeff_e₁_one : c2e₁.coeff (Multiplicative.ofAdd 1) = 1 := by
  dsimp [c2e₁]; simp

private lemma c2_decomp (x : ΛC2) :
    x = x.coeff (Multiplicative.ofAdd 0) • c2e₀ + x.coeff (Multiplicative.ofAdd 1) • c2e₁ := by
  ext g
  rcases c2_cases g with rfl | rfl
  · change x.coeff (Multiplicative.ofAdd 0) =
      x.coeff (Multiplicative.ofAdd 0) * c2e₀.coeff (Multiplicative.ofAdd 0) +
        x.coeff (Multiplicative.ofAdd 1) * c2e₁.coeff (Multiplicative.ofAdd 0)
    rw [c2_coeff_e₀_zero, c2_coeff_e₁_zero]; ring
  · change x.coeff (Multiplicative.ofAdd 1) =
      x.coeff (Multiplicative.ofAdd 0) * c2e₀.coeff (Multiplicative.ofAdd 1) +
        x.coeff (Multiplicative.ofAdd 1) * c2e₁.coeff (Multiplicative.ofAdd 1)
    rw [c2_coeff_e₀_one, c2_coeff_e₁_one]; ring

private lemma c2_smul_asModule (a : ΛC2) (z : ZC2) :
    zc2ToInt (a • z) =
      (a.coeff (Multiplicative.ofAdd 0) + a.coeff (Multiplicative.ofAdd 1)) * zc2ToInt z := by
  have htriv : ∀ (g : C2) (w : ZC2), (MonoidAlgebra.single g (1 : ℤ)) • w = w := fun g w ↦ by
    rw [← MonoidAlgebra.of_apply]
    simp [Representation.asModule]
    rfl
  have he₀ : zc2ToInt (c2e₀ • z) = zc2ToInt z := congrArg zc2ToInt (htriv _ z)
  have he₁ : zc2ToInt (c2e₁ • z) = zc2ToInt z := congrArg zc2ToInt (htriv _ z)
  calc zc2ToInt (a • z)
      = zc2ToInt ((a.coeff (Multiplicative.ofAdd 0) • c2e₀ +
          a.coeff (Multiplicative.ofAdd 1) • c2e₁) • z) := by
            rw [← c2_decomp a]
    _ = a.coeff (Multiplicative.ofAdd 0) * zc2ToInt (c2e₀ • z) +
          a.coeff (Multiplicative.ofAdd 1) * zc2ToInt (c2e₁ • z) := by
            rw [add_smul, smul_assoc, smul_assoc]; rfl
    _ = (a.coeff (Multiplicative.ofAdd 0) + a.coeff (Multiplicative.ofAdd 1)) * zc2ToInt z := by
          rw [he₀, he₁]; ring

private def c2ι : ZC2 →ₗ[ΛC2] ΛC2 where
  toFun z := zc2ToInt z • (c2e₀ + c2e₁)
  map_add' a b := add_smul (zc2ToInt a) (zc2ToInt b) (c2e₀ + c2e₁)
  map_smul' a z := by
    simp only [RingHom.id_apply]
    have hmul : a * (c2e₀ + c2e₁) =
        (a.coeff (Multiplicative.ofAdd 0) + a.coeff (Multiplicative.ofAdd 1)) • (c2e₀ + c2e₁) := by
      conv_lhs => rw [c2_decomp a]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_add, mul_add,
        c2e₀_mul_e₀, c2e₀_mul_e₁, c2e₁_mul_e₀, c2e₁_mul_e₁, add_comm c2e₁ c2e₀, ← add_smul]
    change zc2ToInt (a • z) • (c2e₀ + c2e₁) = a * (zc2ToInt z • (c2e₀ + c2e₁))
    rw [c2_smul_asModule, mul_comm, mul_smul, ← hmul, mul_smul_comm]

private def c2d : ΛC2 →ₗ[ΛC2] ΛC2 :=
  LinearMap.mulRight ΛC2 (c2e₁ - c2e₀)

private lemma c2d_apply (x : ΛC2) :
    c2d x =
      (x.coeff (Multiplicative.ofAdd 1) - x.coeff (Multiplicative.ofAdd 0)) • c2e₀ +
        (x.coeff (Multiplicative.ofAdd 0) - x.coeff (Multiplicative.ofAdd 1)) • c2e₁ := by
  change x * (c2e₁ - c2e₀) = _
  conv_lhs => rw [c2_decomp x]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_sub, mul_sub,
    c2e₀_mul_e₁, c2e₀_mul_e₀, c2e₁_mul_e₁, c2e₁_mul_e₀]
  module

private lemma c2d_coeff_zero (x : ΛC2) :
    (c2d x).coeff (Multiplicative.ofAdd 0) =
      x.coeff (Multiplicative.ofAdd 1) - x.coeff (Multiplicative.ofAdd 0) := by
  rw [c2d_apply]
  change (x.coeff (Multiplicative.ofAdd 1) - x.coeff (Multiplicative.ofAdd 0)) *
      c2e₀.coeff (Multiplicative.ofAdd 0) +
    (x.coeff (Multiplicative.ofAdd 0) - x.coeff (Multiplicative.ofAdd 1)) *
      c2e₁.coeff (Multiplicative.ofAdd 0) = _
  rw [c2_coeff_e₀_zero, c2_coeff_e₁_zero]
  ring

private lemma c2d_coeff_one (x : ΛC2) :
    (c2d x).coeff (Multiplicative.ofAdd 1) =
      x.coeff (Multiplicative.ofAdd 0) - x.coeff (Multiplicative.ofAdd 1) := by
  rw [c2d_apply]
  change (x.coeff (Multiplicative.ofAdd 1) - x.coeff (Multiplicative.ofAdd 0)) *
      c2e₀.coeff (Multiplicative.ofAdd 1) +
    (x.coeff (Multiplicative.ofAdd 0) - x.coeff (Multiplicative.ofAdd 1)) *
      c2e₁.coeff (Multiplicative.ofAdd 1) = _
  rw [c2_coeff_e₀_one, c2_coeff_e₁_one]
  ring

private def c2ε : ΛC2 →ₗ[ΛC2] ZC2 where
  toFun x := intToZC2 (x.coeff (Multiplicative.ofAdd 0) + x.coeff (Multiplicative.ofAdd 1))
  map_add' x y := by
    change intToZC2 ((x + y).coeff (Multiplicative.ofAdd 0) +
        (x + y).coeff (Multiplicative.ofAdd 1)) =
      intToZC2 (x.coeff (Multiplicative.ofAdd 0) + x.coeff (Multiplicative.ofAdd 1) +
        (y.coeff (Multiplicative.ofAdd 0) + y.coeff (Multiplicative.ofAdd 1)))
    congr 1
    change (x.coeff (Multiplicative.ofAdd 0) + y.coeff (Multiplicative.ofAdd 0)) +
      (x.coeff (Multiplicative.ofAdd 1) + y.coeff (Multiplicative.ofAdd 1)) = _
    ring
  map_smul' a x := by
    simp only [RingHom.id_apply]
    have hmul : (a * x).coeff (Multiplicative.ofAdd 0) + (a * x).coeff (Multiplicative.ofAdd 1) =
        (a.coeff (Multiplicative.ofAdd 0) + a.coeff (Multiplicative.ofAdd 1)) *
          (x.coeff (Multiplicative.ofAdd 0) + x.coeff (Multiplicative.ofAdd 1)) := by
      conv_lhs => rw [c2_decomp a, c2_decomp x]
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul,
        c2e₀_mul_e₀, c2e₀_mul_e₁, c2e₁_mul_e₀, c2e₁_mul_e₁]
      change ((a.coeff (Multiplicative.ofAdd 0) * x.coeff (Multiplicative.ofAdd 0)) *
            c2e₀.coeff (Multiplicative.ofAdd 0) +
          (a.coeff (Multiplicative.ofAdd 0) * x.coeff (Multiplicative.ofAdd 1)) *
            c2e₁.coeff (Multiplicative.ofAdd 0) +
          ((a.coeff (Multiplicative.ofAdd 1) * x.coeff (Multiplicative.ofAdd 0)) *
            c2e₁.coeff (Multiplicative.ofAdd 0) +
          (a.coeff (Multiplicative.ofAdd 1) * x.coeff (Multiplicative.ofAdd 1)) *
            c2e₀.coeff (Multiplicative.ofAdd 0))) +
        ((a.coeff (Multiplicative.ofAdd 0) * x.coeff (Multiplicative.ofAdd 0)) *
            c2e₀.coeff (Multiplicative.ofAdd 1) +
          (a.coeff (Multiplicative.ofAdd 0) * x.coeff (Multiplicative.ofAdd 1)) *
            c2e₁.coeff (Multiplicative.ofAdd 1) +
          ((a.coeff (Multiplicative.ofAdd 1) * x.coeff (Multiplicative.ofAdd 0)) *
            c2e₁.coeff (Multiplicative.ofAdd 1) +
          (a.coeff (Multiplicative.ofAdd 1) * x.coeff (Multiplicative.ofAdd 1)) *
            c2e₀.coeff (Multiplicative.ofAdd 1))) = _
      rw [c2_coeff_e₀_zero, c2_coeff_e₀_one, c2_coeff_e₁_zero, c2_coeff_e₁_one]
      ring
    change intToZC2 ((a * x).coeff (Multiplicative.ofAdd 0) +
        (a * x).coeff (Multiplicative.ofAdd 1)) =
      a • intToZC2 (x.coeff (Multiplicative.ofAdd 0) + x.coeff (Multiplicative.ofAdd 1))
    rw [hmul]
    exact congrArg intToZC2 (c2_smul_asModule a
      (intToZC2 (x.coeff (Multiplicative.ofAdd 0) + x.coeff (Multiplicative.ofAdd 1)))).symm

/-- Non-vacuity witness for `ConditionC1`, `ConditionC2`, `ConditionC3`, `IsCohomologicalPeriod`,
and `theorem_2_1` on the nontrivial cyclic group `C₂ = Multiplicative (ZMod 2)` at period `2`. -/
theorem isCohomologicalPeriod_multiplicative_zmod_two :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      ConditionC2 (Multiplicative (ZMod 2)) 2 ∧
      ConditionC1 (Multiplicative (ZMod 2)) 2 ∧
      ConditionC3 (Multiplicative (ZMod 2)) 2 ∧
      IsCohomologicalPeriod (Multiplicative (ZMod 2)) 2 := by
  have hnt : Nontrivial C2 := ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  let M_Z := ModuleCat.of ΛC2 ZC2
  let M_P := ModuleCat.of ΛC2 ΛC2
  let f_ι : M_Z ⟶ M_P := ModuleCat.ofHom c2ι
  let f_d : M_P ⟶ M_P := ModuleCat.ofHom c2d
  let f_ε : M_P ⟶ M_Z := ModuleCat.ofHom c2ε
  have hf_ιd : f_ι ≫ f_d = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    change c2d (c2ι z) = 0
    rw [c2d_apply]
    have h0 : (c2ι z).coeff (Multiplicative.ofAdd 0) = zc2ToInt z := by
      change (zc2ToInt z • (c2e₀ + c2e₁)).coeff (Multiplicative.ofAdd 0) = zc2ToInt z
      rw [smul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul]
      change zc2ToInt z * c2e₀.coeff (Multiplicative.ofAdd 0) +
        zc2ToInt z * c2e₁.coeff (Multiplicative.ofAdd 0) = zc2ToInt z
      rw [c2_coeff_e₀_zero, c2_coeff_e₁_zero]; ring
    have h1 : (c2ι z).coeff (Multiplicative.ofAdd 1) = zc2ToInt z := by
      change (zc2ToInt z • (c2e₀ + c2e₁)).coeff (Multiplicative.ofAdd 1) = zc2ToInt z
      rw [smul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul]
      change zc2ToInt z * c2e₀.coeff (Multiplicative.ofAdd 1) +
        zc2ToInt z * c2e₁.coeff (Multiplicative.ofAdd 1) = zc2ToInt z
      rw [c2_coeff_e₀_one, c2_coeff_e₁_one]; ring
    rw [h0, h1, sub_self, zero_smul, zero_add, zero_smul]
  have hf_dε : f_d ≫ f_ε = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change intToZC2 ((c2d x).coeff (Multiplicative.ofAdd 0) +
      (c2d x).coeff (Multiplicative.ofAdd 1)) = intToZC2 0
    congr 1
    rw [c2d_coeff_zero, c2d_coeff_one]
    ring
  have hf_ι_mono : Mono f_ι := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    have h0 : (c2ι a).coeff (Multiplicative.ofAdd 0) = (c2ι b).coeff (Multiplicative.ofAdd 0) :=
      congrArg (fun u : ΛC2 ↦ u.coeff (Multiplicative.ofAdd 0)) hab
    change (zc2ToInt a • (c2e₀ + c2e₁)).coeff (Multiplicative.ofAdd 0) =
      (zc2ToInt b • (c2e₀ + c2e₁)).coeff (Multiplicative.ofAdd 0) at h0
    rw [smul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
      smul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul] at h0
    change zc2ToInt a * c2e₀.coeff (Multiplicative.ofAdd 0) +
        zc2ToInt a * c2e₁.coeff (Multiplicative.ofAdd 0) =
      zc2ToInt b * c2e₀.coeff (Multiplicative.ofAdd 0) +
        zc2ToInt b * c2e₁.coeff (Multiplicative.ofAdd 0) at h0
    rw [c2_coeff_e₀_zero, c2_coeff_e₁_zero] at h0
    have hab' : zc2ToInt a = zc2ToInt b := by linarith
    exact hab'
  have hf_ε_epi : Epi f_ε := by
    rw [ModuleCat.epi_iff_surjective]
    intro z
    refine ⟨zc2ToInt z • c2e₀, ?_⟩
    change intToZC2 (zc2ToInt z * c2e₀.coeff (Multiplicative.ofAdd 0) +
      zc2ToInt z * c2e₀.coeff (Multiplicative.ofAdd 1)) = z
    rw [c2_coeff_e₀_zero, c2_coeff_e₀_one]
    have h1 : zc2ToInt z * 1 + zc2ToInt z * 0 = zc2ToInt z := by ring
    rw [h1]
    rfl
  have hf_d_exact : (ShortComplex.mk f_ι f_d hf_ιd).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    dsimp [f_d] at hx
    have h0 : (c2d x).coeff (Multiplicative.ofAdd 0) = 0 :=
      congrArg (fun u : ΛC2 ↦ u.coeff (Multiplicative.ofAdd 0)) hx
    rw [c2d_coeff_zero] at h0
    refine ⟨intToZC2 (x.coeff (Multiplicative.ofAdd 0)), ?_⟩
    dsimp [f_ι]
    change x.coeff (Multiplicative.ofAdd 0) • (c2e₀ + c2e₁) = x
    conv_rhs => rw [c2_decomp x]
    rw [smul_add]
    congr 2
    linarith
  have hf_ε_exact : (ShortComplex.mk f_d f_ε hf_dε).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    dsimp [f_ε] at hx
    have hx' : x.coeff (Multiplicative.ofAdd 0) + x.coeff (Multiplicative.ofAdd 1) = 0 := hx
    refine ⟨x.coeff (Multiplicative.ofAdd 0) • c2e₁, ?_⟩
    dsimp [f_d]
    rw [c2d_apply, show (1 : C2) = Multiplicative.ofAdd (0 : ZMod 2) from rfl]
    have hc0 : (x.coeff (Multiplicative.ofAdd 0) • c2e₁).coeff (Multiplicative.ofAdd 0) = 0 := by
      change x.coeff (Multiplicative.ofAdd 0) * c2e₁.coeff (Multiplicative.ofAdd 0) = 0
      rw [c2_coeff_e₁_zero]; ring
    have hc1 : (x.coeff (Multiplicative.ofAdd 0) • c2e₁).coeff (Multiplicative.ofAdd 1) =
        x.coeff (Multiplicative.ofAdd 0) := by
      change x.coeff (Multiplicative.ofAdd 0) * c2e₁.coeff (Multiplicative.ofAdd 1) = _
      rw [c2_coeff_e₁_one]; ring
    rw [hc0, hc1, sub_zero, zero_sub]
    conv_rhs => rw [c2_decomp x]
    have hneg : x.coeff (Multiplicative.ofAdd 1) = -x.coeff (Multiplicative.ofAdd 0) := by linarith
    rw [hneg]
  let F := Rep.equivalenceModuleMonoidAlgebra.{0} (k := ℤ) (G := C2)
  let P : Rep.{0} ℤ C2 := F.inverse.obj M_P
  have hP_proj : Module.Projective ΛC2 P.ρ.asModule := by
    have heq : P.ρ.asModule ≃ₗ[ΛC2] ΛC2 := (F.counitIso.app M_P).toLinearEquiv
    exact Module.Projective.of_equiv heq.symm
  let isoZ : F.inverse.obj M_Z ≅ Rep.trivial ℤ C2 ℤ :=
    F.unitIso.symm.app (Rep.trivial ℤ C2 ℤ)
  let g_ι : Rep.trivial ℤ C2 ℤ ⟶ P := isoZ.inv ≫ F.inverse.map f_ι
  let g_d : P ⟶ P := F.inverse.map f_d
  let g_ε : P ⟶ Rep.trivial ℤ C2 ℤ := F.inverse.map f_ε ≫ isoZ.hom
  have hg_ιd : g_ι ≫ g_d = 0 := by
    simp [g_ι, g_d, ← F.inverse.map_comp, hf_ιd]
  have hg_dε : g_d ≫ g_ε = 0 := by
    simp [g_d, g_ε, ← F.inverse.map_comp_assoc, hf_dε]
  have hg_ι_mono : Mono g_ι := inferInstance
  have hg_ε_epi : Epi g_ε := inferInstance
  have hg_d_exact : (ShortComplex.mk g_ι g_d hg_ιd).Exact := by
    let sc1 := ShortComplex.mk g_ι g_d hg_ιd
    let sc2 := (ShortComplex.mk f_ι f_d hf_ιd).map F.inverse
    let φ : sc1 ⟶ sc2 := { τ₁ := isoZ.inv, τ₂ := 𝟙 P, τ₃ := 𝟙 P }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
      (((ShortComplex.mk f_ι f_d hf_ιd).exact_map_iff_of_faithful F.inverse).mpr hf_d_exact)
  have hg_ε_exact : (ShortComplex.mk g_d g_ε hg_dε).Exact := by
    let sc1 := ShortComplex.mk g_d g_ε hg_dε
    let sc2 := (ShortComplex.mk f_d f_ε hf_dε).map F.inverse
    let φ : sc1 ⟶ sc2 := { τ₁ := 𝟙 P, τ₂ := 𝟙 P, τ₃ := isoZ.inv }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
      (((ShortComplex.mk f_d f_ε hf_dε).exact_map_iff_of_faithful F.inverse).mpr hf_ε_exact)
  have hc2 : ConditionC2 C2 2 :=
    ⟨by omega, ⟨Rep.ProjectiveChain.ofFourTermExact g_ι g_d g_ε hg_ιd hg_dε
      hg_ι_mono hg_d_exact hg_ε_exact hg_ε_epi⟩⟩
  have hc1 : ConditionC1 C2 2 := conditionC2_implies_conditionC1 hc2
  have hc3 : ConditionC3 C2 2 := conditionC1_implies_conditionC3 hc1
  exact ⟨hnt, hc2, hc1, hc3, Or.inl hc1⟩

end NonVacuity

end Papers.arxiv_2401_03355
