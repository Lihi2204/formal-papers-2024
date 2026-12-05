module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Berele, Peter Danchev, Bridget Eileen
   Tenner, "Two-Term Polynomial Identities", arXiv:2407.09666, https://arxiv.org/abs/2407.09666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.NonUnital
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Algebra.Ring.InjSurj

/-!
# Foundations for Two-Term Polynomial Identities

Core definitions, structural lemmas, and $T_0$-ideal quotient infrastructure for Berele, Danchev,
and Tenner, "Two-Term Polynomial Identities" (`arXiv:2407.09666`), proved under standard Lean
axioms:

1. **Two-term permutation polynomials & `permSubgroup` (`H_k`)**: `permPoly`, `qPermPoly`,
   `permPolyNat`, `qPermPolyNat`, `SatisfiesPermId`, `SatisfiesQPermId`, `permSet`, and
   `permSubgroup` (`lem:transitive equality`, `cor:subgroup`).
2. **Monomial equivalence & left cosets (`cor:2.3`)**: `IsMonomialEquiv`,
   `isMonomialEquiv_iff_inv_mul_mem`, and `isMonomialEquiv_iff_leftCoset_eq`.
3. **Splitting operator $T_i$ (`lem:2.4`)**: `hatCycle`, `embedPermSucc`, `permStep`,
   `polyStep`, `polyStep_permPoly`, `SatisfiesPoly.polyStep`, and `satisfiesPermId_permStep`.
4. **Eventual commutativity**: `IsEventuallyCommutativeDeg`, `IsEventuallyCommutative`,
   `isEventuallyCommutativeDeg_iff_permSubgroup_eq_top`, `isEventuallyCommutativeDeg_succ`,
   `isEventuallyCommutativeDeg_mono`, and `isEventuallyCommutativeDeg_of_comm`.
5. **Non-unital $T_0$-ideals and quotients**: `IsNonUnitalTIdeal`, `NonUnitalTIdeal`,
   `ordinaryTIdeal_toTwoSidedIdeal`, `ordinaryTIdeal_toNonUnitalTIdeal`, `nonUnitalTIdealSpan`,
   and `FreeQuotient` with non-orphan ring/module instances and `satisfiesPoly_freeQuotient_iff`.
-/

public section

namespace Papers.arxiv_2407_09666

/-! ### 1. Two-term permutation polynomials, satisfaction, and `permSubgroup` -/

section PermIdentities

/-- The two-term permutation polynomial
$f_\sigma = x_0 \cdots x_{k-1} - x_{\sigma(0)} \cdots x_{\sigma(k-1)}$ in
`NonUnitalFreeAlgebra F (Fin k)` for `0 < k` and `σ : Equiv.Perm (Fin k)`. -/
noncomputable def permPoly (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k)
    (σ : Equiv.Perm (Fin k)) : NonUnitalFreeAlgebra F (Fin k) :=
  NonUnitalFreeAlgebra.permMonomial hk 1 - NonUnitalFreeAlgebra.permMonomial hk σ

/-- Definitional formula for `permPoly`. -/
theorem permPoly_def (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    permPoly F hk σ = NonUnitalFreeAlgebra.permMonomial hk 1 -
      NonUnitalFreeAlgebra.permMonomial hk σ := by rfl

@[simp]
theorem permPoly_one (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) : permPoly F hk 1 = 0 := by
  rw [permPoly_def, sub_self]

/-- The $q$-weighted two-term permutation polynomial
$x_0 \cdots x_{k-1} - q\, x_{\sigma(0)} \cdots x_{\sigma(k-1)}$. -/
noncomputable def qPermPoly (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) (q : F)
    (σ : Equiv.Perm (Fin k)) : NonUnitalFreeAlgebra F (Fin k) :=
  NonUnitalFreeAlgebra.permMonomial hk 1 - q • NonUnitalFreeAlgebra.permMonomial hk σ

/-- Definitional formula for `qPermPoly`. -/
theorem qPermPoly_def (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) (q : F)
    (σ : Equiv.Perm (Fin k)) :
    qPermPoly F hk q σ = NonUnitalFreeAlgebra.permMonomial hk 1 -
      q • NonUnitalFreeAlgebra.permMonomial hk σ := by rfl

@[simp]
theorem qPermPoly_one (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    qPermPoly F hk 1 σ = permPoly F hk σ := by rw [qPermPoly_def, permPoly_def, one_smul]

theorem qPermPoly_perm_one (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) (q : F) :
    qPermPoly F hk q 1 = (1 - q) • NonUnitalFreeAlgebra.permMonomial hk 1 := by
  rw [qPermPoly_def, sub_smul, one_smul]

/-- Embedding of `permPoly F hk σ` into `NonUnitalFreeAlgebra F ℕ` along `Fin.val`. -/
noncomputable def permPolyNat (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k)
    (σ : Equiv.Perm (Fin k)) : NonUnitalFreeAlgebra F ℕ :=
  NonUnitalFreeAlgebra.rename Fin.val (permPoly F hk σ)

/-- Definitional formula for `permPolyNat`. -/
theorem permPolyNat_def (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    permPolyNat F hk σ = NonUnitalFreeAlgebra.rename Fin.val (permPoly F hk σ) := by rfl

@[simp]
theorem permPolyNat_one (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) :
    permPolyNat F hk 1 = 0 := by rw [permPolyNat_def, permPoly_one, map_zero]

/-- Embedding of `qPermPoly F hk q σ` into `NonUnitalFreeAlgebra F ℕ` along `Fin.val`. -/
noncomputable def qPermPolyNat (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) (q : F)
    (σ : Equiv.Perm (Fin k)) : NonUnitalFreeAlgebra F ℕ :=
  NonUnitalFreeAlgebra.rename Fin.val (qPermPoly F hk q σ)

/-- Definitional formula for `qPermPolyNat`. -/
theorem qPermPolyNat_def (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) (q : F)
    (σ : Equiv.Perm (Fin k)) :
    qPermPolyNat F hk q σ = NonUnitalFreeAlgebra.rename Fin.val (qPermPoly F hk q σ) := by rfl

@[simp]
theorem qPermPolyNat_one (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    qPermPolyNat F hk 1 σ = permPolyNat F hk σ := by
  rw [qPermPolyNat_def, permPolyNat_def, qPermPoly_one]

section EvalAndSatisfaction

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

@[simp, grind =]
theorem eval_permPoly {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) (v : Fin k → A) :
    NonUnitalFreeAlgebra.eval (R := F) v (permPoly F hk σ) =
      FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk 1) -
        FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk σ) := by
  rw [permPoly_def, map_sub, NonUnitalFreeAlgebra.eval_permMonomial,
    NonUnitalFreeAlgebra.eval_permMonomial]

@[simp, grind =]
theorem eval_qPermPoly {k : ℕ} (hk : 0 < k) (q : F) (σ : Equiv.Perm (Fin k)) (v : Fin k → A) :
    NonUnitalFreeAlgebra.eval (R := F) v (qPermPoly F hk q σ) =
      FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk 1) -
        q • FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk σ) := by
  rw [qPermPoly_def, map_sub, map_smul, NonUnitalFreeAlgebra.eval_permMonomial,
    NonUnitalFreeAlgebra.eval_permMonomial]

variable (F A) in
/-- A non-unital `F`-algebra `A` satisfies `permPoly F hk σ`. -/
def SatisfiesPermId {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) : Prop :=
  NonUnitalAlgebra.SatisfiesPoly F A (permPoly F hk σ)

/-- Definitional formula for `SatisfiesPermId`. -/
theorem satisfiesPermId_def {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    SatisfiesPermId F A hk σ = NonUnitalAlgebra.SatisfiesPoly F A (permPoly F hk σ) := by rfl

/-- Characterization of `SatisfiesPermId`. -/
theorem satisfiesPermId_iff {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    SatisfiesPermId F A hk σ ↔ NonUnitalAlgebra.SatisfiesPoly F A (permPoly F hk σ) := by rfl

variable (F A) in
/-- A non-unital `F`-algebra `A` satisfies `qPermPoly F hk q σ`. -/
def SatisfiesQPermId {k : ℕ} (hk : 0 < k) (q : F) (σ : Equiv.Perm (Fin k)) : Prop :=
  NonUnitalAlgebra.SatisfiesPoly F A (qPermPoly F hk q σ)

/-- Definitional formula for `SatisfiesQPermId`. -/
theorem satisfiesQPermId_def {k : ℕ} (hk : 0 < k) (q : F) (σ : Equiv.Perm (Fin k)) :
    SatisfiesQPermId F A hk q σ =
      NonUnitalAlgebra.SatisfiesPoly F A (qPermPoly F hk q σ) := by rfl

/-- Characterization of `SatisfiesQPermId`. -/
theorem satisfiesQPermId_iff {k : ℕ} (hk : 0 < k) (q : F) (σ : Equiv.Perm (Fin k)) :
    SatisfiesQPermId F A hk q σ ↔
      NonUnitalAlgebra.SatisfiesPoly F A (qPermPoly F hk q σ) := by rfl

@[simp]
theorem satisfiesPermId_one {k : ℕ} (hk : 0 < k) : SatisfiesPermId F A hk 1 := by
  rw [satisfiesPermId_iff, permPoly_one]; exact NonUnitalAlgebra.satisfiesPoly_zero

@[simp]
theorem satisfiesQPermId_one {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    SatisfiesQPermId F A hk 1 σ ↔ SatisfiesPermId F A hk σ := by
  rw [satisfiesQPermId_iff, qPermPoly_one, satisfiesPermId_iff]

/-- Pointwise evaluation characterization of `SatisfiesPermId`. -/
theorem satisfiesPermId_iff_eval_eq {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    SatisfiesPermId F A hk σ ↔
      ∀ v : Fin k → A,
        FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk 1) =
          FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk σ) := by
  simp only [satisfiesPermId_iff, NonUnitalAlgebra.satisfiesPoly_iff, eval_permPoly, sub_eq_zero]

/-- Pointwise evaluation characterization of `SatisfiesQPermId`. -/
theorem satisfiesQPermId_iff_eval_eq {k : ℕ} (hk : 0 < k) (q : F) (σ : Equiv.Perm (Fin k)) :
    SatisfiesQPermId F A hk q σ ↔
      ∀ v : Fin k → A,
        FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk 1) =
          q • FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk σ) := by
  simp only [satisfiesQPermId_iff, NonUnitalAlgebra.satisfiesPoly_iff,
    eval_qPermPoly, sub_eq_zero]

private theorem satisfiesPoly_rename_finVal_iff {k : ℕ} {f : NonUnitalFreeAlgebra F (Fin k)} :
    NonUnitalAlgebra.SatisfiesPoly F A (NonUnitalFreeAlgebra.rename Fin.val f) ↔
      NonUnitalAlgebra.SatisfiesPoly F A f := by
  refine ⟨fun h v ↦ ?_, fun h ↦ h.rename Fin.val⟩
  let w : ℕ → A := fun n ↦ if hn : n < k then v ⟨n, hn⟩ else 0
  have hw : w ∘ Fin.val = v := funext fun i ↦ by simp [w]
  have hev := h w; rwa [NonUnitalFreeAlgebra.eval_rename_apply, hw] at hev

/-- Satisfaction of `permPoly F hk σ` is equivalent to satisfaction of `permPolyNat F hk σ`. -/
theorem satisfiesPermId_iff_nat {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    SatisfiesPermId F A hk σ ↔ NonUnitalAlgebra.SatisfiesPoly F A (permPolyNat F hk σ) := by
  rw [satisfiesPermId_iff, permPolyNat_def]; exact satisfiesPoly_rename_finVal_iff.symm

/-- Satisfaction of `qPermPoly F hk q σ` is equivalent to satisfaction of
`qPermPolyNat F hk q σ`. -/
theorem satisfiesQPermId_iff_nat {k : ℕ} (hk : 0 < k) (q : F) (σ : Equiv.Perm (Fin k)) :
    SatisfiesQPermId F A hk q σ ↔ NonUnitalAlgebra.SatisfiesPoly F A (qPermPolyNat F hk q σ) := by
  rw [satisfiesQPermId_iff, qPermPolyNat_def]; exact satisfiesPoly_rename_finVal_iff.symm

variable (F A) in
/-- The set `H_k ⊆ Equiv.Perm (Fin k)` of permutations `σ` such that `A` satisfies `f_σ`. -/
def permSet {k : ℕ} (hk : 0 < k) : Set (Equiv.Perm (Fin k)) := {σ | SatisfiesPermId F A hk σ}

/-- Definitional formula for `permSet`. -/
theorem permSet_def {k : ℕ} (hk : 0 < k) :
    permSet F A hk = {σ | SatisfiesPermId F A hk σ} := by rfl

@[simp, grind =]
theorem mem_permSet_iff {k : ℕ} (hk : 0 < k) {σ : Equiv.Perm (Fin k)} :
    σ ∈ permSet F A hk ↔ SatisfiesPermId F A hk σ := by rfl

/-- Transitive equality (`lem:transitive equality`): if `A` satisfies $f_\tau$ and $f_\nu$,
then `A` satisfies $f_{\tau \nu}$. -/
theorem satisfiesPermId_mul {k : ℕ} (hk : 0 < k) {τ ν : Equiv.Perm (Fin k)}
    (hτ : SatisfiesPermId F A hk τ) (hν : SatisfiesPermId F A hk ν) :
    SatisfiesPermId F A hk (τ * ν) := by
  rw [satisfiesPermId_iff] at hτ hν ⊢
  have hsum : permPoly F hk τ + NonUnitalFreeAlgebra.rename (⇑τ) (permPoly F hk ν) =
      permPoly F hk (τ * ν) := by
    rw [permPoly_def, permPoly_def, permPoly_def, map_sub,
      NonUnitalFreeAlgebra.rename_perm_permMonomial,
      NonUnitalFreeAlgebra.rename_perm_permMonomial, mul_one]
    exact sub_add_sub_cancel _ _ _
  rw [← hsum]; exact hτ.add (hν.rename (⇑τ))

/-- Inversion closure (`cor:subgroup`): if `A` satisfies $f_\tau$, then `A` satisfies
$f_{\tau^{-1}}$. -/
theorem satisfiesPermId_inv {k : ℕ} (hk : 0 < k) {τ : Equiv.Perm (Fin k)}
    (hτ : SatisfiesPermId F A hk τ) : SatisfiesPermId F A hk τ⁻¹ := by
  rw [satisfiesPermId_iff] at hτ ⊢
  have hneg : -(NonUnitalFreeAlgebra.rename (⇑τ⁻¹) (permPoly F hk τ)) = permPoly F hk τ⁻¹ := by
    rw [permPoly_def, permPoly_def, map_sub, NonUnitalFreeAlgebra.rename_perm_permMonomial,
      NonUnitalFreeAlgebra.rename_perm_permMonomial, mul_one, inv_mul_cancel, neg_sub]
  rw [← hneg]; exact (hτ.rename (⇑τ⁻¹)).neg

variable (F A) in
/-- The subgroup `H_k ≤ Equiv.Perm (Fin k)` (`cor:subgroup`) consisting of all permutations `σ`
for which `A` satisfies $f_\sigma$. -/
def permSubgroup {k : ℕ} (hk : 0 < k) : Subgroup (Equiv.Perm (Fin k)) where
  carrier := permSet F A hk
  mul_mem' hτ hν := satisfiesPermId_mul hk hτ hν
  one_mem' := satisfiesPermId_one hk
  inv_mem' hτ := satisfiesPermId_inv hk hτ

@[simp, grind =]
theorem mem_permSubgroup_iff {k : ℕ} (hk : 0 < k) {σ : Equiv.Perm (Fin k)} :
    σ ∈ permSubgroup F A hk ↔ SatisfiesPermId F A hk σ := by rfl

@[simp]
theorem coe_permSubgroup {k : ℕ} (hk : 0 < k) :
    (permSubgroup F A hk : Set (Equiv.Perm (Fin k))) = permSet F A hk := by rfl

end EvalAndSatisfaction

end PermIdentities

/-! ### 2. Monomial equivalence and left cosets (`cor:2.3`) -/

section MonomialEquiv

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

variable (F A) in
/-- Two permutation monomials $x_\tau$ and $x_\nu$ are **equivalent** over `A` if `A` satisfies
$x_\tau - x_\nu = 0$. -/
def IsMonomialEquiv {k : ℕ} (hk : 0 < k) (τ ν : Equiv.Perm (Fin k)) : Prop :=
  NonUnitalAlgebra.SatisfiesPoly F A
    (NonUnitalFreeAlgebra.permMonomial hk τ - NonUnitalFreeAlgebra.permMonomial hk ν)

/-- Definitional formula for `IsMonomialEquiv`. -/
theorem isMonomialEquiv_def {k : ℕ} (hk : 0 < k) (τ ν : Equiv.Perm (Fin k)) :
    IsMonomialEquiv F A hk τ ν = NonUnitalAlgebra.SatisfiesPoly F A
      (NonUnitalFreeAlgebra.permMonomial hk τ - NonUnitalFreeAlgebra.permMonomial hk ν) := by rfl

/-- Characterization of `IsMonomialEquiv`. -/
theorem isMonomialEquiv_iff {k : ℕ} (hk : 0 < k) (τ ν : Equiv.Perm (Fin k)) :
    IsMonomialEquiv F A hk τ ν ↔ NonUnitalAlgebra.SatisfiesPoly F A
      (NonUnitalFreeAlgebra.permMonomial hk τ - NonUnitalFreeAlgebra.permMonomial hk ν) := by rfl

/-- Pointwise evaluation characterization of `IsMonomialEquiv`. -/
theorem isMonomialEquiv_iff_eval_eq {k : ℕ} (hk : 0 < k) (τ ν : Equiv.Perm (Fin k)) :
    IsMonomialEquiv F A hk τ ν ↔
      ∀ v : Fin k → A,
        FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk τ) =
          FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk ν) := by
  simp only [isMonomialEquiv_iff, NonUnitalAlgebra.satisfiesPoly_iff, map_sub,
    NonUnitalFreeAlgebra.eval_permMonomial, sub_eq_zero]

@[simp]
theorem isMonomialEquiv_one_left {k : ℕ} (hk : 0 < k) (ν : Equiv.Perm (Fin k)) :
    IsMonomialEquiv F A hk 1 ν ↔ SatisfiesPermId F A hk ν := by
  rw [isMonomialEquiv_iff, satisfiesPermId_iff, permPoly_def]

/-- Monomial equivalence $x_\tau \sim x_\nu$ holds if and only if $\tau^{-1} \nu \in H_k$. -/
theorem isMonomialEquiv_iff_inv_mul_mem {k : ℕ} (hk : 0 < k) (τ ν : Equiv.Perm (Fin k)) :
    IsMonomialEquiv F A hk τ ν ↔ τ⁻¹ * ν ∈ permSubgroup F A hk := by
  rw [isMonomialEquiv_iff, mem_permSubgroup_iff, satisfiesPermId_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hren : NonUnitalFreeAlgebra.rename (⇑τ⁻¹) (NonUnitalFreeAlgebra.permMonomial (R := F)
        hk τ - NonUnitalFreeAlgebra.permMonomial hk ν) = permPoly F hk (τ⁻¹ * ν) := by
      rw [map_sub, NonUnitalFreeAlgebra.rename_perm_permMonomial,
        NonUnitalFreeAlgebra.rename_perm_permMonomial, inv_mul_cancel, permPoly_def]
    rw [← hren]; exact h.rename (⇑τ⁻¹)
  · have hren : NonUnitalFreeAlgebra.rename (⇑τ) (permPoly F hk (τ⁻¹ * ν)) =
        NonUnitalFreeAlgebra.permMonomial (R := F) hk τ -
          NonUnitalFreeAlgebra.permMonomial hk ν := by
      rw [permPoly_def, map_sub, NonUnitalFreeAlgebra.rename_perm_permMonomial,
        NonUnitalFreeAlgebra.rename_perm_permMonomial, mul_one, mul_inv_cancel_left]
    rw [← hren]; exact h.rename (⇑τ)

open scoped Pointwise in
/-- Coset characterization (`cor:2.3`): $x_\tau = x_\nu$ is an identity of `A` if and only if
the left cosets $\tau H_k$ and $\nu H_k$ coincide. -/
theorem isMonomialEquiv_iff_leftCoset_eq {k : ℕ} (hk : 0 < k) (τ ν : Equiv.Perm (Fin k)) :
    IsMonomialEquiv F A hk τ ν ↔
      (τ • (permSubgroup F A hk : Set (Equiv.Perm (Fin k)))) =
        (ν • (permSubgroup F A hk : Set (Equiv.Perm (Fin k)))) := by
  rw [isMonomialEquiv_iff_inv_mul_mem, leftCoset_eq_iff]

/-- Quotient-group characterization of `IsMonomialEquiv`. -/
theorem isMonomialEquiv_iff_quotientGroup_eq {k : ℕ} (hk : 0 < k) (τ ν : Equiv.Perm (Fin k)) :
    IsMonomialEquiv F A hk τ ν ↔
      (QuotientGroup.mk τ : Equiv.Perm (Fin k) ⧸ permSubgroup F A hk) = QuotientGroup.mk ν := by
  rw [isMonomialEquiv_iff_inv_mul_mem, QuotientGroup.eq]

@[simp]
theorem isMonomialEquiv_refl {k : ℕ} (hk : 0 < k) (τ : Equiv.Perm (Fin k)) :
    IsMonomialEquiv F A hk τ τ := by
  rw [isMonomialEquiv_iff_inv_mul_mem, inv_mul_cancel]; exact (permSubgroup F A hk).one_mem

theorem IsMonomialEquiv.symm {k : ℕ} {hk : 0 < k} {τ ν : Equiv.Perm (Fin k)}
    (h : IsMonomialEquiv F A hk τ ν) : IsMonomialEquiv F A hk ν τ := by
  rw [isMonomialEquiv_iff_inv_mul_mem] at h ⊢; simpa using (permSubgroup F A hk).inv_mem h

theorem IsMonomialEquiv.trans {k : ℕ} {hk : 0 < k} {τ ν μ : Equiv.Perm (Fin k)}
    (h1 : IsMonomialEquiv F A hk τ ν) (h2 : IsMonomialEquiv F A hk ν μ) :
    IsMonomialEquiv F A hk τ μ := by
  rw [isMonomialEquiv_iff_inv_mul_mem] at h1 h2 ⊢; simpa using (permSubgroup F A hk).mul_mem h1 h2

end MonomialEquiv

/-! ### 3. The cycle `hatCycle`, `embedPermSucc`, and operators `permStep` / `polyStep` -/

section CycleAndStep

/-- The cycle $(i, i+1, \dots, n)$ in `Equiv.Perm (Fin (n + 1))` fixing elements `< i`. -/
def hatCycle (n : ℕ) (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Fin.cycleIcc i (Fin.last n)

/-- Definitional formula for `hatCycle`. -/
theorem hatCycle_def (n : ℕ) (i : Fin (n + 1)) :
    hatCycle n i = Fin.cycleIcc i (Fin.last n) := by rfl

theorem hatCycle_of_lt {n : ℕ} {i x : Fin (n + 1)} (hx : x < i) : hatCycle n i x = x :=
  Fin.cycleIcc_of_lt hx

theorem hatCycle_of_le_of_lt {n : ℕ} {i x : Fin (n + 1)} (hix : i ≤ x) (hx : x < Fin.last n) :
    hatCycle n i x = x + 1 := Fin.cycleIcc_of_ge_of_lt hix hx

@[simp]
theorem hatCycle_last_apply {n : ℕ} (i : Fin (n + 1)) : hatCycle n i (Fin.last n) = i :=
  Fin.cycleIcc_of_last (Fin.le_last i)

@[simp]
theorem hatCycle_last (n : ℕ) : hatCycle n (Fin.last n) = 1 := Fin.cycleIcc_eq

@[simp]
theorem hatCycle_castSucc {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    hatCycle n i k.castSucc = i.succAbove k := by
  rcases lt_or_ge k.castSucc i with h | h
  · rw [hatCycle_of_lt h, Fin.succAbove_of_castSucc_lt i k h]
  · rw [hatCycle_of_le_of_lt h (Fin.castSucc_lt_last k), Fin.succAbove_of_le_castSucc i k h,
      Fin.coeSucc_eq_succ]

theorem hatCycle_inv_of_lt {n : ℕ} {i x : Fin (n + 1)} (hx : x < i) :
    (hatCycle n i)⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr (hatCycle_of_lt hx).symm

@[simp]
theorem hatCycle_inv_self {n : ℕ} (i : Fin (n + 1)) :
    (hatCycle n i)⁻¹ i = Fin.last n := Equiv.Perm.inv_eq_iff_eq.mpr (hatCycle_last_apply i).symm

@[simp]
theorem hatCycle_inv_succAbove {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (hatCycle n i)⁻¹ (i.succAbove k) = k.castSucc :=
  Equiv.Perm.inv_eq_iff_eq.mpr (hatCycle_castSucc i k).symm

theorem hatCycle_inv_of_lt_self {n : ℕ} {i x : Fin (n + 1)} (hix : i < x) :
    (hatCycle n i)⁻¹ x = x - 1 := by
  refine Equiv.Perm.inv_eq_iff_eq.mpr ?_
  have hsub_lt : x - 1 < Fin.last n := by
    rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero (Fin.ne_zero_of_lt hix), Fin.val_last]
    have hx := Nat.lt_succ_iff.mp x.isLt
    have hi : 0 < x.1 := Fin.lt_def.mp (lt_of_le_of_lt (Fin.zero_le i) hix)
    omega
  have hi_le : i ≤ x - 1 := by
    rw [Fin.le_iff_val_le_val, Fin.val_sub_one_of_ne_zero (Fin.ne_zero_of_lt hix)]
    exact Nat.le_sub_one_of_lt (Fin.lt_def.mp hix)
  rw [hatCycle_of_le_of_lt hi_le hsub_lt, sub_add_cancel]

/-- Embed `σ : Equiv.Perm (Fin n)` into `Equiv.Perm (Fin (n + 1))` fixing `Fin.last n`. -/
noncomputable def embedPermSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.viaEmbedding σ Fin.castSuccEmb

/-- Definitional formula for `embedPermSucc`. -/
theorem embedPermSucc_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedPermSucc σ = Equiv.Perm.viaEmbedding σ Fin.castSuccEmb := by rfl

@[simp, grind =]
theorem embedPermSucc_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    embedPermSucc σ k.castSucc = (σ k).castSucc :=
  Equiv.Perm.viaEmbedding_apply σ Fin.castSuccEmb k

@[simp, grind =]
theorem embedPermSucc_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedPermSucc σ (Fin.last n) = Fin.last n := by
  refine Equiv.Perm.viaEmbedding_apply_of_notMem σ Fin.castSuccEmb (Fin.last n) ?_
  rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last k hk

@[simp]
theorem embedPermSucc_one (n : ℕ) : embedPermSucc (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [embedPermSucc_def, ← Equiv.Perm.viaEmbeddingHom_apply, map_one]

@[simp]
theorem embedPermSucc_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    embedPermSucc (σ * τ) = embedPermSucc σ * embedPermSucc τ := by
  simp only [embedPermSucc_def, ← Equiv.Perm.viaEmbeddingHom_apply, map_mul]

@[simp]
theorem embedPermSucc_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedPermSucc σ⁻¹ = (embedPermSucc σ)⁻¹ := by
  simp only [embedPermSucc_def, ← Equiv.Perm.viaEmbeddingHom_apply, map_inv]

theorem embedPermSucc_injective {n : ℕ} : Function.Injective (embedPermSucc (n := n)) :=
  Equiv.Perm.viaEmbeddingHom_injective (ι := Fin.castSuccEmb)

@[simp]
theorem embedPermSucc_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    embedPermSucc σ = embedPermSucc τ ↔ σ = τ := embedPermSucc_injective.eq_iff

/-- The permutation step $T_i(\sigma) \in S_{n+1}$ induced by `i : Fin (n + 2)` on
`σ : Equiv.Perm (Fin n)`. -/
noncomputable def permStep {n : ℕ} (i : Fin (n + 2)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Fin.cases (hatCycle n 0 * embedPermSucc σ * (hatCycle n 0)⁻¹)
    (Fin.lastCases (embedPermSucc σ)
      fun j : Fin n ↦ hatCycle n j.succ * embedPermSucc σ * (hatCycle n (σ⁻¹ j).succ)⁻¹) i

/-- Definitional formula for `permStep`. -/
theorem permStep_def {n : ℕ} (i : Fin (n + 2)) (σ : Equiv.Perm (Fin n)) :
    permStep i σ = Fin.cases (hatCycle n 0 * embedPermSucc σ * (hatCycle n 0)⁻¹)
      (Fin.lastCases (embedPermSucc σ)
        fun j : Fin n ↦ hatCycle n j.succ * embedPermSucc σ * (hatCycle n (σ⁻¹ j).succ)⁻¹) i := by
  rfl

theorem permStep_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permStep 0 σ = hatCycle n 0 * embedPermSucc σ * (hatCycle n 0)⁻¹ := by
  rw [permStep_def, Fin.cases_zero]

theorem permStep_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permStep (Fin.last (n + 1)) σ = embedPermSucc σ := by
  rw [permStep_def, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]

theorem permStep_succ_castSucc {n : ℕ} (j : Fin n) (σ : Equiv.Perm (Fin n)) :
    permStep j.castSucc.succ σ =
      hatCycle n j.succ * embedPermSucc σ * (hatCycle n (σ⁻¹ j).succ)⁻¹ := by
  rw [permStep_def, Fin.cases_succ, Fin.lastCases_castSucc]

theorem permStep_of_pos_of_le {n : ℕ} {i : Fin (n + 2)} (hi0 : 0 < i.1) (hin : i.1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    permStep i σ = hatCycle n ⟨i.1, by omega⟩ * embedPermSucc σ *
      (hatCycle n (σ⁻¹ ⟨i.1 - 1, by omega⟩).succ)⁻¹ := by
  let j : Fin n := ⟨i.1 - 1, by omega⟩
  have hj : j.succ = ⟨i.1, by omega⟩ := Fin.ext (by simp [j]; omega)
  conv_lhs =>
    rw [show i = j.castSucc.succ from Fin.ext (by simp [j]; omega), permStep_succ_castSucc]
  rw [hj]

@[simp]
theorem permStep_one {n : ℕ} (i : Fin (n + 2)) :
    permStep i (1 : Equiv.Perm (Fin n)) = 1 := by
  refine Fin.cases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i
  · rw [permStep_zero, embedPermSucc_one, mul_one, mul_inv_cancel]
  · rw [Fin.succ_last, permStep_last, embedPermSucc_one]
  · rw [permStep_succ_castSucc, embedPermSucc_one, mul_one, inv_one, Equiv.Perm.one_apply,
      mul_inv_cancel]

@[simp]
theorem permStep_zero_apply_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permStep 0 σ 0 = 0 := by rw [permStep_zero]; simp [Equiv.Perm.mul_apply]

@[simp]
theorem permStep_zero_apply_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    permStep 0 σ k.succ = (σ k).succ := by
  have h1 : (0 : Fin (n + 1)).succAbove k = k.succ := congrFun Fin.succAbove_zero k
  have h2 : (0 : Fin (n + 1)).succAbove (σ k) = (σ k).succ := congrFun Fin.succAbove_zero (σ k)
  rw [permStep_zero, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← h1, hatCycle_inv_succAbove,
    embedPermSucc_castSucc, hatCycle_castSucc, h2]

@[simp]
theorem permStep_last_apply_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    permStep (Fin.last (n + 1)) σ k.castSucc = (σ k).castSucc := by rw [permStep_last]; simp

@[simp]
theorem permStep_last_apply_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permStep (Fin.last (n + 1)) σ (Fin.last n) = Fin.last n := by rw [permStep_last]; simp

@[simp]
theorem permStep_succ_castSucc_apply_symm_succ {n : ℕ} (j : Fin n) (σ : Equiv.Perm (Fin n)) :
    permStep j.castSucc.succ σ (σ.symm j).succ = j.succ := by
  rw [permStep_succ_castSucc]; simp [Equiv.Perm.mul_apply]

theorem permStep_succ_castSucc_apply_inv_succ {n : ℕ} (j : Fin n) (σ : Equiv.Perm (Fin n)) :
    permStep j.castSucc.succ σ (σ⁻¹ j).succ = j.succ := by simp

@[simp]
theorem permStep_succ_castSucc_apply_symm_succAbove {n : ℕ} (j : Fin n) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    permStep j.castSucc.succ σ ((σ.symm j).succ.succAbove k) = j.succ.succAbove (σ k) := by
  rw [permStep_succ_castSucc]; simp [Equiv.Perm.mul_apply]

theorem permStep_succ_castSucc_apply_succAbove {n : ℕ} (j : Fin n) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    permStep j.castSucc.succ σ ((σ⁻¹ j).succ.succAbove k) = j.succ.succAbove (σ k) := by simp

/-- The polynomial step operator $T_i : F\langle x_0, \dots, x_{n-1} \rangle_+ \to
F\langle x_0, \dots, x_n \rangle_+$ for `0 < n` and `i : Fin (n + 2)`. -/
noncomputable def polyStep (F : Type*) [CommRing F] {n : ℕ} (_hn : 0 < n) (i : Fin (n + 2))
    (f : NonUnitalFreeAlgebra F (Fin n)) : NonUnitalFreeAlgebra F (Fin (n + 1)) :=
  Fin.cases (NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.rename Fin.succ f)
    (Fin.lastCases
      (NonUnitalFreeAlgebra.rename Fin.castSucc f * NonUnitalFreeAlgebra.of (Fin.last n))
      fun j : Fin n ↦ NonUnitalFreeAlgebra.eval (fun k : Fin n ↦
        if k < j then NonUnitalFreeAlgebra.of k.castSucc
        else if k = j then NonUnitalFreeAlgebra.of j.castSucc * NonUnitalFreeAlgebra.of j.succ
        else NonUnitalFreeAlgebra.of k.succ) f) i

/-- Definitional formula for `polyStep`. -/
theorem polyStep_def (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n) (i : Fin (n + 2))
    (f : NonUnitalFreeAlgebra F (Fin n)) :
    polyStep F hn i f = Fin.cases
      (NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.rename Fin.succ f) (Fin.lastCases
        (NonUnitalFreeAlgebra.rename Fin.castSucc f * NonUnitalFreeAlgebra.of (Fin.last n))
        fun j : Fin n ↦ NonUnitalFreeAlgebra.eval (fun k : Fin n ↦ if k < j then
          NonUnitalFreeAlgebra.of k.castSucc else if k = j then
          NonUnitalFreeAlgebra.of j.castSucc * NonUnitalFreeAlgebra.of j.succ else
          NonUnitalFreeAlgebra.of k.succ) f) i := by rfl

@[simp]
theorem polyStep_zero (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (f : NonUnitalFreeAlgebra F (Fin n)) :
    polyStep F hn 0 f = NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.rename Fin.succ f := by
  rw [polyStep_def, Fin.cases_zero]

@[simp]
theorem polyStep_last (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (f : NonUnitalFreeAlgebra F (Fin n)) :
    polyStep F hn (Fin.last (n + 1)) f =
      NonUnitalFreeAlgebra.rename Fin.castSucc f * NonUnitalFreeAlgebra.of (Fin.last n) := by
  rw [polyStep_def, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]

@[simp]
theorem polyStep_succ_castSucc (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n) (j : Fin n)
    (f : NonUnitalFreeAlgebra F (Fin n)) :
    polyStep F hn j.castSucc.succ f =
      NonUnitalFreeAlgebra.eval (fun k : Fin n ↦
        if k < j then NonUnitalFreeAlgebra.of k.castSucc
        else if k = j then NonUnitalFreeAlgebra.of j.castSucc * NonUnitalFreeAlgebra.of j.succ
        else NonUnitalFreeAlgebra.of k.succ) f := by
  rw [polyStep_def, Fin.cases_succ, Fin.lastCases_castSucc]

theorem polyStep_of_pos_of_le (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    {i : Fin (n + 2)} (hi0 : 0 < i.1) (hin : i.1 ≤ n)
    (f : NonUnitalFreeAlgebra F (Fin n)) :
    polyStep F hn i f =
      NonUnitalFreeAlgebra.eval (fun k : Fin n ↦
        if k.1 < i.1 - 1 then NonUnitalFreeAlgebra.of k.castSucc
        else if k.1 = i.1 - 1 then
          NonUnitalFreeAlgebra.of (⟨i.1 - 1, by omega⟩ : Fin n).castSucc *
            NonUnitalFreeAlgebra.of (⟨i.1 - 1, by omega⟩ : Fin n).succ
        else NonUnitalFreeAlgebra.of k.succ) f := by
  let j : Fin n := ⟨i.1 - 1, by omega⟩
  conv_lhs =>
    rw [show i = j.castSucc.succ from Fin.ext (by simp [j]; omega), polyStep_succ_castSucc]
  congr 1; ext k; simp [j, Fin.lt_def, Fin.ext_iff]

section PolyStepAlg

variable (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)

@[simp]
theorem polyStep_zero_poly (i : Fin (n + 2)) :
    polyStep F hn i (0 : NonUnitalFreeAlgebra F (Fin n)) = 0 := by
  refine Fin.cases (by simp) (Fin.lastCases ?_ fun _ ↦ by simp) i
  rw [Fin.succ_last, polyStep_last, map_zero, zero_mul]

@[simp]
theorem polyStep_add (i : Fin (n + 2)) (f g : NonUnitalFreeAlgebra F (Fin n)) :
    polyStep F hn i (f + g) = polyStep F hn i f + polyStep F hn i g := by
  refine Fin.cases (by simp [mul_add]) (Fin.lastCases ?_ fun _ ↦ by simp) i
  rw [Fin.succ_last, polyStep_last, polyStep_last, polyStep_last, map_add, add_mul]

@[simp]
theorem polyStep_neg (i : Fin (n + 2)) (f : NonUnitalFreeAlgebra F (Fin n)) :
    polyStep F hn i (-f) = -polyStep F hn i f := by
  refine Fin.cases (by simp) (Fin.lastCases ?_ fun _ ↦ by simp) i
  rw [Fin.succ_last, polyStep_last, polyStep_last, map_neg, neg_mul]

@[simp]
theorem polyStep_sub (i : Fin (n + 2)) (f g : NonUnitalFreeAlgebra F (Fin n)) :
    polyStep F hn i (f - g) = polyStep F hn i f - polyStep F hn i g := by simp [sub_eq_add_neg]

@[simp]
theorem polyStep_smul (i : Fin (n + 2)) (c : F) (f : NonUnitalFreeAlgebra F (Fin n)) :
    polyStep F hn i (c • f) = c • polyStep F hn i f := by
  refine Fin.cases (by simp [mul_smul_comm]) (Fin.lastCases ?_ fun _ ↦ by simp) i
  rw [Fin.succ_last, polyStep_last, polyStep_last, map_smul, smul_mul_assoc]

end PolyStepAlg

private lemma list_ofFn_split {α : Type*} {n : ℕ} (k₀ : Fin n) (g : Fin n → α) :
    List.ofFn g = List.ofFn (fun t : Fin k₀.1 ↦ g ⟨t.1, by omega⟩) ++ [g k₀] ++
      List.ofFn (fun t : Fin (n - 1 - k₀.1) ↦ g ⟨k₀.1 + 1 + t.1, by omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
  have hrn : r < n := by simpa using hr
  simp only [List.append_assoc, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
    List.length_cons, List.length_nil]
  split_ifs with h1 h2
  · rfl
  · obtain rfl : r = k₀.1 := by omega
    simp
  · congr 1; exact Fin.ext (by simp; omega)

private lemma list_ofFn_succ_split {α : Type*} {n : ℕ} (k₀ : Fin n) (τ : Fin (n + 1) → α) :
    List.ofFn τ =
      List.ofFn (fun t : Fin k₀.1 ↦ τ ⟨t.1, by omega⟩) ++ [τ k₀.castSucc, τ k₀.succ] ++
        List.ofFn (fun t : Fin (n - 1 - k₀.1) ↦ τ ⟨k₀.1 + 1 + 1 + t.1, by omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
  have hrn : r < n + 1 := by simpa using hr
  simp only [List.append_assoc, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
    List.length_cons, List.length_nil]
  split_ifs with h1 h2
  · rfl
  · rcases (by omega : r - k₀.1 = 0 ∨ r - k₀.1 = 1) with hc | hc
    · simp only [hc, List.getElem_cons_zero]; congr 1; exact Fin.ext (by simp; omega)
    · simp only [hc, List.getElem_cons_succ, List.getElem_cons_zero]
      congr 1; exact Fin.ext (by simp; omega)
  · congr 1; exact Fin.ext (by simp; omega)

private lemma prod_ofFn_freeMonoid_of {α : Type*} {m : ℕ} (f : Fin m → α) :
    (List.ofFn fun t : Fin m ↦ FreeMonoid.of (f t)).prod = FreeMonoid.ofList (List.ofFn f) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, FreeMonoid.ofList_cons, ih]

private def stepWordVal {n : ℕ} (j : Fin n) : Fin n → FreeSemigroup (Fin (n + 1)) := fun r ↦
  if r < j then FreeSemigroup.of r.castSucc
  else if r = j then FreeSemigroup.of j.castSucc * FreeSemigroup.of j.succ
  else FreeSemigroup.of r.succ

private lemma stepWordVal_of_ne {n : ℕ} {j r : Fin n} (hr : r ≠ j) :
    stepWordVal j r = FreeSemigroup.of (j.succ.succAbove r) := by
  rcases lt_trichotomy r j with hlt | heq | hgt
  · have hlt' : r.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hlt.le
    rw [stepWordVal, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      Fin.succAbove_of_castSucc_lt _ _ hlt']
  · exact (hr heq).elim
  · have hle : j.succ ≤ r.castSucc := by simpa [Fin.le_iff_val_le_val] using hgt
    simp [stepWordVal, hgt.not_gt, hr, Fin.succAbove_of_le_castSucc _ _ hle]

private lemma toFreeMonoid_lift_word {α β : Type*} (g : α → FreeSemigroup β)
    (w : FreeSemigroup α) :
    FreeSemigroup.toFreeMonoid (FreeSemigroup.lift g w) =
      FreeSemigroup.lift (FreeSemigroup.toFreeMonoid ∘ g) w :=
  DFunLike.congr_fun
    (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
      FreeSemigroup.toFreeMonoid.comp (FreeSemigroup.lift g) = _) w

private lemma lift_stepWordVal_permWord {n : ℕ} (hn : 0 < n) (j : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    FreeSemigroup.lift (stepWordVal j) (NonUnitalFreeAlgebra.permWord hn σ) =
      NonUnitalFreeAlgebra.permWord (Nat.succ_pos n) (permStep j.castSucc.succ σ) := by
  apply FreeSemigroup.toFreeMonoid_injective
  rw [NonUnitalFreeAlgebra.permWord_def, NonUnitalFreeAlgebra.permWord_def,
    toFreeMonoid_lift_word, FreeSemigroup.lift_ofFin_eq_prod, FreeSemigroup.toFreeMonoid_ofFin]
  let k₀ : Fin n := σ⁻¹ j
  have hk₀_eq : σ k₀ = j := σ.apply_symm_apply j
  change (List.ofFn fun k : Fin n ↦ FreeSemigroup.toFreeMonoid (stepWordVal j (σ k))).prod =
    FreeMonoid.ofList (List.ofFn (permStep j.castSucc.succ σ))
  rw [list_ofFn_split k₀ (fun k : Fin n ↦ FreeSemigroup.toFreeMonoid (stepWordVal j (σ k))),
    list_ofFn_succ_split k₀ (permStep j.castSucc.succ σ)]
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  have hpre : (List.ofFn fun t : Fin k₀.1 ↦
      FreeSemigroup.toFreeMonoid (stepWordVal j (σ ⟨t.1, by omega⟩))).prod = FreeMonoid.ofList
        (List.ofFn fun t : Fin k₀.1 ↦ permStep j.castSucc.succ σ ⟨t.1, by omega⟩) := by
    rw [← prod_ofFn_freeMonoid_of]; congr 2; ext t
    have hne : σ ⟨t.1, by omega⟩ ≠ j :=
      fun h ↦ (Fin.ne_of_lt t.isLt) (σ.injective (h.trans hk₀_eq.symm))
    have hsa : k₀.succ.succAbove ⟨t.1, by omega⟩ = ⟨t.1, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
    rw [stepWordVal_of_ne hne, FreeSemigroup.toFreeMonoid_of, ← hsa,
      permStep_succ_castSucc_apply_succAbove]
  have hsuf : (List.ofFn fun t : Fin (n - 1 - k₀.1) ↦ FreeSemigroup.toFreeMonoid
      (stepWordVal j (σ ⟨k₀.1 + 1 + t.1, by omega⟩))).prod = FreeMonoid.ofList
        (List.ofFn fun t : Fin (n - 1 - k₀.1) ↦
          permStep j.castSucc.succ σ ⟨k₀.1 + 1 + 1 + t.1, by omega⟩) := by
    rw [← prod_ofFn_freeMonoid_of]; congr 2; ext t
    have hne : σ ⟨k₀.1 + 1 + t.1, by omega⟩ ≠ j :=
      fun h ↦ Fin.ne_of_gt (by simp [Fin.lt_def]; omega) (σ.injective (h.trans hk₀_eq.symm))
    have hsa : k₀.succ.succAbove ⟨k₀.1 + 1 + t.1, by omega⟩ = ⟨k₀.1 + 1 + 1 + t.1, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val])]
      exact Fin.ext (by simp; omega)
    rw [stepWordVal_of_ne hne, FreeSemigroup.toFreeMonoid_of, ← hsa,
      permStep_succ_castSucc_apply_succAbove]
  have hmid : FreeSemigroup.toFreeMonoid (stepWordVal j (σ k₀)) = FreeMonoid.ofList
      [permStep j.castSucc.succ σ k₀.castSucc, permStep j.castSucc.succ σ k₀.succ] := by
    have hsa1 : k₀.succ.succAbove k₀ = k₀.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
    have hsa2 : j.succ.succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
    have hp1 : permStep j.castSucc.succ σ k₀.castSucc = j.castSucc := by
      rw [← hsa1, permStep_succ_castSucc_apply_succAbove, hk₀_eq, hsa2]
    have hp2 : permStep j.castSucc.succ σ k₀.succ = j.succ :=
      permStep_succ_castSucc_apply_inv_succ j σ
    rw [hp1, hp2, hk₀_eq]; simp [stepWordVal]
  rw [hpre, hsuf, hmid, ← FreeMonoid.ofList_append, ← FreeMonoid.ofList_append]

private lemma of_mul_permWord_succ {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    FreeSemigroup.of 0 * FreeSemigroup.map Fin.succ (NonUnitalFreeAlgebra.permWord hn σ) =
      NonUnitalFreeAlgebra.permWord (Nat.succ_pos n) (permStep 0 σ) := by
  rw [NonUnitalFreeAlgebra.permWord_def, FreeSemigroup.map_ofFin,
    NonUnitalFreeAlgebra.permWord_def, FreeSemigroup.ofFin_succ hn (permStep 0 σ),
    permStep_zero_apply_zero]
  congr 2; exact funext fun k ↦ (permStep_zero_apply_succ σ k).symm

private lemma permWord_castSucc_mul_last {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    FreeSemigroup.map Fin.castSucc (NonUnitalFreeAlgebra.permWord hn σ) *
        FreeSemigroup.of (Fin.last n) =
      NonUnitalFreeAlgebra.permWord (Nat.succ_pos n) (permStep (Fin.last (n + 1)) σ) := by
  apply FreeSemigroup.toFreeMonoid_injective
  rw [NonUnitalFreeAlgebra.permWord_def, FreeSemigroup.map_ofFin,
    NonUnitalFreeAlgebra.permWord_def, map_mul, FreeSemigroup.toFreeMonoid_of,
    FreeSemigroup.toFreeMonoid_ofFin, FreeSemigroup.toFreeMonoid_ofFin,
    ← FreeMonoid.ofList_append]
  congr 1; refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
  have hrn : r < n + 1 := by simpa using hr
  simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
  split_ifs with hrlt
  · exact (permStep_last_apply_castSucc σ ⟨r, hrlt⟩).symm
  · rw [show (⟨r, hrn⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp; omega),
      permStep_last_apply_last]; simp [show r - n = 0 by omega]

/-- Action of `polyStep` on a single permutation monomial `permMonomial hn σ`. -/
theorem polyStep_permMonomial (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n) (i : Fin (n + 2))
    (σ : Equiv.Perm (Fin n)) :
    polyStep F hn i (NonUnitalFreeAlgebra.permMonomial hn σ) =
      NonUnitalFreeAlgebra.permMonomial (Nat.succ_pos n) (permStep i σ) := by
  refine Fin.cases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i
  · rw [polyStep_zero, NonUnitalFreeAlgebra.permMonomial_def, NonUnitalFreeAlgebra.of_def,
      NonUnitalFreeAlgebra.rename_single, MonoidAlgebra.single_mul_single, one_mul,
      of_mul_permWord_succ hn σ, NonUnitalFreeAlgebra.permMonomial_def]
  · rw [Fin.succ_last, polyStep_last, NonUnitalFreeAlgebra.permMonomial_def,
      NonUnitalFreeAlgebra.of_def, NonUnitalFreeAlgebra.rename_single,
      MonoidAlgebra.single_mul_single, one_mul, permWord_castSucc_mul_last hn σ,
      NonUnitalFreeAlgebra.permMonomial_def]
  · rw [polyStep_succ_castSucc, NonUnitalFreeAlgebra.eval_permMonomial]
    let monoSingle : FreeSemigroup (Fin (n + 1)) →ₙ* NonUnitalFreeAlgebra F (Fin (n + 1)) :=
      ⟨fun w ↦ MonoidAlgebra.single w (1 : F),
        fun w₁ w₂ ↦ by rw [MonoidAlgebra.single_mul_single, one_mul]⟩
    have hcomp : (fun k : Fin n ↦ if k < j then NonUnitalFreeAlgebra.of (R := F) k.castSucc
        else if k = j then NonUnitalFreeAlgebra.of j.castSucc * NonUnitalFreeAlgebra.of j.succ
        else NonUnitalFreeAlgebra.of k.succ) = monoSingle ∘ stepWordVal j := by
      ext k; simp only [Function.comp_apply, monoSingle, MulHom.coe_mk, stepWordVal]
      split_ifs <;> simp [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single]
    have hlift : FreeSemigroup.lift (monoSingle ∘ stepWordVal j) =
        monoSingle.comp (FreeSemigroup.lift (stepWordVal j)) :=
      FreeSemigroup.hom_ext (funext fun k ↦ by simp)
    rw [hcomp, hlift, MulHom.comp_apply, lift_stepWordVal_permWord hn j σ]
    exact (NonUnitalFreeAlgebra.permMonomial_def (R := F) (Nat.succ_pos n) _).symm

/-- Lemma `lem:2.4`: applying the polynomial step $T_i$ to $f_\sigma$ yields $f_{T_i(\sigma)}$. -/
theorem polyStep_permPoly (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n) (i : Fin (n + 2))
    (σ : Equiv.Perm (Fin n)) :
    polyStep F hn i (permPoly F hn σ) = permPoly F (Nat.succ_pos n) (permStep i σ) := by
  rw [permPoly_def, polyStep_sub, polyStep_permMonomial, polyStep_permMonomial, permStep_one,
    permPoly_def]

/-- Action of `polyStep` on a $q$-weighted permutation polynomial `qPermPoly`. -/
theorem polyStep_qPermPoly (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n) (i : Fin (n + 2))
    (q : F) (σ : Equiv.Perm (Fin n)) :
    polyStep F hn i (qPermPoly F hn q σ) = qPermPoly F (Nat.succ_pos n) q (permStep i σ) := by
  rw [qPermPoly_def, polyStep_sub, polyStep_smul, polyStep_permMonomial, polyStep_permMonomial,
    permStep_one, qPermPoly_def]

section PolyStepSatisfies

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- `polyStep` preserves polynomial satisfaction in any non-unital `F`-algebra `A`. -/
theorem SatisfiesPoly.polyStep {n : ℕ} (hn : 0 < n) (i : Fin (n + 2))
    {f : NonUnitalFreeAlgebra F (Fin n)} (hf : NonUnitalAlgebra.SatisfiesPoly F A f) :
    NonUnitalAlgebra.SatisfiesPoly F A (polyStep F hn i f) := by
  refine Fin.cases ?_ (Fin.lastCases ?_ fun _ ↦ ?_) i
  · rw [polyStep_zero]; exact (hf.rename Fin.succ).mul_left _
  · rw [Fin.succ_last, polyStep_last]; exact (hf.rename Fin.castSucc).mul_right _
  · rw [polyStep_succ_castSucc]; exact hf.comp_nonUnitalAlgHom _

/-- If `A` satisfies $f_\sigma$, then `A` satisfies $f_{T_i(\sigma)}$ for `i : Fin (n + 2)`. -/
theorem satisfiesPermId_permStep {n : ℕ} (hn : 0 < n) (i : Fin (n + 2))
    {σ : Equiv.Perm (Fin n)} (hσ : SatisfiesPermId F A hn σ) :
    SatisfiesPermId F A (Nat.succ_pos n) (permStep i σ) := by
  rw [satisfiesPermId_iff, ← polyStep_permPoly]
  exact SatisfiesPoly.polyStep hn i ((satisfiesPermId_iff hn σ).mp hσ)

/-- If `A` satisfies the $q$-weighted identity for $\sigma$, then `A` satisfies it for
$T_i(\sigma)$. -/
theorem satisfiesQPermId_permStep {n : ℕ} (hn : 0 < n) (i : Fin (n + 2)) (q : F)
    {σ : Equiv.Perm (Fin n)} (hσ : SatisfiesQPermId F A hn q σ) :
    SatisfiesQPermId F A (Nat.succ_pos n) q (permStep i σ) := by
  rw [satisfiesQPermId_iff, ← polyStep_qPermPoly]
  exact SatisfiesPoly.polyStep hn i ((satisfiesQPermId_iff hn q σ).mp hσ)

end PolyStepSatisfies

end CycleAndStep

/-! ### 4. Eventual commutativity -/

section EventualCommutativity

variable (F A : Type*) [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- A non-unital `F`-algebra `A` is **eventually commutative of degree `k`** if `2 ≤ k` and `A`
satisfies $x_0 \cdots x_{k-1} = x_{\tau(0)} \cdots x_{\tau(k-1)}$ for every
`τ : Equiv.Perm (Fin k)`. -/
def IsEventuallyCommutativeDeg (k : ℕ) : Prop :=
  2 ≤ k ∧ ∀ (hk : 0 < k) (τ : Equiv.Perm (Fin k)), SatisfiesPermId F A hk τ

/-- A non-unital `F`-algebra `A` is **eventually commutative** if it is eventually commutative of
some degree `k`. -/
def IsEventuallyCommutative : Prop :=
  ∃ k : ℕ, IsEventuallyCommutativeDeg F A k

variable {F A}

/-- Definitional formula for `IsEventuallyCommutativeDeg`. -/
theorem isEventuallyCommutativeDeg_def (k : ℕ) :
    IsEventuallyCommutativeDeg F A k =
      (2 ≤ k ∧ ∀ (hk : 0 < k) (τ : Equiv.Perm (Fin k)), SatisfiesPermId F A hk τ) := by rfl

/-- Characterization of `IsEventuallyCommutativeDeg`. -/
theorem isEventuallyCommutativeDeg_iff (k : ℕ) :
    IsEventuallyCommutativeDeg F A k ↔
      2 ≤ k ∧ ∀ (hk : 0 < k) (τ : Equiv.Perm (Fin k)), SatisfiesPermId F A hk τ := by rfl

/-- Definitional formula for `IsEventuallyCommutative`. -/
theorem isEventuallyCommutative_def :
    IsEventuallyCommutative F A = ∃ k : ℕ, IsEventuallyCommutativeDeg F A k := by rfl

/-- Characterization of `IsEventuallyCommutative`. -/
theorem isEventuallyCommutative_iff :
    IsEventuallyCommutative F A ↔ ∃ k : ℕ, IsEventuallyCommutativeDeg F A k := by rfl

theorem isEventuallyCommutativeDeg_le {k : ℕ} (h : IsEventuallyCommutativeDeg F A k) :
    2 ≤ k := (isEventuallyCommutativeDeg_iff k).mp h |>.1

theorem isEventuallyCommutativeDeg_satisfiesPermId {k : ℕ}
    (h : IsEventuallyCommutativeDeg F A k) (τ : Equiv.Perm (Fin k)) :
    SatisfiesPermId F A (Nat.lt_of_lt_of_le (by omega) (isEventuallyCommutativeDeg_le h)) τ :=
  ((isEventuallyCommutativeDeg_iff k).mp h).2 _ τ

/-- `IsEventuallyCommutativeDeg F A k` (`2 ≤ k`) holds iff `permSubgroup F A _ = ⊤`. -/
theorem isEventuallyCommutativeDeg_iff_permSubgroup_eq_top {k : ℕ} (hk : 2 ≤ k) :
    IsEventuallyCommutativeDeg F A k ↔ permSubgroup F A (by omega : 0 < k) = ⊤ := by
  rw [isEventuallyCommutativeDeg_iff, Subgroup.eq_top_iff']
  exact ⟨fun h ↦ h.2 (by omega), fun h ↦ ⟨hk, fun _ ↦ h⟩⟩

/-- General `0 < k` version of `isEventuallyCommutativeDeg_iff_permSubgroup_eq_top`. -/
theorem isEventuallyCommutativeDeg_iff_le_and_permSubgroup_eq_top {k : ℕ} (hk : 0 < k) :
    IsEventuallyCommutativeDeg F A k ↔ 2 ≤ k ∧ permSubgroup F A hk = ⊤ := by
  rw [isEventuallyCommutativeDeg_iff, Subgroup.eq_top_iff']
  exact ⟨fun h ↦ ⟨h.1, h.2 hk⟩, fun ⟨h2, htop⟩ ↦ ⟨h2, fun _ ↦ htop⟩⟩

private lemma swap_succ_eq_permStep_zero {k : ℕ} (a b : Fin k) :
    Equiv.swap a.succ b.succ = permStep 0 (Equiv.swap a b) := by
  refine Equiv.Perm.ext fun x ↦ Fin.cases ?_ (fun y ↦ ?_) x
  · rw [permStep_zero_apply_zero,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  · rw [permStep_zero_apply_succ]
    simp only [Equiv.swap_apply_def, Fin.succ_inj]; split_ifs <;> rfl

private lemma swap_castSucc_eq_permStep_last {k : ℕ} (a b : Fin k) :
    Equiv.swap a.castSucc b.castSucc = permStep (Fin.last (k + 1)) (Equiv.swap a b) := by
  refine Equiv.Perm.ext fun x ↦ Fin.lastCases ?_ (fun y ↦ ?_) x
  · rw [permStep_last_apply_last,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]
  · rw [permStep_last_apply_castSucc]
    simp only [Equiv.swap_apply_def, Fin.castSucc_inj]; split_ifs <;> rfl

/-- If `A` is eventually commutative of degree `k`, then `A` is also eventually commutative of
degree `k + 1`. -/
theorem isEventuallyCommutativeDeg_succ {k : ℕ} (hk : IsEventuallyCommutativeDeg F A k) :
    IsEventuallyCommutativeDeg F A (k + 1) := by
  rw [isEventuallyCommutativeDeg_iff] at hk
  have hk2 : 2 ≤ k := hk.1
  have hk0 : 0 < k := by omega
  have htop : permSubgroup F A (Nat.succ_pos k) = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro σ
    refine Equiv.Perm.swap_induction_on σ (Subgroup.one_mem _) fun {τ a b} _ hτ ↦ ?_
    refine Subgroup.mul_mem _ ?_ hτ
    have hsucc : ∀ u v : Fin k, Equiv.swap u.succ v.succ ∈ permSubgroup F A (Nat.succ_pos k) :=
      fun u v ↦ by
        rw [swap_succ_eq_permStep_zero]
        exact satisfiesPermId_permStep hk0 0 (hk.2 hk0 _)
    have hcast : ∀ u v : Fin k,
        Equiv.swap u.castSucc v.castSucc ∈ permSubgroup F A (Nat.succ_pos k) := fun u v ↦ by
      rw [swap_castSucc_eq_permStep_last]
      exact satisfiesPermId_permStep hk0 (Fin.last (k + 1)) (hk.2 hk0 _)
    have hlast_eq : Fin.last k = (⟨k - 1, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
    have h0_eq : (0 : Fin (k + 1)) = (⟨0, hk0⟩ : Fin k).castSucc := rfl
    have hswap0last :
        Equiv.swap (0 : Fin (k + 1)) (Fin.last k) ∈ permSubgroup F A (Nat.succ_pos k) := by
      let c : Fin (k + 1) := ⟨1, by omega⟩
      have hc0 : (0 : Fin (k + 1)) ≠ c := by simp [c, Fin.ext_iff]
      have hcl : c ≠ Fin.last k := by simp [c, Fin.ext_iff]; omega
      have h0l : (0 : Fin (k + 1)) ≠ Fin.last k := by simp [Fin.ext_iff]; omega
      have hprod : Equiv.swap (0 : Fin (k + 1)) (Fin.last k) =
          Equiv.swap 0 c * Equiv.swap c (Fin.last k) * Equiv.swap 0 c := by
        refine Equiv.ext fun z ↦ ?_
        by_cases hz0 : z = 0 <;> by_cases hzc : z = c <;> by_cases hzl : z = Fin.last k <;>
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hz0, hzc, hzl, hc0, hc0.symm, hcl,
            hcl.symm, h0l, h0l.symm]
      have h0c := h0_eq ▸ hcast ⟨0, hk0⟩ ⟨1, by omega⟩
      have hcl' := hlast_eq ▸ (show c = (⟨0, hk0⟩ : Fin k).succ from Fin.ext (by simp [c])) ▸
        hsucc ⟨0, hk0⟩ ⟨k - 1, by omega⟩
      rw [hprod]
      exact (permSubgroup F A (Nat.succ_pos k)).mul_mem
        ((permSubgroup F A (Nat.succ_pos k)).mul_mem h0c hcl') h0c
    by_cases hx_last : a = Fin.last k
    · by_cases hy0 : b = 0
      · rw [hx_last, hy0, Equiv.swap_comm]; exact hswap0last
      · obtain ⟨b', rfl⟩ := Fin.eq_succ_of_ne_zero hy0; rw [hx_last, hlast_eq]; exact hsucc _ _
    · by_cases hy_last : b = Fin.last k
      · by_cases hx0 : a = 0
        · rw [hx0, hy_last]; exact hswap0last
        · obtain ⟨a', rfl⟩ := Fin.eq_succ_of_ne_zero hx0; rw [hy_last, hlast_eq]; exact hsucc _ _
      · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr hx_last
        obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hy_last
        exact hcast a' b'
  exact (isEventuallyCommutativeDeg_iff_permSubgroup_eq_top (by omega : 2 ≤ k + 1)).mpr htop

/-- Upward monotonicity of the degree of eventual commutativity. -/
theorem isEventuallyCommutativeDeg_mono {k m : ℕ} (hkm : k ≤ m)
    (hk : IsEventuallyCommutativeDeg F A k) : IsEventuallyCommutativeDeg F A m := by
  induction m, hkm using Nat.le_induction with
  | base => exact hk
  | succ m _ ih => exact isEventuallyCommutativeDeg_succ ih

end EventualCommutativity

section CommutativeEventualCommutativity

/-- Every commutative non-unital `F`-algebra is eventually commutative of degree `2`. -/
theorem isEventuallyCommutativeDeg_of_comm {F B : Type*} [CommRing F] [NonUnitalCommRing B]
    [Module F B] [IsScalarTower F B B] [SMulCommClass F B B] :
    IsEventuallyCommutativeDeg F B 2 := by
  refine ⟨le_rfl, fun _ τ ↦ ?_⟩
  rw [satisfiesPermId_iff_eval_eq]; intro v
  have hlift (σ : Equiv.Perm (Fin 2)) :
      FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord (by omega : 0 < 2) σ) =
        v (σ 0) * v (σ 1) := by
    rw [NonUnitalFreeAlgebra.permWord_def,
      show FreeSemigroup.ofFin (by omega : 0 < 2) σ = FreeSemigroup.ofFin (Nat.succ_pos 1) σ
        from rfl, FreeSemigroup.lift_ofFin_succ (n := 1) v Nat.zero_lt_one,
      FreeSemigroup.ofFin_one, FreeSemigroup.lift_of]; rfl
  have heq : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rw [hlift 1, hlift τ]
  rcases heq (τ 0) with h0 | h0 <;> rcases heq (τ 1) with h1 | h1
  · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
  · simp [h0, h1]
  · simp [h0, h1, mul_comm]
  · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)

/-- Every commutative non-unital `F`-algebra is eventually commutative. -/
theorem isEventuallyCommutative_of_comm {F B : Type*} [CommRing F] [NonUnitalCommRing B]
    [Module F B] [IsScalarTower F B B] [SMulCommClass F B B] :
    IsEventuallyCommutative F B := ⟨2, isEventuallyCommutativeDeg_of_comm⟩

end CommutativeEventualCommutativity

/-! ### 5. Non-unital $T_0$-ideals and `FreeQuotient` -/

section NonUnitalTIdeals

/-- Predicate characterizing when a two-sided ideal `I` of `NonUnitalFreeAlgebra F X` is a
non-unital **$T_0$-ideal**: closed under `F`-scalar multiplication and all non-unital `F`-algebra
endomorphisms (substitutions without constant terms). -/
def IsNonUnitalTIdeal (F : Type*) {X : Type*} [CommRing F]
    (I : TwoSidedIdeal (NonUnitalFreeAlgebra F X)) : Prop :=
  (∀ c : F, ∀ f ∈ I, c • f ∈ I) ∧
    (∀ φ : NonUnitalFreeAlgebra F X →ₙₐ[F] NonUnitalFreeAlgebra F X, ∀ f ∈ I, φ f ∈ I)

/-- Definitional formula for `IsNonUnitalTIdeal`. -/
theorem isNonUnitalTIdeal_def (F : Type*) {X : Type*} [CommRing F]
    (I : TwoSidedIdeal (NonUnitalFreeAlgebra F X)) :
    IsNonUnitalTIdeal F I = ((∀ c : F, ∀ f ∈ I, c • f ∈ I) ∧
      (∀ φ : NonUnitalFreeAlgebra F X →ₙₐ[F] NonUnitalFreeAlgebra F X, ∀ f ∈ I, φ f ∈ I)) := by
  rfl

/-- Characterization of `IsNonUnitalTIdeal`. -/
theorem isNonUnitalTIdeal_iff (F : Type*) {X : Type*} [CommRing F]
    (I : TwoSidedIdeal (NonUnitalFreeAlgebra F X)) :
    IsNonUnitalTIdeal F I ↔ (∀ c : F, ∀ f ∈ I, c • f ∈ I) ∧
      (∀ φ : NonUnitalFreeAlgebra F X →ₙₐ[F] NonUnitalFreeAlgebra F X, ∀ f ∈ I, φ f ∈ I) := by
  rfl

/-- A bundled non-unital **$T_0$-ideal** of `NonUnitalFreeAlgebra F X`. -/
structure NonUnitalTIdeal (F X : Type*) [CommRing F] where
  /-- The underlying two-sided ideal of `NonUnitalFreeAlgebra F X`. -/
  toTwoSidedIdeal : TwoSidedIdeal (NonUnitalFreeAlgebra F X)
  /-- Closure under `F`-scalar multiplication. -/
  smul_mem' : ∀ c : F, ∀ {f : NonUnitalFreeAlgebra F X},
    f ∈ toTwoSidedIdeal → c • f ∈ toTwoSidedIdeal
  /-- Closure under non-unital `F`-algebra endomorphisms. -/
  hom_mem' : ∀ φ : NonUnitalFreeAlgebra F X →ₙₐ[F] NonUnitalFreeAlgebra F X,
    ∀ {f : NonUnitalFreeAlgebra F X}, f ∈ toTwoSidedIdeal → φ f ∈ toTwoSidedIdeal

namespace NonUnitalTIdeal

variable {F X : Type*} [CommRing F]

theorem toTwoSidedIdeal_injective : Function.Injective (toTwoSidedIdeal (F := F) (X := X)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl

noncomputable instance : SetLike (NonUnitalTIdeal F X) (NonUnitalFreeAlgebra F X) where
  coe I := (I.toTwoSidedIdeal : Set (NonUnitalFreeAlgebra F X))
  coe_injective _ _ h := toTwoSidedIdeal_injective (SetLike.coe_injective h)

noncomputable instance : PartialOrder (NonUnitalTIdeal F X) :=
  PartialOrder.lift toTwoSidedIdeal toTwoSidedIdeal_injective

@[simp]
theorem mem_toTwoSidedIdeal {I : NonUnitalTIdeal F X} {f : NonUnitalFreeAlgebra F X} :
    f ∈ I.toTwoSidedIdeal ↔ f ∈ I := Iff.rfl

theorem coe_toTwoSidedIdeal (I : NonUnitalTIdeal F X) :
    (I.toTwoSidedIdeal : Set (NonUnitalFreeAlgebra F X)) =
      (I : Set (NonUnitalFreeAlgebra F X)) := rfl

theorem toTwoSidedIdeal_le_iff {I J : NonUnitalTIdeal F X} :
    I.toTwoSidedIdeal ≤ J.toTwoSidedIdeal ↔ I ≤ J := Iff.rfl

theorem le_iff {I J : NonUnitalTIdeal F X} :
    I ≤ J ↔ (I : Set (NonUnitalFreeAlgebra F X)) ⊆ (J : Set (NonUnitalFreeAlgebra F X)) :=
  TwoSidedIdeal.le_iff

@[ext]
theorem ext {I J : NonUnitalTIdeal F X} (h : ∀ f, f ∈ I ↔ f ∈ J) : I = J := SetLike.ext h

theorem zero_mem (I : NonUnitalTIdeal F X) : (0 : NonUnitalFreeAlgebra F X) ∈ I :=
  I.toTwoSidedIdeal.zero_mem

theorem add_mem {I : NonUnitalTIdeal F X} {f g : NonUnitalFreeAlgebra F X}
    (hf : f ∈ I) (hg : g ∈ I) : f + g ∈ I := I.toTwoSidedIdeal.add_mem hf hg

theorem neg_mem {I : NonUnitalTIdeal F X} {f : NonUnitalFreeAlgebra F X} (hf : f ∈ I) :
    -f ∈ I := I.toTwoSidedIdeal.neg_mem hf

theorem sub_mem {I : NonUnitalTIdeal F X} {f g : NonUnitalFreeAlgebra F X}
    (hf : f ∈ I) (hg : g ∈ I) : f - g ∈ I := I.toTwoSidedIdeal.sub_mem hf hg

theorem mul_mem_left (I : NonUnitalTIdeal F X) (g : NonUnitalFreeAlgebra F X)
    {f : NonUnitalFreeAlgebra F X} (hf : f ∈ I) : g * f ∈ I :=
  I.toTwoSidedIdeal.mul_mem_left g f hf

theorem mul_mem_right (I : NonUnitalTIdeal F X) {f : NonUnitalFreeAlgebra F X}
    (hf : f ∈ I) (g : NonUnitalFreeAlgebra F X) : f * g ∈ I :=
  I.toTwoSidedIdeal.mul_mem_right f g hf

theorem smul_mem (I : NonUnitalTIdeal F X) (c : F) {f : NonUnitalFreeAlgebra F X}
    (hf : f ∈ I) : c • f ∈ I := I.smul_mem' c hf

theorem hom_mem (I : NonUnitalTIdeal F X)
    (φ : NonUnitalFreeAlgebra F X →ₙₐ[F] NonUnitalFreeAlgebra F X)
    {f : NonUnitalFreeAlgebra F X} (hf : f ∈ I) : φ f ∈ I := I.hom_mem' φ hf

/-- Every `NonUnitalTIdeal F X` is closed under arbitrary variable renamings `e : X → X`. -/
theorem rename_mem (I : NonUnitalTIdeal F X) (e : X → X) {f : NonUnitalFreeAlgebra F X}
    (hf : f ∈ I) : NonUnitalFreeAlgebra.rename e f ∈ I :=
  I.hom_mem (NonUnitalFreeAlgebra.rename e) hf

theorem isNonUnitalTIdeal_toTwoSidedIdeal (I : NonUnitalTIdeal F X) :
    IsNonUnitalTIdeal F I.toTwoSidedIdeal := ⟨fun c _ ↦ I.smul_mem c, fun φ _ ↦ I.hom_mem φ⟩

noncomputable instance : InfSet (NonUnitalTIdeal F X) where
  sInf S :=
    { toTwoSidedIdeal := sInf (toTwoSidedIdeal '' S)
      smul_mem' := fun c _ hf ↦ by
        rw [TwoSidedIdeal.mem_sInf] at hf ⊢
        rintro _ ⟨I, hI, rfl⟩; exact I.smul_mem c (hf _ ⟨I, hI, rfl⟩)
      hom_mem' := fun φ _ hf ↦ by
        rw [TwoSidedIdeal.mem_sInf] at hf ⊢
        rintro _ ⟨I, hI, rfl⟩; exact I.hom_mem φ (hf _ ⟨I, hI, rfl⟩) }

@[simp]
theorem mem_sInf {S : Set (NonUnitalTIdeal F X)} {f : NonUnitalFreeAlgebra F X} :
    f ∈ sInf S ↔ ∀ I ∈ S, f ∈ I := by
  change f ∈ sInf (toTwoSidedIdeal '' S) ↔ _; rw [TwoSidedIdeal.mem_sInf]
  exact ⟨fun h I hI ↦ h _ ⟨I, hI, rfl⟩, fun h _ ⟨I, hI, hEq⟩ ↦ hEq ▸ h I hI⟩

noncomputable instance : Top (NonUnitalTIdeal F X) where
  top := ⟨⊤, fun _ _ _ ↦ TwoSidedIdeal.mem_top _, fun _ _ _ ↦ TwoSidedIdeal.mem_top _⟩

@[simp]
theorem mem_top {f : NonUnitalFreeAlgebra F X} :
    f ∈ (⊤ : NonUnitalTIdeal F X) := TwoSidedIdeal.mem_top _

noncomputable instance : Bot (NonUnitalTIdeal F X) where
  bot := ⟨⊥, fun _ _ hf ↦ by rw [TwoSidedIdeal.mem_bot] at hf ⊢; simp [hf],
    fun _ _ hf ↦ by rw [TwoSidedIdeal.mem_bot] at hf ⊢; simp [hf]⟩

@[simp]
theorem mem_bot {f : NonUnitalFreeAlgebra F X} :
    f ∈ (⊥ : NonUnitalTIdeal F X) ↔ f = 0 := TwoSidedIdeal.mem_bot _

noncomputable instance : CompleteSemilatticeInf (NonUnitalTIdeal F X) where
  isGLB_sInf S := ⟨fun I hI f hf ↦ (mem_sInf.mp (show f ∈ sInf S from hf)) I hI,
    fun J hJ f hf ↦ by change f ∈ sInf S; rw [mem_sInf]; exact fun I hI ↦ hJ hI hf⟩

noncomputable instance : CompleteLattice (NonUnitalTIdeal F X) :=
  completeLatticeOfCompleteSemilatticeInf (NonUnitalTIdeal F X)

end NonUnitalTIdeal

section OrdinaryTIdealBridge

variable (F A X : Type*) [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- The ordinary $T_0$-ideal `NonUnitalAlgebra.ordinaryTIdeal F A X` packaged as a
`TwoSidedIdeal (NonUnitalFreeAlgebra F X)`. -/
noncomputable def ordinaryTIdeal_toTwoSidedIdeal : TwoSidedIdeal (NonUnitalFreeAlgebra F X) :=
  TwoSidedIdeal.mk' {f | NonUnitalAlgebra.SatisfiesPoly F A f} NonUnitalAlgebra.satisfiesPoly_zero
    (fun hf hg ↦ hf.add hg) (fun hf ↦ hf.neg)
    (fun {g _} hf ↦ hf.mul_left g) (fun {_ g} hf ↦ hf.mul_right g)

variable {F A X}

@[simp, grind =]
theorem mem_ordinaryTIdeal_toTwoSidedIdeal_iff {f : NonUnitalFreeAlgebra F X} :
    f ∈ ordinaryTIdeal_toTwoSidedIdeal F A X ↔ NonUnitalAlgebra.SatisfiesPoly F A f := by
  rw [ordinaryTIdeal_toTwoSidedIdeal, TwoSidedIdeal.mem_mk']; rfl

theorem coe_ordinaryTIdeal_toTwoSidedIdeal :
    (ordinaryTIdeal_toTwoSidedIdeal F A X : Set (NonUnitalFreeAlgebra F X)) =
      (NonUnitalAlgebra.ordinaryTIdeal F A X : Set (NonUnitalFreeAlgebra F X)) := by ext f; simp

/-- The ordinary $T_0$-ideal of `A` satisfies `IsNonUnitalTIdeal`. -/
theorem isNonUnitalTIdeal_ordinaryTIdeal :
    IsNonUnitalTIdeal F (ordinaryTIdeal_toTwoSidedIdeal F A X) :=
  ⟨fun c _ hf ↦ mem_ordinaryTIdeal_toTwoSidedIdeal_iff.mpr
      ((mem_ordinaryTIdeal_toTwoSidedIdeal_iff.mp hf).smul c),
   fun φ _ hf ↦ mem_ordinaryTIdeal_toTwoSidedIdeal_iff.mpr
      ((mem_ordinaryTIdeal_toTwoSidedIdeal_iff.mp hf).comp_nonUnitalAlgHom φ)⟩

variable (F A X) in
/-- The ordinary $T_0$-ideal of `A` as a bundled `NonUnitalTIdeal F X`. -/
noncomputable def ordinaryTIdeal_toNonUnitalTIdeal : NonUnitalTIdeal F X where
  toTwoSidedIdeal := ordinaryTIdeal_toTwoSidedIdeal F A X
  smul_mem' c _ hf := isNonUnitalTIdeal_ordinaryTIdeal.1 c _ hf
  hom_mem' φ _ hf := isNonUnitalTIdeal_ordinaryTIdeal.2 φ _ hf

@[simp, grind =]
theorem mem_ordinaryTIdeal_toNonUnitalTIdeal_iff {f : NonUnitalFreeAlgebra F X} :
    f ∈ ordinaryTIdeal_toNonUnitalTIdeal F A X ↔ NonUnitalAlgebra.SatisfiesPoly F A f := by
  rw [← NonUnitalTIdeal.mem_toTwoSidedIdeal]; exact mem_ordinaryTIdeal_toTwoSidedIdeal_iff

end OrdinaryTIdealBridge

section TIdealSpan

variable (F : Type*) {X : Type*} [CommRing F]

/-- The non-unital $T_0$-ideal generated by a set `S : Set (NonUnitalFreeAlgebra F X)`. -/
noncomputable def nonUnitalTIdealSpan (S : Set (NonUnitalFreeAlgebra F X)) :
    NonUnitalTIdeal F X := sInf {I : NonUnitalTIdeal F X | S ⊆ I}

variable {F}

/-- Definitional formula for `nonUnitalTIdealSpan`. -/
theorem nonUnitalTIdealSpan_def (S : Set (NonUnitalFreeAlgebra F X)) :
    nonUnitalTIdealSpan F S = sInf {I : NonUnitalTIdeal F X | S ⊆ I} := by rfl

theorem subset_nonUnitalTIdealSpan {S : Set (NonUnitalFreeAlgebra F X)} :
    S ⊆ (nonUnitalTIdealSpan F S : Set (NonUnitalFreeAlgebra F X)) := fun _ hf ↦ by
  rw [nonUnitalTIdealSpan_def, SetLike.mem_coe, NonUnitalTIdeal.mem_sInf]; exact fun _ hI ↦ hI hf

theorem mem_nonUnitalTIdealSpan_iff {S : Set (NonUnitalFreeAlgebra F X)}
    {f : NonUnitalFreeAlgebra F X} :
    f ∈ nonUnitalTIdealSpan F S ↔ ∀ I : NonUnitalTIdeal F X, S ⊆ I → f ∈ I := by
  rw [nonUnitalTIdealSpan_def, NonUnitalTIdeal.mem_sInf]; rfl

theorem nonUnitalTIdealSpan_le_iff {S : Set (NonUnitalFreeAlgebra F X)}
    {I : NonUnitalTIdeal F X} :
    nonUnitalTIdealSpan F S ≤ I ↔ S ⊆ (I : Set (NonUnitalFreeAlgebra F X)) :=
  ⟨fun h ↦ subset_nonUnitalTIdealSpan.trans h,
   fun h _ hf ↦ (mem_nonUnitalTIdealSpan_iff.mp hf) I h⟩

theorem nonUnitalTIdealSpan_mono {S T : Set (NonUnitalFreeAlgebra F X)} (h : S ⊆ T) :
    nonUnitalTIdealSpan F S ≤ nonUnitalTIdealSpan F T :=
  nonUnitalTIdealSpan_le_iff.mpr (h.trans subset_nonUnitalTIdealSpan)

theorem nonUnitalTIdealSpan_gc :
    GaloisConnection (nonUnitalTIdealSpan F (X := X))
      (fun I : NonUnitalTIdeal F X ↦ (I : Set (NonUnitalFreeAlgebra F X))) :=
  fun _ _ ↦ nonUnitalTIdealSpan_le_iff

/-- Induction principle for membership in `nonUnitalTIdealSpan F S`. -/
@[elab_as_elim]
theorem nonUnitalTIdealSpan_induction {S : Set (NonUnitalFreeAlgebra F X)}
    {p : (f : NonUnitalFreeAlgebra F X) → f ∈ nonUnitalTIdealSpan F S → Prop}
    (mem : ∀ (f) (hf : f ∈ S), p f (subset_nonUnitalTIdealSpan hf))
    (zero : p 0 (NonUnitalTIdeal.zero_mem _))
    (add : ∀ f g hf hg, p f hf → p g hg → p (f + g) (NonUnitalTIdeal.add_mem hf hg))
    (neg : ∀ f hf, p f hf → p (-f) (NonUnitalTIdeal.neg_mem hf))
    (mul_left : ∀ g f hf, p f hf → p (g * f) (NonUnitalTIdeal.mul_mem_left _ g hf))
    (mul_right : ∀ f g hf, p f hf → p (f * g) (NonUnitalTIdeal.mul_mem_right _ hf g))
    (smul : ∀ (c : F) f hf, p f hf → p (c • f) (NonUnitalTIdeal.smul_mem _ c hf))
    (hom : ∀ (φ : NonUnitalFreeAlgebra F X →ₙₐ[F] NonUnitalFreeAlgebra F X) f hf,
      p f hf → p (φ f) (NonUnitalTIdeal.hom_mem _ φ hf))
    {f : NonUnitalFreeAlgebra F X} (hf : f ∈ nonUnitalTIdealSpan F S) : p f hf := by
  let J : NonUnitalTIdeal F X :=
    { toTwoSidedIdeal := TwoSidedIdeal.mk' {f | ∃ hf, p f hf} ⟨NonUnitalTIdeal.zero_mem _, zero⟩
        (fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦ ⟨NonUnitalTIdeal.add_mem hx1 hy1, add _ _ hx1 hy1 hx2 hy2⟩)
        (fun ⟨hx1, hx2⟩ ↦ ⟨NonUnitalTIdeal.neg_mem hx1, neg _ hx1 hx2⟩)
        (fun {g _} ⟨hy1, hy2⟩ ↦ ⟨NonUnitalTIdeal.mul_mem_left _ g hy1, mul_left g _ hy1 hy2⟩)
        (fun {_ g} ⟨hx1, hx2⟩ ↦ ⟨NonUnitalTIdeal.mul_mem_right _ hx1 g, mul_right _ g hx1 hx2⟩)
      smul_mem' := fun c f hfc ↦ by
        obtain ⟨hf1, hf2⟩ := (TwoSidedIdeal.mem_mk' ..).mp hfc
        rw [TwoSidedIdeal.mem_mk']; exact ⟨NonUnitalTIdeal.smul_mem _ c hf1, smul c f hf1 hf2⟩
      hom_mem' := fun φ f hfc ↦ by
        obtain ⟨hf1, hf2⟩ := (TwoSidedIdeal.mem_mk' ..).mp hfc
        rw [TwoSidedIdeal.mem_mk']; exact ⟨NonUnitalTIdeal.hom_mem _ φ hf1, hom φ f hf1 hf2⟩ }
  have hle : nonUnitalTIdealSpan F S ≤ J := nonUnitalTIdealSpan_le_iff.mpr fun g hg ↦ by
    change g ∈ J.toTwoSidedIdeal; dsimp [J]; rw [TwoSidedIdeal.mem_mk']
    exact ⟨subset_nonUnitalTIdealSpan hg, mem g hg⟩
  have hfJ : f ∈ J.toTwoSidedIdeal := hle hf
  dsimp [J] at hfJ; rw [TwoSidedIdeal.mem_mk'] at hfJ; exact hfJ.2

/-- Injective variable renaming `e : X → Y` maps `nonUnitalTIdealSpan F S` into
`nonUnitalTIdealSpan F (NonUnitalFreeAlgebra.rename e '' S)`. -/
theorem rename_mem_nonUnitalTIdealSpan_of_injective {Y : Type*} {e : X → Y}
    (he : Function.Injective e) {S : Set (NonUnitalFreeAlgebra F X)}
    {f : NonUnitalFreeAlgebra F X} (hf : f ∈ nonUnitalTIdealSpan F S) :
    NonUnitalFreeAlgebra.rename e f ∈
      nonUnitalTIdealSpan F (NonUnitalFreeAlgebra.rename e '' S) := by
  classical
  induction hf using nonUnitalTIdealSpan_induction with
  | mem g hg => exact subset_nonUnitalTIdealSpan ⟨g, hg, rfl⟩
  | zero => rw [map_zero]; exact NonUnitalTIdeal.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact NonUnitalTIdeal.add_mem ih1 ih2
  | neg _ _ ih => rw [map_neg]; exact NonUnitalTIdeal.neg_mem ih
  | mul_left g _ _ ih => rw [map_mul]; exact NonUnitalTIdeal.mul_mem_left _ _ ih
  | mul_right _ g _ ih => rw [map_mul]; exact NonUnitalTIdeal.mul_mem_right _ ih _
  | smul c _ _ ih => rw [map_smul]; exact NonUnitalTIdeal.smul_mem _ c ih
  | hom φ g _ ih =>
    let v : Y → NonUnitalFreeAlgebra F Y := fun y ↦ if h : ∃ x : X, e x = y then
      NonUnitalFreeAlgebra.rename e (φ (NonUnitalFreeAlgebra.of h.choose)) else 0
    have hcomp : (NonUnitalFreeAlgebra.eval (R := F) v).comp (NonUnitalFreeAlgebra.rename e) =
        (NonUnitalFreeAlgebra.rename e).comp φ := by
      ext x; have hx : ∃ x' : X, e x' = e x := ⟨x, rfl⟩
      simp [v, hx, he hx.choose_spec]
    rw [show NonUnitalFreeAlgebra.rename e (φ g) = NonUnitalFreeAlgebra.eval (R := F) v
      (NonUnitalFreeAlgebra.rename e g) from (DFunLike.congr_fun hcomp g).symm]
    exact NonUnitalTIdeal.hom_mem _ (NonUnitalFreeAlgebra.eval v) ih

end TIdealSpan

section FreeQuotientSection

/-- Wrapper around `(NonUnitalFreeAlgebra F X) ⧸ I.toTwoSidedIdeal` for `I : NonUnitalTIdeal F X`,
giving non-orphan `NonUnitalRing`, `Module F`, `IsScalarTower F`, and `SMulCommClass F`
instances. -/
structure FreeQuotient {F X : Type*} [CommRing F] (I : NonUnitalTIdeal F X) where
  /-- Construct an element of `FreeQuotient I` from a quotient class. -/
  ofQuot ::
  /-- Project to the underlying `TwoSidedIdeal` quotient. -/
  toQuot : NonUnitalFreeAlgebra F X ⧸ I.toTwoSidedIdeal

namespace FreeQuotient

variable {F X : Type*} [CommRing F]

theorem toQuot_injective {I : NonUnitalTIdeal F X} :
    Function.Injective (toQuot (I := I)) := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl

@[ext]
theorem ext {I : NonUnitalTIdeal F X} {x y : FreeQuotient I} (h : x.toQuot = y.toQuot) : x = y :=
  toQuot_injective h

@[simp]
theorem toQuot_ofQuot {I : NonUnitalTIdeal F X}
    (x : NonUnitalFreeAlgebra F X ⧸ I.toTwoSidedIdeal) : (ofQuot x).toQuot = x := rfl

@[simp]
theorem ofQuot_toQuot {I : NonUnitalTIdeal F X} (x : FreeQuotient I) : ofQuot x.toQuot = x := rfl

section RingAndModuleInstances

variable (I : NonUnitalTIdeal F X)

noncomputable instance : Zero (FreeQuotient I) := ⟨⟨0⟩⟩
noncomputable instance : Add (FreeQuotient I) := ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩
noncomputable instance : Neg (FreeQuotient I) := ⟨fun x ↦ ⟨-x.toQuot⟩⟩
noncomputable instance : Sub (FreeQuotient I) := ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩
noncomputable instance : Mul (FreeQuotient I) := ⟨fun x y ↦ ⟨x.toQuot * y.toQuot⟩⟩
noncomputable instance : SMul ℕ (FreeQuotient I) := ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
noncomputable instance : SMul ℤ (FreeQuotient I) := ⟨fun z x ↦ ⟨z • x.toQuot⟩⟩

noncomputable instance : NonUnitalRing (FreeQuotient I) :=
  Function.Injective.nonUnitalRing toQuot (toQuot_injective (I := I))
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : SMul F (FreeQuotient I) :=
  ⟨fun c x ↦ ⟨Quotient.liftOn' x.toQuot
    (fun a ↦ TwoSidedIdeal.Quotient.mk I.toTwoSidedIdeal (c • a))
    fun a b (hab : I.toTwoSidedIdeal.quotientRel a b) ↦ by
      rw [TwoSidedIdeal.quotientRel_def] at hab
      exact TwoSidedIdeal.Quotient.eq.mpr (by simpa [smul_sub] using I.smul_mem c hab)⟩⟩

private noncomputable def mkFun (a : NonUnitalFreeAlgebra F X) : FreeQuotient I :=
  ⟨TwoSidedIdeal.Quotient.mk I.toTwoSidedIdeal a⟩

private theorem mkFun_surjective : Function.Surjective (mkFun I) := fun ⟨x⟩ ↦ by
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I.toTwoSidedIdeal x; exact ⟨a, rfl⟩

private theorem mkFun_zero : mkFun I 0 = 0 := ext (map_zero _)

private theorem mkFun_add (a b : NonUnitalFreeAlgebra F X) :
    mkFun I (a + b) = mkFun I a + mkFun I b := ext (map_add _ a b)

private theorem mkFun_mul (a b : NonUnitalFreeAlgebra F X) :
    mkFun I (a * b) = mkFun I a * mkFun I b := ext (map_mul _ a b)

private theorem mkFun_smul (c : F) (a : NonUnitalFreeAlgebra F X) :
    mkFun I (c • a) = c • mkFun I a := by
  apply ext
  change TwoSidedIdeal.Quotient.mk I.toTwoSidedIdeal (c • a) =
    Quotient.liftOn' (TwoSidedIdeal.Quotient.mk I.toTwoSidedIdeal a) _ _
  rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk I.toTwoSidedIdeal a]; rfl

noncomputable instance : Module F (FreeQuotient I) where
  one_smul x := by obtain ⟨a, rfl⟩ := mkFun_surjective I x; rw [← mkFun_smul, one_smul]
  mul_smul _ _ x := by obtain ⟨_, rfl⟩ := mkFun_surjective I x; simp only [← mkFun_smul, mul_smul]
  smul_zero _ := by rw [← mkFun_zero, ← mkFun_smul, smul_zero]
  smul_add _ x y := by
    obtain ⟨_, rfl⟩ := mkFun_surjective I x; obtain ⟨_, rfl⟩ := mkFun_surjective I y
    simp only [← mkFun_add, ← mkFun_smul, smul_add]
  add_smul _ _ x := by
    obtain ⟨_, rfl⟩ := mkFun_surjective I x; simp only [← mkFun_smul, ← mkFun_add, add_smul]
  zero_smul x := by
    obtain ⟨_, rfl⟩ := mkFun_surjective I x; rw [← mkFun_smul, zero_smul, mkFun_zero]

noncomputable instance : IsScalarTower F (FreeQuotient I) (FreeQuotient I) where
  smul_assoc _ x y := by
    obtain ⟨_, rfl⟩ := mkFun_surjective I x; obtain ⟨_, rfl⟩ := mkFun_surjective I y
    simp only [smul_eq_mul, ← mkFun_smul, ← mkFun_mul, smul_mul_assoc]

noncomputable instance : SMulCommClass F (FreeQuotient I) (FreeQuotient I) where
  smul_comm _ x y := by
    obtain ⟨_, rfl⟩ := mkFun_surjective I x; obtain ⟨_, rfl⟩ := mkFun_surjective I y
    simp only [smul_eq_mul, ← mkFun_smul, ← mkFun_mul, mul_smul_comm]

/-- Canonical surjective non-unital `F`-algebra homomorphism
`NonUnitalFreeAlgebra F X →ₙₐ[F] FreeQuotient I`. -/
noncomputable def mkHom : NonUnitalFreeAlgebra F X →ₙₐ[F] FreeQuotient I :=
  { toFun := mkFun I, map_zero' := mkFun_zero I, map_add' := mkFun_add I,
    map_mul' := mkFun_mul I, map_smul' := mkFun_smul I }

@[simp]
theorem toQuot_mkHom (a : NonUnitalFreeAlgebra F X) :
    (mkHom I a).toQuot = TwoSidedIdeal.Quotient.mk I.toTwoSidedIdeal a := by rfl

theorem mkHom_surjective : Function.Surjective (mkHom I) := mkFun_surjective I

@[elab_as_elim]
theorem induction_on {p : FreeQuotient I → Prop} (x : FreeQuotient I)
    (h : ∀ a : NonUnitalFreeAlgebra F X, p (mkHom I a)) : p x := by
  obtain ⟨a, rfl⟩ := mkHom_surjective I x; exact h a

theorem «forall» {p : FreeQuotient I → Prop} :
    (∀ x : FreeQuotient I, p x) ↔ ∀ a : NonUnitalFreeAlgebra F X, p (mkHom I a) :=
  ⟨fun h a ↦ h (mkHom I a), fun h x ↦ induction_on I x h⟩

@[simp]
theorem mkHom_eq_zero_iff {f : NonUnitalFreeAlgebra F X} : mkHom I f = 0 ↔ f ∈ I := by
  rw [FreeQuotient.ext_iff, toQuot_mkHom]
  change TwoSidedIdeal.Quotient.mk I.toTwoSidedIdeal f = 0 ↔ _
  rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, NonUnitalTIdeal.mem_toTwoSidedIdeal]

theorem mkHom_eq_iff {f g : NonUnitalFreeAlgebra F X} : mkHom I f = mkHom I g ↔ f - g ∈ I := by
  rw [← sub_eq_zero, ← map_sub, mkHom_eq_zero_iff]

end RingAndModuleInstances

end FreeQuotient

section QuotientSatisfaction

variable {F X : Type*} [CommRing F]

/-- General polynomial satisfaction in `FreeQuotient I`. -/
theorem satisfiesPoly_freeQuotient_iff_forall {I : NonUnitalTIdeal F X} {Y : Type*}
    {f : NonUnitalFreeAlgebra F Y} :
    NonUnitalAlgebra.SatisfiesPoly F (FreeQuotient I) f ↔
      ∀ φ : NonUnitalFreeAlgebra F Y →ₙₐ[F] NonUnitalFreeAlgebra F X, φ f ∈ I := by
  rw [NonUnitalAlgebra.satisfiesPoly_iff]
  refine ⟨fun h φ ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (FreeQuotient.mkHom I ∘ φ ∘ NonUnitalFreeAlgebra.of)
    have hcomp : (FreeQuotient.mkHom I).comp φ =
        NonUnitalFreeAlgebra.eval (FreeQuotient.mkHom I ∘ φ ∘ NonUnitalFreeAlgebra.of) := by
      ext y; simp
    rw [← hcomp, NonUnitalAlgHom.comp_apply, FreeQuotient.mkHom_eq_zero_iff] at hv; exact hv
  · choose w hw using fun y ↦ FreeQuotient.mkHom_surjective I (v y)
    have hcomp : (FreeQuotient.mkHom I).comp (NonUnitalFreeAlgebra.eval (R := F) w) =
        NonUnitalFreeAlgebra.eval v := by ext y; simp [← hw y]
    rw [← hcomp, NonUnitalAlgHom.comp_apply, FreeQuotient.mkHom_eq_zero_iff]
    exact h (NonUnitalFreeAlgebra.eval w)

/-- Polynomial satisfaction in `FreeQuotient I` for `f : NonUnitalFreeAlgebra F X` is equivalent
to membership `f ∈ I`. -/
@[simp]
theorem satisfiesPoly_freeQuotient_iff {I : NonUnitalTIdeal F X} {f : NonUnitalFreeAlgebra F X} :
    NonUnitalAlgebra.SatisfiesPoly F (FreeQuotient I) f ↔ f ∈ I := by
  rw [satisfiesPoly_freeQuotient_iff_forall]
  refine ⟨fun h ↦ ?_, fun hf φ ↦ I.hom_mem φ hf⟩
  simpa using h (NonUnitalAlgHom.id F (NonUnitalFreeAlgebra F X))

/-- Polynomial satisfaction in `FreeQuotient I` (`I : NonUnitalTIdeal F ℕ`) of
`f : NonUnitalFreeAlgebra F (Fin k)` is equivalent to
`NonUnitalFreeAlgebra.rename Fin.val f ∈ I`. -/
theorem satisfiesPoly_freeQuotient_fin_iff {I : NonUnitalTIdeal F ℕ} {k : ℕ}
    {f : NonUnitalFreeAlgebra F (Fin k)} :
    NonUnitalAlgebra.SatisfiesPoly F (FreeQuotient I) f ↔
      NonUnitalFreeAlgebra.rename Fin.val f ∈ I := by
  rw [satisfiesPoly_freeQuotient_iff_forall]
  refine ⟨fun h ↦ h (NonUnitalFreeAlgebra.rename Fin.val), fun hf φ ↦ ?_⟩
  let ψ : NonUnitalFreeAlgebra F ℕ →ₙₐ[F] NonUnitalFreeAlgebra F ℕ := NonUnitalFreeAlgebra.eval
    fun n ↦ if hn : n < k then φ (NonUnitalFreeAlgebra.of ⟨n, hn⟩) else 0
  have hcomp : ψ.comp (NonUnitalFreeAlgebra.rename Fin.val) = φ := by ext i; simp [ψ]
  rw [← hcomp, NonUnitalAlgHom.comp_apply]; exact I.hom_mem ψ hf

@[simp]
theorem satisfiesPermId_freeQuotient_iff {I : NonUnitalTIdeal F ℕ} {k : ℕ} (hk : 0 < k)
    (σ : Equiv.Perm (Fin k)) :
    SatisfiesPermId F (FreeQuotient I) hk σ ↔ permPolyNat F hk σ ∈ I := by
  rw [satisfiesPermId_iff, permPolyNat_def]; exact satisfiesPoly_freeQuotient_fin_iff

@[simp]
theorem satisfiesQPermId_freeQuotient_iff {I : NonUnitalTIdeal F ℕ} {k : ℕ} (hk : 0 < k)
    (q : F) (σ : Equiv.Perm (Fin k)) :
    SatisfiesQPermId F (FreeQuotient I) hk q σ ↔ qPermPolyNat F hk q σ ∈ I := by
  rw [satisfiesQPermId_iff, qPermPolyNat_def]; exact satisfiesPoly_freeQuotient_fin_iff

end QuotientSatisfaction

end FreeQuotientSection

end NonUnitalTIdeals

end Papers.arxiv_2407_09666
