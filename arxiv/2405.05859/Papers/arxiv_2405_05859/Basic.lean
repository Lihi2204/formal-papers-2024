module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Dialgebras and Core Non-Unital Poisson Algebra Structures

Foundational structures for dialgebras and non-unital commutative Poisson algebras:
- Dialgebras `(A, mul, br)`: subalgebras, ideals, abelian subspaces, derived and lower central
  series, solvability, nilpotency, normalizers, and the self-normalizer obstruction for proper
  subalgebras of nilpotent dialgebras.
- Non-unital commutative Poisson algebras `(P, *, B)` via `PoissonAlgebra.IsPoissonBracket`,
  multiplication operators `PMap` and `QMap`, subalgebras, ideals, maximal subalgebras, annihilator,
  Lie center, normalizer stability, and one-sided lower central series recurrence.
- Diamond-free `PoissonAlgebra.LiePart` wrapper bridging to Mathlib's `LieRing` and `LieAlgebra`,
  transferring solvability and nilpotency to the underlying Lie algebra.

## Main declarations

- `Dialgebra.IsSubalgebra`, `Dialgebra.IsIdeal`, `Dialgebra.IsAbelian`, `Dialgebra.prodSubmodule`
- `Dialgebra.derivedSeries`, `Dialgebra.IsSolvable`, `Dialgebra.lowerCentralSeries`,
  `Dialgebra.IsNilpotent`, `Dialgebra.normalizer`, `Dialgebra.IsSelfNormalizing`
- `Dialgebra.normalizer_ne_self_of_isNilpotent`, `Dialgebra.lt_normalizer_of_isNilpotent`
- `PoissonAlgebra.mulBil`, `PoissonAlgebra.IsPoissonBracket`, `PoissonAlgebra.IsTrivial`,
  `PoissonAlgebra.IsNonTrivial`, `PoissonAlgebra.PMap`, `PoissonAlgebra.QMap`
- `PoissonAlgebra.IsSubalgebra`, `PoissonAlgebra.IsIdeal`, `PoissonAlgebra.IsAbelian`,
  `PoissonAlgebra.IsMaximalSubalgebra`, `PoissonAlgebra.normalizer`, `PoissonAlgebra.annihilator`,
  `PoissonAlgebra.lieCenter`, `PoissonAlgebra.derivedSeries`, `PoissonAlgebra.lowerCentralSeries`
- `PoissonAlgebra.lowerCentralSeries_succ_eq`, `PoissonAlgebra.isSubalgebra_normalizer`,
  `PoissonAlgebra.isIdeal_or_normalizer_eq_self_of_isMaximalSubalgebra`,
  `PoissonAlgebra.normalizer_eq_top_of_isNilpotent_of_isMaximalSubalgebra`
- `PoissonAlgebra.LiePart`, `PoissonAlgebra.IsPoissonBracket.LieAlg`,
  `PoissonAlgebra.lieIsSolvable_of_isSolvable`, `PoissonAlgebra.lieIsNilpotent_of_isNilpotent`

## Source correspondence

- Dialgebras and Proposition `\label{normnil}`: `Dialgebra.normalizer_ne_self_of_isNilpotent`,
  `Dialgebra.lt_normalizer_of_isNilpotent`.
- Poisson algebras, lower central series, normalizers, and Remark `\label{remark1}`:
  `PoissonAlgebra.lowerCentralSeries_succ_eq`, `PoissonAlgebra.isSubalgebra_normalizer`,
  `PoissonAlgebra.isIdeal_or_normalizer_eq_self_of_isMaximalSubalgebra`,
  `PoissonAlgebra.normalizer_eq_top_of_isNilpotent_of_isMaximalSubalgebra`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace Dialgebra

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A submodule of `(A, mul, br)` closed under both bilinear multiplications. -/
def IsSubalgebra (mul br : A →ₗ[R] A →ₗ[R] A) (S : Submodule R A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, mul x y ∈ S ∧ br x y ∈ S

/-- A submodule of `(A, mul, br)` absorbing both multiplications on both sides. -/
def IsIdeal (mul br : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  ∀ x ∈ I, ∀ y : A, mul x y ∈ I ∧ mul y x ∈ I ∧ br x y ∈ I ∧ br y x ∈ I

/-- A submodule of `(A, mul, br)` on which both multiplications vanish. -/
def IsAbelian (mul br : A →ₗ[R] A →ₗ[R] A) (S : Submodule R A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, mul x y = 0 ∧ br x y = 0

/-- The product submodule `f(S, T)` spanned by `{f x y | x ∈ S, y ∈ T}`. -/
def prodSubmodule (f : A →ₗ[R] A →ₗ[R] A) (S T : Submodule R A) : Submodule R A :=
  Submodule.span R {z | ∃ x ∈ S, ∃ y ∈ T, z = f x y}
lemma prodSubmodule_def (f : A →ₗ[R] A →ₗ[R] A) (S T : Submodule R A) :
    prodSubmodule f S T = Submodule.span R {z | ∃ x ∈ S, ∃ y ∈ T, z = f x y} := rfl
lemma mem_prodSubmodule_of_mem {f : A →ₗ[R] A →ₗ[R] A} {S T : Submodule R A} {x y : A}
    (hx : x ∈ S) (hy : y ∈ T) : f x y ∈ prodSubmodule f S T :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
lemma prodSubmodule_mono {f : A →ₗ[R] A →ₗ[R] A} {S₁ S₂ T₁ T₂ : Submodule R A}
    (hS : S₁ ≤ S₂) (hT : T₁ ≤ T₂) : prodSubmodule f S₁ T₁ ≤ prodSubmodule f S₂ T₂ :=
  Submodule.span_mono fun _ ⟨x, hx, y, hy, hz⟩ ↦ ⟨x, hS hx, y, hT hy, hz⟩
lemma prodSubmodule_le_iff {f : A →ₗ[R] A →ₗ[R] A} {S T U : Submodule R A} :
    prodSubmodule f S T ≤ U ↔ ∀ x ∈ S, ∀ y ∈ T, f x y ∈ U := by
  rw [prodSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩
lemma prodSubmodule_sup_right_le (f : A →ₗ[R] A →ₗ[R] A) {S T₁ T₂ U : Submodule R A}
    (h₁ : prodSubmodule f S T₁ ≤ U) (h₂ : prodSubmodule f S T₂ ≤ U) :
    prodSubmodule f S (T₁ ⊔ T₂) ≤ U := by
  rw [prodSubmodule_le_iff] at h₁ h₂ ⊢; intro x hx y hy
  rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rw [map_add]; exact U.add_mem (h₁ x hx y₁ hy₁) (h₂ x hx y₂ hy₂)
lemma prodSubmodule_prod_le (f g : A →ₗ[R] A →ₗ[R] A) {S T W U : Submodule R A}
    (h : ∀ x ∈ S, ∀ u ∈ T, ∀ v ∈ W, f x (g u v) ∈ U) :
    prodSubmodule f S (prodSubmodule g T W) ≤ U :=
  prodSubmodule_le_iff.mpr fun x hx _ hz ↦
    (prodSubmodule_le_iff (f := g) (S := T) (T := W) (U := U.comap (f x))).mpr
      (fun u hu v hv ↦ h x hx u hu v hv) hz
lemma isSubalgebra_of_isIdeal {mul br : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (hI : IsIdeal mul br I) : IsSubalgebra mul br I :=
  fun x hx y _ ↦ ⟨(hI x hx y).1, (hI x hx y).2.2.1⟩
lemma isSubalgebra_of_isAbelian {mul br : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A}
    (hS : IsAbelian mul br S) : IsSubalgebra mul br S := fun x hx y hy ↦ by
  obtain ⟨hm, hb⟩ := hS x hx y hy; rw [hm, hb]; exact ⟨S.zero_mem, S.zero_mem⟩
lemma isIdeal_bot (mul br : A →ₗ[R] A →ₗ[R] A) : IsIdeal mul br (⊥ : Submodule R A) := by
  intro x hx y; rw [Submodule.mem_bot] at hx; subst hx; simp
lemma isAbelian_bot (mul br : A →ₗ[R] A →ₗ[R] A) : IsAbelian mul br (⊥ : Submodule R A) := by
  intro x hx y _; rw [Submodule.mem_bot] at hx; subst hx; simp

/-- The derived series of a dialgebra `(A, mul, br)`. -/
def derivedSeries (mul br : A →ₗ[R] A →ₗ[R] A) : ℕ → Submodule R A
  | 0 => ⊤
  | n + 1 => prodSubmodule mul (derivedSeries mul br n) (derivedSeries mul br n) ⊔
      prodSubmodule br (derivedSeries mul br n) (derivedSeries mul br n)
@[simp] lemma derivedSeries_zero (mul br : A →ₗ[R] A →ₗ[R] A) : derivedSeries mul br 0 = ⊤ := rfl
@[simp] lemma derivedSeries_succ (mul br : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    derivedSeries mul br (n + 1) =
      prodSubmodule mul (derivedSeries mul br n) (derivedSeries mul br n) ⊔
        prodSubmodule br (derivedSeries mul br n) (derivedSeries mul br n) := rfl
lemma derivedSeries_antitone (mul br : A →ₗ[R] A →ₗ[R] A) : Antitone (derivedSeries mul br) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => exact le_top
  | succ _ ih => exact sup_le_sup (prodSubmodule_mono ih ih) (prodSubmodule_mono ih ih)

/-- A dialgebra is solvable if its derived series reaches `⊥`. -/
def IsSolvable (mul br : A →ₗ[R] A →ₗ[R] A) : Prop := ∃ m, derivedSeries mul br m = ⊥

/-- The lower central series of a dialgebra `(A, mul, br)`. -/
def lowerCentralSeries (mul br : A →ₗ[R] A →ₗ[R] A) : ℕ → Submodule R A
  | 0 => ⊤
  | n + 1 => ⨆ i : Fin (n + 1),
      (prodSubmodule mul (lowerCentralSeries mul br i.1) (lowerCentralSeries mul br (n - i.1)) ⊔
        prodSubmodule br (lowerCentralSeries mul br i.1) (lowerCentralSeries mul br (n - i.1)))
termination_by n => n
@[simp] lemma lowerCentralSeries_zero (mul br : A →ₗ[R] A →ₗ[R] A) :
    lowerCentralSeries mul br 0 = ⊤ := by rw [lowerCentralSeries]
@[simp] lemma lowerCentralSeries_succ (mul br : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    lowerCentralSeries mul br (n + 1) = ⨆ i : Fin (n + 1),
      (prodSubmodule mul (lowerCentralSeries mul br i.1) (lowerCentralSeries mul br (n - i.1)) ⊔
        prodSubmodule br (lowerCentralSeries mul br i.1)
          (lowerCentralSeries mul br (n - i.1))) := by rw [lowerCentralSeries]
private lemma lowerCentralSeries_succ_le (mul br : A →ₗ[R] A →ₗ[R] A) :
    ∀ n : ℕ, lowerCentralSeries mul br (n + 1) ≤ lowerCentralSeries mul br n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [lowerCentralSeries_zero]; exact le_top
    | succ m =>
      rw [lowerCentralSeries_succ, lowerCentralSeries_succ]
      refine iSup_le fun i ↦ ?_
      let F : Fin (m + 1) → Submodule R A := fun j ↦
        prodSubmodule mul (lowerCentralSeries mul br j.1) (lowerCentralSeries mul br (m - j.1)) ⊔
          prodSubmodule br (lowerCentralSeries mul br j.1) (lowerCentralSeries mul br (m - j.1))
      by_cases hi : i.1 < m + 1
      · refine le_trans ?_ (le_iSup F ⟨i.1, hi⟩)
        have hle : lowerCentralSeries mul br (m + 1 - i.1) ≤
            lowerCentralSeries mul br (m - i.1) := by
          rw [Nat.succ_sub (Nat.lt_succ_iff.mp hi)]; exact ih (m - i.1) (by omega)
        exact sup_le_sup (prodSubmodule_mono le_rfl hle) (prodSubmodule_mono le_rfl hle)
      · refine le_trans ?_ (le_iSup F ⟨m, Nat.lt_succ_self m⟩)
        have hle : lowerCentralSeries mul br i.1 ≤ lowerCentralSeries mul br m := by
          rw [show i.1 = m + 1 by omega]; exact ih m (Nat.lt_succ_self m)
        simp only [F, show m + 1 - i.1 = 0 by omega, Nat.sub_self]
        exact sup_le_sup (prodSubmodule_mono hle le_rfl) (prodSubmodule_mono hle le_rfl)
lemma lowerCentralSeries_antitone (mul br : A →ₗ[R] A →ₗ[R] A) :
    Antitone (lowerCentralSeries mul br) :=
  antitone_nat_of_succ_le (lowerCentralSeries_succ_le mul br)
lemma mul_mem_lowerCentralSeries_succ {mul br : A →ₗ[R] A →ₗ[R] A} {k : ℕ} {x : A}
    (hx : x ∈ lowerCentralSeries mul br k) (y : A) :
    mul x y ∈ lowerCentralSeries mul br (k + 1) ∧ mul y x ∈ lowerCentralSeries mul br (k + 1) := by
  rw [lowerCentralSeries_succ]
  let F : Fin (k + 1) → Submodule R A := fun j ↦
    prodSubmodule mul (lowerCentralSeries mul br j.1) (lowerCentralSeries mul br (k - j.1)) ⊔
      prodSubmodule br (lowerCentralSeries mul br j.1) (lowerCentralSeries mul br (k - j.1))
  refine ⟨le_iSup F ⟨k, Nat.lt_succ_self k⟩ ?_, le_iSup F ⟨0, Nat.zero_lt_succ k⟩ ?_⟩
  · simp only [F, Nat.sub_self, lowerCentralSeries_zero]
    exact Submodule.mem_sup_left (mem_prodSubmodule_of_mem hx Submodule.mem_top)
  · simp only [F, Nat.sub_zero, lowerCentralSeries_zero]
    exact Submodule.mem_sup_left (mem_prodSubmodule_of_mem Submodule.mem_top hx)
lemma br_mem_lowerCentralSeries_succ {mul br : A →ₗ[R] A →ₗ[R] A} {k : ℕ} {x : A}
    (hx : x ∈ lowerCentralSeries mul br k) (y : A) :
    br x y ∈ lowerCentralSeries mul br (k + 1) ∧ br y x ∈ lowerCentralSeries mul br (k + 1) := by
  rw [lowerCentralSeries_succ]
  let F : Fin (k + 1) → Submodule R A := fun j ↦
    prodSubmodule mul (lowerCentralSeries mul br j.1) (lowerCentralSeries mul br (k - j.1)) ⊔
      prodSubmodule br (lowerCentralSeries mul br j.1) (lowerCentralSeries mul br (k - j.1))
  refine ⟨le_iSup F ⟨k, Nat.lt_succ_self k⟩ ?_, le_iSup F ⟨0, Nat.zero_lt_succ k⟩ ?_⟩
  · simp only [F, Nat.sub_self, lowerCentralSeries_zero]
    exact Submodule.mem_sup_right (mem_prodSubmodule_of_mem hx Submodule.mem_top)
  · simp only [F, Nat.sub_zero, lowerCentralSeries_zero]
    exact Submodule.mem_sup_right (mem_prodSubmodule_of_mem Submodule.mem_top hx)

/-- A dialgebra is nilpotent if its lower central series reaches `⊥`. -/
def IsNilpotent (mul br : A →ₗ[R] A →ₗ[R] A) : Prop := ∃ m, lowerCentralSeries mul br m = ⊥

/-- The normalizer of a submodule `S` in a dialgebra `(A, mul, br)`. -/
def normalizer (mul br : A →ₗ[R] A →ₗ[R] A) (S : Submodule R A) : Submodule R A where
  carrier := {x : A | ∀ a ∈ S, mul a x ∈ S ∧ mul x a ∈ S ∧ br a x ∈ S ∧ br x a ∈ S}
  add_mem' hx hy a ha := by
    obtain ⟨h1x, h2x, h3x, h4x⟩ := hx a ha; obtain ⟨h1y, h2y, h3y, h4y⟩ := hy a ha
    exact ⟨by rw [map_add]; exact S.add_mem h1x h1y,
      by rw [map_add, LinearMap.add_apply]; exact S.add_mem h2x h2y,
      by rw [map_add]; exact S.add_mem h3x h3y,
      by rw [map_add, LinearMap.add_apply]; exact S.add_mem h4x h4y⟩
  zero_mem' _ _ := by simp
  smul_mem' r _ hx a ha := by
    obtain ⟨h1x, h2x, h3x, h4x⟩ := hx a ha
    exact ⟨by rw [map_smul]; exact S.smul_mem r h1x,
      by rw [map_smul, LinearMap.smul_apply]; exact S.smul_mem r h2x,
      by rw [map_smul]; exact S.smul_mem r h3x,
      by rw [map_smul, LinearMap.smul_apply]; exact S.smul_mem r h4x⟩
@[simp] lemma mem_normalizer_iff {mul br : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A} {x : A} :
    x ∈ normalizer mul br S ↔ ∀ a ∈ S, mul a x ∈ S ∧ mul x a ∈ S ∧ br a x ∈ S ∧ br x a ∈ S :=
  Iff.rfl
lemma le_normalizer_of_isSubalgebra {mul br : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A}
    (hS : IsSubalgebra mul br S) : S ≤ normalizer mul br S :=
  fun x hx a ha ↦ ⟨(hS a ha x hx).1, (hS x hx a ha).1, (hS a ha x hx).2, (hS x hx a ha).2⟩

/-- A submodule `S` of a dialgebra is self-normalizing if `normalizer mul br S = S`. -/
def IsSelfNormalizing (mul br : A →ₗ[R] A →ₗ[R] A) (S : Submodule R A) : Prop :=
  normalizer mul br S = S

/-- Any proper subalgebra of a nilpotent dialgebra is strictly contained in its normalizer. -/
theorem lt_normalizer_of_isNilpotent {mul br : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A}
    (hnil : IsNilpotent mul br) (hS : IsSubalgebra mul br S) (hproper : S ≠ ⊤) :
    S < normalizer mul br S := by
  classical
  obtain ⟨m, hm⟩ := hnil
  have hex : ∃ n, lowerCentralSeries mul br n ≤ S := ⟨m, hm ▸ bot_le⟩
  have hn₀_le : lowerCentralSeries mul br (Nat.find hex) ≤ S := Nat.find_spec hex
  have hn₀_ne : Nat.find hex ≠ 0 := fun hz ↦ hproper (top_le_iff.mp (by simpa [hz] using hn₀_le))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_ne
  have hk_lt : k < Nat.find hex := by omega
  have hk_succ : lowerCentralSeries mul br (k + 1) ≤ S := by
    rwa [show k + 1 = Nat.find hex by omega]
  obtain ⟨x, hx_lcs, hx_not_S⟩ := IsConcreteLE.not_le_iff_exists.mp (Nat.find_min hex hk_lt)
  have hx_norm : x ∈ normalizer mul br S := fun a _ ↦
    ⟨hk_succ (mul_mem_lowerCentralSeries_succ hx_lcs a).2,
      hk_succ (mul_mem_lowerCentralSeries_succ hx_lcs a).1,
      hk_succ (br_mem_lowerCentralSeries_succ hx_lcs a).2,
      hk_succ (br_mem_lowerCentralSeries_succ hx_lcs a).1⟩
  exact lt_of_le_of_ne (le_normalizer_of_isSubalgebra hS) fun h ↦ hx_not_S (h ▸ hx_norm)

/-- Any proper subalgebra of a nilpotent dialgebra is not self-normalizing. -/
theorem normalizer_ne_self_of_isNilpotent {mul br : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A}
    (hnil : IsNilpotent mul br) (hS : IsSubalgebra mul br S) (hproper : S ≠ ⊤) :
    normalizer mul br S ≠ S :=
  ne_of_gt (lt_normalizer_of_isNilpotent hnil hS hproper)

end Dialgebra

namespace PoissonAlgebra

section NoTower

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]

/-- An `R`-bilinear map `B` on `P` is a Poisson bracket if it is alternating and satisfies both
the Jacobi identity and the Leibniz rule with respect to multiplication in `P`. -/
def IsPoissonBracket (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∀ x : P, B x x = 0) ∧ (∀ x y z : P, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
    (∀ x y z : P, B (x * y) z = B x z * y + x * B y z)
lemma isPoissonBracket_def (B : P →ₗ[R] P →ₗ[R] P) :
    IsPoissonBracket B ↔ (∀ x : P, B x x = 0) ∧
      (∀ x y z : P, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
      (∀ x y z : P, B (x * y) z = B x z * y + x * B y z) := Iff.rfl
@[simp, grind =] lemma isPoissonBracket_iff (B : P →ₗ[R] P →ₗ[R] P) :
    IsPoissonBracket B ↔ (∀ x : P, B x x = 0) ∧
      (∀ x y z : P, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
      (∀ x y z : P, B (x * y) z = B x z * y + x * B y z) := Iff.rfl
lemma IsPoissonBracket.apply_self {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) (x : P) :
    B x x = 0 := hB.1 x
lemma IsPoissonBracket.skew {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) (x y : P) :
    B x y = -B y x := by
  have h : B (x + y) (x + y) = 0 := hB.apply_self (x + y)
  simp only [map_add, LinearMap.add_apply, hB.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h
lemma IsPoissonBracket.jacobi {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) (x y z : P) :
    B x (B y z) + B y (B z x) + B z (B x y) = 0 := hB.2.1 x y z
lemma IsPoissonBracket.leibniz_left {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B)
    (x y z : P) : B (x * y) z = B x z * y + x * B y z := hB.2.2 x y z
lemma IsPoissonBracket.leibniz_right {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B)
    (x y z : P) : B x (y * z) = B x y * z + y * B x z := by
  rw [hB.skew x (y * z), hB.leibniz_left y z x, neg_add, ← neg_mul, ← mul_neg,
    ← hB.skew x y, ← hB.skew x z]
lemma IsPoissonBracket.leibniz_bracket {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B)
    (x y z : P) : B x (B y z) = B (B x y) z + B y (B x z) := by
  have hj := hB.jacobi x y z
  rw [hB.skew z (B x y), hB.skew z x, map_neg] at hj
  exact eq_of_sub_eq_zero (by
    calc B x (B y z) - (B (B x y) z + B y (B x z))
        = B x (B y z) + -B y (B x z) + -B (B x y) z := by abel
      _ = 0 := hj)
lemma isPoissonBracket_zero : IsPoissonBracket (0 : P →ₗ[R] P →ₗ[R] P) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- A Poisson algebra `(P, *, B)` is trivial if `*` or `B` is identically zero. -/
def IsTrivial (B : P →ₗ[R] P →ₗ[R] P) : Prop := (∀ x y : P, x * y = 0) ∨ B = 0
/-- A Poisson algebra `(P, *, B)` is non-trivial if both `*` and `B` are non-zero. -/
def IsNonTrivial (B : P →ₗ[R] P →ₗ[R] P) : Prop := (∃ x y : P, x * y ≠ 0) ∧ B ≠ 0
lemma isNonTrivial_iff_not_isTrivial (B : P →ₗ[R] P →ₗ[R] P) :
    IsNonTrivial B ↔ ¬ IsTrivial B := by unfold IsNonTrivial IsTrivial; push Not; rfl

/-- The Poisson bracket adjoint endomorphism `Q_x(y) = B x y`. -/
def QMap (B : P →ₗ[R] P →ₗ[R] P) (x : P) : Module.End R P := B x
lemma QMap_def (B : P →ₗ[R] P →ₗ[R] P) (x : P) : QMap B x = B x := rfl
@[simp] lemma QMap_apply (B : P →ₗ[R] P →ₗ[R] P) (x y : P) : QMap B x y = B x y := rfl

/-- Associative subalgebra predicate (`x * y ∈ S`). -/
def IsAssocSubalgebra (S : Submodule R P) : Prop := ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S
/-- Associative ideal predicate (`x * y ∈ I`). -/
def IsAssocIdeal (I : Submodule R P) : Prop := ∀ x ∈ I, ∀ y : P, x * y ∈ I
/-- Associatively abelian predicate (`x * y = 0`). -/
def IsAssocAbelian (S : Submodule R P) : Prop := ∀ x ∈ S, ∀ y ∈ S, x * y = 0
/-- Lie subalgebra predicate with respect to `B`. -/
def IsLieSubalgebra (B : P →ₗ[R] P →ₗ[R] P) (S : Submodule R P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, B x y ∈ S
/-- Lie ideal predicate with respect to `B`. -/
def IsLieIdeal (B : P →ₗ[R] P →ₗ[R] P) (I : Submodule R P) : Prop :=
  ∀ x ∈ I, ∀ y : P, B x y ∈ I ∧ B y x ∈ I
/-- Lie-abelian predicate with respect to `B`. -/
def IsLieAbelian (B : P →ₗ[R] P →ₗ[R] P) (S : Submodule R P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, B x y = 0
lemma isLieIdeal_iff_of_isPoissonBracket {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B)
    {I : Submodule R P} : IsLieIdeal B I ↔ ∀ x ∈ I, ∀ y : P, B x y ∈ I :=
  ⟨fun h x hx y ↦ (h x hx y).1, fun h x hx y ↦
    ⟨h x hx y, by rw [hB.skew y x]; exact I.neg_mem (h x hx y)⟩⟩
lemma isAssocSubalgebra_of_isAssocIdeal {I : Submodule R P} (hI : IsAssocIdeal I) :
    IsAssocSubalgebra I := fun x hx y _ ↦ hI x hx y
lemma isAssocSubalgebra_of_isAssocAbelian {S : Submodule R P} (hS : IsAssocAbelian S) :
    IsAssocSubalgebra S := fun x hx y hy ↦ by rw [hS x hx y hy]; exact S.zero_mem
lemma isLieSubalgebra_of_isLieIdeal {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P}
    (hI : IsLieIdeal B I) : IsLieSubalgebra B I := fun x hx y _ ↦ (hI x hx y).1
lemma isLieSubalgebra_of_isLieAbelian {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P}
    (hS : IsLieAbelian B S) : IsLieSubalgebra B S := fun x hx y hy ↦ by
  rw [hS x hx y hy]; exact S.zero_mem
lemma isAssocIdeal_bot : IsAssocIdeal (⊥ : Submodule R P) := by
  intro x hx y; rw [Submodule.mem_bot] at hx; subst hx; simp
lemma isAssocAbelian_bot : IsAssocAbelian (⊥ : Submodule R P) := by
  intro x hx y _; rw [Submodule.mem_bot] at hx; subst hx; simp
lemma isLieIdeal_bot (B : P →ₗ[R] P →ₗ[R] P) : IsLieIdeal B (⊥ : Submodule R P) := by
  intro x hx y; rw [Submodule.mem_bot] at hx; subst hx; simp
lemma isLieAbelian_bot (B : P →ₗ[R] P →ₗ[R] P) : IsLieAbelian B (⊥ : Submodule R P) := by
  intro x hx y _; rw [Submodule.mem_bot] at hx; subst hx; simp

/-- The Lie center of `(P, B)`, consisting of all `x ∈ P` with `B x y = 0` for all `y ∈ P`. -/
def lieCenter (B : P →ₗ[R] P →ₗ[R] P) : Submodule R P where
  carrier := {x : P | ∀ y : P, B x y = 0}
  add_mem' h₁ h₂ y := by rw [map_add, LinearMap.add_apply, h₁ y, h₂ y, add_zero]
  zero_mem' _ := by simp
  smul_mem' r _ hx y := by rw [map_smul, LinearMap.smul_apply, hx y, smul_zero]
@[simp] lemma mem_lieCenter_iff {B : P →ₗ[R] P →ₗ[R] P} {x : P} :
    x ∈ lieCenter B ↔ ∀ y : P, B x y = 0 := Iff.rfl

end NoTower

section WithTower

/-- The commutative associative multiplication on `P` packaged as an `R`-bilinear map. -/
def mulBil (R P : Type*) [CommRing R] [NonUnitalCommRing P] [Module R P]
    [IsScalarTower R P P] : P →ₗ[R] P →ₗ[R] P where
  toFun x :=
    { toFun := fun y ↦ x * y
      map_add' := mul_add x
      map_smul' := fun r y ↦ by rw [mul_comm, smul_mul_assoc, mul_comm]; rfl }
  map_add' x y := by ext z; exact add_mul x y z
  map_smul' r x := by ext z; exact smul_mul_assoc r x z

/-- The associative multiplication endomorphism `P_x(y) = x * y`. -/
def PMap (R : Type*) [CommRing R] {P : Type*} [NonUnitalCommRing P] [Module R P]
    [IsScalarTower R P P] (x : P) : Module.End R P := mulBil R P x

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P] [IsScalarTower R P P]
lemma mulBil_def (x y : P) : mulBil R P x y = x * y := rfl
@[simp, grind =] lemma mulBil_apply (x y : P) : mulBil R P x y = x * y := rfl
lemma PMap_def (x : P) : PMap R x = mulBil R P x := rfl
@[simp] lemma PMap_apply (x y : P) : PMap R x y = x * y := rfl

/-- Poisson subalgebra predicate (`*` and `B` closed). -/
def IsSubalgebra (B : P →ₗ[R] P →ₗ[R] P) (S : Submodule R P) : Prop :=
  Dialgebra.IsSubalgebra (mulBil R P) B S
/-- Poisson ideal predicate (`*` and `B` absorbing). -/
def IsIdeal (B : P →ₗ[R] P →ₗ[R] P) (I : Submodule R P) : Prop :=
  Dialgebra.IsIdeal (mulBil R P) B I
/-- Poisson-abelian predicate (`*` and `B` vanish). -/
def IsAbelian (B : P →ₗ[R] P →ₗ[R] P) (S : Submodule R P) : Prop :=
  Dialgebra.IsAbelian (mulBil R P) B S
lemma isSubalgebra_iff {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P} :
    IsSubalgebra B S ↔ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S ∧ B x y ∈ S := Iff.rfl
lemma isIdeal_iff {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P} :
    IsIdeal B I ↔ ∀ x ∈ I, ∀ y : P, x * y ∈ I ∧ y * x ∈ I ∧ B x y ∈ I ∧ B y x ∈ I := Iff.rfl
lemma isAbelian_iff {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P} :
    IsAbelian B S ↔ ∀ x ∈ S, ∀ y ∈ S, x * y = 0 ∧ B x y = 0 := Iff.rfl
lemma isIdeal_iff_of_isPoissonBracket {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B)
    {I : Submodule R P} : IsIdeal B I ↔ ∀ x ∈ I, ∀ y : P, x * y ∈ I ∧ B x y ∈ I := by
  rw [isIdeal_iff]
  refine ⟨fun h x hx y ↦ ⟨(h x hx y).1, (h x hx y).2.2.1⟩, fun h x hx y ↦ ?_⟩
  obtain ⟨hm, hb⟩ := h x hx y
  exact ⟨hm, by rwa [mul_comm], hb, by rw [hB.skew y x]; exact I.neg_mem hb⟩
lemma IsIdeal.isSubalgebra {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P} (hI : IsIdeal B I) :
    IsSubalgebra B I := Dialgebra.isSubalgebra_of_isIdeal hI
lemma IsAbelian.isSubalgebra {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P} (hS : IsAbelian B S) :
    IsSubalgebra B S := Dialgebra.isSubalgebra_of_isAbelian hS
lemma IsIdeal.isAssocIdeal {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P} (hI : IsIdeal B I) :
    IsAssocIdeal I := fun x hx y ↦ (hI x hx y).1
lemma IsIdeal.isLieIdeal {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P} (hI : IsIdeal B I) :
    IsLieIdeal B I := fun x hx y ↦ ⟨(hI x hx y).2.2.1, (hI x hx y).2.2.2⟩
lemma IsSubalgebra.isAssocSubalgebra {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P}
    (hS : IsSubalgebra B S) : IsAssocSubalgebra S := fun x hx y hy ↦ (hS x hx y hy).1
lemma IsSubalgebra.isLieSubalgebra {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P}
    (hS : IsSubalgebra B S) : IsLieSubalgebra B S := fun x hx y hy ↦ (hS x hx y hy).2
lemma IsAbelian.isAssocAbelian {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P} (hS : IsAbelian B S) :
    IsAssocAbelian S := fun x hx y hy ↦ (hS x hx y hy).1
lemma IsAbelian.isLieAbelian {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P} (hS : IsAbelian B S) :
    IsLieAbelian B S := fun x hx y hy ↦ (hS x hx y hy).2
lemma isIdeal_bot (B : P →ₗ[R] P →ₗ[R] P) : IsIdeal B (⊥ : Submodule R P) :=
  Dialgebra.isIdeal_bot (mulBil R P) B
lemma isAbelian_bot (B : P →ₗ[R] P →ₗ[R] P) : IsAbelian B (⊥ : Submodule R P) :=
  Dialgebra.isAbelian_bot (mulBil R P) B

/-- A maximal subalgebra of `(P, *, B)` is a proper subalgebra maximal among proper subalgebras. -/
def IsMaximalSubalgebra (B : P →ₗ[R] P →ₗ[R] P) (A : Submodule R P) : Prop :=
  IsSubalgebra B A ∧ A ≠ ⊤ ∧ ∀ S : Submodule R P, IsSubalgebra B S → A ≤ S → S = A ∨ S = ⊤

/-- The normalizer of a submodule `S` in a Poisson algebra `(P, *, B)`. -/
def normalizer (B : P →ₗ[R] P →ₗ[R] P) (S : Submodule R P) : Submodule R P :=
  Dialgebra.normalizer (mulBil R P) B S
lemma normalizer_def (B : P →ₗ[R] P →ₗ[R] P) (S : Submodule R P) :
    normalizer B S = Dialgebra.normalizer (mulBil R P) B S := rfl
lemma mem_normalizer_iff {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P} {x : P} :
    x ∈ normalizer B S ↔ ∀ a ∈ S, a * x ∈ S ∧ x * a ∈ S ∧ B a x ∈ S ∧ B x a ∈ S := Iff.rfl
lemma mem_normalizer_iff_of_isPoissonBracket {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B)
    {S : Submodule R P} {x : P} : x ∈ normalizer B S ↔ ∀ a ∈ S, x * a ∈ S ∧ B x a ∈ S := by
  rw [mem_normalizer_iff]
  refine ⟨fun h a ha ↦ ⟨(h a ha).2.1, (h a ha).2.2.2⟩, fun h a ha ↦ ?_⟩
  obtain ⟨hm, hb⟩ := h a ha
  exact ⟨by rwa [mul_comm], hm, by rw [hB.skew a x]; exact S.neg_mem hb, hb⟩

/-- The Poisson annihilator of `(P, *, B)`. -/
def annihilator (B : P →ₗ[R] P →ₗ[R] P) : Submodule R P where
  carrier := {x : P | ∀ y : P, x * y = 0 ∧ B x y = 0}
  add_mem' h₁ h₂ y := by
    obtain ⟨m₁, b₁⟩ := h₁ y; obtain ⟨m₂, b₂⟩ := h₂ y
    exact ⟨by rw [add_mul, m₁, m₂, add_zero],
      by rw [map_add, LinearMap.add_apply, b₁, b₂, add_zero]⟩
  zero_mem' _ := by simp
  smul_mem' r _ hx y := by
    obtain ⟨mx, bx⟩ := hx y
    exact ⟨by rw [smul_mul_assoc, mx, smul_zero],
      by rw [map_smul, LinearMap.smul_apply, bx, smul_zero]⟩
@[simp] lemma mem_annihilator_iff {B : P →ₗ[R] P →ₗ[R] P} {x : P} :
    x ∈ annihilator B ↔ ∀ y : P, x * y = 0 ∧ B x y = 0 := Iff.rfl
lemma isIdeal_annihilator {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) :
    IsIdeal B (annihilator B) := by
  rw [isIdeal_iff_of_isPoissonBracket hB]; intro x hx y
  obtain ⟨hm, hb⟩ := (mem_annihilator_iff.mp hx) y
  rw [hm, hb]; exact ⟨(annihilator B).zero_mem, (annihilator B).zero_mem⟩
lemma isAbelian_annihilator (B : P →ₗ[R] P →ₗ[R] P) : IsAbelian B (annihilator B) :=
  fun _ hx y _ ↦ hx y
lemma annihilator_le_lieCenter (B : P →ₗ[R] P →ₗ[R] P) : annihilator B ≤ lieCenter B :=
  fun _ hx y ↦ (hx y).2

/-- The derived series of a Poisson algebra `(P, *, B)`. -/
def derivedSeries (B : P →ₗ[R] P →ₗ[R] P) : ℕ → Submodule R P :=
  Dialgebra.derivedSeries (mulBil R P) B
lemma derivedSeries_def (B : P →ₗ[R] P →ₗ[R] P) :
    derivedSeries B = Dialgebra.derivedSeries (mulBil R P) B := rfl
@[simp] lemma derivedSeries_zero (B : P →ₗ[R] P →ₗ[R] P) : derivedSeries B 0 = ⊤ := rfl
@[simp] lemma derivedSeries_succ (B : P →ₗ[R] P →ₗ[R] P) (n : ℕ) :
    derivedSeries B (n + 1) =
      Dialgebra.prodSubmodule (mulBil R P) (derivedSeries B n) (derivedSeries B n) ⊔
        Dialgebra.prodSubmodule B (derivedSeries B n) (derivedSeries B n) := rfl

/-- A Poisson algebra `(P, *, B)` is solvable if its derived series reaches `⊥`. -/
def IsSolvable (B : P →ₗ[R] P →ₗ[R] P) : Prop := Dialgebra.IsSolvable (mulBil R P) B

/-- The lower central series of a Poisson algebra `(P, *, B)`. -/
def lowerCentralSeries (B : P →ₗ[R] P →ₗ[R] P) : ℕ → Submodule R P :=
  Dialgebra.lowerCentralSeries (mulBil R P) B
lemma lowerCentralSeries_def (B : P →ₗ[R] P →ₗ[R] P) :
    lowerCentralSeries B = Dialgebra.lowerCentralSeries (mulBil R P) B := rfl
@[simp] lemma lowerCentralSeries_zero (B : P →ₗ[R] P →ₗ[R] P) : lowerCentralSeries B 0 = ⊤ := by
  rw [lowerCentralSeries_def, Dialgebra.lowerCentralSeries_zero]

/-- A Poisson algebra `(P, *, B)` is nilpotent if its lower central series reaches `⊥`. -/
def IsNilpotent (B : P →ₗ[R] P →ₗ[R] P) : Prop := Dialgebra.IsNilpotent (mulBil R P) B
private def lcsStep (B : P →ₗ[R] P →ₗ[R] P) : ℕ → Submodule R P
  | 0 => ⊤
  | n + 1 => Dialgebra.prodSubmodule (mulBil R P) (lcsStep B n) ⊤ ⊔
      Dialgebra.prodSubmodule B (lcsStep B n) ⊤
private lemma prod_lcsStep_le {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) :
    ∀ k i : ℕ,
      Dialgebra.prodSubmodule (mulBil R P) (lcsStep B i) (lcsStep B k) ≤ lcsStep B (i + k + 1) ∧
        Dialgebra.prodSubmodule B (lcsStep B i) (lcsStep B k) ≤ lcsStep B (i + k + 1) := by
  intro k; induction k with
  | zero => intro i; exact ⟨le_sup_left, le_sup_right⟩
  | succ k ih =>
    intro i
    have hidx : i + (k + 1) + 1 = (i + 1) + k + 1 := by omega
    have hstep : i + (k + 1) + 1 = (i + k + 1) + 1 := by omega
    refine ⟨Dialgebra.prodSubmodule_sup_right_le _
        (Dialgebra.prodSubmodule_prod_le _ _ fun x hx u hu v _ ↦ ?_)
        (Dialgebra.prodSubmodule_prod_le _ _ fun x hx u hu v _ ↦ ?_),
      Dialgebra.prodSubmodule_sup_right_le _
        (Dialgebra.prodSubmodule_prod_le _ _ fun x hx u hu v _ ↦ ?_)
        (Dialgebra.prodSubmodule_prod_le _ _ fun x hx u hu v _ ↦ ?_)⟩
    · rw [mulBil_apply, mulBil_apply, ← mul_assoc, hstep]
      exact Submodule.mem_sup_left (Dialgebra.mem_prodSubmodule_of_mem (f := mulBil R P)
        ((ih i).1 (Dialgebra.mem_prodSubmodule_of_mem hx hu)) Submodule.mem_top)
    · rw [mulBil_apply, eq_sub_of_add_eq' (hB.leibniz_left x u v).symm]
      refine Submodule.sub_mem _ ?_ ?_
      · rw [hstep]; exact Submodule.mem_sup_right (Dialgebra.mem_prodSubmodule_of_mem (f := B)
          ((ih i).1 (Dialgebra.mem_prodSubmodule_of_mem hx hu)) Submodule.mem_top)
      · rw [hidx]; exact (ih (i + 1)).1 (Dialgebra.mem_prodSubmodule_of_mem (f := mulBil R P)
          (Submodule.mem_sup_right (Dialgebra.mem_prodSubmodule_of_mem hx Submodule.mem_top)) hu)
    · rw [mulBil_apply, hB.leibniz_right x u v]
      refine Submodule.add_mem _ ?_ ?_
      · rw [hstep]; exact Submodule.mem_sup_left (Dialgebra.mem_prodSubmodule_of_mem
          (f := mulBil R P) ((ih i).2 (Dialgebra.mem_prodSubmodule_of_mem hx hu)) Submodule.mem_top)
      · rw [mul_comm u (B x v), hidx]
        exact (ih (i + 1)).1 (Dialgebra.mem_prodSubmodule_of_mem (f := mulBil R P)
          (Submodule.mem_sup_right (Dialgebra.mem_prodSubmodule_of_mem hx Submodule.mem_top)) hu)
    · rw [hB.leibniz_bracket x u v]
      refine Submodule.add_mem _ ?_ ?_
      · rw [hstep]; exact Submodule.mem_sup_right (Dialgebra.mem_prodSubmodule_of_mem (f := B)
          ((ih i).2 (Dialgebra.mem_prodSubmodule_of_mem hx hu)) Submodule.mem_top)
      · rw [hB.skew u (B x v), hidx]
        exact Submodule.neg_mem _ ((ih (i + 1)).2 (Dialgebra.mem_prodSubmodule_of_mem (f := B)
          (Submodule.mem_sup_right (Dialgebra.mem_prodSubmodule_of_mem hx Submodule.mem_top)) hu))
private lemma lowerCentralSeries_eq_lcsStep {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) :
    ∀ n : ℕ, lowerCentralSeries B n = lcsStep B n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact lowerCentralSeries_zero B
    | succ m =>
      apply le_antisymm
      · rw [lowerCentralSeries_def, Dialgebra.lowerCentralSeries_succ]; refine iSup_le fun i ↦ ?_
        change Dialgebra.prodSubmodule (mulBil R P) (lowerCentralSeries B i.1)
            (lowerCentralSeries B (m - i.1)) ⊔
          Dialgebra.prodSubmodule B (lowerCentralSeries B i.1)
            (lowerCentralSeries B (m - i.1)) ≤ lcsStep B (m + 1)
        rw [ih i.1 i.2, ih (m - i.1) (by omega)]
        have h := prod_lcsStep_le hB (m - i.1) i.1
        exact congrArg (lcsStep B) (by omega : i.1 + (m - i.1) + 1 = m + 1) ▸ sup_le h.1 h.2
      · change Dialgebra.prodSubmodule (mulBil R P) (lcsStep B m) ⊤ ⊔
            Dialgebra.prodSubmodule B (lcsStep B m) ⊤ ≤ lowerCentralSeries B (m + 1)
        rw [← ih m (Nat.lt_succ_self m), lowerCentralSeries_def, Dialgebra.lowerCentralSeries_succ]
        let F : Fin (m + 1) → Submodule R P := fun j ↦
          Dialgebra.prodSubmodule (mulBil R P) (Dialgebra.lowerCentralSeries (mulBil R P) B j.1)
            (Dialgebra.lowerCentralSeries (mulBil R P) B (m - j.1)) ⊔
          Dialgebra.prodSubmodule B (Dialgebra.lowerCentralSeries (mulBil R P) B j.1)
            (Dialgebra.lowerCentralSeries (mulBil R P) B (m - j.1))
        refine le_trans ?_ (le_iSup F ⟨m, Nat.lt_succ_self m⟩)
        simp only [F, Nat.sub_self, Dialgebra.lowerCentralSeries_zero, le_rfl]

/-- In a Poisson algebra, the lower central series satisfies `L (n + 1) = L n * ⊤ ⊔ B(L n, ⊤)`. -/
theorem lowerCentralSeries_succ_eq {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) (n : ℕ) :
    lowerCentralSeries B (n + 1) =
      Dialgebra.prodSubmodule (mulBil R P) (lowerCentralSeries B n) ⊤ ⊔
        Dialgebra.prodSubmodule B (lowerCentralSeries B n) ⊤ := by
  rw [lowerCentralSeries_eq_lcsStep hB (n + 1), lowerCentralSeries_eq_lcsStep hB n]; rfl

/-- Every subalgebra of a Poisson algebra is contained in its normalizer. -/
theorem le_normalizer {B : P →ₗ[R] P →ₗ[R] P} {A : Submodule R P} (hA : IsSubalgebra B A) :
    A ≤ normalizer B A := Dialgebra.le_normalizer_of_isSubalgebra hA

/-- The normalizer of a subalgebra of a Poisson algebra is itself a Poisson subalgebra. -/
theorem isSubalgebra_normalizer {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B)
    {A : Submodule R P} : IsSubalgebra B (normalizer B A) := by
  rw [isSubalgebra_iff]; intro x hx y hy
  rw [mem_normalizer_iff_of_isPoissonBracket hB] at hx hy
  refine ⟨(mem_normalizer_iff_of_isPoissonBracket hB).mpr fun a ha ↦ ?_,
    (mem_normalizer_iff_of_isPoissonBracket hB).mpr fun a ha ↦ ?_⟩
  · refine ⟨by rw [mul_assoc]; exact (hx (y * a) (hy a ha).1).1, ?_⟩
    rw [hB.leibniz_left x y a]
    exact A.add_mem (by rw [mul_comm (B x a) y]; exact (hy (B x a) (hx a ha).2).1)
      (hx (B y a) (hy a ha).2).1
  · refine ⟨?_, ?_⟩
    · rw [eq_sub_of_add_eq (hB.leibniz_left x a y).symm]
      refine A.sub_mem ?_ ?_
      · rw [hB.skew (x * a) y]; exact A.neg_mem (hy (x * a) (hx a ha).1).2
      · rw [hB.skew a y, mul_neg]; exact A.neg_mem (hx (B y a) (hy a ha).2).1
    · rw [eq_sub_of_add_eq (hB.leibniz_bracket x y a).symm]
      exact A.sub_mem (hx (B y a) (hy a ha).2).2 (hy (B x a) (hx a ha).2).2

/-- A submodule of a Poisson algebra is a Poisson ideal if and only if its normalizer is `⊤`. -/
theorem normalizer_eq_top_iff_isIdeal {B : P →ₗ[R] P →ₗ[R] P} {A : Submodule R P} :
    normalizer B A = ⊤ ↔ IsIdeal B A := by
  rw [Submodule.eq_top_iff']; exact ⟨fun h x hx y ↦ h y x hx, fun h y x hx ↦ h x hx y⟩

/-- A maximal subalgebra of a Poisson algebra is either an ideal or self-normalizing. -/
theorem isIdeal_or_normalizer_eq_self_of_isMaximalSubalgebra {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsPoissonBracket B) {A : Submodule R P} (hmax : IsMaximalSubalgebra B A) :
    IsIdeal B A ∨ normalizer B A = A := by
  rcases hmax.2.2 (normalizer B A) (isSubalgebra_normalizer hB) (le_normalizer hmax.1) with h | h
  · exact Or.inr h
  · exact Or.inl (normalizer_eq_top_iff_isIdeal.mp h)

/-- Every maximal subalgebra of a nilpotent Poisson algebra has normalizer `⊤`. -/
theorem normalizer_eq_top_of_isNilpotent_of_isMaximalSubalgebra {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsPoissonBracket B) (hnil : IsNilpotent B) {A : Submodule R P}
    (hmax : IsMaximalSubalgebra B A) : normalizer B A = ⊤ := by
  rcases isIdeal_or_normalizer_eq_self_of_isMaximalSubalgebra hB hmax with hI | hself
  · exact normalizer_eq_top_iff_isIdeal.mpr hI
  · exact absurd hself (Dialgebra.normalizer_ne_self_of_isNilpotent hnil hmax.1 hmax.2.1)

end WithTower

/-- Diamond-free wrapper equipping a module `P` and alternating Jacobi bracket `B` with Mathlib's
canonical `LieRing` and `LieAlgebra` instances. -/
@[ext]
structure LiePart {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (B : P →ₗ[R] P →ₗ[R] P) (hself : ∀ x : P, B x x = 0)
    (hjac : ∀ x y z : P, B x (B y z) + B y (B z x) + B z (B x y) = 0) where
  /-- The underlying element of `P`. -/
  val : P

namespace LiePart

section Instances

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
variable {B : P →ₗ[R] P →ₗ[R] P} {hself : ∀ x : P, B x x = 0}
variable {hjac : ∀ x y z : P, B x (B y z) + B y (B z x) + B z (B x y) = 0}
instance : Zero (LiePart B hself hjac) := ⟨⟨0⟩⟩
instance : Add (LiePart B hself hjac) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (LiePart B hself hjac) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (LiePart B hself hjac) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (LiePart B hself hjac) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (LiePart B hself hjac) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul R (LiePart B hself hjac) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance : Bracket (LiePart B hself hjac) (LiePart B hself hjac) := ⟨fun x y ↦ ⟨B x.val y.val⟩⟩
@[simp] lemma zero_val : (0 : LiePart B hself hjac).val = 0 := rfl
@[simp] lemma add_val (x y : LiePart B hself hjac) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : LiePart B hself hjac) : (-x).val = -x.val := rfl
@[simp] lemma sub_val (x y : LiePart B hself hjac) : (x - y).val = x.val - y.val := rfl
@[simp] lemma smul_val (r : R) (x : LiePart B hself hjac) : (r • x).val = r • x.val := rfl
@[simp] lemma bracket_val (x y : LiePart B hself hjac) : ⁅x, y⁆.val = B x.val y.val := rfl
/-- Additive group structure on `LiePart` inherited from `P`. -/
instance : AddCommGroup (LiePart B hself hjac) :=
  Function.Injective.addCommGroup LiePart.val (fun _ _ ↦ LiePart.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `R`-module structure on `LiePart` inherited from `P`. -/
instance : Module R (LiePart B hself hjac) :=
  Function.Injective.module R { toFun := LiePart.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ LiePart.ext) (fun _ _ ↦ rfl)
private lemma skew_aux (hself : ∀ x : P, B x x = 0) (x y : P) : B x y = -B y x := by
  have h := hself (x + y)
  simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h
/-- `LieRing` structure on `LiePart` given by the bracket `B`. -/
instance : LieRing (LiePart B hself hjac) where
  add_lie _ _ _ := LiePart.ext (by simp)
  lie_add x y z := LiePart.ext (map_add (B x.val) y.val z.val)
  lie_self x := LiePart.ext (hself x.val)
  leibniz_lie x y z := LiePart.ext <| by
    change B x.val (B y.val z.val) = B (B x.val y.val) z.val + B y.val (B x.val z.val)
    have hj := hjac x.val y.val z.val
    rw [skew_aux hself z.val (B x.val y.val), skew_aux hself z.val x.val, map_neg] at hj
    exact eq_of_sub_eq_zero (by
      calc B x.val (B y.val z.val) - (B (B x.val y.val) z.val + B y.val (B x.val z.val))
          = B x.val (B y.val z.val) + -B y.val (B x.val z.val) + -B (B x.val y.val) z.val := by
            abel
        _ = 0 := hj)
/-- `LieAlgebra` structure on `LiePart` over `R`. -/
instance : LieAlgebra R (LiePart B hself hjac) where
  lie_smul r x y := LiePart.ext (map_smul (B x.val) r y.val)

/-- The canonical `R`-linear equivalence between `LiePart B hself hjac` and `P`. -/
def toLinearEquiv : LiePart B hself hjac ≃ₗ[R] P where
  toFun := LiePart.val; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := LiePart.mk; left_inv _ := rfl; right_inv _ := rfl
@[simp] lemma toLinearEquiv_apply (x : LiePart B hself hjac) : toLinearEquiv x = x.val := rfl
@[simp] lemma toLinearEquiv_symm_apply (x : P) :
    (toLinearEquiv (B := B) (hself := hself) (hjac := hjac)).symm x = ⟨x⟩ := rfl
end Instances
section Field
variable {F P : Type*} [Field F] [AddCommGroup P] [Module F P]
variable {B : P →ₗ[F] P →ₗ[F] P} {hself : ∀ x : P, B x x = 0}
variable {hjac : ∀ x y z : P, B x (B y z) + B y (B z x) + B z (B x y) = 0}

/-- Transfer `FiniteDimensional` from `P` to `LiePart B hself hjac`. -/
instance instFiniteDimensional [FiniteDimensional F P] :
    FiniteDimensional F (LiePart B hself hjac) :=
  (toLinearEquiv (B := B) (hself := hself) (hjac := hjac)).symm.finiteDimensional
@[simp] lemma finrank_liePart :
    Module.finrank F (LiePart B hself hjac) = Module.finrank F P :=
  (toLinearEquiv (B := B) (hself := hself) (hjac := hjac)).finrank_eq

end Field

end LiePart

section LiePartBridge

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]

/-- The canonical Lie algebra associated to a Poisson bracket `hB : IsPoissonBracket B`. -/
abbrev IsPoissonBracket.LieAlg {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) : Type _ :=
  LiePart B hB.apply_self hB.jacobi

variable {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B)

/-- Equivalence between `LieSubalgebra R hB.LieAlg` and submodules satisfying `IsLieSubalgebra B`.
-/
def lieSubalgebraEquiv :
    LieSubalgebra R hB.LieAlg ≃ {S : Submodule R P // IsLieSubalgebra B S} where
  toFun L := ⟨L.toSubmodule.map LiePart.toLinearEquiv.toLinearMap, fun x hx y hy ↦ by
    rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨y', hy', rfl⟩
    exact ⟨⁅x', y'⁆, L.lie_mem hx' hy', rfl⟩⟩
  invFun S :=
    { toSubmodule := S.1.comap LiePart.toLinearEquiv.toLinearMap
      lie_mem' := fun hx hy ↦ S.2 _ hx _ hy }
  left_inv L := by
    ext x; change x.val ∈ L.toSubmodule.map LiePart.toLinearEquiv.toLinearMap ↔ x ∈ L; simp
  right_inv S := Subtype.ext <| Submodule.ext fun x ↦ by simp

/-- Equivalence between `LieIdeal R hB.LieAlg` and submodules satisfying `IsLieIdeal B`. -/
def lieIdealEquiv :
    LieIdeal R hB.LieAlg ≃ {I : Submodule R P // IsLieIdeal B I} where
  toFun I := ⟨I.toSubmodule.map LiePart.toLinearEquiv.toLinearMap,
    (isLieIdeal_iff_of_isPoissonBracket hB).mpr fun x hx y ↦ by
      rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
      exact ⟨⁅x', ⟨y⟩⁆, lie_mem_left R hB.LieAlg I x' ⟨y⟩ hx', rfl⟩⟩
  invFun I :=
    { toSubmodule := I.1.comap LiePart.toLinearEquiv.toLinearMap
      lie_mem := fun hy ↦ (I.2 _ hy _).2 }
  left_inv I := by
    ext x; change x.val ∈ I.toSubmodule.map LiePart.toLinearEquiv.toLinearMap ↔ x ∈ I; simp
  right_inv I := Subtype.ext <| Submodule.ext fun x ↦ by simp
lemma isLieAbelian_lieSubalgebra_iff (L : LieSubalgebra R hB.LieAlg) :
    _root_.IsLieAbelian L ↔ IsLieAbelian B (lieSubalgebraEquiv hB L).1 := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h ↦ ⟨fun x y ↦ Subtype.ext <| LiePart.ext <|
    h x.1.val (Submodule.mem_map_of_mem (f := LiePart.toLinearEquiv.toLinearMap) x.2)
      y.1.val (Submodule.mem_map_of_mem (f := LiePart.toLinearEquiv.toLinearMap) y.2)⟩⟩
  change x ∈ L.toSubmodule.map LiePart.toLinearEquiv.toLinearMap at hx
  change y ∈ L.toSubmodule.map LiePart.toLinearEquiv.toLinearMap at hy
  rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
  rcases Submodule.mem_map.mp hy with ⟨y', hy', rfl⟩
  exact congrArg (fun z : L ↦ z.1.val) (h.trivial ⟨x', hx'⟩ ⟨y', hy'⟩)
lemma isLieAbelian_lieIdeal_iff (I : LieIdeal R hB.LieAlg) :
    _root_.IsLieAbelian I ↔ IsLieAbelian B (lieIdealEquiv hB I).1 := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h ↦ ⟨fun x y ↦ Subtype.ext <| LiePart.ext <|
    h x.1.val (Submodule.mem_map_of_mem (f := LiePart.toLinearEquiv.toLinearMap) x.2)
      y.1.val (Submodule.mem_map_of_mem (f := LiePart.toLinearEquiv.toLinearMap) y.2)⟩⟩
  change x ∈ I.toSubmodule.map LiePart.toLinearEquiv.toLinearMap at hx
  change y ∈ I.toSubmodule.map LiePart.toLinearEquiv.toLinearMap at hy
  rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
  rcases Submodule.mem_map.mp hy with ⟨y', hy', rfl⟩
  exact congrArg (fun z : I ↦ z.1.val) (h.trivial ⟨x', hx'⟩ ⟨y', hy'⟩)
lemma lieCenter_eq_map_center :
    lieCenter B = (LieAlgebra.center R hB.LieAlg).toSubmodule.map
      LiePart.toLinearEquiv.toLinearMap := by
  ext x
  simp only [mem_lieCenter_iff, Submodule.mem_map, LieSubmodule.mem_toSubmodule,
    LieModule.mem_maxTrivSubmodule]
  refine ⟨fun hx ↦ ⟨⟨x⟩, fun y ↦ LiePart.ext ?_, rfl⟩, fun ⟨x', hx', hval⟩ y ↦ ?_⟩
  · rw [LiePart.bracket_val, LiePart.zero_val, hB.skew y.val x, hx y.val, neg_zero]
  · subst hval
    have h0 := congrArg LiePart.val (hx' ⟨y⟩)
    rw [LiePart.bracket_val, LiePart.zero_val, hB.skew y x'.val, neg_eq_zero] at h0; exact h0
lemma QMap_eq_conj_ad (x : P) :
    QMap B x = (LiePart.toLinearEquiv (B := B) (hself := hB.apply_self)
      (hjac := hB.jacobi)).conj (LieAlgebra.ad R hB.LieAlg ⟨x⟩) := by
  ext y; simp [LieAlgebra.ad_apply]

variable [IsScalarTower R P P]
lemma map_lieDerivedSeries_le_derivedSeries (k : ℕ) :
    (LieAlgebra.derivedSeries R hB.LieAlg k).toSubmodule.map
        LiePart.toLinearEquiv.toLinearMap ≤ derivedSeries B k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact Submodule.mem_sup_right (Dialgebra.mem_prodSubmodule_of_mem (f := B)
      (ih (Submodule.mem_map_of_mem hx)) (ih (Submodule.mem_map_of_mem hy)))

/-- If a Poisson algebra is solvable, then its underlying Lie algebra is solvable. -/
theorem lieIsSolvable_of_isSolvable (hsol : IsSolvable B) : LieAlgebra.IsSolvable hB.LieAlg := by
  obtain ⟨m, hm⟩ := hsol; rw [LieAlgebra.isSolvable_iff R]; refine ⟨m, ?_⟩
  have hle := map_lieDerivedSeries_le_derivedSeries hB m
  rw [derivedSeries_def, hm, le_bot_iff] at hle
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, eq_bot_iff]
  intro x hx
  have hmem : x.val ∈ (⊥ : Submodule R P) := hle ▸ Submodule.mem_map_of_mem
    (f := LiePart.toLinearEquiv.toLinearMap) hx
  exact LiePart.ext ((Submodule.mem_bot R).mp hmem)
lemma map_lieLowerCentralSeries_le_lowerCentralSeries (k : ℕ) :
    (LieModule.lowerCentralSeries R hB.LieAlg hB.LieAlg k).toSubmodule.map
        LiePart.toLinearEquiv.toLinearMap ≤ lowerCentralSeries B k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, _, y, hy, rfl⟩, rfl⟩
    rw [lowerCentralSeries_succ_eq hB]; refine Submodule.mem_sup_right ?_
    change B x.val y.val ∈ Dialgebra.prodSubmodule B (lowerCentralSeries B k) ⊤
    rw [hB.skew x.val y.val]
    exact Submodule.neg_mem _ (Dialgebra.mem_prodSubmodule_of_mem (f := B)
      (ih (Submodule.mem_map_of_mem hy)) Submodule.mem_top)

/-- If a Poisson algebra is nilpotent, then its underlying Lie algebra is nilpotent. -/
theorem lieIsNilpotent_of_isNilpotent (hnil : IsNilpotent B) : LieRing.IsNilpotent hB.LieAlg := by
  obtain ⟨m, hm⟩ := hnil
  rw [show LieRing.IsNilpotent hB.LieAlg ↔ _ from LieModule.isNilpotent_iff R hB.LieAlg hB.LieAlg]
  refine ⟨m, ?_⟩
  have hle := map_lieLowerCentralSeries_le_lowerCentralSeries hB m
  rw [lowerCentralSeries_def, hm, le_bot_iff] at hle
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, eq_bot_iff]
  intro x hx
  have hmem : x.val ∈ (⊥ : Submodule R P) := hle ▸ Submodule.mem_map_of_mem
    (f := LiePart.toLinearEquiv.toLinearMap) hx
  exact LiePart.ext ((Submodule.mem_bot R).mp hmem)

end LiePartBridge

end PoissonAlgebra

end Papers.arxiv_2405_05859
