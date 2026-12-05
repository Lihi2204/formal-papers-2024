module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiu Sun, Qianwen Zhu, "Non-abelian
   extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences",
   arXiv:2404.02752, https://arxiv.org/abs/2404.02752. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.RotaBaxterCohomology.LowDegree

/-!
# Non-Abelian 2-Cocycles and Non-Abelian Second Cohomology

This module formalizes non-abelian `2`-cocycles `(ω, ϖ, χ, μ, ρ_B, ρ_M)` of relative Rota–Baxter
Lie algebras (`Ws.tex:494-558`, `arXiv:2404.02752`), their equivalence relation, the resulting
non-abelian second cohomology set `ℋ²_nab(𝒜, ℬ)`, and the abelian-target identification with a
Sigma type over representations (`nonAbelianSecondCohomologyEquivSigma`).

## Main declarations

* `Papers.arxiv_2404_02752.IsNonAbelianTwoCocycle`,
  `Papers.arxiv_2404_02752.NonAbelianTwoCocycle`: repaired non-abelian `2`-cocycles on
  `(A, V, T)` with values in `(B, M, S)`.
* `Papers.arxiv_2404_02752.NonAbelianTwoCocycle.Equiv`, `nonAbelianCocycleSetoid`,
  `NonAbelianSecondCohomology`: equivalence of non-abelian `2`-cocycles and `ℋ²_nab(𝒜, ℬ)`.
* `Papers.arxiv_2404_02752.nonAbelianSecondCohomologyEquivSigma`: identification of
  `ℋ²_nab(𝒜, ℬ)` for an abelian target `ℬ` with `Σ rep : Rep T S, secondCohomology rep`.

## Source correspondence

In `Ws.tex`:
* `L1`–`L9`: `IsNonAbelianTwoCocycle`, `NonAbelianTwoCocycle`.
* `E1`–`E6`: `NonAbelianTwoCocycle.Equiv`, `NonAbelianSecondCohomology`.
* `Rk1`: `NonAbelianTwoCocycle.toRep`, `NonAbelianTwoCocycle.ofTwoCocycle`,
  `nonAbelianSecondCohomologyEquivSigma`.

## Formalization Notes

* `Ws.tex:494-518`: the non-abelian `2`-cocycle definition omits `ω x x = 0` (needed in
  characteristic `2`), `ρ_B x ∈ Der(B)`, and `μ v ∈ Z¹(B, M)`; `IsNonAbelianTwoCocycle` adds
  all three conditions.
* `Ws.tex:550-558` (`Rk1`): when `ℬ` is abelian, each cocycle induces its own representation
  `(ρ_B, ρ_M, μ) : Rep T S`, so `ℋ²_nab(𝒜, ℬ)` decomposes as the disjoint union
  `Σ rep : Rep T S, secondCohomology rep` rather than a single `ℋ²(𝒜, ℬ)`.
-/

public section

namespace Papers.arxiv_2404_02752

open LieAlgebra.RelRotaBaxter LieAlgebra.RelRotaBaxter.Cohomology

section CocycleDefs

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]

/-- Predicate characterizing a repaired non-abelian `2`-cocycle `(ω, ϖ, χ, μ, ρ_B, ρ_M)` on
`(A, V, T)` with values in `(B, M, S)`, including `ω x x = 0`, derivation compatibility of `ρ_B`,
and `1`-cocycle compatibility of `μ`. -/
def IsNonAbelianTwoCocycle (T : V →ₗ[R] A) (S : M →ₗ[R] B)
    (ω : A →ₗ[R] A →ₗ[R] B) (ϖ : A →ₗ[R] V →ₗ[R] M) (χ : V →ₗ[R] B)
    (μ : V →ₗ[R] B →ₗ[R] M) (ρB : A →ₗ[R] Module.End R B) (ρM : A →ₗ[R] Module.End R M) :
    Prop :=
  (∀ x : A, ω x x = 0) ∧
  (∀ (x y : A) (a : B),
    ρB x (ρB y a) - ρB y (ρB x a) - ρB ⁅x, y⁆ a = ⁅ω x y, a⁆) ∧
  (∀ x y z : A,
    ρB x (ω y z) + ρB y (ω z x) + ρB z (ω x y) =
      ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y) ∧
  (∀ (x y : A) (v : V),
    ϖ x ⁅y, v⁆ - ϖ y ⁅x, v⁆ - ϖ ⁅x, y⁆ v =
      ρM y (ϖ x v) - ρM x (ϖ y v) - μ v (ω x y)) ∧
  (∀ (x y : A) (m : M),
    ρM x (ρM y m) - ρM y (ρM x m) = ρM ⁅x, y⁆ m + ⁅ω x y, m⁆) ∧
  (∀ (x : A) (a : B) (v : V),
    ρM x (μ v a) - μ ⁅x, v⁆ a + ⁅a, ϖ x v⁆ = μ v (ρB x a)) ∧
  (∀ (x : A) (a : B) (m : M),
    ρM x ⁅a, m⁆ - ⁅a, ρM x m⁆ = ⁅ρB x a, m⁆) ∧
  (∀ (v : V) (m : M),
    ρB (T v) (S m) + ⁅χ v, S m⁆ = S (ρM (T v) m + ⁅χ v, m⁆ + μ v (S m))) ∧
  (∀ v₁ v₂ : V,
    ρB (T v₁) (χ v₂) - ρB (T v₂) (χ v₁) + ⁅χ v₁, χ v₂⁆ + ω (T v₁) (T v₂) =
      S (ϖ (T v₁) v₂ - ϖ (T v₂) v₁) + χ (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
        S (μ v₁ (χ v₂) - μ v₂ (χ v₁))) ∧
  (∀ (x : A) (a b : B), ρB x ⁅a, b⁆ = ⁅ρB x a, b⁆ + ⁅a, ρB x b⁆) ∧
  (∀ (v : V) (a b : B), μ v ⁅a, b⁆ = ⁅a, μ v b⁆ - ⁅b, μ v a⁆)

/-- Defining equivalence for `IsNonAbelianTwoCocycle`. -/
theorem isNonAbelianTwoCocycle_def (T : V →ₗ[R] A) (S : M →ₗ[R] B)
    (ω : A →ₗ[R] A →ₗ[R] B) (ϖ : A →ₗ[R] V →ₗ[R] M) (χ : V →ₗ[R] B)
    (μ : V →ₗ[R] B →ₗ[R] M) (ρB : A →ₗ[R] Module.End R B) (ρM : A →ₗ[R] Module.End R M) :
    IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM ↔
      (∀ x : A, ω x x = 0) ∧
      (∀ (x y : A) (a : B),
        ρB x (ρB y a) - ρB y (ρB x a) - ρB ⁅x, y⁆ a = ⁅ω x y, a⁆) ∧
      (∀ x y z : A,
        ρB x (ω y z) + ρB y (ω z x) + ρB z (ω x y) =
          ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y) ∧
      (∀ (x y : A) (v : V),
        ϖ x ⁅y, v⁆ - ϖ y ⁅x, v⁆ - ϖ ⁅x, y⁆ v =
          ρM y (ϖ x v) - ρM x (ϖ y v) - μ v (ω x y)) ∧
      (∀ (x y : A) (m : M),
        ρM x (ρM y m) - ρM y (ρM x m) = ρM ⁅x, y⁆ m + ⁅ω x y, m⁆) ∧
      (∀ (x : A) (a : B) (v : V),
        ρM x (μ v a) - μ ⁅x, v⁆ a + ⁅a, ϖ x v⁆ = μ v (ρB x a)) ∧
      (∀ (x : A) (a : B) (m : M),
        ρM x ⁅a, m⁆ - ⁅a, ρM x m⁆ = ⁅ρB x a, m⁆) ∧
      (∀ (v : V) (m : M),
        ρB (T v) (S m) + ⁅χ v, S m⁆ = S (ρM (T v) m + ⁅χ v, m⁆ + μ v (S m))) ∧
      (∀ v₁ v₂ : V,
        ρB (T v₁) (χ v₂) - ρB (T v₂) (χ v₁) + ⁅χ v₁, χ v₂⁆ + ω (T v₁) (T v₂) =
          S (ϖ (T v₁) v₂ - ϖ (T v₂) v₁) + χ (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
            S (μ v₁ (χ v₂) - μ v₂ (χ v₁))) ∧
      (∀ (x : A) (a b : B), ρB x ⁅a, b⁆ = ⁅ρB x a, b⁆ + ⁅a, ρB x b⁆) ∧
      (∀ (v : V) (a b : B), μ v ⁅a, b⁆ = ⁅a, μ v b⁆ - ⁅b, μ v a⁆) :=
  Iff.rfl

/-- A bundled repaired non-abelian `2`-cocycle `(ω, ϖ, χ, μ, ρ_B, ρ_M)` on `(A, V, T)` with
values in `(B, M, S)`. -/
@[ext]
structure NonAbelianTwoCocycle (T : V →ₗ[R] A) (S : M →ₗ[R] B) where
  /-- Base `A`-bilinear cocycle `ω : A →ₗ[R] A →ₗ[R] B`. -/
  omega : A →ₗ[R] A →ₗ[R] B
  /-- Mixed cocycle `ϖ : A →ₗ[R] V →ₗ[R] M`. -/
  varpi : A →ₗ[R] V →ₗ[R] M
  /-- Operator cocycle `χ : V →ₗ[R] B`. -/
  chi : V →ₗ[R] B
  /-- Crossed coupling `μ : V →ₗ[R] B →ₗ[R] M`. -/
  mu : V →ₗ[R] B →ₗ[R] M
  /-- Action of `A` on `B`. -/
  rhoB : A →ₗ[R] Module.End R B
  /-- Action of `A` on `M`. -/
  rhoM : A →ₗ[R] Module.End R M
  /-- Alternation condition `ω x x = 0`. -/
  omega_self' : ∀ x : A, omega x x = 0
  /-- Action defect equation for `rhoB`. -/
  l2' : ∀ (x y : A) (a : B),
    rhoB x (rhoB y a) - rhoB y (rhoB x a) - rhoB ⁅x, y⁆ a = ⁅omega x y, a⁆
  /-- Jacobi cocycle identity for `omega`. -/
  l3' : ∀ x y z : A,
    rhoB x (omega y z) + rhoB y (omega z x) + rhoB z (omega x y) =
      omega ⁅x, y⁆ z + omega ⁅y, z⁆ x + omega ⁅z, x⁆ y
  /-- Mixed cocycle identity for `varpi`. -/
  l4' : ∀ (x y : A) (v : V),
    varpi x ⁅y, v⁆ - varpi y ⁅x, v⁆ - varpi ⁅x, y⁆ v =
      rhoM y (varpi x v) - rhoM x (varpi y v) - mu v (omega x y)
  /-- Action defect equation for `rhoM`. -/
  l5' : ∀ (x y : A) (m : M),
    rhoM x (rhoM y m) - rhoM y (rhoM x m) = rhoM ⁅x, y⁆ m + ⁅omega x y, m⁆
  /-- Coupling equivariance for `mu` and `varpi`. -/
  l6' : ∀ (x : A) (a : B) (v : V),
    rhoM x (mu v a) - mu ⁅x, v⁆ a + ⁅a, varpi x v⁆ = mu v (rhoB x a)
  /-- Derivation compatibility of `rhoM` with `B` acting on `M`. -/
  l7' : ∀ (x : A) (a : B) (m : M),
    rhoM x ⁅a, m⁆ - ⁅a, rhoM x m⁆ = ⁅rhoB x a, m⁆
  /-- Operator compatibility with `S` and `chi`. -/
  l8' : ∀ (v : V) (m : M),
    rhoB (T v) (S m) + ⁅chi v, S m⁆ = S (rhoM (T v) m + ⁅chi v, m⁆ + mu v (S m))
  /-- Operator cocycle identity for `chi`. -/
  l9' : ∀ v₁ v₂ : V,
    rhoB (T v₁) (chi v₂) - rhoB (T v₂) (chi v₁) + ⁅chi v₁, chi v₂⁆ + omega (T v₁) (T v₂) =
      S (varpi (T v₁) v₂ - varpi (T v₂) v₁) + chi (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
        S (mu v₁ (chi v₂) - mu v₂ (chi v₁))
  /-- Derivation rule `rhoB x ∈ Der(B)`. -/
  rhoB_der' : ∀ (x : A) (a b : B),
    rhoB x ⁅a, b⁆ = ⁅rhoB x a, b⁆ + ⁅a, rhoB x b⁆
  /-- Cocycle rule `mu v ∈ Z¹(B, M)`. -/
  mu_cocycle' : ∀ (v : V) (a b : B),
    mu v ⁅a, b⁆ = ⁅a, mu v b⁆ - ⁅b, mu v a⁆

namespace NonAbelianTwoCocycle

variable {T : V →ₗ[R] A} {S : M →ₗ[R] B}

theorem omega_self (c : NonAbelianTwoCocycle T S) (x : A) : c.omega x x = 0 :=
  c.omega_self' x

theorem omega_skew (c : NonAbelianTwoCocycle T S) (x y : A) :
    c.omega x y + c.omega y x = 0 := by
  have h := c.omega_self (x + y)
  simp only [map_add, LinearMap.add_apply, c.omega_self, zero_add, add_zero] at h
  rw [add_comm] at h
  exact h

theorem omega_skew_eq_neg (c : NonAbelianTwoCocycle T S) (x y : A) :
    c.omega x y = -c.omega y x :=
  eq_neg_of_add_eq_zero_left (c.omega_skew x y)

theorem l2 (c : NonAbelianTwoCocycle T S) (x y : A) (a : B) :
    c.rhoB x (c.rhoB y a) - c.rhoB y (c.rhoB x a) - c.rhoB ⁅x, y⁆ a = ⁅c.omega x y, a⁆ :=
  c.l2' x y a

theorem l3 (c : NonAbelianTwoCocycle T S) (x y z : A) :
    c.rhoB x (c.omega y z) + c.rhoB y (c.omega z x) + c.rhoB z (c.omega x y) =
      c.omega ⁅x, y⁆ z + c.omega ⁅y, z⁆ x + c.omega ⁅z, x⁆ y :=
  c.l3' x y z

theorem l4 (c : NonAbelianTwoCocycle T S) (x y : A) (v : V) :
    c.varpi x ⁅y, v⁆ - c.varpi y ⁅x, v⁆ - c.varpi ⁅x, y⁆ v =
      c.rhoM y (c.varpi x v) - c.rhoM x (c.varpi y v) - c.mu v (c.omega x y) :=
  c.l4' x y v

theorem l5 (c : NonAbelianTwoCocycle T S) (x y : A) (m : M) :
    c.rhoM x (c.rhoM y m) - c.rhoM y (c.rhoM x m) = c.rhoM ⁅x, y⁆ m + ⁅c.omega x y, m⁆ :=
  c.l5' x y m

theorem l6 (c : NonAbelianTwoCocycle T S) (x : A) (a : B) (v : V) :
    c.rhoM x (c.mu v a) - c.mu ⁅x, v⁆ a + ⁅a, c.varpi x v⁆ = c.mu v (c.rhoB x a) :=
  c.l6' x a v

theorem l7 (c : NonAbelianTwoCocycle T S) (x : A) (a : B) (m : M) :
    c.rhoM x ⁅a, m⁆ - ⁅a, c.rhoM x m⁆ = ⁅c.rhoB x a, m⁆ :=
  c.l7' x a m

theorem l8 (c : NonAbelianTwoCocycle T S) (v : V) (m : M) :
    c.rhoB (T v) (S m) + ⁅c.chi v, S m⁆ =
      S (c.rhoM (T v) m + ⁅c.chi v, m⁆ + c.mu v (S m)) :=
  c.l8' v m

theorem l9 (c : NonAbelianTwoCocycle T S) (v₁ v₂ : V) :
    c.rhoB (T v₁) (c.chi v₂) - c.rhoB (T v₂) (c.chi v₁) + ⁅c.chi v₁, c.chi v₂⁆ +
        c.omega (T v₁) (T v₂) =
      S (c.varpi (T v₁) v₂ - c.varpi (T v₂) v₁) + c.chi (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
        S (c.mu v₁ (c.chi v₂) - c.mu v₂ (c.chi v₁)) :=
  c.l9' v₁ v₂

theorem rhoB_der (c : NonAbelianTwoCocycle T S) (x : A) (a b : B) :
    c.rhoB x ⁅a, b⁆ = ⁅c.rhoB x a, b⁆ + ⁅a, c.rhoB x b⁆ :=
  c.rhoB_der' x a b

theorem mu_cocycle (c : NonAbelianTwoCocycle T S) (v : V) (a b : B) :
    c.mu v ⁅a, b⁆ = ⁅a, c.mu v b⁆ - ⁅b, c.mu v a⁆ :=
  c.mu_cocycle' v a b

/-- Every bundled `NonAbelianTwoCocycle` satisfies `IsNonAbelianTwoCocycle`. -/
theorem toIsNonAbelianTwoCocycle (c : NonAbelianTwoCocycle T S) :
    IsNonAbelianTwoCocycle T S c.omega c.varpi c.chi c.mu c.rhoB c.rhoM :=
  ⟨c.omega_self', c.l2', c.l3', c.l4', c.l5', c.l6', c.l7', c.l8', c.l9', c.rhoB_der',
    c.mu_cocycle'⟩

/-- Construct a bundled `NonAbelianTwoCocycle` from a proof of `IsNonAbelianTwoCocycle`. -/
def ofIsNonAbelianTwoCocycle {ω : A →ₗ[R] A →ₗ[R] B} {ϖ : A →ₗ[R] V →ₗ[R] M}
    {χ : V →ₗ[R] B} {μ : V →ₗ[R] B →ₗ[R] M} {ρB : A →ₗ[R] Module.End R B}
    {ρM : A →ₗ[R] Module.End R M}
    (h : IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM) :
    NonAbelianTwoCocycle T S where
  omega := ω
  varpi := ϖ
  chi := χ
  mu := μ
  rhoB := ρB
  rhoM := ρM
  omega_self' := h.1
  l2' := h.2.1
  l3' := h.2.2.1
  l4' := h.2.2.2.1
  l5' := h.2.2.2.2.1
  l6' := h.2.2.2.2.2.1
  l7' := h.2.2.2.2.2.2.1
  l8' := h.2.2.2.2.2.2.2.1
  l9' := h.2.2.2.2.2.2.2.2.1
  rhoB_der' := h.2.2.2.2.2.2.2.2.2.1
  mu_cocycle' := h.2.2.2.2.2.2.2.2.2.2

@[simp]
theorem ofIsNonAbelianTwoCocycle_omega {ω : A →ₗ[R] A →ₗ[R] B} {ϖ : A →ₗ[R] V →ₗ[R] M}
    {χ : V →ₗ[R] B} {μ : V →ₗ[R] B →ₗ[R] M} {ρB : A →ₗ[R] Module.End R B}
    {ρM : A →ₗ[R] Module.End R M} (h : IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM) :
    (ofIsNonAbelianTwoCocycle h).omega = ω := by rfl

@[simp]
theorem ofIsNonAbelianTwoCocycle_varpi {ω : A →ₗ[R] A →ₗ[R] B} {ϖ : A →ₗ[R] V →ₗ[R] M}
    {χ : V →ₗ[R] B} {μ : V →ₗ[R] B →ₗ[R] M} {ρB : A →ₗ[R] Module.End R B}
    {ρM : A →ₗ[R] Module.End R M} (h : IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM) :
    (ofIsNonAbelianTwoCocycle h).varpi = ϖ := by rfl

@[simp]
theorem ofIsNonAbelianTwoCocycle_chi {ω : A →ₗ[R] A →ₗ[R] B} {ϖ : A →ₗ[R] V →ₗ[R] M}
    {χ : V →ₗ[R] B} {μ : V →ₗ[R] B →ₗ[R] M} {ρB : A →ₗ[R] Module.End R B}
    {ρM : A →ₗ[R] Module.End R M} (h : IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM) :
    (ofIsNonAbelianTwoCocycle h).chi = χ := by rfl

@[simp]
theorem ofIsNonAbelianTwoCocycle_mu {ω : A →ₗ[R] A →ₗ[R] B} {ϖ : A →ₗ[R] V →ₗ[R] M}
    {χ : V →ₗ[R] B} {μ : V →ₗ[R] B →ₗ[R] M} {ρB : A →ₗ[R] Module.End R B}
    {ρM : A →ₗ[R] Module.End R M} (h : IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM) :
    (ofIsNonAbelianTwoCocycle h).mu = μ := by rfl

@[simp]
theorem ofIsNonAbelianTwoCocycle_rhoB {ω : A →ₗ[R] A →ₗ[R] B} {ϖ : A →ₗ[R] V →ₗ[R] M}
    {χ : V →ₗ[R] B} {μ : V →ₗ[R] B →ₗ[R] M} {ρB : A →ₗ[R] Module.End R B}
    {ρM : A →ₗ[R] Module.End R M} (h : IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM) :
    (ofIsNonAbelianTwoCocycle h).rhoB = ρB := by rfl

@[simp]
theorem ofIsNonAbelianTwoCocycle_rhoM {ω : A →ₗ[R] A →ₗ[R] B} {ϖ : A →ₗ[R] V →ₗ[R] M}
    {χ : V →ₗ[R] B} {μ : V →ₗ[R] B →ₗ[R] M} {ρB : A →ₗ[R] Module.End R B}
    {ρM : A →ₗ[R] Module.End R M} (h : IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM) :
    (ofIsNonAbelianTwoCocycle h).rhoM = ρM := by rfl

end NonAbelianTwoCocycle

end CocycleDefs

section CocycleEquiv

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

namespace NonAbelianTwoCocycle

/-- Equivalence of non-abelian `2`-cocycles witnessed by linear maps `ζ : A →ₗ[R] B` and
`η : V →ₗ[R] M`. -/
def IsEquivBy (c c' : NonAbelianTwoCocycle T S) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M) : Prop :=
  (∀ x y : A,
    c.omega x y - c'.omega x y =
      c'.rhoB x (ζ y) - c'.rhoB y (ζ x) - ζ ⁅x, y⁆ + ⁅ζ x, ζ y⁆) ∧
  (∀ (x : A) (a : B), c.rhoB x a - c'.rhoB x a = ⁅ζ x, a⁆) ∧
  (∀ (x : A) (m : M), c.rhoM x m - c'.rhoM x m = ⁅ζ x, m⁆) ∧
  (∀ (v : V) (a : B), c.mu v a - c'.mu v a = -⁅a, η v⁆) ∧
  (∀ v : V, c.chi v - c'.chi v = S (η v) - ζ (T v)) ∧
  (∀ (x : A) (v : V),
    c.varpi x v - c'.varpi x v =
      c'.rhoM x (η v) + ⁅ζ x, η v⁆ - c'.mu v (ζ x) - η ⁅x, v⁆)

/-- Equivalence relation on `NonAbelianTwoCocycle T S`. -/
def Equiv (c c' : NonAbelianTwoCocycle T S) : Prop :=
  ∃ (ζ : A →ₗ[R] B) (η : V →ₗ[R] M), c.IsEquivBy c' ζ η

/-- Defining equivalence for `NonAbelianTwoCocycle.IsEquivBy`. -/
theorem isEquivBy_def (c c' : NonAbelianTwoCocycle T S) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M) :
    c.IsEquivBy c' ζ η ↔
      (∀ x y : A,
        c.omega x y - c'.omega x y =
          c'.rhoB x (ζ y) - c'.rhoB y (ζ x) - ζ ⁅x, y⁆ + ⁅ζ x, ζ y⁆) ∧
      (∀ (x : A) (a : B), c.rhoB x a - c'.rhoB x a = ⁅ζ x, a⁆) ∧
      (∀ (x : A) (m : M), c.rhoM x m - c'.rhoM x m = ⁅ζ x, m⁆) ∧
      (∀ (v : V) (a : B), c.mu v a - c'.mu v a = -⁅a, η v⁆) ∧
      (∀ v : V, c.chi v - c'.chi v = S (η v) - ζ (T v)) ∧
      (∀ (x : A) (v : V),
        c.varpi x v - c'.varpi x v =
          c'.rhoM x (η v) + ⁅ζ x, η v⁆ - c'.mu v (ζ x) - η ⁅x, v⁆) :=
  Iff.rfl

/-- Defining equivalence for `NonAbelianTwoCocycle.Equiv`. -/
theorem equiv_def (c c' : NonAbelianTwoCocycle T S) :
    c.Equiv c' ↔ ∃ (ζ : A →ₗ[R] B) (η : V →ₗ[R] M), c.IsEquivBy c' ζ η :=
  Iff.rfl

theorem isEquivBy_refl (c : NonAbelianTwoCocycle T S) : c.IsEquivBy c 0 0 := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
    simp

theorem Equiv.refl (c : NonAbelianTwoCocycle T S) : c.Equiv c :=
  ⟨0, 0, isEquivBy_refl c⟩

theorem isEquivBy_symm {c c' : NonAbelianTwoCocycle T S} {ζ : A →ₗ[R] B} {η : V →ₗ[R] M}
    (h : c.IsEquivBy c' ζ η) : c'.IsEquivBy c (-ζ) (-η) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨fun x y ↦ ?_, fun x a ↦ ?_, fun x m ↦ ?_, fun v a ↦ ?_, fun v ↦ ?_, fun x v ↦ ?_⟩
  · have h1' := h1 x y
    have hb1 := sub_eq_iff_eq_add.mp (h2 x (ζ y))
    have hb2 := sub_eq_iff_eq_add.mp (h2 y (ζ x))
    calc c'.omega x y - c.omega x y
        = -(c.omega x y - c'.omega x y) := by abel
      _ = -(c'.rhoB x (ζ y) - c'.rhoB y (ζ x) - ζ ⁅x, y⁆ + ⁅ζ x, ζ y⁆) := by rw [h1']
      _ = c.rhoB x (-ζ y) - c.rhoB y (-ζ x) - (-ζ) ⁅x, y⁆ + ⁅-ζ x, -ζ y⁆ := by
          simp only [LinearMap.neg_apply, map_neg, neg_lie, lie_neg, neg_neg]
          rw [hb1, hb2, ← lie_skew (ζ y) (ζ x)]
          abel
  · have h2' := h2 x a
    simp only [LinearMap.neg_apply, neg_lie]
    rw [← neg_sub (c.rhoB x a), h2']
  · have h3' := h3 x m
    simp only [LinearMap.neg_apply, neg_lie]
    rw [← neg_sub (c.rhoM x m), h3']
  · have h4' := h4 v a
    simp only [LinearMap.neg_apply, lie_neg, neg_neg]
    rw [← neg_sub (c.mu v a), h4', neg_neg]
  · have h5' := h5 v
    simp only [LinearMap.neg_apply, map_neg]
    rw [← neg_sub (c.chi v), h5']; abel
  · have h6' := h6 x v
    have hm := sub_eq_iff_eq_add.mp (h3 x (η v))
    have hmu := sub_eq_iff_eq_add.mp (h4 v (ζ x))
    simp only [LinearMap.neg_apply, map_neg, neg_lie, lie_neg, neg_neg]
    rw [hm, hmu, ← neg_sub (c.varpi x v), h6']
    abel

theorem Equiv.symm {c c' : NonAbelianTwoCocycle T S} (h : c.Equiv c') : c'.Equiv c :=
  let ⟨ζ, η, h'⟩ := h
  ⟨-ζ, -η, isEquivBy_symm h'⟩

theorem isEquivBy_trans {c₁ c₂ c₃ : NonAbelianTwoCocycle T S}
    {ζ₁ ζ₂ : A →ₗ[R] B} {η₁ η₂ : V →ₗ[R] M}
    (h₁ : c₁.IsEquivBy c₂ ζ₁ η₁) (h₂ : c₂.IsEquivBy c₃ ζ₂ η₂) :
    c₁.IsEquivBy c₃ (ζ₁ + ζ₂) (η₁ + η₂) := by
  rcases h₁ with ⟨h11, h12, h13, h14, h15, h16⟩
  rcases h₂ with ⟨h21, h22, h23, h24, h25, h26⟩
  refine ⟨fun x y ↦ ?_, fun x a ↦ ?_, fun x m ↦ ?_, fun v a ↦ ?_, fun v ↦ ?_, fun x v ↦ ?_⟩
  · have hb1 := sub_eq_iff_eq_add.mp (h22 x (ζ₁ y))
    have hb2 := sub_eq_iff_eq_add.mp (h22 y (ζ₁ x))
    have hsum : c₁.omega x y - c₃.omega x y =
        (c₁.omega x y - c₂.omega x y) + (c₂.omega x y - c₃.omega x y) := by abel
    rw [hsum, h11, h21, hb1, hb2, ← lie_skew (ζ₂ y) (ζ₁ x)]
    simp only [LinearMap.add_apply, map_add, add_lie, lie_add]
    abel
  · have hsum : c₁.rhoB x a - c₃.rhoB x a =
        (c₁.rhoB x a - c₂.rhoB x a) + (c₂.rhoB x a - c₃.rhoB x a) := by abel
    rw [hsum, h12, h22, LinearMap.add_apply, add_lie]
  · have hsum : c₁.rhoM x m - c₃.rhoM x m =
        (c₁.rhoM x m - c₂.rhoM x m) + (c₂.rhoM x m - c₃.rhoM x m) := by abel
    rw [hsum, h13, h23, LinearMap.add_apply, add_lie]
  · have hsum : c₁.mu v a - c₃.mu v a =
        (c₁.mu v a - c₂.mu v a) + (c₂.mu v a - c₃.mu v a) := by abel
    rw [hsum, h14, h24, LinearMap.add_apply, lie_add]
    abel
  · have hsum : c₁.chi v - c₃.chi v = (c₁.chi v - c₂.chi v) + (c₂.chi v - c₃.chi v) := by abel
    rw [hsum, h15, h25, LinearMap.add_apply, LinearMap.add_apply, map_add]
    abel
  · have hm := sub_eq_iff_eq_add.mp (h23 x (η₁ v))
    have hmu := sub_eq_iff_eq_add.mp (h24 v (ζ₁ x))
    have hsum : c₁.varpi x v - c₃.varpi x v =
        (c₁.varpi x v - c₂.varpi x v) + (c₂.varpi x v - c₃.varpi x v) := by abel
    rw [hsum, h16, h26, hm, hmu]
    simp only [LinearMap.add_apply, map_add, add_lie, lie_add]
    abel

theorem Equiv.trans {c₁ c₂ c₃ : NonAbelianTwoCocycle T S}
    (h₁ : c₁.Equiv c₂) (h₂ : c₂.Equiv c₃) : c₁.Equiv c₃ :=
  let ⟨ζ₁, η₁, h₁'⟩ := h₁
  let ⟨ζ₂, η₂, h₂'⟩ := h₂
  ⟨ζ₁ + ζ₂, η₁ + η₂, isEquivBy_trans h₁' h₂'⟩

theorem equivalence : Equivalence (Equiv (T := T) (S := S)) where
  refl := Equiv.refl
  symm := Equiv.symm
  trans := Equiv.trans

end NonAbelianTwoCocycle

/-- The setoid of non-abelian `2`-cocycles under `NonAbelianTwoCocycle.Equiv`. -/
def nonAbelianCocycleSetoid (T : V →ₗ[R] A) (S : M →ₗ[R] B) :
    Setoid (NonAbelianTwoCocycle T S) where
  r := NonAbelianTwoCocycle.Equiv
  iseqv := NonAbelianTwoCocycle.equivalence

/-- The non-abelian second cohomology quotient `ℋ²_nab(𝒜, ℬ)`. -/
abbrev NonAbelianSecondCohomology (T : V →ₗ[R] A) (S : M →ₗ[R] B) :=
  Quotient (nonAbelianCocycleSetoid T S)

/-- Canonical quotient projection `𝒵²_nab(𝒜, ℬ) → ℋ²_nab(𝒜, ℬ)`. -/
def nonAbelianSecondCohomologyMk {T : V →ₗ[R] A} {S : M →ₗ[R] B}
    (c : NonAbelianTwoCocycle T S) : NonAbelianSecondCohomology T S :=
  Quotient.mk (nonAbelianCocycleSetoid T S) c

/-- Defining quotient projection identity for `nonAbelianSecondCohomologyMk`. -/
theorem nonAbelianSecondCohomologyMk_def (c : NonAbelianTwoCocycle T S) :
    nonAbelianSecondCohomologyMk c = Quotient.mk (nonAbelianCocycleSetoid T S) c := by
  rfl

theorem nonAbelianSecondCohomologyMk_surjective :
    Function.Surjective (nonAbelianSecondCohomologyMk (T := T) (S := S)) :=
  Quotient.mk_surjective

theorem nonAbelianSecondCohomologyMk_eq_iff {c c' : NonAbelianTwoCocycle T S} :
    nonAbelianSecondCohomologyMk c = nonAbelianSecondCohomologyMk c' ↔ c.Equiv c' := by
  rw [nonAbelianSecondCohomologyMk_def, nonAbelianSecondCohomologyMk_def]
  exact Quotient.eq (r := nonAbelianCocycleSetoid T S)

/-- The trivial non-abelian `2`-cocycle (all six components equal to zero), serving as the
canonical basepoint of `ℋ²_nab(𝒜, ℬ)`. -/
def NonAbelianTwoCocycle.zero (T : V →ₗ[R] A) (S : M →ₗ[R] B) :
    NonAbelianTwoCocycle T S where
  omega := 0
  varpi := 0
  chi := 0
  mu := 0
  rhoB := 0
  rhoM := 0
  omega_self' _ := rfl
  l2' _ _ _ := by simp
  l3' _ _ _ := by simp
  l4' _ _ _ := by simp
  l5' _ _ _ := by simp
  l6' _ _ _ := by simp
  l7' _ _ _ := by simp
  l8' _ _ := by simp
  l9' _ _ := by simp
  rhoB_der' _ _ _ := by simp
  mu_cocycle' _ _ _ := by simp

@[simp] theorem NonAbelianTwoCocycle.zero_omega :
    (NonAbelianTwoCocycle.zero T S).omega = 0 := by rfl
@[simp] theorem NonAbelianTwoCocycle.zero_varpi :
    (NonAbelianTwoCocycle.zero T S).varpi = 0 := by rfl
@[simp] theorem NonAbelianTwoCocycle.zero_chi :
    (NonAbelianTwoCocycle.zero T S).chi = 0 := by rfl
@[simp] theorem NonAbelianTwoCocycle.zero_mu :
    (NonAbelianTwoCocycle.zero T S).mu = 0 := by rfl
@[simp] theorem NonAbelianTwoCocycle.zero_rhoB :
    (NonAbelianTwoCocycle.zero T S).rhoB = 0 := by rfl
@[simp] theorem NonAbelianTwoCocycle.zero_rhoM :
    (NonAbelianTwoCocycle.zero T S).rhoM = 0 := by rfl

/-- Canonical pointed structure on `NonAbelianSecondCohomology T S` with basepoint
`[0]`. -/
instance instZeroNonAbelianSecondCohomology : Zero (NonAbelianSecondCohomology T S) where
  zero := nonAbelianSecondCohomologyMk (NonAbelianTwoCocycle.zero T S)

theorem zero_nonAbelianSecondCohomology_def :
    (0 : NonAbelianSecondCohomology T S) =
      nonAbelianSecondCohomologyMk (NonAbelianTwoCocycle.zero T S) := by
  rfl

end CocycleEquiv

section AbelianTarget

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}
  [IsLieAbelian B] [LieModule.IsTrivial B M]

/-- Representation `Rep T S` extracted from a non-abelian `2`-cocycle with abelian target
`ℬ = (B, M, S)`. -/
def NonAbelianTwoCocycle.toRep (c : NonAbelianTwoCocycle T S) : Rep T S where
  rhoB :=
    { toLinearMap := c.rhoB
      map_lie' := fun {x y} ↦ LinearMap.ext fun a ↦ by
        have h := c.l2 x y a
        simp only [trivial_lie_zero, sub_eq_zero] at h
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]
        exact h.symm }
  rhoM :=
    { toLinearMap := c.rhoM
      map_lie' := fun {x y} ↦ LinearMap.ext fun m ↦ by
        have h := c.l5 x y m
        simp only [trivial_lie_zero, add_zero] at h
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]
        exact h.symm }
  mu := c.mu
  mu_lie' x v b := by
    have h := c.l6 x b v
    simp only [trivial_lie_zero, add_zero] at h
    change c.mu ⁅x, v⁆ b = c.rhoM x (c.mu v b) - c.mu v (c.rhoB x b)
    rw [← h]; abel
  rhoB_op' v m := by
    have h := c.l8 v m
    simp only [trivial_lie_zero, add_zero, map_add] at h
    exact h

@[simp]
theorem NonAbelianTwoCocycle.toRep_rhoB (c : NonAbelianTwoCocycle T S) (x : A) :
    c.toRep.rhoB x = c.rhoB x := by rfl

@[simp]
theorem NonAbelianTwoCocycle.toRep_rhoM (c : NonAbelianTwoCocycle T S) (x : A) :
    c.toRep.rhoM x = c.rhoM x := by rfl

@[simp]
theorem NonAbelianTwoCocycle.toRep_mu (c : NonAbelianTwoCocycle T S) :
    c.toRep.mu = c.mu := by rfl

omit [LieAlgebra R B] in
/-- The `TwoCochain` `(ω, ϖ, χ)` underlying a non-abelian `2`-cocycle `c`. -/
def NonAbelianTwoCocycle.toTwoCochain (c : NonAbelianTwoCocycle T S) :
    TwoCochain R A V B M :=
  (⟨c.omega, c.omega_self⟩, c.varpi, c.chi)

omit [IsLieAbelian B] [LieModule.IsTrivial B M] in
@[simp]
theorem NonAbelianTwoCocycle.toTwoCochain_fst (c : NonAbelianTwoCocycle T S) (x y : A) :
    c.toTwoCochain.1 x y = c.omega x y := by rfl

omit [IsLieAbelian B] [LieModule.IsTrivial B M] in
@[simp]
theorem NonAbelianTwoCocycle.toTwoCochain_snd_fst (c : NonAbelianTwoCocycle T S) (x : A)
    (v : V) : c.toTwoCochain.2.1 x v = c.varpi x v := by rfl

omit [IsLieAbelian B] [LieModule.IsTrivial B M] in
@[simp]
theorem NonAbelianTwoCocycle.toTwoCochain_snd_snd (c : NonAbelianTwoCocycle T S) (v : V) :
    c.toTwoCochain.2.2 v = c.chi v := by rfl

omit [IsLieAbelian B] [LieModule.IsTrivial B M] in
private lemma toTwoCochain_isTwoCocycle_of
    (c : NonAbelianTwoCocycle T S) [IsLieAbelian B] [LieModule.IsTrivial B M] :
    IsTwoCocycle c.toRep c.toTwoCochain := by
  rw [isTwoCocycle_def]
  refine ⟨fun x y z ↦ ?_, fun x y v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · have h3 := c.l3 x y z
    have hx : c.omega x z = -c.omega z x := c.omega_skew_eq_neg x z
    have hzx : c.omega ⁅x, z⁆ y = -c.omega ⁅z, x⁆ y := by
      rw [← lie_skew z x, map_neg, LinearMap.neg_apply, neg_neg]
    simp only [NonAbelianTwoCocycle.toTwoCochain_fst, NonAbelianTwoCocycle.toRep_rhoB]
    rw [hx, hzx, map_neg]
    rw [← sub_eq_zero] at h3
    rw [← h3]; abel
  · have h4 := c.l4 x y v
    simp only [NonAbelianTwoCocycle.toTwoCochain_fst, NonAbelianTwoCocycle.toTwoCochain_snd_fst,
      NonAbelianTwoCocycle.toRep_mu, NonAbelianTwoCocycle.toRep_rhoM]
    rw [← sub_eq_zero] at h4
    rw [← h4]; abel
  · have h9 := c.l9 v₁ v₂
    simp only [trivial_lie_zero, add_zero] at h9
    simp only [NonAbelianTwoCocycle.toTwoCochain_fst, NonAbelianTwoCocycle.toTwoCochain_snd_fst,
      NonAbelianTwoCocycle.toTwoCochain_snd_snd, NonAbelianTwoCocycle.toRep_rhoB,
      NonAbelianTwoCocycle.toRep_mu]
    rw [← sub_eq_zero] at h9
    rw [← h9]; abel

/-- For an abelian target `ℬ`, the `2`-cocycle `(ω, ϖ, χ) ∈ 𝒵²(𝒜, c.toRep)` associated to `c`. -/
def NonAbelianTwoCocycle.toTwoCocycle [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (c : NonAbelianTwoCocycle T S) : twoCocycle c.toRep :=
  ⟨c.toTwoCochain, (mem_twoCocycle_iff c.toRep).mpr (toTwoCochain_isTwoCocycle_of c)⟩

@[simp]
theorem NonAbelianTwoCocycle.coe_toTwoCocycle [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (c : NonAbelianTwoCocycle T S) :
    (c.toTwoCocycle : TwoCochain R A V B M) = c.toTwoCochain := by rfl

/-- Construct a non-abelian `2`-cocycle from a representation `rep` on an abelian target `ℬ`
and an ordinary `2`-cocycle `f ∈ 𝒵²(𝒜, rep)`. -/
def NonAbelianTwoCocycle.ofTwoCocycle [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (f : twoCocycle rep) : NonAbelianTwoCocycle T S where
  omega := f.1.1.val
  varpi := f.1.2.1
  chi := f.1.2.2
  mu := rep.mu
  rhoB := rep.rhoB.toLinearMap
  rhoM := rep.rhoM.toLinearMap
  omega_self' := f.1.1.property
  l2' x y a := by
    simp only [trivial_lie_zero, LieHom.coe_toLinearMap, LieHom.map_lie, Ring.lie_def,
      LinearMap.sub_apply, mul_apply_eq_comp]
    abel
  l3' x y z := by
    have h := ((isTwoCocycle_def rep f.1).mp ((mem_twoCocycle_iff rep).mp f.2)).1 x y z
    have h1 : f.1.1 x z = -f.1.1 z x :=
      (_root_.LieModule.Cohomology.twoCochain_skew f.1.1 z x).symm
    have h2 : f.1.1 ⁅x, z⁆ y = -f.1.1 ⁅z, x⁆ y := by
      rw [← lie_skew z x, map_neg, LinearMap.neg_apply, neg_neg]
    simp only [LieHom.coe_toLinearMap]
    change rep.rhoB x (f.1.1 y z) + rep.rhoB y (f.1.1 z x) + rep.rhoB z (f.1.1 x y) =
      f.1.1 ⁅x, y⁆ z + f.1.1 ⁅y, z⁆ x + f.1.1 ⁅z, x⁆ y
    change rep.rhoB x (f.1.1 y z) + rep.rhoB z (f.1.1 x y) - rep.rhoB y (f.1.1 x z) -
      f.1.1 ⁅x, y⁆ z - f.1.1 ⁅y, z⁆ x + f.1.1 ⁅x, z⁆ y = 0 at h
    rw [h1, h2, map_neg] at h
    rw [← sub_eq_zero]
    rw [← h]; abel
  l4' x y v := by
    have h := ((isTwoCocycle_def rep f.1).mp ((mem_twoCocycle_iff rep).mp f.2)).2.1 x y v
    simp only [LieHom.coe_toLinearMap]
    rw [← sub_eq_zero]
    rw [← h]; abel
  l5' x y m := by
    simp only [trivial_lie_zero, add_zero, LieHom.coe_toLinearMap, LieHom.map_lie, Ring.lie_def,
      LinearMap.sub_apply, mul_apply_eq_comp]
  l6' x a v := by
    simp only [trivial_lie_zero, add_zero, LieHom.coe_toLinearMap, rep.mu_lie]
    abel
  l7' _ _ _ := by simp [trivial_lie_zero]
  l8' v m := by
    simp only [trivial_lie_zero, add_zero, LieHom.coe_toLinearMap, map_add, rep.rhoB_op]
  l9' v₁ v₂ := by
    have h := ((isTwoCocycle_def rep f.1).mp ((mem_twoCocycle_iff rep).mp f.2)).2.2 v₁ v₂
    simp only [trivial_lie_zero, add_zero, LieHom.coe_toLinearMap]
    change rep.rhoB (T v₁) (f.1.2.2 v₂) - rep.rhoB (T v₂) (f.1.2.2 v₁) + f.1.1 (T v₁) (T v₂) =
      S (f.1.2.1 (T v₁) v₂ - f.1.2.1 (T v₂) v₁) + f.1.2.2 (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
        S (rep.mu v₁ (f.1.2.2 v₂) - rep.mu v₂ (f.1.2.2 v₁))
    change rep.rhoB (T v₁) (f.1.2.2 v₂) - rep.rhoB (T v₂) (f.1.2.2 v₁) -
      S (rep.mu v₁ (f.1.2.2 v₂) - rep.mu v₂ (f.1.2.2 v₁)) - f.1.2.2 (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
      f.1.1 (T v₁) (T v₂) - S (f.1.2.1 (T v₁) v₂ - f.1.2.1 (T v₂) v₁) = 0 at h
    rw [← sub_eq_zero]
    rw [← h]; abel
  rhoB_der' _ _ _ := by simp [trivial_lie_zero]
  mu_cocycle' _ _ _ := by simp [trivial_lie_zero]

@[simp]
theorem NonAbelianTwoCocycle.ofTwoCocycle_omega [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (f : twoCocycle rep) (x y : A) :
    (NonAbelianTwoCocycle.ofTwoCocycle rep f).omega x y = f.1.1 x y := by rfl

@[simp]
theorem NonAbelianTwoCocycle.ofTwoCocycle_varpi [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (f : twoCocycle rep) :
    (NonAbelianTwoCocycle.ofTwoCocycle rep f).varpi = f.1.2.1 := by rfl

@[simp]
theorem NonAbelianTwoCocycle.ofTwoCocycle_chi [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (f : twoCocycle rep) :
    (NonAbelianTwoCocycle.ofTwoCocycle rep f).chi = f.1.2.2 := by rfl

@[simp]
theorem NonAbelianTwoCocycle.ofTwoCocycle_mu [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (f : twoCocycle rep) :
    (NonAbelianTwoCocycle.ofTwoCocycle rep f).mu = rep.mu := by rfl

@[simp]
theorem NonAbelianTwoCocycle.ofTwoCocycle_rhoB [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (f : twoCocycle rep) :
    (NonAbelianTwoCocycle.ofTwoCocycle rep f).rhoB = rep.rhoB.toLinearMap := by rfl

@[simp]
theorem NonAbelianTwoCocycle.ofTwoCocycle_rhoM [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (f : twoCocycle rep) :
    (NonAbelianTwoCocycle.ofTwoCocycle rep f).rhoM = rep.rhoM.toLinearMap := by rfl

private lemma toRep_eq_of_equiv {c c' : NonAbelianTwoCocycle T S} (h : c.Equiv c') :
    c.toRep = c'.toRep := by
  rcases h with ⟨ζ, η, _, h2, h3, h4, _, _⟩
  ext x b
  · exact sub_eq_zero.mp (by simpa [trivial_lie_zero] using h2 x b)
  · exact sub_eq_zero.mp (by simpa [trivial_lie_zero] using h3 x b)
  · exact sub_eq_zero.mp (by simpa [trivial_lie_zero] using h4 x b)

private lemma equiv_of_twoCocycle_eq [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    {rep : Rep T S} {f f' : twoCocycle rep} (φ : OneCochain R A V B M)
    (hφ : f - f' = d12Cocycle rep φ) :
    (NonAbelianTwoCocycle.ofTwoCocycle rep f).Equiv
      (NonAbelianTwoCocycle.ofTwoCocycle rep f') := by
  refine ⟨φ.1, φ.2, fun x y ↦ ?_, fun x a ↦ ?_, fun x m ↦ ?_, fun v a ↦ ?_, fun v ↦ ?_,
    fun x v ↦ ?_⟩
  · have hxy := congrArg (fun g : twoCocycle rep ↦ (g : TwoCochain R A V B M).1 x y) hφ
    rw [Submodule.coe_sub, Prod.fst_sub, coe_d12Cocycle] at hxy
    have hxy' : f.1.1 x y - f'.1.1 x y = (d12 rep φ).1 x y := by rw [← hxy]; rfl
    rw [d12_fst_apply] at hxy'
    simp [trivial_lie_zero, hxy']
  · simp [trivial_lie_zero]
  · simp [trivial_lie_zero]
  · simp [trivial_lie_zero]
  · have hv := congrArg (fun g : twoCocycle rep ↦ (g : TwoCochain R A V B M).2.2 v) hφ
    rw [Submodule.coe_sub, Prod.snd_sub, Prod.snd_sub, LinearMap.sub_apply, coe_d12Cocycle,
      d12_snd_snd_apply] at hv
    simp only [NonAbelianTwoCocycle.ofTwoCocycle_chi]
    rw [hv]; abel
  · have hxv := congrArg (fun g : twoCocycle rep ↦ (g : TwoCochain R A V B M).2.1 x v) hφ
    rw [Submodule.coe_sub, Prod.snd_sub, Prod.fst_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      coe_d12Cocycle, d12_snd_fst_apply] at hxv
    simp only [NonAbelianTwoCocycle.ofTwoCocycle_varpi, NonAbelianTwoCocycle.ofTwoCocycle_rhoM,
      NonAbelianTwoCocycle.ofTwoCocycle_mu, LieHom.coe_toLinearMap, trivial_lie_zero, add_zero]
    rw [hxv]; abel

omit [LieRingModule B M] [IsLieAbelian B] [LieModule.IsTrivial B M] in
private lemma sigma_mk_eq_of_rep_eq [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    {rep₁ rep₂ : Rep T S} (hrep : rep₁ = rep₂)
    (f₁ : twoCocycle rep₁) (f₂ : twoCocycle rep₂)
    (hdiff : ∃ φ : OneCochain R A V B M,
      (∀ x y : A, f₁.1.1 x y - f₂.1.1 x y = (d12 rep₂ φ).1 x y) ∧
      (∀ (x : A) (v : V), f₁.1.2.1 x v - f₂.1.2.1 x v = (d12 rep₂ φ).2.1 x v) ∧
      (∀ v : V, f₁.1.2.2 v - f₂.1.2.2 v = (d12 rep₂ φ).2.2 v)) :
    (⟨rep₁, secondCohomologyMk rep₁ f₁⟩ : Σ r : Rep T S, secondCohomology r) =
      ⟨rep₂, secondCohomologyMk rep₂ f₂⟩ := by
  subst hrep
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [secondCohomologyMk_eq_iff]
  rcases hdiff with ⟨φ, h1, h2, h3⟩
  refine ⟨φ, Subtype.ext ?_⟩
  refine Prod.ext (Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_))
    (Prod.ext (LinearMap.ext fun x ↦ LinearMap.ext fun v ↦ ?_) (LinearMap.ext fun v ↦ ?_))
  · have := h1 x y
    simpa [coe_d12Cocycle] using this
  · have := h2 x v
    simpa [coe_d12Cocycle] using this
  · have := h3 v
    simpa [coe_d12Cocycle] using this

private def toSigmaAux [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] :
    NonAbelianSecondCohomology T S → Σ rep : Rep T S, secondCohomology rep :=
  Quotient.lift (fun c ↦ ⟨c.toRep, secondCohomologyMk c.toRep c.toTwoCocycle⟩)
    fun c c' hc ↦ by
      have hrep := toRep_eq_of_equiv hc
      rcases hc with ⟨ζ, η, h1, _, _, _, h5, h6⟩
      refine sigma_mk_eq_of_rep_eq hrep c.toTwoCocycle c'.toTwoCocycle ⟨(ζ, η), ?_, ?_, ?_⟩
      · intro x y
        simp only [NonAbelianTwoCocycle.coe_toTwoCocycle, NonAbelianTwoCocycle.toTwoCochain_fst,
          d12_fst_apply, NonAbelianTwoCocycle.toRep_rhoB]
        simpa [trivial_lie_zero] using h1 x y
      · intro x v
        simp only [NonAbelianTwoCocycle.coe_toTwoCocycle,
          NonAbelianTwoCocycle.toTwoCochain_snd_fst, d12_snd_fst_apply,
          NonAbelianTwoCocycle.toRep_mu, NonAbelianTwoCocycle.toRep_rhoM]
        rw [h6 x v]
        simp only [trivial_lie_zero, add_zero]
        abel
      · intro v
        simp only [NonAbelianTwoCocycle.coe_toTwoCocycle,
          NonAbelianTwoCocycle.toTwoCochain_snd_snd, d12_snd_snd_apply]
        rw [h5 v]; abel

private def ofSigmaAux [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (p : Σ rep : Rep T S, secondCohomology rep) : NonAbelianSecondCohomology T S :=
  Quotient.lift (fun f ↦ nonAbelianSecondCohomologyMk
      (NonAbelianTwoCocycle.ofTwoCocycle p.1 f))
    (fun f f' hff' ↦ by
      refine nonAbelianSecondCohomologyMk_eq_iff.mpr ?_
      have hsub : secondCohomologyMk p.1 f = secondCohomologyMk p.1 f' := by
        rw [secondCohomologyMk_def]
        exact Quotient.sound hff'
      obtain ⟨φ, hφ⟩ := (secondCohomologyMk_eq_iff p.1).mp hsub
      exact equiv_of_twoCocycle_eq φ hφ) p.2

private lemma toSigmaAux_mk [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (c : NonAbelianTwoCocycle T S) :
    toSigmaAux (nonAbelianSecondCohomologyMk c) =
      ⟨c.toRep, secondCohomologyMk c.toRep c.toTwoCocycle⟩ := by
  rw [toSigmaAux, nonAbelianSecondCohomologyMk_def, Quotient.lift_mk]

private lemma ofSigmaAux_mk [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (f : twoCocycle rep) :
    ofSigmaAux ⟨rep, secondCohomologyMk rep f⟩ =
      nonAbelianSecondCohomologyMk (NonAbelianTwoCocycle.ofTwoCocycle rep f) := by
  rw [ofSigmaAux]
  dsimp only
  rw [secondCohomologyMk_def, Submodule.mkQ_apply]
  exact Quotient.lift_mk (s := Submodule.quotientRel (twoCoboundary rep)) _ _ f

/-- When the target relative Rota–Baxter Lie algebra `(B, M, S)` is abelian, `ℋ²_nab(𝒜, ℬ)`
decomposes canonically as the disjoint union `Σ rep : Rep T S, secondCohomology rep`. -/
def nonAbelianSecondCohomologyEquivSigma [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] :
    NonAbelianSecondCohomology T S ≃ Σ rep : Rep T S, secondCohomology rep where
  toFun := toSigmaAux
  invFun := ofSigmaAux
  left_inv q := by
    obtain ⟨c, rfl⟩ := nonAbelianSecondCohomologyMk_surjective q
    rw [toSigmaAux_mk, ofSigmaAux_mk]
    refine nonAbelianSecondCohomologyMk_eq_iff.mpr ?_
    refine ⟨0, 0, fun x y ↦ ?_, fun x a ↦ ?_, fun x m ↦ ?_, fun v a ↦ ?_, fun v ↦ ?_,
      fun x v ↦ ?_⟩
    · simp [NonAbelianTwoCocycle.ofTwoCocycle_omega]
    · simp [trivial_lie_zero]
    · simp [trivial_lie_zero]
    · simp [trivial_lie_zero]
    · simp
    · simp [trivial_lie_zero]
  right_inv p := by
    rcases p with ⟨rep, q⟩
    obtain ⟨f, rfl⟩ := secondCohomologyMk_surjective rep q
    rw [ofSigmaAux_mk, toSigmaAux_mk]
    have hrep : (NonAbelianTwoCocycle.ofTwoCocycle rep f).toRep = rep := by
      ext x b <;> rfl
    refine sigma_mk_eq_of_rep_eq hrep (NonAbelianTwoCocycle.ofTwoCocycle rep f).toTwoCocycle f
      ⟨0, fun x y ↦ ?_, fun x v ↦ ?_, fun v ↦ ?_⟩
    · rw [d12_fst_apply]; simp
    · rw [d12_snd_fst_apply]; simp
    · rw [d12_snd_snd_apply]; simp

@[simp]
theorem nonAbelianSecondCohomologyEquivSigma_mk [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] (c : NonAbelianTwoCocycle T S) :
    nonAbelianSecondCohomologyEquivSigma (nonAbelianSecondCohomologyMk c) =
      ⟨c.toRep, secondCohomologyMk c.toRep c.toTwoCocycle⟩ :=
  toSigmaAux_mk c

end AbelianTarget

end Papers.arxiv_2404_02752

