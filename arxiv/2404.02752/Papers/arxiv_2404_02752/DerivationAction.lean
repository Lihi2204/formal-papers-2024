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
# Derivation Actions on Semidirect Products and Low-Degree Cohomology

This module formalizes the compatibility conditions `(Bd1)`–`(Bd4)` characterizing derivations
of the semidirect product relative Rota–Baxter Lie algebra `𝒜 ⋉ ℬ` (`Ws.tex:1322-1337`),
the Lie algebra `CompatibleDerivPair` (`𝔤(𝒜, ℬ)`, `Ws.tex:1343-1356`) together with its
canonical Lie embedding into `Derivation (semidirectOp rep)`, and the Lie algebra actions on
degree-`1` and degree-`2` cochains, `2`-cocycles, and second cohomology `ℋ²(𝒜, ℬ)`
(Proposition 3.1 `[131]`, `Ws.tex:1376-1386`), proved directly under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02752.semidirectBaseEnd`, `semidirectModEnd`: block-diagonal endomorphisms
  on `SemidirectAlg rep` and `SemidirectMod rep`.
* `Papers.arxiv_2404_02752.IsCompatibleDerivPair`,
  `semidirectDerivation_iff_isCompatibleDerivPair`: compatibility conditions `(Bd1)`–`(Bd4)` and
  characterization of semidirect-product derivations.
* `Papers.arxiv_2404_02752.CompatibleDerivPair`,
  `CompatibleDerivPair.toSemidirectDerivation`: the Lie algebra `𝔤(𝒜, ℬ)` and its injective
  Lie algebra homomorphism into `LieAlgebra.RelRotaBaxter.Derivation (semidirectOp rep)`.
* `Papers.arxiv_2404_02752.cochainOneDerivAction`, `cochainTwoDerivAction`: compatible
  derivation-pair actions on `OneCochain` and `TwoCochain`.
* `Papers.arxiv_2404_02752.twoCocycleDerivAction`, `cohomologyDerivAction`: induced Lie
  algebra actions on `twoCocycle rep` and `secondCohomology rep` (Proposition 3.1 `[131]`).

## Source correspondence

In `Ws.tex`:
* `Bd1`–`Bd4` (`Ws.tex:1322-1337`): `semidirectBaseEnd`, `semidirectModEnd`,
  `IsCompatibleDerivPair`, `semidirectDerivation_iff_isCompatibleDerivPair`.
* `La` (`Ws.tex:1343-1374`): `CompatibleDerivPair`, `CompatibleDerivPair.instLieAlgebra`,
  `CompatibleDerivPair.toSemidirectDerivation`.
* `Ws.tex:1376-1386` (Proposition 3.1 `[131]`): `cochainOneDerivAction`,
  `cochainTwoDerivAction`, `cochainTwoDerivAction_d12`,
  `cochainTwoDerivAction_mem_twoCocycle`, `twoCocycleDerivAction`, `cohomologyDerivAction`.

## Formalization Notes

* `Ws.tex:1360`: the proof of `[d_M, d_M'] (μ(v) a) = μ([d_V, d_V'] v) a + μ(v) [d_B, d_B'](a)`
  cites `(Bd2)` in place of `(Bd3)`; the formalization proves the identity from `(Bd3)` directly.
-/

public section

namespace Papers.arxiv_2404_02752

open LieAlgebra.RelRotaBaxter LieAlgebra.RelRotaBaxter.Cohomology

section SemidirectCompat

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- The block-diagonal `R`-linear endomorphism `(x, b) ↦ (dA x, dB b)` on `SemidirectAlg rep`. -/
def semidirectBaseEnd (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dB : B →ₗ[R] B) :
    SemidirectAlg rep →ₗ[R] SemidirectAlg rep where
  toFun u := ⟨dA.toLieDerivation u.fst, dB u.snd⟩
  map_add' _ _ := SemidirectAlg.ext (map_add dA.toLieDerivation _ _) (map_add dB _ _)
  map_smul' _ _ := SemidirectAlg.ext (map_smul dA.toLieDerivation _ _) (map_smul dB _ _)

theorem semidirectBaseEnd_apply (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dB : B →ₗ[R] B) (u : SemidirectAlg rep) :
    semidirectBaseEnd rep dA dB u = ⟨dA.toLieDerivation u.fst, dB u.snd⟩ := by rfl

@[simp, grind =]
theorem semidirectBaseEnd_fst (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dB : B →ₗ[R] B) (u : SemidirectAlg rep) :
    (semidirectBaseEnd rep dA dB u).fst = dA.toLieDerivation u.fst := by rfl

@[simp, grind =]
theorem semidirectBaseEnd_snd (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dB : B →ₗ[R] B) (u : SemidirectAlg rep) :
    (semidirectBaseEnd rep dA dB u).snd = dB u.snd := by rfl

/-- The block-diagonal `R`-linear endomorphism `(v, m) ↦ (dV v, dM m)` on `SemidirectMod rep`. -/
def semidirectModEnd (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dM : M →ₗ[R] M) :
    SemidirectMod rep →ₗ[R] SemidirectMod rep where
  toFun u := ⟨dA.toLinearMap u.fst, dM u.snd⟩
  map_add' _ _ := SemidirectMod.ext (map_add dA.toLinearMap _ _) (map_add dM _ _)
  map_smul' _ _ := SemidirectMod.ext (map_smul dA.toLinearMap _ _) (map_smul dM _ _)

theorem semidirectModEnd_apply (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dM : M →ₗ[R] M) (u : SemidirectMod rep) :
    semidirectModEnd rep dA dM u = ⟨dA.toLinearMap u.fst, dM u.snd⟩ := by rfl

@[simp, grind =]
theorem semidirectModEnd_fst (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dM : M →ₗ[R] M) (u : SemidirectMod rep) :
    (semidirectModEnd rep dA dM u).fst = dA.toLinearMap u.fst := by rfl

@[simp, grind =]
theorem semidirectModEnd_snd (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dM : M →ₗ[R] M) (u : SemidirectMod rep) :
    (semidirectModEnd rep dA dM u).snd = dM u.snd := by rfl

/-- Compatibility conditions for a derivation `dA : LieAlgebra.RelRotaBaxter.Derivation T` and
linear endomorphisms `dB : B →ₗ[R] B`, `dM : M →ₗ[R] M` with respect to `rep : Rep T S`. -/
def IsCompatibleDerivPair (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dB : B →ₗ[R] B) (dM : M →ₗ[R] M) : Prop :=
  (∀ (x : A) (m : M),
    dM (rep.rhoM x m) = rep.rhoM x (dM m) + rep.rhoM (dA.toLieDerivation x) m) ∧
  (∀ (x : A) (a : B),
    dB (rep.rhoB x a) = rep.rhoB x (dB a) + rep.rhoB (dA.toLieDerivation x) a) ∧
  (∀ (v : V) (a : B),
    dM (rep.mu v a) = rep.mu (dA.toLinearMap v) a + rep.mu v (dB a)) ∧
  (∀ m : M, dB (S m) = S (dM m))

/-- Defining conjunction for `IsCompatibleDerivPair`. -/
theorem isCompatibleDerivPair_def (rep : Rep T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dB : B →ₗ[R] B) (dM : M →ₗ[R] M) :
    IsCompatibleDerivPair rep dA dB dM ↔
      (∀ (x : A) (m : M),
        dM (rep.rhoM x m) = rep.rhoM x (dM m) + rep.rhoM (dA.toLieDerivation x) m) ∧
      (∀ (x : A) (a : B),
        dB (rep.rhoB x a) = rep.rhoB x (dB a) + rep.rhoB (dA.toLieDerivation x) a) ∧
      (∀ (v : V) (a : B),
        dM (rep.mu v a) = rep.mu (dA.toLinearMap v) a + rep.mu v (dB a)) ∧
      (∀ m : M, dB (S m) = S (dM m)) :=
  Iff.rfl

private def semidirectDerivationOfIsCompatible (rep : Rep T S)
    {dA : LieAlgebra.RelRotaBaxter.Derivation T} {dB : B →ₗ[R] B} {dM : M →ₗ[R] M}
    (h : IsCompatibleDerivPair rep dA dB dM) :
    LieAlgebra.RelRotaBaxter.Derivation (semidirectOp rep) where
  toLieDerivation :=
    { toLinearMap := semidirectBaseEnd rep dA dB
      leibniz' := fun u₁ u₂ ↦ SemidirectAlg.ext
        (dA.toLieDerivation.leibniz' u₁.fst u₂.fst) <| by
          simp only [semidirectBaseEnd_snd, SemidirectAlg.lie_snd, SemidirectAlg.sub_snd,
            semidirectBaseEnd_fst, map_sub, h.2.1]
          abel }
  toLinearMap := semidirectModEnd rep dA dM
  map_op' v := SemidirectAlg.ext
    (by simp only [semidirectOp_fst, semidirectModEnd_fst, LieDerivation.mk_coe,
      semidirectBaseEnd_fst, dA.map_op])
    (by simp only [semidirectOp_snd, semidirectModEnd_snd, LieDerivation.mk_coe,
      semidirectBaseEnd_snd, h.2.2.2])
  map_lie_mod' x v := SemidirectMod.ext
    (by simp only [semidirectModEnd_fst, SemidirectMod.lie_fst, SemidirectMod.add_fst,
      LieDerivation.mk_coe, semidirectBaseEnd_fst, dA.map_lie_mod])
    (by simp only [semidirectModEnd_snd, SemidirectMod.lie_snd, SemidirectMod.add_snd,
      LieDerivation.mk_coe, semidirectBaseEnd_fst, semidirectBaseEnd_snd, semidirectModEnd_fst,
      map_sub, h.1, h.2.2.1]; abel)

/-- A block-diagonal pair `(semidirectBaseEnd rep dA dB, semidirectModEnd rep dA dM)` extends to
a derivation of the semidirect product iff `(dA, dB, dM)` satisfies `IsCompatibleDerivPair`. -/
theorem semidirectDerivation_iff_isCompatibleDerivPair (rep : Rep T S)
    (dA : LieAlgebra.RelRotaBaxter.Derivation T) (dB : B →ₗ[R] B) (dM : M →ₗ[R] M) :
    (∃ d : LieAlgebra.RelRotaBaxter.Derivation (semidirectOp rep),
      d.toLieDerivation.toLinearMap = semidirectBaseEnd rep dA dB ∧
      d.toLinearMap = semidirectModEnd rep dA dM) ↔
      IsCompatibleDerivPair rep dA dB dM := by
  constructor
  · rintro ⟨d, hbase, hmod⟩
    have hbase_apply : ∀ u : SemidirectAlg rep,
        d.toLieDerivation u = semidirectBaseEnd rep dA dB u := fun u ↦ by
      rw [← LieDerivation.coeFn_coe, hbase]
    refine ⟨fun x m ↦ ?_, fun x a ↦ ?_, fun v a ↦ ?_, fun m ↦ ?_⟩
    · have hlm := congrArg SemidirectMod.snd (d.map_lie_mod ⟨x, 0⟩ ⟨0, m⟩)
      have hlhs : (d.toLinearMap ⁅(⟨x, 0⟩ : SemidirectAlg rep), ⟨0, m⟩⁆).snd =
          dM (rep.rhoM x m) := by
        have hbr : ⁅(⟨x, 0⟩ : SemidirectAlg rep), (⟨0, m⟩ : SemidirectMod rep)⁆ =
            ⟨0, rep.rhoM x m⟩ := by ext <;> simp
        rw [hbr, hmod]
        rfl
      have hrhs1 : d.toLinearMap ⟨0, m⟩ = ⟨0, dM m⟩ := by rw [hmod]; ext <;> simp
      have hrhs2 : d.toLieDerivation ⟨x, 0⟩ = ⟨dA.toLieDerivation x, 0⟩ := by
        rw [hbase_apply]; ext <;> simp
      simp only [hlhs, SemidirectMod.add_snd, SemidirectMod.lie_snd, hrhs1, hrhs2, map_zero,
        sub_zero] at hlm
      exact hlm
    · have hl := congrArg SemidirectAlg.snd
        (d.toLieDerivation.apply_lie_eq_add ⟨x, 0⟩ ⟨0, a⟩)
      have hlhs : (d.toLieDerivation ⁅(⟨x, 0⟩ : SemidirectAlg rep), ⟨0, a⟩⁆).snd =
          dB (rep.rhoB x a) := by
        rw [hbase_apply]; simp
      have hrhs1 : d.toLieDerivation ⟨0, a⟩ = ⟨0, dB a⟩ := by
        rw [hbase_apply]; ext <;> simp
      have hrhs2 : d.toLieDerivation ⟨x, 0⟩ = ⟨dA.toLieDerivation x, 0⟩ := by
        rw [hbase_apply]; ext <;> simp
      simp only [hlhs, hrhs1, hrhs2, SemidirectAlg.add_snd, SemidirectAlg.lie_snd, map_zero,
        sub_zero] at hl
      exact hl
    · have hlm := congrArg SemidirectMod.snd (d.map_lie_mod ⟨0, a⟩ ⟨v, 0⟩)
      have hlhs : (d.toLinearMap ⁅(⟨0, a⟩ : SemidirectAlg rep), ⟨v, 0⟩⁆).snd =
          -dM (rep.mu v a) := by
        have hbr : ⁅(⟨0, a⟩ : SemidirectAlg rep), (⟨v, 0⟩ : SemidirectMod rep)⁆ =
            ⟨0, -rep.mu v a⟩ := by ext <;> simp
        rw [hbr, hmod]; simp
      have hrhs1 : d.toLinearMap ⟨v, 0⟩ = ⟨dA.toLinearMap v, 0⟩ := by rw [hmod]; ext <;> simp
      have hrhs2 : d.toLieDerivation ⟨0, a⟩ = ⟨0, dB a⟩ := by
        rw [hbase_apply]; ext <;> simp
      simp only [hlhs, hrhs1, hrhs2, SemidirectMod.add_snd, SemidirectMod.lie_snd, map_zero,
        zero_sub] at hlm
      exact neg_inj.mp (by simpa only [neg_add_rev, add_comm] using hlm)
    · have hop := congrArg SemidirectAlg.snd (d.map_op ⟨0, m⟩)
      have h1 : (semidirectOp rep (d.toLinearMap ⟨0, m⟩)).snd = S (dM m) := by
        rw [hmod]; simp
      have h2 : (d.toLieDerivation (semidirectOp rep ⟨0, m⟩)).snd = dB (S m) := by
        have harg : semidirectOp rep ⟨0, m⟩ = ⟨0, S m⟩ := by ext <;> simp
        rw [harg, hbase_apply]; rfl
      rw [h1, h2] at hop
      exact hop.symm
  · intro h
    exact ⟨semidirectDerivationOfIsCompatible rep h, rfl, rfl⟩

end SemidirectCompat

section CompatibleDerivPairSection

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

/-- The Lie algebra `𝔤(𝒜, ℬ)` of compatible derivation pairs `(dA, (dB, dM))` satisfying
`IsCompatibleDerivPair` for a representation `rep : Rep T S`. -/
@[ext]
structure CompatibleDerivPair {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) where
  /-- Derivation of the base relative Rota–Baxter Lie algebra `(A, V, T)`. -/
  dA : LieAlgebra.RelRotaBaxter.Derivation T
  /-- Linear endomorphism of `B`. -/
  dB : Module.End R B
  /-- Linear endomorphism of `M`. -/
  dM : Module.End R M
  /-- Compatibility equation with `rep.rhoM`. -/
  bd1' : ∀ (x : A) (m : M),
    dM (rep.rhoM x m) = rep.rhoM x (dM m) + rep.rhoM (dA.toLieDerivation x) m
  /-- Compatibility equation with `rep.rhoB`. -/
  bd2' : ∀ (x : A) (a : B),
    dB (rep.rhoB x a) = rep.rhoB x (dB a) + rep.rhoB (dA.toLieDerivation x) a
  /-- Compatibility equation with `rep.mu`. -/
  bd3' : ∀ (v : V) (a : B),
    dM (rep.mu v a) = rep.mu (dA.toLinearMap v) a + rep.mu v (dB a)
  /-- Compatibility equation with the differential `S`. -/
  bd4' : ∀ m : M, dB (S m) = S (dM m)

namespace CompatibleDerivPair

variable {T : V →ₗ[R] A} {S : M →ₗ[R] B} {rep : Rep T S}

theorem bd1 (p : CompatibleDerivPair rep) (x : A) (m : M) :
    p.dM (rep.rhoM x m) = rep.rhoM x (p.dM m) + rep.rhoM (p.dA.toLieDerivation x) m :=
  p.bd1' x m

theorem bd2 (p : CompatibleDerivPair rep) (x : A) (a : B) :
    p.dB (rep.rhoB x a) = rep.rhoB x (p.dB a) + rep.rhoB (p.dA.toLieDerivation x) a :=
  p.bd2' x a

theorem bd3 (p : CompatibleDerivPair rep) (v : V) (a : B) :
    p.dM (rep.mu v a) = rep.mu (p.dA.toLinearMap v) a + rep.mu v (p.dB a) :=
  p.bd3' v a

theorem bd4 (p : CompatibleDerivPair rep) (m : M) : p.dB (S m) = S (p.dM m) := p.bd4' m

theorem bd4_comp (p : CompatibleDerivPair rep) : p.dB ∘ₗ S = S ∘ₗ p.dM :=
  LinearMap.ext p.bd4

theorem isCompatibleDerivPair (p : CompatibleDerivPair rep) :
    IsCompatibleDerivPair rep p.dA p.dB p.dM :=
  ⟨p.bd1', p.bd2', p.bd3', p.bd4'⟩

/-- Construct a `CompatibleDerivPair rep` from a proof of `IsCompatibleDerivPair`. -/
def ofIsCompatibleDerivPair {dA : LieAlgebra.RelRotaBaxter.Derivation T} {dB : Module.End R B}
    {dM : Module.End R M} (h : IsCompatibleDerivPair rep dA dB dM) :
    CompatibleDerivPair rep where
  dA := dA
  dB := dB
  dM := dM
  bd1' := h.1
  bd2' := h.2.1
  bd3' := h.2.2.1
  bd4' := h.2.2.2

@[simp]
theorem ofIsCompatibleDerivPair_dA {dA : LieAlgebra.RelRotaBaxter.Derivation T}
    {dB : Module.End R B} {dM : Module.End R M} (h : IsCompatibleDerivPair rep dA dB dM) :
    (ofIsCompatibleDerivPair h).dA = dA := by rfl

@[simp]
theorem ofIsCompatibleDerivPair_dB {dA : LieAlgebra.RelRotaBaxter.Derivation T}
    {dB : Module.End R B} {dM : Module.End R M} (h : IsCompatibleDerivPair rep dA dB dM) :
    (ofIsCompatibleDerivPair h).dB = dB := by rfl

@[simp]
theorem ofIsCompatibleDerivPair_dM {dA : LieAlgebra.RelRotaBaxter.Derivation T}
    {dB : Module.End R B} {dM : Module.End R M} (h : IsCompatibleDerivPair rep dA dB dM) :
    (ofIsCompatibleDerivPair h).dM = dM := by rfl

section AlgebraicStructure

attribute [local instance 100] LieRing.ofAssociativeRing

instance instZero : Zero (CompatibleDerivPair rep) where
  zero :=
    { dA := 0, dB := 0, dM := 0
      bd1' := fun _ _ ↦ by simp, bd2' := fun _ _ ↦ by simp
      bd3' := fun _ _ ↦ by simp, bd4' := fun _ ↦ by simp }

instance instAdd : Add (CompatibleDerivPair rep) where
  add p q :=
    { dA := p.dA + q.dA, dB := p.dB + q.dB, dM := p.dM + q.dM
      bd1' := fun x m ↦ by
        simp only [LinearMap.add_apply, LieAlgebra.RelRotaBaxter.Derivation.add_toLieDerivation,
          LieDerivation.add_apply, map_add, p.bd1, q.bd1]; abel
      bd2' := fun x a ↦ by
        simp only [LinearMap.add_apply, LieAlgebra.RelRotaBaxter.Derivation.add_toLieDerivation,
          LieDerivation.add_apply, map_add, p.bd2, q.bd2]; abel
      bd3' := fun v a ↦ by
        simp only [LinearMap.add_apply, LieAlgebra.RelRotaBaxter.Derivation.add_toLinearMap,
          map_add, p.bd3, q.bd3]; abel
      bd4' := fun m ↦ by simp [p.bd4, q.bd4] }

instance instNeg : Neg (CompatibleDerivPair rep) where
  neg p :=
    { dA := -p.dA, dB := -p.dB, dM := -p.dM
      bd1' := fun x m ↦ by
        simp only [LinearMap.neg_apply, LieAlgebra.RelRotaBaxter.Derivation.neg_toLieDerivation,
          LieDerivation.neg_apply, map_neg, p.bd1]; abel
      bd2' := fun x a ↦ by
        simp only [LinearMap.neg_apply, LieAlgebra.RelRotaBaxter.Derivation.neg_toLieDerivation,
          LieDerivation.neg_apply, map_neg, p.bd2]; abel
      bd3' := fun v a ↦ by
        simp only [LinearMap.neg_apply, LieAlgebra.RelRotaBaxter.Derivation.neg_toLinearMap,
          map_neg, p.bd3]; abel
      bd4' := fun m ↦ by simp [p.bd4] }

instance instSub : Sub (CompatibleDerivPair rep) where
  sub p q :=
    { dA := p.dA - q.dA, dB := p.dB - q.dB, dM := p.dM - q.dM
      bd1' := fun x m ↦ by
        simp only [LinearMap.sub_apply, LieAlgebra.RelRotaBaxter.Derivation.sub_toLieDerivation,
          LieDerivation.sub_apply, map_sub, p.bd1, q.bd1]; abel
      bd2' := fun x a ↦ by
        simp only [LinearMap.sub_apply, LieAlgebra.RelRotaBaxter.Derivation.sub_toLieDerivation,
          LieDerivation.sub_apply, map_sub, p.bd2, q.bd2]; abel
      bd3' := fun v a ↦ by
        simp only [LinearMap.sub_apply, LieAlgebra.RelRotaBaxter.Derivation.sub_toLinearMap,
          map_sub, p.bd3, q.bd3]; abel
      bd4' := fun m ↦ by simp [p.bd4, q.bd4] }

instance instSMul [LieModule R A V] : SMul R (CompatibleDerivPair rep) where
  smul c p :=
    { dA := c • p.dA, dB := c • p.dB, dM := c • p.dM
      bd1' := fun x m ↦ by
        simp only [LinearMap.smul_apply, LieAlgebra.RelRotaBaxter.Derivation.smul_toLieDerivation,
          LieDerivation.smul_apply, map_smul, p.bd1, smul_add]
      bd2' := fun x a ↦ by
        simp only [LinearMap.smul_apply, LieAlgebra.RelRotaBaxter.Derivation.smul_toLieDerivation,
          LieDerivation.smul_apply, map_smul, p.bd2, smul_add]
      bd3' := fun v a ↦ by
        simp only [LinearMap.smul_apply, LieAlgebra.RelRotaBaxter.Derivation.smul_toLinearMap,
          map_smul, p.bd3, smul_add]
      bd4' := fun m ↦ by simp [p.bd4] }

@[simp, grind =] theorem zero_dA : (0 : CompatibleDerivPair rep).dA = 0 := by rfl
@[simp, grind =] theorem zero_dB : (0 : CompatibleDerivPair rep).dB = 0 := by rfl
@[simp, grind =] theorem zero_dM : (0 : CompatibleDerivPair rep).dM = 0 := by rfl
@[simp, grind =] theorem add_dA (p q : CompatibleDerivPair rep) :
    (p + q).dA = p.dA + q.dA := by rfl
@[simp, grind =] theorem add_dB (p q : CompatibleDerivPair rep) :
    (p + q).dB = p.dB + q.dB := by rfl
@[simp, grind =] theorem add_dM (p q : CompatibleDerivPair rep) :
    (p + q).dM = p.dM + q.dM := by rfl
@[simp, grind =] theorem neg_dA (p : CompatibleDerivPair rep) : (-p).dA = -p.dA := by rfl
@[simp, grind =] theorem neg_dB (p : CompatibleDerivPair rep) : (-p).dB = -p.dB := by rfl
@[simp, grind =] theorem neg_dM (p : CompatibleDerivPair rep) : (-p).dM = -p.dM := by rfl
@[simp, grind =] theorem sub_dA (p q : CompatibleDerivPair rep) :
    (p - q).dA = p.dA - q.dA := by rfl
@[simp, grind =] theorem sub_dB (p q : CompatibleDerivPair rep) :
    (p - q).dB = p.dB - q.dB := by rfl
@[simp, grind =] theorem sub_dM (p q : CompatibleDerivPair rep) :
    (p - q).dM = p.dM - q.dM := by rfl
@[simp, grind =] theorem smul_dA [LieModule R A V] (c : R) (p : CompatibleDerivPair rep) :
    (c • p).dA = c • p.dA := by rfl
@[simp, grind =] theorem smul_dB [LieModule R A V] (c : R) (p : CompatibleDerivPair rep) :
    (c • p).dB = c • p.dB := by rfl
@[simp, grind =] theorem smul_dM [LieModule R A V] (c : R) (p : CompatibleDerivPair rep) :
    (c • p).dM = c • p.dM := by rfl

instance instAddCommGroup : AddCommGroup (CompatibleDerivPair rep) where
  add_assoc _ _ _ :=
    CompatibleDerivPair.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := CompatibleDerivPair.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := CompatibleDerivPair.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ :=
    CompatibleDerivPair.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := CompatibleDerivPair.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ :=
    CompatibleDerivPair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instModule [LieModule R A V] : Module R (CompatibleDerivPair rep) where
  one_smul _ := CompatibleDerivPair.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := CompatibleDerivPair.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := CompatibleDerivPair.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := CompatibleDerivPair.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := CompatibleDerivPair.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := CompatibleDerivPair.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

instance instBracket : Bracket (CompatibleDerivPair rep) (CompatibleDerivPair rep) where
  bracket p q :=
    { dA := ⁅p.dA, q.dA⁆, dB := ⁅p.dB, q.dB⁆, dM := ⁅p.dM, q.dM⁆
      bd1' := fun x m ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
          LieAlgebra.RelRotaBaxter.Derivation.lie_toLieDerivation, LieDerivation.lie_apply,
          map_sub, p.bd1, q.bd1, map_add]; abel
      bd2' := fun x a ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
          LieAlgebra.RelRotaBaxter.Derivation.lie_toLieDerivation, LieDerivation.lie_apply,
          map_sub, p.bd2, q.bd2, map_add]; abel
      bd3' := fun v a ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
          LieAlgebra.RelRotaBaxter.Derivation.lie_toLinearMap, map_sub, p.bd3, q.bd3,
          map_add]; abel
      bd4' := fun m ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, p.bd4, q.bd4, map_sub] }

@[simp, grind =] theorem lie_dA (p q : CompatibleDerivPair rep) :
    ⁅p, q⁆.dA = ⁅p.dA, q.dA⁆ := by rfl
@[simp, grind =] theorem lie_dB (p q : CompatibleDerivPair rep) :
    ⁅p, q⁆.dB = ⁅p.dB, q.dB⁆ := by rfl
@[simp, grind =] theorem lie_dM (p q : CompatibleDerivPair rep) :
    ⁅p, q⁆.dM = ⁅p.dM, q.dM⁆ := by rfl

theorem lie_dB_apply (p q : CompatibleDerivPair rep) (b : B) :
    ⁅p, q⁆.dB b = p.dB (q.dB b) - q.dB (p.dB b) := by rfl

theorem lie_dM_apply (p q : CompatibleDerivPair rep) (m : M) :
    ⁅p, q⁆.dM m = p.dM (q.dM m) - q.dM (p.dM m) := by rfl

instance instLieRing : LieRing (CompatibleDerivPair rep) where
  add_lie _ _ _ := CompatibleDerivPair.ext (add_lie _ _ _) (add_lie _ _ _) (add_lie _ _ _)
  lie_add _ _ _ := CompatibleDerivPair.ext (lie_add _ _ _) (lie_add _ _ _) (lie_add _ _ _)
  lie_self _ := CompatibleDerivPair.ext (lie_self _) (lie_self _) (lie_self _)
  leibniz_lie _ _ _ :=
    CompatibleDerivPair.ext (leibniz_lie _ _ _) (leibniz_lie _ _ _) (leibniz_lie _ _ _)

instance instLieAlgebra [LieModule R A V] : LieAlgebra R (CompatibleDerivPair rep) where
  lie_smul _ _ _ := CompatibleDerivPair.ext (lie_smul _ _ _) (lie_smul _ _ _) (lie_smul _ _ _)

/-- Canonical Lie algebra embedding `𝔤(𝒜, ℬ) →ₗ⁅R⁆ Der(𝒜 ⋉ ℬ)`. -/
def toSemidirectDerivation [LieModule R A V] (rep : Rep T S) :
    CompatibleDerivPair rep →ₗ⁅R⁆ LieAlgebra.RelRotaBaxter.Derivation (semidirectOp rep) where
  toFun p := semidirectDerivationOfIsCompatible rep p.isCompatibleDerivPair
  map_add' p q := by
    refine LieAlgebra.RelRotaBaxter.Derivation.ext (LieDerivation.ext fun u ↦ ?_)
      (LinearMap.ext fun v ↦ ?_)
    · change semidirectBaseEnd rep (p + q).dA (p + q).dB u =
        semidirectBaseEnd rep p.dA p.dB u + semidirectBaseEnd rep q.dA q.dB u
      ext <;> simp
    · change semidirectModEnd rep (p + q).dA (p + q).dM v =
        semidirectModEnd rep p.dA p.dM v + semidirectModEnd rep q.dA q.dM v
      ext <;> simp
  map_smul' c p := by
    refine LieAlgebra.RelRotaBaxter.Derivation.ext (LieDerivation.ext fun u ↦ ?_)
      (LinearMap.ext fun v ↦ ?_)
    · change semidirectBaseEnd rep (c • p).dA (c • p).dB u =
        c • semidirectBaseEnd rep p.dA p.dB u
      ext <;> simp
    · change semidirectModEnd rep (c • p).dA (c • p).dM v =
        c • semidirectModEnd rep p.dA p.dM v
      ext <;> simp
  map_lie' {p q} := by
    refine LieAlgebra.RelRotaBaxter.Derivation.ext (LieDerivation.ext fun u ↦ ?_)
      (LinearMap.ext fun v ↦ ?_)
    · change semidirectBaseEnd rep ⁅p, q⁆.dA ⁅p, q⁆.dB u =
        semidirectBaseEnd rep p.dA p.dB (semidirectBaseEnd rep q.dA q.dB u) -
          semidirectBaseEnd rep q.dA q.dB (semidirectBaseEnd rep p.dA p.dB u)
      ext <;> simp [Ring.lie_def]
    · change semidirectModEnd rep ⁅p, q⁆.dA ⁅p, q⁆.dM v =
        semidirectModEnd rep p.dA p.dM (semidirectModEnd rep q.dA q.dM v) -
          semidirectModEnd rep q.dA q.dM (semidirectModEnd rep p.dA p.dM v)
      ext <;> simp [Ring.lie_def]

@[simp]
theorem toSemidirectDerivation_toLieDerivation_toLinearMap [LieModule R A V] (rep : Rep T S)
    (p : CompatibleDerivPair rep) :
    (toSemidirectDerivation rep p).toLieDerivation.toLinearMap =
      semidirectBaseEnd rep p.dA p.dB := by
  rfl

@[simp]
theorem toSemidirectDerivation_toLieDerivation_apply [LieModule R A V] (rep : Rep T S)
    (p : CompatibleDerivPair rep) (u : SemidirectAlg rep) :
    (toSemidirectDerivation rep p).toLieDerivation u = semidirectBaseEnd rep p.dA p.dB u := by
  rfl

@[simp]
theorem toSemidirectDerivation_toLinearMap [LieModule R A V] (rep : Rep T S)
    (p : CompatibleDerivPair rep) :
    (toSemidirectDerivation rep p).toLinearMap = semidirectModEnd rep p.dA p.dM := by
  rfl

theorem toSemidirectDerivation_injective [LieModule R A V] (rep : Rep T S) :
    Function.Injective (toSemidirectDerivation rep) := by
  intro p q h
  have hbase : ∀ u : SemidirectAlg rep,
      semidirectBaseEnd rep p.dA p.dB u = semidirectBaseEnd rep q.dA q.dB u := fun u ↦ by
    have hu := congrArg
      (fun d : LieAlgebra.RelRotaBaxter.Derivation (semidirectOp rep) ↦ d.toLieDerivation u) h
    simpa only [toSemidirectDerivation_toLieDerivation_apply] using hu
  have hmod : ∀ v : SemidirectMod rep,
      semidirectModEnd rep p.dA p.dM v = semidirectModEnd rep q.dA q.dM v := fun v ↦ by
    have hv := congrArg
      (fun d : LieAlgebra.RelRotaBaxter.Derivation (semidirectOp rep) ↦ d.toLinearMap v) h
    simpa only [toSemidirectDerivation_toLinearMap] using hv
  refine CompatibleDerivPair.ext (LieAlgebra.RelRotaBaxter.Derivation.ext
    (LieDerivation.ext fun x ↦ ?_) (LinearMap.ext fun v ↦ ?_))
    (LinearMap.ext fun b ↦ ?_) (LinearMap.ext fun m ↦ ?_)
  · simpa only [semidirectBaseEnd_fst] using congrArg SemidirectAlg.fst (hbase ⟨x, 0⟩)
  · simpa only [semidirectModEnd_fst] using congrArg SemidirectMod.fst (hmod ⟨v, 0⟩)
  · simpa only [semidirectBaseEnd_snd] using congrArg SemidirectAlg.snd (hbase ⟨0, b⟩)
  · simpa only [semidirectModEnd_snd] using congrArg SemidirectMod.snd (hmod ⟨0, m⟩)

end AlgebraicStructure

end CompatibleDerivPair

end CompatibleDerivPairSection

section CohomologyAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B} {rep : Rep T S}

/-- Action of a compatible derivation pair `p` on degree-`1` cochains
`(φ_B, φ_M) ↦ (p.dB ∘ φ_B - φ_B ∘ p.dA, p.dM ∘ φ_M - φ_M ∘ p.dV)`. -/
def cochainOneDerivAction (p : CompatibleDerivPair rep) :
    OneCochain R A V B M →ₗ[R] OneCochain R A V B M where
  toFun φ :=
    ( p.dB.comp φ.1 - φ.1.comp p.dA.toLieDerivation.toLinearMap,
      p.dM.comp φ.2 - φ.2.comp p.dA.toLinearMap )
  map_add' φ ψ := Prod.ext
    (LinearMap.ext fun x ↦ by simp only [LinearMap.sub_apply, LinearMap.comp_apply,
      Prod.fst_add, LinearMap.add_apply, LieDerivation.coeFn_coe, map_add]; abel)
    (LinearMap.ext fun v ↦ by simp only [LinearMap.sub_apply, LinearMap.comp_apply,
      Prod.snd_add, LinearMap.add_apply, map_add]; abel)
  map_smul' c φ := Prod.ext
    (LinearMap.ext fun x ↦ by simp only [LinearMap.sub_apply, LinearMap.comp_apply,
      Prod.smul_fst, LinearMap.smul_apply, LieDerivation.coeFn_coe, map_smul,
      RingHom.id_apply, smul_sub])
    (LinearMap.ext fun v ↦ by simp only [LinearMap.sub_apply, LinearMap.comp_apply,
      Prod.smul_snd, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub])

@[simp]
theorem cochainOneDerivAction_fst (p : CompatibleDerivPair rep) (φ : OneCochain R A V B M)
    (x : A) :
    (cochainOneDerivAction p φ).1 x = p.dB (φ.1 x) - φ.1 (p.dA.toLieDerivation x) := by
  rfl

@[simp]
theorem cochainOneDerivAction_snd (p : CompatibleDerivPair rep) (φ : OneCochain R A V B M)
    (v : V) :
    (cochainOneDerivAction p φ).2 v = p.dM (φ.2 v) - φ.2 (p.dA.toLinearMap v) := by
  rfl

theorem cochainOneDerivAction_zero (φ : OneCochain R A V B M) :
    cochainOneDerivAction (0 : CompatibleDerivPair rep) φ = 0 := by
  ext x <;> simp

theorem cochainOneDerivAction_add (p q : CompatibleDerivPair rep) (φ : OneCochain R A V B M) :
    cochainOneDerivAction (p + q) φ =
      cochainOneDerivAction p φ + cochainOneDerivAction q φ := by
  ext x <;> simp <;> abel

theorem cochainOneDerivAction_neg (p : CompatibleDerivPair rep) (φ : OneCochain R A V B M) :
    cochainOneDerivAction (-p) φ = -cochainOneDerivAction p φ := by
  ext x <;> simp <;> abel

theorem cochainOneDerivAction_sub (p q : CompatibleDerivPair rep) (φ : OneCochain R A V B M) :
    cochainOneDerivAction (p - q) φ =
      cochainOneDerivAction p φ - cochainOneDerivAction q φ := by
  ext x <;> simp <;> abel

theorem cochainOneDerivAction_smul [LieModule R A V] (c : R) (p : CompatibleDerivPair rep)
    (φ : OneCochain R A V B M) :
    cochainOneDerivAction (c • p) φ = c • cochainOneDerivAction p φ := by
  ext x <;> simp [smul_sub]

theorem cochainOneDerivAction_lie (p q : CompatibleDerivPair rep) (φ : OneCochain R A V B M) :
    cochainOneDerivAction ⁅p, q⁆ φ =
      cochainOneDerivAction p (cochainOneDerivAction q φ) -
        cochainOneDerivAction q (cochainOneDerivAction p φ) := by
  ext x <;> simp [Ring.lie_def, map_sub] <;> abel

omit [LieRingModule A V] in
private theorem twoCochain_ext {f g : TwoCochain R A V B M}
    (h1 : ∀ x y : A, f.1 x y = g.1 x y)
    (h2 : ∀ (x : A) (v : V), f.2.1 x v = g.2.1 x v)
    (h3 : ∀ v : V, f.2.2 v = g.2.2 v) : f = g :=
  Prod.ext (DFunLike.ext _ _ fun x ↦ LinearMap.ext fun y ↦ h1 x y)
    (Prod.ext (LinearMap.ext fun x ↦ LinearMap.ext fun v ↦ h2 x v) (LinearMap.ext h3))

private def cochainTwoDerivActionFun (p : CompatibleDerivPair rep) (f : TwoCochain R A V B M) :
    TwoCochain R A V B M :=
  ( { val :=
        { toFun := fun x ↦
            { toFun := fun y ↦
                p.dB (f.1 x y) - f.1 (p.dA.toLieDerivation x) y - f.1 x (p.dA.toLieDerivation y)
              map_add' := fun _ _ ↦ by simp; abel
              map_smul' := fun _ _ ↦ by simp [smul_sub] }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub] }
      property := fun x ↦ by
        have hskew := _root_.LieModule.Cohomology.twoCochain_skew f.1 (p.dA.toLieDerivation x) x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, _root_.LieModule.Cohomology.twoCochain_alt,
          map_zero, zero_sub]
        rw [← hskew]; abel },
    { toFun := fun x ↦
        { toFun := fun v ↦
            p.dM (f.2.1 x v) - f.2.1 (p.dA.toLieDerivation x) v - f.2.1 x (p.dA.toLinearMap v)
          map_add' := fun _ _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ by simp [smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub] },
    { toFun := fun v ↦ p.dB (f.2.2 v) - f.2.2 (p.dA.toLinearMap v)
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp [smul_sub] } )

private theorem cochainTwoDerivActionFun_fst (p : CompatibleDerivPair rep)
    (f : TwoCochain R A V B M) (x y : A) :
    (cochainTwoDerivActionFun p f).1 x y =
      p.dB (f.1 x y) - f.1 (p.dA.toLieDerivation x) y - f.1 x (p.dA.toLieDerivation y) :=
  rfl

private theorem cochainTwoDerivActionFun_snd_fst (p : CompatibleDerivPair rep)
    (f : TwoCochain R A V B M) (x : A) (v : V) :
    (cochainTwoDerivActionFun p f).2.1 x v =
      p.dM (f.2.1 x v) - f.2.1 (p.dA.toLieDerivation x) v - f.2.1 x (p.dA.toLinearMap v) :=
  rfl

private theorem cochainTwoDerivActionFun_snd_snd (p : CompatibleDerivPair rep)
    (f : TwoCochain R A V B M) (v : V) :
    (cochainTwoDerivActionFun p f).2.2 v = p.dB (f.2.2 v) - f.2.2 (p.dA.toLinearMap v) :=
  rfl

/-- Action `Δ_p` of a compatible derivation pair `p` on degree-`2` cochains. -/
def cochainTwoDerivAction (p : CompatibleDerivPair rep) :
    TwoCochain R A V B M →ₗ[R] TwoCochain R A V B M where
  toFun := cochainTwoDerivActionFun p
  map_add' f g := twoCochain_ext
    (fun x y ↦ by
      simp only [cochainTwoDerivActionFun_fst, Prod.fst_add,
        _root_.LieModule.Cohomology.add_apply_apply, map_add]
      abel)
    (fun x v ↦ by
      simp only [cochainTwoDerivActionFun_snd_fst, Prod.snd_add, Prod.fst_add,
        LinearMap.add_apply, map_add]
      abel)
    (fun v ↦ by
      simp only [cochainTwoDerivActionFun_snd_snd, Prod.snd_add, LinearMap.add_apply, map_add]
      abel)
  map_smul' c f := twoCochain_ext
    (fun x y ↦ by
      simp only [cochainTwoDerivActionFun_fst, RingHom.id_apply, Prod.smul_fst,
        _root_.LieModule.Cohomology.smul_apply_apply, map_smul, smul_sub])
    (fun x v ↦ by
      simp only [cochainTwoDerivActionFun_snd_fst, RingHom.id_apply, Prod.smul_snd, Prod.smul_fst,
        LinearMap.smul_apply, map_smul, smul_sub])
    (fun v ↦ by
      simp only [cochainTwoDerivActionFun_snd_snd, RingHom.id_apply, Prod.smul_snd,
        LinearMap.smul_apply, map_smul, smul_sub])

@[simp]
theorem cochainTwoDerivAction_fst (p : CompatibleDerivPair rep) (f : TwoCochain R A V B M)
    (x y : A) :
    (cochainTwoDerivAction p f).1 x y =
      p.dB (f.1 x y) - f.1 (p.dA.toLieDerivation x) y - f.1 x (p.dA.toLieDerivation y) := by
  rfl

@[simp]
theorem cochainTwoDerivAction_snd_fst (p : CompatibleDerivPair rep) (f : TwoCochain R A V B M)
    (x : A) (v : V) :
    (cochainTwoDerivAction p f).2.1 x v =
      p.dM (f.2.1 x v) - f.2.1 (p.dA.toLieDerivation x) v - f.2.1 x (p.dA.toLinearMap v) := by
  rfl

@[simp]
theorem cochainTwoDerivAction_snd_snd (p : CompatibleDerivPair rep) (f : TwoCochain R A V B M)
    (v : V) :
    (cochainTwoDerivAction p f).2.2 v = p.dB (f.2.2 v) - f.2.2 (p.dA.toLinearMap v) := by
  rfl

theorem cochainTwoDerivAction_zero (f : TwoCochain R A V B M) :
    cochainTwoDerivAction (0 : CompatibleDerivPair rep) f = 0 := by
  refine twoCochain_ext (fun x y ↦ ?_) (fun x v ↦ ?_) (fun v ↦ ?_)
  · simp; rfl
  · simp
  · simp

theorem cochainTwoDerivAction_add (p q : CompatibleDerivPair rep) (f : TwoCochain R A V B M) :
    cochainTwoDerivAction (p + q) f =
      cochainTwoDerivAction p f + cochainTwoDerivAction q f := by
  refine twoCochain_ext (fun x y ↦ ?_) (fun x v ↦ ?_) (fun v ↦ ?_)
  · simp only [cochainTwoDerivAction_fst, CompatibleDerivPair.add_dB,
      CompatibleDerivPair.add_dA, LieAlgebra.RelRotaBaxter.Derivation.add_toLieDerivation,
      LieDerivation.add_apply, LinearMap.add_apply, map_add, Prod.fst_add,
      _root_.LieModule.Cohomology.add_apply_apply]; abel
  · simp only [cochainTwoDerivAction_snd_fst, CompatibleDerivPair.add_dM,
      CompatibleDerivPair.add_dA, LieAlgebra.RelRotaBaxter.Derivation.add_toLieDerivation,
      LieDerivation.add_apply, LieAlgebra.RelRotaBaxter.Derivation.add_toLinearMap,
      LinearMap.add_apply, map_add, Prod.snd_add, Prod.fst_add]; abel
  · simp only [cochainTwoDerivAction_snd_snd, CompatibleDerivPair.add_dB,
      CompatibleDerivPair.add_dA, LieAlgebra.RelRotaBaxter.Derivation.add_toLinearMap,
      LinearMap.add_apply, map_add, Prod.snd_add]; abel

theorem cochainTwoDerivAction_neg (p : CompatibleDerivPair rep) (f : TwoCochain R A V B M) :
    cochainTwoDerivAction (-p) f = -cochainTwoDerivAction p f := by
  refine twoCochain_ext (fun x y ↦ ?_) (fun x v ↦ ?_) (fun v ↦ ?_)
  · change (-p).dB (f.1 x y) - f.1 ((-p).dA.toLieDerivation x) y -
        f.1 x ((-p).dA.toLieDerivation y) = -(cochainTwoDerivAction p f).1 x y
    simp only [CompatibleDerivPair.neg_dB, CompatibleDerivPair.neg_dA,
      LieAlgebra.RelRotaBaxter.Derivation.neg_toLieDerivation, LieDerivation.neg_apply,
      LinearMap.neg_apply, map_neg, cochainTwoDerivAction_fst]; abel
  · simp only [cochainTwoDerivAction_snd_fst, CompatibleDerivPair.neg_dM,
      CompatibleDerivPair.neg_dA, LieAlgebra.RelRotaBaxter.Derivation.neg_toLieDerivation,
      LieDerivation.neg_apply, LieAlgebra.RelRotaBaxter.Derivation.neg_toLinearMap,
      LinearMap.neg_apply, map_neg, Prod.snd_neg, Prod.fst_neg]; abel
  · simp only [cochainTwoDerivAction_snd_snd, CompatibleDerivPair.neg_dB,
      CompatibleDerivPair.neg_dA, LieAlgebra.RelRotaBaxter.Derivation.neg_toLinearMap,
      LinearMap.neg_apply, map_neg, Prod.snd_neg]; abel

theorem cochainTwoDerivAction_sub (p q : CompatibleDerivPair rep) (f : TwoCochain R A V B M) :
    cochainTwoDerivAction (p - q) f =
      cochainTwoDerivAction p f - cochainTwoDerivAction q f := by
  rw [sub_eq_add_neg, cochainTwoDerivAction_add, cochainTwoDerivAction_neg, ← sub_eq_add_neg]

theorem cochainTwoDerivAction_smul [LieModule R A V] (c : R) (p : CompatibleDerivPair rep)
    (f : TwoCochain R A V B M) :
    cochainTwoDerivAction (c • p) f = c • cochainTwoDerivAction p f := by
  refine twoCochain_ext (fun x y ↦ ?_) (fun x v ↦ ?_) (fun v ↦ ?_)
  · change (c • p).dB (f.1 x y) - f.1 ((c • p).dA.toLieDerivation x) y -
        f.1 x ((c • p).dA.toLieDerivation y) = c • (cochainTwoDerivAction p f).1 x y
    simp only [CompatibleDerivPair.smul_dB, CompatibleDerivPair.smul_dA,
      LieAlgebra.RelRotaBaxter.Derivation.smul_toLieDerivation, LieDerivation.smul_apply,
      LinearMap.smul_apply, map_smul, cochainTwoDerivAction_fst, smul_sub]
  · simp only [cochainTwoDerivAction_snd_fst, CompatibleDerivPair.smul_dM,
      CompatibleDerivPair.smul_dA, LieAlgebra.RelRotaBaxter.Derivation.smul_toLieDerivation,
      LieDerivation.smul_apply, LieAlgebra.RelRotaBaxter.Derivation.smul_toLinearMap,
      LinearMap.smul_apply, map_smul, Prod.smul_snd, Prod.smul_fst, smul_sub]
  · simp only [cochainTwoDerivAction_snd_snd, CompatibleDerivPair.smul_dB,
      CompatibleDerivPair.smul_dA, LieAlgebra.RelRotaBaxter.Derivation.smul_toLinearMap,
      LinearMap.smul_apply, map_smul, Prod.smul_snd, smul_sub]

theorem cochainTwoDerivAction_lie (p q : CompatibleDerivPair rep) (f : TwoCochain R A V B M) :
    cochainTwoDerivAction ⁅p, q⁆ f =
      cochainTwoDerivAction p (cochainTwoDerivAction q f) -
        cochainTwoDerivAction q (cochainTwoDerivAction p f) := by
  refine twoCochain_ext (fun x y ↦ ?_) (fun x v ↦ ?_) (fun v ↦ ?_)
  · change ⁅p, q⁆.dB (f.1 x y) - f.1 (⁅p, q⁆.dA.toLieDerivation x) y -
        f.1 x (⁅p, q⁆.dA.toLieDerivation y) =
      (cochainTwoDerivAction p (cochainTwoDerivAction q f)).1 x y -
        (cochainTwoDerivAction q (cochainTwoDerivAction p f)).1 x y
    simp only [CompatibleDerivPair.lie_dB, CompatibleDerivPair.lie_dA,
      LieAlgebra.RelRotaBaxter.Derivation.lie_toLieDerivation, LieDerivation.lie_apply,
      Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, cochainTwoDerivAction_fst]
    abel
  · change ⁅p, q⁆.dM (f.2.1 x v) - f.2.1 (⁅p, q⁆.dA.toLieDerivation x) v -
        f.2.1 x (⁅p, q⁆.dA.toLinearMap v) =
      (cochainTwoDerivAction p (cochainTwoDerivAction q f)).2.1 x v -
        (cochainTwoDerivAction q (cochainTwoDerivAction p f)).2.1 x v
    simp only [CompatibleDerivPair.lie_dM, CompatibleDerivPair.lie_dA,
      LieAlgebra.RelRotaBaxter.Derivation.lie_toLieDerivation, LieDerivation.lie_apply,
      LieAlgebra.RelRotaBaxter.Derivation.lie_toLinearMap, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp, map_sub, cochainTwoDerivAction_snd_fst]
    abel
  · change ⁅p, q⁆.dB (f.2.2 v) - f.2.2 (⁅p, q⁆.dA.toLinearMap v) =
      (cochainTwoDerivAction p (cochainTwoDerivAction q f)).2.2 v -
        (cochainTwoDerivAction q (cochainTwoDerivAction p f)).2.2 v
    simp only [CompatibleDerivPair.lie_dB, CompatibleDerivPair.lie_dA,
      LieAlgebra.RelRotaBaxter.Derivation.lie_toLinearMap, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp, map_sub, cochainTwoDerivAction_snd_snd]
    abel

/-- `cochainTwoDerivAction` intertwines the degree-`1` differential `d12` with
`cochainOneDerivAction`. -/
theorem cochainTwoDerivAction_d12 [LieModule R A V] (p : CompatibleDerivPair rep)
    (φ : OneCochain R A V B M) :
    cochainTwoDerivAction p (d12 rep φ) = d12 rep (cochainOneDerivAction p φ) := by
  refine twoCochain_ext (fun x y ↦ ?_) (fun x v ↦ ?_) (fun v ↦ ?_)
  · simp only [cochainTwoDerivAction_fst, d12_fst_apply, cochainOneDerivAction_fst, map_sub,
      map_add, p.bd2, p.dA.toLieDerivation.apply_lie_eq_add]
    abel
  · simp only [cochainTwoDerivAction_snd_fst, d12_snd_fst_apply, cochainOneDerivAction_fst,
      cochainOneDerivAction_snd, map_sub, map_add, map_neg, p.bd1, p.bd3, p.dA.map_lie_mod]
    abel
  · simp only [cochainTwoDerivAction_snd_snd, d12_snd_snd_apply, cochainOneDerivAction_fst,
      cochainOneDerivAction_snd, map_sub, map_add, map_neg, p.bd4, p.dA.map_op]
    abel

private lemma cocycle_deriv_b_aux {G : Type*} [AddCommGroup G]
    {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6 : G}
    (ha : a1 + a2 - a3 - a4 - a5 + a6 = 0) (hb : b1 + b2 - b3 - b4 - b5 + b6 = 0)
    (hc : c1 + c2 - c3 - c4 - c5 + c6 = 0) (hd : d1 + d2 - d3 - d4 - d5 + d6 = 0) :
    (a1 - b1 - c1 - d1) + (a2 - d2 - b2 - c2) - (a3 - c3 - b3 - d3) -
      (a4 - b4 - c4 - d4) - (a5 - c5 - d5 - b5) + (a6 - b6 - d6 - c6) = 0 := by
  have h : (a1 - b1 - c1 - d1) + (a2 - d2 - b2 - c2) - (a3 - c3 - b3 - d3) -
      (a4 - b4 - c4 - d4) - (a5 - c5 - d5 - b5) + (a6 - b6 - d6 - c6) =
      (a1 + a2 - a3 - a4 - a5 + a6) - (b1 + b2 - b3 - b4 - b5 + b6) -
      (c1 + c2 - c3 - c4 - c5 + c6) - (d1 + d2 - d3 - d4 - d5 + d6) := by abel
  rw [h, ha, hb, hc, hd]; abel

private lemma cocycle_deriv_m_aux {G : Type*} [AddCommGroup G]
    {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6 : G}
    (ha : -a1 + a2 + a3 - a4 + a5 - a6 = 0) (hb : -b1 + b2 + b3 - b4 + b5 - b6 = 0)
    (hc : -c1 + c2 + c3 - c4 + c5 - c6 = 0) (hd : -d1 + d2 + d3 - d4 + d5 - d6 = 0) :
    -(a1 - b1 - c1 - d1) + (a2 - b2 - c2 - d2) + (a3 - b3 - c3 - d3) -
      (a4 - c4 - b4 - d4) + (a5 - b5 - c5 - d5) - (a6 - c6 - b6 - d6) = 0 := by
  have h : -(a1 - b1 - c1 - d1) + (a2 - b2 - c2 - d2) + (a3 - b3 - c3 - d3) -
      (a4 - c4 - b4 - d4) + (a5 - b5 - c5 - d5) - (a6 - c6 - b6 - d6) =
      (-a1 + a2 + a3 - a4 + a5 - a6) - (-b1 + b2 + b3 - b4 + b5 - b6) -
      (-c1 + c2 + c3 - c4 + c5 - c6) - (-d1 + d2 + d3 - d4 + d5 - d6) := by abel
  rw [h, ha, hb, hc, hd]; abel

private lemma cocycle_deriv_v_aux {G : Type*} [AddCommGroup G]
    {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 : G}
    (ha : a1 - a2 - a3 - a4 + a5 - a6 = 0) (hb : b1 - b2 - b3 - b4 + b5 - b6 = 0)
    (hc : c1 - c2 - c3 - c4 + c5 - c6 = 0) :
    (a1 - b1 - c1) - (a2 - c2 - b2) - (a3 - b3 - c3) -
      (a4 - b4 - c4) + (a5 - b5 - c5) - (a6 - b6 - c6) = 0 := by
  have h : (a1 - b1 - c1) - (a2 - c2 - b2) - (a3 - b3 - c3) -
      (a4 - b4 - c4) + (a5 - b5 - c5) - (a6 - b6 - c6) =
      (a1 - a2 - a3 - a4 + a5 - a6) - (b1 - b2 - b3 - b4 + b5 - b6) -
      (c1 - c2 - c3 - c4 + c5 - c6) := by abel
  rw [h, ha, hb, hc]; abel

/-- `cochainTwoDerivAction` preserves the `IsTwoCocycle` predicate. -/
theorem isTwoCocycle_cochainTwoDerivAction (p : CompatibleDerivPair rep)
    {f : TwoCochain R A V B M} (hf : IsTwoCocycle rep f) :
    IsTwoCocycle rep (cochainTwoDerivAction p f) := by
  rcases (isTwoCocycle_def rep f).mp hf with ⟨h1, h2, h3⟩
  let dA := p.dA.toLieDerivation
  let dV := p.dA.toLinearMap
  refine (isTwoCocycle_def rep (cochainTwoDerivAction p f)).mpr ⟨fun x y z ↦ ?_, fun x y v ↦ ?_,
    fun v₁ v₂ ↦ ?_⟩
  · have hrho (a u w : A) : rep.rhoB a ((cochainTwoDerivAction p f).1 u w) =
        p.dB (rep.rhoB a (f.1 u w)) - rep.rhoB (dA a) (f.1 u w) -
          rep.rhoB a (f.1 (dA u) w) - rep.rhoB a (f.1 u (dA w)) := by
      rw [cochainTwoDerivAction_fst, map_sub, map_sub, p.bd2]; abel
    have hbr (u w t : A) : (cochainTwoDerivAction p f).1 ⁅u, w⁆ t =
        p.dB (f.1 ⁅u, w⁆ t) - f.1 ⁅dA u, w⁆ t - f.1 ⁅u, dA w⁆ t - f.1 ⁅u, w⁆ (dA t) := by
      rw [cochainTwoDerivAction_fst, dA.apply_lie_eq_add, map_add, LinearMap.add_apply]; abel
    rw [hrho x y z, hrho z x y, hrho y x z, hbr x y z, hbr y z x, hbr x z y]
    exact cocycle_deriv_b_aux
      (by simpa only [map_add, map_sub, map_zero] using congrArg p.dB (h1 x y z))
      (h1 (dA x) y z) (h1 x (dA y) z) (h1 x y (dA z))
  · have hm1 (u w : A) (t : V) : (cochainTwoDerivAction p f).2.1 ⁅u, w⁆ t =
        p.dM (f.2.1 ⁅u, w⁆ t) - f.2.1 ⁅dA u, w⁆ t - f.2.1 ⁅u, dA w⁆ t - f.2.1 ⁅u, w⁆ (dV t) := by
      rw [cochainTwoDerivAction_snd_fst, dA.apply_lie_eq_add, map_add, LinearMap.add_apply]; abel
    have hmu (t : V) (u w : A) : rep.mu t ((cochainTwoDerivAction p f).1 u w) =
        p.dM (rep.mu t (f.1 u w)) - rep.mu t (f.1 (dA u) w) - rep.mu t (f.1 u (dA w)) -
          rep.mu (dV t) (f.1 u w) := by
      rw [cochainTwoDerivAction_fst, map_sub, map_sub, p.bd3]; abel
    have hrm (u w : A) (t : V) : rep.rhoM u ((cochainTwoDerivAction p f).2.1 w t) =
        p.dM (rep.rhoM u (f.2.1 w t)) - rep.rhoM (dA u) (f.2.1 w t) -
          rep.rhoM u (f.2.1 (dA w) t) - rep.rhoM u (f.2.1 w (dV t)) := by
      rw [cochainTwoDerivAction_snd_fst, map_sub, map_sub, p.bd1]; abel
    have hm2 (u w : A) (t : V) : (cochainTwoDerivAction p f).2.1 u ⁅w, t⁆ =
        p.dM (f.2.1 u ⁅w, t⁆) - f.2.1 (dA u) ⁅w, t⁆ - f.2.1 u ⁅dA w, t⁆ - f.2.1 u ⁅w, dV t⁆ := by
      rw [cochainTwoDerivAction_snd_fst, p.dA.map_lie_mod, map_add]; abel
    rw [hm1 x y v, hmu v x y, hrm x y v, hrm y x v, hm2 x y v, hm2 y x v]
    exact cocycle_deriv_m_aux
      (by simpa only [map_add, map_sub, map_neg, map_zero] using congrArg p.dM (h2 x y v))
      (h2 (dA x) y v) (h2 x (dA y) v) (h2 x y (dV v))
  · have hrb (u w : V) : rep.rhoB (T u) ((cochainTwoDerivAction p f).2.2 w) =
        p.dB (rep.rhoB (T u) (f.2.2 w)) - rep.rhoB (T (dV u)) (f.2.2 w) -
          rep.rhoB (T u) (f.2.2 (dV w)) := by
      rw [cochainTwoDerivAction_snd_snd, map_sub, p.bd2, p.dA.map_op]; abel
    have hSmu : S (rep.mu v₁ ((cochainTwoDerivAction p f).2.2 v₂) -
          rep.mu v₂ ((cochainTwoDerivAction p f).2.2 v₁)) =
        p.dB (S (rep.mu v₁ (f.2.2 v₂) - rep.mu v₂ (f.2.2 v₁))) -
          S (rep.mu (dV v₁) (f.2.2 v₂) - rep.mu v₂ (f.2.2 (dV v₁))) -
          S (rep.mu v₁ (f.2.2 (dV v₂)) - rep.mu (dV v₂) (f.2.2 v₁)) := by
      simp only [cochainTwoDerivAction_snd_snd, map_sub, p.bd4, p.bd3, map_add]; abel
    have hth : (cochainTwoDerivAction p f).2.2 (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) =
        p.dB (f.2.2 (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆)) - f.2.2 (⁅T (dV v₁), v₂⁆ - ⁅T v₂, dV v₁⁆) -
          f.2.2 (⁅T v₁, dV v₂⁆ - ⁅T (dV v₂), v₁⁆) := by
      dsimp only [dV]
      simp only [cochainTwoDerivAction_snd_snd, map_sub, p.dA.map_lie_mod, p.dA.map_op,
        map_add]; abel
    have hfB : (cochainTwoDerivAction p f).1 (T v₁) (T v₂) =
        p.dB (f.1 (T v₁) (T v₂)) - f.1 (T (dV v₁)) (T v₂) - f.1 (T v₁) (T (dV v₂)) := by
      rw [cochainTwoDerivAction_fst, p.dA.map_op, p.dA.map_op]
    have hSfM : S ((cochainTwoDerivAction p f).2.1 (T v₁) v₂ -
          (cochainTwoDerivAction p f).2.1 (T v₂) v₁) =
        p.dB (S (f.2.1 (T v₁) v₂ - f.2.1 (T v₂) v₁)) -
          S (f.2.1 (T (dV v₁)) v₂ - f.2.1 (T v₂) (dV v₁)) -
          S (f.2.1 (T v₁) (dV v₂) - f.2.1 (T (dV v₂)) v₁) := by
      dsimp only [dV]
      simp only [cochainTwoDerivAction_snd_fst, map_sub, p.bd4, p.dA.map_op]; abel
    rw [hrb v₁ v₂, hrb v₂ v₁, hSmu, hth, hfB, hSfM]
    exact cocycle_deriv_v_aux
      (by simpa only [map_add, map_sub, map_zero] using congrArg p.dB (h3 v₁ v₂))
      (h3 (dV v₁) v₂) (h3 v₁ (dV v₂))

/-- `cochainTwoDerivAction` preserves the `2`-cocycle submodule `twoCocycle rep`. -/
theorem cochainTwoDerivAction_mem_twoCocycle [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (p : CompatibleDerivPair rep) {f : TwoCochain R A V B M} (hf : f ∈ twoCocycle rep) :
    cochainTwoDerivAction p f ∈ twoCocycle rep :=
  (mem_twoCocycle_iff rep).mpr
    (isTwoCocycle_cochainTwoDerivAction p ((mem_twoCocycle_iff rep).mp hf))

/-- Lie algebra action of `CompatibleDerivPair rep` on the `2`-cocycle submodule `twoCocycle rep`.
-/
def twoCocycleDerivAction [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    CompatibleDerivPair rep →ₗ⁅R⁆ Module.End R (twoCocycle rep) where
  toFun p :=
    ((cochainTwoDerivAction p).comp (twoCocycle rep).subtype).codRestrict (twoCocycle rep)
      (fun c ↦ cochainTwoDerivAction_mem_twoCocycle p c.2)
  map_add' p q := LinearMap.ext fun c ↦ Subtype.ext (cochainTwoDerivAction_add p q c.1)
  map_smul' r p := LinearMap.ext fun c ↦ Subtype.ext (cochainTwoDerivAction_smul r p c.1)
  map_lie' {p q} := LinearMap.ext fun c ↦ Subtype.ext <| by
    change cochainTwoDerivAction ⁅p, q⁆ c.1 =
      cochainTwoDerivAction p (cochainTwoDerivAction q c.1) -
        cochainTwoDerivAction q (cochainTwoDerivAction p c.1)
    exact cochainTwoDerivAction_lie p q c.1

@[simp]
theorem coe_twoCocycleDerivAction [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (p : CompatibleDerivPair rep) (c : twoCocycle rep) :
    (twoCocycleDerivAction rep p c : TwoCochain R A V B M) =
      cochainTwoDerivAction p (c : TwoCochain R A V B M) := by
  rfl

@[simp]
theorem twoCocycleDerivAction_d12Cocycle [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (p : CompatibleDerivPair rep) (φ : OneCochain R A V B M) :
    twoCocycleDerivAction rep p (d12Cocycle rep φ) =
      d12Cocycle rep (cochainOneDerivAction p φ) := by
  refine Subtype.ext ?_
  rw [coe_twoCocycleDerivAction, coe_d12Cocycle, coe_d12Cocycle, cochainTwoDerivAction_d12]

private def cohomologyDerivActionFun [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (p : CompatibleDerivPair rep) : Module.End R (secondCohomology rep) :=
  secondCohomologyLift rep ((secondCohomologyMk rep).comp (twoCocycleDerivAction rep p))
    (fun ψ ↦ by
      simp only [LinearMap.comp_apply, twoCocycleDerivAction_d12Cocycle,
        secondCohomologyMk_d12Cocycle])

private theorem cohomologyDerivActionFun_mk [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (p : CompatibleDerivPair rep) (c : twoCocycle rep) :
    cohomologyDerivActionFun rep p (secondCohomologyMk rep c) =
      secondCohomologyMk rep (twoCocycleDerivAction rep p c) :=
  secondCohomologyLift_mk rep _ _ c

/-- Lie algebra action `Δ : 𝔤(𝒜, ℬ) →ₗ⁅R⁆ gl(ℋ²(𝒜, ℬ))` of compatible derivation pairs on
second cohomology. -/
def cohomologyDerivAction [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    CompatibleDerivPair rep →ₗ⁅R⁆ Module.End R (secondCohomology rep) where
  toFun p := cohomologyDerivActionFun rep p
  map_add' p q := secondCohomology_hom_ext rep fun c ↦ by
    simp only [LinearMap.add_apply, cohomologyDerivActionFun_mk, map_add]
  map_smul' r p := secondCohomology_hom_ext rep fun c ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, cohomologyDerivActionFun_mk, map_smul]
  map_lie' {p q} := secondCohomology_hom_ext rep fun c ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, cohomologyDerivActionFun_mk,
      LieHom.map_lie, map_sub]

@[simp]
theorem cohomologyDerivAction_mk [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (p : CompatibleDerivPair rep) (c : twoCocycle rep) :
    cohomologyDerivAction rep p (secondCohomologyMk rep c) =
      secondCohomologyMk rep (twoCocycleDerivAction rep p c) :=
  cohomologyDerivActionFun_mk rep p c

end CohomologyAction

end Papers.arxiv_2404_02752
