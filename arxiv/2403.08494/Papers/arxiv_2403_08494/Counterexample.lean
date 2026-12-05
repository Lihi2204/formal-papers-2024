module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio J. Calderón Martín and José M. Sánchez Delgado, "On the Structure of Graded Lie
Superalgebras", arXiv:2403.08494 (v1, 2024-03-13; DOI 10.1142/S0217732312501428),
https://arxiv.org/abs/2403.08494. Original paper copyright (c) 2012/2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2403.08494/README.md. -/

public import Papers.arxiv_2403_08494.Structure
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinate-Fiber Gradings, Class-`(2)` Model, and Disconnected-Support Counterexample

This module constructs coordinate-fiber direct-sum gradings on `ι → K`, componentwise direct-product
Lie superalgebras on `(ι₁ ⊕ ι₂) → K`, and two explicit finite-dimensional group-graded Lie
superalgebras over `ℚ`:

1. A `3`-dimensional non-gr-simple Lie superalgebra (`SmallModel`, class `(2)` of
   `\label{cardinal2}`), graded by `Multiplicative (ZMod 2)` with `1`-element `G`-support.
2. The `6`-dimensional direct product `SmallModel × SmallModel` on `(Fin 3 ⊕ Fin 3) → ℚ`, graded by
   `Multiplicative (ZMod 2 × ZMod 2)`, which satisfies all standing and local hypotheses of the
   un-repaired statement of `\label{cardinal2}` (including `(support 𝔏).encard = 2`, centerlessness,
   maximal length, `Σ_G`-multiplicativity, and `𝔏 1 = ∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]`) while refuting its
   un-repaired four-way disjunction because its `G`-support `{g₁, g₂}` is disconnected (documented
   in `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2403_08494.coordSubspace`,
  `Papers.arxiv_2403_08494.coordProj`,
  `Papers.arxiv_2403_08494.instDecompositionCoordSubspace`: coordinate-fiber direct-sum
  gradings on `ι → K`.
- `Papers.arxiv_2403_08494.sumBilinearMap`,
  `Papers.arxiv_2403_08494.sumLieSuperalgebra`,
  `Papers.arxiv_2403_08494.sumProdGroupDeg`: componentwise direct-product Lie superalgebras
  and product group gradings on `(ι₁ ⊕ ι₂) → K`.
- `Papers.arxiv_2403_08494.smallModelParity`,
  `Papers.arxiv_2403_08494.smallModelGrading`,
  `Papers.arxiv_2403_08494.smallModelLieSuperalgebra`,
  `Papers.arxiv_2403_08494.isSmallSupportTypeTwo_smallModel`: the `3`-dimensional class-`(2)`
  model.
- `Papers.arxiv_2403_08494.counterexampleParity`,
  `Papers.arxiv_2403_08494.counterexampleGrading`,
  `Papers.arxiv_2403_08494.counterexample_cardinal2_disconnected`: disproof of the un-repaired
  `\label{cardinal2}` without `Σ_G`-connectedness.

## Source correspondence

- `main.tex` (`arXiv:2403.08494v1`), Section 3: `\label{cardinal2}`
  (class `(2)` model and disconnected-support counterexample; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2403_08494

open Superalgebra

/-! ### Coordinate-fiber gradings on `ι → K` -/

section CoordSubspaceDef

variable {ι γ : Type*}

/-- For a degree assignment `d : ι → γ`, `coordSubspace K d g` is the subspace of `ι → K` supported
on coordinates `{a : ι | d a = g}`. -/
def coordSubspace (K : Type*) [Semiring K] (d : ι → γ) (g : γ) : Submodule K (ι → K) where
  carrier := {x : ι → K | ∀ a : ι, d a ≠ g → x a = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hx hy a ha ↦ by simp [hx a ha, hy a ha]
  smul_mem' := fun r x hx a ha ↦ by simp [hx a ha]

end CoordSubspaceDef

section CoordSubspaceBasic

variable {K ι γ : Type*} [Semiring K]

@[simp, grind =]
theorem mem_coordSubspace_iff {d : ι → γ} {g : γ} {x : ι → K} :
    x ∈ coordSubspace K d g ↔ ∀ a : ι, d a ≠ g → x a = 0 :=
  Iff.rfl

/-- If no coordinate has degree `g`, then `coordSubspace K d g = ⊥`. -/
theorem coordSubspace_eq_bot_of_forall_ne {d : ι → γ} {g : γ} (h : ∀ a : ι, d a ≠ g) :
    coordSubspace K d g = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext a
  exact hx a (h a)

/-- Intersection of two coordinate-fiber subspaces equals the coordinate-fiber subspace of the pair
map `a ↦ (d₁ a, d₂ a)`. -/
theorem coordSubspace_inf_eq {γ₂ : Type*} (d₁ : ι → γ) (d₂ : ι → γ₂) (g₁ : γ) (g₂ : γ₂) :
    coordSubspace K d₁ g₁ ⊓ coordSubspace K d₂ g₂ =
      coordSubspace K (fun a ↦ (d₁ a, d₂ a)) (g₁, g₂) := by
  ext x
  simp only [Submodule.mem_inf, mem_coordSubspace_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ a hne
    by_cases ha1 : d₁ a = g₁
    · exact h₂ a fun ha2 ↦ hne (Prod.ext ha1 ha2)
    · exact h₁ a ha1
  · intro h
    exact ⟨fun a ha1 ↦ h a fun hp ↦ ha1 (congrArg Prod.fst hp),
      fun a ha2 ↦ h a fun hp ↦ ha2 (congrArg Prod.snd hp)⟩

end CoordSubspaceBasic

section CoordProj

variable {ι γ : Type*} [DecidableEq γ]

/-- Coordinate projection onto `coordSubspace K d g`. -/
def coordProj (K : Type*) [Semiring K] (d : ι → γ) (g : γ) :
    (ι → K) →ₗ[K] ↥(coordSubspace K d g) where
  toFun x :=
    ⟨fun a ↦ if d a = g then x a else 0,
      fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ (ha h).elim⟩
  map_add' x y := Subtype.ext <| funext fun a ↦ by dsimp; split_ifs <;> simp
  map_smul' r x := Subtype.ext <| funext fun a ↦ by dsimp; split_ifs <;> simp

@[simp, grind =]
theorem coe_coordProj_apply {K : Type*} [Semiring K] (d : ι → γ) (g : γ) (x : ι → K) (a : ι) :
    (coordProj K d g x : ι → K) a = if d a = g then x a else 0 :=
  rfl

end CoordProj

section CoordDecomposition

variable {ι γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Internal direct-sum decomposition of `ι → K` along `coordSubspace K d`. -/
@[instance_reducible]
instance instDecompositionCoordSubspace (K : Type*) [Field K] (d : ι → γ) :
    DirectSum.Decomposition (coordSubspace K d) :=
  DirectSum.Decomposition.ofLinearMap (coordSubspace K d)
    (∑ g : γ, (DirectSum.lof K γ (fun h ↦ ↥(coordSubspace K d h)) g).comp (coordProj K d g))
    (LinearMap.ext fun x ↦ funext fun a ↦ by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, Finset.sum_apply, coe_coordProj_apply]
      rw [Finset.sum_eq_single (d a)]
      · simp
      · intro g _ hne; exact ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim
      · intro hnot; exact absurd (Finset.mem_univ (d a)) hnot)
    (DirectSum.linearMap_ext K fun g₀ ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.sum_apply,
        LinearMap.id_apply]
      rw [Finset.sum_eq_single g₀]
      · refine congrArg (DirectSum.lof K γ (fun h ↦ ↥(coordSubspace K d h)) g₀) (Subtype.ext ?_)
        funext a
        change (if d a = g₀ then (y : ι → K) a else 0) = (y : ι → K) a
        by_cases hda : d a = g₀
        · simp [hda]
        · simp [hda, y.2 a hda]
      · intro g _ hne
        suffices coordProj K d g (y : ι → K) = 0 by simp [this]
        refine Subtype.ext (funext fun a ↦ ?_)
        change (if d a = g then (y : ι → K) a else 0) = 0
        by_cases hda : d a = g
        · simp [hda, y.2 a (hda ▸ hne)]
        · simp [hda]
      · intro hnot; exact absurd (Finset.mem_univ g₀) hnot)

/-- Under `instDecompositionCoordSubspace`, `DirectSum.decompose` on `coordSubspace K d` acts as
`coordProj K d g`. -/
@[simp]
theorem decompose_coordSubspace_apply {K : Type*} [Field K] (d : ι → γ) (x : ι → K) (g : γ) :
    DirectSum.decompose (coordSubspace K d) x g = coordProj K d g x := by
  have hsum : x = ∑ h : γ, (coordProj K d h x : ι → K) := by
    ext a
    simp only [Finset.sum_apply, coe_coordProj_apply]
    rw [Finset.sum_eq_single (d a)]
    · simp
    · intro h _ hne
      exact ite_eq_right_iff.mpr fun heq ↦ (hne heq.symm).elim
    · intro hnot; exact absurd (Finset.mem_univ (d a)) hnot
  conv_lhs => rw [hsum]
  rw [DirectSum.decompose_sum, DirectSum.sum_apply]
  rw [Finset.sum_eq_single g]
  · exact Subtype.ext (DirectSum.decompose_of_mem_same (coordSubspace K d) (coordProj K d g x).2)
  · intro h _ hne
    exact Subtype.ext (DirectSum.decompose_of_mem_ne (coordSubspace K d) (coordProj K d h x).2 hne)
  · intro hnot; exact absurd (Finset.mem_univ g) hnot

end CoordDecomposition

section CoordGradedSubmodule

variable {K ι γ : Type*} [Field K]

/-- Every coordinate-fiber grading `(coordSubspace K p, coordSubspace K d)` has compatible
`ZMod 2`-graded pieces (`Superalgebra.IsGradedSubmodule`). -/
theorem isGradedSubmodule_coordSubspace (p : ι → ZMod 2) (d : ι → γ) (g : γ) :
    Superalgebra.IsGradedSubmodule (coordSubspace K p) (coordSubspace K d g) := by
  intro i x hx a ha
  change ((DirectSum.decompose (coordSubspace K p) x i : ↥(coordSubspace K p i)) : ι → K) a = 0
  rw [decompose_coordSubspace_apply p x i, coe_coordProj_apply]
  split_ifs
  · exact hx a ha
  · rfl

end CoordGradedSubmodule

section CoordRank

variable {K ι γ : Type*} [Field K]

/-- Standard basis vector `Pi.single a c` belongs to `coordSubspace K d (d a)`. -/
theorem single_mem_coordSubspace [DecidableEq ι] (d : ι → γ) (a : ι) (c : K) :
    Pi.single a c ∈ coordSubspace K d (d a) := by
  intro b hb
  have hne : b ≠ a := fun heq ↦ hb (heq ▸ rfl)
  exact Pi.single_eq_of_ne hne _

/-- If `coordSubspace K d g` has a coordinate `a₀` with `d a₀ = g`, then
`coordSubspace K d g ≠ ⊥`. -/
theorem coordSubspace_ne_bot_of_eq {d : ι → γ} {g : γ} (a₀ : ι) (ha₀ : d a₀ = g) :
    coordSubspace K d g ≠ ⊥ := by
  classical
  intro hb
  have hm : (Pi.single a₀ (1 : K) : ι → K) ∈ coordSubspace K d g :=
    ha₀ ▸ single_mem_coordSubspace d a₀ 1
  rw [hb] at hm
  have h0 : (Pi.single a₀ (1 : K) : ι → K) = 0 := (Submodule.mem_bot K).mp hm
  have h1 : (1 : K) = 0 := by simpa using congrFun h0 a₀
  exact one_ne_zero h1

/-- Every subspace of a finite coordinate space `ι → K` is finite-dimensional, and
`coordSubspace K d g` has `finrank ≤ 1` whenever at most one index `a` satisfies `d a = g`. -/
theorem finite_and_finrank_coordSubspace_le_one [Finite ι] {d : ι → γ} {g : γ}
    (huniq : ∀ a b : ι, d a = g → d b = g → a = b) :
    Module.Finite K ↥(coordSubspace K d g) ∧
      Module.finrank K ↥(coordSubspace K d g) ≤ 1 := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨inferInstance, ?_⟩
  by_cases hex : ∃ a₀ : ι, d a₀ = g
  · rcases hex with ⟨a₀, ha₀⟩
    let v : ↥(coordSubspace K d g) := ⟨Pi.single a₀ 1, ha₀ ▸ single_mem_coordSubspace d a₀ 1⟩
    let e : K ≃ₗ[K] ↥(coordSubspace K d g) :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton K ↥(coordSubspace K d g) v)
        ⟨fun r s hrs ↦ by
          have hval := congrFun (congrArg Subtype.val hrs) a₀
          simpa [v] using hval,
         fun x ↦ ⟨(x : ι → K) a₀, Subtype.ext (funext fun b ↦ by
          by_cases hb : b = a₀
          · subst hb; simp [v]
          · have hdb : d b ≠ g := fun heq ↦ hb (huniq b a₀ heq ha₀)
            simp [v, Pi.single_eq_of_ne hb, x.2 b hdb])⟩⟩
    rw [← e.finrank_eq, Module.finrank_self]
  · push Not at hex
    rw [coordSubspace_eq_bot_of_forall_ne hex, finrank_bot]
    exact Nat.zero_le 1

end CoordRank

/-! ### Sum-indexed coordinate products `(ι₁ ⊕ ι₂) → K` -/

section SumCoord

variable {K ι₁ ι₂ : Type*} [CommRing K]

/-- Direct-sum bilinear map on `(ι₁ ⊕ ι₂) → K` induced by bilinear maps on `ι₁ → K` and
`ι₂ → K`. -/
def sumBilinearMap (B₁ : (ι₁ → K) →ₗ[K] (ι₁ → K) →ₗ[K] (ι₁ → K))
    (B₂ : (ι₂ → K) →ₗ[K] (ι₂ → K) →ₗ[K] (ι₂ → K)) :
    (ι₁ ⊕ ι₂ → K) →ₗ[K] (ι₁ ⊕ ι₂ → K) →ₗ[K] (ι₁ ⊕ ι₂ → K) :=
  LinearMap.mk₂ K
    (fun x y ↦ Sum.elim (B₁ (x ∘ Sum.inl) (y ∘ Sum.inl)) (B₂ (x ∘ Sum.inr) (y ∘ Sum.inr)))
    (fun x y z ↦ by
      ext (a | b) <;>
        simp [show (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl,
          show (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr from rfl])
    (fun r x y ↦ by
      ext (a | b) <;>
        simp [show (r • x) ∘ Sum.inl = r • (x ∘ Sum.inl) from rfl,
          show (r • x) ∘ Sum.inr = r • (x ∘ Sum.inr) from rfl])
    (fun x y z ↦ by
      ext (a | b) <;>
        simp [show (y + z) ∘ Sum.inl = y ∘ Sum.inl + z ∘ Sum.inl from rfl,
          show (y + z) ∘ Sum.inr = y ∘ Sum.inr + z ∘ Sum.inr from rfl])
    (fun r x y ↦ by
      ext (a | b) <;>
        simp [show (r • y) ∘ Sum.inl = r • (y ∘ Sum.inl) from rfl,
          show (r • y) ∘ Sum.inr = r • (y ∘ Sum.inr) from rfl])

@[simp]
theorem sumBilinearMap_inl (B₁ : (ι₁ → K) →ₗ[K] (ι₁ → K) →ₗ[K] (ι₁ → K))
    (B₂ : (ι₂ → K) →ₗ[K] (ι₂ → K) →ₗ[K] (ι₂ → K))
    (x y : ι₁ ⊕ ι₂ → K) (a : ι₁) :
    sumBilinearMap B₁ B₂ x y (Sum.inl a) = B₁ (x ∘ Sum.inl) (y ∘ Sum.inl) a :=
  rfl

@[simp]
theorem sumBilinearMap_inr (B₁ : (ι₁ → K) →ₗ[K] (ι₁ → K) →ₗ[K] (ι₁ → K))
    (B₂ : (ι₂ → K) →ₗ[K] (ι₂ → K) →ₗ[K] (ι₂ → K))
    (x y : ι₁ ⊕ ι₂ → K) (b : ι₂) :
    sumBilinearMap B₁ B₂ x y (Sum.inr b) = B₂ (x ∘ Sum.inr) (y ∘ Sum.inr) b :=
  rfl

@[simp]
theorem sumBilinearMap_comp_inl (B₁ : (ι₁ → K) →ₗ[K] (ι₁ → K) →ₗ[K] (ι₁ → K))
    (B₂ : (ι₂ → K) →ₗ[K] (ι₂ → K) →ₗ[K] (ι₂ → K))
    (x y : ι₁ ⊕ ι₂ → K) :
    sumBilinearMap B₁ B₂ x y ∘ Sum.inl = B₁ (x ∘ Sum.inl) (y ∘ Sum.inl) :=
  rfl

@[simp]
theorem sumBilinearMap_comp_inr (B₁ : (ι₁ → K) →ₗ[K] (ι₁ → K) →ₗ[K] (ι₁ → K))
    (B₂ : (ι₂ → K) →ₗ[K] (ι₂ → K) →ₗ[K] (ι₂ → K))
    (x y : ι₁ ⊕ ι₂ → K) :
    sumBilinearMap B₁ B₂ x y ∘ Sum.inr = B₂ (x ∘ Sum.inr) (y ∘ Sum.inr) :=
  rfl

end SumCoord

section SumSuperalgebra

variable {K ι₁ ι₂ : Type*} [Field K]

private lemma mem_coordSubspace_sumElim_iff {γ : Type*} {p₁ : ι₁ → γ} {p₂ : ι₂ → γ}
    {g : γ} {x : ι₁ ⊕ ι₂ → K} :
    x ∈ coordSubspace K (Sum.elim p₁ p₂) g ↔
      (x ∘ Sum.inl) ∈ coordSubspace K p₁ g ∧ (x ∘ Sum.inr) ∈ coordSubspace K p₂ g := by
  simp only [mem_coordSubspace_iff]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h (Sum.inl a) ha, fun b hb ↦ h (Sum.inr b) hb⟩,
    fun ⟨h₁, h₂⟩ s hs ↦ by cases s with | inl a => exact h₁ a hs | inr b => exact h₂ b hs⟩

/-- Componentwise Lie superalgebra structure on `(ι₁ ⊕ ι₂) → K` induced by Lie superalgebras on
`(ι₁ → K, coordSubspace K p₁)` and `(ι₂ → K, coordSubspace K p₂)`. -/
@[instance_reducible]
def sumLieSuperalgebra (p₁ : ι₁ → ZMod 2) (p₂ : ι₂ → ZMod 2)
    [LieSuperalgebra K (coordSubspace K p₁)] [LieSuperalgebra K (coordSubspace K p₂)] :
    LieSuperalgebra K (coordSubspace K (Sum.elim p₁ p₂)) where
  bracket := sumBilinearMap (LieSuperalgebra.bracket (coordSubspace K p₁))
    (LieSuperalgebra.bracket (coordSubspace K p₂))
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦ by
    rw [mem_coordSubspace_sumElim_iff] at hx hy ⊢
    exact ⟨LieSuperalgebra.bracket_mem_grading hx.1 hy.1,
      LieSuperalgebra.bracket_mem_grading hx.2 hy.2⟩
  bracket_skew := fun {i j x y} hx hy ↦ by
    rw [mem_coordSubspace_sumElim_iff] at hx hy
    ext (a | b)
    · have hs1 := congrFun (LieSuperalgebra.bracket_skew hx.1 hy.1) a
      rcases Int.units_eq_one_or (koszulSign i j) with hk | hk <;> simpa [hk] using hs1
    · have hs2 := congrFun (LieSuperalgebra.bracket_skew hx.2 hy.2) b
      rcases Int.units_eq_one_or (koszulSign i j) with hk | hk <;> simpa [hk] using hs2
  bracket_jacobi := fun {i j x y} z hx hy ↦ by
    rw [mem_coordSubspace_sumElim_iff] at hx hy
    ext (a | b)
    · have hj1 := congrFun (LieSuperalgebra.bracket_jacobi (z ∘ Sum.inl) hx.1 hy.1) a
      rcases Int.units_eq_one_or (koszulSign i j) with hk | hk <;> simpa [hk] using hj1
    · have hj2 := congrFun (LieSuperalgebra.bracket_jacobi (z ∘ Sum.inr) hx.2 hy.2) b
      rcases Int.units_eq_one_or (koszulSign i j) with hk | hk <;> simpa [hk] using hj2

/-- Sum-product group degree `(ι₁ ⊕ ι₂) → Multiplicative (A₁ × A₂)` embedding `d₁` on `(·, 0)` and
`d₂` on `(0, ·)`. -/
def sumProdGroupDeg {A₁ A₂ : Type*} [AddZeroClass A₁] [AddZeroClass A₂]
    (d₁ : ι₁ → Multiplicative A₁) (d₂ : ι₂ → Multiplicative A₂) :
    ι₁ ⊕ ι₂ → Multiplicative (A₁ × A₂) :=
  Sum.elim
    (fun a ↦ Multiplicative.ofAdd ((d₁ a).toAdd, 0))
    (fun b ↦ Multiplicative.ofAdd (0, (d₂ b).toAdd))

/-- Group-grading compatibility for `sumLieSuperalgebra` with `sumProdGroupDeg`. -/
theorem isGroupGraded_sumProd {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (p₁ : ι₁ → ZMod 2) (p₂ : ι₂ → ZMod 2)
    (d₁ : ι₁ → Multiplicative A₁) (d₂ : ι₂ → Multiplicative A₂)
    [LieSuperalgebra K (coordSubspace K p₁)] [LieSuperalgebra K (coordSubspace K p₂)]
    [IsGroupGraded (coordSubspace K p₁) (coordSubspace K d₁)]
    [IsGroupGraded (coordSubspace K p₂) (coordSubspace K d₂)] :
    let _ := sumLieSuperalgebra (K := K) p₁ p₂
    IsGroupGraded (coordSubspace K (Sum.elim p₁ p₂))
      (coordSubspace K (sumProdGroupDeg d₁ d₂)) := by
  let _ := sumLieSuperalgebra (K := K) p₁ p₂
  refine ⟨isGradedSubmodule_coordSubspace (Sum.elim p₁ p₂) (sumProdGroupDeg d₁ d₂),
    fun {g g' x y} hx hy s hs ↦ ?_⟩
  cases s with
  | inl a =>
    by_cases hg2 : g.toAdd.2 = 0 ∧ g'.toAdd.2 = 0
    · have hxL : (x ∘ Sum.inl) ∈ coordSubspace K d₁ (Multiplicative.ofAdd g.toAdd.1) := by
        intro a' ha'
        exact hx (Sum.inl a') fun heq ↦ ha' (Multiplicative.toAdd.injective
          (by simpa [sumProdGroupDeg] using congrArg (fun u ↦ (Multiplicative.toAdd u).1) heq))
      have hyL : (y ∘ Sum.inl) ∈ coordSubspace K d₁ (Multiplicative.ofAdd g'.toAdd.1) := by
        intro a' ha'
        exact hy (Sum.inl a') fun heq ↦ ha' (Multiplicative.toAdd.injective
          (by simpa [sumProdGroupDeg] using congrArg (fun u ↦ (Multiplicative.toAdd u).1) heq))
      have hmem := IsGroupGraded.bracket_mem (ℒ := coordSubspace K p₁) (𝔏 := coordSubspace K d₁)
        hxL hyL
      have hne_a : d₁ a ≠ Multiplicative.ofAdd g.toAdd.1 * Multiplicative.ofAdd g'.toAdd.1 := by
        intro heq
        apply hs
        apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ ?_
        · simpa [sumProdGroupDeg] using congrArg Multiplicative.toAdd heq
        · change (0 : A₂) = g.toAdd.2 + g'.toAdd.2
          simp [hg2.1, hg2.2]
      exact hmem a hne_a
    · have hzero : (x ∘ Sum.inl) = 0 ∨ (y ∘ Sum.inl) = 0 := by
        by_cases h1 : g.toAdd.2 = 0
        · right
          have h2 : g'.toAdd.2 ≠ 0 := fun e ↦ hg2 ⟨h1, e⟩
          ext a'
          exact hy (Sum.inl a') fun heq ↦ h2
            (by simpa [sumProdGroupDeg] using
              (congrArg (fun u ↦ (Multiplicative.toAdd u).2) heq).symm)
        · left
          ext a'
          exact hx (Sum.inl a') fun heq ↦ h1
            (by simpa [sumProdGroupDeg] using
              (congrArg (fun u ↦ (Multiplicative.toAdd u).2) heq).symm)
      rcases hzero with hz | hz <;>
        change LieSuperalgebra.bracket (coordSubspace K p₁) (x ∘ Sum.inl) (y ∘ Sum.inl) a = 0 <;>
        simp [hz]
  | inr b =>
    by_cases hg1 : g.toAdd.1 = 0 ∧ g'.toAdd.1 = 0
    · have hxR : (x ∘ Sum.inr) ∈ coordSubspace K d₂ (Multiplicative.ofAdd g.toAdd.2) := by
        intro b' hb'
        exact hx (Sum.inr b') fun heq ↦ hb' (Multiplicative.toAdd.injective
          (by simpa [sumProdGroupDeg] using congrArg (fun u ↦ (Multiplicative.toAdd u).2) heq))
      have hyR : (y ∘ Sum.inr) ∈ coordSubspace K d₂ (Multiplicative.ofAdd g'.toAdd.2) := by
        intro b' hb'
        exact hy (Sum.inr b') fun heq ↦ hb' (Multiplicative.toAdd.injective
          (by simpa [sumProdGroupDeg] using congrArg (fun u ↦ (Multiplicative.toAdd u).2) heq))
      have hmem := IsGroupGraded.bracket_mem (ℒ := coordSubspace K p₂) (𝔏 := coordSubspace K d₂)
        hxR hyR
      have hne_b : d₂ b ≠ Multiplicative.ofAdd g.toAdd.2 * Multiplicative.ofAdd g'.toAdd.2 := by
        intro heq
        apply hs
        apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ ?_
        · change (0 : A₁) = g.toAdd.1 + g'.toAdd.1
          simp [hg1.1, hg1.2]
        · simpa [sumProdGroupDeg] using congrArg Multiplicative.toAdd heq
      exact hmem b hne_b
    · have hzero : (x ∘ Sum.inr) = 0 ∨ (y ∘ Sum.inr) = 0 := by
        by_cases h1 : g.toAdd.1 = 0
        · right
          have h2 : g'.toAdd.1 ≠ 0 := fun e ↦ hg1 ⟨h1, e⟩
          ext b'
          exact hy (Sum.inr b') fun heq ↦ h2
            (by simpa [sumProdGroupDeg] using
              (congrArg (fun u ↦ (Multiplicative.toAdd u).1) heq).symm)
        · left
          ext b'
          exact hx (Sum.inr b') fun heq ↦ h1
            (by simpa [sumProdGroupDeg] using
              (congrArg (fun u ↦ (Multiplicative.toAdd u).1) heq).symm)
      rcases hzero with hz | hz <;>
        change LieSuperalgebra.bracket (coordSubspace K p₂) (x ∘ Sum.inr) (y ∘ Sum.inr) b = 0 <;>
        simp [hz]

/-- Triviality of center transfers to `sumLieSuperalgebra`. -/
theorem centerSubmodule_sumLieSuperalgebra_eq_bot
    (p₁ : ι₁ → ZMod 2) (p₂ : ι₂ → ZMod 2)
    [LieSuperalgebra K (coordSubspace K p₁)] [LieSuperalgebra K (coordSubspace K p₂)]
    (hZ₁ : LieSuperalgebra.centerSubmodule (coordSubspace K p₁) = ⊥)
    (hZ₂ : LieSuperalgebra.centerSubmodule (coordSubspace K p₂) = ⊥) :
    let _ := sumLieSuperalgebra (K := K) p₁ p₂
    LieSuperalgebra.centerSubmodule (coordSubspace K (Sum.elim p₁ p₂)) = ⊥ := by
  let _ := sumLieSuperalgebra (K := K) p₁ p₂
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LieSuperalgebra.mem_centerSubmodule_iff] at hx
  have hL : (x ∘ Sum.inl) ∈ LieSuperalgebra.centerSubmodule (coordSubspace K p₁) := by
    rw [LieSuperalgebra.mem_centerSubmodule_iff]
    intro u
    ext a
    have hv := congrFun (hx (Sum.elim u 0)) (Sum.inl a)
    change LieSuperalgebra.bracket (coordSubspace K p₁) (x ∘ Sum.inl) (Sum.elim u 0 ∘ Sum.inl) a = 0
      at hv
    simpa [show Sum.elim u (0 : ι₂ → K) ∘ Sum.inl = u from rfl] using hv
  have hR : (x ∘ Sum.inr) ∈ LieSuperalgebra.centerSubmodule (coordSubspace K p₂) := by
    rw [LieSuperalgebra.mem_centerSubmodule_iff]
    intro v
    ext b
    have hv := congrFun (hx (Sum.elim 0 v)) (Sum.inr b)
    change LieSuperalgebra.bracket (coordSubspace K p₂) (x ∘ Sum.inr) (Sum.elim 0 v ∘ Sum.inr) b = 0
      at hv
    simpa [show Sum.elim (0 : ι₁ → K) v ∘ Sum.inr = v from rfl] using hv
  have hL0 : x ∘ Sum.inl = 0 := (Submodule.mem_bot K).mp (hZ₁ ▸ hL)
  have hR0 : x ∘ Sum.inr = 0 := (Submodule.mem_bot K).mp (hZ₂ ▸ hR)
  ext (a | b)
  · exact congrFun hL0 a
  · exact congrFun hR0 b

end SumSuperalgebra

/-! ### 1. The `3`-dimensional class-`(2)` model (`SmallModel`) on `Fin 3 → ℚ` -/

section SmallModel

/-- Standard basis vector `e_a` in `Fin 3 → ℚ`. -/
private abbrev e3 (a : Fin 3) : Fin 3 → ℚ := Pi.single a (1 : ℚ)

/-- Parity assignment `![1, 0, 1]` on `Fin 3` (`e₀` odd, `e₁` even, `e₂` odd). -/
def smallModelParityDeg : Fin 3 → ZMod 2 := ![1, 0, 1]

/-- Group-degree assignment `![1, ofAdd 1, ofAdd 1]` in `Multiplicative (ZMod 2)` on `Fin 3`. -/
def smallModelGroupDeg : Fin 3 → Multiplicative (ZMod 2) :=
  ![1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 1]

/-- `ZMod 2`-grading on `Fin 3 → ℚ` for `SmallModel`. -/
abbrev smallModelParity : ZMod 2 → Submodule ℚ (Fin 3 → ℚ) :=
  coordSubspace ℚ smallModelParityDeg

/-- `Multiplicative (ZMod 2)`-grading on `Fin 3 → ℚ` for `SmallModel`. -/
abbrev smallModelGrading : Multiplicative (ZMod 2) → Submodule ℚ (Fin 3 → ℚ) :=
  coordSubspace ℚ smallModelGroupDeg

/-- Bilinear superbracket on `Fin 3 → ℚ`: `[e₁, e₂] = e₀`, `[e₁, e₀] = e₂`, and `[e₀, e₂] = 0`. -/
def smallModelBracket : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ ![x 1 * y 2 - x 2 * y 1, 0, x 1 * y 0 - x 0 * y 1])
    (fun x y z ↦ funext fun a ↦ by fin_cases a <;> dsimp <;> ring)
    (fun r x y ↦ funext fun a ↦ by fin_cases a <;> dsimp <;> ring)
    (fun x y z ↦ funext fun a ↦ by fin_cases a <;> dsimp <;> ring)
    (fun r x y ↦ funext fun a ↦ by fin_cases a <;> dsimp <;> ring)

@[simp]
theorem smallModelBracket_apply_zero (x y : Fin 3 → ℚ) :
    smallModelBracket x y 0 = x 1 * y 2 - x 2 * y 1 := rfl

@[simp]
theorem smallModelBracket_apply_one (x y : Fin 3 → ℚ) :
    smallModelBracket x y 1 = 0 := rfl

@[simp]
theorem smallModelBracket_apply_two (x y : Fin 3 → ℚ) :
    smallModelBracket x y 2 = x 1 * y 0 - x 0 * y 1 := rfl

/-- Lie superalgebra instance on `SmallModel` (`Fin 3 → ℚ`). -/
instance smallModelLieSuperalgebra : LieSuperalgebra ℚ smallModelParity where
  bracket := smallModelBracket
  bracket_mem_grading := fun {i j x y} hx hy a ha ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · have hx0 : x 0 = 0 := hx 0 (by decide)
      have hx2 : x 2 = 0 := hx 2 (by decide)
      have hy0 : y 0 = 0 := hy 0 (by decide)
      have hy2 : y 2 = 0 := hy 2 (by decide)
      fin_cases a <;> simp [hx0, hx2, hy0, hy2]
    · fin_cases a
      · exfalso; exact ha (by decide)
      · simp
      · exfalso; exact ha (by decide)
    · fin_cases a
      · exfalso; exact ha (by decide)
      · simp
      · exfalso; exact ha (by decide)
    · have hx1 : x 1 = 0 := hx 1 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      fin_cases a <;> simp [hx1, hy1]
  bracket_skew := fun {i j x y} hx hy ↦ funext fun a ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · simp only [koszulSign_zero_left, one_smul]
      fin_cases a <;> simp <;> ring
    · simp only [koszulSign_zero_left, one_smul]
      fin_cases a <;> simp <;> ring
    · simp only [koszulSign_zero_right, one_smul]
      fin_cases a <;> simp <;> ring
    · have hx1 : x 1 = 0 := hx 1 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      simp only [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      fin_cases a <;> simp [hx1, hy1]
  bracket_jacobi := fun {i j x y} z hx hy ↦ funext fun a ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · simp only [koszulSign_zero_left, one_smul]
      fin_cases a <;> simp <;> ring
    · simp only [koszulSign_zero_left, one_smul]
      fin_cases a <;> simp <;> ring
    · simp only [koszulSign_zero_right, one_smul]
      fin_cases a <;> simp <;> ring
    · have hx1 : x 1 = 0 := hx 1 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      simp only [koszulSign_one_one, Units.neg_smul, one_smul]
      fin_cases a <;> simp [hx1, hy1]

/-- `SmallModel` is a compatible `Multiplicative (ZMod 2)`-graded Lie superalgebra. -/
instance instIsGroupGradedSmallModel :
    IsGroupGraded smallModelParity smallModelGrading where
  graded_piece := isGradedSubmodule_coordSubspace smallModelParityDeg smallModelGroupDeg
  bracket_mem := fun {g g' x y} hx hy a ha ↦ by
    change smallModelBracket x y a = 0
    rcases Superalgebra.eq_zero_or_eq_one g.toAdd with hg | hg <;>
      rcases Superalgebra.eq_zero_or_eq_one g'.toAdd with hg' | hg'
    · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
      have hg1' : g' = 1 := Multiplicative.toAdd.injective hg'
      subst hg1 hg1'
      have hx1 : x 1 = 0 := hx 1 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      fin_cases a <;> simp [hx1, hy1]
    · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
      have hg1' : g' = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hg'
      subst hg1 hg1'
      have hx1 : x 1 = 0 := hx 1 (by decide)
      fin_cases a
      · simp [hx1, hx 2 (by decide)]
      · simp
      · exfalso; exact ha (by decide)
    · have hg1 : g = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hg
      have hg1' : g' = 1 := Multiplicative.toAdd.injective hg'
      subst hg1 hg1'
      have hy1 : y 1 = 0 := hy 1 (by decide)
      fin_cases a
      · simp [hy1, hy 2 (by decide)]
      · simp
      · exfalso; exact ha (by decide)
    · have hg1 : g = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hg
      have hg1' : g' = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hg'
      subst hg1 hg1'
      have hx0 : x 0 = 0 := hx 0 (by decide)
      have hy0 : y 0 = 0 := hy 0 (by decide)
      fin_cases a
      · exfalso; exact ha (by decide)
      · simp
      · simp [hx0, hy0]

/-- Support of `SmallModel`: `support smallModelGrading = {Multiplicative.ofAdd 1}`. -/
theorem support_smallModelGrading :
    support smallModelGrading = {Multiplicative.ofAdd 1} := by
  ext g
  rw [mem_support_iff, Set.mem_singleton_iff]
  rcases Superalgebra.eq_zero_or_eq_one g.toAdd with hg | hg
  · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
    subst hg1
    exact ⟨fun ⟨h, _⟩ ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
  · have hg1 : g = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hg
    subst hg1
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (1 : Fin 3) rfl⟩⟩

/-- `SmallModel` has symmetric `G`-support. -/
instance instIsSymmetricSupportSmallModel :
    IsSymmetricSupport smallModelParity smallModelGrading where
  inv_mem := fun {_ g} hg ↦ by
    have hginv : g⁻¹ = g := by
      apply Multiplicative.toAdd.injective
      change -g.toAdd = g.toAdd
      rcases Superalgebra.eq_zero_or_eq_one g.toAdd with h | h <;> rw [h] <;> decide
    rwa [hginv]

/-- `SmallModel` has maximal length. -/
instance instIsMaximalLengthSmallModel :
    IsMaximalLength smallModelParity smallModelGrading where
  finite_piece := fun _ _ _ ↦ inferInstance
  finrank_piece_le_one := fun g hg i ↦ by
    rw [coordSubspace_inf_eq]
    refine (finite_and_finrank_coordSubspace_le_one fun a b ha hb ↦ ?_).2
    rcases Superalgebra.eq_zero_or_eq_one g.toAdd with hg0 | hg0
    · exact absurd (Multiplicative.toAdd.injective hg0) hg.1
    · have hg1 : g = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hg0
      subst hg1
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        fin_cases a <;> fin_cases b <;>
        first | rfl | (exfalso; revert ha; decide) | (exfalso; revert hb; decide)

/-- `SmallModel` is `Σ_G`-multiplicative (vacuously since `(ofAdd 1) * (ofAdd 1) = 1 ∉ Σ_G`). -/
instance instIsSupportMultiplicativeSmallModel :
    IsSupportMultiplicative smallModelParity smallModelGrading where
  bracket_ne_bot := fun {i j g g'} hg hg' hmul ↦ by
    have hg1 := paritySupport_subset_support smallModelParity smallModelGrading i hg
    have hg1' := paritySupport_subset_support smallModelParity smallModelGrading j hg'
    rw [support_smallModelGrading, Set.mem_singleton_iff] at hg1 hg1' hmul
    subst hg1 hg1'
    exact absurd hmul (by decide)

/-- `SmallModel` has trivial center `centerSubmodule = ⊥`. -/
theorem centerSubmodule_smallModel_eq_bot :
    LieSuperalgebra.centerSubmodule smallModelParity = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LieSuperalgebra.mem_centerSubmodule_iff] at hx
  have h1 := hx (e3 1)
  have h2 := hx (e3 2)
  have hx2 : x 2 = 0 := by
    have hv : smallModelBracket x (e3 1) 0 = 0 := congrFun h1 0
    simpa [e3] using hv
  have hx0 : x 0 = 0 := by
    have hv : smallModelBracket x (e3 1) 2 = 0 := congrFun h1 2
    simpa [e3] using hv
  have hx1 : x 1 = 0 := by
    have hv : smallModelBracket x (e3 2) 0 = 0 := congrFun h2 0
    simpa [e3, hx2] using hv
  ext a
  fin_cases a <;> assumption

/-- `SmallModel` satisfies `𝔏 1 = supportOneSubmodule`. -/
theorem one_eq_supportOneSubmodule_smallModel :
    smallModelGrading 1 = supportOneSubmodule smallModelParity smallModelGrading := by
  refine le_antisymm ?_ (supportOneSubmodule_le_one smallModelParity smallModelGrading)
  intro x hx1
  have hx_eq : x = x 0 • e3 0 := by
    ext a
    fin_cases a
    · simp [e3]
    · simpa [e3] using hx1 1 (by decide)
    · simpa [e3] using hx1 2 (by decide)
  rw [hx_eq]
  refine Submodule.smul_mem _ (x 0) ?_
  have he0 : e3 0 = LieSuperalgebra.bracket smallModelParity (e3 1) (e3 2) := by
    ext a
    change e3 0 a = smallModelBracket (e3 1) (e3 2) a
    fin_cases a <;> simp [e3]
  rw [he0, supportOneSubmodule_def]
  have hm1 : e3 1 ∈ smallModelGrading (Multiplicative.ofAdd 1) :=
    single_mem_coordSubspace smallModelGroupDeg 1 1
  have hm2 : e3 2 ∈ smallModelGrading (Multiplicative.ofAdd 1)⁻¹ :=
    single_mem_coordSubspace smallModelGroupDeg 2 1
  have hsup1 : Multiplicative.ofAdd 1 ∈ support smallModelGrading := by
    rw [support_smallModelGrading]; exact Set.mem_singleton _
  have hle : bracketSubmodule smallModelParity
      (smallModelGrading (Multiplicative.ofAdd 1))
      (smallModelGrading (Multiplicative.ofAdd 1)⁻¹) ≤
      ⨆ g ∈ support smallModelGrading,
        bracketSubmodule smallModelParity (smallModelGrading g) (smallModelGrading g⁻¹) :=
    le_iSup₂_of_le (Multiplicative.ofAdd 1) hsup1 le_rfl
  exact hle (bracket_mem_bracketSubmodule smallModelParity hm1 hm2)

/-- `SmallModel` is not gr-simple (`span {e₀, e₂}` is a proper nonzero graded ideal). -/
theorem not_isGrSimple_smallModel :
    ¬ IsGrSimple smallModelParity smallModelGrading := by
  intro hsimple
  let I : Submodule ℚ (Fin 3 → ℚ) := coordSubspace ℚ smallModelParityDeg 1
  have hI_ideal : IsGradedIdeal smallModelParity smallModelGrading I := by
    refine ⟨fun x _ y a ha ↦ ?_, fun g x hx a ha ↦ ?_,
      isGradedSubmodule_coordSubspace smallModelParityDeg smallModelParityDeg 1⟩
    · change smallModelBracket x y a = 0
      fin_cases a
      · exact absurd rfl ha
      · simp
      · exact absurd rfl ha
    · change ((DirectSum.decompose smallModelGrading x g : ↥(smallModelGrading g)) :
          Fin 3 → ℚ) a = 0
      rw [decompose_coordSubspace_apply smallModelGroupDeg x g, coe_coordProj_apply]
      split_ifs
      · exact hx a ha
      · rfl
  have hI_ne_bot : I ≠ ⊥ := coordSubspace_ne_bot_of_eq (K := ℚ) (0 : Fin 3) rfl
  have hI_ne_top : I ≠ ⊤ := by
    intro ht
    have hm : e3 1 ∈ I := ht ▸ Submodule.mem_top
    have h0 : e3 1 1 = 0 := hm 1 (by decide)
    simp [e3] at h0
  exact (hsimple.eq_bot_or_eq_top I hI_ideal).elim hI_ne_bot hI_ne_top

/-- `SmallModel` belongs to class `(2)` of `\label{cardinal2}` (`IsSmallSupportTypeTwo`). -/
theorem isSmallSupportTypeTwo_smallModel :
    IsSmallSupportTypeTwo smallModelParity smallModelGrading := by
  have hmem : Multiplicative.ofAdd 1 ∈ support smallModelGrading := by
    rw [support_smallModelGrading]; exact Set.mem_singleton _
  have hconn : ∀ g₁ ∈ support smallModelGrading, ∀ g₂ ∈ support smallModelGrading,
      IsConnected (support smallModelGrading) g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂
    have e1 : g₁ = Multiplicative.ofAdd 1 := by rwa [support_smallModelGrading] at hg₁
    have e2 : g₂ = Multiplicative.ofAdd 1 := by rwa [support_smallModelGrading] at hg₂
    subst e1 e2
    exact isConnected_refl hmem
  have hcard : (support smallModelGrading).encard = 1 := by
    rw [support_smallModelGrading, Set.encard_singleton]
  have hne : (support smallModelGrading).Nonempty := ⟨Multiplicative.ofAdd 1, hmem⟩
  rcases isGrSimple_or_smallSupport_of_encard_le_two smallModelParity smallModelGrading
      centerSubmodule_smallModel_eq_bot one_eq_supportOneSubmodule_smallModel
      hne (by rw [hcard]; norm_num) hconn with hsimple | hsmall
  · exact absurd hsimple not_isGrSimple_smallModel
  · rcases hsmall with h2 | h3 | h4
    · exact h2
    · exfalso; have hc := h3.1; rw [hcard] at hc; norm_num at hc
    · exfalso; have hc := h4.1; rw [hcard] at hc; norm_num at hc

end SmallModel

/-! ### 2. Disconnected-support counterexample (`SmallModel × SmallModel`) -/

section CounterexampleCardinal2

/-- Standard basis vector `e_s` in `(Fin 3 ⊕ Fin 3) → ℚ`. -/
private abbrev e33 (s : Fin 3 ⊕ Fin 3) : Fin 3 ⊕ Fin 3 → ℚ := Pi.single s (1 : ℚ)

/-- Parity assignment `Sum.elim smallModelParityDeg smallModelParityDeg` on `Fin 3 ⊕ Fin 3`. -/
def counterexampleParityDeg : Fin 3 ⊕ Fin 3 → ZMod 2 :=
  Sum.elim smallModelParityDeg smallModelParityDeg

/-- Group-degree assignment on `Fin 3 ⊕ Fin 3` into `Multiplicative (ZMod 2 × ZMod 2)`. -/
def counterexampleGroupDeg : Fin 3 ⊕ Fin 3 → Multiplicative (ZMod 2 × ZMod 2) :=
  sumProdGroupDeg smallModelGroupDeg smallModelGroupDeg

/-- `ZMod 2`-grading on `(Fin 3 ⊕ Fin 3) → ℚ` for `SmallModel × SmallModel`. -/
abbrev counterexampleParity : ZMod 2 → Submodule ℚ (Fin 3 ⊕ Fin 3 → ℚ) :=
  coordSubspace ℚ counterexampleParityDeg

/-- `Multiplicative (ZMod 2 × ZMod 2)`-grading on `(Fin 3 ⊕ Fin 3) → ℚ`. -/
abbrev counterexampleGrading :
    Multiplicative (ZMod 2 × ZMod 2) → Submodule ℚ (Fin 3 ⊕ Fin 3 → ℚ) :=
  coordSubspace ℚ counterexampleGroupDeg

/-- Lie superalgebra instance on `SmallModel × SmallModel` (`(Fin 3 ⊕ Fin 3) → ℚ`). -/
instance counterexampleLieSuperalgebra : LieSuperalgebra ℚ counterexampleParity :=
  sumLieSuperalgebra smallModelParityDeg smallModelParityDeg

/-- `SmallModel × SmallModel` is a compatible `Multiplicative (ZMod 2 × ZMod 2)`-graded Lie
superalgebra. -/
instance instIsGroupGradedCounterexample :
    IsGroupGraded counterexampleParity counterexampleGrading :=
  isGroupGraded_sumProd smallModelParityDeg smallModelParityDeg
    smallModelGroupDeg smallModelGroupDeg

/-- Every element in `Multiplicative (ZMod 2 × ZMod 2)` equals its own inverse. -/
private lemma inv_eq_self_zmod2_prod (g : Multiplicative (ZMod 2 × ZMod 2)) : g⁻¹ = g := by
  apply Multiplicative.toAdd.injective
  change -g.toAdd = g.toAdd
  refine Prod.ext ?_ ?_
  · rcases Superalgebra.eq_zero_or_eq_one g.toAdd.1 with h | h <;> simp [h]
  · rcases Superalgebra.eq_zero_or_eq_one g.toAdd.2 with h | h <;> simp [h]

/-- `SmallModel × SmallModel` has symmetric `G`-support. -/
instance instIsSymmetricSupportCounterexample :
    IsSymmetricSupport counterexampleParity counterexampleGrading where
  inv_mem := fun {_ g} hg ↦ by rwa [inv_eq_self_zmod2_prod g]

/-- Explicit `G`-support `{ofAdd (1, 0), ofAdd (0, 1)}` of `SmallModel × SmallModel`. -/
theorem support_counterexampleGrading :
    support counterexampleGrading =
      {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)} := by
  ext g
  rw [mem_support_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases Superalgebra.eq_zero_or_eq_one g.toAdd.1 with h1 | h1 <;>
    rcases Superalgebra.eq_zero_or_eq_one g.toAdd.2 with h2 | h2
  · have hg : g = 1 := Multiplicative.toAdd.injective (Prod.ext h1 h2)
    subst hg
    exact ⟨fun ⟨hne, _⟩ ↦ absurd rfl hne,
      fun h ↦ h.elim (fun e ↦ absurd e (by decide)) (fun e ↦ absurd e (by decide))⟩
  · have hg : g = Multiplicative.ofAdd (0, 1) := Multiplicative.toAdd.injective (Prod.ext h1 h2)
    subst hg
    exact ⟨fun _ ↦ Or.inr rfl,
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (Sum.inr (1 : Fin 3)) rfl⟩⟩
  · have hg : g = Multiplicative.ofAdd (1, 0) := Multiplicative.toAdd.injective (Prod.ext h1 h2)
    subst hg
    exact ⟨fun _ ↦ Or.inl rfl,
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (Sum.inl (1 : Fin 3)) rfl⟩⟩
  · have hg : g = Multiplicative.ofAdd (1, 1) := Multiplicative.toAdd.injective (Prod.ext h1 h2)
    subst hg
    have hbot : counterexampleGrading (Multiplicative.ofAdd (1, 1)) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun s ↦ by
        rcases s with a | a <;> fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hbot hne,
      fun h ↦ h.elim (fun e ↦ absurd e (by decide)) (fun e ↦ absurd e (by decide))⟩

/-- `SmallModel × SmallModel` has maximal length. -/
instance instIsMaximalLengthCounterexample :
    IsMaximalLength counterexampleParity counterexampleGrading where
  finite_piece := fun _ _ _ ↦ inferInstance
  finrank_piece_le_one := fun g hg i ↦ by
    rw [coordSubspace_inf_eq]
    refine (finite_and_finrank_coordSubspace_le_one fun s₁ s₂ ha hb ↦ ?_).2
    have hsup := hg
    rw [support_counterexampleGrading, Set.mem_insert_iff, Set.mem_singleton_iff] at hsup
    rcases hsup with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases s₁ with a | a <;> rcases s₂ with b | b <;>
      fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; revert ha; decide) | (exfalso; revert hb; decide)

/-- `SmallModel × SmallModel` is `Σ_G`-multiplicative (`(1, 0) + (0, 1) = (1, 1) ∉ Σ_G` and
`2 • g = 0 ∉ Σ_G`). -/
instance instIsSupportMultiplicativeCounterexample :
    IsSupportMultiplicative counterexampleParity counterexampleGrading where
  bracket_ne_bot := fun {i j g g'} hg hg' hmul ↦ by
    have hg1 := paritySupport_subset_support counterexampleParity counterexampleGrading i hg
    have hg1' := paritySupport_subset_support counterexampleParity counterexampleGrading j hg'
    rw [support_counterexampleGrading, Set.mem_insert_iff, Set.mem_singleton_iff] at hg1 hg1' hmul
    rcases hg1 with rfl | rfl <;> rcases hg1' with rfl | rfl <;>
      rcases hmul with h | h <;> exact absurd h (by decide)

/-- `SmallModel × SmallModel` has trivial center `centerSubmodule = ⊥`. -/
theorem centerSubmodule_counterexample_eq_bot :
    LieSuperalgebra.centerSubmodule counterexampleParity = ⊥ :=
  centerSubmodule_sumLieSuperalgebra_eq_bot smallModelParityDeg smallModelParityDeg
    centerSubmodule_smallModel_eq_bot centerSubmodule_smallModel_eq_bot

/-- `SmallModel × SmallModel` satisfies `𝔏 1 = supportOneSubmodule`. -/
theorem one_eq_supportOneSubmodule_counterexample :
    counterexampleGrading 1 =
      supportOneSubmodule counterexampleParity counterexampleGrading := by
  refine le_antisymm ?_ (supportOneSubmodule_le_one counterexampleParity counterexampleGrading)
  intro x hx1
  have hx_eq : x = x (Sum.inl 0) • e33 (Sum.inl 0) + x (Sum.inr 0) • e33 (Sum.inr 0) := by
    ext (a | b)
    · fin_cases a
      · simp [e33]
      · simpa [e33] using hx1 (Sum.inl 1) (by decide)
      · simpa [e33] using hx1 (Sum.inl 2) (by decide)
    · fin_cases b
      · simp [e33]
      · simpa [e33] using hx1 (Sum.inr 1) (by decide)
      · simpa [e33] using hx1 (Sum.inr 2) (by decide)
  rw [hx_eq]
  refine add_mem (Submodule.smul_mem _ (x (Sum.inl 0)) ?_)
    (Submodule.smul_mem _ (x (Sum.inr 0)) ?_)
  · have heL : e33 (Sum.inl 0) =
        LieSuperalgebra.bracket counterexampleParity (e33 (Sum.inl 1)) (e33 (Sum.inl 2)) := by
      ext (a | b)
      · change e33 (Sum.inl 0) (Sum.inl a) =
          smallModelBracket (e33 (Sum.inl 1) ∘ Sum.inl) (e33 (Sum.inl 2) ∘ Sum.inl) a
        fin_cases a <;> simp [e33]
      · change e33 (Sum.inl 0) (Sum.inr b) =
          smallModelBracket (e33 (Sum.inl 1) ∘ Sum.inr) (e33 (Sum.inl 2) ∘ Sum.inr) b
        fin_cases b <;> simp [e33]
    rw [heL, supportOneSubmodule_def]
    have hm1 : e33 (Sum.inl 1) ∈ counterexampleGrading (Multiplicative.ofAdd (1, 0)) :=
      single_mem_coordSubspace counterexampleGroupDeg (Sum.inl 1) 1
    have hm2 : e33 (Sum.inl 2) ∈ counterexampleGrading (Multiplicative.ofAdd (1, 0))⁻¹ :=
      single_mem_coordSubspace counterexampleGroupDeg (Sum.inl 2) 1
    have hsup : Multiplicative.ofAdd (1, 0) ∈ support counterexampleGrading := by
      rw [support_counterexampleGrading]; exact Or.inl rfl
    have hle : bracketSubmodule counterexampleParity
        (counterexampleGrading (Multiplicative.ofAdd (1, 0)))
        (counterexampleGrading (Multiplicative.ofAdd (1, 0))⁻¹) ≤
        ⨆ g ∈ support counterexampleGrading,
          bracketSubmodule counterexampleParity (counterexampleGrading g)
            (counterexampleGrading g⁻¹) :=
      le_iSup₂_of_le (Multiplicative.ofAdd (1, 0)) hsup le_rfl
    exact hle (bracket_mem_bracketSubmodule counterexampleParity hm1 hm2)
  · have heR : e33 (Sum.inr 0) =
        LieSuperalgebra.bracket counterexampleParity (e33 (Sum.inr 1)) (e33 (Sum.inr 2)) := by
      ext (a | b)
      · change e33 (Sum.inr 0) (Sum.inl a) =
          smallModelBracket (e33 (Sum.inr 1) ∘ Sum.inl) (e33 (Sum.inr 2) ∘ Sum.inl) a
        fin_cases a <;> simp [e33]
      · change e33 (Sum.inr 0) (Sum.inr b) =
          smallModelBracket (e33 (Sum.inr 1) ∘ Sum.inr) (e33 (Sum.inr 2) ∘ Sum.inr) b
        fin_cases b <;> simp [e33]
    rw [heR, supportOneSubmodule_def]
    have hm1 : e33 (Sum.inr 1) ∈ counterexampleGrading (Multiplicative.ofAdd (0, 1)) :=
      single_mem_coordSubspace counterexampleGroupDeg (Sum.inr 1) 1
    have hm2 : e33 (Sum.inr 2) ∈ counterexampleGrading (Multiplicative.ofAdd (0, 1))⁻¹ :=
      single_mem_coordSubspace counterexampleGroupDeg (Sum.inr 2) 1
    have hsup : Multiplicative.ofAdd (0, 1) ∈ support counterexampleGrading := by
      rw [support_counterexampleGrading]; exact Or.inr rfl
    have hle : bracketSubmodule counterexampleParity
        (counterexampleGrading (Multiplicative.ofAdd (0, 1)))
        (counterexampleGrading (Multiplicative.ofAdd (0, 1))⁻¹) ≤
        ⨆ g ∈ support counterexampleGrading,
          bracketSubmodule counterexampleParity (counterexampleGrading g)
            (counterexampleGrading g⁻¹) :=
      le_iSup₂_of_le (Multiplicative.ofAdd (0, 1)) hsup le_rfl
    exact hle (bracket_mem_bracketSubmodule counterexampleParity hm1 hm2)

/-- Compiling counterexample to the un-repaired statement of `\label{cardinal2}`
(`arXiv:2403.08494v1`, `main.tex` lines 1314–1410): `SmallModel × SmallModel` on
`(Fin 3 ⊕ Fin 3) → ℚ` satisfies all standing and local hypotheses of `\label{cardinal2}` (plus
`IsSupportMultiplicative`), has `(support counterexampleGrading).encard = 2`, and satisfies neither
`IsGrSimple` nor any of the non-gr-simple small-support classes `(2)–(4)`
(`IsSmallSupportNonSimple`). -/
theorem counterexample_cardinal2_disconnected :
    IsGroupGraded counterexampleParity counterexampleGrading ∧
      IsSymmetricSupport counterexampleParity counterexampleGrading ∧
      IsMaximalLength counterexampleParity counterexampleGrading ∧
      IsSupportMultiplicative counterexampleParity counterexampleGrading ∧
      LieSuperalgebra.centerSubmodule counterexampleParity = ⊥ ∧
      counterexampleGrading 1 =
        supportOneSubmodule counterexampleParity counterexampleGrading ∧
      (support counterexampleGrading).encard = 2 ∧
      ¬ (IsGrSimple counterexampleParity counterexampleGrading ∨
          IsSmallSupportNonSimple counterexampleParity counterexampleGrading) := by
  have hcard : (support counterexampleGrading).encard = 2 := by
    rw [support_counterexampleGrading, Set.encard_pair (by decide)]
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    centerSubmodule_counterexample_eq_bot, one_eq_supportOneSubmodule_counterexample,
    hcard, ?_⟩
  rintro (hsimple | h2 | h3 | h4)
  · let I : Submodule ℚ (Fin 3 ⊕ Fin 3 → ℚ) :=
      coordSubspace ℚ (Sum.elim (fun _ : Fin 3 ↦ (0 : ZMod 2)) (fun _ : Fin 3 ↦ (1 : ZMod 2))) 0
    have hI_ideal : IsGradedIdeal counterexampleParity counterexampleGrading I := by
      refine ⟨fun x hx y s hs ↦ ?_, fun g x hx s hs ↦ ?_,
        isGradedSubmodule_coordSubspace counterexampleParityDeg _ 0⟩
      · cases s with
        | inl a => exact absurd rfl hs
        | inr b =>
          have hrx : x ∘ Sum.inr = 0 := by ext b'; exact hx (Sum.inr b') one_ne_zero
          change smallModelBracket (x ∘ Sum.inr) (y ∘ Sum.inr) b = 0
          simp [hrx]
      · change ((DirectSum.decompose counterexampleGrading x g : ↥(counterexampleGrading g)) :
            Fin 3 ⊕ Fin 3 → ℚ) s = 0
        rw [decompose_coordSubspace_apply counterexampleGroupDeg x g, coe_coordProj_apply]
        split_ifs
        · exact hx s hs
        · rfl
    have hI_ne_bot : I ≠ ⊥ := coordSubspace_ne_bot_of_eq (K := ℚ) (Sum.inl (0 : Fin 3)) rfl
    have hI_ne_top : I ≠ ⊤ := by
      intro ht
      have hm : e33 (Sum.inr 0) ∈ I := ht ▸ Submodule.mem_top
      have h0 : e33 (Sum.inr 0) (Sum.inr 0) = 0 := hm (Sum.inr 0) (by decide)
      simp [e33] at h0
    exact (hsimple.eq_bot_or_eq_top I hI_ideal).elim hI_ne_bot hI_ne_top
  · have hc := h2.1
    rw [hcard] at hc
    norm_num at hc
  · rcases h3.2.2.2.2 with ⟨g, _, hg_ne_inv, _⟩
    exact hg_ne_inv (inv_eq_self_zmod2_prod g).symm
  · rcases h4.2.2.2 with ⟨g, _, hg_ne_inv, _⟩
    exact hg_ne_inv (inv_eq_self_zmod2_prod g).symm

end CounterexampleCardinal2

end Papers.arxiv_2403_08494
