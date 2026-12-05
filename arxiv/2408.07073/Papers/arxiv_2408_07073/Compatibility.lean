module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Higuera, Armando Reyes, "Uniform
   and couniform dimensions of inverse polynomial modules over skew Ore polynomials",
   arXiv:2408.07073v1, https://arxiv.org/abs/2408.07073v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2408_07073.SkewOreRing

import Mathlib.Algebra.GroupWithZero.Action.Opposite
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Completely $(\sigma, \delta)$-Compatible Modules

This module formalizes Definition 2.4, Example 2.5 (1)–(2), and Proposition 2.6
(`\label{Propertycompletely}`) from Section 2 (`\label{Definitions}`) of Sebastián Higuera and
Armando Reyes, *Uniform and couniform dimensions of inverse polynomial modules over skew Ore
polynomials*, `arXiv:2408.07073` (`math.RA`).

## Main declarations

- `Papers.«arxiv-2408.07073».IsSigmaCompatible`, `Papers.«arxiv-2408.07073».IsDeltaCompatible`,
  `Papers.«arxiv-2408.07073».IsCompatible`: $(\sigma, \delta)$-compatibility of a right
  $R$-module $M_R$.
- `Papers.«arxiv-2408.07073».IsCompletelySigmaCompatible`,
  `Papers.«arxiv-2408.07073».IsCompletelyDeltaCompatible`,
  `Papers.«arxiv-2408.07073».IsCompletelyCompatible`: complete $(\sigma, \delta)$-compatibility
  (Definition 2.4).
- `Papers.«arxiv-2408.07073».IsCompletelyCompatible.mem_submodule_pow`,
  `mem_submodule_mul_pow`, `mem_submodule_delta_of_sigma`, `to_isCompatible`, `quotient`, `inv`:
  Proposition 2.6 (`\label{Propertycompletely}` (a)–(c)).
- `Papers.«arxiv-2408.07073».IsCompletelyCompatible.of_isSimpleModule`,
  `isCompletelyCompatible_residueField`: Example 2.5 (1)–(2).

## Source correspondence

- Definition 2.4: `IsSigmaCompatible`, `IsDeltaCompatible`, `IsCompatible`,
  `IsCompletelySigmaCompatible`, `IsCompletelyDeltaCompatible`, `IsCompletelyCompatible`.
- Example 2.5 (1)–(2): `IsCompletelyCompatible.of_isSimpleModule`,
  `isCompletelyCompatible_residueField`.
- `\label{Propertycompletely}`: `IsCompletelyCompatible.mem_submodule_pow`,
  `IsCompletelyCompatible.mem_submodule_mul_pow`,
  `IsCompletelyCompatible.mem_submodule_delta_of_sigma`,
  `IsCompletelyCompatible.to_isCompatible`, `IsCompletelyCompatible.quotient`,
  `IsCompletelyCompatible.inv`.
-/

@[expose] public section

namespace Papers.arxiv_2408_07073

open MulOpposite

universe u v

section Compatibility

variable {R : Type u} [Ring R]

/-- A right `R`-module `M` is **$\sigma$-compatible** if `m · r = 0 ↔ m · σ(r) = 0`. -/
def IsSigmaCompatible (σ : R → R) (M : Type v) [AddCommMonoid M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (m : M) (r : R), rsmul m r = 0 ↔ rsmul m (σ r) = 0

/-- A right `R`-module `M` is **$\delta$-compatible** if `m · r = 0 → m · δ(r) = 0`. -/
def IsDeltaCompatible (δ : R → R) (M : Type v) [AddCommMonoid M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (m : M) (r : R), rsmul m r = 0 → rsmul m (δ r) = 0

/-- A right `R`-module `M` is **$(\\sigma, \\delta)$-compatible** if it is both $\sigma$-compatible
and $\delta$-compatible. -/
def IsCompatible (σ δ : R → R) (M : Type v) [AddCommMonoid M] [Module Rᵐᵒᵖ M] : Prop :=
  IsSigmaCompatible σ M ∧ IsDeltaCompatible δ M

/-- A right `R`-module `M` is **completely $\sigma$-compatible** if `(M ⧸ N)_R` is
$\sigma$-compatible for every submodule `N` of `M`. -/
def IsCompletelySigmaCompatible (σ : R → R) (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ N : Submodule Rᵐᵒᵖ M, IsSigmaCompatible σ (M ⧸ N)

/-- A right `R`-module `M` is **completely $\delta$-compatible** if `(M ⧸ N)_R` is
$\delta$-compatible for every submodule `N` of `M`. -/
def IsCompletelyDeltaCompatible (δ : R → R) (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ N : Submodule Rᵐᵒᵖ M, IsDeltaCompatible δ (M ⧸ N)

/-- A right `R`-module `M` is **completely $(\sigma, \delta)$-compatible** (Definition 2.4) if it is
both completely $\sigma$-compatible and completely $\delta$-compatible. -/
def IsCompletelyCompatible (σ δ : R → R) (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  IsCompletelySigmaCompatible σ M ∧ IsCompletelyDeltaCompatible δ M

/-- Proposition 2.6 (b)(1) (`\label{Propertycompletely}`): a completely
$(\sigma, \delta)$-compatible module is $(\sigma, \delta)$-compatible. -/
theorem IsCompletelyCompatible.to_isCompatible {σ δ : R → R} {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : IsCompletelyCompatible σ δ M) :
    IsCompatible σ δ M := by
  refine ⟨fun m r ↦ ?_, fun m r hmr ↦ ?_⟩
  · have hbot := hM.1 ⊥ (Submodule.Quotient.mk m) r
    change (Submodule.Quotient.mk (p := (⊥ : Submodule Rᵐᵒᵖ M)) (rsmul m r) = 0 ↔
      Submodule.Quotient.mk (p := (⊥ : Submodule Rᵐᵒᵖ M)) (rsmul m (σ r)) = 0) at hbot
    rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at hbot
    exact hbot
  · have hbot := hM.2 ⊥ (Submodule.Quotient.mk m) r
    change (Submodule.Quotient.mk (p := (⊥ : Submodule Rᵐᵒᵖ M)) (rsmul m r) = 0 →
      Submodule.Quotient.mk (p := (⊥ : Submodule Rᵐᵒᵖ M)) (rsmul m (δ r)) = 0) at hbot
    rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at hbot
    exact hbot hmr

/-- Proposition 2.6 (b)(2) (`\label{Propertycompletely}`): every quotient of a completely
$(\sigma, \delta)$-compatible module is completely $(\sigma, \delta)$-compatible. -/
theorem IsCompletelyCompatible.quotient {σ δ : R → R} {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : IsCompletelyCompatible σ δ M)
    (N : Submodule Rᵐᵒᵖ M) : IsCompletelyCompatible σ δ (M ⧸ N) := by
  refine ⟨fun K q r ↦ ?_, fun K q r hqr ↦ ?_⟩
  · obtain ⟨q₀, rfl⟩ := Submodule.Quotient.mk_surjective K q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q₀
    let L := K.comap N.mkQ
    have hL := hM.1 L (Submodule.Quotient.mk m) r
    change (Submodule.Quotient.mk (p := L) (rsmul m r) = 0 ↔
      Submodule.Quotient.mk (p := L) (rsmul m (σ r)) = 0) at hL
    change (Submodule.Quotient.mk (p := K)
      (Submodule.Quotient.mk (p := N) (rsmul m r)) = 0 ↔
      Submodule.Quotient.mk (p := K)
        (Submodule.Quotient.mk (p := N) (rsmul m (σ r))) = 0)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at hL ⊢
    exact hL
  · obtain ⟨q₀, rfl⟩ := Submodule.Quotient.mk_surjective K q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q₀
    let L := K.comap N.mkQ
    have hL := hM.2 L (Submodule.Quotient.mk m) r
    change (Submodule.Quotient.mk (p := L) (rsmul m r) = 0 →
      Submodule.Quotient.mk (p := L) (rsmul m (δ r)) = 0) at hL
    change Submodule.Quotient.mk (p := K)
      (Submodule.Quotient.mk (p := N) (rsmul m r)) = 0 at hqr
    change Submodule.Quotient.mk (p := K)
      (Submodule.Quotient.mk (p := N) (rsmul m (δ r))) = 0
    rw [Submodule.Quotient.mk_eq_zero] at hqr ⊢
    have hL0 : Submodule.Quotient.mk (p := L) (rsmul m r) = 0 :=
      (Submodule.Quotient.mk_eq_zero L).mpr hqr
    exact (Submodule.Quotient.mk_eq_zero L).mp (hL hL0)

/-- Proposition 2.6 (a)(1) (`\label{Propertycompletely}`): if `m · r ∈ N`, then
`m · σ^[i](r) ∈ N` and `m · δ^[j](r) ∈ N` for all `i, j ∈ ℕ`. -/
theorem IsCompletelyCompatible.mem_submodule_pow {σ δ : R → R} {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : IsCompletelyCompatible σ δ M)
    (N : Submodule Rᵐᵒᵖ M) {m : M} {r : R} (hmr : rsmul m r ∈ N) :
    ∀ i j : ℕ, rsmul m ((σ^[i]) r) ∈ N ∧ rsmul m ((δ^[j]) r) ∈ N := by
  have hσ : ∀ i : ℕ, rsmul m ((σ^[i]) r) ∈ N := by
    intro i
    induction i with
    | zero => simpa using hmr
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hq : rsmul (Submodule.Quotient.mk (p := N) m) ((σ^[i]) r) = 0 := by
        change Submodule.Quotient.mk (p := N) (rsmul m ((σ^[i]) r)) = 0
        exact (Submodule.Quotient.mk_eq_zero N).mpr ih
      have hq' := (hM.1 N (Submodule.Quotient.mk m) ((σ^[i]) r)).mp hq
      change Submodule.Quotient.mk (p := N) (rsmul m (σ ((σ^[i]) r))) = 0 at hq'
      exact (Submodule.Quotient.mk_eq_zero N).mp hq'
  have hδ : ∀ j : ℕ, rsmul m ((δ^[j]) r) ∈ N := by
    intro j
    induction j with
    | zero => simpa using hmr
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hq : rsmul (Submodule.Quotient.mk (p := N) m) ((δ^[j]) r) = 0 := by
        change Submodule.Quotient.mk (p := N) (rsmul m ((δ^[j]) r)) = 0
        exact (Submodule.Quotient.mk_eq_zero N).mpr ih
      have hq' := hM.2 N (Submodule.Quotient.mk m) ((δ^[j]) r) hq
      change Submodule.Quotient.mk (p := N) (rsmul m (δ ((δ^[j]) r))) = 0 at hq'
      exact (Submodule.Quotient.mk_eq_zero N).mp hq'
  exact fun i j ↦ ⟨hσ i, hδ j⟩

/-- Proposition 2.6 (a)(3) (`\label{Propertycompletely}`): if `m · r · r' ∈ N` or
`m · σ(r) · r' ∈ N`, then `m · δ(r) · r' ∈ N`. -/
theorem IsCompletelyCompatible.mem_submodule_delta_of_sigma (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : IsCompletelyCompatible σ δ M)
    (N : Submodule Rᵐᵒᵖ M) {m : M} {r r' : R}
    (h : rsmul m (r * r') ∈ N ∨ rsmul m (σ r * r') ∈ N) :
    rsmul m (δ r * r') ∈ N := by
  have h_of_mul : ∀ a b : R, rsmul m (a * b) ∈ N → rsmul m (δ a * b) ∈ N := by
    intro a b hab
    have h1 := hM.mem_submodule_pow N hab 1 1
    have hσab : rsmul m (σ a * σ b) ∈ N := by
      have : rsmul m ((σ^[1]) (a * b)) ∈ N := h1.1
      simpa [map_mul] using this
    have hδab : rsmul m (δ (a * b)) ∈ N := by
      have : rsmul m ((δ^[1]) (a * b)) ∈ N := h1.2
      simpa using this
    have hqσ : rsmul (Submodule.Quotient.mk (p := N) (rsmul m (σ a))) (σ b) = 0 := by
      change Submodule.Quotient.mk (p := N) (rsmul (rsmul m (σ a)) (σ b)) = 0
      rw [← rsmul_mul]
      exact (Submodule.Quotient.mk_eq_zero N).mpr hσab
    have hqb : rsmul (Submodule.Quotient.mk (p := N) (rsmul m (σ a))) b = 0 :=
      (hM.1 N _ b).mpr hqσ
    have hqδb : rsmul (Submodule.Quotient.mk (p := N) (rsmul m (σ a))) (δ b) = 0 :=
      hM.2 N _ b hqb
    have hσaδb : rsmul m (σ a * δ b) ∈ N := by
      rw [rsmul_mul]
      exact (Submodule.Quotient.mk_eq_zero N).mp hqδb
    have hδ_expand : rsmul m (δ (a * b)) = rsmul m (σ a * δ b) + rsmul m (δ a * b) := by
      rw [δ.leibniz, rsmul_add]
      rfl
    rw [hδ_expand] at hδab
    have hsub := N.sub_mem hδab hσaδb
    simpa using hsub
  rcases h with hab | hσab
  · exact h_of_mul r r' hab
  · have hσ_eq : σ r * r' = σ (r * σ.symm r') := by
      rw [map_mul, σ.apply_symm_apply]
    rw [hσ_eq] at hσab
    have hqσ : rsmul (Submodule.Quotient.mk (p := N) m) (σ (r * σ.symm r')) = 0 := by
      change Submodule.Quotient.mk (p := N) (rsmul m (σ (r * σ.symm r'))) = 0
      exact (Submodule.Quotient.mk_eq_zero N).mpr hσab
    have hq : rsmul (Submodule.Quotient.mk (p := N) m) (r * σ.symm r') = 0 :=
      (hM.1 N _ _).mpr hqσ
    have hmul : rsmul m (r * σ.symm r') ∈ N :=
      (Submodule.Quotient.mk_eq_zero N).mp hq
    have hδ_symm : rsmul m (δ r * σ.symm r') ∈ N := h_of_mul r (σ.symm r') hmul
    have hqδ_symm : rsmul (Submodule.Quotient.mk (p := N) (rsmul m (δ r))) (σ.symm r') = 0 := by
      change Submodule.Quotient.mk (p := N) (rsmul (rsmul m (δ r)) (σ.symm r')) = 0
      rw [← rsmul_mul]
      exact (Submodule.Quotient.mk_eq_zero N).mpr hδ_symm
    have hqδ_r' : rsmul (Submodule.Quotient.mk (p := N) (rsmul m (δ r))) (σ (σ.symm r')) = 0 :=
      (hM.1 N _ (σ.symm r')).mp hqδ_symm
    rw [σ.apply_symm_apply] at hqδ_r'
    change Submodule.Quotient.mk (p := N) (rsmul (rsmul m (δ r)) r') = 0 at hqδ_r'
    rw [← rsmul_mul] at hqδ_r'
    exact (Submodule.Quotient.mk_eq_zero N).mp hqδ_r'

/-- Proposition 2.6 (a)(2) (`\label{Propertycompletely}`): if `m · r · r' ∈ N`, then
`m · σ(δ^[j](r)) · δ(r') ∈ N`, `m · σ^[i](δ(r)) · δ^[j](r') ∈ N`, `m · r · δ^[j](r') ∈ N`, and
`m · δ^[j](r) · r' ∈ N` for all `i, j ∈ ℕ`. -/
theorem IsCompletelyCompatible.mem_submodule_mul_pow (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : IsCompletelyCompatible σ δ M)
    (N : Submodule Rᵐᵒᵖ M) {m : M} {r r' : R} (hmrr' : rsmul m (r * r') ∈ N) :
    ∀ i j : ℕ,
      rsmul m (σ ((δ^[j]) r) * δ r') ∈ N ∧
      rsmul m ((σ^[i]) (δ r) * (δ^[j]) r') ∈ N ∧
      rsmul m (r * (δ^[j]) r') ∈ N ∧
      rsmul m ((δ^[j]) r * r') ∈ N := by
  have h1 : ∀ j : ℕ, rsmul m (r * (δ^[j]) r') ∈ N := by
    intro j
    rw [rsmul_mul] at hmrr' ⊢
    exact (hM.mem_submodule_pow N hmrr' 0 j).2
  have h2 : ∀ j : ℕ, rsmul m ((δ^[j]) r * r') ∈ N := by
    intro j
    induction j with
    | zero => simpa using hmrr'
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hM.mem_submodule_delta_of_sigma σ δ N (Or.inl ih)
  have hleft_pow : ∀ (a b : R) (k : ℕ), rsmul m (a * b) ∈ N →
      rsmul m ((σ^[k]) a * b) ∈ N := by
    intro a b k hab
    induction k with
    | zero => simpa using hab
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hq : rsmul (Submodule.Quotient.mk (p := N) (rsmul m ((σ^[k]) a))) b = 0 := by
        change Submodule.Quotient.mk (p := N) (rsmul (rsmul m ((σ^[k]) a)) b) = 0
        rw [← rsmul_mul]
        exact (Submodule.Quotient.mk_eq_zero N).mpr ih
      have hqσ : rsmul (Submodule.Quotient.mk (p := N) (rsmul m ((σ^[k]) a))) (σ b) = 0 :=
        (hM.1 N _ b).mp hq
      have hmulσ_raw : rsmul m ((σ^[k]) a * σ b) ∈ N := by
        rw [rsmul_mul]
        change Submodule.Quotient.mk (p := N) (rsmul (rsmul m ((σ^[k]) a)) (σ b)) = 0 at hqσ
        exact (Submodule.Quotient.mk_eq_zero N).mp hqσ
      have hq_all : rsmul (Submodule.Quotient.mk (p := N) m) ((σ^[k]) a * σ b) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).mpr hmulσ_raw
      have hq_next : rsmul (Submodule.Quotient.mk (p := N) m) (σ ((σ^[k]) a * σ b)) = 0 :=
        (hM.1 N _ _).mp hq_all
      have h_next : rsmul m (σ ((σ^[k]) a) * σ (σ b)) ∈ N := by
        rw [← map_mul]
        exact (Submodule.Quotient.mk_eq_zero N).mp hq_next
      have hq_step :
          rsmul (Submodule.Quotient.mk (p := N) (rsmul m (σ ((σ^[k]) a)))) (σ (σ b)) = 0 := by
        change Submodule.Quotient.mk (p := N) (rsmul (rsmul m (σ ((σ^[k]) a))) (σ (σ b))) = 0
        rw [← rsmul_mul]
        exact (Submodule.Quotient.mk_eq_zero N).mpr h_next
      have hq_final :
          rsmul (Submodule.Quotient.mk (p := N) (rsmul m (σ ((σ^[k]) a)))) (σ b) = 0 :=
        (hM.1 N _ (σ b)).mpr hq_step
      have hq_final2 :
          rsmul (Submodule.Quotient.mk (p := N) (rsmul m (σ ((σ^[k]) a)))) b = 0 :=
        (hM.1 N _ b).mpr hq_final
      rw [rsmul_mul]
      exact (Submodule.Quotient.mk_eq_zero N).mp hq_final2
  have h3 : ∀ j : ℕ, rsmul m (σ ((δ^[j]) r) * δ r') ∈ N := by
    intro j
    have hstep : rsmul m ((δ^[j]) r * δ r') ∈ N := by
      have hj := h2 j
      rw [rsmul_mul] at hj ⊢
      exact (hM.mem_submodule_pow N hj 0 1).2
    simpa using hleft_pow ((δ^[j]) r) (δ r') 1 hstep
  have h4 : ∀ i j : ℕ, rsmul m ((σ^[i]) (δ r) * (δ^[j]) r') ∈ N := by
    intro i j
    have hδr : rsmul m (δ r * (δ^[j]) r') ∈ N :=
      hM.mem_submodule_delta_of_sigma σ δ N (Or.inl (h1 j))
    exact hleft_pow (δ r) ((δ^[j]) r') i hδr
  exact fun i j ↦ ⟨h3 j, h4 i j, h1 j, h2 j⟩

/-- Proposition 2.6 (c) (`\label{Propertycompletely}`): if `σ` is bijective and `M` is completely
`(σ, δ)`-compatible, then `M` is completely `(σ', δ')`-compatible. -/
theorem IsCompletelyCompatible.inv (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : IsCompletelyCompatible σ δ M) :
    IsCompletelyCompatible (invSigma σ) (invDelta σ δ) M := by
  refine ⟨fun N q r ↦ ?_, fun N q r hqr ↦ ?_⟩
  · have h := hM.1 N q (σ.symm r)
    simpa [invSigma_apply, σ.apply_symm_apply] using h.symm
  · have hσ : rsmul q (σ.symm r) = 0 := by
      have h := hM.1 N q (σ.symm r)
      rw [σ.apply_symm_apply] at h
      exact h.mpr hqr
    have hδ := hM.2 N q (σ.symm r) hσ
    simpa [invDelta_apply, rsmul_neg] using hδ

/-- Every submodule `N` of a completely `(σ, δ)`-compatible module `M` is closed under right
multiplication by `σ(r)` and `δ(r)`. -/
theorem IsCompletelyCompatible.rsmul_mem_of_mem {σ δ : R → R} {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : IsCompletelyCompatible σ δ M)
    (N : Submodule Rᵐᵒᵖ M) {n : M} (hn : n ∈ N) (r : R) :
    rsmul n (σ r) ∈ N ∧ rsmul n (δ r) ∈ N := by
  let L : Submodule Rᵐᵒᵖ M := Submodule.span Rᵐᵒᵖ {rsmul n r}
  have hL_le : L ≤ N := (Submodule.span_singleton_le_iff_mem _ N).mpr (N.smul_mem (op r) hn)
  have hnr : rsmul n r ∈ L := Submodule.subset_span (Set.mem_singleton _)
  have h1 := hM.mem_submodule_pow L hnr 1 1
  exact ⟨hL_le (by simpa using h1.1), hL_le (by simpa using h1.2)⟩

/-- Every submodule `N` of a completely `(σ, δ)`-compatible module `M` is closed under `wordSum`
actions `n · f_k^i(r)`. -/
theorem IsCompletelyCompatible.rsmul_wordSum_mem (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : IsCompletelyCompatible σ δ M)
    (N : Submodule Rᵐᵒᵖ M) {n : M} (hn : n ∈ N) (k i : ℕ) (r : R) :
    rsmul n (wordSum σ δ k i r) ∈ N := by
  have hinv := hM.inv σ δ
  induction k generalizing i r with
  | zero =>
    cases i with
    | zero => simpa using N.smul_mem (op r) hn
    | succ i => simp
  | succ k ih =>
    cases i with
    | zero =>
      rw [wordSum_zero_col, Function.iterate_succ_apply, ← wordSum_zero_col]
      exact ih 0 (invDelta σ δ r)
    | succ i =>
      rw [wordSum_succ_succ_right, rsmul_add]
      exact N.add_mem (ih i (σ.symm r)) (ih (i + 1) (invDelta σ δ r))

/-- Example 2.5 (1): a simple `(σ, δ)`-compatible module is completely `(σ, δ)`-compatible. -/
theorem IsCompletelyCompatible.of_isSimpleModule {σ δ : R → R} {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [IsSimpleModule Rᵐᵒᵖ M] (hM : IsCompatible σ δ M) :
    IsCompletelyCompatible σ δ M := by
  refine ⟨fun N q r ↦ ?_, fun N q r hqr ↦ ?_⟩
  · rcases eq_bot_or_eq_top N with rfl | rfl
    · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective ⊥ q
      change (Submodule.Quotient.mk (p := (⊥ : Submodule Rᵐᵒᵖ M)) (rsmul m r) = 0 ↔
        Submodule.Quotient.mk (p := (⊥ : Submodule Rᵐᵒᵖ M)) (rsmul m (σ r)) = 0)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
      exact hM.1 m r
    · have : Subsingleton (M ⧸ (⊤ : Submodule Rᵐᵒᵖ M)) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      simp [Subsingleton.elim q 0]
  · rcases eq_bot_or_eq_top N with rfl | rfl
    · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective ⊥ q
      change Submodule.Quotient.mk (p := (⊥ : Submodule Rᵐᵒᵖ M)) (rsmul m r) = 0 at hqr
      change Submodule.Quotient.mk (p := (⊥ : Submodule Rᵐᵒᵖ M)) (rsmul m (δ r)) = 0
      rw [Submodule.Quotient.mk_eq_zero] at hqr ⊢
      exact hM.2 m r hqr
    · have : Subsingleton (M ⧸ (⊤ : Submodule Rᵐᵒᵖ M)) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      simp [Subsingleton.elim q 0]

/-- Example 2.5 (2): for a commutative local ring `K` with maximal ideal `𝔪`, `σ : K ≃+* K`, and
`δ` a `σ`-derivation with `δ(𝔪) ⊆ 𝔪`, `K ⧸ 𝔪` is completely `(σ, δ)`-compatible. -/
theorem isCompletelyCompatible_residueField {K : Type u} [CommRing K] [IsLocalRing K]
    (σ : K ≃+* K) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδm : ∀ r ∈ IsLocalRing.maximalIdeal K, δ r ∈ IsLocalRing.maximalIdeal K) :
    IsCompletelyCompatible σ δ (K ⧸ IsLocalRing.maximalIdeal K) := by
  let m := IsLocalRing.maximalIdeal K
  have hnt : Nontrivial (K ⧸ m) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top inferInstance)
  have hsimple : IsSimpleModule Kᵐᵒᵖ (K ⧸ m) := by
    refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun L ↦ ?_ }
    by_cases hL : L = ⊥
    · exact Or.inl hL
    · right
      obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff L).mp hL
      obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective m x
      have hx₀_notMem : x₀ ∉ m := by
        intro hmem
        exact hx0 ((Submodule.Quotient.mk_eq_zero m).mpr hmem)
      have hunit : IsUnit x₀ := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hx₀_notMem
      obtain ⟨u, rfl⟩ := hunit
      rw [eq_top_iff]
      intro y _
      obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective m y
      have h1 : Submodule.Quotient.mk (p := m) (1 : K) ∈ L := by
        have hsmul := L.smul_mem (op (↑u⁻¹ : K)) hxL
        have hmul : op (↑u⁻¹ : K) • Submodule.Quotient.mk (p := m) (↑u : K) =
            Submodule.Quotient.mk (p := m) (1 : K) := by
          change Submodule.Quotient.mk (p := m) ((↑u : K) * (↑u⁻¹ : K)) = _
          simp
        rwa [hmul] at hsmul
      have hy := L.smul_mem (op y₀) h1
      have hmul2 : op y₀ • Submodule.Quotient.mk (p := m) (1 : K) =
          Submodule.Quotient.mk (p := m) y₀ := by
        change Submodule.Quotient.mk (p := m) ((1 : K) * y₀) = _
        simp
      rwa [hmul2] at hy
  refine IsCompletelyCompatible.of_isSimpleModule ⟨fun q r ↦ ?_, fun q r hqr ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective m q
    change (Ideal.Quotient.mk m (s * r) = 0 ↔ Ideal.Quotient.mk m (s * σ r) = 0)
    simp only [Ideal.Quotient.eq_zero_iff_mem]
    by_cases hs : s ∈ m
    · simp [Ideal.mul_mem_right _ m hs]
    · have hunit : IsUnit s := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hs
      obtain ⟨u, rfl⟩ := hunit
      have hunit_iff : ∀ a : K, (↑u : K) * a ∈ m ↔ a ∈ m := fun a ↦
        ⟨fun h ↦ by simpa [← mul_assoc] using m.mul_mem_left (↑u⁻¹ : K) h,
         fun h ↦ m.mul_mem_left (↑u : K) h⟩
      have hσm : m.map σ.toRingHom = m :=
        IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv σ)
      simp only [hunit_iff]
      constructor
      · intro hr
        rw [← hσm]
        exact Ideal.mem_map_of_mem _ hr
      · intro hσr
        rw [← hσm] at hσr
        obtain ⟨y, hy, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective _ σ.surjective).mp hσr
        exact σ.injective hy_eq ▸ hy
  · obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective m q
    change Ideal.Quotient.mk m (s * r) = 0 at hqr
    change Ideal.Quotient.mk m (s * δ r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem] at hqr ⊢
    by_cases hs : s ∈ m
    · exact Ideal.mul_mem_right _ m hs
    · have hunit : IsUnit s := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hs
      obtain ⟨u, rfl⟩ := hunit
      have hr : r ∈ m := by
        simpa [← mul_assoc] using m.mul_mem_left (↑u⁻¹ : K) hqr
      exact m.mul_mem_left (↑u : K) (hδm r hr)

end Compatibility

end Papers.arxiv_2408_07073
