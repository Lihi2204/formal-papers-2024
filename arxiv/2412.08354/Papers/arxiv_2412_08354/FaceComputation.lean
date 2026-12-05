module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2412_08354.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2412_08354.ConsecutivePhase
import Papers.arxiv_2412_08354.NewtonPolyhedron
import Papers.arxiv_2412_08354.SingularityBounds
import Papers.arxiv_2412_08354.StationaryPhase

/-!
# Face Function Preliminaries and Degenerate Cone Base Cases (Section 4.1)

This module formalizes the foundational definitions, rational-denominator helpers, geometric-series
evaluation, Thom--Sebastiani region symmetry, and degenerate cone base cases (`u = 0` and `v = 0`)
from Section 4.1 ("Computations on face functions") of Quy Thuong Lê and Hoang Long Nguyen,
*The Igusa local zeta function of certain Thom-Sebastiani type functions* (`arXiv:2412.08354`),
under standard Lean axioms:

1. Shifted face integral `faceZeta` (`Z_{c,d}(s)`), rational-denominator polynomials
   `poleFactorPoly` (`aeval_poleFactorPoly`), common-denominator addition
   (`poleFactorProd_ratPoly_add`), simplicial monoid-cone splitting (`natCone_split_head`),
   multi-index geometric series (`tsum_natCone_inv_qPow_eq_rat`), and `Equiv.sumComm` symmetry
   (`igusaZetaRegion_prodRegion_thomSebastiani_symm`).
2. Degenerate cone base cases `u = 0` (`faceComputation_zero_left`) and `v = 0`
   (`faceComputation_zero_right`), proved via truncation above `2 * c(f_τ, (𝒪ˣ)^n) + 1`,
   Corollary `second-important`, and Lemma `first-important`.

## Main declarations

* `Papers.arxiv_2412_08354.faceZeta`, `faceZeta_def`
* `Papers.arxiv_2412_08354.poleFactorPoly`, `poleFactorPoly_def`, `aeval_poleFactorPoly`
* `Papers.arxiv_2412_08354.poleFactorProd_ratPoly_add`, `natCone_split_head`
* `Papers.arxiv_2412_08354.tsum_natCone_inv_qPow_eq_rat`
* `Papers.arxiv_2412_08354.igusaZetaRegion_prodRegion_thomSebastiani_symm`
* `Papers.arxiv_2412_08354.faceComputation_zero_left`, `faceComputation_zero_right`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 4.1 (L444--493, L558--578): `faceZeta`, `poleFactorPoly`,
    `tsum_natCone_inv_qPow_eq_rat`, `faceComputation_zero_left`, `faceComputation_zero_right`.
-/

public section

open Filter MeasureTheory Set ValuativeRel
open scoped Polynomial

namespace Papers.arxiv_2412_08354

/-! ### Part 1: Core Definitions and Rational-Denominator Helpers -/

section DefinitionsAndHelpers

/-- The shifted regional face integral `Z_{c,d}(s) = Z_{Δ₁ × Δ₂}(π^c f_τ ⊕ π^d g_γ; s)`. -/
noncomputable def faceZeta (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (τ : Set (ι → ℝ)) (γ : Set (κ → ℝ))
    (a : α → ι → ℕ) (b : β → κ → ℕ) (c d : ℕ) (s : ℂ) : ℂ :=
  igusaZetaRegion K (prodRegion (natCone a) (natCone b))
    (thomSebastiani (MvPolynomial.C (π ^ c) * facePoly f τ)
      (MvPolynomial.C (π ^ d) * facePoly g γ)) s

/-- Defining formula for `faceZeta`. -/
theorem faceZeta_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (τ : Set (ι → ℝ)) (γ : Set (κ → ℝ))
    (a : α → ι → ℕ) (b : β → κ → ℕ) (c d : ℕ) (s : ℂ) :
    faceZeta K π f g τ γ a b c d s =
      igusaZetaRegion K (prodRegion (natCone a) (natCone b))
        (thomSebastiani (MvPolynomial.C (π ^ c) * facePoly f τ)
          (MvPolynomial.C (π ^ d) * facePoly g γ)) s := by rfl

/-- Univariate rational polynomial `P_{a,b} ∈ ℚ[X]` evaluating at `q^{-s}` to
`poleFactor K f g a b s = 1 - q^{c_{a,b}(s)}`. -/
noncomputable def poleFactorPoly (K : Type*) [Field K] [ValuativeRel K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) : ℚ[X] :=
  let mf := supportMinNat f a
  let mg := supportMinNat g b
  if mf = 0 ∨ mg = 0 then 1
  else
    let l := Nat.lcm mf mg
    let e := mf / Nat.gcd mf mg
    let e' := mg / Nat.gcd mf mg
    1 - Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ (e * vecWeight b + e' * vecWeight a)) *
      Polynomial.X ^ l

/-- Defining formula for `poleFactorPoly`. -/
theorem poleFactorPoly_def (K : Type*) [Field K] [ValuativeRel K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) :
    poleFactorPoly K f g a b =
      let mf := supportMinNat f a
      let mg := supportMinNat g b
      if mf = 0 ∨ mg = 0 then 1
      else
        let l := Nat.lcm mf mg
        let e := mf / Nat.gcd mf mg
        let e' := mg / Nat.gcd mf mg
        1 - Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ (e * vecWeight b + e' * vecWeight a)) *
          Polynomial.X ^ l := by rfl

/-- Evaluates `Polynomial.C ((Nat.card 𝓀[K] : ℚ)⁻¹ ^ ν) * Polynomial.X ^ μ` at `q^{-s}` as
`q^{-μ s - ν}`. -/
theorem cpow_neg_mul_sub_natCast {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (μ ν : ℕ) (s : ℂ) :
    (Nat.card 𝓀[K] : ℂ) ^ (-(μ : ℂ) * s - (ν : ℂ)) =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s))
        (Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ ν) * Polynomial.X ^ μ) := by
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let q : ℂ := (Nat.card 𝓀[K] : ℂ)
  have h1 : (q⁻¹) ^ ν = q ^ (-(ν : ℂ)) := by
    rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
  have h2 : (q ^ (-s)) ^ μ = q ^ (-(μ : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast,
    Rat.cast_inv, Rat.cast_natCast]
  dsimp only [q] at h1 h2
  rw [h1, h2, ← Complex.cpow_add _ _ hq0]
  congr 1
  ring

/-- Evaluating `poleFactorPoly K f g a b` at `q^{-s}` yields `poleFactor K f g a b s`. -/
theorem aeval_poleFactorPoly (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ) :
    Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (poleFactorPoly K f g a b) =
      poleFactor K f g a b s := by
  rw [poleFactorPoly_def]
  dsimp only
  by_cases h0 : supportMinNat f a = 0 ∨ supportMinNat g b = 0
  · simp only [h0, ↓reduceIte, map_one, poleFactor_eq_one_of_zero K f g a b s h0]
  · simp only [h0, ↓reduceIte]
    push Not at h0
    have hf : 0 < supportMinNat f a := Nat.pos_of_ne_zero h0.1
    have hg : 0 < supportMinNat g b := Nat.pos_of_ne_zero h0.2
    rw [poleFactor_of_pos K f g a b s hf hg, map_sub, map_one, ← cpow_neg_mul_sub_natCast]
    congr 2
    push_cast
    ring

/-- Combines two rational-function expressions with denominator `(1 - q^{-1-s})` times products
of `poleFactor` over subsets `S₁, S₂ ⊆ S` into a single fraction over the common superset `S`. -/
theorem poleFactorProd_ratPoly_add {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (vec : α → (ι → ℕ) × (κ → ℕ))
    {S₁ S₂ S : Finset α} (hS₁ : S₁ ⊆ S) (hS₂ : S₂ ⊆ S)
    (P₁ P₂ : ℚ[X]) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₁ /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ p ∈ S₁, poleFactor K f g (vec p).1 (vec p).2 s) +
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₂ /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ p ∈ S₂, poleFactor K f g (vec p).1 (vec p).2 s) =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ p ∈ S, poleFactor K f g (vec p).1 (vec p).2 s) := by
  classical
  refine ⟨P₁ * (∏ p ∈ S \ S₁, poleFactorPoly K f g (vec p).1 (vec p).2) +
      P₂ * (∏ p ∈ S \ S₂, poleFactorPoly K f g (vec p).1 (vec p).2), fun s hs ↦ ?_⟩
  let T : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-s)
  let d₀ : ℂ := 1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)
  let pf : α → ℂ := fun p ↦ poleFactor K f g (vec p).1 (vec p).2 s
  have hd₀ : d₀ ≠ 0 := one_sub_q_pow_neg_one_sub_ne_zero hs
  have hpf_ne : ∀ U : Finset α, ∏ p ∈ U, pf p ≠ 0 := fun U ↦
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ poleFactor_ne_zero f g (vec p).1 (vec p).2 hs
  have haeval_prod : ∀ U : Finset α,
      Polynomial.aeval T (∏ p ∈ U, poleFactorPoly K f g (vec p).1 (vec p).2) =
        ∏ p ∈ U, pf p := fun U ↦ by
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ aeval_poleFactorPoly K f g (vec p).1 (vec p).2 s
  have hwiden : ∀ {U : Finset α} (hU : U ⊆ S) (Q : ℚ[X]),
      Polynomial.aeval T Q / (d₀ * ∏ p ∈ U, pf p) =
        (Polynomial.aeval T Q * ∏ p ∈ S \ U, pf p) / (d₀ * ∏ p ∈ S, pf p) := by
    intro U hU Q
    have hprod : ∏ p ∈ S, pf p = (∏ p ∈ S \ U, pf p) * ∏ p ∈ U, pf p :=
      (Finset.prod_sdiff hU).symm
    rw [hprod]
    have h1 : ∏ p ∈ S \ U, pf p ≠ 0 := hpf_ne (S \ U)
    have h2 : ∏ p ∈ U, pf p ≠ 0 := hpf_ne U
    field_simp
  rw [hwiden hS₁ P₁, hwiden hS₂ P₂, ← add_div, map_add, map_mul, map_mul,
    haeval_prod (S \ S₁), haeval_prod (S \ S₂)]

/-- Uniqueness of natural-number coordinates in `natCone a` when `a` is `ℝ`-linearly
independent. -/
theorem natCone_rep_inj {ι α : Type*} [Fintype α] {a : α → ι → ℕ}
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ))) {k₁ k₂ : α → ℕ}
    (h : (fun r ↦ ((∑ i, k₁ i * a i r : ℕ) : ℝ)) = fun r ↦ ((∑ i, k₂ i * a i r : ℕ) : ℝ)) :
    k₁ = k₂ := by
  have hzero : ∑ i : α, ((k₁ i : ℝ) - (k₂ i : ℝ)) • (fun r ↦ (a i r : ℝ)) = 0 := by
    funext r
    have hr := congr_fun h r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Nat.cast_sum, Nat.cast_mul] at hr ⊢
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hr
  have hcoeff := Fintype.linearIndependent_iff.mp ha_li _ hzero
  funext i
  exact Nat.cast_injective (sub_eq_zero.mp (hcoeff i))

private lemma natCone_split_prefix {ι : Type*} {u : ℕ} (a : Fin (u + 1) → ι → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ))) (L : ℕ) :
    natCone a =
        (⋃ l₀ ∈ Finset.range L,
          (fun y ↦ (fun r ↦ ((l₀ * a 0 r : ℕ) : ℝ)) + y) '' natCone (a ∘ Fin.succ)) ∪
          ((fun y ↦ (fun r ↦ ((L * a 0 r : ℕ) : ℝ)) + y) '' natCone a) ∧
      ((Finset.range L : Set ℕ).PairwiseDisjoint fun l₀ ↦
        (fun y ↦ (fun r ↦ ((l₀ * a 0 r : ℕ) : ℝ)) + y) '' natCone (a ∘ Fin.succ)) ∧
      Disjoint
        (⋃ l₀ ∈ Finset.range L,
          (fun y ↦ (fun r ↦ ((l₀ * a 0 r : ℕ) : ℝ)) + y) '' natCone (a ∘ Fin.succ))
        ((fun y ↦ (fun r ↦ ((L * a 0 r : ℕ) : ℝ)) + y) '' natCone a) := by
  have hmem_slice : ∀ (l₀ : ℕ) (x : ι → ℝ),
      x ∈ (fun y ↦ (fun r ↦ ((l₀ * a 0 r : ℕ) : ℝ)) + y) '' natCone (a ∘ Fin.succ) ↔
        ∃ k : Fin u → ℕ,
          x = fun r ↦ ((∑ i : Fin (u + 1),
            (Fin.cons l₀ k : Fin (u + 1) → ℕ) i * a i r : ℕ) : ℝ) := by
    intro l₀ x
    simp only [Set.mem_image, mem_natCone_iff, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨k, funext fun r ↦ ?_⟩
      simp [Pi.add_apply, Fin.sum_univ_succ, Nat.cast_add]
    · rintro ⟨k, rfl⟩
      refine ⟨fun r ↦ ((∑ j : Fin u, k j * a (Fin.succ j) r : ℕ) : ℝ), ⟨k, rfl⟩, funext fun r ↦ ?_⟩
      simp [Pi.add_apply, Fin.sum_univ_succ, Nat.cast_add]
  have hmem_tail : ∀ x : ι → ℝ,
      x ∈ (fun y ↦ (fun r ↦ ((L * a 0 r : ℕ) : ℝ)) + y) '' natCone a ↔
        ∃ k : Fin (u + 1) → ℕ, x = fun r ↦
          ((∑ i : Fin (u + 1), (if i = 0 then L + k 0 else k i) * a i r : ℕ) : ℝ) := by
    intro x
    simp only [Set.mem_image, mem_natCone_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨k, funext fun r ↦ ?_⟩
      simp [Pi.add_apply, Fin.sum_univ_succ, add_mul, Nat.cast_add, add_assoc]
    · rintro ⟨k, rfl⟩
      refine ⟨fun r ↦ ((∑ i : Fin (u + 1), k i * a i r : ℕ) : ℝ), ⟨k, rfl⟩, funext fun r ↦ ?_⟩
      simp [Pi.add_apply, Fin.sum_univ_succ, add_mul, Nat.cast_add, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, mem_natCone_iff]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk0 : k 0 < L
      · left
        refine ⟨k 0, hk0, (hmem_slice (k 0) _).mpr ⟨k ∘ Fin.succ, funext fun r ↦ ?_⟩⟩
        simp [Fin.sum_univ_succ]
      · right
        refine (hmem_tail _).mpr ⟨fun i ↦ if i = 0 then k 0 - L else k i, funext fun r ↦ ?_⟩
        simp only [Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero]
        rw [Nat.add_sub_cancel' (not_lt.mp hk0)]
    · rintro (⟨l₀, _, hx⟩ | hx)
      · obtain ⟨k, rfl⟩ := (hmem_slice l₀ x).mp hx
        exact ⟨(Fin.cons l₀ k : Fin (u + 1) → ℕ), rfl⟩
      · obtain ⟨k, rfl⟩ := (hmem_tail x).mp hx
        exact ⟨fun i ↦ if i = 0 then L + k 0 else k i, rfl⟩
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨k₁, hx₁'⟩ := (hmem_slice l₁ x).mp hx₁
    obtain ⟨k₂, hx₂'⟩ := (hmem_slice l₂ x).mp hx₂
    have hfun := natCone_rep_inj ha_li (hx₁'.symm.trans hx₂')
    have h0 := congr_fun hfun 0
    simp only [Fin.cons_zero] at h0
    exact hne h0
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [Set.mem_iUnion, Finset.mem_range] at hx₁
    rcases hx₁ with ⟨l₀, hl₀, hx₁⟩
    obtain ⟨k₁, hx₁'⟩ := (hmem_slice l₀ x).mp hx₁
    obtain ⟨k₂, hx₂'⟩ := (hmem_tail x).mp hx₂
    have hfun := natCone_rep_inj ha_li (hx₁'.symm.trans hx₂')
    have h0 := congr_fun hfun 0
    simp only [Fin.cons_zero, ↓reduceIte] at h0
    omega

/-- Disjoint decomposition of `natCone a` for `a : Fin (u + 1) → ι → ℕ` linearly independent over
`ℝ` into `natCone (a ∘ Fin.succ)` and the `a 0`-shifted cone `(a 0 + ·) '' natCone a`. -/
theorem natCone_split_head {ι : Type*} {u : ℕ} (a : Fin (u + 1) → ι → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ))) :
    natCone a = natCone (a ∘ Fin.succ) ∪
        ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a) ∧
      Disjoint (natCone (a ∘ Fin.succ))
        ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a) := by
  have hs := natCone_split_prefix a ha_li 1
  have h0 : (⋃ l₀ ∈ Finset.range 1,
      (fun y ↦ (fun r ↦ ((l₀ * a 0 r : ℕ) : ℝ)) + y) '' natCone (a ∘ Fin.succ)) =
      natCone (a ∘ Fin.succ) := by
    have hzero : (fun y ↦ (fun r ↦ ((0 * a 0 r : ℕ) : ℝ)) + y) = id := by
      ext y r; simp
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_one_iff]
    exact ⟨fun ⟨l₀, hl₀, hx⟩ ↦ by subst hl₀; rwa [hzero, Set.image_id] at hx,
      fun hx ↦ ⟨0, rfl, by rwa [hzero, Set.image_id]⟩⟩
  have h1 : (fun y ↦ (fun r ↦ ((1 * a 0 r : ℕ) : ℝ)) + y) =
      (fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) := by
    ext y r
    simp
  rw [h0, h1] at hs
  exact ⟨hs.1, hs.2.2⟩

/-- The integer monoid cone of an empty generator family is `{(0 : ι → ℝ)}`. -/
theorem natCone_isEmpty {ι α : Type*} [Fintype α] [IsEmpty α] (a : α → ι → ℕ) :
    natCone a = {(0 : ι → ℝ)} := by
  ext x
  simp only [mem_natCone_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ by subst hk; ext r; simp, fun h ↦ ⟨isEmptyElim, by subst h; ext r; simp⟩⟩

private lemma tsum_prod_inv_qPow_aux {v : ℕ} (r : Fin v → ℂ) (hr : ∀ j, ‖r j‖ < 1) :
    Summable (fun c : Fin v → ℕ ↦ ‖∏ j : Fin v, (r j) ^ (c j)‖) ∧
      ∑' c : Fin v → ℕ, ∏ j : Fin v, (r j) ^ (c j) = ∏ j : Fin v, (1 - r j)⁻¹ := by
  induction v with
  | zero =>
    have h1 : (fun c : Fin 0 → ℕ ↦ ‖∏ j : Fin 0, (r j) ^ (c j)‖) = fun _ ↦ (1 : ℝ) := by
      ext c; simp
    have h2 : (fun c : Fin 0 → ℕ ↦ ∏ j : Fin 0, (r j) ^ (c j)) = fun _ ↦ (1 : ℂ) := by
      ext c; simp
    rw [h1, h2, Fin.prod_univ_zero]
    exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype, Fintype.sum_unique]⟩
  | succ v ih =>
    let e : ℕ × (Fin v → ℕ) ≃ (Fin (v + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun c ↦ (c 0, c ∘ Fin.succ)
        left_inv := fun p ↦ Prod.ext rfl (funext fun j ↦ rfl)
        right_inv := fun c ↦ Fin.cons_self_tail c }
    have hprod : ∀ p : ℕ × (Fin v → ℕ),
        (∏ j : Fin (v + 1), (r j) ^ (e p j)) =
          (r 0) ^ p.1 * ∏ j : Fin v, (r (Fin.succ j)) ^ (p.2 j) := fun p ↦ by
      rw [Fin.prod_univ_succ]
      change (r 0) ^ ((Fin.cons p.1 p.2 : Fin (v + 1) → ℕ) 0) *
          ∏ j : Fin v, (r (Fin.succ j)) ^ ((Fin.cons p.1 p.2 : Fin (v + 1) → ℕ) (Fin.succ j)) = _
      simp only [Fin.cons_zero, Fin.cons_succ]
    have hs0 : Summable (fun n : ℕ ↦ ‖(r 0) ^ n‖) := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hr 0)
    obtain ⟨hsv, htv⟩ := ih (r ∘ Fin.succ) (fun j ↦ hr (Fin.succ j))
    dsimp only [Function.comp_apply] at hsv htv
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      change Summable (fun p : ℕ × (Fin v → ℕ) ↦ ‖∏ j : Fin (v + 1), (r j) ^ (e p j)‖)
      simp_rw [hprod]
      exact hs0.mul_norm hsv
    · rw [← e.tsum_eq]
      change (∑' p : ℕ × (Fin v → ℕ), ∏ j : Fin (v + 1), (r j) ^ (e p j)) = _
      simp_rw [hprod]
      rw [← tsum_mul_tsum_of_summable_norm hs0 hsv, htv, tsum_geometric_of_norm_lt_one (hr 0),
        Fin.prod_univ_succ]

private lemma summable_and_tsum_natCone_inv_qPow {κ : Type*} [Fintype κ] {v : ℕ}
    (b : Fin v → κ → ℕ) (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)))
    {q : ℕ} (hq : 1 < q) :
    Summable (fun k : {k : κ → ℕ // (fun t ↦ (k t : ℝ)) ∈ natCone b} ↦
        ((q : ℂ) ^ (-(vecWeight k.1 : ℂ)))) ∧
      ∑' k : {k : κ → ℕ // (fun t ↦ (k t : ℝ)) ∈ natCone b},
          ((q : ℂ) ^ (-(vecWeight k.1 : ℂ))) =
        ((∏ j : Fin v, (1 - (q : ℚ)⁻¹ ^ vecWeight (b j))⁻¹ : ℚ) : ℂ) := by
  let e : (Fin v → ℕ) ≃ {k : κ → ℕ // (fun t ↦ (k t : ℝ)) ∈ natCone b} :=
    { toFun := fun c ↦ ⟨fun t ↦ ∑ j : Fin v, c j * b j t, mem_natCone_iff.mpr ⟨c, rfl⟩⟩
      invFun := fun k ↦ Classical.choose (mem_natCone_iff.mp k.2)
      left_inv := fun c ↦ by
        have hmem : (fun t ↦ ((∑ j : Fin v, c j * b j t : ℕ) : ℝ)) ∈ natCone b :=
          mem_natCone_iff.mpr ⟨c, rfl⟩
        exact (natCone_rep_inj hb_li (Classical.choose_spec (mem_natCone_iff.mp hmem))).symm
      right_inv := fun k ↦ by
        have hspec := Classical.choose_spec (mem_natCone_iff.mp k.2)
        ext t
        exact Nat.cast_injective (congr_fun hspec t).symm }
  let r : Fin v → ℂ := fun j ↦ (q : ℂ)⁻¹ ^ vecWeight (b j)
  have hr : ∀ j : Fin v, ‖r j‖ < 1 := fun j ↦ by
    have hne0 : b j ≠ 0 := fun h0 ↦ hb_li.ne_zero j (funext fun t ↦ by simp [h0])
    have hwt : 0 < vecWeight (b j) := by
      rw [vecWeight_def]
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hne0
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨t, Finset.mem_univ t, Nat.pos_of_ne_zero ht⟩
    have hnorm : ‖r j‖ = (q : ℝ)⁻¹ ^ vecWeight (b j) := by
      simp [r, norm_pow, norm_inv]
    rw [hnorm]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)) hwt.ne'
  have hterm : ∀ c : Fin v → ℕ,
      (q : ℂ) ^ (-(vecWeight (e c).1 : ℂ)) = ∏ j : Fin v, (r j) ^ (c j) := fun c ↦ by
    have hwt : vecWeight (e c).1 = ∑ j : Fin v, c j * vecWeight (b j) := by
      rw [vecWeight_def]
      simp only [e, Equiv.coe_fn_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, vecWeight_def]
    rw [hwt, Complex.cpow_neg, Complex.cpow_natCast, ← inv_pow,
      show ∏ j : Fin v, (r j) ^ (c j) = (q : ℂ)⁻¹ ^ ∑ j : Fin v, c j * vecWeight (b j) by
        simp_rw [r, ← pow_mul, Finset.prod_pow_eq_pow_sum, mul_comm]]
  obtain ⟨hs_norm, htsum⟩ := tsum_prod_inv_qPow_aux r hr
  refine ⟨?_, ?_⟩
  · rw [← e.summable_iff]
    change Summable fun c : Fin v → ℕ ↦ (q : ℂ) ^ (-(vecWeight (e c).1 : ℂ))
    simp_rw [hterm]
    exact hs_norm.of_norm
  · rw [← e.tsum_eq]
    change (∑' c : Fin v → ℕ, (q : ℂ) ^ (-(vecWeight (e c).1 : ℂ))) = _
    simp_rw [hterm, htsum]
    push_cast
    rfl

/-- For an `ℝ`-linearly independent family `b : Fin v → κ → ℕ` and integer `q > 1`, the geometric
series `∑' k ∈ natCone b, q^{-|k|}` evaluates to `∏ j, (1 - q^{-|b j|})⁻¹`. -/
theorem tsum_natCone_inv_qPow_eq_rat {κ : Type*} [Fintype κ] {v : ℕ}
    (b : Fin v → κ → ℕ) (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)))
    {q : ℕ} (hq : 1 < q) :
    ∑' k : {k : κ → ℕ // (fun t ↦ (k t : ℝ)) ∈ natCone b},
        ((q : ℂ) ^ (-(vecWeight k.1 : ℂ))) =
      ((∏ j : Fin v, (1 - (q : ℚ)⁻¹ ^ vecWeight (b j))⁻¹ : ℚ) : ℂ) :=
  (summable_and_tsum_natCone_inv_qPow b hb_li hq).2

/-- Symmetry of `igusaZetaRegion` on `prodRegion` for a Thom--Sebastiani sum `f ⊕ g`. -/
theorem igusaZetaRegion_prodRegion_thomSebastiani_symm
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Set (ι → ℝ)) (B : Set (κ → ℝ))
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K]) (s : ℂ) :
    igusaZetaRegion K (prodRegion A B) (thomSebastiani f g) s =
      igusaZetaRegion K (prodRegion B A) (thomSebastiani g f) s := by
  let e : (κ ⊕ ι → K) ≃ᵐ (ι ⊕ κ → K) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ K) (Equiv.sumComm κ ι)
  have hmp : MeasurePreserving e (localSpaceHaar K (κ ⊕ ι)) (localSpaceHaar K (ι ⊕ κ)) := by
    rw [localSpaceHaar_def, localSpaceHaar_def]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ⊕ κ ↦ TauCeti.localAddHaar K)
      (Equiv.sumComm κ ι)
  have he_apply : ∀ (z : κ ⊕ ι → K), e z = Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl) := fun z ↦ by
    funext u
    cases u with
    | inl i => simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    | inr j => simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre : e ⁻¹' valuationRegion K (prodRegion A B) = valuationRegion K (prodRegion B A) := by
    ext z
    simp only [Set.mem_preimage, mem_valuationRegion_iff, mem_prodRegion_iff]
    constructor
    · rintro ⟨k, ⟨hA, hB⟩, hk⟩
      refine ⟨k ∘ Equiv.sumComm κ ι, ⟨hB, hA⟩, fun u ↦ ?_⟩
      cases u with
      | inl j => simpa [he_apply] using hk (Sum.inr j)
      | inr i => simpa [he_apply] using hk (Sum.inl i)
    · rintro ⟨k, ⟨hB, hA⟩, hk⟩
      refine ⟨k ∘ Equiv.sumComm ι κ, ⟨hA, hB⟩, fun u ↦ ?_⟩
      cases u with
      | inl i => simpa [he_apply] using hk (Sum.inr i)
      | inr j => simpa [he_apply] using hk (Sum.inl j)
  have hint : ∀ z : κ ⊕ ι → K,
      igusaIntegrand K (thomSebastiani f g) s (e z) =
        igusaIntegrand K (thomSebastiani g f) s z := fun z ↦ by
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := funext fun u ↦ by cases u <;> rfl
    rw [igusaIntegrand_def, igusaIntegrand_def, he_apply, evalInt_thomSebastiani]
    conv_rhs => rw [hz, evalInt_thomSebastiani]
    rw [add_comm]
  rw [igusaZetaRegion_def, igusaZetaSet_def, ← hmp.setIntegral_preimage_emb e.measurableEmbedding,
    hpre, igusaZetaRegion_def, igusaZetaSet_def]
  congr 1
  ext z
  exact hint z

/-- Monomial scaling by the zero vector leaves every polynomial unchanged. -/
theorem monomialScale_zero_vec {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (f : MvPolynomial ι R) : monomialScale π (0 : ι → ℕ) f = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Multiplying a polynomial over an integral domain by a nonzero constant preserves its
support. -/
theorem support_C_mul_eq {ι R : Type*} [CommRing R] [IsDomain R] {c : R} (hc : c ≠ 0)
    (f : MvPolynomial ι R) : (MvPolynomial.C c * f).support = f.support := by
  ext ω
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero, hc,
    false_or]

/-- Constant multiplication commutes with restricting to a face polynomial `facePoly`. -/
theorem facePoly_C_mul {ι R : Type*} [CommRing R] (c : R) (f : MvPolynomial ι R)
    (τ : Set (ι → ℝ)) : facePoly (MvPolynomial.C c * f) τ = MvPolynomial.C c * facePoly f τ := by
  classical
  ext ω
  rw [coeff_facePoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_facePoly]
  split_ifs <;> simp

/-- Multiplying `f, g` by powers of an irreducible element `π` does not change `poleFactor`. -/
theorem poleFactor_C_mul_pow {K : Type*} [Field K] [ValuativeRel K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {π : 𝒪[K]} (hπ : Irreducible π) (c d : ℕ)
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K]) (a : ι → ℕ) (b : κ → ℕ) (s : ℂ) :
    poleFactor K (MvPolynomial.C (π ^ c) * f) (MvPolynomial.C (π ^ d) * g) a b s =
      poleFactor K f g a b s := by
  have hf := support_C_mul_eq (pow_ne_zero c hπ.ne_zero) f
  have hg := support_C_mul_eq (pow_ne_zero d hπ.ne_zero) g
  simp only [poleFactor_def, qPowPoleExponent_def, poleExponent_def,
    supportMinNat_eq_of_support_eq hf, supportMinNat_eq_of_support_eq hg]

/-- Every monoid cone `natCone a` is contained in `nonnegOrthant ι`. -/
theorem natCone_subset_nonnegOrthant {ι α : Type*} [Fintype α] (a : α → ι → ℕ) :
    natCone a ⊆ nonnegOrthant ι := fun _ hx ↦ by
  rw [mem_natCone_iff] at hx
  rcases hx with ⟨k, rfl⟩
  exact mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _

/-- Dropping the head generator preserves inclusion into `natCone a`. -/
theorem natCone_succ_subset {ι : Type*} {u : ℕ} (a : Fin (u + 1) → ι → ℕ) :
    natCone (a ∘ Fin.succ) ⊆ natCone a := fun _ hx ↦ by
  rw [mem_natCone_iff] at hx ⊢
  rcases hx with ⟨k, rfl⟩
  refine ⟨Fin.cons 0 k, funext fun r ↦ ?_⟩
  simp [Fin.sum_univ_succ]

/-- Multiples `L * a 0` of the head generator lie in `natCone a`. -/
theorem natCone_head_mem {ι : Type*} {u : ℕ} (a : Fin (u + 1) → ι → ℕ) (L : ℕ) :
    (fun r ↦ ((L * a 0 r : ℕ) : ℝ)) ∈ natCone a := by
  rw [mem_natCone_iff]
  refine ⟨fun i ↦ if i = 0 then L else 0, funext fun r ↦ ?_⟩
  rw [Fin.sum_univ_succ]
  simp

/-- Scalar multiplication scales `vecWeight` linearly. -/
theorem vecWeight_nsmul {ι : Type*} [Fintype ι] (L : ℕ) (a : ι → ℕ) :
    vecWeight (fun r ↦ L * a r) = L * vecWeight a := by
  simp [vecWeight_def, Finset.mul_sum]

/-- Scaling the weight vector by `L : ℕ` multiplies `supportMinNat` by `L`. -/
theorem supportMinNat_nsmul {ι R : Type*} [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (L : ℕ) (a : ι → ℕ) :
    supportMinNat f (fun r ↦ L * a r) = L * supportMinNat f a := by
  by_cases hne : f.support.Nonempty
  · rw [supportMinNat_def, supportMinNat_def]
    simp only [hne, ↓reduceDIte]
    have hsum : ∀ ω : ι →₀ ℕ, ∑ i : ι, (L * a i) * ω i = L * ∑ i : ι, a i * ω i := fun ω ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc L (a i) (ω i)
    refine le_antisymm ?_ (Finset.le_inf' hne _ fun ω hω ↦ ?_)
    · obtain ⟨ω, hω, hωm⟩ := Finset.exists_mem_eq_inf' hne (fun ω ↦ ∑ i : ι, a i * ω i)
      calc f.support.inf' hne (fun ω ↦ ∑ i : ι, (L * a i) * ω i)
          ≤ ∑ i : ι, (L * a i) * ω i := Finset.inf'_le _ hω
        _ = L * ∑ i : ι, a i * ω i := hsum ω
        _ = L * f.support.inf' hne (fun ω ↦ ∑ i : ι, a i * ω i) := by rw [← hωm]
    · rw [hsum ω]
      exact Nat.mul_le_mul_left L (Finset.inf'_le _ hω)
  · rw [supportMinNat_def, supportMinNat_def]
    simp only [hne, ↓reduceDIte, mul_zero]

/-- Translating a set `S ⊆ ℝ^ι` by the cast of `(0 : ι → ℕ)` leaves `S` unchanged. -/
theorem image_add_zero_nat {ι : Type*} (S : Set (ι → ℝ)) :
    ((fun y ↦ (fun i ↦ ((0 : ι → ℕ) i : ℝ)) + y) '' S) = S := by
  rw [show (fun y ↦ (fun i ↦ ((0 : ι → ℕ) i : ℝ)) + y) = id from
    funext fun y ↦ funext fun i ↦ by simp, Set.image_id]

/-- Left distributivity of `prodRegion` over binary unions. -/
theorem prodRegion_left_union {ι κ : Type*} (A₁ A₂ : Set (ι → ℝ)) (B : Set (κ → ℝ)) :
    prodRegion (A₁ ∪ A₂) B = prodRegion A₁ B ∪ prodRegion A₂ B := by
  ext z
  simp only [mem_prodRegion_iff, Set.mem_union]
  tauto

/-- Right distributivity of `prodRegion` over binary unions. -/
theorem prodRegion_right_union {ι κ : Type*} (A : Set (ι → ℝ)) (B₁ B₂ : Set (κ → ℝ)) :
    prodRegion A (B₁ ∪ B₂) = prodRegion A B₁ ∪ prodRegion A B₂ := by
  ext z
  simp only [mem_prodRegion_iff, Set.mem_union]
  tauto

/-- Left distributivity of `prodRegion` over finite indexed unions. -/
theorem prodRegion_iUnion_left {ι κ α : Type*} (t : Finset α)
    (A : α → Set (ι → ℝ)) (B : Set (κ → ℝ)) :
    prodRegion (⋃ x ∈ t, A x) B = ⋃ x ∈ t, prodRegion (A x) B := by
  ext z
  simp only [mem_prodRegion_iff, Set.mem_iUnion]
  exact ⟨fun ⟨⟨x, hx, hA⟩, hB⟩ ↦ ⟨x, hx, hA, hB⟩, fun ⟨x, hx, hA, hB⟩ ↦ ⟨⟨x, hx, hA⟩, hB⟩⟩

/-- Right distributivity of `prodRegion` over finite indexed unions. -/
theorem prodRegion_iUnion_right {ι κ α : Type*} (A : Set (ι → ℝ)) (t : Finset α)
    (B : α → Set (κ → ℝ)) :
    prodRegion A (⋃ x ∈ t, B x) = ⋃ x ∈ t, prodRegion A (B x) := by
  ext z
  simp only [mem_prodRegion_iff, Set.mem_iUnion]
  exact ⟨fun ⟨hA, x, hx, hB⟩ ↦ ⟨x, hx, hA, hB⟩, fun ⟨x, hx, hA, hB⟩ ↦ ⟨hA, x, hx, hB⟩⟩

/-- Disjointness on the left factor propagates to `prodRegion`. -/
theorem disjoint_prodRegion_left {ι κ : Type*} {A₁ A₂ : Set (ι → ℝ)}
    (h : Disjoint A₁ A₂) (B : Set (κ → ℝ)) : Disjoint (prodRegion A₁ B) (prodRegion A₂ B) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact Set.disjoint_left.mp h (mem_prodRegion_iff.mp h1).1 (mem_prodRegion_iff.mp h2).1

/-- Disjointness on the right factor propagates to `prodRegion`. -/
theorem disjoint_prodRegion_right {ι κ : Type*} (A : Set (ι → ℝ))
    {B₁ B₂ : Set (κ → ℝ)} (h : Disjoint B₁ B₂) :
    Disjoint (prodRegion A B₁) (prodRegion A B₂) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact Set.disjoint_left.mp h (mem_prodRegion_iff.mp h1).2 (mem_prodRegion_iff.mp h2).2

end DefinitionsAndHelpers

/-! ### Part 2: Unit-Shell Bridge and Degenerate Base Cases -/

section ScalingAndZeroCases

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- On `prodRegion {0} {0}`, `igusaZetaRegion` agrees with `igusaZetaSet` on residue units. -/
theorem igusaZetaSet_units_eq_prod_zero [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {π : 𝒪[K]} (hπ : Irreducible π)
    (F : MvPolynomial (ι ⊕ κ) 𝒪[K]) (s : ℂ) :
    igusaZetaSet K (preimageResidue K {Pbar | ∀ u, Pbar u ≠ 0}) F s =
      igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)}) F s := by
  have h0 : ({fun u : ι ⊕ κ ↦ (((0 : ι ⊕ κ → ℕ) u : ℕ) : ℝ)} : Set (ι ⊕ κ → ℝ)) =
      prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)} := by
    ext z
    simp only [Set.mem_singleton_iff, mem_prodRegion_iff, Pi.zero_apply, Nat.cast_zero]
    refine ⟨fun hz ↦ ⟨funext fun i ↦ congr_fun hz (Sum.inl i),
        funext fun j ↦ congr_fun hz (Sum.inr j)⟩, fun ⟨hl, hr⟩ ↦ funext fun u ↦ ?_⟩
    cases u with
    | inl i => exact congr_fun hl i
    | inr j => exact congr_fun hr j
  have h := igusaZetaRegion_singleton_nat hπ (0 : ι ⊕ κ → ℕ) F s
  rw [h0, show vecWeight (0 : ι ⊕ κ → ℕ) = 0 by simp [vecWeight_def], monomialScale_zero_vec] at h
  simpa using h.symm

private lemma faceComputation_zero_left_aux [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} (hf : IsNewtonNonCritical K f)
    {τ : Set (ι → ℝ)} (hτ : IsFace f τ) :
    ∀ (v : ℕ) {g : MvPolynomial κ 𝒪[K]}, IsNewtonNonCritical K g →
      ∀ {γ : Set (κ → ℝ)}, IsFace g γ →
      ∀ (b : Fin v → κ → ℕ),
        LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)) →
        natCone b ⊆ closedFaceCone g γ →
        ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
          igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (natCone b))
              (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
            Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
              (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
  intro v
  induction v with
  | zero =>
    intro g _ γ _ b _ _
    rw [natCone_isEmpty b]
    exact igusaZetaRegion_singleton_zero_thomSebastiani_ratPoly_div (facePoly f τ) (facePoly g γ)
      (Or.inl fun P hP ↦ not_isCriticalPoint_facePoly_on_units hf hτ hP)
  | succ v ih =>
    intro g hg γ hγ b hb_li hb_sub
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
    have h0_nn : ({(0 : ι → ℝ)} : Set (ι → ℝ)) ⊆ nonnegOrthant ι := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl
    have hb_succ_li : LinearIndependent ℝ (fun j t ↦ (b (Fin.succ j) t : ℝ)) :=
      hb_li.comp Fin.succ (fun _ _ h ↦ Fin.succ_inj.mp h)
    have hb_succ_sub : natCone (b ∘ Fin.succ) ⊆ closedFaceCone g γ :=
      (natCone_succ_subset b).trans hb_sub
    have htrans_slice : ∀ (L₀ : ℕ) (B : Set (κ → ℝ)) (hB : B ⊆ nonnegOrthant κ)
        {s : ℂ} (hs : 0 < s.re),
        igusaZetaRegion K
            (prodRegion {(0 : ι → ℝ)} ((fun y ↦ (fun r ↦ ((L₀ * b 0 r : ℕ) : ℝ)) + y) '' B))
            (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
          (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (fun r ↦ L₀ * b 0 r) : ℂ)) *
            igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} B)
              (thomSebastiani (facePoly f τ)
                (MvPolynomial.C (π ^ (L₀ * supportMinNat g (b 0))) * facePoly g γ)) s := by
      intro L₀ B hB s hs
      have ht := igusaZetaRegion_prodRegion_translate_nat hπ (0 : ι → ℕ) (fun r ↦ L₀ * b 0 r)
        h0_nn hB (facePoly f τ) (facePoly g γ) hs
      rw [image_add_zero_nat] at ht
      have hbL : (fun r ↦ ((L₀ * b 0 r : ℕ) : ℝ)) ∈ closedFaceCone g γ :=
        hb_sub (natCone_head_mem b L₀)
      rw [ht, monomialScale_zero_vec, monomialScale_facePoly_eq_C_mul π hg0 hbL,
        supportMinNat_nsmul, show vecWeight (0 : ι → ℕ) = 0 by simp [vecWeight_def], zero_add]
    by_cases hm : supportMinNat g (b 0) = 0
    · obtain ⟨P₁, hP₁⟩ := ih hg hγ (b ∘ Fin.succ) hb_succ_li hb_succ_sub
      have hne0 : b 0 ≠ 0 := fun h0 ↦ hb_li.ne_zero 0 (funext fun t ↦ by simp [h0])
      have hwt_pos : 0 < vecWeight (b 0) := by
        rw [vecWeight_def]
        obtain ⟨t, ht⟩ := Function.ne_iff.mp hne0
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨t, Finset.mem_univ t, Nat.pos_of_ne_zero ht⟩
      have hq1 : (1 : ℚ) < (Nat.card 𝓀[K] : ℚ) := by
        exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
      let coeffQ : ℚ := 1 - (Nat.card 𝓀[K] : ℚ)⁻¹ ^ vecWeight (b 0)
      have hcoeffQ_ne : coeffQ ≠ 0 := by
        have hlt : (Nat.card 𝓀[K] : ℚ)⁻¹ ^ vecWeight (b 0) < 1 :=
          pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq1) hwt_pos.ne'
        linarith [show coeffQ = 1 - (Nat.card 𝓀[K] : ℚ)⁻¹ ^ vecWeight (b 0) from rfl]
      refine ⟨Polynomial.C coeffQ⁻¹ * P₁, fun s hs ↦ ?_⟩
      obtain ⟨hsplit, hdisj⟩ := natCone_split_head b hb_li
      have hZ_split :
          igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (natCone b))
              (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
            igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (natCone (b ∘ Fin.succ)))
                (thomSebastiani (facePoly f τ) (facePoly g γ)) s +
              igusaZetaRegion K (prodRegion {(0 : ι → ℝ)}
                  ((fun y ↦ (fun r ↦ (b 0 r : ℝ)) + y) '' natCone b))
                (thomSebastiani (facePoly f τ) (facePoly g γ)) s := by
        conv_lhs => rw [hsplit, prodRegion_right_union]
        exact igusaZetaRegion_union_disjoint (disjoint_prodRegion_right _ hdisj) _ hs
      have hZ_tail :
          igusaZetaRegion K (prodRegion {(0 : ι → ℝ)}
              ((fun y ↦ (fun r ↦ (b 0 r : ℝ)) + y) '' natCone b))
              (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
            (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (b 0) : ℂ)) *
              igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (natCone b))
                (thomSebastiani (facePoly f τ) (facePoly g γ)) s := by
        have ht := htrans_slice 1 (natCone b) (natCone_subset_nonnegOrthant b) hs
        simp_rw [one_mul] at ht
        rw [hm, pow_zero, MvPolynomial.C_1, one_mul] at ht
        exact ht
      have hcoeffC : (coeffQ : ℂ) = 1 - (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (b 0) : ℂ)) := by
        simp only [coeffQ, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast,
          Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
      have hcoeffC_ne : (coeffQ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hcoeffQ_ne
      have hmul : (coeffQ : ℂ) * igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (natCone b))
          (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
          Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₁ /
            (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
        rw [hcoeffC, sub_mul, one_mul, ← hZ_tail, hZ_split, ← hP₁ s hs]
        ring
      have hres := congr_arg ((coeffQ : ℂ)⁻¹ * ·) hmul
      rw [← mul_assoc, inv_mul_cancel₀ hcoeffC_ne, one_mul] at hres
      rw [hres, map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_inv, mul_div_assoc']
    · have hm_pos : 0 < supportMinNat g (b 0) := Nat.pos_of_ne_zero hm
      let Dbar_f : Set (ι → 𝓀[K]) := {Pbar | ∀ i, Pbar i ≠ 0}
      have hlt_top : supCritIndex (facePoly f τ) (preimageResidueInt K Dbar_f) < ⊤ :=
        supCritIndex_lt_top (isCompact_preimageResidueInt Dbar_f) (facePoly f τ)
          fun P hP ↦ not_isCriticalPoint_facePoly_on_units hf hτ hP
      obtain ⟨C₀, hC₀⟩ := ENat.ne_top_iff_exists.mp hlt_top.ne
      let L : ℕ := 2 * C₀ + 2
      let β₀ : ℕ := L * supportMinNat g (b 0)
      have hL_ge : 2 * C₀ + 2 ≤ β₀ := Nat.le_mul_of_pos_right L hm_pos
      have hβ₀ : 2 * supCritIndex (facePoly f τ) (preimageResidueInt K Dbar_f) + 1 < (β₀ : ℕ∞) := by
        rw [← hC₀]
        exact_mod_cast (by omega : 2 * C₀ + 1 < β₀)
      obtain ⟨hsplit, hdisj_slice, hdisj_tail⟩ := natCone_split_prefix b hb_li L
      have hslice_rat : ∀ l₀ : ℕ, ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
          igusaZetaRegion K (prodRegion {(0 : ι → ℝ)}
              ((fun y ↦ (fun r ↦ ((l₀ * b 0 r : ℕ) : ℝ)) + y) '' natCone (b ∘ Fin.succ)))
              (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
            Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
              (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
        intro l₀
        let c' : ℕ := l₀ * supportMinNat g (b 0)
        have hc'0 : π ^ c' ≠ 0 := pow_ne_zero c' hπ.ne_zero
        let g' : MvPolynomial κ 𝒪[K] := MvPolynomial.C (π ^ c') * g
        have hg' : IsNewtonNonCritical K g' := isNewtonNonCritical_C_mul hc'0 hg
        have hγ' : IsFace g' γ := (isFace_iff_of_support_eq (support_C_mul_eq hc'0 g) γ).mpr hγ
        have hb' : natCone (b ∘ Fin.succ) ⊆ closedFaceCone g' γ := by
          rw [closedFaceCone_eq_of_support_eq (support_C_mul_eq hc'0 g) γ]
          exact hb_succ_sub
        obtain ⟨P₀, hP₀⟩ := ih hg' hγ' (b ∘ Fin.succ) hb_succ_li hb'
        refine ⟨Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ vecWeight (fun r ↦ l₀ * b 0 r)) * P₀,
          fun s hs ↦ ?_⟩
        rw [htrans_slice l₀ (natCone (b ∘ Fin.succ)) (natCone_subset_nonnegOrthant _) hs,
          ← facePoly_C_mul, show MvPolynomial.C (π ^ c') * g = g' from rfl, hP₀ s hs,
          show (-(vecWeight (fun r ↦ l₀ * b 0 r) : ℂ)) =
            -((0 : ℕ) : ℂ) * s - (vecWeight (fun r ↦ l₀ * b 0 r) : ℂ) by simp,
          cpow_neg_mul_sub_natCast 0 (vecWeight (fun r ↦ l₀ * b 0 r)) s]
        simp only [pow_zero, mul_one, map_mul, mul_div_assoc']
      choose P_slice hP_slice using hslice_rat
      obtain ⟨P_unit, hP_unit⟩ :=
        igusaZetaRegion_singleton_zero_thomSebastiani_ratPoly_div (facePoly f τ)
          (0 : MvPolynomial κ 𝒪[K])
          (Or.inl fun P hP ↦ not_isCriticalPoint_facePoly_on_units hf hτ hP)
      let r_tail : ℚ := ∏ j : Fin v.succ, (1 - (Nat.card 𝓀[K] : ℚ)⁻¹ ^ vecWeight (b j))⁻¹
      let c_tail : ℚ := (Nat.card 𝓀[K] : ℚ)⁻¹ ^ vecWeight (fun r ↦ L * b 0 r) * r_tail
      refine ⟨(∑ l₀ ∈ Finset.range L, P_slice l₀) + Polynomial.C c_tail * P_unit, fun s hs ↦ ?_⟩
      have htail_eq :
          igusaZetaRegion K (prodRegion {(0 : ι → ℝ)}
              ((fun y ↦ (fun r ↦ ((L * b 0 r : ℕ) : ℝ)) + y) '' natCone b))
              (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
            (c_tail : ℂ) * igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)})
              (thomSebastiani (facePoly f τ) (0 : MvPolynomial κ 𝒪[K])) s := by
        rw [htrans_slice L (natCone b) (natCone_subset_nonnegOrthant b) hs,
          igusaZetaRegion_eq_tsum hπ _ _ hs]
        let e : {k : κ → ℕ // (fun t ↦ (k t : ℝ)) ∈ natCone b} ≃
            {z : ι ⊕ κ → ℕ // (fun u ↦ (z u : ℝ)) ∈ prodRegion {(0 : ι → ℝ)} (natCone b)} :=
          { toFun := fun k ↦ ⟨Sum.elim 0 k.1, by
              simp only [mem_prodRegion_iff, Set.mem_singleton_iff]
              exact ⟨funext fun i ↦ by simp, by simpa [Function.comp_def] using k.2⟩⟩
            invFun := fun z ↦ ⟨z.1 ∘ Sum.inr, (mem_prodRegion_iff.mp z.2).2⟩
            left_inv := fun k ↦ Subtype.ext (funext fun t ↦ rfl)
            right_inv := fun z ↦ Subtype.ext (funext fun u ↦ by
              cases u with
              | inl i =>
                have hi := congr_fun (Set.mem_singleton_iff.mp (mem_prodRegion_iff.mp z.2).1) i
                exact (Nat.cast_eq_zero.mp hi).symm
              | inr t => rfl) }
        rw [← e.tsum_eq]
        have hterm : ∀ k : {k : κ → ℕ // (fun t ↦ (k t : ℝ)) ∈ natCone b},
            (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (e k).1 : ℂ)) *
                igusaZetaSet K (preimageResidue K {Pbar | ∀ u, Pbar u ≠ 0})
                  (monomialScale π (e k).1
                    (thomSebastiani (facePoly f τ) (MvPolynomial.C (π ^ β₀) * facePoly g γ))) s =
              (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight k.1 : ℂ)) *
                igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)})
                  (thomSebastiani (facePoly f τ) (0 : MvPolynomial κ 𝒪[K])) s := by
          intro k
          have hwt : vecWeight (e k).1 = vecWeight k.1 := by
            simp [e, vecWeight_def, Fintype.sum_sum_type]
          have hms : monomialScale π (e k).1
              (thomSebastiani (facePoly f τ) (MvPolynomial.C (π ^ β₀) * facePoly g γ)) =
              thomSebastiani (facePoly f τ)
                (MvPolynomial.C (π ^ (β₀ + supportMinNat g k.1)) * facePoly g γ) := by
            change monomialScale π (Sum.elim 0 k.1) _ = _
            rw [monomialScale_thomSebastiani, monomialScale_zero_vec, monomialScale_mul,
              monomialScale_C, monomialScale_facePoly_eq_C_mul π hg0 (hb_sub k.2),
              ← mul_assoc, ← map_mul, ← pow_add]
          have hβk : 2 * supCritIndex (facePoly f τ) (preimageResidueInt K Dbar_f) + 1 <
              ((β₀ + supportMinNat g k.1 : ℕ) : ℕ∞) :=
            lt_of_lt_of_le hβ₀ (Nat.cast_le.mpr (Nat.le_add_right β₀ _))
          rw [hwt, hms, igusaZetaSet_units_eq_prod_zero hπ,
            ← igusaZetaRegion_prodRegion_zero_perturbation_left hπ (facePoly f τ) (facePoly g γ)
              (fun P hP ↦ not_isCriticalPoint_facePoly_on_units hf hτ hP) hβk hs]
        have hs_q := summable_and_tsum_natCone_inv_qPow b hb_li
          (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
        change (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (fun r ↦ L * b 0 r) : ℂ)) *
            (∑' k : {k : κ → ℕ // (fun t ↦ (k t : ℝ)) ∈ natCone b},
              (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (e k).1 : ℂ)) *
                igusaZetaSet K (preimageResidue K {Pbar | ∀ u, Pbar u ≠ 0})
                  (monomialScale π (e k).1
                    (thomSebastiani (facePoly f τ)
                      (MvPolynomial.C (π ^ β₀) * facePoly g γ))) s) = _
        simp_rw [hterm]
        rw [hs_q.1.tsum_mul_right _, hs_q.2, ← mul_assoc]
        congr 1
        rw [show (c_tail : ℂ) = (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (fun r ↦ L * b 0 r) : ℂ)) *
            (r_tail : ℂ) by
          simp only [c_tail, r_tail, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast,
            Complex.cpow_neg, Complex.cpow_natCast, inv_pow]]
      have hZ_total :
          igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (natCone b))
              (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
            (∑ l₀ ∈ Finset.range L, igusaZetaRegion K (prodRegion {(0 : ι → ℝ)}
                ((fun y ↦ (fun r ↦ ((l₀ * b 0 r : ℕ) : ℝ)) + y) '' natCone (b ∘ Fin.succ)))
                (thomSebastiani (facePoly f τ) (facePoly g γ)) s) +
              igusaZetaRegion K (prodRegion {(0 : ι → ℝ)}
                  ((fun y ↦ (fun r ↦ ((L * b 0 r : ℕ) : ℝ)) + y) '' natCone b))
                (thomSebastiani (facePoly f τ) (facePoly g γ)) s := by
        conv_lhs => rw [hsplit, prodRegion_right_union, prodRegion_iUnion_right]
        rw [igusaZetaRegion_union_disjoint (by
            rw [← prodRegion_iUnion_right]
            exact disjoint_prodRegion_right _ hdisj_tail) _ hs,
          igusaZetaRegion_biUnion_finset (Finset.range L) (fun l₁ hl₁ l₂ hl₂ hne ↦
            disjoint_prodRegion_right _ (hdisj_slice hl₁ hl₂ hne)) _ hs]
      rw [hZ_total, htail_eq, hP_unit s hs]
      simp_rw [hP_slice _ s hs, ← Finset.sum_div, ← map_sum]
      rw [map_add, map_mul, Polynomial.aeval_C, eq_ratCast, mul_div_assoc', ← add_div]

/-- Rationality of `Z_{{0} × Δ₂}(f_τ ⊕ g_γ; s)` when `f, g` are Newton non-critical, `τ, γ` are
faces, and `Δ₂ = natCone b ⊆ closedFaceCone g γ` has `ℝ`-linearly independent generators. -/
theorem faceComputation_zero_left [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsFace f τ) (hγ : IsFace g γ)
    {v : ℕ} (b : Fin v → κ → ℕ)
    (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)))
    (hb_sub : natCone b ⊆ closedFaceCone g γ) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} (natCone b))
          (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) :=
  faceComputation_zero_left_aux hf hτ v hg hγ b hb_li hb_sub

/-- Rationality of `Z_{Δ₁ × {0}}(f_τ ⊕ g_γ; s)` when `f, g` are Newton non-critical, `τ, γ` are
faces, and `Δ₁ = natCone a ⊆ closedFaceCone f τ` has `ℝ`-linearly independent generators. -/
theorem faceComputation_zero_right [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsFace f τ) (hγ : IsFace g γ)
    {u : ℕ} (a : Fin u → ι → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)))
    (ha_sub : natCone a ⊆ closedFaceCone f τ) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K (prodRegion (natCone a) {(0 : κ → ℝ)})
          (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
  obtain ⟨P, hP⟩ := faceComputation_zero_left hg hf hγ hτ a ha_li ha_sub
  exact ⟨P, fun s hs ↦ by
    rw [igusaZetaRegion_prodRegion_thomSebastiani_symm]
    exact hP s hs⟩

end ScalingAndZeroCases

end Papers.arxiv_2412_08354
