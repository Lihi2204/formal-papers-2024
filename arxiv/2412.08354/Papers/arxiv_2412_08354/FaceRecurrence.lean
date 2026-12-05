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
public import Papers.arxiv_2412_08354.FaceComputation
public import Papers.arxiv_2412_08354.PeriodicSequence

import Papers.arxiv_2412_08354.NewtonPolyhedron
import Papers.arxiv_2412_08354.StationaryPhase

/-!
# Face Function Hosokawa Recurrence and Proposition `important-computation` (Section 4.1)

This module completes Section 4.1 ("Computations on face functions") of Quy Thuong Lê and
Hoang Long Nguyen, *The Igusa local zeta function of certain Thom-Sebastiani type functions*
(`arXiv:2412.08354v1`), under standard Lean axioms:

1. Recurrence lemmas `faceZeta_recurrence_one` (repaired Lemma `ez-base`) and
   `faceZeta_recurrence` (repaired Lemma `ez-induction`) using `(μ_k, ν_k)` for all `k ≥ 1`.
2. Proposition `important-computation` (`igusaZetaRegion_natCone_facePoly_thomSebastiani`),
   proved by strong induction on `u + v` via `hosokawaPeriod` steps of the recurrence.

## Main declarations

* `Papers.arxiv_2412_08354.faceZeta_recurrence`
* `Papers.arxiv_2412_08354.faceZeta_recurrence_one`
* `Papers.arxiv_2412_08354.igusaZetaRegion_natCone_facePoly_thomSebastiani`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 4.1 (L474--557): `faceZeta_recurrence_one` (repaired Lemma `ez-base`) and
    `igusaZetaRegion_natCone_facePoly_thomSebastiani` (Proposition `important-computation`).
  - Section 4.1 (L579--665): `faceZeta_recurrence` (repaired Lemma `ez-induction`).

## Formalization Notes

Lemmas `ez-base` (L498) and `ez-induction` (L587) in `arXiv:2412.08354` print `μ_{k+1}, ν_{k+1}`
instead of `μ_k, ν_k` (disproved in `Papers/arxiv_2412_08354/ErrataCounterexamples.lean`).
Both `faceZeta_recurrence_one` and `faceZeta_recurrence` use the repaired `(μ_k, ν_k)` index.
-/

public section

open Filter MeasureTheory Set ValuativeRel
open scoped Polynomial

namespace Papers.arxiv_2412_08354

/-! ### Part 1: Recurrence Lemmas (`ez-base` and `ez-induction`) -/

section RecurrenceLemmas

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma faceZeta_translate_left [MeasurableSpace K] [BorelSpace K]
    {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {π : 𝒪[K]} (hπ : Irreducible π)
    {f : MvPolynomial ι 𝒪[K]} (hf0 : f ≠ 0) (g : MvPolynomial κ 𝒪[K])
    (τ : Set (ι → ℝ)) (γ : Set (κ → ℝ))
    (a : α → ι → ℕ) (b : β → κ → ℕ)
    {a₀ : ι → ℕ} (ha₀ : (fun r ↦ (a₀ r : ℝ)) ∈ closedFaceCone f τ)
    (c' d' : ℕ) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K
        (prodRegion ((fun y ↦ (fun r ↦ (a₀ r : ℝ)) + y) '' natCone a) (natCone b))
        (thomSebastiani (MvPolynomial.C (π ^ c') * facePoly f τ)
          (MvPolynomial.C (π ^ d') * facePoly g γ)) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight a₀ : ℂ)) *
        faceZeta K π f g τ γ a b (c' + supportMinNat f a₀) d' s := by
  have ht := igusaZetaRegion_prodRegion_translate_nat hπ a₀ (0 : κ → ℕ)
    (natCone_subset_nonnegOrthant a) (natCone_subset_nonnegOrthant b)
    (MvPolynomial.C (π ^ c') * facePoly f τ) (MvPolynomial.C (π ^ d') * facePoly g γ) hs
  rw [image_add_zero_nat] at ht
  rw [ht, monomialScale_zero_vec, monomialScale_mul, monomialScale_C,
    monomialScale_facePoly_eq_C_mul π hf0 ha₀, ← mul_assoc, ← map_mul, ← pow_add,
    show vecWeight (0 : κ → ℕ) = 0 by simp [vecWeight_def], add_zero, faceZeta_def]

private lemma faceZeta_translate_right [MeasurableSpace K] [BorelSpace K]
    {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {π : 𝒪[K]} (hπ : Irreducible π)
    (f : MvPolynomial ι 𝒪[K]) {g : MvPolynomial κ 𝒪[K]} (hg0 : g ≠ 0)
    (τ : Set (ι → ℝ)) (γ : Set (κ → ℝ))
    (a : α → ι → ℕ) (b : β → κ → ℕ)
    {b₀ : κ → ℕ} (hb₀ : (fun t ↦ (b₀ t : ℝ)) ∈ closedFaceCone g γ)
    (c' d' : ℕ) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K
        (prodRegion (natCone a) ((fun y ↦ (fun t ↦ (b₀ t : ℝ)) + y) '' natCone b))
        (thomSebastiani (MvPolynomial.C (π ^ c') * facePoly f τ)
          (MvPolynomial.C (π ^ d') * facePoly g γ)) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight b₀ : ℂ)) *
        faceZeta K π f g τ γ a b c' (d' + supportMinNat g b₀) s := by
  have ht := igusaZetaRegion_prodRegion_translate_nat hπ (0 : ι → ℕ) b₀
    (natCone_subset_nonnegOrthant a) (natCone_subset_nonnegOrthant b)
    (MvPolynomial.C (π ^ c') * facePoly f τ) (MvPolynomial.C (π ^ d') * facePoly g γ) hs
  rw [image_add_zero_nat] at ht
  rw [ht, monomialScale_zero_vec, monomialScale_mul, monomialScale_C,
    monomialScale_facePoly_eq_C_mul π hg0 hb₀, ← mul_assoc, ← map_mul, ← pow_add,
    show vecWeight (0 : ι → ℕ) = 0 by simp [vecWeight_def], zero_add, faceZeta_def]

private lemma faceZeta_translate_both [MeasurableSpace K] [BorelSpace K]
    {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {π : 𝒪[K]} (hπ : Irreducible π)
    {f : MvPolynomial ι 𝒪[K]} (hf0 : f ≠ 0) {g : MvPolynomial κ 𝒪[K]} (hg0 : g ≠ 0)
    (τ : Set (ι → ℝ)) (γ : Set (κ → ℝ))
    (a : α → ι → ℕ) (b : β → κ → ℕ)
    {a₀ : ι → ℕ} (ha₀ : (fun r ↦ (a₀ r : ℝ)) ∈ closedFaceCone f τ)
    {b₀ : κ → ℕ} (hb₀ : (fun t ↦ (b₀ t : ℝ)) ∈ closedFaceCone g γ)
    (c' d' : ℕ) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K
        (prodRegion ((fun y ↦ (fun r ↦ (a₀ r : ℝ)) + y) '' natCone a)
          ((fun y ↦ (fun t ↦ (b₀ t : ℝ)) + y) '' natCone b))
        (thomSebastiani (MvPolynomial.C (π ^ c') * facePoly f τ)
          (MvPolynomial.C (π ^ d') * facePoly g γ)) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-((vecWeight a₀ + vecWeight b₀ : ℕ) : ℂ)) *
        faceZeta K π f g τ γ a b (c' + supportMinNat f a₀) (d' + supportMinNat g b₀) s := by
  have ht := igusaZetaRegion_prodRegion_translate_nat hπ a₀ b₀
    (natCone_subset_nonnegOrthant a) (natCone_subset_nonnegOrthant b)
    (MvPolynomial.C (π ^ c') * facePoly f τ) (MvPolynomial.C (π ^ d') * facePoly g γ) hs
  rw [ht, monomialScale_mul, monomialScale_C, monomialScale_mul, monomialScale_C,
    monomialScale_facePoly_eq_C_mul π hf0 ha₀, monomialScale_facePoly_eq_C_mul π hg0 hb₀,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← pow_add, ← pow_add, faceZeta_def]

private lemma faceZeta_factor_min [MeasurableSpace K] [BorelSpace K]
    {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {π : 𝒪[K]} (hπ : Irreducible π)
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (τ : Set (ι → ℝ)) (γ : Set (κ → ℝ))
    (a : α → ι → ℕ) (b : β → κ → ℕ)
    (μ c' d' : ℕ) (s : ℂ) :
    faceZeta K π f g τ γ a b (μ + c') (μ + d') s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(μ : ℂ) * s) * faceZeta K π f g τ γ a b c' d' s := by
  have hts :
      thomSebastiani (MvPolynomial.C (π ^ (μ + c')) * facePoly f τ)
          (MvPolynomial.C (π ^ (μ + d')) * facePoly g γ) =
        MvPolynomial.C (π ^ μ) *
          thomSebastiani (MvPolynomial.C (π ^ c') * facePoly f τ)
            (MvPolynomial.C (π ^ d') * facePoly g γ) := by
    simp only [thomSebastiani_def, pow_add, map_mul, mul_add, mul_assoc, MvPolynomial.rename_C]
  rw [faceZeta_def, hts, igusaZetaRegion_C_mul_pow hπ, faceZeta_def]

private lemma prod_filter_succ_both {u v : ℕ} {M : Type*} [CommMonoid M]
    (φ : Fin (u + 1) × Fin (v + 1) → M) :
    (∏ i : Fin u, ∏ j : Fin v, φ (Fin.succ i, Fin.succ j)) =
      ∏ p ∈ (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter
        (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0), φ p := by
  rw [← Fintype.prod_prod_type (f := fun p : Fin u × Fin v ↦ φ (Fin.succ p.1, Fin.succ p.2))]
  refine Finset.prod_bij (fun p _ ↦ (Fin.succ p.1, Fin.succ p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p _
    simp [Fin.succ_ne_zero]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst h)) (Fin.succ_inj.mp (congrArg Prod.snd h))
  · intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hq.2.1
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hq.2.2
    exact ⟨(i, j), Finset.mem_univ _, Prod.ext hi hj⟩

private lemma prod_filter_succ_left {u v : ℕ} {M : Type*} [CommMonoid M]
    (φ : Fin (u + 1) × Fin (v + 1) → M) :
    (∏ i : Fin u, ∏ j : Fin (v + 1), φ (Fin.succ i, j)) =
      ∏ p ∈ (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter
        (fun p ↦ p.1 ≠ 0), φ p := by
  rw [← Fintype.prod_prod_type (f := fun p : Fin u × Fin (v + 1) ↦ φ (Fin.succ p.1, p.2))]
  refine Finset.prod_bij (fun p _ ↦ (Fin.succ p.1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p _
    simp [Fin.succ_ne_zero]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Fin.succ_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hq.2
    exact ⟨(i, q.2), Finset.mem_univ _, Prod.ext hi rfl⟩

private lemma prod_filter_succ_right {u v : ℕ} {M : Type*} [CommMonoid M]
    (φ : Fin (u + 1) × Fin (v + 1) → M) :
    (∏ i : Fin (u + 1), ∏ j : Fin v, φ (i, Fin.succ j)) =
      ∏ p ∈ (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter
        (fun p ↦ p.2 ≠ 0), φ p := by
  rw [← Fintype.prod_prod_type (f := fun p : Fin (u + 1) × Fin v ↦ φ (p.1, Fin.succ p.2))]
  refine Finset.prod_bij (fun p _ ↦ (p.1, Fin.succ p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p _
    simp [Fin.succ_ne_zero]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).1 (Fin.succ_inj.mp (Prod.mk.inj h).2)
  · intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hq.2
    exact ⟨(q.1, j), Finset.mem_univ _, Prod.ext rfl hj⟩

private lemma faceZeta_step_eq [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : 𝒪[K]} (hπ : Irreducible π)
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsFace f τ) (hγ : IsFace g γ)
    {u v : ℕ} (a : Fin (u + 1) → ι → ℕ) (b : Fin (v + 1) → κ → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)))
    (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)))
    (ha_sub : natCone a ⊆ closedFaceCone f τ)
    (hb_sub : natCone b ⊆ closedFaceCone g γ)
    (ih : ∀ {u' v' : ℕ}, u' + v' < (u + 1) + (v + 1) →
      ∀ {f' : MvPolynomial ι 𝒪[K]} {g' : MvPolynomial κ 𝒪[K]},
        IsNewtonNonCritical K f' → IsNewtonNonCritical K g' →
        ∀ {τ' : Set (ι → ℝ)} {γ' : Set (κ → ℝ)}, IsFace f' τ' → IsFace g' γ' →
        ∀ (a' : Fin u' → ι → ℕ) (b' : Fin v' → κ → ℕ),
          LinearIndependent ℝ (fun i r ↦ (a' i r : ℝ)) →
          LinearIndependent ℝ (fun j t ↦ (b' j t : ℝ)) →
          natCone a' ⊆ closedFaceCone f' τ' →
          natCone b' ⊆ closedFaceCone g' γ' →
          ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
            igusaZetaRegion K (prodRegion (natCone a') (natCone b'))
                (thomSebastiani (facePoly f' τ') (facePoly g' γ')) s =
              Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
                ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                  ∏ i : Fin u', ∏ j : Fin v', poleFactor K f' g' (a' i) (b' j) s))
    (m : ℕ) :
    ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
      faceZeta K π f g τ γ a b m m s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
            ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
              ∏ p ∈ (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).erase (0, 0),
                poleFactor K f g (a p.1) (b p.2) s) +
          (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℂ) * s - ((vecWeight (a 0) + vecWeight (b 0) : ℕ) : ℂ)) *
            faceZeta K π f g τ γ a b (supportMinNat f (a 0)) (supportMinNat g (b 0)) s := by
  classical
  have hf0 : f ≠ 0 := isNewtonNonCritical_ne_zero hf
  have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
  have ha₀ : (fun r ↦ (a 0 r : ℝ)) ∈ closedFaceCone f τ :=
    ha_sub (by simpa only [one_mul] using natCone_head_mem a 1)
  have hb₀ : (fun t ↦ (b 0 t : ℝ)) ∈ closedFaceCone g γ :=
    hb_sub (by simpa only [one_mul] using natCone_head_mem b 1)
  have ha_succ_li : LinearIndependent ℝ (fun i r ↦ (a (Fin.succ i) r : ℝ)) :=
    ha_li.comp Fin.succ (fun _ _ h ↦ Fin.succ_inj.mp h)
  have hb_succ_li : LinearIndependent ℝ (fun j t ↦ (b (Fin.succ j) t : ℝ)) :=
    hb_li.comp Fin.succ (fun _ _ h ↦ Fin.succ_inj.mp h)
  have ha_succ_sub : natCone (a ∘ Fin.succ) ⊆ closedFaceCone f τ :=
    (natCone_succ_subset a).trans ha_sub
  have hb_succ_sub : natCone (b ∘ Fin.succ) ⊆ closedFaceCone g γ :=
    (natCone_succ_subset b).trans hb_sub
  let S : Finset (Fin (u + 1) × Fin (v + 1)) := Finset.univ.erase (0, 0)
  let S₁₁ := (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter
    (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0)
  let S₁₀ := (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter (fun p ↦ p.2 ≠ 0)
  let S₀₁ := (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter (fun p ↦ p.1 ≠ 0)
  have hS₁₁ : S₁₁ ⊆ S := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact Finset.mem_erase.mpr ⟨fun h0 ↦ hp.2.1 (congrArg Prod.fst h0), Finset.mem_univ _⟩
  have hS₁₀ : S₁₀ ⊆ S := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact Finset.mem_erase.mpr ⟨fun h0 ↦ hp.2 (congrArg Prod.snd h0), Finset.mem_univ _⟩
  have hS₀₁ : S₀₁ ⊆ S := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact Finset.mem_erase.mpr ⟨fun h0 ↦ hp.2 (congrArg Prod.fst h0), Finset.mem_univ _⟩
  have hm0 : π ^ m ≠ 0 := pow_ne_zero m hπ.ne_zero
  have hmc0 : π ^ (m + supportMinNat f (a 0)) ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have hmd0 : π ^ (m + supportMinNat g (b 0)) ≠ 0 := pow_ne_zero _ hπ.ne_zero
  obtain ⟨P₁₁, hP₁₁⟩ := ih (by omega : u + v < (u + 1) + (v + 1))
    (isNewtonNonCritical_C_mul hm0 hf) (isNewtonNonCritical_C_mul hm0 hg)
    ((isFace_iff_of_support_eq (support_C_mul_eq hm0 f) τ).mpr hτ)
    ((isFace_iff_of_support_eq (support_C_mul_eq hm0 g) γ).mpr hγ)
    (a ∘ Fin.succ) (b ∘ Fin.succ) ha_succ_li hb_succ_li
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hm0 f) τ])
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hm0 g) γ])
  obtain ⟨P₁₀, hP₁₀⟩ := ih (by omega : (u + 1) + v < (u + 1) + (v + 1))
    (isNewtonNonCritical_C_mul hmc0 hf) (isNewtonNonCritical_C_mul hm0 hg)
    ((isFace_iff_of_support_eq (support_C_mul_eq hmc0 f) τ).mpr hτ)
    ((isFace_iff_of_support_eq (support_C_mul_eq hm0 g) γ).mpr hγ)
    a (b ∘ Fin.succ) ha_li hb_succ_li
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hmc0 f) τ])
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hm0 g) γ])
  obtain ⟨P₀₁, hP₀₁⟩ := ih (by omega : u + (v + 1) < (u + 1) + (v + 1))
    (isNewtonNonCritical_C_mul hm0 hf) (isNewtonNonCritical_C_mul hmd0 hg)
    ((isFace_iff_of_support_eq (support_C_mul_eq hm0 f) τ).mpr hτ)
    ((isFace_iff_of_support_eq (support_C_mul_eq hmd0 g) γ).mpr hγ)
    (a ∘ Fin.succ) b ha_succ_li hb_li
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hm0 f) τ])
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hmd0 g) γ])
  let P₁₀' := Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ vecWeight (a 0)) * P₁₀
  let P₀₁' := Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ vecWeight (b 0)) * P₀₁
  obtain ⟨P₁₂, hP₁₂⟩ :=
    poleFactorProd_ratPoly_add f g (fun p ↦ (a p.1, b p.2)) hS₁₁ hS₁₀ P₁₁ P₁₀'
  obtain ⟨Q, hQ⟩ :=
    poleFactorProd_ratPoly_add f g (fun p ↦ (a p.1, b p.2)) le_rfl hS₀₁ P₁₂ P₀₁'
  refine ⟨Q, fun s hs ↦ ?_⟩
  obtain ⟨ha_split, ha_disj⟩ := natCone_split_head a ha_li
  obtain ⟨hb_split, hb_disj⟩ := natCone_split_head b hb_li
  have hsplit_all :
      faceZeta K π f g τ γ a b m m s =
        faceZeta K π f g τ γ (a ∘ Fin.succ) (b ∘ Fin.succ) m m s +
          igusaZetaRegion K
              (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a)
                (natCone (b ∘ Fin.succ)))
              (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
                (MvPolynomial.C (π ^ m) * facePoly g γ)) s +
          igusaZetaRegion K
              (prodRegion (natCone (a ∘ Fin.succ))
                ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
              (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
                (MvPolynomial.C (π ^ m) * facePoly g γ)) s +
          igusaZetaRegion K
              (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a)
                ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
              (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
                (MvPolynomial.C (π ^ m) * facePoly g γ)) s := by
    have h1 :
        faceZeta K π f g τ γ a b m m s =
          igusaZetaRegion K (prodRegion (natCone a) (natCone (b ∘ Fin.succ)))
              (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
                (MvPolynomial.C (π ^ m) * facePoly g γ)) s +
            igusaZetaRegion K (prodRegion (natCone a)
                ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
              (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
                (MvPolynomial.C (π ^ m) * facePoly g γ)) s := by
      rw [faceZeta_def]; conv_lhs => rw [hb_split, prodRegion_right_union]
      exact igusaZetaRegion_union_disjoint (disjoint_prodRegion_right _ hb_disj) _ hs
    have h2 :
        igusaZetaRegion K (prodRegion (natCone a) (natCone (b ∘ Fin.succ)))
            (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
              (MvPolynomial.C (π ^ m) * facePoly g γ)) s =
          faceZeta K π f g τ γ (a ∘ Fin.succ) (b ∘ Fin.succ) m m s +
            igusaZetaRegion K (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a)
                (natCone (b ∘ Fin.succ)))
              (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
                (MvPolynomial.C (π ^ m) * facePoly g γ)) s := by
      conv_lhs => rw [ha_split, prodRegion_left_union]
      rw [faceZeta_def]
      exact igusaZetaRegion_union_disjoint
        (disjoint_prodRegion_left ha_disj (natCone (b ∘ Fin.succ)))
        (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
          (MvPolynomial.C (π ^ m) * facePoly g γ)) hs
    have h3 :
        igusaZetaRegion K (prodRegion (natCone a)
            ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
            (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
              (MvPolynomial.C (π ^ m) * facePoly g γ)) s =
          igusaZetaRegion K (prodRegion (natCone (a ∘ Fin.succ))
              ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
            (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
              (MvPolynomial.C (π ^ m) * facePoly g γ)) s +
            igusaZetaRegion K (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a)
                ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
              (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
                (MvPolynomial.C (π ^ m) * facePoly g γ)) s := by
      conv_lhs => rw [ha_split, prodRegion_left_union]
      exact igusaZetaRegion_union_disjoint
        (disjoint_prodRegion_left ha_disj ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
        (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
          (MvPolynomial.C (π ^ m) * facePoly g γ)) hs
    rw [h1, h2, h3]; ring
  have hpf11 :
      (∏ i : Fin u, ∏ j : Fin v,
          poleFactor K (MvPolynomial.C (π ^ m) * f) (MvPolynomial.C (π ^ m) * g)
            ((a ∘ Fin.succ) i) ((b ∘ Fin.succ) j) s) =
        ∏ p ∈ S₁₁, poleFactor K f g (a p.1) (b p.2) s := by
    simp only [Function.comp_apply, poleFactor_C_mul_pow hπ]
    exact prod_filter_succ_both
      (fun p : Fin (u + 1) × Fin (v + 1) ↦ poleFactor K f g (a p.1) (b p.2) s)
  have ht₁₁ :
      faceZeta K π f g τ γ (a ∘ Fin.succ) (b ∘ Fin.succ) m m s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₁₁ /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ p ∈ S₁₁, poleFactor K f g (a p.1) (b p.2) s) := by
    rw [faceZeta_def, ← facePoly_C_mul, ← facePoly_C_mul, hP₁₁ s hs, hpf11]
  have hpf10 :
      (∏ i : Fin (u + 1), ∏ j : Fin v,
          poleFactor K (MvPolynomial.C (π ^ (m + supportMinNat f (a 0))) * f)
            (MvPolynomial.C (π ^ m) * g) (a i) ((b ∘ Fin.succ) j) s) =
        ∏ p ∈ S₁₀, poleFactor K f g (a p.1) (b p.2) s := by
    simp only [Function.comp_apply, poleFactor_C_mul_pow hπ]
    exact prod_filter_succ_right
      (fun p : Fin (u + 1) × Fin (v + 1) ↦ poleFactor K f g (a p.1) (b p.2) s)
  have ht₁₀ :
      igusaZetaRegion K
          (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a)
            (natCone (b ∘ Fin.succ)))
          (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
            (MvPolynomial.C (π ^ m) * facePoly g γ)) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₁₀' /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ p ∈ S₁₀, poleFactor K f g (a p.1) (b p.2) s) := by
    rw [faceZeta_translate_left hπ hf0 g τ γ a (b ∘ Fin.succ) ha₀ m m hs, faceZeta_def,
      ← facePoly_C_mul, ← facePoly_C_mul, hP₁₀ s hs, hpf10,
      show (-(vecWeight (a 0) : ℂ)) = -((0 : ℕ) : ℂ) * s - (vecWeight (a 0) : ℂ) by simp,
      cpow_neg_mul_sub_natCast (K := K) 0 (vecWeight (a 0)) s]
    simp only [P₁₀', pow_zero, mul_one, map_mul, mul_div_assoc']
  have hpf01 :
      (∏ i : Fin u, ∏ j : Fin (v + 1),
          poleFactor K (MvPolynomial.C (π ^ m) * f)
            (MvPolynomial.C (π ^ (m + supportMinNat g (b 0))) * g)
            ((a ∘ Fin.succ) i) (b j) s) =
        ∏ p ∈ S₀₁, poleFactor K f g (a p.1) (b p.2) s := by
    simp only [Function.comp_apply, poleFactor_C_mul_pow hπ]
    exact prod_filter_succ_left
      (fun p : Fin (u + 1) × Fin (v + 1) ↦ poleFactor K f g (a p.1) (b p.2) s)
  have ht₀₁ :
      igusaZetaRegion K
          (prodRegion (natCone (a ∘ Fin.succ))
            ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
          (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
            (MvPolynomial.C (π ^ m) * facePoly g γ)) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₀₁' /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ p ∈ S₀₁, poleFactor K f g (a p.1) (b p.2) s) := by
    rw [faceZeta_translate_right hπ f hg0 τ γ (a ∘ Fin.succ) b hb₀ m m hs, faceZeta_def,
      ← facePoly_C_mul, ← facePoly_C_mul, hP₀₁ s hs, hpf01,
      show (-(vecWeight (b 0) : ℂ)) = -((0 : ℕ) : ℂ) * s - (vecWeight (b 0) : ℂ) by simp,
      cpow_neg_mul_sub_natCast (K := K) 0 (vecWeight (b 0)) s]
    simp only [P₀₁', pow_zero, mul_one, map_mul, mul_div_assoc']
  have ht₀₀ :
      igusaZetaRegion K
          (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a)
            ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
          (thomSebastiani (MvPolynomial.C (π ^ m) * facePoly f τ)
            (MvPolynomial.C (π ^ m) * facePoly g γ)) s =
        (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℂ) * s - ((vecWeight (a 0) + vecWeight (b 0) : ℕ) : ℂ)) *
          faceZeta K π f g τ γ a b (supportMinNat f (a 0)) (supportMinNat g (b 0)) s := by
    have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [faceZeta_translate_both hπ hf0 hg0 τ γ a b ha₀ hb₀ m m hs,
      faceZeta_factor_min hπ f g τ γ a b m (supportMinNat f (a 0)) (supportMinNat g (b 0)) s,
      ← mul_assoc, ← Complex.cpow_add _ _ hq0]
    congr 2
    ring
  rw [hsplit_all, ht₁₁, ht₁₀, ht₀₁, ht₀₀, hP₁₂ s hs, hQ s hs]

private lemma faceZeta_step_gt [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : 𝒪[K]} (hπ : Irreducible π)
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsFace f τ) (hγ : IsFace g γ)
    {u v : ℕ} (a : Fin (u + 1) → ι → ℕ) (b : Fin (v + 1) → κ → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)))
    (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)))
    (ha_sub : natCone a ⊆ closedFaceCone f τ)
    (hb_sub : natCone b ⊆ closedFaceCone g γ)
    (ih : ∀ {u' v' : ℕ}, u' + v' < (u + 1) + (v + 1) →
      ∀ {f' : MvPolynomial ι 𝒪[K]} {g' : MvPolynomial κ 𝒪[K]},
        IsNewtonNonCritical K f' → IsNewtonNonCritical K g' →
        ∀ {τ' : Set (ι → ℝ)} {γ' : Set (κ → ℝ)}, IsFace f' τ' → IsFace g' γ' →
        ∀ (a' : Fin u' → ι → ℕ) (b' : Fin v' → κ → ℕ),
          LinearIndependent ℝ (fun i r ↦ (a' i r : ℝ)) →
          LinearIndependent ℝ (fun j t ↦ (b' j t : ℝ)) →
          natCone a' ⊆ closedFaceCone f' τ' →
          natCone b' ⊆ closedFaceCone g' γ' →
          ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
            igusaZetaRegion K (prodRegion (natCone a') (natCone b'))
                (thomSebastiani (facePoly f' τ') (facePoly g' γ')) s =
              Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
                ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                  ∏ i : Fin u', ∏ j : Fin v', poleFactor K f' g' (a' i) (b' j) s))
    {s₀ t₀ : ℕ} (hgt : t₀ < s₀) :
    ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
      faceZeta K π f g τ γ a b s₀ t₀ s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
            ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
              ∏ p ∈ (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).erase (0, 0),
                poleFactor K f g (a p.1) (b p.2) s) +
          (Nat.card 𝓀[K] : ℂ) ^ (-(t₀ : ℂ) * s - (vecWeight (b 0) : ℂ)) *
            faceZeta K π f g τ γ a b (s₀ - t₀) (supportMinNat g (b 0)) s := by
  classical
  have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
  have hb₀ : (fun t ↦ (b 0 t : ℝ)) ∈ closedFaceCone g γ :=
    hb_sub (by simpa only [one_mul] using natCone_head_mem b 1)
  have hb_succ_li : LinearIndependent ℝ (fun j t ↦ (b (Fin.succ j) t : ℝ)) :=
    hb_li.comp Fin.succ (fun _ _ h ↦ Fin.succ_inj.mp h)
  have hb_succ_sub : natCone (b ∘ Fin.succ) ⊆ closedFaceCone g γ :=
    (natCone_succ_subset b).trans hb_sub
  have hf'0 : π ^ s₀ ≠ 0 := pow_ne_zero s₀ hπ.ne_zero
  have hg'0 : π ^ t₀ ≠ 0 := pow_ne_zero t₀ hπ.ne_zero
  obtain ⟨P₀, hP₀⟩ := ih (by omega : (u + 1) + v < (u + 1) + (v + 1))
    (isNewtonNonCritical_C_mul hf'0 hf) (isNewtonNonCritical_C_mul hg'0 hg)
    ((isFace_iff_of_support_eq (support_C_mul_eq hf'0 f) τ).mpr hτ)
    ((isFace_iff_of_support_eq (support_C_mul_eq hg'0 g) γ).mpr hγ)
    a (b ∘ Fin.succ) ha_li hb_succ_li
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hf'0 f) τ])
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hg'0 g) γ])
  let S : Finset (Fin (u + 1) × Fin (v + 1)) := Finset.univ.erase (0, 0)
  let S₁₀ := (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter (fun p ↦ p.2 ≠ 0)
  have hS₁₀ : S₁₀ ⊆ S := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact Finset.mem_erase.mpr ⟨fun h0 ↦ hp.2 (congrArg Prod.snd h0), Finset.mem_univ _⟩
  obtain ⟨Q, hQ⟩ := poleFactorProd_ratPoly_add f g (fun p ↦ (a p.1, b p.2)) hS₁₀ le_rfl P₀ 0
  refine ⟨Q, fun s hs ↦ ?_⟩
  obtain ⟨hb_split, hb_disj⟩ := natCone_split_head b hb_li
  have hsplit :
      faceZeta K π f g τ γ a b s₀ t₀ s =
        faceZeta K π f g τ γ a (b ∘ Fin.succ) s₀ t₀ s +
          igusaZetaRegion K
              (prodRegion (natCone a) ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
              (thomSebastiani (MvPolynomial.C (π ^ s₀) * facePoly f τ)
                (MvPolynomial.C (π ^ t₀) * facePoly g γ)) s := by
    rw [faceZeta_def]; conv_lhs => rw [hb_split, prodRegion_right_union]
    rw [faceZeta_def]
    exact igusaZetaRegion_union_disjoint (disjoint_prodRegion_right (natCone a) hb_disj)
      (thomSebastiani (MvPolynomial.C (π ^ s₀) * facePoly f τ)
        (MvPolynomial.C (π ^ t₀) * facePoly g γ)) hs
  have hpf :
      (∏ i : Fin (u + 1), ∏ j : Fin v,
          poleFactor K (MvPolynomial.C (π ^ s₀) * f) (MvPolynomial.C (π ^ t₀) * g)
            (a i) ((b ∘ Fin.succ) j) s) =
        ∏ p ∈ S₁₀, poleFactor K f g (a p.1) (b p.2) s := by
    simp only [Function.comp_apply, poleFactor_C_mul_pow hπ]
    exact prod_filter_succ_right
      (fun p : Fin (u + 1) × Fin (v + 1) ↦ poleFactor K f g (a p.1) (b p.2) s)
  have ht1 :
      faceZeta K π f g τ γ a (b ∘ Fin.succ) s₀ t₀ s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ p ∈ S, poleFactor K f g (a p.1) (b p.2) s) := by
    rw [faceZeta_def, ← facePoly_C_mul, ← facePoly_C_mul, hP₀ s hs, hpf]
    have hq := hQ s hs
    simpa only [map_zero, zero_div, add_zero] using hq
  have ht2 :
      igusaZetaRegion K
          (prodRegion (natCone a) ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
          (thomSebastiani (MvPolynomial.C (π ^ s₀) * facePoly f τ)
            (MvPolynomial.C (π ^ t₀) * facePoly g γ)) s =
        (Nat.card 𝓀[K] : ℂ) ^ (-(t₀ : ℂ) * s - (vecWeight (b 0) : ℂ)) *
          faceZeta K π f g τ γ a b (s₀ - t₀) (supportMinNat g (b 0)) s := by
    have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [faceZeta_translate_right hπ f hg0 τ γ a b hb₀ s₀ t₀ hs,
      show s₀ = t₀ + (s₀ - t₀) from (Nat.add_sub_cancel' hgt.le).symm,
      show t₀ + (s₀ - t₀) - t₀ = s₀ - t₀ by omega,
      faceZeta_factor_min hπ f g τ γ a b t₀ (s₀ - t₀) (supportMinNat g (b 0)) s,
      ← mul_assoc, ← Complex.cpow_add _ _ hq0]
    congr 2
    ring
  rw [hsplit, ht1, ht2]

private lemma faceZeta_step_lt [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : 𝒪[K]} (hπ : Irreducible π)
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsFace f τ) (hγ : IsFace g γ)
    {u v : ℕ} (a : Fin (u + 1) → ι → ℕ) (b : Fin (v + 1) → κ → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)))
    (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)))
    (ha_sub : natCone a ⊆ closedFaceCone f τ)
    (hb_sub : natCone b ⊆ closedFaceCone g γ)
    (ih : ∀ {u' v' : ℕ}, u' + v' < (u + 1) + (v + 1) →
      ∀ {f' : MvPolynomial ι 𝒪[K]} {g' : MvPolynomial κ 𝒪[K]},
        IsNewtonNonCritical K f' → IsNewtonNonCritical K g' →
        ∀ {τ' : Set (ι → ℝ)} {γ' : Set (κ → ℝ)}, IsFace f' τ' → IsFace g' γ' →
        ∀ (a' : Fin u' → ι → ℕ) (b' : Fin v' → κ → ℕ),
          LinearIndependent ℝ (fun i r ↦ (a' i r : ℝ)) →
          LinearIndependent ℝ (fun j t ↦ (b' j t : ℝ)) →
          natCone a' ⊆ closedFaceCone f' τ' →
          natCone b' ⊆ closedFaceCone g' γ' →
          ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
            igusaZetaRegion K (prodRegion (natCone a') (natCone b'))
                (thomSebastiani (facePoly f' τ') (facePoly g' γ')) s =
              Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
                ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                  ∏ i : Fin u', ∏ j : Fin v', poleFactor K f' g' (a' i) (b' j) s))
    {s₀ t₀ : ℕ} (hlt : s₀ < t₀) :
    ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
      faceZeta K π f g τ γ a b s₀ t₀ s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
            ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
              ∏ p ∈ (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).erase (0, 0),
                poleFactor K f g (a p.1) (b p.2) s) +
          (Nat.card 𝓀[K] : ℂ) ^ (-(s₀ : ℂ) * s - (vecWeight (a 0) : ℂ)) *
            faceZeta K π f g τ γ a b (supportMinNat f (a 0)) (t₀ - s₀) s := by
  classical
  have hf0 : f ≠ 0 := isNewtonNonCritical_ne_zero hf
  have ha₀ : (fun r ↦ (a 0 r : ℝ)) ∈ closedFaceCone f τ :=
    ha_sub (by simpa only [one_mul] using natCone_head_mem a 1)
  have ha_succ_li : LinearIndependent ℝ (fun i r ↦ (a (Fin.succ i) r : ℝ)) :=
    ha_li.comp Fin.succ (fun _ _ h ↦ Fin.succ_inj.mp h)
  have ha_succ_sub : natCone (a ∘ Fin.succ) ⊆ closedFaceCone f τ :=
    (natCone_succ_subset a).trans ha_sub
  have hf'0 : π ^ s₀ ≠ 0 := pow_ne_zero s₀ hπ.ne_zero
  have hg'0 : π ^ t₀ ≠ 0 := pow_ne_zero t₀ hπ.ne_zero
  obtain ⟨P₀, hP₀⟩ := ih (by omega : u + (v + 1) < (u + 1) + (v + 1))
    (isNewtonNonCritical_C_mul hf'0 hf) (isNewtonNonCritical_C_mul hg'0 hg)
    ((isFace_iff_of_support_eq (support_C_mul_eq hf'0 f) τ).mpr hτ)
    ((isFace_iff_of_support_eq (support_C_mul_eq hg'0 g) γ).mpr hγ)
    (a ∘ Fin.succ) b ha_succ_li hb_li
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hf'0 f) τ])
    (by rwa [closedFaceCone_eq_of_support_eq (support_C_mul_eq hg'0 g) γ])
  let S : Finset (Fin (u + 1) × Fin (v + 1)) := Finset.univ.erase (0, 0)
  let S₀₁ := (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter (fun p ↦ p.1 ≠ 0)
  have hS₀₁ : S₀₁ ⊆ S := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact Finset.mem_erase.mpr ⟨fun h0 ↦ hp.2 (congrArg Prod.fst h0), Finset.mem_univ _⟩
  obtain ⟨Q, hQ⟩ := poleFactorProd_ratPoly_add f g (fun p ↦ (a p.1, b p.2)) hS₀₁ le_rfl P₀ 0
  refine ⟨Q, fun s hs ↦ ?_⟩
  obtain ⟨ha_split, ha_disj⟩ := natCone_split_head a ha_li
  have hsplit :
      faceZeta K π f g τ γ a b s₀ t₀ s =
        faceZeta K π f g τ γ (a ∘ Fin.succ) b s₀ t₀ s +
          igusaZetaRegion K
              (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a) (natCone b))
              (thomSebastiani (MvPolynomial.C (π ^ s₀) * facePoly f τ)
                (MvPolynomial.C (π ^ t₀) * facePoly g γ)) s := by
    rw [faceZeta_def]; conv_lhs => rw [ha_split, prodRegion_left_union]
    rw [faceZeta_def]
    exact igusaZetaRegion_union_disjoint (disjoint_prodRegion_left ha_disj (natCone b))
      (thomSebastiani (MvPolynomial.C (π ^ s₀) * facePoly f τ)
        (MvPolynomial.C (π ^ t₀) * facePoly g γ)) hs
  have hpf :
      (∏ i : Fin u, ∏ j : Fin (v + 1),
          poleFactor K (MvPolynomial.C (π ^ s₀) * f) (MvPolynomial.C (π ^ t₀) * g)
            ((a ∘ Fin.succ) i) (b j) s) =
        ∏ p ∈ S₀₁, poleFactor K f g (a p.1) (b p.2) s := by
    simp only [Function.comp_apply, poleFactor_C_mul_pow hπ]
    exact prod_filter_succ_left
      (fun p : Fin (u + 1) × Fin (v + 1) ↦ poleFactor K f g (a p.1) (b p.2) s)
  have ht1 :
      faceZeta K π f g τ γ (a ∘ Fin.succ) b s₀ t₀ s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ p ∈ S, poleFactor K f g (a p.1) (b p.2) s) := by
    rw [faceZeta_def, ← facePoly_C_mul, ← facePoly_C_mul, hP₀ s hs, hpf]
    have hq := hQ s hs
    simpa only [map_zero, zero_div, add_zero] using hq
  have ht2 :
      igusaZetaRegion K
          (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a) (natCone b))
          (thomSebastiani (MvPolynomial.C (π ^ s₀) * facePoly f τ)
            (MvPolynomial.C (π ^ t₀) * facePoly g γ)) s =
        (Nat.card 𝓀[K] : ℂ) ^ (-(s₀ : ℂ) * s - (vecWeight (a 0) : ℂ)) *
          faceZeta K π f g τ γ a b (supportMinNat f (a 0)) (t₀ - s₀) s := by
    have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [faceZeta_translate_left hπ hf0 g τ γ a b ha₀ s₀ t₀ hs,
      show t₀ = s₀ + (t₀ - s₀) from (Nat.add_sub_cancel' hlt.le).symm,
      show s₀ + (t₀ - s₀) - s₀ = t₀ - s₀ by omega,
      faceZeta_factor_min hπ f g τ γ a b s₀ (supportMinNat f (a 0)) (t₀ - s₀) s,
      ← mul_assoc, ← Complex.cpow_add _ _ hq0]
    congr 2
    ring
  rw [hsplit, ht1, ht2]

/-- Internal induction step for **Lemma `ez-induction`** (`arXiv:2412.08354v1`, Section 4.1, with
repaired `μ_k, ν_k` index): one-step Hosokawa recurrence for `faceZeta` on cones of `u + 1` and
`v + 1` generators, assuming Proposition `important-computation` for total generator counts
`< u + v + 2`. -/
private lemma faceZeta_recurrence_of_ih [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : 𝒪[K]} (hπ : Irreducible π)
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsFace f τ) (hγ : IsFace g γ)
    {u v : ℕ} (a : Fin (u + 1) → ι → ℕ) (b : Fin (v + 1) → κ → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)))
    (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)))
    (ha_sub : natCone a ⊆ closedFaceCone f τ)
    (hb_sub : natCone b ⊆ closedFaceCone g γ)
    (ih : ∀ {u' v' : ℕ}, u' + v' < (u + 1) + (v + 1) →
      ∀ {f' : MvPolynomial ι 𝒪[K]} {g' : MvPolynomial κ 𝒪[K]},
        IsNewtonNonCritical K f' → IsNewtonNonCritical K g' →
        ∀ {τ' : Set (ι → ℝ)} {γ' : Set (κ → ℝ)}, IsFace f' τ' → IsFace g' γ' →
        ∀ (a' : Fin u' → ι → ℕ) (b' : Fin v' → κ → ℕ),
          LinearIndependent ℝ (fun i r ↦ (a' i r : ℝ)) →
          LinearIndependent ℝ (fun j t ↦ (b' j t : ℝ)) →
          natCone a' ⊆ closedFaceCone f' τ' →
          natCone b' ⊆ closedFaceCone g' γ' →
          ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
            igusaZetaRegion K (prodRegion (natCone a') (natCone b'))
                (thomSebastiani (facePoly f' τ') (facePoly g' γ')) s =
              Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
                ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                  ∏ i : Fin u', ∏ j : Fin v', poleFactor K f' g' (a' i) (b' j) s))
    {k : ℕ} (hk : 1 ≤ k) :
    let c := supportMinNat f (a 0)
    let d := supportMinNat g (b 0)
    ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
      faceZeta K π f g τ γ a b (hosokawaSeq c d k).1 (hosokawaSeq c d k).2 s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
            ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
              ∏ p ∈ (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).erase (0, 0),
                poleFactor K f g (a p.1) (b p.2) s) +
          (Nat.card 𝓀[K] : ℂ) ^
            (-(hosokawaMu c d k : ℂ) * s -
              (hosokawaNuNat c d (vecWeight (a 0)) (vecWeight (b 0)) k : ℂ)) *
            faceZeta K π f g τ γ a b
              (hosokawaSeq c d (k + 1)).1 (hosokawaSeq c d (k + 1)).2 s := by
  intro c d
  rcases lt_trichotomy (hosokawaSeq c d k).1 (hosokawaSeq c d k).2 with hlt | heq | hgt
  · rw [hosokawaSeq_succ hk, hosokawaStep_lt hlt, hosokawaMu_def, min_eq_left hlt.le,
      hosokawaNuNat_lt hlt]
    exact faceZeta_step_lt hπ hf hg hτ hγ a b ha_li hb_li ha_sub hb_sub ih hlt
  · rw [hosokawaSeq_succ hk, hosokawaStep_eq heq, hosokawaMu_def, min_eq_left heq.le,
      hosokawaNuNat_eq heq]
    have hstep := faceZeta_step_eq hπ hf hg hτ hγ a b ha_li hb_li ha_sub hb_sub ih
      (hosokawaSeq c d k).1
    simpa only [← heq] using hstep
  · rw [hosokawaSeq_succ hk, hosokawaStep_gt hgt, hosokawaMu_def, min_eq_right hgt.le,
      hosokawaNuNat_gt hgt]
    exact faceZeta_step_gt hπ hf hg hτ hγ a b ha_li hb_li ha_sub hb_sub ih hgt

/-- **Lemma `ez-base`** (`arXiv:2412.08354`, Section 4.1, with repaired `μ_k, ν_k` index):
one-step Hosokawa recurrence for `faceZeta` in the `u = v = 1` base case (`a₀` and `b₀` single
generators with `m_f(a₀) > 0` and `m_g(b₀) > 0`). -/
theorem faceZeta_recurrence_one [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : 𝒪[K]} (hπ : Irreducible π)
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsFace f τ) (hγ : IsFace g γ)
    (a₀ : ι → ℕ) (b₀ : κ → ℕ)
    (ha₀ : natCone ![a₀] ⊆ closedFaceCone f τ)
    (hb₀ : natCone ![b₀] ⊆ closedFaceCone g γ)
    (hc : 0 < supportMinNat f a₀) (hd : 0 < supportMinNat g b₀)
    {k : ℕ} (hk : 1 ≤ k) :
    let c := supportMinNat f a₀
    let d := supportMinNat g b₀
    ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
      faceZeta K π f g τ γ ![a₀] ![b₀] (hosokawaSeq c d k).1 (hosokawaSeq c d k).2 s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
            (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) +
          (Nat.card 𝓀[K] : ℂ) ^
            (-(hosokawaMu c d k : ℂ) * s -
              (hosokawaNuNat c d (vecWeight a₀) (vecWeight b₀) k : ℂ)) *
            faceZeta K π f g τ γ ![a₀] ![b₀]
              (hosokawaSeq c d (k + 1)).1 (hosokawaSeq c d (k + 1)).2 s := by
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; subst h0
    have hsm : supportMinNat f (0 : ι → ℕ) = 0 := by
      rw [supportMinNat_def]; split_ifs with h <;> simp
    omega
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0; subst h0
    have hsm : supportMinNat g (0 : κ → ℕ) = 0 := by
      rw [supportMinNat_def]; split_ifs with h <;> simp
    omega
  have ha_li : LinearIndependent ℝ (fun i : Fin 1 ↦ fun r ↦ (![a₀] i r : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 i
    rw [Fin.eq_zero i]
    obtain ⟨r, hr⟩ := Function.ne_iff.mp ha₀_ne
    have h0 := congr_fun hc0 r
    simp only [Fin.sum_univ_one, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr hr)
  have hb_li : LinearIndependent ℝ (fun j : Fin 1 ↦ fun t ↦ (![b₀] j t : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 j
    rw [Fin.eq_zero j]
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hb₀_ne
    have h0 := congr_fun hc0 t
    simp only [Fin.sum_univ_one, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr ht)
  have ih : ∀ {u' v' : ℕ}, u' + v' < (0 + 1) + (0 + 1) →
      ∀ {f' : MvPolynomial ι 𝒪[K]} {g' : MvPolynomial κ 𝒪[K]},
        IsNewtonNonCritical K f' → IsNewtonNonCritical K g' →
        ∀ {τ' : Set (ι → ℝ)} {γ' : Set (κ → ℝ)}, IsFace f' τ' → IsFace g' γ' →
        ∀ (a' : Fin u' → ι → ℕ) (b' : Fin v' → κ → ℕ),
          LinearIndependent ℝ (fun i r ↦ (a' i r : ℝ)) →
          LinearIndependent ℝ (fun j t ↦ (b' j t : ℝ)) →
          natCone a' ⊆ closedFaceCone f' τ' →
          natCone b' ⊆ closedFaceCone g' γ' →
          ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
            igusaZetaRegion K (prodRegion (natCone a') (natCone b'))
                (thomSebastiani (facePoly f' τ') (facePoly g' γ')) s =
              Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
                ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                  ∏ i : Fin u', ∏ j : Fin v', poleFactor K f' g' (a' i) (b' j) s) := by
    intro u' v' huv f' g' hf' hg' τ' γ' hτ' hγ' a' b' ha' hb' ha's hb's
    rcases (by omega : u' = 0 ∨ v' = 0) with rfl | rfl
    · simp only [Fin.prod_univ_zero, mul_one, natCone_isEmpty a']
      exact faceComputation_zero_left hf' hg' hτ' hγ' b' hb' hb's
    · simp only [Fin.prod_univ_zero, Finset.prod_const_one, mul_one, natCone_isEmpty b']
      exact faceComputation_zero_right hf' hg' hτ' hγ' a' ha' ha's
  have hrec := faceZeta_recurrence_of_ih hπ hf hg hτ hγ ![a₀] ![b₀] ha_li hb_li ha₀ hb₀ ih hk
  have herase : (Finset.univ : Finset (Fin 1 × Fin 1)).erase (0, 0) = ∅ := by
    ext ⟨i, j⟩
    simp [Fin.eq_zero i, Fin.eq_zero j]
  simpa only [herase, Finset.prod_empty, mul_one, Matrix.cons_val_zero] using hrec

end RecurrenceLemmas

/-! ### Part 2: Proposition `important-computation` -/

section ImportantComputation

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma important_computation_aux [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] :
    ∀ (N : ℕ) {u v : ℕ}, u + v = N →
      ∀ {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]},
        IsNewtonNonCritical K f → IsNewtonNonCritical K g →
        ∀ {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)}, IsFace f τ → IsFace g γ →
        ∀ (a : Fin u → ι → ℕ) (b : Fin v → κ → ℕ),
          LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)) →
          LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)) →
          natCone a ⊆ closedFaceCone f τ →
          natCone b ⊆ closedFaceCone g γ →
          ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
            igusaZetaRegion K (prodRegion (natCone a) (natCone b))
                (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
              Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
                ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                  ∏ i : Fin u, ∏ j : Fin v, poleFactor K f g (a i) (b j) s) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro u v huv f g hf hg τ γ hτ hγ a b ha_li hb_li ha_sub hb_sub
    cases u with
    | zero =>
      simp only [Fin.prod_univ_zero, mul_one, natCone_isEmpty a]
      exact faceComputation_zero_left hf hg hτ hγ b hb_li hb_sub
    | succ u =>
      cases v with
      | zero =>
        simp only [Fin.prod_univ_zero, Finset.prod_const_one, mul_one, natCone_isEmpty b]
        exact faceComputation_zero_right hf hg hτ hγ a ha_li ha_sub
      | succ v =>
        obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
        have hf0 : f ≠ 0 := isNewtonNonCritical_ne_zero hf
        have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
        have ih_lt : ∀ {u' v' : ℕ}, u' + v' < (u + 1) + (v + 1) →
            ∀ {f' : MvPolynomial ι 𝒪[K]} {g' : MvPolynomial κ 𝒪[K]},
              IsNewtonNonCritical K f' → IsNewtonNonCritical K g' →
              ∀ {τ' : Set (ι → ℝ)} {γ' : Set (κ → ℝ)}, IsFace f' τ' → IsFace g' γ' →
              ∀ (a' : Fin u' → ι → ℕ) (b' : Fin v' → κ → ℕ),
                LinearIndependent ℝ (fun i r ↦ (a' i r : ℝ)) →
                LinearIndependent ℝ (fun j t ↦ (b' j t : ℝ)) →
                natCone a' ⊆ closedFaceCone f' τ' →
                natCone b' ⊆ closedFaceCone g' γ' →
                ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
                  igusaZetaRegion K (prodRegion (natCone a') (natCone b'))
                      (thomSebastiani (facePoly f' τ') (facePoly g' γ')) s =
                    Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
                      ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                        ∏ i : Fin u', ∏ j : Fin v', poleFactor K f' g' (a' i) (b' j) s) :=
          fun {u' v'} hlt {f' g'} hf' hg' {τ' γ'} hτ' hγ' a' b' ha' hb' ha's hb's ↦
            ih (u' + v') (huv ▸ hlt) rfl hf' hg' hτ' hγ' a' b' ha' hb' ha's hb's
        by_cases hc0 : supportMinNat f (a 0) = 0
        · have ha₀ : (fun r ↦ (a 0 r : ℝ)) ∈ closedFaceCone f τ :=
            ha_sub (by simpa only [one_mul] using natCone_head_mem a 1)
          have ha_succ_li : LinearIndependent ℝ (fun i r ↦ (a (Fin.succ i) r : ℝ)) :=
            ha_li.comp Fin.succ (fun _ _ h ↦ Fin.succ_inj.mp h)
          obtain ⟨P₁, hP₁⟩ := ih_lt (by omega : u + (v + 1) < (u + 1) + (v + 1)) hf hg hτ hγ
            (a ∘ Fin.succ) b ha_succ_li hb_li ((natCone_succ_subset a).trans ha_sub) hb_sub
          have hne0 : a 0 ≠ 0 := fun h0 ↦ ha_li.ne_zero 0 (funext fun r ↦ by simp [h0])
          have hwt_pos : 0 < vecWeight (a 0) := by
            rw [vecWeight_def]
            obtain ⟨r, hr⟩ := Function.ne_iff.mp hne0
            exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
              ⟨r, Finset.mem_univ r, Nat.pos_of_ne_zero hr⟩
          have hq1 : (1 : ℚ) < (Nat.card 𝓀[K] : ℚ) := by
            exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
          let coeffQ : ℚ := 1 - (Nat.card 𝓀[K] : ℚ)⁻¹ ^ vecWeight (a 0)
          have hcoeffQ_ne : coeffQ ≠ 0 := by
            have hlt : (Nat.card 𝓀[K] : ℚ)⁻¹ ^ vecWeight (a 0) < 1 :=
              pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq1) hwt_pos.ne'
            linarith [show coeffQ = 1 - (Nat.card 𝓀[K] : ℚ)⁻¹ ^ vecWeight (a 0) from rfl]
          refine ⟨Polynomial.C coeffQ⁻¹ * P₁, fun s hs ↦ ?_⟩
          obtain ⟨ha_split, ha_disj⟩ := natCone_split_head a ha_li
          have hZ_split :
              igusaZetaRegion K (prodRegion (natCone a) (natCone b))
                  (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
                igusaZetaRegion K (prodRegion (natCone (a ∘ Fin.succ)) (natCone b))
                    (thomSebastiani (facePoly f τ) (facePoly g γ)) s +
                  igusaZetaRegion K
                    (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a) (natCone b))
                    (thomSebastiani (facePoly f τ) (facePoly g γ)) s := by
            conv_lhs => rw [ha_split, prodRegion_left_union]
            exact igusaZetaRegion_union_disjoint (disjoint_prodRegion_left ha_disj (natCone b))
              (thomSebastiani (facePoly f τ) (facePoly g γ)) hs
          have hZ_tail :
              igusaZetaRegion K
                  (prodRegion ((fun y ↦ (fun r ↦ (a 0 r : ℝ)) + y) '' natCone a) (natCone b))
                  (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
                (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (a 0) : ℂ)) *
                  igusaZetaRegion K (prodRegion (natCone a) (natCone b))
                    (thomSebastiani (facePoly f τ) (facePoly g γ)) s := by
            have ht := faceZeta_translate_left hπ hf0 g τ γ a b ha₀ 0 0 hs
            simpa only [faceZeta_def, pow_zero, map_one, one_mul, hc0, add_zero] using ht
          have hprod_eq :
              (∏ i : Fin (u + 1), ∏ j : Fin (v + 1), poleFactor K f g (a i) (b j) s) =
                ∏ i : Fin u, ∏ j : Fin (v + 1), poleFactor K f g (a (Fin.succ i)) (b j) s := by
            rw [Fin.prod_univ_succ]
            have h0 : ∏ j : Fin (v + 1), poleFactor K f g (a 0) (b j) s = 1 :=
              Finset.prod_eq_one fun j _ ↦
                poleFactor_eq_one_of_zero K f g (a 0) (b j) s (Or.inl hc0)
            rw [h0, one_mul]
          have hcoeffC : (coeffQ : ℂ) = 1 - (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (a 0) : ℂ)) := by
            simp only [coeffQ, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_inv,
              Rat.cast_natCast, Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
          have hcoeffC_ne : (coeffQ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hcoeffQ_ne
          have hmul : (coeffQ : ℂ) * igusaZetaRegion K (prodRegion (natCone a) (natCone b))
              (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
              Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₁ /
                ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                  ∏ i : Fin (u + 1), ∏ j : Fin (v + 1), poleFactor K f g (a i) (b j) s) := by
            have hP₁' := hP₁ s hs
            dsimp only [Function.comp_apply] at hP₁'
            rw [hcoeffC, sub_mul, one_mul, ← hZ_tail, hZ_split, hprod_eq, ← hP₁']
            ring
          have hres := congr_arg ((coeffQ : ℂ)⁻¹ * ·) hmul
          rw [← mul_assoc, inv_mul_cancel₀ hcoeffC_ne, one_mul] at hres
          rw [hres, map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_inv, mul_div_assoc']
        · by_cases hd0 : supportMinNat g (b 0) = 0
          · have hb₀ : (fun t ↦ (b 0 t : ℝ)) ∈ closedFaceCone g γ :=
              hb_sub (by simpa only [one_mul] using natCone_head_mem b 1)
            have hb_succ_li : LinearIndependent ℝ (fun j t ↦ (b (Fin.succ j) t : ℝ)) :=
              hb_li.comp Fin.succ (fun _ _ h ↦ Fin.succ_inj.mp h)
            obtain ⟨P₁, hP₁⟩ := ih_lt (by omega : (u + 1) + v < (u + 1) + (v + 1)) hf hg hτ hγ
              a (b ∘ Fin.succ) ha_li hb_succ_li ha_sub ((natCone_succ_subset b).trans hb_sub)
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
            obtain ⟨hb_split, hb_disj⟩ := natCone_split_head b hb_li
            have hZ_split :
                igusaZetaRegion K (prodRegion (natCone a) (natCone b))
                    (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
                  igusaZetaRegion K (prodRegion (natCone a) (natCone (b ∘ Fin.succ)))
                      (thomSebastiani (facePoly f τ) (facePoly g γ)) s +
                    igusaZetaRegion K
                      (prodRegion (natCone a) ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
                      (thomSebastiani (facePoly f τ) (facePoly g γ)) s := by
              conv_lhs => rw [hb_split, prodRegion_right_union]
              exact igusaZetaRegion_union_disjoint (disjoint_prodRegion_right (natCone a) hb_disj)
                (thomSebastiani (facePoly f τ) (facePoly g γ)) hs
            have hZ_tail :
                igusaZetaRegion K
                    (prodRegion (natCone a) ((fun y ↦ (fun t ↦ (b 0 t : ℝ)) + y) '' natCone b))
                    (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
                  (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (b 0) : ℂ)) *
                    igusaZetaRegion K (prodRegion (natCone a) (natCone b))
                      (thomSebastiani (facePoly f τ) (facePoly g γ)) s := by
              have ht := faceZeta_translate_right hπ f hg0 τ γ a b hb₀ 0 0 hs
              simpa only [faceZeta_def, pow_zero, map_one, one_mul, hd0, add_zero] using ht
            have hprod_eq :
                (∏ i : Fin (u + 1), ∏ j : Fin (v + 1), poleFactor K f g (a i) (b j) s) =
                  ∏ i : Fin (u + 1), ∏ j : Fin v, poleFactor K f g (a i) (b (Fin.succ j)) s := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [Fin.prod_univ_succ,
                poleFactor_eq_one_of_zero K f g (a i) (b 0) s (Or.inr hd0), one_mul]
            have hcoeffC : (coeffQ : ℂ) = 1 - (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight (b 0) : ℂ)) := by
              simp only [coeffQ, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_inv,
                Rat.cast_natCast, Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
            have hcoeffC_ne : (coeffQ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hcoeffQ_ne
            have hmul : (coeffQ : ℂ) * igusaZetaRegion K (prodRegion (natCone a) (natCone b))
                (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
                Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₁ /
                  ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                    ∏ i : Fin (u + 1), ∏ j : Fin (v + 1), poleFactor K f g (a i) (b j) s) := by
              have hP₁' := hP₁ s hs
              dsimp only [Function.comp_apply] at hP₁'
              rw [hcoeffC, sub_mul, one_mul, ← hZ_tail, hZ_split, hprod_eq, ← hP₁']
              ring
            have hres := congr_arg ((coeffQ : ℂ)⁻¹ * ·) hmul
            rw [← mul_assoc, inv_mul_cancel₀ hcoeffC_ne, one_mul] at hres
            rw [hres, map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_inv, mul_div_assoc']
          · have hc : 0 < supportMinNat f (a 0) := Nat.pos_of_ne_zero hc0
            have hd : 0 < supportMinNat g (b 0) := Nat.pos_of_ne_zero hd0
            let c := supportMinNat f (a 0)
            let d := supportMinNat g (b 0)
            let S : Finset (Fin (u + 1) × Fin (v + 1)) := Finset.univ.erase (0, 0)
            let M : ℕ → ℕ := fun n ↦ ∑ m ∈ Finset.Icc 1 n, hosokawaMu c d m
            let Nu : ℕ → ℕ := fun n ↦
              ∑ m ∈ Finset.Icc 1 n, hosokawaNuNat c d (vecWeight (a 0)) (vecWeight (b 0)) m
            have htele : ∀ n : ℕ, ∃ R : ℚ[X], ∀ s : ℂ, 0 < s.re →
                faceZeta K π f g τ γ a b (hosokawaSeq c d 1).1 (hosokawaSeq c d 1).2 s =
                  Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) R /
                      ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                        ∏ p ∈ S, poleFactor K f g (a p.1) (b p.2) s) +
                    (Nat.card 𝓀[K] : ℂ) ^ (-(M n : ℂ) * s - (Nu n : ℂ)) *
                      faceZeta K π f g τ γ a b
                        (hosokawaSeq c d (n + 1)).1 (hosokawaSeq c d (n + 1)).2 s := by
              intro n
              induction n with
              | zero =>
                refine ⟨0, fun s _ ↦ ?_⟩
                simp [M, Nu]
              | succ n ihn =>
                obtain ⟨Rₙ, hRₙ⟩ := ihn
                obtain ⟨Qₙ, hQₙ⟩ := faceZeta_recurrence_of_ih hπ hf hg hτ hγ a b ha_li hb_li
                  ha_sub hb_sub ih_lt (Nat.succ_pos n)
                refine ⟨Rₙ + Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ Nu n) *
                    Polynomial.X ^ M n * Qₙ, fun s hs ↦ ?_⟩
                have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
                have hM_succ : M (n + 1) = M n + hosokawaMu c d (n + 1) := by
                  simp only [M, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
                have hNu_succ : Nu (n + 1) =
                    Nu n + hosokawaNuNat c d (vecWeight (a 0)) (vecWeight (b 0)) (n + 1) := by
                  simp only [Nu, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
                have hexp :
                    (Nat.card 𝓀[K] : ℂ) ^ (-(M n : ℂ) * s - (Nu n : ℂ)) *
                        (Nat.card 𝓀[K] : ℂ) ^ (-(hosokawaMu c d (n + 1) : ℂ) * s -
                          (hosokawaNuNat c d (vecWeight (a 0)) (vecWeight (b 0)) (n + 1) : ℂ)) =
                      (Nat.card 𝓀[K] : ℂ) ^ (-(M (n + 1) : ℂ) * s - (Nu (n + 1) : ℂ)) := by
                  rw [← Complex.cpow_add _ _ hq0, hM_succ, hNu_succ]
                  congr 1; push_cast; ring
                rw [hRₙ s hs, hQₙ s hs, mul_add, ← add_assoc, ← mul_assoc, hexp]
                congr 1
                rw [map_add, add_div, map_mul, ← cpow_neg_mul_sub_natCast (M n) (Nu n) s,
                  mul_div_assoc']
            let p : ℕ := hosokawaPeriod c d
            obtain ⟨Rₚ, hRₚ⟩ := htele p
            have hper : hosokawaSeq c d (p + 1) = hosokawaSeq c d 1 := by
              rw [Nat.add_comm]
              exact hosokawaSeq_periodic hc hd 1 le_rfl
            have hMp : M p = Nat.lcm c d := sum_hosokawaMu_Icc_one_eq_lcm hc hd
            have hNup : Nu p =
                (c / Nat.gcd c d) * vecWeight (b 0) + (d / Nat.gcd c d) * vecWeight (a 0) :=
              sum_hosokawaNuNat_Icc_one_eq hc hd
            have hZ1_rat : ∃ P₁ : ℚ[X], ∀ s : ℂ, 0 < s.re →
                faceZeta K π f g τ γ a b c d s =
                  Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₁ /
                    ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                      ∏ i : Fin (u + 1), ∏ j : Fin (v + 1), poleFactor K f g (a i) (b j) s) := by
              refine ⟨Rₚ, fun s hs ↦ ?_⟩
              have hrp := hRₚ s hs
              rw [hper, hosokawaSeq_one, hMp, hNup] at hrp
              have hqpow :
                  (Nat.card 𝓀[K] : ℂ) ^ (-((Nat.lcm c d : ℕ) : ℂ) * s -
                      (((c / Nat.gcd c d) * vecWeight (b 0) +
                        (d / Nat.gcd c d) * vecWeight (a 0) : ℕ) : ℂ)) =
                    qPowPoleExponent K f g (a 0) (b 0) s := by
                rw [qPowPoleExponent_of_pos K f g (a 0) (b 0) s hc hd]
                congr 1; push_cast; ring
              have hpf_mul :
                  poleFactor K f g (a 0) (b 0) s * faceZeta K π f g τ γ a b c d s =
                    Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Rₚ /
                      ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                        ∏ p ∈ S, poleFactor K f g (a p.1) (b p.2) s) := by
                dsimp only at hrp
                rw [poleFactor_def, sub_mul, one_mul, ← hqpow]
                nth_rw 1 [hrp]
                rw [add_sub_cancel_right]
              have hpf_ne : poleFactor K f g (a 0) (b 0) s ≠ 0 :=
                poleFactor_ne_zero f g (a 0) (b 0) hs
              have hprod_all :
                  (∏ i : Fin (u + 1), ∏ j : Fin (v + 1), poleFactor K f g (a i) (b j) s) =
                    poleFactor K f g (a 0) (b 0) s *
                      ∏ p ∈ S, poleFactor K f g (a p.1) (b p.2) s := by
                rw [← Fintype.prod_prod_type (f :=
                  fun p : Fin (u + 1) × Fin (v + 1) ↦ poleFactor K f g (a p.1) (b p.2) s)]
                exact (Finset.mul_prod_erase Finset.univ
                  (fun p : Fin (u + 1) × Fin (v + 1) ↦ poleFactor K f g (a p.1) (b p.2) s)
                  (Finset.mem_univ (0, 0))).symm
              apply mul_left_cancel₀ hpf_ne
              rw [hpf_mul, hprod_all, mul_div_assoc',
                mul_left_comm (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s))
                  (poleFactor K f g (a 0) (b 0) s),
                mul_div_mul_left _ _ hpf_ne]
            obtain ⟨H₀, hH₀⟩ := faceZeta_step_eq hπ hf hg hτ hγ a b ha_li hb_li ha_sub hb_sub
              ih_lt 0
            obtain ⟨P₁, hP₁⟩ := hZ1_rat
            let P₁' :=
              Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ (vecWeight (a 0) + vecWeight (b 0))) * P₁
            obtain ⟨P, hP⟩ := poleFactorProd_ratPoly_add f g (fun p ↦ (a p.1, b p.2))
              (Finset.erase_subset (0, 0) Finset.univ) le_rfl H₀ P₁'
            refine ⟨P, fun s hs ↦ ?_⟩
            have h00 : igusaZetaRegion K (prodRegion (natCone a) (natCone b))
                (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
                faceZeta K π f g τ γ a b 0 0 s := by
              simp [faceZeta_def]
            rw [h00, hH₀ s hs, hP₁ s hs,
              cpow_neg_mul_sub_natCast (K := K) 0 (vecWeight (a 0) + vecWeight (b 0)) s]
            have hP₁' :
                Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s))
                    (Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ (vecWeight (a 0) + vecWeight (b 0))) *
                      1) *
                    (Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₁ /
                      ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                        ∏ i : Fin (u + 1), ∏ j : Fin (v + 1), poleFactor K f g (a i) (b j) s)) =
                  Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P₁' /
                    ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
                      ∏ p ∈ (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))),
                        poleFactor K f g (a p.1) (b p.2) s) := by
              rw [mul_one, mul_div_assoc', ← map_mul, ← Fintype.prod_prod_type (f :=
                fun p : Fin (u + 1) × Fin (v + 1) ↦ poleFactor K f g (a p.1) (b p.2) s)]
            simp only [pow_zero]
            rw [hP₁', hP s hs, Fintype.prod_prod_type (f :=
              fun p : Fin (u + 1) × Fin (v + 1) ↦ poleFactor K f g (a p.1) (b p.2) s)]

/-- **Proposition `important-computation`** (`arXiv:2412.08354`, Section 4.1):
for Newton non-critical `f, g`, faces `τ, γ`, and `ℝ`-linearly independent generator families
`a, b` with `natCone a ⊆ closedFaceCone f τ` and `natCone b ⊆ closedFaceCone g γ`, there exists
a univariate rational polynomial `P : ℚ[X]` such that for all `0 < s.re`,
`Z_{Δ₁ × Δ₂}(f_τ ⊕ g_γ; s) = P(q^{-s}) / ((1 - q^{-1-s}) ∏_{i,j} (1 - q^{c_{a_i,b_j}(s)}))`. -/
theorem igusaZetaRegion_natCone_facePoly_thomSebastiani
    [MeasurableSpace K] [BorelSpace K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsFace f τ) (hγ : IsFace g γ)
    {u v : ℕ} (a : Fin u → ι → ℕ) (b : Fin v → κ → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)))
    (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)))
    (ha_sub : natCone a ⊆ closedFaceCone f τ)
    (hb_sub : natCone b ⊆ closedFaceCone g γ) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K (prodRegion (natCone a) (natCone b))
          (thomSebastiani (facePoly f τ) (facePoly g γ)) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ i : Fin u, ∏ j : Fin v, poleFactor K f g (a i) (b j) s) :=
  important_computation_aux (u + v) rfl hf hg hτ hγ a b ha_li hb_li ha_sub hb_sub

/-- **Lemma `ez-induction`** (`arXiv:2412.08354v1`, Section 4.1, with repaired `μ_k, ν_k` index):
unconditional one-step Hosokawa recurrence for `faceZeta` on cones of `u + 1` and `v + 1`
generators, discharging the induction hypothesis via
`igusaZetaRegion_natCone_facePoly_thomSebastiani`. -/
theorem faceZeta_recurrence [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : 𝒪[K]} (hπ : Irreducible π)
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsFace f τ) (hγ : IsFace g γ)
    {u v : ℕ} (a : Fin (u + 1) → ι → ℕ) (b : Fin (v + 1) → κ → ℕ)
    (ha_li : LinearIndependent ℝ (fun i r ↦ (a i r : ℝ)))
    (hb_li : LinearIndependent ℝ (fun j t ↦ (b j t : ℝ)))
    (ha_sub : natCone a ⊆ closedFaceCone f τ)
    (hb_sub : natCone b ⊆ closedFaceCone g γ)
    {k : ℕ} (hk : 1 ≤ k) :
    let c := supportMinNat f (a 0)
    let d := supportMinNat g (b 0)
    ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
      faceZeta K π f g τ γ a b (hosokawaSeq c d k).1 (hosokawaSeq c d k).2 s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
            ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
              ∏ p ∈ (Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).erase (0, 0),
                poleFactor K f g (a p.1) (b p.2) s) +
          (Nat.card 𝓀[K] : ℂ) ^
            (-(hosokawaMu c d k : ℂ) * s -
              (hosokawaNuNat c d (vecWeight (a 0)) (vecWeight (b 0)) k : ℂ)) *
            faceZeta K π f g τ γ a b
              (hosokawaSeq c d (k + 1)).1 (hosokawaSeq c d (k + 1)).2 s :=
  faceZeta_recurrence_of_ih hπ hf hg hτ hγ a b ha_li hb_li ha_sub hb_sub
    (fun {_ _} _ {_ _} hf' hg' {_ _} hτ' hγ' a' b' ha' hb' ha's hb's ↦
      igusaZetaRegion_natCone_facePoly_thomSebastiani hf' hg' hτ' hγ' a' b' ha' hb' ha's hb's)
    hk

end ImportantComputation

end Papers.arxiv_2412_08354
