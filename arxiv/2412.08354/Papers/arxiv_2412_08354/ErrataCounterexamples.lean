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
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2412_08354.Defs
public import Papers.arxiv_2412_08354.ErrataMainCor
public import Papers.arxiv_2412_08354.PeriodicSequence

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Padics.LocalField
import Papers.arxiv_2412_08354.NewtonPolyhedron
import Papers.arxiv_2412_08354.StationaryPhase
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Explicit 5-adic Counterexamples to Printed Lemmas `ez-base` and `ez-induction`

Explicit `ℚ_[5]` counterexamples refuting the literal `k + 1` index shift in Lemma `ez-base`
and Lemma `ez-induction` (`arXiv:2412.08354`), proved under standard Lean axioms. Together with
`Papers.arxiv_2412_08354.ErrataMainCor`, this completes all compiled source discrepancy disproofs.

## Main declarations

* `Papers.arxiv_2412_08354.ez_base_witness_hypotheses`
* `Papers.arxiv_2412_08354.ez_base_printed_false`
* `Papers.arxiv_2412_08354.ez_induction_witness_hypotheses`
* `Papers.arxiv_2412_08354.ez_induction_printed_false`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  L495--501 (`ez-base`), L584--590 (`ez-induction`).
-/

public section

open Filter MeasureTheory Measure Set ValuativeRel
open scoped ENNReal NNReal Polynomial Pointwise Topology

namespace Papers.arxiv_2412_08354

/-! ### Counterexample 2: Printed Lemma `ez-base` -/

section EzBaseCounterexample

private lemma natCone_fin1_eq : natCone ![fun _ : Fin 1 ↦ (1 : ℕ)] =
    nonnegOrthant (Fin 1) ∩ {x : Fin 1 → ℝ | ∃ k : ℕ, x = fun _ ↦ (k : ℝ)} := by
  ext x; simp only [mem_natCone_iff, Set.mem_inter_iff, mem_nonnegOrthant_iff, Set.mem_ofPred_eq,
    Fin.sum_univ_one, Matrix.cons_val_zero]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ hk ▸ Nat.cast_nonneg _, k 0, by simp [hk]⟩,
    fun ⟨_, k, hk⟩ ↦ ⟨fun _ ↦ k, by simp [hk]⟩⟩

private lemma valuationRegion_natCone_fin1 (p : ℕ) [Fact p.Prime] :
    valuationRegion ℚ_[p] (natCone ![fun _ : Fin 1 ↦ (1 : ℕ)]) =
      valuationRegion ℚ_[p] (nonnegOrthant (Fin 1)) := by
  ext x; simp only [mem_valuationRegion_iff, natCone_fin1_eq, Set.mem_inter_iff,
    mem_nonnegOrthant_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, hx⟩ ↦ ⟨k, hk.1, hx⟩,
    fun ⟨k, hk, hx⟩ ↦ ⟨k, ⟨hk, k 0, funext fun i ↦ by rw [Fin.eq_zero i]⟩, hx⟩⟩

private lemma natCone_fin1_split : natCone ![fun _ : Fin 1 ↦ (1 : ℕ)] = {(0 : Fin 1 → ℝ)} ∪
    (fun y ↦ (fun _ : Fin 1 ↦ (1 : ℝ)) + y) '' natCone ![fun _ : Fin 1 ↦ (1 : ℕ)] := by
  ext x; simp only [natCone_fin1_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_inter_iff, mem_nonnegOrthant_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, k, rfl⟩; cases k with
    | zero => exact Or.inl (funext fun _ ↦ by simp)
    | succ m => exact Or.inr ⟨fun _ ↦ (m : ℝ), ⟨fun _ ↦ Nat.cast_nonneg _, m, rfl⟩,
        funext fun _ ↦ by simp [add_comm]⟩
  · rintro (rfl | ⟨y, ⟨_, m, rfl⟩, rfl⟩)
    · exact ⟨fun _ ↦ le_rfl, 0, funext fun _ ↦ by simp⟩
    · exact ⟨fun _ ↦ by simp only [Pi.add_apply]; positivity, m + 1,
        funext fun _ ↦ by simp [add_comm]⟩

private lemma disjoint_zero_translate_natCone_fin1 : Disjoint {(0 : Fin 1 → ℝ)}
    ((fun y ↦ (fun _ : Fin 1 ↦ (1 : ℝ)) + y) '' natCone ![fun _ : Fin 1 ↦ (1 : ℕ)]) :=
  Set.disjoint_left.mpr fun _ h0 ⟨y, hy, hy_eq⟩ ↦ by
    rw [Set.mem_singleton_iff] at h0; subst h0; rw [natCone_fin1_eq] at hy
    have h0' := congr_fun hy_eq 0; simp only [Pi.add_apply, Pi.zero_apply] at h0'
    linarith [mem_nonnegOrthant_iff.mp hy.1 0]

private lemma abs_five_int (p : ℕ) [Fact p.Prime] :
    TauCeti.normalizedAbsoluteValue ℚ_[p] ((p : 𝒪[ℚ_[p]]) : ℚ_[p]) = (p : ℚ≥0)⁻¹ := by
  simpa [Padic.natCard_residueField p] using
    TauCeti.normalizedAbsoluteValue_irreducible (TauCeti.Padic.irreducible_natCast_self p)

private lemma measure_natCone_fin1 (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] : localSpaceHaar ℚ_[p] (Fin 1)
      (valuationRegion ℚ_[p] (natCone ![fun _ : Fin 1 ↦ (1 : ℕ)])) = 1 := by
  rw [valuationRegion_natCone_fin1, valuationRegion_nonnegOrthant_eq, localSpaceHaar_def,
    Measure.pi_pi, Fintype.prod_unique, localAddHaar_sdiff_zero, TauCeti.localAddHaar_integer]

private lemma monomialScale_ez {R : Type*} [CommRing R] (π : R) (c : Fin 1 → ℕ) (k d : ℕ) :
    monomialScale π c (MvPolynomial.C (π ^ k) * (MvPolynomial.X 0 ^ d)) =
      MvPolynomial.C (π ^ (k + d * c 0)) * (MvPolynomial.X 0 ^ d) := by
  have hpow : monomialScale π c (MvPolynomial.X (0 : Fin 1) ^ d) =
      (monomialScale π c (MvPolynomial.X 0)) ^ d := by
    rw [monomialScale_def, map_pow, ← monomialScale_def]
  rw [monomialScale_mul, monomialScale_C, hpow, monomialScale_X, mul_pow, ← map_pow, ← pow_mul,
    ← mul_assoc, ← map_mul, ← pow_add, mul_comm (c 0) d]

private lemma monomialScale_zero_vec {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (f : MvPolynomial ι R) : monomialScale π (0 : ι → ℕ) f = f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h1 h2 => simp [h1, h2] | mul_X _ _ h1 => simp [h1]

/-- Joint verification of all hypotheses of Lemma `ez-base` on the `ℚ_[5]` witness
`f(x) = x^2`, `g(y) = y^3`, `τ = {2}`, `γ = {3}`, `a₀ = (1)`, `b₀ = (1)`. -/
theorem ez_base_witness_hypotheses :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let f : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
    let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3
    let τ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (2 : ℝ)}
    let γ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (3 : ℝ)}
    let a₀ : Fin 1 → ℕ := fun _ ↦ 1
    let b₀ : Fin 1 → ℕ := fun _ ↦ 1
    IsNewtonNonCritical ℚ_[5] f ∧ IsNewtonNonCritical ℚ_[5] g ∧
      IsFace f τ ∧ IsFace g γ ∧
      LinearIndependent ℝ (fun (i : Fin 1) r ↦ ((![a₀] i r : ℕ) : ℝ)) ∧
      LinearIndependent ℝ (fun (j : Fin 1) r ↦ ((![b₀] j r : ℕ) : ℝ)) ∧
      natCone ![a₀] ⊆ closedFaceCone f τ ∧ natCone ![b₀] ⊆ closedFaceCone g γ ∧
      supportMinNat f a₀ = 2 ∧ supportMinNat g b₀ = 3 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let a₀ : Fin 1 → ℕ := fun _ ↦ 1
  have hli : LinearIndependent ℝ (fun (i : Fin 1) (r : Fin 1) ↦ ((![a₀] i r : ℕ) : ℝ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.eq_zero i]; simpa [a₀] using
      congr_fun hc 0
  have hsub : ∀ {d : ℕ}, natCone ![a₀] ⊆
      closedFaceCone (MvPolynomial.X 0 ^ d : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
        {fun _ : Fin 1 ↦ (d : ℝ)} := fun {d} x hx ↦ by
    rw [natCone_fin1_eq] at hx; refine mem_closedFaceCone_iff.mpr ⟨hx.1, ?_⟩
    rintro p rfl; refine mem_firstMeetLocus_iff.mpr ⟨?_, ?_⟩
    · rw [newtonPolyhedron_X0_pow]; exact ⟨le_rfl, fun _ ↦ Nat.cast_nonneg d⟩
    · rw [supportMin_X0_pow hx.1]; simp [dotProduct, mul_comm]
  exact ⟨isNewtonNonCritical_X0_pow 5 1 (by norm_num), isNewtonNonCritical_X0_pow 5 1
    (by norm_num), (isFace_def _ _).mpr (Or.inl (isProperFace_fin1_X0_pow 5 2)),
    (isFace_def _ _).mpr (Or.inl (isProperFace_fin1_X0_pow 5 3)), hli, hli, hsub, hsub,
    by simpa [a₀] using supportMinNat_X0_pow (R := 𝒪[ℚ_[5]]) (n := 1) (d := 2) a₀,
    by simpa [a₀] using supportMinNat_X0_pow (R := 𝒪[ℚ_[5]]) (n := 1) (d := 3) a₀⟩

private noncomputable def ezZ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (u v : ℕ) (s : ℂ) : ℂ :=
  let a₀ : Fin 1 → ℕ := fun _ ↦ 1
  igusaZetaRegion ℚ_[p] (prodRegion (natCone ![a₀]) (natCone ![a₀]))
    (thomSebastiani (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ u) * (MvPolynomial.X 0 ^ 2))
      (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ v) * (MvPolynomial.X 0 ^ 3))) s

private lemma ezZ_evalInt (p : ℕ) [Fact p.Prime] (u v : ℕ) (z : Fin 1 ⊕ Fin 1 → ℚ_[p]) :
    evalInt (thomSebastiani (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ u) *
          (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) 𝒪[ℚ_[p]]))
        (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ v) *
          (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[p]]))) z =
      ((p : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ u * z (Sum.inl 0) ^ 2 +
        ((p : 𝒪[ℚ_[p]]) : ℚ_[p]) ^ v * z (Sum.inr 0) ^ 3 := by
  rw [show z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) from
    funext fun w ↦ by cases w <;> rfl, evalInt_thomSebastiani]; simp [evalInt_def]

private lemma ezZ_C_mul_pow (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp : p = 5) (m u v : ℕ) (s : ℂ) :
    ezZ p (m + u) (m + v) s = ((5 : ℂ) ^ (-s)) ^ m * ezZ p u v s := by
  subst hp
  have h1 : ∀ (a b : ℕ) (h : MvPolynomial (Fin 1) 𝒪[ℚ_[5]]), MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^
      (a + b)) * h = MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ a) *
        (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ b) * h) := fun a b h ↦ by
    rw [← mul_assoc, ← map_mul, pow_add]
  have hts : ∀ (a : 𝒪[ℚ_[5]]) (p₁ p₂ : MvPolynomial (Fin 1) 𝒪[ℚ_[5]]),
      thomSebastiani (MvPolynomial.C a * p₁) (MvPolynomial.C a * p₂) =
        MvPolynomial.C a * thomSebastiani p₁ p₂ := fun a p₁ p₂ ↦ by
    rw [thomSebastiani_def, thomSebastiani_def, map_mul, map_mul, MvPolynomial.rename_C,
      MvPolynomial.rename_C, mul_add]
  have h5irr : Irreducible (5 : 𝒪[ℚ_[5]]) := by
    simpa only [Nat.cast_ofNat] using TauCeti.Padic.irreducible_natCast_self 5
  dsimp only [ezZ]; simp only [Nat.cast_ofNat]
  rw [h1 m u _, h1 m v _, hts, igusaZetaRegion_C_mul_pow h5irr, Padic.natCard_residueField 5]
  simp only [Nat.cast_ofNat]; rw [cpow_neg_nat_mul_five]

private lemma ezZ_sphere0_left (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp : p = 5) {u v m : ℕ} (huv : u < v + 3 * m) (B : Set (Fin 1 → ℝ))
    (hB : ∀ l : Fin 1 → ℕ, (fun i ↦ (l i : ℝ)) ∈ B → m ≤ l 0) (s : ℂ) :
    igusaZetaRegion ℚ_[p] (prodRegion {(0 : Fin 1 → ℝ)} B)
        (thomSebastiani (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ u) * (MvPolynomial.X 0 ^ 2))
          (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ v) *
            (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[p]]))) s =
      ((4 / 5 : ℂ) * ((localSpaceHaar ℚ_[p] (Fin 1) (valuationRegion ℚ_[p] B)).toReal : ℂ)) *
        ((5 : ℂ) ^ (-s)) ^ u := by
  subst hp
  let F := thomSebastiani (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ u) *
    (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])) (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ v) *
    (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]]))
  have h5abs : TauCeti.normalizedAbsoluteValue ℚ_[5] ((5 : 𝒪[ℚ_[5]]) : ℚ_[5]) = (5 : ℚ≥0)⁻¹ := by
    simpa using abs_five_int 5
  have hconst : ∀ z ∈ valuationRegion ℚ_[5] (prodRegion {(0 : Fin 1 → ℝ)} B),
      (TauCeti.normalizedAbsoluteValue ℚ_[5] (evalInt F z) : ℝ) = (5 : ℝ)⁻¹ ^ u := by
    intro z hz
    rcases (mem_valuationRegion_iff ℚ_[5]).mp hz with ⟨m, hm, hzm⟩
    obtain ⟨hk, hl⟩ := mem_prodRegion_iff.mp hm
    have hk0 : m (Sum.inl 0) = 0 := by simpa using congr_fun hk 0
    have hlm := hB (m ∘ Sum.inr) hl
    have hxsph : z (Sum.inl 0) ∈ TauCeti.valuationSphere ℚ_[5] (0 : ℤ) := by
      have h := hzm (Sum.inl 0); rwa [hk0] at h
    have hysph : z (Sum.inr 0) ∈ TauCeti.valuationSphere ℚ_[5] (m (Sum.inr 0) : ℤ) :=
      hzm (Sum.inr 0)
    have hx_abs : TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inl 0)) = 1 := by
      simpa using abs_on_sphere_padic 5 hxsph
    have hy_abs : TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inr 0)) =
        (5 : ℚ≥0)⁻¹ ^ m (Sum.inr 0) :=
      abs_on_sphere_padic 5 hysph
    have hdom : TauCeti.normalizedAbsoluteValue ℚ_[5] (((5 : 𝒪[ℚ_[5]]) : ℚ_[5]) ^ v *
        z (Sum.inr 0) ^ 3) < TauCeti.normalizedAbsoluteValue ℚ_[5]
          (((5 : 𝒪[ℚ_[5]]) : ℚ_[5]) ^ u * z (Sum.inl 0) ^ 2) := by
      rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, h5abs, hx_abs, hy_abs,
        one_pow, mul_one, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        (by dsimp [Function.comp_def] at hlm; omega)
    have he := ezZ_evalInt 5 u v z; simp only [Nat.cast_ofNat] at he
    rw [show F = _ from rfl, he, abs_add_eq_left_of_lt hdom, map_mul, map_pow, map_pow, h5abs,
      hx_abs]; norm_num
  have hS0 : ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = {fun _ : Fin 1 ↦ ((0 : ℕ) : ℝ)} := by
    ext x; simp [Pi.zero_def]
  simpa only [Nat.cast_ofNat] using (igusaZetaRegion_const_on_prodRegion {(0 : Fin 1 → ℝ)} B F
    ((5 : ℝ)⁻¹ ^ u) hconst s).trans (by
      rw [hS0, measure_sphere_five_toReal 5 rfl 0, pow_zero, mul_one, cpow_inv_five_pow]; norm_num)

private lemma ezZ_sphere0_right (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp : p = 5) {u v m : ℕ} (hvu : v < u + 2 * m) (A : Set (Fin 1 → ℝ))
    (hA : ∀ k : Fin 1 → ℕ, (fun i ↦ (k i : ℝ)) ∈ A → m ≤ k 0) (s : ℂ) :
    igusaZetaRegion ℚ_[p] (prodRegion A {(0 : Fin 1 → ℝ)})
        (thomSebastiani (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ u) * (MvPolynomial.X 0 ^ 2))
          (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ v) *
            (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[p]]))) s =
      (((localSpaceHaar ℚ_[p] (Fin 1) (valuationRegion ℚ_[p] A)).toReal : ℂ) * (4 / 5 : ℂ)) *
        ((5 : ℂ) ^ (-s)) ^ v := by
  subst hp
  let F := thomSebastiani (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ u) *
    (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])) (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ v) *
    (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]]))
  have h5abs : TauCeti.normalizedAbsoluteValue ℚ_[5] ((5 : 𝒪[ℚ_[5]]) : ℚ_[5]) = (5 : ℚ≥0)⁻¹ := by
    simpa using abs_five_int 5
  have hconst : ∀ z ∈ valuationRegion ℚ_[5] (prodRegion A {(0 : Fin 1 → ℝ)}),
      (TauCeti.normalizedAbsoluteValue ℚ_[5] (evalInt F z) : ℝ) = (5 : ℝ)⁻¹ ^ v := by
    intro z hz
    rcases (mem_valuationRegion_iff ℚ_[5]).mp hz with ⟨m', hm', hzm⟩
    obtain ⟨hk, hl⟩ := mem_prodRegion_iff.mp hm'
    have hl0 : m' (Sum.inr 0) = 0 := by simpa using congr_fun hl 0
    have hkm := hA (m' ∘ Sum.inl) hk
    have hxsph : z (Sum.inl 0) ∈ TauCeti.valuationSphere ℚ_[5] (m' (Sum.inl 0) : ℤ) :=
      hzm (Sum.inl 0)
    have hysph : z (Sum.inr 0) ∈ TauCeti.valuationSphere ℚ_[5] (0 : ℤ) := by
      have h := hzm (Sum.inr 0); rwa [hl0] at h
    have hx_abs : TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inl 0)) =
        (5 : ℚ≥0)⁻¹ ^ m' (Sum.inl 0) :=
      abs_on_sphere_padic 5 hxsph
    have hy_abs : TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inr 0)) = 1 := by
      simpa using abs_on_sphere_padic 5 hysph
    have hdom : TauCeti.normalizedAbsoluteValue ℚ_[5] (((5 : 𝒪[ℚ_[5]]) : ℚ_[5]) ^ u *
        z (Sum.inl 0) ^ 2) < TauCeti.normalizedAbsoluteValue ℚ_[5]
          (((5 : 𝒪[ℚ_[5]]) : ℚ_[5]) ^ v * z (Sum.inr 0) ^ 3) := by
      rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, h5abs, hx_abs, hy_abs,
        one_pow, mul_one, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        (by dsimp [Function.comp_def] at hkm; omega)
    have he := ezZ_evalInt 5 u v z; simp only [Nat.cast_ofNat] at he
    rw [show F = _ from rfl, he, abs_add_eq_right_of_lt hdom, map_mul, map_pow, map_pow, h5abs,
      hy_abs]; norm_num
  have hS0 : ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = {fun _ : Fin 1 ↦ ((0 : ℕ) : ℝ)} := by
    ext x; simp [Pi.zero_def]
  simpa only [Nat.cast_ofNat] using (igusaZetaRegion_const_on_prodRegion A {(0 : Fin 1 → ℝ)} F
    ((5 : ℝ)⁻¹ ^ v) hconst s).trans (by
      rw [hS0, measure_sphere_five_toReal 5 rfl 0, pow_zero, mul_one, cpow_inv_five_pow]; norm_num)

private lemma ezZ_translate_prod (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp : p = 5) (c₁ c₂ : Fin 1 → ℕ) (u v : ℕ) {s : ℂ} (hs : 0 < s.re) :
    let a₀ : Fin 1 → ℕ := fun _ ↦ 1
    let T : (Fin 1 → ℕ) → Set (Fin 1 → ℝ) := fun c ↦
      (fun y ↦ (fun i : Fin 1 ↦ (c i : ℝ)) + y) '' natCone ![a₀]
    igusaZetaRegion ℚ_[p] (prodRegion (T c₁) (T c₂))
        (thomSebastiani (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ u) * (MvPolynomial.X 0 ^ 2))
          (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ v) *
            (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[p]]))) s =
      (5 : ℂ) ^ (-((c₁ 0 + c₂ 0 : ℕ) : ℂ)) * ezZ p (u + 2 * c₁ 0) (v + 3 * c₂ 0) s := by
  subst hp; let a₀ : Fin 1 → ℕ := fun _ ↦ 1
  have hA : natCone ![a₀] ⊆ nonnegOrthant (Fin 1) := by
    rw [show a₀ = fun _ : Fin 1 ↦ 1 from rfl, natCone_fin1_eq]; exact Set.inter_subset_left
  have h5irr : Irreducible (5 : 𝒪[ℚ_[5]]) := by
    simpa only [Nat.cast_ofNat] using TauCeti.Padic.irreducible_natCast_self 5
  have htrans := igusaZetaRegion_prodRegion_translate_nat (K := ℚ_[5]) h5irr c₁ c₂ hA hA
    (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ u) * (MvPolynomial.X 0 ^ 2))
    (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ v) * (MvPolynomial.X 0 ^ 3)) hs
  simp only [Nat.cast_ofNat] at htrans ⊢
  rw [htrans, Padic.natCard_residueField 5,
    show vecWeight c₁ + vecWeight c₂ = c₁ 0 + c₂ 0 by simp [vecWeight_def],
    monomialScale_ez (5 : 𝒪[ℚ_[5]]) c₁ u 2, monomialScale_ez (5 : 𝒪[ℚ_[5]]) c₂ v 3]; rfl

private lemma ezZ_split (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp : p = 5) {u v : ℕ} {s : ℂ} (hs : 0 < s.re) :
    (u < v → ezZ p u v s = (4 / 5 : ℂ) * ((5 : ℂ) ^ (-s)) ^ u + (1 / 5 : ℂ) * ezZ p (u + 2) v s)
      ∧ (v < u → ezZ p u v s = (4 / 5 : ℂ) * ((5 : ℂ) ^ (-s)) ^ v +
        (1 / 5 : ℂ) * ezZ p u (v + 3) s) := by
  subst hp; let a₀ : Fin 1 → ℕ := fun _ ↦ 1
  let F := thomSebastiani (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ u) *
    (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])) (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ v) *
    (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]]))
  have himg0 : ((fun y : Fin 1 → ℝ ↦ (fun i : Fin 1 ↦ ((0 : Fin 1 → ℕ) i : ℝ)) + y) ''
      natCone ![a₀]) = natCone ![a₀] := by
    rw [show (fun y : Fin 1 → ℝ ↦ (fun i : Fin 1 ↦ ((0 : Fin 1 → ℕ) i : ℝ)) + y) = id from
      funext fun y ↦ funext fun i ↦ by simp, Set.image_id]
  have himg1 : (fun y ↦ (fun _ : Fin 1 ↦ (1 : ℝ)) + y) =
      fun y ↦ (fun i : Fin 1 ↦ (a₀ i : ℝ)) + y := by ext y i; simp [a₀]
  have hmA : ((localSpaceHaar ℚ_[5] (Fin 1) (valuationRegion ℚ_[5] (natCone ![a₀]))).toReal : ℂ) =
      1 := by simpa [a₀] using congr_arg (fun r : ℝ≥0∞ ↦ (r.toReal : ℂ)) (measure_natCone_fin1 5)
  refine ⟨fun huv ↦ ?_, fun hvu ↦ ?_⟩
  · have hpart : prodRegion (natCone ![a₀]) (natCone ![a₀]) = prodRegion {(0 : Fin 1 → ℝ)}
        (natCone ![a₀]) ∪ prodRegion ((fun y ↦ (fun _ : Fin 1 ↦ (1 : ℝ)) + y) '' natCone ![a₀])
          (natCone ![a₀]) := by
      conv_lhs => arg 1; rw [show a₀ = fun _ : Fin 1 ↦ 1 from rfl, natCone_fin1_split]
      exact prodRegion_union_left _ _ _
    have h1 := ezZ_sphere0_left 5 rfl (m := 0) (by omega : u < v + 3 * 0) (natCone ![a₀])
      (fun _ _ ↦ Nat.zero_le _) s
    have h2 := ezZ_translate_prod 5 rfl a₀ 0 u v hs; dsimp only at h2; rw [himg0] at h2
    simp only [Nat.cast_ofNat, a₀, Pi.zero_apply, add_zero, mul_one, mul_zero] at h1 h2
    rw [ezZ]; simp only [Nat.cast_ofNat]; rw [show (fun _ : Fin 1 ↦ (1 : ℕ)) = a₀ from rfl, hpart,
      igusaZetaRegion_union_disjoint (prodRegion_disjoint_left disjoint_zero_translate_natCone_fin1
        _) F hs, show F = _ from rfl, h1, hmA, mul_one, himg1, h2, Nat.cast_one,
      Complex.cpow_neg_one]; norm_num
  · have hpart : prodRegion (natCone ![a₀]) (natCone ![a₀]) = prodRegion (natCone ![a₀])
        {(0 : Fin 1 → ℝ)} ∪ prodRegion (natCone ![a₀])
          ((fun y ↦ (fun _ : Fin 1 ↦ (1 : ℝ)) + y) '' natCone ![a₀]) := by
      conv_lhs => arg 2; rw [show a₀ = fun _ : Fin 1 ↦ 1 from rfl, natCone_fin1_split]
      exact prodRegion_union_right _ _ _
    have h1 := ezZ_sphere0_right 5 rfl (m := 0) (by omega : v < u + 2 * 0) (natCone ![a₀])
      (fun _ _ ↦ Nat.zero_le _) s
    have h2 := ezZ_translate_prod 5 rfl 0 a₀ u v hs; dsimp only at h2; rw [himg0] at h2
    simp only [Nat.cast_ofNat, a₀, Pi.zero_apply, zero_add, add_zero, mul_zero, mul_one] at h1 h2
    rw [ezZ]; simp only [Nat.cast_ofNat]; rw [show (fun _ : Fin 1 ↦ (1 : ℕ)) = a₀ from rfl, hpart,
      igusaZetaRegion_union_disjoint (prodRegion_disjoint_right _
        disjoint_zero_translate_natCone_fin1) F hs, show F = _ from rfl, h1, hmA, one_mul, himg1,
      h2, Nat.cast_one, Complex.cpow_neg_one]; norm_num

private lemma zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod5_pair_card_ne :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
      (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ^ 2 + p.2 ^ 3 ≠ 0)).card = 12 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  change (∑ x : Fin 5, ∑ y : Fin 5,
    if (x : ZMod 5) ≠ 0 ∧ (y : ZMod 5) ≠ 0 ∧ (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 3 ≠ 0
      then 1 else 0) = 12
  simp only [Fin.sum_univ_five]; decide

private lemma zmod5_pair_card_eq :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
      (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ^ 2 + p.2 ^ 3 = 0)).card = 4 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  change (∑ x : Fin 5, ∑ y : Fin 5,
    if (x : ZMod 5) ≠ 0 ∧ (y : ZMod 5) ≠ 0 ∧ (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 3 = 0
      then 1 else 0) = 4
  simp only [Fin.sum_univ_five]; decide

private lemma ez_I0_eval (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp : p = 5) {s : ℂ} (hs : 0 < s.re) :
    let f : MvPolynomial (Fin 1) 𝒪[ℚ_[p]] := MvPolynomial.X 0 ^ 2
    let g : MvPolynomial (Fin 1) 𝒪[ℚ_[p]] := MvPolynomial.X 0 ^ 3
    let Dbar : Set (Fin 1 ⊕ Fin 1 → 𝓀[ℚ_[p]]) := {Pbar | ∀ i, Pbar i ≠ 0}
    (1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-s)) *
        igusaZetaSet ℚ_[p] (preimageResidue ℚ_[p] Dbar) (thomSebastiani f g) s =
      (12 / 25 : ℂ) + (4 / 125 : ℂ) * (5 : ℂ) ^ (-s) := by
  subst hp; dsimp only
  let f : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
  let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3
  let Dbar : Set (Fin 1 ⊕ Fin 1 → 𝓀[ℚ_[5]]) := {Pbar | ∀ i, Pbar i ≠ 0}
  obtain ⟨R, hR⟩ := exists_isResidueLift ℚ_[5]
  have h5irr : Irreducible (5 : 𝒪[ℚ_[5]]) := by
    simpa only [Nat.cast_ofNat] using TauCeti.Padic.irreducible_natCast_self 5
  let e : 𝓀[ℚ_[5]] ≃+* ZMod 5 :=
    (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv 5)).trans PadicInt.residueField
  let eProd : (Fin 1 ⊕ Fin 1 → 𝓀[ℚ_[5]]) ≃ ZMod 5 × ZMod 5 :=
    { toFun := fun P ↦ (e (P (Sum.inl 0)), e (P (Sum.inr 0)))
      invFun := fun p u ↦ match u with | Sum.inl _ => e.symm p.1 | Sum.inr _ => e.symm p.2
      left_inv := fun P ↦ funext fun u ↦ by rcases u with i | j <;> simp [Fin.eq_zero]
      right_inv := fun ⟨x, y⟩ ↦ by simp }
  have hfg_red : reducePoly (thomSebastiani f g) =
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inr 0) ^ 3 := by
    simp [reducePoly_def, thomSebastiani_def, f, g]
  have haeval_e : ∀ Pbar : Fin 1 ⊕ Fin 1 → 𝓀[ℚ_[5]],
      e (MvPolynomial.aeval Pbar (reducePoly (thomSebastiani f g))) =
        (eProd Pbar).1 ^ 2 + (eProd Pbar).2 ^ 3 := fun Pbar ↦ by rw [hfg_red]; simp [eProd]
  have hno_crit : ∀ Pbar ∈ Dbar, ¬ IsCriticalPoint (reducePoly (thomSebastiani f g)) Pbar := by
    intro Pbar hP hc; have hc0 := (isCriticalPoint_def _ _).mp hc (Sum.inl 0)
    rw [hfg_red, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide), mul_one, mul_zero,
      add_zero, map_mul, map_natCast, map_pow, MvPolynomial.aeval_X] at hc0
    have h0 := congr_arg e hc0; rw [map_mul, map_natCast, map_zero] at h0
    exact mul_ne_zero zmod5_two_ne_zero (fun h ↦ hP (Sum.inl 0) (e.map_eq_zero_iff.mp h))
      (by simpa using h0)
  have hsing_empty : singularLiftSet R (thomSebastiani f g) Dbar = ∅ := by
    ext P; simp only [mem_singularLiftSet_iff, isSingularPoint_def, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hP, _, hc⟩; exact hno_crit _ hP hc
  have hmem_D : ∀ Pbar : Fin 1 ⊕ Fin 1 → 𝓀[ℚ_[5]], Pbar ∈ Dbar ↔
      (eProd Pbar).1 ≠ 0 ∧ (eProd Pbar).2 ≠ 0 := fun Pbar ↦
    ⟨fun h ↦ ⟨fun h1 ↦ h (Sum.inl 0) (e.map_eq_zero_iff.mp h1),
        fun h2 ↦ h (Sum.inr 0) (e.map_eq_zero_iff.mp h2)⟩,
      fun ⟨h1, h2⟩ u ↦ by
        cases u with
        | inl i => rw [Fin.eq_zero i]; exact fun h0 ↦ h1 (by simp [eProd, h0])
        | inr j => rw [Fin.eq_zero j]; exact fun h0 ↦ h2 (by simp [eProd, h0])⟩
  have hcard : ∀ (Q : ZMod 5 → Prop) [DecidablePred Q], Set.ncard {Pbar ∈ Dbar |
      Q (e (MvPolynomial.aeval Pbar (reducePoly (thomSebastiani f g))))} =
      ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
        (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Q (p.1 ^ 2 + p.2 ^ 3))).card := fun Q _ ↦ by
    have himg : eProd '' {Pbar ∈ Dbar | Q (e (MvPolynomial.aeval Pbar
          (reducePoly (thomSebastiani f g))))} =
        ↑((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
          (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Q (p.1 ^ 2 + p.2 ^ 3))) := by
      ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨Pbar, ⟨hD, hQ⟩, heq⟩ ↦ ?_, fun ⟨hx, hy, hxy⟩ ↦ ?_⟩
      · have h12 := (hmem_D Pbar).mp hD; rw [heq] at h12
        exact ⟨h12.1, h12.2, by rwa [haeval_e, heq] at hQ⟩
      · exact ⟨eProd.symm (x, y), ⟨(hmem_D _).mpr (by rw [eProd.apply_symm_apply]; exact ⟨hx, hy⟩),
          by rw [haeval_e, eProd.apply_symm_apply]; exact hxy⟩, eProd.apply_symm_apply _⟩
    rw [← eProd.injective.injOn.ncard_image, himg, Set.ncard_coe_finset]
  have hnu_card : Set.ncard {Pbar ∈ Dbar | MvPolynomial.aeval Pbar
      (reducePoly (thomSebastiani f g)) ≠ 0} = 12 := by
    rw [show {Pbar ∈ Dbar | MvPolynomial.aeval Pbar (reducePoly (thomSebastiani f g)) ≠ 0} =
        {Pbar ∈ Dbar | e (MvPolynomial.aeval Pbar (reducePoly (thomSebastiani f g))) ≠ 0} by
      ext Pbar; simp [e.map_eq_zero_iff], hcard (· ≠ 0), zmod5_pair_card_ne]
  have hsm_card : Set.ncard {Pbar ∈ Dbar | IsSmoothPoint (reducePoly (thomSebastiani f g)) Pbar} =
      4 := by
    rw [show {Pbar ∈ Dbar | IsSmoothPoint (reducePoly (thomSebastiani f g)) Pbar} =
        {Pbar ∈ Dbar | e (MvPolynomial.aeval Pbar (reducePoly (thomSebastiani f g))) = 0} by
      ext Pbar; simp only [Set.mem_ofPred_eq, isSmoothPoint_def, e.map_eq_zero_iff]
      exact ⟨fun ⟨hD, hz, _⟩ ↦ ⟨hD, hz⟩, fun ⟨hD, hz⟩ ↦ ⟨hD, hz, hno_crit _ hD⟩⟩,
      hcard (· = 0), zmod5_pair_card_eq]
  have hden : 1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-s) ≠ 0 := by
    rw [← cpow_neg_one_sub_five, show (5 : ℂ) = ((Nat.card 𝓀[ℚ_[5]] : ℕ) : ℂ) by
      rw [Padic.natCard_residueField 5]; norm_num]
    exact one_sub_q_pow_neg_one_sub_ne_zero hs
  rw [igusa_stationary_phase h5irr hR Dbar (thomSebastiani f g) hs, nuCount_def, sigmaCount_def,
    hnu_card, hsm_card, Set.Finite.toFinset_eq_empty.mpr hsing_empty, Finset.sum_empty, add_zero,
    Padic.natCard_residueField 5, Fintype.card_sum, Fintype.card_fin]
  simp only [Nat.cast_ofNat]; rw [cpow_neg_one_sub_five]; push_cast
  have hinv : (1 - (5 : ℂ)⁻¹ * (5 : ℂ) ^ (-s))⁻¹ =
      (1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-s))⁻¹ := by norm_num
  have hden' : 5 - (5 : ℂ) ^ (-s) ≠ 0 := fun h ↦ hden <| by
    rw [show 1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-s) = (1 / 5 : ℂ) * (5 - (5 : ℂ) ^ (-s)) by ring, h,
      mul_zero]
  field_simp [hden, hden']; norm_num; ring

private lemma ez_zero_zero_eq (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp : p = 5) {s : ℂ} (hs : 0 < s.re) :
    (1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-s)) * ezZ p 2 2 s =
      ((8 / 25 : ℂ) * (1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-s)) +
          ((12 / 25 : ℂ) + (4 / 125 : ℂ) * (5 : ℂ) ^ (-s))) * ((5 : ℂ) ^ (-s)) ^ 2 +
        (1 / 25 : ℂ) * (1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-s)) * ((5 : ℂ) ^ (-s)) ^ 2 *
          ezZ p 2 3 s := by
  subst hp
  let a₀ : Fin 1 → ℕ := fun _ ↦ 1
  let F := thomSebastiani (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
    (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
  let S0 : Set (Fin 1 → ℝ) := {0}
  let S1 : Set (Fin 1 → ℝ) := (fun y ↦ (fun _ : Fin 1 ↦ (1 : ℝ)) + y) '' natCone ![a₀]
  have h5irr : Irreducible (5 : 𝒪[ℚ_[5]]) := by
    simpa only [Nat.cast_ofNat] using TauCeti.Padic.irreducible_natCast_self 5
  have hZ00_split : ezZ 5 0 0 s = igusaZetaRegion ℚ_[5] (prodRegion S0 S0) F s +
      igusaZetaRegion ℚ_[5] (prodRegion S0 S1) F s +
      igusaZetaRegion ℚ_[5] (prodRegion S1 S0) F s +
      igusaZetaRegion ℚ_[5] (prodRegion S1 S1) F s := by
    have hdisj := disjoint_zero_translate_natCone_fin1
    rw [ezZ]; simp only [pow_zero, MvPolynomial.C_1, one_mul]
    rw [show (fun _ : Fin 1 ↦ (1 : ℕ)) = a₀ from rfl, show prodRegion (natCone ![a₀])
        (natCone ![a₀]) = (prodRegion S0 S0 ∪ prodRegion S0 S1) ∪ (prodRegion S1 S0 ∪
          prodRegion S1 S1) by rw [show natCone ![a₀] = S0 ∪ S1 from natCone_fin1_split,
            prodRegion_union_left, prodRegion_union_right, prodRegion_union_right],
      igusaZetaRegion_union_disjoint (Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
        rcases hz1 with h | h <;> rcases hz2 with h' | h' <;> exact Set.disjoint_left.mp hdisj
          (mem_prodRegion_iff.mp h).1 (mem_prodRegion_iff.mp h').1) _ hs,
      igusaZetaRegion_union_disjoint (prodRegion_disjoint_right S0 hdisj) _ hs,
      igusaZetaRegion_union_disjoint (prodRegion_disjoint_right S1 hdisj) _ hs]; ring
  have hS00 : igusaZetaRegion ℚ_[5] (prodRegion S0 S0) F s = igusaZetaSet ℚ_[5] (preimageResidue
      ℚ_[5] {Pbar : Fin 1 ⊕ Fin 1 → 𝓀[ℚ_[5]] | ∀ i, Pbar i ≠ 0}) F s := by
    have h00 : prodRegion S0 S0 = {fun i : Fin 1 ⊕ Fin 1 ↦ ((0 : Fin 1 ⊕ Fin 1 → ℕ) i : ℝ)} := by
      ext z; simp only [mem_prodRegion_iff, Set.mem_singleton_iff, S0]
      exact ⟨fun ⟨h1, h2⟩ ↦ funext fun u ↦ by
          cases u with
          | inl i => exact (congr_fun h1 i).trans (by simp)
          | inr j => exact (congr_fun h2 j).trans (by simp),
        fun h ↦ ⟨funext fun i ↦ (congr_fun h (Sum.inl i)).trans (by simp),
          funext fun j ↦ (congr_fun h (Sum.inr j)).trans (by simp)⟩⟩
    rw [h00, igusaZetaRegion_singleton_nat h5irr 0 F s,
      show vecWeight (0 : Fin 1 ⊕ Fin 1 → ℕ) = 0 by simp [vecWeight_def],
      Nat.cast_zero, neg_zero, Complex.cpow_zero, one_mul, monomialScale_zero_vec]
  have hS1_eq : valuationRegion ℚ_[5] S1 = valuationRegion ℚ_[5] {b : Fin 1 → ℝ | 0 < b 0} := by
    ext x; simp only [mem_valuationRegion_iff, Set.mem_image, S1, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, ⟨y, hy, hy_eq⟩, hxk⟩ ↦ ?_, fun ⟨k, hk0, hxk⟩ ↦ ?_⟩
    · rw [natCone_fin1_eq] at hy; have h0 := congr_fun hy_eq 0; dsimp only [Pi.add_apply] at h0
      exact ⟨k, by linarith [mem_nonnegOrthant_iff.mp hy.1 0], hxk⟩
    · have hk1 : 1 ≤ k 0 := by exact_mod_cast hk0
      refine ⟨k, ⟨fun _ ↦ ((k 0 - 1 : ℕ) : ℝ), ?_, funext fun i ↦ ?_⟩, hxk⟩
      · rw [natCone_fin1_eq]; exact ⟨mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _,
          k 0 - 1, rfl⟩
      · rw [Fin.eq_zero i, Pi.add_apply, Nat.cast_sub hk1]; ring
  have hS1_m : ∀ k : Fin 1 → ℕ, (fun i ↦ (k i : ℝ)) ∈ S1 → 1 ≤ k 0 := by
    rintro k ⟨y, hy, hy_eq⟩; rw [natCone_fin1_eq] at hy
    have h0 := congr_fun hy_eq 0; dsimp only [Pi.add_apply] at h0
    exact_mod_cast (by linarith [mem_nonnegOrthant_iff.mp hy.1 0] : (1 : ℝ) ≤ k 0)
  have hS1_meas : ((localSpaceHaar ℚ_[5] (Fin 1) (valuationRegion ℚ_[5] S1)).toReal : ℂ) =
      1 / 5 := by rw [hS1_eq, measure_pos_five_toReal 5 rfl]; norm_num
  have hS01 : igusaZetaRegion ℚ_[5] (prodRegion S0 S1) F s = (4 / 25 : ℂ) := by
    have h := ezZ_sphere0_left 5 rfl (u := 0) (v := 0) (m := 1) (by omega) S1 hS1_m s
    simp only [pow_zero, MvPolynomial.C_1, one_mul, mul_one] at h
    rw [show F = _ from rfl, h, hS1_meas]; norm_num
  have hS10 : igusaZetaRegion ℚ_[5] (prodRegion S1 S0) F s = (4 / 25 : ℂ) := by
    have h := ezZ_sphere0_right 5 rfl (u := 0) (v := 0) (m := 1) (by omega) S1 hS1_m s
    simp only [pow_zero, MvPolynomial.C_1, one_mul, mul_one] at h
    rw [show F = _ from rfl, h, hS1_meas]; norm_num
  have hS11 : igusaZetaRegion ℚ_[5] (prodRegion S1 S1) F s = (1 / 25 : ℂ) * ezZ 5 2 3 s := by
    have h := ezZ_translate_prod 5 rfl a₀ a₀ 0 0 hs; dsimp only at h
    simp only [pow_zero, MvPolynomial.C_1, one_mul, zero_add, mul_one, a₀] at h
    rw [show (fun i : Fin 1 ↦ ((1 : ℕ) : ℝ)) = fun _ ↦ 1 by ext; simp] at h
    rw [show F = _ from rfl, h, show -(((1 + 1 : ℕ) : ℂ)) = -(2 : ℕ) by rfl, Complex.cpow_neg,
      Complex.cpow_natCast]; norm_num
  have h22 : ezZ 5 2 2 s = ((5 : ℂ) ^ (-s)) ^ 2 * ezZ 5 0 0 s := by
    simpa using ezZ_C_mul_pow 5 rfl 2 0 0 s
  have hI0 := ez_I0_eval 5 rfl hs; dsimp only at hI0
  rw [h22, hZ00_split, hS00, hS01, hS10, hS11]
  linear_combination ((5 : ℂ) ^ (-s)) ^ 2 * hI0

private noncomputable def ezN : ℚ[X] :=
  Polynomial.C (4 / 5) * Polynomial.X - Polynomial.C (4 / 125) * Polynomial.X ^ 3 +
    Polynomial.C (4 / 125) * Polynomial.X ^ 4 - Polynomial.C (4 / 3125) * Polynomial.X ^ 5 +
    Polynomial.C (4 / 3125) * Polynomial.X ^ 6 - Polynomial.C (4 / 15625) * Polynomial.X ^ 7

private lemma ez_Z21_poly_rel (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp : p = 5) {s : ℂ} (hs : 0 < s.re) :
    (1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-s)) * (1 - (1 / 3125 : ℂ) * ((5 : ℂ) ^ (-s)) ^ 6) *
        ezZ p 2 1 s = Polynomial.aeval ((5 : ℂ) ^ (-s)) ezN := by
  subst hp; let T : ℂ := (5 : ℂ) ^ (-s); let A : ℂ := 1 - (1 / 5 : ℂ) * T
  have h23 : ezZ 5 2 3 s = (4 / 5 : ℂ) * T ^ 2 + (1 / 5 : ℂ) * T ^ 2 * ezZ 5 2 1 s := by
    have h := (ezZ_split 5 rfl (u := 2) (v := 3) hs).1 (by norm_num)
    rw [ezZ_C_mul_pow 5 rfl 2 2 1 s] at h; simpa [T, mul_assoc] using h
  have h21 : ezZ 5 2 1 s = (4 / 5 : ℂ) * T + (1 / 5 : ℂ) * T * ezZ 5 1 3 s := by
    have h := (ezZ_split 5 rfl (u := 2) (v := 1) hs).2 (by norm_num)
    rw [show ezZ 5 2 4 s = T * ezZ 5 1 3 s by simpa using ezZ_C_mul_pow 5 rfl 1 1 3 s] at h
    simpa [T, mul_assoc] using h
  have h13 : ezZ 5 1 3 s = (4 / 5 : ℂ) * T + (1 / 5 : ℂ) * T * ezZ 5 2 2 s := by
    have h := (ezZ_split 5 rfl (u := 1) (v := 3) hs).1 (by norm_num)
    rw [show ezZ 5 3 3 s = T * ezZ 5 2 2 s by simpa using ezZ_C_mul_pow 5 rfl 1 2 2 s] at h
    simpa [T, mul_assoc] using h
  have hA22 : A * ezZ 5 2 2 s = ((8 / 25 : ℂ) * A + ((12 / 25 : ℂ) + (4 / 125 : ℂ) * T)) *
      T ^ 2 + (1 / 25 : ℂ) * A * T ^ 2 * ((4 / 5 : ℂ) * T ^ 2 + (1 / 5 : ℂ) * T ^ 2 *
        ezZ 5 2 1 s) := by
    have h := ez_zero_zero_eq 5 rfl hs; change A * ezZ 5 2 2 s = _ at h; rw [h, h23]
  have hA21 : A * ezZ 5 2 1 s = (4 / 5 : ℂ) * T * A + (1 / 5 : ℂ) * T * ((4 / 5 : ℂ) * T * A +
      (1 / 5 : ℂ) * T * (A * ezZ 5 2 2 s)) := by rw [h21, h13]; ring
  rw [hA22] at hA21
  have hdiff : A * (1 - (1 / 3125 : ℂ) * T ^ 6) * ezZ 5 2 1 s = (4 / 5 : ℂ) * T * A +
      (4 / 25 : ℂ) * T ^ 2 * A + (1 / 25 : ℂ) * T ^ 4 * ((8 / 25 : ℂ) * A + (12 / 25 : ℂ) +
        (4 / 125 : ℂ) * T) + (4 / 3125 : ℂ) * T ^ 6 * A := by linear_combination hA21
  rw [show (1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-s)) = A from rfl,
    show (1 - (1 / 3125 : ℂ) * ((5 : ℂ) ^ (-s)) ^ 6) = 1 - (1 / 3125 : ℂ) * T ^ 6 from rfl, hdiff]
  simp only [A, ezN, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, eq_ratCast]; norm_num; ring

/-- **Counterexample 2 (`ez_base_printed_false`)**: the literal printed formula of Lemma `ez-base`
(with `μ_{k+1}, ν_{k+1}`) is false at `k = 1` over `K = ℚ_[5]` for `f(x) = x^2`, `g(y) = y^3`,
`a₀ = (1)`, `b₀ = (1)`. -/
theorem ez_base_printed_false :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
    have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
    ¬ ∃ Q₁ : ℚ[X], ∀ s : ℂ, 0 < s.re →
      let π : 𝒪[ℚ_[5]] := 5
      let f : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
      let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3
      let τ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (2 : ℝ)}
      let γ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (3 : ℝ)}
      let a₀ : Fin 1 → ℕ := fun _ ↦ 1
      let b₀ : Fin 1 → ℕ := fun _ ↦ 1
      let c := supportMinNat f a₀
      let d := supportMinNat g b₀
      let Z : ℕ → ℕ → ℂ → ℂ := fun u v s ↦
        igusaZetaRegion ℚ_[5] (prodRegion (natCone ![a₀]) (natCone ![b₀]))
          (thomSebastiani (MvPolynomial.C (π ^ u) * facePoly f τ)
            (MvPolynomial.C (π ^ v) * facePoly g γ)) s
      Z (hosokawaSeq c d 1).1 (hosokawaSeq c d 1).2 s =
        Polynomial.aeval ((Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-s)) Q₁ /
            (1 - (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-1 - s)) +
          (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-(hosokawaMu c d (1 + 1) : ℂ) * s -
              (hosokawaNuNat c d (vecWeight a₀) (vecWeight b₀) (1 + 1) : ℂ)) *
            Z (hosokawaSeq c d (1 + 1)).1 (hosokawaSeq c d (1 + 1)).2 s := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
  have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
  refine fun ⟨Q₁, hQ₁⟩ ↦ ?_
  have hw := ez_base_witness_hypotheses
  have hmc : supportMinNat (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
      (fun _ ↦ 1) = 2 := hw.2.2.2.2.2.2.2.2.1
  have hmd : supportMinNat (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
      (fun _ ↦ 1) = 3 := hw.2.2.2.2.2.2.2.2.2
  have hseq2 : hosokawaSeq 2 3 (1 + 1) = (2, 1) := by
    rw [hosokawaSeq_succ le_rfl, hosokawaSeq_one, hosokawaStep_lt (by norm_num)]
  have hmu2 : hosokawaMu 2 3 (1 + 1) = 1 := by rw [hosokawaMu_def, hseq2]; norm_num
  have hnu2 : hosokawaNuNat 2 3 (vecWeight (fun _ : Fin 1 ↦ (1 : ℕ)))
      (vecWeight (fun _ : Fin 1 ↦ (1 : ℕ))) (1 + 1) = 1 := by
    rw [hosokawaNuNat_gt (by rw [hseq2]; norm_num : (hosokawaSeq 2 3 (1 + 1)).2 < _)]
    simp [vecWeight_def]
  let ezL : ℚ[X] := Polynomial.C (1 / 5) * Polynomial.X * (1 - Polynomial.X) * ezN
  let H : ℚ[X] := Polynomial.C (4 / 5) * Polynomial.X ^ 2 *
    (1 - Polynomial.C (1 / 5) * Polynomial.X) - Q₁
  let Pdiff : ℚ[X] := ezL - (1 - Polynomial.C (1 / 3125) * Polynomial.X ^ 6) * H
  have hPdiff_eval : ∀ n : ℕ, Polynomial.aeval ((5 : ℂ) ^ (-((n + 1 : ℕ) : ℂ))) Pdiff = 0 := by
    intro n; have hsc : (0 : ℝ) < (((n + 1 : ℕ) : ℂ)).re := by
      simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re]
      positivity
    have hQs := hQ₁ ((n + 1 : ℕ) : ℂ) hsc; dsimp only at hQs
    rw [hmc, hmd, hosokawaSeq_one, hseq2, hmu2, hnu2, facePoly_X0_pow_of_isFace hw.2.2.1,
      facePoly_X0_pow_of_isFace hw.2.2.2.1, Padic.natCard_residueField 5] at hQs
    simp only [Nat.cast_ofNat, Nat.cast_one] at hQs
    rw [show -(1 : ℂ) * ((n + 1 : ℕ) : ℂ) - (1 : ℂ) = -1 - ((n + 1 : ℕ) : ℂ) by ring,
      cpow_neg_one_sub_five] at hQs
    change ezZ 5 2 3 ((n + 1 : ℕ) : ℂ) = _ + _ * ezZ 5 2 1 ((n + 1 : ℕ) : ℂ) at hQs
    have h23 : ezZ 5 2 3 ((n + 1 : ℕ) : ℂ) = (4 / 5 : ℂ) * ((5 : ℂ) ^ (-((n + 1 : ℕ) : ℂ))) ^ 2 +
        (1 / 5 : ℂ) * ((5 : ℂ) ^ (-((n + 1 : ℕ) : ℂ))) ^ 2 *
          ezZ 5 2 1 ((n + 1 : ℕ) : ℂ) := by
      have h := (ezZ_split 5 rfl (u := 2) (v := 3) hsc).1 (by norm_num)
      rw [ezZ_C_mul_pow 5 rfl 2 2 1 ((n + 1 : ℕ) : ℂ)] at h; simpa [mul_assoc] using h
    have hden : 1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-((n + 1 : ℕ) : ℂ)) ≠ 0 := by
      rw [← cpow_neg_one_sub_five, show (5 : ℂ) = ((Nat.card 𝓀[ℚ_[5]] : ℕ) : ℂ) by
        rw [Padic.natCard_residueField 5]; norm_num]
      exact one_sub_q_pow_neg_one_sub_ne_zero hsc
    rw [h23] at hQs
    have hcleared := congr_arg (fun z ↦ (1 - (1 / 5 : ℂ) * (5 : ℂ) ^ (-((n + 1 : ℕ) : ℂ))) * z)
      hQs
    simp only [mul_add, mul_div_cancel₀ _ hden] at hcleared
    have hrel := ez_Z21_poly_rel 5 rfl (s := ((n + 1 : ℕ) : ℂ)) hsc
    simp only [Pdiff, ezL, H, map_sub, map_mul, map_one, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, eq_ratCast]
    push_cast at hrel hcleared ⊢
    linear_combination
      -(1 / 5 : ℂ) * (5 : ℂ) ^ (-((n : ℂ) + 1)) *
        (1 - (5 : ℂ) ^ (-((n : ℂ) + 1))) * hrel -
      (1 - (1 / 3125 : ℂ) * ((5 : ℂ) ^ (-((n : ℂ) + 1))) ^ 6) * hcleared
  have hPdiff_zero : Pdiff = 0 := by
    by_contra hne
    have hmap_ne : Pdiff.map (algebraMap ℚ ℂ) ≠ 0 := fun h0 ↦
      hne (Polynomial.map_injective (algebraMap ℚ ℂ) (RingHom.injective _) (by simpa using h0))
    have hinj : Function.Injective (fun n : ℕ ↦ (5 : ℂ) ^ (-((n + 1 : ℕ) : ℂ))) := by
      intro m n h
      have hr : (5 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) = (5 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) :=
        Complex.ofReal_injective <| by
          rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 5),
            Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 5)]; simpa using h
      have hre :=
        (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1)).mp hr
      push_cast at hre; exact Nat.cast_injective (by linarith : (m : ℝ) = n)
    refine Set.infinite_range_of_injective hinj
      ((Pdiff.map (algebraMap ℚ ℂ)).roots.toFinset.finite_toSet.subset ?_)
    rintro _ ⟨n, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne,
      Polynomial.IsRoot.def, Polynomial.eval_map]; exact hPdiff_eval n
  have hL_eq : ezL = (1 - Polynomial.C (1 / 3125) * Polynomial.X ^ 6) * H :=
    sub_eq_zero.mp hPdiff_zero
  have hezL_coeff : ∀ m : ℕ, ezL.coeff (m + 2) =
      (1 / 5 : ℚ) * (ezN.coeff (m + 1) - ezN.coeff m) := fun m ↦ by
    rw [show ezL = Polynomial.C (1 / 5) * (Polynomial.X ^ 1 * ezN - Polynomial.X ^ 2 * ezN) by
      dsimp only [ezL]; ring, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      show m + 2 = (m + 1) + 1 by ring, Polynomial.coeff_X_pow_mul,
      show (m + 1) + 1 = m + 2 by ring, Polynomial.coeff_X_pow_mul]
  have hL_eval : ezL.coeff 0 + 3125 * ezL.coeff 6 = -104 / 5 := by
    have h0 : ezL.coeff 0 = 0 := by
      rw [show ezL = Polynomial.X * (Polynomial.C (1 / 5) * (1 - Polynomial.X) * ezN) by
        dsimp only [ezL]; ring, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]; simp
    have h6 : ezL.coeff 6 = -104 / 15625 := by
      rw [hezL_coeff 4]; simp [ezN, Polynomial.coeff_X_pow]; norm_num
    rw [h0, h6]; norm_num
  have hL_coeff_gt : ∀ k, 9 < k → ezL.coeff k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [hezL_coeff m]
    have hN : ∀ j, 7 < j → ezN.coeff j = 0 := fun j hj ↦ by
      simp only [ezN, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X]; split_ifs <;> first | omega | norm_num
    rw [hN (m + 1) (by omega), hN m (by omega), sub_zero, mul_zero]
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hL_eq; rw [hL_eq] at hL_eval; simp at hL_eval; norm_num at hL_eval
  have hH6 : H.coeff 6 = 0 := by
    by_contra hne
    have h6le : 6 ≤ H.natDegree := by
      by_contra hlt; exact hne (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hlt))
    have hcoeff_top : ezL.coeff (H.natDegree + 6) =
        H.coeff (H.natDegree + 6) - (1 / 3125 : ℚ) * H.coeff H.natDegree := by
      rw [hL_eq, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul]
    rw [hL_coeff_gt (H.natDegree + 6) (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < H.natDegree + 6),
      zero_sub] at hcoeff_top
    have hlead : H.coeff H.natDegree = 0 := by linarith
    exact Polynomial.leadingCoeff_ne_zero.mpr hH_ne hlead
  have hc0 : ezL.coeff 0 = H.coeff 0 := by
    rw [hL_eq, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [Polynomial.coeff_X_pow]
  have hc6 : ezL.coeff 6 = H.coeff 6 - (1 / 3125 : ℚ) * H.coeff 0 := by
    rw [hL_eq, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
    simpa using congr_arg (fun a ↦ H.coeff 6 - (1 / 3125 : ℚ) * a)
      (Polynomial.coeff_X_pow_mul H 6 0)
  rw [hc0, hc6, hH6] at hL_eval; ring_nf at hL_eval; norm_num at hL_eval

end EzBaseCounterexample

/-! ### Counterexample 3: Printed Lemma `ez-induction` -/

section EzInductionCounterexample

private lemma natCone_fin2_basis :
    natCone ![ ![1, 0], ![0, 1] ] =
      nonnegOrthant (Fin 2) ∩ {x : Fin 2 → ℝ | ∃ k : Fin 2 → ℕ, x = fun r ↦ (k r : ℝ)} := by
  ext x; simp only [mem_natCone_iff, Set.mem_inter_iff, mem_nonnegOrthant_iff, Set.mem_ofPred_eq,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ hk ▸ Nat.cast_nonneg _, k, hk.trans (funext fun r ↦ by
      fin_cases r <;> simp)⟩,
    fun ⟨_, k, hk⟩ ↦ ⟨k, hk.trans (funext fun r ↦ by fin_cases r <;> simp)⟩⟩

private lemma natCone_fin1_basis_eq :
    natCone ( ![ ![1] ] : Fin 1 → Fin 1 → ℕ) = natCone ![fun _ : Fin 1 ↦ (1 : ℕ)] := by
  congr 1; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl

/-- Joint verification of all hypotheses of Lemma `ez-induction` on the `ℚ_[5]` witness
`f(x₀, x₁) = x₀^2`, `g(y₀) = y₀^3`, `a = (![1, 0], ![0, 1])`, `b = (![1])`. -/
theorem ez_induction_witness_hypotheses :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let f : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
    let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3
    let τ : Set (Fin 2 → ℝ) := {fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0}
    let γ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (3 : ℝ)}
    let a : Fin 2 → Fin 2 → ℕ := ![ ![1, 0], ![0, 1] ]
    let b : Fin 1 → Fin 1 → ℕ := ![ ![1] ]
    IsNewtonNonCritical ℚ_[5] f ∧ IsNewtonNonCritical ℚ_[5] g ∧
      IsFace f τ ∧ IsFace g γ ∧
      LinearIndependent ℝ (fun (i : Fin 2) r ↦ ((a i r : ℕ) : ℝ)) ∧
      LinearIndependent ℝ (fun (j : Fin 1) r ↦ ((b j r : ℕ) : ℝ)) ∧
      natCone a ⊆ closedFaceCone f τ ∧ natCone b ⊆ closedFaceCone g γ ∧
      0 < supportMinNat f (a 0) ∧ 0 < supportMinNat g (b 0) ∧
      supportMinNat f (a 1) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let f : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
  let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3
  let τ : Set (Fin 2 → ℝ) := {fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0}
  let a : Fin 2 → Fin 2 → ℕ := ![ ![1, 0], ![0, 1] ]
  let b : Fin 1 → Fin 1 → ℕ := ![ ![1] ]
  have hf_nc : IsNewtonNonCritical ℚ_[5] f := isNewtonNonCritical_X0_pow 5 2 (by norm_num)
  have hτ_face : IsFace f τ := by
    refine (isFace_def _ _).mpr (Or.inl ((isProperFace_iff_exists_firstMeetLocus
      (isNewtonNonCritical_ne_zero hf_nc)).mpr ⟨fun _ ↦ 1, mem_nonnegOrthant_iff.mpr fun _ ↦
      zero_le_one, fun h ↦ one_ne_zero (congr_fun h 0), ?_⟩))
    ext x; simp only [f, τ, Set.mem_singleton_iff, mem_firstMeetLocus_iff,
      newtonPolyhedron_X0_pow, supportMin_X0_pow (mem_nonnegOrthant_iff.mpr fun _ ↦ zero_le_one)]
    refine ⟨?_, fun ⟨⟨hx0, hxn⟩, hdot⟩ ↦ ?_⟩
    · rintro rfl; exact ⟨⟨le_rfl, fun i ↦ by fin_cases i <;> norm_num⟩, by simp [dotProduct]⟩
    · rw [dotProduct, Fin.sum_univ_two] at hdot; norm_num at hx0 hdot
      have hx1 : x 1 = 0 := by linarith [hxn 1]
      exact funext fun i ↦ by fin_cases i <;> simp [show x 0 = 2 by linarith, hx1]
  have hli_a : LinearIndependent ℝ (fun (i : Fin 2) r ↦ ((a i r : ℕ) : ℝ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_two, a,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1
    fin_cases i <;> assumption
  have hsub_a : natCone a ⊆ closedFaceCone f τ := fun x hx ↦ by
    rw [natCone_fin2_basis] at hx; refine mem_closedFaceCone_iff.mpr ⟨hx.1, ?_⟩
    rintro p rfl; refine mem_firstMeetLocus_iff.mpr ⟨by
        rw [newtonPolyhedron_X0_pow]; exact ⟨le_rfl, fun i ↦ by fin_cases i <;> norm_num⟩,
      by rw [supportMin_X0_pow hx.1]; simp [dotProduct, mul_comm]⟩
  have hbase := ez_base_witness_hypotheses
  have hb_eq : b = ![fun _ : Fin 1 ↦ 1] := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
  exact ⟨hf_nc, hbase.2.1, hτ_face, hbase.2.2.2.1, hli_a,
    by simpa [hb_eq] using hbase.2.2.2.2.2.1,
    hsub_a, natCone_fin1_basis_eq.symm ▸ hbase.2.2.2.2.2.2.2.1,
    by rw [supportMinNat_X0_pow]; simp,
    by rw [supportMinNat_X0_pow]; simp,
    by rw [supportMinNat_X0_pow]; simp⟩

private lemma ez_induction_Z2_eq_ezZ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (hp : p = 5) (u v : ℕ) {s : ℂ} (hs : 0 < s.re) :
    let f₂ : MvPolynomial (Fin 2) 𝒪[ℚ_[p]] := MvPolynomial.X 0 ^ 2
    let g₁ : MvPolynomial (Fin 1) 𝒪[ℚ_[p]] := MvPolynomial.X 0 ^ 3
    let a : Fin 2 → Fin 2 → ℕ := ![ ![1, 0], ![0, 1] ]
    let b : Fin 1 → Fin 1 → ℕ := ![ ![1] ]
    igusaZetaRegion ℚ_[p] (prodRegion (natCone a) (natCone b))
      (thomSebastiani (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ u) * f₂)
        (MvPolynomial.C ((p : 𝒪[ℚ_[p]]) ^ v) * g₁)) s = ezZ p u v s := by
  subst hp; dsimp only
  let f₂ : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
  let g₁ : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3
  let a : Fin 2 → Fin 2 → ℕ := ![ ![1, 0], ![0, 1] ]
  let b : Fin 1 → Fin 1 → ℕ := ![ ![1] ]
  let a₀ : Fin 1 → ℕ := fun _ ↦ 1
  let F₂ := thomSebastiani (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ u) * f₂)
    (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ v) * g₁)
  let F₁ := thomSebastiani (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ u) *
    (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]]))
    (MvPolynomial.C ((5 : 𝒪[ℚ_[5]]) ^ v) * g₁)
  let e : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 2 ⊕ Fin 1 :=
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl _) => Sum.inl 0 | Sum.inl (Sum.inr _) => Sum.inr 0
        | Sum.inr _ => Sum.inl 1
      invFun := fun y ↦ match y with
        | Sum.inl ⟨0, _⟩ => Sum.inl (Sum.inl 0) | Sum.inl ⟨1, _⟩ => Sum.inr 0
        | Sum.inr _ => Sum.inl (Sum.inr 0)
      left_inv := fun x ↦ by rcases x with (i | j) | k <;> simp [Fin.eq_zero]
      right_inv := fun y ↦ by
        cases y with
        | inl i => fin_cases i <;> rfl
        | inr j => rw [Fin.eq_zero j] }
  let ePi := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 1 ↦ ℚ_[5]) e
  let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ↦ ℚ_[5])
  let S₁ := valuationRegion ℚ_[5] (prodRegion (natCone ![a₀]) (natCone ![a₀]))
  let S₂ := valuationRegion ℚ_[5] (nonnegOrthant (Fin 1))
  have hmp : MeasurePreserving ePi (localSpaceHaar ℚ_[5] ((Fin 1 ⊕ Fin 1) ⊕ Fin 1))
      (localSpaceHaar ℚ_[5] (Fin 2 ⊕ Fin 1)) := by
    rw [localSpaceHaar_def, localSpaceHaar_def]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ TauCeti.localAddHaar ℚ_[5]) e
  have hreg_pre : ePi ⁻¹' valuationRegion ℚ_[5] (prodRegion (natCone a) (natCone b)) =
      eSum ⁻¹' (S₁ ×ˢ S₂) := by
    have hsum_pi : ∀ {α β : Type}, (Equiv.sumPiEquivProdPi (fun _ : α ⊕ β ↦ ℚ_[5])) ⁻¹'
          ((Set.univ.pi fun _ : α ↦ (𝒪[ℚ_[5]] : Set ℚ_[5]) \ {0}) ×ˢ
            (Set.univ.pi fun _ : β ↦ (𝒪[ℚ_[5]] : Set ℚ_[5]) \ {0})) =
          Set.univ.pi fun _ : α ⊕ β ↦ (𝒪[ℚ_[5]] : Set ℚ_[5]) \ {0} := fun {α β} ↦ by
      ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun ⟨hl, hr⟩ w ↦ by cases w with | inl i => exact hl i | inr j => exact hr j,
        fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩⟩
    have hV2 : valuationRegion ℚ_[5] (prodRegion (natCone a) (natCone b)) =
        Set.univ.pi fun _ : Fin 2 ⊕ Fin 1 ↦ (𝒪[ℚ_[5]] : Set ℚ_[5]) \ {0} := by
      have hfin2 : valuationRegion ℚ_[5]
          (nonnegOrthant (Fin 2) ∩ {x : Fin 2 → ℝ | ∃ k : Fin 2 → ℕ, x = fun r ↦ (k r : ℝ)}) =
          valuationRegion ℚ_[5] (nonnegOrthant (Fin 2)) := by
        ext x; simp only [mem_valuationRegion_iff, Set.mem_inter_iff, mem_nonnegOrthant_iff,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨k, hk, hx⟩ ↦ ⟨k, hk.1, hx⟩, fun ⟨k, hk, hx⟩ ↦ ⟨k, ⟨hk, k, rfl⟩, hx⟩⟩
      rw [valuationRegion_prodRegion, natCone_fin2_basis, natCone_fin1_basis_eq,
        valuationRegion_natCone_fin1, hfin2, valuationRegion_nonnegOrthant_eq,
        valuationRegion_nonnegOrthant_eq]; exact hsum_pi
    have hV1 : eSum ⁻¹' (S₁ ×ˢ S₂) =
        Set.univ.pi fun _ : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ↦ (𝒪[ℚ_[5]] : Set ℚ_[5]) \ {0} := by
      have hS1_eq : S₁ = Set.univ.pi fun _ : Fin 1 ⊕ Fin 1 ↦ (𝒪[ℚ_[5]] : Set ℚ_[5]) \ {0} := by
        dsimp only [S₁]; rw [valuationRegion_prodRegion, valuationRegion_natCone_fin1,
          valuationRegion_nonnegOrthant_eq]; exact hsum_pi
      dsimp only [S₂]; rw [hS1_eq, valuationRegion_nonnegOrthant_eq]; exact hsum_pi
    rw [hV2, hV1]; ext z; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      ePi, MeasurableEquiv.coe_piCongrLeft]
    exact ⟨fun h i ↦ by simpa [Equiv.piCongrLeft_apply_apply] using h (e i), fun h j ↦ by
      obtain ⟨i, rfl⟩ := e.surjective j; simpa [Equiv.piCongrLeft_apply_apply] using h i⟩
  have hint_prod : IntegrableOn (fun p : (Fin 1 ⊕ Fin 1 → ℚ_[5]) × (Fin 1 → ℚ_[5]) ↦
      igusaIntegrand ℚ_[5] F₂ s (ePi (Sum.elim p.1 p.2))) (S₁ ×ˢ S₂)
      ((localSpaceHaar ℚ_[5] (Fin 1 ⊕ Fin 1)).prod (localSpaceHaar ℚ_[5] (Fin 1))) := by
    have h1 := (hmp.integrableOn_comp_preimage ePi.measurableEmbedding
      (f := igusaIntegrand ℚ_[5] F₂ s)
      (s := valuationRegion ℚ_[5] (prodRegion (natCone a) (natCone b)))).mpr
      (integrableOn_igusaIntegrand_of_re_pos F₂ hs
        (valuationRegion_subset_integerBox (K := ℚ_[5]) (prodRegion (natCone a) (natCone b))))
    rw [hreg_pre] at h1
    have hcomp : (fun p : (Fin 1 ⊕ Fin 1 → ℚ_[5]) × (Fin 1 → ℚ_[5]) ↦
        igusaIntegrand ℚ_[5] F₂ s (ePi (Sum.elim p.1 p.2))) ∘ eSum =
        fun z ↦ igusaIntegrand ℚ_[5] F₂ s (ePi z) := by
      ext z; have hsub : Sum.elim (eSum z).1 (eSum z).2 = z := funext fun u ↦ by cases u <;> rfl
      rw [Function.comp_apply, hsub]
    exact ((measurePreserving_sumPiEquivProdPi_localSpaceHaar (K := ℚ_[5]) (Fin 1 ⊕ Fin 1)
      (Fin 1)).integrableOn_comp_preimage eSum.measurableEmbedding
      (f := fun p : (Fin 1 ⊕ Fin 1 → ℚ_[5]) × (Fin 1 → ℚ_[5]) ↦
        igusaIntegrand ℚ_[5] F₂ s (ePi (Sum.elim p.1 p.2))) (s := S₁ ×ˢ S₂)).mp
      (by rw [hcomp]; exact h1)
  have heval_eq : ∀ z : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℚ_[5],
      igusaIntegrand ℚ_[5] F₂ s (ePi z) = igusaIntegrand ℚ_[5] F₁ s (fun i ↦ z (Sum.inl i)) := by
    intro z; have hpt : evalInt F₂ (ePi z) = evalInt F₁ (fun i ↦ z (Sum.inl i)) := by
      have hL : ePi z (Sum.inl 0) = z (Sum.inl (Sum.inl 0)) :=
        Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ⊕ Fin 1 ↦ ℚ_[5]) e z (Sum.inl (Sum.inl 0))
      have hR : ePi z (Sum.inr 0) = z (Sum.inl (Sum.inr 0)) :=
        Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ⊕ Fin 1 ↦ ℚ_[5]) e z (Sum.inl (Sum.inr 0))
      have he2 : evalInt F₂ (ePi z) = ((5 : 𝒪[ℚ_[5]]) : ℚ_[5]) ^ u * (ePi z (Sum.inl 0)) ^ 2 +
          ((5 : 𝒪[ℚ_[5]]) : ℚ_[5]) ^ v * (ePi z (Sum.inr 0)) ^ 3 := by
        rw [show ePi z = Sum.elim (fun i ↦ ePi z (Sum.inl i)) (fun j ↦ ePi z (Sum.inr j)) from
          funext fun w ↦ by cases w <;> rfl, evalInt_thomSebastiani]
        simp [f₂, g₁, evalInt_def]; rfl
      have he1 := ezZ_evalInt 5 u v (fun i ↦ z (Sum.inl i)); simp only [Nat.cast_ofNat] at he1
      rw [he2, hL, hR]; exact he1.symm
    rw [igusaIntegrand_def, igusaIntegrand_def, hpt]
  rw [show igusaZetaRegion ℚ_[5] (prodRegion (natCone a) (natCone b))
      (thomSebastiani (MvPolynomial.C (((5 : ℕ) : 𝒪[ℚ_[5]]) ^ u) * f₂)
        (MvPolynomial.C (((5 : ℕ) : 𝒪[ℚ_[5]]) ^ v) * g₁)) s =
      igusaZetaSet ℚ_[5] (valuationRegion ℚ_[5] (prodRegion (natCone a) (natCone b))) F₂ s by
    simp [igusaZetaRegion_def, F₂], igusaZetaSet_def,
    ← hmp.setIntegral_preimage_emb ePi.measurableEmbedding (igusaIntegrand ℚ_[5] F₂ s)
      (valuationRegion ℚ_[5] (prodRegion (natCone a) (natCone b))),
    hreg_pre, setIntegral_sumPi_eq_prod S₁ S₂ (fun z ↦ igusaIntegrand ℚ_[5] F₂ s (ePi z))
      hint_prod]
  simp_rw [heval_eq, Sum.elim_inl, show ∀ x : Fin 1 ⊕ Fin 1 → ℚ_[5],
      ∫ _y in S₂, igusaIntegrand ℚ_[5] F₁ s x ∂(localSpaceHaar ℚ_[5] (Fin 1)) =
        igusaIntegrand ℚ_[5] F₁ s x from fun x ↦ by
    simp only [setIntegral_const, Measure.real, S₂, valuationRegion_nonnegOrthant_eq,
      localSpaceHaar_def, Measure.pi_pi, Fintype.prod_unique, localAddHaar_sdiff_zero,
      TauCeti.localAddHaar_integer, ENNReal.toReal_one, one_smul]]
  dsimp only [ezZ, F₁, g₁, a₀, S₁]
  rw [← igusaZetaSet_def, ← igusaZetaRegion_def]; simp only [Nat.cast_ofNat]

/-- **Counterexample 3 (`ez_induction_printed_false`)**: the literal printed formula of Lemma
`ez-induction` (with `μ_{k+1}, ν_{k+1}`) is false at `k = 1` over `K = ℚ_[5]` for
`f(x₀, x₁) = x₀^2`, `g(y₀) = y₀^3`, `a = (![1, 0], ![0, 1])`, `b = (![1])`. -/
theorem ez_induction_printed_false :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
    have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
    ¬ ∃ Q₁ : ℚ[X], ∀ s : ℂ, 0 < s.re →
      let π : 𝒪[ℚ_[5]] := 5
      let f : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
      let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3
      let τ : Set (Fin 2 → ℝ) := {fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0}
      let γ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (3 : ℝ)}
      let a : Fin 2 → Fin 2 → ℕ := ![ ![1, 0], ![0, 1] ]
      let b : Fin 1 → Fin 1 → ℕ := ![ ![1] ]
      let c := supportMinNat f (a 0)
      let d := supportMinNat g (b 0)
      let Z₂ : ℕ → ℕ → ℂ → ℂ := fun u v s ↦
        igusaZetaRegion ℚ_[5] (prodRegion (natCone a) (natCone b))
          (thomSebastiani (MvPolynomial.C (π ^ u) * facePoly f τ)
            (MvPolynomial.C (π ^ v) * facePoly g γ)) s
      Z₂ (hosokawaSeq c d 1).1 (hosokawaSeq c d 1).2 s =
        Polynomial.aeval ((Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-s)) Q₁ /
            ((1 - (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-1 - s)) *
              ∏ p : Fin 2 × Fin 1,
                if p = (0, 0) then (1 : ℂ) else poleFactor ℚ_[5] f g (a p.1) (b p.2) s) +
          (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-(hosokawaMu c d (1 + 1) : ℂ) * s -
              (hosokawaNuNat c d (vecWeight (a 0)) (vecWeight (b 0)) (1 + 1) : ℂ)) *
            Z₂ (hosokawaSeq c d (1 + 1)).1 (hosokawaSeq c d (1 + 1)).2 s := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
  have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
  refine fun ⟨Q₁, hQ₁⟩ ↦ ez_base_printed_false ⟨Q₁, fun s hs ↦ ?_⟩
  have hw := ez_induction_witness_hypotheses; have hbw := ez_base_witness_hypotheses
  have hQs := hQ₁ s hs; dsimp only at hQs ⊢
  have hf_face2 : facePoly (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) 𝒪[ℚ_[5]])
      {fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0} = MvPolynomial.X 0 ^ 2 :=
    facePoly_X0_pow_of_isFace hw.2.2.1
  have hf_face1 : facePoly (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
      {fun _ : Fin 1 ↦ (2 : ℝ)} = MvPolynomial.X 0 ^ 2 := facePoly_X0_pow_of_isFace hbw.2.2.1
  have hg_face1 : facePoly (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
      {fun _ : Fin 1 ↦ (3 : ℝ)} = MvPolynomial.X 0 ^ 3 := facePoly_X0_pow_of_isFace hbw.2.2.2.1
  have hmc2 : supportMinNat (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) 𝒪[ℚ_[5]])
      ((![ ![1, 0], ![0, 1] ] : Fin 2 → Fin 2 → ℕ) 0) = 2 := by rw [supportMinNat_X0_pow]; simp
  have hmd1 : supportMinNat (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
      ((![ ![1] ] : Fin 1 → Fin 1 → ℕ) 0) = 3 := by rw [supportMinNat_X0_pow]; simp
  have hprod : (∏ p : Fin 2 × Fin 1, if p = (0, 0) then (1 : ℂ) else
      poleFactor ℚ_[5] (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) 𝒪[ℚ_[5]])
        (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
        ((![ ![1, 0], ![0, 1] ] : Fin 2 → Fin 2 → ℕ) p.1)
        ((![ ![1] ] : Fin 1 → Fin 1 → ℕ) p.2) s) = 1 := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Prod.mk.injEq, Fin.isValue, ↓reduceIte, one_mul, Fin.ext_iff, Fin.val_one,
      Fin.val_zero, Nat.one_ne_zero, false_and]
    exact poleFactor_eq_one_of_zero ℚ_[5]
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) 𝒪[ℚ_[5]])
      (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) 𝒪[ℚ_[5]])
      (![ ![1, 0], ![0, 1] ] 1) (![ ![1] ] 0) s (Or.inl hw.2.2.2.2.2.2.2.2.2.2)
  have hZ1 := ez_induction_Z2_eq_ezZ 5 rfl (hosokawaSeq 2 3 1).1 (hosokawaSeq 2 3 1).2 hs
  have hZ2 := ez_induction_Z2_eq_ezZ 5 rfl (hosokawaSeq 2 3 (1 + 1)).1
    (hosokawaSeq 2 3 (1 + 1)).2 hs
  simp only [Nat.cast_ofNat] at hZ1 hZ2
  rw [hf_face2, hg_face1, hmc2, hmd1, hprod, mul_one,
    show vecWeight ((![ ![1, 0], ![0, 1] ] : Fin 2 → Fin 2 → ℕ) 0) =
      vecWeight (fun _ : Fin 1 ↦ (1 : ℕ)) by simp [vecWeight_def],
    show vecWeight ((![ ![1] ] : Fin 1 → Fin 1 → ℕ) 0) =
      vecWeight (fun _ : Fin 1 ↦ (1 : ℕ)) by simp [vecWeight_def], hZ1, hZ2] at hQs
  simp only [ezZ, Nat.cast_ofNat] at hQs
  rw [hf_face1, hg_face1, hbw.2.2.2.2.2.2.2.2.1, hbw.2.2.2.2.2.2.2.2.2]; exact hQs

end EzInductionCounterexample

end Papers.arxiv_2412_08354
