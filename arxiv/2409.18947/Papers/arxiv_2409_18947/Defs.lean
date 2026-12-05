module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.SkewPBWDimension
public import PaperLib.RingTheory.Noncommutative.DifferentialSmoothness
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Shared Algebraic Infrastructure for Skew PBW Extensions over `k[t]` and `k[t₁, t₂]`

This module provides shared building blocks on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers for formalizing Andrés Rubiano and Armando Reyes, *Smooth geometry of skew PBW extensions
over commutative polynomial rings I* (`arXiv:2409.18947v1`):

- Transport of `DifferentialCalculus.IsDifferentiallySmooth` across `k`-algebra equivalences.
- Affine endomorphisms and automorphisms of `Polynomial k` (`polyAffineEndo`, `polyAffineEquiv`)
  and diagonal affine endomorphisms and automorphisms of `MvPolynomial (Fin 2) k`.
- Division-free divided-difference `σ`-derivations `polyDividedDiff` on `Polynomial k` over any
  commutative ring `k` (specializing to `f ↦ Polynomial.derivative f * p` when `(a, b) = (1, 0)`).
- Inductive step `oreExtension_isSkewPBWExtension_step` extending `SkewPBW.IsSkewPBWExtension`
  along a compatible `TauCeti.OreExtension`.
- Characteristic predicates `IsSingleVarSkewPBW`, `IsTwoVarSkewPBWGeneral`, and `IsTwoVarSkewPBW`
  directly over `SkewPBW.IsSkewPBWExtension`, together with finite-type and Gelfand–Kirillov
  dimension consequences (`n + 1` and `n + 2`).

## Main declarations

- `Papers.arxiv_2409_18947.isDifferentiallySmooth_of_algEquiv`
- `Papers.arxiv_2409_18947.polyAffineEndo`, `Papers.arxiv_2409_18947.polyAffineEquiv`
- `Papers.arxiv_2409_18947.mv2DiagAffineEndo`, `Papers.arxiv_2409_18947.mv2DiagAffineEquiv`
- `Papers.arxiv_2409_18947.polySkewStep`, `Papers.arxiv_2409_18947.polyDividedDiffCoeff`,
  `Papers.arxiv_2409_18947.polyDividedDiff`
- `Papers.arxiv_2409_18947.oreExtension_isSkewPBWExtension_step`
- `Papers.arxiv_2409_18947.IsSingleVarSkewPBW`,
  `Papers.arxiv_2409_18947.IsTwoVarSkewPBWGeneral`,
  `Papers.arxiv_2409_18947.IsTwoVarSkewPBW`

## Source correspondence

- `arXiv:2409.18947v1` (`main.tex`):
  - Example 2.11(ii) (`\label{deltap}`, `L493-497`), Section 3 (`L552-556`, `L968-977`,
    `L1284-1293`), and Section 4 (`L1500-1522`, `L1593-1600`, `L2041-2047`, `L2354-2359`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus SkewPBW TauCeti

section SmoothnessEquiv

universe u v

/-- Transfer of `DifferentialCalculus.IsDifferentiallySmooth` across a `k`-algebra isomorphism
`e : A ≃ₐ[k] B`. -/
theorem isDifferentiallySmooth_of_algEquiv {k : Type u} {A B : Type v} [Field k] [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] (e : A ≃ₐ[k] B)
    (hA : IsDifferentiallySmooth k A) : IsDifferentiallySmooth k B := by
  rw [isDifferentiallySmooth_iff] at hA ⊢
  rcases hA with ⟨hft, n, hgk, Ω, _instR, _instA, ι, 𝒜, _instG, d, hc, hdim, hconn, hint⟩
  have hft' : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  have hgk' : Algebra.gkDim k B = (n : EReal) := (Algebra.gkDim_congr e).symm.trans hgk
  let ι' : B →ₐ[k] Ω := ι.comp e.symm.toAlgHom
  have hc' : IsDifferentialCalculus ι' 𝒜 d :=
    { toIsDGAlgebra := hc.toIsDGAlgebra
      neg_eq_bot := hc.neg_eq_bot
      ι_injective := hc.ι_injective.comp e.symm.injective
      range_ι_eq_degZero := by
        have hr : Set.range (ι.comp e.symm.toAlgHom) = Set.range ι := by
          ext x
          exact ⟨fun ⟨b, hb⟩ ↦ ⟨e.symm b, hb⟩, fun ⟨a, ha⟩ ↦ ⟨e a, by simp [ha]⟩⟩
        rw [AlgHom.coe_comp] at hr ⊢
        simpa [ι', hr] using hc.range_ι_eq_degZero
      dense := fun m ↦ by
        rw [hc.dense m, densitySubmodule_def, densitySubmodule_def]
        congr 1
        ext z
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨a, b, rfl⟩
          exact ⟨e a, fun i ↦ e (b i), by simp [ι']⟩
        · rintro ⟨b', c, rfl⟩
          exact ⟨e.symm b', fun i ↦ e.symm (c i), rfl⟩ }
  have hconn' : IsConnected ι' d := by
    rw [isConnected_def] at hconn ⊢
    intro b
    have hb := hconn (e.symm b)
    constructor
    · intro hdb
      obtain ⟨r, hr⟩ := hb.mp (by simpa [ι'] using hdb)
      refine ⟨r, ?_⟩
      simpa using congrArg e hr
    · rintro ⟨r, rfl⟩
      have h0 : d (ι (algebraMap k A r)) = 0 := (hconn (algebraMap k A r)).mpr ⟨r, rfl⟩
      change d (ι (e.symm (algebraMap k B r))) = 0
      rw [e.symm.commutes, h0]
  have hint' : IsIntegrable hc' n := by
    have htfae : IsIntegrable hc n ↔ _ := (isIntegrable_tfae hc hdim).out 1 4
    rcases htfae.mp hint with ⟨ω, hω, hbij⟩
    let hω' : IsVolumeForm ι' 𝒜 n ω :=
      { mem := hω.mem
        right_free := fun η hη ↦ by
          obtain ⟨a, ha, ha_uniq⟩ := hω.right_free η hη
          refine ⟨e a, by simpa [ι'] using ha, fun b hb ↦ ?_⟩
          have heq := ha_uniq (e.symm b) (by simpa [ι'] using hb)
          simpa using congrArg e heq
        left_free := fun η hη ↦ by
          obtain ⟨a, ha, ha_uniq⟩ := hω.left_free η hη
          refine ⟨e a, by simpa [ι'] using ha, fun b hb ↦ ?_⟩
          have heq := ha_uniq (e.symm b) (by simpa [ι'] using hb)
          simpa using congrArg e heq }
    have htfae' : IsIntegrable hc' n ↔ _ := (isIntegrable_tfae hc' hdim).out 1 4
    refine htfae'.mpr ⟨ω, hω', fun m hm ↦ ?_⟩
    let mapForm : IntegralForm ι 𝒜 (n - m) ≃ IntegralForm ι' 𝒜 (n - m) :=
      { toFun := fun φ ↦
          { toFun := fun x ↦ e (φ x)
            map_add' := fun x y ↦ by rw [φ.map_add, map_add]
            map_mul_right' := fun x b hx ↦ by
              have hx0 : x.1 * ι (e.symm b) ∈ 𝒜 ((n - m : ℕ) : ℤ) := by
                rwa [AlgHom.comp_apply] at hx
              have hmul := φ.map_mul_right x (e.symm b) hx0
              change e (φ ⟨x.1 * ι' b, hx⟩) = e (φ x) * b
              have harg : φ ⟨x.1 * ι' b, hx⟩ = φ ⟨x.1 * ι (e.symm b), hx0⟩ := rfl
              rw [harg, hmul, map_mul, e.apply_symm_apply] }
        invFun := fun ψ ↦
          { toFun := fun x ↦ e.symm (ψ x)
            map_add' := fun x y ↦ by rw [ψ.map_add, map_add]
            map_mul_right' := fun x a hx ↦ by
              have hx0 : x.1 * ι' (e a) ∈ 𝒜 ((n - m : ℕ) : ℤ) := by
                change x.1 * ι (e.symm (e a)) ∈ 𝒜 ((n - m : ℕ) : ℤ)
                rwa [e.symm_apply_apply]
              have hmul := ψ.map_mul_right x (e a) hx0
              change e.symm (ψ ⟨x.1 * ι a, hx⟩) = e.symm (ψ x) * a
              have harg : ψ ⟨x.1 * ι a, hx⟩ = ψ ⟨x.1 * ι' (e a), hx0⟩ := by
                congr 1; exact Subtype.ext (by simp [ι'])
              rw [harg, hmul, map_mul, e.symm_apply_apply] }
        left_inv := fun φ ↦ IntegralForm.ext fun x ↦ e.symm_apply_apply (φ x)
        right_inv := fun ψ ↦ IntegralForm.ext fun x ↦ e.apply_symm_apply (ψ x) }
    have hpi' : ∀ x : 𝒜 n, piVolume hω' x = e (piVolume hω x) := fun x ↦ by
      refine piVolume_eq_of_eq hω' ?_
      have hrec := mul_ι_piVolume hω x
      simpa [ι'] using hrec.symm
    have hcomp : (fun ω' : 𝒜 m ↦ IntegralForm.wedgeAct (by omega : m + (n - m) = n)
        (piVolumeIntegralForm hc' hω') ω') =
        mapForm ∘ (fun ω' : 𝒜 m ↦ IntegralForm.wedgeAct (by omega : m + (n - m) = n)
          (piVolumeIntegralForm hc hω) ω') := by
      ext ω' η
      change (IntegralForm.wedgeAct (by omega : m + (n - m) = n)
          (piVolumeIntegralForm hc' hω') ω') η =
        e ((IntegralForm.wedgeAct (by omega : m + (n - m) = n)
          (piVolumeIntegralForm hc hω) ω') η)
      rw [IntegralForm.wedgeAct_apply, piVolumeIntegralForm_apply,
        IntegralForm.wedgeAct_apply, piVolumeIntegralForm_apply, hpi']
    rw [hcomp]
    exact mapForm.bijective.comp (hbij m hm)
  exact ⟨hft', n, hgk', Ω, _instR, _instA, ι', 𝒜, _instG, d, hc', hdim, hconn', hint'⟩

/-- Equivalence of differential smoothness across a `k`-algebra isomorphism. -/
theorem isDifferentiallySmooth_congr {k : Type u} {A B : Type v} [Field k] [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] (e : A ≃ₐ[k] B) :
    IsDifferentiallySmooth k A ↔ IsDifferentiallySmooth k B :=
  ⟨isDifferentiallySmooth_of_algEquiv e, isDifferentiallySmooth_of_algEquiv e.symm⟩

end SmoothnessEquiv

section AffineEndos

open Polynomial

/-- Affine `k`-algebra endomorphism `f(t) ↦ f(a t + b)` on `Polynomial k`. -/
noncomputable def polyAffineEndo {k : Type*} [CommRing k] (a b : k) :
    Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval (C a * X + C b)

theorem polyAffineEndo_def {k : Type*} [CommRing k] (a b : k) :
    polyAffineEndo a b = Polynomial.aeval (C a * X + C b) := by
  rfl

theorem polyAffineEndo_X {k : Type*} [CommRing k] (a b : k) :
    polyAffineEndo a b X = C a * X + C b := by
  simp [polyAffineEndo]

@[simp]
theorem polyAffineEndo_apply {k : Type*} [CommRing k] (a b : k) (f : Polynomial k) :
    polyAffineEndo a b f = f.comp (C a * X + C b) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, Polynomial.add_comp]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, ← Polynomial.algebraMap_eq,
      AlgHom.commutes, Polynomial.algebraMap_eq, map_pow, polyAffineEndo_X]
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

@[simp]
theorem polyAffineEndo_one_zero {k : Type*} [CommRing k] :
    polyAffineEndo (1 : k) 0 = AlgHom.id k (Polynomial k) := by
  ext1
  simp

theorem polyAffineEndo_comp {k : Type*} [CommRing k] (a₁ b₁ a₂ b₂ : k) :
    (polyAffineEndo a₁ b₁).comp (polyAffineEndo a₂ b₂) =
      polyAffineEndo (a₂ * a₁) (a₂ * b₁ + b₂) := by
  ext1
  have hC : ∀ r : k, polyAffineEndo a₁ b₁ (C r) = C r := fun r ↦ by
    rw [← Polynomial.algebraMap_eq, AlgHom.commutes]
  simp only [AlgHom.comp_apply, polyAffineEndo_X, map_add, map_mul, hC]
  ring

theorem polyAffineEndo_injective {k : Type*} [CommRing k] {a : k} (ha : IsUnit a) (b : k) :
    Function.Injective (polyAffineEndo a b) := by
  obtain ⟨u, rfl⟩ := ha
  have hcomp : (polyAffineEndo ((u⁻¹ : kˣ) : k) (-((u⁻¹ : kˣ) : k) * b)).comp
      (polyAffineEndo (u : k) b) = AlgHom.id k (Polynomial k) := by
    rw [polyAffineEndo_comp]
    have hmul : (u : k) * ((u⁻¹ : kˣ) : k) = 1 := by simp
    have hadd : (u : k) * (-((u⁻¹ : kˣ) : k) * b) + b = 0 := by
      calc (u : k) * (-((u⁻¹ : kˣ) : k) * b) + b
          = -(((u : k) * ((u⁻¹ : kˣ) : k)) * b) + b := by ring
        _ = 0 := by rw [hmul, one_mul, neg_add_cancel]
    rw [hmul, hadd, polyAffineEndo_one_zero]
  exact Function.HasLeftInverse.injective
    ⟨polyAffineEndo ((u⁻¹ : kˣ) : k) (-((u⁻¹ : kˣ) : k) * b), fun f ↦ by
      simpa using AlgHom.congr_fun hcomp f⟩

/-- Affine `k`-algebra automorphism `t ↦ a t + b` on `Polynomial k` for `a : kˣ`. -/
noncomputable def polyAffineEquiv {k : Type*} [CommRing k] (a : kˣ) (b : k) :
    Polynomial k ≃ₐ[k] Polynomial k :=
  AlgEquiv.ofAlgHom (polyAffineEndo (a : k) b)
    (polyAffineEndo ((a⁻¹ : kˣ) : k) (-((a⁻¹ : kˣ) : k) * b))
    (by
      rw [polyAffineEndo_comp]
      have hmul : ((a⁻¹ : kˣ) : k) * (a : k) = 1 := by simp
      have hadd : ((a⁻¹ : kˣ) : k) * b + (-((a⁻¹ : kˣ) : k) * b) = 0 := by ring
      rw [hmul, hadd, polyAffineEndo_one_zero])
    (by
      rw [polyAffineEndo_comp]
      have hmul : (a : k) * ((a⁻¹ : kˣ) : k) = 1 := by simp
      have hadd : (a : k) * (-((a⁻¹ : kˣ) : k) * b) + b = 0 := by
        calc (a : k) * (-((a⁻¹ : kˣ) : k) * b) + b
            = -(((a : k) * ((a⁻¹ : kˣ) : k)) * b) + b := by ring
          _ = 0 := by rw [hmul, one_mul, neg_add_cancel]
      rw [hmul, hadd, polyAffineEndo_one_zero])

theorem polyAffineEquiv_toAlgHom {k : Type*} [CommRing k] (a : kˣ) (b : k) :
    (polyAffineEquiv a b).toAlgHom = polyAffineEndo (a : k) b := by
  rfl

@[simp]
theorem polyAffineEquiv_X {k : Type*} [CommRing k] (a : kˣ) (b : k) :
    polyAffineEquiv a b X = C (a : k) * X + C b := by
  simp [polyAffineEquiv]

@[simp]
theorem polyAffineEquiv_symm_X {k : Type*} [CommRing k] (a : kˣ) (b : k) :
    (polyAffineEquiv a b).symm X = C ((a⁻¹ : kˣ) : k) * (X - C b) := by
  change polyAffineEndo ((a⁻¹ : kˣ) : k) (-((a⁻¹ : kˣ) : k) * b) X = _
  rw [polyAffineEndo_X, neg_mul, map_neg, map_mul]
  ring

/-- Diagonal affine `k`-algebra endomorphism `t₁ ↦ a₁ t₁ + b₁`, `t₂ ↦ a₂ t₂ + b₂` on
`MvPolynomial (Fin 2) k`. -/
noncomputable def mv2DiagAffineEndo {k : Type*} [CommRing k] (a₁ b₁ a₂ b₂ : k) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C b₁,
    MvPolynomial.C a₂ * MvPolynomial.X 1 + MvPolynomial.C b₂]

theorem mv2DiagAffineEndo_def {k : Type*} [CommRing k] (a₁ b₁ a₂ b₂ : k) :
    mv2DiagAffineEndo a₁ b₁ a₂ b₂ =
      MvPolynomial.aeval ![MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C b₁,
        MvPolynomial.C a₂ * MvPolynomial.X 1 + MvPolynomial.C b₂] := by
  rfl

@[simp]
theorem mv2DiagAffineEndo_X_zero {k : Type*} [CommRing k] (a₁ b₁ a₂ b₂ : k) :
    mv2DiagAffineEndo a₁ b₁ a₂ b₂ (MvPolynomial.X 0) =
      MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C b₁ := by
  simp [mv2DiagAffineEndo]

@[simp]
theorem mv2DiagAffineEndo_X_one {k : Type*} [CommRing k] (a₁ b₁ a₂ b₂ : k) :
    mv2DiagAffineEndo a₁ b₁ a₂ b₂ (MvPolynomial.X 1) =
      MvPolynomial.C a₂ * MvPolynomial.X 1 + MvPolynomial.C b₂ := by
  simp [mv2DiagAffineEndo]

@[simp]
theorem mv2DiagAffineEndo_one_zero {k : Type*} [CommRing k] :
    mv2DiagAffineEndo (1 : k) 0 1 0 = AlgHom.id k (MvPolynomial (Fin 2) k) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp

theorem mv2DiagAffineEndo_comp {k : Type*} [CommRing k] (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : k) :
    (mv2DiagAffineEndo a₁ b₁ a₂ b₂).comp (mv2DiagAffineEndo c₁ d₁ c₂ d₂) =
      mv2DiagAffineEndo (c₁ * a₁) (c₁ * b₁ + d₁) (c₂ * a₂) (c₂ * b₂ + d₂) := by
  have hC : ∀ r : k, mv2DiagAffineEndo a₁ b₁ a₂ b₂ (MvPolynomial.C r) = MvPolynomial.C r :=
    fun r ↦ by rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change mv2DiagAffineEndo a₁ b₁ a₂ b₂ (mv2DiagAffineEndo c₁ d₁ c₂ d₂ (MvPolynomial.X 0)) =
      mv2DiagAffineEndo (c₁ * a₁) (c₁ * b₁ + d₁) (c₂ * a₂) (c₂ * b₂ + d₂) (MvPolynomial.X 0)
    simp only [mv2DiagAffineEndo_X_zero, map_add, map_mul, hC]
    ring
  · change mv2DiagAffineEndo a₁ b₁ a₂ b₂ (mv2DiagAffineEndo c₁ d₁ c₂ d₂ (MvPolynomial.X 1)) =
      mv2DiagAffineEndo (c₁ * a₁) (c₁ * b₁ + d₁) (c₂ * a₂) (c₂ * b₂ + d₂) (MvPolynomial.X 1)
    simp only [mv2DiagAffineEndo_X_one, map_add, map_mul, hC]
    ring

/-- Diagonal affine `k`-algebra automorphism `t₁ ↦ a₁ t₁ + b₁`, `t₂ ↦ a₂ t₂ + b₂` on
`MvPolynomial (Fin 2) k` for units `a₁, a₂ : kˣ`. -/
noncomputable def mv2DiagAffineEquiv {k : Type*} [CommRing k] (a₁ : kˣ) (b₁ : k)
    (a₂ : kˣ) (b₂ : k) : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  AlgEquiv.ofAlgHom (mv2DiagAffineEndo (a₁ : k) b₁ (a₂ : k) b₂)
    (mv2DiagAffineEndo ((a₁⁻¹ : kˣ) : k) (-((a₁⁻¹ : kˣ) : k) * b₁)
      ((a₂⁻¹ : kˣ) : k) (-((a₂⁻¹ : kˣ) : k) * b₂))
    (by
      rw [mv2DiagAffineEndo_comp]
      have h1 : ((a₁⁻¹ : kˣ) : k) * (a₁ : k) = 1 := by simp
      have h2 : ((a₂⁻¹ : kˣ) : k) * (a₂ : k) = 1 := by simp
      have s1 : ((a₁⁻¹ : kˣ) : k) * b₁ + (-((a₁⁻¹ : kˣ) : k) * b₁) = 0 := by ring
      have s2 : ((a₂⁻¹ : kˣ) : k) * b₂ + (-((a₂⁻¹ : kˣ) : k) * b₂) = 0 := by ring
      rw [h1, h2, s1, s2, mv2DiagAffineEndo_one_zero])
    (by
      rw [mv2DiagAffineEndo_comp]
      have h1 : (a₁ : k) * ((a₁⁻¹ : kˣ) : k) = 1 := by simp
      have h2 : (a₂ : k) * ((a₂⁻¹ : kˣ) : k) = 1 := by simp
      have s1 : (a₁ : k) * (-((a₁⁻¹ : kˣ) : k) * b₁) + b₁ = 0 := by
        calc (a₁ : k) * (-((a₁⁻¹ : kˣ) : k) * b₁) + b₁
            = -(((a₁ : k) * ((a₁⁻¹ : kˣ) : k)) * b₁) + b₁ := by ring
          _ = 0 := by rw [h1, one_mul, neg_add_cancel]
      have s2 : (a₂ : k) * (-((a₂⁻¹ : kˣ) : k) * b₂) + b₂ = 0 := by
        calc (a₂ : k) * (-((a₂⁻¹ : kˣ) : k) * b₂) + b₂
            = -(((a₂ : k) * ((a₂⁻¹ : kˣ) : k)) * b₂) + b₂ := by ring
          _ = 0 := by rw [h2, one_mul, neg_add_cancel]
      rw [h1, h2, s1, s2, mv2DiagAffineEndo_one_zero])

theorem mv2DiagAffineEquiv_toAlgHom {k : Type*} [CommRing k] (a₁ : kˣ) (b₁ : k)
    (a₂ : kˣ) (b₂ : k) :
    (mv2DiagAffineEquiv a₁ b₁ a₂ b₂).toAlgHom = mv2DiagAffineEndo (a₁ : k) b₁ (a₂ : k) b₂ := by
  rfl

@[simp]
theorem mv2DiagAffineEquiv_X_zero {k : Type*} [CommRing k] (a₁ : kˣ) (b₁ : k)
    (a₂ : kˣ) (b₂ : k) :
    mv2DiagAffineEquiv a₁ b₁ a₂ b₂ (MvPolynomial.X 0) =
      MvPolynomial.C (a₁ : k) * MvPolynomial.X 0 + MvPolynomial.C b₁ := by
  simp [mv2DiagAffineEquiv]

@[simp]
theorem mv2DiagAffineEquiv_X_one {k : Type*} [CommRing k] (a₁ : kˣ) (b₁ : k)
    (a₂ : kˣ) (b₂ : k) :
    mv2DiagAffineEquiv a₁ b₁ a₂ b₂ (MvPolynomial.X 1) =
      MvPolynomial.C (a₂ : k) * MvPolynomial.X 1 + MvPolynomial.C b₂ := by
  simp [mv2DiagAffineEquiv]

@[simp]
theorem mv2DiagAffineEquiv_symm_X_zero {k : Type*} [CommRing k] (a₁ : kˣ) (b₁ : k)
    (a₂ : kˣ) (b₂ : k) :
    (mv2DiagAffineEquiv a₁ b₁ a₂ b₂).symm (MvPolynomial.X 0) =
      MvPolynomial.C ((a₁⁻¹ : kˣ) : k) * (MvPolynomial.X 0 - MvPolynomial.C b₁) := by
  change mv2DiagAffineEndo ((a₁⁻¹ : kˣ) : k) (-((a₁⁻¹ : kˣ) : k) * b₁)
    ((a₂⁻¹ : kˣ) : k) (-((a₂⁻¹ : kˣ) : k) * b₂) (MvPolynomial.X 0) = _
  rw [mv2DiagAffineEndo_X_zero, neg_mul, map_neg, map_mul]
  ring

@[simp]
theorem mv2DiagAffineEquiv_symm_X_one {k : Type*} [CommRing k] (a₁ : kˣ) (b₁ : k)
    (a₂ : kˣ) (b₂ : k) :
    (mv2DiagAffineEquiv a₁ b₁ a₂ b₂).symm (MvPolynomial.X 1) =
      MvPolynomial.C ((a₂⁻¹ : kˣ) : k) * (MvPolynomial.X 1 - MvPolynomial.C b₂) := by
  change mv2DiagAffineEndo ((a₁⁻¹ : kˣ) : k) (-((a₁⁻¹ : kˣ) : k) * b₁)
    ((a₂⁻¹ : kˣ) : k) (-((a₂⁻¹ : kˣ) : k) * b₂) (MvPolynomial.X 1) = _
  rw [mv2DiagAffineEndo_X_one, neg_mul, map_neg, map_mul]
  ring

end AffineEndos

section DividedDifference

open Polynomial

/-- Monomial divided-difference polynomial `∑_{l < n} (a t + b)^l t^(n - 1 - l)` in
`Polynomial k`. -/
noncomputable def polySkewStep {k : Type*} [CommRing k] (a b : k) (n : ℕ) : Polynomial k :=
  ∑ l ∈ Finset.range n, (C a * X + C b) ^ l * X ^ (n - 1 - l)

theorem polySkewStep_def {k : Type*} [CommRing k] (a b : k) (n : ℕ) :
    polySkewStep a b n = ∑ l ∈ Finset.range n, (C a * X + C b) ^ l * X ^ (n - 1 - l) := by
  rfl

@[simp]
theorem polySkewStep_zero {k : Type*} [CommRing k] (a b : k) : polySkewStep a b 0 = 0 := by
  simp [polySkewStep]

@[simp]
theorem polySkewStep_one {k : Type*} [CommRing k] (a b : k) : polySkewStep a b 1 = 1 := by
  simp [polySkewStep]

theorem polySkewStep_succ_left {k : Type*} [CommRing k] (a b : k) (n : ℕ) :
    polySkewStep a b (n + 1) = (C a * X + C b) ^ n + polySkewStep a b n * X := by
  rw [polySkewStep_def, Finset.sum_range_succ, polySkewStep_def, Finset.sum_mul]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l < n := Finset.mem_range.mp hl
  have hexp : n - 1 - l + 1 = n - l := by omega
  rw [mul_assoc, ← pow_succ, hexp]

theorem polySkewStep_succ_right {k : Type*} [CommRing k] (a b : k) (n : ℕ) :
    polySkewStep a b (n + 1) = (C a * X + C b) * polySkewStep a b n + X ^ n := by
  rw [polySkewStep_def, Finset.sum_range_succ', polySkewStep_def, Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
  have hsum : (∑ l ∈ Finset.range n, (C a * X + C b) ^ (l + 1) * X ^ (n - (l + 1))) =
      ∑ l ∈ Finset.range n, (C a * X + C b) * ((C a * X + C b) ^ l * X ^ (n - 1 - l)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hexp : n - (l + 1) = n - 1 - l := by omega
    rw [← mul_assoc, ← pow_succ', hexp]
  rw [hsum]

theorem polySkewStep_add {k : Type*} [CommRing k] (a b : k) (m n : ℕ) :
    polySkewStep a b (m + n) =
      (C a * X + C b) ^ m * polySkewStep a b n + polySkewStep a b m * X ^ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_right_comm, polySkewStep_succ_right, ih, polySkewStep_succ_right]
    ring

theorem polySkewStep_mul_sub {k : Type*} [CommRing k] (a b : k) (n : ℕ) :
    (C a * X + C b - X) * polySkewStep a b n = (C a * X + C b) ^ n - X ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    calc (C a * X + C b - X) * polySkewStep a b (n + 1)
        = (C a * X + C b) * polySkewStep a b (n + 1) - X * polySkewStep a b (n + 1) := sub_mul ..
      _ = (C a * X + C b) * ((C a * X + C b) ^ n + polySkewStep a b n * X) -
            X * ((C a * X + C b) * polySkewStep a b n + X ^ n) := by
          nth_rw 1 [polySkewStep_succ_left]
          rw [polySkewStep_succ_right]
      _ = (C a * X + C b) ^ (n + 1) - X ^ (n + 1) := by ring

@[simp]
theorem polySkewStep_one_zero {k : Type*} [CommRing k] (n : ℕ) :
    polySkewStep (1 : k) 0 n = (n : Polynomial k) * X ^ (n - 1) := by
  rw [polySkewStep_def]
  simp only [map_one, one_mul, map_zero, add_zero]
  have hsum : (∑ l ∈ Finset.range n, (X : Polynomial k) ^ l * X ^ (n - 1 - l)) =
      ∑ _l ∈ Finset.range n, (X : Polynomial k) ^ (n - 1) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l < n := Finset.mem_range.mp hl
    rw [← pow_add, show l + (n - 1 - l) = n - 1 by omega]
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Divided-difference operator `(f(a t + b) - f(t)) / ((a - 1) t + b)` extended by `f'` when
`(a, b) = (1, 0)`. -/
noncomputable def polyDividedDiffCoeff {k : Type*} [CommRing k] (a b : k) :
    Polynomial k →ₗ[k] Polynomial k where
  toFun f := f.sum fun n c ↦ C c * polySkewStep a b n
  map_add' f g := by
    change (f + g).sum (fun n c ↦ C c * polySkewStep a b n) = _
    rw [Polynomial.sum_add_index]
    · simp
    · intro _ _ _; rw [map_add, add_mul]
  map_smul' r f := by
    change (r • f).sum (fun n c ↦ C c * polySkewStep a b n) =
      (RingHom.id k) r • (f.sum fun n c ↦ C c * polySkewStep a b n)
    rw [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      have hsum_add : ∀ u v : Polynomial k,
          (u + v).sum (fun n c ↦ C c * polySkewStep a b n) =
            u.sum (fun n c ↦ C c * polySkewStep a b n) +
              v.sum (fun n c ↦ C c * polySkewStep a b n) := fun u v ↦ by
        rw [Polynomial.sum_add_index] <;> simp [map_add, add_mul]
      rw [mul_add, hsum_add, hp, hq, hsum_add, mul_add]
    | monomial n c =>
      nth_rw 1 [← Polynomial.C_mul_X_pow_eq_monomial]
      rw [← mul_assoc, ← map_mul]
      nth_rw 1 [Polynomial.C_mul_X_pow_eq_monomial]
      rw [Polynomial.sum_monomial_index, Polynomial.sum_monomial_index, map_mul, mul_assoc] <;>
        simp

theorem polyDividedDiffCoeff_def {k : Type*} [CommRing k] (a b : k) (f : Polynomial k) :
    polyDividedDiffCoeff a b f = f.sum fun n c ↦ C c * polySkewStep a b n := by
  rfl

@[simp]
theorem polyDividedDiffCoeff_C {k : Type*} [CommRing k] (a b c : k) :
    polyDividedDiffCoeff a b (C c) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [polyDividedDiffCoeff_def, Polynomial.sum_C_index] <;> simp

@[simp]
theorem polyDividedDiffCoeff_monomial {k : Type*} [CommRing k] (a b : k) (n : ℕ) (c : k) :
    polyDividedDiffCoeff a b (monomial n c) = C c * polySkewStep a b n := by
  rw [polyDividedDiffCoeff_def, Polynomial.sum_monomial_index]
  simp

@[simp]
theorem polyDividedDiffCoeff_X {k : Type*} [CommRing k] (a b : k) :
    polyDividedDiffCoeff a b X = 1 := by
  rw [← Polynomial.monomial_one_one_eq_X, polyDividedDiffCoeff_monomial, map_one, polySkewStep_one,
    one_mul]

theorem polyDividedDiffCoeff_X_pow {k : Type*} [CommRing k] (a b : k) (n : ℕ) :
    polyDividedDiffCoeff a b (X ^ n) = polySkewStep a b n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, polyDividedDiffCoeff_monomial, map_one, one_mul]

@[simp]
theorem polyDividedDiffCoeff_one_zero {k : Type*} [CommRing k] (f : Polynomial k) :
    polyDividedDiffCoeff (1 : k) 0 f = Polynomial.derivative f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | monomial n c =>
    rw [polyDividedDiffCoeff_monomial, polySkewStep_one_zero, Polynomial.derivative_monomial]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, C_eq_natCast]
      push_cast
      ring

theorem polyDividedDiffCoeff_mul {k : Type*} [CommRing k] (a b : k) (f g : Polynomial k) :
    polyDividedDiffCoeff a b (f * g) =
      polyAffineEndo a b f * polyDividedDiffCoeff a b g + polyDividedDiffCoeff a b f * g := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, map_add, map_add]
    ring
  | monomial m c =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, map_add, hp, hq, map_add]
      ring
    | monomial n d =>
      have hC : ∀ r : k, polyAffineEndo a b (C r) = C r := fun r ↦ by
        rw [← Polynomial.algebraMap_eq, AlgHom.commutes]
      rw [Polynomial.monomial_mul_monomial, polyDividedDiffCoeff_monomial,
        polyDividedDiffCoeff_monomial, polyDividedDiffCoeff_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul (polyAffineEndo a b), hC c, map_pow, polyAffineEndo_X, polySkewStep_add, map_mul]
      ring

theorem polyDividedDiffCoeff_mul_sub {k : Type*} [CommRing k] (a b : k) (f : Polynomial k) :
    (C a * X + C b - X) * polyDividedDiffCoeff a b f = polyAffineEndo a b f - f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, hp, hq, map_add]
    ring
  | monomial n c =>
    have hC : polyAffineEndo a b (C c) = C c := by
      rw [← Polynomial.algebraMap_eq, AlgHom.commutes]
    rw [polyDividedDiffCoeff_monomial, ← mul_assoc, mul_comm (C a * X + C b - X) (C c),
      mul_assoc, polySkewStep_mul_sub, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul (polyAffineEndo a b), hC, map_pow, polyAffineEndo_X]
    ring

/-- The `polyAffineEndo a b`-derivation `f ↦ polyDividedDiffCoeff a b f * p` on
`Polynomial k`. -/
noncomputable def polyDividedDiff {k : Type*} [CommRing k] (a b : k) (p : Polynomial k) :
    TauCeti.SigmaDerivation (polyAffineEndo a b) where
  toFun f := polyDividedDiffCoeff a b f * p
  map_add' f g := by rw [map_add, add_mul]
  map_smul' r f := by simp [map_smul]
  leibniz' f g := by
    change polyDividedDiffCoeff a b (f * g) * p =
      polyAffineEndo a b f * (polyDividedDiffCoeff a b g * p) +
        (polyDividedDiffCoeff a b f * p) * g
    rw [polyDividedDiffCoeff_mul]
    ring
  map_one' := by
    change polyDividedDiffCoeff a b 1 * p = 0
    rw [← C_1, polyDividedDiffCoeff_C, zero_mul]

theorem polyDividedDiff_def {k : Type*} [CommRing k] (a b : k) (p f : Polynomial k) :
    polyDividedDiff a b p f = polyDividedDiffCoeff a b f * p := by
  rfl

@[simp]
theorem polyDividedDiff_apply {k : Type*} [CommRing k] (a b : k) (p f : Polynomial k) :
    polyDividedDiff a b p f = polyDividedDiffCoeff a b f * p := by
  rfl

theorem polyDividedDiff_X {k : Type*} [CommRing k] (a b : k) (p : Polynomial k) :
    polyDividedDiff a b p X = p := by
  simp

theorem polyDividedDiff_C {k : Type*} [CommRing k] (a b : k) (p : Polynomial k) (c : k) :
    polyDividedDiff a b p (C c) = 0 := by
  simp

theorem polyDividedDiff_one_zero {k : Type*} [CommRing k] (p f : Polynomial k) :
    polyDividedDiff (1 : k) 0 p f = Polynomial.derivative f * p := by
  simp

end DividedDifference

section OreStep

open TauCeti.OreExtension

private lemma prod_list_ofFn_snoc {A : Type*} [Monoid A] {m : ℕ} (f : Fin m → A) (v : A) :
    (List.ofFn (Fin.snoc f v)).prod = (List.ofFn f).prod * v := by
  induction m with
  | zero =>
    simp only [Fin.snoc_zero, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, one_mul]
  | succ m ih =>
    conv_lhs => rw [List.ofFn_succ, List.prod_cons]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons, mul_assoc]
    have h0 : Fin.snoc (α := fun _ ↦ A) f v 0 = f 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    have htail : (fun i : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ A) f v i.succ) =
        Fin.snoc (α := fun _ ↦ A) (fun i : Fin m ↦ f i.succ) v := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [Fin.snoc_last, Fin.succ_last]
      | cast j => rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [h0, htail, ih (fun i : Fin m ↦ f i.succ)]

private lemma finsupp_finset_sum_apply {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ k ∈ s, f k) a = ∑ k ∈ s, f k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]

private lemma monomial_snoc {A : Type*} [Ring A] {k : Type*} [CommSemiring k]
    [Algebra k A] (σ : A →ₐ[k] A) (δ : SigmaDerivation σ) {m : ℕ}
    (y : Fin m → A) (α : Fin (m + 1) →₀ ℕ) :
    SkewPBW.monomial (Fin.snoc (fun i ↦ C (σ := σ) (δ := δ) (y i)) X) α =
      C (SkewPBW.monomial y (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn)) *
        X ^ α (Fin.last m) := by
  rw [SkewPBW.monomial_def, SkewPBW.monomial_def]
  have hf : (fun i : Fin (m + 1) ↦
      Fin.snoc (fun j ↦ C (σ := σ) (δ := δ) (y j)) X i ^ α i) =
      Fin.snoc (fun i : Fin m ↦ C (σ := σ) (δ := δ) (y i ^ α i.castSucc))
        (X ^ α (Fin.last m)) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← CRingHom_eq_C (σ := σ) (δ := δ), ← map_pow,
        CRingHom_eq_C]
  rw [hf, prod_list_ofFn_snoc]
  congr 1
  simp only [Finsupp.comapDomain_apply]
  calc (List.ofFn fun i : Fin m ↦ C (σ := σ) (δ := δ) (y i ^ α i.castSucc)).prod
      = (List.ofFn fun i : Fin m ↦ CRingHom (σ := σ) (δ := δ) (y i ^ α i.castSucc)).prod :=
          congrArg List.prod (congrArg List.ofFn (funext fun _ ↦ (CRingHom_eq_C _).symm))
    _ = ((List.ofFn fun i : Fin m ↦ y i ^ α i.castSucc).map
          (CRingHom (σ := σ) (δ := δ))).prod := by
          rw [List.map_ofFn]
          rfl
    _ = C (List.ofFn fun i : Fin m ↦ y i ^ α i.castSucc).prod := by
          rw [← map_list_prod (CRingHom (σ := σ) (δ := δ)), CRingHom_eq_C]

/-- Extend a skew PBW extension `ι : R →ₐ[k] A` in `m` indeterminates `y` along a compatible
injective `TauCeti.OreExtension σ δ` to obtain a skew PBW extension over `R` in `m + 1`
indeterminates `Fin.snoc (C ∘ y) X`. -/
theorem oreExtension_isSkewPBWExtension_step {k R A : Type*} [CommRing k] [Ring R] [Algebra k R]
    [Nontrivial R] [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {m : ℕ} {y : Fin m → A}
    (h : IsSkewPBWExtension ι.toRingHom m y) (σ : A →ₐ[k] A) (hσ : Function.Injective σ)
    (δ : SigmaDerivation σ)
    (hσ_base : ∀ r : R, σ (ι r) ∈ Set.range ι)
    (hδ_base : ∀ r : R, δ (ι r) ∈ Set.range ι)
    (hσ_var : ∀ i : Fin m, ∃ d : Rˣ, ∃ s₀ : R, σ (y i) = ι (d : R) * y i + ι s₀)
    (hδ_var : ∀ i : Fin m, ∃ r₀ : R, ∃ rk : Fin m → R,
      δ (y i) = ι r₀ + ∑ j : Fin m, ι (rk j) * y j) :
    IsSkewPBWExtension ((CAlgHom (σ := σ) (δ := δ)).comp ι).toRingHom (m + 1)
      (Fin.snoc (fun i ↦ C (y i)) X) := by
  classical
  let ι' : R →ₐ[k] OreExtension σ δ := (CAlgHom (σ := σ) (δ := δ)).comp ι
  let x : Fin (m + 1) → OreExtension σ δ := Fin.snoc (fun i ↦ C (y i)) X
  have hC : ∀ a : A, (CAlgHom (σ := σ) (δ := δ)) a = C a := CAlgHom_eq_C
  have hι' : ∀ r : R, ι'.toRingHom r = C (ι r) := fun r ↦ CAlgHom_eq_C (ι r)
  have hι'_coe : ∀ r : R, ι' r = C (ι r) := fun r ↦ CAlgHom_eq_C (ι r)
  have hinj : Function.Injective ι'.toRingHom :=
    fun _ _ hab ↦ h.injective (CRingHom_injective (by simpa [ι', hC] using hab))
  have hnot : ∀ i : Fin (m + 1), x i ∉ Set.range ι'.toRingHom := by
    intro i ⟨r, hr⟩
    induction i using Fin.lastCases with
    | last =>
      have h1 := congrArg (fun p : OreExtension σ δ ↦ p.coeff 1) hr
      simp only [x, Fin.snoc_last, coeff_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ι', AlgHom.comp_apply, CAlgHom_eq_C, coeff_C, Nat.one_ne_zero, ↓reduceIte] at h1
      have : Nontrivial A := ⟨⟨ι 0, ι 1, fun e ↦ zero_ne_one (h.injective (by simpa using e))⟩⟩
      exact zero_ne_one h1
    | cast j =>
      have hj : ι r = y j := CRingHom_injective (by simpa [x, ι', hC] using hr)
      exact h.notMem_range j ⟨r, hj⟩
  have hbasis : ∀ p : OreExtension σ δ, ∃! c : (Fin (m + 1) →₀ ℕ) →₀ R,
      p = c.sum fun α r ↦ ι'.toRingHom r * SkewPBW.monomial x α := by
    let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
    have hemb_apply : ∀ j : Fin m, emb j = j.castSucc := fun _ ↦ rfl
    let splitEquiv : (Fin m →₀ ℕ) × ℕ ≃ (Fin (m + 1) →₀ ℕ) :=
      { toFun := fun p ↦ p.1.embDomain emb + Finsupp.single (Fin.last m) p.2
        invFun := fun α ↦ (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn,
          α (Fin.last m))
        left_inv := fun ⟨α, d⟩ ↦ by
          ext i
          · rw [Finsupp.comapDomain_apply, Finsupp.add_apply, ← hemb_apply i,
              Finsupp.embDomain_apply_self, hemb_apply i,
              Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
          · change α.embDomain emb (Fin.last m) +
              (Finsupp.single (Fin.last m) d) (Fin.last m) = d
            have hnotm : Fin.last m ∉ Set.range emb := by
              rintro ⟨j, hj⟩
              exact Fin.castSucc_ne_last j hj
            rw [Finsupp.embDomain_of_notMem_range emb α (Fin.last m) hnotm,
              Finsupp.single_eq_same, zero_add]
        right_inv := fun α ↦ by
          ext i
          induction i using Fin.lastCases with
          | last =>
            change (α.comapDomain Fin.castSucc _).embDomain emb (Fin.last m) +
                (Finsupp.single (Fin.last m) (α (Fin.last m))) (Fin.last m) = α (Fin.last m)
            have hnotm : Fin.last m ∉ Set.range emb := by
              rintro ⟨j, hj⟩
              exact Fin.castSucc_ne_last j hj
            rw [Finsupp.embDomain_of_notMem_range emb _ (Fin.last m) hnotm,
              Finsupp.single_eq_same, zero_add]
          | cast j =>
            rw [Finsupp.add_apply, ← hemb_apply j, Finsupp.embDomain_apply_self, hemb_apply j,
              Finsupp.comapDomain_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j),
              add_zero] }
    have hsplit_last : ∀ α d, (splitEquiv (α, d)) (Fin.last m) = d := fun α d ↦ by
      have hnotm : Fin.last m ∉ Set.range emb := by
        rintro ⟨j, hj⟩
        exact Fin.castSucc_ne_last j hj
      change α.embDomain emb (Fin.last m) + (Finsupp.single (Fin.last m) d) (Fin.last m) = d
      rw [Finsupp.embDomain_of_notMem_range emb α (Fin.last m) hnotm,
        Finsupp.single_eq_same, zero_add]
    have hsplit_comap : ∀ α d, (splitEquiv (α, d)).comapDomain Fin.castSucc
        (Fin.castSucc_injective m).injOn = α := fun α d ↦ by
      ext j
      rw [Finsupp.comapDomain_apply]
      change (α.embDomain emb + Finsupp.single (Fin.last m) d) (emb j) = α j
      rw [Finsupp.add_apply, Finsupp.embDomain_apply_self, hemb_apply,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero]
    have hsplit_inj : ∀ d : ℕ, Function.Injective (fun α : Fin m →₀ ℕ ↦ splitEquiv (α, d)) :=
      fun d α β hab ↦ (Prod.ext_iff.mp (splitEquiv.injective hab)).1
    intro p
    let c₀ : ((Fin m →₀ ℕ) × ℕ) →₀ R :=
      ∑ d ∈ p.toFinsupp.support, (h.coords (p.coeff d)).mapDomain fun α ↦ (α, d)
    have hc_supp : ∀ α d, c₀ (α, d) = (h.coords (p.coeff d)) α := fun α d ↦ by
      dsimp only [c₀]
      rw [finsupp_finset_sum_apply]
      have hterm : ∀ d', ((h.coords (p.coeff d')).mapDomain fun β ↦ (β, d')) (α, d) =
          if d' = d then (h.coords (p.coeff d)) α else 0 := fun d' ↦ by
        split_ifs with hd
        · subst hd
          exact Finsupp.mapDomain_apply_of_injective
            (fun _ _ heq ↦ (Prod.ext_iff.mp heq).1) _ α
        · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
          rintro ⟨β, hβ⟩
          exact hd (Prod.ext_iff.mp hβ).2
      simp_rw [hterm]
      by_cases hd : d ∈ p.toFinsupp.support
      · rw [Finset.sum_eq_single_of_mem d hd (fun _ _ hne ↦ by simp [hne])]
        simp
      · rw [Finset.sum_eq_zero fun d' hmem ↦ by
          simp [show d' ≠ d from fun heq ↦ hd (heq ▸ hmem)]]
        have hp0 : p.coeff d = 0 := by
          rw [coeff_def]
          exact Finsupp.notMem_support_iff.mp hd
        simp [hp0]
    let c : (Fin (m + 1) →₀ ℕ) →₀ R := c₀.mapDomain splitEquiv
    have hc_coeff : ∀ c' : (Fin (m + 1) →₀ ℕ) →₀ R, ∀ d : ℕ,
        ((c'.sum fun α r ↦ ι'.toRingHom r * SkewPBW.monomial x α).coeff d) =
          ((c'.comapDomain (fun α ↦ splitEquiv (α, d)) (hsplit_inj d).injOn).sum
            fun α r ↦ ι.toRingHom r * SkewPBW.monomial y α) := fun c' d ↦ by
      change (∑ α ∈ c'.support, (ι'.toRingHom (c' α) * SkewPBW.monomial x α)).coeff d = _
      rw [finsetSum_coeff]
      have hterm : ∀ α : Fin (m + 1) →₀ ℕ,
          (ι'.toRingHom (c' α) * SkewPBW.monomial x α).coeff d =
            if α (Fin.last m) = d then
              ι.toRingHom (c' α) * SkewPBW.monomial y
                (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn)
            else 0 := fun α ↦ by
        rw [monomial_snoc σ δ y α, hι', ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
          coeff_monomial]
        split_ifs <;> simp
      simp_rw [hterm]
      let S : Finset (Fin (m + 1) →₀ ℕ) := c'.support.filter (fun α ↦ α (Fin.last m) = d)
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun α _ ↦
          α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn)
        (fun α hα ↦ ?_) (fun α₁ hα₁ α₂ hα₂ heq ↦ ?_) (fun β hβ ↦ ?_) (fun α hα ↦ ?_)
      · have hmem : α ∈ c'.support := (Finset.mem_filter.mp hα).1
        have hd' : α (Fin.last m) = d := (Finset.mem_filter.mp hα).2
        have hsp : splitEquiv (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn, d) =
            α := by
          rw [← hd']; exact splitEquiv.right_inv α
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply, hsp]
        exact Finsupp.mem_support_iff.mp hmem
      · have h1 := (Finset.mem_filter.mp hα₁).2
        have h2 := (Finset.mem_filter.mp hα₂).2
        calc α₁ = splitEquiv (α₁.comapDomain Fin.castSucc
              (Fin.castSucc_injective m).injOn, d) := by
              rw [← h1]; exact (splitEquiv.right_inv α₁).symm
          _ = splitEquiv (α₂.comapDomain Fin.castSucc
              (Fin.castSucc_injective m).injOn, d) := by
              rw [heq]
          _ = α₂ := by rw [← h2]; exact splitEquiv.right_inv α₂
      · refine ⟨splitEquiv (β, d), Finset.mem_filter.mpr ⟨?_, hsplit_last β d⟩, hsplit_comap β d⟩
        rw [Finsupp.mem_support_iff] at hβ ⊢
        simpa [Finsupp.comapDomain_apply] using hβ
      · have hd' : α (Fin.last m) = d := (Finset.mem_filter.mp hα).2
        have hsp : splitEquiv (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn, d) =
            α := by
          rw [← hd']; exact splitEquiv.right_inv α
        rw [Finsupp.comapDomain_apply, hsp]
    have hsum_p : p = c.sum fun α r ↦ ι'.toRingHom r * SkewPBW.monomial x α := by
      ext d
      rw [hc_coeff c d]
      have hcomap : c.comapDomain (fun α ↦ splitEquiv (α, d)) (hsplit_inj d).injOn =
          h.coords (p.coeff d) := by
        ext α
        rw [Finsupp.comapDomain_apply]
        dsimp only [c]
        rw [Finsupp.mapDomain_apply_of_injective splitEquiv.injective, hc_supp]
      rw [hcomap, ← h.coords_spec (p.coeff d)]
    refine ⟨c, hsum_p, fun c' hc' ↦ Finsupp.ext fun α ↦ ?_⟩
    have hc_d : ∀ d : ℕ, c'.comapDomain (fun β ↦ splitEquiv (β, d)) (hsplit_inj d).injOn =
        h.coords (p.coeff d) :=
      fun d ↦ h.coords_unique (by rw [← hc_coeff c' d, ← hc'])
    have hα_eq := Finsupp.ext_iff.mp (hc_d (α (Fin.last m)))
      (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn)
    rw [Finsupp.comapDomain_apply] at hα_eq
    change c' (splitEquiv (splitEquiv.symm α)) =
      (h.coords (p.coeff (α (Fin.last m))))
        (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) at hα_eq
    rw [splitEquiv.apply_symm_apply] at hα_eq
    have hc_eq : c α = h.coords (p.coeff (α (Fin.last m)))
        (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) := by
      calc c α = c (splitEquiv (splitEquiv.symm α)) := by rw [splitEquiv.apply_symm_apply]
        _ = c₀ (splitEquiv.symm α) :=
          Finsupp.mapDomain_apply_of_injective splitEquiv.injective c₀ (splitEquiv.symm α)
        _ = (h.coords (p.coeff (α (Fin.last m))))
              (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) :=
          hc_supp (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) (α (Fin.last m))
    exact hα_eq.trans hc_eq.symm
  have hmul_coeff : ∀ i : Fin (m + 1), ∀ r : R, r ≠ 0 →
      ∃ c b : R, c ≠ 0 ∧ x i * ι'.toRingHom r = ι'.toRingHom c * x i + ι'.toRingHom b := by
    intro i r hr
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨r₁, hr₁⟩ := hσ_base r
      obtain ⟨r₂, hr₂⟩ := hδ_base r
      have hr₁_nz : r₁ ≠ 0 := fun h0 ↦
        hr (h.injective (hσ (by simpa [h0] using hr₁.symm)))
      refine ⟨r₁, r₂, hr₁_nz, ?_⟩
      dsimp only [x]
      rw [Fin.snoc_last, hι', hι', hι', X_mul_C, hr₁, hr₂]
    | cast j =>
      refine ⟨h.sigma j r, h.delta j r, fun h0 ↦ hr (h.sigma_injective j
        (h0.trans (map_zero (h.sigma j)).symm)), ?_⟩
      dsimp only [x]
      rw [Fin.snoc_castSucc, hι', hι', hι', ← C_mul, ← C_mul, ← map_add C]
      exact congrArg C (h.mul_ι_eq j r)
  have hmul_var : ∀ i j : Fin (m + 1),
      ∃ d : R, d ≠ 0 ∧ ∃ (r₀ : R) (rk : Fin (m + 1) → R),
        x j * x i - ι'.toRingHom d * (x i * x j) =
          ι'.toRingHom r₀ + ∑ k : Fin (m + 1), ι'.toRingHom (rk k) * x k := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
      | cast j₀ =>
        obtain ⟨d, s₀, hσj⟩ := hσ_var j₀
        obtain ⟨r₀, rk₀, hδj⟩ := hδ_var j₀
        let d' : R := ((d⁻¹ : Rˣ) : R)
        refine ⟨d', d⁻¹.ne_zero, -(d' * r₀),
          Fin.snoc (α := fun _ ↦ R) (fun r ↦ -(d' * rk₀ r)) (-(d' * s₀)), ?_⟩
        have hx : (X : OreExtension σ δ) * C (y j₀) =
            C (ι (d : R)) * (C (y j₀) * X) + C (ι s₀) * X + C (ι r₀) +
              ∑ k : Fin m, C (ι (rk₀ k)) * C (y k) := by
          rw [X_mul_C, hσj, hδj, map_add, map_add, C_mul, map_sum, add_mul]
          simp only [C_mul, mul_assoc]
          abel
        have hdd' : d' * (d : R) = 1 := by simp [d']
        have hsum_cast : (∑ k : Fin (m + 1),
            ι'.toRingHom (Fin.snoc (α := fun _ ↦ R) (fun r ↦ -(d' * rk₀ r)) (-(d' * s₀)) k) *
              x k) =
            ∑ k : Fin m, C (ι (-(d' * rk₀ k))) * C (y k) + C (ι (-(d' * s₀))) * X := by
          rw [Fin.sum_univ_castSucc]
          simp [x, Fin.snoc, hι'_coe]
        rw [hsum_cast]
        dsimp only [x]
        rw [Fin.snoc_castSucc, Fin.snoc_last, hι', hι', hx]
        have h1 : C (ι d') * (C (ι (d : R)) * (C (y j₀) * (X : OreExtension σ δ))) =
            C (y j₀) * X := by
          rw [← mul_assoc, ← C_mul, ← map_mul, hdd', map_one, C_one, one_mul]
        rw [mul_add, mul_add, mul_add, h1, Finset.mul_sum]
        simp only [← mul_assoc, ← C_mul, ← map_mul, map_neg, neg_mul, Finset.sum_neg_distrib]
        abel
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        obtain ⟨d, s₀, hσi⟩ := hσ_var i₀
        obtain ⟨r₀, rk₀, hδi⟩ := hδ_var i₀
        refine ⟨(d : R), d.ne_zero, r₀, Fin.snoc (α := fun _ ↦ R) rk₀ s₀, ?_⟩
        have hsum_cast : (∑ k : Fin (m + 1),
            ι'.toRingHom (Fin.snoc (α := fun _ ↦ R) rk₀ s₀ k) * x k) =
            ∑ k : Fin m, C (ι (rk₀ k)) * C (y k) + C (ι s₀) * X := by
          rw [Fin.sum_univ_castSucc]
          simp [x, Fin.snoc, hι'_coe]
        rw [hsum_cast]
        dsimp only [x]
        rw [Fin.snoc_castSucc, Fin.snoc_last, hι', hι', X_mul_C, hσi, hδi, map_add, map_add,
          C_mul, map_sum, add_mul]
        simp only [C_mul, mul_assoc]
        abel
      | cast j₀ =>
        refine ⟨h.mulVarCoeff i₀ j₀, h.mulVarCoeff_ne_zero i₀ j₀, h.mulVarR0 i₀ j₀,
          Fin.snoc (α := fun _ ↦ R) (h.mulVarRk i₀ j₀) 0, ?_⟩
        have hsum_cast : (∑ k : Fin (m + 1),
            ι'.toRingHom (Fin.snoc (α := fun _ ↦ R) (h.mulVarRk i₀ j₀) 0 k) * x k) =
            ∑ k : Fin m, C (ι (h.mulVarRk i₀ j₀ k)) * C (y k) := by
          rw [Fin.sum_univ_castSucc]
          simp [x, Fin.snoc, hι'_coe]
        rw [hsum_cast, hι', hι']
        dsimp only [x]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        have hι_coe : ∀ r : R, ι.toRingHom r = ι r := fun _ ↦ rfl
        have hrel := congrArg (CRingHom (σ := σ) (δ := δ)) (h.mul_var_eq i₀ j₀)
        simpa only [CRingHom_eq_C, map_sub, map_mul, map_add, map_sum, hι_coe] using hrel
  exact
    { injective := hinj
      notMem_range := hnot
      basis_unique := hbasis
      mul_coeff := hmul_coeff
      mul_var := hmul_var }

end OreStep

section SingleVarPBW

/-- Characterization of a skew PBW extension over `Polynomial k` with affine twists
`σ_i(t) = a_i t + b_i`, divided-difference derivations `δ_{p_i}`, and scalar commutation
parameters `c_{i,j}, q_{i,j}^{(0)}, q_{i,j}^{(r)}`. -/
def IsSingleVarSkewPBW {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → kˣ) (b : Fin n → k) (p : Fin n → Polynomial k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) : Prop :=
  (∀ i : Fin n, h.sigmaAlgHom i = polyAffineEndo (a i : k) (b i)) ∧
  (∀ i : Fin n, ∀ f : Polynomial k,
    h.sigmaDerivation i f = polyDividedDiff (a i : k) (b i) (p i) f) ∧
  (∀ i j : Fin n, i < j →
    x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) + ∑ r : Fin n, qk i j r • x r)

theorem isSingleVarSkewPBW_def {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → kˣ) (b : Fin n → k) (p : Fin n → Polynomial k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    IsSingleVarSkewPBW h a b p c q0 qk =
      ((∀ i : Fin n, h.sigmaAlgHom i = polyAffineEndo (a i : k) (b i)) ∧
       (∀ i : Fin n, ∀ f : Polynomial k,
         h.sigmaDerivation i f = polyDividedDiff (a i : k) (b i) (p i) f) ∧
       (∀ i j : Fin n, i < j →
         x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) +
           ∑ r : Fin n, qk i j r • x r)) := by
  rfl

theorem isSingleVarSkewPBW_iff {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → kˣ) (b : Fin n → k) (p : Fin n → Polynomial k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    IsSingleVarSkewPBW h a b p c q0 qk ↔
      (∀ i : Fin n, h.sigmaAlgHom i = polyAffineEndo (a i : k) (b i)) ∧
      (∀ i : Fin n, ∀ f : Polynomial k,
        h.sigmaDerivation i f = polyDividedDiff (a i : k) (b i) (p i) f) ∧
      (∀ i j : Fin n, i < j →
        x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) +
          ∑ r : Fin n, qk i j r • x r) := Iff.rfl

/-- Construct `IsSingleVarSkewPBW` directly from the generator commutation relations on `X`
and `x_j * x_i` (`i < j`). -/
theorem isSingleVarSkewPBW_of_generators {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → kˣ) (b : Fin n → k) (p : Fin n → Polynomial k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k)
    (hX : ∀ i : Fin n, x i * ι Polynomial.X =
      (a i : k) • (ι Polynomial.X * x i) + b i • x i + ι (p i))
    (hxx : ∀ i j : Fin n, i < j →
      x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) +
        ∑ r : Fin n, qk i j r • x r) :
    IsSingleVarSkewPBW h a b p c q0 qk := by
  have hrel : ∀ i : Fin n, x i * ι.toRingHom Polynomial.X =
      ι.toRingHom (Polynomial.C (a i : k) * Polynomial.X + Polynomial.C (b i)) * x i +
        ι.toRingHom (p i) := fun i ↦ by
    have hCi : ∀ r : k, ι (Polynomial.C r) = algebraMap k A r := fun r ↦ by
      rw [← Polynomial.algebraMap_eq, ι.commutes]
    change x i * ι Polynomial.X = _
    rw [hX i]
    change (a i : k) • (ι Polynomial.X * x i) + b i • x i + ι (p i) =
      ι (Polynomial.C (a i : k) * Polynomial.X + Polynomial.C (b i)) * x i + ι (p i)
    rw [map_add, add_mul, map_mul, hCi, hCi, Algebra.smul_def, Algebra.smul_def, mul_assoc]
  have hsig : ∀ i : Fin n, h.sigmaAlgHom i = polyAffineEndo (a i : k) (b i) := fun i ↦ by
    apply Polynomial.algHom_ext
    rw [polyAffineEndo_X, h.sigmaAlgHom_apply]
    exact ((h.mul_coeff_unique i (hrel i)).1).symm
  have hsig_val : ∀ i : Fin n, ∀ f : Polynomial k,
      h.sigma i f = polyAffineEndo (a i : k) (b i) f := fun i f ↦ by
    rw [← h.sigmaAlgHom_apply, hsig i]
  have hdelta_X : ∀ i : Fin n, h.delta i Polynomial.X = p i := fun i ↦
    ((h.mul_coeff_unique i (hrel i)).2).symm
  have hdelta_eq : ∀ i : Fin n, ∀ f : Polynomial k,
      h.delta i f = polyDividedDiff (a i : k) (b i) (p i) f := fun i f ↦ by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ => rw [map_add, hf₁, hf₂, map_add]
    | monomial m r =>
      have hC_del : h.delta i (Polynomial.C r) = 0 := by
        have h_one : h.delta i (Polynomial.C r * 1) =
            h.sigma i (Polynomial.C r) * h.delta i 1 + h.delta i (Polynomial.C r) * 1 :=
          h.delta_mul i (Polynomial.C r) 1
        have hr_sig : h.sigma i (Polynomial.C r) = Polynomial.C r := by
          rw [hsig_val i, ← Polynomial.algebraMap_eq, AlgHom.commutes]
        have h_mul' := h.mul_ι_eq i (Polynomial.C r)
        have hCr_ι : ι.toRingHom (Polynomial.C r) = algebraMap k A r := by
          change ι (Polynomial.C r) = _
          rw [← Polynomial.algebraMap_eq, ι.commutes]
        have hrelC : x i * ι.toRingHom (Polynomial.C r) =
            ι.toRingHom (Polynomial.C r) * x i + ι.toRingHom 0 := by
          rw [hCr_ι, Algebra.commutes, map_zero, add_zero]
        exact ((h.mul_coeff_unique i hrelC).2).symm
      have hpow : ∀ k' : ℕ, h.delta i (Polynomial.X ^ k') =
          polyDividedDiff (a i : k) (b i) (p i) (Polynomial.X ^ k') := fun k' ↦ by
        induction k' with
        | zero => rw [pow_zero, h.delta_one, ← Polynomial.C_1, polyDividedDiff_C]
        | succ k' ihk =>
          rw [pow_succ, h.delta_mul, ihk, hsig_val i, hdelta_X i,
            (polyDividedDiff (a i : k) (b i) (p i)).leibniz, polyDividedDiff_X]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, h.delta_mul, hC_del, zero_mul, add_zero,
        hsig_val i, hpow m, (polyDividedDiff (a i : k) (b i) (p i)).leibniz, polyDividedDiff_C,
        zero_mul, add_zero]
  exact ⟨hsig, fun i f ↦ (h.sigmaDerivation_apply i f).trans (hdelta_eq i f), hxx⟩

namespace IsSingleVarSkewPBW

section Basic

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
  {h : IsSkewPBWExtension ι.toRingHom n x}
  {a : Fin n → kˣ} {b : Fin n → k} {p : Fin n → Polynomial k}
  {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k} {qk : Fin n → Fin n → Fin n → k}

theorem sigmaAlgHom_eq (hs : IsSingleVarSkewPBW h a b p c q0 qk) (i : Fin n) :
    h.sigmaAlgHom i = polyAffineEndo (a i : k) (b i) :=
  hs.1 i

theorem sigmaDerivation_apply_eq (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (i : Fin n) (f : Polynomial k) :
    h.sigmaDerivation i f = polyDividedDiff (a i : k) (b i) (p i) f :=
  hs.2.1 i f

theorem x_mul_X (hs : IsSingleVarSkewPBW h a b p c q0 qk) (i : Fin n) :
    x i * ι Polynomial.X = (a i : k) • (ι Polynomial.X * x i) + b i • x i + ι (p i) := by
  have hmul := h.mul_ι_eq i Polynomial.X
  rw [← h.sigmaAlgHom_apply, ← h.sigmaDerivation_apply] at hmul
  change x i * ι Polynomial.X =
    ι (h.sigmaAlgHom i Polynomial.X) * x i + ι (h.sigmaDerivation i Polynomial.X) at hmul
  rw [hs.sigmaDerivation_apply_eq i, hs.sigmaAlgHom_eq i, polyAffineEndo_X, polyDividedDiff_X,
    map_add, add_mul, map_mul, ← Polynomial.algebraMap_eq, ι.commutes, ι.commutes] at hmul
  simpa [Algebra.smul_def, mul_assoc] using hmul

theorem mul_var_lt (hs : IsSingleVarSkewPBW h a b p c q0 qk) {i j : Fin n} (hij : i < j) :
    x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) + ∑ r : Fin n, qk i j r • x r :=
  hs.2.2 i j hij

theorem mulVarCoeff_lt (hs : IsSingleVarSkewPBW h a b p c q0 qk) {i j : Fin n} (hij : i < j) :
    h.mulVarCoeff i j = Polynomial.C (c i j : k) := by
  have hrel : x j * x i - ι.toRingHom (Polynomial.C (c i j : k)) * (x i * x j) =
      ι.toRingHom (Polynomial.C (q0 i j)) +
        ∑ r : Fin n, ι.toRingHom (Polynomial.C (qk i j r)) * x r := by
    change x j * x i - ι (Polynomial.C (c i j : k)) * (x i * x j) = _
    have hCi : ∀ r : k, ι (Polynomial.C r) = algebraMap k A r := fun r ↦ by
      rw [← Polynomial.algebraMap_eq, ι.commutes]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hCi]
    rw [hs.mul_var_lt hij]
    simp only [Algebra.smul_def]
    abel
  exact (h.eq_mulVarCoeff_of_le hij.le hrel).symm

theorem finiteType (hs : IsSingleVarSkewPBW h a b p c q0 qk) : Algebra.FiniteType k A :=
  let _ := hs
  h.finiteType_of_polynomial

end Basic

section Field

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
  {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
  {h : IsSkewPBWExtension ι.toRingHom n x}
  {a : Fin n → kˣ} {b : Fin n → k} {p : Fin n → Polynomial k}
  {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k} {qk : Fin n → Fin n → Fin n → k}

theorem mulVarCoeff_mem_range (hs : IsSingleVarSkewPBW h a b p c q0 qk) (i j : Fin n) :
    h.mulVarCoeff i j ∈ Set.range (algebraMap k (Polynomial k)) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨(c i j : k), by rw [Polynomial.algebraMap_eq, hs.mulVarCoeff_lt hij]⟩
  · exact ⟨1, by rw [map_one, h.mulVarCoeff_diag]⟩
  · have hmul := h.mulVarCoeff_mul_eq_one_of_lt hji
    rw [hs.mulVarCoeff_lt hji] at hmul
    have heq : h.mulVarCoeff i j = Polynomial.C (((c j i)⁻¹ : kˣ) : k) := by
      have hm : (Polynomial.C (c j i : k) * Polynomial.C (((c j i)⁻¹ : kˣ) : k)) = 1 := by
        rw [← map_mul]; simp
      calc h.mulVarCoeff i j = (h.mulVarCoeff i j * Polynomial.C (c j i : k)) *
            Polynomial.C (((c j i)⁻¹ : kˣ) : k) := by
              rw [mul_assoc, hm, mul_one]
        _ = Polynomial.C (((c j i)⁻¹ : kˣ) : k) := by rw [hmul, one_mul]
    exact ⟨(((c j i)⁻¹ : kˣ) : k), by rw [Polynomial.algebraMap_eq, heq]⟩

theorem gkDim_eq (hs : IsSingleVarSkewPBW h a b p c q0 qk) :
    Algebra.gkDim k A = ((n + 1 : ℕ) : EReal) := by
  refine h.gkDim_eq_of_polynomial (fun i ↦ ?_) (hs.mulVarCoeff_mem_range)
  rw [hs.sigmaAlgHom_eq i, polyAffineEndo_X]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))

end Field

end IsSingleVarSkewPBW

end SingleVarPBW

section TwoVarPBW

/-- General skew PBW relations over `k[t₁, t₂]` prior to the Section 4.1 Leibniz reduction. -/
def IsTwoVarSkewPBWGeneral {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → Fin 2 → Fin 2 → k) (b : Fin n → Fin 2 → k)
    (p : Fin n → MvPolynomial (Fin 2) k)
    (c : Fin n → Fin n → MvPolynomial (Fin 2) k)
    (q0 : Fin n → Fin n → MvPolynomial (Fin 2) k)
    (qk : Fin n → Fin n → Fin n → MvPolynomial (Fin 2) k) : Prop :=
  (∀ (i : Fin n) (j : Fin 2),
    h.sigmaAlgHom i (MvPolynomial.X j) =
      MvPolynomial.C (a i j 0) * MvPolynomial.X 0 +
        MvPolynomial.C (a i j 1) * MvPolynomial.X 1 + MvPolynomial.C (b i j)) ∧
  (∀ (i : Fin n) (j : Fin 2), h.sigmaDerivation i (MvPolynomial.X j) = p i) ∧
  (∀ i j : Fin n, i < j →
    x j * x i = ι (c i j) * (x i * x j) + ι (q0 i j) + ∑ r : Fin n, ι (qk i j r) * x r)

theorem isTwoVarSkewPBWGeneral_def {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → Fin 2 → Fin 2 → k) (b : Fin n → Fin 2 → k)
    (p : Fin n → MvPolynomial (Fin 2) k)
    (c : Fin n → Fin n → MvPolynomial (Fin 2) k)
    (q0 : Fin n → Fin n → MvPolynomial (Fin 2) k)
    (qk : Fin n → Fin n → Fin n → MvPolynomial (Fin 2) k) :
    IsTwoVarSkewPBWGeneral h a b p c q0 qk =
      ((∀ (i : Fin n) (j : Fin 2),
        h.sigmaAlgHom i (MvPolynomial.X j) =
          MvPolynomial.C (a i j 0) * MvPolynomial.X 0 +
            MvPolynomial.C (a i j 1) * MvPolynomial.X 1 + MvPolynomial.C (b i j)) ∧
       (∀ (i : Fin n) (j : Fin 2), h.sigmaDerivation i (MvPolynomial.X j) = p i) ∧
       (∀ i j : Fin n, i < j →
         x j * x i = ι (c i j) * (x i * x j) + ι (q0 i j) + ∑ r : Fin n, ι (qk i j r) * x r)) := by
  rfl

theorem isTwoVarSkewPBWGeneral_iff {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → Fin 2 → Fin 2 → k) (b : Fin n → Fin 2 → k)
    (p : Fin n → MvPolynomial (Fin 2) k)
    (c : Fin n → Fin n → MvPolynomial (Fin 2) k)
    (q0 : Fin n → Fin n → MvPolynomial (Fin 2) k)
    (qk : Fin n → Fin n → Fin n → MvPolynomial (Fin 2) k) :
    IsTwoVarSkewPBWGeneral h a b p c q0 qk ↔
      (∀ (i : Fin n) (j : Fin 2),
        h.sigmaAlgHom i (MvPolynomial.X j) =
          MvPolynomial.C (a i j 0) * MvPolynomial.X 0 +
            MvPolynomial.C (a i j 1) * MvPolynomial.X 1 + MvPolynomial.C (b i j)) ∧
      (∀ (i : Fin n) (j : Fin 2), h.sigmaDerivation i (MvPolynomial.X j) = p i) ∧
      (∀ i j : Fin n, i < j →
        x j * x i = ι (c i j) * (x i * x j) + ι (q0 i j) + ∑ r : Fin n, ι (qk i j r) * x r) := by
  exact Iff.rfl

/-- Reduced skew PBW relations over `k[t₁, t₂]` (`a_{ijl} = 0` off-diagonal and scalar
`p_i, c_{i,j}, q_{i,j}^{(r)} ∈ k`). -/
def IsTwoVarSkewPBW {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → Fin 2 → kˣ) (b : Fin n → Fin 2 → k) (p : Fin n → k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) : Prop :=
  (∀ (i : Fin n) (j : Fin 2),
    h.sigmaAlgHom i (MvPolynomial.X j) =
      MvPolynomial.C (a i j : k) * MvPolynomial.X j + MvPolynomial.C (b i j)) ∧
  (∀ (i : Fin n) (j : Fin 2), h.sigmaDerivation i (MvPolynomial.X j) = MvPolynomial.C (p i)) ∧
  (∀ i j : Fin n, i < j →
    x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) + ∑ r : Fin n, qk i j r • x r)

theorem isTwoVarSkewPBW_def {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → Fin 2 → kˣ) (b : Fin n → Fin 2 → k) (p : Fin n → k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    IsTwoVarSkewPBW h a b p c q0 qk =
      ((∀ (i : Fin n) (j : Fin 2),
        h.sigmaAlgHom i (MvPolynomial.X j) =
          MvPolynomial.C (a i j : k) * MvPolynomial.X j + MvPolynomial.C (b i j)) ∧
       (∀ (i : Fin n) (j : Fin 2), h.sigmaDerivation i (MvPolynomial.X j) = MvPolynomial.C (p i)) ∧
       (∀ i j : Fin n, i < j →
         x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) +
           ∑ r : Fin n, qk i j r • x r)) := by
  rfl

theorem isTwoVarSkewPBW_iff {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → Fin 2 → kˣ) (b : Fin n → Fin 2 → k) (p : Fin n → k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    IsTwoVarSkewPBW h a b p c q0 qk ↔
      (∀ (i : Fin n) (j : Fin 2),
        h.sigmaAlgHom i (MvPolynomial.X j) =
          MvPolynomial.C (a i j : k) * MvPolynomial.X j + MvPolynomial.C (b i j)) ∧
      (∀ (i : Fin n) (j : Fin 2), h.sigmaDerivation i (MvPolynomial.X j) = MvPolynomial.C (p i)) ∧
      (∀ i j : Fin n, i < j →
        x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) +
          ∑ r : Fin n, qk i j r • x r) := Iff.rfl

/-- Construct `IsTwoVarSkewPBW` directly from generator commutation relations on `X 0`, `X 1`,
and `x_j * x_i` (`i < j`). -/
theorem isTwoVarSkewPBW_of_generators {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (a : Fin n → Fin 2 → kˣ) (b : Fin n → Fin 2 → k) (p : Fin n → k)
    (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k)
    (hX : ∀ (i : Fin n) (j : Fin 2),
      x i * ι (MvPolynomial.X j) = (a i j : k) • (ι (MvPolynomial.X j) * x i) + b i j • x i +
        algebraMap k A (p i))
    (hxx : ∀ i j : Fin n, i < j →
      x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) +
        ∑ r : Fin n, qk i j r • x r) :
    IsTwoVarSkewPBW h a b p c q0 qk := by
  have hCi : ∀ r : k, ι (MvPolynomial.C r) = algebraMap k A r := fun r ↦ by
    rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  have hrel : ∀ (i : Fin n) (j : Fin 2),
      x i * ι.toRingHom (MvPolynomial.X j) =
        ι.toRingHom (MvPolynomial.C (a i j : k) * MvPolynomial.X j + MvPolynomial.C (b i j)) * x i +
          ι.toRingHom (MvPolynomial.C (p i)) := fun i j ↦ by
    change x i * ι (MvPolynomial.X j) = _
    rw [hX i j]
    change (a i j : k) • (ι (MvPolynomial.X j) * x i) + b i j • x i + algebraMap k A (p i) =
      ι (MvPolynomial.C (a i j : k) * MvPolynomial.X j + MvPolynomial.C (b i j)) * x i +
        ι (MvPolynomial.C (p i))
    rw [map_add, add_mul, map_mul, hCi, hCi, hCi, Algebra.smul_def, Algebra.smul_def, mul_assoc]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, hxx⟩
  · rw [h.sigmaAlgHom_apply]
    exact ((h.mul_coeff_unique i (hrel i j)).1).symm
  · rw [h.sigmaDerivation_apply]
    exact ((h.mul_coeff_unique i (hrel i j)).2).symm

namespace IsTwoVarSkewPBW

section Basic

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
  {h : IsSkewPBWExtension ι.toRingHom n x}
  {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k} {p : Fin n → k}
  {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k} {qk : Fin n → Fin n → Fin n → k}

theorem sigmaAlgHom_X (hs : IsTwoVarSkewPBW h a b p c q0 qk) (i : Fin n) (j : Fin 2) :
    h.sigmaAlgHom i (MvPolynomial.X j) =
      MvPolynomial.C (a i j : k) * MvPolynomial.X j + MvPolynomial.C (b i j) :=
  hs.1 i j

theorem sigmaAlgHom_eq (hs : IsTwoVarSkewPBW h a b p c q0 qk) (i : Fin n) :
    h.sigmaAlgHom i = mv2DiagAffineEndo (a i 0 : k) (b i 0) (a i 1 : k) (b i 1) := by
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j <;> simp [hs.sigmaAlgHom_X]

theorem sigmaDerivation_X (hs : IsTwoVarSkewPBW h a b p c q0 qk) (i : Fin n) (j : Fin 2) :
    h.sigmaDerivation i (MvPolynomial.X j) = MvPolynomial.C (p i) :=
  hs.2.1 i j

theorem x_mul_X (hs : IsTwoVarSkewPBW h a b p c q0 qk) (i : Fin n) (j : Fin 2) :
    x i * ι (MvPolynomial.X j) =
      (a i j : k) • (ι (MvPolynomial.X j) * x i) + b i j • x i + algebraMap k A (p i) := by
  have hmul := h.mul_ι_eq i (MvPolynomial.X j)
  rw [← h.sigmaAlgHom_apply, ← h.sigmaDerivation_apply] at hmul
  change x i * ι (MvPolynomial.X j) =
    ι (h.sigmaAlgHom i (MvPolynomial.X j)) * x i +
      ι (h.sigmaDerivation i (MvPolynomial.X j)) at hmul
  rw [hs.sigmaAlgHom_X i j, hs.sigmaDerivation_X i j, map_add, add_mul, map_mul,
    ← MvPolynomial.algebraMap_eq, ι.commutes, ι.commutes, ι.commutes] at hmul
  simpa [Algebra.smul_def, mul_assoc] using hmul

theorem mul_var_lt (hs : IsTwoVarSkewPBW h a b p c q0 qk) {i j : Fin n} (hij : i < j) :
    x j * x i = (c i j : k) • (x i * x j) + algebraMap k A (q0 i j) + ∑ r : Fin n, qk i j r • x r :=
  hs.2.2 i j hij

theorem mulVarCoeff_lt (hs : IsTwoVarSkewPBW h a b p c q0 qk) {i j : Fin n} (hij : i < j) :
    h.mulVarCoeff i j = MvPolynomial.C (c i j : k) := by
  have hCi : ∀ r : k, ι (MvPolynomial.C r) = algebraMap k A r := fun r ↦ by
    rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  have hrel : x j * x i - ι.toRingHom (MvPolynomial.C (c i j : k)) * (x i * x j) =
      ι.toRingHom (MvPolynomial.C (q0 i j)) +
        ∑ r : Fin n, ι.toRingHom (MvPolynomial.C (qk i j r)) * x r := by
    change x j * x i - ι (MvPolynomial.C (c i j : k)) * (x i * x j) = _
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hCi]
    rw [hs.mul_var_lt hij]
    simp only [Algebra.smul_def]
    abel
  exact (h.eq_mulVarCoeff_of_le hij.le hrel).symm

theorem toGeneral (hs : IsTwoVarSkewPBW h a b p c q0 qk) :
    IsTwoVarSkewPBWGeneral h
      (fun i j l ↦ if j = l then (a i j : k) else 0)
      b
      (fun i ↦ MvPolynomial.C (p i))
      (fun i j ↦ MvPolynomial.C (c i j : k))
      (fun i j ↦ MvPolynomial.C (q0 i j))
      (fun i j r ↦ MvPolynomial.C (qk i j r)) := by
  refine ⟨fun i j ↦ ?_, hs.2.1, fun i j hij ↦ ?_⟩
  · fin_cases j <;> simp [hs.sigmaAlgHom_X]
  · have hCi : ∀ r : k, ι (MvPolynomial.C r) = algebraMap k A r := fun r ↦ by
      rw [← MvPolynomial.algebraMap_eq, ι.commutes]
    rw [hs.mul_var_lt hij]
    simp only [hCi, Algebra.smul_def]

theorem finiteType (hs : IsTwoVarSkewPBW h a b p c q0 qk) : Algebra.FiniteType k A :=
  let _ := hs
  h.finiteType_of_mvPolynomial

end Basic

section Field

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
  {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
  {h : IsSkewPBWExtension ι.toRingHom n x}
  {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k} {p : Fin n → k}
  {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k} {qk : Fin n → Fin n → Fin n → k}

theorem mulVarCoeff_mem_range (hs : IsTwoVarSkewPBW h a b p c q0 qk) (i j : Fin n) :
    h.mulVarCoeff i j ∈ Set.range (algebraMap k (MvPolynomial (Fin 2) k)) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨(c i j : k), by rw [MvPolynomial.algebraMap_eq, hs.mulVarCoeff_lt hij]⟩
  · exact ⟨1, by rw [map_one, h.mulVarCoeff_diag]⟩
  · have hmul := h.mulVarCoeff_mul_eq_one_of_lt hji
    rw [hs.mulVarCoeff_lt hji] at hmul
    have heq : h.mulVarCoeff i j = MvPolynomial.C (((c j i)⁻¹ : kˣ) : k) := by
      have hm : (MvPolynomial.C (c j i : k) * MvPolynomial.C (((c j i)⁻¹ : kˣ) : k) :
          MvPolynomial (Fin 2) k) = 1 := by
        rw [← map_mul]; simp
      calc h.mulVarCoeff i j = (h.mulVarCoeff i j * MvPolynomial.C (c j i : k)) *
            MvPolynomial.C (((c j i)⁻¹ : kˣ) : k) := by
              rw [mul_assoc, hm, mul_one]
        _ = MvPolynomial.C (((c j i)⁻¹ : kˣ) : k) := by rw [hmul, one_mul]
    exact ⟨(((c j i)⁻¹ : kˣ) : k), by rw [MvPolynomial.algebraMap_eq, heq]⟩

theorem gkDim_eq (hs : IsTwoVarSkewPBW h a b p c q0 qk) :
    Algebra.gkDim k A = ((n + 2 : ℕ) : EReal) := by
  refine (h.gkDim_eq_of_mvPolynomial (fun i j ↦ ?_) hs.mulVarCoeff_mem_range).trans ?_
  · rw [hs.sigmaAlgHom_X i j]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · simp [Nat.add_comm 2 n]

end Field

end IsTwoVarSkewPBW

end TwoVarPBW

end Papers.arxiv_2409_18947
