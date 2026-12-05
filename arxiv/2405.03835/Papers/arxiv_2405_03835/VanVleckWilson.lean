module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Elhoucien Elqorachi,
   "Kannappan-Wilson and Van Vleck-Wilson functional equations on semigroups",
   arXiv:2405.03835 (v1), https://arxiv.org/abs/2405.03835,
   DOI: https://doi.org/10.1007/s10474-024-01433-y. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03835.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Van Vleck–Wilson Functional Equations on Semigroups

Formalizes Section 4 (*Van Vleck-Wilson functional equations*, `revised1.tex` lines 445–634) of
Youssef Aserrar and Elhoucien Elqorachi, *Kannappan-Wilson and Van Vleck-Wilson functional
equations on semigroups* (`arXiv:2405.03835v1`, DOI `10.1007/s10474-024-01433-y`), proved
completely under standard Lean axioms.

## Mathematical scope

For a semigroup `S` with involutive `σ : S →ₙ* S`, Subsection 4.1 classifies `IsVanVleckBasicEq`,
proves nonzero solutions are abelian, and shows `IsVanVleckBasicEq σ f f → f = 0`. Subsection 4.2
reduces `IsVanVleckWilsonEq` (`IsCentralDiracSpan`) to `IsSemigroupWilson` or `IsVanVleckBasicEq`,
classifies `IsVanVleckWilsonEq` and `IsVanVleckPointEq`, and constructs multi-Dirac witnesses.

## Main declarations

- `vanVleck_linearDependent_of_apply_mul_eq_sub`
- `vanVleckBasic_classification`, `vanVleckBasic_abelian`, `vanVleckBasic_self_eq_zero`
- `vanVleckWilson_normalized_wilson`, `vanVleckWilson_leftIntegral_eq_smul`
- `vanVleckWilson_classification`, `vanVleckWilson_abelian`
- `vanVleckPoint_classification`, `vanVleckPoint_abelian`
- `vanVleckWilson_omitted_singleChar_counterexample`, `vanVleckWilson_witnesses_on_testSemigroup`

## Source correspondence

- Lemma 4.1 (`\label{LV}`, lines 448–459): `vanVleck_linearDependent_of_apply_mul_eq_sub`.
- Theorem 4.2 (`\label{thmV1}`, lines 461–554): `vanVleckBasic_classification`,
  `vanVleckBasic_abelian`.
- Remark 4.3 (lines 555–559): `vanVleckBasic_self_eq_zero`.
- Lemma 4.4 (`\label{LVan2}`, lines 563–591): `vanVleckWilson_normalized_wilson`,
  `vanVleckWilson_leftIntegral_eq_smul`.
- Theorem 4.5 (`\label{thmVan2}`, lines 593–621): `vanVleckWilson_classification`,
  `vanVleckWilson_abelian`.
- Corollary 4.6 (lines 624–634, `\eqref{Van3}`): `vanVleckPoint_classification`,
  `vanVleckPoint_abelian`.

## Formalization Notes

In Theorem 4.5 and Corollary 4.6 (lines 624–634, `\eqref{Van3}`) of
`arXiv:2405.03835v1`, the single-character family `f = c m`, `g = (∫ m dμ) (m - m ∘ σ) / 2`
(`c ≠ 0`, `m ≠ m ∘ σ`, `∫ m dμ ≠ 0`) arises when `∫ g dμ = 0` or in single-term subcases of
Case 2(i) without `∫ χ dμ = -∫ (χ ∘ σ) dμ`; see `vanVleckWilson_omitted_singleChar_counterexample`.
-/

public section

namespace Papers.arxiv_2405_03835.KannappanVanVleck

open _root_.MeasureTheory ContinuousLinearMap

private theorem eq_zero_of_mul_eq_zero_left {c x : ℂ} (hc : c ≠ 0) (h : c * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left hc

private theorem exists_apply_ne_zero {S : Type*} {f : S → ℂ} (hf : f ≠ 0) : ∃ x : S, f x ≠ 0 := by
  simpa using Function.ne_iff.mp hf

private theorem mulHom_ne_zero_of_ne_comp {S : Type*} [Mul S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {χ : S →ₙ* ℂ} (hne : χ ≠ χ.comp σ) :
    (∃ x : S, χ x ≠ 0) ∧ ∃ x : S, (χ.comp σ) x ≠ 0 := by
  have h1 : ∃ x : S, χ x ≠ 0 := by by_contra! hz; exact hne (MulHom.ext fun x ↦ by simp [hz])
  obtain ⟨x₀, hx₀⟩ := h1
  exact ⟨⟨x₀, hx₀⟩, ⟨σ x₀, by simpa [MulHom.coe_comp, hσ x₀] using hx₀⟩⟩

private theorem comp_involutive_ne_comp {S : Type*} [Mul S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {χ : S →ₙ* ℂ} (hne : χ ≠ χ.comp σ) :
    χ.comp σ ≠ (χ.comp σ).comp σ := fun heq ↦
  hne (MulHom.ext fun x ↦ by simpa [MulHom.coe_comp, hσ x] using (DFunLike.congr_fun heq x).symm)

private theorem mem_center_map_involutive {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {z : S} (hz : z ∈ Set.center S) : σ z ∈ Set.center S := by
  rw [Semigroup.mem_center_iff] at hz ⊢
  intro x; rw [← hσ x, ← map_mul σ, hz (σ x), map_mul σ, hσ x]

private theorem isAbelian_linear_comb {S : Type*} [Mul S] (σ : S →ₙ* S) (χ : S →ₙ* ℂ)
    (a b : ℂ) : FunctionalEquation.IsAbelian (fun x : S ↦ a * χ x + b * χ (σ x)) := by
  have ha1 :=
    FunctionalEquation.IsAbelian.of_isMultiplicative (FunctionalEquation.isMultiplicative_mulHom χ)
  exact (ha1.smul a).add ((ha1.comp_mulHom σ).smul b)

/-- On any semigroup `S`, if `F, G : S → ℂ` satisfy `F (x * y) = F x * G y - F y * G x` for all
`x, y : S`, then `F` and `G` are linearly dependent over `ℂ`. -/
theorem vanVleck_linearDependent_of_apply_mul_eq_sub {S : Type*} [Semigroup S] {F G : S → ℂ}
    (hFG : ∀ x y : S, F (x * y) = F x * G y - F y * G x) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x : S, a * F x + b * G x = 0 :=
  FunctionalEquation.exists_nontrivial_linear_comb_eq_zero_of_apply_mul_eq_sub two_ne_zero hFG

private theorem vanVleckBasic_parity_relations {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g : S → ℂ} (hvv : IsVanVleckBasicEq σ f g) :
    (∀ x y : S, FunctionalEquation.oddPart f σ (x * y) = f x * g y + f (σ y) * g x) ∧
    (∀ x y : S,
      FunctionalEquation.evenPart f σ (x * y) - FunctionalEquation.evenPart f σ (σ y * x) =
        2 * FunctionalEquation.evenPart f σ x * FunctionalEquation.evenPart g σ y +
          2 * FunctionalEquation.oddPart f σ x * FunctionalEquation.oddPart g σ y) ∧
    (∀ x y : S, FunctionalEquation.evenPart f σ x * FunctionalEquation.evenPart g σ y +
      FunctionalEquation.evenPart f σ y * FunctionalEquation.evenPart g σ x = 0) ∧
    (∀ x y : S, FunctionalEquation.oddPart f σ x * FunctionalEquation.oddPart g σ y =
      FunctionalEquation.oddPart f σ y * FunctionalEquation.oddPart g σ x) := by
  have hodd : ∀ x y : S, FunctionalEquation.oddPart f σ (x * y) = f x * g y + f (σ y) * g x :=
    fun x y ↦ by
      have h1 := hvv x y; have h2 := hvv (σ y) x; rw [← map_mul σ] at h2
      simp only [FunctionalEquation.oddPart_apply]
      field_simp [two_ne_zero]
      linear_combination h1 + h2
  have heven : ∀ x y : S,
      FunctionalEquation.evenPart f σ (x * y) - FunctionalEquation.evenPart f σ (σ y * x) =
        2 * FunctionalEquation.evenPart f σ x * FunctionalEquation.evenPart g σ y +
          2 * FunctionalEquation.oddPart f σ x * FunctionalEquation.oddPart g σ y := fun x y ↦ by
    have hmid :
        FunctionalEquation.evenPart f σ (x * y) - FunctionalEquation.evenPart f σ (σ y * x) =
          f x * g y + f (σ x) * g (σ y) := by
      linear_combination FunctionalEquation.evenPart_add_oddPart two_ne_zero f σ (x * y) -
        FunctionalEquation.evenPart_add_oddPart two_ne_zero f σ (σ y * x) +
        hvv x y - hodd x y + hodd (σ y) x
    rw [hmid, (FunctionalEquation.evenPart_add_oddPart two_ne_zero f σ x).symm,
      (FunctionalEquation.evenPart_sub_oddPart two_ne_zero f σ x).symm,
      (FunctionalEquation.evenPart_add_oddPart two_ne_zero g σ y).symm,
      (FunctionalEquation.evenPart_sub_oddPart two_ne_zero g σ y).symm]; ring
  have hcomb : ∀ x y : S,
      FunctionalEquation.evenPart f σ x * FunctionalEquation.evenPart g σ y +
        FunctionalEquation.evenPart f σ y * FunctionalEquation.evenPart g σ x +
        (FunctionalEquation.oddPart f σ x * FunctionalEquation.oddPart g σ y -
          FunctionalEquation.oddPart f σ y * FunctionalEquation.oddPart g σ x) = 0 := fun x y ↦ by
    have he1 := heven x y; have he2 := heven (σ y) x
    rw [← map_mul σ, FunctionalEquation.evenPart_comp_involutive f hσ (x * y),
      FunctionalEquation.evenPart_comp_involutive f hσ y,
      FunctionalEquation.oddPart_comp_involutive f hσ y] at he2
    exact eq_zero_of_mul_eq_zero_left two_ne_zero (by linear_combination -(he1 + he2))
  have hcombσ : ∀ x y : S,
      FunctionalEquation.evenPart f σ x * FunctionalEquation.evenPart g σ y +
        FunctionalEquation.evenPart f σ y * FunctionalEquation.evenPart g σ x -
        (FunctionalEquation.oddPart f σ x * FunctionalEquation.oddPart g σ y -
          FunctionalEquation.oddPart f σ y * FunctionalEquation.oddPart g σ x) = 0 := fun x y ↦ by
    have hc2 := hcomb (σ x) y
    rw [FunctionalEquation.evenPart_comp_involutive f hσ x,
      FunctionalEquation.evenPart_comp_involutive g hσ x,
      FunctionalEquation.oddPart_comp_involutive f hσ x,
      FunctionalEquation.oddPart_comp_involutive g hσ x] at hc2
    linear_combination hc2
  exact ⟨hodd, heven, fun x y ↦ eq_zero_of_mul_eq_zero_left two_ne_zero
      (by linear_combination hcomb x y + hcombσ x y),
    fun x y ↦ sub_eq_zero.mp (eq_zero_of_mul_eq_zero_left two_ne_zero
      (by linear_combination hcomb x y - hcombσ x y))⟩

/-- Complete two-way classification of `IsVanVleckBasicEq σ f g` on a semigroup `S` with an
involutive automorphism `σ : S →ₙ* S` and `g ≠ 0`: either `f = 0`, or `f = c • χ` and
`g = (χ - χ ∘ σ) / 2` for `χ : S →ₙ* ℂ` with `χ ≠ χ.comp σ` and `c ≠ 0`. -/
theorem vanVleckBasic_classification {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g : S → ℂ} (hg_ne : g ≠ 0) :
    IsVanVleckBasicEq σ f g ↔
      f = 0 ∨ ∃ (χ : S →ₙ* ℂ) (c : ℂ), c ≠ 0 ∧ χ ≠ χ.comp σ ∧
        (∀ x, f x = c * χ x) ∧ ∀ x, g x = (χ x - χ (σ x)) / 2 := by
  constructor
  · intro hvv
    by_cases hf_ne : f = 0
    · exact Or.inl hf_ne
    obtain ⟨hodd, heven, heven_sep, hodd_prop⟩ := vanVleckBasic_parity_relations hσ hvv
    rcases FunctionalEquation.eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero
        two_ne_zero heven_sep with hfe0 | hge0
    · exfalso
      have hf_eq_odd : ∀ x : S, f x = FunctionalEquation.oddPart f σ x := fun x ↦ by
        have hx := FunctionalEquation.evenPart_add_oddPart two_ne_zero f σ x
        rw [congrFun hfe0 x, Pi.zero_apply, zero_add] at hx; exact hx.symm
      have hf_odd : ∀ x : S, f (σ x) = -f x := fun x ↦ by
        rw [hf_eq_odd (σ x), hf_eq_odd x, FunctionalEquation.oddPart_comp_involutive f hσ x]
      obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hf_ne
      have hg_even : ∀ x : S, g (σ x) = g x := fun x ↦ by
        have hexy := heven x₀ x
        simp only [congrFun hfe0 _, Pi.zero_apply, sub_self, mul_zero, zero_mul, zero_add,
          ← hf_eq_odd x₀, FunctionalEquation.oddPart_apply] at hexy
        have hgo : (g x - g (σ x)) / 2 = 0 :=
          eq_zero_of_mul_eq_zero_left (mul_ne_zero two_ne_zero hx₀) (by linear_combination -hexy)
        linear_combination -2 * hgo
      obtain ⟨a, b, hab, hlin⟩ := vanVleck_linearDependent_of_apply_mul_eq_sub (F := f) (G := g)
        fun x y ↦ by
          have ho := hodd x y; rw [← hf_eq_odd (x * y), hf_odd y] at ho; linear_combination ho
      have hpar := FunctionalEquation.eq_zero_of_even_eq_odd two_ne_zero (σ := σ)
        (f := fun x ↦ b * g x) (g := fun x ↦ -a * f x)
        (fun x ↦ by rw [hg_even x]) (fun x ↦ by rw [hf_odd x]; ring)
        (fun x ↦ by linear_combination hlin x)
      rcases hab with ha | hb
      · exact hf_ne (funext fun x ↦
          eq_zero_of_mul_eq_zero_left (neg_ne_zero.mpr ha) (congrFun hpar.2 x))
      · exact hg_ne (funext fun x ↦ eq_zero_of_mul_eq_zero_left hb (congrFun hpar.1 x))
    · have hg_eq_odd : ∀ x : S, g x = FunctionalEquation.oddPart g σ x := fun x ↦ by
        have hx := FunctionalEquation.evenPart_add_oddPart two_ne_zero g σ x
        rw [congrFun hge0 x, Pi.zero_apply, zero_add] at hx; exact hx.symm
      have hg_odd : ∀ x : S, g (σ x) = -g x := fun x ↦ by
        rw [hg_eq_odd (σ x), hg_eq_odd x, FunctionalEquation.oddPart_comp_involutive g hσ x]
      obtain ⟨c₀, hc₀⟩ := FunctionalEquation.exists_eq_smul_of_mul_eq_mul
        (f := g) (g := FunctionalEquation.oddPart f σ) hg_ne fun x y ↦ by
          rw [hg_eq_odd x, hg_eq_odd y, hodd_prop x y]; ring
      have hv8 : ∀ x y : S, c₀ * g (x * σ y) = f y * g x - f x * g y := fun x y ↦ by
        have h : c₀ * g (x * σ y) = f x * g (σ y) + f (σ (σ y)) * g x := by
          rw [← hc₀ (x * σ y), hodd x (σ y)]
        rw [hσ y, hg_odd y] at h; linear_combination h
      have hc₀_ne : c₀ ≠ 0 := fun hc₀0 ↦ by
        have hf_even : ∀ x : S, f (σ x) = f x := fun x ↦ by
          have hx : (f x - f (σ x)) / 2 = 0 := by simpa [hc₀0] using hc₀ x
          linear_combination -2 * hx
        obtain ⟨d, hd⟩ := FunctionalEquation.exists_eq_smul_of_mul_eq_mul (f := g) (g := f) hg_ne
          fun x y ↦ by have h := hv8 x y; rw [hc₀0, zero_mul] at h; linear_combination -h
        exact hf_ne (FunctionalEquation.eq_zero_of_even_eq_odd two_ne_zero (σ := σ)
          (f := f) (g := fun x ↦ d * g x) hf_even (fun x ↦ by rw [hg_odd x]; ring) hd).1
      let k : S → ℂ := fun x ↦ f x / c₀
      have hk_eq : ∀ x y : S, g (x * σ y) = g x * k y - g y * k x := fun x y ↦ by
        dsimp only [k]; field_simp [hc₀_ne]; linear_combination hv8 x y
      rcases (FunctionalEquation.odd_sineSubtraction_classification
          two_ne_zero hσ hg_ne hg_odd).mp hk_eq
        with ⟨χ, α₁, α₂, hχne, _, hg_form, hk_form⟩ | ⟨χ, d, hχσ, hg_sp, hk_form⟩
      · have hf_form0 : ∀ x : S,
            f x = c₀ * ((χ x + χ (σ x)) / 2 + α₂ * (χ x - χ (σ x)) / 2) := fun x ↦ by
          have hkx := hk_form x; dsimp only [k] at hkx
          field_simp [hc₀_ne] at hkx ⊢; linear_combination hkx
        have hdiff_ne : ∃ z₀ : S, χ z₀ - χ (σ z₀) ≠ 0 := by
          by_contra! hall; exact hχne (MulHom.ext fun z ↦ sub_eq_zero.mp (hall z))
        obtain ⟨z₀, hz₀⟩ := hdiff_ne
        have hα₂_eq : α₂ = 2 * α₁ := by
          have hoz := hc₀ z₀
          rw [FunctionalEquation.oddPart_apply, hf_form0 z₀, hf_form0 (σ z₀), hσ z₀,
            hg_form z₀] at hoz
          exact sub_eq_zero.mp (eq_zero_of_mul_eq_zero_left (mul_ne_zero hc₀_ne hz₀)
            (by linear_combination 2 * hoz))
        have hf_form : ∀ x : S,
            f x = c₀ * ((1 / 2 + α₁) * χ x + (1 / 2 - α₁) * χ (σ x)) := fun x ↦ by
          rw [hf_form0 x, hα₂_eq]; ring
        have hchar_eq : ∀ x : S,
            (1 / 2 + α₁) * χ x + (-(1 / 2 - α₁)) * (χ.comp σ) x =
              (2 * α₁ * (1 / 2 + α₁)) * χ x + (2 * α₁ * (1 / 2 - α₁)) * (χ.comp σ) x := fun x ↦ by
          have hxz := hvv x z₀
          rw [hf_form (x * z₀), hf_form (σ z₀ * x), hf_form x, hg_form z₀,
            map_mul χ, map_mul σ, map_mul χ, map_mul χ, map_mul σ, hσ z₀, map_mul χ] at hxz
          have hsub : ((1 / 2 + α₁) * χ x + (-(1 / 2 - α₁)) * χ (σ x)) -
              ((2 * α₁ * (1 / 2 + α₁)) * χ x + (2 * α₁ * (1 / 2 - α₁)) * χ (σ x)) = 0 :=
            eq_zero_of_mul_eq_zero_left (mul_ne_zero hc₀_ne hz₀) (by linear_combination hxz)
          simpa [MulHom.coe_comp] using sub_eq_zero.mp hsub
        obtain ⟨hχ1, hχ2⟩ := mulHom_ne_zero_of_ne_comp hσ hχne
        obtain ⟨hc1, _⟩ := (MulHom.smul_add_smul_eq_iff hχne hχ1 hχ2).mp hchar_eq
        by_cases ha : (1 : ℂ) / 2 + α₁ = 0
        · have hα₁_val : α₁ = -1 / 2 := by linear_combination ha
          exact Or.inr ⟨χ.comp σ, c₀, hc₀_ne, comp_involutive_ne_comp hσ hχne,
            fun x ↦ by
              rw [hf_form x, hα₁_val]; simp only [MulHom.coe_comp, Function.comp_def]; ring,
            fun x ↦ by
              rw [hg_form x, hα₁_val]; simp only [MulHom.coe_comp, Function.comp_def, hσ x]; ring⟩
        · have h2a : 2 * α₁ - 1 = 0 := eq_zero_of_mul_eq_zero_left ha (by linear_combination -hc1)
          have hα₁_val : α₁ = 1 / 2 := by linear_combination (1 / 2 : ℂ) * h2a
          exact Or.inr ⟨χ, c₀, hc₀_ne, hχne, fun x ↦ by rw [hf_form x, hα₁_val]; ring,
            fun x ↦ by rw [hg_form x, hα₁_val]; ring⟩
      · exfalso
        have hχinv : ∀ x : S, χ (σ x) = χ x := fun x ↦ DFunLike.congr_fun hχσ x
        have hf_form : ∀ x : S, f x = c₀ * (χ x + d * g x) := fun x ↦ by
          have hkx := hk_form x; dsimp only [k] at hkx
          field_simp [hc₀_ne] at hkx; linear_combination hkx
        obtain ⟨y₀, hy₀⟩ := exists_apply_ne_zero hg_ne
        have hd_one : d = 1 := by
          have hoy := hc₀ y₀
          rw [FunctionalEquation.oddPart_apply, hf_form y₀, hf_form (σ y₀), hχinv y₀,
            hg_odd y₀] at hoy
          exact sub_eq_zero.mp (eq_zero_of_mul_eq_zero_left (mul_ne_zero hc₀_ne hy₀)
            (by linear_combination hoy))
        have hyy := hvv y₀ y₀
        rw [hf_form (y₀ * y₀), hf_form (σ y₀ * y₀), hf_form y₀, hd_one, one_mul,
          map_mul χ, map_mul χ, hg_sp y₀ y₀, hg_sp (σ y₀) y₀, hχinv y₀, hg_odd y₀] at hyy
        exact hy₀ (mul_self_eq_zero.mp (eq_zero_of_mul_eq_zero_left
          (mul_ne_zero two_ne_zero hc₀_ne) (by linear_combination -hyy)))
  · rintro (rfl | ⟨χ, c, _, _, hf, hg⟩) x y
    · simp
    · rw [hf (x * y), hf (σ y * x), hf x, hg y, map_mul χ, map_mul χ]; field_simp [two_ne_zero]

/-- Every nonzero solution pair `(f, g)` of `IsVanVleckBasicEq σ f g` on a semigroup `S` with
involutive automorphism `σ : S →ₙ* S` consists of abelian functions. -/
theorem vanVleckBasic_abelian {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g : S → ℂ} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hvv : IsVanVleckBasicEq σ f g) :
    FunctionalEquation.IsAbelian f ∧ FunctionalEquation.IsAbelian g := by
  rcases (vanVleckBasic_classification hσ hg_ne).mp hvv with rfl | ⟨χ, c, _, _, hf, hg⟩
  · exact False.elim (hf_ne rfl)
  · exact ⟨(show f = fun x ↦ c * χ x + 0 * χ (σ x) from funext fun x ↦ by rw [hf x]; ring) ▸
        isAbelian_linear_comb σ χ c 0,
      (show g = fun x ↦ (2 : ℂ)⁻¹ * χ x + (-(2 : ℂ)⁻¹) * χ (σ x) from funext fun x ↦ by
        rw [hg x]; ring) ▸ isAbelian_linear_comb σ χ (2 : ℂ)⁻¹ (-(2 : ℂ)⁻¹)⟩

/-- The identically zero map is the only function `f : S → ℂ` satisfying `IsVanVleckBasicEq σ f f`
on a semigroup `S` with an involutive automorphism `σ : S →ₙ* S`. -/
theorem vanVleckBasic_self_eq_zero {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f : S → ℂ} (hvv : IsVanVleckBasicEq σ f f) : f = 0 := by
  by_contra hf_ne
  rcases (vanVleckBasic_classification hσ hf_ne).mp hvv with rfl | ⟨χ, c, _, hχne, hf1, hf2⟩
  · exact hf_ne rfl
  · obtain ⟨hχ1, hχ2⟩ := mulHom_ne_zero_of_ne_comp hσ hχne
    have hcomb : ∀ x : S, (2 * c - 1) * χ x + (1 : ℂ) * (χ.comp σ) x = 0 := fun x ↦ by
      have heq : c * χ x = (χ x - χ (σ x)) / 2 := (hf1 x).symm.trans (hf2 x)
      simp only [MulHom.coe_comp, Function.comp_def]; linear_combination 2 * heq
    exact one_ne_zero (((MulHom.smul_add_smul_eq_zero_iff hχne hχ1 hχ2).mp hcomb).2)

private theorem vanVleckWilson_leftIntegral_ne_zero {S : Type*} [Mul S] [MeasurableSpace S]
    {σ : S → S} {μ : ComplexMeasure S} {f g : S → ℂ} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hvv : IsVanVleckWilsonEq σ μ f g) :
    (fun x : S ↦ ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]) ≠ 0 := fun hh0 ↦ by
  obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hf_ne; obtain ⟨y₀, hy₀⟩ := exists_apply_ne_zero hg_ne
  have hxy := hvv x₀ y₀
  have h1 : (∫ᵛ t, f (x₀ * y₀ * t) ∂[mul ℝ ℂ; μ]) = 0 := congrFun hh0 (x₀ * y₀)
  have h2 : (∫ᵛ t, f (σ y₀ * x₀ * t) ∂[mul ℝ ℂ; μ]) = 0 := congrFun hh0 (σ y₀ * x₀)
  rw [h1, h2, sub_self] at hxy; exact mul_ne_zero (mul_ne_zero two_ne_zero hx₀) hy₀ hxy.symm

private theorem vanVleckWilson_bilinear_integral_id {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hvv : IsVanVleckWilsonEq σ μ f g) (x y : S) :
    ((∫ᵛ t, f (x * y * t) ∂[mul ℝ ℂ; μ]) + (∫ᵛ t, f (σ y * x * t) ∂[mul ℝ ℂ; μ])) *
        (∫ᵛ s, g s ∂[mul ℝ ℂ; μ]) =
      (∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]) *
        ((∫ᵛ s, g (y * s) ∂[mul ℝ ℂ; μ]) - (∫ᵛ s, g (y * σ s) ∂[mul ℝ ℂ; μ])) := by
  let h : S → ℂ := fun u ↦ ∫ᵛ k, f (u * k) ∂[mul ℝ ℂ; μ]
  have hcenter : ∀ t ∈ Set.center S, ∀ s ∈ Set.center S,
      (f (x * y * t) + f (σ y * x * t)) * g s = f (x * t) * (g (y * s) - g (y * σ s)) := by
    intro t ht s hs
    have hσs : σ s ∈ Set.center S := mem_center_map_involutive hσ hs
    rw [Semigroup.mem_center_iff] at ht hs hσs
    have e1 : h (x * y * t * s) - h (σ s * (x * y * t)) = 2 * f (x * y * t) * g s :=
      hvv (x * y * t) s
    have e2 : h (σ y * x * t * s) - h (σ s * (σ y * x * t)) = 2 * f (σ y * x * t) * g s :=
      hvv (σ y * x * t) s
    have e3 : h (x * t * (y * s)) - h (σ (y * s) * (x * t)) = 2 * f (x * t) * g (y * s) :=
      hvv (x * t) (y * s)
    have e4 : h (x * t * (y * σ s)) - h (σ (y * σ s) * (x * t)) = 2 * f (x * t) * g (y * σ s) :=
      hvv (x * t) (y * σ s)
    rw [show x * t * (y * s) = x * y * t * s by
          rw [← mul_assoc (x * t) y s, mul_assoc x t y, ← ht y, ← mul_assoc x y t],
        show σ (y * s) * (x * t) = σ s * (σ y * x * t) by
          rw [map_mul σ, hσs (σ y)]; simp only [mul_assoc]] at e3
    rw [show x * t * (y * σ s) = σ s * (x * y * t) by
          rw [← mul_assoc (x * t) y (σ s), mul_assoc x t y, ← ht y, ← mul_assoc x y t,
            hσs (x * y * t)],
        show σ (y * σ s) * (x * t) = σ y * x * t * s by
          rw [map_mul σ, hσ s, mul_assoc (σ y) s (x * t), ← hs (x * t)]; simp only [mul_assoc]]
      at e4
    exact mul_left_cancel₀ two_ne_zero (by linear_combination -(e1 + e2) + e3 - e4)
  have hint_t : ∀ s ∈ Set.center S,
      ((∫ᵛ t, f (x * y * t) ∂[mul ℝ ℂ; μ]) + (∫ᵛ t, f (σ y * x * t) ∂[mul ℝ ℂ; μ])) * g s =
        (∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]) * (g (y * s) - g (y * σ s)) := fun s hs ↦ by
    have hc := hμ.integral_congr_center fun t ht ↦ hcenter t ht s hs
    rwa [MeasureTheory.ComplexMeasure.integral_mul_const, hμ.integral_add,
      MeasureTheory.ComplexMeasure.integral_mul_const] at hc
  have hc_s := hμ.integral_congr_center hint_t
  rwa [VectorMeasure.integral_const_mul, VectorMeasure.integral_const_mul, hμ.integral_sub] at hc_s

/-- When `(f, g)` solves `IsVanVleckWilsonEq σ μ f g` with `f ≠ 0`, `g ≠ 0`, and
`∫ᵛ s, g s ∂[mul ℝ ℂ; μ] ≠ 0` for a central Dirac-span complex measure `μ`, the normalized maps
`F x = (∫ᵛ t, f (x * t) ∂μ) / (∫ᵛ s, g s ∂μ)` and
`G₁ x = ((∫ᵛ t, g (x * t) ∂μ) - (∫ᵛ t, g (x * σ t) ∂μ)) / (2 * ∫ᵛ s, g s ∂μ)` are both nonzero
and satisfy `FunctionalEquation.IsSemigroupWilson σ F G₁`. -/
theorem vanVleckWilson_normalized_wilson {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hvv : IsVanVleckWilsonEq σ μ f g)
    (hIg : ∫ᵛ s, g s ∂[mul ℝ ℂ; μ] ≠ 0) :
    let F : S → ℂ := fun x ↦ (∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]) / (∫ᵛ s, g s ∂[mul ℝ ℂ; μ])
    let G₁ : S → ℂ := fun x ↦
      ((∫ᵛ t, g (x * t) ∂[mul ℝ ℂ; μ]) - (∫ᵛ t, g (x * σ t) ∂[mul ℝ ℂ; μ])) /
        (2 * ∫ᵛ s, g s ∂[mul ℝ ℂ; μ])
    F ≠ 0 ∧ G₁ ≠ 0 ∧ FunctionalEquation.IsSemigroupWilson σ F G₁ := by
  intro F G₁
  let h : S → ℂ := fun x ↦ ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]
  let Ig : ℂ := ∫ᵛ s, g s ∂[mul ℝ ℂ; μ]
  have hIg' : Ig ≠ 0 := hIg
  have hh_ne : h ≠ 0 := vanVleckWilson_leftIntegral_ne_zero hf_ne hg_ne hvv
  have hF_ne : F ≠ 0 := fun hF0 ↦ by
    obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hh_ne
    exact hx₀ ((div_eq_zero_iff.mp (congrFun hF0 x₀)).resolve_right hIg')
  have hwilson : FunctionalEquation.IsSemigroupWilson σ F G₁ := fun x y ↦ by
    have hid := vanVleckWilson_bilinear_integral_id hσ hμ hvv x y
    change (h (x * y) + h (σ y * x)) * Ig =
      h x * ((∫ᵛ t, g (y * t) ∂[mul ℝ ℂ; μ]) - (∫ᵛ t, g (y * σ t) ∂[mul ℝ ℂ; μ])) at hid
    change h (x * y) / Ig + h (σ y * x) / Ig =
      2 * (h x / Ig) * (((∫ᵛ t, g (y * t) ∂[mul ℝ ℂ; μ]) -
        (∫ᵛ t, g (y * σ t) ∂[mul ℝ ℂ; μ])) / (2 * Ig))
    field_simp [hIg', two_ne_zero]; linear_combination hid
  have hG₁_ne : G₁ ≠ 0 := fun hG₁0 ↦ by
    have hh_anti : ∀ u v : S, h (u * v) + h (σ v * u) = 0 := fun u v ↦ by
      have hw : h (u * v) / Ig + h (σ v * u) / Ig = 0 := by simpa [hG₁0] using hwilson u v
      rw [← add_div] at hw; exact (div_eq_zero_iff.mp hw).resolve_right hIg'
    have hh_prod : ∀ u v : S, h (u * v) = f u * g v := fun u v ↦
      mul_left_cancel₀ two_ne_zero (by
        have h1 : h (u * v) - h (σ v * u) = 2 * f u * g v := hvv u v
        linear_combination h1 + hh_anti u v)
    have hh_sigma : ∀ u v : S, h (σ v * u) = -(f u * g v) := fun u v ↦ by
      have h2 := hh_anti u v; rw [hh_prod u v] at h2; linear_combination h2
    have hf_prod_zero : ∀ u v : S, f (u * v) = 0 := fun u v ↦ by
      have hcent : ∀ t ∈ Set.center S, f u * (g (v * t) - g (v * σ t)) = 2 * f (u * v) * g t := by
        intro t ht; have hσt : σ t ∈ Set.center S := mem_center_map_involutive hσ ht
        rw [Semigroup.mem_center_iff] at hσt
        have e1 : f u * g (v * t) = f (u * v) * g t := by
          rw [← hh_prod u (v * t), ← mul_assoc, hh_prod (u * v) t]
        have e2 : f u * g (v * σ t) = -(f (u * v) * g t) := by
          rw [← hh_prod u (v * σ t), ← mul_assoc, hσt (u * v), hh_sigma (u * v) t]
        linear_combination e1 - e2
      have hint := hμ.integral_congr_center hcent
      rw [VectorMeasure.integral_const_mul, hμ.integral_sub, VectorMeasure.integral_const_mul]
        at hint
      have hnum0 : (∫ᵛ t, g (v * t) ∂[mul ℝ ℂ; μ]) - (∫ᵛ t, g (v * σ t) ∂[mul ℝ ℂ; μ]) = 0 :=
        (div_eq_zero_iff.mp (congrFun hG₁0 v)).resolve_right (mul_ne_zero two_ne_zero hIg')
      rw [hnum0, mul_zero] at hint
      exact eq_zero_of_mul_eq_zero_left (mul_ne_zero two_ne_zero hIg') (by linear_combination -hint)
    exact hh_ne (funext fun x ↦ by
      dsimp only [h]; simp_rw [hf_prod_zero x]; exact VectorMeasure.integral_zero)
  exact ⟨hF_ne, hG₁_ne, hwilson⟩

/-- When `(f, g)` solves `IsVanVleckWilsonEq σ μ f g` with `f ≠ 0`, `g ≠ 0`, and
`∫ᵛ s, g s ∂[mul ℝ ℂ; μ] = 0` for a central Dirac-span complex measure `μ`, the left-translated
integral `x ↦ ∫ᵛ t, f (x * t) ∂μ` is a nonzero scalar multiple of `f`. -/
theorem vanVleckWilson_leftIntegral_eq_smul {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hvv : IsVanVleckWilsonEq σ μ f g)
    (hIg0 : ∫ᵛ s, g s ∂[mul ℝ ℂ; μ] = 0) :
    ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ x : S, ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ] = c₁ * f x := by
  let h : S → ℂ := fun u ↦ ∫ᵛ t, f (u * t) ∂[mul ℝ ℂ; μ]
  have hh_ne : h ≠ 0 := vanVleckWilson_leftIntegral_ne_zero hf_ne hg_ne hvv
  have hsymm_s : ∀ u : S,
      (∫ᵛ s, h (u * s) ∂[mul ℝ ℂ; μ]) = ∫ᵛ s, h (σ s * u) ∂[mul ℝ ℂ; μ] := fun u ↦ by
    have h1 : ∀ s : S, h (u * s) - h (σ s * u) = 2 * f u * g s := hvv u
    have hint : (∫ᵛ s, h (u * s) - h (σ s * u) ∂[mul ℝ ℂ; μ]) =
        ∫ᵛ s, (2 * f u) * g s ∂[mul ℝ ℂ; μ] := by simp_rw [h1]
    rw [hμ.integral_sub, VectorMeasure.integral_const_mul, hIg0, mul_zero] at hint
    exact sub_eq_zero.mp hint
  have hd1 : ∀ x y : S,
      (∫ᵛ s, h (x * y * s) ∂[mul ℝ ℂ; μ]) - (∫ᵛ s, h (σ y * x * s) ∂[mul ℝ ℂ; μ]) =
        2 * f x * ∫ᵛ s, g (y * s) ∂[mul ℝ ℂ; μ] := fun x y ↦ by
    have hc : ∀ s ∈ Set.center S,
        h (x * y * s) - h (σ s * (σ y * x)) = (2 * f x) * g (y * s) := fun s hs ↦ by
      have hσs : σ s ∈ Set.center S := mem_center_map_involutive hσ hs
      rw [Semigroup.mem_center_iff] at hσs
      have h1 : h (x * (y * s)) - h (σ (y * s) * x) = 2 * f x * g (y * s) := hvv x (y * s)
      rw [← mul_assoc x y s, map_mul σ, hσs (σ y), mul_assoc] at h1; simpa [mul_assoc] using h1
    have hint := hμ.integral_congr_center hc
    rwa [hμ.integral_sub, VectorMeasure.integral_const_mul, ← hsymm_s (σ y * x)] at hint
  have hd2 : ∀ x y : S,
      (∫ᵛ s, h (x * y * s) ∂[mul ℝ ℂ; μ]) - (∫ᵛ s, h (σ y * x * s) ∂[mul ℝ ℂ; μ]) =
        2 * g y * h x := fun x y ↦ by
    have hc : ∀ s ∈ Set.center S,
        h (x * y * s) - h (σ y * x * s) = f (x * s) * (2 * g y) := fun s hs ↦ by
      rw [Semigroup.mem_center_iff] at hs
      have h1 : h (x * s * y) - h (σ y * (x * s)) = 2 * f (x * s) * g y := hvv (x * s) y
      rw [mul_assoc x s y, ← hs y, ← mul_assoc x y s, ← mul_assoc (σ y) x s] at h1
      linear_combination h1
    have hint := hμ.integral_congr_center hc
    rw [hμ.integral_sub, MeasureTheory.ComplexMeasure.integral_mul_const] at hint
    change (∫ᵛ s, h (x * y * s) ∂[mul ℝ ℂ; μ]) - (∫ᵛ s, h (σ y * x * s) ∂[mul ℝ ℂ; μ]) =
      h x * (2 * g y) at hint
    linear_combination hint
  have hbilin : ∀ x y : S, f x * (∫ᵛ s, g (y * s) ∂[mul ℝ ℂ; μ]) = g y * h x := fun x y ↦
    mul_left_cancel₀ two_ne_zero (by linear_combination -(hd1 x y) + hd2 x y)
  obtain ⟨c₁, hc₁⟩ := FunctionalEquation.exists_fun_eq_smul_of_bilinear_mul_eq hg_ne hbilin
  exact ⟨c₁, fun hz ↦ hh_ne (funext fun x ↦ by rw [hc₁ x, hz, zero_mul]; rfl), hc₁⟩

/-- Complete two-way classification of `IsVanVleckWilsonEq σ μ f g` (`g ≠ 0`) for an involutive
automorphism `σ : S →ₙ* S` and a central Dirac-span complex measure `μ`:
1. `f = 0`;
2. `f = c • m` and `g = (∫ m dμ) • ((m - m ∘ σ) / 2)` with `c ≠ 0`, `m ≠ m.comp σ`, `∫ m dμ ≠ 0`;
3. `f = α₁ • χ + α₂ • (χ ∘ σ)` and `g = (∫ χ dμ) • ((χ - χ ∘ σ) / 2)` with `α₁ ≠ 0 ∨ α₂ ≠ 0`,
   `χ ≠ χ.comp σ`, and `∫ χ dμ = -∫ (χ ∘ σ) dμ ≠ 0`. -/
theorem vanVleckWilson_classification {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hg_ne : g ≠ 0) :
    IsVanVleckWilsonEq σ μ f g ↔
      f = 0 ∨
      (∃ (m : S →ₙ* ℂ) (c : ℂ), c ≠ 0 ∧ m ≠ m.comp σ ∧ (∫ᵛ s, m s ∂[mul ℝ ℂ; μ]) ≠ 0 ∧
        (∀ x, f x = c * m x) ∧
        ∀ x, g x = (∫ᵛ s, m s ∂[mul ℝ ℂ; μ]) * ((m x - m (σ x)) / 2)) ∨
      (∃ (χ : S →ₙ* ℂ) (α₁ α₂ : ℂ), (α₁ ≠ 0 ∨ α₂ ≠ 0) ∧ χ ≠ χ.comp σ ∧
        (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) = -(∫ᵛ s, χ (σ s) ∂[mul ℝ ℂ; μ]) ∧
        (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) ≠ 0 ∧
        (∀ x, f x = α₁ * χ x + α₂ * χ (σ x)) ∧
        ∀ x, g x = (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) * ((χ x - χ (σ x)) / 2)) := by
  constructor
  · intro hvv
    by_cases hf_ne : f = 0
    · exact Or.inl hf_ne
    by_cases hIg : ∫ᵛ s, g s ∂[mul ℝ ℂ; μ] = 0
    · obtain ⟨c₁, hc₁_ne, hc₁⟩ := vanVleckWilson_leftIntegral_eq_smul hσ hμ hf_ne hg_ne hvv hIg
      let g' : S → ℂ := fun y ↦ g y / c₁
      have hg'_ne : g' ≠ 0 := fun hz ↦ by
        obtain ⟨y₀, hy₀⟩ := exists_apply_ne_zero hg_ne
        exact hy₀ ((div_eq_zero_iff.mp (congrFun hz y₀)).resolve_right hc₁_ne)
      have hbasic : IsVanVleckBasicEq σ f g' := fun x y ↦ by
        have hxy := hvv x y; rw [hc₁ (x * y), hc₁ (σ y * x)] at hxy
        dsimp only [g']; field_simp [hc₁_ne]; linear_combination hxy
      rcases (vanVleckBasic_classification hσ hg'_ne).mp hbasic with
        rfl | ⟨m, c, hc_ne, hm_ne, hf_form, hg'_form⟩
      · exact False.elim (hf_ne rfl)
      · obtain ⟨⟨x₀, hx₀⟩, _⟩ := mulHom_ne_zero_of_ne_comp hσ hm_ne
        have hc₁_eq : c₁ = ∫ᵛ s, m s ∂[mul ℝ ℂ; μ] := by
          have hx := hc₁ x₀
          simp_rw [hf_form, VectorMeasure.integral_const_mul,
            MeasureTheory.ComplexMeasure.integral_mulHom_mul_right] at hx
          exact sub_eq_zero.mp (eq_zero_of_mul_eq_zero_left (mul_ne_zero hc_ne hx₀)
            (by linear_combination -hx))
        refine Or.inr (Or.inl ⟨m, c, hc_ne, hm_ne, hc₁_eq ▸ hc₁_ne, hf_form, fun y ↦ ?_⟩)
        have hgy := hg'_form y; dsimp only [g'] at hgy
        rw [← hc₁_eq]; field_simp [hc₁_ne] at hgy ⊢; linear_combination hgy
    · let Ig : ℂ := ∫ᵛ s, g s ∂[mul ℝ ℂ; μ]
      have hIg' : Ig ≠ 0 := hIg
      let h : S → ℂ := fun x ↦ ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]
      obtain ⟨hF_ne, hG₁_ne, hwilson⟩ := vanVleckWilson_normalized_wilson hσ hμ hf_ne hg_ne hvv hIg
      have hF_sub : ∀ x y : S, h (x * y) / Ig - h (σ y * x) / Ig = 2 * f x * g y / Ig :=
        fun x y ↦ by rw [← sub_div, hvv x y]
      rcases (FunctionalEquation.wilsonVariant_classification two_ne_zero hσ hG₁_ne).mp hwilson with
        hF0 | ⟨χ, α, β, _, hαβ, hF_form, _⟩ | ⟨χ, φ, γ₁, _, hφ_ne, hsp, hχσ, hφ_odd, hF_form, _⟩
      · exact False.elim (hF_ne hF0)
      · have hprod_id : ∀ x y : S,
            2 * f x * g y / Ig = (α * χ x - β * χ (σ x)) * (χ y - χ (σ y)) := fun x y ↦ by
          have hs := hF_sub x y
          rw [hF_form (x * y), hF_form (σ y * x), map_mul χ, map_mul σ, map_mul χ,
            map_mul χ, map_mul σ, hσ y, map_mul χ] at hs; linear_combination -hs
        obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hf_ne
        obtain ⟨y₀, hy₀⟩ := exists_apply_ne_zero hg_ne
        have hxy₀ : 2 * f x₀ * g y₀ / Ig ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx₀) hy₀) hIg'
        have hχne : χ ≠ χ.comp σ := fun heq ↦ by
          have hp := hprod_id x₀ y₀; have hy : χ y₀ = χ (σ y₀) := DFunLike.congr_fun heq y₀
          rw [hy, sub_self, mul_zero] at hp; exact hxy₀ hp
        let γ : ℂ := Ig * (α * χ x₀ - β * χ (σ x₀)) / f x₀
        have hγ_ne : γ ≠ 0 := div_ne_zero (mul_ne_zero hIg' fun hz ↦ by
          have hp := hprod_id x₀ y₀; rw [hz, zero_mul] at hp; exact hxy₀ hp) hx₀
        have hg_form : ∀ y : S, g y = γ * ((χ y - χ (σ y)) / 2) := fun y ↦ by
          have hp := hprod_id x₀ y; dsimp only [γ]
          field_simp [hIg', hx₀, two_ne_zero] at hp ⊢; linear_combination hp
        have hy₀_diff : χ y₀ - χ (σ y₀) ≠ 0 := fun hz ↦ by
          have hp := hprod_id x₀ y₀; rw [hz, mul_zero] at hp; exact hxy₀ hp
        let d : ℂ := Ig / γ; have hd_ne : d ≠ 0 := div_ne_zero hIg' hγ_ne
        let α₁ : ℂ := d * α; let α₂ : ℂ := -(d * β)
        have hα₁₂ : α₁ ≠ 0 ∨ α₂ ≠ 0 :=
          hαβ.imp (mul_ne_zero hd_ne) fun hβ ↦ neg_ne_zero.mpr (mul_ne_zero hd_ne hβ)
        have hf_form : ∀ x : S, f x = α₁ * χ x + α₂ * χ (σ x) := fun x ↦ by
          have hp := hprod_id x y₀; rw [hg_form y₀] at hp
          have hsub : γ * f x - Ig * (α * χ x - β * χ (σ x)) = 0 := by
            field_simp [hIg', two_ne_zero] at hp; linear_combination hp
          dsimp only [α₁, α₂, d]; field_simp [hγ_ne]; linear_combination hsub
        have hh_eval : ∀ x : S,
            (α₁ * ∫ᵛ t, χ t ∂[mul ℝ ℂ; μ]) * χ x +
              (α₂ * ∫ᵛ t, (χ.comp σ) t ∂[mul ℝ ℂ; μ]) * (χ.comp σ) x =
              (γ * α₁) * χ x + (-(γ * α₂)) * (χ.comp σ) x := fun x ↦ by
          have hhx1 : h x = (α₁ * ∫ᵛ t, χ t ∂[mul ℝ ℂ; μ]) * χ x +
              (α₂ * ∫ᵛ t, (χ.comp σ) t ∂[mul ℝ ℂ; μ]) * (χ.comp σ) x := by
            dsimp only [h]
            have hfun : (fun t ↦ f (x * t)) =
                fun t ↦ (α₁ * χ x) * χ t + (α₂ * (χ.comp σ) x) * (χ.comp σ) t := by
              ext t; rw [hf_form (x * t), map_mul χ]
              simp only [MulHom.coe_comp, Function.comp_def, map_mul σ, map_mul χ]; ring
            rw [hfun, hμ.integral_add, VectorMeasure.integral_const_mul,
              VectorMeasure.integral_const_mul]; ring
          have hhx2 : h x = (γ * α₁) * χ x + (-(γ * α₂)) * (χ.comp σ) x := by
            have hFx : h x / Ig = α * χ x + β * χ (σ x) := hF_form x
            dsimp only [α₁, α₂, d]; simp only [MulHom.comp_apply]
            field_simp [hIg', hγ_ne] at hFx ⊢; linear_combination hFx
          exact hhx1.symm.trans hhx2
        obtain ⟨hχ1, hχ2⟩ := mulHom_ne_zero_of_ne_comp hσ hχne
        obtain ⟨heq1, heq2⟩ := (MulHom.smul_add_smul_eq_iff hχne hχ1 hχ2).mp hh_eval
        by_cases hα₁0 : α₁ = 0
        · have hα₂_ne : α₂ ≠ 0 := hα₁₂.resolve_left (not_not.mpr hα₁0)
          have hs : (∫ᵛ t, (χ.comp σ) t ∂[mul ℝ ℂ; μ]) + γ = 0 :=
            eq_zero_of_mul_eq_zero_left hα₂_ne (by linear_combination heq2)
          have hγ_int : ∫ᵛ t, (χ.comp σ) t ∂[mul ℝ ℂ; μ] = -γ := by linear_combination hs
          exact Or.inr (Or.inl ⟨χ.comp σ, α₂, hα₂_ne, comp_involutive_ne_comp hσ hχne,
            by rw [hγ_int]; exact neg_ne_zero.mpr hγ_ne,
            fun x ↦ by rw [hf_form x, hα₁0]; simp [MulHom.coe_comp], fun x ↦ by
              rw [hg_form x, hγ_int]; simp only [MulHom.coe_comp, Function.comp_def, hσ x]; ring⟩)
        · have hγ_int1 : ∫ᵛ t, χ t ∂[mul ℝ ℂ; μ] = γ :=
            sub_eq_zero.mp (eq_zero_of_mul_eq_zero_left hα₁0 (by linear_combination heq1))
          by_cases hα₂0 : α₂ = 0
          · exact Or.inr (Or.inl ⟨χ, α₁, hα₁0, hχne, hγ_int1.symm ▸ hγ_ne,
              fun x ↦ by rw [hf_form x, hα₂0]; ring, fun x ↦ by rw [hg_form x, hγ_int1]⟩)
          · have hs : (∫ᵛ t, (χ.comp σ) t ∂[mul ℝ ℂ; μ]) + γ = 0 :=
              eq_zero_of_mul_eq_zero_left hα₂0 (by linear_combination heq2)
            have hγ_int2 : ∫ᵛ t, χ (σ t) ∂[mul ℝ ℂ; μ] = -γ := by
              change (∫ᵛ t, χ (σ t) ∂[mul ℝ ℂ; μ]) + γ = 0 at hs; linear_combination hs
            exact Or.inr (Or.inr ⟨χ, α₁, α₂, Or.inl hα₁0, hχne,
              by rw [hγ_int1, hγ_int2, neg_neg], hγ_int1.symm ▸ hγ_ne,
              hf_form, fun x ↦ by rw [hg_form x, hγ_int1]⟩)
      · exfalso
        have hχinv : ∀ u : S, χ (σ u) = χ u := fun u ↦ DFunLike.congr_fun hχσ u
        have hprod_id : ∀ x y : S, f x * g y / Ig = χ x * φ y := fun x y ↦ by
          have hs := hF_sub x y
          rw [hF_form (x * y), hF_form (σ y * x), map_mul χ, map_mul χ, hsp x y,
            hsp (σ y) x, hχinv y, hφ_odd y] at hs; field_simp [hIg'] at hs ⊢
          exact mul_left_cancel₀ two_ne_zero (by linear_combination -hs)
        obtain ⟨y₀, hy₀⟩ := exists_apply_ne_zero hg_ne
        let c₁ : ℂ := Ig * φ y₀ / g y₀
        have hf_smul : ∀ x : S, f x = c₁ * χ x := fun x ↦ by
          have hp := hprod_id x y₀; dsimp only [c₁]
          field_simp [hIg', hy₀] at hp ⊢; linear_combination hp
        have hφ_smul : ∀ x : S,
            ((c₁ * (∫ᵛ t, χ t ∂[mul ℝ ℂ; μ]) / Ig) - γ₁) * χ x = φ x := fun x ↦ by
          have h1 : h x / Ig = (c₁ * (∫ᵛ t, χ t ∂[mul ℝ ℂ; μ]) / Ig) * χ x := by
            dsimp only [h]; simp_rw [hf_smul, VectorMeasure.integral_const_mul,
              MeasureTheory.ComplexMeasure.integral_mulHom_mul_right]; ring
          linear_combination -h1 + hF_form x
        exact hφ_ne (FunctionalEquation.eq_zero_of_even_eq_odd two_ne_zero (σ := σ)
          (f := fun x ↦ ((c₁ * (∫ᵛ t, χ t ∂[mul ℝ ℂ; μ]) / Ig) - γ₁) * χ x) (g := φ)
          (fun x ↦ by rw [hχinv x]) hφ_odd hφ_smul).2
  · rintro (rfl | ⟨m, c, _, _, _, hf, hg⟩ | ⟨χ, α₁, α₂, _, _, hI_anti, _, hf, hg⟩) x y
    · simp [VectorMeasure.integral_zero]
    · simp_rw [hf, hg, VectorMeasure.integral_const_mul,
        MeasureTheory.ComplexMeasure.integral_mulHom_mul_right, map_mul m]; field_simp [two_ne_zero]
    · have hIσ : (∫ᵛ t, χ (σ t) ∂[mul ℝ ℂ; μ]) = -(∫ᵛ t, χ t ∂[mul ℝ ℂ; μ]) := by
        linear_combination hI_anti
      have hint_u : ∀ u : S, ∫ᵛ t, f (u * t) ∂[mul ℝ ℂ; μ] =
          (∫ᵛ t, χ t ∂[mul ℝ ℂ; μ]) * (α₁ * χ u - α₂ * χ (σ u)) := fun u ↦ by
        have hfun : (fun t ↦ f (u * t)) =
            fun t ↦ (α₁ * χ u) * χ t + (α₂ * χ (σ u)) * (fun s ↦ χ (σ s)) t := by
          ext t; rw [hf (u * t), map_mul χ, map_mul σ, map_mul χ]; ring
        rw [hfun, hμ.integral_add, VectorMeasure.integral_const_mul,
          VectorMeasure.integral_const_mul, hIσ]; ring
      rw [hint_u (x * y), hint_u (σ y * x), hf x, hg y, map_mul χ, map_mul σ, map_mul χ,
        map_mul χ, map_mul σ, hσ y, map_mul χ]; field_simp [two_ne_zero]; ring

/-- Every nonzero solution pair `(f, g)` of `IsVanVleckWilsonEq σ μ f g` for an involutive
automorphism `σ : S →ₙ* S` and a central Dirac-span complex measure `μ` consists of abelian
functions. -/
theorem vanVleckWilson_abelian {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hvv : IsVanVleckWilsonEq σ μ f g) :
    FunctionalEquation.IsAbelian f ∧ FunctionalEquation.IsAbelian g := by
  rcases (vanVleckWilson_classification hσ hμ hg_ne).mp hvv with
    rfl | ⟨m, c, _, _, _, hf, hg⟩ | ⟨χ, α₁, α₂, _, _, _, _, hf, hg⟩
  · exact False.elim (hf_ne rfl)
  · let d : ℂ := (∫ᵛ s, m s ∂[mul ℝ ℂ; μ]) / 2
    exact ⟨(show f = fun x ↦ c * m x + 0 * m (σ x) from funext fun x ↦ by rw [hf x]; ring) ▸
        isAbelian_linear_comb σ m c 0,
      (show g = fun x ↦ d * m x + (-d) * m (σ x) from funext fun x ↦ by
        dsimp only [d]; rw [hg x]; ring) ▸ isAbelian_linear_comb σ m d (-d)⟩
  · let d : ℂ := (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) / 2
    exact ⟨funext hf ▸ isAbelian_linear_comb σ χ α₁ α₂,
      (show g = fun x ↦ d * χ x + (-d) * χ (σ x) from funext fun x ↦ by
        dsimp only [d]; rw [hg x]; ring) ▸ isAbelian_linear_comb σ χ d (-d)⟩

/-- Complete two-way classification of `IsVanVleckPointEq σ z₀ f g` (`g ≠ 0`) on a semigroup `S`
with an involutive automorphism `σ : S →ₙ* S` and `z₀ ∈ Set.center S`:
1. `f = 0`;
2. `f = c • m` and `g = m z₀ • ((m - m ∘ σ) / 2)` with `c ≠ 0`, `m ≠ m.comp σ`, `m z₀ ≠ 0`;
3. `f = α₁ • χ + α₂ • (χ ∘ σ)` and `g = χ z₀ • ((χ - χ ∘ σ) / 2)` with `α₁ ≠ 0 ∨ α₂ ≠ 0`,
   `χ ≠ χ.comp σ`, and `χ z₀ = -χ (σ z₀) ≠ 0`. -/
theorem vanVleckPoint_classification {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {z₀ : S} (hz₀ : z₀ ∈ Set.center S)
    {f g : S → ℂ} (hg_ne : g ≠ 0) :
    IsVanVleckPointEq σ z₀ f g ↔
      f = 0 ∨
      (∃ (m : S →ₙ* ℂ) (c : ℂ), c ≠ 0 ∧ m ≠ m.comp σ ∧ m z₀ ≠ 0 ∧
        (∀ x, f x = c * m x) ∧ ∀ x, g x = m z₀ * ((m x - m (σ x)) / 2)) ∨
      (∃ (χ : S →ₙ* ℂ) (α₁ α₂ : ℂ), (α₁ ≠ 0 ∨ α₂ ≠ 0) ∧ χ ≠ χ.comp σ ∧
        χ z₀ = -χ (σ z₀) ∧ χ z₀ ≠ 0 ∧
        (∀ x, f x = α₁ * χ x + α₂ * χ (σ x)) ∧
        ∀ x, g x = χ z₀ * ((χ x - χ (σ x)) / 2)) := by
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have heq : IsVanVleckPointEq σ z₀ f g ↔
      IsVanVleckWilsonEq σ (VectorMeasure.dirac z₀ (1 : ℂ)) f g := by
    simp only [isVanVleckPointEq_iff, isVanVleckWilsonEq_iff,
      MeasureTheory.ComplexMeasure.integral_dirac_one]
  rw [heq, vanVleckWilson_classification hσ
    (MeasureTheory.ComplexMeasure.isCentralDiracSpan_dirac hz₀) hg_ne]
  simp only [MeasureTheory.ComplexMeasure.integral_dirac_one]

/-- Every nonzero solution pair `(f, g)` of `IsVanVleckPointEq σ z₀ f g` on a semigroup `S` with
involutive automorphism `σ : S →ₙ* S` and `z₀ ∈ Set.center S` consists of abelian functions. -/
theorem vanVleckPoint_abelian {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {z₀ : S} (hz₀ : z₀ ∈ Set.center S)
    {f g : S → ℂ} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hvv : IsVanVleckPointEq σ z₀ f g) :
    FunctionalEquation.IsAbelian f ∧ FunctionalEquation.IsAbelian g := by
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  exact vanVleckWilson_abelian hσ (MeasureTheory.ComplexMeasure.isCentralDiracSpan_dirac hz₀)
    hf_ne hg_ne fun x y ↦ by simpa [MeasureTheory.ComplexMeasure.integral_dirac_one] using hvv x y

/-- Discrete measurable space on `TestSemigroup` for evaluating finite Dirac complex measures. -/
scoped instance instMeasurableSpaceTestSemigroup : MeasurableSpace TestSemigroup := ⊤

/-- Singleton measurability for the discrete measurable space on `TestSemigroup`. -/
scoped instance instMeasurableSingletonClassTestSemigroup :
    MeasurableSingletonClass TestSemigroup := ⟨fun _ ↦ trivial⟩

private theorem eval_testChar (π : Equiv.Perm (Fin 3)) (a b : ℕ+) :
    testChar (π, Multiplicative.ofAdd (a, b)) = (2 : ℂ) ^ (a : ℕ) := rfl

private theorem eval_testInvolution_one (a b : ℕ+) :
    testInvolution (1, Multiplicative.ofAdd (a, b)) = (1, Multiplicative.ofAdd (b, a)) := by
  refine Prod.ext ?_ rfl; change Equiv.swap 0 1 * 1 * Equiv.swap 0 1 = 1; simp

private theorem integral_dirac_sub_dirac (z₁ z₂ : TestSemigroup) (ψ : TestSemigroup → ℂ) :
    ∫ᵛ s, ψ s ∂[mul ℝ ℂ; VectorMeasure.dirac z₁ (1 : ℂ) - VectorMeasure.dirac z₂ (1 : ℂ)] =
      ψ z₁ - ψ z₂ := by
  rw [VectorMeasure.integral_sub_vectorMeasure (B := mul ℝ ℂ)
      (MeasureTheory.ComplexMeasure.integrable_dirac_complex z₁ 1 ψ)
      (MeasureTheory.ComplexMeasure.integrable_dirac_complex z₂ 1 ψ),
    MeasureTheory.ComplexMeasure.integral_dirac_one,
    MeasureTheory.ComplexMeasure.integral_dirac_one]

/-- Concrete witness on `TestSemigroup` showing that the single-character family in
`vanVleckWilson_classification` and `vanVleckPoint_classification` is genuinely needed: at
`z₀ = (1, Multiplicative.ofAdd (1, 1)) ∈ Set.center TestSemigroup`, `testInvolution z₀ = z₀` rules
out `χ z₀ = -χ (testInvolution z₀) ≠ 0`, while `(f, g)` solves both equations for `μ = δ_{z₀}`. -/
theorem vanVleckWilson_omitted_singleChar_counterexample :
    let z₀ : TestSemigroup := (1, Multiplicative.ofAdd (1, 1))
    let μ : ComplexMeasure TestSemigroup := VectorMeasure.dirac z₀ (1 : ℂ)
    let f : TestSemigroup → ℂ := testChar
    let g : TestSemigroup → ℂ := fun x ↦
      testChar z₀ * ((testChar x - testChar (testInvolution x)) / 2)
    z₀ ∈ Set.center TestSemigroup ∧ MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ ∧
    f ≠ 0 ∧ g ≠ 0 ∧ IsVanVleckPointEq testInvolution z₀ f g ∧
    IsVanVleckWilsonEq testInvolution μ f g ∧
    (¬ ∃ χ : TestSemigroup →ₙ* ℂ, χ z₀ = -χ (testInvolution z₀) ∧ χ z₀ ≠ 0) ∧
    (¬ ∃ χ : TestSemigroup →ₙ* ℂ,
      (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) = -(∫ᵛ s, χ (testInvolution s) ∂[mul ℝ ℂ; μ]) ∧
        (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) ≠ 0) := by
  intro z₀ μ f g
  have hz₀ : z₀ ∈ Set.center TestSemigroup := mem_center_testSemigroup 1 1
  have hcz₀ : testChar z₀ = 2 := by dsimp only [z₀]; rw [eval_testChar]; norm_num
  have hf_ne : f ≠ 0 := fun hz ↦ by
    have hv := congrFun hz z₀; dsimp only [f] at hv; rw [hcz₀] at hv; norm_num at hv
  have hg_ne : g ≠ 0 := fun hz ↦ by
    have hv := congrFun hz (1, Multiplicative.ofAdd (2, 1)); dsimp only [g] at hv
    rw [hcz₀, eval_testInvolution_one, eval_testChar, eval_testChar] at hv; norm_num at hv
  have hvv_pt : IsVanVleckPointEq testInvolution z₀ f g :=
    (vanVleckPoint_classification testInvolution_involutive hz₀ hg_ne).mpr
      (Or.inr (Or.inl ⟨testChar, 1, one_ne_zero, testChar_ne_comp_testInvolution,
        by rw [hcz₀]; exact two_ne_zero, fun x ↦ by dsimp only [f]; ring, fun _ ↦ rfl⟩))
  have hno_pt : ¬ ∃ χ : TestSemigroup →ₙ* ℂ, χ z₀ = -χ (testInvolution z₀) ∧ χ z₀ ≠ 0 := by
    rintro ⟨χ, hanti, hne⟩; rw [eval_testInvolution_one 1 1] at hanti
    exact hne (eq_zero_of_mul_eq_zero_left two_ne_zero (by linear_combination hanti))
  refine ⟨hz₀, MeasureTheory.ComplexMeasure.isCentralDiracSpan_dirac hz₀, hf_ne, hg_ne, hvv_pt,
    fun x y ↦ by
      dsimp only [μ]; simpa [MeasureTheory.ComplexMeasure.integral_dirac_one] using hvv_pt x y,
    hno_pt, fun ⟨χ, hanti, hne⟩ ↦ ?_⟩
  dsimp only [μ] at hanti hne
  simp only [MeasureTheory.ComplexMeasure.integral_dirac_one] at hanti hne
  exact hno_pt ⟨χ, hanti, hne⟩

/-- Intended-domain non-vacuity witness on `TestSemigroup` with multi-Dirac central measure
`μ = VectorMeasure.dirac z₁ 1 - VectorMeasure.dirac z₂ 1` (`z₁ = (1, (2, 1))`, `z₂ = (1, (1, 2))`),
satisfying `∫ testChar dμ = 2 = -∫ (testChar ∘ testInvolution) dμ ≠ 0` and exhibiting a nonzero
two-character solution `(f, g)` of `IsVanVleckWilsonEq testInvolution μ f g`. -/
theorem vanVleckWilson_witnesses_on_testSemigroup :
    let z₁ : TestSemigroup := (1, Multiplicative.ofAdd (2, 1))
    let z₂ : TestSemigroup := (1, Multiplicative.ofAdd (1, 2))
    let μ : ComplexMeasure TestSemigroup :=
      VectorMeasure.dirac z₁ (1 : ℂ) - VectorMeasure.dirac z₂ (1 : ℂ)
    let f : TestSemigroup → ℂ := fun x ↦ 2 * testChar x + testChar (testInvolution x)
    let g : TestSemigroup → ℂ := fun x ↦ testChar x - testChar (testInvolution x)
    MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ ∧
    (∫ᵛ s, testChar s ∂[mul ℝ ℂ; μ]) = 2 ∧
    (∫ᵛ s, testChar (testInvolution s) ∂[mul ℝ ℂ; μ]) = -2 ∧
    f ≠ 0 ∧ g ≠ 0 ∧ f ≠ g ∧ IsVanVleckWilsonEq testInvolution μ f g := by
  intro z₁ z₂ μ f g
  have hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ :=
    (MeasureTheory.ComplexMeasure.isCentralDiracSpan_dirac (mem_center_testSemigroup 2 1)).sub
      (MeasureTheory.ComplexMeasure.isCentralDiracSpan_dirac (mem_center_testSemigroup 1 2))
  have hc1 : testChar z₁ = 4 := by dsimp only [z₁]; rw [eval_testChar]; norm_num
  have hc2 : testChar z₂ = 2 := by dsimp only [z₂]; rw [eval_testChar]; norm_num
  have hσz₁ : testInvolution z₁ = z₂ := eval_testInvolution_one 2 1
  have hint1 : (∫ᵛ s, testChar s ∂[mul ℝ ℂ; μ]) = 2 := by
    rw [integral_dirac_sub_dirac z₁ z₂ testChar, hc1, hc2]; norm_num
  have hint2 : (∫ᵛ s, testChar (testInvolution s) ∂[mul ℝ ℂ; μ]) = -2 := by
    rw [integral_dirac_sub_dirac z₁ z₂ (fun s ↦ testChar (testInvolution s)),
      hσz₁, eval_testInvolution_one 1 2, hc2, hc1]; norm_num
  have hf_z₁ : f z₁ = 10 := by dsimp only [f]; rw [hσz₁, hc1, hc2]; norm_num
  have hg_z₁ : g z₁ = 2 := by dsimp only [g]; rw [hσz₁, hc1, hc2]; norm_num
  have hg_ne : g ≠ 0 := fun hz ↦ by rw [hz] at hg_z₁; norm_num at hg_z₁
  exact ⟨hμ, hint1, hint2, fun hz ↦ by rw [hz] at hf_z₁; norm_num at hf_z₁, hg_ne,
    fun heq ↦ by rw [heq, hg_z₁] at hf_z₁; norm_num at hf_z₁,
    (vanVleckWilson_classification testInvolution_involutive hμ hg_ne).mpr
      (Or.inr (Or.inr ⟨testChar, 2, 1, Or.inl two_ne_zero, testChar_ne_comp_testInvolution,
        by rw [hint1, hint2]; ring, by rw [hint1]; exact two_ne_zero,
        fun x ↦ by dsimp only [f]; ring, fun x ↦ by rw [hint1]; dsimp only [g]; ring⟩))⟩

end Papers.arxiv_2405_03835.KannappanVanVleck
