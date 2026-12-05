module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Alberto Reyes Peña, Olimpio Hiroshi
   Miyagaki, Rodrigo da Silva Rodrigues, "Nonexistence results for a degenerate Goursat type
   Problem", arXiv:2411.03970 (v1), https://arxiv.org/abs/2411.03970. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03970.Defs
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Tricomi Domains `Ω₁, Ω₂, Ω₃, Ω₄` and Boundary Orientation for `arXiv:2411.03970v1`

Constructs the four Jordan Tricomi-type domains `Ω₁, Ω₂, Ω₃, Ω₄` via `TauCeti.filledHull` and
`TauCeti.IsPiecewiseC1On`, proves piecewise `C¹` regularity, Jordan simplicity (`InjOn`), positive
counterclockwise orientation (`jordanSign = 1`), and constructs explicit polynomial `D`-starlike
model domains witnessing non-vacuity.

## Main declarations

* `Papers.arxiv_2411_03970.TricomiDomain1`, `Papers.arxiv_2411_03970.TricomiDomain2`,
  `Papers.arxiv_2411_03970.TricomiDomain3`:
  Jordan Tricomi-type domains `Ω₁, Ω₂, Ω₃` with `boundaryLoop`, `domain`, piecewise
  `C¹` regularity, `InjOn` simplicity, and `jordanSign = 1`.
* `Papers.arxiv_2411_03970.tricomiDomain4`:
  the characteristic triangle `Ω₄` (`σ₃ ⊂ {x = 0}`) as an instance of `TricomiDomain3`.
* `Papers.arxiv_2411_03970.modelTricomiDomain1`, `Papers.arxiv_2411_03970.modelTricomiDomain2`,
  `Papers.arxiv_2411_03970.modelTricomiDomain3`:
  concrete polynomial `D`-starlike non-vacuity witnesses for `Ω₁, Ω₂, Ω₃`.

## Source correspondence

* Sections 3–4: domains `Ω₁` (`\eqref{P1}`), `Ω₂` (`\eqref{P2}`),
  `Ω₃` (`\eqref{P3}`), and characteristic triangle `Ω₄` (`L1053`–`1060`).

## Formalization notes

The `Ω₄` boundary-orientation sign analysis in Theorem 6 is formalized in `Nonexistence.lean`
and documented in `Papers/arxiv_2411_03970/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03970

open Complex Filter MeasureTheory Metric MixedTypePDE Set TauCeti TauCeti.Contour
open scoped Topology

/-! ### 1. Private Helpers for 3-Arc Gluing, Injectivity, Derivatives, and Orientation -/

private lemma complex_mk_eq_add_mul_I (x y : ℝ) :
    (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private lemma piecewise3_isPiecewiseC1On {γ₁ γ₂ γ₃ : ℝ → ℂ}
    (h₁ : IsPiecewiseC1On γ₁ 0 1) (h₂ : IsPiecewiseC1On γ₂ 0 1) (h₃ : IsPiecewiseC1On γ₃ 0 1)
    (h12 : γ₁ 1 = γ₂ 0) (h23 : γ₂ 1 = γ₃ 0) :
    IsPiecewiseC1On
      (fun t ↦ if t ≤ 1 then γ₁ t else if t ≤ 2 then γ₂ (t - 1) else γ₃ (t - 2)) 0 3 := by
  have h2' : IsPiecewiseC1On (fun t ↦ γ₂ (t - 1)) 1 2 := by
    have h := (h₂.comp_add_const (-1 : ℝ)).congr (η := fun t ↦ γ₂ (t - 1))
      fun t _ ↦ by simp only [sub_eq_add_neg]
    rwa [show (0 : ℝ) - -1 = 1 by norm_num, show (1 : ℝ) - -1 = 2 by norm_num] at h
  have h3' : IsPiecewiseC1On (fun t ↦ γ₃ (t - 2)) 2 3 := by
    have h := (h₃.comp_add_const (-2 : ℝ)).congr (η := fun t ↦ γ₃ (t - 2))
      fun t _ ↦ by simp only [sub_eq_add_neg]
    rwa [show (0 : ℝ) - -2 = 2 by norm_num, show (1 : ℝ) - -2 = 3 by norm_num] at h
  have h12' : γ₁ 1 = γ₂ (1 - 1) := by simpa using h12
  have h23' : (if (2 : ℝ) ≤ 1 then γ₁ 2 else γ₂ (2 - 1)) = γ₃ (2 - 2) := by
    split_ifs with h
    · exfalso; linarith
    · simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h23
  refine ((h₁.if_le h2' zero_le_one (by norm_num) h12').if_le h3' (by norm_num)
    (by norm_num) h23').congr fun t _ ↦ ?_
  by_cases ht1 : t ≤ 1 <;> by_cases ht2 : t ≤ 2 <;> simp [ht1, ht2]
  linarith

private lemma piecewise3_injOn {γ₁ γ₂ γ₃ : ℝ → ℂ}
    (h12 : γ₁ 1 = γ₂ 0) (h23 : γ₂ 1 = γ₃ 0)
    (hi₁ : InjOn γ₁ (Ico 0 1)) (hi₂ : InjOn γ₂ (Ico 0 1)) (hi₃ : InjOn γ₃ (Ico 0 1))
    (hd12 : Disjoint (γ₁ '' Ico 0 1) (γ₂ '' Ico 0 1))
    (hd13 : Disjoint (γ₁ '' Ico 0 1) (γ₃ '' Ico 0 1))
    (hd23 : Disjoint (γ₂ '' Ico 0 1) (γ₃ '' Ico 0 1)) :
    InjOn (fun t ↦ if t ≤ 1 then γ₁ t else if t ≤ 2 then γ₂ (t - 1) else γ₃ (t - 2))
      (Ico 0 3) := by
  let f : ℝ → ℂ := fun t ↦ if t ≤ 1 then γ₁ t else if t ≤ 2 then γ₂ (t - 1) else γ₃ (t - 2)
  have hf1 : ∀ t ∈ Ico (0 : ℝ) 1, f t = γ₁ t := fun t ht ↦ by simp [f, ht.2.le]
  have hf2 : ∀ t ∈ Ico (1 : ℝ) 2, f t = γ₂ (t - 1) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [f, h12]
    · simp [f, hlt.not_ge, ht.2.le]
  have hf3 : ∀ t ∈ Ico (2 : ℝ) 3, f t = γ₃ (t - 2) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [f, show (2 : ℝ) - 1 = 1 by norm_num, h23]
    · simp [f, (by linarith : ¬ t ≤ 1), hlt.not_ge]
  intro t₁ ht₁ t₂ ht₂ heq
  rcases ht₁ with ⟨ht₁0, ht₁3⟩
  rcases ht₂ with ⟨ht₂0, ht₂3⟩
  change f t₁ = f t₂ at heq
  rcases lt_or_ge t₁ 1 with h1a | h1b <;> rcases lt_or_ge t₂ 1 with h2a | h2b
  · rw [hf1 t₁ ⟨ht₁0, h1a⟩, hf1 t₂ ⟨ht₂0, h2a⟩] at heq
    exact hi₁ ⟨ht₁0, h1a⟩ ⟨ht₂0, h2a⟩ heq
  · exfalso; rw [hf1 t₁ ⟨ht₁0, h1a⟩] at heq
    rcases lt_or_ge t₂ 2 with h2c | h2d
    · rw [hf2 t₂ ⟨h2b, h2c⟩] at heq
      exact hd12.notMem_of_mem_left ⟨t₁, ⟨ht₁0, h1a⟩, heq⟩
        ⟨t₂ - 1, ⟨by linarith, by linarith⟩, rfl⟩
    · rw [hf3 t₂ ⟨h2d, ht₂3⟩] at heq
      exact hd13.notMem_of_mem_left ⟨t₁, ⟨ht₁0, h1a⟩, heq⟩
        ⟨t₂ - 2, ⟨by linarith, by linarith⟩, rfl⟩
  · exfalso; rw [hf1 t₂ ⟨ht₂0, h2a⟩] at heq
    rcases lt_or_ge t₁ 2 with h1c | h1d
    · rw [hf2 t₁ ⟨h1b, h1c⟩] at heq
      exact hd12.notMem_of_mem_right ⟨t₁ - 1, ⟨by linarith, by linarith⟩, heq⟩
        ⟨t₂, ⟨ht₂0, h2a⟩, rfl⟩
    · rw [hf3 t₁ ⟨h1d, ht₁3⟩] at heq
      exact hd13.notMem_of_mem_right ⟨t₁ - 2, ⟨by linarith, by linarith⟩, heq⟩
        ⟨t₂, ⟨ht₂0, h2a⟩, rfl⟩
  · rcases lt_or_ge t₁ 2 with h1c | h1d <;> rcases lt_or_ge t₂ 2 with h2c | h2d
    · rw [hf2 t₁ ⟨h1b, h1c⟩, hf2 t₂ ⟨h2b, h2c⟩] at heq
      linarith [hi₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ heq]
    · exfalso; rw [hf2 t₁ ⟨h1b, h1c⟩, hf3 t₂ ⟨h2d, ht₂3⟩] at heq
      exact hd23.notMem_of_mem_left ⟨t₁ - 1, ⟨by linarith, by linarith⟩, heq⟩
        ⟨t₂ - 2, ⟨by linarith, by linarith⟩, rfl⟩
    · exfalso; rw [hf3 t₁ ⟨h1d, ht₁3⟩, hf2 t₂ ⟨h2b, h2c⟩] at heq
      exact hd23.notMem_of_mem_right ⟨t₁ - 2, ⟨by linarith, by linarith⟩, heq⟩
        ⟨t₂ - 1, ⟨by linarith, by linarith⟩, rfl⟩
    · rw [hf3 t₁ ⟨h1d, ht₁3⟩, hf3 t₂ ⟨h2d, ht₂3⟩] at heq
      linarith [hi₃ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ heq]

private lemma hasDerivAt_complex_mk {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (⟨f s, g s⟩ : ℂ)) ⟨f', g'⟩ t := by
  have hcomb := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (hf.prodMk hg)
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

private lemma jordanSign_eq_one_of_eventually_notMem_filledHull {γ : ℝ → ℂ} {a b t₀ : ℝ} {v : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (ht₀ : t₀ ∈ Ioo a b) (hd : HasDerivAt γ v t₀) (hv : v ≠ 0)
    (hout : ∀ᶠ h : ℝ in 𝓝[>] 0, γ t₀ - h • (Complex.I * v) ∉ filledHull (γ '' uIcc a b)) :
    jordanSign γ a b = 1 := by
  rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with h1 | hn1
  · exact h1
  · exfalso
    have hin := (hγ.jordanSign_eq_neg_one_iff_eventually_mem_filledHull_sdiff
      hclosed hinj ht₀ hd hv).mp hn1
    obtain ⟨h, hmem, hnot⟩ := (hin.and hout).exists
    exact hnot hmem.1

private lemma notMem_filledHull_verticalRay {C : Set ℂ} {x y₀ : ℝ}
    (hdisj : ∀ y : ℝ, y ≤ y₀ → (⟨x, y⟩ : ℂ) ∉ C) :
    (⟨x, y₀⟩ : ℂ) ∉ filledHull C := by
  let R : Set ℂ := (fun y : ℝ ↦ (⟨x, y⟩ : ℂ)) '' Iic y₀
  have hR_conn : IsPreconnected R := by
    refine isPreconnected_Iic.image _ (Continuous.continuousOn ?_)
    rw [show (fun y : ℝ ↦ (⟨x, y⟩ : ℂ)) = fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I from
      funext (complex_mk_eq_add_mul_I x)]
    fun_prop
  have hR_disj : R ⊆ Cᶜ := by rintro _ ⟨y, hy, rfl⟩; exact hdisj y hy
  have hR_sub : R ⊆ connectedComponentIn Cᶜ ⟨x, y₀⟩ :=
    hR_conn.subset_connectedComponentIn ⟨y₀, le_rfl, rfl⟩ hR_disj
  have hR_unb : ¬ Bornology.IsBounded R := by
    intro hb; obtain ⟨M, hM⟩ := hb.exists_norm_le
    let y : ℝ := min y₀ (-(M + 1))
    have hnorm : ‖(⟨x, y⟩ : ℂ)‖ ≤ M := hM ⟨x, y⟩ ⟨y, min_le_left _ _, rfl⟩
    have hy_abs : |y| ≤ ‖(⟨x, y⟩ : ℂ)‖ := Complex.abs_im_le_norm (z := (⟨x, y⟩ : ℂ))
    have hneg : M + 1 ≤ -y := by linarith [min_le_right y₀ (-(M + 1))]
    have : M + 1 ≤ |y| := hneg.trans (neg_le_abs y)
    linarith
  rw [mem_filledHull_iff]
  exact fun hbd ↦ hR_unb (hbd.subset hR_sub)

private lemma notMem_filledHull_horizontalRay {C : Set ℂ} {x₀ y : ℝ}
    (hdisj : ∀ x : ℝ, x₀ ≤ x → (⟨x, y⟩ : ℂ) ∉ C) :
    (⟨x₀, y⟩ : ℂ) ∉ filledHull C := by
  let R : Set ℂ := (fun x : ℝ ↦ (⟨x, y⟩ : ℂ)) '' Ici x₀
  have hR_conn : IsPreconnected R := by
    refine isPreconnected_Ici.image _ (Continuous.continuousOn ?_)
    rw [show (fun x : ℝ ↦ (⟨x, y⟩ : ℂ)) = fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I from
      funext (fun x ↦ complex_mk_eq_add_mul_I x y)]
    fun_prop
  have hR_disj : R ⊆ Cᶜ := by rintro _ ⟨x, hx, rfl⟩; exact hdisj x hx
  have hR_sub : R ⊆ connectedComponentIn Cᶜ ⟨x₀, y⟩ :=
    hR_conn.subset_connectedComponentIn ⟨x₀, le_rfl, rfl⟩ hR_disj
  have hR_unb : ¬ Bornology.IsBounded R := by
    intro hb; obtain ⟨M, hM⟩ := hb.exists_norm_le
    let x : ℝ := max x₀ (M + 1)
    have hnorm : ‖(⟨x, y⟩ : ℂ)‖ ≤ M := hM ⟨x, y⟩ ⟨x, le_max_left _ _, rfl⟩
    have hx_abs : |x| ≤ ‖(⟨x, y⟩ : ℂ)‖ := Complex.abs_re_le_norm (z := (⟨x, y⟩ : ℂ))
    have hpos : M + 1 ≤ x := le_max_right _ _
    have : M + 1 ≤ |x| := hpos.trans (le_abs_self x)
    linarith
  rw [mem_filledHull_iff]
  exact fun hbd ↦ hR_unb (hbd.subset hR_sub)

private lemma sub_h_smul_I_eq {z₀ v : ℂ} {h : ℝ} :
    z₀ - h • (Complex.I * v) = ⟨z₀.re + h * v.im, z₀.im - h * v.re⟩ := by
  apply Complex.ext <;> simp

/-! ### 2. Tricomi Domain `Ω₁` for Problem `(P1)` -/

/-- Tricomi domain `Ω₁` for Problem `(P1)`: bounded open simply connected Jordan domain with
piecewise `C¹` boundary `σ₁ ∪ AC ∪ BC`, where `σ₁ ⊂ {y > 0}` connects `B = (0, 0)` to
`A = (2 x₀, 0)` (`x₀ < 0`) and `AC, BC ⊂ {x ≤ 0, y ≤ 0}` meet at `C`. -/
structure TricomiDomain1 (m₁ m₂ : ℕ) (x₀ : ℝ) where
  /-- Parametrization of the upper elliptic arc `σ₁` from `B = (0, 0)` to `A = (2 x₀, 0)`. -/
  upperArc : ℝ → ℂ
  /-- Piecewise `C¹` regularity of `σ₁` on `[0, 1]`. -/
  upperArc_piecewiseC1 : IsPiecewiseC1On upperArc 0 1
  /-- Starting endpoint `B = (0, 0)`. -/
  upperArc_zero : upperArc 0 = 0
  /-- Ending endpoint `A = (2 x₀, 0)`. -/
  upperArc_one : upperArc 1 = (2 * x₀ : ℂ)
  /-- Injectivity on `[0, 1)`. -/
  upperArc_injOn : InjOn upperArc (Ico 0 1)
  /-- `σ₁` lies strictly in the upper half-plane `{y > 0}` on `(0, 1)`. -/
  upperArc_im_pos : ∀ t ∈ Ioo 0 1, 0 < (upperArc t).im

namespace TricomiDomain1

/-- Closed piecewise `C¹` Jordan boundary loop `γ : [0, 3] → ℂ` of `Ω₁`:
`σ₁` on `[0, 1]`, `AC` on `[1, 2]`, and `BC` on `[2, 3]`. -/
def boundaryLoop {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) (t : ℝ) : ℂ :=
  if t ≤ 1 then D.upperArc t
  else if t ≤ 2 then paramAC1 m₁ m₂ x₀ (t - 1)
  else paramBC1 m₁ m₂ x₀ (t - 2)

/-- Definitional unfolding for `TricomiDomain1.boundaryLoop`. -/
theorem boundaryLoop_def {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) (t : ℝ) :
    D.boundaryLoop t =
      if t ≤ 1 then D.upperArc t
      else if t ≤ 2 then paramAC1 m₁ m₂ x₀ (t - 1)
      else paramBC1 m₁ m₂ x₀ (t - 2) := by
  unfold boundaryLoop; rfl

/-- The interior Jordan domain `Ω₁ = filledHull C \ C`. -/
def domain {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) : Set ℂ :=
  filledHull (D.boundaryLoop '' uIcc 0 3) \ (D.boundaryLoop '' uIcc 0 3)

/-- Definitional unfolding for `TricomiDomain1.domain`. -/
theorem domain_def {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) :
    D.domain = filledHull (D.boundaryLoop '' uIcc 0 3) \ (D.boundaryLoop '' uIcc 0 3) := by
  unfold domain; rfl

/-- Closed basepoint identity `boundaryLoop 0 = 0`. -/
theorem boundaryLoop_zero {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) :
    D.boundaryLoop 0 = 0 := by
  simp only [boundaryLoop_def, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte, D.upperArc_zero]

/-- Closed terminal identity `boundaryLoop 3 = 0`. -/
theorem boundaryLoop_three {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) :
    D.boundaryLoop 3 = 0 := by
  simp only [boundaryLoop_def, show ¬((3 : ℝ) ≤ 1) by norm_num, show ¬((3 : ℝ) ≤ 2) by norm_num,
    ↓reduceIte, show (3 : ℝ) - 2 = 1 by norm_num, paramBC1_one]

/-- `D.boundaryLoop` is piecewise `C¹` on `[0, 3]`. -/
theorem boundaryLoop_isPiecewiseC1On {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) :
    IsPiecewiseC1On D.boundaryLoop 0 3 := by
  have hAC : IsPiecewiseC1On (paramAC1 m₁ m₂ x₀) 0 1 :=
    IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1)
      (by simpa only [uIcc_of_le zero_le_one] using contDiff_paramAC1 m₁ m₂ x₀)
  have hBC : IsPiecewiseC1On (paramBC1 m₁ m₂ x₀) 0 1 :=
    IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1) (contDiff_paramBC1 m₁ m₂ x₀).contDiffOn
  have hglued := piecewise3_isPiecewiseC1On D.upperArc_piecewiseC1 hAC hBC
    (by rw [D.upperArc_one, paramAC1_zero]) (by rw [paramAC1_one, paramBC1_zero])
  exact hglued.congr fun t _ ↦ D.boundaryLoop_def t

/-- Jordan simplicity (`InjOn D.boundaryLoop (Ico 0 3)`) for `x₀ < 0`. -/
theorem boundaryLoop_injOn {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) :
    InjOn D.boundaryLoop (Ico 0 3) := by
  have hC1_im_neg : vertexC1Y m₁ m₂ x₀ < 0 := vertexC1Y_neg hx₀
  have hC1_re_neg : vertexC1X m₂ x₀ < 0 := vertexC1X_neg hx₀
  have hAC_im : ∀ s ∈ Ioo (0 : ℝ) 1, (paramAC1 m₁ m₂ x₀ s).im < 0 := fun s hs ↦ by
    simp only [paramAC1_apply]; exact mul_neg_of_neg_of_pos hC1_im_neg (sq_pos_iff.mpr hs.1.ne')
  have hBC_im : ∀ t ∈ Ico (0 : ℝ) 1, (paramBC1 m₁ m₂ x₀ t).im < 0 := fun t ht ↦ by
    simp only [paramBC1_apply]
    exact mul_neg_of_neg_of_pos hC1_im_neg (pow_pos (sub_pos.mpr ht.2) _)
  have hAC_re_lt : ∀ s ∈ Ico (0 : ℝ) 1, (paramAC1 m₁ m₂ x₀ s).re < vertexC1X m₂ x₀ := fun s hs ↦ by
    simp only [paramAC1_apply, vertexC1X_def]
    have hpow : (1 / 2 : ℝ) * s ^ (m₁ + 2) < 1 / 2 := by
      have : s ^ (m₁ + 2) < 1 := pow_lt_one₀ hs.1 hs.2 (by omega)
      linarith
    have hrp : (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) <
        (1 - (1 / 2 : ℝ) * s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)) :=
      Real.rpow_lt_rpow (by norm_num) (by linarith) (by positivity)
    nlinarith
  have hBC_re_ge : ∀ t ∈ Ico (0 : ℝ) 1, vertexC1X m₂ x₀ ≤ (paramBC1 m₁ m₂ x₀ t).re := fun t ht ↦ by
    simp only [paramBC1_apply]
    have hpow : (1 - t) ^ (m₁ + 2) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])
    nlinarith [hC1_re_neg]
  have hAC_inj : InjOn (paramAC1 m₁ m₂ x₀) (Ico 0 1) := fun s₁ hs₁ s₂ hs₂ hse ↦ by
    have him := congrArg Complex.im hse
    simp only [paramAC1_apply, mul_eq_mul_left_iff, hC1_im_neg.ne, or_false] at him
    nlinarith [hs₁.1, hs₂.1]
  have hBC_inj : InjOn (paramBC1 m₁ m₂ x₀) (Ico 0 1) := fun s₁ hs₁ s₂ hs₂ hse ↦ by
    have him := congrArg Complex.im hse
    simp only [paramBC1_apply, mul_eq_mul_left_iff, hC1_im_neg.ne, or_false] at him
    have h1 : 0 ≤ 1 - s₁ := sub_nonneg.mpr hs₁.2.le
    have h2 : 0 ≤ 1 - s₂ := sub_nonneg.mpr hs₂.2.le
    linarith [(pow_left_inj₀ h1 h2 (by omega : m₂ + 2 ≠ 0)).mp him]
  have hd12 : Disjoint (D.upperArc '' Ico 0 1) (paramAC1 m₁ m₂ x₀ '' Ico 0 1) := by
    rw [disjoint_left]; rintro z ⟨t, ht, rfl⟩ ⟨s, hs, hse⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rcases hs.1.eq_or_lt with rfl | hs_pos
      · rw [D.upperArc_zero, paramAC1_zero] at hse
        have : (2 : ℝ) * x₀ = 0 := by simpa using congrArg Complex.re hse
        linarith
      · have him := hAC_im s ⟨hs_pos, hs.2⟩; rw [hse, D.upperArc_zero] at him; simp at him
    · have him1 := D.upperArc_im_pos t ⟨ht_pos, ht.2⟩
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · rw [paramAC1_zero] at hse; rw [← hse] at him1; simp at him1
      · have him2 := hAC_im s ⟨hs_pos, hs.2⟩; rw [hse] at him2; linarith
  have hd13 : Disjoint (D.upperArc '' Ico 0 1) (paramBC1 m₁ m₂ x₀ '' Ico 0 1) := by
    rw [disjoint_left]; rintro z ⟨t, ht, rfl⟩ ⟨s, hs, hse⟩
    have him2 := hBC_im s hs
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hse, D.upperArc_zero] at him2; simp at him2
    · have him1 := D.upperArc_im_pos t ⟨ht_pos, ht.2⟩; rw [hse] at him2; linarith
  have hd23 : Disjoint (paramAC1 m₁ m₂ x₀ '' Ico 0 1) (paramBC1 m₁ m₂ x₀ '' Ico 0 1) := by
    rw [disjoint_left]; rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hte⟩
    have h1 := hAC_re_lt s hs; have h2 := hBC_re_ge t ht; rw [hte] at h2; linarith
  have hinj_aux := piecewise3_injOn (by rw [D.upperArc_one, paramAC1_zero])
    (by rw [paramAC1_one, paramBC1_zero]) D.upperArc_injOn hAC_inj hBC_inj hd12 hd13 hd23
  exact hinj_aux.congr fun t _ ↦ (D.boundaryLoop_def t).symm

/-- `D.boundaryLoop` is positively oriented (`jordanSign = 1`) for `x₀ < 0`. -/
theorem jordanSign_boundaryLoop_eq_one {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀)
    (hx₀ : x₀ < 0) : jordanSign D.boundaryLoop 0 3 = 1 := by
  have hAC := D.boundaryLoop_isPiecewiseC1On.absolutelyContinuousOnInterval
  have hinj := D.boundaryLoop_injOn hx₀
  let xc := vertexC1X m₂ x₀
  let yc := vertexC1Y m₁ m₂ x₀
  have hxc_neg : xc < 0 := vertexC1X_neg hx₀
  have hyc_neg : yc < 0 := vertexC1Y_neg hx₀
  let vx : ℝ := ((m₁ : ℝ) + 2) * (-xc) * (1 / 2 : ℝ) ^ (m₁ + 1)
  let vy : ℝ := ((m₂ : ℝ) + 2) * (-yc) * (1 / 2 : ℝ) ^ (m₂ + 1)
  let v : ℂ := ⟨vx, vy⟩
  have hnx : 0 < -xc := neg_pos.mpr hxc_neg
  have hny : 0 < -yc := neg_pos.mpr hyc_neg
  have hvx : 0 < vx := by dsimp [vx]; positivity
  have hvy : 0 < vy := by dsimp [vy]; positivity
  have hv_ne : v ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [v] at this; linarith
  have hd_bc : HasDerivAt (fun t ↦ paramBC1 m₁ m₂ x₀ (t - 2)) v (5 / 2) := by
    have h3 : HasDerivAt (fun t : ℝ ↦ 3 - t) (-1) (5 / 2) :=
      (hasDerivAt_id (5 / 2 : ℝ)).const_sub 3
    have hx : HasDerivAt (fun t ↦ xc * (3 - t) ^ (m₁ + 2)) vx (5 / 2) := by
      refine (((hasDerivAt_pow (m₁ + 2) (3 - (5 / 2 : ℝ))).comp (5 / 2)
        h3).const_mul xc).congr_deriv ?_
      rw [show (3 : ℝ) - 5 / 2 = 1 / 2 by norm_num]; dsimp [vx]; push_cast; ring
    have hy : HasDerivAt (fun t ↦ yc * (3 - t) ^ (m₂ + 2)) vy (5 / 2) := by
      refine (((hasDerivAt_pow (m₂ + 2) (3 - (5 / 2 : ℝ))).comp (5 / 2)
        h3).const_mul yc).congr_deriv ?_
      rw [show (3 : ℝ) - 5 / 2 = 1 / 2 by norm_num]; dsimp [vy]; push_cast; ring
    have heq : (fun t ↦ paramBC1 m₁ m₂ x₀ (t - 2)) =
        fun t ↦ (⟨xc * (3 - t) ^ (m₁ + 2), yc * (3 - t) ^ (m₂ + 2)⟩ : ℂ) := by
      ext t; simp only [paramBC1_apply, xc, yc, show 1 - (t - 2) = 3 - t by ring]
    rw [heq]; exact hasDerivAt_complex_mk hx hy
  have hd : HasDerivAt D.boundaryLoop v (5 / 2) := by
    refine hd_bc.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (2 : ℝ) < 5 / 2)
      (by norm_num : (5 / 2 : ℝ) < 3)] with t ht
    simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
      show ¬(t ≤ 2) by linarith [ht.1], ↓reduceIte]
  have hz0_re : (D.boundaryLoop (5 / 2)).re = xc * (1 / 2 : ℝ) ^ (m₁ + 2) := by
    simp only [D.boundaryLoop_def, show ¬((5 / 2 : ℝ) ≤ 1) by norm_num,
      show ¬((5 / 2 : ℝ) ≤ 2) by norm_num, ↓reduceIte, paramBC1_apply, xc]
    rw [show (1 : ℝ) - (5 / 2 - 2) = 1 / 2 by norm_num]
  have hz0_im : (D.boundaryLoop (5 / 2)).im = yc * (1 / 2 : ℝ) ^ (m₂ + 2) := by
    simp only [D.boundaryLoop_def, show ¬((5 / 2 : ℝ) ≤ 1) by norm_num,
      show ¬((5 / 2 : ℝ) ≤ 2) by norm_num, ↓reduceIte, paramBC1_apply, yc]
    rw [show (1 : ℝ) - (5 / 2 - 2) = 1 / 2 by norm_num]
  have hout : ∀ᶠ h : ℝ in 𝓝[>] 0,
      D.boundaryLoop (5 / 2) - h • (Complex.I * v) ∉
        filledHull (D.boundaryLoop '' uIcc 0 3) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    rw [sub_h_smul_I_eq]
    refine notMem_filledHull_verticalRay ?_
    rintro y hy ⟨t, ht, heq⟩
    rw [uIcc_of_le (by norm_num)] at ht
    have hy_neg : y < 0 := by
      have hz_im : (D.boundaryLoop (5 / 2)).im < 0 := by
        rw [hz0_im]; exact mul_neg_of_neg_of_pos hyc_neg (by positivity)
      dsimp [v] at hy; linarith [mul_pos hh_pos hvx]
    have hx_gt : xc * (1 / 2 : ℝ) ^ (m₁ + 2) < (D.boundaryLoop (5 / 2)).re + h * v.im := by
      rw [hz0_re]; dsimp [v]; linarith [mul_pos hh_pos hvy]
    have hy_lt : y < yc * (1 / 2 : ℝ) ^ (m₂ + 2) := by
      rw [← hz0_im]; dsimp [v] at hy; linarith [mul_pos hh_pos hvx]
    rw [D.boundaryLoop_def] at heq
    split_ifs at heq with ht1 ht2
    · have him_eq : (D.upperArc t).im = y := by rw [heq]
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [D.upperArc_zero] at him_eq; simp at him_eq; linarith
      · rcases ht1.eq_or_lt with rfl | ht_lt
        · rw [D.upperArc_one] at him_eq; simp at him_eq; linarith
        · linarith [D.upperArc_im_pos t ⟨ht_pos, ht_lt⟩]
    · have hre_eq : (paramAC1 m₁ m₂ x₀ (t - 1)).re = (D.boundaryLoop (5 / 2)).re + h * v.im := by
        rw [heq]
      simp only [paramAC1_apply] at hre_eq
      have hs0 : 0 ≤ t - 1 := by linarith
      have hs1 : t - 1 ≤ 1 := by linarith
      have hpow_le : (t - 1) ^ (m₁ + 2) ≤ 1 := pow_le_one₀ hs0 hs1
      have hrp : (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) ≤
          (1 - (1 / 2 : ℝ) * (t - 1) ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
      have hre_xc :
          2 * x₀ * (1 - (1 / 2 : ℝ) * (t - 1) ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)) ≤ xc := by
        rw [show xc = (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) * (2 * x₀) from vertexC1X_def m₂ x₀]
        nlinarith
      have hxc_lt : xc < xc * (1 / 2 : ℝ) ^ (m₁ + 2) := by
        have hp1 : (1 / 2 : ℝ) ^ (m₁ + 2) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
        nlinarith [hxc_neg]
      linarith
    · have hre_eq : (paramBC1 m₁ m₂ x₀ (t - 2)).re = (D.boundaryLoop (5 / 2)).re + h * v.im := by
        rw [heq]
      have him_eq : (paramBC1 m₁ m₂ x₀ (t - 2)).im = y := by rw [heq]
      simp only [paramBC1_apply, show 1 - (t - 2) = 3 - t by ring] at hre_eq him_eq
      have hr0 : 0 ≤ 3 - t := by linarith [ht.2]
      have hpow1 : (3 - t) ^ (m₁ + 2) < (1 / 2 : ℝ) ^ (m₁ + 2) := by
        have : xc * (3 - t) ^ (m₁ + 2) > xc * (1 / 2 : ℝ) ^ (m₁ + 2) := by
          change xc * (3 - t) ^ (m₁ + 2) = _ at hre_eq; linarith
        nlinarith [hxc_neg]
      have hr_lt : 3 - t < 1 / 2 := by
        by_contra hge; push Not at hge
        exact hpow1.not_ge (pow_le_pow_left₀ (by norm_num) hge _)
      have hpow2 : (3 - t) ^ (m₂ + 2) < (1 / 2 : ℝ) ^ (m₂ + 2) :=
        pow_lt_pow_left₀ hr_lt hr0 (by omega)
      have : yc * (1 / 2 : ℝ) ^ (m₂ + 2) < yc * (3 - t) ^ (m₂ + 2) := by nlinarith [hyc_neg]
      change yc * (3 - t) ^ (m₂ + 2) = y at him_eq
      linarith
  exact jordanSign_eq_one_of_eventually_notMem_filledHull (by norm_num) hAC
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) hinj ⟨by norm_num, by norm_num⟩
    hd hv_ne hout

end TricomiDomain1

/-! ### 3. Tricomi Domain `Ω₂` for Problem `(P2)` -/

/-- Tricomi domain `Ω₂` for Problem `(P2)`: bounded open simply connected Jordan domain with
piecewise `C¹` boundary `σ₂ ∪ BC' ∪ AC'`, where `σ₂ ⊂ {y > 0}` connects `A' = (2 x₀, 0)` to
`B' = (0, 0)` (`x₀ > 0`) and `AC', BC' ⊂ {x ≥ 0, y ≤ 0}` meet at `C'`. -/
structure TricomiDomain2 (m₁ m₂ : ℕ) (x₀ : ℝ) where
  /-- Parametrization of the upper elliptic arc `σ₂` from `A' = (2 x₀, 0)` to `B' = (0, 0)`. -/
  upperArc : ℝ → ℂ
  /-- Piecewise `C¹` regularity of `σ₂` on `[0, 1]`. -/
  upperArc_piecewiseC1 : IsPiecewiseC1On upperArc 0 1
  /-- Starting endpoint `A' = (2 x₀, 0)`. -/
  upperArc_zero : upperArc 0 = (2 * x₀ : ℂ)
  /-- Ending endpoint `B' = (0, 0)`. -/
  upperArc_one : upperArc 1 = 0
  /-- Injectivity on `[0, 1)`. -/
  upperArc_injOn : InjOn upperArc (Ico 0 1)
  /-- `σ₂` lies strictly in the upper half-plane `{y > 0}` on `(0, 1)`. -/
  upperArc_im_pos : ∀ t ∈ Ioo 0 1, 0 < (upperArc t).im

namespace TricomiDomain2

/-- Closed piecewise `C¹` Jordan boundary loop `γ : [0, 3] → ℂ` of `Ω₂`:
`σ₂` on `[0, 1]`, `BC'` on `[1, 2]`, and `AC'` on `[2, 3]`. -/
def boundaryLoop {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀) (t : ℝ) : ℂ :=
  if t ≤ 1 then D.upperArc t
  else if t ≤ 2 then paramBC2 m₁ m₂ x₀ (t - 1)
  else paramAC2 m₁ m₂ x₀ (t - 2)

/-- Definitional unfolding for `TricomiDomain2.boundaryLoop`. -/
theorem boundaryLoop_def {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀) (t : ℝ) :
    D.boundaryLoop t =
      if t ≤ 1 then D.upperArc t
      else if t ≤ 2 then paramBC2 m₁ m₂ x₀ (t - 1)
      else paramAC2 m₁ m₂ x₀ (t - 2) := by
  unfold boundaryLoop; rfl

/-- The interior Jordan domain `Ω₂ = filledHull C \ C`. -/
def domain {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀) : Set ℂ :=
  filledHull (D.boundaryLoop '' uIcc 0 3) \ (D.boundaryLoop '' uIcc 0 3)

/-- Definitional unfolding for `TricomiDomain2.domain`. -/
theorem domain_def {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀) :
    D.domain = filledHull (D.boundaryLoop '' uIcc 0 3) \ (D.boundaryLoop '' uIcc 0 3) := by
  unfold domain; rfl

/-- Closed basepoint identity `boundaryLoop 0 = 2 x₀`. -/
theorem boundaryLoop_zero {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀) :
    D.boundaryLoop 0 = (2 * x₀ : ℂ) := by
  simp only [boundaryLoop_def, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte, D.upperArc_zero]

/-- Closed terminal identity `boundaryLoop 3 = 2 x₀`. -/
theorem boundaryLoop_three {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀) :
    D.boundaryLoop 3 = (2 * x₀ : ℂ) := by
  simp only [boundaryLoop_def, show ¬((3 : ℝ) ≤ 1) by norm_num, show ¬((3 : ℝ) ≤ 2) by norm_num,
    ↓reduceIte, show (3 : ℝ) - 2 = 1 by norm_num, paramAC2_one]

/-- `D.boundaryLoop` is piecewise `C¹` on `[0, 3]`. -/
theorem boundaryLoop_isPiecewiseC1On {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀) :
    IsPiecewiseC1On D.boundaryLoop 0 3 := by
  have hBC : IsPiecewiseC1On (paramBC2 m₁ m₂ x₀) 0 1 :=
    IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1) (contDiff_paramBC2 m₁ m₂ x₀).contDiffOn
  have hAC : IsPiecewiseC1On (paramAC2 m₁ m₂ x₀) 0 1 :=
    IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1)
      (by simpa only [uIcc_of_le zero_le_one] using contDiff_paramAC2 m₁ m₂ x₀)
  have hglued := piecewise3_isPiecewiseC1On D.upperArc_piecewiseC1 hBC hAC
    (by rw [D.upperArc_one, paramBC2_zero]) (by rw [paramBC2_one, paramAC2_zero])
  exact hglued.congr fun t _ ↦ D.boundaryLoop_def t

/-- Jordan simplicity (`InjOn D.boundaryLoop (Ico 0 3)`) for `0 < x₀`. -/
theorem boundaryLoop_injOn {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀) (hx₀ : 0 < x₀) :
    InjOn D.boundaryLoop (Ico 0 3) := by
  have hC2_im_neg : vertexC2Y m₁ m₂ x₀ < 0 := vertexC2Y_neg hx₀
  have hC2_re_pos : 0 < vertexC2X m₂ x₀ := vertexC2X_pos hx₀
  have hBC_im : ∀ t ∈ Ioo (0 : ℝ) 1, (paramBC2 m₁ m₂ x₀ t).im < 0 := fun t ht ↦ by
    simp only [paramBC2_apply]; exact mul_neg_of_neg_of_pos hC2_im_neg (pow_pos ht.1 _)
  have hAC_im : ∀ s ∈ Ico (0 : ℝ) 1, (paramAC2 m₁ m₂ x₀ s).im < 0 := fun s hs ↦ by
    simp only [paramAC2_apply]
    exact mul_neg_of_neg_of_pos hC2_im_neg (sq_pos_iff.mpr (sub_ne_zero.mpr hs.2.ne'))
  have hBC_re_lt : ∀ t ∈ Ico (0 : ℝ) 1, (paramBC2 m₁ m₂ x₀ t).re < vertexC2X m₂ x₀ := fun t ht ↦ by
    simp only [paramBC2_apply]
    have hpow : t ^ (m₁ + 2) < 1 := pow_lt_one₀ ht.1 ht.2 (by omega)
    nlinarith [hC2_re_pos]
  have hAC_re_ge : ∀ s ∈ Ico (0 : ℝ) 1, vertexC2X m₂ x₀ ≤ (paramAC2 m₁ m₂ x₀ s).re := fun s hs ↦ by
    simp only [paramAC2_apply, vertexC2X_def]
    have hpow : (1 - s) ^ (m₁ + 2) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hs.2.le) (by linarith [hs.1])
    have hrp : (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) ≤
        (1 - (1 / 2 : ℝ) * (1 - s) ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
    nlinarith
  have hBC_inj : InjOn (paramBC2 m₁ m₂ x₀) (Ico 0 1) := fun s₁ hs₁ s₂ hs₂ hse ↦ by
    have him := congrArg Complex.im hse
    simp only [paramBC2_apply, mul_eq_mul_left_iff, hC2_im_neg.ne, or_false] at him
    exact (pow_left_inj₀ hs₁.1 hs₂.1 (by omega : m₂ + 2 ≠ 0)).mp him
  have hAC_inj : InjOn (paramAC2 m₁ m₂ x₀) (Ico 0 1) := fun s₁ hs₁ s₂ hs₂ hse ↦ by
    have him := congrArg Complex.im hse
    simp only [paramAC2_apply, mul_eq_mul_left_iff, hC2_im_neg.ne, or_false] at him
    nlinarith [hs₁.2, hs₂.2]
  have hd12 : Disjoint (D.upperArc '' Ico 0 1) (paramBC2 m₁ m₂ x₀ '' Ico 0 1) := by
    rw [disjoint_left]; rintro z ⟨t, ht, rfl⟩ ⟨s, hs, hse⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rcases hs.1.eq_or_lt with rfl | hs_pos
      · rw [D.upperArc_zero, paramBC2_zero] at hse
        have : (2 : ℝ) * x₀ = 0 := by simpa using congrArg Complex.re hse
        linarith
      · have him := hBC_im s ⟨hs_pos, hs.2⟩; rw [hse, D.upperArc_zero] at him; simp at him
    · have him1 := D.upperArc_im_pos t ⟨ht_pos, ht.2⟩
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · rw [paramBC2_zero] at hse; rw [← hse] at him1; simp at him1
      · have him2 := hBC_im s ⟨hs_pos, hs.2⟩; rw [hse] at him2; linarith
  have hd13 : Disjoint (D.upperArc '' Ico 0 1) (paramAC2 m₁ m₂ x₀ '' Ico 0 1) := by
    rw [disjoint_left]; rintro z ⟨t, ht, rfl⟩ ⟨s, hs, hse⟩
    have him2 := hAC_im s hs
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hse, D.upperArc_zero] at him2; simp at him2
    · have him1 := D.upperArc_im_pos t ⟨ht_pos, ht.2⟩; rw [hse] at him2; linarith
  have hd23 : Disjoint (paramBC2 m₁ m₂ x₀ '' Ico 0 1) (paramAC2 m₁ m₂ x₀ '' Ico 0 1) := by
    rw [disjoint_left]; rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hte⟩
    have h1 := hBC_re_lt s hs; have h2 := hAC_re_ge t ht; rw [hte] at h2; linarith
  have hinj_aux := piecewise3_injOn (by rw [D.upperArc_one, paramBC2_zero])
    (by rw [paramBC2_one, paramAC2_zero]) D.upperArc_injOn hBC_inj hAC_inj hd12 hd13 hd23
  exact hinj_aux.congr fun t _ ↦ (D.boundaryLoop_def t).symm

/-- `D.boundaryLoop` is positively oriented (`jordanSign = 1`) for `0 < x₀`. -/
theorem jordanSign_boundaryLoop_eq_one {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀)
    (hx₀ : 0 < x₀) : jordanSign D.boundaryLoop 0 3 = 1 := by
  have hAC := D.boundaryLoop_isPiecewiseC1On.absolutelyContinuousOnInterval
  have hinj := D.boundaryLoop_injOn hx₀
  let xc := vertexC2X m₂ x₀
  let yc := vertexC2Y m₁ m₂ x₀
  have hxc_pos : 0 < xc := vertexC2X_pos hx₀
  have hyc_neg : yc < 0 := vertexC2Y_neg hx₀
  let vx : ℝ := ((m₁ : ℝ) + 2) * xc * (1 / 2 : ℝ) ^ (m₁ + 1)
  let vy : ℝ := ((m₂ : ℝ) + 2) * yc * (1 / 2 : ℝ) ^ (m₂ + 1)
  let v : ℂ := ⟨vx, vy⟩
  have hny : 0 < -yc := neg_pos.mpr hyc_neg
  have hvx : 0 < vx := by dsimp [vx]; positivity
  have hvy : vy < 0 := by
    rw [show vy = -(((m₂ : ℝ) + 2) * (-yc) * (1 / 2 : ℝ) ^ (m₂ + 1)) by dsimp [vy]; ring]
    exact neg_neg_of_pos (by positivity)
  have hv_ne : v ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [v] at this; linarith
  have hd_bc : HasDerivAt (fun t ↦ paramBC2 m₁ m₂ x₀ (t - 1)) v (3 / 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 (3 / 2) :=
      (hasDerivAt_id (3 / 2 : ℝ)).sub_const 1
    have hx : HasDerivAt (fun t ↦ xc * (t - 1) ^ (m₁ + 2)) vx (3 / 2) := by
      refine (((hasDerivAt_pow (m₁ + 2) ((3 / 2 : ℝ) - 1)).comp (3 / 2)
        h1).const_mul xc).congr_deriv ?_
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; dsimp [vx]; push_cast; ring
    have hy : HasDerivAt (fun t ↦ yc * (t - 1) ^ (m₂ + 2)) vy (3 / 2) := by
      refine (((hasDerivAt_pow (m₂ + 2) ((3 / 2 : ℝ) - 1)).comp (3 / 2)
        h1).const_mul yc).congr_deriv ?_
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; dsimp [vy]; push_cast; ring
    have heq : (fun t ↦ paramBC2 m₁ m₂ x₀ (t - 1)) =
        fun t ↦ (⟨xc * (t - 1) ^ (m₁ + 2), yc * (t - 1) ^ (m₂ + 2)⟩ : ℂ) := by
      ext t; simp only [paramBC2_apply, xc, yc]
    rw [heq]; exact hasDerivAt_complex_mk hx hy
  have hd : HasDerivAt D.boundaryLoop v (3 / 2) := by
    refine hd_bc.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2)] with t ht
    simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
      show t ≤ 2 by linarith [ht.2], ↓reduceIte]
  have hz0_re : (D.boundaryLoop (3 / 2)).re = xc * (1 / 2 : ℝ) ^ (m₁ + 2) := by
    simp only [D.boundaryLoop_def, show ¬((3 / 2 : ℝ) ≤ 1) by norm_num,
      show (3 / 2 : ℝ) ≤ 2 by norm_num, ↓reduceIte, paramBC2_apply, xc]
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  have hz0_im : (D.boundaryLoop (3 / 2)).im = yc * (1 / 2 : ℝ) ^ (m₂ + 2) := by
    simp only [D.boundaryLoop_def, show ¬((3 / 2 : ℝ) ≤ 1) by norm_num,
      show (3 / 2 : ℝ) ≤ 2 by norm_num, ↓reduceIte, paramBC2_apply, yc]
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  have hout : ∀ᶠ h : ℝ in 𝓝[>] 0,
      D.boundaryLoop (3 / 2) - h • (Complex.I * v) ∉
        filledHull (D.boundaryLoop '' uIcc 0 3) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    rw [sub_h_smul_I_eq]
    refine notMem_filledHull_verticalRay ?_
    rintro y hy ⟨t, ht, heq⟩
    rw [uIcc_of_le (by norm_num)] at ht
    have hy_neg : y < 0 := by
      have hz_im : (D.boundaryLoop (3 / 2)).im < 0 := by
        rw [hz0_im]; exact mul_neg_of_neg_of_pos hyc_neg (by positivity)
      dsimp [v] at hy; linarith [mul_pos hh_pos hvx]
    have hx_lt : (D.boundaryLoop (3 / 2)).re + h * v.im < xc * (1 / 2 : ℝ) ^ (m₁ + 2) := by
      rw [hz0_re]; dsimp [v]; linarith [mul_neg_of_pos_of_neg hh_pos hvy]
    have hy_lt : y < yc * (1 / 2 : ℝ) ^ (m₂ + 2) := by
      rw [← hz0_im]; dsimp [v] at hy; linarith [mul_pos hh_pos hvx]
    rw [D.boundaryLoop_def] at heq
    split_ifs at heq with ht1 ht2
    · have him_eq : (D.upperArc t).im = y := by rw [heq]
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [D.upperArc_zero] at him_eq; simp at him_eq; linarith
      · rcases ht1.eq_or_lt with rfl | ht_lt
        · rw [D.upperArc_one] at him_eq; simp at him_eq; linarith
        · linarith [D.upperArc_im_pos t ⟨ht_pos, ht_lt⟩]
    · have hre_eq : (paramBC2 m₁ m₂ x₀ (t - 1)).re = (D.boundaryLoop (3 / 2)).re + h * v.im := by
        rw [heq]
      have him_eq : (paramBC2 m₁ m₂ x₀ (t - 1)).im = y := by rw [heq]
      simp only [paramBC2_apply] at hre_eq him_eq
      have hr0 : 0 ≤ t - 1 := by linarith
      have hpow1 : (t - 1) ^ (m₁ + 2) < (1 / 2 : ℝ) ^ (m₁ + 2) := by
        have : xc * (t - 1) ^ (m₁ + 2) < xc * (1 / 2 : ℝ) ^ (m₁ + 2) := by
          change xc * (t - 1) ^ (m₁ + 2) = _ at hre_eq; linarith
        nlinarith [hxc_pos]
      have hr_lt : t - 1 < 1 / 2 := by
        by_contra hge; push Not at hge
        exact hpow1.not_ge (pow_le_pow_left₀ (by norm_num) hge _)
      have hpow2 : (t - 1) ^ (m₂ + 2) < (1 / 2 : ℝ) ^ (m₂ + 2) :=
        pow_lt_pow_left₀ hr_lt hr0 (by omega)
      have : yc * (1 / 2 : ℝ) ^ (m₂ + 2) < yc * (t - 1) ^ (m₂ + 2) := by nlinarith [hyc_neg]
      change yc * (t - 1) ^ (m₂ + 2) = y at him_eq
      linarith
    · have hre_eq : (paramAC2 m₁ m₂ x₀ (t - 2)).re = (D.boundaryLoop (3 / 2)).re + h * v.im := by
        rw [heq]
      simp only [paramAC2_apply] at hre_eq
      have hs0 : 0 ≤ 1 - (t - 2) := by linarith [ht.2]
      have hs1 : 1 - (t - 2) ≤ 1 := by linarith
      have hpow_le : (1 - (t - 2)) ^ (m₁ + 2) ≤ 1 := pow_le_one₀ hs0 hs1
      have hrp : (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) ≤
          (1 - (1 / 2 : ℝ) * (1 - (t - 2)) ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
      have hre_xc : xc ≤ 2 * x₀ *
          (1 - (1 / 2 : ℝ) * (1 - (t - 2)) ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)) := by
        rw [show xc = (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) * (2 * x₀) from vertexC2X_def m₂ x₀]
        nlinarith
      have hxc_gt : xc * (1 / 2 : ℝ) ^ (m₁ + 2) < xc := by
        have hp1 : (1 / 2 : ℝ) ^ (m₁ + 2) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
        nlinarith [hxc_pos]
      linarith
  exact jordanSign_eq_one_of_eventually_notMem_filledHull (by norm_num) hAC
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) hinj ⟨by norm_num, by norm_num⟩
    hd hv_ne hout

end TricomiDomain2

/-! ### 4. Tricomi Domains `Ω₃, Ω₄` for Problem `(P3)` and Model Witnesses -/

/-- Tricomi domain `Ω₃` (including the characteristic triangle `Ω₄`) for Problem `(P3)`: bounded
open simply connected Jordan domain with piecewise `C¹` boundary `σ₃ ∪ AC'' ∪ BC''`, where
`σ₃ ⊂ {x ≤ 0}` connects `B'' = (0, 0)` to `A'' = (0, 2 y₀)` (`y₀ < 0`) and `AC'', BC''` meet at
`C''`. -/
structure TricomiDomain3 (m₁ m₂ : ℕ) (y₀ : ℝ) where
  /-- Parametrization of the left boundary arc `σ₃` from `B'' = (0, 0)` to `A'' = (0, 2 y₀)`. -/
  leftArc : ℝ → ℂ
  /-- Piecewise `C¹` regularity of `σ₃` on `[0, 1]`. -/
  leftArc_piecewiseC1 : IsPiecewiseC1On leftArc 0 1
  /-- Starting endpoint `B'' = (0, 0)`. -/
  leftArc_zero : leftArc 0 = 0
  /-- Ending endpoint `A'' = (0, 2 y₀)`. -/
  leftArc_one : leftArc 1 = ⟨0, 2 * y₀⟩
  /-- Injectivity on `[0, 1]`. -/
  leftArc_injOn : InjOn leftArc (Icc 0 1)
  /-- `σ₃` lies in `{x ≤ 0}` on `(0, 1)` (strict `{x < 0}` for `Ω₃`, `{x = 0}` for `Ω₄`). -/
  leftArc_re_nonpos : ∀ t ∈ Ioo 0 1, (leftArc t).re ≤ 0

namespace TricomiDomain3

/-- Closed piecewise `C¹` Jordan boundary loop `γ : [0, 3] → ℂ` of `Ω₃` / `Ω₄`:
`σ₃` on `[0, 1]`, `AC''` on `[1, 2]`, and `BC''` on `[2, 3]`. -/
def boundaryLoop {m₁ m₂ : ℕ} {y₀ : ℝ} (D : TricomiDomain3 m₁ m₂ y₀) (t : ℝ) : ℂ :=
  if t ≤ 1 then D.leftArc t
  else if t ≤ 2 then paramAC3 m₁ m₂ y₀ (t - 1)
  else paramBC3 m₁ m₂ y₀ (t - 2)

/-- Definitional unfolding for `TricomiDomain3.boundaryLoop`. -/
theorem boundaryLoop_def {m₁ m₂ : ℕ} {y₀ : ℝ} (D : TricomiDomain3 m₁ m₂ y₀) (t : ℝ) :
    D.boundaryLoop t =
      if t ≤ 1 then D.leftArc t
      else if t ≤ 2 then paramAC3 m₁ m₂ y₀ (t - 1)
      else paramBC3 m₁ m₂ y₀ (t - 2) := by
  unfold boundaryLoop; rfl

/-- The interior Jordan domain `Ω₃ = filledHull C \ C`. -/
def domain {m₁ m₂ : ℕ} {y₀ : ℝ} (D : TricomiDomain3 m₁ m₂ y₀) : Set ℂ :=
  filledHull (D.boundaryLoop '' uIcc 0 3) \ (D.boundaryLoop '' uIcc 0 3)

/-- Definitional unfolding for `TricomiDomain3.domain`. -/
theorem domain_def {m₁ m₂ : ℕ} {y₀ : ℝ} (D : TricomiDomain3 m₁ m₂ y₀) :
    D.domain = filledHull (D.boundaryLoop '' uIcc 0 3) \ (D.boundaryLoop '' uIcc 0 3) := by
  unfold domain; rfl

/-- Closed basepoint identity `boundaryLoop 0 = 0`. -/
theorem boundaryLoop_zero {m₁ m₂ : ℕ} {y₀ : ℝ} (D : TricomiDomain3 m₁ m₂ y₀) :
    D.boundaryLoop 0 = 0 := by
  simp only [boundaryLoop_def, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte, D.leftArc_zero]

/-- Closed terminal identity `boundaryLoop 3 = 0`. -/
theorem boundaryLoop_three {m₁ m₂ : ℕ} {y₀ : ℝ} (D : TricomiDomain3 m₁ m₂ y₀) :
    D.boundaryLoop 3 = 0 := by
  simp only [boundaryLoop_def, show ¬((3 : ℝ) ≤ 1) by norm_num, show ¬((3 : ℝ) ≤ 2) by norm_num,
    ↓reduceIte, show (3 : ℝ) - 2 = 1 by norm_num, paramBC3_one]

/-- `D.boundaryLoop` is piecewise `C¹` on `[0, 3]`. -/
theorem boundaryLoop_isPiecewiseC1On {m₁ m₂ : ℕ} {y₀ : ℝ} (D : TricomiDomain3 m₁ m₂ y₀) :
    IsPiecewiseC1On D.boundaryLoop 0 3 := by
  have hAC : IsPiecewiseC1On (paramAC3 m₁ m₂ y₀) 0 1 :=
    IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1)
      (by simpa only [uIcc_of_le zero_le_one] using contDiff_paramAC3 m₁ m₂ y₀)
  have hBC : IsPiecewiseC1On (paramBC3 m₁ m₂ y₀) 0 1 :=
    IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1) (contDiff_paramBC3 m₁ m₂ y₀).contDiffOn
  have hglued := piecewise3_isPiecewiseC1On D.leftArc_piecewiseC1 hAC hBC
    (by rw [D.leftArc_one, paramAC3_zero]) (by rw [paramAC3_one, paramBC3_zero])
  exact hglued.congr fun t _ ↦ D.boundaryLoop_def t

/-- Jordan simplicity (`InjOn D.boundaryLoop (Ico 0 3)`) for `y₀ < 0`. -/
theorem boundaryLoop_injOn {m₁ m₂ : ℕ} {y₀ : ℝ} (D : TricomiDomain3 m₁ m₂ y₀) (hy₀ : y₀ < 0) :
    InjOn D.boundaryLoop (Ico 0 3) := by
  have hC3_re_pos : 0 < vertexC3X m₁ m₂ y₀ := vertexC3X_pos hy₀
  have hC3_im_neg : vertexC3Y m₁ y₀ < 0 := vertexC3Y_neg hy₀
  have hAC_re : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (paramAC3 m₁ m₂ y₀ s).re := fun s hs ↦ by
    simp only [paramAC3_apply]; exact mul_pos hC3_re_pos (sq_pos_iff.mpr hs.1.ne')
  have hBC_re : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (paramBC3 m₁ m₂ y₀ t).re := fun t ht ↦ by
    simp only [paramBC3_apply]; exact mul_pos hC3_re_pos (pow_pos (sub_pos.mpr ht.2) _)
  have hAC_im_lt : ∀ s ∈ Ico (0 : ℝ) 1, (paramAC3 m₁ m₂ y₀ s).im < vertexC3Y m₁ y₀ := fun s hs ↦ by
    simp only [paramAC3_apply, vertexC3Y_def]
    have hpow : (1 / 2 : ℝ) * s ^ (m₂ + 2) < 1 / 2 := by
      have : s ^ (m₂ + 2) < 1 := pow_lt_one₀ hs.1 hs.2 (by omega)
      linarith
    have hrp : (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₁ + 2)) <
        (1 - (1 / 2 : ℝ) * s ^ (m₂ + 2)) ^ ((2 : ℝ) / (m₁ + 2)) :=
      Real.rpow_lt_rpow (by norm_num) (by linarith) (by positivity)
    nlinarith
  have hBC_im_ge : ∀ t ∈ Ico (0 : ℝ) 1, vertexC3Y m₁ y₀ ≤ (paramBC3 m₁ m₂ y₀ t).im := fun t ht ↦ by
    simp only [paramBC3_apply]
    have hpow : (1 - t) ^ (m₂ + 2) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])
    nlinarith [hC3_im_neg]
  have hAC_inj : InjOn (paramAC3 m₁ m₂ y₀) (Ico 0 1) := fun s₁ hs₁ s₂ hs₂ hse ↦ by
    have hre := congrArg Complex.re hse
    simp only [paramAC3_apply, mul_eq_mul_left_iff, hC3_re_pos.ne', or_false] at hre
    nlinarith [hs₁.1, hs₂.1]
  have hBC_inj : InjOn (paramBC3 m₁ m₂ y₀) (Ico 0 1) := fun s₁ hs₁ s₂ hs₂ hse ↦ by
    have hre := congrArg Complex.re hse
    simp only [paramBC3_apply, mul_eq_mul_left_iff, hC3_re_pos.ne', or_false] at hre
    have h1 : 0 ≤ 1 - s₁ := sub_nonneg.mpr hs₁.2.le
    have h2 : 0 ≤ 1 - s₂ := sub_nonneg.mpr hs₂.2.le
    linarith [(pow_left_inj₀ h1 h2 (by omega : m₁ + 2 ≠ 0)).mp hre]
  have hleft_nonpos : ∀ t ∈ Ico (0 : ℝ) 1, (D.leftArc t).re ≤ 0 := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [D.leftArc_zero]; simp
    · exact D.leftArc_re_nonpos t ⟨ht_pos, ht.2⟩
  have hd12 : Disjoint (D.leftArc '' Ico 0 1) (paramAC3 m₁ m₂ y₀ '' Ico 0 1) := by
    rw [disjoint_left]; rintro z ⟨t, ht, rfl⟩ ⟨s, hs, hse⟩
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · rw [paramAC3_zero, ← D.leftArc_one] at hse
      have ht1 := D.leftArc_injOn (Ico_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) hse.symm
      exact ht.2.ne ht1
    · have h1 := hleft_nonpos t ht; have h2 := hAC_re s ⟨hs_pos, hs.2⟩; rw [hse] at h2; linarith
  have hd13 : Disjoint (D.leftArc '' Ico 0 1) (paramBC3 m₁ m₂ y₀ '' Ico 0 1) := by
    rw [disjoint_left]; rintro z ⟨t, ht, rfl⟩ ⟨s, hs, hse⟩
    have h1 := hleft_nonpos t ht; have h2 := hBC_re s hs; rw [hse] at h2; linarith
  have hd23 : Disjoint (paramAC3 m₁ m₂ y₀ '' Ico 0 1) (paramBC3 m₁ m₂ y₀ '' Ico 0 1) := by
    rw [disjoint_left]; rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hte⟩
    have h1 := hAC_im_lt s hs; have h2 := hBC_im_ge t ht; rw [hte] at h2; linarith
  have hinj_aux := piecewise3_injOn (by rw [D.leftArc_one, paramAC3_zero])
    (by rw [paramAC3_one, paramBC3_zero]) (D.leftArc_injOn.mono Ico_subset_Icc_self) hAC_inj
    hBC_inj hd12 hd13 hd23
  exact hinj_aux.congr fun t _ ↦ (D.boundaryLoop_def t).symm

/-- `D.boundaryLoop` is positively oriented (`jordanSign = 1`) for `y₀ < 0`. -/
theorem jordanSign_boundaryLoop_eq_one {m₁ m₂ : ℕ} {y₀ : ℝ} (D : TricomiDomain3 m₁ m₂ y₀)
    (hy₀ : y₀ < 0) : jordanSign D.boundaryLoop 0 3 = 1 := by
  have hAC := D.boundaryLoop_isPiecewiseC1On.absolutelyContinuousOnInterval
  have hinj := D.boundaryLoop_injOn hy₀
  let xc := vertexC3X m₁ m₂ y₀
  let yc := vertexC3Y m₁ y₀
  have hxc_pos : 0 < xc := vertexC3X_pos hy₀
  have hyc_neg : yc < 0 := vertexC3Y_neg hy₀
  let vx : ℝ := -((m₁ : ℝ) + 2) * xc * (1 / 2 : ℝ) ^ (m₁ + 1)
  let vy : ℝ := -((m₂ : ℝ) + 2) * yc * (1 / 2 : ℝ) ^ (m₂ + 1)
  let v : ℂ := ⟨vx, vy⟩
  have hny : 0 < -yc := neg_pos.mpr hyc_neg
  have hvx : vx < 0 := by
    rw [show vx = -(((m₁ : ℝ) + 2) * xc * (1 / 2 : ℝ) ^ (m₁ + 1)) by dsimp [vx]; ring]
    exact neg_neg_of_pos (by positivity)
  have hvy : 0 < vy := by
    rw [show vy = ((m₂ : ℝ) + 2) * (-yc) * (1 / 2 : ℝ) ^ (m₂ + 1) by dsimp [vy]; ring]
    positivity
  have hv_ne : v ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [v] at this; linarith
  have hd_bc : HasDerivAt (fun t ↦ paramBC3 m₁ m₂ y₀ (t - 2)) v (5 / 2) := by
    have h3 : HasDerivAt (fun t : ℝ ↦ 3 - t) (-1) (5 / 2) :=
      (hasDerivAt_id (5 / 2 : ℝ)).const_sub 3
    have hx : HasDerivAt (fun t ↦ xc * (3 - t) ^ (m₁ + 2)) vx (5 / 2) := by
      refine (((hasDerivAt_pow (m₁ + 2) (3 - (5 / 2 : ℝ))).comp (5 / 2)
        h3).const_mul xc).congr_deriv ?_
      rw [show (3 : ℝ) - 5 / 2 = 1 / 2 by norm_num]; dsimp [vx]; push_cast; ring
    have hy : HasDerivAt (fun t ↦ yc * (3 - t) ^ (m₂ + 2)) vy (5 / 2) := by
      refine (((hasDerivAt_pow (m₂ + 2) (3 - (5 / 2 : ℝ))).comp (5 / 2)
        h3).const_mul yc).congr_deriv ?_
      rw [show (3 : ℝ) - 5 / 2 = 1 / 2 by norm_num]; dsimp [vy]; push_cast; ring
    have heq : (fun t ↦ paramBC3 m₁ m₂ y₀ (t - 2)) =
        fun t ↦ (⟨xc * (3 - t) ^ (m₁ + 2), yc * (3 - t) ^ (m₂ + 2)⟩ : ℂ) := by
      ext t; simp only [paramBC3_apply, xc, yc, show 1 - (t - 2) = 3 - t by ring]
    rw [heq]; exact hasDerivAt_complex_mk hx hy
  have hd : HasDerivAt D.boundaryLoop v (5 / 2) := by
    refine hd_bc.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (2 : ℝ) < 5 / 2)
      (by norm_num : (5 / 2 : ℝ) < 3)] with t ht
    simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
      show ¬(t ≤ 2) by linarith [ht.1], ↓reduceIte]
  have hz0_re : (D.boundaryLoop (5 / 2)).re = xc * (1 / 2 : ℝ) ^ (m₁ + 2) := by
    simp only [D.boundaryLoop_def, show ¬((5 / 2 : ℝ) ≤ 1) by norm_num,
      show ¬((5 / 2 : ℝ) ≤ 2) by norm_num, ↓reduceIte, paramBC3_apply, xc]
    rw [show (1 : ℝ) - (5 / 2 - 2) = 1 / 2 by norm_num]
  have hz0_im : (D.boundaryLoop (5 / 2)).im = yc * (1 / 2 : ℝ) ^ (m₂ + 2) := by
    simp only [D.boundaryLoop_def, show ¬((5 / 2 : ℝ) ≤ 1) by norm_num,
      show ¬((5 / 2 : ℝ) ≤ 2) by norm_num, ↓reduceIte, paramBC3_apply, yc]
    rw [show (1 : ℝ) - (5 / 2 - 2) = 1 / 2 by norm_num]
  have hout : ∀ᶠ h : ℝ in 𝓝[>] 0,
      D.boundaryLoop (5 / 2) - h • (Complex.I * v) ∉
        filledHull (D.boundaryLoop '' uIcc 0 3) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    rw [sub_h_smul_I_eq]
    refine notMem_filledHull_horizontalRay ?_
    rintro x hx ⟨t, ht, heq⟩
    rw [uIcc_of_le (by norm_num)] at ht
    have hx_pos : 0 < x := by
      have hz_re : 0 < (D.boundaryLoop (5 / 2)).re := by
        rw [hz0_re]; exact mul_pos hxc_pos (by positivity)
      dsimp [v] at hx; linarith [mul_pos hh_pos hvy]
    have hx_gt : xc * (1 / 2 : ℝ) ^ (m₁ + 2) < x := by
      rw [← hz0_re]; dsimp [v] at hx; linarith [mul_pos hh_pos hvy]
    have hy_gt : yc * (1 / 2 : ℝ) ^ (m₂ + 2) < (D.boundaryLoop (5 / 2)).im - h * v.re := by
      rw [hz0_im]; dsimp [v]; linarith [mul_neg_of_pos_of_neg hh_pos hvx]
    rw [D.boundaryLoop_def] at heq
    split_ifs at heq with ht1 ht2
    · have hre_eq : (D.leftArc t).re = x := by rw [heq]
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [D.leftArc_zero] at hre_eq; simp at hre_eq; linarith
      · rcases ht1.eq_or_lt with rfl | ht_lt
        · rw [D.leftArc_one] at hre_eq; simp at hre_eq; linarith
        · linarith [D.leftArc_re_nonpos t ⟨ht_pos, ht_lt⟩]
    · have him_eq : (paramAC3 m₁ m₂ y₀ (t - 1)).im = (D.boundaryLoop (5 / 2)).im - h * v.re := by
        rw [heq]
      simp only [paramAC3_apply] at him_eq
      have hs0 : 0 ≤ t - 1 := by linarith
      have hs1 : t - 1 ≤ 1 := by linarith
      have hpow_le : (t - 1) ^ (m₂ + 2) ≤ 1 := pow_le_one₀ hs0 hs1
      have hrp : (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₁ + 2)) ≤
          (1 - (1 / 2 : ℝ) * (t - 1) ^ (m₂ + 2)) ^ ((2 : ℝ) / (m₁ + 2)) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
      have him_yc :
          2 * y₀ * (1 - (1 / 2 : ℝ) * (t - 1) ^ (m₂ + 2)) ^ ((2 : ℝ) / (m₁ + 2)) ≤ yc := by
        rw [show yc = (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₁ + 2)) * (2 * y₀) from vertexC3Y_def m₁ y₀]
        nlinarith
      have hyc_lt : yc < yc * (1 / 2 : ℝ) ^ (m₂ + 2) := by
        have hp1 : (1 / 2 : ℝ) ^ (m₂ + 2) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
        nlinarith [hyc_neg]
      linarith
    · have hre_eq : (paramBC3 m₁ m₂ y₀ (t - 2)).re = x := by rw [heq]
      have him_eq : (paramBC3 m₁ m₂ y₀ (t - 2)).im = (D.boundaryLoop (5 / 2)).im - h * v.re := by
        rw [heq]
      simp only [paramBC3_apply, show 1 - (t - 2) = 3 - t by ring] at hre_eq him_eq
      have hr0 : 0 ≤ 3 - t := by linarith [ht.2]
      have hpow2 : (3 - t) ^ (m₂ + 2) < (1 / 2 : ℝ) ^ (m₂ + 2) := by
        have : yc * (1 / 2 : ℝ) ^ (m₂ + 2) < yc * (3 - t) ^ (m₂ + 2) := by
          change yc * (3 - t) ^ (m₂ + 2) = _ at him_eq; linarith
        nlinarith [hyc_neg]
      have hr_lt : 3 - t < 1 / 2 := by
        by_contra hge; push Not at hge
        exact hpow2.not_ge (pow_le_pow_left₀ (by norm_num) hge _)
      have hpow1 : (3 - t) ^ (m₁ + 2) < (1 / 2 : ℝ) ^ (m₁ + 2) :=
        pow_lt_pow_left₀ hr_lt hr0 (by omega)
      have : xc * (3 - t) ^ (m₁ + 2) < xc * (1 / 2 : ℝ) ^ (m₁ + 2) := by nlinarith [hxc_pos]
      change xc * (3 - t) ^ (m₁ + 2) = x at hre_eq
      linarith
  exact jordanSign_eq_one_of_eventually_notMem_filledHull (by norm_num) hAC
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) hinj ⟨by norm_num, by norm_num⟩
    hd hv_ne hout

end TricomiDomain3

/-- Characteristic triangle `Ω₄` for Theorem 6: `TricomiDomain3` specialized to the vertical
axis segment `σ₃ = { (0, y) | 2 y₀ ≤ y ≤ 0 }` (`y₀ < 0`). -/
def tricomiDomain4 (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) : TricomiDomain3 m₁ m₂ y₀ where
  leftArc t := ⟨0, 2 * y₀ * t⟩
  leftArc_piecewiseC1 := by
    refine IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1) ?_
    have heq : (fun t : ℝ ↦ (⟨0, 2 * y₀ * t⟩ : ℂ)) =
        fun t ↦ (0 : ℂ) + ((2 * y₀ * t : ℝ) : ℂ) * Complex.I := by
      funext t; simpa only [Complex.ofReal_zero, zero_add] using complex_mk_eq_add_mul_I 0 _
    rw [heq]
    exact (contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const)).contDiffOn
  leftArc_zero := by apply Complex.ext <;> simp
  leftArc_one := by apply Complex.ext <;> simp
  leftArc_injOn := fun t₁ _ t₂ _ heq ↦ by
    have him := congrArg Complex.im heq
    simp only at him
    exact mul_left_cancel₀ (by linarith) him
  leftArc_re_nonpos := fun _ _ ↦ le_rfl

/-- Evaluation formula for `(tricomiDomain4 m₁ m₂ hy₀).leftArc`. -/
@[simp, grind =]
theorem tricomiDomain4_leftArc (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) (t : ℝ) :
    (tricomiDomain4 m₁ m₂ hy₀).leftArc t = ⟨0, 2 * y₀ * t⟩ := by
  unfold tricomiDomain4; rfl

/-- Concrete polynomial `TricomiDomain1` witness (`x₀ < 0`), later shown `D`-star-shaped. -/
def modelTricomiDomain1 (m₁ m₂ : ℕ) {x₀ : ℝ} (hx₀ : x₀ < 0) : TricomiDomain1 m₁ m₂ x₀ where
  upperArc t := ⟨2 * x₀ * t ^ (m₁ + 2), (1 - t) * t ^ (m₂ + 2)⟩
  upperArc_piecewiseC1 := by
    refine IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1) ?_
    have heq : (fun t : ℝ ↦ (⟨2 * x₀ * t ^ (m₁ + 2), (1 - t) * t ^ (m₂ + 2)⟩ : ℂ)) =
        fun t ↦ ((2 * x₀ * t ^ (m₁ + 2) : ℝ) : ℂ) +
          (((1 - t) * t ^ (m₂ + 2) : ℝ) : ℂ) * Complex.I :=
      funext fun t ↦ complex_mk_eq_add_mul_I _ _
    rw [heq]
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * x₀ * t ^ (m₁ + 2)) :=
      contDiff_const.mul (contDiff_id.pow (m₁ + 2))
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ (1 - t) * t ^ (m₂ + 2)) :=
      (contDiff_const.sub contDiff_id).mul (contDiff_id.pow (m₂ + 2))
    exact ((Complex.ofRealCLM.contDiff.comp h1).add
      ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)).contDiffOn
  upperArc_zero := by apply Complex.ext <;> simp
  upperArc_one := by apply Complex.ext <;> simp
  upperArc_injOn := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hre := congrArg Complex.re heq
    simp only [mul_eq_mul_left_iff, show 2 * x₀ ≠ 0 by linarith, or_false] at hre
    exact (pow_left_inj₀ ht₁.1 ht₂.1 (by omega : m₁ + 2 ≠ 0)).mp hre
  upperArc_im_pos := fun t ht ↦ mul_pos (sub_pos.mpr ht.2) (pow_pos ht.1 _)

/-- Evaluation formula for `(modelTricomiDomain1 m₁ m₂ hx₀).upperArc`. -/
@[simp, grind =]
theorem modelTricomiDomain1_upperArc (m₁ m₂ : ℕ) {x₀ : ℝ} (hx₀ : x₀ < 0) (t : ℝ) :
    (modelTricomiDomain1 m₁ m₂ hx₀).upperArc t =
      ⟨2 * x₀ * t ^ (m₁ + 2), (1 - t) * t ^ (m₂ + 2)⟩ := by
  unfold modelTricomiDomain1; rfl

/-- Concrete polynomial `TricomiDomain2` witness (`0 < x₀`), later shown `D`-star-shaped. -/
def modelTricomiDomain2 (m₁ m₂ : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) : TricomiDomain2 m₁ m₂ x₀ where
  upperArc t := ⟨2 * x₀ * (1 - t) ^ (m₁ + 2), t * (1 - t) ^ (m₂ + 2)⟩
  upperArc_piecewiseC1 := by
    refine IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1) ?_
    have heq : (fun t : ℝ ↦ (⟨2 * x₀ * (1 - t) ^ (m₁ + 2), t * (1 - t) ^ (m₂ + 2)⟩ : ℂ)) =
        fun t ↦ ((2 * x₀ * (1 - t) ^ (m₁ + 2) : ℝ) : ℂ) +
          ((t * (1 - t) ^ (m₂ + 2) : ℝ) : ℂ) * Complex.I :=
      funext fun t ↦ complex_mk_eq_add_mul_I _ _
    rw [heq]
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * x₀ * (1 - t) ^ (m₁ + 2)) :=
      contDiff_const.mul ((contDiff_const.sub contDiff_id).pow (m₁ + 2))
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ t * (1 - t) ^ (m₂ + 2)) :=
      contDiff_id.mul ((contDiff_const.sub contDiff_id).pow (m₂ + 2))
    exact ((Complex.ofRealCLM.contDiff.comp h1).add
      ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)).contDiffOn
  upperArc_zero := by apply Complex.ext <;> simp
  upperArc_one := by apply Complex.ext <;> simp
  upperArc_injOn := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hre := congrArg Complex.re heq
    simp only [mul_eq_mul_left_iff, show 2 * x₀ ≠ 0 by linarith, or_false] at hre
    linarith [(pow_left_inj₀ (sub_nonneg.mpr ht₁.2.le) (sub_nonneg.mpr ht₂.2.le)
      (by omega : m₁ + 2 ≠ 0)).mp hre]
  upperArc_im_pos := fun t ht ↦ mul_pos ht.1 (pow_pos (sub_pos.mpr ht.2) _)

/-- Evaluation formula for `(modelTricomiDomain2 m₁ m₂ hx₀).upperArc`. -/
@[simp, grind =]
theorem modelTricomiDomain2_upperArc (m₁ m₂ : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) (t : ℝ) :
    (modelTricomiDomain2 m₁ m₂ hx₀).upperArc t =
      ⟨2 * x₀ * (1 - t) ^ (m₁ + 2), t * (1 - t) ^ (m₂ + 2)⟩ := by
  unfold modelTricomiDomain2; rfl

/-- Concrete polynomial `TricomiDomain3` witness (`y₀ < 0`) with strict `{x < 0}` on `(0, 1)`. -/
def modelTricomiDomain3 (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) : TricomiDomain3 m₁ m₂ y₀ where
  leftArc t := ⟨-(1 - t) * t ^ (m₁ + 2), 2 * y₀ * t ^ (m₂ + 2)⟩
  leftArc_piecewiseC1 := by
    refine IsPiecewiseC1On.of_contDiffOn (a := 0) (b := 1) ?_
    have heq : (fun t : ℝ ↦ (⟨-(1 - t) * t ^ (m₁ + 2), 2 * y₀ * t ^ (m₂ + 2)⟩ : ℂ)) =
        fun t ↦ ((-(1 - t) * t ^ (m₁ + 2) : ℝ) : ℂ) +
          ((2 * y₀ * t ^ (m₂ + 2) : ℝ) : ℂ) * Complex.I :=
      funext fun t ↦ complex_mk_eq_add_mul_I _ _
    rw [heq]
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ -(1 - t) * t ^ (m₁ + 2)) :=
      (contDiff_const.sub contDiff_id).neg.mul (contDiff_id.pow (m₁ + 2))
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * y₀ * t ^ (m₂ + 2)) :=
      contDiff_const.mul (contDiff_id.pow (m₂ + 2))
    exact ((Complex.ofRealCLM.contDiff.comp h1).add
      ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)).contDiffOn
  leftArc_zero := by apply Complex.ext <;> simp
  leftArc_one := by apply Complex.ext <;> simp
  leftArc_injOn := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have him := congrArg Complex.im heq
    simp only [mul_eq_mul_left_iff, show 2 * y₀ ≠ 0 by linarith, or_false] at him
    exact (pow_left_inj₀ ht₁.1 ht₂.1 (by omega : m₂ + 2 ≠ 0)).mp him
  leftArc_re_nonpos := fun t ht ↦ by
    have h1 : 0 < (1 - t) * t ^ (m₁ + 2) := mul_pos (sub_pos.mpr ht.2) (pow_pos ht.1 _)
    linarith

/-- Evaluation formula for `(modelTricomiDomain3 m₁ m₂ hy₀).leftArc`. -/
@[simp, grind =]
theorem modelTricomiDomain3_leftArc (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) (t : ℝ) :
    (modelTricomiDomain3 m₁ m₂ hy₀).leftArc t =
      ⟨-(1 - t) * t ^ (m₁ + 2), 2 * y₀ * t ^ (m₂ + 2)⟩ := by
  unfold modelTricomiDomain3; rfl

end Papers.arxiv_2411_03970
