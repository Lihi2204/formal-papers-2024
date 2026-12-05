module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, "A Lower Bound for the
   Number of Pinned Angles Determined by a Cartesian Product Set", arXiv:2406.06206,
   https://arxiv.org/abs/2406.06206, DOI: https://doi.org/10.1007/s00493-025-00135-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ConvexExpander
public import Papers.arxiv_2406_06206.ArctanExpConcavity

/-!
# Three-Shift and `arctan ∘ exp` Difference Convex Expanders

Three-shift convex expander bounds and unconditional `4f(X - Y) - 3f(X - Y)` difference-expander
bounds for `f(x) = Real.arctan (Real.exp x)`, formalized under standard Lean axioms for Section 2
of Oliver Roche-Newton, *"A Lower Bound for the Number of Pinned Angles Determined by a Cartesian
Product Set"*, `arXiv:2406.06206v1` (`main.tex`, lines 220–243 and
269–310).

We formalize the three-shift convex expander bounds on `f(A + h_r)` in both log-free form (valid
for all `A : Finset ℝ` without positivity restrictions) and logarithmic form (guarded by
`2 ≤ #A` so `0 < Real.log #A`, together with a `#A = 1` denominator degeneracy witness), and
combine the half-line shift-difference concavity of `x ↦ arctan(e^x)` with an order-median split
of `X, Y` and the reflection symmetry `arctan(e^u) + arctan(e^{-u}) = π / 2` to prove the
unconditional log-free and logarithmic `4f(X - Y) - 3f(X - Y)` bounds for arbitrary finite subsets
`X, Y ⊆ ℝ`.

## Main declarations

- **Three-shift convex expanders**: `card_threeShift_mainExpander_log_free`,
  `card_threeShift_mainExpander_div_log_cube`, `threeShift_mainExpander_log_eq_zero_card_one`.
- **Unconditional `arctan ∘ exp` difference expanders**:
  `card_four_nsmul_sub_three_nsmul_arctan_exp_ge`,
  `card_four_nsmul_sub_three_nsmul_arctan_exp_ge_div_log_cube`,
  `arctan_exp_four_nsmul_sub_three_nsmul_mixed_sign_witness`.

## Source correspondence

Corresponds to `arXiv:2406.06206v1` (`main.tex`):
- Section 2 (`\label{thm:key}`, `lines 220–226` & `269–310`, `4f(X - Y) - 3f(X - Y)` growth for
  `f(x) = arctan(e^x)`): `card_four_nsmul_sub_three_nsmul_arctan_exp_ge`,
  `card_four_nsmul_sub_three_nsmul_arctan_exp_ge_div_log_cube`,
  `arctan_exp_four_nsmul_sub_three_nsmul_mixed_sign_witness`.
- Section 2 (`\label{thm:MainExpander}` and `\label{impy}`, `lines 231–243`, three-shift convex
  expander): `card_threeShift_mainExpander_log_free`,
  `card_threeShift_mainExpander_div_log_cube`, `threeShift_mainExpander_log_eq_zero_card_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06206

open Finset Real Set
open scoped Pointwise

/-! ### 1. Three-Shift Convex Expander Bounds -/

section MainExpander

private lemma image_add_singleton (A : Finset ℝ) (h : ℝ) (f : ℝ → ℝ) :
    (A + {h}).image f = A.image (fun a ↦ f (a + h)) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton]
  constructor
  · rintro ⟨w, ⟨a, ha, b, rfl, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + h, ⟨a, ha, h, rfl, rfl⟩, rfl⟩

/-- Log-free three-shift convex expander bound on `f(A + h_r)`: if `f` is strictly increasing and
strictly convex on `D`, `h₁ < h₂ < h₃`, the shift-difference pairs on `A` lie on the graph of a
function `φ` strictly convex or strictly concave on `I`, and consecutive sorted elements of `A`
have gap at least `max (h₂ - h₁) (h₃ - h₂)`, then `(#A : ℝ) ^ 5 / 1728 ≤ #S₁ * #S₂` for
`S₁ = 2f(A + h₁) - 2f(A + h₁) + 2f(A + h₂) - f(A + h₂)` and
`S₂ = 2f(A + h₃) - 2f(A + h₃) + 2f(A + h₂) - f(A + h₂)`. -/
theorem card_threeShift_mainExpander_log_free {D I : Set ℝ} {f φ : ℝ → ℝ} {h₁ h₂ h₃ : ℝ}
    {A : Finset ℝ} (hf_mono : StrictMonoOn f D) (hf_conv : StrictConvexOn ℝ D f)
    (hφ : StrictConvexOn ℝ I φ ∨ StrictConcaveOn ℝ I φ) (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃)
    (hAD : ∀ a ∈ A, a + h₁ ∈ D ∧ a + h₂ ∈ D ∧ a + h₃ ∈ D)
    (hAI : ∀ a ∈ A, f (a + h₂) - f (a + h₁) ∈ I)
    (hgraph : ∀ a ∈ A, f (a + h₃) - f (a + h₂) = φ (f (a + h₂) - f (a + h₁)))
    (hsp : ∀ (i : ℕ) (hi : i + 1 < #A),
      max (h₂ - h₁) (h₃ - h₂) ≤
        A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩) :
    let fA₁ := (A + {h₁}).image f
    let fA₂ := (A + {h₂}).image f
    let fA₃ := (A + {h₃}).image f
    (#A : ℝ) ^ 5 / 1728 ≤
      (#(2 • fA₁ - 2 • fA₁ + 2 • fA₂ - fA₂) : ℝ) *
        #(2 • fA₃ - 2 • fA₃ + 2 • fA₂ - fA₂) := by
  intro fA₁ fA₂ fA₃
  dsimp only [fA₁, fA₂, fA₃]
  rw [image_add_singleton, image_add_singleton, image_add_singleton]
  exact card_threeShift_expander_ge_real hf_mono hf_conv hφ hh₁₂ hh₂₃ hAD hAI hgraph hsp

/-- Guarded logarithmic three-shift convex expander bound on `f(A + h_r)` for `2 ≤ #A`: under the
hypotheses of `card_threeShift_mainExpander_log_free` together with `2 ≤ #A` (so
`0 < Real.log #A`), one has
`((Real.log 2) ^ 3 / 1728) * (#A : ℝ) ^ 5 / (Real.log (#A : ℝ)) ^ 3 ≤ #S₁ * #S₂`. -/
theorem card_threeShift_mainExpander_div_log_cube {D I : Set ℝ} {f φ : ℝ → ℝ} {h₁ h₂ h₃ : ℝ}
    {A : Finset ℝ} (hf_mono : StrictMonoOn f D) (hf_conv : StrictConvexOn ℝ D f)
    (hφ : StrictConvexOn ℝ I φ ∨ StrictConcaveOn ℝ I φ) (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃)
    (hAD : ∀ a ∈ A, a + h₁ ∈ D ∧ a + h₂ ∈ D ∧ a + h₃ ∈ D)
    (hAI : ∀ a ∈ A, f (a + h₂) - f (a + h₁) ∈ I)
    (hgraph : ∀ a ∈ A, f (a + h₃) - f (a + h₂) = φ (f (a + h₂) - f (a + h₁)))
    (hsp : ∀ (i : ℕ) (hi : i + 1 < #A),
      max (h₂ - h₁) (h₃ - h₂) ≤
        A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩)
    (hA : 2 ≤ #A) :
    let fA₁ := (A + {h₁}).image f
    let fA₂ := (A + {h₂}).image f
    let fA₃ := (A + {h₃}).image f
    ((Real.log 2) ^ 3 / 1728) * (#A : ℝ) ^ 5 / (Real.log (#A : ℝ)) ^ 3 ≤
      (#(2 • fA₁ - 2 • fA₁ + 2 • fA₂ - fA₂) : ℝ) *
        #(2 • fA₃ - 2 • fA₃ + 2 • fA₂ - fA₂) := by
  intro fA₁ fA₂ fA₃
  dsimp only [fA₁, fA₂, fA₃]
  rw [image_add_singleton, image_add_singleton, image_add_singleton]
  exact card_threeShift_expander_ge_div_log_cube hf_mono hf_conv hφ hh₁₂ hh₂₃ hAD hAI hgraph
    hsp hA

/-- Denominator degeneracy witness at `#A = 1` for `(Real.log #A) ^ 3`: the singleton `A = {1}` of
positive reals with `f(x) = e^x + e^{2x}` and `(h₁, h₂, h₃) = (0, 1, 2)` satisfies every
hypothesis of the global three-shift expander, while `(Real.log (#A : ℝ)) ^ 3 = 0`. -/
theorem threeShift_mainExpander_log_eq_zero_card_one :
    let f : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (2 * x)
    let A : Finset ℝ := {1}
    StrictMono f ∧ StrictConvexOn ℝ Set.univ f ∧
      (∃ φ : ℝ → ℝ, StrictConvexOn ℝ (Set.range fun t ↦ f (t + 1) - f (t + 0)) φ ∧
        ∀ t : ℝ, f (t + 2) - f (t + 1) = φ (f (t + 1) - f (t + 0))) ∧
      (∀ a ∈ A, 0 < a) ∧
      (∀ (i : ℕ) (hi : i + 1 < #A),
        max ((1 : ℝ) - 0) (2 - 1) ≤
          A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
      #A = 1 ∧ (Real.log (#A : ℝ)) ^ 3 = 0 := by
  intro f A
  obtain ⟨hf_mono, hf_conv, hshift⟩ := exp_add_exp_two_mul_shift_diff_strictConvexOn
  obtain ⟨_, φ, hφ, hgr⟩ := hshift 0 1 2 zero_lt_one one_lt_two
  have hcard : #A = 1 := Finset.card_singleton 1
  refine ⟨hf_mono, hf_conv, ⟨φ, hφ, hgr⟩, ?_, ?_, hcard, ?_⟩
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact zero_lt_one
  · intro i hi
    rw [hcard] at hi
    omega
  · rw [hcard, Nat.cast_one, Real.log_one, zero_pow (by decide)]

end MainExpander

/-! ### 2. Unconditional `4f(X - Y) - 3f(X - Y)` Expander Bounds for `f(x) = arctan(e^x)` -/

section ArctanExpDifferenceExpander

private lemma nsmul_subset_mono {S' S : Finset ℝ} (hsub : S' ⊆ S) :
    ∀ k : ℕ, k • S' ⊆ k • S
  | 0 => Finset.Subset.refl _
  | k + 1 => by
      rw [succ_nsmul, succ_nsmul]
      exact Finset.add_subset_add (nsmul_subset_mono hsub k) hsub

private lemma image_const_sub_add (c₁ c₂ : ℝ) (A B : Finset ℝ) :
    A.image (fun u ↦ c₁ - u) + B.image (fun v ↦ c₂ - v) =
      (A + B).image (fun w ↦ (c₁ + c₂) - w) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨c₁ - a, ⟨a, ha, rfl⟩, c₂ - b, ⟨b, hb, rfl⟩, by ring⟩

private lemma image_const_sub_sub (c₁ c₂ : ℝ) (A B : Finset ℝ) :
    A.image (fun u ↦ c₁ - u) - B.image (fun v ↦ c₂ - v) =
      (A - B).image (fun w ↦ (c₁ - c₂) - w) := by
  ext x
  simp only [Finset.mem_sub, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨c₁ - a, ⟨a, ha, rfl⟩, c₂ - b, ⟨b, hb, rfl⟩, by ring⟩

private lemma nsmul_image_const_sub (c : ℝ) (S : Finset ℝ) :
    ∀ k : ℕ, k • S.image (fun z ↦ c - z) = (k • S).image (fun z ↦ (k : ℝ) * c - z)
  | 0 => by
      rw [zero_nsmul, zero_nsmul]
      ext x
      simp only [Finset.mem_zero, Finset.mem_image, Nat.cast_zero, zero_mul, zero_sub]
      exact ⟨fun hx ↦ ⟨0, rfl, by linarith⟩, fun ⟨z, hz, hx⟩ ↦ by subst hz; linarith⟩
  | k + 1 => by
      rw [succ_nsmul, succ_nsmul, nsmul_image_const_sub c S k,
        show S.image (fun z ↦ c - z) = S.image (fun z ↦ 1 * c - z) by
          congr 1; ext z; ring,
        image_const_sub_add]
      congr 1; ext z; push_cast; ring

private lemma card_four_nsmul_sub_three_nsmul_image_const_sub (c : ℝ) (S : Finset ℝ) :
    #(4 • S.image (fun z ↦ c - z) - 3 • S.image (fun z ↦ c - z)) = #(4 • S - 3 • S) := by
  rw [nsmul_image_const_sub c S 4, nsmul_image_const_sub c S 3, image_const_sub_sub]
  have heq : (fun w : ℝ ↦ ((4 : ℕ) * c - (3 : ℕ) * c) - w) = fun w ↦ c - w := by
    ext w; push_cast; ring
  rw [heq]
  exact Finset.card_image_of_injective _ fun w₁ w₂ h ↦ by linarith

private lemma image_arctan_exp_swap_sub (X Y : Finset ℝ) :
    let f : ℝ → ℝ := fun u ↦ Real.arctan (Real.exp u)
    (Y - X).image f = ((X - Y).image f).image (fun z ↦ Real.pi / 2 - z) := by
  intro f
  ext w
  simp only [Finset.mem_image, Finset.mem_sub]
  constructor
  · rintro ⟨_, ⟨y, hy, x, hx, rfl⟩, rfl⟩
    refine ⟨f (x - y), ⟨x - y, ⟨x, hx, y, hy, rfl⟩, rfl⟩, ?_⟩
    have hsym := arctan_exp_add_arctan_exp_neg (x - y)
    rw [show -(x - y) = y - x by ring] at hsym
    dsimp only [f]; linarith
  · rintro ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨y - x, ⟨y, hy, x, hx, rfl⟩, ?_⟩
    have hsym := arctan_exp_add_arctan_exp_neg (x - y)
    rw [show -(x - y) = y - x by ring] at hsym
    dsimp only [f]; linarith

private lemma card_four_nsmul_sub_three_nsmul_arctan_exp_ge_of_median_le
    {X Y : Finset ℝ} (hn : 1 ≤ min #X #Y)
    (hmed : X.orderEmbOfFin rfl ⟨(min #X #Y + 1) / 2 - 1, by omega⟩ ≤
      Y.orderEmbOfFin rfl ⟨(min #X #Y + 1) / 2 - 1, by omega⟩) :
    let f : ℝ → ℝ := fun u ↦ Real.arctan (Real.exp u)
    ((min #X #Y : ℝ) ^ (5 / 2 : ℝ)) / 2048 ≤
      (#(4 • (X - Y).image f - 3 • (X - Y).image f) : ℝ) := by
  intro f
  let n : ℕ := min #X #Y
  let r : ℕ := (n + 1) / 2
  have hr_pos : 1 ≤ r := by omega
  have hr_n : r ≤ n := by omega
  have hn_X : n ≤ #X := min_le_left _ _
  have hn_Y : n ≤ #Y := min_le_right _ _
  have h2r_n : 2 * r - 1 ≤ n := by omega
  have hn_2r : n ≤ 2 * r := by omega
  let eX := X.orderEmbOfFin rfl
  let eY := Y.orderEmbOfFin rfl
  let embX : Fin r → ℝ := fun i ↦ eX ⟨i.1, by omega⟩
  let embY : Fin r → ℝ := fun j ↦ eY ⟨#Y - r + j.1, by omega⟩
  have hembX_inj : Function.Injective embX := fun i₁ i₂ h ↦ by
    have hfin := eX.injective h
    exact Fin.ext (by simp only [Fin.mk.injEq] at hfin; omega)
  have hembY_inj : Function.Injective embY := fun j₁ j₂ h ↦ by
    have hfin := eY.injective h
    exact Fin.ext (by simp only [Fin.mk.injEq] at hfin; omega)
  let X' : Finset ℝ := Finset.univ.image embX
  let Y' : Finset ℝ := Finset.univ.image embY
  have hcardX' : #X' = r := by
    rw [Finset.card_image_of_injective _ hembX_inj, Finset.card_fin]
  have hcardY' : #Y' = r := by
    rw [Finset.card_image_of_injective _ hembY_inj, Finset.card_fin]
  have hX'_sub : X' ⊆ X := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem X rfl _
  have hY'_sub : Y' ⊆ Y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact Finset.orderEmbOfFin_mem Y rfl _
  have hX'Y'_nonpos : ∀ x ∈ X', ∀ y ∈ Y', x - y ∈ Set.Iic (0 : ℝ) := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have hx_le : eX ⟨i.1, by omega⟩ ≤ eX ⟨r - 1, by omega⟩ :=
      eX.monotone (Fin.mk_le_mk.mpr (by omega))
    have hy_ge : eY ⟨r - 1, by omega⟩ ≤ eY ⟨#Y - r + j.1, by omega⟩ :=
      eY.monotone (Fin.mk_le_mk.mpr (by omega))
    have hmed' : eX ⟨r - 1, by omega⟩ ≤ eY ⟨r - 1, by omega⟩ := hmed
    dsimp only [embX, embY]
    exact Set.mem_Iic.mpr (by linarith)
  have hcurve_Iic : ∀ h₁ h₂ h₃ : ℝ, h₁ < h₂ → h₂ < h₃ →
      ∃ I : Set ℝ, ∃ φ : ℝ → ℝ, (StrictConvexOn ℝ I φ ∨ StrictConcaveOn ℝ I φ) ∧
        ∀ t : ℝ, t + h₁ ∈ Set.Iic 0 ∧ t + h₂ ∈ Set.Iic 0 ∧ t + h₃ ∈ Set.Iic 0 →
          f (t + h₂) - f (t + h₁) ∈ I ∧
            f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)) := by
    intro h₁ h₂ h₃ hh₁₂ hh₂₃
    obtain ⟨φ, hφ_conc, hφ_gr⟩ :=
      exists_strictConcaveOn_arctan_exp_shift_diff_Iic hh₁₂ hh₂₃
    refine ⟨_, φ, Or.inr hφ_conc, fun t ht ↦ ?_⟩
    have htJ : t ∈ Set.Iic (-(h₁ + h₂) / 2) := by
      have ht3 : t + h₃ ≤ 0 := Set.mem_Iic.mp ht.2.2
      exact Set.mem_Iic.mpr (by linarith)
    exact ⟨⟨t, htJ, rfl⟩, hφ_gr t htJ⟩
  have hexp_sub := card_four_nsmul_sub_three_nsmul_image_sub_ge
    (strictMono_arctan_exp.strictMonoOn (Set.Iic 0)) strictConvexOn_Iic_arctan_exp
    hcurve_Iic X' Y' hX'Y'_nonpos
  rw [hcardX', hcardY', min_self] at hexp_sub
  have himg_sub : (X' - Y').image f ⊆ (X - Y).image f :=
    Finset.image_subset_image (Finset.sub_subset_sub hX'_sub hY'_sub)
  have hcomb_sub : 4 • (X' - Y').image f - 3 • (X' - Y').image f ⊆
      4 • (X - Y).image f - 3 • (X - Y).image f :=
    Finset.sub_subset_sub (nsmul_subset_mono himg_sub 4) (nsmul_subset_mono himg_sub 3)
  have hcard_mono : (#(4 • (X' - Y').image f - 3 • (X' - Y').image f) : ℝ) ≤
      (#(4 • (X - Y).image f - 3 • (X - Y).image f) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hcomb_sub)
  have h2_52 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (5 / 2 : ℝ) ≤ 3)).trans_eq
      (by norm_num)
  have hrpow_n : (n : ℝ) ^ (5 / 2 : ℝ) ≤ 8 * (r : ℝ) ^ (5 / 2 : ℝ) := by
    calc (n : ℝ) ^ (5 / 2 : ℝ)
        ≤ (2 * (r : ℝ)) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_2r) (by norm_num)
      _ = (2 : ℝ) ^ (5 / 2 : ℝ) * (r : ℝ) ^ (5 / 2 : ℝ) :=
          Real.mul_rpow zero_le_two (Nat.cast_nonneg r)
      _ ≤ 8 * (r : ℝ) ^ (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h2_52 (Real.rpow_nonneg (Nat.cast_nonneg r) _)
  rw [← Nat.cast_min]
  change (n : ℝ) ^ (5 / 2 : ℝ) / 2048 ≤ _
  linarith

/-- **Unconditional log-free `arctan ∘ exp` difference-expander bound**: for all finite subsets
`X, Y ⊆ ℝ` (with zero sign or domain restriction), setting `f(u) = Real.arctan (Real.exp u)`
yields `(min #X #Y : ℝ) ^ (5 / 2) / 2048 ≤ #(4 • (X - Y).image f - 3 • (X - Y).image f)`. -/
theorem card_four_nsmul_sub_three_nsmul_arctan_exp_ge (X Y : Finset ℝ) :
    let f : ℝ → ℝ := fun u ↦ Real.arctan (Real.exp u)
    ((min #X #Y : ℝ) ^ (5 / 2 : ℝ)) / 2048 ≤
      (#(4 • (X - Y).image f - 3 • (X - Y).image f) : ℝ) := by
  intro f
  rcases eq_zero_or_pos (min #X #Y) with hn0 | hn_pos
  · rw [← Nat.cast_min, hn0, Nat.cast_zero, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0),
      zero_div]
    exact Nat.cast_nonneg _
  rcases le_or_gt
      (X.orderEmbOfFin rfl ⟨(min #X #Y + 1) / 2 - 1, by omega⟩)
      (Y.orderEmbOfFin rfl ⟨(min #X #Y + 1) / 2 - 1, by omega⟩) with hle | hgt
  · exact card_four_nsmul_sub_three_nsmul_arctan_exp_ge_of_median_le hn_pos hle
  · have hn_YX : 1 ≤ min #Y #X := by rwa [min_comm]
    have hmed_YX : Y.orderEmbOfFin rfl ⟨(min #Y #X + 1) / 2 - 1, by omega⟩ ≤
        X.orderEmbOfFin rfl ⟨(min #Y #X + 1) / 2 - 1, by omega⟩ := by
      have heq_idx : (min #Y #X + 1) / 2 - 1 = (min #X #Y + 1) / 2 - 1 := by rw [min_comm]
      have hY_eq : (⟨(min #Y #X + 1) / 2 - 1, by omega⟩ : Fin #Y) =
          ⟨(min #X #Y + 1) / 2 - 1, by omega⟩ := Fin.ext heq_idx
      have hX_eq : (⟨(min #Y #X + 1) / 2 - 1, by omega⟩ : Fin #X) =
          ⟨(min #X #Y + 1) / 2 - 1, by omega⟩ := Fin.ext heq_idx
      rw [hY_eq, hX_eq]
      exact hgt.le
    have hswap := card_four_nsmul_sub_three_nsmul_arctan_exp_ge_of_median_le hn_YX hmed_YX
    dsimp only at hswap
    rw [← Nat.cast_min, min_comm #Y #X, Nat.cast_min, image_arctan_exp_swap_sub X Y,
      card_four_nsmul_sub_three_nsmul_image_const_sub (Real.pi / 2) ((X - Y).image f)] at hswap
    exact hswap

/-- Logarithmic `arctan ∘ exp` difference-expander corollary for `2 ≤ min #X #Y`: with explicit
constants `c = (Real.log 2) ^ 3 / 2048` and `c' = 3`, one has
`((Real.log 2) ^ 3 / 2048) * (min #X #Y : ℝ) ^ (5 / 2) / (Real.log (min #X #Y : ℝ)) ^ 3 ≤
#(4 • (X - Y).image f - 3 • (X - Y).image f)`. -/
theorem card_four_nsmul_sub_three_nsmul_arctan_exp_ge_div_log_cube {X Y : Finset ℝ}
    (hXY : 2 ≤ min #X #Y) :
    let f : ℝ → ℝ := fun u ↦ Real.arctan (Real.exp u)
    ((Real.log 2) ^ 3 / 2048) * (min #X #Y : ℝ) ^ (5 / 2 : ℝ) /
        (Real.log (min #X #Y : ℝ)) ^ 3 ≤
      (#(4 • (X - Y).image f - 3 • (X - Y).image f) : ℝ) := by
  intro f
  have hbase := card_four_nsmul_sub_three_nsmul_arctan_exp_ge X Y
  dsimp only at hbase
  have h2_le : (2 : ℝ) ≤ (min #X #Y : ℝ) := by
    rw [← Nat.cast_min]
    exact Nat.ofNat_le_cast.mpr hXY
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ Real.log (min #X #Y : ℝ) := Real.log_le_log zero_lt_two h2_le
  have hlogN_pos : 0 < Real.log (min #X #Y : ℝ) := hlog2_pos.trans_le hlog_le
  have hdiv_le : (Real.log 2) ^ 3 / (Real.log (min #X #Y : ℝ)) ^ 3 ≤ 1 :=
    (div_le_one (pow_pos hlogN_pos 3)).mpr (pow_le_pow_left₀ hlog2_pos.le hlog_le 3)
  have hmin_nn : (0 : ℝ) ≤ (min #X #Y : ℝ) := by
    rw [← Nat.cast_min]; exact Nat.cast_nonneg _
  rw [show ((Real.log 2) ^ 3 / 2048) * (min #X #Y : ℝ) ^ (5 / 2 : ℝ) /
      (Real.log (min #X #Y : ℝ)) ^ 3 =
    ((Real.log 2) ^ 3 / (Real.log (min #X #Y : ℝ)) ^ 3) *
      ((min #X #Y : ℝ) ^ (5 / 2 : ℝ) / 2048) by ring]
  exact (mul_le_of_le_one_left (div_nonneg (Real.rpow_nonneg hmin_nn _) (by norm_num))
    hdiv_le).trans hbase

/-- Concrete mixed-sign non-vacuity witness on `X = Y = {-1, 0, 1, 2}`: the difference set `X - Y`
contains both strictly negative (`-3`) and strictly positive (`3`) elements straddling the
inflection point `0` of `f(u) = Real.arctan (Real.exp u)`, `#X = #Y = 4`, and the unconditional
expander bound yields `1 / 64 ≤ #(4 • (X - Y).image f - 3 • (X - Y).image f)`. -/
theorem arctan_exp_four_nsmul_sub_three_nsmul_mixed_sign_witness :
    let f : ℝ → ℝ := fun u ↦ Real.arctan (Real.exp u)
    let X : Finset ℝ := {-1, 0, 1, 2}
    #X = 4 ∧ (-3 : ℝ) ∈ X - X ∧ (3 : ℝ) ∈ X - X ∧
      (1 / 64 : ℝ) ≤ (#(4 • (X - X).image f - 3 • (X - X).image f) : ℝ) := by
  intro f X
  have hcardX : #X = 4 := by
    have hX_eq : X = ({-1, 0, 1, 2} : Finset ℤ).image (Int.cast : ℤ → ℝ) := by
      ext x
      simp only [X, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨-1, Or.inl rfl, by norm_num⟩
        · exact ⟨0, Or.inr (Or.inl rfl), by norm_num⟩
        · exact ⟨1, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
        · exact ⟨2, Or.inr (Or.inr (Or.inr rfl)), by norm_num⟩
      · rintro ⟨k, rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num
    rw [hX_eq, Finset.card_image_of_injective _ Int.cast_injective]
    decide
  have hneg3 : (-3 : ℝ) ∈ X - X := by
    rw [show (-3 : ℝ) = (-1 : ℝ) - 2 by norm_num]
    exact Finset.sub_mem_sub
      (by simp only [X, Finset.mem_insert, Finset.mem_singleton, true_or])
      (by simp only [X, Finset.mem_insert, Finset.mem_singleton, or_true])
  have hpos3 : (3 : ℝ) ∈ X - X := by
    rw [show (3 : ℝ) = (2 : ℝ) - (-1) by norm_num]
    exact Finset.sub_mem_sub
      (by simp only [X, Finset.mem_insert, Finset.mem_singleton, or_true])
      (by simp only [X, Finset.mem_insert, Finset.mem_singleton, true_or])
  have hbd := card_four_nsmul_sub_three_nsmul_arctan_exp_ge X X
  dsimp only at hbd
  rw [min_self, hcardX] at hbd
  have hrpow4 : ((4 : ℕ) : ℝ) ^ (5 / 2 : ℝ) / 2048 = 1 / 64 := by
    calc ((4 : ℕ) : ℝ) ^ (5 / 2 : ℝ) / 2048
        = ((2 : ℝ) ^ (2 : ℝ)) ^ (5 / 2 : ℝ) / 2048 := by norm_num
      _ = (2 : ℝ) ^ ((2 : ℝ) * (5 / 2 : ℝ)) / 2048 := by rw [← Real.rpow_mul zero_le_two]
      _ = 1 / 64 := by norm_num
  rw [hrpow4] at hbd
  exact ⟨hcardX, hneg3, hpos3, hbd⟩

end ArctanExpDifferenceExpander

end Papers.arxiv_2406_06206
