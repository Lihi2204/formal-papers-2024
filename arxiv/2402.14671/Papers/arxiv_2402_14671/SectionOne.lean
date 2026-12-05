module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, L. Oger, J.R. Partington,
   "Linear isometries of Hol(D)", arXiv:2402.14671, https://arxiv.org/abs/2402.14671, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14671.Basic
public import PaperLib.Dynamics.Complex.BlaschkeProduct

import PaperLib.Analysis.Complex.BlaschkeCharacterization

/-!
# Section 1 Blaschke Characterization and Dilated-Disc Rigidity

Formalization of the finite Blaschke characterization theorem,
its annulus remark (`main.tex` lines 271--274), and the dilated-disc rotation rigidity lemma
from Section 1 of Chalendar--Oger--Partington,
*Linear isometries of $\mathrm{Hol}(\mathbb{D})$* (`arXiv:2402.14671`,
`main.tex`, lines 270--358), expressed natively on the paper's
carrier `HolOpenDisk (1 + ε)` and proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_14671.finite_or_eq_sphere_of_annulus`
- `Papers.arxiv_2402_14671.finite_or_eq_sphere_holOpenDisk`
- `Papers.arxiv_2402_14671.exists_blaschkeProduct_of_unimodular_sphere_eq`
- `Papers.arxiv_2402_14671.jonathan_improved`
- `Papers.arxiv_2402_14671.eq_circle_mul_of_holOpenDisk_dilated`
- `Papers.arxiv_2402_14671.eq_rot_of_mapsTo_dilated_ball`
- `Papers.arxiv_2402_14671.jonathan_improved_finite_witness`
- `Papers.arxiv_2402_14671.dilated_disc_rotation_witness`
- `Papers.arxiv_2402_14671.dilated_disc_sharpness_witness`

## Source correspondence

- `main.tex` (`arXiv:2402.14671`, Section 1):
  - Annulus remark (lines 271--274):
    `Papers.arxiv_2402_14671.finite_or_eq_sphere_of_annulus`.
  - `\label{Thm - Jonathan amélioré}` (lines 276--280):
    `Papers.arxiv_2402_14671.finite_or_eq_sphere_holOpenDisk`,
    `Papers.arxiv_2402_14671.exists_blaschkeProduct_of_unimodular_sphere_eq`,
    `Papers.arxiv_2402_14671.jonathan_improved`.
  - `\label{Lemme du train}` (lines 314--316):
    `Papers.arxiv_2402_14671.eq_circle_mul_of_holOpenDisk_dilated`,
    `Papers.arxiv_2402_14671.eq_rot_of_mapsTo_dilated_ball`.

## Formalization Notes

None. Note that `Complex.finite_or_eq_sphere_of_differentiableOn_annulus` establishes the
boundary unimodularity dichotomy on an annulus $\{z \in \mathbb{C} : 1 - \varepsilon < \lVert z
\rVert < 1 + \varepsilon\}$ without requiring $g(A \cap \overline{\mathbb{D}}) \subseteq
\overline{\mathbb{D}}$. In `\label{Thm - Jonathan amélioré}`, unimodular constant maps
($A = 0$) are included as degree-$0$ finite Blaschke products `Complex.blaschkeProduct u 0`.
-/

public section

namespace Papers.arxiv_2402_14671

open Complex Metric Set
open scoped ComplexConjugate

/-! ### 1. Boundary unimodularity and finite Blaschke characterization -/

/-- **Annulus boundary unimodularity remark** (`main.tex` lines 271--274): if `0 < ε < 1` and `g`
is holomorphic on the open annulus `{z : ℂ | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε}`, then
`{ξ ∈ sphere 0 1 | ‖g ξ‖ = 1}` is either finite or equal to `sphere 0 1`. -/
theorem finite_or_eq_sphere_of_annulus {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε}) :
    {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1}.Finite ∨
      {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1} = sphere (0 : ℂ) 1 :=
  Complex.finite_or_eq_sphere_of_differentiableOn_annulus (r₁ := 1 - ε) (r₂ := 1 + ε)
    (sub_pos.mpr hε₁) (sub_lt_self 1 hε₀) (lt_add_of_pos_right 1 hε₀) hg

/-- **Boundary unimodularity dichotomy on `HolOpenDisk (1 + ε)`** (first part of
`\label{Thm - Jonathan amélioré}`, `main.tex` lines 276--280): for `ε > 0` and
`g : HolOpenDisk (1 + ε)` mapping `closedBall 0 1` into `closedBall 0 1`, the boundary
unimodular locus `{ξ ∈ sphere 0 1 | ‖extendDisc g ξ‖ = 1}` is either finite or all of
`sphere 0 1`. -/
theorem finite_or_eq_sphere_holOpenDisk {ε : ℝ} (hε : 0 < ε) (g : HolOpenDisk (1 + ε))
    (hmaps : MapsTo (extendDisc g) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    {ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc g ξ‖ = 1}.Finite ∨
      {ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc g ξ‖ = 1} = sphere (0 : ℂ) 1 :=
  Complex.finite_or_eq_sphere_of_differentiableOn_ball hε (differentiableOn_extendDisc g) hmaps

/-- **Finite Blaschke representation when `X = sphere 0 1`** (second part of
`\label{Thm - Jonathan amélioré}`, `main.tex` lines 276--280): if `g : HolOpenDisk (1 + ε)`
maps `closedBall 0 1` into itself and attains modulus `1` at every point of `sphere 0 1`, then
`extendDisc g` agrees on `closedBall 0 1` with a finite Blaschke product `Complex.blaschkeProduct
u A` (`A = 0` for unimodular constants) with zeros in `ball 0 ((1 + ε)⁻¹)` closed ball and
satisfies the cleared-denominator identity on `ball 0 (1 + ε)`. -/
theorem exists_blaschkeProduct_of_unimodular_sphere_eq {ε : ℝ} (hε : 0 < ε)
    (g : HolOpenDisk (1 + ε))
    (hmaps : MapsTo (extendDisc g) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hsph_eq : {ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc g ξ‖ = 1} = sphere (0 : ℂ) 1) :
    ∃ (u : Circle) (A : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A ∧
      (∀ a ∈ A, ‖a‖ ≤ (1 + ε)⁻¹) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + ε),
        extendDisc g z * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
          (u : ℂ) * (A.map fun a ↦ z - a).prod) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, extendDisc g z = Complex.blaschkeProduct u A z) := by
  have hsph : MapsTo (extendDisc g) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
    intro ξ hξ
    rw [← hsph_eq] at hξ
    exact mem_sphere_zero_iff_norm.mpr hξ.2
  exact Complex.exists_blaschkeProduct_of_mapsTo_closedBall_of_mapsTo_sphere hε
    (differentiableOn_extendDisc g) hmaps hsph

/-- **Theorem `\label{Thm - Jonathan amélioré}`** (`main.tex` lines 276--280): for `ε > 0` and
`g : HolOpenDisk (1 + ε)` with `extendDisc g '' closedBall 0 1 ⊆ closedBall 0 1`, the unimodular
boundary set `X = {ξ ∈ sphere 0 1 | ‖extendDisc g ξ‖ = 1}` is either finite or equal to
`sphere 0 1`, and if `X = sphere 0 1` then `g` is a finite Blaschke product. -/
theorem jonathan_improved {ε : ℝ} (hε : 0 < ε) (g : HolOpenDisk (1 + ε))
    (hmaps : MapsTo (extendDisc g) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    ({ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc g ξ‖ = 1}.Finite ∨
      {ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc g ξ‖ = 1} = sphere (0 : ℂ) 1) ∧
    ({ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc g ξ‖ = 1} = sphere (0 : ℂ) 1 →
      ∃ (u : Circle) (A : Multiset ℂ),
        Complex.IsUnitDiscBlaschkeZeros A ∧
        (∀ a ∈ A, ‖a‖ ≤ (1 + ε)⁻¹) ∧
        (∀ z ∈ ball (0 : ℂ) (1 + ε),
          extendDisc g z * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
            (u : ℂ) * (A.map fun a ↦ z - a).prod) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, extendDisc g z = Complex.blaschkeProduct u A z)) :=
  ⟨finite_or_eq_sphere_holOpenDisk hε g hmaps,
    exists_blaschkeProduct_of_unimodular_sphere_eq hε g hmaps⟩

/-! ### 2. Dilated-disc rotation rigidity -/

/-- **Dilated-disc rotation rigidity (pointwise form, `main.tex` lines
314--316)**: for `ε > 0`, if `f : HolOpenDisk (1 + ε)` satisfies
`extendDisc f '' closedBall 0 1 = closedBall 0 1` and maps `ball 0 (1 + ε)` into itself, then
`extendDisc f z = β * z` on `ball 0 (1 + ε)` for some `β : Circle`. -/
theorem eq_circle_mul_of_holOpenDisk_dilated {ε : ℝ} (hε : 0 < ε) (f : HolOpenDisk (1 + ε))
    (himg : extendDisc f '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1)
    (hdil : MapsTo (extendDisc f) (ball (0 : ℂ) (1 + ε)) (ball (0 : ℂ) (1 + ε))) :
    ∃ β : Circle, ∀ z ∈ ball (0 : ℂ) (1 + ε), extendDisc f z = (β : ℂ) * z :=
  Complex.eq_circle_mul_of_mapsTo_dilated_ball hε (differentiableOn_extendDisc f) himg hdil

/-- **Dilated-disc rotation rigidity (carrier form, `main.tex` lines
314--316)**: under the hypotheses of `eq_circle_mul_of_holOpenDisk_dilated`, `f` equals
`(β : ℂ) • monom (1 + ε) 1` in `HolOpenDisk (1 + ε)` for some `β : Circle`. -/
theorem eq_rot_of_mapsTo_dilated_ball {ε : ℝ} (hε : 0 < ε) (f : HolOpenDisk (1 + ε))
    (himg : extendDisc f '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1)
    (hdil : MapsTo (extendDisc f) (ball (0 : ℂ) (1 + ε)) (ball (0 : ℂ) (1 + ε))) :
    ∃ β : Circle, f = (β : ℂ) • monom (1 + ε) 1 := by
  obtain ⟨β, hβ⟩ := eq_circle_mul_of_holOpenDisk_dilated hε f himg hdil
  refine ⟨β, HolOpenDisk.ext_ball fun z hz ↦ ?_⟩
  rw [hβ z hz, extendDisc_smul, extendDisc_monom 1 hz, pow_one]

/-! ### 3. Concrete non-vacuity and sharpness witnesses on `HolOpenDisk` -/

/-- **Positive finite-branch witness for `\label{Thm - Jonathan amélioré}`**: the affine map
`z ↦ (1 + z) / 2` in `HolOpenDisk (1 + 1)` maps `closedBall 0 1` into itself with unimodular
boundary set `{1}`. -/
theorem jonathan_improved_finite_witness :
    let g : HolOpenDisk (1 + 1) :=
      ofDisc (fun z : ℂ ↦ (1 + z) / 2)
        (((differentiableOn_const 1).add differentiableOn_id).div_const 2)
    MapsTo (extendDisc g) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      {ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc g ξ‖ = 1} = {(1 : ℂ)} := by
  intro g
  obtain ⟨_, hmaps, hset⟩ := Complex.one_add_div_two_finite_sphere_witness
  have hext : ∀ z ∈ closedBall (0 : ℂ) 1, extendDisc g z = (1 + z) / 2 := fun z hz ↦
    extendDisc_ofDisc_of_mem _ _ (closedBall_subset_ball (by norm_num) hz)
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · simpa only [hext z hz] using hmaps hz
  · ext ξ
    simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm, mem_singleton_iff]
    constructor
    · rintro ⟨hξ, hnorm⟩
      have hξ_cb : ξ ∈ closedBall (0 : ℂ) 1 :=
        sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr hξ)
      rw [hext ξ hξ_cb] at hnorm
      have hmem : ξ ∈ {w ∈ sphere (0 : ℂ) 1 | ‖(1 + w) / 2‖ = 1} :=
        ⟨mem_sphere_zero_iff_norm.mpr hξ, hnorm⟩
      rwa [hset, mem_singleton_iff] at hmem
    · rintro rfl
      refine ⟨norm_one, ?_⟩
      rw [hext 1 (by simp)]
      norm_num

/-- **Positive rotation witness for `\label{Lemme du train}`**: for every `ε > 0`,
`(Complex.I : ℂ) • monom (1 + ε) 1` in `HolOpenDisk (1 + ε)` satisfies all hypotheses of
`eq_rot_of_mapsTo_dilated_ball` and is distinct from `monom (1 + ε) 1`. -/
theorem dilated_disc_rotation_witness {ε : ℝ} (hε : 0 < ε) :
    let f : HolOpenDisk (1 + ε) := (Complex.I : ℂ) • monom (1 + ε) 1
    extendDisc f '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1 ∧
      MapsTo (extendDisc f) (ball (0 : ℂ) (1 + ε)) (ball (0 : ℂ) (1 + ε)) ∧
      f ≠ monom (1 + ε) 1 := by
  intro f
  obtain ⟨_, himg, hdil, h1_ball, hI1⟩ := Complex.I_mul_dilated_ball_witness hε
  have heq : ∀ z ∈ ball (0 : ℂ) (1 + ε), extendDisc f z = Complex.I * z := fun z hz ↦ by
    simp [f, extendDisc_smul, extendDisc_monom 1 hz]
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 + ε) :=
    closedBall_subset_ball (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have himg_eq : extendDisc f '' closedBall (0 : ℂ) 1 =
        (fun z : ℂ ↦ Complex.I * z) '' closedBall (0 : ℂ) 1 := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (heq z (hcb_sub hz)).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, heq z (hcb_sub hz)⟩
    rw [himg_eq, himg]
  · intro z hz
    rw [heq z hz]
    exact hdil hz
  · intro h_eq
    have hval := congrArg (fun g : HolOpenDisk (1 + ε) ↦ extendDisc g 1) h_eq
    rw [heq 1 h1_ball, extendDisc_monom 1 h1_ball, pow_one] at hval
    exact hI1 hval

/-- **Sharpness witness for `\label{Lemme du train}`**: the degree-`1` finite Blaschke product
`blaschkeProduct 1 {1 / 2}` lies in `HolOpenDisk (1 + 1 / 2)` and maps `closedBall 0 1` onto
itself, yet fails dilated-disc invariance `ball 0 (1 + 1 / 2) → ball 0 (1 + 1 / 2)` and is not a
rotation. -/
theorem dilated_disc_sharpness_witness :
    ∃ f : HolOpenDisk (1 + 1 / 2),
      (∀ z ∈ ball (0 : ℂ) (1 + 1 / 2),
        extendDisc f z = Complex.blaschkeProduct 1 ({(1 / 2 : ℂ)} : Multiset ℂ) z) ∧
        extendDisc f '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1 ∧
        ¬ MapsTo (extendDisc f) (ball (0 : ℂ) (1 + 1 / 2)) (ball (0 : ℂ) (1 + 1 / 2)) ∧
        ¬ ∃ β : Circle, f = (β : ℂ) • monom (1 + 1 / 2) 1 := by
  obtain ⟨hdiff, himg, hnot_maps, hnot_rot⟩ :=
    Complex.blaschkeFactor_half_dilated_counterexample
  let f : HolOpenDisk (1 + 1 / 2) :=
    ofDisc (Complex.blaschkeProduct 1 ({(1 / 2 : ℂ)} : Multiset ℂ)) hdiff
  have heq : ∀ z ∈ ball (0 : ℂ) (1 + 1 / 2),
      extendDisc f z = Complex.blaschkeProduct 1 ({(1 / 2 : ℂ)} : Multiset ℂ) z := fun z hz ↦
    extendDisc_ofDisc_of_mem _ _ hz
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 + 1 / 2) :=
    closedBall_subset_ball (by norm_num)
  refine ⟨f, heq, ?_, ?_, ?_⟩
  · have himg_eq : extendDisc f '' closedBall (0 : ℂ) 1 =
        Complex.blaschkeProduct 1 ({(1 / 2 : ℂ)} : Multiset ℂ) '' closedBall (0 : ℂ) 1 := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (heq z (hcb_sub hz)).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, heq z (hcb_sub hz)⟩
    rw [himg_eq, himg]
  · intro hmaps
    apply hnot_maps
    intro z hz
    rw [← heq z hz]
    exact hmaps hz
  · rintro ⟨β, hβ⟩
    apply hnot_rot
    refine ⟨β, fun z hz ↦ ?_⟩
    have hval := congrArg (fun g : HolOpenDisk (1 + 1 / 2) ↦ extendDisc g z) hβ
    rw [heq z hz, extendDisc_smul, extendDisc_monom 1 hz, pow_one] at hval
    exact hval

end Papers.arxiv_2402_14671

end
