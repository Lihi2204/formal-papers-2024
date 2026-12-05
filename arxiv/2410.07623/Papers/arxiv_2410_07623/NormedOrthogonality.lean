module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn, "Projections in an order
   unit space and orthogonality", arXiv:2410.07623, https://arxiv.org/abs/2410.07623. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.OrderUnitSpace.Basic
public import PaperLib.Analysis.Normed.OrderUnitSpace.Orthogonality

/-!
# Normed $1$- and $\infty$-Orthogonality and Extensive $\infty$-Orthogonality

This module formalizes Sections 2 and 3 of Anil Kumar Karn's paper *Projections in an order unit
space and orthogonality* (`arXiv:2410.07623`), establishing normed characterizations of $1$- and
$\infty$-orthogonality, the duality between $1$- and $\infty$-orthogonality, extensive
$\infty$-orthogonality, its coincidence with absolute $\infty$-orthogonality in absolute
order-unit spaces, and the $\mathrm{C}^*$-algebraic orthogonality equivalence.

## Main declarations

- `Papers.arxiv_2410_07623.prop_orth1`: characterization of normed $1$-orthogonality
  $x \perp_1 y$ by $\|x \pm y\| = \|x\| + \|y\|$.
- `Papers.arxiv_2410_07623.lemma_pd_one`, `Papers.arxiv_2410_07623.lemma_pd_two`,
  `Papers.arxiv_2410_07623.lemma_pd`: duality between $1$-orthogonality and
  $\infty$-orthogonality for normalized sums and differences
  $\|x\|^{-1} x \pm \|y\|^{-1} y$.
- `Papers.arxiv_2410_07623.prop_oinfty`: characterization of normed $\infty$-orthogonality
  $x \perp_\infty y$ for nonzero vectors by $\|\|x\|^{-1} x \pm \|y\|^{-1} y\| = 1$.
- `Papers.arxiv_2410_07623.ExtInftyOrthogonal` (`⊥∞ᵉ`),
  `Papers.arxiv_2410_07623.extInftyOrthogonal_def`,
  `Papers.arxiv_2410_07623.extInftyOrthogonal_iff`: extensive $\infty$-orthogonality
  $[-u, u] \perp_\infty [-v, v]$ for nonnegative elements $u, v \in V^+$.
- `Papers.arxiv_2410_07623.thm_e_eq_a`, `Papers.arxiv_2410_07623.thm_e_eq_a_iff`:
  coincidence of extensive $\infty$-orthogonality ($u \perp_\infty^e v$) and absolute
  $\infty$-orthogonality ($u \perp_\infty^a v$) for positive elements in any absolute order-unit
  space.
- `Papers.arxiv_2410_07623.cor_cstar_ortho`, `Papers.arxiv_2410_07623.cor_cstar_ext_iff_abs`,
  `Papers.arxiv_2410_07623.cor_cstar_abs_iff_mul_eq_zero`,
  `Papers.arxiv_2410_07623.cor_cstar_ext_iff_mul_eq_zero`,
  `Papers.arxiv_2410_07623.cor_unital_cstar_ortho`: equivalence of $a \perp_\infty^e b$,
  $a \perp_\infty^a b$, and $a b = 0$ for positive elements in non-unital and unital
  $\mathrm{C}^*$-algebras.

## Source correspondence

- `OUP-ortho.tex`:
  - Section 2 (`Orthogonality in normed linear spaces`): `prop_orth1`, `lemma_pd_one`,
    `lemma_pd_two`, `lemma_pd`, `prop_oinfty`.
  - Section 3 (`Expanding orthogonality`): `ExtInftyOrthogonal`, `thm_e_eq_a`, `thm_e_eq_a_iff`,
    `cor_cstar_ortho`, `cor_cstar_ext_iff_abs`, `cor_cstar_abs_iff_mul_eq_zero`,
    `cor_cstar_ext_iff_mul_eq_zero`, `cor_unital_cstar_ortho`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_07623

open PaperLib.OrderUnitSpace
open scoped PaperLib.OrderUnitSpace

/-! ### Section 2: Orthogonality in Normed Linear Spaces -/

private lemma isOneOrthogonal_of_norm_add_le_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x y : X} (hadd : ‖x + y‖ = ‖x‖ + ‖y‖) {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1) : ‖x + k • y‖ = ‖x‖ + ‖k • y‖ := by
  have h1 : ‖x‖ + ‖y‖ ≤ ‖x + k • y‖ + (1 - k) * ‖y‖ :=
    (by rw [← hadd, add_assoc, ← add_smul, add_sub_cancel, one_smul] :
        ‖x‖ + ‖y‖ = ‖(x + k • y) + (1 - k) • y‖).trans_le
      ((norm_add_le _ _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hk1)]))
  exact le_antisymm (norm_add_le x (k • y))
    (by rw [norm_smul, Real.norm_of_nonneg hk0]; linarith)

/-- Characterization of normed $1$-orthogonality: `x ⊥₁ y` if and only if
`‖x + y‖ = ‖x‖ + ‖y‖` and `‖x - y‖ = ‖x‖ + ‖y‖`. -/
theorem prop_orth1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) : (x ⊥₁ y) ↔ ‖x + y‖ = ‖x‖ + ‖y‖ ∧ ‖x - y‖ = ‖x‖ + ‖y‖ := by
  refine ⟨fun h ↦ ⟨h.norm_add_eq, h.norm_sub_eq⟩, fun ⟨hadd, hsub⟩ ↦ ?_⟩
  have hnonneg : ∀ {a b : X}, ‖a + b‖ = ‖a‖ + ‖b‖ → ∀ {k : ℝ}, 0 ≤ k →
      ‖a + k • b‖ = ‖a‖ + ‖k • b‖ := fun {a b} hab {k} hk ↦ by
    rcases le_total k 1 with hk1 | hk1
    · exact isOneOrthogonal_of_norm_add_le_one hab hk hk1
    · have hkpos : 0 < k := zero_lt_one.trans_le hk1
      have hyx := isOneOrthogonal_of_norm_add_le_one
        (show ‖b + a‖ = ‖b‖ + ‖a‖ from by rw [add_comm b a, hab, add_comm ‖a‖ ‖b‖])
        (inv_nonneg.mpr hk) (inv_le_one_of_one_le₀ hk1)
      rw [show a + k • b = k • (b + k⁻¹ • a) from by
            rw [smul_add, smul_smul, mul_inv_cancel₀ hkpos.ne', one_smul, add_comm],
        norm_smul, Real.norm_of_nonneg hk, hyx, mul_add, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hk), ← mul_assoc, mul_inv_cancel₀ hkpos.ne',
        one_mul, norm_smul, Real.norm_of_nonneg hk, add_comm]
  intro k
  rcases le_total 0 k with hk | hk
  · exact hnonneg hadd hk
  · simpa only [neg_smul, smul_neg, neg_neg] using hnonneg
      (show ‖x + (-y)‖ = ‖x‖ + ‖-y‖ from by simpa only [← sub_eq_add_neg, norm_neg] using hsub)
      (neg_nonneg.mpr hk)

private lemma norm_smul_add_smul_of_isOneOrthogonal {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ⊥₁ y) (a b : ℝ) :
    ‖a • x + b • y‖ = |a| + |b| := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [norm_smul, hy]
  · rw [show a • x + b • y = a • (x + (b / a) • y) from by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ ha],
      norm_smul, h (b / a), norm_smul, hx, hy, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_add, abs_div, mul_one, mul_one, mul_div_cancel₀ _ (abs_ne_zero.mpr ha)]

private lemma norm_smul_add_smul_of_isInftyOrthogonal {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ⊥∞ y) (a b : ℝ) :
    ‖a • x + b • y‖ = max |a| |b| := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [norm_smul, hy]
  · rw [show a • x + b • y = a • (x + (b / a) • y) from by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ ha],
      norm_smul, h (b / a), norm_smul, hx, hy, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_max_of_nonneg _ _ (abs_nonneg a), abs_div, mul_one, mul_one,
      mul_div_cancel₀ _ (abs_ne_zero.mpr ha)]

/-- Duality from $1$-orthogonality to $\infty$-orthogonality: if `x ⊥₁ y` for nonzero `x, y`,
then `‖x‖⁻¹ • x + ‖y‖⁻¹ • y` and `‖x‖⁻¹ • x - ‖y‖⁻¹ • y` are $\infty$-orthogonal. -/
theorem lemma_pd_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ⊥₁ y) :
    (‖x‖⁻¹ • x + ‖y‖⁻¹ • y) ⊥∞ (‖x‖⁻¹ • x - ‖y‖⁻¹ • y) := by
  set x₀ : X := ‖x‖⁻¹ • x
  set y₀ : X := ‖y‖⁻¹ • y
  have hx₀ : ‖x₀‖ = 1 := norm_smul_inv_norm hx
  have hy₀ : ‖y₀‖ = 1 := norm_smul_inv_norm hy
  have h₀ : x₀ ⊥₁ y₀ := (isOneOrthogonal_inv_norm_smul_iff x y).mpr h
  intro k
  rw [show (x₀ + y₀) + k • (x₀ - y₀) = (1 + k) • x₀ + (1 - k) • y₀ from by module,
    show x₀ + y₀ = (1 : ℝ) • x₀ + (1 : ℝ) • y₀ from by module,
    show k • (x₀ - y₀) = k • x₀ + (-k) • y₀ from by module,
    norm_smul_add_smul_of_isOneOrthogonal hx₀ hy₀ h₀,
    norm_smul_add_smul_of_isOneOrthogonal hx₀ hy₀ h₀,
    norm_smul_add_smul_of_isOneOrthogonal hx₀ hy₀ h₀,
    abs_one, abs_neg]
  rcases le_total k 0 with hk0 | hk0
  · rw [abs_of_nonpos hk0, abs_of_nonneg (by linarith : 0 ≤ 1 - k)]
    rcases le_total k (-1) with hk1 | hk1
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg hk0, abs_of_nonneg (by linarith : 0 ≤ 1 + k)]
    rcases le_total k 1 with hk1 | hk1
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring

/-- Duality from $\infty$-orthogonality to $1$-orthogonality: if `x ⊥∞ y` for nonzero `x, y`,
then `‖x‖⁻¹ • x + ‖y‖⁻¹ • y` and `‖x‖⁻¹ • x - ‖y‖⁻¹ • y` are $1$-orthogonal. -/
theorem lemma_pd_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ⊥∞ y) :
    (‖x‖⁻¹ • x + ‖y‖⁻¹ • y) ⊥₁ (‖x‖⁻¹ • x - ‖y‖⁻¹ • y) := by
  set x₀ : X := ‖x‖⁻¹ • x
  set y₀ : X := ‖y‖⁻¹ • y
  have hx₀ : ‖x₀‖ = 1 := norm_smul_inv_norm hx
  have hy₀ : ‖y₀‖ = 1 := norm_smul_inv_norm hy
  have h₀ : x₀ ⊥∞ y₀ := (isInftyOrthogonal_inv_norm_smul_iff x y).mpr h
  intro k
  rw [show (x₀ + y₀) + k • (x₀ - y₀) = (1 + k) • x₀ + (1 - k) • y₀ from by module,
    show x₀ + y₀ = (1 : ℝ) • x₀ + (1 : ℝ) • y₀ from by module,
    show k • (x₀ - y₀) = k • x₀ + (-k) • y₀ from by module,
    norm_smul_add_smul_of_isInftyOrthogonal hx₀ hy₀ h₀,
    norm_smul_add_smul_of_isInftyOrthogonal hx₀ hy₀ h₀,
    norm_smul_add_smul_of_isInftyOrthogonal hx₀ hy₀ h₀,
    abs_one, abs_neg, max_self, max_self]
  rcases le_total k 0 with hk0 | hk0
  · rw [abs_of_nonpos hk0, abs_of_nonneg (by linarith : 0 ≤ 1 - k), max_eq_right]
    · ring
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg hk0, abs_of_nonneg (by linarith : 0 ≤ 1 + k), max_eq_left]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Duality between normed $1$-orthogonality and $\infty$-orthogonality for normalized sums and
differences of nonzero vectors. -/
theorem lemma_pd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ⊥₁ y → (‖x‖⁻¹ • x + ‖y‖⁻¹ • y) ⊥∞ (‖x‖⁻¹ • x - ‖y‖⁻¹ • y)) ∧
      ((x ⊥∞ y) → (‖x‖⁻¹ • x + ‖y‖⁻¹ • y) ⊥₁ (‖x‖⁻¹ • x - ‖y‖⁻¹ • y)) :=
  ⟨lemma_pd_one hx hy, lemma_pd_two hx hy⟩

/-- Unit-vector norm characterization of $\infty$-orthogonality for nonzero vectors: `x ⊥∞ y` if
and only if `‖‖x‖⁻¹ • x + ‖y‖⁻¹ • y‖ = 1` and `‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ = 1`. -/
theorem prop_oinfty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ⊥∞ y) ↔ ‖‖x‖⁻¹ • x + ‖y‖⁻¹ • y‖ = 1 ∧ ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ = 1 := by
  set x₀ : X := ‖x‖⁻¹ • x
  set y₀ : X := ‖y‖⁻¹ • y
  have hx₀ : ‖x₀‖ = 1 := norm_smul_inv_norm hx
  have hy₀ : ‖y₀‖ = 1 := norm_smul_inv_norm hy
  rw [← isInftyOrthogonal_inv_norm_smul_iff x y]
  refine ⟨fun h ↦ ⟨by simpa [x₀, y₀, hx₀, hy₀] using h.norm_add_eq_max,
    by simpa [x₀, y₀, hx₀, hy₀] using h.norm_sub_eq_max⟩, fun ⟨hadd, hsub⟩ ↦ ?_⟩
  set u : X := x₀ + y₀
  set v : X := x₀ - y₀
  have hu_norm : ‖u‖ = 1 := hadd
  have hv_norm : ‖v‖ = 1 := hsub
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  have huv1 : u ⊥₁ v := (prop_orth1 u v).mpr
    ⟨by rw [show u + v = (2 : ℝ) • x₀ from by dsimp only [u, v]; module,
          norm_smul, Real.norm_of_nonneg zero_le_two, hx₀, hu_norm, hv_norm]; norm_num,
     by rw [show u - v = (2 : ℝ) • y₀ from by dsimp only [u, v]; module,
          norm_smul, Real.norm_of_nonneg zero_le_two, hy₀, hu_norm, hv_norm]; norm_num⟩
  have hpd := lemma_pd_one hu0 hv0 huv1
  rw [hu_norm, hv_norm, inv_one, one_smul, one_smul,
    show u + v = (2 : ℝ) • x₀ from by dsimp only [u, v]; module,
    show u - v = (2 : ℝ) • y₀ from by dsimp only [u, v]; module] at hpd
  rwa [isInftyOrthogonal_smul_left_iff two_ne_zero,
    isInftyOrthogonal_smul_right_iff two_ne_zero] at hpd

/-- Unit-ball criterion for $\infty$-orthogonality of unit vectors: if `‖x‖ = 1`, `‖y‖ = 1`,
`‖x + y‖ ≤ 1`, and `‖x - y‖ ≤ 1`, then `x ⊥∞ y`. -/
theorem isInftyOrthogonal_of_unit_ball_bounds {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hadd : ‖x + y‖ ≤ 1) (hsub : ‖x - y‖ ≤ 1) : x ⊥∞ y := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have h2 : 2 ≤ ‖x + y‖ + ‖x - y‖ :=
    (by rw [norm_smul, Real.norm_of_nonneg zero_le_two, hx, mul_one] :
        (2 : ℝ) = ‖(2 : ℝ) • x‖).trans_le
      ((by rw [two_smul]; abel_nf : ‖(2 : ℝ) • x‖ = ‖(x + y) + (x - y)‖).trans_le
        (norm_add_le _ _))
  have hadd1 : ‖‖x‖⁻¹ • x + ‖y‖⁻¹ • y‖ = 1 := by
    simpa [hx, hy] using le_antisymm hadd (by linarith)
  have hsub1 : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ = 1 := by
    simpa [hx, hy] using le_antisymm hsub (by linarith)
  simpa [hx, hy] using (prop_oinfty hx0 hy0).mpr ⟨hadd1, hsub1⟩

/-! ### Section 3: Expanding Orthogonality -/

/-- Extensive $\infty$-orthogonality: `u ⊥∞ᵉ v` when `x ⊥∞ y` for all `x ∈ [-u, u], y ∈ [-v, v]`. -/
def ExtInftyOrthogonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    (u v : V) : Prop := ∀ x ∈ Set.Icc (-u) u, ∀ y ∈ Set.Icc (-v) v, x ⊥∞ y

@[inherit_doc] scoped infix:50 " ⊥∞ᵉ " => ExtInftyOrthogonal

/-- Equational unfolding of `ExtInftyOrthogonal`. -/
theorem extInftyOrthogonal_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    (u v : V) : (u ⊥∞ᵉ v) ↔ ∀ x ∈ Set.Icc (-u) u, ∀ y ∈ Set.Icc (-v) v, x ⊥∞ y := Iff.rfl

/-- Logical equivalence unfolding `ExtInftyOrthogonal`. -/
theorem extInftyOrthogonal_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    (u v : V) : (u ⊥∞ᵉ v) ↔ ∀ ⦃x y : V⦄, -u ≤ x → x ≤ u → -v ≤ y → y ≤ v → x ⊥∞ y :=
  ⟨fun h x y h1 h2 h3 h4 ↦ h x ⟨h1, h2⟩ y ⟨h3, h4⟩, fun h _ hx _ hy ↦ h hx.1 hx.2 hy.1 hy.2⟩

/-- Symmetry of extensive $\infty$-orthogonality. -/
@[symm] theorem ExtInftyOrthogonal.symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] {u v : V} (h : u ⊥∞ᵉ v) : v ⊥∞ᵉ u := fun y hy x hx ↦ (h x hx y hy).symm

/-- Commutativity equivalence for extensive $\infty$-orthogonality. -/
theorem extInftyOrthogonal_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] (u v : V) :
    (u ⊥∞ᵉ v) ↔ (v ⊥∞ᵉ u) := ⟨ExtInftyOrthogonal.symm, ExtInftyOrthogonal.symm⟩

/-- Zero is extensively $\infty$-orthogonal on the left to any element. -/
@[simp] theorem extInftyOrthogonal_zero_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] (v : V) : (0 : V) ⊥∞ᵉ v := fun x hx y _ ↦ by
  rw [neg_zero, Set.Icc_self, Set.mem_singleton_iff] at hx; rw [hx]
  exact isInftyOrthogonal_zero_left y

/-- Any element is extensively $\infty$-orthogonal on the right to zero. -/
@[simp] theorem extInftyOrthogonal_zero_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] (u : V) : u ⊥∞ᵉ (0 : V) := (extInftyOrthogonal_zero_left u).symm

private lemma inv_smul_mem_Icc_of_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [PosSMulMono ℝ V] {r : ℝ} (hr : 0 < r) {u v : V}
    (hlo : -(r • u) ≤ v) (hhi : v ≤ r • u) : r⁻¹ • v ∈ Set.Icc (-u) u :=
  ⟨(by rw [smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] :
        -u = r⁻¹ • (-(r • u))).trans_le (smul_le_smul_of_nonneg_left hlo (inv_pos.mpr hr).le),
    (smul_le_smul_of_nonneg_left hhi (inv_pos.mpr hr).le).trans_eq
      (by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul])⟩

/-- Nonnegative left scalar multiplication preserves `ExtInftyOrthogonal`. -/
theorem ExtInftyOrthogonal.smul_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [PosSMulMono ℝ V] {u v : V} (h : u ⊥∞ᵉ v) {c : ℝ} (hc : 0 ≤ c) :
    (c • u) ⊥∞ᵉ v := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simpa only [zero_smul] using extInftyOrthogonal_zero_left v
  · exact fun x hx y hy ↦ by
      simpa only [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul] using
        (h (c⁻¹ • x) (inv_smul_mem_Icc_of_pos hcpos hx.1 hx.2) y hy).smul_left c

/-- Nonnegative right scalar multiplication preserves `ExtInftyOrthogonal`. -/
theorem ExtInftyOrthogonal.smul_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [PosSMulMono ℝ V] {u v : V} (h : u ⊥∞ᵉ v) {c : ℝ} (hc : 0 ≤ c) :
    u ⊥∞ᵉ (c • v) := (h.symm.smul_left hc).symm

/-- Downward order monotonicity of `ExtInftyOrthogonal`. -/
theorem ExtInftyOrthogonal.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] {u₁ u₂ v₁ v₂ : V} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (h : u₂ ⊥∞ᵉ v₂) : u₁ ⊥∞ᵉ v₁ :=
  fun _ hx _ hy ↦ h _ (Set.Icc_subset_Icc (neg_le_neg hu) hu hx) _
    (Set.Icc_subset_Icc (neg_le_neg hv) hv hy)

/-- `ExtInftyOrthogonal` implies `AbsInftyOrthogonal` for nonnegative elements. -/
theorem ExtInftyOrthogonal.absInftyOrthogonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] {u v : V} (h : u ⊥∞ᵉ v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ⊥∞ᵃ v := fun _ hx _ hy ↦
  h _ (Set.Icc_subset_Icc_left (neg_nonpos.mpr hu) hx) _
    (Set.Icc_subset_Icc_left (neg_nonpos.mpr hv) hy)

/-- `ExtInftyOrthogonal` implies `IsInftyOrthogonal` for nonnegative elements. -/
theorem ExtInftyOrthogonal.isInftyOrthogonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] {u v : V} (h : u ⊥∞ᵉ v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ⊥∞ v := (h.absInftyOrthogonal hu hv).isInftyOrthogonal hu hv

private lemma half_add_sub_mem_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u x : V}
    (hx : x ∈ Set.Icc (-u) u) :
    (2 : ℝ)⁻¹ • (u + x) ∈ Set.Icc 0 u ∧ (2 : ℝ)⁻¹ • (u - x) ∈ Set.Icc 0 u :=
  ⟨⟨smul_nonneg (by positivity) (by rw [← neg_le_iff_add_nonneg']; exact hx.1),
    (smul_le_smul_of_nonneg_left (add_le_add_right hx.2 u) (by positivity)).trans_eq
      (by rw [← two_smul ℝ u, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])⟩,
   ⟨smul_nonneg (by positivity) (sub_nonneg.mpr hx.2),
    (smul_le_smul_of_nonneg_left (sub_le_sub_left hx.1 u) (by positivity)).trans_eq
      (by rw [sub_neg_eq_add, ← two_smul ℝ u, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])⟩⟩

/-- In any absolute order-unit space, absolute $\infty$-orthogonality implies extensive
$\infty$-orthogonality. -/
theorem thm_e_eq_a {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V} [IsAbsoluteOrderUnitSpace V e]
    {u v : V} (h : u ⊥∞ᵃ v) : u ⊥∞ᵉ v := by
  intro x hx y hy
  obtain ⟨hu₁, hu₂⟩ := half_add_sub_mem_Icc hx
  obtain ⟨hv₁, hv₂⟩ := half_add_sub_mem_Icc hy
  have hu₁₂ : (2 : ℝ)⁻¹ • (u + x) - (2 : ℝ)⁻¹ • (u - x) = x := by
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ x, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have hv₁₂ : (2 : ℝ)⁻¹ • (v + y) - (2 : ℝ)⁻¹ • (v - y) = y := by
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ y, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have h_u_ay : ∀ {z : V}, z ∈ Set.Icc 0 u → z ⊥∞ᵃ IsAbsoluteOrderUnitSpace.abs e y := fun hz ↦ by
    rw [← hv₁₂]
    exact (IsAbsoluteOrderUnitSpace.absInftyOrthogonal_abs_sub hv₁.1 hv₂.1 hz.1
      (h.mono hz.2 hv₁.2).symm (h.mono hz.2 hv₂.2).symm).symm
  have habs_orth : IsAbsoluteOrderUnitSpace.abs e x ⊥∞ IsAbsoluteOrderUnitSpace.abs e y := by
    have h_ax_ay : IsAbsoluteOrderUnitSpace.abs e x ⊥∞ᵃ IsAbsoluteOrderUnitSpace.abs e y := by
      rw [← hu₁₂]
      exact IsAbsoluteOrderUnitSpace.absInftyOrthogonal_abs_sub hu₁.1 hu₂.1
        (abs_nonneg (e := e) y) (h_u_ay hu₁) (h_u_ay hu₂)
    exact h_ax_ay.isInftyOrthogonal (abs_nonneg (e := e) x) (abs_nonneg (e := e) y)
  by_cases hx0 : x = 0
  · rw [hx0]; exact isInftyOrthogonal_zero_left y
  · by_cases hy0 : y = 0
    · rw [hy0]; exact isInftyOrthogonal_zero_right x
    · have hnorm_inv : ∀ {z : V}, z ≠ 0 → ‖‖z‖⁻¹ • IsAbsoluteOrderUnitSpace.abs e z‖ = 1 :=
        fun {z} hz ↦ by
          have hnz := norm_pos_iff.mpr hz
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnz.le),
            IsAbsoluteOrderUnitSpace.norm_abs, inv_mul_cancel₀ hnz.ne']
      set s : V := ‖x‖⁻¹ • IsAbsoluteOrderUnitSpace.abs e x +
        ‖y‖⁻¹ • IsAbsoluteOrderUnitSpace.abs e y
      have hsum_norm : ‖s‖ = 1 := by
        rw [((habs_orth.smul_left ‖x‖⁻¹).smul_right ‖y‖⁻¹).norm_add_eq_max,
          hnorm_inv hx0, hnorm_inv hy0, max_self]
      have hle_inv : ∀ {z : V}, -(‖z‖⁻¹ • IsAbsoluteOrderUnitSpace.abs e z) ≤ ‖z‖⁻¹ • z ∧
          ‖z‖⁻¹ • z ≤ ‖z‖⁻¹ • IsAbsoluteOrderUnitSpace.abs e z := fun {z} ↦
        ⟨(smul_neg ‖z‖⁻¹ _).symm.trans_le (smul_le_smul_of_nonneg_left
            (IsAbsoluteOrderUnitSpace.neg_abs_le (e := e) z) (inv_nonneg.mpr (norm_nonneg z))),
          smul_le_smul_of_nonneg_left (IsAbsoluteOrderUnitSpace.le_abs (e := e) z)
            (inv_nonneg.mpr (norm_nonneg z))⟩
      obtain ⟨hx_lo, hx_hi⟩ := hle_inv (z := x)
      obtain ⟨hy_lo, hy_hi⟩ := hle_inv (z := y)
      have hadd_le : ‖‖x‖⁻¹ • x + ‖y‖⁻¹ • y‖ ≤ 1 := by
        have hmax := norm_le_max_of_le_of_le (e := e) (a := -s) (b := s)
          (by dsimp only [s]; rw [neg_add]; exact add_le_add hx_lo hy_lo) (add_le_add hx_hi hy_hi)
        rwa [norm_neg, max_self, hsum_norm] at hmax
      have hsub_le : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 1 := by
        have h1 : -s ≤ ‖x‖⁻¹ • x - ‖y‖⁻¹ • y := by
          dsimp only [s]; rw [neg_add, sub_eq_add_neg]; exact add_le_add hx_lo (neg_le_neg hy_hi)
        have h2 : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y ≤ s := by
          dsimp only [s]; rw [sub_eq_add_neg]; exact add_le_add hx_hi (neg_le.mp hy_lo)
        have hmax := norm_le_max_of_le_of_le (e := e) h1 h2
        rwa [norm_neg, max_self, hsum_norm] at hmax
      exact (isInftyOrthogonal_inv_norm_smul_iff x y).mp
        (isInftyOrthogonal_of_unit_ball_bounds (norm_smul_inv_norm hx0)
          (norm_smul_inv_norm hy0) hadd_le hsub_le)

/-- Coincidence of extensive and absolute $\infty$-orthogonality for nonnegative elements in any
absolute order-unit space. -/
theorem thm_e_eq_a_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V} [IsAbsoluteOrderUnitSpace V e]
    {u v : V} (hu : 0 ≤ u) (hv : 0 ≤ v) : (u ⊥∞ᵉ v) ↔ (u ⊥∞ᵃ v) :=
  ⟨fun h ↦ h.absInftyOrthogonal hu hv, thm_e_eq_a (e := e)⟩

private lemma cstar_extInftyOrthogonal_of_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b = 0) : a ⊥∞ᵉ b := by
  have hab_abs : a ⊥∞ᵃ b := (cstar_absInftyOrthogonal_iff_mul_eq_zero ha hb).mpr hab
  intro c hc d hd
  have hc₁ : (2 : ℝ)⁻¹ • (a + c) ∈ Set.Icc 0 a := ⟨smul_nonneg (by positivity)
    (by rw [← neg_le_iff_add_nonneg']; exact hc.1),
    (smul_le_smul_of_nonneg_left (add_le_add_right hc.2 a) (by positivity)).trans_eq
      (by rw [← two_smul ℝ a, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])⟩
  have hc₂ : (2 : ℝ)⁻¹ • (a - c) ∈ Set.Icc 0 a := ⟨smul_nonneg (by positivity)
    (sub_nonneg.mpr hc.2),
    (smul_le_smul_of_nonneg_left (sub_le_sub_left hc.1 a) (by positivity)).trans_eq
      (by rw [sub_neg_eq_add, ← two_smul ℝ a, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])⟩
  have hd₁ : (2 : ℝ)⁻¹ • (b + d) ∈ Set.Icc 0 b := ⟨smul_nonneg (by positivity)
    (by rw [← neg_le_iff_add_nonneg']; exact hd.1),
    (smul_le_smul_of_nonneg_left (add_le_add_right hd.2 b) (by positivity)).trans_eq
      (by rw [← two_smul ℝ b, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])⟩
  have hd₂ : (2 : ℝ)⁻¹ • (b - d) ∈ Set.Icc 0 b := ⟨smul_nonneg (by positivity)
    (sub_nonneg.mpr hd.2),
    (smul_le_smul_of_nonneg_left (sub_le_sub_left hd.1 b) (by positivity)).trans_eq
      (by rw [sub_neg_eq_add, ← two_smul ℝ b, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])⟩
  have hmul : ∀ {p q : A}, p ∈ Set.Icc 0 a → q ∈ Set.Icc 0 b → p * q = 0 := fun hp hq ↦
    (cstar_absInftyOrthogonal_iff_mul_eq_zero hp.1 hq.1).mp (hab_abs.mono hp.2 hq.2)
  have hc_eq : c = (2 : ℝ)⁻¹ • (a + c) - (2 : ℝ)⁻¹ • (a - c) := by
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ c, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have hd_eq : d = (2 : ℝ)⁻¹ • (b + d) - (2 : ℝ)⁻¹ • (b - d) := by
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ d, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have hcd : c * d = 0 := by
    rw [hc_eq, hd_eq, sub_mul, mul_sub, mul_sub, hmul hc₁ hd₁, hmul hc₁ hd₂, hmul hc₂ hd₁,
      hmul hc₂ hd₂, sub_zero, sub_self]
  have hc_sa : IsSelfAdjoint c := (IsSelfAdjoint.iff_of_le hc.1).mp ha.isSelfAdjoint.neg
  have hd_sa : IsSelfAdjoint d := (IsSelfAdjoint.iff_of_le hd.1).mp hb.isSelfAdjoint.neg
  have hdc : d * c = 0 := by simpa [star_mul, hc_sa.star_eq, hd_sa.star_eq] using congrArg star hcd
  intro k
  set v : A := k • d
  have hv_sa : IsSelfAdjoint v := IsSelfAdjoint.smul (star_trivial k) hd_sa
  have hcv : c * v = 0 := by dsimp only [v]; rw [mul_smul_comm, hcd, smul_zero]
  have hvc : v * c = 0 := by dsimp only [v]; rw [smul_mul_assoc, hdc, smul_zero]
  have hc2 : 0 ≤ c * c := by simpa [hc_sa.star_eq] using star_mul_self_nonneg c
  have hv2 : 0 ≤ v * v := by simpa [hv_sa.star_eq] using star_mul_self_nonneg v
  have hpq : (c * c) * (v * v) = 0 := by
    rw [mul_assoc c c (v * v), ← mul_assoc c v v, hcv, zero_mul, mul_zero]
  have hmax : ‖c * c + v * v‖ = max ‖c * c‖ ‖v * v‖ :=
    ((cstar_absInftyOrthogonal_iff_mul_eq_zero hc2 hv2).mpr hpq).isInftyOrthogonal hc2 hv2
      |>.norm_add_eq_max
  have hmax_sq : (max ‖c‖ ‖v‖) ^ 2 = max (‖c‖ ^ 2) (‖v‖ ^ 2) := by
    rcases le_total ‖c‖ ‖v‖ with hcv_le | hcv_le
    · rw [max_eq_right hcv_le, max_eq_right (by nlinarith [norm_nonneg c] : ‖c‖ ^ 2 ≤ ‖v‖ ^ 2)]
    · rw [max_eq_left hcv_le, max_eq_left (by nlinarith [norm_nonneg v] : ‖v‖ ^ 2 ≤ ‖c‖ ^ 2)]
  have hsq : ‖c + v‖ ^ 2 = (max ‖c‖ ‖v‖) ^ 2 := by
    calc ‖c + v‖ ^ 2 = ‖star (c + v) * (c + v)‖ := by rw [CStarRing.norm_star_mul_self, sq]
      _ = ‖c * c + v * v‖ := by
          rw [star_add, hc_sa.star_eq, hv_sa.star_eq,
            show (c + v) * (c + v) = c * c + v * v from by
              rw [add_mul, mul_add, mul_add, hcv, hvc, add_zero, zero_add]]
      _ = max (‖c‖ ^ 2) (‖v‖ ^ 2) := by
          rw [hmax,
            show ‖c * c‖ = ‖c‖ ^ 2 from
              by simpa [hc_sa.star_eq, sq] using CStarRing.norm_star_mul_self (x := c),
            show ‖v * v‖ = ‖v‖ ^ 2 from
              by simpa [hv_sa.star_eq, sq] using CStarRing.norm_star_mul_self (x := v)]
      _ = (max ‖c‖ ‖v‖) ^ 2 := hmax_sq.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (le_max_iff.mpr (Or.inl (norm_nonneg c)))).mp hsq

/-- Equivalence of extensive $\infty$-orthogonality, absolute $\infty$-orthogonality, and
algebraic orthogonality `a * b = 0` for positive elements in a non-unital $\mathrm{C}^*$-algebra.
-/
theorem cor_cstar_ortho {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    List.TFAE [a ⊥∞ᵉ b, a ⊥∞ᵃ b, a * b = 0] := by
  tfae_have 1 → 2 := fun h ↦ h.absInftyOrthogonal ha hb
  tfae_have 2 ↔ 3 := cstar_absInftyOrthogonal_iff_mul_eq_zero ha hb
  tfae_have 3 → 1 := cstar_extInftyOrthogonal_of_mul_eq_zero ha hb
  tfae_finish

/-- Coincidence of extensive and absolute $\infty$-orthogonality for positive elements in a
non-unital $\mathrm{C}^*$-algebra. -/
theorem cor_cstar_ext_iff_abs {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ⊥∞ᵉ b) ↔ (a ⊥∞ᵃ b) :=
  (cor_cstar_ortho ha hb).out 1 2

/-- Equivalence of absolute $\infty$-orthogonality and `a * b = 0` for positive elements in a
non-unital $\mathrm{C}^*$-algebra. -/
theorem cor_cstar_abs_iff_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ⊥∞ᵃ b) ↔ a * b = 0 :=
  cstar_absInftyOrthogonal_iff_mul_eq_zero ha hb

/-- Equivalence of extensive $\infty$-orthogonality and `a * b = 0` for positive elements in a
non-unital $\mathrm{C}^*$-algebra. -/
theorem cor_cstar_ext_iff_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ⊥∞ᵉ b) ↔ a * b = 0 :=
  (cor_cstar_ortho ha hb).out 1 3

/-- Equivalence of extensive $\infty$-orthogonality, absolute $\infty$-orthogonality, and
algebraic orthogonality `a * b = 0` for positive elements in a unital $\mathrm{C}^*$-algebra. -/
theorem cor_unital_cstar_ortho {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    List.TFAE [a ⊥∞ᵉ b, a ⊥∞ᵃ b, a * b = 0] := by
  have h12 : (a ⊥∞ᵉ b) ↔ (a ⊥∞ᵃ b) := by
    refine ⟨fun h ↦ h.absInftyOrthogonal ha hb, fun h x hx y hy ↦ ?_⟩
    set a' : selfAdjoint A := ⟨a, ha.isSelfAdjoint⟩
    set b' : selfAdjoint A := ⟨b, hb.isSelfAdjoint⟩
    have ha'b' : a' ⊥∞ᵃ b' := fun u hu v hv ↦ h (u : A) ⟨hu.1, hu.2⟩ (v : A) ⟨hv.1, hv.2⟩
    have hext : a' ⊥∞ᵉ b' := thm_e_eq_a (e := (1 : selfAdjoint A)) ha'b'
    have hx_sa : IsSelfAdjoint x := (IsSelfAdjoint.iff_of_le hx.1).mp ha.isSelfAdjoint.neg
    have hy_sa : IsSelfAdjoint y := (IsSelfAdjoint.iff_of_le hy.1).mp hb.isSelfAdjoint.neg
    exact hext ⟨x, hx_sa⟩ ⟨hx.1, hx.2⟩ ⟨y, hy_sa⟩ ⟨hy.1, hy.2⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := cstar_absInftyOrthogonal_iff_mul_eq_zero ha hb
  tfae_finish

end Papers.arxiv_2410_07623
