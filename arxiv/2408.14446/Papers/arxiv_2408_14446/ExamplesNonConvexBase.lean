module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.ExamplesHexagonal

/-!
# Section 5.2 (Part 1): Non-Convex `3 × 2` Ansatz and Marginals (`gform`, `eq_x51`)

This module formalizes in Lean with standard axioms the first half of Section 5.2
(`6v_perm4.tex:1257-1280`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Non-convex `3 × 2` grid-array datum (`6v_perm4.tex:1259`)**: `nonConvex32Array` on
   `x = (0, 1/3, 2/3, 1)` and `y = (0, 2/3, 1)` satisfies `¬ IsConvexArray nonConvex32Array` and
   `IsNonDegenerate`.
2. **General bilinear exponential-Möbius cell ansatz (`gform`, `6v_perm4.tex:1260-1262`)**:
   Möbius-ansatz derivation, four-corner sign preservation on closed cells, single-variable
   rational antiderivatives, and closed-form double integrals on subrectangles.
3. **Explicit `3 × 2` rational-exponential density (`eq_x51`, `6v_perm4.tex:1264-1280`)**:
   6-branch formula verification, strict positivity on all five active closed cells for all `r ≠ 0`,
   1D boundary denominator identities, and exact uniform row and column marginals.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Non-Convex `3 × 2` Grid-Array Datum (`6v_perm4.tex:1259`) -/

/-- The `3 × 2` non-convex `0/1` array (`6v_perm4.tex:1259, 1266-1279`) with forbidden cell `(1, 1)`
(`1/3 < x < 2/3`, `2/3 < y < 1`) and five active cells. -/
def nonConvex32Array : Matrix (Fin 3) (Fin 2) Bool :=
  Matrix.of fun u v ↦ !(u == 1 && v == 1)

/-- Horizontal grid `x = (0, 1/3, 2/3, 1)` of Section 5.2 (`6v_perm4.tex:1259`). -/
def nonConvexXGrid : UnitGrid 3 where
  toRealGrid :=
    { pts := ![0, 1 / 3, 2 / 3, 1]
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num }
  pts_zero := rfl
  pts_last := rfl

/-- Vertical grid `y = (0, 2/3, 1)` of Section 5.2 (`6v_perm4.tex:1259`). -/
def nonConvexYGrid : UnitGrid 2 where
  toRealGrid :=
    { pts := ![0, 2 / 3, 1]
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num }
  pts_zero := rfl
  pts_last := rfl

/-- `nonConvex32Array` is not convex (`I 0 1 = true`, `I 2 1 = true`, `I 1 1 = false`). -/
theorem not_isConvexArray_nonConvex32Array : ¬ IsConvexArray nonConvex32Array := by
  intro hI
  have h11 := hI.row_mem_of_le (v := 1) (u₁ := 0) (u := 1) (u₂ := 2)
    (by decide) (by decide) rfl rfl
  exact Bool.false_ne_true h11

/-- `(nonConvexXGrid, nonConvexYGrid, nonConvex32Array)` is non-degenerate (`Definition 2.1`). -/
theorem isNonDegenerate_nonConvex32 :
    IsNonDegenerate nonConvexXGrid.toRealGrid nonConvexYGrid.toRealGrid nonConvex32Array := by
  let B : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun u v ↦
      if u = 1 then (if v = 0 then 1 / 3 else 0) else 1 / 6
  refine ⟨B, fun u v ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> simp [B]
  · fin_cases u <;> fin_cases v <;> simp [B, nonConvex32Array]
  · fin_cases u <;> simp [B, RealGrid.step_def, nonConvexXGrid] <;> norm_num
  · fin_cases v <;> simp [B, Fin.sum_univ_three, RealGrid.step_def, nonConvexYGrid] <;> norm_num

/-! ### 2. Bilinear Exponential-Möbius Cell Ansatz (`gform`, `6v_perm4.tex:1260-1262`) -/

/-- Bilinear exponential denominator `a + b e^{r y} + c e^{r x} + d e^{r (x + y)}` in `gform`
(`6v_perm4.tex:1261`). -/
def bilinearDen (r a b c d x y : ℝ) : ℝ :=
  a + b * Real.exp (r * y) + c * Real.exp (r * x) + d * Real.exp (r * (x + y))

theorem bilinearDen_def (r a b c d x y : ℝ) :
    bilinearDen r a b c d x y =
      a + b * Real.exp (r * y) + c * Real.exp (r * x) + d * Real.exp (r * (x + y)) := rfl

/-- Bilinear exponential cell density `-(a d - b c) r e^{r (x + y)} / D(x, y)²` (`gform`,
`6v_perm4.tex:1261`). -/
def bilinearGForm (r a b c d x y : ℝ) : ℝ :=
  -((a * d - b * c) * r * Real.exp (r * (x + y))) / (bilinearDen r a b c d x y) ^ 2

theorem bilinearGForm_def (r a b c d x y : ℝ) :
    bilinearGForm r a b c d x y =
      -((a * d - b * c) * r * Real.exp (r * (x + y))) / (bilinearDen r a b c d x y) ^ 2 := rfl

/-- **Möbius-ansatz derivation of `gform` (`6v_perm4.tex:1259-1262`)**: for `φ(x) = e^{r x}` and
the Möbius transform `ψ(y) = -(a + b e^{r y}) / (c + d e^{r y})`, the cell ansatz
`-(1 / r) φ'(x) ψ'(y) / (φ(x) - ψ(y))²` simplifies identically to `bilinearGForm r a b c d x y`. -/
theorem bilinearGForm_eq_moebius_ansatz {r a b c d x y : ℝ} (hr : r ≠ 0)
    (hcd : c + d * Real.exp (r * y) ≠ 0) (hden : bilinearDen r a b c d x y ≠ 0) :
    let φ := fun s ↦ Real.exp (r * s)
    let ψ := fun t ↦ -(a + b * Real.exp (r * t)) / (c + d * Real.exp (r * t))
    φ x ≠ ψ y ∧
      -(1 / r) * (deriv φ x * deriv ψ y) / (φ x - ψ y) ^ 2 =
        bilinearGForm r a b c d x y := by
  intro φ ψ
  have hdφ : HasDerivAt φ (r * Real.exp (r * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).exp
  have hdψ : HasDerivAt ψ (((a * d - b * c) * r * Real.exp (r * y)) /
      (c + d * Real.exp (r * y)) ^ 2) y := by
    have hexp : HasDerivAt (fun t ↦ Real.exp (r * t)) (r * Real.exp (r * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul r).exp
    have hnum : HasDerivAt (fun t ↦ -(a + b * Real.exp (r * t)))
        (-(b * (r * Real.exp (r * y)))) y :=
      ((hexp.const_mul b).const_add a).neg
    have hden_y : HasDerivAt (fun t ↦ c + d * Real.exp (r * t))
        (d * (r * Real.exp (r * y))) y :=
      (hexp.const_mul d).const_add c
    convert hnum.div hden_y hcd using 1
    ring
  have hexp_add : Real.exp (r * (x + y)) = Real.exp (r * x) * Real.exp (r * y) := by
    rw [mul_add, Real.exp_add]
  have hsub_mul : (φ x - ψ y) * (c + d * Real.exp (r * y)) = bilinearDen r a b c d x y := by
    dsimp only [φ, ψ, bilinearDen]
    rw [sub_mul, div_mul_cancel₀ _ hcd, hexp_add]
    ring
  have hsub : φ x - ψ y = bilinearDen r a b c d x y / (c + d * Real.exp (r * y)) :=
    eq_div_of_mul_eq hcd hsub_mul
  have hsub_ne : φ x - ψ y ≠ 0 := hsub ▸ div_ne_zero hden hcd
  refine ⟨sub_ne_zero.mp hsub_ne, ?_⟩
  rw [hdφ.deriv, hdψ.deriv, hsub]
  dsimp only [bilinearGForm]
  rw [hexp_add]
  field_simp [hr, hcd, hden]

/-- **Four-corner positivity transfer for `bilinearDen`**: since `bilinearDen` is bilinear in
`(e^{r x}, e^{r y})`, if `s * bilinearDen r a b c d x_i y_j > 0` at all four corners of
`[x₀, x₁] × [y₀, y₁]`, then `0 < s * bilinearDen r a b c d x y` everywhere on
`[x₀, x₁] × [y₀, y₁]`. -/
theorem bilinearDen_pos_of_corners {r a b c d x₀ x₁ y₀ y₁ s x y : ℝ}
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁)
    (hc00 : 0 < s * bilinearDen r a b c d x₀ y₀)
    (hc01 : 0 < s * bilinearDen r a b c d x₀ y₁)
    (hc10 : 0 < s * bilinearDen r a b c d x₁ y₀)
    (hc11 : 0 < s * bilinearDen r a b c d x₁ y₁) :
    0 < s * bilinearDen r a b c d x y := by
  have hconv_exp : ∀ {z₀ z₁ z : ℝ}, z ∈ Set.Icc z₀ z₁ →
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
        Real.exp (r * z) = (1 - α) * Real.exp (r * z₀) + α * Real.exp (r * z₁) := by
    intro z₀ z₁ z hz
    by_cases h0 : Real.exp (r * z₁) = Real.exp (r * z₀)
    · have hr_eq : r * z = r * z₀ := by
        have h1 := Real.exp_injective h0
        rcases eq_or_ne r 0 with rfl | hr_ne
        · simp
        · have hz_eq : z₁ = z₀ := mul_left_cancel₀ hr_ne h1
          have : z = z₀ := le_antisymm (hz.2.trans_eq hz_eq) hz.1
          rw [this]
      exact ⟨0, le_rfl, zero_le_one, by rw [hr_eq]; ring⟩
    · let α := (Real.exp (r * z) - Real.exp (r * z₀)) /
        (Real.exp (r * z₁) - Real.exp (r * z₀))
      have hden_ne : Real.exp (r * z₁) - Real.exp (r * z₀) ≠ 0 := sub_ne_zero.mpr h0
      refine ⟨α, ?_, ?_, by dsimp [α]; field_simp [hden_ne]; ring⟩
      · rcases le_or_gt 0 r with hr0 | hr0
        · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hz.1 hr0)))
            (sub_nonneg.mpr (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hz.1.trans hz.2) hr0)))
        · exact div_nonneg_of_nonpos
            (sub_nonpos.mpr (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left hz.1 hr0.le)))
            (sub_nonpos.mpr (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left (hz.1.trans hz.2) hr0.le)))
      · rcases le_or_gt 0 r with hr0 | hr0
        · have hpos : 0 < Real.exp (r * z₁) - Real.exp (r * z₀) :=
            sub_pos.mpr (lt_of_le_of_ne (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hz.1.trans hz.2) hr0)) (Ne.symm h0))
          exact (div_le_one hpos).mpr (sub_le_sub_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 hr0)) _)
        · have hneg : Real.exp (r * z₁) - Real.exp (r * z₀) < 0 :=
            sub_neg.mpr (lt_of_le_of_ne (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left (hz.1.trans hz.2) hr0.le)) h0)
          rw [div_le_one_of_neg hneg]
          exact sub_le_sub_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz.2 hr0.le)) _
  obtain ⟨α, hα0, hα1, hEx⟩ := hconv_exp hx
  obtain ⟨β, hβ0, hβ1, hEy⟩ := hconv_exp hy
  have hbil : s * bilinearDen r a b c d x y =
      (1 - α) * (1 - β) * (s * bilinearDen r a b c d x₀ y₀) +
      (1 - α) * β * (s * bilinearDen r a b c d x₀ y₁) +
      α * (1 - β) * (s * bilinearDen r a b c d x₁ y₀) +
      α * β * (s * bilinearDen r a b c d x₁ y₁) := by
    dsimp only [bilinearDen]
    simp only [mul_add r, Real.exp_add]
    rw [hEx, hEy]
    ring
  let m := min (min (s * bilinearDen r a b c d x₀ y₀) (s * bilinearDen r a b c d x₀ y₁))
    (min (s * bilinearDen r a b c d x₁ y₀) (s * bilinearDen r a b c d x₁ y₁))
  have hm_pos : 0 < m := lt_min (lt_min hc00 hc01) (lt_min hc10 hc11)
  have hm00 : m ≤ s * bilinearDen r a b c d x₀ y₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hm01 : m ≤ s * bilinearDen r a b c d x₀ y₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hm10 : m ≤ s * bilinearDen r a b c d x₁ y₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm11 : m ≤ s * bilinearDen r a b c d x₁ y₁ := (min_le_right _ _).trans (min_le_right _ _)
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hsum1 : (1 - α) * (1 - β) + (1 - α) * β + α * (1 - β) + α * β = 1 := by ring
  calc 0 < m := hm_pos
    _ = ((1 - α) * (1 - β) + (1 - α) * β + α * (1 - β) + α * β) * m := by rw [hsum1, one_mul]
    _ = (1 - α) * (1 - β) * m + (1 - α) * β * m + α * (1 - β) * m + α * β * m := by ring
    _ ≤ s * bilinearDen r a b c d x y := by
      rw [hbil]
      exact add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hm00 (mul_nonneg h1α h1β))
          (mul_le_mul_of_nonneg_left hm01 (mul_nonneg h1α hβ0)))
        (mul_le_mul_of_nonneg_left hm10 (mul_nonneg hα0 h1β)))
        (mul_le_mul_of_nonneg_left hm11 (mul_nonneg hα0 hβ0))

/-- Continuity of `bilinearDen` and `bilinearGForm` wherever `bilinearDen ≠ 0`. -/
theorem continuous_bilinearDen (r a b c d : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ bilinearDen r a b c d p.1 p.2) := by
  dsimp only [bilinearDen]
  exact (((continuous_const.add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd)))).add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))).add
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.add continuous_snd)))))

theorem continuousOn_bilinearGForm (r a b c d : ℝ) {S : Set (ℝ × ℝ)}
    (hne : ∀ p ∈ S, bilinearDen r a b c d p.1 p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bilinearGForm r a b c d p.1 p.2) S := by
  dsimp only [bilinearGForm]
  refine ContinuousOn.div ?_ (((continuous_bilinearDen r a b c d).pow 2).continuousOn)
    fun p hp ↦ pow_ne_zero 2 (hne p hp)
  exact (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_fst.add continuous_snd)))).neg.continuousOn

/-- Horizontal antiderivative `∂_x [(a + c e^{r x}) / D(x, y)] = bilinearGForm r a b c d x y`. -/
theorem hasDerivAt_bilinearFx {r a b c d x y : ℝ} (hden : bilinearDen r a b c d x y ≠ 0) :
    HasDerivAt (fun s ↦ (a + c * Real.exp (r * s)) / bilinearDen r a b c d s y)
      (bilinearGForm r a b c d x y) x := by
  have hexp_s : HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).exp
  have hexp_sy : HasDerivAt (fun s ↦ Real.exp (r * (s + y))) (r * Real.exp (r * (x + y))) x := by
    simpa [mul_comm] using (((hasDerivAt_id x).add_const y).const_mul r).exp
  have hnum : HasDerivAt (fun s ↦ a + c * Real.exp (r * s)) (c * (r * Real.exp (r * x))) x :=
    (hexp_s.const_mul c).const_add a
  have hD : HasDerivAt (fun s ↦ bilinearDen r a b c d s y)
      (c * (r * Real.exp (r * x)) + d * (r * Real.exp (r * (x + y)))) x := by
    dsimp only [bilinearDen]
    convert ((hasDerivAt_const x (a + b * Real.exp (r * y))).add (hexp_s.const_mul c)).add
      (hexp_sy.const_mul d) using 1
    ring
  convert hnum.div hD hden using 1
  dsimp only [bilinearGForm, bilinearDen]
  rw [mul_add r x y, Real.exp_add]
  ring

/-- Vertical antiderivative `∂_y [(a + b e^{r y}) / D(x, y)] = bilinearGForm r a b c d x y`. -/
theorem hasDerivAt_bilinearFy {r a b c d x y : ℝ} (hden : bilinearDen r a b c d x y ≠ 0) :
    HasDerivAt (fun t ↦ (a + b * Real.exp (r * t)) / bilinearDen r a b c d x t)
      (bilinearGForm r a b c d x y) y := by
  have hsym : ∀ s t, bilinearDen r a b c d s t = bilinearDen r a c b d t s := fun s t ↦ by
    dsimp only [bilinearDen]; rw [add_comm s t]; ring
  have hsym_g : bilinearGForm r a b c d x y = bilinearGForm r a c b d y x := by
    dsimp only [bilinearGForm]; rw [hsym x y, add_comm x y]; ring
  simp_rw [hsym x]
  rw [hsym_g]
  exact hasDerivAt_bilinearFx (hsym x y ▸ hden)

/-- Horizontal interval integral of `bilinearGForm` on `[x₀, x₁]`. -/
theorem integral_bilinearGForm_x {r a b c d x₀ x₁ y : ℝ} (hx : x₀ ≤ x₁)
    (hden : ∀ s ∈ Set.Icc x₀ x₁, bilinearDen r a b c d s y ≠ 0) :
    (∫ s in x₀..x₁, bilinearGForm r a b c d s y) =
      (a + c * Real.exp (r * x₁)) / bilinearDen r a b c d x₁ y -
        (a + c * Real.exp (r * x₀)) / bilinearDen r a b c d x₀ y := by
  have hcont : ContinuousOn (fun s ↦ bilinearGForm r a b c d s y) (Set.uIcc x₀ x₁) := by
    rw [Set.uIcc_of_le hx]
    exact (continuousOn_bilinearGForm r a b c d
      (S := Set.Icc x₀ x₁ ×ˢ {y}) fun p hp ↦ by
        rcases hp with ⟨hps, rfl⟩; exact hden p.1 hps).comp
      (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, rfl⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_bilinearFx (hden s (Set.uIcc_of_le hx ▸ hs)))
    (hcont.intervalIntegrable (μ := volume))

/-- Vertical interval integral of `bilinearGForm` on `[y₀, y₁]`. -/
theorem integral_bilinearGForm_y {r a b c d x y₀ y₁ : ℝ} (hy : y₀ ≤ y₁)
    (hden : ∀ t ∈ Set.Icc y₀ y₁, bilinearDen r a b c d x t ≠ 0) :
    (∫ t in y₀..y₁, bilinearGForm r a b c d x t) =
      (a + b * Real.exp (r * y₁)) / bilinearDen r a b c d x y₁ -
        (a + b * Real.exp (r * y₀)) / bilinearDen r a b c d x y₀ := by
  have hsym : ∀ t, bilinearGForm r a b c d x t = bilinearGForm r a c b d t x := fun t ↦ by
    dsimp only [bilinearGForm, bilinearDen]; rw [add_comm x t]; ring
  have hsymD : ∀ t, bilinearDen r a b c d x t = bilinearDen r a c b d t x := fun t ↦ by
    dsimp only [bilinearDen]; rw [add_comm x t]; ring
  simp_rw [hsym, hsymD]
  exact integral_bilinearGForm_x hy fun t ht ↦ hsymD t ▸ hden t ht

/-- **Closed-form double integral of `bilinearGForm` on `[x₀, x₁] × [y₀, y₁]`**:
`2 r ∫_{y₀}^{y₁} ∫_{x₀}^{x₁} bilinearGForm = log(D(x₀, y₁)²) + log(D(x₁, y₀)²) - log(D(x₀, y₀)²) -
log(D(x₁, y₁)²)`. -/
theorem two_mul_integral_rect_bilinearGForm {r a b c d x₀ x₁ y₀ y₁ : ℝ}
    (hr : r ≠ 0) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hden : ∀ s ∈ Set.Icc x₀ x₁, ∀ t ∈ Set.Icc y₀ y₁, bilinearDen r a b c d s t ≠ 0) :
    2 * r * (∫ t in y₀..y₁, ∫ s in x₀..x₁, bilinearGForm r a b c d s t) =
      Real.log (bilinearDen r a b c d x₀ y₁ ^ 2) +
        Real.log (bilinearDen r a b c d x₁ y₀ ^ 2) -
        Real.log (bilinearDen r a b c d x₀ y₀ ^ 2) -
        Real.log (bilinearDen r a b c d x₁ y₁ ^ 2) := by
  have hinner : ∀ t ∈ Set.uIcc y₀ y₁,
      (∫ s in x₀..x₁, bilinearGForm r a b c d s t) =
        (a + c * Real.exp (r * x₁)) / bilinearDen r a b c d x₁ t -
          (a + c * Real.exp (r * x₀)) / bilinearDen r a b c d x₀ t := fun t ht ↦
    integral_bilinearGForm_x hx fun s hs ↦ hden s hs t (Set.uIcc_of_le hy ▸ ht)
  rw [intervalIntegral.integral_congr hinner]
  let F : ℝ → ℝ := fun t ↦ (1 / (2 * r)) *
    (Real.log (bilinearDen r a b c d x₀ t ^ 2) - Real.log (bilinearDen r a b c d x₁ t ^ 2))
  have hdF : ∀ t ∈ Set.uIcc y₀ y₁, HasDerivAt F
      ((a + c * Real.exp (r * x₁)) / bilinearDen r a b c d x₁ t -
        (a + c * Real.exp (r * x₀)) / bilinearDen r a b c d x₀ t) t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have hd0 := hden x₀ ⟨le_rfl, hx⟩ t ht
    have hd1 := hden x₁ ⟨hx, le_rfl⟩ t ht
    have hD_t : ∀ s : ℝ, HasDerivAt (fun τ ↦ bilinearDen r a b c d s τ)
        (b * (r * Real.exp (r * t)) + d * (r * Real.exp (r * (s + t)))) t := fun s ↦ by
      have he1 : HasDerivAt (fun τ ↦ Real.exp (r * τ)) (r * Real.exp (r * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
      have he2 : HasDerivAt (fun τ ↦ Real.exp (r * (s + τ))) (r * Real.exp (r * (s + t))) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).const_add s).const_mul r).exp
      dsimp only [bilinearDen]
      exact (((he1.const_mul b).const_add a).add_const (c * Real.exp (r * s))).add
        (he2.const_mul d)
    have hlog0 : HasDerivAt (fun τ ↦ Real.log (bilinearDen r a b c d x₀ τ ^ 2))
        (2 * (b * Real.exp (r * t) + d * Real.exp (r * (x₀ + t))) * r /
          bilinearDen r a b c d x₀ t) t := by
      convert ((hD_t x₀).pow 2).log (pow_ne_zero 2 hd0) using 1
      dsimp only [Pi.pow_apply]; push_cast
      rw [div_eq_div_iff hd0 (pow_ne_zero 2 hd0)]; ring
    have hlog1 : HasDerivAt (fun τ ↦ Real.log (bilinearDen r a b c d x₁ τ ^ 2))
        (2 * (b * Real.exp (r * t) + d * Real.exp (r * (x₁ + t))) * r /
          bilinearDen r a b c d x₁ t) t := by
      convert ((hD_t x₁).pow 2).log (pow_ne_zero 2 hd1) using 1
      dsimp only [Pi.pow_apply]; push_cast
      rw [div_eq_div_iff hd1 (pow_ne_zero 2 hd1)]; ring
    have hsplit : ∀ {s : ℝ}, bilinearDen r a b c d s t ≠ 0 →
        (a + c * Real.exp (r * s)) / bilinearDen r a b c d s t =
          1 - (b * Real.exp (r * t) + d * Real.exp (r * (s + t))) /
            bilinearDen r a b c d s t := fun {s} hd ↦ by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hd]
      dsimp only [bilinearDen]; ring
    convert (hlog0.sub hlog1).const_mul (1 / (2 * r)) using 1
    rw [hsplit hd1, hsplit hd0]
    have hr2 : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr
    let X₀ := (b * Real.exp (r * t) + d * Real.exp (r * (x₀ + t))) /
      bilinearDen r a b c d x₀ t
    let X₁ := (b * Real.exp (r * t) + d * Real.exp (r * (x₁ + t))) /
      bilinearDen r a b c d x₁ t
    calc 1 - X₁ - (1 - X₀) = 1 * (X₀ - X₁) := by ring
      _ = (1 / (2 * r) * (2 * r)) * (X₀ - X₁) := by rw [one_div_mul_cancel hr2]
      _ = 1 / (2 * r) * (2 * (b * Real.exp (r * t) + d * Real.exp (r * (x₀ + t))) * r /
            bilinearDen r a b c d x₀ t -
          2 * (b * Real.exp (r * t) + d * Real.exp (r * (x₁ + t))) * r /
            bilinearDen r a b c d x₁ t) := by
          dsimp only [X₀, X₁]; ring
  have hcont_rhs : ContinuousOn
      (fun t ↦ (a + c * Real.exp (r * x₁)) / bilinearDen r a b c d x₁ t -
        (a + c * Real.exp (r * x₀)) / bilinearDen r a b c d x₀ t) (Set.uIcc y₀ y₁) := by
    rw [Set.uIcc_of_le hy]
    have hc1 : ContinuousOn (fun t ↦ bilinearDen r a b c d x₁ t) (Set.Icc y₀ y₁) :=
      ((continuous_bilinearDen r a b c d).comp (continuous_const.prodMk continuous_id)).continuousOn
    have hc0 : ContinuousOn (fun t ↦ bilinearDen r a b c d x₀ t) (Set.Icc y₀ y₁) :=
      ((continuous_bilinearDen r a b c d).comp (continuous_const.prodMk continuous_id)).continuousOn
    exact (continuousOn_const.div hc1 fun t ht ↦ hden x₁ ⟨hx, le_rfl⟩ t ht).sub
      (continuousOn_const.div hc0 fun t ht ↦ hden x₀ ⟨le_rfl, hx⟩ t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF (hcont_rhs.intervalIntegrable)]
  dsimp only [F]
  field_simp [hr]; ring

/-! ### 3. Explicit `3 × 2` Non-Convex Density (`eq_x51`, `6v_perm4.tex:1264-1280`) -/

/-- The 15 constants `(a_{uv}, b_{uv}, c_{uv}, d_{uv})` on the five active cells of `eq_x51`
(`6v_perm4.tex:1266-1279`), parameterized by `q = e^{-r / 6}`. -/
def nonConvex32Coeffs (r : ℝ) (u : Fin 3) (v : Fin 2) : ℝ × ℝ × ℝ × ℝ :=
  let q := Real.exp (-r / 6)
  match u, v with
  | 0, 0 => (1, -1, -1, -q ^ 3 + q ^ 4 + q ^ 7)
  | 0, 1 => (1, -q + q ^ 3 - q ^ 4, -1, q ^ 6)
  | 1, 0 => (1, -1, q - 1 - q ^ 2, q ^ 4 - q ^ 5 + q ^ 6)
  | 1, 1 => (1, 0, 0, 0)
  | 2, 0 => (q, -q, -q ^ 3 + q ^ 4 - 1, q ^ 7)
  | 2, 1 => (1 - q + q ^ 3, -q ^ 4, -q ^ 4, q ^ 10)

@[simp] theorem nonConvex32Coeffs_00 (r : ℝ) :
    nonConvex32Coeffs r 0 0 =
      (1, -1, -1, -Real.exp (-r / 6) ^ 3 + Real.exp (-r / 6) ^ 4 + Real.exp (-r / 6) ^ 7) := rfl
@[simp] theorem nonConvex32Coeffs_01 (r : ℝ) :
    nonConvex32Coeffs r 0 1 =
      (1, -Real.exp (-r / 6) + Real.exp (-r / 6) ^ 3 - Real.exp (-r / 6) ^ 4, -1,
        Real.exp (-r / 6) ^ 6) := rfl
@[simp] theorem nonConvex32Coeffs_10 (r : ℝ) :
    nonConvex32Coeffs r 1 0 =
      (1, -1, Real.exp (-r / 6) - 1 - Real.exp (-r / 6) ^ 2,
        Real.exp (-r / 6) ^ 4 - Real.exp (-r / 6) ^ 5 + Real.exp (-r / 6) ^ 6) := rfl
@[simp] theorem nonConvex32Coeffs_20 (r : ℝ) :
    nonConvex32Coeffs r 2 0 =
      (Real.exp (-r / 6), -Real.exp (-r / 6),
        -Real.exp (-r / 6) ^ 3 + Real.exp (-r / 6) ^ 4 - 1, Real.exp (-r / 6) ^ 7) := rfl
@[simp] theorem nonConvex32Coeffs_21 (r : ℝ) :
    nonConvex32Coeffs r 2 1 =
      (1 - Real.exp (-r / 6) + Real.exp (-r / 6) ^ 3, -Real.exp (-r / 6) ^ 4,
        -Real.exp (-r / 6) ^ 4, Real.exp (-r / 6) ^ 10) := rfl

/-- Denominator `D_{uv}(x, y)` of cell `(u, v)` in `eq_x51`. -/
def nonConvex32Den (r : ℝ) (u : Fin 3) (v : Fin 2) (x y : ℝ) : ℝ :=
  let (a, b, c, d) := nonConvex32Coeffs r u v
  bilinearDen r a b c d x y

theorem nonConvex32Den_def (r : ℝ) (u : Fin 3) (v : Fin 2) (x y : ℝ) :
    nonConvex32Den r u v x y =
      let (a, b, c, d) := nonConvex32Coeffs r u v
      bilinearDen r a b c d x y := rfl

/-- Cell density extension `g^{uv}(x, y)` on `[0, 1]²` (`eq_x51`, `6v_perm4.tex:1264-1280`). -/
def nonConvex32Cell (r : ℝ) (u : Fin 3) (v : Fin 2) (x y : ℝ) : ℝ :=
  if nonConvex32Array u v = true then
    let (a, b, c, d) := nonConvex32Coeffs r u v
    bilinearGForm r a b c d x y
  else 0

theorem nonConvex32Cell_of_true (r : ℝ) {u : Fin 3} {v : Fin 2}
    (hI : nonConvex32Array u v = true) (x y : ℝ) :
    nonConvex32Cell r u v x y =
      let (a, b, c, d) := nonConvex32Coeffs r u v
      bilinearGForm r a b c d x y := by
  dsimp only [nonConvex32Cell]; exact ite_eq_left hI

theorem nonConvex32Cell_of_false (r : ℝ) {u : Fin 3} {v : Fin 2}
    (hIf : nonConvex32Array u v = false) (x y : ℝ) :
    nonConvex32Cell r u v x y = 0 := by
  dsimp only [nonConvex32Cell]; simp [hIf]

/-- Piecewise cell density `g(x, y)` of `eq_x51` (`6v_perm4.tex:1264-1280`) supported on the five
open active cells of `(nonConvexXGrid, nonConvexYGrid, nonConvex32Array)`. -/
def nonConvex32Density (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ u : Fin 3, ∑ v : Fin 2,
    (cellIoo nonConvexXGrid nonConvexYGrid u v).indicator
      (fun q ↦ nonConvex32Cell r u v q.1 q.2) p

theorem nonConvex32Density_def (r : ℝ) (p : ℝ × ℝ) :
    nonConvex32Density r p =
      ∑ u : Fin 3, ∑ v : Fin 2,
        (cellIoo nonConvexXGrid nonConvexYGrid u v).indicator
          (fun q ↦ nonConvex32Cell r u v q.1 q.2) p := rfl

/-- On any open cell `cellIoo nonConvexXGrid nonConvexYGrid u v`, `nonConvex32Density r` agrees
with `nonConvex32Cell r u v`. -/
theorem nonConvex32Density_apply_of_mem_cellIoo (r : ℝ) (u : Fin 3) (v : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ cellIoo nonConvexXGrid nonConvexYGrid u v) :
    nonConvex32Density r p = nonConvex32Cell r u v p.1 p.2 := by
  dsimp only [nonConvex32Density]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · exact Set.indicator_of_mem hp _
  · intro v' _ hv'
    refine Set.indicator_of_notMem (fun hm ↦ ?_) _
    rcases lt_or_gt_of_ne hv' with hlt | hlt
    · linarith [hm.2.2, hp.2.1, nonConvexYGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [hp.2.2, hm.2.1, nonConvexYGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  · intro hno; exact absurd (Finset.mem_univ v) hno
  · intro u' _ hu'
    refine Finset.sum_eq_zero fun v' _ ↦ Set.indicator_of_notMem (fun hm ↦ ?_) _
    rcases lt_or_gt_of_ne hu' with hlt | hlt
    · linarith [hm.1.2, hp.1.1, nonConvexXGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [hp.1.2, hm.1.1, nonConvexXGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  · intro hno; exact absurd (Finset.mem_univ u) hno

/-- **Exact 6-branch verification of `eq_x51` (`6v_perm4.tex:1264-1280`)**: on each of the six open
cells `(u, v)`, `nonConvex32Cell r u v x y` equals the exact expression printed in `(5.12)`. -/
theorem nonConvex32Cell_eq_x51 (r x y : ℝ) :
    (nonConvex32Cell r 0 0 x y =
      (r * Real.exp (r * (x + y)) * (1 + Real.exp (-r / 2)) * (1 - Real.exp (-2 * r / 3))) /
        (1 - Real.exp (r * y) - Real.exp (r * x) +
          (-Real.exp (-r / 2) + Real.exp (-2 * r / 3) + Real.exp (-7 * r / 6)) *
            Real.exp (r * (x + y))) ^ 2) ∧
    (nonConvex32Cell r 0 1 x y =
      (r * Real.exp (r * (x + y)) * (1 - Real.exp (-r / 3)) *
          (Real.exp (-r / 6) + Real.exp (-2 * r / 3))) /
        (1 + (-Real.exp (-r / 6) + Real.exp (-r / 2) - Real.exp (-2 * r / 3)) * Real.exp (r * y) -
          Real.exp (r * x) + Real.exp (-r) * Real.exp (r * (x + y))) ^ 2) ∧
    (nonConvex32Cell r 1 0 x y =
      (r * Real.exp (r * (x + y)) * (1 - Real.exp (-r / 6) + Real.exp (-r / 3)) *
          (1 - Real.exp (-2 * r / 3))) /
        (1 - Real.exp (r * y) +
          (Real.exp (-r / 6) - 1 - Real.exp (-r / 3)) * Real.exp (r * x) +
          (Real.exp (-2 * r / 3) - Real.exp (-5 * r / 6) + Real.exp (-r)) *
            Real.exp (r * (x + y))) ^ 2) ∧
    (nonConvex32Cell r 1 1 x y = 0) ∧
    (nonConvex32Cell r 2 0 x y =
      (r * Real.exp (r * (x + y)) * (1 - Real.exp (-2 * r / 3)) *
          (Real.exp (-r / 6) + Real.exp (-2 * r / 3))) /
        (Real.exp (-r / 6) - Real.exp (-r / 6) * Real.exp (r * y) +
          (-Real.exp (-r / 2) + Real.exp (-2 * r / 3) - 1) * Real.exp (r * x) +
          Real.exp (-7 * r / 6) * Real.exp (r * (x + y))) ^ 2) ∧
    (nonConvex32Cell r 2 1 x y =
      (r * Real.exp (r * (x + y)) * Real.exp (-4 * r / 3) * (1 - Real.exp (-r / 3)) *
          (1 + Real.exp (-r / 2))) /
        ((1 - Real.exp (-r / 6) + Real.exp (-r / 2)) -
          Real.exp (-2 * r / 3) * Real.exp (r * y) -
          Real.exp (-2 * r / 3) * Real.exp (r * x) +
          Real.exp (-5 * r / 3) * Real.exp (r * (x + y))) ^ 2) := by
  let q := Real.exp (-r / 6)
  have hpow : ∀ (n : ℕ) (z : ℝ), z = (n : ℝ) * (-r / 6) → Real.exp z = q ^ n :=
    fun n z hz ↦ by rw [hz, Real.exp_nat_mul]
  have e2 : Real.exp (-r / 3) = q ^ 2 := hpow 2 _ (by push_cast; ring)
  have e3 : Real.exp (-r / 2) = q ^ 3 := hpow 3 _ (by push_cast; ring)
  have e4 : Real.exp (-2 * r / 3) = q ^ 4 := hpow 4 _ (by push_cast; ring)
  have e5 : Real.exp (-5 * r / 6) = q ^ 5 := hpow 5 _ (by push_cast; ring)
  have e6 : Real.exp (-r) = q ^ 6 := hpow 6 _ (by push_cast; ring)
  have e7 : Real.exp (-7 * r / 6) = q ^ 7 := hpow 7 _ (by push_cast; ring)
  have e8 : Real.exp (-4 * r / 3) = q ^ 8 := hpow 8 _ (by push_cast; ring)
  have e10 : Real.exp (-5 * r / 3) = q ^ 10 := hpow 10 _ (by push_cast; ring)
  have eq1 : Real.exp (-r / 6) = q := rfl
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [nonConvex32Cell_of_true r (u := 0) (v := 0) rfl]
    dsimp only [nonConvex32Coeffs, bilinearGForm, bilinearDen]
    simp only [e3, e4, e7, eq1]; congr 1 <;> ring
  · rw [nonConvex32Cell_of_true r (u := 0) (v := 1) rfl]
    dsimp only [nonConvex32Coeffs, bilinearGForm, bilinearDen]
    simp only [e2, e3, e4, e6, eq1]; congr 1 <;> ring
  · rw [nonConvex32Cell_of_true r (u := 1) (v := 0) rfl]
    dsimp only [nonConvex32Coeffs, bilinearGForm, bilinearDen]
    simp only [e2, e4, e5, e6, eq1]; congr 1 <;> ring
  · rw [nonConvex32Cell_of_true r (u := 2) (v := 0) rfl]
    dsimp only [nonConvex32Coeffs, bilinearGForm, bilinearDen]
    simp only [e3, e4, e7, eq1]; congr 1 <;> ring
  · rw [nonConvex32Cell_of_true r (u := 2) (v := 1) rfl]
    dsimp only [nonConvex32Coeffs, bilinearGForm, bilinearDen]
    simp only [e2, e3, e4, e8, e10, eq1]; congr 1 <;> ring

/-- Helper expressing positive grid exponentials `e^{r * (k / 3)}` in terms of `q = e^{-r / 6}`. -/
private lemma exp_grid_powers (r : ℝ) :
    let q := Real.exp (-r / 6)
    0 < q ∧
      Real.exp (r * 0) = 1 ∧
      Real.exp (r * (1 / 3 : ℝ)) = 1 / q ^ 2 ∧
      Real.exp (r * (2 / 3 : ℝ)) = 1 / q ^ 4 ∧
      Real.exp (r * 1) = 1 / q ^ 6 := by
  intro q
  have hq : 0 < q := Real.exp_pos _
  have hp : ∀ (n : ℕ) (a : ℝ), r * a = -((n : ℝ) * (-r / 6)) → Real.exp (r * a) = 1 / q ^ n :=
    fun n a ha ↦ by rw [ha, Real.exp_neg, Real.exp_nat_mul, one_div]
  exact ⟨hq, by simp, hp 2 _ (by push_cast; ring),
    hp 4 _ (by push_cast; ring), hp 6 _ (by push_cast; ring)⟩

/-- **Strict positivity and nonvanishing denominator on all five closed active cells
(`eq_x51`, `6v_perm4.tex:1264-1280`)**: for every `r ≠ 0`, every active cell `nonConvex32Array u v =
true`, and every `(x, y) ∈ cellIcc nonConvexXGrid nonConvexYGrid u v`,
`0 < (Real.exp (-r / 6) - 1) * nonConvex32Den r u v x y`, `nonConvex32Den r u v x y ≠ 0`, and
`0 < nonConvex32Cell r u v x y`. -/
theorem nonConvex32Den_and_cell_pos {r : ℝ} (hr : r ≠ 0) {u : Fin 3} {v : Fin 2}
    (hI : nonConvex32Array u v = true) {x y : ℝ}
    (hxy : (x, y) ∈ cellIcc nonConvexXGrid nonConvexYGrid u v) :
    0 < (Real.exp (-r / 6) - 1) * nonConvex32Den r u v x y ∧
      nonConvex32Den r u v x y ≠ 0 ∧
      0 < nonConvex32Cell r u v x y := by
  let q := Real.exp (-r / 6)
  obtain ⟨hq_pos, he0, he13, he23, he1⟩ := exp_grid_powers r
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hqm1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr
    (exp_ne_one_of_ne_zero (fun h0 ↦ hr (by linarith)))
  have hqm1_sq : 0 < (q - 1) ^ 2 := sq_pos_of_ne_zero hqm1_ne
  have hden_pos : 0 < (q - 1) * nonConvex32Den r u v x y := by
    have hx_mem : x ∈ Set.Icc (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ) := hxy.1
    have hy_mem : y ∈ Set.Icc (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ) := hxy.2
    have hpt_x0 : nonConvexXGrid 0 = 0 := rfl
    have hpt_x1 : nonConvexXGrid 1 = 1 / 3 := rfl
    have hpt_x2 : nonConvexXGrid 2 = 2 / 3 := rfl
    have hpt_x3 : nonConvexXGrid 3 = 1 := rfl
    have hpt_y0 : nonConvexYGrid 0 = 0 := rfl
    have hpt_y1 : nonConvexYGrid 1 = 2 / 3 := rfl
    have hpt_y2 : nonConvexYGrid 2 = 1 := rfl
    have hexp_sum : ∀ s t : ℝ, Real.exp (r * (s + t)) = Real.exp (r * s) * Real.exp (r * t) :=
      fun s t ↦ by rw [mul_add, Real.exp_add]
    fin_cases u <;> fin_cases v
    · change x ∈ Set.Icc (nonConvexXGrid 0) (nonConvexXGrid 1) at hx_mem
      change y ∈ Set.Icc (nonConvexYGrid 0) (nonConvexYGrid 1) at hy_mem
      rw [hpt_x0, hpt_x1] at hx_mem; rw [hpt_y0, hpt_y1] at hy_mem
      refine bilinearDen_pos_of_corners hx_mem hy_mem ?_ ?_ ?_ ?_ <;>
        (dsimp only [bilinearDen, nonConvex32Coeffs];
         simp only [hexp_sum, he0, he13, he23])
      · rw [show (q - 1) * (1 + -1 * 1 + -1 * 1 + (-q ^ 3 + q ^ 4 + q ^ 7) * (1 * 1)) =
          (q - 1) ^ 2 * (1 + q + q ^ 2 + 2 * q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6) by ring]; positivity
      · rw [show (q - 1) * (1 + -1 * (1 / q ^ 4) + -1 * 1 +
            (-q ^ 3 + q ^ 4 + q ^ 7) * (1 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + q + q ^ 2 + 2 * q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6) / q ^ 4 by
            field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (1 + -1 * 1 + -1 * (1 / q ^ 2) +
            (-q ^ 3 + q ^ 4 + q ^ 7) * (1 / q ^ 2 * 1)) =
          (q - 1) ^ 2 * (1 + q + q ^ 2 + 2 * q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6) / q ^ 2 by
            field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (1 + -1 * (1 / q ^ 4) + -1 * (1 / q ^ 2) +
            (-q ^ 3 + q ^ 4 + q ^ 7) * (1 / q ^ 2 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + 2 * q + 2 * q ^ 2 + 2 * q ^ 3 + q ^ 4) / q ^ 4 by
            field_simp [hq_ne]; ring]; positivity
    · change x ∈ Set.Icc (nonConvexXGrid 0) (nonConvexXGrid 1) at hx_mem
      change y ∈ Set.Icc (nonConvexYGrid 1) (nonConvexYGrid 2) at hy_mem
      rw [hpt_x0, hpt_x1] at hx_mem; rw [hpt_y1, hpt_y2] at hy_mem
      refine bilinearDen_pos_of_corners hx_mem hy_mem ?_ ?_ ?_ ?_ <;>
        (dsimp only [bilinearDen, nonConvex32Coeffs];
         simp only [hexp_sum, he0, he13, he23, he1])
      · rw [show (q - 1) * (1 + (-q + q ^ 3 - q ^ 4) * (1 / q ^ 4) + -1 * 1 +
            q ^ 6 * (1 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + q + q ^ 3 + q ^ 4) / q ^ 3 by field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (1 + (-q + q ^ 3 - q ^ 4) * (1 / q ^ 6) + -1 * 1 +
            q ^ 6 * (1 * (1 / q ^ 6))) =
          (q - 1) ^ 2 * (1 + q + q ^ 3 + q ^ 4) / q ^ 5 by field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (1 + (-q + q ^ 3 - q ^ 4) * (1 / q ^ 4) + -1 * (1 / q ^ 2) +
            q ^ 6 * (1 / q ^ 2 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + 2 * q + q ^ 2) / q ^ 3 by field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (1 + (-q + q ^ 3 - q ^ 4) * (1 / q ^ 6) + -1 * (1 / q ^ 2) +
            q ^ 6 * (1 / q ^ 2 * (1 / q ^ 6))) =
          (q - 1) ^ 2 * (1 + q + q ^ 3 + q ^ 4) / q ^ 5 by field_simp [hq_ne]; ring]; positivity
    · change x ∈ Set.Icc (nonConvexXGrid 1) (nonConvexXGrid 2) at hx_mem
      change y ∈ Set.Icc (nonConvexYGrid 0) (nonConvexYGrid 1) at hy_mem
      rw [hpt_x1, hpt_x2] at hx_mem; rw [hpt_y0, hpt_y1] at hy_mem
      refine bilinearDen_pos_of_corners hx_mem hy_mem ?_ ?_ ?_ ?_ <;>
        (dsimp only [bilinearDen, nonConvex32Coeffs];
         simp only [hexp_sum, he0, he13, he23])
      · rw [show (q - 1) * (1 + -1 * 1 + (q - 1 - q ^ 2) * (1 / q ^ 2) +
            (q ^ 4 - q ^ 5 + q ^ 6) * (1 / q ^ 2 * 1)) =
          (q - 1) ^ 2 * (1 + q ^ 2 + q ^ 3 + q ^ 5) / q ^ 2 by field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (1 + -1 * (1 / q ^ 4) + (q - 1 - q ^ 2) * (1 / q ^ 2) +
            (q ^ 4 - q ^ 5 + q ^ 6) * (1 / q ^ 2 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + q + q ^ 2 + q ^ 3) / q ^ 4 by field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (1 + -1 * 1 + (q - 1 - q ^ 2) * (1 / q ^ 4) +
            (q ^ 4 - q ^ 5 + q ^ 6) * (1 / q ^ 4 * 1)) =
          (q - 1) ^ 2 * (1 + q ^ 2 + q ^ 3 + q ^ 5) / q ^ 4 by field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (1 + -1 * (1 / q ^ 4) + (q - 1 - q ^ 2) * (1 / q ^ 4) +
            (q ^ 4 - q ^ 5 + q ^ 6) * (1 / q ^ 4 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + q + q ^ 2 + q ^ 3) / q ^ 4 by field_simp [hq_ne]; ring]; positivity
    · exact absurd hI Bool.false_ne_true
    · change x ∈ Set.Icc (nonConvexXGrid 2) (nonConvexXGrid 3) at hx_mem
      change y ∈ Set.Icc (nonConvexYGrid 0) (nonConvexYGrid 1) at hy_mem
      rw [hpt_x2, hpt_x3] at hx_mem; rw [hpt_y0, hpt_y1] at hy_mem
      refine bilinearDen_pos_of_corners hx_mem hy_mem ?_ ?_ ?_ ?_ <;>
        (dsimp only [bilinearDen, nonConvex32Coeffs];
         simp only [hexp_sum, he0, he23, he1])
      · rw [show (q - 1) * (q + -q * 1 + (-q ^ 3 + q ^ 4 - 1) * (1 / q ^ 4) +
            q ^ 7 * (1 / q ^ 4 * 1)) =
          (q - 1) ^ 2 * (1 + q + q ^ 2 + 2 * q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6) / q ^ 4 by
            field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (q + -q * (1 / q ^ 4) + (-q ^ 3 + q ^ 4 - 1) * (1 / q ^ 4) +
            q ^ 7 * (1 / q ^ 4 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + 2 * q + 2 * q ^ 2 + 2 * q ^ 3 + q ^ 4) / q ^ 4 by
            field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (q + -q * 1 + (-q ^ 3 + q ^ 4 - 1) * (1 / q ^ 6) +
            q ^ 7 * (1 / q ^ 6 * 1)) =
          (q - 1) ^ 2 * (1 + q + q ^ 2 + 2 * q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6) / q ^ 6 by
            field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * (q + -q * (1 / q ^ 4) + (-q ^ 3 + q ^ 4 - 1) * (1 / q ^ 6) +
            q ^ 7 * (1 / q ^ 6 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + q + q ^ 2 + 2 * q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6) / q ^ 6 by
            field_simp [hq_ne]; ring]; positivity
    · change x ∈ Set.Icc (nonConvexXGrid 2) (nonConvexXGrid 3) at hx_mem
      change y ∈ Set.Icc (nonConvexYGrid 1) (nonConvexYGrid 2) at hy_mem
      rw [hpt_x2, hpt_x3] at hx_mem; rw [hpt_y1, hpt_y2] at hy_mem
      refine bilinearDen_pos_of_corners hx_mem hy_mem ?_ ?_ ?_ ?_ <;>
        (dsimp only [bilinearDen, nonConvex32Coeffs];
         simp only [hexp_sum, he23, he1])
      · rw [show (q - 1) * ((1 - q + q ^ 3) + -q ^ 4 * (1 / q ^ 4) + -q ^ 4 * (1 / q ^ 4) +
            q ^ 10 * (1 / q ^ 4 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + 2 * q + q ^ 2) by field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * ((1 - q + q ^ 3) + -q ^ 4 * (1 / q ^ 6) + -q ^ 4 * (1 / q ^ 4) +
            q ^ 10 * (1 / q ^ 4 * (1 / q ^ 6))) =
          (q - 1) ^ 2 * (1 + q + q ^ 3 + q ^ 4) / q ^ 2 by field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * ((1 - q + q ^ 3) + -q ^ 4 * (1 / q ^ 4) + -q ^ 4 * (1 / q ^ 6) +
            q ^ 10 * (1 / q ^ 6 * (1 / q ^ 4))) =
          (q - 1) ^ 2 * (1 + q + q ^ 3 + q ^ 4) / q ^ 2 by field_simp [hq_ne]; ring]; positivity
      · rw [show (q - 1) * ((1 - q + q ^ 3) + -q ^ 4 * (1 / q ^ 6) + -q ^ 4 * (1 / q ^ 6) +
            q ^ 10 * (1 / q ^ 6 * (1 / q ^ 6))) =
          (q - 1) ^ 2 * (1 + q + q ^ 3 + q ^ 4) / q ^ 2 by field_simp [hq_ne]; ring]; positivity
  have hden_ne : nonConvex32Den r u v x y ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hden_pos; exact lt_irrefl 0 hden_pos
  refine ⟨hden_pos, hden_ne, ?_⟩
  have hr_one_sub_q : ∀ n : ℕ, 0 < n → 0 < r * (1 - q ^ n) := by
    intro n hn
    rcases hr.lt_or_gt with hr_neg | hr_pos
    · have hq1 : 1 < q := Real.one_lt_exp_iff.mpr (by linarith)
      have hqn : 1 < q ^ n := one_lt_pow₀ hq1 hn.ne'
      exact mul_pos_of_neg_of_neg hr_neg (sub_neg.mpr hqn)
    · have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hqn : q ^ n < 1 := pow_lt_one₀ hq_pos.le hq1 hn.ne'
      exact mul_pos hr_pos (sub_pos.mpr hqn)
  have h1mq2 : 0 < r * (1 - q ^ 2) := hr_one_sub_q 2 (by omega)
  have h1mq4 : 0 < r * (1 - q ^ 4) := hr_one_sub_q 4 (by omega)
  have hcycl : 0 < 1 - q + q ^ 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  dsimp only [nonConvex32Cell]
  rw [ite_eq_left hI]
  change 0 < -((_ * _ - _ * _) * r * Real.exp (r * (x + y))) / (nonConvex32Den r u v x y) ^ 2
  refine div_pos ?_ (sq_pos_of_ne_zero hden_ne)
  fin_cases u <;> fin_cases v
  · dsimp only [nonConvex32Coeffs]; change 0 < -((1 * (-q ^ 3 + q ^ 4 + q ^ 7) - -1 * -1) * r * _)
    rw [show -(((1 : ℝ) * (-q ^ 3 + q ^ 4 + q ^ 7) - -1 * -1) * r * Real.exp (r * (x + y))) =
      (r * (1 - q ^ 4)) * (1 + q ^ 3) * Real.exp (r * (x + y)) by ring]; positivity
  · dsimp only [nonConvex32Coeffs]; change 0 < -((1 * q ^ 6 - (-q + q ^ 3 - q ^ 4) * -1) * r * _)
    rw [show -(((1 : ℝ) * q ^ 6 - (-q + q ^ 3 - q ^ 4) * -1) * r * Real.exp (r * (x + y))) =
      (r * (1 - q ^ 2)) * (q + q ^ 4) * Real.exp (r * (x + y)) by ring]; positivity
  · dsimp only [nonConvex32Coeffs]
    change 0 < -((1 * (q ^ 4 - q ^ 5 + q ^ 6) - -1 * (q - 1 - q ^ 2)) * r * _)
    rw [show -(((1 : ℝ) * (q ^ 4 - q ^ 5 + q ^ 6) - -1 * (q - 1 - q ^ 2)) *
        r * Real.exp (r * (x + y))) =
      (r * (1 - q ^ 4)) * (1 - q + q ^ 2) * Real.exp (r * (x + y)) by ring]; positivity
  · exact absurd hI Bool.false_ne_true
  · dsimp only [nonConvex32Coeffs]; change 0 < -((q * q ^ 7 - -q * (-q ^ 3 + q ^ 4 - 1)) * r * _)
    rw [show -((q * q ^ 7 - -q * (-q ^ 3 + q ^ 4 - 1)) * r * Real.exp (r * (x + y))) =
      (r * (1 - q ^ 4)) * (q + q ^ 4) * Real.exp (r * (x + y)) by ring]; positivity
  · dsimp only [nonConvex32Coeffs]
    change 0 < -(((1 - q + q ^ 3) * q ^ 10 - -q ^ 4 * -q ^ 4) * r * _)
    rw [show -(((1 - q + q ^ 3) * q ^ 10 - -q ^ 4 * -q ^ 4) * r * Real.exp (r * (x + y))) =
      (r * (1 - q ^ 2)) * q ^ 8 * (1 + q ^ 3) * Real.exp (r * (x + y)) by ring]; positivity

/-- The five exact 1D boundary identities relating `nonConvex32Den` across adjacent grid edges and
across the forbidden hole `(1, 1)` (`q = e^{-r / 6}`). -/
theorem nonConvex32Den_boundary_ratios (r x y : ℝ) :
    let q := Real.exp (-r / 6)
    nonConvex32Den r 0 0 (1 / 3) y = (1 + q) * nonConvex32Den r 1 0 (1 / 3) y ∧
      nonConvex32Den r 2 0 (2 / 3) y = (1 + q) * nonConvex32Den r 1 0 (2 / 3) y ∧
      (1 + q ^ 2) * nonConvex32Den r 0 1 x (2 / 3) = q * nonConvex32Den r 0 0 x (2 / 3) ∧
      (1 + q ^ 2) * nonConvex32Den r 2 1 x (2 / 3) = q ^ 4 * nonConvex32Den r 2 0 x (2 / 3) ∧
      nonConvex32Den r 2 1 (2 / 3) y = q ^ 3 * nonConvex32Den r 0 1 (1 / 3) y := by
  intro q
  obtain ⟨hq_pos, _, he13, he23, _⟩ := exp_grid_powers r
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hexp_sum : ∀ s t : ℝ, Real.exp (r * (s + t)) = Real.exp (r * s) * Real.exp (r * t) :=
    fun s t ↦ by rw [mul_add, Real.exp_add]
  have hq_ne' : Real.exp (-r / 6) ≠ 0 := hq_ne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [q, nonConvex32Den, nonConvex32Coeffs, bilinearDen];
     simp only [hexp_sum, he13, he23];
     generalize Real.exp (-r / 6) = qv at hq_ne' ⊢;
     field_simp [hq_ne']; ring)

/-- **Uniform row and column marginals of `nonConvex32Density` (`6v_perm4.tex:1263`)**: for every
`r ≠ 0`, `∫₀¹ g(s, t) ds = 1` for all `t ∈ (0, 2/3) ∪ (2/3, 1)` and `∫₀¹ g(s, t) dt = 1` for all
`s ∈ (0, 1/3) ∪ (1/3, 2/3) ∪ (2/3, 1)`. -/
theorem nonConvex32Density_uniform_marginals {r : ℝ} (hr : r ≠ 0) :
    (∀ t : ℝ, (t ∈ Set.Ioo (0 : ℝ) (2 / 3) ∨ t ∈ Set.Ioo (2 / 3 : ℝ) 1) →
      (∫ s in (0 : ℝ)..1, nonConvex32Density r (s, t)) = 1) ∧
    (∀ s : ℝ, (s ∈ Set.Ioo (0 : ℝ) (1 / 3) ∨ s ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) ∨
        s ∈ Set.Ioo (2 / 3 : ℝ) 1) →
      (∫ t in (0 : ℝ)..1, nonConvex32Density r (s, t)) = 1) := by
  let q := Real.exp (-r / 6)
  obtain ⟨hq_pos, _, he13, he23, he1⟩ := exp_grid_powers r
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have h13_mul : q ^ 2 * Real.exp (r * (1 / 3)) = 1 := by
    rw [he13]; exact mul_one_div_cancel (pow_ne_zero 2 hq_ne)
  have h23_mul : q ^ 4 * Real.exp (r * (2 / 3)) = 1 := by
    rw [he23]; exact mul_one_div_cancel (pow_ne_zero 4 hq_ne)
  have h1_mul : q ^ 6 * Real.exp (r * 1) = 1 := by
    rw [he1]; exact mul_one_div_cancel (pow_ne_zero 6 hq_ne)
  have hexp_sum : ∀ s t : ℝ, Real.exp (r * (s + t)) = Real.exp (r * s) * Real.exp (r * t) :=
    fun s t ↦ by rw [mul_add, Real.exp_add]
  -- Interval integral on a single `x`-cell `(a₀, a₁)` at interior `t`.
  have hint_x_cell : ∀ (u : Fin 3) (v : Fin 2) {t : ℝ},
      t ∈ Set.Ioo (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ) →
      IntervalIntegrable (fun s ↦ nonConvex32Density r (s, t)) volume
        (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ) ∧
      (∫ s in nonConvexXGrid u.castSucc..nonConvexXGrid u.succ, nonConvex32Density r (s, t)) =
        ∫ s in nonConvexXGrid u.castSucc..nonConvexXGrid u.succ, nonConvex32Cell r u v s t := by
    intro u v t ht
    have hlt := nonConvexXGrid.strictMono u.castSucc_lt_succ
    have hcont : ContinuousOn (fun s ↦ nonConvex32Cell r u v s t)
        (Set.Icc (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ)) := by
      dsimp only [nonConvex32Cell]
      by_cases hI : nonConvex32Array u v = true
      · simp only [hI, ↓reduceIte]
        exact ((continuousOn_bilinearGForm r _ _ _ _
          (S := cellIcc nonConvexXGrid nonConvexYGrid u v)
          fun p hp ↦ (nonConvex32Den_and_cell_pos hr hI hp).2.1).comp
          (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, ⟨ht.1.le, ht.2.le⟩⟩)
      · simp only [hI, Bool.false_eq_true, ↓reduceIte]; exact continuousOn_const
    have hae : (fun s ↦ nonConvex32Density r (s, t)) =ᵐ[volume.restrict
        (Set.uIoc (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ))]
        fun s ↦ nonConvex32Cell r u v s t := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hlt.le]
      have hnull : ({nonConvexXGrid u.succ} : Set ℝ)ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr Real.volume_singleton
      filter_upwards [hnull] with s hs_ne hs_mem
      have hs_oo : s ∈ Set.Ioo (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ) :=
        ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
      exact nonConvex32Density_apply_of_mem_cellIoo r u v ⟨hs_oo, ht⟩
    have hii_cell : IntervalIntegrable (fun s ↦ nonConvex32Cell r u v s t) volume
        (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ) :=
      (Set.uIcc_of_le hlt.le ▸ hcont).intervalIntegrable
    exact ⟨hii_cell.congr_ae hae.symm, intervalIntegral.integral_congr_ae_restrict hae⟩
  have hint_y_cell : ∀ (u : Fin 3) (v : Fin 2) {s : ℝ},
      s ∈ Set.Ioo (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ) →
      IntervalIntegrable (fun t ↦ nonConvex32Density r (s, t)) volume
        (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ) ∧
      (∫ t in nonConvexYGrid v.castSucc..nonConvexYGrid v.succ, nonConvex32Density r (s, t)) =
        ∫ t in nonConvexYGrid v.castSucc..nonConvexYGrid v.succ, nonConvex32Cell r u v s t := by
    intro u v s hs
    have hlt := nonConvexYGrid.strictMono v.castSucc_lt_succ
    have hcont : ContinuousOn (fun t ↦ nonConvex32Cell r u v s t)
        (Set.Icc (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ)) := by
      dsimp only [nonConvex32Cell]
      by_cases hI : nonConvex32Array u v = true
      · simp only [hI, ↓reduceIte]
        exact ((continuousOn_bilinearGForm r _ _ _ _
          (S := cellIcc nonConvexXGrid nonConvexYGrid u v)
          fun p hp ↦ (nonConvex32Den_and_cell_pos hr hI hp).2.1).comp
          (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)
      · simp only [hI, Bool.false_eq_true, ↓reduceIte]; exact continuousOn_const
    have hae : (fun t ↦ nonConvex32Density r (s, t)) =ᵐ[volume.restrict
        (Set.uIoc (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ))]
        fun t ↦ nonConvex32Cell r u v s t := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hlt.le]
      have hnull : ({nonConvexYGrid v.succ} : Set ℝ)ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr Real.volume_singleton
      filter_upwards [hnull] with t ht_ne ht_mem
      have ht_oo : t ∈ Set.Ioo (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ) :=
        ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
      exact nonConvex32Density_apply_of_mem_cellIoo r u v ⟨hs, ht_oo⟩
    have hii_cell : IntervalIntegrable (fun t ↦ nonConvex32Cell r u v s t) volume
        (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ) :=
      (Set.uIcc_of_le hlt.le ▸ hcont).intervalIntegrable
    exact ⟨hii_cell.congr_ae hae.symm, intervalIntegral.integral_congr_ae_restrict hae⟩
  refine ⟨fun t ht_or ↦ ?_, fun s hs_or ↦ ?_⟩
  · rcases ht_or with ht | ht
    · have ht' : t ∈ Set.Ioo (nonConvexYGrid (0 : Fin 2).castSucc)
          (nonConvexYGrid (0 : Fin 2).succ) := ht
      obtain ⟨ii0, eq0⟩ := hint_x_cell 0 0 ht'
      obtain ⟨ii1, eq1⟩ := hint_x_cell 1 0 ht'
      obtain ⟨ii2, eq2⟩ := hint_x_cell 2 0 ht'
      change IntervalIntegrable _ _ 0 (1 / 3) at ii0
      change IntervalIntegrable _ _ (1 / 3) (2 / 3) at ii1
      change IntervalIntegrable _ _ (2 / 3) 1 at ii2
      change (∫ s in (0 : ℝ)..(1 / 3), nonConvex32Density r (s, t)) =
        ∫ s in (0 : ℝ)..(1 / 3), nonConvex32Cell r 0 0 s t at eq0
      change (∫ s in (1 / 3 : ℝ)..(2 / 3), nonConvex32Density r (s, t)) =
        ∫ s in (1 / 3 : ℝ)..(2 / 3), nonConvex32Cell r 1 0 s t at eq1
      change (∫ s in (2 / 3 : ℝ)..1, nonConvex32Density r (s, t)) =
        ∫ s in (2 / 3 : ℝ)..1, nonConvex32Cell r 2 0 s t at eq2
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii0.trans ii1) ii2,
        ← intervalIntegral.integral_add_adjacent_intervals ii0 ii1, eq0, eq1, eq2]
      have hd00 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 3), nonConvex32Den r 0 0 s t ≠ 0 :=
        fun s hs ↦ (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl
          ⟨hs, ⟨ht.1.le, ht.2.le⟩⟩).2.1
      have hd10 : ∀ s ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), nonConvex32Den r 1 0 s t ≠ 0 :=
        fun s hs ↦ (nonConvex32Den_and_cell_pos hr (u := 1) (v := 0) rfl
          ⟨hs, ⟨ht.1.le, ht.2.le⟩⟩).2.1
      have hd20 : ∀ s ∈ Set.Icc (2 / 3 : ℝ) 1, nonConvex32Den r 2 0 s t ≠ 0 :=
        fun s hs ↦ (nonConvex32Den_and_cell_pos hr (u := 2) (v := 0) rfl
          ⟨hs, ⟨ht.1.le, ht.2.le⟩⟩).2.1
      simp_rw [nonConvex32Cell_of_true r (u := 0) (v := 0) rfl,
        nonConvex32Cell_of_true r (u := 1) (v := 0) rfl,
        nonConvex32Cell_of_true r (u := 2) (v := 0) rfl]
      dsimp only [nonConvex32Coeffs]
      rw [
        integral_bilinearGForm_x (by norm_num) hd00,
        integral_bilinearGForm_x (by norm_num) hd10,
        integral_bilinearGForm_x (by norm_num) hd20]
      have d10_1 := hd10 (1 / 3) ⟨le_rfl, by norm_num⟩
      have d10_2 := hd10 (2 / 3) ⟨by norm_num, le_rfl⟩
      have d20_3 := hd20 1 ⟨by norm_num, le_rfl⟩
      have v0 : (1 + -1 * Real.exp (r * 0)) / nonConvex32Den r 0 0 0 t = 0 := by simp
      have v1 : (1 + -1 * Real.exp (r * (1 / 3))) / nonConvex32Den r 0 0 (1 / 3) t =
          (1 + (q - 1 - q ^ 2) * Real.exp (r * (1 / 3))) / nonConvex32Den r 1 0 (1 / 3) t := by
        rw [(nonConvex32Den_boundary_ratios r (1 / 3) t).1,
          div_eq_div_iff (mul_ne_zero (by positivity) d10_1) d10_1]
        linear_combination nonConvex32Den r 1 0 (1 / 3) t * q * h13_mul
      have v2 : (1 + (q - 1 - q ^ 2) * Real.exp (r * (2 / 3))) / nonConvex32Den r 1 0 (2 / 3) t =
          (q + (-q ^ 3 + q ^ 4 - 1) * Real.exp (r * (2 / 3))) / nonConvex32Den r 2 0 (2 / 3) t := by
        rw [(nonConvex32Den_boundary_ratios r (2 / 3) t).2.1,
          div_eq_div_iff d10_2 (mul_ne_zero (by positivity) d10_2)]
        linear_combination -nonConvex32Den r 1 0 (2 / 3) t * h23_mul
      have v3 : (q + (-q ^ 3 + q ^ 4 - 1) * Real.exp (r * 1)) / nonConvex32Den r 2 0 1 t = 1 := by
        rw [div_eq_one_iff_eq d20_3]
        dsimp only [nonConvex32Den, nonConvex32Coeffs, bilinearDen]
        rw [hexp_sum 1 t]
        linear_combination -q * Real.exp (r * t) * h1_mul
      change (1 + -1 * Real.exp (r * (1 / 3))) / nonConvex32Den r 0 0 (1 / 3) t -
          (1 + -1 * Real.exp (r * 0)) / nonConvex32Den r 0 0 0 t +
        ((1 + (q - 1 - q ^ 2) * Real.exp (r * (2 / 3))) / nonConvex32Den r 1 0 (2 / 3) t -
          (1 + (q - 1 - q ^ 2) * Real.exp (r * (1 / 3))) / nonConvex32Den r 1 0 (1 / 3) t) +
        ((q + (-q ^ 3 + q ^ 4 - 1) * Real.exp (r * 1)) / nonConvex32Den r 2 0 1 t -
          (q + (-q ^ 3 + q ^ 4 - 1) * Real.exp (r * (2 / 3))) / nonConvex32Den r 2 0 (2 / 3) t) = 1
      linarith [v0, v1, v2, v3]
    · have ht' : t ∈ Set.Ioo (nonConvexYGrid (1 : Fin 2).castSucc)
          (nonConvexYGrid (1 : Fin 2).succ) := ht
      obtain ⟨ii0, eq0⟩ := hint_x_cell 0 1 ht'
      obtain ⟨ii1, eq1⟩ := hint_x_cell 1 1 ht'
      obtain ⟨ii2, eq2⟩ := hint_x_cell 2 1 ht'
      change IntervalIntegrable _ _ 0 (1 / 3) at ii0
      change IntervalIntegrable _ _ (1 / 3) (2 / 3) at ii1
      change IntervalIntegrable _ _ (2 / 3) 1 at ii2
      change (∫ s in (0 : ℝ)..(1 / 3), nonConvex32Density r (s, t)) =
        ∫ s in (0 : ℝ)..(1 / 3), nonConvex32Cell r 0 1 s t at eq0
      change (∫ s in (1 / 3 : ℝ)..(2 / 3), nonConvex32Density r (s, t)) =
        ∫ s in (1 / 3 : ℝ)..(2 / 3), nonConvex32Cell r 1 1 s t at eq1
      change (∫ s in (2 / 3 : ℝ)..1, nonConvex32Density r (s, t)) =
        ∫ s in (2 / 3 : ℝ)..1, nonConvex32Cell r 2 1 s t at eq2
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii0.trans ii1) ii2,
        ← intervalIntegral.integral_add_adjacent_intervals ii0 ii1, eq0, eq1, eq2]
      have hd01 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 3), nonConvex32Den r 0 1 s t ≠ 0 :=
        fun s hs ↦ (nonConvex32Den_and_cell_pos hr (u := 0) (v := 1) rfl
          ⟨hs, ⟨ht.1.le, ht.2.le⟩⟩).2.1
      have hd21 : ∀ s ∈ Set.Icc (2 / 3 : ℝ) 1, nonConvex32Den r 2 1 s t ≠ 0 :=
        fun s hs ↦ (nonConvex32Den_and_cell_pos hr (u := 2) (v := 1) rfl
          ⟨hs, ⟨ht.1.le, ht.2.le⟩⟩).2.1
      have hi11 : nonConvex32Cell r 1 1 = fun _ _ ↦ 0 := rfl
      rw [hi11, intervalIntegral.integral_zero, add_zero]
      simp_rw [nonConvex32Cell_of_true r (u := 0) (v := 1) rfl,
        nonConvex32Cell_of_true r (u := 2) (v := 1) rfl]
      dsimp only [nonConvex32Coeffs]
      rw [
        integral_bilinearGForm_x (by norm_num) hd01,
        integral_bilinearGForm_x (by norm_num) hd21]
      have d01_1 := hd01 (1 / 3) ⟨by norm_num, le_rfl⟩
      have d21_3 := hd21 1 ⟨by norm_num, le_rfl⟩
      have v0 : (1 + -1 * Real.exp (r * 0)) / nonConvex32Den r 0 1 0 t = 0 := by simp
      have v_jump : (1 + -1 * Real.exp (r * (1 / 3))) / nonConvex32Den r 0 1 (1 / 3) t =
          ((1 - q + q ^ 3) + -q ^ 4 * Real.exp (r * (2 / 3))) /
            nonConvex32Den r 2 1 (2 / 3) t := by
        rw [(nonConvex32Den_boundary_ratios r 0 t).2.2.2.2,
          div_eq_div_iff d01_1 (mul_ne_zero (pow_ne_zero 3 hq_ne) d01_1)]
        linear_combination nonConvex32Den r 0 1 (1 / 3) t * (-q * h13_mul + h23_mul)
      have v3 : ((1 - q + q ^ 3) + -q ^ 4 * Real.exp (r * 1)) / nonConvex32Den r 2 1 1 t = 1 := by
        rw [div_eq_one_iff_eq d21_3]
        dsimp only [nonConvex32Den, nonConvex32Coeffs, bilinearDen]
        rw [hexp_sum 1 t]
        linear_combination -q ^ 4 * Real.exp (r * t) * h1_mul
      change (1 + -1 * Real.exp (r * (1 / 3))) / nonConvex32Den r 0 1 (1 / 3) t -
          (1 + -1 * Real.exp (r * 0)) / nonConvex32Den r 0 1 0 t +
        (((1 - q + q ^ 3) + -q ^ 4 * Real.exp (r * 1)) / nonConvex32Den r 2 1 1 t -
          ((1 - q + q ^ 3) + -q ^ 4 * Real.exp (r * (2 / 3))) /
            nonConvex32Den r 2 1 (2 / 3) t) = 1
      linarith [v0, v_jump, v3]
  · rcases hs_or with hs | hs | hs
    · have hs' : s ∈ Set.Ioo (nonConvexXGrid (0 : Fin 3).castSucc)
          (nonConvexXGrid (0 : Fin 3).succ) := hs
      obtain ⟨ii0, eq0⟩ := hint_y_cell 0 0 hs'
      obtain ⟨ii1, eq1⟩ := hint_y_cell 0 1 hs'
      change IntervalIntegrable _ _ 0 (2 / 3) at ii0
      change IntervalIntegrable _ _ (2 / 3) 1 at ii1
      change (∫ t in (0 : ℝ)..(2 / 3), nonConvex32Density r (s, t)) =
        ∫ t in (0 : ℝ)..(2 / 3), nonConvex32Cell r 0 0 s t at eq0
      change (∫ t in (2 / 3 : ℝ)..1, nonConvex32Density r (s, t)) =
        ∫ t in (2 / 3 : ℝ)..1, nonConvex32Cell r 0 1 s t at eq1
      rw [← intervalIntegral.integral_add_adjacent_intervals ii0 ii1, eq0, eq1]
      have hd00 : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), nonConvex32Den r 0 0 s t ≠ 0 :=
        fun t ht ↦ (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl
          ⟨⟨hs.1.le, hs.2.le⟩, ht⟩).2.1
      have hd01 : ∀ t ∈ Set.Icc (2 / 3 : ℝ) 1, nonConvex32Den r 0 1 s t ≠ 0 :=
        fun t ht ↦ (nonConvex32Den_and_cell_pos hr (u := 0) (v := 1) rfl
          ⟨⟨hs.1.le, hs.2.le⟩, ht⟩).2.1
      simp_rw [nonConvex32Cell_of_true r (u := 0) (v := 0) rfl,
        nonConvex32Cell_of_true r (u := 0) (v := 1) rfl]
      dsimp only [nonConvex32Coeffs]
      rw [
        integral_bilinearGForm_y (by norm_num) hd00,
        integral_bilinearGForm_y (by norm_num) hd01]
      have d00_1 := hd00 (2 / 3) ⟨by norm_num, le_rfl⟩
      have d01_1 := hd01 (2 / 3) ⟨le_rfl, by norm_num⟩
      have d01_2 := hd01 1 ⟨by norm_num, le_rfl⟩
      have v0 : (1 + -1 * Real.exp (r * 0)) / nonConvex32Den r 0 0 s 0 = 0 := by simp
      have v1 : (1 + -1 * Real.exp (r * (2 / 3))) / nonConvex32Den r 0 0 s (2 / 3) =
          (1 + (-q + q ^ 3 - q ^ 4) * Real.exp (r * (2 / 3))) /
            nonConvex32Den r 0 1 s (2 / 3) := by
        have hbr := (nonConvex32Den_boundary_ratios r s (2 / 3)).2.2.1
        rw [div_eq_div_iff d00_1 d01_1]
        have h1q2 : 1 + q ^ 2 ≠ 0 := by positivity
        apply mul_left_cancel₀ h1q2
        calc (1 + q ^ 2) * ((1 + -1 * Real.exp (r * (2 / 3))) * nonConvex32Den r 0 1 s (2 / 3))
            = (1 + -1 * Real.exp (r * (2 / 3))) * ((1 + q ^ 2) * nonConvex32Den r 0 1 s (2 / 3)) :=
              by ring
          _ = (1 + -1 * Real.exp (r * (2 / 3))) * (q * nonConvex32Den r 0 0 s (2 / 3)) := by
              rw [hbr]
          _ = (1 + q ^ 2) * ((1 + (-q + q ^ 3 - q ^ 4) * Real.exp (r * (2 / 3))) *
                nonConvex32Den r 0 0 s (2 / 3)) := by
              linear_combination -nonConvex32Den r 0 0 s (2 / 3) * (q - 1 - q ^ 2) * h23_mul
      have v2 : (1 + (-q + q ^ 3 - q ^ 4) * Real.exp (r * 1)) / nonConvex32Den r 0 1 s 1 = 1 := by
        rw [div_eq_one_iff_eq d01_2]
        dsimp only [nonConvex32Den, nonConvex32Coeffs, bilinearDen]
        rw [hexp_sum s 1]
        linear_combination -Real.exp (r * s) * h1_mul
      change (1 + -1 * Real.exp (r * (2 / 3))) / nonConvex32Den r 0 0 s (2 / 3) -
          (1 + -1 * Real.exp (r * 0)) / nonConvex32Den r 0 0 s 0 +
        ((1 + (-q + q ^ 3 - q ^ 4) * Real.exp (r * 1)) / nonConvex32Den r 0 1 s 1 -
          (1 + (-q + q ^ 3 - q ^ 4) * Real.exp (r * (2 / 3))) /
            nonConvex32Den r 0 1 s (2 / 3)) = 1
      linarith [v0, v1, v2]
    · have hs' : s ∈ Set.Ioo (nonConvexXGrid (1 : Fin 3).castSucc)
          (nonConvexXGrid (1 : Fin 3).succ) := hs
      obtain ⟨ii0, eq0⟩ := hint_y_cell 1 0 hs'
      obtain ⟨ii1, eq1⟩ := hint_y_cell 1 1 hs'
      change IntervalIntegrable _ _ 0 (2 / 3) at ii0
      change IntervalIntegrable _ _ (2 / 3) 1 at ii1
      change (∫ t in (0 : ℝ)..(2 / 3), nonConvex32Density r (s, t)) =
        ∫ t in (0 : ℝ)..(2 / 3), nonConvex32Cell r 1 0 s t at eq0
      change (∫ t in (2 / 3 : ℝ)..1, nonConvex32Density r (s, t)) =
        ∫ t in (2 / 3 : ℝ)..1, nonConvex32Cell r 1 1 s t at eq1
      rw [← intervalIntegral.integral_add_adjacent_intervals ii0 ii1, eq0, eq1]
      have hi11 : nonConvex32Cell r 1 1 = fun _ _ ↦ 0 := rfl
      rw [hi11, intervalIntegral.integral_zero, add_zero]
      have hd10 : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), nonConvex32Den r 1 0 s t ≠ 0 :=
        fun t ht ↦ (nonConvex32Den_and_cell_pos hr (u := 1) (v := 0) rfl
          ⟨⟨hs.1.le, hs.2.le⟩, ht⟩).2.1
      simp_rw [nonConvex32Cell_of_true r (u := 1) (v := 0) rfl]
      dsimp only [nonConvex32Coeffs]
      rw [integral_bilinearGForm_y (by norm_num) hd10]
      have d10_1 := hd10 (2 / 3) ⟨by norm_num, le_rfl⟩
      have v0 : (1 + -1 * Real.exp (r * 0)) / nonConvex32Den r 1 0 s 0 = 0 := by simp
      have v1 : (1 + -1 * Real.exp (r * (2 / 3))) / nonConvex32Den r 1 0 s (2 / 3) = 1 := by
        rw [div_eq_one_iff_eq d10_1]
        dsimp only [nonConvex32Den, nonConvex32Coeffs, bilinearDen]
        rw [hexp_sum s (2 / 3)]
        linear_combination -Real.exp (r * s) * (1 - q + q ^ 2) * h23_mul
      change (1 + -1 * Real.exp (r * (2 / 3))) / nonConvex32Den r 1 0 s (2 / 3) -
        (1 + -1 * Real.exp (r * 0)) / nonConvex32Den r 1 0 s 0 = 1
      linarith [v0, v1]
    · have hs' : s ∈ Set.Ioo (nonConvexXGrid (2 : Fin 3).castSucc)
          (nonConvexXGrid (2 : Fin 3).succ) := hs
      obtain ⟨ii0, eq0⟩ := hint_y_cell 2 0 hs'
      obtain ⟨ii1, eq1⟩ := hint_y_cell 2 1 hs'
      change IntervalIntegrable _ _ 0 (2 / 3) at ii0
      change IntervalIntegrable _ _ (2 / 3) 1 at ii1
      change (∫ t in (0 : ℝ)..(2 / 3), nonConvex32Density r (s, t)) =
        ∫ t in (0 : ℝ)..(2 / 3), nonConvex32Cell r 2 0 s t at eq0
      change (∫ t in (2 / 3 : ℝ)..1, nonConvex32Density r (s, t)) =
        ∫ t in (2 / 3 : ℝ)..1, nonConvex32Cell r 2 1 s t at eq1
      rw [← intervalIntegral.integral_add_adjacent_intervals ii0 ii1, eq0, eq1]
      have hd20 : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), nonConvex32Den r 2 0 s t ≠ 0 :=
        fun t ht ↦ (nonConvex32Den_and_cell_pos hr (u := 2) (v := 0) rfl
          ⟨⟨hs.1.le, hs.2.le⟩, ht⟩).2.1
      have hd21 : ∀ t ∈ Set.Icc (2 / 3 : ℝ) 1, nonConvex32Den r 2 1 s t ≠ 0 :=
        fun t ht ↦ (nonConvex32Den_and_cell_pos hr (u := 2) (v := 1) rfl
          ⟨⟨hs.1.le, hs.2.le⟩, ht⟩).2.1
      simp_rw [nonConvex32Cell_of_true r (u := 2) (v := 0) rfl,
        nonConvex32Cell_of_true r (u := 2) (v := 1) rfl]
      dsimp only [nonConvex32Coeffs]
      rw [
        integral_bilinearGForm_y (by norm_num) hd20,
        integral_bilinearGForm_y (by norm_num) hd21]
      have d20_1 := hd20 (2 / 3) ⟨by norm_num, le_rfl⟩
      have d21_1 := hd21 (2 / 3) ⟨le_rfl, by norm_num⟩
      have d21_2 := hd21 1 ⟨by norm_num, le_rfl⟩
      have v0 : (q + -q * Real.exp (r * 0)) / nonConvex32Den r 2 0 s 0 = 0 := by simp
      have v1 : (q + -q * Real.exp (r * (2 / 3))) / nonConvex32Den r 2 0 s (2 / 3) =
          ((1 - q + q ^ 3) + -q ^ 4 * Real.exp (r * (2 / 3))) /
            nonConvex32Den r 2 1 s (2 / 3) := by
        have hbr := (nonConvex32Den_boundary_ratios r s (2 / 3)).2.2.2.1
        rw [div_eq_div_iff d20_1 d21_1]
        have h1q2 : 1 + q ^ 2 ≠ 0 := by positivity
        apply mul_left_cancel₀ h1q2
        calc (1 + q ^ 2) * ((q + -q * Real.exp (r * (2 / 3))) * nonConvex32Den r 2 1 s (2 / 3))
            = (q + -q * Real.exp (r * (2 / 3))) * ((1 + q ^ 2) * nonConvex32Den r 2 1 s (2 / 3)) :=
              by ring
          _ = (q + -q * Real.exp (r * (2 / 3))) * (q ^ 4 * nonConvex32Den r 2 0 s (2 / 3)) := by
              rw [hbr]
          _ = (1 + q ^ 2) * (((1 - q + q ^ 3) + -q ^ 4 * Real.exp (r * (2 / 3))) *
                nonConvex32Den r 2 0 s (2 / 3)) := by
              linear_combination nonConvex32Den r 2 0 s (2 / 3) * (1 - q + q ^ 2) * h23_mul
      have v2 : ((1 - q + q ^ 3) + -q ^ 4 * Real.exp (r * 1)) / nonConvex32Den r 2 1 s 1 = 1 := by
        rw [div_eq_one_iff_eq d21_2]
        dsimp only [nonConvex32Den, nonConvex32Coeffs, bilinearDen]
        rw [hexp_sum s 1]
        linear_combination -q ^ 4 * Real.exp (r * s) * h1_mul
      change (q + -q * Real.exp (r * (2 / 3))) / nonConvex32Den r 2 0 s (2 / 3) -
          (q + -q * Real.exp (r * 0)) / nonConvex32Den r 2 0 s 0 +
        (((1 - q + q ^ 3) + -q ^ 4 * Real.exp (r * 1)) / nonConvex32Den r 2 1 s 1 -
          ((1 - q + q ^ 3) + -q ^ 4 * Real.exp (r * (2 / 3))) /
            nonConvex32Den r 2 1 s (2 / 3)) = 1
      linarith [v0, v1, v2]

end Papers.arxiv_2408_14446
end
