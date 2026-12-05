module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olimov Umrbek, "Description of fixed points of an infinite dimensional operator",
arXiv:2412.06443 (v1), https://arxiv.org/abs/2412.06443. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_06443.Diagonal

/-!
# Off-Diagonal Fixed Points and Parameter-Space Partition (`arXiv:2412.06443`)

Formalization of the off-diagonal fixed-point analysis (Section 3, `ℝ²₊ \ M₀`) and the
seven-region parameter partition `A_{1,0}, A_{1,2}, A_{2,2}, A_{1,4}, A_{3,2}, A_{2,4}, A_{3,4}`
in Olimov Umrbek, *Description of fixed points of an infinite dimensional operator*
(`arXiv:2412.06443`).

For `θ > 0`, `L > 0`, we prove:
- Equivalence between fixed points `(x, y) ∈ PosQuad` of `W = twoDimOperator θ L L` and the
  symmetric system `y = ψ(x), x = ψ(y)` where `ψ(x) = √L (1/√x + √x) - (1 + θ + x)`.
- Off-diagonal reduction: if `(x, y) ∈ PosQuad \ M₀` is a fixed point of `W`, then
  `√x * √y = 1` (i.e., `y = 1 / x`) and `ξ = √x + 1/√x > 2` satisfies the quadratic
  `ξ² - √L ξ + (θ - 1) = 0`. Conversely, every root `ξ > 2` of this quadratic yields the
  distinct off-diagonal pair of fixed points `(x_+(ξ), x_-(ξ))` and `(x_-(ξ), x_+(ξ))`, where
  `x_±(ξ) = ((ξ ± √(ξ² - 4)) / 2)² = (ξ² - 2 ± ξ √(ξ² - 4)) / 2`.
- Complete classification of the off-diagonal fixed-point set `offDiagFixSet θ L` into `0`, `2`,
  or `4` points across the entire positive quadrant `(θ, L) ∈ (0, ∞)²`:
  - `0` off-diagonal fixed points when `0 < θ ≤ 5, L ≤ (θ + 3)² / 4` or `θ > 5, L < 4(θ - 1)`;
  - `2` off-diagonal fixed points when `L > (θ + 3)² / 4`, or `θ > 5` and
    `L = (θ + 3)² / 4`, or `θ > 5` and `L = 4(θ - 1)`;
  - `4` off-diagonal fixed points when `θ > 5` and `4(θ - 1) < L < (θ + 3)² / 4`.
- Exact curve-ordering inequalities comparing `4(θ - 1)`, `lHat₁ θ`, `(θ + 3)² / 4`, and
  `lHat₂ θ` across the critical value `θ₀ = 9 + 8√2`.
- The repaired seven-region partition `regionA10, ..., regionA34` covering **every**
  `(θ, L) ∈ (0, ∞)²` pairwise disjointly (resolving the boundary omissions on the parabola
  `L = (θ + 3)² / 4` for `θ ∈ (5, 17] ∪ [9 + 8√2, ∞)` documented in
  `README.md#formalization-notes`).

## Main declarations

- `psiMap`: the auxiliary map `ψ(x) = √L (1/√x + √x) - (1 + θ + x)`.
- `xiPlus`, `xiMinus`: roots `ξ₁,₂ = (√L ± √(L - 4(θ - 1))) / 2` of `ξ² - √L ξ + (θ - 1) = 0`.
- `coordFromXiPlus`, `coordFromXiMinus`: exact fixed-point coordinates
  `x_±(ξ) = ((ξ ± √(ξ² - 4)) / 2)²`.
- `offDiagX₁`, `offDiagX₂`, `offDiagX₃`, `offDiagX₄`: the four explicit off-diagonal
  coordinates `x₁ = coordFromXiPlus (xiPlus θ L)`, `x₂ = coordFromXiMinus (xiPlus θ L)`,
  `x₃ = coordFromXiPlus (xiMinus θ L)`, `x₄ = coordFromXiMinus (xiMinus θ L)`.
- `offDiagFixSet`: the set `{z ∈ PosQuad | z.1 ≠ z.2 ∧ twoDimOperator θ L L z = z}`.
- `offDiagFixSet_eq_empty`, `offDiagFixSet_eq_pair`, `offDiagFixSet_eq_quad`: complete
  off-diagonal fixed-point characterization.
- `regionA10`, `regionA12`, `regionA22`, `regionA14`, `regionA32`, `regionA24`, `regionA34`:
  the seven parameter regions `A_{i,j}`.
- `posQuad_subset_union_regions`, `regions_pairwise_disjoint`: proof that the seven regions form
  a pairwise-disjoint cover of `PosQuad = {(θ, L) | 0 < θ ∧ 0 < L}`.

## Source correspondence

- Section 3, Equations `(10)`–`(11)`: `psiMap`,
  `twoDimOperator_fixed_iff_psiMap`.
- Section 3, Case `x ≠ y` (`ξ₁,₂`, `x₁, ..., x₄`): `xiPlus`, `xiMinus`,
  `offDiag_fixed_iff_rec_and_quad`, `offDiagX₁`, `offDiagX₂`, `offDiagX₃`, `offDiagX₄`,
  `offDiagFixSet_eq_empty`, `offDiagFixSet_eq_pair`, `offDiagFixSet_eq_quad`.
- Section 3, parameter regions `A_{i,j}`: `regionA10`–`regionA34`,
  `posQuad_subset_union_regions`, `regions_pairwise_disjoint`.

## Formalization Notes

Two discrepancies in Section 3 are repaired here and documented with formal counterexamples in
`README.md#formalization-notes`:
1. The printed formulas for `x₁, x₂, x₃, x₄` in Lemma 4 omit the final squaring `x = u²` and
   contain an arithmetic slip inside the nested radical (`2L - 4θ` instead of `2L - 4θ - 12`, and
   denominator `2` instead of `4` for `u`). Using the exact `x = u² = ((ξ ± √(ξ² - 4)) / 2)²`
   gives genuine fixed points of `W`.
2. The printed definitions of `A_{1,2}`, `A_{2,2}`, `A_{3,2}` omit the parabola boundary
   `L = (θ + 3)² / 4` for `5 < θ ≤ 17`, for `θ = 9 + 8√2`, and for `θ > 9 + 8√2`.
-/

open Set

namespace Papers.arxiv_2412_06443

public section

/-- The auxiliary function `ψ(x) = √L (1/√x + √x) - (1 + θ + x)`. -/
noncomputable def psiMap (θ L x : ℝ) : ℝ :=
  Real.sqrt L * (1 / Real.sqrt x + Real.sqrt x) - (1 + θ + x)

theorem psiMap_def (θ L x : ℝ) :
    psiMap θ L x = Real.sqrt L * (1 / Real.sqrt x + Real.sqrt x) - (1 + θ + x) := by
  rfl

/-- For `θ > 0` and `L > 0`, fixed points of `twoDimOperator θ L L` in `PosQuad` are equivalent
to the symmetric system `y = ψ(x)` and `x = ψ(y)`. -/
theorem twoDimOperator_fixed_iff_psiMap {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {z : ℝ × ℝ} (hz : z ∈ PosQuad) :
    twoDimOperator θ L L z = z ↔ z.2 = psiMap θ L z.1 ∧ z.1 = psiMap θ L z.2 := by
  rcases z with ⟨x, y⟩
  obtain ⟨hx, hy⟩ := (mem_posQuad_iff).mp hz
  have hden : 0 < 1 + θ + x + y := by linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  have hstep : ∀ a b : ℝ, 0 < a → 0 < b →
      (L * ((1 + a) / (1 + θ + a + b)) ^ 2 = a ↔ b = psiMap θ L a) := by
    intro a b ha hb
    have hden' : 0 < 1 + θ + a + b := by linarith
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    rw [psiMap_def]
    constructor
    · intro h
      have hsq : (Real.sqrt L * ((1 + a) / (1 + θ + a + b))) ^ 2 = Real.sqrt a ^ 2 := by
        rw [mul_pow, hsqL, hsqa, h]
      have hnn : 0 ≤ Real.sqrt L * ((1 + a) / (1 + θ + a + b)) := by positivity
      have hlin : Real.sqrt L * ((1 + a) / (1 + θ + a + b)) = Real.sqrt a := by nlinarith
      have hmul : Real.sqrt L * (1 + a) = Real.sqrt a * (1 + θ + a + b) := by
        rwa [mul_div_assoc', div_eq_iff (ne_of_gt hden')] at hlin
      have hdiv : 1 / Real.sqrt a + Real.sqrt a = (1 + a) / Real.sqrt a := by
        field_simp [ne_of_gt hsa]
        rw [hsqa]
      rw [hdiv]
      have h1 : Real.sqrt L * ((1 + a) / Real.sqrt a) = 1 + θ + a + b := by
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hsa)]
        linarith
      linarith
    · intro h
      have hdiv : 1 / Real.sqrt a + Real.sqrt a = (1 + a) / Real.sqrt a := by
        field_simp [ne_of_gt hsa]
        rw [hsqa]
      rw [hdiv] at h
      have h1 : Real.sqrt L * ((1 + a) / Real.sqrt a) = 1 + θ + a + b := by linarith
      have hmul : Real.sqrt L * (1 + a) = Real.sqrt a * (1 + θ + a + b) := by
        field_simp [ne_of_gt hsa] at h1
        linarith
      have hlin : Real.sqrt L * ((1 + a) / (1 + θ + a + b)) = Real.sqrt a := by
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hden')]
        exact hmul
      have hsq : (Real.sqrt L * ((1 + a) / (1 + θ + a + b))) ^ 2 = Real.sqrt a ^ 2 := by
        rw [hlin]
      rw [mul_pow, hsqL, hsqa] at hsq
      exact hsq
  rw [Prod.ext_iff, twoDimOperator_fst, twoDimOperator_snd]
  have h1 := hstep x y hx hy
  have h2 := hstep y x hy hx
  have hcomm : 1 + θ + y + x = 1 + θ + x + y := by ring
  rw [hcomm] at h2
  exact and_congr h1 h2

/-- Off-diagonal fixed points satisfy `x * y = 1` (i.e., `√x = 1 / √y`) and
`(√x + 1/√x)² - √L (√x + 1/√x) + (θ - 1) = 0`. -/
theorem offDiag_fixed_iff_rec_and_quad {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    twoDimOperator θ L L (x, y) = (x, y) ↔
      y = 1 / x ∧
        (Real.sqrt x + 1 / Real.sqrt x) ^ 2 -
          Real.sqrt L * (Real.sqrt x + 1 / Real.sqrt x) + (θ - 1) = 0 := by
  rw [twoDimOperator_fixed_iff_psiMap hθ hL ((mem_posQuad_iff).mpr ⟨hx, hy⟩),
    psiMap_def, psiMap_def]
  set u := Real.sqrt x
  set v := Real.sqrt y
  have hu : 0 < u := Real.sqrt_pos.mpr hx
  have hv : 0 < v := Real.sqrt_pos.mpr hy
  have hu2 : u ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hv2 : v ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  have huv_ne : u ≠ v := by
    intro h
    apply hne
    rw [← hu2, ← hv2, h]
  constructor
  · rintro ⟨h1, h2⟩
    have hsub : Real.sqrt L * ((1 / u + u) - (1 / v + v)) = 0 := by linarith
    have hsL : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
    have hfac : (1 / u + u) - (1 / v + v) = 0 := (mul_eq_zero.mp hsub).resolve_left hsL
    have hprod : (u - v) * (1 - 1 / (u * v)) = 0 := by
      have : (u - v) * (1 - 1 / (u * v)) = (1 / u + u) - (1 / v + v) := by
        field_simp [ne_of_gt hu, ne_of_gt hv]
        ring
      rw [this, hfac]
    have hrec_uv : u * v = 1 := by
      have h1uv : 1 - 1 / (u * v) = 0 :=
        (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr huv_ne)
      have hdiv : 1 / (u * v) = 1 := by linarith
      field_simp [ne_of_gt (mul_pos hu hv)] at hdiv
      linarith
    have hy_eq : y = 1 / x := by
      rw [← hu2, ← hv2]
      have : v = 1 / u := by field_simp [ne_of_gt hu]; linarith
      rw [this]
      ring
    refine ⟨hy_eq, ?_⟩
    have hv_eq : v = 1 / u := by field_simp [ne_of_gt hu]; linarith
    rw [hy_eq] at h1
    have hsq_sum : (u + 1 / u) ^ 2 = x + 1 / x + 2 := by
      field_simp [ne_of_gt hu]
      rw [hu2]
      ring
    linarith
  · rintro ⟨hy_eq, hquad⟩
    have hv_eq : v = 1 / u := by
      have hsq : v ^ 2 = (1 / u) ^ 2 := by rw [hv2, hy_eq, div_pow, one_pow, hu2]
      have hpos : 0 ≤ 1 / u := by positivity
      nlinarith
    have hsq_sum : (u + 1 / u) ^ 2 = x + 1 / x + 2 := by
      field_simp [ne_of_gt hu]
      rw [hu2]
      ring
    have h1 : y = Real.sqrt L * (1 / u + u) - (1 + θ + x) := by
      rw [hy_eq]
      linarith
    have h2 : x = Real.sqrt L * (1 / v + v) - (1 + θ + y) := by
      rw [hv_eq, hy_eq]
      have hinv : 1 / (1 / u) = u := one_div_one_div u
      rw [hinv]
      linarith
    exact ⟨h1, h2⟩

/-- The larger root `ξ₁ = (√L + √(L - 4(θ - 1))) / 2` of `ξ² - √L ξ + (θ - 1) = 0`. -/
noncomputable def xiPlus (θ L : ℝ) : ℝ :=
  (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2

/-- The smaller root `ξ₂ = (√L - √(L - 4(θ - 1))) / 2` of `ξ² - √L ξ + (θ - 1) = 0`. -/
noncomputable def xiMinus (θ L : ℝ) : ℝ :=
  (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) / 2

theorem xiPlus_def (θ L : ℝ) :
    xiPlus θ L = (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2 := by
  rfl

theorem xiMinus_def (θ L : ℝ) :
    xiMinus θ L = (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) / 2 := by
  rfl

/-- Exact fixed-point coordinate `x_+(ξ) = ((ξ + √(ξ² - 4)) / 2)²` corresponding to `u > 1`
satisfying `u + 1/u = ξ`. -/
noncomputable def coordFromXiPlus (ξ : ℝ) : ℝ :=
  ((ξ + Real.sqrt (ξ ^ 2 - 4)) / 2) ^ 2

/-- Exact fixed-point coordinate `x_-(ξ) = ((ξ - √(ξ² - 4)) / 2)²` corresponding to `0 < u < 1`
satisfying `u + 1/u = ξ`. -/
noncomputable def coordFromXiMinus (ξ : ℝ) : ℝ :=
  ((ξ - Real.sqrt (ξ ^ 2 - 4)) / 2) ^ 2

theorem coordFromXiPlus_def (ξ : ℝ) :
    coordFromXiPlus ξ = ((ξ + Real.sqrt (ξ ^ 2 - 4)) / 2) ^ 2 := by
  rfl

theorem coordFromXiMinus_def (ξ : ℝ) :
    coordFromXiMinus ξ = ((ξ - Real.sqrt (ξ ^ 2 - 4)) / 2) ^ 2 := by
  rfl

/-- Alternative expanded form of `coordFromXiPlus`: `(ξ² - 2 + ξ √(ξ² - 4)) / 2`. -/
theorem coordFromXiPlus_eq {ξ : ℝ} (hξ : 2 ≤ ξ) :
    coordFromXiPlus ξ = (ξ ^ 2 - 2 + ξ * Real.sqrt (ξ ^ 2 - 4)) / 2 := by
  rw [coordFromXiPlus_def]
  have hsq : Real.sqrt (ξ ^ 2 - 4) ^ 2 = ξ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  nlinarith [hsq]

/-- Alternative expanded form of `coordFromXiMinus`: `(ξ² - 2 - ξ √(ξ² - 4)) / 2`. -/
theorem coordFromXiMinus_eq {ξ : ℝ} (hξ : 2 ≤ ξ) :
    coordFromXiMinus ξ = (ξ ^ 2 - 2 - ξ * Real.sqrt (ξ ^ 2 - 4)) / 2 := by
  rw [coordFromXiMinus_def]
  have hsq : Real.sqrt (ξ ^ 2 - 4) ^ 2 = ξ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  nlinarith [hsq]

/-- For `ξ > 2`, `1 < coordFromXiPlus ξ` and `0 < coordFromXiMinus ξ < 1`, and their product
is `1`. -/
theorem coordFromXi_props {ξ : ℝ} (hξ : 2 < ξ) :
    1 < coordFromXiPlus ξ ∧ 0 < coordFromXiMinus ξ ∧ coordFromXiMinus ξ < 1 ∧
      coordFromXiPlus ξ * coordFromXiMinus ξ = 1 := by
  have hd : 0 < ξ ^ 2 - 4 := by nlinarith
  have hsd : 0 < Real.sqrt (ξ ^ 2 - 4) := Real.sqrt_pos.mpr hd
  have hsq : Real.sqrt (ξ ^ 2 - 4) ^ 2 = ξ ^ 2 - 4 := Real.sq_sqrt (le_of_lt hd)
  have hsd_lt : Real.sqrt (ξ ^ 2 - 4) < ξ := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hu_gt : 1 < (ξ + Real.sqrt (ξ ^ 2 - 4)) / 2 := by linarith
  have hv_pos : 0 < (ξ - Real.sqrt (ξ ^ 2 - 4)) / 2 := by linarith
  have hprod_uv : ((ξ + Real.sqrt (ξ ^ 2 - 4)) / 2) * ((ξ - Real.sqrt (ξ ^ 2 - 4)) / 2) = 1 := by
    nlinarith [hsq]
  have hv_lt : (ξ - Real.sqrt (ξ ^ 2 - 4)) / 2 < 1 := by nlinarith
  rw [coordFromXiPlus_def, coordFromXiMinus_def]
  refine ⟨by nlinarith, sq_pos_of_pos hv_pos, by nlinarith, ?_⟩
  rw [← mul_pow, hprod_uv, one_pow]

/-- For `ξ > 2`, the square roots of `coordFromXiPlus ξ` and `coordFromXiMinus ξ` satisfy
`√x + 1/√x = ξ`. -/
theorem sqrt_coordFromXiPlus_add_inv {ξ : ℝ} (hξ : 2 < ξ) :
    Real.sqrt (coordFromXiPlus ξ) + 1 / Real.sqrt (coordFromXiPlus ξ) = ξ := by
  have hd : 0 < ξ ^ 2 - 4 := by nlinarith
  have hsq : Real.sqrt (ξ ^ 2 - 4) ^ 2 = ξ ^ 2 - 4 := Real.sq_sqrt (le_of_lt hd)
  have hu_pos : 0 < (ξ + Real.sqrt (ξ ^ 2 - 4)) / 2 := by positivity
  rw [coordFromXiPlus_def, Real.sqrt_sq (le_of_lt hu_pos)]
  field_simp [ne_of_gt hu_pos]
  nlinarith [hsq]

theorem sqrt_coordFromXiMinus_add_inv {ξ : ℝ} (hξ : 2 < ξ) :
    Real.sqrt (coordFromXiMinus ξ) + 1 / Real.sqrt (coordFromXiMinus ξ) = ξ := by
  have hd : 0 < ξ ^ 2 - 4 := by nlinarith
  have hsq : Real.sqrt (ξ ^ 2 - 4) ^ 2 = ξ ^ 2 - 4 := Real.sq_sqrt (le_of_lt hd)
  have hsd_lt : Real.sqrt (ξ ^ 2 - 4) < ξ := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hv_pos : 0 < (ξ - Real.sqrt (ξ ^ 2 - 4)) / 2 := by linarith
  rw [coordFromXiMinus_def, Real.sqrt_sq (le_of_lt hv_pos)]
  field_simp [ne_of_gt hv_pos]
  nlinarith [hsq]

/-- For `u > 0` with `u ≠ 1`, `u + 1/u > 2`, and the pair `(u², 1/u²)` is determined by
`ξ = u + 1/u` as either `(coordFromXiPlus ξ, coordFromXiMinus ξ)` or its swap. -/
theorem eq_coordFromXi_of_add_inv {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    let ξ := Real.sqrt x + 1 / Real.sqrt x
    2 < ξ ∧ (x = coordFromXiPlus ξ ∨ x = coordFromXiMinus ξ) := by
  set u := Real.sqrt x
  have hu : 0 < u := Real.sqrt_pos.mpr hx
  have hu2 : u ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hu1 : u ≠ 1 := by
    intro h; apply hx1; rw [← hu2, h, one_pow]
  set ξ := u + 1 / u
  have hξ_gt : 2 < ξ := by
    have hsq : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu1)
    have hdiff : ξ - 2 = (u - 1) ^ 2 / u := by
      dsimp [ξ]; field_simp [ne_of_gt hu]; ring
    linarith [div_pos hsq hu]
  have hquad : (2 * u - ξ) ^ 2 = ξ ^ 2 - 4 := by
    dsimp [ξ]; field_simp [ne_of_gt hu]; ring
  have hsq_rt : Real.sqrt (ξ ^ 2 - 4) ^ 2 = ξ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hpm : 2 * u - ξ = Real.sqrt (ξ ^ 2 - 4) ∨ 2 * u - ξ = -Real.sqrt (ξ ^ 2 - 4) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hquad.trans hsq_rt.symm)
  refine ⟨hξ_gt, ?_⟩
  rcases hpm with hpos | hneg
  · left
    rw [coordFromXiPlus_def, ← hu2]
    congr 1; linarith
  · right
    rw [coordFromXiMinus_def, ← hu2]
    congr 1; linarith

/-- First off-diagonal fixed-point coordinate `x₁ = coordFromXiPlus (xiPlus θ L)`. -/
noncomputable def offDiagX₁ (θ L : ℝ) : ℝ := coordFromXiPlus (xiPlus θ L)

/-- Second off-diagonal fixed-point coordinate `x₂ = coordFromXiMinus (xiPlus θ L)`. -/
noncomputable def offDiagX₂ (θ L : ℝ) : ℝ := coordFromXiMinus (xiPlus θ L)

/-- Third off-diagonal fixed-point coordinate `x₃ = coordFromXiPlus (xiMinus θ L)`. -/
noncomputable def offDiagX₃ (θ L : ℝ) : ℝ := coordFromXiPlus (xiMinus θ L)

/-- Fourth off-diagonal fixed-point coordinate `x₄ = coordFromXiMinus (xiMinus θ L)`. -/
noncomputable def offDiagX₄ (θ L : ℝ) : ℝ := coordFromXiMinus (xiMinus θ L)

theorem offDiagX₁_def (θ L : ℝ) : offDiagX₁ θ L = coordFromXiPlus (xiPlus θ L) := by rfl
theorem offDiagX₂_def (θ L : ℝ) : offDiagX₂ θ L = coordFromXiMinus (xiPlus θ L) := by rfl
theorem offDiagX₃_def (θ L : ℝ) : offDiagX₃ θ L = coordFromXiPlus (xiMinus θ L) := by rfl
theorem offDiagX₄_def (θ L : ℝ) : offDiagX₄ θ L = coordFromXiMinus (xiMinus θ L) := by rfl

/-- First off-diagonal fixed-point pair `(offDiagX₁ θ L, offDiagX₂ θ L)`. -/
noncomputable def offDiagP₁ (θ L : ℝ) : ℝ × ℝ := (offDiagX₁ θ L, offDiagX₂ θ L)

/-- Second off-diagonal fixed-point pair `(offDiagX₂ θ L, offDiagX₁ θ L)`. -/
noncomputable def offDiagP₂ (θ L : ℝ) : ℝ × ℝ := (offDiagX₂ θ L, offDiagX₁ θ L)

/-- Third off-diagonal fixed-point pair `(offDiagX₃ θ L, offDiagX₄ θ L)`. -/
noncomputable def offDiagP₃ (θ L : ℝ) : ℝ × ℝ := (offDiagX₃ θ L, offDiagX₄ θ L)

/-- Fourth off-diagonal fixed-point pair `(offDiagX₄ θ L, offDiagX₃ θ L)`. -/
noncomputable def offDiagP₄ (θ L : ℝ) : ℝ × ℝ := (offDiagX₄ θ L, offDiagX₃ θ L)

@[simp, grind =] theorem offDiagP₁_fst (θ L : ℝ) : (offDiagP₁ θ L).1 = offDiagX₁ θ L := by rfl
@[simp, grind =] theorem offDiagP₁_snd (θ L : ℝ) : (offDiagP₁ θ L).2 = offDiagX₂ θ L := by rfl
@[simp, grind =] theorem offDiagP₂_fst (θ L : ℝ) : (offDiagP₂ θ L).1 = offDiagX₂ θ L := by rfl
@[simp, grind =] theorem offDiagP₂_snd (θ L : ℝ) : (offDiagP₂ θ L).2 = offDiagX₁ θ L := by rfl
@[simp, grind =] theorem offDiagP₃_fst (θ L : ℝ) : (offDiagP₃ θ L).1 = offDiagX₃ θ L := by rfl
@[simp, grind =] theorem offDiagP₃_snd (θ L : ℝ) : (offDiagP₃ θ L).2 = offDiagX₄ θ L := by rfl
@[simp, grind =] theorem offDiagP₄_fst (θ L : ℝ) : (offDiagP₄ θ L).1 = offDiagX₄ θ L := by rfl
@[simp, grind =] theorem offDiagP₄_snd (θ L : ℝ) : (offDiagP₄ θ L).2 = offDiagX₃ θ L := by rfl

/-- The set of off-diagonal fixed points of `W = twoDimOperator θ L L` in `PosQuad`. -/
def offDiagFixSet (θ L : ℝ) : Set (ℝ × ℝ) :=
  { z : ℝ × ℝ | z ∈ PosQuad ∧ z.1 ≠ z.2 ∧ twoDimOperator θ L L z = z }

@[simp, grind =]
theorem mem_offDiagFixSet_iff {θ L : ℝ} {z : ℝ × ℝ} :
    z ∈ offDiagFixSet θ L ↔ z ∈ PosQuad ∧ z.1 ≠ z.2 ∧ twoDimOperator θ L L z = z := by
  rfl

/-- Roots of `ξ² - √L ξ + (θ - 1) = 0`: the quadratic has real roots iff `4(θ - 1) ≤ L`, and
when it does the roots are precisely `xiPlus θ L` and `xiMinus θ L`. -/
theorem quad_xi_eq_zero_iff {θ L ξ : ℝ} (hL : 0 < L) :
    ξ ^ 2 - Real.sqrt L * ξ + (θ - 1) = 0 ↔
      4 * (θ - 1) ≤ L ∧ (ξ = xiPlus θ L ∨ ξ = xiMinus θ L) := by
  have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hcomp : (2 * ξ - Real.sqrt L) ^ 2 = L - 4 * (θ - 1) + 4 * (ξ ^ 2 - Real.sqrt L * ξ + (θ - 1))
      := by nlinarith [hsqL]
  constructor
  · intro h
    have hnn : 0 ≤ L - 4 * (θ - 1) := by nlinarith [sq_nonneg (2 * ξ - Real.sqrt L)]
    have hdisc : 4 * (θ - 1) ≤ L := by linarith
    refine ⟨hdisc, ?_⟩
    have hsq : (2 * ξ - Real.sqrt L) ^ 2 = Real.sqrt (L - 4 * (θ - 1)) ^ 2 := by
      rw [Real.sq_sqrt hnn]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hm
    · left; rw [xiPlus_def]; linarith
    · right; rw [xiMinus_def]; linarith
  · rintro ⟨hdisc, rfl | rfl⟩
    · rw [xiPlus_def]
      have hsq : Real.sqrt (L - 4 * (θ - 1)) ^ 2 = L - 4 * (θ - 1) := Real.sq_sqrt (by linarith)
      nlinarith [hsqL, hsq]
    · rw [xiMinus_def]
      have hsq : Real.sqrt (L - 4 * (θ - 1)) ^ 2 = L - 4 * (θ - 1) := Real.sq_sqrt (by linarith)
      nlinarith [hsqL, hsq]

/-- Any `ξ > 2` solving `ξ² - √L ξ + (θ - 1) = 0` yields two distinct off-diagonal fixed points
`(coordFromXiPlus ξ, coordFromXiMinus ξ)` and `(coordFromXiMinus ξ, coordFromXiPlus ξ)`. -/
theorem coordFromXi_mem_offDiagFixSet {θ L ξ : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hξ : 2 < ξ) (hquad : ξ ^ 2 - Real.sqrt L * ξ + (θ - 1) = 0) :
    (coordFromXiPlus ξ, coordFromXiMinus ξ) ∈ offDiagFixSet θ L ∧
      (coordFromXiMinus ξ, coordFromXiPlus ξ) ∈ offDiagFixSet θ L := by
  have ⟨hx1, hy0, hy1, hprod⟩ := coordFromXi_props hξ
  have hx0 : 0 < coordFromXiPlus ξ := by linarith
  have hne : coordFromXiPlus ξ ≠ coordFromXiMinus ξ := by linarith
  have hrec1 : coordFromXiMinus ξ = 1 / coordFromXiPlus ξ := by
    field_simp [ne_of_gt hx0]; linarith
  have hrec2 : coordFromXiPlus ξ = 1 / coordFromXiMinus ξ := by
    field_simp [ne_of_gt hy0]; linarith
  constructor
  · refine ⟨(mem_posQuad_iff).mpr ⟨hx0, hy0⟩, hne, ?_⟩
    rw [offDiag_fixed_iff_rec_and_quad hθ hL hx0 hy0 hne]
    exact ⟨hrec1, by rw [sqrt_coordFromXiPlus_add_inv hξ]; exact hquad⟩
  · refine ⟨(mem_posQuad_iff).mpr ⟨hy0, hx0⟩, hne.symm, ?_⟩
    rw [offDiag_fixed_iff_rec_and_quad hθ hL hy0 hx0 hne.symm]
    exact ⟨hrec2, by rw [sqrt_coordFromXiMinus_add_inv hξ]; exact hquad⟩

/-- Exact criterion for `xiPlus θ L > 2` when `4(θ - 1) ≤ L`. -/
theorem two_lt_xiPlus_iff {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hdisc : 4 * (θ - 1) ≤ L) :
    2 < xiPlus θ L ↔ (θ + 3) ^ 2 / 4 < L ∨ (5 < θ ∧ 4 * (θ - 1) ≤ L) := by
  rw [xiPlus_def]
  have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hsqD : Real.sqrt (L - 4 * (θ - 1)) ^ 2 = L - 4 * (θ - 1) := Real.sq_sqrt (by linarith)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsD : 0 ≤ Real.sqrt (L - 4 * (θ - 1)) := Real.sqrt_nonneg _
  constructor
  · intro hgt
    by_cases h5 : 5 < θ
    · right; exact ⟨h5, hdisc⟩
    · push Not at h5
      left
      by_cases h4 : 4 < Real.sqrt L
      · have hL16 : 16 < L := by nlinarith [hsqL]
        have hP16 : (θ + 3) ^ 2 / 4 ≤ 16 := by nlinarith
        linarith
      · push Not at h4
        have h1 : 4 - Real.sqrt L < Real.sqrt (L - 4 * (θ - 1)) := by linarith
        have h2 : (4 - Real.sqrt L) ^ 2 < Real.sqrt (L - 4 * (θ - 1)) ^ 2 := by
          nlinarith
        rw [hsqD] at h2
        have h3 : θ + 3 < 2 * Real.sqrt L := by nlinarith [hsqL]
        have h4' : (θ + 3) ^ 2 < (2 * Real.sqrt L) ^ 2 := by nlinarith
        nlinarith [hsqL]
  · rintro (hP | ⟨h5, _⟩)
    · have h2sL : θ + 3 < 2 * Real.sqrt L := by
        have hsq : (θ + 3) ^ 2 < (2 * Real.sqrt L) ^ 2 := by nlinarith [hsqL]
        nlinarith
      by_cases h4 : 4 < Real.sqrt L
      · linarith
      · push Not at h4
        have hsq : (4 - Real.sqrt L) ^ 2 < L - 4 * (θ - 1) := by nlinarith [hsqL]
        have hlt : 4 - Real.sqrt L < Real.sqrt (L - 4 * (θ - 1)) := by
          rw [Real.lt_sqrt (by linarith)]
          exact hsq
        linarith
    · have hL16 : 16 < L := by linarith
      have h4 : 4 < Real.sqrt L := by
        have : (4 : ℝ) ^ 2 < Real.sqrt L ^ 2 := by nlinarith [hsqL]
        nlinarith
      linarith

/-- Exact criterion for `xiMinus θ L > 2` when `4(θ - 1) ≤ L`. -/
theorem two_lt_xiMinus_iff {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hdisc : 4 * (θ - 1) ≤ L) :
    2 < xiMinus θ L ↔ 5 < θ ∧ L < (θ + 3) ^ 2 / 4 := by
  rw [xiMinus_def]
  have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hsqD : Real.sqrt (L - 4 * (θ - 1)) ^ 2 = L - 4 * (θ - 1) := Real.sq_sqrt (by linarith)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsD : 0 ≤ Real.sqrt (L - 4 * (θ - 1)) := Real.sqrt_nonneg _
  constructor
  · intro hgt
    have h4 : 4 < Real.sqrt L := by linarith
    have h1 : Real.sqrt (L - 4 * (θ - 1)) < Real.sqrt L - 4 := by linarith
    have h2 : Real.sqrt (L - 4 * (θ - 1)) ^ 2 < (Real.sqrt L - 4) ^ 2 := by nlinarith
    rw [hsqD] at h2
    have h3 : 2 * Real.sqrt L < θ + 3 := by nlinarith [hsqL]
    have hP : L < (θ + 3) ^ 2 / 4 := by
      have : (2 * Real.sqrt L) ^ 2 < (θ + 3) ^ 2 := by nlinarith
      nlinarith [hsqL]
    exact ⟨by linarith, hP⟩
  · rintro ⟨h5, hP⟩
    have hL16 : 16 < L := by linarith
    have h4 : 4 < Real.sqrt L := by
      have : (4 : ℝ) ^ 2 < Real.sqrt L ^ 2 := by nlinarith [hsqL]
      nlinarith
    have h2sL : 2 * Real.sqrt L < θ + 3 := by
      have : (2 * Real.sqrt L) ^ 2 < (θ + 3) ^ 2 := by nlinarith [hsqL]
      nlinarith
    have hsq : L - 4 * (θ - 1) < (Real.sqrt L - 4) ^ 2 := by nlinarith [hsqL]
    have hlt : Real.sqrt (L - 4 * (θ - 1)) < Real.sqrt L - 4 := by
      rw [Real.sqrt_lt' (by linarith)]
      exact hsq
    linarith

/-- Off-diagonal classification, Case 0 (0 off-diagonal fixed points):
`offDiagFixSet θ L = ∅` when `0 < θ ≤ 5, L ≤ (θ + 3)² / 4` or `θ > 5, L < 4(θ - 1)`. -/
theorem offDiagFixSet_eq_empty {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hcase : (θ ≤ 5 ∧ L ≤ (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L < 4 * (θ - 1))) :
    offDiagFixSet θ L = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_offDiagFixSet_iff, mem_posQuad_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨hx, hy⟩, hne, hfix⟩
  rw [offDiag_fixed_iff_rec_and_quad hθ hL hx hy hne] at hfix
  have hx1 : x ≠ 1 := by
    intro hx1
    apply hne
    rw [hfix.1, hx1]
    norm_num
  have ⟨hξ_gt, _⟩ := eq_coordFromXi_of_add_inv hx hx1
  obtain ⟨hdisc, hroot⟩ := (quad_xi_eq_zero_iff hL).mp hfix.2
  rcases hcase with ⟨h5, hP⟩ | ⟨h5, hlt⟩
  · rcases hroot with heq | heq
    · rw [heq] at hξ_gt
      rcases (two_lt_xiPlus_iff hθ hL hdisc).mp hξ_gt with h1 | ⟨h1, _⟩ <;> linarith
    · rw [heq] at hξ_gt
      have ⟨h1, _⟩ := (two_lt_xiMinus_iff hθ hL hdisc).mp hξ_gt
      linarith
  · linarith

/-- Off-diagonal classification, Case 2 (2 off-diagonal fixed points):
`offDiagFixSet θ L = {offDiagP₁ θ L, offDiagP₂ θ L}` when `L > (θ + 3)² / 4`, or
`θ > 5` and `L = (θ + 3)² / 4`, or `θ > 5` and `L = 4(θ - 1)`. -/
theorem offDiagFixSet_eq_pair {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hcase : (θ + 3) ^ 2 / 4 < L ∨ (5 < θ ∧ L = (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L = 4 * (θ - 1))) :
    offDiagP₁ θ L ≠ offDiagP₂ θ L ∧
      offDiagFixSet θ L = {offDiagP₁ θ L, offDiagP₂ θ L} := by
  have hdisc : 4 * (θ - 1) ≤ L := by
    have hsq : 4 * (θ - 1) ≤ (θ + 3) ^ 2 / 4 := by nlinarith [sq_nonneg (θ - 5)]
    rcases hcase with h | ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hξ1_gt : 2 < xiPlus θ L := by
    rw [two_lt_xiPlus_iff hθ hL hdisc]
    rcases hcase with h | ⟨h5, _⟩ | ⟨h5, _⟩
    · left; exact h
    · right; exact ⟨h5, hdisc⟩
    · right; exact ⟨h5, hdisc⟩
  have hq1 : xiPlus θ L ^ 2 - Real.sqrt L * xiPlus θ L + (θ - 1) = 0 :=
    (quad_xi_eq_zero_iff hL).mpr ⟨hdisc, Or.inl rfl⟩
  have hmem := coordFromXi_mem_offDiagFixSet hθ hL hξ1_gt hq1
  have ⟨hx1, _, hy1, _⟩ := coordFromXi_props hξ1_gt
  have hne12 : offDiagP₁ θ L ≠ offDiagP₂ θ L := by
    intro heq
    have h1 := congrArg Prod.fst heq
    change coordFromXiPlus (xiPlus θ L) = coordFromXiMinus (xiPlus θ L) at h1
    linarith
  refine ⟨hne12, ?_⟩
  ext ⟨x, y⟩
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hz
    rcases hz with ⟨hpos, hne, hfix⟩
    have ⟨hx, hy⟩ := (mem_posQuad_iff).mp hpos
    rw [offDiag_fixed_iff_rec_and_quad hθ hL hx hy hne] at hfix
    have hx_ne1 : x ≠ 1 := by
      intro h; apply hne; rw [hfix.1, h]; norm_num
    have ⟨hξ_gt, hx_eq⟩ := eq_coordFromXi_of_add_inv hx hx_ne1
    obtain ⟨_, hroot⟩ := (quad_xi_eq_zero_iff hL).mp hfix.2
    have hξ_eq : Real.sqrt x + 1 / Real.sqrt x = xiPlus θ L := by
      rcases hroot with h | h
      · exact h
      · rcases hcase with hP | ⟨_, hP⟩ | ⟨_, hQ⟩
        · exfalso
          rw [h] at hξ_gt
          have ⟨_, hlt⟩ := (two_lt_xiMinus_iff hθ hL hdisc).mp hξ_gt
          linarith
        · exfalso
          rw [h] at hξ_gt
          have ⟨_, hlt⟩ := (two_lt_xiMinus_iff hθ hL hdisc).mp hξ_gt
          linarith
        · rw [h, xiMinus_def, xiPlus_def, hQ]
          simp
    rw [hξ_eq] at hx_eq
    have ⟨_, _, _, hprod⟩ := coordFromXi_props hξ1_gt
    rcases hx_eq with h1 | h2
    · left
      ext
      · exact h1
      · change y = coordFromXiMinus (xiPlus θ L)
        have hy_rec : y = 1 / x := hfix.1
        have hx_val : x = coordFromXiPlus (xiPlus θ L) := h1
        rw [hy_rec, hx_val]
        have hx0 : 0 < coordFromXiPlus (xiPlus θ L) := by linarith
        field_simp [ne_of_gt hx0]
        linarith
    · right
      ext
      · exact h2
      · change y = coordFromXiPlus (xiPlus θ L)
        have hy_rec : y = 1 / x := hfix.1
        have hx_val : x = coordFromXiMinus (xiPlus θ L) := h2
        rw [hy_rec, hx_val]
        have hy0 : 0 < coordFromXiMinus (xiPlus θ L) := (coordFromXi_props hξ1_gt).2.1
        field_simp [ne_of_gt hy0]
        linarith
  · intro hz
    rcases hz with h | h
    · rw [h]; exact hmem.1
    · rw [h]; exact hmem.2

/-- Off-diagonal classification, Case 4 (4 distinct off-diagonal fixed points):
`offDiagFixSet θ L = {offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L}` when
`θ > 5` and `4(θ - 1) < L < (θ + 3)² / 4`. -/
theorem offDiagFixSet_eq_quad {θ L : ℝ} (hθ : 5 < θ)
    (hL1 : 4 * (θ - 1) < L) (hL2 : L < (θ + 3) ^ 2 / 4) :
    Pairwise (fun i j : Fin 4 ↦
      ![offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] i ≠
      ![offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] j) ∧
      offDiagFixSet θ L = {offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L} := by
  have hθ0 : 0 < θ := by linarith
  have hL : 0 < L := by linarith
  have hdisc : 4 * (θ - 1) ≤ L := le_of_lt hL1
  have hξ1_gt : 2 < xiPlus θ L :=
    (two_lt_xiPlus_iff hθ0 hL hdisc).mpr (Or.inr ⟨hθ, hdisc⟩)
  have hξ2_gt : 2 < xiMinus θ L :=
    (two_lt_xiMinus_iff hθ0 hL hdisc).mpr ⟨hθ, hL2⟩
  have hξ2_lt_ξ1 : xiMinus θ L < xiPlus θ L := by
    rw [xiMinus_def, xiPlus_def]
    have hsd : 0 < Real.sqrt (L - 4 * (θ - 1)) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hq1 : xiPlus θ L ^ 2 - Real.sqrt L * xiPlus θ L + (θ - 1) = 0 :=
    (quad_xi_eq_zero_iff hL).mpr ⟨hdisc, Or.inl rfl⟩
  have hq2 : xiMinus θ L ^ 2 - Real.sqrt L * xiMinus θ L + (θ - 1) = 0 :=
    (quad_xi_eq_zero_iff hL).mpr ⟨hdisc, Or.inr rfl⟩
  have hmem1 := coordFromXi_mem_offDiagFixSet hθ0 hL hξ1_gt hq1
  have hmem2 := coordFromXi_mem_offDiagFixSet hθ0 hL hξ2_gt hq2
  have ⟨hx1_gt1, hx2_pos, hx2_lt1, hprod12⟩ := coordFromXi_props hξ1_gt
  have ⟨hx3_gt1, hx4_pos, hx4_lt1, hprod34⟩ := coordFromXi_props hξ2_gt
  -- Strict monotonicity of `coordFromXiPlus` on `(2, ∞)` gives `x₃ < x₁` and `x₂ < x₄`.
  have hx3_lt_x1 : offDiagX₃ θ L < offDiagX₁ θ L := by
    change coordFromXiPlus (xiMinus θ L) < coordFromXiPlus (xiPlus θ L)
    rw [coordFromXiPlus_def, coordFromXiPlus_def]
    have hsd_lt : Real.sqrt (xiMinus θ L ^ 2 - 4) < Real.sqrt (xiPlus θ L ^ 2 - 4) :=
      Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    have hpos3 : 0 < (xiMinus θ L + Real.sqrt (xiMinus θ L ^ 2 - 4)) / 2 := by positivity
    nlinarith
  have hx2_lt_x4 : offDiagX₂ θ L < offDiagX₄ θ L := by
    change coordFromXiMinus (xiPlus θ L) < coordFromXiMinus (xiMinus θ L)
    have h_eq : coordFromXiMinus (xiPlus θ L) * coordFromXiPlus (xiPlus θ L) = 1 := by
      linarith [hprod12]
    have h_eq2 : coordFromXiMinus (xiMinus θ L) * coordFromXiPlus (xiMinus θ L) = 1 := by
      linarith [hprod34]
    have h_x3_lt_x1 : coordFromXiPlus (xiMinus θ L) < coordFromXiPlus (xiPlus θ L) := hx3_lt_x1
    nlinarith
  have hpair : Pairwise (fun i j : Fin 4 ↦
      ![offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] i ≠
      ![offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] j) := by
    intro i j hij heq
    have hfst := congrArg Prod.fst heq
    have hx1' : 1 < offDiagX₁ θ L := hx1_gt1
    have hx2' : offDiagX₂ θ L < 1 := hx2_lt1
    have hx3' : 1 < offDiagX₃ θ L := hx3_gt1
    have hx4' : offDiagX₄ θ L < 1 := hx4_lt1
    fin_cases i <;> fin_cases j
    all_goals first | exact hij rfl |
      (dsimp [offDiagP₁, offDiagP₂, offDiagP₃, offDiagP₄] at hfst
       linarith)
  refine ⟨hpair, ?_⟩
  ext ⟨x, y⟩
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hz
    rcases hz with ⟨hpos, hne, hfix⟩
    have ⟨hx, hy⟩ := (mem_posQuad_iff).mp hpos
    rw [offDiag_fixed_iff_rec_and_quad hθ0 hL hx hy hne] at hfix
    have hx_ne1 : x ≠ 1 := by
      intro h; apply hne; rw [hfix.1, h]; norm_num
    have ⟨_, hx_eq⟩ := eq_coordFromXi_of_add_inv hx hx_ne1
    obtain ⟨_, hroot⟩ := (quad_xi_eq_zero_iff hL).mp hfix.2
    have hy_rec : y = 1 / x := hfix.1
    rcases hroot with hξ | hξ
    · rw [hξ] at hx_eq
      rcases hx_eq with h1 | h2
      · left; ext
        · exact h1
        · change y = coordFromXiMinus (xiPlus θ L)
          have hx_val : x = coordFromXiPlus (xiPlus θ L) := h1
          rw [hy_rec, hx_val]
          field_simp [ne_of_gt (by linarith : 0 < coordFromXiPlus (xiPlus θ L))]
          linarith
      · right; left; ext
        · exact h2
        · change y = coordFromXiPlus (xiPlus θ L)
          have hx_val : x = coordFromXiMinus (xiPlus θ L) := h2
          rw [hy_rec, hx_val]
          field_simp [ne_of_gt hx2_pos]
          linarith
    · rw [hξ] at hx_eq
      rcases hx_eq with h3 | h4
      · right; right; left; ext
        · exact h3
        · change y = coordFromXiMinus (xiMinus θ L)
          have hx_val : x = coordFromXiPlus (xiMinus θ L) := h3
          rw [hy_rec, hx_val]
          field_simp [ne_of_gt (by linarith : 0 < coordFromXiPlus (xiMinus θ L))]
          linarith
      · right; right; right; ext
        · exact h4
        · change y = coordFromXiPlus (xiMinus θ L)
          have hx_val : x = coordFromXiMinus (xiMinus θ L) := h4
          rw [hy_rec, hx_val]
          field_simp [ne_of_gt hx4_pos]
          linarith
  · intro hz
    rcases hz with h | h | h | h
    · rw [h]; exact hmem1.1
    · rw [h]; exact hmem1.2
    · rw [h]; exact hmem2.1
    · rw [h]; exact hmem2.2

/-! ### Curve-ordering inequalities and the seven parameter regions `A_{i,j}` -/

/-- The critical parameter value `θ₀ = 9 + 8√2` where `L̂₁(θ)` crosses `(θ + 3)² / 4`. -/
noncomputable def thetaCrit : ℝ :=
  9 + 8 * Real.sqrt 2

theorem thetaCrit_def : thetaCrit = 9 + 8 * Real.sqrt 2 := by
  rfl

theorem seventeen_lt_thetaCrit : 17 < thetaCrit := by
  rw [thetaCrit_def]
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- For all `θ > 17`, `4(θ - 1) < lHat₁ θ`. -/
theorem four_mul_sub_one_lt_lHat₁ {θ : ℝ} (hθ : 17 < θ) : 4 * (θ - 1) < lHat₁ θ := by
  rw [lHat₁_def]
  set s := θ - 17
  have hs : 0 < s := by linarith
  have hθ_eq : θ = s + 17 := by linarith
  rw [hθ_eq]
  have hrad : (s + 17) ^ 2 - 18 * (s + 17) + 17 = s * (s + 16) := by ring
  rw [hrad]
  have hlt : s * Real.sqrt (s * (s + 16)) < s ^ 2 + 40 * s + 352 := by
    have hsq : (s * Real.sqrt (s * (s + 16))) ^ 2 < (s ^ 2 + 40 * s + 352) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hnn1 : 0 ≤ s * Real.sqrt (s * (s + 16)) := by positivity
    have hnn2 : 0 ≤ s ^ 2 + 40 * s + 352 := by positivity
    nlinarith
  linarith

/-- Exact comparison between `lHat₁ θ` and `(θ + 3)² / 4` for `θ > 17`:
- if `17 < θ < 9 + 8√2`, then `(θ + 3)² / 4 < lHat₁ θ`;
- if `θ = 9 + 8√2`, then `lHat₁ θ = (θ + 3)² / 4`;
- if `9 + 8√2 < θ`, then `lHat₁ θ < (θ + 3)² / 4`. -/
theorem lHat₁_sub_parabola_sign {θ : ℝ} (hθ : 17 < θ) :
    (θ < thetaCrit → (θ + 3) ^ 2 / 4 < lHat₁ θ) ∧
    (θ = thetaCrit → lHat₁ θ = (θ + 3) ^ 2 / 4) ∧
    (thetaCrit < θ → lHat₁ θ < (θ + 3) ^ 2 / 4) := by
  set s := θ - 17
  have hs : 0 < s := by linarith
  have hθ_eq : θ = s + 17 := by linarith
  have hrad : θ ^ 2 - 18 * θ + 17 = s * (s + 16) := by rw [hθ_eq]; ring
  have hdiff :
      16 * (lHat₁ θ - (θ + 3) ^ 2 / 4) =
        2 * ((-s ^ 2 - 8 * s + 64) - s * Real.sqrt (s * (s + 16))) := by
    rw [lHat₁_def, hrad, hθ_eq]; ring
  have hsq_diff :
      (-s ^ 2 - 8 * s + 64) ^ 2 - (s * Real.sqrt (s * (s + 16))) ^ 2 =
        -64 * (s ^ 2 + 16 * s - 64) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hcrit_eq : s ^ 2 + 16 * s - 64 = (s + 8) ^ 2 - 128 := by ring
  have h128 : (8 * Real.sqrt 2) ^ 2 = 128 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs8_pos : 0 < s + 8 := by linarith
  have hcrit_s : θ - thetaCrit = (s + 8) - 8 * Real.sqrt 2 := by
    rw [thetaCrit_def, hθ_eq]; ring
  have h8sqrt2_pos : 0 ≤ 8 * Real.sqrt 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hs_lt : s + 8 < 8 * Real.sqrt 2 := by linarith
    have hq_neg : s ^ 2 + 16 * s - 64 < 0 := by nlinarith [hcrit_eq, h128]
    have hpos_lhs : 0 < -s ^ 2 - 8 * s + 64 := by linarith
    have hgt : s * Real.sqrt (s * (s + 16)) < -s ^ 2 - 8 * s + 64 := by
      have hnn : 0 ≤ s * Real.sqrt (s * (s + 16)) := by positivity
      nlinarith [hsq_diff]
    linarith
  · intro heq
    have hs_eq : s + 8 = 8 * Real.sqrt 2 := by linarith
    have hq_zero : s ^ 2 + 16 * s - 64 = 0 := by nlinarith [hcrit_eq, h128]
    have hpos_lhs : 0 < -s ^ 2 - 8 * s + 64 := by linarith
    have hnn : 0 ≤ s * Real.sqrt (s * (s + 16)) := by positivity
    have heq_rt : -s ^ 2 - 8 * s + 64 = s * Real.sqrt (s * (s + 16)) := by nlinarith [hsq_diff]
    linarith
  · intro hgt
    have hs_gt : 8 * Real.sqrt 2 < s + 8 := by linarith
    have hq_pos : 0 < s ^ 2 + 16 * s - 64 := by nlinarith [hcrit_eq, h128]
    have hnn : 0 ≤ s * Real.sqrt (s * (s + 16)) := by positivity
    by_cases hsign : -s ^ 2 - 8 * s + 64 ≤ 0
    · have hrt_pos : 0 < s * Real.sqrt (s * (s + 16)) :=
        mul_pos hs (Real.sqrt_pos.mpr (by positivity))
      linarith
    · push Not at hsign
      have hlt : -s ^ 2 - 8 * s + 64 < s * Real.sqrt (s * (s + 16)) := by nlinarith [hsq_diff]
      linarith

/-- For all `θ > 17`, `(θ + 3)² / 4 < lHat₂ θ`. -/
theorem parabola_lt_lHat₂ {θ : ℝ} (hθ : 17 < θ) : (θ + 3) ^ 2 / 4 < lHat₂ θ := by
  set s := θ - 17
  have hs : 0 < s := by linarith
  have hθ_eq : θ = s + 17 := by linarith
  have hrad : θ ^ 2 - 18 * θ + 17 = s * (s + 16) := by rw [hθ_eq]; ring
  have hdiff :
      16 * (lHat₂ θ - (θ + 3) ^ 2 / 4) =
        2 * (s * Real.sqrt (s * (s + 16)) - (s ^ 2 + 8 * s - 64)) := by
    rw [lHat₂_def, hrad, hθ_eq]; ring
  have hrt_pos : 0 < s * Real.sqrt (s * (s + 16)) :=
    mul_pos hs (Real.sqrt_pos.mpr (by positivity))
  by_cases hsign : s ^ 2 + 8 * s - 64 ≤ 0
  · linarith
  · push Not at hsign
    have hq_pos : 0 < s ^ 2 + 16 * s - 64 := by linarith
    have hsq :
        (s * Real.sqrt (s * (s + 16))) ^ 2 - (s ^ 2 + 8 * s - 64) ^ 2 =
          64 * (s ^ 2 + 16 * s - 64) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hgt : s ^ 2 + 8 * s - 64 < s * Real.sqrt (s * (s + 16)) := by nlinarith
    linarith

/-- Parameter region `A_{1,0}` (1 diagonal fixed point, 0 off-diagonal fixed points). -/
def regionA10 : Set (ℝ × ℝ) :=
  { p | (0 < p.1 ∧ p.1 ≤ 5 ∧ 0 < p.2 ∧ p.2 ≤ (p.1 + 3) ^ 2 / 4) ∨
        (5 < p.1 ∧ 0 < p.2 ∧ p.2 < 4 * (p.1 - 1)) }

/-- Parameter region `A_{1,2}` (1 diagonal, 2 off-diagonal fixed points, including the parabola
boundary `L = (θ + 3)² / 4` for `5 < θ ≤ 17`). -/
def regionA12 : Set (ℝ × ℝ) :=
  { p | (0 < p.1 ∧ p.1 ≤ 5 ∧ (p.1 + 3) ^ 2 / 4 < p.2) ∨
        (5 < p.1 ∧ p.1 ≤ 17 ∧ (p.1 + 3) ^ 2 / 4 ≤ p.2) ∨
        (17 < p.1 ∧ p.1 < thetaCrit ∧ (p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ p.2 < lHat₁ p.1) ∨
        (17 < p.1 ∧ lHat₂ p.1 < p.2) ∨
        (5 < p.1 ∧ p.2 = 4 * (p.1 - 1)) }

/-- Parameter region `A_{2,2}` (2 diagonal, 2 off-diagonal fixed points, including the crossing
point `θ = 9 + 8√2, L = L̂₁(θ) = (θ + 3)² / 4`). -/
def regionA22 : Set (ℝ × ℝ) :=
  { p | (17 < p.1 ∧ p.2 = lHat₂ p.1) ∨
        (17 < p.1 ∧ p.1 ≤ thetaCrit ∧ p.2 = lHat₁ p.1) }

/-- Parameter region `A_{1,4}` (1 diagonal, 4 off-diagonal fixed points). -/
def regionA14 : Set (ℝ × ℝ) :=
  { p | (5 < p.1 ∧ p.1 ≤ thetaCrit ∧ 4 * (p.1 - 1) < p.2 ∧ p.2 < (p.1 + 3) ^ 2 / 4) ∨
        (thetaCrit < p.1 ∧ 4 * (p.1 - 1) < p.2 ∧ p.2 < lHat₁ p.1) }

/-- Parameter region `A_{3,2}` (3 diagonal, 2 off-diagonal fixed points, including the parabola
boundary `L = (θ + 3)² / 4` for `θ > 9 + 8√2`). -/
def regionA32 : Set (ℝ × ℝ) :=
  { p | (17 < p.1 ∧ p.1 ≤ thetaCrit ∧ lHat₁ p.1 < p.2 ∧ p.2 < lHat₂ p.1) ∨
        (thetaCrit < p.1 ∧ (p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ p.2 < lHat₂ p.1) }

/-- Parameter region `A_{2,4}` (2 diagonal, 4 off-diagonal fixed points). -/
def regionA24 : Set (ℝ × ℝ) :=
  { p | thetaCrit < p.1 ∧ p.2 = lHat₁ p.1 }

/-- Parameter region `A_{3,4}` (3 diagonal, 4 off-diagonal fixed points). -/
def regionA34 : Set (ℝ × ℝ) :=
  { p | thetaCrit < p.1 ∧ lHat₁ p.1 < p.2 ∧ p.2 < (p.1 + 3) ^ 2 / 4 }

@[simp, grind =]
theorem mem_regionA10_iff {p : ℝ × ℝ} :
    p ∈ regionA10 ↔
      (0 < p.1 ∧ p.1 ≤ 5 ∧ 0 < p.2 ∧ p.2 ≤ (p.1 + 3) ^ 2 / 4) ∨
        (5 < p.1 ∧ 0 < p.2 ∧ p.2 < 4 * (p.1 - 1)) := by
  rfl

@[simp, grind =]
theorem mem_regionA12_iff {p : ℝ × ℝ} :
    p ∈ regionA12 ↔
      (0 < p.1 ∧ p.1 ≤ 5 ∧ (p.1 + 3) ^ 2 / 4 < p.2) ∨
        (5 < p.1 ∧ p.1 ≤ 17 ∧ (p.1 + 3) ^ 2 / 4 ≤ p.2) ∨
        (17 < p.1 ∧ p.1 < thetaCrit ∧ (p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ p.2 < lHat₁ p.1) ∨
        (17 < p.1 ∧ lHat₂ p.1 < p.2) ∨
        (5 < p.1 ∧ p.2 = 4 * (p.1 - 1)) := by
  rfl

@[simp, grind =]
theorem mem_regionA22_iff {p : ℝ × ℝ} :
    p ∈ regionA22 ↔
      (17 < p.1 ∧ p.2 = lHat₂ p.1) ∨
        (17 < p.1 ∧ p.1 ≤ thetaCrit ∧ p.2 = lHat₁ p.1) := by
  rfl

@[simp, grind =]
theorem mem_regionA14_iff {p : ℝ × ℝ} :
    p ∈ regionA14 ↔
      (5 < p.1 ∧ p.1 ≤ thetaCrit ∧ 4 * (p.1 - 1) < p.2 ∧ p.2 < (p.1 + 3) ^ 2 / 4) ∨
        (thetaCrit < p.1 ∧ 4 * (p.1 - 1) < p.2 ∧ p.2 < lHat₁ p.1) := by
  rfl

@[simp, grind =]
theorem mem_regionA32_iff {p : ℝ × ℝ} :
    p ∈ regionA32 ↔
      (17 < p.1 ∧ p.1 ≤ thetaCrit ∧ lHat₁ p.1 < p.2 ∧ p.2 < lHat₂ p.1) ∨
        (thetaCrit < p.1 ∧ (p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ p.2 < lHat₂ p.1) := by
  rfl

@[simp, grind =]
theorem mem_regionA24_iff {p : ℝ × ℝ} :
    p ∈ regionA24 ↔ thetaCrit < p.1 ∧ p.2 = lHat₁ p.1 := by
  rfl

@[simp, grind =]
theorem mem_regionA34_iff {p : ℝ × ℝ} :
    p ∈ regionA34 ↔ thetaCrit < p.1 ∧ lHat₁ p.1 < p.2 ∧ p.2 < (p.1 + 3) ^ 2 / 4 := by
  rfl

/-- Every positive parameter pair `(θ, L) ∈ PosQuad` belongs to at least one of the seven
regions `A_{1,0}, A_{1,2}, A_{2,2}, A_{1,4}, A_{3,2}, A_{2,4}, A_{3,4}`. -/
theorem posQuad_subset_union_regions {p : ℝ × ℝ} (hp : p ∈ PosQuad) :
    p ∈ regionA10 ∨ p ∈ regionA12 ∨ p ∈ regionA22 ∨ p ∈ regionA14 ∨
      p ∈ regionA32 ∨ p ∈ regionA24 ∨ p ∈ regionA34 := by
  rcases p with ⟨θ, L⟩
  obtain ⟨hθ, hL⟩ := (mem_posQuad_iff).mp hp
  by_cases h5 : θ ≤ 5
  · by_cases hP : L ≤ (θ + 3) ^ 2 / 4
    · exact Or.inl (Or.inl ⟨hθ, h5, hL, hP⟩)
    · push Not at hP
      exact Or.inr (Or.inl (Or.inl ⟨hθ, h5, hP⟩))
  · push Not at h5
    by_cases h17 : θ ≤ 17
    · rcases lt_trichotomy L (4 * (θ - 1)) with hltQ | heqQ | hgtQ
      · exact Or.inl (Or.inr ⟨h5, hL, hltQ⟩)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, heqQ⟩)))))
      · by_cases hP : L < (θ + 3) ^ 2 / 4
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl
            ⟨h5, le_trans h17 (le_of_lt seventeen_lt_thetaCrit), hgtQ, hP⟩))))
        · push Not at hP
          exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h5, h17, hP⟩)))
    · push Not at h17
      have hQ_lt_L1 : 4 * (θ - 1) < lHat₁ θ := four_mul_sub_one_lt_lHat₁ h17
      have hL1_lt_L2 : lHat₁ θ < lHat₂ θ := lHat₁_lt_lHat₂ h17
      have hP_lt_L2 : (θ + 3) ^ 2 / 4 < lHat₂ θ := parabola_lt_lHat₂ h17
      have hsign := lHat₁_sub_parabola_sign h17
      rcases lt_trichotomy L (4 * (θ - 1)) with hltQ | heqQ | hgtQ
      · exact Or.inl (Or.inr ⟨h5, hL, hltQ⟩)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, heqQ⟩)))))
      · rcases lt_trichotomy θ thetaCrit with hltC | heqC | hgtC
        · have hP_lt_L1 := hsign.1 hltC
          by_cases hltP : L < (θ + 3) ^ 2 / 4
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h5, le_of_lt hltC, hgtQ, hltP⟩))))
          · push Not at hltP
            rcases lt_trichotomy L (lHat₁ θ) with hlt1 | heq1 | hgt1
            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨h17, hltC, hltP, hlt1⟩))))
            · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h17, le_of_lt hltC, heq1⟩)))
            · rcases lt_trichotomy L (lHat₂ θ) with hlt2 | heq2 | hgt2
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (Or.inl ⟨h17, le_of_lt hltC, hgt1, hlt2⟩)))))
              · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h17, heq2⟩)))
              · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h17, hgt2⟩)))))
        · have hP_eq_L1 := hsign.2.1 heqC
          rcases lt_trichotomy L (lHat₁ θ) with hlt1 | heq1 | hgt1
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h5, le_of_eq heqC, hgtQ, by linarith⟩))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h17, le_of_eq heqC, heq1⟩)))
          · rcases lt_trichotomy L (lHat₂ θ) with hlt2 | heq2 | hgt2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (Or.inl ⟨h17, le_of_eq heqC, hgt1, hlt2⟩)))))
            · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h17, heq2⟩)))
            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h17, hgt2⟩)))))
        · have hL1_lt_P := hsign.2.2 hgtC
          rcases lt_trichotomy L (lHat₁ θ) with hlt1 | heq1 | hgt1
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hgtC, hgtQ, hlt1⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hgtC, heq1⟩)))))
          · by_cases hltP : L < (θ + 3) ^ 2 / 4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hgtC, hgt1, hltP⟩)))))
            · push Not at hltP
              rcases lt_trichotomy L (lHat₂ θ) with hlt2 | heq2 | hgt2
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hgtC, hltP, hlt2⟩)))))
              · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h17, heq2⟩)))
              · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h17, hgt2⟩)))))

/-- Every point in each of the seven regions lies in `PosQuad`. -/
theorem regionA10_subset_posQuad : regionA10 ⊆ PosQuad := by
  rintro ⟨θ, L⟩ (⟨hθ, _, hL, _⟩ | ⟨h5, hL, _⟩) <;>
    exact (mem_posQuad_iff).mpr ⟨by linarith, hL⟩

theorem regionA12_subset_posQuad : regionA12 ⊆ PosQuad := by
  rintro ⟨θ, L⟩ (⟨hθ, _, hP⟩ | ⟨h5, _, hP⟩ | ⟨h17, _, hP, _⟩ | ⟨h17, hL2⟩ | ⟨h5, hQ⟩) <;>
    rw [mem_posQuad_iff]
  · exact ⟨hθ, lt_of_le_of_lt (by positivity) hP⟩
  · have hposP : 0 < (θ + 3) ^ 2 / 4 := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
    exact ⟨by linarith, lt_of_lt_of_le hposP hP⟩
  · have hposP : 0 < (θ + 3) ^ 2 / 4 := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
    exact ⟨by linarith, lt_of_lt_of_le hposP hP⟩
  · exact ⟨by linarith, lt_trans (lt_trans (lHat₁_pos h17) (lHat₁_lt_lHat₂ h17)) hL2⟩
  · exact ⟨by linarith, by linarith⟩

theorem regionA22_subset_posQuad : regionA22 ⊆ PosQuad := by
  rintro ⟨θ, L⟩ (⟨h17, hL2⟩ | ⟨h17, _, hL1⟩) <;> rw [mem_posQuad_iff]
  · exact ⟨by linarith, by rw [hL2]; exact lt_trans (lHat₁_pos h17) (lHat₁_lt_lHat₂ h17)⟩
  · exact ⟨by linarith, by rw [hL1]; exact lHat₁_pos h17⟩

theorem regionA14_subset_posQuad : regionA14 ⊆ PosQuad := by
  rintro ⟨θ, L⟩ (⟨h5, _, hQ, _⟩ | ⟨hC, hQ, _⟩) <;> rw [mem_posQuad_iff]
  · exact ⟨by linarith, by linarith⟩
  · have := seventeen_lt_thetaCrit
    exact ⟨by linarith, by linarith⟩

theorem regionA32_subset_posQuad : regionA32 ⊆ PosQuad := by
  rintro ⟨θ, L⟩ (⟨h17, _, hL1, _⟩ | ⟨hC, hP, _⟩) <;> rw [mem_posQuad_iff]
  · exact ⟨by linarith, lt_trans (lHat₁_pos h17) hL1⟩
  · have := seventeen_lt_thetaCrit
    have hposP : 0 < (θ + 3) ^ 2 / 4 := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
    exact ⟨by linarith, lt_of_lt_of_le hposP hP⟩

theorem regionA24_subset_posQuad : regionA24 ⊆ PosQuad := by
  rintro ⟨θ, L⟩ ⟨hC, hL1⟩
  have h17 : 17 < θ := lt_trans seventeen_lt_thetaCrit hC
  exact (mem_posQuad_iff).mpr ⟨by linarith, by rw [hL1]; exact lHat₁_pos h17⟩

theorem regionA34_subset_posQuad : regionA34 ⊆ PosQuad := by
  rintro ⟨θ, L⟩ ⟨hC, hL1, _⟩
  have h17 : 17 < θ := lt_trans seventeen_lt_thetaCrit hC
  exact (mem_posQuad_iff).mpr ⟨by linarith, lt_trans (lHat₁_pos h17) hL1⟩

/-- Diagonal and off-diagonal regime inequalities for `regionA10`. -/
theorem regionA10_regimes {θ L : ℝ} (hp : (θ, L) ∈ regionA10) :
    (0 < θ ∧ 0 < L) ∧
      (θ ≤ 17 ∨ (17 < θ ∧ (L < lHat₁ θ ∨ lHat₂ θ < L))) ∧
      ((θ ≤ 5 ∧ L ≤ (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L < 4 * (θ - 1))) := by
  obtain ⟨hθ, hL⟩ := (mem_posQuad_iff).mp (regionA10_subset_posQuad hp)
  dsimp only at hθ hL
  refine ⟨⟨hθ, hL⟩, ?_, ?_⟩
  · rcases hp with ⟨_, h5, _, _⟩ | ⟨_, _, hQ⟩
    · exact Or.inl (by linarith)
    · by_cases h17 : θ ≤ 17
      · exact Or.inl h17
      · push Not at h17
        exact Or.inr ⟨h17, Or.inl (lt_trans hQ (four_mul_sub_one_lt_lHat₁ h17))⟩
  · rcases hp with ⟨_, h5, _, hP⟩ | ⟨h5, _, hQ⟩
    · exact Or.inl ⟨h5, hP⟩
    · exact Or.inr ⟨h5, hQ⟩

/-- Diagonal and off-diagonal regime inequalities for `regionA12`. -/
theorem regionA12_regimes {θ L : ℝ} (hp : (θ, L) ∈ regionA12) :
    (0 < θ ∧ 0 < L) ∧
      (θ ≤ 17 ∨ (17 < θ ∧ (L < lHat₁ θ ∨ lHat₂ θ < L))) ∧
      ((θ + 3) ^ 2 / 4 < L ∨ (5 < θ ∧ L = (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L = 4 * (θ - 1))) := by
  obtain ⟨hθ, hL⟩ := (mem_posQuad_iff).mp (regionA12_subset_posQuad hp)
  dsimp only at hθ hL
  refine ⟨⟨hθ, hL⟩, ?_, ?_⟩
  · rcases hp with ⟨_, h5, _⟩ | ⟨_, h17, _⟩ | ⟨h17, _, _, hL1⟩ | ⟨h17, hL2⟩ | ⟨_, hQ⟩
    · exact Or.inl (by linarith)
    · exact Or.inl h17
    · exact Or.inr ⟨h17, Or.inl hL1⟩
    · exact Or.inr ⟨h17, Or.inr hL2⟩
    · by_cases h17 : θ ≤ 17
      · exact Or.inl h17
      · push Not at h17
        dsimp only at hQ
        exact Or.inr ⟨h17, Or.inl (by rw [hQ]; exact four_mul_sub_one_lt_lHat₁ h17)⟩
  · rcases hp with ⟨_, _, hP⟩ | ⟨h5, _, hP⟩ | ⟨h17, _, hP, _⟩ | ⟨h17, hL2⟩ | ⟨h5, hQ⟩
    · exact Or.inl hP
    · rcases eq_or_lt_of_le hP with heq | hlt
      · exact Or.inr (Or.inl ⟨h5, heq.symm⟩)
      · exact Or.inl hlt
    · rcases eq_or_lt_of_le hP with heq | hlt
      · exact Or.inr (Or.inl ⟨by linarith, heq.symm⟩)
      · exact Or.inl hlt
    · exact Or.inl (lt_trans (parabola_lt_lHat₂ h17) hL2)
    · exact Or.inr (Or.inr ⟨h5, hQ⟩)

/-- Diagonal and off-diagonal regime inequalities for `regionA22`. -/
theorem regionA22_regimes {θ L : ℝ} (hp : (θ, L) ∈ regionA22) :
    (17 < θ ∧ 0 < L) ∧
      (L = lHat₁ θ ∨ L = lHat₂ θ) ∧
      ((θ + 3) ^ 2 / 4 < L ∨ (5 < θ ∧ L = (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L = 4 * (θ - 1))) := by
  obtain ⟨_, hL⟩ := (mem_posQuad_iff).mp (regionA22_subset_posQuad hp)
  dsimp only at hL
  rcases hp with ⟨h17, hL2⟩ | ⟨h17, hC, hL1⟩
  · dsimp only at h17 hL2
    refine ⟨⟨h17, hL⟩, Or.inr hL2, ?_⟩
    rw [hL2]; exact Or.inl (parabola_lt_lHat₂ h17)
  · dsimp only at h17 hC hL1
    refine ⟨⟨h17, hL⟩, Or.inl hL1, ?_⟩
    rw [hL1]
    rcases eq_or_lt_of_le hC with heq | hlt
    · exact Or.inr (Or.inl ⟨by linarith, (lHat₁_sub_parabola_sign h17).2.1 heq⟩)
    · exact Or.inl ((lHat₁_sub_parabola_sign h17).1 hlt)

/-- Diagonal and off-diagonal regime inequalities for `regionA14`. -/
theorem regionA14_regimes {θ L : ℝ} (hp : (θ, L) ∈ regionA14) :
    (0 < θ ∧ 0 < L) ∧
      (θ ≤ 17 ∨ (17 < θ ∧ (L < lHat₁ θ ∨ lHat₂ θ < L))) ∧
      (5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4) := by
  obtain ⟨hθ, hL⟩ := (mem_posQuad_iff).mp (regionA14_subset_posQuad hp)
  dsimp only at hθ hL
  refine ⟨⟨hθ, hL⟩, ?_, ?_⟩
  · rcases hp with ⟨_, hC, _, hP⟩ | ⟨hC, _, hL1⟩
    · by_cases h17 : θ ≤ 17
      · exact Or.inl h17
      · push Not at h17
        have hP_le : (θ + 3) ^ 2 / 4 ≤ lHat₁ θ := by
          rcases eq_or_lt_of_le hC with heq | hlt
          · exact le_of_eq ((lHat₁_sub_parabola_sign h17).2.1 heq).symm
          · exact le_of_lt ((lHat₁_sub_parabola_sign h17).1 hlt)
        exact Or.inr ⟨h17, Or.inl (lt_of_lt_of_le hP hP_le)⟩
    · have h17 : 17 < θ := lt_trans seventeen_lt_thetaCrit hC
      exact Or.inr ⟨h17, Or.inl hL1⟩
  · rcases hp with ⟨h5, _, hQ, hP⟩ | ⟨hC, hQ, hL1⟩
    · exact ⟨h5, hQ, hP⟩
    · have h17 : 17 < θ := lt_trans seventeen_lt_thetaCrit hC
      exact ⟨by linarith, hQ, lt_trans hL1 ((lHat₁_sub_parabola_sign h17).2.2 hC)⟩

/-- Diagonal and off-diagonal regime inequalities for `regionA32`. -/
theorem regionA32_regimes {θ L : ℝ} (hp : (θ, L) ∈ regionA32) :
    (17 < θ ∧ 0 < L) ∧
      (lHat₁ θ < L ∧ L < lHat₂ θ) ∧
      ((θ + 3) ^ 2 / 4 < L ∨ (5 < θ ∧ L = (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L = 4 * (θ - 1))) := by
  obtain ⟨_, hL⟩ := (mem_posQuad_iff).mp (regionA32_subset_posQuad hp)
  dsimp only at hL
  have ⟨h17, hL1, hL2⟩ : 17 < θ ∧ lHat₁ θ < L ∧ L < lHat₂ θ := by
    rcases hp with ⟨h17, _, hL1, hL2⟩ | ⟨hC, hP, hL2⟩
    · exact ⟨h17, hL1, hL2⟩
    · have h17 : 17 < θ := lt_trans seventeen_lt_thetaCrit hC
      exact ⟨h17, lt_of_lt_of_le ((lHat₁_sub_parabola_sign h17).2.2 hC) hP, hL2⟩
  refine ⟨⟨h17, hL⟩, ⟨hL1, hL2⟩, ?_⟩
  rcases hp with ⟨_, hC, hL1', _⟩ | ⟨_, hP, _⟩
  · have hP_le : (θ + 3) ^ 2 / 4 ≤ lHat₁ θ := by
      rcases eq_or_lt_of_le hC with heq | hlt
      · exact le_of_eq ((lHat₁_sub_parabola_sign h17).2.1 heq).symm
      · exact le_of_lt ((lHat₁_sub_parabola_sign h17).1 hlt)
    exact Or.inl (lt_of_le_of_lt hP_le hL1')
  · rcases eq_or_lt_of_le hP with heq | hlt
    · exact Or.inr (Or.inl ⟨by linarith, heq.symm⟩)
    · exact Or.inl hlt

/-- Diagonal and off-diagonal regime inequalities for `regionA24`. -/
theorem regionA24_regimes {θ L : ℝ} (hp : (θ, L) ∈ regionA24) :
    (17 < θ ∧ 0 < L) ∧
      L = lHat₁ θ ∧
      (5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4) := by
  obtain ⟨hC, hL1⟩ := hp
  dsimp only at hC hL1
  have h17 : 17 < θ := lt_trans seventeen_lt_thetaCrit hC
  refine ⟨⟨h17, by rw [hL1]; exact lHat₁_pos h17⟩, hL1, by linarith, ?_, ?_⟩
  · rw [hL1]; exact four_mul_sub_one_lt_lHat₁ h17
  · rw [hL1]; exact (lHat₁_sub_parabola_sign h17).2.2 hC

/-- Diagonal and off-diagonal regime inequalities for `regionA34`. -/
theorem regionA34_regimes {θ L : ℝ} (hp : (θ, L) ∈ regionA34) :
    (17 < θ ∧ 0 < L) ∧
      (lHat₁ θ < L ∧ L < lHat₂ θ) ∧
      (5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4) := by
  obtain ⟨hC, hL1, hP⟩ := hp
  dsimp only at hC hL1 hP
  have h17 : 17 < θ := lt_trans seventeen_lt_thetaCrit hC
  exact ⟨⟨h17, lt_trans (lHat₁_pos h17) hL1⟩, ⟨hL1, lt_trans hP (parabola_lt_lHat₂ h17)⟩,
    by linarith, lt_trans (four_mul_sub_one_lt_lHat₁ h17) hL1, hP⟩

private def regionDiagClass : Fin 7 → ℕ :=
  ![1, 1, 2, 1, 3, 2, 3]

private def regionOffClass : Fin 7 → ℕ :=
  ![0, 2, 2, 4, 2, 4, 4]

private theorem regime_index_unique {θ L : ℝ} (i j : Fin 7)
    (hi : (θ, L) ∈
      ![regionA10, regionA12, regionA22, regionA14, regionA32, regionA24, regionA34] i)
    (hj : (θ, L) ∈
      ![regionA10, regionA12, regionA22, regionA14, regionA32, regionA24, regionA34] j) :
    i = j := by
  have hdiag : ∀ k : Fin 7,
      (θ, L) ∈ ![regionA10, regionA12, regionA22, regionA14, regionA32, regionA24, regionA34] k →
      (regionDiagClass k = 1 → θ ≤ 17 ∨ (17 < θ ∧ (L < lHat₁ θ ∨ lHat₂ θ < L))) ∧
      (regionDiagClass k = 2 → 17 < θ ∧ (L = lHat₁ θ ∨ L = lHat₂ θ)) ∧
      (regionDiagClass k = 3 → 17 < θ ∧ lHat₁ θ < L ∧ L < lHat₂ θ) := by
    intro k hk
    fin_cases k
    · exact ⟨fun _ ↦ (regionA10_regimes hk).2.1, by simp [regionDiagClass],
        by simp [regionDiagClass]⟩
    · exact ⟨fun _ ↦ (regionA12_regimes hk).2.1, by simp [regionDiagClass],
        by simp [regionDiagClass]⟩
    · exact ⟨by simp [regionDiagClass],
        fun _ ↦ ⟨(regionA22_regimes hk).1.1, (regionA22_regimes hk).2.1⟩,
        by simp [regionDiagClass]⟩
    · exact ⟨fun _ ↦ (regionA14_regimes hk).2.1, by simp [regionDiagClass],
        by simp [regionDiagClass]⟩
    · exact ⟨by simp [regionDiagClass], by simp [regionDiagClass],
        fun _ ↦ ⟨(regionA32_regimes hk).1.1, (regionA32_regimes hk).2.1⟩⟩
    · exact ⟨by simp [regionDiagClass],
        fun _ ↦ ⟨(regionA24_regimes hk).1.1, Or.inl (regionA24_regimes hk).2.1⟩,
        by simp [regionDiagClass]⟩
    · exact ⟨by simp [regionDiagClass], by simp [regionDiagClass],
        fun _ ↦ ⟨(regionA34_regimes hk).1.1, (regionA34_regimes hk).2.1⟩⟩
  have hoff : ∀ k : Fin 7,
      (θ, L) ∈ ![regionA10, regionA12, regionA22, regionA14, regionA32, regionA24, regionA34] k →
      (regionOffClass k = 0 →
        (θ ≤ 5 ∧ L ≤ (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L < 4 * (θ - 1))) ∧
      (regionOffClass k = 2 →
        (θ + 3) ^ 2 / 4 < L ∨ (5 < θ ∧ L = (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L = 4 * (θ - 1))) ∧
      (regionOffClass k = 4 →
        5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4) := by
    intro k hk
    fin_cases k
    · exact ⟨fun _ ↦ (regionA10_regimes hk).2.2, by simp [regionOffClass],
        by simp [regionOffClass]⟩
    · exact ⟨by simp [regionOffClass], fun _ ↦ (regionA12_regimes hk).2.2,
        by simp [regionOffClass]⟩
    · exact ⟨by simp [regionOffClass], fun _ ↦ (regionA22_regimes hk).2.2,
        by simp [regionOffClass]⟩
    · exact ⟨by simp [regionOffClass], by simp [regionOffClass],
        fun _ ↦ (regionA14_regimes hk).2.2⟩
    · exact ⟨by simp [regionOffClass], fun _ ↦ (regionA32_regimes hk).2.2,
        by simp [regionOffClass]⟩
    · exact ⟨by simp [regionOffClass], by simp [regionOffClass],
        fun _ ↦ (regionA24_regimes hk).2.2⟩
    · exact ⟨by simp [regionOffClass], by simp [regionOffClass],
        fun _ ↦ (regionA34_regimes hk).2.2⟩
  have hd_eq : regionDiagClass i = regionDiagClass j := by
    have hdi := hdiag i hi
    have hdj := hdiag j hj
    have h12 :
        (θ ≤ 17 ∨ (17 < θ ∧ (L < lHat₁ θ ∨ lHat₂ θ < L))) →
        (17 < θ ∧ (L = lHat₁ θ ∨ L = lHat₂ θ)) → False := by
      rintro (hle | ⟨h17, h1 | h2⟩) ⟨_, rfl | rfl⟩
      · linarith
      · linarith
      · linarith
      · linarith [lHat₁_lt_lHat₂ h17]
      · linarith [lHat₁_lt_lHat₂ h17]
      · linarith
    have h13 :
        (θ ≤ 17 ∨ (17 < θ ∧ (L < lHat₁ θ ∨ lHat₂ θ < L))) →
        (17 < θ ∧ lHat₁ θ < L ∧ L < lHat₂ θ) → False := by
      rintro (hle | ⟨_, h1 | h2⟩) ⟨_, hL1, hL2⟩ <;> linarith
    have h23 :
        (17 < θ ∧ (L = lHat₁ θ ∨ L = lHat₂ θ)) →
        (17 < θ ∧ lHat₁ θ < L ∧ L < lHat₂ θ) → False := by
      rintro ⟨_, rfl | rfl⟩ ⟨_, hL1, hL2⟩ <;> linarith
    have hci : regionDiagClass i = 1 ∨ regionDiagClass i = 2 ∨ regionDiagClass i = 3 := by
      fin_cases i <;> decide
    have hcj : regionDiagClass j = 1 ∨ regionDiagClass j = 2 ∨ regionDiagClass j = 3 := by
      fin_cases j <;> decide
    rcases hci with h1 | h1 | h1 <;> rcases hcj with h2 | h2 | h2
    · rw [h1, h2]
    · exact absurd (hdj.2.1 h2) (h12 (hdi.1 h1))
    · exact absurd (hdj.2.2 h2) (h13 (hdi.1 h1))
    · exact absurd (hdi.2.1 h1) (h12 (hdj.1 h2))
    · rw [h1, h2]
    · exact absurd (hdj.2.2 h2) (h23 (hdi.2.1 h1))
    · exact absurd (hdi.2.2 h1) (h13 (hdj.1 h2))
    · exact absurd (hdi.2.2 h1) (h23 (hdj.2.1 h2))
    · rw [h1, h2]
  have ho_eq : regionOffClass i = regionOffClass j := by
    have hoi := hoff i hi
    have hoj := hoff j hj
    have hsq : 4 * (θ - 1) ≤ (θ + 3) ^ 2 / 4 := by nlinarith [sq_nonneg (θ - 5)]
    have h02 :
        ((θ ≤ 5 ∧ L ≤ (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L < 4 * (θ - 1))) →
        ((θ + 3) ^ 2 / 4 < L ∨ (5 < θ ∧ L = (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L = 4 * (θ - 1))) →
        False := by
      rintro (⟨h5, hP⟩ | ⟨h5, hQ⟩) (hP' | ⟨h5', hP'⟩ | ⟨h5', hQ'⟩) <;> linarith
    have h04 :
        ((θ ≤ 5 ∧ L ≤ (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L < 4 * (θ - 1))) →
        (5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4) → False := by
      rintro (⟨h5, _⟩ | ⟨_, hQ⟩) ⟨h5', hQ', _⟩ <;> linarith
    have h24 :
        ((θ + 3) ^ 2 / 4 < L ∨ (5 < θ ∧ L = (θ + 3) ^ 2 / 4) ∨ (5 < θ ∧ L = 4 * (θ - 1))) →
        (5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4) → False := by
      rintro (hP' | ⟨_, hP'⟩ | ⟨_, hQ'⟩) ⟨_, hQ, hP⟩ <;> linarith
    have hci : regionOffClass i = 0 ∨ regionOffClass i = 2 ∨ regionOffClass i = 4 := by
      fin_cases i <;> decide
    have hcj : regionOffClass j = 0 ∨ regionOffClass j = 2 ∨ regionOffClass j = 4 := by
      fin_cases j <;> decide
    rcases hci with h1 | h1 | h1 <;> rcases hcj with h2 | h2 | h2
    · rw [h1, h2]
    · exact absurd (hoj.2.1 h2) (h02 (hoi.1 h1))
    · exact absurd (hoj.2.2 h2) (h04 (hoi.1 h1))
    · exact absurd (hoi.2.1 h1) (h02 (hoj.1 h2))
    · rw [h1, h2]
    · exact absurd (hoj.2.2 h2) (h24 (hoi.2.1 h1))
    · exact absurd (hoi.2.2 h1) (h04 (hoj.1 h2))
    · exact absurd (hoi.2.2 h1) (h24 (hoj.2.1 h2))
    · rw [h1, h2]
  fin_cases i <;> fin_cases j <;> simp_all [regionDiagClass, regionOffClass]

/-- The seven parameter regions `A_{1,0}, A_{1,2}, A_{2,2}, A_{1,4}, A_{3,2}, A_{2,4}, A_{3,4}`
are pairwise disjoint. -/
theorem regions_pairwise_disjoint :
    Pairwise (fun i j : Fin 7 ↦
      Disjoint
        (![regionA10, regionA12, regionA22, regionA14, regionA32, regionA24, regionA34] i)
        (![regionA10, regionA12, regionA22, regionA14, regionA32, regionA24, regionA34] j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro ⟨θ, L⟩ hi hj
  exact hij (regime_index_unique i j hi hj)

end

end Papers.arxiv_2412_06443
