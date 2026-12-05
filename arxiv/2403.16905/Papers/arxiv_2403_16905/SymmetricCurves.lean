module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Properties of some dynamical systems for three collapsing inelastic particles",
   arXiv:2403.16905, https://arxiv.org/abs/2403.16905, DOI:
   https://doi.org/10.1016/j.physd.2024.134477. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_16905.ReducedMappings
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
/-!
# Symmetric `(x, w)` System, Hyperbola Branch, and Crunodal Cubic Geometry
Section 4.1 and Appendix B (B.1–B.3) of Théophile Dolmaire and Juan J. L. Velázquez, *Properties
of some dynamical systems for three collapsing inelastic particles* (`arXiv:2403.16905v1`), proved
under standard Lean axioms. In Appendix B.3 (`Article_formel.tex:1596`), `-436 r² x` is a misprint
for `-432 r² x` (`erratum_appendixB3_factor_counterexample`, `cubicLineCritPoly_factor`).
-/
public section
namespace Papers.arxiv_2403_16905
private theorem hasDerivAt_cubic_poly (a₃ a₂ a₁ a₀ x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀)
      (3 * a₃ * x ^ 2 + 2 * a₂ * x + a₁) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ a₃ * z ^ 3) (3 * a₃ * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul a₃ using 1; ring
  have h2 : HasDerivAt (fun z : ℝ ↦ a₂ * z ^ 2) (2 * a₂ * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul a₂ using 1; ring
  simpa using ((h1.add h2).add (by simpa using (hasDerivAt_id x).const_mul a₁)).add_const a₀
private theorem deriv_cubic_eq {f : ℝ → ℝ} {a₃ a₂ a₁ a₀ x d : ℝ}
    (hf : ∀ z, f z = a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀)
    (hd : 3 * a₃ * x ^ 2 + 2 * a₂ * x + a₁ = d) : deriv f x = d := by
  rw [funext hf, (hasDerivAt_cubic_poly a₃ a₂ a₁ a₀ x).deriv, hd]
/-- Auxiliary symmetric variable `w = 1 - √(1 - 2 b y)`. -/
noncomputable def symmW (b y : ℝ) : ℝ := 1 - Real.sqrt (1 - 2 * b * y)
theorem symmW_def : symmW = fun b y ↦ 1 - Real.sqrt (1 - 2 * b * y) := by rfl
theorem symmW_eq (b y : ℝ) : symmW b y = 1 - Real.sqrt (1 - 2 * b * y) := by rfl
@[simp, grind =] theorem symmW_zero (b : ℝ) : symmW b 0 = 0 := by simp [symmW]
/-- Inverse symmetric coordinate map `y = (2 w - w²) / (2 b)`. -/
noncomputable def symmY (b w : ℝ) : ℝ := (2 * w - w ^ 2) / (2 * b)
theorem symmY_def : symmY = fun b w ↦ (2 * w - w ^ 2) / (2 * b) := by rfl
theorem symmY_eq (b w : ℝ) : symmY b w = (2 * w - w ^ 2) / (2 * b) := by rfl
@[simp, grind =] theorem symmY_zero (b : ℝ) : symmY b 0 = 0 := by simp [symmY]
@[simp, grind =] theorem symmY_one (b : ℝ) : symmY b 1 = 1 / (2 * b) := by rw [symmY_eq]; norm_num
/-- Left inverse identity `symmY b (symmW b y) = y` where `1 - 2 b y ≥ 0`. -/
theorem symmY_symmW {b y : ℝ} (hb : b ≠ 0) (hy : 0 ≤ 1 - 2 * b * y) :
    symmY b (symmW b y) = y := by
  rw [symmY_eq, symmW_eq]; field_simp [hb]; linear_combination -(Real.sq_sqrt hy)
/-- Right inverse identity `symmW b (symmY b w) = w` for `w ≤ 1`. -/
theorem symmW_symmY {b w : ℝ} (hb : b ≠ 0) (hw : w ≤ 1) : symmW b (symmY b w) = w := by
  rw [symmW_eq, symmY_eq, show 1 - 2 * b * ((2 * w - w ^ 2) / (2 * b)) = (1 - w) ^ 2 by
    field_simp [hb]; ring, Real.sqrt_sq (sub_nonneg.mpr hw)]; ring
/-- Bijection `symmW b` between `[0, 1 / (2 b)]` and `[0, 1]` when `b > 0`. -/
theorem bijOn_symmW_Icc {b : ℝ} (hb : 0 < b) :
    Set.BijOn (symmW b) (Set.Icc 0 (1 / (2 * b))) (Set.Icc 0 1) := by
  have hrad : ∀ y ∈ Set.Icc 0 (1 / (2 * b)), 0 ≤ 1 - 2 * b * y := fun y hy ↦ by
    linarith [mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ 2 * b),
      show 2 * b * (1 / (2 * b)) = 1 by field_simp [hb.ne']]
  refine ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_,
    fun w hw ↦ ⟨symmY b w, ?_, symmW_symmY hb.ne' hw.2⟩⟩
  · rw [symmW_eq]; have hs := Real.sqrt_le_sqrt (by nlinarith [hy.1] : 1 - 2 * b * y ≤ 1)
    exact ⟨by linarith [Real.sqrt_one], by linarith [Real.sqrt_nonneg (1 - 2 * b * y)]⟩
  · rw [← symmY_symmW hb.ne' (hrad y₁ hy₁), heq, symmY_symmW hb.ne' (hrad y₂ hy₂)]
  · rw [symmY_eq]; exact ⟨div_nonneg (by nlinarith [hw.1, hw.2]) (by positivity),
      (div_le_div_iff_of_pos_right (by positivity)).mpr (by nlinarith [sq_nonneg (1 - w)])⟩
/-- Positivity equivalence `0 < symmY b w ↔ 0 < w` for `w ≤ 1`. -/
theorem symmY_pos_iff {b w : ℝ} (hb : 0 < b) (hw : w ≤ 1) : 0 < symmY b w ↔ 0 < w := by
  rw [symmY_eq, div_pos_iff_of_pos_right (by positivity)]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
/-- Derivative of `symmW b` where `1 - 2 b y > 0`. -/
theorem hasDerivAt_symmW {b y : ℝ} (hy : 0 < 1 - 2 * b * y) :
    HasDerivAt (symmW b) (b / Real.sqrt (1 - 2 * b * y)) y := by
  rw [symmW_def]; have hlin : HasDerivAt (fun z : ℝ ↦ 1 - 2 * b * z) (-(2 * b)) y := by
    simpa using ((hasDerivAt_id y).const_mul (2 * b)).const_sub 1
  convert (hlin.sqrt hy.ne').const_sub 1 using 1; field_simp [(Real.sqrt_pos.mpr hy).ne']
/-- Symmetric `oneCollisionDenom` expressed in the variable `w = symmW b y`. -/
theorem oneCollisionDenom_symm_eq_w {b : ℝ} (hb : b ≠ 0) (r θ x y : ℝ) :
    oneCollisionDenom r b b θ (x, y) =
      -((reducedAlpha r θ + 1) * symmW b y + x - reducedAlpha r θ) := by
  rw [oneCollisionDenom_eq, div_self hb, div_one, symmW_eq]; ring
/-- First coordinate of `oneCollisionMap r b b θ (x, y)` expressed via `w = symmW b y`. -/
theorem oneCollisionMap_symm_fst_eq_w {b : ℝ} (hb : b ≠ 0) (r θ x y : ℝ) :
    (oneCollisionMap r b b θ (x, y)).1 =
      (r * symmW b y - r) / ((reducedAlpha r θ + 1) * symmW b y + x - reducedAlpha r θ) := by
  rw [oneCollisionMap_fst, oneCollisionDenom_symm_eq_w hb, symmW_eq,
    show r * Real.sqrt (1 - 2 * b * y) = -(r * (1 - Real.sqrt (1 - 2 * b * y)) - r) by ring,
    neg_div_neg_eq]
/-- Second coordinate of `oneCollisionMap r b b θ (x, y)` expressed via `w = symmW b y`. -/
theorem oneCollisionMap_symm_snd_eq_w {b : ℝ} (hb : b ≠ 0) (r θ x y : ℝ) :
    (oneCollisionMap r b b θ (x, y)).2 = symmW b y / b * (x + symmW b y / 2) /
      ((reducedAlpha r θ + 1) * symmW b y + x - reducedAlpha r θ) ^ 2 := by
  rw [oneCollisionMap_snd, oneCollisionDenom_symm_eq_w hb, div_self hb, symmW_eq]; ring_nf
/-- Implicit polynomial `x ((α + 1) w + x - α) - r (w - 1)` defining the hyperbola `ℋ`. -/
noncomputable def hyperbolaImplicit (r α x w : ℝ) : ℝ := x * ((α + 1) * w + x - α) - r * (w - 1)
theorem hyperbolaImplicit_def (r α x w : ℝ) :
    hyperbolaImplicit r α x w = x * ((α + 1) * w + x - α) - r * (w - 1) := by rfl
/-- Implicit polynomial `2 x² (x + w / 2) - r² (2 - w) (w - 1)²` defining the crunodal cubic `𝒞`. -/
noncomputable def cubicImplicit (r x w : ℝ) : ℝ :=
  2 * x ^ 2 * (x + w / 2) - r ^ 2 * (2 - w) * (w - 1) ^ 2
theorem cubicImplicit_def (r x w : ℝ) :
    cubicImplicit r x w = 2 * x ^ 2 * (x + w / 2) - r ^ 2 * (2 - w) * (w - 1) ^ 2 := by rfl
/-- Positive fixed points of the symmetric `oneCollisionMap` lie in `twoCollisionDomain`. -/
theorem isTwoCollisionWellDefined_of_isFixedPt_symm {r b θ x y : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hfix : Function.IsFixedPt (oneCollisionMap r b b θ) (x, y)) :
    0 < 1 - 2 * b * y ∧ 0 < oneCollisionDenom r b b θ (x, y) ∧
      IsTwoCollisionWellDefined r b b θ (x, y) := by
  have hfst : (oneCollisionMap r b b θ (x, y)).1 = x := congrArg Prod.fst hfix
  rw [oneCollisionMap_fst] at hfst; have hs : 0 < Real.sqrt (1 - 2 * b * y) := by
    by_contra! h; rw [le_antisymm h (Real.sqrt_nonneg _), mul_zero, zero_div] at hfst; linarith
  have hrad : 0 < 1 - 2 * b * y := by by_contra! h; exact hs.ne' (Real.sqrt_eq_zero_of_nonpos h)
  have hden : 0 < oneCollisionDenom r b b θ (x, y) := by
    by_contra! h; linarith [div_nonpos_of_nonneg_of_nonpos (mul_pos hr hs).le h]
  have hw1 := (isOneCollisionWellDefined_iff r b b θ (x, y)).mpr ⟨hrad.le, hden.ne'⟩
  exact ⟨hrad, hden, (isTwoCollisionWellDefined_iff r b b θ (x, y)).mpr ⟨hw1, by rwa [hfix.eq]⟩⟩
/-- Equivalence between positive fixed points `(x, y)` of `oneCollisionMap` and zeros of the
hyperbola and crunodal cubic in `(x, symmW b y)`. -/
theorem isFixedPt_oneCollisionMap_symm_pos_iff {r b θ x y : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    Function.IsFixedPt (oneCollisionMap r b b θ) (x, y) ↔
      y < 1 / (2 * b) ∧ hyperbolaImplicit r (reducedAlpha r θ) x (symmW b y) = 0 ∧
        cubicImplicit r x (symmW b y) = 0 := by
  set α := reducedAlpha r θ; set w := symmW b y; set D := (α + 1) * w + x - α
  have hiff : ∀ hrad : 0 < 1 - 2 * b * y, ∀ hD : D ≠ 0, x * D = r * (w - 1) →
      ((w / b * (x + w / 2) / D ^ 2 = y) ↔ cubicImplicit r x w = 0) := fun hrad hD hhyp ↦ by
    have hw_pos : 0 < w := by
      change 0 < 1 - Real.sqrt (1 - 2 * b * y)
      linarith [Real.sqrt_lt_sqrt hrad.le (by nlinarith : 1 - 2 * b * y < 1), Real.sqrt_one]
    rw [div_eq_iff (pow_ne_zero 2 hD), (symmY_symmW hb.ne' hrad.le).symm, symmY_eq,
      ← mul_right_inj' (by positivity : 2 * b * x ^ 2 ≠ 0),
      show 2 * b * x ^ 2 * (w / b * (x + w / 2)) = w * (2 * x ^ 2 * (x + w / 2)) by
        field_simp [hb.ne'],
      show 2 * b * x ^ 2 * ((2 * w - w ^ 2) / (2 * b) * D ^ 2) = w * (2 - w) * (x * D) ^ 2 by
        field_simp [hb.ne'],
      hhyp, ← sub_eq_zero, ← show w * cubicImplicit r x w =
        w * (2 * x ^ 2 * (x + w / 2)) - w * (2 - w) * (r * (w - 1)) ^ 2 by
          rw [cubicImplicit_def]; ring, mul_eq_zero, or_iff_right hw_pos.ne']
  refine ⟨fun hfix ↦ ?_, fun ⟨hy_lt, hhyp, hcub⟩ ↦ ?_⟩
  · obtain ⟨hrad, hden_pos, -⟩ := isTwoCollisionWellDefined_of_isFixedPt_symm hr hx hfix
    have hD_ne : D ≠ 0 := by
      have := oneCollisionDenom_symm_eq_w hb.ne' r θ x y; change _ = -D at this; linarith
    have hfst : (r * w - r) / D = x := by
      simpa [oneCollisionMap_symm_fst_eq_w hb.ne'] using congrArg Prod.fst hfix
    have hhyp : x * D = r * (w - 1) := by linarith [(div_eq_iff hD_ne).mp hfst]
    have hsnd : w / b * (x + w / 2) / D ^ 2 = y := by
      simpa [oneCollisionMap_symm_snd_eq_w hb.ne'] using congrArg Prod.snd hfix
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
      by rw [hyperbolaImplicit_def]; linarith, (hiff hrad hD_ne hhyp).mp hsnd⟩
  · have hrad : 0 < 1 - 2 * b * y := by linarith [(lt_div_iff₀ (mul_pos two_pos hb)).mp hy_lt]
    have hw_lt : w < 1 := sub_lt_self 1 (Real.sqrt_pos.mpr hrad)
    rw [hyperbolaImplicit_def] at hhyp; have hD_mul : x * D = r * (w - 1) := by linarith
    have hD_ne : D ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hD_mul; linarith [mul_neg_of_pos_of_neg hr (by linarith : w - 1 < 0)]
    exact Prod.ext ((oneCollisionMap_symm_fst_eq_w hb.ne' r θ x y).trans
      ((div_eq_iff hD_ne).mpr (by linarith)))
      ((oneCollisionMap_symm_snd_eq_w hb.ne' r θ x y).trans ((hiff hrad hD_ne hD_mul).mpr hcub))
/-- Classification of fixed points `(x, y)` of the symmetric `oneCollisionMap` with
`x > 0, y ≥ 0`. -/
theorem isFixedPt_oneCollisionMap_symm_nonneg_iff {r b θ x y : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hx : 0 < x) (hy : 0 ≤ y) :
    Function.IsFixedPt (oneCollisionMap r b b θ) (x, y) ↔
      (y = 0 ∧ x ^ 2 - reducedAlpha r θ * x + r = 0) ∨
        (0 < y ∧ y < 1 / (2 * b) ∧ hyperbolaImplicit r (reducedAlpha r θ) x (symmW b y) = 0 ∧
          cubicImplicit r x (symmW b y) = 0) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · refine ⟨fun hfix ↦ Or.inl ⟨rfl, ?_⟩, fun h ↦ ?_⟩
    · have hfst : r / (reducedAlpha r θ - x) = x := by
        simpa [oneCollisionMap_snd_zero] using congrArg Prod.fst hfix
      have hne : reducedAlpha r θ - x ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hfst; linarith
      linarith [(div_eq_iff hne).mp hfst]
    · rcases h with ⟨-, hq⟩ | ⟨hy0, -⟩; swap; · exact False.elim (lt_irrefl 0 hy0)
      have hne : reducedAlpha r θ - x ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0] at hq; linarith
      rw [Function.IsFixedPt, oneCollisionMap_snd_zero]
      exact Prod.ext ((div_eq_iff hne).mpr (by linarith)) rfl
  · rw [isFixedPt_oneCollisionMap_symm_pos_iff hr hb hx hy_pos]
    exact ⟨fun h ↦ Or.inr ⟨hy_pos, h.1, h.2.1, h.2.2⟩,
      fun h ↦ h.elim (fun h0 ↦ False.elim (hy_pos.ne' h0.1)) (fun h1 ↦ ⟨h1.2.1, h1.2.2⟩)⟩
/-- Right branch `w = g₁(x) = (x(α - x) - r) / ((α + 1)x - r)` of the hyperbola `ℋ`. -/
noncomputable def hyperbolaBranch (r α x : ℝ) : ℝ := (x * (α - x) - r) / ((α + 1) * x - r)
theorem hyperbolaBranch_def :
    hyperbolaBranch = fun r α x ↦ (x * (α - x) - r) / ((α + 1) * x - r) := by rfl
theorem hyperbolaBranch_eq (r α x : ℝ) :
    hyperbolaBranch r α x = (x * (α - x) - r) / ((α + 1) * x - r) := by rfl
/-- Solving `hyperbolaImplicit r α x w = 0` for `w ≤ 1, x > 0` yields `x > r / (α + 1)` and
`w = hyperbolaBranch r α x`. -/
theorem hyperbolaImplicit_eq_zero_iff {r α x w : ℝ} (hα : 0 ≤ α) (hx : 0 < x) (hw : w ≤ 1) :
    hyperbolaImplicit r α x w = 0 ↔ r / (α + 1) < x ∧ w = hyperbolaBranch r α x := by
  have hα1 : 0 < α + 1 := add_pos_of_nonneg_of_pos hα one_pos
  refine ⟨fun h0 ↦ ?_, fun ⟨hx_gt, hw_eq⟩ ↦ ?_⟩
  · have hden : 0 < (α + 1) * x - r := by
      by_contra! hle; linarith [mul_pos hx (by linarith : 0 < x + 1),
        mul_nonneg (by linarith : 0 ≤ r - (α + 1) * x) (sub_nonneg.mpr hw),
        show x * (x + 1) + (r - (α + 1) * x) * (1 - w) = hyperbolaImplicit r α x w by
          rw [hyperbolaImplicit_def]; ring]
    rw [hyperbolaImplicit_def] at h0; exact ⟨(div_lt_iff₀ hα1).mpr (by linarith), by
      rw [hyperbolaBranch_eq, eq_div_iff hden.ne']; linarith⟩
  · have hden : 0 < (α + 1) * x - r := sub_pos.mpr ((div_lt_iff₀' hα1).mp hx_gt)
    rw [hw_eq, hyperbolaImplicit_def, hyperbolaBranch_eq]
    apply mul_left_cancel₀ hden.ne'; field_simp [hden.ne']; ring
/-- Upper bounds `hyperbolaBranch r α x < α / (α + 1) < 1` on the right branch. -/
theorem hyperbolaBranch_lt_alpha_div {r α x : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hx : r / (α + 1) < x) :
    hyperbolaBranch r α x < α / (α + 1) ∧ hyperbolaBranch r α x < 1 := by
  have hα1 := (by linarith : 0 < α + 1); have hden := sub_pos.mpr ((div_lt_iff₀' hα1).mp hx)
  have hdiff : α / (α + 1) - hyperbolaBranch r α x =
      ((α + 1) * x ^ 2 + r) / ((α + 1) * ((α + 1) * x - r)) := by
    rw [hyperbolaBranch_eq]; field_simp [hα1.ne', hden.ne']; ring
  have hlt1 := sub_pos.mp (hdiff ▸ div_pos (by positivity) (mul_pos hα1 hden))
  exact ⟨hlt1, lt_trans hlt1 ((div_lt_one hα1).mpr (by linarith))⟩
/-- Derivative of `hyperbolaBranch r α` away from its vertical asymptote. -/
theorem hasDerivAt_hyperbolaBranch {r α x : ℝ} (hα1 : α + 1 ≠ 0) (hden : (α + 1) * x - r ≠ 0) :
    HasDerivAt (hyperbolaBranch r α)
      (-1 / (α + 1) + (r ^ 2 + r * (α + 1)) / ((α + 1) * ((α + 1) * x - r) ^ 2)) x := by
  rw [hyperbolaBranch_def]
  have hnum : HasDerivAt (fun z : ℝ ↦ z * (α - z) - r) (α - 2 * x) x := by
    rw [show (fun z : ℝ ↦ z * (α - z) - r) = fun z ↦ 0 * z ^ 3 + (-1) * z ^ 2 + α * z + (-r) by
      ext z; ring]; convert hasDerivAt_cubic_poly 0 (-1) α (-r) x using 1; ring
  have hden_d : HasDerivAt (fun z : ℝ ↦ (α + 1) * z - r) (α + 1) x := by
    simpa using ((hasDerivAt_id x).const_mul (α + 1)).sub_const r
  convert hnum.div hden_d hden using 1; field_simp [hα1, hden]; ring
/-- Strict lower bound `-1 / (α + 1) < deriv (hyperbolaBranch r α) x` on the right branch. -/
theorem neg_one_div_lt_deriv_hyperbolaBranch {r α x : ℝ} (hr : 0 < r) (hα : 0 ≤ α)
    (hx : r / (α + 1) < x) : -1 / (α + 1) < deriv (hyperbolaBranch r α) x := by
  have hα1 := (by linarith : 0 < α + 1); have hden := sub_pos.mpr ((div_lt_iff₀' hα1).mp hx)
  rw [(hasDerivAt_hyperbolaBranch hα1.ne' hden.ne').deriv]
  linarith [show 0 < (r ^ 2 + r * (α + 1)) / ((α + 1) * ((α + 1) * x - r) ^ 2) by positivity]
/-- Positive critical abscissa `x_+ = (r + √(r² + r(α + 1))) / (α + 1)` of `hyperbolaBranch r α`. -/
noncomputable def hyperbolaCritPlus (r α : ℝ) : ℝ := (r + Real.sqrt (r ^ 2 + r * (α + 1))) / (α + 1)
theorem hyperbolaCritPlus_def (r α : ℝ) :
    hyperbolaCritPlus r α = (r + Real.sqrt (r ^ 2 + r * (α + 1))) / (α + 1) := by rfl
/-- The critical abscissa `hyperbolaCritPlus r α` lies strictly right of `r / (α + 1)`. -/
theorem r_div_lt_hyperbolaCritPlus {r α : ℝ} (hr : 0 < r) (hα : 0 ≤ α) :
    r / (α + 1) < hyperbolaCritPlus r α := by
  rw [hyperbolaCritPlus_def]; exact (div_lt_div_iff_of_pos_right (by linarith)).mpr
    (by linarith [Real.sqrt_pos.mpr (by positivity : 0 < r ^ 2 + r * (α + 1))])
/-- Global maximum of `hyperbolaBranch r α` on `(r / (α + 1), ∞)` is attained uniquely at
`hyperbolaCritPlus r α`. -/
theorem hyperbolaBranch_le_critPlus {r α x : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hx : r / (α + 1) < x) :
    hyperbolaBranch r α (hyperbolaCritPlus r α) =
        (α ^ 2 + α - 2 * r - 2 * Real.sqrt (r ^ 2 + r * (α + 1))) / (α + 1) ^ 2 ∧
      hyperbolaBranch r α x ≤ hyperbolaBranch r α (hyperbolaCritPlus r α) ∧
      (deriv (hyperbolaBranch r α) x = 0 ↔ x = hyperbolaCritPlus r α) := by
  have hα1 := add_pos_of_nonneg_of_pos hα one_pos; set S := Real.sqrt (r ^ 2 + r * (α + 1))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = r ^ 2 + r * (α + 1) := Real.sq_sqrt (by positivity)
  have hform : ∀ z, (α + 1) * z - r ≠ 0 → (α + 1) ^ 2 * ((α + 1) * z - r) * hyperbolaBranch r α z =
        (α ^ 2 + α - 2 * r - 2 * S) * ((α + 1) * z - r) - ((α + 1) * z - r - S) ^ 2 := fun z hz ↦ by
    rw [hyperbolaBranch_eq]; field_simp [hz]; linear_combination hS_sq
  have huC : (α + 1) * hyperbolaCritPlus r α - r = S := by
    rw [hyperbolaCritPlus_def]; change (α + 1) * ((r + S) / (α + 1)) - r = S
    field_simp [hα1.ne']; ring
  have hval : hyperbolaBranch r α (hyperbolaCritPlus r α) =
      (α ^ 2 + α - 2 * r - 2 * S) / (α + 1) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hα1.ne')).mpr
    have h1 := hform (hyperbolaCritPlus r α) (huC ▸ hS_pos.ne')
    rw [huC, sub_self] at h1; nlinarith [hS_pos]
  have hu_pos : 0 < (α + 1) * x - r := sub_pos.mpr ((div_lt_iff₀' hα1).mp hx)
  have hle : hyperbolaBranch r α x ≤ hyperbolaBranch r α (hyperbolaCritPlus r α) := by
    rw [hval, le_div_iff₀ (sq_pos_of_pos hα1)]
    nlinarith [hform x hu_pos.ne', sq_nonneg ((α + 1) * x - r - S), hu_pos]
  refine ⟨hval, hle, ?_⟩
  rw [(hasDerivAt_hyperbolaBranch hα1.ne' hu_pos.ne').deriv, ← hS_sq,
    show -1 / (α + 1) + S ^ 2 / ((α + 1) * ((α + 1) * x - r) ^ 2) =
      (S ^ 2 - ((α + 1) * x - r) ^ 2) / ((α + 1) * ((α + 1) * x - r) ^ 2) by
        field_simp [hα1.ne', hu_pos.ne']; ring, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by rw [h, huC, sub_self])⟩
  have h0 := h.resolve_right (by positivity : (α + 1) * ((α + 1) * x - r) ^ 2 ≠ 0)
  rw [hyperbolaCritPlus_def]; exact (eq_div_iff hα1.ne').mpr (by nlinarith [hu_pos, hS_pos])
/-- The maximum of `hyperbolaBranch r α` on the right branch is positive iff `4 r < α²`. -/
theorem hyperbolaBranch_critPlus_pos_iff {r α : ℝ} (hr : 0 < r) (hα : 0 ≤ α) :
    0 < hyperbolaBranch r α (hyperbolaCritPlus r α) ↔ 4 * r < α ^ 2 := by
  have hα1 : 0 < α + 1 := add_pos_of_nonneg_of_pos hα one_pos
  set S := Real.sqrt (r ^ 2 + r * (α + 1)); have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  rw [(hyperbolaBranch_le_critPlus hr hα (r_div_lt_hyperbolaCritPlus hr hα)).1,
    div_pos_iff_of_pos_right (by positivity)]
  have hdisc : (α ^ 2 + α - 2 * r) ^ 2 - (2 * S) ^ 2 = (α + 1) ^ 2 * (α ^ 2 - 4 * r) := by
    linear_combination -4 * Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + r * (α + 1))
  refine ⟨fun hpos ↦ ?_, fun h4r ↦ ?_⟩
  · have := pow_lt_pow_left₀ (by linarith : 2 * S < α ^ 2 + α - 2 * r) (by positivity)
      (by norm_num : 2 ≠ 0); nlinarith [sq_pos_of_pos hα1]
  · have hlt := sq_lt_sq.mp (show (2 * S) ^ 2 < (α ^ 2 + α - 2 * r) ^ 2 by
      linarith [mul_pos (sq_pos_of_pos hα1) (by linarith : 0 < α ^ 2 - 4 * r)])
    rw [abs_of_pos (by positivity), abs_of_pos (by linarith)] at hlt; linarith
/-- Inflection-locus polynomial of the crunodal cubic `cubicImplicit r x w = 0`. -/
noncomputable def cubicInflectionLocus (r x w : ℝ) : ℝ :=
  8 * x ^ 2 * (3 * x + w) * (x ^ 2 + r ^ 2 * (w - 1) * (3 * w - 5)) -
    2 * (6 * x + w) * (x ^ 2 + r ^ 2 * (w - 1) * (3 * w - 5)) ^ 2 -
    8 * r ^ 2 * x ^ 2 * (3 * w - 4) * (3 * x + w) ^ 2
theorem cubicInflectionLocus_def (r x w : ℝ) : cubicInflectionLocus r x w =
    8 * x ^ 2 * (3 * x + w) * (x ^ 2 + r ^ 2 * (w - 1) * (3 * w - 5)) -
      2 * (6 * x + w) * (x ^ 2 + r ^ 2 * (w - 1) * (3 * w - 5)) ^ 2 -
      8 * r ^ 2 * x ^ 2 * (3 * w - 4) * (3 * x + w) ^ 2 := by rfl
/-- Expresses `cubicInflectionLocus` via second-order implicit differentiation of
`cubicImplicit`. -/
theorem cubicInflectionLocus_eq_implicit_formula (r x w : ℝ) :
    let gx := deriv (fun u ↦ cubicImplicit r u w) x; let gw := deriv (fun v ↦ cubicImplicit r x v) w
    let gxx := deriv (fun u ↦ deriv (fun u' ↦ cubicImplicit r u' w) u) x
    let gxw := deriv (fun v ↦ deriv (fun u ↦ cubicImplicit r u v) x) w
    let gww := deriv (fun v ↦ deriv (fun v' ↦ cubicImplicit r x v') v) w
    2 * gxw * gx * gw - gxx * gw ^ 2 - gww * gx ^ 2 = cubicInflectionLocus r x w := by
  have hgx : ∀ u v, deriv (fun u' ↦ cubicImplicit r u' v) u = 2 * u * (3 * u + v) := fun u v ↦
    deriv_cubic_eq (a₃ := 2) (a₂ := v) (a₁ := 0) (a₀ := -r ^ 2 * (2 - v) * (v - 1) ^ 2)
      (fun z ↦ by rw [cubicImplicit_def]; ring) (by ring)
  have hgw : ∀ u v, deriv (fun v' ↦ cubicImplicit r u v') v =
      u ^ 2 + r ^ 2 * (v - 1) * (3 * v - 5) := fun u v ↦
    deriv_cubic_eq (a₃ := r ^ 2) (a₂ := -4 * r ^ 2) (a₁ := u ^ 2 + 5 * r ^ 2)
      (a₀ := 2 * u ^ 3 - 2 * r ^ 2) (fun z ↦ by rw [cubicImplicit_def]; ring) (by ring)
  have hgxx : deriv (fun u ↦ 2 * u * (3 * u + w)) x = 2 * (6 * x + w) :=
    deriv_cubic_eq (a₃ := 0) (a₂ := 6) (a₁ := 2 * w) (a₀ := 0) (fun _ ↦ by ring) (by ring)
  have hgxw : deriv (fun v ↦ 2 * x * (3 * x + v)) w = 2 * x :=
    deriv_cubic_eq (a₃ := 0) (a₂ := 0) (a₁ := 2 * x) (a₀ := 6 * x ^ 2) (fun _ ↦ by ring) (by ring)
  have hgww : deriv (fun v ↦ x ^ 2 + r ^ 2 * (v - 1) * (3 * v - 5)) w = 2 * r ^ 2 * (3 * w - 4) :=
    deriv_cubic_eq (a₃ := 0) (a₂ := 3 * r ^ 2) (a₁ := -8 * r ^ 2) (a₀ := x ^ 2 + 5 * r ^ 2)
      (fun _ ↦ by ring) (by ring)
  dsimp only; simp only [hgx, hgw, hgxx, hgxw, hgww, cubicInflectionLocus_def]; ring
/-- Restriction `P_r(x)` of `cubicInflectionLocus r x w` to the line `w = 3(x + 1)`. -/
noncomputable def cubicLineCritPoly (r x : ℝ) : ℝ :=
  8 * x ^ 2 * (6 * x + 3) * (x ^ 2 + r ^ 2 * (3 * x + 2) * (9 * x + 4)) -
    (x ^ 2 + r ^ 2 * (3 * x + 2) * (9 * x + 4)) ^ 2 * 2 * (9 * x + 3) -
    4 * x ^ 2 * (6 * x + 3) ^ 2 * 2 * r ^ 2 * (9 * x + 5)
theorem cubicLineCritPoly_def (r x : ℝ) : cubicLineCritPoly r x =
    8 * x ^ 2 * (6 * x + 3) * (x ^ 2 + r ^ 2 * (3 * x + 2) * (9 * x + 4)) -
      (x ^ 2 + r ^ 2 * (3 * x + 2) * (9 * x + 4)) ^ 2 * 2 * (9 * x + 3) -
      4 * x ^ 2 * (6 * x + 3) ^ 2 * 2 * r ^ 2 * (9 * x + 5) := by rfl
/-- Restriction `Q_r(x)` of `cubicImplicit r x w` to the line `w = 3(x + 1)`. -/
noncomputable def cubicLineInterPoly (r x : ℝ) : ℝ :=
  (27 * r ^ 2 + 5) * x ^ 3 + (45 * r ^ 2 + 3) * x ^ 2 + 24 * r ^ 2 * x + 4 * r ^ 2
theorem cubicLineInterPoly_def (r x : ℝ) : cubicLineInterPoly r x =
    (27 * r ^ 2 + 5) * x ^ 3 + (45 * r ^ 2 + 3) * x ^ 2 + 24 * r ^ 2 * x + 4 * r ^ 2 := by rfl
/-- Counterexample `(r = 1 / 2, x = 1)` refuting the `-436 r² x` misprint in `P_r(x)`. -/
theorem erratum_appendixB3_factor_counterexample :
    (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧ cubicLineCritPoly (1 / 2) 1 ≠ cubicLineInterPoly (1 / 2) 1 *
      ((6 - 486 * (1 / 2) ^ 2) * 1 ^ 2 - 436 * (1 / 2) ^ 2 * 1 - 96 * (1 / 2) ^ 2) := by
  norm_num [cubicLineCritPoly, cubicLineInterPoly]
/-- Exact factorization of `cubicLineCritPoly r x` over `cubicLineInterPoly r x` with linear
coefficient `-432 r²`. -/
theorem cubicLineCritPoly_factor (r x : ℝ) :
    cubicInflectionLocus r x (3 * (x + 1)) = cubicLineCritPoly r x ∧
      cubicImplicit r x (3 * (x + 1)) = cubicLineInterPoly r x ∧ cubicLineCritPoly r x =
        cubicLineInterPoly r x * ((6 - 486 * r ^ 2) * x ^ 2 - 432 * r ^ 2 * x - 96 * r ^ 2) :=
  ⟨by rw [cubicInflectionLocus_def, cubicLineCritPoly_def]; ring,
    by rw [cubicImplicit_def, cubicLineInterPoly_def]; ring,
    by rw [cubicLineCritPoly_def, cubicLineInterPoly_def]; ring⟩
/-- Strict monotonicity and positivity of `cubicLineInterPoly r` on `[0, ∞)` for `r ∈ (0, 1)`. -/
theorem strictMonoOn_cubicLineInterPoly_Ici {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    StrictMonoOn (cubicLineInterPoly r) (Set.Ici 0) ∧ ∀ x ≥ 0, 0 < cubicLineInterPoly r x := by
  obtain ⟨hr0, hr1⟩ := hr; have hd := fun x ↦ hasDerivAt_cubic_poly (27 * r ^ 2 + 5)
    (45 * r ^ 2 + 3) (24 * r ^ 2) (4 * r ^ 2) x
  have hmono : StrictMonoOn (cubicLineInterPoly r) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) fun x _ ↦ (hd x).continuousAt.continuousWithinAt
    intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx; rw [(hd x).deriv]
    rcases le_or_gt (1 / 3 : ℝ) r with hr_ge | hr_lt
    · have hdisc : 9 * r ^ 4 - 10 * r ^ 2 + 1 ≤ 0 := by
        linarith [mul_nonpos_of_nonpos_of_nonneg (by nlinarith : r ^ 2 - 1 ≤ 0)
          (by nlinarith : 0 ≤ 9 * r ^ 2 - 1),
          show (r ^ 2 - 1) * (9 * r ^ 2 - 1) = 9 * r ^ 4 - 10 * r ^ 2 + 1 by ring]
      nlinarith [sq_pos_of_pos (by positivity : 0 < 3 * (27 * r ^ 2 + 5) * x + (45 * r ^ 2 + 3)),
        show 3 * (27 * r ^ 2 + 5) * (3 * (27 * r ^ 2 + 5) * x ^ 2 + 2 * (45 * r ^ 2 + 3) * x +
          24 * r ^ 2) = (3 * (27 * r ^ 2 + 5) * x + (45 * r ^ 2 + 3)) ^ 2 -
          9 * (9 * r ^ 4 - 10 * r ^ 2 + 1) by ring]
    · positivity
  have h0 : 0 < cubicLineInterPoly r 0 := by rw [cubicLineInterPoly_def]; positivity
  exact ⟨hmono, fun x hx ↦ (eq_or_lt_of_le hx).elim (· ▸ h0) (lt_trans h0 ∘ hmono le_rfl hx)⟩
private theorem cubic_param_of_ne_zero {r x w : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hx : x ≠ 0) (hcub : cubicImplicit r x w = 0) :
    let t := (1 - w) / x; let D := r ^ 2 * t ^ 3 + t - 2; let X := 1 - r ^ 2 * t ^ 2
    D ≠ 0 ∧ X ≠ 0 ∧ x * D = X ∧ x = X / D ∧ w = 2 * (r ^ 2 * t ^ 3 - 1) / D := by
  intro t D X; have hw_eq : w = 1 - t * x := by dsimp only [t]; field_simp [hx]; ring
  have hcub_t : x ^ 2 * (X - x * D) = 0 := by
    rw [cubicImplicit_def, hw_eq] at hcub; dsimp only [X, D]
    linarith [show 2 * x ^ 2 * (x + (1 - t * x) / 2) -
      r ^ 2 * (2 - (1 - t * x)) * (1 - t * x - 1) ^ 2 =
      x ^ 2 * ((1 - r ^ 2 * t ^ 2) - x * (r ^ 2 * t ^ 3 + t - 2)) by ring]
  have hlin : x * D = X := by linarith [(mul_eq_zero.mp hcub_t).resolve_left (pow_ne_zero 2 hx)]
  have hD_ne : D ≠ 0 := fun hD0 ↦ by
    have hX0 : X = 0 := by rw [← hlin, hD0, mul_zero]
    have hr2t2 : r ^ 2 * t ^ 2 = 1 := by dsimp only [X] at hX0; linarith
    have ht1 : t = 1 := by
      have : (r ^ 2 * t ^ 2) * t + t - 2 = D := by dsimp only [D]; ring
      rw [hr2t2, hD0] at this; linarith
    rw [ht1] at hr2t2; nlinarith [hr.1, hr.2]
  have hX_ne : X ≠ 0 := fun hX0 ↦ hx ((mul_eq_zero.mp (hlin.trans hX0)).resolve_right hD_ne)
  have hx_div : x = X / D := (eq_div_iff hD_ne).mpr hlin; refine ⟨hD_ne, hX_ne, hlin, hx_div, ?_⟩
  rw [hw_eq, hx_div, eq_div_iff hD_ne, show (1 - t * (X / D)) * D = D - t * X by field_simp [hD_ne]]
  dsimp only [X, D]; ring
/-- Unique inflection point of the crunodal cubic `𝒞` away from `(0, 1)`, lying on `w = 3(x + 1)`
with `x < 0`. -/
theorem existsUnique_cubic_inflection_point {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ∃! p : ℝ × ℝ, p.1 ≠ 0 ∧ cubicImplicit r p.1 p.2 = 0 ∧
      cubicInflectionLocus r p.1 p.2 = 0 ∧ p.2 = 3 * (p.1 + 1) ∧ p.1 < 0 := by
  obtain ⟨hr0, hr1⟩ := hr; set ϕ : ℝ → ℝ := fun t ↦ r ^ 2 * t ^ 3 - 3 * r ^ 2 * t ^ 2 + 3 * t - 1
  have hϕ_d : ∀ t, HasDerivAt ϕ (3 * (1 - r ^ 2 + r ^ 2 * (t - 1) ^ 2)) t := fun t ↦ by
    rw [show ϕ = fun z ↦ r ^ 2 * z ^ 3 + (-3 * r ^ 2) * z ^ 2 + 3 * z + (-1) by ext z; ring]
    convert hasDerivAt_cubic_poly (r ^ 2) (-3 * r ^ 2) 3 (-1) t using 1; ring
  have hϕ_mono : StrictMono ϕ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hϕ_d t).deriv]
    nlinarith [sq_nonneg (r * (t - 1)), pow_lt_one₀ hr0.le hr1 (by norm_num : 2 ≠ 0)]
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (fun t _ ↦ (hϕ_d t).continuousAt.continuousWithinAt)
    (⟨by norm_num [ϕ], by change 0 ≤ r ^ 2 * 1 ^ 3 - 3 * r ^ 2 * 1 ^ 2 + 3 * 1 - 1; nlinarith⟩ :
      (0 : ℝ) ∈ Set.Icc (ϕ 0) (ϕ 1))
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h ↦ by
    rw [← h] at ht₀_eq; norm_num [ϕ] at ht₀_eq
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2 fun h ↦ by
    rw [h] at ht₀_eq; dsimp [ϕ] at ht₀_eq; nlinarith
  set D₀ := r ^ 2 * t₀ ^ 3 + t₀ - 2; set X₀ := 1 - r ^ 2 * t₀ ^ 2
  have hD₀_neg : D₀ < 0 := by nlinarith [pow_lt_one₀ ht₀_pos.le ht₀_lt1 (by norm_num : 3 ≠ 0)]
  have hX₀_pos : 0 < X₀ := by nlinarith [pow_lt_one₀ ht₀_pos.le ht₀_lt1 (by norm_num : 2 ≠ 0)]
  set x₀ := X₀ / D₀; set w₀ := 3 * (x₀ + 1); have hx₀_neg := div_neg_of_pos_of_neg hX₀_pos hD₀_neg
  have hw₀_div : w₀ = 2 * (r ^ 2 * t₀ ^ 3 - 1) / D₀ := by
    rw [eq_div_iff hD₀_neg.ne]; change 3 * (X₀ / D₀ + 1) * D₀ = _
    rw [show 3 * (X₀ / D₀ + 1) * D₀ = 3 * (X₀ + D₀) by field_simp [hD₀_neg.ne]]
    dsimp only [X₀, D₀]; linear_combination ht₀_eq
  have hcub₀ : cubicImplicit r x₀ w₀ = 0 := by
    rw [cubicImplicit_def, hw₀_div]; set W₀ := 2 * (r ^ 2 * t₀ ^ 3 - 1)
    have hhom : D₀ ^ 3 * (2 * (X₀ / D₀) ^ 2 * (X₀ / D₀ + (W₀ / D₀) / 2) -
        r ^ 2 * (2 - W₀ / D₀) * (W₀ / D₀ - 1) ^ 2) =
        X₀ ^ 2 * (2 * X₀ + W₀) - r ^ 2 * (2 * D₀ - W₀) * (W₀ - D₀) ^ 2 := by field_simp [hD₀_neg.ne]
    exact (mul_eq_zero.mp (hhom.trans (by dsimp only [X₀, D₀, W₀]; ring))).resolve_left
      (pow_ne_zero 3 hD₀_neg.ne)
  obtain ⟨hl1, hl2, hl3⟩ := cubicLineCritPoly_factor r x₀
  have hinfl₀ : cubicInflectionLocus r x₀ w₀ = 0 := by
    dsimp [w₀]; rw [hl1, hl3, ← hl2, hcub₀, zero_mul]
  refine ⟨(x₀, w₀), ⟨hx₀_neg.ne, hcub₀, hinfl₀, rfl, hx₀_neg⟩, ?_⟩
  rintro ⟨x, w⟩ ⟨hx_ne, hcub, hinfl, -, -⟩; dsimp only at hx_ne hcub hinfl
  obtain ⟨hD_ne, hX_ne, -, hx_div, hw_div⟩ := cubic_param_of_ne_zero ⟨hr0, hr1⟩ hx_ne hcub
  set t := (1 - w) / x; set D := r ^ 2 * t ^ 3 + t - 2; set X := 1 - r ^ 2 * t ^ 2
  set W := 2 * (r ^ 2 * t ^ 3 - 1)
  have hhom : D ^ 5 * cubicInflectionLocus r (X / D) (W / D) =
      8 * X ^ 2 * (3 * X + W) * (X ^ 2 + r ^ 2 * (W - D) * (3 * W - 5 * D)) -
        2 * (6 * X + W) * (X ^ 2 + r ^ 2 * (W - D) * (3 * W - 5 * D)) ^ 2 -
        8 * r ^ 2 * X ^ 2 * (3 * W - 4 * D) * (3 * X + W) ^ 2 := by
    rw [cubicInflectionLocus_def]; field_simp [hD_ne]
  have h0 : 4 * r ^ 2 * X ^ 3 * D ^ 2 * ϕ t = 0 := by
    rw [← show 8 * X ^ 2 * (3 * X + W) * (X ^ 2 + r ^ 2 * (W - D) * (3 * W - 5 * D)) -
      2 * (6 * X + W) * (X ^ 2 + r ^ 2 * (W - D) * (3 * W - 5 * D)) ^ 2 -
      8 * r ^ 2 * X ^ 2 * (3 * W - 4 * D) * (3 * X + W) ^ 2 =
      4 * r ^ 2 * X ^ 3 * D ^ 2 * ϕ t by dsimp only [X, D, W, ϕ]; ring, ← hhom, ← hx_div, ← hw_div,
      hinfl, mul_zero]
  have hcoeff_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
    (pow_ne_zero 2 hr0.ne')) (pow_ne_zero 3 hX_ne)) (pow_ne_zero 2 hD_ne)
  have ht_eq := hϕ_mono.injective (((mul_eq_zero.mp h0).resolve_left hcoeff_ne).trans ht₀_eq.symm)
  exact Prod.ext (by rw [hx_div]; dsimp only [x₀, X, D, X₀, D₀]; rw [ht_eq])
    (by rw [hw_div, hw₀_div]; dsimp only [W, D, D₀]; rw [ht_eq])
/-- Existence and uniqueness of the cubic asymptotic slope `μ ∈ (-1 / r, -1)` solving
`r² μ³ + μ + 2 = 0`. -/
theorem existsUnique_cubicAsymptoteSlope {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ∃! μ : ℝ, r ^ 2 * μ ^ 3 + μ + 2 = 0 ∧ -1 / r < μ ∧ μ < -1 := by
  obtain ⟨hr0, hr1⟩ := hr; set p : ℝ → ℝ := fun μ ↦ r ^ 2 * μ ^ 3 + 0 * μ ^ 2 + 1 * μ + 2
  have hd := fun μ ↦ hasDerivAt_cubic_poly (r ^ 2) 0 1 2 μ
  have hmono : StrictMono p := strictMono_of_deriv_pos fun μ ↦ by
    rw [(hd μ).deriv]; nlinarith [sq_nonneg (r * μ)]
  have hlow : p (-1 / r) < 0 := by
    rw [show p (-1 / r) = 2 * (r - 1) / r by dsimp only [p]; field_simp [hr0.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith) hr0
  obtain ⟨μ, hμ_mem, hμ0⟩ := intermediate_value_Icc ((div_le_iff₀ hr0).mpr (by linarith))
    (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
    (⟨hlow.le, by dsimp only [p]; nlinarith⟩ : (0 : ℝ) ∈ Set.Icc (p (-1 / r)) (p (-1)))
  refine ⟨μ, ⟨by dsimp only [p] at hμ0; linarith,
    lt_of_le_of_ne hμ_mem.1 fun h ↦ by rw [← h] at hμ0; linarith,
    lt_of_le_of_ne hμ_mem.2 fun h ↦ by rw [h] at hμ0; dsimp only [p] at hμ0; nlinarith⟩,
    fun ν hν ↦ hmono.injective (by dsimp only [p]; linarith [hν.1])⟩
/-- Unique real root `μ` of `r² μ³ + μ + 2 = 0` for `r ∈ (0, 1)` (zero outside `(0, 1)`). -/
noncomputable def cubicAsymptoteSlope (r : ℝ) : ℝ :=
  @dite _ (r ∈ Set.Ioo 0 1) (Classical.propDecidable _)
    (fun hr ↦ (existsUnique_cubicAsymptoteSlope hr).choose) (fun _ ↦ 0)
/-- Defining equation and open bounds `-1 / r < cubicAsymptoteSlope r < -1` for `r ∈ (0, 1)`. -/
theorem cubicAsymptoteSlope_spec {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    r ^ 2 * (cubicAsymptoteSlope r) ^ 3 + cubicAsymptoteSlope r + 2 = 0 ∧
      -1 / r < cubicAsymptoteSlope r ∧ cubicAsymptoteSlope r < -1 := by
  classical rw [cubicAsymptoteSlope]; split_ifs
  exact (existsUnique_cubicAsymptoteSlope hr).choose_spec.1
private theorem strictMonoOn_cubicImplicit_w {r : ℝ} (hr : 0 < r) (x : ℝ) :
    StrictMonoOn (cubicImplicit r x) (Set.Iic 1) := by
  have hf : cubicImplicit r x = fun v ↦ r ^ 2 * v ^ 3 + (-4 * r ^ 2) * v ^ 2 +
      (x ^ 2 + 5 * r ^ 2) * v + (2 * x ^ 3 - 2 * r ^ 2) := by ext v; rw [cubicImplicit_def]; ring
  have hd := fun w ↦ hasDerivAt_cubic_poly (r ^ 2) (-4 * r ^ 2) (x ^ 2 + 5 * r ^ 2)
    (2 * x ^ 3 - 2 * r ^ 2) w
  rw [hf]; apply strictMonoOn_of_deriv_pos (convex_Iic 1)
    (fun w _ ↦ (hd w).continuousAt.continuousWithinAt)
  intro w hw; rw [interior_Iic, Set.mem_Iio] at hw; rw [(hd w).deriv]
  nlinarith [sq_nonneg x, sq_pos_of_pos hr,
    mul_pos_of_neg_of_neg (by linarith : w - 1 < 0) (by linarith : 3 * w - 5 < 0)]
/-- Unique root `w ≤ 1` of `cubicImplicit r x w = 0` for `r > 0, x ≥ 0`. -/
theorem existsUnique_cubicImplicit_le_one {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ∃! w : ℝ, w ≤ 1 ∧ cubicImplicit r x w = 0 := by
  have hmono := strictMonoOn_cubicImplicit_w hr x; have hlow : cubicImplicit r x (-2 * x) < 0 := by
    rw [cubicImplicit_def]; linarith [mul_pos (mul_pos (sq_pos_of_pos hr)
      (by linarith : 0 < 2 + 2 * x)) (sq_pos_of_neg (by linarith : -2 * x - 1 < 0))]
  have hhigh : 0 ≤ cubicImplicit r x 1 := by
    rw [cubicImplicit_def]; linarith [show 0 ≤ 2 * x ^ 2 * (x + 1 / 2) by positivity]
  have hcont : ContinuousOn (cubicImplicit r x) (Set.Icc (-2 * x) 1) :=
    (by unfold cubicImplicit; fun_prop : Continuous (cubicImplicit r x)).continuousOn
  obtain ⟨w, hw_mem, hw_eq⟩ :=
    intermediate_value_Icc (by linarith : -2 * x ≤ 1) hcont ⟨hlow.le, hhigh⟩
  exact ⟨w, ⟨hw_mem.2, hw_eq⟩, fun w' hw' ↦ hmono.injOn hw'.1 hw_mem.2 (hw'.2.trans hw_eq.symm)⟩
/-- Infinite branch `w = g₂(x)` of the crunodal cubic `𝒞` in `{x ≥ 0} × (-∞, 1]`. -/
noncomputable def cubicBranch (r x : ℝ) : ℝ :=
  @dite _ (0 < r ∧ 0 ≤ x) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_cubicImplicit_le_one h.1 h.2).choose) (fun _ ↦ 0)
/-- Defining property `cubicBranch r x ≤ 1` and `cubicImplicit r x (cubicBranch r x) = 0`. -/
theorem cubicBranch_spec {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    cubicBranch r x ≤ 1 ∧ cubicImplicit r x (cubicBranch r x) = 0 := by
  classical have h : 0 < r ∧ 0 ≤ x := ⟨hr, hx⟩
  rw [cubicBranch]; split_ifs; exact (existsUnique_cubicImplicit_le_one hr hx).choose_spec.1
/-- Equivalence `cubicImplicit r x w = 0 ↔ w = cubicBranch r x` on `w ≤ 1` for `r > 0, x ≥ 0`. -/
theorem cubicImplicit_eq_zero_iff_cubicBranch {r x w : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hw : w ≤ 1) : cubicImplicit r x w = 0 ↔ w = cubicBranch r x :=
  ⟨fun h0 ↦ (existsUnique_cubicImplicit_le_one hr hx).unique ⟨hw, h0⟩ (cubicBranch_spec hr hx),
    by rintro rfl; exact (cubicBranch_spec hr hx).2⟩
@[simp, grind =] theorem cubicBranch_zero {r : ℝ} (hr : 0 < r) : cubicBranch r 0 = 1 :=
  ((cubicImplicit_eq_zero_iff_cubicBranch hr le_rfl le_rfl).mp
    (by rw [cubicImplicit_def]; ring)).symm
/-- Unique horizontal crossing `cubicBranch r (r ^ (2 / 3)) = 0` for `r > 0`. -/
theorem cubicBranch_rpow_two_thirds {r : ℝ} (hr : 0 < r) :
    cubicBranch r (r ^ ((2 : ℝ) / 3)) = 0 := by
  symm; apply (cubicImplicit_eq_zero_iff_cubicBranch hr (Real.rpow_nonneg hr.le _) zero_le_one).mp
  rw [cubicImplicit_def]; have hr3 : (r ^ ((2 : ℝ) / 3)) ^ 3 = r ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr.le]; norm_num
  linarith [show 2 * (r ^ ((2 : ℝ) / 3)) ^ 2 * (r ^ ((2 : ℝ) / 3) + 0 / 2) =
    2 * (r ^ ((2 : ℝ) / 3)) ^ 3 by ring]
private theorem cubicBranch_lt_one_and_pos_lin {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    cubicBranch r x < 1 ∧ 0 < x + cubicBranch r x / 2 := by
  obtain ⟨hle, h0⟩ := cubicBranch_spec hr hx.le
  have hlt1 : cubicBranch r x < 1 := lt_of_le_of_ne hle fun heq ↦ by
    rw [heq, cubicImplicit_def] at h0; linarith [show 0 < 2 * x ^ 2 * (x + 1 / 2) by positivity]
  have hneg : cubicBranch r x - 1 < 0 := by linarith
  refine ⟨hlt1, by rw [cubicImplicit_def] at h0; nlinarith [sq_pos_of_pos hx, mul_pos (mul_pos
    (sq_pos_of_pos hr) (by linarith : 0 < 2 - cubicBranch r x)) (sq_pos_of_neg hneg)]⟩
/-- Strict anti-monotonicity of `cubicBranch r` on `[0, ∞)` for `r > 0`. -/
theorem strictAntiOn_cubicBranch {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (cubicBranch r) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt; rcases eq_or_lt_of_le hx₁ with rfl | hx₁_pos
  · rw [cubicBranch_zero hr]; exact (cubicBranch_lt_one_and_pos_lin hr hlt).1
  · obtain ⟨hw₁_le, hw₁_0⟩ := cubicBranch_spec hr hx₁
    obtain ⟨hw₂_le, hw₂_0⟩ := cubicBranch_spec hr hx₂
    have hgt : cubicImplicit r x₂ (cubicBranch r x₂) < cubicImplicit r x₂ (cubicBranch r x₁) := by
      rw [hw₂_0, ← hw₁_0, cubicImplicit_def, cubicImplicit_def]
      nlinarith [(cubicBranch_lt_one_and_pos_lin hr hx₁_pos).2,
        pow_lt_pow_left₀ hlt hx₁_pos.le (by norm_num : 2 ≠ 0)]
    by_contra! hle
    exact not_le_of_gt hgt ((strictMonoOn_cubicImplicit_w hr x₂).monotoneOn hw₁_le hw₂_le hle)
private theorem continuousAt_cubicBranch {r x₀ : ℝ} (hr : 0 < r) (hx₀ : 0 < x₀) :
    ContinuousAt (cubicBranch r) x₀ := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set w₀ := cubicBranch r x₀; have hw₀_lt : w₀ < 1 := (cubicBranch_lt_one_and_pos_lin hr hx₀).1
  set η := min (ε / 2) ((1 - w₀) / 2); have hη_pos : 0 < η := lt_min (half_pos hε) (by linarith)
  have hw_hi : w₀ + η ≤ 1 := by linarith [min_le_right (ε / 2) ((1 - w₀) / 2)]
  have hmono := strictMonoOn_cubicImplicit_w hr x₀
  have hneg : cubicImplicit r x₀ (w₀ - η) < 0 := (cubicBranch_spec hr hx₀.le).2 ▸
    hmono (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr hw₀_lt.le) (by linarith)
  have hpos : 0 < cubicImplicit r x₀ (w₀ + η) := (cubicBranch_spec hr hx₀.le).2 ▸
    hmono (Set.mem_Iic.mpr hw₀_lt.le) (Set.mem_Iic.mpr hw_hi) (by linarith)
  have hc : ∀ v, ContinuousAt (fun x ↦ cubicImplicit r x v) x₀ := fun v ↦
    (by unfold cubicImplicit; fun_prop : Continuous fun x ↦ cubicImplicit r x v).continuousAt
  filter_upwards [lt_mem_nhds hx₀, (hc (w₀ - η)).eventually (gt_mem_nhds hneg),
    (hc (w₀ + η)).eventually (lt_mem_nhds hpos)] with x hx h1 h2
  obtain ⟨hwx_le, hwx_0⟩ := cubicBranch_spec hr hx.le; have hmx := strictMonoOn_cubicImplicit_w hr x
  have hgt_w : w₀ - η < cubicBranch r x := by
    by_contra! hle; linarith [hmx.monotoneOn hwx_le (Set.mem_Iic.mpr (by linarith)) hle]
  have hlt_w : cubicBranch r x < w₀ + η := by
    by_contra! hge; linarith [hmx.monotoneOn hw_hi hwx_le hge]
  rw [Real.dist_eq, abs_lt]; have := min_le_left (ε / 2) ((1 - w₀) / 2)
  exact ⟨by linarith, by linarith⟩
private theorem hasDerivAt_of_cubicImplicit {f : ℝ → ℝ} {r x₀ : ℝ}
    (hx₀ : 0 < x₀) (hcont : ContinuousAt f x₀) (hf_lt : f x₀ < 1)
    (hf0 : ∀ x > 0, cubicImplicit r x (f x) = 0) :
    HasDerivAt f
      (-(2 * x₀ * (3 * x₀ + f x₀)) / (x₀ ^ 2 + r ^ 2 * (f x₀ - 1) * (3 * f x₀ - 5))) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]; set w₀ := f x₀
  set A : ℝ → ℝ := fun h ↦ 2 * ((x₀ + h) ^ 2 + (x₀ + h) * x₀ + x₀ ^ 2) + (2 * x₀ + h) * f (x₀ + h)
  set B : ℝ → ℝ := fun h ↦
    x₀ ^ 2 + r ^ 2 * ((f (x₀ + h)) ^ 2 + f (x₀ + h) * w₀ + w₀ ^ 2 - 4 * (f (x₀ + h) + w₀) + 5)
  have hadd : Filter.Tendsto (fun h ↦ x₀ + h) (nhds 0) (nhds x₀) := by
    simpa [add_zero] using (by fun_prop : Continuous fun h : ℝ ↦ x₀ + h).tendsto 0
  have hw_cont : Filter.Tendsto (fun h ↦ f (x₀ + h)) (nhds 0) (nhds w₀) := hcont.tendsto.comp hadd
  have hA_lim : Filter.Tendsto A (nhds 0) (nhds (2 * x₀ * (3 * x₀ + w₀))) := by
    rw [show 2 * x₀ * (3 * x₀ + w₀) =
      2 * ((x₀ + 0) ^ 2 + (x₀ + 0) * x₀ + x₀ ^ 2) + (2 * x₀ + 0) * w₀ by ring]
    exact ((by fun_prop : Continuous fun h : ℝ ↦
      2 * ((x₀ + h) ^ 2 + (x₀ + h) * x₀ + x₀ ^ 2)).tendsto 0).add
      (((by fun_prop : Continuous fun h : ℝ ↦ 2 * x₀ + h).tendsto 0).mul hw_cont)
  have hB0_pos : 0 < x₀ ^ 2 + r ^ 2 * (w₀ - 1) * (3 * w₀ - 5) := by
    nlinarith [sq_pos_of_pos hx₀, sq_nonneg r,
      mul_pos_of_neg_of_neg (by linarith : w₀ - 1 < 0) (by linarith : 3 * w₀ - 5 < 0)]
  have hB_lim : Filter.Tendsto B (nhds 0) (nhds (x₀ ^ 2 + r ^ 2 * (w₀ - 1) * (3 * w₀ - 5))) := by
    rw [show x₀ ^ 2 + r ^ 2 * (w₀ - 1) * (3 * w₀ - 5) =
      x₀ ^ 2 + r ^ 2 * (w₀ ^ 2 + w₀ * w₀ + w₀ ^ 2 - 4 * (w₀ + w₀) + 5) by ring]
    exact ((by fun_prop : Continuous fun w : ℝ ↦ x₀ ^ 2 + r ^ 2 * (w ^ 2 + w * w₀ + w₀ ^ 2 -
      4 * (w + w₀) + 5)).tendsto w₀).comp hw_cont
  refine ((hA_lim.neg.div hB_lim hB0_pos.ne').mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds ((hadd.eventually (lt_mem_nhds hx₀)).and
    (hB_lim.eventually (isOpen_ne.mem_nhds hB0_pos.ne'))), self_mem_nhdsWithin] with h ⟨hxh, hB⟩ hh
  have hh_ne : h ≠ 0 := hh
  have hsub : cubicImplicit r (x₀ + h) (f (x₀ + h)) - cubicImplicit r x₀ w₀ = 0 := by
    rw [hf0 (x₀ + h) hxh, hf0 x₀ hx₀, sub_self]
  rw [cubicImplicit_def, cubicImplicit_def] at hsub
  have hrel : h * A h + (f (x₀ + h) - w₀) * B h = 0 := by
    dsimp only [A, B]; linarith [show 2 * (x₀ + h) ^ 2 * (x₀ + h + f (x₀ + h) / 2) -
      r ^ 2 * (2 - f (x₀ + h)) * (f (x₀ + h) - 1) ^ 2 -
      (2 * x₀ ^ 2 * (x₀ + w₀ / 2) - r ^ 2 * (2 - w₀) * (w₀ - 1) ^ 2) =
      h * (2 * ((x₀ + h) ^ 2 + (x₀ + h) * x₀ + x₀ ^ 2) + (2 * x₀ + h) * f (x₀ + h)) +
      (f (x₀ + h) - w₀) * (x₀ ^ 2 + r ^ 2 * ((f (x₀ + h)) ^ 2 +
        f (x₀ + h) * w₀ + w₀ ^ 2 - 4 * (f (x₀ + h) + w₀) + 5)) by ring]
  change -A h / B h = h⁻¹ * (f (x₀ + h) - w₀); rw [div_eq_iff hB]; apply mul_left_cancel₀ hh_ne
  rw [show h * (h⁻¹ * (f (x₀ + h) - w₀) * B h) = (f (x₀ + h) - w₀) * B h by field_simp [hh_ne]]
  linarith
/-- Derivative of `cubicBranch r` at `x₀ > 0` obtained by implicit differentiation. -/
theorem hasDerivAt_cubicBranch {r x₀ : ℝ} (hr : 0 < r) (hx₀ : 0 < x₀) :
    HasDerivAt (cubicBranch r) (-(2 * x₀ * (3 * x₀ + cubicBranch r x₀)) /
      (x₀ ^ 2 + r ^ 2 * (cubicBranch r x₀ - 1) * (3 * cubicBranch r x₀ - 5))) x₀ :=
  hasDerivAt_of_cubicImplicit hx₀ (continuousAt_cubicBranch hr hx₀)
    (cubicBranch_lt_one_and_pos_lin hr hx₀).1 fun _ hx ↦ (cubicBranch_spec hr hx.le).2
/-- Derivative of `cubicBranch r` stays strictly below `cubicAsymptoteSlope r` for `x > 0`. -/
theorem deriv_cubicBranch_lt_asymptoteSlope {r x : ℝ} (hr : r ∈ Set.Ioo 0 1) (hx : 0 < x) :
    deriv (cubicBranch r) x < cubicAsymptoteSlope r := by
  obtain ⟨hr0, hr1⟩ := hr; obtain ⟨hμ_eq, hμ_gt, hμ_lt⟩ := cubicAsymptoteSlope_spec ⟨hr0, hr1⟩
  set μ := cubicAsymptoteSlope r; set t_r := -μ; have htr_eq : r ^ 2 * t_r ^ 3 + t_r - 2 = 0 := by
    dsimp [t_r]; linarith [show (-μ) ^ 3 = -μ ^ 3 by ring]
  have htr_gt1 : 1 < t_r := by dsimp [t_r]; linarith
  have htr_lt_inv : t_r < 1 / r := by dsimp [t_r]; linarith [show -(1 / r) = -1 / r by ring]
  set w := cubicBranch r x; have hw_lt : w < 1 := (cubicBranch_lt_one_and_pos_lin hr0 hx).1
  obtain ⟨hD_ne, -, hlin, hx_div, hw_div⟩ :=
    cubic_param_of_ne_zero ⟨hr0, hr1⟩ hx.ne' (cubicBranch_spec hr0 hx.le).2
  change w = _ at hw_div; set t := (1 - w) / x; have ht_pos : 0 < t := div_pos (by linarith) hx
  set D := r ^ 2 * t ^ 3 + t - 2; set X := 1 - r ^ 2 * t ^ 2; set W := 2 * (r ^ 2 * t ^ 3 - 1)
  have ht_gt_tr : t_r < t := by
    by_contra! hle; have hD_le : D ≤ 0 := by dsimp [D]; nlinarith [pow_le_pow_left₀ ht_pos.le hle 3]
    have hrt : r * t < 1 := by linarith [(lt_div_iff₀ hr0).mp (lt_of_le_of_lt hle htr_lt_inv)]
    linarith [mul_nonpos_of_nonneg_of_nonpos hx.le hD_le,
      show 0 < X by dsimp [X]; nlinarith [mul_pos hr0 ht_pos]]
  have hD_pos : 0 < D := by
    dsimp [D]; nlinarith [pow_lt_pow_left₀ ht_gt_tr (by linarith) (by norm_num : 3 ≠ 0)]
  have hX_pos : 0 < X := hlin ▸ mul_pos hx hD_pos
  have hgw_pos : 0 < x ^ 2 + r ^ 2 * (w - 1) * (3 * w - 5) := by
    nlinarith [sq_pos_of_pos hx, sq_pos_of_pos hr0,
      mul_pos_of_neg_of_neg (by linarith : w - 1 < 0) (by linarith : 3 * w - 5 < 0)]
  rw [(hasDerivAt_cubicBranch hr0 hx).deriv]
  change -(2 * x * (3 * x + w)) / (x ^ 2 + r ^ 2 * (w - 1) * (3 * w - 5)) < μ
  rw [show μ = -t_r by simp [t_r], div_lt_iff₀ hgw_pos]
  suffices hpos : 0 < D ^ 2 * (2 * x * (3 * x + w) - t_r * (x ^ 2 + r ^ 2 * (w - 1) * (3 * w - 5)))
    from by nlinarith [sq_pos_of_pos hD_pos]
  have hhom : D ^ 2 * (2 * x * (3 * x + w) - t_r * (x ^ 2 + r ^ 2 * (w - 1) * (3 * w - 5))) =
      2 * X * (3 * X + W) - t_r * (X ^ 2 + r ^ 2 * (W - D) * (3 * W - 5 * D)) := by
    rw [hx_div, hw_div]; field_simp [hD_pos.ne']
  have hcomb : 2 * X * (3 * X + W) - t_r * (X ^ 2 + r ^ 2 * (W - D) * (3 * W - 5 * D)) =
      X * (t - t_r) * r ^ 2 * (4 * t ^ 2 - 4 * t - t_r * t - t_r ^ 2 +
        r ^ 2 * t_r * t ^ 3 + r ^ 2 * t_r ^ 2 * t ^ 2) := by
    have hmul0 : X * (r ^ 2 * t_r ^ 2 - 1 + (t - t_r) * r ^ 2 * (t + t_r)) *
        (r ^ 2 * t_r ^ 3 + t_r - 2) = 0 := by rw [htr_eq, mul_zero]
    dsimp [X, D, W] at hmul0 ⊢; linear_combination hmul0
  have hr2tr3 : 2 - t_r = r ^ 2 * t_r ^ 3 := by linarith
  have hb1 : (2 - t_r) * t < r ^ 2 * t_r * t ^ 3 := by
    rw [hr2tr3]; nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht_gt_tr (by linarith)
      (by norm_num : 2 ≠ 0)) (by positivity : 0 < r ^ 2 * t_r * t)]
  have hb2 : (2 - t_r) * t < r ^ 2 * t_r ^ 2 * t ^ 2 := by
    rw [hr2tr3]; nlinarith [mul_lt_mul_of_pos_left ht_gt_tr (by positivity : 0 < r^2 * t_r^2 * t)]
  rw [hhom, hcomb]; refine mul_pos (mul_pos (mul_pos hX_pos (by linarith)) (sq_pos_of_pos hr0)) ?_
  linarith [mul_pos (by linarith : 0 < t - t_r) (by linarith : 0 < 4 * t + t_r)]
private theorem hasDerivAt_cubic_sub_hyperbola {r α x : ℝ}
    (hr : r ∈ Set.Ioo 0 1) (hα : 0 ≤ α) (hx : r / (α + 1) < x) :
    let c := cubicAsymptoteSlope r + 1 / (α + 1)
    HasDerivAt (fun z ↦ cubicBranch r z - hyperbolaBranch r α z)
      (deriv (cubicBranch r) x - deriv (hyperbolaBranch r α) x) x ∧
      deriv (cubicBranch r) x - deriv (hyperbolaBranch r α) x < c ∧ c < 0 := by
  intro c; have hα1 := (by linarith : 0 < α + 1); have hx0 := lt_trans (div_pos hr.1 hα1) hx
  have hden := sub_pos.mpr ((div_lt_iff₀' hα1).mp hx); have hd2 := hasDerivAt_cubicBranch hr.1 hx0
  have hd1 := hasDerivAt_hyperbolaBranch hα1.ne' hden.ne'
  refine ⟨by convert hd2.sub hd1 using 1; rw [hd2.deriv, hd1.deriv], ?_, ?_⟩
  · dsimp [c]; linarith [deriv_cubicBranch_lt_asymptoteSlope hr hx0,
      neg_one_div_lt_deriv_hyperbolaBranch hr.1 hα hx, show -1 / (α + 1) = -(1 / (α + 1)) by ring]
  · dsimp [c]; linarith [(cubicAsymptoteSlope_spec hr).2.2,
      div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ α + 1) hα1.le]
private theorem strictAntiOn_cubic_sub_hyperbola {r α : ℝ} (hr : r ∈ Set.Ioo 0 1) (hα : 0 ≤ α) :
    StrictAntiOn (fun z ↦ cubicBranch r z - hyperbolaBranch r α z) (Set.Ioi (r / (α + 1))) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun x hx ↦ (hasDerivAt_cubic_sub_hyperbola hr hα hx).1.continuousAt.continuousWithinAt)
    fun x hx ↦ by
      rw [interior_Ioi] at hx; obtain ⟨hd, hlt, hc⟩ := hasDerivAt_cubic_sub_hyperbola hr hα hx
      rw [hd.deriv]; exact lt_trans hlt hc
/-- Unique intersection of the hyperbola `ℋ` and crunodal cubic `𝒞` in `{x > 0} × {w ≤ 1}`. -/
theorem existsUnique_symmCurvesInter {r α : ℝ} (hr : r ∈ Set.Ioo 0 1) (hα : 0 ≤ α) : ∃! p : ℝ × ℝ,
      0 < p.1 ∧ p.2 ≤ 1 ∧ hyperbolaImplicit r α p.1 p.2 = 0 ∧ cubicImplicit r p.1 p.2 = 0 := by
  obtain ⟨hr0, hr1⟩ := hr; have hα1 := add_pos_of_nonneg_of_pos hα one_pos
  set xA := r / (α + 1); have hxA : 0 < xA := div_pos hr0 hα1
  set d : ℝ → ℝ := fun x ↦ cubicBranch r x - hyperbolaBranch r α x
  set c := cubicAsymptoteSlope r + 1 / (α + 1); set B := cubicBranch r (xA + 1)
  have hd_anti := strictAntiOn_cubic_sub_hyperbola ⟨hr0, hr1⟩ hα
  have hB_lt : B < 1 := (cubicBranch_lt_one_and_pos_lin hr0 (by linarith)).1
  set u := min (α + 1) (xA / (2 * (1 - B)))
  have hu_pos : 0 < u := lt_min hα1 (div_pos hxA (by linarith)); set xL := (r + u) / (α + 1)
  have hxL_gt : xA < xL := (div_lt_div_iff_of_pos_right hα1).mpr (by linarith)
  have hd_low : 0 < d xL := by
    have hu1 : u ≤ α + 1 := min_le_left _ _; have hxL_le : xL ≤ xA + 1 := by
      dsimp [xL, xA]; rw [show r / (α + 1) + 1 = (r + (α + 1)) / (α + 1) by field_simp [hα1.ne']]
      exact (div_le_div_iff_of_pos_right hα1).mpr (by linarith)
    have hcb := (strictAntiOn_cubicBranch hr0).antitoneOn (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) hxL_le
    have hden_eq : (α + 1) * xL - r = u := by dsimp [xL]; field_simp [hα1.ne']; ring
    have h1B : 1 - B ≠ 0 := sub_ne_zero.mpr (ne_of_gt hB_lt)
    have hu_mul : u * (1 - B) ≤ xA / 2 := by
      have h := mul_le_mul_of_nonneg_right (min_le_right (α + 1) (xA / (2 * (1 - B))))
        (by linarith : 0 ≤ 1 - B)
      linarith [show xA / (2 * (1 - B)) * (1 - B) = xA / 2 by field_simp [h1B]]
    have hnum_gt : xA < xL * (xL + 1) := by
      simpa using mul_lt_mul'' hxL_gt (by linarith [lt_trans hxA hxL_gt]) hxA.le zero_le_one
    have hhb : hyperbolaBranch r α xL < B := by
      rw [hyperbolaBranch_eq, hden_eq, div_lt_iff₀ hu_pos]; nlinarith
    dsimp [d]; linarith
  have hc_neg : c < 0 := (hasDerivAt_cubic_sub_hyperbola ⟨hr0, hr1⟩ hα hxL_gt).2.2
  set xH := xL + (d xL + 1) / (-c); have hxH_gt : xL < xH := by
    dsimp [xH]; linarith [div_pos (by linarith : 0 < d xL + 1) (by linarith : 0 < -c)]
  have hcont_d : ContinuousOn d (Set.Icc xL xH) := fun x hx ↦ (hasDerivAt_cubic_sub_hyperbola
    ⟨hr0, hr1⟩ hα (lt_of_lt_of_le hxL_gt hx.1)).1.continuousAt.continuousWithinAt
  have hd_high : d xH < 0 := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope d
      (fun z ↦ deriv (cubicBranch r) z - deriv (hyperbolaBranch r α) z) hxH_gt hcont_d
      fun z hz ↦ (hasDerivAt_cubic_sub_hyperbola ⟨hr0, hr1⟩ hα (lt_trans hxL_gt hz.1)).1
    have hlt_c := (hasDerivAt_cubic_sub_hyperbola ⟨hr0, hr1⟩ hα (lt_trans hxL_gt hξ.1)).2.1
    have hdiv := (div_lt_iff₀ (sub_pos.mpr hxH_gt)).mp (hslope ▸ hlt_c)
    linarith [show c * (xH - xL) = -(d xL + 1) by dsimp [xH]; field_simp [hc_neg.ne]; ring]
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hxH_gt.le hcont_d.neg
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (-d xL) (-d xH))
  have hx₀_gt : xA < x₀ := lt_of_lt_of_le hxL_gt hx₀_mem.1; have hx₀_pos := lt_trans hxA hx₀_gt
  set w₀ := cubicBranch r x₀; have hw₀_le : w₀ ≤ 1 := (cubicBranch_spec hr0 hx₀_pos.le).1
  refine ⟨(x₀, w₀), ⟨hx₀_pos, hw₀_le, (hyperbolaImplicit_eq_zero_iff hα hx₀_pos hw₀_le).mpr
    ⟨hx₀_gt, sub_eq_zero.mp (neg_eq_zero.mp hx₀_eq)⟩, (cubicBranch_spec hr0 hx₀_pos.le).2⟩, ?_⟩
  rintro ⟨x, w⟩ ⟨hx_pos, hw_le, hhyp, hcub⟩
  obtain ⟨hx_gt, hw_hb⟩ := (hyperbolaImplicit_eq_zero_iff hα hx_pos hw_le).mp hhyp
  have hw_cb := (cubicImplicit_eq_zero_iff_cubicBranch hr0 hx_pos.le hw_le).mp hcub
  have hx_eq : x = x₀ := hd_anti.injOn hx_gt hx₀_gt (by dsimp [d]; linarith [neg_eq_zero.mp hx₀_eq])
  exact Prod.ext hx_eq (by rw [hw_cb, hx_eq])
/-- Abscissa `x₀` of the unique intersection of `ℋ` and `𝒞` in `{x > 0} × {w ≤ 1}`. -/
noncomputable def symmCurvesInterX (r α : ℝ) : ℝ := @dite _ (r ∈ Set.Ioo 0 1 ∧ 0 ≤ α)
  (Classical.propDecidable _) (fun h ↦ (existsUnique_symmCurvesInter h.1 h.2).choose.1) (fun _ ↦ 0)
/-- Ordinate `w₀` of the unique intersection of `ℋ` and `𝒞` in `{x > 0} × {w ≤ 1}`. -/
noncomputable def symmCurvesInterW (r α : ℝ) : ℝ := @dite _ (r ∈ Set.Ioo 0 1 ∧ 0 ≤ α)
  (Classical.propDecidable _) (fun h ↦ (existsUnique_symmCurvesInter h.1 h.2).choose.2) (fun _ ↦ 0)
/-- Bounds, branch identities, and uniqueness characterization of
`(symmCurvesInterX r α, symmCurvesInterW r α)`. -/
theorem symmCurvesInter_spec {r α : ℝ} (hr : r ∈ Set.Ioo 0 1) (hα : 0 ≤ α) :
    r / (α + 1) < symmCurvesInterX r α ∧ symmCurvesInterW r α < α / (α + 1) ∧
      symmCurvesInterW r α < 1 ∧ symmCurvesInterW r α = hyperbolaBranch r α (symmCurvesInterX r α) ∧
      symmCurvesInterW r α = cubicBranch r (symmCurvesInterX r α) ∧
      hyperbolaImplicit r α (symmCurvesInterX r α) (symmCurvesInterW r α) = 0 ∧
      cubicImplicit r (symmCurvesInterX r α) (symmCurvesInterW r α) = 0 ∧
      ∀ x w, 0 < x → w ≤ 1 → hyperbolaImplicit r α x w = 0 → cubicImplicit r x w = 0 →
        x = symmCurvesInterX r α ∧ w = symmCurvesInterW r α := by
  classical have hcond : r ∈ Set.Ioo 0 1 ∧ 0 ≤ α := ⟨hr, hα⟩
  set p := (existsUnique_symmCurvesInter hr hα).choose with hp_def
  have hchoose := (existsUnique_symmCurvesInter hr hα).choose_spec; rw [← hp_def] at hchoose
  have hx_eq : symmCurvesInterX r α = p.1 := by rw [symmCurvesInterX]; split_ifs; rfl
  have hw_eq : symmCurvesInterW r α = p.2 := by rw [symmCurvesInterW]; split_ifs; rfl
  obtain ⟨hx_pos, hw_le, hhyp, hcub⟩ := hchoose.1
  rw [← hx_eq] at hx_pos hhyp hcub; rw [← hw_eq] at hw_le hhyp hcub
  obtain ⟨hx_gt, hw_hb⟩ := (hyperbolaImplicit_eq_zero_iff hα hx_pos hw_le).mp hhyp
  have hw_cb := (cubicImplicit_eq_zero_iff_cubicBranch hr.1 hx_pos.le hw_le).mp hcub
  obtain ⟨hw_lt_a, hw_lt_1⟩ := hyperbolaBranch_lt_alpha_div hr.1 hα hx_gt
  rw [← hw_hb] at hw_lt_a hw_lt_1
  refine ⟨hx_gt, hw_lt_a, hw_lt_1, hw_hb, hw_cb, hhyp, hcub, fun x w hx hw hh hc ↦ ?_⟩
  exact ⟨(congrArg Prod.fst (hchoose.2 (x, w) ⟨hx, hw, hh, hc⟩)).trans hx_eq.symm,
    (congrArg Prod.snd (hchoose.2 (x, w) ⟨hx, hw, hh, hc⟩)).trans hw_eq.symm⟩
/-- Sign trichotomy of `symmCurvesInterW r α` against the threshold `r^(1/3) + r^(2/3)`. -/
theorem symmCurvesInterW_trichotomy {r α : ℝ} (hr : r ∈ Set.Ioo 0 1) (hα : 0 ≤ α) :
    (0 < symmCurvesInterW r α ↔ r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α) ∧
      (symmCurvesInterW r α = 0 ↔ r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) = α) ∧
      (symmCurvesInterW r α < 0 ↔ α < r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3)) := by
  obtain ⟨hx₀_gt, -, -, hw₀_hb, hw₀_cb, -, -, -⟩ := symmCurvesInter_spec hr hα
  have hα1 := add_pos_of_nonneg_of_pos hα one_pos; set xC := r ^ ((2 : ℝ) / 3)
  have hxC_pos : 0 < xC := Real.rpow_pos_of_pos hr.1 _; have hr_lt_xC : r < xC := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt hr.1 hr.2 (by norm_num : (2 : ℝ) / 3 < 1)
  have hxC_gt : r / (α + 1) < xC := lt_of_le_of_lt (div_le_self hr.1.le (by linarith)) hr_lt_xC
  have hr_prod : xC * r ^ ((1 : ℝ) / 3) = r := by dsimp [xC]; rw [← Real.rpow_add hr.1]; norm_num
  have hdenC : 0 < (α + 1) * xC - r := sub_pos.mpr ((div_lt_iff₀' hα1).mp hxC_gt)
  have hhb_C : hyperbolaBranch r α xC =
      xC * (α - (r ^ ((1 : ℝ) / 3) + xC)) / ((α + 1) * xC - r) := by
    rw [hyperbolaBranch_eq]; congr 1
    linarith [show xC * (α - (r ^ ((1 : ℝ) / 3) + xC)) = xC * (α - xC) - xC * r ^ ((1 : ℝ) / 3) by
      ring]
  have hanti_cb := strictAntiOn_cubicBranch hr.1; have hcb_C := cubicBranch_rpow_two_thirds hr.1
  have hd_anti := strictAntiOn_cubic_sub_hyperbola hr hα
  have hx0_pos := lt_trans (div_pos hr.1 hα1) hx₀_gt
  have hd_x0 : cubicBranch r (symmCurvesInterX r α) -
      hyperbolaBranch r α (symmCurvesInterX r α) = 0 := by linarith
  have hpos : 0 < symmCurvesInterW r α ↔ r ^ ((1 : ℝ) / 3) + xC < α := by
    rw [hw₀_cb, ← hcb_C, hanti_cb.lt_iff_gt hxC_pos.le hx0_pos.le,
      ← hd_anti.lt_iff_gt hxC_gt hx₀_gt, hd_x0, hcb_C, zero_sub, neg_lt_zero, hhb_C,
      div_pos_iff_of_pos_right hdenC]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hxC_pos (by linarith)⟩
  have hneg : symmCurvesInterW r α < 0 ↔ α < r ^ ((1 : ℝ) / 3) + xC := by
    rw [hw₀_cb, ← hcb_C, hanti_cb.lt_iff_gt hx0_pos.le hxC_pos.le,
      ← hd_anti.lt_iff_gt hx₀_gt hxC_gt, hd_x0, hcb_C, zero_sub, neg_pos, hhb_C, div_neg_iff]
    exact ⟨fun h ↦ by nlinarith [h.resolve_left fun h1 ↦ by linarith [h1.2]],
      fun h ↦ Or.inr ⟨mul_neg_of_pos_of_neg hxC_pos (by linarith), hdenC⟩⟩
  exact ⟨hpos, ⟨fun h ↦ le_antisymm (not_lt.mp (mt hneg.mpr (by linarith)))
    (not_lt.mp (mt hpos.mpr (by linarith))), fun h ↦ le_antisymm
    (not_lt.mp (mt hpos.mp (by linarith))) (not_lt.mp (mt hneg.mp (by linarith)))⟩, hneg⟩
/-- Positivity equivalence `0 < symmCurvesInterW r α ↔ r^(1/3) + r^(2/3) < α`. -/
theorem symmCurvesInterW_pos_iff {r α : ℝ} (hr : r ∈ Set.Ioo 0 1) (hα : 0 ≤ α) :
    0 < symmCurvesInterW r α ↔ r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α :=
  (symmCurvesInterW_trichotomy hr hα).1
/-- Strict discriminant inequality `4 r < α²` whenever `r^(1/3) + r^(2/3) ≤ α`. -/
theorem four_mul_lt_sq_of_rpow_sum_le {r α : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hα : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) ≤ α) : 4 * r < α ^ 2 := by
  set a := r ^ ((1 : ℝ) / 3); have ha_pos := Real.rpow_pos_of_pos hr.1 ((1 : ℝ) / 3)
  have ha_lt1 : a < 1 := Real.rpow_lt_one hr.1.le hr.2 (by norm_num)
  have ha2 : r ^ ((2 : ℝ) / 3) = a ^ 2 := by
    dsimp [a]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.1.le]; norm_num
  have ha3 : a ^ 3 = r := by
    dsimp [a]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr.1.le]; norm_num
  rw [ha2] at hα; refine lt_of_lt_of_le ?_ (by nlinarith : (a + a ^ 2) ^ 2 ≤ α ^ 2)
  rw [← ha3]; linarith [mul_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos (by linarith : 0 < 1 - a)),
    show (a + a ^ 2) ^ 2 - 4 * a ^ 3 = a ^ 2 * (1 - a) ^ 2 by ring]
/-- Interlacing equivalence `φ₁⁻ < r^(2/3) < φ₁⁺ ↔ r^(1/3) + r^(2/3) < α` when `4 r < α²`. -/
theorem interlacing_rpow_two_thirds_iff {r α : ℝ}
    (hr : r ∈ Set.Ioo 0 1) (hα : 0 < α) (hdisc : 4 * r < α ^ 2) :
    ((α - Real.sqrt (α ^ 2 - 4 * r)) / 2 < r ^ ((2 : ℝ) / 3) ∧
      r ^ ((2 : ℝ) / 3) < (α + Real.sqrt (α ^ 2 - 4 * r)) / 2) ↔
      r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α := by
  set xC := r ^ ((2 : ℝ) / 3); have hxC_pos : 0 < xC := Real.rpow_pos_of_pos hr.1 _
  have hr_prod : xC * r ^ ((1 : ℝ) / 3) = r := by dsimp [xC]; rw [← Real.rpow_add hr.1]; norm_num
  have hxC2_lt_r : xC ^ 2 < r := by
    dsimp [xC]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.1.le]
    simpa using Real.rpow_lt_rpow_of_exponent_gt hr.1 hr.2 (by norm_num : (1 : ℝ) < 2 / 3 * 2)
  have h2xC_lt : 2 * xC < α := by
    have hlt := sq_lt_sq.mp (by linarith : (2 * xC) ^ 2 < α ^ 2)
    rwa [abs_of_pos (by positivity), abs_of_pos hα] at hlt
  have hS_pos := Real.sqrt_pos.mpr (by linarith : 0 < α ^ 2 - 4 * r)
  have hS_sq := Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  have hprod4 : 4 * xC * (r ^ ((1 : ℝ) / 3) + xC - α) = (α - 2 * xC) ^ 2 - (α ^ 2 - 4 * r) := by
    linarith [show 4 * xC * (r ^ ((1 : ℝ) / 3) + xC - α) =
      4 * (xC * r ^ ((1 : ℝ) / 3)) + 4 * xC ^ 2 - 4 * α * xC by ring]
  refine ⟨fun h ↦ ?_, fun hlt_sum ↦ ⟨?_, by linarith⟩⟩
  · nlinarith [pow_lt_pow_left₀ (by linarith [h.1] : α - 2 * xC < Real.sqrt (α ^ 2 - 4 * r))
      (by linarith) (by norm_num : 2 ≠ 0)]
  · have hlt := sq_lt_sq.mp (show (α - 2 * xC) ^ 2 < (Real.sqrt (α ^ 2 - 4 * r)) ^ 2 by
      nlinarith [mul_neg_of_pos_of_neg (by positivity : 0 < 4 * xC)
        (by linarith : r ^ ((1 : ℝ) / 3) + xC - α < 0)])
    rw [abs_of_pos (by linarith), abs_of_pos hS_pos] at hlt; linarith
end Papers.arxiv_2403_16905
