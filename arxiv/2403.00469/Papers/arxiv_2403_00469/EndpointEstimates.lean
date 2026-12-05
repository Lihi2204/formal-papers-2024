module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Tóth, "On an estimate on Götzky's
   domain", arXiv:2403.00469, https://arxiv.org/abs/2403.00469. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Endpoint Estimates on Götzky's Domain

This file formalizes the parallelogram-to-vertex maximization reduction, the quadratic height
criterion, and the eight analytic propositions governing the neighborhoods of the endpoints
$\varphi^{-1}$ and $\varphi$ in Dávid Tóth's paper *"On an estimate on Götzky's domain"*
(`arXiv:2403.00469`, Sections 2.2, 2.4, and 2.7), proved under standard Lean axioms.

## Main declarations

- `normSqFunc`, `parallelogramPlane`, `edgeFuncG`, `edgeFuncH`, `shiftedG`: the norm-squared
  function $f_{y_1, y_2}$ and boundary restrictions on the parallelogram $P_a$.
- `vertexG₁`, `vertexG₂`, `vertexDelta`: vertex values of $g_{y_1, y_2}$ for $d_K = 5$ and
  their closed-form difference $\Delta_{a,b,c}$.
- `auxH`, `quadBoundR`, `quadBoundR_reduction`: the auxiliary criterion $H_a(c)$ and quadratic
  lower-bound criterion $R(\lambda, \mu) \ge 0$.
- `parallelogram_max_le_vertices`: reduces the maximum of $f_{y_1,y_2} - y_1^2 y_2^2$ on
  $P_a$ to the vertices once the edge maxima occur at endpoints.
- `edgeFuncG_max_at_endpoint`, `edgeFuncH_max_at_endpoint`: endpoint maximization along the
  two boundary edges, with strict inequality on the open segments.
- `rightParamA_mem_Ioo_and_auxH_nonneg`, `vertexDelta_right_nonneg`, `rightEndpointG₁`,
  `rightEndpointG₁_def`, `deriv_rightEndpointG₁_pos`, `strictMonoOn_rightEndpointG₁`,
  `endpoint_right_bound`: estimates near the right endpoint $c = \varphi$.
- `leftParamA_mem_Ioo_and_auxH_nonneg`, `vertexDelta_left_nonpos`, `leftEndpointG₂`,
  `leftEndpointG₂_def`, `deriv_leftEndpointG₂_neg`, `strictAntiOn_leftEndpointG₂`,
  `endpoint_left_bound`: estimates near the left endpoint $c = \varphi^{-1}$.

## Source correspondence

- Section 2.2 (`2_2_outline_of_proof.tex`): `(b, c)`-form of $f_{y_1,y_2}$ and the quadratic
  bound `quadBoundR_reduction`.
- Section 2.4 (`2_4_proof_near_the_endpoints.tex`): parallelogram maximization, all eight
  endpoint propositions, and the height bounds on $[1.48, \varphi]$ and $[\varphi^{-1}, 0.68]$.
- Section 2.7 (`2_7_proofs_of_propositions.tex`): proofs of the eight propositions via
  elementary polynomial calculus and monotonicity.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_00469

open Set

/-! ### Core functions, parallelogram, and quadratic criterion -/

/-- The norm-squared function $f_{y_1, y_2}(x_1, x_2) = |z_1 z_2|^2$ for $z_k = x_k + i y_k$. -/
def normSqFunc (y₁ y₂ x₁ x₂ : ℝ) : ℝ :=
  x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * y₂ ^ 2 + x₂ ^ 2 * y₁ ^ 2 + y₁ ^ 2 * y₂ ^ 2

/-- Definitional unfolding of `normSqFunc`. -/
theorem normSqFunc_def (y₁ y₂ x₁ x₂ : ℝ) :
    normSqFunc y₁ y₂ x₁ x₂ =
      x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * y₂ ^ 2 + x₂ ^ 2 * y₁ ^ 2 + y₁ ^ 2 * y₂ ^ 2 :=
  rfl

/-- Symmetry of `normSqFunc` under simultaneous negation of `(x₁, x₂)`. -/
theorem normSqFunc_neg (y₁ y₂ x₁ x₂ : ℝ) :
    normSqFunc y₁ y₂ (-x₁) (-x₂) = normSqFunc y₁ y₂ x₁ x₂ := by
  simp only [normSqFunc]
  ring

/-- Expression of `normSqFunc` in terms of `b = y₁ * y₂` and `c = y₂ / y₁`. -/
theorem normSqFunc_eq {y₁ y₂ : ℝ} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (x₁ x₂ : ℝ) :
    normSqFunc y₁ y₂ x₁ x₂ =
      x₁ ^ 2 * x₂ ^ 2 + (x₁ ^ 2 * (y₂ / y₁) + x₂ ^ 2 * (y₂ / y₁)⁻¹) * (y₁ * y₂) +
        (y₁ * y₂) ^ 2 := by
  simp only [normSqFunc]
  field_simp
  ring

/-- The closed fundamental parallelogram $P_a$ in $(x_1, x_2)$-coordinates for discriminant
`dK` and parameter `a`. -/
def parallelogramPlane (a dK : ℝ) : Set (ℝ × ℝ) :=
  {p | -√dK / 2 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ √dK / 2 ∧
    -1 ≤ (1 + a) * p.1 + (1 - a) * p.2 ∧ (1 + a) * p.1 + (1 - a) * p.2 ≤ 1}

/-- Membership characterization for `parallelogramPlane`. -/
theorem parallelogramPlane_def (a dK : ℝ) (p : ℝ × ℝ) :
    p ∈ parallelogramPlane a dK ↔
      -√dK / 2 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ √dK / 2 ∧
        -1 ≤ (1 + a) * p.1 + (1 - a) * p.2 ∧ (1 + a) * p.1 + (1 - a) * p.2 ≤ 1 :=
  Iff.rfl

/-- The origin lies in `parallelogramPlane a dK`. -/
theorem zero_mem_parallelogramPlane (a dK : ℝ) :
    (0, 0) ∈ parallelogramPlane a dK := by
  have hs : 0 ≤ √dK := Real.sqrt_nonneg dK
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> norm_num

/-- Central symmetry of `parallelogramPlane` around the origin. -/
theorem neg_mem_parallelogramPlane {a dK : ℝ} {p : ℝ × ℝ} :
    (-p.1, -p.2) ∈ parallelogramPlane a dK ↔ p ∈ parallelogramPlane a dK := by
  simp only [parallelogramPlane, mem_ofPred_eq]
  constructor <;> intro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Restriction of $f_{y_1,y_2} - y_1^2 y_2^2$ to the edge $x_1 = x_2 - \sqrt{d_K}/2$. -/
def edgeFuncG (y₁ y₂ dK x : ℝ) : ℝ :=
  normSqFunc y₁ y₂ (x - √dK / 2) x - y₁ ^ 2 * y₂ ^ 2

/-- Definitional unfolding of `edgeFuncG`. -/
theorem edgeFuncG_def (y₁ y₂ dK x : ℝ) :
    edgeFuncG y₁ y₂ dK x = normSqFunc y₁ y₂ (x - √dK / 2) x - y₁ ^ 2 * y₂ ^ 2 :=
  rfl

/-- Restriction of $f_{y_1,y_2} - y_1^2 y_2^2$ to the edge $(1+a)x_1 + (1-a)x_2 = -1$. -/
def edgeFuncH (y₁ y₂ a x : ℝ) : ℝ :=
  normSqFunc y₁ y₂ (-1 / (1 + a) - ((1 - a) / (1 + a)) * x) x - y₁ ^ 2 * y₂ ^ 2

/-- Definitional unfolding of `edgeFuncH`. -/
theorem edgeFuncH_def (y₁ y₂ a x : ℝ) :
    edgeFuncH y₁ y₂ a x =
      normSqFunc y₁ y₂ (-1 / (1 + a) - ((1 - a) / (1 + a)) * x) x - y₁ ^ 2 * y₂ ^ 2 :=
  rfl

/-- Centered form $g(w)$ obtained from `edgeFuncG` via $w = x - \sqrt{d_K}/4$. -/
def shiftedG (dK b c w : ℝ) : ℝ :=
  (w ^ 2 - dK / 16) ^ 2 + ((w - √dK / 4) ^ 2 * c + (w + √dK / 4) ^ 2 * c⁻¹) * b

/-- Definitional unfolding of `shiftedG`. -/
theorem shiftedG_def (dK b c w : ℝ) :
    shiftedG dK b c w =
      (w ^ 2 - dK / 16) ^ 2 + ((w - √dK / 4) ^ 2 * c + (w + √dK / 4) ^ 2 * c⁻¹) * b :=
  rfl

/-- Equivalence between `edgeFuncG` and `shiftedG` at $w = x - \sqrt{d_K}/4$. -/
theorem edgeFuncG_eq_shiftedG {y₁ y₂ dK : ℝ} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hdK : 0 ≤ dK) (x : ℝ) :
    edgeFuncG y₁ y₂ dK x = shiftedG dK (y₁ * y₂) (y₂ / y₁) (x - √dK / 4) := by
  rw [edgeFuncG_def, normSqFunc_eq hy₁ hy₂, shiftedG_def]
  have hsq : √dK ^ 2 = dK := Real.sq_sqrt hdK
  have hx1 : x - √dK / 2 = (x - √dK / 4) - √dK / 4 := by ring
  have hx2 : x = (x - √dK / 4) + √dK / 4 := by ring
  rw [hx1, hx2]
  have hpow :
      ((x - √dK / 4) - √dK / 4) ^ 2 * ((x - √dK / 4) + √dK / 4) ^ 2 =
        ((x - √dK / 4) ^ 2 - dK / 16) ^ 2 := by
    calc
      ((x - √dK / 4) - √dK / 4) ^ 2 * ((x - √dK / 4) + √dK / 4) ^ 2
          = ((x - √dK / 4) ^ 2 - √dK ^ 2 / 16) ^ 2 := by ring
      _ = ((x - √dK / 4) ^ 2 - dK / 16) ^ 2 := by rw [hsq]
  linarith [hpow]

/-- Strict positivity of `shiftedG` whenever `dK > 0`, `b > 0`, and `c > 0`. -/
theorem shiftedG_pos {dK b c : ℝ} (hdK : 0 < dK) (hb : 0 < b) (hc : 0 < c) (w : ℝ) :
    0 < shiftedG dK b c w := by
  rw [shiftedG_def]
  have hsq1 : 0 ≤ (w ^ 2 - dK / 16) ^ 2 := sq_nonneg _
  have hpos_rt : 0 < √dK := Real.sqrt_pos.mpr hdK
  have h1 : 0 ≤ (w - √dK / 4) ^ 2 * c := by positivity
  have h2 : 0 ≤ (w + √dK / 4) ^ 2 * c⁻¹ := by positivity
  have hsum : 0 < (w - √dK / 4) ^ 2 * c + (w + √dK / 4) ^ 2 * c⁻¹ := by
    by_cases hw : w = √dK / 4
    · subst hw
      have hw2 : (√dK / 4 + √dK / 4) ^ 2 * c⁻¹ > 0 := by positivity
      linarith
    · have hne : w - √dK / 4 ≠ 0 := sub_ne_zero.mpr hw
      have hpos1 : 0 < (w - √dK / 4) ^ 2 * c := by positivity
      linarith
  nlinarith

/-- First vertex value $g_1(a, b, c) = g((a\sqrt{5} + 2)/4)$ for $d_K = 5$. -/
def vertexG₁ (a b c : ℝ) : ℝ :=
  shiftedG 5 b c ((a * √5 + 2) / 4)

/-- Definitional unfolding of `vertexG₁`. -/
theorem vertexG₁_def (a b c : ℝ) :
    vertexG₁ a b c = shiftedG 5 b c ((a * √5 + 2) / 4) :=
  rfl

/-- Second vertex value $g_2(a, b, c) = g((a\sqrt{5} - 2)/4)$ for $d_K = 5$. -/
def vertexG₂ (a b c : ℝ) : ℝ :=
  shiftedG 5 b c ((a * √5 - 2) / 4)

/-- Definitional unfolding of `vertexG₂`. -/
theorem vertexG₂_def (a b c : ℝ) :
    vertexG₂ a b c = shiftedG 5 b c ((a * √5 - 2) / 4) :=
  rfl

/-- Vertex difference $\Delta_{a,b,c} = g_1(a, b, c) - g_2(a, b, c)$. -/
def vertexDelta (a b c : ℝ) : ℝ :=
  vertexG₁ a b c - vertexG₂ a b c

/-- Definitional unfolding of `vertexDelta`. -/
theorem vertexDelta_def (a b c : ℝ) :
    vertexDelta a b c = vertexG₁ a b c - vertexG₂ a b c :=
  rfl

/-- Closed-form identity for `vertexDelta`. -/
theorem vertexDelta_eq (a b c : ℝ) :
    vertexDelta a b c =
      √5 * a * (5 * a ^ 2 - 1) / 16 + (√5 * b / 2) * ((a - 1) * c + (a + 1) * c⁻¹) := by
  rw [vertexDelta_def, vertexG₁_def, vertexG₂_def, shiftedG_def, shiftedG_def]
  have h52 : √5 ^ 2 = (5 : ℝ) := by norm_num
  have h53 : √5 ^ 3 = 5 * √5 := by linear_combination √5 * h52
  ring_nf
  simp only [h53]
  ring

/-- Auxiliary function $H_a(c)$ governing endpoint maximization along the $h$-edge. -/
def auxH (a c : ℝ) : ℝ :=
  ((1 - a) / (1 + a)) ^ 2 * c + 1 / c - 1 / (1 + a) ^ 2

/-- Definitional unfolding of `auxH`. -/
theorem auxH_def (a c : ℝ) :
    auxH a c = ((1 - a) / (1 + a)) ^ 2 * c + 1 / c - 1 / (1 + a) ^ 2 :=
  rfl

/-- Quadratic height criterion $R(\lambda, \mu) = 11 - 16\lambda - 4\sqrt{5}\mu$. -/
def quadBoundR (lam mu : ℝ) : ℝ :=
  11 - 16 * lam - 4 * √5 * mu

/-- Definitional unfolding of `quadBoundR`. -/
theorem quadBoundR_def (lam mu : ℝ) :
    quadBoundR lam mu = 11 - 16 * lam - 4 * √5 * mu :=
  rfl

/-- Exact evaluation $R(1/16, \sqrt{5}/2) = 0$. -/
theorem quadBoundR_endpoint_val : quadBoundR (1 / 16) (√5 / 2) = 0 := by
  rw [quadBoundR_def]
  have h5 : √5 ^ 2 = (5 : ℝ) := by norm_num
  linarith [h5]

/-- Quadratic height reduction: if $b > 0$, $\mu \ge 0$, $R(\lambda, \mu) \ge 0$, and
$0 \le \lambda - 1 + \mu b + b^2$, then $b \ge \sqrt{5}/4$ (strictly when $R(\lambda, \mu) > 0$),
and equality $b = \sqrt{5}/4$ with $R(\lambda, \mu) = 0$ forces $\lambda - 1 + \mu b + b^2 = 0$. -/
theorem quadBoundR_reduction {b lam mu : ℝ} (hb : 0 < b) (hmu : 0 ≤ mu)
    (hR : 0 ≤ quadBoundR lam mu) (hquad : 0 ≤ lam - 1 + mu * b + b ^ 2) :
    √5 / 4 ≤ b ∧
      (0 < quadBoundR lam mu → √5 / 4 < b) ∧
      (quadBoundR lam mu = 0 → b = √5 / 4 → lam - 1 + mu * b + b ^ 2 = 0) := by
  have h5 : √5 ^ 2 = (5 : ℝ) := by norm_num
  have hpos_factor : 0 < b + √5 / 4 + mu := by positivity
  have hid :
      (b - √5 / 4) * (b + √5 / 4 + mu) =
        (lam - 1 + mu * b + b ^ 2) + quadBoundR lam mu / 16 := by
    rw [quadBoundR_def]
    linear_combination -(1 / 16) * h5
  refine ⟨?_, ?_, ?_⟩
  · have hprod : 0 ≤ (b - √5 / 4) * (b + √5 / 4 + mu) := by linarith
    have hdiff : 0 ≤ b - √5 / 4 := nonneg_of_mul_nonneg_left hprod hpos_factor
    linarith
  · intro hRpos
    have hprod : 0 < (b - √5 / 4) * (b + √5 / 4 + mu) := by linarith
    have hdiff : 0 < b - √5 / 4 := pos_of_mul_pos_left hprod hpos_factor.le
    linarith
  · intro hR0 hb0
    subst hb0
    rw [hR0] at hid
    linarith

/-! ### Private elementary calculus and numerical helpers -/

private lemma sqrt_five_bounds :
    (223606 / 100000 : ℝ) < √5 ∧ √5 < 223607 / 100000 := by
  refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma goldenRatio_bounds :
    (161803 / 100000 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < 161804 / 100000 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [Real.goldenRatio]
  constructor <;> linarith

private lemma inv_goldenRatio_bounds :
    (61803 / 100000 : ℝ) < Real.goldenRatio⁻¹ ∧ Real.goldenRatio⁻¹ < 61804 / 100000 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  have hinv : Real.goldenRatio⁻¹ = (√5 - 1) / 2 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  rw [hinv]
  constructor <;> linarith

private lemma strictMono_cubic_add_linear {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    StrictMono (fun w : ℝ => a * w ^ 3 + b * w + c) := by
  intro w₁ w₂ hw
  have hquad : 0 < w₂ ^ 2 + w₁ * w₂ + w₁ ^ 2 := by
    by_cases hw₁ : w₁ = 0
    · subst hw₁; nlinarith [sq_pos_of_pos hw]
    · have h1 : 0 ≤ (w₂ + w₁ / 2) ^ 2 := sq_nonneg _
      have h2 : 0 < 3 / 4 * w₁ ^ 2 := by positivity
      linarith
  have hdiff :
      (a * w₂ ^ 3 + b * w₂ + c) - (a * w₁ ^ 3 + b * w₁ + c) =
        (w₂ - w₁) * (a * (w₂ ^ 2 + w₁ * w₂ + w₁ ^ 2) + b) := by ring
  have hpos : 0 < (w₂ - w₁) * (a * (w₂ ^ 2 + w₁ * w₂ + w₁ ^ 2) + b) := by
    exact mul_pos (sub_pos.mpr hw) (by nlinarith)
  linarith

private lemma endpoint_max_of_strictMono_deriv {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : StrictMono F') {u₁ u₂ : ℝ} (hu : u₁ < u₂) :
    ∃ x₀ ∈ ({u₁, u₂} : Set ℝ),
      (∀ x ∈ Icc u₁ u₂, F x ≤ F x₀) ∧ (∀ x ∈ Ioo u₁ u₂, F x < F x₀) := by
  have hlt : ∀ x ∈ Ioo u₁ u₂, F x < max (F u₁) (F u₂) := by
    intro x ⟨hx₁, hx₂⟩
    rcases le_or_gt 0 (F' x) with hfx | hfx
    · have hmono : StrictMonoOn F (Icc x u₂) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc x u₂)
          (fun y _ => (hF y).continuousAt.continuousWithinAt)
          (fun y _ => (hF y).hasDerivWithinAt) ?_
        intro y hy
        rw [interior_Icc] at hy
        exact lt_of_le_of_lt hfx (hF' hy.1)
      exact lt_of_lt_of_le
        (hmono (left_mem_Icc.mpr hx₂.le) (right_mem_Icc.mpr hx₂.le) hx₂) (le_max_right _ _)
    · have hanti : StrictAntiOn F (Icc u₁ x) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc u₁ x)
          (fun y _ => (hF y).continuousAt.continuousWithinAt)
          (fun y _ => (hF y).hasDerivWithinAt) ?_
        intro y hy
        rw [interior_Icc] at hy
        exact lt_trans (hF' hy.2) hfx
      exact lt_of_lt_of_le
        (hanti (left_mem_Icc.mpr hx₁.le) (right_mem_Icc.mpr hx₁.le) hx₁) (le_max_left _ _)
  have hle : ∀ x ∈ Icc u₁ u₂, F x ≤ max (F u₁) (F u₂) := by
    intro x ⟨hx₁, hx₂⟩
    rcases hx₁.eq_or_lt with rfl | hx₁'
    · exact le_max_left _ _
    · rcases hx₂.eq_or_lt with rfl | hx₂'
      · exact le_max_right _ _
      · exact (hlt x ⟨hx₁', hx₂'⟩).le
  by_cases hcmp : F u₁ ≤ F u₂
  · refine ⟨u₂, by simp, ?_, ?_⟩
    · intro x hx; simpa [max_eq_right hcmp] using hle x hx
    · intro x hx; simpa [max_eq_right hcmp] using hlt x hx
  · have hlt21 : F u₂ ≤ F u₁ := (not_le.mp hcmp).le
    refine ⟨u₁, by simp, ?_, ?_⟩
    · intro x hx; simpa [max_eq_left hlt21] using hle x hx
    · intro x hx; simpa [max_eq_left hlt21] using hlt x hx

private lemma quadratic_neg_on_Icc {A B C x₁ x₂ x : ℝ} (hA : 0 ≤ A) (hx₁₂ : x₁ ≤ x₂)
    (h₁ : A * x₁ ^ 2 + B * x₁ + C < 0) (h₂ : A * x₂ ^ 2 + B * x₂ + C < 0)
    (hx : x ∈ Icc x₁ x₂) : A * x ^ 2 + B * x + C < 0 := by
  rcases hx₁₂.eq_or_lt with rfl | hlt
  · have hx_eq : x = x₁ := le_antisymm hx.2 hx.1
    simpa [hx_eq] using h₁
  · have hdiff : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have hle2 : 0 ≤ x₂ - x := sub_nonneg.mpr hx.2
    have hid :
        (x₂ - x₁) * (A * x ^ 2 + B * x + C) =
          (x₂ - x) * (A * x₁ ^ 2 + B * x₁ + C) +
            (x - x₁) * (A * x₂ ^ 2 + B * x₂ + C) -
            A * (x₂ - x₁) * (x - x₁) * (x₂ - x) := by ring
    have hnonneg : 0 ≤ A * (x₂ - x₁) * (x - x₁) * (x₂ - x) := by
      have hle1 : 0 ≤ x - x₁ := sub_nonneg.mpr hx.1
      positivity
    have hneg_rhs :
        (x₂ - x) * (A * x₁ ^ 2 + B * x₁ + C) + (x - x₁) * (A * x₂ ^ 2 + B * x₂ + C) < 0 := by
      rcases hx.1.eq_or_lt with rfl | hlt1
      · simp only [sub_self, zero_mul, add_zero]
        exact mul_neg_of_pos_of_neg hdiff h₁
      · have h1le : (x₂ - x) * (A * x₁ ^ 2 + B * x₁ + C) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hle2 h₁.le
        have h2lt : (x - x₁) * (A * x₂ ^ 2 + B * x₂ + C) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hlt1) h₂
        linarith
    exact neg_of_mul_neg_right (by linarith) hdiff.le

private lemma hasDerivAt_endpointAux (σ c₀ k b c : ℝ) (hc : c ≠ 0) :
    HasDerivAt
      (fun x => (((σ * (x - c₀) + k) / 4) ^ 2 - 5 / 16) ^ 2 +
        (((σ * (x - c₀) + k) / 4 - √5 / 4) ^ 2 * x +
          ((σ * (x - c₀) + k) / 4 + √5 / 4) ^ 2 * x⁻¹) * b)
      ((((σ * (c - c₀) + k) ^ 2 - 5) * ((σ * (c - c₀) + k) / 4) * σ * c ^ 2 +
        b * (2 * (σ * (c - c₀) + (k - √5)) * σ * c ^ 3 +
          (σ * (c - c₀) + (k - √5)) ^ 2 * c ^ 2 +
          2 * (σ * (c - c₀) + (k + √5)) * σ * c -
          (σ * (c - c₀) + (k + √5)) ^ 2)) / (16 * c ^ 2)) c := by
  let S : ℝ → ℝ := fun x => σ * (x - c₀) + k
  have hS : HasDerivAt S σ c := by
    simpa [S] using (((hasDerivAt_id' c).sub_const c₀).const_mul σ).add_const k
  have h1 := (((hS.div_const 4).fun_pow 2).sub_const (5 / 16)).fun_pow 2
  have h2a := (((hS.div_const 4).sub_const (√5 / 4)).fun_pow 2).fun_mul (hasDerivAt_id' c)
  have h2b := (((hS.div_const 4).add_const (√5 / 4)).fun_pow 2).fun_mul (hasDerivAt_inv hc)
  convert h1.add ((h2a.add h2b).mul_const b) using 1
  dsimp [S]
  norm_num
  field_simp
  ring

/-! ### Edge maximization and parallelogram reduction -/

/-- Along the edge $x_1 = x_2 - \sqrt{5}/2$ for $d_K = 5$, `edgeFuncG` attains its
maximum on the parallelogram edge interval at one of the two endpoints, and is strictly smaller
on the open interior of the interval (holding for every $a \in \mathbb{R}$, and in particular
$a \in (-1, 1)$). -/
theorem edgeFuncG_max_at_endpoint {y₁ y₂ : ℝ} (a : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hb : (54 / 100 : ℝ) < y₁ * y₂) :
    ∃ x₀ ∈ ({(√5 * (1 + a) - 2) / 4, (√5 * (1 + a) + 2) / 4} : Set ℝ),
      (∀ x ∈ Icc ((√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) + 2) / 4),
        edgeFuncG y₁ y₂ 5 x ≤ edgeFuncG y₁ y₂ 5 x₀) ∧
      (∀ x ∈ Ioo ((√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) + 2) / 4),
        edgeFuncG y₁ y₂ 5 x < edgeFuncG y₁ y₂ 5 x₀) := by
  set b := y₁ * y₂
  set c := y₂ / y₁
  set u₁ := (a * √5 - 2) / 4
  set u₂ := (a * √5 + 2) / 4
  have hc_pos : 0 < c := div_pos hy₂ hy₁
  have hc_sum : 2 ≤ c + c⁻¹ := by
    have h0 : 0 ≤ (c - 1) ^ 2 / c := by positivity
    have h1 : (c - 1) ^ 2 / c = c + c⁻¹ - 2 := by field_simp; ring
    linarith
  have hlin : 0 ≤ 2 * b * (c + c⁻¹) - 5 / 4 := by nlinarith
  let F : ℝ → ℝ := fun w => shiftedG 5 b c w
  let F' : ℝ → ℝ :=
    fun w => 4 * w ^ 3 + (2 * b * (c + c⁻¹) - 5 / 4) * w + b * √5 * (c⁻¹ - c) / 2
  have hF : ∀ w, HasDerivAt F (F' w) w := by
    intro w
    dsimp only [F, F']
    simp only [shiftedG_def]
    have hw := hasDerivAt_id' w
    have h1 := ((hw.fun_pow 2).sub_const (5 / 16)).fun_pow 2
    have h2 := ((hw.sub_const (√5 / 4)).fun_pow 2).mul_const c
    have h3 := ((hw.add_const (√5 / 4)).fun_pow 2).mul_const c⁻¹
    convert h1.add ((h2.add h3).mul_const b) using 1
    norm_num
    ring
  have hF' : StrictMono F' := strictMono_cubic_add_linear (by norm_num) hlin
  obtain ⟨w₀, hw₀, hle, hlt⟩ :=
    endpoint_max_of_strictMono_deriv hF hF' (show u₁ < u₂ by dsimp [u₁, u₂]; linarith)
  have hedge : ∀ x, edgeFuncG y₁ y₂ 5 x = F (x - √5 / 4) := fun x =>
    edgeFuncG_eq_shiftedG hy₁.ne' hy₂.ne' (by norm_num) x
  have hx1_shift : (√5 * (1 + a) - 2) / 4 - √5 / 4 = u₁ := by dsimp [u₁]; ring
  have hx2_shift : (√5 * (1 + a) + 2) / 4 - √5 / 4 = u₂ := by dsimp [u₂]; ring
  rcases hw₀ with rfl | hw₀
  · refine ⟨(√5 * (1 + a) - 2) / 4, by simp, ?_, ?_⟩
    · intro x hx
      rw [hedge, hedge, hx1_shift]
      exact hle (x - √5 / 4) ⟨by linarith [hx.1, hx1_shift], by linarith [hx.2, hx2_shift]⟩
    · intro x hx
      rw [hedge, hedge, hx1_shift]
      exact hlt (x - √5 / 4) ⟨by linarith [hx.1, hx1_shift], by linarith [hx.2, hx2_shift]⟩
  · have hw₀_eq : w₀ = u₂ := hw₀
    rw [hw₀_eq] at hle hlt
    refine ⟨(√5 * (1 + a) + 2) / 4, by simp, ?_, ?_⟩
    · intro x hx
      rw [hedge, hedge, hx2_shift]
      exact hle (x - √5 / 4) ⟨by linarith [hx.1, hx1_shift], by linarith [hx.2, hx2_shift]⟩
    · intro x hx
      rw [hedge, hedge, hx2_shift]
      exact hlt (x - √5 / 4) ⟨by linarith [hx.1, hx1_shift], by linarith [hx.2, hx2_shift]⟩

private lemma edgeFuncH_max_at_endpoint_Icc {y₁ y₂ a x₁ x₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hb : (1 / 2 : ℝ) ≤ y₁ * y₂) (ha : a ∈ Ioo (-1 : ℝ) 1) (hH : 0 ≤ auxH a (y₂ / y₁))
    (hx₁₂ : x₁ < x₂) :
    ∃ x₀ ∈ ({x₁, x₂} : Set ℝ),
      (∀ x ∈ Icc x₁ x₂, edgeFuncH y₁ y₂ a x ≤ edgeFuncH y₁ y₂ a x₀) ∧
      (∀ x ∈ Ioo x₁ x₂, edgeFuncH y₁ y₂ a x < edgeFuncH y₁ y₂ a x₀) := by
  set b := y₁ * y₂
  set c := y₂ / y₁
  have h1a_pos : 0 < 1 + a := by linarith [ha.1]
  have h1ma_pos : 0 < 1 - a := by linarith [ha.2]
  have hc_pos : 0 < c := div_pos hy₂ hy₁
  set α := (1 - a) / (1 + a)
  set β := 1 / (2 * (1 - a))
  have hα_pos : 0 < α := div_pos h1ma_pos h1a_pos
  have hαβ : α * β = 1 / (2 * (1 + a)) := by dsimp [α, β]; field_simp
  let F : ℝ → ℝ :=
    fun u => α ^ 2 * (u ^ 2 - β ^ 2) ^ 2 + (α ^ 2 * (u + β) ^ 2 * c + (u - β) ^ 2 * c⁻¹) * b
  let F' : ℝ → ℝ :=
    fun u => 4 * α ^ 2 * u ^ 3 + (2 * b * (α ^ 2 * c + c⁻¹) - 4 * α ^ 2 * β ^ 2) * u +
      2 * β * b * (α ^ 2 * c - c⁻¹)
  have hF_eq : ∀ x, edgeFuncH y₁ y₂ a x = F (x + β) := by
    intro x
    rw [edgeFuncH_def, normSqFunc_eq hy₁.ne' hy₂.ne']
    have hcoord2 : -1 / (1 + a) - ((1 - a) / (1 + a)) * x = -α * (x + 2 * β) := by
      dsimp [α, β]; field_simp; ring
    have hsq1 : (-α * (x + 2 * β)) ^ 2 = α ^ 2 * ((x + β) + β) ^ 2 := by ring
    have hsq2 : x ^ 2 = ((x + β) - β) ^ 2 := by ring
    dsimp [F]
    rw [hcoord2, hsq1, hsq2]
    ring
  have hF : ∀ u, HasDerivAt F (F' u) u := by
    intro u
    have hu := hasDerivAt_id' u
    have h1 := (((hu.fun_pow 2).sub_const (β ^ 2)).fun_pow 2).const_mul (α ^ 2)
    have h2 := ((((hu.add_const β).fun_pow 2).const_mul (α ^ 2))).mul_const c
    have h3 := ((hu.sub_const β).fun_pow 2).mul_const c⁻¹
    convert h1.add ((h2.add h3).mul_const b) using 1
    norm_num
    ring
  have h4ab : 4 * α ^ 2 * β ^ 2 = 1 / (1 + a) ^ 2 := by
    calc
      4 * α ^ 2 * β ^ 2 = (2 * (α * β)) ^ 2 := by ring
      _ = (2 * (1 / (2 * (1 + a)))) ^ 2 := by rw [hαβ]
      _ = 1 / (1 + a) ^ 2 := by field_simp
  have hlin : 0 ≤ 2 * b * (α ^ 2 * c + c⁻¹) - 4 * α ^ 2 * β ^ 2 := by
    rw [h4ab]
    have hpos : 0 ≤ α ^ 2 * c + c⁻¹ := by positivity
    have haux : auxH a c = α ^ 2 * c + c⁻¹ - 1 / (1 + a) ^ 2 := by
      rw [auxH_def, one_div]
    nlinarith
  have hF' : StrictMono F' := strictMono_cubic_add_linear (by positivity) hlin
  obtain ⟨u₀, hu₀, hle, hlt⟩ :=
    endpoint_max_of_strictMono_deriv hF hF' (show x₁ + β < x₂ + β by linarith)
  rcases hu₀ with rfl | hu₀
  · refine ⟨x₁, by simp, ?_, ?_⟩
    · intro x hx; rw [hF_eq, hF_eq]; exact hle (x + β) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx; rw [hF_eq, hF_eq]; exact hlt (x + β) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hu₀_eq : u₀ = x₂ + β := hu₀
    rw [hu₀_eq] at hle hlt
    refine ⟨x₂, by simp, ?_, ?_⟩
    · intro x hx; rw [hF_eq, hF_eq]; exact hle (x + β) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx; rw [hF_eq, hF_eq]; exact hlt (x + β) ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Along the edge $(1 + a)x_1 + (1 - a)x_2 = -1$ for $d_K = 5$, if $H_a(y_2/y_1) \ge 0$, then
`edgeFuncH` attains its maximum on the parallelogram edge interval at one of the two endpoints, and
is strictly smaller on the open interior. -/
theorem edgeFuncH_max_at_endpoint {y₁ y₂ a : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hb : (54 / 100 : ℝ) < y₁ * y₂) (ha : a ∈ Ioo (-1 : ℝ) 1) (hH : 0 ≤ auxH a (y₂ / y₁)) :
    ∃ x₀ ∈ ({(-√5 * (1 + a) - 2) / 4, (√5 * (1 + a) - 2) / 4} : Set ℝ),
      (∀ x ∈ Icc ((-√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) - 2) / 4),
        edgeFuncH y₁ y₂ a x ≤ edgeFuncH y₁ y₂ a x₀) ∧
      (∀ x ∈ Ioo ((-√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) - 2) / 4),
        edgeFuncH y₁ y₂ a x < edgeFuncH y₁ y₂ a x₀) := by
  have h1a_pos : 0 < 1 + a := by linarith [ha.1]
  have h5_pos : (0 : ℝ) < √5 := by positivity
  have hlt : (-√5 * (1 + a) - 2) / 4 < (√5 * (1 + a) - 2) / 4 := by nlinarith
  exact edgeFuncH_max_at_endpoint_Icc hy₁ hy₂ (by linarith) ha hH hlt

/-- Parallelogram-to-vertex reduction: if `edgeFuncG` and `edgeFuncH` attain their maxima on the
corresponding boundary segments of `parallelogramPlane a dK` at endpoints, then `normSqFunc - b^2`
on `parallelogramPlane a dK` is bounded above by the maximum of the two vertex values. -/
theorem parallelogram_max_le_vertices {y₁ y₂ dK a : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hdK : 0 < dK) (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hg : ∃ x₀ ∈ ({(√dK * (1 + a) - 2) / 4, (√dK * (1 + a) + 2) / 4} : Set ℝ),
      ∀ x ∈ Icc ((√dK * (1 + a) - 2) / 4) ((√dK * (1 + a) + 2) / 4),
        edgeFuncG y₁ y₂ dK x ≤ edgeFuncG y₁ y₂ dK x₀)
    (hh : ∃ x₀ ∈ ({(-√dK * (1 + a) - 2) / 4, (√dK * (1 + a) - 2) / 4} : Set ℝ),
      ∀ x ∈ Icc ((-√dK * (1 + a) - 2) / 4) ((√dK * (1 + a) - 2) / 4),
        edgeFuncH y₁ y₂ a x ≤ edgeFuncH y₁ y₂ a x₀)
    {x₁ x₂ : ℝ} (hp : (x₁, x₂) ∈ parallelogramPlane a dK) :
    normSqFunc y₁ y₂ x₁ x₂ - y₁ ^ 2 * y₂ ^ 2 ≤
      max (shiftedG dK (y₁ * y₂) (y₂ / y₁) ((a * √dK + 2) / 4))
        (shiftedG dK (y₁ * y₂) (y₂ / y₁) ((a * √dK - 2) / 4)) := by
  set b := y₁ * y₂
  set c := y₂ / y₁
  set M :=
    max (shiftedG dK b c ((a * √dK + 2) / 4)) (shiftedG dK b c ((a * √dK - 2) / 4))
  have h1a : 0 < 1 + a := by linarith [ha.1]
  have hg_val₁ :
      edgeFuncG y₁ y₂ dK ((√dK * (1 + a) - 2) / 4) = shiftedG dK b c ((a * √dK - 2) / 4) := by
    rw [edgeFuncG_eq_shiftedG hy₁.ne' hy₂.ne' hdK.le]
    have h : (√dK * (1 + a) - 2) / 4 - √dK / 4 = (a * √dK - 2) / 4 := by ring
    rw [h]
  have hg_val₂ :
      edgeFuncG y₁ y₂ dK ((√dK * (1 + a) + 2) / 4) = shiftedG dK b c ((a * √dK + 2) / 4) := by
    rw [edgeFuncG_eq_shiftedG hy₁.ne' hy₂.ne' hdK.le]
    have h : (√dK * (1 + a) + 2) / 4 - √dK / 4 = (a * √dK + 2) / 4 := by ring
    rw [h]
  have hh_val₁ :
      edgeFuncH y₁ y₂ a ((-√dK * (1 + a) - 2) / 4) = shiftedG dK b c ((a * √dK + 2) / 4) := by
    rw [← hg_val₂, edgeFuncH_def, edgeFuncG_def]
    have h1 :
        -1 / (1 + a) - ((1 - a) / (1 + a)) * ((-√dK * (1 + a) - 2) / 4) =
          -((√dK * (1 + a) + 2) / 4 - √dK / 2) := by field_simp; ring
    have h2 : (-√dK * (1 + a) - 2) / 4 = -((√dK * (1 + a) + 2) / 4) := by ring
    rw [h1, h2, normSqFunc_neg]
  have hh_val₂ :
      edgeFuncH y₁ y₂ a ((√dK * (1 + a) - 2) / 4) = shiftedG dK b c ((a * √dK - 2) / 4) := by
    rw [← hg_val₁, edgeFuncH_def, edgeFuncG_def]
    have h1 :
        -1 / (1 + a) - ((1 - a) / (1 + a)) * ((√dK * (1 + a) - 2) / 4) =
          (√dK * (1 + a) - 2) / 4 - √dK / 2 := by field_simp; ring
    rw [h1]
  have hg_bound : ∀ x ∈ Icc ((√dK * (1 + a) - 2) / 4) ((√dK * (1 + a) + 2) / 4),
      edgeFuncG y₁ y₂ dK x ≤ M := by
    obtain ⟨x₀, hx₀, hmax⟩ := hg
    intro x hx
    refine (hmax x hx).trans ?_
    rcases hx₀ with rfl | hx₀
    · rw [hg_val₁]; exact le_max_right _ _
    · have : x₀ = (√dK * (1 + a) + 2) / 4 := hx₀
      rw [this, hg_val₂]; exact le_max_left _ _
  have hh_bound : ∀ x ∈ Icc ((-√dK * (1 + a) - 2) / 4) ((√dK * (1 + a) - 2) / 4),
      edgeFuncH y₁ y₂ a x ≤ M := by
    obtain ⟨x₀, hx₀, hmax⟩ := hh
    intro x hx
    refine (hmax x hx).trans ?_
    rcases hx₀ with rfl | hx₀
    · rw [hh_val₁]; exact le_max_left _ _
    · have : x₀ = (√dK * (1 + a) - 2) / 4 := hx₀
      rw [this, hh_val₂]; exact le_max_right _ _
  have hsegG : ∀ u v : ℝ, (u, v) ∈ parallelogramPlane a dK → u - v = -√dK / 2 →
      normSqFunc y₁ y₂ u v - y₁ ^ 2 * y₂ ^ 2 ≤ M := by
    intro u v hp' huv
    have hu : u = v - √dK / 2 := by linarith
    have hv_lo : (√dK * (1 + a) - 2) / 4 ≤ v := by have h3 := hp'.2.2.1; rw [hu] at h3; linarith
    have hv_hi : v ≤ (√dK * (1 + a) + 2) / 4 := by have h4 := hp'.2.2.2; rw [hu] at h4; linarith
    simpa [edgeFuncG_def, hu] using hg_bound v ⟨hv_lo, hv_hi⟩
  have hsegH : ∀ u v : ℝ, (u, v) ∈ parallelogramPlane a dK →
      (1 + a) * u + (1 - a) * v = -1 → normSqFunc y₁ y₂ u v - y₁ ^ 2 * y₂ ^ 2 ≤ M := by
    intro u v hp' huv
    have hu : u = -1 / (1 + a) - ((1 - a) / (1 + a)) * v := by field_simp; linarith
    have hv_lo : (-√dK * (1 + a) - 2) / 4 ≤ v := by
      have hmul := mul_le_mul_of_nonneg_left hp'.2.1 h1a.le; nlinarith
    have hv_hi : v ≤ (√dK * (1 + a) - 2) / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hp'.1 h1a.le; nlinarith
    simpa [edgeFuncH_def, hu] using hh_bound v ⟨hv_lo, hv_hi⟩
  let L := max (x₂ - √dK / 2) ((-1 - (1 - a) * x₂) / (1 + a))
  let U := min (x₂ + √dK / 2) ((1 - (1 - a) * x₂) / (1 + a))
  have hL_le : L ≤ x₁ :=
    max_le (by linarith [hp.1]) ((div_le_iff₀ h1a).mpr (by linarith [hp.2.2.1]))
  have hx_le_U : x₁ ≤ U :=
    le_min (by linarith [hp.2.1]) ((le_div_iff₀ h1a).mpr (by linarith [hp.2.2.2]))
  have hL_mem : (L, x₂) ∈ parallelogramPlane a dK := by
    have h1 : x₂ - √dK / 2 ≤ L := le_max_left _ _
    have h2 : L ≤ x₂ + √dK / 2 := hL_le.trans (by linarith [hp.2.1])
    have h3 : (-1 - (1 - a) * x₂) / (1 + a) ≤ L := le_max_right _ _
    have h4 : L ≤ (1 - (1 - a) * x₂) / (1 + a) :=
      hL_le.trans ((le_div_iff₀ h1a).mpr (by linarith [hp.2.2.2]))
    rw [div_le_iff₀ h1a] at h3
    rw [le_div_iff₀ h1a] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hU_mem : (U, x₂) ∈ parallelogramPlane a dK := by
    have h1 : x₂ - √dK / 2 ≤ U := (by linarith [hp.1] : x₂ - √dK / 2 ≤ x₁).trans hx_le_U
    have h2 : U ≤ x₂ + √dK / 2 := min_le_left _ _
    have h3 : (-1 - (1 - a) * x₂) / (1 + a) ≤ U :=
      ((div_le_iff₀ h1a).mpr (by linarith [hp.2.2.1])).trans hx_le_U
    have h4 : U ≤ (1 - (1 - a) * x₂) / (1 + a) := min_le_right _ _
    rw [div_le_iff₀ h1a] at h3
    rw [le_div_iff₀ h1a] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hslice : normSqFunc y₁ y₂ x₁ x₂ ≤
      max (normSqFunc y₁ y₂ L x₂) (normSqFunc y₁ y₂ U x₂) := by
    have hcoeff : 0 ≤ x₂ ^ 2 + y₂ ^ 2 := by positivity
    have hsq : x₁ ^ 2 ≤ max (L ^ 2) (U ^ 2) := by
      rcases le_total 0 x₁ with h | h
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    rcases le_max_iff.mp hsq with h | h
    · exact le_trans (by simp only [normSqFunc]; nlinarith) (le_max_left _ _)
    · exact le_trans (by simp only [normSqFunc]; nlinarith) (le_max_right _ _)
  have hL_bound : normSqFunc y₁ y₂ L x₂ - y₁ ^ 2 * y₂ ^ 2 ≤ M := by
    rcases max_choice (x₂ - √dK / 2) ((-1 - (1 - a) * x₂) / (1 + a)) with hL1 | hL2
    · exact hsegG L x₂ hL_mem (by linarith)
    · have hL_eq : L = (-1 - (1 - a) * x₂) / (1 + a) := hL2
      refine hsegH L x₂ hL_mem ?_
      rw [hL_eq]; field_simp; ring
  have hU_bound : normSqFunc y₁ y₂ U x₂ - y₁ ^ 2 * y₂ ^ 2 ≤ M := by
    have hneg_mem : (-U, -x₂) ∈ parallelogramPlane a dK := neg_mem_parallelogramPlane.mpr hU_mem
    rw [← normSqFunc_neg y₁ y₂ U x₂]
    rcases min_choice (x₂ + √dK / 2) ((1 - (1 - a) * x₂) / (1 + a)) with hU1 | hU2
    · exact hsegG (-U) (-x₂) hneg_mem (by linarith)
    · have hU_eq : U = (1 - (1 - a) * x₂) / (1 + a) := hU2
      refine hsegH (-U) (-x₂) hneg_mem ?_
      rw [hU_eq]; field_simp; ring
  rcases le_max_iff.mp hslice with h1 | h2 <;> linarith

/-! ### Right endpoint analysis ($c$ near $\varphi$) -/

/-- The parameter $p = 0.9 / \sqrt{5}$ lies in $[0.24, 0.66]$. -/
theorem nine_tenths_div_sqrt_five_mem_Icc :
    (9 / 10 : ℝ) / √5 ∈ Icc (24 / 100 : ℝ) (66 / 100) := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  have h5pos : (0 : ℝ) < √5 := by positivity
  exact ⟨(le_div_iff₀ h5pos).mpr (by linarith), (div_le_iff₀ h5pos).mpr (by linarith)⟩

/-- Choice of $a = p(c - \varphi) + 1/\sqrt{5}$ near the right endpoint: for $c \in [1, \varphi]$
and $p \in [0.24, 0.66]$, we have $a \in (-1, 1)$ and $H_a(c) \ge 0$. -/
theorem rightParamA_mem_Ioo_and_auxH_nonneg {c p : ℝ}
    (hc : c ∈ Icc (1 : ℝ) Real.goldenRatio) (hp : p ∈ Icc (24 / 100 : ℝ) (66 / 100)) :
    p * (c - Real.goldenRatio) + 1 / √5 ∈ Ioo (-1 : ℝ) 1 ∧
      0 ≤ auxH (p * (c - Real.goldenRatio) + 1 / √5) c := by
  obtain ⟨h5lo, h5hi⟩ := sqrt_five_bounds
  obtain ⟨hφlo, hφhi⟩ := goldenRatio_bounds
  set a := p * (c - Real.goldenRatio) + 1 / √5
  have hc_pos : 0 < c := by linarith [hc.1]
  have h5_pos : (0 : ℝ) < √5 := by positivity
  have ha_lo : -1 < a := by
    have hmul : 1 * (c - Real.goldenRatio) ≤ p * (c - Real.goldenRatio) :=
      mul_le_mul_of_nonpos_right (by linarith [hp.2]) (sub_nonpos.mpr hc.2)
    have h1s5 : 0 < 1 / √5 := by positivity
    linarith [hc.1, hφhi]
  have ha_hi : a < 1 := by
    have hmul : p * (c - Real.goldenRatio) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hp.1]) (sub_nonpos.mpr hc.2)
    have hs5 : 1 / √5 < 1 := (div_lt_one h5_pos).mpr (by linarith)
    linarith
  have h1a_pos : 0 < 1 + a := by linarith
  have hQ_neg : 4 * Real.goldenRatio * p ^ 2 + (-4 * (1 + 1 / √5)) * p + 1 < 0 := by
    have hdiv : (100000 / 223607 : ℝ) < 1 / √5 := by
      rw [div_lt_div_iff₀ (by norm_num) h5_pos]; linarith
    have hQ1 : 4 * Real.goldenRatio * (24 / 100 : ℝ) ^ 2 +
        (-4 * (1 + 1 / √5)) * (24 / 100) + 1 < 0 := by linarith
    have hQ2 : 4 * Real.goldenRatio * (66 / 100 : ℝ) ^ 2 +
        (-4 * (1 + 1 / √5)) * (66 / 100) + 1 < 0 := by linarith
    exact quadratic_neg_on_Icc (by linarith) (by norm_num) hQ1 hQ2 hp
  have hp_pos : 0 < p := by linarith [hp.1]
  have hquad_c : 0 ≤ (1 + a) ^ 2 - c := by
    set K := 1 + 1 / √5 - p * Real.goldenRatio
    have haK : 1 + a = p * c + K := by dsimp [a, K]; ring
    have hcomp :
        4 * p ^ 2 * ((p * c + K) ^ 2 - c) =
          (2 * p ^ 2 * c + 2 * p * K - 1) ^ 2 -
            (4 * Real.goldenRatio * p ^ 2 + (-4 * (1 + 1 / √5)) * p + 1) := by
      dsimp [K]; ring
    have hnonneg : 0 ≤ 4 * p ^ 2 * ((1 + a) ^ 2 - c) := by
      rw [haK, hcomp]
      linarith [sq_nonneg (2 * p ^ 2 * c + 2 * p * K - 1)]
    exact nonneg_of_mul_nonneg_right hnonneg (by positivity)
  refine ⟨⟨ha_lo, ha_hi⟩, ?_⟩
  rw [auxH_def]
  have hfirst : 0 ≤ ((1 - a) / (1 + a)) ^ 2 * c := by positivity
  have hsecond : 0 ≤ 1 / c - 1 / (1 + a) ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos h1a_pos) hc_pos]
    linarith
  linarith

/-- Sign of the vertex difference near the right endpoint: for $b \ge 1/2$ and
$c \in [1, \varphi]$, with $a = (0.9/\sqrt{5})(c - \varphi) + 1/\sqrt{5}$, we have
$\Delta_{a,b,c} \ge 0$. -/
theorem vertexDelta_right_nonneg {b c : ℝ} (hb : (1 / 2 : ℝ) ≤ b)
    (hc : c ∈ Icc (1 : ℝ) Real.goldenRatio) :
    0 ≤ vertexDelta (((9 / 10 : ℝ) / √5) * (c - Real.goldenRatio) + 1 / √5) b c := by
  obtain ⟨h5lo, h5hi⟩ := sqrt_five_bounds
  obtain ⟨hφlo, hφhi⟩ := goldenRatio_bounds
  obtain ⟨hinvlo, hinvhi⟩ := inv_goldenRatio_bounds
  have hc_pos : 0 < c := by linarith [hc.1]
  set q : ℝ := 9 / 10
  set t := Real.goldenRatio - c
  set a := (q / √5) * (c - Real.goldenRatio) + 1 / √5
  have ht_nonneg : 0 ≤ t := sub_nonneg.mpr hc.2
  have hφ_def : Real.goldenRatio = (1 + √5) / 2 := rfl
  have hφ_inv_def : Real.goldenRatio⁻¹ = (√5 - 1) / 2 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hφ_inv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    linarith [Real.inv_goldenRatio, Real.goldenRatio_add_goldenConj]
  have ht_le : t ≤ Real.goldenRatio⁻¹ := by linarith [hc.1, hφ_inv]
  have ha5 : √5 * a = -q * t + 1 := by dsimp [a, t]; field_simp; ring
  have h52 : √5 ^ 2 = (5 : ℝ) := by norm_num
  have h53 : √5 ^ 3 = 5 * √5 := by linear_combination √5 * h52
  let P : ℝ → ℝ := fun s =>
    q * s ^ 2 + 2 * (Real.goldenRatio⁻¹ - Real.goldenRatio * q) * s +
      (q * (Real.goldenRatio ^ 2 + 1) - 4)
  have hP0 : q * 0 ^ 2 + 2 * (Real.goldenRatio⁻¹ - Real.goldenRatio * q) * 0 +
      (q * (Real.goldenRatio ^ 2 + 1) - 4) < 0 := by
    dsimp [q]; rw [hφ_sq]; linarith
  have hP1 : q * Real.goldenRatio⁻¹ ^ 2 +
      2 * (Real.goldenRatio⁻¹ - Real.goldenRatio * q) * Real.goldenRatio⁻¹ +
      (q * (Real.goldenRatio ^ 2 + 1) - 4) < 0 := by
    have hsq_inv : Real.goldenRatio⁻¹ ^ 2 = 2 - Real.goldenRatio := by
      rw [hφ_inv]; linarith [hφ_sq]
    dsimp [q]; rw [hφ_sq, hsq_inv, hφ_inv]; linarith
  have hP_neg : P t < 0 :=
    quadratic_neg_on_Icc (by norm_num) (by positivity) hP0 hP1 ⟨ht_nonneg, ht_le⟩
  let φt : ℝ := (-q * t + 1 - √5) * (Real.goldenRatio - t) ^ 2 - q * t + 1 + √5
  have hφt_eq : φt = -t * P t := by
    dsimp [φt, P]
    rw [hφ_def, hφ_inv_def]
    ring_nf
    simp only [h52, h53]
    ring
  have hφt_nonneg : 0 ≤ φt := by
    rw [hφt_eq]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht_nonneg) hP_neg.le
  have hdelta_mul :
      16 * c * vertexDelta a b c =
        -q * t * (-q * t + 1) * (-q * t + 2) * (Real.goldenRatio - t) + 8 * b * φt := by
    rw [vertexDelta_eq]
    have hc_eq : c = Real.goldenRatio - t := by dsimp [t]; ring
    have hsplit :
        16 * c * (√5 * a * (5 * a ^ 2 - 1) / 16 +
            (√5 * b / 2) * ((a - 1) * c + (a + 1) * c⁻¹)) =
          c * ((√5 * a) * ((√5 * a) ^ 2 - 1)) +
            8 * b * ((√5 * a - √5) * c ^ 2 + (√5 * a + √5)) := by
      have hsqa : (√5 * a) ^ 2 = 5 * a ^ 2 := by rw [mul_pow, h52]
      rw [hsqa]
      field_simp
      ring
    rw [hsplit, ha5, ← hc_eq]
    dsimp [φt]
    rw [← hc_eq]
    ring
  have hlower :
      -q * t * (-q * t + 1) * (-q * t + 2) * (Real.goldenRatio - t) + 4 * φt ≤
        16 * c * vertexDelta a b c := by
    rw [hdelta_mul]; nlinarith [hφt_nonneg]
  have hF_nonneg :
      0 ≤ -q * t * (-q * t + 1) * (-q * t + 2) * (Real.goldenRatio - t) + 4 * φt := by
    have hidF :
        -q * t * (-q * t + 1) * (-q * t + 2) * (Real.goldenRatio - t) + 4 * φt =
          t * (q ^ 3 * t ^ 3 - (3 * q ^ 2 + 4 * q + q ^ 3 * Real.goldenRatio) * t ^ 2 +
            (2 * q + (3 * q ^ 2 + 8 * q) * Real.goldenRatio - 8 * Real.goldenRatio⁻¹) * t +
            (16 - 2 * q * Real.goldenRatio - 4 * q * (Real.goldenRatio ^ 2 + 1))) := by
      rw [hφt_eq]; dsimp [P]; ring
    rw [hidF]
    refine mul_nonneg ht_nonneg ?_
    have hc0 : 0 ≤ 16 - 2 * q * Real.goldenRatio - 4 * q * (Real.goldenRatio ^ 2 + 1) := by
      dsimp [q]; rw [hφ_sq]; linarith
    have hc1 :
        0 ≤ (2 * q + (3 * q ^ 2 + 8 * q) * Real.goldenRatio - 8 * Real.goldenRatio⁻¹) -
          (3 * q ^ 2 + 4 * q + q ^ 3 * Real.goldenRatio) * t := by
      have ht_bd : t ≤ 62 / 100 := by linarith [ht_le, hinvhi]
      have hcoef : 0 ≤ 3 * q ^ 2 + 4 * q + q ^ 3 * Real.goldenRatio := by dsimp [q]; linarith
      have hmul := mul_le_mul_of_nonneg_left ht_bd hcoef
      dsimp [q] at hmul ⊢
      linarith
    have hc3 : 0 ≤ q ^ 3 * t ^ 3 := by dsimp [q]; positivity
    nlinarith [mul_nonneg ht_nonneg hc1]
  exact nonneg_of_mul_nonneg_right (le_trans hF_nonneg hlower) (by positivity)

/-- The right-endpoint upper bound function $g_1(b, c)$ (`2_4`, lines 148–150). -/
def rightEndpointG₁ (q b c : ℝ) : ℝ :=
  (((q * (c - Real.goldenRatio) + 3) / 4) ^ 2 - 5 / 16) ^ 2 +
    (((q * (c - Real.goldenRatio) + 3) / 4 - √5 / 4) ^ 2 * c +
      ((q * (c - Real.goldenRatio) + 3) / 4 + √5 / 4) ^ 2 * c⁻¹) * b

/-- Definitional unfolding of `rightEndpointG₁`. -/
theorem rightEndpointG₁_def (q b c : ℝ) :
    rightEndpointG₁ q b c =
      (((q * (c - Real.goldenRatio) + 3) / 4) ^ 2 - 5 / 16) ^ 2 +
        (((q * (c - Real.goldenRatio) + 3) / 4 - √5 / 4) ^ 2 * c +
          ((q * (c - Real.goldenRatio) + 3) / 4 + √5 / 4) ^ 2 * c⁻¹) * b :=
  rfl

/-- Compatibility of `rightEndpointG₁` with `vertexG₁` at
$a = (q/\sqrt{5})(c - \varphi) + 1/\sqrt{5}$. -/
theorem rightEndpointG₁_eq_vertexG₁ (q b c : ℝ) :
    rightEndpointG₁ q b c =
      vertexG₁ ((q / √5) * (c - Real.goldenRatio) + 1 / √5) b c := by
  rw [rightEndpointG₁_def, vertexG₁_def, shiftedG_def]
  have h5nz : √5 ≠ 0 := by norm_num
  have hw : (((q / √5) * (c - Real.goldenRatio) + 1 / √5) * √5 + 2) / 4 =
      (q * (c - Real.goldenRatio) + 3) / 4 := by field_simp; ring
  rw [hw]

/-- Evaluation of `rightEndpointG₁` at $c = \varphi$. -/
theorem rightEndpointG₁_goldenRatio (q b : ℝ) :
    rightEndpointG₁ q b Real.goldenRatio = 1 / 16 + (√5 / 2) * b := by
  rw [rightEndpointG₁_def, sub_self, mul_zero, zero_add]
  have h52 : √5 ^ 2 = (5 : ℝ) := by norm_num
  have h53 : √5 ^ 3 = 5 * √5 := by linear_combination √5 * h52
  have h1 : (((3 / 4 : ℝ) ^ 2 - 5 / 16) ^ 2 : ℝ) = 1 / 16 := by norm_num
  have h2 :
      ((3 / 4 - √5 / 4) ^ 2 * Real.goldenRatio + (3 / 4 + √5 / 4) ^ 2 * Real.goldenRatio⁻¹) =
        √5 / 2 := by
    have hinv : Real.goldenRatio⁻¹ = (√5 - 1) / 2 := by
      rw [Real.inv_goldenRatio, Real.goldenConj]; ring
    rw [hinv, Real.goldenRatio]
    ring_nf
    simp only [h53]
    ring
  rw [h1, h2]

private lemma right_deriv_poly_id (r5 u : ℝ) (hr5 : r5 ^ 2 = 5) :
    let q : ℝ := 9 / 10
    let φ := (1 + r5) / 2
    let c := 148 / 100 + u
    ((q * (c - φ) + 3) ^ 2 - 5) * ((q * (c - φ) + 3) / 4) * q * c ^ 2 +
      (56 / 100 : ℝ) * (2 * (q * (c - φ) + (3 - r5)) * q * c ^ 3 +
        (q * (c - φ) + (3 - r5)) ^ 2 * c ^ 2 +
        2 * (q * (c - φ) + (3 + r5)) * q * c -
        (q * (c - φ) + (3 + r5)) ^ 2) =
      (25643625739827 / 390625000000 + (-114297983961 / 3906250000) * r5) +
      (837777159077 / 6250000000 + (-60587858271 / 1250000000) * r5) * u +
      (23177878027 / 250000000 + (-1405771737 / 50000000) * r5) * u ^ 2 +
      (285961401 / 10000000 + (-11547909 / 2000000) * r5) * u ^ 3 +
      (1587519 / 400000 + (-19683 / 80000) * r5) * u ^ 4 +
      (6561 / 40000 : ℝ) * u ^ 5 := by
  have hr3 : r5 ^ 3 = 5 * r5 := by linear_combination r5 * hr5
  dsimp only
  ring_nf
  simp only [hr5, hr3]
  ring

/-- Positivity of the derivative of `rightEndpointG₁ (9 / 10) b` on $[1.48, \varphi]$ for
$b < 0.56$. -/
theorem deriv_rightEndpointG₁_pos {b c : ℝ}
    (hc : c ∈ Icc (148 / 100 : ℝ) Real.goldenRatio) (hb : b < 56 / 100) :
    0 < deriv (rightEndpointG₁ (9 / 10) b) c := by
  obtain ⟨h5lo, h5hi⟩ := sqrt_five_bounds
  obtain ⟨hφlo, hφhi⟩ := goldenRatio_bounds
  have hc_pos : 0 < c := by linarith [hc.1]
  set q : ℝ := 9 / 10
  let A₁ : ℝ :=
    ((q * (c - Real.goldenRatio) + 3) ^ 2 - 5) * ((q * (c - Real.goldenRatio) + 3) / 4) * q * c ^ 2
  let B₁ : ℝ :=
    2 * (q * (c - Real.goldenRatio) + (3 - √5)) * q * c ^ 3 +
      (q * (c - Real.goldenRatio) + (3 - √5)) ^ 2 * c ^ 2 +
      2 * (q * (c - Real.goldenRatio) + (3 + √5)) * q * c -
      (q * (c - Real.goldenRatio) + (3 + √5)) ^ 2
  have hderiv : deriv (rightEndpointG₁ q b) c = (A₁ + b * B₁) / (16 * c ^ 2) := by
    have hd := hasDerivAt_endpointAux q Real.goldenRatio 3 b c hc_pos.ne'
    have hfun : (fun x => (((q * (x - Real.goldenRatio) + 3) / 4) ^ 2 - 5 / 16) ^ 2 +
        (((q * (x - Real.goldenRatio) + 3) / 4 - √5 / 4) ^ 2 * x +
          ((q * (x - Real.goldenRatio) + 3) / 4 + √5 / 4) ^ 2 * x⁻¹) * b) =
        rightEndpointG₁ q b := rfl
    rw [hfun] at hd
    rw [hd.deriv]
  rw [hderiv]
  refine div_pos ?_ (by positivity)
  have hB₁_neg : B₁ < 0 := by
    have hUminus_nonneg : 0 ≤ q * (c - Real.goldenRatio) + (3 - √5) := by dsimp [q]; linarith [hc.1]
    have hUplus_nonneg : 0 ≤ q * (c - Real.goldenRatio) + (3 + √5) := by dsimp [q]; linarith [hc.1]
    have hc_le_φ : c ≤ Real.goldenRatio := hc.2
    have hc2_le : c ^ 2 ≤ Real.goldenRatio ^ 2 := by nlinarith
    have hc3_le : c ^ 3 ≤ Real.goldenRatio ^ 3 := by nlinarith
    have hB_upper :
        B₁ ≤ 2 * (q * (c - Real.goldenRatio) + (3 - √5)) * q * Real.goldenRatio ^ 3 +
          (q * (c - Real.goldenRatio) + (3 - √5)) ^ 2 * Real.goldenRatio ^ 2 +
          2 * (q * (c - Real.goldenRatio) + (3 + √5)) * q * Real.goldenRatio -
          (q * (c - Real.goldenRatio) + (3 + √5)) ^ 2 := by
      dsimp [B₁]
      nlinarith [mul_le_mul_of_nonneg_left hc3_le
          (by positivity : 0 ≤ 2 * (q * (c - Real.goldenRatio) + (3 - √5)) * q),
        mul_le_mul_of_nonneg_left hc2_le (sq_nonneg (q * (c - Real.goldenRatio) + (3 - √5))),
        mul_le_mul_of_nonneg_left hc_le_φ
          (by positivity : 0 ≤ 2 * (q * (c - Real.goldenRatio) + (3 + √5)) * q)]
    have hφ2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hφ3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
      calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [hφ2]
        _ = 2 * Real.goldenRatio + 1 := by linear_combination Real.goldenRatio_sq
    let A0 := q ^ 2 * (Real.goldenRatio ^ 2 - 1)
    let B0 := 2 * q * (3 - √5 - q * Real.goldenRatio) * Real.goldenRatio ^ 2 -
      2 * q * (3 + √5 - q * Real.goldenRatio) +
      2 * q ^ 2 * Real.goldenRatio ^ 3 + 2 * q ^ 2 * Real.goldenRatio
    let C0 := (3 - √5 - q * Real.goldenRatio) ^ 2 * Real.goldenRatio ^ 2 -
      (3 + √5 - q * Real.goldenRatio) ^ 2 +
      2 * q * (3 - √5 - q * Real.goldenRatio) * Real.goldenRatio ^ 3 +
      2 * q * (3 + √5 - q * Real.goldenRatio) * Real.goldenRatio
    have hquad_poly :
        ∀ x : ℝ,
          2 * (q * (x - Real.goldenRatio) + (3 - √5)) * q * Real.goldenRatio ^ 3 +
            (q * (x - Real.goldenRatio) + (3 - √5)) ^ 2 * Real.goldenRatio ^ 2 +
            2 * (q * (x - Real.goldenRatio) + (3 + √5)) * q * Real.goldenRatio -
            (q * (x - Real.goldenRatio) + (3 + √5)) ^ 2 =
          A0 * x ^ 2 + B0 * x + C0 := by
      intro x; dsimp [A0, B0, C0]; ring
    have hlead : 0 ≤ A0 := by dsimp [A0]; rw [hφ2]; dsimp [q]; nlinarith
    have h5sq : √5 ^ 2 = (5 : ℝ) := by norm_num
    have hval1 : A0 * 1 ^ 2 + B0 * 1 + C0 < 0 := by
      rw [← hquad_poly 1, hφ3, hφ2]; dsimp [q]; nlinarith [h5sq]
    have hvalφ : A0 * Real.goldenRatio ^ 2 + B0 * Real.goldenRatio + C0 < 0 := by
      rw [← hquad_poly Real.goldenRatio, sub_self, mul_zero, zero_add, hφ3, hφ2]
      dsimp [q]; nlinarith [h5sq]
    have hq_neg := quadratic_neg_on_Icc hlead (by linarith) hval1 hvalφ ⟨by linarith [hc.1], hc.2⟩
    rw [← hquad_poly c] at hq_neg
    exact lt_of_le_of_lt hB_upper hq_neg
  have hstep : A₁ + (56 / 100 : ℝ) * B₁ < A₁ + b * B₁ := by nlinarith
  refine lt_trans ?_ hstep
  set u := c - 148 / 100
  have hu_nonneg : 0 ≤ u := sub_nonneg.mpr hc.1
  have hpoly :
      A₁ + (56 / 100 : ℝ) * B₁ =
        (25643625739827 / 390625000000 + (-114297983961 / 3906250000) * √5) +
        (837777159077 / 6250000000 + (-60587858271 / 1250000000) * √5) * u +
        (23177878027 / 250000000 + (-1405771737 / 50000000) * √5) * u ^ 2 +
        (285961401 / 10000000 + (-11547909 / 2000000) * √5) * u ^ 3 +
        (1587519 / 400000 + (-19683 / 80000) * √5) * u ^ 4 +
        (6561 / 40000 : ℝ) * u ^ 5 := by
    have h := right_deriv_poly_id √5 u (by norm_num)
    have hcu : 148 / 100 + u = c := by dsimp [u]; ring
    dsimp [A₁, B₁, q]
    rw [← hcu]
    exact h
  have hd₀ : 0 < 25643625739827 / 390625000000 + (-114297983961 / 3906250000) * √5 := by
    linarith only [h5hi]
  have hd₁ : 0 ≤ 837777159077 / 6250000000 + (-60587858271 / 1250000000) * √5 := by
    linarith only [h5hi]
  have hd₂ : 0 ≤ 23177878027 / 250000000 + (-1405771737 / 50000000) * √5 := by
    linarith only [h5hi]
  have hd₃ : 0 ≤ 285961401 / 10000000 + (-11547909 / 2000000) * √5 := by
    linarith only [h5hi]
  have hd₄ : 0 ≤ 1587519 / 400000 + (-19683 / 80000) * √5 := by
    linarith only [h5hi]
  rw [hpoly]
  have hp1 : 0 ≤ (837777159077 / 6250000000 + (-60587858271 / 1250000000) * √5) * u :=
    mul_nonneg hd₁ hu_nonneg
  have hp2 : 0 ≤ (23177878027 / 250000000 + (-1405771737 / 50000000) * √5) * u ^ 2 :=
    mul_nonneg hd₂ (sq_nonneg u)
  have hp3 : 0 ≤ (285961401 / 10000000 + (-11547909 / 2000000) * √5) * u ^ 3 :=
    mul_nonneg hd₃ (pow_nonneg hu_nonneg 3)
  have hp4 : 0 ≤ (1587519 / 400000 + (-19683 / 80000) * √5) * u ^ 4 :=
    mul_nonneg hd₄ (pow_nonneg hu_nonneg 4)
  have hp5 : 0 ≤ (6561 / 40000 : ℝ) * u ^ 5 := by positivity
  linarith

/-- Strict monotonicity of `rightEndpointG₁ (9 / 10) b` on $[1.48, \varphi]$ for $b < 0.56$. -/
theorem strictMonoOn_rightEndpointG₁ {b : ℝ} (hb : b < 56 / 100) :
    StrictMonoOn (rightEndpointG₁ (9 / 10) b) (Icc (148 / 100 : ℝ) Real.goldenRatio) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · intro c hc
    have hc_pos : 0 < c := by linarith [hc.1]
    exact (hasDerivAt_endpointAux (9 / 10) Real.goldenRatio 3 b c
      hc_pos.ne').continuousAt.continuousWithinAt
  · intro c hc
    exact deriv_rightEndpointG₁_pos (interior_subset hc) hb

/-! ### Left endpoint analysis ($c$ near $\varphi^{-1}$) -/

/-- Choice of $a = c - \varphi^{-1} - 1/\sqrt{5}$ near the left endpoint: for
$c \in [\varphi^{-1}, 1]$, we have $a \in (-1, 1)$ and $H_a(c) \ge 0$. -/
theorem leftParamA_mem_Ioo_and_auxH_nonneg {c : ℝ}
    (hc : c ∈ Icc Real.goldenRatio⁻¹ (1 : ℝ)) :
    c - Real.goldenRatio⁻¹ - 1 / √5 ∈ Ioo (-1 : ℝ) 1 ∧
      0 ≤ auxH (c - Real.goldenRatio⁻¹ - 1 / √5) c := by
  obtain ⟨h5lo, h5hi⟩ := sqrt_five_bounds
  obtain ⟨hinvlo, hinvhi⟩ := inv_goldenRatio_bounds
  set a := c - Real.goldenRatio⁻¹ - 1 / √5
  have h5_pos : (0 : ℝ) < √5 := by positivity
  have hc_pos : 0 < c := by linarith only [hc.1, hinvlo]
  have hs5_lt1 : 1 / √5 < 1 := (div_lt_one h5_pos).mpr (by linarith only [h5lo])
  have ha_lo : -1 < a := by linarith only [hc.1, hs5_lt1]
  have ha_hi : a < 1 := by
    have h1s5 : 0 < 1 / √5 := by positivity
    linarith only [hc.2, hinvlo, h1s5]
  have h1a_pos : 0 < 1 + a := by linarith only [ha_lo]
  refine ⟨⟨ha_lo, ha_hi⟩, ?_⟩
  rw [auxH_def]
  have hnum_split :
      ((1 - a) / (1 + a)) ^ 2 * c + 1 / c - 1 / (1 + a) ^ 2 =
        ((1 - a) ^ 2 * c ^ 2 + (1 + a) ^ 2 - c) / ((1 + a) ^ 2 * c) := by field_simp
  rw [hnum_split]
  refine div_nonneg ?_ (by positivity)
  have h1ma_ge : Real.goldenRatio⁻¹ + 1 / √5 ≤ 1 - a := by dsimp [a]; linarith only [hc.2]
  have h1pa_ge : 1 - 1 / √5 ≤ 1 + a := by dsimp [a]; linarith only [hc.1]
  have hsq1 : (Real.goldenRatio⁻¹ + 1 / √5) ^ 2 ≤ (1 - a) ^ 2 := by
    have h0 : 0 ≤ Real.goldenRatio⁻¹ + 1 / √5 := by positivity
    nlinarith only [h0, h1ma_ge]
  have hsq2 : (1 - 1 / √5) ^ 2 ≤ (1 + a) ^ 2 := by
    have h0 : 0 ≤ 1 - 1 / √5 := by linarith only [hs5_lt1]
    nlinarith only [h0, h1pa_ge]
  have hred :
      (Real.goldenRatio⁻¹ + 1 / √5) ^ 2 * c ^ 2 - c + (1 - 1 / √5) ^ 2 ≤
        (1 - a) ^ 2 * c ^ 2 + (1 + a) ^ 2 - c := by
    nlinarith only [hsq1, hsq2, sq_nonneg c]
  set A := (Real.goldenRatio⁻¹ + 1 / √5) ^ 2
  set C := (1 - 1 / √5) ^ 2
  have hdiv_lo : (100000 / 223607 : ℝ) < 1 / √5 := by
    rw [div_lt_div_iff₀ (by norm_num) h5_pos]; linarith only [h5hi]
  have hdiv_hi : 1 / √5 < (100000 / 223606 : ℝ) := by
    rw [div_lt_div_iff₀ h5_pos (by norm_num)]; linarith only [h5lo]
  have hA_bd : (1134 / 1000 : ℝ) < A := by
    dsimp [A]; nlinarith only [hinvlo, hdiv_lo]
  have hC_bd : (304 / 1000 : ℝ) < C := by
    dsimp [C]; nlinarith only [hdiv_hi]
  have hdisc : 1 < 4 * A * C := by nlinarith only [hA_bd, hC_bd]
  have hquad_pos : 0 < 4 * A * (A * c ^ 2 - c + C) := by
    have hcomp : 4 * A * (A * c ^ 2 - c + C) = (2 * A * c - 1) ^ 2 + (4 * A * C - 1) := by ring
    rw [hcomp]
    linarith only [hdisc, sq_nonneg (2 * A * c - 1)]
  have hquad_nonneg : 0 ≤ A * c ^ 2 - c + C :=
    (pos_of_mul_pos_right hquad_pos (by positivity : 0 ≤ 4 * A)).le
  linarith only [hred, hquad_nonneg]

private lemma left_delta_poly_ids (r5 t : ℝ) (hr5 : r5 ^ 2 = 5) :
    let ψ := (r5 - 1) / 2
    let φt := (r5 * t - 1 - r5) * (t + ψ) ^ 2 + r5 * t - 1 + r5
    let P := r5 * t ^ 2 - 2 * ψ ^ 3 * t + (r5 * (ψ ^ 2 + 1) - 4)
    φt = t * P ∧
      r5 * t * (r5 * t - 1) * (r5 * t - 2) * (t + ψ) + 4 * φt =
        t * (5 * r5 * t ^ 3 + r5 * ψ ^ 2 * t ^ 2 + ((47 - 27 * r5) / 2) * t + (9 * r5 - 21)) := by
  have hr3 : r5 ^ 3 = 5 * r5 := by linear_combination r5 * hr5
  have hr4 : r5 ^ 4 = (25 : ℝ) := by linear_combination (r5 ^ 2 + 5) * hr5
  dsimp only
  constructor <;> · ring_nf; simp only [hr5, hr3, hr4]; ring

/-- Sign of the vertex difference near the left endpoint: for $b \ge 1/2$ and
$c \in [\varphi^{-1}, 1]$, with $a = c - \varphi^{-1} - 1/\sqrt{5}$, we have
$\Delta_{a,b,c} \le 0$. -/
theorem vertexDelta_left_nonpos {b c : ℝ} (hb : (1 / 2 : ℝ) ≤ b)
    (hc : c ∈ Icc Real.goldenRatio⁻¹ (1 : ℝ)) :
    vertexDelta (c - Real.goldenRatio⁻¹ - 1 / √5) b c ≤ 0 := by
  obtain ⟨h5lo, h5hi⟩ := sqrt_five_bounds
  obtain ⟨hinvlo, hinvhi⟩ := inv_goldenRatio_bounds
  have hc_pos : 0 < c := by linarith only [hc.1, hinvlo]
  set t := c - Real.goldenRatio⁻¹
  set a := t - 1 / √5
  have ht_nonneg : 0 ≤ t := sub_nonneg.mpr hc.1
  have h52 : √5 ^ 2 = (5 : ℝ) := by norm_num
  have h53 : √5 ^ 3 = 5 * √5 := by linear_combination √5 * h52
  have h54 : √5 ^ 4 = (25 : ℝ) := by linear_combination (√5 ^ 2 + 5) * h52
  have hinv_eq : Real.goldenRatio⁻¹ = (√5 - 1) / 2 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  have ht_le : t ≤ Real.goldenRatio⁻¹ ^ 2 := by
    have hsq_inv : Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := by
      rw [hinv_eq]; linear_combination (1 / 4) * h52
    dsimp [t]; linarith only [hc.2, hsq_inv]
  have ha5 : √5 * a = √5 * t - 1 := by dsimp [a]; field_simp
  let P : ℝ → ℝ := fun s =>
    √5 * s ^ 2 - 2 * Real.goldenRatio⁻¹ ^ 3 * s + (√5 * (Real.goldenRatio⁻¹ ^ 2 + 1) - 4)
  have hP0 : √5 * 0 ^ 2 + (-2 * Real.goldenRatio⁻¹ ^ 3) * 0 +
      (√5 * (Real.goldenRatio⁻¹ ^ 2 + 1) - 4) < 0 := by
    rw [hinv_eq]; ring_nf; simp only [h52, h53]; linarith only [h5hi]
  have hP1 : √5 * (Real.goldenRatio⁻¹ ^ 2) ^ 2 +
      (-2 * Real.goldenRatio⁻¹ ^ 3) * (Real.goldenRatio⁻¹ ^ 2) +
      (√5 * (Real.goldenRatio⁻¹ ^ 2 + 1) - 4) < 0 := by
    rw [hinv_eq]; ring_nf; simp only [h52, h54]; linarith only [h5hi]
  have hP_neg : P t < 0 := by
    have := quadratic_neg_on_Icc (by positivity : (0 : ℝ) ≤ √5)
      (by positivity : (0 : ℝ) ≤ Real.goldenRatio⁻¹ ^ 2) hP0 hP1 ⟨ht_nonneg, ht_le⟩
    dsimp [P]; linarith only [this]
  obtain ⟨hφt_eq, hidF⟩ := left_delta_poly_ids √5 t h52
  rw [← hinv_eq] at hφt_eq hidF
  let φt : ℝ := (√5 * t - 1 - √5) * (t + Real.goldenRatio⁻¹) ^ 2 + √5 * t - 1 + √5
  have hφt_nonpos : φt ≤ 0 := by
    change φt = t * P t at hφt_eq
    rw [hφt_eq]
    exact mul_nonpos_of_nonneg_of_nonpos ht_nonneg hP_neg.le
  have hdelta_mul :
      16 * c * vertexDelta a b c =
        √5 * t * (√5 * t - 1) * (√5 * t - 2) * (t + Real.goldenRatio⁻¹) + 8 * b * φt := by
    rw [vertexDelta_eq]
    have hc_eq : c = t + Real.goldenRatio⁻¹ := by dsimp [t]; ring
    have hsplit :
        16 * c * (√5 * a * (5 * a ^ 2 - 1) / 16 +
            (√5 * b / 2) * ((a - 1) * c + (a + 1) * c⁻¹)) =
          c * ((√5 * a) * ((√5 * a) ^ 2 - 1)) +
            8 * b * ((√5 * a - √5) * c ^ 2 + (√5 * a + √5)) := by
      have hsqa : (√5 * a) ^ 2 = 5 * a ^ 2 := by rw [mul_pow, h52]
      rw [hsqa]
      field_simp
      ring
    rw [hsplit, ha5, ← hc_eq]
    dsimp [φt]; rw [← hc_eq]; ring
  have hupper :
      16 * c * vertexDelta a b c ≤
        √5 * t * (√5 * t - 1) * (√5 * t - 2) * (t + Real.goldenRatio⁻¹) + 4 * φt := by
    rw [hdelta_mul]; nlinarith only [hb, hφt_nonpos]
  have hF_nonpos :
      √5 * t * (√5 * t - 1) * (√5 * t - 2) * (t + Real.goldenRatio⁻¹) + 4 * φt ≤ 0 := by
    change √5 * t * (√5 * t - 1) * (√5 * t - 2) * (t + Real.goldenRatio⁻¹) + 4 * φt = _ at hidF
    rw [hidF]
    refine mul_nonpos_of_nonneg_of_nonpos ht_nonneg ?_
    have hinv_nonneg : 0 ≤ Real.goldenRatio⁻¹ := by linarith only [hinvlo]
    have hsq : Real.goldenRatio⁻¹ ^ 2 < 382 / 1000 := by nlinarith only [hinv_nonneg, hinvhi]
    have ht_bd : t ≤ 382 / 1000 := by linarith only [ht_le, hsq]
    have hG0 : 9 * √5 - 21 ≤ 0 := by linarith only [h5hi]
    have ht2 : t ^ 2 ≤ (382 / 1000 : ℝ) ^ 2 := by nlinarith only [ht_nonneg, ht_bd]
    have h5pos : (0 : ℝ) ≤ √5 := by positivity
    have h5t2 : 5 * √5 * t ^ 2 ≤ 5 * √5 * (382 / 1000 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left ht2 (by positivity)
    have hrt_bd : √5 * Real.goldenRatio⁻¹ ^ 2 * t ≤ √5 * (382 / 1000) * (382 / 1000) := by
      have ha1 : √5 * Real.goldenRatio⁻¹ ^ 2 ≤ √5 * (382 / 1000) :=
        mul_le_mul_of_nonneg_left hsq.le h5pos
      have ha2 : 0 ≤ √5 * Real.goldenRatio⁻¹ ^ 2 := by positivity
      nlinarith only [ha1, ha2, ht_nonneg, ht_bd]
    have hlin_t :
        5 * √5 * t ^ 2 + √5 * Real.goldenRatio⁻¹ ^ 2 * t + (47 - 27 * √5) / 2 ≤ 0 := by
      linarith only [h5lo, h5hi, h5t2, hrt_bd]
    nlinarith only [ht_nonneg, hG0, hlin_t]
  exact nonpos_of_mul_nonpos_right (le_trans hupper hF_nonpos) (by positivity)

/-- The left-endpoint upper bound function $g_2(b, c)$ (`2_4`, lines 205–209). -/
def leftEndpointG₂ (b c : ℝ) : ℝ :=
  (((√5 * (c - Real.goldenRatio⁻¹) - 3) / 4) ^ 2 - 5 / 16) ^ 2 +
    (((√5 * (c - Real.goldenRatio⁻¹) - 3) / 4 - √5 / 4) ^ 2 * c +
      ((√5 * (c - Real.goldenRatio⁻¹) - 3) / 4 + √5 / 4) ^ 2 * c⁻¹) * b

/-- Definitional unfolding of `leftEndpointG₂`. -/
theorem leftEndpointG₂_def (b c : ℝ) :
    leftEndpointG₂ b c =
      (((√5 * (c - Real.goldenRatio⁻¹) - 3) / 4) ^ 2 - 5 / 16) ^ 2 +
        (((√5 * (c - Real.goldenRatio⁻¹) - 3) / 4 - √5 / 4) ^ 2 * c +
          ((√5 * (c - Real.goldenRatio⁻¹) - 3) / 4 + √5 / 4) ^ 2 * c⁻¹) * b :=
  rfl

/-- Compatibility of `leftEndpointG₂` with `vertexG₂` at $a = c - \varphi^{-1} - 1/\sqrt{5}$. -/
theorem leftEndpointG₂_eq_vertexG₂ (b c : ℝ) :
    leftEndpointG₂ b c = vertexG₂ (c - Real.goldenRatio⁻¹ - 1 / √5) b c := by
  rw [leftEndpointG₂_def, vertexG₂_def, shiftedG_def]
  have h5nz : √5 ≠ 0 := by norm_num
  have hw : ((c - Real.goldenRatio⁻¹ - 1 / √5) * √5 - 2) / 4 =
      (√5 * (c - Real.goldenRatio⁻¹) - 3) / 4 := by field_simp; ring
  rw [hw]

/-- Evaluation of `leftEndpointG₂` at $c = \varphi^{-1}$. -/
theorem leftEndpointG₂_inv_goldenRatio (b : ℝ) :
    leftEndpointG₂ b Real.goldenRatio⁻¹ = 1 / 16 + (√5 / 2) * b := by
  rw [leftEndpointG₂_def, sub_self, mul_zero, zero_sub]
  have h52 : √5 ^ 2 = (5 : ℝ) := by norm_num
  have h53 : √5 ^ 3 = 5 * √5 := by linear_combination √5 * h52
  have h1 : (((-3 / 4 : ℝ) ^ 2 - 5 / 16) ^ 2 : ℝ) = 1 / 16 := by norm_num
  have h2 :
      ((-3 / 4 - √5 / 4) ^ 2 * Real.goldenRatio⁻¹ +
        (-3 / 4 + √5 / 4) ^ 2 * (Real.goldenRatio⁻¹)⁻¹) = √5 / 2 := by
    have hinv : Real.goldenRatio⁻¹ = (√5 - 1) / 2 := by
      rw [Real.inv_goldenRatio, Real.goldenConj]; ring
    rw [inv_inv, hinv, Real.goldenRatio]
    ring_nf
    simp only [h53]
    ring
  rw [h1, h2]

private lemma left_deriv_poly_ids (r5 t : ℝ) (hr5 : r5 ^ 2 = 5) :
    let c := (r5 - 1) / 2 + t
    let A := ((r5 * t - 3) ^ 2 - 5) * ((r5 * t - 3) / 4) * r5 * c ^ 2
    let B :=
      2 * (r5 * t - (3 + r5)) * r5 * c ^ 3 +
        (r5 * t - (3 + r5)) ^ 2 * c ^ 2 +
        2 * (r5 * t - (3 - r5)) * r5 * c -
        (r5 * t - (3 - r5)) ^ 2
    B = (-38 + 18 * r5) + (-9 + 7 * r5) * t + (43 / 2 - (43 / 2) * r5) * t ^ 2 +
          (-40 + 8 * r5) * t ^ 3 + 15 * t ^ 4 ∧
      A + (56 / 100 : ℝ) * B =
        (-689 / 50 + (279 / 50) * r5) + (2121 / 100 + (-683 / 100) * r5) * t +
        (2533 / 200 + (-883 / 200) * r5) * t ^ 2 + (-1671 / 40 + (2521 / 200) * r5) * t ^ 3 +
        (43 / 20 + (-5) * r5) * t ^ 4 + (25 / 4 : ℝ) * t ^ 5 := by
  have hr3 : r5 ^ 3 = 5 * r5 := by linear_combination r5 * hr5
  have hr4 : r5 ^ 4 = (25 : ℝ) := by linear_combination (r5 ^ 2 + 5) * hr5
  have hr5_5 : r5 ^ 5 = 25 * r5 := by linear_combination r5 * hr4
  have hr6 : r5 ^ 6 = (125 : ℝ) := by linear_combination (r5 ^ 4 + 5 * r5 ^ 2 + 25) * hr5
  dsimp only
  constructor
  · ring_nf; simp only [hr5, hr3, hr4, hr5_5]; ring
  · ring_nf; simp only [hr5, hr3, hr4, hr5_5, hr6]; ring

/-- Negativity of the derivative of `leftEndpointG₂ b` on $[\varphi^{-1}, 0.68]$ for
$b < 0.56$. -/
theorem deriv_leftEndpointG₂_neg {b c : ℝ}
    (hb : b < 56 / 100) (hc : c ∈ Icc Real.goldenRatio⁻¹ (68 / 100 : ℝ)) :
    deriv (leftEndpointG₂ b) c < 0 := by
  obtain ⟨h5lo, h5hi⟩ := sqrt_five_bounds
  obtain ⟨hinvlo, hinvhi⟩ := inv_goldenRatio_bounds
  have hc_pos : 0 < c := by linarith only [hc.1, hinvlo]
  let A₂ : ℝ :=
    ((√5 * (c - Real.goldenRatio⁻¹) - 3) ^ 2 - 5) *
      ((√5 * (c - Real.goldenRatio⁻¹) - 3) / 4) * √5 * c ^ 2
  let B₂ : ℝ :=
    2 * (√5 * (c - Real.goldenRatio⁻¹) - (3 + √5)) * √5 * c ^ 3 +
      (√5 * (c - Real.goldenRatio⁻¹) - (3 + √5)) ^ 2 * c ^ 2 +
      2 * (√5 * (c - Real.goldenRatio⁻¹) - (3 - √5)) * √5 * c -
      (√5 * (c - Real.goldenRatio⁻¹) - (3 - √5)) ^ 2
  have hderiv : deriv (leftEndpointG₂ b) c = (A₂ + b * B₂) / (16 * c ^ 2) := by
    have hd := hasDerivAt_endpointAux √5 Real.goldenRatio⁻¹ (-3) b c hc_pos.ne'
    have hfun : (fun x => (((√5 * (x - Real.goldenRatio⁻¹) + -3) / 4) ^ 2 - 5 / 16) ^ 2 +
        (((√5 * (x - Real.goldenRatio⁻¹) + -3) / 4 - √5 / 4) ^ 2 * x +
          ((√5 * (x - Real.goldenRatio⁻¹) + -3) / 4 + √5 / 4) ^ 2 * x⁻¹) * b) =
        leftEndpointG₂ b := by
      ext x; rw [leftEndpointG₂_def]; ring_nf
    rw [hfun] at hd
    rw [hd.deriv]
    dsimp [A₂, B₂]
    ring
  rw [hderiv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  set t := c - Real.goldenRatio⁻¹
  have ht_nonneg : 0 ≤ t := sub_nonneg.mpr hc.1
  have ht_le : t ≤ 62 / 1000 := by linarith only [hc.2, hinvlo]
  have hinv_eq : Real.goldenRatio⁻¹ = (√5 - 1) / 2 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  have hc_eq : (√5 - 1) / 2 + t = c := by rw [← hinv_eq]; dsimp [t]; ring
  have hct_eq : c - Real.goldenRatio⁻¹ = t := rfl
  obtain ⟨hB₂_eq, hP₂_eq⟩ := left_deriv_poly_ids √5 t (by norm_num)
  change _ = _ at hB₂_eq hP₂_eq
  rw [hc_eq] at hB₂_eq hP₂_eq
  have ht2 : t ^ 2 ≤ (62 / 1000 : ℝ) ^ 2 := by gcongr
  have ht3 : t ^ 3 ≤ (62 / 1000 : ℝ) ^ 3 := by gcongr
  have hB₂_pos : 0 < B₂ := by
    have hB_id : B₂ = (-38 + 18 * √5) + (-9 + 7 * √5) * t + (43 / 2 - (43 / 2) * √5) * t ^ 2 +
        (-40 + 8 * √5) * t ^ 3 + 15 * t ^ 4 := by
      dsimp [B₂]; rw [hct_eq]; exact hB₂_eq
    have hb₀ : 2 < -38 + 18 * √5 := by linarith only [h5lo]
    have hb₁ : 0 ≤ -9 + 7 * √5 := by linarith only [h5lo]
    have hb₂ : -27 ≤ 43 / 2 - (43 / 2) * √5 := by linarith only [h5hi]
    have hb₃ : -23 ≤ -40 + 8 * √5 := by linarith only [h5lo]
    have hp1 : 0 ≤ (-9 + 7 * √5) * t := mul_nonneg hb₁ ht_nonneg
    have hp2 : -27 * (62 / 1000 : ℝ) ^ 2 ≤ (43 / 2 - (43 / 2) * √5) * t ^ 2 := by
      nlinarith only [hb₂, ht2, sq_nonneg t]
    have hp3 : -23 * (62 / 1000 : ℝ) ^ 3 ≤ (-40 + 8 * √5) * t ^ 3 := by
      nlinarith only [hb₃, ht3, pow_nonneg ht_nonneg 3]
    have hp4 : 0 ≤ 15 * t ^ 4 := by positivity
    rw [hB_id]
    linarith only [hb₀, hp1, hp2, hp3, hp4]
  have hstep : A₂ + b * B₂ < A₂ + (56 / 100 : ℝ) * B₂ := by nlinarith only [hb, hB₂_pos]
  refine lt_trans hstep ?_
  have hP_id :
      A₂ + (56 / 100 : ℝ) * B₂ =
        (-689 / 50 + (279 / 50) * √5) + (2121 / 100 + (-683 / 100) * √5) * t +
        (2533 / 200 + (-883 / 200) * √5) * t ^ 2 + (-1671 / 40 + (2521 / 200) * √5) * t ^ 3 +
        (43 / 20 + (-5) * √5) * t ^ 4 + (25 / 4 : ℝ) * t ^ 5 := by
    dsimp [A₂, B₂]; rw [hct_eq]; exact hP₂_eq
  have he₀ : -689 / 50 + (279 / 50) * √5 < -13 / 10 := by linarith only [h5hi]
  have he₁_nonneg : 0 ≤ 2121 / 100 + (-683 / 100) * √5 := by linarith only [h5hi]
  have he₁_le : 2121 / 100 + (-683 / 100) * √5 < 6 := by linarith only [h5lo]
  have he₂_nonneg : 0 ≤ 2533 / 200 + (-883 / 200) * √5 := by linarith only [h5hi]
  have he₂_le : 2533 / 200 + (-883 / 200) * √5 < 3 := by linarith only [h5lo]
  have he₃ : -1671 / 40 + (2521 / 200) * √5 ≤ 0 := by linarith only [h5hi]
  have he₄ : 43 / 20 + (-5) * √5 ≤ 0 := by linarith only [h5lo]
  have ht1_bd : (2121 / 100 + (-683 / 100) * √5) * t ≤ 6 * (62 / 1000) := by
    nlinarith only [he₁_nonneg, he₁_le, ht_nonneg, ht_le]
  have ht2_bd : (2533 / 200 + (-883 / 200) * √5) * t ^ 2 ≤ 3 * (62 / 1000) ^ 2 := by
    nlinarith only [he₂_nonneg, he₂_le, ht2, sq_nonneg t]
  have ht3_bd : (-1671 / 40 + (2521 / 200) * √5) * t ^ 3 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg he₃ (pow_nonneg ht_nonneg 3)
  have ht4_bd : (43 / 20 + (-5) * √5) * t ^ 4 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg he₄ (pow_nonneg ht_nonneg 4)
  have ht5_bd : (25 / 4 : ℝ) * t ^ 5 ≤ (25 / 4) * (62 / 1000) ^ 5 := by
    have hpow5 : t ^ 5 ≤ (62 / 1000 : ℝ) ^ 5 := by gcongr
    linarith only [hpow5]
  rw [hP_id]
  linarith only [he₀, ht1_bd, ht2_bd, ht3_bd, ht4_bd, ht5_bd]

/-- Strict antitone monotonicity of `leftEndpointG₂ b` on $[\varphi^{-1}, 0.68]$ for
$b < 0.56$. -/
theorem strictAntiOn_leftEndpointG₂ {b : ℝ} (hb : b < 56 / 100) :
    StrictAntiOn (leftEndpointG₂ b) (Icc Real.goldenRatio⁻¹ (68 / 100 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · intro c hc
    have hc_pos : 0 < c := by linarith [hc.1, inv_goldenRatio_bounds.1]
    have hd := hasDerivAt_endpointAux √5 Real.goldenRatio⁻¹ (-3) b c hc_pos.ne'
    have hfun : (fun x => (((√5 * (x - Real.goldenRatio⁻¹) + -3) / 4) ^ 2 - 5 / 16) ^ 2 +
        (((√5 * (x - Real.goldenRatio⁻¹) + -3) / 4 - √5 / 4) ^ 2 * x +
          ((√5 * (x - Real.goldenRatio⁻¹) + -3) / 4 + √5 / 4) ^ 2 * x⁻¹) * b) =
        leftEndpointG₂ b := by
      ext x; rw [leftEndpointG₂_def]; ring_nf
    rw [hfun] at hd
    exact hd.continuousAt.continuousWithinAt
  · intro c hc
    exact deriv_leftEndpointG₂_neg hb (interior_subset hc)

/-! ### Combined endpoint height bounds -/

/-- Height bound near the right endpoint $c \in [1.48, \varphi]$: if
$y_1, y_2 > 0$, $y_1 y_2 > 0.54$, $y_2 / y_1 \in [1.48, \varphi]$, and some point of
$P_a$ with $a = (0.9/\sqrt{5})(y_2/y_1 - \varphi) + 1/\sqrt{5}$ satisfies
$f_{y_1,y_2}(x_1, x_2) \ge 1$, then $y_1 y_2 \ge \sqrt{5}/4$, with equality forcing
$y_2 / y_1 = \varphi$. -/
theorem endpoint_right_bound {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (hc : y₂ / y₁ ∈ Icc (148 / 100 : ℝ) Real.goldenRatio)
    (hx : ∃ p ∈ parallelogramPlane (((9 / 10 : ℝ) / √5) * (y₂ / y₁ - Real.goldenRatio) + 1 / √5) 5,
      1 ≤ normSqFunc y₁ y₂ p.1 p.2) :
    √5 / 4 ≤ y₁ * y₂ ∧ (y₁ * y₂ = √5 / 4 → y₂ / y₁ = Real.goldenRatio) := by
  set b := y₁ * y₂
  set c := y₂ / y₁
  have hb_pos : 0 < b := mul_pos hy₁ hy₂
  have hs5_bd := sqrt_five_bounds
  by_cases h56 : (56 / 100 : ℝ) ≤ b
  · have hlt : √5 / 4 < b := by linarith [hs5_bd.2]
    exact ⟨hlt.le, fun heq => absurd heq hlt.ne'⟩
  · have hb_lt : b < 56 / 100 := not_le.mp h56
    rcases hx with ⟨⟨x₁, x₂⟩, hp, hnorm⟩
    have hc1φ : c ∈ Icc (1 : ℝ) Real.goldenRatio := ⟨by linarith [hc.1], hc.2⟩
    have hparam := rightParamA_mem_Ioo_and_auxH_nonneg hc1φ nine_tenths_div_sqrt_five_mem_Icc
    set a := ((9 / 10 : ℝ) / √5) * (c - Real.goldenRatio) + 1 / √5
    have hg : ∃ x₀ ∈ ({(√5 * (1 + a) - 2) / 4, (√5 * (1 + a) + 2) / 4} : Set ℝ),
        ∀ x ∈ Icc ((√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) + 2) / 4),
          edgeFuncG y₁ y₂ 5 x ≤ edgeFuncG y₁ y₂ 5 x₀ := by
      obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncG_max_at_endpoint a hy₁ hy₂ hb
      exact ⟨x₀, hx₀, h1⟩
    have hh : ∃ x₀ ∈ ({(-√5 * (1 + a) - 2) / 4, (√5 * (1 + a) - 2) / 4} : Set ℝ),
        ∀ x ∈ Icc ((-√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) - 2) / 4),
          edgeFuncH y₁ y₂ a x ≤ edgeFuncH y₁ y₂ a x₀ := by
      obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncH_max_at_endpoint hy₁ hy₂ hb hparam.1 hparam.2
      exact ⟨x₀, hx₀, h1⟩
    have hpar :=
      parallelogram_max_le_vertices hy₁ hy₂ (by norm_num : (0 : ℝ) < 5) hparam.1 hg hh hp
    have hdelta : 0 ≤ vertexDelta a b c := vertexDelta_right_nonneg (by linarith) hc1φ
    have hmax_eq :
        max (shiftedG 5 b c ((a * √5 + 2) / 4)) (shiftedG 5 b c ((a * √5 - 2) / 4)) =
          rightEndpointG₁ (9 / 10) b c := by
      have hle : vertexG₂ a b c ≤ vertexG₁ a b c := by rw [vertexDelta_def] at hdelta; linarith
      rw [← vertexG₁_def, ← vertexG₂_def, max_eq_left hle, rightEndpointG₁_eq_vertexG₁]
    have hpar' : normSqFunc y₁ y₂ x₁ x₂ - b ^ 2 ≤ rightEndpointG₁ (9 / 10) b c := by
      have hb2 : y₁ ^ 2 * y₂ ^ 2 = b ^ 2 := by dsimp [b]; ring
      rw [← hb2, ← hmax_eq]
      exact hpar
    have hmono := strictMonoOn_rightEndpointG₁ hb_lt
    have hφ_mem : Real.goldenRatio ∈ Icc (148 / 100 : ℝ) Real.goldenRatio :=
      ⟨by linarith [goldenRatio_bounds.1], le_rfl⟩
    have h_ub : rightEndpointG₁ (9 / 10) b c ≤ 1 / 16 + (√5 / 2) * b := by
      rw [← rightEndpointG₁_goldenRatio (9 / 10) b]
      exact hmono.monotoneOn hc hφ_mem hc.2
    have hquad : 0 ≤ 1 / 16 - 1 + (√5 / 2) * b + b ^ 2 := by linarith
    have hred := quadBoundR_reduction hb_pos (by positivity : 0 ≤ √5 / 2)
      quadBoundR_endpoint_val.ge hquad
    refine ⟨hred.1, ?_⟩
    intro heq
    have hzero : 1 / 16 - 1 + (√5 / 2) * b + b ^ 2 = 0 :=
      hred.2.2 quadBoundR_endpoint_val heq
    by_contra hne
    have hlt_c : c < Real.goldenRatio := lt_of_le_of_ne hc.2 hne
    have hlt_g1 : rightEndpointG₁ (9 / 10) b c < rightEndpointG₁ (9 / 10) b Real.goldenRatio :=
      hmono hc hφ_mem hlt_c
    rw [rightEndpointG₁_goldenRatio] at hlt_g1
    linarith

/-- Height bound near the left endpoint $c \in [\varphi^{-1}, 0.68]$: if
$y_1, y_2 > 0$, $y_1 y_2 > 0.54$, $y_2 / y_1 \in [\varphi^{-1}, 0.68]$, and some point of
$P_a$ with $a = y_2/y_1 - \varphi^{-1} - 1/\sqrt{5}$ satisfies $f_{y_1,y_2}(x_1, x_2) \ge 1$,
then $y_1 y_2 \ge \sqrt{5}/4$, with equality forcing $y_2 / y_1 = \varphi^{-1}$. -/
theorem endpoint_left_bound {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (hc : y₂ / y₁ ∈ Icc Real.goldenRatio⁻¹ (68 / 100 : ℝ))
    (hx : ∃ p ∈ parallelogramPlane (y₂ / y₁ - Real.goldenRatio⁻¹ - 1 / √5) 5,
      1 ≤ normSqFunc y₁ y₂ p.1 p.2) :
    √5 / 4 ≤ y₁ * y₂ ∧ (y₁ * y₂ = √5 / 4 → y₂ / y₁ = Real.goldenRatio⁻¹) := by
  set b := y₁ * y₂
  set c := y₂ / y₁
  have hb_pos : 0 < b := mul_pos hy₁ hy₂
  have hs5_bd := sqrt_five_bounds
  by_cases h56 : (56 / 100 : ℝ) ≤ b
  · have hlt : √5 / 4 < b := by linarith [hs5_bd.2]
    exact ⟨hlt.le, fun heq => absurd heq hlt.ne'⟩
  · have hb_lt : b < 56 / 100 := not_le.mp h56
    rcases hx with ⟨⟨x₁, x₂⟩, hp, hnorm⟩
    have hcφ1 : c ∈ Icc Real.goldenRatio⁻¹ (1 : ℝ) := ⟨hc.1, by linarith [hc.2]⟩
    have hparam := leftParamA_mem_Ioo_and_auxH_nonneg hcφ1
    set a := c - Real.goldenRatio⁻¹ - 1 / √5
    have hg : ∃ x₀ ∈ ({(√5 * (1 + a) - 2) / 4, (√5 * (1 + a) + 2) / 4} : Set ℝ),
        ∀ x ∈ Icc ((√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) + 2) / 4),
          edgeFuncG y₁ y₂ 5 x ≤ edgeFuncG y₁ y₂ 5 x₀ := by
      obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncG_max_at_endpoint a hy₁ hy₂ hb
      exact ⟨x₀, hx₀, h1⟩
    have hh : ∃ x₀ ∈ ({(-√5 * (1 + a) - 2) / 4, (√5 * (1 + a) - 2) / 4} : Set ℝ),
        ∀ x ∈ Icc ((-√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) - 2) / 4),
          edgeFuncH y₁ y₂ a x ≤ edgeFuncH y₁ y₂ a x₀ := by
      obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncH_max_at_endpoint hy₁ hy₂ hb hparam.1 hparam.2
      exact ⟨x₀, hx₀, h1⟩
    have hpar := parallelogram_max_le_vertices hy₁ hy₂ (by norm_num : (0 : ℝ) < 5) hparam.1 hg hh hp
    have hdelta : vertexDelta a b c ≤ 0 := vertexDelta_left_nonpos (by linarith) hcφ1
    have hmax_eq :
        max (shiftedG 5 b c ((a * √5 + 2) / 4)) (shiftedG 5 b c ((a * √5 - 2) / 4)) =
          leftEndpointG₂ b c := by
      have hle : vertexG₁ a b c ≤ vertexG₂ a b c := by rw [vertexDelta_def] at hdelta; linarith
      rw [← vertexG₁_def, ← vertexG₂_def, max_eq_right hle, leftEndpointG₂_eq_vertexG₂]
    have hpar' : normSqFunc y₁ y₂ x₁ x₂ - b ^ 2 ≤ leftEndpointG₂ b c := by
      have hb2 : y₁ ^ 2 * y₂ ^ 2 = b ^ 2 := by dsimp [b]; ring
      rw [← hb2, ← hmax_eq]
      exact hpar
    have hanti := strictAntiOn_leftEndpointG₂ hb_lt
    have hinv_mem : Real.goldenRatio⁻¹ ∈ Icc Real.goldenRatio⁻¹ (68 / 100 : ℝ) :=
      ⟨le_rfl, by linarith [inv_goldenRatio_bounds.2]⟩
    have h_ub : leftEndpointG₂ b c ≤ 1 / 16 + (√5 / 2) * b := by
      rw [← leftEndpointG₂_inv_goldenRatio b]
      exact hanti.antitoneOn hinv_mem hc hc.1
    have hquad : 0 ≤ 1 / 16 - 1 + (√5 / 2) * b + b ^ 2 := by linarith
    have hred := quadBoundR_reduction hb_pos (by positivity : 0 ≤ √5 / 2)
      quadBoundR_endpoint_val.ge hquad
    refine ⟨hred.1, ?_⟩
    intro heq
    have hzero : 1 / 16 - 1 + (√5 / 2) * b + b ^ 2 = 0 :=
      hred.2.2 quadBoundR_endpoint_val heq
    by_contra hne
    have hlt_c : Real.goldenRatio⁻¹ < c := lt_of_le_of_ne hc.1 (Ne.symm hne)
    have hlt_g2 : leftEndpointG₂ b c < leftEndpointG₂ b Real.goldenRatio⁻¹ :=
      hanti hinv_mem hc hlt_c
    rw [leftEndpointG₂_inv_goldenRatio] at hlt_g2
    linarith

end Papers.arxiv_2403_00469

end
