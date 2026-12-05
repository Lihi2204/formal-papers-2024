module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2406_18396.LempertRetracts
public import Papers.arxiv_2406_18396.TetrablockBasic

import PaperLib.Analysis.SeveralComplexVariables.CartanRigidity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Geometry, Automorphisms, Lempert Property, Shilov Boundary, and Slices of the Lie Ball

This module establishes the complex-analytic and convex geometry of the classical Cartan domain of
type IV (the Lie ball $L_n$), its symmetric-matrix model $R_{III}(2)$, its Shilov boundary
$\partial_S L_n$, holomorphic graphs over $L_2$ in $L_3$, and higher-dimensional retracts of
$L_{2n}$ from Gargi Ghosh and Włodzimierz Zwonek, *"Holomorphic retracts in the Lie ball and the
tetrablock"* (`arXiv:2406.18396v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18396.lieNorm`, `Papers.arxiv_2406_18396.lieNorm_eq_sSup`,
  `Papers.arxiv_2406_18396.convex_lieBall`, `Papers.arxiv_2406_18396.closure_lieBall`,
  `Papers.arxiv_2406_18396.lieBallLinearIso`.
* `Papers.arxiv_2406_18396.symmMatrixMobius`, `Papers.arxiv_2406_18396.lieBallThreeMobius`,
  `Papers.arxiv_2406_18396.isLempertDomain_symmMatrixTwoBall`,
  `Papers.arxiv_2406_18396.isLempertDomain_lieBall_three`,
  `Papers.arxiv_2406_18396.isLempertDomain_lieBall_two`,
  `Papers.arxiv_2406_18396.isLempertDomain_lieBall_one`.
* `Papers.arxiv_2406_18396.lieBallTwoToBidiscCLE`, `Papers.arxiv_2406_18396.lieBallGraph`,
  `Papers.arxiv_2406_18396.eqOn_zero_of_lieBallGraph_subset_lieBall`,
  `Papers.arxiv_2406_18396.lieBallSlice`, `Papers.arxiv_2406_18396.lieBallHigherRetraction`,
  `Papers.arxiv_2406_18396.isBiholomorphicEquiv_lieBallHigherRetraction_image_ball`.

## Source correspondence

* `main.tex` (Section 2, lines 514–521, `\label{Remfzero}` lines
  523–525, `\label{bidisclie}` lines 537–540): Lie ball $L_n$, convexity, Lempert property, Shilov
  boundary $\partial_S L_n$, $\phi : L_2 \to \mathbb{D}^2$, and holomorphic graphs over $L_2$.
* `main.tex` (Section 1.1 line 374, Subsection 2.1
  `\label{counterex}` lines 596–605): slices $L_k \times \{0\}^{n-k}$ and ball retracts in $L_{2n}$.
-/

public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2406_18396

/-! ### 1. Lie Norm, Variational Formula, Convexity, Closure, and Automorphisms of $L_n$ -/

section LieNormAndGeometry

/-- Real-part vector $\mathrm{Re}(z) \in \mathbb{R}^n$ of $z \in \mathbb{C}^n$. -/
noncomputable def reVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ (z.ofLp j).re
lemma reVec_def {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    reVec z = WithLp.toLp 2 fun j ↦ (z.ofLp j).re := by rfl
@[simp, grind =] lemma ofLp_reVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (reVec z).ofLp j = (z.ofLp j).re := by rfl
/-- Imaginary-part vector $\mathrm{Im}(z) \in \mathbb{R}^n$ of $z \in \mathbb{C}^n$. -/
noncomputable def imVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ (z.ofLp j).im
lemma imVec_def {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    imVec z = WithLp.toLp 2 fun j ↦ (z.ofLp j).im := by rfl
@[simp, grind =] lemma ofLp_imVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (imVec z).ofLp j = (z.ofLp j).im := by rfl
@[simp] lemma reVec_add {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    reVec (z + w) = reVec z + reVec w := by ext j; simp
@[simp] lemma imVec_add {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    imVec (z + w) = imVec z + imVec w := by ext j; simp

/-- The Lie norm $N(z) = \sqrt{\|z\|^2 + \sqrt{\|z\|^4 - |z \bullet z|^2}}$ defining $L_n$. -/
noncomputable def lieNorm {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  Real.sqrt (‖z‖ ^ 2 + Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2))
lemma lieNorm_def {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    lieNorm z = Real.sqrt (‖z‖ ^ 2 + Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2)) := by rfl
private lemma norm_sq_eq_reVec_add_imVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 2 = ‖reVec z‖ ^ 2 + ‖imVec z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [ofLp_reVec, ofLp_imVec, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]; ring
private lemma re_complexQuadForm_eq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    (complexQuadForm z).re = ‖reVec z‖ ^ 2 - ‖imVec z‖ ^ 2 := by
  rw [complexQuadForm_def, Complex.re_sum, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ofLp_reVec, ofLp_imVec, Real.norm_eq_abs, sq_abs]; simp only [sq, Complex.mul_re]
private lemma im_complexQuadForm_eq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    (complexQuadForm z).im = 2 * ⟪reVec z, imVec z⟫_ℝ := by
  rw [complexQuadForm_def, Complex.im_sum, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [ofLp_reVec, ofLp_imVec, RCLike.inner_apply, conj_trivial, sq, Complex.mul_im]; ring
private lemma norm_pow_four_sub_complexQuadForm_sq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2 =
      4 * (‖reVec z‖ ^ 2 * ‖imVec z‖ ^ 2 - ⟪reVec z, imVec z⟫_ℝ ^ 2) := by
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, norm_sq_eq_reVec_add_imVec,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re_complexQuadForm_eq,
    im_complexQuadForm_eq]; ring

/-- For every $z \in \mathbb{C}^n$, $|z \bullet z| \le \|z\|^2$. -/
theorem norm_complexQuadForm_le_norm_sq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ‖complexQuadForm z‖ ≤ ‖z‖ ^ 2 := by
  rw [complexQuadForm_def, EuclideanSpace.norm_sq_eq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_pow (z.ofLp j) 2).le)
/-- For every $z \in \mathbb{C}^n$, $0 \le \|z\|^4 - |z \bullet z|^2$. -/
theorem sub_norm_complexQuadForm_sq_nonneg {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    0 ≤ ‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_complexQuadForm_le_norm_sq z) 2
  linarith [show (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 by ring]
/-- The Lie norm is nonnegative on `EuclideanSpace ℂ (Fin n)`. -/
theorem lieNorm_nonneg {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ lieNorm z := Real.sqrt_nonneg _
/-- The Lie norm of `0` vanishes. -/
@[simp] theorem lieNorm_zero {n : ℕ} : lieNorm (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  simp [lieNorm_def, complexQuadForm_def]
/-- The Euclidean norm is bounded above by the Lie norm: $\|z\| \le N(z)$. -/
theorem norm_le_lieNorm {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : ‖z‖ ≤ lieNorm z := by
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2)])
/-- `lieNorm z` vanishes if and only if `z = 0`. -/
@[simp] theorem lieNorm_eq_zero_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    lieNorm z = 0 ↔ z = 0 :=
  ⟨fun h ↦ norm_le_zero_iff.mp (h ▸ norm_le_lieNorm z), fun h ↦ h ▸ lieNorm_zero⟩
private lemma lieNorm_sq_eq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    lieNorm z ^ 2 = ‖z‖ ^ 2 + Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2) :=
  Real.sq_sqrt (by positivity)

/-- A vector $z \in \mathbb{C}^n$ belongs to the Lie ball $L_n$ if and only if `lieNorm z < 1`. -/
theorem mem_lieBall_iff_lieNorm {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ lieBall n ↔ lieNorm z < 1 := by
  rw [mem_lieBall_iff]; constructor
  · rintro ⟨hn, hq⟩
    have h1 : 0 < 1 - ‖z‖ ^ 2 := by linarith [(sq_lt_one_iff₀ (norm_nonneg z)).mpr hn]
    have hsqrt_lt : Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2) < 1 - ‖z‖ ^ 2 :=
      Real.sqrt_sq h1.le ▸ Real.sqrt_lt_sqrt (sub_norm_complexQuadForm_sq_nonneg z) (by linarith)
    exact (sq_lt_one_iff₀ (lieNorm_nonneg z)).mp (by rw [lieNorm_sq_eq]; linarith)
  · intro hlt
    have h1 : Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2) < 1 - ‖z‖ ^ 2 := by
      linarith [lieNorm_sq_eq z, (sq_lt_one_iff₀ (lieNorm_nonneg z)).mpr hlt]
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h1.le)).mpr h1
    rw [Real.sq_sqrt (sub_norm_complexQuadForm_sq_nonneg z)] at hsq
    exact ⟨(norm_le_lieNorm z).trans_lt hlt, by linarith⟩

private noncomputable def pairRot₁ {n : ℕ} (θ : ℝ) (a b : EuclideanSpace ℝ (Fin n)) :=
  Real.cos θ • a + Real.sin θ • b
private noncomputable def pairRot₂ {n : ℕ} (θ : ℝ) (a b : EuclideanSpace ℝ (Fin n)) :=
  -Real.sin θ • a + Real.cos θ • b
private lemma inner_pairRot_eq {n : ℕ} (θ : ℝ) (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪pairRot₁ θ a b, pairRot₂ θ a b⟫_ℝ = (‖b‖ ^ 2 - ‖a‖ ^ 2) * Real.sin θ * Real.cos θ +
      ⟪a, b⟫_ℝ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  simp only [pairRot₁, pairRot₂, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm b a]; ring
private lemma pairRot_invariants {n : ℕ} (θ : ℝ) (a b : EuclideanSpace ℝ (Fin n)) :
    ‖pairRot₁ θ a b‖ ^ 2 + ‖pairRot₂ θ a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 ∧
      ‖pairRot₁ θ a b‖ ^ 2 * ‖pairRot₂ θ a b‖ ^ 2 - ⟪pairRot₁ θ a b, pairRot₂ θ a b⟫_ℝ ^ 2 =
        ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  have h1 : ‖pairRot₁ θ a b‖ ^ 2 = Real.cos θ ^ 2 * ‖a‖ ^ 2 +
      2 * Real.cos θ * Real.sin θ * ⟪a, b⟫_ℝ + Real.sin θ ^ 2 * ‖b‖ ^ 2 := by
    rw [pairRot₁, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]; ring
  have h2 : ‖pairRot₂ θ a b‖ ^ 2 = Real.sin θ ^ 2 * ‖a‖ ^ 2 -
      2 * Real.cos θ * Real.sin θ * ⟪a, b⟫_ℝ + Real.cos θ ^ 2 * ‖b‖ ^ 2 := by
    rw [pairRot₂, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, conj_trivial]; ring
  rw [h1, h2, inner_pairRot_eq]
  exact ⟨by linear_combination (‖a‖ ^ 2 + ‖b‖ ^ 2) * Real.cos_sq_add_sin_sq θ,
    by linear_combination (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2) *
      (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) * Real.cos_sq_add_sin_sq θ⟩
private lemma inner_pairRot_sum {n : ℕ} (θ : ℝ) (x y u v : EuclideanSpace ℝ (Fin n)) :
    ⟪pairRot₁ θ x y, pairRot₁ θ u v⟫_ℝ + ⟪pairRot₂ θ x y, pairRot₂ θ u v⟫_ℝ =
      ⟪x, u⟫_ℝ + ⟪y, v⟫_ℝ := by
  simp only [pairRot₁, pairRot₂, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial]
  linear_combination (⟪x, u⟫_ℝ + ⟪y, v⟫_ℝ) * Real.cos_sq_add_sin_sq θ
private lemma subortho_pairRot {n : ℕ} (θ : ℝ) {u v : EuclideanSpace ℝ (Fin n)}
    (h : ∀ c s : ℝ, ‖c • u + s • v‖ ^ 2 ≤ c ^ 2 + s ^ 2) (c s : ℝ) :
    ‖c • pairRot₁ θ u v + s • pairRot₂ θ u v‖ ^ 2 ≤ c ^ 2 + s ^ 2 := by
  rw [show c • pairRot₁ θ u v + s • pairRot₂ θ u v =
    (c * Real.cos θ - s * Real.sin θ) • u + (c * Real.sin θ + s * Real.cos θ) • v by
      simp only [pairRot₁, pairRot₂, smul_add, smul_smul]; module]
  exact (h _ _).trans_eq (by linear_combination (c ^ 2 + s ^ 2) * Real.cos_sq_add_sin_sq θ)
private lemma lieNorm_attained {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    (∀ u v : EuclideanSpace ℝ (Fin n), (∀ c s : ℝ, ‖c • u + s • v‖ ^ 2 ≤ c ^ 2 + s ^ 2) →
      ⟪reVec z, u⟫_ℝ + ⟪imVec z, v⟫_ℝ ≤ lieNorm z) ∧
    ∃ u v : EuclideanSpace ℝ (Fin n), (∀ c s : ℝ, ‖c • u + s • v‖ ^ 2 ≤ c ^ 2 + s ^ 2) ∧
      lieNorm z = ⟪reVec z, u⟫_ℝ + ⟪imVec z, v⟫_ℝ := by
  set x := reVec z; set y := imVec z
  let g : ℝ → ℝ := fun θ ↦ ⟪pairRot₁ θ x y, pairRot₂ θ x y⟫_ℝ
  have hg_eq : g = fun θ ↦ (‖y‖ ^ 2 - ‖x‖ ^ 2) * Real.sin θ * Real.cos θ +
      ⟪x, y⟫_ℝ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := funext fun θ ↦ inner_pairRot_eq θ x y
  have hmem : (0 : ℝ) ∈ uIcc (g 0) (g (Real.pi / 2)) := by
    rw [show g 0 = ⟪x, y⟫_ℝ by rw [hg_eq]; simp, show g (Real.pi / 2) = -⟪x, y⟫_ℝ by
      rw [hg_eq]; simp, mem_uIcc]
    rcases le_total 0 ⟪x, y⟫_ℝ with h | h; exacts [Or.inr ⟨by linarith, h⟩, Or.inl ⟨h, by linarith⟩]
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc
    (by rw [hg_eq]; fun_prop : Continuous g).continuousOn hmem
  set x' := pairRot₁ θ x y; set y' := pairRot₂ θ x y; have hθ' : ⟪x', y'⟫_ℝ = 0 := hθ
  have hl_eq : lieNorm z = ‖x'‖ + ‖y'‖ := by
    obtain ⟨hsum, hdet⟩ := pairRot_invariants θ x y
    have hsq : lieNorm z ^ 2 = (‖x'‖ + ‖y'‖) ^ 2 := by
      rw [lieNorm_sq_eq, norm_sq_eq_reVec_add_imVec, norm_pow_four_sub_complexQuadForm_sq,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← hsum, ← hdet]
      change ‖x'‖ ^ 2 + ‖y'‖ ^ 2 + 2 * Real.sqrt (‖x'‖ ^ 2 * ‖y'‖ ^ 2 - ⟪x', y'⟫_ℝ ^ 2) = _
      rw [hθ', zero_pow two_ne_zero, sub_zero,
        show ‖x'‖ ^ 2 * ‖y'‖ ^ 2 = (‖x'‖ * ‖y'‖) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg (norm_nonneg x') (norm_nonneg y'))]; ring
    nlinarith [lieNorm_nonneg z, norm_nonneg x', norm_nonneg y']
  refine ⟨fun u v huv ↦ ?_, ?_⟩
  · have h1 := subortho_pairRot θ huv 1 0; have h2 := subortho_pairRot θ huv 0 1
    simp only [one_smul, zero_smul, add_zero, zero_add] at h1 h2
    have hu' : ‖pairRot₁ θ u v‖ ≤ 1 := by nlinarith [norm_nonneg (pairRot₁ θ u v)]
    have hv' : ‖pairRot₂ θ u v‖ ≤ 1 := by nlinarith [norm_nonneg (pairRot₂ θ u v)]
    rw [← inner_pairRot_sum θ x y u v, hl_eq]
    nlinarith [real_inner_le_norm x' (pairRot₁ θ u v), real_inner_le_norm y' (pairRot₂ θ u v),
      norm_nonneg x', norm_nonneg y']
  · let unitDir (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
      if ‖w‖ = 0 then 0 else (‖w‖⁻¹ : ℝ) • w
    have hdir (w : EuclideanSpace ℝ (Fin n)) : ‖unitDir w‖ ^ 2 ≤ 1 ∧ ⟪w, unitDir w⟫_ℝ = ‖w‖ := by
      dsimp only [unitDir]; split_ifs with hw; · simp [hw]
      exact ⟨by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw, one_pow],
        by rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hw]⟩
    let u' := unitDir x'; let v' := unitDir y'
    have huv'_orth : ⟪u', v'⟫_ℝ = 0 := by
      dsimp only [u', v', unitDir]; split_ifs <;> simp [inner_smul_left, inner_smul_right, hθ']
    have huv'_sub : ∀ c s : ℝ, ‖c • u' + s • v'‖ ^ 2 ≤ c ^ 2 + s ^ 2 := fun c s ↦ by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, huv'_orth]
      simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial, mul_zero, add_zero]
      nlinarith [(hdir x').1, (hdir y').1, sq_nonneg c, sq_nonneg s]
    refine ⟨pairRot₁ (-θ) u' v', pairRot₂ (-θ) u' v', subortho_pairRot (-θ) huv'_sub, ?_⟩
    have hrot_x : pairRot₁ (-θ) x' y' = x := by
      ext j; simp only [x', y', pairRot₁, pairRot₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.cos_neg, Real.sin_neg]; linear_combination (x.ofLp j) * Real.cos_sq_add_sin_sq θ
    have hrot_y : pairRot₂ (-θ) x' y' = y := by
      ext j; simp only [x', y', pairRot₁, pairRot₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.cos_neg, Real.sin_neg]; linear_combination (y.ofLp j) * Real.cos_sq_add_sin_sq θ
    have hsum := inner_pairRot_sum (-θ) x' y' u' v'
    rw [hrot_x, hrot_y] at hsum; rw [hl_eq, ← (hdir x').2, ← (hdir y').2, hsum]

/-- **Variational formula for the Lie norm**: $N(z)$ equals the supremum of
$\langle \mathrm{Re}(z), u \rangle_{\mathbb{R}} + \langle \mathrm{Im}(z), v \rangle_{\mathbb{R}}$
over pairs $u, v \in \mathbb{R}^n$ with $\|c u + s v\|^2 \le c^2 + s^2$ ($c, s \in \mathbb{R}$). -/
theorem lieNorm_eq_sSup {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    lieNorm z = sSup {r : ℝ | ∃ u v : EuclideanSpace ℝ (Fin n),
      (∀ c s : ℝ, ‖c • u + s • v‖ ^ 2 ≤ c ^ 2 + s ^ 2) ∧ r = ⟪reVec z, u⟫_ℝ + ⟪imVec z, v⟫_ℝ} := by
  obtain ⟨hupp, u₀, v₀, huv₀, heq₀⟩ := lieNorm_attained z
  refine le_antisymm
    (le_csSup ⟨lieNorm z, by rintro _ ⟨u, v, huv, rfl⟩; exact hupp u v huv⟩ ⟨u₀, v₀, huv₀, heq₀⟩)
    (csSup_le ⟨lieNorm z, u₀, v₀, huv₀, heq₀⟩ ?_)
  rintro _ ⟨u, v, huv, rfl⟩; exact hupp u v huv
/-- Complex homogeneity of the Lie norm: `lieNorm (c • z) = ‖c‖ * lieNorm z`. -/
@[simp] theorem lieNorm_smul {n : ℕ} (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    lieNorm (c • z) = ‖c‖ * lieNorm z := by
  have hqf : complexQuadForm (c • z) = c ^ 2 * complexQuadForm z := by
    rw [complexQuadForm_def, complexQuadForm_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [lieNorm_def, lieNorm_def, norm_smul, hqf, norm_mul, norm_pow,
    show (‖c‖ * ‖z‖) ^ 4 - (‖c‖ ^ 2 * ‖complexQuadForm z‖) ^ 2 =
      (‖c‖ ^ 2) ^ 2 * (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg (‖c‖ ^ 2)), Real.sqrt_sq (sq_nonneg ‖c‖),
    show (‖c‖ * ‖z‖) ^ 2 + ‖c‖ ^ 2 * Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2) =
      ‖c‖ ^ 2 * (‖z‖ ^ 2 + Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2)) by ring,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]
/-- Subadditivity (triangle inequality) of `lieNorm`: `lieNorm (z + w) ≤ lieNorm z + lieNorm w`. -/
theorem lieNorm_add_le {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    lieNorm (z + w) ≤ lieNorm z + lieNorm w := by
  obtain ⟨hupp_z, -⟩ := lieNorm_attained z; obtain ⟨hupp_w, -⟩ := lieNorm_attained w
  obtain ⟨-, u, v, huv, heq⟩ := lieNorm_attained (z + w)
  rw [heq, reVec_add, imVec_add, inner_add_left, inner_add_left]
  linarith [hupp_z u v huv, hupp_w u v huv]
/-- The Lie norm is continuous on `EuclideanSpace ℂ (Fin n)`. -/
theorem continuous_lieNorm {n : ℕ} : Continuous (lieNorm (n := n)) :=
  show Continuous fun z ↦ lieNorm z by simp_rw [lieNorm_def, complexQuadForm_def]; fun_prop
/-- The origin belongs to the Lie ball $L_n$ for every $n \in \mathbb{N}$. -/
theorem zero_mem_lieBall (n : ℕ) : (0 : EuclideanSpace ℂ (Fin n)) ∈ lieBall n := by
  rw [mem_lieBall_iff_lieNorm, lieNorm_zero]; exact zero_lt_one
/-- The Lie ball $L_n$ is contained in the open Euclidean unit ball $\mathbb{B}_n$. -/
theorem lieBall_subset_ball (n : ℕ) :
    lieBall n ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := fun _ hz ↦ mem_ball_zero_iff.mpr hz.1
/-- The Lie ball $L_n$ is bounded. -/
theorem isBounded_lieBall (n : ℕ) : Bornology.IsBounded (lieBall n) :=
  (isBounded_ball (x := (0 : EuclideanSpace ℂ (Fin n))) (r := 1)).subset (lieBall_subset_ball n)
/-- The Lie ball $L_n$ is an open subset of `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_lieBall (n : ℕ) : IsOpen (lieBall n) := by
  rw [show lieBall n = lieNorm ⁻¹' Iio (1 : ℝ) by ext; exact mem_lieBall_iff_lieNorm]
  exact isOpen_Iio.preimage continuous_lieNorm
/-- The Lie ball $L_n$ is balanced over $\mathbb{C}$. -/
theorem balanced_lieBall (n : ℕ) : Balanced ℂ (lieBall n) := by
  rintro c hc _ ⟨z, hz, rfl⟩; rw [mem_lieBall_iff_lieNorm] at hz ⊢; rw [lieNorm_smul]
  exact (mul_le_mul_of_nonneg_right hc (lieNorm_nonneg z)).trans_lt (by linarith)
/-- The Lie ball $L_n$ is convex over $\mathbb{R}$ for every $n \in \mathbb{N}$. -/
theorem convex_lieBall (n : ℕ) : Convex ℝ (lieBall n) := by
  intro z hz w hw a b ha hb hab; rw [mem_lieBall_iff_lieNorm] at hz hw ⊢
  have hsmul (r : ℝ) (hnn : 0 ≤ r) (v : EuclideanSpace ℂ (Fin n)) :
      lieNorm (r • v) = r * lieNorm v := by
    rw [← Complex.coe_smul, lieNorm_smul, Complex.norm_real, Real.norm_of_nonneg hnn]
  refine (lieNorm_add_le (a • z) (b • w)).trans_lt ?_; rw [hsmul a ha, hsmul b hb]
  rcases ha.eq_or_lt with rfl | ha_pos; · rw [zero_add] at hab; subst hab; linarith
  · nlinarith
/-- The Lie ball $L_n$ is connected for every $n \in \mathbb{N}$. -/
theorem isConnected_lieBall (n : ℕ) : IsConnected (lieBall n) :=
  ⟨⟨0, zero_mem_lieBall n⟩, (convex_lieBall n).isPreconnected⟩
/-- The Lie ball $L_n$ is a taut domain (`IsTautSet (lieBall n)`) for every $n \in \mathbb{N}$. -/
theorem isTautSet_lieBall (n : ℕ) : IsTautSet (lieBall n) :=
  isTautSet_of_isBounded_convex (isOpen_lieBall n) (convex_lieBall n) (isBounded_lieBall n)
/-- The topological closure of $L_n$ is $\{z \in \mathbb{C}^n : N(z) \le 1\}$. -/
theorem closure_lieBall (n : ℕ) :
    closure (lieBall n) = {z : EuclideanSpace ℂ (Fin n) | lieNorm z ≤ 1} := by
  refine Subset.antisymm (closure_minimal (fun z hz ↦ (mem_lieBall_iff_lieNorm.mp hz).le)
    (isClosed_le continuous_lieNorm continuous_const)) fun z hz ↦ Metric.mem_closure_iff.mpr ?_
  intro ε hε; set δ : ℝ := min (1 / 2) (ε / (2 * (‖z‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ * (‖z‖ + 1) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  refine ⟨((1 - δ : ℝ) : ℂ) • z, ?_, ?_⟩
  · have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    rw [mem_lieBall_iff_lieNorm, lieNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_right (by linarith) hz).trans_lt (by linarith)
  · rw [dist_eq_norm, show z - ((1 - δ : ℝ) : ℂ) • z = (δ : ℂ) • z by module, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; nlinarith [norm_nonneg z]
/-- Polynomial-inequality characterization of `closure (lieBall n)`. -/
theorem mem_closure_lieBall_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ closure (lieBall n) ↔ ‖z‖ ≤ 1 ∧ 2 * ‖z‖ ^ 2 - ‖complexQuadForm z‖ ^ 2 ≤ 1 := by
  rw [closure_lieBall, Set.mem_ofPred_eq]; constructor
  · intro hle
    have h1 : Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 := by
      linarith [lieNorm_sq_eq z, show lieNorm z ^ 2 ≤ 1 by nlinarith [lieNorm_nonneg z]]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (sub_norm_complexQuadForm_sq_nonneg z)] at hsq
    exact ⟨(norm_le_lieNorm z).trans hle, by linarith⟩
  · rintro ⟨hn, hq⟩; have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hsqrt_le : Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 :=
      Real.sqrt_sq h1 ▸ Real.sqrt_le_sqrt (by linarith)
    nlinarith [lieNorm_nonneg z, lieNorm_sq_eq z]

section OrthoAuto
variable {n : ℕ} (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

private noncomputable def complexifyOrthoFun (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ ((O (reVec z)).ofLp j : ℂ) + Complex.I * ((O (imVec z)).ofLp j : ℂ)
private lemma reVec_imVec_complexifyOrthoFun (z : EuclideanSpace ℂ (Fin n)) :
    reVec (complexifyOrthoFun O z) = O (reVec z) ∧
      imVec (complexifyOrthoFun O z) = O (imVec z) :=
  ⟨by ext j; simp [complexifyOrthoFun], by ext j; simp [complexifyOrthoFun]⟩
private noncomputable def complexifyOrtho :
    EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := complexifyOrthoFun O
      invFun := complexifyOrthoFun O.symm
      map_add' := fun z w ↦ by
        ext j; dsimp only [complexifyOrthoFun]
        simp only [reVec_add, imVec_add, map_add, PiLp.add_apply, Complex.ofReal_add]; ring
      map_smul' := fun c z ↦ by
        have hr : reVec (c • z) = c.re • reVec z - c.im • imVec z := by ext j; simp [Complex.mul_re]
        have hi : imVec (c • z) = c.im • reVec z + c.re • imVec z := by
          ext j; simp [Complex.mul_im]; ring
        dsimp only [complexifyOrthoFun]
        rw [RingHom.id_apply, hr, hi, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        ext j; exact Complex.ext (by simp [Complex.mul_re]) (by simp [Complex.mul_im]; ring)
      left_inv := fun z ↦ by
        obtain ⟨hr, hi⟩ := reVec_imVec_complexifyOrthoFun O z; nth_rw 1 [complexifyOrthoFun]
        rw [hr, hi, O.symm_apply_apply, O.symm_apply_apply]; ext j; apply Complex.ext <;> simp
      right_inv := fun z ↦ by
        obtain ⟨hr, hi⟩ := reVec_imVec_complexifyOrthoFun O.symm z; nth_rw 1 [complexifyOrthoFun]
        rw [hr, hi, O.apply_symm_apply, O.apply_symm_apply]; ext j; apply Complex.ext <;> simp }

variable (ω : ℂ) (hω : ‖ω‖ = 1)

/-- Complexification of a real orthogonal transformation `O` combined with multiplication by a
unit-modulus phase `ω : ℂ` (`‖ω‖ = 1`), preserving `lieBall n`. -/
noncomputable def lieBallLinearIso : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ ω • complexifyOrtho O z
      invFun := fun z ↦ conj ω • (complexifyOrtho O).symm z
      map_add' := fun _ _ ↦ by rw [map_add, smul_add]
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, map_smul, smul_comm]
      left_inv := fun z ↦ by dsimp only; rw [map_smul, smul_smul, Complex.conj_mul', hω]; simp
      right_inv := fun z ↦ by dsimp only; rw [map_smul, smul_smul, Complex.mul_conj', hω]; simp }
@[simp] lemma lieBallLinearIso_apply_ofLp (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (lieBallLinearIso O ω hω z).ofLp j =
      ω * (((O (reVec z)).ofLp j : ℂ) + Complex.I * ((O (imVec z)).ofLp j : ℂ)) := by rfl
/-- `lieBallLinearIso O ω hω` preserves the Euclidean norm on `EuclideanSpace ℂ (Fin n)`. -/
@[simp] theorem norm_lieBallLinearIso (z : EuclideanSpace ℂ (Fin n)) :
    ‖lieBallLinearIso O ω hω z‖ = ‖z‖ := by
  change ‖ω • complexifyOrthoFun O z‖ = ‖z‖; rw [norm_smul, hω, one_mul]
  obtain ⟨hr, hi⟩ := reVec_imVec_complexifyOrthoFun O z
  have hsq : ‖complexifyOrthoFun O z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_eq_reVec_add_imVec, norm_sq_eq_reVec_add_imVec z, hr, hi, O.norm_map, O.norm_map]
  nlinarith [norm_nonneg (complexifyOrthoFun O z), norm_nonneg z]
/-- `lieBallLinearIso O ω hω` multiplies `complexQuadForm z` by `ω ^ 2`. -/
@[simp] theorem complexQuadForm_lieBallLinearIso (z : EuclideanSpace ℂ (Fin n)) :
    complexQuadForm (lieBallLinearIso O ω hω z) = ω ^ 2 * complexQuadForm z := by
  change complexQuadForm (ω • complexifyOrthoFun O z) = ω ^ 2 * complexQuadForm z
  have hsmul : complexQuadForm (ω • complexifyOrthoFun O z) =
      ω ^ 2 * complexQuadForm (complexifyOrthoFun O z) := by
    rw [complexQuadForm_def, complexQuadForm_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨hr, hi⟩ := reVec_imVec_complexifyOrthoFun O z; rw [hsmul]; congr 1
  exact Complex.ext (by rw [re_complexQuadForm_eq, re_complexQuadForm_eq, hr, hi, O.norm_map,
    O.norm_map]) (by rw [im_complexQuadForm_eq, im_complexQuadForm_eq, hr, hi, O.inner_map_map])
/-- `lieBallLinearIso O ω hω` preserves `lieNorm` identically. -/
@[simp] theorem lieNorm_lieBallLinearIso (z : EuclideanSpace ℂ (Fin n)) :
    lieNorm (lieBallLinearIso O ω hω z) = lieNorm z := by
  rw [lieNorm_def, lieNorm_def, norm_lieBallLinearIso, complexQuadForm_lieBallLinearIso,
    norm_mul, norm_pow, hω, one_pow, one_mul]
/-- `lieBallLinearIso O ω hω` maps `lieBall n` bijectively onto `lieBall n`. -/
@[simp] theorem image_lieBallLinearIso : lieBallLinearIso O ω hω '' lieBall n = lieBall n := by
  ext z; refine ⟨?_, fun hz ↦ ⟨(lieBallLinearIso O ω hω).symm z, ?_,
    (lieBallLinearIso O ω hω).apply_symm_apply z⟩⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [mem_lieBall_iff_lieNorm, lieNorm_lieBallLinearIso, ← mem_lieBall_iff_lieNorm]
  · rw [mem_lieBall_iff_lieNorm] at hz ⊢
    rwa [← lieNorm_lieBallLinearIso O ω hω, (lieBallLinearIso O ω hω).apply_symm_apply]
/-- `lieBallLinearIso O ω hω` restricts to a biholomorphic automorphism of `lieBall n`. -/
theorem isBiholomorphicOn_lieBallLinearIso :
    Complex.IsBiholomorphicOn (lieBallLinearIso O ω hω) (lieBall n) (lieBall n) := by
  have h := (lieBallLinearIso O ω hω).isBiholomorphicOn (lieBall n)
  rwa [image_lieBallLinearIso O ω hω] at h

end OrthoAuto
end LieNormAndGeometry

/-! ### 2. Automorphisms and Lempert Domain Property of $R_{III}(2)$, $L_3$, and Polydiscs -/

section SymmMatrixAndLempert

private lemma transpose_toMatrixTwo_symmMatrixEmbed (a : Fin 3 → ℂ) :
    (Complex.toMatrixTwo (symmMatrixEmbed a)).transpose =
      Complex.toMatrixTwo (symmMatrixEmbed a) := by
  rw [symmMatrixEmbed_def, Complex.toMatrixTwo_toMatrixTwo_symm]
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma defect_left_sqrt_sq {a : Fin 3 → ℂ} (ha : a ∈ symmMatrixTwoBall) :
    let A := Complex.toMatrixTwo (symmMatrixEmbed a)
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := 1 - A * Aᴴ
    Complex.posHermSqrt2 P₁ * Complex.posHermSqrt2 P₁ = P₁ ∧
      IsUnit (Complex.posHermSqrt2 P₁).det := by
  intro A P₁
  obtain ⟨hn2, hdet_pos⟩ := Complex.mem_matrixTwoBall_iff.mp (mem_symmMatrixTwoBall_iff.mp ha)
  have htrA : (A * Aᴴ).trace = ((‖symmMatrixEmbed a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, ← Complex.inner_eq_trace_conjTranspose_mul_toMatrixTwo,
      inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have htrC : P₁.trace = ((2 - ‖symmMatrixEmbed a‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [P₁]; rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htrA]; push_cast; ring
  have hdetC : P₁.det = ((1 - ‖symmMatrixEmbed a‖ ^ 2 + ‖A.det‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [P₁]; rw [Matrix.det_one_sub_fin_two, htrA, Matrix.det_mul, Matrix.det_conjTranspose,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have htr_pos : 0 < P₁.trace.re := by rw [htrC, Complex.ofReal_re]; linarith
  have hdet_re_pos : 0 < P₁.det.re := by rw [hdetC, Complex.ofReal_re]; exact hdet_pos
  set sd := Real.sqrt P₁.det.re; have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hdet_re_pos
  set st := Real.sqrt (P₁.trace.re + 2 * sd)
  have hst_pos : 0 < st := Real.sqrt_pos.mpr (by linarith)
  have hst_sq : ((st ^ 2 : ℝ) : ℂ) = P₁.trace + 2 * (sd : ℂ) := by
    rw [Real.sq_sqrt (by linarith), Complex.ofReal_add, show (P₁.trace.re : ℂ) = P₁.trace by
      rw [htrC, Complex.ofReal_re], Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hsd_sq : (sd : ℂ) ^ 2 = P₁.det := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hdet_re_pos.le, show (P₁.det.re : ℂ) = P₁.det by
      rw [hdetC, Complex.ofReal_re]]
  have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two P₁; rw [sq] at hch
  have hinner : (P₁ + (sd : ℂ) • 1) * (P₁ + (sd : ℂ) • 1) = ((st ^ 2 : ℝ) : ℂ) • P₁ := by
    rw [show (P₁ + (sd : ℂ) • 1) * (P₁ + (sd : ℂ) • 1) =
      P₁ * P₁ + ((2 * (sd : ℂ)) • P₁ + ((sd : ℂ) ^ 2) • 1) by
        ext i j; simp [Matrix.add_mul, Matrix.mul_add]; ring, hch, hsd_sq, hst_sq]
    ext i j; simp; ring
  have hsq : Complex.posHermSqrt2 P₁ * Complex.posHermSqrt2 P₁ = P₁ := by
    rw [Complex.posHermSqrt2_def, ← Complex.coe_smul, smul_mul_smul_comm, hinner, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, sq, mul_mul_mul_comm,
      inv_mul_cancel₀ hst_pos.ne', one_mul, Complex.ofReal_one, one_smul]
  refine ⟨hsq, Ne.isUnit fun h0 ↦ lt_irrefl (0 : ℝ) ?_⟩
  have hd : P₁.det = 0 := by rw [← hsq, Matrix.det_mul, h0, zero_mul]
  rwa [hd, Complex.zero_re] at hdet_re_pos

/-- For every `a, z ∈ symmMatrixTwoBall`, `Complex.matrixTwoMobius` preserves matrix symmetry. -/
theorem transpose_toMatrixTwo_matrixTwoMobius_symmMatrixEmbed {a z : Fin 3 → ℂ}
    (ha : a ∈ symmMatrixTwoBall) (hz : z ∈ symmMatrixTwoBall) :
    (Complex.toMatrixTwo
      (Complex.matrixTwoMobius (symmMatrixEmbed a) (symmMatrixEmbed z))).transpose =
      Complex.toMatrixTwo (Complex.matrixTwoMobius (symmMatrixEmbed a) (symmMatrixEmbed z)) := by
  set A := Complex.toMatrixTwo (symmMatrixEmbed a); set Z := Complex.toMatrixTwo (symmMatrixEmbed z)
  have hAT : A.transpose = A := transpose_toMatrixTwo_symmMatrixEmbed a
  have hZT : Z.transpose = Z := transpose_toMatrixTwo_symmMatrixEmbed z
  have hAHT : Aᴴ.transpose = Aᴴ := Matrix.ext fun i j ↦ by
    simp [Matrix.conjTranspose_apply, show A i j = A j i from congrFun (congrFun hAT j) i]
  set P₁ : Matrix (Fin 2) (Fin 2) ℂ := 1 - A * Aᴴ; set P₂ : Matrix (Fin 2) (Fin 2) ℂ := 1 - Aᴴ * A
  have hP1T : P₁.transpose = P₂ := by simp [P₁, P₂, Matrix.transpose_mul, hAHT, hAT]
  set DL := Complex.posHermSqrt2 P₁; set DR := Complex.posHermSqrt2 P₂
  have hDLT : DL.transpose = DR := by
    dsimp only [DL, DR]; rw [Complex.posHermSqrt2_def, Complex.posHermSqrt2_def,
      show P₂.trace = P₁.trace by rw [← hP1T, Matrix.trace_transpose],
      show P₂.det = P₁.det by rw [← hP1T, Matrix.det_transpose], Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hP1T]
  have hDRT : DR.transpose = DL := by rw [← hDLT, Matrix.transpose_transpose]
  obtain ⟨hDL_sq, hDL_u⟩ := defect_left_sqrt_sq ha
  change DL * DL = P₁ at hDL_sq; change IsUnit DL.det at hDL_u
  have hDR_sq : DR * DR = P₂ := by rw [← hDLT, ← Matrix.transpose_mul, hDL_sq, hP1T]
  have hDR_u : IsUnit DR.det := by rw [← hDLT, Matrix.det_transpose]; exact hDL_u
  have hDLinvT : DL⁻¹.transpose = DR⁻¹ := (Matrix.inv_eq_right_inv (by
    rw [← hDLT, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hDL_u, Matrix.transpose_one])).symm
  set M₁ : Matrix (Fin 2) (Fin 2) ℂ := 1 - Aᴴ * Z; set M₂ : Matrix (Fin 2) (Fin 2) ℂ := 1 - Z * Aᴴ
  have hM1T : M₁.transpose = M₂ := by simp [M₁, M₂, Matrix.transpose_mul, hZT, hAHT]
  have hM1_u : IsUnit M₁.det :=
    (Complex.slitPlane_ne_zero (Complex.det_one_sub_conjTranspose_mul_mem_slitPlane
      (mem_symmMatrixTwoBall_iff.mp ha) (mem_symmMatrixTwoBall_iff.mp hz))).isUnit
  have hM2_u : IsUnit M₂.det := by rw [← hM1T, Matrix.det_transpose]; exact hM1_u
  have hM1invT : M₁⁻¹.transpose = M₂⁻¹ := (Matrix.inv_eq_right_inv (by
    rw [← hM1T, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hM1_u, Matrix.transpose_one])).symm
  have hMA : M₁ * Aᴴ = Aᴴ * M₂ := by
    dsimp only [M₁, M₂]; rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.mul_assoc]
  have hMinvA : M₁⁻¹ * Aᴴ = Aᴴ * M₂⁻¹ := by
    calc M₁⁻¹ * Aᴴ = (M₁⁻¹ * Aᴴ) * (M₂ * M₂⁻¹) := by rw [Matrix.mul_nonsing_inv _ hM2_u, mul_one]
      _ = M₁⁻¹ * (M₁ * Aᴴ) * M₂⁻¹ := by
          rw [← Matrix.mul_assoc (M₁⁻¹ * Aᴴ), Matrix.mul_assoc M₁⁻¹, ← hMA]
      _ = Aᴴ * M₂⁻¹ := by rw [← Matrix.mul_assoc M₁⁻¹, Matrix.nonsing_inv_mul _ hM1_u, one_mul]
  have hmid : (A - Z) * M₁⁻¹ * P₂ = P₁ * M₂⁻¹ * (A - Z) := by
    have hL : (A - Z) * M₁⁻¹ * P₂ = (A - Z) - (A - Z) * (M₁⁻¹ * Aᴴ) * (A - Z) := by
      rw [show P₂ = M₁ - Aᴴ * (A - Z) by dsimp [P₂, M₁]; rw [mul_sub]; abel, mul_sub,
        Matrix.mul_assoc (A - Z) M₁⁻¹ M₁, Matrix.nonsing_inv_mul _ hM1_u, mul_one]
      simp only [Matrix.mul_assoc]
    have hR : P₁ * M₂⁻¹ * (A - Z) = (A - Z) - (A - Z) * (Aᴴ * M₂⁻¹) * (A - Z) := by
      rw [show P₁ = M₂ - (A - Z) * Aᴴ by dsimp [P₁, M₂]; rw [sub_mul]; abel, sub_mul,
        Matrix.mul_nonsing_inv _ hM2_u, sub_mul, one_mul]; simp only [Matrix.mul_assoc]
    rw [hL, hR, hMinvA]
  rw [Complex.matrixTwoMobius_def, Complex.toMatrixTwo_toMatrixTwo_symm]
  change (DL⁻¹ * (A - Z) * M₁⁻¹ * DR).transpose = DL⁻¹ * (A - Z) * M₁⁻¹ * DR
  rw [show (DL⁻¹ * (A - Z) * M₁⁻¹ * DR).transpose = DL * M₂⁻¹ * (A - Z) * DR⁻¹ by
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, hDRT, hM1invT, hAT, hZT, hDLinvT,
      ← Matrix.mul_assoc]]
  calc DL * M₂⁻¹ * (A - Z) * DR⁻¹
      = (DL⁻¹ * DL) * DL * M₂⁻¹ * (A - Z) * DR⁻¹ := by rw [Matrix.nonsing_inv_mul _ hDL_u, one_mul]
    _ = DL⁻¹ * (P₁ * M₂⁻¹ * (A - Z)) * DR⁻¹ := by rw [← hDL_sq]; simp only [Matrix.mul_assoc]
    _ = DL⁻¹ * ((A - Z) * M₁⁻¹ * P₂) * DR⁻¹ := by rw [← hmid]
    _ = DL⁻¹ * (A - Z) * M₁⁻¹ * (DR * (DR * DR⁻¹)) := by rw [← hDR_sq]; simp only [Matrix.mul_assoc]
    _ = DL⁻¹ * (A - Z) * M₁⁻¹ * DR := by rw [Matrix.mul_nonsing_inv _ hDR_u, mul_one]

/-- Involutive Potapov–Hua Möbius automorphism on `symmMatrixTwoBall` ($R_{III}(2)$). -/
noncomputable def symmMatrixMobius (a z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let W := Complex.toMatrixTwo (Complex.matrixTwoMobius (symmMatrixEmbed a) (symmMatrixEmbed z))
  ![W 0 0, W 0 1, W 1 1]
lemma symmMatrixMobius_def (a z : Fin 3 → ℂ) : symmMatrixMobius a z =
    let W := Complex.toMatrixTwo (Complex.matrixTwoMobius (symmMatrixEmbed a) (symmMatrixEmbed z))
    ![W 0 0, W 0 1, W 1 1] := by rfl
/-- `symmMatrixEmbed` intertwines `symmMatrixMobius` with `Complex.matrixTwoMobius`. -/
theorem symmMatrixEmbed_symmMatrixMobius {a z : Fin 3 → ℂ}
    (ha : a ∈ symmMatrixTwoBall) (hz : z ∈ symmMatrixTwoBall) :
    symmMatrixEmbed (symmMatrixMobius a z) =
      Complex.matrixTwoMobius (symmMatrixEmbed a) (symmMatrixEmbed z) := by
  have h10 := congrFun (congrFun (transpose_toMatrixTwo_matrixTwoMobius_symmMatrixEmbed ha hz) 0) 1
  simp only [Matrix.transpose_apply] at h10
  apply Complex.toMatrixTwo.injective
  rw [symmMatrixEmbed_def, symmMatrixMobius_def, Complex.toMatrixTwo_toMatrixTwo_symm]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h10]
/-- `symmMatrixMobius a` sends `a` to `0`. -/
@[simp] theorem symmMatrixMobius_self (a : Fin 3 → ℂ) : symmMatrixMobius a a = 0 := by
  rw [symmMatrixMobius_def, Complex.matrixTwoMobius_self, map_zero]; ext i; fin_cases i <;> rfl
/-- For `a ∈ symmMatrixTwoBall`, `symmMatrixMobius a 0 = a`. -/
@[simp] theorem symmMatrixMobius_zero_right {a : Fin 3 → ℂ} (ha : a ∈ symmMatrixTwoBall) :
    symmMatrixMobius a 0 = a := by
  apply symmMatrixEmbed_injective
  rw [symmMatrixEmbed_symmMatrixMobius ha zero_mem_symmMatrixTwoBall,
    show symmMatrixEmbed 0 = 0 from map_zero symmMatrixEmbedCLM,
    Complex.matrixTwoMobius_zero_right (mem_symmMatrixTwoBall_iff.mp ha)]
/-- For `a ∈ symmMatrixTwoBall`, `symmMatrixMobius a` maps `symmMatrixTwoBall` into itself. -/
theorem mapsTo_symmMatrixMobius {a : Fin 3 → ℂ} (ha : a ∈ symmMatrixTwoBall) :
    MapsTo (symmMatrixMobius a) symmMatrixTwoBall symmMatrixTwoBall := fun z hz ↦ by
  rw [mem_symmMatrixTwoBall_iff, symmMatrixEmbed_symmMatrixMobius ha hz]
  exact Complex.mapsTo_matrixTwoMobius (mem_symmMatrixTwoBall_iff.mp ha)
    (mem_symmMatrixTwoBall_iff.mp hz)
/-- Involution identity `symmMatrixMobius a (symmMatrixMobius a z) = z` on `symmMatrixTwoBall`. -/
@[simp] theorem symmMatrixMobius_symmMatrixMobius {a z : Fin 3 → ℂ}
    (ha : a ∈ symmMatrixTwoBall) (hz : z ∈ symmMatrixTwoBall) :
    symmMatrixMobius a (symmMatrixMobius a z) = z := by
  apply symmMatrixEmbed_injective
  rw [symmMatrixEmbed_symmMatrixMobius ha (mapsTo_symmMatrixMobius ha hz),
    symmMatrixEmbed_symmMatrixMobius ha hz,
    Complex.matrixTwoMobius_matrixTwoMobius (mem_symmMatrixTwoBall_iff.mp ha)
      (mem_symmMatrixTwoBall_iff.mp hz)]
private noncomputable def symmMatrixProjCLM :
    EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ] (Fin 3 → ℂ) := LinearMap.toContinuousLinearMap
  { toFun := fun M ↦ ![M.ofLp (0, 0), M.ofLp (0, 1), M.ofLp (1, 1)]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
/-- Complex differentiability of `symmMatrixMobius a` on `symmMatrixTwoBall`. -/
theorem differentiableOn_symmMatrixMobius {a : Fin 3 → ℂ} (ha : a ∈ symmMatrixTwoBall) :
    DifferentiableOn ℂ (symmMatrixMobius a) symmMatrixTwoBall := by
  have heq : symmMatrixMobius a =
      symmMatrixProjCLM ∘ Complex.matrixTwoMobius (symmMatrixEmbed a) ∘ symmMatrixEmbedCLM := by
    ext z i; rw [symmMatrixMobius_def, Function.comp_apply, Function.comp_apply,
      symmMatrixEmbedCLM_apply]; fin_cases i <;> simp [symmMatrixProjCLM, Complex.toMatrixTwo_apply]
  rw [heq]; exact symmMatrixProjCLM.differentiable.differentiableOn.comp
    ((Complex.differentiableOn_matrixTwoMobius (mem_symmMatrixTwoBall_iff.mp ha)).comp
      symmMatrixEmbedCLM.differentiable.differentiableOn fun _ hz ↦ mem_symmMatrixTwoBall_iff.mp hz)
    (mapsTo_univ _ _)
/-- `symmMatrixMobius a` restricts to a biholomorphic automorphism of `symmMatrixTwoBall`. -/
theorem isBiholomorphicOn_symmMatrixMobius {a : Fin 3 → ℂ} (ha : a ∈ symmMatrixTwoBall) :
    Complex.IsBiholomorphicOn (symmMatrixMobius a) symmMatrixTwoBall symmMatrixTwoBall :=
  Complex.IsBiholomorphicOn.of_inv (differentiableOn_symmMatrixMobius ha)
    (differentiableOn_symmMatrixMobius ha) (mapsTo_symmMatrixMobius ha) (mapsTo_symmMatrixMobius ha)
    (fun _ hz ↦ symmMatrixMobius_symmMatrixMobius ha hz)
    (fun _ hz ↦ symmMatrixMobius_symmMatrixMobius ha hz)

/-- Involutive Möbius automorphism of `lieBall 3` transported from `symmMatrixMobius`. -/
noncomputable def lieBallThreeMobius (w z : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  lieBallThreeToSymmMatrixCLE.symm
    (symmMatrixMobius (lieBallThreeToSymmMatrix w) (lieBallThreeToSymmMatrix z))
lemma lieBallThreeMobius_def (w z : EuclideanSpace ℂ (Fin 3)) :
    lieBallThreeMobius w z = lieBallThreeToSymmMatrixCLE.symm
      (symmMatrixMobius (lieBallThreeToSymmMatrix w) (lieBallThreeToSymmMatrix z)) := by rfl
/-- `lieBallThreeMobius w` sends `w` to `0`. -/
@[simp] theorem lieBallThreeMobius_self (w : EuclideanSpace ℂ (Fin 3)) :
    lieBallThreeMobius w w = 0 := by rw [lieBallThreeMobius_def, symmMatrixMobius_self, map_zero]
/-- For `w ∈ lieBall 3`, `lieBallThreeMobius w 0 = w`. -/
@[simp] theorem lieBallThreeMobius_zero_right {w : EuclideanSpace ℂ (Fin 3)} (hw : w ∈ lieBall 3) :
    lieBallThreeMobius w 0 = w := by
  have hw' := mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff.mpr hw
  rw [lieBallThreeMobius_def, show lieBallThreeToSymmMatrix 0 = 0 from
    map_zero lieBallThreeToSymmMatrixCLE, symmMatrixMobius_zero_right hw',
    ← lieBallThreeToSymmMatrixCLE_apply, lieBallThreeToSymmMatrixCLE.symm_apply_apply]
/-- Involution identity `lieBallThreeMobius w (lieBallThreeMobius w z) = z` on `lieBall 3`. -/
@[simp] theorem lieBallThreeMobius_lieBallThreeMobius {w z : EuclideanSpace ℂ (Fin 3)}
    (hw : w ∈ lieBall 3) (hz : z ∈ lieBall 3) :
    lieBallThreeMobius w (lieBallThreeMobius w z) = z := by
  have hw' := mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff.mpr hw
  have hz' := mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff.mpr hz
  simp only [lieBallThreeMobius_def, ← lieBallThreeToSymmMatrixCLE_apply,
    lieBallThreeToSymmMatrixCLE.apply_symm_apply]
  rw [lieBallThreeToSymmMatrixCLE_apply, lieBallThreeToSymmMatrixCLE_apply,
    symmMatrixMobius_symmMatrixMobius hw' hz', ← lieBallThreeToSymmMatrixCLE_apply,
    lieBallThreeToSymmMatrixCLE.symm_apply_apply]
/-- `lieBallThreeMobius w` is an involutive biholomorphic automorphism of `lieBall 3`. -/
theorem isBiholomorphicOn_lieBallThreeMobius {w : EuclideanSpace ℂ (Fin 3)} (hw : w ∈ lieBall 3) :
    Complex.IsBiholomorphicOn (lieBallThreeMobius w) (lieBall 3) (lieBall 3) := by
  have hw' := mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff.mpr hw
  have himg : lieBallThreeToSymmMatrixCLE.symm '' symmMatrixTwoBall = lieBall 3 := by
    rw [← image_lieBallThreeToSymmMatrix, ← coe_lieBallThreeToSymmMatrixCLE, ← image_comp,
      show lieBallThreeToSymmMatrixCLE.symm ∘ lieBallThreeToSymmMatrixCLE = id from
        funext lieBallThreeToSymmMatrixCLE.symm_apply_apply, image_id]
  exact (himg ▸ lieBallThreeToSymmMatrixCLE.symm.isBiholomorphicOn symmMatrixTwoBall).comp
    ((isBiholomorphicOn_symmMatrixMobius hw').comp isBiholomorphicOn_lieBallThreeToSymmMatrix)
/-- Transitivity of holomorphic automorphisms of $L_3$. -/
theorem exists_automorphism_lieBall_three {w : EuclideanSpace ℂ (Fin 3)} (hw : w ∈ lieBall 3) :
    ∃ Φ : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3),
      Complex.IsBiholomorphicOn Φ (lieBall 3) (lieBall 3) ∧ Φ w = 0 ∧ Φ 0 = w :=
  ⟨lieBallThreeMobius w, isBiholomorphicOn_lieBallThreeMobius hw,
    lieBallThreeMobius_self w, lieBallThreeMobius_zero_right hw⟩

section BiholTransport
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {Φ : E₁ → E₂} {D₁ : Set E₁} {D₂ : Set E₂}

/-- Biholomorphic invariance of `Complex.lempertDistOn`. -/
theorem lempertDistOn_of_isBiholomorphicOn (hΦ : Complex.IsBiholomorphicOn Φ D₁ D₂)
    {z w : E₁} (hz : z ∈ D₁) (hw : w ∈ D₁) :
    Complex.lempertDistOn D₂ (Φ z) (Φ w) = Complex.lempertDistOn D₁ z w := by
  obtain ⟨Ψ, hΨ, hleft, -⟩ := hΦ.exists_symm
  obtain ⟨hΦ_diff, hΦ_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp hΦ
  obtain ⟨hΨ_diff, hΨ_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp hΨ
  rw [Complex.lempertDistOn_def, Complex.lempertDistOn_def]
  congr 1; ext d; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨ψ, r, hψ, hr, h0, hrw, rfl⟩
    exact ⟨Ψ ∘ ψ, r, hψ.comp_map hΨ_diff hΨ_bij.mapsTo, hr,
      by simp [h0, hleft hz], by simp [hrw, hleft hw], rfl⟩
  · rintro ⟨φ, r, hφ, hr, h0, hrw, rfl⟩
    exact ⟨Φ ∘ φ, r, hφ.comp_map hΦ_diff hΦ_bij.mapsTo, hr, by simp [h0], by simp [hrw], rfl⟩
/-- Biholomorphic invariance of `poincareCaratheodoryDistOn`. -/
theorem poincareCaratheodoryDistOn_of_isBiholomorphicOn (hΦ : Complex.IsBiholomorphicOn Φ D₁ D₂)
    {z w : E₁} (hz : z ∈ D₁) (hw : w ∈ D₁) :
    poincareCaratheodoryDistOn D₂ (Φ z) (Φ w) = poincareCaratheodoryDistOn D₁ z w := by
  rw [poincareCaratheodoryDistOn_def, poincareCaratheodoryDistOn_def,
    Complex.caratheodoryDistOn_of_isBiholomorphicOn hΦ hz hw]
private lemma isLempertDomain_of_isBiholomorphicOn_of_taut (hD₁ : IsLempertDomain D₁)
    (hΦ : Complex.IsBiholomorphicOn Φ D₁ D₂) (hD₂_open : IsOpen D₂) (hD₂_taut : IsTautSet D₂) :
    IsLempertDomain D₂ := by
  obtain ⟨Ψ, hΨ, -, -⟩ := hΦ.exists_symm
  obtain ⟨hΦ_diff, hΦ_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp hΦ
  obtain ⟨-, hΨ_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp hΨ
  refine ⟨hD₂_open, hΦ_bij.image_eq ▸ hD₁.2.1.image Φ hΦ_diff.continuousOn, hD₂_taut,
    fun z hz w hw ↦ ?_⟩
  rw [← lempertDistOn_of_isBiholomorphicOn hΨ hz hw,
    ← poincareCaratheodoryDistOn_of_isBiholomorphicOn hΨ hz hw]
  exact hD₁.2.2.2 (Ψ z) (hΨ_bij.mapsTo hz) (Ψ w) (hΨ_bij.mapsTo hw)

end BiholTransport

private lemma lempertDistOn_zero_eq_poincareCaratheodoryDistOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D : Set E} (hD_open : IsOpen D) (hD_conn : IsConnected D) (h0 : (0 : E) ∈ D)
    {w : E} (hw : w ∈ D)
    (h_ext : w ≠ 0 → ∃ (r : ℝ) (F : E → ℂ), 0 < r ∧ r < 1 ∧
      (∀ ζ : ℂ, ‖ζ‖ < 1 → (ζ / (r : ℂ)) • w ∈ D) ∧
      DifferentiableOn ℂ F D ∧ MapsTo F D (ball (0 : ℂ) 1) ∧ F 0 = 0 ∧ ‖F w‖ = r) :
    Complex.lempertDistOn D 0 w = poincareCaratheodoryDistOn D 0 w := by
  let S (x : E) : Set ℝ := {d : ℝ | ∃ (φ : ℂ → E) (s : ℝ),
    Complex.IsHolomorphicDisc D φ ∧ s ∈ Ico (0 : ℝ) 1 ∧ φ 0 = 0 ∧ φ (s : ℂ) = x ∧ d = Real.artanh s}
  have hnn (x : E) : ∀ d ∈ S x, 0 ≤ d := fun _ ⟨_, s, _, hs, _, _, hd⟩ ↦
    hd ▸ Real.artanh_nonneg hs.1
  by_cases hw0 : w = 0
  · subst hw0
    have hl0 : Complex.lempertDistOn D 0 0 = 0 := by
      rw [Complex.lempertDistOn_def]
      exact le_antisymm (csInf_le ⟨0, hnn 0⟩ ⟨fun _ ↦ 0, 0, Complex.isHolomorphicDisc_const h0,
        ⟨le_rfl, zero_lt_one⟩, rfl, rfl, by simp⟩) (Real.sInf_nonneg (hnn 0))
    rw [hl0, poincareCaratheodoryDistOn_def, Complex.caratheodoryDistOn_self, Real.artanh_zero]
  · obtain ⟨r, F, hr_pos, hr_lt, hrad, hF_diff, hF_maps, hF0, hFw⟩ := h_ext hw0
    let φ : ℂ → E := fun ζ ↦ (ζ / (r : ℂ)) • w
    have hφ_disc : Complex.IsHolomorphicDisc D φ :=
      ⟨((differentiable_id.div_const (r : ℂ)).smul_const w).differentiableOn,
        fun ζ hζ ↦ hrad ζ (mem_ball_zero_iff.mp hζ)⟩
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφr : φ (r : ℂ) = w := by simp [φ, div_self (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    have hle_lem : Complex.lempertDistOn D 0 w ≤ Real.artanh r := by
      rw [Complex.lempertDistOn_def]
      exact csInf_le ⟨0, hnn w⟩ ⟨φ, r, hφ_disc, ⟨hr_pos.le, hr_lt⟩, hφ0, hφr, rfl⟩
    have hpc_le_lem := poincareCaratheodoryDistOn_le_lempertDistOn
      ⟨φ, r, hφ_disc, ⟨hr_pos.le, hr_lt⟩, hφ0, hφr⟩
    have hr_le_cara : r ≤ Complex.caratheodoryDistOn D 0 w := by
      rw [Complex.caratheodoryDistOn_comm, Complex.caratheodoryDistOn_eq_sSup_zero w h0]
      exact le_csSup ⟨1, by rintro _ ⟨f, -, hfm, -, rfl⟩; exact (mem_ball_zero_iff.mp (hfm hw)).le⟩
        ⟨F, hF_diff, hF_maps, hF0, hFw.symm⟩
    have hart_le : Real.artanh r ≤ poincareCaratheodoryDistOn D 0 w := by
      rw [poincareCaratheodoryDistOn_def]
      exact Real.artanh_le_artanh (by linarith)
        (caratheodoryDistOn_lt_one_of_open_conn hD_open hD_conn h0 hw) hr_le_cara
    linarith

/-- The symmetric matrix ball `symmMatrixTwoBall` ($R_{III}(2)$) is a Lempert domain. -/
theorem isLempertDomain_symmMatrixTwoBall : IsLempertDomain symmMatrixTwoBall := by
  have h_taut := isTautSet_of_isBounded_convex isOpen_symmMatrixTwoBall convex_symmMatrixTwoBall
    isBounded_symmMatrixTwoBall
  have h_basis (j : Fin 2) : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have h_zero (w : Fin 3 → ℂ) (hw : w ∈ symmMatrixTwoBall) :
      Complex.lempertDistOn symmMatrixTwoBall 0 w =
        poincareCaratheodoryDistOn symmMatrixTwoBall 0 w := by
    refine lempertDistOn_zero_eq_poincareCaratheodoryDistOn isOpen_symmMatrixTwoBall
      isConnected_symmMatrixTwoBall zero_mem_symmMatrixTwoBall hw fun hw0 ↦ ?_
    set M := Complex.toMatrixTwo (symmMatrixEmbed w)
    obtain ⟨u, huS, humax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 2)) 1).exists_isMaxOn
      ⟨_, mem_sphere_zero_iff_norm.mpr (h_basis 0)⟩
      M.toEuclideanLin.toContinuousLinearMap.continuous.norm.continuousOn
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp huS; set r : ℝ := ‖M.toEuclideanLin u‖
    have hr_lt := Complex.mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one.mp
      (mem_symmMatrixTwoBall_iff.mp hw) u hu_norm
    have hr_pos : 0 < r := by
      refine (norm_nonneg (M.toEuclideanLin u)).lt_of_ne' fun hr0 ↦ hw0 ?_
      apply symmMatrixEmbed_injective
      rw [show symmMatrixEmbed 0 = 0 from map_zero symmMatrixEmbedCLM]
      apply Complex.toMatrixTwo.injective; rw [map_zero]; ext i j
      have hcj : M.toEuclideanLin (EuclideanSpace.single j 1) = 0 :=
        norm_le_zero_iff.mp ((isMaxOn_iff.mp humax _
          (mem_sphere_zero_iff_norm.mpr (h_basis j))).trans_eq hr0)
      simpa [M, Matrix.toLpLin_apply, EuclideanSpace.single, Matrix.mulVec_single] using
        congrArg (fun y ↦ y.ofLp i) hcj
    let v : EuclideanSpace ℂ (Fin 2) := ((r : ℂ)⁻¹) • M.toEuclideanLin u
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        inv_mul_cancel₀ hr_pos.ne']
    let evCLM : (Fin 3 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) := LinearMap.toContinuousLinearMap
      { toFun := fun b ↦ (Complex.toMatrixTwo (symmMatrixEmbedCLM b)).toEuclideanLin u
        map_add' := fun _ _ ↦ by rw [map_add, map_add]; simp
        map_smul' := fun _ _ ↦ by rw [map_smul, map_smul]; simp }
    let F : (Fin 3 → ℂ) →L[ℂ] ℂ := (innerSL ℂ v).comp evCLM
    refine ⟨r, F, hr_pos, hr_lt, fun ζ hζ ↦ ?_, F.differentiable.differentiableOn,
      fun b hb ↦ ?_, map_zero F, ?_⟩
    · rw [mem_symmMatrixTwoBall_iff, Complex.mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one]
      intro x hx
      have hlin : (Complex.toMatrixTwo (symmMatrixEmbed ((ζ / (r : ℂ)) • w))).toEuclideanLin x =
          (ζ / (r : ℂ)) • M.toEuclideanLin x := by
        rw [← symmMatrixEmbedCLM_apply, map_smul, map_smul]; simp [M]
      rw [hlin, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (mul_le_mul_of_nonneg_left (isMaxOn_iff.mp humax x (mem_sphere_zero_iff_norm.mpr hx))
        (div_nonneg (norm_nonneg ζ) hr_pos.le)).trans_lt
        ((div_mul_cancel₀ ‖ζ‖ hr_pos.ne').trans_lt hζ)
    · rw [mem_ball_zero_iff]
      have hb_lt := Complex.mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one.mp
        (mem_symmMatrixTwoBall_iff.mp hb) u hu_norm
      exact (norm_inner_le_norm v (evCLM b)).trans_lt (by rwa [hv_norm, one_mul])
    · have hFw : F w = (r : ℂ) := by
        change ⟪((r : ℂ)⁻¹) • M.toEuclideanLin u, M.toEuclideanLin u⟫_ℂ = (r : ℂ)
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          map_inv₀, Complex.conj_ofReal, show ‖M.toEuclideanLin u‖ = r from rfl, sq,
          inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      rw [hFw, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  refine ⟨isOpen_symmMatrixTwoBall, isConnected_symmMatrixTwoBall, h_taut, fun z hz w hw ↦ ?_⟩
  have hbihol := isBiholomorphicOn_symmMatrixMobius hz
  rw [← lempertDistOn_of_isBiholomorphicOn hbihol hz hw,
    ← poincareCaratheodoryDistOn_of_isBiholomorphicOn hbihol hz hw, symmMatrixMobius_self]
  exact h_zero (symmMatrixMobius z w) (mapsTo_symmMatrixMobius hz hw)
/-- The three-dimensional Lie ball `lieBall 3` ($L_3$) is a Lempert domain. -/
theorem isLempertDomain_lieBall_three : IsLempertDomain (lieBall 3) := by
  obtain ⟨ψ_inv, hψ_inv, -, -⟩ := isBiholomorphicOn_lieBallThreeToSymmMatrix.exists_symm
  exact isLempertDomain_of_isBiholomorphicOn_of_taut isLempertDomain_symmMatrixTwoBall hψ_inv
    (isOpen_lieBall 3) (isTautSet_lieBall 3)
/-- Every finite-dimensional open unit polydisc `ball (0 : ι → ℂ) 1` is a Lempert domain. -/
theorem isLempertDomain_polydisc {ι : Type*} [Fintype ι] :
    IsLempertDomain (ball (0 : ι → ℂ) 1) := by
  have h_conn : IsConnected (ball (0 : ι → ℂ) 1) :=
    ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ι → ℂ) 1).isPreconnected⟩
  have h_taut := isTautSet_of_isBounded_convex isOpen_ball (convex_ball (0 : ι → ℂ) 1)
    isBounded_ball
  have h_zero (w : ι → ℂ) (hw : w ∈ ball (0 : ι → ℂ) 1) :
      Complex.lempertDistOn (ball (0 : ι → ℂ) 1) 0 w =
        poincareCaratheodoryDistOn (ball (0 : ι → ℂ) 1) 0 w := by
    refine lempertDistOn_zero_eq_poincareCaratheodoryDistOn isOpen_ball h_conn
      (mem_ball_self zero_lt_one) hw fun hw0 ↦ ?_
    have : Nonempty ι := by
      by_contra hemp; rw [not_nonempty_iff] at hemp; exact hw0 (Subsingleton.elim w 0)
    set r : ℝ := ‖w‖; have hr_pos : 0 < r := norm_pos_iff.mpr hw0
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι ↦ ‖w i‖)
    have hwi₀ : ‖w i₀‖ = r := le_antisymm (norm_le_pi_norm w i₀)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (w i₀))).mpr fun j ↦
        hi₀_max ▸ Finset.le_sup' (fun i : ι ↦ ‖w i‖) (Finset.mem_univ j))
    refine ⟨r, fun b ↦ b i₀, hr_pos, mem_ball_zero_iff.mp hw, fun ζ hζ ↦ ?_,
      (differentiable_apply i₀).differentiableOn,
      fun b hb ↦ mem_ball_zero_iff.mpr ((norm_le_pi_norm b i₀).trans_lt (mem_ball_zero_iff.mp hb)),
      rfl, hwi₀⟩
    rwa [mem_ball_zero_iff, norm_smul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, div_mul_cancel₀ _ hr_pos.ne']
  refine ⟨isOpen_ball, h_conn, h_taut, fun z hz w hw ↦ ?_⟩
  have hnz : -z ∈ ball (0 : ι → ℂ) 1 := by simpa only [mem_ball_zero_iff, norm_neg] using hz
  have hbihol := Complex.IsBiholomorphicOn.of_inv
    (Complex.differentiableOn_polydiscMoebius_ball hz)
    (Complex.differentiableOn_polydiscMoebius_ball hnz)
    (Complex.mapsTo_polydiscMoebius_ball hz) (Complex.mapsTo_polydiscMoebius_ball hnz)
    (fun _ hx ↦ Complex.polydiscMoebius_neg_apply hz hx)
    (fun _ hx ↦ Complex.polydiscMoebius_apply_neg_apply hz hx)
  rw [← lempertDistOn_of_isBiholomorphicOn hbihol hz hw,
    ← poincareCaratheodoryDistOn_of_isBiholomorphicOn hbihol hz hw, Complex.polydiscMoebius_self]
  exact h_zero (Complex.polydiscMoebius z w) (Complex.mapsTo_polydiscMoebius_ball hz hw)
/-- The open unit bidisc `ball (0 : Fin 2 → ℂ) 1` ($\mathbb{D}^2$) is a Lempert domain. -/
theorem isLempertDomain_bidisc : IsLempertDomain (ball (0 : Fin 2 → ℂ) 1) :=
  isLempertDomain_polydisc

end SymmMatrixAndLempert

/-! ### 3. Bidisc Equivalence, Shilov Boundary, and Holomorphic Graphs over $L_2$ -/

section BidiscShilovAndGraphs

/-- Continuous $\mathbb{C}$-linear isomorphism realizing `lieBallTwoToBidisc`. -/
noncomputable def lieBallTwoToBidiscCLE : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := lieBallTwoToBidisc
      invFun := fun w ↦ WithLp.toLp 2 ![(w 0 - w 1) / 2, -Complex.I * (w 0 + w 1) / 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [lieBallTwoToBidisc_def] <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [lieBallTwoToBidisc_def] <;> ring
      left_inv := fun z ↦ by
        ext i; fin_cases i <;> apply Complex.ext <;>
          simp [lieBallTwoToBidisc_def, Complex.mul_re, Complex.mul_im] <;> ring
      right_inv := fun w ↦ by
        ext i; fin_cases i <;> apply Complex.ext <;>
          simp [lieBallTwoToBidisc_def, Complex.mul_re, Complex.mul_im] <;> ring }
@[simp] lemma coe_lieBallTwoToBidiscCLE :
    (lieBallTwoToBidiscCLE : EuclideanSpace ℂ (Fin 2) → (Fin 2 → ℂ)) = lieBallTwoToBidisc := by rfl
@[simp] lemma lieBallTwoToBidiscCLE_apply (z : EuclideanSpace ℂ (Fin 2)) :
    lieBallTwoToBidiscCLE z = lieBallTwoToBidisc z := by rfl
@[simp] lemma lieBallTwoToBidiscCLE_symm_apply (w : Fin 2 → ℂ) :
    lieBallTwoToBidiscCLE.symm w =
      WithLp.toLp 2 ![(w 0 - w 1) / 2, -Complex.I * (w 0 + w 1) / 2] := by rfl

/-- Supremum norm identity `‖lieBallTwoToBidisc z‖ = lieNorm z` on $\mathbb{C}^2$. -/
@[simp] theorem norm_lieBallTwoToBidisc_eq_lieNorm (z : EuclideanSpace ℂ (Fin 2)) :
    ‖lieBallTwoToBidisc z‖ = lieNorm z := by
  set a : ℂ := z.ofLp 0 + Complex.I * z.ofLp 1; set b : ℂ := -z.ofLp 0 + Complex.I * z.ofLp 1
  have hn : ‖lieBallTwoToBidisc z‖ = max ‖a‖ ‖b‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      fin_cases i; exacts [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖])
    (max_le (norm_le_pi_norm (lieBallTwoToBidisc z) 0)
      (norm_le_pi_norm (lieBallTwoToBidisc z) 1))
  have hsum : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [a, b, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]; ring
  have hprod : ‖a‖ ^ 2 * ‖b‖ ^ 2 = ‖complexQuadForm z‖ ^ 2 := by
    have hab : a * b = -complexQuadForm z := by
      rw [complexQuadForm_def, Fin.sum_univ_two]; dsimp only [a, b]
      linear_combination (z.ofLp 1 ^ 2) * Complex.I_sq
    rw [← mul_pow, ← norm_mul, hab, norm_neg]
  have habs : |‖a‖ ^ 2 - ‖b‖ ^ 2| = 2 * Real.sqrt (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2) := by
    have hdiff : (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 = 4 * (‖z‖ ^ 4 - ‖complexQuadForm z‖ ^ 2) := by
      linear_combination (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ‖z‖ ^ 2) * hsum - 4 * hprod
    rw [← Real.sqrt_sq_eq_abs, hdiff, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hmax_sq : max ‖a‖ ‖b‖ ^ 2 = lieNorm z ^ 2 := by
    rw [lieNorm_sq_eq]; rcases le_total ‖a‖ ‖b‖ with hab | hab
    · rw [max_eq_right hab]
      rw [abs_of_nonpos (by nlinarith [norm_nonneg a, norm_nonneg b])] at habs; linarith
    · rw [max_eq_left hab]
      rw [abs_of_nonneg (by nlinarith [norm_nonneg a, norm_nonneg b])] at habs; linarith
  rw [hn]; nlinarith [(norm_nonneg a).trans (le_max_left ‖a‖ ‖b‖), lieNorm_nonneg z]
/-- `lieBallTwoToBidisc z` lies in the open unit bidisc if and only if `z ∈ lieBall 2`. -/
theorem mem_ball_lieBallTwoToBidisc_iff {z : EuclideanSpace ℂ (Fin 2)} :
    lieBallTwoToBidisc z ∈ ball (0 : Fin 2 → ℂ) 1 ↔ z ∈ lieBall 2 := by
  rw [mem_ball_zero_iff, norm_lieBallTwoToBidisc_eq_lieNorm, mem_lieBall_iff_lieNorm]
/-- `lieBallTwoToBidisc` maps $L_2$ bijectively onto the open unit bidisc $\mathbb{D}^2$. -/
@[simp] theorem image_lieBallTwoToBidisc :
    lieBallTwoToBidisc '' lieBall 2 = ball (0 : Fin 2 → ℂ) 1 := by
  ext w; refine ⟨?_, fun hw ↦ ⟨lieBallTwoToBidiscCLE.symm w, ?_,
    lieBallTwoToBidiscCLE.apply_symm_apply w⟩⟩
  · rintro ⟨z, hz, rfl⟩; exact mem_ball_lieBallTwoToBidisc_iff.mpr hz
  · rwa [← mem_ball_lieBallTwoToBidisc_iff, ← lieBallTwoToBidiscCLE_apply,
      lieBallTwoToBidiscCLE.apply_symm_apply]
/-- `lieBallTwoToBidisc` restricts to a biholomorphism from $L_2$ onto $\mathbb{D}^2$. -/
theorem isBiholomorphicOn_lieBallTwoToBidisc :
    Complex.IsBiholomorphicOn lieBallTwoToBidisc (lieBall 2) (ball (0 : Fin 2 → ℂ) 1) := by
  have h := lieBallTwoToBidiscCLE.isBiholomorphicOn (lieBall 2)
  rwa [coe_lieBallTwoToBidiscCLE, image_lieBallTwoToBidisc] at h
/-- The two-dimensional Lie ball `lieBall 2` ($L_2$) is a Lempert domain. -/
theorem isLempertDomain_lieBall_two : IsLempertDomain (lieBall 2) := by
  obtain ⟨φ_inv, hφ_inv, -, -⟩ := isBiholomorphicOn_lieBallTwoToBidisc.exists_symm
  exact isLempertDomain_of_isBiholomorphicOn_of_taut isLempertDomain_bidisc hφ_inv
    (isOpen_lieBall 2) (isTautSet_lieBall 2)
/-- The one-dimensional Lie ball $L_1$ coincides with the open Euclidean unit disc. -/
theorem lieBall_one_eq_ball : lieBall 1 = ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
  ext z; rw [mem_lieBall_iff_lieNorm, mem_ball_zero_iff, lieNorm_def,
    show ‖complexQuadForm z‖ = ‖z‖ ^ 2 by
      rw [complexQuadForm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one,
        norm_pow],
    show ‖z‖ ^ 4 - (‖z‖ ^ 2) ^ 2 = 0 by ring, Real.sqrt_zero, add_zero,
    Real.sqrt_sq (norm_nonneg z)]
/-- The one-dimensional Lie ball `lieBall 1` ($L_1$) is a Lempert domain. -/
theorem isLempertDomain_lieBall_one : IsLempertDomain (lieBall 1) := by
  let e := (WithLp.linearEquiv 2 ℂ (Fin 1 → ℂ)).toContinuousLinearEquiv
  have hnorm (x : EuclideanSpace ℂ (Fin 1)) : ‖e x‖ = ‖x‖ := by
    have h1 : ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    have h2 : ‖e x‖ = ‖x.ofLp 0‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by fin_cases i; exact le_rfl)
      (norm_le_pi_norm (e x) 0)
    rw [h2]; nlinarith [norm_nonneg x, norm_nonneg (x.ofLp 0)]
  have himg : e.symm '' ball (0 : Fin 1 → ℂ) 1 = lieBall 1 := by
    ext z; rw [lieBall_one_eq_ball]; refine ⟨?_, fun hz ↦ ⟨e z, ?_, e.symm_apply_apply z⟩⟩
    · rintro ⟨w, hw, rfl⟩; rw [mem_ball_zero_iff] at hw ⊢; rwa [← hnorm, e.apply_symm_apply]
    · rwa [mem_ball_zero_iff, hnorm, ← mem_ball_zero_iff]
  exact isLempertDomain_of_isBiholomorphicOn_of_taut isLempertDomain_polydisc
    (himg ▸ e.symm.isBiholomorphicOn (ball (0 : Fin 1 → ℂ) 1))
    (isOpen_lieBall 1) (isTautSet_lieBall 1)

private lemma sum_fin_truncate {M : Type*} [AddCommMonoid M] {k n : ℕ} (h : k ≤ n) (g : Fin k → M) :
    (∑ j : Fin n, if hj : j.val < k then g ⟨j.val, hj⟩ else 0) = ∑ i : Fin k, g i := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun j _ ↦ ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val heq)))
    (fun i _ ↦ ⟨⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
/-- Every point on $\partial_S L_n$ has norm $1$, $|z \bullet z| = 1$, and `lieNorm z = 1`. -/
theorem lieNorm_eq_one_of_mem_lieBallShilovBoundary {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ lieBallShilovBoundary n) :
    ‖z‖ = 1 ∧ ‖complexQuadForm z‖ = 1 ∧ lieNorm z = 1 := by
  obtain ⟨ω, x, hω, hx, hzx⟩ := hz
  have hnz_sq : ‖z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, show ∑ j : Fin n, ‖z.ofLp j‖ ^ 2 = ∑ j : Fin n, ‖x.ofLp j‖ ^ 2
      from Finset.sum_congr rfl fun j _ ↦ by rw [hzx j, norm_mul, hω, one_mul, Complex.norm_real],
      ← EuclideanSpace.norm_sq_eq, hx, one_pow]
  have hnz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hcq : complexQuadForm z = ω ^ 2 := by
    rw [complexQuadForm_def, show ∑ j : Fin n, (z.ofLp j) ^ 2 =
      ω ^ 2 * ∑ j : Fin n, ((x.ofLp j : ℂ)) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hzx j]; ring]
    have hx_sq : ∑ j : Fin n, (x.ofLp j) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      simp only [Real.norm_eq_abs, sq_abs, hx, one_pow] at h; exact h.symm
    rw [show (∑ j : Fin n, ((x.ofLp j : ℂ)) ^ 2) = 1 by exact_mod_cast hx_sq, mul_one]
  have hnq : ‖complexQuadForm z‖ = 1 := by rw [hcq, norm_pow, hω, one_pow]
  exact ⟨hnz, hnq, by rw [lieNorm_def, hnz, hnq]; norm_num⟩
/-- The Shilov boundary $\partial_S L_n$ is contained in `frontier (lieBall n)`. -/
theorem lieBallShilovBoundary_subset_frontier {n : ℕ} :
    lieBallShilovBoundary n ⊆ frontier (lieBall n) := fun z hz ↦ by
  obtain ⟨-, -, hln⟩ := lieNorm_eq_one_of_mem_lieBallShilovBoundary hz
  rw [frontier, (isOpen_lieBall n).interior_eq, Set.mem_sdiff, closure_lieBall, Set.mem_ofPred_eq,
    mem_lieBall_iff_lieNorm, hln]; norm_num
/-- For every $1 \le n$, the Shilov boundary $\partial_S L_n$ is nonempty. -/
theorem lieBallShilovBoundary_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (lieBallShilovBoundary n).Nonempty := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j.val < 1 then 1 else 0
  have hx_sq : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, show (∑ j : Fin n, ‖x.ofLp j‖ ^ 2) =
      ∑ j : Fin n, if hj : j.val < 1 then (fun _ : Fin 1 ↦ (1 : ℝ)) ⟨j.val, hj⟩ else 0 from
        Finset.sum_congr rfl fun j _ ↦ by dsimp [x]; split_ifs <;> norm_num,
      sum_fin_truncate hn (fun _ : Fin 1 ↦ (1 : ℝ))]; simp
  exact ⟨WithLp.toLp 2 fun j ↦ (x.ofLp j : ℂ), 1, x, norm_one,
    by nlinarith [norm_nonneg x], fun j ↦ by simp⟩
/-- Embedding $\partial_S L_2 \times \{0\} \subseteq \partial_S L_3$. -/
theorem lieBallShilovBoundary_two_embed_three {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ lieBallShilovBoundary 2) :
    (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, 0] : EuclideanSpace ℂ (Fin 3)) ∈
      lieBallShilovBoundary 3 := by
  obtain ⟨ω, x, hω, hx, hzx⟩ := hz
  let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, 0]
  have hx'_sq : ‖x'‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hx2 := EuclideanSpace.norm_sq_eq x; rw [Fin.sum_univ_two, hx, one_pow] at hx2
    simpa [x'] using hx2.symm
  exact ⟨ω, x', hω, by nlinarith [norm_nonneg x'], fun j ↦ by fin_cases j <;> simp [x', hzx]⟩

private noncomputable def truncateCLM (k n : ℕ) (h : k ≤ n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin k) := LinearMap.toContinuousLinearMap
  { toFun := fun z ↦ WithLp.toLp 2 fun i : Fin k ↦ z.ofLp ⟨i.val, by omega⟩
    map_add' := fun _ _ ↦ by ext i; simp
    map_smul' := fun _ _ ↦ by ext i; simp }
private noncomputable def padCLM (k n : ℕ) (_ : k ≤ n) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin n) := LinearMap.toContinuousLinearMap
  { toFun := fun w ↦ WithLp.toLp 2 fun j : Fin n ↦
      if hj : j.val < k then w.ofLp ⟨j.val, hj⟩ else 0
    map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp
    map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp }
private lemma truncateCLM_padCLM {k n : ℕ} (h : k ≤ n) (w : EuclideanSpace ℂ (Fin k)) :
    truncateCLM k n h (padCLM k n h w) = w := by ext i; dsimp [truncateCLM, padCLM]; simp [i.isLt]
private lemma lieNorm_padCLM {k n : ℕ} (h : k ≤ n) (w : EuclideanSpace ℂ (Fin k)) :
    lieNorm (padCLM k n h w) = lieNorm w := by
  have hn_sq : ‖padCLM k n h w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← sum_fin_truncate h (fun i ↦ ‖w.ofLp i‖ ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [padCLM]; split_ifs <;> simp
  have hq : complexQuadForm (padCLM k n h w) = complexQuadForm w := by
    rw [complexQuadForm_def, complexQuadForm_def, ← sum_fin_truncate h (fun i ↦ (w.ofLp i) ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [padCLM]; split_ifs <;> simp
  rw [lieNorm_def, lieNorm_def,
    show ‖padCLM k n h w‖ = ‖w‖ by nlinarith [norm_nonneg (padCLM k n h w), norm_nonneg w], hq]
private lemma lieNorm_truncateCLM_le {k n : ℕ} (h : k ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    lieNorm (truncateCLM k n h z) ≤ lieNorm z := by
  set zk := truncateCLM k n h z
  obtain ⟨-, u, v, huv, heq⟩ := lieNorm_attained zk; obtain ⟨hupp, -⟩ := lieNorm_attained z
  let padR (w : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ if hj : j.val < k then w.ofLp ⟨j.val, hj⟩ else 0
  have hsub : ∀ c s : ℝ, ‖c • padR u + s • padR v‖ ^ 2 ≤ c ^ 2 + s ^ 2 := fun c s ↦ by
    rw [EuclideanSpace.norm_sq_eq, show (∑ j : Fin n, ‖(c • padR u + s • padR v).ofLp j‖ ^ 2) =
      ∑ j : Fin n, if hj : j.val < k then ‖(c • u + s • v).ofLp ⟨j.val, hj⟩‖ ^ 2 else 0 from
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [padR, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp,
      sum_fin_truncate h (fun i ↦ ‖(c • u + s • v).ofLp i‖ ^ 2), ← EuclideanSpace.norm_sq_eq]
    exact huv c s
  have hinn_re : ⟪reVec z, padR u⟫_ℝ = ⟪reVec zk, u⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply,
      ← sum_fin_truncate h (fun i ↦ inner ℝ ((reVec zk).ofLp i) (u.ofLp i))]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [padR, zk, truncateCLM]; split_ifs <;> simp
  have hinn_im : ⟪imVec z, padR v⟫_ℝ = ⟪imVec zk, v⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply,
      ← sum_fin_truncate h (fun i ↦ inner ℝ ((imVec zk).ofLp i) (v.ofLp i))]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [padR, zk, truncateCLM]; split_ifs <;> simp
  rw [heq, ← hinn_re, ← hinn_im]; exact hupp (padR u) (padR v) hsub

/-- Holomorphic graph $\{(z_1, z_2, f(z_1, z_2)) : (z_1, z_2) \in L_2\} \subseteq \mathbb{C}^3$. -/
def lieBallGraph (f : EuclideanSpace ℂ (Fin 2) → ℂ) : Set (EuclideanSpace ℂ (Fin 3)) :=
  {z : EuclideanSpace ℂ (Fin 3) | WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1] ∈ lieBall 2 ∧
    z.ofLp 2 = f (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1])}
lemma lieBallGraph_def (f : EuclideanSpace ℂ (Fin 2) → ℂ) : lieBallGraph f =
    {z | WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1] ∈ lieBall 2 ∧
      z.ofLp 2 = f (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1])} := by rfl
@[simp, grind =] lemma mem_lieBallGraph_iff {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    {z : EuclideanSpace ℂ (Fin 3)} :
    z ∈ lieBallGraph f ↔ WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1] ∈ lieBall 2 ∧
      z.ofLp 2 = f (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1]) := by rfl
/-- The graph of the zero map over $L_2$ equals `lieBallTwoSlice` ($L_2 \times \{0\}$). -/
@[simp] theorem lieBallGraph_zero : lieBallGraph 0 = lieBallTwoSlice := by
  ext z; rw [mem_lieBallGraph_iff, lieBallTwoSlice_def, Set.mem_ofPred_eq, Pi.zero_apply,
    show (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1] : EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2 fun i ↦ z.ofLp ⟨i.val, by omega⟩ by ext i; fin_cases i <;> rfl]; rfl
/-- Every holomorphic graph `lieBallGraph f ⊆ lieBall 3` is a holomorphic retract of $L_3$. -/
theorem isHolomorphicRetract_lieBallGraph {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hf : DifferentiableOn ℂ f (lieBall 2)) (hsub : lieBallGraph f ⊆ lieBall 3) :
    IsHolomorphicRetract (lieBall 3) (lieBallGraph f) := by
  let π₂ := truncateCLM 2 3 (by omega); let ι₁₂ := padCLM 2 3 (by omega)
  let ι₃ : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![0, 0, w]
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp }
  have hπ₂_eq (z : EuclideanSpace ℂ (Fin 3)) :
      (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1] : EuclideanSpace ℂ (Fin 2)) = π₂ z := by
    ext i; fin_cases i <;> rfl
  have hπ₂_maps : MapsTo π₂ (lieBall 3) (lieBall 2) := fun z hz ↦ by
    rw [mem_lieBall_iff_lieNorm] at hz ⊢; exact (lieNorm_truncateCLM_le (by omega) z).trans_lt hz
  let R (z : EuclideanSpace ℂ (Fin 3)) := ι₁₂ (π₂ z) + ι₃ (f (π₂ z))
  have hR_diff : DifferentiableOn ℂ R (lieBall 3) :=
    (ι₁₂.differentiable.comp π₂.differentiable).differentiableOn.add
      (ι₃.differentiable.differentiableOn.comp (hf.comp π₂.differentiable.differentiableOn
        hπ₂_maps) (mapsTo_univ _ _))
  have hπR (z : EuclideanSpace ℂ (Fin 3)) : π₂ (R z) = π₂ z := by
    ext i; fin_cases i <;> simp [R, ι₁₂, padCLM, ι₃, π₂, truncateCLM]
  have hR_graph : ∀ z ∈ lieBall 3, R z ∈ lieBallGraph f := fun z hz ↦ by
    rw [mem_lieBallGraph_iff, hπ₂_eq (R z), hπR z]
    exact ⟨hπ₂_maps hz, by simp [R, ι₁₂, padCLM, ι₃]⟩
  refine ⟨R, ⟨hR_diff, fun z hz ↦ hsub (hR_graph z hz), fun z _ ↦ by simp only [R, hπR]⟩,
    Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hR_graph z hz) fun z hz ↦ ⟨z, hsub hz, ?_⟩⟩
  have hz2 : z.ofLp 2 = f (π₂ z) := hπ₂_eq z ▸ hz.2
  ext j; fin_cases j <;> simp [R, ι₁₂, padCLM, ι₃, π₂, truncateCLM, hz2]
private lemma norm_le_of_circle_bound {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    {r C : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1) (hbd : ∀ ζ ∈ sphere (0 : ℂ) r, ‖h ζ‖ ≤ C)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ r) : ‖h z₀‖ ≤ C :=
  Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hh.diffContOnCl_ball (closedBall_subset_ball hr_lt))
    (fun ζ hζ ↦ hbd ζ (by rwa [frontier_ball 0 hr_pos.ne'] at hζ))
    (by rwa [closure_ball 0 hr_pos.ne', mem_closedBall_zero_iff])
/-- Every holomorphic $f : L_2 \to \mathbb{C}$ with `lieBallGraph f ⊆ lieBall 3` vanishes. -/
theorem eqOn_zero_of_lieBallGraph_subset_lieBall {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hf : DifferentiableOn ℂ f (lieBall 2)) (hsub : lieBallGraph f ⊆ lieBall 3) :
    EqOn f 0 (lieBall 2) := by
  let g : (Fin 2 → ℂ) → ℂ := f ∘ lieBallTwoToBidiscCLE.symm
  have hsymm_maps : MapsTo lieBallTwoToBidiscCLE.symm (ball (0 : Fin 2 → ℂ) 1) (lieBall 2) :=
    fun w hw ↦ by rwa [← mem_ball_lieBallTwoToBidisc_iff, ← lieBallTwoToBidiscCLE_apply,
      lieBallTwoToBidiscCLE.apply_symm_apply]
  have hg_diff : DifferentiableOn ℂ g (ball (0 : Fin 2 → ℂ) 1) :=
    hf.comp lieBallTwoToBidiscCLE.symm.differentiable.differentiableOn hsymm_maps
  have hpair_id (x : EuclideanSpace ℂ (Fin 2)) :
      (WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1] : EuclideanSpace ℂ (Fin 2)) = x := by
    ext i; fin_cases i <;> rfl
  have hg_zero : ∀ w ∈ ball (0 : Fin 2 → ℂ) 1, g w = 0 := fun w hw ↦ by
    by_contra hgw_ne; have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hgw_pos : 0 < ‖g w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgw_ne)
    set δ : ℝ := min (‖g w‖ ^ 2) 1; have hδ_pos : 0 < δ := lt_min hgw_pos zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _; have hδ_le_g : δ ≤ ‖g w‖ ^ 2 := min_le_left _ _
    set r : ℝ := max ((‖w‖ + 1) / 2) (1 - δ / 3)
    have hr_pos : 0 < r := lt_max_of_lt_left (by linarith [norm_nonneg w])
    have hr_lt : r < 1 := max_lt (by linarith) (by linarith)
    have hw_lt_r (i : Fin 2) : ‖w i‖ < r :=
      (norm_le_pi_norm w i).trans_lt (lt_max_of_lt_left (by linarith))
    set C : ℝ := Real.sqrt (1 - r ^ 2)
    have htorus : ∀ ζ₁ ∈ sphere (0 : ℂ) r, ∀ ζ₂ ∈ sphere (0 : ℂ) r, ‖g ![ζ₁, ζ₂]‖ ≤ C := by
      intro ζ₁ hζ₁ ζ₂ hζ₂
      have h1 := mem_sphere_zero_iff_norm.mp hζ₁; have h2 := mem_sphere_zero_iff_norm.mp hζ₂
      have hp_mem : (![ζ₁, ζ₂] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) 1 := by
        rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
        intro i; fin_cases i <;> simp [h1, h2, hr_lt]
      let x := lieBallTwoToBidiscCLE.symm ![ζ₁, ζ₂]
      have hx_sq : ‖x‖ ^ 2 = r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hpara : ‖(ζ₁ - ζ₂) / 2‖ ^ 2 + ‖-Complex.I * (ζ₁ + ζ₂) / 2‖ ^ 2 =
            (‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2) / 2 := by
          simp only [← Complex.normSq_eq_norm_sq, map_div₀, Complex.normSq_apply, Complex.sub_re,
            Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num; ring
        rw [show ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 =
          ‖(ζ₁ - ζ₂) / 2‖ ^ 2 + ‖-Complex.I * (ζ₁ + ζ₂) / 2‖ ^ 2 by simp [x], hpara, h1, h2]; ring
      let z : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, g ![ζ₁, ζ₂]]
      have hz_mem : z ∈ lieBall 3 := hsub ⟨by dsimp [z]; rw [hpair_id x]; exact hsymm_maps hp_mem,
        by dsimp [z]; rw [hpair_id x]; rfl⟩
      have hz_sq : ‖z‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg z)).mpr hz_mem.1
      have hsum_z : ‖z‖ ^ 2 = r ^ 2 + ‖g ![ζ₁, ζ₂]‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hx2 := EuclideanSpace.norm_sq_eq x; rw [Fin.sum_univ_two] at hx2; dsimp [z]; linarith
      exact Real.sqrt_sq (norm_nonneg (g ![ζ₁, ζ₂])) ▸ Real.sqrt_le_sqrt (by linarith)
    have hstep1 : ∀ ζ₁ ∈ sphere (0 : ℂ) r, ‖g ![ζ₁, w 1]‖ ≤ C := fun ζ₁ hζ₁ ↦ by
      have hζ₁_lt : ‖ζ₁‖ < 1 := (mem_sphere_zero_iff_norm.mp hζ₁).trans_lt hr_lt
      have hd : DifferentiableOn ℂ (fun z₂ : ℂ ↦ g ![ζ₁, z₂]) (ball (0 : ℂ) 1) :=
        hg_diff.comp (differentiable_pi.mpr fun i ↦ by
          fin_cases i; exacts [differentiable_const ζ₁, differentiable_id]).differentiableOn
          fun z₂ hz₂ ↦ by rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; intro i; fin_cases i
                          exacts [hζ₁_lt, mem_ball_zero_iff.mp hz₂]
      exact norm_le_of_circle_bound hd hr_pos hr_lt (htorus ζ₁ hζ₁) (hw_lt_r 1).le
    have hd₀ : DifferentiableOn ℂ (fun z₁ : ℂ ↦ g ![z₁, w 1]) (ball (0 : ℂ) 1) :=
      hg_diff.comp (differentiable_pi.mpr fun i ↦ by
        fin_cases i; exacts [differentiable_id, differentiable_const (w 1)]).differentiableOn
        fun z₁ hz₁ ↦ by rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; intro i; fin_cases i
                        exacts [mem_ball_zero_iff.mp hz₁, (hw_lt_r 1).trans hr_lt]
    have hgw_le : ‖g w‖ ≤ C := by
      have h := norm_le_of_circle_bound hd₀ hr_pos hr_lt hstep1 (hw_lt_r 0).le
      rwa [show (![w 0, w 1] : Fin 2 → ℂ) = w by ext i; fin_cases i <;> rfl] at h
    have hgw_sq_le : ‖g w‖ ^ 2 ≤ 1 - r ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg (g w)) hgw_le 2
      rwa [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - r ^ 2)] at hsq
    nlinarith [le_max_right ((‖w‖ + 1) / 2) (1 - δ / 3), sq_nonneg (r - (1 - δ / 3))]
  intro x hx; rw [← lieBallTwoToBidiscCLE.symm_apply_apply x]
  exact hg_zero (lieBallTwoToBidiscCLE x) (mem_ball_lieBallTwoToBidisc_iff.mpr hx)
/-- Every holomorphic graph `lieBallGraph f ⊆ lieBall 3` equals `lieBallTwoSlice`. -/
theorem lieBallGraph_eq_lieBallTwoSlice {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hf : DifferentiableOn ℂ f (lieBall 2)) (hsub : lieBallGraph f ⊆ lieBall 3) :
    lieBallGraph f = lieBallTwoSlice := by
  have hf0 := eqOn_zero_of_lieBallGraph_subset_lieBall hf hsub
  rw [← lieBallGraph_zero]; ext z; simp only [mem_lieBallGraph_iff, Pi.zero_apply]
  exact ⟨fun ⟨hz, heq⟩ ↦ ⟨hz, heq.trans (hf0 hz)⟩, fun ⟨hz, heq⟩ ↦ ⟨hz, heq.trans (hf0 hz).symm⟩⟩

end BidiscShilovAndGraphs

/-! ### 4. Standard Coordinate Slices $L_k \times \{0\}^{n-k}$ and Ball Retracts in $L_{2n}$ -/

section SlicesAndHigherRetracts

/-- Standard coordinate slice $L_k \times \{0\}^{n-k} \subseteq L_n$ for $k \le n$. -/
def lieBallSlice (k n : ℕ) (h : k ≤ n) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | WithLp.toLp 2 (fun i : Fin k ↦ z.ofLp ⟨i.val, by omega⟩) ∈ lieBall k ∧
    ∀ j : Fin n, k ≤ j.val → z.ofLp j = 0}
lemma lieBallSlice_def (k n : ℕ) (h : k ≤ n) : lieBallSlice k n h =
    {z | WithLp.toLp 2 (fun i : Fin k ↦ z.ofLp ⟨i.val, by omega⟩) ∈ lieBall k ∧
      ∀ j : Fin n, k ≤ j.val → z.ofLp j = 0} := by rfl
@[simp, grind =] lemma mem_lieBallSlice_iff {k n : ℕ} {h : k ≤ n} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ lieBallSlice k n h ↔ WithLp.toLp 2 (fun i : Fin k ↦ z.ofLp ⟨i.val, by omega⟩) ∈ lieBall k ∧
      ∀ j : Fin n, k ≤ j.val → z.ofLp j = 0 := by rfl
/-- For $(k, n) = (2, 3)$, `lieBallSlice 2 3` equals `lieBallTwoSlice`. -/
@[simp] theorem lieBallSlice_two_three : lieBallSlice 2 3 (by omega) = lieBallTwoSlice := by
  ext z; rw [mem_lieBallSlice_iff, lieBallTwoSlice_def, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h 2 (by decide), fun hz2 j hj ↦ ?_⟩
  fin_cases j <;> simp_all
/-- Coordinate projection of `EuclideanSpace ℂ (Fin n)` onto its first $k$ coordinates. -/
noncomputable def lieBallSliceProj (k n : ℕ) (h : k ≤ n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (padCLM k n h).comp (truncateCLM k n h)
@[simp] lemma ofLp_lieBallSliceProj (k n : ℕ) (h : k ≤ n) (z : EuclideanSpace ℂ (Fin n))
    (j : Fin n) : (lieBallSliceProj k n h z).ofLp j = if j.val < k then z.ofLp j else 0 := by
  simp [lieBallSliceProj, padCLM, truncateCLM]
/-- `lieBallSliceProj k n h` is a continuous $\mathbb{C}$-linear retraction on `lieBall n`. -/
theorem isLinearRetractionOn_lieBallSliceProj (k n : ℕ) (h : k ≤ n) :
    IsLinearRetractionOn (lieBall n) (lieBallSliceProj k n h) := by
  refine ⟨fun z hz ↦ ?_, fun z _ ↦ ?_⟩
  · rw [mem_lieBall_iff_lieNorm] at hz ⊢
    change lieNorm (padCLM k n h (truncateCLM k n h z)) < 1
    rw [lieNorm_padCLM h]; exact (lieNorm_truncateCLM_le h z).trans_lt hz
  · change padCLM k n h (truncateCLM k n h (padCLM k n h (truncateCLM k n h z))) =
      padCLM k n h (truncateCLM k n h z); rw [truncateCLM_padCLM]
/-- The image of `lieBall n` under `lieBallSliceProj k n h` equals `lieBallSlice k n h`. -/
@[simp] theorem image_lieBallSliceProj (k n : ℕ) (h : k ≤ n) :
    lieBallSliceProj k n h '' lieBall n = lieBallSlice k n h := by
  ext z; refine ⟨?_, fun ⟨hzk, hzero⟩ ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩; rw [mem_lieBallSlice_iff]
    refine ⟨?_, fun j hj ↦ by simp [Nat.not_lt.mpr hj]⟩
    change truncateCLM k n h (padCLM k n h (truncateCLM k n h w)) ∈ lieBall k
    rw [truncateCLM_padCLM, mem_lieBall_iff_lieNorm]
    exact (lieNorm_truncateCLM_le h w).trans_lt (mem_lieBall_iff_lieNorm.mp hw)
  · have hz_eq : padCLM k n h (truncateCLM k n h z) = z := by
      ext j; change (lieBallSliceProj k n h z).ofLp j = z.ofLp j; rw [ofLp_lieBallSliceProj]
      split_ifs with hj; exacts [rfl, (hzero j (Nat.le_of_not_lt hj)).symm]
    exact ⟨z, (by rw [mem_lieBall_iff_lieNorm, ← hz_eq, lieNorm_padCLM h, ← mem_lieBall_iff_lieNorm]
                  exact hzk), hz_eq⟩
/-- Every coordinate slice $L_k \times \{0\}^{n-k}$ ($k \le n$) is a linear retract of $L_n$. -/
theorem isLinearRetractOn_lieBallSlice (k n : ℕ) (h : k ≤ n) :
    IsLinearRetractOn (lieBall n) (lieBallSlice k n h) :=
  ⟨lieBallSliceProj k n h, isLinearRetractionOn_lieBallSliceProj k n h,
    image_lieBallSliceProj k n h⟩
/-- Every coordinate slice $L_k \times \{0\}^{n-k}$ is a holomorphic retract of $L_n$. -/
theorem isHolomorphicRetract_lieBallSlice (k n : ℕ) (h : k ≤ n) :
    IsHolomorphicRetract (lieBall n) (lieBallSlice k n h) :=
  (isLinearRetractOn_lieBallSlice k n h).isHolomorphicRetract
/-- `lieBallSlice k n h` is biholomorphically equivalent to `lieBall k` for all $k \le n$. -/
theorem isBiholomorphicEquiv_lieBallSlice (k n : ℕ) (h : k ≤ n) :
    Complex.IsBiholomorphicEquiv (lieBallSlice k n h) (lieBall k) := by
  refine (Complex.IsBiholomorphicOn.of_inv (truncateCLM k n h).differentiable.differentiableOn
    (padCLM k n h).differentiable.differentiableOn (fun z (hz : z ∈ lieBallSlice k n h) ↦ hz.1)
    (fun w hw ↦ ?_) (fun z (hz : z ∈ lieBallSlice k n h) ↦ ?_)
    (fun w _ ↦ truncateCLM_padCLM h w)).isBiholomorphicEquiv
  · rw [mem_lieBallSlice_iff]
    have htr : (WithLp.toLp 2 (fun i : Fin k ↦ (padCLM k n h w).ofLp ⟨i.val, by omega⟩) :
        EuclideanSpace ℂ (Fin k)) = truncateCLM k n h (padCLM k n h w) := rfl
    refine ⟨htr.symm ▸ (truncateCLM_padCLM h w).symm ▸ hw, fun j hj ↦ ?_⟩
    dsimp [padCLM]; split_ifs with hlt <;> [omega; rfl]
  · ext j; dsimp [padCLM, truncateCLM]; split_ifs with hj
    exacts [rfl, (hz.2 j (Nat.le_of_not_lt hj)).symm]

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] {n : ℕ} (g : Fin (2 * n) → M) :
    ∑ j : Fin (2 * n), g j =
      ∑ k : Fin n, (g ⟨2 * k.val, by omega⟩ + g ⟨2 * k.val + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun j ↦ (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun j ↦ by ext; dsimp; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.sum_univ_two]; rfl
private lemma fin_mul_two_div {n : ℕ} (k : Fin n) :
    (⟨(2 * k.val) / 2, by omega⟩ : Fin n) = k ∧ (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin n) = k :=
  ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
private noncomputable def higherProjCLM (n : ℕ) :
    EuclideanSpace ℂ (Fin (2 * n)) →L[ℂ] EuclideanSpace ℂ (Fin n) := LinearMap.toContinuousLinearMap
  { toFun := fun z ↦ WithLp.toLp 2 fun k : Fin n ↦
      z.ofLp ⟨2 * k.val, by omega⟩ - Complex.I * z.ofLp ⟨2 * k.val + 1, by omega⟩
    map_add' := fun _ _ ↦ by ext k; dsimp; ring
    map_smul' := fun _ _ ↦ by ext k; dsimp; ring }
private noncomputable def higherEmbedCLM (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (2 * n)) := LinearMap.toContinuousLinearMap
  { toFun := fun u ↦ WithLp.toLp 2 fun j : Fin (2 * n) ↦
      if j.val % 2 = 0 then u.ofLp ⟨j.val / 2, by omega⟩ / 2
      else Complex.I * u.ofLp ⟨j.val / 2, by omega⟩ / 2
    map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> ring
    map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> ring }
private lemma ofLp_higherEmbedCLM_even {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    (higherEmbedCLM n u).ofLp ⟨2 * k.val, by omega⟩ = u.ofLp k / 2 := by
  dsimp [higherEmbedCLM]; rw [ite_eq_left (by omega), (fin_mul_two_div k).1]
private lemma ofLp_higherEmbedCLM_odd {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    (higherEmbedCLM n u).ofLp ⟨2 * k.val + 1, by omega⟩ = Complex.I * u.ofLp k / 2 := by
  dsimp [higherEmbedCLM]; rw [ite_eq_right (by omega), (fin_mul_two_div k).2]
private lemma higherProjCLM_higherEmbedCLM (n : ℕ) (u : EuclideanSpace ℂ (Fin n)) :
    higherProjCLM n (higherEmbedCLM n u) = u := by
  ext k; change (higherEmbedCLM n u).ofLp ⟨2 * k.val, by omega⟩ -
    Complex.I * (higherEmbedCLM n u).ofLp ⟨2 * k.val + 1, by omega⟩ = u.ofLp k
  rw [ofLp_higherEmbedCLM_even, ofLp_higherEmbedCLM_odd]
  linear_combination (-u.ofLp k / 2) * Complex.I_sq
private noncomputable def lieBallPairFlip (n : ℕ) :
    EuclideanSpace ℂ (Fin (2 * n)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun j : Fin (2 * n) ↦
        if hj : j.val % 2 = 0 then -Complex.I * z.ofLp ⟨j.val + 1, by omega⟩
        else Complex.I * z.ofLp ⟨j.val - 1, by omega⟩
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> ring }
private lemma ofLp_lieBallPairFlip_even {n : ℕ} (z : EuclideanSpace ℂ (Fin (2 * n))) (k : Fin n) :
    (lieBallPairFlip n z).ofLp ⟨2 * k.val, by omega⟩ =
      -Complex.I * z.ofLp ⟨2 * k.val + 1, by omega⟩ := by
  dsimp [lieBallPairFlip]; rw [dite_eq_left (by omega)]
private lemma ofLp_lieBallPairFlip_odd {n : ℕ} (z : EuclideanSpace ℂ (Fin (2 * n))) (k : Fin n) :
    (lieBallPairFlip n z).ofLp ⟨2 * k.val + 1, by omega⟩ =
      Complex.I * z.ofLp ⟨2 * k.val, by omega⟩ := by
  dsimp [lieBallPairFlip]; rw [dite_eq_right (by omega)]

/-- Continuous $\mathbb{C}$-linear retraction $R : \mathbb{C}^{2n} \to \mathbb{C}^{2n}$ sending
each pair $(z_{2k}, z_{2k+1})$ to $((z_{2k} - i z_{2k+1}) / 2, (z_{2k+1} + i z_{2k}) / 2)$. -/
noncomputable def lieBallHigherRetraction (n : ℕ) :
    EuclideanSpace ℂ (Fin (2 * n)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * n)) :=
  (higherEmbedCLM n).comp (higherProjCLM n)
/-- Even-coordinate formula for `lieBallHigherRetraction`. -/
@[simp] theorem ofLp_lieBallHigherRetraction_even {n : ℕ} (z : EuclideanSpace ℂ (Fin (2 * n)))
    (k : Fin n) : (lieBallHigherRetraction n z).ofLp ⟨2 * k.val, by omega⟩ =
      (z.ofLp ⟨2 * k.val, by omega⟩ - Complex.I * z.ofLp ⟨2 * k.val + 1, by omega⟩) / 2 :=
  ofLp_higherEmbedCLM_even (higherProjCLM n z) k
/-- Odd-coordinate formula for `lieBallHigherRetraction`. -/
@[simp] theorem ofLp_lieBallHigherRetraction_odd {n : ℕ} (z : EuclideanSpace ℂ (Fin (2 * n)))
    (k : Fin n) : (lieBallHigherRetraction n z).ofLp ⟨2 * k.val + 1, by omega⟩ =
      (z.ofLp ⟨2 * k.val + 1, by omega⟩ + Complex.I * z.ofLp ⟨2 * k.val, by omega⟩) / 2 := by
  change (higherEmbedCLM n (higherProjCLM n z)).ofLp ⟨2 * k.val + 1, by omega⟩ = _
  rw [ofLp_higherEmbedCLM_odd]; dsimp [higherProjCLM]
  linear_combination (-z.ofLp ⟨2 * k.val + 1, by omega⟩ / 2) * Complex.I_sq
/-- `lieBallHigherRetraction n` is a $\mathbb{C}$-linear retraction on `lieBall (2 * n)`. -/
theorem isLinearRetractionOn_lieBallHigherRetraction (n : ℕ) :
    IsLinearRetractionOn (lieBall (2 * n)) (lieBallHigherRetraction n) := by
  have hflip_mem : ∀ z ∈ lieBall (2 * n), lieBallPairFlip n z ∈ lieBall (2 * n) := fun z hz ↦ by
    rw [mem_lieBall_iff] at hz ⊢
    have hn_sq : ‖lieBallPairFlip n z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_two_mul, sum_fin_two_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ofLp_lieBallPairFlip_even, ofLp_lieBallPairFlip_odd]
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]; ring
    have hq : complexQuadForm (lieBallPairFlip n z) = -complexQuadForm z := by
      rw [complexQuadForm_def, complexQuadForm_def, sum_fin_two_mul, sum_fin_two_mul,
        ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ofLp_lieBallPairFlip_even, ofLp_lieBallPairFlip_odd]
      linear_combination
        (z.ofLp ⟨2 * k.val, by omega⟩ ^ 2 + z.ofLp ⟨2 * k.val + 1, by omega⟩ ^ 2) * Complex.I_sq
    rwa [show ‖lieBallPairFlip n z‖ = ‖z‖ by
      nlinarith [norm_nonneg (lieBallPairFlip n z), norm_nonneg z], hq, norm_neg]
  have havg : ∀ z, lieBallHigherRetraction n z =
      (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • lieBallPairFlip n z := fun z ↦ by
    ext j; let k : Fin n := ⟨j.val / 2, by omega⟩
    by_cases hj : j.val % 2 = 0
    · rw [show j = ⟨2 * k.val, by omega⟩ from Fin.ext (by dsimp [k]; omega),
        PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ofLp_lieBallHigherRetraction_even,
        ofLp_lieBallPairFlip_even]; simp; ring
    · rw [show j = ⟨2 * k.val + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega),
        PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ofLp_lieBallHigherRetraction_odd,
        ofLp_lieBallPairFlip_odd]; simp; ring
  refine ⟨fun z hz ↦ havg z ▸ convex_lieBall (2 * n) hz (hflip_mem z hz)
    (by norm_num) (by norm_num) (by norm_num), fun z _ ↦ ?_⟩
  change higherEmbedCLM n (higherProjCLM n (higherEmbedCLM n (higherProjCLM n z))) =
    higherEmbedCLM n (higherProjCLM n z); rw [higherProjCLM_higherEmbedCLM]
/-- `lieBallHigherRetraction n '' lieBall (2 * n)` is a holomorphic retract of `lieBall (2 * n)`. -/
theorem isHolomorphicRetract_lieBallHigherRetraction (n : ℕ) :
    IsHolomorphicRetract (lieBall (2 * n)) (lieBallHigherRetraction n '' lieBall (2 * n)) :=
  IsLinearRetractOn.isHolomorphicRetract
    ⟨lieBallHigherRetraction n, isLinearRetractionOn_lieBallHigherRetraction n, rfl⟩
private lemma eq_higherEmbedCLM_of_pair_rel {n : ℕ} {w : EuclideanSpace ℂ (Fin (2 * n))}
    (hrel : ∀ k : Fin n,
      w.ofLp ⟨2 * k.val + 1, by omega⟩ = Complex.I * w.ofLp ⟨2 * k.val, by omega⟩) :
    higherEmbedCLM n (higherProjCLM n w) = w := by
  have hproj (k : Fin n) : (higherProjCLM n w).ofLp k = 2 * w.ofLp ⟨2 * k.val, by omega⟩ := by
    dsimp [higherProjCLM]; rw [hrel k]
    linear_combination (-w.ofLp ⟨2 * k.val, by omega⟩) * Complex.I_sq
  ext j; let k : Fin n := ⟨j.val / 2, by omega⟩
  by_cases hj : j.val % 2 = 0
  · rw [show j = ⟨2 * k.val, by omega⟩ from Fin.ext (by dsimp [k]; omega),
      ofLp_higherEmbedCLM_even, hproj k]; ring
  · rw [show j = ⟨2 * k.val + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega),
      ofLp_higherEmbedCLM_odd, hproj k, hrel k]; ring
/-- Explicit pair-relation characterization of `lieBallHigherRetraction n '' lieBall (2 * n)`. -/
theorem image_lieBallHigherRetraction_eq (n : ℕ) :
    lieBallHigherRetraction n '' lieBall (2 * n) =
      {w ∈ lieBall (2 * n) | ∀ k : Fin n,
        w.ofLp ⟨2 * k.val + 1, by omega⟩ = Complex.I * w.ofLp ⟨2 * k.val, by omega⟩} := by
  have hret := isLinearRetractionOn_lieBallHigherRetraction n
  ext w; refine ⟨?_, fun ⟨hw, hrel⟩ ↦ ⟨w, hw, eq_higherEmbedCLM_of_pair_rel hrel⟩⟩
  rintro ⟨z, hz, rfl⟩; refine ⟨hret.1 hz, fun k ↦ ?_⟩
  rw [ofLp_lieBallHigherRetraction_odd, ofLp_lieBallHigherRetraction_even]
  linear_combination (z.ofLp ⟨2 * k.val + 1, by omega⟩ / 2) * Complex.I_sq
/-- `lieBallHigherRetraction n '' lieBall (2 * n)` is biholomorphically equivalent to
`ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem isBiholomorphicEquiv_lieBallHigherRetraction_image_ball (n : ℕ) :
    Complex.IsBiholomorphicEquiv
      (lieBallHigherRetraction n '' lieBall (2 * n)) (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have hΨ_norm_sq (u : EuclideanSpace ℂ (Fin n)) : 2 * ‖higherEmbedCLM n u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [ofLp_higherEmbedCLM_even, ofLp_higherEmbedCLM_odd]
    simp only [norm_div, norm_mul, Complex.norm_I, one_mul, RCLike.norm_ofNat]; ring
  have hΨ_quad (u : EuclideanSpace ℂ (Fin n)) : complexQuadForm (higherEmbedCLM n u) = 0 := by
    rw [complexQuadForm_def, sum_fin_two_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ofLp_higherEmbedCLM_even, ofLp_higherEmbedCLM_odd]
    linear_combination ((u.ofLp k) ^ 2 / 4) * Complex.I_sq
  have hleft : LeftInvOn (higherEmbedCLM n) (higherProjCLM n)
      (lieBallHigherRetraction n '' lieBall (2 * n)) := fun w hw ↦
    eq_higherEmbedCLM_of_pair_rel ((image_lieBallHigherRetraction_eq n ▸ hw).2)
  refine (Complex.IsBiholomorphicOn.of_inv (higherProjCLM n).differentiable.differentiableOn
    (higherEmbedCLM n).differentiable.differentiableOn (fun w hw ↦ ?_) (fun u hu ↦ ?_) hleft
    (fun u _ ↦ higherProjCLM_higherEmbedCLM n u)).isBiholomorphicEquiv
  · have hw_eq := hleft hw
    have hw_lie : w ∈ lieBall (2 * n) := (image_lieBallHigherRetraction_eq n ▸ hw).1
    rw [mem_lieBall_iff] at hw_lie
    have hsq : ‖higherProjCLM n w‖ ^ 2 < 1 := by
      rw [← hΨ_norm_sq (higherProjCLM n w), hw_eq]
      have hq0 : complexQuadForm w = 0 := hw_eq ▸ hΨ_quad (higherProjCLM n w)
      rw [hq0, norm_zero] at hw_lie; linarith [hw_lie.2]
    exact mem_ball_zero_iff.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mp hsq)
  · rw [image_lieBallHigherRetraction_eq]
    have hu_sq : ‖u‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg u)).mpr (mem_ball_zero_iff.mp hu)
    have hΨ_sq : 2 * ‖higherEmbedCLM n u‖ ^ 2 < 1 := (hΨ_norm_sq u).trans_lt hu_sq
    refine ⟨⟨(sq_lt_one_iff₀ (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖higherEmbedCLM n u‖]),
      by rw [hΨ_quad u, norm_zero]; linarith⟩, fun k ↦ ?_⟩
    rw [ofLp_higherEmbedCLM_odd, ofLp_higherEmbedCLM_even]; ring
/-- In $L_4$, the ball retract `lieBallHigherRetraction 2 '' lieBall (2 * 2)` is not
biholomorphically equivalent to any coordinate slice $L_k \times \{0\}^{4-k}$ ($k \le 4$). -/
theorem not_isBiholomorphicEquiv_lieBallHigherRetraction_two_slice {k : ℕ} (hk : k ≤ 4) :
    ¬ Complex.IsBiholomorphicEquiv
      (lieBallHigherRetraction 2 '' lieBall (2 * 2)) (lieBallSlice k 4 hk) := by
  intro hequiv
  have hbk : Complex.IsBiholomorphicEquiv (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) (lieBall k) :=
    (isBiholomorphicEquiv_lieBallHigherRetraction_image_ball 2).symm.trans
      (hequiv.trans (isBiholomorphicEquiv_lieBallSlice k 4 hk))
  have hdim := hbk.finrank_eq isOpen_ball (isOpen_lieBall k) ⟨0, mem_ball_self zero_lt_one⟩
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hdim; subst hdim
  exact Complex.not_isBiholomorphicEquiv_euclidean_ball_pi_ball (by norm_num : 2 ≤ 2)
    (hbk.trans isBiholomorphicOn_lieBallTwoToBidisc.isBiholomorphicEquiv)

end SlicesAndHigherRetracts

end Papers.arxiv_2406_18396
