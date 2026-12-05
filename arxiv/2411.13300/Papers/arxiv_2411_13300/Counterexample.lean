module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Jasper Nalbach, Pierre
   Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew
   England, "On Projective Delineability", arXiv:2411.13300 (v1),
   https://arxiv.org/abs/2411.13300v1, DOI: https://doi.org/10.1109/SYNASC65383.2024.00015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13300.Delineability
public import Papers.arxiv_2411_13300.ResultantDiscriminant
public import TauCeti.Analysis.Analytic.Submanifold.Basic

import PaperLib.Analysis.Analytic.Submanifold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Counterexample without Simple Connectedness

Formalization of Proposition `prop:counter` (`proj-del.tex`,
Section 6) of Michel et al., *On Projective Delineability* (`arXiv:2411.13300v1`), showing that
global projective delineability fails without the simple connectedness hypothesis.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2411_13300.counterCircle`: the unit circle
  $S = \{(x_1, x_2) \in \mathbb{R}^2 \mid x_1^2 + x_2^2 - 1 = 0\}$.
- `Papers.arxiv_2411_13300.counterPoly`: the quartic polynomial
  $P(x_1, x_2; x_3) = (1 - x_1) x_3^4 + 4 x_2 x_3^3 + (2 + 6 x_1) x_3^2 - 4 x_2 x_3 + (1 - x_1)$.
- `Papers.arxiv_2411_13300.isAnalyticSubmanifold_counterCircle`,
  `Papers.arxiv_2411_13300.isConnected_counterCircle`: $S$ is a connected $1$-dimensional
  analytic submanifold of $\mathbb{R}^2$.
- `Papers.arxiv_2411_13300.evalAt_counterPoly_ne_zero`,
  `Papers.arxiv_2411_13300.discrDeg_counterPoly_ne_zero`,
  `Papers.arxiv_2411_13300.orderAt_discrDeg_counterPoly`: $P$ never nullifies and
  $\mathrm{Disc}_{x_3}^4(P)$ is nonzero with constant order $2$ on $S$.
- `Papers.arxiv_2411_13300.homogenize_counterPoly_cos_sin`,
  `Papers.arxiv_2411_13300.eval_homogenize_counterPoly_cos_sin`,
  `Papers.arxiv_2411_13300.counterUpsilon`,
  `Papers.arxiv_2411_13300.range_counterUpsilon`,
  `Papers.arxiv_2411_13300.isConnected_zeroSetProj_counterPoly`: factorization of $H^4(P)$ over
  $S$ and connectedness of $Z_{\mathbb{RP}^1}(P, S)$.
- `Papers.arxiv_2411_13300.not_isProjDelineable_counterPoly`,
  `Papers.arxiv_2411_13300.proposition_counterexample`: non-delineability and Proposition
  `prop:counter`.

## Source correspondence

- `proj-del.tex`, Section 6 (lines 235–265):
  `counterCircle`, `counterPoly`, `counterUpsilon`, `proposition_counterexample`.

## Formalization Notes

None.
-/

public section

open Polynomial Projectivization Set Topology
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_13300

/-! ### The unit circle and counterexample quartic -/

/-- The unit circle $S = \{(x_1, x_2) \in \mathbb{R}^2 \mid x_1^2 + x_2^2 - 1 = 0\}$
(`proj-del.tex`, Section 6, Proposition `prop:counter`). -/
def counterCircle : Set (Fin 2 → ℝ) :=
  {x | x 0 ^ 2 + x 1 ^ 2 - 1 = 0}

lemma counterCircle_def :
    counterCircle = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 - 1 = 0} := by rfl

@[simp]
lemma mem_counterCircle_iff {x : Fin 2 → ℝ} :
    x ∈ counterCircle ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [counterCircle_def, mem_ofPred_eq, sub_eq_zero]

/-- The quartic polynomial
$P(x_1, x_2; x_3) = (1 - x_1) x_3^4 + 4 x_2 x_3^3 + (2 + 6 x_1) x_3^2 - 4 x_2 x_3 + (1 - x_1)$
in $\mathbb{R}[x_1, x_2; x_3]$ (`proj-del.tex`, Section 6, Proposition `prop:counter`). -/
noncomputable def counterPoly : PolyMv 2 :=
  Polynomial.C (1 - MvPolynomial.X (0 : Fin 2)) * Polynomial.X ^ 4 +
    Polynomial.C (4 * MvPolynomial.X 1) * Polynomial.X ^ 3 +
    Polynomial.C (2 + 6 * MvPolynomial.X 0) * Polynomial.X ^ 2 -
    Polynomial.C (4 * MvPolynomial.X 1) * Polynomial.X +
    Polynomial.C (1 - MvPolynomial.X 0)

lemma counterPoly_def :
    counterPoly =
      Polynomial.C (1 - MvPolynomial.X (0 : Fin 2)) * Polynomial.X ^ 4 +
        Polynomial.C (4 * MvPolynomial.X 1) * Polynomial.X ^ 3 +
        Polynomial.C (2 + 6 * MvPolynomial.X 0) * Polynomial.X ^ 2 -
        Polynomial.C (4 * MvPolynomial.X 1) * Polynomial.X +
        Polynomial.C (1 - MvPolynomial.X 0) := by rfl

private lemma counterPoly_coeff_zero :
    counterPoly.coeff 0 = 1 - MvPolynomial.X (0 : Fin 2) := by
  simp only [counterPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private lemma counterPoly_coeff_one :
    counterPoly.coeff 1 = -(4 * MvPolynomial.X (1 : Fin 2)) := by
  simp only [counterPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private lemma counterPoly_coeff_two :
    counterPoly.coeff 2 = 2 + 6 * MvPolynomial.X (0 : Fin 2) := by
  simp only [counterPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private lemma counterPoly_coeff_three :
    counterPoly.coeff 3 = 4 * MvPolynomial.X (1 : Fin 2) := by
  simp only [counterPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private lemma counterPoly_coeff_four :
    counterPoly.coeff 4 = 1 - MvPolynomial.X (0 : Fin 2) := by
  simp only [counterPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private lemma counterPoly_coeff_of_gt_four {k : ℕ} (hk : 4 < k) :
    counterPoly.coeff k = 0 := by
  rw [counterPoly_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have h4 : k ≠ 4 := by omega
  have h3 : k ≠ 3 := by omega
  have h2 : k ≠ 2 := by omega
  have h1 : k ≠ 1 := by omega
  have h0 : k ≠ 0 := by omega
  simp [h4, h3, h2, h1, h0]

/-- The polynomial `counterPoly` has degree $4$ in $x_3$. -/
lemma counterPoly_natDegree : counterPoly.natDegree = 4 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ counterPoly_coeff_of_gt_four hk) ?_
  rw [counterPoly_coeff_four]
  intro h0
  have hev := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℝ)) h0
  simp at hev

/-! ### Submanifold structure and connectedness of `counterCircle` -/

/-- The unit circle `counterCircle` is a $1$-dimensional real analytic submanifold of
$\mathbb{R}^2$. -/
theorem isAnalyticSubmanifold_counterCircle :
    TauCeti.IsAnalyticSubmanifold 1 counterCircle := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  let diag1 : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ
  let F : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x ↦ diag1 (p0 x ^ 2 + p1 x ^ 2)
  let c : Fin 1 → ℝ := fun _ ↦ 1
  have hset : counterCircle = {x ∈ (Set.univ : Set (Fin 2 → ℝ)) | F x = c} := by
    ext x
    simp only [mem_counterCircle_iff, mem_ofPred_eq, mem_univ, true_and, F, diag1, p0, p1, c,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply,
      funext_iff, Fin.forall_fin_one]
  rw [hset]
  have hF : AnalyticOnNhd ℝ F Set.univ :=
    (diag1.analyticOnNhd Set.univ).comp
      (((p0.analyticOnNhd Set.univ).pow 2).add ((p1.analyticOnNhd Set.univ).pow 2))
      (Set.mapsTo_univ _ _)
  have hne : {x ∈ (Set.univ : Set (Fin 2 → ℝ)) | F x = c}.Nonempty := by
    refine ⟨![1, 0], mem_univ _, ?_⟩
    ext i
    simp [F, diag1, p0, p1, c]
  have hsurj : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), F x = c →
      Function.Surjective (fderiv ℝ F x) := by
    intro x _ hFx y
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by simpa [F, diag1, p0, p1, c] using congrFun hFx 0
    have hd0 := (p0.hasFDerivAt (x := x)).pow 2
    have hd1 := (p1.hasFDerivAt (x := x)).pow 2
    have hL : HasFDerivAt F _ x :=
      (diag1.hasFDerivAt (x := p0 x ^ 2 + p1 x ^ 2)).comp x (hd0.add hd1)
    refine ⟨![x 0 * (y 0 / 2), x 1 * (y 0 / 2)], ?_⟩
    rw [hL.fderiv]
    ext i
    fin_cases i
    simp only [diag1, p0, p1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.id_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc
      2 * x 0 * (x 0 * (y 0 / 2)) + 2 * x 1 * (x 1 * (y 0 / 2)) =
          (x 0 ^ 2 + x 1 ^ 2) * y 0 := by ring
      _ = y 0 := by rw [hxsq, one_mul]
  exact TauCeti.isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv
    (hk := by decide) isOpen_univ hF hne hsurj

/-- Every point of `counterCircle` is of the form $(\cos t, \sin t)$ for some $t \in \mathbb{R}$. -/
lemma exists_cos_sin_of_mem_counterCircle {x : Fin 2 → ℝ} (hx : x ∈ counterCircle) :
    ∃ t : ℝ, x = ![Real.cos t, Real.sin t] := by
  have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := mem_counterCircle_iff.1 hx
  have hlo : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
  have hhi : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
  let θ : ℝ := Real.arccos (x 0)
  have hcos : Real.cos θ = x 0 := Real.cos_arccos hlo hhi
  have hsin_abs : Real.sin θ = |x 1| := by
    rw [Real.sin_arccos, show 1 - x 0 ^ 2 = x 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases h1 : 0 ≤ x 1
  · refine ⟨θ, ?_⟩
    ext i
    fin_cases i
    · change x 0 = Real.cos θ
      exact hcos.symm
    · change x 1 = Real.sin θ
      rw [hsin_abs, abs_of_nonneg h1]
  · push Not at h1
    refine ⟨-θ, ?_⟩
    ext i
    fin_cases i
    · change x 0 = Real.cos (-θ)
      rw [Real.cos_neg, hcos]
    · change x 1 = Real.sin (-θ)
      rw [Real.sin_neg, hsin_abs, abs_of_neg h1, neg_neg]

private lemma range_cos_sin_eq_counterCircle :
    Set.range (fun t : ℝ ↦ (![Real.cos t, Real.sin t] : Fin 2 → ℝ)) = counterCircle := by
  ext x
  simp only [mem_range, mem_counterCircle_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    simp [Real.cos_sq_add_sin_sq]
  · obtain ⟨t, ht⟩ := exists_cos_sin_of_mem_counterCircle (mem_counterCircle_iff.2 hx)
    exact ⟨t, ht.symm⟩

/-- The unit circle `counterCircle` is connected. -/
theorem isConnected_counterCircle : IsConnected counterCircle := by
  rw [← range_cos_sin_eq_counterCircle]
  refine isConnected_range (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-! ### Non-nullification and discriminant order-invariance -/

/-- The polynomial `counterPoly` never nullifies at any point of $\mathbb{R}^2$. -/
lemma evalAt_counterPoly_ne_zero (x : Fin 2 → ℝ) : evalAt x counterPoly ≠ 0 := by
  intro h0
  have hc4 : (evalAt x counterPoly).coeff 4 = 0 := by rw [h0, Polynomial.coeff_zero]
  have hc2 : (evalAt x counterPoly).coeff 2 = 0 := by rw [h0, Polynomial.coeff_zero]
  rw [coeff_evalAt, counterPoly_coeff_four] at hc4
  rw [coeff_evalAt, counterPoly_coeff_two] at hc2
  simp at hc4 hc2
  linarith

/-- Explicit factorization of $\mathrm{Disc}_{x_3}^4(P)$ for `counterPoly`. -/
lemma discrDeg_counterPoly_eq :
    discrDeg 4 counterPoly =
      (2 : MvPoly 2) ^ 14 * (-1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ 2 *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) :=
  discrDeg_four_counterexample

/-- The quartic discriminant $\mathrm{Disc}_{x_3}^4(P)$ of `counterPoly` is nonzero. -/
lemma discrDeg_counterPoly_ne_zero : discrDeg 4 counterPoly ≠ 0 := by
  rw [discrDeg_counterPoly_eq]
  intro h0
  have hev := congrArg (MvPolynomial.eval (![2, 0] : Fin 2 → ℝ)) h0
  simp at hev
  norm_num at hev

/-- On the unit circle `counterCircle`, $\mathrm{Disc}_{x_3}^4(P)$ has constant vanishing order
$2$. -/
theorem orderAt_discrDeg_counterPoly {x : Fin 2 → ℝ} (hx : x ∈ counterCircle) :
    (discrDeg 4 counterPoly).orderAt x = 2 := by
  have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := mem_counterCircle_iff.1 hx
  let q : MvPoly 2 := -1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  have h2 : (2 : MvPoly 2).orderAt x = 0 := by
    rw [MvPolynomial.orderAt_eq_zero_iff]
    simp
  have hsum : (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 : MvPoly 2).orderAt x = 0 := by
    rw [MvPolynomial.orderAt_eq_zero_iff]
    simp [hxsq]
  have hq_eval : MvPolynomial.eval x q = 0 := by
    simp only [q, map_add, map_neg, map_one, map_pow, MvPolynomial.eval_X]
    linarith
  have hq_pderiv0 : MvPolynomial.eval x (MvPolynomial.pderiv 0 q) = 2 * x 0 := by
    simp [q, MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  have hq_pderiv1 : MvPolynomial.eval x (MvPolynomial.pderiv 1 q) = 2 * x 1 := by
    simp [q, MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  have hq : q.orderAt x = 1 := by
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := by
        intro h1
        rw [hx0, h1] at hxsq
        norm_num at hxsq
      exact MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hq_eval (i := 1)
        (by rw [hq_pderiv1]; exact mul_ne_zero (by norm_num) hx1)
    · exact MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hq_eval (i := 0)
        (by rw [hq_pderiv0]; exact mul_ne_zero (by norm_num) hx0)
  rw [discrDeg_counterPoly_eq, MvPolynomial.orderAt_mul, MvPolynomial.orderAt_mul,
    MvPolynomial.orderAt_pow, MvPolynomial.orderAt_pow, h2, hq, hsum]
  simp

/-! ### Factorization over `counterCircle`, connectedness of $Z_{\mathbb{RP}^1}(P, S)$, and
non-delineability -/

/-- Exact binary-form factorization of $H^4(E_{(\cos t, \sin t)}(P))$ over the unit circle
(`proj-del.tex`, Section 6, lines 251–255). -/
lemma homogenize_counterPoly_cos_sin (t : ℝ) :
    homogenize 4 (evalAt ![Real.cos t, Real.sin t] counterPoly) =
      MvPolynomial.C 8 *
        (MvPolynomial.C (Real.cos (t / 4)) * MvPolynomial.X 0 -
          MvPolynomial.C (Real.sin (t / 4)) * MvPolynomial.X 1) ^ 2 *
        (MvPolynomial.C (Real.sin (t / 4)) * MvPolynomial.X 0 +
          MvPolynomial.C (Real.cos (t / 4)) * MvPolynomial.X 1) ^ 2 := by
  set c : ℝ := Real.cos (t / 4)
  set s : ℝ := Real.sin (t / 4)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / 4)
  have hcos2 : Real.cos (t / 2) = c ^ 2 - s ^ 2 := by
    rw [show t / 2 = 2 * (t / 4) by ring, Real.cos_two_mul']
  have hsin2 : Real.sin (t / 2) = 2 * s * c := by
    rw [show t / 2 = 2 * (t / 4) by ring, Real.sin_two_mul]
  have hcos : Real.cos t = (c ^ 2 - s ^ 2) ^ 2 - (2 * s * c) ^ 2 := by
    rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul', hcos2, hsin2]
  have hsin : Real.sin t = 2 * (2 * s * c) * (c ^ 2 - s ^ 2) := by
    rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul, hcos2, hsin2]
  have h1 : 1 - Real.cos t = 8 * c ^ 2 * s ^ 2 := by
    rw [hcos]
    linear_combination -(c ^ 2 + s ^ 2 + 1) * hcs
  have h2 : 2 + 6 * Real.cos t = 8 * ((c ^ 2 - s ^ 2) ^ 2 - 2 * c ^ 2 * s ^ 2) := by
    rw [hcos]
    linear_combination -2 * (c ^ 2 + s ^ 2 + 1) * hcs
  have h1C : (1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C (Real.cos t) =
      MvPolynomial.C (8 * c ^ 2 * s ^ 2) := by
    rw [← h1]
    simp
  have h2C : (2 : MvPolynomial (Fin 2) ℝ) + 6 * MvPolynomial.C (Real.cos t) =
      MvPolynomial.C (8 * ((c ^ 2 - s ^ 2) ^ 2 - 2 * c ^ 2 * s ^ 2)) := by
    rw [← h2]
    simp [map_ofNat]
  rw [homogenize_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    coeff_evalAt, counterPoly_coeff_zero, counterPoly_coeff_one, counterPoly_coeff_two,
    counterPoly_coeff_three, counterPoly_coeff_four]
  simp only [map_sub, map_add, map_neg, map_mul, map_one, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub, pow_zero, pow_one, mul_one]
  rw [h1C, h2C, hsin]
  simp only [map_mul, map_sub, map_pow, map_ofNat]
  ring

/-- Evaluated form of `homogenize_counterPoly_cos_sin` at $(x_3, y) \in \mathbb{R}^2$. -/
lemma eval_homogenize_counterPoly_cos_sin (t x₃ y : ℝ) :
    MvPolynomial.eval ![x₃, y] (homogenize 4 (evalAt ![Real.cos t, Real.sin t] counterPoly)) =
      8 * (Real.cos (t / 4) * x₃ - Real.sin (t / 4) * y) ^ 2 *
        (Real.sin (t / 4) * x₃ + Real.cos (t / 4) * y) ^ 2 := by
  rw [homogenize_counterPoly_cos_sin]
  simp

/-- The vector $(\sin \theta, \cos \theta) \in \mathbb{R}^2$ is nonzero for every
$\theta \in \mathbb{R}$. -/
lemma sin_cos_vec_ne_zero (θ : ℝ) : (![Real.sin θ, Real.cos θ] : Fin 2 → ℝ) ≠ 0 := by
  rw [vec2_ne_zero_iff]
  by_contra h
  push Not at h
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [h.1, h.2] at h1
  norm_num at h1

/-- The continuous surjection $\Upsilon : \mathbb{R} \to \mathbb{R}^2 \times \mathbb{RP}^1$,
$t \mapsto ((\cos t, \sin t), (\sin(t/4) : \cos(t/4)))$, onto $Z_{\mathbb{RP}^1}(P, S)$
(`proj-del.tex`, Section 6, Proposition `prop:counter`). -/
noncomputable def counterUpsilon (t : ℝ) : (Fin 2 → ℝ) × RP1 :=
  (![Real.cos t, Real.sin t],
    Projectivization.mk ℝ ![Real.sin (t / 4), Real.cos (t / 4)] (sin_cos_vec_ne_zero (t / 4)))

lemma counterUpsilon_def (t : ℝ) :
    counterUpsilon t =
      (![Real.cos t, Real.sin t],
        Projectivization.mk ℝ ![Real.sin (t / 4), Real.cos (t / 4)]
          (sin_cos_vec_ne_zero (t / 4))) := by rfl

@[simp]
lemma counterUpsilon_fst (t : ℝ) : (counterUpsilon t).1 = ![Real.cos t, Real.sin t] := by rfl

@[simp]
lemma counterUpsilon_snd (t : ℝ) :
    (counterUpsilon t).2 =
      Projectivization.mk ℝ ![Real.sin (t / 4), Real.cos (t / 4)]
        (sin_cos_vec_ne_zero (t / 4)) := by rfl

/-- The parametrization `counterUpsilon` is continuous. -/
lemma continuous_counterUpsilon : Continuous counterUpsilon := by
  have h1 : Continuous (fun t : ℝ ↦ (![Real.cos t, Real.sin t] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have h2vec : Continuous (fun t : ℝ ↦ (![Real.sin (t / 4), Real.cos (t / 4)] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Real.continuous_sin.comp (continuous_id.div_const 4)
    · exact Real.continuous_cos.comp (continuous_id.div_const 4)
  have h2 : Continuous (fun t : ℝ ↦
      Projectivization.mk ℝ ![Real.sin (t / 4), Real.cos (t / 4)]
        (sin_cos_vec_ne_zero (t / 4))) :=
    Projectivization.continuous_mk'.comp (h2vec.subtype_mk fun t ↦ sin_cos_vec_ne_zero (t / 4))
  exact h1.prodMk h2

private lemma isProjRootPoly_counterPoly_cos_sin_iff (t : ℝ) (p : RP1) :
    IsProjRootPoly 4 (evalAt ![Real.cos t, Real.sin t] counterPoly) p ↔
      p = (counterUpsilon t).2 ∨ p = (counterUpsilon (t + 2 * Real.pi)).2 := by
  induction p using Projectivization.ind with
  | h v hv =>
    have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [isProjRootPoly_def, isProjRoot_mk_iff (isHomogeneous_homogenize 4 _)]
    conv_lhs => rw [hv_eq]
    rw [eval_homogenize_counterPoly_cos_sin]
    have h8 : (8 : ℝ) ≠ 0 := by norm_num
    simp only [mul_eq_zero, h8, false_or, sq_eq_zero_iff]
    set c : ℝ := Real.cos (t / 4)
    set s : ℝ := Real.sin (t / 4)
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / 4)
    have hsin_shift : Real.sin ((t + 2 * Real.pi) / 4) = c := by
      rw [show (t + 2 * Real.pi) / 4 = t / 4 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    have hcos_shift : Real.cos ((t + 2 * Real.pi) / 4) = -s := by
      rw [show (t + 2 * Real.pi) / 4 = t / 4 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    refine or_congr ?_ ?_
    · rw [counterUpsilon_snd, Projectivization.mk_eq_mk_iff']
      constructor
      · intro h0
        refine ⟨s * v 0 + c * v 1, ?_⟩
        ext i
        fin_cases i
        · change (s * v 0 + c * v 1) * s = v 0
          linear_combination v 0 * hcs - c * h0
        · change (s * v 0 + c * v 1) * c = v 1
          linear_combination v 1 * hcs + s * h0
      · rintro ⟨a, ha⟩
        have h0 : a * s = v 0 := by simpa using congrFun ha 0
        have h1 : a * c = v 1 := by simpa using congrFun ha 1
        rw [← h0, ← h1]
        ring
    · rw [counterUpsilon_snd, Projectivization.mk_eq_mk_iff']
      constructor
      · intro h0
        refine ⟨c * v 0 - s * v 1, ?_⟩
        ext i
        fin_cases i
        · change (c * v 0 - s * v 1) * Real.sin ((t + 2 * Real.pi) / 4) = v 0
          rw [hsin_shift]
          linear_combination v 0 * hcs - s * h0
        · change (c * v 0 - s * v 1) * Real.cos ((t + 2 * Real.pi) / 4) = v 1
          rw [hcos_shift]
          linear_combination v 1 * hcs - c * h0
      · rintro ⟨a, ha⟩
        have h0 : a * c = v 0 := by simpa [hsin_shift] using congrFun ha 0
        have h1 : a * (-s) = v 1 := by simpa [hcos_shift] using congrFun ha 1
        rw [← h0, ← h1]
        ring

/-- The image of `counterUpsilon` is the entire projective zero locus
$Z_{\mathbb{RP}^1}(P, S)$. -/
theorem range_counterUpsilon :
    Set.range counterUpsilon = zeroSetProj counterPoly counterCircle := by
  ext ⟨x, p⟩
  rw [mem_range, mem_zeroSetProj_iff, counterPoly_natDegree]
  constructor
  · rintro ⟨t, ht⟩
    rw [Prod.ext_iff] at ht
    rcases ht with ⟨hxt, hpt⟩
    rw [← hxt, ← hpt, counterUpsilon_fst]
    refine ⟨mem_counterCircle_iff.2 (by simp [Real.cos_sq_add_sin_sq]), ?_⟩
    exact (isProjRootPoly_counterPoly_cos_sin_iff t _).2 (Or.inl rfl)
  · rintro ⟨hx, hroot⟩
    obtain ⟨t, rfl⟩ := exists_cos_sin_of_mem_counterCircle hx
    rcases (isProjRootPoly_counterPoly_cos_sin_iff t p).1 hroot with rfl | rfl
    · exact ⟨t, rfl⟩
    · refine ⟨t + 2 * Real.pi, Prod.ext ?_ rfl⟩
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The projective zero locus $Z_{\mathbb{RP}^1}(P, S)$ is connected. -/
theorem isConnected_zeroSetProj_counterPoly :
    IsConnected (zeroSetProj counterPoly counterCircle) := by
  rw [← range_counterUpsilon]
  exact isConnected_range continuous_counterUpsilon

private lemma isClosed_counterCircle : IsClosed counterCircle := by
  have hcont : Continuous (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2 - 1) :=
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sub continuous_const
  exact isClosed_singleton.preimage hcont

private lemma isClosed_graphOn_counterCircle (f : counterCircle → RP1) (hf : Continuous f) :
    IsClosed (graphOn counterCircle f) := by
  let e : counterCircle × RP1 → (Fin 2 → ℝ) × RP1 := Prod.map Subtype.val id
  have he : IsClosedEmbedding e :=
    isClosed_counterCircle.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id
  have hG : IsClosed {z : counterCircle × RP1 | z.2 = f z.1} :=
    isClosed_eq continuous_snd (hf.comp continuous_fst)
  have himg : e '' {z : counterCircle × RP1 | z.2 = f z.1} = graphOn counterCircle f := by
    ext ⟨x, p⟩
    simp only [mem_image, mem_ofPred_eq, Prod.exists, e, Prod.map_apply, id_eq, Prod.mk.injEq,
      mem_graphOn_iff]
    constructor
    · rintro ⟨⟨x', hx'⟩, p', hp', rfl, rfl⟩
      exact ⟨hx', hp'⟩
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x, hx⟩, p, hp, rfl, rfl⟩
  rw [← himg]
  exact he.isClosed_iff_image_isClosed.1 hG

/-- The polynomial `counterPoly` is not projectively delineable on `counterCircle`. -/
theorem not_isProjDelineable_counterPoly :
    ¬ IsProjDelineable counterPoly counterCircle := by
  rintro ⟨k, θ, _, hcont, hpw, hzero, _⟩
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hx₀ : x₀ ∈ counterCircle := by
    rw [mem_counterCircle_iff]
    simp [x₀]
  have h0_mem : (x₀, (counterUpsilon 0).2) ∈ zeroSetProj counterPoly counterCircle := by
    rw [← range_counterUpsilon]
    refine ⟨0, Prod.ext ?_ rfl⟩
    ext i
    fin_cases i <;> simp [x₀]
  have h1_mem : (x₀, (counterUpsilon (2 * Real.pi)).2) ∈ zeroSetProj counterPoly counterCircle := by
    rw [← range_counterUpsilon]
    refine ⟨2 * Real.pi, Prod.ext ?_ rfl⟩
    ext i
    fin_cases i <;> simp [x₀, Real.cos_two_pi, Real.sin_two_pi]
  have hne_pts : (counterUpsilon 0).2 ≠ (counterUpsilon (2 * Real.pi)).2 := by
    rw [counterUpsilon_snd, counterUpsilon_snd, Ne, Projectivization.mk_eq_mk_iff']
    rintro ⟨a, ha⟩
    have h1 := congrFun ha 1
    have hcos : Real.cos (2 * Real.pi / 4) = 0 := by
      rw [show (2 * Real.pi) / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    simp [hcos] at h1
  obtain ⟨i₀, _, hi₀⟩ := mem_iUnion.1 (hzero ▸ h0_mem)
  obtain ⟨i₁, _, hi₁⟩ := mem_iUnion.1 (hzero ▸ h1_mem)
  have hi₀₁ : i₀ ≠ i₁ := by
    rintro rfl
    exact hne_pts (hi₀.trans hi₁.symm)
  let Z : Set ((Fin 2 → ℝ) × RP1) := zeroSetProj counterPoly counterCircle
  let A : Set ((Fin 2 → ℝ) × RP1) := graphOn counterCircle (θ i₀)
  let B : Set ((Fin 2 → ℝ) × RP1) := ⋃ (j : Fin k) (_ : j ≠ i₀), graphOn counterCircle (θ j)
  have hA_closed : IsClosed A := isClosed_graphOn_counterCircle (θ i₀) (hcont i₀)
  have hB_closed : IsClosed B :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
      isClosed_graphOn_counterCircle (θ j) (hcont j)
  have hZ_sub : Z ⊆ A ∪ B := by
    intro z hz
    have hz' : z ∈ ⋃ i, graphOn counterCircle (θ i) := hzero ▸ hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz'
    by_cases hji : j = i₀
    · subst hji
      exact Or.inl hj
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  have hAB_disj : Z ∩ (A ∩ B) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨_, ⟨hx, h0⟩, hB⟩
    obtain ⟨j, hji, _, hj⟩ := mem_iUnion₂.1 hB
    exact hpw hji ⟨z.1, hx⟩ (hj.symm.trans h0)
  have hZA : (Z ∩ A).Nonempty := ⟨(x₀, (counterUpsilon 0).2), h0_mem, hx₀, hi₀⟩
  have hZB : (Z ∩ B).Nonempty :=
    ⟨(x₀, (counterUpsilon (2 * Real.pi)).2), h1_mem, mem_iUnion₂.2 ⟨i₁, hi₀₁.symm, hx₀, hi₁⟩⟩
  have hsep := isPreconnected_iff_subset_of_disjoint_closed.1
    isConnected_zeroSetProj_counterPoly.isPreconnected A B hA_closed hB_closed hZ_sub hAB_disj
  rcases hsep with hsubA | hsubB
  · obtain ⟨z, hzZ, hzB⟩ := hZB
    exact Set.eq_empty_iff_forall_notMem.1 hAB_disj z ⟨hzZ, hsubA hzZ, hzB⟩
  · obtain ⟨z, hzZ, hzA⟩ := hZA
    exact Set.eq_empty_iff_forall_notMem.1 hAB_disj z ⟨hzZ, hzA, hsubB hzZ⟩

/-- Proposition `prop:counter` (`proj-del.tex`, Section 6): there exist a connected analytic
submanifold $S \subseteq \mathbb{R}^2$ and $P \in \mathbb{R}[x_1, x_2; x_3]$ of degree $4$
in $x_3$ such that $P$ never nullifies on $S$, $\mathrm{Disc}_{x_3}^4(P)$ is nonzero and
order-invariant on $S$, yet $P$ is not projectively delineable on $S$. -/
theorem proposition_counterexample :
    ∃ (d : ℕ) (S : Set (Fin 2 → ℝ)) (P : PolyMv 2),
      TauCeti.IsAnalyticSubmanifold d S ∧ IsConnected S ∧ P.natDegree = 4 ∧
      (∀ x ∈ S, evalAt x P ≠ 0) ∧
      discrDeg 4 P ≠ 0 ∧
      (∀ x ∈ S, ∀ y ∈ S, (discrDeg 4 P).orderAt x = (discrDeg 4 P).orderAt y) ∧
      ¬ IsProjDelineable P S :=
  ⟨1, counterCircle, counterPoly,
    isAnalyticSubmanifold_counterCircle,
    isConnected_counterCircle,
    counterPoly_natDegree,
    fun x _ ↦ evalAt_counterPoly_ne_zero x,
    discrDeg_counterPoly_ne_zero,
    fun _ hx _ hy ↦ (orderAt_discrDeg_counterPoly hx).trans (orderAt_discrDeg_counterPoly hy).symm,
    not_isProjDelineable_counterPoly⟩

end Papers.arxiv_2411_13300
