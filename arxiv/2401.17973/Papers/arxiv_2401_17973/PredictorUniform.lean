module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.PathTrackingContraction
public import Papers.arxiv_2401_17973.TaylorModels

import Mathlib.Data.Fintype.BigOperators

/-!
# Exact Interval Continuity and Taylor-Model Midpoint Convergence

Formalizes uniform Lipschitz bounds on exact interval evaluation (`vecBoxDist_exactEvalBox_le`,
`exactEvalBox_norm_bound`), uniform `(T, x)` continuity of `exactAlgoMBox`
(`vecBoxDist_exactAlgoMBox_le`), and uniform `O(|J| + u)` width and midpoint-drift estimates for
`evalVecBoxTM` (`vecBoxWidth_and_mid_evalVecBoxTM_le`), used in `Predictors.lean` to prove
termination of Algorithm 4 (`thm_track_fast`).

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section ExactEvalLipschitz

private lemma le_of_forall_pos_lt_one_add {a b C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ℝ, 0 < u → u < 1 → a ≤ b + C * u) : a ≤ b := by
  by_contra hlt
  set δ := a - b
  have hδ : 0 < δ := sub_pos.mpr (lt_of_not_ge hlt)
  set u : ℝ := min (1 / 2) (δ / (2 * (C + 1)))
  have hu0 : 0 < u := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hu1 : u < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hu_le : u ≤ δ / (2 * (C + 1)) := min_le_right _ _
  have hCu : C * u ≤ δ / 2 := by
    calc C * u ≤ C * (δ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hu_le hC
      _ ≤ (C + 1) * (δ / (2 * (C + 1))) := by
          gcongr; linarith
      _ = δ / 2 := by field_simp
  have hbad := h u hu0 hu1
  linarith

/-- Exact interval evaluation `exactEvalBox C` is Lipschitz on bounded boxes `vecBoxNorm ≤ R₀`.
-/
theorem vecBoxDist_exactEvalBox_le {n m : ℕ} (C : ArithCircuit n m) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ L ≥ 0, ∀ {X Y : Fin n → ComplexRectInterval},
      vecBoxNorm X ≤ R₀ → vecBoxNorm Y ≤ R₀ →
        vecBoxDist (exactEvalBox C X) (exactEvalBox C Y) ≤ L * vecBoxDist X Y := by
  obtain ⟨L₁, hL₁, hd₁⟩ := vecBoxDist_evalBox_exactEvalBox_le C rationalExactModel hR₀
  obtain ⟨L₂, hL₂, hlip⟩ := C.evalBox_lipschitz_on_bounded rationalExactModel hR₀
  refine ⟨L₂, hL₂, fun {X Y} hX hY ↦ le_of_forall_pos_lt_one_add (by positivity : 0 ≤ 2 * L₁ + L₂)
      fun u hu0 hu1 ↦ ?_⟩
  have hX_self : vecBoxDist X X = 0 :=
    le_antisymm ((vecBoxDist_le_iff le_rfl).mpr fun i ↦ by simp [realIntervalDist_def])
      (vecBoxDist_nonneg X X)
  have hY_self : vecBoxDist Y Y = 0 :=
    le_antisymm ((vecBoxDist_le_iff le_rfl).mpr fun i ↦ by simp [realIntervalDist_def])
      (vecBoxDist_nonneg Y Y)
  have h1 := hd₁ hu0 hu1 hX hX
  rw [hX_self, zero_add, vecBoxDist_comm] at h1
  have h2 := (hlip hu0 hu1 hX hY).2
  have h3 := hd₁ hu0 hu1 hY hY
  rw [hY_self, zero_add] at h3
  have ht1 := vecBoxDist_triangle (exactEvalBox C X)
    (C.evalBox rationalExactModel u hu0 hu1 X) (exactEvalBox C Y)
  have ht2 := vecBoxDist_triangle (C.evalBox rationalExactModel u hu0 hu1 X)
    (C.evalBox rationalExactModel u hu0 hu1 Y) (exactEvalBox C Y)
  linarith

/-- Uniform norm bound on `exactEvalBox C X` for bounded inputs `vecBoxNorm X ≤ R₀`. -/
theorem exactEvalBox_norm_bound {n m : ℕ} (C : ArithCircuit n m) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ M ≥ 0, ∀ {X : Fin n → ComplexRectInterval},
      vecBoxNorm X ≤ R₀ → vecBoxNorm (exactEvalBox C X) ≤ M := by
  obtain ⟨L, hL0, hL⟩ := vecBoxDist_exactEvalBox_le C hR₀
  let Y₀ : Fin n → ComplexRectInterval := fun _ ↦ ComplexRectInterval.singleton 0
  have hY₀ : vecBoxNorm Y₀ ≤ R₀ := by rw [vecBoxNorm_le_iff hR₀]; intro _; simp [Y₀, hR₀]
  refine ⟨vecBoxNorm (exactEvalBox C Y₀) + L * R₀,
    add_nonneg (vecBoxNorm_nonneg _) (mul_nonneg hL0 hR₀), fun {X} hX ↦ ?_⟩
  have hn_le : ∀ A B : Fin m → ComplexRectInterval,
      vecBoxNorm A ≤ vecBoxNorm B + vecBoxDist A B := fun A B ↦ by
    rw [vecBoxNorm_le_iff (add_nonneg (vecBoxNorm_nonneg B) (vecBoxDist_nonneg A B))]; intro i
    have hB := (vecBoxNorm_le_iff (vecBoxNorm_nonneg B)).mp le_rfl i
    have hd := (vecBoxDist_le_iff (vecBoxDist_nonneg A B)).mp le_rfl i
    have hri : ∀ P Q : RealInterval, P.abs.hi ≤ Q.abs.hi + realIntervalDist P Q := fun P Q ↦ by
      rw [RealInterval.abs_hi_eq_max_abs, realIntervalDist_def]
      exact max_le
        (by linarith [abs_sub_abs_le_abs_sub P.lo Q.lo, RealInterval.abs_le_of_mem Q.mem_lo,
          le_max_left |P.lo - Q.lo| |P.hi - Q.hi|])
        (by linarith [abs_sub_abs_le_abs_sub P.hi Q.hi, RealInterval.abs_le_of_mem Q.mem_hi,
          le_max_right |P.lo - Q.lo| |P.hi - Q.hi|])
    exact ⟨(hri _ _).trans (add_le_add hB.1 hd.1), (hri _ _).trans (add_le_add hB.2 hd.2)⟩
  have h1 := hL hX hY₀
  have hdistX : vecBoxDist X Y₀ = vecBoxNorm X := by
    refine le_antisymm
      ((vecBoxDist_le_iff (vecBoxNorm_nonneg X)).mpr fun i ↦ ?_)
      ((vecBoxNorm_le_iff (vecBoxDist_nonneg X Y₀)).mpr fun i ↦ ?_)
    · have hz := (vecBoxNorm_le_iff (vecBoxNorm_nonneg X)).mp le_rfl i
      simp only [Y₀, ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
        realIntervalDist_def, RealInterval.singleton_lo, RealInterval.singleton_hi,
        Complex.zero_re, Complex.zero_im, sub_zero, RealInterval.abs_hi_eq_max_abs] at hz ⊢
      exact hz
    · have hd := (vecBoxDist_le_iff (vecBoxDist_nonneg X Y₀)).mp le_rfl i
      simp only [Y₀, ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
        realIntervalDist_def, RealInterval.singleton_lo, RealInterval.singleton_hi,
        Complex.zero_re, Complex.zero_im, sub_zero, RealInterval.abs_hi_eq_max_abs] at hd ⊢
      exact hd
  rw [hdistX] at h1
  have hLR : L * vecBoxNorm X ≤ L * R₀ := mul_le_mul_of_nonneg_left hX hL0
  exact (hn_le _ _).trans (by linarith)

end ExactEvalLipschitz

section ExactAlgoMBoxContinuity

private lemma complexBoxNorm_exactAdd_le' {Z W : ComplexRectInterval} :
    complexBoxNorm (Z.add W) ≤ complexBoxNorm Z + complexBoxNorm W := by
  have hri : ∀ P Q : RealInterval, (P.add Q).abs.hi ≤ P.abs.hi + Q.abs.hi := fun P Q ↦ by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
    have hPl := RealInterval.abs_le_of_mem P.mem_lo
    have hPh := RealInterval.abs_le_of_mem P.mem_hi
    have hQl := RealInterval.abs_le_of_mem Q.mem_lo
    have hQh := RealInterval.abs_le_of_mem Q.mem_hi
    exact max_le ((abs_add_le _ _).trans (add_le_add hPl hQl))
      ((abs_add_le _ _).trans (add_le_add hPh hQh))
  rw [complexBoxNorm_def, ComplexRectInterval.add_re, ComplexRectInterval.add_im]
  exact max_le
    ((hri Z.re W.re).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((hri Z.im W.im).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

private lemma complexBoxDist_exactAdd_le {Z₁ Z₂ W₁ W₂ : ComplexRectInterval} :
    complexBoxDist (Z₁.add W₁) (Z₂.add W₂) ≤ complexBoxDist Z₁ Z₂ + complexBoxDist W₁ W₂ := by
  rw [complexBoxDist_def, ComplexRectInterval.add_re, ComplexRectInterval.add_re,
    ComplexRectInterval.add_im, ComplexRectInterval.add_im]
  exact max_le
    ((AdaptiveIntervalModel.realIntervalDist_exactAdd_le Z₁.re Z₂.re W₁.re W₂.re).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((AdaptiveIntervalModel.realIntervalDist_exactAdd_le Z₁.im Z₂.im W₁.im W₂.im).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

private lemma complexBoxDist_exactSub_le {Z₁ Z₂ W₁ W₂ : ComplexRectInterval} :
    complexBoxDist (Z₁.sub W₁) (Z₂.sub W₂) ≤ complexBoxDist Z₁ Z₂ + complexBoxDist W₁ W₂ := by
  have hsub : ∀ A B : ComplexRectInterval, A.sub B = A.add B.neg := fun A B ↦ by
    ext <;> simp [sub_eq_add_neg]
  have hneg : ∀ A B : ComplexRectInterval, complexBoxDist A.neg B.neg = complexBoxDist A B :=
    fun A B ↦ by
      simp only [complexBoxDist_def, realIntervalDist_def, ComplexRectInterval.neg_re,
        ComplexRectInterval.neg_im, RealInterval.neg_lo, RealInterval.neg_hi, neg_sub_neg,
        abs_sub_comm B.re.lo, abs_sub_comm B.im.lo, abs_sub_comm B.re.hi, abs_sub_comm B.im.hi,
        max_comm]
  rw [hsub Z₁ W₁, hsub Z₂ W₂]
  exact complexBoxDist_exactAdd_le.trans_eq (by rw [hneg])

private lemma realInterval_abs_hi_exactMul_le' {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) {I J : RealInterval}
    (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) : (I.mul J).abs.hi ≤ M₁ * M₂ := by
  have h1 := (RealInterval.abs_le_of_mem I.mem_lo).trans hI
  have h2 := (RealInterval.abs_le_of_mem I.mem_hi).trans hI
  have h3 := (RealInterval.abs_le_of_mem J.mem_lo).trans hJ
  have h4 := (RealInterval.abs_le_of_mem J.mem_hi).trans hJ
  have hp : ∀ a b, |a| ≤ M₁ → |b| ≤ M₂ → |a * b| ≤ M₁ * M₂ := fun a b ha hb ↦ by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hM₁
  have p1 := hp _ _ h1 h3; have p2 := hp _ _ h1 h4
  have p3 := hp _ _ h2 h3; have p4 := hp _ _ h2 h4
  rw [abs_le] at p1 p2 p3 p4
  rw [RealInterval.abs_hi_eq_max_abs, RealInterval.mul_lo, RealInterval.mul_hi]
  exact max_le (abs_le.mpr ⟨le_min (le_min p1.1 p2.1) (le_min p3.1 p4.1),
      (min_le_left _ _).trans ((min_le_left _ _).trans p1.2)⟩)
    (abs_le.mpr ⟨p1.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      max_le (max_le p1.2 p2.2) (max_le p3.2 p4.2)⟩)

private lemma complexBoxNorm_exactMul_le'' {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxNorm (Z.mul W) ≤ 2 * M₁ * M₂ := by
  have hsub {A B : RealInterval} (hA : A.abs.hi ≤ M₁ * M₂) (hB : B.abs.hi ≤ M₁ * M₂) :
      (A.sub B).abs.hi ≤ 2 * M₁ * M₂ := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.sub_lo, RealInterval.sub_hi]
    have hAl := (RealInterval.abs_le_of_mem A.mem_lo).trans hA
    have hAh := (RealInterval.abs_le_of_mem A.mem_hi).trans hA
    have hBl := (RealInterval.abs_le_of_mem B.mem_lo).trans hB
    have hBh := (RealInterval.abs_le_of_mem B.mem_hi).trans hB
    exact max_le ((abs_sub _ _).trans (by linarith)) ((abs_sub _ _).trans (by linarith))
  have hadd {A B : RealInterval} (hA : A.abs.hi ≤ M₁ * M₂) (hB : B.abs.hi ≤ M₁ * M₂) :
      (A.add B).abs.hi ≤ 2 * M₁ * M₂ := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
    have hAl := (RealInterval.abs_le_of_mem A.mem_lo).trans hA
    have hAh := (RealInterval.abs_le_of_mem A.mem_hi).trans hA
    have hBl := (RealInterval.abs_le_of_mem B.mem_lo).trans hB
    have hBh := (RealInterval.abs_le_of_mem B.mem_hi).trans hB
    exact max_le ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))
  rw [complexBoxNorm_def, ComplexRectInterval.mul_re, ComplexRectInterval.mul_im]
  exact max_le
    (hsub (realInterval_abs_hi_exactMul_le' hM₁ ((le_max_left _ _).trans hZ)
        ((le_max_left _ _).trans hW))
      (realInterval_abs_hi_exactMul_le' hM₁ ((le_max_right _ _).trans hZ)
        ((le_max_right _ _).trans hW)))
    (hadd (realInterval_abs_hi_exactMul_le' hM₁ ((le_max_left _ _).trans hZ)
        ((le_max_right _ _).trans hW))
      (realInterval_abs_hi_exactMul_le' hM₁ ((le_max_right _ _).trans hZ)
        ((le_max_left _ _).trans hW)))

private lemma complexBoxDist_exactMul_le {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {Z₁ Z₂ W₁ W₂ : ComplexRectInterval} (hZ₁ : complexBoxNorm Z₁ ≤ M₁)
    (hW₂ : complexBoxNorm W₂ ≤ M₂) :
    complexBoxDist (Z₁.mul W₁) (Z₂.mul W₂) ≤
      2 * M₁ * complexBoxDist W₁ W₂ + 2 * M₂ * complexBoxDist Z₁ Z₂ := by
  have hm (A₁ A₂ B₁ B₂ : RealInterval) (hA : A₁.abs.hi ≤ M₁) (hB : B₂.abs.hi ≤ M₂) :
      realIntervalDist (A₁.mul B₁) (A₂.mul B₂) ≤
        M₁ * realIntervalDist B₁ B₂ + M₂ * realIntervalDist A₁ A₂ :=
    AdaptiveIntervalModel.realIntervalDist_exactMul_le
      (fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hA)
      (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hB)
  have hrr := hm Z₁.re Z₂.re W₁.re W₂.re ((le_max_left _ _).trans hZ₁) ((le_max_left _ _).trans hW₂)
  have hii := hm Z₁.im Z₂.im W₁.im W₂.im ((le_max_right _ _).trans hZ₁)
    ((le_max_right _ _).trans hW₂)
  have hri := hm Z₁.re Z₂.re W₁.im W₂.im ((le_max_left _ _).trans hZ₁)
    ((le_max_right _ _).trans hW₂)
  have hir := hm Z₁.im Z₂.im W₁.re W₂.re ((le_max_right _ _).trans hZ₁)
    ((le_max_left _ _).trans hW₂)
  have hsub {A₁ A₂ B₁ B₂ : RealInterval} :
      realIntervalDist (A₁.sub B₁) (A₂.sub B₂) ≤
        realIntervalDist A₁ A₂ + realIntervalDist B₁ B₂ := by
    have hs : ∀ A B : RealInterval, A.sub B = A.add B.neg := fun A B ↦ by
      ext <;> simp [sub_eq_add_neg]
    have hn : ∀ A B : RealInterval, realIntervalDist A.neg B.neg = realIntervalDist A B :=
      fun A B ↦ by
        rw [realIntervalDist_def, realIntervalDist_def, RealInterval.neg_lo, RealInterval.neg_hi,
          RealInterval.neg_lo, RealInterval.neg_hi, neg_sub_neg, neg_sub_neg, abs_sub_comm,
          abs_sub_comm B.lo, max_comm]
    rw [hs A₁ B₁, hs A₂ B₂]
    exact (AdaptiveIntervalModel.realIntervalDist_exactAdd_le _ _ _ _).trans_eq (by rw [hn])
  have hZd_r := le_max_left (realIntervalDist Z₁.re Z₂.re) (realIntervalDist Z₁.im Z₂.im)
  have hZd_i := le_max_right (realIntervalDist Z₁.re Z₂.re) (realIntervalDist Z₁.im Z₂.im)
  have hWd_r := le_max_left (realIntervalDist W₁.re W₂.re) (realIntervalDist W₁.im W₂.im)
  have hWd_i := le_max_right (realIntervalDist W₁.re W₂.re) (realIntervalDist W₁.im W₂.im)
  rw [← complexBoxDist_def] at hZd_r hZd_i hWd_r hWd_i
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hWd_r hM₁) (mul_le_mul_of_nonneg_left hZd_r hM₂)
  have h2 := add_le_add (mul_le_mul_of_nonneg_left hWd_i hM₁) (mul_le_mul_of_nonneg_left hZd_i hM₂)
  have h3 := add_le_add (mul_le_mul_of_nonneg_left hWd_i hM₁) (mul_le_mul_of_nonneg_left hZd_r hM₂)
  have h4 := add_le_add (mul_le_mul_of_nonneg_left hWd_r hM₁) (mul_le_mul_of_nonneg_left hZd_i hM₂)
  rw [complexBoxDist_def, ComplexRectInterval.mul_re, ComplexRectInterval.mul_re,
    ComplexRectInterval.mul_im, ComplexRectInterval.mul_im]
  exact max_le (hsub.trans (by linarith))
    ((AdaptiveIntervalModel.realIntervalDist_exactAdd_le _ _ _ _).trans (by linarith))

private lemma complexBoxDist_exactSmulReal_singleton_le (r_inv : ℝ) (Z₁ Z₂ : ComplexRectInterval) :
    complexBoxDist (ComplexRectInterval.smulReal (RealInterval.singleton r_inv) Z₁)
      (ComplexRectInterval.smulReal (RealInterval.singleton r_inv) Z₂) ≤
      |r_inv| * complexBoxDist Z₁ Z₂ := by
  have hm : ∀ A B : RealInterval,
      realIntervalDist ((RealInterval.singleton r_inv).mul A)
        ((RealInterval.singleton r_inv).mul B) ≤ |r_inv| * realIntervalDist A B := fun A B ↦ by
    have hs := AdaptiveIntervalModel.realIntervalDist_exactMul_le
      (I₁ := RealInterval.singleton r_inv) (I₂ := RealInterval.singleton r_inv) (J₁ := A)
      (J₂ := B) (M₁ := |r_inv|) (M₂ := max A.abs.hi B.abs.hi)
      (fun _ hx ↦ by rw [RealInterval.mem_singleton] at hx; subst hx; exact le_rfl)
      (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans (le_max_right _ _))
    have hself : realIntervalDist (RealInterval.singleton r_inv)
        (RealInterval.singleton r_inv) = 0 := by
      simp [realIntervalDist_def]
    rwa [hself, mul_zero, add_zero] at hs
  rw [complexBoxDist_def, ComplexRectInterval.smulReal_re, ComplexRectInterval.smulReal_re,
    ComplexRectInterval.smulReal_im, ComplexRectInterval.smulReal_im]
  exact max_le
    ((hm Z₁.re Z₂.re).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)))
    ((hm Z₁.im Z₂.im).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)))

private lemma exactBoxCSum_norm_le :
    ∀ (m : ℕ) (f : Fin m → ComplexRectInterval),
      complexBoxNorm (exactBoxCSum m f) ≤ ∑ j : Fin m, complexBoxNorm (f j)
  | 0, _ => by
      dsimp only [exactBoxCSum]
      rw [Fin.foldl_zero, complexBoxNorm_singleton]
      simp
  | m + 1, f => by
      have hstep : exactBoxCSum (m + 1) f =
          (exactBoxCSum m (fun j ↦ f j.castSucc)).add (f (Fin.last m)) :=
        Fin.foldl_succ_last _ _
      rw [hstep, Fin.sum_univ_castSucc]
      exact complexBoxNorm_exactAdd_le'.trans
        (add_le_add (exactBoxCSum_norm_le m (fun j ↦ f j.castSucc)) le_rfl)

private lemma exactBoxCSum_dist_le :
    ∀ (m : ℕ) (f g : Fin m → ComplexRectInterval),
      complexBoxDist (exactBoxCSum m f) (exactBoxCSum m g) ≤
        ∑ j : Fin m, complexBoxDist (f j) (g j)
  | 0, _, _ => by
      dsimp only [exactBoxCSum]
      rw [Fin.foldl_zero, Fin.foldl_zero]
      simp [complexBoxDist_def, realIntervalDist_def]
  | m + 1, f, g => by
      have h1 : exactBoxCSum (m + 1) f =
          (exactBoxCSum m (fun j ↦ f j.castSucc)).add (f (Fin.last m)) :=
        Fin.foldl_succ_last _ _
      have h2 : exactBoxCSum (m + 1) g =
          (exactBoxCSum m (fun j ↦ g j.castSucc)).add (g (Fin.last m)) :=
        Fin.foldl_succ_last _ _
      rw [h1, h2, Fin.sum_univ_castSucc]
      exact complexBoxDist_exactAdd_le.trans
        (add_le_add (exactBoxCSum_dist_le m (fun j ↦ f j.castSucc) (fun j ↦ g j.castSucc)) le_rfl)

/-- Uniform `O(realIntervalDist T S + realInfNorm (x₁ - x₂))` continuity of `exactAlgoMBox`
over bounded `(T, S, x₁, x₂, r, r⁻¹, A)`. -/
theorem vecBoxDist_exactAlgoMBox_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    (R_x R_r R_inv R_A H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ L ≥ 0, ∀ {T S : RealInterval} {x₁ x₂ : Fin n → ℂ} {r : ℝ}
      {A : Matrix (Fin n) (Fin n) ℂ},
      T.abs.hi ≤ H₀ → S.abs.hi ≤ H₀ → realInfNorm x₁ ≤ R_x → realInfNorm x₂ ≤ R_x →
      0 < r → r ≤ R_r → r⁻¹ ≤ R_inv → realInfMatNorm A ≤ R_A →
        vecBoxDist (exactAlgoMBox F_circ T x₁ r A) (exactAlgoMBox F_circ S x₂ r A) ≤
          L * (realIntervalDist T S + realInfNorm (x₁ - x₂)) := by
  set Rx := max 0 R_x; set Rr := max 0 R_r; set Rinv := max 0 R_inv; set RA := max 0 R_A
  set Rc := Rx + 2 * Rr; set R_in := max H₀ Rc
  have hRin0 : 0 ≤ R_in := le_trans hH₀ (le_max_left _ _)
  obtain ⟨Mf, hMf0, hf_n⟩ := exactEvalBox_norm_bound F_circ hRin0
  obtain ⟨Lf, hLf0, hf_d⟩ := vecBoxDist_exactEvalBox_le F_circ hRin0
  have hjac_ex : ∀ j : Fin n, ∃ Mj Lj : ℝ, 0 ≤ Mj ∧ 0 ≤ Lj ∧
      (∀ {X : Fin (n + 1) → ComplexRectInterval}, vecBoxNorm X ≤ R_in →
        vecBoxNorm (exactEvalBox (F_circ.partialCircuit (Fin.succ j)) X) ≤ Mj) ∧
      (∀ {X Y : Fin (n + 1) → ComplexRectInterval}, vecBoxNorm X ≤ R_in → vecBoxNorm Y ≤ R_in →
        vecBoxDist (exactEvalBox (F_circ.partialCircuit (Fin.succ j)) X)
          (exactEvalBox (F_circ.partialCircuit (Fin.succ j)) Y) ≤ Lj * vecBoxDist X Y) :=
    fun j ↦
      let ⟨Mj, hMj0, hMj⟩ := exactEvalBox_norm_bound (F_circ.partialCircuit (Fin.succ j)) hRin0
      let ⟨Lj, hLj0, hLj⟩ := vecBoxDist_exactEvalBox_le (F_circ.partialCircuit (Fin.succ j)) hRin0
      ⟨Mj, Lj, hMj0, hLj0, hMj, hLj⟩
  choose Mjs Ljs hMjs0 hLjs0 hjs_n hjs_d using hjac_ex
  set Mdf := ∑ j : Fin n, Mjs j; set Ldf := ∑ j : Fin n, Ljs j
  have hMdf0 : 0 ≤ Mdf := Finset.sum_nonneg fun j _ ↦ hMjs0 j
  have hLdf0 : 0 ≤ Ldf := Finset.sum_nonneg fun j _ ↦ hLjs0 j
  set L_tot : ℝ := Rinv * (2 * (n : ℝ) * RA * Lf) + 4 * (n : ℝ) ^ 2 * RA * Ldf
  refine ⟨L_tot, by positivity, fun {T S x₁ x₂ r A} hT hS hx₁ hx₂ hr0 hrr hrinv hA ↦ ?_⟩
  have hRx₁ : realInfNorm x₁ ≤ Rx := hx₁.trans (le_max_right _ _)
  have hRx₂ : realInfNorm x₂ ≤ Rx := hx₂.trans (le_max_right _ _)
  have hRr : r ≤ Rr := hrr.trans (le_max_right _ _)
  have hRinv : r⁻¹ ≤ Rinv := hrinv.trans (le_max_right _ _)
  have hRA : realInfMatNorm A ≤ RA := hA.trans (le_max_right _ _)
  have hA_n : ∀ i j : Fin n, complexBoxNorm (singletonMatBox A i j) ≤ RA := fun i j ↦
    (singleton_complexBoxNorm_le_mat A i j).trans hRA
  have hcons_norm : ∀ {I : RealInterval} {X : Fin n → ComplexRectInterval},
      I.abs.hi ≤ H₀ → vecBoxNorm X ≤ Rc →
        vecBoxNorm (Fin.cons (ComplexRectInterval.ofRealInterval I) X) ≤ R_in := by
    intro I X hI hX; rw [vecBoxNorm_le_iff hRin0]; intro v
    refine Fin.cases (motive := fun w ↦
      (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.ofRealInterval I) X w).re.abs.hi ≤ R_in ∧
      (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.ofRealInterval I) X w).im.abs.hi ≤ R_in) ?_ ?_ v
    · simp only [Fin.cons_zero, ComplexRectInterval.ofRealInterval_re,
        ComplexRectInterval.ofRealInterval_im, RealInterval.abs_hi_eq_max_abs,
        RealInterval.singleton_lo, RealInterval.singleton_hi, abs_zero, max_self]
      rw [← RealInterval.abs_hi_eq_max_abs]
      exact ⟨hI.trans (le_max_left _ _), hRin0⟩
    · intro j
      have hj := (vecBoxNorm_le_iff (by positivity : 0 ≤ Rc)).mp hX j
      exact ⟨hj.1.trans (le_max_right _ _), hj.2.trans (le_max_right _ _)⟩
  have hcons_dist : ∀ (X Y : Fin n → ComplexRectInterval),
      vecBoxDist (Fin.cons (ComplexRectInterval.ofRealInterval T) X)
        (Fin.cons (ComplexRectInterval.ofRealInterval S) Y) ≤
        realIntervalDist T S + vecBoxDist X Y := fun X Y ↦ by
    rw [vecBoxDist_le_iff (add_nonneg (realIntervalDist_nonneg _ _) (vecBoxDist_nonneg X Y))]
    intro v
    refine Fin.cases (motive := fun w ↦
      realIntervalDist (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.ofRealInterval T) X w).re
        (Fin.cons (α := fun _ ↦ ComplexRectInterval)
          (ComplexRectInterval.ofRealInterval S) Y w).re ≤
          realIntervalDist T S + vecBoxDist X Y ∧
      realIntervalDist (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.ofRealInterval T) X w).im
        (Fin.cons (α := fun _ ↦ ComplexRectInterval)
          (ComplexRectInterval.ofRealInterval S) Y w).im ≤
          realIntervalDist T S + vecBoxDist X Y) ?_ ?_ v
    · simp only [Fin.cons_zero, ComplexRectInterval.ofRealInterval_re,
        ComplexRectInterval.ofRealInterval_im, realIntervalDist_def, RealInterval.singleton_lo,
        RealInterval.singleton_hi, sub_self, abs_zero, max_self]
      exact ⟨le_add_of_nonneg_right (vecBoxDist_nonneg X Y),
        add_nonneg (realIntervalDist_nonneg _ _) (vecBoxDist_nonneg X Y)⟩
    · intro j
      simp only [Fin.cons_succ]
      have hj := (vecBoxDist_le_iff (vecBoxDist_nonneg X Y)).mp le_rfl j
      exact ⟨hj.1.trans (le_add_of_nonneg_left (realIntervalDist_nonneg _ _)),
        hj.2.trans (le_add_of_nonneg_left (realIntervalDist_nonneg _ _))⟩
  have hsing_n : ∀ {x : Fin n → ℂ}, realInfNorm x ≤ Rx →
      vecBoxNorm (singletonVecBox x) ≤ Rc := fun {x} hx ↦ by
    rw [vecBoxNorm_singletonVecBox]
    have hRr0 : 0 ≤ 2 * Rr := by positivity
    linarith
  have hsing_dist : vecBoxDist (singletonVecBox x₁) (singletonVecBox x₂) =
      realInfNorm (x₁ - x₂) := by
    refine le_antisymm
      ((vecBoxDist_le_iff (realInfNorm_nonneg _)).mpr fun i ↦ ?_)
      ((realInfNorm_le_iff (vecBoxDist_nonneg (singletonVecBox x₁) (singletonVecBox x₂))).mpr
        fun i ↦ ?_)
    · have h1 := abs_re_le_realInfNorm (x₁ - x₂) i
      have h2 := abs_im_le_realInfNorm (x₁ - x₂) i
      simpa [singletonVecBox_apply, realIntervalDist_def] using ⟨h1, h2⟩
    · have hd := (vecBoxDist_le_iff (vecBoxDist_nonneg (singletonVecBox x₁)
        (singletonVecBox x₂))).mp le_rfl i
      simpa [singletonVecBox_apply, realIntervalDist_def] using hd
  have hcub_n : ∀ {x : Fin n → ℂ}, realInfNorm x ≤ Rx →
      vecBoxNorm (exactCenteredUnitVecBox x r) ≤ Rc := fun {x} hx ↦ by
    rw [vecBoxNorm_le_iff (by positivity : 0 ≤ Rc)]; intro i
    have h1 : complexBoxNorm (singletonVecBox x i) ≤ Rx := by
      have hn := (vecBoxNorm_le_iff (realInfNorm_nonneg x)).mp
        (by rw [vecBoxNorm_singletonVecBox]) i
      rw [complexBoxNorm_def]; exact (max_le hn.1 hn.2).trans hx
    have hsm : complexBoxNorm (ComplexRectInterval.smulReal (RealInterval.singleton r)
        unitComplexBox) ≤ 2 * Rr := by
      have hr1 : complexBoxNorm (ComplexRectInterval.smulReal (RealInterval.singleton r)
          unitComplexBox) = ((RealInterval.singleton r).mul RealInterval.unitInterval).abs.hi := by
        rw [complexBoxNorm_def, ComplexRectInterval.smulReal_re, ComplexRectInterval.smulReal_im,
          show unitComplexBox.re = RealInterval.unitInterval from rfl,
          show unitComplexBox.im = RealInterval.unitInterval from rfl, max_self]
      have habs : (RealInterval.singleton r).abs.hi ≤ Rr := by
        rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
          max_self, abs_of_pos hr0]
        exact hRr
      have hunit_abs : RealInterval.unitInterval.abs.hi ≤ 1 := by simp
      have hm := realInterval_abs_hi_exactMul_le' (by positivity : 0 ≤ Rr) habs hunit_abs
      rw [hr1]; linarith
    have hadd := complexBoxNorm_exactAdd_le' (Z := ComplexRectInterval.singleton (x i))
      (W := ComplexRectInterval.smulReal (RealInterval.singleton r) unitComplexBox)
    have hle : complexBoxNorm (exactCenteredUnitVecBox x r i) ≤ Rx + 2 * Rr :=
      hadd.trans (add_le_add h1 hsm)
    rw [complexBoxNorm_def] at hle
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  have hcub_dist : vecBoxDist (exactCenteredUnitVecBox x₁ r) (exactCenteredUnitVecBox x₂ r) ≤
      realInfNorm (x₁ - x₂) := by
    rw [vecBoxDist_le_iff (realInfNorm_nonneg _)]; intro i
    have hadd := complexBoxDist_exactAdd_le (Z₁ := ComplexRectInterval.singleton (x₁ i))
      (Z₂ := ComplexRectInterval.singleton (x₂ i))
      (W₁ := ComplexRectInterval.smulReal (RealInterval.singleton r) unitComplexBox)
      (W₂ := ComplexRectInterval.smulReal (RealInterval.singleton r) unitComplexBox)
    have hself : complexBoxDist (ComplexRectInterval.smulReal (RealInterval.singleton r)
        unitComplexBox) (ComplexRectInterval.smulReal (RealInterval.singleton r)
        unitComplexBox) = 0 := by simp [complexBoxDist_def, realIntervalDist_def]
    rw [hself, add_zero] at hadd
    have hs1 : complexBoxDist (ComplexRectInterval.singleton (x₁ i))
        (ComplexRectInterval.singleton (x₂ i)) ≤ realInfNorm (x₁ - x₂) := by
      rw [complexBoxDist_def, ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_re,
        ComplexRectInterval.singleton_im, ComplexRectInterval.singleton_im, realIntervalDist_def,
        realIntervalDist_def, RealInterval.singleton_lo, RealInterval.singleton_lo,
        RealInterval.singleton_lo, RealInterval.singleton_lo, RealInterval.singleton_hi,
        RealInterval.singleton_hi, RealInterval.singleton_hi, RealInterval.singleton_hi, max_self,
        max_self]
      exact max_le (abs_re_le_realInfNorm (x₁ - x₂) i) (abs_im_le_realInfNorm (x₁ - x₂) i)
    have htot := hadd.trans hs1
    rw [complexBoxDist_def] at htot
    exact ⟨(le_max_left _ _).trans htot, (le_max_right _ _).trans htot⟩
  set D : ℝ := realIntervalDist T S + realInfNorm (x₁ - x₂)
  have hD0 : 0 ≤ D := add_nonneg (realIntervalDist_nonneg _ _) (realInfNorm_nonneg _)
  have hf_dist : vecBoxDist (exactParamEvalBox F_circ T (singletonVecBox x₁))
      (exactParamEvalBox F_circ S (singletonVecBox x₂)) ≤ Lf * D := by
    have h1 := hf_d (hcons_norm hT (hsing_n hRx₁)) (hcons_norm hS (hsing_n hRx₂))
    have h2 := hcons_dist (singletonVecBox x₁) (singletonVecBox x₂)
    rw [hsing_dist] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hLf0)
  have hf_norm2 : ∀ j : Fin n,
      complexBoxNorm (exactParamEvalBox F_circ S (singletonVecBox x₂) j) ≤ Mf := fun j ↦ by
    have hn := (vecBoxNorm_le_iff hMf0).mp (hf_n (hcons_norm hS (hsing_n hRx₂))) j
    rw [complexBoxNorm_def]; exact max_le hn.1 hn.2
  have hdf_dist : ∀ i j : Fin n,
      complexBoxDist (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r) i j)
        (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r) i j) ≤ Ldf * D :=
    fun i j ↦ by
      have h1 := hjs_d j (hcons_norm hT (hcub_n hRx₁)) (hcons_norm hS (hcub_n hRx₂))
      have h2 := hcons_dist (exactCenteredUnitVecBox x₁ r) (exactCenteredUnitVecBox x₂ r)
      have hLj : Ljs j ≤ Ldf :=
        Finset.single_le_sum (f := Ljs) (fun k _ ↦ hLjs0 k) (Finset.mem_univ j)
      have h2' : vecBoxDist (Fin.cons (ComplexRectInterval.ofRealInterval T)
          (exactCenteredUnitVecBox x₁ r)) (Fin.cons (ComplexRectInterval.ofRealInterval S)
          (exactCenteredUnitVecBox x₂ r)) ≤ D :=
        h2.trans (add_le_add le_rfl hcub_dist)
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2' (hLjs0 j))
      have hd := (vecBoxDist_le_iff (mul_nonneg (hLjs0 j) hD0)).mp h3 i
      have hd' : complexBoxDist (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r) i j)
          (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r) i j) ≤
          Ljs j * D := by rw [complexBoxDist_def]; exact max_le hd.1 hd.2
      exact hd'.trans (mul_le_mul_of_nonneg_right hLj hD0)
  have hdf_norm2 : ∀ i j : Fin n,
      complexBoxNorm (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r) i j) ≤ Mdf :=
    fun i j ↦ by
      have hn := (vecBoxNorm_le_iff (hMjs0 j)).mp
        (hjs_n j (hcons_norm hS (hcub_n hRx₂))) i
      have hMj : Mjs j ≤ Mdf :=
        Finset.single_le_sum (f := Mjs) (fun k _ ↦ hMjs0 k) (Finset.mem_univ j)
      rw [complexBoxNorm_def]; exact (max_le hn.1 hn.2).trans hMj
  have hneg_dist : ∀ Z W : ComplexRectInterval,
      complexBoxDist Z.neg W.neg = complexBoxDist Z W := fun Z W ↦ by
    simp only [complexBoxDist_def, realIntervalDist_def, ComplexRectInterval.neg_re,
      ComplexRectInterval.neg_im, RealInterval.neg_lo, RealInterval.neg_hi, neg_sub_neg,
      abs_sub_comm W.re.lo, abs_sub_comm W.im.lo, abs_sub_comm W.re.hi, abs_sub_comm W.im.hi,
      max_comm]
  rw [vecBoxDist_le_iff (mul_nonneg (by positivity) hD0)]; intro i
  rw [exactAlgoMBox_def, exactAlgoMBox_def]
  have he_i : complexBoxDist
      (ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
        (exactBoxMatMulVec (singletonMatBox A)
          (exactParamEvalBox F_circ T (singletonVecBox x₁)) i)).neg
      (ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
        (exactBoxMatMulVec (singletonMatBox A)
          (exactParamEvalBox F_circ S (singletonVecBox x₂)) i)).neg ≤
      Rinv * (2 * (n : ℝ) * RA * Lf) * D := by
    rw [hneg_dist]
    have hs := complexBoxDist_exactSmulReal_singleton_le r⁻¹
      (exactBoxMatMulVec (singletonMatBox A)
        (exactParamEvalBox F_circ T (singletonVecBox x₁)) i)
      (exactBoxMatMulVec (singletonMatBox A)
        (exactParamEvalBox F_circ S (singletonVecBox x₂)) i)
    rw [abs_of_pos (inv_pos.mpr hr0)] at hs
    have hsum : complexBoxDist (exactBoxMatMulVec (singletonMatBox A)
        (exactParamEvalBox F_circ T (singletonVecBox x₁)) i)
        (exactBoxMatMulVec (singletonMatBox A)
          (exactParamEvalBox F_circ S (singletonVecBox x₂)) i) ≤
        2 * (n : ℝ) * RA * Lf * D := by
      refine (exactBoxCSum_dist_le n _ _).trans ?_
      have hterm : ∀ j : Fin n, complexBoxDist
          ((singletonMatBox A i j).mul (exactParamEvalBox F_circ T (singletonVecBox x₁) j))
          ((singletonMatBox A i j).mul (exactParamEvalBox F_circ S (singletonVecBox x₂) j)) ≤
          2 * RA * Lf * D := fun j ↦ by
        have hm := complexBoxDist_exactMul_le (Z₁ := singletonMatBox A i j)
          (Z₂ := singletonMatBox A i j)
          (W₁ := exactParamEvalBox F_circ T (singletonVecBox x₁) j)
          (W₂ := exactParamEvalBox F_circ S (singletonVecBox x₂) j)
          (by positivity) hMf0 (hA_n i j) (hf_norm2 j)
        have hselfA : complexBoxDist (singletonMatBox A i j) (singletonMatBox A i j) = 0 := by
          simp [complexBoxDist_def, realIntervalDist_def]
        have hfd : complexBoxDist (exactParamEvalBox F_circ T (singletonVecBox x₁) j)
            (exactParamEvalBox F_circ S (singletonVecBox x₂) j) ≤ Lf * D := by
          have hd := (vecBoxDist_le_iff (mul_nonneg hLf0 hD0)).mp hf_dist j
          rw [complexBoxDist_def]; exact max_le hd.1 hd.2
        rw [hselfA, mul_zero, add_zero] at hm
        exact hm.trans ((mul_le_mul_of_nonneg_left hfd (by positivity)).trans_eq (by ring))
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
    calc complexBoxDist _ _
        ≤ r⁻¹ * complexBoxDist (exactBoxMatMulVec (singletonMatBox A)
            (exactParamEvalBox F_circ T (singletonVecBox x₁)) i)
            (exactBoxMatMulVec (singletonMatBox A)
              (exactParamEvalBox F_circ S (singletonVecBox x₂)) i) := hs
      _ ≤ r⁻¹ * (2 * (n : ℝ) * RA * Lf * D) :=
          mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hr0).le
      _ ≤ Rinv * (2 * (n : ℝ) * RA * Lf * D) :=
          mul_le_mul_of_nonneg_right hRinv (by positivity)
      _ = Rinv * (2 * (n : ℝ) * RA * Lf) * D := by ring
  have hunitN : ∀ j : Fin n, complexBoxNorm (unitVecBox n j) ≤ 1 := fun j ↦ by
    rw [show unitVecBox n j = ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩ from rfl,
      complexBoxNorm_def]; simp
  have hdB_i : complexBoxDist
      (exactBoxMatMulVec (fun k j ↦ (idMatBox n k j).sub
        (exactBoxMatMul (singletonMatBox A)
          (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r)) k j))
        (unitVecBox n) i)
      (exactBoxMatMulVec (fun k j ↦ (idMatBox n k j).sub
        (exactBoxMatMul (singletonMatBox A)
          (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r)) k j))
        (unitVecBox n) i) ≤ 4 * (n : ℝ) ^ 2 * RA * Ldf * D := by
    refine (exactBoxCSum_dist_le n _ _).trans ?_
    have hterm : ∀ j : Fin n, complexBoxDist
        (((idMatBox n i j).sub (exactBoxMatMul (singletonMatBox A)
          (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r)) i j)).mul
          (unitVecBox n j))
        (((idMatBox n i j).sub (exactBoxMatMul (singletonMatBox A)
          (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r)) i j)).mul
          (unitVecBox n j)) ≤ 4 * (n : ℝ) * RA * Ldf * D := fun j ↦ by
      have hdel_d : complexBoxDist
          ((idMatBox n i j).sub (exactBoxMatMul (singletonMatBox A)
            (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r)) i j))
          ((idMatBox n i j).sub (exactBoxMatMul (singletonMatBox A)
            (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r)) i j)) ≤
          2 * (n : ℝ) * RA * Ldf * D := by
        refine complexBoxDist_exactSub_le.trans ?_
        have hself : complexBoxDist (idMatBox n i j) (idMatBox n i j) = 0 := by
          simp [complexBoxDist_def, realIntervalDist_def]
        rw [hself, zero_add]
        refine (exactBoxCSum_dist_le n _ _).trans ?_
        have hterm2 : ∀ k : Fin n, complexBoxDist
            ((singletonMatBox A i k).mul
              (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r) k j))
            ((singletonMatBox A i k).mul
              (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r) k j)) ≤
            2 * RA * Ldf * D := fun k ↦ by
          have hm := complexBoxDist_exactMul_le (Z₁ := singletonMatBox A i k)
            (Z₂ := singletonMatBox A i k)
            (W₁ := exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r) k j)
            (W₂ := exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r) k j)
            (by positivity) hMdf0 (hA_n i k) (hdf_norm2 k j)
          have hselfA : complexBoxDist (singletonMatBox A i k) (singletonMatBox A i k) = 0 := by
            simp [complexBoxDist_def, realIntervalDist_def]
          rw [hselfA, mul_zero, add_zero] at hm
          exact hm.trans ((mul_le_mul_of_nonneg_left (hdf_dist k j) (by positivity)).trans_eq
            (by ring))
        exact (Finset.sum_le_sum fun k _ ↦ hterm2 k).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
      have hunit0 : complexBoxDist (unitVecBox n j) (unitVecBox n j) = 0 := by
        simp [complexBoxDist_def, realIntervalDist_def]
      set W₁ := (idMatBox n i j).sub (exactBoxMatMul (singletonMatBox A)
        (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r)) i j)
      set W₂ := (idMatBox n i j).sub (exactBoxMatMul (singletonMatBox A)
        (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r)) i j)
      have hm2 := complexBoxDist_exactMul_le (Z₁ := unitVecBox n j) (Z₂ := unitVecBox n j)
        (W₁ := W₁) (W₂ := W₂) zero_le_one (complexBoxNorm_nonneg W₂) (hunitN j) le_rfl
      have hrmul_comm : ∀ I J : RealInterval, I.mul J = J.mul I := fun I J ↦ by
        ext <;> [rw [RealInterval.mul_lo, RealInterval.mul_lo];
          rw [RealInterval.mul_hi, RealInterval.mul_hi]] <;>
        simp only [mul_comm] <;> [rw [min_comm (min _ _), min_comm (I.lo * J.hi)];
          rw [max_comm (max _ _), max_comm (I.lo * J.hi)]] <;>
        simp [min_left_comm, max_left_comm, min_assoc, max_assoc]
      have hradd_comm : ∀ I J : RealInterval, I.add J = J.add I := fun I J ↦ by
        ext <;> simp [RealInterval.add_lo, RealInterval.add_hi, add_comm]
      have hcomm : ∀ A B : ComplexRectInterval, A.mul B = B.mul A := fun A B ↦ by
        apply ComplexRectInterval.ext
        · rw [ComplexRectInterval.mul_re, ComplexRectInterval.mul_re]
          congr 1 <;> apply hrmul_comm
        · rw [ComplexRectInterval.mul_im, ComplexRectInterval.mul_im]
          rw [hradd_comm (A.re.mul B.im) (A.im.mul B.re)]
          congr 1 <;> apply hrmul_comm
      rw [hcomm (unitVecBox n j) W₁, hcomm (unitVecBox n j) W₂, hunit0, mul_zero, add_zero] at hm2
      have hm2' : complexBoxDist (W₁.mul (unitVecBox n j)) (W₂.mul (unitVecBox n j)) ≤
          2 * (2 * (n : ℝ) * RA * Ldf * D) := by
        calc complexBoxDist (W₁.mul (unitVecBox n j)) (W₂.mul (unitVecBox n j))
            ≤ 2 * 1 * complexBoxDist W₁ W₂ := hm2
          _ = 2 * complexBoxDist W₁ W₂ := by ring
          _ ≤ 2 * (2 * (n : ℝ) * RA * Ldf * D) := mul_le_mul_of_nonneg_left hdel_d zero_le_two
      exact hm2'.trans_eq (by ring)
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
  have htot : complexBoxDist
      ((ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
        (exactBoxMatMulVec (singletonMatBox A)
          (exactParamEvalBox F_circ T (singletonVecBox x₁)) i)).neg.add
        (exactBoxMatMulVec (fun k j ↦ (idMatBox n k j).sub (exactBoxMatMul (singletonMatBox A)
          (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r)) k j))
          (unitVecBox n) i))
      ((ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
        (exactBoxMatMulVec (singletonMatBox A)
          (exactParamEvalBox F_circ S (singletonVecBox x₂)) i)).neg.add
        (exactBoxMatMulVec (fun k j ↦ (idMatBox n k j).sub (exactBoxMatMul (singletonMatBox A)
          (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r)) k j))
          (unitVecBox n) i)) ≤ L_tot * D := by
    have hadd := complexBoxDist_exactAdd_le
      (Z₁ := (ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
        (exactBoxMatMulVec (singletonMatBox A)
          (exactParamEvalBox F_circ T (singletonVecBox x₁)) i)).neg)
      (Z₂ := (ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
        (exactBoxMatMulVec (singletonMatBox A)
          (exactParamEvalBox F_circ S (singletonVecBox x₂)) i)).neg)
      (W₁ := exactBoxMatMulVec (fun k j ↦ (idMatBox n k j).sub (exactBoxMatMul (singletonMatBox A)
        (exactParamEvalJacBox F_circ T (exactCenteredUnitVecBox x₁ r)) k j)) (unitVecBox n) i)
      (W₂ := exactBoxMatMulVec (fun k j ↦ (idMatBox n k j).sub (exactBoxMatMul (singletonMatBox A)
        (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x₂ r)) k j)) (unitVecBox n) i)
    have hsum : Rinv * (2 * (n : ℝ) * RA * Lf) * D + 4 * (n : ℝ) ^ 2 * RA * Ldf * D =
        L_tot * D := by dsimp only [L_tot]; ring
    linarith [hadd, he_i, hdB_i]
  rw [complexBoxDist_def] at htot
  exact ⟨(le_max_left _ _).trans htot, (le_max_right _ _).trans htot⟩

end ExactAlgoMBoxContinuity

section TaylorModelWidthAndMidpoint

private lemma realInterval_wid_le_two_dist_singleton (P : RealInterval) (a : ℝ) :
    P.wid ≤ 2 * realIntervalDist P (RealInterval.singleton a) := by
  rw [RealInterval.wid_def, realIntervalDist_def, RealInterval.singleton_lo,
    RealInterval.singleton_hi]
  have h1 := le_abs_self (a - P.lo)
  have h2 := le_abs_self (P.hi - a)
  rw [abs_sub_comm a P.lo] at h1
  have hl : |P.lo - a| ≤ max |P.lo - a| |P.hi - a| := le_max_left _ _
  have hr : |P.hi - a| ≤ max |P.lo - a| |P.hi - a| := le_max_right _ _
  linarith

private lemma abs_mem_sub_le_dist_singleton {P : RealInterval} {y a : ℝ} (hy : P.mem y) :
    |y - a| ≤ realIntervalDist P (RealInterval.singleton a) := by
  rw [RealInterval.mem_def] at hy
  rw [realIntervalDist_def, RealInterval.singleton_lo, RealInterval.singleton_hi]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : a - P.lo ≤ |P.lo - a| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith [le_max_left |P.lo - a| |P.hi - a|]
  · have h2 : P.hi - a ≤ |P.hi - a| := le_abs_self _
    linarith [le_max_right |P.lo - a| |P.hi - a|]

/-- Uniform `O(|J| + u)` box width and midpoint-drift estimate for `evalVecBoxTM mInt u X J`
when `X i 0 = singleton (x i)` and `complexBoxNorm (X i k) ≤ R_X`. -/
theorem vecBoxWidth_and_mid_evalVecBoxTM_le {n : ℕ} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (ν : ℕ) (R_X : ℝ) {H₀ : ℝ} (hH₀ : 0 ≤ H₀) :
    ∃ L ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {X : Fin n → TaylorModel ν}
      {x : Fin n → ℂ} {J : RealInterval},
      J.abs.hi ≤ H₀ → (∀ i, X i 0 = ComplexRectInterval.singleton (x i)) →
      (∀ i k, complexBoxNorm (X i k) ≤ R_X) →
        vecBoxWidth (evalVecBoxTM mInt u hu0 hu1 X J) ≤ L * (J.abs.hi + u) ∧
        realInfNorm (mInt.boxVecMid u hu0 hu1 (evalVecBoxTM mInt u hu0 hu1 X J) - x) ≤
          L * (J.abs.hi + u) := by
  obtain ⟨L₀, hL₀, hdist⟩ := complexBoxDist_evalBoxTM_zero_le mInt (ν := ν) (le_max_left 1 R_X) hH₀
  refine ⟨2 * L₀, by positivity, fun {u} hu0 hu1 {X x J} hJ hX0 hX ↦ ?_⟩
  have hJu : 0 ≤ J.abs.hi + u := add_nonneg (le_trans J.abs_lo_nonneg J.abs.le) hu0.le
  have hLJu : 0 ≤ L₀ * (J.abs.hi + u) := mul_nonneg hL₀ hJu
  have hbd : ∀ i : Fin n,
      complexBoxDist (evalBoxTM mInt u hu0 hu1 (X i) J) (ComplexRectInterval.singleton (x i)) ≤
        L₀ * (J.abs.hi + u) := fun i ↦ by
    have hi := hdist hu0 hu1 (fun k ↦ (hX i k).trans (le_max_right 1 R_X)) hJ
    rwa [hX0 i] at hi
  refine ⟨(vecBoxWidth_le_iff (mul_nonneg (by positivity) hJu)).mpr fun i ↦ ?_,
    (realInfNorm_le_iff (mul_nonneg (by positivity) hJu)).mpr fun i ↦ ?_⟩
  · have hi := hbd i
    rw [complexBoxDist_def, ComplexRectInterval.singleton_re,
      ComplexRectInterval.singleton_im] at hi
    have hre := (le_max_left _ _).trans hi
    have him := (le_max_right _ _).trans hi
    rw [evalVecBoxTM_apply]
    exact ⟨(realInterval_wid_le_two_dist_singleton _ (x i).re).trans (by linarith),
      (realInterval_wid_le_two_dist_singleton _ (x i).im).trans (by linarith)⟩
  · have hi := hbd i
    rw [complexBoxDist_def, ComplexRectInterval.singleton_re,
      ComplexRectInterval.singleton_im] at hi
    have hmem := mInt.mem_boxCMid hu0 hu1 (evalVecBoxTM mInt u hu0 hu1 X J i)
    rw [evalVecBoxTM_apply] at hmem
    have h1 := (abs_mem_sub_le_dist_singleton hmem.1).trans ((le_max_left _ _).trans hi)
    have h2 := (abs_mem_sub_le_dist_singleton hmem.2).trans ((le_max_right _ _).trans hi)
    have hre_eq : ((mInt.boxVecMid u hu0 hu1 (evalVecBoxTM mInt u hu0 hu1 X J) - x) i).re =
        (mInt.boxCMid u hu0 hu1 (evalBoxTM mInt u hu0 hu1 (X i) J)).re - (x i).re := rfl
    have him_eq : ((mInt.boxVecMid u hu0 hu1 (evalVecBoxTM mInt u hu0 hu1 X J) - x) i).im =
        (mInt.boxCMid u hu0 hu1 (evalBoxTM mInt u hu0 hu1 (X i) J)).im - (x i).im := rfl
    rw [hre_eq, him_eq]
    exact ⟨h1.trans (by linarith), h2.trans (by linarith)⟩

end TaylorModelWidthAndMidpoint

end

end Papers.arxiv_2401_17973

