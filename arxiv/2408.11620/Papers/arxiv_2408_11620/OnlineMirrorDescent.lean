module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lénaïc Chizat, "Annealed Sinkhorn for
   Optimal Transport: convergence, regularization path and debiasing", arXiv:2408.11620 (v1),
   https://arxiv.org/abs/2408.11620v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2408_11620.KLDivergence
public import TauCeti.Data.Matrix.Sinkhorn.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Online Mirror Descent and Equivalence with Annealed Sinkhorn

General Bregman online mirror descent (`alg:onlineMD`, `prop:OMD`), `1`-relative smoothness of
marginal KL (`lem:relative-smoothness`), positivity and feasibility of Annealed Sinkhorn iterates,
bridge to `Matrix.sinkhornPlan`, and OMD convergence guarantees (`lem:OMD-sinkhorn`,
`eq:OMD-sinkhorn`, `eq:OMD-sinkhorn-pos`, `eq:sinkhorn-mirror`).

## Main declarations

* `Papers.arxiv_2408_11620.bregmanDiv`, `IsRelativelySmoothOn`, `IsConvexFunOn`, `IsOMDStep`,
  `omd_single_step_le`, `omd_guarantees`: general Bregman OMD framework (`prop:OMD`).
* `Papers.arxiv_2408_11620.kl_rowMarginals_relSmooth`, `kl_colMarginals_relSmooth`:
  `1`-relative smoothness of marginal KL (`lem:relative-smoothness`).
* `Papers.arxiv_2408_11620.annealedSinkhornPlan_pos`, `annealedSinkhornPlan_inRowFreePolytope`,
  `annealedSinkhornPlan_const_eq_sinkhornPlan`: positivity, feasibility, and Sinkhorn bridge.
* `Papers.arxiv_2408_11620.annealedSinkhornPlan_isOMDStep`,
  `omdStepObj_annealedSinkhorn_step_le`, `omdStepObj_annealedSinkhorn_t1_counterexample`,
  `omdStepObj_annealedSinkhorn_avg_le`, `omdStepObj_annealedSinkhorn_le_pos`,
  `sinkhorn_kl_rate`, `sinkhorn_kl_rate_sInf`: OMD equivalence, `t = 1` counterexample,
  repaired `t ≥ 2` decrease, and Sinkhorn KL rates.

## Source correspondence and formalization notes

* `main.tex`: Section 2.2 (`lem:OMD-sinkhorn`, lines 226-298),
  Section 5 (lines 631, 633), and Appendix C (`alg:onlineMD`, `prop:OMD`, `lem:relative-smoothness`,
  lines 738-776).
* Source note (`lem:OMD-sinkhorn`, `main.tex:230`): `F_t(π_t) ≤ F_t(π_{t-1})` fails at `t = 1`
  (`omdStepObj_annealedSinkhorn_t1_counterexample`) and holds for `t ≥ 2`
  (`omdStepObj_annealedSinkhorn_step_le`).
* Source note (`alg:onlineMD`, `main.tex:753`): the Bregman penalty prints `D_h(x | x_t)` instead of
  `D_h(x | x_{t-1})`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2408_11620

/-! ### Private helpers -/

private lemma tendsto_line_deriv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {y x : Fin d → ℝ} {s : ℝ}
    (hd : HasDerivAt (fun θ : ℝ ↦ f (fun i ↦ y i + θ * (x i - y i))) s 0) :
    Filter.Tendsto (fun θ : ℝ ↦ (f (fun i ↦ y i + θ * (x i - y i)) - f y) / θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds s) := by
  have hslope : slope (fun θ : ℝ ↦ f (fun i ↦ y i + θ * (x i - y i))) 0 =
      fun θ : ℝ ↦ (f (fun i ↦ y i + θ * (x i - y i)) - f y) / θ := by
    ext θ; simp [slope_def_field]
  have hd_w := hd.hasDerivWithinAt (s := Set.Ioi 0)
  rwa [hasDerivWithinAt_iff_tendsto_slope, hslope,
    Set.sdiff_singleton_eq_self (by simp : (0 : ℝ) ∉ Set.Ioi 0)] at hd_w

private lemma sum_Icc_telescope_le {a f : ℕ → ℝ}
    (hstep : ∀ k ≥ 1, a k ≤ f (k - 1) - f k) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, a k ≤ f 0 - f t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hk := hstep (t + 1) (by omega); simp only [Nat.add_sub_cancel] at hk; linarith

private lemma sum_Icc_scheduleDiff (β : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, scheduleDiff β k = β t - β 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih, scheduleDiff_succ]; ring

private lemma mul_le_sum_Icc_of_antitone {f : ℕ → ℝ}
    (hanti : Antitone fun k : ℕ ↦ f (k + 1)) {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) * f t ≤ ∑ k ∈ Finset.Icc 1 t, f k := by
  have hge : ∀ k ∈ Finset.Icc 1 t, f t ≤ f k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hm := hanti (Nat.sub_le_sub_right hk.2 1)
    dsimp only at hm; rwa [Nat.sub_add_cancel hk.1, Nat.sub_add_cancel ht] at hm
  simpa [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using
    Finset.sum_le_sum hge

private lemma gibbsKernel_pos {m n : ℕ} (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : 0 < gibbsKernel β c i j := by
  rw [gibbsKernel_apply]; exact Real.exp_pos _

private lemma sum_gibbs_row_pos {m n : ℕ} [NeZero n] (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    {b : Fin n → ℝ} (hb : ∀ j, 0 < b j) (i : Fin m) : 0 < ∑ j, gibbsKernel β c i j * b j :=
  Finset.sum_pos (fun j _ ↦ mul_pos (gibbsKernel_pos β c i j) (hb j)) Finset.univ_nonempty

private lemma sum_gibbs_col_pos {m n : ℕ} [NeZero m] (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (j : Fin n) : 0 < ∑ i, gibbsKernel β c i j * a i :=
  Finset.sum_pos (fun i _ ↦ mul_pos (gibbsKernel_pos β c i j) (ha i)) Finset.univ_nonempty

/-! ### General Bregman divergence and Online Mirror Descent (`alg:onlineMD`, `prop:OMD`) -/

/-- Bregman divergence `D_h(x | y) = h(x) - h(y) - ⟨gradH(y), x - y⟩`. -/
def bregmanDiv {d : ℕ} (h : (Fin d → ℝ) → ℝ) (gradH : (Fin d → ℝ) → Fin d → ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  h x - h y - vecInner (gradH y) (fun i ↦ x i - y i)

/-- Defining formula for `bregmanDiv`. -/
theorem bregmanDiv_def {d : ℕ} (h : (Fin d → ℝ) → ℝ) (gradH : (Fin d → ℝ) → Fin d → ℝ)
    (x y : Fin d → ℝ) :
    bregmanDiv h gradH x y = h x - h y - vecInner (gradH y) (fun i ↦ x i - y i) := (rfl)

/-- `D_h(x | x) = 0`. -/
@[simp]
theorem bregmanDiv_self {d : ℕ} (h : (Fin d → ℝ) → ℝ) (gradH : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) : bregmanDiv h gradH x x = 0 := by
  simp [bregmanDiv_def, vecInner_def]

/-- Three-point identity `D_h(x | z) - D_h(y | z) - D_h(x | y) = ⟨gradH(y) - gradH(z), x - y⟩`. -/
theorem bregmanDiv_three_point {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (gradH : (Fin d → ℝ) → Fin d → ℝ) (x y z : Fin d → ℝ) :
    bregmanDiv h gradH x z - bregmanDiv h gradH y z - bregmanDiv h gradH x y =
      vecInner (fun i ↦ gradH y i - gradH z i) (fun i ↦ x i - y i) := by
  simp only [bregmanDiv_def, vecInner_def]
  have hsum : (∑ i, gradH z i * (x i - z i)) - (∑ i, gradH z i * (y i - z i)) -
        (∑ i, gradH y i * (x i - y i)) = -∑ i, (gradH y i - gradH z i) * (x i - y i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- `f` is `L`-relatively smooth with respect to `h` on `Q`. -/
def IsRelativelySmoothOn {d : ℕ} (Q : Set (Fin d → ℝ)) (f h : (Fin d → ℝ) → ℝ)
    (gradF gradH : (Fin d → ℝ) → Fin d → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, bregmanDiv f gradF x y ≤ L * bregmanDiv h gradH x y

/-- Characterization of `IsRelativelySmoothOn`. -/
theorem isRelativelySmoothOn_def {d : ℕ} (Q : Set (Fin d → ℝ)) (f h : (Fin d → ℝ) → ℝ)
    (gradF gradH : (Fin d → ℝ) → Fin d → ℝ) (L : ℝ) :
    IsRelativelySmoothOn Q f h gradF gradH L ↔
      ∀ x ∈ Q, ∀ y ∈ Q, bregmanDiv f gradF x y ≤ L * bregmanDiv h gradH x y := (Iff.rfl)

/-- Convexity of a function `f : (Fin d → ℝ) → ℝ` on a set `Q`. -/
def IsConvexFunOn {d : ℕ} (Q : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    f (fun i ↦ (1 - θ) * x i + θ * y i) ≤ (1 - θ) * f x + θ * f y

/-- Characterization of `IsConvexFunOn`. -/
theorem isConvexFunOn_def {d : ℕ} (Q : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) :
    IsConvexFunOn Q f ↔ ∀ x ∈ Q, ∀ y ∈ Q, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      f (fun i ↦ (1 - θ) * x i + θ * y i) ≤ (1 - θ) * f x + θ * f y := (Iff.rfl)

/-- First-order convexity inequality: `0 ≤ D_f(x | y)` for convex `f` on `Q`. -/
theorem bregmanDiv_nonneg_of_isConvexFunOn {d : ℕ} {Q : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} {gradF : (Fin d → ℝ) → Fin d → ℝ} {x y : Fin d → ℝ}
    (hf : IsConvexFunOn Q f) (hx : x ∈ Q) (hy : y ∈ Q)
    (hd : HasDerivAt (fun θ : ℝ ↦ f (fun i ↦ y i + θ * (x i - y i)))
      (vecInner (gradF y) (fun i ↦ x i - y i)) 0) :
    0 ≤ bregmanDiv f gradF x y := by
  have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (f (fun i ↦ y i + θ * (x i - y i)) - f y) / θ ≤ f x - f y := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
    have hline : (fun i ↦ y i + θ * (x i - y i)) = fun i ↦ (1 - θ) * y i + θ * x i := by
      ext i; ring
    have hc := (isConvexFunOn_def Q f).mp hf y hy x hx θ hθ.1.le hθ.2
    rw [← hline] at hc; exact (div_le_iff₀ hθ.1).mpr (by linarith)
  have hle := le_of_tendsto (tendsto_line_deriv hd) hev
  rw [bregmanDiv_def]; linarith

/-- One step of composite Online Mirror Descent (`alg:onlineMD`). -/
def IsOMDStep {d : ℕ} (Q : Set (Fin d → ℝ)) (g₁ g₂ h : (Fin d → ℝ) → ℝ)
    (grad₁ gradH : (Fin d → ℝ) → Fin d → ℝ) (η : ℝ) (xPrev xCurr : Fin d → ℝ) : Prop :=
  xCurr ∈ Q ∧ ∀ x ∈ Q,
    g₁ xPrev + vecInner (grad₁ xPrev) (fun i ↦ xCurr i - xPrev i) + g₂ xCurr +
        η⁻¹ * bregmanDiv h gradH xCurr xPrev ≤
      g₁ xPrev + vecInner (grad₁ xPrev) (fun i ↦ x i - xPrev i) + g₂ x +
        η⁻¹ * bregmanDiv h gradH x xPrev

/-- Characterization of `IsOMDStep`. -/
theorem isOMDStep_def {d : ℕ} (Q : Set (Fin d → ℝ)) (g₁ g₂ h : (Fin d → ℝ) → ℝ)
    (grad₁ gradH : (Fin d → ℝ) → Fin d → ℝ) (η : ℝ) (xPrev xCurr : Fin d → ℝ) :
    IsOMDStep Q g₁ g₂ h grad₁ gradH η xPrev xCurr ↔
      xCurr ∈ Q ∧ ∀ x ∈ Q,
        g₁ xPrev + vecInner (grad₁ xPrev) (fun i ↦ xCurr i - xPrev i) + g₂ xCurr +
            η⁻¹ * bregmanDiv h gradH xCurr xPrev ≤
          g₁ xPrev + vecInner (grad₁ xPrev) (fun i ↦ x i - xPrev i) + g₂ x +
            η⁻¹ * bregmanDiv h gradH x xPrev := (Iff.rfl)

/-- Single-step inequality for composite OMD (`prop:OMD`, `main.tex:767`). -/
theorem omd_single_step_le {d : ℕ} {Q : Set (Fin d → ℝ)}
    {g₁ g₂ h : (Fin d → ℝ) → ℝ} {grad₁ gradH : (Fin d → ℝ) → Fin d → ℝ}
    {L : ℝ} {xPrev xCurr x : Fin d → ℝ}
    (hQ : Convex ℝ Q) (hxPrev : xPrev ∈ Q) (hx : x ∈ Q) (hL : 0 < L)
    (hStep : IsOMDStep Q g₁ g₂ h grad₁ gradH L⁻¹ xPrev xCurr)
    (hh_deriv : HasDerivAt (fun θ : ℝ ↦ h (fun i ↦ xCurr i + θ * (x i - xCurr i)))
      (vecInner (gradH xCurr) (fun i ↦ x i - xCurr i)) 0)
    (hg₁_lb : g₁ xPrev + vecInner (grad₁ xPrev) (fun i ↦ x i - xPrev i) ≤ g₁ x)
    (hg₁_smooth : IsRelativelySmoothOn Q g₁ h grad₁ gradH L)
    (hg₂_conv : IsConvexFunOn Q g₂) :
    (g₁ xCurr + g₂ xCurr) - (g₁ x + g₂ x) ≤
      L * bregmanDiv h gradH x xPrev - L * bregmanDiv h gradH x xCurr := by
  obtain ⟨hxCurr, hmin⟩ := (isOMDStep_def _ _ _ _ _ _ _ _ _).mp hStep
  let A : ℝ := vecInner (grad₁ xPrev) (fun i ↦ x i - xCurr i) + (g₂ x - g₂ xCurr)
  let B : ℝ := vecInner (gradH xPrev) (fun i ↦ x i - xCurr i)
  have htend := tendsto_const_nhds (x := A) |>.add (tendsto_const_nhds (x := L) |>.mul
    ((tendsto_line_deriv hh_deriv).sub (tendsto_const_nhds (x := B))))
  have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ A + L * ((h (fun i ↦ xCurr i + θ * (x i - xCurr i)) - h xCurr) / θ - B) := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
    let z : Fin d → ℝ := fun i ↦ xCurr i + θ * (x i - xCurr i)
    have hzQ : z ∈ Q := by
      rw [show z = (1 - θ) • xCurr + θ • x from by
        ext i; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
      exact hQ hxCurr hx (sub_nonneg.mpr hθ.2) hθ.1.le (sub_add_cancel 1 θ)
    have hopt := hmin z hzQ; rw [show (L⁻¹)⁻¹ = L from by field_simp [hL.ne']] at hopt
    have hlin1 : vecInner (grad₁ xPrev) (fun i ↦ z i - xPrev i) -
        vecInner (grad₁ xPrev) (fun i ↦ xCurr i - xPrev i) =
          θ * vecInner (grad₁ xPrev) (fun i ↦ x i - xCurr i) := by
      simp only [vecInner_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [z]; ring
    have hg₂_step : g₂ z - g₂ xCurr ≤ θ * (g₂ x - g₂ xCurr) := by
      have hzc : z = fun i ↦ (1 - θ) * xCurr i + θ * x i := by ext i; simp only [z]; ring
      have hc := (isConvexFunOn_def Q g₂).mp hg₂_conv xCurr hxCurr x hx θ hθ.1.le hθ.2
      rw [← hzc] at hc; linarith
    have hbreg : bregmanDiv h gradH z xPrev - bregmanDiv h gradH xCurr xPrev =
        h z - h xCurr - θ * B := by
      simp only [bregmanDiv_def, B, vecInner_def, Finset.mul_sum]
      have hsub : (∑ i, gradH xPrev i * (z i - xPrev i)) -
            ∑ i, gradH xPrev i * (xCurr i - xPrev i) =
          ∑ i, θ * (gradH xPrev i * (x i - xCurr i)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [z]; ring
      linarith
    have hdiv : θ * ((h z - h xCurr) / θ - B) = h z - h xCurr - θ * B := by field_simp [hθ.1.ne']
    exact nonneg_of_mul_nonneg_right (by
      rw [mul_add, mul_left_comm θ L, hdiv, ← hbreg]; dsimp [A]; rw [mul_add, ← hlin1]; linarith)
      hθ.1
  have hopt_fo := ge_of_tendsto htend hev
  have hB : vecInner (fun i ↦ gradH xCurr i - gradH xPrev i) (fun i ↦ x i - xCurr i) =
      vecInner (gradH xCurr) (fun i ↦ x i - xCurr i) - B := by
    simp only [B, vecInner_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h3p_h := bregmanDiv_three_point h gradH x xCurr xPrev
  have hsplit : vecInner (grad₁ xPrev) (fun i ↦ x i - xCurr i) =
      vecInner (grad₁ xPrev) (fun i ↦ x i - xPrev i) -
        vecInner (grad₁ xPrev) (fun i ↦ xCurr i - xPrev i) := by
    simp only [vecInner_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgrad_g₁ : vecInner (grad₁ xPrev) (fun i ↦ x i - xCurr i) ≤
      g₁ x - g₁ xCurr + bregmanDiv g₁ grad₁ xCurr xPrev := by
    rw [hsplit, bregmanDiv_def]; linarith
  have hsm := (isRelativelySmoothOn_def Q g₁ h grad₁ gradH L).mp hg₁_smooth xCurr hxCurr xPrev
    hxPrev
  dsimp [A] at hopt_fo; rw [hB] at h3p_h; nlinarith

/-- Convergence guarantees for Online Mirror Descent (`prop:OMD`, `eq:onlineMD`,
`main.tex:758-762`): monotone step decrease and `O(1 / T)` averaged regret bound. -/
theorem omd_guarantees {d : ℕ} {Q : Set (Fin d → ℝ)}
    {g₁ g₂ : ℕ → (Fin d → ℝ) → ℝ} {h : (Fin d → ℝ) → ℝ}
    {grad₁ : ℕ → (Fin d → ℝ) → Fin d → ℝ} {gradH : (Fin d → ℝ) → Fin d → ℝ}
    {L : ℝ} {x : ℕ → Fin d → ℝ}
    (hQ : Convex ℝ Q) (hx₀ : x 0 ∈ Q) (hL : 0 < L)
    (hStep : ∀ t ≥ 1, IsOMDStep Q (g₁ t) (g₂ t) h (grad₁ t) gradH L⁻¹ (x (t - 1)) (x t))
    (hh_deriv : ∀ t ≥ 1, ∀ z ∈ Q,
      HasDerivAt (fun θ : ℝ ↦ h (fun i ↦ x t i + θ * (z i - x t i)))
        (vecInner (gradH (x t)) (fun i ↦ z i - x t i)) 0)
    (hh_nonneg : ∀ a ∈ Q, ∀ b ∈ Q, 0 ≤ bregmanDiv h gradH a b)
    (hg₁_lb : ∀ t ≥ 1, ∀ z ∈ Q,
      g₁ t (x (t - 1)) + vecInner (grad₁ t (x (t - 1))) (fun i ↦ z i - x (t - 1) i) ≤ g₁ t z)
    (hg₁_smooth : ∀ t ≥ 1, IsRelativelySmoothOn Q (g₁ t) h (grad₁ t) gradH L)
    (hg₂_conv : ∀ t ≥ 1, IsConvexFunOn Q (g₂ t)) :
    (∀ t ≥ 1, g₁ t (x t) + g₂ t (x t) ≤ g₁ t (x (t - 1)) + g₂ t (x (t - 1))) ∧
      ∀ T ≥ 1, ∀ z ∈ Q,
        ((1 : ℝ) / T) * ∑ t ∈ Finset.Icc 1 T,
            ((g₁ t (x t) + g₂ t (x t)) - (g₁ t z + g₂ t z)) ≤
          L * bregmanDiv h gradH z (x 0) / T := by
  have hx_mem : ∀ t : ℕ, x t ∈ Q := fun t ↦ by
    induction t with
    | zero => exact hx₀
    | succ t _ => exact ((isOMDStep_def _ _ _ _ _ _ _ _ _).mp (hStep (t + 1) (by omega))).1
  have hsingle : ∀ t ≥ 1, ∀ z ∈ Q, (g₁ t (x t) + g₂ t (x t)) - (g₁ t z + g₂ t z) ≤
      L * bregmanDiv h gradH z (x (t - 1)) - L * bregmanDiv h gradH z (x t) :=
    fun t ht z hz ↦ omd_single_step_le hQ (hx_mem (t - 1)) hz hL (hStep t ht)
      (hh_deriv t ht z hz) (hg₁_lb t ht z hz) (hg₁_smooth t ht) (hg₂_conv t ht)
  refine ⟨fun t ht ↦ ?_, fun T hT z hz ↦ ?_⟩
  · have hstep := hsingle t ht (x (t - 1)) (hx_mem (t - 1))
    rw [bregmanDiv_self] at hstep
    linarith [mul_nonneg hL.le (hh_nonneg (x (t - 1)) (hx_mem (t - 1)) (x t) (hx_mem t))]
  · have hsum_le := sum_Icc_telescope_le (f := fun k ↦ L * bregmanDiv h gradH z (x k))
      (fun k hk ↦ hsingle k hk z hz) T
    have hD_nn := mul_nonneg hL.le (hh_nonneg z hz (x T) (hx_mem T))
    rw [one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hT)]; linarith

/-! ### Relative smoothness of marginal KL (`lem:relative-smoothness`, `main.tex:773-775`) -/

/-- Exact Bregman identity for `π ↦ KL(π 1 | p)` (`main.tex:773`). -/
theorem kl_rowMarginals_bregman_eq {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ}
    (hγ : ∀ i j, 0 < γ i j) (hp : ∀ i, 0 < p i) :
    klVec (rowMarginals π) p - klVec (rowMarginals γ) p -
        ∑ i, ∑ j, (π i j - γ i j) * Real.log (rowMarginals γ i / p i) =
      klVec (rowMarginals π) (rowMarginals γ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [klVec_def, rowMarginals_apply]
  · have : NeZero n := ⟨hn.ne'⟩
    have hγ_row : ∀ i, 0 < rowMarginals γ i := fun i ↦ by
      rw [rowMarginals_apply]; exact Finset.sum_pos (fun j _ ↦ hγ i j) Finset.univ_nonempty
    have h3 := klVec_three_point (x := rowMarginals π) hγ_row hp
    have hlin : ∑ i, (rowMarginals π i - rowMarginals γ i) * Real.log (rowMarginals γ i / p i) =
        ∑ i, ∑ j, (π i j - γ i j) * Real.log (rowMarginals γ i / p i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [rowMarginals_apply, rowMarginals_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
    linarith

/-- `1`-relative smoothness of `π ↦ KL(π 1 | p)` with respect to `klMat`
(`lem:relative-smoothness`). -/
theorem kl_rowMarginals_relSmooth {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ}
    (hπ : ∀ i j, 0 ≤ π i j) (hγ : ∀ i j, 0 < γ i j) (hp : ∀ i, 0 < p i) :
    klVec (rowMarginals π) p - klVec (rowMarginals γ) p -
        ∑ i, ∑ j, (π i j - γ i j) * Real.log (rowMarginals γ i / p i) ≤
      klMat π γ := by
  rw [kl_rowMarginals_bregman_eq hγ hp]; exact klVec_rowMarginals_le_klMat hπ hγ

/-- Exact Bregman identity for `π ↦ KL(πᵀ 1 | q)`. -/
theorem kl_colMarginals_bregman_eq {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ} {q : Fin n → ℝ}
    (hγ : ∀ i j, 0 < γ i j) (hq : ∀ j, 0 < q j) :
    klVec (colMarginals π) q - klVec (colMarginals γ) q -
        ∑ i, ∑ j, (π i j - γ i j) * Real.log (colMarginals γ j / q j) =
      klVec (colMarginals π) (colMarginals γ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [klVec_def, colMarginals_apply]
  · have : NeZero m := ⟨hm.ne'⟩
    have hγ_col : ∀ j, 0 < colMarginals γ j := fun j ↦ by
      rw [colMarginals_apply]; exact Finset.sum_pos (fun i _ ↦ hγ i j) Finset.univ_nonempty
    have h3 := klVec_three_point (x := colMarginals π) hγ_col hq
    have hlin : ∑ j, (colMarginals π j - colMarginals γ j) * Real.log (colMarginals γ j / q j) =
        ∑ i, ∑ j, (π i j - γ i j) * Real.log (colMarginals γ j / q j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [colMarginals_apply, colMarginals_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
    linarith

/-- `1`-relative smoothness of `π ↦ KL(πᵀ 1 | q)` with respect to `klMat`. -/
theorem kl_colMarginals_relSmooth {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ} {q : Fin n → ℝ}
    (hπ : ∀ i j, 0 ≤ π i j) (hγ : ∀ i j, 0 < γ i j) (hq : ∀ j, 0 < q j) :
    klVec (colMarginals π) q - klVec (colMarginals γ) q -
        ∑ i, ∑ j, (π i j - γ i j) * Real.log (colMarginals γ j / q j) ≤
      klMat π γ := by
  rw [kl_colMarginals_bregman_eq hγ hq]; exact klVec_colMarginals_le_klMat hπ hγ

/-- `2`-relative smoothness of `π ↦ KL(π 1 | p) + KL(πᵀ 1 | q)` (`main.tex:634`). -/
theorem kl_rowColMarginals_relSmooth {m n : ℕ} {π γ : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hπ : ∀ i j, 0 ≤ π i j) (hγ : ∀ i j, 0 < γ i j)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    (klVec (rowMarginals π) p + klVec (colMarginals π) q) -
        (klVec (rowMarginals γ) p + klVec (colMarginals γ) q) -
        ∑ i, ∑ j, (π i j - γ i j) *
          (Real.log (rowMarginals γ i / p i) + Real.log (colMarginals γ j / q j)) ≤
      2 * klMat π γ := by
  simp only [mul_add, Finset.sum_add_distrib]
  linarith [kl_rowMarginals_relSmooth hπ hγ hp, kl_colMarginals_relSmooth hπ hγ hq]

/-! ### Annealed Sinkhorn positivity, feasibility, and Sinkhorn bridge -/

/-- Any vector in the open probability simplex lives in a nonempty dimension. -/
theorem InOpenSimplex.neZero {d : ℕ} {p : Fin d → ℝ} (hp : InOpenSimplex p) : NeZero d := by
  refine ⟨fun h0 ↦ ?_⟩; subst h0
  have hsum := ((inOpenSimplex_def p).mp hp).2; simp at hsum

/-- Nonnegativity of Annealed Sinkhorn scaling factors when `p ≥ 0` and `q ≥ 0`. -/
theorem annealedSinkhornFactors_nonneg {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (t : ℕ) :
    (∀ i, 0 ≤ (annealedSinkhornFactors c p q β t).a i) ∧
      (∀ j, 0 ≤ (annealedSinkhornFactors c p q β t).b j) := by
  induction t with
  | zero => simp [annealedSinkhornFactors_zero, zero_le_one]
  | succ t ih =>
    have ha : ∀ i, 0 ≤ (annealedSinkhornFactors c p q β (t + 1)).a i := fun i ↦ by
      rw [annealedSinkhornFactors_succ_a]
      exact div_nonneg (hp i) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (gibbsKernel_pos _ _ _ _).le (ih.2 j))
    exact ⟨ha, fun j ↦ by
      rw [annealedSinkhornFactors_succ_b]
      exact div_nonneg (hq j) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (gibbsKernel_pos _ _ _ _).le (ha i))⟩

/-- Strict positivity of Annealed Sinkhorn scaling factors when `p > 0`, `q > 0`, `m, n ≥ 1`. -/
theorem annealedSinkhornFactors_pos {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (t : ℕ) :
    (∀ i, 0 < (annealedSinkhornFactors c p q β t).a i) ∧
      (∀ j, 0 < (annealedSinkhornFactors c p q β t).b j) := by
  induction t with
  | zero => simp [annealedSinkhornFactors_zero, zero_lt_one]
  | succ t ih =>
    have ha : ∀ i, 0 < (annealedSinkhornFactors c p q β (t + 1)).a i := fun i ↦ by
      rw [annealedSinkhornFactors_succ_a]; exact div_pos (hp i) (sum_gibbs_row_pos _ _ ih.2 i)
    exact ⟨ha, fun j ↦ by
      rw [annealedSinkhornFactors_succ_b]; exact div_pos (hq j) (sum_gibbs_col_pos _ _ ha j)⟩

/-- Entrywise nonnegativity of Annealed Sinkhorn plans when `p ≥ 0` and `q ≥ 0`. -/
theorem annealedSinkhornPlan_nonneg {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (t : ℕ) (i : Fin m) (j : Fin n) :
    0 ≤ annealedSinkhornPlan c p q β t i j := by
  have hf := annealedSinkhornFactors_nonneg c β hp hq t
  rw [annealedSinkhornPlan_def, diagScale_apply]
  exact mul_nonneg (mul_nonneg (hf.1 i) (gibbsKernel_pos _ _ _ _).le) (hf.2 j)

/-- Strict entrywise positivity of Annealed Sinkhorn plans when `p > 0`, `q > 0`, `m, n ≥ 1`. -/
theorem annealedSinkhornPlan_pos {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (t : ℕ) (i : Fin m) (j : Fin n) :
    0 < annealedSinkhornPlan c p q β t i j := by
  have hf := annealedSinkhornFactors_pos c β hp hq t
  rw [annealedSinkhornPlan_def, diagScale_apply]
  exact mul_pos (mul_pos (hf.1 i) (gibbsKernel_pos _ _ _ _)) (hf.2 j)

/-- For every `t ≥ 1`, Annealed Sinkhorn iterates satisfy `π_t ∈ Γ(*, q)`. -/
theorem annealedSinkhornPlan_inRowFreePolytope {m n : ℕ} [NeZero m]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 ≤ q j) {t : ℕ} (ht : 1 ≤ t) :
    InRowFreePolytope q (annealedSinkhornPlan c p q β t) := by
  refine (inRowFreePolytope_def _ _).mpr ⟨fun i j ↦
    annealedSinkhornPlan_nonneg c β (fun i' ↦ (hp i').le) hq t i j, fun j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 j
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one]
    by_cases hq_zero : ∀ j', q j' = 0
    · have hb0 : (annealedSinkhornFactors c p q β (s + 1)).b j = 0 := by
        rw [annealedSinkhornFactors_succ_b, hq_zero j, zero_div]
      rw [colMarginals_apply]; simp [annealedSinkhornPlan_def, diagScale_apply, hb0, hq_zero j]
    · push Not at hq_zero; obtain ⟨j₀, hj₀_ne⟩ := hq_zero
      have hj₀ : 0 < q j₀ := lt_of_le_of_ne (hq j₀) (Ne.symm hj₀_ne)
      have hsupp : ∀ k : ℕ, (∀ i, 0 < (annealedSinkhornFactors c p q β k).a i) ∧
          0 < (annealedSinkhornFactors c p q β k).b j₀ := fun k ↦ by
        induction k with
        | zero => simp [annealedSinkhornFactors_zero, zero_lt_one]
        | succ k ih =>
          have ha : ∀ i, 0 < (annealedSinkhornFactors c p q β (k + 1)).a i := fun i ↦ by
            rw [annealedSinkhornFactors_succ_a]
            refine div_pos (hp i) (lt_of_lt_of_le (mul_pos (gibbsKernel_pos _ _ _ _) ih.2)
              (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (gibbsKernel_pos _ _ _ _).le
                ((annealedSinkhornFactors_nonneg c β (fun i' ↦ (hp i').le) hq k).2 j'))
                (Finset.mem_univ j₀)))
          exact ⟨ha, by
            rw [annealedSinkhornFactors_succ_b]
            exact div_pos hj₀ (sum_gibbs_col_pos _ _ ha j₀)⟩
      have hden_pos := sum_gibbs_col_pos (β (s + 1)) c (hsupp (s + 1)).1 j
      rw [colMarginals_apply, show ∑ i, annealedSinkhornPlan c p q β (s + 1) i j =
          (∑ i, gibbsKernel (β (s + 1)) c i j * (annealedSinkhornFactors c p q β (s + 1)).a i) *
            (annealedSinkhornFactors c p q β (s + 1)).b j from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [annealedSinkhornPlan_def, diagScale_apply]; ring]
      rw [annealedSinkhornFactors_succ_b]; exact mul_div_cancel₀ _ hden_pos.ne'

/-- For every `t ≥ 1`, if `q ∈ Δ_n` and `p > 0`, Annealed Sinkhorn iterates lie in `Δ_{m × n}`. -/
theorem annealedSinkhornPlan_inMatSimplex {m n : ℕ} [NeZero m]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : InSimplex q) {t : ℕ} (ht : 1 ≤ t) :
    InMatSimplex (annealedSinkhornPlan c p q β t) :=
  (annealedSinkhornPlan_inRowFreePolytope c β hp ((inSimplex_def q).mp hq).1 ht).inMatSimplex hq

/-- With constant schedule `β_t = β₀`, `b_t` equals `t` iterations of `Matrix.sinkhornStep`. -/
theorem annealedSinkhornFactors_const_b {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β₀ : ℝ) (t : ℕ) :
    (annealedSinkhornFactors c p q (fun _ ↦ β₀) t).b =
      ((gibbsKernel β₀ c)ᵀ.sinkhornStep q p)^[t] (fun _ ↦ 1) := by
  induction t with
  | zero => simp [annealedSinkhornFactors_zero]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]; ext j
    rw [annealedSinkhornFactors_succ_b, Matrix.sinkhornStep_def, Matrix.sinkhornUpdate_apply]
    have ha : (annealedSinkhornFactors c p q (fun _ ↦ β₀) (t + 1)).a =
        ((gibbsKernel β₀ c)ᵀ)ᵀ.sinkhornUpdate p
          (annealedSinkhornFactors c p q (fun _ ↦ β₀) t).b := by
      ext i; rw [annealedSinkhornFactors_succ_a, Matrix.sinkhornUpdate_apply,
        Matrix.transpose_transpose, Matrix.mulVec_apply_eq_sum]
    rw [← ha, Matrix.mulVec_apply_eq_sum]; simp only [Matrix.transpose_apply]

/-- With constant schedule `β_t = β₀` and `t ≥ 1`,
`a_t` is `Matrix.sinkhornUpdate` of `b_{t-1}`. -/
theorem annealedSinkhornFactors_const_a {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β₀ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (annealedSinkhornFactors c p q (fun _ ↦ β₀) t).a =
      (gibbsKernel β₀ c).sinkhornUpdate p
        (((gibbsKernel β₀ c)ᵀ.sinkhornStep q p)^[t - 1] (fun _ ↦ 1)) := by
  cases t with
  | zero => omega
  | succ s =>
    simp only [Nat.add_sub_cancel, ← annealedSinkhornFactors_const_b]; ext i
    rw [annealedSinkhornFactors_succ_a, Matrix.sinkhornUpdate_apply, Matrix.mulVec_apply_eq_sum]

/-- Correspondence between constant-schedule Annealed Sinkhorn plans and `Matrix.sinkhornPlan`. -/
theorem annealedSinkhornPlan_const_eq_sinkhornPlan {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β₀ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (annealedSinkhornPlan c p q (fun _ ↦ β₀) t)ᵀ =
      (gibbsKernel β₀ c)ᵀ.sinkhornPlan q p
        (((gibbsKernel β₀ c)ᵀ.sinkhornStep q p)^[t - 1] (fun _ ↦ 1)) := by
  cases t with
  | zero => omega
  | succ s =>
    ext j i; rw [Matrix.transpose_apply, annealedSinkhornPlan_def, diagScale_apply,
      Matrix.sinkhornPlan_apply, Matrix.transpose_apply,
      annealedSinkhornFactors_const_a c p q β₀ ht, annealedSinkhornFactors_const_b]
    simp only [Nat.add_sub_cancel]
    rw [Function.iterate_succ_apply', Matrix.sinkhornStep_def, Matrix.transpose_transpose]; ring

/-! ### Online mirror descent equivalence and guarantees (`lem:OMD-sinkhorn`) -/

private lemma diagScale_gibbs_pos {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) {a : Fin m → ℝ}
    {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (β : ℝ) (i : Fin m) (j : Fin n) :
    0 < diagScale a (gibbsKernel β c) b i j := by
  rw [diagScale_apply]; exact mul_pos (mul_pos (ha i) (gibbsKernel_pos _ _ _ _)) (hb j)

private lemma kl_omd_step_pair {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    {aPrev : Fin m → ℝ} {bPrev : Fin n → ℝ} (haPrev : ∀ i, 0 < aPrev i)
    (hbPrev : ∀ j, 0 < bPrev j) (βPrev βCurr : ℝ)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π) :
    let γ := diagScale aPrev (gibbsKernel βPrev c) bPrev
    let aNext : Fin m → ℝ := fun i ↦ p i / (∑ j, gibbsKernel βPrev c i j * bPrev j)
    let bNext : Fin n → ℝ := fun j ↦ q j / (∑ i, gibbsKernel βCurr c i j * aNext i)
    let πNext := diagScale aNext (gibbsKernel βCurr c) bNext
    (((βCurr - βPrev) * matInner c πNext +
        ∑ i, ∑ j, πNext i j * Real.log (rowMarginals γ i / p i) + klMat πNext γ) +
        klMat π πNext =
      (βCurr - βPrev) * matInner c π +
        ∑ i, ∑ j, π i j * Real.log (rowMarginals γ i / p i) + klMat π γ) ∧
    (omdStepObj c p (βCurr - βPrev) πNext - omdStepObj c p (βCurr - βPrev) π ≤
      klMat π γ - klMat π πNext) := by
  intro γ aNext bNext πNext
  obtain ⟨hπ0, hπ_col⟩ := (inRowFreePolytope_def _ _).mp hπ
  have haNext : ∀ i, 0 < aNext i := fun i ↦ div_pos (hp i) (sum_gibbs_row_pos βPrev c hbPrev i)
  have hbNext : ∀ j, 0 < bNext j := fun j ↦ div_pos (hq j) (sum_gibbs_col_pos βCurr c haNext j)
  have hγ_pos : ∀ i j, 0 < γ i j := fun i j ↦ diagScale_gibbs_pos c haPrev hbPrev βPrev i j
  have hπNext_pos : ∀ i j, 0 < πNext i j :=
    fun i j ↦ diagScale_gibbs_pos c haNext hbNext βCurr i j
  have hrow_γ : ∀ i, rowMarginals γ i = aPrev i * ∑ j, gibbsKernel βPrev c i j * bPrev j :=
    fun i ↦ by
      rw [rowMarginals_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [γ, diagScale_apply]; ring
  have hcol_πNext : ∀ j, colMarginals πNext j = q j := fun j ↦ by
    rw [colMarginals_apply, show ∑ i, πNext i j =
        (∑ i, gibbsKernel βCurr c i j * aNext i) * bNext j from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [πNext, diagScale_apply]; ring]
    exact mul_div_cancel₀ _ (sum_gibbs_col_pos βCurr c haNext j).ne'
  have hγ_row : ∀ i, 0 < rowMarginals γ i := fun i ↦ by
    rw [rowMarginals_apply]; exact Finset.sum_pos (fun j' _ ↦ hγ_pos i j') Finset.univ_nonempty
  have hcell : ∀ i j, (βCurr - βPrev) * c i j + Real.log (rowMarginals γ i / p i) +
      Real.log (πNext i j / γ i j) = Real.log (bNext j / bPrev j) := fun i j ↦ by
    have ha_ratio : aNext i / aPrev i * (rowMarginals γ i / p i) = 1 := by
      rw [hrow_γ i]; dsimp [aNext]; field_simp [(hp i).ne', (haPrev i).ne']
      exact div_self (sum_gibbs_row_pos βPrev c hbPrev i).ne'
    have hlog_a : Real.log (rowMarginals γ i / p i) + Real.log (aNext i / aPrev i) = 0 := by
      rw [← Real.log_mul (div_pos (hγ_row i) (hp i)).ne'
        (div_pos (haNext i) (haPrev i)).ne', mul_comm, ha_ratio, Real.log_one]
    have hratio : πNext i j / γ i j =
        (aNext i / aPrev i) * Real.exp (-(βCurr - βPrev) * c i j) * (bNext j / bPrev j) := by
      simp only [πNext, γ, diagScale_apply, gibbsKernel_apply]
      rw [show -βCurr * c i j = -(βCurr - βPrev) * c i j + (-βPrev * c i j) from by ring,
        Real.exp_add]
      field_simp [(haPrev i).ne', (hbPrev j).ne', (Real.exp_pos (-βPrev * c i j)).ne']
    rw [hratio, Real.log_mul (mul_pos (div_pos (haNext i) (haPrev i)) (Real.exp_pos _)).ne'
      (div_pos (hbNext j) (hbPrev j)).ne',
      Real.log_mul (div_pos (haNext i) (haPrev i)).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  have hzero : ∑ i, ∑ j, (π i j - πNext i j) * ((βCurr - βPrev) * c i j +
      Real.log (rowMarginals γ i / p i) + Real.log (πNext i j / γ i j)) = 0 := by
    calc _ = ∑ i, ∑ j, (π i j - πNext i j) * Real.log (bNext j / bPrev j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcell i j]
      _ = ∑ j, (colMarginals π j - colMarginals πNext j) * Real.log (bNext j / bPrev j) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [colMarginals_apply, colMarginals_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hπ_col j, hcol_πNext j, sub_self, zero_mul]
  have hexpand : ∑ i, ∑ j, (π i j - πNext i j) * ((βCurr - βPrev) * c i j +
        Real.log (rowMarginals γ i / p i) + Real.log (πNext i j / γ i j)) =
      ((βCurr - βPrev) * matInner c π - (βCurr - βPrev) * matInner c πNext) +
        ((∑ i, ∑ j, π i j * Real.log (rowMarginals γ i / p i)) -
          ∑ i, ∑ j, πNext i j * Real.log (rowMarginals γ i / p i)) +
        (klMat π γ - klMat πNext γ - klMat π πNext) := by
    rw [klMat_three_point (π := π) hπNext_pos hγ_pos]
    simp only [matInner_def, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hid : ((βCurr - βPrev) * matInner c πNext +
        ∑ i, ∑ j, πNext i j * Real.log (rowMarginals γ i / p i) + klMat πNext γ) +
        klMat π πNext =
      (βCurr - βPrev) * matInner c π +
        ∑ i, ∑ j, π i j * Real.log (rowMarginals γ i / p i) + klMat π γ := by linarith
  refine ⟨hid, ?_⟩
  have hsm := kl_rowMarginals_relSmooth (fun i j ↦ (hπNext_pos i j).le) hγ_pos hp
  have hbreg := kl_rowMarginals_bregman_eq (π := π) hγ_pos hp
  have hkl_nn := klVec_nonneg (a := rowMarginals π) (fun i ↦ by
    rw [rowMarginals_apply]; exact Finset.sum_nonneg fun j _ ↦ hπ0 i j) hγ_row
  simp only [sub_mul, Finset.sum_sub_distrib] at hsm hbreg
  rw [omdStepObj_def, omdStepObj_def]
  dsimp [γ, aNext, bNext, πNext] at hid hsm hbreg ⊢; linarith

private lemma annealedSinkhornPlan_succ_eq {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (s : ℕ) :
    annealedSinkhornPlan c p q β (s + 1) =
      diagScale (fun i ↦ p i / (∑ j, gibbsKernel (β s) c i j *
          (annealedSinkhornFactors c p q β s).b j))
        (gibbsKernel (β (s + 1)) c)
        (fun j ↦ q j / (∑ i, gibbsKernel (β (s + 1)) c i j *
          (p i / (∑ j', gibbsKernel (β s) c i j' *
            (annealedSinkhornFactors c p q β s).b j')))) := by
  ext i j; simp only [annealedSinkhornPlan_def, diagScale_apply,
    annealedSinkhornFactors_succ_b, annealedSinkhornFactors_succ_a]

/-- OMD optimality identity for Annealed Sinkhorn (`lem:OMD-sinkhorn`, `main.tex:258-285`). -/
theorem annealedSinkhornPlan_isOMDStep {m n : ℕ} {c : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ) (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {t : ℕ} (ht : 1 ≤ t) {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π) :
    let πPrev := annealedSinkhornPlan c p q β (t - 1)
    let πCurr := annealedSinkhornPlan c p q β t
    let α := scheduleDiff β t
    (α * matInner c πCurr + ∑ i, ∑ j, πCurr i j * Real.log (rowMarginals πPrev i / p i) +
        klMat πCurr πPrev) + klMat π πCurr =
      α * matInner c π + ∑ i, ∑ j, π i j * Real.log (rowMarginals πPrev i / p i) +
        klMat π πPrev := by
  have := hp.neZero; have := hq.neZero
  cases t with
  | zero => omega
  | succ s =>
    have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
    have hf := annealedSinkhornFactors_pos c β hp' hq' s
    dsimp only; rw [show s + 1 - 1 = s from rfl, scheduleDiff_succ,
      annealedSinkhornPlan_succ_eq, annealedSinkhornPlan_def]
    exact (kl_omd_step_pair c hp' hq' hf.1 hf.2 (β s) (β (s + 1)) hπ).1

/-- Single-step OMD inequality for Annealed Sinkhorn (`lem:OMD-sinkhorn`):
`F_t(π_t) - F_t(π) ≤ KL(π | π_{t-1}) - KL(π | π_t)` for `t ≥ 1` and `π ∈ Γ(*, q)`. -/
theorem omdStepObj_annealedSinkhorn_single_step {m n : ℕ} {c : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ) (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {t : ℕ} (ht : 1 ≤ t) {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π) :
    let πPrev := annealedSinkhornPlan c p q β (t - 1)
    let πCurr := annealedSinkhornPlan c p q β t
    omdStepObj c p (scheduleDiff β t) πCurr - omdStepObj c p (scheduleDiff β t) π ≤
      klMat π πPrev - klMat π πCurr := by
  have := hp.neZero; have := hq.neZero
  cases t with
  | zero => omega
  | succ s =>
    have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
    have hf := annealedSinkhornFactors_pos c β hp' hq' s
    dsimp only; rw [show s + 1 - 1 = s from rfl, scheduleDiff_succ,
      annealedSinkhornPlan_succ_eq, annealedSinkhornPlan_def]
    exact (kl_omd_step_pair c hp' hq' hf.1 hf.2 (β s) (β (s + 1)) hπ).2

/-- Repaired step decrease (`lem:OMD-sinkhorn`, `main.tex:230`): for `t ≥ 2`,
`F_t(π_t) ≤ F_t(π_{t-1})`. (Fails at `t = 1`; see
`omdStepObj_annealedSinkhorn_t1_counterexample`.) -/
theorem omdStepObj_annealedSinkhorn_step_le {m n : ℕ} {c : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ) (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {t : ℕ} (ht : 2 ≤ t) :
    omdStepObj c p (scheduleDiff β t) (annealedSinkhornPlan c p q β t) ≤
      omdStepObj c p (scheduleDiff β t) (annealedSinkhornPlan c p q β (t - 1)) := by
  have := hp.neZero; have := hq.neZero
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have hprev_in := annealedSinkhornPlan_inRowFreePolytope c β hp' (fun j ↦ (hq' j).le)
    (t := t - 1) (by omega)
  have hstep := omdStepObj_annealedSinkhorn_single_step (c := c) β hp hq (t := t) (by omega)
    hprev_in
  have hzero : klMat (annealedSinkhornPlan c p q β (t - 1))
      (annealedSinkhornPlan c p q β (t - 1)) = 0 :=
    (klMat_eq_zero_iff (annealedSinkhornPlan_nonneg c β (fun i ↦ (hp' i).le)
        (fun j ↦ (hq' j).le) (t - 1)) (annealedSinkhornPlan_pos c β hp' hq' (t - 1))).mpr rfl
  have hnonneg := klMat_nonneg (annealedSinkhornPlan_nonneg c β (fun i ↦ (hp' i).le)
    (fun j ↦ (hq' j).le) (t - 1)) (annealedSinkhornPlan_pos c β hp' hq' t)
  linarith

/-- Explicit counterexample at `t = 1` showing `lem:OMD-sinkhorn` (`main.tex:230`) fails at
`t = 1`: all standing hypotheses hold, yet `F_1(π_0) < F_1(π_1)`. -/
theorem omdStepObj_annealedSinkhorn_t1_counterexample :
    let m : ℕ := 2
    let n : ℕ := 2
    let p : Fin m → ℝ := fun _ ↦ 1 / 2
    let q : Fin n → ℝ := fun _ ↦ 1 / 2
    let c : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun _ _ ↦ 10)
    let β : ℕ → ℝ := fun t ↦ (t : ℝ) + 1
    InOpenSimplex p ∧ InOpenSimplex q ∧ IsConcaveSchedule β ∧
      omdStepObj c p (scheduleDiff β 1) (annealedSinkhornPlan c p q β 0) <
        omdStepObj c p (scheduleDiff β 1) (annealedSinkhornPlan c p q β 1) := by
  intro m n p q c β
  have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr ⟨fun _ ↦ by norm_num, by norm_num⟩
  have hq : InOpenSimplex q := (inOpenSimplex_def q).mpr ⟨fun _ ↦ by norm_num, by norm_num⟩
  have hβ : IsConcaveSchedule β := (isConcaveSchedule_def β).mpr
    ⟨fun t ↦ by dsimp [β]; positivity,
     fun a b hab ↦ by dsimp [β]; linarith [Nat.cast_le (α := ℝ).mpr hab], fun t ht ↦ by
      simp only [scheduleDiff_def, β, Nat.add_sub_cancel, Nat.cast_sub ht, Nat.cast_one]
      norm_num⟩
  refine ⟨hp, hq, hβ, ?_⟩
  have hα1 : scheduleDiff β 1 = 1 := by simp only [scheduleDiff_succ, β]; norm_num
  have hπ0_entry : ∀ i j, annealedSinkhornPlan c p q β 0 i j = Real.exp (-10) := fun i j ↦ by
    simp only [annealedSinkhornPlan_def, annealedSinkhornFactors_zero, diagScale_apply,
      gibbsKernel_apply, β, c, Matrix.of_apply]; norm_num
  have hπ0_lt : omdStepObj c p (scheduleDiff β 1) (annealedSinkhornPlan c p q β 0) < 10 := by
    have hrow0 : ∀ i, rowMarginals (annealedSinkhornPlan c p q β 0) i = 2 * Real.exp (-10) :=
      fun i ↦ by
        rw [rowMarginals_apply]; dsimp only [n]; simp only [hπ0_entry, Fin.sum_univ_two]; ring
    have hlog : Real.log (4 * Real.exp (-10)) = Real.log 4 - 10 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
    have hval0 : omdStepObj c p (scheduleDiff β 1) (annealedSinkhornPlan c p q β 0) =
        1 + 4 * Real.exp (-10) * (Real.log 4 - 1) := by
      rw [hα1, omdStepObj_def, matInner_def, klVec_def]; dsimp only [m, n]
      simp only [hπ0_entry, hrow0, Fin.sum_univ_two]
      simp only [c, p, Matrix.of_apply, show (2 * Real.exp (-10)) / (1 / 2 : ℝ) =
        4 * Real.exp (-10) from by ring, hlog]; ring
    have hexp_le : Real.exp (-10) ≤ 1 / 11 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (10 : ℝ)])
    have h1 : 4 * Real.exp (-10) * (Real.log 4 - 1) ≤ 4 * Real.exp (-10) * 2 :=
      mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]) (by positivity)
    linarith [show 4 * Real.exp (-10) * 2 ≤ 4 * (1 / 11) * 2 from by gcongr]
  have hπ1_entry : ∀ i j, annealedSinkhornPlan c p q β 1 i j = 1 / 4 := fun i j ↦ by
    have ha1 : ∀ i', (annealedSinkhornFactors c p q β 1).a i' = 1 / (4 * Real.exp (-10)) :=
      fun i' ↦ by
        rw [annealedSinkhornFactors_succ_a, annealedSinkhornFactors_zero]; dsimp only [n]
        simp only [p, gibbsKernel_apply, β, c, Matrix.of_apply, Fin.sum_univ_two]; norm_num; ring
    have h20 : Real.exp (-2 * 10 : ℝ) = Real.exp (-10) * Real.exp (-10) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb1 : ∀ j', (annealedSinkhornFactors c p q β 1).b j' = (Real.exp (-10))⁻¹ := fun j' ↦ by
      rw [annealedSinkhornFactors_succ_b]; dsimp only [m]
      simp only [q, ha1, gibbsKernel_apply, β, c, Matrix.of_apply, Fin.sum_univ_two]
      rw [show -(((0 + 1 : ℕ) : ℝ) + 1) * 10 = -2 * 10 from by norm_num, h20]
      field_simp [(Real.exp_pos (-10)).ne']; ring
    rw [annealedSinkhornPlan_def, diagScale_apply, ha1, hb1, gibbsKernel_apply,
      show -β 1 * c i j = -2 * 10 from by simp only [β, c, Matrix.of_apply]; norm_num, h20]
    field_simp [(Real.exp_pos (-10)).ne']
  have hπ1_val : omdStepObj c p (scheduleDiff β 1) (annealedSinkhornPlan c p q β 1) = 10 := by
    rw [hα1, omdStepObj_def, matInner_def, klVec_def]
    have hrow1 : ∀ i, rowMarginals (annealedSinkhornPlan c p q β 1) i = p i := fun i ↦ by
      rw [rowMarginals_apply]; dsimp only [n]
      simp only [hπ1_entry, Fin.sum_univ_two, p]; norm_num
    dsimp only [m, n]; simp only [hπ1_entry, hrow1, Fin.sum_univ_two, c, p, Matrix.of_apply]
    norm_num
  linarith

/-- Negation of the literal `t ≥ 1` step-decrease claim in `lem:OMD-sinkhorn` (`main.tex:230`). -/
theorem not_forall_omdStepObj_annealedSinkhorn_step_le_one :
    ¬ ∀ (m n : ℕ) (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ)
        (β : ℕ → ℝ), InOpenSimplex p → InOpenSimplex q → IsConcaveSchedule β →
        omdStepObj c p (scheduleDiff β 1) (annealedSinkhornPlan c p q β 1) ≤
          omdStepObj c p (scheduleDiff β 1) (annealedSinkhornPlan c p q β 0) := by
  intro hall; obtain ⟨hp, hq, hβ, hlt⟩ := omdStepObj_annealedSinkhorn_t1_counterexample
  have hle := hall 2 2 (Matrix.of fun _ _ ↦ 10) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    (fun t ↦ (t : ℝ) + 1) hp hq hβ
  linarith

/-- Averaged OMD bound for Annealed Sinkhorn (`lem:OMD-sinkhorn`, `eq:OMD-sinkhorn`). -/
theorem omdStepObj_annealedSinkhorn_avg_le {m n : ℕ} {c : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ) (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {t : ℕ} (ht : 1 ≤ t) {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π) :
    ((1 : ℝ) / t) * ∑ k ∈ Finset.Icc 1 t,
        (omdStepObj c p (scheduleDiff β k) (annealedSinkhornPlan c p q β k) -
          omdStepObj c p (scheduleDiff β k) π) ≤
      klMat π (annealedSinkhornPlan c p q β 0) / t := by
  have := hp.neZero; have := hq.neZero
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have hsum_le := sum_Icc_telescope_le
    (f := fun k ↦ klMat π (annealedSinkhornPlan c p q β k))
    (fun k hk ↦ omdStepObj_annealedSinkhorn_single_step (c := c) β hp hq hk hπ) t
  have hkl_nn := klMat_nonneg ((inRowFreePolytope_def _ _).mp hπ).1
    (annealedSinkhornPlan_pos c β hp' hq' t)
  rw [one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr ht)]; linarith

/-- Monotonicity of `(F_t(π_t))_{t ≥ 1}` when `c ≥ 0` and `(α_t)` is nonincreasing. -/
theorem omdStepObj_annealedSinkhorn_antitone {m n : ℕ} {c : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ) (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hc : ∀ i j, 0 ≤ c i j) (hα : ∀ k ≥ 1, scheduleDiff β (k + 1) ≤ scheduleDiff β k) :
    Antitone fun k : ℕ ↦
      omdStepObj c p (scheduleDiff β (k + 1)) (annealedSinkhornPlan c p q β (k + 1)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have hstep := omdStepObj_annealedSinkhorn_step_le (c := c) β hp hq (t := k + 2) (by omega)
  rw [show k + 2 - 1 = k + 1 from rfl] at hstep
  have hinner_nn : 0 ≤ matInner c (annealedSinkhornPlan c p q β (k + 1)) := by
    rw [matInner_def]; exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hc i j) (annealedSinkhornPlan_nonneg c β (fun i' ↦ (hp' i').le)
        (fun j' ↦ (hq' j').le) (k + 1) i j)
  have hα_le := hα (k + 1) (by omega)
  exact hstep.trans (by simp only [omdStepObj_def]; nlinarith)

/-- Pointwise OMD bound when `c ≥ 0` and `(α_t)` is nonincreasing (`eq:OMD-sinkhorn-pos`). -/
theorem omdStepObj_annealedSinkhorn_le_pos {m n : ℕ} {c : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ) (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hc : ∀ i j, 0 ≤ c i j) (hα : ∀ k ≥ 1, scheduleDiff β (k + 1) ≤ scheduleDiff β k)
    {t : ℕ} (ht : 1 ≤ t) {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π) :
    scheduleDiff β t * matInner c (annealedSinkhornPlan c p q β t) +
        klVec (rowMarginals (annealedSinkhornPlan c p q β t)) p ≤
      klVec (rowMarginals π) p + ((β t - β 0) / t) * matInner c π +
        klMat π (annealedSinkhornPlan c p q β 0) / t := by
  have hsum_F_ge := mul_le_sum_Icc_of_antitone
    (f := fun k ↦ omdStepObj c p (scheduleDiff β k) (annealedSinkhornPlan c p q β k))
    (omdStepObj_annealedSinkhorn_antitone (c := c) β hp hq hc hα) ht
  have havg := omdStepObj_annealedSinkhorn_avg_le (c := c) β hp hq ht hπ
  have hsum_π : ∑ k ∈ Finset.Icc 1 t, omdStepObj c p (scheduleDiff β k) π =
      (β t - β 0) * matInner c π + (t : ℝ) * klVec (rowMarginals π) p := by
    simp only [omdStepObj_def, Finset.sum_add_distrib, ← Finset.sum_mul, sum_Icc_scheduleDiff,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right ht_pos,
    Finset.sum_sub_distrib, hsum_π] at havg
  have hdiv : scheduleDiff β t * matInner c (annealedSinkhornPlan c p q β t) +
        klVec (rowMarginals (annealedSinkhornPlan c p q β t)) p ≤
      ((t : ℝ) * klVec (rowMarginals π) p + (β t - β 0) * matInner c π +
          klMat π (annealedSinkhornPlan c p q β 0)) / t := by
    rw [← omdStepObj_def]; exact (le_div_iff₀ ht_pos).mpr (by linarith)
  exact hdiv.trans_eq (by field_simp [ht_pos.ne'])

/-- Standard Sinkhorn KL rate (`eq:sinkhorn-mirror`, `main.tex:242-244`): for constant schedule
`β_t = β₀`, any `π ∈ Γ(p, q)`, and any `a₀ > 0`, `KL(π_t 1 | p) ≤ KL(π | diag(a₀) K_0) / t`. -/
theorem sinkhorn_kl_rate {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β₀ : ℝ) (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {t : ℕ} (ht : 1 ≤ t) {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InTransportPolytope p q π)
    {a₀ : Fin m → ℝ} (ha₀ : ∀ i, 0 < a₀ i) :
    klVec (rowMarginals (annealedSinkhornPlan c p q (fun _ ↦ β₀) t)) p ≤
      klMat π (diagScale a₀ (gibbsKernel β₀ c) (fun _ ↦ 1)) / t := by
  have := hp.neZero; have := hq.neZero
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  let β : ℕ → ℝ := fun _ ↦ β₀
  have hanti : Antitone fun k : ℕ ↦
      klVec (rowMarginals (annealedSinkhornPlan c p q β (k + 1))) p :=
    antitone_nat_of_succ_le fun k ↦ by
      have hstep := omdStepObj_annealedSinkhorn_step_le (c := c) β hp hq (t := k + 2) (by omega)
      rw [show k + 2 - 1 = k + 1 from rfl] at hstep
      simpa only [omdStepObj_def, scheduleDiff_succ, β, sub_self, zero_mul, zero_add] using hstep
  have hkl_π : klVec (rowMarginals π) p = 0 := by
    have hrow : rowMarginals π = p := by
      ext i; rw [rowMarginals_apply]
      exact ((Matrix.hasMarginals_def _ _ _).mp ((inTransportPolytope_def _ _ _).mp hπ).2).1 i
    rw [hrow]; exact (klVec_eq_zero_iff (fun i ↦ (hp' i).le) hp').mpr rfl
  let γ₀ := diagScale a₀ (gibbsKernel β₀ c) (fun _ ↦ 1)
  have hstep1 : klVec (rowMarginals (annealedSinkhornPlan c p q β 1)) p ≤
      klMat π γ₀ - klMat π (annealedSinkhornPlan c p q β 1) := by
    have haux := (kl_omd_step_pair c hp' hq' ha₀ (fun _ ↦ zero_lt_one) β₀ β₀
      hπ.inRowFreePolytope).2
    have h1eq := annealedSinkhornPlan_succ_eq c p q β 0
    simp only [annealedSinkhornFactors_zero, β] at h1eq; dsimp only at haux
    rw [← h1eq, omdStepObj_def, omdStepObj_def, sub_self, zero_mul, zero_add, zero_add,
      hkl_π] at haux; linarith
  have hsum_all : ∑ k ∈ Finset.Icc 1 t, klVec (rowMarginals (annealedSinkhornPlan c p q β k)) p ≤
      klMat π γ₀ - klMat π (annealedSinkhornPlan c p q β t) := by
    have htel := sum_Icc_telescope_le
      (a := fun k ↦ klVec (rowMarginals (annealedSinkhornPlan c p q β k)) p)
      (f := fun k ↦ if k = 0 then klMat π γ₀ else klMat π (annealedSinkhornPlan c p q β k))
      (fun k hk ↦ ?_) t
    · simpa [show t ≠ 0 by omega] using htel
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · simpa only [Nat.sub_self, ↓reduceIte, one_ne_zero] using hstep1
      · have hkm1 : k - 1 ≠ 0 := by omega
        have hk0 : k ≠ 0 := by omega
        simpa only [hkm1, hk0, ↓reduceIte, omdStepObj_def, scheduleDiff_def, β, sub_self,
          zero_mul, zero_add, hkl_π, sub_zero] using
          omdStepObj_annealedSinkhorn_single_step (c := c) β hp hq hk hπ.inRowFreePolytope
  have hkl_nn := klMat_nonneg ((inTransportPolytope_def _ _ _).mp hπ).1
    (annealedSinkhornPlan_pos c β hp' hq' t)
  have hmul_le := mul_le_sum_Icc_of_antitone
    (f := fun k ↦ klVec (rowMarginals (annealedSinkhornPlan c p q β k)) p) hanti ht
  exact (le_div_iff₀ (Nat.cast_pos.mpr ht)).mpr (by linarith)

/-- Infimum form of the standard Sinkhorn KL rate (`eq:sinkhorn-mirror`, `main.tex:242-244`). -/
theorem sinkhorn_kl_rate_sInf {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β₀ : ℝ) (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {t : ℕ} (ht : 1 ≤ t) :
    klVec (rowMarginals (annealedSinkhornPlan c p q (fun _ ↦ β₀) t)) p ≤
      sInf { r : ℝ | ∃ (π : Matrix (Fin m) (Fin n) ℝ) (a₀ : Fin m → ℝ),
        InTransportPolytope p q π ∧ (∀ i, 0 < a₀ i) ∧
          r = klMat π (diagScale a₀ (gibbsKernel β₀ c) (fun _ ↦ 1)) } / t := by
  obtain ⟨hp', hp_sum⟩ := (inOpenSimplex_def p).mp hp
  obtain ⟨hq', hq_sum⟩ := (inOpenSimplex_def q).mp hq
  let πProd : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ p i * q j
  have hπProd : InTransportPolytope p q πProd :=
    (inTransportPolytope_def _ _ _).mpr ⟨fun i j ↦ mul_nonneg (hp' i).le (hq' j).le,
      (Matrix.hasMarginals_def _ _ _).mpr
        ⟨fun i ↦ by simp only [πProd, Matrix.of_apply, ← Finset.mul_sum, hq_sum, mul_one],
         fun j ↦ by simp only [πProd, Matrix.of_apply, ← Finset.sum_mul, hp_sum, one_mul]⟩⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  refine (le_div_iff₀ ht_pos).mpr
    (le_csInf ⟨_, πProd, fun _ ↦ 1, hπProd, fun _ ↦ zero_lt_one, rfl⟩ ?_)
  rintro r ⟨π, a₀, hπ, ha₀, rfl⟩
  linarith [(le_div_iff₀ ht_pos).mp (sinkhorn_kl_rate c β₀ hp hq ht hπ ha₀)]

/-- Joint non-vacuity witness for `omd_guarantees` on `Fin 2 → ℝ` with quadratic Bregman
divergence `h(x) = ∑ i, x_i^2 / 2` and non-constant linear objectives. -/
theorem omd_guarantees_nonvacuity :
    let Q : Set (Fin 2 → ℝ) := Set.univ
    let h : (Fin 2 → ℝ) → ℝ := fun x ↦ ∑ i, x i ^ 2 / 2
    let gradH : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ x
    let g₁ : ℕ → (Fin 2 → ℝ) → ℝ := fun _ x ↦ ∑ i : Fin 2, ((i.val : ℝ) + 1) * x i
    let g₂ : ℕ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let grad₁ : ℕ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ i ↦ (i.val : ℝ) + 1
    let x : ℕ → Fin 2 → ℝ := fun t i ↦ 1 - (t : ℝ) * ((i.val : ℝ) + 1)
    Convex ℝ Q ∧ x 0 ∈ Q ∧ (0 : ℝ) < 1 ∧
      (∀ t ≥ 1, IsOMDStep Q (g₁ t) (g₂ t) h (grad₁ t) gradH (1 : ℝ)⁻¹ (x (t - 1)) (x t)) ∧
      (∀ t ≥ 1, ∀ z ∈ Q,
        HasDerivAt (fun θ : ℝ ↦ h (fun i ↦ x t i + θ * (z i - x t i)))
          (vecInner (gradH (x t)) (fun i ↦ z i - x t i)) 0) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, 0 ≤ bregmanDiv h gradH a b) ∧
      (∀ t ≥ 1, ∀ z ∈ Q,
        g₁ t (x (t - 1)) + vecInner (grad₁ t (x (t - 1))) (fun i ↦ z i - x (t - 1) i) ≤ g₁ t z) ∧
      (∀ t ≥ 1, IsRelativelySmoothOn Q (g₁ t) h (grad₁ t) gradH 1) ∧
      (∀ t ≥ 1, IsConvexFunOn Q (g₂ t)) := by
  intro Q h gradH g₁ g₂ grad₁ x
  have hbreg_h : ∀ a b : Fin 2 → ℝ, bregmanDiv h gradH a b = ∑ i, (a i - b i) ^ 2 / 2 :=
    fun a b ↦ by
      rw [bregmanDiv_def, vecInner_def]
      simp only [h, gradH, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨convex_univ, Set.mem_univ _, zero_lt_one, fun t ht ↦ ?_, fun t _ z _ ↦ ?_,
    fun a _ b _ ↦ ?_, fun t _ z _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · refine (isOMDStep_def _ _ _ _ _ _ _ _ _).mpr ⟨Set.mem_univ _, fun z _ ↦ ?_⟩
    rw [inv_inv, one_mul, hbreg_h, hbreg_h, vecInner_def, vecInner_def]
    simp only [g₁, g₂, grad₁, add_zero, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, zero_add]
    have hx0 : x t 0 = x (t - 1) 0 - 1 := by
      dsimp only [x]; rw [Nat.cast_sub ht, Nat.cast_one]; simp
    have hx1 : x t 1 = x (t - 1) 1 - 2 := by
      dsimp only [x]; rw [Nat.cast_sub ht, Nat.cast_one]; simp; ring
    rw [hx0, hx1]
    nlinarith [sq_nonneg (z 0 - (x (t - 1) 0 - 1)), sq_nonneg (z 1 - (x (t - 1) 1 - 2))]
  · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        HasDerivAt (fun θ : ℝ ↦ (x t i + θ * (z i - x t i)) ^ 2 / 2)
          (gradH (x t) i * (z i - x t i)) 0 := fun i _ ↦ by
      have hlin : HasDerivAt (fun θ : ℝ ↦ x t i + θ * (z i - x t i)) (z i - x t i) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (z i - x t i)).const_add (x t i)
      refine ((hlin.pow 2).div_const 2).congr_deriv ?_
      dsimp only [gradH]; ring
    simpa only [h, vecInner_def] using HasDerivAt.fun_sum hterm
  · rw [hbreg_h]; exact Finset.sum_nonneg fun i _ ↦ by positivity
  · simp only [g₁, vecInner_def, grad₁, ← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  · refine (isRelativelySmoothOn_def _ _ _ _ _ _).mpr fun a _ b _ ↦ ?_
    rw [bregmanDiv_def, vecInner_def, hbreg_h, one_mul]
    simp only [g₁, grad₁, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ show ((i.val : ℝ) + 1) * a i -
      ((i.val : ℝ) + 1) * b i - ((i.val : ℝ) + 1) * (a i - b i) = 0 from by ring,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · exact (isConvexFunOn_def _ _).mpr fun _ _ _ _ _ _ _ ↦ by simp [g₂]

end Papers.arxiv_2408_11620
