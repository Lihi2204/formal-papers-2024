module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Papers.arxiv_2405_15545.Assumptions
public import Papers.arxiv_2405_15545.Sampling
public import Papers.arxiv_2405_15545.ParameterOptimization
public import Papers.arxiv_2405_15545.BatchCollection

/-!
# Stochastic Freya PAGE Trajectories and Lyapunov Iteration Complexity

Formalization of Freya PAGE (uniform with replacement, nice, and importance sampling) and the
unified PAGE Lyapunov descent engine on Hilbert spaces under standard Lean axioms. (The coupled
stochastic execution traces and wall-clock time-complexity theorems live in
`Papers.arxiv_2405_15545.FreyaPAGETime`.)

## Main declarations
* **Trajectories & PMFs**: `Papers.arxiv_2405_15545.pageStep`,
  `Papers.arxiv_2405_15545.pageState`, `Papers.arxiv_2405_15545.pageState_zero`,
  `Papers.arxiv_2405_15545.pageState_succ`, `Papers.arxiv_2405_15545.pageTrajWeight`,
  `Papers.arxiv_2405_15545.pageTrajWeight_nonneg`, `Papers.arxiv_2405_15545.pageTrajPMF`,
  `Papers.arxiv_2405_15545.sum_pageTrajWeight_eq_one`, `Papers.arxiv_2405_15545.freyaPAGEState`,
  `Papers.arxiv_2405_15545.pageExpectedGradSq`, `Papers.arxiv_2405_15545.freyaPAGENiceState`,
  `Papers.arxiv_2405_15545.freyaPAGEImportanceState`.
* **Lyapunov & iteration complexity**: `Papers.arxiv_2405_15545.pageLyapunov`,
  `Papers.arxiv_2405_15545.pageLyapunov_step_le`, `Papers.arxiv_2405_15545.pageStepsize`,
  `Papers.arxiv_2405_15545.page_general_iter_complexity`,
  `Papers.arxiv_2405_15545.pageIterCount`, `Papers.arxiv_2405_15545.freyaPAGEGradSq`,
  `Papers.arxiv_2405_15545.freyaPAGEAdaptiveIter`,
  `Papers.arxiv_2405_15545.freyaPAGE_iter_complexity`,
  `Papers.arxiv_2405_15545.freyaPAGE_iter_complexity_of_meanSqSmooth`,
  `Papers.arxiv_2405_15545.freyaPAGE_nice_iter_complexity`,
  `Papers.arxiv_2405_15545.freyaPAGE_importance_iter_complexity`.

## Source correspondence
In `neurips_2024.tex` (`arXiv:2405.15545v1`): `\label{algorithm:rennala_page_gen}` and
`\label{algorithm:rennala_page_gen_any}` (`pageState`, `pageTrajPMF`, `freyaPAGEState`,
`freyaPAGENiceState`, `freyaPAGEImportanceState`); `\label{thm:page_rate}` (`pageLyapunov`,
`page_general_iter_complexity`, `freyaPAGE_iter_complexity`); `\label{thm:page_iter_nice}`
(`freyaPAGE_nice_iter_complexity`); `\label{thm:page_iter_import}`
(`freyaPAGE_importance_iter_complexity`).

## Formalization Notes
In `neurips_2024.tex` (`arXiv:2405.15545v1`), Section `\label{sec:importance}` writes
`∑_{i=1}^n L_j` instead of `∑_{j=1}^m L_j`; `freyaPAGE_importance_iter_complexity` normalizes over
all `m` data samples via `importanceWeight`.
-/

public section
open Finset TauCeti
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15545

section Trajectory
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m S K : ℕ}

/-- One stochastic transition `(x, g) ↦ (x', g')` of PAGE with stepsize `γ` and draw `draw`. -/
@[expose] noncomputable def pageStep (f : Fin m → E → ℝ) (diffEst : E → E → α → E) (γ : ℝ)
    (st : E × E) (draw : Bool × α) : E × E :=
  let x' := st.1 - γ • st.2
  (x', if draw.1 then computeGradOut f x' else st.2 + diffEst x' st.1 draw.2)
private noncomputable def pageRunFrom (f : Fin m → E → ℝ) (D : E → E → α → E) (γ : ℝ) :
    {K : ℕ} → E × E → (Fin K → Bool × α) → Fin (K + 1) → E × E
  | 0, st, _, _ => st
  | _ + 1, st, ξ, j => j.cases st (pageRunFrom f D γ (pageStep f D γ st (ξ 0)) (Fin.tail ξ))
private lemma pageRunFrom_zero {f : Fin m → E → ℝ} {D : E → E → α → E} {γ : ℝ} (st : E × E)
    (ξ : Fin K → Bool × α) : pageRunFrom f D γ st ξ 0 = st := by cases K <;> rfl
private lemma pageRunFrom_succ {f : Fin m → E → ℝ} {D : E → E → α → E} {γ : ℝ} : ∀ {K : ℕ}
    (st : E × E) (ξ : Fin K → Bool × α) (k : Fin K),
    pageRunFrom f D γ st ξ k.succ = pageStep f D γ (pageRunFrom f D γ st ξ k.castSucc) (ξ k)
  | 0, _, _, k => k.elim0
  | _ + 1, st, ξ, k => k.cases
      (by rw [pageRunFrom, Fin.cases_succ, Fin.castSucc_zero, pageRunFrom_zero, pageRunFrom_zero])
      (pageRunFrom_succ (pageStep f D γ st (ξ 0)) (Fin.tail ξ))
/-- `K`-step stochastic trajectory `(x^k, g^k)_{k=0}^K` of PAGE initialized at `x0`. -/
noncomputable def pageState (f : Fin m → E → ℝ) (diffEst : E → E → α → E) (γ : ℝ) (x0 : E)
    (ξ : Fin K → Bool × α) : Fin (K + 1) → E × E :=
  pageRunFrom f diffEst γ (x0, computeGradOut f x0) ξ
/-- Initial state `(x0, computeGradOut f x0)` of `pageState`. -/
@[simp, grind =] theorem pageState_zero (f : Fin m → E → ℝ) (diffEst : E → E → α → E) (γ : ℝ)
    (x0 : E) (ξ : Fin K → Bool × α) : pageState f diffEst γ x0 ξ 0 = (x0, computeGradOut f x0) :=
  pageRunFrom_zero _ ξ
/-- One-step recurrence of `pageState` along `k.succ`. -/
@[simp, grind =] theorem pageState_succ (f : Fin m → E → ℝ) (diffEst : E → E → α → E) (γ : ℝ)
    (x0 : E) (ξ : Fin K → Bool × α) (k : Fin K) : pageState f diffEst γ x0 ξ k.succ =
      pageStep f diffEst γ (pageState f diffEst γ x0 ξ k.castSucc) (ξ k) := pageRunFrom_succ _ ξ k
/-- Product trajectory weight `∏ k : Fin K, ((if (ξ k).1 then p else 1 - p) * w (ξ k).2)`. -/
@[expose] def pageTrajWeight (p : ℝ) (w : α → ℝ) (ξ : Fin K → Bool × α) : ℝ :=
  ∏ k : Fin K, ((if (ξ k).1 then p else 1 - p) * w (ξ k).2)
theorem pageTrajWeight_def (p : ℝ) (w : α → ℝ) (ξ : Fin K → Bool × α) :
    pageTrajWeight p w ξ = ∏ k : Fin K, ((if (ξ k).1 then p else 1 - p) * w (ξ k).2) := by rfl
/-- Nonnegativity of `pageTrajWeight` when `0 ≤ p ≤ 1` and `w` is nonnegative. -/
theorem pageTrajWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : α → ℝ}
    (hw_nn : ∀ s : α, 0 ≤ w s) (ξ : Fin K → Bool × α) : 0 ≤ pageTrajWeight p w ξ :=
  prod_nonneg fun _ _ ↦ mul_nonneg (by split_ifs; exacts [hp0, sub_nonneg.2 hp1]) (hw_nn _)
/-- The product trajectory weights sum to `1` over `Fin K → Bool × α` when `∑ s, w s = 1`. -/
theorem sum_pageTrajWeight_eq_one [Fintype α] (p : ℝ) {w : α → ℝ} (hw_sum : ∑ s : α, w s = 1)
    (K : ℕ) : ∑ ξ : Fin K → Bool × α, pageTrajWeight p w ξ = 1 := by
  rw [show (∑ ξ : Fin K → Bool × α, pageTrajWeight p w ξ) = _ from
    (Fintype.prod_sum fun (_ : Fin K) (d : Bool × α) ↦ (if d.1 then p else 1 - p) * w d.2).symm]
  refine prod_eq_one fun _ _ ↦ ?_; rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, ← mul_sum, hw_sum, mul_one]; ring
/-- Product probability mass function on `K`-step PAGE trajectories `Fin K → Bool × α`. -/
@[expose] noncomputable def pageTrajPMF [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : α → ℝ}
    (hw_nn : ∀ s : α, 0 ≤ w s) (hw_sum : ∑ s : α, w s = 1) (K : ℕ) : PMF (Fin K → Bool × α) :=
  PMF.ofFintype (fun ξ ↦ ENNReal.ofReal (pageTrajWeight p w ξ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ξ _ ↦ pageTrajWeight_nonneg hp0 hp1 hw_nn ξ,
      sum_pageTrajWeight_eq_one p hw_sum K, ENNReal.ofReal_one])
/-- Expected squared gradient norm of the output iterate of `K`-step PAGE. -/
@[expose] noncomputable def pageExpectedGradSq [Fintype α] (f : Fin m → E → ℝ)
    (diffEst : E → E → α → E) (p : ℝ) (w : α → ℝ) (γ : ℝ) (x0 : E) : ℕ → ℝ
  | 0 => ‖gradient (finiteSumObj f) x0‖ ^ 2
  | K + 1 => ((K + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (K + 1), ∑ ξ : Fin (K + 1) → Bool × α,
      pageTrajWeight p w ξ *
        ‖gradient (finiteSumObj f) (pageState f diffEst γ x0 ξ k.castSucc).1‖ ^ 2
@[simp] theorem pageExpectedGradSq_zero [Fintype α] (f : Fin m → E → ℝ)
    (diffEst : E → E → α → E) (p : ℝ) (w : α → ℝ) (γ : ℝ) (x0 : E) :
    pageExpectedGradSq f diffEst p w γ x0 0 = ‖gradient (finiteSumObj f) x0‖ ^ 2 := by rfl
@[simp] theorem pageExpectedGradSq_succ [Fintype α] (f : Fin m → E → ℝ)
    (diffEst : E → E → α → E) (p : ℝ) (w : α → ℝ) (γ : ℝ) (x0 : E) (K : ℕ) :
    pageExpectedGradSq f diffEst p w γ x0 (K + 1) =
      ((K + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (K + 1), ∑ ξ : Fin (K + 1) → Bool × α,
        pageTrajWeight p w ξ *
          ‖gradient (finiteSumObj f) (pageState f diffEst γ x0 ξ k.castSucc).1‖ ^ 2 := by rfl
/-- Concrete `K`-step trajectory of Freya PAGE with uniform sampling with replacement. -/
@[expose] noncomputable def freyaPAGEState (f : Fin m → E → ℝ) (S : ℕ) (γ : ℝ) (x0 : E)
    (ξ : Fin K → Bool × (Fin S → Fin m)) : Fin (K + 1) → E × E :=
  pageState f (fun x' x σ ↦ computeBatchDiffOut f S x' x σ) γ x0 ξ
/-- Concrete `K`-step trajectory of Freya PAGE with uniform nice sampling over `S`-subsets. -/
@[expose] noncomputable def freyaPAGENiceState (f : Fin m → E → ℝ) (γ : ℝ) (x0 : E)
    (ξ : Fin K → Bool × {s : Finset (Fin m) // s.card = S}) : Fin (K + 1) → E × E :=
  pageState f (fun x' x s ↦ (S : ℝ)⁻¹ • ∑ i ∈ s.1, (gradient (f i) x' - gradient (f i) x)) γ x0 ξ
/-- Concrete `K`-step trajectory of Freya PAGE with component-smoothness importance sampling. -/
@[expose] noncomputable def freyaPAGEImportanceState (f : Fin m → E → ℝ) (L : Fin m → ℝ) (γ : ℝ)
    (x0 : E) (ξ : Fin K → Bool × (Fin S → Fin m)) : Fin (K + 1) → E × E :=
  pageState f (fun x' x σ ↦ importanceAvg L (fun i ↦ gradient (f i) x' - gradient (f i) x) σ) γ x0 ξ
end Trajectory

section LyapunovEngine
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype α]
  {m K : ℕ} {f : Fin m → E → ℝ} {L_minus f_star p σ_step γ delta0 eps : ℝ}
  {diffEst : E → E → α → E} {w : α → ℝ}

/-- PAGE Lyapunov potential `(F x - f^*) + (γ / (2 * p)) * ‖g - ∇F(x)‖^2`. -/
@[expose] noncomputable def pageLyapunov (f : Fin m → E → ℝ) (f_star γ p : ℝ) (st : E × E) : ℝ :=
  (finiteSumObj f st.1 - f_star) + (γ / (2 * p)) * ‖st.2 - gradient (finiteSumObj f) st.1‖ ^ 2
/-- One-step expected Lyapunov descent inequality for unbiased variance-bounded PAGE. -/
theorem pageLyapunov_step_le (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hd : ∀ i : Fin m, Differentiable ℝ (f i)) (hw_sum : ∑ s : α, w s = 1) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hunb : ∀ x' x : E, ∑ s : α, w s • diffEst x' x s =
      gradient (finiteSumObj f) x' - gradient (finiteSumObj f) x)
    (hvar : ∀ x' x : E, ∑ s : α, w s * ‖diffEst x' x s -
      (gradient (finiteSumObj f) x' - gradient (finiteSumObj f) x)‖ ^ 2 ≤ σ_step ^ 2 * ‖x' - x‖ ^ 2)
    (hγ : 0 < γ) (hstep : γ * L_minus + ((1 - p) / p) * σ_step ^ 2 * γ ^ 2 ≤ 1) (st : E × E) :
    ∑ b : Bool, ∑ s : α, ((if b then p else 1 - p) * w s) *
        pageLyapunov f f_star γ p (pageStep f diffEst γ st (b, s)) ≤
      pageLyapunov f f_star γ p st - (γ / 2) * ‖gradient (finiteSumObj f) st.1‖ ^ 2 := by
  obtain ⟨hlip, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  set F := finiteSumObj f; set x' := st.1 - γ • st.2; set u := st.2 - gradient F st.1
  set δ : α → E := fun s ↦ diffEst x' st.1 s - (gradient F x' - gradient F st.1)
  have hmean : ∑ s : α, w s • δ s = 0 := by
    simp only [δ, smul_sub, sum_sub_distrib, hunb x' st.1, ← sum_smul, hw_sum, one_smul, sub_self]
  have hvar_le : ∑ s : α, w s * ‖u + δ s‖ ^ 2 ≤ ‖u‖ ^ 2 + σ_step ^ 2 * γ ^ 2 * ‖st.2‖ ^ 2 := by
    have hin : ∑ s : α, w s * (2 * ⟪u, δ s⟫) = 0 := by
      simp_rw [← mul_left_comm (2 : ℝ), ← mul_sum, ← real_inner_smul_right, ← inner_sum, hmean,
        inner_zero_right, mul_zero]
    have hv := hvar x' st.1; rw [show x' - st.1 = -(γ • st.2) from
      sub_sub_cancel_left st.1 (γ • st.2), norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
      ← mul_assoc] at hv
    simp_rw [norm_add_sq_real, mul_add, sum_add_distrib, ← sum_mul, hw_sum, one_mul, hin, add_zero]
    exact add_le_add_right hv _
  set L := pageLyapunov f f_star γ p; set S1 := pageStep f diffEst γ st
  have hlhs : ∑ b : Bool, ∑ s : α, ((if b then p else 1 - p) * w s) * L (S1 (b, s)) =
      (F x' - f_star) + ((1 - p) * (γ / (2 * p))) * ∑ s : α, w s * ‖u + δ s‖ ^ 2 := by
    rw [Fintype.sum_bool]; have ht (s : α) : L (S1 (true, s)) = F x' - f_star := by
      simp only [L, S1, pageLyapunov, pageStep, ↓reduceIte, computeGradOut_eq_gradient (hd · x'),
        F, x', sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero]
    have hf (s : α) : L (S1 (false, s)) = (F x' - f_star) + (γ / (2 * p)) * ‖u + δ s‖ ^ 2 := by
      simp only [L, S1, pageLyapunov, pageStep, Bool.false_eq_true, ↓reduceIte]
      congr 3; dsimp [F, x', u, δ]; abel_nf
    simp only [↓reduceIte, Bool.false_eq_true, ht, hf, mul_add, sum_add_distrib]
    simp_rw [mul_assoc p, mul_assoc (1 - p), ← mul_sum, ← sum_mul, hw_sum, one_mul,
      mul_left_comm (w _) (γ / (2 * p)), ← mul_sum]; ring
  rw [hlhs]
  have hdesc := PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le_inexact hlip st.1 st.2 γ
  have hmv := mul_le_mul_of_nonneg_left hvar_le
    (mul_nonneg (sub_nonneg.2 hp1) (div_nonneg hγ.le (by positivity)) : 0 ≤ (1 - p) * (γ / (2 * p)))
  have halg : γ / 2 * ‖u‖ ^ 2 + ((1 - p) * (γ / (2 * p))) * (‖u‖ ^ 2 + σ_step ^ 2 * γ ^ 2 *
      ‖st.2‖ ^ 2) - γ / 2 * (1 - L_minus * γ) * ‖st.2‖ ^ 2 = (γ / (2 * p)) * ‖u‖ ^ 2 -
      (γ / 2) * (1 - (γ * L_minus + ((1 - p) / p) * σ_step ^ 2 * γ ^ 2)) * ‖st.2‖ ^ 2 := by
    field_simp [hp0.ne']; ring
  dsimp only [L, pageLyapunov, F, x', u] at hmv halg ⊢; linarith only [hdesc, hmv, halg,
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ γ / 2) (sub_nonneg.2 hstep)) (sq_nonneg ‖st.2‖)]
private lemma sum_cons_pageTrajWeight (p : ℝ) (w : α → ℝ) (g : (Fin (K + 1) → Bool × α) → ℝ) :
    ∑ ξ : Fin (K + 1) → Bool × α, pageTrajWeight p w ξ * g ξ = ∑ d : Bool × α,
      ((if d.1 then p else 1 - p) * w d.2) * ∑ ξ', pageTrajWeight p w ξ' * g (Fin.cons d ξ') := by
  let e := Fin.consEquiv fun _ : Fin (K + 1) ↦ Bool × α
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ ↦ ?_; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, pageTrajWeight, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]; ring
private lemma runFrom_telescope_le {Φ G : E × E → ℝ} (hw_nn : ∀ s : α, 0 ≤ w s)
    (hw_sum : ∑ s : α, w s = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : ∀ st, ∑ d : Bool × α, ((if d.1 then p else 1 - p) * w d.2) *
      Φ (pageStep f diffEst γ st d) ≤ Φ st - (γ / 2) * G st) :
    ∀ (K : ℕ) (st : E × E), (∑ ξ : Fin K → Bool × α, pageTrajWeight p w ξ *
        Φ (pageRunFrom f diffEst γ st ξ (Fin.last K))) +
      (γ / 2) * ∑ k : Fin K, ∑ ξ : Fin K → Bool × α, pageTrajWeight p w ξ *
        G (pageRunFrom f diffEst γ st ξ k.castSucc) ≤ Φ st
  | 0, _ => by simp [pageTrajWeight, pageRunFrom]
  | K + 1, st => by
    have ih := runFrom_telescope_le hw_nn hw_sum hp0 hp1 h1 K; set S1 := pageStep f diffEst γ st
    rw [Fin.sum_univ_succ, show ∑ ξ : Fin (K + 1) → Bool × α,
        pageTrajWeight p w ξ * G (pageRunFrom f diffEst γ st ξ (0 : Fin (K + 1)).castSucc) = G st by
      simp_rw [Fin.castSucc_zero, pageRunFrom_zero, ← sum_mul,
        sum_pageTrajWeight_eq_one p hw_sum (K + 1), one_mul], sum_cons_pageTrajWeight]
    simp_rw [sum_cons_pageTrajWeight p w (fun ξ ↦ G (pageRunFrom f diffEst γ st ξ _)),
      ← Fin.succ_last K, ← Fin.succ_castSucc, pageRunFrom, Fin.cases_succ, Fin.cons_zero,
      Fin.tail_cons]
    rw [sum_comm (s := univ) (t := univ), mul_add]
    suffices hcomb : (∑ d : Bool × α, ((if d.1 then p else 1 - p) * w d.2) * ∑ ξ',
          pageTrajWeight p w ξ' * Φ (pageRunFrom f diffEst γ (S1 d) ξ' (Fin.last K))) +
        (γ / 2) * ∑ d : Bool × α, ∑ i : Fin K, ((if d.1 then p else 1 - p) * w d.2) * ∑ ξ',
          pageTrajWeight p w ξ' * G (pageRunFrom f diffEst γ (S1 d) ξ' i.castSucc) ≤
        ∑ d : Bool × α, ((if d.1 then p else 1 - p) * w d.2) * Φ (S1 d) by
      linarith only [hcomb, h1 st]
    rw [mul_sum, ← sum_add_distrib]; refine sum_le_sum fun d _ ↦ ?_
    rw [← mul_sum, mul_left_comm (γ / 2), ← mul_add]; exact mul_le_mul_of_nonneg_left (ih (S1 d))
      (mul_nonneg (by split_ifs; exacts [hp0, sub_nonneg.2 hp1]) (hw_nn d.2))
/-- Master iteration-complexity theorem for PAGE with any unbiased variance-bounded `diffEst`. -/
theorem page_general_iter_complexity (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hd : ∀ i : Fin m, Differentiable ℝ (f i)) (hw_nn : ∀ s : α, 0 ≤ w s)
    (hw_sum : ∑ s : α, w s = 1) (hp0 : 0 < p) (hp1 : p ≤ 1) (hσ : 0 ≤ σ_step)
    (hunb : ∀ x' x : E, ∑ s : α, w s • diffEst x' x s =
      gradient (finiteSumObj f) x' - gradient (finiteSumObj f) x)
    (hvar : ∀ x' x : E, ∑ s : α, w s * ‖diffEst x' x s -
      (gradient (finiteSumObj f) x' - gradient (finiteSumObj f) x)‖ ^ 2 ≤ σ_step ^ 2 * ‖x' - x‖ ^ 2)
    (heps : 0 < eps) {x0 : E} (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0) (hK_pos : 1 ≤ K)
    (hK : (2 * delta0 / eps) * (L_minus + σ_step * Real.sqrt ((1 - p) / p)) ≤ (K : ℝ)) :
    let γ : ℝ := (L_minus + σ_step * Real.sqrt ((1 - p) / p))⁻¹
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ ξ : Fin K → Bool × α, pageTrajWeight p w ξ *
      ‖gradient (finiteSumObj f) (pageState f diffEst γ x0 ξ k.castSucc).1‖ ^ 2 ≤ eps := by
  intro γ; obtain ⟨hlip, hlow⟩ := isSmoothLowerBounded_iff.1 hsmooth
  set B := σ_step * Real.sqrt ((1 - p) / p); set Λ := L_minus + B
  have hLm : 0 ≤ L_minus := hlip.nonneg; have hB : 0 ≤ B := mul_nonneg hσ (Real.sqrt_nonneg _)
  rcases (add_nonneg hLm hB : 0 ≤ Λ).eq_or_lt with hΛ0 | hΛ_pos
  · have hgrad0 (y : E) : ‖gradient (finiteSumObj f) y‖ ^ 2 = 0 := le_antisymm
      ((PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hlip hlow y).trans_eq
        (by rw [show L_minus = 0 by linarith only [hLm, hB, hΛ0]]; ring)) (sq_nonneg _)
    simp [hgrad0, heps.le]
  · have hΛ_ne : Λ ≠ 0 := hΛ_pos.ne'; have hγ_inv : γ = Λ⁻¹ := rfl; have hγ_pos := inv_pos.2 hΛ_pos
    have hstep : γ * L_minus + ((1 - p) / p) * σ_step ^ 2 * γ ^ 2 ≤ 1 := by
      have hB_sq : B ^ 2 = ((1 - p) / p) * σ_step ^ 2 := by
        dsimp [B]; rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.2 hp1) hp0.le), mul_comm]
      rw [← hB_sq, hγ_inv, show Λ⁻¹ * L_minus + B ^ 2 * Λ⁻¹ ^ 2 = (L_minus * Λ + B ^ 2) / Λ ^ 2 by
        field_simp [hΛ_ne]]
      exact (div_le_one (sq_pos_of_pos hΛ_pos)).2 (by dsimp only [Λ]; nlinarith [mul_nonneg hLm hB])
    set st0 := (x0, computeGradOut f x0); set L := pageLyapunov f f_star γ p
    have htel := runFrom_telescope_le (γ := γ) (Φ := L)
      (G := fun y ↦ ‖gradient (finiteSumObj f) y.1‖ ^ 2) hw_nn hw_sum hp0.le hp1 (fun s0 ↦
        (Fintype.sum_prod_type _).trans_le
          (pageLyapunov_step_le hsmooth hd hw_sum hp0 hp1 hunb hvar hγ_pos hstep s0)) K st0
    have hinit : L st0 = finiteSumObj f x0 - f_star := by
      dsimp [L, st0, pageLyapunov]; rw [computeGradOut_eq_gradient (hd · x0)]; simp
    have htn : 0 ≤ ∑ ξ, pageTrajWeight p w ξ * L (pageRunFrom f diffEst γ st0 ξ (Fin.last K)) :=
      sum_nonneg fun ξ _ ↦ mul_nonneg (pageTrajWeight_nonneg hp0.le hp1 hw_nn ξ) (add_nonneg
        (hsmooth.sub_nonneg _) (mul_nonneg (div_nonneg hγ_pos.le (by positivity)) (sq_nonneg _)))
    set S_g := ∑ k : Fin K, ∑ ξ, pageTrajWeight p w ξ *
      ‖gradient (finiteSumObj f) (pageRunFrom f diffEst γ st0 ξ k.castSucc).1‖ ^ 2
    refine (inv_mul_le_iff₀ (Nat.cast_pos.2 hK_pos)).2 (calc
      S_g = (2 * Λ) * ((γ / 2) * S_g) := by rw [hγ_inv]; field_simp [hΛ_ne]
      _ ≤ (2 * Λ) * delta0 :=
        mul_le_mul_of_nonneg_left (by linarith only [htel, htn, hinit, hdelta0]) (by positivity)
      _ = eps * ((2 * delta0 / eps) * Λ) := by field_simp [heps.ne']
      _ ≤ (K : ℝ) * eps := by linarith only [mul_le_mul_of_nonneg_left hK heps.le])
end LyapunovEngine

section FreyaPAGEComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m S K : ℕ} {f : Fin m → E → ℝ} {L_minus f_star L_pm L_plus p delta0 eps : ℝ} {x0 : E}

/-- Canonical Freya PAGE stepsize `(L_- + L_± * √((1 - p) / (p * S)))⁻¹`. -/
@[expose] noncomputable def pageStepsize (L_minus L_pm p : ℝ) (S : ℕ) : ℝ :=
  (L_minus + L_pm * Real.sqrt ((1 - p) / (p * (S : ℝ))))⁻¹
/-- Canonical Freya PAGE iteration threshold `(2 δ^0 / ε) * (L_- + L_± √((1 - p) / (p S)))`. -/
@[expose] noncomputable def pageIterCount (delta0 eps L_minus L_pm p : ℝ) (S : ℕ) : ℝ :=
  (2 * delta0 / eps) * (L_minus + L_pm * Real.sqrt ((1 - p) / (p * (S : ℝ))))
theorem pageIterCount_def (delta0 eps L_minus L_pm p : ℝ) (S : ℕ) :
    pageIterCount delta0 eps L_minus L_pm p S =
      (2 * delta0 / eps) * (L_minus + L_pm * Real.sqrt ((1 - p) / (p * (S : ℝ)))) := by rfl
/-- Adaptive Freya PAGE loop count (`0` if `pageIterCount ≤ 1`, else `⌈pageIterCount⌉`). -/
@[expose] noncomputable def freyaPAGEAdaptiveIter (delta0 eps L_minus L_pm p : ℝ) (S : ℕ) : ℕ :=
  if pageIterCount delta0 eps L_minus L_pm p S ≤ 1 then 0
  else Nat.ceil (pageIterCount delta0 eps L_minus L_pm p S)
theorem freyaPAGEAdaptiveIter_def (delta0 eps L_minus L_pm p : ℝ) (S : ℕ) :
    freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p S =
      if pageIterCount delta0 eps L_minus L_pm p S ≤ 1 then 0
      else Nat.ceil (pageIterCount delta0 eps L_minus L_pm p S) := by rfl
/-- Output expected squared gradient norm of `K`-step Freya PAGE at stepsize `pageStepsize`. -/
@[expose] noncomputable def freyaPAGEGradSq (f : Fin m → E → ℝ) (L_minus L_pm p : ℝ) (S K : ℕ)
    (x0 : E) : ℝ := pageExpectedGradSq f (fun x' x σ ↦ computeBatchDiffOut f S x' x σ) p
      (fun _ ↦ (Fintype.card (Fin S → Fin m) : ℝ)⁻¹) (pageStepsize L_minus L_pm p S) x0 K
private lemma sigma_div_sqrt_mul_eq (L_pm : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (S : ℕ) :
    (L_pm / Real.sqrt (S : ℝ)) * Real.sqrt ((1 - p) / p) =
      L_pm * Real.sqrt ((1 - p) / (p * (S : ℝ))) := by
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.sqrt_div (div_nonneg (sub_nonneg.2 hp1) hp0.le),
    div_div]
private lemma unifBatchWeight_sum (hm : 0 < m) :
    ∑ _σ : Fin S → Fin m, ((Fintype.card (Fin S → Fin m) : ℝ))⁻¹ = 1 := by
  have : Nonempty (Fin S → Fin m) := ⟨fun _ ↦ ⟨0, hm⟩⟩
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
/-- Iteration complexity of Freya PAGE under `IsSmoothLowerBounded` and Hessian-variance bound. -/
theorem freyaPAGE_iter_complexity (hm : 0 < m) (hS : 0 < S)
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hvar : IsHessianVarianceBounded f L_pm)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps) (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    (hK_pos : 1 ≤ K) (hK : pageIterCount delta0 eps L_minus L_pm p S ≤ (K : ℝ)) :
    let γ := pageStepsize L_minus L_pm p S
    let w : (Fin S → Fin m) → ℝ := fun _ ↦ (Fintype.card (Fin S → Fin m) : ℝ)⁻¹
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ ξ : Fin K → Bool × (Fin S → Fin m), pageTrajWeight p w ξ *
      ‖gradient (finiteSumObj f) (freyaPAGEState f S γ x0 ξ k.castSucc).1‖ ^ 2 ≤ eps := by
  intro γ w; obtain ⟨hLpm, hd, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hconv := sigma_div_sqrt_mul_eq L_pm hp0 hp1 S; dsimp only [freyaPAGEState]
  rw [show γ = (L_minus + (L_pm / Real.sqrt (S : ℝ)) * Real.sqrt ((1 - p) / p))⁻¹ by
    dsimp [γ, pageStepsize]; rw [hconv]]
  exact page_general_iter_complexity hsmooth hd (fun _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))
    (unifBatchWeight_sum hm) hp0 hp1 (div_nonneg hLpm (Real.sqrt_nonneg _))
    (fun x' x ↦ by rw [← smul_sum]; exact computeBatchDiffOut_unbiased hm hS (hd · x') (hd · x))
    (fun x' x ↦ by rw [← mul_sum, div_pow, Real.sq_sqrt (Nat.cast_nonneg S)]
                   exact computeBatchDiffOut_variance_le hm hS hvar x' x)
    heps hdelta0 hK_pos (by dsimp [pageIterCount] at hK; rwa [hconv])
/-- Iteration complexity of Freya PAGE under `IsSmoothLowerBounded` and `IsMeanSquaredSmooth`. -/
theorem freyaPAGE_iter_complexity_of_meanSqSmooth (hm : 0 < m) (hS : 0 < S)
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hms : IsMeanSquaredSmooth f L_plus)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps) (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    (hK_pos : 1 ≤ K) (hK : pageIterCount delta0 eps L_minus L_plus p S ≤ (K : ℝ)) :
    let γ := pageStepsize L_minus L_plus p S
    let w : (Fin S → Fin m) → ℝ := fun _ ↦ (Fintype.card (Fin S → Fin m) : ℝ)⁻¹
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ ξ : Fin K → Bool × (Fin S → Fin m), pageTrajWeight p w ξ *
      ‖gradient (finiteSumObj f) (freyaPAGEState f S γ x0 ξ k.castSucc).1‖ ^ 2 ≤ eps :=
  freyaPAGE_iter_complexity hm hS hsmooth (hms.isHessianVarianceBounded hm) hp0 hp1 heps hdelta0
    hK_pos hK

/-- Adaptive-loop stationarity guarantee for general `diffEst` (covering `K = 0` when `B ≤ 1`). -/
theorem pageExpectedGradSq_adaptive_le {α : Type*} [Fintype α] {C : ℝ}
    {diffEst : E → E → α → E} {w : α → ℝ} (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hC : 0 ≤ C) (heps : 0 < eps) (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    (hpos : ∀ K : ℕ, 1 ≤ K → (2 * delta0 / eps) * (L_minus + C) ≤ (K : ℝ) →
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ ξ : Fin K → Bool × α, pageTrajWeight p w ξ *
        ‖gradient (finiteSumObj f) (pageState f diffEst (L_minus + C)⁻¹ x0 ξ k.castSucc).1‖ ^ 2 ≤
          eps) :
    let B := (2 * delta0 / eps) * (L_minus + C)
    pageExpectedGradSq f diffEst p w (L_minus + C)⁻¹ x0 (if B ≤ 1 then 0 else Nat.ceil B) ≤ eps :=
  by intro B; split_ifs with hle1
     · obtain ⟨hlip, hlow⟩ := isSmoothLowerBounded_iff.1 hsmooth
       have h3 : 2 * delta0 * (L_minus + C) ≤ eps := by
         simpa [show eps * B = 2 * delta0 * (L_minus + C) by dsimp [B]; field_simp [heps.ne']] using
           mul_le_mul_of_nonneg_left hle1 heps.le
       have h1 := PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hlip hlow x0
       have h2 := hlip.nonneg
       have h4 := hsmooth.sub_nonneg x0; dsimp only [pageExpectedGradSq]
       clear_value B; clear hle1; nlinarith
     · obtain ⟨K', hK'⟩ := Nat.exists_eq_add_of_le' (Nat.ceil_pos.2 (lt_of_not_ge hle1 |>.trans'
         zero_lt_one))
       rw [hK', pageExpectedGradSq]; exact hpos (K' + 1) (by omega) (hK' ▸ Nat.le_ceil B)

/-- Adaptive-loop stationarity guarantee for Freya PAGE (`K = freyaPAGEAdaptiveIter ...`). -/
theorem freyaPAGE_adaptive_grad_sq_le (hm : 0 < m) (hS : 0 < S)
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hvar : IsHessianVarianceBounded f L_pm)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps) (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0) :
    freyaPAGEGradSq f L_minus L_pm p S (freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p S) x0 ≤
      eps := pageExpectedGradSq_adaptive_le hsmooth
  (mul_nonneg (isHessianVarianceBounded_iff.1 hvar).1 (Real.sqrt_nonneg _)) heps hdelta0
  fun _ hK_pos hK ↦ freyaPAGE_iter_complexity hm hS hsmooth hvar hp0 hp1 heps hdelta0 hK_pos hK

theorem pageIterCount_nonneg (hd0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm)
    (heps : 0 < eps) : 0 ≤ pageIterCount delta0 eps L_minus L_pm p S := by
  dsimp [pageIterCount]; positivity

theorem adaptive_le_two_mul {B : ℝ} (hB : 0 ≤ B) :
    ((if B ≤ 1 then 0 else Nat.ceil B : ℕ) : ℝ) ≤ 2 * B := by
  split_ifs with h <;> [simp [hB]; linarith only [h, Nat.ceil_lt_add_one hB]]

private lemma sum_subtype_card_eq_powersetCard {M : Type*} [AddCommMonoid M]
    (g : Finset (Fin m) → M) : ∑ s : {s : Finset (Fin m) // s.card = S}, g s.1 =
      ∑ s ∈ powersetCard S (univ : Finset (Fin m)), g s :=
  (sum_subtype (powersetCard S (univ : Finset (Fin m))) (fun s ↦ by simp [mem_powersetCard]) g).symm
private lemma sum_niceWeight_eq_one (hSm : S ≤ m) :
    ∑ _s : {s : Finset (Fin m) // s.card = S}, (Nat.choose m S : ℝ)⁻¹ = 1 := by
  have hc := sum_subtype_card_eq_powersetCard (m := m) (S := S) (fun _ ↦ (1 : ℕ))
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, card_powersetCard, Fintype.card_fin] at hc
  rw [sum_const, card_univ, hc, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.choose_pos hSm).ne')]
private lemma nice_sqrt_factor_eq (hS : 0 < S) (hSm : S ≤ m) :
    Real.sqrt (((m : ℝ) - S) / (((m : ℝ) - 1) * S)) * Real.sqrt ((1 - p) / p) =
      Real.sqrt (((1 - p) * ((m : ℝ) - S)) / (p * ((m : ℝ) - 1) * S)) := by
  have hm1 := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hS hSm)
  rw [← Real.sqrt_mul (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hSm))
    (mul_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 hm1)) (Nat.cast_nonneg S))), div_mul_div_comm]
  congr 1; congr 1 <;> ring

/-- Iteration complexity of Freya PAGE with uniform nice sampling over `S`-subsets (`0 < S ≤ m`). -/
theorem freyaPAGE_nice_iter_complexity (hS : 0 < S) (hSm : S ≤ m)
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hvar : IsHessianVarianceBounded f L_pm)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps) (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    (hK_pos : 1 ≤ K) (hK : (2 * delta0 / eps) * (L_minus + L_pm *
      Real.sqrt (((1 - p) * ((m : ℝ) - S)) / (p * ((m : ℝ) - 1) * S))) ≤ (K : ℝ)) :
    let γ := (L_minus + L_pm * Real.sqrt (((1 - p) * ((m : ℝ) - S)) / (p * ((m : ℝ) - 1) * S)))⁻¹
    let w : {s : Finset (Fin m) // s.card = S} → ℝ := fun _ ↦ (Nat.choose m S : ℝ)⁻¹
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ ξ : Fin K → Bool × {s : Finset (Fin m) // s.card = S},
      pageTrajWeight p w ξ *
        ‖gradient (finiteSumObj f) (freyaPAGENiceState f γ x0 ξ k.castSucc).1‖ ^ 2 ≤ eps := by
  intro γ w; obtain ⟨hLpm, hd, hv_bound⟩ := isHessianVarianceBounded_iff.1 hvar
  set q := ((m : ℝ) - S) / (((m : ℝ) - 1) * S); set σ_step := L_pm * Real.sqrt q
  set Δ : E → E → Fin m → E := fun x' x i ↦ gradient (f i) x' - gradient (f i) x
  have hconv : σ_step * Real.sqrt ((1 - p) / p) =
      L_pm * Real.sqrt (((1 - p) * ((m : ℝ) - S)) / (p * ((m : ℝ) - 1) * S)) := by
    dsimp [σ_step, q]; rw [mul_assoc, nice_sqrt_factor_eq hS hSm]
  dsimp only [freyaPAGENiceState]
  rw [show γ = (L_minus + σ_step * Real.sqrt ((1 - p) / p))⁻¹ by dsimp [γ]; rw [hconv]]
  refine page_general_iter_complexity hsmooth hd (fun _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))
    (sum_niceWeight_eq_one hSm) hp0 hp1 (mul_nonneg hLpm (Real.sqrt_nonneg _)) (fun x' x ↦ by
      rw [← smul_sum, sum_subtype_card_eq_powersetCard (g := fun s ↦ (S : ℝ)⁻¹ • ∑ i ∈ s, Δ x' x i),
        niceSampling_unbiased hS hSm (Δ x' x), gradient_finiteSumObj_sub (hd · x') (hd · x)])
    (fun x' x ↦ ?_) heps hdelta0 hK_pos (by rwa [hconv])
  rw [← mul_sum, gradient_finiteSumObj_sub (hd · x') (hd · x), sum_subtype_card_eq_powersetCard
    (g := fun s ↦ ‖(S : ℝ)⁻¹ • ∑ i ∈ s, Δ x' x i - (m : ℝ)⁻¹ • ∑ i, Δ x' x i‖ ^ 2)]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hS hSm)) with hm1 | hm2
  · obtain rfl : S = 1 := by omega
    obtain rfl : m = 1 := hm1.symm; rw [Nat.cast_one, niceSampling_variance_eq_zero_of_one]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [niceSampling_variance_eq hm2 hS hSm (Δ x' x)]
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hSm))
      (mul_nonneg (sub_nonneg.2 (by exact_mod_cast (show 1 ≤ m by omega))) (Nat.cast_nonneg S))
    have hσ_sq : σ_step ^ 2 = q * L_pm ^ 2 := by dsimp [σ_step]; rw [mul_pow, Real.sq_sqrt hq]; ring
    have hv := hv_bound x' x; rw [gradient_finiteSumObj_sub (hd · x') (hd · x)] at hv
    exact (mul_le_mul_of_nonneg_left hv hq).trans_eq (by rw [hσ_sq]; ring)

/-- Iteration complexity of Freya PAGE with component-smoothness importance sampling under
nonnegative `L : Fin m → ℝ` (`0 < ∑ i, L i`). -/
theorem freyaPAGE_importance_iter_complexity (hm : 0 < m) (hS : 0 < S) {L : Fin m → ℝ}
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hcomp : IsComponentSmooth f L)
    (hL_nn : ∀ i : Fin m, 0 ≤ L i) (hL_sum : 0 < ∑ i : Fin m, L i)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0) (hK_pos : 1 ≤ K)
    (hK : pageIterCount delta0 eps L_minus (avgSmoothConst L) p S ≤ (K : ℝ)) :
    let γ := pageStepsize L_minus (avgSmoothConst L) p S
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ ξ : Fin K → Bool × (Fin S → Fin m),
      pageTrajWeight p (importanceWeight L) ξ *
        ‖gradient (finiteSumObj f) (freyaPAGEImportanceState f L γ x0 ξ k.castSucc).1‖ ^ 2 ≤ eps :=
  by intro γ; have hcomp' := isComponentSmooth_iff.1 hcomp
     have hd : ∀ i : Fin m, Differentiable ℝ (f i) :=
       fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hcomp' i)
     have hconv := sigma_div_sqrt_mul_eq (avgSmoothConst L) hp0 hp1 S
     dsimp [freyaPAGEImportanceState]; rw [show γ = (L_minus + (avgSmoothConst L /
       Real.sqrt (S : ℝ)) * Real.sqrt ((1 - p) / p))⁻¹ by dsimp [γ, pageStepsize]; rw [hconv]]
     exact page_general_iter_complexity hsmooth hd
       (fun σ ↦ importanceWeight_nonneg hL_nn σ) (sum_importanceWeight_eq_one_of_nonneg hL_sum)
       hp0 hp1 (div_nonneg (avgSmoothConst_nonneg hL_nn) (Real.sqrt_nonneg _))
       (fun x' x ↦ by
         have hv0 : ∀ i : Fin m, L i = 0 → gradient (f i) x' - gradient (f i) x = 0 := by
           intro i hi0
           have hle := (hcomp' i).lipschitz x' x
           rw [hi0, zero_mul] at hle
           exact norm_le_zero_iff.1 hle
         rw [importanceSampling_unbiased_of_nonneg hm hS hL_nn hL_sum
           (fun i ↦ gradient (f i) x' - gradient (f i) x) hv0,
           gradient_finiteSumObj_sub (hd · x') (hd · x)])
       (fun x' x ↦ by
         rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg S),
           gradient_finiteSumObj_sub (hd · x') (hd · x)]
         exact importanceSampling_variance_le_of_nonneg hm hS hL_nn hL_sum
           fun i ↦ (hcomp' i).lipschitz x' x)
       heps hdelta0 hK_pos (by dsimp [pageIterCount] at hK; rwa [hconv])

/-- Specialization of `freyaPAGE_importance_iter_complexity` when `∀ i, 0 < L i`. -/
theorem freyaPAGE_importance_iter_complexity_of_pos (hm : 0 < m) (hS : 0 < S) {L : Fin m → ℝ}
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hcomp : IsComponentSmooth f L)
    (hL : ∀ i : Fin m, 0 < L i) (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0) (hK_pos : 1 ≤ K)
    (hK : pageIterCount delta0 eps L_minus (avgSmoothConst L) p S ≤ (K : ℝ)) :
    let γ := pageStepsize L_minus (avgSmoothConst L) p S
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ ξ : Fin K → Bool × (Fin S → Fin m),
      pageTrajWeight p (importanceWeight L) ξ *
        ‖gradient (finiteSumObj f) (freyaPAGEImportanceState f L γ x0 ξ k.castSucc).1‖ ^ 2 ≤ eps :=
  freyaPAGE_importance_iter_complexity hm hS hsmooth hcomp (fun i ↦ (hL i).le)
    (Finset.sum_pos (fun j _ ↦ hL j) (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩))
    hp0 hp1 heps hdelta0 hK_pos hK

end FreyaPAGEComplexity
end Papers.arxiv_2405_15545
