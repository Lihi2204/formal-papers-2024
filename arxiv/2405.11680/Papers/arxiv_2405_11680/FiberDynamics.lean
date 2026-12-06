module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2405_11680.CircleDynamics
public import Papers.arxiv_2405_11680.InverseBranches

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Chaotically Forced Skew-Product Fiber Dynamics and Conjugacy (`arXiv:2405.11680v1`)

This module formalizes the chaotically forced skew-product map $G_{\beta,\sigma}(x,\theta) =
(f_{\beta,\sigma,\theta}(x), g(\theta))$ on $\mathbb{R} \times \mathbb{S}^1$, its fiberwise
forward and inverse cocycles $f_{\beta,\sigma,\theta,n}$ and $f_{\beta,\sigma,\theta,n}^{-1}$, the
extended-real images $f_{\beta,\sigma,\theta,n+1}(\pm\infty)$, the reflection conjugacy
$\iota(x,\theta) = (-x, \theta + \pi)$, and the time-varying non-autonomous bounding trajectories
from Sections 3, 4, and Appendix A of Ashwin, Newman, and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `fiberMap`, `extFiberMapθ`, `fiberRange`: $f_{\beta,\sigma,\theta}$ on $\mathbb{R}$ and
  $\overline{\mathbb{R}}$, and the one-step range interval $\mathrm{I}_{\beta,\sigma}$.
* `fiberIter`, `extFiberIterPos`, `fiberWidth`: $n$-step forward fiber map
  $f_{\beta,\sigma,\theta,n}(x)$, $(n + 1)$-step extended-real image
  $f_{\beta,\sigma,\theta,n+1}(x)$, and fiber width $X_{\beta,\sigma,n}(\theta)$.
* `fiberInvθ`, `fiberInvIter`: fiber inverse $h(x, \theta) = f_{\beta,\sigma,\theta}^{-1}(x)$ and
  iterated backward cocycle $f_{\beta,\sigma,\theta,n}^{-1}(y)$.
* `skewMap`, `skewMap_iterate`, `conjInvolution`, `conjInvolution_semiconj_skewMap`: skew-product
  system $G_{\beta,\sigma}$ and symmetry conjugacy
  $\iota \circ G_{-\beta,\sigma} = G_{\beta,\sigma} \circ \iota$.
* `closedRangeBox`: compact absorbing strip containing
  $\overline{\mathrm{I}_{\beta,\sigma}} \times \mathbb{S}^1$.
* `nonautFiberIter`, `nonautFiberIter_bounding`: time-varying non-autonomous map and bounding
  trajectory inequalities.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Forced fiber map $f_{\beta,\sigma,\theta}$ and one-step range interval -/

/-- The chaotically forced fiber map
$f_{\beta,\sigma,\theta}(x) = \alpha\arctan(x) + \beta + \sigma\cos\theta$. -/
noncomputable def fiberMap (α β σ : ℝ) (θ : Circle2Pi) (x : ℝ) : ℝ :=
  unforcedMap α (β + σ * circleCos θ) x

/-- Definitional unfolding of `fiberMap`. -/
lemma fiberMap_def (α β σ : ℝ) (θ : Circle2Pi) (x : ℝ) :
    fiberMap α β σ θ x = unforcedMap α (β + σ * circleCos θ) x := by rfl

/-- Explicit trigonometric formula for `fiberMap`. -/
lemma fiberMap_eq_arctan (α β σ : ℝ) (θ : Circle2Pi) (x : ℝ) :
    fiberMap α β σ θ x = α * Real.arctan x + β + σ * circleCos θ := by
  rw [fiberMap_def, unforcedMap_def]
  ring

/-- The one-step range interval
$\mathrm{I}_{\beta,\sigma} = (\beta - \alpha\frac{\pi}{2} - \sigma,
\beta + \alpha\frac{\pi}{2} + \sigma)$. -/
noncomputable def fiberRange (α β σ : ℝ) : Set ℝ :=
  Set.Ioo (β - α * (Real.pi / 2) - σ) (β + α * (Real.pi / 2) + σ)

/-- Definitional unfolding of `fiberRange`. -/
lemma fiberRange_def (α β σ : ℝ) :
    fiberRange α β σ = Set.Ioo (β - α * (Real.pi / 2) - σ) (β + α * (Real.pi / 2) + σ) := by rfl

@[simp, grind =]
lemma mem_fiberRange_iff {α β σ x : ℝ} :
    x ∈ fiberRange α β σ ↔
      β - α * (Real.pi / 2) - σ < x ∧ x < β + α * (Real.pi / 2) + σ := Iff.rfl

/-- Joint continuity of $((\beta, \sigma), (x, \theta)) \mapsto f_{\beta,\sigma,\theta}(x)$. -/
lemma continuous_fiberMap_joint (α : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × Circle2Pi) ↦ fiberMap α p.1.1 p.1.2 p.2.2 p.2.1) := by
  simp_rw [fiberMap_eq_arctan]
  have h1 : Continuous (fun p : (ℝ × ℝ) × (ℝ × Circle2Pi) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have h2 : Continuous (fun p : (ℝ × ℝ) × (ℝ × Circle2Pi) ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have h3 : Continuous (fun p : (ℝ × ℝ) × (ℝ × Circle2Pi) ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  have h4 : Continuous (fun p : (ℝ × ℝ) × (ℝ × Circle2Pi) ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  exact ((continuous_const.mul (Real.continuous_arctan.comp h1)).add h2).add
    (h3.mul (continuous_circleCos.comp h4))

@[fun_prop]
lemma continuous_fiberMap (α β σ : ℝ) :
    Continuous (fun p : ℝ × Circle2Pi ↦ fiberMap α β σ p.2 p.1) :=
  (continuous_fiberMap_joint α).comp
    ((continuous_const (y := (β, σ))).prodMk continuous_id)

@[simp]
lemma fiberMap_zero (α β σ x : ℝ) :
    fiberMap α β σ 0 x = unforcedMap α (β + σ) x := by
  simp [fiberMap_def]

@[simp]
lemma fiberMap_circlePi (α β σ x : ℝ) :
    fiberMap α β σ circlePi x = unforcedMap α (β - σ) x := by
  simp [fiberMap_def, sub_eq_add_neg]

@[simp]
lemma fiberMap_circlePiHalf (α β σ x : ℝ) :
    fiberMap α β σ circlePiHalf x = unforcedMap α β x := by
  simp [fiberMap_def]

@[simp]
lemma fiberMap_circleThreePiHalf (α β σ x : ℝ) :
    fiberMap α β σ circleThreePiHalf x = unforcedMap α β x := by
  simp [fiberMap_def]

/-- Spatial strict monotonicity $x < y \Rightarrow f_{\beta,\sigma,\theta}(x) <
f_{\beta,\sigma,\theta}(y)$ for $\alpha > 0$. -/
lemma strictMono_fiberMap {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) :
    StrictMono (fiberMap α β σ θ) :=
  strictMono_unforcedMap hα _

lemma monotone_fiberMap {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) :
    Monotone (fiberMap α β σ θ) :=
  (strictMono_fiberMap hα β σ θ).monotone

/-- Lower comparison $f_{\beta-\sigma}(x) \le f_{\beta,\sigma,\theta}(x)$ for $\sigma \ge 0$. -/
lemma unforcedMap_sub_le_fiberMap {α β σ : ℝ} (hσ : 0 ≤ σ) (θ : Circle2Pi) (x : ℝ) :
    unforcedMap α (β - σ) x ≤ fiberMap α β σ θ x := by
  rw [fiberMap_def]
  exact monotone_unforcedMap_beta α x (by nlinarith [circleCos_ge_neg_one θ])

/-- Strict lower comparison $f_{\beta-\sigma}(x) < f_{\beta,\sigma,\theta}(x)$ when $\sigma > 0$
and $\theta \ne \pi$. -/
lemma unforcedMap_sub_lt_fiberMap {α β σ : ℝ} (hσ : 0 < σ) {θ : Circle2Pi}
    (hθ : θ ≠ circlePi) (x : ℝ) :
    unforcedMap α (β - σ) x < fiberMap α β σ θ x := by
  rw [fiberMap_def]
  exact strictMono_unforcedMap_beta α x (by nlinarith [neg_one_lt_circleCos_of_ne_circlePi hθ])

/-- Upper comparison $f_{\beta,\sigma,\theta}(x) \le f_{\beta+\sigma}(x)$ for $\sigma \ge 0$. -/
lemma fiberMap_le_unforcedMap_add {α β σ : ℝ} (hσ : 0 ≤ σ) (θ : Circle2Pi) (x : ℝ) :
    fiberMap α β σ θ x ≤ unforcedMap α (β + σ) x := by
  rw [fiberMap_def]
  exact monotone_unforcedMap_beta α x (by nlinarith [circleCos_le_one θ])

/-- Strict upper comparison $f_{\beta,\sigma,\theta}(x) < f_{\beta+\sigma}(x)$ when $\sigma > 0$
and $\theta \ne 0$. -/
lemma fiberMap_lt_unforcedMap_add {α β σ : ℝ} (hσ : 0 < σ) {θ : Circle2Pi}
    (hθ : θ ≠ 0) (x : ℝ) :
    fiberMap α β σ θ x < unforcedMap α (β + σ) x := by
  rw [fiberMap_def]
  exact strictMono_unforcedMap_beta α x (by nlinarith [circleCos_lt_one_of_ne_zero hθ])

/-- For $\alpha > 0$ and $\sigma \ge 0$, $f_{\beta,\sigma,\theta}(x) \in \mathrm{I}_{\beta,\sigma}$
for all $(x, \theta) \in \mathbb{R} \times \mathbb{S}^1$. -/
lemma fiberMap_mem_fiberRange {α β σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ)
    (θ : Circle2Pi) (x : ℝ) :
    fiberMap α β σ θ x ∈ fiberRange α β σ := by
  rw [mem_fiberRange_iff, fiberMap_eq_arctan]
  have h1 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan x) hα
  have h2 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two x) hα
  have hc := abs_le.mp (abs_circleCos_le_one θ)
  have hc1 := mul_le_mul_of_nonneg_left hc.1 hσ
  have hc2 := mul_le_mul_of_nonneg_left hc.2 hσ
  exact ⟨by linarith, by linarith⟩

/-- Odd-reflection symmetry $f_{\beta,\sigma,\theta+\pi}(-x) = -f_{-\beta,\sigma,\theta}(x)$. -/
lemma fiberMap_add_circlePi_neg (α β σ : ℝ) (θ : Circle2Pi) (x : ℝ) :
    fiberMap α β σ (θ + circlePi) (-x) = -fiberMap α (-β) σ θ x := by
  rw [fiberMap_eq_arctan, fiberMap_eq_arctan, circleCos_add_circlePi, Real.arctan_neg]
  ring

/-- Spatial derivative of $f_{\beta,\sigma,\theta}$ equals $f'(x) = \alpha / (1 + x^2)$. -/
lemma hasDerivAt_fiberMap (α β σ : ℝ) (θ : Circle2Pi) (x : ℝ) :
    HasDerivAt (fiberMap α β σ θ) (fiberDeriv α x) x :=
  hasDerivAt_unforcedMap α (β + σ * circleCos θ) x

/-! ### Extended-real forced map $f_{\beta,\sigma,\theta} : \overline{\mathbb{R}} \to \mathbb{R}$
-/

/-- Extended-real evaluation $f_{\beta,\sigma,\theta} : \overline{\mathbb{R}} \to \mathbb{R}$. -/
noncomputable def extFiberMapθ (α β σ : ℝ) (θ : Circle2Pi) (x : EReal) : ℝ :=
  extFiberMap α (β + σ * circleCos θ) x

lemma extFiberMapθ_def (α β σ : ℝ) (θ : Circle2Pi) (x : EReal) :
    extFiberMapθ α β σ θ x = extFiberMap α (β + σ * circleCos θ) x := by rfl

@[simp]
lemma extFiberMapθ_coe (α β σ : ℝ) (θ : Circle2Pi) (x : ℝ) :
    extFiberMapθ α β σ θ x = fiberMap α β σ θ x := by
  rw [extFiberMapθ_def, extFiberMap_coe, fiberMap_def]

@[simp]
lemma extFiberMapθ_top (α β σ : ℝ) (θ : Circle2Pi) :
    extFiberMapθ α β σ θ ⊤ = α * (Real.pi / 2) + (β + σ * circleCos θ) := by
  rw [extFiberMapθ_def, extFiberMap_top]

@[simp]
lemma extFiberMapθ_bot (α β σ : ℝ) (θ : Circle2Pi) :
    extFiberMapθ α β σ θ ⊥ = -α * (Real.pi / 2) + (β + σ * circleCos θ) := by
  rw [extFiberMapθ_def, extFiberMap_bot]

@[simp]
lemma extFiberMapθ_zero (α β σ : ℝ) (x : EReal) :
    extFiberMapθ α β σ 0 x = extFiberMap α (β + σ) x := by
  simp [extFiberMapθ_def]

@[simp]
lemma extFiberMapθ_circlePi (α β σ : ℝ) (x : EReal) :
    extFiberMapθ α β σ circlePi x = extFiberMap α (β - σ) x := by
  simp [extFiberMapθ_def, sub_eq_add_neg]

/-- Joint continuity of $((\beta, \sigma), (x, \theta)) \mapsto f_{\beta,\sigma,\theta}(x)$ on
$\mathbb{R}^2 \times (\overline{\mathbb{R}} \times \mathbb{S}^1)$. -/
lemma continuous_extFiberMapθ_joint (α : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (EReal × Circle2Pi) ↦
      extFiberMapθ α p.1.1 p.1.2 p.2.2 p.2.1) := by
  have hcomp :
      (fun p : (ℝ × ℝ) × (EReal × Circle2Pi) ↦ extFiberMapθ α p.1.1 p.1.2 p.2.2 p.2.1) =
        (fun q : ℝ × EReal ↦ extFiberMap α q.1 q.2) ∘
          fun p : (ℝ × ℝ) × (EReal × Circle2Pi) ↦
            (p.1.1 + p.1.2 * circleCos p.2.2, p.2.1) := by rfl
  rw [hcomp]
  have h1 : Continuous (fun p : (ℝ × ℝ) × (EReal × Circle2Pi) ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have h2 : Continuous (fun p : (ℝ × ℝ) × (EReal × Circle2Pi) ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  have h3 : Continuous (fun p : (ℝ × ℝ) × (EReal × Circle2Pi) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have h4 : Continuous (fun p : (ℝ × ℝ) × (EReal × Circle2Pi) ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  exact (continuous_extFiberMap α).comp ((h1.add (h2.mul (continuous_circleCos.comp h4))).prodMk h3)

lemma extFiberMapθ_strictMono {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) :
    StrictMono (extFiberMapθ α β σ θ) :=
  extFiberMap_strictMono hα _

lemma extFiberMapθ_monotone {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) :
    Monotone (extFiberMapθ α β σ θ) :=
  extFiberMap_monotone hα _

lemma extFiberMap_sub_le_extFiberMapθ {α β σ : ℝ} (hσ : 0 ≤ σ) (θ : Circle2Pi) (x : EReal) :
    extFiberMap α (β - σ) x ≤ extFiberMapθ α β σ θ x :=
  extFiberMap_monotone_beta α x (by nlinarith [circleCos_ge_neg_one θ])

lemma extFiberMapθ_le_extFiberMap_add {α β σ : ℝ} (hσ : 0 ≤ σ) (θ : Circle2Pi) (x : EReal) :
    extFiberMapθ α β σ θ x ≤ extFiberMap α (β + σ) x :=
  extFiberMap_monotone_beta α x (by nlinarith [circleCos_le_one θ])

/-! ### Forward fiber cocycle $f_{\beta,\sigma,\theta,n}$ and $(n+1)$-step extended iterates -/

/-- Forward fiberwise cocycle $f_{\beta,\sigma,\theta,n}(x)$ defined inductively by
$f_{\beta,\sigma,\theta,0}(x) = x$ and
$f_{\beta,\sigma,\theta,n+1}(x) = f_{\beta,\sigma,g^n(\theta)}(f_{\beta,\sigma,\theta,n}(x))$. -/
noncomputable def fiberIter (α β σ : ℝ) (θ : Circle2Pi) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => fiberMap α β σ (triplingMap^[n] θ) (fiberIter α β σ θ n x)

@[simp]
lemma fiberIter_zero (α β σ : ℝ) (θ : Circle2Pi) (x : ℝ) :
    fiberIter α β σ θ 0 x = x := by rfl

@[simp]
lemma fiberIter_succ (α β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (x : ℝ) :
    fiberIter α β σ θ (n + 1) x =
      fiberMap α β σ (triplingMap^[n] θ) (fiberIter α β σ θ n x) := by rfl

/-- Shifting the starting step:
$f_{\beta,\sigma,\theta,n+1}(x) = f_{\beta,\sigma,g(\theta),n}(f_{\beta,\sigma,\theta}(x))$. -/
lemma fiberIter_succ' (α β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (x : ℝ) :
    fiberIter α β σ θ (n + 1) x =
      fiberIter α β σ (triplingMap θ) n (fiberMap α β σ θ x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [fiberIter_succ, ih, fiberIter_succ, iterate_succ_apply]

/-- Cocycle addition identity
$f_{\beta,\sigma,\theta,m+n}(x) = f_{\beta,\sigma,g^m(\theta),n}(f_{\beta,\sigma,\theta,m}(x))$. -/
lemma fiberIter_add (α β σ : ℝ) (θ : Circle2Pi) (m n : ℕ) (x : ℝ) :
    fiberIter α β σ θ (m + n) x =
      fiberIter α β σ (triplingMap^[m] θ) n (fiberIter α β σ θ m x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, fiberIter_succ, fiberIter_succ, ih, ← iterate_add_apply, add_comm m k]

/-- Joint continuity of $((\beta, \sigma), (x, \theta)) \mapsto f_{\beta,\sigma,\theta,n}(x)$. -/
lemma continuous_fiberIter_joint (α : ℝ) (n : ℕ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × Circle2Pi) ↦
      fiberIter α p.1.1 p.1.2 p.2.2 n p.2.1) := by
  induction n with
  | zero => exact continuous_fst.comp continuous_snd
  | succ k ih =>
    simp_rw [fiberIter_succ]
    have hmap : Continuous (fun p : (ℝ × ℝ) × (ℝ × Circle2Pi) ↦
        (p.1, (fiberIter α p.1.1 p.1.2 p.2.2 k p.2.1, triplingMap^[k] p.2.2))) :=
      continuous_fst.prodMk (ih.prodMk ((continuous_triplingMap.iterate k).comp
        (continuous_snd.comp continuous_snd)))
    exact (continuous_fiberMap_joint α).comp hmap

lemma continuous_fiberIter (α β σ : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × Circle2Pi ↦ fiberIter α β σ p.2 n p.1) :=
  (continuous_fiberIter_joint α n).comp
    ((continuous_const (y := (β, σ))).prodMk continuous_id)

lemma strictMono_fiberIter {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) (n : ℕ) :
    StrictMono (fiberIter α β σ θ n) := by
  induction n with
  | zero => exact strictMono_id
  | succ k ih =>
    intro x y hxy
    exact strictMono_fiberMap hα β σ _ (ih hxy)

lemma monotone_fiberIter {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) (n : ℕ) :
    Monotone (fiberIter α β σ θ n) :=
  (strictMono_fiberIter hα β σ θ n).monotone

/-- Spatial derivative chain rule for $x \mapsto f_{\beta,\sigma,\theta,n}(x)$. -/
lemma hasDerivAt_fiberIter (α β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ fiberIter α β σ θ n y)
      (∏ k ∈ Finset.range n, fiberDeriv α (fiberIter α β σ θ k x)) x := by
  induction n with
  | zero =>
    simpa only [Finset.range_zero, Finset.prod_empty, fiberIter_zero] using
      (hasDerivAt_id' x : HasDerivAt (fun y : ℝ ↦ y) 1 x)
  | succ k ih =>
    simp_rw [fiberIter_succ]
    rw [Finset.prod_range_succ, mul_comm]
    exact HasDerivAt.comp x
      (hasDerivAt_fiberMap α β σ (triplingMap^[k] θ) (fiberIter α β σ θ k x)) ih

@[simp]
lemma fiberIter_zero_angle (α β σ : ℝ) (n : ℕ) (x : ℝ) :
    fiberIter α β σ 0 n x = (unforcedMap α (β + σ))^[n] x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hfix : triplingMap^[k] (0 : Circle2Pi) = 0 := iterate_fixed triplingMap_zero k
    rw [fiberIter_succ, hfix, fiberMap_zero, ih, iterate_succ_apply']

@[simp]
lemma fiberIter_circlePi_angle (α β σ : ℝ) (n : ℕ) (x : ℝ) :
    fiberIter α β σ circlePi n x = (unforcedMap α (β - σ))^[n] x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hfix : triplingMap^[k] circlePi = circlePi := iterate_fixed triplingMap_circlePi k
    rw [fiberIter_succ, hfix, fiberMap_circlePi, ih, iterate_succ_apply']

@[simp]
lemma fiberIter_zero_beta_circlePiHalf (α σ : ℝ) (n : ℕ) (x : ℝ) :
    fiberIter α 0 σ circlePiHalf n x = (unforcedMap α 0)^[n] x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hc : circleCos (triplingMap^[k] circlePiHalf) = 0 :=
      circleCos_iterate_triplingMap_circlePiHalf k
    rw [fiberIter_succ, fiberMap_def, hc, mul_zero, add_zero, ih, iterate_succ_apply']

lemma iterate_unforcedMap_sub_le_fiberIter {α : ℝ} (hα : 0 < α) {β σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Circle2Pi) (n : ℕ) (x : ℝ) :
    (unforcedMap α (β - σ))^[n] x ≤ fiberIter α β σ θ n x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', fiberIter_succ]
    calc unforcedMap α (β - σ) ((unforcedMap α (β - σ))^[k] x)
        ≤ unforcedMap α (β - σ) (fiberIter α β σ θ k x) :=
          (strictMono_unforcedMap hα _).monotone ih
      _ ≤ fiberMap α β σ (triplingMap^[k] θ) (fiberIter α β σ θ k x) :=
          unforcedMap_sub_le_fiberMap hσ _ _

lemma fiberIter_le_iterate_unforcedMap_add {α : ℝ} (hα : 0 < α) {β σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Circle2Pi) (n : ℕ) (x : ℝ) :
    fiberIter α β σ θ n x ≤ (unforcedMap α (β + σ))^[n] x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [fiberIter_succ, iterate_succ_apply']
    calc fiberMap α β σ (triplingMap^[k] θ) (fiberIter α β σ θ k x)
        ≤ unforcedMap α (β + σ) (fiberIter α β σ θ k x) :=
          fiberMap_le_unforcedMap_add hσ _ _
      _ ≤ unforcedMap α (β + σ) ((unforcedMap α (β + σ))^[k] x) :=
          (strictMono_unforcedMap hα _).monotone ih

/-- Extended-real $(n + 1)$-step fiber iterate $f_{\beta,\sigma,\theta,n+1}(x) \in \mathbb{R}$ for
$x \in \overline{\mathbb{R}}$ and $n \ge 0$. -/
noncomputable def extFiberIterPos (α β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (x : EReal) : ℝ :=
  fiberIter α β σ (triplingMap θ) n (extFiberMapθ α β σ θ x)

@[simp]
lemma extFiberIterPos_zero (α β σ : ℝ) (θ : Circle2Pi) (x : EReal) :
    extFiberIterPos α β σ θ 0 x = extFiberMapθ α β σ θ x := by rfl

@[simp]
lemma extFiberIterPos_coe (α β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (x : ℝ) :
    extFiberIterPos α β σ θ n (x : EReal) = fiberIter α β σ θ (n + 1) x := by
  rw [extFiberIterPos, extFiberMapθ_coe, fiberIter_succ']

lemma extFiberIterPos_succ (α β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (x : EReal) :
    extFiberIterPos α β σ θ (n + 1) x =
      fiberMap α β σ (triplingMap^[n + 1] θ) (extFiberIterPos α β σ θ n x) := by
  rw [extFiberIterPos, extFiberIterPos, fiberIter_succ, iterate_succ_apply]

lemma extFiberIterPos_step_of_tripling {α β σ : ℝ} {θ₀ θ₁ : Circle2Pi}
    (hθ : triplingMap θ₀ = θ₁) (n : ℕ) (x : EReal) :
    extFiberIterPos α β σ θ₀ (n + 1) x =
      fiberIter α β σ θ₁ (n + 1) (extFiberMapθ α β σ θ₀ x) := by
  rw [extFiberIterPos, hθ, fiberIter_succ']

lemma extFiberIterPos_strictMono {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) (n : ℕ) :
    StrictMono (extFiberIterPos α β σ θ n) :=
  fun _ _ h ↦ strictMono_fiberIter hα _ _ _ n (extFiberMapθ_strictMono hα _ _ _ h)

lemma extFiberIterPos_monotone {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) (n : ℕ) :
    Monotone (extFiberIterPos α β σ θ n) :=
  (extFiberIterPos_strictMono hα β σ θ n).monotone

lemma extFiberIterPos_bot_le_fiberIter {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi)
    (n : ℕ) (x : ℝ) :
    extFiberIterPos α β σ θ n ⊥ ≤ fiberIter α β σ θ (n + 1) x := by
  rw [← extFiberIterPos_coe]
  exact extFiberIterPos_monotone hα β σ θ n bot_le

lemma fiberIter_le_extFiberIterPos_top {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi)
    (n : ℕ) (x : ℝ) :
    fiberIter α β σ θ (n + 1) x ≤ extFiberIterPos α β σ θ n ⊤ := by
  rw [← extFiberIterPos_coe]
  exact extFiberIterPos_monotone hα β σ θ n le_top

lemma extFiberIterPos_bot_le_step {α : ℝ} (hα : 0 < α) (β σ : ℝ) {θ₀ θ₁ : Circle2Pi}
    (hθ : triplingMap θ₀ = θ₁) (n : ℕ) :
    extFiberIterPos α β σ θ₁ n ⊥ ≤ extFiberIterPos α β σ θ₀ (n + 1) ⊥ := by
  rw [extFiberIterPos_step_of_tripling hθ]
  exact extFiberIterPos_bot_le_fiberIter hα β σ θ₁ n _

lemma extFiberIterPos_step_top_le {α : ℝ} (hα : 0 < α) (β σ : ℝ) {θ₀ θ₁ : Circle2Pi}
    (hθ : triplingMap θ₀ = θ₁) (n : ℕ) :
    extFiberIterPos α β σ θ₀ (n + 1) ⊤ ≤ extFiberIterPos α β σ θ₁ n ⊤ := by
  rw [extFiberIterPos_step_of_tripling hθ]
  exact fiberIter_le_extFiberIterPos_top hα β σ θ₁ n _

/-- Joint continuity of $((\beta, \sigma), (x, \theta)) \mapsto f_{\beta,\sigma,\theta,n+1}(x)$
on $\mathbb{R}^2 \times (\overline{\mathbb{R}} \times \mathbb{S}^1)$. -/
lemma continuous_extFiberIterPos_joint (α : ℝ) (n : ℕ) :
    Continuous (fun p : (ℝ × ℝ) × (EReal × Circle2Pi) ↦
      extFiberIterPos α p.1.1 p.1.2 p.2.2 n p.2.1) := by
  simp_rw [extFiberIterPos]
  have hmap : Continuous (fun p : (ℝ × ℝ) × (EReal × Circle2Pi) ↦
      (p.1, (extFiberMapθ α p.1.1 p.1.2 p.2.2 p.2.1, triplingMap p.2.2))) :=
    continuous_fst.prodMk ((continuous_extFiberMapθ_joint α).prodMk
      (continuous_triplingMap.comp (continuous_snd.comp continuous_snd)))
  exact (continuous_fiberIter_joint α n).comp hmap

/-- The $(n+1)$-step interval width
$X_{\beta,\sigma,n+1}(\theta) = f_{\beta,\sigma,\theta,n+1}(\infty) -
f_{\beta,\sigma,\theta,n+1}(-\infty)$. -/
noncomputable def fiberWidth (α β σ : ℝ) (n : ℕ) (θ : Circle2Pi) : ℝ :=
  extFiberIterPos α β σ θ n ⊤ - extFiberIterPos α β σ θ n ⊥

lemma fiberWidth_def (α β σ : ℝ) (n : ℕ) (θ : Circle2Pi) :
    fiberWidth α β σ n θ = extFiberIterPos α β σ θ n ⊤ - extFiberIterPos α β σ θ n ⊥ := by rfl

lemma fiberWidth_nonneg {α : ℝ} (hα : 0 < α) (β σ : ℝ) (n : ℕ) (θ : Circle2Pi) :
    0 ≤ fiberWidth α β σ n θ :=
  sub_nonneg.mpr (extFiberIterPos_monotone hα β σ θ n bot_le)

lemma fiberWidth_le_alpha_pi {α : ℝ} (hα : 0 < α) (β σ : ℝ) (n : ℕ) (θ : Circle2Pi) :
    fiberWidth α β σ n θ ≤ α * Real.pi := by
  rw [fiberWidth_def]
  have h0 : extFiberIterPos α β σ θ n ⊤ - extFiberIterPos α β σ θ n ⊥ ≤
      extFiberMapθ α β σ (triplingMap^[n] θ) ⊤ -
        extFiberMapθ α β σ (triplingMap^[n] θ) ⊥ := by
    induction n generalizing θ with
    | zero => exact le_rfl
    | succ k ih =>
      rw [extFiberIterPos_succ, extFiberIterPos_succ]
      have htop : extFiberIterPos α β σ θ k ⊤ ≤ _ := le_rfl
      have h1 : fiberMap α β σ (triplingMap^[k + 1] θ) (extFiberIterPos α β σ θ k ⊤) ≤
          extFiberMapθ α β σ (triplingMap^[k + 1] θ) ⊤ := by
        rw [← extFiberMapθ_coe]
        exact extFiberMapθ_monotone hα _ _ _ le_top
      have h2 : extFiberMapθ α β σ (triplingMap^[k + 1] θ) ⊥ ≤
          fiberMap α β σ (triplingMap^[k + 1] θ) (extFiberIterPos α β σ θ k ⊥) := by
        rw [← extFiberMapθ_coe]
        exact extFiberMapθ_monotone hα _ _ _ bot_le
      linarith
  have htop_bot : extFiberMapθ α β σ (triplingMap^[n] θ) ⊤ -
      extFiberMapθ α β σ (triplingMap^[n] θ) ⊥ = α * Real.pi := by
    simp only [extFiberMapθ_top, extFiberMapθ_bot]
    ring
  exact h0.trans_eq htop_bot

@[fun_prop]
lemma continuous_fiberWidth (α β σ : ℝ) (n : ℕ) :
    Continuous (fiberWidth α β σ n) := by
  have h1 : Continuous (fun θ : Circle2Pi ↦ extFiberIterPos α β σ θ n ⊤) :=
    (continuous_extFiberIterPos_joint α n).comp
      ((continuous_const (y := (β, σ))).prodMk
        ((continuous_const (y := (⊤ : EReal))).prodMk continuous_id))
  have h2 : Continuous (fun θ : Circle2Pi ↦ extFiberIterPos α β σ θ n ⊥) :=
    (continuous_extFiberIterPos_joint α n).comp
      ((continuous_const (y := (β, σ))).prodMk
        ((continuous_const (y := (⊥ : EReal))).prodMk continuous_id))
  change Continuous (fun θ : Circle2Pi ↦
    extFiberIterPos α β σ θ n ⊤ - extFiberIterPos α β σ θ n ⊥)
  exact h1.sub h2

/-! ### Fiber inverse cocycle $f_{\beta,\sigma,\theta,n}^{-1}$ -/

/-- Fiberwise inverse $f_{\beta,\sigma,\theta}^{-1}(y) =
\tan\bigl(\frac{y - \beta - \sigma\cos\theta}{\alpha}\bigr)$ (the $h(x,\theta)$ of Eq. (11)). -/
noncomputable def fiberInvθ (α β σ : ℝ) (θ : Circle2Pi) (y : ℝ) : ℝ :=
  fiberInv α (β + σ * circleCos θ) y

lemma fiberInvθ_def (α β σ : ℝ) (θ : Circle2Pi) (y : ℝ) :
    fiberInvθ α β σ θ y = fiberInv α (β + σ * circleCos θ) y := by rfl

@[simp]
lemma fiberInvθ_fiberMap {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) (x : ℝ) :
    fiberInvθ α β σ θ (fiberMap α β σ θ x) = x :=
  fiberInv_unforcedMap hα _ x

lemma fiberMap_fiberInvθ {α : ℝ} (hα : 0 < α) {β σ : ℝ} {θ : Circle2Pi} {y : ℝ}
    (hy : y ∈ Set.Ioo (β + σ * circleCos θ - α * (Real.pi / 2))
      (β + σ * circleCos θ + α * (Real.pi / 2))) :
    fiberMap α β σ θ (fiberInvθ α β σ θ y) = y :=
  unforcedMap_fiberInv hα hy

/-- Backward fiber cocycle $f_{\beta,\sigma,\theta,n}^{-1}(y)$ defined recursively by
$f_{\beta,\sigma,\theta,0}^{-1}(y) = y$ and
$f_{\beta,\sigma,\theta,n+1}^{-1}(y) =
f_{\beta,\sigma,\theta}^{-1}\bigl(f_{\beta,\sigma,g(\theta),n}^{-1}(y)\bigr)$. -/
noncomputable def fiberInvIter (α β σ : ℝ) (θ : Circle2Pi) : ℕ → ℝ → ℝ
  | 0, y => y
  | n + 1, y => fiberInvθ α β σ θ (fiberInvIter α β σ (triplingMap θ) n y)

@[simp]
lemma fiberInvIter_zero (α β σ : ℝ) (θ : Circle2Pi) (y : ℝ) :
    fiberInvIter α β σ θ 0 y = y := by rfl

@[simp]
lemma fiberInvIter_succ (α β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (y : ℝ) :
    fiberInvIter α β σ θ (n + 1) y =
      fiberInvθ α β σ θ (fiberInvIter α β σ (triplingMap θ) n y) := by rfl

/-- Right-composition identity
$f_{\beta,\sigma,\theta,n+1}^{-1}(y) = f_{\beta,\sigma,\theta,n}^{-1}(x')$ with
$x' = f_{\beta,\sigma,g^n(\theta)}^{-1}(y)$ from Appendix A.10 (`rethinkingnoise.tex:846`). -/
lemma fiberInvIter_succ_right (α β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (y : ℝ) :
    fiberInvIter α β σ θ (n + 1) y =
      fiberInvIter α β σ θ n (fiberInvθ α β σ (triplingMap^[n] θ) y) := by
  induction n generalizing θ with
  | zero => simp
  | succ k ih =>
    rw [fiberInvIter_succ, ih (triplingMap θ), iterate_succ_apply, fiberInvIter_succ]

@[simp]
lemma fiberInvIter_fiberIter {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Circle2Pi) (n : ℕ) (x : ℝ) :
    fiberInvIter α β σ θ n (fiberIter α β σ θ n x) = x := by
  induction n generalizing θ x with
  | zero => simp
  | succ k ih =>
    rw [fiberInvIter_succ, fiberIter_succ', ih (triplingMap θ), fiberInvθ_fiberMap hα]

@[simp]
lemma fiberInvIter_zero_angle (α β σ : ℝ) (n : ℕ) (y : ℝ) :
    fiberInvIter α β σ 0 n y = (fiberInv α (β + σ))^[n] y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [fiberInvIter_succ, triplingMap_zero, ih, fiberInvθ_def, circleCos_zero, mul_one,
      iterate_succ_apply']

@[simp]
lemma fiberInvIter_circlePi_angle (α β σ : ℝ) (n : ℕ) (y : ℝ) :
    fiberInvIter α β σ circlePi n y = (fiberInv α (β - σ))^[n] y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [fiberInvIter_succ, triplingMap_circlePi, ih, fiberInvθ_def, circleCos_circlePi,
      mul_neg_one, ← sub_eq_add_neg, iterate_succ_apply']

/-! ### Skew-product map $G_{\beta,\sigma}$, involution $\iota$, and absorbing box -/

/-- The chaotically forced skew-product map
$G_{\beta,\sigma}(x, \theta) = (f_{\beta,\sigma,\theta}(x), g(\theta))$ on
$\mathbb{R} \times \mathbb{S}^1$. -/
noncomputable def skewMap (α β σ : ℝ) (p : ℝ × Circle2Pi) : ℝ × Circle2Pi :=
  (fiberMap α β σ p.2 p.1, triplingMap p.2)

lemma skewMap_def (α β σ : ℝ) (p : ℝ × Circle2Pi) :
    skewMap α β σ p = (fiberMap α β σ p.2 p.1, triplingMap p.2) := by rfl

@[simp]
lemma skewMap_apply (α β σ : ℝ) (x : ℝ) (θ : Circle2Pi) :
    skewMap α β σ (x, θ) = (fiberMap α β σ θ x, triplingMap θ) := by rfl

lemma skewMap_iterate (α β σ : ℝ) (n : ℕ) (x : ℝ) (θ : Circle2Pi) :
    (skewMap α β σ)^[n] (x, θ) = (fiberIter α β σ θ n x, triplingMap^[n] θ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih, skewMap_apply, fiberIter_succ, iterate_succ_apply']

lemma continuous_skewMap_joint (α : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × Circle2Pi) ↦ skewMap α p.1.1 p.1.2 p.2) :=
  (continuous_fiberMap_joint α).prodMk
    (continuous_triplingMap.comp (continuous_snd.comp continuous_snd))

@[fun_prop]
lemma continuous_skewMap (α β σ : ℝ) : Continuous (skewMap α β σ) :=
  (continuous_skewMap_joint α).comp
    ((continuous_const (y := (β, σ))).prodMk continuous_id)

@[fun_prop]
lemma measurable_skewMap (α β σ : ℝ) : Measurable (skewMap α β σ) :=
  (continuous_skewMap α β σ).measurable

lemma semiconj_snd_skewMap (α β σ : ℝ) :
    Semiconj Prod.snd (skewMap α β σ) triplingMap := fun _ ↦ rfl

/-- The symmetry involution $\iota(x, \theta) = (-x, \theta + \pi)$ on
$\mathbb{R} \times \mathbb{S}^1$. -/
noncomputable def conjInvolution : (ℝ × Circle2Pi) ≃ₜ (ℝ × Circle2Pi) where
  toFun p := (-p.1, p.2 + circlePi)
  invFun p := (-p.1, p.2 + circlePi)
  left_inv p := by ext <;> simp [add_assoc]
  right_inv p := by ext <;> simp [add_assoc]
  continuous_toFun := continuous_fst.neg.prodMk (continuous_snd.add continuous_const)
  continuous_invFun := continuous_fst.neg.prodMk (continuous_snd.add continuous_const)

@[simp]
lemma conjInvolution_apply (x : ℝ) (θ : Circle2Pi) :
    conjInvolution (x, θ) = (-x, θ + circlePi) := by rfl

@[simp]
lemma conjInvolution_symm_eq : conjInvolution.symm = conjInvolution := by rfl

/-- Conjugacy identity $G_{\beta,\sigma} \circ \iota = \iota \circ G_{-\beta,\sigma}$. -/
lemma conjInvolution_semiconj_skewMap (α β σ : ℝ) :
    Semiconj conjInvolution (skewMap α (-β) σ) (skewMap α β σ) := by
  intro ⟨x, θ⟩
  ext
  · simp [fiberMap_add_circlePi_neg]
  · simp [triplingMap_add_circlePi]

lemma conjInvolution_semiconj_skewMap_symm (α β σ : ℝ) :
    Semiconj conjInvolution (skewMap α β σ) (skewMap α (-β) σ) := by
  simpa using conjInvolution_semiconj_skewMap α (-β) σ

lemma conjInvolution_measurePreserving_prod :
    MeasurePreserving conjInvolution
      ((volume : Measure ℝ).prod circleProbMeasure)
      ((volume : Measure ℝ).prod circleProbMeasure) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod measurePreserving_add_circlePi

/-- Compact absorbing rectangle
$[\beta - \alpha\frac{\pi}{2} - |\sigma| - 1, \beta + \alpha\frac{\pi}{2} + |\sigma| + 1] \times
\mathbb{S}^1$ containing the image $G_{\beta,\sigma}(\mathbb{R} \times \mathbb{S}^1)$. -/
noncomputable def closedRangeBox (α β σ : ℝ) : Set (ℝ × Circle2Pi) :=
  Set.Icc (β - α * (Real.pi / 2) - |σ| - 1) (β + α * (Real.pi / 2) + |σ| + 1) ×ˢ Set.univ

lemma isCompact_closedRangeBox (α β σ : ℝ) : IsCompact (closedRangeBox α β σ) :=
  isCompact_Icc.prod isCompact_univ

lemma skewMap_mem_closedRangeBox {α : ℝ} (hα : 0 < α) (β σ : ℝ) (p : ℝ × Circle2Pi) :
    skewMap α β σ p ∈ closedRangeBox α β σ := by
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  all_goals
    rw [skewMap_def, fiberMap_eq_arctan]
    have h1 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan p.1) hα
    have h2 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two p.1) hα
    have hcos : |σ * circleCos p.2| ≤ |σ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg σ) (abs_circleCos_le_one p.2)
    have hcos' := abs_le.mp hcos
    linarith

lemma skewMap_iterate_mem_closedRangeBox {α : ℝ} (hα : 0 < α) (β σ : ℝ)
    (p : ℝ × Circle2Pi) {n : ℕ} (hn : 1 ≤ n) :
    (skewMap α β σ)^[n] p ∈ closedRangeBox α β σ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iterate_succ_apply']
  exact skewMap_mem_closedRangeBox hα β σ _

/-! ### Section 4: Time-varying non-autonomous map and bounding trajectories -/

/-- Forward iterates of the time-varying non-autonomous map
$x_{n+1} = f_{\beta_n, \sigma_n, g^n(\theta)}(x_n)$. -/
noncomputable def nonautFiberIter (α : ℝ) (βSeq σSeq : ℕ → ℝ) (θ : Circle2Pi) :
    ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => fiberMap α (βSeq n) (σSeq n) (triplingMap^[n] θ)
      (nonautFiberIter α βSeq σSeq θ n x)

lemma strictMono_nonautFiberIter {α : ℝ} (hα : 0 < α) (βSeq σSeq : ℕ → ℝ)
    (θ : Circle2Pi) (n : ℕ) :
    StrictMono (nonautFiberIter α βSeq σSeq θ n) := by
  induction n with
  | zero => exact strictMono_id
  | succ k ih =>
    intro x y hxy
    exact strictMono_fiberMap hα _ _ _ (ih hxy)

lemma monotone_nonautFiberIter {α : ℝ} (hα : 0 < α) (βSeq σSeq : ℕ → ℝ)
    (θ : Circle2Pi) (n : ℕ) :
    Monotone (nonautFiberIter α βSeq σSeq θ n) :=
  (strictMono_nonautFiberIter hα βSeq σSeq θ n).monotone

private lemma nonautFiberIter_succ_shift (α : ℝ) (βSeq σSeq : ℕ → ℝ) (θ : Circle2Pi)
    (k : ℕ) (x : ℝ) :
    nonautFiberIter α βSeq σSeq θ (k + 1) x =
      nonautFiberIter α (fun n ↦ βSeq (n + 1)) (fun n ↦ σSeq (n + 1))
        (triplingMap θ) k (fiberMap α (βSeq 0) (σSeq 0) θ x) := by
  induction k with
  | zero => simp [nonautFiberIter]
  | succ m ih =>
    rw [nonautFiberIter, ih, nonautFiberIter, iterate_succ_apply]

/-- Bounding trajectory inequality (Eq. (2) / Eq. (9)): given any interval
$[x_1^-, x_1^+] \supseteq \mathrm{I}_{\beta_0, \sigma_0}$, every trajectory $(x_n)_{n \ge 0}$
satisfies $x_n^- \le x_n \le x_n^+$ for all $n \ge 1$, where $x_n^\pm$ starts at $n = 1$ with
value $x_1^\pm$. -/
theorem nonautFiberIter_bounding {α : ℝ} (hα : 0 < α) (βSeq σSeq : ℕ → ℝ)
    (hσ₀ : 0 ≤ σSeq 0) {x₁Minus x₁Plus : ℝ}
    (hI : fiberRange α (βSeq 0) (σSeq 0) ⊆ Set.Icc x₁Minus x₁Plus)
    (θ : Circle2Pi) (x₀ : ℝ) (k : ℕ) :
    nonautFiberIter α (fun n ↦ βSeq (n + 1)) (fun n ↦ σSeq (n + 1))
        (triplingMap θ) k x₁Minus ≤
      nonautFiberIter α βSeq σSeq θ (k + 1) x₀ ∧
      nonautFiberIter α βSeq σSeq θ (k + 1) x₀ ≤
        nonautFiberIter α (fun n ↦ βSeq (n + 1)) (fun n ↦ σSeq (n + 1))
          (triplingMap θ) k x₁Plus := by
  have h0 := hI (fiberMap_mem_fiberRange hα hσ₀ θ x₀)
  rw [nonautFiberIter_succ_shift]
  have hmono := monotone_nonautFiberIter hα (fun n ↦ βSeq (n + 1))
    (fun n ↦ σSeq (n + 1)) (triplingMap θ) k
  exact ⟨hmono h0.1, hmono h0.2⟩

end Papers.arxiv_2405_11680
