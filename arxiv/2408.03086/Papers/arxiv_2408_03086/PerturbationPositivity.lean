/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v1, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2408_03086.SecondOrderGKS

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef

/-!
# Rayleigh–Schrödinger Perturbation Theory for the Open-System GKS Matrix

Formalization of the Rayleigh–Schrödinger eigenvalue perturbation theory in Subsection 6.3 of
`GCI_8.tex` (arXiv:2408.03086) under
standard Lean axioms: derivation of the zeroth-, first-, and second-order perturbation equations
from second-order Peano Taylor expansions (–), the
zeroth-order eigenbasis dichotomy, the vanishing first-order shift and
exact $\varphi_1^{\mathrm{none}}$ component, the second-order perturbation
identity, and the repaired second-order shift in the degenerate kernel
incorporating the nonzero cross term $\langle \varphi_0 \mid g_1 \mid \varphi_1 \rangle$
(repairing  and ).

## Main declarations

- `rayleighSchrodinger_equations_of_taylor`
- `rayleighSchrodinger_zerothOrder`
- `rayleighSchrodinger_firstOrder`
- `rayleighSchrodinger_secondOrder_eq`
- `perturbed_eigenvalue_secondOrder_repaired`
- `peano_taylor_secondOrder_real`

## Source correspondence

Cites `GCI_8.tex`: Subsection 6.3,
, , and
(`rayleighSchrodinger_equations_of_taylor`, `rayleighSchrodinger_zerothOrder`),
 and  (`rayleighSchrodinger_firstOrder`), and
– (`rayleighSchrodinger_secondOrder_eq`,
`perturbed_eigenvalue_secondOrder_repaired`).

## Formalization notes

- **Perturbation equations**: In ,
  the claim that $\langle \varphi_0^{(i)} \mid g_1 \mid \varphi_0 \rangle = 0$ for all
  $0 < i < N^2$ when $\epsilon_0 = 0$ fails on the $N$-eigenvector $\delta_0$ whenever
  $\sum_\beta (h^\beta + v^{\beta,(i_0,i_0)}) \varphi_0^\beta \neq 0$; consequently
  $\langle \varphi_0 \mid g_1 \mid \varphi_1 \rangle = -|\sum_\beta c_\beta \varphi_0^\beta|^2$
  is nonzero in general and cancels the rank-one coherent part of
  $\langle \varphi_0 \mid g_2 \mid \varphi_0 \rangle$, yielding the repaired shift
  $\epsilon_2 = \langle \varphi_{0,\mathrm{some}} \mid D \mid \varphi_{0,\mathrm{some}} \rangle
  \ge 0$ (`perturbed_eigenvalue_secondOrder_repaired`).
-/

public section

noncomputable section

open scoped Asymptotics ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology
  TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. Rayleigh–Schrödinger perturbation theory and repaired second-order shift -/

section PerturbationTheory

private lemma poly2_eq_zero_of_isLittleO {a₀ a₁ a₂ : ℂ}
    (h : (fun t : ℝ ↦ a₀ + (t : ℂ) * a₁ + ((t ^ 2 : ℝ) : ℂ) * a₂) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2)) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  have ha₀ : a₀ = 0 := by
    have hb := (Asymptotics.isLittleO_iff.mp h one_pos).self_of_nhds
    simpa using hb
  simp only [ha₀, zero_add] at h
  have ha₁ : a₁ = 0 := by
    by_contra hne
    have hpos : 0 < ‖a₁‖ := norm_pos_iff.mpr hne
    rcases Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp h one_pos) with
      ⟨δ, hδ, hball⟩
    let t : ℝ := min (δ / 2) (‖a₁‖ / (2 * (1 + ‖a₂‖)))
    have htpos : 0 < t := lt_min (half_pos hδ) (div_pos hpos (by positivity))
    have htdist : dist t 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos htpos]
      linarith [min_le_left (δ / 2) (‖a₁‖ / (2 * (1 + ‖a₂‖)))]
    have hbt := hball htdist
    have htri : ‖(t : ℂ) * a₁‖ ≤
        ‖(t : ℂ) * a₁ + ((t ^ 2 : ℝ) : ℂ) * a₂‖ + ‖((t ^ 2 : ℝ) : ℂ) * a₂‖ := by
      calc ‖(t : ℂ) * a₁‖
          = ‖((t : ℂ) * a₁ + ((t ^ 2 : ℝ) : ℂ) * a₂) - ((t ^ 2 : ℝ) : ℂ) * a₂‖ := by
              rw [add_sub_cancel_right]
        _ ≤ ‖(t : ℂ) * a₁ + ((t ^ 2 : ℝ) : ℂ) * a₂‖ + ‖((t ^ 2 : ℝ) : ℂ) * a₂‖ :=
              norm_sub_le _ _
    have hbound : t * ‖a₁‖ ≤ t ^ 2 * (1 + ‖a₂‖) := by
      have hn1 : ‖(t : ℂ) * a₁‖ = t * ‖a₁‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le]
      have hn2 : ‖((t ^ 2 : ℝ) : ℂ) * a₂‖ = t ^ 2 * ‖a₂‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
      have hn3 : 1 * ‖t ^ 2‖ = t ^ 2 := by
        rw [one_mul, Real.norm_of_nonneg (sq_nonneg t)]
      linarith [htri, hbt]
    have hdiv : ‖a₁‖ ≤ t * (1 + ‖a₂‖) := by
      have hmul : t * ‖a₁‖ ≤ t * (t * (1 + ‖a₂‖)) := by linarith
      exact le_of_mul_le_mul_left hmul htpos
    have ht_le : t ≤ ‖a₁‖ / (2 * (1 + ‖a₂‖)) := min_le_right _ _
    have hcontra : ‖a₁‖ ≤ ‖a₁‖ / 2 := by
      calc ‖a₁‖ ≤ t * (1 + ‖a₂‖) := hdiv
        _ ≤ (‖a₁‖ / (2 * (1 + ‖a₂‖))) * (1 + ‖a₂‖) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = ‖a₁‖ / 2 := by
            have hd : (1 + ‖a₂‖) ≠ 0 := by positivity
            field_simp [hd]
    linarith
  simp only [ha₁, mul_zero, zero_add] at h
  have ha₂ : a₂ = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg a₂)
    rcases Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp h hε) with ⟨δ, hδ, hball⟩
    let t : ℝ := δ / 2
    have htpos : 0 < t := half_pos hδ
    have htdist : dist t 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos htpos]
      exact half_lt_self hδ
    have hbt := hball htdist
    have hn : t ^ 2 * ‖a₂‖ ≤ ε * t ^ 2 := by
      have hn2 : ‖((t ^ 2 : ℝ) : ℂ) * a₂‖ = t ^ 2 * ‖a₂‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
      have hnt : ‖t ^ 2‖ = t ^ 2 := Real.norm_of_nonneg (sq_nonneg t)
      rw [hn2, hnt] at hbt
      exact hbt
    have hle : ‖a₂‖ ≤ ε := (mul_le_mul_iff_left₀ (sq_pos_of_pos htpos)).mp (by linarith [hn])
    linarith
  exact ⟨ha₀, ha₁, ha₂⟩

private lemma isLittleO_pow3_mul (c : ℂ) :
    (fun t : ℝ ↦ ((t ^ 3 : ℝ) : ℂ) * c) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr
    ⟨ε / (‖c‖ + 1), div_pos hε (by positivity), fun {t} ht ↦ ?_⟩
  rw [Real.dist_0_eq_abs] at ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_pow]
  have h1 : |t| * ‖c‖ ≤ ε := by
    have hc : |t| ≤ ε / (‖c‖ + 1) := ht.le
    calc |t| * ‖c‖ ≤ (ε / (‖c‖ + 1)) * ‖c‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg c)
      _ ≤ (ε / (‖c‖ + 1)) * (‖c‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hε (by positivity)).le
      _ = ε := by
          have hd : ‖c‖ + 1 ≠ 0 := by positivity
          field_simp [hd]
  calc |t| ^ 3 * ‖c‖ = (|t| * ‖c‖) * |t| ^ 2 := by ring
    _ ≤ ε * |t| ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

private lemma isLittleO_pow4_mul (c : ℂ) :
    (fun t : ℝ ↦ ((t ^ 4 : ℝ) : ℂ) * c) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr
    ⟨min 1 (ε / (‖c‖ + 1)), lt_min one_pos (div_pos hε (by positivity)), fun {t} ht ↦ ?_⟩
  rw [Real.dist_0_eq_abs] at ht
  have ht1 : |t| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
  have ht2 : |t| ≤ ε / (‖c‖ + 1) := (ht.trans_le (min_le_right _ _)).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_pow]
  have h1 : |t| ^ 2 * ‖c‖ ≤ ε := by
    have hsq : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    calc |t| ^ 2 * ‖c‖ ≤ |t| * ‖c‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg c)
      _ ≤ (ε / (‖c‖ + 1)) * ‖c‖ := mul_le_mul_of_nonneg_right ht2 (norm_nonneg c)
      _ ≤ (ε / (‖c‖ + 1)) * (‖c‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hε (by positivity)).le
      _ = ε := by
          have hd : ‖c‖ + 1 ≠ 0 := by positivity
          field_simp [hd]
  calc |t| ^ 4 * ‖c‖ = (|t| ^ 2 * ‖c‖) * |t| ^ 2 := by ring
    _ ≤ ε * |t| ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

private lemma isLittleO_mul_bounded {r b : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hr : r =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2)) (hb : ∀ᶠ t in 𝓝 (0 : ℝ), ‖b t‖ ≤ B) :
    (fun t : ℝ ↦ r t * b t) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isLittleO_iff] at hr ⊢
  intro ε hε
  filter_upwards [hr (div_pos hε (by linarith : (0 : ℝ) < B + 1)), hb] with t hrt hbt
  calc ‖r t * b t‖ = ‖r t‖ * ‖b t‖ := norm_mul _ _
    _ ≤ (ε / (B + 1) * ‖t ^ 2‖) * B :=
        mul_le_mul hrt hbt (norm_nonneg _) (by positivity)
    _ ≤ (ε / (B + 1) * ‖t ^ 2‖) * (B + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε * ‖t ^ 2‖ := by
        have hd : B + 1 ≠ 0 := by positivity
        field_simp [hd]

private lemma poly2_bounded (a₀ a₁ a₂ : ℂ) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ‖a₀ + (t : ℂ) * a₁ + ((t ^ 2 : ℝ) : ℂ) * a₂‖ ≤ ‖a₀‖ + ‖a₁‖ + ‖a₂‖ := by
  refine Metric.eventually_nhds_iff.mpr ⟨(1 : ℝ), one_pos, fun {t : ℝ} ht ↦ ?_⟩
  rw [Real.dist_0_eq_abs] at ht
  have ht1 : |t| ≤ 1 := ht.le
  have ht2 : |t ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg t]
  calc ‖a₀ + (t : ℂ) * a₁ + ((t ^ 2 : ℝ) : ℂ) * a₂‖
      ≤ ‖a₀ + (t : ℂ) * a₁‖ + ‖((t ^ 2 : ℝ) : ℂ) * a₂‖ := norm_add_le _ _
    _ ≤ (‖a₀‖ + ‖(t : ℂ) * a₁‖) + ‖((t ^ 2 : ℝ) : ℂ) * a₂‖ := by
        linarith [norm_add_le a₀ ((t : ℂ) * a₁)]
    _ = ‖a₀‖ + |t| * ‖a₁‖ + |t ^ 2| * ‖a₂‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖a₀‖ + 1 * ‖a₁‖ + 1 * ‖a₂‖ := by
        gcongr
    _ = ‖a₀‖ + ‖a₁‖ + ‖a₂‖ := by ring

private lemma isLittleO_poly2_mul {f k : ℝ → ℂ} {f₀ f₁ f₂ k₀ k₁ k₂ : ℂ}
    (hf : (fun t : ℝ ↦ f t - (f₀ + (t : ℂ) * f₁ + ((t ^ 2 : ℝ) : ℂ) * f₂)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2))
    (hk : (fun t : ℝ ↦ k t - (k₀ + (t : ℂ) * k₁ + ((t ^ 2 : ℝ) : ℂ) * k₂)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2)) :
    (fun t : ℝ ↦ f t * k t -
      (f₀ * k₀ + (t : ℂ) * (f₀ * k₁ + f₁ * k₀) +
        ((t ^ 2 : ℝ) : ℂ) * (f₀ * k₂ + f₁ * k₁ + f₂ * k₀))) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  let Pf : ℝ → ℂ := fun t ↦ f₀ + (t : ℂ) * f₁ + ((t ^ 2 : ℝ) : ℂ) * f₂
  let Pk : ℝ → ℂ := fun t ↦ k₀ + (t : ℂ) * k₁ + ((t ^ 2 : ℝ) : ℂ) * k₂
  let Rf : ℝ → ℂ := fun t ↦ f t - Pf t
  let Rk : ℝ → ℂ := fun t ↦ k t - Pk t
  have hk_bound : ∀ᶠ t in 𝓝 (0 : ℝ), ‖k t‖ ≤ 1 + (‖k₀‖ + ‖k₁‖ + ‖k₂‖) := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hk one_pos,
      Metric.eventually_nhds_iff.mpr ⟨(1 : ℝ), one_pos, fun {t} ht ↦ ht⟩,
      poly2_bounded k₀ k₁ k₂] with t hkt hball hpk
    have htk : ‖t ^ 2‖ ≤ 1 := by
      rw [Real.dist_0_eq_abs] at hball
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg t]
    have hk_le : ‖k t‖ ≤ ‖Rk t‖ + ‖Pk t‖ := by
      simpa [Rk] using norm_add_le (k t - Pk t) (Pk t)
    have hRk_le : ‖Rk t‖ ≤ 1 := by
      calc ‖Rk t‖ ≤ 1 * ‖t ^ 2‖ := hkt
        _ ≤ 1 := by linarith
    linarith
  have hB1 : 0 ≤ 1 + (‖k₀‖ + ‖k₁‖ + ‖k₂‖) := by positivity
  have hB2 : 0 ≤ ‖f₀‖ + ‖f₁‖ + ‖f₂‖ :=
    add_nonneg (add_nonneg (norm_nonneg f₀) (norm_nonneg f₁)) (norm_nonneg f₂)
  have ht1 : (fun t ↦ Rf t * k t) =o[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) :=
    isLittleO_mul_bounded hB1 hf hk_bound
  have ht2 : (fun t ↦ Pf t * Rk t) =o[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) := by
    have hcomm : (fun t ↦ Pf t * Rk t) = fun t ↦ Rk t * Pf t := by ext t; ring
    rw [hcomm]
    exact isLittleO_mul_bounded hB2 hk (poly2_bounded f₀ f₁ f₂)
  have ht3 : (fun t : ℝ ↦ ((t ^ 3 : ℝ) : ℂ) * (f₁ * k₂ + f₂ * k₁)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := isLittleO_pow3_mul _
  have ht4 : (fun t : ℝ ↦ ((t ^ 4 : ℝ) : ℂ) * (f₂ * k₂)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := isLittleO_pow4_mul _
  have hsum := ((ht1.add ht2).add ht3).add ht4
  have heq : (fun t : ℝ ↦ Rf t * k t + Pf t * Rk t +
        ((t ^ 3 : ℝ) : ℂ) * (f₁ * k₂ + f₂ * k₁) + ((t ^ 4 : ℝ) : ℂ) * (f₂ * k₂)) =
      fun t : ℝ ↦ f t * k t -
        (f₀ * k₀ + (t : ℂ) * (f₀ * k₁ + f₁ * k₀) +
          ((t ^ 2 : ℝ) : ℂ) * (f₀ * k₂ + f₁ * k₁ + f₂ * k₀)) := by
    ext t
    dsimp [Rf, Rk, Pf, Pk]
    push_cast
    ring
  exact heq ▸ hsum

/-- Second-order Peano Taylor expansion for a twice-differentiable real-valued function near
$t = 0$, lifted to $\mathbb{C}$. -/
theorem peano_taylor_secondOrder_real {f f' : ℝ → ℝ} {f''₀ : ℝ}
    (hf : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s) (hf'' : HasDerivAt f' f''₀ 0) :
    (fun t : ℝ ↦ ((f t - (f 0 + t * f' 0 + t ^ 2 / 2 * f''₀) : ℝ) : ℂ)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  rcases Metric.eventually_nhds_iff.mp hf with ⟨δ, hδ, hball⟩
  let s := Set.Ioo (-δ) δ
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
  have hnhds : 𝓝[s] (0 : ℝ) = 𝓝 0 := nhdsWithin_eq_nhds.mpr hs_nhds
  let R : ℝ → ℝ := fun t ↦ f t - (f 0 + t * f' 0 + t ^ 2 / 2 * f''₀)
  let R' : ℝ → ℝ := fun t ↦ f' t - (f' 0 + t * f''₀)
  have hR_deriv : ∀ t ∈ s, HasDerivWithinAt R (R' t) s t := by
    intro t ht
    have hdist : dist t 0 < δ := by rw [Real.dist_0_eq_abs, abs_lt]; exact ht
    have hd1 : HasDerivAt (fun u : ℝ ↦ f 0 + u * f' 0) (f' 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (f' 0)).const_add (f 0)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 * f''₀) (t * f''₀) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact hp.mul_const f''₀
    exact ((hball hdist).sub (hd1.add hd2)).hasDerivWithinAt
  have hR'_o : R' =o[𝓝[s] (0 : ℝ)] (fun t : ℝ ↦ (t - 0) ^ 1) := by
    rw [hnhds]
    simpa [R', sub_zero, pow_one, sub_sub] using hasDerivAt_iff_isLittleO.mp hf''
  have hpeano := (convex_Ioo (-δ) δ).isLittleO_pow_succ_real
    (show (0 : ℝ) ∈ s from ⟨by linarith, hδ⟩) hR_deriv hR'_o
  rw [hnhds] at hpeano
  have hR0 : R 0 = 0 := by simp [R]
  have hpeano' : R =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    convert hpeano using 1
    · ext t; rw [hR0, sub_zero]
    · ext t; simp [one_add_one_eq_two]
  rw [Asymptotics.isLittleO_iff] at hpeano' ⊢
  intro ε hε
  filter_upwards [hpeano' hε] with t ht
  dsimp only [R] at ht ⊢
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact ht

/-- Rayleigh–Schrödinger normalization and eigenvalue-perturbation equations at
orders $t^0, t^1, t^2$ derived
rigorously from second-order Peano Taylor expansions of $g(t)$, $\varphi(t)$, and $\epsilon(t)$.
-/
theorem rayleighSchrodinger_equations_of_taylor {α : Type*} [Fintype α]
    {g : ℝ → Matrix α α ℂ} {g₀ g₁ g₂ : Matrix α α ℂ}
    (hg : ∀ a b, (fun t : ℝ ↦ g t a b -
      (g₀ a b + (t : ℂ) * g₁ a b + ((t ^ 2 : ℝ) : ℂ) * g₂ a b)) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ 2))
    {φ : ℝ → α → ℂ} {φ₀ φ₁ φ₂ : α → ℂ}
    (hφ : ∀ b, (fun t : ℝ ↦ φ t b -
      (φ₀ b + (t : ℂ) * φ₁ b + ((t ^ 2 : ℝ) : ℂ) * φ₂ b)) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ 2))
    {ε : ℝ → ℂ} {ε₀ ε₁ ε₂ : ℂ}
    (hε : (fun t : ℝ ↦ ε t - (ε₀ + (t : ℂ) * ε₁ + ((t ^ 2 : ℝ) : ℂ) * ε₂)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2))
    (heig : ∀ᶠ t in 𝓝 (0 : ℝ), g t *ᵥ φ t = ε t • φ t)
    (hnorm : ∀ᶠ t in 𝓝 (0 : ℝ), star φ₀ ⬝ᵥ φ t = 1) :
    (star φ₀ ⬝ᵥ φ₀ = 1 ∧ star φ₀ ⬝ᵥ φ₁ = 0 ∧ star φ₀ ⬝ᵥ φ₂ = 0) ∧
      (g₀ *ᵥ φ₀ = ε₀ • φ₀) ∧
      (g₀ *ᵥ φ₁ + g₁ *ᵥ φ₀ = ε₀ • φ₁ + ε₁ • φ₀) ∧
      (g₀ *ᵥ φ₂ + g₁ *ᵥ φ₁ + g₂ *ᵥ φ₀ = ε₀ • φ₂ + ε₁ • φ₁ + ε₂ • φ₀) := by
  have hnorm_res :
      (fun t : ℝ ↦ star φ₀ ⬝ᵥ φ t -
        (star φ₀ ⬝ᵥ φ₀ + (t : ℂ) * (star φ₀ ⬝ᵥ φ₁) +
          ((t ^ 2 : ℝ) : ℂ) * (star φ₀ ⬝ᵥ φ₂))) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ 2) := by
    have hterm : ∀ b : α, (fun t : ℝ ↦ star (φ₀ b) * φ t b -
        (star (φ₀ b) * φ₀ b + (t : ℂ) * (star (φ₀ b) * φ₁ b) +
          ((t ^ 2 : ℝ) : ℂ) * (star (φ₀ b) * φ₂ b))) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ 2) := fun b ↦ by
      have hm := (hφ b).const_mul_left (star (φ₀ b))
      refine Asymptotics.IsLittleO.congr' hm ?_ Filter.EventuallyEq.rfl
      refine Filter.Eventually.of_forall fun t ↦ ?_
      ring
    have hs := Asymptotics.IsLittleO.sum fun b (_ : b ∈ Finset.univ) ↦ hterm b
    refine Asymptotics.IsLittleO.congr' hs ?_ Filter.EventuallyEq.rfl
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [Finset.sum_apply, dotProduct, Pi.star_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnorm_poly :
      (fun t : ℝ ↦ (1 - star φ₀ ⬝ᵥ φ₀) + (t : ℂ) * (-(star φ₀ ⬝ᵥ φ₁)) +
        ((t ^ 2 : ℝ) : ℂ) * (-(star φ₀ ⬝ᵥ φ₂))) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    refine hnorm_res.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hnorm] with t ht
    rw [ht]
    ring
  obtain ⟨hn0, hn1, hn2⟩ := poly2_eq_zero_of_isLittleO hnorm_poly
  have hn0' : star φ₀ ⬝ᵥ φ₀ = 1 := (sub_eq_zero.mp hn0).symm
  have hn1' : star φ₀ ⬝ᵥ φ₁ = 0 := neg_eq_zero.mp hn1
  have hn2' : star φ₀ ⬝ᵥ φ₂ = 0 := neg_eq_zero.mp hn2
  have heig_diff (a : α) :
      (fun t : ℝ ↦ ((g₀ *ᵥ φ₀ - ε₀ • φ₀) a) +
        (t : ℂ) * ((g₀ *ᵥ φ₁ + g₁ *ᵥ φ₀ - (ε₀ • φ₁ + ε₁ • φ₀)) a) +
        ((t ^ 2 : ℝ) : ℂ) *
          ((g₀ *ᵥ φ₂ + g₁ *ᵥ φ₁ + g₂ *ᵥ φ₀ - (ε₀ • φ₂ + ε₁ • φ₁ + ε₂ • φ₀)) a)) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ 2) := by
    have hlhs :
        (fun t : ℝ ↦ (g t *ᵥ φ t) a -
          ((g₀ *ᵥ φ₀) a + (t : ℂ) * ((g₀ *ᵥ φ₁ + g₁ *ᵥ φ₀) a) +
            ((t ^ 2 : ℝ) : ℂ) * ((g₀ *ᵥ φ₂ + g₁ *ᵥ φ₁ + g₂ *ᵥ φ₀) a))) =o[𝓝 (0 : ℝ)]
          (fun t : ℝ ↦ t ^ 2) := by
      have hterm : ∀ b : α, (fun t : ℝ ↦ g t a b * φ t b -
          (g₀ a b * φ₀ b + (t : ℂ) * (g₀ a b * φ₁ b + g₁ a b * φ₀ b) +
            ((t ^ 2 : ℝ) : ℂ) * (g₀ a b * φ₂ b + g₁ a b * φ₁ b + g₂ a b * φ₀ b))) =o[𝓝 (0 : ℝ)]
          (fun t : ℝ ↦ t ^ 2) := fun b ↦ isLittleO_poly2_mul (hg a b) (hφ b)
      have hs := Asymptotics.IsLittleO.sum fun b (_ : b ∈ Finset.univ) ↦ hterm b
      refine Asymptotics.IsLittleO.congr' hs ?_ Filter.EventuallyEq.rfl
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      congr 1
      simp only [← Finset.mul_sum, ← Finset.sum_add_distrib]
    have hrhs :
        (fun t : ℝ ↦ (ε t • φ t) a -
          ((ε₀ • φ₀) a + (t : ℂ) * ((ε₀ • φ₁ + ε₁ • φ₀) a) +
            ((t ^ 2 : ℝ) : ℂ) * ((ε₀ • φ₂ + ε₁ • φ₁ + ε₂ • φ₀) a))) =o[𝓝 (0 : ℝ)]
          (fun t : ℝ ↦ t ^ 2) := by
      have hm := isLittleO_poly2_mul hε (hφ a)
      refine Asymptotics.IsLittleO.congr' hm ?_ Filter.EventuallyEq.rfl
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hsub := hrhs.sub hlhs
    refine hsub.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [heig] with t ht
    have hta := congrFun ht a
    rw [hta]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have heq_coeffs (a : α) := poly2_eq_zero_of_isLittleO (heig_diff a)
  refine ⟨⟨hn0', hn1', hn2'⟩, ?_, ?_, ?_⟩
  · ext a; exact sub_eq_zero.mp (heq_coeffs a).1
  · ext a; exact sub_eq_zero.mp (heq_coeffs a).2.1
  · ext a; exact sub_eq_zero.mp (heq_coeffs a).2.2

/-- Zeroth-order eigenvector dichotomy: for any adapted basis $F$ and
nonzero vector $\varphi_0$ solving $g_0 \varphi_0 = \epsilon_0 \varphi_0$, either $\epsilon_0 = N$
and $\varphi_0 \propto \delta_0$, or $\epsilon_0 = 0$ and $\varphi_0 \perp \delta_0$. -/
theorem rayleighSchrodinger_zerothOrder {H ι₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι₀] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) {φ₀ : Option ι₀ → ℂ} (hφ₀ : φ₀ ≠ 0) (ε₀ : ℂ)
    (heq : gksZeroOrder F *ᵥ φ₀ = ε₀ • φ₀) :
    (ε₀ = (Module.finrank ℂ H : ℂ) ∧ ∀ α : ι₀, φ₀ (some α) = 0) ∨
      (ε₀ = 0 ∧ φ₀ none = 0) := by
  have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
  have hmul : gksZeroOrder F *ᵥ φ₀ =
      fun a ↦ match a with | none => (Module.finrank ℂ H : ℂ) * φ₀ none | some _ => 0 := by
    ext a
    rw [gksZeroOrder_eq_ite hF, Matrix.mulVec, dotProduct, Fintype.sum_option]
    cases a <;> simp
  rw [hmul] at heq
  have h0 := congrFun heq none
  have hs (α : ι₀) := congrFun heq (some α)
  simp only [Pi.smul_apply, smul_eq_mul] at h0 hs
  by_cases hnone : φ₀ none = 0
  · right
    have hex : ∃ α : ι₀, φ₀ (some α) ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hφ₀ (funext fun a ↦ by cases a <;> simp [hnone, hno])
    rcases hex with ⟨α, hα⟩
    exact ⟨(mul_eq_zero.mp (hs α).symm).resolve_right hα, hnone⟩
  · left
    have hε : ε₀ = (Module.finrank ℂ H : ℂ) := mul_right_cancel₀ hnone h0.symm
    have hε0 : ε₀ ≠ 0 := by rw [hε]; exact Nat.cast_ne_zero.mpr hN.ne'
    exact ⟨hε, fun α ↦ (mul_eq_zero.mp (hs α).symm).resolve_left hε0⟩

/-- First-order Rayleigh–Schrödinger formula: $\epsilon_1 =
\langle \varphi_0 \mid g_1 \mid \varphi_0 \rangle = 0$ in both eigenspaces of $g_0$, and in the
degenerate kernel $\epsilon_0 = 0$, the first-order eigenvector correction has exact $0$-component
$\varphi_1^{\mathrm{none}} = -(\mathrm{i}/\sqrt{N})\sum_\beta (h^\beta + v^{\beta,(i_0,i_0)})
\varphi_0^\beta$. -/
theorem rayleighSchrodinger_firstOrder {H H_E ι₀ ιE : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀] [Fintype ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E) (h : ι₀ → ℝ)
    (hE : ιE × ιE → ℂ) (v : ι₀ → ιE × ιE → ℂ) (i₀ : ιE)
    {φ₀ φ₁ : Option ι₀ → ℂ} (hφ₀ : φ₀ ≠ 0) {ε₀ ε₁ : ℂ}
    (h0 : gksZeroOrder F *ᵥ φ₀ = ε₀ • φ₀)
    (h1 : gksZeroOrder F *ᵥ φ₁ +
      gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) *ᵥ φ₀ =
        ε₀ • φ₁ + ε₁ • φ₀)
    (hn0 : star φ₀ ⬝ᵥ φ₀ = 1) (hn1 : star φ₀ ⬝ᵥ φ₁ = 0) :
    ε₁ = star φ₀ ⬝ᵥ
        (gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) *ᵥ φ₀) ∧
      ε₁ = 0 ∧
      (ε₀ = 0 → φ₀ none = 0 →
        φ₁ none = -(Complex.I / (Real.sqrt (Module.finrank ℂ H) : ℂ)) *
          ∑ β : ι₀, ((h β : ℂ) + v β (i₀, i₀)) * φ₀ (some β)) := by
  let g₀ := gksZeroOrder F
  let g₁ := gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀)
  have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
  have hsN : (Real.sqrt (Module.finrank ℂ H) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hN0 : (Module.finrank ℂ H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdich := rayleighSchrodinger_zerothOrder hF hφ₀ ε₀ h0
  have hε₀_im : ε₀.im = 0 := by
    rcases hdich with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hε₀_star : star ε₀ = ε₀ := by
    rw [Complex.star_def, Complex.conj_eq_iff_im]; exact hε₀_im
  have hg₀_herm : g₀.IsHermitian := isHermitian_gksZeroOrder hF
  have hinner0 : star φ₀ ⬝ᵥ (g₀ *ᵥ φ₁) = ε₀ * (star φ₀ ⬝ᵥ φ₁) := by
    calc star φ₀ ⬝ᵥ (g₀ *ᵥ φ₁)
        = ∑ a, star (φ₀ a) * ∑ b, g₀ a b * φ₁ b := rfl
      _ = ∑ b, (∑ a, star (φ₀ a) * g₀ a b) * φ₁ b := by
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = ∑ b, star (∑ a, g₀ b a * φ₀ a) * φ₁ b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          congr 1
          simp only [star_sum, star_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hab := congrArg (fun M : Matrix (Option ι₀) (Option ι₀) ℂ ↦ M a b) hg₀_herm.eq
          rw [← hab, Matrix.conjTranspose_apply, mul_comm]
      _ = ∑ b, star ((g₀ *ᵥ φ₀) b) * φ₁ b := rfl
      _ = ε₀ * (star φ₀ ⬝ᵥ φ₁) := by
          calc ∑ b, star ((g₀ *ᵥ φ₀) b) * φ₁ b
              = ∑ b, star (ε₀ * φ₀ b) * φ₁ b := by
                  dsimp only [g₀]; simp only [h0, Pi.smul_apply, smul_eq_mul]
            _ = ∑ b, ε₀ * (star (φ₀ b) * φ₁ b) := Finset.sum_congr rfl fun b _ ↦ by
                rw [star_mul, hε₀_star]; ring
            _ = ε₀ * (star φ₀ ⬝ᵥ φ₁) := (Finset.mul_sum _ _ _).symm
  have hdot := congrArg (star φ₀ ⬝ᵥ ·) h1
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  rw [hinner0, hn1, hn0] at hdot
  simp only [mul_zero, zero_add, mul_one] at hdot
  have hε₁_eq : ε₁ = star φ₀ ⬝ᵥ (g₁ *ᵥ φ₀) := hdot.symm
  have hg₁_mul (w : Option ι₀ → ℂ) :
      (g₁ *ᵥ w) none = Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) *
        ∑ β : ι₀, ((h β : ℂ) + v β (i₀, i₀)) * w (some β) ∧
      ∀ α : ι₀, (g₁ *ᵥ w) (some α) =
        -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * ((h α : ℂ) + v α (i₀, i₀))) *
          w none := by
    refine ⟨?_, fun α ↦ ?_⟩
    · simp only [g₁, Matrix.mulVec, dotProduct, gksFirstOrder_totalHamiltonian_apply hF hFsa,
        Fintype.sum_option, zero_mul, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    · simp only [g₁, Matrix.mulVec, dotProduct, gksFirstOrder_totalHamiltonian_apply hF hFsa,
        Fintype.sum_option, zero_mul, Finset.sum_const_zero, add_zero]
  have hε₁_zero : ε₁ = 0 := by
    rcases hdich with ⟨_, hsome⟩ | ⟨rfl, hnone⟩
    · rw [hε₁_eq, dotProduct, Fintype.sum_option]
      simp only [Pi.star_apply, hsome, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
        (hg₁_mul φ₀).1, mul_zero]
    · rw [hε₁_eq, dotProduct, Fintype.sum_option]
      simp only [Pi.star_apply, hnone, star_zero, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [(hg₁_mul φ₀).2 α, hnone, mul_zero, mul_zero]
  refine ⟨hε₁_eq, hε₁_zero, fun hε0 hnone ↦ ?_⟩
  have hr0 := congrFun h1 none
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hε0, zero_mul, hε₁_zero, zero_add] at hr0
  have h1_none := (hg₁_mul φ₀).1
  dsimp only [g₁] at h1_none
  rw [h1_none] at hr0
  have hg0_n : (g₀ *ᵥ φ₁) none = (Module.finrank ℂ H : ℂ) * φ₁ none := by
    simp only [g₀, Matrix.mulVec, dotProduct, gksZeroOrder_apply hF, Fintype.sum_option]
    simp
  rw [hg0_n] at hr0
  have hsqN : (Real.sqrt (Module.finrank ℂ H) : ℂ) * (Real.sqrt (Module.finrank ℂ H) : ℂ) =
      (Module.finrank ℂ H : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Module.finrank ℂ H))
  calc φ₁ none
      = ((Module.finrank ℂ H : ℂ) * φ₁ none) / (Module.finrank ℂ H : ℂ) := by
          rw [mul_div_cancel_left₀ _ hN0]
    _ = (-(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) *
          ∑ β : ι₀, ((h β : ℂ) + v β (i₀, i₀)) * φ₀ (some β))) / (Module.finrank ℂ H : ℂ) := by
          rw [eq_neg_of_add_eq_zero_left hr0]
    _ = -(Complex.I / (Real.sqrt (Module.finrank ℂ H) : ℂ)) *
          ∑ β : ι₀, ((h β : ℂ) + v β (i₀, i₀)) * φ₀ (some β) := by
          rw [← hsqN]
          field_simp [hsN]

/-- Second-order Rayleigh–Schrödinger identity: for Hermitian $g_0$ with real
zeroth-order eigenvalue $\epsilon_0$, $\epsilon_2 = \langle \varphi_0 \mid g_1 \mid \varphi_1
\rangle + \langle \varphi_0 \mid g_2 \mid \varphi_0 \rangle$. -/
theorem rayleighSchrodinger_secondOrder_eq {α : Type*} [Fintype α]
    {g₀ : Matrix α α ℂ} (hg₀ : g₀.IsHermitian) (g₁ g₂ : Matrix α α ℂ)
    {φ₀ φ₁ φ₂ : α → ℂ} {ε₀ : ℝ} {ε₁ ε₂ : ℂ}
    (h0 : g₀ *ᵥ φ₀ = (ε₀ : ℂ) • φ₀)
    (h2 : g₀ *ᵥ φ₂ + g₁ *ᵥ φ₁ + g₂ *ᵥ φ₀ = (ε₀ : ℂ) • φ₂ + ε₁ • φ₁ + ε₂ • φ₀)
    (hn0 : star φ₀ ⬝ᵥ φ₀ = 1) (hn1 : star φ₀ ⬝ᵥ φ₁ = 0) (hn2 : star φ₀ ⬝ᵥ φ₂ = 0) :
    ε₂ = star φ₀ ⬝ᵥ (g₁ *ᵥ φ₁) + star φ₀ ⬝ᵥ (g₂ *ᵥ φ₀) := by
  have hε₀_star : star (ε₀ : ℂ) = (ε₀ : ℂ) := by simp
  have hinner0 : star φ₀ ⬝ᵥ (g₀ *ᵥ φ₂) = (ε₀ : ℂ) * (star φ₀ ⬝ᵥ φ₂) := by
    calc star φ₀ ⬝ᵥ (g₀ *ᵥ φ₂)
        = ∑ a, star (φ₀ a) * ∑ b, g₀ a b * φ₂ b := rfl
      _ = ∑ b, (∑ a, star (φ₀ a) * g₀ a b) * φ₂ b := by
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = ∑ b, star (∑ a, g₀ b a * φ₀ a) * φ₂ b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          congr 1
          simp only [star_sum, star_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hab := congrArg (fun M : Matrix α α ℂ ↦ M a b) hg₀.eq
          rw [← hab, Matrix.conjTranspose_apply, mul_comm]
      _ = ∑ b, star ((g₀ *ᵥ φ₀) b) * φ₂ b := rfl
      _ = (ε₀ : ℂ) * (star φ₀ ⬝ᵥ φ₂) := by
          calc ∑ b, star ((g₀ *ᵥ φ₀) b) * φ₂ b
              = ∑ b, star ((ε₀ : ℂ) * φ₀ b) * φ₂ b := by
                  simp only [h0, Pi.smul_apply, smul_eq_mul]
            _ = ∑ b, (ε₀ : ℂ) * (star (φ₀ b) * φ₂ b) := Finset.sum_congr rfl fun b _ ↦ by
                rw [star_mul, hε₀_star]; ring
            _ = (ε₀ : ℂ) * (star φ₀ ⬝ᵥ φ₂) := (Finset.mul_sum _ _ _).symm
  have hdot := congrArg (star φ₀ ⬝ᵥ ·) h2
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  rw [hinner0, hn2, hn1, hn0] at hdot
  simp only [mul_zero, zero_add, add_zero, mul_one] at hdot
  exact hdot.symm

/-- Repaired second-order eigenvalue perturbation formula:
in the degenerate kernel $\epsilon_0 = 0$ ($\varphi_0^{\mathrm{none}} = 0$), the cross term $\langle
\varphi_0 \mid g_1 \mid \varphi_1 \rangle = -\left|\sum_\beta c_\beta \varphi_0^\beta\right|^2$
cancels the coherent rank-one contribution $+\left|\sum_\beta c_\beta \varphi_0^\beta\right|^2$ in
$\langle \varphi_0 \mid g_2 \mid \varphi_0 \rangle$, yielding $\epsilon_2 =
\langle \varphi_{0,\mathrm{some}} \mid D \mid \varphi_{0,\mathrm{some}} \rangle \ge 0$ without
assuming the printed orthogonality . -/
theorem perturbed_eigenvalue_secondOrder_repaired {H H_E ι₀ ιE : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    [Fintype ι₀] [Fintype ιE] [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (i₀ : ιE)
    {φ₀ φ₁ φ₂ : Option ι₀ → ℂ} (hφ₀ : φ₀ ≠ 0) (hnone : φ₀ none = 0) {ε₁ ε₂ : ℂ}
    (h1 : gksZeroOrder F *ᵥ φ₁ +
      gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) *ᵥ φ₀ =
        ε₁ • φ₀)
    (h2 : gksZeroOrder F *ᵥ φ₂ +
      gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) *ᵥ φ₁ +
      gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀) *ᵥ φ₀ =
        ε₁ • φ₁ + ε₂ • φ₀)
    (hn0 : star φ₀ ⬝ᵥ φ₀ = 1) (hn1 : star φ₀ ⬝ᵥ φ₁ = 0) (hn2 : star φ₀ ⬝ᵥ φ₂ = 0) :
    let g₁ := gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀)
    let g₂ := gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)
    let c : ι₀ → ℂ := fun β ↦ (h β : ℂ) + v β (i₀, i₀)
    let S : ℂ := ∑ β : ι₀, c β * φ₀ (some β)
    let φ₀s : ι₀ → ℂ := fun α ↦ φ₀ (some α)
    ε₁ = 0 ∧
      star φ₀ ⬝ᵥ (g₁ *ᵥ φ₁) = -((‖S‖ ^ 2 : ℝ) : ℂ) ∧
      star φ₀ ⬝ᵥ (g₂ *ᵥ φ₀) =
        ((‖S‖ ^ 2 : ℝ) : ℂ) + star φ₀s ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ φ₀s) ∧
      ε₂ = star φ₀s ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ φ₀s) ∧
      0 ≤ ε₂.re ∧ ε₂.im = 0 := by
  intro g₁ g₂ c S φ₀s
  have h0 : gksZeroOrder F *ᵥ φ₀ = (0 : ℂ) • φ₀ := by
    rw [zero_smul]
    exact gksZeroOrder_mulVec_of_none_eq_zero hF hnone
  have h1' : gksZeroOrder F *ᵥ φ₁ + g₁ *ᵥ φ₀ = (0 : ℂ) • φ₁ + ε₁ • φ₀ := by
    simpa [zero_smul, zero_add] using h1
  have h2' : gksZeroOrder F *ᵥ φ₂ + g₁ *ᵥ φ₁ + g₂ *ᵥ φ₀ =
      ((0 : ℝ) : ℂ) • φ₂ + ε₁ • φ₁ + ε₂ • φ₀ := by
    simpa [zero_smul, zero_add] using h2
  obtain ⟨_, hε₁, hφ₁_fun⟩ :=
    rayleighSchrodinger_firstOrder hF hFsa eE h hE v i₀ hφ₀ h0 h1' hn0 hn1
  have hφ₁_none := hφ₁_fun rfl hnone
  have hε₂_eq :=
    rayleighSchrodinger_secondOrder_eq (isHermitian_gksZeroOrder hF) g₁ g₂ h0 h2' hn0 hn1 hn2
  have hc_star (α : ι₀) : star (c α) = c α := by
    dsimp [c]
    rw [map_add, Complex.conj_ofReal]
    congr 1
    rw [Complex.conj_eq_iff_im]
    exact im_interaction_diag_eq_zero hv α i₀
  have hnormS : star S * S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hg₁_dot : star φ₀ ⬝ᵥ (g₁ *ᵥ φ₁) = -((‖S‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Fintype.sum_option]
    simp only [Pi.star_apply, hnone, star_zero, zero_mul, zero_add]
    have hterm (α : ι₀) :
        star (φ₀ (some α)) * (g₁ *ᵥ φ₁) (some α) =
          -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) *
            star (c α * φ₀ (some α)) * φ₁ none) := by
      have hg1_some : (g₁ *ᵥ φ₁) (some α) =
          -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α) * φ₁ none := by
        simp only [g₁, Matrix.mulVec, dotProduct, gksFirstOrder_totalHamiltonian_apply hF hFsa,
          Fintype.sum_option, zero_mul, Finset.sum_const_zero, add_zero]
        rfl
      rw [hg1_some, star_mul, hc_star α]
      ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← star_sum]
    have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
    have hsN : (Real.sqrt (Module.finrank ℂ H) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    rw [hφ₁_none]
    change -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * star S *
        (-(Complex.I / (Real.sqrt (Module.finrank ℂ H) : ℂ)) * S)) = -((‖S‖ ^ 2 : ℝ) : ℂ)
    have hI_cancel : Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) *
        (-(Complex.I / (Real.sqrt (Module.finrank ℂ H) : ℂ))) = 1 := by
      calc Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) *
            (-(Complex.I / (Real.sqrt (Module.finrank ℂ H) : ℂ)))
          = -(Complex.I * Complex.I) *
              ((Real.sqrt (Module.finrank ℂ H) : ℂ) /
                (Real.sqrt (Module.finrank ℂ H) : ℂ)) := by ring
        _ = 1 * 1 := by rw [Complex.I_mul_I, div_self hsN]; ring
        _ = 1 := one_mul 1
    calc -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * star S *
          (-(Complex.I / (Real.sqrt (Module.finrank ℂ H) : ℂ)) * S))
        = -((Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) *
            (-(Complex.I / (Real.sqrt (Module.finrank ℂ H) : ℂ)))) * (star S * S)) := by ring
      _ = -(star S * S) := by rw [hI_cancel, one_mul]
      _ = -((‖S‖ ^ 2 : ℝ) : ℂ) := by rw [hnormS]
  have hg₂_dot : star φ₀ ⬝ᵥ (g₂ *ᵥ φ₀) =
      ((‖S‖ ^ 2 : ℝ) : ℂ) + star φ₀s ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ φ₀s) := by
    rw [dotProduct, Fintype.sum_option]
    simp only [Pi.star_apply, hnone, star_zero, zero_mul, zero_add]
    have hrow (α : ι₀) : (g₂ *ᵥ φ₀) (some α) =
        c α * S + (dissipativeGramMatrix v i₀ *ᵥ φ₀s) α := by
      dsimp only [g₂]
      rw [Matrix.mulVec, dotProduct, Fintype.sum_option, hnone, mul_zero, zero_add]
      calc ∑ β : ι₀, gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)
            (some α) (some β) * φ₀ (some β)
          = ∑ β : ι₀, (c α * c β + dissipativeGramMatrix v i₀ α β) * φ₀ (some β) := by
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [gksSecondOrder_totalHamiltonian_some hF hFsa eE h hE hv K'₀ i₀]
        _ = ∑ β : ι₀, (c α * (c β * φ₀ (some β)) + dissipativeGramMatrix v i₀ α β * φ₀s β) := by
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              dsimp [φ₀s]; ring
        _ = c α * S + (dissipativeGramMatrix v i₀ *ᵥ φ₀s) α := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    simp_rw [hrow, mul_add, Finset.sum_add_distrib]
    congr 1
    · calc ∑ α : ι₀, star (φ₀ (some α)) * (c α * S)
          = (∑ α : ι₀, star (c α * φ₀ (some α))) * S := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [star_mul, hc_star α]; ring
        _ = star S * S := by rw [star_sum]
        _ = ((‖S‖ ^ 2 : ℝ) : ℂ) := hnormS
  have hε₂_fin : ε₂ = star φ₀s ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ φ₀s) := by
    rw [hε₂_eq, hg₁_dot, hg₂_dot]
    ring
  have hD_psd : (dissipativeGramMatrix v i₀).PosSemidef := posSemidef_dissipativeGramMatrix v i₀
  have hD_nn := hD_psd.re_dotProduct_nonneg φ₀s
  have hD_im : (star φ₀s ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ φ₀s)).im = 0 := by
    have hconj : star (star φ₀s ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ φ₀s)) =
        star φ₀s ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ φ₀s) := by
      have hH := isHermitian_dissipativeGramMatrix v i₀
      calc star (star φ₀s ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ φ₀s))
          = ∑ α, (∑ β, star (φ₀s β) * star (dissipativeGramMatrix v i₀ α β)) * φ₀s α := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star]
        _ = ∑ β, star (φ₀s β) * ∑ α, dissipativeGramMatrix v i₀ β α * φ₀s α := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
              have hba := congrArg (fun M : Matrix ι₀ ι₀ ℂ ↦ M β α) hH.eq
              simp only [Matrix.conjTranspose_apply] at hba
              rw [hba, mul_assoc]
        _ = star φ₀s ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ φ₀s) := rfl
    rw [← Complex.conj_eq_iff_im, ← Complex.star_def, hconj]
  refine ⟨hε₁, hg₁_dot, hg₂_dot, hε₂_fin, ?_, ?_⟩
  · simpa only [hε₂_fin, RCLike.re_to_complex] using hD_nn
  · rw [hε₂_fin]; exact hD_im

end PerturbationTheory

end Papers.arxiv_2408_03086
