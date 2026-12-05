module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14307.StarWalks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Zero-Field Phase Transition and Critical Inverse-Temperature Bounds

Spectral phase-transition analysis of the belief-propagation recursion on multiregular trees
(`arXiv:2403.14307v1`, `Draft2.tex` Remark 2.10 and Section 3.4): the zero-field subcritical
($\rho(\boldsymbol{M}) < 1$) and supercritical ($\rho(\boldsymbol{M}) > 1$) regimes via
Perron–Frobenius theory on the irreducible non-backtracking matrix $\boldsymbol{M}$, and
homogeneous-coupling critical inverse-temperature formulas and degree bounds.

## Main declarations
- Zero external fields phase transition: `isBPFixedPoint_zero_zero`,
  `bp_zero_fields_subcritical`, `bp_zero_fields_supercritical`.
- Homogeneous couplings and critical temperature bounds:
  `nonBacktrackingSpectralRadius_const_coupling`, `unweightedNonBacktrackingMatrix_mulVec_one`,
  `unweightedSpectralRadius_bounds`, `criticalBeta_eq_artanh`, `criticalBeta_one_class`.

## Source correspondence (`Draft2.tex`, `arXiv:2403.14307v1`)
- `\label{prop: zero fields rho(M)>1}` (L1016–1062): `isBPFixedPoint_zero_zero`,
  `bp_zero_fields_subcritical`, `bp_zero_fields_supercritical`.
- `\label{main: remark phase transition}` (L350–372):
  `nonBacktrackingSpectralRadius_const_coupling`, `unweightedNonBacktrackingMatrix_mulVec_one`,
  `unweightedSpectralRadius_bounds`, `criticalBeta_eq_artanh`, `criticalBeta_one_class`.

## Formalization Notes
In `Draft2.tex:1023` (`\label{prop: zero fields rho(M)>1}`(ii), `arXiv:2403.14307v1`), the
supercritical zero-field uniqueness statement claims that $\bar{\boldsymbol{z}}, \boldsymbol{0},
-\bar{\boldsymbol{z}}$ are the only fixed points overall, without restricting to sign-definite
fixed points; `bp_zero_fields_supercritical` formalizes the sharp repaired statement classifying
all sign-definite fixed points (and establishing uniqueness of the positive and nonnegative
nonzero fixed points).
-/

public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix Set
open scoped ENNReal Topology

/-! ### 1. Zero External Fields Phase Transition -/

section ZeroFieldPhaseTransition

variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}

/-- The zero message vector $\boldsymbol{0}$ is always a fixed point of `bpStep k β 0`. -/
theorem isBPFixedPoint_zero_zero (β : Matrix (Fin n) (Fin n) ℝ) :
    IsBPFixedPoint k β 0 0 := by
  rw [isBPFixedPoint_iff]
  intro e; rw [bpStep_def]
  simp [cavityF_zero_right]

/-- Subcritical zero-field regime ($\rho(\boldsymbol{M}) < 1$): $\boldsymbol{0}$ is the unique
fixed point of `bpStep k β 0`, and every extended-real boundary field converges to $\boldsymbol{0}$.
-/
theorem bp_zero_fields_subcritical {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b)
    (hρ : nonBacktrackingSpectralRadius k β < 1) :
    IsBPFixedPoint k β 0 0 ∧
    (∃! z : EdgeIdx k → ℝ, IsBPFixedPoint k β 0 z) ∧
    (∀ hStar : EdgeIdx k → EReal,
      Filter.Tendsto (fun s ↦ bpIterReal k β 0 hStar s) Filter.atTop (nhds 0)) := by
  have ⟨_, huniq, hconv⟩ := bp_unique_of_spectralRadius_lt_one k 0 hβ hρ
  have hfp0 : IsBPFixedPoint k β 0 0 := isBPFixedPoint_zero_zero β
  have hbot0 : bpLimit k β 0 (fun _ ↦ ⊥) = 0 :=
    huniq.unique (isBPFixedPoint_bpLimit_bot k 0 hβ) hfp0
  refine ⟨hfp0, huniq, fun hStar ↦ ?_⟩
  simpa only [hbot0] using hconv hStar

private lemma hasDerivAt_cavityF_zero (b : ℝ) : HasDerivAt (cavityF b) (Real.tanh b) 0 := by
  refine (hasDerivAt_cavityF b 0).congr_deriv ?_
  have h2 : Real.cosh (2 * b) + Real.cosh (2 * 0) = 2 * Real.cosh b ^ 2 := by
    rw [mul_zero, Real.cosh_zero, Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq b]
  rw [h2, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  field_simp [hc]

private lemma hasDerivAt_bpStep_zero_ray (β : Matrix (Fin n) (Fin n) ℝ) (v : EdgeIdx k → ℝ)
    (e : EdgeIdx k) :
    HasDerivAt (fun t : ℝ ↦ bpStep k β 0 (t • v) e) ((nonBacktrackingMatrix k β *ᵥ v) e) 0 := by
  have hfun : (fun t : ℝ ↦ bpStep k β 0 (t • v) e) =
      fun t ↦ ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          cavityF (β e.1.1 c) (t * v ⟨(c, e.1.1), hc⟩) else 0 :=
    funext fun t ↦ by rw [bpStep_def, Pi.zero_apply, zero_add]; rfl
  rw [hfun, nonBacktrackingMatrix_mulVec]
  refine HasDerivAt.fun_sum fun c _ ↦ ?_
  by_cases hc : k c e.1.1 ≠ 0
  · simp_rw [dite_eq_left hc]
    have hlin : HasDerivAt (fun t : ℝ ↦ t * v ⟨(c, e.1.1), hc⟩) (v ⟨(c, e.1.1), hc⟩) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v ⟨(c, e.1.1), hc⟩)
    have hcomp : HasDerivAt (fun t : ℝ ↦ cavityF (β e.1.1 c) (t * v ⟨(c, e.1.1), hc⟩))
        (Real.tanh (β e.1.1 c) * v ⟨(c, e.1.1), hc⟩) 0 := by
      have hc0 : HasDerivAt (cavityF (β e.1.1 c)) (Real.tanh (β e.1.1 c))
          (0 * v ⟨(c, e.1.1), hc⟩) := by
        rw [zero_mul]; exact hasDerivAt_cavityF_zero (β e.1.1 c)
      change HasDerivAt (cavityF (β e.1.1 c) ∘ fun t : ℝ ↦ t * v ⟨(c, e.1.1), hc⟩) _ 0
      exact hc0.comp (0 : ℝ) hlin
    exact (hcomp.const_mul _).congr_deriv (by ring)
  · simp_rw [dite_eq_right hc]; exact hasDerivAt_const 0 (0 : ℝ)

private lemma eventually_strict_subsolution_smul {β : Matrix (Fin n) (Fin n) ℝ}
    {v : EdgeIdx k → ℝ} {r : ℝ} (hv : ∀ e, 0 < v e) (hr : 1 < r)
    (hMv : nonBacktrackingMatrix k β *ᵥ v = r • v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e : EdgeIdx k, t * v e < bpStep k β 0 (t • v) e := by
  refine Filter.eventually_all.mpr fun e ↦ ?_
  have hd : HasDerivAt (fun t : ℝ ↦ bpStep k β 0 (t • v) e - t * v e) ((r - 1) * v e) 0 := by
    have h1 := hasDerivAt_bpStep_zero_ray β v e
    have h2 : HasDerivAt (fun t : ℝ ↦ t * v e) (v e) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v e)
    refine (h1.sub h2).congr_deriv ?_
    rw [hMv, Pi.smul_apply, smul_eq_mul]; ring
  have hval0 : bpStep k β 0 ((0 : ℝ) • v) e - 0 * v e = 0 := by
    rw [zero_smul, zero_mul, sub_zero, (isBPFixedPoint_iff k β 0).mp (isBPFixedPoint_zero_zero β) e]
    rfl
  have htend := hd.tendsto_slope_zero_right
  have hpos_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t⁻¹ * (bpStep k β 0 (t • v) e - t * v e) := by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 ((r - 1) * v e) :=
      Ioi_mem_nhds (mul_pos (sub_pos.mpr hr) (hv e))
    filter_upwards [htend.eventually hmem] with t ht
    simpa only [zero_add, hval0, sub_zero, smul_eq_mul] using ht
  filter_upwards [self_mem_nhdsWithin, hpos_slope] with t ht hgt
  have hsub : 0 < bpStep k β 0 (t • v) e - t * v e :=
    pos_of_mul_pos_right hgt (inv_pos.mpr ht).le
  linarith

private lemma eventually_coe_smul_le_ereal {v : EdgeIdx k → ℝ} (hv : ∀ e, 0 < v e)
    {hStar : EdgeIdx k → EReal} (hhStar : ∀ e, 0 < hStar e) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e : EdgeIdx k, ((t * v e : ℝ) : EReal) ≤ hStar e := by
  refine Filter.eventually_all.mpr fun e ↦ ?_
  have hpe := hhStar e
  cases hval : hStar e using EReal.rec with
  | bot => rw [hval] at hpe; exact absurd hpe (not_lt_of_ge bot_le)
  | top => exact Filter.Eventually.of_forall fun _ ↦ le_top
  | coe y =>
    rw [hval, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hpe
    filter_upwards [Ioo_mem_nhdsGT (div_pos hpe (hv e))] with t ht
    exact EReal.coe_le_coe_iff.mpr (((lt_div_iff₀ (hv e)).mp ht.2).le)

/-- Supercritical zero-field phase transition ($\rho(\boldsymbol{M}) > 1$): under feasible
parameters with $k_a \ge 2$, ferromagnetic couplings, and non-simply-cyclic class graph,
$\bar{\boldsymbol{z}}^+ := \bar{\boldsymbol{z}}(+\boldsymbol{\infty})$ is the unique positive
(and unique nonnegative nonzero) fixed point of `bpStep k β 0`, every strictly positive (resp.
strictly negative) boundary field converges to $\bar{\boldsymbol{z}}^+$ (resp.
$-\bar{\boldsymbol{z}}^+$), the sign-definite fixed points are precisely
$\{\bar{\boldsymbol{z}}^+, \boldsymbol{0}, -\bar{\boldsymbol{z}}^+\}$, and every class has
strictly positive root magnetization at $\bar{\boldsymbol{z}}^+$. -/
theorem bp_zero_fields_supercritical {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (hnc : ¬ IsSimplyCyclic k)
    (hρ : 1 < nonBacktrackingSpectralRadius k β) :
    IsBPFixedPoint k β 0 (bpLimit k β 0 (fun _ ↦ ⊤)) ∧
    (∀ e : EdgeIdx k, 0 < bpLimit k β 0 (fun _ ↦ ⊤) e) ∧
    IsBPFixedPoint k β 0 0 ∧
    IsBPFixedPoint k β 0 (-bpLimit k β 0 (fun _ ↦ ⊤)) ∧
    (∀ e : EdgeIdx k, (-bpLimit k β 0 (fun _ ↦ ⊤)) e < 0) ∧
    (∀ hStar : EdgeIdx k → EReal, (∀ e, 0 < hStar e) →
      Filter.Tendsto (fun s ↦ bpIterReal k β 0 hStar s) Filter.atTop
        (nhds (bpLimit k β 0 (fun _ ↦ ⊤)))) ∧
    (∀ hStar : EdgeIdx k → EReal, (∀ e, hStar e < 0) →
      Filter.Tendsto (fun s ↦ bpIterReal k β 0 hStar s) Filter.atTop
        (nhds (-bpLimit k β 0 (fun _ ↦ ⊤)))) ∧
    (∃! z : EdgeIdx k → ℝ, (∀ e, 0 < z e) ∧ IsBPFixedPoint k β 0 z) ∧
    (∀ z : EdgeIdx k → ℝ, (∀ e, 0 ≤ z e) → z ≠ 0 → IsBPFixedPoint k β 0 z →
      z = bpLimit k β 0 (fun _ ↦ ⊤)) ∧
    (∀ z : EdgeIdx k → ℝ, IsBPFixedPoint k β 0 z → ((∀ e, 0 ≤ z e) ∨ (∀ e, z e ≤ 0)) →
      z = bpLimit k β 0 (fun _ ↦ ⊤) ∨ z = 0 ∨ z = -bpLimit k β 0 (fun _ ↦ ⊤)) ∧
    (∀ a : Fin n, 0 < rootMagnetization k β 0 (bpLimit k β 0 (fun _ ↦ ⊤)) a) := by
  let zPos : EdgeIdx k → ℝ := bpLimit k β 0 (fun _ ↦ ⊤)
  have _ : Nonempty (EdgeIdx k) := hf.nonempty_edgeIdx
  have hM_irr := nonBacktrackingMatrix_isIrreducible hf hβ hdeg hnc
  obtain ⟨r, hr_pos, v, hv_pos, hMv⟩ := hM_irr.exists_mulVec_eq_smul
  have hr_eq : nonBacktrackingSpectralRadius k β = r := by
    rw [nonBacktrackingSpectralRadius_def,
      Matrix.spectralRadius_eq_of_mulVec_eq_smul (nonBacktrackingMatrix_nonneg k hβ.nonneg)
        hv_pos hMv, ENNReal.toReal_ofReal hr_pos.le]
  have hr_gt : 1 < r := hr_eq ▸ hρ
  have hev_sub := eventually_strict_subsolution_smul hv_pos hr_gt hMv
  have hgt0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  -- Convergence from every strictly positive boundary field `hStar` to `zPos`.
  have hconv_pos : ∀ hStar : EdgeIdx k → EReal, (∀ e, 0 < hStar e) →
      Filter.Tendsto (fun s ↦ bpIterReal k β 0 hStar s) Filter.atTop (nhds zPos) := by
    intro hStar hhStar
    have hev := hgt0.and (hev_sub.and (eventually_coe_smul_le_ereal hv_pos hhStar))
    obtain ⟨ε, hε_pos, hε_sub, hε_le⟩ := hev.exists
    have hstep1 : ∀ e, bpIterReal k β 0 (fun e' ↦ ((ε • v) e' : EReal)) 1 e =
        bpStep k β 0 (ε • v) e := fun e ↦ by
      rw [bpIterReal_coe_succ]
      congr 1; ext e'; rw [bpIterReal_coe_zero, Pi.zero_apply, zero_add]
    have hstrict : ∀ e : EdgeIdx k,
        (0 : Fin n → ℝ) e.1.1 + (ε • v) e <
          bpIterReal k β 0 (fun e' ↦ ((ε • v) e' : EReal)) 1 e := fun e ↦ by
      rw [Pi.zero_apply, zero_add, hstep1 e]; exact hε_sub e
    have hεv_nn : ∀ e : EdgeIdx k, 0 ≤ (0 : Fin n → ℝ) e.1.1 + (ε • v) e := fun e ↦ by
      simp only [Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul]
      exact (mul_pos hε_pos (hv_pos e)).le
    have ⟨_, hconv_ε⟩ := bp_unique_of_strict_subsolution k 0 hβ.nonneg hεv_nn
      (fun e ↦ (hstrict e).le) (fun e _ ↦ hstrict e)
    have hlim_eq : bpLimit k β 0 (fun e' ↦ ((ε • v) e' : EReal)) = zPos :=
      tendsto_nhds_unique (hconv_ε (fun _ ↦ ⊤) (fun _ ↦ le_top))
        (tendsto_bpIterReal_top k 0 hβ.nonneg)
    rw [← hlim_eq]
    exact hconv_ε hStar hε_le
  -- Positivity of `zPos`.
  have hzPos_pos : ∀ e : EdgeIdx k, 0 < zPos e := by
    obtain ⟨ε, hε_pos, hε_sub⟩ := (hgt0.and hev_sub).exists
    have hsubE : ∀ e : EdgeIdx k,
        ((0 : Fin n → ℝ) e.1.1 : EReal) + ((ε • v) e : EReal) ≤
          bpIter k β 0 (fun e' ↦ ((ε • v) e' : EReal)) 1 e := fun e ↦ by
      refine (subsolution_coe_iff k β 0 (ε • v) e).1.mpr ?_
      rw [bpIterReal_coe_succ, Pi.zero_apply, zero_add]
      have h0 : bpIterReal k β 0 (fun e' ↦ ((ε • v) e' : EReal)) 0 = ε • v := by
        ext e'; rw [bpIterReal_coe_zero, Pi.zero_apply, zero_add]
      rw [h0]; exact (hε_sub e).le
    have hlim_eq : bpLimit k β 0 (fun e' ↦ ((ε • v) e' : EReal)) = zPos :=
      tendsto_nhds_unique (tendsto_bpIterReal_of_subsolution k 0 hβ.nonneg hsubE)
        (hconv_pos (fun e' ↦ ((ε • v) e' : EReal))
          fun e' ↦ EReal.coe_pos.mpr (mul_pos hε_pos (hv_pos e')))
    intro e
    have hle := le_bpLimit_of_subsolution k 0 hβ.nonneg hsubE e
    rw [hlim_eq, Pi.zero_apply, EReal.coe_zero, zero_add, EReal.coe_le_coe_iff] at hle
    exact (mul_pos hε_pos (hv_pos e)).trans_le hle
  -- Fixed-point and oddness properties.
  have hzPos_fp : IsBPFixedPoint k β 0 zPos := isBPFixedPoint_bpLimit_top k 0 hβ.nonneg
  have hfp0 : IsBPFixedPoint k β 0 0 := isBPFixedPoint_zero_zero β
  have hzNeg_fp : IsBPFixedPoint k β 0 (-zPos) := by
    rw [isBPFixedPoint_def] at hzPos_fp ⊢
    simpa only [neg_zero, hzPos_fp] using bpStep_neg k β 0 zPos
  have hconv_neg : ∀ hStar : EdgeIdx k → EReal, (∀ e, hStar e < 0) →
      Filter.Tendsto (fun s ↦ bpIterReal k β 0 hStar s) Filter.atTop (nhds (-zPos)) := by
    intro hStar hhStar
    have ht := (hconv_pos (-hStar) fun e ↦ by
      rw [Pi.neg_apply, ← neg_zero]
      exact EReal.neg_lt_neg_iff.mpr (hhStar e)).neg
    refine ht.congr fun s ↦ ?_
    have hneg := bpIterReal_neg k β 0 hStar s
    rw [neg_zero] at hneg
    rw [hneg, neg_neg]
  -- Every nonnegative nonzero fixed point is strictly positive and equals `zPos`.
  have huniq_nn : ∀ z : EdgeIdx k → ℝ, (∀ e, 0 ≤ z e) → z ≠ 0 → IsBPFixedPoint k β 0 z →
      z = zPos := by
    intro z hz_nn hz_ne hz_fp
    obtain ⟨e₀, he₀_ne⟩ := Function.ne_iff.mp hz_ne
    have he₀_pos : 0 < z e₀ := lt_of_le_of_ne (hz_nn e₀) (Ne.symm he₀_ne)
    have htrans := starWalk_transGen_all hf hdeg hnc
    have hz_pos : ∀ e : EdgeIdx k, 0 < z e := fun e ↦ by
      have hwalk : Relation.ReflTransGen (IsStarStep k) e e₀ := (htrans e e₀).to_reflTransGen
      induction hwalk using Relation.ReflTransGen.head_induction_on with
      | refl => exact he₀_pos
      | @head e₁ e₂ hstep _ ih =>
        rw [← (isBPFixedPoint_iff k β 0).mp hz_fp e₁]
        simpa only [Pi.zero_apply] using
          bpStep_gt_field_of_starStep (h := 0) hf.k_ne_zero_iff hβ hz_nn hstep ih
    have ht_const : Filter.Tendsto (fun s ↦ bpIterReal k β 0 (fun e ↦ (z e : EReal)) s)
        Filter.atTop (nhds z) := by
      have hconst : ∀ s, bpIterReal k β 0 (fun e ↦ (z e : EReal)) s = z := fun s ↦ by
        simpa only [Pi.zero_apply, sub_zero] using bpIterReal_fixedPoint k β 0 hz_fp s
      simpa only [hconst] using (tendsto_const_nhds (x := z))
    exact tendsto_nhds_unique ht_const
      (hconv_pos (fun e ↦ (z e : EReal)) fun e ↦ EReal.coe_pos.mpr (hz_pos e))
  -- Exact classification of sign-definite fixed points.
  have h3fp : ∀ z : EdgeIdx k → ℝ, IsBPFixedPoint k β 0 z → ((∀ e, 0 ≤ z e) ∨ (∀ e, z e ≤ 0)) →
      z = zPos ∨ z = 0 ∨ z = -zPos := by
    intro z hz_fp hsign
    rcases hsign with hnn | hnp
    · by_cases h0 : z = 0
      · exact Or.inr (Or.inl h0)
      · exact Or.inl (huniq_nn z hnn h0 hz_fp)
    · by_cases h0 : z = 0
      · exact Or.inr (Or.inl h0)
      · have hneg_fp : IsBPFixedPoint k β 0 (-z) := by
          rw [isBPFixedPoint_def] at hz_fp ⊢
          simpa only [neg_zero, hz_fp] using bpStep_neg k β 0 z
        have heq := huniq_nn (-z) (fun e ↦ neg_nonneg.mpr (hnp e)) (neg_ne_zero.mpr h0) hneg_fp
        exact Or.inr (Or.inr (neg_eq_iff_eq_neg.mp heq))
  -- Strict positivity of root magnetization at `zPos`.
  have hmag_pos : ∀ a : Fin n, 0 < rootMagnetization k β 0 zPos a := fun a ↦ by
    rw [rootMagnetization_def]
    have hcav_pos : 0 < rootCavity k β 0 zPos a := by
      rw [rootCavity_def, Pi.zero_apply, zero_add]
      obtain ⟨c, hkac⟩ := hf.exists_neighbor a
      have hkca : k c a ≠ 0 := (hf.k_ne_zero_iff a c).mp hkac
      let term : Fin n → ℝ := fun c' ↦ if hc : k c' a ≠ 0 then
        (k a c' : ℝ) * cavityF (β a c') (zPos ⟨(c', a), hc⟩) else 0
      have hterm_pos : 0 < term c := by
        dsimp only [term]; rw [dite_eq_left hkca]
        exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkac))
          (cavityF_pos (hβ.pos_of_ne_zero hkac) (hzPos_pos _))
      refine lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := term) (fun c' _ ↦ ?_)
        (Finset.mem_univ c))
      dsimp only [term]
      by_cases hc' : k c' a ≠ 0
      · rw [dite_eq_left hc']
        exact mul_nonneg (Nat.cast_nonneg _) (cavityF_nonneg (hβ.nonneg _ _) (hzPos_pos _).le)
      · rw [dite_eq_right hc']
    simpa using Real.tanh_strictMono hcav_pos
  exact ⟨hzPos_fp, hzPos_pos, hfp0, hzNeg_fp, fun e ↦ neg_lt_zero.mpr (hzPos_pos e),
    hconv_pos, hconv_neg,
    ⟨zPos, ⟨hzPos_pos, hzPos_fp⟩, fun z ⟨hzp, hzfp⟩ ↦
      huniq_nn z (fun e ↦ (hzp e).le) (fun h0 ↦ by
        obtain ⟨e₀⟩ := hf.nonempty_edgeIdx; exact (hzp e₀).ne' (congrFun h0 e₀)) hzfp⟩,
    huniq_nn, h3fp, hmag_pos⟩

end ZeroFieldPhaseTransition

/-! ### 2. Homogeneous Couplings and Critical Inverse-Temperature Bounds -/

section HomogeneousCouplingBounds

variable {n : ℕ}

private lemma spectralRadius_smul_of_nonneg {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 ≤ c) :
    (spectralRadius ℂ ((c • A).map (Complex.ofReal : ℝ → ℂ))).toReal =
      c * (spectralRadius ℂ (A.map (Complex.ofReal : ℝ → ℂ))).toReal := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [spectrum.SpectralRadius.of_subsingleton, spectrum.SpectralRadius.of_subsingleton]
    simp
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simp only [zero_smul, zero_mul]
      rw [show (0 : Matrix ι ι ℝ).map (Complex.ofReal : ℝ → ℂ) = 0 from by ext i j; simp,
        spectrum.spectralRadius_zero, ENNReal.toReal_zero]
    · obtain ⟨r, hr_nn, hρA, v, _, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
      have hBv : (c • A) *ᵥ v = (c * r) • v := by
        rw [Matrix.smul_mulVec, hAv, smul_smul]
      have hmap : (c • A).map (Complex.ofReal : ℝ → ℂ) =
          (c : ℂ) • A.map (Complex.ofReal : ℝ → ℂ) := by
        ext i j; simp
      have hbound : ∀ (μ : ℂ) (z : ι → ℂ), z ≠ 0 →
          ((c • A).map (Complex.ofReal : ℝ → ℂ)) *ᵥ z = μ • z → ‖μ‖ ≤ c * r := by
        intro μ z hz hBz
        rw [hmap, Matrix.smul_mulVec] at hBz
        have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
        have hAz : A.map (Complex.ofReal : ℝ → ℂ) *ᵥ z = ((c : ℂ)⁻¹ * μ) • z := by
          have h := congrArg ((c : ℂ)⁻¹ • ·) hBz
          rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_smul] at h
          exact h
        have hmem : (c : ℂ)⁻¹ * μ ∈ spectrum ℂ (A.map (Complex.ofReal : ℝ → ℂ)) :=
          Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hAz⟩
        have hle_rad : (‖(c : ℂ)⁻¹ * μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r := by
          rw [← hρA, spectralRadius_eq_of_unital]
          exact le_iSup₂_of_le ((c : ℂ)⁻¹ * μ) hmem le_rfl
        have hnorm_le : ‖(c : ℂ)⁻¹ * μ‖ ≤ r := by
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle_rad
          exact (ENNReal.ofReal_le_ofReal_iff hr_nn).mp hle_rad
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hnorm_le
        exact (inv_mul_le_iff₀ hc_pos).mp hnorm_le
      have hρB : spectralRadius ℂ ((c • A).map (Complex.ofReal : ℝ → ℂ)) =
          ENNReal.ofReal (c * r) :=
        Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hv0 hBv hbound
      rw [hρB, hρA, ENNReal.toReal_ofReal (mul_nonneg hc_pos.le hr_nn), ENNReal.toReal_ofReal hr_nn]

/-- For homogeneous couplings $\beta_{ab} \equiv \beta_0 \ge 0$, the weighted spectral radius
factors as $\rho(\boldsymbol{M}) = \tanh(\beta_0)\,\rho(\bar{\boldsymbol{M}})$. -/
theorem nonBacktrackingSpectralRadius_const_coupling (k : Matrix (Fin n) (Fin n) ℕ) {β₀ : ℝ}
    (hβ₀ : 0 ≤ β₀) :
    nonBacktrackingSpectralRadius k (Matrix.of fun _ _ ↦ β₀) =
      Real.tanh β₀ * unweightedSpectralRadius k := by
  rw [nonBacktrackingSpectralRadius_def, unweightedSpectralRadius_def,
    nonBacktrackingMatrix_const_coupling]
  exact spectralRadius_smul_of_nonneg (unweightedNonBacktrackingMatrix k)
    (unweightedNonBacktrackingMatrix_nonneg k) (Real.tanh_nonneg hβ₀)

/-- Row-sum identity for the unweighted non-backtracking matrix under symmetric support:
$(\bar{\boldsymbol{M}} \mathbf{1})_{(a, b)} = k_a - 1$. -/
theorem unweightedNonBacktrackingMatrix_mulVec_one {k : Matrix (Fin n) (Fin n) ℕ}
    (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) (e : EdgeIdx k) :
    (unweightedNonBacktrackingMatrix k *ᵥ fun _ ↦ (1 : ℝ)) e =
      ((classDeg k e.1.1 - 1 : ℕ) : ℝ) := by
  have hmul : (unweightedNonBacktrackingMatrix k *ᵥ fun _ ↦ (1 : ℝ)) e =
      ∑ c : Fin n, if k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) else 0 := by
    simp only [Matrix.mulVec, dotProduct, unweightedNonBacktrackingMatrix_def, mul_one]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij_ne_zero (fun e₂ _ _ ↦ e₂.1.1) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun e₂ h₂ _ e₂' h₂' _ hfst ↦ Subtype.ext (Prod.ext hfst
        ((Finset.mem_filter.mp h₂).2.symm.trans (Finset.mem_filter.mp h₂').2)))
      (fun c _ hne ↦ ?_) (fun e₂ h₂ _ ↦ ?_)
    · have hc : k c e.1.1 ≠ 0 := by by_contra h0; exact hne (by simp [h0])
      exact ⟨⟨(c, e.1.1), hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        by simpa [hc] using hne, rfl⟩
    · have hd₂ : e.1.1 = e₂.1.2 := (Finset.mem_filter.mp h₂).2
      have hc : k e₂.1.1 e.1.1 ≠ 0 := hd₂.symm ▸ e₂.2
      simp [hc]
  rw [hmul]
  have hdrop : (∑ c : Fin n, if k c e.1.1 ≠ 0 then
      ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) else 0) =
      ((∑ c : Fin n, (k e.1.1 c - if e.1.2 = c then 1 else 0) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : k c e.1.1 ≠ 0
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      have h0 : k e.1.1 c = 0 := not_not.mp fun hne ↦ hc ((hsym _ _).mp hne)
      simp [h0]
  rw [hdrop]
  congr 1
  rw [classDeg_def,
    ← Finset.add_sum_erase _ (fun c ↦ k e.1.1 c - if e.1.2 = c then 1 else 0)
      (Finset.mem_univ e.1.2),
    ← Finset.add_sum_erase _ (fun c ↦ k e.1.1 c) (Finset.mem_univ e.1.2)]
  have herase : ∑ c ∈ Finset.univ.erase e.1.2, (k e.1.1 c - if e.1.2 = c then 1 else 0) =
      ∑ c ∈ Finset.univ.erase e.1.2, k e.1.1 c :=
    Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_erase.mp hc).1.symm]
  rw [herase, ite_eq_left rfl]
  have h1 : 1 ≤ k e.1.1 e.1.2 := Nat.pos_of_ne_zero e.2
  omega

/-- Spectral-radius degree bounds for feasible multiregular models:
$\min_a k_a - 1 \le \rho(\bar{\boldsymbol{M}}) \le \max_a k_a - 1$. -/
theorem unweightedSpectralRadius_bounds {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α) :
    ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin) (classDeg k) - 1 : ℕ) : ℝ) ≤
      unweightedSpectralRadius k ∧
    unweightedSpectralRadius k ≤
      ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
        (classDeg k) - 1 : ℕ) : ℝ) := by
  have _ : Nonempty (EdgeIdx k) := hf.nonempty_edgeIdx
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr hf.nonempty_fin
  let dMin : ℕ := Finset.univ.inf' hne (classDeg k)
  let dMax : ℕ := Finset.univ.sup' hne (classDeg k)
  have hrow := unweightedNonBacktrackingMatrix_mulVec_one hf.k_ne_zero_iff
  obtain ⟨r, hr_nn, hρM, w, hw_nn, hw0, hMw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (unweightedNonBacktrackingMatrix_nonneg k)
  have hr_eq : unweightedSpectralRadius k = r := by
    rw [unweightedSpectralRadius_def, hρM, ENNReal.toReal_ofReal hr_nn]
  rw [hr_eq]
  constructor
  · have hlow : ((dMin - 1 : ℕ) : ℝ) • (fun _ : EdgeIdx k ↦ (1 : ℝ)) ≤
        unweightedNonBacktrackingMatrix k *ᵥ fun _ ↦ (1 : ℝ) := fun e ↦ by
      rw [hrow e, Pi.smul_apply, smul_eq_mul, mul_one, Nat.cast_le]
      exact Nat.sub_le_sub_right (Finset.inf'_le (classDeg k) (Finset.mem_univ e.1.1)) 1
    have h1_ne : (fun _ : EdgeIdx k ↦ (1 : ℝ)) ≠ 0 := by
      obtain ⟨e₀⟩ := hf.nonempty_edgeIdx
      intro h0; simpa using congrFun h0 e₀
    have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec
      (unweightedNonBacktrackingMatrix_nonneg k) (fun _ ↦ zero_le_one) h1_ne hlow
    rw [hρM] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hr_nn).mp hle
  · have hhigh : unweightedNonBacktrackingMatrix k *ᵥ (fun _ : EdgeIdx k ↦ (1 : ℝ)) ≤
        ((dMax - 1 : ℕ) : ℝ) • fun _ ↦ (1 : ℝ) := fun e ↦ by
      rw [hrow e, Pi.smul_apply, smul_eq_mul, mul_one, Nat.cast_le]
      exact Nat.sub_le_sub_right (Finset.le_sup' (classDeg k) (Finset.mem_univ e.1.1)) 1
    exact Matrix.le_of_smul_le_mulVec (unweightedNonBacktrackingMatrix_nonneg k)
      (fun _ ↦ zero_lt_one) hhigh hw_nn hw0 hMw.ge

/-- Critical homogeneous inverse temperature
$\beta_c = \mathrm{artanh}(\rho(\bar{\boldsymbol{M}})^{-1})$ when
$\rho(\bar{\boldsymbol{M}}) > 1$, together with the lower bound from $\max_a k_a - 1$ and the
finite-real upper bound from $\min_a k_a - 1$ under the hypothesis `∀ a, 3 ≤ classDeg k a`
(where $(\min_a k_a - 1)^{-1} < 1$). -/
theorem criticalBeta_eq_artanh {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α) (hρ : 1 < unweightedSpectralRadius k) :
    0 < Real.artanh (unweightedSpectralRadius k)⁻¹ ∧
    nonBacktrackingSpectralRadius k
      (Matrix.of fun _ _ ↦ Real.artanh (unweightedSpectralRadius k)⁻¹) = 1 ∧
    Real.artanh (((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
        (classDeg k) - 1 : ℕ) : ℝ)⁻¹) ≤ Real.artanh (unweightedSpectralRadius k)⁻¹ ∧
    ((∀ a : Fin n, 3 ≤ classDeg k a) →
      Real.artanh (unweightedSpectralRadius k)⁻¹ ≤
        Real.artanh (((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
          (classDeg k) - 1 : ℕ) : ℝ)⁻¹)) := by
  have hρ_pos : 0 < unweightedSpectralRadius k := zero_lt_one.trans hρ
  have hinv_Ioo : (unweightedSpectralRadius k)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hρ_pos, inv_lt_one_of_one_lt₀ hρ⟩
  have hinv_mem : (unweightedSpectralRadius k)⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hinv_Ioo.1], hinv_Ioo.2⟩
  have hβc_pos : 0 < Real.artanh (unweightedSpectralRadius k)⁻¹ := Real.artanh_pos hinv_Ioo
  have ⟨hlow_rad, hhigh_rad⟩ := unweightedSpectralRadius_bounds hf
  refine ⟨hβc_pos, ?_, ?_, ?_⟩
  · rw [nonBacktrackingSpectralRadius_const_coupling k hβc_pos.le,
      Real.tanh_artanh hinv_mem, inv_mul_cancel₀ hρ_pos.ne']
  · have hmax_gt : (1 : ℝ) <
        ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
          (classDeg k) - 1 : ℕ) : ℝ) := hρ.trans_le hhigh_rad
    have hmax_mem :
        (((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
          (classDeg k) - 1 : ℕ) : ℝ)⁻¹) ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [inv_pos.mpr (zero_lt_one.trans hmax_gt)], inv_lt_one_of_one_lt₀ hmax_gt⟩
    exact (Real.artanh_le_artanh_iff hmax_mem hinv_mem).mpr
      (inv_anti₀ hρ_pos hhigh_rad)
  · intro hdeg3
    have hmin_ge : 3 ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
        (classDeg k) :=
      (Finset.le_inf'_iff _ _).mpr fun a _ ↦ hdeg3 a
    have hmin_gt : (1 : ℝ) <
        ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
          (classDeg k) - 1 : ℕ) : ℝ) := by
      have h2 : 2 ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
          (classDeg k) - 1 := by omega
      have h2r : (2 : ℝ) ≤
          ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
            (classDeg k) - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hmin_mem :
        (((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin)
          (classDeg k) - 1 : ℕ) : ℝ)⁻¹) ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [inv_pos.mpr (zero_lt_one.trans hmin_gt)], inv_lt_one_of_one_lt₀ hmin_gt⟩
    exact (Real.artanh_le_artanh_iff hinv_mem hmin_mem).mpr
      (inv_anti₀ (zero_lt_one.trans hmin_gt) hlow_rad)

/-- Single-class specialization ($n = 1$, $k_{00} = d \ge 3$): $\rho(\bar{\boldsymbol{M}}) = d - 1$
and $\beta_c = \mathrm{artanh}((d - 1)^{-1})$ solves $\rho(\boldsymbol{M}) = 1$. -/
theorem criticalBeta_one_class {k : Matrix (Fin 1) (Fin 1) ℕ} {d : ℕ} (hk : k 0 0 = d)
    (hd : 3 ≤ d) :
    unweightedSpectralRadius k = ((d - 1 : ℕ) : ℝ) ∧
    0 < Real.artanh (((d - 1 : ℕ) : ℝ)⁻¹) ∧
    nonBacktrackingSpectralRadius k
      (Matrix.of fun _ _ ↦ Real.artanh (((d - 1 : ℕ) : ℝ)⁻¹)) = 1 := by
  have hk_ne : k 0 0 ≠ 0 := by omega
  have _ : Nonempty (EdgeIdx k) := ⟨⟨(0, 0), hk_ne⟩⟩
  have hsym : ∀ a b : Fin 1, k a b ≠ 0 ↔ k b a ≠ 0 := fun a b ↦ by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  have hrow : unweightedNonBacktrackingMatrix k *ᵥ (fun _ : EdgeIdx k ↦ (1 : ℝ)) =
      ((d - 1 : ℕ) : ℝ) • (fun _ : EdgeIdx k ↦ (1 : ℝ)) := by
    ext e
    rw [unweightedNonBacktrackingMatrix_mulVec_one hsym e, classDeg_def,
      Fin.sum_univ_one, Subsingleton.elim e.1.1 0, hk, Pi.smul_apply, smul_eq_mul, mul_one]
  have hρ : unweightedSpectralRadius k = ((d - 1 : ℕ) : ℝ) := by
    rw [unweightedSpectralRadius_def,
      Matrix.spectralRadius_eq_of_mulVec_eq_smul (unweightedNonBacktrackingMatrix_nonneg k)
        (fun _ ↦ zero_lt_one) hrow, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
  have hd_gt : (1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d - 1 by omega)
    linarith
  have hd_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := zero_lt_one.trans hd_gt
  have hinv_Ioo : (((d - 1 : ℕ) : ℝ)⁻¹) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hd_pos, inv_lt_one_of_one_lt₀ hd_gt⟩
  have hβ_pos : 0 < Real.artanh (((d - 1 : ℕ) : ℝ)⁻¹) := Real.artanh_pos hinv_Ioo
  refine ⟨hρ, hβ_pos, ?_⟩
  rw [nonBacktrackingSpectralRadius_const_coupling k hβ_pos.le, hρ,
    Real.tanh_artanh ⟨by linarith [hinv_Ioo.1], hinv_Ioo.2⟩, inv_mul_cancel₀ hd_pos.ne']

end HomogeneousCouplingBounds

end Papers.arxiv_2403_14307
