module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v2), https://arxiv.org/abs/2403.01192v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.SeparabilityDefs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive and Multiplicative Separability Detection Stages (`arXiv:2403.01192v2`, Section III.A–B)

Formalization of the additive and multiplicative separability detection stages of Composite
Separability Grouping (CSG) and the seven-variable illustrative composite benchmark from
Tian, Chen, Du, Tang, Jin, and Yen, *"A Composite Decomposition Method for Large-Scale Global
Optimization"* (`arXiv:2403.01192v2`, Section III.A–B):

1. **Additive separability detection**: boundary-spliced probe vectors `csgProbeLU` and
   `csgProbeUL`, box-domain membership, finite differences `csgDelta1` and `csgDelta2`, indicator
   `csgBeta1`, bridge to `Optimization.rdgMixedDiff`, exact vanishing under coordinate-plus-rest
   and box-domain `IsLSGOAdditivelySeparableOn` decompositions, and threshold soundness.
2. **Half-scaling subfunction extraction and MSVD**: extraction operator `prop1Extract`,
   general unary and linear factorizations, multiplicative separability across `{i}` and `{i}ᶜ`,
   sign-changing witness on `[-1, 1]²`, logarithmic differences `msvdDelta1`, `msvdDelta2`, and
   `msvdBeta2`, strict positivity of extracted probe magnitudes on `(0, ∞)` and exact vanishing
   `msvdBeta2_eq_zero`, symmetric-box corollaries, convention-independent `lb i = 0` sharpness
   witness `msvdBeta2_pos_when_lb_eq_zero`, and the `f'_{l,l}` overwrite discrepancy witness
   `msvdLine2_overwrites_fll_witness`.
3. **Illustrative 7-D composite problem**: `fig1ExampleFun` on `fig1Box = [1, 4]⁷`, six-block
   partition `fig1Groups`, stage-by-stage indicator and shift-invariance summary
   `fig1ExampleFun_stage_summary`, and global separability `fig1ExampleFun_isArgminSeparableOn`
   and `isLSGOSeparableOn_fig1ExampleFun`.

## Main declarations

- `Papers.arxiv_2403_01192.csgProbeLU`, `csgProbeUL`, `csgDelta1`, `csgDelta2`, `csgBeta1`,
  `csgBeta1_eq_abs_rdgMixedDiff`, `csgBeta1_eq_zero_of_additivelySeparable`,
  `csgBeta1_lt_of_additivelySeparable`, `csgBeta1_eq_zero_of_isLSGOAdditivelySeparableOn`.
- `Papers.arxiv_2403_01192.prop1Extract`, `prop1Extract_eq_sub_mul_general`,
  `prop1Extract_eq_half_mul`, `prop1Extract_isMultiplicativelySeparableOn`,
  `prop1Extract_sign_changing_on_symmBox`.
- `Papers.arxiv_2403_01192.msvdDelta1`, `msvdDelta2`, `msvdBeta2`,
  `msvdProbeExtracts_abs_pos`, `msvdBeta2_eq_zero`,
  `msvdBeta2_eq_zero_symmBox_linear`, `msvdBeta2_eq_zero_symmBox_sq_add_one`,
  `msvdBeta2_pos_when_lb_eq_zero`, `msvdLine2OverwrittenFLL`, `msvdLine2_overwrites_fll_witness`.
- `Papers.arxiv_2403_01192.fig1ExampleFun`, `fig1Lb`, `fig1Ub`, `fig1Box`, `fig1Groups`,
  `isGroupPartition_fig1Groups`, `fig1ExampleFun_stage_summary`,
  `fig1ExampleFun_isArgminSeparableOn`, `isLSGOSeparableOn_fig1ExampleFun`.

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v2`, Section III, lines 489–680):
- Algorithm 1 (`\label{algorithm_CSG}`, lines 502–521): `csgProbeLU`, `csgProbeUL`, `csgDelta1`,
  `csgDelta2`, `csgBeta1`, `csgBeta1_eq_abs_rdgMixedDiff`,
  `csgBeta1_eq_zero_of_additivelySeparable`, `csgBeta1_lt_of_additivelySeparable`,
  `csgBeta1_eq_zero_of_isLSGOAdditivelySeparableOn`.
- Figure 1 (`\label{pic4}`, lines 565–574): `fig1ExampleFun`, `fig1Lb`, `fig1Ub`, `fig1Box`,
  `fig1Box_eq_boxDomain`, `fig1Groups`, `isGroupPartition_fig1Groups`,
  `fig1ExampleFun_stage_summary`, `fig1ExampleFun_isArgminSeparableOn`,
  `isLSGOSeparableOn_fig1ExampleFun`.
- Proposition 1 (`\label{Pro1}`, lines 615–647): `prop1Extract`,
  `prop1Extract_eq_sub_mul_general`, `prop1Extract_eq_half_mul`,
  `prop1Extract_isMultiplicativelySeparableOn`, `prop1Extract_sign_changing_on_symmBox`.
- Algorithm 3 (`\label{algorithm_MSVD}`, lines 661–679): `msvdDelta1`, `msvdDelta2`, `msvdBeta2`,
  `msvdProbeExtracts_abs_pos`, `msvdBeta2_eq_zero`,
  `msvdBeta2_eq_zero_symmBox_linear`, `msvdBeta2_eq_zero_symmBox_sq_add_one`,
  `msvdBeta2_pos_when_lb_eq_zero`, `msvdLine2OverwrittenFLL`, `msvdLine2_overwrites_fll_witness`.

## Formalization Notes

1. **Proposition 1 (`\label{Pro1}`, lines 615–647)**: on symmetric boxes `[-a, a]^D` (`a > 0`),
   the extracted factor `(1 / 2) * x_i` changes sign and vanishes at `x_i = 0`
   (`prop1Extract_sign_changing_on_symmBox`), violating constant-sign multiplicative separability;
   Algorithm 3 addresses sign changes via `ln |F|` and requires non-degenerate endpoint scaling
   `h (lb i) ≠ h (lb i / 2)` (`msvdBeta2_pos_when_lb_eq_zero`, proved independent of any real-log
   value at `0`).
2. **Algorithm 3 Line 2 (`\label{algorithm_MSVD}`, line 669)**: prints
   `f'_{l,l} ← f(x'_{u,l})` instead of `f'_{u,l} ← f(x'_{u,l})` prior to Line 5
   (`F_{u,l} = f_{u,l} - f'_{u,l}`); overwriting `f'_{l,l}` collapses `F_{l,l}` to `0` on
   strict-sign multiplicative problems (`msvdLine2_overwrites_fll_witness`), whereas `msvdBeta2`
   uses the intended assignment `f'_{u,l} = f(x'_{u,l})`.
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Additive Separability Detection -/

section Stage1Additive

variable {D : ℕ}

/-- Probe vector `x_{l,u}` keeping `lb i` at coordinate `i` and setting `{i}ᶜ` to `ub`. -/
noncomputable def csgProbeLU (lb ub : Fin D → ℝ) (i : Fin D) : Fin D → ℝ := coordReplace ub i (lb i)

theorem csgProbeLU_def (lb ub : Fin D → ℝ) (i : Fin D) :
    csgProbeLU lb ub i = coordReplace ub i (lb i) := by rfl

@[simp, grind =] theorem csgProbeLU_apply (lb ub : Fin D → ℝ) (i j : Fin D) :
    csgProbeLU lb ub i j = if j = i then lb i else ub j := by
  by_cases hji : j = i
  · subst hji; simp [csgProbeLU_def]
  · simp [csgProbeLU_def, hji]

/-- Equivalence of `csgProbeLU` with coordinate splicing of `ub` onto `{i}ᶜ` over `lb`. -/
theorem csgProbeLU_eq_coordSplice (lb ub : Fin D → ℝ) (i : Fin D) :
    csgProbeLU lb ub i = coordSplice ({i}ᶜ : Set (Fin D)) lb ub := by
  ext j; by_cases hji : j = i <;> simp [hji]

/-- `csgProbeLU lb ub i` belongs to `boxDomain lb ub` whenever `lb j ≤ ub j` for all `j`. -/
theorem csgProbeLU_mem_boxDomain {lb ub : Fin D → ℝ} (hlu : ∀ j, lb j ≤ ub j) (i : Fin D) :
    csgProbeLU lb ub i ∈ boxDomain lb ub := by
  rw [csgProbeLU_def]
  exact coordReplace_mem_boxDomain (mem_boxDomain_iff.mpr fun j ↦ ⟨hlu j, le_rfl⟩) i ⟨le_rfl, hlu i⟩

/-- Probe vector `x_{u,l}` setting coordinate `i` to `ub i` and keeping `{i}ᶜ` at `lb`. -/
noncomputable def csgProbeUL (lb ub : Fin D → ℝ) (i : Fin D) : Fin D → ℝ := coordReplace lb i (ub i)

theorem csgProbeUL_def (lb ub : Fin D → ℝ) (i : Fin D) :
    csgProbeUL lb ub i = coordReplace lb i (ub i) := by rfl

@[simp, grind =] theorem csgProbeUL_apply (lb ub : Fin D → ℝ) (i j : Fin D) :
    csgProbeUL lb ub i j = if j = i then ub i else lb j := by
  by_cases hji : j = i
  · subst hji; simp [csgProbeUL_def]
  · simp [csgProbeUL_def, hji]

/-- Equivalence of `csgProbeUL` with coordinate splicing of `ub` onto `{i}` over `lb`. -/
theorem csgProbeUL_eq_coordSplice (lb ub : Fin D → ℝ) (i : Fin D) :
    csgProbeUL lb ub i = coordSplice ({i} : Set (Fin D)) lb ub := by
  ext j; by_cases hji : j = i <;> simp [hji]

/-- `csgProbeUL lb ub i` belongs to `boxDomain lb ub` whenever `lb j ≤ ub j` for all `j`. -/
theorem csgProbeUL_mem_boxDomain {lb ub : Fin D → ℝ} (hlu : ∀ j, lb j ≤ ub j) (i : Fin D) :
    csgProbeUL lb ub i ∈ boxDomain lb ub := by
  rw [csgProbeUL_def]
  exact coordReplace_mem_boxDomain (mem_boxDomain_iff.mpr fun j ↦ ⟨le_rfl, hlu j⟩) i ⟨hlu i, le_rfl⟩

/-- Lower-context finite difference `Δ₁ = f(x_{u,l}) - f(x_{l,l})` along coordinate `i`. -/
noncomputable def csgDelta1 (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) : ℝ :=
  f (csgProbeUL lb ub i) - f lb

theorem csgDelta1_def (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) :
    csgDelta1 f lb ub i = f (csgProbeUL lb ub i) - f lb := by rfl

/-- Upper-context finite difference `Δ₂ = f(x_{u,u}) - f(x_{l,u})` along coordinate `i`. -/
noncomputable def csgDelta2 (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) : ℝ :=
  f ub - f (csgProbeLU lb ub i)

theorem csgDelta2_def (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) :
    csgDelta2 f lb ub i = f ub - f (csgProbeLU lb ub i) := by rfl

/-- Additive separability finite-difference residual `β₁ = |Δ₁ - Δ₂|` for coordinate `i`. -/
noncomputable def csgBeta1 (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) : ℝ :=
  |csgDelta1 f lb ub i - csgDelta2 f lb ub i|

theorem csgBeta1_def (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) :
    csgBeta1 f lb ub i = |csgDelta1 f lb ub i - csgDelta2 f lb ub i| := by rfl

/-- Bridge from `csgBeta1` to `|Optimization.rdgMixedDiff|` anchored at `lb`. -/
theorem csgBeta1_eq_abs_rdgMixedDiff (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) :
    csgBeta1 f lb ub i = |rdgMixedDiff f lb (coordReplace 0 i (ub i - lb i))
      (coordSplice ({i}ᶜ : Set (Fin D)) 0 (ub - lb))| := by
  let u₁ := coordReplace (0 : Fin D → ℝ) i (ub i - lb i)
  let u₂ := coordSplice ({i}ᶜ : Set (Fin D)) 0 (ub - lb)
  have hu₁ : lb + u₁ = csgProbeUL lb ub i := by ext j; by_cases hji : j = i <;> simp [u₁, hji]
  have hu₂ : lb + u₂ = csgProbeLU lb ub i := by ext j; by_cases hji : j = i <;> simp [u₂, hji]
  have hu₁₂ : lb + u₁ + u₂ = ub := by ext j; by_cases hji : j = i <;> simp [u₁, u₂, hji]
  rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, rdgMixedDiff_def, hu₁₂, hu₂, hu₁, abs_sub_comm]

/-- Exact vanishing of `csgBeta1` when `f x = g (x i) + R x` and `R` is independent of `i`. -/
theorem csgBeta1_eq_zero_of_additivelySeparable {f R : (Fin D → ℝ) → ℝ} {g : ℝ → ℝ}
    {lb ub : Fin D → ℝ} {i : Fin D} (hf : ∀ x, f x = g (x i) + R x)
    (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R) : csgBeta1 f lb ub i = 0 := by
  have hR_ul : R (csgProbeUL lb ub i) = R lb :=
    dependsOnlyOn_iff.mp hR fun j hj ↦ by simp [show j ≠ i from hj]
  have hR_lu : R (csgProbeLU lb ub i) = R ub :=
    dependsOnlyOn_iff.mp hR fun j hj ↦ by simp [show j ≠ i from hj]
  rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hf (csgProbeUL lb ub i), hf lb, hf ub,
    hf (csgProbeLU lb ub i), hR_ul, hR_lu]
  simp only [csgProbeUL_apply, csgProbeLU_apply, ↓reduceIte]
  rw [show (g (ub i) + R lb - (g (lb i) + R lb)) -
    (g (ub i) + R ub - (g (lb i) + R ub)) = 0 by ring, abs_zero]

/-- For every positive threshold `ε₁ > 0`, an additively separable coordinate satisfies
`csgBeta1 f lb ub i < ε₁`. -/
theorem csgBeta1_lt_of_additivelySeparable {f R : (Fin D → ℝ) → ℝ} {g : ℝ → ℝ}
    {lb ub : Fin D → ℝ} {i : Fin D} {ε₁ : ℝ} (hf : ∀ x, f x = g (x i) + R x)
    (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R) (hε₁ : 0 < ε₁) : csgBeta1 f lb ub i < ε₁ := by
  rw [csgBeta1_eq_zero_of_additivelySeparable hf hR]; exact hε₁

/-- Box-domain soundness: if `IsLSGOAdditivelySeparableOn lb ub G f` holds on a nonempty box
(`∀ j, lb j ≤ ub j`) and block `G j₀` is the singleton `{i}`, then `csgBeta1 f lb ub i = 0`. -/
theorem csgBeta1_eq_zero_of_isLSGOAdditivelySeparableOn {k : ℕ} {lb ub : Fin D → ℝ}
    {G : Fin k → Set (Fin D)} {f : (Fin D → ℝ) → ℝ} {j₀ : Fin k} {i : Fin D}
    (hf : IsLSGOAdditivelySeparableOn lb ub G f) (hlu : ∀ j, lb j ≤ ub j) (hj₀ : G j₀ = {i}) :
    csgBeta1 f lb ub i = 0 := by
  rcases isLSGOAdditivelySeparableOn_iff.mp hf with ⟨_, hG, fSub, hdep, hsum⟩
  obtain ⟨-, hPairDisj, -⟩ := isGroupPartition_iff.mp hG
  have hlbMem : lb ∈ boxDomain lb ub := mem_boxDomain_iff.mpr fun j ↦ ⟨le_rfl, hlu j⟩
  have hubMem : ub ∈ boxDomain lb ub := mem_boxDomain_iff.mpr fun j ↦ ⟨hlu j, le_rfl⟩
  have hj₀_ul : fSub j₀ (csgProbeUL lb ub i) = fSub j₀ ub :=
    dependsOnlyOn_iff.mp (hdep j₀) fun r hr ↦ by
      rw [hj₀, Set.mem_singleton_iff] at hr; subst hr; simp
  have hj₀_lu : fSub j₀ (csgProbeLU lb ub i) = fSub j₀ lb :=
    dependsOnlyOn_iff.mp (hdep j₀) fun r hr ↦ by
      rw [hj₀, Set.mem_singleton_iff] at hr; subst hr; simp
  have hOther_ul {j : Fin k} (hj : j ≠ j₀) : fSub j (csgProbeUL lb ub i) = fSub j lb :=
    dependsOnlyOn_iff.mp (hdep j) fun r hr ↦ by
      simp [show r ≠ i from fun hEq ↦
        Set.disjoint_left.mp (hPairDisj hj) hr (hj₀ ▸ Set.mem_singleton_iff.mpr hEq)]
  have hOther_lu {j : Fin k} (hj : j ≠ j₀) : fSub j (csgProbeLU lb ub i) = fSub j ub :=
    dependsOnlyOn_iff.mp (hdep j) fun r hr ↦ by
      simp [show r ≠ i from fun hEq ↦
        Set.disjoint_left.mp (hPairDisj hj) hr (hj₀ ▸ Set.mem_singleton_iff.mpr hEq)]
  have hSumEq (x : Fin D → ℝ) (hx : x ∈ boxDomain lb ub) :
      f x = fSub j₀ x + ∑ j ∈ Finset.univ.erase j₀, fSub j x := by
    rw [hsum x hx, ← Finset.add_sum_erase Finset.univ (fun j ↦ fSub j x) (Finset.mem_univ j₀)]
  have hRestUL : (∑ j ∈ Finset.univ.erase j₀, fSub j (csgProbeUL lb ub i)) =
      ∑ j ∈ Finset.univ.erase j₀, fSub j lb :=
    Finset.sum_congr rfl fun j hj ↦ hOther_ul (Finset.ne_of_mem_erase hj)
  have hRestLU : (∑ j ∈ Finset.univ.erase j₀, fSub j (csgProbeLU lb ub i)) =
      ∑ j ∈ Finset.univ.erase j₀, fSub j ub :=
    Finset.sum_congr rfl fun j hj ↦ hOther_lu (Finset.ne_of_mem_erase hj)
  rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hSumEq _ (csgProbeUL_mem_boxDomain hlu i),
    hSumEq _ hlbMem, hSumEq _ hubMem, hSumEq _ (csgProbeLU_mem_boxDomain hlu i), hj₀_ul, hj₀_lu,
    hRestUL, hRestLU]
  simp only [add_sub_add_right_eq_sub, sub_self, abs_zero]

end Stage1Additive

/-! ### 2. Subfunction Extraction and Multiplicative Separability Detection (MSVD) -/

section Stage2MSVD

variable {D : ℕ}

/-- Half-scaling coordinate subtraction `F(x) = f(x) - f(x_1, ..., x_i / 2, ..., x_D)`. -/
noncomputable def prop1Extract (f : (Fin D → ℝ) → ℝ) (i : Fin D) (x : Fin D → ℝ) : ℝ :=
  f x - f (coordReplace x i (x i / 2))

theorem prop1Extract_def (f : (Fin D → ℝ) → ℝ) (i : Fin D) (x : Fin D → ℝ) :
    prop1Extract f i x = f x - f (coordReplace x i (x i / 2)) := by rfl

private lemma scaleSubExtract_eq_sub_mul_local {f H R : (Fin D → ℝ) → ℝ} {g : ℝ → ℝ} {i : Fin D}
    (hf : ∀ x, f x = g (x i) * H x + R x)
    (hH : DependsOnlyOn ({i}ᶜ : Set (Fin D)) H) (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R)
    (x : Fin D → ℝ) :
    prop1Extract f i x = (g (x i) - g (x i / 2)) * H x := by
  have hyNe : ∀ j ∈ ({i}ᶜ : Set (Fin D)), x j = coordReplace x i (x i / 2) j :=
    fun j hj ↦ (coordReplace_ne x (x i / 2) hj).symm
  rw [prop1Extract_def, hf x, hf (coordReplace x i (x i / 2)), coordReplace_same,
    ← dependsOnlyOn_iff.mp hH hyNe, ← dependsOnlyOn_iff.mp hR hyNe]
  ring

/-- General unary-factor extraction across an `m`-term additive sum. -/
theorem prop1Extract_eq_sub_mul_general {m : ℕ} {f fRest : (Fin D → ℝ) → ℝ}
    {fSub : Fin m → (Fin D → ℝ) → ℝ} {h : ℝ → ℝ} {idx : Fin m} {i : Fin D}
    (hf : ∀ x, f x = ∑ j : Fin m, fSub j x) (hIdx : ∀ x, fSub idx x = h (x i) * fRest x)
    (hRest : DependsOnlyOn ({i}ᶜ : Set (Fin D)) fRest)
    (hOther : ∀ j, j ≠ idx → DependsOnlyOn ({i}ᶜ : Set (Fin D)) (fSub j)) (x : Fin D → ℝ) :
    prop1Extract f i x = (h (x i) - h (x i / 2)) * fRest x := by
  let R : (Fin D → ℝ) → ℝ := fun z ↦ ∑ j ∈ Finset.univ.erase idx, fSub j z
  have hfSplit : ∀ z, f z = h (z i) * fRest z + R z := fun z ↦ by
    rw [hf z, ← Finset.add_sum_erase Finset.univ (fun j ↦ fSub j z) (Finset.mem_univ idx), hIdx z]
  have hR_indep : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R := dependsOnlyOn_iff.mpr fun z w hzw ↦
    Finset.sum_congr rfl fun j hj ↦
      dependsOnlyOn_iff.mp (hOther j (Finset.ne_of_mem_erase hj)) hzw
  exact scaleSubExtract_eq_sub_mul_local hfSplit hRest hR_indep x

/-- Linear-factor half-scaling extraction yielding `(1 / 2) * x i * fRest x`. -/
theorem prop1Extract_eq_half_mul {m : ℕ} {f fRest : (Fin D → ℝ) → ℝ}
    {fSub : Fin m → (Fin D → ℝ) → ℝ} {idx : Fin m} {i : Fin D}
    (hf : ∀ x, f x = ∑ j : Fin m, fSub j x) (hIdx : ∀ x, fSub idx x = x i * fRest x)
    (hRest : DependsOnlyOn ({i}ᶜ : Set (Fin D)) fRest)
    (hOther : ∀ j, j ≠ idx → DependsOnlyOn ({i}ᶜ : Set (Fin D)) (fSub j)) (x : Fin D → ℝ) :
    prop1Extract f i x = (1 / 2) * x i * fRest x := by
  have hgen := prop1Extract_eq_sub_mul_general (h := id) hf hIdx hRest hOther x
  dsimp only [id] at hgen; linarith

/-- Multiplicative two-block factorization of `prop1Extract f i` across `{i}` and `{i}ᶜ`. -/
theorem prop1Extract_isMultiplicativelySeparableOn {m : ℕ} {f fRest : (Fin D → ℝ) → ℝ}
    {fSub : Fin m → (Fin D → ℝ) → ℝ} {h : ℝ → ℝ} {idx : Fin m} {i : Fin D}
    (hf : ∀ x, f x = ∑ j : Fin m, fSub j x) (hIdx : ∀ x, fSub idx x = h (x i) * fRest x)
    (hRest : DependsOnlyOn ({i}ᶜ : Set (Fin D)) fRest)
    (hOther : ∀ j, j ≠ idx → DependsOnlyOn ({i}ᶜ : Set (Fin D)) (fSub j)) (Ω : Set (Fin D → ℝ)) :
    IsMultiplicativelySeparableOn Ω (Finset.univ : Finset (Fin 2))
      ![({i} : Set (Fin D)), ({i}ᶜ : Set (Fin D))] (prop1Extract f i) := by
  rw [isMultiplicativelySeparableOn_iff]
  refine ⟨fun a _ b _ hab ↦ ?_, ![fun z ↦ h (z i) - h (z i / 2), fRest], fun k _ ↦ ?_, fun x _ ↦ ?_⟩
  · fin_cases a <;> fin_cases b
    exacts [absurd rfl hab, disjoint_compl_right, disjoint_compl_left, absurd rfl hab]
  · fin_cases k
    · refine dependsOnlyOn_iff.mpr fun x y hxy ↦ ?_
      change h (x i) - h (x i / 2) = h (y i) - h (y i / 2); rw [hxy i (Set.mem_singleton i)]
    · exact hRest
  · rw [prop1Extract_eq_sub_mul_general hf hIdx hRest hOther x, Fin.prod_univ_two]; rfl

/-- Sign-changing witness on the symmetric box `Ω = boxDomain ![-1, -1] ![1, 1]`: for
`f x = x 0 * ((x 1)^2 + 1) + x 1`, `prop1Extract f 0` takes negative, zero, and positive values on
`Ω` and admits no constant-sign factorization across `{0}` and `{1}`. -/
theorem prop1Extract_sign_changing_on_symmBox :
    let Ω : Set (Fin 2 → ℝ) := boxDomain ![-1, -1] ![1, 1]
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * ((x 1) ^ 2 + 1) + x 1
    let F : (Fin 2 → ℝ) → ℝ := prop1Extract f 0
    ![(-1 : ℝ), 0] ∈ Ω ∧ ![(0 : ℝ), 0] ∈ Ω ∧ ![(1 : ℝ), 0] ∈ Ω ∧
      F ![-1, 0] = -1 / 2 ∧ F ![0, 0] = 0 ∧ F ![1, 0] = 1 / 2 ∧
      ¬ ∃ g₀ g₁ : (Fin 2 → ℝ) → ℝ, DependsOnlyOn ({0} : Set (Fin 2)) g₀ ∧
        DependsOnlyOn ({1} : Set (Fin 2)) g₁ ∧ ((∀ x ∈ Ω, 0 ≤ g₀ x) ∨ (∀ x ∈ Ω, g₀ x < 0)) ∧
        ∀ x ∈ Ω, F x = g₀ x * g₁ x := by
  intro Ω f F
  have hm1 : ![(-1 : ℝ), 0] ∈ Ω := mem_boxDomain_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  have h0 : ![(0 : ℝ), 0] ∈ Ω := mem_boxDomain_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  have hp1 : ![(1 : ℝ), 0] ∈ Ω := mem_boxDomain_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  have hF (x : Fin 2 → ℝ) : F x = (1 / 2) * x 0 * ((x 1) ^ 2 + 1) := by
    let fSub : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun z ↦ z 0 * ((z 1) ^ 2 + 1), fun z ↦ z 1]
    exact prop1Extract_eq_half_mul (fSub := fSub) (idx := 0)
      (fun z ↦ by simp [f, fSub, Fin.sum_univ_two]) (fun _ ↦ rfl)
      (dependsOnlyOn_iff.mpr fun z w hzw ↦ by rw [hzw 1 (by decide)])
      (fun j hj ↦ by
        fin_cases j; exacts [absurd rfl hj,
          dependsOnlyOn_iff.mpr fun z w hzw ↦ hzw 1 (by decide)]) x
  have hFm1 : F ![-1, 0] = -1 / 2 := by rw [hF]; norm_num
  have hF0 : F ![0, 0] = 0 := by rw [hF]; norm_num
  have hFp1 : F ![1, 0] = 1 / 2 := by rw [hF]; norm_num
  refine ⟨hm1, h0, hp1, hFm1, hF0, hFp1, fun ⟨g₀, g₁, _, hg₁Dep, hg₀Sign, hFac⟩ ↦ ?_⟩
  have hg₁Eq : g₁ ![-1, 0] = g₁ ![1, 0] :=
    dependsOnlyOn_iff.mp hg₁Dep fun j hj ↦ by rw [Set.mem_singleton_iff.mp hj]; rfl
  have hProdNeg : (g₀ ![-1, 0] * g₀ ![1, 0]) * (g₁ ![1, 0]) ^ 2 = -1 / 4 := by
    have hEqNeg : g₀ ![-1, 0] * g₁ ![1, 0] = -1 / 2 := by rw [← hg₁Eq, ← hFac ![-1, 0] hm1, hFm1]
    have hEqPos : g₀ ![1, 0] * g₁ ![1, 0] = 1 / 2 := by rw [← hFac ![1, 0] hp1, hFp1]
    nlinarith
  rcases hg₀Sign with hNonneg | hNeg
  · linarith [mul_nonneg (mul_nonneg (hNonneg _ hm1) (hNonneg _ hp1)) (sq_nonneg (g₁ ![1, 0]))]
  · linarith [mul_nonneg (mul_pos_of_neg_of_neg (hNeg _ hm1) (hNeg _ hp1)).le
      (sq_nonneg (g₁ ![1, 0]))]

/-- Lower-context logarithmic difference `Δ'₁ = ln |F_{l,l}| - ln |F_{u,l}|` for MSVD. -/
noncomputable def msvdDelta1 (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) : ℝ :=
  Real.log |prop1Extract f i lb| - Real.log |prop1Extract f i (csgProbeUL lb ub i)|
theorem msvdDelta1_def (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) :
    msvdDelta1 f lb ub i =
      Real.log |prop1Extract f i lb| - Real.log |prop1Extract f i (csgProbeUL lb ub i)| := by rfl

/-- Upper-context logarithmic difference `Δ'₂ = ln |F_{l,u}| - ln |F_{u,u}|` for MSVD. -/
noncomputable def msvdDelta2 (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) : ℝ :=
  Real.log |prop1Extract f i (csgProbeLU lb ub i)| - Real.log |prop1Extract f i ub|
theorem msvdDelta2_def (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) :
    msvdDelta2 f lb ub i =
      Real.log |prop1Extract f i (csgProbeLU lb ub i)| - Real.log |prop1Extract f i ub| := by rfl

/-- Multiplicative separability logarithmic residual `β₂ = |Δ'₁ - Δ'₂|` for coordinate `i`. -/
noncomputable def msvdBeta2 (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) : ℝ :=
  |msvdDelta1 f lb ub i - msvdDelta2 f lb ub i|
theorem msvdBeta2_def (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) :
    msvdBeta2 f lb ub i = |msvdDelta1 f lb ub i - msvdDelta2 f lb ub i| := by rfl

/-- Under non-degenerate half-scaling at `lb i` and `ub i` and nonzero cofactor values, all four
extracted probe magnitudes in `msvdBeta2` are strictly positive, so `Real.log` is evaluated
strictly inside `(0, ∞)`. -/
theorem msvdProbeExtracts_abs_pos {f fRest R : (Fin D → ℝ) → ℝ} {h : ℝ → ℝ}
    {lb ub : Fin D → ℝ} {i : Fin D} (hf : ∀ x, f x = h (x i) * fRest x + R x)
    (hRest : DependsOnlyOn ({i}ᶜ : Set (Fin D)) fRest) (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R)
    (hlb : h (lb i) ≠ h (lb i / 2)) (hub : h (ub i) ≠ h (ub i / 2))
    (hRestLL : fRest lb ≠ 0) (hRestLU : fRest (csgProbeLU lb ub i) ≠ 0) :
    0 < |prop1Extract f i lb| ∧ 0 < |prop1Extract f i (csgProbeUL lb ub i)| ∧
      0 < |prop1Extract f i (csgProbeLU lb ub i)| ∧ 0 < |prop1Extract f i ub| := by
  have hExt (x : Fin D → ℝ) : prop1Extract f i x = (h (x i) - h (x i / 2)) * fRest x :=
    scaleSubExtract_eq_sub_mul_local hf hRest hR x
  have hRestUL : fRest (csgProbeUL lb ub i) = fRest lb :=
    dependsOnlyOn_iff.mp hRest fun j hj ↦ by simp [show j ≠ i from hj]
  have hRestUU : fRest ub = fRest (csgProbeLU lb ub i) :=
    dependsOnlyOn_iff.mp hRest fun j hj ↦ by simp [show j ≠ i from hj]
  refine ⟨abs_pos.mpr ?_, abs_pos.mpr ?_, abs_pos.mpr ?_, abs_pos.mpr ?_⟩
  · rw [hExt lb]; exact mul_ne_zero (sub_ne_zero.mpr hlb) hRestLL
  · rw [hExt (csgProbeUL lb ub i), hRestUL]; simp only [csgProbeUL_apply, ↓reduceIte]
    exact mul_ne_zero (sub_ne_zero.mpr hub) hRestLL
  · rw [hExt (csgProbeLU lb ub i)]; simp only [csgProbeLU_apply, ↓reduceIte]
    exact mul_ne_zero (sub_ne_zero.mpr hlb) hRestLU
  · rw [hExt ub, hRestUU]; exact mul_ne_zero (sub_ne_zero.mpr hub) hRestLU

/-- Exact vanishing of `msvdBeta2` under non-degenerate half-scaling and nonzero cofactor values. -/
theorem msvdBeta2_eq_zero {f fRest R : (Fin D → ℝ) → ℝ} {h : ℝ → ℝ}
    {lb ub : Fin D → ℝ} {i : Fin D} (hf : ∀ x, f x = h (x i) * fRest x + R x)
    (hRest : DependsOnlyOn ({i}ᶜ : Set (Fin D)) fRest) (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R)
    (hlb : h (lb i) ≠ h (lb i / 2)) (hub : h (ub i) ≠ h (ub i / 2))
    (hRestLL : fRest lb ≠ 0) (hRestLU : fRest (csgProbeLU lb ub i) ≠ 0) :
    msvdBeta2 f lb ub i = 0 := by
  have hLog (z : Fin D → ℝ) (hzi : z i = lb i ∨ z i = ub i) (hRz : fRest z ≠ 0) :
      Real.log |prop1Extract f i z| =
        Real.log |h (z i) - h (z i / 2)| + Real.log |fRest z| := by
    have hgz : h (z i) ≠ h (z i / 2) := hzi.elim (fun e ↦ e ▸ hlb) (fun e ↦ e ▸ hub)
    rw [scaleSubExtract_eq_sub_mul_local hf hRest hR z, abs_mul,
      Real.log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr hgz)) (abs_ne_zero.mpr hRz)]
  have hRestUL : fRest (csgProbeUL lb ub i) = fRest lb :=
    dependsOnlyOn_iff.mp hRest fun j hj ↦ by simp [show j ≠ i from hj]
  have hRestUU : fRest ub = fRest (csgProbeLU lb ub i) :=
    dependsOnlyOn_iff.mp hRest fun j hj ↦ by simp [show j ≠ i from hj]
  rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def,
    hLog lb (Or.inl rfl) hRestLL,
    hLog (csgProbeUL lb ub i) (Or.inr (by simp)) (hRestUL ▸ hRestLL),
    hLog (csgProbeLU lb ub i) (Or.inl (by simp)) hRestLU,
    hLog ub (Or.inr rfl) (hRestUU ▸ hRestLU),
    hRestUL, hRestUU]
  simp only [csgProbeUL_apply, csgProbeLU_apply, ↓reduceIte]
  rw [show (Real.log |h (lb i) - h (lb i / 2)| + Real.log |fRest lb| -
      (Real.log |h (ub i) - h (ub i / 2)| + Real.log |fRest lb|)) -
      (Real.log |h (lb i) - h (lb i / 2)| + Real.log |fRest (csgProbeLU lb ub i)| -
        (Real.log |h (ub i) - h (ub i / 2)| + Real.log |fRest (csgProbeLU lb ub i)|)) = 0 by ring,
    abs_zero]
/-- Symmetric-box vanishing of `msvdBeta2` on `[-a, a]^D` (`0 < a`) for linear factor `x i`. -/
theorem msvdBeta2_eq_zero_symmBox_linear {f fRest R : (Fin D → ℝ) → ℝ} {a : ℝ} {i : Fin D}
    (ha : 0 < a) (hf : ∀ x, f x = x i * fRest x + R x)
    (hRest : DependsOnlyOn ({i}ᶜ : Set (Fin D)) fRest) (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R)
    (hRestLL : fRest (fun _ ↦ -a) ≠ 0)
    (hRestLU : fRest (csgProbeLU (fun _ ↦ -a) (fun _ ↦ a) i) ≠ 0) :
    msvdBeta2 f (fun _ ↦ -a) (fun _ ↦ a) i = 0 :=
  msvdBeta2_eq_zero (h := id) hf hRest hR (by dsimp; linarith) (by dsimp; linarith) hRestLL hRestLU
/-- Symmetric-box vanishing of `msvdBeta2` on `[-a, a]^D` (`0 < a`) for factor `(x i)^2 + 1`. -/
theorem msvdBeta2_eq_zero_symmBox_sq_add_one {f fRest R : (Fin D → ℝ) → ℝ} {a : ℝ} {i : Fin D}
    (ha : 0 < a) (hf : ∀ x, f x = ((x i) ^ 2 + 1) * fRest x + R x)
    (hRest : DependsOnlyOn ({i}ᶜ : Set (Fin D)) fRest) (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R)
    (hRestLL : fRest (fun _ ↦ -a) ≠ 0)
    (hRestLU : fRest (csgProbeLU (fun _ ↦ -a) (fun _ ↦ a) i) ≠ 0) :
    msvdBeta2 f (fun _ ↦ -a) (fun _ ↦ a) i = 0 :=
  msvdBeta2_eq_zero (h := fun t ↦ t ^ 2 + 1) hf hRest hR
    (by dsimp; intro hEq; nlinarith [sq_pos_of_pos ha])
    (by dsimp; intro hEq; nlinarith [sq_pos_of_pos ha]) hRestLL hRestLU

/-- Convention-independent `lb i = 0` sharpness witness: on `boxDomain ![0, 0] ![2, 2]`,
`f x = x 0 * (x 1 + 2)` yields `prop1Extract f 0 lb = 0`,
`prop1Extract f 0 (csgProbeLU lb ub 0) = 0`, `msvdBeta2 f lb ub 0 = Real.log 2 > 0`, and for every
logarithm extension `L : ℝ → ℝ` agreeing with `Real.log` on `(0, ∞)`, `L 0` cancels out so the
logarithmic residual equals `Real.log 2`. -/
theorem msvdBeta2_pos_when_lb_eq_zero :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * (x 1 + 2)
    let lb : Fin 2 → ℝ := ![0, 0]; let ub : Fin 2 → ℝ := ![2, 2]
    prop1Extract f 0 lb = 0 ∧ prop1Extract f 0 (csgProbeLU lb ub 0) = 0 ∧
      msvdBeta2 f lb ub 0 = Real.log 2 ∧ 0 < msvdBeta2 f lb ub 0 ∧
      ∀ L : ℝ → ℝ, (∀ t > 0, L t = Real.log t) →
        |(L |prop1Extract f 0 lb| - L |prop1Extract f 0 (csgProbeUL lb ub 0)|) -
          (L |prop1Extract f 0 (csgProbeLU lb ub 0)| - L |prop1Extract f 0 ub|)| = Real.log 2 := by
  intro f lb ub
  have hUL : csgProbeUL lb ub 0 = ![2, 0] := by ext j; fin_cases j <;> simp [lb, ub]
  have hLU : csgProbeLU lb ub 0 = ![0, 2] := by ext j; fin_cases j <;> simp [lb, ub]
  have hExtLL : prop1Extract f 0 lb = 0 := by
    rw [prop1Extract_def]
    have hRep : coordReplace lb 0 (lb 0 / 2) = lb := by ext j; fin_cases j <;> simp [lb]
    rw [hRep, sub_self]
  have hExtLU : prop1Extract f 0 (csgProbeLU lb ub 0) = 0 := by
    rw [hLU, prop1Extract_def]
    have hRep : coordReplace (![0, 2] : Fin 2 → ℝ) 0 ((![0, 2] : Fin 2 → ℝ) 0 / 2) = ![0, 2] := by
      ext j; fin_cases j <;> simp
    rw [hRep, sub_self]
  have hExtUL : prop1Extract f 0 (csgProbeUL lb ub 0) = 2 := by
    rw [hUL, prop1Extract_def]
    have hRep : coordReplace (![2, 0] : Fin 2 → ℝ) 0 ((![2, 0] : Fin 2 → ℝ) 0 / 2) = ![1, 0] := by
      ext j; fin_cases j <;> norm_num
    rw [hRep]; norm_num [f]
  have hExtUU : prop1Extract f 0 ub = 4 := by
    rw [prop1Extract_def]
    have hRep : coordReplace ub 0 (ub 0 / 2) = ![1, 2] := by ext j; fin_cases j <;> norm_num [ub]
    rw [hRep]; norm_num [f, ub]
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAnyL (L : ℝ → ℝ) (hL : ∀ t > 0, L t = Real.log t) :
      |(L |prop1Extract f 0 lb| - L |prop1Extract f 0 (csgProbeUL lb ub 0)|) -
        (L |prop1Extract f 0 (csgProbeLU lb ub 0)| - L |prop1Extract f 0 ub|)| = Real.log 2 := by
    rw [hExtLL, hExtLU, hExtUL, hExtUU]; norm_num
    rw [hL 4 (by norm_num), hL 2 (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
      show ((2 : ℕ) : ℝ) * Real.log 2 - Real.log 2 = Real.log 2 by ring, abs_of_pos hLog2Pos]
  have hBeta : msvdBeta2 f lb ub 0 = Real.log 2 := by
    rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def]; exact hAnyL Real.log fun _ _ ↦ rfl
  exact ⟨hExtLL, hExtLU, hBeta, hBeta ▸ hLog2Pos, hAnyL⟩

/-- Overwritten lower-left extracted value `f(lb) - f(x'_{u,l})` arising when `f'_{l,l}` is
reassigned to `f(coordReplace (csgProbeUL lb ub i) i (ub i / 2))`. -/
noncomputable def msvdLine2OverwrittenFLL (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (i : Fin D) : ℝ := f lb - f (coordReplace (csgProbeUL lb ub i) i (ub i / 2))
theorem msvdLine2OverwrittenFLL_def (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (i : Fin D) :
    msvdLine2OverwrittenFLL f lb ub i =
      f lb - f (coordReplace (csgProbeUL lb ub i) i (ub i / 2)) := by rfl

/-- Genuine-carrier counterexample for the `f'_{l,l} ← f(x'_{u,l})` overwrite: on the strict-sign
multiplicatively separable problem `f x = x 0 * (x 1 + 2)` over `boxDomain ![1, 1] ![2, 2]`,
`msvdLine2OverwrittenFLL f lb ub 0 = 0`, whereas `prop1Extract f 0 lb = 3 / 2 ≠ 0` and
`msvdBeta2 f lb ub 0 = 0`. -/
theorem msvdLine2_overwrites_fll_witness :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * (x 1 + 2)
    let lb : Fin 2 → ℝ := ![1, 1]; let ub : Fin 2 → ℝ := ![2, 2]
    IsFullyMultSeparableOn lb ub f ∧ msvdLine2OverwrittenFLL f lb ub 0 = 0 ∧
      prop1Extract f 0 lb = 3 / 2 ∧ msvdBeta2 f lb ub 0 = 0 := by
  intro f lb ub
  have hMult : IsFullyMultSeparableOn lb ub f := by
    rw [isFullyMultSeparableOn_def, isStrictSignMultSeparableOn_iff]
    refine ⟨isGroupPartition_singletonPartition 2, ![fun x ↦ x 0, fun x ↦ x 1 + 2],
      fun j ↦ dependsOnlyOn_iff.mpr fun x y hxy ↦ ?_, fun j ↦ Or.inl fun x hx ↦ ?_,
      fun x _ ↦ by simp [f, Fin.prod_univ_two]⟩
    · fin_cases j <;> dsimp
      · exact hxy 0 (by simp)
      · rw [hxy 1 (by simp)]
    · have hxMem := mem_boxDomain_iff.mp hx; fin_cases j <;> dsimp
      · have h0 := (hxMem 0).1; norm_num [lb] at h0; linarith
      · have h1 := (hxMem 1).1; norm_num [lb] at h1; linarith
  have hOver : msvdLine2OverwrittenFLL f lb ub 0 = 0 := by
    rw [msvdLine2OverwrittenFLL_def]
    have hPt : coordReplace (csgProbeUL lb ub 0) 0 (ub 0 / 2) = lb := by
      ext j; fin_cases j <;> norm_num [lb, ub]
    rw [hPt, sub_self]
  have hTrue : prop1Extract f 0 lb = 3 / 2 := by
    rw [prop1Extract_def]
    have hPt : coordReplace lb 0 (lb 0 / 2) = ![1 / 2, 1] := by ext j; fin_cases j <;> norm_num [lb]
    rw [hPt]; norm_num [f, lb]
  have hBeta : msvdBeta2 f lb ub 0 = 0 :=
    msvdBeta2_eq_zero (h := id) (fRest := fun x ↦ x 1 + 2) (R := fun _ ↦ 0)
      (fun x ↦ by dsimp [f]; ring) (dependsOnlyOn_iff.mpr fun x y hxy ↦ by rw [hxy 1 (by decide)])
      (dependsOnlyOn_iff.mpr fun _ _ _ ↦ rfl) (by norm_num [lb]) (by norm_num [ub])
      (by norm_num [lb]) (by norm_num [ub])
  exact ⟨hMult, hOver, hTrue, hBeta⟩
end Stage2MSVD

/-! ### 3. Illustrative Seven-Variable Composite Benchmark -/

section Fig1Example
/-- Seven-variable composite objective `x₀ + x₁ x₂ + √(x₃ + x₄) + (x₅ - x₆ - 1)²`. -/
noncomputable def fig1ExampleFun (x : Fin 7 → ℝ) : ℝ :=
  x 0 + x 1 * x 2 + √(x 3 + x 4) + (x 5 - x 6 - 1) ^ 2
theorem fig1ExampleFun_def (x : Fin 7 → ℝ) :
    fig1ExampleFun x = x 0 + x 1 * x 2 + √(x 3 + x 4) + (x 5 - x 6 - 1) ^ 2 := by rfl
@[simp, grind =] theorem fig1ExampleFun_apply (x : Fin 7 → ℝ) :
    fig1ExampleFun x = x 0 + x 1 * x 2 + √(x 3 + x 4) + (x 5 - x 6 - 1) ^ 2 := by rfl
/-- Constant lower-bound vector `(1, ..., 1)` for `fig1ExampleFun`. -/
def fig1Lb : Fin 7 → ℝ := fun _ ↦ 1
theorem fig1Lb_def : fig1Lb = fun _ : Fin 7 ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem fig1Lb_apply (i : Fin 7) : fig1Lb i = 1 := by rfl
/-- Constant upper-bound vector `(4, ..., 4)` for `fig1ExampleFun`. -/
def fig1Ub : Fin 7 → ℝ := fun _ ↦ 4
theorem fig1Ub_def : fig1Ub = fun _ : Fin 7 ↦ (4 : ℝ) := by rfl
@[simp, grind =] theorem fig1Ub_apply (i : Fin 7) : fig1Ub i = 4 := by rfl
/-- Rectangular search box `[1, 4]⁷` for `fig1ExampleFun`. -/
def fig1Box : Set (Fin 7 → ℝ) := boxDomain fig1Lb fig1Ub
theorem fig1Box_def : fig1Box = Set.pi Set.univ fun _ : Fin 7 ↦ Set.Icc (1 : ℝ) 4 := by
  rw [show fig1Box = boxDomain fig1Lb fig1Ub from rfl, boxDomain_def, fig1Lb_def, fig1Ub_def]
/-- Exact equality `fig1Box = boxDomain fig1Lb fig1Ub`. -/
theorem fig1Box_eq_boxDomain : fig1Box = boxDomain fig1Lb fig1Ub := by rfl
@[simp, grind =] theorem mem_fig1Box_iff {x : Fin 7 → ℝ} :
    x ∈ fig1Box ↔ ∀ i : Fin 7, 1 ≤ x i ∧ x i ≤ 4 := by
  rw [fig1Box_eq_boxDomain, mem_boxDomain_iff]; simp
/-- Ground-truth six-group partition `![{0}, {1}, {2}, {3}, {4}, {5, 6}]` for `fig1ExampleFun`. -/
def fig1Groups : Fin 6 → Set (Fin 7) :=
  ![({0} : Set (Fin 7)), {1}, {2}, {3}, {4}, ({5, 6} : Set (Fin 7))]
theorem fig1Groups_def :
    fig1Groups = ![({0} : Set (Fin 7)), {1}, {2}, {3}, {4}, ({5, 6} : Set (Fin 7))] := by rfl
/-- `fig1Groups` forms a valid six-block group partition of `Fin 7`. -/
theorem isGroupPartition_fig1Groups : IsGroupPartition fig1Groups := by
  rw [isGroupPartition_iff]
  refine ⟨fun j ↦ ?_, fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_, ?_⟩
  · fin_cases j <;> [exact ⟨0, by simp [fig1Groups_def]⟩; exact ⟨1, by simp [fig1Groups_def]⟩;
      exact ⟨2, by simp [fig1Groups_def]⟩; exact ⟨3, by simp [fig1Groups_def]⟩;
      exact ⟨4, by simp [fig1Groups_def]⟩; exact ⟨5, by simp [fig1Groups_def]⟩]
  · fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all [fig1Groups_def]
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases x <;> [exact ⟨0, by simp [fig1Groups_def]⟩; exact ⟨1, by simp [fig1Groups_def]⟩;
      exact ⟨2, by simp [fig1Groups_def]⟩; exact ⟨3, by simp [fig1Groups_def]⟩;
      exact ⟨4, by simp [fig1Groups_def]⟩; exact ⟨5, by simp [fig1Groups_def]⟩;
      exact ⟨5, by simp [fig1Groups_def]⟩]

private lemma fig1Beta1_coord_zero : csgBeta1 fig1ExampleFun fig1Lb fig1Ub 0 = 0 := by
  refine csgBeta1_eq_zero_of_additivelySeparable (g := id)
    (R := fun x ↦ x 1 * x 2 + √(x 3 + x 4) + (x 5 - x 6 - 1) ^ 2)
    (fun x ↦ by simp; ring) (dependsOnlyOn_iff.mpr fun x y hxy ↦ ?_)
  rw [hxy 1 (by decide), hxy 2 (by decide), hxy 3 (by decide), hxy 4 (by decide),
    hxy 5 (by decide), hxy 6 (by decide)]

private lemma fig1Beta1_coord_one : csgBeta1 fig1ExampleFun fig1Lb fig1Ub 1 = 9 := by
  have hUL : fig1ExampleFun (csgProbeUL fig1Lb fig1Ub 1) = 6 + √2 := by simp; ring_nf
  have hLL : fig1ExampleFun fig1Lb = 3 + √2 := by simp; ring_nf
  have hUU : fig1ExampleFun fig1Ub = 21 + √8 := by simp; ring_nf
  have hLU : fig1ExampleFun (csgProbeLU fig1Lb fig1Ub 1) = 9 + √8 := by simp; ring_nf
  rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hUL, hLL, hUU, hLU]; norm_num

private lemma fig1Beta2_coord_one_and_two :
    msvdBeta2 fig1ExampleFun fig1Lb fig1Ub 1 = 0 ∧
      msvdBeta2 fig1ExampleFun fig1Lb fig1Ub 2 = 0 := by
  have hDepR : DependsOnlyOn ({1, 2}ᶜ : Set (Fin 7))
      (fun x : Fin 7 → ℝ ↦ x 0 + √(x 3 + x 4) + (x 5 - x 6 - 1) ^ 2) :=
    dependsOnlyOn_iff.mpr fun x y hxy ↦ by
      rw [hxy 0 (by decide), hxy 3 (by decide), hxy 4 (by decide),
        hxy 5 (by decide), hxy 6 (by decide)]
  have hEq : ∀ x, fig1ExampleFun x = id (x 1) * x 2 +
      (x 0 + √(x 3 + x 4) + (x 5 - x 6 - 1) ^ 2) := fun x ↦ by simp; ring
  have hEq2 : ∀ x, fig1ExampleFun x = id (x 2) * x 1 +
      (x 0 + √(x 3 + x 4) + (x 5 - x 6 - 1) ^ 2) := fun x ↦ by simp; ring
  refine ⟨msvdBeta2_eq_zero hEq (dependsOnlyOn_iff.mpr fun _ _ hxy ↦ hxy 2 (by decide))
    (hDepR.mono fun j hj h1 ↦ hj (by simp at h1; simp [h1])) (by norm_num)
    (by norm_num) (by norm_num) (by simp),
    msvdBeta2_eq_zero hEq2 (dependsOnlyOn_iff.mpr fun _ _ hxy ↦ hxy 1 (by decide))
    (hDepR.mono fun j hj h2 ↦ hj (by simp at h2; simp [h2])) (by norm_num)
    (by norm_num) (by norm_num) (by simp)⟩

private lemma fig1Beta1_coord_three_pos : 0 < csgBeta1 fig1ExampleFun fig1Lb fig1Ub 3 := by
  have hDiff : csgDelta1 fig1ExampleFun fig1Lb fig1Ub 3 -
      csgDelta2 fig1ExampleFun fig1Lb fig1Ub 3 = 2 * √5 - (√8 + √2) := by
    have hUL : fig1ExampleFun (csgProbeUL fig1Lb fig1Ub 3) = 3 + √5 := by simp; ring_nf
    have hLL : fig1ExampleFun fig1Lb = 3 + √2 := by simp; ring_nf
    have hUU : fig1ExampleFun fig1Ub = 21 + √8 := by simp; ring_nf
    have hLU : fig1ExampleFun (csgProbeLU fig1Lb fig1Ub 3) = 21 + √5 := by simp; ring_nf
    rw [csgDelta1_def, csgDelta2_def, hUL, hLL, hUU, hLU]; ring
  have hSqrt8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [csgBeta1_def, hDiff, hSqrt8, abs_pos]; intro hEq
  have hSq : (2 * √5) ^ 2 = (3 * √2) ^ 2 := congrArg (· ^ 2) (by linarith)
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma fig1Beta2_coord_three_pos : 0 < msvdBeta2 fig1ExampleFun fig1Lb fig1Ub 3 := by
  have hF_ll : prop1Extract fig1ExampleFun 3 fig1Lb = √2 - √(3 / 2) := by
    rw [prop1Extract_def]; simp; norm_num
  have hF_ul : prop1Extract fig1ExampleFun 3 (csgProbeUL fig1Lb fig1Ub 3) = √5 - √3 := by
    rw [prop1Extract_def]; simp; norm_num
  have hF_lu : prop1Extract fig1ExampleFun 3 (csgProbeLU fig1Lb fig1Ub 3) = √5 - √(9 / 2) := by
    rw [prop1Extract_def]; simp; norm_num
  have hF_uu : prop1Extract fig1ExampleFun 3 fig1Ub = √8 - √6 := by
    rw [prop1Extract_def]; simp; norm_num
  have hPos_ll := sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (show (3 / 2 : ℝ) < 2 by norm_num))
  have hPos_ul := sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (show (3 : ℝ) < 5 by norm_num))
  have hPos_lu := sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (show (9 / 2 : ℝ) < 5 by norm_num))
  have hPos_uu := sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (show (6 : ℝ) < 8 by norm_num))
  have hS2_lb : 141 / 100 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hS15_ub : √(3 / 2) < 123 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hS8_lb : 282 / 100 < √8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hS6_ub : √6 < 245 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hSqrt5_ub : √5 < 56 / 25 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hSqrt3_lb : 173 / 100 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hSqrt45_lb : 53 / 25 < √(9 / 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hProdLt : (√5 - √3) * (√5 - √(9 / 2)) < (√2 - √(3 / 2)) * (√8 - √6) := by
    have hMul1 := mul_lt_mul'' (show √5 - √3 < 51 / 100 by linarith)
      (show √5 - √(9 / 2) < 3 / 25 by linarith) hPos_ul.le hPos_lu.le
    have hMul2 := mul_lt_mul'' (show (18 / 100 : ℝ) < √2 - √(3 / 2) by linarith)
      (show (37 / 100 : ℝ) < √8 - √6 by linarith) (by norm_num) (by norm_num)
    linarith
  rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def, hF_ll, hF_ul, hF_lu, hF_uu,
    abs_of_pos hPos_ll, abs_of_pos hPos_ul, abs_of_pos hPos_lu, abs_of_pos hPos_uu, abs_pos]
  intro hLogEq
  have hLogMul : Real.log ((√2 - √(3 / 2)) * (√8 - √6)) = Real.log ((√5 - √3) * (√5 - √(9 / 2))) :=
    by rw [Real.log_mul hPos_ll.ne' hPos_uu.ne', Real.log_mul hPos_ul.ne' hPos_lu.ne']; linarith
  exact hProdLt.ne' (Real.log_injOn_pos (mul_pos hPos_ll hPos_uu) (mul_pos hPos_ul hPos_lu) hLogMul)

/-- Coordinate-level verification across all four separability classes of `fig1ExampleFun` on
`fig1Box = [1, 4]⁷`. -/
theorem fig1ExampleFun_stage_summary :
    csgBeta1 fig1ExampleFun fig1Lb fig1Ub 0 = 0 ∧ csgBeta1 fig1ExampleFun fig1Lb fig1Ub 1 = 9 ∧
      msvdBeta2 fig1ExampleFun fig1Lb fig1Ub 1 = 0 ∧
      msvdBeta2 fig1ExampleFun fig1Lb fig1Ub 2 = 0 ∧
      0 < csgBeta1 fig1ExampleFun fig1Lb fig1Ub 3 ∧ 0 < msvdBeta2 fig1ExampleFun fig1Lb fig1Ub 3 ∧
      HasCoordMinShiftInvarianceOn fig1Box 3 fig1ExampleFun ∧
      ¬ HasCoordMinShiftInvarianceOn fig1Box 5 fig1ExampleFun := by
  refine ⟨fig1Beta1_coord_zero, fig1Beta1_coord_one, fig1Beta2_coord_one_and_two.1,
    fig1Beta2_coord_one_and_two.2, fig1Beta1_coord_three_pos, fig1Beta2_coord_three_pos, ?_, ?_⟩
  · rw [fig1Box_def, hasCoordMinShiftInvarianceOn_iff_imp]
    intro c₁ c₂ x hc₁ hc₂ hx hMin
    rw [isMinOn_coordSplice_singleton_pi_iff hc₁] at hMin
    rw [isMinOn_coordSplice_singleton_pi_iff hc₂]
    have hUpd3 (u : Fin 7 → ℝ) (t : ℝ) : fig1ExampleFun (Function.update u 3 t) =
        u 0 + u 1 * u 2 + √(t + u 4) + (u 5 - u 6 - 1) ^ 2 := by simp
    have hx1 : x 3 = 1 := by
      have hle : fig1ExampleFun (Function.update c₁ 3 (x 3)) ≤
          fig1ExampleFun (Function.update c₁ 3 1) := hMin (by norm_num)
      rw [hUpd3 c₁ (x 3), hUpd3 c₁ 1] at hle
      have hx3 := (hx 3 (Set.mem_univ 3)).1; have hc14 := (hc₁ 4 (Set.mem_univ 4)).1
      by_contra hne; linarith [Real.sqrt_lt_sqrt (by linarith)
        (show 1 + c₁ 4 < x 3 + c₁ 4 by linarith [lt_of_le_of_ne hx3 (Ne.symm hne)])]
    intro a ha
    change fig1ExampleFun (Function.update c₂ 3 (x 3)) ≤ fig1ExampleFun (Function.update c₂ 3 a)
    rw [hx1, hUpd3 c₂ 1, hUpd3 c₂ a]
    linarith [Real.sqrt_le_sqrt (show 1 + c₂ 4 ≤ a + c₂ 4 by
      linarith [ha.1, (hc₂ 4 (Set.mem_univ 4)).1]), (hc₂ 4 (Set.mem_univ 4)).1]
  · rw [fig1Box_def]; let c₁ := Function.update fig1Lb 5 2; let c₂ := Function.update c₁ 6 2
    have hc₁ : c₁ ∈ Set.pi Set.univ fun _ : Fin 7 ↦ Set.Icc (1 : ℝ) 4 := fun j _ ↦ by
      fin_cases j <;> norm_num [c₁]
    have hc₂ : c₂ ∈ Set.pi Set.univ fun _ : Fin 7 ↦ Set.Icc (1 : ℝ) 4 := fun j _ ↦ by
      fin_cases j <;> norm_num [c₂, c₁]
    have hUpd5 (u : Fin 7 → ℝ) (t : ℝ) : fig1ExampleFun (Function.update u 5 t) =
        u 0 + u 1 * u 2 + √(u 3 + u 4) + (t - u 6 - 1) ^ 2 := by simp
    have hMin₁ : IsMinOn (fun y ↦ fig1ExampleFun (coordSplice {5} c₁ y))
        (Set.pi Set.univ fun _ : Fin 7 ↦ Set.Icc (1 : ℝ) 4) c₁ := by
      rw [isMinOn_coordSplice_singleton_pi_iff hc₁]; intro a _
      change fig1ExampleFun (Function.update c₁ 5 (c₁ 5)) ≤ fig1ExampleFun (Function.update c₁ 5 a)
      rw [hUpd5 c₁ (c₁ 5), hUpd5 c₁ a, show c₁ 5 = 2 by simp [c₁],
        show c₁ 6 = 1 by simp [c₁]]; linarith [sq_nonneg (a - 1 - 1)]
    exact not_hasCoordMinShiftInvarianceOn_of_lt_update hc₁ hc₂ hc₁ (a := (3 : ℝ)) (by norm_num)
      hMin₁ (by simp [c₁, c₂]; norm_num)

/-- Global argmin separability of `fig1ExampleFun` on `fig1Box` across `fig1Groups`. -/
theorem fig1ExampleFun_isArgminSeparableOn {c : Fin 7 → ℝ} (hc : c ∈ fig1Box) :
    IsArgminSeparableOn fig1Box fig1Groups c fig1ExampleFun := by
  rw [isArgminSeparableOn_iff]; intro x hx
  let w : Fin 7 → ℝ := ![1, 1, 1, 1, 1, 2, 1]; let r56 : ℝ := (c 5 - c 6 - 1) ^ 2
  let S (k : Fin 6) (z : Fin 7 → ℝ) : ℝ := fig1ExampleFun (coordSplice (fig1Groups k) c z)
  have hwBox : w ∈ fig1Box := mem_fig1Box_iff.mpr fun j ↦ by fin_cases j <;> norm_num [w]
  have hcMem := mem_fig1Box_iff.mp hc; have hxMem := mem_fig1Box_iff.mp hx
  have hc1 := (hcMem 1).1; have hc2 := (hcMem 2).1; have hc3 := (hcMem 3).1; have hc4 := (hcMem 4).1
  have hx0 := (hxMem 0).1; have hx1 := (hxMem 1).1; have hx2 := (hxMem 2).1
  have hx3 := (hxMem 3).1; have hx4 := (hxMem 4).1
  have hS0 (z) : S 0 z = z 0 + c 1 * c 2 + √(c 3 + c 4) + r56 := by simp [S, r56, fig1Groups_def]
  have hS1 (z) : S 1 z = c 0 + z 1 * c 2 + √(c 3 + c 4) + r56 := by simp [S, r56, fig1Groups_def]
  have hS2 (z) : S 2 z = c 0 + c 1 * z 2 + √(c 3 + c 4) + r56 := by simp [S, r56, fig1Groups_def]
  have hS3 (z) : S 3 z = c 0 + c 1 * c 2 + √(z 3 + c 4) + r56 := by simp [S, r56, fig1Groups_def]
  have hS4 (z) : S 4 z = c 0 + c 1 * c 2 + √(c 3 + z 4) + r56 := by simp [S, r56, fig1Groups_def]
  have hS5 (z) : S 5 z = c 0 + c 1 * c 2 + √(c 3 + c 4) + (z 5 - z 6 - 1) ^ 2 := by
    simp [S, fig1Groups_def]
  have hChar : (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 ∧ x 5 - x 6 - 1 = 0) →
      IsMinOn fig1ExampleFun fig1Box x ∧ ∀ k : Fin 6, IsMinOn (S k) fig1Box x := by
    rintro ⟨e0, e1, e2, e3, e4, e56⟩; refine ⟨fun y hy ↦ ?_, fun k y hy ↦ ?_⟩
    · have hyMem := mem_fig1Box_iff.mp hy
      have hy0 := (hyMem 0).1; have hy1 := (hyMem 1).1; have hy2 := (hyMem 2).1
      have hy3 := (hyMem 3).1; have hy4 := (hyMem 4).1
      have hsqrt : √2 ≤ √(y 3 + y 4) := Real.sqrt_le_sqrt (by linarith)
      change fig1ExampleFun x ≤ fig1ExampleFun y
      simp only [fig1ExampleFun_apply, e0, e1, e2, e3, e4, e56]
      norm_num at hsqrt ⊢; nlinarith [sq_nonneg (y 5 - y 6 - 1)]
    · have hyMem := mem_fig1Box_iff.mp hy
      fin_cases k
      · change S 0 x ≤ S 0 y; rw [hS0 x, hS0 y, e0]; linarith [(hyMem 0).1]
      · change S 1 x ≤ S 1 y; rw [hS1 x, hS1 y, e1]; nlinarith [(hyMem 1).1]
      · change S 2 x ≤ S 2 y; rw [hS2 x, hS2 y, e2]; nlinarith [(hyMem 2).1]
      · change S 3 x ≤ S 3 y; rw [hS3 x, hS3 y, e3]
        linarith [Real.sqrt_le_sqrt (show 1 + c 4 ≤ y 3 + c 4 by linarith [(hyMem 3).1])]
      · change S 4 x ≤ S 4 y; rw [hS4 x, hS4 y, e4]
        linarith [Real.sqrt_le_sqrt (show c 3 + 1 ≤ c 3 + y 4 by linarith [(hyMem 4).1])]
      · change S 5 x ≤ S 5 y; rw [hS5 x, hS5 y, e56]; linarith [sq_nonneg (y 5 - y 6 - 1)]
  constructor
  · intro hMin; have hle : fig1ExampleFun x ≤ fig1ExampleFun w := hMin hwBox
    have hwVal : fig1ExampleFun w = 2 + √2 := by simp [w]; ring_nf
    rw [hwVal, fig1ExampleFun_apply] at hle
    have hmul : 1 ≤ x 1 * x 2 := by nlinarith
    have hsqrt : √2 ≤ √(x 3 + x 4) := Real.sqrt_le_sqrt (by linarith)
    have hsq : 0 ≤ (x 5 - x 6 - 1) ^ 2 := sq_nonneg _
    have esum34 : x 3 + x 4 = 2 := by
      have hsqEq := congrArg (· ^ 2) (show √(x 3 + x 4) = √2 by linarith)
      rwa [Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)] at hsqEq
    exact (hChar ⟨by linarith, by nlinarith, by nlinarith, by linarith, by linarith,
      sq_eq_zero_iff.mp (by linarith)⟩).2
  · intro hSlices; have hs (k : Fin 6) : S k x ≤ S k w := hSlices k hwBox
    have hs0 := hs 0; rw [hS0 x, hS0 w, show w 0 = 1 from rfl] at hs0
    have hs1 := hs 1; rw [hS1 x, hS1 w, show w 1 = 1 from rfl] at hs1
    have hs2 := hs 2; rw [hS2 x, hS2 w, show w 2 = 1 from rfl] at hs2
    have hs3 := hs 3; rw [hS3 x, hS3 w, show w 3 = 1 from rfl] at hs3
    have hs4 := hs 4; rw [hS4 x, hS4 w, show w 4 = 1 from rfl] at hs4
    have hs5 := hs 5; rw [hS5 x, hS5 w, show w 5 - w 6 - 1 = 0 by norm_num [w]] at hs5
    have e3 : x 3 = 1 := by
      by_contra hne
      linarith [Real.sqrt_lt_sqrt (by linarith)
        (show 1 + c 4 < x 3 + c 4 by linarith [lt_of_le_of_ne hx3 (Ne.symm hne)])]
    have e4 : x 4 = 1 := by
      by_contra hne
      linarith [Real.sqrt_lt_sqrt (by linarith)
        (show c 3 + 1 < c 3 + x 4 by linarith [lt_of_le_of_ne hx4 (Ne.symm hne)])]
    exact (hChar ⟨by linarith, by nlinarith, by nlinarith, e3, e4,
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))⟩).1

/-- Box-domain separability `IsLSGOSeparableOn` and `IsPartiallySeparableOn` of `fig1ExampleFun`
across `fig1Groups` on `boxDomain fig1Lb fig1Ub`. -/
theorem isLSGOSeparableOn_fig1ExampleFun {cv : Fin 7 → ℝ}
    (hcv : cv ∈ boxDomain fig1Lb fig1Ub) :
    IsLSGOSeparableOn fig1Lb fig1Ub fig1Groups cv fig1ExampleFun ∧
      IsPartiallySeparableOn fig1Lb fig1Ub fig1Groups cv fig1ExampleFun := by
  have hSep : IsLSGOSeparableOn fig1Lb fig1Ub fig1Groups cv fig1ExampleFun := by
    rw [isLSGOSeparableOn_def, ← fig1Box_eq_boxDomain]
    exact fig1ExampleFun_isArgminSeparableOn (fig1Box_eq_boxDomain.symm ▸ hcv)
  exact ⟨hSep, isPartiallySeparableOn_iff.mpr
    ⟨by decide, by decide, isGroupPartition_fig1Groups, hSep⟩⟩

end Fig1Example

end Papers.arxiv_2403_01192
