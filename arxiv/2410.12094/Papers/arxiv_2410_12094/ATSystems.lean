module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2410_12094.Defs
public import Papers.arxiv_2410_12094.Determinants
public import Papers.arxiv_2410_12094.Normality

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# AT Systems on the Unit Circle

Under standard Lean axioms, this module formalizes algebraic Chebyshev (AT) systems of Borel
measures on an arc $\Gamma = \{e^{i\theta} : \alpha \le \theta \le \beta\}$ of the complex unit
circle `Circle` ($0 < \beta - \alpha \le 2\pi$) and proves `φ`-normality and nonvanishing of the
Laurent moment determinant $\det M_{\mathbf{n}}$ at every multi-index $\mathbf{n}$ satisfying the AT
property:

1. **Chebyshev systems on closed intervals**: `chebyshevMatrix`, `chebyshevDet`,
   `IsChebyshevSystemOn`, and the strict constant-sign dichotomy
   `IsChebyshevSystemOn.strict_sign_dichotomy` on strictly ordered nodes in $[a, b]$.
2. **Trigonometric function blocks and multi-index systems**: both the repaired odd-block weighted
   system (`trigBlock`, `trigSystem`) matching $\widetilde{W}_{\mathbf{n}}$ and the literal
   unweighted-`{1}` odd-block system (`literalTrigBlock`, `literalTrigSystem`).
3. **Explicit row-reduction matrix from $\widetilde{W}_{\mathbf{n}}$ to $W_{|\mathbf{n}|}$**:
   recursive invertible block-diagonal complex matrix reducing $\widetilde{W}_{\mathbf{n}}$ to
   $W_{|\mathbf{n}|}(\theta_1, \dots, \theta_{|\mathbf{n}|})$ up to a sign and
   $(2i)^{\sum_j \lfloor n_j / 2 \rfloor}$.
4. **Moment-matrix nonsingularity and `φ`-normality for AT systems**: `IsRepairedATSystem`,
   automatic continuity and finiteness of active Radon–Nikodym weights
   (`IsRepairedATSystem.continuousOn_weight`, `IsRepairedATSystem.isFiniteMeasure_of_pos`),
   `det_momentMatrix_ne_zero_of_isRepairedATSystem`, `isPhiNormal_of_isRepairedATSystem`, and
   `det_momentMatrix_ne_zero_of_isLiteralATSystem` / `isPhiNormal_of_isLiteralATSystem`.
5. **Concrete semicircle AT witness and literal odd-block counterexample**: normalized arc-length
   measure `upperSemicircleMeasure` on $\{e^{i\theta} : 0 \le \theta \le \pi\}$, verified to yield
   a genuine AT system at $\mathbf{n} = (1, 2)$ (`isRepairedATSystem_upperSemicircle_one_two`),
   contrasted with `literalATSystem_counterexample_det_eq_zero` for `IsLiteralATSystem`.

## Main declarations

* Chebyshev systems on $[a, b]$: `chebyshevMatrix`, `chebyshevDet`, `chebyshevDet_comp_perm`,
  `IsChebyshevSystemOn`, `IsChebyshevSystemOn.strict_sign_dichotomy`.
* Trigonometric blocks and systems: `trigBlock`, `literalTrigBlock`, `trigSystem`,
  `literalTrigSystem`, `literalTrigBlock_eq_trigBlock_of_even`, `literalTrigBlock_one`,
  `literalTrigSystem_eq_trigSystem_of_even`.
* Half-power evaluation determinant: `atEvalMatrix`, `atEvalDet`,
  `atEvalDet_eq_sign_mul_two_mul_I_pow_mul_chebyshevDet`.
* AT systems, moment-determinant nonvanishing, and `φ`-normality: `IsRepairedATSystem`,
  `IsLiteralATSystem`, `det_momentMatrix_ne_zero_of_isRepairedATSystem`,
  `isPhiNormal_of_isRepairedATSystem`, `det_momentMatrix_ne_zero_of_isLiteralATSystem`,
  `isPhiNormal_of_isLiteralATSystem`.
* Semicircle AT witness and literal odd-block counterexample: `upperSemicircleMeasure`,
  `isRepairedATSystem_upperSemicircle_one_two`, `literalATSystem_counterexample_det_eq_zero`.

## Source correspondence

`main.tex` (Section `\label{ss:AT}`, `arXiv:2410.12094`):
* `\label{eq:Chebyshev}` and constant-sign remark: `chebyshevMatrix`, `chebyshevDet`,
  `IsChebyshevSystemOn`, `IsChebyshevSystemOn.strict_sign_dichotomy`.
* `\label{def:AT}` and `\label{eq:AT}`: `trigBlock`, `literalTrigBlock`, `trigSystem`,
  `literalTrigSystem`, `IsRepairedATSystem`, `IsLiteralATSystem`.
* `\label{thm:AT}` and `\label{eq:at determinant}`: `atEvalMatrix`, `atEvalDet`,
  `atEvalDet_eq_sign_mul_two_mul_I_pow_mul_chebyshevDet`,
  `det_momentMatrix_ne_zero_of_isRepairedATSystem`, `isPhiNormal_of_isRepairedATSystem`,
  `det_momentMatrix_ne_zero_of_isLiteralATSystem`, `isPhiNormal_of_isLiteralATSystem`.

## Formalization Notes

In `arXiv:2410.12094` Section `\label{ss:AT}`, the odd-$m$ branch of $\mathrm{Trig}_m(f)$ prior
to `\label{def:AT}` writes unweighted $\{1\}$ alongside
$\{f(\theta)\cos(k\theta), f(\theta)\sin(k\theta)\}_{k=1}^{(m-1)/2}$, whereas the proof of
`\label{thm:AT}` evaluates the $j$-th block of
$\widetilde{W}_{\mathbf{n}}(\mathbf{z})$ on
$w_j(z_c) z_c^{(n_j - 1)/2}, \dots, w_j(z_c) z_c^{-(n_j - 1)/2}$, whose middle row at odd $n_j$ is
$w_j(\theta_c)$ rather than $1$. For $r = 2$, $\mathbf{n} = (1, 2)$, $[\alpha, \beta] = [0, \pi]$,
normalized arc length $d\mu(e^{i\theta}) = d\theta / \pi$ on $[0, \pi]$, smooth positive probability
density $w_1(\theta) = 1 + (3 - \pi)\cos(2\theta) > 0$, and $w_2(\theta) = 1$, the literal system
$\mathrm{Trig}_{(1,2)}(\boldsymbol{\mu}) = \{1, \cos(\theta/2), \sin(\theta/2)\}$ is Chebyshev on
$[0, \pi]$ yet $\det M_{(1,2)} = 0$ (`literalATSystem_counterexample_det_eq_zero`). Replacing
$\{1\}$ by $\{f(\theta)\}$ in the odd-$m$ branch (`trigBlock`, `IsRepairedATSystem`) aligns
$\mathrm{Trig}_{n_j}(w_j)$ with $\widetilde{W}_{\mathbf{n}}$ and makes `\label{thm:AT}` hold in full
generality (`det_momentMatrix_ne_zero_of_isRepairedATSystem`).
-/

@[expose] public section
noncomputable section

open Complex Finset MeasureTheory Set
open scoped BigOperators ENNReal Matrix Real Topology

namespace Papers.arxiv_2410_12094

private lemma measurable_circle_coe : Measurable ((↑) : Circle → ℂ) :=
  continuous_subtype_val.measurable

/-! ### Section 1: Chebyshev Systems on Closed Intervals -/

/-- Evaluation matrix `(u_i(x_j))_{i, j : Fin N}` of a family `u : Fin N → ℝ → ℝ` at nodes
`x : Fin N → ℝ`. -/
def chebyshevMatrix {N : ℕ} (u : Fin N → ℝ → ℝ) (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ u i (x j)

theorem chebyshevMatrix_def {N : ℕ} (u : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    chebyshevMatrix u x = Matrix.of fun i j ↦ u i (x j) := rfl

@[simp, grind =]
theorem chebyshevMatrix_apply {N : ℕ} (u : Fin N → ℝ → ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    chebyshevMatrix u x i j = u i (x j) := rfl

/-- Evaluation determinant `W_N(x) = det (u_i(x_j))_{i, j : Fin N}` of `u` at `x`. -/
def chebyshevDet {N : ℕ} (u : Fin N → ℝ → ℝ) (x : Fin N → ℝ) : ℝ := (chebyshevMatrix u x).det

theorem chebyshevDet_def {N : ℕ} (u : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    chebyshevDet u x = (chebyshevMatrix u x).det := rfl

@[simp, grind =]
theorem chebyshevDet_zero (u : Fin 0 → ℝ → ℝ) (x : Fin 0 → ℝ) : chebyshevDet u x = 1 := by
  simp [chebyshevDet]

/-- Permuting the evaluation nodes `x` by `σ : Equiv.Perm (Fin N)` multiplies `chebyshevDet u x` by
`Equiv.Perm.sign σ`. -/
theorem chebyshevDet_comp_perm {N : ℕ} (u : Fin N → ℝ → ℝ) (x : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    chebyshevDet u (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * chebyshevDet u x := by
  have hsub : (chebyshevMatrix u (x ∘ σ))ᵀ = ((chebyshevMatrix u x)ᵀ).submatrix σ id :=
    Matrix.ext fun _ _ ↦ rfl
  rw [chebyshevDet_def, ← Matrix.det_transpose, hsub, Matrix.det_permute, Matrix.det_transpose]
  simp [chebyshevDet_def]

/-- A tuple `u : Fin N → ℝ → ℝ` of real-valued functions is a Chebyshev system on `[a, b]` if
`a ≤ b`, every `u i` is continuous on `Set.Icc a b`, and `chebyshevDet u x ≠ 0` for every injective
node tuple `x : Fin N → ℝ` in `Set.Icc a b`. -/
def IsChebyshevSystemOn (a b : ℝ) {N : ℕ} (u : Fin N → ℝ → ℝ) : Prop :=
  a ≤ b ∧ (∀ i : Fin N, ContinuousOn (u i) (Set.Icc a b)) ∧
    ∀ x : Fin N → ℝ, (∀ j : Fin N, x j ∈ Set.Icc a b) → Function.Injective x → chebyshevDet u x ≠ 0

theorem isChebyshevSystemOn_def (a b : ℝ) {N : ℕ} (u : Fin N → ℝ → ℝ) :
    IsChebyshevSystemOn a b u ↔ a ≤ b ∧ (∀ i : Fin N, ContinuousOn (u i) (Set.Icc a b)) ∧
      ∀ x : Fin N → ℝ, (∀ j : Fin N, x j ∈ Set.Icc a b) → Function.Injective x →
        chebyshevDet u x ≠ 0 := Iff.rfl

/-- Empty families (`N = 0`) form a Chebyshev system on `[a, b]` whenever `a ≤ b`. -/
theorem isChebyshevSystemOn_zero {a b : ℝ} (hab : a ≤ b) (u : Fin 0 → ℝ → ℝ) :
    IsChebyshevSystemOn a b u := ⟨hab, fun i ↦ i.elim0, fun _ _ _ ↦ by simp⟩

/-- Continuity of `x ↦ chebyshevDet u x` on `(Set.Icc a b)^N` when every `u i` is continuous on
`Set.Icc a b`. -/
theorem continuousOn_chebyshevDet {a b : ℝ} {N : ℕ} {u : Fin N → ℝ → ℝ}
    (hu : ∀ i : Fin N, ContinuousOn (u i) (Set.Icc a b)) :
    ContinuousOn (chebyshevDet u) {x : Fin N → ℝ | ∀ j : Fin N, x j ∈ Set.Icc a b} := by
  have heq : chebyshevDet u = fun x : Fin N → ℝ ↦
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, u (σ i) (x i) := by
    funext x; simp [chebyshevDet_def, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine continuousOn_finsetSum Finset.univ fun σ _ ↦ continuousOn_const.mul ?_
  exact continuousOn_finsetProd Finset.univ fun i _ ↦
    (hu (σ i)).comp ((continuous_apply i).continuousOn) fun x hx ↦ hx i

/-- For any Chebyshev system `u` on `[a, b]`, the determinant `chebyshevDet u x` has constant strict
sign across all strictly increasing node tuples `x₀ < x₁ < … < x_{N-1}` in `[a, b]`. -/
theorem IsChebyshevSystemOn.strict_sign_dichotomy {a b : ℝ} {N : ℕ} {u : Fin N → ℝ → ℝ}
    (h : IsChebyshevSystemOn a b u) :
    (∀ x : Fin N → ℝ, (∀ j : Fin N, x j ∈ Set.Icc a b) → StrictMono x → 0 < chebyshevDet u x) ∨
      ∀ x : Fin N → ℝ, (∀ j : Fin N, x j ∈ Set.Icc a b) → StrictMono x → chebyshevDet u x < 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨⟨x, hxIcc, hxmono, hxle⟩, ⟨y, hyIcc, hymono, hyge⟩⟩ := hnot
  have hxlt : chebyshevDet u x < 0 := lt_of_le_of_ne hxle (h.2.2 x hxIcc hxmono.injective)
  have hygt : 0 < chebyshevDet u y := lt_of_le_of_ne hyge (h.2.2 y hyIcc hymono.injective).symm
  let γ : ℝ → Fin N → ℝ := fun t j ↦ (1 - t) * x j + t * y j
  have hγ_cont : Continuous γ := continuous_pi fun j ↦
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin N, γ t j ∈ Set.Icc a b := by
    intro t ⟨ht0, ht1⟩ j; obtain ⟨hxa, hxb⟩ := hxIcc j; obtain ⟨hya, hyb⟩ := hyIcc j
    exact ⟨by dsimp [γ]; nlinarith, by dsimp [γ]; nlinarith⟩
  have hγ_mono : ∀ t ∈ Set.Icc (0 : ℝ) 1, StrictMono (γ t) := by
    intro t ⟨ht0, ht1⟩ i j hij; dsimp [γ]
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · linarith [hxmono hij]
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hxmono hij).le (by linarith))
        (mul_lt_mul_of_pos_left (hymono hij) htpos)
  have hcont : ContinuousOn (fun t : ℝ ↦ chebyshevDet u (γ t)) (Set.Icc 0 1) :=
    (continuousOn_chebyshevDet h.2.1).comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ht
  have hmem0 : (0 : ℝ) ∈ Set.Icc (chebyshevDet u (γ 0)) (chebyshevDet u (γ 1)) := by
    rw [show γ 0 = x by funext j; simp [γ], show γ 1 = y by funext j; simp [γ]]
    exact ⟨hxlt.le, hygt.le⟩
  obtain ⟨t₀, ht₀, hzero⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem0
  exact h.2.2 (γ t₀) (hγ_mem t₀ ht₀) (hγ_mono t₀ ht₀).injective hzero

/-! ### Section 2: Trigonometric Function Blocks and Multi-Index Systems -/

/-- Repaired `m`-element trigonometric block associated with weight `f : ℝ → ℝ`:
for `m` even, `{f(θ) cos((2k - 1)/2 · θ), f(θ) sin((2k - 1)/2 · θ)}_{k=1}^{m/2}`;
for `m` odd, `{f(θ)} ∪ {f(θ) cos(k θ), f(θ) sin(k θ)}_{k=1}^{(m-1)/2}`, matching the middle row
`w_j(θ)` of the half-power evaluation matrix `\widetilde{W}_n`. -/
def trigBlock (m : ℕ) (f : ℝ → ℝ) (i : Fin m) (θ : ℝ) : ℝ :=
  if Even m then let k : ℕ := (i : ℕ) / 2 + 1
    if Even (i : ℕ) then f θ * Real.cos ((2 * (k : ℝ) - 1) / 2 * θ)
    else f θ * Real.sin ((2 * (k : ℝ) - 1) / 2 * θ)
  else if (i : ℕ) = 0 then f θ
  else let k : ℕ := ((i : ℕ) + 1) / 2
    if Odd (i : ℕ) then f θ * Real.cos ((k : ℝ) * θ) else f θ * Real.sin ((k : ℝ) * θ)

theorem trigBlock_def (m : ℕ) (f : ℝ → ℝ) (i : Fin m) (θ : ℝ) :
    trigBlock m f i θ = if Even m then let k : ℕ := (i : ℕ) / 2 + 1
      if Even (i : ℕ) then f θ * Real.cos ((2 * (k : ℝ) - 1) / 2 * θ)
      else f θ * Real.sin ((2 * (k : ℝ) - 1) / 2 * θ)
    else if (i : ℕ) = 0 then f θ
    else let k : ℕ := ((i : ℕ) + 1) / 2
      if Odd (i : ℕ) then f θ * Real.cos ((k : ℝ) * θ) else f θ * Real.sin ((k : ℝ) * θ) := rfl

/-- Literal `m`-element trigonometric block written with unweighted `{1}` in the odd-`m` branch:
for `m` even, `{f(θ) cos((2k - 1)/2 · θ), f(θ) sin((2k - 1)/2 · θ)}_{k=1}^{m/2}`;
for `m` odd, `{1} ∪ {f(θ) cos(k θ), f(θ) sin(k θ)}_{k=1}^{(m-1)/2}`. -/
def literalTrigBlock (m : ℕ) (f : ℝ → ℝ) (i : Fin m) (θ : ℝ) : ℝ :=
  if Even m then let k : ℕ := (i : ℕ) / 2 + 1
    if Even (i : ℕ) then f θ * Real.cos ((2 * (k : ℝ) - 1) / 2 * θ)
    else f θ * Real.sin ((2 * (k : ℝ) - 1) / 2 * θ)
  else if (i : ℕ) = 0 then 1
  else let k : ℕ := ((i : ℕ) + 1) / 2
    if Odd (i : ℕ) then f θ * Real.cos ((k : ℝ) * θ) else f θ * Real.sin ((k : ℝ) * θ)

theorem literalTrigBlock_def (m : ℕ) (f : ℝ → ℝ) (i : Fin m) (θ : ℝ) :
    literalTrigBlock m f i θ = if Even m then let k : ℕ := (i : ℕ) / 2 + 1
      if Even (i : ℕ) then f θ * Real.cos ((2 * (k : ℝ) - 1) / 2 * θ)
      else f θ * Real.sin ((2 * (k : ℝ) - 1) / 2 * θ)
    else if (i : ℕ) = 0 then 1
    else let k : ℕ := ((i : ℕ) + 1) / 2
      if Odd (i : ℕ) then f θ * Real.cos ((k : ℝ) * θ) else f θ * Real.sin ((k : ℝ) * θ) := rfl

/-- When `m` is even, `literalTrigBlock m f` and `trigBlock m f` coincide identically. -/
theorem literalTrigBlock_eq_trigBlock_of_even {m : ℕ} (hm : Even m) (f : ℝ → ℝ) :
    literalTrigBlock m f = trigBlock m f := by
  funext i θ; simp [literalTrigBlock, trigBlock, hm]

/-- For the constant unit weight `f ≡ 1`, `literalTrigBlock` and `trigBlock` coincide. -/
@[simp, grind =]
theorem literalTrigBlock_one (m : ℕ) :
    literalTrigBlock m (fun _ ↦ 1) = trigBlock m (fun _ ↦ 1) := by
  funext i θ; simp [literalTrigBlock, trigBlock]

/-- Concatenated `|n|`-tuple of repaired trigonometric functions `\mathrm{Trig}_n(w)`. -/
def trigSystem {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (row : Fin (multiIndexNorm n)) (θ : ℝ) : ℝ :=
  let p := (blockIndexEquiv n).symm row; trigBlock (n p.1) (w p.1) p.2 θ

theorem trigSystem_def {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (row : Fin (multiIndexNorm n)) (θ : ℝ) :
    trigSystem n w row θ = trigBlock (n ((blockIndexEquiv n).symm row).1)
      (w ((blockIndexEquiv n).symm row).1) ((blockIndexEquiv n).symm row).2 θ := rfl

@[simp, grind =]
theorem trigSystem_blockIndexEquiv {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (j : Fin r) (s : Fin (n j)) (θ : ℝ) :
    trigSystem n w (blockIndexEquiv n ⟨j, s⟩) θ = trigBlock (n j) (w j) s θ := by
  rw [trigSystem_def, Equiv.symm_apply_apply]

/-- Concatenated `|n|`-tuple of literal trigonometric functions `\mathrm{Trig}_n(w)` (with `{1}` in
each odd block). -/
def literalTrigSystem {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (row : Fin (multiIndexNorm n)) (θ : ℝ) : ℝ :=
  let p := (blockIndexEquiv n).symm row; literalTrigBlock (n p.1) (w p.1) p.2 θ

theorem literalTrigSystem_def {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (row : Fin (multiIndexNorm n)) (θ : ℝ) :
    literalTrigSystem n w row θ = literalTrigBlock (n ((blockIndexEquiv n).symm row).1)
      (w ((blockIndexEquiv n).symm row).1) ((blockIndexEquiv n).symm row).2 θ := rfl

@[simp, grind =]
theorem literalTrigSystem_blockIndexEquiv {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (j : Fin r) (s : Fin (n j)) (θ : ℝ) :
    literalTrigSystem n w (blockIndexEquiv n ⟨j, s⟩) θ = literalTrigBlock (n j) (w j) s θ := by
  rw [literalTrigSystem_def, Equiv.symm_apply_apply]

/-- Whenever every component `n j` is even, `literalTrigSystem n w` equals `trigSystem n w`. -/
theorem literalTrigSystem_eq_trigSystem_of_even {r : ℕ} {n : Fin r → ℕ}
    (hn : ∀ j : Fin r, Even (n j)) (w : Fin r → ℝ → ℝ) :
    literalTrigSystem n w = trigSystem n w := by
  funext row θ
  simp [literalTrigSystem_def, trigSystem_def, literalTrigBlock_eq_trigBlock_of_even (hn _)]

@[simp]
theorem trigBlock_one_zero (f : ℝ → ℝ) (θ : ℝ) : trigBlock 1 f 0 θ = f θ := by simp [trigBlock]

/-- First `m` entries of `trigBlock (m + 2) f` coincide with `trigBlock m f`. -/
theorem trigBlock_add_two_castAdd (m : ℕ) (f : ℝ → ℝ) (i : Fin m) (θ : ℝ) :
    trigBlock (m + 2) f (Fin.castAdd 2 i) θ = trigBlock m f i θ := by
  have hev : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
  simp only [trigBlock, hev, Fin.val_castAdd]

/-- Penultimate entry of `trigBlock (m + 2) f`: `f(θ) cos((m + 1)/2 · θ)` regardless of parity. -/
theorem trigBlock_add_two_natAdd_zero (m : ℕ) (f : ℝ → ℝ) (θ : ℝ) :
    trigBlock (m + 2) f (Fin.natAdd m 0) θ = f θ * Real.cos (((m + 1 : ℕ) : ℝ) / 2 * θ) := by
  have hev : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
  simp only [trigBlock, hev, show ((Fin.natAdd m (0 : Fin 2) : Fin (m + 2)) : ℕ) = m by simp]
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte]; obtain ⟨q, rfl⟩ := hm
    rw [show (q + q) / 2 = q by omega]; congr 2; push_cast; ring
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    simp only [hm, hm0, hodd, ↓reduceIte]; obtain ⟨q, rfl⟩ := hodd
    rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega]; congr 2; push_cast; ring

/-- Last entry of `trigBlock (m + 2) f`: `f(θ) sin((m + 1)/2 · θ)` regardless of parity. -/
theorem trigBlock_add_two_natAdd_one (m : ℕ) (f : ℝ → ℝ) (θ : ℝ) :
    trigBlock (m + 2) f (Fin.natAdd m 1) θ = f θ * Real.sin (((m + 1 : ℕ) : ℝ) / 2 * θ) := by
  have hev : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
  simp only [trigBlock, hev, show ((Fin.natAdd m (1 : Fin 2) : Fin (m + 2)) : ℕ) = m + 1 by simp]
  by_cases hm : Even m
  · have hnot : ¬ Even (m + 1) := by obtain ⟨q, rfl⟩ := hm; rintro ⟨p, hp⟩; omega
    simp only [hm, hnot, ↓reduceIte]; obtain ⟨q, rfl⟩ := hm
    rw [show (q + q + 1) / 2 = q by omega]; congr 2; push_cast; ring
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
    have hnot_odd : ¬ Odd (m + 1) := by obtain ⟨q, rfl⟩ := hodd; rintro ⟨p, hp⟩; omega
    simp only [hm, Nat.succ_ne_zero, hnot_odd, ↓reduceIte]; obtain ⟨q, rfl⟩ := hodd
    rw [show (2 * q + 1 + 1 + 1) / 2 = q + 1 by omega]; congr 2; push_cast; ring

/-! ### Section 3: Explicit Row Reduction from `\widetilde{W}_n` to `W_{|n|}` -/

/-- Half-power weighted evaluation matrix `\widetilde{W}_n(z)` whose row `(j, s)` and column `c`
entry is `w_j(branchArg α z_c) * halfPow α z_c ((n_j - 1) - 2s)`. -/
def atEvalMatrix (α : ℝ) {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (z : Fin (multiIndexNorm n) → Circle) :
    Matrix (Fin (multiIndexNorm n)) (Fin (multiIndexNorm n)) ℂ :=
  Matrix.of fun row col ↦ let p := (blockIndexEquiv n).symm row
    (w p.1 (branchArg α (z col : ℂ)) : ℂ) *
      halfPow α (z col : ℂ) (((n p.1 : ℤ) - 1) - 2 * (p.2 : ℤ))

theorem atEvalMatrix_def (α : ℝ) {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (z : Fin (multiIndexNorm n) → Circle) :
    atEvalMatrix α n w z = Matrix.of fun row col ↦ let p := (blockIndexEquiv n).symm row
      (w p.1 (branchArg α (z col : ℂ)) : ℂ) *
        halfPow α (z col : ℂ) (((n p.1 : ℤ) - 1) - 2 * (p.2 : ℤ)) := rfl

@[simp, grind =]
theorem atEvalMatrix_apply (α : ℝ) {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (z : Fin (multiIndexNorm n) → Circle) (row col : Fin (multiIndexNorm n)) :
    atEvalMatrix α n w z row col = let p := (blockIndexEquiv n).symm row
      (w p.1 (branchArg α (z col : ℂ)) : ℂ) *
        halfPow α (z col : ℂ) (((n p.1 : ℤ) - 1) - 2 * (p.2 : ℤ)) := rfl

/-- Determinant `\widetilde{W}_n(z) = det (atEvalMatrix α n w z)` appearing in the Andréief
integral representation of `det M_n`. -/
def atEvalDet (α : ℝ) {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (z : Fin (multiIndexNorm n) → Circle) : ℂ := (atEvalMatrix α n w z).det

theorem atEvalDet_def (α : ℝ) {r : ℕ} (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ)
    (z : Fin (multiIndexNorm n) → Circle) :
    atEvalDet α n w z = (atEvalMatrix α n w z).det := rfl

private def expBlockMatrix (m : ℕ) {K : ℕ} (f : ℝ → ℝ) (θ : Fin K → ℝ) :
    Matrix (Fin m) (Fin K) ℂ :=
  Matrix.of fun (s : Fin m) (c : Fin K) ↦
    (f (θ c) : ℂ) * Complex.exp ((((m : ℤ) - 1 - 2 * (s : ℤ)) : ℂ) * (Complex.I * (θ c : ℂ) / 2))

private def splitOuterEquiv (m : ℕ) : Fin m ⊕ Fin 2 ≃ Fin (m + 2) where
  toFun
    | Sum.inl s => s.castSucc.succ
    | Sum.inr 0 => 0
    | Sum.inr 1 => Fin.last (m + 1)
  invFun j :=
    if h0 : (j : ℕ) = 0 then Sum.inr 0
    else if h1 : (j : ℕ) = m + 1 then Sum.inr 1
    else Sum.inl ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
  left_inv x := by
    rcases x with ⟨s, hs⟩ | i
    · dsimp only; split_ifs with h0 h1
      · simp at h0
      · simp at h1; omega
      · congr 1
    · fin_cases i <;> simp
  right_inv j := by
    rcases j with ⟨j, hj⟩; dsimp only; split_ifs with h0 h1
    · subst h0; rfl
    · subst h1; rfl
    · exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))

private def pairToTrigMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if (i : ℕ) = 0 then (2 : ℂ)⁻¹ else if (j : ℕ) = 0 then -Complex.I / 2 else Complex.I / 2

private lemma det_pairToTrigMatrix : pairToTrigMatrix.det = (-1 : ℂ) * (2 * Complex.I)⁻¹ := by
  rw [Matrix.det_fin_two]
  simp only [pairToTrigMatrix, Fin.isValue, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Nat.one_ne_zero, ↓reduceIte]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero; field_simp; rw [Complex.I_sq]; ring

private def expToTrigBlock : ∀ m : ℕ, Matrix (Fin m) (Fin m) ℂ
  | 0 => 1
  | 1 => 1
  | m + 2 => (Matrix.fromBlocks (expToTrigBlock m) 0 0 pairToTrigMatrix).submatrix
      finSumFinEquiv.symm (splitOuterEquiv m).symm

private lemma expToTrigBlock_mul_expBlockMatrix :
    ∀ (m : ℕ) {K : ℕ} (f : ℝ → ℝ) (θ : Fin K → ℝ), expToTrigBlock m * expBlockMatrix m f θ =
      Matrix.of fun (i : Fin m) (c : Fin K) ↦ (trigBlock m f i (θ c) : ℂ)
  | 0, _, _, _ => Matrix.ext fun i _ ↦ i.elim0
  | 1, _, f, θ => by ext i c; fin_cases i; simp [expToTrigBlock, expBlockMatrix, trigBlock_one_zero]
  | m + 2, _, f, θ => by
    ext row c; rw [Matrix.mul_apply, Matrix.of_apply, ← (splitOuterEquiv m).sum_comp]
    simp only [expToTrigBlock, Matrix.submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type]
    cases row using Fin.addCases with
    | left i =>
      have hleft : finSumFinEquiv.symm (Fin.castAdd 2 i) = Sum.inl i :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [hleft, trigBlock_add_two_castAdd]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero]
      have hmid (s : Fin m) : expBlockMatrix (m + 2) f θ (splitOuterEquiv m (Sum.inl s)) c =
          expBlockMatrix m f θ s c := by
        simp only [splitOuterEquiv, expBlockMatrix, Matrix.of_apply, Equiv.coe_fn_mk,
          Fin.val_succ, Fin.val_castSucc]; congr 2; push_cast; ring
      simp_rw [hmid]
      simpa [Matrix.mul_apply] using
        congrArg (fun M ↦ M i c) (expToTrigBlock_mul_expBlockMatrix m f θ)
    | right t =>
      have hright : finSumFinEquiv.symm (Fin.natAdd m t) = Sum.inr t :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [hright]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_two]
      let αc : ℂ := ((m + 1 : ℕ) : ℂ) / 2 * (θ c : ℂ)
      have h0 : expBlockMatrix (m + 2) f θ (splitOuterEquiv m (Sum.inr 0)) c =
          (f (θ c) : ℂ) * Complex.exp (αc * Complex.I) := by
        simp only [splitOuterEquiv, expBlockMatrix, Matrix.of_apply, Equiv.coe_fn_mk, Fin.val_zero,
          αc]; congr 2; push_cast; ring
      have h1 : expBlockMatrix (m + 2) f θ (splitOuterEquiv m (Sum.inr 1)) c =
          (f (θ c) : ℂ) * Complex.exp (-αc * Complex.I) := by
        simp only [splitOuterEquiv, expBlockMatrix, Matrix.of_apply, Equiv.coe_fn_mk, Fin.val_last,
          αc]; congr 2; push_cast; ring
      rw [h0, h1]; rcases t with ⟨_ | _ | t, ht⟩
      · change pairToTrigMatrix 0 0 * _ + pairToTrigMatrix 0 1 * _ =
          (trigBlock (m + 2) f (Fin.natAdd m 0) (θ c) : ℂ)
        rw [trigBlock_add_two_natAdd_zero]
        simp only [pairToTrigMatrix, Fin.isValue, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
          Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos,
          Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, αc]; ring
      · change pairToTrigMatrix 1 0 * _ + pairToTrigMatrix 1 1 * _ =
          (trigBlock (m + 2) f (Fin.natAdd m 1) (θ c) : ℂ)
        rw [trigBlock_add_two_natAdd_one]
        simp only [pairToTrigMatrix, Fin.isValue, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Nat.one_ne_zero, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin,
          Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, αc]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero; field_simp; ring
      · omega

private lemma det_expToTrigBlock_eq :
    ∀ m : ℕ, ∃ ε : ℤˣ, (expToTrigBlock m).det = ((ε : ℤ) : ℂ) * ((2 * Complex.I)⁻¹) ^ (m / 2)
  | 0 => ⟨1, by simp [expToTrigBlock]⟩
  | 1 => ⟨1, by simp [expToTrigBlock]⟩
  | m + 2 => by
    obtain ⟨ε, hε⟩ := det_expToTrigBlock_eq m
    let τ : Equiv.Perm (Fin (m + 2)) := (splitOuterEquiv m).symm.trans finSumFinEquiv
    have hsub : expToTrigBlock (m + 2) =
        ((Matrix.fromBlocks (expToTrigBlock m) 0 0 pairToTrigMatrix).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm).submatrix id τ := by
      ext i j; simp [expToTrigBlock, τ]
    have hdet_perm : (expToTrigBlock (m + 2)).det =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((expToTrigBlock m).det * pairToTrigMatrix.det) := by
      rw [hsub, ← Matrix.det_transpose,
        show (((Matrix.fromBlocks (expToTrigBlock m) 0 0 pairToTrigMatrix).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm).submatrix id τ)ᵀ =
          (((Matrix.fromBlocks (expToTrigBlock m) 0 0 pairToTrigMatrix).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm)ᵀ).submatrix τ id from rfl,
        Matrix.det_permute, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
        Matrix.det_fromBlocks_zero₁₂]
    refine ⟨Equiv.Perm.sign τ * ε * (-1), ?_⟩
    rw [hdet_perm, hε, det_pairToTrigMatrix, show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ,
      Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_mul,
      Int.cast_neg, Int.cast_one]; ring

private def sigmaBlockDiagEntry {r : ℕ} (n : Fin r → ℕ)
    (D : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℂ) (p q : Σ j : Fin r, Fin (n j)) : ℂ :=
  if h : p.1 = q.1 then D p.1 p.2 (Fin.cast (congrArg n h.symm) q.2) else 0

private def sigmaBlockDiag {r : ℕ} (n : Fin r → ℕ)
    (D : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    Matrix (Fin (multiIndexNorm n)) (Fin (multiIndexNorm n)) ℂ :=
  Matrix.of fun row col ↦
    sigmaBlockDiagEntry n D ((blockIndexEquiv n).symm row) ((blockIndexEquiv n).symm col)

private def multiIndexSplitEquiv {r : ℕ} (n : Fin (r + 1) → ℕ) :
    Fin (multiIndexNorm (n ∘ Fin.castSucc)) ⊕ Fin (n (Fin.last r)) ≃ Fin (multiIndexNorm n) :=
  (Equiv.sumCongr (blockIndexEquiv (n ∘ Fin.castSucc)).symm (Equiv.refl _)).trans <|
    (Equiv.mk
      (fun x ↦ match x with
        | Sum.inl ⟨j, s⟩ => (⟨j.castSucc, s⟩ : Σ k : Fin (r + 1), Fin (n k))
        | Sum.inr s => ⟨Fin.last r, s⟩)
      (fun p ↦ if h : (p.1 : ℕ) < r then Sum.inl ⟨⟨p.1, h⟩, p.2⟩
        else Sum.inr (Fin.cast (congrArg n (Fin.ext (by have := p.1.isLt; simp; omega))) p.2))
      (by rintro (⟨⟨j, hj⟩, s⟩ | s); · simp [hj]
          · simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]; rfl)
      (by rintro ⟨⟨j, hj⟩, s⟩; by_cases h : j < r
          · simp [h]
          · obtain rfl : j = r := by omega
            simp only [Nat.lt_irrefl, ↓reduceDIte]; exact Sigma.ext (Fin.ext rfl) (by simp))).trans
      (blockIndexEquiv n)

private lemma det_sigmaBlockDiag :
    ∀ {r : ℕ} (n : Fin r → ℕ) (D : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℂ),
      (sigmaBlockDiag n D).det = ∏ j : Fin r, (D j).det
  | 0, n, D => by
    have h0 : multiIndexNorm n = 0 := by rw [Subsingleton.elim n 0, multiIndexNorm_zero]
    rw [← Matrix.det_submatrix_equiv_self (finCongr h0.symm) (sigmaBlockDiag n D)]; simp
  | r + 1, n, D => by
    let n' : Fin r → ℕ := n ∘ Fin.castSucc; let e := multiIndexSplitEquiv n
    have he_inl (j : Fin r) (s : Fin (n' j)) :
        (blockIndexEquiv n).symm (e (Sum.inl (blockIndexEquiv n' ⟨j, s⟩))) = ⟨j.castSucc, s⟩ := by
      simp [e, n', multiIndexSplitEquiv]
    have he_inr (s : Fin (n (Fin.last r))) :
        (blockIndexEquiv n).symm (e (Sum.inr s)) = ⟨Fin.last r, s⟩ := by
      simp [e, multiIndexSplitEquiv]
    have hsub : (sigmaBlockDiag n D).submatrix e e =
        Matrix.fromBlocks (sigmaBlockDiag n' (fun j ↦ D j.castSucc)) 0 0 (D (Fin.last r)) := by
      ext x y; rcases x with x | x <;> rcases y with y | y
      · obtain ⟨⟨jx, sx⟩, rfl⟩ := (blockIndexEquiv n').surjective x
        obtain ⟨⟨jy, sy⟩, rfl⟩ := (blockIndexEquiv n').surjective y
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, sigmaBlockDiag,
          Matrix.of_apply]
        rw [he_inl, he_inl, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        by_cases hxy : jx = jy
        · subst hxy; simp [sigmaBlockDiagEntry]
        · simp [sigmaBlockDiagEntry, hxy]
      · obtain ⟨⟨jx, sx⟩, rfl⟩ := (blockIndexEquiv n').surjective x
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          sigmaBlockDiag, Matrix.of_apply]
        rw [he_inl, he_inr]; simp [sigmaBlockDiagEntry, Fin.castSucc_ne_last]
      · obtain ⟨⟨jy, sy⟩, rfl⟩ := (blockIndexEquiv n').surjective y
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          sigmaBlockDiag, Matrix.of_apply]
        rw [he_inr, he_inl]; simp [sigmaBlockDiagEntry, (Fin.castSucc_ne_last jy).symm]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, sigmaBlockDiag,
          Matrix.of_apply]
        rw [he_inr, he_inr]; simp [sigmaBlockDiagEntry]
    have hdet := congrArg Matrix.det hsub
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
      det_sigmaBlockDiag n'] at hdet
    rw [hdet, Fin.prod_univ_castSucc]

private lemma det_map_ofReal {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    (A.map (fun x : ℝ ↦ (x : ℂ))).det = (A.det : ℂ) := by
  simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]

private lemma sigmaBlockDiag_expToTrig_mul_atEvalMatrix (α : ℝ) {r : ℕ}
    (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ) (z : Fin (multiIndexNorm n) → Circle) :
    sigmaBlockDiag n (fun j ↦ expToTrigBlock (n j)) * atEvalMatrix α n w z =
      (chebyshevMatrix (trigSystem n w) (fun col ↦ branchArg α (z col : ℂ))).map
        (fun x : ℝ ↦ (x : ℂ)) := by
  let θ : Fin (multiIndexNorm n) → ℝ := fun col ↦ branchArg α (z col : ℂ)
  ext row col; obtain ⟨⟨j, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
  rw [Matrix.mul_apply, ← (blockIndexEquiv n).sum_comp, Fintype.sum_sigma]
  have hsingle : (∑ j' : Fin r, ∑ s' : Fin (n j'),
        sigmaBlockDiag n (fun k ↦ expToTrigBlock (n k))
          (blockIndexEquiv n ⟨j, s⟩) (blockIndexEquiv n ⟨j', s'⟩) *
        atEvalMatrix α n w z (blockIndexEquiv n ⟨j', s'⟩) col) =
      ∑ s' : Fin (n j), expToTrigBlock (n j) s s' * expBlockMatrix (n j) (w j) θ s' col := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp only [sigmaBlockDiag, atEvalMatrix_apply, Matrix.of_apply]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [sigmaBlockDiagEntry, ↓reduceDIte]; change expToTrigBlock (n j) s s' * _ = _
      congr 1
      have hzc : z col = Circle.exp (θ col) := (circleExp_branchArg α (z col)).symm
      conv_lhs => rw [hzc, halfPow_circleExp (branchArg_mem_Ico α (z col : ℂ))]
      simp [expBlockMatrix, θ]
    · intro j' _ hj'; refine Finset.sum_eq_zero fun s' _ ↦ ?_
      simp only [sigmaBlockDiag, Matrix.of_apply]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [sigmaBlockDiagEntry, hj'.symm]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  rw [hsingle]
  simpa [Matrix.mul_apply, trigSystem_blockIndexEquiv, chebyshevMatrix, θ] using
    congrArg (fun M ↦ M s col) (expToTrigBlock_mul_expBlockMatrix (n j) (w j) θ)

/-- Explicit row-reduction relation between `\widetilde{W}_n(z)` and the real trigonometric
Chebyshev determinant `W_{|n|}(θ_1, …, θ_{|n|})`: there exists a universal sign `ε : ℤˣ`
(depending only on `n`, independent of `α`, `w`, and `z`) such that
`atEvalDet α n w z = ε * (2i)^{∑_j ⌊n_j / 2⌋} * W_{|n|}(branchArg α z_1, …, branchArg α z_{|n|})`.
-/
theorem atEvalDet_eq_sign_mul_two_mul_I_pow_mul_chebyshevDet (α : ℝ) {r : ℕ}
    (n : Fin r → ℕ) (w : Fin r → ℝ → ℝ) :
    ∃ ε : ℤˣ, ∀ z : Fin (multiIndexNorm n) → Circle,
      atEvalDet α n w z = ((ε : ℤ) : ℂ) * (2 * Complex.I) ^ (∑ j : Fin r, n j / 2) *
        (chebyshevDet (trigSystem n w) (fun col ↦ branchArg α (z col : ℂ)) : ℂ) := by
  choose ε hε using fun j : Fin r ↦ det_expToTrigBlock_eq (n j)
  refine ⟨∏ j : Fin r, ε j, fun z ↦ ?_⟩
  have hmul := congrArg Matrix.det (sigmaBlockDiag_expToTrig_mul_atEvalMatrix α n w z)
  rw [Matrix.det_mul, det_sigmaBlockDiag, det_map_ofReal, ← chebyshevDet_def] at hmul
  have hprod : (∏ j : Fin r, (expToTrigBlock (n j)).det) =
      (((∏ j : Fin r, ε j : ℤˣ) : ℤ) : ℂ) * ((2 * Complex.I)⁻¹) ^ (∑ j : Fin r, n j / 2) := by
    simp_rw [hε, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Units.coe_prod, Int.cast_prod]
  rw [hprod] at hmul
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hinv_pow : ((2 * Complex.I)⁻¹ : ℂ) ^ (∑ j : Fin r, n j / 2) *
      (2 * Complex.I) ^ (∑ j : Fin r, n j / 2) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h2I, one_pow]
  have hunit_sq : ((((∏ j : Fin r, ε j : ℤˣ) : ℤ) : ℂ)) *
      ((((∏ j : Fin r, ε j : ℤˣ) : ℤ) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (∏ j : Fin r, ε j) with h | h <;> simp [h]
  have hc : ((((∏ j : Fin r, ε j : ℤˣ) : ℤ) : ℂ) * (2 * Complex.I) ^ (∑ j : Fin r, n j / 2)) *
      ((((∏ j : Fin r, ε j : ℤˣ) : ℤ) : ℂ) * ((2 * Complex.I)⁻¹) ^ (∑ j : Fin r, n j / 2)) = 1 := by
    calc _ = ((((∏ j : Fin r, ε j : ℤˣ) : ℤ) : ℂ) * (((∏ j : Fin r, ε j : ℤˣ) : ℤ) : ℂ)) *
          (((2 * Complex.I)⁻¹) ^ (∑ j : Fin r, n j / 2) *
            (2 * Complex.I) ^ (∑ j : Fin r, n j / 2)) := by ring
      _ = 1 := by rw [hunit_sq, hinv_pow, one_mul]
  change (atEvalMatrix α n w z).det = _
  calc (atEvalMatrix α n w z).det
      = ((((∏ j : Fin r, ε j : ℤˣ) : ℤ) : ℂ) * (2 * Complex.I) ^ (∑ j : Fin r, n j / 2)) *
          (((((∏ j : Fin r, ε j : ℤˣ) : ℤ) : ℂ) * ((2 * Complex.I)⁻¹) ^ (∑ j : Fin r, n j / 2)) *
            (atEvalMatrix α n w z).det) := by rw [← mul_assoc, hc, one_mul]
    _ = _ := by rw [hmul]

/-! ### Section 4: AT Systems on the Unit Circle and Moment-Determinant Nonvanishing -/

/-- Repaired AT system on the closed arc `Γ = Circle.exp '' Set.Icc α β` (`0 < β - α ≤ 2π`) for
multi-index `n : Fin r → ℕ`: `μ` is a probability measure infinitely supported inside `Γ`, each
`w j` is nonnegative on `[α, β]`, `μs j` has Radon–Nikodym density `w j (branchArg α z)` with
respect to `μ`, and `trigSystem n w` is a Chebyshev system on `[α, β]`. -/
def IsRepairedATSystem (α β : ℝ) {r : ℕ} (μ : Measure Circle) (n : Fin r → ℕ)
    (w : Fin r → ℝ → ℝ) (μs : Fin r → Measure Circle) : Prop :=
  0 < β - α ∧ β - α ≤ 2 * π ∧ IsProbabilityMeasure μ ∧
    μ.support ⊆ Circle.exp '' Set.Icc α β ∧ μ.support.Infinite ∧
    (∀ j : Fin r, ∀ θ ∈ Set.Icc α β, 0 ≤ w j θ) ∧
    (∀ j : Fin r,
      μs j = μ.withDensity (fun z : Circle ↦ ENNReal.ofReal (w j (branchArg α (z : ℂ))))) ∧
    IsChebyshevSystemOn α β (trigSystem n w)

theorem isRepairedATSystem_def (α β : ℝ) {r : ℕ} (μ : Measure Circle) (n : Fin r → ℕ)
    (w : Fin r → ℝ → ℝ) (μs : Fin r → Measure Circle) :
    IsRepairedATSystem α β μ n w μs ↔ 0 < β - α ∧ β - α ≤ 2 * π ∧ IsProbabilityMeasure μ ∧
      μ.support ⊆ Circle.exp '' Set.Icc α β ∧ μ.support.Infinite ∧
      (∀ j : Fin r, ∀ θ ∈ Set.Icc α β, 0 ≤ w j θ) ∧
      (∀ j : Fin r,
        μs j = μ.withDensity (fun z : Circle ↦ ENNReal.ofReal (w j (branchArg α (z : ℂ))))) ∧
      IsChebyshevSystemOn α β (trigSystem n w) := Iff.rfl

/-- Literal AT system predicate using `literalTrigSystem n w` (with `{1}` in each odd block). -/
def IsLiteralATSystem (α β : ℝ) {r : ℕ} (μ : Measure Circle) (n : Fin r → ℕ)
    (w : Fin r → ℝ → ℝ) (μs : Fin r → Measure Circle) : Prop :=
  0 < β - α ∧ β - α ≤ 2 * π ∧ IsProbabilityMeasure μ ∧
    μ.support ⊆ Circle.exp '' Set.Icc α β ∧ μ.support.Infinite ∧
    (∀ j : Fin r, ∀ θ ∈ Set.Icc α β, 0 ≤ w j θ) ∧
    (∀ j : Fin r,
      μs j = μ.withDensity (fun z : Circle ↦ ENNReal.ofReal (w j (branchArg α (z : ℂ))))) ∧
    IsChebyshevSystemOn α β (literalTrigSystem n w)

theorem isLiteralATSystem_def (α β : ℝ) {r : ℕ} (μ : Measure Circle) (n : Fin r → ℕ)
    (w : Fin r → ℝ → ℝ) (μs : Fin r → Measure Circle) :
    IsLiteralATSystem α β μ n w μs ↔ 0 < β - α ∧ β - α ≤ 2 * π ∧ IsProbabilityMeasure μ ∧
      μ.support ⊆ Circle.exp '' Set.Icc α β ∧ μ.support.Infinite ∧
      (∀ j : Fin r, ∀ θ ∈ Set.Icc α β, 0 ≤ w j θ) ∧
      (∀ j : Fin r,
        μs j = μ.withDensity (fun z : Circle ↦ ENNReal.ofReal (w j (branchArg α (z : ℂ))))) ∧
      IsChebyshevSystemOn α β (literalTrigSystem n w) := Iff.rfl

/-- When every odd block has constant unit weight on `[α, β]`, `IsLiteralATSystem` implies
`IsRepairedATSystem`. -/
theorem IsLiteralATSystem.to_isRepairedATSystem {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsLiteralATSystem α β μ n w μs)
    (hodd : ∀ j : Fin r, ¬ Even (n j) → ∀ θ ∈ Set.Icc α β, w j θ = 1) :
    IsRepairedATSystem α β μ n w μs := by
  rcases h with ⟨hpos, hle, hprob, hsupp, hinf, hw_nn, hμs, hcheb⟩
  have heq_on : ∀ row : Fin (multiIndexNorm n),
      Set.EqOn (literalTrigSystem n w row) (trigSystem n w row) (Set.Icc α β) := by
    intro row θ hθ
    obtain ⟨⟨j, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
    simp only [literalTrigSystem_blockIndexEquiv, trigSystem_blockIndexEquiv,
      literalTrigBlock, trigBlock]
    by_cases hev : Even (n j)
    · simp [hev]
    · by_cases hs : (s : ℕ) = 0 <;> simp [hev, hs, hodd j hev θ hθ]
  refine ⟨hpos, hle, hprob, hsupp, hinf, hw_nn, hμs, hcheb.1,
    fun row ↦ (hcheb.2.1 row).congr fun θ hθ ↦ (heq_on row hθ).symm, fun x hxIcc hxinj ↦ ?_⟩
  have hmat : chebyshevMatrix (trigSystem n w) x = chebyshevMatrix (literalTrigSystem n w) x :=
    Matrix.ext fun row col ↦ (heq_on row (hxIcc col)).symm
  rw [chebyshevDet_def, hmat, ← chebyshevDet_def]
  exact hcheb.2.2 x hxIcc hxinj

/-- For every active block (`0 < n j`), the Chebyshev property of `trigSystem n w` automatically
forces continuity of the weight `w j` on `Set.Icc α β`. -/
theorem IsRepairedATSystem.continuousOn_weight {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsRepairedATSystem α β μ n w μs) {j : Fin r} (hj : 0 < n j) :
    ContinuousOn (w j) (Set.Icc α β) := by
  have hcheb := h.2.2.2.2.2.2.2.2.1
  by_cases hev : Even (n j)
  · have h2 : 2 ≤ n j := by obtain ⟨q, hq⟩ := hev; omega
    let s₀ : Fin (n j) := ⟨0, by omega⟩; let s₁ : Fin (n j) := ⟨1, by omega⟩
    have hc : ContinuousOn (fun θ : ℝ ↦ Real.cos ((2 * ((1 : ℕ) : ℝ) - 1) / 2 * θ)) (Set.Icc α β) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have hs : ContinuousOn (fun θ : ℝ ↦ Real.sin ((2 * ((1 : ℕ) : ℝ) - 1) / 2 * θ)) (Set.Icc α β) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    refine (((hcheb (blockIndexEquiv n ⟨j, s₀⟩)).mul hc).add
      ((hcheb (blockIndexEquiv n ⟨j, s₁⟩)).mul hs)).congr fun θ _ ↦ ?_
    change w j θ = trigSystem n w (blockIndexEquiv n ⟨j, s₀⟩) θ * _ +
      trigSystem n w (blockIndexEquiv n ⟨j, s₁⟩) θ * _
    rw [trigSystem_blockIndexEquiv, trigSystem_blockIndexEquiv]
    have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
    have h0 : trigBlock (n j) (w j) s₀ θ = w j θ * Real.cos ((2 * ((1 : ℕ) : ℝ) - 1) / 2 * θ) := by
      simp [trigBlock, hev, s₀, he0]
    have h1 : trigBlock (n j) (w j) s₁ θ = w j θ * Real.sin ((2 * ((1 : ℕ) : ℝ) - 1) / 2 * θ) := by
      simp [trigBlock, hev, s₁, Nat.not_even_one]
    rw [h0, h1]
    calc w j θ = w j θ * (Real.cos ((2 * ((1 : ℕ) : ℝ) - 1) / 2 * θ) ^ 2 +
            Real.sin ((2 * ((1 : ℕ) : ℝ) - 1) / 2 * θ) ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = _ := by ring
  · refine (hcheb (blockIndexEquiv n ⟨j, ⟨0, hj⟩⟩)).congr fun θ _ ↦ ?_
    simp [trigSystem_blockIndexEquiv, trigBlock, hev]

private lemma branchArg_mem_Icc_of_mem_arc {α β : ℝ} (hspan : β - α ≤ 2 * π)
    {z : Circle} (hz : z ∈ Circle.exp '' Set.Icc α β) :
    branchArg α (z : ℂ) ∈ Set.Icc α β := by
  rcases lt_or_eq_of_le hspan with hlt | heq
  · rcases hz with ⟨θ, hθ, rfl⟩; rwa [branchArg_circleExp ⟨hθ.1, by linarith [hθ.2]⟩]
  · have hmem := branchArg_mem_Ico α (z : ℂ); exact ⟨hmem.1, by linarith [hmem.2]⟩

private lemma measure_compl_arc_eq_zero {α β : ℝ} {μ : Measure Circle}
    (hsupp : μ.support ⊆ Circle.exp '' Set.Icc α β) :
    μ (Circle.exp '' Set.Icc α β)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr hsupp) Measure.measure_compl_support

private lemma ae_branchArg_mem_Icc {α β : ℝ} {μ : Measure Circle}
    (hspan : β - α ≤ 2 * π) (hsupp : μ.support ⊆ Circle.exp '' Set.Icc α β) :
    ∀ᵐ z : Circle ∂μ, branchArg α (z : ℂ) ∈ Set.Icc α β := by
  filter_upwards [(mem_ae_iff).mpr (measure_compl_arc_eq_zero hsupp)] with z hz
    using branchArg_mem_Icc_of_mem_arc hspan hz

private lemma clampedWeight_measurable_circle (α β : ℝ) (hab : α ≤ β) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β)) :
    Measurable (fun z : Circle ↦ f (max α (min (branchArg α (z : ℂ)) β))) := by
  have hclamp : Continuous (fun θ : ℝ ↦ max α (min θ β)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hcont : Continuous (fun θ : ℝ ↦ f (max α (min θ β))) :=
    hf.comp_continuous hclamp fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  exact hcont.measurable.comp ((measurable_branchArg α).comp measurable_circle_coe)

private lemma weight_ae_eq_clamped {α β : ℝ} {μ : Measure Circle}
    (hspan : β - α ≤ 2 * π) (hsupp : μ.support ⊆ Circle.exp '' Set.Icc α β) (f : ℝ → ℝ) :
    (fun z : Circle ↦ f (branchArg α (z : ℂ))) =ᵐ[μ]
      fun z : Circle ↦ f (max α (min (branchArg α (z : ℂ)) β)) := by
  filter_upwards [ae_branchArg_mem_Icc hspan hsupp] with z ⟨h1, h2⟩
  change f (branchArg α (z : ℂ)) = f (max α (min (branchArg α (z : ℂ)) β))
  rw [min_eq_left h2, max_eq_right h1]

private lemma integrable_weight_mul_bounded {α β : ℝ} {μ : Measure Circle} [IsFiniteMeasure μ]
    (hab : α ≤ β) (hspan : β - α ≤ 2 * π) (hsupp : μ.support ⊆ Circle.exp '' Set.Icc α β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc α β))
    {g : Circle → ℂ} (hg : Measurable g) (hg_bdd : ∀ z : Circle, ‖g z‖ ≤ 1) :
    Integrable (fun z : Circle ↦ (f (branchArg α (z : ℂ)) : ℂ) * g z) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let fc : Circle → ℝ := fun z ↦ f (max α (min (branchArg α (z : ℂ)) β))
  have hfc_meas : Measurable fc := clampedWeight_measurable_circle α β hab hf
  have hint_clamped : Integrable (fun z : Circle ↦ (fc z : ℂ) * g z) μ := by
    refine Integrable.of_bound
      (((Complex.measurable_ofReal.comp hfc_meas).mul hg).aestronglyMeasurable) (max C 0)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hmem : max α (min (branchArg α (z : ℂ)) β) ∈ Set.Icc α β :=
      ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hfz : ‖(fc z : ℂ)‖ ≤ max C 0 := by
      rw [Complex.norm_real]; exact (hC _ hmem).trans (le_max_left C 0)
    calc ‖(fc z : ℂ) * g z‖ = ‖(fc z : ℂ)‖ * ‖g z‖ := norm_mul _ _
      _ ≤ max C 0 * 1 := mul_le_mul hfz (hg_bdd z) (norm_nonneg _) (le_max_right C 0)
      _ = max C 0 := mul_one _
  refine hint_clamped.congr ?_
  filter_upwards [weight_ae_eq_clamped hspan hsupp f] with z hz
  exact congrArg (fun x : ℝ ↦ (x : ℂ) * g z) hz.symm

/-- Every active component measure `μs j` (`0 < n j`) of a repaired AT system is a finite Borel
measure on `Circle`. -/
theorem IsRepairedATSystem.isFiniteMeasure_of_pos {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsRepairedATSystem α β μ n w μs) {j : Fin r} (hj : 0 < n j) :
    IsFiniteMeasure (μs j) := by
  have hprob : IsProbabilityMeasure μ := h.2.2.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.continuousOn_weight hj)
  rw [h.2.2.2.2.2.2.1 j]; refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : (fun z : Circle ↦ ENNReal.ofReal (w j (branchArg α (z : ℂ)))) ≤ᵐ[μ]
      fun _ : Circle ↦ ENNReal.ofReal (max C 0) := by
    filter_upwards [ae_branchArg_mem_Icc h.2.1 h.2.2.2.1] with z hz
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hC _ hz).trans (le_max_left C 0)))
  exact (lintegral_mono_ae hle).trans_lt <| by
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

private lemma momentBlock_apply_atSystem {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsRepairedATSystem α β μ n w μs) (j : Fin r) (s : Fin (n j))
    (col : Fin (multiIndexNorm n)) :
    momentBlock α μs n j s col =
      ∫ z : Circle, ((w j (branchArg α (z : ℂ)) : ℂ) *
          halfPow α (z : ℂ) (((n j : ℤ) - 1) - 2 * (s : ℤ))) *
        halfPow α (z : ℂ) (-((multiIndexNorm n : ℤ) - 1) + 2 * (col : ℤ)) ∂μ := by
  have hprob : IsProbabilityMeasure μ := h.2.2.1
  have hcont := h.continuousOn_weight (Nat.zero_lt_of_lt s.isLt)
  let d : Circle → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (w j (branchArg α (z : ℂ)))
  have hd_aemeas : AEMeasurable d μ := by
    refine (ENNReal.measurable_ofReal.comp
      (clampedWeight_measurable_circle α β (by linarith [h.1]) hcont)).aemeasurable.congr ?_
    filter_upwards [weight_ae_eq_clamped h.2.1 h.2.2.2.1 (w j)] with z hz
    exact congrArg ENNReal.ofReal hz.symm
  rw [momentBlock_apply_odd_form, h.2.2.2.2.2.2.1 j,
    integral_withDensity_eq_integral_toReal_smul₀ hd_aemeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_branchArg_mem_Icc h.2.1 h.2.2.2.1] with z hz
  simp only [d, ENNReal.toReal_ofReal (h.2.2.2.2.2.1 j _ hz), Complex.real_smul]; ring

private lemma andreief_atSystem {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsRepairedATSystem α β μ n w μs) :
    Integrable (fun z : Fin (multiIndexNorm n) → Circle ↦
      centeredVandermonde (branchSqrt α) (multiIndexNorm n) (fun k ↦ (z k : ℂ)) *
        atEvalDet α n w z) (Measure.pi fun _ : Fin (multiIndexNorm n) ↦ μ) ∧
    (momentMatrix α μs n).det = ((multiIndexNorm n).factorial : ℂ)⁻¹ *
      ∫ z : Fin (multiIndexNorm n) → Circle,
        centeredVandermonde (branchSqrt α) (multiIndexNorm n) (fun k ↦ (z k : ℂ)) *
          atEvalDet α n w z ∂(Measure.pi fun _ : Fin (multiIndexNorm n) ↦ μ) := by
  let N := multiIndexNorm n
  have hprob : IsProbabilityMeasure μ := h.2.2.1
  let f : Fin N → Circle → ℂ := fun row z ↦
    let p := (blockIndexEquiv n).symm row
    (w p.1 (branchArg α (z : ℂ)) : ℂ) * halfPow α (z : ℂ) (((n p.1 : ℤ) - 1) - 2 * (p.2 : ℤ))
  let g : Fin N → Circle → ℂ := fun col z ↦ halfPow α (z : ℂ) (-((N : ℤ) - 1) + 2 * (col : ℤ))
  have hfg : ∀ (row col : Fin N), Integrable (fun z : Circle ↦ f row z * g col z) μ := by
    intro row col; let p := (blockIndexEquiv n).symm row
    have hg_meas : Measurable (fun z : Circle ↦
        halfPow α (z : ℂ) (((n p.1 : ℤ) - 1) - 2 * (p.2 : ℤ)) * g col z) :=
      ((measurable_halfPow α _).comp measurable_circle_coe).mul
        ((measurable_halfPow α _).comp measurable_circle_coe)
    exact (integrable_weight_mul_bounded (by linarith [h.1]) h.2.1 h.2.2.2.1
      (h.continuousOn_weight (Nat.zero_lt_of_lt p.2.isLt)) hg_meas fun z ↦ by
        rw [norm_mul, norm_halfPow_circle, norm_halfPow_circle, mul_one]).congr
      (Filter.Eventually.of_forall fun z ↦ by
        change (w p.1 (branchArg α (z : ℂ)) : ℂ) * _ = f row z * g col z; dsimp [f, p]; ring)
  have hpoint : ∀ z : Fin N → Circle,
      (blockStackMatrix (le_rfl : N ≤ N) (Matrix.of fun k col : Fin N ↦ g col (z k)) 0).det *
          (Matrix.of fun row k : Fin N ↦ f row (z k)).det =
        centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ)) * atEvalDet α n w z := fun z ↦ by
    have hV : (blockStackMatrix (le_rfl : N ≤ N)
        (Matrix.of fun k col : Fin N ↦ g col (z k)) 0).det =
        centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ)) := by
      rw [centeredVandermonde_def]; congr 1; ext k col
      rw [blockStackMatrix_apply_of_lt le_rfl _ _ k.isLt col]; rfl
    rw [hV]; rfl
  have hM : momentMatrix α μs n = blockStackMatrix (le_rfl : N ≤ N)
      (Matrix.of fun row col : Fin N ↦ ∫ z : Circle, f row z * g col z ∂μ) 0 := by
    ext row col
    rw [blockStackMatrix_apply_of_lt le_rfl _ _ row.isLt col, Matrix.of_apply, momentMatrix_apply]
    exact momentBlock_apply_atSystem h _ _ col
  refine ⟨(integrable_det_blockStackMatrix_mul_det le_rfl hfg 0).congr
    (Filter.Eventually.of_forall hpoint), ?_⟩
  rw [hM, det_blockStackMatrix_integral_eq le_rfl hfg 0]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall hpoint))

private lemma chebyshev_mul_vandermonde_eq_sorted_real (α : ℝ) {N : ℕ}
    (u : Fin N → ℝ → ℝ) (z : Fin N → Circle) :
    (chebyshevDet u (fun k ↦ branchArg α (z k : ℂ)) : ℂ) *
        ((Complex.I ^ (N * (N - 1) / 2))⁻¹ *
          centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ))) =
      ((let θ := fun k : Fin N ↦ branchArg α (z k : ℂ); let σ := Tuple.sort θ
        chebyshevDet u (θ ∘ σ) *
          ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, ‖(z (σ k) : ℂ) - (z (σ j) : ℂ)‖ : ℝ) : ℂ) := by
  let θ : Fin N → ℝ := fun k ↦ branchArg α (z k : ℂ); let σ : Equiv.Perm (Fin N) := Tuple.sort θ
  have hW := chebyshevDet_comp_perm u θ σ
  have hV := centeredVandermonde_comp_perm (branchSqrt α) N (fun k ↦ (z k : ℂ)) σ
  have hsign_sq : (((Equiv.Perm.sign σ : ℤ) : ℂ)) * (((Equiv.Perm.sign σ : ℤ) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hz_exp : ∀ j : Fin N, ((z ∘ σ) j : ℂ) = Complex.exp (Complex.I * ((θ ∘ σ) j : ℂ)) := by
    intro j; have hc := congrArg (fun w : Circle ↦ (w : ℂ)) (circleExp_branchArg α (z (σ j)))
    change (z (σ j) : ℂ) = _; rw [← hc, Circle.coe_exp, mul_comm]; rfl
  have hs_exp : ∀ j : Fin N,
      branchSqrt α ((z ∘ σ) j : ℂ) = Complex.exp (Complex.I * ((θ ∘ σ) j : ℂ) / 2) :=
    fun j ↦ by simp [branchSqrt_def, θ]
  have hspan : ∀ j k : Fin N, j < k → (θ ∘ σ) k - (θ ∘ σ) j ≤ 2 * π := fun j k _ ↦ by
    have hj := branchArg_mem_Ico α (z (σ j) : ℂ); have hk := branchArg_mem_Ico α (z (σ k) : ℂ)
    change θ (σ k) - θ (σ j) ≤ 2 * π; linarith [hj.1, hk.2]
  have hV_norm := centeredVandermonde_eq_norm_sub_prod (branchSqrt α) N
    (fun j ↦ ((z ∘ σ) j : ℂ)) (θ ∘ σ) hz_exp hs_exp (Tuple.monotone_sort θ) hspan
  have hI_ne : (Complex.I : ℂ) ^ (N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hperm_inv :
      (chebyshevDet u θ : ℂ) * centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ)) =
        (chebyshevDet u (θ ∘ σ) : ℂ) *
          centeredVandermonde (branchSqrt α) N (fun j ↦ ((z ∘ σ) j : ℂ)) := by
    rw [hW, Complex.ofReal_mul, Complex.ofReal_intCast]
    change _ = (((Equiv.Perm.sign σ : ℤ) : ℂ) * (chebyshevDet u θ : ℂ)) *
      centeredVandermonde (branchSqrt α) N ((fun k ↦ (z k : ℂ)) ∘ σ)
    rw [hV]
    calc (chebyshevDet u θ : ℂ) * centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ))
        = ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ))) *
            ((chebyshevDet u θ : ℂ) *
              centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ))) := by rw [hsign_sq, one_mul]
      _ = _ := by ring
  calc (chebyshevDet u θ : ℂ) *
        ((Complex.I ^ (N * (N - 1) / 2))⁻¹ *
          centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ)))
      = (Complex.I ^ (N * (N - 1) / 2))⁻¹ *
          ((chebyshevDet u (θ ∘ σ) : ℂ) *
            centeredVandermonde (branchSqrt α) N (fun j ↦ ((z ∘ σ) j : ℂ))) := by
        rw [← hperm_inv]; ring
    _ = ((Complex.I ^ (N * (N - 1) / 2))⁻¹ * Complex.I ^ (N * (N - 1) / 2)) *
          ((chebyshevDet u (θ ∘ σ) : ℂ) *
            ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (‖((z ∘ σ) k : ℂ) - ((z ∘ σ) j : ℂ)‖ : ℂ)) := by
        rw [hV_norm]; ring
    _ = _ := by rw [inv_mul_cancel₀ hI_ne, one_mul]; push_cast; rfl

private lemma exists_disjoint_support_balls {μ : Measure Circle} (hinf : μ.support.Infinite)
    (N : ℕ) :
    ∃ (p : Fin N → Circle) (rad : ℝ),
      0 < rad ∧ (∀ k : Fin N, p k ∈ μ.support) ∧
      Pairwise (fun j k : Fin N ↦ Disjoint (Metric.ball (p j) rad) (Metric.ball (p k) rad)) := by
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq N
  let e : Fin N ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  let p : Fin N → Circle := fun k ↦ (e k : Circle)
  have hp_inj : Function.Injective p := fun j k hjk ↦ e.injective (Subtype.ext hjk)
  have hp_mem : ∀ k : Fin N, p k ∈ μ.support := fun k ↦ hs_sub (e k).2
  by_cases hN : (Finset.offDiag (Finset.univ : Finset (Fin N))).Nonempty
  · let rad : ℝ :=
      ((Finset.offDiag (Finset.univ : Finset (Fin N))).inf' hN
        (fun jk ↦ dist (p jk.1) (p jk.2))) / 2
    have hrad_pos : 0 < rad :=
      half_pos ((Finset.lt_inf'_iff _).mpr fun jk hjk ↦
        dist_pos.mpr (hp_inj.ne (Finset.mem_offDiag.mp hjk).2.2))
    refine ⟨p, rad, hrad_pos, hp_mem, fun j k hjk ↦ Metric.ball_disjoint_ball ?_⟩
    have hi := Finset.inf'_le (fun jk : Fin N × Fin N ↦ dist (p jk.1) (p jk.2))
      (by simp [hjk] : (j, k) ∈ Finset.offDiag Finset.univ)
    dsimp only [rad]; linarith
  · exact ⟨p, 1, zero_lt_one, hp_mem, fun j k hjk ↦ (hN ⟨(j, k), by simp [hjk]⟩).elim⟩

/-- Moment-matrix nonsingularity for AT systems on the unit circle: if `(μ, n, w, μs)` is a
repaired AT system on the arc `Circle.exp '' Set.Icc α β`, then `(momentMatrix α μs n).det ≠ 0`. -/
theorem det_momentMatrix_ne_zero_of_isRepairedATSystem {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsRepairedATSystem α β μ n w μs) :
    (momentMatrix α μs n).det ≠ 0 := by
  let N := multiIndexNorm n
  have hprob : IsProbabilityMeasure μ := h.2.2.1
  obtain ⟨hint_complex, hdet_eq⟩ := andreief_atSystem h
  rw [hdet_eq]
  obtain ⟨ε_mat, hε_mat⟩ := atEvalDet_eq_sign_mul_two_mul_I_pow_mul_chebyshevDet α n w
  let C_pow : ℂ := ((ε_mat : ℤ) : ℂ) * (2 * Complex.I) ^ (∑ j : Fin r, n j / 2) *
    Complex.I ^ (N * (N - 1) / 2)
  have hI_ne : (Complex.I : ℂ) ^ (N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hC_pow_ne : C_pow ≠ 0 := by
    have hε_ne : ((ε_mat : ℤ) : ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or ε_mat with h1 | h1 <;> simp [h1]
    exact mul_ne_zero
      (mul_ne_zero hε_ne (pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero))) hI_ne
  let Φ : (Fin N → Circle) → ℝ := fun z ↦
    let θ := fun k : Fin N ↦ branchArg α (z k : ℂ)
    let σ := Tuple.sort θ
    chebyshevDet (trigSystem n w) (θ ∘ σ) *
      ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, ‖(z (σ k) : ℂ) - (z (σ j) : ℂ)‖
  have hintegrand : ∀ z : Fin N → Circle,
      centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ)) * atEvalDet α n w z =
        C_pow * (Φ z : ℂ) := by
    intro z
    rw [hε_mat z, ← chebyshev_mul_vandermonde_eq_sorted_real α (trigSystem n w) z]
    dsimp only [C_pow]
    calc centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ)) *
          (((ε_mat : ℤ) : ℂ) * (2 * Complex.I) ^ (∑ j : Fin r, n j / 2) *
            (chebyshevDet (trigSystem n w) (fun col ↦ branchArg α (z col : ℂ)) : ℂ))
        = (((ε_mat : ℤ) : ℂ) * (2 * Complex.I) ^ (∑ j : Fin r, n j / 2)) *
            (Complex.I ^ (N * (N - 1) / 2) * (Complex.I ^ (N * (N - 1) / 2))⁻¹) *
            ((chebyshevDet (trigSystem n w) (fun col ↦ branchArg α (z col : ℂ)) : ℂ) *
              centeredVandermonde (branchSqrt α) N (fun k ↦ (z k : ℂ))) := by
          rw [mul_inv_cancel₀ hI_ne, mul_one]; ring
      _ = _ := by ring
  let ν : Measure (Fin N → Circle) := Measure.pi fun _ : Fin N ↦ μ
  have hint_Φc : Integrable (fun z : Fin N → Circle ↦ (Φ z : ℂ)) ν := by
    have h1 : Integrable (fun z : Fin N → Circle ↦ C_pow⁻¹ * (C_pow * (Φ z : ℂ))) ν :=
      (hint_complex.const_mul C_pow⁻¹).congr
        (Filter.Eventually.of_forall fun z ↦ congrArg (C_pow⁻¹ * ·) (hintegrand z))
    exact h1.congr (Filter.Eventually.of_forall fun z ↦ by
      change C_pow⁻¹ * (C_pow * (Φ z : ℂ)) = (Φ z : ℂ)
      rw [← mul_assoc, inv_mul_cancel₀ hC_pow_ne, one_mul])
  have hint_Φ : Integrable Φ ν := Complex.reCLM.integrable_comp hint_Φc
  rw [integral_congr_ae (Filter.Eventually.of_forall hintegrand), integral_const_mul]
  refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))
    (mul_ne_zero hC_pow_ne fun hzero_c ↦ ?_)
  have hzero : ∫ z : Fin N → Circle, Φ z ∂ν = 0 := by
    have hre := Complex.reCLM.integral_comp_comm hint_Φc
    change (∫ z : Fin N → Circle, (Φ z : ℂ) ∂ν) = 0 at hzero_c
    rw [hzero_c, map_zero] at hre; simpa using hre
  obtain ⟨ε_sign, hε_ne, hε_pos⟩ : ∃ ε_sign : ℝ, ε_sign ≠ 0 ∧
      ∀ x : Fin N → ℝ, (∀ j : Fin N, x j ∈ Set.Icc α β) → StrictMono x →
        0 < ε_sign * chebyshevDet (trigSystem n w) x := by
    rcases h.2.2.2.2.2.2.2.strict_sign_dichotomy with hpos | hneg
    · exact ⟨1, one_ne_zero, fun x hx hxm ↦ by simpa using hpos x hx hxm⟩
    · exact ⟨-1, by norm_num, fun x hx hxm ↦ by have hn := hneg x hx hxm; linarith⟩
  have hθ_inj_of_inj : ∀ {z : Fin N → Circle}, Function.Injective z →
      let θ := fun k : Fin N ↦ branchArg α (z k : ℂ)
      Function.Injective (θ ∘ Tuple.sort θ) := by
    intro z hinj θ a b hab_eq; refine (Tuple.sort θ).injective (hinj ?_)
    rw [← circleExp_branchArg α (z (Tuple.sort θ a)), ← circleExp_branchArg α (z (Tuple.sort θ b))]
    exact congrArg Circle.exp hab_eq
  have hae_arc : ∀ᵐ z : Fin N → Circle ∂ν, ∀ k : Fin N, branchArg α (z k : ℂ) ∈ Set.Icc α β :=
    ae_all_iff.mpr fun k ↦
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) k).quasiMeasurePreserving).ae
        (ae_branchArg_mem_Icc h.2.1 h.2.2.2.1)
  have hae_nonneg : 0 ≤ᵐ[ν] fun z : Fin N → Circle ↦ ε_sign * Φ z := by
    filter_upwards [hae_arc] with z hz; change 0 ≤ ε_sign * Φ z
    let θ := fun k : Fin N ↦ branchArg α (z k : ℂ); let σ := Tuple.sort θ
    by_cases hinj : Function.Injective z
    · have hw_pos := hε_pos (θ ∘ σ) (fun k ↦ hz (σ k))
        ((Tuple.monotone_sort θ).strictMono_of_injective (hθ_inj_of_inj hinj))
      change 0 ≤ ε_sign * (chebyshevDet (trigSystem n w) (θ ∘ σ) * _); rw [← mul_assoc]
      exact mul_nonneg hw_pos.le
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
      have hσ_ne : σ.symm a ≠ σ.symm b := fun heq ↦ hab_ne (σ.symm.injective heq)
      have hprod_zero :
          (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, ‖(z (σ k) : ℂ) - (z (σ j) : ℂ)‖) = 0 := by
        rcases lt_trichotomy (σ.symm a) (σ.symm b) with hlt | heq | hgt
        · exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm a))
            (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hab_eq]))
        · exact (hσ_ne heq).elim
        · exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm b))
            (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by simp [hab_eq]))
      change 0 ≤ ε_sign * (chebyshevDet (trigSystem n w) (θ ∘ σ) * _)
      rw [hprod_zero, mul_zero, mul_zero]
  obtain ⟨p, rad, hrad_pos, hp_supp, hp_disj⟩ := exists_disjoint_support_balls h.2.2.2.2.1 N
  let Γ : Set Circle := Circle.exp '' Set.Icc α β
  let B : Set (Fin N → Circle) := Set.pi Set.univ fun k : Fin N ↦ Metric.ball (p k) rad ∩ Γ
  have hB_pos : 0 < ν B := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _; rw [← pos_iff_ne_zero]
    have hball_pos : 0 < μ (Metric.ball (p k) rad) :=
      (Measure.mem_support_iff_forall (p k)).mp (hp_supp k) _ (Metric.ball_mem_nhds (p k) hrad_pos)
    have hdiff_null : μ (Metric.ball (p k) rad \ Γ) = 0 :=
      measure_mono_null (fun _ hz ↦ hz.2) (measure_compl_arc_eq_zero h.2.2.2.1)
    have hle : μ (Metric.ball (p k) rad) ≤
        μ (Metric.ball (p k) rad ∩ Γ) + μ (Metric.ball (p k) rad \ Γ) := by
      conv_lhs => rw [(Set.inter_union_sdiff (Metric.ball (p k) rad) Γ).symm]
      exact measure_union_le _ _
    rw [hdiff_null, add_zero] at hle; exact hball_pos.trans_le hle
  have hB_sub : B ⊆ Function.support (fun z : Fin N → Circle ↦ ε_sign * Φ z) := by
    intro z hzB; rw [Function.mem_support]
    have hz_ball : ∀ k : Fin N, z k ∈ Metric.ball (p k) rad := fun k ↦ (hzB k trivial).1
    have hz_arc : ∀ k : Fin N, branchArg α (z k : ℂ) ∈ Set.Icc α β :=
      fun k ↦ branchArg_mem_Icc_of_mem_arc h.2.1 (hzB k trivial).2
    have hinj : Function.Injective z := fun j k hjk ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hp_disj hne) (hz_ball j) (hjk ▸ hz_ball k)
    let θ := fun k : Fin N ↦ branchArg α (z k : ℂ); let σ := Tuple.sort θ
    have hw_ne := h.2.2.2.2.2.2.2.2.2 (θ ∘ σ) (fun k ↦ hz_arc (σ k)) (hθ_inj_of_inj hinj)
    have hprod_ne : (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, ‖(z (σ k) : ℂ) - (z (σ j) : ℂ)‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun hc ↦
          σ.injective.ne (Finset.mem_Ioi.mp hk).ne' (hinj (Subtype.ext hc)))
    exact mul_ne_zero hε_ne (mul_ne_zero hw_ne hprod_ne)
  have hint_pos : 0 < ∫ z : Fin N → Circle, ε_sign * Φ z ∂ν :=
    (integral_pos_iff_support_of_nonneg_ae hae_nonneg (hint_Φ.const_mul ε_sign)).mpr
      (hB_pos.trans_le (measure_mono hB_sub))
  rw [integral_const_mul, hzero, mul_zero] at hint_pos; exact lt_irrefl 0 hint_pos

/-- Every multi-index `n` satisfying the repaired AT system property on `[α, β]` is `φ`-normal
with respect to branch cut `α` and component measures `μs`. -/
theorem isPhiNormal_of_isRepairedATSystem {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsRepairedATSystem α β μ n w μs) :
    IsPhiNormal α μs n := by
  let μs' : Fin r → Measure Circle := fun j ↦ if 0 < n j then μs j else 0
  have hfin : ∀ j : Fin r, IsFiniteMeasure (μs' j) := fun j ↦ by
    dsimp [μs']; split_ifs with hj
    · exact h.isFiniteMeasure_of_pos hj
    · infer_instance
  have hmonic : ∀ φ : ℂ → ℂ, IsMonicPhi α μs n φ ↔ IsMonicPhi α μs' n φ := fun φ ↦ by
    simp only [isMonicPhi_def]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun s ↦ ?_
    simp [μs', Nat.zero_lt_of_lt s.isLt]
  have hmat : momentMatrix α μs' n = momentMatrix α μs n := by
    ext row col; obtain ⟨⟨j, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
    simp [momentBlock_apply, μs', Nat.zero_lt_of_lt s.isLt]
  have hnorm' : IsPhiNormal α μs' n :=
    (@isPhiNormal_iff_det_momentMatrix_ne_zero α r μs' hfin n).mpr
      (hmat ▸ det_momentMatrix_ne_zero_of_isRepairedATSystem h)
  rw [isPhiNormal_def] at hnorm' ⊢
  simpa only [hmonic] using hnorm'

/-- Corollary for `IsLiteralATSystem`: whenever every odd block `n j` has constant unit weight on
`[α, β]` (in particular, whenever all `n j` are even), `(momentMatrix α μs n).det ≠ 0`. -/
theorem det_momentMatrix_ne_zero_of_isLiteralATSystem {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsLiteralATSystem α β μ n w μs)
    (hodd : ∀ j : Fin r, ¬ Even (n j) → ∀ θ ∈ Set.Icc α β, w j θ = 1) :
    (momentMatrix α μs n).det ≠ 0 :=
  det_momentMatrix_ne_zero_of_isRepairedATSystem (h.to_isRepairedATSystem hodd)

/-- Corollary for `IsLiteralATSystem`: whenever every odd block `n j` has constant unit weight on
`[α, β]` (in particular, whenever all `n j` are even), `n` is `φ`-normal. -/
theorem isPhiNormal_of_isLiteralATSystem {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsLiteralATSystem α β μ n w μs)
    (hodd : ∀ j : Fin r, ¬ Even (n j) → ∀ θ ∈ Set.Icc α β, w j θ = 1) :
    IsPhiNormal α μs n :=
  isPhiNormal_of_isRepairedATSystem (h.to_isRepairedATSystem hodd)

/-! ### Section 5: Concrete Semicircle AT Witness and Literal Odd-Block Counterexample -/

/-- Normalized arc-length probability measure `(1 / π) dθ` pushed forward from `[0, π]` to the
upper semicircle of `Circle`. -/
def upperSemicircleMeasure : Measure Circle :=
  Measure.map Circle.exp ((ENNReal.ofReal π⁻¹) • volume.restrict (Set.Icc (0 : ℝ) π))

theorem upperSemicircleMeasure_def :
    upperSemicircleMeasure =
      Measure.map Circle.exp ((ENNReal.ofReal π⁻¹) • volume.restrict (Set.Icc (0 : ℝ) π)) := rfl

/-- `upperSemicircleMeasure` is a probability measure on `Circle`. -/
instance instIsProbabilityMeasureUpperSemicircleMeasure :
    IsProbabilityMeasure upperSemicircleMeasure := by
  refine ⟨?_⟩
  rw [upperSemicircleMeasure, Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]

/-- The support of `upperSemicircleMeasure` is contained in `Circle.exp '' Set.Icc 0 π`. -/
theorem support_upperSemicircleMeasure_subset :
    upperSemicircleMeasure.support ⊆ Circle.exp '' Set.Icc (0 : ℝ) π := by
  have hclosed : IsClosed (Circle.exp '' Set.Icc (0 : ℝ) π) :=
    (isCompact_Icc.image Circle.exp.continuous).isClosed
  have hm := hclosed.isOpen_compl.measurableSet.preimage Circle.exp.continuous.measurable
  refine Measure.support_subset_of_isClosed hclosed ?_
  rw [mem_ae_iff, upperSemicircleMeasure,
    Measure.map_apply Circle.exp.continuous.measurable hclosed.isOpen_compl.measurableSet,
    smul_apply, Measure.restrict_apply hm]
  have hempty : Circle.exp ⁻¹' (Circle.exp '' Set.Icc (0 : ℝ) π)ᶜ ∩ Set.Icc (0 : ℝ) π = ∅ := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hnot hθ ↦ hnot ⟨θ, hθ, rfl⟩
  rw [hempty, measure_empty, smul_zero]

/-- The support of `upperSemicircleMeasure` is infinite. -/
theorem infinite_support_upperSemicircleMeasure : upperSemicircleMeasure.support.Infinite := by
  have hsub : Circle.exp '' Set.Ioo (0 : ℝ) π ⊆ upperSemicircleMeasure.support := by
    rintro _ ⟨θ, ⟨hθ0, hθπ⟩, rfl⟩
    rw [(nhds_basis_opens (Circle.exp θ)).mem_measureSupport]
    rintro U ⟨hUmem, hUopen⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Circle.exp.continuous.continuousAt (hUopen.mem_nhds hUmem))
    let r := min (δ / 2) (min (θ / 2) ((π - θ) / 2))
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (lt_min (half_pos hθ0) (by linarith))
    have hJ_sub : Set.Ioo (θ - r) (θ + r) ⊆ Circle.exp ⁻¹' U ∩ Set.Icc (0 : ℝ) π := by
      intro t ⟨ht1, ht2⟩
      have hr1 : r ≤ δ / 2 := min_le_left _ _
      have hr2 : r ≤ θ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr3 : r ≤ (π - θ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨hδ_sub ?_, ⟨by linarith, by linarith⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hmU := hUopen.measurableSet
    rw [upperSemicircleMeasure, Measure.map_apply Circle.exp.continuous.measurable hmU,
      smul_apply, Measure.restrict_apply (hmU.preimage Circle.exp.continuous.measurable),
      smul_eq_mul]
    have hvol_pos : 0 < volume (Set.Ioo (θ - r) (θ + r)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
      (hvol_pos.trans_le (measure_mono hJ_sub)).ne'
  exact ((Set.Ioo_infinite Real.pi_pos).image
    ((Circle.exp_injOn_Icc (by linarith [Real.pi_pos])).mono Set.Ioo_subset_Icc_self)).mono hsub

private lemma chebyshevDet_one_cos_half_sin_half (x : Fin 3 → ℝ) :
    chebyshevDet (![fun _ ↦ 1, fun θ ↦ Real.cos (θ / 2), fun θ ↦ Real.sin (θ / 2)]) x =
      4 * Real.sin ((x 1 - x 0) / 4) * Real.sin ((x 2 - x 0) / 4) *
        Real.sin ((x 2 - x 1) / 4) := by
  rw [chebyshevDet_def, Matrix.det_fin_three]
  simp only [chebyshevMatrix_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  let a := x 0 / 4; let b := x 1 / 4; let c := x 2 / 4
  rw [show x 0 / 2 = 2 * a by dsimp [a]; ring, show x 1 / 2 = 2 * b by dsimp [b]; ring,
    show x 2 / 2 = 2 * c by dsimp [c]; ring, show (x 1 - x 0) / 4 = b - a by dsimp [a, b]; ring,
    show (x 2 - x 0) / 4 = c - a by dsimp [a, c]; ring,
    show (x 2 - x 1) / 4 = c - b by dsimp [b, c]; ring]
  simp only [Real.cos_two_mul', Real.sin_two_mul, Real.sin_sub]
  linear_combination
    (2 * Real.sin b * Real.cos b * (1 - 2 * Real.sin c ^ 2) -
        2 * Real.sin c * Real.cos c * (1 - 2 * Real.sin b ^ 2)) * Real.cos_sq' a +
      (-2 * Real.sin a * Real.cos a * (1 - 2 * Real.sin c ^ 2) +
        2 * Real.sin c * Real.cos c * (1 - 2 * Real.sin a ^ 2)) * Real.cos_sq' b +
      (2 * Real.sin a * Real.cos a * (1 - 2 * Real.sin b ^ 2) -
        2 * Real.sin b * Real.cos b * (1 - 2 * Real.sin a ^ 2)) * Real.cos_sq' c

/-- The system `{1, cos(θ/2), sin(θ/2)}` is a Chebyshev system on any closed interval `[a, b]` of
length `b - a ≤ 2π`. -/
theorem isChebyshevSystemOn_one_cos_half_sin_half {a b : ℝ} (hab : a ≤ b) (hspan : b - a ≤ 2 * π) :
    IsChebyshevSystemOn a b (![fun _ ↦ 1, fun θ ↦ Real.cos (θ / 2), fun θ ↦ Real.sin (θ / 2)]) := by
  refine ⟨hab, fun i ↦ ?_, fun x hxIcc hxinj ↦ ?_⟩
  · fin_cases i
    · exact continuousOn_const
    · exact (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
    · exact (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
  · rw [chebyshevDet_one_cos_half_sin_half]
    have hsin_ne : ∀ i j : Fin 3, i ≠ j → Real.sin ((x j - x i) / 4) ≠ 0 := by
      intro i j hij; obtain ⟨hia, hib⟩ := hxIcc i; obtain ⟨hja, hjb⟩ := hxIcc j
      rcases lt_or_gt_of_ne (hxinj.ne hij.symm) with hlt | hgt
      · have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (x i - x j) / 4)
          (by linarith [Real.pi_pos])
        rw [show (x j - x i) / 4 = -((x i - x j) / 4) by ring, Real.sin_neg]
        exact neg_ne_zero.mpr hs.ne'
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (hsin_ne 0 1 (by decide))) (hsin_ne 0 2 (by decide)))
      (hsin_ne 1 2 (by decide))

private lemma trigSystem_one_two_eq_basis (w₁ : ℝ → ℝ) :
    literalTrigSystem ![1, 2] (![w₁, fun _ ↦ 1]) =
      ![fun _ ↦ 1, fun θ ↦ Real.cos (θ / 2), fun θ ↦ Real.sin (θ / 2)] := by
  funext row θ; rcases row with ⟨_ | _ | _ | r, hr⟩
  · have h0 : (⟨0, hr⟩ : Fin (multiIndexNorm ![1, 2])) =
        blockIndexEquiv ![1, 2] ⟨(0 : Fin 2), ⟨0, by decide⟩⟩ := by
      ext; simp [coe_blockIndexEquiv_apply]
    conv_lhs => rw [h0, literalTrigSystem_blockIndexEquiv]
    change literalTrigBlock _ _ _ θ =
      (![fun _ ↦ 1, fun θ ↦ Real.cos (θ / 2), fun θ ↦ Real.sin (θ / 2)] : Fin 3 → ℝ → ℝ) 0 θ
    simp [literalTrigBlock]
  · have h1 : (⟨1, hr⟩ : Fin (multiIndexNorm ![1, 2])) =
        blockIndexEquiv ![1, 2] ⟨(1 : Fin 2), ⟨0, by decide⟩⟩ := by
      ext; simp [coe_blockIndexEquiv_apply]
    conv_lhs => rw [h1, literalTrigSystem_blockIndexEquiv]
    change literalTrigBlock _ _ _ θ =
      (![fun _ ↦ 1, fun θ ↦ Real.cos (θ / 2), fun θ ↦ Real.sin (θ / 2)] : Fin 3 → ℝ → ℝ) 1 θ
    have he2 : Even (2 : ℕ) := ⟨1, rfl⟩; have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
    simp only [literalTrigBlock, Matrix.cons_val_one, Matrix.cons_val_zero, he2, he0, ↓reduceIte]
    norm_num; ring_nf
  · have h2 : (⟨2, hr⟩ : Fin (multiIndexNorm ![1, 2])) =
        blockIndexEquiv ![1, 2] ⟨(1 : Fin 2), ⟨1, by decide⟩⟩ := by
      ext; simp [coe_blockIndexEquiv_apply]
    conv_lhs => rw [h2, literalTrigSystem_blockIndexEquiv]
    change literalTrigBlock _ _ _ θ =
      (![fun _ ↦ 1, fun θ ↦ Real.cos (θ / 2), fun θ ↦ Real.sin (θ / 2)] : Fin 3 → ℝ → ℝ) 2 θ
    have he2 : Even (2 : ℕ) := ⟨1, rfl⟩
    simp only [literalTrigBlock, Matrix.cons_val_one, Matrix.cons_val_zero, he2, Nat.not_even_one,
      ↓reduceIte, Matrix.cons_val]
    norm_num; ring_nf
  · have hn : multiIndexNorm (![1, 2] : Fin 2 → ℕ) = 3 := by decide
    omega

/-- Concrete non-degenerate intended-domain AT witness on the upper semicircle `[0, π]` at
multi-index `![1, 2]` (`|n| = 3`) with unit weights. -/
theorem isRepairedATSystem_upperSemicircle_one_two :
    let w : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
    let μs : Fin 2 → Measure Circle := fun j ↦
      upperSemicircleMeasure.withDensity
        (fun z : Circle ↦ ENNReal.ofReal (w j (branchArg 0 (z : ℂ))))
    IsRepairedATSystem 0 π upperSemicircleMeasure ![1, 2] w μs ∧
      IsPhiNormal 0 μs ![1, 2] ∧
      (momentMatrix 0 μs ![1, 2]).det ≠ 0 := by
  intro w μs
  have hlit : IsLiteralATSystem 0 π upperSemicircleMeasure ![1, 2] w μs := by
    refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], inferInstance,
      support_upperSemicircleMeasure_subset, infinite_support_upperSemicircleMeasure,
      fun j θ _ ↦ by fin_cases j <;> simp [w], fun _ ↦ rfl, ?_⟩
    rw [show w = ![fun _ ↦ 1, fun _ ↦ 1] from rfl, trigSystem_one_two_eq_basis]
    exact isChebyshevSystemOn_one_cos_half_sin_half Real.pi_pos.le (by linarith [Real.pi_pos])
  have hrep := hlit.to_isRepairedATSystem fun j _ _ _ ↦ by fin_cases j <;> rfl
  exact ⟨hrep, isPhiNormal_of_isRepairedATSystem hrep,
    det_momentMatrix_ne_zero_of_isRepairedATSystem hrep⟩

private lemma integral_exp_mul_ofReal {c : ℂ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ θ : ℝ in a..b, Complex.exp (c * (θ : ℂ))) =
      (Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))) / c := by
  rw [sub_div]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c) (fun θ _ ↦ ?_) ?_
  · have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) θ :=
      Complex.ofRealCLM.hasDerivAt.const_mul c
    rw [mul_one] at hd1; simpa [mul_div_cancel_right₀ _ hc] using hd1.cexp.div_const c
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b

private lemma integral_halfPow_upperSemicircle (m : ℤ) :
    (∫ z : Circle, halfPow 0 (z : ℂ) m ∂upperSemicircleMeasure) =
      if m = 0 then 1 else (Complex.I ^ m - 1) / ((π : ℂ) * (m : ℂ) * Complex.I / 2) := by
  have hmeas : Measurable (fun z : Circle ↦ halfPow 0 (z : ℂ) m) :=
    (measurable_halfPow 0 m).comp measurable_circle_coe
  rw [upperSemicircleMeasure,
    integral_map Circle.exp.continuous.measurable.aemeasurable hmeas.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    Complex.real_smul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hcongr : Set.EqOn (fun θ : ℝ ↦ halfPow 0 (Circle.exp θ : ℂ) m)
      (fun θ : ℝ ↦ Complex.exp (((m : ℂ) * Complex.I / 2) * (θ : ℂ))) (Set.uIcc 0 π) := by
    intro θ hθ; dsimp only; rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [halfPow_circleExp ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩]; congr 1; ring
  rw [intervalIntegral.integral_congr hcongr]
  by_cases hm : m = 0
  · subst hm; simp [Real.pi_ne_zero]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := (m : ℂ) * Complex.I / 2
    have hc : c ≠ 0 :=
      div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero) two_ne_zero
    rw [integral_exp_mul_ofReal hc 0 π]
    have hexp_pi : Complex.exp (c * (π : ℂ)) = Complex.I ^ m := by
      have hc_pi : c * (π : ℂ) = (m : ℤ) * (((π / 2 : ℝ) : ℂ) * Complex.I) := by
        dsimp [c]; push_cast; ring
      have hI : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
        rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      rw [hc_pi, Complex.exp_int_mul, hI]
    rw [hexp_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; dsimp [c]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast; field_simp

/-- Counterexample to the literal unweighted-`{1}` odd-block AT definition:
on `[0, π]` with `upperSemicircleMeasure`, `n = ![1, 2]`, smooth strictly positive density
`w 0 θ = 1 + (3 - π) cos(2θ) > 0`, and `w 1 θ = 1`, both `μs 0` and `μs 1` are probability
measures on `Circle` and `IsLiteralATSystem 0 π upperSemicircleMeasure ![1, 2] w μs` holds, yet
`(momentMatrix 0 μs ![1, 2]).det = 0` and `¬ IsPhiNormal 0 μs ![1, 2]`. -/
theorem literalATSystem_counterexample_det_eq_zero :
    let w : Fin 2 → ℝ → ℝ := ![fun θ ↦ 1 + (3 - π) * Real.cos (2 * θ), fun _ ↦ 1]
    let μs : Fin 2 → Measure Circle := fun j ↦
      upperSemicircleMeasure.withDensity
        (fun z : Circle ↦ ENNReal.ofReal (w j (branchArg 0 (z : ℂ))))
    (∀ j : Fin 2, Continuous (w j)) ∧ (∀ (j : Fin 2) (θ : ℝ), 0 < w j θ) ∧
      (∀ j : Fin 2, IsProbabilityMeasure (μs j)) ∧
      IsLiteralATSystem 0 π upperSemicircleMeasure ![1, 2] w μs ∧
      (momentMatrix 0 μs ![1, 2]).det = 0 ∧ ¬ IsPhiNormal 0 μs ![1, 2] := by
  intro w μs
  have hw_cont : ∀ j : Fin 2, Continuous (w j) := fun j ↦ by
    fin_cases j
    · exact continuous_const.add
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    · exact continuous_const
  have hw_pos : ∀ (j : Fin 2) (θ : ℝ), 0 < w j θ := fun j θ ↦ by
    fin_cases j
    · dsimp [w]; nlinarith [Real.neg_one_le_cos (2 * θ), Real.cos_le_one (2 * θ),
        Real.pi_lt_four, Real.pi_gt_three]
    · simp [w]
  have hw_cos_half : ∀ z : Circle, z ∈ Circle.exp '' Set.Icc (0 : ℝ) π →
      (Real.cos (2 * branchArg 0 (z : ℂ)) : ℂ) =
        (halfPow 0 (z : ℂ) 4 + halfPow 0 (z : ℂ) (-4)) / 2 := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hmem : θ ∈ Set.Ico (0 : ℝ) (0 + 2 * π) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    rw [branchArg_circleExp hmem, halfPow_circleExp hmem, halfPow_circleExp hmem,
      Complex.ofReal_cos, Complex.cos]
    congr 2 <;> [congr 1; congr 1] <;> (push_cast; ring)
  let d0 : Circle → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (w 0 (branchArg 0 (z : ℂ)))
  have hd0_meas : Measurable d0 := ENNReal.measurable_ofReal.comp
    ((hw_cont 0).measurable.comp ((measurable_branchArg 0).comp measurable_circle_coe))
  have hint_w0_moment (m : ℤ) : (∫ z : Circle, halfPow 0 (z : ℂ) m ∂(μs 0)) =
      (∫ z : Circle, halfPow 0 (z : ℂ) m ∂upperSemicircleMeasure) + ((3 - π : ℝ) : ℂ) / 2 *
        ((∫ z : Circle, halfPow 0 (z : ℂ) (m + 4) ∂upperSemicircleMeasure) +
          (∫ z : Circle, halfPow 0 (z : ℂ) (m - 4) ∂upperSemicircleMeasure)) := by
    change ∫ z : Circle, halfPow 0 (z : ℂ) m ∂(upperSemicircleMeasure.withDensity d0) = _
    rw [integral_withDensity_eq_integral_toReal_smul hd0_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae_eq : (fun z : Circle ↦ (d0 z).toReal • halfPow 0 (z : ℂ) m) =ᵐ[upperSemicircleMeasure]
        fun z : Circle ↦ halfPow 0 (z : ℂ) m + (((3 - π : ℝ) : ℂ) / 2) *
          (halfPow 0 (z : ℂ) (m + 4) + halfPow 0 (z : ℂ) (m - 4)) := by
      filter_upwards [(mem_ae_iff).mpr
        (measure_compl_arc_eq_zero support_upperSemicircleMeasure_subset)] with z hz
      simp only [d0, ENNReal.toReal_ofReal (hw_pos 0 _).le, Complex.real_smul]
      change ((1 + (3 - π) * Real.cos (2 * branchArg 0 (z : ℂ)) : ℝ) : ℂ) *
        halfPow 0 (z : ℂ) m = _
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, hw_cos_half z hz,
        halfPow_add_circle, show m - 4 = m + (-4) by ring, halfPow_add_circle]; ring
    have hi_m := integrable_halfPow_circle 0 upperSemicircleMeasure m
    have hi_p := integrable_halfPow_circle 0 upperSemicircleMeasure (m + 4)
    have hi_n := integrable_halfPow_circle 0 upperSemicircleMeasure (m - 4)
    have hi_pn : Integrable (fun z : Circle ↦
        halfPow 0 (z : ℂ) (m + 4) + halfPow 0 (z : ℂ) (m - 4)) upperSemicircleMeasure :=
      hi_p.add hi_n
    rw [integral_congr_ae hae_eq,
      integral_add hi_m (hi_pn.const_mul (((3 - π : ℝ) : ℂ) / 2)),
      integral_const_mul, integral_add hi_p hi_n]
  have hprob : ∀ j : Fin 2, IsProbabilityMeasure (μs j) := fun j ↦ by
    fin_cases j
    · refine ⟨?_⟩; have hm0 := hint_w0_moment 0
      simp only [halfPow_zero, zero_add, zero_sub, integral_halfPow_upperSemicircle] at hm0
      have hI4 : (Complex.I : ℂ) ^ (4 : ℤ) = 1 := by norm_num
      have hIm4 : (Complex.I : ℂ) ^ (-4 : ℤ) = 1 := by norm_num
      simp only [show (4 : ℤ) ≠ 0 by decide, show (-4 : ℤ) ≠ 0 by decide, ↓reduceIte,
        hI4, hIm4, sub_self, zero_div, add_zero, mul_zero] at hm0
      have hfin : IsFiniteMeasure (μs 0) := ⟨by
        change upperSemicircleMeasure.withDensity d0 Set.univ < ∞
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (?_ : _ ≤ (2 : ℝ))).trans_lt
          (by simp)
        dsimp [w]; nlinarith [Real.neg_one_le_cos (2 * branchArg 0 (z : ℂ)),
          Real.pi_lt_four, Real.pi_gt_three]⟩
      rw [integral_const, Complex.real_smul, mul_one, integral_const, Complex.real_smul,
        mul_one] at hm0
      have hreal : (μs 0).real Set.univ = 1 := by simpa using Complex.ofReal_injective hm0
      rwa [Measure.real, ENNReal.toReal_eq_one_iff] at hreal
    · exact ⟨by
        change upperSemicircleMeasure.withDensity (fun _ ↦ ENNReal.ofReal 1) Set.univ = 1; simp⟩
  have hlit : IsLiteralATSystem 0 π upperSemicircleMeasure ![1, 2] w μs :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], inferInstance,
      support_upperSemicircleMeasure_subset, infinite_support_upperSemicircleMeasure,
      fun j θ _ ↦ (hw_pos j θ).le, fun _ ↦ rfl, by
        rw [show w = ![fun θ ↦ 1 + (3 - π) * Real.cos (2 * θ), fun _ ↦ 1] from rfl,
          trigSystem_one_two_eq_basis]
        exact isChebyshevSystemOn_one_cos_half_sin_half Real.pi_pos.le (by linarith [Real.pi_pos])⟩
  have hdet0 : (momentMatrix 0 μs ![1, 2]).det = 0 := by
    let e : Fin 3 ≃ Fin (multiIndexNorm (![1, 2] : Fin 2 → ℕ)) := finCongr (by decide)
    rw [← Matrix.det_submatrix_equiv_self e (momentMatrix 0 μs ![1, 2])]
    have he0 : e 0 = blockIndexEquiv (![1, 2] : Fin 2 → ℕ) ⟨0, ⟨0, by decide⟩⟩ := by
      ext; simp [e, coe_blockIndexEquiv_apply]
    have he1 : e 1 = blockIndexEquiv (![1, 2] : Fin 2 → ℕ) ⟨1, ⟨0, by decide⟩⟩ := by
      ext; simp [e, coe_blockIndexEquiv_apply]
    have he2 : e 2 = blockIndexEquiv (![1, 2] : Fin 2 → ℕ) ⟨1, ⟨1, by decide⟩⟩ := by
      ext; simp [e, coe_blockIndexEquiv_apply]
    have hμ1 : μs 1 = upperSemicircleMeasure := by
      change upperSemicircleMeasure.withDensity (fun _ ↦ ENNReal.ofReal 1) = _; simp
    let M3 : Matrix (Fin 3) (Fin 3) ℂ := (momentMatrix 0 μs ![1, 2]).submatrix e e
    have hnorm : (multiIndexNorm (![1, 2] : Fin 2 → ℕ) : ℤ) = 3 := by decide
    have hentry0 (l : Fin 3) :
        M3 0 l = ∫ z : Circle, halfPow 0 (z : ℂ) (-2 + 2 * (l : ℤ)) ∂(μs 0) := by
      change (momentMatrix 0 μs ![1, 2]).submatrix e e 0 l = _
      rw [Matrix.submatrix_apply, he0, momentMatrix_blockIndexEquiv, momentBlock_apply_combined]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg (halfPow 0 (z : ℂ)) ?_)
      rw [hnorm]; change -3 + 1 + 2 * ((l : ℤ) - 0) = _; ring
    have hentry1 (l : Fin 3) :
        M3 1 l = ∫ z : Circle, halfPow 0 (z : ℂ) (-1 + 2 * (l : ℤ)) ∂upperSemicircleMeasure := by
      change (momentMatrix 0 μs ![1, 2]).submatrix e e 1 l = _
      rw [Matrix.submatrix_apply, he1, momentMatrix_blockIndexEquiv,
        momentBlock_apply_combined, hμ1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg (halfPow 0 (z : ℂ)) ?_)
      rw [hnorm]; change -3 + 2 + 2 * ((l : ℤ) - 0) = _; ring
    have hentry2 (l : Fin 3) :
        M3 2 l = ∫ z : Circle, halfPow 0 (z : ℂ) (-3 + 2 * (l : ℤ)) ∂upperSemicircleMeasure := by
      change (momentMatrix 0 μs ![1, 2]).submatrix e e 2 l = _
      rw [Matrix.submatrix_apply, he2, momentMatrix_blockIndexEquiv,
        momentBlock_apply_combined, hμ1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg (halfPow 0 (z : ℂ)) ?_)
      rw [hnorm]; change -3 + 2 + 2 * ((l : ℤ) - 1) = _; ring
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    let S := upperSemicircleMeasure
    have hm00 : M3 0 0 = -2 * Complex.I / 3 := by
      rw [hentry0 0, hint_w0_moment]; simp only [integral_halfPow_upperSemicircle]
      norm_num; field_simp; ring_nf; simp [Complex.I_sq]
    have hm01 : M3 0 1 = 1 := by
      rw [hentry0 1, hint_w0_moment]; simp only [integral_halfPow_upperSemicircle]; norm_num
    have hm02 : M3 0 2 = 2 * Complex.I / 3 := by
      rw [hentry0 2, hint_w0_moment]; simp only [integral_halfPow_upperSemicircle]
      norm_num; field_simp; ring_nf; simp [Complex.I_sq]
    have hi_n1 : (∫ z : Circle, halfPow 0 (z : ℂ) (-1) ∂S) = (2 - 2 * Complex.I) / (π : ℂ) := by
      rw [integral_halfPow_upperSemicircle]; norm_num; field_simp; ring_nf
      simp [Complex.I_sq]; ring
    have hi_1 : (∫ z : Circle, halfPow 0 (z : ℂ) 1 ∂S) = (2 + 2 * Complex.I) / (π : ℂ) := by
      rw [integral_halfPow_upperSemicircle]; norm_num; field_simp; ring_nf
      simp [Complex.I_sq]; ring
    have hi_3 : (∫ z : Circle, halfPow 0 (z : ℂ) 3 ∂S) = (-2 + 2 * Complex.I) / (3 * (π : ℂ)) := by
      rw [integral_halfPow_upperSemicircle]; norm_num; field_simp; ring_nf
      simp [Complex.I_sq]; ring
    have hi_n3 :
        (∫ z : Circle, halfPow 0 (z : ℂ) (-3) ∂S) = (-2 - 2 * Complex.I) / (3 * (π : ℂ)) := by
      rw [integral_halfPow_upperSemicircle]; norm_num; field_simp; ring_nf
      simp [Complex.I_sq]; ring
    change M3.det = 0
    rw [Matrix.det_fin_three, hm00, hm01, hm02, (hentry1 0).trans hi_n1, (hentry1 1).trans hi_1,
      (hentry1 2).trans hi_3, (hentry2 0).trans hi_n3, (hentry2 1).trans hi_n1,
      (hentry2 2).trans hi_1]
    field_simp; ring_nf; simp only [Complex.I_sq]; ring
  have hfin_μs : ∀ j, IsFiniteMeasure (μs j) := fun j ↦
    ⟨by rw [(hprob j).measure_univ]; exact ENNReal.one_lt_top⟩
  exact ⟨hw_cont, hw_pos, hprob, hlit, hdet0, fun hnorm ↦
    (@det_momentMatrix_ne_zero_of_isPhiNormal 0 2 μs hfin_μs ![1, 2] hnorm) hdet0⟩

end Papers.arxiv_2410_12094
