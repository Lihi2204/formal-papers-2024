module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal and Nandadulal Bairagi,
"On the stability of fractional order Leslie-Gower type model with non-monotone functional
response of intermediate predator", arXiv:2401.06734 (v2), https://arxiv.org/abs/2401.06734.
Original paper copyright (c) 2024 Shuvojit Mondal and Nandadulal Bairagi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.CaputoODE.Basic
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Model Definitions, Scaling Equivalence, and Linearization for the Fractional Leslie–Gower System

Defines the dimensional and dimensionless parameters, state-space regions, vector fields, Caputo
initial value problem predicates, non-dimensionalization transformations, equilibria, explicit
$3 \times 3$ Jacobian matrix (with Fréchet derivative and smoothness proofs), interior cubic
characteristic polynomial invariants, and concrete numerical parameter sets for the three-species
fractional-order modified Leslie–Gower food chain model with simplified Holling type IV functional
response of Mondal and Bairagi (`arXiv:2401.06734v2`).

## Main declarations

- `Papers.arxiv_2401_06734.DimParams`, `Papers.arxiv_2401_06734.DimParams.IsPositive`,
  `Papers.arxiv_2401_06734.Params`, `Papers.arxiv_2401_06734.Params.IsPositive`,
  `Papers.arxiv_2401_06734.DimParams.toParams`: dimensional and dimensionless parameter
  structures, strict positivity predicates, and the non-dimensionalization map
  (`DimParams.IsPositive.toParams`, `DimParams.toParams_β`, `Params.c_eq_β_mul_s`,
  `Params.α`, `Params.M`).
- `Papers.arxiv_2401_06734.nonnegOctant`, `Papers.arxiv_2401_06734.posOctant`,
  `Papers.arxiv_2401_06734.Params.trappingRegion`,
  `Papers.arxiv_2401_06734.Params.IsPositive.isCompact_trappingRegion`: the nonnegative cone
  $\mathbb{R}^3_+$, positive octant $\mathrm{Int}(\mathbb{R}^3_+)$, and compact trapping simplex
  $\Omega$.
- `Papers.arxiv_2401_06734.DimParams.vectorField`, `Papers.arxiv_2401_06734.Params.vectorField`,
  `Papers.arxiv_2401_06734.Params.IsSolOn`, `Papers.arxiv_2401_06734.Params.IsSolIci`,
  `Papers.arxiv_2401_06734.DimParams.IsSolOn`, `Papers.arxiv_2401_06734.DimParams.IsSolIci`:
  dimensional and dimensionless Holling type IV / Leslie–Gower vector fields and Caputo IVP
  solution predicates on $[0, T]$ and $[0, \infty)$.
- `Papers.arxiv_2401_06734.DimParams.scaleState`,
  `Papers.arxiv_2401_06734.DimParams.vectorField_scaleState`,
  `Papers.arxiv_2401_06734.hasCaputoDerivAt_comp_mul_left`,
  `Papers.arxiv_2401_06734.DimParams.isSolOn_one_iff_toParams_isSolOn`,
  `Papers.arxiv_2401_06734.DimParams.isSolOn_iff_toParams_isSolOn`,
  `Papers.arxiv_2401_06734.DimParams.isSolIci_iff_toParams_isSolIci`,
  `Papers.arxiv_2401_06734.DimParams.not_dimSol_of_linear_time_scale_half`: state rescaling,
  vector-field equivariance under $d_0 = d_1$, integer-order ($m = 1$) and general fractional-order
  ($0 < m \le 1$) Caputo IVP equivalence under $T = t / a_0^{1 / m}$, and counterexample at
  $m = 1 / 2$, $a_0 = 4$ to unadjusted linear time rescaling $T = t / a_0$.
- `Papers.arxiv_2401_06734.E₀`, `Papers.arxiv_2401_06734.E₁`,
  `Papers.arxiv_2401_06734.Params.planarX`, `Papers.arxiv_2401_06734.Params.planarY`,
  `Papers.arxiv_2401_06734.Params.E₂`, `Papers.arxiv_2401_06734.Params.ystar`,
  `Papers.arxiv_2401_06734.Params.interiorCubic`, `Papers.arxiv_2401_06734.Params.zstarOf`,
  `Papers.arxiv_2401_06734.Params.IsEquilibrium`,
  `Papers.arxiv_2401_06734.Params.IsInteriorEq`: boundary and interior equilibrium definitions.
- `Papers.arxiv_2401_06734.Params.jacobian`,
  `Papers.arxiv_2401_06734.Params.contDiffAt_vectorField`,
  `Papers.arxiv_2401_06734.Params.hasFDerivAt_vectorField`,
  `Papers.arxiv_2401_06734.Params.charA1`, `Papers.arxiv_2401_06734.Params.charA2`,
  `Papers.arxiv_2401_06734.Params.charA3`, `Papers.arxiv_2401_06734.Params.charDiscriminant`:
  explicit $3 \times 3$ Jacobian matrix, $C^1$ regularity and Fréchet derivative verification, and
  interior cubic characteristic coefficients and discriminant.
- `Papers.arxiv_2401_06734.example3DimParams`, `Papers.arxiv_2401_06734.example4DimParams`,
  `Papers.arxiv_2401_06734.example5DimParams`,
  `Papers.arxiv_2401_06734.thm5CounterexampleDimParams`: concrete positive dimensional parameter
  instances from Section 4 and for stability counterexamples.

## Source correspondence

- Source file: `Paper_6_Arxiv_January_24.tex` (`arXiv:2401.06734v2`).
- Section 1:
  - `\label{Tritophic_model}`, `\label{Tritophic fractional order model_2}`:
    `DimParams`, `Params`, `DimParams.toParams`, `DimParams.vectorField`, `Params.vectorField`,
    `DimParams.scaleState`, `DimParams.vectorField_scaleState`,
    `DimParams.isSolOn_one_iff_toParams_isSolOn`, `DimParams.isSolOn_iff_toParams_isSolOn`.
- Section 2:
  - `nonnegOctant`, `posOctant`, `Params.β`, `Params.α`, `Params.M`, `Params.trappingRegion`,
    `Params.IsSolOn`, `Params.IsSolIci`.
- Section 3 (`\label{Equilibrium relation_1}`–`\label{Equilibrium relation_4}`):
  - `E₀`, `E₁`, `Params.planarX`, `Params.planarY`, `Params.E₂`, `Params.ystar`,
    `Params.interiorCubic`, `Params.zstarOf`, `Params.IsEquilibrium`, `Params.IsInteriorEq`,
    `Params.jacobian`, `Params.hasFDerivAt_vectorField`, `Params.charA1`, `Params.charA2`,
    `Params.charA3`, `Params.charDiscriminant`.
- Section 4 (Examples 3–5):
  - `example3DimParams`, `example4DimParams`, `example5DimParams`, `thm5CounterexampleDimParams`.

## Formalization Notes

- **Fractional time scaling in Section 1 (`\label{Tritophic fractional order model}` to
  `\label{Tritophic fractional order model_2}`, `arXiv:2401.06734v2`)**:
  First, the dimensional fractional system introduces separate protection constants $d_0$ (prey
  equation) and $d_1$ (intermediate predator equation), so reduction to the dimensionless parameter
  $a = b_0^2 d_1 / a_0^2$ requires the equal-protection hypothesis $d_0 = d_1$ (matching
  `\label{Tritophic_model}`). Second, under the linear time transformation $T = t / a_0$, a
  trajectory $U(T) = \mathrm{scaleState}(u(a_0 T))$ satisfies
  $({}^C_0 D^m_T U)(T) = a_0^{m - 1} F_{\mathrm{dim}}(U(T))$, which acquires a factor $a_0^{m - 1}
  \ne 1$ whenever $0 < m < 1$ and $a_0 \ne 1$ (`DimParams.not_dimSol_of_linear_time_scale_half`).
  Exact equivalence for all $0 < m \le 1$ holds under the fractional time transformation
  $T = t / a_0^{1 / m}$ (`DimParams.isSolOn_iff_toParams_isSolOn`), which specializes to
  $T = t / a_0$ at $m = 1$ (`DimParams.isSolOn_one_iff_toParams_isSolOn`).
-/

@[expose] public section

open Filter MeasureTheory Matrix PaperLib PaperLib.MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_2401_06734

/-- Exhaustive 3-component predicate builder on `Fin 3`. -/
lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Dimensional Parameters, Dimensionless Parameters, and Non-Dimensionalization -/

/-- Dimensional biological parameters of the three-species modified Leslie–Gower food chain model
with simplified Holling type IV functional response. -/
@[ext] structure DimParams where
  /-- Intrinsic growth rate $a_0$ of the prey $X$. -/
  a₀ : ℝ
  /-- Intraspecific competition coefficient $b_0$ of the prey $X$. -/
  b₀ : ℝ
  /-- Maximum per-capita predation rate constant $v_0$ of $Y$ on $X$. -/
  v₀ : ℝ
  /-- Maximum per-capita growth conversion constant $v_1$ of $Y$ from $X$. -/
  v₁ : ℝ
  /-- Maximum per-capita predation rate constant $v_2$ of $Z$ on $Y$. -/
  v₂ : ℝ
  /-- Maximum per-capita intra-species loss constant $v_3$ of top predator $Z$. -/
  v₃ : ℝ
  /-- Environmental protection constant $d_0$ for prey $X$ in the prey equation. -/
  d₀ : ℝ
  /-- Environmental protection constant $d_1$ in the intermediate predator equation. -/
  d₁ : ℝ
  /-- Half-saturation constant $d_2$ for predation of $Z$ on $Y$. -/
  d₂ : ℝ
  /-- Residual loss constant $d_3$ of the generalist top predator $Z$. -/
  d₃ : ℝ
  /-- Natural mortality rate $a_1$ of the intermediate predator $Y$. -/
  a₁ : ℝ
  /-- Sexual reproduction growth rate $c_3$ of the top predator $Z$. -/
  c₃ : ℝ

/-- Strict positivity predicate for all twelve dimensional biological parameters. -/
def DimParams.IsPositive (D : DimParams) : Prop :=
  0 < D.a₀ ∧ 0 < D.b₀ ∧ 0 < D.v₀ ∧ 0 < D.v₁ ∧ 0 < D.v₂ ∧ 0 < D.v₃ ∧
    0 < D.d₀ ∧ 0 < D.d₁ ∧ 0 < D.d₂ ∧ 0 < D.d₃ ∧ 0 < D.a₁ ∧ 0 < D.c₃

@[simp, grind =] theorem DimParams.isPositive_iff {D : DimParams} :
    D.IsPositive ↔
      0 < D.a₀ ∧ 0 < D.b₀ ∧ 0 < D.v₀ ∧ 0 < D.v₁ ∧ 0 < D.v₂ ∧ 0 < D.v₃ ∧
        0 < D.d₀ ∧ 0 < D.d₁ ∧ 0 < D.d₂ ∧ 0 < D.d₃ ∧ 0 < D.a₁ ∧ 0 < D.c₃ := Iff.rfl

theorem DimParams.IsPositive.a₀_pos {D : DimParams} (h : D.IsPositive) : 0 < D.a₀ := h.1
theorem DimParams.IsPositive.b₀_pos {D : DimParams} (h : D.IsPositive) : 0 < D.b₀ := h.2.1
theorem DimParams.IsPositive.v₀_pos {D : DimParams} (h : D.IsPositive) : 0 < D.v₀ := h.2.2.1
theorem DimParams.IsPositive.v₁_pos {D : DimParams} (h : D.IsPositive) : 0 < D.v₁ := h.2.2.2.1
theorem DimParams.IsPositive.v₂_pos {D : DimParams} (h : D.IsPositive) : 0 < D.v₂ := h.2.2.2.2.1
theorem DimParams.IsPositive.v₃_pos {D : DimParams} (h : D.IsPositive) : 0 < D.v₃ :=
  h.2.2.2.2.2.1
theorem DimParams.IsPositive.d₀_pos {D : DimParams} (h : D.IsPositive) : 0 < D.d₀ :=
  h.2.2.2.2.2.2.1
theorem DimParams.IsPositive.d₁_pos {D : DimParams} (h : D.IsPositive) : 0 < D.d₁ :=
  h.2.2.2.2.2.2.2.1
theorem DimParams.IsPositive.d₂_pos {D : DimParams} (h : D.IsPositive) : 0 < D.d₂ :=
  h.2.2.2.2.2.2.2.2.1
theorem DimParams.IsPositive.d₃_pos {D : DimParams} (h : D.IsPositive) : 0 < D.d₃ :=
  h.2.2.2.2.2.2.2.2.2.1
theorem DimParams.IsPositive.a₁_pos {D : DimParams} (h : D.IsPositive) : 0 < D.a₁ :=
  h.2.2.2.2.2.2.2.2.2.2.1
theorem DimParams.IsPositive.c₃_pos {D : DimParams} (h : D.IsPositive) : 0 < D.c₃ :=
  h.2.2.2.2.2.2.2.2.2.2.2

/-- Dimensionless parameters $(a, b, c, d, p, q, r, s)$ of the simplified fractional-order
Leslie–Gower food chain system. -/
@[ext] structure Params where
  /-- Dimensionless prey protection parameter $a$. -/
  a : ℝ
  /-- Dimensionless intermediate predator mortality rate $b$. -/
  b : ℝ
  /-- Dimensionless intermediate predator conversion parameter $c$. -/
  c : ℝ
  /-- Dimensionless half-saturation parameter $d$. -/
  d : ℝ
  /-- Dimensionless top predator sexual reproduction parameter $p$. -/
  p : ℝ
  /-- Dimensionless top predator intra-species loss ratio $q$. -/
  q : ℝ
  /-- Dimensionless top predator residual generalist constant $r$. -/
  r : ℝ
  /-- Dimensionless prey competition-to-growth ratio $s$. -/
  s : ℝ

/-- Strict positivity predicate for all eight dimensionless parameters. -/
def Params.IsPositive (P : Params) : Prop :=
  0 < P.a ∧ 0 < P.b ∧ 0 < P.c ∧ 0 < P.d ∧ 0 < P.p ∧ 0 < P.q ∧ 0 < P.r ∧ 0 < P.s

@[simp, grind =] theorem Params.isPositive_iff {P : Params} :
    P.IsPositive ↔
      0 < P.a ∧ 0 < P.b ∧ 0 < P.c ∧ 0 < P.d ∧ 0 < P.p ∧ 0 < P.q ∧ 0 < P.r ∧ 0 < P.s := Iff.rfl

theorem Params.IsPositive.a_pos {P : Params} (h : P.IsPositive) : 0 < P.a := h.1
theorem Params.IsPositive.b_pos {P : Params} (h : P.IsPositive) : 0 < P.b := h.2.1
theorem Params.IsPositive.c_pos {P : Params} (h : P.IsPositive) : 0 < P.c := h.2.2.1
theorem Params.IsPositive.d_pos {P : Params} (h : P.IsPositive) : 0 < P.d := h.2.2.2.1
theorem Params.IsPositive.p_pos {P : Params} (h : P.IsPositive) : 0 < P.p := h.2.2.2.2.1
theorem Params.IsPositive.q_pos {P : Params} (h : P.IsPositive) : 0 < P.q := h.2.2.2.2.2.1
theorem Params.IsPositive.r_pos {P : Params} (h : P.IsPositive) : 0 < P.r := h.2.2.2.2.2.2.1
theorem Params.IsPositive.s_pos {P : Params} (h : P.IsPositive) : 0 < P.s := h.2.2.2.2.2.2.2

/-- Non-dimensionalization map sending dimensional parameters `D` to
$(a, b, c, d, p, q, r, s) =
(b_0^2 d_1 / a_0^2,\, a_1 / a_0,\, b_0 v_1 / a_0^2,\, d_2 v_0 b_0 / a_0^2,\,
c_3 a_0^2 / (b_0 v_0 v_2),\, v_3 / v_2,\, d_3 v_0 b_0 / a_0^2,\, b_0 / a_0)$. -/
noncomputable def DimParams.toParams (D : DimParams) : Params where
  a := D.b₀ ^ 2 * D.d₁ / D.a₀ ^ 2
  b := D.a₁ / D.a₀
  c := D.b₀ * D.v₁ / D.a₀ ^ 2
  d := D.d₂ * D.v₀ * D.b₀ / D.a₀ ^ 2
  p := D.c₃ * D.a₀ ^ 2 / (D.b₀ * D.v₀ * D.v₂)
  q := D.v₃ / D.v₂
  r := D.d₃ * D.v₀ * D.b₀ / D.a₀ ^ 2
  s := D.b₀ / D.a₀

@[simp] theorem DimParams.toParams_a (D : DimParams) :
    D.toParams.a = D.b₀ ^ 2 * D.d₁ / D.a₀ ^ 2 := rfl
@[simp] theorem DimParams.toParams_b (D : DimParams) : D.toParams.b = D.a₁ / D.a₀ := rfl
@[simp] theorem DimParams.toParams_c (D : DimParams) :
    D.toParams.c = D.b₀ * D.v₁ / D.a₀ ^ 2 := rfl
@[simp] theorem DimParams.toParams_d (D : DimParams) :
    D.toParams.d = D.d₂ * D.v₀ * D.b₀ / D.a₀ ^ 2 := rfl
@[simp] theorem DimParams.toParams_p (D : DimParams) :
    D.toParams.p = D.c₃ * D.a₀ ^ 2 / (D.b₀ * D.v₀ * D.v₂) := rfl
@[simp] theorem DimParams.toParams_q (D : DimParams) : D.toParams.q = D.v₃ / D.v₂ := rfl
@[simp] theorem DimParams.toParams_r (D : DimParams) :
    D.toParams.r = D.d₃ * D.v₀ * D.b₀ / D.a₀ ^ 2 := rfl
@[simp] theorem DimParams.toParams_s (D : DimParams) : D.toParams.s = D.b₀ / D.a₀ := rfl

/-- Non-dimensionalization preserves strict parameter positivity. -/
theorem DimParams.IsPositive.toParams {D : DimParams} (hD : D.IsPositive) :
    D.toParams.IsPositive := by
  obtain ⟨ha₀, hb₀, hv₀, hv₁, hv₂, hv₃, _, hd₁, hd₂, hd₃, ha₁, hc₃⟩ := hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [DimParams.toParams_a,
    DimParams.toParams_b, DimParams.toParams_c, DimParams.toParams_d, DimParams.toParams_p,
    DimParams.toParams_q, DimParams.toParams_r, DimParams.toParams_s] <;> positivity

/-- Conversion ratio $\beta = c / s$ matching $\beta = v_1 / a_0$ under non-dimensionalization so
that $c / \beta = s$ cancels the prey–predator interaction terms in $x + y / \beta$. -/
noncomputable def Params.β (P : Params) : ℝ := P.c / P.s

lemma Params.β_def (P : Params) : P.β = P.c / P.s := rfl

/-- For positive dimensional parameters, `D.toParams.β` equals the dimensional ratio $v_1 / a_0$. -/
theorem DimParams.toParams_β {D : DimParams} (hD : D.IsPositive) :
    D.toParams.β = D.v₁ / D.a₀ := by
  have ha₀ : D.a₀ ≠ 0 := hD.a₀_pos.ne'
  have hb₀ : D.b₀ ≠ 0 := hD.b₀_pos.ne'
  rw [Params.β_def, DimParams.toParams_c, DimParams.toParams_s]
  field_simp

/-- Identity $c = \beta s$ when $s \ne 0$. -/
theorem Params.c_eq_β_mul_s {P : Params} (hs : P.s ≠ 0) : P.c = P.β * P.s := by
  rw [Params.β_def, div_mul_cancel₀ _ hs]

/-- Identity $c / \beta = s$ when $c \ne 0$. -/
theorem Params.c_div_β {P : Params} (hc : P.c ≠ 0) : P.c / P.β = P.s := by
  rw [Params.β_def]
  exact div_div_cancel₀ hc

/-- Positivity of $\beta = c / s$ for positive dimensionless parameters. -/
theorem Params.IsPositive.β_pos {P : Params} (hP : P.IsPositive) : 0 < P.β :=
  div_pos hP.c_pos hP.s_pos

/-- Auxiliary top-predator scaling weight
$\alpha = \frac{1}{b^2 (\beta + \frac{\beta}{4 b} + r)}$ in the trapping simplex $\Omega$. -/
noncomputable def Params.α (P : Params) : ℝ :=
  1 / (P.b ^ 2 * (P.β + P.β / (4 * P.b) + P.r))

lemma Params.α_def (P : Params) : P.α = 1 / (P.b ^ 2 * (P.β + P.β / (4 * P.b) + P.r)) := rfl

/-- Positivity of $\alpha$ for positive dimensionless parameters. -/
theorem Params.IsPositive.α_pos {P : Params} (hP : P.IsPositive) : 0 < P.α := by
  have hb : 0 < P.b := hP.b_pos
  have hβ : 0 < P.β := hP.β_pos
  have hr : 0 < P.r := hP.r_pos
  rw [Params.α_def]
  positivity

/-- Auxiliary quadratic bound constant
$M = \frac{1}{4 (q - (\beta + \frac{\beta}{4 b} + r) p)}$ in the trapping simplex $\Omega$. -/
noncomputable def Params.M (P : Params) : ℝ :=
  1 / (4 * (P.q - (P.β + P.β / (4 * P.b) + P.r) * P.p))

lemma Params.M_def (P : Params) :
    P.M = 1 / (4 * (P.q - (P.β + P.β / (4 * P.b) + P.r) * P.p)) := rfl

/-- Positivity of $M$ when $\beta + \frac{\beta}{4 b} + r < \frac{q}{p}$ and $P$ is positive. -/
theorem Params.IsPositive.M_pos {P : Params} (hP : P.IsPositive)
    (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p) : 0 < P.M := by
  have hsub : 0 < P.q - (P.β + P.β / (4 * P.b) + P.r) * P.p :=
    sub_pos.mpr ((lt_div_iff₀ hP.p_pos).mp hcond)
  rw [Params.M_def]
  positivity

/-! ### 2. State Space, Vector Fields, Trapping Simplex $\Omega$, and Scaling Equivalence -/

/-- The nonnegative octant $\mathbb{R}^3_+ = \{u \in \mathbb{R}^3 \mid 0 \le u_0, u_1, u_2\}$. -/
def nonnegOctant : Set (Fin 3 → ℝ) :=
  {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2}

@[simp, grind =] theorem mem_nonnegOctant_iff {u : Fin 3 → ℝ} :
    u ∈ nonnegOctant ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 := Iff.rfl

/-- The strictly positive octant
$\mathrm{Int}(\mathbb{R}^3_+) = \{u \in \mathbb{R}^3 \mid 0 < u_0, u_1, u_2\}$. -/
def posOctant : Set (Fin 3 → ℝ) :=
  {u | 0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2}

@[simp, grind =] theorem mem_posOctant_iff {u : Fin 3 → ℝ} :
    u ∈ posOctant ↔ 0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 := Iff.rfl

/-- Inclusion of the strictly positive octant in the nonnegative octant. -/
theorem posOctant_subset_nonnegOctant : posOctant ⊆ nonnegOctant := fun _ hu ↦
  ⟨hu.1.le, hu.2.1.le, hu.2.2.le⟩

/-- The nonnegative octant is closed in `Fin 3 → ℝ`. -/
theorem isClosed_nonnegOctant : IsClosed nonnegOctant :=
  (isClosed_le continuous_const (continuous_apply 0)).inter <|
    (isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le continuous_const (continuous_apply 2))

/-- The strictly positive octant is open in `Fin 3 → ℝ`. -/
theorem isOpen_posOctant : IsOpen posOctant :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter <|
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt continuous_const (continuous_apply 2))

/-- The compact trapping simplex $\Omega \subseteq \mathbb{R}^3_+$ for the dimensionless system:
$\Omega = \{(x, y, z) \in \mathbb{R}^3_+ \mid x \le 1,\; x + y / \beta \le 1 + 1 / (4 b),\;
x + y / \beta + \alpha z \le 1 + 1 / (4 b) + M / b\}$. -/
def Params.trappingRegion (P : Params) : Set (Fin 3 → ℝ) :=
  {u | u ∈ nonnegOctant ∧
    u 0 ≤ 1 ∧
    u 0 + u 1 / P.β ≤ 1 + 1 / (4 * P.b) ∧
    u 0 + u 1 / P.β + P.α * u 2 ≤ 1 + 1 / (4 * P.b) + P.M / P.b}

@[simp, grind =] theorem Params.mem_trappingRegion_iff {P : Params} {u : Fin 3 → ℝ} :
    u ∈ P.trappingRegion ↔
      u ∈ nonnegOctant ∧
      u 0 ≤ 1 ∧
      u 0 + u 1 / P.β ≤ 1 + 1 / (4 * P.b) ∧
      u 0 + u 1 / P.β + P.α * u 2 ≤ 1 + 1 / (4 * P.b) + P.M / P.b := Iff.rfl

/-- Every point of `P.trappingRegion` lies in `nonnegOctant`. -/
theorem Params.trappingRegion_subset_nonnegOctant (P : Params) :
    P.trappingRegion ⊆ nonnegOctant := fun _ hu ↦ hu.1

/-- Under `P.IsPositive` and $\beta + \frac{\beta}{4 b} + r < \frac{q}{p}$, the origin belongs to
`P.trappingRegion` (establishing nonemptiness of $\Omega$). -/
theorem Params.zero_mem_trappingRegion {P : Params} (hP : P.IsPositive)
    (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p) :
    (0 : Fin 3 → ℝ) ∈ P.trappingRegion := by
  have hb : 0 < P.b := hP.b_pos
  have hM : 0 < P.M := hP.M_pos hcond
  simp only [Params.mem_trappingRegion_iff, mem_nonnegOctant_iff, Pi.zero_apply, le_refl, and_self,
    zero_div, add_zero, mul_zero, zero_le_one, true_and]
  exact ⟨by positivity, by positivity⟩

/-- Coordinate upper bounds on `P.trappingRegion` for positive parameters. -/
theorem Params.IsPositive.coord_le_of_mem_trappingRegion {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hu : u ∈ P.trappingRegion) :
    u 0 ≤ 1 ∧ u 1 ≤ P.β + P.β / (4 * P.b) ∧
      u 2 ≤ (1 + 1 / (4 * P.b) + P.M / P.b) / P.α := by
  obtain ⟨⟨hu0, hu1, _⟩, hx1, hxy, hxyz⟩ := hu
  have hβ : 0 < P.β := hP.β_pos
  have hα : 0 < P.α := hP.α_pos
  have hy_div : u 1 / P.β ≤ 1 + 1 / (4 * P.b) := by linarith
  have hy : u 1 ≤ P.β + P.β / (4 * P.b) := by
    have h1 := (div_le_iff₀ hβ).mp hy_div
    linarith [show (1 + 1 / (4 * P.b)) * P.β = P.β + P.β / (4 * P.b) by ring]
  have hz_mul : P.α * u 2 ≤ 1 + 1 / (4 * P.b) + P.M / P.b := by
    have : 0 ≤ u 1 / P.β := div_nonneg hu1 hβ.le
    linarith
  exact ⟨hx1, hy, (le_div_iff₀' hα).mpr hz_mul⟩

/-- The trapping simplex `P.trappingRegion` is closed in `Fin 3 → ℝ`. -/
theorem Params.isClosed_trappingRegion (P : Params) : IsClosed P.trappingRegion := by
  have hc0 : Continuous fun u : Fin 3 → ℝ ↦ u 0 := continuous_apply 0
  have hc1 : Continuous fun u : Fin 3 → ℝ ↦ u 1 := continuous_apply 1
  have hc2 : Continuous fun u : Fin 3 → ℝ ↦ u 2 := continuous_apply 2
  exact isClosed_nonnegOctant.inter <|
    (isClosed_le hc0 continuous_const).inter <|
      (isClosed_le (hc0.add (hc1.div_const P.β)) continuous_const).inter
        (isClosed_le ((hc0.add (hc1.div_const P.β)).add (continuous_const.mul hc2))
          continuous_const)

/-- For positive parameters `P`, `P.trappingRegion` is compact in `Fin 3 → ℝ`. -/
theorem Params.IsPositive.isCompact_trappingRegion {P : Params} (hP : P.IsPositive) :
    IsCompact P.trappingRegion := by
  let B : Fin 3 → ℝ :=
    ![1, P.β + P.β / (4 * P.b), max 0 ((1 + 1 / (4 * P.b) + P.M / P.b) / P.α)]
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun i : Fin 3 ↦ isCompact_Icc (a := 0)
    (b := B i)) P.isClosed_trappingRegion fun u hu ↦ ?_
  obtain ⟨hx, hy, hz⟩ := hP.coord_le_of_mem_trappingRegion hu
  obtain ⟨hu0, hu1, hu2⟩ := hu.1
  exact forall_fin3 (fun _ ↦ ⟨hu0, hx⟩) (fun _ ↦ ⟨hu1, hy⟩)
    (fun _ ↦ ⟨hu2, hz.trans (le_max_right _ _)⟩)

/-- For positive parameters `P`, `P.trappingRegion` is bounded in `Fin 3 → ℝ`. -/
theorem Params.IsPositive.isBounded_trappingRegion {P : Params} (hP : P.IsPositive) :
    Bornology.IsBounded P.trappingRegion :=
  hP.isCompact_trappingRegion.isBounded

/-- Dimensional autonomous vector field of the fractional-order three-species food chain system. -/
noncomputable def DimParams.vectorField (D : DimParams) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![D.a₀ * U 0 - D.b₀ * U 0 ^ 2 - D.v₀ * U 0 * U 1 / (D.d₀ + U 0 ^ 2),
    -D.a₁ * U 1 + D.v₁ * U 0 * U 1 / (D.d₁ + U 0 ^ 2) - D.v₂ * U 1 * U 2 / (D.d₂ + U 1),
    D.c₃ * U 2 ^ 2 - D.v₃ * U 2 ^ 2 / (D.d₃ + U 1)]

lemma DimParams.vectorField_def (D : DimParams) (U : Fin 3 → ℝ) :
    D.vectorField U =
      ![D.a₀ * U 0 - D.b₀ * U 0 ^ 2 - D.v₀ * U 0 * U 1 / (D.d₀ + U 0 ^ 2),
        -D.a₁ * U 1 + D.v₁ * U 0 * U 1 / (D.d₁ + U 0 ^ 2) - D.v₂ * U 1 * U 2 / (D.d₂ + U 1),
        D.c₃ * U 2 ^ 2 - D.v₃ * U 2 ^ 2 / (D.d₃ + U 1)] := rfl

@[simp] theorem DimParams.vectorField_apply_zero (D : DimParams) (U : Fin 3 → ℝ) :
    D.vectorField U 0 = D.a₀ * U 0 - D.b₀ * U 0 ^ 2 - D.v₀ * U 0 * U 1 / (D.d₀ + U 0 ^ 2) := rfl
@[simp] theorem DimParams.vectorField_apply_one (D : DimParams) (U : Fin 3 → ℝ) :
    D.vectorField U 1 =
      -D.a₁ * U 1 + D.v₁ * U 0 * U 1 / (D.d₁ + U 0 ^ 2) - D.v₂ * U 1 * U 2 / (D.d₂ + U 1) := rfl
@[simp] theorem DimParams.vectorField_apply_two (D : DimParams) (U : Fin 3 → ℝ) :
    D.vectorField U 2 = D.c₃ * U 2 ^ 2 - D.v₃ * U 2 ^ 2 / (D.d₃ + U 1) := rfl

/-- Dimensionless autonomous vector field of the fractional-order Leslie–Gower system. -/
noncomputable def Params.vectorField (P : Params) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0 * (1 - u 0) - P.s * u 0 * u 1 / (u 0 ^ 2 + P.a),
    P.c * u 0 * u 1 / (u 0 ^ 2 + P.a) - P.b * u 1 - u 1 * u 2 / (u 1 + P.d),
    P.p * u 2 ^ 2 - P.q * u 2 ^ 2 / (u 1 + P.r)]

lemma Params.vectorField_def (P : Params) (u : Fin 3 → ℝ) :
    P.vectorField u =
      ![u 0 * (1 - u 0) - P.s * u 0 * u 1 / (u 0 ^ 2 + P.a),
        P.c * u 0 * u 1 / (u 0 ^ 2 + P.a) - P.b * u 1 - u 1 * u 2 / (u 1 + P.d),
        P.p * u 2 ^ 2 - P.q * u 2 ^ 2 / (u 1 + P.r)] := rfl

@[simp] theorem Params.vectorField_apply_zero (P : Params) (u : Fin 3 → ℝ) :
    P.vectorField u 0 = u 0 * (1 - u 0) - P.s * u 0 * u 1 / (u 0 ^ 2 + P.a) := rfl
@[simp] theorem Params.vectorField_apply_one (P : Params) (u : Fin 3 → ℝ) :
    P.vectorField u 1 =
      P.c * u 0 * u 1 / (u 0 ^ 2 + P.a) - P.b * u 1 - u 1 * u 2 / (u 1 + P.d) := rfl
@[simp] theorem Params.vectorField_apply_two (P : Params) (u : Fin 3 → ℝ) :
    P.vectorField u 2 = P.p * u 2 ^ 2 - P.q * u 2 ^ 2 / (u 1 + P.r) := rfl

/-- Caputo IVP solution predicate on $[0, T]$ for the dimensionless system
$({}^C_0 D^m_t u)(t) = F_P(u(t))$ with $u(0) = u_0$. -/
def Params.IsSolOn (P : Params) (m T : ℝ) (u₀ : Fin 3 → ℝ) (u : ℝ → Fin 3 → ℝ) : Prop :=
  ODE.IsCaputoIVPSolOn m (fun _ ↦ P.vectorField) 0 T u₀ u

@[simp, grind =] theorem Params.isSolOn_iff {P : Params} {m T : ℝ} {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} :
    P.IsSolOn m T u₀ u ↔ ODE.IsCaputoIVPSolOn m (fun _ ↦ P.vectorField) 0 T u₀ u := Iff.rfl

/-- Global forward-ray Caputo IVP solution predicate on $[0, \infty)$ for the dimensionless system
$({}^C_0 D^m_t u)(t) = F_P(u(t))$ with $u(0) = u_0$. -/
def Params.IsSolIci (P : Params) (m : ℝ) (u₀ : Fin 3 → ℝ) (u : ℝ → Fin 3 → ℝ) : Prop :=
  ODE.IsCaputoIVPSolIci m (fun _ ↦ P.vectorField) 0 u₀ u

@[simp, grind =] theorem Params.isSolIci_iff {P : Params} {m : ℝ} {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} :
    P.IsSolIci m u₀ u ↔ ODE.IsCaputoIVPSolIci m (fun _ ↦ P.vectorField) 0 u₀ u := Iff.rfl

/-- Caputo IVP solution predicate on $[0, T]$ for the dimensional system
$({}^C_0 D^m_T U)(T) = F_D(U(T))$ with $U(0) = U_0$. -/
def DimParams.IsSolOn (D : DimParams) (m T : ℝ) (U₀ : Fin 3 → ℝ) (U : ℝ → Fin 3 → ℝ) : Prop :=
  ODE.IsCaputoIVPSolOn m (fun _ ↦ D.vectorField) 0 T U₀ U

@[simp, grind =] theorem DimParams.isSolOn_iff {D : DimParams} {m T : ℝ} {U₀ : Fin 3 → ℝ}
    {U : ℝ → Fin 3 → ℝ} :
    D.IsSolOn m T U₀ U ↔ ODE.IsCaputoIVPSolOn m (fun _ ↦ D.vectorField) 0 T U₀ U := Iff.rfl

/-- Global forward-ray Caputo IVP solution predicate on $[0, \infty)$ for the dimensional system
$({}^C_0 D^m_T U)(T) = F_D(U(T))$ with $U(0) = U_0$. -/
def DimParams.IsSolIci (D : DimParams) (m : ℝ) (U₀ : Fin 3 → ℝ) (U : ℝ → Fin 3 → ℝ) : Prop :=
  ODE.IsCaputoIVPSolIci m (fun _ ↦ D.vectorField) 0 U₀ U

@[simp, grind =] theorem DimParams.isSolIci_iff {D : DimParams} {m : ℝ} {U₀ : Fin 3 → ℝ}
    {U : ℝ → Fin 3 → ℝ} :
    D.IsSolIci m U₀ U ↔ ODE.IsCaputoIVPSolIci m (fun _ ↦ D.vectorField) 0 U₀ U := Iff.rfl

/-! #### State Scaling, Caputo Time Rescaling, and Fractional Scaling Equivalence -/

/-- Non-dimensionalization state map
$(x, y, z) \mapsto \bigl(\frac{a_0}{b_0} x,\, \frac{a_0^2}{b_0 v_0} y,\,
\frac{a_0^3}{b_0 v_0 v_2} z\bigr)$. -/
noncomputable def DimParams.scaleState (D : DimParams) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(D.a₀ / D.b₀) * u 0,
    (D.a₀ ^ 2 / (D.b₀ * D.v₀)) * u 1,
    (D.a₀ ^ 3 / (D.b₀ * D.v₀ * D.v₂)) * u 2]

lemma DimParams.scaleState_def (D : DimParams) (u : Fin 3 → ℝ) :
    D.scaleState u =
      ![(D.a₀ / D.b₀) * u 0,
        (D.a₀ ^ 2 / (D.b₀ * D.v₀)) * u 1,
        (D.a₀ ^ 3 / (D.b₀ * D.v₀ * D.v₂)) * u 2] := rfl

@[simp] theorem DimParams.scaleState_apply_zero (D : DimParams) (u : Fin 3 → ℝ) :
    D.scaleState u 0 = (D.a₀ / D.b₀) * u 0 := rfl
@[simp] theorem DimParams.scaleState_apply_one (D : DimParams) (u : Fin 3 → ℝ) :
    D.scaleState u 1 = (D.a₀ ^ 2 / (D.b₀ * D.v₀)) * u 1 := rfl
@[simp] theorem DimParams.scaleState_apply_two (D : DimParams) (u : Fin 3 → ℝ) :
    D.scaleState u 2 = (D.a₀ ^ 3 / (D.b₀ * D.v₀ * D.v₂)) * u 2 := rfl

/-- Inverse state scaling map
$(X, Y, Z) \mapsto \bigl(\frac{b_0}{a_0} X,\, \frac{b_0 v_0}{a_0^2} Y,\,
\frac{b_0 v_0 v_2}{a_0^3} Z\bigr)$. -/
noncomputable def DimParams.unscaleState (D : DimParams) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(D.b₀ / D.a₀) * U 0,
    (D.b₀ * D.v₀ / D.a₀ ^ 2) * U 1,
    (D.b₀ * D.v₀ * D.v₂ / D.a₀ ^ 3) * U 2]

lemma DimParams.unscaleState_def (D : DimParams) (U : Fin 3 → ℝ) :
    D.unscaleState U =
      ![(D.b₀ / D.a₀) * U 0,
        (D.b₀ * D.v₀ / D.a₀ ^ 2) * U 1,
        (D.b₀ * D.v₀ * D.v₂ / D.a₀ ^ 3) * U 2] := rfl

@[simp] theorem DimParams.unscaleState_apply_zero (D : DimParams) (U : Fin 3 → ℝ) :
    D.unscaleState U 0 = (D.b₀ / D.a₀) * U 0 := rfl
@[simp] theorem DimParams.unscaleState_apply_one (D : DimParams) (U : Fin 3 → ℝ) :
    D.unscaleState U 1 = (D.b₀ * D.v₀ / D.a₀ ^ 2) * U 1 := rfl
@[simp] theorem DimParams.unscaleState_apply_two (D : DimParams) (U : Fin 3 → ℝ) :
    D.unscaleState U 2 = (D.b₀ * D.v₀ * D.v₂ / D.a₀ ^ 3) * U 2 := rfl

/-- Bundled continuous linear map form of `DimParams.scaleState`. -/
noncomputable def DimParams.scaleStateCLM (D : DimParams) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := D.scaleState
      map_add' := fun u v ↦ funext <| forall_fin3
        (by simp only [DimParams.scaleState_apply_zero, Pi.add_apply]; ring)
        (by simp only [DimParams.scaleState_apply_one, Pi.add_apply]; ring)
        (by simp only [DimParams.scaleState_apply_two, Pi.add_apply]; ring)
      map_smul' := fun c u ↦ funext <| forall_fin3
        (by simp only [DimParams.scaleState_apply_zero, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring)
        (by simp only [DimParams.scaleState_apply_one, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring)
        (by simp only [DimParams.scaleState_apply_two, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring) }

@[simp] theorem DimParams.scaleStateCLM_apply (D : DimParams) (u : Fin 3 → ℝ) :
    D.scaleStateCLM u = D.scaleState u := rfl

/-- Bundled continuous linear map form of `DimParams.unscaleState`. -/
noncomputable def DimParams.unscaleStateCLM (D : DimParams) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := D.unscaleState
      map_add' := fun U V ↦ funext <| forall_fin3
        (by simp only [DimParams.unscaleState_apply_zero, Pi.add_apply]; ring)
        (by simp only [DimParams.unscaleState_apply_one, Pi.add_apply]; ring)
        (by simp only [DimParams.unscaleState_apply_two, Pi.add_apply]; ring)
      map_smul' := fun c U ↦ funext <| forall_fin3
        (by simp only [DimParams.unscaleState_apply_zero, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring)
        (by simp only [DimParams.unscaleState_apply_one, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring)
        (by simp only [DimParams.unscaleState_apply_two, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring) }

@[simp] theorem DimParams.unscaleStateCLM_apply (D : DimParams) (U : Fin 3 → ℝ) :
    D.unscaleStateCLM U = D.unscaleState U := rfl

/-- Left inverse `unscaleState (scaleState u) = u` for positive dimensional parameters. -/
theorem DimParams.unscaleState_scaleState {D : DimParams} (hD : D.IsPositive) (u : Fin 3 → ℝ) :
    D.unscaleState (D.scaleState u) = u := by
  have ha₀ : D.a₀ ≠ 0 := hD.a₀_pos.ne'
  have hb₀ : D.b₀ ≠ 0 := hD.b₀_pos.ne'
  have hv₀ : D.v₀ ≠ 0 := hD.v₀_pos.ne'
  have hv₂ : D.v₂ ≠ 0 := hD.v₂_pos.ne'
  exact funext <| forall_fin3
    (by simp only [DimParams.unscaleState_apply_zero, DimParams.scaleState_apply_zero]; field_simp)
    (by simp only [DimParams.unscaleState_apply_one, DimParams.scaleState_apply_one]; field_simp)
    (by simp only [DimParams.unscaleState_apply_two, DimParams.scaleState_apply_two]; field_simp)

/-- Right inverse `scaleState (unscaleState U) = U` for positive dimensional parameters. -/
theorem DimParams.scaleState_unscaleState {D : DimParams} (hD : D.IsPositive) (U : Fin 3 → ℝ) :
    D.scaleState (D.unscaleState U) = U := by
  have ha₀ : D.a₀ ≠ 0 := hD.a₀_pos.ne'
  have hb₀ : D.b₀ ≠ 0 := hD.b₀_pos.ne'
  have hv₀ : D.v₀ ≠ 0 := hD.v₀_pos.ne'
  have hv₂ : D.v₂ ≠ 0 := hD.v₂_pos.ne'
  exact funext <| forall_fin3
    (by simp only [DimParams.scaleState_apply_zero, DimParams.unscaleState_apply_zero]; field_simp)
    (by simp only [DimParams.scaleState_apply_one, DimParams.unscaleState_apply_one]; field_simp)
    (by simp only [DimParams.scaleState_apply_two, DimParams.unscaleState_apply_two]; field_simp)

/-- **Vector-field scaling equivariance**: when all dimensional parameters are positive and
$d_0 = d_1$, evaluating `D.vectorField` at the scaled state `D.scaleState u` equals
$a_0 \cdot \mathrm{scaleState}_D(F_{D.\mathrm{toParams}}(u))$. -/
theorem DimParams.vectorField_scaleState {D : DimParams} (hD : D.IsPositive) (hd : D.d₀ = D.d₁)
    (u : Fin 3 → ℝ) :
    D.vectorField (D.scaleState u) = D.a₀ • D.scaleState (D.toParams.vectorField u) := by
  have ha₀_pos : 0 < D.a₀ := hD.a₀_pos
  have hb₀_pos : 0 < D.b₀ := hD.b₀_pos
  have hv₀_pos : 0 < D.v₀ := hD.v₀_pos
  have hv₂_pos : 0 < D.v₂ := hD.v₂_pos
  have hd₁_pos : 0 < D.d₁ := hD.d₁_pos
  have ha₀ : D.a₀ ≠ 0 := ha₀_pos.ne'
  have hb₀ : D.b₀ ≠ 0 := hb₀_pos.ne'
  have hv₀ : D.v₀ ≠ 0 := hv₀_pos.ne'
  have hv₂ : D.v₂ ≠ 0 := hv₂_pos.ne'
  have hden_x_dim : D.d₁ + (D.a₀ / D.b₀ * u 0) ^ 2 ≠ 0 := by positivity
  have hden_x_nondim : u 0 ^ 2 + D.b₀ ^ 2 * D.d₁ / D.a₀ ^ 2 ≠ 0 := by positivity
  refine funext (forall_fin3 ?_ ?_ ?_)
  · simp only [DimParams.vectorField_apply_zero, DimParams.scaleState_apply_zero,
      DimParams.scaleState_apply_one, hd, Pi.smul_apply, smul_eq_mul,
      Params.vectorField_apply_zero, DimParams.toParams_s, DimParams.toParams_a]
    field_simp
    ring
  · simp only [DimParams.vectorField_apply_one, DimParams.scaleState_apply_zero,
      DimParams.scaleState_apply_one, DimParams.scaleState_apply_two, Pi.smul_apply, smul_eq_mul,
      Params.vectorField_apply_one, DimParams.toParams_c, DimParams.toParams_a,
      DimParams.toParams_b, DimParams.toParams_d]
    have hrel : D.d₂ + D.a₀ ^ 2 / (D.b₀ * D.v₀) * u 1 =
        D.a₀ ^ 2 / (D.b₀ * D.v₀) * (u 1 + D.d₂ * D.v₀ * D.b₀ / D.a₀ ^ 2) := by
      field_simp; ring
    by_cases hyd : u 1 + D.d₂ * D.v₀ * D.b₀ / D.a₀ ^ 2 = 0
    · have hY : D.d₂ + D.a₀ ^ 2 / (D.b₀ * D.v₀) * u 1 = 0 := by rw [hrel, hyd, mul_zero]
      rw [hyd, hY, div_zero, div_zero, sub_zero, sub_zero]
      field_simp
      ring
    · have hY : D.d₂ + D.a₀ ^ 2 / (D.b₀ * D.v₀) * u 1 ≠ 0 := by
        rw [hrel]; exact mul_ne_zero (by positivity) hyd
      field_simp
      ring
  · simp only [DimParams.vectorField_apply_two, DimParams.scaleState_apply_one,
      DimParams.scaleState_apply_two, Pi.smul_apply, smul_eq_mul,
      Params.vectorField_apply_two, DimParams.toParams_p, DimParams.toParams_q,
      DimParams.toParams_r]
    have hrel : D.d₃ + D.a₀ ^ 2 / (D.b₀ * D.v₀) * u 1 =
        D.a₀ ^ 2 / (D.b₀ * D.v₀) * (u 1 + D.d₃ * D.v₀ * D.b₀ / D.a₀ ^ 2) := by
      field_simp; ring
    by_cases hyr : u 1 + D.d₃ * D.v₀ * D.b₀ / D.a₀ ^ 2 = 0
    · have hY : D.d₃ + D.a₀ ^ 2 / (D.b₀ * D.v₀) * u 1 = 0 := by rw [hrel, hyr, mul_zero]
      rw [hyr, hY, div_zero, div_zero, sub_zero, sub_zero]
      field_simp
    · have hY : D.d₃ + D.a₀ ^ 2 / (D.b₀ * D.v₀) * u 1 ≠ 0 := by
        rw [hrel]; exact mul_ne_zero (by positivity) hyr
      field_simp
      ring

/-- **Caputo fractional time-dilation chain rule**: on any real normed space $E$, for $c > 0$ and
$T > 0$, if $f$ has regularized Caputo derivative $v$ of order $m$ anchored at $0$ evaluated at
$c T$, then $s \mapsto f(c s)$ has regularized Caputo derivative $c^m \bullet v$ at $T$. -/
theorem hasCaputoDerivAt_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m c T : ℝ} {f : ℝ → E} {v : E} (hc : 0 < c) (hT : 0 < T)
    (hf : HasCaputoDerivAt m 0 f v (c * T)) :
    HasCaputoDerivAt m 0 (fun s ↦ f (c * s)) (c ^ m • v) T := by
  have hmul : HasDerivAt (fun s : ℝ ↦ c * s) (c * 1) T := (hasDerivAt_id' T).const_mul c
  by_cases hm : m = 1
  · subst hm
    rw [hasCaputoDerivAt_one_iff] at hf ⊢
    refine (hf.hasFDerivAt.comp_hasDerivAt_of_eq T hmul rfl).congr_deriv ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, mul_one, Real.rpow_one]
  · rw [hasCaputoDerivAt_of_ne_one_iff hm] at hf ⊢
    let Φ : ℝ → E := riemannLiouvilleIntegral (1 - m) 0 (fun τ ↦ f τ - f 0)
    have hd : HasDerivAt (fun y ↦ c ^ (m - 1) • Φ (c * y)) (c ^ m • v) T := by
      refine ((hf.hasFDerivAt.comp_hasDerivAt_of_eq T hmul rfl).const_smul (c ^ (m - 1)))
        |>.congr_deriv ?_
      rw [ContinuousLinearMap.toSpanSingleton_apply, mul_one, smul_smul,
        ← Real.rpow_add_one hc.ne', sub_add_cancel]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hT] with y (hy : 0 < y)
    dsimp only [Φ]
    rw [mul_zero, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    let ψ : ℝ → E := fun τ ↦ ((c * y - τ) ^ (1 - m - 1) / Real.Gamma (1 - m)) • (f τ - f 0)
    have hcongr : ∫ s in Ioo 0 y,
        ((y - s) ^ (1 - m - 1) / Real.Gamma (1 - m)) • (f (c * s) - f 0) =
        ∫ s in Ioo 0 y, c ^ m • ψ (c * s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hys : 0 < y - s := sub_pos.mpr hs.2
      dsimp only [ψ]
      rw [smul_smul, show c * y - c * s = c * (y - s) by ring, Real.mul_rpow hc.le hys.le]
      congr 1
      have hpow : c ^ m * c ^ (1 - m - 1) = 1 := by
        rw [← Real.rpow_add hc, show m + (1 - m - 1) = 0 by ring, Real.rpow_zero]
      calc (y - s) ^ (1 - m - 1) / Real.Gamma (1 - m)
          = (c ^ m * c ^ (1 - m - 1)) * (y - s) ^ (1 - m - 1) / Real.Gamma (1 - m) := by
            rw [hpow, one_mul]
        _ = c ^ m * ((c ^ (1 - m - 1) * (y - s) ^ (1 - m - 1)) / Real.Gamma (1 - m)) := by ring
    rw [hcongr, integral_smul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy.le,
      intervalIntegral.integral_comp_mul_left ψ hc.ne', mul_zero,
      intervalIntegral.integral_of_le (mul_pos hc hy).le, integral_Ioc_eq_integral_Ioo, smul_smul]
    congr 1
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc, sub_eq_add_neg]

/-- **General fractional non-dimensionalization equivalence on $[0, T]$ ($0 < m \le 1$)**:
when $D$ is positive and $d_0 = d_1$, a trajectory $u$ solves the dimensionless Caputo IVP on
$[0, a_0^{1 / m} T]$ with initial value $u_0$ if and only if
$U(s) := \mathrm{scaleState}_D(u(a_0^{1 / m} s))$ solves the dimensional Caputo IVP on $[0, T]$
with initial value $\mathrm{scaleState}_D(u_0)$. -/
theorem DimParams.isSolOn_iff_toParams_isSolOn {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} :
    D.IsSolOn m T (D.scaleState u₀) (fun s ↦ D.scaleState (u (D.a₀ ^ (1 / m) * s))) ↔
      D.toParams.IsSolOn m (D.a₀ ^ (1 / m) * T) u₀ u := by
  let c : ℝ := D.a₀ ^ (1 / m)
  have hc : 0 < c := Real.rpow_pos_of_pos hD.a₀_pos _
  have hcm : c ^ m = D.a₀ := by
    dsimp only [c]
    rw [← Real.rpow_mul hD.a₀_pos.le, one_div_mul_cancel hm0.ne', Real.rpow_one]
  let U : ℝ → Fin 3 → ℝ := fun s ↦ D.scaleState (u (c * s))
  change D.IsSolOn m T (D.scaleState u₀) U ↔ D.toParams.IsSolOn m (c * T) u₀ u
  simp only [DimParams.isSolOn_iff, Params.isSolOn_iff, ODE.isCaputoIVPSolOn_iff]
  constructor
  · rintro ⟨hU_cont, hU_init, hU_cap⟩
    have hu_eq : ∀ t, (D.unscaleStateCLM ∘ fun τ ↦ U (c⁻¹ * τ)) t = u t := fun t ↦ by
      simp only [Function.comp_apply, DimParams.unscaleStateCLM_apply, U, ← mul_assoc,
        mul_inv_cancel₀ hc.ne', one_mul, DimParams.unscaleState_scaleState hD]
    have hcomp_cont : ContinuousOn (fun τ ↦ U (c⁻¹ * τ)) (Icc 0 (c * T)) :=
      hU_cont.comp (by fun_prop : Continuous fun τ : ℝ ↦ c⁻¹ * τ).continuousOn fun τ hτ ↦
        ⟨mul_nonneg (inv_pos.mpr hc).le hτ.1, (inv_mul_le_iff₀ hc).mpr hτ.2⟩
    have hu_cont : ContinuousOn u (Icc 0 (c * T)) :=
      (D.unscaleStateCLM.continuous.comp_continuousOn hcomp_cont).congr fun t _ ↦ (hu_eq t).symm
    have hu_init : u 0 = u₀ := by
      have := congrArg D.unscaleState hU_init
      simpa only [U, mul_zero, DimParams.unscaleState_scaleState hD] using this
    refine ⟨hu_cont, hu_init, fun t ht ↦ ?_⟩
    have hs : c⁻¹ * t ∈ Ioo 0 T :=
      ⟨mul_pos (inv_pos.mpr hc) ht.1, (inv_mul_lt_iff₀ hc).mpr ht.2⟩
    have hc_cap := hasCaputoDerivAt_comp_mul_left (inv_pos.mpr hc) ht.1 (hU_cap (c⁻¹ * t) hs)
    have hunsc := (D.unscaleStateCLM.comp_hasCaputoDerivAt hm1 hcomp_cont ht hc_cap)
      |>.congr_of_eqOn_Icc ht (fun τ _ ↦ hu_eq τ)
    have hct : c * (c⁻¹ * t) = t := mul_inv_cancel_left₀ hc.ne' t
    have hcinv_m : (c⁻¹) ^ m = D.a₀⁻¹ := by rw [Real.inv_rpow hc.le, hcm]
    have hval : D.unscaleStateCLM ((c⁻¹) ^ m • D.vectorField (U (c⁻¹ * t))) =
        D.toParams.vectorField (u t) := by
      rw [map_smul, hcinv_m]
      dsimp only [U]
      rw [hct, DimParams.vectorField_scaleState hD hd, map_smul, smul_smul,
        inv_mul_cancel₀ hD.a₀_pos.ne', one_smul, DimParams.unscaleStateCLM_apply,
        DimParams.unscaleState_scaleState hD]
    rwa [hval] at hunsc
  · rintro ⟨hu_cont, hu_init, hu_cap⟩
    have hcomp_cont : ContinuousOn (fun s ↦ u (c * s)) (Icc 0 T) :=
      hu_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ c * s).continuousOn fun s hs ↦
        ⟨mul_nonneg hc.le hs.1, mul_le_mul_of_nonneg_left hs.2 hc.le⟩
    have hU_cont : ContinuousOn U (Icc 0 T) :=
      D.scaleStateCLM.continuous.comp_continuousOn hcomp_cont
    have hU_init : U 0 = D.scaleState u₀ := by simp only [U, mul_zero, hu_init]
    refine ⟨hU_cont, hU_init, fun s hs ↦ ?_⟩
    have hcs : c * s ∈ Ioo 0 (c * T) := ⟨mul_pos hc hs.1, mul_lt_mul_of_pos_left hs.2 hc⟩
    have hc_cap := hasCaputoDerivAt_comp_mul_left hc hs.1 (hu_cap (c * s) hcs)
    have hsc : HasCaputoDerivAt m 0 U
        (D.scaleStateCLM (c ^ m • D.toParams.vectorField (u (c * s)))) s :=
      D.scaleStateCLM.comp_hasCaputoDerivAt hm1 hcomp_cont hs hc_cap
    have hval : D.scaleStateCLM (c ^ m • D.toParams.vectorField (u (c * s))) =
        D.vectorField (U s) := by
      rw [map_smul, DimParams.scaleStateCLM_apply, hcm, DimParams.vectorField_scaleState hD hd]
    rwa [hval] at hsc

/-- **Global fractional non-dimensionalization equivalence on $[0, \infty)$ ($0 < m \le 1$)**:
when $D$ is positive and $d_0 = d_1$, $U(s) := \mathrm{scaleState}_D(u(a_0^{1 / m} s))$ solves the
dimensional Caputo IVP on $[0, \infty)$ iff $u$ solves the dimensionless Caputo IVP on
$[0, \infty)$. -/
theorem DimParams.isSolIci_iff_toParams_isSolIci {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} :
    D.IsSolIci m (D.scaleState u₀) (fun s ↦ D.scaleState (u (D.a₀ ^ (1 / m) * s))) ↔
      D.toParams.IsSolIci m u₀ u := by
  let c : ℝ := D.a₀ ^ (1 / m)
  have hc : 0 < c := Real.rpow_pos_of_pos hD.a₀_pos _
  simp only [DimParams.isSolIci_iff, Params.isSolIci_iff,
    ODE.isCaputoIVPSolIci_iff_forall_isCaputoIVPSolOn]
  constructor
  · intro hall t ht
    have hT : 0 < c⁻¹ * t := mul_pos (inv_pos.mpr hc) ht
    have hsol := (DimParams.isSolOn_iff_toParams_isSolOn hD hd hm0 hm1).mp (hall (c⁻¹ * t) hT)
    rwa [Params.isSolOn_iff, show D.a₀ ^ (1 / m) * (c⁻¹ * t) = t from
      mul_inv_cancel_left₀ hc.ne' t] at hsol
  · intro hcall T hT
    exact (DimParams.isSolOn_iff_toParams_isSolOn hD hd hm0 hm1).mpr
      (hcall (D.a₀ ^ (1 / m) * T) (mul_pos hc hT))

/-- **Integer-order ($m = 1$) exact non-dimensionalization equivalence**: under the linear time
scaling $T = t / a_0$ ($U(T) = \mathrm{scaleState}_D(u(a_0 T))$), dimensional and dimensionless
solutions on $[0, T]$ correspond bijectively whenever $D$ is positive and $d_0 = d_1$. -/
theorem DimParams.isSolOn_one_iff_toParams_isSolOn {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {T : ℝ} {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ} :
    D.IsSolOn 1 T (D.scaleState u₀) (fun s ↦ D.scaleState (u (D.a₀ * s))) ↔
      D.toParams.IsSolOn 1 (D.a₀ * T) u₀ u := by
  simpa only [div_one, Real.rpow_one] using
    DimParams.isSolOn_iff_toParams_isSolOn hD hd zero_lt_one le_rfl (T := T) (u₀ := u₀) (u := u)

/-- **Counterexample to unadjusted linear time rescaling $T = t / a_0$ for $m = 1 / 2$**:
for any positive dimensional parameter set $D$ with $d_0 = d_1$ and $a_0 = 4$, any horizon
$T > 0$, and any solution $u$ of the dimensionless order-$1/2$ Caputo IVP from the positive prey
initial state $u_0 = (1 / 2, 0, 0)$, the linearly rescaled trajectory
$U(s) := \mathrm{scaleState}_D(u(a_0 s))$ satisfies
$({}^C_0 D^{1/2}_s U)(s) = \frac{1}{2} F_D(U(s))$ on $(0, T)$, strictly disagrees with $F_D(U(s))$
at some $s \in (0, T)$, and therefore is **not** a solution of the dimensional Caputo IVP. -/
theorem DimParams.not_dimSol_of_linear_time_scale_half {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) (ha₀ : D.a₀ = 4) {T : ℝ} (hT : 0 < T) {u : ℝ → Fin 3 → ℝ}
    (hu : D.toParams.IsSolOn (1 / 2) (D.a₀ * T) ![1 / 2, 0, 0] u) :
    let U : ℝ → Fin 3 → ℝ := fun s ↦ D.scaleState (u (D.a₀ * s))
    (∀ s ∈ Ioo 0 T, caputoRegularizedDeriv (1 / 2) 0 U s = (1 / 2 : ℝ) • D.vectorField (U s)) ∧
      (∃ s ∈ Ioo 0 T, caputoRegularizedDeriv (1 / 2) 0 U s ≠ D.vectorField (U s)) ∧
      ¬ D.IsSolOn (1 / 2) T (D.scaleState ![1 / 2, 0, 0]) U := by
  intro U
  have hu' : ODE.IsCaputoIVPSolOn (1 / 2) (fun _ ↦ D.toParams.vectorField) 0 (D.a₀ * T)
      ![1 / 2, 0, 0] u := hu
  have hcomp_cont : ContinuousOn (fun s ↦ u (D.a₀ * s)) (Icc 0 T) :=
    hu'.continuousOn.comp (by fun_prop : Continuous fun s : ℝ ↦ D.a₀ * s).continuousOn fun s hs ↦
      ⟨mul_nonneg hD.a₀_pos.le hs.1, mul_le_mul_of_nonneg_left hs.2 hD.a₀_pos.le⟩
  have hU_cont : ContinuousOn U (Icc 0 T) :=
    D.scaleStateCLM.continuous.comp_continuousOn hcomp_cont
  have hsqrt4 : D.a₀ ^ (1 / 2 : ℝ) = 2 := by
    rw [ha₀, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hcap_half : ∀ s ∈ Ioo 0 T,
      caputoRegularizedDeriv (1 / 2) 0 U s = (1 / 2 : ℝ) • D.vectorField (U s) := fun s hs ↦ by
    have hcs : D.a₀ * s ∈ Ioo 0 (D.a₀ * T) :=
      ⟨mul_pos hD.a₀_pos hs.1, mul_lt_mul_of_pos_left hs.2 hD.a₀_pos⟩
    have hc1 := hasCaputoDerivAt_comp_mul_left hD.a₀_pos hs.1 (hu'.hasCaputoDerivAt hcs)
    have hc2 : HasCaputoDerivAt (1 / 2) 0 U
        (D.scaleStateCLM (D.a₀ ^ (1 / 2 : ℝ) • D.toParams.vectorField (u (D.a₀ * s)))) s :=
      D.scaleStateCLM.comp_hasCaputoDerivAt (by norm_num : (1 / 2 : ℝ) ≤ 1) hcomp_cont hs hc1
    rw [hc2.caputoRegularizedDeriv, map_smul, DimParams.scaleStateCLM_apply, hsqrt4]
    have hvf := DimParams.vectorField_scaleState hD hd (u (D.a₀ * s))
    change D.vectorField (U s) = D.a₀ • D.scaleState (D.toParams.vectorField (u (D.a₀ * s))) at hvf
    rw [hvf, ha₀, smul_smul]
    norm_num
  have hex_ne : ∃ s ∈ Ioo 0 T, D.vectorField (U s) ≠ 0 := by
    by_contra hall
    push Not at hall
    let g : ℝ → ℝ := fun s ↦ D.vectorField (U s) 0
    have hg_cont : ContinuousOn g (Icc 0 T) := by
      have h0 : ContinuousOn (fun s ↦ U s 0) (Icc 0 T) :=
        (continuous_apply 0).comp_continuousOn hU_cont
      have h1 : ContinuousOn (fun s ↦ U s 1) (Icc 0 T) :=
        (continuous_apply 1).comp_continuousOn hU_cont
      refine ((continuousOn_const.mul h0).sub (continuousOn_const.mul (h0.pow 2))).sub
        (((continuousOn_const.mul h0).mul h1).div (continuousOn_const.add (h0.pow 2)) fun s _ ↦ ?_)
      have hd₀ : 0 < D.d₀ := hD.d₀_pos
      positivity
    have hsub : closure (Ioo 0 T) ⊆ {s ∈ Icc 0 T | g s = 0} :=
      closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs, congrFun (hall s hs) 0⟩)
        (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    rw [closure_Ioo hT.ne] at hsub
    have hg0 : g 0 = 0 := (hsub ⟨le_rfl, hT.le⟩).2
    have hg0_pos : 0 < g 0 := by
      dsimp only [g, U]
      rw [mul_zero, hu'.init, DimParams.vectorField_scaleState hD hd]
      simp only [Pi.smul_apply, smul_eq_mul, DimParams.scaleState_apply_zero,
        Params.vectorField_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        zero_div, sub_zero, ha₀]
      have hb₀ : 0 < D.b₀ := hD.b₀_pos
      have : (4 : ℝ) * (4 / D.b₀ * (1 / 2 * (1 - 1 / 2))) = 4 / D.b₀ := by ring
      rw [this]
      positivity
    linarith
  obtain ⟨s₀, hs₀, hne⟩ := hex_ne
  have hcap_ne : caputoRegularizedDeriv (1 / 2) 0 U s₀ ≠ D.vectorField (U s₀) := by
    rw [hcap_half s₀ hs₀]
    intro heq
    apply hne
    ext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [Pi.zero_apply]
    linarith
  refine ⟨hcap_half, ⟨s₀, hs₀, hcap_ne⟩, fun hsol ↦ ?_⟩
  exact hcap_ne (ODE.IsCaputoIVPSolOn.caputoRegularizedDeriv hsol hs₀)

/-! ### 3. Equilibria, Explicit Jacobian $J(x, y, z)$, and Characteristic Polynomial Invariants -/

/-- The trivial extinction equilibrium $E_0 = (0, 0, 0)$. -/
def E₀ : Fin 3 → ℝ := ![0, 0, 0]

@[grind =] lemma E₀_def : E₀ = ![0, 0, 0] := rfl

@[simp] theorem E₀_apply_zero : E₀ 0 = 0 := rfl
@[simp] theorem E₀_apply_one : E₀ 1 = 0 := rfl
@[simp] theorem E₀_apply_two : E₀ 2 = 0 := rfl

/-- `E₀` equals `0 : Fin 3 → ℝ`. -/
theorem E₀_eq_zero : E₀ = 0 := funext <| forall_fin3 rfl rfl rfl

/-- The axial predator-free equilibrium $E_1 = (1, 0, 0)$. -/
def E₁ : Fin 3 → ℝ := ![1, 0, 0]

@[grind =] lemma E₁_def : E₁ = ![1, 0, 0] := rfl

@[simp] theorem E₁_apply_zero : E₁ 0 = 1 := rfl
@[simp] theorem E₁_apply_one : E₁ 1 = 0 := rfl
@[simp] theorem E₁_apply_two : E₁ 2 = 0 := rfl

/-- Prey coordinate $\bar{x} = c / (2 b)$ of the planar boundary equilibrium $E_2$ under the
tangency condition $c^2 - 4 a b^2 = 0$. -/
noncomputable def Params.planarX (P : Params) : ℝ := P.c / (2 * P.b)

lemma Params.planarX_def (P : Params) : P.planarX = P.c / (2 * P.b) := rfl

/-- Intermediate predator coordinate $\bar{y} = \frac{1}{s} (1 - \bar{x}) (a + \bar{x}^2)$ of the
planar boundary equilibrium $E_2$. -/
noncomputable def Params.planarY (P : Params) : ℝ :=
  (1 / P.s) * (1 - P.planarX) * (P.a + P.planarX ^ 2)

lemma Params.planarY_def (P : Params) :
    P.planarY = (1 / P.s) * (1 - P.planarX) * (P.a + P.planarX ^ 2) := rfl

/-- The planar top-predator-free candidate equilibrium $E_2 = (\bar{x}, \bar{y}, 0)$. -/
noncomputable def Params.E₂ (P : Params) : Fin 3 → ℝ :=
  ![P.planarX, P.planarY, 0]

lemma Params.E₂_def (P : Params) : P.E₂ = ![P.planarX, P.planarY, 0] := rfl

@[simp] theorem Params.E₂_apply_zero (P : Params) : P.E₂ 0 = P.planarX := rfl
@[simp] theorem Params.E₂_apply_one (P : Params) : P.E₂ 1 = P.planarY := rfl
@[simp] theorem Params.E₂_apply_two (P : Params) : P.E₂ 2 = 0 := rfl

/-- Intermediate predator density $y^* = q / p - r$ at any interior equilibrium. -/
noncomputable def Params.ystar (P : Params) : ℝ := P.q / P.p - P.r

lemma Params.ystar_def (P : Params) : P.ystar = P.q / P.p - P.r := rfl

/-- Monic cubic polynomial $x^3 - x^2 + a x + (s y^* - a)$ governing the prey density $x^*$ at an
interior equilibrium. -/
noncomputable def Params.interiorCubic (P : Params) (x : ℝ) : ℝ :=
  x ^ 3 - x ^ 2 + P.a * x + (P.s * P.ystar - P.a)

lemma Params.interiorCubic_def (P : Params) (x : ℝ) :
    P.interiorCubic x = x ^ 3 - x ^ 2 + P.a * x + (P.s * P.ystar - P.a) := rfl

/-- Top predator density $z^*(x) = \bigl(-b + \frac{c x}{a + x^2}\bigr)(y^* + d)$ as a function of
the interior prey root $x$. -/
noncomputable def Params.zstarOf (P : Params) (x : ℝ) : ℝ :=
  (-P.b + P.c * x / (P.a + x ^ 2)) * (P.ystar + P.d)

lemma Params.zstarOf_def (P : Params) (x : ℝ) :
    P.zstarOf x = (-P.b + P.c * x / (P.a + x ^ 2)) * (P.ystar + P.d) := rfl

/-- Equilibrium point predicate $F_P(u) = 0$ for the dimensionless vector field. -/
def Params.IsEquilibrium (P : Params) (u : Fin 3 → ℝ) : Prop :=
  P.vectorField u = 0

@[simp, grind =] theorem Params.isEquilibrium_iff {P : Params} {u : Fin 3 → ℝ} :
    P.IsEquilibrium u ↔ P.vectorField u = 0 := Iff.rfl

/-- Interior coexistence equilibrium predicate: $u \in \mathrm{Int}(\mathbb{R}^3_+)$ and
$F_P(u) = 0$. -/
def Params.IsInteriorEq (P : Params) (u : Fin 3 → ℝ) : Prop :=
  u ∈ posOctant ∧ P.IsEquilibrium u

@[simp, grind =] theorem Params.isInteriorEq_iff {P : Params} {u : Fin 3 → ℝ} :
    P.IsInteriorEq u ↔ u ∈ posOctant ∧ P.IsEquilibrium u := Iff.rfl

/-- Explicit $3 \times 3$ Jacobian matrix $J(x, y, z)$ of `P.vectorField`. -/
noncomputable def Params.jacobian (P : Params) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 - 2 * u 0 - P.s * u 1 * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2,
        -(P.s * u 0 / (P.a + u 0 ^ 2)),
        0],
      ![P.c * u 1 * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2,
        -P.b + P.c * u 0 / (P.a + u 0 ^ 2) - P.d * u 2 / (P.d + u 1) ^ 2,
        -(u 1 / (P.d + u 1))],
      ![0,
        P.q * u 2 ^ 2 / (P.r + u 1) ^ 2,
        2 * u 2 * (P.p - P.q / (u 1 + P.r))]]

lemma Params.jacobian_def (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u = Matrix.of
      ![![1 - 2 * u 0 - P.s * u 1 * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2,
          -(P.s * u 0 / (P.a + u 0 ^ 2)),
          0],
        ![P.c * u 1 * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2,
          -P.b + P.c * u 0 / (P.a + u 0 ^ 2) - P.d * u 2 / (P.d + u 1) ^ 2,
          -(u 1 / (P.d + u 1))],
        ![0,
          P.q * u 2 ^ 2 / (P.r + u 1) ^ 2,
          2 * u 2 * (P.p - P.q / (u 1 + P.r))]] := rfl

@[simp] theorem Params.jacobian_zero_zero (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u 0 0 = 1 - 2 * u 0 - P.s * u 1 * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2 := rfl
@[simp] theorem Params.jacobian_zero_one (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u 0 1 = -(P.s * u 0 / (P.a + u 0 ^ 2)) := rfl
@[simp] theorem Params.jacobian_zero_two (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u 0 2 = 0 := rfl
@[simp] theorem Params.jacobian_one_zero (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u 1 0 = P.c * u 1 * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2 := rfl
@[simp] theorem Params.jacobian_one_one (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u 1 1 =
      -P.b + P.c * u 0 / (P.a + u 0 ^ 2) - P.d * u 2 / (P.d + u 1) ^ 2 := rfl
@[simp] theorem Params.jacobian_one_two (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u 1 2 = -(u 1 / (P.d + u 1)) := rfl
@[simp] theorem Params.jacobian_two_zero (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u 2 0 = 0 := rfl
@[simp] theorem Params.jacobian_two_one (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u 2 1 = P.q * u 2 ^ 2 / (P.r + u 1) ^ 2 := rfl
@[simp] theorem Params.jacobian_two_two (P : Params) (u : Fin 3 → ℝ) :
    P.jacobian u 2 2 = 2 * u 2 * (P.p - P.q / (u 1 + P.r)) := rfl

/-- $C^1$ regularity of `P.vectorField` at any point $u$ where $a > 0$, $u_1 + d \ne 0$, and
$u_1 + r \ne 0$. -/
theorem Params.contDiffAt_vectorField {P : Params} {u : Fin 3 → ℝ}
    (ha : 0 < P.a) (hyd : u 1 + P.d ≠ 0) (hyr : u 1 + P.r ≠ 0) :
    ContDiffAt ℝ 1 P.vectorField u := by
  have hxa : u 0 ^ 2 + P.a ≠ 0 := by positivity
  have hc0 : ContDiffAt ℝ 1 (fun v : Fin 3 → ℝ ↦ v 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.contDiffAt
  have hc1 : ContDiffAt ℝ 1 (fun v : Fin 3 → ℝ ↦ v 1) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.contDiffAt
  have hc2 : ContDiffAt ℝ 1 (fun v : Fin 3 → ℝ ↦ v 2) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt
  refine contDiffAt_pi.mpr (forall_fin3 ?_ ?_ ?_)
  · simp only [Params.vectorField_apply_zero]
    exact (hc0.mul (contDiffAt_const.sub hc0)).sub
      (((contDiffAt_const.mul hc0).mul hc1).div ((hc0.pow 2).add contDiffAt_const) hxa)
  · simp only [Params.vectorField_apply_one]
    exact (((contDiffAt_const.mul hc0).mul hc1).div ((hc0.pow 2).add contDiffAt_const) hxa
      |>.sub (contDiffAt_const.mul hc1)).sub
      ((hc1.mul hc2).div (hc1.add contDiffAt_const) hyd)
  · simp only [Params.vectorField_apply_two]
    exact (contDiffAt_const.mul (hc2.pow 2)).sub
      ((contDiffAt_const.mul (hc2.pow 2)).div (hc1.add contDiffAt_const) hyr)

/-- **Fréchet derivative of `P.vectorField`**: whenever $a > 0$, $u_1 + d \ne 0$, and
$u_1 + r \ne 0$, `P.vectorField` has Fréchet derivative at $u$ represented by the explicit
$3 \times 3$ Jacobian matrix `P.jacobian u`. -/
theorem Params.hasFDerivAt_vectorField {P : Params} {u : Fin 3 → ℝ}
    (ha : 0 < P.a) (hyd : u 1 + P.d ≠ 0) (hyr : u 1 + P.r ≠ 0) :
    HasFDerivAt P.vectorField (LinearMap.toContinuousLinearMap (P.jacobian u).mulVecLin) u := by
  let π₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let π₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let π₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hxa : u 0 ^ 2 + P.a ≠ 0 := by positivity
  have hax : P.a + u 0 ^ 2 ≠ 0 := by positivity
  have hdy : P.d + u 1 ≠ 0 := by rwa [add_comm]
  have hry : P.r + u 1 ≠ 0 := by rwa [add_comm]
  have h_hol4_1d : HasDerivAt (fun x : ℝ ↦ x / (x ^ 2 + P.a))
      ((P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2) (u 0) := by
    refine ((hasDerivAt_id' (u 0)).fun_div
      ((hasDerivAt_pow 2 (u 0)).add_const P.a) hxa).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h_hol4 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0 / (v 0 ^ 2 + P.a))
      (((P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2) • π₀) u :=
    h_hol4_1d.comp_hasFDerivAt_of_eq u π₀.hasFDerivAt rfl
  have h_hol2_1d : HasDerivAt (fun y : ℝ ↦ y / (y + P.d))
      (P.d / (P.d + u 1) ^ 2) (u 1) := by
    refine ((hasDerivAt_id' (u 1)).fun_div
      ((hasDerivAt_id' (u 1)).add_const P.d) hyd).congr_deriv ?_
    ring
  have h_hol2 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 1 / (v 1 + P.d))
      ((P.d / (P.d + u 1) ^ 2) • π₁) u :=
    h_hol2_1d.comp_hasFDerivAt_of_eq u π₁.hasFDerivAt rfl
  have h_inv_r_1d : HasDerivAt (fun y : ℝ ↦ (y + P.r)⁻¹) (-1 / (P.r + u 1) ^ 2) (u 1) := by
    refine (((hasDerivAt_id' (u 1)).add_const P.r).inv hyr).congr_deriv ?_
    field_simp
    ring
  have h_inv_r : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (v 1 + P.r)⁻¹)
      ((-1 / (P.r + u 1) ^ 2) • π₁) u :=
    h_inv_r_1d.comp_hasFDerivAt_of_eq u π₁.hasFDerivAt rfl
  have h_log_1d : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * u 0) (u 0) := by
    refine ((hasDerivAt_id' (u 0)).fun_mul
      ((hasDerivAt_const (u 0) 1).fun_sub (hasDerivAt_id' (u 0)))).congr_deriv ?_
    ring
  have h_log : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0 * (1 - v 0)) ((1 - 2 * u 0) • π₀) u :=
    h_log_1d.comp_hasFDerivAt_of_eq u π₀.hasFDerivAt rfl
  have h_zsq : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 2 ^ 2) ((2 * u 2) • π₂) u := by
    refine ((hasDerivAt_pow 2 (u 2)).comp_hasFDerivAt_of_eq u π₂.hasFDerivAt rfl).congr_fderiv ?_
    ext w
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  refine hasFDerivAt_pi'' (forall_fin3 ?_ ?_ ?_)
  · have hterm := h_log.sub ((h_hol4.mul π₁.hasFDerivAt).const_mul P.s)
    refine (hterm.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · dsimp only [π₁]
      simp only [Params.vectorField_apply_zero, Pi.sub_apply, Pi.mul_apply,
        ContinuousLinearMap.proj_apply]
      ring
    · ext w
      simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Params.jacobian_zero_zero, Params.jacobian_zero_one,
        Params.jacobian_zero_two, smul_eq_mul, π₀, π₁]
      field_simp
      ring
  · have hterm :=
      (((h_hol4.mul π₁.hasFDerivAt).const_mul P.c).sub (π₁.hasFDerivAt.const_mul P.b)).sub
        (h_hol2.mul π₂.hasFDerivAt)
    refine (hterm.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · dsimp only [π₁, π₂]
      simp only [Params.vectorField_apply_one, Pi.sub_apply, Pi.mul_apply,
        ContinuousLinearMap.proj_apply]
      ring
    · ext w
      simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Params.jacobian_one_zero, Params.jacobian_one_one,
        Params.jacobian_one_two, smul_eq_mul, π₀, π₁, π₂]
      field_simp
      ring
  · have hterm := (h_zsq.const_mul P.p).sub ((h_zsq.mul h_inv_r).const_mul P.q)
    refine (hterm.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · simp only [Params.vectorField_apply_two, Pi.sub_apply, Pi.mul_apply, div_eq_mul_inv]
      ring
    · ext w
      simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Params.jacobian_two_zero, Params.jacobian_two_one,
        Params.jacobian_two_two, smul_eq_mul, π₁, π₂]
      rw [show u 1 + P.r = P.r + u 1 from add_comm _ _]
      field_simp
      ring

/-- Specialization of `Params.contDiffAt_vectorField` to any state in `nonnegOctant` for positive
parameters. -/
theorem Params.IsPositive.contDiffAt_vectorField {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hu : u ∈ nonnegOctant) :
    ContDiffAt ℝ 1 P.vectorField u :=
  P.contDiffAt_vectorField hP.a_pos (by linarith [hu.2.1, hP.d_pos])
    (by linarith [hu.2.1, hP.r_pos])

/-- Specialization of `Params.hasFDerivAt_vectorField` to any state in `nonnegOctant` for positive
parameters. -/
theorem Params.IsPositive.hasFDerivAt_vectorField {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hu : u ∈ nonnegOctant) :
    HasFDerivAt P.vectorField (LinearMap.toContinuousLinearMap (P.jacobian u).mulVecLin) u :=
  P.hasFDerivAt_vectorField hP.a_pos (by linarith [hu.2.1, hP.d_pos])
    (by linarith [hu.2.1, hP.r_pos])

/-- Coefficient $A_1$ of $\xi^2$ in the interior equilibrium characteristic cubic
$F(\xi) = \xi^3 + A_1 \xi^2 + A_2 \xi + A_3$. -/
noncomputable def Params.charA1 (P : Params) (u : Fin 3 → ℝ) : ℝ :=
  -1 + 2 * u 0 + (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) -
    u 1 * u 2 / (u 1 + P.d) ^ 2

lemma Params.charA1_def (P : Params) (u : Fin 3 → ℝ) :
    P.charA1 u = -1 + 2 * u 0 + (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) -
      u 1 * u 2 / (u 1 + P.d) ^ 2 := rfl

/-- Coefficient $A_2$ of $\xi$ in the interior equilibrium characteristic cubic
$F(\xi) = \xi^3 + A_1 \xi^2 + A_2 \xi + A_3$. -/
noncomputable def Params.charA2 (P : Params) (u : Fin 3 → ℝ) : ℝ :=
  (u 1 * u 2 / (u 1 + P.d) ^ 2) *
      (1 - 2 * u 0 - (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2)) +
    P.c * u 0 * (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2 +
    P.p * u 1 * u 2 ^ 2 / ((u 1 + P.d) * (u 1 + P.r))

lemma Params.charA2_def (P : Params) (u : Fin 3 → ℝ) :
    P.charA2 u =
      (u 1 * u 2 / (u 1 + P.d) ^ 2) *
          (1 - 2 * u 0 - (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2)) +
        P.c * u 0 * (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2 +
        P.p * u 1 * u 2 ^ 2 / ((u 1 + P.d) * (u 1 + P.r)) := rfl

/-- Constant term $A_3$ in the interior equilibrium characteristic cubic
$F(\xi) = \xi^3 + A_1 \xi^2 + A_2 \xi + A_3$. -/
noncomputable def Params.charA3 (P : Params) (u : Fin 3 → ℝ) : ℝ :=
  -(P.p * u 1 * u 2 ^ 2 / ((u 1 + P.d) * (u 1 + P.r))) *
    (1 - 2 * u 0 - (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2))

lemma Params.charA3_def (P : Params) (u : Fin 3 → ℝ) :
    P.charA3 u =
      -(P.p * u 1 * u 2 ^ 2 / ((u 1 + P.d) * (u 1 + P.r))) *
        (1 - 2 * u 0 - (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2)) := rfl

/-- Cubic discriminant
$D(F) = 18 A_1 A_2 A_3 + (A_1 A_2)^2 - 4 A_3 A_1^3 - 4 A_2^3 - 27 A_3^2$ of the interior
characteristic polynomial $F(\xi) = \xi^3 + A_1 \xi^2 + A_2 \xi + A_3$. -/
noncomputable def Params.charDiscriminant (P : Params) (u : Fin 3 → ℝ) : ℝ :=
  let A₁ := P.charA1 u
  let A₂ := P.charA2 u
  let A₃ := P.charA3 u
  18 * A₁ * A₂ * A₃ + (A₁ * A₂) ^ 2 - 4 * A₃ * A₁ ^ 3 - 4 * A₂ ^ 3 - 27 * A₃ ^ 2

lemma Params.charDiscriminant_def (P : Params) (u : Fin 3 → ℝ) :
    P.charDiscriminant u =
      18 * P.charA1 u * P.charA2 u * P.charA3 u + (P.charA1 u * P.charA2 u) ^ 2 -
        4 * P.charA3 u * P.charA1 u ^ 3 - 4 * P.charA2 u ^ 3 - 27 * P.charA3 u ^ 2 := rfl

/-! ### 4. Concrete Dimensional Parameter Instances -/

/-- Dimensional parameter set of Section 4, Example 3 ($a_0 = 0.27$, $b_0 = 0.075$, $v_0 = 1$,
$v_1 = 2$, $v_2 = 0.405$, $v_3 = 1$, $d_0 = d_1 = d_2 = 10$, $d_3 = 20$, $a_1 = 0.105$,
$c_3 = 0.047$). -/
noncomputable def example3DimParams : DimParams where
  a₀ := 27 / 100
  b₀ := 75 / 1000
  v₀ := 1
  v₁ := 2
  v₂ := 405 / 1000
  v₃ := 1
  d₀ := 10
  d₁ := 10
  d₂ := 10
  d₃ := 20
  a₁ := 105 / 1000
  c₃ := 47 / 1000

/-- Positivity of `example3DimParams`. -/
theorem example3DimParams_isPositive : example3DimParams.IsPositive := by
  rw [DimParams.isPositive_iff]; norm_num [example3DimParams]

/-- Dimensional parameter set of Section 4, Example 4 ($a_0 = 0.15$, $b_0 = 0.03$, $v_0 = 0.85$,
$v_1 = 2.5$, $v_2 = 2.2$, $v_3 = 1$, $d_0 = d_1 = d_2 = 10$, $d_3 = 20$, $a_1 = 0.001$,
$c_3 = 0.047$). -/
noncomputable def example4DimParams : DimParams where
  a₀ := 15 / 100
  b₀ := 3 / 100
  v₀ := 85 / 100
  v₁ := 25 / 10
  v₂ := 22 / 10
  v₃ := 1
  d₀ := 10
  d₁ := 10
  d₂ := 10
  d₃ := 20
  a₁ := 1 / 1000
  c₃ := 47 / 1000

/-- Positivity of `example4DimParams`. -/
theorem example4DimParams_isPositive : example4DimParams.IsPositive := by
  rw [DimParams.isPositive_iff]; norm_num [example4DimParams]

/-- Dimensional parameter set of Section 4, Example 5 ($a_0 = 0.47$, $b_0 = 0.25$, $v_0 = 1$,
$v_1 = 2$, $v_2 = 0.405$, $v_3 = 1$, $d_0 = d_1 = d_2 = 10$, $d_3 = 20$, $a_1 = 0.105$,
$c_3 = 0.047$). -/
noncomputable def example5DimParams : DimParams where
  a₀ := 47 / 100
  b₀ := 25 / 100
  v₀ := 1
  v₁ := 2
  v₂ := 405 / 1000
  v₃ := 1
  d₀ := 10
  d₁ := 10
  d₂ := 10
  d₃ := 20
  a₁ := 105 / 1000
  c₃ := 47 / 1000

/-- Positivity of `example5DimParams`. -/
theorem example5DimParams_isPositive : example5DimParams.IsPositive := by
  rw [DimParams.isPositive_iff]; norm_num [example5DimParams]

/-- Exact rational positive dimensional parameter set witnessing the global-Lyapunov boundary in
Section 3 (`a₀ = 1`, `b₀ = 1/10`, `v₀ = 1`, `v₁ = 10`, `v₂ = 1`, `v₃ = 3081/100`,
`d₀ = d₁ = 1000`, `d₂ = 20`, `d₃ = 200`, `a₁ = 1/50`, `c₃ = 1/10`). -/
noncomputable def thm5CounterexampleDimParams : DimParams where
  a₀ := 1
  b₀ := 1 / 10
  v₀ := 1
  v₁ := 10
  v₂ := 1
  v₃ := 3081 / 100
  d₀ := 1000
  d₁ := 1000
  d₂ := 20
  d₃ := 200
  a₁ := 1 / 50
  c₃ := 1 / 10

/-- Positivity of `thm5CounterexampleDimParams`. -/
theorem thm5CounterexampleDimParams_isPositive : thm5CounterexampleDimParams.IsPositive := by
  rw [DimParams.isPositive_iff]; norm_num [thm5CounterexampleDimParams]

end Papers.arxiv_2401_06734

end
