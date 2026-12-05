module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower Semicontinuity and Discontinuities of $\alpha$-Brjuno Functions

Formalization of Lemma 2.3 and Section 3 (Subsections 3.1 and 3.4) of Bakhtawar--Carminati--Marmi
(`arXiv:2401.17679v2`, `BCM.tex`):

1. **Smoothness of partial sums and divergence at rationals**: for $\alpha \in \mathbb{Q} \cap
   (0, 1]$, the partial sums $B_\alpha^{(K)}$ are $C^\infty$ (and generalized partial sums
   $B_{\alpha,\nu,u}^{(K)}$ are $C^1$) on an open neighborhood of every irrational point,
   while $B_\alpha(x) \to \top$ and $B_{\alpha,\nu,u}(x) \to \top$ as $x \to r \in \mathbb{Q}$ for
   all $\alpha \in (0, 1]$.
2. **Lower semicontinuity and global minima for rational $\alpha$**: $B_\alpha$ and
   $B_{\alpha,\nu,u}$ are lower semicontinuous on $\mathbb{R}$ when $\alpha \in \mathbb{Q} \cap
   (0, 1]$, and $B_\alpha$ attains its global minimum on $[0, \bar{\alpha}]$ at an interior point
   $x_0 \in (0, \bar{\alpha})$.
3. **Failure of lower semicontinuity at $\alpha = 0$**: Remark 3.11 (`BCM.tex:752-754`) states
   lower semicontinuity of $B_{\alpha,u,\nu}$ on $\mathbb{Q} \cap [0, 1]$, which fails at
   $\alpha = 0$ (`not_lowerSemicontinuous_brjunoFun_zero`,
   `not_lowerSemicontinuousOn_brjunoFun_zero_Ioo`, `not_lowerSemicontinuous_genBrjunoFun_zero`).
   (Irrational-parameter failure in Example 3.4 is formalized in `LSCFailure.lean`.)

## Main declarations

- `IsGenBrjunoWeight`, `genBrjunoPartialSum`, `brjunoFun_eq_genBrjunoFun`: generalized Brjuno
  weights and partial sums.
- `exists_open_contDiffOn_brjunoPartialSum_of_pos`,
  `continuousAt_brjunoPartialSum_of_rat_irrational_of_pos`: smoothness of $B_\alpha^{(K)}$ near
  irrational points for $\alpha \in \mathbb{Q} \cap (0, 1]$.
- `tendsto_brjunoFun_nhds_rat_of_pos`, `tendsto_genBrjunoFun_nhds_rat_of_pos`: divergence to $\top$
  at every rational number for $\alpha \in (0, 1]$.
- `brjunoFun_lowerSemicontinuous_of_pos`, `brjunoFun_lowerSemicontinuousOn_Ioo_of_pos`,
  `genBrjunoFun_lowerSemicontinuous_of_pos`: lower semicontinuity for $\alpha \in \mathbb{Q} \cap
  (0, 1]$.
- `exists_isMinOn_brjunoFun_Ioo_alphaBar`, `exists_isMinOn_brjunoFun_Icc_alphaBar`,
  `exists_isMinOn_brjunoFun_Ioo`, `exists_isMinOn_brjunoFun_Icc`: existence of global minima on
  $[0, \bar{\alpha}]$ (and $[0, \alpha]$ for $\alpha \ge 1/2$).
- `not_lowerSemicontinuous_brjunoFun_zero`, `not_lowerSemicontinuousOn_brjunoFun_zero_Ioo`,
  `not_lowerSemicontinuous_genBrjunoFun_zero`: failure of lower semicontinuity at $\alpha = 0$.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`, Sections 2–3):
- Lemma 2.3 (`\label{P1}`, `481-485`): `tendsto_brjunoFun_nhds_rat_of_pos`,
  `tendsto_brjunoFun_nhds_rat`.
- Lemma 3.1 (`524-526`): `contDiffAt_brjunoPartialSum_of_rat_irrational_of_pos`,
  `exists_open_contDiffOn_brjunoPartialSum_of_pos`,
  `continuousAt_brjunoPartialSum_of_rat_irrational_of_pos`.
- Proposition 3.2 (`\label{LSCa}`, `533-535`): `brjunoFun_lowerSemicontinuous_of_pos`,
  `brjunoFun_lowerSemicontinuousOn_Ioo_of_pos`.
- Corollary 3.3 (`547-549`): `exists_isMinOn_brjunoFun_Ioo_alphaBar`,
  `exists_isMinOn_brjunoFun_Icc_alphaBar`, `exists_isMinOn_brjunoFun_Ioo`,
  `exists_isMinOn_brjunoFun_Icc`.
- Remark 3.10 (`\label{ch}`, `746-748`): `tendsto_genBrjunoFun_nhds_rat_of_pos`,
  `tendsto_genBrjunoFun_nhds_rat`.
- Remark 3.11 (`752-754`): `genBrjunoFun_lowerSemicontinuous_of_pos` (sharp domain
  $\mathbb{Q} \cap (0, 1]$), `not_lowerSemicontinuous_brjunoFun_zero`,
  `not_lowerSemicontinuousOn_brjunoFun_zero_Ioo`, `not_lowerSemicontinuous_genBrjunoFun_zero`.

## Formalization notes

In `BCM.tex:752-754`, Remark 3.11 states that $B_{\alpha, u, \nu}$
is lower semicontinuous for all $\alpha \in \mathbb{Q} \cap [0, 1]$. At $\alpha = 0$, the sequence
$x_N = 1 - (N + 1 + g)^{-1} \to 1$ has $B_0(x_N)$ uniformly bounded above while $B_0(1) = \top$
(and $y_N = (2 + (N + 1 + g)^{-1})^{-1} \to 1/2$ has $B_0(y_N)$ bounded while $B_0(1/2) = \top$),
refuted by `not_lowerSemicontinuous_brjunoFun_zero`, `not_lowerSemicontinuousOn_brjunoFun_zero_Ioo`,
and `not_lowerSemicontinuous_genBrjunoFun_zero`; the sharp parameter domain is $\mathbb{Q} \cap
(0, 1]$ (`genBrjunoFun_lowerSemicontinuous_of_pos`). Also `BCM.tex:534` (Proposition 3.2) prints
$\alpha \in \mathbb{Q}$ under the subsection heading $\alpha \in (0, 1] \cap \mathbb{Q}$
(`BCM.tex:522`).
-/

public section

open Filter Finset Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_17679

/-! ### Generalized Brjuno Weights and Partial Sums -/

section GeneralizedSetup

/-- Admissibility condition for a generalized Brjuno weight $u : (0, 1) \to (0, \infty)$:
positivity and $C^1$ regularity on $(0, 1)$ together with $\lim_{x \to 0^+} u(x) = +\infty$. -/
def IsGenBrjunoWeight (u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) ∧
    ContDiffOn ℝ 1 u (Ioo (0 : ℝ) 1) ∧
    Tendsto u (nhdsWithin 0 (Ioi 0)) atTop

theorem isGenBrjunoWeight_def (u : ℝ → ℝ) :
    IsGenBrjunoWeight u ↔
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) ∧
        ContDiffOn ℝ 1 u (Ioo (0 : ℝ) 1) ∧
        Tendsto u (nhdsWithin 0 (Ioi 0)) atTop :=
  Iff.rfl

/-- Partial sum $B_{\alpha, \nu, u}^{(K)}(x) = \sum_{j=0}^{K} \beta_{j-1}^\nu(x) u(x_j)$. -/
noncomputable def genBrjunoPartialSum (α : ℝ) (ν : ℕ) (u : ℝ → ℝ) (x : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), (alphaBeta α x j) ^ ν * u (alphaOrbit α x j)

theorem genBrjunoPartialSum_def (α : ℝ) (ν : ℕ) (u : ℝ → ℝ) (x : ℝ) (K : ℕ) :
    genBrjunoPartialSum α ν u x K =
      ∑ j ∈ Finset.range (K + 1), (alphaBeta α x j) ^ ν * u (alphaOrbit α x j) := by rfl

@[simp]
theorem genBrjunoPartialSum_zero (α : ℝ) (ν : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    genBrjunoPartialSum α ν u x 0 = u (alphaOrbit α x 0) := by
  simp [genBrjunoPartialSum_def]

theorem genBrjunoPartialSum_succ (α : ℝ) (ν : ℕ) (u : ℝ → ℝ) (x : ℝ) (K : ℕ) :
    genBrjunoPartialSum α ν u x (K + 1) =
      genBrjunoPartialSum α ν u x K +
        (alphaBeta α x (K + 1)) ^ ν * u (alphaOrbit α x (K + 1)) := by
  rw [genBrjunoPartialSum_def, genBrjunoPartialSum_def, Finset.sum_range_succ]

/-- The classical $\alpha$-Brjuno weight $u(x) = -\log x$ satisfies `IsGenBrjunoWeight`. -/
theorem isGenBrjunoWeight_neg_log : IsGenBrjunoWeight (fun x ↦ -Real.log x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact neg_pos.mpr (Real.log_neg hx.1 hx.2)
  · exact ((Real.contDiffOn_log.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').neg).of_le le_top
  · exact Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- The $\alpha$-Brjuno function coincides with `genBrjunoFun α 1 (fun x ↦ -Real.log x)`. -/
theorem brjunoFun_eq_genBrjunoFun (α x : ℝ) :
    brjunoFun α x = genBrjunoFun α 1 (fun t ↦ -Real.log t) x := by
  by_cases hx : Irrational x
  · rw [brjunoFun_of_irrational hx, genBrjunoFun_def]
    simp only [hx, ↓reduceIte, pow_one, one_div, Real.log_inv]
  · rw [brjunoFun_of_not_irrational hx, genBrjunoFun_of_not_irrational hx]

end GeneralizedSetup

/-! ### Local Smoothness of Partial Sums near Irrational Points (Lemma 3.1) -/

section Smoothness

private lemma contDiffAt_abs_sub_floor_of_not_int {c y : ℝ}
    (hy_int : ∀ m : ℤ, y ≠ m) (hyc_int : ∀ m : ℤ, y - c + 1 ≠ m) :
    ContDiffAt ℝ ⊤ (fun z : ℝ ↦ |z - (⌊z - c + 1⌋ : ℝ)|) y := by
  set m : ℤ := ⌊y - c + 1⌋
  have hlo : (m : ℝ) < y - c + 1 :=
    lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hyc_int m))
  have hhi : y - c + 1 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hfl_eq : ∀ z ∈ Ioo ((m : ℝ) + c - 1) ((m : ℝ) + c), ⌊z - c + 1⌋ = m := by
    intro z hz
    exact Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rcases lt_or_gt_of_ne (hy_int m) with hlt | hgt
  · have hopen : IsOpen (Ioo ((m : ℝ) + c - 1) ((m : ℝ) + c) ∩ Iio (m : ℝ)) :=
      isOpen_Ioo.inter isOpen_Iio
    have hymem : y ∈ Ioo ((m : ℝ) + c - 1) ((m : ℝ) + c) ∩ Iio (m : ℝ) :=
      ⟨⟨by linarith, by linarith⟩, hlt⟩
    have hcongr : (fun z : ℝ ↦ |z - (⌊z - c + 1⌋ : ℝ)|) =ᶠ[nhds y] fun z ↦ (m : ℝ) - z := by
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hymem) fun z hz ↦ ?_
      rw [hfl_eq z hz.1, abs_of_neg (sub_neg.mpr hz.2), neg_sub]
    exact (contDiffAt_const.sub contDiffAt_id).congr_of_eventuallyEq hcongr
  · have hopen : IsOpen (Ioo ((m : ℝ) + c - 1) ((m : ℝ) + c) ∩ Ioi (m : ℝ)) :=
      isOpen_Ioo.inter isOpen_Ioi
    have hymem : y ∈ Ioo ((m : ℝ) + c - 1) ((m : ℝ) + c) ∩ Ioi (m : ℝ) :=
      ⟨⟨by linarith, by linarith⟩, hgt⟩
    have hcongr : (fun z : ℝ ↦ |z - (⌊z - c + 1⌋ : ℝ)|) =ᶠ[nhds y] fun z ↦ z - (m : ℝ) := by
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hymem) fun z hz ↦ ?_
      rw [hfl_eq z hz.1, abs_of_pos (sub_pos.mpr hz.2)]
    exact (contDiffAt_id.sub contDiffAt_const).congr_of_eventuallyEq hcongr

private lemma contDiffAt_alphaMod_of_rat_irrational (q : ℚ) {y : ℝ} (hy : Irrational y) :
    ContDiffAt ℝ ⊤ (alphaMod (q : ℝ)) y := by
  have h1 : ContDiffAt ℝ ⊤ (fun z : ℝ ↦ |z - (⌊z - alphaBar (q : ℝ) + 1⌋ : ℝ)|) y := by
    refine contDiffAt_abs_sub_floor_of_not_int
      (fun m heq ↦ hy ⟨(m : ℚ), by simpa using heq.symm⟩) fun m heq ↦ ?_
    rcases le_total (q : ℝ) (1 / 2) with hq | hq
    · rw [alphaBar_of_le_half hq] at heq
      exact hy ⟨m - q, by push_cast; linarith⟩
    · rw [alphaBar_of_ge_half hq] at heq
      exact hy ⟨q + m - 1, by push_cast; linarith⟩
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ alphaMod_def (q : ℝ) z)

private lemma contDiffAt_alphaGaussMap_of_rat_irrational (q : ℚ) {y : ℝ} (hy : Irrational y) :
    ContDiffAt ℝ ⊤ (alphaGaussMap (q : ℝ)) y := by
  have h1 : ContDiffAt ℝ ⊤ (fun z : ℝ ↦ |z - (⌊z - (q : ℝ) + 1⌋ : ℝ)|) y⁻¹ :=
    contDiffAt_abs_sub_floor_of_not_int
      (fun m heq ↦ hy.inv ⟨(m : ℚ), by simpa using heq.symm⟩)
      fun m heq ↦ hy.inv ⟨q + m - 1, by push_cast; linarith⟩
  have hinv : ContDiffAt ℝ ⊤ (fun z : ℝ ↦ z⁻¹) y := contDiffAt_id.inv hy.ne_zero
  have hcomp : ContDiffAt ℝ ⊤ (fun z : ℝ ↦ |z⁻¹ - (⌊z⁻¹ - (q : ℝ) + 1⌋ : ℝ)|) y :=
    h1.comp y hinv
  have hcongr : alphaGaussMap (q : ℝ) =ᶠ[nhds y] fun z : ℝ ↦ |z⁻¹ - (⌊z⁻¹ - (q : ℝ) + 1⌋ : ℝ)| :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hy.ne_zero)
      fun _ hz ↦ alphaGaussMap_of_ne_zero hz
  exact hcomp.congr_of_eventuallyEq hcongr

/-- For $\alpha \in \mathbb{Q}$ and irrational $x$, each iterate $x_j$ is smooth at $x$. -/
theorem contDiffAt_alphaOrbit_of_rat_irrational (q : ℚ) {x : ℝ} (hx : Irrational x) (j : ℕ) :
    ContDiffAt ℝ ⊤ (fun z ↦ alphaOrbit (q : ℝ) z j) x := by
  induction j with
  | zero =>
    simpa [alphaOrbit_zero] using contDiffAt_alphaMod_of_rat_irrational q hx
  | succ j ih =>
    have hstep : ContDiffAt ℝ ⊤ (alphaGaussMap (q : ℝ)) (alphaOrbit (q : ℝ) x j) :=
      contDiffAt_alphaGaussMap_of_rat_irrational q (irrational_alphaOrbit hx j)
    simp only [alphaOrbit_succ]
    exact hstep.comp x ih

/-- For $\alpha \in \mathbb{Q}$ and irrational $x$, each orbit product $\beta_{j-1}$ is smooth at
$x$. -/
theorem contDiffAt_alphaBeta_of_rat_irrational (q : ℚ) {x : ℝ} (hx : Irrational x) (j : ℕ) :
    ContDiffAt ℝ ⊤ (fun z ↦ alphaBeta (q : ℝ) z j) x := by
  induction j with
  | zero =>
    simpa [alphaBeta_zero] using contDiffAt_const
  | succ j ih =>
    have horb := contDiffAt_alphaOrbit_of_rat_irrational q hx j
    simpa [alphaBeta_succ] using ih.mul horb

/-- $C^1$ regularity of generalized partial sums $B_{q, \nu, u}^{(K)}$ at irrational points
for $q \in \mathbb{Q} \cap (0, 1]$. -/
theorem contDiffAt_genBrjunoPartialSum_of_rat_irrational_of_pos (q : ℚ)
    (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) (ν : ℕ) {u : ℝ → ℝ}
    (hu : IsGenBrjunoWeight u) {x : ℝ} (hx : Irrational x) (K : ℕ) :
    ContDiffAt ℝ 1 (fun z ↦ genBrjunoPartialSum (q : ℝ) ν u z K) x := by
  have hsum : ContDiffAt ℝ 1
      (fun z ↦ ∑ j ∈ Finset.range (K + 1),
        (alphaBeta (q : ℝ) z j) ^ ν * u (alphaOrbit (q : ℝ) z j)) x := by
    refine ContDiffAt.sum fun j _ ↦ ?_
    have hbeta : ContDiffAt ℝ 1 (fun z ↦ (alphaBeta (q : ℝ) z j) ^ ν) x :=
      ((contDiffAt_alphaBeta_of_rat_irrational q hx j).pow ν).of_le le_top
    have horb_mem : alphaOrbit (q : ℝ) x j ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨alphaOrbit_pos_of_irrational (α := (q : ℝ)) hx j, ?_⟩
      exact lt_of_le_of_ne
        ((alphaOrbit_le_alphaBar (q : ℝ) x j).trans (alphaBar_le_one hα0.le hα1))
        (irrational_alphaOrbit hx j).ne_one
    have hu_at : ContDiffAt ℝ 1 u (alphaOrbit (q : ℝ) x j) :=
      hu.2.1.contDiffAt (isOpen_Ioo.mem_nhds horb_mem)
    have hu_comp : ContDiffAt ℝ 1 (fun z ↦ u (alphaOrbit (q : ℝ) z j)) x :=
      hu_at.comp x ((contDiffAt_alphaOrbit_of_rat_irrational q hx j).of_le le_top)
    exact hbeta.mul hu_comp
  simpa [genBrjunoPartialSum_def] using hsum

/-- $C^1$ regularity of generalized partial sums $B_{q, \nu, u}^{(K)}$ at irrational points
for $q \in \mathbb{Q} \cap [1/2, 1]$. -/
theorem contDiffAt_genBrjunoPartialSum_of_rat_irrational (q : ℚ)
    (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) (ν : ℕ) {u : ℝ → ℝ}
    (hu : IsGenBrjunoWeight u) {x : ℝ} (hx : Irrational x) (K : ℕ) :
    ContDiffAt ℝ 1 (fun z ↦ genBrjunoPartialSum (q : ℝ) ν u z K) x :=
  contDiffAt_genBrjunoPartialSum_of_rat_irrational_of_pos q (by linarith) hα1 ν hu hx K

/-- Lemma 3.1 (pointwise smoothness): for $\alpha \in \mathbb{Q} \cap (0, 1]$ and irrational $x$,
the partial sum $B_\alpha^{(K)}$ is $C^\infty$ at $x$. -/
theorem contDiffAt_brjunoPartialSum_of_rat_irrational_of_pos (q : ℚ)
    (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) {x : ℝ} (hx : Irrational x) (K : ℕ) :
    ContDiffAt ℝ ⊤ (fun z ↦ brjunoPartialSum (q : ℝ) z K) x := by
  have hsum : ContDiffAt ℝ ⊤
      (fun z ↦ ∑ j ∈ Finset.range (K + 1),
        alphaBeta (q : ℝ) z j * (-Real.log (alphaOrbit (q : ℝ) z j))) x := by
    refine ContDiffAt.sum fun j _ ↦ ?_
    have horb_mem : alphaOrbit (q : ℝ) x j ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨alphaOrbit_pos_of_irrational (α := (q : ℝ)) hx j, ?_⟩
      exact lt_of_le_of_ne
        ((alphaOrbit_le_alphaBar (q : ℝ) x j).trans (alphaBar_le_one hα0.le hα1))
        (irrational_alphaOrbit hx j).ne_one
    have hlog_at : ContDiffAt ℝ ⊤ Real.log (alphaOrbit (q : ℝ) x j) :=
      (Real.contDiffOn_log.mono fun _ (hz : _ ∈ Ioo (0 : ℝ) 1) ↦ hz.1.ne').contDiffAt
        (isOpen_Ioo.mem_nhds horb_mem)
    exact (contDiffAt_alphaBeta_of_rat_irrational q hx j).mul
      (hlog_at.comp x (contDiffAt_alphaOrbit_of_rat_irrational q hx j)).neg
  have heq : (fun z ↦ ∑ j ∈ Finset.range (K + 1),
      alphaBeta (q : ℝ) z j * (-Real.log (alphaOrbit (q : ℝ) z j))) =
      (fun z ↦ brjunoPartialSum (q : ℝ) z K) := by
    ext z; simp [brjunoPartialSum_def, one_div, Real.log_inv]
  rwa [heq] at hsum

/-- Lemma 3.1 (pointwise smoothness): for $\alpha \in \mathbb{Q} \cap [1/2, 1]$ and irrational $x$,
the partial sum $B_\alpha^{(K)}$ is $C^\infty$ at $x$. -/
theorem contDiffAt_brjunoPartialSum_of_rat_irrational (q : ℚ)
    (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) {x : ℝ} (hx : Irrational x) (K : ℕ) :
    ContDiffAt ℝ ⊤ (fun z ↦ brjunoPartialSum (q : ℝ) z K) x :=
  contDiffAt_brjunoPartialSum_of_rat_irrational_of_pos q (by linarith) hα1 hx K

/-- Lemma 3.1 (open neighborhood): for $\alpha \in \mathbb{Q} \cap (0, 1]$, every irrational point
$\bar x$ admits an open neighborhood $U$ on which $B_\alpha^{(K)}$ is $C^\infty$. -/
theorem exists_open_contDiffOn_brjunoPartialSum_of_pos (q : ℚ)
    (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) {x : ℝ} (hx : Irrational x) (K : ℕ) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ⊤ (fun z ↦ brjunoPartialSum (q : ℝ) z K) U := by
  obtain ⟨U, hU_nhds, hU_cd⟩ :=
    (contDiffAt_brjunoPartialSum_of_rat_irrational_of_pos q hα0 hα1 hx K).contDiffOn le_rfl
      fun _ ↦ rfl
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_nhds
  exact ⟨V, hV_open, hxV, hU_cd.mono hVU⟩

/-- Lemma 3.1 (open cylinder neighborhood): for $\alpha \in \mathbb{Q} \cap [1/2, 1]$, every
irrational point $\bar x$ admits an open neighborhood $U$ on which $B_\alpha^{(K)}$ is
$C^\infty$. -/
theorem exists_open_contDiffOn_brjunoPartialSum (q : ℚ)
    (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) {x : ℝ} (hx : Irrational x) (K : ℕ) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ⊤ (fun z ↦ brjunoPartialSum (q : ℝ) z K) U :=
  exists_open_contDiffOn_brjunoPartialSum_of_pos q (by linarith) hα1 hx K

/-- Continuity of $B_\alpha^{(K)}$ at every irrational point when $\alpha \in \mathbb{Q} \cap
(0, 1]$. -/
theorem continuousAt_brjunoPartialSum_of_rat_irrational_of_pos (q : ℚ)
    (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) {x : ℝ} (hx : Irrational x) (K : ℕ) :
    ContinuousAt (fun z ↦ brjunoPartialSum (q : ℝ) z K) x :=
  (contDiffAt_brjunoPartialSum_of_rat_irrational_of_pos q hα0 hα1 hx K).continuousAt

/-- Continuity of $B_\alpha^{(K)}$ at every irrational point when $\alpha \in \mathbb{Q} \cap
[1/2, 1]$. -/
theorem continuousAt_brjunoPartialSum_of_rat_irrational (q : ℚ)
    (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) {x : ℝ} (hx : Irrational x) (K : ℕ) :
    ContinuousAt (fun z ↦ brjunoPartialSum (q : ℝ) z K) x :=
  continuousAt_brjunoPartialSum_of_rat_irrational_of_pos q (by linarith) hα1 hx K

end Smoothness

/-! ### Divergence at Rational Points (Lemma 2.3 `\label{P1}` and Remark 3.10 `\label{ch}`) -/

section RationalDivergence

private lemma alphaSign_eq_one_or_neg_one (α x : ℝ) (n : ℕ) :
    alphaSign α x n = 1 ∨ alphaSign α x n = -1 := by
  cases n with
  | zero => simp only [alphaSign_zero]; split_ifs <;> simp
  | succ k => simp only [alphaSign_succ]; split_ifs <;> simp

private lemma alphaSign_eq_one_of_alphaDigit_eq_one {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) (hd : alphaDigit α x (n + 1) = 1) :
    alphaSign α x (n + 1) = 1 := by
  have hn0 : alphaOrbit α x n ≠ 0 := (irrational_alphaOrbit hx n).ne_zero
  have hn_pos : 0 < alphaOrbit α x n := alphaOrbit_pos_of_irrational (α := α) hx n
  have hn_lt : alphaOrbit α x n < 1 :=
    lt_of_le_of_ne ((alphaOrbit_le_alphaBar α x n).trans (alphaBar_le_one hα0.le hα1))
      (irrational_alphaOrbit hx n).ne_one
  have hinv : (1 : ℝ) ≤ (alphaOrbit α x n)⁻¹ := (one_le_inv₀ hn_pos).mpr hn_lt.le
  simp only [alphaSign_succ, hn0, ↓reduceIte, hd, Int.cast_one, hinv]

private lemma orbit_le_one_sub_of_alphaSign_eq_neg_one {α x : ℝ}
    (hx : Irrational x) (n : ℕ) (hs : alphaSign α x (n + 1) = -1) :
    alphaOrbit α x (n + 1) ≤ 1 - α := by
  have hn0 : alphaOrbit α x n ≠ 0 := (irrational_alphaOrbit hx n).ne_zero
  have hfl : (alphaDigit α x (n + 1) : ℝ) ≤ (alphaOrbit α x n)⁻¹ - α + 1 := by
    simp only [alphaDigit_succ, hn0, ↓reduceIte]
    exact Int.floor_le _
  have hinv : (alphaOrbit α x n)⁻¹ =
      (alphaDigit α x (n + 1) : ℝ) - alphaOrbit α x (n + 1) := by
    rw [inv_alphaOrbit_eq_digit_add_sign_mul hn0, hs]
    push_cast
    ring
  linarith

private lemma two_le_alphaDigit_of_alphaSign_eq_neg_one {α x : ℝ}
    (hx : Irrational x) (n : ℕ) (hs : alphaSign α x (n + 1) = -1) :
    2 ≤ alphaDigit α x (n + 2) := by
  have hle : alphaOrbit α x (n + 1) ≤ 1 - α :=
    orbit_le_one_sub_of_alphaSign_eq_neg_one hx n hs
  have hpos : 0 < alphaOrbit α x (n + 1) := alphaOrbit_pos_of_irrational (α := α) hx (n + 1)
  have hn0 : alphaOrbit α x (n + 1) ≠ 0 := hpos.ne'
  have h1α : 0 < 1 - α := by linarith
  have hinv_le : (1 - α)⁻¹ ≤ (alphaOrbit α x (n + 1))⁻¹ := inv_anti₀ hpos hle
  have hadd : 1 + α ≤ (1 - α)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1α]
    nlinarith [sq_nonneg α]
  simp only [alphaDigit_succ, hn0, ↓reduceIte, Int.le_floor]
  push_cast
  linarith

private lemma alphaDenSeq_props {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : Irrational x) :
    ∀ n : ℕ, 1 ≤ alphaDenSeq α x n ∧
      (n = 0 ∨ (n = 1 ∧ alphaDenSeq α x 1 = 1 ∧ alphaSign α x 1 = 1) ∨
        alphaDenPrev α x n < alphaDenSeq α x n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [alphaDenSeq_zero]
      exact ⟨le_rfl, Or.inl rfl⟩
    | succ k =>
      have ha : 1 ≤ alphaDigit α x (k + 1) :=
        one_le_alphaDigit_succ_of_le_alphaBar hα0.le hα1
          (alphaOrbit_pos_of_irrational (α := α) hx k)
      cases k with
      | zero =>
        have ha1 : 1 ≤ alphaDigit α x 1 := by simpa using ha
        have hq1 : alphaDenSeq α x 1 = alphaDigit α x 1 := by
          rw [alphaDenSeq_succ, alphaDenSeq_zero, alphaDenPrev_zero]
          ring
        have hge1 : 1 ≤ alphaDenSeq α x 1 := by omega
        rcases eq_or_lt_of_le hge1 with h1 | hgt1
        · refine ⟨hge1, Or.inr (Or.inl ⟨rfl, h1.symm, ?_⟩)⟩
          exact alphaSign_eq_one_of_alphaDigit_eq_one hα0 hα1 hx 0
            (by simpa [hq1] using h1.symm)
        · refine ⟨hge1, Or.inr (Or.inr ?_)⟩
          simpa [alphaDenPrev_succ, alphaDenSeq_zero] using hgt1
      | succ m =>
        have ih_m1 := ih (m + 1) (by omega)
        have ih_m := ih m (by omega)
        have hrec : alphaDenSeq α x (m + 2) =
            alphaDigit α x (m + 2) * alphaDenSeq α x (m + 1) +
              alphaSign α x (m + 1) * alphaDenPrev α x (m + 1) :=
          alphaDenSeq_succ α x (m + 1)
        have hprev_eq : alphaDenPrev α x (m + 2) = alphaDenSeq α x (m + 1) :=
          alphaDenPrev_succ α x (m + 1)
        rcases alphaSign_eq_one_or_neg_one α x (m + 1) with hs1 | hsm1
        · have hgt : alphaDenSeq α x (m + 1) < alphaDenSeq α x (m + 2) := by
            rw [hrec, hs1, alphaDenPrev_succ]
            nlinarith [ih_m1.1, ih_m.1]
          have hge_m2 : 1 ≤ alphaDenSeq α x (m + 2) := by
            have := ih_m1.1; omega
          exact ⟨hge_m2, Or.inr (Or.inr (hprev_eq ▸ hgt))⟩
        · have ha2 : 2 ≤ alphaDigit α x (m + 2) :=
            two_le_alphaDigit_of_alphaSign_eq_neg_one hx m hsm1
          have hlt_prev : alphaDenPrev α x (m + 1) < alphaDenSeq α x (m + 1) := by
            rcases ih_m1.2 with h0 | ⟨hm1, _, hs_eq⟩ | hlt
            · omega
            · obtain rfl : m = 0 := by omega
              rw [hs_eq] at hsm1
              norm_num at hsm1
            · exact hlt
          have hgt : alphaDenSeq α x (m + 1) < alphaDenSeq α x (m + 2) := by
            rw [hrec, hsm1]
            nlinarith [ih_m1.1]
          have hge_m2 : 1 ≤ alphaDenSeq α x (m + 2) := by
            have := ih_m1.1; omega
          exact ⟨hge_m2, Or.inr (Or.inr (hprev_eq ▸ hgt))⟩

private lemma alphaDenSeq_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : Irrational x)
    (n : ℕ) : 1 ≤ alphaDenSeq α x n :=
  (alphaDenSeq_props hα0 hα1 hx n).1

private lemma alphaDenPrev_le_alphaDenSeq {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : alphaDenPrev α x n ≤ alphaDenSeq α x n := by
  rcases (alphaDenSeq_props hα0 hα1 hx n).2 with rfl | ⟨rfl, h1, _⟩ | hlt
  · simp
  · rw [alphaDenPrev_succ, alphaDenSeq_zero, h1]
  · exact hlt.le

private lemma alphaDenSeq_lt_succ {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : Irrational x)
    {n : ℕ} (hn : 1 ≤ n) : alphaDenSeq α x n < alphaDenSeq α x (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases (alphaDenSeq_props hα0 hα1 hx (m + 2)).2 with h0 | ⟨h1, _, _⟩ | hlt
  · omega
  · omega
  · simpa [alphaDenPrev_succ] using hlt

private lemma nat_le_alphaDenSeq {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : Irrational x)
    (n : ℕ) : n ≤ alphaDenSeq α x n := by
  induction n with
  | zero => rw [alphaDenSeq_zero]; omega
  | succ k ih =>
    cases k with
    | zero => exact alphaDenSeq_pos hα0 hα1 hx 1
    | succ m =>
      have hlt := alphaDenSeq_lt_succ hα0 hα1 hx (n := m + 1) (by omega)
      omega

private lemma alphaDen_combo_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : Irrational x)
    (n : ℕ) :
    0 < (alphaDenSeq α x n : ℝ) +
      (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n := by
  have hq : (1 : ℝ) ≤ (alphaDenSeq α x n : ℝ) := by
    exact_mod_cast alphaDenSeq_pos hα0 hα1 hx n
  have hqp : (alphaDenPrev α x n : ℝ) ≤ (alphaDenSeq α x n : ℝ) := by
    exact_mod_cast alphaDenPrev_le_alphaDenSeq hα0 hα1 hx n
  have hqp0 : (0 : ℝ) ≤ (alphaDenPrev α x n : ℝ) := by
    cases n with
    | zero => simp
    | succ k =>
      have : (1 : ℝ) ≤ (alphaDenSeq α x k : ℝ) := by
        exact_mod_cast alphaDenSeq_pos hα0 hα1 hx k
      rw [alphaDenPrev_succ]
      linarith
  have horb_pos : 0 < alphaOrbit α x n := alphaOrbit_pos_of_irrational (α := α) hx n
  have horb_lt : alphaOrbit α x n < 1 :=
    lt_of_le_of_ne ((alphaOrbit_le_alphaBar α x n).trans (alphaBar_le_one hα0.le hα1))
      (irrational_alphaOrbit hx n).ne_one
  rcases alphaSign_eq_one_or_neg_one α x n with hs1 | hsm1
  · rw [hs1, Int.cast_one, mul_one]
    have : 0 ≤ (alphaDenPrev α x n : ℝ) * alphaOrbit α x n := mul_nonneg hqp0 horb_pos.le
    linarith
  · rw [hsm1, Int.cast_neg, Int.cast_one]
    rcases eq_or_lt_of_le hqp0 with h0 | hqp_pos
    · rw [← h0]; linarith
    · have hmul : (alphaDenPrev α x n : ℝ) * alphaOrbit α x n < (alphaDenPrev α x n : ℝ) :=
        mul_lt_of_lt_one_right hqp_pos horb_lt
      linarith

private lemma alphaBeta_le_one_div_alpha_mul_den {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) :
    alphaBeta α x n ≤ 1 / (α * (alphaDenSeq α x n : ℝ)) := by
  cases n with
  | zero =>
    rw [alphaBeta_zero, alphaDenSeq_zero, Int.cast_one, mul_one, le_div_iff₀ hα0]
    linarith
  | succ m =>
    have hmul := alphaBeta_mul_den_eq_orbit (α := α) (x := x) (n := m + 1)
      fun k _ ↦ (irrational_alphaOrbit hx k).ne_zero
    rw [alphaBeta_succ] at hmul
    have horb_pos : 0 < alphaOrbit α x (m + 1) :=
      alphaOrbit_pos_of_irrational (α := α) hx (m + 1)
    have hprod1 : alphaBeta α x (m + 1) *
        ((alphaDenSeq α x (m + 1) : ℝ) +
          (alphaDenPrev α x (m + 1) : ℝ) *
            (alphaSign α x (m + 1) : ℝ) * alphaOrbit α x (m + 1)) = 1 := by
      apply mul_right_cancel₀ horb_pos.ne'
      calc
        alphaBeta α x (m + 1) *
            ((alphaDenSeq α x (m + 1) : ℝ) +
              (alphaDenPrev α x (m + 1) : ℝ) *
                (alphaSign α x (m + 1) : ℝ) * alphaOrbit α x (m + 1)) *
            alphaOrbit α x (m + 1) =
          alphaBeta α x (m + 1) * alphaOrbit α x (m + 1) *
            ((alphaDenSeq α x (m + 1) : ℝ) +
              (alphaDenPrev α x (m + 1) : ℝ) *
                (alphaSign α x (m + 1) : ℝ) * alphaOrbit α x (m + 1)) := by ring
        _ = alphaOrbit α x (m + 1) := hmul
        _ = 1 * alphaOrbit α x (m + 1) := (one_mul _).symm
    have hq_pos : (0 : ℝ) < (alphaDenSeq α x (m + 1) : ℝ) := by
      have : (1 : ℝ) ≤ (alphaDenSeq α x (m + 1) : ℝ) := by
        exact_mod_cast alphaDenSeq_pos hα0 hα1 hx (m + 1)
      linarith
    have hqp : (alphaDenPrev α x (m + 1) : ℝ) ≤ (alphaDenSeq α x (m + 1) : ℝ) := by
      exact_mod_cast alphaDenPrev_le_alphaDenSeq hα0 hα1 hx (m + 1)
    have hqp0 : (0 : ℝ) ≤ (alphaDenPrev α x (m + 1) : ℝ) := by
      rw [alphaDenPrev_succ]
      have : (1 : ℝ) ≤ (alphaDenSeq α x m : ℝ) := by
        exact_mod_cast alphaDenSeq_pos hα0 hα1 hx m
      linarith
    have hden_ge : α * (alphaDenSeq α x (m + 1) : ℝ) ≤
        (alphaDenSeq α x (m + 1) : ℝ) +
          (alphaDenPrev α x (m + 1) : ℝ) *
            (alphaSign α x (m + 1) : ℝ) * alphaOrbit α x (m + 1) := by
      rcases alphaSign_eq_one_or_neg_one α x (m + 1) with hs1 | hsm1
      · rw [hs1, Int.cast_one, mul_one]
        have hmul0 : 0 ≤ (alphaDenPrev α x (m + 1) : ℝ) * alphaOrbit α x (m + 1) :=
          mul_nonneg hqp0 horb_pos.le
        have hαq : α * (alphaDenSeq α x (m + 1) : ℝ) ≤ (alphaDenSeq α x (m + 1) : ℝ) :=
          mul_le_of_le_one_left hq_pos.le hα1
        linarith
      · have horb_le : alphaOrbit α x (m + 1) ≤ 1 - α :=
          orbit_le_one_sub_of_alphaSign_eq_neg_one hx m hsm1
        rw [hsm1, Int.cast_neg, Int.cast_one]
        have hmul_le : (alphaDenPrev α x (m + 1) : ℝ) * alphaOrbit α x (m + 1) ≤
            (alphaDenSeq α x (m + 1) : ℝ) * (1 - α) :=
          mul_le_mul hqp horb_le horb_pos.le hq_pos.le
        linarith
    have hbeta0 : 0 ≤ alphaBeta α x (m + 1) := alphaBeta_nonneg α x (m + 1)
    have hle1 : alphaBeta α x (m + 1) * (α * (alphaDenSeq α x (m + 1) : ℝ)) ≤ 1 := by
      calc
        alphaBeta α x (m + 1) * (α * (alphaDenSeq α x (m + 1) : ℝ)) ≤
          alphaBeta α x (m + 1) *
            ((alphaDenSeq α x (m + 1) : ℝ) +
              (alphaDenPrev α x (m + 1) : ℝ) *
                (alphaSign α x (m + 1) : ℝ) * alphaOrbit α x (m + 1)) :=
          mul_le_mul_of_nonneg_left hden_ge hbeta0
        _ = 1 := hprod1
    rwa [le_div_iff₀ (mul_pos hα0 hq_pos)]

private lemma convergent_not_both_eq_rat (α x : ℝ) (r : ℚ) (n : ℕ) :
    ¬ (alphaDenSeq α x n * r.num = alphaNumSeq α x n * (r.den : ℤ) ∧
       alphaDenSeq α x (n + 1) * r.num = alphaNumSeq α x (n + 1) * (r.den : ℤ)) := by
  rintro ⟨h0, h1⟩
  have hdet := alphaDenSeq_mul_numPrev_sub α x (n + 1)
  rw [alphaNumPrev_succ, alphaDenPrev_succ] at hdet
  have hzero : (alphaDenSeq α x (n + 1) * alphaNumSeq α x n -
      alphaNumSeq α x (n + 1) * alphaDenSeq α x n) * (r.den : ℤ) = 0 := by
    calc
      (alphaDenSeq α x (n + 1) * alphaNumSeq α x n -
          alphaNumSeq α x (n + 1) * alphaDenSeq α x n) * (r.den : ℤ) =
        alphaDenSeq α x (n + 1) * (alphaNumSeq α x n * (r.den : ℤ)) -
          (alphaNumSeq α x (n + 1) * (r.den : ℤ)) * alphaDenSeq α x n := by ring
      _ = alphaDenSeq α x (n + 1) * (alphaDenSeq α x n * r.num) -
          (alphaDenSeq α x (n + 1) * r.num) * alphaDenSeq α x n := by rw [← h0, ← h1]
      _ = 0 := by ring
  rw [hdet] at hzero
  have hq_ne : (r.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hprod_ne : (-1 : ℤ) ^ (n + 1) * ∏ i ∈ Finset.range (n + 1), alphaSign α x i ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ alphaSign_ne_zero α x i
  exact mul_ne_zero hprod_ne hq_ne hzero

private lemma alphaBeta_succ_ge_half_inv_den_of_ne_rat {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (r : ℚ) {k : ℕ}
    (hk_den : (alphaDenSeq α x k : ℝ) * |x - (r : ℝ)| ≤ 1 / (2 * (r.den : ℝ)))
    (hk_ne : alphaDenSeq α x k * r.num ≠ alphaNumSeq α x k * (r.den : ℤ)) :
    1 / (2 * (r.den : ℝ)) ≤ alphaBeta α x (k + 1) := by
  have hq_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hint : (1 : ℝ) ≤ |(alphaDenSeq α x k : ℝ) * (r.num : ℝ) -
      (alphaNumSeq α x k : ℝ) * (r.den : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |alphaDenSeq α x k * r.num - alphaNumSeq α x k * (r.den : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hk_ne)
    exact_mod_cast h1
  have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  have hdiv :
      1 / (r.den : ℝ) ≤ |(alphaDenSeq α x k : ℝ) * (r : ℝ) - (alphaNumSeq α x k : ℝ)| := by
    rw [hr_eq, div_le_iff₀ hq_pos]
    calc
      (1 : ℝ) ≤ |(alphaDenSeq α x k : ℝ) * (r.num : ℝ) -
          (alphaNumSeq α x k : ℝ) * (r.den : ℝ)| := hint
      _ = |((alphaDenSeq α x k : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) -
          (alphaNumSeq α x k : ℝ)) * (r.den : ℝ)| := by
        congr 1; field_simp [hq_pos.ne']
      _ = |(alphaDenSeq α x k : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) -
          (alphaNumSeq α x k : ℝ)| * (r.den : ℝ) := by
        rw [abs_mul, abs_of_pos hq_pos]
  have hbeta_eq : alphaBeta α x (k + 1) =
      |(alphaDenSeq α x k : ℝ) * x - (alphaNumSeq α x k : ℝ)| :=
    alphaBeta_succ_eq_abs_sub (alphaDen_combo_pos hα0 hα1 hx k)
      fun i _ ↦ (irrational_alphaOrbit hx i).ne_zero
  have hqk0 : (0 : ℝ) ≤ (alphaDenSeq α x k : ℝ) := by
    have : (1 : ℝ) ≤ (alphaDenSeq α x k : ℝ) := by
      exact_mod_cast alphaDenSeq_pos hα0 hα1 hx k
    linarith
  have htri : |(alphaDenSeq α x k : ℝ) * (r : ℝ) - (alphaNumSeq α x k : ℝ)| ≤
      (alphaDenSeq α x k : ℝ) * |x - (r : ℝ)| + alphaBeta α x (k + 1) := by
    calc
      |(alphaDenSeq α x k : ℝ) * (r : ℝ) - (alphaNumSeq α x k : ℝ)| =
        |((alphaDenSeq α x k : ℝ) * x - (alphaNumSeq α x k : ℝ)) -
          (alphaDenSeq α x k : ℝ) * (x - (r : ℝ))| := by congr 1; ring
      _ ≤ |(alphaDenSeq α x k : ℝ) * x - (alphaNumSeq α x k : ℝ)| +
          |(alphaDenSeq α x k : ℝ) * (x - (r : ℝ))| := abs_sub _ _
      _ = alphaBeta α x (k + 1) + (alphaDenSeq α x k : ℝ) * |x - (r : ℝ)| := by
        rw [hbeta_eq, abs_mul, abs_of_nonneg hqk0]
      _ = (alphaDenSeq α x k : ℝ) * |x - (r : ℝ)| + alphaBeta α x (k + 1) := add_comm _ _
  have h1 : 1 / (r.den : ℝ) = 1 / (2 * (r.den : ℝ)) + 1 / (2 * (r.den : ℝ)) := by
    field_simp [hq_pos.ne']; ring
  linarith

private lemma alphaBeta_ge_half_inv_den_of_ne_rat {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (r : ℚ) {k : ℕ}
    (hk_den : (alphaDenSeq α x k : ℝ) * |x - (r : ℝ)| ≤ 1 / (2 * (r.den : ℝ)))
    (hk_ne : alphaDenSeq α x k * r.num ≠ alphaNumSeq α x k * (r.den : ℤ)) :
    1 / (2 * (r.den : ℝ)) ≤ alphaBeta α x k := by
  refine (alphaBeta_succ_ge_half_inv_den_of_ne_rat hα0 hα1 hx r hk_den hk_ne).trans ?_
  rw [alphaBeta_succ]
  exact mul_le_of_le_one_right (alphaBeta_nonneg α x k)
    ((alphaOrbit_le_alphaBar α x k).trans (alphaBar_le_one hα0.le hα1))

/-- Remark 3.10: for any $\alpha \in (0, 1]$, $\nu \in \mathbb{N}$, admissible
weight $u$, and rational number $r \in \mathbb{Q}$, $B_{\alpha, \nu, u}(x) \to \top$ as
$x \to r$. -/
theorem tendsto_genBrjunoFun_nhds_rat_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ν : ℕ) {u : ℝ → ℝ} (hu : IsGenBrjunoWeight u) (r : ℚ) :
    Tendsto (genBrjunoFun α ν u) (nhds (r : ℝ)) (nhds ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  set M' : ℝ := (M : ℝ) + 1
  set q : ℝ := (r.den : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr r.pos
  have hq_ge1 : (1 : ℝ) ≤ q := by
    dsimp only [q]
    exact_mod_cast (r.pos : 1 ≤ r.den)
  set B₁ : ℝ := (2 * q) ^ ν * max M' 1
  have hδ₁_ev : ∀ᶠ y in nhdsWithin (0 : ℝ) (Ioi 0), B₁ ≤ u y :=
    (tendsto_atTop.mp hu.2.2) B₁
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hδ₁_ev
  have hδ₁ : ∀ {y : ℝ}, dist y 0 < δ₁ → 0 < y → B₁ ≤ u y := fun hd hy ↦ hδ₁_sub ⟨hd, hy⟩
  set B₂ : ℝ := (4 * q / δ₁) ^ ν * max M' 1
  have hδ₂_ev : ∀ᶠ y in nhdsWithin (0 : ℝ) (Ioi 0), B₂ ≤ u y :=
    (tendsto_atTop.mp hu.2.2) B₂
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hδ₂_ev
  have hδ₂ : ∀ {y : ℝ}, dist y 0 < δ₂ → 0 < y → B₂ ≤ u y := fun hd hy ↦ hδ₂_sub ⟨hd, hy⟩
  set η : ℝ := min (1 / (4 * q)) (min (α * δ₁ / (8 * q ^ 2)) (α * δ₁ * δ₂ / (16 * q ^ 2)))
  have hη_pos : 0 < η := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine Metric.eventually_nhds_iff.mpr ⟨η, hη_pos, fun x hx_dist ↦ ?_⟩
  rw [Real.dist_eq] at hx_dist
  by_cases hx_irr : Irrational x
  · have hx_ne : x ≠ (r : ℝ) := fun h ↦ hx_irr ⟨r, h.symm⟩
    have hd_pos : 0 < |x - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hx_ne)
    have hη1 : |x - (r : ℝ)| < 1 / (4 * q) := lt_of_lt_of_le hx_dist (min_le_left _ _)
    have hη2 : |x - (r : ℝ)| < α * δ₁ / (8 * q ^ 2) :=
      lt_of_lt_of_le hx_dist ((min_le_right _ _).trans (min_le_left _ _))
    have hη3 : |x - (r : ℝ)| < α * δ₁ * δ₂ / (16 * q ^ 2) :=
      lt_of_lt_of_le hx_dist ((min_le_right _ _).trans (min_le_right _ _))
    set T : ℝ := 1 / (2 * q * |x - (r : ℝ)|)
    have hT_gt_one : 1 < T := by
      dsimp only [T]
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hη1
      linarith
    have hex : ∃ n : ℕ, T < (alphaDenSeq α x n : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt T
      refine ⟨N, hN.trans_le ?_⟩
      exact_mod_cast nat_le_alphaDenSeq hα0 hα1 hx_irr N
    let n : ℕ := Nat.find hex
    have hn_spec : T < (alphaDenSeq α x n : ℝ) := Nat.find_spec hex
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, alphaDenSeq_zero, Int.cast_one] at hn_spec
      linarith
    obtain ⟨m, hm_succ⟩ := Nat.exists_eq_add_of_le' hn_pos
    have hn_spec' : T < (alphaDenSeq α x (m + 1) : ℝ) := by rwa [hm_succ] at hn_spec
    have hm_le : (alphaDenSeq α x m : ℝ) ≤ T := by
      have hnot : ¬ T < (alphaDenSeq α x m : ℝ) := Nat.find_min hex (by omega)
      linarith
    have hm_den : (alphaDenSeq α x m : ℝ) * |x - (r : ℝ)| ≤ 1 / (2 * q) := by
      calc
        (alphaDenSeq α x m : ℝ) * |x - (r : ℝ)| ≤ T * |x - (r : ℝ)| :=
          mul_le_mul_of_nonneg_right hm_le hd_pos.le
        _ = 1 / (2 * q) := by
          dsimp only [T]; field_simp [hq_pos.ne', hd_pos.ne']
    have hM_lt_term : ∀ (j : ℕ) (c : ℝ) (hc : 0 < c) (hbeta : c ≤ alphaBeta α x j)
        (hu_lb : (1 / c) ^ ν * max M' 1 ≤ u (alphaOrbit α x j)),
        (M : ℝ≥0∞) < genBrjunoFun α ν u x := by
      intro j c hc hbeta hu_lb
      simp only [genBrjunoFun_def, hx_irr, ↓reduceIte]
      have hlt_coe : (M : ℝ≥0∞) < ((M + 1 : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right M zero_lt_one)
      refine lt_of_lt_of_le hlt_coe (le_trans ?_ (le_tsum _ j))
      have hpow : c ^ ν ≤ (alphaBeta α x j) ^ ν := pow_le_pow_left₀ hc.le hbeta ν
      have hu_nonneg : 0 ≤ u (alphaOrbit α x j) := by
        have horb_mem : alphaOrbit α x j ∈ Ioo (0 : ℝ) 1 :=
          ⟨alphaOrbit_pos_of_irrational (α := α) hx_irr j,
            lt_of_le_of_ne ((alphaOrbit_le_alphaBar α x j).trans (alphaBar_le_one hα0.le hα1))
              (irrational_alphaOrbit hx_irr j).ne_one⟩
        exact (hu.1 _ horb_mem).le
      have hprod : ((M + 1 : ℝ≥0) : ℝ) ≤ (alphaBeta α x j) ^ ν * u (alphaOrbit α x j) := by
        have h1 : ((M + 1 : ℝ≥0) : ℝ) ≤ max M' 1 := by
          push_cast [M']; exact le_max_left _ _
        have h2 : max M' 1 = c ^ ν * ((1 / c) ^ ν * max M' 1) := by
          rw [← mul_assoc, ← mul_pow, mul_one_div_cancel hc.ne', one_pow, one_mul]
        calc
          ((M + 1 : ℝ≥0) : ℝ) ≤ max M' 1 := h1
          _ = c ^ ν * ((1 / c) ^ ν * max M' 1) := h2
          _ ≤ (alphaBeta α x j) ^ ν * u (alphaOrbit α x j) :=
            mul_le_mul hpow hu_lb (by positivity) (pow_nonneg (alphaBeta_nonneg α x j) ν)
      exact ENNReal.coe_le_coe.mpr (by simpa using Real.toNNReal_le_toNNReal hprod)
    have hbeta_succ_bound : alphaBeta α x (m + 1) < (2 * q / α) * |x - (r : ℝ)| := by
      have hb := alphaBeta_le_one_div_alpha_mul_den hα0 hα1 hx_irr (m + 1)
      have hT_lt : 1 / (α * (alphaDenSeq α x (m + 1) : ℝ)) < 1 / (α * T) :=
        div_lt_div_of_pos_left one_pos (by positivity) (mul_lt_mul_of_pos_left hn_spec' hα0)
      have h1T : 1 / (α * T) = (2 * q / α) * |x - (r : ℝ)| := by
        dsimp only [T]; field_simp [hα0.ne', hq_pos.ne', hd_pos.ne']
      linarith
    have h1_div_B₁ : (1 / (1 / (2 * q))) ^ ν * max M' 1 = B₁ := by
      rw [one_div_one_div]
    by_cases hm_eq : alphaDenSeq α x m * r.num = alphaNumSeq α x m * (r.den : ℤ)
    · -- Case 2: p_m / q_m = r
      have hbeta_m_eq : alphaBeta α x (m + 1) = (alphaDenSeq α x m : ℝ) * |x - (r : ℝ)| := by
        rw [alphaBeta_succ_eq_abs_sub (alphaDen_combo_pos hα0 hα1 hx_irr m)
          fun i _ ↦ (irrational_alphaOrbit hx_irr i).ne_zero]
        have hr_eq : (r : ℝ) = (r.num : ℝ) / q := Rat.cast_def r
        have hnum_eq : (alphaNumSeq α x m : ℝ) = (alphaDenSeq α x m : ℝ) * (r : ℝ) := by
          rw [hr_eq, mul_div_assoc', eq_div_iff hq_pos.ne']
          dsimp only [q]
          exact_mod_cast hm_eq.symm
        have hqm0 : (0 : ℝ) ≤ (alphaDenSeq α x m : ℝ) := by
          have : (1 : ℝ) ≤ (alphaDenSeq α x m : ℝ) := by
            exact_mod_cast alphaDenSeq_pos hα0 hα1 hx_irr m
          linarith
        calc
          |(alphaDenSeq α x m : ℝ) * x - (alphaNumSeq α x m : ℝ)| =
            |(alphaDenSeq α x m : ℝ) * (x - (r : ℝ))| := by
            congr 1; rw [hnum_eq]; ring
          _ = (alphaDenSeq α x m : ℝ) * |x - (r : ℝ)| := by
            rw [abs_mul, abs_of_nonneg hqm0]
      by_cases hQ : (alphaDenSeq α x m : ℝ) * |x - (r : ℝ)| ≤ δ₁ / (4 * q)
      · -- Subcase 2a: q_m |x - r| ≤ δ₁ / (4 q), examine index m
        have hbeta_prev : 1 / (2 * q) ≤ alphaBeta α x m := by
          cases m with
          | zero =>
            rw [alphaBeta_zero, div_le_iff₀ (by positivity)]
            linarith
          | succ k =>
            have hk_ne : alphaDenSeq α x k * r.num ≠ alphaNumSeq α x k * (r.den : ℤ) :=
              fun h_eq ↦ convergent_not_both_eq_rat α x r k ⟨h_eq, hm_eq⟩
            have hqk_le : (alphaDenSeq α x k : ℝ) ≤ (alphaDenSeq α x (k + 1) : ℝ) := by
              have : alphaDenSeq α x k ≤ alphaDenSeq α x (k + 1) := by
                simpa [alphaDenPrev_succ] using alphaDenPrev_le_alphaDenSeq hα0 hα1 hx_irr (k + 1)
              exact_mod_cast this
            have hk_den : (alphaDenSeq α x k : ℝ) * |x - (r : ℝ)| ≤ 1 / (2 * (r.den : ℝ)) :=
              le_trans (mul_le_mul_of_nonneg_right hqk_le hd_pos.le) hm_den
            exact alphaBeta_succ_ge_half_inv_den_of_ne_rat hα0 hα1 hx_irr r hk_den hk_ne
        have horb_m_pos : 0 < alphaOrbit α x m := alphaOrbit_pos_of_irrational (α := α) hx_irr m
        have horb_m_lt : alphaOrbit α x m < δ₁ := by
          have hmul_eq : alphaBeta α x m * alphaOrbit α x m =
              (alphaDenSeq α x m : ℝ) * |x - (r : ℝ)| := by
            rw [← alphaBeta_succ, hbeta_m_eq]
          have hstep : (1 / (2 * q)) * alphaOrbit α x m ≤ δ₁ / (4 * q) := by
            calc
              (1 / (2 * q)) * alphaOrbit α x m ≤ alphaBeta α x m * alphaOrbit α x m :=
                mul_le_mul_of_nonneg_right hbeta_prev horb_m_pos.le
              _ = (alphaDenSeq α x m : ℝ) * |x - (r : ℝ)| := hmul_eq
              _ ≤ δ₁ / (4 * q) := hQ
          have hhalf : alphaOrbit α x m ≤ δ₁ / 2 := by
            rw [le_div_iff₀ (by norm_num)]
            have h4q : 0 < 4 * q := by positivity
            have h42 : 4 * q * ((1 / (2 * q)) * alphaOrbit α x m) = 2 * alphaOrbit α x m := by
              field_simp [hq_pos.ne']; ring
            have h41 : 4 * q * (δ₁ / (4 * q)) = δ₁ := by
              field_simp [hq_pos.ne']
            calc
              alphaOrbit α x m * 2 = 4 * q * ((1 / (2 * q)) * alphaOrbit α x m) := by
                linarith [h42]
              _ ≤ 4 * q * (δ₁ / (4 * q)) := mul_le_mul_of_nonneg_left hstep h4q.le
              _ = δ₁ := h41
          linarith
        have hdist_m : dist (alphaOrbit α x m) 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos horb_m_pos]
          exact horb_m_lt
        exact hM_lt_term m (1 / (2 * q)) (by positivity) hbeta_prev
          (h1_div_B₁ ▸ hδ₁ hdist_m horb_m_pos)
      · -- Subcase 2b: δ₁ / (4 q) < β_m(x), examine index m + 1
        push Not at hQ
        have hbeta_m1_gt : δ₁ / (4 * q) < alphaBeta α x (m + 1) := by
          rwa [hbeta_m_eq]
        have horb_m1_pos : 0 < alphaOrbit α x (m + 1) :=
          alphaOrbit_pos_of_irrational (α := α) hx_irr (m + 1)
        have hprod_lt : (δ₁ / (4 * q)) * alphaOrbit α x (m + 1) <
            (δ₁ / (4 * q)) * (δ₂ / 2) := by
          have horb_le1 : alphaOrbit α x (m + 1) ≤ 1 :=
            (alphaOrbit_le_alphaBar α x (m + 1)).trans (alphaBar_le_one hα0.le hα1)
          have h2q : (2 * q / α) * |x - (r : ℝ)| < (δ₁ / (4 * q)) * (δ₂ / 2) := by
            have := mul_lt_mul_of_pos_left hη3 (show 0 < 2 * q / α by positivity)
            calc
              (2 * q / α) * |x - (r : ℝ)| <
                (2 * q / α) * (α * δ₁ * δ₂ / (16 * q ^ 2)) := this
              _ = (δ₁ / (4 * q)) * (δ₂ / 2) := by field_simp [hα0.ne', hq_pos.ne']; ring
          calc
            (δ₁ / (4 * q)) * alphaOrbit α x (m + 1) <
              alphaBeta α x (m + 1) * alphaOrbit α x (m + 1) :=
              mul_lt_mul_of_pos_right hbeta_m1_gt horb_m1_pos
            _ ≤ alphaBeta α x (m + 1) * 1 :=
              mul_le_mul_of_nonneg_left horb_le1 (alphaBeta_nonneg α x (m + 1))
            _ = alphaBeta α x (m + 1) := mul_one _
            _ < (2 * q / α) * |x - (r : ℝ)| := hbeta_succ_bound
            _ < (δ₁ / (4 * q)) * (δ₂ / 2) := h2q
        have horb_m1_lt : alphaOrbit α x (m + 1) < δ₂ := by
          have hlt2 : alphaOrbit α x (m + 1) < δ₂ / 2 :=
            lt_of_mul_lt_mul_left hprod_lt (by positivity)
          linarith
        have hdist_m1 : dist (alphaOrbit α x (m + 1)) 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos horb_m1_pos]
          exact horb_m1_lt
        have h1_div_B₂ : (1 / (δ₁ / (4 * q))) ^ ν * max M' 1 = B₂ := by
          rw [one_div_div]
        exact hM_lt_term (m + 1) (δ₁ / (4 * q)) (by positivity) hbeta_m1_gt.le
          (h1_div_B₂ ▸ hδ₂ hdist_m1 horb_m1_pos)
    · -- Case 1: p_m / q_m ≠ r, examine index m
      have hbeta_m_lb : 1 / (2 * q) ≤ alphaBeta α x m :=
        alphaBeta_ge_half_inv_den_of_ne_rat hα0 hα1 hx_irr r hm_den hm_eq
      have horb_m_pos : 0 < alphaOrbit α x m := alphaOrbit_pos_of_irrational (α := α) hx_irr m
      have hprod_lt : (1 / (2 * q)) * alphaOrbit α x m < (1 / (2 * q)) * (δ₁ / 2) := by
        have h2q : (2 * q / α) * |x - (r : ℝ)| < (1 / (2 * q)) * (δ₁ / 2) := by
          have := mul_lt_mul_of_pos_left hη2 (show 0 < 2 * q / α by positivity)
          calc
            (2 * q / α) * |x - (r : ℝ)| < (2 * q / α) * (α * δ₁ / (8 * q ^ 2)) := this
            _ = (1 / (2 * q)) * (δ₁ / 2) := by field_simp [hα0.ne', hq_pos.ne']; ring
        calc
          (1 / (2 * q)) * alphaOrbit α x m ≤ alphaBeta α x m * alphaOrbit α x m :=
            mul_le_mul_of_nonneg_right hbeta_m_lb horb_m_pos.le
          _ = alphaBeta α x (m + 1) := (alphaBeta_succ α x m).symm
          _ < (2 * q / α) * |x - (r : ℝ)| := hbeta_succ_bound
          _ < (1 / (2 * q)) * (δ₁ / 2) := h2q
      have horb_m_lt : alphaOrbit α x m < δ₁ := by
        have hlt2 : alphaOrbit α x m < δ₁ / 2 :=
          lt_of_mul_lt_mul_left hprod_lt (by positivity)
        linarith
      have hdist_m : dist (alphaOrbit α x m) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos horb_m_pos]
        exact horb_m_lt
      exact hM_lt_term m (1 / (2 * q)) (by positivity) hbeta_m_lb
        (h1_div_B₁ ▸ hδ₁ hdist_m horb_m_pos)
  · rw [genBrjunoFun_of_not_irrational hx_irr]
    exact ENNReal.coe_lt_top

/-- Remark 3.10: for any $\alpha \in [1/2, 1]$, $\nu \in \mathbb{N}$, admissible
weight $u$, and rational number $r \in \mathbb{Q}$, $B_{\alpha, \nu, u}(x) \to \top$ as
$x \to r$. -/
theorem tendsto_genBrjunoFun_nhds_rat {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (ν : ℕ) {u : ℝ → ℝ} (hu : IsGenBrjunoWeight u) (r : ℚ) :
    Tendsto (genBrjunoFun α ν u) (nhds (r : ℝ)) (nhds ⊤) :=
  tendsto_genBrjunoFun_nhds_rat_of_pos (by linarith) hα1 ν hu r

/-- Lemma 2.3: for every $\alpha \in (0, 1]$ and $r \in \mathbb{Q}$,
$B_\alpha(x) \to \top$ as $x \to r$. -/
theorem tendsto_brjunoFun_nhds_rat_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (r : ℚ) :
    Tendsto (brjunoFun α) (nhds (r : ℝ)) (nhds ⊤) := by
  have heq : brjunoFun α = genBrjunoFun α 1 (fun t ↦ -Real.log t) :=
    funext (brjunoFun_eq_genBrjunoFun α)
  rw [heq]
  exact tendsto_genBrjunoFun_nhds_rat_of_pos hα0 hα1 1 isGenBrjunoWeight_neg_log r

/-- Lemma 2.3: for every $\alpha \in [1/2, 1]$ and $r \in \mathbb{Q}$,
$B_\alpha(x) \to \top$ as $x \to r$. -/
theorem tendsto_brjunoFun_nhds_rat {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1) (r : ℚ) :
    Tendsto (brjunoFun α) (nhds (r : ℝ)) (nhds ⊤) :=
  tendsto_brjunoFun_nhds_rat_of_pos (by linarith) hα1 r

end RationalDivergence

/-! ### Lower Semicontinuity and Global Minima for Rational $\alpha$ (Proposition 3.2,
Corollary 3.3, Remark 3.11) -/

section LowerSemicontinuity

private lemma genBrjunoFun_le_ofReal_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ν : ℕ) {u : ℝ → ℝ} (hu : IsGenBrjunoWeight u) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    genBrjunoFun α ν u x ≤ ENNReal.ofReal r ↔
      Irrational x ∧ ∀ K : ℕ, genBrjunoPartialSum α ν u x K ≤ r := by
  constructor
  · intro hle
    have hx_irr : Irrational x := by
      by_contra hnot
      rw [genBrjunoFun_of_not_irrational hnot, top_le_iff] at hle
      exact ENNReal.ofReal_ne_top hle
    refine ⟨hx_irr, fun K ↦ ?_⟩
    simp only [genBrjunoFun_def, hx_irr, ↓reduceIte] at hle
    have hnonneg : ∀ j ∈ Finset.range (K + 1),
        0 ≤ (alphaBeta α x j) ^ ν * u (alphaOrbit α x j) := by
      intro j _
      have horb_mem : alphaOrbit α x j ∈ Ioo (0 : ℝ) 1 :=
        ⟨alphaOrbit_pos_of_irrational (α := α) hx_irr j,
          lt_of_le_of_ne ((alphaOrbit_le_alphaBar α x j).trans (alphaBar_le_one hα0.le hα1))
            (irrational_alphaOrbit hx_irr j).ne_one⟩
      exact mul_nonneg (pow_nonneg (alphaBeta_nonneg α x j) ν) (hu.1 _ horb_mem).le
    have hsum_le : ENNReal.ofReal (genBrjunoPartialSum α ν u x K) ≤ ENNReal.ofReal r := by
      rw [genBrjunoPartialSum_def, ENNReal.ofReal_sum_of_nonneg hnonneg]
      exact (sum_le_tsum (Finset.range (K + 1))).trans hle
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp hsum_le
  · rintro ⟨hx_irr, hK⟩
    simp only [genBrjunoFun_def, hx_irr, ↓reduceIte]
    rw [ENNReal.tsum_eq_iSup_nat, iSup_le_iff]
    intro K
    have hnonneg : ∀ j ∈ Finset.range (K + 1),
        0 ≤ (alphaBeta α x j) ^ ν * u (alphaOrbit α x j) := by
      intro j _
      have horb_mem : alphaOrbit α x j ∈ Ioo (0 : ℝ) 1 :=
        ⟨alphaOrbit_pos_of_irrational (α := α) hx_irr j,
          lt_of_le_of_ne ((alphaOrbit_le_alphaBar α x j).trans (alphaBar_le_one hα0.le hα1))
            (irrational_alphaOrbit hx_irr j).ne_one⟩
      exact mul_nonneg (pow_nonneg (alphaBeta_nonneg α x j) ν) (hu.1 _ horb_mem).le
    calc
      ∑ j ∈ Finset.range K, ENNReal.ofReal ((alphaBeta α x j) ^ ν * u (alphaOrbit α x j)) ≤
        ∑ j ∈ Finset.range (K + 1),
          ENNReal.ofReal ((alphaBeta α x j) ^ ν * u (alphaOrbit α x j)) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ K))
      _ = ENNReal.ofReal (genBrjunoPartialSum α ν u x K) := by
        rw [genBrjunoPartialSum_def, ENNReal.ofReal_sum_of_nonneg hnonneg]
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (hK K)

/-- Remark 3.11 (sharp domain): for any $\alpha \in \mathbb{Q} \cap (0, 1]$, $\nu \in \mathbb{N}$,
and admissible weight $u$, the generalized Brjuno function $B_{\alpha, \nu, u}$ is lower
semicontinuous on $\mathbb{R}$. -/
theorem genBrjunoFun_lowerSemicontinuous_of_pos (q : ℚ) (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1)
    (ν : ℕ) {u : ℝ → ℝ} (hu : IsGenBrjunoWeight u) :
    LowerSemicontinuous (genBrjunoFun (q : ℝ) ν u) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rcases eq_top_or_lt_top c with rfl | hc_lt
  · simp [Set.preimage]
  · set r : ℝ := c.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have hc_eq : c = ENNReal.ofReal r := (ENNReal.ofReal_toReal hc_lt.ne).symm
    rw [hc_eq]
    refine IsSeqClosed.isClosed fun x x₀ hx_mem hx_lim ↦ ?_
    change genBrjunoFun (q : ℝ) ν u x₀ ≤ ENNReal.ofReal r
    have hx_prop : ∀ n : ℕ, Irrational (x n) ∧
        ∀ K : ℕ, genBrjunoPartialSum (q : ℝ) ν u (x n) K ≤ r :=
      fun n ↦ (genBrjunoFun_le_ofReal_iff hα0 hα1 ν hu (x n) hr).mp (hx_mem n)
    have hx₀_irr : Irrational x₀ := by
      by_contra hnot
      simp only [Irrational, Set.mem_range, not_exists, not_forall, not_not] at hnot
      obtain ⟨r₀, rfl⟩ := hnot
      have ht := (tendsto_genBrjunoFun_nhds_rat_of_pos hα0 hα1 ν hu r₀).comp hx_lim
      have hev : ∀ᶠ n in atTop, ENNReal.ofReal r < genBrjunoFun (q : ℝ) ν u (x n) :=
        ht (Ioi_mem_nhds ENNReal.ofReal_lt_top)
      obtain ⟨n, hn⟩ := hev.exists
      exact not_lt_of_ge (hx_mem n) hn
    refine (genBrjunoFun_le_ofReal_iff hα0 hα1 ν hu x₀ hr).mpr ⟨hx₀_irr, fun K ↦ ?_⟩
    have hcont : ContinuousAt (fun z ↦ genBrjunoPartialSum (q : ℝ) ν u z K) x₀ :=
      (contDiffAt_genBrjunoPartialSum_of_rat_irrational_of_pos q hα0 hα1 ν hu hx₀_irr
        K).continuousAt
    exact le_of_tendsto' (hcont.tendsto.comp hx_lim) fun n ↦ (hx_prop n).2 K

/-- Remark 3.11: for any $\alpha \in \mathbb{Q} \cap [1/2, 1]$, $\nu \in \mathbb{N}$, and
admissible weight $u$, the generalized Brjuno function $B_{\alpha, \nu, u}$ is lower
semicontinuous on $\mathbb{R}$. -/
theorem genBrjunoFun_lowerSemicontinuous (q : ℚ) (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1)
    (ν : ℕ) {u : ℝ → ℝ} (hu : IsGenBrjunoWeight u) :
    LowerSemicontinuous (genBrjunoFun (q : ℝ) ν u) :=
  genBrjunoFun_lowerSemicontinuous_of_pos q (by linarith) hα1 ν hu

/-- Proposition 3.2: for every $\alpha \in \mathbb{Q} \cap (0, 1]$, the
$\alpha$-Brjuno function $B_\alpha$ is lower semicontinuous on $\mathbb{R}$. -/
theorem brjunoFun_lowerSemicontinuous_of_pos (q : ℚ) (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) :
    LowerSemicontinuous (brjunoFun (q : ℝ)) := by
  have heq : brjunoFun (q : ℝ) = genBrjunoFun (q : ℝ) 1 (fun t ↦ -Real.log t) :=
    funext (brjunoFun_eq_genBrjunoFun (q : ℝ))
  rw [heq]
  exact genBrjunoFun_lowerSemicontinuous_of_pos q hα0 hα1 1 isGenBrjunoWeight_neg_log

/-- Proposition 3.2: for every $\alpha \in \mathbb{Q} \cap [1/2, 1]$, the
$\alpha$-Brjuno function $B_\alpha$ is lower semicontinuous on $\mathbb{R}$. -/
theorem brjunoFun_lowerSemicontinuous (q : ℚ) (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) :
    LowerSemicontinuous (brjunoFun (q : ℝ)) :=
  brjunoFun_lowerSemicontinuous_of_pos q (by linarith) hα1

/-- Proposition 3.2 (`\label{LSCa}` on $(0, 1)$): for $\alpha \in \mathbb{Q} \cap (0, 1]$,
$B_\alpha$ is lower semicontinuous on $(0, 1)$. -/
theorem brjunoFun_lowerSemicontinuousOn_Ioo_of_pos (q : ℚ) (hα0 : 0 < (q : ℝ))
    (hα1 : (q : ℝ) ≤ 1) :
    LowerSemicontinuousOn (brjunoFun (q : ℝ)) (Ioo 0 1) :=
  (brjunoFun_lowerSemicontinuous_of_pos q hα0 hα1).lowerSemicontinuousOn (Ioo 0 1)

/-- Proposition 3.2 (`\label{LSCa}` on $(0, 1)$): for $\alpha \in \mathbb{Q} \cap [1/2, 1]$,
$B_\alpha$ is lower semicontinuous on $(0, 1)$. -/
theorem brjunoFun_lowerSemicontinuousOn_Ioo (q : ℚ) (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) :
    LowerSemicontinuousOn (brjunoFun (q : ℝ)) (Ioo 0 1) :=
  brjunoFun_lowerSemicontinuousOn_Ioo_of_pos q (by linarith) hα1

/-- Corollary 3.3 (interior minimizer on $[0, \bar{\alpha}]$): for $\alpha \in \mathbb{Q} \cap
(0, 1]$, $B_\alpha$ attains its global minimum on $[0, \bar{\alpha}]$ at an interior point
$x_0 \in (0, \bar{\alpha})$. -/
theorem exists_isMinOn_brjunoFun_Ioo_alphaBar {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) ≤ 1) :
    ∃ x₀ ∈ Ioo (0 : ℝ) (alphaBar (q : ℝ)), ∀ x ∈ Icc (0 : ℝ) (alphaBar (q : ℝ)),
      brjunoFun (q : ℝ) x₀ ≤ brjunoFun (q : ℝ) x := by
  have hlsc : LowerSemicontinuousOn (brjunoFun (q : ℝ)) (Icc (0 : ℝ) 1) :=
    (brjunoFun_lowerSemicontinuous_of_pos q hq0 hq1).lowerSemicontinuousOn (Icc (0 : ℝ) 1)
  obtain ⟨y, hy_mem, hy_min⟩ :=
    hlsc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) isCompact_Icc
  have hbar_pos : 0 < alphaBar (q : ℝ) := alphaBar_pos (q : ℝ)
  have hbar1 : alphaBar (q : ℝ) ≤ 1 := alphaBar_le_one hq0.le hq1
  have hsub_Icc : Icc (0 : ℝ) (alphaBar (q : ℝ)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hbar1
  have hhalf_mem : alphaBar (q : ℝ) / 2 ∈ Ioo (0 : ℝ) (alphaBar (q : ℝ)) :=
    ⟨by linarith, by linarith⟩
  by_cases hy0 : y = 0
  · subst hy0
    refine ⟨alphaBar (q : ℝ) / 2, hhalf_mem, fun x hx ↦ ?_⟩
    have htop : brjunoFun (q : ℝ) 0 ≤ brjunoFun (q : ℝ) x := hy_min (hsub_Icc hx)
    rw [brjunoFun_zero, top_le_iff] at htop
    simp [htop]
  · by_cases hy1 : y = 1
    · subst hy1
      refine ⟨alphaBar (q : ℝ) / 2, hhalf_mem, fun x hx ↦ ?_⟩
      have htop : brjunoFun (q : ℝ) 1 ≤ brjunoFun (q : ℝ) x := hy_min (hsub_Icc hx)
      rw [brjunoFun_one, top_le_iff] at htop
      simp [htop]
    · have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 (Ne.symm hy0)
      have hy_lt1 : y < 1 := lt_of_le_of_ne hy_mem.2 hy1
      rcases lt_trichotomy y (alphaBar (q : ℝ)) with hlt | rfl | hgt
      · exact ⟨y, ⟨hy_pos, hlt⟩, fun x hx ↦ hy_min (hsub_Icc hx)⟩
      · refine ⟨alphaBar (q : ℝ) / 2, hhalf_mem, fun x hx ↦ ?_⟩
        have htop : brjunoFun (q : ℝ) (alphaBar (q : ℝ)) ≤ brjunoFun (q : ℝ) x :=
          hy_min (hsub_Icc hx)
        have hbar_rat : brjunoFun (q : ℝ) (alphaBar (q : ℝ)) = ⊤ := by
          rcases le_total (1 / 2 : ℝ) (q : ℝ) with hge | hle
          · rw [alphaBar_of_ge_half hge, brjunoFun_rat]
          · rw [alphaBar_of_le_half hle,
              show (1 - (q : ℝ)) = ((1 - q : ℚ) : ℝ) by push_cast; ring, brjunoFun_rat]
        rw [hbar_rat, top_le_iff] at htop
        simp [htop]
      · have hsym : brjunoFun (q : ℝ) (1 - y) = brjunoFun (q : ℝ) y := by
          simpa using (brjunoFun_one_sub_of_mem_Ioo_min (x := 1 - y) hq0.le hq1
            (sub_pos.mpr hy_lt1) (by linarith)).symm
        have h1y_lt : 1 - y < alphaBar (q : ℝ) := by
          linarith [one_half_le_alphaBar (q : ℝ)]
        refine ⟨1 - y, ⟨sub_pos.mpr hy_lt1, h1y_lt⟩, fun x hx ↦ ?_⟩
        rw [hsym]
        exact hy_min (hsub_Icc hx)

/-- Corollary 3.3: for every $\alpha \in \mathbb{Q} \cap (0, 1]$, $B_\alpha$ attains its global
minimum on $[0, \bar{\alpha}]$. -/
theorem exists_isMinOn_brjunoFun_Icc_alphaBar {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) ≤ 1) :
    ∃ x₀ ∈ Icc (0 : ℝ) (alphaBar (q : ℝ)),
      IsMinOn (brjunoFun (q : ℝ)) (Icc (0 : ℝ) (alphaBar (q : ℝ))) x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_isMinOn_brjunoFun_Ioo_alphaBar hq0 hq1
  exact ⟨x₀, Ioo_subset_Icc_self hx₀, fun x hx ↦ hmin x hx⟩

/-- Corollary 3.3 (interior minimizer): for $\alpha \in \mathbb{Q} \cap [1/2, 1]$, $B_\alpha$
attains its global minimum on $[0, \alpha]$ at an interior point $x_0 \in (0, \alpha)$. -/
theorem exists_isMinOn_brjunoFun_Ioo (q : ℚ) (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) :
    ∃ x₀ ∈ Ioo (0 : ℝ) (q : ℝ), ∀ x ∈ Icc (0 : ℝ) (q : ℝ),
      brjunoFun (q : ℝ) x₀ ≤ brjunoFun (q : ℝ) x := by
  have hq0 : 0 < (q : ℝ) := by linarith
  simpa [alphaBar_of_ge_half hα0] using exists_isMinOn_brjunoFun_Ioo_alphaBar hq0 hα1

/-- Corollary 3.3: for every $\alpha \in \mathbb{Q} \cap [1/2, 1]$, $B_\alpha$ attains its global
minimum on $[0, \alpha]$. -/
theorem exists_isMinOn_brjunoFun_Icc (q : ℚ) (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1) :
    ∃ x₀ ∈ Icc (0 : ℝ) (q : ℝ), IsMinOn (brjunoFun (q : ℝ)) (Icc (0 : ℝ) (q : ℝ)) x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_isMinOn_brjunoFun_Ioo q hα0 hα1
  exact ⟨x₀, Ioo_subset_Icc_self hx₀, fun x hx ↦ hmin x hx⟩

end LowerSemicontinuity

/-! ### Failure of Lower Semicontinuity at $\alpha = 0$ (Remark 3.11) -/

section ZeroFailure

private noncomputable def zeroLscSeq (N : ℕ) : ℝ :=
  1 - ((N : ℝ) + 1 + goldenInv)⁻¹

private lemma goldenInv_sq_lt_one : goldenInv ^ 2 < 1 :=
  (show goldenInv ^ 2 < goldenInv by rw [goldenInv_sq]; linarith [one_half_lt_goldenInv]).trans
    goldenInv_lt_one

private lemma irrational_zeroLscSeq (N : ℕ) : Irrational (zeroLscSeq N) := by
  have hirr : Irrational goldenInv := by
    rw [goldenInv_eq_goldenRatio_sub_one]
    simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)
  have h1 : Irrational ((N : ℝ) + 1 + goldenInv) := by
    simpa [add_comm, add_assoc] using hirr.add_intCast (N + 1)
  simpa [zeroLscSeq, sub_eq_add_neg, add_comm] using h1.inv.neg.add_intCast 1

private lemma zeroLscSeq_mem_Ioo (N : ℕ) : zeroLscSeq N ∈ Ioo (0 : ℝ) 1 := by
  have hg := goldenInv_pos
  have hd : 1 < (N : ℝ) + 1 + goldenInv := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hinv_pos : 0 < ((N : ℝ) + 1 + goldenInv)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : ((N : ℝ) + 1 + goldenInv)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  exact ⟨by dsimp [zeroLscSeq]; linarith, by dsimp [zeroLscSeq]; linarith⟩

private lemma zeroLscSeq_zero_eq : zeroLscSeq 0 = goldenInv ^ 2 := by
  have hinv : goldenInv⁻¹ = 1 + goldenInv :=
    goldenVal_eq_inv_goldenInv ▸ goldenVal_eq_one_add_goldenInv
  rw [zeroLscSeq, Nat.cast_zero, zero_add, ← hinv, inv_inv, goldenInv_sq]

private lemma alphaGaussMap_zero_zeroLscSeq_zero :
    alphaGaussMap 0 (zeroLscSeq 0) = zeroLscSeq 0 := by
  rw [zeroLscSeq_zero_eq]
  have hg2_pos : 0 < goldenInv ^ 2 := pow_pos goldenInv_pos 2
  have hinv : (goldenInv ^ 2)⁻¹ = 2 + goldenInv := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    have h1 : goldenInv ^ 2 = 1 - goldenInv := goldenInv_sq
    nlinarith [h1]
  rw [alphaGaussMap_of_ne_zero hg2_pos.ne', hinv]
  have hfl : ⌊2 + goldenInv - 0 + 1⌋ = 3 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [goldenInv_pos],
      by norm_num; linarith [goldenInv_lt_one]⟩
  rw [hfl, Int.cast_ofNat, show 2 + goldenInv - 3 = -(1 - goldenInv) by ring, abs_neg,
    abs_of_pos (sub_pos.mpr goldenInv_lt_one), goldenInv_sq]

private lemma alphaGaussMap_zero_zeroLscSeq_succ (m : ℕ) :
    alphaGaussMap 0 (zeroLscSeq (m + 1)) = zeroLscSeq m := by
  set d : ℝ := (m : ℝ) + 1 + goldenInv
  have hd_gt1 : 1 < d := by
    dsimp only [d]; linarith [goldenInv_pos, show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d + 1 := by linarith
  have h_eq : zeroLscSeq (m + 1) = d / (d + 1) := by
    rw [zeroLscSeq]; push_cast
    rw [show (m : ℝ) + 1 + 1 + goldenInv = d + 1 by dsimp only [d]; ring]
    field_simp [hd1_pos.ne']; ring
  have hinv : (zeroLscSeq (m + 1))⁻¹ = 1 + d⁻¹ := by
    rw [h_eq, inv_div]; field_simp [hd_pos.ne']
  have hd_inv_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
  have hd_inv_lt : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd_gt1
  rw [alphaGaussMap_of_ne_zero (zeroLscSeq_mem_Ioo (m + 1)).1.ne', hinv]
  have hfl : ⌊1 + d⁻¹ - 0 + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl, Int.cast_ofNat, show 1 + d⁻¹ - 2 = -(1 - d⁻¹) by ring, abs_neg,
    abs_of_pos (sub_pos.mpr hd_inv_lt), zeroLscSeq]

private lemma alphaOrbit_zero_zeroLscSeq (N j : ℕ) :
    alphaOrbit 0 (zeroLscSeq N) j = zeroLscSeq (N - j) := by
  induction j with
  | zero =>
    have hmem := zeroLscSeq_mem_Ioo N
    rw [alphaOrbit_zero, Nat.sub_zero]
    exact alphaMod_eq_self_of_lt_alphaBar le_rfl zero_le_one hmem.1.le
      (by simpa [alphaBar_def] using hmem.2)
  | succ j ih =>
    rw [alphaOrbit_succ, ih]
    by_cases hj : j < N
    · rw [show N - j = (N - (j + 1)) + 1 by omega, alphaGaussMap_zero_zeroLscSeq_succ]
    · rw [show N - j = 0 by omega, show N - (j + 1) = 0 by omega,
        alphaGaussMap_zero_zeroLscSeq_zero]

private lemma alphaBeta_zero_zeroLscSeq_le (N j : ℕ) (hj : j ≤ N) :
    alphaBeta 0 (zeroLscSeq N) j =
      ((N - j : ℕ) + 1 + goldenInv) / ((N : ℝ) + 1 + goldenInv) := by
  induction j with
  | zero => simp [alphaBeta_zero, div_self (by positivity [goldenInv_pos] : (N : ℝ) + 1 +
    goldenInv ≠ 0)]
  | succ j ih =>
    have hj_lt : j < N := hj
    rw [alphaBeta_succ, ih hj_lt.le, alphaOrbit_zero_zeroLscSeq N j]
    have hpos1 : (0 : ℝ) < (N - j : ℕ) + 1 + goldenInv := by positivity [goldenInv_pos]
    have hne2 : (N : ℝ) + 1 + goldenInv ≠ 0 := by positivity [goldenInv_pos]
    have hcast : ((N - (j + 1) : ℕ) : ℝ) + 1 = ((N - j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N - (j + 1) + 1 = N - j)
    have hstep : zeroLscSeq (N - j) =
        ((N - (j + 1) : ℕ) + 1 + goldenInv) / ((N - j : ℕ) + 1 + goldenInv) := by
      rw [zeroLscSeq]; field_simp [hpos1.ne']; linarith [hcast]
    rw [hstep]; field_simp [hpos1.ne', hne2]

private lemma alphaBeta_zero_zeroLscSeq_add (N k : ℕ) :
    alphaBeta 0 (zeroLscSeq N) (N + k) =
      ((1 + goldenInv) / ((N : ℝ) + 1 + goldenInv)) * (goldenInv ^ 2) ^ k := by
  induction k with
  | zero => simpa using alphaBeta_zero_zeroLscSeq_le N N le_rfl
  | succ k ih =>
    rw [← add_assoc, alphaBeta_succ, ih, alphaOrbit_zero_zeroLscSeq N (N + k),
      show N - (N + k) = 0 by omega, zeroLscSeq_zero_eq, pow_succ]
    ring

private lemma brjunoFun_zero_zeroLscSeq_le (N : ℕ) :
    brjunoFun 0 (zeroLscSeq N) ≤
      ENNReal.ofReal (2 + (-Real.log (goldenInv ^ 2) / (1 - goldenInv ^ 2))) := by
  rw [brjunoFun_of_irrational (irrational_zeroLscSeq N)]
  set f : ℕ → ℝ≥0∞ :=
    fun j ↦ ENNReal.ofReal
      (alphaBeta 0 (zeroLscSeq N) j * Real.log (1 / alphaOrbit 0 (zeroLscSeq N) j))
  rw [← Summable.sum_add_tsum_nat_add' (k := N) CompleteLattice.summable]
  have hterm_nn : ∀ j : ℕ,
      0 ≤ alphaBeta 0 (zeroLscSeq N) j * Real.log (1 / alphaOrbit 0 (zeroLscSeq N) j) := by
    intro j
    have hmem := zeroLscSeq_mem_Ioo (N - j)
    rw [← alphaOrbit_zero_zeroLscSeq N j] at hmem
    exact mul_nonneg (alphaBeta_nonneg 0 (zeroLscSeq N) j)
      (Real.log_nonneg ((one_le_div hmem.1).mpr hmem.2.le))
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 + goldenInv := by positivity [goldenInv_pos]
  have hfin_le : ∑ j ∈ Finset.range N, f j ≤ ENNReal.ofReal 2 := by
    rw [show ∑ j ∈ Finset.range N, f j = ENNReal.ofReal (∑ j ∈ Finset.range N,
        alphaBeta 0 (zeroLscSeq N) j * Real.log (1 / alphaOrbit 0 (zeroLscSeq N) j)) from
      (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hterm_nn j).symm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbound : ∀ j ∈ Finset.range N,
        alphaBeta 0 (zeroLscSeq N) j * Real.log (1 / alphaOrbit 0 (zeroLscSeq N) j) ≤
          2 / ((N : ℝ) + 1 + goldenInv) := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      set m : ℕ := N - j
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hm_pos : 0 < (m : ℝ) + goldenInv := by linarith [goldenInv_pos]
      have hm1_pos : 0 < (m : ℝ) + 1 + goldenInv := by linarith
      have h_orb_eq : alphaOrbit 0 (zeroLscSeq N) j =
          ((m : ℝ) + goldenInv) / ((m : ℝ) + 1 + goldenInv) := by
        rw [alphaOrbit_zero_zeroLscSeq N j, zeroLscSeq]
        change 1 - ((m : ℝ) + 1 + goldenInv)⁻¹ = _
        field_simp [hm1_pos.ne']; ring
      have hlog_le : Real.log (1 / alphaOrbit 0 (zeroLscSeq N) j) ≤
          1 / ((m : ℝ) + goldenInv) := by
        rw [h_orb_eq, one_div_div]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
        have h2 : ((m : ℝ) + 1 + goldenInv) / ((m : ℝ) + goldenInv) - 1 =
            1 / ((m : ℝ) + goldenInv) := by field_simp [hm_pos.ne']; ring
        linarith
      calc
        alphaBeta 0 (zeroLscSeq N) j * Real.log (1 / alphaOrbit 0 (zeroLscSeq N) j) ≤
            alphaBeta 0 (zeroLscSeq N) j * (1 / ((m : ℝ) + goldenInv)) :=
          mul_le_mul_of_nonneg_left hlog_le (alphaBeta_nonneg 0 (zeroLscSeq N) j)
        _ = (((m : ℝ) + 1 + goldenInv) / ((m : ℝ) + goldenInv)) /
            ((N : ℝ) + 1 + goldenInv) := by
          rw [alphaBeta_zero_zeroLscSeq_le N j hj_lt.le]; ring
        _ ≤ 2 / ((N : ℝ) + 1 + goldenInv) :=
          div_le_div_of_nonneg_right ((div_le_iff₀ hm_pos).mpr (by linarith [goldenInv_pos]))
            hN_pos.le
    calc
      ∑ j ∈ Finset.range N,
          alphaBeta 0 (zeroLscSeq N) j * Real.log (1 / alphaOrbit 0 (zeroLscSeq N) j) ≤
          ∑ _j ∈ Finset.range N, (2 / ((N : ℝ) + 1 + goldenInv)) := Finset.sum_le_sum hbound
      _ ≤ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hN_pos]
        linarith [goldenInv_pos]
  have hg2_pos : 0 < goldenInv ^ 2 := pow_pos goldenInv_pos 2
  have hg2_lt := goldenInv_sq_lt_one
  have hlog_nn : 0 ≤ -Real.log (goldenInv ^ 2) :=
    neg_nonneg.mpr (Real.log_nonpos hg2_pos.le hg2_lt.le)
  have htail_le : ∑' k : ℕ, f (k + N) ≤
      ENNReal.ofReal (-Real.log (goldenInv ^ 2) / (1 - goldenInv ^ 2)) := by
    have hterm_tail : ∀ k : ℕ,
        f (k + N) ≤ ENNReal.ofReal (-Real.log (goldenInv ^ 2)) *
          (ENNReal.ofReal (goldenInv ^ 2)) ^ k := by
      intro k
      dsimp only [f]
      rw [add_comm k N, alphaBeta_zero_zeroLscSeq_add N k,
        alphaOrbit_zero_zeroLscSeq N (N + k), show N - (N + k) = 0 by omega,
        zeroLscSeq_zero_eq, one_div, Real.log_inv]
      have hratio_le : (1 + goldenInv) / ((N : ℝ) + 1 + goldenInv) ≤ 1 :=
        (div_le_one hN_pos).mpr (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
      have hreal_le :
          ((1 + goldenInv) / ((N : ℝ) + 1 + goldenInv)) * (goldenInv ^ 2) ^ k *
              (-Real.log (goldenInv ^ 2)) ≤
            -Real.log (goldenInv ^ 2) * (goldenInv ^ 2) ^ k := by
        have h1 := mul_le_mul_of_nonneg_right hratio_le
          (mul_nonneg (pow_nonneg hg2_pos.le k) hlog_nn)
        linarith
      exact (ENNReal.ofReal_le_ofReal hreal_le).trans_eq
        (by rw [ENNReal.ofReal_mul hlog_nn, ENNReal.ofReal_pow hg2_pos.le])
    calc
      ∑' k : ℕ, f (k + N) ≤
          ∑' k : ℕ, ENNReal.ofReal (-Real.log (goldenInv ^ 2)) *
            (ENNReal.ofReal (goldenInv ^ 2)) ^ k :=
        tsum_le_tsum hterm_tail
      _ = ENNReal.ofReal (-Real.log (goldenInv ^ 2) / (1 - goldenInv ^ 2)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub 1 hg2_pos.le, ← div_eq_mul_inv,
          ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hg2_lt)]
  have htail_nn : 0 ≤ -Real.log (goldenInv ^ 2) / (1 - goldenInv ^ 2) :=
    div_nonneg hlog_nn (sub_pos.mpr hg2_lt).le
  exact (add_le_add hfin_le htail_le).trans_eq
    (ENNReal.ofReal_add (by norm_num) htail_nn).symm

private lemma tendsto_zeroLscSeq : Tendsto zeroLscSeq atTop (𝓝 1) := by
  have hadd : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1 + goldenInv) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  change Tendsto (fun N : ℕ ↦ 1 - ((N : ℝ) + 1 + goldenInv)⁻¹) atTop (𝓝 1)
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hadd)

/-- Remark 3.11 (`BCM.tex:752-754`, failure at $\alpha = 0$): the $\alpha$-Brjuno function
$B_0$ is not lower semicontinuous on $\mathbb{R}$. -/
theorem not_lowerSemicontinuous_brjunoFun_zero : ¬ LowerSemicontinuous (brjunoFun 0) := by
  intro hlsc
  set C : ℝ := 2 + (-Real.log (goldenInv ^ 2) / (1 - goldenInv ^ 2))
  have htop : ENNReal.ofReal C < brjunoFun 0 1 := by
    rw [brjunoFun_one]; exact ENNReal.ofReal_lt_top
  obtain ⟨N, hN⟩ := (tendsto_zeroLscSeq.eventually (hlsc 1 (ENNReal.ofReal C) htop)).exists
  exact not_lt_of_ge (brjunoFun_zero_zeroLscSeq_le N) hN

/-- Remark 3.11 (`BCM.tex:752-754`, failure on $(0, 1)$ at $\alpha = 0$): the $\alpha$-Brjuno
function $B_0$ is not lower semicontinuous on $(0, 1)$. -/
theorem not_lowerSemicontinuousOn_brjunoFun_zero_Ioo :
    ¬ LowerSemicontinuousOn (brjunoFun 0) (Ioo 0 1) := by
  intro hlsc
  set C : ℝ := 2 + (-Real.log (goldenInv ^ 2) / (1 - goldenInv ^ 2))
  set B : ℝ := -Real.log (1 / 3) + (1 / 2) * C
  let y : ℕ → ℝ := fun N ↦ (2 + ((N : ℝ) + 1 + goldenInv)⁻¹)⁻¹
  have hd_gt : ∀ N : ℕ, 1 < (N : ℝ) + 1 + goldenInv := fun N ↦ by
    linarith [goldenInv_pos, show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hy_mem : ∀ N : ℕ, y N ∈ Ioo (1 / 3 : ℝ) (1 / 2) := fun N ↦ by
    have hinv_pos : 0 < ((N : ℝ) + 1 + goldenInv)⁻¹ := inv_pos.mpr (by linarith [hd_gt N])
    have hinv_lt : ((N : ℝ) + 1 + goldenInv)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hd_gt N)
    exact ⟨by dsimp [y]; rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith,
      by dsimp [y]; rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith⟩
  have hy_eval : ∀ N : ℕ, brjunoFun 0 (y N) ≤ ENNReal.ofReal B := fun N ↦ by
    have hmem := hy_mem N
    have hy_pos : 0 < y N := by linarith [hmem.1]
    have hAg : alphaGaussMap 0 (y N) = zeroLscSeq N := by
      have hinv_pos : 0 < ((N : ℝ) + 1 + goldenInv)⁻¹ := inv_pos.mpr (by linarith [hd_gt N])
      have hinv_lt : ((N : ℝ) + 1 + goldenInv)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hd_gt N)
      rw [alphaGaussMap_of_ne_zero hy_pos.ne', show (y N)⁻¹ = 2 + ((N : ℝ) + 1 + goldenInv)⁻¹
        from inv_inv _]
      have hfl : ⌊2 + ((N : ℝ) + 1 + goldenInv)⁻¹ - 0 + 1⌋ = 3 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hfl, Int.cast_ofNat,
        show 2 + ((N : ℝ) + 1 + goldenInv)⁻¹ - 3 = -zeroLscSeq N by dsimp [zeroLscSeq]; ring,
        abs_neg, abs_of_pos (zeroLscSeq_mem_Ioo N).1]
    have hfe := brjunoFun_eq_add_mul_of_lt_alphaBar le_rfl zero_le_one hy_pos
      (by simpa [alphaBar_def] using (by linarith [hmem.2] : y N < 1))
      (by rw [hAg]; simpa [alphaBar_def] using (zeroLscSeq_mem_Ioo N).2)
    have hlog_le : -Real.log (y N) ≤ -Real.log (1 / 3) :=
      neg_le_neg (Real.log_le_log (by norm_num) hmem.1.le)
    have hg2_pos : 0 < goldenInv ^ 2 := pow_pos goldenInv_pos 2
    have hC_nn : 0 ≤ C := by
      have h1 : 0 ≤ -Real.log (goldenInv ^ 2) / (1 - goldenInv ^ 2) :=
        div_nonneg (neg_nonneg.mpr (Real.log_nonpos hg2_pos.le goldenInv_sq_lt_one.le))
          (sub_pos.mpr goldenInv_sq_lt_one).le
      linarith
    have hlog_nn : 0 ≤ -Real.log (1 / 3) :=
      neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))
    rw [hfe, hAg]
    calc
      ENNReal.ofReal (-Real.log (y N)) + ENNReal.ofReal (y N) * brjunoFun 0 (zeroLscSeq N) ≤
          ENNReal.ofReal (-Real.log (1 / 3)) + ENNReal.ofReal (1 / 2) * ENNReal.ofReal C :=
        add_le_add (ENNReal.ofReal_le_ofReal hlog_le)
          (mul_le_mul (ENNReal.ofReal_le_ofReal hmem.2.le) (brjunoFun_zero_zeroLscSeq_le N)
            bot_le bot_le)
      _ = ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add hlog_nn (mul_nonneg (by norm_num) hC_nn)]
  have h12_top : ENNReal.ofReal B < brjunoFun 0 (1 / 2) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, brjunoFun_rat]
    exact ENNReal.ofReal_lt_top
  have hy_tend : Tendsto y atTop (𝓝[Ioo (0 : ℝ) 1] (1 / 2 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y ?_
      (Filter.Eventually.of_forall fun N ↦ ⟨by linarith [(hy_mem N).1], by linarith [(hy_mem N).2]⟩)
    have hadd : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1 + goldenInv) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1 + goldenInv)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hadd
    simpa [y, one_div] using (tendsto_const_nhds.add hinv).inv₀ (by norm_num)
  obtain ⟨N, hN⟩ :=
    (hy_tend.eventually (hlsc (1 / 2) (by norm_num) (ENNReal.ofReal B) h12_top)).exists
  exact not_lt_of_ge (hy_eval N) hN

/-- Remark 3.11 (`BCM.tex:752-754`, failure at $\alpha = 0$): the generalized Brjuno function
$B_{0, 1, -\log}$ is not lower semicontinuous on $\mathbb{R}$. -/
theorem not_lowerSemicontinuous_genBrjunoFun_zero :
    ¬ LowerSemicontinuous (genBrjunoFun 0 1 (fun t ↦ -Real.log t)) := by
  have heq : brjunoFun 0 = genBrjunoFun 0 1 (fun t ↦ -Real.log t) :=
    funext (brjunoFun_eq_genBrjunoFun 0)
  rw [← heq]
  exact not_lowerSemicontinuous_brjunoFun_zero

end ZeroFailure

end Papers.arxiv_2401_17679
