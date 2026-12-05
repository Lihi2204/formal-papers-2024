module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2405_00730.Defs

/-!
# Constraint Set Properties and Decomposition Principle

This module formalizes the topological and convexity properties of the pointwise-normalized
constraint sets $K_a = \{u \in H^1(\mathbb{R}) \mid u(a) = \|u\|_\infty = 1\}$ and the
decomposition principle $m(V) = \inf_{a \in \mathbb{R}} F(a; V)$ from Section 2 of
*Two-step minimization approach to an $L^\infty$-constrained variational problem with a
generalized potential* (`arXiv:2405.00730`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.00730».convex_constraintSet`: convexity of $K_a$ in $H^1(\mathbb{R})$.
* `Papers.«arxiv-2405.00730».isClosed_constraintSet`: norm-closedness of $K_a$ in
  $H^1(\mathbb{R})$.
* `Papers.«arxiv-2405.00730».isWeakSeqClosed_constraintSet`: sequential weak closedness of $K_a$
  in $H^1(\mathbb{R})$.
* `Papers.«arxiv-2405.00730».mVal_le_firstStepMin`,
  `Papers.«arxiv-2405.00730».iInf_firstStepMin_le_mVal`: two-sided `EReal` comparison bounds
  between $m(V)$ and $F(a; V)$.
* `Papers.«arxiv-2405.00730».decomposition_principle`: Theorem `\ref{decomposition}`
  (`\eqref{infF}`), $m(V) = \inf_{a \in \mathbb{R}} F(a; V)$.

## Source correspondence

* Section 2 (`\label{sec:3.1}`, remark on $K_a$, Theorem `\ref{decomposition}`, `\eqref{infF}`)
  of `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

/-- The constraint set $K_a = \{u \in H^1(\mathbb{R}) \mid u(a) = \|u\|_\infty = 1\}$ is convex
in $H^1(\mathbb{R})$ for every $a \in \mathbb{R}$. -/
theorem convex_constraintSet (a : ℝ) : Convex ℝ (constraintSet a) := by
  intro u hu v hv c d hc hd hcd
  rw [mem_constraintSet_iff] at hu hv ⊢
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · simp only [realLineEval_add, realLineEval_smul, hu.1, hv.1, mul_one]
    exact hcd
  · rw [realLineSupNorm_le_iff]
    intro x
    simp only [realLineEval_add, realLineEval_smul]
    calc |c * realLineEval u x + d * realLineEval v x|
        ≤ |c * realLineEval u x| + |d * realLineEval v x| := abs_add_le _ _
      _ = c * |realLineEval u x| + d * |realLineEval v x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
      _ ≤ c * realLineSupNorm u + d * realLineSupNorm v := by
          gcongr
          · exact abs_realLineEval_le_realLineSupNorm u x
          · exact abs_realLineEval_le_realLineSupNorm v x
      _ = 1 := by simp only [hu.2, hv.2, mul_one]; exact hcd
  · have heval : realLineEval (c • u + d • v) a = 1 := by
      simp only [realLineEval_add, realLineEval_smul, hu.1, hv.1, mul_one]
      exact hcd
    calc (1 : ℝ) = |realLineEval (c • u + d • v) a| := by rw [heval, _root_.abs_one]
      _ ≤ realLineSupNorm (c • u + d • v) := abs_realLineEval_le_realLineSupNorm _ a

private lemma continuous_realLineSupNorm : Continuous realLineSupNorm := by
  have hfun : realLineSupNorm = fun u : H1R ↦ ‖h1ToLInftyL u‖ :=
    funext realLineSupNorm_eq_norm_h1ToLInftyL
  rw [hfun]
  exact continuous_norm.comp h1ToLInftyL.continuous

/-- The constraint set $K_a = \{u \in H^1(\mathbb{R}) \mid u(a) = \|u\|_\infty = 1\}$ is
norm-closed in $H^1(\mathbb{R})$ for every $a \in \mathbb{R}$. -/
theorem isClosed_constraintSet (a : ℝ) : IsClosed (constraintSet a) := by
  have heq : constraintSet a =
      {u : H1R | realLineEval u a = 1} ∩ {u : H1R | realLineSupNorm u = 1} := by
    ext u; exact mem_constraintSet_iff
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_singleton.preimage (realLineEvalCLM a).continuous
  · exact isClosed_singleton.preimage continuous_realLineSupNorm

/-- The constraint set $K_a$ is sequentially weakly closed in $H^1(\mathbb{R})$ for every
$a \in \mathbb{R}$. -/
theorem isWeakSeqClosed_constraintSet (a : ℝ) : TauCeti.IsWeakSeqClosed (constraintSet a) :=
  (isClosed_constraintSet a).isWeakSeqClosed_of_convex (convex_constraintSet a)

/-- Lower bound $m(V) \le F(a; V)$ for every $a \in \mathbb{R}$ and $V \in X$. -/
theorem mVal_le_firstStepMin (a : ℝ) (V : PotentialSpace) :
    mVal V ≤ firstStepMin a V := by
  rw [le_firstStepMin_iff]
  intro u hu
  rw [mem_constraintSet_iff] at hu
  have hu_ne : u ≠ 0 := by
    intro h0
    subst h0
    simp at hu
  calc mVal V ≤ (rayleigh u V : EReal) := mVal_le_rayleigh V hu_ne
    _ = (energy u V : EReal) := by rw [rayleigh_eq_energy_of_norm_eq_one hu.2 V]

private lemma inv_eval_smul_mem_constraintSet {u : H1R} {a : ℝ}
    (ha : |realLineEval u a| = realLineSupNorm u) (hu : u ≠ 0) :
    (realLineEval u a)⁻¹ • u ∈ constraintSet a := by
  have hsup_pos : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
  have ha_ne : realLineEval u a ≠ 0 := by
    intro h0
    rw [h0, _root_.abs_zero] at ha
    linarith
  rw [mem_constraintSet_iff]
  refine ⟨?_, ?_⟩
  · simp only [realLineEval_smul, inv_mul_cancel₀ ha_ne]
  · simp only [realLineSupNorm_smul, abs_inv, ha, inv_mul_cancel₀ hsup_pos.ne']

/-- Upper bound $\inf_{a \in \mathbb{R}} F(a; V) \le m(V)$ for every $V \in X$. -/
theorem iInf_firstStepMin_le_mVal (V : PotentialSpace) :
    (⨅ a : ℝ, firstStepMin a V) ≤ mVal V := by
  rw [le_mVal_iff]
  intro u hu
  obtain ⟨a, ha⟩ := exists_abs_realLineEval_eq_realLineSupNorm hu
  have ha_ne : realLineEval u a ≠ 0 := by
    intro h0
    rw [h0, _root_.abs_zero] at ha
    linarith [((realLineSupNorm_pos_iff u).mpr hu)]
  let v : H1R := (realLineEval u a)⁻¹ • u
  have hv_mem : v ∈ constraintSet a := inv_eval_smul_mem_constraintSet ha hu
  have hv_rayleigh : energy v V = rayleigh u V := by
    rw [← rayleigh_eq_energy_of_norm_eq_one (mem_constraintSet_iff.mp hv_mem).2 V]
    exact rayleigh_smul_left (inv_ne_zero ha_ne) u V
  calc (⨅ b : ℝ, firstStepMin b V) ≤ firstStepMin a V := iInf_le _ a
    _ ≤ (energy v V : EReal) := firstStepMin_le_energy hv_mem V
    _ = (rayleigh u V : EReal) := by rw [hv_rayleigh]

/-- **Decomposition principle** (Theorem `\ref{decomposition}`, `\eqref{infF}`):
for every generalized potential $V \in X$,
$$m(V) = \inf_{a \in \mathbb{R}} F(a; V).$$ -/
theorem decomposition_principle (V : PotentialSpace) :
    mVal V = ⨅ a : ℝ, firstStepMin a V :=
  le_antisymm (le_iInf fun a ↦ mVal_le_firstStepMin a V) (iInf_firstStepMin_le_mVal V)

end Papers.arxiv_2405_00730
