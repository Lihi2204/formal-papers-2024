module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé,
"A Parametric Optimization Point-Of-View of Comparison Functions",
arXiv:2408.14440v1 (2024-08-26), https://arxiv.org/abs/2408.14440. Original paper copyright (c)
2024 Assalé Adjé, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Continuity
public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Radial
public import Papers.arxiv_2408_14440.Continuity

/-!
# Source Discrepancy Counterexamples for `arXiv:2408.14440`

Machine-checked counterexamples on genuine carriers (`EuclideanSpace ℝ (Fin d)` for every
$d \ge 1$, and $\mathbb{R}$) refuting the unrepaired hypotheses or prose assertions in
Assalé Adjé, *A Parametric Optimization Point-Of-View of Comparison Functions*
(`arXiv:2408.14440v1`, 2024-08-26), satisfying all standing assumptions of the paper:

1. **Corollary 2 (line 334)**: $f(x) = \|x\|^2 / (1 + \|x\|^4)$ on $\mathbb{R}^d$ ($d \ge 1$) is
   continuous and positive definite, yet $\underline{\alpha}^f(s) = 0$ for every $s \ge 0$, so
   `¬ IsPosDefNonneg (alphaInf f)` without level-boundedness of $f$
   (`not_cor2_unrepaired_rd`). Additionally, Proposition 8's proof claim (line 330) that
   $[s \le g]$ is nonempty for all $s \ge 0$ fails for $g(x) = \|x\|^2 / (1 + \|x\|^2)$ at $s = 2$
   (`not_prop8_proof_superlevel_nonempty_rd`).
2. **Theorem 2 (lines 340–348 and proof line 351)**:
   - Even when $f, g : \mathbb{R}^d \to \mathbb{R}$ are continuous, positive definite, and
     level-bounded, `supFg f g` fails lower semicontinuity and continuity both at
     $s = \inf_{\mathbb{R}^d} g$ (`not_thm2_global_at_iInf_rd`, for $f(x) = g(x) = \|x\|^2$) and
     strictly above $\inf_{\mathbb{R}^d} g$ at $s = 1$ (`not_thm2_above_iInf_rd`, for
     $f(x) = \|x\|^2$ and `splitGapG` $g(x) = \min(\|x\|, \|x - 3 e_0\| + 1)$).
   - For `splitGapG` and $s_n = 1 - 1/(n+2) \uparrow 1$, the Painlevé–Kuratowski lower limit of
     $[g \le s_n]$ strictly misses $3 e_0 \in [g \le 1]$, refuting proof line 351
     (`not_thm2_proof_pk_limit_rd`).
   - Theorem 2(2)'s global finite-valuedness and max-attainment claim fails at $s = -1 < \inf g$
     (`not_thm2_finite_below_iInf_rd`).
3. **Corollary 3 (lines 365–373)**:
   - Dual failure of upper semicontinuity and continuity at $s = -1 < \sup g = 0$ (and at
     $s = 0 = \sup g$) for continuous $f(x) = -\|x\|^2$ and $g(x) = -\mathrm{splitGapG}(x)$ with
     $-g$ level-bounded (`not_cor3_above_and_at_iSup_rd`).
   - Dual failure of global finiteness and min-attainment at $s = 1 > \sup g = 0$ for
     $f(x) = \|x\|^2$, $g(x) = -\|x\|^2$ (`not_cor3_finite_above_iSup_rd`).
4. **Prose notes (lines 123, 229, and 362)**:
   - Line 123: for $f(0) = \top$ and $f(x) = 1/\|x\|$ ($x \neq 0$), $f$ is lower semicontinuous at
     $0$ even though $f(y) \ge \top - \varepsilon = \top$ fails nearby
     (`not_line123_ereal_top_diff`).
   - Line 229: explicit refutations of the two swapped inequalities on $f^{\wedge g}$
     (`not_line229_gt_iInf_eq_iInf_rd`, `not_line229_gt_iSup_nonempty_rd`).
   - Line 362: `supFg reciprocalPos (fun x ↦ max x 0)` equals $\bot$ for $s < 0$ (not finite on
     $\mathbb{R}_-$), and constant $g(x) = 1$ gives `supFg reciprocalPos g (1/2) = ⊥` (not $+\infty$
     on $\mathbb{R}_+^*$) (`not_line362_finite_on_nonpos`, `not_line362_top_on_pos`).

## Main declarations

- `Papers.arxiv_2408_14440.splitGapG`, `Papers.arxiv_2408_14440.not_cor2_unrepaired_rd`,
  `Papers.arxiv_2408_14440.not_prop8_proof_superlevel_nonempty_rd`.
- `Papers.arxiv_2408_14440.not_thm2_global_at_iInf_rd`,
  `Papers.arxiv_2408_14440.not_thm2_above_iInf_rd`,
  `Papers.arxiv_2408_14440.not_thm2_proof_pk_limit_rd`,
  `Papers.arxiv_2408_14440.not_thm2_finite_below_iInf_rd`.
- `Papers.arxiv_2408_14440.not_cor3_above_and_at_iSup_rd`,
  `Papers.arxiv_2408_14440.not_cor3_finite_above_iSup_rd`.
- `Papers.arxiv_2408_14440.not_line123_ereal_top_diff`,
  `Papers.arxiv_2408_14440.not_line229_gt_iInf_eq_iInf_rd`,
  `Papers.arxiv_2408_14440.not_line229_gt_iSup_nonempty_rd`,
  `Papers.arxiv_2408_14440.not_line362_finite_on_nonpos`,
  `Papers.arxiv_2408_14440.not_line362_top_on_pos`.

## Source correspondence

- `shortkhalilpaper-arxiv.tex` (`arXiv:2408.14440v1`): lines 123, 229,
  330, 334, 340–351, 362, 365–373. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_14440

open Bornology Filter Metric Set Topology TopologicalSpace PaperLib.VariationalAnalysis

section Helpers

private lemma isLevelBounded_norm_sq_rd (d : ℕ) :
    IsLevelBounded (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
  rw [isLevelBounded_iff_forall_exists_pos]
  intro M
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x hx ↦ ?_⟩
  have h1 : 1 < ‖x‖ := (le_max_right M 1).trans_lt hx
  have hM : M < ‖x‖ := (le_max_left M 1).trans_lt hx
  nlinarith

/-- First standard basis vector $e_0 \in \mathbb{R}^d$ ($d \ge 1$). -/
noncomputable def unitBasisEuc (d : ℕ) [NeZero d] : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1

private lemma norm_unitBasisEuc (d : ℕ) [NeZero d] : ‖unitBasisEuc d‖ = 1 := by
  rw [show unitBasisEuc d =
    PiLp.single 2 (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ : Fin d) (1 : ℝ) from rfl,
    PiLp.norm_single, norm_one]

/-- Continuous, positive-definite, level-bounded constraint
$g(x) = \min(\|x\|, \|x - 3 e_0\| + 1)$ on $\mathbb{R}^d$ ($d \ge 1$) whose sublevel $[g \le 1]$
has an isolated point $3 e_0$ violating sublevel density
$[g \le 1] \subseteq \overline{[g < 1]}$. -/
noncomputable def splitGapG {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min ‖x‖ (‖x - (3 : ℝ) • unitBasisEuc d‖ + 1)

lemma splitGapG_def {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    splitGapG x = min ‖x‖ (‖x - (3 : ℝ) • unitBasisEuc d‖ + 1) :=
  rfl

@[simp, grind =]
lemma splitGapG_apply {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    splitGapG x = min ‖x‖ (‖x - (3 : ℝ) • unitBasisEuc d‖ + 1) :=
  rfl

lemma continuous_splitGapG {d : ℕ} [NeZero d] : Continuous (splitGapG (d := d)) :=
  continuous_norm.min
    ((continuous_norm.comp (continuous_id.sub continuous_const)).add continuous_const)

lemma isPosDef_splitGapG {d : ℕ} [NeZero d] : IsPosDef (splitGapG (d := d)) := by
  refine ⟨fun x ↦ le_min (norm_nonneg x) (by positivity), fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [splitGapG_apply] at hx
    rcases min_cases ‖x‖ (‖x - (3 : ℝ) • unitBasisEuc d‖ + 1) with ⟨h, _⟩ | ⟨h, _⟩
    · exact norm_eq_zero.mp (h.symm.trans hx)
    · exfalso
      have hpos : 0 < ‖x - (3 : ℝ) • unitBasisEuc d‖ + 1 := by positivity
      linarith [h.symm.trans hx]
  · simp [hx, add_nonneg, norm_nonneg]

lemma isLevelBounded_splitGapG {d : ℕ} [NeZero d] : IsLevelBounded (splitGapG (d := d)) := by
  rw [isLevelBounded_iff_forall_exists_pos]
  intro M
  refine ⟨max M 0 + 4, by positivity, fun x hx ↦ ?_⟩
  have h1 : M < ‖x‖ := lt_of_le_of_lt (by linarith [le_max_left M 0]) hx
  have hnorm3 : ‖(3 : ℝ) • unitBasisEuc d‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitBasisEuc d]; norm_num
  have htri : ‖x‖ ≤ ‖x - (3 : ℝ) • unitBasisEuc d‖ + ‖(3 : ℝ) • unitBasisEuc d‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (x - (3 : ℝ) • unitBasisEuc d) ((3 : ℝ) • unitBasisEuc d)
  have h2 : M < ‖x - (3 : ℝ) • unitBasisEuc d‖ + 1 := by
    linarith [le_max_left M 0, hnorm3, htri]
  exact lt_min h1 h2

lemma iInf_splitGapG_eq_zero {d : ℕ} [NeZero d] :
    (⨅ x : EuclideanSpace ℝ (Fin d), (splitGapG x : EReal)) = 0 :=
  le_antisymm
    ((iInf_le (fun x ↦ (splitGapG x : EReal)) 0).trans_eq (by simp [add_nonneg, norm_nonneg]))
    (le_iInf fun x ↦ EReal.coe_nonneg.mpr (isPosDef_splitGapG.nonneg x))

end Helpers

section CorollaryTwoErratum

/-- **Corollary 2 counterexample (line 334)**: for every $d \ge 1$,
$f(x) = \|x\|^2 / (1 + \|x\|^4)$ on $\mathbb{R}^d$ is continuous (hence lower semicontinuous)
and positive definite, yet $\underline{\alpha}^f(s) = 0$ for every $s \ge 0$, so
`¬ IsPosDefNonneg (alphaInf f)`. -/
theorem not_cor2_unrepaired_rd (d : ℕ) [NeZero d] :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 4)
    Continuous f ∧ LowerSemicontinuous f ∧ IsPosDef f ∧
      (∀ s : ℝ, 0 ≤ s → alphaInf f s = 0) ∧ ¬ IsPosDefNonneg (alphaInf f) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 4)
  have hf_cont : Continuous f :=
    (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 4)) fun x ↦ by positivity
  have hf_pd : IsPosDef f := by
    refine ⟨fun x ↦ by positivity, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ by simp [f, hx]⟩⟩
    exact norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right (by positivity)))
  have hzero : ∀ s : ℝ, 0 ≤ s → alphaInf f s = 0 := by
    intro s hs
    refine le_antisymm ?_ (le_infFg_iff.mpr fun x _ ↦ EReal.coe_nonneg.mpr (hf_pd.nonneg x))
    have hlim : Tendsto (fun n : ℕ ↦
        ((f ((max s 0 + (n : ℝ) + 1) • unitBasisEuc d) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
      have hreal : Tendsto (fun n : ℕ ↦ f ((max s 0 + (n : ℝ) + 1) • unitBasisEuc d))
          atTop (𝓝 (0 : ℝ)) := by
        have hdom : ∀ n : ℕ, 0 ≤ f ((max s 0 + (n : ℝ) + 1) • unitBasisEuc d) ∧
            f ((max s 0 + (n : ℝ) + 1) • unitBasisEuc d) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
          have hRpos : 0 ≤ max s 0 + (n : ℝ) + 1 := by positivity
          have hnorm : ‖(max s 0 + (n : ℝ) + 1) • unitBasisEuc d‖ = max s 0 + (n : ℝ) + 1 := by
            rw [norm_smul, Real.norm_of_nonneg hRpos, norm_unitBasisEuc d, mul_one]
          refine ⟨hf_pd.nonneg _, ?_⟩
          dsimp only [f]
          rw [hnorm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hge : (n : ℝ) + 1 ≤ max s 0 + (n : ℝ) + 1 := by linarith [le_max_right s 0]
          set R : ℝ := max s 0 + (n : ℝ) + 1
          have hR1 : 1 ≤ R := by linarith [le_max_right s 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          have h1R2 : 1 ≤ R ^ 2 := by nlinarith
          have hR4 : R ^ 4 = R ^ 2 * R ^ 2 := by ring
          have hR24 : R ^ 2 ≤ R ^ 4 := by rw [hR4]; nlinarith [sq_nonneg R]
          have hmul : R ^ 2 * ((n : ℝ) + 1) ≤ R ^ 2 * R :=
            mul_le_mul_of_nonneg_left hge (sq_nonneg R)
          have hmul2 : R ^ 2 * R ≤ R ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg R)
          linarith
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (hdom n).1) (fun n ↦ (hdom n).2)
      exact (continuous_coe_real_ereal.tendsto 0).comp hreal
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    refine infFg_le (f := f) (g := norm) ?_
    have hRpos : 0 ≤ max s 0 + (n : ℝ) + 1 := by positivity
    rw [norm_smul, Real.norm_of_nonneg hRpos, norm_unitBasisEuc d, mul_one]
    linarith [le_max_left s 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨hf_cont, hf_cont.lowerSemicontinuous, hf_pd, hzero, fun hpd ↦ ?_⟩
  have hpos := hpd.pos one_pos
  rw [hzero 1 zero_le_one] at hpos
  exact lt_irrefl (0 : EReal) hpos

/-- **Proposition 8 proof-step note (line 330)**: for every $d \ge 1$,
$g(x) = \|x\|^2 / (1 + \|x\|^2)$ is continuous (hence upper semicontinuous) and positive definite,
yet $[2 \le g] = \emptyset$, contradicting line 330's claim that $[s \le g]$ is nonempty for all
$s \ge 0$. (Proposition 8 itself holds because `infFg = ⊤ > 0` on empty superlevels.) -/
theorem not_prop8_proof_superlevel_nonempty_rd (d : ℕ) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)
    UpperSemicontinuous g ∧ IsPosDef g ∧ {x : EuclideanSpace ℝ (Fin d) | (2 : ℝ) ≤ g x} = ∅ := by
  dsimp only
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)
  have hg_cont : Continuous g :=
    (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2)) fun x ↦ by positivity
  have hg_pd : IsPosDef g := by
    refine ⟨fun x ↦ by positivity, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ by simp [g, hx]⟩⟩
    exact norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right (by positivity)))
  refine ⟨hg_cont.upperSemicontinuous, hg_pd, eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have hlt : g x < 1 := by
    dsimp only [g]
    rw [div_lt_one (by positivity)]
    linarith
  linarith [show (2 : ℝ) ≤ g x from hx]

end CorollaryTwoErratum

section TheoremTwoErrata

/-- **Theorem 2 global counterexample at $\inf g$**: in every dimension
$d$, with continuous positive-definite level-bounded $f(x) = g(x) = \|x\|^2$ on $\mathbb{R}^d$,
`supFg f g` jumps from $\bot$ on $(-\infty, 0)$ to $0$ at $s = 0$, failing `LowerSemicontinuousAt`
and `ContinuousAt` at $0 = \inf_{\mathbb{R}^d} g$. -/
theorem not_thm2_global_at_iInf_rd (d : ℕ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
    Continuous f ∧ IsPosDef f ∧ IsLevelBounded f ∧
      (⨅ x : EuclideanSpace ℝ (Fin d), (f x : EReal)) = 0 ∧
      ¬ LowerSemicontinuousAt (supFg f f) 0 ∧ ¬ ContinuousAt (supFg f f) 0 := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf_cont : Continuous f := continuous_norm.pow 2
  have hf_pd : IsPosDef f := ⟨fun _ ↦ sq_nonneg _, fun _ ↦ by simp [f]⟩
  have hf_lb : IsLevelBounded f := isLevelBounded_norm_sq_rd d
  have hinf : (⨅ x : EuclideanSpace ℝ (Fin d), (f x : EReal)) = 0 := le_antisymm
    ((iInf_le (fun x ↦ (f x : EReal)) 0).trans_eq (by simp [f]))
    (le_iInf fun x ↦ EReal.coe_nonneg.mpr (sq_nonneg _))
  have hlsc : ¬ LowerSemicontinuousAt (supFg f f) 0 := by
    intro h
    have hf0 : f 0 ≤ (0 : ℝ) := by simp [f]
    have hf0_eq : (f 0 : EReal) = 0 := by simp [f]
    have h0 : (-1 : EReal) < supFg f f 0 :=
      (by norm_num : (-1 : EReal) < 0).trans_le
        (hf0_eq ▸ le_supFg (f := f) (g := f) (s := 0) (x := 0) hf0)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h (-1 : EReal) h0)
    let s : ℝ := -min (δ / 2) 1
    have hs_neg : s < 0 := neg_lt_zero.mpr (lt_min (half_pos hδ) one_pos)
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg,
        abs_of_pos (lt_min (half_pos hδ) one_pos)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hbot : supFg f f s = ⊥ := supFg_eq_bot_of_lt_iInf (by
      rw [hinf, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hs_neg)
    have hlt : (-1 : EReal) < supFg f f s := hball hs_ball
    rw [hbot] at hlt
    exact (not_lt_of_ge bot_le) hlt
  exact ⟨hf_cont, hf_pd, hf_lb, hinf, hlsc,
    fun hc ↦ hlsc hc.lowerSemicontinuousAt⟩

/-- **Theorem 2(2) counterexample (finite-valuedness and max-attainment)**: for
$f(x) = g(x) = \|x\|^2$, `supFg f g (-1) = ⊥`, refuting global finiteness and maximizer
existence outside $\{s \mid \inf_{\mathbb{R}^d} g \le s\}$. -/
theorem not_thm2_finite_below_iInf_rd (d : ℕ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
    Continuous f ∧ IsLevelBounded f ∧ supFg f f (-1) = ⊥ ∧
      ¬ ∃ x : EuclideanSpace ℝ (Fin d), f x ≤ (-1 : ℝ) ∧ (f x : EReal) = supFg f f (-1) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf_cont : Continuous f := continuous_norm.pow 2
  have hf_lb : IsLevelBounded f := isLevelBounded_norm_sq_rd d
  have hbot : supFg f f (-1) = ⊥ := supFg_empty (eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    linarith [sq_nonneg ‖x‖, show ‖x‖ ^ 2 ≤ (-1 : ℝ) from hx])
  refine ⟨hf_cont, hf_lb, hbot, fun ⟨x, hx, _⟩ ↦ ?_⟩
  linarith [sq_nonneg ‖x‖, show ‖x‖ ^ 2 ≤ (-1 : ℝ) from hx]

/-- **Theorem 2 counterexample strictly above $\inf g$**: for every
$d \ge 1$, with continuous positive-definite level-bounded $f(x) = \|x\|^2$ and
$g = \mathrm{splitGapG}$ on $\mathbb{R}^d$, $\inf_{\mathbb{R}^d} g = 0$ yet `supFg f g` jumps from
$\le 1$ on $[0, 1)$ to $\ge 9$ at $s = 1$, failing `LowerSemicontinuousAt` and `ContinuousAt` at
$s = 1 > \inf g$. -/
theorem not_thm2_above_iInf_rd (d : ℕ) [NeZero d] :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
    Continuous f ∧ IsPosDef f ∧ IsLevelBounded f ∧
      Continuous (splitGapG (d := d)) ∧ IsPosDef (splitGapG (d := d)) ∧
      IsLevelBounded (splitGapG (d := d)) ∧
      (⨅ x : EuclideanSpace ℝ (Fin d), (splitGapG x : EReal)) = 0 ∧
      ¬ LowerSemicontinuousAt (supFg f splitGapG) 1 ∧
      ¬ ContinuousAt (supFg f splitGapG) 1 := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf_cont : Continuous f := continuous_norm.pow 2
  have hf_pd : IsPosDef f := ⟨fun _ ↦ sq_nonneg _, fun _ ↦ by simp [f]⟩
  have hf_lb : IsLevelBounded f := isLevelBounded_norm_sq_rd d
  have hlsc : ¬ LowerSemicontinuousAt (supFg f splitGapG) 1 := by
    intro hlsc
    let x3 : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • unitBasisEuc d
    have hx3_norm : ‖x3‖ = 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitBasisEuc d]; norm_num
    have hx3_g : splitGapG x3 ≤ 1 := by
      simp [x3]
    have h1_big : (1 : EReal) < supFg f splitGapG 1 :=
      (EReal.coe_lt_coe_iff.mpr (by norm_num [f, hx3_norm])).trans_le (le_supFg hx3_g)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hlsc (1 : EReal) h1_big)
    let s : ℝ := max 0 (1 - δ / 2)
    have hs_lt : s < 1 := max_lt zero_lt_one (sub_lt_self 1 (half_pos hδ))
    have hs_ball : s ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
      linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
    have hs_gt : (1 : EReal) < supFg f splitGapG s := hball hs_ball
    have hs_le : supFg f splitGapG s ≤ (1 : EReal) := supFg_le_iff.mpr fun y hy ↦ by
      have hlt1 : splitGapG y < 1 := lt_of_le_of_lt hy hs_lt
      rw [splitGapG_apply] at hlt1
      have hynorm : ‖y‖ < 1 := by
        rcases min_cases ‖y‖ (‖y - (3 : ℝ) • unitBasisEuc d‖ + 1) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at hlt1; exact hlt1
        · exfalso
          rw [heq] at hlt1
          linarith [norm_nonneg (y - (3 : ℝ) • unitBasisEuc d)]
      exact EReal.coe_le_coe_iff.mpr (by change ‖y‖ ^ 2 ≤ 1; nlinarith [norm_nonneg y])
    exact (not_le_of_gt hs_gt) hs_le
  exact ⟨hf_cont, hf_pd, hf_lb, continuous_splitGapG, isPosDef_splitGapG, isLevelBounded_splitGapG,
    iInf_splitGapG_eq_zero, hlsc, fun hc ↦ hlsc hc.lowerSemicontinuousAt⟩

/-- **Theorem 2(1) proof-step refutation (line 351)**: for `splitGapG` on $\mathbb{R}^d$
($d \ge 1$) and $s_n = 1 - 1/(n+2) \uparrow 1$, the Painlevé–Kuratowski lower limit of
$[g \le s_n]$ strictly excludes $3 e_0 \in [g \le 1]$, so it does not equal $[g \le 1]$. -/
theorem not_thm2_proof_pk_limit_rd (d : ℕ) [NeZero d] :
    let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    Tendsto s atTop (𝓝 1) ∧ (∀ n, s n < 1) ∧
      seqSetLiminf (fun n ↦ {x : EuclideanSpace ℝ (Fin d) | splitGapG x ≤ s n}) ≠
        {x : EuclideanSpace ℝ (Fin d) | splitGapG x ≤ 1} := by
  dsimp only
  let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hs_lim : Tendsto s atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa only [sub_zero] using hsub
  have hs_lt : ∀ n : ℕ, s n < 1 := fun n ↦ sub_lt_self 1 (div_pos one_pos (by positivity))
  refine ⟨hs_lim, hs_lt, fun heq ↦ ?_⟩
  let x3 : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • unitBasisEuc d
  have hx3_mem : x3 ∈ {x : EuclideanSpace ℝ (Fin d) | splitGapG x ≤ 1} := by
    change splitGapG x3 ≤ 1
    simp [x3]
  have hx3_pk : x3 ∈ seqSetLiminf (fun n ↦ {x : EuclideanSpace ℝ (Fin d) | splitGapG x ≤ s n}) :=
    heq ▸ hx3_mem
  have hev := (mem_seqSetLiminf_iff.mp hx3_pk) (Metric.ball x3 1) (Metric.ball_mem_nhds x3 one_pos)
  obtain ⟨n, y, hy_ball, hy_sub⟩ := hev.exists
  have hynorm : ‖y‖ < 1 := by
    have hlt1 : splitGapG y < 1 := lt_of_le_of_lt hy_sub (hs_lt n)
    rw [splitGapG_apply] at hlt1
    rcases min_cases ‖y‖ (‖y - (3 : ℝ) • unitBasisEuc d‖ + 1) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hlt1; exact hlt1
    · exfalso
      rw [h] at hlt1
      linarith [norm_nonneg (y - (3 : ℝ) • unitBasisEuc d)]
  have hy_dist : ‖y - x3‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  have hx3_norm : ‖x3‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitBasisEuc d]; norm_num
  have htri : ‖x3‖ ≤ ‖y - x3‖ + ‖y‖ := by
    have hle : ‖x3‖ ≤ ‖x3 - y‖ + ‖y‖ := by
      simpa [sub_add_cancel] using norm_add_le (x3 - y) y
    rwa [norm_sub_rev] at hle
  linarith

end TheoremTwoErrata

section CorollaryThreeErrata

/-- **Corollary 3 counterexample**: for every $d \ge 1$, taking
$f(x) = -\|x\|^2$ and $g(x) = -\mathrm{splitGapG}(x)$ yields continuous $f, g$ with $-g$
level-bounded and $\sup_{\mathbb{R}^d} g = 0$, yet `infFg f g` fails `UpperSemicontinuousAt`
and `ContinuousAt` at $s = -1 < \sup g$ (and also at $s = 0 = \sup g$). -/
theorem not_cor3_above_and_at_iSup_rd (d : ℕ) [NeZero d] :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(‖x‖ ^ 2)
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -splitGapG x
    Continuous f ∧ Continuous g ∧ IsLevelBounded (-g) ∧
      (⨆ x : EuclideanSpace ℝ (Fin d), (g x : EReal)) = 0 ∧
      ¬ UpperSemicontinuousAt (infFg f g) (-1) ∧ ¬ ContinuousAt (infFg f g) (-1) ∧
      ¬ UpperSemicontinuousAt (infFg f g) 0 := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(‖x‖ ^ 2)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -splitGapG x
  have hf_cont : Continuous f := (continuous_norm.pow 2).neg
  have hg_cont : Continuous g := continuous_splitGapG.neg
  have hneg_g_eq : (-g) = splitGapG := by ext x; simp [g]
  have hg_lb : IsLevelBounded (-g) := by rw [hneg_g_eq]; exact isLevelBounded_splitGapG
  have hg_sup : (⨆ x : EuclideanSpace ℝ (Fin d), (g x : EReal)) = 0 := by
    refine le_antisymm ?_ ?_
    · exact iSup_le fun x ↦ EReal.coe_nonpos.mpr (neg_nonpos.mpr (isPosDef_splitGapG.nonneg x))
    · exact (le_iSup (fun x ↦ (g x : EReal)) 0).trans_eq'
        (by simp [g, splitGapG_apply, add_nonneg, norm_nonneg])
  have husc_m1 : ¬ UpperSemicontinuousAt (infFg f g) (-1) := by
    intro husc
    have hnot := (not_thm2_above_iInf_rd d).2.2.2.2.2.2.2.1
    refine hnot ?_
    have heq :
        supFg (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) splitGapG = fun t ↦ -infFg f g (-t) := by
      ext t
      rw [supFg_eq_neg_infFg]
      rfl
    rw [heq]
    have hcomp : UpperSemicontinuousAt (fun t : ℝ ↦ infFg f g (-t)) 1 :=
      husc.comp continuous_neg.continuousAt
    exact (continuous_neg (G := EReal)).continuousAt.comp_upperSemicontinuousAt_antitone hcomp
      EReal.neg_strictAnti.antitone
  have husc_0 : ¬ UpperSemicontinuousAt (infFg f g) 0 := by
    intro husc
    have h0 : infFg f g 0 < (1 : EReal) := by
      have hle : infFg f g 0 ≤ 0 := by
        simpa [f] using infFg_le (f := f) (g := g) (s := 0) (x := 0)
          (by simp [g, splitGapG_apply, add_nonneg, norm_nonneg])
      exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr zero_lt_one)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (husc (1 : EReal) h0)
    let s : ℝ := min (δ / 2) 1
    have hs_pos : 0 < s := lt_min (half_pos hδ) one_pos
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have htop : infFg f g s = ⊤ := infFg_eq_top_of_iSup_lt (by
      rw [hg_sup, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hs_pos)
    have hlt : infFg f g s < (1 : EReal) := hball hs_ball
    rw [htop] at hlt
    exact (not_lt_of_ge le_top) hlt
  exact ⟨hf_cont, hg_cont, hg_lb, hg_sup, husc_m1, fun hc ↦ husc_m1 hc.upperSemicontinuousAt,
    husc_0⟩

/-- **Corollary 3(2) counterexample (global finiteness and min-attainment)**: for
$f(x) = \|x\|^2$ and $g(x) = -\|x\|^2$, both are continuous with $-g$ level-bounded, yet
`infFg f g 1 = ⊤`, refuting global finiteness and minimizer existence for $s > \sup g$. -/
theorem not_cor3_finite_above_iSup_rd (d : ℕ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(‖x‖ ^ 2)
    Continuous f ∧ Continuous g ∧ IsLevelBounded (-g) ∧ infFg f g 1 = ⊤ ∧
      ¬ ∃ x : EuclideanSpace ℝ (Fin d), (1 : ℝ) ≤ g x ∧ (f x : EReal) = infFg f g 1 := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(‖x‖ ^ 2)
  have hf_cont : Continuous f := continuous_norm.pow 2
  have hg_cont : Continuous g := hf_cont.neg
  have hneg_eq : (-g) = f := by ext x; simp [g, f]
  have hg_lb : IsLevelBounded (-g) := by
    rw [hneg_eq]
    exact isLevelBounded_norm_sq_rd d
  have htop : infFg f g 1 = ⊤ := infFg_empty (eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    linarith [sq_nonneg ‖x‖, show (1 : ℝ) ≤ -(‖x‖ ^ 2) from hx])
  refine ⟨hf_cont, hg_cont, hg_lb, htop, fun ⟨x, hx, _⟩ ↦ ?_⟩
  linarith [sq_nonneg ‖x‖, show (1 : ℝ) ≤ -(‖x‖ ^ 2) from hx]

end CorollaryThreeErrata

section ProseNotes

/-- **Line 123 metric note**: for $f : \mathbb{R} \to \overline{\mathbb{R}}$ with $f(0) = \top$
and $f(x) = 1/|x|$ ($x \neq 0$), $f$ is lower semicontinuous at $0$, yet no $\eta > 0$ satisfies
$f(y) \ge f(0) - 1 = \top$ for $|y| \le \eta$. -/
theorem not_line123_ereal_top_diff :
    let f : ℝ → EReal := fun x ↦ if x = 0 then ⊤ else ((1 / |x| : ℝ) : EReal)
    LowerSemicontinuousAt f 0 ∧
      ¬ ∃ η : ℝ, 0 < η ∧ ∀ y : ℝ, |0 - y| ≤ η → f 0 - (1 : EReal) ≤ f y := by
  dsimp only
  let f : ℝ → EReal := fun x ↦ if x = 0 then ⊤ else ((1 / |x| : ℝ) : EReal)
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · have h0 : f 0 = ⊤ := by simp [f]
    have hc' : c < f 0 := hc
    rw [h0] at hc'
    induction c with
    | bot =>
      exact Eventually.of_forall fun y ↦ by
        by_cases hy : y = 0
        · simp [hy]
        · simp [hy, EReal.bot_lt_coe]
    | top => exact absurd hc' (lt_irrefl _)
    | coe M =>
      let δ : ℝ := 1 / (max M 0 + 1)
      have hδ : 0 < δ := div_pos one_pos (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy
      by_cases hy0 : y = 0
      · simp [hy0, EReal.coe_lt_top]
      · simp only [hy0, ↓reduceIte]
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
        have hypos : 0 < |y| := abs_pos.mpr hy0
        have hinv : max M 0 + 1 < 1 / |y| := by
          rw [lt_div_iff₀ hypos]
          have hmul : |y| * (max M 0 + 1) < δ * (max M 0 + 1) :=
            mul_lt_mul_of_pos_right hy (by positivity)
          have hcancel : δ * (max M 0 + 1) = 1 :=
            div_mul_cancel₀ 1 (by positivity)
          linarith
        exact EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left M 0])
  · rintro ⟨η, hη, hbound⟩
    have hle := hbound (η / 2) (by
      rw [zero_sub, abs_neg, abs_of_pos (half_pos hη)]; exact half_le_self hη.le)
    have hne : η / 2 ≠ 0 := (half_pos hη).ne'
    simp only [↓reduceIte, hne] at hle
    rw [← EReal.coe_one, EReal.top_sub (EReal.coe_ne_top _)] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)

/-- **Line 229 inequality-swap note (part 1)**: in every dimension $d$ and $f = g = \|\cdot\|$ on
$\mathbb{R}^d$, $s = 1 > \inf_{\mathbb{R}^d} g = 0$ gives `infFg f g 1 = 1 ≠ 0 = inf f`. -/
theorem not_line229_gt_iInf_eq_iInf_rd (d : ℕ) :
    (⨅ x : EuclideanSpace ℝ (Fin d), (‖x‖ : EReal)) < (1 : ℝ) ∧
      infFg (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) norm 1 ≠
        ⨅ x : EuclideanSpace ℝ (Fin d), (‖x‖ : EReal) := by
  have hinf : (⨅ x : EuclideanSpace ℝ (Fin d), (‖x‖ : EReal)) = 0 := le_antisymm
    ((iInf_le (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ : EReal)) 0).trans_eq (by simp))
    (le_iInf fun x ↦ EReal.coe_nonneg.mpr (norm_nonneg x))
  refine ⟨by rw [hinf, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact zero_lt_one, ?_⟩
  have hge1 : (1 : EReal) ≤ infFg (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) norm 1 :=
    le_infFg_iff.mpr fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx
  intro heq
  rw [heq, hinf, ← EReal.coe_one, ← EReal.coe_zero] at hge1
  exact absurd (EReal.coe_le_coe_iff.mp hge1) (by norm_num)

/-- **Line 229 inequality-swap note (part 2)**: for $g(x) = -\|x\|$ on $\mathbb{R}^d$,
$s = 1 > \sup_{\mathbb{R}^d} g = 0$ yields `{x | 1 ≤ g x} = ∅`. -/
theorem not_line229_gt_iSup_nonempty_rd (d : ℕ) :
    (⨆ x : EuclideanSpace ℝ (Fin d), ((-‖x‖ : ℝ) : EReal)) < (1 : ℝ) ∧
      {x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) ≤ -‖x‖} = ∅ := by
  have hsup : (⨆ x : EuclideanSpace ℝ (Fin d), ((-‖x‖ : ℝ) : EReal)) = 0 := le_antisymm
    (iSup_le fun x ↦ EReal.coe_nonpos.mpr (neg_nonpos.mpr (norm_nonneg x)))
    ((le_iSup (fun x : EuclideanSpace ℝ (Fin d) ↦ ((-‖x‖ : ℝ) : EReal)) 0).trans_eq' (by simp))
  refine ⟨by rw [hsup, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact zero_lt_one, ?_⟩
  exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ by linarith [norm_nonneg x, show 1 ≤ -‖x‖ from hx]

/-- **Line 362 nonpositive-domain note**: for `reciprocalPos` and the increasing lsc nonnegative
function $g(x) = \max(x, 0)$, `supFg reciprocalPos g s = ⊥` (not finite) for every $s < 0$. -/
theorem not_line362_finite_on_nonpos {s : ℝ} (hs : s < 0) :
    supFg reciprocalPos (fun x : ℝ ↦ max x 0) s = ⊥ :=
  supFg_empty (eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    linarith [le_max_right x (0 : ℝ), show max x 0 ≤ s from hx])

/-- **Line 362 constant-function note**: the constant function $g(x) = 1$ is increasing, lower
semicontinuous, and nonnegative, yet `supFg reciprocalPos g (1/2) = ⊥ ≠ ⊤`. -/
theorem not_line362_top_on_pos :
    let g : ℝ → ℝ := fun _ ↦ 1
    Monotone g ∧ LowerSemicontinuous g ∧ (∀ x, 0 ≤ g x) ∧
      supFg reciprocalPos g (1 / 2) = ⊥ := by
  refine ⟨fun _ _ _ ↦ le_rfl, lowerSemicontinuous_const, fun _ ↦ zero_le_one, ?_⟩
  exact supFg_empty (eq_empty_iff_forall_notMem.mpr fun _ hx ↦ by
    linarith [show (1 : ℝ) ≤ 1 / 2 from hx])

end ProseNotes

end Papers.arxiv_2408_14440
