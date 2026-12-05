module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "A Parametric Optimization
   Point-Of-View of Comparison Functions", arXiv:2408.14440, https://arxiv.org/abs/2408.14440.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé,
"A Parametric Optimization Point-Of-View of Comparison Functions",
arXiv:2408.14440 (2024-08-26), https://arxiv.org/abs/2408.14440. Original paper copyright (c)
2024 Assalé Adjé, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2408_14440/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Comparison
public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Radial

/-!
# Sections 3.1–3.2: Value Functions, Monotonicity, and Positive Definiteness

Formalization of Sections 3.1–3.2 (`\label{results}`, lines 191–335) and the continuity
observation of Section 4 (line 444) of Assalé Adjé, *A Parametric Optimization Point-Of-View of
Comparison Functions* (`arXiv:2408.14440`, 2024-08-26):

- **Hahn–Khalil envelopes and sandwich inequality (`\eqref{hahndef}`, lines 194–201)**:
  `alphaInf f ‖x‖ ≤ (f x : EReal) ≤ alphaSup f ‖x‖`.
- **Section 3.1 (`\eqref{supfgdef}`, `\eqref{inffgdef}`, `\eqref{infsuprel}`, lines 208–229)**:
  boundary-regime identities on $\mathbb{R}^d$ (below $\inf g$, at $\inf g$ via
  $\mathrm{Argmin}(g)$, nonempty sublevels above $\inf g$, above $\sup g$, and the dual regimes
  for `infFg`), plus exact negation duality $f^{\wedge g}(s) = -((-f)^{\vee(-g)}(-s))$.
- **Section 3.2 (Monotonicity and positive definiteness, lines 236–335)**:
  - Proposition 3: monotonicity of `infFg` and `supFg`.
  - Monotonicity barrier on $(-\infty, 0)$ and positive definiteness on $[0, \infty)$
    (`\eqref{infdef}`, `\eqref{supdef}`).
  - Proposition 4, Proposition 5, and Corollary 1 ($d \ge 1$).
  - Proposition 6, Example 1 (`\label{exmupper}` plus Section 4
    continuity of `infFg`), Proposition 7, Proposition 8, and repaired
    Corollary 2 (requiring level-boundedness of $f$).

## Main declarations

- `Papers.arxiv_2408_14440.hahn_khalil_sandwich_rd`.
- `Papers.arxiv_2408_14440.supFg_boundary_regimes_rd`,
  `Papers.arxiv_2408_14440.infFg_eq_neg_supFg_duality_rd`,
  `Papers.arxiv_2408_14440.infFg_boundary_regimes_rd`.
- `Papers.arxiv_2408_14440.prop3_monotone_rd`,
  `Papers.arxiv_2408_14440.monotone_nonpos_lt_zero_rd`,
  `Papers.arxiv_2408_14440.prop4_isPosDefNonneg_supFg_iff_rd`,
  `Papers.arxiv_2408_14440.prop5_isPosDefNonneg_supFg_iff_of_isPosDef_rd`,
  `Papers.arxiv_2408_14440.cor1_isPosDefNonneg_alphaSup_rd`,
  `Papers.arxiv_2408_14440.prop6_isPosDefNonneg_infFg_iff_rd`.
- `Papers.arxiv_2408_14440.hahnExampleObj`, `Papers.arxiv_2408_14440.example1_supFg_eq`,
  `Papers.arxiv_2408_14440.example1_infFg_eq`,
  `Papers.arxiv_2408_14440.example1_pos_def_comparison`,
  `Papers.arxiv_2408_14440.example1_infFg_continuous`.
- `Papers.arxiv_2408_14440.prop7_iInf_le_zero_of_zero_subset_rd`,
  `Papers.arxiv_2408_14440.prop7_isPosDefNonneg_infFg_rd`,
  `Papers.arxiv_2408_14440.prop8_isPosDefNonneg_infFg_rd`,
  `Papers.arxiv_2408_14440.cor2_repaired_isPosDefNonneg_alphaInf_rd`,
  `Papers.arxiv_2408_14440.prop8_intended_domain_witness`.

## Source correspondence

- `shortkhalilpaper-arxiv.tex` (`arXiv:2408.14440`, lines 191–335,
  444):
  - Lines 194–201: `\eqref{hahndef}` and sandwich bound.
  - Lines 208–229: `\eqref{supfgdef}`, `\eqref{inffgdef}`, `\eqref{infsuprel}`, boundary regimes.
  - Lines 236–249: Proposition 3, `\eqref{infdef}`, `\eqref{supdef}`.
  - Lines 253–274: Proposition 4, Proposition 5, Corollary 1.
  - Lines 276–306: Proposition 6, Example 1.
  - Lines 310–335: Proposition 7, Proposition 8, repaired Corollary 2.
  - Line 444: continuity of `infFg` in Example 1.

## Formalization Notes

- Corollary 2 (line 334) omits level-boundedness of $f$; `cor2_repaired_isPosDefNonneg_alphaInf_rd`
  adds `(hf_lb : IsLevelBounded f)`, while `Papers/arxiv_2408_14440/Errata.lean` disproves the
  unrepaired statement.
- Line 229 swaps two inequalities for `infFg`; `infFg_boundary_regimes_rd` states the exact dual
  regimes.
- Proposition 7 item (2) ($\inf_{\mathbb{R}^d} g \le 0$) follows automatically from item (4)
  ($\emptyset \ne \{f = 0\} \subseteq \{g = 0\}$) via `prop7_iInf_le_zero_of_zero_subset_rd`, so
  `prop7_isPosDefNonneg_infFg_rd` omits the redundant hypothesis.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_14440

open Filter Metric Set Topology PaperLib.VariationalAnalysis

section ValueFactsAndDuality

/-- Hahn–Khalil sandwich inequality on $\mathbb{R}^d$:
$\underline{\alpha}^f(\|x\|) \le f(x) \le \overline{\alpha}^f(\|x\|)$. -/
theorem hahn_khalil_sandwich_rd {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    alphaInf f ‖x‖ ≤ (f x : EReal) ∧ (f x : EReal) ≤ alphaSup f ‖x‖ :=
  alphaInf_le_apply_le_alphaSup f x

/-- Boundary regimes for $f^{\vee g}$ on $\mathbb{R}^d$: behavior below $\inf g$, at $\inf g$ via
$\mathrm{Argmin}(g)$, nonempty sublevels above $\inf g$, and saturation above $\sup g$. -/
theorem supFg_boundary_regimes_rd {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ s : ℝ, (s : EReal) < ⨅ x, (g x : EReal) → supFg f g s = ⊥) ∧
      (∀ s : ℝ, (s : EReal) = ⨅ x, (g x : EReal) →
        supFg f g s = sSup ((fun x ↦ (f x : EReal)) '' {x | IsMinOn g Set.univ x}) ∧
          (supFg f g s = ⊥ ↔ {x | IsMinOn g Set.univ x} = ∅)) ∧
      (∀ s : ℝ, (⨅ x, (g x : EReal)) < s → {x | g x ≤ s}.Nonempty) ∧
      (∀ s : ℝ, (⨆ x, (g x : EReal)) ≤ s → supFg f g s = ⨆ x, (f x : EReal)) := by
  refine ⟨fun s hs ↦ supFg_eq_bot_of_lt_iInf hs, fun s hs ↦ ?_,
    fun s hs ↦ nonempty_sublevel_of_iInf_lt hs, fun s hs ↦ supFg_eq_iSup_of_iSup_le hs⟩
  have heq := supFg_eq_sSup_argmin_of_eq_iInf (f := f) hs
  refine ⟨heq, ?_⟩
  rw [heq]
  constructor
  · intro hbot
    by_contra! hemp
    obtain ⟨x, hx⟩ := hemp
    have hle : (f x : EReal) ≤ ⊥ := hbot ▸ le_sSup ⟨x, hx, rfl⟩
    exact EReal.coe_ne_bot (f x) (le_bot_iff.mp hle)
  · intro hemp
    simp [hemp]

/-- Negation duality relating `infFg` and `supFg` on $\mathbb{R}^d$:
$f^{\wedge g}(s) = -((-f)^{\vee(-g)}(-s))$. -/
theorem infFg_eq_neg_supFg_duality_rd {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    infFg f g s = -supFg (-f) (-g) (-s) :=
  infFg_eq_neg_supFg f g s

/-- Dual boundary regimes for $f^{\wedge g}$ on $\mathbb{R}^d$: global infimum for $s \le \inf g$,
nonempty superlevels for $s < \sup g$, restriction to $\mathrm{Argmax}(g)$ at $s = \sup g$, and
$+\infty$ above $\sup g$. -/
theorem infFg_boundary_regimes_rd {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ s : ℝ, (s : EReal) ≤ ⨅ x, (g x : EReal) → infFg f g s = ⨅ x, (f x : EReal)) ∧
      (∀ s : ℝ, (s : EReal) < ⨆ x, (g x : EReal) → {x | s ≤ g x}.Nonempty) ∧
      (∀ s : ℝ, (s : EReal) = ⨆ x, (g x : EReal) →
        infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' {x | IsMaxOn g Set.univ x}) ∧
          (infFg f g s = ⊤ ↔ {x | IsMaxOn g Set.univ x} = ∅)) ∧
      (∀ s : ℝ, (⨆ x, (g x : EReal)) < s → infFg f g s = ⊤) := by
  refine ⟨fun s hs ↦ infFg_eq_iInf_of_le_iInf hs, fun s hs ↦ nonempty_superlevel_of_lt_iSup hs,
    fun s hs ↦ ?_, fun s hs ↦ infFg_eq_top_of_iSup_lt hs⟩
  have heq := infFg_eq_sInf_argmax_of_eq_iSup (f := f) hs
  refine ⟨heq, ?_⟩
  rw [heq]
  constructor
  · intro htop
    by_contra! hemp
    obtain ⟨x, hx⟩ := hemp
    have hle : ⊤ ≤ (f x : EReal) := htop ▸ sInf_le ⟨x, hx, rfl⟩
    exact EReal.coe_ne_top (f x) (top_le_iff.mp hle)
  · intro hemp
    simp [hemp]

end ValueFactsAndDuality

section MonotonicityAndPosDef

/-- **Proposition 3 (Monotonicity)**: both $f^{\wedge g}$ and $f^{\vee g}$ are
increasing functions on $\mathbb{R}$. -/
theorem prop3_monotone_rd {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Monotone (infFg f g) ∧ Monotone (supFg f g) :=
  ⟨monotone_infFg f g, monotone_supFg f g⟩

/-- Any increasing function $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ vanishing at $0$ is
nonpositive on $(-\infty, 0)$, motivating restriction of positive definiteness to $[0, \infty)$. -/
theorem monotone_nonpos_lt_zero_rd {φ : ℝ → EReal} (hmono : Monotone φ) (h0 : φ 0 = 0)
    {s : ℝ} (hs : s < 0) :
    φ s ≤ 0 :=
  nonpos_of_lt_zero_of_monotone hmono h0 hs

/-- **Proposition 4**: algebraic characterization of
`IsPosDefNonneg (supFg f g)` on $\mathbb{R}^d$. -/
theorem prop4_isPosDefNonneg_supFg_iff_rd {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPosDefNonneg (supFg f g) ↔
      (∀ s : ℝ, 0 < s → ({x | 0 < f x} ∩ {x | g x ≤ s}).Nonempty) ∧
      ({x | g x ≤ 0}.Nonempty ∧ {x | g x ≤ 0} ⊆ {x | f x ≤ 0}) ∧
      ∃ x : ℕ → EuclideanSpace ℝ (Fin d), (∀ n, g (x n) ≤ 0) ∧ Tendsto (f ∘ x) atTop (𝓝 0) :=
  isPosDefNonneg_supFg_iff f g

/-- **Proposition 5**: when $f : \mathbb{R}^d \to \mathbb{R}$ is positive definite,
`IsPosDefNonneg (supFg f g)` is equivalent to $[g \le s] \neq \{0\}$ for all $s > 0$ and
$[g \le 0] = \{0\}$. -/
theorem prop5_isPosDefNonneg_supFg_iff_of_isPosDef_rd {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPosDef f) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPosDefNonneg (supFg f g) ↔ (∀ s : ℝ, 0 < s → {x | g x ≤ s} ≠ {0}) ∧ {x | g x ≤ 0} = {0} :=
  isPosDefNonneg_supFg_iff_of_isPosDef hf g

/-- **Corollary 1**: for $d \ge 1$, if $f : \mathbb{R}^d \to \mathbb{R}$ is positive definite, then
$\overline{\alpha}^f$ satisfies `IsPosDefNonneg`. -/
theorem cor1_isPosDefNonneg_alphaSup_rd {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPosDef f) :
    IsPosDefNonneg (alphaSup f) :=
  isPosDefNonneg_alphaSup hf

/-- **Proposition 6**: algebraic characterization of
`IsPosDefNonneg (infFg f g)` on $\mathbb{R}^d$. -/
theorem prop6_isPosDefNonneg_infFg_iff_rd {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPosDefNonneg (infFg f g) ↔
      (∀ s : ℝ, 0 < s → ∃ b > (0 : ℝ), {x | s ≤ g x} ⊆ {x | b ≤ f x}) ∧
      ({x | 0 ≤ g x}.Nonempty ∧ {x | 0 ≤ g x} ⊆ {x | 0 ≤ f x}) ∧
      ∃ x : ℕ → EuclideanSpace ℝ (Fin d), (∀ n, 0 ≤ g (x n)) ∧ Tendsto (f ∘ x) atTop (𝓝 0) :=
  isPosDefNonneg_infFg_iff f g

end MonotonicityAndPosDef

section ExampleOne

/-- Objective function in Example 1: $f(x) = 1$ for $x \le 0$ and $f(x) = x^2$
for $x > 0$. -/
noncomputable def hahnExampleObj (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else x ^ 2

lemma hahnExampleObj_def (x : ℝ) :
    hahnExampleObj x = if x ≤ 0 then 1 else x ^ 2 :=
  rfl

@[simp, grind =]
lemma hahnExampleObj_of_nonpos {x : ℝ} (hx : x ≤ 0) : hahnExampleObj x = 1 := by
  simp [hahnExampleObj_def, hx]

@[simp, grind =]
lemma hahnExampleObj_of_pos {x : ℝ} (hx : 0 < x) : hahnExampleObj x = x ^ 2 := by
  simp [hahnExampleObj_def, not_le.mpr hx]

lemma hahnExampleObj_pos (x : ℝ) : 0 < hahnExampleObj x := by
  by_cases hx : x ≤ 0
  · simp [hx]
  · simp only [hahnExampleObj_of_pos (not_le.mp hx)]
    exact sq_pos_of_pos (not_le.mp hx)

/-- Closed-form formula for $f^{\vee \mathrm{id}}$ in Example 1: equals $1$ for
$s \le 1$ and $s^2$ for $s > 1$. -/
theorem example1_supFg_eq (s : ℝ) :
    supFg hahnExampleObj id s = if s ≤ 1 then (1 : EReal) else ((s ^ 2 : ℝ) : EReal) := by
  by_cases hs : s ≤ 1
  · simp only [hs, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine supFg_le_iff.mpr fun x hx ↦ ?_
      change x ≤ s at hx
      by_cases hx0 : x ≤ 0
      · simp [hx0]
      · simp only [hahnExampleObj_of_pos (not_le.mp hx0), ← EReal.coe_one, EReal.coe_le_coe_iff]
        have hx_pos : 0 < x := not_le.mp hx0
        have hx1 : x ≤ 1 := hx.trans hs
        nlinarith
    · by_cases hs0 : s ≤ 0
      · simpa [hs0] using le_supFg (f := hahnExampleObj) (g := id) (s := s) (x := s) le_rfl
      · simpa using le_supFg (f := hahnExampleObj) (g := id) (s := s) (x := 0)
          (not_le.mp hs0).le
  · simp only [hs, ↓reduceIte]
    have hs1 : 1 < s := not_le.mp hs
    refine le_antisymm ?_ ?_
    · refine supFg_le_iff.mpr fun x hx ↦ ?_
      change x ≤ s at hx
      rw [EReal.coe_le_coe_iff]
      by_cases hx0 : x ≤ 0
      · rw [hahnExampleObj_of_nonpos hx0]; nlinarith
      · rw [hahnExampleObj_of_pos (not_le.mp hx0)]
        have hx_pos : 0 < x := not_le.mp hx0
        nlinarith
    · have hs_pos : 0 < s := lt_trans zero_lt_one hs1
      simpa [hs_pos] using le_supFg (f := hahnExampleObj) (g := id) (s := s) (x := s) le_rfl

/-- Closed-form formula for $f^{\wedge \mathrm{id}}$ in Example 1: equals $0$
for $s \le 0$ and $s^2$ for $s > 0$. -/
theorem example1_infFg_eq (s : ℝ) :
    infFg hahnExampleObj id s = if s ≤ 0 then (0 : EReal) else ((s ^ 2 : ℝ) : EReal) := by
  by_cases hs : s ≤ 0
  · simp only [hs, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · have hlim : Tendsto (fun n : ℕ ↦ ((hahnExampleObj (1 / ((n : ℝ) + 1)) : ℝ) : EReal))
          atTop (𝓝 (0 : EReal)) := by
        have hsq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
        have heq : (fun n : ℕ ↦ ((hahnExampleObj (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) =
            fun n : ℕ ↦ (((1 / ((n : ℝ) + 1)) ^ 2 : ℝ) : EReal) := by
          ext n
          rw [hahnExampleObj_of_pos (div_pos one_pos (by positivity))]
        rw [heq]
        exact (continuous_coe_real_ereal.tendsto 0).comp hsq
      refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      exact infFg_le (f := hahnExampleObj) (g := id) (s := s) (x := 1 / ((n : ℝ) + 1))
        (hs.trans (div_pos one_pos (by positivity)).le)
    · exact le_infFg_iff.mpr fun x _ ↦ EReal.coe_nonneg.mpr (hahnExampleObj_pos x).le
  · simp only [hs, ↓reduceIte]
    have hs_pos : 0 < s := not_le.mp hs
    refine le_antisymm ?_ ?_
    · simpa [hs_pos] using infFg_le (f := hahnExampleObj) (g := id) (s := s) (x := s) le_rfl
    · refine le_infFg_iff.mpr fun x hx ↦ ?_
      change s ≤ x at hx
      rw [EReal.coe_le_coe_iff, hahnExampleObj_of_pos (lt_of_lt_of_le hs_pos hx)]
      nlinarith

/-- Positive-definiteness verdict of Example 1: $f^{\vee \mathrm{id}}$ fails
`IsPosDefNonneg`, whereas $f^{\wedge \mathrm{id}}$ satisfies `IsPosDefNonneg`. -/
theorem example1_pos_def_comparison :
    ¬ IsPosDefNonneg (supFg hahnExampleObj id) ∧ IsPosDefNonneg (infFg hahnExampleObj id) := by
  refine ⟨fun h ↦ ?_, ⟨?_, fun s hs ↦ ?_⟩⟩
  · have h0 := h.map_zero
    rw [example1_supFg_eq] at h0
    simp only [zero_le_one, ↓reduceIte] at h0
    exact one_ne_zero (EReal.coe_eq_coe_iff.mp h0)
  · rw [example1_infFg_eq]
    simp
  · rw [example1_infFg_eq]
    simp only [not_le.mpr hs, ↓reduceIte, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact sq_pos_of_pos hs

/-- Section 4 remark (line 444) on Example 1: `hahnExampleObj` is upper semicontinuous at $0$,
continuous outside $0$, and `infFg hahnExampleObj id` is continuous everywhere on $\mathbb{R}$. -/
theorem example1_infFg_continuous :
    UpperSemicontinuousAt hahnExampleObj 0 ∧ ContinuousOn hahnExampleObj ({0}ᶜ) ∧
      Continuous (infFg hahnExampleObj id) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [hahnExampleObj_of_nonpos le_rfl] at hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with y hy
    have hy_abs : |y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    by_cases hy0 : y ≤ 0
    · simpa [hy0] using hc
    · rw [hahnExampleObj_of_pos (not_le.mp hy0)]
      have hy1 : y ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hy_abs).1, (abs_lt.mp hy_abs).2]
      exact hy1.trans_lt hc
  · intro x hx
    have hx_ne : x ≠ 0 := mem_compl_singleton_iff.mp hx
    rcases lt_or_gt_of_ne hx_ne with hneg | hpos
    · have heq : hahnExampleObj =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Eventually.mono (isOpen_Iio.mem_nhds hneg) fun y hy ↦ hahnExampleObj_of_nonpos hy.le
      exact (continuousAt_const.congr heq.symm).continuousWithinAt
    · have heq : hahnExampleObj =ᶠ[𝓝 x] fun y ↦ y ^ 2 :=
        Eventually.mono (isOpen_Ioi.mem_nhds hpos) fun y hy ↦ hahnExampleObj_of_pos hy
      exact ((continuous_pow 2).continuousAt.congr heq.symm).continuousWithinAt
  · have heq : infFg hahnExampleObj id =
        fun s : ℝ ↦ ((if s ≤ 0 then (0 : ℝ) else s ^ 2 : ℝ) : EReal) := by
      ext s
      rw [example1_infFg_eq]
      split_ifs <;> simp
    rw [heq]
    refine continuous_coe_real_ereal.comp (Continuous.if ?_ continuous_const (continuous_pow 2))
    intro s hs
    have hs' : s ∈ frontier (Set.Iic (0 : ℝ)) := hs
    have hs0 : s = 0 := by simpa [frontier_Iic] using hs'
    simp [hs0]

end ExampleOne

section CompactAndCoercivePosDef

/-- Auxiliary implication in Proposition 7: item (4)
($\emptyset \neq \{x \mid f(x) = 0\} \subseteq \{x \mid g(x) = 0\}$) already forces item (2)'s
inequality $\inf_{\mathbb{R}^d} g \le 0$. -/
theorem prop7_iInf_le_zero_of_zero_subset_rd {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hzero_ne : {x | f x = 0}.Nonempty) (hzero_sub : {x | f x = 0} ⊆ {x | g x = 0}) :
    (⨅ x, (g x : EReal)) ≤ 0 := by
  obtain ⟨z₀, hz₀⟩ := hzero_ne
  exact (iInf_le (fun x ↦ (g x : EReal)) z₀).trans_eq (by simp [show g z₀ = 0 from hzero_sub hz₀])

/-- **Proposition 7**: sufficient semicontinuity and compact-localization
criterion for `IsPosDefNonneg (infFg f g)` on $\mathbb{R}^d$. Item (2)'s condition
$\inf_{\mathbb{R}^d} g \le 0$ is omitted because it follows from `hzero_ne` and `hzero_sub`. -/
theorem prop7_isPosDefNonneg_infFg_rd {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hg_usc : UpperSemicontinuous g)
    (hC : ∀ s : ℝ, 0 ≤ s →
      ∃ C : Set (EuclideanSpace ℝ (Fin d)), C.Nonempty ∧ IsCompact C ∧
        infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' ({x | s ≤ g x} ∩ C)))
    (hzero_ne : {x | f x = 0}.Nonempty) (hzero_sub : {x | f x = 0} ⊆ {x | g x = 0}) :
    IsPosDefNonneg (infFg f g) :=
  isPosDefNonneg_infFg_of_compact_inter hf_lsc hf_nonneg hg_usc hC hzero_ne hzero_sub

/-- **Proposition 8**: if $f : \mathbb{R}^d \to \mathbb{R}$ is lower semicontinuous, positive
definite, and level-bounded, and $g : \mathbb{R}^d \to \mathbb{R}$ is upper semicontinuous and
positive definite, then `infFg f g` satisfies `IsPosDefNonneg`. -/
theorem prop8_isPosDefNonneg_infFg_rd {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_pd : IsPosDef f) (hf_lb : IsLevelBounded f)
    (hg_usc : UpperSemicontinuous g) (hg_pd : IsPosDef g) :
    IsPosDefNonneg (infFg f g) :=
  isPosDefNonneg_infFg_of_isLevelBounded hf_lsc hf_pd hf_lb hg_usc hg_pd

/-- **Repaired Corollary 2**: if $f : \mathbb{R}^d \to \mathbb{R}$ is lower semicontinuous, positive
definite, and level-bounded, then $\underline{\alpha}^f$ satisfies `IsPosDefNonneg`. -/
theorem cor2_repaired_isPosDefNonneg_alphaInf_rd {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_pd : IsPosDef f) (hf_lb : IsLevelBounded f) :
    IsPosDefNonneg (alphaInf f) :=
  isPosDefNonneg_alphaInf hf_lsc hf_pd hf_lb

/-- Intended-domain inhabitation witness for `prop8_isPosDefNonneg_infFg_rd` and
`cor2_repaired_isPosDefNonneg_alphaInf_rd` in every dimension $d$. -/
theorem prop8_intended_domain_witness (d : ℕ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin d) → ℝ := norm
    LowerSemicontinuous f ∧ IsPosDef f ∧ IsLevelBounded f ∧
      UpperSemicontinuous g ∧ IsPosDef g ∧
      IsPosDefNonneg (infFg f g) ∧ IsPosDefNonneg (alphaInf f) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf_lsc : LowerSemicontinuous f := (continuous_norm.pow 2).lowerSemicontinuous
  have hf_pd : IsPosDef f := ⟨fun _ ↦ sq_nonneg _, fun _ ↦ by simp [f]⟩
  have hf_lb : IsLevelBounded f := by
    rw [isLevelBounded_iff_forall_exists_pos]
    intro M
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x hx ↦ ?_⟩
    have h1 : 1 < ‖x‖ := (le_max_right M 1).trans_lt hx
    have hM : M < ‖x‖ := (le_max_left M 1).trans_lt hx
    nlinarith
  have hinf := prop8_isPosDefNonneg_infFg_rd hf_lsc hf_pd hf_lb
    continuous_norm.upperSemicontinuous isPosDef_norm
  exact ⟨hf_lsc, hf_pd, hf_lb, continuous_norm.upperSemicontinuous, isPosDef_norm, hinf, hinf⟩

end CompactAndCoercivePosDef

end Papers.arxiv_2408_14440
