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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Continuity
public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Radial

/-!
# Section 3.3: Continuity, Extended Lower Semicontinuity, and Asymptotics

Formalization of Section 3.3 (lines 337–429) of Assalé Adjé, *A Parametric Optimization
Point-Of-View of Comparison Functions* (`arXiv:2408.14440v1`, 2024-08-26):

- **Repaired Theorem 2 (lines 340–348)**:
  - Unconditional global lower semicontinuity of `strictSupFg`
    (`thm2_strictSupFg_lowerSemicontinuous`).
  - Domain-restricted lower semicontinuity (`thm2_part1_repaired_lowerSemicontinuousOn`) and
    continuity (`thm2_repaired_continuousOn`) of `supFg` on $\{s \mid \inf_{\mathbb{R}^d} g \le s\}$
    under sublevel density $\forall s > \inf_{\mathbb{R}^d} g,\ [g \le s] \subseteq
    \overline{[g < s]}$.
  - Global upper semicontinuity of `supFg`, finite attainment on
    $\{s \mid \inf_{\mathbb{R}^d} g \le s\}$, and asymptotic divergence
    $\lim_{s \to +\infty} f^{\vee g}(s) = +\infty$ when $d \ge 1$ and $f$ is level-bounded
    (`thm2_part2_repaired_upperSemicontinuous`, `thm2_part2_tendsto_atTop`).
- **Line-362 unbounded-value example**: `reciprocalPos` ($x \mapsto 1/x$ on $(0, \infty)$ and $0$
  on $(-\infty, 0]$) is lower semicontinuous, and with the nonnegative ramp $g(x) = \max(x, 0)$
  yields $f^{\vee g}(s) = 0$ at $s = 0$, $f^{\vee g}(s) = +\infty$ for $s > 0$, and
  $f^{\vee g}(s) = -\infty$ for $s < 0$, with
  `LowerSemicontinuousOn (supFg reciprocalPos g) (Set.Ici 0)` and
  `LowerSemicontinuous (strictSupFg reciprocalPos g)`.
- **Repaired Corollary 3 (lines 365–374)**: dual continuity, attainment,
  and divergence at $-\infty$ for `infFg` on $\{s \mid s \le \sup_{\mathbb{R}^d} g\}$ under
  superlevel density.
- **Theorem 3 (Extended lower semicontinuity of `infFg`, lines 378–390)** and **Proposition 9
  (lines 409–412)**: compact-intersection criterion for global lower semicontinuity of `infFg`
  without level-boundedness of $-g$.
- **Corollary 4 (lines 426–429)**: for continuous level-bounded $f$ on $\mathbb{R}^d$ ($d \ge 1$),
  $\underline{\alpha}^f$ and $\overline{\alpha}^f$ are increasing, finite-valued, continuous,
  divergent to $+\infty$, and level-bounded on $[0, \infty)$.

## Main declarations

- `Papers.arxiv_2408_14440.thm2_strictSupFg_lowerSemicontinuous`,
  `Papers.arxiv_2408_14440.thm2_part1_repaired_lowerSemicontinuousOn`,
  `Papers.arxiv_2408_14440.thm2_part2_repaired_upperSemicontinuous`,
  `Papers.arxiv_2408_14440.thm2_part2_tendsto_atTop`,
  `Papers.arxiv_2408_14440.thm2_repaired_continuousOn`.
- `Papers.arxiv_2408_14440.reciprocalPos`,
  `Papers.arxiv_2408_14440.line362_lowerSemicontinuous_reciprocalPos`,
  `Papers.arxiv_2408_14440.line362_supFg_nonneg_ramp_eq`.
- `Papers.arxiv_2408_14440.cor3_part1_repaired_upperSemicontinuousOn`,
  `Papers.arxiv_2408_14440.cor3_part2_repaired_lowerSemicontinuous`,
  `Papers.arxiv_2408_14440.cor3_repaired_continuousOn`,
  `Papers.arxiv_2408_14440.cor3_tendsto_atBot`.
- `Papers.arxiv_2408_14440.thm3_lowerSemicontinuous_infFg_rd`,
  `Papers.arxiv_2408_14440.prop9_sup_dichotomy_to_hg_max`,
  `Papers.arxiv_2408_14440.prop9_exists_compact_inter_rd`,
  `Papers.arxiv_2408_14440.prop9_implies_thm3_lowerSemicontinuous_infFg_rd`.
- `Papers.arxiv_2408_14440.cor4_alpha_envelopes_rd`,
  `Papers.arxiv_2408_14440.cor4_intended_domain_witness`.

## Source correspondence

- `shortkhalilpaper-arxiv.tex` (`arXiv:2408.14440v1`, lines 337–429):
  - Lines 340–348: Theorem 2.
  - Line 362: lower semicontinuous `supFg` reaching $+\infty$.
  - Lines 365–374: Corollary 3 and $-\infty$ asymptotics.
  - Lines 378–390: Theorem 3 (extended lower semicontinuity for `infFg`).
  - Lines 409–412: Proposition 9 (compact-intersection criterion).
  - Lines 426–429: Corollary 4 (comparison envelopes on $[0, \infty)$).
- See `README.md#formalization-notes` for notes on domain and regularity hypotheses and
  `Papers/arxiv_2408_14440/Errata.lean` for accompanying counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2408_14440

open Bornology Filter Metric Set Topology PaperLib.VariationalAnalysis

section TheoremTwoAndLine362

/-- Unconditional lower semicontinuity of the strict-sublevel supremum
$s \mapsto \sup_{g(x) < s} f(x)$ on $\mathbb{R}^d$ whenever $f$ is lower semicontinuous. -/
theorem thm2_strictSupFg_lowerSemicontinuous {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lsc : LowerSemicontinuous f) :
    LowerSemicontinuous (strictSupFg f g) :=
  lowerSemicontinuous_strictSupFg hf_lsc g

/-- **Repaired Theorem 2, Part 1**: if $f$ is lower semicontinuous and $g$
satisfies sublevel density $[g \le s] \subseteq \overline{[g < s]}$ for all
$s > \inf_{\mathbb{R}^d} g$, then $f^{\vee g}$ is lower semicontinuous on
$\{s \in \mathbb{R} \mid \inf_{\mathbb{R}^d} g \le s\}$. -/
theorem thm2_part1_repaired_lowerSemicontinuousOn {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lsc : LowerSemicontinuous f)
    (hg_dens : ∀ s : ℝ, (⨅ x, (g x : EReal)) < s → {x | g x ≤ s} ⊆ closure {x | g x < s}) :
    LowerSemicontinuousOn (supFg f g) {s : ℝ | (⨅ x, (g x : EReal)) ≤ s} :=
  lowerSemicontinuousOn_supFg hf_lsc hg_dens

/-- **Repaired Theorem 2, Part 2**: if $g$ is lower semicontinuous and
level-bounded and $f$ is upper semicontinuous, then $f^{\vee g}$ is globally upper semicontinuous
on $\mathbb{R}$ and is finite and attained by a maximizer on $[g \le s]$ for every
$s \ge \inf_{\mathbb{R}^d} g$. -/
theorem thm2_part2_repaired_upperSemicontinuous {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lsc : LowerSemicontinuous g) (hg_lb : IsLevelBounded g) (hf_usc : UpperSemicontinuous f) :
    UpperSemicontinuous (supFg f g) ∧
      ∀ s : ℝ, (⨅ x, (g x : EReal)) ≤ s →
        supFg f g s ≠ ⊥ ∧ supFg f g s ≠ ⊤ ∧ ∃ x₀, g x₀ ≤ s ∧ (f x₀ : EReal) = supFg f g s :=
  ⟨upperSemicontinuous_supFg hg_lsc hg_lb hf_usc,
    fun _ hs ↦ exists_isMax_supFg_of_iInf_le hg_lsc hg_lb hf_usc hs⟩

/-- **Theorem 2, Part 2 asymptotic clause**: for $d \ge 1$, if $f$ is
level-bounded then $\lim_{s \to +\infty} f^{\vee g}(s) = +\infty$. -/
theorem thm2_part2_tendsto_atTop {d : ℕ} [NeZero d] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lb : IsLevelBounded f) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Tendsto (supFg f g) atTop (𝓝 (⊤ : EReal)) :=
  tendsto_supFg_atTop hf_lb not_isBounded_univ_of_nontrivial g

/-- **Repaired Theorem 2, continuity clause**: if $f$ is continuous, $g$ is
lower semicontinuous and level-bounded, and $g$ satisfies sublevel density above
$\inf_{\mathbb{R}^d} g$, then $f^{\vee g}$ is continuous on
$\{s \in \mathbb{R} \mid \inf_{\mathbb{R}^d} g \le s\}$. -/
theorem thm2_repaired_continuousOn {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hg_lsc : LowerSemicontinuous g) (hg_lb : IsLevelBounded g)
    (hg_dens : ∀ s : ℝ, (⨅ x, (g x : EReal)) < s → {x | g x ≤ s} ⊆ closure {x | g x < s}) :
    ContinuousOn (supFg f g) {s : ℝ | (⨅ x, (g x : EReal)) ≤ s} :=
  continuousOn_supFg hf_cont hg_lsc hg_lb hg_dens

/-- Unbounded-at-zero objective $f(x) = 1/x$ ($x > 0$) and $0$ ($x \le 0$) from the line-362
example. -/
noncomputable def reciprocalPos (x : ℝ) : ℝ :=
  if 0 < x then 1 / x else 0

lemma reciprocalPos_def (x : ℝ) :
    reciprocalPos x = if 0 < x then 1 / x else 0 :=
  rfl

@[simp, grind =]
lemma reciprocalPos_of_pos {x : ℝ} (hx : 0 < x) : reciprocalPos x = 1 / x := by
  simp [reciprocalPos_def, hx]

@[simp, grind =]
lemma reciprocalPos_of_nonpos {x : ℝ} (hx : x ≤ 0) : reciprocalPos x = 0 := by
  simp [reciprocalPos_def, not_lt.mpr hx]

lemma reciprocalPos_nonneg (x : ℝ) : 0 ≤ reciprocalPos x := by
  by_cases hx : 0 < x
  · rw [reciprocalPos_of_pos hx]; positivity
  · rw [reciprocalPos_of_nonpos (not_lt.mp hx)]

/-- `reciprocalPos` is globally lower semicontinuous on $\mathbb{R}$. -/
theorem line362_lowerSemicontinuous_reciprocalPos : LowerSemicontinuous reciprocalPos := by
  intro x c hc
  by_cases hx : 0 < x
  · have heq : reciprocalPos =ᶠ[𝓝 x] fun y ↦ 1 / y :=
      Eventually.mono (isOpen_Ioi.mem_nhds hx) fun y hy ↦ reciprocalPos_of_pos hy
    have hcont : ContinuousAt reciprocalPos x :=
      ((continuousAt_const.div continuousAt_id hx.ne').congr heq.symm)
    exact hcont.lowerSemicontinuousAt c hc
  · rw [reciprocalPos_of_nonpos (not_lt.mp hx)] at hc
    exact Eventually.of_forall fun y ↦ hc.trans_le (reciprocalPos_nonneg y)

/-- Line-362 example with the increasing lower semicontinuous nonnegative constraint
$g(x) = \max(x, 0)$: `supFg reciprocalPos g` equals $0$ at $s = 0$, $+\infty$ for $s > 0$, and
$-\infty$ for $s < 0$, is lower semicontinuous on $[0, \infty)$, and its strict-sublevel analogue
`strictSupFg reciprocalPos g` is globally lower semicontinuous on $\mathbb{R}$. -/
theorem line362_supFg_nonneg_ramp_eq :
    let g : ℝ → ℝ := fun x ↦ max x 0
    Monotone g ∧ LowerSemicontinuous g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ s : ℝ, supFg reciprocalPos g s =
        if s < 0 then ⊥ else if s = 0 then (0 : EReal) else ⊤) ∧
      LowerSemicontinuousOn (supFg reciprocalPos g) (Set.Ici 0) ∧
      LowerSemicontinuous (strictSupFg reciprocalPos g) := by
  let g : ℝ → ℝ := fun x ↦ max x 0
  have hg_mono : Monotone g := fun _ _ hab ↦ max_le_max_right 0 hab
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_id.max continuous_const).lowerSemicontinuous
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ le_max_right x 0
  have hformula : ∀ s : ℝ, supFg reciprocalPos g s =
      if s < 0 then ⊥ else if s = 0 then (0 : EReal) else ⊤ := by
    intro s
    by_cases hs_lt : s < 0
    · simp only [hs_lt, ↓reduceIte]
      refine supFg_empty (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
      linarith [hg_nonneg x, show max x 0 ≤ s from hx]
    · simp only [hs_lt, ↓reduceIte]
      have hs_ge : 0 ≤ s := not_lt.mp hs_lt
      rcases eq_or_lt_of_le hs_ge with rfl | hs_pos
      · simp only [↓reduceIte]
        refine le_antisymm ?_ ?_
        · refine supFg_le_iff.mpr fun x hx ↦ ?_
          have hx0 : x ≤ 0 := (le_max_left x 0).trans hx
          simp [hx0]
        · simpa using le_supFg (f := reciprocalPos) (g := g) (s := 0) (x := 0) (by simp [g])
      · simp only [hs_pos.ne', ↓reduceIte]
        refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
        induction c with
        | bot => exact bot_le
        | top => exact absurd hc (lt_irrefl _)
        | coe M =>
          let eps : ℝ := min (s / 2) (1 / (max M 0 + 1))
          have heps_pos : 0 < eps := lt_min (half_pos hs_pos) (div_pos one_pos (by positivity))
          have heps_le_s : eps ≤ s := (min_le_left _ _).trans (half_lt_self hs_pos).le
          have hge_eps : g eps ≤ s := max_le heps_le_s hs_pos.le
          have hM_lt : M < reciprocalPos eps := by
            rw [reciprocalPos_of_pos heps_pos]
            have hle : eps ≤ 1 / (max M 0 + 1) := min_le_right _ _
            have hinv : max M 0 + 1 ≤ 1 / eps := by
              rw [le_div_iff₀ heps_pos]
              have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ max M 0 + 1)
              have hcancel : (max M 0 + 1) * (1 / (max M 0 + 1)) = 1 :=
                mul_one_div_cancel (by positivity)
              linarith
            linarith [le_max_left M 0]
          exact (EReal.coe_lt_coe_iff.mpr hM_lt).le.trans (le_supFg hge_eps)
  have hlsc_Ici : LowerSemicontinuousOn (supFg reciprocalPos g) (Set.Ici 0) := by
    have hinf_g : (⨅ x : ℝ, (g x : EReal)) = 0 := le_antisymm
      ((iInf_le (fun x ↦ (g x : EReal)) 0).trans_eq (by simp [g]))
      (le_iInf fun x ↦ EReal.coe_nonneg.mpr (hg_nonneg x))
    have hlsc := lowerSemicontinuousOn_supFg line362_lowerSemicontinuous_reciprocalPos
      (g := g) fun s hs ↦ by
        have hs_pos : 0 < s := by
          rw [hinf_g, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hs
          exact hs
        intro x hx
        have hx_le : x ≤ s := (le_max_left x 0).trans hx
        rcases eq_or_lt_of_le hx_le with rfl | hx_lt
        · have hlim : Tendsto (fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
            simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
          change g (x - 1 / ((n : ℝ) + 1)) < x
          refine max_lt (sub_lt_self x (div_pos one_pos (by positivity))) hs_pos
        · exact subset_closure (max_lt hx_lt hs_pos)
    refine hlsc.mono fun s hs ↦ ?_
    change (⨅ x : ℝ, (g x : EReal)) ≤ (s : EReal)
    rw [hinf_g]
    exact EReal.coe_nonneg.mpr hs
  exact ⟨hg_mono, hg_lsc, hg_nonneg, hformula, hlsc_Ici,
    lowerSemicontinuous_strictSupFg line362_lowerSemicontinuous_reciprocalPos g⟩

end TheoremTwoAndLine362

section CorollaryThree

/-- **Repaired Corollary 3, Part 1**: if $f$ is upper semicontinuous and
$g$ satisfies superlevel density $[s \le g] \subseteq \overline{[s < g]}$ for all
$s < \sup_{\mathbb{R}^d} g$, then $f^{\wedge g}$ is upper semicontinuous on
$\{s \in \mathbb{R} \mid s \le \sup_{\mathbb{R}^d} g\}$. -/
theorem cor3_part1_repaired_upperSemicontinuousOn {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_usc : UpperSemicontinuous f)
    (hg_dens : ∀ s : ℝ, (s : EReal) < ⨆ x, (g x : EReal) →
      {x | s ≤ g x} ⊆ closure {x | s < g x}) :
    UpperSemicontinuousOn (infFg f g) {s : ℝ | (s : EReal) ≤ ⨆ x, (g x : EReal)} :=
  upperSemicontinuousOn_infFg hf_usc hg_dens

/-- **Repaired Corollary 3, Part 2**: if $g$ is upper semicontinuous with
$-g$ level-bounded and $f$ is lower semicontinuous, then $f^{\wedge g}$ is globally lower
semicontinuous on $\mathbb{R}$ and is finite and attained by a minimizer on $[s \le g]$ for every
$s \le \sup_{\mathbb{R}^d} g$. -/
theorem cor3_part2_repaired_lowerSemicontinuous {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_usc : UpperSemicontinuous g) (hg_lb : IsLevelBounded (-g))
    (hf_lsc : LowerSemicontinuous f) :
    LowerSemicontinuous (infFg f g) ∧
      ∀ s : ℝ, (s : EReal) ≤ ⨆ x, (g x : EReal) →
        infFg f g s ≠ ⊥ ∧ infFg f g s ≠ ⊤ ∧ ∃ x₀, s ≤ g x₀ ∧ (f x₀ : EReal) = infFg f g s :=
  ⟨lowerSemicontinuous_infFg hg_usc hg_lb hf_lsc,
    fun _ hs ↦ exists_isMin_infFg_of_le_iSup hg_usc hg_lb hf_lsc hs⟩

/-- **Repaired Corollary 3, continuity clause**: if $f$ is continuous, $g$
is upper semicontinuous with $-g$ level-bounded, and $g$ satisfies superlevel density below
$\sup_{\mathbb{R}^d} g$, then $f^{\wedge g}$ is continuous on
$\{s \in \mathbb{R} \mid s \le \sup_{\mathbb{R}^d} g\}$. -/
theorem cor3_repaired_continuousOn {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hg_usc : UpperSemicontinuous g) (hg_lb : IsLevelBounded (-g))
    (hg_dens : ∀ s : ℝ, (s : EReal) < ⨆ x, (g x : EReal) →
      {x | s ≤ g x} ⊆ closure {x | s < g x}) :
    ContinuousOn (infFg f g) {s : ℝ | (s : EReal) ≤ ⨆ x, (g x : EReal)} :=
  continuousOn_infFg hf_cont hg_usc hg_lb hg_dens

/-- Line-374 asymptotic remark: for $d \ge 1$, if $-f$ is level-bounded then
$\lim_{s \to -\infty} f^{\wedge g}(s) = -\infty$. -/
theorem cor3_tendsto_atBot {d : ℕ} [NeZero d] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lb : IsLevelBounded (-f)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Tendsto (infFg f g) atBot (𝓝 (⊥ : EReal)) :=
  tendsto_infFg_atBot hf_lb not_isBounded_univ_of_nontrivial g

end CorollaryThree

section TheoremThreePropNineAndCorollaryFour

/-- **Theorem 3 (Extended lower semicontinuity for `infFg`)**: global lower semicontinuity of
$f^{\wedge g}$ on $\mathbb{R}$ via compact-intersection localization without requiring
level-boundedness of $-g$. -/
theorem thm3_lowerSemicontinuous_infFg_rd {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_usc : UpperSemicontinuous g)
    (hg_max : (⨆ x, (g x : EReal)) < ⊤ →
      ∃ x, (g x : EReal) = ⨆ y, (g y : EReal))
    {C : ℝ → Set (EuclideanSpace ℝ (Fin d))} (hC_comp : ∀ t : ℝ, IsCompact (C t))
    (hC_eq : ∀ s t : ℝ, (⨅ x, (g x : EReal)) < s → s ≤ t →
      (t : EReal) ≤ ⨆ x, (g x : EReal) →
      infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' ({x | s ≤ g x} ∩ C t)))
    (hf_lsc : LowerSemicontinuous f) :
    LowerSemicontinuous (infFg f g) :=
  lowerSemicontinuous_infFg_of_compact_inter hg_usc hg_max hC_comp hC_eq hf_lsc

/-- Equivalence step connecting Proposition 9's dichotomy ("unbounded from above or bounded from
above with a global maximizer") to the extended-real attainment condition of Theorem 3. -/
theorem prop9_sup_dichotomy_to_hg_max {E : Type*} (g : E → ℝ)
    (hg : ¬ BddAbove (range g) ∨ (BddAbove (range g) ∧ ∃ x : E, IsMaxOn g Set.univ x)) :
    (⨆ x : E, (g x : EReal)) < ⊤ → ∃ x : E, (g x : EReal) = ⨆ y : E, (g y : EReal) := by
  intro hlt
  rcases hg with hunbdd | ⟨_, x₀, hx₀⟩
  · have htop : (⨆ x : E, (g x : EReal)) = ⊤ := by
      refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
      induction c with
      | bot => exact bot_le
      | top => exact absurd hc (lt_irrefl _)
      | coe M =>
        rw [not_bddAbove_iff] at hunbdd
        obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hunbdd M
        exact (EReal.coe_lt_coe_iff.mpr hx).le.trans (le_iSup (fun y : E ↦ (g y : EReal)) x)
    exact absurd (htop ▸ hlt) (lt_irrefl _)
  · refine ⟨x₀, le_antisymm (le_iSup (fun y : E ↦ (g y : EReal)) x₀) ?_⟩
    exact iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (hx₀ (mem_univ y))

/-- **Proposition 9 (Compact-intersection criterion)**: on $\mathbb{R}^d$, if $g$ is either
unbounded above or attains its global maximum and $f$ is level-bounded and lower semicontinuous,
then the compact-intersection condition of Theorem 3 holds. (Upper semicontinuity of $g$ is not
needed to build $C$ and is therefore omitted.) -/
theorem prop9_exists_compact_inter_rd {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ¬ BddAbove (range g) ∨
      (BddAbove (range g) ∧ ∃ x : EuclideanSpace ℝ (Fin d), IsMaxOn g Set.univ x))
    (hf_lb : IsLevelBounded f) (hf_lsc : LowerSemicontinuous f) :
    ∃ C : ℝ → Set (EuclideanSpace ℝ (Fin d)), (∀ t : ℝ, IsCompact (C t)) ∧
      ∀ s t : ℝ, s ≤ t → (t : EReal) ≤ ⨆ x, (g x : EReal) →
        infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' ({x | s ≤ g x} ∩ C t)) :=
  exists_compact_inter_infFg_of_isLevelBounded (prop9_sup_dichotomy_to_hg_max g hg) hf_lb hf_lsc

/-- Combined Proposition 9 + Theorem 3 consequence: if $g$ is upper semicontinuous and either
unbounded above or attains its global maximum, and $f$ is lower semicontinuous and level-bounded on
$\mathbb{R}^d$, then `infFg f g` is globally lower semicontinuous on $\mathbb{R}$. -/
theorem prop9_implies_thm3_lowerSemicontinuous_infFg_rd {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_usc : UpperSemicontinuous g)
    (hg : ¬ BddAbove (range g) ∨
      (BddAbove (range g) ∧ ∃ x : EuclideanSpace ℝ (Fin d), IsMaxOn g Set.univ x))
    (hf_lb : IsLevelBounded f) (hf_lsc : LowerSemicontinuous f) :
    LowerSemicontinuous (infFg f g) := by
  obtain ⟨C, hC_comp, hC_eq⟩ := prop9_exists_compact_inter_rd hg hf_lb hf_lsc
  exact thm3_lowerSemicontinuous_infFg_rd hg_usc (prop9_sup_dichotomy_to_hg_max g hg) hC_comp
    (fun s t _ hst ht ↦ hC_eq s t hst ht) hf_lsc

/-- **Corollary 4**: for $d \ge 1$, when $f : \mathbb{R}^d \to \mathbb{R}$ is continuous and
level-bounded, both Hahn–Khalil radial comparison functions $\underline{\alpha}^f$ and
$\overline{\alpha}^f$ are increasing, finite-valued and continuous on $[0, \infty)$ (both in
$\overline{\mathbb{R}}$ and as real-valued maps), diverge to $+\infty$ as $s \to +\infty$, and are
level-bounded on $[0, \infty)$. -/
theorem cor4_alpha_envelopes_rd {d : ℕ} [NeZero d] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_lb : IsLevelBounded f) :
    Monotone (alphaInf f) ∧ Monotone (alphaSup f) ∧
      MonotoneOn (fun s ↦ (alphaInf f s).toReal) (Set.Ici 0) ∧
      MonotoneOn (fun s ↦ (alphaSup f s).toReal) (Set.Ici 0) ∧
      ContinuousOn (alphaInf f) (Set.Ici 0) ∧ ContinuousOn (alphaSup f) (Set.Ici 0) ∧
      ContinuousOn (fun s ↦ (alphaInf f s).toReal) (Set.Ici 0) ∧
      ContinuousOn (fun s ↦ (alphaSup f s).toReal) (Set.Ici 0) ∧
      (∀ s ∈ Set.Ici (0 : ℝ),
        alphaInf f s ≠ ⊥ ∧ alphaInf f s ≠ ⊤ ∧ alphaSup f s ≠ ⊥ ∧ alphaSup f s ≠ ⊤) ∧
      Tendsto (alphaInf f) atTop (𝓝 (⊤ : EReal)) ∧
      Tendsto (alphaSup f) atTop (𝓝 (⊤ : EReal)) ∧
      IsLevelBoundedOn (fun s ↦ (alphaInf f s).toReal) (Set.Ici 0) ∧
      IsLevelBoundedOn (fun s ↦ (alphaSup f s).toReal) (Set.Ici 0) := by
  have hfin_inf : ∀ s ∈ Set.Ici (0 : ℝ), alphaInf f s ≠ ⊥ ∧ alphaInf f s ≠ ⊤ := fun _ hs ↦
    ⟨(alphaInf_ne_bot_and_ne_top hf_cont.lowerSemicontinuous hf_lb hs).1,
      (alphaInf_ne_bot_and_ne_top hf_cont.lowerSemicontinuous hf_lb hs).2.1⟩
  have hfin_sup : ∀ s ∈ Set.Ici (0 : ℝ), alphaSup f s ≠ ⊥ ∧ alphaSup f s ≠ ⊤ := fun _ hs ↦
    ⟨(alphaSup_ne_bot_and_ne_top hf_cont.upperSemicontinuous hs).1,
      (alphaSup_ne_bot_and_ne_top hf_cont.upperSemicontinuous hs).2.1⟩
  have hmono_inf_real : MonotoneOn (fun s ↦ (alphaInf f s).toReal) (Set.Ici 0) :=
    fun s hs t ht hst ↦ EReal.toReal_le_toReal (monotone_alphaInf f hst) (hfin_inf s hs).1
      (hfin_inf t ht).2
  have hmono_sup_real : MonotoneOn (fun s ↦ (alphaSup f s).toReal) (Set.Ici 0) :=
    fun s hs t ht hst ↦ EReal.toReal_le_toReal (monotone_alphaSup f hst) (hfin_sup s hs).1
      (hfin_sup t ht).2
  exact ⟨monotone_alphaInf f, monotone_alphaSup f, hmono_inf_real, hmono_sup_real,
    continuousOn_alphaInf_Ici hf_cont hf_lb, continuousOn_alphaSup_Ici hf_cont,
    continuousOn_toReal_alphaInf_Ici hf_cont hf_lb, continuousOn_toReal_alphaSup_Ici hf_cont,
    fun s hs ↦ ⟨(hfin_inf s hs).1, (hfin_inf s hs).2, (hfin_sup s hs).1, (hfin_sup s hs).2⟩,
    tendsto_alphaInf_atTop hf_lb, tendsto_alphaSup_atTop hf_lb,
    isLevelBoundedOn_toReal_alphaInf_Ici hf_cont.lowerSemicontinuous hf_lb,
    isLevelBoundedOn_toReal_alphaSup_Ici hf_cont.upperSemicontinuous hf_lb⟩

/-- Intended-domain witness for `cor4_alpha_envelopes_rd` in every dimension $d \ge 1$. -/
theorem cor4_intended_domain_witness (d : ℕ) [NeZero d] :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
    Continuous f ∧ IsLevelBounded f ∧
      ContinuousOn (fun s ↦ (alphaInf f s).toReal) (Set.Ici 0) ∧
      ContinuousOn (fun s ↦ (alphaSup f s).toReal) (Set.Ici 0) ∧
      IsLevelBoundedOn (fun s ↦ (alphaInf f s).toReal) (Set.Ici 0) ∧
      IsLevelBoundedOn (fun s ↦ (alphaSup f s).toReal) (Set.Ici 0) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf_cont : Continuous f := continuous_norm.pow 2
  have hf_lb : IsLevelBounded f := by
    rw [isLevelBounded_iff_forall_exists_pos]
    intro M
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x hx ↦ ?_⟩
    have h1 : 1 < ‖x‖ := (le_max_right M 1).trans_lt hx
    have hM : M < ‖x‖ := (le_max_left M 1).trans_lt hx
    nlinarith
  have hc4 := cor4_alpha_envelopes_rd hf_cont hf_lb
  exact ⟨hf_cont, hf_lb, hc4.2.2.2.2.2.2.1, hc4.2.2.2.2.2.2.2.1, hc4.2.2.2.2.2.2.2.2.2.2.2.1,
    hc4.2.2.2.2.2.2.2.2.2.2.2.2⟩

end TheoremThreePropNineAndCorollaryFour

end Papers.arxiv_2408_14440
