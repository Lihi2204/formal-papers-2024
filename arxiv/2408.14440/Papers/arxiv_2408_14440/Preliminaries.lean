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
public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Berge
public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.LevelBounded

import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Section 2: Semicontinuity, Level-Boundedness, and Berge's Maximum Theorem

Formalization of Section 2 of Assalé Adjé, *A Parametric Optimization
Point-Of-View of Comparison Functions* (`arXiv:2408.14440`, 2024-08-26):

- **Subsection 2.1.1 (Semicontinuity, compact attainment, and level sets)**: metric
  $(\varepsilon,\eta)$-characterizations on subsets $X \subseteq \mathbb{R}^d$, negation duality
  between upper and lower semicontinuity, sequential $\liminf$/$\limsup$ characterizations,
  closedness of sublevel (`sublevelSetOn`, `sublevelSet`), superlevel (`superlevelSetOn`,
  `superlevelSet`), and level-slab (`levelSlabSetOn`, `levelSlabSet`) sets, continuity as joint
  lower and upper semicontinuity, and attainment on nonempty compact sets.
- **Subsection 2.1.2 (Level-boundedness)**: equivalence between boundedness of all sublevels,
  cobounded divergence, and the $(\forall M, \exists r > 0, \|x\| > r \implies f(x) > M)$ quantifier
  criterion on $X \subseteq \mathbb{R}^d$, coercive attainment on $\mathbb{R}^d$ and sublevel
  closures, and divergence/level surjectivity on $\mathbb{R}^d$ ($d \ge 1$).
- **Subsection 2.2 (Set-valued maps, Kuratowski limits, and Berge's maximum theorem)**: domain
  and graph (`setValuedDomain`, `setValuedGraph`), lower and upper hemicontinuity equivalences
  (Propositions 1–2), Painlevé–Kuratowski limits of monotone
  increasing set sequences, and Berge's maximum theorem (Theorem 1).

## Main declarations

- `Papers.arxiv_2408_14440.sublevelSetOn`, `Papers.arxiv_2408_14440.superlevelSetOn`,
  `Papers.arxiv_2408_14440.levelSlabSetOn`, `Papers.arxiv_2408_14440.sublevelSet`,
  `Papers.arxiv_2408_14440.superlevelSet`, `Papers.arxiv_2408_14440.levelSlabSet`.
- `Papers.arxiv_2408_14440.lowerSemicontinuousWithinAt_iff_norm_real`,
  `Papers.arxiv_2408_14440.upperSemicontinuousWithinAt_iff_norm_real`,
  `Papers.arxiv_2408_14440.lowerSemicontinuousWithinAt_iff_norm_ereal`,
  `Papers.arxiv_2408_14440.upperSemicontinuousWithinAt_iff_neg_lower_ereal`,
  `Papers.arxiv_2408_14440.lowerSemicontinuousWithinAt_iff_seq_liminf_ereal`,
  `Papers.arxiv_2408_14440.upperSemicontinuousWithinAt_iff_seq_limsup_ereal`,
  `Papers.arxiv_2408_14440.lowerSemicontinuousOn_iff_isClosed_sublevelOn`,
  `Papers.arxiv_2408_14440.upperSemicontinuousOn_iff_isClosed_superlevelOn`,
  `Papers.arxiv_2408_14440.lowerSemicontinuous_iff_isClosed_sublevelSet`,
  `Papers.arxiv_2408_14440.upperSemicontinuous_iff_isClosed_superlevelSet`,
  `Papers.arxiv_2408_14440.continuousWithinAt_iff_lower_upper_real`,
  `Papers.arxiv_2408_14440.exists_isMinOn_and_isMaxOn_of_isCompact`.
- `Papers.arxiv_2408_14440.levelBoundedOn_tfae_rd`,
  `Papers.arxiv_2408_14440.lsc_levelBounded_bddBelow_and_isMin_rd`,
  `Papers.arxiv_2408_14440.lsc_minOn_closure_sublevel_rd`,
  `Papers.arxiv_2408_14440.levelBounded_iSup_eq_top_rd`,
  `Papers.arxiv_2408_14440.levelBounded_exists_eq_of_continuous_rd`.
- `Papers.arxiv_2408_14440.setValuedDomain`, `Papers.arxiv_2408_14440.setValuedGraph`,
  `Papers.arxiv_2408_14440.prop1_lowerHemicontinuous_tfae`,
  `Papers.arxiv_2408_14440.prop2_upperHemicontinuous_tfae`,
  `Papers.arxiv_2408_14440.pk_limit_of_monotone_subset`,
  `Papers.arxiv_2408_14440.pk_liminf_seq_equiv`,
  `Papers.arxiv_2408_14440.pk_limsup_seq_equiv`,
  `Papers.arxiv_2408_14440.theorem1_berge_part1`,
  `Papers.arxiv_2408_14440.theorem1_berge_part2`.

## Source correspondence

- `shortkhalilpaper-arxiv.tex` (`arXiv:2408.14440`, lines 117–189):
  - Lines 123–136: semicontinuity definitions, level sets, compact attainment.
  - Lines 138–143: level-boundedness, coercive attainment, unboundedness, surjectivity.
  - Lines 145–159: set-valued domain/graph and Proposition 1.
  - Lines 161–169: Proposition 2.
  - Line 175: sequential Painlevé–Kuratowski limits and monotone set sequences.
  - Lines 179–189: Theorem 1 (Berge maximum theorem).

## Formalization Notes

Line 123 states the metric lower-semicontinuity criterion $f(y) \ge f(x) - \varepsilon$ for
$f : X \to \overline{\mathbb{R}}$ without separating the $f(x) = +\infty$ case;
`lowerSemicontinuousWithinAt_iff_norm_ereal` records the finite, $-\infty$, and $+\infty$ cases
explicitly (and `lowerSemicontinuousWithinAt_iff_norm_real` covers $f : X \to \mathbb{R}$).
Line 175's sequential $\mathrm{PK}\text{-}\liminf$ requires $x_n \in C_n$ eventually (or
nonemptiness of every $C_n$ for all $n \in \mathbb{N}$). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_14440

open Bornology Filter Metric Set Topology TopologicalSpace PaperLib.VariationalAnalysis

section LevelSets

variable {E : Type*}

/-- Sublevel set $[f \le \alpha]_X = \{x \in X \mid f(x) \le \alpha\}$. -/
def sublevelSetOn (f : E → ℝ) (X : Set E) (α : ℝ) : Set E :=
  {x ∈ X | f x ≤ α}

/-- Superlevel set $[\alpha \le f]_X = \{x \in X \mid \alpha \le f(x)\}$. -/
def superlevelSetOn (f : E → ℝ) (X : Set E) (α : ℝ) : Set E :=
  {x ∈ X | α ≤ f x}

/-- Level slab $[\alpha \le f \le \beta]_X = \{x \in X \mid \alpha \le f(x) \le \beta\}$. -/
def levelSlabSetOn (f : E → ℝ) (X : Set E) (α β : ℝ) : Set E :=
  {x ∈ X | α ≤ f x ∧ f x ≤ β}

/-- Ambient sublevel set $[f \le \alpha] = \{x \in E \mid f(x) \le \alpha\}$. -/
def sublevelSet (f : E → ℝ) (α : ℝ) : Set E :=
  sublevelSetOn f Set.univ α

/-- Ambient superlevel set $[\alpha \le f] = \{x \in E \mid \alpha \le f(x)\}$. -/
def superlevelSet (f : E → ℝ) (α : ℝ) : Set E :=
  superlevelSetOn f Set.univ α

/-- Ambient level slab $[\alpha \le f \le \beta] = \{x \in E \mid \alpha \le f(x) \le \beta\}$. -/
def levelSlabSet (f : E → ℝ) (α β : ℝ) : Set E :=
  levelSlabSetOn f Set.univ α β

lemma sublevelSetOn_def (f : E → ℝ) (X : Set E) (α : ℝ) :
    sublevelSetOn f X α = {x ∈ X | f x ≤ α} :=
  rfl

lemma superlevelSetOn_def (f : E → ℝ) (X : Set E) (α : ℝ) :
    superlevelSetOn f X α = {x ∈ X | α ≤ f x} :=
  rfl

lemma levelSlabSetOn_def (f : E → ℝ) (X : Set E) (α β : ℝ) :
    levelSlabSetOn f X α β = {x ∈ X | α ≤ f x ∧ f x ≤ β} :=
  rfl

lemma sublevelSet_def (f : E → ℝ) (α : ℝ) :
    sublevelSet f α = {x : E | f x ≤ α} := by
  ext x; simp [sublevelSet, sublevelSetOn]

lemma superlevelSet_def (f : E → ℝ) (α : ℝ) :
    superlevelSet f α = {x : E | α ≤ f x} := by
  ext x; simp [superlevelSet, superlevelSetOn]

lemma levelSlabSet_def (f : E → ℝ) (α β : ℝ) :
    levelSlabSet f α β = {x : E | α ≤ f x ∧ f x ≤ β} := by
  ext x; simp [levelSlabSet, levelSlabSetOn]

@[simp, grind =]
lemma mem_sublevelSetOn_iff {f : E → ℝ} {X : Set E} {α : ℝ} {x : E} :
    x ∈ sublevelSetOn f X α ↔ x ∈ X ∧ f x ≤ α :=
  Iff.rfl

@[simp, grind =]
lemma mem_superlevelSetOn_iff {f : E → ℝ} {X : Set E} {α : ℝ} {x : E} :
    x ∈ superlevelSetOn f X α ↔ x ∈ X ∧ α ≤ f x :=
  Iff.rfl

@[simp, grind =]
lemma mem_levelSlabSetOn_iff {f : E → ℝ} {X : Set E} {α β : ℝ} {x : E} :
    x ∈ levelSlabSetOn f X α β ↔ x ∈ X ∧ α ≤ f x ∧ f x ≤ β :=
  Iff.rfl

@[simp, grind =]
lemma mem_sublevelSet_iff {f : E → ℝ} {α : ℝ} {x : E} :
    x ∈ sublevelSet f α ↔ f x ≤ α := by
  simp [sublevelSet_def]

@[simp, grind =]
lemma mem_superlevelSet_iff {f : E → ℝ} {α : ℝ} {x : E} :
    x ∈ superlevelSet f α ↔ α ≤ f x := by
  simp [superlevelSet_def]

@[simp, grind =]
lemma mem_levelSlabSet_iff {f : E → ℝ} {α β : ℝ} {x : E} :
    x ∈ levelSlabSet f α β ↔ α ≤ f x ∧ f x ≤ β := by
  simp [levelSlabSet_def]

@[simp]
lemma sublevelSetOn_univ (f : E → ℝ) (α : ℝ) :
    sublevelSetOn f Set.univ α = sublevelSet f α :=
  rfl

@[simp]
lemma superlevelSetOn_univ (f : E → ℝ) (α : ℝ) :
    superlevelSetOn f Set.univ α = superlevelSet f α :=
  rfl

@[simp]
lemma levelSlabSetOn_univ (f : E → ℝ) (α β : ℝ) :
    levelSlabSetOn f Set.univ α β = levelSlabSet f α β :=
  rfl

end LevelSets

section SemicontinuityPreliminaries

/-- Metric $(\varepsilon,\eta)$-characterization of lower semicontinuity at $x$ within $X$ for a
real-valued function on a real seminormed space. -/
theorem lowerSemicontinuousWithinAt_iff_norm_real {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {X : Set E} {x : E} :
    LowerSemicontinuousWithinAt f X x ↔
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ y ∈ X, ‖x - y‖ ≤ η → f x - ε ≤ f y := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hf (f x - ε) (sub_lt_self (f x) hε))
    refine ⟨δ / 2, half_pos hδ, fun y hy hnorm ↦ ?_⟩
    have hmem : y ∈ Metric.ball x δ ∩ X := by
      refine ⟨?_, hy⟩
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      exact hnorm.trans_lt (half_lt_self hδ)
    exact (hball hmem).le
  · intro h c hc
    let ε : ℝ := (f x - c) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hc)
    obtain ⟨η, hη, hbound⟩ := h ε hε
    refine Metric.mem_nhdsWithin_iff.mpr ⟨η, hη, fun y ⟨hy_ball, hyX⟩ ↦ ?_⟩
    have hnorm : ‖x - y‖ ≤ η := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
      exact hy_ball.le
    have hle := hbound y hyX hnorm
    change c < f y
    linarith [show ε = (f x - c) / 2 from rfl]

/-- Metric $(\varepsilon,\eta)$-characterization of upper semicontinuity at $x$ within $X$ for a
real-valued function on a real seminormed space. -/
theorem upperSemicontinuousWithinAt_iff_norm_real {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {X : Set E} {x : E} :
    UpperSemicontinuousWithinAt f X x ↔
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ y ∈ X, ‖x - y‖ ≤ η → f y ≤ f x + ε := by
  rw [← lowerSemicontinuousWithinAt_neg_iff, lowerSemicontinuousWithinAt_iff_norm_real]
  refine forall₂_congr fun ε _ ↦ exists_congr fun η ↦ and_congr_right fun _ ↦
    forall₂_congr fun y _ ↦ forall_congr' fun _ ↦ ?_
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- Metric characterization of lower semicontinuity at $x$ within $X$ for an extended-real function
on a real seminormed space, separating $-\infty$, $+\infty$, and finite values. -/
theorem lowerSemicontinuousWithinAt_iff_norm_ereal {E : Type*} [SeminormedAddCommGroup E]
    {f : E → EReal} {X : Set E} {x : E} :
    LowerSemicontinuousWithinAt f X x ↔
      f x = ⊥ ∨
        (f x = ⊤ ∧
          ∀ M : ℝ, ∃ η : ℝ, 0 < η ∧ ∀ y ∈ X, ‖x - y‖ ≤ η → (M : EReal) ≤ f y) ∨
        ∃ r : ℝ, f x = (r : EReal) ∧
          ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
            ∀ y ∈ X, ‖x - y‖ ≤ η → ((r - ε : ℝ) : EReal) ≤ f y := by
  constructor
  · intro hf
    cases hx : f x with
    | bot => exact Or.inl rfl
    | top =>
      refine Or.inr (Or.inl ⟨rfl, fun M ↦ ?_⟩)
      have hlt : ((M : ℝ) : EReal) < f x := hx ▸ EReal.coe_lt_top M
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hf (M : EReal) hlt)
      refine ⟨δ / 2, half_pos hδ, fun y hy hnorm ↦ ?_⟩
      have hmem : y ∈ Metric.ball x δ ∩ X := by
        refine ⟨?_, hy⟩
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        exact hnorm.trans_lt (half_lt_self hδ)
      exact (hball hmem).le
    | coe r =>
      refine Or.inr (Or.inr ⟨r, rfl, fun ε hε ↦ ?_⟩)
      have hlt : ((r - ε : ℝ) : EReal) < f x := by
        rw [hx, EReal.coe_lt_coe_iff]
        exact sub_lt_self r hε
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hf _ hlt)
      refine ⟨δ / 2, half_pos hδ, fun y hy hnorm ↦ ?_⟩
      have hmem : y ∈ Metric.ball x δ ∩ X := by
        refine ⟨?_, hy⟩
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        exact hnorm.trans_lt (half_lt_self hδ)
      exact (hball hmem).le
  · rintro (hbot | ⟨htop, hM⟩ | ⟨r, hr, hε⟩) c hc
    · rw [hbot] at hc; exact absurd hc not_lt_bot
    · rw [htop] at hc
      induction c with
      | bot =>
        obtain ⟨η, hη, hbound⟩ := hM 0
        refine Metric.mem_nhdsWithin_iff.mpr ⟨η, hη, fun y ⟨hy_ball, hyX⟩ ↦ ?_⟩
        have hnorm : ‖x - y‖ ≤ η := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
          exact hy_ball.le
        exact (EReal.bot_lt_coe (0 : ℝ)).trans_le (hbound y hyX hnorm)
      | top => exact absurd hc (lt_irrefl _)
      | coe M =>
        obtain ⟨η, hη, hbound⟩ := hM (M + 1)
        refine Metric.mem_nhdsWithin_iff.mpr ⟨η, hη, fun y ⟨hy_ball, hyX⟩ ↦ ?_⟩
        have hnorm : ‖x - y‖ ≤ η := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
          exact hy_ball.le
        exact (EReal.coe_lt_coe_iff.mpr (lt_add_one M)).trans_le (hbound y hyX hnorm)
    · rw [hr] at hc
      induction c with
      | bot =>
        obtain ⟨η, hη, hbound⟩ := hε 1 one_pos
        refine Metric.mem_nhdsWithin_iff.mpr ⟨η, hη, fun y ⟨hy_ball, hyX⟩ ↦ ?_⟩
        have hnorm : ‖x - y‖ ≤ η := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
          exact hy_ball.le
        exact (EReal.bot_lt_coe (r - 1)).trans_le (hbound y hyX hnorm)
      | top => exact absurd hc not_top_lt
      | coe c =>
        have hc_lt : c < r := EReal.coe_lt_coe_iff.mp hc
        obtain ⟨η, hη, hbound⟩ := hε ((r - c) / 2) (half_pos (sub_pos.mpr hc_lt))
        refine Metric.mem_nhdsWithin_iff.mpr ⟨η, hη, fun y ⟨hy_ball, hyX⟩ ↦ ?_⟩
        have hnorm : ‖x - y‖ ≤ η := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
          exact hy_ball.le
        have hlt_coe : (c : EReal) < ((r - (r - c) / 2 : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by linarith)
        exact hlt_coe.trans_le (hbound y hyX hnorm)

/-- Upper semicontinuity of $f : E \to \overline{\mathbb{R}}$ at $x$ within $X$ is equivalent to
lower semicontinuity of $-f$ at $x$ within $X$. -/
theorem upperSemicontinuousWithinAt_iff_neg_lower_ereal {E : Type*} [TopologicalSpace E]
    {f : E → EReal} {X : Set E} {x : E} :
    UpperSemicontinuousWithinAt f X x ↔ LowerSemicontinuousWithinAt (-f) X x := by
  constructor
  · intro hf
    exact (continuous_neg (G := EReal)).continuousAt.comp_upperSemicontinuousWithinAt_antitone hf
      EReal.neg_strictAnti.antitone
  · intro hf
    have h : UpperSemicontinuousWithinAt (fun y ↦ -(-f y)) X x :=
      (continuous_neg (G := EReal)).continuousAt.comp_lowerSemicontinuousWithinAt_antitone hf
        EReal.neg_strictAnti.antitone
    simpa only [Pi.neg_apply, neg_neg] using h

/-- Sequential $\liminf$ characterization of lower semicontinuity at $x$ within $X$ on any
first-countable space (including $X \subseteq \mathbb{R}^d$). -/
theorem lowerSemicontinuousWithinAt_iff_seq_liminf_ereal {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {f : E → EReal} {X : Set E} {x : E} :
    LowerSemicontinuousWithinAt f X x ↔
      ∀ u : ℕ → E, (∀ k : ℕ, u k ∈ X) → Tendsto u atTop (𝓝 x) →
        f x ≤ liminf (fun k ↦ f (u k)) atTop := by
  constructor
  · intro hf u huX hu
    have huW : Tendsto u atTop (𝓝[X] x) := tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall huX⟩
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    exact le_liminf_of_le (by isBoundedDefault) ((huW.eventually (hf c hc)).mono fun _ h ↦ h.le)
  · intro hseq
    by_contra hnot
    obtain ⟨c, hc, hfreq⟩ : ∃ c < f x, ∃ᶠ y in 𝓝[X] x, f y ≤ c := by
      simp only [LowerSemicontinuousWithinAt, SemicontinuousWithinAt, not_forall] at hnot
      obtain ⟨c, hc, hnot_ev⟩ := hnot
      exact ⟨c, hc, Filter.not_eventually.mp hnot_ev |>.mono fun _ h ↦ le_of_not_gt h⟩
    let l : Filter E := 𝓝[X] x ⊓ 𝓟 {y : E | f y ≤ c}
    have hl_ne : l.NeBot := Filter.inf_principal_neBot_iff.mpr fun U hU ↦ by
      obtain ⟨y, hyf, hyU⟩ := (hfreq.and_eventually hU).exists
      exact ⟨y, hyU, hyf⟩
    obtain ⟨u, hu_lim⟩ := Filter.exists_seq_tendsto l
    have hu_nhds : Tendsto u atTop (𝓝 x) :=
      (tendsto_inf.mp hu_lim).1.mono_right nhdsWithin_le_nhds
    have hu_evX : ∀ᶠ k in atTop, u k ∈ X := (tendsto_inf.mp hu_lim).1 self_mem_nhdsWithin
    have hu_evC : ∀ᶠ k in atTop, f (u k) ≤ c :=
      (tendsto_inf.mp hu_lim).2 (mem_principal_self {y : E | f y ≤ c})
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_evX.and hu_evC)
    let v : ℕ → E := fun k ↦ u (k + N)
    have hv_X : ∀ k : ℕ, v k ∈ X := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1
    have hv_C : ∀ k : ℕ, f (v k) ≤ c := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
    have hv_lim : Tendsto v atTop (𝓝 x) := hu_nhds.comp (tendsto_add_atTop_nat N)
    have hlim_le : liminf (fun k ↦ f (v k)) atTop ≤ c := by
      rw [Filter.liminf_eq]
      refine sSup_le fun b hb ↦ ?_
      obtain ⟨k, hbk⟩ := hb.exists
      exact hbk.trans (hv_C k)
    exact (not_le_of_gt hc) ((hseq v hv_X hv_lim).trans hlim_le)

/-- Sequential $\limsup$ characterization of upper semicontinuity at $x$ within $X$ on any
first-countable space (including $X \subseteq \mathbb{R}^d$). -/
theorem upperSemicontinuousWithinAt_iff_seq_limsup_ereal {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {f : E → EReal} {X : Set E} {x : E} :
    UpperSemicontinuousWithinAt f X x ↔
      ∀ u : ℕ → E, (∀ k : ℕ, u k ∈ X) → Tendsto u atTop (𝓝 x) →
        limsup (fun k ↦ f (u k)) atTop ≤ f x := by
  constructor
  · intro hf u huX hu
    have huW : Tendsto u atTop (𝓝[X] x) := tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall huX⟩
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    exact limsup_le_of_le (by isBoundedDefault)
      ((huW.eventually (hf c hc)).mono fun _ h ↦ h.le)
  · intro hseq
    by_contra hnot
    obtain ⟨c, hc, hfreq⟩ : ∃ c, f x < c ∧ ∃ᶠ y in 𝓝[X] x, c ≤ f y := by
      simp only [UpperSemicontinuousWithinAt, SemicontinuousWithinAt, not_forall] at hnot
      obtain ⟨c, hc, hnot_ev⟩ := hnot
      exact ⟨c, hc, Filter.not_eventually.mp hnot_ev |>.mono fun _ h ↦ le_of_not_gt h⟩
    let l : Filter E := 𝓝[X] x ⊓ 𝓟 {y : E | c ≤ f y}
    have hl_ne : l.NeBot := Filter.inf_principal_neBot_iff.mpr fun U hU ↦ by
      obtain ⟨y, hyf, hyU⟩ := (hfreq.and_eventually hU).exists
      exact ⟨y, hyU, hyf⟩
    obtain ⟨u, hu_lim⟩ := Filter.exists_seq_tendsto l
    have hu_nhds : Tendsto u atTop (𝓝 x) :=
      (tendsto_inf.mp hu_lim).1.mono_right nhdsWithin_le_nhds
    have hu_evX : ∀ᶠ k in atTop, u k ∈ X := (tendsto_inf.mp hu_lim).1 self_mem_nhdsWithin
    have hu_evC : ∀ᶠ k in atTop, c ≤ f (u k) :=
      (tendsto_inf.mp hu_lim).2 (mem_principal_self {y : E | c ≤ f y})
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_evX.and hu_evC)
    let v : ℕ → E := fun k ↦ u (k + N)
    have hv_X : ∀ k : ℕ, v k ∈ X := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1
    have hv_C : ∀ k : ℕ, c ≤ f (v k) := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
    have hv_lim : Tendsto v atTop (𝓝 x) := hu_nhds.comp (tendsto_add_atTop_nat N)
    have hle_lim : c ≤ limsup (fun k ↦ f (v k)) atTop := by
      rw [Filter.limsup_eq]
      refine le_sInf fun b hb ↦ ?_
      obtain ⟨k, hkb⟩ := hb.exists
      exact (hv_C k).trans hkb
    exact (not_le_of_gt hc) (hle_lim.trans (hseq v hv_X hv_lim))

/-- Global lower semicontinuity on $X$ is equivalent to closedness of all sublevels
$[f \le \alpha]_X$ in the subspace topology of $X$. -/
theorem lowerSemicontinuousOn_iff_isClosed_sublevelOn {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {X : Set E} :
    LowerSemicontinuousOn f X ↔ ∀ α : ℝ, IsClosed {x : X | x.1 ∈ sublevelSetOn f X α} := by
  rw [← lowerSemicontinuous_restrict_iff, lowerSemicontinuous_iff_isClosed_preimage]
  refine forall_congr' fun α ↦ ?_
  have heq : {x : X | x.1 ∈ sublevelSetOn f X α} = X.domRestrict f ⁻¹' Set.Iic α := by
    ext x
    simp [sublevelSetOn]
  rw [heq]

/-- Global upper semicontinuity on $X$ is equivalent to closedness of all superlevels
$[\alpha \le f]_X$ in the subspace topology of $X$. -/
theorem upperSemicontinuousOn_iff_isClosed_superlevelOn {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {X : Set E} :
    UpperSemicontinuousOn f X ↔ ∀ α : ℝ, IsClosed {x : X | x.1 ∈ superlevelSetOn f X α} := by
  have hneg : UpperSemicontinuousOn f X ↔ LowerSemicontinuousOn (-f) X := by
    constructor
    · intro hf x hx; exact hf.neg x hx
    · intro hf x hx; simpa using hf.neg x hx
  rw [hneg, lowerSemicontinuousOn_iff_isClosed_sublevelOn]
  refine ⟨fun h α ↦ ?_, fun h α ↦ ?_⟩
  · have heq : {x : X | x.1 ∈ superlevelSetOn f X α} =
        {x : X | x.1 ∈ sublevelSetOn (-f) X (-α)} := by
      ext x
      simp only [mem_sublevelSetOn_iff, Subtype.coe_prop, Pi.neg_apply, true_and,
        mem_ofPred_eq, mem_superlevelSetOn_iff]
      constructor <;> intro h' <;> linarith
    rw [heq]; exact h (-α)
  · have heq : {x : X | x.1 ∈ sublevelSetOn (-f) X α} =
        {x : X | x.1 ∈ superlevelSetOn f X (-α)} := by
      ext x
      simp only [mem_sublevelSetOn_iff, Subtype.coe_prop, Pi.neg_apply, true_and,
        mem_ofPred_eq, mem_superlevelSetOn_iff]
      constructor <;> intro h' <;> linarith
    rw [heq]; exact h (-α)

/-- Global lower semicontinuity is equivalent to closedness of all sublevels `[f ≤ α]`. -/
theorem lowerSemicontinuous_iff_isClosed_sublevelSet {E : Type*} [TopologicalSpace E] {f : E → ℝ} :
    LowerSemicontinuous f ↔ ∀ α : ℝ, IsClosed (sublevelSet f α) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  refine forall_congr' fun α ↦ ?_
  have heq : sublevelSet f α = f ⁻¹' Set.Iic α := by ext x; simp
  rw [heq]

/-- Global upper semicontinuity is equivalent to closedness of all superlevels `[α ≤ f]`. -/
theorem upperSemicontinuous_iff_isClosed_superlevelSet {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} :
    UpperSemicontinuous f ↔ ∀ α : ℝ, IsClosed (superlevelSet f α) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  refine forall_congr' fun α ↦ ?_
  have heq : superlevelSet f α = f ⁻¹' Set.Ici α := by ext x; simp
  rw [heq]

/-- Continuity at $x$ within $X$ coincides with joint lower and upper semicontinuity at $x$
within $X$. -/
theorem continuousWithinAt_iff_lower_upper_real {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    {X : Set E} {x : E} :
    ContinuousWithinAt f X x ↔
      LowerSemicontinuousWithinAt f X x ∧ UpperSemicontinuousWithinAt f X x :=
  continuousWithinAt_iff_lower_upperSemicontinuousWithinAt

/-- Compact Weierstrass optimization: on a nonempty compact subset $C \subseteq \mathbb{R}^d$, a
lower semicontinuous function attains its infimum and an upper semicontinuous function attains its
supremum. -/
theorem exists_isMinOn_and_isMaxOn_of_isCompact {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (hf_lsc : LowerSemicontinuous f) (hg_usc : UpperSemicontinuous g) :
    (∃ xMin ∈ C, IsMinOn f C xMin) ∧ (∃ xMax ∈ C, IsMaxOn g C xMax) :=
  ⟨(hf_lsc.lowerSemicontinuousOn C).exists_isMinOn hC_ne hC_comp,
    (hg_usc.upperSemicontinuousOn C).exists_isMaxOn hC_ne hC_comp⟩

end SemicontinuityPreliminaries

section LevelBoundedPreliminaries

/-- Equivalence of level-boundedness criteria on $X \subseteq \mathbb{R}^d$:
`IsLevelBoundedOn`, divergence along `cobounded ⊓ 𝓟 X`, the $(\forall M, \exists r > 0)$ quantifier
form, and norm-boundedness of every sublevel set $[f \le \alpha]_X$. -/
theorem levelBoundedOn_tfae_rd {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    List.TFAE
      [IsLevelBoundedOn f X,
        Tendsto f (cobounded (EuclideanSpace ℝ (Fin d)) ⊓ 𝓟 X) atTop,
        ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ X, r < ‖x‖ → M < f x,
        ∀ α : ℝ, IsBounded (sublevelSetOn f X α)] := by
  tfae_have 1 ↔ 2 := isLevelBoundedOn_iff_tendsto_cobounded
  tfae_have 1 ↔ 3 := isLevelBoundedOn_iff_forall_exists_pos
  tfae_have 1 ↔ 4 := by
    rw [isLevelBoundedOn_iff]
    refine forall_congr' fun α ↦ ?_
    rw [sublevelSetOn_def]
  tfae_finish

/-- Any lower semicontinuous, level-bounded function on $\mathbb{R}^d$ is bounded below and
attains a global minimum. -/
theorem lsc_levelBounded_bddBelow_and_isMin_rd {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lb : IsLevelBounded f) (hf_lsc : LowerSemicontinuous f) :
    BddBelow (range f) ∧ ∃ x₀ : EuclideanSpace ℝ (Fin d), IsMinOn f Set.univ x₀ ∧
      f x₀ = sInf (range f) :=
  hf_lb.bddBelow_and_exists_isMin hf_lsc

/-- Minimizing a lower semicontinuous function $f$ over a nonempty sublevel set $[g \le \alpha]$ of
a level-bounded function $g$ on $\mathbb{R}^d$ yields a finite optimal value and an optimal
solution on $\overline{[g \le \alpha]}$. -/
theorem lsc_minOn_closure_sublevel_rd {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lb : IsLevelBounded g) (hf_lsc : LowerSemicontinuous f) {α : ℝ}
    (hne : (sublevelSet g α).Nonempty) :
    IsCompact (closure (sublevelSet g α)) ∧ BddBelow (f '' sublevelSet g α) ∧
      ∃ x₀ ∈ closure (sublevelSet g α), IsMinOn f (closure (sublevelSet g α)) x₀ := by
  rw [sublevelSet_def] at hne ⊢
  exact hg_lb.bddBelow_and_exists_isMinOn_closure_sublevel hf_lsc hne

/-- For $d \ge 1$, every level-bounded function $f : \mathbb{R}^d \to \mathbb{R}$ satisfies
$\sup_{x \in \mathbb{R}^d} f(x) = +\infty$. -/
theorem levelBounded_iSup_eq_top_rd {d : ℕ} [NeZero d] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lb : IsLevelBounded f) :
    (⨆ x : EuclideanSpace ℝ (Fin d), (f x : EReal)) = ⊤ :=
  hf_lb.iSup_eq_top_of_nontrivial

/-- For $d \ge 1$, every continuous level-bounded function $f : \mathbb{R}^d \to \mathbb{R}$
attains every value $s \ge \inf_{x \in \mathbb{R}^d} f(x)$. -/
theorem levelBounded_exists_eq_of_continuous_rd {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_lb : IsLevelBounded f)
    {s : ℝ} (hs : sInf (range f) ≤ s) :
    ∃ x : EuclideanSpace ℝ (Fin d), f x = s :=
  hf_lb.exists_eq_of_continuous hf_cont hs

end LevelBoundedPreliminaries

section SetValuedMapsAndBerge

/-- Effective domain $\{x \in X \mid M(x) \neq \emptyset\}$ of a set-valued map
$M : X \to \mathcal{P}(Y)$. -/
def setValuedDomain {X Y : Type*} (M : X → Set Y) : Set X :=
  {x : X | (M x).Nonempty}

/-- Graph $\{(x, y) \in X \times Y \mid y \in M(x)\}$ of a set-valued map
$M : X \to \mathcal{P}(Y)$. -/
def setValuedGraph {X Y : Type*} (M : X → Set Y) : Set (X × Y) :=
  SetValuedMap.graph M

lemma setValuedDomain_def {X Y : Type*} (M : X → Set Y) :
    setValuedDomain M = {x : X | (M x).Nonempty} :=
  rfl

lemma setValuedGraph_def {X Y : Type*} (M : X → Set Y) :
    setValuedGraph M = SetValuedMap.graph M :=
  rfl

@[simp, grind =]
lemma mem_setValuedDomain_iff {X Y : Type*} {M : X → Set Y} {x : X} :
    x ∈ setValuedDomain M ↔ (M x).Nonempty :=
  Iff.rfl

@[simp, grind =]
lemma mem_setValuedGraph_iff {X Y : Type*} {M : X → Set Y} {p : X × Y} :
    p ∈ setValuedGraph M ↔ p.2 ∈ M p.1 :=
  SetValuedMap.mem_graph_iff

/-- **Proposition 1 (Lower Hemicontinuity)**: for subsets $X$ and $Y$ of topological spaces and a
set-valued map $M : X \to \mathcal{P}(Y)$, lower hemicontinuity on $X$, openness of lower inverses
$\{x \in X \mid M(x) \cap U \neq \emptyset\}$ for open $U \subseteq Y$, and closedness of upper
inverses $\{x \in X \mid M(x) \subseteq F\}$ for closed $F \subseteq Y$ are mutually equivalent. -/
theorem prop1_lowerHemicontinuous_tfae {T A : Type*} [TopologicalSpace T] [TopologicalSpace A]
    {X : Set T} {Y : Set A} (M : X → Set Y) :
    List.TFAE
      [LowerHemicontinuous M,
        ∀ U : Set Y, IsOpen U → IsOpen {x : X | (M x ∩ U).Nonempty},
        ∀ F : Set Y, IsClosed F → IsClosed {x : X | M x ⊆ F}] := by
  tfae_have 1 ↔ 2 := lowerHemicontinuous_iff_isOpen_inter_nonempty
  tfae_have 1 ↔ 3 := by
    rw [lowerHemicontinuous_iff_isClosed_preimage_Iic]
    refine forall_congr' fun F ↦ imp_congr_right fun _ ↦ ?_
    rfl
  tfae_finish

/-- **Proposition 2 (Upper Hemicontinuity)**: for subsets $X$ and $Y$ of topological spaces and a
set-valued map $M : X \to \mathcal{P}(Y)$, upper hemicontinuity on $X$, openness of upper inverses
$\{x \in X \mid M(x) \subseteq U\}$ for open $U \subseteq Y$, and closedness of lower inverses
$\{x \in X \mid M(x) \cap F \neq \emptyset\}$ for closed $F \subseteq Y$ are mutually equivalent. -/
theorem prop2_upperHemicontinuous_tfae {T A : Type*} [TopologicalSpace T] [TopologicalSpace A]
    {X : Set T} {Y : Set A} (M : X → Set Y) :
    List.TFAE
      [UpperHemicontinuous M,
        ∀ U : Set Y, IsOpen U → IsOpen {x : X | M x ⊆ U},
        ∀ F : Set Y, IsClosed F → IsClosed {x : X | (M x ∩ F).Nonempty}] := by
  tfae_have 1 ↔ 2 := by
    rw [upperHemicontinuous_iff_isOpen_preimage_Iic]
    refine forall_congr' fun U ↦ imp_congr_right fun _ ↦ ?_
    rfl
  tfae_have 1 ↔ 3 := by
    rw [upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl]
    refine forall_congr' fun F ↦ imp_congr_right fun _ ↦ ?_
    have heq : (M ⁻¹' Iic Fᶜ)ᶜ = {x : X | (M x ∩ F).Nonempty} := by
      ext x
      simp [Iic, Set.not_subset, Set.Nonempty]
    rw [heq]
  tfae_finish

/-- For an increasing sequence $C_0 \subseteq C_1 \subseteq \dots$ of subsets of
$X \subseteq \mathbb{R}^m$, the Painlevé–Kuratowski sequential lower and upper limits coincide
with $\overline{\bigcup_{n \in \mathbb{N}} C_n}$. -/
theorem pk_limit_of_monotone_subset {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {C : ℕ → Set X} (hC : Monotone C) :
    seqSetLiminf C = closure (⋃ n : ℕ, C n) ∧ seqSetLimsup C = closure (⋃ n : ℕ, C n) :=
  ⟨PaperLib.TopologicalSpace.seqSetLiminf_of_monotone hC,
    PaperLib.TopologicalSpace.seqSetLimsup_of_monotone hC⟩

/-- Sequential characterization of the Painlevé–Kuratowski lower limit of $(C_n)_{n \in \mathbb{N}}$
in $X \subseteq \mathbb{R}^m$, assuming eventual membership (and everywhere membership when every
$C_n$ is nonempty). -/
theorem pk_liminf_seq_equiv {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))} (C : ℕ → Set X)
    (x : X) :
    (x ∈ seqSetLiminf C ↔
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, u n ∈ C n) ∧
      ((∀ n : ℕ, (C n).Nonempty) →
        (x ∈ seqSetLiminf C ↔
          ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ n : ℕ, u n ∈ C n)) := by
  refine ⟨mem_seqSetLiminf_iff_exists_tendsto, fun hne ↦ ?_⟩
  rw [mem_seqSetLiminf_iff_exists_tendsto]
  refine ⟨fun ⟨u, hu, hev⟩ ↦ ?_, fun ⟨u, hu, hall⟩ ↦ ⟨u, hu, Eventually.of_forall hall⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  classical
  let v : ℕ → X := fun n ↦ if hn : N ≤ n then u n else (hne n).some
  refine ⟨v, hu.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by simp [v, hn]⟩), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · simpa [v, hn] using hN n hn
  · simpa [v, hn] using (hne n).some_mem

/-- Subsequential characterization of the Painlevé–Kuratowski upper limit
of $(C_n)_{n \in \mathbb{N}}$ in $X \subseteq \mathbb{R}^m$. -/
theorem pk_limsup_seq_equiv {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))} (C : ℕ → Set X)
    (x : X) :
    x ∈ seqSetLimsup C ↔
      ∃ (φ : ℕ → ℕ) (u : ℕ → X),
        StrictMono φ ∧ Tendsto u atTop (𝓝 x) ∧ ∀ k : ℕ, u k ∈ C (φ k) :=
  mem_seqSetLimsup_iff_exists_subseq

/-- **Theorem 1 (Berge Maximum Theorem, Part 1)**: if $M : T \to \mathcal{P}(X)$ is lower
hemicontinuous at $\overline{t}$ and $f : T \times X \to \overline{\mathbb{R}}$ is lower
semicontinuous at every point of $\{\overline{t}\} \times M(\overline{t})$, then
$\Phi(t) = \sup_{x \in M(t)} f(t, x)$ is lower semicontinuous at $\overline{t}$. -/
theorem theorem1_berge_part1 {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {f : T × X → EReal} {M : T → Set X} {t₀ : T} (hM : LowerHemicontinuousAt M t₀)
    (hf : ∀ x ∈ M t₀, LowerSemicontinuousAt f (t₀, x)) :
    LowerSemicontinuousAt (MeasureTheory.erealCorrespondenceSup M (Function.curry f)) t₀ :=
  PaperLib.MeasureTheory.lowerSemicontinuousAt_erealCorrespondenceSup hM hf

/-- **Theorem 1 (Berge Maximum Theorem, Part 2)**: if $M : T \to \mathcal{P}(X)$ is upper
hemicontinuous at $\overline{t}$, $M(\overline{t})$ is compact, and
$f : T \times X \to \overline{\mathbb{R}}$ is upper semicontinuous at every point of
$\{\overline{t}\} \times M(\overline{t})$, then $\Phi(t) = \sup_{x \in M(t)} f(t, x)$ is upper
semicontinuous at $\overline{t}$. -/
theorem theorem1_berge_part2 {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {f : T × X → EReal} {M : T → Set X} {t₀ : T} (hM : UpperHemicontinuousAt M t₀)
    (hf : ∀ x ∈ M t₀, UpperSemicontinuousAt f (t₀, x)) (hcomp : IsCompact (M t₀)) :
    UpperSemicontinuousAt (MeasureTheory.erealCorrespondenceSup M (Function.curry f)) t₀ :=
  PaperLib.MeasureTheory.upperSemicontinuousAt_erealCorrespondenceSup hM hcomp hf

end SetValuedMapsAndBerge

end Papers.arxiv_2408_14440
