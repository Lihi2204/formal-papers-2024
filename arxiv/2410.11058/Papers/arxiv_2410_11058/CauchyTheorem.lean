module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Improving Cauchy's
   Theorem in Constructive Analysis", arXiv:2410.11058, https://arxiv.org/abs/2410.11058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2410_11058.Approximation
public import Papers.arxiv_2410_11058.CloseContourIntegral
public import Papers.arxiv_2410_11058.Connectivity
public import Papers.arxiv_2410_11058.Defs
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Cauchy's Integral Theorem for Homotopic Paths and Simply Connected Domains

Formalizes the main theorems of Douglas S. Bridges, *Improving Cauchy's Integral Theorem in
Constructive Analysis* (`arXiv:2410.11058`, 2024-10-14):

- **Theorem `\ref{oct14t1}`** (`cauchyIntegral_eq_of_homotopic_differentiableOn`,
  `cauchyIntegral_eq_of_homotopic`, `cauchyIntegral_eq_of_homotopicClosedPaths`): two
  piecewise-`C¹` closed paths homotopic in an open set `U ⊆ ℂ` have equal contour integrals
  for every function analytic (or complex differentiable) on `U`.
- **Corollary `\ref{oct10c1}`** (`cauchyIntegral_eq_zero_of_isNullHomotopicInOpen`,
  `cauchyIntegral_eq_zero_of_isNullHomotopic`): the contour integral of an analytic function
  along a null-homotopic piecewise-`C¹` closed path in `U` vanishes.
- **Corollary `\ref{oct14c1}`** (`cauchyIntegral_eq_zero_of_bridgesSimplyConnected`,
  `cauchyIntegral_eq_zero_of_isSimplyConnected`): the contour integral of an analytic function
  along any piecewise-`C¹` closed path in a simply connected open set `U ⊆ ℂ` vanishes.
- **Non-vacuity and sharpness** (`homotopic_cauchy_nonvacuity`,
  `simplyConnected_cauchy_nonvacuity`, `simplyConnected_cauchy_sharpness`): concrete witnesses
  under standard Lean axioms showing joint hypothesis satisfiability, non-vanishing homotopy
  integrals `2 * π * I`, and failure of Corollary `\ref{oct14c1}` on a punctured disk.

## Source correspondence

- `main.tex:87-92, 265-309` (Theorem `\ref{oct14t1}`):
  `cauchyIntegral_eq_of_homotopic_differentiableOn`, `cauchyIntegral_eq_of_homotopic`,
  `cauchyIntegral_eq_of_homotopicClosedPaths`. Note that `main.tex:277` prints
  `1 < i < n - 1` where `1 ≤ i ≤ n - 1` is intended (and used at `main.tex:289, 295`).
- `main.tex:311-315` (Corollary `\ref{oct10c1}`):
  `cauchyIntegral_eq_zero_of_isNullHomotopicInOpen`, `cauchyIntegral_eq_zero_of_isNullHomotopic`.
- `main.tex:317-321` (Corollary `\ref{oct14c1}`):
  `cauchyIntegral_eq_zero_of_bridgesSimplyConnected`,
  `cauchyIntegral_eq_zero_of_isSimplyConnected`.

## Formalization Notes

None (the range print `1 < i < n - 1` at `main.tex:277` for `1 ≤ i ≤ n - 1` is clarified
by `main.tex:289, 295`).
-/

public section

namespace Papers.arxiv_2410_11058

open Metric Set Topology

section MainTheorem

/-- **Homotopy invariance of contour integrals (`DifferentiableOn` form).** Let `γ₀` and `γ₁` be
piecewise-`C¹` closed paths with common parameter interval `[a, b]` that are homotopic in the open
set `U ⊆ ℂ`. Then `∫_{γ₀} f = ∫_{γ₁} f` for every function `f : ℂ → ℂ` complex differentiable on
`U`. -/
theorem cauchyIntegral_eq_of_homotopic_differentiableOn
    {U : Set ℂ} {γ₀ γ₁ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U)
    (hγ₀_pc1 : TauCeti.IsPiecewiseC1On γ₀ a b)
    (hγ₁_pc1 : TauCeti.IsPiecewiseC1On γ₁ a b)
    (hhom : HomotopicClosedPathsInOpen U a b γ₀ γ₁)
    (hf : DifferentiableOn ℂ f U) :
    (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) = ∫ t in a..b, deriv γ₁ t • f (γ₁ t) := by
  classical
  obtain ⟨K₀, -, hIn₀⟩ := homotopicClosedPathsInOpen_def.mp hhom
  obtain ⟨-, hγ₀K₀, -⟩ := homotopicClosedPathsIn_def.mp hIn₀
  have hab : a < b := hγ₀K₀.lt
  let γ₀' : ℝ → ℂ := fun u ↦ γ₀ (a + (b - a) * u)
  let γ₁' : ℝ → ℂ := fun u ↦ γ₁ (a + (b - a) * u)
  have hγ₀'_pc1 : TauCeti.IsPiecewiseC1On γ₀' 0 1 := isPiecewiseC1On_comp_affine hγ₀_pc1 hab
  have hγ₁'_pc1 : TauCeti.IsPiecewiseC1On γ₁' 0 1 := isPiecewiseC1On_comp_affine hγ₁_pc1 hab
  rw [← contourIntegral_comp_affine γ₀ f a b, ← contourIntegral_comp_affine γ₁ f a b]
  have hhom' : HomotopicClosedPathsInOpen U 0 1 γ₀' γ₁' := hhom.comp_affine
  obtain ⟨K, hKU, hIn⟩ := homotopicClosedPathsInOpen_def.mp hhom'
  obtain ⟨hKc, -, -, hcl₀', hcl₁', hom, hhc, hhK, hhcl, hh₀, hh₁⟩ :=
    homotopicClosedPathsIn_def.mp hIn
  obtain ⟨ε, hε, -, hK'εU⟩ := exists_cthickening_double_wellContained hKU
  let K' : Set ℂ := Metric.cthickening (ε / 6) K
  have hK'c : IsCompact K' :=
    isCompact_cthickening_of_totallyBounded hKc.totallyBounded (ε / 6)
  have hKne : K.Nonempty :=
    ⟨hom (0, 0), hhK 0 (left_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)⟩
  have huc : UniformContinuousOn hom (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hhc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hδ₀_bound⟩ := huc (ε / 6) (by positivity)
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_bound : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      dist p q < δ → dist (hom p) (hom q) < ε / 6 :=
    fun p hp q hq hpq ↦ hδ₀_bound p hp q hq (lt_of_lt_of_le hpq (min_le_left _ _))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let n : ℕ := m + 2
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_inv_lt : (1 : ℝ) / (n : ℝ) < δ := by
    have hle : (1 : ℝ) / (n : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (by omega : m + 1 ≤ n)
    exact lt_of_le_of_lt hle hm
  -- Note: `main.tex:277` prints `1 < i < n - 1` where `1 ≤ i ≤ n - 1` is intended
  -- (matching `main.tex:289, 295`). We construct polygonal piecewise-`C¹` slices `φ i`
  -- for all `1 ≤ i ≤ n - 1` via Lemma `\ref{sep02l1}`.
  have hslice : ∀ i : ℕ, 1 ≤ i ∧ i ≤ n - 1 →
      ∃ g : ℝ → ℂ, TauCeti.IsPiecewiseC1On g 0 1 ∧ g 0 = g 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖hom ((i : ℝ) / (n : ℝ), x) - g x‖ ≤ ε / 6 := by
    rintro i ⟨hi1, hin⟩
    have hi_mem : (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
    have hσ_cont : ContinuousOn (fun x : ℝ ↦ hom ((i : ℝ) / (n : ℝ), x)) (Set.Icc 0 1) := by
      refine hhc.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) ?_
      intro x hx
      exact ⟨hi_mem, hx⟩
    obtain ⟨g, hg_pc1, -, -, hg_cl, hsup⟩ :=
      exists_piecewiseC1_approx_of_continuousOn hσ_cont (hhcl _ hi_mem) (ε := ε / 6)
        (by positivity)
    refine ⟨g, hg_pc1, hg_cl, fun x hx ↦ ?_⟩
    have hdiff_cont : ContinuousOn (fun x : ℝ ↦ hom ((i : ℝ) / (n : ℝ), x) - g x)
        (Set.Icc 0 1) :=
      hσ_cont.sub (hg_pc1.continuousOn.mono (by rw [Set.uIcc_of_le zero_le_one]))
    exact (norm_le_supNormOn hdiff_cont hx).trans hsup
  let ψ : ℕ → ℝ → ℂ := fun i ↦
    if i = 0 then γ₀'
    else if h : 1 ≤ i ∧ i ≤ n - 1 then (hslice i h).choose
    else γ₁'
  have hψ_zero : ψ 0 = γ₀' := by simp [ψ]
  have hψ_n : ψ n = γ₁' := by
    have hn0 : n ≠ 0 := by omega
    have hnot : ¬ (1 ≤ n ∧ n ≤ n - 1) := by omega
    simp [ψ, hn0, hnot]
  have hψ_pc1 : ∀ i ≤ n, TauCeti.IsPiecewiseC1On (ψ i) 0 1 := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simpa [ψ] using hγ₀'_pc1
    · by_cases hin : i ≤ n - 1
      · have hcond : 1 ≤ i ∧ i ≤ n - 1 := ⟨Nat.pos_of_ne_zero hi0, hin⟩
        have hψi : ψ i = (hslice i hcond).choose := by
          simp [ψ, hi0, hcond]
        rw [hψi]
        exact (hslice i hcond).choose_spec.1
      · have hnot : ¬ (1 ≤ i ∧ i ≤ n - 1) := fun h ↦ hin h.2
        have hψi : ψ i = γ₁' := by simp [ψ, hi0, hnot]
        rw [hψi]
        exact hγ₁'_pc1
  have hψ_cl : ∀ i ≤ n, ψ i 0 = ψ i 1 := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simpa [ψ] using hcl₀'
    · by_cases hin : i ≤ n - 1
      · have hcond : 1 ≤ i ∧ i ≤ n - 1 := ⟨Nat.pos_of_ne_zero hi0, hin⟩
        have hψi : ψ i = (hslice i hcond).choose := by
          simp [ψ, hi0, hcond]
        rw [hψi]
        exact (hslice i hcond).choose_spec.2.1
      · have hnot : ¬ (1 ≤ i ∧ i ≤ n - 1) := fun h ↦ hin h.2
        have hψi : ψ i = γ₁' := by simp [ψ, hi0, hnot]
        rw [hψi]
        exact hcl₁'
  have hψ_close_hom : ∀ i ≤ n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖ψ i x - hom ((i : ℝ) / (n : ℝ), x)‖ ≤ ε / 6 := by
    intro i hi x hx
    by_cases hi0 : i = 0
    · subst hi0
      rw [hψ_zero, Nat.cast_zero, zero_div, hh₀ x hx, sub_self, norm_zero]
      positivity
    · by_cases hin : i ≤ n - 1
      · have hcond : 1 ≤ i ∧ i ≤ n - 1 := ⟨Nat.pos_of_ne_zero hi0, hin⟩
        have hψi : ψ i = (hslice i hcond).choose := by
          simp [ψ, hi0, hcond]
        rw [hψi, norm_sub_rev]
        exact (hslice i hcond).choose_spec.2.2 x hx
      · have hin_eq : i = n := by omega
        subst hin_eq
        rw [hψ_n, div_self hn_pos.ne', hh₁ x hx, sub_self, norm_zero]
        positivity
  have hψ_path : ∀ i ≤ n, PathIn (ψ i) 0 1 K' := by
    intro i hi
    refine (pathIn_compact_iff hK'c).mpr ⟨zero_lt_one, ?_, fun x hx ↦ ?_⟩
    · exact (hψ_pc1 i hi).continuousOn.mono (by rw [Set.uIcc_of_le zero_le_one])
    · have hi_mem : (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi)⟩
      rw [TauCeti.mem_cthickening_iff_infDist_le hKne (by positivity)]
      calc
        Metric.infDist (ψ i x) K ≤ dist (ψ i x) (hom ((i : ℝ) / (n : ℝ), x)) :=
          Metric.infDist_le_dist_of_mem (hhK _ hi_mem x hx)
        _ = ‖ψ i x - hom ((i : ℝ) / (n : ℝ), x)‖ := Complex.dist_eq _ _
        _ ≤ ε / 6 := hψ_close_hom i hi x hx
  have hstep : ∀ i : ℕ, i + 1 ≤ n →
      (∫ u in (0 : ℝ)..1, deriv (ψ i) u • f (ψ i u)) =
        ∫ u in (0 : ℝ)..1, deriv (ψ (i + 1)) u • f (ψ (i + 1) u) := by
    intro i hi1
    have hi : i ≤ n := Nat.le_of_succ_le hi1
    have hclose : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖ψ i x - ψ (i + 1) x‖ ≤ ε / 2 := by
      intro x hx
      have hi_mem : (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi)⟩
      have hi1_mem : (((i + 1 : ℕ) : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg (i + 1)) hn_pos.le,
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi1)⟩
      have hdist : dist ((i : ℝ) / (n : ℝ), x) (((i + 1 : ℕ) : ℝ) / (n : ℝ), x) < δ := by
        rw [Prod.dist_eq, dist_self]
        have h1 : dist ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
          rw [Real.dist_eq]
          push_cast
          rw [← sub_div]
          have hnum : (i : ℝ) - ((i : ℝ) + 1) = -1 := by ring
          rw [hnum, neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hn_pos)]
        rw [h1, max_eq_left (one_div_pos.mpr hn_pos).le]
        exact hn_inv_lt
      have hhom_step :
          ‖hom ((i : ℝ) / (n : ℝ), x) - hom (((i + 1 : ℕ) : ℝ) / (n : ℝ), x)‖ < ε / 6 := by
        simpa only [Complex.dist_eq] using
          hδ_bound _ ⟨hi_mem, hx⟩ _ ⟨hi1_mem, hx⟩ hdist
      have h1 := hψ_close_hom i hi x hx
      have h3 : ‖hom (((i + 1 : ℕ) : ℝ) / (n : ℝ), x) - ψ (i + 1) x‖ ≤ ε / 6 := by
        rw [norm_sub_rev]
        exact hψ_close_hom (i + 1) hi1 x hx
      have htri : ‖ψ i x - ψ (i + 1) x‖ ≤
          ‖ψ i x - hom ((i : ℝ) / (n : ℝ), x)‖ +
            ‖hom ((i : ℝ) / (n : ℝ), x) - hom (((i + 1 : ℕ) : ℝ) / (n : ℝ), x)‖ +
            ‖hom (((i + 1 : ℕ) : ℝ) / (n : ℝ), x) - ψ (i + 1) x‖ := by
        have htri1 := norm_add_le
          (ψ i x - hom ((i : ℝ) / (n : ℝ), x))
          (hom ((i : ℝ) / (n : ℝ), x) - ψ (i + 1) x)
        have htri2 := norm_add_le
          (hom ((i : ℝ) / (n : ℝ), x) - hom (((i + 1 : ℕ) : ℝ) / (n : ℝ), x))
          (hom (((i + 1 : ℕ) : ℝ) / (n : ℝ), x) - ψ (i + 1) x)
        have heq1 : (ψ i x - hom ((i : ℝ) / (n : ℝ), x)) +
            (hom ((i : ℝ) / (n : ℝ), x) - ψ (i + 1) x) = ψ i x - ψ (i + 1) x := by ring
        have heq2 : (hom ((i : ℝ) / (n : ℝ), x) - hom (((i + 1 : ℕ) : ℝ) / (n : ℝ), x)) +
            (hom (((i + 1 : ℕ) : ℝ) / (n : ℝ), x) - ψ (i + 1) x) =
            hom ((i : ℝ) / (n : ℝ), x) - ψ (i + 1) x := by ring
        rw [heq1] at htri1
        rw [heq2] at htri2
        linarith
      linarith
    exact contourIntegral_eq_of_close_in_compact_differentiableOn hU hε hK'c hK'εU
      (hψ_path i hi) (hψ_path (i + 1) hi1) (hψ_pc1 i hi) (hψ_pc1 (i + 1) hi1)
      (hψ_cl i hi) (hψ_cl (i + 1) hi1) hclose hf
  have hchain : ∀ k : ℕ, k ≤ n →
      (∫ u in (0 : ℝ)..1, deriv (ψ 0) u • f (ψ 0 u)) =
        ∫ u in (0 : ℝ)..1, deriv (ψ k) u • f (ψ k u) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans (hstep k hk)
  have hres := hchain n le_rfl
  simpa only [hψ_zero, hψ_n] using hres

/-- **Homotopy invariance of contour integrals (`AnalyticOnNhd` form).** Let `γ₀` and `γ₁` be
piecewise-`C¹` closed paths with common parameter interval `[a, b]` that are homotopic in the open
set `U ⊆ ℂ`. Then `∫_{γ₀} f = ∫_{γ₁} f` for every function `f : ℂ → ℂ` analytic on `U`. -/
theorem cauchyIntegral_eq_of_homotopic
    {U : Set ℂ} {γ₀ γ₁ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U)
    (hγ₀_pc1 : TauCeti.IsPiecewiseC1On γ₀ a b)
    (hγ₁_pc1 : TauCeti.IsPiecewiseC1On γ₁ a b)
    (hhom : HomotopicClosedPathsInOpen U a b γ₀ γ₁)
    (hf : AnalyticOnNhd ℂ f U) :
    (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) = ∫ t in a..b, deriv γ₁ t • f (γ₁ t) :=
  cauchyIntegral_eq_of_homotopic_differentiableOn hU hγ₀_pc1 hγ₁_pc1 hhom hf.differentiableOn

/-- **Homotopy invariance of contour integrals (`HomotopicClosedPaths` form).** Contour integrals
of an analytic function on an open set `U ⊆ ℂ` coincide along any two piecewise-`C¹` closed paths
satisfying `HomotopicClosedPaths U a b γ₀ γ₁`. -/
theorem cauchyIntegral_eq_of_homotopicClosedPaths
    {U : Set ℂ} {γ₀ γ₁ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U)
    (hγ₀_pc1 : TauCeti.IsPiecewiseC1On γ₀ a b)
    (hγ₁_pc1 : TauCeti.IsPiecewiseC1On γ₁ a b)
    (hhom : HomotopicClosedPaths U a b γ₀ γ₁)
    (hf : AnalyticOnNhd ℂ f U) :
    (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) = ∫ t in a..b, deriv γ₁ t • f (γ₁ t) :=
  cauchyIntegral_eq_of_homotopic hU hγ₀_pc1 hγ₁_pc1
    ((homotopicClosedPaths_open_iff hU).mp hhom) hf

end MainTheorem

section Corollaries

/-- **Cauchy's integral theorem for null-homotopic paths (`IsNullHomotopicInOpen` form).** If `γ`
is a piecewise-`C¹`, null-homotopic closed path in the open set `U ⊆ ℂ`, then `∫_{γ} f = 0` for
each function `f` analytic on `U`. -/
theorem cauchyIntegral_eq_zero_of_isNullHomotopicInOpen
    {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U)
    (hγ_pc1 : TauCeti.IsPiecewiseC1On γ a b)
    (hnull : IsNullHomotopicInOpen U a b γ)
    (hf : AnalyticOnNhd ℂ f U) :
    (∫ t in a..b, deriv γ t • f (γ t)) = 0 := by
  obtain ⟨c, hc⟩ := isNullHomotopicInOpen_def.mp hnull
  have hc_pc1 : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ c) a b :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  calc
    (∫ t in a..b, deriv γ t • f (γ t))
        = ∫ t in a..b, deriv (fun _ : ℝ ↦ c) t • f c :=
      cauchyIntegral_eq_of_homotopic hU hγ_pc1 hc_pc1 hc hf
    _ = 0 := by simp

/-- **Cauchy's integral theorem for null-homotopic paths (`IsNullHomotopic` form).** If `γ` is a
piecewise-`C¹` closed path satisfying `IsNullHomotopic U a b γ` in an open set `U ⊆ ℂ`, then
`∫_{γ} f = 0` for each function `f` analytic on `U`. -/
theorem cauchyIntegral_eq_zero_of_isNullHomotopic
    {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U)
    (hγ_pc1 : TauCeti.IsPiecewiseC1On γ a b)
    (hnull : IsNullHomotopic U a b γ)
    (hf : AnalyticOnNhd ℂ f U) :
    (∫ t in a..b, deriv γ t • f (γ t)) = 0 :=
  cauchyIntegral_eq_zero_of_isNullHomotopicInOpen hU hγ_pc1
    ((isNullHomotopic_open_iff hU).mp hnull) hf

/-- **Cauchy's integral theorem on simply connected open sets (`BridgesSimplyConnected` form).**
If `γ` is a piecewise-`C¹` closed path in a simply connected open set `U ⊆ ℂ` (in the sense of
`BridgesSimplyConnected U`), then `∫_{γ} f = 0` for each function `f` analytic on `U`. -/
theorem cauchyIntegral_eq_zero_of_bridgesSimplyConnected
    {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U)
    (hUs : BridgesSimplyConnected U)
    (hγ : PathIn γ a b U)
    (hγ_pc1 : TauCeti.IsPiecewiseC1On γ a b)
    (hclosed : γ a = γ b)
    (hf : AnalyticOnNhd ℂ f U) :
    (∫ t in a..b, deriv γ t • f (γ t)) = 0 :=
  cauchyIntegral_eq_zero_of_isNullHomotopicInOpen hU hγ_pc1
    ((isNullHomotopic_open_iff hU).mp ((bridgesSimplyConnected_def.mp hUs).2 γ a b hγ hclosed)) hf

/-- **Cauchy's integral theorem on simply connected open sets (`IsSimplyConnected` form).** If `γ`
is a piecewise-`C¹` closed path in a simply connected open set `U ⊆ ℂ` (in Mathlib's sense
`IsSimplyConnected U`), then `∫_{γ} f = 0` for each function `f` analytic on `U`. -/
theorem cauchyIntegral_eq_zero_of_isSimplyConnected
    {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U)
    (hUs : IsSimplyConnected U)
    (hγ : PathIn γ a b U)
    (hγ_pc1 : TauCeti.IsPiecewiseC1On γ a b)
    (hclosed : γ a = γ b)
    (hf : AnalyticOnNhd ℂ f U) :
    (∫ t in a..b, deriv γ t • f (γ t)) = 0 :=
  cauchyIntegral_eq_zero_of_bridgesSimplyConnected hU
    (isSimplyConnected_implies_bridgesSimplyConnected hU hUs) hγ hγ_pc1 hclosed hf

end Corollaries

section Examples

private theorem norm_exp_two_pi_I_mul (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem hasDerivAt_circle_scaled (r : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s))
      ((2 * Real.pi * Complex.I) * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * Complex.I) * (s : ℂ))
      (2 * Real.pi * Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (2 * Real.pi * Complex.I)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s))
      (Complex.exp (2 * Real.pi * Complex.I * t) * (2 * Real.pi * Complex.I)) t :=
    harg.cexp
  convert hexp.const_mul (r : ℂ) using 1
  ring

private theorem contDiff_circle_scaled (r : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) := by
  refine ContDiff.mul contDiff_const ?_
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private theorem integral_circle_scaled_inv {r : ℝ} (hr : r ≠ 0) :
    (∫ t in (0 : ℝ)..1,
      deriv (fun s : ℝ ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s)) t •
        ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t))⁻¹) =
      2 * Real.pi * Complex.I := by
  have hcongr : Set.EqOn
      (fun t : ℝ ↦
        deriv (fun s : ℝ ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s)) t •
          ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t))⁻¹)
      (fun _ : ℝ ↦ 2 * Real.pi * Complex.I) (Set.uIcc 0 1) := by
    intro t _
    dsimp only
    rw [(hasDerivAt_circle_scaled r t).deriv, smul_eq_mul]
    have hmul_ne : (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)
    rw [mul_assoc, mul_inv_cancel₀ hmul_ne, mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
    sub_zero, one_smul]

/-- **Non-vacuity witness for `cauchyIntegral_eq_of_homotopic`:** in the punctured disk
`U = ball 0 3 \ {0}`, the distinct concentric circles `γ₀(t) = exp (2πit)` and
`γ₁(t) = 2 * exp (2πit)` on `[0, 1]` are piecewise-`C¹`, closed, and homotopic in `U`, and for
the analytic function `f(z) = z⁻¹` on `U`, both contour integrals equal `2 * π * I ≠ 0`. -/
theorem homotopic_cauchy_nonvacuity :
    ∃ (U : Set ℂ) (γ₀ γ₁ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ),
      IsOpen U ∧
      TauCeti.IsPiecewiseC1On γ₀ a b ∧
      TauCeti.IsPiecewiseC1On γ₁ a b ∧
      HomotopicClosedPathsInOpen U a b γ₀ γ₁ ∧
      AnalyticOnNhd ℂ f U ∧
      γ₀ ≠ γ₁ ∧
      (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) = ∫ t in a..b, deriv γ₁ t • f (γ₁ t) ∧
      (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) = 2 * Real.pi * Complex.I ∧
      (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 3 \ {(0 : ℂ)}
  let γ₀ : ℝ → ℂ := fun t ↦ ((1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
  let γ₁ : ℝ → ℂ := fun t ↦ ((2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
  let f : ℂ → ℂ := fun z ↦ z⁻¹
  have hU : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hγ₀_pc1 : TauCeti.IsPiecewiseC1On γ₀ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circle_scaled 1).contDiffOn
  have hγ₁_pc1 : TauCeti.IsPiecewiseC1On γ₁ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circle_scaled 2).contDiffOn
  let hom : ℝ × ℝ → ℂ :=
    fun p ↦ ((1 + p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p.2)
  have hhom_cont : Continuous hom := by
    refine Continuous.mul ?_ (Complex.continuous_exp.comp ?_)
    · exact Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)
    · exact continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)
  have hhom_in : HomotopicClosedPathsInOpen U 0 1 γ₀ γ₁ := by
    refine (homotopicClosedPathsInOpen_iff_exists_homotopy hU zero_lt_one).mpr
      ⟨hγ₀_pc1.continuousOn.mono (by rw [Set.uIcc_of_le zero_le_one]),
        hγ₁_pc1.continuousOn.mono (by rw [Set.uIcc_of_le zero_le_one]),
        by simp [γ₀, Complex.exp_two_pi_mul_I],
        by simp [γ₁, Complex.exp_two_pi_mul_I],
        hom, hhom_cont.continuousOn, ?_, ?_, ?_, ?_⟩
    · intro t ht x _
      have hnorm : ‖hom (t, x)‖ = 1 + t := by
        dsimp only [hom]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]),
          norm_exp_two_pi_I_mul, mul_one]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, hnorm]
        linarith [ht.2]
      · intro hz0
        rw [Set.mem_singleton_iff] at hz0
        have hnorm0 : ‖hom (t, x)‖ = 0 := by rw [hz0, norm_zero]
        linarith [ht.1, hnorm, hnorm0]
    · intro t _
      simp [hom, Complex.exp_two_pi_mul_I]
    · intro x _
      simp [hom, γ₀]
    · intro x _
      norm_num [hom, γ₁]
  have hf : AnalyticOnNhd ℂ f U := fun z hz ↦ analyticAt_id.inv hz.2
  have hne : γ₀ ≠ γ₁ := by
    intro heq
    have h0 := congrArg (fun g : ℝ → ℂ ↦ g 0) heq
    simp [γ₀, γ₁] at h0
  have heq := cauchyIntegral_eq_of_homotopic hU hγ₀_pc1 hγ₁_pc1 hhom_in hf
  have hint₀ : (∫ t in (0 : ℝ)..1, deriv γ₀ t • f (γ₀ t)) = 2 * Real.pi * Complex.I :=
    integral_circle_scaled_inv one_ne_zero
  have hnz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact ⟨U, γ₀, γ₁, 0, 1, f, hU, hγ₀_pc1, hγ₁_pc1, hhom_in, hf, hne, heq, hint₀, hnz⟩

/-- **Non-vacuity witness for `cauchyIntegral_eq_zero_of_isSimplyConnected`:** on `U = ball 0 2`,
`IsSimplyConnected U` and `BridgesSimplyConnected U` both hold, the unit circle
`γ(t) = exp (2πit)` on `[0, 1]` is a non-constant piecewise-`C¹` closed path in `U`, and
`f(z) = z ^ 2` is non-constant and analytic on `U` with vanishing contour integral. -/
theorem simplyConnected_cauchy_nonvacuity :
    ∃ (U : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ),
      IsOpen U ∧ U.Nonempty ∧ IsSimplyConnected U ∧ BridgesSimplyConnected U ∧
      PathIn γ a b U ∧ TauCeti.IsPiecewiseC1On γ a b ∧ γ a = γ b ∧
      AnalyticOnNhd ℂ f U ∧
      (∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, γ t₁ ≠ γ t₂) ∧
      (∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) ∧
      (∫ t in a..b, deriv γ t • f (γ t)) = 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 2
  let γ : ℝ → ℂ := fun t ↦ ((1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
  let f : ℂ → ℂ := fun z ↦ z ^ 2
  have hU : IsOpen U := Metric.isOpen_ball
  have hUne : U.Nonempty := Metric.nonempty_ball.mpr zero_lt_two
  have hUs : IsSimplyConnected U := (convex_ball (0 : ℂ) 2).isSimplyConnected hUne
  have hBs : BridgesSimplyConnected U := isSimplyConnected_implies_bridgesSimplyConnected hU hUs
  have hγ_pc1 : TauCeti.IsPiecewiseC1On γ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circle_scaled 1).contDiffOn
  have hγ_path : PathIn γ 0 1 U :=
    (pathIn_open_iff hU).mpr ⟨zero_lt_one,
      hγ_pc1.continuousOn.mono (by rw [Set.uIcc_of_le zero_le_one]),
      fun t _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have hnorm : ‖γ t‖ = 1 := by
          dsimp only [γ]
          rw [Complex.ofReal_one, one_mul, norm_exp_two_pi_I_mul]
        linarith⟩
  have hγ_cl : γ 0 = γ 1 := by simp [γ, Complex.exp_two_pi_mul_I]
  have hf : AnalyticOnNhd ℂ f U := fun _ _ ↦ analyticAt_id.pow 2
  have hγ_nonconst : ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ∃ t₂ ∈ Set.Icc (0 : ℝ) 1, γ t₁ ≠ γ t₂ := by
    refine ⟨0, left_mem_Icc.mpr zero_le_one, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hexp_half : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      have harg : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    have h0 : γ 0 = 1 := by simp [γ]
    have hhalf : γ (1 / 2) = -1 := by
      dsimp only [γ]
      rw [Complex.ofReal_one, one_mul, hexp_half]
    rw [h0, hhalf]
    norm_num
  have hf_nonconst : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂ := by
    refine ⟨0, Metric.mem_ball_self zero_lt_two, 1, by simp [U, Metric.mem_ball], ?_⟩
    norm_num [f]
  have hint : (∫ t in (0 : ℝ)..1, deriv γ t • f (γ t)) = 0 :=
    cauchyIntegral_eq_zero_of_isSimplyConnected hU hUs hγ_path hγ_pc1 hγ_cl hf
  exact ⟨U, γ, 0, 1, f, hU, hUne, hUs, hBs, hγ_path, hγ_pc1, hγ_cl, hf,
    hγ_nonconst, hf_nonconst, hint⟩

/-- **Sharpness witness for `cauchyIntegral_eq_zero_of_bridgesSimplyConnected`:** on the
punctured disk `U = ball 0 2 \ {0}`, `U` is open, nonempty, and path connected
(`BridgesPathConnected U`), the unit circle `γ(t) = exp (2πit)` is a closed piecewise-`C¹` path
in `U`, and `f(z) = z⁻¹` is analytic on `U`, yet `∫_{γ} f = 2 * π * I ≠ 0`, witnessing
`¬ BridgesSimplyConnected U` and `¬ IsSimplyConnected U`. -/
theorem simplyConnected_cauchy_sharpness :
    ∃ (U : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ),
      IsOpen U ∧ U.Nonempty ∧ BridgesPathConnected U ∧
      PathIn γ a b U ∧ TauCeti.IsPiecewiseC1On γ a b ∧ γ a = γ b ∧
      AnalyticOnNhd ℂ f U ∧
      ¬ BridgesSimplyConnected U ∧
      ¬ IsSimplyConnected U ∧
      (∫ t in a..b, deriv γ t • f (γ t)) = 2 * Real.pi * Complex.I ∧
      (∫ t in a..b, deriv γ t • f (γ t)) ≠ 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 2 \ {(0 : ℂ)}
  let γ : ℝ → ℂ := fun t ↦ ((1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
  let f : ℂ → ℂ := fun z ↦ z⁻¹
  have hU : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hUne : U.Nonempty := ⟨1, by simp [U, Metric.mem_ball]⟩
  have hBpc : BridgesPathConnected U := by
    rw [bridgesPathConnected_def]
    intro z₀ hz₀ z₁ hz₁
    let α : ℝ → ℂ := fun t ↦
      (((1 - t) * ‖z₀‖ + t * ‖z₁‖ : ℝ) : ℂ) *
        Complex.exp ((((1 - t) * Complex.arg z₀ + t * Complex.arg z₁ : ℝ) : ℂ) * Complex.I)
    have hα_cont : Continuous α := by
      refine Continuous.mul ?_ (Complex.continuous_exp.comp ?_)
      · exact Complex.continuous_ofReal.comp
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
      · exact (Complex.continuous_ofReal.comp
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))).mul continuous_const
    have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀.2
    have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁.2
    have hz₀_lt : ‖z₀‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀.1
    have hz₁_lt : ‖z₁‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz₁.1
    have hα_maps : Set.MapsTo α (Set.Icc 0 1) U := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hrad_pos : 0 < (1 - t) * ‖z₀‖ + t * ‖z₁‖ := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simpa using hz₀_pos
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 hz₀_pos.le) (mul_pos ht_pos hz₁_pos)
      have hrad_lt : (1 - t) * ‖z₀‖ + t * ‖z₁‖ < 2 := by
        calc
          (1 - t) * ‖z₀‖ + t * ‖z₁‖
              < (1 - t) * 2 + t * 2 := by
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · nlinarith
            · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hz₀_lt.le ht1)
                (mul_lt_mul_of_pos_left hz₁_lt ht_pos)
          _ = 2 := by ring
      have hnorm : ‖α t‖ = (1 - t) * ‖z₀‖ + t * ‖z₁‖ := by
        dsimp only [α]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, ?_⟩
      · rwa [Metric.mem_ball, dist_zero_right, hnorm]
      · intro h0
        rw [Set.mem_singleton_iff] at h0
        have hnorm0 : ‖α t‖ = 0 := by rw [h0, norm_zero]
        linarith
    refine ⟨α, 0, 1, (pathIn_open_iff hU).mpr ⟨zero_lt_one, hα_cont.continuousOn, hα_maps⟩,
      ?_, ?_⟩
    · simp [α]
    · simp [α]
  have hγ_pc1 : TauCeti.IsPiecewiseC1On γ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circle_scaled 1).contDiffOn
  have hγ_path : PathIn γ 0 1 U :=
    (pathIn_open_iff hU).mpr ⟨zero_lt_one,
      hγ_pc1.continuousOn.mono (by rw [Set.uIcc_of_le zero_le_one]),
      fun t _ ↦ by
        have hnorm : ‖γ t‖ = 1 := by
          dsimp only [γ]
          rw [Complex.ofReal_one, one_mul, norm_exp_two_pi_I_mul]
        refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; norm_num, ?_⟩
        intro h0
        rw [Set.mem_singleton_iff] at h0
        have hnorm0 : ‖γ t‖ = 0 := by rw [h0, norm_zero]
        linarith⟩
  have hγ_cl : γ 0 = γ 1 := by simp [γ, Complex.exp_two_pi_mul_I]
  have hf : AnalyticOnNhd ℂ f U := fun z hz ↦ analyticAt_id.inv hz.2
  have hint : (∫ t in (0 : ℝ)..1, deriv γ t • f (γ t)) = 2 * Real.pi * Complex.I :=
    integral_circle_scaled_inv one_ne_zero
  have hne : (∫ t in (0 : ℝ)..1, deriv γ t • f (γ t)) ≠ 0 := by
    rw [hint]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hnotBs : ¬ BridgesSimplyConnected U := fun hBs ↦
    hne (cauchyIntegral_eq_zero_of_bridgesSimplyConnected hU hBs hγ_path hγ_pc1 hγ_cl hf)
  have hnotUs : ¬ IsSimplyConnected U := fun hUs ↦
    hnotBs (isSimplyConnected_implies_bridgesSimplyConnected hU hUs)
  exact ⟨U, γ, 0, 1, f, hU, hUne, hBpc, hγ_path, hγ_pc1, hγ_cl, hf,
    hnotBs, hnotUs, hint, hne⟩

end Examples

end Papers.arxiv_2410_11058
