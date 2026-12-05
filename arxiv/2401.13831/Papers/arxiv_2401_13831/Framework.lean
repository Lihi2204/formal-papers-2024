module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Simone Sagratella,
   Valerio Giuseppe Sasso, Vladimir Shikhman, "Scalarization via utility functions in
   multi-objective optimization", arXiv:2401.13831, https://arxiv.org/abs/2401.13831. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2401_13831.Defs

import Mathlib.Tactic.Linarith

/-!
# General Utility-Function Scalarization Framework

General results connecting multi-objective optimization over a feasible set `K`, the disagreement
constraint system `f_j(x) ≤ a_j`, the Slater condition, and maximization of the scalarized
objective `scalarObj u a f x = u (a - f x)` under standard Lean axioms.

## Main declarations

- Slater & feasibility: `Papers.arxiv_2401_13831.weaklyEfficient_of_not_satisfiesDisagSlater`,
  `Papers.arxiv_2401_13831.satisfiesDisagSlater_of_not_isWeaklyEfficient`,
  `Papers.arxiv_2401_13831.isSlaterPoint_of_le_lt`,
  `Papers.arxiv_2401_13831.exists_lt_of_isWeaklyEfficient_of_slater`,
  `Papers.arxiv_2401_13831.mem_disagFeasibleSet_of_isScalarOpt`,
  `Papers.arxiv_2401_13831.isSlaterPoint_of_isScalarOpt_of_isBarrier`.
- Optimality & efficiency:
  `Papers.arxiv_2401_13831.isWeaklyEfficient_of_isScalarOpt`,
  `Papers.arxiv_2401_13831.isEfficient_of_isScalarOpt`,
  `Papers.arxiv_2401_13831.isEfficient_of_isScalarOpt_of_isSlaterPoint`.
- Concavity & pseudoconcavity inheritance:
  `Papers.arxiv_2401_13831.isConcaveUtility_scalarObj`,
  `Papers.arxiv_2401_13831.concaveOn_scalarObj_toReal`,
  `Papers.arxiv_2401_13831.isPseudoconcaveRealOn_scalarObj_slaterSet`,
  `Papers.arxiv_2401_13831.isPseudoconcaveRealOn_scalarObj_slaterOpenSet`.
- Existence & uniqueness:
  `Papers.arxiv_2401_13831.isClosed_scalarObj_upperLevelSet`,
  `Papers.arxiv_2401_13831.isCompact_scalarObj_upperLevelSet`,
  `Papers.arxiv_2401_13831.exists_isScalarOpt`,
  `Papers.arxiv_2401_13831.apply_eq_of_isScalarOpt`,
  `Papers.arxiv_2401_13831.apply_eq_of_isScalarOpt_of_isSlaterPoint`.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 2, lines 206–429):
  `prop: Slat Weak`, remarks on Slater reference choices, `prop:slater-rest`, `prop:feas`,
  `prop:barrier`, `th:strict`, `prop: h concave1`, `prop:exist`, and `prop: h unique1`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology

/-! ### Slater condition, feasibility, and barrier interiority -/

section SlaterAndFeasibility

variable {E ι : Type*}

/-- If the disagreement inequality system fails the Slater condition, then every feasible point of
the disagreement system is weakly Pareto optimal. -/
theorem weaklyEfficient_of_not_satisfiesDisagSlater {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    (hns : ¬ SatisfiesDisagSlater K f a) {x : E} (hx : x ∈ disagFeasibleSet K f a) :
    Multiobjective.IsWeaklyEfficient K f x := by
  obtain ⟨hxK, hfa⟩ := mem_disagFeasibleSet_iff.mp hx
  refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hxK, fun xTilde hxTilde hdom ↦ hns ?_⟩
  refine satisfiesDisagSlater_iff.mpr ⟨xTilde, hxTilde, fun j ↦ ?_⟩
  exact ((Multiobjective.stronglyDominates_iff.mp hdom) j).trans_le (hfa j)

/-- Taking the reference point `a = f x` for a non-weakly-Pareto feasible point `x ∈ K`
automatically yields the Slater condition for the disagreement system. -/
theorem satisfiesDisagSlater_of_not_isWeaklyEfficient {K : Set E} {f : E → ι → ℝ} {x : E}
    (hxK : x ∈ K) (hnw : ¬ Multiobjective.IsWeaklyEfficient K f x) :
    SatisfiesDisagSlater K f (f x) := by
  by_contra hns
  exact hnw (weaklyEfficient_of_not_satisfiesDisagSlater hns
    (mem_disagFeasibleSet_iff.mpr ⟨hxK, fun _ ↦ le_rfl⟩))

/-- Any point `xBar ∈ K` bounded above coordinatewise by a nadir vector `N` strictly below `a`
is a Slater point for the disagreement system. -/
theorem isSlaterPoint_of_le_lt {K : Set E} {f : E → ι → ℝ} {a N : ι → ℝ} {xBar : E}
    (hxBar : xBar ∈ K) (hN : ∀ j, f xBar j ≤ N j) (hNa : ∀ j, N j < a j) :
    IsSlaterPoint K f a xBar :=
  isSlaterPoint_iff.mpr ⟨hxBar, fun j ↦ (hN j).trans_lt (hNa j)⟩

/-- Under the Slater condition, no feasible weakly Pareto optimal point can satisfy all
disagreement constraints with equality. -/
theorem exists_lt_of_isWeaklyEfficient_of_slater {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} (hsl : SatisfiesDisagSlater K f a) {xHat : E}
    (hxHat : xHat ∈ disagFeasibleSet K f a) (hw : Multiobjective.IsWeaklyEfficient K f xHat) :
    ∃ j : ι, f xHat j < a j := by
  by_contra hall
  push Not at hall
  have heq : ∀ j, f xHat j = a j := fun j ↦ le_antisymm ((mem_disagFeasibleSet_iff.mp hxHat).2 j)
    (hall j)
  obtain ⟨xBar, hxBarK, hxBar_lt⟩ := satisfiesDisagSlater_iff.mp hsl
  exact hw.not_stronglyDominates hxBarK
    (Multiobjective.stronglyDominates_iff.mpr fun j ↦ by simpa [heq j] using hxBar_lt j)

/-- Optimal solutions of the scalarized utility problem belong to `disagFeasibleSet K f a`
when `u` has domain `nonnegOrthant ι` and `disagFeasibleSet K f a` is nonempty. -/
theorem mem_disagFeasibleSet_of_isScalarOpt {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hu : HasNonnegOrthantDom u)
    (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj u a f) xStar) : xStar ∈ disagFeasibleSet K f a := by
  obtain ⟨xHat, hxHat⟩ := hne
  obtain ⟨hxHatK, hxHat_nn⟩ := mem_disagFeasibleSet_iff_nonnegOrthant.mp hxHat
  have hbot_hat : scalarObj u a f xHat ≠ ⊥ := by
    rw [scalarObj_apply, ← mem_effDom_iff, (hasNonnegOrthantDom_iff.mp hu).2]
    exact hxHat_nn
  have hle : scalarObj u a f xHat ≤ scalarObj u a f xStar := hopt.le hxHatK
  have hbot_star : scalarObj u a f xStar ≠ ⊥ := fun h ↦ by
    rw [h, le_bot_iff] at hle
    exact hbot_hat hle
  refine mem_disagFeasibleSet_iff_nonnegOrthant.mpr ⟨hopt.mem, ?_⟩
  rw [← (hasNonnegOrthantDom_iff.mp hu).2, mem_effDom_iff]
  simpa only [scalarObj_apply] using hbot_star

/-- On `disagFeasibleSet K f a`, `scalarObj u a f x` equals its real value coerced into
`EReal`. -/
theorem scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hu : HasNonnegOrthantDom u) {x : E}
    (hx : x ∈ disagFeasibleSet K f a) :
    ((scalarObj u a f x).toReal : EReal) = scalarObj u a f x := by
  rw [scalarObj_apply]
  exact hu.coe_toReal (mem_disagFeasibleSet_iff_nonnegOrthant.mp hx).2

/-- Characterization of `scalarObj u a f x < scalarObj u a f y` via `.toReal` on
`disagFeasibleSet K f a`. -/
theorem scalarObj_lt_iff_toReal_lt {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hu : HasNonnegOrthantDom u) {x y : E}
    (hx : x ∈ disagFeasibleSet K f a) (hy : y ∈ disagFeasibleSet K f a) :
    scalarObj u a f x < scalarObj u a f y ↔
      (scalarObj u a f x).toReal < (scalarObj u a f y).toReal := by
  calc
    scalarObj u a f x < scalarObj u a f y ↔
        ((scalarObj u a f x).toReal : EReal) < ((scalarObj u a f y).toReal : EReal) := by
      rw [scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu hx,
        scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu hy]
    _ ↔ (scalarObj u a f x).toReal < (scalarObj u a f y).toReal := EReal.coe_lt_coe_iff

/-- Under the Slater condition and the barrier property for `u`, every solution of the scalarized
utility problem is a Slater point for `\eqref{eq:ineq}`. -/
theorem isSlaterPoint_of_isScalarOpt_of_isBarrier {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} {uBar : ℝ} (hu : IsBarrierUtility u uBar)
    (hsl : SatisfiesDisagSlater K f a) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj u a f) xStar) : IsSlaterPoint K f a xStar := by
  obtain ⟨hu_dom, hu_bd, hu_int⟩ := isBarrierUtility_iff.mp hu
  obtain ⟨xBar, hxBarK, hxBar_lt⟩ := satisfiesDisagSlater_iff.mp hsl
  have hxBar_sl : IsSlaterPoint K f a xBar := isSlaterPoint_iff.mpr ⟨hxBarK, hxBar_lt⟩
  have hne : (disagFeasibleSet K f a).Nonempty := ⟨xBar, hxBar_sl.mem_disagFeasibleSet⟩
  have hxStar_feas := mem_disagFeasibleSet_of_isScalarOpt hu_dom hne hopt
  have hxStar_nn : a - f xStar ∈ nonnegOrthant ι :=
    (mem_disagFeasibleSet_iff_nonnegOrthant.mp hxStar_feas).2
  have hxBar_pos : a - f xBar ∈ posOrthant ι :=
    (isSlaterPoint_iff_posOrthant.mp hxBar_sl).2
  have hlt : (uBar : EReal) < scalarObj u a f xStar := by
    have hopt_le := hopt.le hxBarK
    simp only [scalarObj_apply] at hopt_le ⊢
    exact (hu_int (a - f xBar) hxBar_pos).trans_le hopt_le
  refine isSlaterPoint_iff_posOrthant.mpr ⟨hopt.mem, ?_⟩
  by_contra hnpos
  have hbd := hu_bd (a - f xStar) ⟨hxStar_nn, hnpos⟩
  rw [scalarObj_apply, hbd] at hlt
  exact lt_irrefl _ hlt

end SlaterAndFeasibility

/-! ### Recovery of weak and strict Pareto optima -/

section OptimalityAndEfficiency

variable {E ι : Type*}

/-- If `u` has domain `nonnegOrthant ι` and is weakly strictly monotone on `nonnegOrthant ι`, then
every solution of the scalarized problem is weakly Pareto optimal (`\label{th:strict}` (i)). -/
theorem isWeaklyEfficient_of_isScalarOpt {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hu_dom : HasNonnegOrthantDom u)
    (hu_mono : IsUtilityWeaklyStrictMonoOn u (nonnegOrthant ι))
    (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj u a f) xStar) :
    Multiobjective.IsWeaklyEfficient K f xStar := by
  have hxStar_feas := mem_disagFeasibleSet_of_isScalarOpt hu_dom hne hopt
  have hxStar_nn : a - f xStar ∈ nonnegOrthant ι :=
    (mem_disagFeasibleSet_iff_nonnegOrthant.mp hxStar_feas).2
  refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hopt.mem, fun xTilde hxTilde hdom ↦ ?_⟩
  have hdom' := Multiobjective.stronglyDominates_iff.mp hdom
  let δ : ι → ℝ := f xStar - f xTilde
  have hδ_pos : δ ∈ posOrthant ι := mem_posOrthant_iff.mpr fun j ↦ sub_pos.mpr (hdom' j)
  have hadd : (a - f xStar) + δ = a - f xTilde := by ext j; dsimp [δ]; ring
  have hxTilde_nn : (a - f xStar) + δ ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun j ↦
    add_nonneg (mem_nonnegOrthant_iff.mp hxStar_nn j) (mem_posOrthant_iff.mp hδ_pos j).le
  have hlt := (isUtilityWeaklyStrictMonoOn_iff.mp hu_mono) (a - f xStar) hxStar_nn δ hδ_pos
    hxTilde_nn
  rw [hadd] at hlt
  have hopt_le := hopt.le hxTilde
  simp only [scalarObj_apply] at hopt_le
  exact not_le_of_gt hlt hopt_le

/-- If `u` has domain `nonnegOrthant ι` and is strictly monotone on `nonnegOrthant ι`, then every
solution of the scalarized problem is Pareto optimal (`\label{th:strict}` (ii)). -/
theorem isEfficient_of_isScalarOpt {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hu_dom : HasNonnegOrthantDom u)
    (hu_mono : IsUtilityStrictMonoOn u (nonnegOrthant ι))
    (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj u a f) xStar) :
    Multiobjective.IsEfficient K f xStar := by
  have hxStar_feas := mem_disagFeasibleSet_of_isScalarOpt hu_dom hne hopt
  have hxStar_nn : a - f xStar ∈ nonnegOrthant ι :=
    (mem_disagFeasibleSet_iff_nonnegOrthant.mp hxStar_feas).2
  refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hopt.mem, fun xTilde hxTilde hle ↦ ?_⟩
  by_contra hne_val
  let δ : ι → ℝ := f xStar - f xTilde
  have hδ_nn : δ ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun j ↦ sub_nonneg.mpr (hle j)
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hne_val
    ext j
    have hj := congr_fun h0 j
    dsimp [δ] at hj
    linarith
  have hadd : (a - f xStar) + δ = a - f xTilde := by ext j; dsimp [δ]; ring
  have hxTilde_nn : (a - f xStar) + δ ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun j ↦
    add_nonneg (mem_nonnegOrthant_iff.mp hxStar_nn j) (mem_nonnegOrthant_iff.mp hδ_nn j)
  have hlt := (isUtilityStrictMonoOn_iff.mp hu_mono) (a - f xStar) hxStar_nn δ ⟨hδ_nn, hδ_ne⟩
    hxTilde_nn
  rw [hadd] at hlt
  have hopt_le := hopt.le hxTilde
  simp only [scalarObj_apply] at hopt_le
  exact not_le_of_gt hlt hopt_le

/-- If `u` is strictly monotone on `posOrthant ι` and `xStar` is a Slater solution of the
scalarized problem, then `xStar` is Pareto optimal (`\label{th:strict}` (iii)). -/
theorem isEfficient_of_isScalarOpt_of_isSlaterPoint {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hu_mono : IsUtilityStrictMonoOn u (posOrthant ι)) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj u a f) xStar) (hs : IsSlaterPoint K f a xStar) :
    Multiobjective.IsEfficient K f xStar := by
  have hxStar_pos : a - f xStar ∈ posOrthant ι := (isSlaterPoint_iff_posOrthant.mp hs).2
  refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hopt.mem, fun xTilde hxTilde hle ↦ ?_⟩
  by_contra hne_val
  let δ : ι → ℝ := f xStar - f xTilde
  have hδ_nn : δ ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun j ↦ sub_nonneg.mpr (hle j)
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hne_val
    ext j
    have hj := congr_fun h0 j
    dsimp [δ] at hj
    linarith
  have hadd : (a - f xStar) + δ = a - f xTilde := by ext j; dsimp [δ]; ring
  have hxTilde_pos : (a - f xStar) + δ ∈ posOrthant ι := mem_posOrthant_iff.mpr fun j ↦
    add_pos_of_pos_of_nonneg (mem_posOrthant_iff.mp hxStar_pos j)
      (mem_nonnegOrthant_iff.mp hδ_nn j)
  have hlt := (isUtilityStrictMonoOn_iff.mp hu_mono) (a - f xStar) hxStar_pos δ ⟨hδ_nn, hδ_ne⟩
    hxTilde_pos
  rw [hadd] at hlt
  have hopt_le := hopt.le hxTilde
  simp only [scalarObj_apply] at hopt_le
  exact not_le_of_gt hlt hopt_le

end OptimalityAndEfficiency

/-! ### Concavity and pseudoconcavity of the scalarized objective -/

section ConcavityAndPseudoconcavity

variable {E ι : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma concave_step_aux {S : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal}
    (hf : ∀ j, ConvexOn ℝ S (fun x ↦ f x j))
    (hu_dom : HasNonnegOrthantDom u) (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι))
    {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hx_nn : a - f x ∈ nonnegOrthant ι) (hy_nn : a - f y ∈ nonnegOrthant ι)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) :
    (u (c₁ • (a - f x) + c₂ • (a - f y))).toReal ≤
      (scalarObj u a f (c₁ • x + c₂ • y)).toReal ∧
      a - f (c₁ • x + c₂ • y) ∈ nonnegOrthant ι := by
  have hcomb_nn : c₁ • (a - f x) + c₂ • (a - f y) ∈ nonnegOrthant ι :=
    convex_nonnegOrthant ι hx_nn hy_nn hc₁ hc₂ hsum
  have hδ_nn : a - f (c₁ • x + c₂ • y) - (c₁ • (a - f x) + c₂ • (a - f y)) ∈ nonnegOrthant ι := by
    rw [mem_nonnegOrthant_iff]
    intro j
    have hfj := (hf j).2 hx hy hc₁ hc₂ hsum
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfj ⊢
    have ha_eq : a j - (c₁ * (a j - f x j) + c₂ * (a j - f y j)) =
        c₁ * f x j + c₂ * f y j := by
      calc a j - (c₁ * (a j - f x j) + c₂ * (a j - f y j))
          = (1 - (c₁ + c₂)) * a j + c₁ * f x j + c₂ * f y j := by ring
        _ = 0 * a j + c₁ * f x j + c₂ * f y j := by rw [hsum, sub_self]
        _ = c₁ * f x j + c₂ * f y j := by ring
    linarith
  have hxy_nn : a - f (c₁ • x + c₂ • y) ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun j ↦ by
    have h1 := mem_nonnegOrthant_iff.mp hcomb_nn j
    have h2 := mem_nonnegOrthant_iff.mp hδ_nn j
    simp only [Pi.sub_apply] at h2 ⊢
    linarith
  refine ⟨?_, hxy_nn⟩
  have hadd : c₁ • (a - f x) + c₂ • (a - f y) +
      (a - f (c₁ • x + c₂ • y) - (c₁ • (a - f x) + c₂ • (a - f y))) =
      a - f (c₁ • x + c₂ • y) := by abel
  have hmono_ereal := (isUtilityMonoOn_iff.mp hu_mono) (c₁ • (a - f x) + c₂ • (a - f y))
    hcomb_nn _ hδ_nn (by rw [hadd]; exact hxy_nn)
  rw [hadd, ← hu_dom.coe_toReal hcomb_nn, ← hu_dom.coe_toReal hxy_nn, EReal.coe_le_coe_iff]
    at hmono_ereal
  simp only [scalarObj_apply]
  exact hmono_ereal

/-- If `u` is monotone on `nonnegOrthant ι` and concave, and each `f · j` is convex on `Set.univ`,
then `scalarObj u a f` is a concave extended-real function (`\label{prop: h concave1}` (i)). -/
theorem isConcaveUtility_scalarObj {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal}
    (hu_dom : HasNonnegOrthantDom u) (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι))
    (hu_conc : IsConcaveUtility u) (hf : ∀ j, ConvexOn ℝ univ (fun x ↦ f x j)) :
    IsConcaveUtility (scalarObj u a f) := by
  obtain ⟨htop, hdom⟩ := hasNonnegOrthantDom_iff.mp hu_dom
  obtain ⟨_, hconc⟩ := isConcaveUtility_iff.mp hu_conc
  refine isConcaveUtility_iff.mpr ⟨fun x ↦ by simp only [scalarObj_apply]; exact htop _, ⟨?_, ?_⟩⟩
  · intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    have hx_nn : a - f x ∈ nonnegOrthant ι := by
      rw [← hdom, mem_effDom_iff]
      simpa only [scalarObj_apply] using mem_effDom_iff.mp hx
    have hy_nn : a - f y ∈ nonnegOrthant ι := by
      rw [← hdom, mem_effDom_iff]
      simpa only [scalarObj_apply] using mem_effDom_iff.mp hy
    have hres := (concave_step_aux hf hu_dom hu_mono (mem_univ x) (mem_univ y)
      hx_nn hy_nn hc₁ hc₂ hsum).2
    rwa [mem_effDom_iff, scalarObj_apply, ← mem_effDom_iff, hdom]
  · intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    have hx_nn : a - f x ∈ nonnegOrthant ι := by
      rw [← hdom, mem_effDom_iff]
      simpa only [scalarObj_apply] using mem_effDom_iff.mp hx
    have hy_nn : a - f y ∈ nonnegOrthant ι := by
      rw [← hdom, mem_effDom_iff]
      simpa only [scalarObj_apply] using mem_effDom_iff.mp hy
    have hx_dom : a - f x ∈ effDom u := by rwa [hdom]
    have hy_dom : a - f y ∈ effDom u := by rwa [hdom]
    have h1 := hconc.2 hx_dom hy_dom hc₁ hc₂ hsum
    have h2 := (concave_step_aux hf hu_dom hu_mono (mem_univ x) (mem_univ y)
      hx_nn hy_nn hc₁ hc₂ hsum).1
    simp only [scalarObj_apply] at h2 ⊢
    exact h1.trans h2

/-- Restricted to `disagFeasibleSet K f a`, `fun x ↦ (scalarObj u a f x).toReal` is concave when
`K` is convex, each `f · j` is convex on `K`, and `u` is monotone and concave
(`\label{prop: h concave1}` (i) on `K`). -/
theorem concaveOn_scalarObj_toReal {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hK : Convex ℝ K) (hu_dom : HasNonnegOrthantDom u)
    (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι)) (hu_conc : IsConcaveUtility u)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) :
    ConcaveOn ℝ (disagFeasibleSet K f a) (fun x ↦ (scalarObj u a f x).toReal) := by
  obtain ⟨_, hdom⟩ := hasNonnegOrthantDom_iff.mp hu_dom
  obtain ⟨_, hconc⟩ := isConcaveUtility_iff.mp hu_conc
  refine ⟨convex_disagFeasibleSet hK hf, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  obtain ⟨hxK, hx_nn⟩ := mem_disagFeasibleSet_iff_nonnegOrthant.mp hx
  obtain ⟨hyK, hy_nn⟩ := mem_disagFeasibleSet_iff_nonnegOrthant.mp hy
  have hx_dom : a - f x ∈ effDom u := by rwa [hdom]
  have hy_dom : a - f y ∈ effDom u := by rwa [hdom]
  have h1 := hconc.2 hx_dom hy_dom hc₁ hc₂ hsum
  have h2 := (concave_step_aux hf hu_dom hu_mono hxK hyK hx_nn hy_nn hc₁ hc₂ hsum).1
  simp only [scalarObj_apply] at h2 ⊢
  exact h1.trans h2

private lemma pseudoconcave_scalarObj_aux {S : Set E} (hS : Convex ℝ S) {f : E → ι → ℝ}
    {a : ι → ℝ} {u : (ι → ℝ) → EReal} (hu_dom : HasNonnegOrthantDom u)
    (hu_mono : IsUtilityMonoOn u (posOrthant ι))
    (hu_pseudo : IsPseudoconcaveRealOn (posOrthant ι) (fun y ↦ (u y).toReal))
    (hf : ∀ j, ConvexOn ℝ S (fun x ↦ f x j))
    (hS_sub : ∀ x ∈ S, a - f x ∈ posOrthant ι) :
    IsPseudoconcaveRealOn S (fun x ↦ (scalarObj u a f x).toReal) := by
  refine isPseudoconcaveRealOn_iff.mpr ⟨hS, fun x hx y hy hlt ↦ ?_⟩
  have hx_pos : a - f x ∈ posOrthant ι := hS_sub x hx
  have hy_pos : a - f y ∈ posOrthant ι := hS_sub y hy
  rw [scalarObj_apply, scalarObj_apply] at hlt
  obtain ⟨b, hb, hstep⟩ := (isPseudoconcaveRealOn_iff.mp hu_pseudo).2
    (a - f x) hx_pos (a - f y) hy_pos hlt
  refine ⟨b, hb, fun t ht0 ht1 ↦ ?_⟩
  have hcomb_pos : (1 - t) • (a - f x) + t • (a - f y) ∈ posOrthant ι :=
    convex_posOrthant ι hx_pos hy_pos (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  have hz_mem : (1 - t) • x + t • y ∈ S :=
    hS hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  have hz_pos : a - f ((1 - t) • x + t • y) ∈ posOrthant ι := hS_sub _ hz_mem
  have hδ_nn : a - f ((1 - t) • x + t • y) - ((1 - t) • (a - f x) + t • (a - f y)) ∈
      nonnegOrthant ι := by
    rw [mem_nonnegOrthant_iff]
    intro j
    have hfj := (hf j).2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfj ⊢
    linarith
  have hadd : (1 - t) • (a - f x) + t • (a - f y) +
      (a - f ((1 - t) • x + t • y) - ((1 - t) • (a - f x) + t • (a - f y))) =
      a - f ((1 - t) • x + t • y) := by abel
  have hmono_ereal := (isUtilityMonoOn_iff.mp hu_mono)
    ((1 - t) • (a - f x) + t • (a - f y)) hcomb_pos _ hδ_nn
    (by rw [hadd]; exact hz_pos)
  rw [hadd, ← hu_dom.coe_toReal (posOrthant_subset_nonnegOrthant ι hcomb_pos),
    ← hu_dom.coe_toReal (posOrthant_subset_nonnegOrthant ι hz_pos),
    EReal.coe_le_coe_iff] at hmono_ereal
  simp only [scalarObj_apply]
  exact (hstep t ht0 ht1).trans hmono_ereal

/-- If `u` has domain `nonnegOrthant ι`, is monotone and pseudoconcave on `posOrthant ι`, `K` is
convex, and each `f · j` is convex on `K`, then `(scalarObj u a f ·).toReal` is pseudoconcave on
`slaterSet K f a` (`\label{prop: h concave1}` (ii)). -/
theorem isPseudoconcaveRealOn_scalarObj_slaterSet {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hK : Convex ℝ K) (hu_dom : HasNonnegOrthantDom u)
    (hu_mono : IsUtilityMonoOn u (posOrthant ι))
    (hu_pseudo : IsPseudoconcaveRealOn (posOrthant ι) (fun y ↦ (u y).toReal))
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) :
    IsPseudoconcaveRealOn (slaterSet K f a) (fun x ↦ (scalarObj u a f x).toReal) := by
  have hS := convex_slaterSet (a := a) hK hf
  refine pseudoconcave_scalarObj_aux hS hu_dom hu_mono hu_pseudo ?_ ?_
  · exact fun j ↦ (hf j).subset (fun _ hx ↦
      (isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hx)).1) hS
  · exact fun x hx ↦ (isSlaterPoint_iff_posOrthant.mp (mem_slaterSet_iff.mp hx)).2

/-- Ambient open Slater-set version of `\label{prop: h concave1}` (ii): `(scalarObj u a f ·).toReal`
is pseudoconcave on `slaterOpenSet f a` when each `f · j` is convex on `Set.univ`. -/
theorem isPseudoconcaveRealOn_scalarObj_slaterOpenSet {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hu_dom : HasNonnegOrthantDom u)
    (hu_mono : IsUtilityMonoOn u (posOrthant ι))
    (hu_pseudo : IsPseudoconcaveRealOn (posOrthant ι) (fun y ↦ (u y).toReal))
    (hf : ∀ j, ConvexOn ℝ univ (fun x ↦ f x j)) :
    IsPseudoconcaveRealOn (slaterOpenSet f a) (fun x ↦ (scalarObj u a f x).toReal) := by
  have hS := convex_slaterOpenSet (a := a) hf
  refine pseudoconcave_scalarObj_aux hS hu_dom hu_mono hu_pseudo ?_ ?_
  · exact fun j ↦ (hf j).subset (subset_univ _) hS
  · intro x hx
    rw [mem_posOrthant_iff]
    intro j
    simp only [Pi.sub_apply, sub_pos]
    exact (mem_slaterOpenSet_iff.mp hx) j

end ConcavityAndPseudoconcavity

/-! ### Existence and uniqueness -/

section ExistenceAndUniqueness

/-- For any feasible point `xHat ∈ disagFeasibleSet K f a`, the upper level set
`{x ∈ K | scalarObj u a f xHat ≤ scalarObj u a f x}` is closed and contained in
`disagFeasibleSet K f a`. -/
theorem isClosed_scalarObj_upperLevelSet {E ι : Type*} [TopologicalSpace E] {K : Set E}
    {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal} (hK : IsClosed K)
    (hf : ∀ j, ContinuousOn (fun x ↦ f x j) K) (hu_dom : HasNonnegOrthantDom u)
    (hu_cont : ContinuousOnDom u) {xHat : E} (hxHat : xHat ∈ disagFeasibleSet K f a) :
    IsClosed {x ∈ K | scalarObj u a f xHat ≤ scalarObj u a f x} ∧
      {x ∈ K | scalarObj u a f xHat ≤ scalarObj u a f x} ⊆ disagFeasibleSet K f a := by
  have hsub : {x ∈ K | scalarObj u a f xHat ≤ scalarObj u a f x} ⊆ disagFeasibleSet K f a := by
    intro x hx
    obtain ⟨hxK, hle⟩ := hx
    have hbot_hat : scalarObj u a f xHat ≠ ⊥ := by
      rw [scalarObj_apply, ← mem_effDom_iff, (hasNonnegOrthantDom_iff.mp hu_dom).2]
      exact (mem_disagFeasibleSet_iff_nonnegOrthant.mp hxHat).2
    have hbot_x : scalarObj u a f x ≠ ⊥ := fun h ↦ by
      rw [h, le_bot_iff] at hle
      exact hbot_hat hle
    refine mem_disagFeasibleSet_iff_nonnegOrthant.mpr ⟨hxK, ?_⟩
    rw [← (hasNonnegOrthantDom_iff.mp hu_dom).2, mem_effDom_iff]
    simpa only [scalarObj_apply] using hbot_x
  have heq : {x ∈ K | scalarObj u a f xHat ≤ scalarObj u a f x} =
      disagFeasibleSet K f a ∩
        ((fun x ↦ (scalarObj u a f x).toReal) ⁻¹' Ici (scalarObj u a f xHat).toReal) := by
    ext x
    refine ⟨fun hx ↦ ⟨hsub hx, ?_⟩, fun ⟨hx_feas, hx_le⟩ ↦ ⟨disagFeasibleSet_subset hx_feas, ?_⟩⟩
    · rw [mem_preimage, mem_Ici, ← EReal.coe_le_coe_iff,
        scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu_dom hxHat,
        scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu_dom (hsub hx)]
      exact hx.2
    · rw [← scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu_dom hxHat,
        ← scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu_dom hx_feas, EReal.coe_le_coe_iff]
      exact hx_le
  have hclosed_F : IsClosed (disagFeasibleSet K f a) := isClosed_disagFeasibleSet hK hf
  have hcont_r : ContinuousOn (fun y : ι → ℝ ↦ (u y).toReal) (nonnegOrthant ι) := by
    simpa [continuousOnDom_def, (hasNonnegOrthantDom_iff.mp hu_dom).2] using hu_cont
  have hcont_map : ContinuousOn (fun x ↦ a - f x) (disagFeasibleSet K f a) :=
    continuousOn_pi.mpr fun j ↦ continuousOn_const.sub ((hf j).mono disagFeasibleSet_subset)
  have hcont_obj : ContinuousOn (fun x ↦ (scalarObj u a f x).toReal) (disagFeasibleSet K f a) := by
    have hc := hcont_r.comp hcont_map fun x hx ↦ (mem_disagFeasibleSet_iff_nonnegOrthant.mp hx).2
    simpa only [Function.comp_def, ← scalarObj_apply] using hc
  rw [heq]
  exact ⟨hcont_obj.preimage_isClosed_of_isClosed hclosed_F isClosed_Ici, inter_subset_left⟩

/-- Under `[ProperSpace E]` and boundedness of `disagFeasibleSet K f a`, the upper level set
`{x ∈ K | scalarObj u a f xHat ≤ scalarObj u a f x}` is compact for any
`xHat ∈ disagFeasibleSet K f a`. -/
theorem isCompact_scalarObj_upperLevelSet {E ι : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal}
    (hK : IsClosed K) (hf : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hbdd : Bornology.IsBounded (disagFeasibleSet K f a)) (hu_dom : HasNonnegOrthantDom u)
    (hu_cont : ContinuousOnDom u) {xHat : E} (hxHat : xHat ∈ disagFeasibleSet K f a) :
    IsCompact {x ∈ K | scalarObj u a f xHat ≤ scalarObj u a f x} := by
  obtain ⟨hclosed, hsub⟩ := isClosed_scalarObj_upperLevelSet hK hf hu_dom hu_cont hxHat
  exact Metric.isCompact_of_isClosed_isBounded hclosed (hbdd.subset hsub)

/-- Under closedness of `K`, continuity of `f · j` on `K`, nonemptiness and boundedness of
`disagFeasibleSet K f a`, `HasNonnegOrthantDom u`, and `ContinuousOnDom u`, the scalarized
utility problem admits a solution. -/
theorem exists_isScalarOpt {E ι : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal}
    (hK : IsClosed K) (hf : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hbdd : Bornology.IsBounded (disagFeasibleSet K f a))
    (hne : (disagFeasibleSet K f a).Nonempty) (hu_dom : HasNonnegOrthantDom u)
    (hu_cont : ContinuousOnDom u) :
    ∃ xStar : E, IsScalarOpt K (scalarObj u a f) xStar := by
  obtain ⟨xHat, hxHat⟩ := hne
  let L : Set E := {x ∈ K | scalarObj u a f xHat ≤ scalarObj u a f x}
  have hL_comp : IsCompact L := isCompact_scalarObj_upperLevelSet hK hf hbdd hu_dom hu_cont hxHat
  have hL_ne : L.Nonempty := ⟨xHat, disagFeasibleSet_subset hxHat, le_rfl⟩
  have hL_sub : L ⊆ disagFeasibleSet K f a :=
    (isClosed_scalarObj_upperLevelSet hK hf hu_dom hu_cont hxHat).2
  have hcont_r : ContinuousOn (fun y : ι → ℝ ↦ (u y).toReal) (nonnegOrthant ι) := by
    simpa [continuousOnDom_def, (hasNonnegOrthantDom_iff.mp hu_dom).2] using hu_cont
  have hcont_map : ContinuousOn (fun x ↦ a - f x) L :=
    continuousOn_pi.mpr fun j ↦
      continuousOn_const.sub ((hf j).mono (hL_sub.trans disagFeasibleSet_subset))
  have hcont_obj : ContinuousOn (fun x ↦ (scalarObj u a f x).toReal) L := by
    have hc := hcont_r.comp hcont_map fun x hx ↦
      (mem_disagFeasibleSet_iff_nonnegOrthant.mp (hL_sub hx)).2
    simpa only [Function.comp_def, ← scalarObj_apply] using hc
  obtain ⟨xStar, hxStar_L, hxStar_max⟩ := hL_comp.exists_isMaxOn hL_ne hcont_obj
  refine ⟨xStar, isScalarOpt_iff.mpr ⟨hxStar_L.1, fun x hxK ↦ ?_⟩⟩
  by_cases hxL : x ∈ L
  · rw [← scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu_dom (hL_sub hxL),
      ← scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu_dom (hL_sub hxStar_L),
      EReal.coe_le_coe_iff]
    exact hxStar_max hxL
  · have hlt : scalarObj u a f x < scalarObj u a f xHat := by
      by_contra hle
      exact hxL ⟨hxK, not_lt.mp hle⟩
    exact hlt.le.trans hxStar_L.2

private lemma unique_obj_aux {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E}
    {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal} {S : Set (ι → ℝ)}
    (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j))
    (hu_dom : HasNonnegOrthantDom u) (hu_mono : IsUtilityMonoOn u S)
    (hu_sc : IsStrictConcaveUtilityOn u S)
    (hS_up : ∀ y ∈ S, ∀ δ ∈ nonnegOrthant ι, y + δ ∈ S)
    {xHat xTilde : E} (hxHat : IsScalarOpt K (scalarObj u a f) xHat)
    (hxTilde : IsScalarOpt K (scalarObj u a f) xTilde)
    (hyHat : a - f xHat ∈ S) (hyTilde : a - f xTilde ∈ S) : f xHat = f xTilde := by
  by_contra hne_f
  obtain ⟨_, hS_eff, hsc⟩ := isStrictConcaveUtilityOn_iff.mp hu_sc
  have hy_ne : a - f xHat ≠ a - f xTilde := fun h ↦ hne_f (by
    ext j; have hj := congr_fun h j; simp only [Pi.sub_apply] at hj; linarith)
  let xStar : E := ((1 / 2 : ℝ) • xHat) + ((1 / 2 : ℝ) • xTilde)
  have hxStar_K : xStar ∈ K :=
    hK hxHat.mem hxTilde.mem (by norm_num) (by norm_num) (by norm_num)
  let yMid : ι → ℝ := ((1 / 2 : ℝ) • (a - f xHat)) + ((1 / 2 : ℝ) • (a - f xTilde))
  have hyMid_S : yMid ∈ S :=
    hsc.1 hyHat hyTilde (by norm_num) (by norm_num) (by norm_num)
  have hδ_nn : a - f xStar - yMid ∈ nonnegOrthant ι := by
    rw [mem_nonnegOrthant_iff]
    intro j
    have hfj : f xStar j ≤ (1 / 2 : ℝ) • f xHat j + (1 / 2 : ℝ) • f xTilde j :=
      (hf j).2 hxHat.mem hxTilde.mem (by norm_num) (by norm_num) (by norm_num)
    simp only [yMid, xStar, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfj ⊢
    linarith
  have hxStar_S : a - f xStar ∈ S := by
    have heq : a - f xStar = yMid + (a - f xStar - yMid) := by abel
    rw [heq]
    exact hS_up yMid hyMid_S _ hδ_nn
  have hadd : yMid + (a - f xStar - yMid) = a - f xStar := by abel
  have hmono := (isUtilityMonoOn_iff.mp hu_mono) yMid hyMid_S (a - f xStar - yMid) hδ_nn
    (by rw [hadd]; exact hxStar_S)
  have hsc_lt : (1 / 2 : ℝ) • (u (a - f xHat)).toReal + (1 / 2 : ℝ) • (u (a - f xTilde)).toReal <
      (u yMid).toReal :=
    hsc.2 hyHat hyTilde hy_ne (by norm_num) (by norm_num) (by norm_num)
  have heq_opt : scalarObj u a f xHat = scalarObj u a f xTilde :=
    le_antisymm (hxTilde.le hxHat.mem) (hxHat.le hxTilde.mem)
  have htoReal_eq : (u (a - f xHat)).toReal = (u (a - f xTilde)).toReal := by
    simp only [← scalarObj_apply, heq_opt]
  have hmid_real : (u (a - f xHat)).toReal < (u yMid).toReal := by
    simp only [smul_eq_mul] at hsc_lt
    linarith
  have htop := (hasNonnegOrthantDom_iff.mp hu_dom).1
  have hcoe_hat : ((u (a - f xHat)).toReal : EReal) = u (a - f xHat) :=
    EReal.coe_toReal (htop _) (mem_effDom_iff.mp (hS_eff hyHat))
  have hcoe_mid : ((u yMid).toReal : EReal) = u yMid :=
    EReal.coe_toReal (htop _) (mem_effDom_iff.mp (hS_eff hyMid_S))
  have hlt_ereal : u (a - f xHat) < u yMid := by
    rw [← hcoe_hat, ← hcoe_mid, EReal.coe_lt_coe_iff]
    exact hmid_real
  have hlt_star : scalarObj u a f xHat < scalarObj u a f xStar := by
    rw [hadd] at hmono
    rw [scalarObj_apply, scalarObj_apply]
    exact hlt_ereal.trans_le hmono
  exact not_le_of_gt hlt_star (hxHat.le hxStar_K)

/-- When `u` is monotone and strictly concave on `nonnegOrthant ι`, all solutions of the
scalarized problem yield the same objective vector (`\label{prop: h unique1}` (i)). -/
theorem apply_eq_of_isScalarOpt {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E}
    {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hu_dom : HasNonnegOrthantDom u)
    (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι))
    (hu_sc : IsStrictConcaveUtilityOn u (nonnegOrthant ι))
    (hne : (disagFeasibleSet K f a).Nonempty) {xHat xTilde : E}
    (hxHat : IsScalarOpt K (scalarObj u a f) xHat)
    (hxTilde : IsScalarOpt K (scalarObj u a f) xTilde) : f xHat = f xTilde := by
  have h1 := mem_disagFeasibleSet_of_isScalarOpt hu_dom hne hxHat
  have h2 := mem_disagFeasibleSet_of_isScalarOpt hu_dom hne hxTilde
  exact unique_obj_aux hK hf hu_dom hu_mono hu_sc
    (fun _ hy _ hδ ↦ mem_nonnegOrthant_iff.mpr fun j ↦
      add_nonneg (mem_nonnegOrthant_iff.mp hy j) (mem_nonnegOrthant_iff.mp hδ j))
    hxHat hxTilde
    (mem_disagFeasibleSet_iff_nonnegOrthant.mp h1).2
    (mem_disagFeasibleSet_iff_nonnegOrthant.mp h2).2

/-- When `u` is monotone and strictly concave on `posOrthant ι`, any two Slater solutions of
the scalarized problem yield the same objective vector (`\label{prop: h unique1}` (ii)). -/
theorem apply_eq_of_isScalarOpt_of_isSlaterPoint {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hu_dom : HasNonnegOrthantDom u)
    (hu_mono : IsUtilityMonoOn u (posOrthant ι))
    (hu_sc : IsStrictConcaveUtilityOn u (posOrthant ι)) {xHat xTilde : E}
    (hxHat : IsScalarOpt K (scalarObj u a f) xHat)
    (hxTilde : IsScalarOpt K (scalarObj u a f) xTilde)
    (hsHat : IsSlaterPoint K f a xHat) (hsTilde : IsSlaterPoint K f a xTilde) :
    f xHat = f xTilde :=
  unique_obj_aux hK hf hu_dom hu_mono hu_sc
    (fun _ hy _ hδ ↦ mem_posOrthant_iff.mpr fun j ↦
      add_pos_of_pos_of_nonneg (mem_posOrthant_iff.mp hy j) (mem_nonnegOrthant_iff.mp hδ j))
    hxHat hxTilde
    (isSlaterPoint_iff_posOrthant.mp hsHat).2
    (isSlaterPoint_iff_posOrthant.mp hsTilde).2

end ExistenceAndUniqueness

end Papers.arxiv_2401_13831
