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

public import Papers.arxiv_2401_13831.Defs
public import Papers.arxiv_2401_13831.Framework

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Leontief Utility-Function Scalarization

Formalization of Section 3.2 of Lampariello–Sagratella–Sasso–Shikhman (`arXiv:2401.13831`)
for the Leontief utility function `uMIN α y = min_j (α_j * y_j)` on `nonnegOrthant ι`,
establishing its domain, continuity, barrier, monotonicity, concavity, solvability, weak Pareto
recovery, and inverse scalarization properties under standard Lean axioms.

## Main declarations

- Definition and API: `Papers.arxiv_2401_13831.uMIN`,
  `Papers.arxiv_2401_13831.uMIN_def`, `Papers.arxiv_2401_13831.uMIN_apply`,
  `Papers.arxiv_2401_13831.uMIN_apply_of_mem`,
  `Papers.arxiv_2401_13831.uMIN_apply_of_notMem`,
  `Papers.arxiv_2401_13831.uMIN_toReal_of_mem`.
- Domain, continuity, barrier:
  `Papers.arxiv_2401_13831.hasNonnegOrthantDom_uMIN`,
  `Papers.arxiv_2401_13831.continuousOnDom_uMIN`,
  `Papers.arxiv_2401_13831.isBarrierUtility_uMIN`.
- Monotonicity and concavity:
  `Papers.arxiv_2401_13831.isUtilityMonoOn_uMIN`,
  `Papers.arxiv_2401_13831.isUtilityWeaklyStrictMonoOn_uMIN`,
  `Papers.arxiv_2401_13831.isConcaveUtility_uMIN`.
- Solvability and Pareto recovery:
  `Papers.arxiv_2401_13831.exists_isScalarOpt_uMIN`,
  `Papers.arxiv_2401_13831.mem_disagFeasibleSet_of_isScalarOpt_uMIN`,
  `Papers.arxiv_2401_13831.isSlaterPoint_of_isScalarOpt_uMIN`,
  `Papers.arxiv_2401_13831.isWeaklyEfficient_of_isScalarOpt_uMIN`.
- Inverse scalarization:
  `Papers.arxiv_2401_13831.exists_pos_weights_isScalarOpt_uMIN_of_isWeaklyEfficient`,
  `Papers.arxiv_2401_13831.exists_nonneg_weights_isScalarOpt_uMIN_of_isEfficient`.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 3.2, lines 694–855):
  definition `\eqref{eq:MIN}`, concavity, weak Pareto recovery, and `\label{thm:w-min}`.

## Formalization Notes

- `\label{prop:sol-min}` (iii) omits `SatisfiesDisagSlater K f a`, which is required by
  `\label{prop:barrier}` (`isSlaterPoint_of_isScalarOpt_uMIN`).
- `\label{thm:w-min}` (i) claims that setting `α_j = 0` on active constraints (`f_j(xHat) = a_j`)
  yields `min_j α_j (a_j - f_j(xHat)) = α_j (a_j - f_j(xHat))` for `j ∈ J_>(xHat)`, which fails
  when active constraints exist (since the minimum is `0`). When an active constraint exists,
  choosing a positive weight on one strict-inequality index `jBar` (via `prop:slater-rest`) and
  `0` elsewhere makes `uMIN α (a - f x) = 0` identically on `disagFeasibleSet K f a`, so `xHat`
  is still a scalar maximizer.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology

/-! ### Definition and evaluation API -/

section LeontiefDef

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The Leontief utility function `u_MIN(y) = min_j (α_j * y_j)` on `nonnegOrthant ι` and `⊥`
outside (`\eqref{eq:MIN}`). -/
noncomputable def uMIN (α : ι → ℝ) (y : ι → ℝ) : EReal :=
  @ite EReal (y ∈ nonnegOrthant ι) (Classical.propDecidable _)
    ((Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j) : ℝ) : EReal) ⊥

/-- Definitional equality for `uMIN`. -/
theorem uMIN_def (α : ι → ℝ) :
    uMIN α = fun y ↦
      @ite EReal (y ∈ nonnegOrthant ι) (Classical.propDecidable _)
        ((Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j) : ℝ) : EReal) ⊥ :=
  (rfl)

/-- Unconditional evaluation lemma for `uMIN`. -/
theorem uMIN_apply (α y : ι → ℝ) :
    uMIN α y =
      @ite EReal (y ∈ nonnegOrthant ι) (Classical.propDecidable _)
        ((Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j) : ℝ) : EReal) ⊥ :=
  (rfl)

/-- Evaluation of `uMIN` inside `nonnegOrthant ι`. -/
@[simp, grind =]
theorem uMIN_apply_of_mem {α y : ι → ℝ} (hy : y ∈ nonnegOrthant ι) :
    uMIN α y = ((Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j) : ℝ) : EReal) := by
  classical
  rw [uMIN_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hy h

/-- Evaluation of `uMIN` outside `nonnegOrthant ι`. -/
@[simp, grind =]
theorem uMIN_apply_of_notMem {α y : ι → ℝ} (hy : y ∉ nonnegOrthant ι) : uMIN α y = ⊥ := by
  classical
  rw [uMIN_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hy

/-- Real value of `uMIN` inside `nonnegOrthant ι`. -/
theorem uMIN_toReal_of_mem {α y : ι → ℝ} (hy : y ∈ nonnegOrthant ι) :
    (uMIN α y).toReal = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j) := by
  rw [uMIN_apply_of_mem hy, EReal.toReal_coe]

end LeontiefDef

/-! ### Domain, continuity, barrier, monotonicity, and concavity -/

section LeontiefProperties

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The Leontief utility function has effective domain `nonnegOrthant ι` and never takes `⊤`
(`\label{prop:list-min}` (i)). -/
theorem hasNonnegOrthantDom_uMIN (α : ι → ℝ) : HasNonnegOrthantDom (uMIN α) := by
  refine hasNonnegOrthantDom_iff.mpr ⟨fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ nonnegOrthant ι
    · rw [uMIN_apply_of_mem hy]; exact EReal.coe_ne_top _
    · rw [uMIN_apply_of_notMem hy]; exact ne_of_lt bot_lt_top
  · ext y
    rw [mem_effDom_iff]
    by_cases hy : y ∈ nonnegOrthant ι
    · rw [uMIN_apply_of_mem hy]
      exact iff_of_true (EReal.coe_ne_bot _) hy
    · rw [uMIN_apply_of_notMem hy]
      exact iff_of_false (fun h ↦ h rfl) hy

private lemma continuous_finset_inf' {α X : Type*} [TopologicalSpace X]
    {s : Finset α} (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.inf' hs (fun a ↦ f a x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcont : Continuous (fun x ↦ (f a x) ⊓ (s.inf' hs fun b ↦ f b x)) :=
      (hf a (Finset.mem_cons_self a s)).min
        (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))
    have heq : (fun x ↦ (Finset.cons a s ha).inf' _ (fun b ↦ f b x)) =
        (fun x ↦ (f a x) ⊓ (s.inf' hs fun b ↦ f b x)) :=
      funext fun x ↦ Finset.inf'_cons hs _
    rw [heq]
    exact hcont

/-- The Leontief utility function is continuous on its domain (`\label{prop:list-min}` (ii)). -/
theorem continuousOnDom_uMIN (α : ι → ℝ) : ContinuousOnDom (uMIN α) := by
  rw [continuousOnDom_def, (hasNonnegOrthantDom_iff.mp (hasNonnegOrthantDom_uMIN α)).2]
  have hcont : Continuous (fun y : ι → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j)) :=
    continuous_finset_inf' Finset.univ_nonempty (fun j (y : ι → ℝ) ↦ α j * y j)
      fun j _ ↦ continuous_const.mul (continuous_apply j)
  refine hcont.continuousOn.congr fun y hy ↦ ?_
  exact uMIN_toReal_of_mem hy

/-- For strictly positive weights `∀ j, 0 < α j`, `uMIN α` is a barrier utility with threshold `0`
(`\label{prop:list-min}` (iii)). -/
theorem isBarrierUtility_uMIN {α : ι → ℝ} (hα : ∀ j, 0 < α j) :
    IsBarrierUtility (uMIN α) 0 := by
  refine isBarrierUtility_iff.mpr ⟨hasNonnegOrthantDom_uMIN α, ?_, ?_⟩
  · intro y ⟨hy_nn, hy_npos⟩
    rw [uMIN_apply_of_mem hy_nn]
    have hex0 : ∃ j₀, y j₀ = 0 := by
      by_contra hall
      push Not at hall
      exact hy_npos (mem_posOrthant_iff.mpr fun j ↦
        lt_of_le_of_ne (mem_nonnegOrthant_iff.mp hy_nn j) (Ne.symm (hall j)))
    obtain ⟨j₀, hj₀⟩ := hex0
    have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j) = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
        mul_nonneg (hα j).le (mem_nonnegOrthant_iff.mp hy_nn j))
      calc Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j)
          ≤ α j₀ * y j₀ := Finset.inf'_le _ (Finset.mem_univ j₀)
        _ = 0 := by rw [hj₀, mul_zero]
    rw [hinf_eq, EReal.coe_zero]
  · intro y hy_pos
    rw [uMIN_apply_of_mem (posOrthant_subset_nonnegOrthant ι hy_pos), EReal.coe_lt_coe_iff,
      Finset.lt_inf'_iff]
    intro j _
    exact mul_pos (hα j) (mem_posOrthant_iff.mp hy_pos j)

/-- For nonnegative weights `∀ j, 0 ≤ α j`, `uMIN α` is monotone on `nonnegOrthant ι`
(`\label{prop: min mono1}` (i)). -/
theorem isUtilityMonoOn_uMIN {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) :
    IsUtilityMonoOn (uMIN α) (nonnegOrthant ι) := by
  rw [isUtilityMonoOn_iff]
  intro y hy δ hδ hyd
  rw [uMIN_apply_of_mem hy, uMIN_apply_of_mem hyd, EReal.coe_le_coe_iff]
  refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
  calc Finset.univ.inf' Finset.univ_nonempty (fun k ↦ α k * y k)
      ≤ α j * y j := Finset.inf'_le _ (Finset.mem_univ j)
    _ ≤ α j * (y j + δ j) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mem_nonnegOrthant_iff.mp hδ j)) (hα j)

/-- For strictly positive weights `∀ j, 0 < α j`, `uMIN α` is weakly strictly monotone on
`nonnegOrthant ι` (`\label{prop: min mono1}` (ii)). -/
theorem isUtilityWeaklyStrictMonoOn_uMIN {α : ι → ℝ} (hα : ∀ j, 0 < α j) :
    IsUtilityWeaklyStrictMonoOn (uMIN α) (nonnegOrthant ι) := by
  rw [isUtilityWeaklyStrictMonoOn_iff]
  intro y hy δ hδ hyd
  rw [uMIN_apply_of_mem hy, uMIN_apply_of_mem hyd, EReal.coe_lt_coe_iff]
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ α j * (y + δ) j)
  rw [hj₀]
  simp only [Pi.add_apply]
  calc Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j)
      ≤ α j₀ * y j₀ := Finset.inf'_le _ (Finset.mem_univ j₀)
    _ < α j₀ * (y j₀ + δ j₀) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mem_posOrthant_iff.mp hδ j₀)) (hα j₀)

/-- The Leontief utility function `uMIN α` is concave (Section 3.2, concavity proposition). -/
theorem isConcaveUtility_uMIN (α : ι → ℝ) : IsConcaveUtility (uMIN α) := by
  have hdom := hasNonnegOrthantDom_uMIN α
  refine isConcaveUtility_iff.mpr ⟨(hasNonnegOrthantDom_iff.mp hdom).1, ?_⟩
  rw [(hasNonnegOrthantDom_iff.mp hdom).2]
  refine ⟨convex_nonnegOrthant ι, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  have hcomb : c₁ • x + c₂ • y ∈ nonnegOrthant ι := convex_nonnegOrthant ι hx hy hc₁ hc₂ hsum
  dsimp only
  rw [uMIN_toReal_of_mem hx, uMIN_toReal_of_mem hy, uMIN_toReal_of_mem hcomb]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ α j * (c₁ • x + c₂ • y) j)
  rw [hj₀]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * x j) ≤ α j₀ * x j₀ :=
    Finset.inf'_le _ (Finset.mem_univ j₀)
  have h2 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j) ≤ α j₀ * y j₀ :=
    Finset.inf'_le _ (Finset.mem_univ j₀)
  nlinarith

end LeontiefProperties

/-! ### Solvability, Pareto recovery, and inverse scalarization -/

section LeontiefScalarization

variable {E ι : Type*} [Fintype ι] [Nonempty ι]

/-- Under closedness of `K`, continuity of `f · j` on `K`, and nonemptiness and boundedness of
`disagFeasibleSet K f a`, the Leontief scalarized problem admits a solution
(`\label{prop:sol-min}` (i)). -/
theorem exists_isScalarOpt_uMIN [NormedAddCommGroup E] [ProperSpace E] {K : Set E}
    {f : E → ι → ℝ} {a α : ι → ℝ} (hK : IsClosed K)
    (hf : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hbdd : Bornology.IsBounded (disagFeasibleSet K f a))
    (hne : (disagFeasibleSet K f a).Nonempty) :
    ∃ xStar : E, IsScalarOpt K (scalarObj (uMIN α) a f) xStar :=
  exists_isScalarOpt hK hf hbdd hne (hasNonnegOrthantDom_uMIN α) (continuousOnDom_uMIN α)

/-- Solutions of the Leontief scalarized problem belong to `disagFeasibleSet K f a` when
`disagFeasibleSet K f a` is nonempty (`\label{prop:sol-min}` (ii)). -/
theorem mem_disagFeasibleSet_of_isScalarOpt_uMIN {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uMIN α) a f) xStar) :
    xStar ∈ disagFeasibleSet K f a :=
  mem_disagFeasibleSet_of_isScalarOpt (hasNonnegOrthantDom_uMIN α) hne hopt

/-- Under `∀ j, 0 < α j` and `SatisfiesDisagSlater K f a`, every solution of the Leontief
scalarized problem is a Slater point (`\label{prop:sol-min}` (iii)). -/
theorem isSlaterPoint_of_isScalarOpt_uMIN {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    (hα : ∀ j, 0 < α j) (hsl : SatisfiesDisagSlater K f a) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uMIN α) a f) xStar) :
    IsSlaterPoint K f a xStar :=
  isSlaterPoint_of_isScalarOpt_of_isBarrier (isBarrierUtility_uMIN hα) hsl hopt

/-- Under `∀ j, 0 < α j`, every solution of the Leontief scalarized problem is weakly Pareto
optimal (Section 3.2, weak Pareto proposition). -/
theorem isWeaklyEfficient_of_isScalarOpt_uMIN {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    (hα : ∀ j, 0 < α j) (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uMIN α) a f) xStar) :
    Multiobjective.IsWeaklyEfficient K f xStar :=
  isWeaklyEfficient_of_isScalarOpt (hasNonnegOrthantDom_uMIN α)
    (isUtilityWeaklyStrictMonoOn_uMIN hα) hne hopt

/-- Every weakly Pareto optimal Slater point `xHat` solves the Leontief scalarized problem for
strictly positive weights `α j = 1 / (a j - f xHat j)` (`\label{thm:w-min}` (ii)). -/
theorem exists_pos_weights_isScalarOpt_uMIN_of_isWeaklyEfficient {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} {xHat : E} (hsl : IsSlaterPoint K f a xHat)
    (hw : Multiobjective.IsWeaklyEfficient K f xHat) :
    ∃ α : ι → ℝ, (∀ j, 0 < α j) ∧ IsScalarOpt K (scalarObj (uMIN α) a f) xHat := by
  obtain ⟨hxHatK, hxHat_lt⟩ := isSlaterPoint_iff.mp hsl
  let α : ι → ℝ := fun j ↦ 1 / (a j - f xHat j)
  have hα : ∀ j, 0 < α j := fun j ↦ div_pos one_pos (sub_pos.mpr (hxHat_lt j))
  refine ⟨α, hα, isScalarOpt_iff.mpr ⟨hxHatK, fun x hxK ↦ ?_⟩⟩
  by_cases hx_nn : a - f x ∈ nonnegOrthant ι
  · have hxHat_nn : a - f xHat ∈ nonnegOrthant ι :=
      posOrthant_subset_nonnegOrthant ι (isSlaterPoint_iff_posOrthant.mp hsl).2
    have hval_hat : Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ α j * (a j - f xHat j)) = 1 := by
      have hconst : ∀ j : ι, α j * (a j - f xHat j) = 1 := fun j ↦ by
        dsimp [α]
        rw [one_div, inv_mul_cancel₀ (sub_pos.mpr (hxHat_lt j)).ne']
      simp_rw [hconst]
      exact Finset.inf'_const Finset.univ_nonempty 1
    simp only [scalarObj_apply]
    rw [uMIN_apply_of_mem hx_nn, uMIN_apply_of_mem hxHat_nn]
    simp only [Pi.sub_apply]
    rw [hval_hat, EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hlt_all : ∀ j : ι, 1 < α j * (a j - f x j) := fun j ↦
      lt_of_lt_of_le hlt (Finset.inf'_le _ (Finset.mem_univ j))
    have hdom : Multiobjective.StronglyDominates (f x) (f xHat) :=
      Multiobjective.stronglyDominates_iff.mpr fun j ↦ by
        have hpos : 0 < a j - f xHat j := sub_pos.mpr (hxHat_lt j)
        have hmul := hlt_all j
        dsimp [α] at hmul
        rw [one_div, inv_mul_eq_div, one_lt_div hpos] at hmul
        linarith
    exact hw.not_stronglyDominates hxK hdom
  · simp only [scalarObj_apply, uMIN_apply_of_notMem hx_nn, bot_le]

/-- Under `SatisfiesDisagSlater K f a`, every feasible Pareto optimal point `xHat` solves the
Leontief scalarized problem for nonnegative, not all zero, weights `α` (`\label{thm:w-min}` (i)).
-/
theorem exists_nonneg_weights_isScalarOpt_uMIN_of_isEfficient {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} {xHat : E} (hsl : SatisfiesDisagSlater K f a)
    (hxHat_feas : xHat ∈ disagFeasibleSet K f a) (heff : Multiobjective.IsEfficient K f xHat) :
    ∃ α : ι → ℝ,
      (∀ j, 0 ≤ α j) ∧ (∃ jBar, 0 < α jBar) ∧ IsScalarOpt K (scalarObj (uMIN α) a f) xHat := by
  classical
  by_cases hsl_pt : IsSlaterPoint K f a xHat
  · obtain ⟨α, hα, hopt⟩ :=
      exists_pos_weights_isScalarOpt_uMIN_of_isWeaklyEfficient hsl_pt heff.isWeaklyEfficient
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact ⟨α, fun j ↦ (hα j).le, ⟨j₀, hα j₀⟩, hopt⟩
  · obtain ⟨hxHatK, hxHat_le⟩ := mem_disagFeasibleSet_iff.mp hxHat_feas
    have hj₀_ex : ∃ j₀ : ι, f xHat j₀ = a j₀ := by
      by_contra hall
      push Not at hall
      exact hsl_pt (isSlaterPoint_iff.mpr ⟨hxHatK, fun j ↦
        lt_of_le_of_ne (hxHat_le j) (hall j)⟩)
    obtain ⟨j₀, hj₀⟩ := hj₀_ex
    obtain ⟨jBar, hjBar⟩ :=
      exists_lt_of_isWeaklyEfficient_of_slater hsl hxHat_feas heff.isWeaklyEfficient
    have hj_ne : j₀ ≠ jBar := fun h ↦ by
      rw [h] at hj₀
      linarith
    let α : ι → ℝ := fun j ↦ if j = jBar then 1 else 0
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
      dsimp [α]
      split_ifs <;> norm_num
    refine ⟨α, hα_nn, ⟨jBar, by simp [α]⟩, isScalarOpt_iff.mpr ⟨hxHatK, fun x hxK ↦ ?_⟩⟩
    have hval_zero : ∀ y ∈ nonnegOrthant ι, uMIN α y = (0 : EReal) := fun y hy ↦ by
      rw [uMIN_apply_of_mem hy]
      have hinf0 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j) = 0 := by
        refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
          mul_nonneg (hα_nn j) (mem_nonnegOrthant_iff.mp hy j))
        calc Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * y j)
            ≤ α j₀ * y j₀ := Finset.inf'_le _ (Finset.mem_univ j₀)
          _ = 0 := by simp [α, hj_ne]
      rw [hinf0, EReal.coe_zero]
    have hxHat_nn : a - f xHat ∈ nonnegOrthant ι :=
      (mem_disagFeasibleSet_iff_nonnegOrthant.mp hxHat_feas).2
    simp only [scalarObj_apply]
    rw [hval_zero _ hxHat_nn]
    by_cases hx_nn : a - f x ∈ nonnegOrthant ι
    · rw [hval_zero _ hx_nn]
    · rw [uMIN_apply_of_notMem hx_nn]
      exact bot_le

end LeontiefScalarization

end Papers.arxiv_2401_13831
