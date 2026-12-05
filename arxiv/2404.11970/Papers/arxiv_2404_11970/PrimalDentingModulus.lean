module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Gothwal, "More on the (uniform)
   Mazur intersection property", arXiv:2404.11970, https://arxiv.org/abs/2404.11970, DOI:
   https://doi.org/10.4064/sm231207-19-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.MazurIntersection.Characterizations
public import PaperLib.Analysis.NormedSpace.MazurIntersection.ModulusConvexity
public import PaperLib.Analysis.NormedSpace.MazurIntersection.Properties
public import PaperLib.Analysis.NormedSpace.MazurIntersection.Slices

import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Convex.Uniform.Modulus
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Preliminaries and Modulus of Denting Points (`arXiv:2404.11970`, Section 2)

This module formalizes Section 2 (Notations and Preliminaries) and Section 2.1 (Modulus of
Denting Point) of Deepak Gothwal, *More on the (Uniform) Mazur Intersection Property*
(`arXiv:2404.11970`).

## Main declarations

* `Papers.arxiv_2404_11970.hasMazurIntersectionProperty_iff_weakStarSemidenting` and
  `Papers.arxiv_2404_11970.hasUniformMazurIntersectionProperty_iff_uniformlyWeakStarSemidenting`:
  Chen–Lin and Bandyopadhyay–Ganesh–Gothwal weak-star semidenting characterizations of MIP and
  UMIP.
* `Papers.arxiv_2404_11970.uniformConvexSpace_iff_forall_pos_sphereModulusOfConvexity`:
  equivalence between `UniformConvexSpace E` and strict positivity of the unit-sphere modulus
  of convexity on `(0, ∞)` in all dimensions.
* `Papers.arxiv_2404_11970.primalDentingModulusAtVec`,
  `Papers.arxiv_2404_11970.primalDentingModulusAt`,
  `Papers.arxiv_2404_11970.primalDentingModulus`,
  `Papers.arxiv_2404_11970.IsUniformlyDenting`: Dutta–Lin primal moduli $s(x, f, t)$, $d(x, t)$,
  $d(t)$ and uniform denting.
* `Papers.arxiv_2404_11970.diam_unitBallSlice_lt_of_primalDentingModulusAtVec_pos`,
  `Papers.arxiv_2404_11970.le_primalDentingModulusAtVec_of_diam_unitBallSlice_lt`,
  `Papers.arxiv_2404_11970.isDentingPoint_iff_forall_primalDentingModulusAt_pos`,
  `Papers.arxiv_2404_11970.primalDentingModulus_eq_sInf_of_dense`: primal slice-diameter bounds,
  denting-point characterization, and unit-sphere density formula.

## Source correspondence

- `main.tex`, Section 2 (`\label{thm0}`, lines 146–166):
  `hasMazurIntersectionProperty_iff_weakStarSemidenting`,
  `hasUniformMazurIntersectionProperty_iff_uniformlyWeakStarSemidenting`,
  `uniformConvexSpace_iff_forall_pos_sphereModulusOfConvexity`.
- Section 2.1 (lines 172–188): `primalDentingModulusAtVec`, `primalDentingModulusAt`,
  `primalDentingModulus`, `IsUniformlyDenting`,
  `primalDentingModulusAtVec_nonneg_of_mem_unitSupportSet`, `primalDentingModulusAt_nonneg`.
- `\label{lem1}` (lines 190–195): `diam_unitBallSlice_lt_of_primalDentingModulusAtVec_pos`.
- `\label{lem0}` (lines 238–243): `le_primalDentingModulusAtVec_of_diam_unitBallSlice_lt`.
- `\label{thm1}` (lines 265–267): `isDentingPoint_iff_forall_primalDentingModulusAt_pos`.
- `\label{prp2}` (lines 285–290): `primalDentingModulus_eq_sInf_of_dense`.

## Formalization Notes

None for Section 2. Under Lean's totalized `Real.sInf ∅ = 0`, `le_primalDentingModulusAtVec_*`,
`isDentingPoint_iff_forall_primalDentingModulusAt_pos`, and monotonicity make the paper's tacit
`2 ≤ Module.rank ℝ E` assumption (needed for `ker f` to contain vectors of norm `t / 4`) explicit.
-/

public section

noncomputable section

open Metric Set Bornology NormedSpace

namespace Papers.arxiv_2404_11970

/-! ### Section 2: Preliminaries and Modulus of Convexity -/

section Preliminaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chen–Lin characterization of the Mazur intersection property: a real normed space `E` has the
MIP if and only if every unit functional `f ∈ S(E*)` is a weak-star semidenting point of the dual
closed unit ball (generalizing the Banach-space statement). -/
theorem hasMazurIntersectionProperty_iff_weakStarSemidenting :
    HasMazurIntersectionProperty E ↔
      ∀ f : StrongDual ℝ E, ‖f‖ = 1 → IsWeakStarSemidentingPoint f :=
  hasMazurIntersectionProperty_iff_forall_isWeakStarSemidentingPoint

/-- Bandyopadhyay–Ganesh–Gothwal characterization of the uniform Mazur intersection property: `E`
has the UMIP if and only if `B(E*)` is uniformly weak-star semidenting (generalizing the
Banach-space statement). -/
theorem hasUniformMazurIntersectionProperty_iff_uniformlyWeakStarSemidenting :
    HasUniformMazurIntersectionProperty E ↔ IsUniformlyWeakStarSemidenting E :=
  hasUniformMazurIntersectionProperty_iff_isUniformlyWeakStarSemidenting

private theorem uniformConvexSpace_of_not_two_le_rank
    (hnot : ¬ 2 ≤ Module.rank ℝ E) : UniformConvexSpace E := by
  by_cases hss : Subsingleton E
  · refine ⟨fun ε hε ↦ ⟨1, zero_lt_one, fun x _ y _ hxy ↦ ?_⟩⟩
    rw [Subsingleton.elim x y, sub_self, norm_zero] at hxy
    linarith
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hss
    obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
    have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu
    have hspan : ∀ x : E, ∃ a : ℝ, x = a • u := fun x ↦ by
      by_contra! hnot_mem
      have hli : LinearIndependent ℝ ![u, x] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero] at hc
        have hc1 : c 1 = 0 := by
          by_contra hc1_ne
          refine hnot_mem (-(c 1)⁻¹ * c 0) ?_
          calc x = (c 1)⁻¹ • (c 0 • u + c 1 • x) + (-(c 1)⁻¹ * c 0) • u := by
                rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc1_ne, one_smul]
                module
            _ = (-(c 1)⁻¹ * c 0) • u := by rw [hc, smul_zero, zero_add]
        rw [hc1, zero_smul, add_zero] at hc
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hu_ne
        fin_cases i <;> assumption
      exact hnot (by simpa using hli.cardinal_lift_le_rank)
    refine ⟨fun ε hε ↦ ⟨min (ε / 2) 1, lt_min (half_pos hε) zero_lt_one, fun x hx y hy hxy ↦ ?_⟩⟩
    obtain ⟨a, rfl⟩ := hspan x
    obtain ⟨b, rfl⟩ := hspan y
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one] at hx hy
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one] at hxy
    rw [← add_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]
    have hsum_abs : |a + b| + |a - b| = 2 * max |a| |b| := by
      rcases le_total a b with hab | hab <;> rcases le_total (-b) a with hnba | hnba <;>
        rcases abs_cases a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
        rcases abs_cases b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
        rcases abs_cases (a + b) with ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ <;>
        rcases abs_cases (a - b) with ⟨hsub1, hsub2⟩ | ⟨hsub1, hsub2⟩ <;>
        rcases le_total |a| |b| with hm | hm <;>
        simp only [max_eq_right, max_eq_left, hm] <;> linarith
    have hle1 : |a + b| ≤ 2 - ε := by
      have hmax : max |a| |b| ≤ 1 := max_le hx.le hy.le
      linarith
    have hle2 : 2 - 2 * min (ε / 2) 1 ≥ 2 - ε := by linarith [min_le_left (ε / 2) 1]
    have hpos : 0 ≤ |a + b| := abs_nonneg _
    have : |a + b| ≤ 2 * (1 - min (ε / 2) 1) := by linarith
    linarith [min_le_left (ε / 2) 1, min_le_right (ε / 2) 1]

/-- A real normed space `E` is uniformly convex if and only if its unit-sphere modulus of
convexity `NormedSpace.sphereModulusOfConvexity E t` is strictly positive for all `t > 0`. -/
theorem uniformConvexSpace_iff_forall_pos_sphereModulusOfConvexity :
    UniformConvexSpace E ↔ ∀ t : ℝ, 0 < t → 0 < sphereModulusOfConvexity E t := by
  constructor
  · intro _ t ht
    exact (TauCeti.modulusOfConvexity_pos E ht).trans_le
      (modulusOfConvexity_le_sphereModulusOfConvexity t)
  · intro hpos
    by_cases hrank : 2 ≤ Module.rank ℝ E
    · rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
      intro t ht
      rw [← sphereModulusOfConvexity_eq_modulusOfConvexity hrank t]
      exact hpos t ht
    · exact uniformConvexSpace_of_not_two_le_rank hrank

end Preliminaries

/-! ### Section 2.1: Primal Denting Moduli Definitions and Basic Properties -/

section PrimalDefinitions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The primal directional denting modulus `s(x, f, t)`, defined as the infimum of `‖x + y‖ - 1`
over vectors `y ∈ ker f` with `t / 4 ≤ ‖y‖`. -/
def primalDentingModulusAtVec (x : E) (f : StrongDual ℝ E) (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ y : E, f y = 0 ∧ t / 4 ≤ ‖y‖ ∧ r = ‖x + y‖ - 1}

/-- Definitional unfolding of `primalDentingModulusAtVec`. -/
theorem primalDentingModulusAtVec_def (x : E) (f : StrongDual ℝ E) (t : ℝ) :
    primalDentingModulusAtVec x f t =
      sInf {r : ℝ | ∃ y : E, f y = 0 ∧ t / 4 ≤ ‖y‖ ∧ r = ‖x + y‖ - 1} := by
  rfl

/-- The primal denting modulus `d(x, t)` at `x : E`, defined as the supremum of
`primalDentingModulusAtVec x f t` over unit functionals `‖f‖ = 1`. -/
def primalDentingModulusAt (x : E) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = primalDentingModulusAtVec x f t}

/-- Definitional unfolding of `primalDentingModulusAt`. -/
theorem primalDentingModulusAt_def (x : E) (t : ℝ) :
    primalDentingModulusAt x t =
      sSup {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = primalDentingModulusAtVec x f t} := by
  rfl

/-- Negating the functional preserves `primalDentingModulusAtVec`. -/
@[simp]
theorem primalDentingModulusAtVec_neg (x : E) (f : StrongDual ℝ E) (t : ℝ) :
    primalDentingModulusAtVec x (-f) t = primalDentingModulusAtVec x f t := by
  simp only [primalDentingModulusAtVec_def, neg_apply, neg_eq_zero]

end PrimalDefinitions

section PrimalGlobalDefinitions

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The global primal denting modulus `d(t)` of `E` over unit vectors `‖x‖ = 1`. -/
def primalDentingModulus (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = primalDentingModulusAt x t}

/-- Definitional unfolding of `primalDentingModulus`. -/
theorem primalDentingModulus_def (t : ℝ) :
    primalDentingModulus E t =
      sInf {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = primalDentingModulusAt x t} := by
  rfl

/-- `E` is **uniformly denting** if `0 < primalDentingModulus E t` for all `0 < t < 2`. -/
def IsUniformlyDenting : Prop :=
  ∀ t : ℝ, 0 < t → t < 2 → 0 < primalDentingModulus E t

/-- Definitional unfolding of `IsUniformlyDenting`. -/
theorem isUniformlyDenting_def :
    IsUniformlyDenting E = (∀ t : ℝ, 0 < t → t < 2 → 0 < primalDentingModulus E t) := by
  rfl

end PrimalGlobalDefinitions

section PrimalHelpers

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma primalDentingModulusAtVec_bddBelow (x : E) (f : StrongDual ℝ E) (t : ℝ) :
    BddBelow {r : ℝ | ∃ y : E, f y = 0 ∧ t / 4 ≤ ‖y‖ ∧ r = ‖x + y‖ - 1} :=
  ⟨-1, fun _ ⟨y, _, _, hr⟩ ↦ by rw [hr]; linarith [norm_nonneg (x + y)]⟩

private lemma neg_one_le_primalDentingModulusAtVec (x : E) (f : StrongDual ℝ E) (t : ℝ) :
    -1 ≤ primalDentingModulusAtVec x f t := by
  rw [primalDentingModulusAtVec_def]
  set S : Set ℝ := {r : ℝ | ∃ y : E, f y = 0 ∧ t / 4 ≤ ‖y‖ ∧ r = ‖x + y‖ - 1}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sInf_empty]; norm_num
  · exact le_csInf hS fun _ ⟨y, _, _, hr⟩ ↦ by rw [hr]; linarith [norm_nonneg (x + y)]

private lemma primalDentingModulusAtVec_le_max_norm (x : E) (f : StrongDual ℝ E) (t : ℝ) :
    primalDentingModulusAtVec x f t ≤ max (‖x‖ + max (t / 4) 0 - 1) 0 := by
  rw [primalDentingModulusAtVec_def]
  set S : Set ℝ := {r : ℝ | ∃ y : E, f y = 0 ∧ t / 4 ≤ ‖y‖ ∧ r = ‖x + y‖ - 1}
  rcases S.eq_empty_or_nonempty with hS | ⟨_, y₀, hfy₀, hy₀n, rfl⟩
  · rw [hS, Real.sInf_empty]; exact le_max_right _ _
  · by_cases ht : t ≤ 0
    · refine (csInf_le (primalDentingModulusAtVec_bddBelow x f t)
        ⟨0, map_zero f, by rw [norm_zero]; linarith, rfl⟩).trans ?_
      rw [add_zero]
      exact (show ‖x‖ - 1 ≤ ‖x‖ + max (t / 4) 0 - 1 by linarith [le_max_right (t / 4) 0]).trans
        (le_max_left _ _)
    · push Not at ht
      have hy₀_pos : 0 < ‖y₀‖ := lt_of_lt_of_le (by positivity) hy₀n
      set y : E := ((t / 4) / ‖y₀‖) • y₀
      have hyn : ‖y‖ = t / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy₀_pos.ne']
      refine (csInf_le (primalDentingModulusAtVec_bddBelow x f t)
        ⟨y, by rw [map_smul, smul_eq_mul, hfy₀, mul_zero], hyn.ge, rfl⟩).trans ?_
      exact (show ‖x + y‖ - 1 ≤ ‖x‖ + max (t / 4) 0 - 1 by
        linarith [norm_add_le x y, hyn, le_max_left (t / 4) 0]).trans (le_max_left _ _)

private lemma primalDentingModulusAt_bddAbove (x : E) (t : ℝ) :
    BddAbove {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = primalDentingModulusAtVec x f t} :=
  ⟨max (‖x‖ + max (t / 4) 0 - 1) 0,
    fun _ ⟨f, _, hr⟩ ↦ hr ▸ primalDentingModulusAtVec_le_max_norm x f t⟩

private lemma neg_one_le_sSup_of_bddAbove {S : Set ℝ} (hbdd : BddAbove S)
    (hS : ∀ r ∈ S, -1 ≤ r) : -1 ≤ sSup S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · rw [Real.sSup_empty]; norm_num
  · exact (hS r hr).trans (le_csSup hbdd hr)

private lemma csInf_le_of_forall_ge (S : Set ℝ) {b x : ℝ} (hb : ∀ r ∈ S, b ≤ r) (hx : x ∈ S) :
    sInf S ≤ x := csInf_le ⟨b, hb⟩ hx

private lemma sSup_eq_zero_of_forall_zero (S : Set ℝ) (h : ∀ r ∈ S, r = 0) : sSup S = 0 :=
  le_antisymm (Real.sSup_le (fun r hr ↦ (h r hr).le) le_rfl)
    (Real.sSup_nonneg fun r hr ↦ (h r hr).ge)

private lemma sInf_eq_zero_of_forall_zero (S : Set ℝ) (h : ∀ r ∈ S, r = 0) : sInf S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact Real.sInf_empty
  · exact le_antisymm ((csInf_le ⟨0, fun s hs ↦ (h s hs).ge⟩ hr).trans_eq (h r hr))
      (Real.sInf_nonneg fun s hs ↦ (h s hs).ge)

/-- Upper bound `primalDentingModulusAtVec x f t ≤ t / 4` for `‖x‖ ≤ 1` and `0 ≤ t`. -/
theorem primalDentingModulusAtVec_le_div_four {x : E} (hx : ‖x‖ ≤ 1) (f : StrongDual ℝ E)
    {t : ℝ} (ht : 0 ≤ t) : primalDentingModulusAtVec x f t ≤ t / 4 :=
  (primalDentingModulusAtVec_le_max_norm x f t).trans
    (max_le (by linarith [le_max_left (t / 4) 0, max_eq_left (by positivity : 0 ≤ t / 4)])
      (by positivity))

/-- Upper bound `primalDentingModulusAt x t ≤ t / 4` for `‖x‖ ≤ 1` and `0 ≤ t`. -/
theorem primalDentingModulusAt_le_div_four {x : E} (hx : ‖x‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    primalDentingModulusAt x t ≤ t / 4 := by
  rw [primalDentingModulusAt_def]
  exact Real.sSup_le (fun _ ⟨f, _, hr⟩ ↦ hr ▸ primalDentingModulusAtVec_le_div_four hx f ht)
    (by positivity)

/-- Upper bound `primalDentingModulus E t ≤ t / 4` for `0 ≤ t`. -/
theorem primalDentingModulus_le_div_four {t : ℝ} (ht : 0 ≤ t) :
    primalDentingModulus E t ≤ t / 4 := by
  rw [primalDentingModulus_def]
  set S : Set ℝ := {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = primalDentingModulusAt x t}
  rcases S.eq_empty_or_nonempty with hS | ⟨_, x₀, hx₀, rfl⟩
  · rw [hS, Real.sInf_empty]; positivity
  · refine (csInf_le_of_forall_ge S (fun _ ⟨x, _, hr⟩ ↦ hr ▸ primalDentingModulusAt_def x t ▸
      neg_one_le_sSup_of_bddAbove (primalDentingModulusAt_bddAbove x t)
        fun _ ⟨f, _, hrf⟩ ↦ hrf ▸ neg_one_le_primalDentingModulusAtVec x f t)
      ⟨x₀, hx₀, rfl⟩).trans (primalDentingModulusAt_le_div_four hx₀.le ht)

/-- On a subsingleton space, `primalDentingModulusAtVec x f t = 0` for `0 < t`. -/
theorem primalDentingModulusAtVec_of_subsingleton [Subsingleton E] (x : E) (f : StrongDual ℝ E)
    {t : ℝ} (ht : 0 < t) : primalDentingModulusAtVec x f t = 0 := by
  rw [primalDentingModulusAtVec_def]
  exact sInf_eq_zero_of_forall_zero _ fun _ ⟨y, _, hy, _⟩ ↦ by
    rw [Subsingleton.elim y 0, norm_zero] at hy; linarith

@[simp]
theorem primalDentingModulusAt_of_subsingleton [Subsingleton E] (x : E) (t : ℝ) :
    primalDentingModulusAt x t = 0 := by
  rw [primalDentingModulusAt_def]
  exact sSup_eq_zero_of_forall_zero _ fun _ ⟨f, hf, _⟩ ↦ by
    have hf0 : f = 0 := by ext y; simp [Subsingleton.elim y 0]
    simp [hf0] at hf

@[simp]
theorem primalDentingModulus_of_subsingleton [Subsingleton E] (t : ℝ) :
    primalDentingModulus E t = 0 := by
  rw [primalDentingModulus_def]
  exact sInf_eq_zero_of_forall_zero _ fun _ ⟨x, hx, _⟩ ↦ by
    simp [Subsingleton.elim x 0] at hx

@[simp]
theorem not_isUniformlyDenting_of_subsingleton [Subsingleton E] : ¬ IsUniformlyDenting E :=
  fun h ↦ by simpa [isUniformlyDenting_def] using h 1 zero_lt_one one_lt_two

end PrimalHelpers

section PrimalNormedBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_norm_eq_one_lt_of_lt_one {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) : ∃ x : E, ‖x‖ = 1 ∧ α < f x := by
  obtain ⟨v, hv⟩ := f.exists_mul_norm_lt_re_apply hα0 (hf ▸ hα1)
  simp only [RCLike.re_to_real] at hv
  have hvne : v ≠ 0 := by rintro rfl; simp only [norm_zero, mul_zero, map_zero] at hv; linarith
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  · rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hvpos]; linarith

private lemma exists_strongDual_norm_eq_one [Nontrivial E] : ∃ f : StrongDual ℝ E, ‖f‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  obtain ⟨f, hf⟩ := unitSupportSet_nonempty hx
  exact ⟨f, (mem_unitSupportSet_iff.mp hf).1⟩

private lemma nontrivial_of_two_le_rank {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hrank : 2 ≤ Module.rank ℝ F) : Nontrivial F := by
  rw [nontrivial_iff_exists_ne 0]
  by_contra! hsub
  have hss : Subsingleton F := ⟨fun a b ↦ by rw [hsub a, hsub b]⟩
  have hrank0 : Module.rank ℝ F = 0 := by let _ := hss; exact rank_subsingleton' ℝ F
  rw [hrank0] at hrank; norm_num at hrank

private lemma two_le_rank_of_ne_zero_notMem_span {F : Type*} [AddCommGroup F] [Module ℝ F]
    {u v : F} (hu : u ≠ 0) (hv : v ∉ Submodule.span ℝ {u}) : 2 ≤ Module.rank ℝ F := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      refine hv (Submodule.mem_span_singleton.mpr ⟨-(c 1)⁻¹ * c 0, ?_⟩)
      calc (-(c 1)⁻¹ * c 0) • u = -(c 1)⁻¹ • (c 0 • u + c 1 • v) + v := by
            rw [smul_add, smul_smul, smul_smul, neg_mul, neg_mul, inv_mul_cancel₀ hc1_ne,
              neg_one_smul]; abel
        _ = v := by rw [hc, smul_zero, zero_add]
    rw [hc1, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hu
    fin_cases i <;> assumption
  simpa using hli.cardinal_lift_le_rank

private lemma exists_norm_one_ker_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hrank : 2 ≤ Module.rank ℝ F) (f : StrongDual ℝ F) : ∃ y : F, ‖y‖ = 1 ∧ f y = 0 := by
  have : Nontrivial F := nontrivial_of_two_le_rank hrank
  by_cases hf0 : f = 0
  · obtain ⟨y, hy⟩ := exists_norm_eq F zero_le_one
    exact ⟨y, hy, by simp [hf0]⟩
  · obtain ⟨u, hfu⟩ := ContinuousLinearMap.exists_ne_zero hf0
    have hu_ne : u ≠ 0 := fun h ↦ hfu (by simp [h])
    have hnot_top : ∃ w : F, w ∉ Submodule.span ℝ {u} := by
      by_contra! hall
      have hle1 : Module.rank ℝ F ≤ 1 :=
        (rank_top ℝ F).symm.trans_le <| (Submodule.rank_mono fun w _ ↦ hall w).trans <|
          (rank_span_le ({u} : Set F)).trans_eq (by simp)
      have h21 : (2 : Cardinal) ≤ 1 := hrank.trans hle1
      norm_num at h21
    obtain ⟨w, hw⟩ := hnot_top
    set z : F := w - (f w / f u) • u
    have hfz : f z = 0 := by
      simp only [z, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu, sub_self]
    have hzne : z ≠ 0 := fun hz ↦ hw <| Submodule.mem_span_singleton.mpr
      ⟨f w / f u, (sub_eq_zero.mp hz).symm⟩
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    refine ⟨‖z‖⁻¹ • z, ?_, by rw [map_smul, smul_eq_mul, hfz, mul_zero]⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']

/-- When `f ∈ unitSupportSet E x`, `0 ≤ primalDentingModulusAtVec x f t` for all `t : ℝ`. -/
theorem primalDentingModulusAtVec_nonneg_of_mem_unitSupportSet {x : E} {f : StrongDual ℝ E}
    (hf : f ∈ unitSupportSet E x) (t : ℝ) : 0 ≤ primalDentingModulusAtVec x f t := by
  rw [mem_unitSupportSet_iff] at hf
  rw [primalDentingModulusAtVec_def]
  refine Real.sInf_nonneg fun _ ⟨y, hfy, _, hr⟩ ↦ ?_
  have h1 : 1 ≤ ‖x + y‖ :=
    (by rw [map_add, hf.2, hfy, add_zero] : (1 : ℝ) = f (x + y)).trans_le <|
      (le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hf.1, one_mul]))
  linarith

/-- For a unit vector `x : E`, `primalDentingModulusAt x t` is nonnegative. -/
theorem primalDentingModulusAt_nonneg {x : E} (hx : ‖x‖ = 1) (t : ℝ) :
    0 ≤ primalDentingModulusAt x t := by
  obtain ⟨f₀, hf₀⟩ := unitSupportSet_nonempty hx
  have hf₀_nonneg := primalDentingModulusAtVec_nonneg_of_mem_unitSupportSet hf₀ t
  rw [mem_unitSupportSet_iff] at hf₀
  rw [primalDentingModulusAt_def]
  exact hf₀_nonneg.trans (le_csSup (primalDentingModulusAt_bddAbove x t) ⟨f₀, hf₀.1, rfl⟩)

/-- The global primal denting modulus `primalDentingModulus E t` is nonnegative. -/
theorem primalDentingModulus_nonneg (t : ℝ) : 0 ≤ primalDentingModulus E t := by
  rw [primalDentingModulus_def]
  exact Real.sInf_nonneg fun _ ⟨_, hx, hr⟩ ↦ hr ▸ primalDentingModulusAt_nonneg hx t

private lemma primalDentingModulusAtVec_eq_zero_of_not_two_le_rank (hnot : ¬ 2 ≤ Module.rank ℝ E)
    (x : E) {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {t : ℝ} (ht : 0 < t) :
    primalDentingModulusAtVec x f t = 0 := by
  obtain ⟨u, hfu⟩ := ContinuousLinearMap.exists_ne_zero (by intro h0; simp [h0] at hf : f ≠ 0)
  have hu_ne : u ≠ 0 := fun h ↦ hfu (by simp [h])
  rw [primalDentingModulusAtVec_def]
  refine sInf_eq_zero_of_forall_zero _ fun _ ⟨y, hfy, hyn, _⟩ ↦ False.elim ?_
  have hy_ne : y ≠ 0 := by rintro rfl; rw [norm_zero] at hyn; linarith
  have hy_not : y ∉ Submodule.span ℝ {u} := fun hy_mem ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_mem
    rw [map_smul, smul_eq_mul, mul_eq_zero] at hfy
    exact hy_ne (by simp [hfy.resolve_right hfu])
  exact hnot (two_le_rank_of_ne_zero_notMem_span hu_ne hy_not)

/-- When `Module.rank ℝ E ≤ 1`, `primalDentingModulusAtVec x f t = 0` for `‖f‖ = 1` and `0 < t`. -/
theorem primalDentingModulusAtVec_eq_zero_of_rank_le_one (hrank : Module.rank ℝ E ≤ 1) (x : E)
    {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {t : ℝ} (ht : 0 < t) :
    primalDentingModulusAtVec x f t = 0 :=
  primalDentingModulusAtVec_eq_zero_of_not_two_le_rank
    (fun h ↦ by have := h.trans hrank; norm_num at this) x hf ht

/-- When `Module.rank ℝ E ≤ 1`, `primalDentingModulusAt x t = 0` for `0 < t`. -/
theorem primalDentingModulusAt_eq_zero_of_rank_le_one (hrank : Module.rank ℝ E ≤ 1) (x : E)
    {t : ℝ} (ht : 0 < t) : primalDentingModulusAt x t = 0 := by
  rw [primalDentingModulusAt_def]
  exact sSup_eq_zero_of_forall_zero _ fun _ ⟨_, hf, hr⟩ ↦
    hr.trans (primalDentingModulusAtVec_eq_zero_of_rank_le_one hrank x hf ht)

/-- When `Module.rank ℝ E ≤ 1`, `primalDentingModulus E t = 0` for `0 < t`. -/
theorem primalDentingModulus_eq_zero_of_rank_le_one (hrank : Module.rank ℝ E ≤ 1) {t : ℝ}
    (ht : 0 < t) : primalDentingModulus E t = 0 := by
  rw [primalDentingModulus_def]
  exact sInf_eq_zero_of_forall_zero _ fun _ ⟨x, _, hr⟩ ↦
    hr.trans (primalDentingModulusAt_eq_zero_of_rank_le_one hrank x ht)

/-- Every uniformly denting real normed space has dimension at least `2`. -/
theorem two_le_rank_of_isUniformlyDenting (h : IsUniformlyDenting E) : 2 ≤ Module.rank ℝ E := by
  by_contra hnot
  have h0 : primalDentingModulus E 1 = 0 := by
    rw [primalDentingModulus_def]
    refine sInf_eq_zero_of_forall_zero _ fun _ ⟨x, _, hr⟩ ↦ hr.trans ?_
    rw [primalDentingModulusAt_def]
    exact sSup_eq_zero_of_forall_zero _ fun _ ⟨_, hf, hrf⟩ ↦
      hrf.trans (primalDentingModulusAtVec_eq_zero_of_not_two_le_rank hnot x hf zero_lt_one)
  rw [isUniformlyDenting_def] at h
  exact lt_irrefl 0 (h0 ▸ h 1 zero_lt_one one_lt_two)

/-- Monotonicity of `primalDentingModulusAtVec x f` when `2 ≤ Module.rank ℝ E`. -/
theorem primalDentingModulusAtVec_mono (hrank : 2 ≤ Module.rank ℝ E) (x : E)
    (f : StrongDual ℝ E) : Monotone (primalDentingModulusAtVec x f) := by
  intro t₁ t₂ ht
  obtain ⟨u, hu1, hfu⟩ := exists_norm_one_ker_eq_zero hrank f
  set c : ℝ := max (t₂ / 4) 0
  have hy_mem : ‖x + c • u‖ - 1 ∈
      {r : ℝ | ∃ y : E, f y = 0 ∧ t₂ / 4 ≤ ‖y‖ ∧ r = ‖x + y‖ - 1} :=
    ⟨c • u, by rw [map_smul, smul_eq_mul, hfu, mul_zero], by
      rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _), hu1, mul_one]
      exact le_max_left _ _, rfl⟩
  rw [primalDentingModulusAtVec_def, primalDentingModulusAtVec_def]
  exact csInf_le_csInf (primalDentingModulusAtVec_bddBelow x f t₁) ⟨_, hy_mem⟩
    fun _ ⟨y, hfy, hyn, hr⟩ ↦ ⟨y, hfy, (by linarith : t₁ / 4 ≤ t₂ / 4).trans hyn, hr⟩

/-- Monotonicity of `primalDentingModulusAt x` when `2 ≤ Module.rank ℝ E`. -/
theorem primalDentingModulusAt_mono (hrank : 2 ≤ Module.rank ℝ E) (x : E) :
    Monotone (primalDentingModulusAt x) := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
  intro t₁ t₂ ht
  rw [primalDentingModulusAt_def, primalDentingModulusAt_def]
  exact csSup_le ⟨_, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, hr⟩ ↦ hr ▸
    (primalDentingModulusAtVec_mono hrank x f ht).trans
      (le_csSup (primalDentingModulusAt_bddAbove x t₂) ⟨f, hf, rfl⟩)

/-- Monotonicity of `primalDentingModulus E` when `2 ≤ Module.rank ℝ E`. -/
theorem primalDentingModulus_mono (hrank : 2 ≤ Module.rank ℝ E) :
    Monotone (primalDentingModulus E) := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq E zero_le_one
  intro t₁ t₂ ht
  rw [primalDentingModulus_def, primalDentingModulus_def]
  refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le_of_forall_ge {r : ℝ | ∃ z : E, ‖z‖ = 1 ∧ r = primalDentingModulusAt z t₁}
    (fun _ ⟨_, hz, hrz⟩ ↦ hrz ▸ primalDentingModulusAt_nonneg hz t₁) ⟨x, hx, rfl⟩).trans
    (primalDentingModulusAt_mono hrank x ht)

end PrimalNormedBounds

/-! ### Section 2.1: Main Lemmas, Denting Characterization, and Density Formula -/

section PrimalTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Dutta–Lin primal slice diameter bound.** If `‖x‖ = 1`, `‖f‖ = 1`, `0 < t < 2`, `0 < f x`,
and `0 < primalDentingModulusAtVec x f t`, then `primalDentingModulusAtVec x f t ≤ t / 4`,
`1 - t / 4 ≤ f x`, and `unitBallSlice E f (f x * (1 - primalDentingModulusAtVec x f t))` has
diameter strictly less than `2 * t`. -/
theorem diam_unitBallSlice_lt_of_primalDentingModulusAtVec_pos
    {x : E} {f : StrongDual ℝ E} {t : ℝ} (hx : ‖x‖ = 1) (hf : ‖f‖ = 1)
    (ht0 : 0 < t) (ht2 : t < 2) (hfx : 0 < f x) (hs : 0 < primalDentingModulusAtVec x f t) :
    primalDentingModulusAtVec x f t ≤ t / 4 ∧
      1 - t / 4 ≤ f x ∧
      diam (unitBallSlice E f (f x * (1 - primalDentingModulusAtVec x f t))) < 2 * t := by
  set s : ℝ := primalDentingModulusAtVec x f t
  have hs_le : s ≤ t / 4 := primalDentingModulusAtVec_le_div_four hx.le f ht0.le
  have h1t : 0 < 1 - t / 4 := by linarith
  have hfx_ge : 1 - t / 4 ≤ f x := by
    by_contra! hfx_lt
    obtain ⟨v, hv1, hfv⟩ := exists_norm_eq_one_lt_of_lt_one hf (div_nonneg hfx.le h1t.le)
      ((div_lt_one h1t).mpr hfx_lt)
    have hfv_pos : 0 < f v := (div_pos hfx h1t).trans hfv
    set c : ℝ := f x / f v
    have hc_pos : 0 < c := div_pos hfx hfv_pos
    have hc_lt : c < 1 - t / 4 := by
      rw [div_lt_iff₀ hfv_pos]; linarith [(div_lt_iff₀ h1t).mp hfv]
    set y_ker : E := c • v - x
    have hfy_ker : f y_ker = 0 := by
      simp only [y_ker, c, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv_pos.ne', sub_self]
    have hyn_ker : t / 4 ≤ ‖y_ker‖ := by
      have htri := norm_sub_norm_le x (c • v)
      rw [norm_sub_rev, hx, norm_smul, Real.norm_of_nonneg hc_pos.le, hv1, mul_one] at htri
      dsimp only [y_ker]; linarith
    have hadd : x + y_ker = c • v := by dsimp only [y_ker]; abel
    have hle := csInf_le (primalDentingModulusAtVec_bddBelow x f t) ⟨y_ker, hfy_ker, hyn_ker, rfl⟩
    rw [← primalDentingModulusAtVec_def, hadd, norm_smul, Real.norm_of_nonneg hc_pos.le, hv1,
      mul_one] at hle
    linarith
  refine ⟨hs_le, hfx_ge, ?_⟩
  set r₀ : ℝ := (t / 2) / (1 - t / 4)
  have hr₀_ge : t / 2 ≤ r₀ := (le_div_iff₀ h1t).mpr (by nlinarith)
  have hr₀_lt : r₀ < t := (div_lt_iff₀ h1t).mpr (by nlinarith)
  have hdist : ∀ y ∈ unitBallSlice E f (f x * (1 - s)), ‖y - x‖ ≤ r₀ := by
    intro y hy
    rw [mem_unitBallSlice_iff] at hy
    have hnot_ker : ∀ z : E, f z = 0 → ‖x + z‖ - 1 < s → ‖z‖ < t / 4 := fun z hfz hlt ↦ by
      by_contra! hge
      dsimp only [s] at hlt
      rw [primalDentingModulusAtVec_def] at hlt
      exact hlt.not_ge (csInf_le (primalDentingModulusAtVec_bddBelow x f t) ⟨z, hfz, hge, rfl⟩)
    rcases le_or_gt (f y) (f x) with hfy_le | hfy_gt
    · set z : E := y - (f y / f x) • x
      have hfz : f z = 0 := by
        simp only [z, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfx.ne', sub_self]
      have hnonneg : 0 ≤ 1 - f y / f x := sub_nonneg.mpr ((div_le_one hfx).mpr hfy_le)
      have hlt_s : 1 - f y / f x < s := by linarith [(lt_div_iff₀' hfx).mpr hy.2]
      have hxz : x + z = y + (1 - f y / f x) • x := by dsimp only [z]; module
      have hxz_lt : ‖x + z‖ - 1 < s := by
        have htri := norm_add_le y ((1 - f y / f x) • x)
        rw [← hxz, norm_smul, Real.norm_of_nonneg hnonneg, hx, mul_one] at htri
        linarith [hy.1]
      have hz_lt : ‖z‖ < t / 4 := hnot_ker z hfz hxz_lt
      have hyx_eq : y - x = z - (1 - f y / f x) • x := by dsimp only [z]; module
      have htri := norm_sub_le z ((1 - f y / f x) • x)
      rw [← hyx_eq, norm_smul, Real.norm_of_nonneg hnonneg, hx, mul_one] at htri
      exact (by linarith : ‖y - x‖ ≤ t / 2).trans hr₀_ge
    · have hfy1 : f y ≤ 1 :=
        (le_abs_self _).trans ((f.le_opNorm y).trans (by rw [hf, one_mul]; exact hy.1))
      set z₁ : E := (f x) • y - (f y) • x
      have hfz₁ : f z₁ = 0 := by simp only [z₁, map_sub, map_smul, smul_eq_mul]; ring
      have hxz₁ : x + z₁ = (f x) • y + (1 - f y) • x := by dsimp only [z₁]; module
      have hxz₁_lt : ‖x + z₁‖ - 1 < s := by
        have htri := norm_add_le ((f x) • y) ((1 - f y) • x)
        rw [← hxz₁, norm_smul, norm_smul, Real.norm_of_nonneg hfx.le,
          Real.norm_of_nonneg (by linarith), hx, mul_one] at htri
        nlinarith [hy.1]
      have hz₁_lt : ‖z₁‖ < t / 4 := hnot_ker z₁ hfz₁ hxz₁_lt
      have hsmul : (f x) • (y - x) = z₁ + (f y - f x) • x := by dsimp only [z₁]; module
      have htri := norm_add_le z₁ ((f y - f x) • x)
      rw [← hsmul, norm_smul, norm_smul, Real.norm_of_nonneg hfx.le,
        Real.norm_of_nonneg (by linarith), hx, mul_one] at htri
      exact (le_div_iff₀ h1t).mpr (by nlinarith [norm_nonneg (y - x)])
  refine (diam_le_of_forall_dist_le (by positivity : 0 ≤ 2 * r₀) fun y₁ hy₁ y₂ hy₂ ↦ ?_).trans_lt
    (by linarith)
  rw [dist_eq_norm, show y₁ - y₂ = (y₁ - x) + (x - y₂) by abel]
  exact (norm_add_le _ _).trans
    (by rw [norm_sub_rev x y₂]; linarith [hdist y₁ hy₁, hdist y₂ hy₂])

/-- **Dutta–Lin primal slice lower bound on directional modulus.** In dimension at least `2`, if
`0 < α`, `x ∈ unitBallSlice E f α`, and `diam (unitBallSlice E f α) < t / 5`, then
`0 < min ((f x - α) / α) (t / 20) ≤ primalDentingModulusAtVec x f t`. -/
theorem le_primalDentingModulusAtVec_of_diam_unitBallSlice_lt (hrank : 2 ≤ Module.rank ℝ E)
    {x : E} {f : StrongDual ℝ E} {α t : ℝ} (hα0 : 0 < α) (hxS : x ∈ unitBallSlice E f α)
    (hdiam : diam (unitBallSlice E f α) < t / 5) :
    0 < min ((f x - α) / α) (t / 20) ∧
      min ((f x - α) / α) (t / 20) ≤ primalDentingModulusAtVec x f t := by
  have ht0 : 0 < t := by linarith [diam_nonneg (s := unitBallSlice E f α)]
  have hfx_gt : α < f x := (mem_unitBallSlice_iff.mp hxS).2
  refine ⟨lt_min (div_pos (sub_pos.mpr hfx_gt) hα0) (by positivity), ?_⟩
  obtain ⟨u, hu1, hfu⟩ := exists_norm_one_ker_eq_zero hrank f
  have hne : {r : ℝ | ∃ y : E, f y = 0 ∧ t / 4 ≤ ‖y‖ ∧ r = ‖x + y‖ - 1}.Nonempty :=
    ⟨_, (t / 4) • u, by rw [map_smul, smul_eq_mul, hfu, mul_zero],
      by rw [norm_smul, Real.norm_of_nonneg (by positivity), hu1, mul_one], rfl⟩
  rw [primalDentingModulusAtVec_def]
  refine le_csInf hne fun _ ⟨y, hfy, hyn, hr⟩ ↦ hr ▸ ?_
  set β : ℝ := min ((f x - α) / α) (t / 20)
  by_cases hxy1 : ‖x + y‖ ≤ 1
  · exfalso
    have hxyS : x + y ∈ unitBallSlice E f α := mem_unitBallSlice_iff.mpr
      ⟨hxy1, by rw [map_add, hfy, add_zero]; exact (mem_unitBallSlice_iff.mp hxS).2⟩
    have hd := dist_le_diam_of_mem (isBounded_unitBallSlice f α) hxyS hxS
    rw [dist_eq_norm, add_sub_cancel_left] at hd
    linarith
  · push Not at hxy1
    by_contra! hlt
    set z₀ : E := x + y
    have hz₀_pos : 0 < ‖z₀‖ := zero_lt_one.trans hxy1
    set w : E := ‖z₀‖⁻¹ • z₀
    have hw1 : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz₀_pos.le), inv_mul_cancel₀ hz₀_pos.ne']
    have hwS : w ∈ unitBallSlice E f α := by
      rw [mem_unitBallSlice_iff]
      refine ⟨hw1.le, ?_⟩
      rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hz₀_pos]
      have hβ_le : α * β ≤ f x - α := by
        have := mul_le_mul_of_nonneg_left (min_le_left ((f x - α) / α) (t / 20)) hα0.le
        rwa [mul_div_cancel₀ _ hα0.ne'] at this
      have hfz₀ : f z₀ = f x := by dsimp [z₀]; rw [map_add, hfy, add_zero]
      nlinarith
    have hwx : ‖w - x‖ < t / 5 := by
      rw [← dist_eq_norm]
      exact (dist_le_diam_of_mem (isBounded_unitBallSlice f α) hwS hxS).trans_lt hdiam
    have hz₀w : ‖z₀ - w‖ < t / 20 := by
      have heq : z₀ - w = (‖z₀‖ - 1) • w := by
        dsimp [w]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hz₀_pos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), hw1, mul_one]
      exact hlt.trans_le (min_le_right _ _)
    have htri := norm_add_le (z₀ - w) (w - x)
    rw [show (z₀ - w) + (w - x) = y by dsimp [z₀]; abel] at htri
    linarith

/-- **Dutta–Lin denting point characterization.** In dimension at least `2`, a unit vector `x` is
a denting point of the closed unit ball if and only if `0 < primalDentingModulusAt x t` for all
`0 < t < 2`. -/
theorem isDentingPoint_iff_forall_primalDentingModulusAt_pos (hrank : 2 ≤ Module.rank ℝ E)
    {x : E} (hx : ‖x‖ = 1) :
    IsDentingPoint x ↔ ∀ t : ℝ, 0 < t → t < 2 → 0 < primalDentingModulusAt x t := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  rw [isDentingPoint_def]
  refine ⟨fun ⟨_, hdent⟩ t ht0 _ ↦ ?_, fun hmod ↦ ⟨hx, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨f, α, hf, hα0, _, hxS, hdiam⟩ := hdent (t / 5) (by positivity)
    have hlem := le_primalDentingModulusAtVec_of_diam_unitBallSlice_lt hrank hα0 hxS hdiam
    rw [primalDentingModulusAt_def]
    exact hlem.1.trans_le
      (hlem.2.trans (le_csSup (primalDentingModulusAt_bddAbove x t) ⟨f, hf, rfl⟩))
  · set t : ℝ := min (ε / 2) 1
    have ht0 : 0 < t := lt_min (half_pos hε) zero_lt_one
    have ht2 : t < 2 := (min_le_right _ _).trans_lt one_lt_two
    obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
    have hpos := hmod t ht0 ht2
    rw [primalDentingModulusAt_def] at hpos
    have hne : {r : ℝ | ∃ f : StrongDual ℝ E,
        ‖f‖ = 1 ∧ r = primalDentingModulusAtVec x f t}.Nonempty := ⟨_, f₀, hf₀, rfl⟩
    obtain ⟨_, ⟨f₁, hf₁, rfl⟩, hs₁⟩ := exists_lt_of_lt_csSup hne hpos
    have hf₁x_ne : f₁ x ≠ 0 := fun h0 ↦ by
      have hle := csInf_le (primalDentingModulusAtVec_bddBelow x f₁ t)
        ⟨(-(t / 4)) • x, by rw [map_smul, smul_eq_mul, h0, mul_zero],
          by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hx, mul_one],
          rfl⟩
      rw [← primalDentingModulusAtVec_def, show x + (-(t / 4)) • x = (1 - t / 4) • x by module,
        norm_smul, Real.norm_of_nonneg (by linarith [min_le_right (ε / 2) 1]), hx, mul_one] at hle
      linarith
    set f : StrongDual ℝ E := if 0 < f₁ x then f₁ else -f₁
    have hf : ‖f‖ = 1 := by dsimp [f]; split_ifs <;> simp [hf₁]
    have hfx : 0 < f x := by
      dsimp [f]; split_ifs with h
      · exact h
      · simp only [neg_apply, Left.neg_pos_iff]; exact lt_of_le_of_ne (not_lt.mp h) hf₁x_ne
    have hs : 0 < primalDentingModulusAtVec x f t := by dsimp [f]; split_ifs <;> simpa using hs₁
    obtain ⟨hs_le, _, hdiam⟩ :=
      diam_unitBallSlice_lt_of_primalDentingModulusAtVec_pos hx hf ht0 ht2 hfx hs
    set s : ℝ := primalDentingModulusAtVec x f t
    have hfx_le1 : f x ≤ 1 :=
      (le_abs_self _).trans ((f.le_opNorm x).trans_eq (by rw [hf, hx, mul_one]))
    have hs_lt1 : s < 1 := hs_le.trans_lt (by linarith)
    exact ⟨f, f x * (1 - s), hf, mul_pos hfx (by linarith), by nlinarith,
      mem_unitBallSlice_iff.mpr ⟨hx.le, by nlinarith⟩,
      hdiam.trans_le (by linarith [min_le_left (ε / 2) 1])⟩

private lemma primalDentingModulusAt_le_add_norm_sub (x z : E) (t : ℝ) :
    primalDentingModulusAt z t ≤ primalDentingModulusAt x t + ‖z - x‖ := by
  have hvec : ∀ f : StrongDual ℝ E,
      primalDentingModulusAtVec z f t ≤ primalDentingModulusAtVec x f t + ‖z - x‖ := fun f ↦ by
    rw [primalDentingModulusAtVec_def, primalDentingModulusAtVec_def]
    set Sx : Set ℝ := {r : ℝ | ∃ y : E, f y = 0 ∧ t / 4 ≤ ‖y‖ ∧ r = ‖x + y‖ - 1}
    set Sz : Set ℝ := {r : ℝ | ∃ y : E, f y = 0 ∧ t / 4 ≤ ‖y‖ ∧ r = ‖z + y‖ - 1}
    rcases Sx.eq_empty_or_nonempty with hSx | hSx
    · rw [hSx, sInf_eq_zero_of_forall_zero Sz fun _ ⟨y, hfy, hyn, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hSx (‖x + y‖ - 1) ⟨y, hfy, hyn, rfl⟩),
        Real.sInf_empty]; positivity
    · rw [← sub_le_iff_le_add]
      refine le_csInf hSx fun _ ⟨y, hfy, hyn, hr⟩ ↦ hr ▸ ?_
      have hz_le := csInf_le (primalDentingModulusAtVec_bddBelow z f t) ⟨y, hfy, hyn, rfl⟩
      have htri : ‖z + y‖ ≤ ‖x + y‖ + ‖z - x‖ := by
        simpa [show (x + y) + (z - x) = z + y by abel] using norm_add_le (x + y) (z - x)
      linarith
  rw [primalDentingModulusAt_def, primalDentingModulusAt_def]
  set Fz : Set ℝ := {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = primalDentingModulusAtVec z f t}
  rcases Fz.eq_empty_or_nonempty with hFz | hFz
  · have hFx0 : sSup {r : ℝ | ∃ f : StrongDual ℝ E,
        ‖f‖ = 1 ∧ r = primalDentingModulusAtVec x f t} = 0 :=
      sSup_eq_zero_of_forall_zero _ fun _ ⟨f, hf, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hFz _ ⟨f, hf, rfl⟩)
    rw [hFz, hFx0, Real.sSup_empty]
    positivity
  · exact csSup_le hFz fun _ ⟨f, hf, hr⟩ ↦ hr ▸ (hvec f).trans
      (add_le_add_left (le_csSup (primalDentingModulusAt_bddAbove x t) ⟨f, hf, rfl⟩) _)

/-- For any subset `D` of the unit sphere dense in `{x : E | ‖x‖ = 1}`, `primalDentingModulus E t`
equals the infimum of `primalDentingModulusAt x t` over `x ∈ D`. -/
theorem primalDentingModulus_eq_sInf_of_dense {D : Set E} (hD : ∀ x ∈ D, ‖x‖ = 1)
    (hdense : {x : E | ‖x‖ = 1} ⊆ closure D) (t : ℝ) :
    primalDentingModulus E t = sInf {r : ℝ | ∃ x ∈ D, r = primalDentingModulusAt x t} := by
  rw [primalDentingModulus_def]
  set S : Set E := {x : E | ‖x‖ = 1}
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · have hDeq : D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Set.eq_empty_iff_forall_notMem.mp hS x (hD x hx)
    have hL : sInf {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = primalDentingModulusAt x t} = 0 :=
      sInf_eq_zero_of_forall_zero _ fun _ ⟨x, hx, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hS x hx)
    rw [hL, hDeq]
    simp
  · obtain ⟨z₀, hz₀D, -⟩ := Metric.mem_closure_iff.mp (hdense hx₀) 1 zero_lt_one
    refine le_antisymm
      (le_csInf ⟨_, z₀, hz₀D, rfl⟩ fun _ ⟨z, hzD, hr⟩ ↦ hr ▸
        csInf_le_of_forall_ge {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = primalDentingModulusAt x t}
          (fun _ ⟨_, hx, hrx⟩ ↦ hrx ▸ primalDentingModulusAt_nonneg hx t) ⟨z, hD z hzD, rfl⟩)
      (le_csInf ⟨_, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hr⟩ ↦ hr ▸
        le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨z, hzD, hxz⟩ := Metric.mem_closure_iff.mp (hdense hx) ε hε
    have h1 := csInf_le_of_forall_ge {r : ℝ | ∃ w ∈ D, r = primalDentingModulusAt w t}
      (fun _ ⟨w, hwD, hrw⟩ ↦ hrw ▸ primalDentingModulusAt_nonneg (hD w hwD) t) ⟨z, hzD, rfl⟩
    have h2 := primalDentingModulusAt_le_add_norm_sub x z t
    rw [dist_eq_norm, norm_sub_rev] at hxz
    linarith

end PrimalTheorems

end Papers.arxiv_2404_11970

end
