module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.CirculationLP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Winding Circulation LP Solver for General Planar Curves

Generalizes the polynomial-step ellipsoid circulation LP solver of `CirculationLP` from unit
winding weights (`|wind q e| ≤ 1`) to arbitrary `W`-bounded antisymmetric integer winding weights
(`|wind q e| ≤ W`, `1 ≤ W`), as needed in Appendix B (`main.tex:531-551`) for general
`s`-intersecting planar curves whose individual subarcs may wind arbitrarily around a target point.

## Main definitions

- `PairedDigraph.IsBoundedAntisymmWinding`: reversal-antisymmetric integer winding weights with
  uniform bound `|wind q e| ≤ W`.
- `PairedDigraph.solveCirculationLPBounded`: doubling-search ellipsoid LP solver with exact
  circulation repair, running in `O(|E|^2 log(|E| + |V| + W) log |E|)` ellipsoid steps.

## Main results

- `PairedDigraph.solveCirculationLPBounded_spec`: given any LP-feasible circulation `xStar` with
  `W`-bounded antisymmetric winding weights (`1 ≤ W`), `solveCirculationLPBounded` certifies a
  nonnegative circulation `x` achieving `≥ 1` winding on every target `q : Q` and total weight at
  most `4 * (∑ e, xStar e) + 4`.
-/

public section

namespace Papers.arxiv_2402_17322

open Matrix

namespace PairedDigraph

section BoundedEllipsoidSolver

variable {V E Q : Type*}

/-- An integer winding weight `wind : Q → E → ℤ` is **`W`-bounded antisymmetric** if reversing an
edge negates its weight and every weight has magnitude at most `W`. -/
structure IsBoundedAntisymmWinding (G : PairedDigraph V E) (W : ℕ) (wind : Q → E → ℤ) : Prop where
  /-- Reversal antisymmetry `wind q (rev e) = -wind q e`. -/
  rev_neg : ∀ q e, wind q (G.rev e) = -wind q e
  /-- Uniform magnitude bound `|wind q e| ≤ W`. -/
  abs_le : ∀ q e, |wind q e| ≤ (W : ℤ)

theorem sum_wind_eq_zero_of_rev_symm_bounded [Fintype E] (G : PairedDigraph V E)
    {W : ℕ} {wind : Q → E → ℤ} (hw : G.IsBoundedAntisymmWinding W wind)
    {s : E → ℝ} (hs : ∀ e, s (G.rev e) = s e) (q : Q) :
    ∑ e : E, (wind q e : ℝ) * s e = 0 := by
  have h1 : ∑ e : E, (wind q e : ℝ) * s e = ∑ e : E, (wind q (G.rev e) : ℝ) * s (G.rev e) :=
    (Fintype.sum_equiv G.rev _ _ fun _ ↦ rfl).symm
  have h2 : ∑ e : E, (wind q (G.rev e) : ℝ) * s (G.rev e) = -(∑ e : E, (wind q e : ℝ) * s e) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hw.rev_neg q e, hs e, Int.cast_neg, neg_mul]
  linarith

/-- Perturbation tolerance `ε = 1 / (4 (|E| + 1) (|V| + 1) W)` for `W`-bounded LP relaxation. -/
noncomputable def relaxEpsW (V E : Type*) [Fintype V] [Fintype E] (W : ℕ) : ℝ :=
  1 / (4 * ((Fintype.card E : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) * (W : ℝ))

theorem relaxEpsW_pos (V E : Type*) [Fintype V] [Fintype E] {W : ℕ} (hW : 1 ≤ W) :
    0 < relaxEpsW V E W := by
  unfold relaxEpsW
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  positivity

theorem relaxEpsW_le_quarter (V E : Type*) [Fintype V] [Fintype E] {W : ℕ} (hW : 1 ≤ W) :
    relaxEpsW V E W ≤ 1 / 4 := by
  unfold relaxEpsW
  have hE : (1 : ℝ) ≤ (Fintype.card E : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
  have hV : (1 : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hWr : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hden : (4 : ℝ) ≤ 4 * ((Fintype.card E : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) * (W : ℝ) := by
    have h1 : (4 : ℝ) ≤ 4 * ((Fintype.card E : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) := by nlinarith
    nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- The `ε_W`-relaxed circulation polytope at objective threshold `t`. -/
noncomputable def relaxedPolytopeW [Fintype V] [DecidableEq V] [Fintype E]
    (G : PairedDigraph V E) (wind : Q → E → ℤ) (W : ℕ) (t : ℝ) : Set (E → ℝ) :=
  { x | (∀ e, -relaxEpsW V E W ≤ x e ∧ x e ≤ 1 + relaxEpsW V E W) ∧
        (∀ u, |G.div x u| ≤ relaxEpsW V E W) ∧
        (∀ q, 1 - relaxEpsW V E W ≤ ∑ e : E, (wind q e : ℝ) * x e) ∧
        ∑ e : E, x e ≤ t + relaxEpsW V E W }

/-- Strong separation oracle for `relaxedPolytopeW G wind W t`. -/
noncomputable def sepOracleW [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) (wind : Q → E → ℤ) (W : ℕ) (t : ℝ) (z : E → ℝ) : Option (E → ℝ) := by
  classical
  exact if h1 : ∃ e : E, z e < -relaxEpsW V E W then
    some (-Pi.single (Classical.choose h1) (1 : ℝ))
  else if h2 : ∃ e : E, 1 + relaxEpsW V E W < z e then
    some (Pi.single (Classical.choose h2) (1 : ℝ))
  else if h3 : ∃ u : V, relaxEpsW V E W < G.div z u then
    some (G.divVec (Classical.choose h3))
  else if h4 : ∃ u : V, G.div z u < -relaxEpsW V E W then
    some (-G.divVec (Classical.choose h4))
  else if h5 : ∃ q : Q, ∑ e : E, (wind q e : ℝ) * z e < 1 - relaxEpsW V E W then
    if ∃ e : E, wind (Classical.choose h5) e ≠ 0 then
      some (fun e ↦ -(wind (Classical.choose h5) e : ℝ))
    else
      some (fun _ ↦ 1)
  else if t + relaxEpsW V E W < ∑ e : E, z e then
    some (fun _ ↦ 1)
  else
    none

theorem isStrongSeparationOracle_sepOracleW [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nonempty E] (G : PairedDigraph V E) (wind : Q → E → ℤ) {W : ℕ} (hW : 1 ≤ W) (t : ℝ) :
    Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle
      (G.relaxedPolytopeW wind W t) (G.sepOracleW wind W t) := by
  classical
  have hε_pos : 0 < relaxEpsW V E W := relaxEpsW_pos V E hW
  have hε_lt : relaxEpsW V E W < 1 := lt_of_le_of_lt (relaxEpsW_le_quarter V E hW) (by norm_num)
  have hconst_ne : (fun _ : E ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    intro h; have := congrFun h e₀; norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · intro z hnone
    unfold sepOracleW at hnone
    split_ifs at hnone with h1 h2 h3 h4 h5 h5' h6
    push Not at h1 h2 h3 h4 h5 h6
    exact ⟨fun e ↦ ⟨h1 e, h2 e⟩, fun u ↦ abs_le.mpr ⟨h4 u, h3 u⟩, h5, h6⟩
  · intro z a hsome
    unfold sepOracleW at hsome
    split_ifs at hsome with h1 h2 h3 h4 h5 h5' h6
    · injection hsome with ha; subst ha
      intro h0; have := congrFun h0 (Classical.choose h1); simp at this
    · injection hsome with ha; subst ha
      intro h0; have := congrFun h0 (Classical.choose h2); simp at this
    · injection hsome with ha; subst ha
      intro h0
      have hgt := Classical.choose_spec h3
      rw [G.div_eq_dotProduct, h0, zero_dotProduct] at hgt; linarith
    · injection hsome with ha; subst ha
      intro h0
      have hlt := Classical.choose_spec h4
      have hdv0 : G.divVec (Classical.choose h4) = 0 := neg_eq_zero.mp h0
      rw [G.div_eq_dotProduct, hdv0, zero_dotProduct] at hlt; linarith
    · injection hsome with ha; subst ha
      obtain ⟨e, he⟩ := h5'
      intro h0; have := congrFun h0 e
      simp only [Pi.zero_apply, neg_eq_zero, Int.cast_eq_zero] at this; exact he this
    · injection hsome with ha; subst ha; exact hconst_ne
    · injection hsome with ha; subst ha; exact hconst_ne
  · intro z a hsome x hx
    unfold sepOracleW at hsome
    split_ifs at hsome with h1 h2 h3 h4 h5 h5' h6
    · injection hsome with ha; subst ha
      have hlt := Classical.choose_spec h1
      have hge := (hx.1 (Classical.choose h1)).1
      simp only [dotProduct, Pi.neg_apply, Pi.single_apply, neg_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (Classical.choose h1), Finset.sum_eq_single (Classical.choose h1)]
      · simp; linarith
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · injection hsome with ha; subst ha
      have hgt := Classical.choose_spec h2
      have hle := (hx.1 (Classical.choose h2)).2
      simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (Classical.choose h2), Finset.sum_eq_single (Classical.choose h2)]
      · simp; linarith
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · injection hsome with ha; subst ha
      have hgt := Classical.choose_spec h3
      have hle := (abs_le.mp (hx.2.1 (Classical.choose h3))).2
      rw [← G.div_eq_dotProduct, ← G.div_eq_dotProduct]; linarith
    · injection hsome with ha; subst ha
      have hlt := Classical.choose_spec h4
      have hge := (abs_le.mp (hx.2.1 (Classical.choose h4))).1
      rw [neg_dotProduct, neg_dotProduct, ← G.div_eq_dotProduct, ← G.div_eq_dotProduct]; linarith
    · injection hsome with ha; subst ha
      have hlt := Classical.choose_spec h5
      have hge := hx.2.2.1 (Classical.choose h5)
      simp only [dotProduct, neg_mul, Finset.sum_neg_distrib]; linarith
    · push Not at h5'
      have hge := hx.2.2.1 (Classical.choose h5)
      simp only [h5', Int.cast_zero, zero_mul, Finset.sum_const_zero] at hge; linarith
    · injection hsome with ha; subst ha
      have hle := hx.2.2.2
      simp only [dotProduct, one_mul]; linarith

/-- Polynomial step-count bound for a single `W`-bounded ellipsoid feasibility test:
`O(|E|^2 log (|E| + |V| + W))`. -/
def ellipsoidStepsW (V E : Type*) [Fintype V] [Fintype E] (W : ℕ) : ℕ :=
  2 * Fintype.card E * (Fintype.card E + 1) *
    (Nat.log 2 (16 * (Fintype.card E + 1) ^ 3 * (Fintype.card V + 1) * W ^ 2) + 2)

/-- Single ellipsoid feasibility test on `relaxedPolytopeW G wind W t`. -/
noncomputable def ellipsoidTestW [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) (wind : Q → E → ℤ) (W : ℕ) (t : ℝ) : Option (E → ℝ) :=
  let R : ℝ := 2 * ((Fintype.card E : ℝ) + 1)
  let c := (Cslib.Algorithms.Ellipsoid.run (G.sepOracleW wind W t)
    ((R ^ 2) • (1 : Matrix E E ℝ)) 0 (ellipsoidStepsW V E W)).center
  match G.sepOracleW wind W t c with
  | none => some c
  | some _ => none

theorem ellipsoidTestW_mem [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
    (G : PairedDigraph V E) {wind : Q → E → ℤ} {W : ℕ} (hW : 1 ≤ W) {t : ℝ} {x : E → ℝ}
    (h : G.ellipsoidTestW wind W t = some x) : x ∈ G.relaxedPolytopeW wind W t := by
  unfold ellipsoidTestW at h
  dsimp only at h
  split at h
  · rename_i hnone
    injection h with hx; subst hx
    exact (G.isStrongSeparationOracle_sepOracleW wind hW t).mem_of_eq_none hnone
  · cases h

theorem ellipsoidTestW_isSome_of_feasible [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nonempty E] (G : PairedDigraph V E) {W : ℕ} (hW : 1 ≤ W) {wind : Q → E → ℤ}
    (hw : G.IsBoundedAntisymmWinding W wind) {xStar : E → ℝ} {t : ℝ}
    (hx : G.IsLPFeasible wind xStar) (hcost : ∑ e : E, xStar e ≤ t) :
    ∃ x, G.ellipsoidTestW wind W t = some x ∧ x ∈ G.relaxedPolytopeW wind W t := by
  set ε := relaxEpsW V E W
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hWr : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hε_pos : 0 < ε := relaxEpsW_pos V E hW
  have hε_le : ε ≤ 1 / 4 := relaxEpsW_le_quarter V E hW
  let r : ℝ := ε / (2 * ((Fintype.card E : ℝ) + 1) * (W : ℝ))
  let R : ℝ := 2 * ((Fintype.card E : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hR_pos : 0 < R := by positivity
  have hball_in : {x | (x - xStar) ⬝ᵥ (x - xStar) ≤ r ^ 2} ⊆ G.relaxedPolytopeW wind W t := by
    intro x hdist
    change (x - xStar) ⬝ᵥ (x - xStar) ≤ r ^ 2 at hdist
    have hcoord : ∀ e : E, |x e - xStar e| ≤ r := by
      intro e
      have hsq : (x e - xStar e) ^ 2 ≤ r ^ 2 := by
        have hterm : (x e - xStar e) ^ 2 ≤ ∑ e' : E, (x e' - xStar e') ^ 2 :=
          Finset.single_le_sum (f := fun e' ↦ (x e' - xStar e') ^ 2)
            (fun e' _ ↦ sq_nonneg _) (Finset.mem_univ e)
        have hdot : (x - xStar) ⬝ᵥ (x - xStar) = ∑ e' : E, (x e' - xStar e') ^ 2 := by
          simp only [dotProduct, Pi.sub_apply, sq]
        linarith
      nlinarith [sq_abs (x e - xStar e), abs_nonneg (x e - xStar e)]
    have hr_le_ε : r ≤ ε := by
      have hden : (1 : ℝ) ≤ 2 * ((Fintype.card E : ℝ) + 1) * (W : ℝ) := by
        have h1 : (1 : ℝ) ≤ 2 * ((Fintype.card E : ℝ) + 1) := by
          linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
        nlinarith
      exact div_le_self hε_pos.le hden
    have hEWr_le : (Fintype.card E : ℝ) * (W : ℝ) * r ≤ ε / 2 := by
      have h1 : (Fintype.card E : ℝ) ≤ (Fintype.card E : ℝ) + 1 := by linarith
      dsimp [r]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : (Fintype.card E : ℝ) * (W : ℝ) ≤ ((Fintype.card E : ℝ) + 1) * (W : ℝ) := by
        nlinarith
      nlinarith
    have hEr_le : (Fintype.card E : ℝ) * r ≤ ε / 2 := by
      have hnn : 0 ≤ (Fintype.card E : ℝ) * r := by positivity
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      have h1 := (isLPFeasible_iff.mp hx).1 e; have h2 := abs_le.mp (hcoord e)
      constructor <;> linarith
    · intro u
      have hsub : G.div x u = G.div (x - xStar) u := by
        have h0 : G.div xStar u = 0 := (isLPFeasible_iff.mp hx).2.1 u
        have : x = xStar + (x - xStar) := by ext e; simp
        conv_lhs => rw [this, G.div_add, h0, zero_add]
      rw [hsub, G.div_eq_dotProduct]
      calc |G.divVec u ⬝ᵥ (x - xStar)|
          ≤ ∑ e : E, |G.divVec u e * (x e - xStar e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : E, 2 * r := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [abs_mul]
            have hdv : |G.divVec u e| ≤ 2 := by rw [G.divVec_apply]; split_ifs <;> norm_num
            have hcr := hcoord e
            nlinarith [abs_nonneg (G.divVec u e), abs_nonneg (x e - xStar e)]
        _ = 2 * ((Fintype.card E : ℝ) * r) := by simp; ring
        _ ≤ ε := by linarith
    · intro q
      have hdiff : |∑ e : E, (wind q e : ℝ) * (x e - xStar e)| ≤ ε := by
        calc |∑ e : E, (wind q e : ℝ) * (x e - xStar e)|
            ≤ ∑ e : E, |(wind q e : ℝ) * (x e - xStar e)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e : E, (W : ℝ) * r := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              rw [abs_mul]
              have hwa : |(wind q e : ℝ)| ≤ (W : ℝ) := by exact_mod_cast hw.abs_le q e
              have hcr := hcoord e
              nlinarith [abs_nonneg (wind q e : ℝ), abs_nonneg (x e - xStar e)]
          _ = (Fintype.card E : ℝ) * (W : ℝ) * r := by simp; ring
          _ ≤ ε := by linarith
      have hsum_sub : (∑ e : E, (wind q e : ℝ) * x e) - (∑ e : E, (wind q e : ℝ) * xStar e) =
          ∑ e : E, (wind q e : ℝ) * (x e - xStar e) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ by ring
      have h1 := (isLPFeasible_iff.mp hx).2.2 q; have h2 := (abs_le.mp hdiff).1; linarith
    · have hsum_sub : (∑ e : E, x e) - (∑ e : E, xStar e) ≤ (Fintype.card E : ℝ) * r := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ e : E, (x e - xStar e)
            ≤ ∑ _e : E, r := Finset.sum_le_sum fun e _ ↦ (abs_le.mp (hcoord e)).2
          _ = (Fintype.card E : ℝ) * r := by simp
      linarith
  have hball_out : G.relaxedPolytopeW wind W t ⊆ {x | (x - 0) ⬝ᵥ (x - 0) ≤ R ^ 2} := by
    intro x hxP
    change (x - 0) ⬝ᵥ (x - 0) ≤ R ^ 2
    simp only [sub_zero, dotProduct]
    calc ∑ e : E, x e * x e
        ≤ ∑ _e : E, (4 : ℝ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have h1 := (hxP.1 e).1; have h2 := (hxP.1 e).2; nlinarith
      _ = 4 * (Fintype.card E : ℝ) := by simp; ring
      _ ≤ R ^ 2 := by dsimp [R]; nlinarith
  have hratio : R / r =
      16 * ((Fintype.card E : ℝ) + 1) ^ 3 * ((Fintype.card V : ℝ) + 1) * (W : ℝ) ^ 2 := by
    dsimp [R, r, ε, relaxEpsW]
    field_simp
    ring
  have hN : 2 * (Fintype.card E : ℝ) * ((Fintype.card E : ℝ) + 1) * Real.log (R / r) <
      (ellipsoidStepsW V E W : ℝ) := by
    set M : ℕ := 16 * (Fintype.card E + 1) ^ 3 * (Fintype.card V + 1) * W ^ 2
    have hM_cast : (M : ℝ) = R / r := by rw [hratio]; dsimp [M]; push_cast; ring
    have hM_lt : (M : ℝ) < (2 : ℝ) ^ (Nat.log 2 M + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega) M
    have hlog_lt : Real.log (R / r) < (Nat.log 2 M : ℝ) + 2 := by
      rw [← hM_cast]
      have hM_pos : (0 : ℝ) < M := by
        have hW0 : 0 < W := by omega
        have hM0 : 0 < M := by dsimp [M]; positivity
        exact_mod_cast hM0
      have h1 : Real.log (M : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 M + 1)) :=
        Real.log_lt_log hM_pos hM_lt
      rw [Real.log_pow] at h1
      have hlog2 : Real.log 2 < 1 := by
        have hexp : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
        calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hexp
          _ = 1 := Real.log_exp 1
      have hnn : (0 : ℝ) ≤ (Nat.log 2 M : ℝ) + 1 := by positivity
      push_cast at h1; nlinarith
    have hcard_pos : (0 : ℝ) < 2 * (Fintype.card E : ℝ) * ((Fintype.card E : ℝ) + 1) := by
      have : 0 < Fintype.card E := Fintype.card_pos; positivity
    have hsteps_cast : (ellipsoidStepsW V E W : ℝ) =
        2 * (Fintype.card E : ℝ) * ((Fintype.card E : ℝ) + 1) * ((Nat.log 2 M : ℝ) + 2) := by
      unfold ellipsoidStepsW; dsimp [M]; push_cast; ring
    rw [hsteps_cast]
    exact mul_lt_mul_of_pos_left hlog_lt hcard_pos
  have hmem := Cslib.Algorithms.Ellipsoid.center_mem_of_ball_subset
    (G.isStrongSeparationOracle_sepOracleW wind hW t) hr_pos hR_pos hball_in hball_out hN
  have hnone := (G.isStrongSeparationOracle_sepOracleW wind hW t).eq_none_iff.mpr hmem
  refine ⟨_, ?_, hmem⟩
  unfold ellipsoidTestW; dsimp only; rw [hnone]

private def adjRelW (G : PairedDigraph V E) (u v : V) : Prop :=
  ∃ e : E, G.src e = u ∧ G.dst e = v

private def ReachableW (G : PairedDigraph V E) (u v : V) : Prop :=
  Relation.ReflTransGen G.adjRelW u v

private theorem reachableW_symm (G : PairedDigraph V E) {u v : V} (h : G.ReachableW u v) :
    G.ReachableW v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e, hs, hd⟩ := hstep
    exact Relation.ReflTransGen.head ⟨G.rev e, by rw [G.src_rev, hd], by rw [G.dst_rev, hs]⟩ ih

private theorem exists_nodup_walk_of_reachableW (G : PairedDigraph V E) {u v : V}
    (h : G.ReachableW u v) :
    ∃ P : List E, G.IsDirectedWalk u v P ∧ P.Nodup := by
  have hex : ∃ n : ℕ, ∃ P : List E, G.IsDirectedWalk u v P ∧ P.length = n := by
    induction h with
    | refl => exact ⟨0, [], IsDirectedWalk.nil u, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨_, P, hP, rfl⟩ := ih
      obtain ⟨e, hs, hd⟩ := hstep
      exact ⟨_, P ++ [e], walk_append hP (IsDirectedWalk.cons hs (hd ▸ IsDirectedWalk.nil _)), rfl⟩
  classical
  let n₀ := Nat.find hex
  obtain ⟨P, hP, hlen⟩ := Nat.find_spec hex
  refine ⟨P, hP, ?_⟩
  by_contra hnot
  have hdup : ∃ L₁ L₂ L₃ e, P = L₁ ++ e :: L₂ ++ e :: L₃ := by
    have haux : ∀ L : List E, ¬ L.Nodup → ∃ L₁ L₂ L₃ e, L = L₁ ++ e :: L₂ ++ e :: L₃ := by
      intro L
      induction L with
      | nil => intro h; exact absurd List.nodup_nil h
      | cons a t ih =>
        intro h; rw [List.nodup_cons] at h
        by_cases hat : a ∈ t
        · obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem hat
          exact ⟨[], L₂, L₃, a, by simp⟩
        · obtain ⟨L₁, L₂, L₃, e, rfl⟩ := ih fun hnd ↦ h ⟨hat, hnd⟩
          exact ⟨a :: L₁, L₂, L₃, e, by simp⟩
    exact haux P hnot
  obtain ⟨P₁, P₂, P₃, e, hPeq⟩ := hdup
  rw [hPeq, List.append_assoc] at hP
  obtain ⟨w₁, hw₁, hw_mid⟩ := walk_split hP
  cases hw_mid with
  | cons he1 hw_after1 =>
    obtain ⟨_, _, hw_after2⟩ := walk_split hw_after1
    cases hw_after2 with
    | cons _ hw₃ =>
      have hshort : G.IsDirectedWalk u v (P₁ ++ e :: P₃) :=
        walk_append hw₁ (IsDirectedWalk.cons he1 hw₃)
      have hlt : (P₁ ++ e :: P₃).length < n₀ := by
        dsimp only [n₀]; rw [← hlen, hPeq]; simp [List.length_append]
      exact Nat.find_min hex hlt ⟨P₁ ++ e :: P₃, hshort, rfl⟩

/-- Exact repair of any point `x ∈ relaxedPolytopeW G wind W t` into a nonnegative circulation. -/
noncomputable def repairToCirculationW [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) (x : E → ℝ) : E → ℝ := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let comp (u : V) : Finset V := Finset.univ.filter fun v ↦ G.ReachableW u v
  let root (u : V) : V :=
    eV.symm (((comp u).image eV).min' ⟨eV u, Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, rfl⟩⟩)
  let path (u : V) : List E :=
    Classical.choose (G.exists_nodup_walk_of_reachableW (by
      have hmem : eV (root u) ∈ (comp u).image eV := by
        simpa [root] using Finset.min'_mem ((comp u).image eV) _
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
      have hwu : w = root u := eV.injective heq
      subst hwu; exact (Finset.mem_filter.mp hw).2))
  let δ₁ : E → ℝ := ∑ u : V, walkFlow (path u) (-G.div x u)
  let x₁ : E → ℝ := x + δ₁
  let s : E → ℝ := fun e ↦ max (-x₁ e) 0 + max (-x₁ (G.rev e)) 0
  exact (2 : ℝ) • (x₁ + s)

theorem repairToCirculationW_spec [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) {W : ℕ} (hW : 1 ≤ W) {wind : Q → E → ℤ}
    (hw : G.IsBoundedAntisymmWinding W wind) {t : ℝ} {x : E → ℝ}
    (hx : x ∈ G.relaxedPolytopeW wind W t) :
    G.IsCirculation (G.repairToCirculationW x) ∧
      (∀ q : Q, (1 : ℝ) ≤ ∑ e : E, (wind q e : ℝ) * G.repairToCirculationW x e) ∧
      ∑ e : E, G.repairToCirculationW x e ≤ 2 * t + 2 := by
  classical
  set ε := relaxEpsW V E W
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hWr : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hε_pos : 0 < ε := relaxEpsW_pos V E hW
  have hε_le : ε ≤ 1 / 4 := relaxEpsW_le_quarter V E hW
  unfold repairToCirculationW; dsimp only
  set eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  set comp : V → Finset V := fun u ↦ Finset.univ.filter fun v ↦ G.ReachableW u v
  have hcomp_ne : ∀ u : V, ((comp u).image eV).Nonempty := fun u ↦
    ⟨eV u, Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, rfl⟩⟩
  set root : V → V := fun u ↦ eV.symm (((comp u).image eV).min' (hcomp_ne u))
  have hreach_root : ∀ u : V, G.ReachableW u (root u) := by
    intro u
    have hmem : eV (root u) ∈ (comp u).image eV := by
      simpa [root] using Finset.min'_mem ((comp u).image eV) (hcomp_ne u)
    obtain ⟨w, hw', heq⟩ := Finset.mem_image.mp hmem
    have hwu : w = root u := eV.injective heq
    subst hwu; exact (Finset.mem_filter.mp hw').2
  have hcomp_eq : ∀ {u v : V}, G.ReachableW u v → comp u = comp v := by
    intro u v huv; ext w
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huw ↦ (G.reachableW_symm huv).trans huw, fun hvw ↦ huv.trans hvw⟩
  have hroot_eq : ∀ {u v : V}, G.ReachableW u v → root u = root v := fun huv ↦ by
    simp only [root, hcomp_eq huv]
  have hroot_idem : ∀ u : V, root (root u) = root u := fun u ↦
    (hroot_eq (hreach_root u)).symm
  set path : V → List E := fun u ↦
    Classical.choose (G.exists_nodup_walk_of_reachableW (hreach_root u))
  have hpath_walk : ∀ u : V, G.IsDirectedWalk u (root u) (path u) := fun u ↦
    (Classical.choose_spec (G.exists_nodup_walk_of_reachableW (hreach_root u))).1
  have hpath_nd : ∀ u : V, (path u).Nodup := fun u ↦
    (Classical.choose_spec (G.exists_nodup_walk_of_reachableW (hreach_root u))).2
  set δ₁ : E → ℝ := ∑ u : V, walkFlow (path u) (-G.div x u)
  set x₁ : E → ℝ := x + δ₁
  set s : E → ℝ := fun e ↦ max (-x₁ e) 0 + max (-x₁ (G.rev e)) 0
  have hdiv_x₁ : ∀ w : V, G.div x₁ w = 0 := by
    intro w
    have hdiv_δ₁ : G.div δ₁ w = -G.div x w + ∑ u : V with root u = w, G.div x u := by
      rw [G.div_sum]
      have hterm : ∀ u : V, G.div (walkFlow (path u) (-G.div x u)) w =
          (if u = w then -G.div x u else 0) + if root u = w then G.div x u else 0 := by
        intro u; rw [G.div_walkFlow (hpath_walk u)]
        by_cases h1 : u = w
        · subst h1; by_cases h2 : root u = u <;> simp [h2]
        · by_cases h2 : root u = w <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single w]
        · simp
        · intro u _ hne; simp [hne]
        · intro hn; exact absurd (Finset.mem_univ w) hn
      · rw [Finset.sum_filter]
    have hcomp_sum : ∑ u : V with root u = w, G.div x u = 0 := by
      by_cases hwr : root w = w
      · have hset : (Finset.univ.filter fun u : V ↦ root u = w) = comp w := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, comp]
          exact ⟨fun hru ↦ G.reachableW_symm (hru ▸ hreach_root u),
            fun hwu ↦ by rw [← hroot_eq hwu, hwr]⟩
        rw [hset, G.sum_div_eq_cut]
        have hno_out :
            (Finset.univ.filter fun e : E ↦ G.src e ∈ comp w ∧ G.dst e ∉ comp w) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, comp] at he
          exact he.2 (he.1.tail ⟨e, rfl, rfl⟩)
        have hno_in :
            (Finset.univ.filter fun e : E ↦ G.src e ∉ comp w ∧ G.dst e ∈ comp w) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, comp] at he
          exact he.1 (he.2.tail ⟨G.rev e, G.src_rev e, G.dst_rev e⟩)
        rw [hno_out, hno_in]; simp
      · refine Finset.sum_eq_zero fun u hu ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact absurd (by rw [← hu, hroot_idem]) hwr
    rw [show x₁ = x + δ₁ from rfl, G.div_add, hdiv_δ₁, hcomp_sum]; ring
  have hδ₁_abs : ∀ e : E, |δ₁ e| ≤ (Fintype.card V : ℝ) * ε := by
    intro e
    have heval : δ₁ e = ∑ u : V, walkFlow (path u) (-G.div x u) e := by simp [δ₁]
    rw [heval]
    calc |∑ u : V, walkFlow (path u) (-G.div x u) e|
        ≤ ∑ u : V, |walkFlow (path u) (-G.div x u) e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : V, ε := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          simp only [walkFlow_apply, abs_mul, abs_neg]
          have hcnt : ((path u).count e : ℝ) ≤ 1 := by
            exact_mod_cast List.nodup_iff_count_le_one.mp (hpath_nd u) e
          have hcnt_nn : (0 : ℝ) ≤ ((path u).count e : ℝ) := Nat.cast_nonneg _
          have hdiv_le : |G.div x u| ≤ ε := hx.2.1 u
          rw [abs_of_nonneg hcnt_nn]; nlinarith [abs_nonneg (G.div x u)]
      _ = (Fintype.card V : ℝ) * ε := by simp
  have hs_symm : ∀ e : E, s (G.rev e) = s e := fun e ↦ by
    simp only [s, G.rev_rev, add_comm]
  have hx₂_nn : ∀ e : E, 0 ≤ x₁ e + s e := fun e ↦ by
    have h1 : -x₁ e ≤ max (-x₁ e) 0 := le_max_left _ _
    have h2 : 0 ≤ max (-x₁ (G.rev e)) 0 := le_max_right _ _
    dsimp [s]; linarith
  have hs_le : ∀ e : E, s e ≤ 2 * ((Fintype.card V : ℝ) + 1) * ε := by
    intro e
    have hx₁_ge : ∀ e' : E, -((Fintype.card V : ℝ) + 1) * ε ≤ x₁ e' := fun e' ↦ by
      have h1 := (hx.1 e').1; have h2 := (abs_le.mp (hδ₁_abs e')).1; dsimp [x₁]; linarith
    have h1 : max (-x₁ e) 0 ≤ ((Fintype.card V : ℝ) + 1) * ε :=
      max_le (by linarith [hx₁_ge e]) (by positivity)
    have h2 : max (-x₁ (G.rev e)) 0 ≤ ((Fintype.card V : ℝ) + 1) * ε :=
      max_le (by linarith [hx₁_ge (G.rev e)]) (by positivity)
    dsimp [s]; linarith
  have hEVW_ε : (Fintype.card E : ℝ) * ((Fintype.card V : ℝ) + 1) * (W : ℝ) * ε ≤ 1 / 4 := by
    dsimp [ε, relaxEpsW]
    have hden : 0 < 4 * ((Fintype.card E : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) * (W : ℝ) := by
      positivity
    rw [mul_one_div, div_le_div_iff₀ hden (by norm_num)]
    have h1 : (Fintype.card E : ℝ) * ((Fintype.card V : ℝ) + 1) ≤
        ((Fintype.card E : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    nlinarith
  have hEV_ε : (Fintype.card E : ℝ) * ((Fintype.card V : ℝ) + 1) * ε ≤ 1 / 4 := by
    have hnn : 0 ≤ (Fintype.card E : ℝ) * ((Fintype.card V : ℝ) + 1) * ε := by positivity
    nlinarith
  have hEVW_ε' : (Fintype.card E : ℝ) * (Fintype.card V : ℝ) * (W : ℝ) * ε ≤ 1 / 4 := by
    have h1 : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by linarith
    have hnn : 0 ≤ (Fintype.card E : ℝ) * (W : ℝ) * ε := by positivity
    nlinarith
  have hEV_ε' : (Fintype.card E : ℝ) * (Fintype.card V : ℝ) * ε ≤ 1 / 4 := by
    have hnn : 0 ≤ (Fintype.card E : ℝ) * (Fintype.card V : ℝ) * ε := by positivity
    nlinarith
  refine ⟨isCirculation_iff.mpr
      ⟨fun e ↦ by simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]; linarith [hx₂_nn e],
      fun u ↦ by rw [G.div_smul, G.div_add, hdiv_x₁ u, G.div_eq_zero_of_rev_symm hs_symm u]; ring⟩,
    ?_, ?_⟩
  · intro q
    have hsum_eq : ∑ e : E, (wind q e : ℝ) * ((2 : ℝ) • (x₁ + s)) e =
        2 * ((∑ e : E, (wind q e : ℝ) * x e) + (∑ e : E, (wind q e : ℝ) * δ₁ e)) := by
      have hs0 := G.sum_wind_eq_zero_of_rev_symm_bounded hw hs_symm q
      calc ∑ e : E, (wind q e : ℝ) * ((2 : ℝ) • (x₁ + s)) e
          = 2 * ∑ e : E, ((wind q e : ℝ) * x e + (wind q e : ℝ) * δ₁ e +
              (wind q e : ℝ) * s e) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, x₁]; ring
        _ = 2 * ((∑ e : E, (wind q e : ℝ) * x e) + (∑ e : E, (wind q e : ℝ) * δ₁ e) +
              ∑ e : E, (wind q e : ℝ) * s e) := by simp only [Finset.sum_add_distrib]
        _ = 2 * ((∑ e : E, (wind q e : ℝ) * x e) + (∑ e : E, (wind q e : ℝ) * δ₁ e)) := by
            rw [hs0, add_zero]
    rw [hsum_eq]
    have hδ_wind : |∑ e : E, (wind q e : ℝ) * δ₁ e| ≤ 1 / 4 := by
      calc |∑ e : E, (wind q e : ℝ) * δ₁ e|
          ≤ ∑ e : E, |(wind q e : ℝ) * δ₁ e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : E, (W : ℝ) * ((Fintype.card V : ℝ) * ε) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [abs_mul]
            have hwa : |(wind q e : ℝ)| ≤ (W : ℝ) := by exact_mod_cast hw.abs_le q e
            have hda := hδ₁_abs e
            nlinarith [abs_nonneg (wind q e : ℝ), abs_nonneg (δ₁ e)]
        _ = (Fintype.card E : ℝ) * (Fintype.card V : ℝ) * (W : ℝ) * ε := by simp; ring
        _ ≤ 1 / 4 := hEVW_ε'
    have h1 := hx.2.2.1 q; have h2 := (abs_le.mp hδ_wind).1; linarith
  · have hsum_δ₁ : ∑ e : E, δ₁ e ≤ 1 / 4 := by
      calc ∑ e : E, δ₁ e
          ≤ ∑ _e : E, (Fintype.card V : ℝ) * ε :=
            Finset.sum_le_sum fun e _ ↦ (abs_le.mp (hδ₁_abs e)).2
        _ = (Fintype.card E : ℝ) * (Fintype.card V : ℝ) * ε := by simp; ring
        _ ≤ 1 / 4 := hEV_ε'
    have hsum_s : ∑ e : E, s e ≤ 1 / 2 := by
      calc ∑ e : E, s e
          ≤ ∑ _e : E, 2 * ((Fintype.card V : ℝ) + 1) * ε := Finset.sum_le_sum fun e _ ↦ hs_le e
        _ = 2 * ((Fintype.card E : ℝ) * ((Fintype.card V : ℝ) + 1) * ε) := by simp; ring
        _ ≤ 1 / 2 := by linarith
    have hcost_x := hx.2.2.2
    have hsum_tot : ∑ e : E, ((2 : ℝ) • (x₁ + s)) e =
        2 * ((∑ e : E, x e) + (∑ e : E, δ₁ e) + ∑ e : E, s e) := by
      have h1 : ∑ e : E, ((2 : ℝ) • (x₁ + s)) e = ∑ e : E, 2 * (x e + δ₁ e + s e) :=
        Finset.sum_congr rfl fun e _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, x₁]
      rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_tot]; linarith

private def doublingThresholdsW (E : Type*) [Fintype E] : List ℝ :=
  0 :: (List.range (Nat.log 2 (Fintype.card E) + 2)).map (fun k ↦ (2 : ℝ) ^ k)

/-- Exact-arithmetic polynomial-step solver for the `W`-bounded circulation LP. -/
noncomputable def solveCirculationLPBounded [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) (wind : Q → E → ℤ) (W : ℕ) : Option (E → ℝ) := by
  classical
  exact if Nonempty E then
    match (doublingThresholdsW E).findSome? (fun t ↦ G.ellipsoidTestW wind W t) with
    | some x => some (G.repairToCirculationW x)
    | none => none
  else
    if ∀ _q : Q, False then some 0 else none

/-- Total ellipsoid step count performed by `solveCirculationLPBounded`:
`O(|E|^2 log(|E| + |V| + W) log |E|)`. -/
def solveCirculationLPBoundedSteps (V E : Type*) [Fintype V] [Fintype E] (W : ℕ) : ℕ :=
  (doublingThresholdsW E).length * ellipsoidStepsW V E W

/-- Explicit closed form for `solveCirculationLPBoundedSteps`. -/
theorem solveCirculationLPBoundedSteps_eq (V E : Type*) [Fintype V] [Fintype E] (W : ℕ) :
    solveCirculationLPBoundedSteps V E W =
      (Nat.log 2 (Fintype.card E) + 3) *
        (2 * Fintype.card E * (Fintype.card E + 1) *
          (Nat.log 2 (16 * (Fintype.card E + 1) ^ 3 * (Fintype.card V + 1) * W ^ 2) + 2)) := by
  simp [solveCirculationLPBoundedSteps, doublingThresholdsW, ellipsoidStepsW]

theorem solveCirculationLPBounded_spec [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) {W : ℕ} (hW : 1 ≤ W) {wind : Q → E → ℤ}
    (hw : G.IsBoundedAntisymmWinding W wind) {xStar : E → ℝ} (hx : G.IsLPFeasible wind xStar) :
    ∃ x, G.solveCirculationLPBounded wind W = some x ∧
      G.IsCirculation x ∧
      (∀ q : Q, (1 : ℝ) ≤ ∑ e : E, (wind q e : ℝ) * x e) ∧
      ∑ e : E, x e ≤ 4 * (∑ e : E, xStar e) + 4 := by
  classical
  by_cases hE : Nonempty E
  · have hcost_le_E : ∑ e : E, xStar e ≤ (Fintype.card E : ℝ) := by
      calc ∑ e : E, xStar e
          ≤ ∑ _e : E, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ ((isLPFeasible_iff.mp hx).1 e).2
        _ = (Fintype.card E : ℝ) := by simp
    have hcost_nn : 0 ≤ ∑ e : E, xStar e :=
      Finset.sum_nonneg fun e _ ↦ ((isLPFeasible_iff.mp hx).1 e).1
    have hfind : ∀ (L : List ℝ), (∃ t ∈ L, (G.ellipsoidTestW wind W t).isSome) →
        ∃ (i : ℕ) (hi : i < L.length) (x : E → ℝ),
          L.findSome? (fun t ↦ G.ellipsoidTestW wind W t) = some x ∧
          G.ellipsoidTestW wind W (L[i]'hi) = some x ∧
          ∀ j : ℕ, (hj : j < i) → G.ellipsoidTestW wind W (L[j]'(lt_trans hj hi)) = none := by
      intro L
      induction L with
      | nil => intro ⟨_, hm, _⟩; cases hm
      | cons a ts ih =>
        intro hex
        cases ha : G.ellipsoidTestW wind W a with
        | some x =>
          refine ⟨0, by simp, x, by simp [List.findSome?, ha], ha, fun j hj ↦ by omega⟩
        | none =>
          have hex' : ∃ t ∈ ts, (G.ellipsoidTestW wind W t).isSome := by
            obtain ⟨t, ht, hsome⟩ := hex
            rcases List.mem_cons.mp ht with rfl | ht'
            · simp [ha] at hsome
            · exact ⟨t, ht', hsome⟩
          obtain ⟨i, hi, x, hres, hget, hprev⟩ := ih hex'
          refine ⟨i + 1, by simp [hi], x, by simp [List.findSome?, ha, hres], by simpa using hget,
            fun j hj ↦ ?_⟩
          cases j with
          | zero => simpa using ha
          | succ j' => simpa using hprev j' (by omega)
    let L := doublingThresholdsW E
    have hlast_mem : (2 : ℝ) ^ (Nat.log 2 (Fintype.card E) + 1) ∈ L :=
      List.mem_cons_of_mem 0 (List.mem_map.mpr
        ⟨Nat.log 2 (Fintype.card E) + 1, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)
    have hcost_le_last : ∑ e : E, xStar e ≤ (2 : ℝ) ^ (Nat.log 2 (Fintype.card E) + 1) := by
      have hlt : (Fintype.card E : ℝ) < (2 : ℝ) ^ (Nat.log 2 (Fintype.card E) + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by omega) (Fintype.card E)
      linarith
    have hex_some : ∃ t ∈ L, (G.ellipsoidTestW wind W t).isSome := by
      obtain ⟨y, hy, _⟩ := G.ellipsoidTestW_isSome_of_feasible hW hw hx hcost_le_last
      exact ⟨_, hlast_mem, by simp [hy]⟩
    obtain ⟨i, hi, x₀, hfind_eq, hget_eq, hprev_none⟩ := hfind L hex_some
    have hx₀_mem : x₀ ∈ G.relaxedPolytopeW wind W (L[i]'hi) := G.ellipsoidTestW_mem hW hget_eq
    obtain ⟨hcirc, hwind, hrep_cost⟩ := G.repairToCirculationW_spec hW hw hx₀_mem
    have hti_bound : L[i]'hi ≤ 2 * (∑ e : E, xStar e) + 1 := by
      cases i with
      | zero => have h0 : L[0]'hi = 0 := rfl; rw [h0]; linarith
      | succ j =>
        cases j with
        | zero =>
          have h1 : L[1]'hi = 1 := by simp [L, doublingThresholdsW]
          rw [h1]; linarith
        | succ k =>
          have hval_curr : L[k + 2]'hi = (2 : ℝ) ^ (k + 1) := by simp [L, doublingThresholdsW]
          have hval_prev : L[k + 1]'(by omega) = (2 : ℝ) ^ k := by simp [L, doublingThresholdsW]
          have hnone_prev := hprev_none (k + 1) (by omega)
          rw [hval_prev] at hnone_prev
          have hgt : (2 : ℝ) ^ k < ∑ e : E, xStar e := by
            by_contra hle; push Not at hle
            obtain ⟨y, hy, _⟩ := G.ellipsoidTestW_isSome_of_feasible hW hw hx hle
            rw [hnone_prev] at hy; cases hy
          rw [hval_curr, pow_succ]; linarith
    refine ⟨G.repairToCirculationW x₀, ?_, hcirc, hwind, by linarith⟩
    unfold solveCirculationLPBounded
    rw [ite_eq_left hE, hfind_eq]
  · have hQ_empty : ∀ _q : Q, False := fun q ↦ by
      have h1 := (isLPFeasible_iff.mp hx).2.2 q
      have h0 : (Finset.univ : Finset E) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ hE ⟨e⟩
      rw [h0, Finset.sum_empty] at h1; linarith
    refine ⟨0, ?_, isCirculation_iff.mpr ⟨fun _ ↦ le_refl 0, fun u ↦ G.div_zero u⟩,
      fun q ↦ (hQ_empty q).elim, ?_⟩
    · unfold solveCirculationLPBounded; rw [ite_eq_right hE, ite_eq_left hQ_empty]
    · have h0 : (Finset.univ : Finset E) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ hE ⟨e⟩
      simp [h0]

end BoundedEllipsoidSolver

end PairedDigraph

end Papers.arxiv_2402_17322
