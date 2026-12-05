module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2410_15329.MarkovGame

/-!
# `MeshItUp` Partitioning and Two-Stage MILP Reduction

This module formalizes the `MeshItUp` partitioning algorithm, the mixed-integer linear
programming framework (`\label{sec:background}`,
Definition 3.1), the two-stage reduction from strict homogeneous linear inequalities to closed
`ε`-tightened constraints (`\label{sec:second-reduction}`, Theorem `\ref{thm:eq-opt-obj}`), and
the one-step decomposed lower-bound identity (`\label{sec:distr-opt}`, `\eqref{eqn:break-up-milp}`)
from Sections 2.1, 3, 4, and 5.3 of He and Holmes (`arXiv:2410.15329`).

## Main declarations

* `Papers.arxiv_2410_15329.strictOrderRegion`, `Papers.arxiv_2410_15329.deltaSum`,
  `Papers.arxiv_2410_15329.thresholdAlpha`: the target cone `V = {(x, y, z) | 0 < x < y < z}`
  (`\eqref{eqn:V}`), cumulative `n`-round difference `Δ_n(x, y, z)` (`\eqref{eqn:dn}`), and
  tail threshold `α_n = (1 / 2)^n (4 / 5)`.
* `Papers.arxiv_2410_15329.finite_range_deltaSum`,
  `Papers.arxiv_2410_15329.deltaSum_gt_of_partition`: finiteness of the range of `Δ_n` and
  cell-wise verification soundness for `MeshItUp`.
* `Papers.arxiv_2410_15329.milpFeasibleSet`, `Papers.arxiv_2410_15329.milpOptVal`,
  `Papers.arxiv_2410_15329.milpOptVal_ge_of_lowerBound`: general MILP feasibility and
  branch-and-bound lower-bound soundness on `Matrix.halfspacePolyhedron` and `mixedIntPoints`
  (`\eqref{eqn:milp}`).
* `Papers.arxiv_2410_15329.exists_subregion_deltaSum_le_iff_sInf_le`,
  `Papers.arxiv_2410_15329.origFeasibleSet_eq_empty_iff`: constrained optimization and MILP
  infeasibility equivalences (`\label{cor:milp_red}`, `\eqref{milp:origLP}`).
* `Papers.arxiv_2410_15329.strictHomOptVal_eq_tightenedHomOptVal`,
  `Papers.arxiv_2410_15329.strictHomCone_nonempty_iff_tightenedHomCone_nonempty`: equality of
  optimal values and feasibility equivalence between strict
  homogeneous cone constraints (`\eqref{milp:origLP}`) and `ε`-tightened non-strict constraints
  (`\eqref{milp: reducedLP}`).
* `Papers.arxiv_2410_15329.deltaSum_sub_alpha_succ`,
  `Papers.arxiv_2410_15329.deltaSum_succ_gt_alpha_of_decomposed_bounds`: the one-step MILP
  decomposition identity (`\eqref{eqn:break-up-milp}`) and parallel lower-bound criterion.

## Source correspondence

* `\eqref{eqn:V}`, `\eqref{eqn:dn}`: `strictOrderRegion`, `deltaSum`, `thresholdAlpha`.
* `\label{sec:mesh}`, `\eqref{eqn:mesh-ineq}`: `finite_range_deltaSum`,
  `deltaSum_gt_of_partition`, `loseProb_gt_of_deltaSum_gt_alpha`.
* `\label{sec:background}`, Definition 3.1 (`\eqref{eqn:milp}`): `milpFeasibleSet`, `milpOptVal`,
  `IsMILPOptimal`, `milpOptVal_ge_of_lowerBound`.
* `\label{cor:milp_red}` & Corollary: `exists_subregion_deltaSum_le_iff_sInf_le`,
  `forall_deltaSum_gt_of_sInf_gt`.
* `\eqref{milp:origLP}` & Lemma (Section 4.1.2): `origFeasibleSet`, `origFeasibleSet_eq_empty_iff`.
* `\label{sec:second-reduction}`, `\eqref{milp: reducedLP}`, `\label{thm:eq-opt-obj}` & Corollary:
  `strictHomCone`, `tightenedHomCone`, `strictHomOptVal_eq_tightenedHomOptVal`,
  `strictHomCone_nonempty_iff_tightenedHomCone_nonempty`.
* `\label{sec:distr-opt}`, `\eqref{eqn:break-up-milp}`: `deltaSum_sub_alpha_succ`,
  `deltaSum_succ_gt_alpha_of_decomposed_bounds`.
* `\label{sec:adapt-algo}` & Section 5.3.1: `generalized_loseProb_gt_of_deltaSum`,
  `int_linear_lt_iff_le_sub_one`.

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_15329

/-! ### 1. Target region `V`, cumulative difference `Δ_n`, and threshold `α_n` -/

/-- The strict-order region `V = {(x, y, z) ∈ ℝ³ | 0 < x < y < z}` (`\eqref{eqn:V}`). -/
def strictOrderRegion : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2}

/-- Membership characterization for `strictOrderRegion`. -/
@[simp, grind =]
lemma mem_strictOrderRegion_iff {p : ℝ × ℝ × ℝ} :
    p ∈ strictOrderRegion ↔ 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 :=
  Iff.rfl

/-- Cumulative `n`-round elimination-probability difference
`Δ_n(x, y, z) = ∑_{j=1}^n h_j(x, y, z) - ∑_{j=1}^n h_j(y, x, z)` (`\eqref{eqn:dn}`). -/
@[expose] noncomputable def deltaSum (n : ℕ) (x y z : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, roundElimFormula (j + 1) x y z) -
    (∑ j ∈ Finset.range n, roundElimFormula (j + 1) y x z)

/-- Defining equation for `deltaSum`. -/
lemma deltaSum_def (n : ℕ) (x y z : ℝ) :
    deltaSum n x y z =
      (∑ j ∈ Finset.range n, roundElimFormula (j + 1) x y z) -
        (∑ j ∈ Finset.range n, roundElimFormula (j + 1) y x z) := rfl

/-- Tail-bound threshold `α_n = (1 / 2)^n (4 / 5)`. -/
@[expose] noncomputable def thresholdAlpha (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n * (4 / 5)

/-- Defining equation for `thresholdAlpha`. -/
lemma thresholdAlpha_def (n : ℕ) :
    thresholdAlpha n = (1 / 2 : ℝ) ^ n * (4 / 5) := rfl

/-- Positive scale invariance of `deltaSum`: `Δ_n(kx, ky, kz) = Δ_n(x, y, z)` for `k > 0`. -/
theorem deltaSum_smul {k : ℝ} (hk : 0 < k) (n : ℕ) (x y z : ℝ) :
    deltaSum n (k * x) (k * y) (k * z) = deltaSum n x y z := by
  simp only [deltaSum, roundElimFormula_smul hk]

/-- If `Δ_n(x, y, z) > α_n` at positive initial stacks `(x, y, z)`, then `f(x, y, z) > f(y, x, z)`.
-/
theorem loseProb_gt_of_deltaSum_gt_alpha {n : ℕ} {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hgt : thresholdAlpha n < deltaSum n x y z) :
    loseProb y x z < loseProb x y z := by
  have htrunc := loseProb_sub_loseProb_ge hx hy hz hy hx hz n
  rw [Finset.sum_sub_distrib] at htrunc
  change deltaSum n x y z - thresholdAlpha n ≤ loseProb x y z - loseProb y x z at htrunc
  linarith

/-! ### 2. Finite-value property and `MeshItUp` partitioning soundness -/

/-- For every fixed `n : ℕ`, `roundElimFormula n` takes only finitely many distinct values on `ℝ³`.
-/
theorem finite_range_roundElimFormula (n : ℕ) :
    (Set.range fun p : ℝ × ℝ × ℝ ↦ roundElimFormula n p.1 p.2.1 p.2.2).Finite := by
  induction n with
  | zero =>
    have hsub : (Set.range fun p : ℝ × ℝ × ℝ ↦ roundElimFormula 0 p.1 p.2.1 p.2.2) ⊆ {0} := by
      rintro _ ⟨p, rfl⟩; simp [roundElimFormula_zero]
    exact (Set.finite_singleton 0).subset hsub
  | succ m ih =>
    cases m with
    | zero =>
      have hsub : (Set.range fun p : ℝ × ℝ × ℝ ↦ roundElimFormula 1 p.1 p.2.1 p.2.2) ⊆
          {0, 1 / 6, 1 / 3} := by
        rintro _ ⟨⟨x, y, z⟩, rfl⟩
        simp only [roundElimFormula_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        split_ifs <;> norm_num
      exact (Set.toFinite _).subset hsub
    | succ k =>
      set S := Set.range fun p : ℝ × ℝ × ℝ ↦ roundElimFormula (k + 1) p.1 p.2.1 p.2.2
      let comb : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ := fun q ↦
        (1 / 6 : ℝ) * (q.1.1.1 + q.1.1.2 + q.1.2.1 + q.1.2.2 + q.2.1 + q.2.2)
      have hfin : (insert (0 : ℝ) (comb '' ((S ×ˢ S) ×ˢ (S ×ˢ S)) ×ˢ (S ×ˢ S))).Finite :=
        (((ih.prod ih).prod (ih.prod ih)).prod (ih.prod ih)).image comb |>.insert 0
      refine hfin.subset ?_
      rintro _ ⟨⟨a, b, c⟩, rfl⟩
      simp only [roundElimFormula_succ_succ, Set.mem_insert_iff, Set.mem_image, Set.mem_prod]
      split_ifs with hp
      · right
        refine ⟨(((roundElimFormula (k + 1) (2 * a) (b - a) c,
          roundElimFormula (k + 1) (2 * a) b (c - a)),
          (roundElimFormula (k + 1) (a - b) (2 * b) c,
          roundElimFormula (k + 1) a (2 * b) (c - b))),
          (roundElimFormula (k + 1) (a - c) b (2 * c),
          roundElimFormula (k + 1) a (b - c) (2 * c))), ?_, rfl⟩
        exact ⟨⟨⟨⟨(2 * a, b - a, c), rfl⟩, ⟨(2 * a, b, c - a), rfl⟩⟩,
          ⟨⟨(a - b, 2 * b, c), rfl⟩, ⟨(a, 2 * b, c - b), rfl⟩⟩⟩,
          ⟨⟨(a - c, b, 2 * c), rfl⟩, ⟨(a, b - c, 2 * c), rfl⟩⟩⟩
      · left; rfl

/-- For every fixed `n : ℕ`, `deltaSum n` takes only finitely many distinct values on `ℝ³`
(Section 2, line 242). -/
theorem finite_range_deltaSum (n : ℕ) :
    (Set.range fun p : ℝ × ℝ × ℝ ↦ deltaSum n p.1 p.2.1 p.2.2).Finite := by
  induction n with
  | zero =>
    have hsub : (Set.range fun p : ℝ × ℝ × ℝ ↦ deltaSum 0 p.1 p.2.1 p.2.2) ⊆ {0} := by
      rintro _ ⟨p, rfl⟩; simp [deltaSum]
    exact (Set.finite_singleton 0).subset hsub
  | succ m ih =>
    set A := Set.range fun p : ℝ × ℝ × ℝ ↦ deltaSum m p.1 p.2.1 p.2.2
    set B := Set.range fun p : ℝ × ℝ × ℝ ↦ roundElimFormula (m + 1) p.1 p.2.1 p.2.2
    let stepFn : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1 + q.1.2 - q.2
    have hfin : (stepFn '' ((A ×ˢ B) ×ˢ B)).Finite :=
      ((ih.prod (finite_range_roundElimFormula (m + 1))).prod
        (finite_range_roundElimFormula (m + 1))).image stepFn
    refine hfin.subset ?_
    rintro _ ⟨⟨x, y, z⟩, rfl⟩
    refine ⟨((deltaSum m x y z, roundElimFormula (m + 1) x y z),
      roundElimFormula (m + 1) y x z),
      ⟨⟨⟨(x, y, z), rfl⟩, ⟨(x, y, z), rfl⟩⟩, ⟨(y, x, z), rfl⟩⟩, ?_⟩
    simp only [stepFn, deltaSum, Finset.sum_range_succ]
    ring

/-- Correctness of the `MeshItUp` cell-partition check (`\label{alg:mesh}`,
`\eqref{eqn:mesh-ineq}`): if a finite collection of regions covers `V` and `Δ_n > α_n` on every
cell `V ∩ R i`, then `Δ_n > α_n` throughout `V`. -/
theorem deltaSum_gt_of_partition {ι : Type*} {V : Set (ℝ × ℝ × ℝ)} {R : ι → Set (ℝ × ℝ × ℝ)}
    {n : ℕ} (hcov : V ⊆ ⋃ i : ι, R i)
    (hcell : ∀ i : ι, ∀ p ∈ V ∩ R i, thresholdAlpha n < deltaSum n p.1 p.2.1 p.2.2) :
    ∀ p ∈ V, thresholdAlpha n < deltaSum n p.1 p.2.1 p.2.2 := by
  intro p hpV
  obtain ⟨i, hpR⟩ := Set.mem_iUnion.mp (hcov hpV)
  exact hcell i p ⟨hpV, hpR⟩

/-! ### 3. General MILP formulation and branch-and-bound lower-bound soundness (Section 3) -/

/-- Feasible set of the mixed-integer linear program `MILP = (A, b, c, I)` (`\eqref{eqn:milp}`):
`{x ∈ ℝⁿ | A x ≤ b ∧ ∀ j ∈ I, x_j ∈ ℤ}`, defined directly on `Matrix.halfspacePolyhedron` and
`mixedIntPoints`. -/
def milpFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Set (Fin n)) : Set (Fin n → ℝ) :=
  A.halfspacePolyhedron b ∩ mixedIntPoints I

/-- Optimal objective value `c* = inf {cᵀ x | x ∈ milpFeasibleSet A b I}` of a minimization MILP
(`\eqref{eqn:milp}`). -/
noncomputable def milpOptVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (I : Set (Fin n)) : ℝ :=
  sInf ((fun x ↦ c ⬝ᵥ x) '' milpFeasibleSet A b I)

/-- A vector `x*` is an optimal solution of `MILP = (A, b, c, I)` if it is feasible and minimizes
`cᵀ x` over all feasible solutions (`\eqref{eqn:milp}`). -/
def IsMILPOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (I : Set (Fin n)) (xStar : Fin n → ℝ) : Prop :=
  xStar ∈ milpFeasibleSet A b I ∧ ∀ x ∈ milpFeasibleSet A b I, c ⬝ᵥ xStar ≤ c ⬝ᵥ x

/-- An optimal solution achieves `milpOptVal`. -/
theorem milpOptVal_eq_of_isMILPOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {I : Set (Fin n)} {xStar : Fin n → ℝ}
    (hopt : IsMILPOptimal A b c I xStar) :
    milpOptVal A b c I = c ⬝ᵥ xStar := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨c ⬝ᵥ xStar, ?_⟩ ⟨xStar, hopt.1, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hopt.2 x hx
  · refine le_csInf ⟨c ⬝ᵥ xStar, ⟨xStar, hopt.1, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hopt.2 x hx

/-- Branch-and-bound / relaxation lower-bound guarantee (Section 3.1, lines 430–432): if the MILP
is feasible and every feasible point satisfies `L ≤ cᵀ x`, then `L ≤ milpOptVal A b c I`. -/
theorem milpOptVal_ge_of_lowerBound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {I : Set (Fin n)} {L : ℝ}
    (hne : (milpFeasibleSet A b I).Nonempty)
    (hlb : ∀ x ∈ milpFeasibleSet A b I, L ≤ c ⬝ᵥ x) :
    L ≤ milpOptVal A b c I := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine le_csInf ⟨c ⬝ᵥ x₀, ⟨x₀, hx₀, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hlb x hx

/-! ### 4. Constrained optimization reduction & MILP infeasibility equivalence (Section 4.1) -/

/-- Attainment of the minimum of `Δ_n` over any nonempty region `V ⊆ ℝ³` (follows from
`finite_range_deltaSum`). -/
theorem exists_isLeast_deltaSum {V : Set (ℝ × ℝ × ℝ)} (hV : V.Nonempty) (n : ℕ) :
    ∃ pStar ∈ V, ∀ p ∈ V, deltaSum n pStar.1 pStar.2.1 pStar.2.2 ≤ deltaSum n p.1 p.2.1 p.2.2 := by
  set S := (fun p : ℝ × ℝ × ℝ ↦ deltaSum n p.1 p.2.1 p.2.2) '' V
  have hSfin : S.Finite :=
    (finite_range_deltaSum n).subset (Set.image_subset_range _ V)
  have hSne : S.Nonempty := hV.image _
  obtain ⟨v, hvS, hvmin⟩ := hSfin.exists_minimalFor id S hSne
  obtain ⟨pStar, hpV, rfl⟩ := hvS
  refine ⟨pStar, hpV, fun p hp ↦ ?_⟩
  by_contra! hlt
  exact not_le_of_gt hlt (hvmin ⟨p, hp, rfl⟩ hlt.le)

/-- Constrained optimization reduction: for a nonempty region `V`,
there exists a nonempty subregion `R ⊆ V` on which `Δ_n ≤ α_n` if and only if
`inf_{p ∈ V} Δ_n(p) ≤ α_n`. -/
theorem exists_subregion_deltaSum_le_iff_sInf_le {V : Set (ℝ × ℝ × ℝ)} (hV : V.Nonempty) (n : ℕ) :
    (∃ R ⊆ V, R.Nonempty ∧ ∀ p ∈ R, deltaSum n p.1 p.2.1 p.2.2 ≤ thresholdAlpha n) ↔
      sInf ((fun p : ℝ × ℝ × ℝ ↦ deltaSum n p.1 p.2.1 p.2.2) '' V) ≤ thresholdAlpha n := by
  obtain ⟨pStar, hpV, hmin⟩ := exists_isLeast_deltaSum hV n
  have hinf : sInf ((fun p : ℝ × ℝ × ℝ ↦ deltaSum n p.1 p.2.1 p.2.2) '' V) =
      deltaSum n pStar.1 pStar.2.1 pStar.2.2 := by
    refine le_antisymm (csInf_le ⟨deltaSum n pStar.1 pStar.2.1 pStar.2.2, ?_⟩ ⟨pStar, hpV, rfl⟩)
      (le_csInf ⟨deltaSum n pStar.1 pStar.2.1 pStar.2.2, ⟨pStar, hpV, rfl⟩⟩ ?_)
    · rintro _ ⟨p, hp, rfl⟩; exact hmin p hp
    · rintro _ ⟨p, hp, rfl⟩; exact hmin p hp
  rw [hinf]
  constructor
  · rintro ⟨R, hRV, ⟨p₀, hp₀⟩, hle⟩
    exact (hmin p₀ (hRV hp₀)).trans (hle p₀ hp₀)
  · intro hle
    exact ⟨{pStar}, Set.singleton_subset_iff.mpr hpV, Set.singleton_nonempty pStar,
      fun p hp ↦ (Set.mem_singleton_iff.mp hp) ▸ hle⟩

/-- Corollary (`\label{cor:milp_red}` corollary, lines 505–510): if `min_{p ∈ V} Δ_n(p) > α_n`,
then `Δ_n(p) > α_n` for all `p ∈ V`. -/
theorem forall_deltaSum_gt_of_sInf_gt {V : Set (ℝ × ℝ × ℝ)} (hV : V.Nonempty) {n : ℕ}
    (hgt : thresholdAlpha n < sInf ((fun p : ℝ × ℝ × ℝ ↦ deltaSum n p.1 p.2.1 p.2.2) '' V)) :
    ∀ p ∈ V, thresholdAlpha n < deltaSum n p.1 p.2.1 p.2.2 := by
  intro p hp
  by_contra! hle
  have hsub := (exists_subregion_deltaSum_le_iff_sInf_le hV n).mp
    ⟨{p}, Set.singleton_subset_iff.mpr hp, Set.singleton_nonempty p,
      fun q hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hle⟩
  linarith

/-- Feasible region `{p ∈ V | Δ_n(p) ≤ α_n}` of the first-stage optimization problem
(`\eqref{milp:origLP}`). -/
def origFeasibleSet (V : Set (ℝ × ℝ × ℝ)) (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p ∈ V | deltaSum n p.1 p.2.1 p.2.2 ≤ thresholdAlpha n}

/-- Infeasibility equivalence (Section 4.1.2 Lemma, lines 531–541): the first-stage problem
`\eqref{milp:origLP}` is infeasible if and only if `Δ_n(p) > α_n` for every `p ∈ V`. -/
theorem origFeasibleSet_eq_empty_iff (V : Set (ℝ × ℝ × ℝ)) (n : ℕ) :
    origFeasibleSet V n = ∅ ↔ ∀ p ∈ V, thresholdAlpha n < deltaSum n p.1 p.2.1 p.2.2 := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [origFeasibleSet, Set.mem_ofPred_eq, not_and, not_le]

/-! ### 5. Two-stage reduction: strict vs. `ε`-tightened homogeneous cones -/

/-- Evaluation of a homogeneous linear form `a x + b y + c z` at `(x, y, z) ∈ ℝ³`. -/
def homLinEval (l : ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  l.1 * p.1 + l.2.1 * p.2.1 + l.2.2 * p.2.2

/-- `homLinEval` is positively homogeneous of degree 1. -/
lemma homLinEval_smul (l : ℝ × ℝ × ℝ) (k : ℝ) (p : ℝ × ℝ × ℝ) :
    homLinEval l (k * p.1, k * p.2.1, k * p.2.2) = k * homLinEval l p := by
  simp only [homLinEval]; ring

/-- Homogeneous polyhedral cone defined by strict linear inequalities `l(p) > 0` (`l ∈ S`) and
non-strict linear inequalities `l(p) ≥ 0` (`l ∈ N`), modeling `\eqref{milp:origLP}`. -/
def strictHomCone (S N : Finset (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {p | (∀ l ∈ S, 0 < homLinEval l p) ∧ (∀ l ∈ N, 0 ≤ homLinEval l p)}

/-- Closed `ε`-tightened polyhedral cone defined by non-strict inequalities `l(p) ≥ ε` (`l ∈ S`)
and `l(p) ≥ 0` (`l ∈ N`), modeling `\eqref{milp: reducedLP}`. -/
def tightenedHomCone (S N : Finset (ℝ × ℝ × ℝ)) (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (∀ l ∈ S, ε ≤ homLinEval l p) ∧ (∀ l ∈ N, 0 ≤ homLinEval l p)}

/-- For `ε > 0`, every point of `tightenedHomCone S N ε` lies in `strictHomCone S N`. -/
lemma tightenedHomCone_subset_strictHomCone {S N : Finset (ℝ × ℝ × ℝ)} {ε : ℝ} (hε : 0 < ε) :
    tightenedHomCone S N ε ⊆ strictHomCone S N :=
  fun _ ⟨hS, hN⟩ ↦ ⟨fun l hl ↦ lt_of_lt_of_le hε (hS l hl), hN⟩

/-- Positive ray rescaling: for any `ε > 0` and any `p ∈ strictHomCone S N`, there exists `k > 0`
such that `(k * p.1, k * p.2.1, k * p.2.2) ∈ tightenedHomCone S N ε` (lines 625–651). -/
lemma exists_scale_mem_tightenedHomCone {S N : Finset (ℝ × ℝ × ℝ)} {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ strictHomCone S N) :
    ∃ k : ℝ, 0 < k ∧ (k * p.1, k * p.2.1, k * p.2.2) ∈ tightenedHomCone S N ε := by
  by_cases hS : S.Nonempty
  · let k : ℝ := S.sup' hS fun l ↦ ε / homLinEval l p
    obtain ⟨l₀, hl₀S, hl₀eq⟩ := Finset.exists_mem_eq_sup' hS fun l ↦ ε / homLinEval l p
    have hk_pos : 0 < k := by
      dsimp only [k]
      rw [hl₀eq]
      exact div_pos hε (hp.1 l₀ hl₀S)
    refine ⟨k, hk_pos, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · rw [homLinEval_smul]
      have hpos : 0 < homLinEval l p := hp.1 l hl
      have hle : ε / homLinEval l p ≤ k := Finset.le_sup' (fun m ↦ ε / homLinEval m p) hl
      exact (div_le_iff₀ hpos).mp hle
    · rw [homLinEval_smul]
      exact mul_nonneg hk_pos.le (hp.2 l hl)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨1, zero_lt_one, fun _ hl ↦ by simp at hl, fun l hl ↦ ?_⟩
    simpa [homLinEval_smul] using hp.2 l hl

/-- Equality of optimal objective values: for any `ε > 0`, any scale-
invariant objective `obj`, and any scale-invariant side predicate `P` (such as
`Δ_n(p) ≤ α_n` and indicator constraints), the infimum of `obj` over `strictHomCone S N` equals
the infimum of `obj` over `tightenedHomCone S N ε`. -/
theorem strictHomOptVal_eq_tightenedHomOptVal {S N : Finset (ℝ × ℝ × ℝ)} {ε : ℝ} (hε : 0 < ε)
    {obj : ℝ × ℝ × ℝ → ℝ} {P : ℝ × ℝ × ℝ → Prop}
    (hobj : ∀ {k : ℝ}, 0 < k → ∀ p : ℝ × ℝ × ℝ, obj (k * p.1, k * p.2.1, k * p.2.2) = obj p)
    (hP : ∀ {k : ℝ}, 0 < k → ∀ p : ℝ × ℝ × ℝ, P (k * p.1, k * p.2.1, k * p.2.2) ↔ P p) :
    sInf (obj '' {p ∈ strictHomCone S N | P p}) =
      sInf (obj '' {p ∈ tightenedHomCone S N ε | P p}) := by
  have himg : obj '' {p ∈ strictHomCone S N | P p} = obj '' {p ∈ tightenedHomCone S N ε | P p} := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨hpC, hpP⟩, rfl⟩
      obtain ⟨k, hk, hkpC⟩ := exists_scale_mem_tightenedHomCone hε hpC
      exact ⟨(k * p.1, k * p.2.1, k * p.2.2), ⟨hkpC, (hP hk p).mpr hpP⟩, hobj hk p⟩
    · rintro ⟨p, ⟨hpC, hpP⟩, rfl⟩
      exact ⟨p, ⟨tightenedHomCone_subset_strictHomCone hε hpC, hpP⟩, rfl⟩
  rw [himg]

/-- Feasibility equivalence (Section 4.1.3 Corollary, lines 662–667): for any `ε > 0` and any
scale-invariant side predicate `P`, the strict homogeneous program `\eqref{milp:origLP}` has a
feasible solution if and only if the `ε`-tightened closed program `\eqref{milp: reducedLP}` has a
feasible solution. -/
theorem strictHomCone_nonempty_iff_tightenedHomCone_nonempty {S N : Finset (ℝ × ℝ × ℝ)}
    {ε : ℝ} (hε : 0 < ε) {P : ℝ × ℝ × ℝ → Prop}
    (hP : ∀ {k : ℝ}, 0 < k → ∀ p : ℝ × ℝ × ℝ, P (k * p.1, k * p.2.1, k * p.2.2) ↔ P p) :
    {p ∈ strictHomCone S N | P p}.Nonempty ↔ {p ∈ tightenedHomCone S N ε | P p}.Nonempty := by
  constructor
  · rintro ⟨p, hpC, hpP⟩
    obtain ⟨k, hk, hkpC⟩ := exists_scale_mem_tightenedHomCone hε hpC
    exact ⟨(k * p.1, k * p.2.1, k * p.2.2), hkpC, (hP hk p).mpr hpP⟩
  · rintro ⟨p, hpC, hpP⟩
    exact ⟨p, tightenedHomCone_subset_strictHomCone hε hpC, hpP⟩

/-! ### 6. One-step MILP decomposition (`\eqref{eqn:break-up-milp}`) and generalizations -/

/-- Algebraic decomposition identity (`\eqref{eqn:break-up-milp}`):
`Δ_{n+1}(x, y, z) - α_{n+1} =
  (Δ_n(x, y, z) - α_n) + (h_{n+1}(x, y, z) - h_{n+1}(y, x, z)) + α_{n+1}`. -/
theorem deltaSum_sub_alpha_succ (n : ℕ) (x y z : ℝ) :
    deltaSum (n + 1) x y z - thresholdAlpha (n + 1) =
      (deltaSum n x y z - thresholdAlpha n) +
        (roundElimFormula (n + 1) x y z - roundElimFormula (n + 1) y x z) +
        thresholdAlpha (n + 1) := by
  simp only [deltaSum, thresholdAlpha, Finset.sum_range_succ]
  rw [pow_succ']
  ring

/-- Decomposed MILP lower-bound criterion (Section 4.1.4, lines 701–705): if
`Δ_n(x, y, z) - α_n ≥ Δ*`, `h_{n+1}(x, y, z) - h_{n+1}(y, x, z) ≥ β*`, and
`Δ* + β* + α_{n+1} > 0`, then `Δ_{n+1}(x, y, z) > α_{n+1}`. -/
theorem deltaSum_succ_gt_alpha_of_decomposed_bounds {n : ℕ} {x y z ΔStar βStar : ℝ}
    (h1 : ΔStar ≤ deltaSum n x y z - thresholdAlpha n)
    (h2 : βStar ≤ roundElimFormula (n + 1) x y z - roundElimFormula (n + 1) y x z)
    (hpos : 0 < ΔStar + βStar + thresholdAlpha (n + 1)) :
    thresholdAlpha (n + 1) < deltaSum (n + 1) x y z := by
  linarith [deltaSum_sub_alpha_succ n x y z]

/-- Generalized `MeshItUp` comparison criterion (`\label{sec:adapt-algo}`, lines 713–734):
for any positive linear combinations `(s₁, s₂, s₃)` and `(t₁, t₂, t₃)` of `(x, y, z)` on a cone `V`,
if `Δ_n(s₁, s₂, s₃) > α_n` for all `(x, y, z) ∈ V` (with `(s₁, s₂, s₃) = (x', y', z')` and
`(t₁, t₂, t₃) = (y', x', z')`), then `f(s₁, s₂, s₃) > f(t₁, t₂, t₃)`. -/
theorem generalized_loseProb_gt_of_deltaSum {V : Set (ℝ × ℝ × ℝ)} {n : ℕ}
    {s₁ s₂ s₃ : ℝ × ℝ × ℝ → ℝ}
    (hpos : ∀ p ∈ V, 0 < s₁ p ∧ 0 < s₂ p ∧ 0 < s₃ p)
    (hdelta : ∀ p ∈ V, thresholdAlpha n < deltaSum n (s₁ p) (s₂ p) (s₃ p)) :
    ∀ p ∈ V, loseProb (s₂ p) (s₁ p) (s₃ p) < loseProb (s₁ p) (s₂ p) (s₃ p) := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hpos p hp
  exact loseProb_gt_of_deltaSum_gt_alpha h1 h2 h3 (hdelta p hp)

/-- Integer fixed-sum tightening remark (Section 5.3.1, lines 821–825): for integers
`a, b, c, l, x, y, z : ℤ`, a strict linear inequality `a x + b y + c z < l` is equivalent to
the non-strict inequality `a x + b y + c z ≤ l - 1`. -/
theorem int_linear_lt_iff_le_sub_one (a b c l x y z : ℤ) :
    a * x + b * y + c * z < l ↔ a * x + b * y + c * z ≤ l - 1 := by
  omega

end Papers.arxiv_2410_15329
