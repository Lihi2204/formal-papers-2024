module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaun Fallat, Himanshu Gupta, Jephian C.-H.
   Lin, "Inverse Eigenvalue Problem for Laplacian Matrices of a Graph", arXiv:2411.00292,
   https://arxiv.org/abs/2411.00292, DOI: https://doi.org/10.1137/24m1714472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2411_00292.Defs

import Mathlib.Analysis.Convex.Extrema

/-!
# Quadratic Programming, Support Eligibility, and Exact Search for Minimum Variance

Formalization of the first half of Subsection 4.1 (`subs:qprog`) of Fallat, Gupta, and Lin
(`arXiv:2411.00292`, `IEPL.tex` lines 1163–1272): the quadratic programming formulation `pbm:m2`,
strict convexity and uniqueness of local/global minima for positive definite quadratic forms
(`prop:m2concave`, with both the `SimpleGraph.pathGraph 3` counterexample to the paper's concavity
inequality and the sharp strict-convexity repair), first-order KKT optimality on the feasible
simplex, the support eligibility characterization (`prop:supplocal`), uniqueness of the eligible
support (`IEPL.tex` lines 1247–1251), and the exact exhaustive support search algorithm
(`alg:allalpha`).

## Main declarations

- `quadForm_add_smul`, `quadForm_add_smul_min`: 1-dimensional quadratic expansion and minimizer
  (`obs:qformmin` algebraic core).
- `not_concaveOn_lineGraphM2_p3`, `exists_strictConvex_witness_lineGraphM2_p3`: counterexample on
  `feasibleRegion (SimpleGraph.pathGraph 3)` disproving both Mathlib `ConcaveOn` and the literal
  display inequality in `IEPL.tex` lines 1180–1189.
- `strictConvexOn_quadForm_of_posDef`, `existsUnique_isLocalMinOn_of_posDef`,
  `isMinOn_iff_isLocalMinOn_of_posDef`, `existsUnique_isMinOn_of_posDef`: sharp repaired
  `prop:m2concave` establishing strict convexity and unique local/global minimizers on any nonempty
  compact convex region (and specifically on `feasibleRegion G`).
- `nonempty_feasibleRegion`, `convex_feasibleRegion`, `isCompact_feasibleRegion`: geometric
  properties of the feasible simplex `feasibleRegion G`.
- `lineGraphM2Sub`, `lineGraphM2Off`, `IsSupportEligible`, `supportWeight`,
  `isLocalMinOn_feasibleRegion_iff_kkt`, `supportWeight_isMinOn`,
  `exists_isLocalMinOn_support_iff_isSupportEligible`, `supportWeight_unique_isLocalMinOn`:
  Proposition `prop:supplocal`.
- `existsUnique_isSupportEligible`, `exactSupportSearch`, `exactSupportSearch_isMinOn`: Remark
  `IEPL.tex:1247-1251` and Algorithm `alg:allalpha`.

## Source correspondence

Corresponds to Subsection 4.1 (`subs:qprog`, lines 1163–1272) of
`IEPL.tex` (`arXiv:2411.00292`). For the Double Star example,
Observation `obs:qformmin` directional formulas, Algorithm `alg:gd`, and the Gradient Descent
Convergence Theorem (`IEPL.tex` lines 1274–1379), see `DoubleStarGrad.lean`.

## Formalization notes

In `IEPL.tex` (`arXiv:2411.00292`, Subsection 4.1, lines 1180–1189, `prop:m2concave`), the paper
defines "concave (upward)" using the concavity inequality
$g((1 - s)x + s y) \ge (1 - s)g(x) + s g(y)$ and states that $f(w) = w^\top M_2 w$ is concave for
positive definite $M_2$. On `feasibleRegion (SimpleGraph.pathGraph 3)`, $f$ fails this inequality
(`not_concaveOn_lineGraphM2_p3`, `exists_strictConvex_witness_lineGraphM2_p3`), as the boundary
points $(2, 0)$ and $(0, 2)$ have value $16$ while their midpoint $(1, 1)$ has value $10 < 16$.
The intended property is strict convexity (`strictConvexOn_quadForm_of_posDef`), under which every
local minimum on a nonempty compact convex region is unique and globally minimal
(`existsUnique_isLocalMinOn_of_posDef`).
-/

public section

namespace Papers.arxiv_2411_00292

open Filter Finset Matrix SimpleGraph
open scoped Topology

/-! ### Quadratic form expansion (`obs:qformmin` algebraic core) and strict convexity -/

section QuadFormBasics

variable {ι : Type*} [Fintype ι]

private lemma continuous_sum_real {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Quadratic expansion `obs:qformmin` (first identity): for symmetric `M`,
`(w + t • d)ᵀ M (w + t • d) = wᵀ M w + 2 (wᵀ M d) t + (dᵀ M d) t²`. -/
theorem quadForm_add_smul {M : Matrix ι ι ℝ} (hM : M.IsSymm) (w d : ι → ℝ) (t : ℝ) :
    (w + t • d) ⬝ᵥ (M *ᵥ (w + t • d)) =
      w ⬝ᵥ (M *ᵥ w) + 2 * (w ⬝ᵥ (M *ᵥ d)) * t + (d ⬝ᵥ (M *ᵥ d)) * t ^ 2 := by
  have hsym : d ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ d) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym]
  ring

/-- `obs:qformmin` (1D minimization): for positive definite `M` and `d ≠ 0`, the quadratic
`t ↦ (w + t • d)ᵀ M (w + t • d)` attains its unique global minimum at
`t₀ = -(wᵀ M d) / (dᵀ M d)`. -/
theorem quadForm_add_smul_min {M : Matrix ι ι ℝ} (hM : M.PosDef) (w : ι → ℝ) {d : ι → ℝ}
    (hd : d ≠ 0) :
    let t₀ := -(w ⬝ᵥ (M *ᵥ d)) / (d ⬝ᵥ (M *ᵥ d))
    (∀ t : ℝ, (w + t₀ • d) ⬝ᵥ (M *ᵥ (w + t₀ • d)) ≤ (w + t • d) ⬝ᵥ (M *ᵥ (w + t • d))) ∧
      ∀ t : ℝ, (w + t • d) ⬝ᵥ (M *ᵥ (w + t • d)) =
        (w + t₀ • d) ⬝ᵥ (M *ᵥ (w + t₀ • d)) → t = t₀ := by
  have hsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have ha : 0 < d ⬝ᵥ (M *ᵥ d) := by simpa using hM.dotProduct_mulVec_pos hd
  set a := d ⬝ᵥ (M *ᵥ d)
  set b := w ⬝ᵥ (M *ᵥ d)
  set t₀ := -b / a
  have hdiff : ∀ t : ℝ, (w + t • d) ⬝ᵥ (M *ᵥ (w + t • d)) -
      (w + t₀ • d) ⬝ᵥ (M *ᵥ (w + t₀ • d)) = a * (t - t₀) ^ 2 := fun t ↦ by
    rw [quadForm_add_smul hsym w d t, quadForm_add_smul hsym w d t₀]
    have ha_ne : a ≠ 0 := ha.ne'
    dsimp only [t₀]
    field_simp [ha_ne]
    ring
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hnn : 0 ≤ a * (t - t₀) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    linarith [hdiff t]
  · have hzero : a * (t - t₀) ^ 2 = 0 := by linarith [hdiff t]
    have hsq : (t - t₀) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left ha.ne'
    linarith [sq_eq_zero_iff.mp hsq]

/-- Continuity of the quadratic form `w ↦ wᵀ M w`. -/
theorem continuous_quadForm (M : Matrix ι ι ℝ) :
    Continuous (fun w : ι → ℝ ↦ w ⬝ᵥ (M *ᵥ w)) := by
  have hdef : (fun w : ι → ℝ ↦ w ⬝ᵥ (M *ᵥ w)) =
      fun w ↦ ∑ i : ι, w i * ∑ j : ι, M i j * w j := by
    ext w; simp [dotProduct, mulVec]
  rw [hdef]
  exact continuous_sum_real Finset.univ fun i _ ↦ (continuous_apply i).mul <|
    continuous_sum_real Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- Repaired `prop:m2concave` (first part): if `M` is positive definite, then the quadratic form
`w ↦ wᵀ M w` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_quadForm_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    StrictConvexOn ℝ Set.univ (fun w : ι → ℝ ↦ w ⬝ᵥ (M *ᵥ w)) := by
  have hsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hba : a = 1 - b := by linarith
  have hcomb : a • x + b • y = x + b • (y - x) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hba]
    ring
  have hdiff_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hpos : 0 < (y - x) ⬝ᵥ (M *ᵥ (y - x)) := by
    simpa using hM.dotProduct_mulVec_pos hdiff_ne
  have hy_eq : y = x + (1 : ℝ) • (y - x) := by
    ext i; simp
  have h1 := quadForm_add_smul hsym x (y - x) b
  have h2 := quadForm_add_smul hsym x (y - x) 1
  rw [← hcomb] at h1
  rw [← hy_eq] at h2
  have hident : a * (x ⬝ᵥ (M *ᵥ x)) + b * (y ⬝ᵥ (M *ᵥ y)) -
      (a • x + b • y) ⬝ᵥ (M *ᵥ (a • x + b • y)) =
      a * b * ((y - x) ⬝ᵥ (M *ᵥ (y - x))) := by
    rw [h1, h2, hba]
    ring
  have hprod : 0 < a * b * ((y - x) ⬝ᵥ (M *ᵥ (y - x))) :=
    mul_pos (mul_pos ha hb) hpos
  simp only [smul_eq_mul]
  linarith

/-- Repaired `prop:m2concave` (second part, local minimizer uniqueness): for positive definite `M`
and any nonempty compact convex region `K`, there exists a unique local minimum of `w ↦ wᵀ M w`
on `K`, and it is also the global minimum on `K`. -/
theorem existsUnique_isLocalMinOn_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {K : Set (ι → ℝ)} (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    ∃! w, w ∈ K ∧ IsLocalMinOn (fun x ↦ x ⬝ᵥ (M *ᵥ x)) K w := by
  have hsc : StrictConvexOn ℝ K (fun x ↦ x ⬝ᵥ (M *ᵥ x)) :=
    (strictConvexOn_quadForm_of_posDef hM).subset (Set.subset_univ K) hKconv
  have hc : ConvexOn ℝ K (fun x ↦ x ⬝ᵥ (M *ᵥ x)) := hsc.convexOn
  obtain ⟨w₀, hw₀K, hw₀min⟩ := hKcomp.exists_isMinOn hKne (continuous_quadForm M).continuousOn
  refine ⟨w₀, ⟨hw₀K, hw₀min.isLocalMinOn⟩, fun w ⟨hwK, hwloc⟩ ↦ ?_⟩
  have hwmin : IsMinOn (fun x ↦ x ⬝ᵥ (M *ᵥ x)) K w :=
    IsMinOn.of_isLocalMinOn_of_convexOn hwK hwloc hc
  exact hsc.eq_of_isMinOn hwmin hw₀min hwK hw₀K

/-- On a convex set `K`, a local minimum of a positive definite quadratic form is a global minimum
on `K`. -/
theorem isMinOn_iff_isLocalMinOn_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {K : Set (ι → ℝ)} (hKconv : Convex ℝ K) {w : ι → ℝ} (hwK : w ∈ K) :
    IsMinOn (fun x ↦ x ⬝ᵥ (M *ᵥ x)) K w ↔ IsLocalMinOn (fun x ↦ x ⬝ᵥ (M *ᵥ x)) K w := by
  have hc : ConvexOn ℝ K (fun x ↦ x ⬝ᵥ (M *ᵥ x)) :=
    ((strictConvexOn_quadForm_of_posDef hM).subset (Set.subset_univ K) hKconv).convexOn
  exact ⟨fun h ↦ h.isLocalMinOn, fun h ↦ IsMinOn.of_isLocalMinOn_of_convexOn hwK h hc⟩

/-- Uniqueness of the global minimizer of a positive definite quadratic form on a nonempty compact
convex set `K`. -/
theorem existsUnique_isMinOn_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {K : Set (ι → ℝ)} (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    ∃! w, w ∈ K ∧ IsMinOn (fun x ↦ x ⬝ᵥ (M *ᵥ x)) K w := by
  obtain ⟨w₀, ⟨hw₀K, hw₀loc⟩, huniq⟩ := existsUnique_isLocalMinOn_of_posDef hM hKne hKcomp hKconv
  refine ⟨w₀, ⟨hw₀K, (isMinOn_iff_isLocalMinOn_of_posDef hM hKconv hw₀K).mpr hw₀loc⟩,
    fun w ⟨hwK, hwmin⟩ ↦ huniq w ⟨hwK, hwmin.isLocalMinOn⟩⟩

end QuadFormBasics

/-! ### Feasible simplex properties and `prop:m2concave` counterexample -/

section FeasibleRegionProps

variable {V : Type*} [Fintype V]

/-- The all-ones weight vector lies in `feasibleRegion G`. -/
theorem one_mem_feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 : G.edgeSet → ℝ) ∈ feasibleRegion G := by
  rw [mem_feasibleRegion_iff]
  refine ⟨?_, fun _ ↦ zero_le_one⟩
  simp [SimpleGraph.edgeFinset_card]

/-- `feasibleRegion G` is always nonempty. -/
theorem nonempty_feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj] :
    (feasibleRegion G).Nonempty :=
  ⟨1, one_mem_feasibleRegion G⟩

/-- `feasibleRegion G` is convex. -/
theorem convex_feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj] :
    Convex ℝ (feasibleRegion G) := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleRegion_iff] at hx hy ⊢
  refine ⟨?_, fun e ↦ add_nonneg (mul_nonneg ha (hx.2 e)) (mul_nonneg hb (hy.2 e))⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.1, hy.1]
  rw [← add_mul, hab, one_mul]

/-- `feasibleRegion G` is closed. -/
theorem isClosed_feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsClosed (feasibleRegion G) := by
  have heq : feasibleRegion G =
      {w : G.edgeSet → ℝ | ∑ e : G.edgeSet, w e = (G.edgeFinset.card : ℝ)} ∩
        ⋂ e : G.edgeSet, {w : G.edgeSet → ℝ | 0 ≤ w e} := by
    ext w
    simp [mem_feasibleRegion_iff]
  rw [heq]
  refine IsClosed.inter ?_
    (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e))
  exact isClosed_eq (continuous_sum_real Finset.univ fun e _ ↦ continuous_apply e) continuous_const

/-- `feasibleRegion G` is compact. -/
theorem isCompact_feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCompact (feasibleRegion G) := by
  set m : ℝ := (G.edgeFinset.card : ℝ)
  have hbox : IsCompact (Set.univ.pi fun _ : G.edgeSet ↦ Set.Icc (0 : ℝ) m) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_feasibleRegion G) fun w hw e _ ↦ ?_
  rw [mem_feasibleRegion_iff] at hw
  refine ⟨hw.2 e, ?_⟩
  change w e ≤ (G.edgeFinset.card : ℝ)
  rw [← hw.1]
  exact Finset.single_le_sum (fun e' _ ↦ hw.2 e') (Finset.mem_univ e)

/-- Repaired `prop:m2concave` specialized to `feasibleRegion G`: `w ↦ wᵀ M₂ w` has a unique local
minimum on `feasibleRegion G`, which is also its unique global minimum. -/
theorem existsUnique_isLocalMinOn_feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃! w, w ∈ feasibleRegion G ∧
      IsLocalMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w :=
  existsUnique_isLocalMinOn_of_posDef (posDef_lineGraphM2 G)
    (nonempty_feasibleRegion G) (isCompact_feasibleRegion G) (convex_feasibleRegion G)

/-- Uniqueness of the global minimizer of `w ↦ wᵀ M₂ w` on `feasibleRegion G`. -/
theorem existsUnique_isMinOn_feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃! w, w ∈ feasibleRegion G ∧
      IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w :=
  existsUnique_isMinOn_of_posDef (posDef_lineGraphM2 G)
    (nonempty_feasibleRegion G) (isCompact_feasibleRegion G) (convex_feasibleRegion G)

/-- **Source counterexample (literal display inequality, `IEPL.tex:1180-1189`)**:
On `feasibleRegion (SimpleGraph.pathGraph 3)`, there exist `x, y ∈ feasibleRegion (pathGraph 3)`
and `s ∈ [0, 1]` such that `f((1 - s) x + s y) < (1 - s) f(x) + s f(y)` where `f(w) = wᵀ M₂ w`,
directly refuting the paper's display inequality `IEPL.tex:1182`. Explicitly, `x = (2, 0)` and
`y = (0, 2)` satisfy `f(x) = f(y) = 16`, while at `s = 1/2` their midpoint `(1, 1)` has
`f = 10 < 16`. -/
theorem exists_strictConvex_witness_lineGraphM2_p3 :
    let G := SimpleGraph.pathGraph 3
    let f : (G.edgeSet → ℝ) → ℝ := fun w ↦ w ⬝ᵥ (lineGraphM2 G *ᵥ w)
    ∃ x ∈ feasibleRegion G, ∃ y ∈ feasibleRegion G, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - s) • x + s • y) < (1 - s) * f x + s * f y := by
  let G := SimpleGraph.pathGraph 3
  have he01 : s((0 : Fin 3), (1 : Fin 3)) ∈ G.edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; decide
  have he12 : s((1 : Fin 3), (2 : Fin 3)) ∈ G.edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; decide
  let e₁ : G.edgeSet := ⟨s(0, 1), he01⟩
  let e₂ : G.edgeSet := ⟨s(1, 2), he12⟩
  have hne : e₁ ≠ e₂ := by
    intro h
    have h1 : s((0 : Fin 3), (1 : Fin 3)) = s(1, 2) := congrArg Subtype.val h
    have h0 : (0 : Fin 3) ∈ s((1 : Fin 3), (2 : Fin 3)) := h1 ▸ Sym2.mem_mk_left 0 1
    simp [Sym2.mem_iff] at h0
  have huniv : (Finset.univ : Finset G.edgeSet) = {e₁, e₂} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.mk.injEq, e₁, e₂]
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp he
      rw [SimpleGraph.pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]
  have hcard : G.edgeFinset.card = 2 := by
    have h1 : G.edgeFinset.card = Fintype.card G.edgeSet := SimpleGraph.edgeFinset_card
    rw [h1, ← Finset.card_univ, huniv, Finset.card_pair hne]
  have hadj12 : G.lineGraph.Adj e₁ e₂ :=
    G.lineGraph_adj_iff_exists.mpr ⟨hne, 1, Sym2.mem_mk_right 0 1, Sym2.mem_mk_left 1 2⟩
  let w₁ : G.edgeSet → ℝ := fun e ↦ if e = e₁ then 2 else 0
  let w₂ : G.edgeSet → ℝ := fun e ↦ if e = e₂ then 2 else 0
  have hw₁ : w₁ ∈ feasibleRegion G := by
    rw [mem_feasibleRegion_iff]
    refine ⟨?_, fun e ↦ by by_cases h : e = e₁ <;> simp [w₁, h]⟩
    rw [huniv, Finset.sum_pair hne, hcard]
    simp [w₁, hne.symm]
  have hw₂ : w₂ ∈ feasibleRegion G := by
    rw [mem_feasibleRegion_iff]
    refine ⟨?_, fun e ↦ by by_cases h : e = e₂ <;> simp [w₂, h]⟩
    rw [huniv, Finset.sum_pair hne, hcard]
    simp [w₂, hne]
  have hq : ∀ w : G.edgeSet → ℝ,
      w ⬝ᵥ (lineGraphM2 G *ᵥ w) = 4 * (w e₁) ^ 2 + 2 * w e₁ * w e₂ + 4 * (w e₂) ^ 2 := fun w ↦ by
    simp only [dotProduct, mulVec]
    rw [huniv, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne,
      lineGraphM2_apply_diag G e₁, lineGraphM2_apply_diag G e₂,
      lineGraphM2_apply_of_adj G hadj12, lineGraphM2_apply_of_adj G hadj12.symm]
    ring
  refine ⟨w₁, hw₁, w₂, hw₂, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  dsimp only
  rw [hq, hq, hq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂, ↓reduceIte, hne, hne.symm]
  norm_num

/-- **Source counterexample (`IEPL.tex:1180-1189`, `prop:m2concave`)**:
On `feasibleRegion (SimpleGraph.pathGraph 3)`, the quadratic form `w ↦ wᵀ M₂ w` is **not**
concave (`¬ ConcaveOn ℝ ...`). -/
theorem not_concaveOn_lineGraphM2_p3 :
    ¬ ConcaveOn ℝ (feasibleRegion (SimpleGraph.pathGraph 3))
      (fun w ↦ w ⬝ᵥ (lineGraphM2 (SimpleGraph.pathGraph 3) *ᵥ w)) := by
  intro hconc
  obtain ⟨x, hx, y, hy, s, ⟨hs0, hs1⟩, hlt⟩ := exists_strictConvex_witness_lineGraphM2_p3
  have hge := hconc.2 hx hy (sub_nonneg.mpr hs1) hs0 (by ring)
  simp only [smul_eq_mul] at hge
  linarith

end FeasibleRegionProps

/-! ### Support eligibility and local minimum characterization (`prop:supplocal`) -/

section SupportEligibility

/-- Principal submatrix $M_2[\alpha]$ of `lineGraphM2 G` indexed by `α : Finset G.edgeSet`. -/
noncomputable def lineGraphM2Sub {V : Type*} (G : SimpleGraph V) (α : Finset G.edgeSet) :
    Matrix α α ℝ :=
  (lineGraphM2 G).submatrix (fun i : α ↦ i.1) (fun j : α ↦ j.1)

/-- Definitional equation for `lineGraphM2Sub`. -/
theorem lineGraphM2Sub_def {V : Type*} (G : SimpleGraph V) (α : Finset G.edgeSet) :
    lineGraphM2Sub G α = (lineGraphM2 G).submatrix (fun i : α ↦ i.1) (fun j : α ↦ j.1) := by
  rfl

/-- Entrywise evaluation of `lineGraphM2Sub`. -/
@[simp]
theorem lineGraphM2Sub_apply {V : Type*} (G : SimpleGraph V) (α : Finset G.edgeSet) (i j : α) :
    lineGraphM2Sub G α i j = lineGraphM2 G i.1 j.1 := by
  rfl

/-- Off-support block $M_2(\alpha]$ of `lineGraphM2 G` with rows outside `α` and columns in `α`. -/
noncomputable def lineGraphM2Off {V : Type*} (G : SimpleGraph V) (α : Finset G.edgeSet) :
    Matrix {e : G.edgeSet // e ∉ α} α ℝ :=
  (lineGraphM2 G).submatrix (fun i : {e : G.edgeSet // e ∉ α} ↦ i.1) (fun j : α ↦ j.1)

/-- Definitional equation for `lineGraphM2Off`. -/
theorem lineGraphM2Off_def {V : Type*} (G : SimpleGraph V) (α : Finset G.edgeSet) :
    lineGraphM2Off G α =
      (lineGraphM2 G).submatrix (fun i : {e : G.edgeSet // e ∉ α} ↦ i.1) (fun j : α ↦ j.1) := by
  rfl

/-- Entrywise evaluation of `lineGraphM2Off`. -/
@[simp]
theorem lineGraphM2Off_apply {V : Type*} (G : SimpleGraph V) (α : Finset G.edgeSet)
    (i : {e : G.edgeSet // e ∉ α}) (j : α) :
    lineGraphM2Off G α i j = lineGraphM2 G i.1 j.1 := by
  rfl

/-- `lineGraphM2Sub G α` is positive definite. -/
theorem posDef_lineGraphM2Sub {V : Type*} [Finite V] (G : SimpleGraph V) (α : Finset G.edgeSet) :
    (lineGraphM2Sub G α).PosDef :=
  (posDef_lineGraphM2 G).submatrix Subtype.val_injective

/-- `lineGraphM2Sub G α` is symmetric. -/
theorem isSymm_lineGraphM2Sub {V : Type*} (G : SimpleGraph V) (α : Finset G.edgeSet) :
    (lineGraphM2Sub G α).IsSymm :=
  (isSymm_lineGraphM2 G).submatrix _

/-- `lineGraphM2Sub G α` is invertible when `DecidableEq V` is available. -/
theorem isUnit_lineGraphM2Sub {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (α : Finset G.edgeSet) :
    IsUnit (lineGraphM2Sub G α) :=
  (posDef_lineGraphM2Sub G α).isUnit

/-- For nonempty `α`, `1ᵀ M₂[α]⁻¹ 1 > 0`. -/
theorem one_dotProduct_inv_lineGraphM2Sub_pos {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) {α : Finset G.edgeSet} (hα : α.Nonempty) :
    0 < (1 : α → ℝ) ⬝ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) := by
  obtain ⟨e, he⟩ := hα
  have h1ne : (1 : α → ℝ) ≠ 0 := by
    intro h
    have := congrFun h ⟨e, he⟩
    simp at this
  simpa using (posDef_lineGraphM2Sub G α).inv.dotProduct_mulVec_pos h1ne

/-- Eligibility of a support `α ⊆ E(G)` (`prop:supplocal` and `IEPL.tex:1245-1246`):
`α` is nonempty, `M₂[α]⁻¹ 1` is entrywise positive, and `M₂(α] M₂[α]⁻¹ 1` is entrywise `≥ 1`. -/
def IsSupportEligible {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (α : Finset G.edgeSet) : Prop :=
  α.Nonempty ∧
    (∀ i : α, 0 < ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) i) ∧
    (∀ i : {e : G.edgeSet // e ∉ α},
      1 ≤ (lineGraphM2Off G α *ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ))) i)

/-- Definitional equation for `IsSupportEligible`. -/
theorem isSupportEligible_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (α : Finset G.edgeSet) :
    IsSupportEligible G α =
      (α.Nonempty ∧
        (∀ i : α, 0 < ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) i) ∧
        (∀ i : {e : G.edgeSet // e ∉ α},
          1 ≤ (lineGraphM2Off G α *ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ))) i)) := by
  rfl

/-- Characterization of `IsSupportEligible`. -/
@[simp]
theorem isSupportEligible_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (α : Finset G.edgeSet) :
    IsSupportEligible G α ↔
      α.Nonempty ∧
        (∀ i : α, 0 < ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) i) ∧
        (∀ i : {e : G.edgeSet // e ∉ α},
          1 ≤ (lineGraphM2Off G α *ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ))) i) := by
  rfl

variable {V : Type*} [Fintype V]

/-- The candidate weight vector `w_α` (`IEPL.tex:1215, 1245`): on `e ∈ α`,
`k * (M₂[α]⁻¹ 1) e` with `k = m / (1ᵀ M₂[α]⁻¹ 1)`, and `0` outside `α`. -/
noncomputable def supportWeight [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Finset G.edgeSet) : G.edgeSet → ℝ :=
  fun e ↦
    if he : e ∈ α then
      ((G.edgeFinset.card : ℝ) / ((1 : α → ℝ) ⬝ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)))) *
        ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) ⟨e, he⟩
    else 0

/-- Definitional equation for `supportWeight`. -/
theorem supportWeight_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Finset G.edgeSet) :
    supportWeight G α = fun e ↦
      if he : e ∈ α then
        ((G.edgeFinset.card : ℝ) / ((1 : α → ℝ) ⬝ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)))) *
          ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) ⟨e, he⟩
      else 0 := by
  rfl

/-- Evaluation of `supportWeight G α` on `e ∈ α`. -/
theorem supportWeight_apply_of_mem [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Finset G.edgeSet} {e : G.edgeSet} (he : e ∈ α) :
    supportWeight G α e =
      ((G.edgeFinset.card : ℝ) / ((1 : α → ℝ) ⬝ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)))) *
        ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) ⟨e, he⟩ := by
  simp [supportWeight, he]

/-- Evaluation of `supportWeight G α` on `e ∉ α`. -/
theorem supportWeight_apply_of_not_mem [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Finset G.edgeSet} {e : G.edgeSet} (he : e ∉ α) :
    supportWeight G α e = 0 := by
  simp [supportWeight, he]

/-- First-order optimality criterion on `feasibleRegion G`: `w ∈ feasibleRegion G` is a local
(equivalently global) minimum of `x ↦ xᵀ M₂ x` on `feasibleRegion G` iff for every `i, j` with
`w j > 0`, `(M₂ w) j ≤ (M₂ w) i`. -/
theorem isLocalMinOn_feasibleRegion_iff_kkt (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : G.edgeSet → ℝ} (hw : w ∈ feasibleRegion G) :
    IsLocalMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w ↔
      ∀ i j : G.edgeSet, 0 < w j → (lineGraphM2 G *ᵥ w) j ≤ (lineGraphM2 G *ᵥ w) i := by
  classical
  rw [← isMinOn_iff_isLocalMinOn_of_posDef (posDef_lineGraphM2 G) (convex_feasibleRegion G) hw]
  have hsym := isSymm_lineGraphM2 G
  constructor
  · intro hmin i j hwj
    by_contra hlt
    push Not at hlt
    let d : G.edgeSet → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
    have hwd : w ⬝ᵥ (lineGraphM2 G *ᵥ d) = (lineGraphM2 G *ᵥ w) i - (lineGraphM2 G *ᵥ w) j := by
      have hcomm : w ⬝ᵥ (lineGraphM2 G *ᵥ d) = d ⬝ᵥ (lineGraphM2 G *ᵥ w) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
      rw [hcomm]
      simp [d, sub_dotProduct]
    have hwd_neg : w ⬝ᵥ (lineGraphM2 G *ᵥ d) < 0 := by linarith
    have hij : i ≠ j := by rintro rfl; linarith
    have hd_ne : d ≠ 0 := by
      intro h0
      have h0i := congrFun h0 i
      simp [d, hij] at h0i
    have hq_pos : 0 < d ⬝ᵥ (lineGraphM2 G *ᵥ d) := by
      simpa using (posDef_lineGraphM2 G).dotProduct_mulVec_pos hd_ne
    let t : ℝ := min (w j) (-(w ⬝ᵥ (lineGraphM2 G *ᵥ d)) / (d ⬝ᵥ (lineGraphM2 G *ᵥ d)))
    have ht_pos : 0 < t := lt_min hwj (div_pos (neg_pos.mpr hwd_neg) hq_pos)
    have ht_le_wj : t ≤ w j := min_le_left _ _
    have ht_le_opt : t ≤ -(w ⬝ᵥ (lineGraphM2 G *ᵥ d)) / (d ⬝ᵥ (lineGraphM2 G *ᵥ d)) :=
      min_le_right _ _
    have hmem : w + t • d ∈ feasibleRegion G := by
      rw [mem_feasibleRegion_iff] at hw ⊢
      refine ⟨?_, fun e ↦ ?_⟩
      · have hdsum : ∑ e : G.edgeSet, d e = 0 := by simp [d]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw.1, hdsum, mul_zero, add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, Pi.sub_apply, Pi.single_apply]
        by_cases hej : e = j
        · subst hej
          simp only [hij.symm, ↓reduceIte, zero_sub, mul_neg, mul_one]
          linarith
        · by_cases hei : e = i
          · subst hei
            simp only [↓reduceIte, hej, sub_zero, mul_one]
            linarith [hw.2 e]
          · simp [hei, hej, hw.2 e]
    have hle : w ⬝ᵥ (lineGraphM2 G *ᵥ w) ≤ (w + t • d) ⬝ᵥ (lineGraphM2 G *ᵥ (w + t • d)) :=
      hmin hmem
    have hexp := quadForm_add_smul hsym w d t
    have hneg : 2 * (w ⬝ᵥ (lineGraphM2 G *ᵥ d)) * t + (d ⬝ᵥ (lineGraphM2 G *ᵥ d)) * t ^ 2 < 0 := by
      have h1 : (d ⬝ᵥ (lineGraphM2 G *ᵥ d)) * t ≤ -(w ⬝ᵥ (lineGraphM2 G *ᵥ d)) :=
        (le_div_iff₀' hq_pos).mp ht_le_opt
      have h2 : 2 * (w ⬝ᵥ (lineGraphM2 G *ᵥ d)) + (d ⬝ᵥ (lineGraphM2 G *ᵥ d)) * t < 0 := by
        linarith
      nlinarith
    linarith
  · intro hkkt x hx
    change w ⬝ᵥ (lineGraphM2 G *ᵥ w) ≤ x ⬝ᵥ (lineGraphM2 G *ᵥ x)
    have hsub : 0 ≤ (x - w) ⬝ᵥ (lineGraphM2 G *ᵥ (x - w)) := by
      simpa using (posDef_lineGraphM2 G).posSemidef.dotProduct_mulVec_nonneg (x - w)
    have hlin : 0 ≤ (x - w) ⬝ᵥ (lineGraphM2 G *ᵥ w) := by
      rw [mem_feasibleRegion_iff] at hw hx
      by_cases hne : ∃ j : G.edgeSet, 0 < w j
      · obtain ⟨j₀, hj₀⟩ := hne
        set c := (lineGraphM2 G *ᵥ w) j₀
        have hc_eq : ∀ j : G.edgeSet, 0 < w j → (lineGraphM2 G *ᵥ w) j = c := fun j hj ↦
          le_antisymm (hkkt j₀ j hj) (hkkt j j₀ hj₀)
        have hc_le : ∀ i : G.edgeSet, c ≤ (lineGraphM2 G *ᵥ w) i := fun i ↦ hkkt i j₀ hj₀
        have hsum_eq : ∑ i : G.edgeSet, (x i - w i) * c = 0 := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hx.1, hw.1, sub_self, zero_mul]
        have hge : ∑ i : G.edgeSet, (x i - w i) * c ≤
            ∑ i : G.edgeSet, (x i - w i) * (lineGraphM2 G *ᵥ w) i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hwi : 0 < w i
          · rw [hc_eq i hwi]
          · have hwi0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw.2 i)
            rw [hwi0, sub_zero]
            exact mul_le_mul_of_nonneg_left (hc_le i) (hx.2 i)
        simpa [dotProduct, hsum_eq] using hge
      · push Not at hne
        have hw0 : w = 0 := funext fun e ↦ le_antisymm (hne e) (hw.2 e)
        simp [hw0]
    have hx_eq : x = w + (1 : ℝ) • (x - w) := by ext e; simp
    have hexp := quadForm_add_smul hsym w (x - w) 1
    rw [← hx_eq] at hexp
    have hcomm : w ⬝ᵥ (lineGraphM2 G *ᵥ (x - w)) = (x - w) ⬝ᵥ (lineGraphM2 G *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
    linarith

/-- Helper identity: for a vector `w` vanishing outside `α`, `lineGraphM2 G *ᵥ w` restricted to
`α` is `lineGraphM2Sub G α *ᵥ (fun j : α ↦ w j.1)`. -/
private lemma mulVec_lineGraphM2_eq_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Finset G.edgeSet} {w : G.edgeSet → ℝ} (hsupp : ∀ e : G.edgeSet, e ∉ α → w e = 0)
    (i : α) :
    (lineGraphM2 G *ᵥ w) i.1 = (lineGraphM2Sub G α *ᵥ (fun j : α ↦ w j.1)) i := by
  classical
  simp only [mulVec, dotProduct, lineGraphM2Sub, Matrix.submatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ α) fun e _ he ↦ by simp [hsupp e he]]
  exact (Finset.sum_coe_sort α fun e ↦ lineGraphM2 G i.1 e * w e).symm

/-- Helper identity: for a vector `w` vanishing outside `α`, `lineGraphM2 G *ᵥ w` evaluated at
`i ∉ α` is `lineGraphM2Off G α *ᵥ (fun j : α ↦ w j.1)`. -/
private lemma mulVec_lineGraphM2_eq_off (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Finset G.edgeSet} {w : G.edgeSet → ℝ} (hsupp : ∀ e : G.edgeSet, e ∉ α → w e = 0)
    (i : {e : G.edgeSet // e ∉ α}) :
    (lineGraphM2 G *ᵥ w) i.1 = (lineGraphM2Off G α *ᵥ (fun j : α ↦ w j.1)) i := by
  classical
  simp only [mulVec, dotProduct, lineGraphM2Off, Matrix.submatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ α) fun e _ he ↦ by simp [hsupp e he]]
  exact (Finset.sum_coe_sort α fun e ↦ lineGraphM2 G i.1 e * w e).symm

/-- When `IsSupportEligible G α` and `G` has at least one edge, `supportWeight G α` lies in
`feasibleRegion G`, has support `α`, and is a global (hence local) minimizer on
`feasibleRegion G`. -/
theorem supportWeight_isMinOn [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {α : Finset G.edgeSet} (helig : IsSupportEligible G α) :
    supportWeight G α ∈ feasibleRegion G ∧
      Function.support (supportWeight G α) = (α : Set G.edgeSet) ∧
      IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) (supportWeight G α) := by
  rcases helig with ⟨hαne, hpos, hoff⟩
  set Mα := lineGraphM2Sub G α
  set v := Mα⁻¹ *ᵥ (1 : α → ℝ)
  set denom := (1 : α → ℝ) ⬝ᵥ v
  have hdenom_pos : 0 < denom := one_dotProduct_inv_lineGraphM2Sub_pos G hαne
  have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  set k := (G.edgeFinset.card : ℝ) / denom
  have hk_pos : 0 < k := div_pos hm_pos hdenom_pos
  have hw_mem : supportWeight G α ∈ feasibleRegion G := by
    rw [mem_feasibleRegion_iff]
    refine ⟨?_, fun e ↦ ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ α) fun e _ he ↦
        supportWeight_apply_of_not_mem G he]
      have hsum : ∑ e ∈ α, supportWeight G α e = ∑ i : α, k * v i := by
        rw [← Finset.sum_coe_sort α]
        exact Finset.sum_congr rfl fun i _ ↦ supportWeight_apply_of_mem G i.2
      rw [hsum, ← Finset.mul_sum]
      have hvsum : ∑ i : α, v i = denom := by simp [denom, dotProduct]
      rw [hvsum]
      exact div_mul_cancel₀ _ hdenom_pos.ne'
    · by_cases he : e ∈ α
      · rw [supportWeight_apply_of_mem G he]
        exact mul_nonneg hk_pos.le (hpos ⟨e, he⟩).le
      · rw [supportWeight_apply_of_not_mem G he]
  have hw_supp : Function.support (supportWeight G α) = (α : Set G.edgeSet) := by
    ext e
    simp only [Function.mem_support, Finset.mem_coe]
    by_cases he : e ∈ α
    · rw [supportWeight_apply_of_mem G he]
      exact ⟨fun _ ↦ he, fun _ ↦ (mul_pos hk_pos (hpos ⟨e, he⟩)).ne'⟩
    · rw [supportWeight_apply_of_not_mem G he]
      simp [he]
  have hw_restr : (fun j : α ↦ supportWeight G α j.1) = k • v := by
    ext j
    simp [supportWeight_apply_of_mem G j.2, k, v, denom, Mα]
  have hzero_out : ∀ e : G.edgeSet, e ∉ α → supportWeight G α e = 0 :=
    fun e he ↦ supportWeight_apply_of_not_mem G he
  have hunit_det : IsUnit Mα.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lineGraphM2Sub G α)
  have hMαv : Mα *ᵥ v = (1 : α → ℝ) := by
    simp [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mα hunit_det]
  have hM_in : ∀ i : α, (lineGraphM2 G *ᵥ supportWeight G α) i.1 = k := fun i ↦ by
    rw [mulVec_lineGraphM2_eq_sub G hzero_out i, hw_restr, Matrix.mulVec_smul]
    change (k • (Mα *ᵥ v)) i = k
    rw [hMαv]
    simp
  have hM_out : ∀ i : {e : G.edgeSet // e ∉ α},
      k ≤ (lineGraphM2 G *ᵥ supportWeight G α) i.1 := fun i ↦ by
    rw [mulVec_lineGraphM2_eq_off G hzero_out i, hw_restr, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 := hoff i
    nlinarith
  have hloc : IsLocalMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G)
      (supportWeight G α) := by
    rw [isLocalMinOn_feasibleRegion_iff_kkt G hw_mem]
    intro i j hwj
    have hjα : j ∈ α := by
      have : j ∈ Function.support (supportWeight G α) := hwj.ne'
      rwa [hw_supp, Finset.mem_coe] at this
    rw [hM_in ⟨j, hjα⟩]
    by_cases hiα : i ∈ α
    · rw [hM_in ⟨i, hiα⟩]
    · exact hM_out ⟨i, hiα⟩
  exact ⟨hw_mem, hw_supp,
    (isMinOn_iff_isLocalMinOn_of_posDef (posDef_lineGraphM2 G)
      (convex_feasibleRegion G) hw_mem).mpr hloc⟩

/-- `prop:supplocal` (characterization): for a graph `G` with at least one edge, a support
`α ⊆ E(G)` admits a local minimum `w ∈ feasibleRegion G` with `Function.support w = α` iff
`IsSupportEligible G α`. -/
theorem exists_isLocalMinOn_support_iff_isSupportEligible [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (α : Finset G.edgeSet) :
    (∃ w ∈ feasibleRegion G, Function.support w = (α : Set G.edgeSet) ∧
      IsLocalMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w) ↔
      IsSupportEligible G α := by
  constructor
  · rintro ⟨w, hw_mem, hw_supp, hw_loc⟩
    have hkkt := (isLocalMinOn_feasibleRegion_iff_kkt G hw_mem).mp hw_loc
    have hmem_iff : ∀ e : G.edgeSet, e ∈ α ↔ 0 < w e := fun e ↦ by
      have h0 : 0 ≤ w e := (mem_feasibleRegion_iff G).mp hw_mem |>.2 e
      have hs : e ∈ Function.support w ↔ e ∈ α := by rw [hw_supp]; rfl
      rw [← hs, Function.mem_support]
      exact ⟨fun hne ↦ lt_of_le_of_ne h0 (Ne.symm hne), fun hpos ↦ hpos.ne'⟩
    have hαne : α.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hw0 : ∀ e : G.edgeSet, w e = 0 := fun e ↦ by
        by_contra hne
        have he : e ∈ α := (hmem_iff e).mpr
          (lt_of_le_of_ne ((mem_feasibleRegion_iff G).mp hw_mem |>.2 e) (Ne.symm hne))
        simp [hempty] at he
      have hsum := ((mem_feasibleRegion_iff G).mp hw_mem).1
      simp only [hw0, Finset.sum_const_zero] at hsum
      have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
      linarith
    rcases hαne with ⟨j₀, hj₀⟩
    have hαne' : α.Nonempty := ⟨j₀, hj₀⟩
    set k := (lineGraphM2 G *ᵥ w) j₀
    have hM_eq : ∀ i : α, (lineGraphM2 G *ᵥ w) i.1 = k := fun i ↦
      le_antisymm (hkkt j₀ i.1 ((hmem_iff i.1).mp i.2)) (hkkt i.1 j₀ ((hmem_iff j₀).mp hj₀))
    have hM_ge : ∀ i : {e : G.edgeSet // e ∉ α}, k ≤ (lineGraphM2 G *ᵥ w) i.1 := fun i ↦
      hkkt i.1 j₀ ((hmem_iff j₀).mp hj₀)
    have hzero_out : ∀ e : G.edgeSet, e ∉ α → w e = 0 := fun e he ↦ by
      by_contra hne
      exact he ((hmem_iff e).mpr
        (lt_of_le_of_ne ((mem_feasibleRegion_iff G).mp hw_mem |>.2 e) (Ne.symm hne)))
    let wα : α → ℝ := fun j ↦ w j.1
    have hMαw : lineGraphM2Sub G α *ᵥ wα = k • (1 : α → ℝ) := by
      ext i
      rw [← mulVec_lineGraphM2_eq_sub G hzero_out i, hM_eq i]
      simp
    have hunit_det : IsUnit (lineGraphM2Sub G α).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lineGraphM2Sub G α)
    have hwα_eq : wα = k • ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) := by
      have h1 := congrArg ((lineGraphM2Sub G α)⁻¹ *ᵥ ·) hMαw
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit_det, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h1
      exact h1
    have hk_pos : 0 < k := by
      have hsum_wα : ∑ i : α, wα i = (G.edgeFinset.card : ℝ) := by
        rw [Finset.sum_coe_sort α (fun e ↦ w e),
          Finset.sum_subset (Finset.subset_univ α) (fun e _ he ↦ hzero_out e he)]
        exact ((mem_feasibleRegion_iff G).mp hw_mem).1
      have hsum_rhs : ∑ i : α, wα i =
          k * ((1 : α → ℝ) ⬝ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ))) := by
        rw [hwα_eq]
        simp [dotProduct, Finset.mul_sum]
      have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
      have hd_pos := one_dotProduct_inv_lineGraphM2Sub_pos G hαne'
      nlinarith
    refine ⟨hαne', fun i ↦ ?_, fun i ↦ ?_⟩
    · have hwi : 0 < wα i := (hmem_iff i.1).mp i.2
      rw [hwα_eq] at hwi
      simp only [Pi.smul_apply, smul_eq_mul] at hwi
      exact (mul_pos_iff_of_pos_left hk_pos).mp hwi
    · have hi := hM_ge i
      rw [mulVec_lineGraphM2_eq_off G hzero_out i] at hi
      change k ≤ (lineGraphM2Off G α *ᵥ wα) i at hi
      rw [hwα_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hi
      nlinarith
  · intro helig
    obtain ⟨hw_mem, hw_supp, hw_min⟩ := supportWeight_isMinOn G hE helig
    exact ⟨supportWeight G α, hw_mem, hw_supp, hw_min.isLocalMinOn⟩

/-- `prop:supplocal` (pointwise iff): `w ∈ feasibleRegion G` with `Function.support w = α` is a
local minimum on `feasibleRegion G` iff `IsSupportEligible G α` and `w = supportWeight G α`. -/
theorem isLocalMinOn_and_support_eq_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {w : G.edgeSet → ℝ} (hw_mem : w ∈ feasibleRegion G)
    (α : Finset G.edgeSet) :
    (Function.support w = (α : Set G.edgeSet) ∧
      IsLocalMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w) ↔
      (IsSupportEligible G α ∧ w = supportWeight G α) := by
  constructor
  · rintro ⟨hw_supp, hw_loc⟩
    have helig : IsSupportEligible G α :=
      (exists_isLocalMinOn_support_iff_isSupportEligible G hE α).mp ⟨w, hw_mem, hw_supp, hw_loc⟩
    obtain ⟨hs_mem, _, hs_min⟩ := supportWeight_isMinOn G hE helig
    obtain ⟨_, _, huniq⟩ := existsUnique_isLocalMinOn_feasibleRegion G
    refine ⟨helig, (huniq w ⟨hw_mem, hw_loc⟩).trans ?_⟩
    exact (huniq (supportWeight G α) ⟨hs_mem, hs_min.isLocalMinOn⟩).symm
  · rintro ⟨helig, rfl⟩
    obtain ⟨_, hs_supp, hs_min⟩ := supportWeight_isMinOn G hE helig
    exact ⟨hs_supp, hs_min.isLocalMinOn⟩

/-- `prop:supplocal` (uniqueness part): if `IsSupportEligible G α`, then `supportWeight G α` is
the unique local minimum in `feasibleRegion G`. -/
theorem supportWeight_unique_isLocalMinOn [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {α : Finset G.edgeSet} (helig : IsSupportEligible G α)
    {w : G.edgeSet → ℝ} (hw_mem : w ∈ feasibleRegion G)
    (hw_loc : IsLocalMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w) :
    w = supportWeight G α := by
  obtain ⟨hs_mem, _, hs_min⟩ := supportWeight_isMinOn G hE helig
  obtain ⟨_, _, huniq⟩ := existsUnique_isLocalMinOn_feasibleRegion G
  exact (huniq w ⟨hw_mem, hw_loc⟩).trans
    (huniq (supportWeight G α) ⟨hs_mem, hs_min.isLocalMinOn⟩).symm

end SupportEligibility

/-! ### Uniqueness of eligible support and exact exhaustive search (`alg:allalpha`) -/

section ExactSupportSearch

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Remark (`IEPL.tex:1247-1251`): for any graph `G` with at least one edge, there is a unique
subset `α ⊆ E(G)` that is eligible (`IsSupportEligible G α`). -/
theorem existsUnique_isSupportEligible (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    ∃! α : Finset G.edgeSet, IsSupportEligible G α := by
  obtain ⟨w₀, ⟨hw₀_mem, hw₀_loc⟩, huniq⟩ := existsUnique_isLocalMinOn_feasibleRegion G
  let α₀ : Finset G.edgeSet := Finset.univ.filter fun e ↦ w₀ e ≠ 0
  have hsupp : Function.support w₀ = (α₀ : Set G.edgeSet) := by
    ext e; simp [α₀, Function.mem_support]
  have hα₀ : IsSupportEligible G α₀ :=
    (exists_isLocalMinOn_support_iff_isSupportEligible G hE α₀).mp ⟨w₀, hw₀_mem, hsupp, hw₀_loc⟩
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  obtain ⟨hw_mem, hw_supp, hw_min⟩ := supportWeight_isMinOn G hE hα
  have heq : supportWeight G α = w₀ := huniq (supportWeight G α) ⟨hw_mem, hw_min.isLocalMinOn⟩
  ext e
  have : (e ∈ (α : Set G.edgeSet)) ↔ (e ∈ (α₀ : Set G.edgeSet)) := by
    rw [← hw_supp, ← hsupp, heq]
  simpa using this

/-- Algorithm `alg:allalpha` (`IEPL.tex:1253-1272`): exhaustive search over nonempty subsets
`α ⊆ E(G)` for the unique eligible support, returning `supportWeight G α` (and `0` if `G` has
no edges). -/
noncomputable def exactSupportSearch (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet → ℝ :=
  if hE : G.edgeFinset.Nonempty then
    supportWeight G (existsUnique_isSupportEligible G hE).choose
  else 0

/-- Definitional equation for `exactSupportSearch`. -/
theorem exactSupportSearch_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    exactSupportSearch G =
      if hE : G.edgeFinset.Nonempty then
        supportWeight G (existsUnique_isSupportEligible G hE).choose
      else 0 := by
  rfl

/-- Correctness of Algorithm `alg:allalpha`: for any graph `G` (even when `E(G) = ∅`),
`exactSupportSearch G` lies in `feasibleRegion G` and achieves the unique global minimum of
`w ↦ wᵀ M₂ w` on `feasibleRegion G`. -/
theorem exactSupportSearch_isMinOn (G : SimpleGraph V) [DecidableRel G.Adj] :
    exactSupportSearch G ∈ feasibleRegion G ∧
      IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) (exactSupportSearch G) := by
  by_cases hE : G.edgeFinset.Nonempty
  · have hdef : exactSupportSearch G =
        supportWeight G (existsUnique_isSupportEligible G hE).choose := by
      simp [exactSupportSearch, hE]
    rw [hdef]
    have helig : IsSupportEligible G (existsUnique_isSupportEligible G hE).choose :=
      (existsUnique_isSupportEligible G hE).choose_spec.1
    obtain ⟨hmem, _, hmin⟩ := supportWeight_isMinOn G hE helig
    exact ⟨hmem, hmin⟩
  · have hempty : G.edgeFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    have hno : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
      have : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr he
      simp [hempty] at this⟩
    have hdef : exactSupportSearch G = 0 := by simp [exactSupportSearch, hE]
    rw [hdef]
    refine ⟨?_, fun x _ ↦ ?_⟩
    · rw [mem_feasibleRegion_iff, hempty]
      simp
    · have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      exact le_rfl

end ExactSupportSearch

end Papers.arxiv_2411_00292
