module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Kunt, "Solving the n-Queens Problem in
   Higher Dimensions", arXiv:2410.17873 (v1), https://arxiv.org/abs/2410.17873. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17873.Board
public import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer Programming Formulation, Subsolution Inequalities, and Layer Inequalities

This module formalizes Section 2.1 (Base Model), Section 2.2.1 (Subsolution Inequalities), and
Section 2.2.2 (Layer Inequalities), together with the Base LP relaxation bound from Section 3
(`main.tex:193-216, 316`), of Tim Kunt, *Solving the n-Queens Problem in Higher Dimensions*
(`arXiv:2410.17873v1`).

## Main declarations

- `Papers.«arxiv-2410.17873».baseLPPolyhedron`, `baseIPFeasible`, `baseIPHull`: the base LP
  relaxation, integer feasible set, and integer hull (`main.tex:198-202`).
- `Papers.«arxiv-2410.17873».mem_baseIPFeasible_iff`, `baseIP_sum_le_maxPartialSize`,
  `exists_baseIP_sum_eq_maxPartialSize`: exact equivalence between the base IP and mutually
  non-attacking queen configurations.
- `Papers.«arxiv-2410.17873».clique_ineq_valid`: general validity of clique inequalities over
  `baseIPHull n d`.
- `Papers.«arxiv-2410.17873».subsolution_ineq_valid`: validity of the subsolution inequalities
  (`main.tex:206-210`, Eq. (2)).
- `Papers.«arxiv-2410.17873».layer_ineq_valid`, `maxPartialSize_le_sub_mul_pow`,
  `multiLayer_ineq_valid`: validity of the layer and recursive multi-layer inequalities
  (`main.tex:211-216`, Eq. (3)) and the upper bound $|Q_{\max}(n, d)| \le |Q_{\max}(n, d-k)| n^k$.
- `Papers.«arxiv-2410.17873».baseLP_sum_le_pow_pred`, `baseLP_infeasible_succ_pow_pred`,
  `uniform_mem_baseLPPolyhedron`: Base LP upper bound $n^{d-1}$ (`main.tex:316`) and a fractional
  Base LP feasibility witness used to show strict LP relaxation tightening.
-/

public section

namespace Papers.arxiv_2410_17873

open Finset SimpleGraph

/-! ### Base Integer Programming Model (Section 2.1, `main.tex:193-202`) -/

/-- The LP relaxation polyhedron of the base integer programming formulation (`main.tex:198-202`):
fractional assignments $x \in [0, 1]^S$ whose sum over every attack line $L \in L_h$ is at most
$1$. -/
def baseLPPolyhedron (n d : ℕ) : Set (Queen n d → ℝ) :=
  {x | (∀ s, 0 ≤ x s ∧ x s ≤ 1) ∧
    ∀ h : AttackDirection d, ∀ L ∈ attackLines n d h, ∑ s ∈ L, x s ≤ 1}

lemma mem_baseLPPolyhedron_iff {n d : ℕ} {x : Queen n d → ℝ} :
    x ∈ baseLPPolyhedron n d ↔
      (∀ s, 0 ≤ x s ∧ x s ≤ 1) ∧
      ∀ h : AttackDirection d, ∀ L ∈ attackLines n d h, ∑ s ∈ L, x s ≤ 1 := by
  rw [baseLPPolyhedron]
  rfl

/-- The integer feasible set of the base IP formulation (`baseLPPolyhedron n d ∩ intPoints`). -/
def baseIPFeasible (n d : ℕ) : Set (Queen n d → ℝ) :=
  baseLPPolyhedron n d ∩ intPoints (Queen n d)

lemma mem_baseIPFeasible_def {n d : ℕ} {x : Queen n d → ℝ} :
    x ∈ baseIPFeasible n d ↔ x ∈ baseLPPolyhedron n d ∧ x ∈ intPoints (Queen n d) := by
  rw [baseIPFeasible]
  rfl

/-- The integer hull $\mathrm{conv}(P_{\mathrm{LP}} \cap \mathbb{Z}^S)$ of the base IP
formulation, using `PaperLib.Optimization.IntegerProgramming.Basic.integerHull`. -/
def baseIPHull (n d : ℕ) : Set (Queen n d → ℝ) :=
  integerHull (baseLPPolyhedron n d)

theorem baseIPFeasible_subset_baseIPHull (n d : ℕ) :
    baseIPFeasible n d ⊆ baseIPHull n d :=
  inter_intPoints_subset_integerHull (baseLPPolyhedron n d)

/-- The $\{0, 1\}$-indicator vector of a finite set of queens $Q$. -/
def queenIndicator {n d : ℕ} (Q : Finset (Queen n d)) : Queen n d → ℝ :=
  fun s ↦ if s ∈ Q then 1 else 0

@[simp]
lemma queenIndicator_apply {n d : ℕ} (Q : Finset (Queen n d)) (s : Queen n d) :
    queenIndicator Q s = if s ∈ Q then 1 else 0 := by
  rw [queenIndicator]

theorem sum_queenIndicator_subset {n d : ℕ} (Q S : Finset (Queen n d)) :
    ∑ s ∈ S, queenIndicator Q s = ((Q ∩ S).card : ℝ) := by
  classical
  calc
    ∑ s ∈ S, queenIndicator Q s
        = ∑ s ∈ S, (if s ∈ Q then (1 : ℝ) else 0) := by simp
    _ = ((S ∩ Q).card : ℝ) := by simp [Finset.sum_ite_mem]
    _ = ((Q ∩ S).card : ℝ) := by rw [Finset.inter_comm]

theorem sum_queenIndicator_univ {n d : ℕ} (Q : Finset (Queen n d)) :
    ∑ s : Queen n d, queenIndicator Q s = (Q.card : ℝ) := by
  simp

/-- An integer point in the base LP polyhedron is binary, i.e. $x_s \in \{0, 1\}$ for every
square $s$. -/
theorem baseIPFeasible_zero_or_one {n d : ℕ} {x : Queen n d → ℝ} (hx : x ∈ baseIPFeasible n d)
    (s : Queen n d) : x s = 0 ∨ x s = 1 := by
  have hbounds := (mem_baseLPPolyhedron_iff.mp hx.1).1 s
  obtain ⟨z, hz⟩ := (mem_intPoints_iff.mp hx.2) s
  have hz0 : (0 : ℤ) ≤ z := by
    have : ((0 : ℤ) : ℝ) ≤ (z : ℝ) := by simpa [hz] using hbounds.1
    exact Int.cast_le.mp this
  have hz1 : z ≤ (1 : ℤ) := by
    have : (z : ℝ) ≤ ((1 : ℤ) : ℝ) := by simpa [hz] using hbounds.2
    exact Int.cast_le.mp this
  have hcases : z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl
  · left; simpa using hz.symm
  · right; simpa using hz.symm

/-- Exact correspondence between the base IP feasible set and mutually non-attacking queen
configurations (`main.tex:195-202`). -/
theorem mem_baseIPFeasible_iff {n d : ℕ} {x : Queen n d → ℝ} :
    x ∈ baseIPFeasible n d ↔
      ∃ Q : Finset (Queen n d), IsNonAttacking n d Q ∧ x = queenIndicator Q := by
  classical
  constructor
  · intro hx
    let Q : Finset (Queen n d) := Finset.univ.filter (fun s ↦ x s = 1)
    have hx_eq : x = queenIndicator Q := by
      funext s
      rcases baseIPFeasible_zero_or_one hx s with h0 | h1
      · have hs : s ∉ Q := by simp [Q, h0]
        simp [h0, hs]
      · have hs : s ∈ Q := by simp [Q, h1]
        simp [h1, hs]
    refine ⟨Q, ?_, hx_eq⟩
    rw [isNonAttacking_iff]
    intro q₁ hq₁ q₂ hq₂ hne hadj
    obtain ⟨h, L, hL, hq₁L, hq₂L⟩ :=
      (attacks_iff_exists_attackLine hne).mp (queenGraph_adj.mpr hadj)
    have hsum := (mem_baseLPPolyhedron_iff.mp hx.1).2 h L hL
    rw [hx_eq, sum_queenIndicator_subset] at hsum
    have hsub : ({q₁, q₂} : Finset (Queen n d)) ⊆ Q ∩ L := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hq₁, hq₁L⟩
      · exact Finset.mem_inter.mpr ⟨hq₂, hq₂L⟩
    have hcard : 2 ≤ (Q ∩ L).card := by
      calc
        2 = ({q₁, q₂} : Finset (Queen n d)).card := (Finset.card_pair hne).symm
        _ ≤ (Q ∩ L).card := Finset.card_le_card hsub
    have hcardR : (2 : ℝ) ≤ ((Q ∩ L).card : ℝ) := by exact_mod_cast hcard
    linarith
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_baseLPPolyhedron_iff]
      refine ⟨fun s ↦ ?_, fun h L hL ↦ ?_⟩
      · by_cases hs : s ∈ Q <;> simp [hs]
      · rw [sum_queenIndicator_subset]
        rw [mem_attackLines_iff] at hL
        rcases hL with ⟨q₀, rfl⟩
        have hclique := isClique_attackLine h q₀
        have hcard : (Q ∩ attackLine n d h q₀).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro q₁ hq₁ q₂ hq₂
          by_contra hne
          rw [Finset.mem_inter] at hq₁ hq₂
          have hadj := queenGraph_adj.mp (hclique hq₁.2 hq₂.2 hne)
          exact isNonAttacking_iff.mp hQ q₁ hq₁.1 q₂ hq₂.1 hne hadj
        exact_mod_cast hcard
    · rw [mem_intPoints_iff]
      intro s
      by_cases hs : s ∈ Q
      · exact ⟨1, by simp [hs]⟩
      · exact ⟨0, by simp [hs]⟩

/-- Any linear inequality valid on all integer feasible points `baseIPFeasible n d` is valid on the
entire integer hull `baseIPHull n d`. -/
theorem validIneq_baseIPHull_of_baseIPFeasible {n d : ℕ} (c : Queen n d → ℝ) (b : ℝ)
    (hvalid : ∀ x ∈ baseIPFeasible n d, ∑ s, c s * x s ≤ b) :
    ∀ x ∈ baseIPHull n d, ∑ s, c s * x s ≤ b := by
  let H : Set (Queen n d → ℝ) := {x | ∑ s, c s * x s ≤ b}
  have hconv : Convex ℝ H := by
    intro x hx y hy a b' ha hb' hab
    change ∑ s, c s * (a • x + b' • y) s ≤ b
    have hrewrite :
        ∑ s, c s * (a • x + b' • y) s =
          a * (∑ s, c s * x s) + b' * (∑ s, c s * y s) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hrewrite]
    have hx' : a * ∑ s, c s * x s ≤ a * b := mul_le_mul_of_nonneg_left hx ha
    have hy' : b' * ∑ s, c s * y s ≤ b' * b := mul_le_mul_of_nonneg_left hy hb'
    calc
      a * ∑ s, c s * x s + b' * ∑ s, c s * y s ≤ a * b + b' * b := add_le_add hx' hy'
      _ = (a + b') * b := by ring
      _ = b := by rw [hab, one_mul]
  have hsub : baseIPHull n d ⊆ H := by
    rw [baseIPHull, integerHull_def]
    exact convexHull_min hvalid hconv
  exact fun x hx ↦ hsub hx

/-- Any subset-sum bound proved for all mutually non-attacking queen sets lifts to a valid
inequality on the entire integer hull `baseIPHull n d`. -/
theorem validSubsetSum_baseIPHull_of_nonAttacking {n d : ℕ} (S : Finset (Queen n d)) (b : ℝ)
    (hbound : ∀ Q : Finset (Queen n d), IsNonAttacking n d Q → ((Q ∩ S).card : ℝ) ≤ b) :
    ∀ x ∈ baseIPHull n d, ∑ s ∈ S, x s ≤ b := by
  intro x hx
  have hrew : ∀ y : Queen n d → ℝ,
      ∑ s ∈ S, y s = ∑ s : Queen n d, (if s ∈ S then (1 : ℝ) else 0) * y s := by
    intro y
    simp [Finset.sum_ite_mem]
  rw [hrew x]
  refine validIneq_baseIPHull_of_baseIPFeasible (fun s ↦ if s ∈ S then 1 else 0) b ?_ x hx
  intro y hy
  rw [← hrew y]
  obtain ⟨Q, hQ, rfl⟩ := mem_baseIPFeasible_iff.mp hy
  rw [sum_queenIndicator_subset]
  exact hbound Q hQ

/-- The objective value of every point in `baseIPHull n d` (and in particular every base IP
feasible point) is at most $|Q_{\max}(n, d)|$ (`main.tex:198-202`). -/
theorem baseIP_sum_le_maxPartialSize {n d : ℕ} {x : Queen n d → ℝ} (hx : x ∈ baseIPHull n d) :
    ∑ s : Queen n d, x s ≤ (maxPartialSize n d : ℝ) := by
  have := validSubsetSum_baseIPHull_of_nonAttacking (Finset.univ : Finset (Queen n d))
    (maxPartialSize n d : ℝ) (fun Q hQ ↦ by
      rw [Finset.inter_univ]
      exact_mod_cast card_le_maxPartialSize hQ) x hx
  exact this

/-- The base IP objective attains $|Q_{\max}(n, d)|$ at the indicator of a maximal partial
solution (`main.tex:198-202`). -/
theorem exists_baseIP_sum_eq_maxPartialSize (n d : ℕ) :
    ∃ x ∈ baseIPFeasible n d, ∑ s : Queen n d, x s = (maxPartialSize n d : ℝ) := by
  obtain ⟨Q, hQmax⟩ := exists_isMaximalPartialSolution n d
  obtain ⟨hQ, hcard⟩ := isMaximalPartialSolution_iff.mp hQmax
  refine ⟨queenIndicator Q, mem_baseIPFeasible_iff.mpr ⟨Q, hQ, rfl⟩, ?_⟩
  rw [sum_queenIndicator_univ, hcard]

/-- Any clique $C$ in `queenGraph n d` yields a valid inequality $\sum_{s \in C} x_s \le 1$ for
the base IP hull (`main.tex:218-247`). -/
theorem clique_ineq_valid {n d : ℕ} {C : Finset (Queen n d)}
    (hC : (queenGraph n d).IsClique (C : Set (Queen n d))) :
    ∀ x ∈ baseIPHull n d, ∑ s ∈ C, x s ≤ 1 := by
  refine validSubsetSum_baseIPHull_of_nonAttacking C 1 fun Q hQ ↦ ?_
  have hcard : (Q ∩ C).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    by_contra hne
    rw [Finset.mem_inter] at hq₁ hq₂
    exact isNonAttacking_iff.mp hQ q₁ hq₁.1 q₂ hq₂.1 hne (queenGraph_adj.mp (hC hq₁.2 hq₂.2 hne))
  exact_mod_cast hcard

/-! ### Subsolution Inequalities (Section 2.2.1, `main.tex:206-210`, Eq. (2)) -/

/-- The axis-aligned $m^d$-subcube of the $(n, d)$-board with coordinate shift `offset`. -/
def subcube (n d m : ℕ) (offset : Fin d → ℤ) : Finset (Queen n d) :=
  Finset.univ.filter fun q ↦ ∀ i, offset i + 1 ≤ q.coord i ∧ q.coord i ≤ offset i + m

lemma mem_subcube_iff {n d m : ℕ} {offset : Fin d → ℤ} {q : Queen n d} :
    q ∈ subcube n d m offset ↔ ∀ i, offset i + 1 ≤ q.coord i ∧ q.coord i ≤ offset i + m := by
  simp [subcube]

/-- The collection $S_m^{n, d}$ of all $m^d$ hypercube subsets of the $(n, d)$-board
corresponding to $(m, d)$-boards (`main.tex:207`). -/
def subcubes (n d m : ℕ) : Set (Finset (Queen n d)) :=
  {S | ∃ offset : Fin d → ℤ, (∀ i, 0 ≤ offset i ∧ offset i + m ≤ n) ∧ S = subcube n d m offset}

/-- Every mutually non-attacking queen set contains at most $|Q_{\max}(m, d)|$ queens in any
$m^d$-subcube $S \in S_m^{n, d}$. -/
theorem card_inter_subcube_le {n d m : ℕ} {Q S : Finset (Queen n d)}
    (hQ : IsNonAttacking n d Q) (hS : S ∈ subcubes n d m) :
    (Q ∩ S).card ≤ maxPartialSize m d := by
  classical
  rcases hS with ⟨offset, _, rfl⟩
  let shift : {q : Queen n d // q ∈ Q ∩ subcube n d m offset} → Queen m d :=
    fun q ↦ ⟨fun i ↦ q.1.coord i - offset i,
      fun i ↦ by
        have hq := (mem_subcube_iff.mp (Finset.mem_inter.mp q.2).2) i
        omega,
      fun i ↦ by
        have hq := (mem_subcube_iff.mp (Finset.mem_inter.mp q.2).2) i
        omega⟩
  have hshift_inj : Function.Injective shift := by
    intro q₁ q₂ heq
    apply Subtype.ext
    ext i
    have hi := congrFun (congrArg Queen.coord heq) i
    dsimp [shift] at hi
    omega
  let Q' : Finset (Queen m d) := Finset.univ.image shift
  have hQ'_card : Q'.card = (Q ∩ subcube n d m offset).card := by
    rw [Finset.card_image_of_injective _ hshift_inj, Finset.card_univ, Fintype.card_coe]
  have hQ'_indep : IsNonAttacking m d Q' := by
    rw [isNonAttacking_iff]
    intro r₁ hr₁ r₂ hr₂ hne hadj
    rcases Finset.mem_image.mp hr₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨q₂, _, rfl⟩
    have hqne : q₁.1 ≠ q₂.1 := fun h ↦ hne (congrArg shift (Subtype.ext h))
    rw [attacks_def] at hadj
    rcases hadj with ⟨_, k, ε, hε, hnz, hcoord⟩
    have hatk : attacks q₁.1.coord q₂.1.coord := by
      rw [attacks_def]
      refine ⟨fun h ↦ hqne (Queen.ext h), k, ε, hε, hnz, fun i ↦ ?_⟩
      have hi := hcoord i
      dsimp [shift] at hi
      linarith
    exact isNonAttacking_iff.mp hQ q₁.1 (Finset.mem_inter.mp q₁.2).1
      q₂.1 (Finset.mem_inter.mp q₂.2).1 hqne hatk
  rw [← hQ'_card]
  exact card_le_maxPartialSize hQ'_indep

/-- Subsolution inequalities (`main.tex:206-210`, Eq. (2)): for every $m^d$-subcube
$S \in S_m^{n, d}$ and every $x \in \mathrm{baseIPHull}(n, d)$,
$\sum_{s \in S} x_s \le |Q_{\max}(m, d)|$. -/
theorem subsolution_ineq_valid {n d m : ℕ} {S : Finset (Queen n d)}
    (hS : S ∈ subcubes n d m) :
    ∀ x ∈ baseIPHull n d, ∑ s ∈ S, x s ≤ (maxPartialSize m d : ℝ) :=
  validSubsetSum_baseIPHull_of_nonAttacking S (maxPartialSize m d : ℝ)
    fun _ hQ ↦ by exact_mod_cast card_inter_subcube_le hQ hS

/-! ### Layer Inequalities and Recursive Upper Bounds (`main.tex:211-216`, Eq. (3)) -/

/-- A codimension-1 layer of the $(n, d+1)$-board obtained by fixing coordinate `coord` to
`val + 1` (`main.tex:212`). -/
def layer (n d : ℕ) (coord : Fin (d + 1)) (val : Fin n) : Finset (Queen n (d + 1)) :=
  Finset.univ.filter fun q ↦ q.coord coord = (val : ℤ) + 1

lemma mem_layer_iff {n d : ℕ} {coord : Fin (d + 1)} {val : Fin n} {q : Queen n (d + 1)} :
    q ∈ layer n d coord val ↔ q.coord coord = (val : ℤ) + 1 := by
  simp [layer]

/-- The collection $L^{n, d+1}$ of all $(n, d)$-layers of the $(n, d+1)$-board (`main.tex:212`). -/
def layers (n d : ℕ) : Set (Finset (Queen n (d + 1))) :=
  {L | ∃ (coord : Fin (d + 1)) (val : Fin n), L = layer n d coord val}

/-- Every mutually non-attacking queen set on the $(n, d+1)$-board places at most
$|Q_{\max}(n, d)|$ queens in any layer $L \in L^{n, d+1}$. -/
theorem card_inter_layer_le {n d : ℕ} {Q L : Finset (Queen n (d + 1))}
    (hQ : IsNonAttacking n (d + 1) Q) (hL : L ∈ layers n d) :
    (Q ∩ L).card ≤ maxPartialSize n d := by
  classical
  rcases hL with ⟨coord, val, rfl⟩
  let proj : {q : Queen n (d + 1) // q ∈ Q ∩ layer n d coord val} → Queen n d :=
    fun q ↦ ⟨fun i ↦ q.1.coord (coord.succAbove i),
      fun i ↦ q.1.lower (coord.succAbove i),
      fun i ↦ q.1.upper (coord.succAbove i)⟩
  have hproj_inj : Function.Injective proj := by
    intro q₁ q₂ heq
    apply Subtype.ext
    ext j
    by_cases hj : j = coord
    · subst hj
      have h1 := mem_layer_iff.mp (Finset.mem_inter.mp q₁.2).2
      have h2 := mem_layer_iff.mp (Finset.mem_inter.mp q₂.2).2
      rw [h1, h2]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun (congrArg Queen.coord heq) i
  let Q' : Finset (Queen n d) := Finset.univ.image proj
  have hQ'_card : Q'.card = (Q ∩ layer n d coord val).card := by
    rw [Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe]
  have hQ'_indep : IsNonAttacking n d Q' := by
    rw [isNonAttacking_iff]
    intro r₁ hr₁ r₂ hr₂ hne hadj
    rcases Finset.mem_image.mp hr₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨q₂, _, rfl⟩
    have hqne : q₁.1 ≠ q₂.1 := fun h ↦ hne (congrArg proj (Subtype.ext h))
    rw [attacks_def] at hadj
    rcases hadj with ⟨_, m, ε, hε, ⟨i₀, hi₀⟩, hcoord⟩
    let ε' : Fin (d + 1) → ℤ := coord.insertNth 0 ε
    have hε'_mem : ∀ j, ε' j = -1 ∨ ε' j = 0 ∨ ε' j = 1 := by
      intro j
      by_cases hj : j = coord
      · subst hj; simp [ε']
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        simpa [ε'] using hε i
    have hε'_nz : ∃ j, ε' j ≠ 0 := ⟨coord.succAbove i₀, by simpa [ε'] using hi₀⟩
    have hatk : attacks q₁.1.coord q₂.1.coord := by
      rw [attacks_def]
      refine ⟨fun h ↦ hqne (Queen.ext h), m, ε', hε'_mem, hε'_nz, fun j ↦ ?_⟩
      by_cases hj : j = coord
      · subst hj
        have h1 := mem_layer_iff.mp (Finset.mem_inter.mp q₁.2).2
        have h2 := mem_layer_iff.mp (Finset.mem_inter.mp q₂.2).2
        simp [ε', h1, h2]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        simpa [ε', proj] using hcoord i
    exact isNonAttacking_iff.mp hQ q₁.1 (Finset.mem_inter.mp q₁.2).1
      q₂.1 (Finset.mem_inter.mp q₂.2).1 hqne hatk
  rw [← hQ'_card]
  exact card_le_maxPartialSize hQ'_indep

/-- Layer inequalities (`main.tex:211-215`, Eq. (3)): for every $(n, d)$-layer $L \in L^{n, d+1}$
and every $x \in \mathrm{baseIPHull}(n, d+1)$, $\sum_{s \in L} x_s \le |Q_{\max}(n, d)|$. -/
theorem layer_ineq_valid {n d : ℕ} {L : Finset (Queen n (d + 1))} (hL : L ∈ layers n d) :
    ∀ x ∈ baseIPHull n (d + 1), ∑ s ∈ L, x s ≤ (maxPartialSize n d : ℝ) :=
  validSubsetSum_baseIPHull_of_nonAttacking L (maxPartialSize n d : ℝ)
    fun _ hQ ↦ by exact_mod_cast card_inter_layer_le hQ hL

/-- One-step layer upper bound: $|Q_{\max}(n, d+1)| \le |Q_{\max}(n, d)| \cdot n$. -/
theorem maxPartialSize_succ_le (n d : ℕ) :
    maxPartialSize n (d + 1) ≤ maxPartialSize n d * n := by
  classical
  obtain ⟨Q, hQmax⟩ := exists_isMaximalPartialSolution n (d + 1)
  obtain ⟨hQ, hcard⟩ := isMaximalPartialSolution_iff.mp hQmax
  have hpart :
      Q.card = ∑ v : Fin n, (Q ∩ layer n d 0 v).card := by
    let f : Queen n (d + 1) → Fin n := fun q ↦ ⟨(q.coord 0 - 1).toNat, by
      have := q.lower 0
      have := q.upper 0
      omega⟩
    have hfib : ∀ v : Fin n, Q.filter (fun q ↦ f q = v) = Q ∩ layer n d 0 v := by
      intro v
      ext q
      simp only [Finset.mem_filter, Finset.mem_inter, mem_layer_iff, f, Fin.ext_iff]
      constructor
      · rintro ⟨hq, hv⟩
        have h1 := q.lower 0
        exact ⟨hq, by omega⟩
      · rintro ⟨hq, hv⟩
        exact ⟨hq, by omega⟩
    calc
      Q.card = ∑ v : Fin n, (Q.filter (fun q ↦ f q = v)).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        simp
      _ = ∑ v : Fin n, (Q ∩ layer n d 0 v).card :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hfib v]
  rw [← hcard, hpart]
  calc
    ∑ v : Fin n, (Q ∩ layer n d 0 v).card
        ≤ ∑ _v : Fin n, maxPartialSize n d :=
      Finset.sum_le_sum fun v _ ↦ card_inter_layer_le hQ ⟨0, v, rfl⟩
    _ = maxPartialSize n d * n := by simp [mul_comm]

/-- Iterated layer upper bound: $|Q_{\max}(n, d+k)| \le |Q_{\max}(n, d)| \cdot n^k$. -/
theorem maxPartialSize_add_le (n d k : ℕ) :
    maxPartialSize n (d + k) ≤ maxPartialSize n d * n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      maxPartialSize n (d + (k + 1))
          = maxPartialSize n ((d + k) + 1) := by rw [Nat.add_assoc]
      _ ≤ maxPartialSize n (d + k) * n := maxPartialSize_succ_le n (d + k)
      _ ≤ (maxPartialSize n d * n ^ k) * n := Nat.mul_le_mul_right n ih
      _ = maxPartialSize n d * n ^ (k + 1) := by rw [pow_succ, Nat.mul_assoc]

/-- Exact form of the layer upper bound recalled on `main.tex:212`:
$|Q_{\max}(n, d)| \le |Q_{\max}(n, d - k)| \cdot n^k$ for all $k \le d$. -/
theorem maxPartialSize_le_sub_mul_pow {n d k : ℕ} (hk : k ≤ d) :
    maxPartialSize n d ≤ maxPartialSize n (d - k) * n ^ k := by
  have h := maxPartialSize_add_le n (d - k) k
  rwa [Nat.sub_add_cancel hk] at h

/-- On a 1-dimensional board of size $n \ge 1$, every two distinct queens attack each other, so
$|Q_{\max}(n, 1)| = 1$. -/
theorem maxPartialSize_dim_one {n : ℕ} (hn : 1 ≤ n) : maxPartialSize n 1 = 1 := by
  apply le_antisymm
  · obtain ⟨Q, hQmax⟩ := exists_isMaximalPartialSolution n 1
    obtain ⟨hQ, hcard⟩ := isMaximalPartialSolution_iff.mp hQmax
    rw [← hcard, Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    by_contra hne
    have hatk : attacks q₁.coord q₂.coord := by
      rw [attacks_def]
      refine ⟨fun h ↦ hne (Queen.ext h), q₁.coord 0 - q₂.coord 0, fun _ ↦ 1,
        fun _ ↦ Or.inr (Or.inr rfl), ⟨0, by decide⟩, fun i ↦ ?_⟩
      fin_cases i
      simp
    exact isNonAttacking_iff.mp hQ q₁ hq₁ q₂ hq₂ hne hatk
  · let q₀ : Queen n 1 := ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ by exact_mod_cast hn⟩
    have hind : IsNonAttacking n 1 {q₀} := by
      rw [isNonAttacking_iff]
      intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    simpa using card_le_maxPartialSize hind

/-- On a $(0, d)$-board with $d \ge 1$, there are no squares, so $|Q_{\max}(0, d)| = 0$. -/
theorem maxPartialSize_zero_board {d : ℕ} (hd : 1 ≤ d) : maxPartialSize 0 d = 0 := by
  obtain ⟨Q, hQmax⟩ := exists_isMaximalPartialSolution 0 d
  obtain ⟨_, hcard⟩ := isMaximalPartialSolution_iff.mp hQmax
  have hQ : Q = ∅ := by
    ext q
    exfalso
    have h1 := q.lower ⟨0, hd⟩
    have h2 := q.upper ⟨0, hd⟩
    omega
  rw [← hcard, hQ, Finset.card_empty]

/-- Trivial upper bound justifying $k \le n^{d-1}$ in Problem 1 and Problem 2 (`main.tex:75, 82`):
$|Q_{\max}(n, d)| \le n^{d-1}$ for all $d \ge 1$. -/
theorem maxPartialSize_le_pow_pred {n d : ℕ} (hd : 1 ≤ d) :
    maxPartialSize n d ≤ n ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [maxPartialSize_zero_board hd]
    exact Nat.zero_le _
  · have h := maxPartialSize_le_sub_mul_pow (n := n) (d := d) (k := d - 1) (Nat.sub_le d 1)
    have hsub : d - (d - 1) = 1 := by omega
    rw [hsub, maxPartialSize_dim_one hn, one_mul] at h
    exact h

/-- A recursive multi-layer (`main.tex:216`: "layers of layers") obtained by prescribing fixed
values on all coordinates outside the range of an embedding `free : Fin r ↪ Fin d`. -/
def multiLayer (n d r : ℕ) (free : Fin r ↪ Fin d) (fixed : Fin d → Fin n) :
    Finset (Queen n d) := by
  classical
  exact Finset.univ.filter fun q ↦
    ∀ j : Fin d, j ∉ Set.range free → q.coord j = (fixed j : ℤ) + 1

lemma mem_multiLayer_iff {n d r : ℕ} {free : Fin r ↪ Fin d} {fixed : Fin d → Fin n}
    {q : Queen n d} :
    q ∈ multiLayer n d r free fixed ↔
      ∀ j : Fin d, j ∉ Set.range free → q.coord j = (fixed j : ℤ) + 1 := by
  classical
  simp [multiLayer]

/-- Recursive layer-of-layers inequality (`main.tex:216`): fixing all coordinates outside an
$r$-element coordinate subset yields a valid inequality with right-hand side
$|Q_{\max}(n, r)|$. -/
theorem multiLayer_ineq_valid {n d r : ℕ} (free : Fin r ↪ Fin d) (fixed : Fin d → Fin n) :
    ∀ x ∈ baseIPHull n d, ∑ s ∈ multiLayer n d r free fixed, x s ≤ (maxPartialSize n r : ℝ) := by
  classical
  refine validSubsetSum_baseIPHull_of_nonAttacking (multiLayer n d r free fixed)
    (maxPartialSize n r : ℝ) fun Q hQ ↦ ?_
  let L := multiLayer n d r free fixed
  let proj : {q : Queen n d // q ∈ Q ∩ L} → Queen n r :=
    fun q ↦ ⟨fun i ↦ q.1.coord (free i),
      fun i ↦ q.1.lower (free i),
      fun i ↦ q.1.upper (free i)⟩
  have hproj_inj : Function.Injective proj := by
    intro q₁ q₂ heq
    apply Subtype.ext
    ext j
    by_cases hj : j ∈ Set.range free
    · rcases hj with ⟨i, rfl⟩
      exact congrFun (congrArg Queen.coord heq) i
    · have h1 := (mem_multiLayer_iff.mp (Finset.mem_inter.mp q₁.2).2) j hj
      have h2 := (mem_multiLayer_iff.mp (Finset.mem_inter.mp q₂.2).2) j hj
      rw [h1, h2]
  let Q' : Finset (Queen n r) := Finset.univ.image proj
  have hQ'_card : Q'.card = (Q ∩ L).card := by
    rw [Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe]
  have hQ'_indep : IsNonAttacking n r Q' := by
    rw [isNonAttacking_iff]
    intro r₁ hr₁ r₂ hr₂ hne hadj
    rcases Finset.mem_image.mp hr₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨q₂, _, rfl⟩
    have hqne : q₁.1 ≠ q₂.1 := fun h ↦ hne (congrArg proj (Subtype.ext h))
    rw [attacks_def] at hadj
    rcases hadj with ⟨_, m, ε, hε, ⟨i₀, hi₀⟩, hcoord⟩
    let ε' : Fin d → ℤ := fun j ↦
      if hj : j ∈ Set.range free then ε (Classical.choose hj) else 0
    have hε'_apply : ∀ i, ε' (free i) = ε i := by
      intro i
      dsimp only [ε']
      split_ifs with hmem
      · have hch : free (Classical.choose hmem) = free i := Classical.choose_spec hmem
        rw [free.injective hch]
      · exact absurd ⟨i, rfl⟩ hmem
    have hε'_zero : ∀ j, j ∉ Set.range free → ε' j = 0 := by
      intro j hj
      dsimp only [ε']
      split_ifs
      rfl
    have hε'_mem : ∀ j, ε' j = -1 ∨ ε' j = 0 ∨ ε' j = 1 := by
      intro j
      by_cases hj : j ∈ Set.range free
      · rcases hj with ⟨i, rfl⟩
        rw [hε'_apply]
        exact hε i
      · rw [hε'_zero j hj]
        exact Or.inr (Or.inl rfl)
    have hε'_nz : ∃ j, ε' j ≠ 0 := ⟨free i₀, by rw [hε'_apply]; exact hi₀⟩
    have hatk : attacks q₁.1.coord q₂.1.coord := by
      rw [attacks_def]
      refine ⟨fun h ↦ hqne (Queen.ext h), m, ε', hε'_mem, hε'_nz, fun j ↦ ?_⟩
      by_cases hj : j ∈ Set.range free
      · rcases hj with ⟨i, rfl⟩
        rw [hε'_apply]
        exact hcoord i
      · have h1 := (mem_multiLayer_iff.mp (Finset.mem_inter.mp q₁.2).2) j hj
        have h2 := (mem_multiLayer_iff.mp (Finset.mem_inter.mp q₂.2).2) j hj
        rw [hε'_zero j hj, zero_mul, zero_add, h1, h2]
    exact isNonAttacking_iff.mp hQ q₁.1 (Finset.mem_inter.mp q₁.2).1
      q₂.1 (Finset.mem_inter.mp q₂.2).1 hqne hatk
  have hle : (Q ∩ L).card ≤ maxPartialSize n r := by
    rw [← hQ'_card]
    exact card_le_maxPartialSize hQ'_indep
  exact_mod_cast hle

/-! ### Base LP Relaxation Bound (`main.tex:316`) -/

/-- Every point $x$ in the Base LP relaxation polyhedron satisfies
$\sum_s x_s \le n^{d-1}$ for all $d \ge 1$ (`main.tex:316`). -/
theorem baseLP_sum_le_pow_pred {n d : ℕ} (hd : 1 ≤ d) {x : Queen n d → ℝ}
    (hx : x ∈ baseLPPolyhedron n d) :
    ∑ s : Queen n d, x s ≤ (n : ℝ) ^ (d - 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Queen 0 d) := ⟨fun q ↦ by
      have h1 := q.lower ⟨0, hd⟩
      have h2 := q.upper ⟨0, hd⟩
      omega⟩
    simp
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
    let e₀ : AttackDirection (d' + 1) :=
      ⟨fun i ↦ if i = 0 then 1 else 0,
       fun i ↦ by split_ifs <;> simp,
       ⟨0, by simp, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩⟩
    let proj : Queen n (d' + 1) → (Fin d' → Fin n) :=
      fun q i ↦ ⟨(q.coord i.succ - 1).toNat, by
        have := q.lower i.succ
        have := q.upper i.succ
        omega⟩
    have hfib : ∀ f : Fin d' → Fin n,
        Finset.univ.filter (fun q : Queen n (d' + 1) ↦ proj q = f) ∈
          attackLines n (d' + 1) e₀ := by
      intro f
      let q₀ : Queen n (d' + 1) :=
        ⟨Fin.cons 1 (fun i ↦ (f i : ℤ) + 1),
         fun j ↦ Fin.cases (by simp only [Fin.cons_zero]; omega)
           (fun i ↦ by simp only [Fin.cons_succ]; omega) j,
         fun j ↦ Fin.cases (by simp only [Fin.cons_zero]; omega)
           (fun i ↦ by simp only [Fin.cons_succ]; have := (f i).isLt; omega) j⟩
      rw [mem_attackLines_iff]
      refine ⟨q₀, ?_⟩
      ext q
      simp only [mem_attackLine_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hpf
        refine ⟨q.coord 0 - 1, fun j ↦ ?_⟩
        refine Fin.cases ?_ ?_ j
        · simp [e₀, q₀]
        · intro i
          have hi := congrArg Fin.val (congrFun hpf i)
          simp only [proj] at hi
          have h1 := q.lower i.succ
          simp only [e₀, q₀, Fin.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, Fin.cons_succ]
          omega
      · rintro ⟨m, hm⟩
        funext i
        have hi := hm i.succ
        simp only [e₀, q₀, Fin.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, Fin.cons_succ] at hi
        ext
        simp only [proj, hi]
        omega
    have hsum_part :
        ∑ s : Queen n (d' + 1), x s =
          ∑ f : Fin d' → Fin n,
            ∑ s ∈ Finset.univ.filter (fun q : Queen n (d' + 1) ↦ proj q = f), x s := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := proj) (fun _ _ ↦ Finset.mem_univ _)]
    rw [hsum_part]
    calc
      ∑ f : Fin d' → Fin n,
          ∑ s ∈ Finset.univ.filter (fun q : Queen n (d' + 1) ↦ proj q = f), x s
          ≤ ∑ _f : Fin d' → Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun f _ ↦ (mem_baseLPPolyhedron_iff.mp hx).2 e₀ _ (hfib f)
      _ = (n : ℝ) ^ d' := by simp

/-- Any objective target $\ge n^{d-1} + 1$ already violates the Base LP relaxation
(`main.tex:316`). -/
theorem baseLP_infeasible_succ_pow_pred {n d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ x ∈ baseLPPolyhedron n d, ((n ^ (d - 1) + 1 : ℕ) : ℝ) ≤ ∑ s : Queen n d, x s := by
  rintro ⟨x, hx, hge⟩
  have hle := baseLP_sum_le_pow_pred hd hx
  push_cast at hge
  linarith

/-- For $n \ge 1$, the constant fractional assignment $x_s = 1/n$ is feasible for the Base LP
relaxation polyhedron. -/
theorem uniform_mem_baseLPPolyhedron {n d : ℕ} (hn : 1 ≤ n) :
    (fun _ : Queen n d ↦ (1 : ℝ) / n) ∈ baseLPPolyhedron n d := by
  rw [mem_baseLPPolyhedron_iff]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨fun _ ↦ ⟨by positivity, (div_le_one hnR).mpr hn1⟩, fun h L hL ↦ ?_⟩
  rw [mem_attackLines_iff] at hL
  rcases hL with ⟨q₀, rfl⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hnR]
  exact_mod_cast card_attackLine_le h q₀

end Papers.arxiv_2410_17873

end
