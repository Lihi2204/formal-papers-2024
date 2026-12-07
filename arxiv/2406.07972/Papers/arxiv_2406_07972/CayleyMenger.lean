module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Q. Erickson, "Expected value and a
   Cayley-Menger type formula for the generalized earth mover's distance", arXiv:2406.07972,
   https://arxiv.org/abs/2406.07972v2, DOI: https://doi.org/10.2140/astat.2025.16.55. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2406_07972.GeneralizedEMD

/-!
# A Cayley--Menger Type Formula for the Generalized Earth Mover's Distance

Formalization under standard Lean axioms of Section 5 of William Q. Erickson,
*Expected value and a Cayley--Menger type formula for the generalized earth mover's distance*,
*Algebraic Statistics* **16** (2025), 55--75 (`main.tex`,
`arXiv:2406.07972v2`).

Viewing the generalized earth mover's distance $\mathrm{EMD}(\mathbf{x})$ of a $d$-tuple
$\mathbf{x} = (x^1, \ldots, x^d) \in (\mathcal{P}_n)^d$ as a simplex hypervolume and the pairwise
distances $\mathrm{EMD}(x^k, x^\ell)$ as edge lengths, this module establishes the classical
pairwise formula ($d = 2$), the Heron / semiperimeter formula ($d = 3$), the formal obstruction
polynomial $G(\mathbf{x}; q)$, the general Cayley--Menger type identity (Theorem 5.1), the
statistical vanishing characterization for higher derivatives $G^{(k)}(\mathbf{x}; 1)$
(Proposition 5.2), the edge-reconstruction lower bound and equality characterization
(Corollary 5.3), and the worked $6$-distribution calculation of Example 5.4 together with a
non-constant $4$-distribution equality witness.

## Main declarations

* `ProbabilityTheory.pairEMD`, `ProbabilityTheory.pairEMD_eq_sum_abs_sub`,
  `ProbabilityTheory.genEMD_fin_three_eq_half_sum`: classical $2$-marginal earth mover's distance
  $\mathrm{EMD}(x, y) = \sum_{j=1}^n |X_j - Y_j|$, symmetry and reflexivity on `probSimplex n`,
  and the $d = 3$ Heron / semiperimeter identity
  $\mathrm{EMD}(x, y, z) = (\mathrm{EMD}(x, y) + \mathrm{EMD}(x, z) + \mathrm{EMD}(y, z)) / 2$.
* `ProbabilityTheory.obstructionPoly`, `ProbabilityTheory.eval_obstructionPoly`,
  `ProbabilityTheory.degree_obstructionPoly_le`,
  `ProbabilityTheory.eval_one_derivative_obstructionPoly`,
  `ProbabilityTheory.genEMD_eq_zero_iff`: the formal obstruction polynomial
  $G(\mathbf{x}; q) = \sum_{i=1}^{d-1} \sum_{j=1}^n \Delta X^{(i)}_j
  q^{\mathrm{wt}_{\mathrm{L}}(i)}$ of degree at most $\lfloor d / 2 \rfloor$, the identity
  $G'(\mathbf{x}; 1) = \mathrm{EMD}(\mathbf{x})$, and the vanishing characterization
  $\mathrm{EMD}(\mathbf{x}) = 0 \iff x^1 = \cdots = x^d$.
* `ProbabilityTheory.sum_leeWeight_mul_sub_cumulOrderStatDiff_eq_sum_pairEMD`,
  `ProbabilityTheory.genEMD_eq_cayleyMenger`: the pairwise-edge sum identity and Theorem 5.1,
  expressing $\mathrm{EMD}(\mathbf{x})$ as $\frac{1}{d - 1}\bigl(G''(\mathbf{x}; 1) +
  \sum_{1 \le k < \ell \le d} \mathrm{EMD}(x^k, x^\ell)\bigr)$.
* `ProbabilityTheory.eval_one_iterate_derivative_obstructionPoly_eq`,
  `ProbabilityTheory.eval_one_iterate_derivative_obstructionPoly_nonneg`,
  `ProbabilityTheory.eval_one_iterate_derivative_obstructionPoly_eq_zero_iff`: Proposition 5.2,
  giving the falling-factorial expansion, nonnegativity, and order-statistic plateau
  characterization for $\frac{d^k}{dq^k} G(\mathbf{x}; q)\big|_{q=1}$.
* `ProbabilityTheory.sum_pairEMD_div_le_genEMD`,
  `ProbabilityTheory.genEMD_eq_sum_pairEMD_div_iff`: Corollary 5.3, proving the edge-sum lower
  bound and characterizing when $\mathrm{EMD}(\mathbf{x})$ is determined solely by the scaled sum
  of pairwise distances.
* `ProbabilityTheory.ericksonExampleTuple`, `ProbabilityTheory.genEMD_ericksonExampleTuple`,
  `ProbabilityTheory.obstructionPoly_ericksonExampleTuple`,
  `ProbabilityTheory.eval_one_second_deriv_ericksonExampleTuple`,
  `ProbabilityTheory.sum_pairEMD_ericksonExampleTuple`,
  `ProbabilityTheory.strict_lt_genEMD_ericksonExampleTuple`,
  `ProbabilityTheory.fourTupleEdgeExact`,
  `ProbabilityTheory.genEMD_fourTupleEdgeExact_eq_sum_pairEMD_div`: Example 5.4 ($n = 3, d = 6$)
  witnessing strict obstruction $G''(\mathbf{x}; 1) > 0$, and an injective $4$-tuple
  ($n = 2, d = 4$) witnessing nontrivial equality in Corollary 5.3.

## Source correspondence

* `\label{sec:CM}` — module `Papers.arxiv_2406_07972.CayleyMenger`.
* `\label{EMD d=2}` — `ProbabilityTheory.pairEMD`, `ProbabilityTheory.pairEMD_eq_sum_abs_sub`.
* `\label{EMD CM d=2}` — `ProbabilityTheory.genEMD_fin_three_eq_half_sum`.
* `\label{g}` — `ProbabilityTheory.obstructionPoly`, `ProbabilityTheory.eval_obstructionPoly`,
  `ProbabilityTheory.degree_obstructionPoly_le`.
* `\label{G' = EMD}` — `ProbabilityTheory.eval_one_derivative_obstructionPoly`,
  `ProbabilityTheory.genEMD_eq_zero_iff`.
* `\label{CM preview}`, `\label{two sums}` —
  `ProbabilityTheory.sum_leeWeight_mul_sub_cumulOrderStatDiff_eq_sum_pairEMD`,
  `ProbabilityTheory.genEMD_eq_cayleyMenger`.
* `\label{prop:G derivatives}` —
  `ProbabilityTheory.eval_one_iterate_derivative_obstructionPoly_eq`,
  `ProbabilityTheory.eval_one_iterate_derivative_obstructionPoly_nonneg`,
  `ProbabilityTheory.eval_one_iterate_derivative_obstructionPoly_eq_zero_iff`.
* `\label{cor:EMD=edges}` — `ProbabilityTheory.sum_pairEMD_div_le_genEMD`,
  `ProbabilityTheory.genEMD_eq_sum_pairEMD_div_iff`.
* `\label{ex:G}`, `\label{G'' in example}` —
  `ProbabilityTheory.ericksonExampleTuple`,
  `ProbabilityTheory.l1Dispersion_cumulSlice_ericksonExampleTuple`,
  `ProbabilityTheory.genEMD_ericksonExampleTuple`,
  `ProbabilityTheory.obstructionPoly_ericksonExampleTuple`,
  `ProbabilityTheory.eval_one_second_deriv_ericksonExampleTuple`,
  `ProbabilityTheory.sum_pairEMD_ericksonExampleTuple`,
  `ProbabilityTheory.strict_lt_genEMD_ericksonExampleTuple`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset

namespace ProbabilityTheory

/-! ### 1. Pairwise and triple specializations -/

/-- The classical ($2$-marginal) earth mover's distance $\mathrm{EMD}(x, y)$ between two vectors
`x y : EuclideanSpace ℝ (Fin (n + 1))`, defined as the specialization `genEMD ![x, y]`. -/
def pairEMD {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  genEMD ![x, y]

/-- Definitional expansion of `pairEMD`. -/
theorem pairEMD_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    pairEMD x y = genEMD ![x, y] := by rfl

/-- The pairwise earth mover's distance `pairEMD x y` is always nonnegative. -/
theorem pairEMD_nonneg {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ pairEMD x y := by
  rw [pairEMD_def]
  exact genEMD_nonneg ![x, y]

/-- For distributions `x, y ∈ probSimplex n`, the pairwise earth mover's distance equals the
$L^1$ distance between their cumulative distribution vectors:
$\mathrm{EMD}(x, y) = \sum_{j=1}^n |X_j - Y_j|$. -/
theorem pairEMD_eq_sum_abs_sub {n : ℕ} {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (hy : y ∈ probSimplex n) :
    pairEMD x y = ∑ j : Fin n, |cumulDist x j - cumulDist y j| := by
  have hxy : ∀ i : Fin 2, ![x, y] i ∈ probSimplex n := Fin.forall_fin_two.mpr ⟨hx, hy⟩
  rw [pairEMD_def, genEMD_eq_sum_l1Dispersion hxy]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.l1Dispersion_fin_two, cumulSlice_apply, cumulSlice_apply]
  rfl

/-- Symmetry of `pairEMD` on `probSimplex n`. -/
theorem pairEMD_comm {n : ℕ} {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (hy : y ∈ probSimplex n) :
    pairEMD x y = pairEMD y x := by
  rw [pairEMD_eq_sum_abs_sub hx hy, pairEMD_eq_sum_abs_sub hy hx]
  exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- Reflexivity of `pairEMD` on `probSimplex n`: `pairEMD x x = 0`. -/
theorem pairEMD_self_of_mem_probSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) :
    pairEMD x x = 0 := by
  rw [pairEMD_eq_sum_abs_sub hx hx]
  simp

private lemma sum_prod_abs_sub_eq_two_mul_sum_lt {d : ℕ} (z : Fin d → ℝ) :
    (∑ p : Fin d × Fin d, |z p.1 - z p.2|) =
      2 * ∑ p : Fin d × Fin d with p.1 < p.2, |z p.1 - z p.2| := by
  let s_lt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
  let s_gt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 < p.1
  let s_eq : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hdisj₁ : Disjoint s_lt s_gt :=
    Finset.disjoint_filter.mpr fun p _ h₁ h₂ ↦ lt_asymm h₁ h₂
  have hdisj₂ : Disjoint (s_lt ∪ s_gt) s_eq := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun p _ h₁ h₂ ↦ h₁.ne h₂,
      Finset.disjoint_filter.mpr fun p _ h₁ h₂ ↦ h₁.ne' h₂⟩
  have huniv : (Finset.univ : Finset (Fin d × Fin d)) = (s_lt ∪ s_gt) ∪ s_eq := by
    ext p
    simp only [s_lt, s_gt, s_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have heq_zero : ∑ p ∈ s_eq, |z p.1 - z p.2| = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rw [(Finset.mem_filter.mp hp).2, sub_self, abs_zero]
  have hswap : ∑ p ∈ s_gt, |z p.1 - z p.2| = ∑ p ∈ s_lt, |z p.1 - z p.2| := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simpa [s_gt, s_lt] using hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, by simpa [s_gt, s_lt] using hp, Prod.swap_swap p⟩
    · intro p _
      exact abs_sub_comm (z p.1) (z p.2)
  change (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)), |z p.1 - z p.2|) =
    2 * ∑ p ∈ s_lt, |z p.1 - z p.2|
  rw [huniv, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁, heq_zero, add_zero, hswap, two_mul]

private lemma l1Dispersion_fin_three (a b c : ℝ) :
    Real.l1Dispersion ![a, b, c] = (|a - b| + |a - c| + |b - c|) / 2 := by
  let u : Fin 3 → ℝ := ![a, b, c]
  let σ : Equiv.Perm (Fin 3) := Tuple.sort u
  have hdisp : Real.l1Dispersion u = u (σ 2) - u (σ 0) := by
    rw [l1Dispersion_eq_sum_orderStatistic_sub, Fin.sum_univ_one]
    simp [TauCeti.orderStatistic_def, σ]
  have hmono01 : u (σ 0) ≤ u (σ 1) := Tuple.monotone_sort u (by decide)
  have hmono12 : u (σ 1) ≤ u (σ 2) := Tuple.monotone_sort u (by decide)
  have hmono02 : u (σ 0) ≤ u (σ 2) := hmono01.trans hmono12
  have hperm : (∑ p : Fin 3 × Fin 3, |u (σ p.1) - u (σ p.2)|) =
      ∑ p : Fin 3 × Fin 3, |u p.1 - u p.2| :=
    Equiv.sum_comp (Equiv.prodCongr σ σ) (fun p : Fin 3 × Fin 3 ↦ |u p.1 - u p.2|)
  have hlhs : (∑ p : Fin 3 × Fin 3, |u (σ p.1) - u (σ p.2)|) = 4 * (u (σ 2) - u (σ 0)) := by
    rw [sum_prod_abs_sub_eq_two_mul_sum_lt (fun k ↦ u (σ k)), Finset.sum_filter,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, show ¬(0 : Fin 3) < 0 by decide,
      show (0 : Fin 3) < 1 by decide, show (0 : Fin 3) < 2 by decide,
      show ¬(1 : Fin 3) < 0 by decide, show ¬(1 : Fin 3) < 1 by decide,
      show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) < 0 by decide,
      show ¬(2 : Fin 3) < 1 by decide, show ¬(2 : Fin 3) < 2 by decide, ↓reduceIte]
    rw [abs_sub_comm (u (σ 0)) (u (σ 1)), abs_of_nonneg (sub_nonneg.mpr hmono01),
      abs_sub_comm (u (σ 0)) (u (σ 2)), abs_of_nonneg (sub_nonneg.mpr hmono02),
      abs_sub_comm (u (σ 1)) (u (σ 2)), abs_of_nonneg (sub_nonneg.mpr hmono12)]
    ring
  have hrhs : (∑ p : Fin 3 × Fin 3, |u p.1 - u p.2|) = 2 * (|a - b| + |a - c| + |b - c|) := by
    rw [sum_prod_abs_sub_eq_two_mul_sum_lt u, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, show ¬(0 : Fin 3) < 0 by decide,
      show (0 : Fin 3) < 1 by decide, show (0 : Fin 3) < 2 by decide,
      show ¬(1 : Fin 3) < 0 by decide, show ¬(1 : Fin 3) < 1 by decide,
      show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) < 0 by decide,
      show ¬(2 : Fin 3) < 1 by decide, show ¬(2 : Fin 3) < 2 by decide, ↓reduceIte, u]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  change Real.l1Dispersion u = _
  linarith

/-- **Heron / Semiperimeter Formula for Three Distributions ($d = 3$).** For any three
distributions `x, y, z ∈ probSimplex n`, the generalized earth mover's distance equals half the sum
of the three pairwise earth mover's distances:
$\mathrm{EMD}(x, y, z) = \frac{1}{2}(\mathrm{EMD}(x, y) + \mathrm{EMD}(x, z) + \mathrm{EMD}(y, z))$.
-/
theorem genEMD_fin_three_eq_half_sum {n : ℕ} {x y z : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (hy : y ∈ probSimplex n) (hz : z ∈ probSimplex n) :
    genEMD ![x, y, z] = (pairEMD x y + pairEMD x z + pairEMD y z) / 2 := by
  have hxyz : ∀ i : Fin 3, ![x, y, z] i ∈ probSimplex n := by
    intro i
    fin_cases i <;> assumption
  rw [genEMD_eq_sum_l1Dispersion hxyz, pairEMD_eq_sum_abs_sub hx hy,
    pairEMD_eq_sum_abs_sub hx hz, pairEMD_eq_sum_abs_sub hy hz, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hslice : cumulSlice ![x, y, z] j = ![cumulDist x j, cumulDist y j, cumulDist z j] := by
    ext i
    fin_cases i <;> simp [cumulSlice_apply]
  rw [hslice, l1Dispersion_fin_three]

/-! ### 2. The obstruction polynomial $G(\mathbf{x}; q)$ and its first derivative -/

/-- The formal obstruction polynomial
$G(\mathbf{x}; q) = \sum_{i=1}^{d-1} \sum_{j=1}^n \Delta X^{(i)}_j \,
q^{\mathrm{wt}_{\mathrm{L}}(i)}$ in `Polynomial ℝ` associated to a $d$-tuple
`x : Fin d → EuclideanSpace ℝ (Fin (n + 1))`. -/
def obstructionPoly {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) : Polynomial ℝ :=
  ∑ i : Fin (d - 1), ∑ j : Fin n,
    Polynomial.C (cumulOrderStatDiff x j i) * Polynomial.X ^ leeWeight d (i.1 + 1)

/-- Definitional expansion of `obstructionPoly`. -/
theorem obstructionPoly_def {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    obstructionPoly x =
      ∑ i : Fin (d - 1), ∑ j : Fin n,
        Polynomial.C (cumulOrderStatDiff x j i) * Polynomial.X ^ leeWeight d (i.1 + 1) := by rfl

@[simp, grind =]
theorem eval_obstructionPoly {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (q : ℝ) :
    (obstructionPoly x).eval q =
      ∑ i : Fin (d - 1), ∑ j : Fin n,
        cumulOrderStatDiff x j i * q ^ leeWeight d (i.1 + 1) := by
  simp [obstructionPoly_def, Polynomial.eval_finsetSum]

/-- The formal degree of `obstructionPoly x` is at most $\lfloor d / 2 \rfloor$. -/
theorem degree_obstructionPoly_le {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    (obstructionPoly x).degree ≤ ((d / 2 : ℕ) : WithBot ℕ) := by
  rw [obstructionPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans
    (WithBot.coe_le_coe.mpr (leeWeight_le_half d (i.1 + 1)))

/-- Evaluating the first derivative of `obstructionPoly x` at $q = 1$ recovers the generalized
earth mover's distance: $G'(\mathbf{x}; 1) = \mathrm{EMD}(\mathbf{x})$. -/
theorem eval_one_derivative_obstructionPoly {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) :
    (obstructionPoly x).derivative.eval 1 = genEMD x := by
  rw [obstructionPoly_def, genEMD_eq_sum_l1Dispersion hx]
  simp only [map_sum, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    mul_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cumulOrderStatDiff_def, mul_comm]

/-- For distributions `x i ∈ probSimplex n`, the generalized earth mover's distance vanishes if and
only if all distributions in the tuple are equal:
$\mathrm{EMD}(\mathbf{x}) = 0 \iff \forall i_1, i_2,\; x^{i_1} = x^{i_2}$. -/
theorem genEMD_eq_zero_iff {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) :
    genEMD x = 0 ↔ ∀ i₁ i₂ : Fin d, x i₁ = x i₂ := by
  rw [genEMD_eq_sum_l1Dispersion hx]
  simp_rw [l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff, ← cumulOrderStatDiff_def]
  have hsum_zero :
      (∑ j : Fin n, ∑ i : Fin (d - 1),
          (leeWeight d (i.1 + 1) : ℝ) * cumulOrderStatDiff x j i) = 0 ↔
        ∀ (j : Fin n) (i : Fin (d - 1)), cumulOrderStatDiff x j i = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (cumulOrderStatDiff_nonneg x j i))]
    simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (cumulOrderStatDiff_nonneg x _ i))]
    constructor
    · intro h j i
      have hpos : 0 < (leeWeight d (i.1 + 1) : ℝ) := by
        exact_mod_cast (leeWeight_pos_iff (by omega)).mpr ⟨by omega, by omega⟩
      exact (mul_eq_zero.mp (h j (Finset.mem_univ j) i (Finset.mem_univ i))).resolve_left hpos.ne'
    · intro h j _ i _
      rw [h j i, mul_zero]
  rw [hsum_zero]
  constructor
  · intro hdiff i₁ i₂
    refine eq_of_mem_probSimplex_of_cumulDist_eq (hx i₁) (hx i₂) fun j ↦ ?_
    let σ := Tuple.sort (cumulSlice x j)
    have hstat : ∀ r s : Fin d, cumulOrderStat x j r = cumulOrderStat x j s := by
      intro r s
      rcases le_total r s with hrs | hsr
      · have htel := cumulOrderStat_sub_eq_sum_cumulOrderStatDiff x j hrs
        rw [Finset.sum_eq_zero fun i _ ↦ hdiff j i] at htel
        linarith
      · have htel := cumulOrderStat_sub_eq_sum_cumulOrderStatDiff x j hsr
        rw [Finset.sum_eq_zero fun i _ ↦ hdiff j i] at htel
        linarith
    have h₁ : cumulDist (x i₁) j = cumulOrderStat x j (σ.symm i₁) := by
      simp [cumulOrderStat_def, TauCeti.orderStatistic_def, σ]
    have h₂ : cumulDist (x i₂) j = cumulOrderStat x j (σ.symm i₂) := by
      simp [cumulOrderStat_def, TauCeti.orderStatistic_def, σ]
    rw [h₁, h₂, hstat]
  · intro heq j i
    rw [cumulOrderStatDiff_eq_sub, cumulOrderStat_def, cumulOrderStat_def,
      TauCeti.orderStatistic_def, TauCeti.orderStatistic_def, cumulSlice_apply, cumulSlice_apply,
      heq _ _, sub_self]

/-! ### 3. Theorem 5.1: Cayley--Menger type formula for the generalized EMD -/

private lemma card_pairs_sep_fin {d : ℕ} (i : Fin (d - 1)) :
    #{p : Fin d × Fin d | p.1.1 ≤ i.1 ∧ i.1 < p.2.1} = (i.1 + 1) * (d - (i.1 + 1)) := by
  let i₀ : Fin d := ⟨i.1, by omega⟩
  let s₁ : Finset (Fin d) := Finset.Iic i₀
  let s₂ : Finset (Fin d) := Finset.Ioi i₀
  have hprod : ({p : Fin d × Fin d | p.1.1 ≤ i.1 ∧ i.1 < p.2.1} : Finset (Fin d × Fin d)) =
      s₁ ×ˢ s₂ := by
    ext p
    simp [s₁, s₂, i₀, Fin.le_def, Fin.lt_def]
  have hs₁ : s₁.card = i.1 + 1 := Fin.card_Iic i₀
  have hs₂ : s₂.card = d - (i.1 + 1) := by
    have hpart : s₁.card + s₂.card = d := by
      have hs₂_eq : s₂ = Finset.univ.filter (fun k : Fin d ↦ ¬ k ≤ i₀) := by
        ext k
        simp [s₂]
      have hs₁_eq : s₁ = Finset.univ.filter (fun k : Fin d ↦ k ≤ i₀) := by
        ext k
        simp [s₁]
      rw [hs₁_eq, hs₂_eq, Finset.card_filter_add_card_filter_not, Finset.card_fin]
    omega
  rw [hprod, Finset.card_product, hs₁, hs₂]

private lemma sum_orderStat_sub_lt_eq_sum_abs_sub_lt {d : ℕ} (y : Fin d → ℝ) :
    (∑ p : Fin d × Fin d with p.1 < p.2,
        (TauCeti.orderStatistic p.2 y - TauCeti.orderStatistic p.1 y)) =
      ∑ p : Fin d × Fin d with p.1 < p.2, |y p.1 - y p.2| := by
  let z : Fin d → ℝ := fun k ↦ TauCeti.orderStatistic k y
  have hz_abs : (∑ p : Fin d × Fin d with p.1 < p.2, (z p.2 - z p.1)) =
      ∑ p : Fin d × Fin d with p.1 < p.2, |z p.1 - z p.2| := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hle : z p.1 ≤ z p.2 := by
      dsimp only [z]
      rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort y (Finset.mem_filter.mp hp).2.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hperm : (∑ p : Fin d × Fin d, |z p.1 - z p.2|) =
      ∑ p : Fin d × Fin d, |y p.1 - y p.2| := by
    dsimp only [z]
    simp_rw [TauCeti.orderStatistic_def]
    exact Equiv.sum_comp (Equiv.prodCongr (Tuple.sort y) (Tuple.sort y))
      (fun p : Fin d × Fin d ↦ |y p.1 - y p.2|)
  have h₁ := sum_prod_abs_sub_eq_two_mul_sum_lt z
  have h₂ := sum_prod_abs_sub_eq_two_mul_sum_lt y
  change (∑ p : Fin d × Fin d with p.1 < p.2, (z p.2 - z p.1)) = _
  linarith

/-- Pairwise-edge sum identity: for `x i ∈ probSimplex n`,
$\sum_{j=1}^n \sum_{i=1}^{d-1} \mathrm{wt}_{\mathrm{L}}(i)(d - \mathrm{wt}_{\mathrm{L}}(i))
\Delta X^{(i)}_j = \sum_{1 \le k < \ell \le d} \mathrm{EMD}(x^k, x^\ell)$. -/
theorem sum_leeWeight_mul_sub_cumulOrderStatDiff_eq_sum_pairEMD {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) :
    (∑ j : Fin n, ∑ i : Fin (d - 1),
        (leeWeight d (i.1 + 1) : ℝ) * ((d : ℝ) - (leeWeight d (i.1 + 1) : ℝ)) *
          cumulOrderStatDiff x j i) =
      ∑ p : Fin d × Fin d with p.1 < p.2, pairEMD (x p.1) (x p.2) := by
  have hpair :
      (∑ p : Fin d × Fin d with p.1 < p.2, pairEMD (x p.1) (x p.2)) =
        ∑ j : Fin n, ∑ p : Fin d × Fin d with p.1 < p.2,
          |cumulDist (x p.1) j - cumulDist (x p.2) j| := by
    simp_rw [pairEMD_eq_sum_abs_sub (hx _) (hx _)]
    exact Finset.sum_comm
  rw [hpair]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin (d - 1),
      (leeWeight d (i.1 + 1) : ℝ) * ((d : ℝ) - (leeWeight d (i.1 + 1) : ℝ)) *
          cumulOrderStatDiff x j i =
        ∑ p : Fin d × Fin d with p.1.1 ≤ i.1 ∧ i.1 < p.2.1, cumulOrderStatDiff x j i := by
    intro i
    have hi_le : i.1 + 1 ≤ d := by omega
    have hw_le : leeWeight d (i.1 + 1) ≤ d := by
      rw [leeWeight_def]
      exact min_le_of_left_le hi_le
    have hprod_nat :
        (leeWeight d (i.1 + 1) : ℝ) * ((d : ℝ) - (leeWeight d (i.1 + 1) : ℝ)) =
          (((i.1 + 1) * (d - (i.1 + 1)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hw_le, ← Nat.cast_mul, leeWeight_mul_sub hi_le]
    rw [hprod_nat, ← card_pairs_sep_fin i, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hterm]
  have hswap :
      (∑ i : Fin (d - 1),
          ∑ p : Fin d × Fin d with p.1.1 ≤ i.1 ∧ i.1 < p.2.1, cumulOrderStatDiff x j i) =
        ∑ p : Fin d × Fin d with p.1 < p.2,
          ∑ i : Fin (d - 1) with p.1.1 ≤ i.1 ∧ i.1 < p.2.1, cumulOrderStatDiff x j i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · rfl
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hi
      · exact absurd (Fin.lt_def.mpr (lt_of_le_of_lt hi.1 hi.2)) hp
      · rfl
  rw [hswap]
  have htel :
      (∑ p : Fin d × Fin d with p.1 < p.2,
          ∑ i : Fin (d - 1) with p.1.1 ≤ i.1 ∧ i.1 < p.2.1, cumulOrderStatDiff x j i) =
        ∑ p : Fin d × Fin d with p.1 < p.2,
          (TauCeti.orderStatistic p.2 (cumulSlice x j) -
            TauCeti.orderStatistic p.1 (cumulSlice x j)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← cumulOrderStat_sub_eq_sum_cumulOrderStatDiff x j (Finset.mem_filter.mp hp).2.le,
      cumulOrderStat_def, cumulOrderStat_def]
  rw [htel, sum_orderStat_sub_lt_eq_sum_abs_sub_lt (cumulSlice x j)]
  simp_rw [cumulSlice_apply]

/-- Iterated formal derivatives of `obstructionPoly x` evaluated at $q = 1$ expand in terms of
falling factorials `Nat.descFactorial` of the Lee weights. -/
theorem eval_one_iterate_derivative_obstructionPoly_eq {n d : ℕ} (k : ℕ)
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    (Polynomial.derivative^[k] (obstructionPoly x)).eval 1 =
      ∑ i : Fin (d - 1), ∑ j : Fin n,
        cumulOrderStatDiff x j i * (Nat.descFactorial (leeWeight d (i.1 + 1)) k : ℝ) := by
  rw [obstructionPoly_def, Polynomial.iterate_derivative_sum]
  simp only [Polynomial.iterate_derivative_sum, Polynomial.iterate_derivative_C_mul,
    Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]

private lemma cast_descFactorial_two (m : ℕ) :
    (Nat.descFactorial m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  rcases m with _ | m
  · simp
  · simp [Nat.descFactorial_succ, mul_comm]

/-- **Cayley--Menger Type Formula for Generalized EMD.** For $d \ge 2$ and any
$d$-tuple `x` of distributions in `probSimplex n`,
$$\mathrm{EMD}(\mathbf{x}) = \frac{1}{d - 1}\left(G''(\mathbf{x}; 1) +
\sum_{1 \le k < \ell \le d} \mathrm{EMD}(x^k, x^\ell)\right).$$ -/
theorem genEMD_eq_cayleyMenger {n d : ℕ} (hd : 2 ≤ d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) :
    genEMD x =
      (1 / ((d : ℝ) - 1)) *
        ((obstructionPoly x).derivative.derivative.eval 1 +
          ∑ p : Fin d × Fin d with p.1 < p.2, pairEMD (x p.1) (x p.2)) := by
  have hd_pos : 0 < (d : ℝ) - 1 := by
    have hcast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_ne : (d : ℝ) - 1 ≠ 0 := hd_pos.ne'
  have hderiv2 :
      (obstructionPoly x).derivative.derivative.eval 1 =
        ∑ j : Fin n, ∑ i : Fin (d - 1),
          (leeWeight d (i.1 + 1) : ℝ) * ((leeWeight d (i.1 + 1) : ℝ) - 1) *
            cumulOrderStatDiff x j i := by
    change (Polynomial.derivative^[2] (obstructionPoly x)).eval 1 = _
    rw [eval_one_iterate_derivative_obstructionPoly_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cast_descFactorial_two]
    ring
  have hsum :
      ((d : ℝ) - 1) * genEMD x =
        (obstructionPoly x).derivative.derivative.eval 1 +
          ∑ p : Fin d × Fin d with p.1 < p.2, pairEMD (x p.1) (x p.2) := by
    rw [genEMD_eq_sum_l1Dispersion hx, hderiv2,
      ← sum_leeWeight_mul_sub_cumulOrderStatDiff_eq_sum_pairEMD hx, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← cumulOrderStatDiff_def]
    ring
  rw [← hsum]
  field_simp [hd_ne]

/-! ### 4. Higher obstruction derivatives and pairwise-edge reconstruction -/

/-- **Nonnegativity of Higher Obstruction Derivatives.** Every formal derivative
$\frac{d^k}{dq^k} G(\mathbf{x}; q)\big|_{q=1}$ is nonnegative. -/
theorem eval_one_iterate_derivative_obstructionPoly_nonneg {n d : ℕ} (k : ℕ)
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ (Polynomial.derivative^[k] (obstructionPoly x)).eval 1 := by
  rw [eval_one_iterate_derivative_obstructionPoly_eq]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (cumulOrderStatDiff_nonneg x j i) (Nat.cast_nonneg _)

/-- **Vanishing Characterization of Higher Obstruction Derivatives.**
The $k$-th formal derivative $\frac{d^k}{dq^k} G(\mathbf{x}; q)\big|_{q=1}$ vanishes if and only if
the interior cumulative order statistics $X^{(k)}_j = \cdots = X^{(d - k + 1)}_j$ coincide across
every slice $1 \le j \le n$ (written $0$-indexed on `r, s : Fin d` as
`k ≤ r.1 + 1 → r ≤ s → s.1 + k ≤ d`). -/
theorem eval_one_iterate_derivative_obstructionPoly_eq_zero_iff
    {n d : ℕ} (k : ℕ) (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    (Polynomial.derivative^[k] (obstructionPoly x)).eval 1 = 0 ↔
      ∀ (j : Fin n) (r s : Fin d),
        k ≤ r.1 + 1 → r ≤ s → s.1 + k ≤ d →
          cumulOrderStat x j r = cumulOrderStat x j s := by
  rw [eval_one_iterate_derivative_obstructionPoly_eq]
  have hsum_zero :
      (∑ i : Fin (d - 1), ∑ j : Fin n,
          cumulOrderStatDiff x j i * (Nat.descFactorial (leeWeight d (i.1 + 1)) k : ℝ)) = 0 ↔
        ∀ (j : Fin n) (i : Fin (d - 1)),
          k ≤ i.1 + 1 → (i.1 + 1) + k ≤ d → cumulOrderStatDiff x j i = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (cumulOrderStatDiff_nonneg x j i) (Nat.cast_nonneg _))]
    simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (cumulOrderStatDiff_nonneg x j _) (Nat.cast_nonneg _))]
    constructor
    · intro h j i hk₁ hk₂
      have hw : k ≤ leeWeight d (i.1 + 1) := by
        rw [le_leeWeight_iff]
        exact ⟨hk₁, by omega⟩
      have hdesc_ne : (Nat.descFactorial (leeWeight d (i.1 + 1)) k : ℝ) ≠ 0 := by
        exact_mod_cast mt Nat.descFactorial_eq_zero_iff_lt.mp (not_lt.mpr hw)
      exact (mul_eq_zero.mp (h i (Finset.mem_univ i) j (Finset.mem_univ j))).resolve_right hdesc_ne
    · intro h i _ j _
      by_cases hw : k ≤ leeWeight d (i.1 + 1)
      · rw [le_leeWeight_iff] at hw
        have hi_le : i.1 + 1 ≤ d := by omega
        rw [h j i hw.1 (by omega), zero_mul]
      · have hlt : leeWeight d (i.1 + 1) < k := lt_of_not_ge hw
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero]
  rw [hsum_zero]
  constructor
  · intro hdiff j r s hr hrs hs
    have htel := cumulOrderStat_sub_eq_sum_cumulOrderStatDiff x j hrs
    have hzero :
        (∑ i : Fin (d - 1) with r.1 ≤ i.1 ∧ i.1 < s.1, cumulOrderStatDiff x j i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := (Finset.mem_filter.mp hi).2
      exact hdiff j i (by omega) (by omega)
    linarith
  · intro hplateau j i hk₁ hk₂
    have heq := hplateau j ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ hk₁
      (Fin.mk_le_mk.mpr (Nat.le_succ i.1)) hk₂
    rw [cumulOrderStatDiff_eq_sub, heq, sub_self]

/-- **Edge-Sum Lower Bound for Generalized EMD.** For $d \ge 2$ and any
$d$-tuple `x` of distributions in `probSimplex n`,
$\frac{1}{d - 1} \sum_{1 \le k < \ell \le d} \mathrm{EMD}(x^k, x^\ell)
\le \mathrm{EMD}(\mathbf{x})$. -/
theorem sum_pairEMD_div_le_genEMD {n d : ℕ} (hd : 2 ≤ d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) :
    (1 / ((d : ℝ) - 1)) *
      (∑ p : Fin d × Fin d with p.1 < p.2, pairEMD (x p.1) (x p.2)) ≤ genEMD x := by
  rw [genEMD_eq_cayleyMenger hd hx]
  have hd_nonneg : 0 ≤ 1 / ((d : ℝ) - 1) := by
    have hcast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg zero_le_one (by linarith)
  have hg2_nonneg : 0 ≤ (obstructionPoly x).derivative.derivative.eval 1 :=
    eval_one_iterate_derivative_obstructionPoly_nonneg 2 x
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg2_nonneg) hd_nonneg

/-- **Equality Characterization for Edge Reconstruction.** For $d \ge 2$
and `x i ∈ probSimplex n`, the generalized earth mover's distance equals
$\frac{1}{d - 1} \sum_{1 \le k < \ell \le d} \mathrm{EMD}(x^k, x^\ell)$ if and only if
$X^{(2)}_j = X^{(3)}_j = \cdots = X^{(d - 1)}_j$ for all $1 \le j \le n$. -/
theorem genEMD_eq_sum_pairEMD_div_iff {n d : ℕ} (hd : 2 ≤ d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) :
    genEMD x =
        (1 / ((d : ℝ) - 1)) *
          (∑ p : Fin d × Fin d with p.1 < p.2, pairEMD (x p.1) (x p.2)) ↔
      ∀ (j : Fin n) (r s : Fin d),
        2 ≤ r.1 + 1 → r ≤ s → s.1 + 2 ≤ d →
          cumulOrderStat x j r = cumulOrderStat x j s := by
  rw [genEMD_eq_cayleyMenger hd hx]
  have hd_ne : 1 / ((d : ℝ) - 1) ≠ 0 := by
    have hcast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact one_div_ne_zero (by linarith)
  rw [mul_eq_mul_left_iff, or_iff_left hd_ne, add_eq_right]
  exact eval_one_iterate_derivative_obstructionPoly_eq_zero_iff 2 x

/-! ### 5. Example 5.4 and non-constant equality witness for Corollary 5.3 -/

private lemma cumulOrderStat_eq_of_monotone_perm {n d : ℕ}
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n)
    (σ : Equiv.Perm (Fin d)) (hmono : Monotone fun k ↦ cumulDist (x (σ k)) j)
    (k : Fin d) :
    cumulOrderStat x j k = cumulDist (x (σ k)) j := by
  rw [cumulOrderStat_def]
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff]
  simp_rw [cumulSlice_apply]
  have hcard : #{i : Fin d | cumulDist (x i) j ≤ t} =
      #{r : Fin d | cumulDist (x (σ r)) j ≤ t} := by
    refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i₁ _ i₂ _ h
      exact σ.symm.injective h
    · intro r hr
      exact ⟨σ r, by simpa using hr, σ.symm_apply_apply r⟩
  rw [hcard]
  constructor
  · intro hlt
    by_contra hnot
    have hgt : t < cumulDist (x (σ k)) j := lt_of_not_ge hnot
    have hsub : ({r : Fin d | cumulDist (x (σ r)) j ≤ t} : Finset (Fin d)) ⊆
        Finset.Iio k := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Finset.mem_Iio]
      by_contra hle
      linarith [hmono (le_of_not_gt hle)]
    have hle_card := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio k)
    omega
  · intro hle
    have hsub : Finset.Iic k ⊆
        ({r : Fin d | cumulDist (x (σ r)) j ≤ t} : Finset (Fin d)) := by
      intro r hr
      rw [Finset.mem_Iic] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hmono hr).trans hle
    have hle_card := (Fin.card_Iic k).symm.trans_le (Finset.card_le_card hsub)
    omega

/-- Worked $6$-tuple of probability distributions in `probSimplex 3` ($n = 3, d = 6$) witnessing a
strictly positive second-derivative obstruction $G''(\mathbf{x}; 1) > 0$. -/
def ericksonExampleTuple (i : Fin 6) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm <|
    ![![1 / 5, 1 / 5, 1 / 5, 2 / 5],
      ![3 / 10, 0, 2 / 5, 3 / 10],
      ![3 / 5, 0, 3 / 10, 1 / 10],
      ![0, 1 / 5, 1 / 10, 7 / 10],
      ![7 / 10, 1 / 10, 1 / 5, 0],
      ![1 / 10, 2 / 5, 0, 1 / 2]] i

/-- Definitional expansion of `ericksonExampleTuple`. -/
theorem ericksonExampleTuple_def (i : Fin 6) :
    ericksonExampleTuple i =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        (![![1 / 5, 1 / 5, 1 / 5, 2 / 5],
          ![3 / 10, 0, 2 / 5, 3 / 10],
          ![3 / 5, 0, 3 / 10, 1 / 10],
          ![0, 1 / 5, 1 / 10, 7 / 10],
          ![7 / 10, 1 / 10, 1 / 5, 0],
          ![1 / 10, 2 / 5, 0, 1 / 2]] i) := by rfl

@[simp, grind =]
theorem ericksonExampleTuple_apply (i : Fin 6) (k : Fin 4) :
    ericksonExampleTuple i k =
      ![![1 / 5, 1 / 5, 1 / 5, 2 / 5],
        ![3 / 10, 0, 2 / 5, 3 / 10],
        ![3 / 5, 0, 3 / 10, 1 / 10],
        ![0, 1 / 5, 1 / 10, 7 / 10],
        ![7 / 10, 1 / 10, 1 / 5, 0],
        ![1 / 10, 2 / 5, 0, 1 / 2]] i k := by rfl

/-- Every distribution in `ericksonExampleTuple` belongs to `probSimplex 3`. -/
theorem ericksonExampleTuple_mem_probSimplex :
    ∀ i : Fin 6, ericksonExampleTuple i ∈ probSimplex 3 := by
  intro i
  rw [mem_probSimplex_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases k <;> norm_num [ericksonExampleTuple_apply]
  · rw [Fin.sum_univ_four]
    fin_cases i <;> norm_num [ericksonExampleTuple_apply]

private lemma cumulDist_ericksonExampleTuple (i : Fin 6) (j : Fin 3) :
    cumulDist (ericksonExampleTuple i) j =
      ![![1 / 5, 2 / 5, 3 / 5],
        ![3 / 10, 3 / 10, 7 / 10],
        ![3 / 5, 3 / 5, 9 / 10],
        ![0, 1 / 5, 3 / 10],
        ![7 / 10, 4 / 5, 1],
        ![1 / 10, 1 / 2, 1 / 2]] i j := by
  have hfilter : Finset.Iic j.castSucc = Finset.univ.filter (fun k ↦ k ≤ j.castSucc) := by
    ext k
    simp
  rw [cumulDist_def, hfilter, Finset.sum_filter, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def, ericksonExampleTuple_apply]

private lemma cumulOrderStat_ericksonExampleTuple (j : Fin 3) (k : Fin 6) :
    cumulOrderStat ericksonExampleTuple j k =
      ![![0, 1 / 10, 1 / 5, 3 / 10, 3 / 5, 7 / 10],
        ![1 / 5, 3 / 10, 2 / 5, 1 / 2, 3 / 5, 4 / 5],
        ![3 / 10, 1 / 2, 3 / 5, 7 / 10, 9 / 10, 1]] j k := by
  let σ₀₂ : Equiv.Perm (Fin 6) :=
    { toFun := ![3, 5, 0, 1, 2, 4]
      invFun := ![2, 3, 4, 0, 5, 1]
      left_inv := by decide
      right_inv := by decide }
  let σ₁ : Equiv.Perm (Fin 6) :=
    { toFun := ![3, 1, 0, 5, 2, 4]
      invFun := ![2, 1, 4, 0, 5, 3]
      left_inv := by decide
      right_inv := by decide }
  fin_cases j <;> dsimp only
  · refine (cumulOrderStat_eq_of_monotone_perm ericksonExampleTuple 0 σ₀₂ ?_ k).trans ?_
    · rw [Fin.monotone_iff_le_succ]
      intro r
      fin_cases r <;> norm_num [cumulDist_ericksonExampleTuple, σ₀₂]
    · fin_cases k <;> norm_num [cumulDist_ericksonExampleTuple, σ₀₂]
  · refine (cumulOrderStat_eq_of_monotone_perm ericksonExampleTuple 1 σ₁ ?_ k).trans ?_
    · rw [Fin.monotone_iff_le_succ]
      intro r
      fin_cases r <;> norm_num [cumulDist_ericksonExampleTuple, σ₁]
    · fin_cases k <;> norm_num [cumulDist_ericksonExampleTuple, σ₁]
  · refine (cumulOrderStat_eq_of_monotone_perm ericksonExampleTuple 2 σ₀₂ ?_ k).trans ?_
    · rw [Fin.monotone_iff_le_succ]
      intro r
      fin_cases r <;> norm_num [cumulDist_ericksonExampleTuple, σ₀₂]
    · fin_cases k <;> norm_num [cumulDist_ericksonExampleTuple, σ₀₂]

private lemma cumulOrderStatDiff_ericksonExampleTuple (j : Fin 3) (i : Fin 5) :
    cumulOrderStatDiff ericksonExampleTuple j i =
      ![![1 / 10, 1 / 10, 1 / 10, 3 / 10, 1 / 10],
        ![1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 5],
        ![1 / 5, 1 / 10, 1 / 10, 1 / 5, 1 / 10]] j i := by
  rw [cumulOrderStatDiff_eq_sub, cumulOrderStat_ericksonExampleTuple,
    cumulOrderStat_ericksonExampleTuple]
  fin_cases j <;> fin_cases i <;> norm_num

/-- Cumulative-slice $L^1$ dispersions of `ericksonExampleTuple`:
$C(\mathbf{X}^\bullet_1) = 13/10$, $C(\mathbf{X}^\bullet_2) = 1$, and
$C(\mathbf{X}^\bullet_3) = 6/5$. -/
theorem l1Dispersion_cumulSlice_ericksonExampleTuple :
    Real.l1Dispersion (cumulSlice ericksonExampleTuple 0) = 13 / 10 ∧
      Real.l1Dispersion (cumulSlice ericksonExampleTuple 1) = 1 ∧
      Real.l1Dispersion (cumulSlice ericksonExampleTuple 2) = 6 / 5 := by
  have hslice : ∀ j : Fin 3,
      Real.l1Dispersion (cumulSlice ericksonExampleTuple j) =
        ∑ i : Fin 5, (leeWeight 6 (i.1 + 1) : ℝ) * cumulOrderStatDiff ericksonExampleTuple j i := by
    intro j
    rw [l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← cumulOrderStatDiff_def]
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [hslice, Fin.sum_univ_five]
      simp only [leeWeight_def, cumulOrderStatDiff_ericksonExampleTuple]
      norm_num

/-- Direct generalized earth mover's distance of `ericksonExampleTuple`:
$\mathrm{EMD}(\mathbf{x}) = 13/10 + 1 + 6/5 = 7/2$. -/
theorem genEMD_ericksonExampleTuple :
    genEMD ericksonExampleTuple = 7 / 2 := by
  rw [genEMD_eq_sum_l1Dispersion ericksonExampleTuple_mem_probSimplex, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := l1Dispersion_cumulSlice_ericksonExampleTuple
  rw [h0, h1, h2]
  norm_num

/-- Explicit obstruction polynomial of `ericksonExampleTuple`:
$G(\mathbf{x}; q) = \frac{4}{5} q + \frac{9}{10} q^2 + \frac{3}{10} q^3$. -/
theorem obstructionPoly_ericksonExampleTuple :
    obstructionPoly ericksonExampleTuple =
      Polynomial.C (4 / 5) * Polynomial.X +
        Polynomial.C (9 / 10) * Polynomial.X ^ 2 +
        Polynomial.C (3 / 10) * Polynomial.X ^ 3 := by
  rw [obstructionPoly_def, Fin.sum_univ_five]
  simp only [Fin.sum_univ_three, leeWeight_def, cumulOrderStatDiff_ericksonExampleTuple]
  ext m
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X]
  rcases m with _ | _ | _ | _ | m <;> norm_num

/-- Second formal derivative of `obstructionPoly ericksonExampleTuple` at $q = 1$:
$G''(\mathbf{x}; 1) = 18/5$. -/
theorem eval_one_second_deriv_ericksonExampleTuple :
    (obstructionPoly ericksonExampleTuple).derivative.derivative.eval 1 = 18 / 5 := by
  rw [obstructionPoly_ericksonExampleTuple]
  simp
  norm_num

/-- Sum of all $\binom{6}{2} = 15$ pairwise earth mover's distances of `ericksonExampleTuple`:
$\sum_{1 \le k < \ell \le 6} \mathrm{EMD}(x^k, x^\ell) = 139/10$. -/
theorem sum_pairEMD_ericksonExampleTuple :
    (∑ p : Fin 6 × Fin 6 with p.1 < p.2,
        pairEMD (ericksonExampleTuple p.1) (ericksonExampleTuple p.2)) = 139 / 10 := by
  have hcm := genEMD_eq_cayleyMenger (by decide : 2 ≤ 6) ericksonExampleTuple_mem_probSimplex
  rw [genEMD_ericksonExampleTuple, eval_one_second_deriv_ericksonExampleTuple] at hcm
  linarith

/-- Strict edge-sum inequality for `ericksonExampleTuple`: the scaled sum of pairwise EMDs
($139 / 50$) is strictly smaller than $\mathrm{EMD}(\mathbf{x}) = 7 / 2$. -/
theorem strict_lt_genEMD_ericksonExampleTuple :
    (1 / (6 - 1 : ℝ)) *
      (∑ p : Fin 6 × Fin 6 with p.1 < p.2,
        pairEMD (ericksonExampleTuple p.1) (ericksonExampleTuple p.2)) <
      genEMD ericksonExampleTuple := by
  rw [sum_pairEMD_ericksonExampleTuple, genEMD_ericksonExampleTuple]
  norm_num

/-- Four pairwise distinct distributions in `probSimplex 2` ($n = 2, d = 4$) whose middle cumulative
order statistics satisfy $X^{(2)}_j = X^{(3)}_j$ for all $j \in \{1, 2\}$, witnessing non-constant
exact edge-sum reconstruction for $d = 4 > 3$. -/
def fourTupleEdgeExact (i : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm <|
    ![![1 / 10, 1 / 2, 2 / 5],
      ![2 / 5, 1 / 5, 2 / 5],
      ![2 / 5, 1 / 2, 1 / 10],
      ![1 / 2, 0, 1 / 2]] i

/-- Definitional expansion of `fourTupleEdgeExact`. -/
theorem fourTupleEdgeExact_def (i : Fin 4) :
    fourTupleEdgeExact i =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (![![1 / 10, 1 / 2, 2 / 5],
          ![2 / 5, 1 / 5, 2 / 5],
          ![2 / 5, 1 / 2, 1 / 10],
          ![1 / 2, 0, 1 / 2]] i) := by rfl

@[simp, grind =]
theorem fourTupleEdgeExact_apply (i : Fin 4) (k : Fin 3) :
    fourTupleEdgeExact i k =
      ![![1 / 10, 1 / 2, 2 / 5],
        ![2 / 5, 1 / 5, 2 / 5],
        ![2 / 5, 1 / 2, 1 / 10],
        ![1 / 2, 0, 1 / 2]] i k := by rfl

/-- Every distribution in `fourTupleEdgeExact` belongs to `probSimplex 2`. -/
theorem fourTupleEdgeExact_mem_probSimplex :
    ∀ i : Fin 4, fourTupleEdgeExact i ∈ probSimplex 2 := by
  intro i
  rw [mem_probSimplex_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases k <;> norm_num [fourTupleEdgeExact_apply]
  · rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [fourTupleEdgeExact_apply]

/-- The four distributions in `fourTupleEdgeExact` are pairwise distinct. -/
theorem injective_fourTupleEdgeExact : Function.Injective fourTupleEdgeExact := by
  intro i₁ i₂ h
  by_cases heq : i₁ = i₂
  · exact heq
  · exfalso
    have hlin :
        fourTupleEdgeExact i₁ 0 + 10 * fourTupleEdgeExact i₁ 1 =
          fourTupleEdgeExact i₂ 0 + 10 * fourTupleEdgeExact i₂ 1 := by rw [h]
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp only at heq hlin <;>
      first | exact heq rfl | norm_num [fourTupleEdgeExact_apply] at hlin

private lemma cumulDist_fourTupleEdgeExact (i : Fin 4) (j : Fin 2) :
    cumulDist (fourTupleEdgeExact i) j =
      ![![1 / 10, 3 / 5],
        ![2 / 5, 3 / 5],
        ![2 / 5, 9 / 10],
        ![1 / 2, 1 / 2]] i j := by
  have hfilter : Finset.Iic j.castSucc = Finset.univ.filter (fun k ↦ k ≤ j.castSucc) := by
    ext k
    simp
  rw [cumulDist_def, hfilter, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def, fourTupleEdgeExact_apply]

private lemma cumulOrderStat_fourTupleEdgeExact (j : Fin 2) (k : Fin 4) :
    cumulOrderStat fourTupleEdgeExact j k =
      ![![1 / 10, 2 / 5, 2 / 5, 1 / 2],
        ![1 / 2, 3 / 5, 3 / 5, 9 / 10]] j k := by
  let σ₁ : Equiv.Perm (Fin 4) :=
    { toFun := ![3, 0, 1, 2]
      invFun := ![1, 2, 3, 0]
      left_inv := by decide
      right_inv := by decide }
  fin_cases j <;> dsimp only
  · refine (cumulOrderStat_eq_of_monotone_perm fourTupleEdgeExact 0 (Equiv.refl (Fin 4)) ?_ k).trans
      ?_
    · rw [Fin.monotone_iff_le_succ]
      intro r
      fin_cases r <;> norm_num [cumulDist_fourTupleEdgeExact]
    · fin_cases k <;> norm_num [cumulDist_fourTupleEdgeExact]
  · refine (cumulOrderStat_eq_of_monotone_perm fourTupleEdgeExact 1 σ₁ ?_ k).trans ?_
    · rw [Fin.monotone_iff_le_succ]
      intro r
      fin_cases r <;> norm_num [cumulDist_fourTupleEdgeExact, σ₁]
    · fin_cases k <;> norm_num [cumulDist_fourTupleEdgeExact, σ₁]

/-- Despite consisting of $4$ pairwise distinct distributions ($d = 4 > 3$), `fourTupleEdgeExact`
attains exact equality between the generalized earth mover's distance and the scaled sum of pairwise
distances:
$\mathrm{EMD}(\mathbf{x}) = \frac{1}{4 - 1} \sum_{1 \le k < \ell \le 4} \mathrm{EMD}(x^k, x^\ell)$.
-/
theorem genEMD_fourTupleEdgeExact_eq_sum_pairEMD_div :
    genEMD fourTupleEdgeExact =
      (1 / (4 - 1 : ℝ)) *
        ∑ p : Fin 4 × Fin 4 with p.1 < p.2,
          pairEMD (fourTupleEdgeExact p.1) (fourTupleEdgeExact p.2) := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    genEMD_eq_sum_pairEMD_div_iff (by decide : 2 ≤ 4) fourTupleEdgeExact_mem_probSimplex]
  intro j r s hr _hrs hs
  have hr' : r = 1 ∨ r = 2 := by
    simp only [Fin.ext_iff, Fin.val_one, Fin.val_two]
    omega
  have hs' : s = 1 ∨ s = 2 := by
    simp only [Fin.ext_iff, Fin.val_one, Fin.val_two]
    omega
  rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    fin_cases j <;> dsimp only <;>
    norm_num [cumulOrderStat_fourTupleEdgeExact]

end ProbabilityTheory

end
