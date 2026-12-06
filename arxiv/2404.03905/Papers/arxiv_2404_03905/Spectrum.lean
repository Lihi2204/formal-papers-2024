module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A V, "$A_\alpha$-energy
   of graphs formed by some unary operations", arXiv:2404.03905,
   https://arxiv.org/abs/2404.03905. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03905.BlockSpectralTools
public import Papers.arxiv_2404_03905.UnaryOps

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $A_\alpha$-Spectra and $A_\alpha$-Energies of Middle, Central, and $m$-Splitting Graphs

This module defines the $A_\alpha$-equienergetic, $A_\alpha$-borderenergetic, and
$A_\alpha$-hyperenergetic comparison predicates (Section 1) and proves the
$A_\alpha$-characteristic polynomials, $A_\alpha$-spectra, adjacency spectra, $A_\alpha$-energies,
and adjacency energies for the first three unary graph operations in Najiya V K and Chithra A V
(`arXiv:2404.03905v1`):

- **Section 1 (Comparison predicates)**: `AreConvexAdjEquienergeticAt`,
  `AreConvexAdjEquienergetic`, `IsConvexAdjBorderenergeticAt`, `IsConvexAdjBorderenergetic`,
  `IsConvexAdjBorderenergeticForAll`, `IsConvexAdjHyperenergeticAt`, `IsConvexAdjHyperenergetic`.
- **Section 3.1 (Middle graph $M(G)$)**: `convexAdjCharpoly_middleGraph_mul`,
  `convexAdjCharpoly_middleGraph`, `convexAdjSpectrum_middleGraph`, `adjSpectrum_middleGraph`,
  `convexAdjEnergy_middleGraph`, `energy_middleGraph`.
- **Section 3.2 (Central graph $C(G)$ & Example 3.10)**: `convexAdjCharpoly_centralGraph`,
  `convexAdjSpectrum_centralGraph`, `convexAdjEnergy_centralGraph`, `energy_centralGraph`,
  `convexAdjSpectrum_centralGraph_top`.
- **Section 3.3 ($m$-Splitting graph)**: `convexAdjCharpoly_multiSplittingGraph_mul`,
  `convexAdjCharpoly_multiSplittingGraph`, `convexAdjSpectrum_multiSplittingGraph`,
  `convexAdjEnergy_multiSplittingGraph`, `convexAdjEnergy_multiSplittingGraph_one`,
  `convexAdjEnergy_splittingGraph`, `energy_multiSplittingGraph`.

Several formulas in `arXiv:2404.03905v1` contain algebraic or mean-degree errors in the compiled
source (omitting the mean-degree shift in `convexAdjEnergy_middleGraph`; misstating discriminant
terms, mean degree, and the constant shift for $C(K_p)$ in Section 3.2; and writing
$(\alpha r(m + 2))^2$ and an incorrect mean degree in Section 3.3). The theorems in this module
prove the exact mathematical formulas under standard Lean axioms.
-/

public section

open Matrix Polynomial SimpleGraph

namespace Papers.arxiv_2404_03905

/-! ### 1. $A_\alpha$-Equienergetic, Borderenergetic, and Hyperenergetic Predicates -/

section ComparisonPredicates

section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Two finite simple graphs `G` and `H` are **$A_\alpha$-equienergetic at `α`** if
$\varepsilon_\alpha(G) = \varepsilon_\alpha(H)$. -/
def AreConvexAdjEquienergeticAt (α : ℝ) : Prop :=
  convexAdjEnergy G α = convexAdjEnergy H α

@[simp, grind =] theorem areConvexAdjEquienergeticAt_iff (α : ℝ) :
    AreConvexAdjEquienergeticAt G H α ↔ convexAdjEnergy G α = convexAdjEnergy H α := Iff.rfl

/-- Two finite simple graphs `G` and `H` are **$A_\alpha$-equienergetic** if there exists
`α ∈ [0, 1)` such that $\varepsilon_\alpha(G) = \varepsilon_\alpha(H)$. -/
def AreConvexAdjEquienergetic : Prop :=
  ∃ α ∈ Set.Ico (0 : ℝ) 1, AreConvexAdjEquienergeticAt G H α

@[simp, grind =] theorem areConvexAdjEquienergetic_iff :
    AreConvexAdjEquienergetic G H ↔
      ∃ α ∈ Set.Ico (0 : ℝ) 1, convexAdjEnergy G α = convexAdjEnergy H α := Iff.rfl

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite simple graph `G` on `V` is **$A_\alpha$-borderenergetic at `α`** if
$\varepsilon_\alpha(G) = \varepsilon_\alpha(K_{|V|})$. -/
def IsConvexAdjBorderenergeticAt (α : ℝ) : Prop :=
  convexAdjEnergy G α = convexAdjEnergy (⊤ : SimpleGraph V) α

@[simp, grind =] theorem isConvexAdjBorderenergeticAt_iff (α : ℝ) :
    IsConvexAdjBorderenergeticAt G α ↔
      convexAdjEnergy G α = convexAdjEnergy (⊤ : SimpleGraph V) α := Iff.rfl

/-- A finite simple graph `G` on `V` is **$A_\alpha$-borderenergetic** if there exists
`α ∈ [0, 1)` such that $\varepsilon_\alpha(G) = \varepsilon_\alpha(K_{|V|})$. -/
def IsConvexAdjBorderenergetic : Prop :=
  ∃ α ∈ Set.Ico (0 : ℝ) 1, IsConvexAdjBorderenergeticAt G α

@[simp, grind =] theorem isConvexAdjBorderenergetic_iff :
    IsConvexAdjBorderenergetic G ↔
      ∃ α ∈ Set.Ico (0 : ℝ) 1, convexAdjEnergy G α = convexAdjEnergy (⊤ : SimpleGraph V) α :=
  Iff.rfl

/-- A finite simple graph `G` on `V` is **$A_\alpha$-borderenergetic for all `α ∈ [0, 1)`** if
$\varepsilon_\alpha(G) = \varepsilon_\alpha(K_{|V|})$ for every `α ∈ [0, 1)`. -/
def IsConvexAdjBorderenergeticForAll : Prop :=
  ∀ α ∈ Set.Ico (0 : ℝ) 1, IsConvexAdjBorderenergeticAt G α

@[simp, grind =] theorem isConvexAdjBorderenergeticForAll_iff :
    IsConvexAdjBorderenergeticForAll G ↔
      ∀ α ∈ Set.Ico (0 : ℝ) 1, convexAdjEnergy G α = convexAdjEnergy (⊤ : SimpleGraph V) α :=
  Iff.rfl

/-- A finite simple graph `G` on `V` is **$A_\alpha$-hyperenergetic at `α`** if
$\varepsilon_\alpha(G) \ge \varepsilon_\alpha(K_{|V|})$. -/
def IsConvexAdjHyperenergeticAt (α : ℝ) : Prop :=
  convexAdjEnergy (⊤ : SimpleGraph V) α ≤ convexAdjEnergy G α

@[simp, grind =] theorem isConvexAdjHyperenergeticAt_iff (α : ℝ) :
    IsConvexAdjHyperenergeticAt G α ↔
      convexAdjEnergy (⊤ : SimpleGraph V) α ≤ convexAdjEnergy G α := Iff.rfl

/-- A finite simple graph `G` on `V` is **$A_\alpha$-hyperenergetic** if there exists `α ∈ [0, 1)`
such that $\varepsilon_\alpha(G) \ge \varepsilon_\alpha(K_{|V|})$. -/
def IsConvexAdjHyperenergetic : Prop :=
  ∃ α ∈ Set.Ico (0 : ℝ) 1, IsConvexAdjHyperenergeticAt G α

@[simp, grind =] theorem isConvexAdjHyperenergetic_iff :
    IsConvexAdjHyperenergetic G ↔
      ∃ α ∈ Set.Ico (0 : ℝ) 1, convexAdjEnergy (⊤ : SimpleGraph V) α ≤ convexAdjEnergy G α :=
  Iff.rfl

end

end ComparisonPredicates

/-! ### 2. Shared Local Helpers -/

section LocalHelpers

private lemma two_mul_card_edgeFinset_of_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    2 * G.edgeFinset.card = Fintype.card V * r := by
  rw [← G.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq]

private lemma card_edgeFinset_real_of_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) / 2 := by
  have h : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
    exact_mod_cast two_mul_card_edgeFinset_of_regular G hreg
  linarith

private lemma card_edgeFinset_sub_eq_of_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) :
    Fintype.card V ≤ G.edgeFinset.card ∧
      G.edgeFinset.card - Fintype.card V = Fintype.card V * (r - 2) / 2 := by
  have h2 := two_mul_card_edgeFinset_of_regular G hreg
  have hmul : 2 * (G.edgeFinset.card - Fintype.card V) = Fintype.card V * (r - 2) := by
    rw [Nat.mul_sub_left_distrib, h2, mul_comm 2 (Fintype.card V), ← Nat.mul_sub_left_distrib]
  exact ⟨by nlinarith, by rw [← hmul, Nat.mul_div_right _ zero_lt_two]⟩

private lemma convexAdjEnergy_eq_zero_of_isEmpty {W : Type*} [Fintype W] [DecidableEq W]
    [IsEmpty W] (H : SimpleGraph W) [DecidableRel H.Adj] (α : ℝ) :
    convexAdjEnergy H α = 0 := by
  simp [convexAdjEnergy_eq_sum_eigenvalues₀]

private lemma mapC_mul {l m n : Type*} [Fintype m] (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    (M * N).map Polynomial.C = M.map Polynomial.C * N.map Polynomial.C := by
  refine Matrix.ext fun i j ↦ ?_; simp [Matrix.mul_apply, map_sum]

private lemma abs_half_add_sqrt_add_abs_half_sub_sqrt {a t : ℝ} (ht : 0 ≤ t) :
    |(a + Real.sqrt (a ^ 2 + 4 * t)) / 2| + |(a - Real.sqrt (a ^ 2 + 4 * t)) / 2| =
      Real.sqrt (a ^ 2 + 4 * t) := by
  let Δ := a ^ 2 + 4 * t
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hle : (a - Real.sqrt Δ) / 2 ≤ (a + Real.sqrt Δ) / 2 := by linarith [Real.sqrt_nonneg Δ]
  have hmul : (0 - (a + Real.sqrt Δ) / 2) * (0 - (a - Real.sqrt Δ) / 2) ≤ 0 := by
    nlinarith [Real.sq_sqrt hΔ]
  have hsub := abs_sub_add_abs_sub_eq_of_mul_nonpos hle hmul
  simpa only [sub_zero,
    show (a + Real.sqrt Δ) / 2 - (a - Real.sqrt Δ) / 2 = Real.sqrt Δ by ring] using hsub

end LocalHelpers

/-! ### 3. Section 3.1: Middle Graph $M(G)$ -/

section MiddleGraphSpectrum

/-- Polynomial identity for the $A_\alpha$-characteristic polynomial of `middleGraph G` of an
`r`-regular graph `G`:
$$(\lambda - 2\alpha r + 2(1 - \alpha))^p \, \phi(A_\alpha(M(G)), \lambda) =
  (\lambda - 2\alpha r + 2(1 - \alpha))^q \prod_{i=1}^p \bigl(\lambda^2 - b_i(\alpha)\lambda +
    c_i(\alpha)\bigr),$$
valid for all `r : ℕ`. -/
theorem convexAdjCharpoly_middleGraph_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    (Polynomial.X - Polynomial.C (2 * α * r - 2 * (1 - α))) ^ Fintype.card V *
        (middleGraph G).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C (2 * α * r - 2 * (1 - α))) ^ G.edgeFinset.card *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X ^ 2 -
            Polynomial.C ((1 - α) * (G.adjEigenvalues i - 2) + r * (1 + 2 * α)) * Polynomial.X +
            Polynomial.C (r * (α ^ 2 * (r - G.adjEigenvalues i + 1) +
              α * (r + G.adjEigenvalues i) - 1) - (1 - α) ^ 2 * G.adjEigenvalues i)) := by
  let R : Matrix V G.edgeSet ℝ := (G.incMatrix ℝ).submatrix id Subtype.val
  let R_X : Matrix V G.edgeSet ℝ[X] := R.map Polynomial.C
  let L_X : Matrix G.edgeSet G.edgeSet ℝ[X] := (G.lineGraph.adjMatrix ℝ).map Polynomial.C
  let d₁ : ℝ[X] := Polynomial.X - Polynomial.C (α * r)
  let d₂ : ℝ[X] := Polynomial.X - Polynomial.C (2 * α * r - 2 * (1 - α))
  let t : ℝ[X] := d₁ * d₂
  let b : ℝ[X] := Polynomial.C (1 - α) * d₁ + Polynomial.C ((1 - α) ^ 2)
  let M₁ : Matrix G.edgeSet G.edgeSet ℝ[X] :=
    (Polynomial.X - Polynomial.C (2 * α * r)) • 1 - Polynomial.C (1 - α) • L_X
  let P : ℝ[X] := ∏ i : Fin (Fintype.card V), (Polynomial.X ^ 2 -
    Polynomial.C ((1 - α) * (G.adjEigenvalues i - 2) + r * (1 + 2 * α)) * Polynomial.X +
    Polynomial.C (r * (α ^ 2 * (r - G.adjEigenvalues i + 1) +
      α * (r + G.adjEigenvalues i) - 1) - (1 - α) ^ 2 * G.adjEigenvalues i))
  have hcp0 : (middleGraph G).convexAdjCharpoly α = Matrix.det (Matrix.fromBlocks
      (d₁ • 1) (-(Polynomial.C (1 - α) • R_X)) (-(Polynomial.C (1 - α) • R_Xᵀ)) M₁) := by
    rw [convexAdjCharpoly_def, IsRegularOfDegree.convexAdjMatrix_middleGraph hreg α,
      charpoly_fromBlocks_eq]
    congr 1; refine Matrix.ext fun x y ↦ ?_
    rcases x with u | e <;> rcases y with v | f
    · by_cases huv : u = v <;> simp [huv, d₁, sub_eq_add_neg]
    · simp [R_X, R]
    · simp [R_X, R]
    · by_cases hef : e = f <;> by_cases hadj : G.lineGraph.Adj e f <;>
        simp [hef, hadj, M₁, L_X, adjMatrix_apply, sub_eq_add_neg]
  have hRTR : R_Xᵀ * R_X = L_X + (2 : ℝ[X]) • 1 := by
    rw [show R_Xᵀ = Rᵀ.map Polynomial.C from rfl, ← mapC_mul, transpose_mul_incMatrix G]
    refine Matrix.ext fun e₁ e₂ ↦ ?_; by_cases he : e₁ = e₂ <;> simp [he, L_X, map_ofNat]
  have hRRT : R_X * R_Xᵀ = (G.adjMatrix ℝ).map Polynomial.C + Polynomial.C (r : ℝ) • 1 := by
    rw [show R_Xᵀ = Rᵀ.map Polynomial.C from rfl, ← mapC_mul,
      incMatrix_mul_transpose_of_regular G hreg]
    refine Matrix.ext fun u v ↦ ?_; by_cases hu : u = v <;> simp [hu]
  have hschur := det_fromBlocks_smul_one_topLeft d₁ (-(Polynomial.C (1 - α) • R_X))
    (-(Polynomial.C (1 - α) • R_Xᵀ)) M₁
  rw [← hcp0, G.card_edgeSet] at hschur
  have hbot : d₁ • M₁ - (-(Polynomial.C (1 - α) • R_Xᵀ)) * (-(Polynomial.C (1 - α) • R_X)) =
      t • 1 - b • (R_Xᵀ * R_X) := by
    dsimp only [M₁]
    rw [show L_X = R_Xᵀ * R_X - (2 : ℝ[X]) • 1 from eq_sub_of_add_eq hRTR.symm]
    refine Matrix.ext fun e₁ e₂ ↦ ?_; by_cases he : e₁ = e₂ <;>
      simp [he, d₁, d₂, t, b, Matrix.mul_smul, Matrix.smul_mul, map_ofNat] <;> ring
  have hsylv := det_sub_smul_one_mul_comm t (b • R_Xᵀ) R_X
  rw [Matrix.smul_mul, Matrix.mul_smul, G.card_edgeSet] at hsylv
  have htop : t • 1 - b • (R_X * R_Xᵀ) =
      (t - Polynomial.C (r : ℝ) * b) • 1 + (-b) • (G.adjMatrix ℝ).map Polynomial.C +
        (0 : ℝ[X]) • (G.adjMatrix ℝ * G.adjMatrix ℝ).map Polynomial.C := by
    rw [hRRT, zero_smul, add_zero]
    refine Matrix.ext fun u v ↦ ?_; by_cases hu : u = v <;> simp [hu]; ring
  have hdetV : Matrix.det (t • 1 - b • (R_X * R_Xᵀ)) = P := by
    rw [htop, det_poly₂_of_isHermitian G.isHermitian_adjMatrix_real
      (t - Polynomial.C (r : ℝ) * b) (-b) 0]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← G.adjEigenvalues_def]
    simp only [t, b, d₁, d₂, zero_mul, add_zero, map_add, map_sub, map_mul, map_pow, map_one,
      map_ofNat]; ring
  rw [hbot] at hschur
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card V + G.edgeFinset.card)
    (Polynomial.monic_X_sub_C (α * r)).ne_zero) ?_
  calc d₁ ^ (Fintype.card V + G.edgeFinset.card) *
        (d₂ ^ Fintype.card V * (middleGraph G).convexAdjCharpoly α)
      = t ^ Fintype.card V *
          (d₁ ^ G.edgeFinset.card * (middleGraph G).convexAdjCharpoly α) := by
          simp only [t, mul_pow, pow_add]; ring
    _ = d₁ ^ Fintype.card V * (t ^ Fintype.card V *
          Matrix.det (t • (1 : Matrix G.edgeSet G.edgeSet ℝ[X]) - b • (R_Xᵀ * R_X))) := by
          rw [hschur]; ring
    _ = d₁ ^ Fintype.card V * (t ^ G.edgeFinset.card *
          Matrix.det (t • (1 : Matrix V V ℝ[X]) - b • (R_X * R_Xᵀ))) := by rw [hsylv]
    _ = d₁ ^ (Fintype.card V + G.edgeFinset.card) * (d₂ ^ G.edgeFinset.card * P) := by
          rw [hdetV]; simp only [t, mul_pow, pow_add]; ring

/-- $A_\alpha$-characteristic polynomial of `middleGraph G` when `G` is `r`-regular with `2 ≤ r`:
$$\phi(A_\alpha(M(G)), \lambda) = (\lambda - 2\alpha r + 2(1 - \alpha))^{q - p}
  \prod_{i=1}^p \bigl(\lambda^2 - b_i(\alpha)\lambda + c_i(\alpha)\bigr).$$ -/
theorem convexAdjCharpoly_middleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) (α : ℝ) :
    (middleGraph G).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C (2 * α * r - 2 * (1 - α))) ^
          (G.edgeFinset.card - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X ^ 2 -
            Polynomial.C ((1 - α) * (G.adjEigenvalues i - 2) + r * (1 + 2 * α)) * Polynomial.X +
            Polynomial.C (r * (α ^ 2 * (r - G.adjEigenvalues i + 1) +
              α * (r + G.adjEigenvalues i) - 1) - (1 - α) ^ 2 * G.adjEigenvalues i)) := by
  have hpq := (card_edgeFinset_sub_eq_of_regular G hreg hr).1
  have hmul := convexAdjCharpoly_middleGraph_mul G hreg α
  rw [show G.edgeFinset.card = Fintype.card V + (G.edgeFinset.card - Fintype.card V) by omega,
    pow_add] at hmul
  conv_rhs at hmul => rw [mul_assoc]
  exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.monic_X_sub_C _).ne_zero) hmul

/-- Linear factorization of `convexAdjCharpoly (middleGraph G) α` for an `r`-regular graph `G`
(`2 ≤ r`, `α : ℝ`), giving the complete $A_\alpha$-spectrum multiset of `M(G)`. -/
theorem convexAdjSpectrum_middleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) (α : ℝ) :
    (middleGraph G).convexAdjSpectrum α =
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (2 * α * r - 2 * (1 - α)) +
        (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
          ((1 - α) * (G.adjEigenvalues i - 2) + r * (1 + 2 * α) +
            Real.sqrt (((1 - α) * G.adjEigenvalues i + r) ^ 2 +
              4 * (1 - α) * (1 - α - α * r))) / 2) +
        (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
          ((1 - α) * (G.adjEigenvalues i - 2) + r * (1 + 2 * α) -
            Real.sqrt (((1 - α) * G.adjEigenvalues i + r) ^ 2 +
              4 * (1 - α) * (1 - α - α * r))) / 2) := by
  let b : Fin (Fintype.card V) → ℝ :=
    fun i ↦ -((1 - α) * (G.adjEigenvalues i - 2) + r * (1 + 2 * α))
  let c : Fin (Fintype.card V) → ℝ := fun i ↦
    r * (α ^ 2 * (r - G.adjEigenvalues i + 1) + α * (r + G.adjEigenvalues i) - 1) -
      (1 - α) ^ 2 * G.adjEigenvalues i
  have hfac : (middleGraph G).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C (2 * α * r - 2 * (1 - α))) ^
          (G.edgeFinset.card - Fintype.card V) *
        ∏ i ∈ Finset.univ,
          (Polynomial.X ^ 2 + Polynomial.C (b i) * Polynomial.X + Polynomial.C (c i)) := by
    rw [convexAdjCharpoly_middleGraph G hreg hr α]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [b, c, map_neg]; ring
  rw [convexAdjSpectrum_def, roots_X_sub_C_pow_mul_prod_quadratic_of_splits
    ((middleGraph G).splits_convexAdjCharpoly α)
    ((middleGraph G).monic_convexAdjCharpoly α).ne_zero
    (2 * α * r - 2 * (1 - α)) (G.edgeFinset.card - Fintype.card V) Finset.univ b c hfac]
  simp only [show ∀ i : Fin (Fintype.card V), b i ^ 2 - 4 * c i =
      ((1 - α) * G.adjEigenvalues i + r) ^ 2 + 4 * (1 - α) * (1 - α - α * r) by
      intro i; simp only [b, c]; ring,
    show ∀ i, -b i = (1 - α) * (G.adjEigenvalues i - 2) + r * (1 + 2 * α) by intro i; simp [b]]

/-- Adjacency spectrum of `middleGraph G` for an `r`-regular graph `G` (`2 ≤ r`):
`-2` with multiplicity `q - p`, together with `(r - 2 + λ_i ± √((r + λ_i)^2 + 4)) / 2`. -/
theorem adjSpectrum_middleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) :
    ((middleGraph G).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (-2) +
        (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
          (r - 2 + G.adjEigenvalues i +
            Real.sqrt ((r + G.adjEigenvalues i) ^ 2 + 4)) / 2) +
        (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
          (r - 2 + G.adjEigenvalues i -
            Real.sqrt ((r + G.adjEigenvalues i) ^ 2 + 4)) / 2) := by
  have h := convexAdjSpectrum_middleGraph G hreg hr 0
  rw [convexAdjSpectrum_def, convexAdjCharpoly_def, convexAdjMatrix_zero] at h
  rw [h]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by congr 1; ring) ?_) ?_ <;>
  · refine Multiset.map_congr rfl fun i _ ↦ ?_
    have hs : ((1 - (0 : ℝ)) * G.adjEigenvalues i + (r : ℝ)) ^ 2 +
        4 * (1 - (0 : ℝ)) * (1 - (0 : ℝ) - (0 : ℝ) * (r : ℝ)) =
        ((r : ℝ) + G.adjEigenvalues i) ^ 2 + 4 := by ring
    rw [hs]; ring

/-- $A_\alpha$-energy of `middleGraph G` for an `r`-regular graph `G` (`2 ≤ r`, `α : ℝ`),
using the true mean degree $\frac{2 \alpha r (r + 1)}{r + 2}$ of $M(G)$. -/
theorem convexAdjEnergy_middleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) (α : ℝ) :
    convexAdjEnergy (middleGraph G) α =
      ((G.edgeFinset.card - Fintype.card V : ℕ) : ℝ) *
          |2 * α * r - 2 * (1 - α) - 2 * α * r * (r + 1) / (r + 2)| +
        ∑ i : Fin (Fintype.card V),
          |((1 - α) * (G.adjEigenvalues i - 2) + r * (1 + 2 * α) +
            Real.sqrt (((1 - α) * G.adjEigenvalues i + r) ^ 2 +
              4 * (1 - α) * (1 - α - α * r))) / 2 -
            2 * α * r * (r + 1) / (r + 2)| +
        ∑ i : Fin (Fintype.card V),
          |((1 - α) * (G.adjEigenvalues i - 2) + r * (1 + 2 * α) -
            Real.sqrt (((1 - α) * G.adjEigenvalues i + r) ^ 2 +
              4 * (1 - α) * (1 - α - α * r))) / 2 -
            2 * α * r * (r + 1) / (r + 2)| := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have : IsEmpty G.edgeSet := ⟨fun ⟨e, _⟩ ↦ e.ind (fun u _ ↦ isEmptyElim u)⟩
    rw [convexAdjEnergy_eq_zero_of_isEmpty,
      show G.edgeFinset.card = 0 by rw [← G.card_edgeSet, Fintype.card_eq_zero]]
    simp
  · have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hrpos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    have h2G := card_edgeFinset_real_of_regular G hreg
    have h2 : (2 * (middleGraph G).edgeFinset.card : ℝ) =
        ∑ x : V ⊕ G.edgeSet, ((middleGraph G).degree x : ℝ) := by
      exact_mod_cast (middleGraph G).sum_degrees_eq_twice_card_edges.symm
    rw [Fintype.sum_sum_type] at h2
    simp_rw [degree_middleGraph_inl, hreg _, IsRegularOfDegree.degree_middleGraph_inr hreg] at h2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      G.card_edgeSet, h2G] at h2
    have hmean : 2 * α * ((middleGraph G).edgeFinset.card : ℝ) /
        (Fintype.card (V ⊕ G.edgeSet) : ℝ) = 2 * α * r * (r + 1) / (r + 2) := by
      rw [show ((middleGraph G).edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * r * (r + 1) / 2
          by linarith,
        Fintype.card_sum, Nat.cast_add, G.card_edgeSet, h2G]
      field_simp; ring
    rw [convexAdjEnergy_def, convexAdjSpectrum_middleGraph G hreg hr α]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_map, Multiset.sum_add,
      Multiset.sum_replicate, nsmul_eq_mul, hmean]
    rfl

/-- Adjacency energy of `middleGraph G` for an `r`-regular graph `G`:
$$\varepsilon(M(G)) = p(r - 2) + \sum_{i=1}^p \sqrt{(r + \lambda_i)^2 + 4}.$$ -/
theorem energy_middleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    (middleGraph G).energy =
      (Fintype.card V : ℝ) * ((r : ℝ) - 2) +
        ∑ i : Fin (Fintype.card V), Real.sqrt ((r + G.adjEigenvalues i) ^ 2 + 4) := by
  have hmul := convexAdjCharpoly_middleGraph_mul G hreg 0
  rw [convexAdjCharpoly_def, convexAdjMatrix_zero] at hmul
  let b : Fin (Fintype.card V) → ℝ := fun i ↦ -(r - 2 + G.adjEigenvalues i)
  let c : Fin (Fintype.card V) → ℝ := fun i ↦ -(r + G.adjEigenvalues i)
  have hprod : (∏ i : Fin (Fintype.card V),
      (Polynomial.X ^ 2 -
        Polynomial.C ((1 - (0 : ℝ)) * (G.adjEigenvalues i - 2) + r * (1 + 2 * 0)) *
          Polynomial.X +
        Polynomial.C (r * (0 ^ 2 * (r - G.adjEigenvalues i + 1) +
          0 * (r + G.adjEigenvalues i) - 1) - (1 - 0) ^ 2 * G.adjEigenvalues i))) =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X ^ 2 + Polynomial.C (b i) * Polynomial.X + Polynomial.C (c i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hb : -((1 - (0 : ℝ)) * (G.adjEigenvalues i - 2) + r * (1 + 2 * 0)) = b i := by
      simp only [b]; ring
    have hc : (r : ℝ) * ((0 : ℝ) ^ 2 * (r - G.adjEigenvalues i + 1) +
        0 * (r + G.adjEigenvalues i) - 1) - (1 - 0) ^ 2 * G.adjEigenvalues i = c i := by
      simp only [c]; ring
    rw [← hb, ← hc, map_neg]; ring
  rw [hprod, show 2 * (0 : ℝ) * r - 2 * (1 - 0) = -2 by ring] at hmul
  have hcp0 : ((middleGraph G).adjMatrix ℝ).charpoly ≠ 0 :=
    ((middleGraph G).adjMatrix ℝ).charpoly_monic.ne_zero
  have hX0 : Polynomial.X - Polynomial.C (-2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hlhs0 : (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ Fintype.card V *
      ((middleGraph G).adjMatrix ℝ).charpoly ≠ 0 := mul_ne_zero (pow_ne_zero _ hX0) hcp0
  have hdisc : ∀ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))),
      0 ≤ b i ^ 2 - 4 * c i := fun i _ ↦ by
    rw [show b i ^ 2 - 4 * c i = (r + G.adjEigenvalues i) ^ 2 + 4 by simp only [b, c]; ring]
    positivity
  have hroots := congrArg Polynomial.roots hmul
  rw [Polynomial.roots_mul hlhs0, Polynomial.roots_mul (hmul ▸ hlhs0),
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    roots_prod_quadratic Finset.univ b c hdisc] at hroots
  have hsum := congrArg (fun m : Multiset ℝ ↦ (m.map abs).sum) hroots
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.sum_add, Multiset.sum_nsmul,
    nsmul_eq_mul, Multiset.map_bind, Multiset.sum_bind, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton,
    abs_neg, abs_two] at hsum
  have henergy : (((middleGraph G).adjMatrix ℝ).charpoly.roots.map abs).sum =
      (middleGraph G).energy := by
    rw [energy_def, (middleGraph G).roots_charpoly_adjMatrix_real, Multiset.map_map]; rfl
  have hrhs : (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
      |(-b i + Real.sqrt (b i ^ 2 - 4 * c i)) / 2| +
        |(-b i - Real.sqrt (b i ^ 2 - 4 * c i)) / 2|).sum =
      ∑ i : Fin (Fintype.card V), Real.sqrt ((r + G.adjEigenvalues i) ^ 2 + 4) := by
    rw [Finset.sum_eq_multiset_sum]; congr 1
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    have hb2 : b i ^ 2 - 4 * c i = (r + G.adjEigenvalues i) ^ 2 + 4 := by
      simp only [b, c]; ring
    have hnb : -b i = r - 2 + G.adjEigenvalues i := by simp only [b]; ring
    have habs : |(r - 2 + G.adjEigenvalues i) / 2| ≤
        Real.sqrt ((r + G.adjEigenvalues i) ^ 2 + 4) / 2 := by
      rw [abs_div, abs_two]; refine div_le_div_of_nonneg_right ?_ zero_le_two
      rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
      have hge := neg_le_adjEigenvalues_of_isRegularOfDegree hreg i
      nlinarith
    rw [hb2, hnb]
    convert abs_add_abs_of_le habs using 2 <;> ring_nf
  rw [henergy, hrhs] at hsum
  have h2q : (G.edgeFinset.card : ℝ) * 2 = (Fintype.card V : ℝ) * (r : ℝ) := by
    rw [card_edgeFinset_real_of_regular G hreg]; ring
  linarith

end MiddleGraphSpectrum

/-! ### 4. Section 3.2: Central Graph $C(G)$ -/

section CentralGraphSpectrum

private lemma convexAdjCharpoly_centralGraph_mul {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    (Polynomial.X - Polynomial.C (2 * α)) ^ Fintype.card V *
        (centralGraph G).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C (2 * α)) ^ G.edgeFinset.card *
        (Polynomial.X ^ 2 +
          Polynomial.C ((1 - α) * ((r : ℝ) - Fintype.card V) -
            (2 + Fintype.card V) * α + 1) * Polynomial.X -
          Polynomial.C (2 * (r * (1 - α) - α * ((Fintype.card V : ℝ) - 1)))) *
        ∏ i ∈ Finset.univ.erase i₀,
          (Polynomial.X ^ 2 +
            Polynomial.C ((1 - α) * G.adjEigenvalues i -
              α * (2 + Fintype.card V) + 1) * Polynomial.X -
            Polynomial.C ((1 - α ^ 2) * G.adjEigenvalues i -
              (2 * (Fintype.card V : ℝ) - r) * α ^ 2 + 2 * α * (1 - r) + r)) := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hi₀ : G.adjEigenvalues i₀ = (r : ℝ) := adjEigenvalues_zero_of_isRegularOfDegree hreg
  let R : Matrix V G.edgeSet ℝ := (G.incMatrix ℝ).submatrix id Subtype.val
  let R_X : Matrix V G.edgeSet ℝ[X] := R.map Polynomial.C
  let J_X : Matrix V V ℝ[X] := (Matrix.of fun _ _ : V ↦ (1 : ℝ)).map Polynomial.C
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let d : ℝ[X] := Polynomial.X - Polynomial.C (2 * α)
  let p : ℝ := Fintype.card V
  let p₀ : ℝ[X] := d * (Polynomial.X - Polynomial.C (p * α - 1)) -
    Polynomial.C ((1 - α) ^ 2 * r)
  let p₁ : ℝ[X] := d * Polynomial.C (1 - α) - Polynomial.C ((1 - α) ^ 2)
  let q₀ : ℝ[X] := -(d * Polynomial.C (1 - α))
  have hcp0 : (centralGraph G).convexAdjCharpoly α = Matrix.det (Matrix.fromBlocks
      ((Polynomial.X - Polynomial.C (p * α - 1)) • 1 - Polynomial.C (1 - α) • (J_X - A_X))
      (-(Polynomial.C (1 - α) • R_X)) (-(Polynomial.C (1 - α) • R_Xᵀ)) (d • 1)) := by
    rw [convexAdjCharpoly_def, convexAdjMatrix_centralGraph G α, charpoly_fromBlocks_eq]
    congr 1; refine Matrix.ext fun x y ↦ ?_
    rcases x with u | e <;> rcases y with v | f
    · by_cases huv : u = v
      · simp [huv, p, J_X, A_X, sub_eq_add_neg]; ring
      · by_cases hadj : G.Adj u v <;> simp [huv, hadj, p, J_X, A_X, adjMatrix_apply, sub_eq_add_neg]
    · simp [R_X, R]
    · simp [R_X, R]
    · by_cases hef : e = f <;> simp [hef, d, sub_eq_add_neg]
  have hschur := det_fromBlocks_smul_one_bottomRight d
    ((Polynomial.X - Polynomial.C (p * α - 1)) • 1 - Polynomial.C (1 - α) • (J_X - A_X))
    (-(Polynomial.C (1 - α) • R_X)) (-(Polynomial.C (1 - α) • R_Xᵀ))
  rw [← hcp0, G.card_edgeSet] at hschur
  have hRRT : R_X * R_Xᵀ = A_X + Polynomial.C (r : ℝ) • 1 := by
    rw [show R_Xᵀ = Rᵀ.map Polynomial.C from rfl, ← mapC_mul,
      incMatrix_mul_transpose_of_regular G hreg]
    refine Matrix.ext fun u v ↦ ?_; by_cases hu : u = v <;> simp [hu, A_X]
  have htop : d • ((Polynomial.X - Polynomial.C (p * α - 1)) • 1 -
        Polynomial.C (1 - α) • (J_X - A_X)) -
      (-(Polynomial.C (1 - α) • R_X)) * (-(Polynomial.C (1 - α) • R_Xᵀ)) =
      p₀ • (1 : Matrix V V ℝ[X]) + p₁ • (G.adjMatrix ℝ).map Polynomial.C +
        q₀ • (Matrix.of fun _ _ : V ↦ (1 : ℝ)).map Polynomial.C := by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, hRRT]
    refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;>
      simp [huv, hadj, A_X, J_X, adjMatrix_apply, p₀, p₁, q₀] <;> ring
  have hs_full : p₀ + p₁ * Polynomial.C (r : ℝ) + q₀ * Polynomial.C p = Polynomial.X ^ 2 +
      Polynomial.C ((1 - α) * (r - p) - (2 + p) * α + 1) * Polynomial.X -
      Polynomial.C (2 * (r * (1 - α) - α * (p - 1))) := by
    simp only [p₀, p₁, q₀, d, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
  have hs_ne : p₀ + p₁ * Polynomial.C (r : ℝ) ≠ 0 := by
    rw [show p₀ + p₁ * Polynomial.C (r : ℝ) = Polynomial.X ^ 2 +
        (Polynomial.C (1 - (2 + p) * α + (1 - α) * r) * Polynomial.X +
          Polynomial.C (2 * α * (p * α - 1) - 2 * (1 - α) ^ 2 * r - 2 * α * (1 - α) * r)) by
      simp only [p₀, p₁, d, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring]
    exact (Polynomial.monic_X_pow_add (by compute_degree!)).ne_zero
  have hprod_split : (∏ i : Fin (Fintype.card V), (p₀ + p₁ * Polynomial.C (G.adjEigenvalues i))) /
      (p₀ + p₁ * Polynomial.C (r : ℝ)) =
      ∏ i ∈ Finset.univ.erase i₀, (p₀ + p₁ * Polynomial.C (G.adjEigenvalues i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
    exact mul_div_cancel_left₀ _ hs_ne
  rw [htop, det_poly_J_of_regular G hreg p₀ p₁ q₀ hs_ne, hs_full, hprod_split] at hschur
  have hterm : ∀ i : Fin (Fintype.card V), p₀ + p₁ * Polynomial.C (G.adjEigenvalues i) =
      Polynomial.X ^ 2 + Polynomial.C ((1 - α) * G.adjEigenvalues i - α * (2 + p) + 1) *
        Polynomial.X - Polynomial.C ((1 - α ^ 2) * G.adjEigenvalues i -
          (2 * p - r) * α ^ 2 + 2 * α * (1 - r) + r) := fun i ↦ by
    simp only [p₀, p₁, d, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i] at hschur
  exact hschur.trans (by ring)

/-- $A_\alpha$-characteristic polynomial of `centralGraph G` for a nonempty `r`-regular graph `G`
(`2 ≤ r`), where `i₀` is an eigenvalue index with `G.adjEigenvalues i₀ = r`. -/
theorem convexAdjCharpoly_centralGraph {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) (α : ℝ) :
    ∃ i₀ : Fin (Fintype.card V), G.adjEigenvalues i₀ = (r : ℝ) ∧
      (centralGraph G).convexAdjCharpoly α =
        (Polynomial.X - Polynomial.C (2 * α)) ^ (Fintype.card V * (r - 2) / 2) *
          (Polynomial.X ^ 2 +
            Polynomial.C ((1 - α) * ((r : ℝ) - Fintype.card V) -
              (2 + Fintype.card V) * α + 1) * Polynomial.X -
            Polynomial.C (2 * (r * (1 - α) - α * ((Fintype.card V : ℝ) - 1)))) *
          ∏ i ∈ Finset.univ.erase i₀,
            (Polynomial.X ^ 2 +
              Polynomial.C ((1 - α) * G.adjEigenvalues i -
                α * (2 + Fintype.card V) + 1) * Polynomial.X -
              Polynomial.C ((1 - α ^ 2) * G.adjEigenvalues i -
                (2 * (Fintype.card V : ℝ) - r) * α ^ 2 + 2 * α * (1 - r) + r)) := by
  refine ⟨⟨0, Fintype.card_pos⟩, adjEigenvalues_zero_of_isRegularOfDegree hreg, ?_⟩
  have hmul := convexAdjCharpoly_centralGraph_mul G hreg α
  dsimp only at hmul
  obtain ⟨_, hsub⟩ := card_edgeFinset_sub_eq_of_regular G hreg hr
  rw [show G.edgeFinset.card = Fintype.card V + (G.edgeFinset.card - Fintype.card V) by omega,
    pow_add] at hmul
  conv_rhs at hmul => rw [mul_assoc, mul_assoc]
  rw [mul_left_cancel₀ (pow_ne_zero _ (Polynomial.monic_X_sub_C _).ne_zero) hmul, hsub]; ring

/-- Complete $A_\alpha$-spectrum multiset of `centralGraph G` for a nonempty `r`-regular graph `G`
(`2 ≤ r`, `α : ℝ`), where `i₀` is an eigenvalue index with `G.adjEigenvalues i₀ = r`. -/
theorem convexAdjSpectrum_centralGraph {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) (α : ℝ) :
    ∃ i₀ : Fin (Fintype.card V), G.adjEigenvalues i₀ = (r : ℝ) ∧
      (centralGraph G).convexAdjSpectrum α =
        Multiset.replicate (Fintype.card V * (r - 2) / 2) (2 * α) +
          {α + ((Fintype.card V : ℝ) - r * (1 - α) - 1 +
              Real.sqrt (α ^ 2 * (r + 2) ^ 2 +
                2 * α * ((Fintype.card V : ℝ) * (r - 2) - r * (r + 7) + 2) +
                ((Fintype.card V : ℝ) - r - 1) ^ 2 + 8 * r)) / 2,
            α + ((Fintype.card V : ℝ) - r * (1 - α) - 1 -
              Real.sqrt (α ^ 2 * (r + 2) ^ 2 +
                2 * α * ((Fintype.card V : ℝ) * (r - 2) - r * (r + 7) + 2) +
                ((Fintype.card V : ℝ) - r - 1) ^ 2 + 8 * r)) / 2} +
          ((Finset.univ.erase i₀).val.map fun i : Fin (Fintype.card V) ↦
            α + (α * Fintype.card V - (1 - α) * G.adjEigenvalues i - 1 +
              Real.sqrt (((1 - α) * G.adjEigenvalues i - α * Fintype.card V + 1) ^ 2 +
                4 * ((1 - α) * G.adjEigenvalues i +
                  α ^ 2 * (1 + r - Fintype.card V) + α * (1 - 2 * r) + r))) / 2) +
          ((Finset.univ.erase i₀).val.map fun i : Fin (Fintype.card V) ↦
            α + (α * Fintype.card V - (1 - α) * G.adjEigenvalues i - 1 -
              Real.sqrt (((1 - α) * G.adjEigenvalues i - α * Fintype.card V + 1) ^ 2 +
                4 * ((1 - α) * G.adjEigenvalues i +
                  α ^ 2 * (1 + r - Fintype.card V) + α * (1 - 2 * r) + r))) / 2) := by
  obtain ⟨i₀, hi₀, hcp⟩ := convexAdjCharpoly_centralGraph G hreg hr α
  refine ⟨i₀, hi₀, ?_⟩
  let p : ℝ := Fintype.card V
  let b₀ : ℝ := (1 - α) * ((r : ℝ) - p) - (2 + p) * α + 1
  let c₀ : ℝ := -(2 * (r * (1 - α) - α * (p - 1)))
  let b₁ : Fin (Fintype.card V) → ℝ := fun i ↦ (1 - α) * G.adjEigenvalues i - α * (2 + p) + 1
  let c₁ : Fin (Fintype.card V) → ℝ := fun i ↦
    -((1 - α ^ 2) * G.adjEigenvalues i - (2 * p - r) * α ^ 2 + 2 * α * (1 - r) + r)
  let q₀ : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C b₀ * Polynomial.X + Polynomial.C c₀
  let q₁ : Fin (Fintype.card V) → ℝ[X] :=
    fun i ↦ Polynomial.X ^ 2 + Polynomial.C (b₁ i) * Polynomial.X + Polynomial.C (c₁ i)
  let Q : ℝ[X] := (Polynomial.X - Polynomial.C (2 * α)) ^ (Fintype.card V * (r - 2) / 2) *
    ∏ i ∈ Finset.univ.erase i₀, q₁ i
  have hcp' : (centralGraph G).convexAdjCharpoly α = q₀ * Q := by
    rw [hcp]
    have hq₁ : ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X ^ 2 +
        Polynomial.C ((1 - α) * G.adjEigenvalues i - α * (2 + p) + 1) * Polynomial.X -
        Polynomial.C ((1 - α ^ 2) * G.adjEigenvalues i - (2 * p - r) * α ^ 2 +
          2 * α * (1 - r) + r)) = ∏ i ∈ Finset.univ.erase i₀, q₁ i :=
      Finset.prod_congr rfl fun i _ ↦ by simp only [q₁, b₁, c₁, sub_eq_add_neg, map_neg]
    rw [hq₁]; simp only [q₀, Q, b₀, c₀, sub_eq_add_neg, map_neg]; ring
  have hP := (centralGraph G).splits_convexAdjCharpoly α
  have hP0 := ((centralGraph G).monic_convexAdjCharpoly α).ne_zero
  have hdisc0 : 0 ≤ b₀ ^ 2 - 4 * c₀ := disc_nonneg_of_quadratic_dvd_splits hP hP0 ⟨_, hcp'⟩
  have hQ_splits : Q.Splits := hP.of_dvd hP0 ⟨q₀, by rw [hcp', mul_comm]⟩
  rw [convexAdjSpectrum_def, hcp', Polynomial.roots_mul (hcp' ▸ hP0),
    roots_quadratic_of_disc_nonneg hdisc0,
    roots_X_sub_C_pow_mul_prod_quadratic_of_splits hQ_splits (right_ne_zero_of_mul (hcp' ▸ hP0))
      (2 * α) (Fintype.card V * (r - 2) / 2) (Finset.univ.erase i₀) b₁ c₁ rfl]
  let Δ₀ : ℝ := α ^ 2 * (r + 2) ^ 2 +
    2 * α * (p * (r - 2) - r * (r + 7) + 2) + (p - r - 1) ^ 2 + 8 * r
  let Δ₁ : Fin (Fintype.card V) → ℝ := fun i ↦
    ((1 - α) * G.adjEigenvalues i - α * p + 1) ^ 2 +
      4 * ((1 - α) * G.adjEigenvalues i + α ^ 2 * (1 + r - p) + α * (1 - 2 * r) + r)
  have hΔ₀ : b₀ ^ 2 - 4 * c₀ = Δ₀ := by simp only [b₀, c₀, Δ₀]; ring
  have hΔ₁ : ∀ i, b₁ i ^ 2 - 4 * c₁ i = Δ₁ i := fun i ↦ by simp only [b₁, c₁, Δ₁]; ring
  have hx : ∀ s : ℝ, (-b₀ + s) / 2 = α + (p - r * (1 - α) - 1 + s) / 2 :=
    fun s ↦ by simp only [b₀]; ring
  have hy : ∀ i (s : ℝ), (-b₁ i + s) / 2 =
      α + (α * p - (1 - α) * G.adjEigenvalues i - 1 + s) / 2 := fun i s ↦ by simp only [b₁]; ring
  simp_rw [hΔ₀, hΔ₁, sub_eq_add_neg (-b₀), sub_eq_add_neg (-b₁ _), hx, hy, ← sub_eq_add_neg]
  abel

/-- $A_\alpha$-energy of `centralGraph G` for a nonempty `r`-regular graph `G` (`2 ≤ r`,
`α ∈ [0, 1)`), using the true mean degree $\mu = \frac{2\alpha(p + r - 1)}{r + 2}$. -/
theorem convexAdjEnergy_centralGraph {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    let μ : ℝ := 2 * α * ((Fintype.card V : ℝ) + r - 1) / (r + 2)
    let Δ₀ : ℝ := α ^ 2 * (r + 2) ^ 2 +
      2 * α * ((Fintype.card V : ℝ) * (r - 2) - r * (r + 7) + 2) +
      ((Fintype.card V : ℝ) - r - 1) ^ 2 + 8 * r
    let x₁ : ℝ := α + ((Fintype.card V : ℝ) - r * (1 - α) - 1 + Real.sqrt Δ₀) / 2
    let x₂ : ℝ := α + ((Fintype.card V : ℝ) - r * (1 - α) - 1 - Real.sqrt Δ₀) / 2
    let Δ₁ : Fin (Fintype.card V) → ℝ := fun i ↦
      ((1 - α) * G.adjEigenvalues i - α * Fintype.card V + 1) ^ 2 +
        4 * ((1 - α) * G.adjEigenvalues i + α ^ 2 * (1 + r - Fintype.card V) +
          α * (1 - 2 * r) + r)
    let y₁ : Fin (Fintype.card V) → ℝ := fun i ↦
      α + (α * Fintype.card V - (1 - α) * G.adjEigenvalues i - 1 + Real.sqrt (Δ₁ i)) / 2
    let y₂ : Fin (Fintype.card V) → ℝ := fun i ↦
      α + (α * Fintype.card V - (1 - α) * G.adjEigenvalues i - 1 - Real.sqrt (Δ₁ i)) / 2
    ∃ i₀ : Fin (Fintype.card V), G.adjEigenvalues i₀ = (r : ℝ) ∧
      convexAdjEnergy (centralGraph G) α =
        ((Fintype.card V : ℝ) * ((r : ℝ) - 2) * α / ((r : ℝ) + 2)) *
            |(Fintype.card V : ℝ) - 3| +
          |x₁ - μ| + |x₂ - μ| +
          ∑ i ∈ Finset.univ.erase i₀, |y₁ i - μ| +
          ∑ i ∈ Finset.univ.erase i₀, |y₂ i - μ| := by
  obtain ⟨i₀, hi₀, hspec⟩ := convexAdjSpectrum_centralGraph G hreg hr α
  refine ⟨i₀, hi₀, ?_⟩
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hrpos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have h2G := card_edgeFinset_real_of_regular G hreg
  have hmean : 2 * α * ((centralGraph G).edgeFinset.card : ℝ) /
      (Fintype.card (V ⊕ G.edgeSet) : ℝ) = 2 * α * ((Fintype.card V : ℝ) + r - 1) / (r + 2) := by
    have h2 : (2 * (centralGraph G).edgeFinset.card : ℝ) =
        ∑ x : V ⊕ G.edgeSet, ((centralGraph G).degree x : ℝ) := by
      exact_mod_cast (centralGraph G).sum_degrees_eq_twice_card_edges.symm
    rw [Fintype.sum_sum_type] at h2
    simp_rw [degree_centralGraph_inl, degree_centralGraph_inr] at h2
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    simp only [hcast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Nat.cast_ofNat, G.card_edgeSet, h2G] at h2
    have h2C : ((centralGraph G).edgeFinset.card : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + r - 1) / 2 := by linarith
    have hcardC : (Fintype.card (V ⊕ G.edgeSet) : ℝ) = (Fintype.card V : ℝ) * (r + 2) / 2 := by
      rw [Fintype.card_sum, Nat.cast_add, G.card_edgeSet, h2G]; ring
    rw [h2C, hcardC]; field_simp
  obtain ⟨hpq, hsub⟩ := card_edgeFinset_sub_eq_of_regular G hreg hr
  have hterm1 : ((Fintype.card V * (r - 2) / 2 : ℕ) : ℝ) *
      |2 * α - 2 * α * ((Fintype.card V : ℝ) + r - 1) / (r + 2)| =
      ((Fintype.card V : ℝ) * ((r : ℝ) - 2) * α / ((r : ℝ) + 2)) *
        |(Fintype.card V : ℝ) - 3| := by
    rw [show ((Fintype.card V * (r - 2) / 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) * ((r : ℝ) - 2) / 2
        by rw [← hsub, Nat.cast_sub hpq, h2G]; ring,
      show 2 * α - 2 * α * ((Fintype.card V : ℝ) + r - 1) / (r + 2) =
        -(2 * α / ((r : ℝ) + 2)) * ((Fintype.card V : ℝ) - 3) by field_simp; ring,
      abs_mul, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two hα.1) hrpos.le)]
    ring
  rw [convexAdjEnergy_def, hspec]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_map, Multiset.sum_add,
    Multiset.sum_replicate, nsmul_eq_mul, hmean, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, hterm1,
    Finset.sum_eq_multiset_sum, Function.comp_apply, add_assoc]

/-- Adjacency energy of `centralGraph G` for a nonempty `r`-regular graph `G`:
$$\varepsilon(C(G)) = \sqrt{(p - 1 - r)^2 + 8r} +
  \sum_{i \neq i_0} \sqrt{(1 + \lambda_i)^2 + 4(r + \lambda_i)}.$$ -/
theorem energy_centralGraph {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    ∃ i₀ : Fin (Fintype.card V), G.adjEigenvalues i₀ = (r : ℝ) ∧
      (centralGraph G).energy =
        Real.sqrt (((Fintype.card V : ℝ) - 1 - r) ^ 2 + 8 * r) +
          ∑ i ∈ Finset.univ.erase i₀,
            Real.sqrt ((1 + G.adjEigenvalues i) ^ 2 + 4 * (r + G.adjEigenvalues i)) := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hi₀ : G.adjEigenvalues i₀ = (r : ℝ) := adjEigenvalues_zero_of_isRegularOfDegree hreg
  refine ⟨i₀, hi₀, ?_⟩
  have hmul := convexAdjCharpoly_centralGraph_mul G hreg 0
  dsimp only at hmul
  rw [convexAdjCharpoly_def, convexAdjMatrix_zero] at hmul
  let p : ℝ := Fintype.card V
  let b₀ : ℝ := (r : ℝ) - p + 1
  let c₀ : ℝ := -(2 * (r : ℝ))
  let b₁ : Fin (Fintype.card V) → ℝ := fun i ↦ G.adjEigenvalues i + 1
  let c₁ : Fin (Fintype.card V) → ℝ := fun i ↦ -(G.adjEigenvalues i + r)
  let q₀ : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C b₀ * Polynomial.X + Polynomial.C c₀
  let q₁ : Fin (Fintype.card V) → ℝ[X] :=
    fun i ↦ Polynomial.X ^ 2 + Polynomial.C (b₁ i) * Polynomial.X + Polynomial.C (c₁ i)
  have hq0 : Polynomial.X ^ 2 +
      Polynomial.C ((1 - (0 : ℝ)) * ((r : ℝ) - p) - (2 + p) * 0 + 1) * Polynomial.X -
      Polynomial.C (2 * ((r : ℝ) * (1 - 0) - 0 * (p - 1))) = q₀ := by
    have hb : (1 - (0 : ℝ)) * ((r : ℝ) - p) - (2 + p) * 0 + 1 = b₀ := by simp only [b₀]; ring
    have hc : 2 * ((r : ℝ) * (1 - 0) - 0 * (p - 1)) = -c₀ := by simp only [c₀]; ring
    rw [hb, hc, map_neg]; simp only [q₀]; ring
  have hq1 : (∏ i ∈ Finset.univ.erase i₀,
      (Polynomial.X ^ 2 +
        Polynomial.C ((1 - (0 : ℝ)) * G.adjEigenvalues i - 0 * (2 + p) + 1) * Polynomial.X -
        Polynomial.C ((1 - (0 : ℝ) ^ 2) * G.adjEigenvalues i -
          (2 * p - r) * (0 : ℝ) ^ 2 + 2 * 0 * (1 - r) + r))) =
      ∏ i ∈ Finset.univ.erase i₀, q₁ i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hb : (1 - (0 : ℝ)) * G.adjEigenvalues i - 0 * (2 + p) + 1 = b₁ i := by
      simp only [b₁]; ring
    have hc : (1 - (0 : ℝ) ^ 2) * G.adjEigenvalues i -
        (2 * p - r) * (0 : ℝ) ^ 2 + 2 * 0 * (1 - r) + r = -c₁ i := by
      simp only [c₁]; ring
    rw [hb, hc, map_neg]; simp only [q₁]; ring
  rw [hq0, hq1] at hmul
  have hcp0 : ((centralGraph G).adjMatrix ℝ).charpoly ≠ 0 :=
    ((centralGraph G).adjMatrix ℝ).charpoly_monic.ne_zero
  have hX0 : Polynomial.X - Polynomial.C (2 * (0 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hlhs0 : (Polynomial.X - Polynomial.C (2 * (0 : ℝ))) ^ Fintype.card V *
      ((centralGraph G).adjMatrix ℝ).charpoly ≠ 0 := mul_ne_zero (pow_ne_zero _ hX0) hcp0
  have hrhs0 : (Polynomial.X - Polynomial.C (2 * (0 : ℝ))) ^ G.edgeFinset.card * q₀ *
      ∏ i ∈ Finset.univ.erase i₀, q₁ i ≠ 0 := hmul ▸ hlhs0
  have hrhs10 : (Polynomial.X - Polynomial.C (2 * (0 : ℝ))) ^ G.edgeFinset.card * q₀ ≠ 0 :=
    left_ne_zero_of_mul hrhs0
  have hdisc0 : 0 ≤ b₀ ^ 2 - 4 * c₀ := by
    rw [show b₀ ^ 2 - 4 * c₀ = (p - 1 - r) ^ 2 + 8 * r by simp only [b₀, c₀]; ring]
    positivity
  have hdisc1 : ∀ i ∈ Finset.univ.erase i₀, 0 ≤ b₁ i ^ 2 - 4 * c₁ i := fun i _ ↦ by
    have hge := neg_le_adjEigenvalues_of_isRegularOfDegree hreg i
    rw [show b₁ i ^ 2 - 4 * c₁ i = (1 + G.adjEigenvalues i) ^ 2 + 4 * (r + G.adjEigenvalues i)
      by simp only [b₁, c₁]; ring]
    nlinarith [sq_nonneg (1 + G.adjEigenvalues i)]
  have hroots := congrArg Polynomial.roots hmul
  rw [Polynomial.roots_mul hlhs0, Polynomial.roots_mul hrhs0, Polynomial.roots_mul hrhs10,
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    roots_quadratic_of_disc_nonneg hdisc0,
    roots_prod_quadratic (Finset.univ.erase i₀) b₁ c₁ hdisc1] at hroots
  have hsum := congrArg (fun m : Multiset ℝ ↦ (m.map abs).sum) hroots
  simp only [mul_zero, Multiset.map_add, Multiset.map_nsmul, Multiset.sum_add,
    Multiset.sum_nsmul, nsmul_eq_mul, abs_zero, zero_add, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_bind, Multiset.sum_bind] at hsum
  have henergy : (((centralGraph G).adjMatrix ℝ).charpoly.roots.map abs).sum =
      (centralGraph G).energy := by
    rw [energy_def, (centralGraph G).roots_charpoly_adjMatrix_real, Multiset.map_map]; rfl
  have h1 := abs_half_add_sqrt_add_abs_half_sub_sqrt
    (a := (Fintype.card V : ℝ) - 1 - r) (t := 2 * (r : ℝ)) (by positivity)
  have hq0_abs : |(-b₀ + Real.sqrt (b₀ ^ 2 - 4 * c₀)) / 2| +
      |(-b₀ - Real.sqrt (b₀ ^ 2 - 4 * c₀)) / 2| =
      Real.sqrt (((Fintype.card V : ℝ) - 1 - r) ^ 2 + 8 * r) := by
    have hnb : -b₀ = (Fintype.card V : ℝ) - 1 - r := by simp only [b₀, p]; ring
    have hd : b₀ ^ 2 - 4 * c₀ = ((Fintype.card V : ℝ) - 1 - r) ^ 2 + 8 * r := by
      simp only [b₀, c₀, p]; ring
    rw [hnb, hd]; convert h1 using 2 <;> ring_nf
  have hq1_abs : ((Finset.univ.erase i₀).val.map fun i : Fin (Fintype.card V) ↦
      |(-b₁ i + Real.sqrt (b₁ i ^ 2 - 4 * c₁ i)) / 2| +
        |(-b₁ i - Real.sqrt (b₁ i ^ 2 - 4 * c₁ i)) / 2|).sum =
      ∑ i ∈ Finset.univ.erase i₀,
        Real.sqrt ((1 + G.adjEigenvalues i) ^ 2 + 4 * (r + G.adjEigenvalues i)) := by
    rw [Finset.sum_eq_multiset_sum]; congr 1
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    have hge := neg_le_adjEigenvalues_of_isRegularOfDegree hreg i
    have h2 := abs_half_add_sqrt_add_abs_half_sub_sqrt
      (a := -(1 + G.adjEigenvalues i)) (t := r + G.adjEigenvalues i) (by linarith)
    have hnb : -b₁ i = -(1 + G.adjEigenvalues i) := by simp only [b₁]; ring
    have hd : b₁ i ^ 2 - 4 * c₁ i =
        (1 + G.adjEigenvalues i) ^ 2 + 4 * (r + G.adjEigenvalues i) := by
      simp only [b₁, c₁]; ring
    rw [hnb, hd]; convert h2 using 2 <;> ring_nf
  rw [henergy, hq0_abs, hq1_abs] at hsum
  exact hsum

/-- Example 3.10 (repaired): the $A_\alpha$-spectrum of `centralGraph (⊤ : SimpleGraph (Fin p))`
for `3 ≤ p` and `α : ℝ`. -/
theorem convexAdjSpectrum_centralGraph_top {p : ℕ} (hp : 3 ≤ p) (α : ℝ) :
    (centralGraph (⊤ : SimpleGraph (Fin p))).convexAdjSpectrum α =
      Multiset.replicate (p * (p - 3) / 2) (2 * α) +
        {(α * (p + 1) + Real.sqrt (α ^ 2 * (p + 1) ^ 2 + 8 * (p - 1) * (1 - 2 * α))) / 2,
          (α * (p + 1) - Real.sqrt (α ^ 2 * (p + 1) ^ 2 + 8 * (p - 1) * (1 - 2 * α))) / 2} +
        Multiset.replicate (p - 1)
          ((α * (p + 1) + Real.sqrt (α ^ 2 * (p - 1) ^ 2 + 4 * (p - 2) * (1 - 2 * α))) / 2) +
        Multiset.replicate (p - 1)
          ((α * (p + 1) - Real.sqrt (α ^ 2 * (p - 1) ^ 2 + 4 * (p - 2) * (1 - 2 * α))) / 2) := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hreg : (⊤ : SimpleGraph (Fin p)).IsRegularOfDegree (p - 1) := by
    simpa [Fintype.card_fin] using IsRegularOfDegree.top (V := Fin p)
  obtain ⟨i₀, hi₀, hspec⟩ := convexAdjSpectrum_centralGraph (⊤ : SimpleGraph (Fin p))
    hreg (by omega : 2 ≤ p - 1) α
  have hroots : (((⊤ : SimpleGraph (Fin p)).adjMatrix ℝ).charpoly).roots =
      ((p - 1 : ℕ) : ℝ) ::ₘ Multiset.replicate (p - 1) (-1) := by
    have hcp : ((⊤ : SimpleGraph (Fin p)).adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C ((p - 1 : ℕ) : ℝ)) *
          (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (p - 1) := by
      rw [charpoly_adjMatrix_top (V := Fin p) ℝ, Fintype.card_fin]; simp [sub_neg_eq_add]
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.singleton_add]
  have herase : (Finset.univ.erase i₀).val.map (⊤ : SimpleGraph (Fin p)).adjEigenvalues =
      Multiset.replicate (p - 1) (-1) := by
    have hval : (Finset.univ : Finset (Fin (Fintype.card (Fin p)))).val =
        i₀ ::ₘ (Finset.univ.erase i₀).val := by
      have h1 := congrArg Finset.val (Finset.insert_erase (Finset.mem_univ i₀)).symm
      rwa [Finset.insert_val_of_notMem (Finset.notMem_erase i₀ Finset.univ)] at h1
    have hmap := (⊤ : SimpleGraph (Fin p)).roots_charpoly_adjMatrix_real.symm.trans hroots
    rw [hval, Multiset.map_cons, hi₀] at hmap
    exact (Multiset.cons_inj_right _).mp hmap
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  let f : ℝ → ℝ → ℝ := fun s μ ↦
    α + (α * Fintype.card (Fin p) - (1 - α) * μ - 1 +
      s * Real.sqrt (((1 - α) * μ - α * Fintype.card (Fin p) + 1) ^ 2 +
        4 * ((1 - α) * μ + α ^ 2 * (1 + ((p - 1 : ℕ) : ℝ) - Fintype.card (Fin p)) +
          α * (1 - 2 * ((p - 1 : ℕ) : ℝ)) + ((p - 1 : ℕ) : ℝ)))) / 2
  have hm : ∀ s, ((Finset.univ.erase i₀).val.map
      fun i ↦ f s ((⊤ : SimpleGraph (Fin p)).adjEigenvalues i)) =
      Multiset.replicate (p - 1) (f s (-1)) := fun s ↦ by
    rw [show (fun i ↦ f s ((⊤ : SimpleGraph (Fin p)).adjEigenvalues i)) =
        f s ∘ (⊤ : SimpleGraph (Fin p)).adjEigenvalues from rfl,
      ← Multiset.map_map, herase, Multiset.map_replicate]
  have hm1 := hm 1; have hm2 := hm (-1); dsimp only [f] at hm1 hm2
  simp_rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at hm1 hm2
  rw [hspec, hm1, hm2]
  simp only [Fintype.card_fin, hcast, show p - 1 - 2 = p - 3 by omega]
  congr 2 <;> (congr 1; ring_nf)

end CentralGraphSpectrum

/-! ### 5. Section 3.3: $m$-Splitting Graph $\mathrm{Spl}_m(G)$ -/

section MultiSplittingSpectrum

/-- Polynomial identity for the $A_\alpha$-characteristic polynomial of `G.multiSplittingGraph m`
for an `r`-regular graph `G`:
$$(\lambda - \alpha r)^p \, \phi(A_\alpha(\mathrm{Spl}_m(G)), \lambda) =
  (\lambda - \alpha r)^{mp} \prod_{i=1}^p \bigl((\lambda - \alpha r)(\lambda - \alpha(m + 1)r) -
    (1 - \alpha)(\lambda - \alpha r)\lambda_i - m(1 - \alpha)^2 \lambda_i^2\bigr).$$ -/
theorem convexAdjCharpoly_multiSplittingGraph_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (m : ℕ) (α : ℝ) :
    (Polynomial.X - Polynomial.C (α * r)) ^ Fintype.card V *
        (G.multiSplittingGraph m).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C (α * r)) ^ (m * Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          ((Polynomial.X - Polynomial.C (α * r)) *
              (Polynomial.X - Polynomial.C (α * (m + 1) * r)) -
            Polynomial.C (1 - α) * (Polynomial.X - Polynomial.C (α * r)) *
              Polynomial.C (G.adjEigenvalues i) -
            Polynomial.C (m * (1 - α) ^ 2) * Polynomial.C (G.adjEigenvalues i) ^ 2) := by
  let d : ℝ[X] := Polynomial.X - Polynomial.C (α * r)
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let B : Matrix V (Fin m × V) ℝ := Matrix.of fun u iv ↦ G.adjMatrix ℝ u iv.2
  let C : Matrix (Fin m × V) V ℝ := Matrix.of fun iv u ↦ G.adjMatrix ℝ iv.2 u
  let B_X : Matrix V (Fin m × V) ℝ[X] := B.map Polynomial.C
  let C_X : Matrix (Fin m × V) V ℝ[X] := C.map Polynomial.C
  have hcp0 : (G.multiSplittingGraph m).convexAdjCharpoly α =
      Matrix.det (Matrix.fromBlocks
        ((Polynomial.X - Polynomial.C (α * (m + 1) * r)) • 1 - Polynomial.C (1 - α) • A_X)
        (-(Polynomial.C (1 - α) • B_X)) (-(Polynomial.C (1 - α) • C_X)) (d • 1)) := by
    rw [convexAdjCharpoly_def, IsRegularOfDegree.convexAdjMatrix_multiSplittingGraph hreg m α,
      charpoly_fromBlocks_eq]
    congr 1; refine Matrix.ext fun x y ↦ ?_
    rcases x with u | ⟨i, u⟩ <;> rcases y with v | ⟨j, v⟩
    · by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;>
        simp [huv, hadj, A_X, adjMatrix_apply, sub_eq_add_neg]
    · simp [B_X, B, apply_ite Polynomial.C]
    · simp [C_X, C, apply_ite Polynomial.C]
    · by_cases hij : (i, u) = (j, v) <;> simp [hij, d, sub_eq_add_neg]
  have hBC : B_X * C_X = (m : ℝ[X]) • (A_X * A_X) := by
    have hprod : B * C = (m : ℝ) • (G.adjMatrix ℝ * G.adjMatrix ℝ) := by
      refine Matrix.ext fun u v ↦ ?_
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, B, C, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [show B_X = B.map Polynomial.C from rfl, show C_X = C.map Polynomial.C from rfl,
      ← mapC_mul, hprod, show A_X = (G.adjMatrix ℝ).map Polynomial.C from rfl, ← mapC_mul]
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]
  have hschur := det_fromBlocks_smul_one_bottomRight d
    ((Polynomial.X - Polynomial.C (α * (m + 1) * r)) • 1 - Polynomial.C (1 - α) • A_X)
    (-(Polynomial.C (1 - α) • B_X)) (-(Polynomial.C (1 - α) • C_X))
  rw [← hcp0, Fintype.card_prod, Fintype.card_fin] at hschur
  have htop : d • ((Polynomial.X - Polynomial.C (α * (m + 1) * r)) • 1 -
        Polynomial.C (1 - α) • A_X) -
      (-(Polynomial.C (1 - α) • B_X)) * (-(Polynomial.C (1 - α) • C_X)) =
      (d * (Polynomial.X - Polynomial.C (α * (m + 1) * r))) • (1 : Matrix V V ℝ[X]) +
        (-(Polynomial.C (1 - α) * d)) • A_X +
        (-Polynomial.C (m * (1 - α) ^ 2)) • (A_X * A_X) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, hBC]
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v <;> simp [huv, sub_eq_add_neg] <;> ring
  rw [htop] at hschur
  have hdet := det_poly₂_of_isHermitian G.isHermitian_adjMatrix_real
    (d * (Polynomial.X - Polynomial.C (α * (m + 1) * r)))
    (-(Polynomial.C (1 - α) * d)) (-Polynomial.C (m * (1 - α) ^ 2))
  simp only [← mapC_mul, A_X] at hschur
  rw [hdet] at hschur
  convert hschur using 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← G.adjEigenvalues_def]; simp only [d]; ring

/-- $A_\alpha$-characteristic polynomial of `G.multiSplittingGraph m` for an `r`-regular graph `G`
and `1 ≤ m`. -/
theorem convexAdjCharpoly_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    (G.multiSplittingGraph m).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C (α * r)) ^ ((m - 1) * Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X ^ 2 -
            Polynomial.C (α * r * (m + 2) + (1 - α) * G.adjEigenvalues i) * Polynomial.X +
            Polynomial.C (α ^ 2 * (m + 1) * r ^ 2 +
              α * (1 - α) * r * G.adjEigenvalues i -
              m * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2)) := by
  have hmul := convexAdjCharpoly_multiSplittingGraph_mul G hreg m α
  rw [show m * Fintype.card V = Fintype.card V + (m - 1) * Fintype.card V by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hm)],
    pow_add] at hmul
  conv_rhs at hmul => rw [mul_assoc]
  have hres := mul_left_cancel₀ (pow_ne_zero _ (Polynomial.monic_X_sub_C _).ne_zero) hmul
  rw [hres]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_natCast, map_ofNat]; ring

/-- Linear factorization of `convexAdjCharpoly (G.multiSplittingGraph m) α` for an `r`-regular
graph `G` (`1 ≤ m`), using the exact discriminant $(\alpha m r)^2 +
(1 + 4m)(1 - \alpha)^2\lambda_i^2 + 2\alpha m r(1 - \alpha)\lambda_i$. -/
theorem convexAdjSpectrum_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    (G.multiSplittingGraph m).convexAdjSpectrum α =
      Multiset.replicate ((m - 1) * Fintype.card V) (α * r) +
        (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
          (α * r * (m + 2) + (1 - α) * G.adjEigenvalues i +
            Real.sqrt ((α * m * r) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
              2 * α * m * r * (1 - α) * G.adjEigenvalues i)) / 2) +
        (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
          (α * r * (m + 2) + (1 - α) * G.adjEigenvalues i -
            Real.sqrt ((α * m * r) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
              2 * α * m * r * (1 - α) * G.adjEigenvalues i)) / 2) := by
  let b : Fin (Fintype.card V) → ℝ :=
    fun i ↦ -(α * r * (m + 2) + (1 - α) * G.adjEigenvalues i)
  let c : Fin (Fintype.card V) → ℝ := fun i ↦
    α ^ 2 * (m + 1) * r ^ 2 + α * (1 - α) * r * G.adjEigenvalues i -
      m * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2
  have hfac : (G.multiSplittingGraph m).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C (α * r)) ^ ((m - 1) * Fintype.card V) *
        ∏ i ∈ Finset.univ,
          (Polynomial.X ^ 2 + Polynomial.C (b i) * Polynomial.X + Polynomial.C (c i)) := by
    rw [convexAdjCharpoly_multiSplittingGraph G hreg hm α]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [b, c, map_neg]; ring
  rw [convexAdjSpectrum_def, roots_X_sub_C_pow_mul_prod_quadratic_of_splits
    ((G.multiSplittingGraph m).splits_convexAdjCharpoly α)
    ((G.multiSplittingGraph m).monic_convexAdjCharpoly α).ne_zero
    (α * r) ((m - 1) * Fintype.card V) Finset.univ b c hfac]
  have hdisc : ∀ i : Fin (Fintype.card V), b i ^ 2 - 4 * c i =
      (α * m * r) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
        2 * α * m * r * (1 - α) * G.adjEigenvalues i := fun i ↦ by simp only [b, c]; ring
  simp only [hdisc, show ∀ i, -b i = α * r * (m + 2) + (1 - α) * G.adjEigenvalues i by
    intro i; simp [b]]

private lemma convexAdjEnergy_multiSplittingGraph_abs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    convexAdjEnergy (G.multiSplittingGraph m) α =
      ((m - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * |α * m * r / (m + 1)| +
        ∑ i : Fin (Fintype.card V),
          Real.sqrt ((α * m * r) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
            2 * α * m * r * (1 - α) * G.adjEigenvalues i) := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    rw [convexAdjEnergy_eq_zero_of_isEmpty]; simp
  · have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmean : 2 * α * ((G.multiSplittingGraph m).edgeFinset.card : ℝ) /
        (Fintype.card (V ⊕ (Fin m × V)) : ℝ) = α * (2 * m + 1) * r / (m + 1) := by
      have h2G := card_edgeFinset_real_of_regular G hreg
      rw [card_edgeFinset_multiSplittingGraph, Nat.cast_mul, h2G, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_fin]
      push_cast; field_simp; ring
    rw [convexAdjEnergy_def, convexAdjSpectrum_multiSplittingGraph G hreg hm α]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_map, Multiset.sum_add,
      Multiset.sum_replicate, nsmul_eq_mul, hmean, Nat.cast_mul, ← Finset.sum_eq_multiset_sum,
      Function.comp_apply]
    have hshift1 : |α * r - α * (2 * m + 1) * r / (m + 1)| = |α * m * r / (m + 1)| := by
      rw [show α * r - α * (2 * m + 1) * r / (m + 1) = -(α * m * r / (m + 1)) by
        field_simp; ring, abs_neg]
    rw [hshift1, add_assoc]; congr 1
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let Δ : ℝ := (α * m * r) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
      2 * α * m * r * (1 - α) * G.adjEigenvalues i
    have hΔ : 0 ≤ Δ := by
      have hid : Δ = (α * m * r + (1 - α) * G.adjEigenvalues i) ^ 2 +
          4 * m * ((1 - α) * G.adjEigenvalues i) ^ 2 := by dsimp [Δ]; ring
      rw [hid]; positivity
    let μ : ℝ := α * (2 * m + 1) * r / (m + 1)
    let x₁ : ℝ := (α * r * (m + 2) + (1 - α) * G.adjEigenvalues i + Real.sqrt Δ) / 2
    let x₂ : ℝ := (α * r * (m + 2) + (1 - α) * G.adjEigenvalues i - Real.sqrt Δ) / 2
    have hle : x₂ ≤ x₁ := by dsimp [x₁, x₂]; linarith [Real.sqrt_nonneg Δ]
    have hmul : (μ - x₁) * (μ - x₂) ≤ 0 := by
      let A : ℝ := α * m * r / (m + 1)
      let B : ℝ := (1 - α) * G.adjEigenvalues i
      have hid : (μ - x₁) * (μ - x₂) =
          -(((m : ℝ) - 1) * (A ^ 2 + B ^ 2) + (A + B / 2) ^ 2 + 3 / 4 * B ^ 2) := by
        calc (μ - x₁) * (μ - x₂)
            = ((2 * μ - (α * r * (m + 2) + B)) ^ 2 - Real.sqrt Δ ^ 2) / 4 := by
                dsimp [x₁, x₂, B]; ring
          _ = ((2 * μ - (α * r * (m + 2) + B)) ^ 2 - Δ) / 4 := by rw [Real.sq_sqrt hΔ]
          _ = -(((m : ℝ) - 1) * (A ^ 2 + B ^ 2) + (A + B / 2) ^ 2 + 3 / 4 * B ^ 2) := by
                dsimp [μ, Δ, A, B]; field_simp; ring
      have hm0 : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
      rw [hid]; exact neg_nonpos.mpr (by positivity)
    have hsub := abs_sub_add_abs_sub_eq_of_mul_nonpos hle hmul
    rwa [show x₁ - x₂ = Real.sqrt Δ by dsimp [x₁, x₂]; ring] at hsub

/-- $A_\alpha$-energy of `G.multiSplittingGraph m` for an `r`-regular graph `G` (`1 ≤ m`, `0 ≤ α`),
using the true mean degree $\frac{\alpha(2m + 1)r}{m + 1}$:
$$\varepsilon_\alpha(\mathrm{Spl}_m(G)) = \frac{(m - 1) p \alpha m r}{m + 1} +
  \sum_{i=1}^p \sqrt{(\alpha m r)^2 + (1 + 4m)(1 - \alpha)^2 \lambda_i^2 +
    2\alpha m r(1 - \alpha)\lambda_i}.$$ -/
theorem convexAdjEnergy_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 ≤ α) :
    convexAdjEnergy (G.multiSplittingGraph m) α =
      ((m - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (α * m * r / (m + 1)) +
        ∑ i : Fin (Fintype.card V),
          Real.sqrt ((α * m * r) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
            2 * α * m * r * (1 - α) * G.adjEigenvalues i) := by
  rw [convexAdjEnergy_multiSplittingGraph_abs G hreg hm α,
    abs_of_nonneg (div_nonneg (by positivity) (by positivity))]

/-- $A_\alpha$-energy of `G.multiSplittingGraph 1` for an `r`-regular graph `G` and any `α : ℝ`
(since `m - 1 = 0`, the multiplicity-`(m - 1)p` term vanishes without requiring `0 ≤ α`). -/
theorem convexAdjEnergy_multiSplittingGraph_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    convexAdjEnergy (G.multiSplittingGraph 1) α =
      ∑ i : Fin (Fintype.card V),
        Real.sqrt ((α * r) ^ 2 + 5 * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
          2 * α * r * (1 - α) * G.adjEigenvalues i) := by
  rw [convexAdjEnergy_multiSplittingGraph_abs G hreg le_rfl α]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring_nf

/-- $A_\alpha$-energy of `G.splittingGraph` for an `r`-regular graph `G` and any `α : ℝ`. -/
theorem convexAdjEnergy_splittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    convexAdjEnergy G.splittingGraph α =
      ∑ i : Fin (Fintype.card V),
        Real.sqrt ((α * r) ^ 2 + 5 * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
          2 * α * r * (1 - α) * G.adjEigenvalues i) := by
  rw [← Iso.convexAdjEnergy_eq G.multiSplittingGraphOneIso α,
    convexAdjEnergy_multiSplittingGraph_one G hreg α]

/-- Adjacency energy of `G.multiSplittingGraph m` for an `r`-regular graph `G` and any `m : ℕ`:
$$\varepsilon(\mathrm{Spl}_m(G)) = \sqrt{1 + 4m}\,\varepsilon(G).$$ -/
theorem energy_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (m : ℕ) :
    (G.multiSplittingGraph m).energy = Real.sqrt (1 + 4 * m) * G.energy := by
  rcases m with rfl | m
  · rw [G.multiSplittingGraphZeroIso.energy_eq]; simp
  · have h := convexAdjEnergy_multiSplittingGraph G hreg (Nat.succ_pos m) (le_refl 0)
    rw [convexAdjEnergy_zero] at h
    rw [h, energy_def, Finset.mul_sum]
    simp only [zero_mul, zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, one_pow, mul_one, zero_add, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

end MultiSplittingSpectrum

end Papers.arxiv_2404_03905
