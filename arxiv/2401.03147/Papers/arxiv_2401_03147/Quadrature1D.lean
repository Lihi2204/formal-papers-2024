module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# 1D Discrete-Ordinate Gauss–Legendre Quadrature for Stationary Radiative Transport

Formalizes the 1D symmetric Gauss–Legendre discrete-ordinate quadrature sets from Section 2.1 and
Appendix A.1 of `arXiv:2401.03147v1` (`main.tex`), including strict node bounds in `(-1, 1)`,
weight positivity, odd-even reflection symmetry, negative/positive velocity half-index APIs,
normalized full and half-range moment identities, explicit
two-point (`M = 1`) nodes and weights, discrete-ordinate rank-one scattering and inverse-velocity
matrices, and concrete witnesses for the omitted `1/2`
normalization factor in the printed weight formula of Appendix A.1.

## Main declarations

- `Papers.arxiv_2401_03147.Quad1D`, `Quad1D.negIdx`, `Quad1D.posIdx`, `Quad1D.halfEquiv`:
  bundled `2 * M`-point symmetric 1D discrete-ordinate quadrature rule on `(-1, 1)` with strictly
  positive weights, odd-even reflection symmetry, and negative/positive half-index equivalences.
- `Papers.arxiv_2401_03147.gaussLegendre1D`: canonical `2 * M`-point symmetric Gauss–Legendre
  discrete-ordinate rule on `(-1, 1)` obtained by affine rescaling of
  `Quadrature.gaussLegendreUnitRule`.
- `Papers.arxiv_2401_03147.gaussLegendre1D_strictMono`, `gaussLegendre1D_eval_poly`,
  `gaussLegendre1D_sum_weights`, `gaussLegendre1D_first_moment`,
  `gaussLegendre1D_second_moment`, `gaussLegendre1D_sum_pos_weights`,
  `gaussLegendre1D_sum_pos_second_moment`.
- `Papers.arxiv_2401_03147.gaussLegendre1D_one_omega`, `gaussLegendre1D_one_mu_zero`,
  `gaussLegendre1D_one_mu_one`: explicit formulas for the two-point (`M = 1`) Gauss–Legendre rule
  with weights `1 / 2` and nodes `± 1 / √3`.
- `Papers.arxiv_2401_03147.weightMatrix`, `diagInvMatrix`, `transportEigMatrix`,
  `transportEigenpair_balance`: discrete-ordinate quadrature rank-one scattering matrix `W` and
  velocity-scaled transport eigenmatrix `diag(v)⁻¹ ((σ_T - ε² σ_a) W - σ_T I)`.
- `Papers.arxiv_2401_03147.errata_unnormalized_gl1D_sum_weights_ne_one`,
  `errata_unnormalized_gl1D_second_moment_ne`: compiling `M = 1` counterexamples for the omitted
  `1/2` factor in the printed weight display of Appendix A.1.

## Source correspondence

- Section 2.1: `Quad1D`, `Quad1D.negIdx`, `Quad1D.posIdx`,
  `Quad1D.halfEquiv`.
- Section 2.2 & 2.3: `weightMatrix`, `diagInvMatrix`,
  `transportEigMatrix`, `transportEigenpair_balance`.
- Appendix A.1: `gaussLegendre1D`,
  `gaussLegendre1D_sum_weights`, `gaussLegendre1D_first_moment`, `gaussLegendre1D_second_moment`,
  `gaussLegendre1D_sum_pos_weights`, `gaussLegendre1D_sum_pos_second_moment`.

## Formalization Notes

- Appendix A.1 (`main.tex:1811`, `arXiv:2401.03147v1`): the displayed formula
  `\omega_m = 2 / ((1 - \mu_m^2)[P_{2M}'(\mu_m)]^2)` omits the factor `1/2` needed for unit total
  weight on `[-1, 1]`; at `M = 1` it yields total weight `2` and second moment `2/3` rather than
  `1` and `1/3`. Minor index typo `\mu_m = \mu_{-m}`
  (`main.tex:1814`) is also documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped Polynomial BigOperators Matrix
open Real Finset

/-! ### 1. 1D Discrete-Ordinate Quadrature Rules and Half-Range Index API -/

/-- A `2 * M`-point symmetric 1D discrete-ordinate quadrature rule on `(-1, 1)` whose first `M`
velocities are strictly negative and whose last `M` velocities are strictly positive. -/
@[ext]
structure Quad1D (M : ℕ) where
  /-- Discrete ordinate velocities `μ_m ∈ (-1, 1)`. -/
  mu : Fin (2 * M) → ℝ
  /-- Strictly positive quadrature weights `ω_m > 0`. -/
  omega : Fin (2 * M) → ℝ
  /-- Every discrete velocity lies strictly inside `(-1, 1)`. -/
  mu_mem_Ioo : ∀ m, mu m ∈ Set.Ioo (-1 : ℝ) 1
  /-- Strict positivity of every quadrature weight. -/
  omega_pos : ∀ m, 0 < omega m
  /-- Odd-symmetry ordering `μ_{2M - 1 - m} = -μ_m`. -/
  mu_symm : ∀ m : Fin (2 * M), mu m.rev = -mu m
  /-- Even-symmetry of weights `ω_{2M - 1 - m} = ω_m`. -/
  omega_symm : ∀ m : Fin (2 * M), omega m.rev = omega m
  /-- Sign ordering: the first `M` indices carry strictly negative velocities. -/
  mu_sign : ∀ m : Fin (2 * M), m.val < M → mu m < 0

namespace Quad1D

/-- Embed `i : Fin M` into the negative-velocity half `{0, ..., M - 1}` of `Fin (2 * M)`. -/
def negIdx {M : ℕ} (i : Fin M) : Fin (2 * M) :=
  ⟨i.val, by omega⟩

/-- Embed `i : Fin M` into the positive-velocity half `{M, ..., 2 * M - 1}` of `Fin (2 * M)`. -/
def posIdx {M : ℕ} (i : Fin M) : Fin (2 * M) :=
  ⟨M + i.val, by omega⟩

/-- Explicit `Fin` constructor formula for `negIdx`. -/
theorem negIdx_def {M : ℕ} (i : Fin M) : negIdx i = ⟨i.val, by omega⟩ := rfl

/-- Explicit `Fin` constructor formula for `posIdx`. -/
theorem posIdx_def {M : ℕ} (i : Fin M) : posIdx i = ⟨M + i.val, by omega⟩ := rfl

@[simp, grind =]
theorem negIdx_val {M : ℕ} (i : Fin M) : (negIdx i).val = i.val := rfl

@[simp, grind =]
theorem posIdx_val {M : ℕ} (i : Fin M) : (posIdx i).val = M + i.val := rfl

/-- Every `negIdx i` lies in the lower half `< M`. -/
theorem negIdx_lt {M : ℕ} (i : Fin M) : (negIdx i).val < M := i.isLt

/-- Every `posIdx i` lies in the upper half `≥ M`. -/
theorem le_posIdx {M : ℕ} (i : Fin M) : M ≤ (posIdx i).val := Nat.le_add_right M i.val

/-- Recover `m : Fin (2 * M)` as `negIdx` when `m.val < M`. -/
theorem negIdx_of_lt {M : ℕ} {m : Fin (2 * M)} (hm : m.val < M) :
    negIdx ⟨m.val, hm⟩ = m := by
  ext
  rfl

/-- Recover `m : Fin (2 * M)` as `posIdx` when `¬ m.val < M`. -/
theorem posIdx_of_not_lt {M : ℕ} {m : Fin (2 * M)} (hm : ¬ m.val < M) :
    posIdx ⟨m.val - M, by omega⟩ = m := by
  ext
  simp only [posIdx_val]
  omega

@[simp]
theorem negIdx_inj {M : ℕ} {i j : Fin M} : negIdx i = negIdx j ↔ i = j := by
  constructor
  · intro h
    ext
    simpa only [negIdx_val] using congrArg Fin.val h
  · rintro rfl
    rfl

@[simp]
theorem posIdx_inj {M : ℕ} {i j : Fin M} : posIdx i = posIdx j ↔ i = j := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [posIdx_val] at hv
    ext
    omega
  · rintro rfl
    rfl

/-- Indices in the negative and positive velocity halves are always distinct. -/
@[simp]
theorem negIdx_ne_posIdx {M : ℕ} (i j : Fin M) : negIdx i ≠ posIdx j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [negIdx_val, posIdx_val] at hv
  omega

/-- Indices in the positive and negative velocity halves are always distinct. -/
@[simp]
theorem posIdx_ne_negIdx {M : ℕ} (i j : Fin M) : posIdx i ≠ negIdx j :=
  (negIdx_ne_posIdx j i).symm

@[simp]
theorem rev_negIdx {M : ℕ} (i : Fin M) : (negIdx i).rev = posIdx i.rev := by
  ext
  simp only [Fin.val_rev, negIdx_val, posIdx_val]
  omega

@[simp]
theorem rev_posIdx {M : ℕ} (i : Fin M) : (posIdx i).rev = negIdx i.rev := by
  ext
  simp only [Fin.val_rev, posIdx_val, negIdx_val]
  omega

/-- All first-half velocities of a `Quad1D` rule are strictly negative. -/
theorem mu_negIdx_neg {M : ℕ} (Q : Quad1D M) (i : Fin M) : Q.mu (negIdx i) < 0 :=
  Q.mu_sign (negIdx i) i.isLt

/-- All second-half velocities of a `Quad1D` rule are strictly positive by reflection symmetry. -/
theorem mu_posIdx_pos {M : ℕ} (Q : Quad1D M) (i : Fin M) : 0 < Q.mu (posIdx i) := by
  have hrev : (negIdx i.rev).rev = posIdx i := by simp
  rw [← hrev, Q.mu_symm]
  exact neg_pos.mpr (Q.mu_negIdx_neg i.rev)

/-- Every discrete velocity in a `Quad1D` rule is nonzero. -/
theorem mu_ne_zero {M : ℕ} (Q : Quad1D M) (m : Fin (2 * M)) : Q.mu m ≠ 0 := by
  by_cases hm : m.val < M
  · exact (Q.mu_sign m hm).ne
  · rw [← posIdx_of_not_lt hm]
    exact (Q.mu_posIdx_pos ⟨m.val - M, by omega⟩).ne'

/-- Equivalence splitting `Fin (2 * M)` into `Fin M ⊕ Fin M` (negative vs positive halves). -/
def halfEquiv (M : ℕ) : Fin M ⊕ Fin M ≃ Fin (2 * M) where
  toFun
    | Sum.inl i => negIdx i
    | Sum.inr i => posIdx i
  invFun m :=
    if hm : m.val < M then Sum.inl ⟨m.val, hm⟩ else Sum.inr ⟨m.val - M, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr i =>
      have hn : ¬ M + i.val < M := by omega
      simp [hn]
  right_inv m := by
    by_cases hm : m.val < M
    · simp [hm, negIdx_of_lt]
    · simp [hm, posIdx_of_not_lt]

@[simp, grind =]
theorem halfEquiv_inl {M : ℕ} (i : Fin M) : halfEquiv M (Sum.inl i) = negIdx i := rfl

@[simp, grind =]
theorem halfEquiv_inr {M : ℕ} (i : Fin M) : halfEquiv M (Sum.inr i) = posIdx i := rfl

@[simp]
theorem halfEquiv_symm_negIdx {M : ℕ} (i : Fin M) :
    (halfEquiv M).symm (negIdx i) = Sum.inl i :=
  (halfEquiv M).symm_apply_apply (Sum.inl i)

@[simp]
theorem halfEquiv_symm_posIdx {M : ℕ} (i : Fin M) :
    (halfEquiv M).symm (posIdx i) = Sum.inr i :=
  (halfEquiv M).symm_apply_apply (Sum.inr i)

/-- Partition a sum over `Fin (2 * M)` into sums over `negIdx` and `posIdx`. -/
theorem sum_half_split {α : Type*} [AddCommMonoid α] (M : ℕ) (f : Fin (2 * M) → α) :
    (∑ m : Fin (2 * M), f m) =
      (∑ i : Fin M, f (negIdx i)) + ∑ i : Fin M, f (posIdx i) := by
  rw [← Fintype.sum_equiv (halfEquiv M) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp only [halfEquiv_inl, halfEquiv_inr]

end Quad1D

/-! ### 2. Canonical 1D Symmetric Gauss–Legendre Quadrature -/

private theorem shiftedLegendre_reflection_nodes {M : ℕ} (hM : 1 ≤ M) :
    (fun j : Fin (2 * M) ↦
      1 - Quadrature.gaussLegendreUnitNodes (2 * M - 1) (j.rev.cast (by omega))) =
      fun j : Fin (2 * M) ↦
        Quadrature.gaussLegendreUnitNodes (2 * M - 1) (j.cast (by omega)) := by
  have hcard : 2 * M = 2 * M - 1 + 1 := by omega
  let ξ := Quadrature.gaussLegendreUnitNodes (2 * M - 1)
  let f : Fin (2 * M - 1 + 1) → ℝ :=
    fun j ↦ 1 - ξ (((j.cast hcard.symm).rev).cast hcard)
  have hmono : StrictMono f := by
    intro a b hab
    have hrev : (((b.cast hcard.symm).rev).cast hcard) <
        (((a.cast hcard.symm).rev).cast hcard) := by
      simp only [Fin.lt_def, Fin.val_cast, Fin.val_rev]
      omega
    have hlt := Quadrature.strictMono_gaussLegendreUnitNodes (2 * M - 1) hrev
    dsimp only [f]
    linarith
  have hroot : ∀ j : Fin (2 * M - 1 + 1),
      (Quadrature.shiftedLegendreReal (2 * M - 1 + 1)).eval (f j) = 0 := by
    intro j
    have hsym := Polynomial.shiftedLegendre_eval_symm (2 * M - 1 + 1) (R := ℝ) (f j)
    have h1 : 1 - f j = ξ (((j.cast hcard.symm).rev).cast hcard) := by
      dsimp only [f]; ring
    rw [h1] at hsym
    have hrootj := Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes (2 * M - 1)
      (((j.cast hcard.symm).rev).cast hcard)
    have hcast : ∀ x : ℝ, (Quadrature.shiftedLegendreReal (2 * M - 1 + 1)).eval x =
        Polynomial.aeval x (Polynomial.shiftedLegendre (2 * M - 1 + 1)) := fun x ↦ by
      rw [Quadrature.shiftedLegendreReal_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        Subsingleton.elim (Int.castRingHom ℝ) (algebraMap ℤ ℝ)]
    rw [hcast]
    rw [hcast] at hrootj
    have hrootj' : Polynomial.aeval (ξ (((j.cast hcard.symm).rev).cast hcard))
        (Polynomial.shiftedLegendre (2 * M - 1 + 1)) = 0 := by
      simpa [ξ] using hrootj
    rw [hsym, hrootj', mul_zero]
  have heq := Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hroot
  ext m
  have hm := congrFun heq (m.cast hcard)
  have hrev : (((m.cast hcard).cast hcard.symm).rev).cast hcard = m.rev.cast hcard := by
    ext; simp
  dsimp only [f, ξ] at hm
  rw [hrev] at hm
  exact hm

private theorem gaussLegendreUnitNodes_symm {M : ℕ} (hM : 1 ≤ M) (m : Fin (2 * M)) :
    1 - Quadrature.gaussLegendreUnitNodes (2 * M - 1) (m.rev.cast (by omega)) =
      Quadrature.gaussLegendreUnitNodes (2 * M - 1) (m.cast (by omega)) :=
  congrFun (shiftedLegendre_reflection_nodes hM) m

/-- Reflection symmetry of weights of the `(2 * M)`-point Gauss–Legendre rule on `[0, 1]`. -/
theorem gaussLegendreUnitRule_weight_symm {M : ℕ} (hM : 1 ≤ M) (m : Fin (2 * M)) :
    (Quadrature.gaussLegendreUnitRule (2 * M - 1)).weights (m.rev.cast (by omega)) =
      (Quadrature.gaussLegendreUnitRule (2 * M - 1)).weights (m.cast (by omega)) := by
  have hcard : 2 * M = 2 * M - 1 + 1 := by omega
  let Q := Quadrature.gaussLegendreUnitRule (2 * M - 1)
  let σ : Equiv.Perm (Fin (2 * M - 1 + 1)) :=
    { toFun := fun j ↦ ((j.cast hcard.symm).rev).cast hcard
      invFun := fun j ↦ ((j.cast hcard.symm).rev).cast hcard
      left_inv := fun j ↦ by ext; simp
      right_inv := fun j ↦ by ext; simp }
  let Q' : Quadrature.UnitRule (2 * M - 1 + 1) :=
    ⟨Q.nodes, fun j ↦ Q.weights (σ j)⟩
  have hnodes_symm : ∀ j : Fin (2 * M - 1 + 1), 1 - Q.nodes (σ j) = Q.nodes j := fun j ↦ by
    simpa [Q, σ] using gaussLegendreUnitNodes_symm hM (j.cast hcard.symm)
  have hQ'_exact : Q'.IsExactOfDegree (2 * M - 1) := by
    intro p hp
    let q : ℝ[X] := p.comp (1 - Polynomial.X)
    have h1X : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hq_deg : q.natDegree ≤ 2 * (2 * M - 1) + 1 :=
      (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ h1X)).trans (by omega)
    have hQ_exact := Quadrature.isExactOfDegree_gaussLegendreUnitRule (2 * M - 1) q hq_deg
    have hq_eval : ∀ x : ℝ, q.eval x = p.eval (1 - x) := fun x ↦ by
      simp [q, Polynomial.eval_comp]
    have hsum : Q'.eval (fun t ↦ p.eval t) = Q.eval (fun t ↦ q.eval t) := by
      simp only [Quadrature.UnitRule.eval_apply, Q', smul_eq_mul, hq_eval]
      have hcongr : (∑ j : Fin (2 * M - 1 + 1), Q.weights (σ j) * p.eval (Q.nodes j)) =
          ∑ j : Fin (2 * M - 1 + 1), Q.weights (σ j) * p.eval (1 - Q.nodes (σ j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hnodes_symm j]
      rw [hcongr]
      exact Equiv.sum_comp σ fun j ↦ Q.weights j * p.eval (1 - Q.nodes j)
    have hint : ∫ t in (0 : ℝ)..1, q.eval t = ∫ t in (0 : ℝ)..1, p.eval t := by
      simp_rw [hq_eval]
      simpa using intervalIntegral.integral_comp_sub_left (f := fun t ↦ p.eval t)
        (a := (0 : ℝ)) (b := 1) 1
    rw [hsum, hQ_exact, hint]
  have hEq : Q' = Q := Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
    (Quadrature.injective_gaussLegendreUnitNodes (2 * M - 1)) hQ'_exact
  have hw := congrFun (congrArg Quadrature.UnitRule.weights hEq) (m.cast hcard)
  have hσ : σ (m.cast hcard) = m.rev.cast hcard := by ext; simp [σ]
  rw [← hσ]
  exact hw

/-- The canonical `2 * M`-point symmetric Gauss–Legendre discrete-ordinate rule on `(-1, 1)`
(`1 ≤ M`), normalized to unit total weight via `μ_m = 2 ξ_m - 1` and `ω_m = w_m`. -/
noncomputable def gaussLegendre1D {M : ℕ} (hM : 1 ≤ M) : Quad1D M where
  mu m := 2 * Quadrature.gaussLegendreUnitNodes (2 * M - 1) (m.cast (by omega)) - 1
  omega m := (Quadrature.gaussLegendreUnitRule (2 * M - 1)).weights (m.cast (by omega))
  mu_mem_Ioo m := by
    have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo (2 * M - 1) (m.cast (by omega))
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  omega_pos m := Quadrature.isPositive_gaussLegendreUnitRule (2 * M - 1) (m.cast (by omega))
  mu_symm m := by
    have h := gaussLegendreUnitNodes_symm hM m
    linarith
  omega_symm m := gaussLegendreUnitRule_weight_symm hM m
  mu_sign m hm := by
    have hcard : 2 * M = 2 * M - 1 + 1 := by omega
    have hpos : Quadrature.gaussLegendreUnitNodes (2 * M - 1) (m.cast hcard) < 1 / 2 := by
      have hsym := gaussLegendreUnitNodes_symm hM m
      have hlt : m.cast hcard < m.rev.cast hcard := by
        simp only [Fin.lt_def, Fin.val_cast, Fin.val_rev]
        omega
      have hmono := Quadrature.strictMono_gaussLegendreUnitNodes (2 * M - 1) hlt
      linarith
    linarith

@[simp, grind =]
theorem gaussLegendre1D_mu {M : ℕ} (hM : 1 ≤ M) (m : Fin (2 * M)) :
    (gaussLegendre1D hM).mu m =
      2 * Quadrature.gaussLegendreUnitNodes (2 * M - 1) (m.cast (by omega)) - 1 := rfl

@[simp, grind =]
theorem gaussLegendre1D_omega {M : ℕ} (hM : 1 ≤ M) (m : Fin (2 * M)) :
    (gaussLegendre1D hM).omega m =
      (Quadrature.gaussLegendreUnitRule (2 * M - 1)).weights (m.cast (by omega)) := rfl

/-- Strict monotonicity `-1 < μ_0 < ... < μ_{2M - 1} < 1` of the Gauss–Legendre velocities. -/
theorem gaussLegendre1D_strictMono {M : ℕ} (hM : 1 ≤ M) :
    StrictMono (gaussLegendre1D hM).mu := by
  intro i j hij
  have hmono := Quadrature.strictMono_gaussLegendreUnitNodes (2 * M - 1)
    (show i.cast (by omega) < j.cast (by omega) from hij)
  rw [gaussLegendre1D_mu, gaussLegendre1D_mu]
  linarith

/-- Polynomial exactness on `[-1, 1]` for the normalized `2 * M`-point Gauss–Legendre rule:
for every polynomial `p` of degree at most `4 * M - 1`,
`∑ k, ω_k p(μ_k) = (1 / 2) ∫_{-1}^1 p(μ) dμ`. -/
theorem gaussLegendre1D_eval_poly {M : ℕ} (hM : 1 ≤ M) (p : ℝ[X])
    (hp : p.natDegree ≤ 4 * M - 1) :
    ∑ k : Fin (2 * M), (gaussLegendre1D hM).omega k * p.eval ((gaussLegendre1D hM).mu k) =
      (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, p.eval μ := by
  let Q := Quadrature.gaussLegendreUnitRule (2 * M - 1)
  have hdeg : p.natDegree ≤ 2 * (2 * M - 1) + 1 := by omega
  have heval := (Quadrature.isExactOfDegree_gaussLegendreUnitRule (2 * M - 1)).evalInterval_poly
    (-1 : ℝ) 2 hdeg
  have hcard : 2 * M = 2 * M - 1 + 1 := by omega
  have hsum : Q.evalInterval (-1 : ℝ) 2 (fun t ↦ p.eval t) =
      2 * ∑ k : Fin (2 * M), (gaussLegendre1D hM).omega k *
        p.eval ((gaussLegendre1D hM).mu k) := by
    rw [Quadrature.UnitRule.evalInterval_apply]
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Fin.castOrderIso hcard).symm.toEquiv _ _ fun j ↦ ?_
    have hnod : -1 + 2 * Q.nodes j =
        (gaussLegendre1D hM).mu ((Fin.castOrderIso hcard).symm.toEquiv j) := by
      rw [gaussLegendre1D_mu]
      have hj : (((Fin.castOrderIso hcard).symm.toEquiv j).cast (by omega) :
          Fin (2 * M - 1 + 1)) = j := by
        ext; simp
      rw [hj]
      dsimp only [Q, Quadrature.gaussLegendreUnitRule_nodes]
      ring
    have hw : Q.weights j =
        (gaussLegendre1D hM).omega ((Fin.castOrderIso hcard).symm.toEquiv j) := by
      rw [gaussLegendre1D_omega]
      have hj : (((Fin.castOrderIso hcard).symm.toEquiv j).cast (by omega) :
          Fin (2 * M - 1 + 1)) = j := by
        ext; simp
      rw [hj]
    rw [hnod, hw]
  rw [hsum] at heval
  have h2 : (-1 : ℝ) + 2 = 1 := by norm_num
  rw [h2] at heval
  linarith

/-- Total weight normalization `∑ k, ω_k = 1` of the `2 * M`-point Gauss–Legendre rule. -/
theorem gaussLegendre1D_sum_weights {M : ℕ} (hM : 1 ≤ M) :
    ∑ k : Fin (2 * M), (gaussLegendre1D hM).omega k = 1 := by
  have h := gaussLegendre1D_eval_poly hM 1 (by simp)
  simpa using h.trans (by norm_num)

/-- Vanishing first moment `∑ k, ω_k μ_k = 0` of the `2 * M`-point Gauss–Legendre rule. -/
theorem gaussLegendre1D_first_moment {M : ℕ} (hM : 1 ≤ M) :
    ∑ k : Fin (2 * M), (gaussLegendre1D hM).omega k * (gaussLegendre1D hM).mu k = 0 := by
  have h := gaussLegendre1D_eval_poly hM Polynomial.X (by simp; omega)
  have hint : ∫ μ in (-1 : ℝ)..1, μ = 0 := by
    rw [integral_id]; norm_num
  simpa [hint] using h

/-- Normalized second moment `∑ k, ω_k μ_k^2 = 1 / 3` of the `2 * M`-point Gauss–Legendre rule. -/
theorem gaussLegendre1D_second_moment {M : ℕ} (hM : 1 ≤ M) :
    ∑ k : Fin (2 * M), (gaussLegendre1D hM).omega k * (gaussLegendre1D hM).mu k ^ 2 = 1 / 3 := by
  have h := gaussLegendre1D_eval_poly hM (Polynomial.X ^ 2) (by simp; omega)
  have hint : ∫ μ in (-1 : ℝ)..1, μ ^ 2 = 2 / 3 := by
    rw [integral_pow]; norm_num
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [h, hint]
  norm_num

/-- Positive-half weight sum `∑ n, ω_{N + n} = 1 / 2` for the `2 * N`-point Gauss–Legendre rule. -/
theorem gaussLegendre1D_sum_pos_weights {N : ℕ} (hN : 1 ≤ N) :
    ∑ n : Fin N, (gaussLegendre1D hN).omega (Quad1D.posIdx n) = 1 / 2 := by
  have h1 := gaussLegendre1D_sum_weights hN
  rw [Quad1D.sum_half_split] at h1
  have hsym : ∑ i : Fin N, (gaussLegendre1D hN).omega (Quad1D.negIdx i) =
      ∑ i : Fin N, (gaussLegendre1D hN).omega (Quad1D.posIdx i) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    have hrev : (Quad1D.negIdx i).rev = Quad1D.posIdx (Fin.revPerm i) := Quad1D.rev_negIdx i
    rw [← hrev, (gaussLegendre1D hN).omega_symm]
  linarith

/-- Positive-half second moment `∑ n, ω_{N + n} μ_{N + n}^2 = 1 / 6` for the `2 * N`-point
Gauss–Legendre rule. -/
theorem gaussLegendre1D_sum_pos_second_moment {N : ℕ} (hN : 1 ≤ N) :
    ∑ n : Fin N,
      (gaussLegendre1D hN).omega (Quad1D.posIdx n) *
        (gaussLegendre1D hN).mu (Quad1D.posIdx n) ^ 2 = 1 / 6 := by
  have h2 := gaussLegendre1D_second_moment hN
  rw [Quad1D.sum_half_split] at h2
  have hsym : ∑ i : Fin N, (gaussLegendre1D hN).omega (Quad1D.negIdx i) *
        (gaussLegendre1D hN).mu (Quad1D.negIdx i) ^ 2 =
      ∑ i : Fin N, (gaussLegendre1D hN).omega (Quad1D.posIdx i) *
        (gaussLegendre1D hN).mu (Quad1D.posIdx i) ^ 2 := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    have hrev : (Quad1D.negIdx i).rev = Quad1D.posIdx (Fin.revPerm i) := Quad1D.rev_negIdx i
    rw [← hrev, (gaussLegendre1D hN).omega_symm, (gaussLegendre1D hN).mu_symm, neg_sq]
  linarith

/-- Explicit weight evaluation `ω_m = 1 / 2` for the two-point (`M = 1`) Gauss–Legendre rule. -/
theorem gaussLegendre1D_one_omega (m : Fin 2) :
    (gaussLegendre1D (M := 1) le_rfl).omega m = 1 / 2 := by
  have hsum :
      (gaussLegendre1D (M := 1) le_rfl).omega 0 +
        (gaussLegendre1D (M := 1) le_rfl).omega 1 = 1 := by
    simpa [Fin.sum_univ_two] using gaussLegendre1D_sum_weights (M := 1) le_rfl
  have hsym :
      (gaussLegendre1D (M := 1) le_rfl).omega 1 =
        (gaussLegendre1D (M := 1) le_rfl).omega 0 := by
    simpa using (gaussLegendre1D (M := 1) le_rfl).omega_symm 0
  fin_cases m
  · change (gaussLegendre1D (M := 1) le_rfl).omega 0 = 1 / 2
    linarith
  · change (gaussLegendre1D (M := 1) le_rfl).omega 1 = 1 / 2
    linarith

/-- Explicit positive node `μ_1 = 1 / √3` for the two-point (`M = 1`) Gauss–Legendre rule. -/
theorem gaussLegendre1D_one_mu_one :
    (gaussLegendre1D (M := 1) le_rfl).mu 1 = 1 / Real.sqrt 3 := by
  let Q := gaussLegendre1D (M := 1) le_rfl
  have hsym : Q.mu 0 = -Q.mu 1 := by
    simpa [Q] using Q.mu_symm 1
  have hmom : Q.omega 0 * Q.mu 0 ^ 2 + Q.omega 1 * Q.mu 1 ^ 2 = 1 / 3 := by
    simpa [Q, Fin.sum_univ_two] using gaussLegendre1D_second_moment (M := 1) le_rfl
  have hw0 : Q.omega 0 = 1 / 2 := gaussLegendre1D_one_omega 0
  have hw1 : Q.omega 1 = 1 / 2 := gaussLegendre1D_one_omega 1
  have hsq1 : Q.mu 1 ^ 2 = 1 / 3 := by
    rw [hw0, hw1, hsym, neg_sq] at hmom
    linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, hsq3]
  have hpos1 : 0 < Q.mu 1 := by
    have hp : (1 : Fin 2) = Quad1D.posIdx (0 : Fin 1) := by ext; simp
    rw [hp]
    exact Q.mu_posIdx_pos 0
  have hpos2 : 0 < (1 / Real.sqrt 3 : ℝ) := by positivity
  have hprod : (Q.mu 1 - 1 / Real.sqrt 3) * (Q.mu 1 + 1 / Real.sqrt 3) = 0 := by
    nlinarith [hsq1, hsq2]
  rcases mul_eq_zero.mp hprod with hsub | hadd
  · linarith
  · linarith

/-- Explicit negative node `μ_0 = -1 / √3` for the two-point (`M = 1`) Gauss–Legendre rule. -/
theorem gaussLegendre1D_one_mu_zero :
    (gaussLegendre1D (M := 1) le_rfl).mu 0 = -(1 / Real.sqrt 3) := by
  have hsym : (gaussLegendre1D (M := 1) le_rfl).mu 0 =
      -(gaussLegendre1D (M := 1) le_rfl).mu 1 := by
    simpa using (gaussLegendre1D (M := 1) le_rfl).mu_symm 1
  rw [hsym, gaussLegendre1D_one_mu_one]

/-! ### 3. Unnormalized Two-Point Gauss–Legendre Weight Witnesses -/

/-- At `M = 1`, `P₂(x) = (3x² - 1)/2` has roots `± 1/√3` with `P₂'(± 1/√3) = ± √3`, so the
unnormalized Gauss–Legendre weight formula `ω_m = 2 / ((1 - μ_m²)[P₂'(μ_m)]²)` on `[-1, 1]`
evaluates to `1` at both nodes and sums to `2 ≠ 1`. -/
theorem errata_unnormalized_gl1D_sum_weights_ne_one :
    let P2 : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 3 * Polynomial.X ^ 2 - 1)
    let μ : Fin 2 → ℝ := ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3]
    let ω_unnorm : Fin 2 → ℝ := fun m ↦ 2 / ((1 - μ m ^ 2) * P2.derivative.eval (μ m) ^ 2)
    (∀ m, P2.eval (μ m) = 0) ∧
      (∀ m, ω_unnorm m = 1) ∧
      (∑ m : Fin 2, ω_unnorm m) ≠ 1 := by
  intro P2 μ ω_unnorm
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (3 * (Real.sqrt 3)⁻¹) ^ 2 = 3 := by rw [mul_pow, inv_pow, hsq]; norm_num
  have hderiv : P2.derivative = Polynomial.C 3 * Polynomial.X := by
    simp only [P2, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X_pow, Polynomial.derivative_one, zero_mul, zero_add, sub_zero]
    ext k; rcases k with _ | _ | k <;> simp; norm_num
  have hroot : ∀ m : Fin 2, P2.eval (μ m) = 0 := fun m ↦ by
    fin_cases m <;>
      simp only [P2, μ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, hsq]
  have hw : ∀ m : Fin 2, ω_unnorm m = 1 := fun m ↦ by
    fin_cases m
    · simp only [ω_unnorm, μ, hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      norm_num [Matrix.cons_val_zero, hsq, mul_neg, neg_sq, h3]
    · simp only [ω_unnorm, μ, hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      norm_num [Matrix.cons_val_one, hsq, h3]
  refine ⟨hroot, hw, ?_⟩
  rw [Fin.sum_univ_two, hw 0, hw 1]
  norm_num

/-- At `M = 1`, the unnormalized two-point Gauss–Legendre weights
`ω_m = 2 / ((1 - μ_m²)[P₂'(μ_m)]²)` yield second moment `∑ ω_m μ_m² = 2/3 ≠ 1/3`. -/
theorem errata_unnormalized_gl1D_second_moment_ne :
    let P2 : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 3 * Polynomial.X ^ 2 - 1)
    let μ : Fin 2 → ℝ := ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3]
    let ω_unnorm : Fin 2 → ℝ := fun m ↦ 2 / ((1 - μ m ^ 2) * P2.derivative.eval (μ m) ^ 2)
    (∑ m : Fin 2, ω_unnorm m * μ m ^ 2) ≠ 1 / 3 := by
  intro P2 μ ω_unnorm
  obtain ⟨_, hw, _⟩ := errata_unnormalized_gl1D_sum_weights_ne_one
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_two]
  have h0 : ω_unnorm 0 = 1 := hw 0
  have h1 : ω_unnorm 1 = 1 := hw 1
  rw [h0, h1]
  norm_num [μ, Matrix.cons_val_zero, Matrix.cons_val_one, hsq]

/-! ### 4. Discrete-Ordinate Quadrature Coupling and Transport Eigenmatrices -/

/-- The rank-one quadrature scattering matrix `W` whose rows are all equal to `ω`. -/
def weightMatrix {n : ℕ} (ω : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ ω j

/-- Unfolding formula for `weightMatrix`. -/
theorem weightMatrix_def {n : ℕ} (ω : Fin n → ℝ) :
    weightMatrix ω = Matrix.of fun _ j ↦ ω j := rfl

@[simp, grind =]
theorem weightMatrix_apply {n : ℕ} (ω : Fin n → ℝ) (i j : Fin n) :
    weightMatrix ω i j = ω j := rfl

/-- Multiplying `v` by `weightMatrix ω` yields the constant vector `∑ k, ω k * v k`. -/
@[simp]
theorem weightMatrix_mulVec {n : ℕ} (ω v : Fin n → ℝ) (m : Fin n) :
    (weightMatrix ω *ᵥ v) m = ∑ k : Fin n, ω k * v k := by
  simp [weightMatrix, Matrix.mulVec, dotProduct]

/-- Diagonal inverse-velocity scaling matrix `diag(v)⁻¹` for discrete ordinates `v`. -/
noncomputable def diagInvMatrix {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun m ↦ (v m)⁻¹

/-- Unfolding formula for `diagInvMatrix`. -/
theorem diagInvMatrix_def {n : ℕ} (v : Fin n → ℝ) :
    diagInvMatrix v = Matrix.diagonal fun m ↦ (v m)⁻¹ := rfl

@[simp, grind =]
theorem diagInvMatrix_apply {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    diagInvMatrix v i j = if i = j then (v i)⁻¹ else 0 :=
  Matrix.diagonal_apply (fun m ↦ (v m)⁻¹) i j

/-- Velocity-scaled discrete-ordinate transport eigenmatrix
`diag(v)⁻¹ * ((σ_T - ε² σ_a) W - σ_T I)`. -/
noncomputable def transportEigMatrix {n : ℕ} (v ω : Fin n → ℝ) (σT σa ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagInvMatrix v * ((σT - ε ^ 2 * σa) • weightMatrix ω - σT • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Unfolding formula for `transportEigMatrix`. -/
theorem transportEigMatrix_def {n : ℕ} (v ω : Fin n → ℝ) (σT σa ε : ℝ) :
    transportEigMatrix v ω σT σa ε =
      diagInvMatrix v *
        ((σT - ε ^ 2 * σa) • weightMatrix ω - σT • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  rfl

/-- Entrywise expansion of `(transportEigMatrix v ω σT σa ε) *ᵥ ξ`. -/
theorem transportEigMatrix_mulVec_apply {n : ℕ} (v ω ξ : Fin n → ℝ)
    (σT σa ε : ℝ) (m : Fin n) :
    (transportEigMatrix v ω σT σa ε *ᵥ ξ) m =
      (v m)⁻¹ * ((σT - ε ^ 2 * σa) * (∑ k : Fin n, ω k * ξ k) - σT * ξ m) := by
  rw [transportEigMatrix, ← Matrix.mulVec_mulVec]
  simp only [diagInvMatrix, Matrix.mulVec_diagonal, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weightMatrix_mulVec]

/-- Eigenpair relation `transportEigMatrix v ω σT σa ε *ᵥ ξ = lam • ξ` rewritten as the
discrete-ordinate transport balance `v_m (lam / ε) ξ_m + (σ_T / ε) ξ_m =
(σ_T / ε - ε σ_a) ∑ ω_k ξ_k`. -/
theorem transportEigenpair_balance {n : ℕ} {v ω ξ : Fin n → ℝ}
    {σT σa ε lam : ℝ} (hε : ε ≠ 0) (hv : ∀ m, v m ≠ 0)
    (heig : transportEigMatrix v ω σT σa ε *ᵥ ξ = lam • ξ) (m : Fin n) :
    v m * (lam / ε) * ξ m + (σT / ε) * ξ m =
      (σT / ε - ε * σa) * ∑ k : Fin n, ω k * ξ k := by
  have hm := congrFun heig m
  rw [transportEigMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hm
  have hvm := hv m
  have hmul : (σT - ε ^ 2 * σa) * (∑ k : Fin n, ω k * ξ k) - σT * ξ m = v m * (lam * ξ m) := by
    calc (σT - ε ^ 2 * σa) * (∑ k : Fin n, ω k * ξ k) - σT * ξ m
        = v m * ((v m)⁻¹ * ((σT - ε ^ 2 * σa) * (∑ k : Fin n, ω k * ξ k) - σT * ξ m)) := by
            field_simp [hvm]
      _ = v m * (lam * ξ m) := by rw [hm]
  have hdiv : ((σT - ε ^ 2 * σa) * (∑ k : Fin n, ω k * ξ k) - σT * ξ m) / ε =
      (v m * (lam * ξ m)) / ε := congrArg (· / ε) hmul
  calc v m * (lam / ε) * ξ m + (σT / ε) * ξ m
      = (v m * (lam * ξ m)) / ε + (σT / ε) * ξ m := by ring
    _ = ((σT - ε ^ 2 * σa) * (∑ k : Fin n, ω k * ξ k) - σT * ξ m) / ε + (σT / ε) * ξ m := by
        rw [hdiv]
    _ = (σT / ε - ε * σa) * ∑ k : Fin n, ω k * ξ k := by
        field_simp [hε]
        ring

end Papers.arxiv_2401_03147
