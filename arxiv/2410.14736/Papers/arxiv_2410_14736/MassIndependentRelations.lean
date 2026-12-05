module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics II. N-Body Central Configurations", arXiv:2410.14736 (v1),
   https://arxiv.org/abs/2410.14736v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14736.PairSpace
public import PaperLib.Dynamics.NBody.WintnerConley

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Mass-Independent Relations for Non-Collinear Central Configurations

Formalizes Section 6 (`\label{sec:massindep}`, lines 601–729) of Alon Drory,
*Pair Space in Classical Mechanics II. N-Body Central Configurations* (`arXiv:2410.14736v1`):

- **Pair quantities and matrix $\Gamma^j$**: `mutualInvCubeDiff` ($A_{ikj}$),
  `pairCross` ($\bm{Q}_{ijk}$) with skew-symmetry and cyclic symmetry
  (`pairCross_swap_left`, `pairCross_swap_right`, `pairCross_cyclic`), `projectedPairCross`
  ($\overline{Q}_{ikj}$), and
  `gammaMatrix` ($\Gamma^j_{\alpha\beta}$).
- **Mass-elimination equations and vanishing determinant**:
  `shortcceq_vector_eq_zero_of_isCentralConfig`,
  `cceq_vector_eq_zero_of_isCentralConfig`,
  `cceq_scalar_eq_zero_of_isCentralConfig`,
  `gammaMatrix_mulVec_eq_zero_of_isCentralConfig`, and
  `det_gammaMatrix_eq_zero_of_isCentralConfig`.
- **Hyperplane avoidance**: `exists_inner_ne_zero_of_ne_zero` via the polynomial moment curve
  $t \mapsto (1, t, t^2)$.
- **$N = 3$ Lagrange equilateral recovery**: `det_gammaMatrix_fin_three_zero_of_realizable`,
  `det_gammaMatrix_fin_three_one_of_realizable`, `det_gammaMatrix_fin_three_two_of_realizable`, and
  `lagrange_equilateral_of_noncollinear_isCentralConfig_fin_three`.
- **$N = 4$ Dziobek relations and determinant factorizations**: `dziobekRel₀`–`dziobekRel₃`
  (`\label{dziobek:a}`–`\label{dziobek:d}`), `det_gammaMatrix_zero_eq`–`det_gammaMatrix_three_eq`,
  `pairCross_ne_zero_of_not_collinear_isCentralConfig_fin_four`,
  `dziobek_relations_of_isCentralConfig`, and algebraic equivalence
  `dziobek_relations_algebraic_equivalence`.
- **Source discrepancies and witnesses**: `erratum_gamma3_vs_gamma2_counterexample` (line 708 writes
  $\Gamma^3$ instead of $\Gamma^2$), `dziobek_relations_algebraic_equivalence` (line 726 claims
  Eqs. (719), (721), (722) give three additional independent relations beyond Eq. (720)),
  `exists_noncollinear_isCentralConfig_dziobek_fin_four` (regular tetrahedron), and
  `exists_dziobek_not_isCentralConfig_fin_four` (square with unequal masses).

## Source correspondence

From `main.tex` (`arXiv:2410.14736v1`), Section 6:
- `\label{AQ:a}`–`\label{AQ:b}`: `mutualInvCubeDiff`, `pairCross`.
- `\label{shortcceq}`, `\label{cceqfin}`:
  `shortcceq_vector_eq_zero_of_isCentralConfig`, `pairCross_swap_left`, `pairCross_swap_right`,
  `pairCross_cyclic`, `cceq_vector_eq_zero_of_isCentralConfig`.
- `\label{cceqscalar}`, `\label{detgamma}`:
  `projectedPairCross`, `cceq_scalar_eq_zero_of_isCentralConfig`, `gammaMatrix`,
  `gammaMatrix_mulVec_eq_zero_of_isCentralConfig`, `det_gammaMatrix_eq_zero_of_isCentralConfig`.
- $N = 3$ Lagrange equilateral recovery:
  `lagrange_equilateral_of_noncollinear_isCentralConfig_fin_three`.
- $N = 4$ determinant factorizations and Dziobek relations `\label{dziobek}`:
  `det_gammaMatrix_one_eq` (repaired $\Gamma^2$), `dziobekRel₀`–`dziobekRel₃`,
  `dziobek_relations_of_isCentralConfig`, `dziobek_relations_algebraic_equivalence`.

## Formalization Notes

- **Erratum 2 (line 708)**: `main.tex` writes $\det(\Gamma^3_{\alpha\beta})$ instead of
  $\det(\Gamma^2_{\alpha\beta})$ on the left-hand side of the factorization formula; see
  `erratum_gamma3_vs_gamma2_counterexample` and `det_gammaMatrix_one_eq`.
- **Erratum 3 (line 726)**: `main.tex` claims Eqs. (719), (721), and (722) yield three new
  independent conditions beyond Eq. (720), whereas for any symmetric distance family
  $\|q_{ab}\| = \|q_{ba}\|$, `dziobekRel₀ q = dziobekRel₁ q`, `dziobekRel₂ q = -dziobekRel₁ q`,
  and `dziobekRel₃ q = dziobekRel₁ q`; see `dziobek_relations_algebraic_equivalence`.
-/

public section

namespace Papers.arxiv_2410_14736

open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### Mutual inverse-cube differences, pair cross products, and $\Gamma^j$ -/

section MassIndependentDefs

variable {N : ℕ}

/-- Mutual inverse-cube distance difference
$A_{ikj} = \|q_{ik}\|^{-3} - \|q_{kj}\|^{-3}$ of Eq. (`\ref{AQ:a}`). -/
noncomputable def mutualInvCubeDiff {E : Type*} [NormedAddCommGroup E]
    (q : Fin N → Fin N → E) (i k j : Fin N) : ℝ :=
  1 / ‖q i k‖ ^ 3 - 1 / ‖q k j‖ ^ 3

lemma mutualInvCubeDiff_def {E : Type*} [NormedAddCommGroup E]
    (q : Fin N → Fin N → E) (i k j : Fin N) :
    mutualInvCubeDiff q i k j = 1 / ‖q i k‖ ^ 3 - 1 / ‖q k j‖ ^ 3 := by rfl

@[simp, grind =]
lemma mutualInvCubeDiff_apply {E : Type*} [NormedAddCommGroup E]
    (q : Fin N → Fin N → E) (i k j : Fin N) :
    mutualInvCubeDiff q i k j = 1 / ‖q i k‖ ^ 3 - 1 / ‖q k j‖ ^ 3 := by rfl

/-- Skew-symmetry $A_{ikj} = -A_{jki}$ whenever $\|q_{ab}\| = \|q_{ba}\|$. -/
lemma mutualInvCubeDiff_swap {E : Type*} [NormedAddCommGroup E] {q : Fin N → Fin N → E}
    (hq : ∀ a b, ‖q a b‖ = ‖q b a‖) (i k j : Fin N) :
    mutualInvCubeDiff q i k j = -mutualInvCubeDiff q j k i := by
  simp only [mutualInvCubeDiff_apply, hq j k, hq k i]
  ring

lemma mutualInvCubeDiff_pairPos_swap {E : Type*} [NormedAddCommGroup E]
    (r : Fin N → E) (i k j : Fin N) :
    mutualInvCubeDiff (pairPos r) i k j = -mutualInvCubeDiff (pairPos r) j k i :=
  mutualInvCubeDiff_swap (fun a b ↦ by simp only [pairPos_apply, norm_sub_rev]) i k j

lemma mutualInvCubeDiff_pairPos_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    {r : Fin N → E} {i k j : Fin N} (hik : r i ≠ r k) (hkj : r k ≠ r j) :
    mutualInvCubeDiff (pairPos r) i k j = 0 ↔ ‖pairPos r i k‖ = ‖pairPos r k j‖ := by
  have hik0 : 0 < ‖pairPos r i k‖ := by
    rw [pairPos_apply]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hik)
  have hkj0 : 0 < ‖pairPos r k j‖ := by
    rw [pairPos_apply]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hkj)
  rw [mutualInvCubeDiff_apply, sub_eq_zero, one_div, one_div, inv_inj]
  exact ⟨fun h ↦ (pow_left_inj₀ hik0.le hkj0.le (by decide)).mp h, fun h ↦ by rw [h]⟩

/-- Pair cross product $\bm{Q}_{ijk} = \bm{q}_{ij} \times \bm{q}_{jk}$ of Eq. (`\ref{AQ:b}`). -/
noncomputable def pairCross (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  (q i j).cross (q j k)

lemma pairCross_def (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    pairCross q i j k = (q i j).cross (q j k) := by rfl

@[simp, grind =]
lemma pairCross_apply (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    pairCross q i j k = (q i j).cross (q j k) := by rfl

private lemma realizable_pair_eq_add {E : Type*} [AddCommGroup E] {q : Fin N → Fin N → E}
    (hq : IsRealizablePairConfig q) (i j k : Fin N) : q i k = q i j + q j k := by
  obtain ⟨hskew, htri⟩ := isRealizablePairConfig_iff.mp hq
  calc q i k = -q k i := by rw [hskew k i, neg_neg]
    _ = q i j + q j k := by rw [eq_neg_of_add_eq_zero_right (htri i j k), neg_neg]

private lemma cross_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    (-u).cross v = -(u.cross v) := by
  rw [← neg_one_smul ℝ u, EuclideanSpace.cross_smul_left, neg_one_smul]

private lemma cross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    u.cross (-v) = -(u.cross v) := by
  rw [← neg_one_smul ℝ v, EuclideanSpace.cross_smul_right, neg_one_smul]

private lemma cross_sub_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    u.cross (v - w) = u.cross v - u.cross w := by
  rw [sub_eq_add_neg, EuclideanSpace.cross_add_right, cross_neg_right, sub_eq_add_neg]

/-- Eq. (`\ref{symQ:a}`): $\bm{Q}_{jik} = -\bm{Q}_{ijk}$ for realizable pair configurations. -/
theorem pairCross_swap_left {q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (i j k : Fin N) :
    pairCross q j i k = -pairCross q i j k := by
  obtain ⟨hskew, _⟩ := isRealizablePairConfig_iff.mp hq
  simp only [pairCross_apply]
  rw [hskew j i, realizable_pair_eq_add hq i j k, cross_neg_left,
    EuclideanSpace.cross_add_right, EuclideanSpace.cross_self, zero_add]

/-- Eq. (`\ref{symQ:b}`): $\bm{Q}_{ikj} = -\bm{Q}_{ijk}$ for realizable pair configurations. -/
theorem pairCross_swap_right {q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (i j k : Fin N) :
    pairCross q i k j = -pairCross q i j k := by
  obtain ⟨hskew, _⟩ := isRealizablePairConfig_iff.mp hq
  simp only [pairCross_apply]
  rw [realizable_pair_eq_add hq i j k, hskew k j, cross_neg_right,
    EuclideanSpace.cross_add_left, EuclideanSpace.cross_self, add_zero]

/-- Eq. (`\ref{symQ}`): cyclic invariance $\bm{Q}_{jki} = \bm{Q}_{ijk}$ for realizable pair
configurations. -/
theorem pairCross_cyclic {q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (i j k : Fin N) :
    pairCross q j k i = pairCross q i j k := by
  rw [pairCross_swap_right hq, pairCross_swap_left hq, neg_neg]

/-- For particle positions `r`, $\bm{Q}_{ijk}(\bm{r}) \ne 0$ if and only if
$\{\bm{r}_i, \bm{r}_j, \bm{r}_k\}$ is not collinear. -/
theorem pairCross_pairPos_ne_zero_iff (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    pairCross (pairPos r) i j k ≠ 0 ↔
      ¬ Collinear ℝ ({r i, r j, r k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [pairCross_apply, pairPos_apply, pairPos_apply,
    EuclideanSpace.cross_ne_zero_iff_linearIndependent]
  have hneg : LinearIndependent ℝ ![r i - r j, r j - r k] ↔
      LinearIndependent ℝ ![r i - r j, r k - r j] := by
    simp only [Fintype.linearIndependent_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor
    · intro h g hg i0
      have hg' : g 0 • (r i - r j) + (-g 1) • (r j - r k) = 0 := by
        convert hg using 1
        rw [neg_smul, ← smul_neg, neg_sub]
      have hvec := h ![g 0, -g 1] hg'
      fin_cases i0
      · exact hvec 0
      · exact neg_eq_zero.mp (hvec 1)
    · intro h g hg i0
      have hg' : g 0 • (r i - r j) + (-g 1) • (r k - r j) = 0 := by
        convert hg using 1
        rw [neg_smul, ← smul_neg, neg_sub]
      have hvec := h ![g 0, -g 1] hg'
      fin_cases i0
      · exact hvec 0
      · exact neg_eq_zero.mp (hvec 1)
  rw [hneg, ← affineIndependent_iff_not_collinear_set (k := ℝ)]
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![r i, r j, r k] 1]
  let e : Fin 2 ≃ {x : Fin 3 // x ≠ 1} :=
    { toFun := ![⟨0, by decide⟩, ⟨2, by decide⟩]
      invFun := fun x ↦ if x.1 = 0 then 0 else 1
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | exact absurd rfl hx | rfl }
  let v : {x : Fin 3 // x ≠ 1} → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ ![r i, r j, r k] x.1 -ᵥ ![r i, r j, r k] 1
  have heq : v ∘ e = ![r i - r j, r k - r j] := by
    funext t
    fin_cases t <;> rfl
  change LinearIndependent ℝ ![r i - r j, r k - r j] ↔ LinearIndependent ℝ v
  rw [← heq]
  exact (linearIndependent_equiv (R := ℝ) (f := v) e)

/-- Scalar projection $\overline{Q}_{ikj} = \langle \bm{Q}_{ikj}, \bm{h} \rangle$ of
Eq. (`\ref{cceqscalar:b}`). -/
noncomputable def projectedPairCross (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3)) (i k j : Fin N) : ℝ :=
  ⟪pairCross q i k j, h⟫

lemma projectedPairCross_def (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3)) (i k j : Fin N) :
    projectedPairCross q h i k j = ⟪pairCross q i k j, h⟫ := by rfl

@[simp, grind =]
lemma projectedPairCross_apply (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3)) (i k j : Fin N) :
    projectedPairCross q h i k j = ⟪(q i k).cross (q k j), h⟫ := by rfl

lemma projectedPairCross_swap_left {q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (h : EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    projectedPairCross q h j i k = -projectedPairCross q h i j k := by
  rw [projectedPairCross_def, projectedPairCross_def, pairCross_swap_left hq, inner_neg_left]

lemma projectedPairCross_swap_right {q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (h : EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    projectedPairCross q h i k j = -projectedPairCross q h i j k := by
  rw [projectedPairCross_def, projectedPairCross_def, pairCross_swap_right hq, inner_neg_left]

lemma projectedPairCross_cyclic {q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (h : EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    projectedPairCross q h j k i = projectedPairCross q h i j k := by
  rw [projectedPairCross_def, projectedPairCross_def, pairCross_cyclic hq]

/-- Mass-independent $(N - 1) \times (N - 1)$ matrix $\Gamma^j_{\alpha\beta}$ of
Eqs. (`\ref{matrixcc:b}`) and (`\ref{defgamma}`). -/
noncomputable def gammaMatrix (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    Matrix {α : Fin N // α ≠ j} {β : Fin N // β ≠ j} ℝ :=
  Matrix.of fun α β ↦
    if α = β then 0
    else mutualInvCubeDiff q α.1 β.1 j * projectedPairCross q h α.1 β.1 j

lemma gammaMatrix_def (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    gammaMatrix q h j = Matrix.of fun α β ↦
      if α = β then 0
      else mutualInvCubeDiff q α.1 β.1 j * projectedPairCross q h α.1 β.1 j := by rfl

@[simp, grind =]
lemma gammaMatrix_apply (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3)) (j : Fin N) (α β : {x : Fin N // x ≠ j}) :
    gammaMatrix q h j α β =
      if α = β then 0
      else (1 / ‖q α.1 β.1‖ ^ 3 - 1 / ‖q β.1 j‖ ^ 3) * ⟪(q α.1 β.1).cross (q β.1 j), h⟫ := by
  rfl

lemma gammaMatrix_apply_self (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3)) (j : Fin N) (α : {x : Fin N // x ≠ j}) :
    gammaMatrix q h j α α = 0 := by
  simp

lemma gammaMatrix_apply_ne (q : Fin N → Fin N → EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3)) (j : Fin N) {α β : {x : Fin N // x ≠ j}} (hαβ : α ≠ β) :
    gammaMatrix q h j α β =
      mutualInvCubeDiff q α.1 β.1 j * projectedPairCross q h α.1 β.1 j := by
  rw [gammaMatrix_def, Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hαβ

end MassIndependentDefs

/-! ### Central-configuration vector, scalar, and matrix equations -/

section MatrixEquations

variable {N : ℕ}

private lemma cross_pairPos_eq_pairCross (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (i k j : Fin N) :
    (pairPos r i j).cross (r k - r i) = pairCross (pairPos r) i k j := by
  have h1 : r k - r i = -(pairPos r i j) - pairPos r j k := by
    simp only [pairPos_apply]
    abel
  have h2 : pairPos r i k = pairPos r i j + pairPos r j k := by
    simp only [pairPos_apply]
    abel
  have h3 : pairPos r k j = -pairPos r j k := pairPos_swap r j k
  simp only [pairCross_apply, h1, h2, h3, cross_sub_right, cross_neg_right,
    EuclideanSpace.cross_add_left, EuclideanSpace.cross_self, neg_zero, zero_sub, add_zero]

private lemma cross_pairPos_eq_pairCross_right (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (i k j : Fin N) :
    (pairPos r i j).cross (r k - r j) = pairCross (pairPos r) i k j := by
  have h : r k - r j = -(pairPos r j k) := by
    simp only [pairPos_apply]
    abel
  have hcross : (pairPos r i j).cross (r k - r j) = -pairCross (pairPos r) i j k := by
    rw [h, cross_neg_right, pairCross_apply]
  rw [hcross, pairCross_swap_right (isRealizablePairConfig_pairPos r), neg_neg]

/-- Eq. (`\ref{cceqfin}`): for any central configuration with `totalMass m ≠ 0`,
$\sum_{k \ne i, j} m_k A_{ikj} \bm{Q}_{ikj} = 0$. -/
theorem cceq_vector_eq_zero_of_isCentralConfig {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hcc : Dynamics.IsCentralConfig m r) (i j : Fin N) :
    ∑ k ∈ (Finset.univ.erase i).erase j,
      (m k * mutualInvCubeDiff (pairPos r) i k j) • pairCross (pairPos r) i k j = 0 := by
  by_cases hij : i = j
  · subst hij
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [mutualInvCubeDiff_apply, norm_sub_rev]
  · obtain ⟨lam, hlam⟩ := Dynamics.isCentralConfig_iff.mp hcc
    have hpw := ((Dynamics.isCentralConfigWith_iff_pairwise hm).mp hlam).2
    let L := (crossCLM (pairPos r i j)).toLinearMap
    have hL_apply : ∀ v, L v = (pairPos r i j).cross v :=
      fun v ↦ crossCLM_apply (pairPos r i j) v
    have hL_i : L (∑ k ∈ Finset.univ.erase i,
        (m k * (1 / ‖r i - r k‖ ^ 3 - lam / Dynamics.totalMass m)) • (r k - r i)) = 0 := by
      rw [hpw i, map_zero]
    have hL_j : L (∑ k ∈ Finset.univ.erase j,
        (m k * (1 / ‖r j - r k‖ ^ 3 - lam / Dynamics.totalMass m)) • (r k - r j)) = 0 := by
      rw [hpw j, map_zero]
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)]
      at hL_i
    have hkill_i : L ((m j * (1 / ‖r i - r j‖ ^ 3 - lam / Dynamics.totalMass m)) • (r j - r i)) =
        0 := by
      rw [LinearMap.map_smul, hL_apply]
      rw [show r j - r i = -(pairPos r i j) by simp [pairPos_apply],
        cross_neg_right, EuclideanSpace.cross_self, neg_zero, smul_zero]
    rw [hkill_i, zero_add] at hL_i
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩),
      Finset.erase_right_comm] at hL_j
    have hkill_j : L ((m i * (1 / ‖r j - r i‖ ^ 3 - lam / Dynamics.totalMass m)) • (r i - r j)) =
        0 := by
      rw [LinearMap.map_smul, hL_apply,
        show r i - r j = pairPos r i j from (pairPos_apply r i j).symm,
        EuclideanSpace.cross_self, smul_zero]
    rw [hkill_j, zero_add] at hL_j
    have hdiff : ∑ k ∈ (Finset.univ.erase i).erase j,
        (L ((m k * (1 / ‖r i - r k‖ ^ 3 - lam / Dynamics.totalMass m)) • (r k - r i)) -
          L ((m k * (1 / ‖r j - r k‖ ^ 3 - lam / Dynamics.totalMass m)) • (r k - r j))) = 0 := by
      rw [Finset.sum_sub_distrib, hL_i, hL_j, sub_zero]
    rw [← hdiff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, hL_apply, hL_apply,
      cross_pairPos_eq_pairCross, cross_pairPos_eq_pairCross_right, ← sub_smul]
    congr 1
    simp only [mutualInvCubeDiff_apply, pairPos_apply, norm_sub_rev (r k) (r j)]
    ring

/-- Eq. (`\ref{shortcceq}`): $\sum_{k \ne i, j} m_k A_{ikj} \bm{Q}_{ijk} = 0$. -/
theorem shortcceq_vector_eq_zero_of_isCentralConfig {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hcc : Dynamics.IsCentralConfig m r) (i j : Fin N) :
    ∑ k ∈ (Finset.univ.erase i).erase j,
      (m k * mutualInvCubeDiff (pairPos r) i k j) • pairCross (pairPos r) i j k = 0 := by
  have h := cceq_vector_eq_zero_of_isCentralConfig hm hcc i j
  have hneg : ∑ k ∈ (Finset.univ.erase i).erase j,
      (m k * mutualInvCubeDiff (pairPos r) i k j) • pairCross (pairPos r) i j k =
      -(∑ k ∈ (Finset.univ.erase i).erase j,
        (m k * mutualInvCubeDiff (pairPos r) i k j) • pairCross (pairPos r) i k j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pairCross_swap_right (isRealizablePairConfig_pairPos r) i j k, smul_neg, neg_neg]
  rw [hneg, h, neg_zero]

/-- Eq. (`\ref{cceqscalar:a}`): scalar projection of Eq. (`\ref{cceqfin}`) along any
$\bm{h} \in \mathbb{R}^3$. -/
theorem cceq_scalar_eq_zero_of_isCentralConfig {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hcc : Dynamics.IsCentralConfig m r)
    (h : EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    ∑ k ∈ (Finset.univ.erase i).erase j,
      m k * mutualInvCubeDiff (pairPos r) i k j * projectedPairCross (pairPos r) h i k j = 0 := by
  have h0 := congr_arg (fun v ↦ ⟪v, h⟫) (cceq_vector_eq_zero_of_isCentralConfig hm hcc i j)
  rw [inner_zero_left, sum_inner] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, projectedPairCross_def, mul_assoc]

/-- Eq. (`\ref{matrixcc:a}`): the mass vector restricted to $\{ \beta \mid \beta \ne j \}$ lies in
the right kernel of $\Gamma^j$ for any central configuration and any $\bm{h} \in \mathbb{R}^3$. -/
theorem gammaMatrix_mulVec_eq_zero_of_isCentralConfig {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hcc : Dynamics.IsCentralConfig m r) (h : EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    gammaMatrix (pairPos r) h j *ᵥ (fun β : {β : Fin N // β ≠ j} ↦ m β.1) = 0 := by
  classical
  ext α
  change (∑ β : {β : Fin N // β ≠ j}, gammaMatrix (pairPos r) h j α β * m β.1) = 0
  have hsum : (∑ β : {β : Fin N // β ≠ j}, gammaMatrix (pairPos r) h j α β * m β.1) =
      ∑ k ∈ (Finset.univ.erase α.1).erase j,
        m k * mutualInvCubeDiff (pairPos r) α.1 k j * projectedPairCross (pairPos r) h α.1 k j := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset {β : Fin N // β ≠ j})
      (fun β ↦ β = α)]
    have hdiag : (∑ β ∈ Finset.univ.filter (fun β : {β : Fin N // β ≠ j} ↦ β = α),
        gammaMatrix (pairPos r) h j α β * m β.1) = 0 := by
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      rw [(Finset.mem_filter.mp hβ).2, gammaMatrix_apply_self, zero_mul]
    rw [hdiag, zero_add]
    refine Finset.sum_bij (fun β _ ↦ β.1)
      (fun β hβ ↦ by
        have hne : β ≠ α := (Finset.mem_filter.mp hβ).2
        exact Finset.mem_erase.mpr ⟨β.2, Finset.mem_erase.mpr ⟨fun heq ↦
          hne (Subtype.ext heq), Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hka : k ≠ α.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        refine ⟨⟨k, hkj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
          hka (congr_arg Subtype.val h)⟩, rfl⟩)
      (fun β hβ ↦ by
        have hne : α ≠ β := fun h ↦ (Finset.mem_filter.mp hβ).2 h.symm
        rw [gammaMatrix_apply_ne _ _ _ hne]
        ring)
  rw [hsum, cceq_scalar_eq_zero_of_isCentralConfig hm hcc h α.1 j]

/-- Eq. (`\ref{detgamma}`): for $N \ge 2$ with nonzero masses and `totalMass m ≠ 0`,
$\det(\Gamma^j) = 0$ for every central configuration, every $j$, and every $\bm{h}$. -/
theorem det_gammaMatrix_eq_zero_of_isCentralConfig {N : ℕ} (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0) {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hcc : Dynamics.IsCentralConfig m r) (h : EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    (gammaMatrix (pairPos r) h j).det = 0 := by
  have hpos : 0 < (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hv_ne : (fun β : {β : Fin N // β ≠ j} ↦ m β.1) ≠ 0 := by
    intro h0
    exact hm k (congr_fun h0 ⟨k, hkj⟩)
  exact Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun β ↦ m β.1, hv_ne, gammaMatrix_mulVec_eq_zero_of_isCentralConfig hM hcc h j⟩

end MatrixEquations

/-! ### Hyperplane avoidance via the polynomial moment curve -/

section HyperplaneAvoidance

private lemma quad_three_roots_eq_zero {a b c t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃)
    (h23 : t₂ ≠ t₃) (h1 : a + b * t₁ + c * t₁ ^ 2 = 0) (h2 : a + b * t₂ + c * t₂ ^ 2 = 0)
    (h3 : a + b * t₃ + c * t₃ ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd12 : (t₂ - t₁) * (b + c * (t₂ + t₁)) = 0 := by linarith
  have hd13 : (t₃ - t₁) * (b + c * (t₃ + t₁)) = 0 := by linarith
  have hbc1 : b + c * (t₂ + t₁) = 0 :=
    (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12.symm)
  have hbc2 : b + c * (t₃ + t₁) = 0 :=
    (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13.symm)
  have hc0 : c * (t₃ - t₂) = 0 := by linarith
  have hc : c = 0 := (mul_eq_zero.mp hc0).resolve_right (sub_ne_zero.mpr h23.symm)
  have hb : b = 0 := by rw [hc, zero_mul, add_zero] at hbc1; exact hbc1
  have ha : a = 0 := by rw [hb, hc, zero_mul, zero_mul, add_zero, add_zero] at h1; exact h1
  exact ⟨ha, hb, hc⟩

/-- Given finitely many nonzero vectors in $\mathbb{R}^3$, there exists a single vector $\bm{h}$
non-orthogonal to every vector in the family. -/
theorem exists_inner_ne_zero_of_ne_zero {ι : Type*} [Finite ι]
    (v : ι → EuclideanSpace ℝ (Fin 3)) (hv : ∀ i, v i ≠ 0) :
    ∃ h : EuclideanSpace ℝ (Fin 3), ∀ i, ⟪v i, h⟫ ≠ 0 := by
  let := Fintype.ofFinite ι
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![1, t, t ^ 2]
  let S : Finset ℕ := Finset.range (2 * Fintype.card ι + 1)
  let R : ι → Finset ℕ := fun i ↦ S.filter fun n ↦ ⟪v i, γ (n : ℝ)⟫ = 0
  have hcard : ∀ i : ι, (R i).card ≤ 2 := by
    intro i
    by_contra hgt
    push Not at hgt
    obtain ⟨n₁, hn₁, n₂, hn₂, n₃, hn₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    have hz : ∀ n ∈ R i, v i 0 + v i 1 * (n : ℝ) + v i 2 * (n : ℝ) ^ 2 = 0 := by
      intro n hn
      have h0 := (Finset.mem_filter.mp hn).2
      simp [γ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h0
      linarith [h0]
    have hcoeff := quad_three_roots_eq_zero
      (Nat.cast_injective.ne h12) (Nat.cast_injective.ne h13) (Nat.cast_injective.ne h23)
      (hz n₁ hn₁) (hz n₂ hn₂) (hz n₃ hn₃)
    apply hv i
    ext k
    fin_cases k
    · exact hcoeff.1
    · exact hcoeff.2.1
    · exact hcoeff.2.2
  have hlt : (Finset.univ.biUnion R).card < S.card := by
    calc (Finset.univ.biUnion R).card
        ≤ ∑ i : ι, (R i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, 2 := Finset.sum_le_sum fun i _ ↦ hcard i
      _ = 2 * Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ < 2 * Fintype.card ι + 1 := Nat.lt_succ_self _
      _ = S.card := (Finset.card_range _).symm
  obtain ⟨n, _, hn_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨γ (n : ℝ), fun i h0 ↦ hn_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨‹_›, h0⟩⟩

end HyperplaneAvoidance

/-! ### $N = 3$ Lagrange equilateral recovery -/

section FinThreeLagrange

private lemma norm_pairPos_comm {N : ℕ} {E : Type*} [NormedAddCommGroup E] (r : Fin N → E)
    (i j : Fin N) :
    ‖pairPos r i j‖ = ‖pairPos r j i‖ := by
  simp only [pairPos_apply, norm_sub_rev]

private lemma det_gammaMatrix_fin_three_aux
    (q : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)) (h : EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) (a b : {α : Fin 3 // α ≠ j}) (hab : a ≠ b) :
    (gammaMatrix q h j).det =
      -(mutualInvCubeDiff q a.1 b.1 j * projectedPairCross q h a.1 b.1 j) *
        (mutualInvCubeDiff q b.1 a.1 j * projectedPairCross q h b.1 a.1 j) := by
  have hinj : Function.Injective ![a, b] := by
    intro i₁ i₂ hi
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  have hbij : Function.Bijective ![a, b] :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp [Fintype.card_subtype_compl]⟩
  let e : Fin 2 ≃ {α : Fin 3 // α ≠ j} := Equiv.ofBijective ![a, b] hbij
  rw [← Matrix.det_reindex_self e.symm (gammaMatrix q h j), Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
    Equiv.ofBijective_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    gammaMatrix_apply_self, mul_zero, zero_sub,
    gammaMatrix_apply_ne q h j hab, gammaMatrix_apply_ne q h j hab.symm]
  ring

private lemma det_gammaMatrix_fin_three_realizable
    {q : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)} (hq : IsRealizablePairConfig q)
    (h : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (a b : {α : Fin 3 // α ≠ j}) (hab : a ≠ b) :
    (gammaMatrix q h j).det =
      mutualInvCubeDiff q a.1 b.1 j * mutualInvCubeDiff q b.1 a.1 j *
        projectedPairCross q h a.1 b.1 j ^ 2 := by
  rw [det_gammaMatrix_fin_three_aux q h j a b hab, projectedPairCross_swap_left hq]
  ring

theorem det_gammaMatrix_fin_three_two (q : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3)) :
    (gammaMatrix q h 2).det =
      -(mutualInvCubeDiff q 0 1 2 * projectedPairCross q h 0 1 2) *
        (mutualInvCubeDiff q 1 0 2 * projectedPairCross q h 1 0 2) :=
  det_gammaMatrix_fin_three_aux q h 2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)

theorem det_gammaMatrix_fin_three_two_of_realizable
    {q : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)} (hq : IsRealizablePairConfig q)
    (h : EuclideanSpace ℝ (Fin 3)) :
    (gammaMatrix q h 2).det =
      mutualInvCubeDiff q 0 1 2 * mutualInvCubeDiff q 1 0 2 *
        projectedPairCross q h 0 1 2 ^ 2 :=
  det_gammaMatrix_fin_three_realizable hq h 2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)

theorem det_gammaMatrix_fin_three_zero_of_realizable
    {q : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)} (hq : IsRealizablePairConfig q)
    (h : EuclideanSpace ℝ (Fin 3)) :
    (gammaMatrix q h 0).det =
      mutualInvCubeDiff q 1 2 0 * mutualInvCubeDiff q 2 1 0 *
        projectedPairCross q h 1 2 0 ^ 2 :=
  det_gammaMatrix_fin_three_realizable hq h 0 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)

theorem det_gammaMatrix_fin_three_one_of_realizable
    {q : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)} (hq : IsRealizablePairConfig q)
    (h : EuclideanSpace ℝ (Fin 3)) :
    (gammaMatrix q h 1).det =
      mutualInvCubeDiff q 2 0 1 * mutualInvCubeDiff q 0 2 1 *
        projectedPairCross q h 2 0 1 ^ 2 :=
  det_gammaMatrix_fin_three_realizable hq h 1 ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)

/-- **Lagrange equilateral recovery ($N = 3$)**: every non-collinear positive-mass three-body
central configuration in $\mathbb{R}^3$ is an equilateral triangle. -/
theorem lagrange_equilateral_of_noncollinear_isCentralConfig_fin_three
    {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) {r : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hcc : Dynamics.IsCentralConfig m r) (hnc : ¬ Collinear ℝ (Set.range r)) :
    ‖pairPos r 0 1‖ = ‖pairPos r 1 2‖ ∧ ‖pairPos r 1 2‖ = ‖pairPos r 0 2‖ := by
  have hcf : Dynamics.IsCollisionFree r := hcc.isCollisionFree
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hmne : ∀ k, m k ≠ 0 := fun k ↦ (hm k).ne'
  have hrange : Set.range r = {r 0, r 1, r 2} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hnc' : ¬ Collinear ℝ ({r 0, r 1, r 2} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rwa [← hrange]
  let v := pairCross (pairPos r) 0 1 2
  have hv : v ≠ 0 := (pairCross_pairPos_ne_zero_iff r 0 1 2).mpr hnc'
  have hq : IsRealizablePairConfig (pairPos r) := isRealizablePairConfig_pairPos r
  have hQ012 : projectedPairCross (pairPos r) v 0 1 2 ≠ 0 := by
    rw [projectedPairCross_def, real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hQ120 : projectedPairCross (pairPos r) v 1 2 0 ≠ 0 := by
    rwa [projectedPairCross_cyclic hq]
  have hQ201 : projectedPairCross (pairPos r) v 2 0 1 ≠ 0 := by
    rwa [projectedPairCross_cyclic hq, projectedPairCross_cyclic hq]
  have hdet2 := det_gammaMatrix_eq_zero_of_isCentralConfig (by decide) hmne hM hcc v 2
  have hdet0 := det_gammaMatrix_eq_zero_of_isCentralConfig (by decide) hmne hM hcc v 0
  have hdet1 := det_gammaMatrix_eq_zero_of_isCentralConfig (by decide) hmne hM hcc v 1
  rw [det_gammaMatrix_fin_three_two_of_realizable hq] at hdet2
  rw [det_gammaMatrix_fin_three_zero_of_realizable hq] at hdet0
  rw [det_gammaMatrix_fin_three_one_of_realizable hq] at hdet1
  have hA2 : mutualInvCubeDiff (pairPos r) 0 1 2 = 0 ∨
      mutualInvCubeDiff (pairPos r) 1 0 2 = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp hdet2).resolve_right (pow_ne_zero 2 hQ012))
  have hA0 : mutualInvCubeDiff (pairPos r) 1 2 0 = 0 ∨
      mutualInvCubeDiff (pairPos r) 2 1 0 = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_right (pow_ne_zero 2 hQ120))
  have hA1 : mutualInvCubeDiff (pairPos r) 2 0 1 = 0 ∨
      mutualInvCubeDiff (pairPos r) 0 2 1 = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp hdet1).resolve_right (pow_ne_zero 2 hQ201))
  have hd2 : ‖pairPos r 0 1‖ = ‖pairPos r 1 2‖ ∨ ‖pairPos r 0 1‖ = ‖pairPos r 0 2‖ := by
    rcases hA2 with h | h
    · left
      exact (mutualInvCubeDiff_pairPos_eq_zero_iff (hcf.ne (by decide))
        (hcf.ne (by decide))).mp h
    · right
      have h' := (mutualInvCubeDiff_pairPos_eq_zero_iff (hcf.ne (by decide))
        (hcf.ne (by decide))).mp h
      rwa [norm_pairPos_comm r 1 0] at h'
  have hd0 : ‖pairPos r 1 2‖ = ‖pairPos r 0 2‖ ∨ ‖pairPos r 1 2‖ = ‖pairPos r 0 1‖ := by
    rcases hA0 with h | h
    · left
      have h' := (mutualInvCubeDiff_pairPos_eq_zero_iff (hcf.ne (by decide))
        (hcf.ne (by decide))).mp h
      rwa [norm_pairPos_comm r 2 0] at h'
    · right
      have h' := (mutualInvCubeDiff_pairPos_eq_zero_iff (hcf.ne (by decide))
        (hcf.ne (by decide))).mp h
      rwa [norm_pairPos_comm r 2 1, norm_pairPos_comm r 1 0] at h'
  have hd1 : ‖pairPos r 0 2‖ = ‖pairPos r 0 1‖ ∨ ‖pairPos r 0 2‖ = ‖pairPos r 1 2‖ := by
    rcases hA1 with h | h
    · left
      have h' := (mutualInvCubeDiff_pairPos_eq_zero_iff (hcf.ne (by decide))
        (hcf.ne (by decide))).mp h
      rwa [norm_pairPos_comm r 2 0] at h'
    · right
      have h' := (mutualInvCubeDiff_pairPos_eq_zero_iff (hcf.ne (by decide))
        (hcf.ne (by decide))).mp h
      rwa [norm_pairPos_comm r 2 1] at h'
  rcases hd2 with h012 | h0102 <;> rcases hd0 with h1202 | h1201 <;>
    rcases hd1 with h0201 | h0212
  · exact ⟨h012, h1202⟩
  · exact ⟨h012, h1202⟩
  · exact ⟨h012, h012.symm.trans h0201.symm⟩
  · exact ⟨h012, h0212.symm⟩
  · exact ⟨h0102.trans h1202.symm, h1202⟩
  · exact ⟨h0102.trans h1202.symm, h1202⟩
  · exact ⟨h1201.symm, h1201.trans h0102⟩
  · exact ⟨h1201.symm, h0212.symm⟩

end FinThreeLagrange

/-! ### $N = 4$ Dziobek relations, determinant factorizations, and errata -/

section FinFourDziobek

/-- Eq. (`\ref{dziobek:a}`) in 0-indexed `Fin 4`. -/
noncomputable def dziobekRel₀ {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) : ℝ :=
  mutualInvCubeDiff q 2 1 0 * mutualInvCubeDiff q 3 2 0 * mutualInvCubeDiff q 1 3 0 -
    mutualInvCubeDiff q 3 1 0 * mutualInvCubeDiff q 1 2 0 * mutualInvCubeDiff q 2 3 0

lemma dziobekRel₀_def {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) :
    dziobekRel₀ q =
      mutualInvCubeDiff q 2 1 0 * mutualInvCubeDiff q 3 2 0 * mutualInvCubeDiff q 1 3 0 -
        mutualInvCubeDiff q 3 1 0 * mutualInvCubeDiff q 1 2 0 * mutualInvCubeDiff q 2 3 0 := by
  rfl

@[simp, grind =]
lemma dziobekRel₀_apply {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) :
    dziobekRel₀ q =
      (1 / ‖q 2 1‖ ^ 3 - 1 / ‖q 1 0‖ ^ 3) * (1 / ‖q 3 2‖ ^ 3 - 1 / ‖q 2 0‖ ^ 3) *
          (1 / ‖q 1 3‖ ^ 3 - 1 / ‖q 3 0‖ ^ 3) -
        (1 / ‖q 3 1‖ ^ 3 - 1 / ‖q 1 0‖ ^ 3) * (1 / ‖q 1 2‖ ^ 3 - 1 / ‖q 2 0‖ ^ 3) *
          (1 / ‖q 2 3‖ ^ 3 - 1 / ‖q 3 0‖ ^ 3) := by
  rfl

/-- Eq. (`\ref{dziobek:b}`) / Eq. (`\ref{origin-dziobek}`) in 0-indexed `Fin 4`. -/
noncomputable def dziobekRel₁ {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) : ℝ :=
  mutualInvCubeDiff q 0 2 1 * mutualInvCubeDiff q 3 0 1 * mutualInvCubeDiff q 2 3 1 -
    mutualInvCubeDiff q 0 3 1 * mutualInvCubeDiff q 2 0 1 * mutualInvCubeDiff q 3 2 1

lemma dziobekRel₁_def {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) :
    dziobekRel₁ q =
      mutualInvCubeDiff q 0 2 1 * mutualInvCubeDiff q 3 0 1 * mutualInvCubeDiff q 2 3 1 -
        mutualInvCubeDiff q 0 3 1 * mutualInvCubeDiff q 2 0 1 * mutualInvCubeDiff q 3 2 1 := by
  rfl

@[simp, grind =]
lemma dziobekRel₁_apply {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) :
    dziobekRel₁ q =
      (1 / ‖q 0 2‖ ^ 3 - 1 / ‖q 2 1‖ ^ 3) * (1 / ‖q 3 0‖ ^ 3 - 1 / ‖q 0 1‖ ^ 3) *
          (1 / ‖q 2 3‖ ^ 3 - 1 / ‖q 3 1‖ ^ 3) -
        (1 / ‖q 0 3‖ ^ 3 - 1 / ‖q 3 1‖ ^ 3) * (1 / ‖q 2 0‖ ^ 3 - 1 / ‖q 0 1‖ ^ 3) *
          (1 / ‖q 3 2‖ ^ 3 - 1 / ‖q 2 1‖ ^ 3) := by
  rfl

/-- Eq. (`\ref{dziobek:c}`) in 0-indexed `Fin 4`. -/
noncomputable def dziobekRel₂ {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) : ℝ :=
  mutualInvCubeDiff q 3 0 2 * mutualInvCubeDiff q 0 1 2 * mutualInvCubeDiff q 1 3 2 -
    mutualInvCubeDiff q 1 0 2 * mutualInvCubeDiff q 3 1 2 * mutualInvCubeDiff q 0 3 2

lemma dziobekRel₂_def {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) :
    dziobekRel₂ q =
      mutualInvCubeDiff q 3 0 2 * mutualInvCubeDiff q 0 1 2 * mutualInvCubeDiff q 1 3 2 -
        mutualInvCubeDiff q 1 0 2 * mutualInvCubeDiff q 3 1 2 * mutualInvCubeDiff q 0 3 2 := by
  rfl

@[simp, grind =]
lemma dziobekRel₂_apply {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) :
    dziobekRel₂ q =
      (1 / ‖q 3 0‖ ^ 3 - 1 / ‖q 0 2‖ ^ 3) * (1 / ‖q 0 1‖ ^ 3 - 1 / ‖q 1 2‖ ^ 3) *
          (1 / ‖q 1 3‖ ^ 3 - 1 / ‖q 3 2‖ ^ 3) -
        (1 / ‖q 1 0‖ ^ 3 - 1 / ‖q 0 2‖ ^ 3) * (1 / ‖q 3 1‖ ^ 3 - 1 / ‖q 1 2‖ ^ 3) *
          (1 / ‖q 0 3‖ ^ 3 - 1 / ‖q 3 2‖ ^ 3) := by
  rfl

/-- Eq. (`\ref{dziobek:d}`) in 0-indexed `Fin 4`. -/
noncomputable def dziobekRel₃ {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) : ℝ :=
  mutualInvCubeDiff q 2 0 3 * mutualInvCubeDiff q 0 1 3 * mutualInvCubeDiff q 1 2 3 -
    mutualInvCubeDiff q 1 0 3 * mutualInvCubeDiff q 2 1 3 * mutualInvCubeDiff q 0 2 3

lemma dziobekRel₃_def {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) :
    dziobekRel₃ q =
      mutualInvCubeDiff q 2 0 3 * mutualInvCubeDiff q 0 1 3 * mutualInvCubeDiff q 1 2 3 -
        mutualInvCubeDiff q 1 0 3 * mutualInvCubeDiff q 2 1 3 * mutualInvCubeDiff q 0 2 3 := by
  rfl

@[simp, grind =]
lemma dziobekRel₃_apply {E : Type*} [NormedAddCommGroup E] (q : Fin 4 → Fin 4 → E) :
    dziobekRel₃ q =
      (1 / ‖q 2 0‖ ^ 3 - 1 / ‖q 0 3‖ ^ 3) * (1 / ‖q 0 1‖ ^ 3 - 1 / ‖q 1 3‖ ^ 3) *
          (1 / ‖q 1 2‖ ^ 3 - 1 / ‖q 2 3‖ ^ 3) -
        (1 / ‖q 1 0‖ ^ 3 - 1 / ‖q 0 3‖ ^ 3) * (1 / ‖q 2 1‖ ^ 3 - 1 / ‖q 1 3‖ ^ 3) *
          (1 / ‖q 0 2‖ ^ 3 - 1 / ‖q 2 3‖ ^ 3) := by
  rfl

/-- Line 703 sign identity for the projected cross-product triple product in $\Gamma^2$
(`j = 1`). -/
theorem projectedPairCross_fin_four_one_prod_eq
    {q : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3)} (hq : IsRealizablePairConfig q)
    (h : EuclideanSpace ℝ (Fin 3)) :
    projectedPairCross q h 0 2 1 * projectedPairCross q h 3 0 1 *
        projectedPairCross q h 2 3 1 =
      -(projectedPairCross q h 0 3 1 * projectedPairCross q h 2 0 1 *
        projectedPairCross q h 3 2 1) := by
  rw [projectedPairCross_swap_left hq h 3 0 1, projectedPairCross_swap_left hq h 0 2 1,
    projectedPairCross_swap_left hq h 2 3 1]
  ring

private lemma det_gammaMatrix_fin_four_realizable
    {q : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3)} (hq : IsRealizablePairConfig q)
    (h : EuclideanSpace ℝ (Fin 3)) (j : Fin 4) (a b c : {α : Fin 4 // α ≠ j})
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (gammaMatrix q h j).det =
      (mutualInvCubeDiff q a.1 b.1 j * mutualInvCubeDiff q b.1 c.1 j *
          mutualInvCubeDiff q c.1 a.1 j -
        mutualInvCubeDiff q a.1 c.1 j * mutualInvCubeDiff q b.1 a.1 j *
          mutualInvCubeDiff q c.1 b.1 j) *
        (projectedPairCross q h a.1 b.1 j * projectedPairCross q h c.1 a.1 j *
          projectedPairCross q h b.1 c.1 j) := by
  have hinj : Function.Injective ![a, b, c] := by
    intro i₁ i₂ hi
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  have hbij : Function.Bijective ![a, b, c] :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp [Fintype.card_subtype_compl]⟩
  let e : Fin 3 ≃ {α : Fin 4 // α ≠ j} := Equiv.ofBijective ![a, b, c] hbij
  rw [← Matrix.det_reindex_self e.symm (gammaMatrix q h j), Matrix.det_fin_three]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
    Equiv.ofBijective_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    gammaMatrix_apply_self, mul_zero, zero_mul, sub_zero, zero_add,
    gammaMatrix_apply_ne q h j hab, gammaMatrix_apply_ne q h j hca.symm,
    gammaMatrix_apply_ne q h j hab.symm, gammaMatrix_apply_ne q h j hbc,
    gammaMatrix_apply_ne q h j hca, gammaMatrix_apply_ne q h j hbc.symm]
  rw [projectedPairCross_swap_left hq h c.1 a.1 j,
    projectedPairCross_swap_left hq h b.1 c.1 j,
    projectedPairCross_swap_left hq h a.1 b.1 j]
  ring

/-- Determinant factorization for `j = 0` ($\Gamma^1$ in 1-indexed notation). -/
theorem det_gammaMatrix_zero_eq {q : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (h : EuclideanSpace ℝ (Fin 3)) :
    (gammaMatrix q h 0).det =
      dziobekRel₀ q *
        (projectedPairCross q h 2 1 0 * projectedPairCross q h 3 2 0 *
          projectedPairCross q h 1 3 0) := by
  rw [det_gammaMatrix_fin_four_realizable hq h 0 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide), dziobekRel₀_def]
  ring

/-- Determinant factorization for `j = 1` ($\Gamma^2$ in 1-indexed notation, repairing line 708).
-/
theorem det_gammaMatrix_one_eq {q : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (h : EuclideanSpace ℝ (Fin 3)) :
    (gammaMatrix q h 1).det =
      dziobekRel₁ q *
        (projectedPairCross q h 0 2 1 * projectedPairCross q h 3 0 1 *
          projectedPairCross q h 2 3 1) := by
  rw [det_gammaMatrix_fin_four_realizable hq h 1 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide), dziobekRel₁_def]
  ring

/-- Determinant factorization for `j = 2` ($\Gamma^3$ in 1-indexed notation). -/
theorem det_gammaMatrix_two_eq {q : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (h : EuclideanSpace ℝ (Fin 3)) :
    (gammaMatrix q h 2).det =
      dziobekRel₂ q *
        (projectedPairCross q h 3 0 2 * projectedPairCross q h 0 1 2 *
          projectedPairCross q h 1 3 2) := by
  rw [det_gammaMatrix_fin_four_realizable hq h 2 ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) (by decide) (by decide), dziobekRel₂_def]
  ring

/-- Determinant factorization for `j = 3` ($\Gamma^4$ in 1-indexed notation). -/
theorem det_gammaMatrix_three_eq {q : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hq : IsRealizablePairConfig q) (h : EuclideanSpace ℝ (Fin 3)) :
    (gammaMatrix q h 3).det =
      dziobekRel₃ q *
        (projectedPairCross q h 2 0 3 * projectedPairCross q h 0 1 3 *
          projectedPairCross q h 1 2 3) := by
  rw [det_gammaMatrix_fin_four_realizable hq h 3 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) (by decide) (by decide), dziobekRel₃_def]
  ring

/-- In any non-collinear positive-mass $4$-body central configuration, no three bodies are
collinear, so every distinct triple has $\bm{Q}_{abc} \ne 0$. -/
theorem pairCross_ne_zero_of_not_collinear_isCentralConfig_fin_four
    {m : Fin 4 → ℝ} (hm : ∀ k, 0 < m k) {r : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hcc : Dynamics.IsCentralConfig m r) (hnc : ¬ Collinear ℝ (Set.range r))
    {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    pairCross (pairPos r) a b c ≠ 0 := by
  obtain ⟨lam, hlam⟩ := Dynamics.isCentralConfig_iff.mp hcc
  have hdim : 2 ≤ Dynamics.configDim r := by
    by_contra hlt
    exact hnc (Dynamics.configDim_le_one_iff.mp (Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)))
  have hlt : ({a, b, c} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    calc ({a, b, c} : Finset (Fin 4)).card ≤ 3 := Finset.card_le_three
      _ < 4 := by decide
      _ = (Finset.univ : Finset (Fin 4)).card := (Finset.card_fin 4).symm
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hsub := Dynamics.not_subconfig_collinear_of_noncollinear_centralConfig
    hm (by decide : 4 ≤ 4) hlam hdim i₀
  have hi₀a : a ≠ i₀ := fun h ↦ hi₀ (by simp [h])
  have hi₀b : b ≠ i₀ := fun h ↦ hi₀ (by simp [h])
  have hi₀c : c ≠ i₀ := fun h ↦ hi₀ (by simp [h])
  have hcard4 : ({a, b, c, i₀} : Finset (Fin 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hi₀c]
    · simp [hbc, hi₀b]
    · simp [hab, hca.symm, hi₀a]
  have huniv : ({a, b, c, i₀} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard4)
  have hrange : Set.range (fun j : {j : Fin 4 // j ≠ i₀} ↦ r j.1) = {r a, r b, r c} := by
    ext x
    simp only [Set.mem_range, Subtype.exists, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk_mem : k ∈ ({a, b, c, i₀} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ k
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
      rcases hk_mem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hk
    · rintro (rfl | rfl | rfl)
      exacts [⟨a, hi₀a, rfl⟩, ⟨b, hi₀b, rfl⟩, ⟨c, hi₀c, rfl⟩]
  rw [hrange] at hsub
  exact (pairCross_pairPos_ne_zero_iff r a b c).mpr hsub

/-- **Erratum 3 (`main.tex:726`)**: for any symmetric distance family $\|q_{ab}\| = \|q_{ba}\|$,
all four Dziobek expressions agree up to sign: `dziobekRel₀ q = dziobekRel₁ q`,
`dziobekRel₂ q = -dziobekRel₁ q`, and `dziobekRel₃ q = dziobekRel₁ q`. -/
theorem dziobek_relations_algebraic_equivalence {E : Type*} [NormedAddCommGroup E]
    {q : Fin 4 → Fin 4 → E} (hq : ∀ a b, ‖q a b‖ = ‖q b a‖) :
    dziobekRel₀ q = dziobekRel₁ q ∧
      dziobekRel₂ q = -dziobekRel₁ q ∧
      dziobekRel₃ q = dziobekRel₁ q := by
  simp only [dziobekRel₀_apply, dziobekRel₁_apply, dziobekRel₂_apply, dziobekRel₃_apply,
    hq 1 0, hq 2 0, hq 3 0, hq 2 1, hq 3 1, hq 3 2]
  exact ⟨by ring, by ring, by ring⟩

/-- Corollary of `dziobek_relations_algebraic_equivalence`: Eqs. (719), (721), and (722) are
each equivalent to Eq. (720) whenever $\|q_{ab}\| = \|q_{ba}\|$. -/
theorem dziobek_relations_iff_dziobekRel₁ {E : Type*} [NormedAddCommGroup E]
    {q : Fin 4 → Fin 4 → E} (hq : ∀ a b, ‖q a b‖ = ‖q b a‖) :
    (dziobekRel₀ q = 0 ↔ dziobekRel₁ q = 0) ∧
      (dziobekRel₂ q = 0 ↔ dziobekRel₁ q = 0) ∧
      (dziobekRel₃ q = 0 ↔ dziobekRel₁ q = 0) := by
  obtain ⟨h0, h2, h3⟩ := dziobek_relations_algebraic_equivalence hq
  rw [h0, h2, h3, neg_eq_zero]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **Four-body Dziobek necessary conditions**: every non-collinear
positive-mass four-body central configuration in $\mathbb{R}^3$ satisfies all four Dziobek
relations. -/
theorem dziobek_relations_of_isCentralConfig {m : Fin 4 → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hcc : Dynamics.IsCentralConfig m r)
    (hnc : ¬ Collinear ℝ (Set.range r)) :
    dziobekRel₀ (pairPos r) = 0 ∧ dziobekRel₁ (pairPos r) = 0 ∧
      dziobekRel₂ (pairPos r) = 0 ∧ dziobekRel₃ (pairPos r) = 0 := by
  let T := {t : Fin 4 × Fin 4 × Fin 4 // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1}
  have hv : ∀ t : T, pairCross (pairPos r) t.1.1 t.1.2.1 t.1.2.2 ≠ 0 := fun t ↦
    pairCross_ne_zero_of_not_collinear_isCentralConfig_fin_four hm hcc hnc
      t.2.1 t.2.2.1 t.2.2.2
  obtain ⟨h, hh⟩ := exists_inner_ne_zero_of_ne_zero
    (fun t : T ↦ pairCross (pairPos r) t.1.1 t.1.2.1 t.1.2.2) hv
  have hQ021 : projectedPairCross (pairPos r) h 0 2 1 ≠ 0 :=
    hh ⟨(0, 2, 1), by decide, by decide, by decide⟩
  have hQ301 : projectedPairCross (pairPos r) h 3 0 1 ≠ 0 :=
    hh ⟨(3, 0, 1), by decide, by decide, by decide⟩
  have hQ231 : projectedPairCross (pairPos r) h 2 3 1 ≠ 0 :=
    hh ⟨(2, 3, 1), by decide, by decide, by decide⟩
  have hdet1 := det_gammaMatrix_eq_zero_of_isCentralConfig (by decide) (fun k ↦ (hm k).ne')
    (Dynamics.totalMass_ne_zero (by decide) hm) hcc h 1
  rw [det_gammaMatrix_one_eq (isRealizablePairConfig_pairPos r)] at hdet1
  have h1 : dziobekRel₁ (pairPos r) = 0 :=
    (mul_eq_zero.mp hdet1).resolve_right (mul_ne_zero (mul_ne_zero hQ021 hQ301) hQ231)
  obtain ⟨h0, h2, h3⟩ := dziobek_relations_algebraic_equivalence
    (q := pairPos r) (fun a b ↦ by simp only [pairPos_apply, norm_sub_rev])
  exact ⟨h0.trans h1, h1, by rw [h2, h1, neg_zero], h3.trans h1⟩

private lemma not_collinear_range_of_pairCross_ne_zero {N : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} {a b c : Fin N}
    (hcross : pairCross (pairPos r) a b c ≠ 0) :
    ¬ Collinear ℝ (Set.range r) := by
  intro hcol
  have hsub : Collinear ℝ ({r a, r b, r c} : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine hcol.subset ?_
    rintro x (rfl | rfl | rfl)
    exacts [⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩]
  exact ((pairCross_pairPos_ne_zero_iff r a b c).mp hcross) hsub

/-- **Erratum 2 counterexample (`main.tex:708`)**: writing $\det(\Gamma^3_{\alpha\beta})$
(`j = 2`) in Eq. (708) fails on an explicit non-collinear four-body configuration (with no three
bodies collinear and $\bm{h} = (0, 0, 1)$), whereas `det_gammaMatrix_one_eq` gives the valid
identity for $\det(\Gamma^2_{\alpha\beta})$ (`j = 1`). -/
theorem erratum_gamma3_vs_gamma2_counterexample :
    ∃ (r : Fin 4 → EuclideanSpace ℝ (Fin 3)) (h : EuclideanSpace ℝ (Fin 3)),
      Dynamics.IsCollisionFree r ∧
      ¬ Collinear ℝ (Set.range r) ∧
      (∀ a b c : Fin 4, a ≠ b → b ≠ c → c ≠ a → pairCross (pairPos r) a b c ≠ 0) ∧
      (gammaMatrix (pairPos r) h 2).det ≠
        dziobekRel₁ (pairPos r) *
          (projectedPairCross (pairPos r) h 0 2 1 *
            projectedPairCross (pairPos r) h 3 0 1 *
            projectedPairCross (pairPos r) h 2 3 1) := by
  let r : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![4, 0, 0],
      WithLp.toLp 2 ![-5, 12, 0], WithLp.toLp 2 ![9, 12, 0]]
  let h : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hnorm_sq : ∀ a b : Fin 4,
      ‖pairPos r a b‖ ^ 2 =
        (r a 0 - r b 0) ^ 2 + (r a 1 - r b 1) ^ 2 + (r a 2 - r b 2) ^ 2 := fun a b ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [pairPos_apply, Fin.sum_univ_three]
  have hnorm_val : ∀ (a b : Fin 4) (d : ℝ), 0 ≤ d → ‖pairPos r a b‖ ^ 2 = d ^ 2 →
      ‖pairPos r a b‖ = d := fun a b d hd hsq ↦
    (sq_eq_sq₀ (norm_nonneg _) hd).mp hsq
  have hn01 : ‖pairPos r 0 1‖ = 4 :=
    hnorm_val 0 1 4 (by norm_num) (by rw [hnorm_sq]; simp [r])
  have hn02 : ‖pairPos r 0 2‖ = 13 :=
    hnorm_val 0 2 13 (by norm_num) (by rw [hnorm_sq]; simp [r]; norm_num)
  have hn03 : ‖pairPos r 0 3‖ = 15 :=
    hnorm_val 0 3 15 (by norm_num) (by rw [hnorm_sq]; simp [r]; norm_num)
  have hn12 : ‖pairPos r 1 2‖ = 15 :=
    hnorm_val 1 2 15 (by norm_num) (by rw [hnorm_sq]; simp [r]; norm_num)
  have hn13 : ‖pairPos r 1 3‖ = 13 :=
    hnorm_val 1 3 13 (by norm_num) (by rw [hnorm_sq]; simp [r]; norm_num)
  have hn23 : ‖pairPos r 2 3‖ = 14 :=
    hnorm_val 2 3 14 (by norm_num) (by rw [hnorm_sq]; simp [r]; norm_num)
  have hcf : Dynamics.IsCollisionFree r := Dynamics.isCollisionFree_iff.mpr fun a b hab heq ↦ by
    have hsq : ‖pairPos r a b‖ ^ 2 = 0 := by simp [pairPos_apply, heq]
    rw [hnorm_sq] at hsq
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | simp [r] at hsq
    all_goals norm_num at hsq
  have hQ_z : ∀ a b c : Fin 4,
      projectedPairCross (pairPos r) h a b c =
        (r a 0 - r b 0) * (r b 1 - r c 1) - (r a 1 - r b 1) * (r b 0 - r c 0) := by
    intro a b c
    rw [projectedPairCross_def, pairCross_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_three]
    simp [h, EuclideanSpace.ofLp_cross, crossProduct, pairPos_apply]
    ring
  have hcross_ne : ∀ a b c : Fin 4, a ≠ b → b ≠ c → c ≠ a →
      pairCross (pairPos r) a b c ≠ 0 := by
    intro a b c hab hbc hca hz
    have hz' : projectedPairCross (pairPos r) h a b c = 0 := by
      rw [projectedPairCross_def, hz, inner_zero_left]
    rw [hQ_z] at hz'
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact hab rfl | exact hbc rfl | exact hca rfl | simp [r] at hz'
    all_goals norm_num at hz'
  have hnc : ¬ Collinear ℝ (Set.range r) :=
    not_collinear_range_of_pairCross_ne_zero (hcross_ne 0 1 2 (by decide) (by decide) (by decide))
  refine ⟨r, h, hcf, hnc, hcross_ne, ?_⟩
  rw [det_gammaMatrix_two_eq (isRealizablePairConfig_pairPos r)]
  obtain ⟨_, h2eq, _⟩ := dziobek_relations_algebraic_equivalence
    (q := pairPos r) (fun a b ↦ by simp only [pairPos_apply, norm_sub_rev])
  rw [h2eq]
  have hQ021 : projectedPairCross (pairPos r) h 0 2 1 = -48 := by
    rw [hQ_z]; simp [r]; norm_num
  have hQ301 : projectedPairCross (pairPos r) h 3 0 1 = 48 := by
    rw [hQ_z]; simp [r]; norm_num
  have hQ231 : projectedPairCross (pairPos r) h 2 3 1 = -168 := by
    rw [hQ_z]; simp [r]; norm_num
  have hQ302 : projectedPairCross (pairPos r) h 3 0 2 = -168 := by
    rw [hQ_z]; simp [r]; norm_num
  have hQ012 : projectedPairCross (pairPos r) h 0 1 2 = 48 := by
    rw [hQ_z]; simp [r]; norm_num
  have hQ132 : projectedPairCross (pairPos r) h 1 3 2 = 168 := by
    rw [hQ_z]; simp [r]; norm_num
  have hsym : ∀ u v : Fin 4, ‖pairPos r v u‖ = ‖pairPos r u v‖ :=
    fun u v ↦ by simp [pairPos_apply, norm_sub_rev]
  have hdz1 : dziobekRel₁ (pairPos r) =
      (1 / (13 : ℝ) ^ 3 - 1 / 15 ^ 3) * (1 / 15 ^ 3 - 1 / 4 ^ 3) * (1 / 14 ^ 3 - 1 / 13 ^ 3) -
        (1 / 15 ^ 3 - 1 / 13 ^ 3) * (1 / 13 ^ 3 - 1 / 4 ^ 3) * (1 / 14 ^ 3 - 1 / 15 ^ 3) := by
    rw [dziobekRel₁_apply, hsym 1 2, hsym 0 3, hsym 1 3, hsym 0 2, hsym 2 3,
      hn01, hn02, hn03, hn12, hn13, hn23]
  rw [hQ021, hQ301, hQ231, hQ302, hQ012, hQ132, hdz1]
  norm_num

/-- **Non-vacuity witness**: a regular tetrahedron in $\mathbb{R}^3$ with unit masses is
non-collinear, central, and satisfies all four Dziobek relations. -/
theorem exists_noncollinear_isCentralConfig_dziobek_fin_four :
    ∃ (m : Fin 4 → ℝ) (r : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧
      Dynamics.IsCentralConfig m r ∧
      ¬ Collinear ℝ (Set.range r) ∧
      dziobekRel₀ (pairPos r) = 0 ∧ dziobekRel₁ (pairPos r) = 0 ∧
      dziobekRel₂ (pairPos r) = 0 ∧ dziobekRel₃ (pairPos r) = 0 := by
  let m : Fin 4 → ℝ := fun _ ↦ 1
  let r : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1],
      WithLp.toLp 2 ![-1, 1, -1], WithLp.toLp 2 ![-1, -1, 1]]
  have hm : ∀ k : Fin 4, 0 < m k := fun _ ↦ zero_lt_one
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hdist_sq : ∀ i j : Fin 4, i ≠ j → ‖r i - r j‖ ^ 2 = 8 := by
    intro i j hij
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | (simp [r, Fin.sum_univ_three]; norm_num)
  have hcf : Dynamics.IsCollisionFree r := Dynamics.isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h0 := hdist_sq i j hij
    rw [heq, sub_self, norm_zero] at h0
    norm_num at h0
  have hdist_eq : ∀ i j : Fin 4, i ≠ j → ‖r i - r j‖ = ‖r 0 - r 1‖ := fun i j hij ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hdist_sq i j hij).trans (hdist_sq 0 1 (by decide)).symm)
  have hcc : Dynamics.IsCentralConfig m r := by
    refine Dynamics.isCentralConfig_iff.mpr ⟨Dynamics.totalMass m / ‖r 0 - r 1‖ ^ 3,
      (Dynamics.isCentralConfigWith_iff_pairwise hM).mpr ⟨hcf, fun k ↦ ?_⟩⟩
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [hdist_eq k j hkj, div_div_cancel_left₀ hM, one_div, sub_self, mul_zero, zero_smul]
  have hnc : ¬ Collinear ℝ (Set.range r) := by
    refine not_collinear_range_of_pairCross_ne_zero (a := 0) (b := 1) (c := 2) fun hz ↦ ?_
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    simp [pairCross_apply, pairPos_apply, r, EuclideanSpace.ofLp_cross, crossProduct] at h0
    norm_num at h0
  obtain ⟨h0, h1, h2, h3⟩ := dziobek_relations_of_isCentralConfig hm hcc hnc
  exact ⟨m, r, hm, hcc, hnc, h0, h1, h2, h3⟩

/-- **Non-sufficiency witness (`main.tex:728`)**: the unit square with positive unequal masses
`(1, 2, 1, 1)` is non-collinear and satisfies all four Dziobek relations, yet is not a central
configuration. -/
theorem exists_dziobek_not_isCentralConfig_fin_four :
    ∃ (m : Fin 4 → ℝ) (r : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧
      Dynamics.IsCollisionFree r ∧
      ¬ Collinear ℝ (Set.range r) ∧
      dziobekRel₀ (pairPos r) = 0 ∧ dziobekRel₁ (pairPos r) = 0 ∧
      dziobekRel₂ (pairPos r) = 0 ∧ dziobekRel₃ (pairPos r) = 0 ∧
      ¬ Dynamics.IsCentralConfig m r := by
  let m : Fin 4 → ℝ := ![1, 2, 1, 1]
  let r : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
      WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 1, 0]]
  have hm : ∀ k : Fin 4, 0 < m k := by
    intro k
    fin_cases k <;> norm_num [m]
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hnorm_sq : ∀ a b : Fin 4,
      ‖pairPos r a b‖ ^ 2 =
        (r a 0 - r b 0) ^ 2 + (r a 1 - r b 1) ^ 2 + (r a 2 - r b 2) ^ 2 := fun a b ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [pairPos_apply, Fin.sum_univ_three]
  have hn_one : ∀ a b : Fin 4, ‖pairPos r a b‖ ^ 2 = 1 → ‖pairPos r a b‖ = 1 :=
    fun a b hsq ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hn01 : ‖pairPos r 0 1‖ = 1 :=
    hn_one 0 1 (by rw [hnorm_sq]; simp [r])
  have hn10 : ‖pairPos r 1 0‖ = 1 := by simpa [pairPos_apply, norm_sub_rev] using hn01
  have hn12 : ‖pairPos r 1 2‖ = 1 :=
    hn_one 1 2 (by rw [hnorm_sq]; simp [r])
  have hn21 : ‖pairPos r 2 1‖ = 1 := by simpa [pairPos_apply, norm_sub_rev] using hn12
  have hn23 : ‖pairPos r 2 3‖ = 1 :=
    hn_one 2 3 (by rw [hnorm_sq]; simp [r])
  have hn30 : ‖pairPos r 3 0‖ = 1 :=
    hn_one 3 0 (by rw [hnorm_sq]; simp [r])
  have hsq02 : ‖pairPos r 0 2‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [r]; norm_num
  have hsq13 : ‖pairPos r 1 3‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [r]; norm_num
  have hn13_eq : ‖pairPos r 1 3‖ = ‖pairPos r 0 2‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq13.trans hsq02.symm)
  have hcf : Dynamics.IsCollisionFree r := Dynamics.isCollisionFree_iff.mpr fun a b hab heq ↦ by
    have hsq : ‖pairPos r a b‖ ^ 2 = 0 := by simp [pairPos_apply, heq]
    rw [hnorm_sq] at hsq
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | simp [r] at hsq
  have hnc : ¬ Collinear ℝ (Set.range r) := by
    refine not_collinear_range_of_pairCross_ne_zero (a := 0) (b := 1) (c := 2) fun hz ↦ ?_
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hz
    simp [pairCross_apply, pairPos_apply, r, EuclideanSpace.ofLp_cross, crossProduct] at h2
  have hdz0 : dziobekRel₀ (pairPos r) = 0 := by
    rw [dziobekRel₀_def]
    have hA210 : mutualInvCubeDiff (pairPos r) 2 1 0 = 0 := by
      rw [mutualInvCubeDiff_apply, hn21, hn10, sub_self]
    have hA230 : mutualInvCubeDiff (pairPos r) 2 3 0 = 0 := by
      rw [mutualInvCubeDiff_apply, hn23, hn30, sub_self]
    rw [hA210, hA230]
    ring
  obtain ⟨h0eq, h2eq, h3eq⟩ := dziobek_relations_algebraic_equivalence
    (q := pairPos r) (fun a b ↦ by simp only [pairPos_apply, norm_sub_rev])
  have hdz1 : dziobekRel₁ (pairPos r) = 0 := h0eq.symm.trans hdz0
  have hdz2 : dziobekRel₂ (pairPos r) = 0 := by rw [h2eq, hdz1, neg_zero]
  have hdz3 : dziobekRel₃ (pairPos r) = 0 := h3eq.trans hdz1
  refine ⟨m, r, hm, hcf, hnc, hdz0, hdz1, hdz2, hdz3, ?_⟩
  intro hcc
  have hsum := cceq_vector_eq_zero_of_isCentralConfig hM hcc 0 3
  have hset : (Finset.univ.erase (0 : Fin 4)).erase 3 = {1, 2} := by decide
  rw [hset, Finset.sum_pair (by decide)] at hsum
  have hz := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hsum
  have hQ013 : pairCross (pairPos r) 0 1 3 2 = 1 := by
    simp [pairCross_apply, pairPos_apply, r, EuclideanSpace.ofLp_cross, crossProduct]
  have hQ023 : pairCross (pairPos r) 0 2 3 2 = 1 := by
    simp [pairCross_apply, pairPos_apply, r, EuclideanSpace.ofLp_cross, crossProduct]
  have hA013 : mutualInvCubeDiff (pairPos r) 0 1 3 = 1 - 1 / ‖pairPos r 0 2‖ ^ 3 := by
    rw [mutualInvCubeDiff_apply, hn01, hn13_eq]; ring
  have hA023 : mutualInvCubeDiff (pairPos r) 0 2 3 = 1 / ‖pairPos r 0 2‖ ^ 3 - 1 := by
    rw [mutualInvCubeDiff_apply, hn23]; ring
  have hm1 : m 1 = 2 := rfl
  have hm2 : m 2 = 1 := rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    hQ013, hQ023, hA013, hA023, hm1, hm2] at hz
  have hd02_ne : ‖pairPos r 0 2‖ ≠ 0 := by
    intro h0; rw [h0] at hsq02; norm_num at hsq02
  have hd02_3_ne : ‖pairPos r 0 2‖ ^ 3 ≠ 0 := pow_ne_zero 3 hd02_ne
  have hinv_eq : 1 / ‖pairPos r 0 2‖ ^ 3 = 1 := by linarith
  have hcube : ‖pairPos r 0 2‖ ^ 3 = 1 := ((div_eq_one_iff_eq hd02_3_ne).mp hinv_eq).symm
  have hpow6 : (‖pairPos r 0 2‖ ^ 2) ^ 3 = (‖pairPos r 0 2‖ ^ 3) ^ 2 := by ring
  rw [hsq02, hcube] at hpow6
  norm_num at hpow6

end FinFourDziobek

end Papers.arxiv_2410_14736
