module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Mitsuki Hanada, Max Hlavacek,
John Lentfer, Andrés R. Vindas-Meléndez, and Katie Waddle, "Polyhedral geometry of refined
q,t-Catalan numbers", arXiv:2407.21226 (v1), https://arxiv.org/abs/2407.21226 (Journal of
Combinatorics 17 (2026), no. 2, 179-221). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2407.21226/README.md.
-/

public import Papers.arxiv_2407_21226.Background
public import PaperLib.Geometry.Convex.IntegerPointTransform.GeneratingFunction

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral Cone Decomposition and Generating Function for $(k_1, k_2, k_3)$-Dyck Paths

This module formalizes Section 3 of Beck, Hanada, Hlavacek, Lentfer, Vindas-Meléndez, and Waddle
(`arXiv:2407.21226v1`) under standard Lean axioms:
* **5D parameter cone**: `threePartValidSet` and `threePartSigmaEquiv`.
* **Simplicial subcones**: `coneC1`, `coneC2`, `coneC3`, `coneC12`, unweighted integer-point
  transforms, disjoint tiling $C_3 \cap \mathbb{Z}^5 = A \sqcup B$, and series $F_1, F_2, F_3,
  F_{1 \cap 2}$.
* **Rational generating function and $q,t$-symmetry**: `thm_k1k2k3_mul_denom`, `thm_k1k2k3_eq`,
  and $q,t$-symmetry for two- and three-part vectors and partitions.

## Main declarations
* `Papers.«arxiv-2407.21226».threePartValidSet`, `Papers.«arxiv-2407.21226».threePartSigmaEquiv`
* `Papers.«arxiv-2407.21226».coneC1`, `Papers.«arxiv-2407.21226».coneC2`,
  `Papers.«arxiv-2407.21226».coneC3`, `Papers.«arxiv-2407.21226».coneC12`
* `Papers.«arxiv-2407.21226».threePartGenSeries`,
  `Papers.«arxiv-2407.21226».thm_k1k2k3_mul_denom`, `Papers.«arxiv-2407.21226».thm_k1k2k3_eq`
* `Papers.«arxiv-2407.21226».refinedQtCatalan_threePart_symm`,
  `Papers.«arxiv-2407.21226».refinedQtCatalan_twoPart_symm`,
  `Papers.«arxiv-2407.21226».partitionQtCatalan_len_two_symm`,
  `Papers.«arxiv-2407.21226».partitionQtCatalan_len_three_symm`

## Source correspondence
* `\label{eq: ineq1}`–`\label{eq: ineq3}` (lines 678–684) — `threePartValidSet`,
  `threePartSigmaEquiv`.
* `\label{subsec: cone C_1}`, `\label{subsec: cone C_2}` (lines 740–823) — `coneC1`, `coneC2`,
  `isUnimodular_coneC1`, `isUnimodular_coneC2`, `latticePoints_coneC1`, `latticePoints_coneC2`,
  `intPointTransform_coneC1`, `intPointTransform_coneC2`, `seriesF1_mul_denom`,
  `seriesF2_mul_denom`, `erratum_sec3_coneC2_ineq_witness`.
* `\label{subsec: cone C_3}`, `\label{eq:c3intpttransf}` (lines 825–942) — `coneC3`,
  `not_isUnimodular_coneC3`, `latticePoints_coneC3`, `parLatticePoints_coneC3`,
  `intPointTransform_coneC3`, `coneC3SetA`, `coneC3SetB`, `area_and_bounce_coneC3SetA`,
  `area_and_bounce_coneC3SetB`, `seriesF3A_mul_denom`, `seriesF3B_mul_denom`,
  `seriesF3_eq_add_and_mul_denom`.
* `\label{thm:k1k2k3}` & corollaries (lines 468–471, 661–670, 944–968) — `coneC12`,
  `seriesF12_mul_denom`, `erratum_sec3_line963_intersection_denom_witness`,
  `threePartGenSeries_eq_inclusion_exclusion`, `thm_k1k2k3_mul_denom`, `thm_k1k2k3_eq`,
  `refinedQtCatalanPoly_threePart_symm`, `refinedQtCatalan_threePart_symm`,
  `refinedQtCatalan_twoPart_symm`, `partitionQtCatalan_len_two_symm`,
  `partitionQtCatalan_len_three_symm`.
-/

public section

namespace Papers.arxiv_2407_21226

open Combinatorics Convex

section ValidCone

/-- Valid lattice parameter set $\{(k_1, k_2, k_3, r_2, r_3) \in \mathbb{Z}^5 \mid
k_1, k_2, k_3 \ge 0,\; 0 \le r_2 \le k_1,\; 0 \le r_3 \le r_2 + k_2\}$. -/
def threePartValidSet : Set (Fin 5 → ℤ) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ 0 ≤ p 3 ∧ p 3 ≤ p 0 ∧ 0 ≤ p 4 ∧ p 4 ≤ p 3 + p 1}

/-- Definitional unfolding of `threePartValidSet`. -/
theorem threePartValidSet_def :
    threePartValidSet =
      {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ 0 ≤ p 3 ∧ p 3 ≤ p 0 ∧ 0 ≤ p 4 ∧ p 4 ≤ p 3 + p 1} := by
  rfl

/-- Membership characterization for `threePartValidSet`. -/
@[simp, grind =]
theorem mem_threePartValidSet_iff {p : Fin 5 → ℤ} :
    p ∈ threePartValidSet ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ 0 ≤ p 3 ∧ p 3 ≤ p 0 ∧ 0 ≤ p 4 ∧ p 4 ≤ p 3 + p 1 := Iff.rfl

private lemma isRedRankSeq_threePart_of_mem {p : Fin 5 → ℤ} (hp : p ∈ threePartValidSet) :
    IsRedRankSeq ![(p 0).toNat, (p 1).toNat, (p 2).toNat] ![0, (p 3).toNat, (p 4).toNat] := by
  rcases hp with ⟨h0, h1, _, h3, h30, h4, h431⟩
  rw [isRedRankSeq_iff]; refine ⟨fun _ ↦ rfl, fun j hj ↦ ?_⟩
  match j with
  | 0 => change (p 3).toNat ≤ 0 + (p 0).toNat; omega
  | 1 => change (p 4).toNat ≤ (p 3).toNat + (p 1).toNat; omega
  | n + 2 => omega

private lemma vec_mem_threePartValidSet {k : Fin 3 → ℕ} (D : KDyckPath k) :
    ![(k 0 : ℤ), (k 1 : ℤ), (k 2 : ℤ), (D.redRank 1 : ℤ), (D.redRank 2 : ℤ)] ∈
      threePartValidSet := by
  have h0 : D.redRank 0 = 0 := D.redRank_zero (by decide)
  have h1 : D.redRank 1 ≤ D.redRank 0 + k 0 := D.redRank_succ_le (j := 0) (by decide)
  have h2 : D.redRank 2 ≤ D.redRank 1 + k 1 := D.redRank_succ_le (j := 1) (by decide)
  simp only [mem_threePartValidSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma kDyckPath_eq_of_redRank {m : ℕ} {k : Fin m → ℕ} {D₁ D₂ : KDyckPath k}
    (h : ∀ i, D₁.redRank i = D₂.redRank i) : D₁ = D₂ :=
  (KDyckPath.redRankEquiv k).injective (Subtype.ext (funext h))

private lemma sigma_threePart_eq {k₁ k₂ : Fin 3 → ℕ} {D₁ : KDyckPath k₁} {D₂ : KDyckPath k₂}
    (hk : k₁ = k₂) (hr : ∀ i, D₁.redRank i = D₂.redRank i) :
    (⟨k₁, D₁⟩ : Σ k, KDyckPath k) = ⟨k₂, D₂⟩ := by
  subst hk; congr 1; exact kDyckPath_eq_of_redRank hr

/-- Explicit bijection between `(Σ k : Fin 3 → ℕ, KDyckPath k)` and `threePartValidSet`. -/
def threePartSigmaEquiv : (Σ k : Fin 3 → ℕ, KDyckPath k) ≃ threePartValidSet where
  toFun s := ⟨_, vec_mem_threePartValidSet s.2⟩
  invFun p := ⟨![(p.1 0).toNat, (p.1 1).toNat, (p.1 2).toNat],
    KDyckPath.ofRedRank _ ![0, (p.1 3).toNat, (p.1 4).toNat] (isRedRankSeq_threePart_of_mem p.2)⟩
  left_inv := fun ⟨_, D⟩ ↦ sigma_threePart_eq (by ext i; fin_cases i <;> simp) fun i ↦ by
    dsimp only; rw [KDyckPath.redRank_ofRedRank]
    fin_cases i <;> [exact (D.redRank_zero (by decide)).symm; exact Int.toNat_natCast _;
      exact Int.toNat_natCast _]
  right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ ↦ by
    apply Subtype.ext; ext i; dsimp only; rw [KDyckPath.redRank_ofRedRank]
    fin_cases i <;> simp <;> omega

/-- Step-length projection `deg (k₁, k₂, k₃, r₂, r₃) = (k₁, k₂, k₃)` on `ℤ^5`. -/
def threePartDeg (p : Fin 5 → ℤ) : Fin 3 → ℕ := ![(p 0).toNat, (p 1).toNat, (p 2).toNat]

/-- Definitional unfolding of `threePartDeg`. -/
theorem threePartDeg_def (p : Fin 5 → ℤ) :
    threePartDeg p = ![(p 0).toNat, (p 1).toNat, (p 2).toNat] := by rfl

/-- Weight $q^{r_2 + r_3} t^{\mathrm{bounce}(k_1, k_2, r_2, r_3)} \in \mathbb{Z}[q, t]$. -/
noncomputable def threePartWeight (p : Fin 5 → ℤ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ (p 3 + p 4).toNat *
    MvPolynomial.X 1 ^ (bounceThreePart (p 0) (p 1) (p 3) (p 4)).toNat

/-- Definitional unfolding of `threePartWeight`. -/
theorem threePartWeight_def (p : Fin 5 → ℤ) :
    threePartWeight p = MvPolynomial.X 0 ^ (p 3 + p 4).toNat *
      MvPolynomial.X 1 ^ (bounceThreePart (p 0) (p 1) (p 3) (p 4)).toNat := by rfl

/-- Finiteness of degree fibers of `threePartValidSet` under `threePartDeg`. -/
theorem hasFiniteDegFibers_threePartValidSet :
    HasFiniteDegFibers threePartValidSet threePartDeg := by
  rw [hasFiniteDegFibers_iff]; intro e
  let B : Finset (Fin 5 → ℤ) := (Finset.range (e 0 + 1) ×ˢ Finset.range (e 0 + e 1 + 1)).image
    fun pair : ℕ × ℕ ↦ ![(e 0 : ℤ), (e 1 : ℤ), (e 2 : ℤ), (pair.1 : ℤ), (pair.2 : ℤ)]
  refine B.finite_toSet.subset fun p ⟨⟨h0, h1, h2, h3, h30, h4, h431⟩, hdeg⟩ ↦ ?_
  have he0 := congrFun hdeg 0; have he1 := congrFun hdeg 1; have he2 := congrFun hdeg 2
  simp only [threePartDeg_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at he0 he1 he2
  change p ∈ (B : Set (Fin 5 → ℤ)); rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨((p 3).toNat, (p 4).toNat), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩, by ext i; fin_cases i <;> simp <;> omega⟩

end ValidCone

section Cones

private def gensC1 : Fin 5 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 0, 0, 1, 1], ![1, 1, 0, 1, 0]]
private def gensC2 : Fin 5 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![1, 1, 0, 1, 0], ![0, 1, 0, 0, 1]]
private def gensC3 : Fin 5 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![1, 1, 0, 1, 0], ![1, 0, 0, 1, 1], ![0, 1, 0, 0, 1]]
private def gensC12 : Fin 3 → Fin 5 → ℤ := ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![1, 1, 0, 1, 0]]

private lemma det_gensC1 : (Matrix.of fun i j ↦ gensC1 j i).det = -1 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, gensC1,
    Matrix.of_apply, Matrix.submatrix_apply, Fin.succAbove, Matrix.cons_val_zero]; norm_num
private lemma det_gensC2 : (Matrix.of fun i j ↦ gensC2 j i).det = 1 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, gensC2,
    Matrix.of_apply, Matrix.submatrix_apply, Fin.succAbove, Matrix.cons_val_zero]; norm_num
private lemma det_gensC3 : (Matrix.of fun i j ↦ gensC3 j i).det = -2 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, gensC3,
    Matrix.of_apply, Matrix.submatrix_apply, Fin.succAbove, Matrix.cons_val_zero]; norm_num

private lemma cone5_coord {C : HalfOpenSimplicialCone 5 5} (ha : C.apex = 0)
    {p : Fin 5 → ℤ} {lam : Fin 5 → ℝ}
    (hp : intToReal p = C.apex + ∑ j, lam j • C.genReal j) (i : Fin 5) :
    (p i : ℝ) = lam 0 * C.gens 0 i + lam 1 * C.gens 1 i + lam 2 * C.gens 2 i +
      lam 3 * C.gens 3 i + lam 4 * C.gens 4 i := by
  simpa [ha, intToReal_apply, Fin.sum_univ_five, HalfOpenSimplicialCone.genReal_apply]
    using congrFun hp i

private lemma real_le_iff {a b : ℤ} : (a : ℝ) ≤ (b : ℝ) ↔ a ≤ b := Int.cast_le
private lemma real_lt_iff {a b : ℤ} : (a : ℝ) < (b : ℝ) ↔ a < b := Int.cast_lt
private lemma real_nonneg_iff {a : ℤ} : (0 : ℝ) ≤ (a : ℝ) ↔ 0 ≤ a := by
  rw [← Int.cast_zero, Int.cast_le]
private lemma real_pos_iff {a : ℤ} : (0 : ℝ) < (a : ℝ) ↔ 0 < a := by
  rw [← Int.cast_zero, Int.cast_lt]
private lemma mem_valid_of_real {p : Fin 5 → ℤ} (h0 : (0 : ℝ) ≤ p 0) (h1 : (0 : ℝ) ≤ p 1)
    (h2 : (0 : ℝ) ≤ p 2) (h3 : (0 : ℝ) ≤ p 3) (h30 : (p 3 : ℝ) ≤ p 0) (h4 : (0 : ℝ) ≤ p 4)
    (h431 : (p 4 : ℝ) ≤ (p 3 : ℝ) + p 1) : p ∈ threePartValidSet :=
  ⟨real_nonneg_iff.mp h0, real_nonneg_iff.mp h1, real_nonneg_iff.mp h2, real_nonneg_iff.mp h3,
    real_le_iff.mp h30, real_nonneg_iff.mp h4, real_le_iff.mp (by push_cast; exact h431)⟩
private lemma int_eq_zero_of_real {z : ℤ} (h0 : (0 : ℝ) ≤ z) (h1 : (z : ℝ) < 1) : z = 0 := by
  have a : 0 ≤ z := real_nonneg_iff.mp h0
  have b : z < 1 := real_lt_iff.mp (by simpa using h1); omega
private lemma int_eq_one_of_real {z : ℤ} (h0 : (0 : ℝ) < z) (h1 : (z : ℝ) < 2) : z = 1 := by
  have a : 0 < z := real_pos_iff.mp h0
  have b : z < 2 := real_lt_iff.mp (by simpa [(by norm_num : ((2 : ℤ) : ℝ) = 2)] using h1); omega

/-- Closed simplicial cone $C_1 \subset \mathbb{R}^5$. -/
def coneC1 : HalfOpenSimplicialCone 5 5 where
  apex := 0; gens := gensC1; isOpen := fun _ ↦ false
  linIndep := linearIndependent_of_det_ne_zero gensC1 (by rw [det_gensC1]; decide)

/-- Closed simplicial cone $C_2 \subset \mathbb{R}^5$. -/
def coneC2 : HalfOpenSimplicialCone 5 5 where
  apex := 0; gens := gensC2; isOpen := fun _ ↦ false
  linIndep := linearIndependent_of_det_ne_zero gensC2 (by rw [det_gensC2]; decide)

/-- Half-open simplicial cone $C_3 \subset \mathbb{R}^5$ with rays $3, 4$ open. -/
def coneC3 : HalfOpenSimplicialCone 5 5 where
  apex := 0; gens := gensC3; isOpen := ![false, false, false, true, true]
  linIndep := linearIndependent_of_det_ne_zero gensC3 (by rw [det_gensC3]; decide)

/-- Closed 3-ray simplicial intersection cone $C_{1 \cap 2} \subset \mathbb{R}^5$. -/
def coneC12 : HalfOpenSimplicialCone 5 3 where
  apex := 0; gens := gensC12; isOpen := fun _ ↦ false
  linIndep := by
    rw [Fintype.linearIndependent_iff]; intro g hg j
    have h0 := congrFun hg 0; have h1 := congrFun hg 1; have h2 := congrFun hg 2
    norm_num [Fin.sum_univ_three, gensC12] at h0 h1 h2
    have hz : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := ⟨by linarith, by linarith, by linarith⟩
    fin_cases j <;> [exact hz.1; exact hz.2.1; exact hz.2.2]

/-- Cone $C_1$ is unimodular ($|\det| = 1$). -/
theorem isUnimodular_coneC1 : coneC1.IsUnimodular := by
  rw [HalfOpenSimplicialCone.isUnimodular_def]; dsimp only [coneC1]; rw [det_gensC1]; decide

/-- Fundamental parallelepiped of $C_1$ contains only the origin. -/
theorem parLatticePoints_coneC1 : coneC1.parLatticePoints = {0} := by
  rw [coneC1.parLatticePoints_eq_singleton_of_isUnimodular isUnimodular_coneC1 rfl]; simp [coneC1]

/-- Cone $C_2$ is unimodular ($|\det| = 1$). -/
theorem isUnimodular_coneC2 : coneC2.IsUnimodular := by
  rw [HalfOpenSimplicialCone.isUnimodular_def]; dsimp only [coneC2]; rw [det_gensC2]; decide

/-- Fundamental parallelepiped of $C_2$ contains only the origin. -/
theorem parLatticePoints_coneC2 : coneC2.parLatticePoints = {0} := by
  rw [coneC2.parLatticePoints_eq_singleton_of_isUnimodular isUnimodular_coneC2 rfl]; simp [coneC2]

/-- Cone $C_3$ is not unimodular ($|\det| = 2 \ne 1$). -/
theorem not_isUnimodular_coneC3 : ¬ coneC3.IsUnimodular := by
  rw [HalfOpenSimplicialCone.isUnimodular_def]; dsimp only [coneC3]; rw [det_gensC3]; decide

/-- Lattice points of $C_1$ coincide with points in `threePartValidSet` satisfying $r_2 \ge k_2$
and $r_2 + k_2 - r_3 \ge 2 k_2$. -/
theorem latticePoints_coneC1 :
    coneC1.latticePoints =
      {p ∈ threePartValidSet | p 1 ≤ p 3 ∧ 2 * p 1 ≤ p 3 + p 1 - p 4} := by
  ext p; simp only [HalfOpenSimplicialCone.mem_latticePoints_iff,
    HalfOpenSimplicialCone.mem_toSet_iff]
  refine ⟨fun ⟨lam, hl, hp⟩ ↦ ?_, fun ⟨⟨h0, h1, h2, h3, h30, h4, h431⟩, hr, hb⟩ ↦ ?_⟩
  · have c := cone5_coord (C := coneC1) rfl hp
    have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4
    norm_num [coneC1, gensC1] at c0 c1 c2 c3 c4
    have l0 : 0 ≤ lam 0 := by simpa [coneC1] using hl 0
    have l1 : 0 ≤ lam 1 := by simpa [coneC1] using hl 1
    have l2 : 0 ≤ lam 2 := by simpa [coneC1] using hl 2
    have l3 : 0 ≤ lam 3 := by simpa [coneC1] using hl 3
    have l4 : 0 ≤ lam 4 := by simpa [coneC1] using hl 4
    exact ⟨mem_valid_of_real (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith), real_le_iff.mp (by linarith),
      real_le_iff.mp (by push_cast; linarith)⟩
  · refine ⟨![((p 0 - p 3 : ℤ) : ℝ), ↑(p 2), ↑(p 3 - p 1 - p 4), ↑(p 4), ↑(p 1)], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> change (0 : ℝ) ≤ _ <;> [exact real_nonneg_iff.mpr (by omega);
        exact real_nonneg_iff.mpr h2; exact real_nonneg_iff.mpr (by omega);
        exact real_nonneg_iff.mpr h4; exact real_nonneg_iff.mpr h1]
    · ext i; (fin_cases i <;>
        simp [intToReal_apply, Fin.sum_univ_five, HalfOpenSimplicialCone.genReal_apply,
          coneC1, gensC1]); ring

/-- Lattice points of $C_2$ coincide with points in `threePartValidSet` satisfying $r_2 \le k_2$
and $r_2 + k_2 - r_3 \ge 2 r_2$. -/
theorem latticePoints_coneC2 :
    coneC2.latticePoints =
      {p ∈ threePartValidSet | p 3 ≤ p 1 ∧ 2 * p 3 ≤ p 3 + p 1 - p 4} := by
  ext p; simp only [HalfOpenSimplicialCone.mem_latticePoints_iff,
    HalfOpenSimplicialCone.mem_toSet_iff]
  refine ⟨fun ⟨lam, hl, hp⟩ ↦ ?_, fun ⟨⟨h0, h1, h2, h3, h30, h4, h431⟩, hr, hb⟩ ↦ ?_⟩
  · have c := cone5_coord (C := coneC2) rfl hp
    have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4
    norm_num [coneC2, gensC2] at c0 c1 c2 c3 c4
    have l0 : 0 ≤ lam 0 := by simpa [coneC2] using hl 0
    have l1 : 0 ≤ lam 1 := by simpa [coneC2] using hl 1
    have l2 : 0 ≤ lam 2 := by simpa [coneC2] using hl 2
    have l3 : 0 ≤ lam 3 := by simpa [coneC2] using hl 3
    have l4 : 0 ≤ lam 4 := by simpa [coneC2] using hl 4
    exact ⟨mem_valid_of_real (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith), real_le_iff.mp (by linarith),
      real_le_iff.mp (by push_cast; linarith)⟩
  · refine ⟨![((p 0 - p 3 : ℤ) : ℝ), ↑(p 1 - p 3 - p 4), ↑(p 2), ↑(p 3), ↑(p 4)], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> change (0 : ℝ) ≤ _ <;> [exact real_nonneg_iff.mpr (by omega);
        exact real_nonneg_iff.mpr (by omega); exact real_nonneg_iff.mpr h2;
        exact real_nonneg_iff.mpr h3; exact real_nonneg_iff.mpr h4]
    · ext i; (fin_cases i <;>
        simp [intToReal_apply, Fin.sum_univ_five, HalfOpenSimplicialCone.genReal_apply,
          coneC2, gensC2]); ring

/-- Positive $(1, 2, 1)$-Dyck path witness `p = ![1, 2, 1, 0, 0] ∈ coneC2.latticePoints` showing
that $r_2 \le k_2$ and $r_2 + k_2 - r_3 \ge 2 r_2$ hold whereas $r_2 + k_2 - r_3 \ge 2 k_2$
fails. -/
theorem erratum_sec3_coneC2_ineq_witness :
    let p : Fin 5 → ℤ := ![1, 2, 1, 0, 0]
    p ∈ coneC2.latticePoints ∧ 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧
      p 3 ≤ p 1 ∧ 2 * p 3 ≤ p 3 + p 1 - p 4 ∧ ¬ (2 * p 1 ≤ p 3 + p 1 - p 4) := by
  dsimp only; rw [latticePoints_coneC2]
  exact ⟨⟨by rw [mem_threePartValidSet_iff]; decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Lattice points of $C_3$ coincide with points in `threePartValidSet` satisfying
$r_2 + k_2 - r_3 < 2 k_2$ and $r_2 + k_2 - r_3 < 2 r_2$. -/
theorem latticePoints_coneC3 :
    coneC3.latticePoints =
      {p ∈ threePartValidSet | p 3 + p 1 - p 4 < 2 * p 1 ∧ p 3 + p 1 - p 4 < 2 * p 3} := by
  ext p; simp only [HalfOpenSimplicialCone.mem_latticePoints_iff,
    HalfOpenSimplicialCone.mem_toSet_iff]
  refine ⟨fun ⟨lam, hl, hp⟩ ↦ ?_, fun ⟨⟨h0, h1, h2, h3, h30, h4, h431⟩, hk2, hr2⟩ ↦ ?_⟩
  · have c := cone5_coord (C := coneC3) rfl hp
    have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4
    norm_num [coneC3, gensC3] at c0 c1 c2 c3 c4
    have l0 : 0 ≤ lam 0 := by simpa [coneC3] using hl 0
    have l1 : 0 ≤ lam 1 := by simpa [coneC3] using hl 1
    have l2 : 0 ≤ lam 2 := by simpa [coneC3] using hl 2
    have l3 : 0 < lam 3 := by simpa [coneC3] using hl 3
    have l4 : 0 < lam 4 := by simpa [coneC3] using hl 4
    exact ⟨mem_valid_of_real (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith), real_lt_iff.mp (by push_cast; linarith),
      real_lt_iff.mp (by push_cast; linarith)⟩
  · refine ⟨![((p 0 - p 3 : ℤ) : ℝ), ↑(p 2), ((p 3 + p 1 - p 4 : ℤ) : ℝ) / 2,
      ((p 3 - p 1 + p 4 : ℤ) : ℝ) / 2, ((p 1 - p 3 + p 4 : ℤ) : ℝ) / 2], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> [exact real_nonneg_iff.mpr (by omega); exact real_nonneg_iff.mpr h2;
        exact div_nonneg (real_nonneg_iff.mpr (by omega)) (by norm_num);
        exact div_pos (real_pos_iff.mpr (by omega)) (by norm_num);
        exact div_pos (real_pos_iff.mpr (by omega)) (by norm_num)]
    · ext i; fin_cases i <;>
        simp [intToReal_apply, Fin.sum_univ_five, coneC3, HalfOpenSimplicialCone.genReal_apply,
          gensC3] <;> ring

/-- Fundamental parallelepiped lattice points of $C_3$:
$\Pi(C_3) \cap \mathbb{Z}^5 = \{(1, 1, 0, 1, 2),\; (1, 1, 0, 1, 1)\}$. -/
theorem parLatticePoints_coneC3 :
    coneC3.parLatticePoints = {![1, 1, 0, 1, 2], ![1, 1, 0, 1, 1]} := by
  ext p; simp only [HalfOpenSimplicialCone.mem_parLatticePoints_iff,
    HalfOpenSimplicialCone.mem_fundamentalParallelepiped_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; constructor
  · rintro ⟨lam, hl, hp⟩
    have c := cone5_coord (C := coneC3) rfl hp
    have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4
    norm_num [coneC3, gensC3] at c0 c1 c2 c3 c4
    have l0 : 0 ≤ lam 0 ∧ lam 0 < 1 := by simpa [coneC3] using hl 0
    have l1 : 0 ≤ lam 1 ∧ lam 1 < 1 := by simpa [coneC3] using hl 1
    have l2 : 0 ≤ lam 2 ∧ lam 2 < 1 := by simpa [coneC3] using hl 2
    have l3 : 0 < lam 3 ∧ lam 3 ≤ 1 := by simpa [coneC3] using hl 3
    have l4 : 0 < lam 4 ∧ lam 4 ≤ 1 := by simpa [coneC3] using hl 4
    have hp2 : p 2 = 0 := int_eq_zero_of_real (by linarith) (by linarith)
    have hp03 : p 0 - p 3 = 0 :=
      int_eq_zero_of_real (by push_cast; linarith) (by push_cast; linarith)
    have hb0 : 0 ≤ p 3 + p 1 - p 4 := real_nonneg_iff.mp (by push_cast; linarith)
    have hb2 : p 3 + p 1 - p 4 < 2 := real_lt_iff.mp
      (by simpa [(by norm_num : ((2 : ℤ) : ℝ) = 2)] using
        (by push_cast; linarith : ((p 3 + p 1 - p 4 : ℤ) : ℝ) < 2))
    have hb_le : ((p 3 + p 1 - p 4 : ℤ) : ℝ) ≤ 1 := by
      simpa using real_le_iff.mpr (by omega : p 3 + p 1 - p 4 ≤ 1)
    have hl2_le : 2 * lam 2 ≤ 1 := by push_cast at hb_le; linarith
    have hp3 : p 3 = 1 := int_eq_one_of_real (by linarith) (by linarith)
    have hp1 : p 1 = 1 := int_eq_one_of_real (by linarith) (by linarith)
    rcases (by omega : p 3 + p 1 - p 4 = 0 ∨ p 3 + p 1 - p 4 = 1) with hb | hb <;>
      [left; right] <;> (ext i; fin_cases i <;> simp <;> omega)
  · rintro (rfl | rfl)
    · refine ⟨![0, 0, 0, 1, 1], fun j ↦ by fin_cases j <;> norm_num [coneC3], ?_⟩
      ext i; fin_cases i <;> norm_num [intToReal_apply, Fin.sum_univ_five, coneC3,
        HalfOpenSimplicialCone.genReal_apply, gensC3]
    · refine ⟨![0, 0, 1 / 2, 1 / 2, 1 / 2], fun j ↦ by fin_cases j <;> norm_num [coneC3], ?_⟩
      ext i; fin_cases i <;> norm_num [intToReal_apply, Fin.sum_univ_five, coneC3,
        HalfOpenSimplicialCone.genReal_apply, gensC3]

/-- Lattice points of `coneC12` equal `coneC1.latticePoints ∩ coneC2.latticePoints`. -/
theorem latticePoints_coneC1_inter_coneC2 :
    coneC1.latticePoints ∩ coneC2.latticePoints = coneC12.latticePoints := by
  ext p; rw [Set.mem_inter_iff, latticePoints_coneC1, latticePoints_coneC2,
    HalfOpenSimplicialCone.mem_latticePoints_iff, HalfOpenSimplicialCone.mem_toSet_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1, h2, h3, h30, h4, _⟩, hr2_ge, hb_ge⟩, ⟨_, hr2_le, _⟩⟩
    have hr2_eq : p 3 = p 1 := by omega
    have hr3_eq : p 4 = 0 := by omega
    refine ⟨![((p 0 - p 1 : ℤ) : ℝ), ↑(p 2), ↑(p 1)], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> change (0 : ℝ) ≤ _ <;> [exact real_nonneg_iff.mpr (by omega);
        exact real_nonneg_iff.mpr h2; exact real_nonneg_iff.mpr h1]
    · ext i; fin_cases i <;>
        simp [intToReal_apply, Fin.sum_univ_three, HalfOpenSimplicialCone.genReal_apply,
          coneC12, gensC12, hr2_eq, hr3_eq]
  · rintro ⟨lam, hl, hp⟩
    have c0 := congrFun hp 0; have c1 := congrFun hp 1; have c2 := congrFun hp 2
    have c3 := congrFun hp 3; have c4 := congrFun hp 4
    norm_num [intToReal_apply, Fin.sum_univ_three, HalfOpenSimplicialCone.genReal_apply,
      coneC12, gensC12] at c0 c1 c2 c3 c4
    have c4r : (p 4 : ℝ) = 0 := by rw [c4]; norm_num
    have l0 : 0 ≤ lam 0 := by simpa [coneC12] using hl 0
    have l1 : 0 ≤ lam 1 := by simpa [coneC12] using hl 1
    have l2 : 0 ≤ lam 2 := by simpa [coneC12] using hl 2
    have hm := mem_valid_of_real (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    exact ⟨⟨hm, real_le_iff.mp (by linarith), real_le_iff.mp (by push_cast; linarith)⟩,
      ⟨hm, real_le_iff.mp (by linarith), real_le_iff.mp (by push_cast; linarith)⟩⟩

/-- Fundamental parallelepiped of `coneC12` contains only the origin. -/
theorem parLatticePoints_coneC12 : coneC12.parLatticePoints = {0} := by
  ext p; simp only [HalfOpenSimplicialCone.mem_parLatticePoints_iff,
    HalfOpenSimplicialCone.mem_fundamentalParallelepiped_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨lam, hl, hp⟩
    have c0 := congrFun hp 0; have c1 := congrFun hp 1; have c2 := congrFun hp 2
    have c3 := congrFun hp 3; have c4 := congrFun hp 4
    norm_num [intToReal_apply, Fin.sum_univ_three, HalfOpenSimplicialCone.genReal_apply,
      coneC12, gensC12] at c0 c1 c2 c3 c4
    have l0 : 0 ≤ lam 0 ∧ lam 0 < 1 := by simpa [coneC12] using hl 0
    have l1 : 0 ≤ lam 1 ∧ lam 1 < 1 := by simpa [coneC12] using hl 1
    have l2 : 0 ≤ lam 2 ∧ lam 2 < 1 := by simpa [coneC12] using hl 2
    have hp1 : p 1 = 0 := int_eq_zero_of_real (by linarith) (by linarith)
    have hl2 : lam 2 = 0 := by linarith [show (p 1 : ℝ) = 0 by rw [hp1]; norm_num]
    have hp0 : p 0 = 0 := int_eq_zero_of_real (by linarith) (by linarith)
    have hp2 : p 2 = 0 := int_eq_zero_of_real (by linarith) (by linarith)
    have hp3 : p 3 = 0 := int_eq_zero_of_real (by linarith) (by linarith)
    ext i; fin_cases i <;> simp [hp0, hp1, hp2, hp3, c4]
  · rintro rfl; exact ⟨0, fun _ ↦ by simp [coneC12], by ext i; simp [intToReal_apply, coneC12]⟩

/-- Full cone decomposition `threePartValidSet = (C₁ ∪ C₂) ∪ C₃` with `(C₁ ∪ C₂) ∩ C₃ = ∅`. -/
theorem threePartValidSet_eq_union_cones :
    threePartValidSet =
        (coneC1.latticePoints ∪ coneC2.latticePoints) ∪ coneC3.latticePoints ∧
      Disjoint (coneC1.latticePoints ∪ coneC2.latticePoints) coneC3.latticePoints := by
  rw [latticePoints_coneC1, latticePoints_coneC2, latticePoints_coneC3]
  refine ⟨?_, Set.disjoint_left.mpr fun p h12 ⟨_, hk2, hr2⟩ ↦ by
    rcases h12 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩
  ext p; simp only [Set.mem_union]
  refine ⟨fun hp ↦ ?_, fun h ↦ by rcases h with ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp⟩
  by_cases hr : p 1 ≤ p 3
  · exact if hb : 2 * p 1 ≤ p 3 + p 1 - p 4 then Or.inl (Or.inl ⟨hp, hr, hb⟩)
      else Or.inr ⟨hp, by omega, by omega⟩
  · exact if hb : 2 * p 3 ≤ p 3 + p 1 - p 4 then Or.inl (Or.inr ⟨hp, by omega, hb⟩)
      else Or.inr ⟨hp, by omega, by omega⟩

end Cones

section UnweightedIPT

local notation "z₁" => (MvPowerSeries.X (0 : Fin 5) : MvPowerSeries (Fin 5) ℤ)
local notation "z₂" => (MvPowerSeries.X (1 : Fin 5) : MvPowerSeries (Fin 5) ℤ)
local notation "z₃" => (MvPowerSeries.X (2 : Fin 5) : MvPowerSeries (Fin 5) ℤ)
local notation "w₂" => (MvPowerSeries.X (3 : Fin 5) : MvPowerSeries (Fin 5) ℤ)
local notation "w₃" => (MvPowerSeries.X (4 : Fin 5) : MvPowerSeries (Fin 5) ℤ)

private lemma monomial_fin5_vec (v : Fin 5 → ℤ) :
    (MvPowerSeries.monomial (toExp fun i ↦ (v i).toNat) (1 : ℤ) : MvPowerSeries (Fin 5) ℤ) =
      z₁ ^ (v 0).toNat * z₂ ^ (v 1).toNat * z₃ ^ (v 2).toNat *
        w₂ ^ (v 3).toNat * w₃ ^ (v 4).toNat := by
  simp only [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul]
  suffices toExp (fun i ↦ (v i).toNat) =
      Finsupp.single 0 (v 0).toNat + Finsupp.single 1 (v 1).toNat + Finsupp.single 2 (v 2).toNat +
        Finsupp.single 3 (v 3).toNat + Finsupp.single 4 (v 4).toNat by rw [this]
  apply DFunLike.ext; intro i; fin_cases i <;> simp

private lemma ipt_singleton_zero :
    (intPointTransform ({0} : Set (Fin 5 → ℤ)) : MvPowerSeries (Fin 5) ℤ) = 1 := by
  have hfin : ({(0 : Fin 5 → ℤ)} : Set (Fin 5 → ℤ)).Finite := Set.finite_singleton _
  rw [intPointTransform_def, weightedIntPointSeries_of_finite hfin,
    Set.Finite.toFinset_singleton, Finset.sum_singleton, map_one, one_mul, monomial_fin5_vec]
  simp

/-- Unweighted integer-point transform identity for cone $C_1$. -/
theorem intPointTransform_coneC1 :
    (1 - z₁) * (1 - z₃) * (1 - z₁ * w₂) * (1 - z₁ * w₂ * w₃) * (1 - z₁ * z₂ * w₂) *
      intPointTransform coneC1.latticePoints = 1 := by
  have h := coneC1.prod_one_sub_mul_intPointTransform_cone (R := ℤ)
    (by rw [parLatticePoints_coneC1]; rintro p rfl i; simp) (by decide)
  rw [Fin.prod_univ_five, parLatticePoints_coneC1, ipt_singleton_zero] at h
  simpa only [monomial_fin5_vec, coneC1, gensC1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.toNat_zero, Int.toNat_one, pow_zero, pow_one, one_mul, mul_one] using h

/-- Unweighted integer-point transform identity for cone $C_2$. -/
theorem intPointTransform_coneC2 :
    (1 - z₁) * (1 - z₂) * (1 - z₃) * (1 - z₁ * z₂ * w₂) * (1 - z₂ * w₃) *
      intPointTransform coneC2.latticePoints = 1 := by
  have h := coneC2.prod_one_sub_mul_intPointTransform_cone (R := ℤ)
    (by rw [parLatticePoints_coneC2]; rintro p rfl i; simp) (by decide)
  rw [Fin.prod_univ_five, parLatticePoints_coneC2, ipt_singleton_zero] at h
  simpa only [monomial_fin5_vec, coneC2, gensC2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.toNat_zero, Int.toNat_one, pow_zero, pow_one, one_mul, mul_one] using h

/-- Unweighted integer-point transform identity for cone $C_3$. -/
theorem intPointTransform_coneC3 :
    (1 - z₁) * (1 - z₃) * (1 - z₁ * z₂ * w₂) * (1 - z₁ * w₂ * w₃) * (1 - z₂ * w₃) *
      intPointTransform coneC3.latticePoints =
      z₁ * z₂ * w₂ * w₃ ^ 2 + z₁ * z₂ * w₂ * w₃ := by
  have h := coneC3.prod_one_sub_mul_intPointTransform_cone (R := ℤ)
    (by rw [parLatticePoints_coneC3]; rintro p (rfl | rfl) i <;> fin_cases i <;> decide)
    (by decide)
  have hrhs : (intPointTransform ({![1, 1, 0, 1, 2], ![1, 1, 0, 1, 1]} : Set (Fin 5 → ℤ)) :
      MvPowerSeries (Fin 5) ℤ) = z₁ * z₂ * w₂ * w₃ ^ 2 + z₁ * z₂ * w₂ * w₃ := by
    have hfin : ({![1, 1, 0, 1, 2], ![1, 1, 0, 1, 1]} : Set (Fin 5 → ℤ)).Finite := by simp
    rw [intPointTransform_def, weightedIntPointSeries_of_finite hfin,
      show hfin.toFinset = {![1, 1, 0, 1, 2], ![1, 1, 0, 1, 1]} by ext p; simp,
      Finset.sum_pair (by decide)]
    simp only [map_one, one_mul, monomial_fin5_vec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.toNat_zero, Int.toNat_one, (by decide : (2 : ℤ).toNat = 2),
      pow_zero, pow_one, mul_one]
  rw [Fin.prod_univ_five, parLatticePoints_coneC3, hrhs] at h
  simpa only [monomial_fin5_vec, coneC3, gensC3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.toNat_zero, Int.toNat_one, pow_zero, pow_one, one_mul, mul_one] using h

end UnweightedIPT

section GeneratingFunction

local notation "x₁" => (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ))
local notation "x₂" => (MvPowerSeries.X 1 : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ))
local notation "x₃" => (MvPowerSeries.X 2 : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ))
local notation "qS" =>
  (MvPowerSeries.C (MvPolynomial.X 0) : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ))
local notation "tS" =>
  (MvPowerSeries.C (MvPolynomial.X 1) : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ))

/-- Tiled subset $A \subset C_3 \cap \mathbb{Z}^5$ anchored at $(1, 1, 0, 1, 2)$. -/
def coneC3SetA : Set (Fin 5 → ℤ) := coneC3.tiledSet {![1, 1, 0, 1, 2]}
/-- Tiled subset $B \subset C_3 \cap \mathbb{Z}^5$ anchored at $(1, 1, 0, 1, 1)$. -/
def coneC3SetB : Set (Fin 5 → ℤ) := coneC3.tiledSet {![1, 1, 0, 1, 1]}

/-- Partition $C_3 \cap \mathbb{Z}^5 = A \sqcup B$ into disjoint tiled subsets. -/
theorem latticePoints_coneC3_eq_setA_union_setB :
    coneC3.latticePoints = coneC3SetA ∪ coneC3SetB ∧ Disjoint coneC3SetA coneC3SetB := by
  have hunion : coneC3.latticePoints = coneC3SetA ∪ coneC3SetB := by
    rw [← coneC3.tiledSet_parLatticePoints, parLatticePoints_coneC3]; ext m
    simp only [coneC3SetA, coneC3SetB, HalfOpenSimplicialCone.mem_tiledSet_iff, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨p, hp, n, hm⟩ ↦ hp.elim (fun h ↦ Or.inl ⟨p, h, n, hm⟩)
      (fun h ↦ Or.inr ⟨p, h, n, hm⟩),
      fun h ↦ h.elim (fun ⟨p, hp, n, hm⟩ ↦ ⟨p, Or.inl hp, n, hm⟩)
        (fun ⟨p, hp, n, hm⟩ ↦ ⟨p, Or.inr hp, n, hm⟩)⟩
  refine ⟨hunion, Set.disjoint_left.mpr ?_⟩
  rintro m ⟨_, rfl, n₁, rfl⟩ ⟨_, rfl, n₂, heq⟩
  have hpA : (![1, 1, 0, 1, 2] : Fin 5 → ℤ) ∈ coneC3.parLatticePoints := by
    rw [parLatticePoints_coneC3]; simp
  have hpB : (![1, 1, 0, 1, 1] : Fin 5 → ℤ) ∈ coneC3.parLatticePoints := by
    rw [parLatticePoints_coneC3]; simp
  have huniq : ((⟨![1, 1, 0, 1, 2], hpA⟩ : coneC3.parLatticePoints), n₁) =
      (⟨![1, 1, 0, 1, 1], hpB⟩, n₂) :=
    (coneC3.existsUnique_tiling (coneC3.tilingMap_mem ⟨_, hpA⟩ n₁)).unique rfl heq.symm
  have hval := congrArg (fun x ↦ x.1.1 4) huniq; norm_num at hval

/-- Linear area and bounce formulas on $A = (1, 1, 0, 1, 2) + \sum_j n_j v_j \subset C_3$. -/
theorem area_and_bounce_coneC3SetA (n : Fin 5 → ℕ) :
    let m := (![1, 1, 0, 1, 2] : Fin 5 → ℤ) + ∑ j, (n j : ℤ) • coneC3.gens j
    m 3 + m 4 = ((3 + n 2 + 2 * n 3 + n 4 : ℕ) : ℤ) ∧
      bounceThreePart (m 0) (m 1) (m 3) (m 4) = ((2 * n 0 + n 2 : ℕ) : ℤ) := by
  intro m
  have hm : ∀ i, m i = (![1, 1, 0, 1, 2] : Fin 5 → ℤ) i +
      ((n 0 : ℤ) * gensC3 0 i + (n 1 : ℤ) * gensC3 1 i + (n 2 : ℤ) * gensC3 2 i +
        (n 3 : ℤ) * gensC3 3 i + (n 4 : ℤ) * gensC3 4 i) := fun i ↦ by
    simp only [m, Pi.add_apply, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul, coneC3]
  have m0 := hm 0; have m1 := hm 1; have m3 := hm 3; have m4 := hm 4
  norm_num [gensC3] at m0 m1 m3 m4
  have hc : ⌈((m 3 + m 1 - m 4 : ℤ) : ℚ) / 2⌉ = -(-(m 3 + m 1 - m 4) / 2) :=
    Rat.ceil_intCast_div_natCast (m 3 + m 1 - m 4) 2
  exact ⟨by omega, by rw [bounceThreePart_of_lt (by omega), hc]; omega⟩

/-- Linear area and bounce formulas on $B = (1, 1, 0, 1, 1) + \sum_j n_j v_j \subset C_3$. -/
theorem area_and_bounce_coneC3SetB (n : Fin 5 → ℕ) :
    let m := (![1, 1, 0, 1, 1] : Fin 5 → ℤ) + ∑ j, (n j : ℤ) • coneC3.gens j
    m 3 + m 4 = ((2 + n 2 + 2 * n 3 + n 4 : ℕ) : ℤ) ∧
      bounceThreePart (m 0) (m 1) (m 3) (m 4) = ((1 + 2 * n 0 + n 2 : ℕ) : ℤ) := by
  intro m
  have hm : ∀ i, m i = (![1, 1, 0, 1, 1] : Fin 5 → ℤ) i +
      ((n 0 : ℤ) * gensC3 0 i + (n 1 : ℤ) * gensC3 1 i + (n 2 : ℤ) * gensC3 2 i +
        (n 3 : ℤ) * gensC3 3 i + (n 4 : ℤ) * gensC3 4 i) := fun i ↦ by
    simp only [m, Pi.add_apply, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul, coneC3]
  have m0 := hm 0; have m1 := hm 1; have m3 := hm 3; have m4 := hm 4
  norm_num [gensC3] at m0 m1 m3 m4
  have hc : ⌈((m 3 + m 1 - m 4 : ℤ) : ℚ) / 2⌉ = -(-(m 3 + m 1 - m 4) / 2) :=
    Rat.ceil_intCast_div_natCast (m 3 + m 1 - m 4) 2
  exact ⟨by omega, by rw [bounceThreePart_of_lt (by omega), hc]; omega⟩

/-- Weighted series $F_1$ over $C_1 \cap \mathbb{Z}^5$. -/
noncomputable def seriesF1 : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  weightedIntPointSeries coneC1.latticePoints threePartDeg threePartWeight
/-- Weighted series $F_2$ over $C_2 \cap \mathbb{Z}^5$. -/
noncomputable def seriesF2 : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  weightedIntPointSeries coneC2.latticePoints threePartDeg threePartWeight
/-- Weighted series $F_{3A}$ over $A \subset C_3 \cap \mathbb{Z}^5$. -/
noncomputable def seriesF3A : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  weightedIntPointSeries coneC3SetA threePartDeg threePartWeight
/-- Weighted series $F_{3B}$ over $B \subset C_3 \cap \mathbb{Z}^5$. -/
noncomputable def seriesF3B : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  weightedIntPointSeries coneC3SetB threePartDeg threePartWeight
/-- Weighted series $F_3$ over $C_3 \cap \mathbb{Z}^5$. -/
noncomputable def seriesF3 : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  weightedIntPointSeries coneC3.latticePoints threePartDeg threePartWeight
/-- Weighted series $F_{1 \cap 2}$ over $(C_1 \cap C_2) \cap \mathbb{Z}^5$. -/
noncomputable def seriesF12 : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  weightedIntPointSeries coneC12.latticePoints threePartDeg threePartWeight

private lemma C_qt_monomial_fin3 (a b : ℕ) (v : Fin 5 → ℤ) :
    (MvPowerSeries.C (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℤ) *
        MvPowerSeries.monomial (toExp (threePartDeg v)) 1 :
      MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ)) =
      x₁ ^ (v 0).toNat * x₂ ^ (v 1).toNat * x₃ ^ (v 2).toNat * qS ^ a * tS ^ b := by
  have hm : (MvPowerSeries.monomial (toExp (threePartDeg v)) (1 : MvPolynomial (Fin 2) ℤ) :
      MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ)) =
      x₁ ^ (v 0).toNat * x₂ ^ (v 1).toNat * x₃ ^ (v 2).toNat := by
    simp only [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul]
    suffices toExp (threePartDeg v) = Finsupp.single 0 (v 0).toNat +
        Finsupp.single 1 (v 1).toNat + Finsupp.single 2 (v 2).toNat by rw [this]
    apply DFunLike.ext; intro i; fin_cases i <;> simp [threePartDeg_def]
  rw [mul_comm (MvPowerSeries.C _), map_mul, map_pow, map_pow, hm]; simp only [← mul_assoc]

private lemma toNat_add_sum_smul {k : ℕ} {c : ℤ} (hc : 0 ≤ c) (n : Fin k → ℕ) {g : Fin k → ℤ}
    (hg : ∀ j, 0 ≤ g j) :
    (c + ∑ j, (n j : ℤ) * g j).toNat = c.toNat + ∑ j, n j * (g j).toNat := by
  have hcast : ((c.toNat + ∑ j, n j * (g j).toNat : ℕ) : ℤ) = c + ∑ j, (n j : ℤ) * g j := by
    push_cast; rw [Int.ofNat_toNat, max_eq_left hc]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.ofNat_toNat, max_eq_left (hg j)]
  rw [← hcast, Int.toNat_natCast]

private lemma tiled_singleton_gf {k : ℕ} (C : HalfOpenSimplicialCone 5 k) (p₀ : Fin 5 → ℤ)
    (hp₀ : p₀ ∈ C.parLatticePoints) (b₀ : ℕ) (sBounce : Fin k → ℕ)
    (hb : ∀ n : Fin k → ℕ,
      let m := p₀ + ∑ j, (n j : ℤ) • C.gens j
      bounceThreePart (m 0) (m 1) (m 3) (m 4) = ((b₀ + ∑ j, n j * sBounce j : ℕ) : ℤ))
    (hp_nn : ∀ i, 0 ≤ p₀ i := by decide) (hg_nn : ∀ j i, 0 ≤ C.gens j i := by decide)
    (hstep : ∀ j, threePartDeg (C.gens j) ≠ 0 := by decide) :
    (∏ j : Fin k,
        (1 - x₁ ^ (C.gens j 0).toNat * x₂ ^ (C.gens j 1).toNat * x₃ ^ (C.gens j 2).toNat *
          qS ^ (C.gens j 3 + C.gens j 4).toNat * tS ^ sBounce j)) *
      weightedIntPointSeries (C.tiledSet {p₀}) threePartDeg threePartWeight =
    x₁ ^ (p₀ 0).toNat * x₂ ^ (p₀ 1).toNat * x₃ ^ (p₀ 2).toNat *
      qS ^ (p₀ 3 + p₀ 4).toNat * tS ^ b₀ := by
  let q₀ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let t₀ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let sArea : Fin k → ℕ := fun j ↦ (C.gens j 3 + C.gens j 4).toNat
  let sWt : Fin k → MvPolynomial (Fin 2) ℤ := fun j ↦ q₀ ^ sArea j * t₀ ^ sBounce j
  have hb0 : (bounceThreePart (p₀ 0) (p₀ 1) (p₀ 3) (p₀ 4)).toNat = b₀ := by
    have h0 := hb 0; dsimp only at h0
    simp only [Pi.zero_apply, Nat.cast_zero, zero_smul, Finset.sum_const_zero, add_zero,
      zero_mul] at h0; rw [h0]; exact Int.toNat_natCast _
  have h := C.prod_one_sub_mul_weightedIntPointSeries_tiledSet
    (Set.singleton_subset_iff.mpr hp₀) (Set.finite_singleton p₀)
    (deg := threePartDeg) (wt := threePartWeight)
    (stepDeg := fun j ↦ threePartDeg (C.gens j)) (stepWt := sWt) hstep
    (fun p hp n ↦ by
      rw [Set.mem_singleton_iff.mp hp]
      have hval : ∀ c : Fin 5, ((p₀ + ∑ j, (n j : ℤ) • C.gens j) c).toNat =
          (p₀ c).toNat + ∑ j, n j * (C.gens j c).toNat := fun c ↦ by
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact toNat_add_sum_smul (hp_nn c) n (fun j ↦ hg_nn j c)
      ext ⟨c, hc⟩; match c, hc with
      | 0, _ => simpa [threePartDeg_def] using hval 0
      | 1, _ => simpa [threePartDeg_def] using hval 1
      | 2, _ => simpa [threePartDeg_def] using hval 2
      | m + 3, _ => omega)
    (fun p hp n ↦ by
      rw [Set.mem_singleton_iff.mp hp]
      let m := p₀ + ∑ j, (n j : ℤ) • C.gens j
      have ha : (m 3 + m 4).toNat = (p₀ 3 + p₀ 4).toNat + ∑ j, n j * sArea j := by
        have hsum34 : m 3 + m 4 = (p₀ 3 + p₀ 4) + ∑ j, (n j : ℤ) * (C.gens j 3 + C.gens j 4) := by
          simp only [m, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib]; ring
        rw [hsum34]; exact toNat_add_sum_smul (add_nonneg (hp_nn 3) (hp_nn 4)) n
          (fun j ↦ add_nonneg (hg_nn j 3) (hg_nn j 4))
      have hbt : (bounceThreePart (m 0) (m 1) (m 3) (m 4)).toNat =
          b₀ + ∑ j, n j * sBounce j := by rw [hb n]; exact Int.toNat_natCast _
      rw [threePartWeight_def, threePartWeight_def, ha, hbt, hb0]
      change q₀ ^ ((p₀ 3 + p₀ 4).toNat + ∑ j, n j * sArea j) *
          t₀ ^ (b₀ + ∑ j, n j * sBounce j) =
        (q₀ ^ (p₀ 3 + p₀ 4).toNat * t₀ ^ b₀) * ∏ j, (q₀ ^ sArea j * t₀ ^ sBounce j) ^ n j
      simp only [pow_add, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        mul_comm (sArea _) (n _), mul_comm (sBounce _) (n _)]; ring)
  rw [Set.Finite.toFinset_singleton, Finset.sum_singleton, threePartWeight_def, hb0] at h
  simpa only [sWt, sArea, q₀, t₀, C_qt_monomial_fin3] using h

private lemma swap_f3_denom {A : Type} [CommRing A] (a b c d e F R : A)
    (h : a * b * c * d * e * F = R) : a * b * c * e * d * F = R := by linear_combination h

/-- Rational generating function identity for cone $C_1$. -/
theorem seriesF1_mul_denom :
    (1 - x₁ * tS ^ 2) * (1 - x₃) * (1 - x₁ * qS * tS) * (1 - x₁ * qS ^ 2) *
      (1 - x₁ * x₂ * qS * tS) * seriesF1 = 1 := by
  have h := tiled_singleton_gf coneC1 0 (by rw [parLatticePoints_coneC1]; simp) 0 ![2, 0, 1, 0, 1]
    fun n ↦ by
      dsimp only; simp only [Fin.sum_univ_five, Pi.zero_apply, zero_add, Pi.add_apply,
        Pi.smul_apply, coneC1, gensC1, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; rw [bounceThreePart_of_le (by omega)]; omega
  have htile : weightedIntPointSeries (coneC1.tiledSet {0}) threePartDeg threePartWeight =
      seriesF1 := by rw [← parLatticePoints_coneC1, coneC1.tiledSet_parLatticePoints]; rfl
  rw [htile, Fin.prod_univ_five] at h
  simpa only [coneC1, gensC1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply, add_zero, Int.toNat_zero, Int.toNat_one, (by decide : (1 + 1 : ℤ) = 2),
    (by decide : (2 : ℤ).toNat = 2), pow_zero, pow_one, one_mul, mul_one] using h

/-- Rational generating function identity for cone $C_2$. -/
theorem seriesF2_mul_denom :
    (1 - x₁ * tS ^ 2) * (1 - x₂ * tS) * (1 - x₃) * (1 - x₁ * x₂ * qS * tS) *
      (1 - x₂ * qS) * seriesF2 = 1 := by
  have h := tiled_singleton_gf coneC2 0 (by rw [parLatticePoints_coneC2]; simp) 0 ![2, 1, 0, 1, 0]
    fun n ↦ by
      dsimp only; simp only [Fin.sum_univ_five, Pi.zero_apply, zero_add, Pi.add_apply,
        Pi.smul_apply, coneC2, gensC2, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; rw [bounceThreePart_of_le (by omega)]; omega
  have htile : weightedIntPointSeries (coneC2.tiledSet {0}) threePartDeg threePartWeight =
      seriesF2 := by rw [← parLatticePoints_coneC2, coneC2.tiledSet_parLatticePoints]; rfl
  rw [htile, Fin.prod_univ_five] at h
  simpa only [coneC2, gensC2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply, add_zero, zero_add, Int.toNat_zero, Int.toNat_one, pow_zero, pow_one,
    one_mul, mul_one] using h

/-- Rational generating function identity for subset $A \subset C_3 \cap \mathbb{Z}^5$. -/
theorem seriesF3A_mul_denom :
    (1 - x₁ * tS ^ 2) * (1 - x₃) * (1 - x₁ * x₂ * qS * tS) * (1 - x₂ * qS) *
      (1 - x₁ * qS ^ 2) * seriesF3A = x₁ * x₂ * qS ^ 3 := by
  have h := tiled_singleton_gf coneC3 ![1, 1, 0, 1, 2] (by rw [parLatticePoints_coneC3]; simp)
    0 ![2, 0, 1, 0, 0] fun n ↦ by
      have hb := (area_and_bounce_coneC3SetA n).2; dsimp only at hb ⊢; rw [hb, Fin.sum_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  change _ * seriesF3A = _ at h; rw [Fin.prod_univ_five] at h
  simp only [coneC3, gensC3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_zero, zero_add, (by decide : (1 + 1 : ℤ) = 2), (by decide : (1 + 2 : ℤ) = 3),
    Int.toNat_zero, Int.toNat_one, (by decide : (2 : ℤ).toNat = 2),
    (by decide : (3 : ℤ).toNat = 3), pow_zero, pow_one, one_mul, mul_one] at h
  exact swap_f3_denom _ _ _ _ _ _ _ h

/-- Rational generating function identity for subset $B \subset C_3 \cap \mathbb{Z}^5$. -/
theorem seriesF3B_mul_denom :
    (1 - x₁ * tS ^ 2) * (1 - x₃) * (1 - x₁ * x₂ * qS * tS) * (1 - x₂ * qS) *
      (1 - x₁ * qS ^ 2) * seriesF3B = x₁ * x₂ * qS ^ 2 * tS := by
  have h := tiled_singleton_gf coneC3 ![1, 1, 0, 1, 1] (by rw [parLatticePoints_coneC3]; simp)
    1 ![2, 0, 1, 0, 0] fun n ↦ by
      have hb := (area_and_bounce_coneC3SetB n).2; dsimp only at hb ⊢; rw [hb, Fin.sum_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  change _ * seriesF3B = _ at h; rw [Fin.prod_univ_five] at h
  simp only [coneC3, gensC3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_zero, zero_add, (by decide : (1 + 1 : ℤ) = 2), Int.toNat_zero, Int.toNat_one,
    (by decide : (2 : ℤ).toNat = 2), pow_zero, pow_one, one_mul, mul_one] at h
  exact swap_f3_denom _ _ _ _ _ _ _ h

/-- Additive decomposition $F_3 = F_{3A} + F_{3B}$ and rational identity for cone $C_3$. -/
theorem seriesF3_eq_add_and_mul_denom :
    seriesF3 = seriesF3A + seriesF3B ∧
      (1 - x₁ * tS ^ 2) * (1 - x₃) * (1 - x₁ * x₂ * qS * tS) * (1 - x₂ * qS) *
        (1 - x₁ * qS ^ 2) * seriesF3 = x₁ * x₂ * qS ^ 3 + x₁ * x₂ * qS ^ 2 * tS := by
  obtain ⟨hunion, hdisj⟩ := latticePoints_coneC3_eq_setA_union_setB
  have hsub3 : coneC3.latticePoints ⊆ threePartValidSet := by
    rw [latticePoints_coneC3]; exact fun _ h ↦ h.1
  have hfinA := hasFiniteDegFibers_threePartValidSet.subset
    (Set.subset_union_left.trans (hunion ▸ hsub3))
  have hfinB := hasFiniteDegFibers_threePartValidSet.subset
    (Set.subset_union_right.trans (hunion ▸ hsub3))
  have hsum : seriesF3 = seriesF3A + seriesF3B := by
    dsimp only [seriesF3, seriesF3A, seriesF3B]; rw [hunion]
    exact weightedIntPointSeries_union_disjoint threePartWeight hdisj hfinA hfinB
  exact ⟨hsum, by rw [hsum, mul_add, seriesF3A_mul_denom, seriesF3B_mul_denom]⟩

/-- Rational generating function identity for the intersection cone $C_1 \cap C_2$. -/
theorem seriesF12_mul_denom :
    (1 - x₁ * tS ^ 2) * (1 - x₃) * (1 - x₁ * x₂ * qS * tS) * seriesF12 = 1 := by
  have h := tiled_singleton_gf coneC12 0 (by rw [parLatticePoints_coneC12]; simp) 0 ![2, 0, 1]
    fun n ↦ by
      dsimp only; simp only [Fin.sum_univ_three, Pi.zero_apply, zero_add, Pi.add_apply,
        Pi.smul_apply, coneC12, gensC12, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; rw [bounceThreePart_of_le (by omega)]; omega
  have htile : weightedIntPointSeries (coneC12.tiledSet {0}) threePartDeg threePartWeight =
      seriesF12 := by rw [← parLatticePoints_coneC12, coneC12.tiledSet_parLatticePoints]; rfl
  rw [htile, Fin.prod_univ_three] at h
  simpa only [coneC12, gensC12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply, add_zero, Int.toNat_zero, Int.toNat_one, pow_zero, pow_one, one_mul,
    mul_one] using h

/-- Witness at `(k₁, k₂, k₃) = (1, 0, 0)` that `seriesF12` has $x_1$-coefficient $t^2$, matching
the factor $(1 - x_1 t^2)$ rather than $(1 - x_1 t)$. -/
theorem erratum_sec3_line963_intersection_denom_witness :
    MvPowerSeries.coeff (toExp ![1, 0, 0]) seriesF12 = MvPolynomial.X 1 ^ 2 ∧
      (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) ≠ MvPolynomial.X 1 := by
  have hsub12 : coneC12.latticePoints ⊆ threePartValidSet := by
    rw [← latticePoints_coneC1_inter_coneC2, latticePoints_coneC1]; exact fun _ h ↦ h.1.1
  have hfin12 := hasFiniteDegFibers_threePartValidSet.subset hsub12
  have hfib : (hfin12 ![1, 0, 0]).toFinset = {![1, 0, 0, 0, 0]} := by
    ext m; rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    simp only [← latticePoints_coneC1_inter_coneC2, Set.mem_inter_iff,
      latticePoints_coneC1, latticePoints_coneC2, mem_threePartValidSet_iff]; constructor
    · rintro ⟨⟨⟨⟨h0, h1, h2, h3, _, h4, _⟩, hr2_ge, hb_ge⟩, ⟨_, hr2_le, _⟩⟩, hdeg⟩
      have d0 := congrFun hdeg 0; have d1 := congrFun hdeg 1; have d2 := congrFun hdeg 2
      simp only [threePartDeg_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        at d0 d1 d2
      ext i; fin_cases i <;> simp <;> omega
    · rintro rfl; decide
  refine ⟨?_, fun heq ↦ by
    have hval := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (2 : ℤ))) heq
    simp only [map_pow, MvPolynomial.eval_X] at hval; omega⟩
  dsimp only [seriesF12]
  rw [coeff_weightedIntPointSeries threePartWeight hfin12 ![1, 0, 0], hfib, Finset.sum_singleton,
    threePartWeight_def]
  have hb : bounceThreePart 1 0 0 0 = 2 := by rw [bounceThreePart_of_le (by decide)]; norm_num
  change MvPolynomial.X 0 ^ ((0 + 0 : ℤ).toNat) *
    MvPolynomial.X 1 ^ (bounceThreePart 1 0 0 0).toNat = MvPolynomial.X 1 ^ 2
  rw [hb]; simp

/-- Full generating series $\sum_{k_1, k_2, k_3 \ge 0} C_{(k_1, k_2, k_3)}(q, t)
x_1^{k_1} x_2^{k_2} x_3^{k_3}$ in `MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ)`. -/
noncomputable def threePartGenSeries : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  fun e ↦ refinedQtCatalan ![e 0, e 1, e 2] (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Coefficient extraction on `threePartGenSeries` at `(k₁, k₂, k₃)`. -/
@[simp, grind =]
theorem coeff_threePartGenSeries (k₁ k₂ k₃ : ℕ) :
    MvPowerSeries.coeff (toExp ![k₁, k₂, k₃]) threePartGenSeries =
      refinedQtCatalan ![k₁, k₂, k₃] (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  change refinedQtCatalan ![toExp ![k₁, k₂, k₃] 0, toExp ![k₁, k₂, k₃] 1,
    toExp ![k₁, k₂, k₃] 2] _ _ = _; simp [toExp_apply]

/-- Identification of `threePartGenSeries` with the weighted integer-point series of
`threePartValidSet`. -/
theorem threePartGenSeries_eq_weightedIntPointSeries :
    threePartGenSeries =
      weightedIntPointSeries threePartValidSet threePartDeg threePartWeight := by
  apply MvPowerSeries.ext; intro e
  rw [coeff_weightedIntPointSeries_finsupp threePartWeight hasFiniteDegFibers_threePartValidSet e]
  change refinedQtCatalan ![e 0, e 1, e 2]
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) = _; rw [refinedQtCatalan_def]
  refine Finset.sum_bij (fun D _ ↦
    ![(e 0 : ℤ), (e 1 : ℤ), (e 2 : ℤ), (D.redRank 1 : ℤ), (D.redRank 2 : ℤ)]) ?_ ?_ ?_ ?_
  · intro D _; rw [Set.Finite.mem_toFinset]
    exact ⟨vec_mem_threePartValidSet D, by ext i; fin_cases i <;> simp [threePartDeg_def]⟩
  · intro D₁ _ D₂ _ heq
    have h1 := congrFun heq 3; have h2 := congrFun heq 4
    simp only [Matrix.cons_val, Int.ofNat_inj] at h1 h2
    exact kDyckPath_eq_of_redRank fun i ↦ by
      fin_cases i <;> [rw [D₁.redRank_zero (by decide), D₂.redRank_zero (by decide)]; exact h1;
        exact h2]
  · intro m hm
    obtain ⟨⟨h0, h1, h2, h3, h30, h4, h431⟩, hdeg⟩ := (Set.Finite.mem_toFinset _).mp hm
    have d0 := congrFun hdeg 0; have d1 := congrFun hdeg 1; have d2 := congrFun hdeg 2
    simp only [threePartDeg_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at d0 d1 d2
    refine ⟨KDyckPath.ofRedRank ![e 0, e 1, e 2] ![0, (m 3).toNat, (m 4).toNat] (by
      rw [isRedRankSeq_iff]; refine ⟨fun _ ↦ rfl, fun j hj ↦ ?_⟩
      match j with
      | 0 => change (m 3).toNat ≤ 0 + e 0; omega
      | 1 => change (m 4).toNat ≤ (m 3).toNat + e 1; omega
      | n + 2 => omega), Finset.mem_univ _, ?_⟩
    ext i; fin_cases i <;> simp [KDyckPath.redRank_ofRedRank] <;> omega
  · intro D _; rw [threePartWeight_def]
    have ha : ((D.redRank 1 : ℤ) + (D.redRank 2 : ℤ)).toNat = D.area := by
      rw [kDyckPath_area_threePart_eq]; omega
    have hb : (bounceThreePart (e 0 : ℤ) (e 1 : ℤ) (D.redRank 1 : ℤ) (D.redRank 2 : ℤ)).toNat =
        D.bounce := by
      rw [← kDyckPath_bounce_threePart_eq (e 0) (e 1) (e 2) D]; exact Int.toNat_natCast _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha, hb]

/-- Inclusion–exclusion identity $F = F_1 + F_2 + F_3 - F_{1 \cap 2}$. -/
theorem threePartGenSeries_eq_inclusion_exclusion :
    threePartGenSeries = seriesF1 + seriesF2 + seriesF3 - seriesF12 := by
  obtain ⟨hunion, hdisj⟩ := threePartValidSet_eq_union_cones
  have hfin1 : HasFiniteDegFibers coneC1.latticePoints threePartDeg :=
    hasFiniteDegFibers_threePartValidSet.subset
      (by rw [latticePoints_coneC1]; exact fun _ h ↦ h.1)
  have hfin2 : HasFiniteDegFibers coneC2.latticePoints threePartDeg :=
    hasFiniteDegFibers_threePartValidSet.subset
      (by rw [latticePoints_coneC2]; exact fun _ h ↦ h.1)
  have hfin3 : HasFiniteDegFibers coneC3.latticePoints threePartDeg :=
    hasFiniteDegFibers_threePartValidSet.subset
      (by rw [latticePoints_coneC3]; exact fun _ h ↦ h.1)
  have h1 := weightedIntPointSeries_union_disjoint threePartWeight hdisj (hfin1.union hfin2) hfin3
  have h2 := weightedIntPointSeries_union_inter threePartWeight hfin1 hfin2
  rw [← hunion, ← threePartGenSeries_eq_weightedIntPointSeries] at h1
  rw [latticePoints_coneC1_inter_coneC2] at h2
  dsimp only [seriesF1, seriesF2, seriesF3, seriesF12]
  rw [h1, eq_sub_of_add_eq h2, sub_add_eq_add_sub]

/-- Denominator $(1 - x_2 q)(1 - x_2 t)(1 - x_1 q t)(1 - x_1 t^2)(1 - x_1 q^2)(1 - x_1 x_2 q t)
(1 - x_3)$ of the three-part generating function. -/
noncomputable def threePartDenom : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  (1 - x₂ * qS) * (1 - x₂ * tS) * (1 - x₁ * qS * tS) * (1 - x₁ * tS ^ 2) *
    (1 - x₁ * qS ^ 2) * (1 - x₁ * x₂ * qS * tS) * (1 - x₃)

/-- Numerator $(1 - x_1 x_2 q t^2)(1 - x_1 x_2 q^2 t)$ of the three-part generating function. -/
noncomputable def threePartNumer : MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  (1 - x₁ * x₂ * qS * tS ^ 2) * (1 - x₁ * x₂ * qS ^ 2 * tS)

private lemma clearing_algebra {A : Type} [CommRing A] (X1 X2 X3 Q T f1 f2 f3 f12 : A)
    (h1 : (1 - X1 * T ^ 2) * (1 - X3) * (1 - X1 * Q * T) * (1 - X1 * Q ^ 2) *
      (1 - X1 * X2 * Q * T) * f1 = 1)
    (h2 : (1 - X1 * T ^ 2) * (1 - X2 * T) * (1 - X3) * (1 - X1 * X2 * Q * T) *
      (1 - X2 * Q) * f2 = 1)
    (h3 : (1 - X1 * T ^ 2) * (1 - X3) * (1 - X1 * X2 * Q * T) * (1 - X2 * Q) *
      (1 - X1 * Q ^ 2) * f3 = X1 * X2 * Q ^ 3 + X1 * X2 * Q ^ 2 * T)
    (h12 : (1 - X1 * T ^ 2) * (1 - X3) * (1 - X1 * X2 * Q * T) * f12 = 1) :
    (1 - X2 * Q) * (1 - X2 * T) * (1 - X1 * Q * T) * (1 - X1 * T ^ 2) *
      (1 - X1 * Q ^ 2) * (1 - X1 * X2 * Q * T) * (1 - X3) * (f1 + f2 + f3 - f12) =
      (1 - X1 * X2 * Q * T ^ 2) * (1 - X1 * X2 * Q ^ 2 * T) := by
  linear_combination
    (1 - X2 * Q) * (1 - X2 * T) * h1 + (1 - X1 * Q * T) * (1 - X1 * Q ^ 2) * h2 +
      (1 - X2 * T) * (1 - X1 * Q * T) * h3 -
      (1 - X2 * Q) * (1 - X2 * T) * (1 - X1 * Q * T) * (1 - X1 * Q ^ 2) * h12

/-- Denominator-cleared rational generating function identity for $(k_1, k_2, k_3)$-Dyck paths. -/
theorem thm_k1k2k3_mul_denom : threePartDenom * threePartGenSeries = threePartNumer := by
  rw [threePartGenSeries_eq_inclusion_exclusion]
  exact clearing_algebra x₁ x₂ x₃ qS tS seriesF1 seriesF2 seriesF3 seriesF12
    seriesF1_mul_denom seriesF2_mul_denom seriesF3_eq_add_and_mul_denom.2 seriesF12_mul_denom

/-- Invertibility of `threePartDenom` in `MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ)`. -/
theorem isUnit_threePartDenom : IsUnit threePartDenom := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]; dsimp only [threePartDenom]
  simp only [map_mul, map_sub, map_one, MvPowerSeries.constantCoeff_X, zero_mul, sub_zero,
    mul_one]; exact isUnit_one

/-- Unit wrapper for `threePartDenom`. -/
noncomputable def threePartDenomUnit :
    (MvPowerSeries (Fin 3) (MvPolynomial (Fin 2) ℤ))ˣ := isUnit_threePartDenom.unit

/-- Rational unit-inverse formula for the three-part generating function. -/
theorem thm_k1k2k3_eq : threePartGenSeries = ↑threePartDenomUnit⁻¹ * threePartNumer := by
  apply isUnit_threePartDenom.mul_left_cancel
  have hinv : threePartDenom * ↑threePartDenomUnit⁻¹ = 1 := isUnit_threePartDenom.mul_val_inv
  rw [thm_k1k2k3_mul_denom, ← mul_assoc, hinv, one_mul]

end GeneratingFunction

section SymmetryCorollaries

/-- Polynomial $q,t$-symmetry of $C_{(k_1, k_2, k_3)}(X_0, X_1)$ for all $k_1, k_2, k_3 \in
\mathbb{N}$. -/
theorem refinedQtCatalanPoly_threePart_symm (k₁ k₂ k₃ : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![k₁, k₂, k₃]) =
      refinedQtCatalanPoly ![k₁, k₂, k₃] := by
  rw [refinedQtCatalanPoly_symm_iff_int]
  let sw : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    (MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)).toRingHom
  have hsw0 : sw (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [sw, MvPolynomial.rename_X]
  have hsw1 : sw (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [sw, MvPolynomial.rename_X]
  have hden : MvPowerSeries.map sw threePartDenom = threePartDenom := by
    have halg : ∀ {A : Type} [CommRing A] (X1 X2 X3 Q T : A),
        (1 - X2 * T) * (1 - X2 * Q) * (1 - X1 * T * Q) * (1 - X1 * Q ^ 2) *
          (1 - X1 * T ^ 2) * (1 - X1 * X2 * T * Q) * (1 - X3) =
        (1 - X2 * Q) * (1 - X2 * T) * (1 - X1 * Q * T) * (1 - X1 * T ^ 2) *
          (1 - X1 * Q ^ 2) * (1 - X1 * X2 * Q * T) * (1 - X3) := by intros; ring
    dsimp only [threePartDenom]
    simp only [map_mul, map_sub, map_one, map_pow, MvPowerSeries.map_X, MvPowerSeries.map_C,
      hsw0, hsw1]; exact halg _ _ _ _ _
  have hnum : MvPowerSeries.map sw threePartNumer = threePartNumer := by
    have halg : ∀ {A : Type} [CommRing A] (X1 X2 Q T : A),
        (1 - X1 * X2 * T * Q ^ 2) * (1 - X1 * X2 * T ^ 2 * Q) =
        (1 - X1 * X2 * Q * T ^ 2) * (1 - X1 * X2 * Q ^ 2 * T) := by intros; ring
    dsimp only [threePartNumer]
    simp only [map_mul, map_sub, map_one, map_pow, MvPowerSeries.map_X, MvPowerSeries.map_C,
      hsw0, hsw1]; exact halg _ _ _ _
  have hmul := congrArg (MvPowerSeries.map sw) thm_k1k2k3_mul_denom
  rw [map_mul, hden, hnum, ← thm_k1k2k3_mul_denom] at hmul
  have hcoeff := congrArg (MvPowerSeries.coeff (toExp ![k₁, k₂, k₃]))
    (isUnit_threePartDenom.mul_left_cancel hmul)
  rw [MvPowerSeries.coeff_map, coeff_threePartGenSeries, refinedQtCatalan_def, map_sum] at hcoeff
  rw [refinedQtCatalan_def, refinedQtCatalan_def, ← hcoeff]
  exact Finset.sum_congr rfl fun D _ ↦ by simp [hsw0, hsw1]

/-- Commutative-semiring symmetry $C_{(k_1, k_2, k_3)}(q, t) = C_{(k_1, k_2, k_3)}(t, q)$. -/
theorem refinedQtCatalan_threePart_symm {R : Type*} [CommSemiring R] (k₁ k₂ k₃ : ℕ) (q t : R) :
    refinedQtCatalan ![k₁, k₂, k₃] q t = refinedQtCatalan ![k₁, k₂, k₃] t q :=
  refinedQtCatalan_symm_of_poly_symm (refinedQtCatalanPoly_threePart_symm k₁ k₂ k₃) q t

/-- Explicit closed form $C_{(k_1, k_2)}(q, t) = \sum_{r = 0}^{k_1} q^r t^{k_1 - r}$ for two-part
$\vec{k}$-Dyck paths over any semiring `R`. -/
theorem refinedQtCatalan_twoPart_eq_sum {R : Type*} [Semiring R] (k₁ k₂ : ℕ) (q t : R) :
    refinedQtCatalan ![k₁, k₂] q t = ∑ r ∈ Finset.range (k₁ + 1), q ^ r * t ^ (k₁ - r) := by
  rw [refinedQtCatalan_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_bij (fun D _ ↦ ⟨D.redRank 1, by
    have h : D.redRank 1 ≤ D.redRank 0 + k₁ := by
      simpa using D.redRank_succ_le (j := 0) (by decide)
    have h0 : D.redRank 0 = 0 := D.redRank_zero (by decide)
    omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro D₁ _ D₂ _ heq
    have h1 : D₁.redRank 1 = D₂.redRank 1 := congrArg Fin.val heq
    exact kDyckPath_eq_of_redRank fun i ↦ by
      fin_cases i <;> [rw [D₁.redRank_zero (by decide), D₂.redRank_zero (by decide)]; exact h1]
  · intro r _
    refine ⟨KDyckPath.ofRedRank ![k₁, k₂] ![0, r.1] (by
      rw [isRedRankSeq_iff]; refine ⟨fun _ ↦ rfl, fun j hj ↦ ?_⟩
      match j with | 0 => change r.1 ≤ 0 + k₁; omega | n + 1 => omega), Finset.mem_univ _, ?_⟩
    ext; dsimp only; rw [KDyckPath.redRank_ofRedRank]; rfl
  · intro D _
    have h0 : D.redRank 0 = 0 := D.redRank_zero (by decide)
    have ht0 : D.rankTableauTop 0 = 0 := D.rankTableauTop_zero (by decide)
    have ht1 : D.rankTableauTop 1 = D.eastRun 0 := D.rankTableauTop_one (by decide)
    have he0 : D.eastRun 0 = D.redRank 0 + k₁ - D.redRank 1 := by
      simpa using D.eastRun_eq_of_lt (j := 0) (by decide)
    have ha : D.area = D.redRank 1 := by rw [D.area_def, Fin.sum_univ_two, h0, Nat.zero_add]
    have hb : D.bounce = k₁ - D.redRank 1 := by
      rw [D.bounce_eq_sum_rankTableauTop, Fin.sum_univ_two, ht0, ht1, Nat.zero_add, he0, h0,
        Nat.zero_add]
    simp only [ha, hb]

/-- Commutative-semiring symmetry $C_{(k_1, k_2)}(q, t) = C_{(k_1, k_2)}(t, q)$. -/
theorem refinedQtCatalan_twoPart_symm {R : Type*} [CommSemiring R] (k₁ k₂ : ℕ) (q t : R) :
    refinedQtCatalan ![k₁, k₂] q t = refinedQtCatalan ![k₁, k₂] t q := by
  rw [refinedQtCatalan_twoPart_eq_sum, refinedQtCatalan_twoPart_eq_sum,
    ← Finset.sum_range_reflect (fun r ↦ t ^ r * q ^ (k₁ - r)) (k₁ + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [show k₁ + 1 - 1 - r = k₁ - r by omega, show k₁ - (k₁ - r) = r by omega, mul_comm]

/-- Polynomial $q,t$-symmetry of $C_{(k_1, k_2)}(X_0, X_1)$ for all $k_1, k_2 \in \mathbb{N}$. -/
theorem refinedQtCatalanPoly_twoPart_symm (k₁ k₂ : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![k₁, k₂]) =
      refinedQtCatalanPoly ![k₁, k₂] :=
  refinedQtCatalanPoly_symm_iff_int.mpr (refinedQtCatalan_twoPart_symm k₁ k₂ _ _)

/-- Partition $q,t$-Catalan polynomial symmetry for every partition $\lambda$ of length $2$. -/
theorem partitionQtCatalanPoly_len_two_symm {lam : List ℕ} (h : lam.length = 2) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (partitionQtCatalanPoly lam) =
      partitionQtCatalanPoly lam := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h
  refine partitionQtCatalanPoly_symm_of_forall fun k _ ↦ ?_
  rw [show k = ![k 0, k 1] by ext i; fin_cases i <;> rfl]
  exact refinedQtCatalanPoly_twoPart_symm (k 0) (k 1)

/-- Partition $q,t$-symmetry $C_\lambda(q, t) = C_\lambda(t, q)$ for $\ell(\lambda) = 2$. -/
theorem partitionQtCatalan_len_two_symm {R : Type*} [CommSemiring R] {lam : List ℕ}
    (h : lam.length = 2) (q t : R) :
    partitionQtCatalan lam q t = partitionQtCatalan lam t q :=
  partitionQtCatalan_symm_of_poly_symm (partitionQtCatalanPoly_len_two_symm h) q t

/-- Partition $q,t$-Catalan polynomial symmetry for every partition $\lambda$ of length $3$. -/
theorem partitionQtCatalanPoly_len_three_symm {lam : List ℕ} (h : lam.length = 3) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (partitionQtCatalanPoly lam) =
      partitionQtCatalanPoly lam := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp h
  refine partitionQtCatalanPoly_symm_of_forall fun k _ ↦ ?_
  rw [show k = ![k 0, k 1, k 2] by ext i; fin_cases i <;> rfl]
  exact refinedQtCatalanPoly_threePart_symm (k 0) (k 1) (k 2)

/-- Partition $q,t$-symmetry $C_\lambda(q, t) = C_\lambda(t, q)$ for $\ell(\lambda) = 3$. -/
theorem partitionQtCatalan_len_three_symm {R : Type*} [CommSemiring R] {lam : List ℕ}
    (h : lam.length = 3) (q t : R) :
    partitionQtCatalan lam q t = partitionQtCatalan lam t q :=
  partitionQtCatalan_symm_of_poly_symm (partitionQtCatalanPoly_len_three_symm h) q t

end SymmetryCorollaries

end Papers.arxiv_2407_21226
