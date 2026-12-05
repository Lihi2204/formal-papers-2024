module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.SparseDefs
public import Papers.arxiv_2406_14317.SpaceTime
public import Papers.arxiv_2406_14317.SparseBackwardEulerCore

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sparse Low-Order Space-Time Implicit DGSEM: Algebraic and Coercivity Infrastructure

Temporal summation-by-parts (SBP), geometric-weight M-matrix coercivity
(`sparse_temporal_mmatrix_coercivity`), spatial skew-symmetric flux decompositions
(`sparseSkewFluxX`, `sparseSkewFluxY`), and exponentially weighted `L¹` cell weights
(`sparseCellExpWeight`) for the sparse low-order operators (`arXiv:2406.14317`,
Remark `rk:sparse_low_order`, L1006–1009).
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

/-- Two-dimensional Euclidean vector space `ℝ²`. -/
abbrev SpVec2 := EuclideanSpace ℝ (Fin 2)
/-- Spatial nodal field on a `SparseDGSEMMesh K p`. -/
abbrev SpDGField (K : Type*) (p : ℕ) := K → Fin (p + 1) → Fin (p + 1) → ℝ
/-- Space-time nodal field on a `SparseDGSEMMesh K p` with `q + 1` temporal nodes. -/
abbrev SpSTField (K : Type*) (p q : ℕ) :=
  K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ

/-! ### 1. Sparse Temporal SBP, Skew Flux, and Geometric-Weight M-Matrix Coercivity -/

section SparseTemporal

private lemma spSbpBoundaryOp_row_mul {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1))
    (G : Fin (p + 1) → ℝ) :
    ∑ k : Fin (p + 1), sbpBoundaryOp (p + 1) i k * G k =
      (if i = Fin.last p then G (Fin.last p) else 0) - (if i = 0 then G 0 else 0) := by
  simp [sbpBoundaryOp_eq_outer_sub hp, Matrix.vecMulVec_apply, Pi.single_apply, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem spSum_sbpBoundary_diag_mul {p : ℕ} (hp : 1 ≤ p)
    (G : Fin (p + 1) → Fin (p + 1) → ℝ) :
    ∑ i, ∑ k, sbpBoundaryOp (p + 1) i k * G i k = G (Fin.last p) (Fin.last p) - G 0 0 := by
  simp_rw [spSbpBoundaryOp_row_mul hp, Finset.sum_sub_distrib]; simp

private lemma sparseStiffness_two_mul {p : ℕ} (hp : 1 ≤ p) (i k : Fin (p + 1)) :
    2 * sparseStiffness p i k = (sparseStiffness p i k - sparseStiffness p k i) +
      sbpBoundaryOp (p + 1) i k := by
  have h := congrArg (fun M : Matrix _ _ ℝ ↦ M i k) (sparseStiffness_sbp hp)
  simp only [Matrix.add_apply, Matrix.transpose_apply] at h; linarith

private lemma sparseStiffness_sub_transpose_eq {q : ℕ} (hq : 1 ≤ q) {r m : Fin (q + 1)}
    (hrm : r ≠ m) : sparseStiffness q r m - sparseStiffness q m r = 2 * sparseStiffness q r m := by
  have h := congrArg (fun M : Matrix _ _ ℝ ↦ M r m) (sparseStiffness_sbp hq)
  simp only [Matrix.add_apply, Matrix.transpose_apply] at h
  rw [sbpBoundaryOp_apply_of_ne (by omega) hrm] at h; linarith

private lemma spSbpBoundaryOp_row_mul_ecTimeFlux {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (u : Fin (q + 1) → ℝ) (r : Fin (q + 1)) :
    ∑ m, sbpBoundaryOp (q + 1) r m * ecTimeFlux ϑ (u r) (u m) =
      (if r = Fin.last q then u (Fin.last q) else 0) - (if r = 0 then u 0 else 0) := by
  rw [spSbpBoundaryOp_row_mul hq]
  have h0_ne : (0 : Fin (q + 1)) ≠ Fin.last q := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  by_cases h1 : r = Fin.last q
  · subst h1; simp only [↓reduceIte, h0_ne.symm, ecTimeFlux_self hϑ]
  · by_cases h2 : r = 0
    · subst h2; simp only [h1, ↓reduceIte, ecTimeFlux_self hϑ]
    · simp only [h1, h2, ↓reduceIte]

theorem sum_sparseSpaceTimeTimeOp_eq {q : ℕ} (hq : 1 ≤ q) (uEc : ℝ → ℝ → ℝ) (dn uPrev : ℝ)
    (u : Fin (q + 1) → ℝ) (huEc_symm : ∀ r m, uEc (u r) (u m) = uEc (u m) (u r))
    (huEc_cons : ∀ r, uEc (u r) (u r) = u r) :
    ∑ r : Fin (q + 1), sparseSpaceTimeTimeOp q uEc dn uPrev u r = u (Fin.last q) - uPrev := by
  simp_rw [sparseSpaceTimeTimeOp_def, Finset.sum_add_distrib, sparseStiffness_two_mul hq,
    add_mul, Finset.sum_add_distrib]
  rw [sum_skew_eq_zero _ fun r m ↦ by rw [huEc_symm r m]; ring, zero_add,
    spSum_sbpBoundary_diag_mul hq fun r m ↦ uEc (u r) (u m), huEc_cons, huEc_cons,
    show ∑ r : Fin (q + 1), (if r = 0 then u 0 - uPrev else 0) = u 0 - uPrev by simp,
    show ∑ r, dn * gllRefWeights q r * ∑ m, gllRefWeights q m * (u r - u m) = 0 from by
      simp_rw [Finset.mul_sum]; exact sum_skew_eq_zero _ fun r m ↦ by ring]; ring

private noncomputable def sparseTimeSkewFlux (q : ℕ) (ϑ : ℝ → ℝ) (dn : ℝ) (r m : Fin (q + 1))
    (a b : ℝ) : ℝ :=
  (sparseStiffness q r m - sparseStiffness q m r) * ecTimeFlux ϑ a b +
    dn * gllRefWeights q r * gllRefWeights q m * (a - b)

private lemma sparseTimeSkewFlux_skew (q : ℕ) (ϑ : ℝ → ℝ) (dn : ℝ) (r m : Fin (q + 1))
    (a b : ℝ) : sparseTimeSkewFlux q ϑ dn r m a b = -sparseTimeSkewFlux q ϑ dn m r b a := by
  dsimp only [sparseTimeSkewFlux]; rw [ecTimeFlux_symm ϑ a b]; ring

theorem monotoneOn_sparseSkew_add_visc {n : ℕ} (hn : 1 ≤ n) (F : ℝ → ℝ → ℝ)
    {m M Lf c : ℝ} (hLf : 0 ≤ Lf) (hc : 2 * Lf * sparseMaxOffDiagDiffRatio n ≤ c)
    (i k : Fin (n + 1)) (b : ℝ)
    (hLip : ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M, |F a₁ b - F a₂ b| ≤ Lf * |a₁ - a₂|) :
    MonotoneOn (fun a ↦ (sparseStiffness n i k - sparseStiffness n k i) * F a b +
      c * gllRefWeights n i * gllRefWeights n k * (a - b)) (Set.Icc m M) := by
  intro a₁ ha₁ a₂ ha₂ hle; let Q := sparseStiffness n; let ω := gllRefWeights n
  have hc_nn : 0 ≤ c :=
    (mul_nonneg (mul_nonneg two_pos.le hLf) (sparseMaxOffDiagDiffRatio_nonneg n)).trans hc
  have hwi := gllRefWeights_pos hn i; have hwk := gllRefWeights_pos hn k; by_cases hik : i = k
  · subst hik; simp only [sub_self, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle b) (by positivity [hc_nn, hwi.le])
  · have hQ_abs : |Q i k - Q k i| ≤ 2 * ω i * ω k * sparseMaxOffDiagDiffRatio n := by
      rw [sparseStiffness_sub_transpose_eq hn hik, abs_mul, abs_two,
        ← stiffnessMatrix_sparseDiffMatrix hn, stiffnessMatrix_apply, abs_mul, abs_of_pos hwi]
      calc 2 * (ω i * |sparseDiffMatrix n i k|)
          = 2 * ω i * ω k * (|sparseDiffMatrix n i k| / ω k) := by
            dsimp only [ω]; field_simp [hwk.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_sparseDiffMatrix_le hn hik)
            (by positivity [hwi.le, hwk.le])
    have h1 : |Q i k - Q k i| * |F a₂ b - F a₁ b| ≤ c * ω i * ω k * (a₂ - a₁) := calc
      _ ≤ (2 * ω i * ω k * sparseMaxOffDiagDiffRatio n) * (Lf * |a₁ - a₂|) := mul_le_mul hQ_abs
          (by rw [abs_sub_comm]; exact hLip a₁ ha₁ a₂ ha₂) (abs_nonneg _)
          (by positivity [hwi, hwk, sparseMaxOffDiagDiffRatio_nonneg n])
      _ = (2 * Lf * sparseMaxOffDiagDiffRatio n) * (ω i * ω k * (a₂ - a₁)) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      _ ≤ c * (ω i * ω k * (a₂ - a₁)) :=
          mul_le_mul_of_nonneg_right hc (by positivity [hwi, hwk, sub_nonneg.mpr hle])
      _ = _ := by ring
    have hneg : -(|Q i k - Q k i| * |F a₂ b - F a₁ b|) ≤ (Q i k - Q k i) * (F a₂ b - F a₁ b) := by
      rw [← abs_mul]; exact neg_abs_le _
    change (Q i k - Q k i) * F a₁ b + c * ω i * ω k * (a₁ - b) ≤
      (Q i k - Q k i) * F a₂ b + c * ω i * ω k * (a₂ - b); linarith

private lemma sparseTimeSkewFlux_sub_ge_of_stiffness_pos {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (dn : ℝ) {r m : Fin (q + 1)}
    (hQ : 0 < sparseStiffness q r m) (a₁ a₂ b : ℝ) :
    dn * gllRefWeights q r * gllRefWeights q m * |a₁ - a₂| ≤
      |sparseTimeSkewFlux q ϑ dn r m a₁ b - sparseTimeSkewFlux q ϑ dn r m a₂ b| := by
  have hdiff_nn : 0 ≤ sparseStiffness q r m - sparseStiffness q m r := by
    by_cases hrm : r = m; · subst hrm; simp
    · rw [sparseStiffness_sub_transpose_eq hq hrm]; linarith
  have hmono : ∀ x y : ℝ, y ≤ x → dn * gllRefWeights q r * gllRefWeights q m * (x - y) ≤
      sparseTimeSkewFlux q ϑ dn r m x b - sparseTimeSkewFlux q ϑ dn r m y b := fun x y hyx ↦ by
    dsimp only [sparseTimeSkewFlux]
    linarith [mul_nonneg hdiff_nn (sub_nonneg.mpr (ecTimeFlux_mono_left (uR := b) hϑ hyx))]
  rcases le_total a₁ a₂ with h | h
  · rw [abs_sub_comm a₁ a₂, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact (hmono a₂ a₁ h).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact (hmono a₁ a₂ h).trans (le_abs_self _)

private lemma abs_sparseTimeSkewFlux_sub_le {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) {m_bd M_bd dn : ℝ} (hdn : 0 ≤ dn)
    (r m : Fin (q + 1)) {a₁ a₂ b : ℝ} (ha₁ : a₁ ∈ Set.Icc m_bd M_bd)
    (ha₂ : a₂ ∈ Set.Icc m_bd M_bd) (hb : b ∈ Set.Icc m_bd M_bd) :
    |sparseTimeSkewFlux q ϑ dn r m a₁ b - sparseTimeSkewFlux q ϑ dn r m a₂ b| ≤
      (2 * |sparseStiffness q r m| * entropyRatioBound ϑ m_bd M_bd +
        dn * gllRefWeights q r * gllRefWeights q m) * |a₁ - a₂| := by
  let Q := sparseStiffness q; let ω := gllRefWeights q; dsimp only [sparseTimeSkewFlux]
  rw [show ((Q r m - Q m r) * ecTimeFlux ϑ a₁ b + dn * ω r * ω m * (a₁ - b)) -
      ((Q r m - Q m r) * ecTimeFlux ϑ a₂ b + dn * ω r * ω m * (a₂ - b)) =
      (Q r m - Q m r) * (ecTimeFlux ϑ a₁ b - ecTimeFlux ϑ a₂ b) + dn * ω r * ω m * (a₁ - a₂) by
    ring]
  have hQ_abs : |Q r m - Q m r| ≤ 2 * |Q r m| := by
    by_cases hrm : r = m; · subst hrm; rw [sub_self, abs_zero]; positivity
    · rw [sparseStiffness_sub_transpose_eq hq hrm, abs_mul, abs_two]
  have h1 : |(Q r m - Q m r) * (ecTimeFlux ϑ a₁ b - ecTimeFlux ϑ a₂ b)| ≤
      2 * |Q r m| * entropyRatioBound ϑ m_bd M_bd * |a₁ - a₂| := by
    rw [abs_mul]; exact (mul_le_mul hQ_abs (abs_ecTimeFlux_sub_left_le hϑ ha₁ ha₂ hb)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : |dn * ω r * ω m * (a₁ - a₂)| = dn * ω r * ω m * |a₁ - a₂| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hdn
      (gllRefWeights_pos hq r).le) (gllRefWeights_pos hq m).le)]
  exact (abs_add_le _ _).trans (by linarith)

private lemma sparseSpaceTimeTimeOp_sub_eq_sbp_plus_skew {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (dn uPrev : ℝ) (u w : Fin (q + 1) → ℝ) (r : Fin (q + 1)) :
    sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev u r -
        sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev w r =
      (if r = Fin.last q then u (Fin.last q) - w (Fin.last q) else 0) +
        ∑ m, (sparseTimeSkewFlux q ϑ dn r m (u r) (u m) -
          sparseTimeSkewFlux q ϑ dn r m (w r) (w m)) := by
  have hsingle : ∀ z : Fin (q + 1) → ℝ,
      sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev z r =
        (if r = Fin.last q then z (Fin.last q) else 0) - (if r = 0 then uPrev else 0) +
          ∑ m, sparseTimeSkewFlux q ϑ dn r m (z r) (z m) := fun z ↦ by
    rw [sparseSpaceTimeTimeOp_def,
      show ∑ m, 2 * sparseStiffness q r m * ecTimeFlux ϑ (z r) (z m) =
        (∑ m, (sparseStiffness q r m - sparseStiffness q m r) * ecTimeFlux ϑ (z r) (z m)) +
          ((if r = Fin.last q then z (Fin.last q) else 0) - (if r = 0 then z 0 else 0)) from by
      simp_rw [sparseStiffness_two_mul hq, add_mul, Finset.sum_add_distrib,
        spSbpBoundaryOp_row_mul_ecTimeFlux hq hϑ],
      show dn * gllRefWeights q r * ∑ m : Fin (q + 1), gllRefWeights q m * (z r - z m) =
        ∑ m, dn * gllRefWeights q r * gllRefWeights q m * (z r - z m) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp_rw [sparseTimeSkewFlux, Finset.sum_add_distrib]
    by_cases hr0 : r = 0 <;> simp [hr0] <;> ring
  rw [hsingle u, hsingle w, add_sub_add_comm, ← Finset.sum_sub_distrib]; split_ifs <;> linarith

theorem abs_sparseSpaceTimeTimeOp_sub_le {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) {m_bd M_bd dn : ℝ} (hmM : m_bd ≤ M_bd) (hdn : 0 ≤ dn)
    (uPrev : ℝ) {u w : Fin (q + 1) → ℝ} (hu : ∀ r, u r ∈ Set.Icc m_bd M_bd)
    (hw : ∀ r, w r ∈ Set.Icc m_bd M_bd) (r : Fin (q + 1)) :
    |sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev u r -
        sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev w r| ≤
      (M_bd - m_bd) + ∑ m : Fin (q + 1),
        ((2 * |sparseStiffness q r m| * entropyRatioBound ϑ m_bd M_bd +
            dn * gllRefWeights q r * gllRefWeights q m) +
          (2 * |sparseStiffness q m r| * entropyRatioBound ϑ m_bd M_bd +
            dn * gllRefWeights q m * gllRefWeights q r)) * (M_bd - m_bd) := by
  have hbd : ∀ r', |u r' - w r'| ≤ M_bd - m_bd := fun r' ↦
    abs_le.mpr ⟨by linarith [(hu r').1, (hw r').2], by linarith [(hu r').2, (hw r').1]⟩
  rw [sparseSpaceTimeTimeOp_sub_eq_sbp_plus_skew hq hϑ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun m _ ↦ ?_)))
  · by_cases hr : r = Fin.last q <;> simp [hr, hbd, sub_nonneg.mpr hmM]
  · let Q := sparseStiffness q; let Lu := entropyRatioBound ϑ m_bd M_bd; let ω := gllRefWeights q
    have h1 := abs_sparseTimeSkewFlux_sub_le hq hϑ hdn r m (hu r) (hw r) (hu m)
    have h2 : |sparseTimeSkewFlux q ϑ dn r m (w r) (u m) -
        sparseTimeSkewFlux q ϑ dn r m (w r) (w m)| ≤
        (2 * |Q m r| * Lu + dn * ω m * ω r) * |u m - w m| := by
      rw [sparseTimeSkewFlux_skew q ϑ dn r m (w r) (u m),
        sparseTimeSkewFlux_skew q ϑ dn r m (w r) (w m), neg_sub_neg, abs_sub_comm]
      exact abs_sparseTimeSkewFlux_sub_le hq hϑ hdn m r (hu m) (hw m) (hw r)
    have htri := abs_sub_le (sparseTimeSkewFlux q ϑ dn r m (u r) (u m))
      (sparseTimeSkewFlux q ϑ dn r m (w r) (u m)) (sparseTimeSkewFlux q ϑ dn r m (w r) (w m))
    have hLu := entropyRatioBound_nonneg hϑ m_bd M_bd
    have hwr := (gllRefWeights_pos hq r).le; have hwm := (gllRefWeights_pos hq m).le
    nlinarith [hbd r, hbd m, show 0 ≤ 2 * |Q r m| * Lu + dn * ω r * ω m by positivity,
      show 0 ≤ 2 * |Q m r| * Lu + dn * ω m * ω r by positivity]

private lemma spSign_mul_sub_eq_abs {a b s : ℝ} (hpos : b < a → s = 1) (hneg : a < b → s = -1) :
    s * (a - b) = |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [hneg hab, neg_one_mul, neg_sub, abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
  · simp
  · rw [hpos hba, one_mul, abs_of_pos (sub_pos.mpr hba)]

private lemma sparseStiffness_superdiag_pos {q : ℕ} {r : Fin (q + 1)}
    (hr : r.1 < q) : 0 < sparseStiffness q r ⟨r.1 + 1, Nat.succ_lt_succ hr⟩ := by
  rw [sparseStiffness_apply]
  have h1 : (⟨r.1 + 1, Nat.succ_lt_succ hr⟩ : Fin (q + 1)) = ⟨min (r.1 + 1) q, by omega⟩ :=
    Fin.ext (by simp [min_eq_left (Nat.succ_le_of_lt hr)])
  have h2 : (⟨r.1 + 1, Nat.succ_lt_succ hr⟩ : Fin (q + 1)) ≠ ⟨r.1 - 1, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  norm_num

private lemma spGeom_weight_row_bound {q : ℕ} {MF cEdge ε R S c₀ : ℝ} (dRow : Fin (q + 1) → ℝ)
    (hMF : 0 < MF) (hcE : 0 < cEdge) (hε : 0 < ε) (hR : 1 < R) (hR_def : R = 2 * MF / cEdge + 2)
    (hS : S = ∑ j ∈ Finset.range q, R ^ j) (hεS : ε * S ≤ 1 / (2 * MF))
    (hc0_1 : c₀ ≤ 1 / 2) (hc0_2 : c₀ ≤ (1 / 2 : ℝ) * ε * cEdge) (hdRow : ∀ r, 0 ≤ dRow r)
    (Δ : Fin (q + 1) → Fin (q + 1) → ℝ) (hΔ_nn : ∀ r m, 0 ≤ Δ r m)
    (hΔ_row : ∀ r, (1 / 2 : ℝ) * ∑ m, Δ r m ≤ MF * dRow r)
    (hΔ_edge : ∀ r : Fin (q + 1), ∀ hr : r.1 < q,
      cEdge * dRow r ≤ (1 / 2 : ℝ) * Δ r ⟨r.1 + 1, Nat.succ_lt_succ hr⟩)
    (r : Fin (q + 1)) :
    let ψ : Fin (q + 1) → ℝ := fun r' ↦ 1 + ε * ∑ j ∈ Finset.Ico r'.1 q, R ^ j
    c₀ * dRow r ≤ (if r =
      Fin.last q then dRow r else 0) + (1 / 2 : ℝ) * ∑ m, (ψ r - ψ m) * Δ r m := by
  intro ψ; have hR_pos : 0 < R := zero_lt_one.trans hR
  by_cases hrl : r = Fin.last q
  · subst hrl; simp only [↓reduceIte, show ψ (Fin.last q) = 1 from by simp [ψ]]
    have hsub_ge : ∀ m, -(1 / (2 * MF)) ≤ 1 - ψ m := fun m ↦ by
      have hsub : ∑ j ∈ Finset.Ico m.1 q, R ^ j ≤ S := by
        rw [hS]; exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
          fun j _ _ ↦ (pow_pos hR_pos j).le
      dsimp only [ψ]; linarith [mul_le_mul_of_nonneg_left hsub hε.le]
    have hsum2 := (Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_right (hsub_ge m) (hΔ_nn (Fin.last q) m)).trans_eq'
        (by rw [← Finset.mul_sum])
    have hmf := mul_le_mul_of_nonpos_left (hΔ_row (Fin.last q))
      (neg_nonpos.mpr (one_div_nonneg.mpr (mul_pos two_pos hMF).le))
    have h12 : -(1 / (2 * MF)) * (MF * dRow (Fin.last q)) = -(1 / 2 : ℝ) * dRow (Fin.last q) := by
      field_simp [hMF.ne']
    nlinarith [mul_le_mul_of_nonneg_right hc0_1 (hdRow (Fin.last q))]
  · have hr_lt : r.1 < q :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) fun h ↦ hrl (Fin.ext (by simp [h]))
    simp only [hrl, ↓reduceIte, zero_add]
    let r1 : Fin (q + 1) := ⟨r.1 + 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1), mul_add]
    have hψ_diff : ψ r - ψ r1 = ε * R ^ r.1 := by
      dsimp only [ψ, r1]; rw [Finset.sum_eq_sum_Ico_succ_bot hr_lt]; ring
    have hsuper : ε * R ^ r.1 * cEdge * dRow r ≤ (1 / 2 : ℝ) * ((ψ r - ψ r1) * Δ r r1) := by
      rw [hψ_diff]; linarith [mul_le_mul_of_nonneg_left (hΔ_edge r hr_lt)
        (mul_nonneg hε.le (pow_pos hR_pos r.1).le)]
    have hgeom : ∑ j ∈ Finset.range r.1, R ^ j ≤ R ^ r.1 / (R - 1) :=
      (le_div_iff₀ (sub_pos.mpr hR)).mpr (by rw [geom_sum_mul]; linarith)
    have htail_bd : ∀ m : Fin (q + 1), -(ε * (R ^ r.1 / (R - 1))) ≤ ψ r - ψ m := fun m ↦ by
      rcases le_or_gt r.1 m.1 with hrm | hmr
      · have hsub : ∑ j ∈ Finset.Ico m.1 q, R ^ j ≤ ∑ j ∈ Finset.Ico r.1 q, R ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hrm le_rfl)
            fun j _ _ ↦ (pow_pos hR_pos j).le
        dsimp only [ψ]; linarith [mul_le_mul_of_nonneg_left hsub hε.le,
          mul_nonneg hε.le (div_nonneg (pow_pos hR_pos r.1).le (sub_pos.mpr hR).le)]
      · have hsplit := Finset.sum_Ico_consecutive (fun j ↦ R ^ j) hmr.le hr_lt.le
        have hsub : ∑ j ∈ Finset.Ico m.1 r.1, R ^ j ≤ ∑ j ∈ Finset.range r.1, R ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            fun j _ _ ↦ (pow_pos hR_pos j).le
        have hdiff : ψ m - ψ r = ε * ∑ j ∈ Finset.Ico m.1 r.1, R ^ j := by
          dsimp only [ψ]; rw [← hsplit, mul_add]; ring
        linarith [mul_le_mul_of_nonneg_left (hsub.trans hgeom) hε.le]
    have hrest : -(ε * (R ^ r.1 / (R - 1)) * MF * dRow r) ≤
        (1 / 2 : ℝ) * ∑ m ∈ Finset.univ.erase r1, (ψ r - ψ m) * Δ r m := by
      have h2 := (Finset.sum_le_sum fun m (_ : m ∈ Finset.univ.erase r1) ↦
        mul_le_mul_of_nonneg_right (htail_bd m) (hΔ_nn r m)).trans_eq' (by rw [← Finset.mul_sum])
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r1 Finset.univ)
        fun m _ _ ↦ hΔ_nn r m
      have hmf := mul_le_mul_of_nonpos_left
        ((mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (hΔ_row r))
        (neg_nonpos.mpr (mul_nonneg hε.le (div_nonneg (pow_pos hR_pos r.1).le (sub_pos.mpr hR).le)))
      linarith
    have hfrac : MF / (R - 1) ≤ cEdge / 2 := by
      rw [div_le_div_iff₀ (sub_pos.mpr hR) two_pos]
      have h2 : 2 * MF < (R - 1) * cEdge := (div_lt_iff₀ hcE).mp (by rw [hR_def]; linarith)
      linarith
    have hnet : ε * (R ^ r.1 / (R - 1)) * MF ≤ (1 / 2 : ℝ) * ε * R ^ r.1 * cEdge := by
      have hle := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hε.le (pow_pos hR_pos r.1).le)
      linarith [show ε * R ^ r.1 * (MF / (R - 1)) = ε * (R ^ r.1 / (R - 1)) * MF by ring,
        show ε * R ^ r.1 * (cEdge / 2) = (1 / 2 : ℝ) * ε * R ^ r.1 * cEdge by ring]
    have hc0_le : c₀ ≤ (1 / 2 : ℝ) * ε * R ^ r.1 * cEdge := calc
      c₀ ≤ (1 / 2 : ℝ) * ε * cEdge := hc0_2
      _ = (1 / 2 : ℝ) * ε * 1 * cEdge := by ring
      _ ≤ (1 / 2 : ℝ) * ε * R ^ r.1 * cEdge := by
        have h1 : (1 : ℝ) ≤ R ^ r.1 := one_le_pow₀ hR.le; gcongr
    nlinarith [mul_le_mul_of_nonneg_right hc0_le (hdRow r),
      mul_le_mul_of_nonneg_right hnet (hdRow r)]

/-- **Sparse temporal M-matrix coercivity**: using the geometric-progression test weight
`ψ r = 1 + ε * ∑ j ∈ Ico r q, R ^ j` (`R = 2 * MF / cEdge + 2`), the sparse temporal operator
`sparseSpaceTimeTimeOp q` satisfies a uniform weighted `L¹` coercivity estimate for all `q ≥ 1`. -/
theorem sparse_temporal_mmatrix_coercivity {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) {m_bd M_bd dn : ℝ} (hmM : m_bd < M_bd)
    (hdn : 2 * entropyRatioBound ϑ m_bd M_bd * sparseMaxOffDiagDiffRatio q ≤ dn) :
    ∃ (ψ : Fin (q + 1) → ℝ) (c₀ : ℝ), 0 < c₀ ∧ (∀ r, ψ r ∈ Set.Icc (1 : ℝ) 2) ∧
      ∀ (uPrev : ℝ) (u w : Fin (q + 1) → ℝ),
        (∀ r, u r ∈ Set.Icc m_bd M_bd) → (∀ r, w r ∈ Set.Icc m_bd M_bd) →
        c₀ * ∑ r : Fin (q + 1), |u r - w r| ≤
          ∑ r : Fin (q + 1),
            ψ r * (if w r < u r then (1 : ℝ) else if u r < w r then -1 else 0) *
              (sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev u r -
                sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev w r) := by
  let Q := sparseStiffness q; let ω := gllRefWeights q; let Lu := entropyRatioBound ϑ m_bd M_bd
  have hLu_ge1 := one_le_entropyRatioBound hϑ hmM
  have hdn_pos : 0 < dn := lt_of_lt_of_le (by positivity [sparseMaxOffDiagDiffRatio_pos hq]) hdn
  let ωMin : ℝ := Finset.univ.inf' Finset.univ_nonempty ω
  have hωMin_pos : 0 < ωMin := (Finset.lt_inf'_iff _).mpr fun r _ ↦ gllRefWeights_pos hq r
  let cEdge : ℝ := dn * ωMin ^ 2; have hcEdge_pos : 0 < cEdge := by positivity
  let MF : ℝ := 1 + 2 * (∑ a : Fin (q + 1), ∑ b : Fin (q + 1), |Q a b|) * Lu + 4 * dn
  have hMF_pos : 0 < MF := by
    have hQ_nn : 0 ≤ ∑ a, ∑ b, |Q a b| := by positivity
    linarith [mul_nonneg (mul_nonneg two_pos.le hQ_nn) (zero_le_one.trans hLu_ge1)]
  let R : ℝ := 2 * MF / cEdge + 2
  have hR_gt1 : 1 < R := by dsimp only [R]; linarith [div_pos (mul_pos two_pos hMF_pos) hcEdge_pos]
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  let S : ℝ := ∑ j ∈ Finset.range q, R ^ j
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ pow_pos hR_pos j) ⟨0, Finset.mem_range.mpr hq⟩
  let ε : ℝ := min 1 (1 / (2 * MF)) / S
  have hε_pos : 0 < ε := div_pos (lt_min zero_lt_one (one_div_pos.mpr (by linarith))) hS_pos
  have hεS_le_MF : ε * S ≤ 1 / (2 * MF) := by
    rw [div_mul_cancel₀ _ hS_pos.ne']; exact min_le_right _ _
  let ψ : Fin (q + 1) → ℝ := fun r ↦ 1 + ε * ∑ j ∈ Finset.Ico r.1 q, R ^ j
  have hψ_mem : ∀ r, ψ r ∈ Set.Icc (1 : ℝ) 2 := fun r ↦ by
    have hnn : 0 ≤ ∑ j ∈ Finset.Ico r.1 q, R ^ j :=
      Finset.sum_nonneg fun j _ ↦ (pow_pos hR_pos j).le
    have hsub : ∑ j ∈ Finset.Ico r.1 q, R ^ j ≤ S := Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun j _ _ ↦ (pow_pos hR_pos j).le
    have hεS_le1 : ε * S ≤ 1 := by rw [div_mul_cancel₀ _ hS_pos.ne']; exact min_le_left _ _
    exact ⟨by dsimp [ψ]; linarith [mul_nonneg hε_pos.le hnn],
      by dsimp [ψ]; nlinarith [mul_le_mul_of_nonneg_left hsub hε_pos.le]⟩
  let c₀ : ℝ := min (1 / 2 : ℝ) ((1 / 2 : ℝ) * ε * cEdge)
  refine ⟨ψ, c₀, lt_min (by norm_num) (by positivity), hψ_mem, fun uPrev u w hu hw ↦ ?_⟩
  let s : Fin (q + 1) → ℝ := fun r ↦ if w r < u r then (1 : ℝ) else if u r < w r then -1 else 0
  have hs_abs : ∀ r, |s r| ≤ 1 := fun r ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hs_pos : ∀ r, w r < u r → s r = 1 := fun r h ↦ by dsimp only [s]; simp [h]
  have hs_neg : ∀ r, u r < w r → s r = -1 := fun r h ↦ by dsimp only [s]; simp [not_lt.mpr h.le, h]
  have hrewrite : ∑ r, ψ r * s r * (sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev u r -
        sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev w r) =
      |u (Fin.last q) - w (Fin.last q)| + ∑ r, ∑ m, ψ r * s r *
        (sparseTimeSkewFlux q ϑ dn r m (u r) (u m) -
          sparseTimeSkewFlux q ϑ dn r m (w r) (w m)) := by
    simp_rw [sparseSpaceTimeTimeOp_sub_eq_sbp_plus_skew hq hϑ, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]; congr 1
    rw [Finset.sum_eq_single (Fin.last q) (fun _ _ hr ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, spSign_mul_sub_eq_abs (hs_pos (Fin.last q)) (hs_neg (Fin.last q)),
      show ψ (Fin.last q) = 1 from by simp [ψ], one_mul]
  have hct := sum_weighted_sign_mul_skew_ge (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ rfl) (sparseTimeSkewFlux q ϑ dn) (sparseTimeSkewFlux_skew q ϑ dn)
    (fun r m _ hb ↦ monotoneOn_sparseSkew_add_visc hq (ecTimeFlux ϑ)
      (entropyRatioBound_nonneg hϑ m_bd M_bd) hdn r m _ fun _ ha₁ _ ha₂ ↦
        abs_ecTimeFlux_sub_left_le hϑ ha₁ ha₂ hb)
    u w hu hw ψ (fun r ↦ by linarith [(hψ_mem r).1]) s hs_abs hs_pos hs_neg
  simp only [one_mul] at hct
  let Δ : Fin (q + 1) → Fin (q + 1) → ℝ := fun r m ↦
    |sparseTimeSkewFlux q ϑ dn r m (u r) (u m) - sparseTimeSkewFlux q ϑ dn r m (w r) (u m)| +
      |sparseTimeSkewFlux q ϑ dn r m (u r) (w m) - sparseTimeSkewFlux q ϑ dn r m (w r) (w m)|
  have hΔ_nn : ∀ r m, 0 ≤ Δ r m := fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hΔ_row : ∀ r : Fin (q + 1), (1 / 2 : ℝ) * ∑ m, Δ r m ≤ MF * |u r - w r| := fun r ↦ by
    have hterm : ∀ m, (1 / 2 : ℝ) * Δ r m ≤ (2 * |Q r m| * Lu + dn * ω r * ω m) * |u r - w r| :=
      fun m ↦ by dsimp only [Δ, Q, Lu, ω]; linarith
        [abs_sparseTimeSkewFlux_sub_le hq hϑ hdn_pos.le r m (hu r) (hw r) (hu m),
         abs_sparseTimeSkewFlux_sub_le hq hϑ hdn_pos.le r m (hu r) (hw r) (hw m)]
    have hrow_Q : ∑ m, |Q r m| ≤ ∑ a, ∑ b, |Q a b| := Finset.single_le_sum
      (f := fun a ↦ ∑ b : Fin (q + 1), |Q a b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
    have hrow_w : ∑ m, dn * ω r * ω m ≤ 4 * dn := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_gllRefWeights hq]
      nlinarith [gllRefWeights_le_two hq r]
    have hMF_ge : 2 * (∑ m, |Q r m|) * Lu + ∑ m, dn * ω r * ω m ≤ MF := by
      dsimp only [MF]; nlinarith [zero_le_one.trans hLu_ge1]
    rw [Finset.mul_sum]; refine ((Finset.sum_le_sum fun m _ ↦ hterm m).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_right hMF_ge (abs_nonneg _))
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have hΔ_edge : ∀ (r : Fin (q + 1)) (hr : r.1 < q),
      cEdge * |u r - w r| ≤ (1 / 2 : ℝ) * Δ r ⟨r.1 + 1, Nat.succ_lt_succ hr⟩ := fun r hr ↦ by
    let m : Fin (q + 1) := ⟨r.1 + 1, Nat.succ_lt_succ hr⟩
    have hQ := sparseStiffness_superdiag_pos hr
    have hsq : ωMin ^ 2 ≤ ω r * ω m := by
      rw [sq]; exact mul_le_mul (Finset.inf'_le _ (Finset.mem_univ r))
        (Finset.inf'_le _ (Finset.mem_univ m)) hωMin_pos.le (gllRefWeights_pos hq r).le
    have hle : cEdge * |u r - w r| ≤ dn * ω r * ω m * |u r - w r| :=
      mul_le_mul_of_nonneg_right (by dsimp only [cEdge]; nlinarith) (abs_nonneg _)
    dsimp only [Δ, ω]
    linarith [sparseTimeSkewFlux_sub_ge_of_stiffness_pos hq hϑ dn hQ (u r) (w r) (u m),
      sparseTimeSkewFlux_sub_ge_of_stiffness_pos hq hϑ dn hQ (u r) (w r) (w m)]
  have hsum_rows : c₀ * ∑ r, |u r - w r| ≤ |u (Fin.last q) - w (Fin.last q)| +
      (1 / 2 : ℝ) * ∑ r, ∑ m, (ψ r - ψ m) * Δ r m := by
    rw [Finset.mul_sum, show |u (Fin.last q) - w (Fin.last q)| =
        ∑ r : Fin (q + 1), if r = Fin.last q then |u r - w r| else 0 by simp,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ ↦ spGeom_weight_row_bound (fun r' ↦ |u r' - w r'|)
      hMF_pos hcEdge_pos hε_pos hR_gt1 rfl rfl hεS_le_MF (min_le_left _ _) (min_le_right _ _)
      (fun r' ↦ abs_nonneg _) Δ hΔ_nn hΔ_row hΔ_edge r
  linarith [hrewrite, hct, hsum_rows]

end SparseTemporal

/-! ### 2. Sparse Spatial Mesh Algebra, Skew Decomposition, and Exponential Cell Weights -/

section SparseSpatialAlgebra

theorem sparse_jac_pos {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p) (κ : K)
    (i j : Fin (p + 1)) : 0 < mesh.jac κ i j :=
  lt_of_lt_of_le (by positivity [mesh.β_pos, mesh.h_pos]) (mesh.jac_lower κ i j)

theorem sparse_cellVol_pos {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p) (κ : K)
    (i j : Fin (p + 1)) : 0 < gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j :=
  mul_pos (mul_pos (gllRefWeights_pos mesh.hp i) (gllRefWeights_pos mesh.hp j))
    (sparse_jac_pos mesh κ i j)

theorem sparseCellMeasure_mul_average_sub {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (κ : K) (A B : SpDGField K p) :
    sparseCellMeasure mesh κ * (sparseCellAverage mesh κ A - sparseCellAverage mesh κ B) =
      ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * (A κ i j - B κ i j) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, sparseCellAverage_def, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  all_goals field_simp [(sparseCellMeasure_pos mesh κ).ne']

theorem sp_sum_swap_3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, f a b c = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

theorem sum_sparseGraphViscosity_skew_diff_eq_zero {K : Type*} {p : ℕ}
    (mesh : SparseDGSEMMesh K p) (d : K → ℝ) (η : Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K) :
    ∑ i, ∑ j, d κ * gllRefWeights p i * gllRefWeights p j * ∑ k, gllRefWeights p k *
        (‖mesh.nXi κ i k j‖ * (η k j - η i j) + ‖mesh.nEta κ i j k‖ * (η i k - η i j)) = 0 := by
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun j _ ↦ sum_skew_eq_zero _ fun i k ↦ by
      rw [mesh.nXi_symm κ i k j]; ring,
    Finset.sum_eq_zero fun i _ ↦ sum_skew_eq_zero _ fun j k ↦ by
      rw [mesh.nEta_symm κ i j k]; ring, add_zero]

theorem summable_sparseCellMeasure_mul_sparseCellExpWeight {K : Type*} {p : ℕ}
    (mesh : SparseDGSEMMesh K p) {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun κ : K ↦ sparseCellMeasure mesh κ * sparseCellExpWeight mesh γ κ) :=
  summable_sparseCellMeasure_mul_cellExpWeight mesh hγ

theorem tsum_sparse_opp_face_swap_of_abs {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (g : K → EdgeSide → Fin (p + 1) → ℝ)
    (hg_sum : Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1), |g κ e k|)) :
    ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), g κ e k =
      ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1),
        g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2 :=
  sparse_tsum_opp_face_swap_of_abs mesh g hg_sum

theorem tsum_sparse_opp_face_swap {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (g : K → EdgeSide → Fin (p + 1) → ℝ) (hg_nn : ∀ κ e k, 0 ≤ g κ e k)
    (hg_sum : Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1), g κ e k)) :
    ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), g κ e k =
      ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1),
        g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2 :=
  tsum_sparse_opp_face_swap_of_abs mesh g (by simpa only [abs_of_nonneg (hg_nn _ _ _)] using hg_sum)

end SparseSpatialAlgebra

end Papers.arxiv_2406_14317
