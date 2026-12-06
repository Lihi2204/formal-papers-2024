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

public import PaperLib.Combinatorics.SimpleGraph.Energetic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2404_03905.SecondarySpectrum
public import Papers.arxiv_2404_03905.Spectrum

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Witnesses and Source Discrepancy Counterexamples

This module constructs connected finite simple graph witnesses and explicit counterexamples
clarifying hypothesis boundaries and algebraic discrepancies in Najiya V K and Chithra A V
(`arXiv:2404.03905v1`), covering non-regular borderenergetic graphs, middle graphs, central
graphs, $m$-splitting graphs, closed splitting graphs, iterated line graphs, double shadow
graphs, and splitting graphs.

## Main declarations

- `Papers.arxiv_2404_03905.isBorderenergetic_not_convexAdjBorderenergeticAt_witness`
- `Papers.arxiv_2404_03905.exists_connected_borderenergetic_not_convexAdjBorderenergeticAt`
- `Papers.arxiv_2404_03905.convexAdjEnergy_middleGraph_cycleGraph_four_half_ne_unshifted`
- `Papers.arxiv_2404_03905.convexAdjSpectrum_centralGraph_cycleGraph_four_tenth_ne`
- `Papers.arxiv_2404_03905.convexAdjEnergy_centralGraph_cycleGraph_four_half_ne`
- `Papers.arxiv_2404_03905.convexAdjSpectrum_centralGraph_top_three_quarter_ne`
- `Papers.arxiv_2404_03905.convexAdjSpectrum_multiSplittingGraph_cycleGraph_four_one_half_ne`
- `Papers.arxiv_2404_03905.convexAdjEnergy_multiSplittingGraph_cycleGraph_four_one_half_ne`
- `Papers.arxiv_2404_03905.convexAdjEnergy_multiSplittingGraph_cycleGraph_four_two_half_gt_sum`
- `Papers.arxiv_2404_03905.convexAdjEnergy_closedSplittingGraph_top_four_fifth_ne`
- `Papers.arxiv_2404_03905.convexAdjEnergy_iteratedLineGraph_top_four_two_half_ne`
- `Papers.arxiv_2404_03905.energy_iteratedLineGraph_cycleGraph_four_two_ne_zero`
- `Papers.arxiv_2404_03905.not_areConvexAdjEquienergeticAt_pathGraph_three_half`
- `Papers.arxiv_2404_03905.not_convexAdjHyperenergeticAt_splittingGraph_cycleFour_threeTenths`
- `Papers.arxiv_2404_03905.not_isConvexAdjHyperenergeticAt_splittingGraph_cycleGraph_four_half`

## Source correspondence

Corresponds to `unary.tex` (`arXiv:2404.03905v1`): Section 1
(`unary.tex:125`), Section 3.1 (`unary.tex:698–702`), Section 3.2 (`unary.tex:740–767`),
Section 3.3 (`unary.tex:799–813`), Section 3.4 (`unary.tex:863–866`), Section 3 Remark
(`unary.tex:994`), and Section 4 (`unary.tex:1006, 1011`).

## Formalization Notes

Documents concrete finite-graph counterexamples for all statement discrepancies recorded in
`README.md#formalization-notes`.
-/

public section

open Matrix Polynomial SimpleGraph

namespace Papers.arxiv_2404_03905

/-! ### Private Spectral, Connectedness, and Regularity Helpers -/

section PrivateHelpers

private lemma sum_adjEigenvalues_fn_eq_roots_map_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) :
    (∑ i : Fin (Fintype.card V), f (G.adjEigenvalues i)) =
      (((G.adjMatrix ℝ).charpoly.roots).map f).sum := by
  rw [G.roots_charpoly_adjMatrix_real, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl

private lemma connected_top_fin {n : ℕ} [NeZero n] : (⊤ : SimpleGraph (Fin n)).Connected where
  preconnected u v := if h : u = v then h ▸ Reachable.refl u else Adj.reachable h
  nonempty := ⟨0⟩

private lemma connected_cycleGraph_four : (cycleGraph 4).Connected := by
  have h0 : ∀ v : Fin 4, (cycleGraph 4).Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : (cycleGraph 4).Adj 0 1)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private lemma isRegularOfDegree_cycleGraph_four : (cycleGraph 4).IsRegularOfDegree 2 := by
  intro v; fin_cases v <;> decide

private def cycleGraphFourJoinBotIso :
    cycleGraph 4 ≃g (⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2)) where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  invFun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

private lemma roots_charpoly_cycleGraph_four :
    ((cycleGraph 4).adjMatrix ℝ).charpoly.roots = 2 ::ₘ (-2 : ℝ) ::ₘ 0 ::ₘ {0} := by
  have hcp_iso : ((cycleGraph 4).adjMatrix ℝ).charpoly =
      (((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))).adjMatrix ℝ).charpoly := by
    simpa only [convexAdjCharpoly_def, convexAdjMatrix_zero] using
      cycleGraphFourJoinBotIso.convexAdjCharpoly_eq (0 : ℝ)
  have hcp : ((cycleGraph 4).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-2 : ℝ)) *
        (Polynomial.X - Polynomial.C 0) ^ 2 := by
    rw [hcp_iso, charpoly_adjMatrix_join_bot_bot]
    simp only [Fintype.card_fin, map_neg, map_ofNat, map_zero]; norm_num; ring
  have h1 := Polynomial.X_sub_C_ne_zero (2 : ℝ)
  have h2 := Polynomial.X_sub_C_ne_zero (-2 : ℝ)
  have h3 := pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (0 : ℝ))
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C]; rfl

private lemma sum_adjEigenvalues_cycleGraph_four (f : ℝ → ℝ) :
    (∑ i : Fin (Fintype.card (Fin 4)), f ((cycleGraph 4).adjEigenvalues i)) =
      f 2 + f (-2) + 2 * f 0 := by
  rw [sum_adjEigenvalues_fn_eq_roots_map_sum, roots_charpoly_cycleGraph_four]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  ring

private lemma erase_adjEigenvalues_cycleGraph_four
    {i₀ : Fin (Fintype.card (Fin 4))} (hi₀ : (cycleGraph 4).adjEigenvalues i₀ = 2) :
    (Finset.univ.erase i₀).val.map (cycleGraph 4).adjEigenvalues = (-2 : ℝ) ::ₘ 0 ::ₘ {0} := by
  have hval : (Finset.univ : Finset (Fin (Fintype.card (Fin 4)))).val =
      i₀ ::ₘ (Finset.univ.erase i₀).val := by
    have h1 := congrArg Finset.val (Finset.insert_erase (Finset.mem_univ i₀)).symm
    rwa [Finset.insert_val_of_notMem (Finset.notMem_erase i₀ Finset.univ)] at h1
  have hmap := (cycleGraph 4).roots_charpoly_adjMatrix_real.symm.trans
    roots_charpoly_cycleGraph_four
  rw [hval, Multiset.map_cons, hi₀] at hmap
  exact (Multiset.cons_inj_right 2).mp hmap

private lemma roots_charpoly_top_fin_four :
    (((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ).charpoly).roots =
      (3 : ℝ) ::ₘ (-1 : ℝ) ::ₘ (-1 : ℝ) ::ₘ {-1} := by
  have hcp : (((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ).charpoly) =
      (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ 3 := by
    rw [charpoly_adjMatrix_top_real, Fintype.card_fin]
    simp only [Nat.cast_ofNat, map_neg, map_one, sub_neg_eq_add]; norm_num
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C]; rfl

private lemma sum_adjEigenvalues_top_fin_four (f : ℝ → ℝ) :
    (∑ i : Fin (Fintype.card (Fin 4)), f ((⊤ : SimpleGraph (Fin 4)).adjEigenvalues i)) =
      f 3 + 3 * f (-1) := by
  rw [sum_adjEigenvalues_fn_eq_roots_map_sum, roots_charpoly_top_fin_four]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  ring

private lemma sq_pair_half_sqrt {m Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (m + Real.sqrt Δ / 2) ^ 2 + (m - Real.sqrt Δ / 2) ^ 2 = 2 * m ^ 2 + Δ / 2 := by
  linear_combination (Real.sq_sqrt hΔ) / 2

private lemma sqrt_eq_of_sq_eq {a b : ℝ} (hb : 0 ≤ b) (h : b ^ 2 = a) : Real.sqrt a = b := by
  rw [← h, Real.sqrt_sq hb]

private lemma lt_sqrt_of_sq_lt {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < b) : a < Real.sqrt b := by
  rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) h

private lemma sqrt_lt_of_lt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b ^ 2) :
    Real.sqrt a < b := by
  rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt ha h

private lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_twelve_eq : Real.sqrt 12 = 2 * Real.sqrt 3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma abs_pair_sub_between {m s c : ℝ} (hpos : c ≤ m + s) (hneg : m - s ≤ c) :
    |m + s - c| + |m - s - c| = 2 * s := by
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

end PrivateHelpers

/-! ### Non-Regular Borderenergetic Witness -/

section NonRegularBorderenergeticWitness

private abbrev twoTrianglesGraph : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))

private abbrev borderWitnessGraph : SimpleGraph (Fin 2 ⊕ (Fin 3 ⊕ Fin 3)) :=
  (⊤ : SimpleGraph (Fin 2)).join twoTrianglesGraph

private lemma degree_borderWitnessGraph_inl (u : Fin 2) :
    borderWitnessGraph.degree (.inl u) = 7 := by
  rw [degree_join_inl, (IsRegularOfDegree.top (V := Fin 2)).degree_eq]; simp

private lemma degree_borderWitnessGraph_inr (w : Fin 3 ⊕ Fin 3) :
    borderWitnessGraph.degree (.inr w) = 4 := by
  rcases w with u | u <;>
    [rw [degree_join_inr, degree_sum_inl]; rw [degree_join_inr, degree_sum_inr]] <;>
    rw [(IsRegularOfDegree.top (V := Fin 3)).degree_eq] <;> simp

private lemma card_edgeFinset_borderWitnessGraph :
    borderWitnessGraph.edgeFinset.card = 19 := by
  have h2 := borderWitnessGraph.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h2
  simp_rw [degree_borderWitnessGraph_inl, degree_borderWitnessGraph_inr] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    smul_eq_mul] at h2
  omega

private lemma roots_factor_eight (a b c d e : ℝ) :
    ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) ^ 4 *
      ((Polynomial.X - Polynomial.C d) * (Polynomial.X - Polynomial.C e))).roots =
      {a} + {b} + Multiset.replicate 4 c + ({d} + {e}) := by
  have ha := Polynomial.X_sub_C_ne_zero a
  have hb := Polynomial.X_sub_C_ne_zero b
  have hc := pow_ne_zero 4 (Polynomial.X_sub_C_ne_zero c)
  have hd := Polynomial.X_sub_C_ne_zero d
  have he := Polynomial.X_sub_C_ne_zero e
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (mul_ne_zero hd he)),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero ha hb) hc),
    Polynomial.roots_mul (mul_ne_zero ha hb), Polynomial.roots_mul (mul_ne_zero hd he),
    Polynomial.roots_pow]
  simp only [Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma convexAdjCharpoly_borderWitnessGraph (α : ℝ) :
    borderWitnessGraph.convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C (8 * α - 1)) * (Polynomial.X - Polynomial.C (2 * α + 2)) *
        (Polynomial.X - Polynomial.C (5 * α - 1)) ^ 4 *
        ((Polynomial.X - Polynomial.C (6 * α + 1)) * (Polynomial.X - Polynomial.C (2 * α + 2)) -
          12 * Polynomial.C (1 - α) ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ[X] :=
    Matrix.of fun i j ↦
      if i = j then Polynomial.X - Polynomial.C (7 * α) else -Polynomial.C (1 - α)
  let B₃ : Matrix (Fin 3) (Fin 3) ℝ[X] :=
    Matrix.of fun i j ↦
      if i = j then Polynomial.X - Polynomial.C (4 * α) else -Polynomial.C (1 - α)
  let B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ[X] := Matrix.fromBlocks B₃ 0 0 B₃
  let u₁ : Fin 2 → ℝ[X] := fun _ ↦ Polynomial.C (1 - α)
  let v₁ : Fin 2 → ℝ[X] := fun _ ↦ 1
  let u₂ : Fin 3 ⊕ Fin 3 → ℝ[X] := fun _ ↦ Polynomial.C (1 - α)
  let v₂ : Fin 3 ⊕ Fin 3 → ℝ[X] := fun _ ↦ 1
  have hcm : (borderWitnessGraph.convexAdjMatrix α).charmatrix =
      Matrix.fromBlocks A (-Matrix.vecMulVec u₁ v₂) (-Matrix.vecMulVec u₂ v₁) B := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | w <;> rcases y with j | z
    · by_cases hij : i = j
      · subst hij; rw [Matrix.charmatrix_apply_eq, convexAdjMatrix_apply_self,
          degree_borderWitnessGraph_inl]; simp [A, map_mul, map_ofNat]; ring
      · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp [hij]),
          convexAdjMatrix_apply_of_adj α (by simp [hij])]; simp [A, hij]
    · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp),
        convexAdjMatrix_apply_of_adj α (by simp)]
      simp [u₁, v₂, Matrix.vecMulVec_apply]
    · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp),
        convexAdjMatrix_apply_of_adj α (by simp)]
      simp [u₂, v₁, Matrix.vecMulVec_apply]
    · rcases w with i | i <;> rcases z with j | j
      · by_cases hij : i = j
        · subst hij; rw [Matrix.charmatrix_apply_eq, convexAdjMatrix_apply_self,
            degree_borderWitnessGraph_inr]; simp [B, B₃, map_mul, map_ofNat]; ring
        · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp [hij]),
            convexAdjMatrix_apply_of_adj α (by simp [hij])]; simp [B, B₃, hij]
      · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp),
          convexAdjMatrix_apply_of_ne_not_adj α (by simp) (by simp)]; simp [B]
      · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp),
          convexAdjMatrix_apply_of_ne_not_adj α (by simp) (by simp)]; simp [B]
      · by_cases hij : i = j
        · subst hij; rw [Matrix.charmatrix_apply_eq, convexAdjMatrix_apply_self,
            degree_borderWitnessGraph_inr]; simp [B, B₃, map_mul, map_ofNat]; ring
        · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp [hij]),
            convexAdjMatrix_apply_of_adj α (by simp [hij])]; simp [B, B₃, hij]
  have hAdet : A.det = (Polynomial.X - Polynomial.C (8 * α - 1)) *
      (Polynomial.X - Polynomial.C (6 * α + 1)) := by
    simp only [A, Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      map_add, map_sub, map_mul, map_one, map_ofNat]; ring
  have hAdot : v₁ ⬝ᵥ (A.adjugate *ᵥ u₁) =
      2 * Polynomial.C (1 - α) * (Polynomial.X - Polynomial.C (8 * α - 1)) := by
    simp only [A, u₁, v₁, Matrix.adjugate_fin_two, Matrix.of_apply, ↓reduceIte, Fin.isValue,
      Fin.reduceEq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_sub, map_mul, map_one, map_ofNat]; ring
  have hBdet : B.det = (Polynomial.X - Polynomial.C (2 * α + 2)) ^ 2 *
      (Polynomial.X - Polynomial.C (5 * α - 1)) ^ 4 := by
    have hB₃ : B₃.det = (Polynomial.X - Polynomial.C (2 * α + 2)) *
        (Polynomial.X - Polynomial.C (5 * α - 1)) ^ 2 := by
      simp only [B₃, Matrix.det_fin_three, Matrix.of_apply, ↓reduceIte, Fin.isValue,
        Fin.reduceEq, map_add, map_sub, map_mul, map_one, map_ofNat]; ring
    rw [Matrix.det_fromBlocks_zero₁₂, hB₃]; ring
  let s : ℝ[X] := Polynomial.X - Polynomial.C (2 * α + 2)
  have hBdot : v₂ ⬝ᵥ (B.adjugate *ᵥ u₂) =
      6 * Polynomial.C (1 - α) * s * (Polynomial.X - Polynomial.C (5 * α - 1)) ^ 4 := by
    have hBv : B *ᵥ v₂ = s • v₂ := by
      funext x
      rcases x with i | i <;> fin_cases i <;>
        simp [B, B₃, v₂, s, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          map_ofNat] <;> ring
    have hadj_v : B.adjugate *ᵥ (s • v₂) = B.det • v₂ := by
      rw [← hBv, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hu₂ : u₂ = Polynomial.C (1 - α) • v₂ := funext fun _ ↦ by simp [u₂, v₂]
    have hvv : v₂ ⬝ᵥ v₂ = 6 := by simp [v₂, dotProduct]
    have hmul : s * (v₂ ⬝ᵥ (B.adjugate *ᵥ u₂)) =
        s * (6 * Polynomial.C (1 - α) * s * (Polynomial.X - Polynomial.C (5 * α - 1)) ^ 4) := by
      calc s * (v₂ ⬝ᵥ (B.adjugate *ᵥ u₂))
          = Polynomial.C (1 - α) * (v₂ ⬝ᵥ (B.adjugate *ᵥ (s • v₂))) := by
              rw [hu₂, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
                smul_eq_mul, smul_eq_mul]; ring
        _ = Polynomial.C (1 - α) * (B.det * (v₂ ⬝ᵥ v₂)) := by
              rw [hadj_v, dotProduct_smul, smul_eq_mul]
        _ = _ := by rw [hvv, hBdet]; dsimp only [s]; ring
    exact mul_left_cancel₀ (Polynomial.monic_X_sub_C (2 * α + 2)).ne_zero hmul
  rw [convexAdjCharpoly_def, Matrix.charpoly, hcm, Matrix.det_fromBlocks_neg_vecMulVec,
    hAdet, hBdet, hAdot, hBdot]
  dsimp only [s]; ring

/-- The `8`-vertex join `(⊤ : SimpleGraph (Fin 2)).join ((⊤ : SimpleGraph (Fin 3)) ⊕g
(⊤ : SimpleGraph (Fin 3)))` is connected, non-regular, and borderenergetic (`energy = 14`), yet
has `convexAdjEnergy · (1 / 2) = 19 / 4 + √13` and is neither $A_\alpha$-borderenergetic at
`1 / 2` nor $A_\alpha$-borderenergetic for all `α ∈ [0, 1)`. -/
theorem isBorderenergetic_not_convexAdjBorderenergeticAt_witness :
    let H := (⊤ : SimpleGraph (Fin 2)).join ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3)))
    H.Connected ∧ (¬ ∃ r : ℕ, H.IsRegularOfDegree r) ∧ H.IsBorderenergetic ∧
      convexAdjEnergy H (1 / 2) = 19 / 4 + Real.sqrt 13 ∧
      ¬ IsConvexAdjBorderenergeticAt H (1 / 2) ∧ ¬ IsConvexAdjBorderenergeticForAll H := by
  change borderWitnessGraph.Connected ∧ (¬ ∃ r : ℕ, borderWitnessGraph.IsRegularOfDegree r) ∧
    borderWitnessGraph.IsBorderenergetic ∧
    convexAdjEnergy borderWitnessGraph (1 / 2) = 19 / 4 + Real.sqrt 13 ∧
    ¬ IsConvexAdjBorderenergeticAt borderWitnessGraph (1 / 2) ∧
    ¬ IsConvexAdjBorderenergeticForAll borderWitnessGraph
  have hconn : borderWitnessGraph.Connected := by
    have h0 : ∀ x : Fin 2 ⊕ (Fin 3 ⊕ Fin 3), borderWitnessGraph.Reachable (.inl 0) x := by
      rintro (u | w); · fin_cases u; exacts [Reachable.refl _, Adj.reachable (by simp)]
      · exact Adj.reachable (by simp)
    exact ⟨fun x y ↦ (h0 x).symm.trans (h0 y)⟩
  have hnotreg : ¬ ∃ r : ℕ, borderWitnessGraph.IsRegularOfDegree r := fun ⟨r, hr⟩ ↦ by
    have h7 := hr (.inl 0); have h4 := hr (.inr (.inl 0))
    rw [degree_borderWitnessGraph_inl, degree_borderWitnessGraph_inr] at *; omega
  have hE0 : borderWitnessGraph.energy = 14 := by
    have hcp0 : borderWitnessGraph.convexAdjCharpoly (0 : ℝ) =
        (Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C 2) *
          (Polynomial.X - Polynomial.C (-1)) ^ 4 *
          ((Polynomial.X - Polynomial.C 5) * (Polynomial.X - Polynomial.C (-2))) := by
      rw [convexAdjCharpoly_borderWitnessGraph]
      simp only [mul_zero, zero_add, sub_zero, zero_sub, map_one, map_neg, map_ofNat]; ring
    rw [← convexAdjEnergy_zero, convexAdjEnergy_def, convexAdjSpectrum_def, hcp0,
      roots_factor_eight]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]; norm_num
  have hborder : borderWitnessGraph.IsBorderenergetic := by
    rw [isBorderenergetic_iff_of_nonempty, hE0, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]; norm_num
  have hs13_gt : (3 : ℝ) < Real.sqrt 13 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hEhalf : convexAdjEnergy borderWitnessGraph (1 / 2) = 19 / 4 + Real.sqrt 13 := by
    let r₁ : ℝ := (7 + Real.sqrt 13) / 2
    let r₂ : ℝ := (7 - Real.sqrt 13) / 2
    have hcp_half : borderWitnessGraph.convexAdjCharpoly (1 / 2) =
        (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 3) *
          (Polynomial.X - Polynomial.C (3 / 2)) ^ 4 *
          ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
      have hfac := quadratic_charpoly_factor (b := 7) (c := 9) (by norm_num)
      rw [show (7 : ℝ) ^ 2 - 4 * 9 = 13 by norm_num] at hfac
      have hquad : (Polynomial.X - Polynomial.C (6 * (1 / 2 : ℝ) + 1)) *
            (Polynomial.X - Polynomial.C (2 * (1 / 2 : ℝ) + 2)) -
            12 * Polynomial.C (1 - (1 / 2 : ℝ)) ^ 2 =
          (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
        have h1 : (Polynomial.X - Polynomial.C (6 * (1 / 2 : ℝ) + 1)) *
              (Polynomial.X - Polynomial.C (2 * (1 / 2 : ℝ) + 2)) -
              12 * Polynomial.C (1 - (1 / 2 : ℝ)) ^ 2 =
            Polynomial.X ^ 2 - Polynomial.C 7 * Polynomial.X + Polynomial.C 9 := by
          norm_num
          have h3 : (12 : ℝ[X]) * Polynomial.C (1 / 2 : ℝ) ^ 2 = Polynomial.C 3 := by
            rw [← map_ofNat Polynomial.C 12, ← map_pow, ← map_mul]; norm_num
          rw [h3]; simp only [map_ofNat]; ring
        exact h1.trans hfac
      rw [convexAdjCharpoly_borderWitnessGraph, hquad]; norm_num
    rw [convexAdjEnergy_def, convexAdjSpectrum_def, hcp_half, roots_factor_eight,
      card_edgeFinset_borderWitnessGraph, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    have hp : 0 ≤ r₁ - 2 * (1 / 2 : ℝ) * (19 : ℕ) / ((2 + (3 + 3) : ℕ) : ℝ) := by
      dsimp only [r₁]; norm_num; linarith
    have hn : r₂ - 2 * (1 / 2 : ℝ) * (19 : ℕ) / ((2 + (3 + 3) : ℕ) : ℝ) ≤ 0 := by
      dsimp only [r₂]; norm_num; linarith
    rw [abs_of_nonneg hp, abs_of_nonpos hn]; dsimp only [r₁, r₂]; norm_num; ring
  have hnot_half : ¬ IsConvexAdjBorderenergeticAt borderWitnessGraph (1 / 2) := by
    rw [isConvexAdjBorderenergeticAt_iff, hEhalf, convexAdjEnergy_top (by norm_num),
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; norm_num; linarith
  have hnot_all : ¬ IsConvexAdjBorderenergeticForAll borderWitnessGraph := fun hall ↦ by
    rw [isConvexAdjBorderenergeticForAll_iff] at hall
    rw [isConvexAdjBorderenergeticAt_iff] at hnot_half
    exact hnot_half (hall (1 / 2) ⟨by norm_num, by norm_num⟩)
  exact ⟨hconn, hnotreg, hborder, hEhalf, hnot_half, hnot_all⟩

/-- There exists a connected, non-regular finite simple graph on `8` vertices that is
borderenergetic yet fails to be $A_\alpha$-borderenergetic at `α = 1 / 2` (and hence is not
$A_\alpha$-borderenergetic for all `α ∈ [0, 1)`). -/
theorem exists_connected_borderenergetic_not_convexAdjBorderenergeticAt :
    ∃ G : SimpleGraph (Fin 2 ⊕ (Fin 3 ⊕ Fin 3)), ∃ _ : DecidableRel G.Adj,
      G.Connected ∧ (¬ ∃ r : ℕ, G.IsRegularOfDegree r) ∧ G.IsBorderenergetic ∧
        ¬ IsConvexAdjBorderenergeticAt G (1 / 2) ∧ ¬ IsConvexAdjBorderenergeticForAll G := by
  obtain ⟨h1, h2, h3, _, h5, h6⟩ :=
    isBorderenergetic_not_convexAdjBorderenergeticAt_witness
  exact ⟨borderWitnessGraph, inferInstance, h1, h2, h3, h5, h6⟩

end NonRegularBorderenergeticWitness

/-! ### Middle Graph Energy Shift Counterexample -/

section MiddleGraphCounterexample

/-- On the connected `2`-regular graph `cycleGraph 4` at `α = 1 / 2 ∈ [0, 1)`, every middle-graph
quadratic discriminant is nonnegative, `convexAdjEnergy (middleGraph (cycleGraph 4)) (1 / 2)`
equals `1 + 2 * √2 + 2 * √3`, and replacing the true mean-degree shift `2 * α * r * (r + 1) /
(r + 2)` with `2 * α * r` yields `2 + 2 * √2 + 2 * √3 ≠ convexAdjEnergy (middleGraph
(cycleGraph 4)) (1 / 2)`. -/
theorem convexAdjEnergy_middleGraph_cycleGraph_four_half_ne_unshifted :
    let G := cycleGraph 4
    let r : ℕ := 2
    let α : ℝ := 1 / 2
    let Δ : ℝ → ℝ := fun μ ↦ ((1 - α) * μ + r) ^ 2 + 4 * (1 - α) * (1 - α - α * r)
    let x₁ : ℝ → ℝ := fun μ ↦ ((1 - α) * (μ - 2) + r * (1 + 2 * α) + Real.sqrt (Δ μ)) / 2
    let x₂ : ℝ → ℝ := fun μ ↦ ((1 - α) * (μ - 2) + r * (1 + 2 * α) - Real.sqrt (Δ μ)) / 2
    let unshifted : ℝ :=
      (Fintype.card (Fin 4) : ℝ) * (1 - α) * ((r : ℝ) - 2) +
        (∑ i, |x₁ (G.adjEigenvalues i) - 2 * α * r|) +
        ∑ i, |x₂ (G.adjEigenvalues i) - 2 * α * r|
    G.Connected ∧ G.IsRegularOfDegree r ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ i, 0 ≤ Δ (G.adjEigenvalues i)) ∧
      convexAdjEnergy (middleGraph G) α = 1 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 ∧
      unshifted = 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 ∧
      convexAdjEnergy (middleGraph G) α ≠ unshifted := by
  intro G r α Δ x₁ x₂ unshifted
  have hreg : G.IsRegularOfDegree r := isRegularOfDegree_cycleGraph_four
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hΔ : ∀ i, 0 ≤ Δ (G.adjEigenvalues i) := fun i ↦ by
    have hge := neg_le_adjEigenvalues_of_isRegularOfDegree hreg i
    dsimp only [Δ, α, r] at hge ⊢
    have h1 : (1 : ℝ) ≤ (1 - 1 / 2) * G.adjEigenvalues i + (2 : ℕ) := by norm_num at *; linarith
    nlinarith
  have hs2 : (1 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs3 : (1 : ℝ) < Real.sqrt 3 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hcardE : G.edgeFinset.card - Fintype.card (Fin 4) = 0 := by decide
  have hsum_eval (c : ℝ) (hc1 : 2 - Real.sqrt 2 ≤ c) (hc2 : c ≤ (3 + Real.sqrt 3) / 2)
      (hc0 : (3 - Real.sqrt 3) / 2 ≤ c) (hc3 : c ≤ 2 + Real.sqrt 2) :
      (∑ i, |x₁ (G.adjEigenvalues i) - c|) + (∑ i, |x₂ (G.adjEigenvalues i) - c|) =
        2 * |1 - c| + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 := by
    rw [sum_adjEigenvalues_cycleGraph_four (fun μ ↦ |x₁ μ - c|),
      sum_adjEigenvalues_cycleGraph_four (fun μ ↦ |x₂ μ - c|)]
    have hp2 : |x₁ 2 - c| + |x₂ 2 - c| = 2 * Real.sqrt 2 := by
      have hx1 : x₁ 2 = 2 + Real.sqrt 2 := by dsimp [x₁, Δ, α, r]; norm_num [sqrt_eight_eq]; ring
      have hx2 : x₂ 2 = 2 - Real.sqrt 2 := by dsimp [x₂, Δ, α, r]; norm_num [sqrt_eight_eq]; ring
      rw [hx1, hx2]; exact abs_pair_sub_between hc3 hc1
    have hpm2 : |x₁ (-2) - c| + |x₂ (-2) - c| = 2 * |1 - c| := by
      have hx1 : x₁ (-2) = 1 := by dsimp [x₁, Δ, α, r]; norm_num
      have hx2 : x₂ (-2) = 1 := by dsimp [x₂, Δ, α, r]; norm_num
      rw [hx1, hx2]; ring
    have hp0 : |x₁ 0 - c| + |x₂ 0 - c| = Real.sqrt 3 := by
      have hx1 : x₁ 0 = 3 / 2 + Real.sqrt 3 / 2 := by dsimp [x₁, Δ, α, r]; norm_num; ring
      have hx2 : x₂ 0 = 3 / 2 - Real.sqrt 3 / 2 := by dsimp [x₂, Δ, α, r]; norm_num; ring
      rw [hx1, hx2]
      linear_combination abs_pair_sub_between (m := 3 / 2) (s := Real.sqrt 3 / 2) (c := c)
        (by linarith) (by linarith)
    linear_combination hp2 + hpm2 + 2 * hp0
  have htrue : convexAdjEnergy (middleGraph G) α = 1 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 := by
    rw [convexAdjEnergy_middleGraph G hreg (by decide : 2 ≤ r) α, hcardE, Nat.cast_zero, zero_mul,
      zero_add]
    change (∑ i, |x₁ (G.adjEigenvalues i) - 2 * α * r * (r + 1) / (r + 2)|) +
      (∑ i, |x₂ (G.adjEigenvalues i) - 2 * α * r * (r + 1) / (r + 2)|) = _
    rw [hsum_eval (2 * α * r * (r + 1) / (r + 2)) (by dsimp [α, r]; linarith)
      (by dsimp [α, r]; linarith) (by dsimp [α, r]; linarith) (by dsimp [α, r]; linarith)]
    dsimp only [α, r]; norm_num
  have hunsh : unshifted = 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 := by
    dsimp only [unshifted]
    rw [add_assoc, hsum_eval (2 * α * r) (by dsimp [α, r]; linarith) (by dsimp [α, r]; linarith)
      (by dsimp [α, r]; linarith) (by dsimp [α, r]; linarith), Fintype.card_fin]
    dsimp only [α, r]; norm_num
  refine ⟨connected_cycleGraph_four, hreg, hα, hΔ, htrue, hunsh, ?_⟩
  rw [htrue, hunsh]; linarith

end MiddleGraphCounterexample

/-! ### Central Graph Spectrum and Energy Counterexamples -/

section CentralGraphCounterexamples

/-- On the connected `2`-regular graph `cycleGraph 4` at `α = 1 / 10 ∈ [0, 1)`, for the principal
index `i₀ = 0` (`adjEigenvalues i₀ = 2`) and every index `i ∈ Finset.univ.erase i₀`, all quadratic
radicands are strictly positive, yet `(centralGraph (cycleGraph 4)).convexAdjSpectrum (1 / 10)`
does not equal the multiset formed with `α^2 * (1 + r - 4 * p) + α * (1 - r)`. -/
theorem convexAdjSpectrum_centralGraph_cycleGraph_four_tenth_ne :
    let G := cycleGraph 4
    let p : ℝ := Fintype.card (Fin 4)
    let r : ℕ := 2
    let α : ℝ := 1 / 10
    let i₀ : Fin (Fintype.card (Fin 4)) := ⟨0, by decide⟩
    let Δ₀ : ℝ := α ^ 2 * (r + 2) ^ 2 +
      2 * α * (p * (r - 2) - r * (r + 7) + 2) + (p - r - 1) ^ 2 + 8 * r
    let Δ_src : ℝ → ℝ := fun μ ↦
      ((1 - α) * μ - α * p + 1) ^ 2 +
        4 * ((1 - α) * μ + α ^ 2 * (1 + r - 4 * p) + α * (1 - r) + r)
    let S_src : Multiset ℝ :=
      Multiset.replicate (Fintype.card (Fin 4) * (r - 2) / 2) (2 * α) +
        {α + (p - r * (1 - α) - 1 + Real.sqrt Δ₀) / 2,
          α + (p - r * (1 - α) - 1 - Real.sqrt Δ₀) / 2} +
        ((Finset.univ.erase i₀).val.map fun i ↦
          α + (α * p - (1 - α) * G.adjEigenvalues i - 1 +
            Real.sqrt (Δ_src (G.adjEigenvalues i))) / 2) +
        ((Finset.univ.erase i₀).val.map fun i ↦
          α + (α * p - (1 - α) * G.adjEigenvalues i - 1 -
            Real.sqrt (Δ_src (G.adjEigenvalues i))) / 2)
    G.Connected ∧ G.IsRegularOfDegree r ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      G.adjEigenvalues i₀ = r ∧ 0 < Δ₀ ∧
      (∀ i ∈ Finset.univ.erase i₀, 0 < Δ_src (G.adjEigenvalues i)) ∧
      (centralGraph G).convexAdjSpectrum α ≠ S_src := by
  intro G p r α i₀ Δ₀ Δ_src S_src
  have hreg : G.IsRegularOfDegree r := isRegularOfDegree_cycleGraph_four
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hi₀ : G.adjEigenvalues i₀ = r := adjEigenvalues_zero_of_isRegularOfDegree hreg
  have hcard4 : p = 4 := by simp [p]
  have hΔ₀_pos : 0 < Δ₀ := by dsimp only [Δ₀, r, α]; rw [hcard4]; norm_num
  have hΔ_src_pos : ∀ i ∈ Finset.univ.erase i₀, 0 < Δ_src (G.adjEigenvalues i) := fun i hi ↦ by
    have hmem := Multiset.mem_map_of_mem G.adjEigenvalues (Finset.mem_val.mpr hi)
    rw [erase_adjEigenvalues_cycleGraph_four hi₀] at hmem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    dsimp only [Δ_src, r, α]; rw [hcard4]
    rcases hmem with hv | hv | hv <;> rw [hv] <;> norm_num
  refine ⟨connected_cycleGraph_four, hreg, hα, hi₀, hΔ₀_pos, hΔ_src_pos, fun heq ↦ ?_⟩
  obtain ⟨j₀, hj₀, hspec⟩ := convexAdjSpectrum_centralGraph G hreg (by decide : 2 ≤ r) α
  have hsq := congrArg (fun s : Multiset ℝ ↦ (s.map (· ^ 2)).sum) (hspec.symm.trans heq)
  let m : ℝ → ℝ := fun μ ↦ α + (α * p - (1 - α) * μ - 1) / 2
  let Δ_true : ℝ → ℝ := fun μ ↦
    ((1 - α) * μ - α * p + 1) ^ 2 + 4 * ((1 - α) * μ + α ^ 2 * (1 + r - p) + α * (1 - 2 * r) + r)
  have hmap (j : Fin (Fintype.card (Fin 4))) (hj : G.adjEigenvalues j = 2) (d : ℝ → ℝ) (s : ℝ) :
      ((Finset.univ.erase j).val.map fun i ↦
        α + (α * p - (1 - α) * G.adjEigenvalues i - 1 +
          s * Real.sqrt (d (G.adjEigenvalues i))) / 2) =
      ((-2 : ℝ) ::ₘ 0 ::ₘ {0}).map (fun μ ↦ m μ + s * Real.sqrt (d μ) / 2) := by
    rw [← erase_adjEigenvalues_cycleGraph_four hj, Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ ↦ by dsimp [m]; ring
  have ht1 := hmap j₀ hj₀ Δ_true 1; have ht2 := hmap j₀ hj₀ Δ_true (-1)
  have hs1 := hmap i₀ hi₀ Δ_src 1; have hs2 := hmap i₀ hi₀ Δ_src (-1)
  simp_rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at ht1 ht2 hs1 hs2
  dsimp only [S_src] at hsq
  change _ at ht1 ht2
  rw [ht1, ht2, hs1, hs2] at hsq
  simp only [r, Nat.sub_self, mul_zero, Nat.zero_div, Multiset.replicate_zero, zero_add,
    Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hsq
  have hpt2 := sq_pair_half_sqrt (m := m (-2)) (Δ := Δ_true (-2))
    (by dsimp [Δ_true, r, α]; rw [hcard4]; norm_num)
  have hpt0 := sq_pair_half_sqrt (m := m 0) (Δ := Δ_true 0)
    (by dsimp [Δ_true, r, α]; rw [hcard4]; norm_num)
  have hps2 := sq_pair_half_sqrt (m := m (-2)) (Δ := Δ_src (-2))
    (by dsimp [Δ_src, r, α]; rw [hcard4]; norm_num)
  have hps0 := sq_pair_half_sqrt (m := m 0) (Δ := Δ_src 0)
    (by dsimp [Δ_src, r, α]; rw [hcard4]; norm_num)
  have hdiff : (Δ_true (-2) - Δ_src (-2)) / 2 + (Δ_true 0 - Δ_src 0) = 0 := by
    dsimp only [Δ₀] at hsq
    linear_combination hsq - hpt2 - 2 * hpt0 + hps2 + 2 * hps0
  dsimp only [Δ_true, Δ_src, r, α] at hdiff; rw [hcard4] at hdiff; norm_num at hdiff

/-- On the connected `2`-regular graph `cycleGraph 4` at `α = 1 / 2 ∈ [0, 1)`,
`convexAdjEnergy (centralGraph (cycleGraph 4)) (1 / 2) = √5 + 2 * √2 + 1`, whereas replacing the
true mean degree `2 * α * (p + r - 1) / (r + 2)` with `2 * α * (p - r) / (r + 2)` yields
`√5 + 2 * √2 + 2 ≠ convexAdjEnergy (centralGraph (cycleGraph 4)) (1 / 2)`. -/
theorem convexAdjEnergy_centralGraph_cycleGraph_four_half_ne :
    let G := cycleGraph 4
    let p : ℝ := Fintype.card (Fin 4)
    let r : ℕ := 2
    let α : ℝ := 1 / 2
    let i₀ : Fin (Fintype.card (Fin 4)) := ⟨0, by decide⟩
    let μ_bad : ℝ := 2 * α * (p - r) / (r + 2)
    let Δ₀ : ℝ := α ^ 2 * (r + 2) ^ 2 +
      2 * α * (p * (r - 2) - r * (r + 7) + 2) + (p - r - 1) ^ 2 + 8 * r
    let x₁ : ℝ := α + (p - r * (1 - α) - 1 + Real.sqrt Δ₀) / 2
    let x₂ : ℝ := α + (p - r * (1 - α) - 1 - Real.sqrt Δ₀) / 2
    let Δ₁ : ℝ → ℝ := fun μ ↦
      ((1 - α) * μ - α * p + 1) ^ 2 +
        4 * ((1 - α) * μ + α ^ 2 * (1 + r - p) + α * (1 - 2 * r) + r)
    let y₁ : ℝ → ℝ := fun μ ↦ α + (α * p - (1 - α) * μ - 1 + Real.sqrt (Δ₁ μ)) / 2
    let y₂ : ℝ → ℝ := fun μ ↦ α + (α * p - (1 - α) * μ - 1 - Real.sqrt (Δ₁ μ)) / 2
    let bad_energy : ℝ :=
      (p * ((r : ℝ) - 2) * α / ((r : ℝ) + 2)) * |p - 3| +
        |x₁ - μ_bad| + |x₂ - μ_bad| +
        (∑ i ∈ Finset.univ.erase i₀, |y₁ (G.adjEigenvalues i) - μ_bad|) +
        ∑ i ∈ Finset.univ.erase i₀, |y₂ (G.adjEigenvalues i) - μ_bad|
    G.Connected ∧ G.IsRegularOfDegree r ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      G.adjEigenvalues i₀ = r ∧
      convexAdjEnergy (centralGraph G) α = Real.sqrt 5 + 2 * Real.sqrt 2 + 1 ∧
      bad_energy = Real.sqrt 5 + 2 * Real.sqrt 2 + 2 ∧
      convexAdjEnergy (centralGraph G) α ≠ bad_energy := by
  intro G p r α i₀ μ_bad Δ₀ x₁ x₂ Δ₁ y₁ y₂ bad_energy
  have hreg : G.IsRegularOfDegree r := isRegularOfDegree_cycleGraph_four
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hi₀ : G.adjEigenvalues i₀ = r := adjEigenvalues_zero_of_isRegularOfDegree hreg
  have hs5 : (2 : ℝ) < Real.sqrt 5 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs2 : (1 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hcard4 : p = 4 := by simp [p]
  have herase_eval (j : Fin (Fintype.card (Fin 4))) (hj : G.adjEigenvalues j = 2) (c : ℝ)
      (hc1 : 1 - Real.sqrt 2 / 2 ≤ c) (hc2 : c ≤ 1 + Real.sqrt 2 / 2) :
      (∑ i ∈ Finset.univ.erase j, |y₁ (G.adjEigenvalues i) - c|) +
        (∑ i ∈ Finset.univ.erase j, |y₂ (G.adjEigenvalues i) - c|) =
        |2 - c| + |1 - c| + 2 * Real.sqrt 2 := by
    have hsum (g : ℝ → ℝ) : (∑ i ∈ Finset.univ.erase j, g (G.adjEigenvalues i)) =
        g (-2) + 2 * g 0 := by
      rw [Finset.sum_eq_multiset_sum,
        show ((Finset.univ.erase j).val.map fun i ↦ g (G.adjEigenvalues i)) =
          ((Finset.univ.erase j).val.map G.adjEigenvalues).map g from
            (Multiset.map_map _ _ _).symm,
        erase_adjEigenvalues_cycleGraph_four hj]
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton]; ring
    rw [hsum (fun μ ↦ |y₁ μ - c|), hsum (fun μ ↦ |y₂ μ - c|)]
    have hy1m : y₁ (-2) = 2 := by dsimp [y₁, Δ₁, r, α]; rw [hcard4]; norm_num
    have hy2m : y₂ (-2) = 1 := by dsimp [y₂, Δ₁, r, α]; rw [hcard4]; norm_num
    have h0 : |y₁ 0 - c| + |y₂ 0 - c| = Real.sqrt 2 := by
      have hy1 : y₁ 0 = 1 + Real.sqrt 2 / 2 := by dsimp [y₁, Δ₁, r, α]; rw [hcard4]; norm_num; ring
      have hy2 : y₂ 0 = 1 - Real.sqrt 2 / 2 := by dsimp [y₂, Δ₁, r, α]; rw [hcard4]; norm_num; ring
      rw [hy1, hy2]; linear_combination abs_pair_sub_between hc2 hc1
    rw [hy1m, hy2m]; linear_combination 2 * h0
  obtain ⟨j₀, hj₀, hE⟩ := convexAdjEnergy_centralGraph G hreg (by decide : 2 ≤ r) hα
  have hx1 : x₁ = 3 / 2 + Real.sqrt 5 / 2 := by dsimp [x₁, Δ₀, r, α]; rw [hcard4]; norm_num; ring
  have hx2 : x₂ = 3 / 2 - Real.sqrt 5 / 2 := by dsimp [x₂, Δ₀, r, α]; rw [hcard4]; norm_num; ring
  have htrue : convexAdjEnergy (centralGraph G) α = Real.sqrt 5 + 2 * Real.sqrt 2 + 1 := by
    rw [hE]; dsimp only
    change (p * ((r : ℝ) - 2) * α / ((r : ℝ) + 2)) * |p - 3| +
        |x₁ - 2 * α * (p + r - 1) / (r + 2)| + |x₂ - 2 * α * (p + r - 1) / (r + 2)| +
        (∑ i ∈ Finset.univ.erase j₀, |y₁ (G.adjEigenvalues i) - 2 * α * (p + r - 1) / (r + 2)|) +
        (∑ i ∈ Finset.univ.erase j₀, |y₂ (G.adjEigenvalues i) - 2 * α * (p + r - 1) / (r + 2)|) = _
    have hx_pair : |x₁ - 2 * α * (p + r - 1) / (r + 2)| +
        |x₂ - 2 * α * (p + r - 1) / (r + 2)| = Real.sqrt 5 := by
      rw [hx1, hx2, hcard4]; dsimp only [r, α]
      linear_combination abs_pair_sub_between (m := 3 / 2) (s := Real.sqrt 5 / 2)
        (c := 2 * (1 / 2) * (4 + (2 : ℕ) - 1) / ((2 : ℕ) + 2))
        (by norm_num; linarith) (by norm_num; linarith)
    rw [add_assoc _ (∑ i ∈ _, _) (∑ i ∈ _, _),
      herase_eval j₀ hj₀ _ (by dsimp [r, α]; rw [hcard4]; linarith)
        (by dsimp [r, α]; rw [hcard4]; linarith),
      add_assoc (_ * |p - 3|) |x₁ - _| |x₂ - _|, hx_pair, hcard4]
    dsimp only [r, α]; norm_num; ring
  have hbad : bad_energy = Real.sqrt 5 + 2 * Real.sqrt 2 + 2 := by
    dsimp only [bad_energy]
    have hx_pair : |x₁ - μ_bad| + |x₂ - μ_bad| = Real.sqrt 5 := by
      rw [hx1, hx2]; dsimp only [μ_bad, r, α]; rw [hcard4]
      linear_combination abs_pair_sub_between (m := 3 / 2) (s := Real.sqrt 5 / 2)
        (c := 2 * (1 / 2) * (4 - (2 : ℕ)) / ((2 : ℕ) + 2))
        (by norm_num; linarith) (by norm_num; linarith)
    rw [add_assoc _ (∑ i ∈ _, _) (∑ i ∈ _, _),
      herase_eval i₀ hi₀ μ_bad (by dsimp [μ_bad, r, α]; rw [hcard4]; linarith)
        (by dsimp [μ_bad, r, α]; rw [hcard4]; linarith),
      add_assoc (_ * |p - 3|) |x₁ - μ_bad| |x₂ - μ_bad|, hx_pair]
    dsimp only [μ_bad, r, α]; rw [hcard4]; norm_num; ring
  refine ⟨connected_cycleGraph_four, hreg, hα, hi₀, htrue, hbad, ?_⟩
  rw [htrue, hbad]; linarith

/-- On the connected `2`-regular complete graph `⊤ : SimpleGraph (Fin 3)` (`p = 3`) at
`α = 1 / 4 ∈ [0, 1)`, both radicands in the unadjusted $C(K_p)$ spectrum expression are strictly
positive, yet `(centralGraph (⊤ : SimpleGraph (Fin 3))).convexAdjSpectrum (1 / 4)` has sum `3`
and does not equal the multiset with midpoints `α` and `α * (p - 1) / 2` (sum `3 / 2`). -/
theorem convexAdjSpectrum_centralGraph_top_three_quarter_ne :
    let K₃ := (⊤ : SimpleGraph (Fin 3))
    let p : ℕ := 3
    let α : ℝ := 1 / 4
    let Δ₁ : ℝ := α ^ 2 * (p + 1) ^ 2 + 8 * (p - 1) * (1 - 2 * α)
    let Δ₂ : ℝ := α ^ 2 * (p - 1) ^ 2 + 4 * (3 * α ^ 2 * p + α * (3 - p) + p - 2)
    let S_src : Multiset ℝ :=
      Multiset.replicate (p * (p - 3) / 2) (2 * α) +
        {α + Real.sqrt Δ₁ / 2, α - Real.sqrt Δ₁ / 2} +
        Multiset.replicate (p - 1) ((α * (p - 1) + Real.sqrt Δ₂) / 2) +
        Multiset.replicate (p - 1) ((α * (p - 1) - Real.sqrt Δ₂) / 2)
    K₃.Connected ∧ K₃.IsRegularOfDegree 2 ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      0 < Δ₁ ∧ 0 < Δ₂ ∧ ((centralGraph K₃).convexAdjSpectrum α).sum = 3 ∧
      S_src.sum = 3 / 2 ∧ (centralGraph K₃).convexAdjSpectrum α ≠ S_src := by
  intro K₃ p α Δ₁ Δ₂ S_src
  have hreg : K₃.IsRegularOfDegree 2 := by
    simpa [K₃, Fintype.card_fin] using IsRegularOfDegree.top (V := Fin 3)
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsum_true : ((centralGraph K₃).convexAdjSpectrum α).sum = 3 := by
    rw [convexAdjSpectrum_centralGraph_top (by decide : 3 ≤ 3) α]
    simp only [α, Nat.sub_self, mul_zero, Nat.zero_div, Multiset.replicate_zero, zero_add,
      Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.sum_replicate, nsmul_eq_mul]; norm_num; ring
  have hsum_src : S_src.sum = 3 / 2 := by
    dsimp only [S_src, p, α]
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, Multiset.replicate_zero, zero_add,
      Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.sum_replicate, nsmul_eq_mul]; norm_num; ring
  refine ⟨connected_top_fin, hreg, hα, by dsimp [Δ₁, p, α]; norm_num,
    by dsimp [Δ₂, p, α]; norm_num, hsum_true, hsum_src, fun heq ↦ ?_⟩
  have h := congrArg Multiset.sum heq
  rw [hsum_true, hsum_src] at h; norm_num at h

end CentralGraphCounterexamples

/-! ### Multi-Splitting Graph Spectrum and Energy Counterexamples -/

section MultiSplittingCounterexamples

/-- On the connected `2`-regular graph `cycleGraph 4` at `m = 1` and `α = 1 / 2 ∈ [0, 1)`, all
quadratic radicands are strictly positive, yet
`((cycleGraph 4).multiSplittingGraph 1).convexAdjSpectrum (1 / 2)` does not equal the multiset
formed with `(α * r * (m + 2)) ^ 2`. -/
theorem convexAdjSpectrum_multiSplittingGraph_cycleGraph_four_one_half_ne :
    let G := cycleGraph 4
    let r : ℕ := 2
    let m : ℕ := 1
    let α : ℝ := 1 / 2
    let Δ_src : ℝ → ℝ := fun μ ↦
      (α * r * (m + 2)) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * μ ^ 2 + 2 * α * m * r * (1 - α) * μ
    let S_src : Multiset ℝ :=
      Multiset.replicate ((m - 1) * Fintype.card (Fin 4)) (α * r) +
        (Finset.univ.val.map fun i ↦
          (α * r * (m + 2) + (1 - α) * G.adjEigenvalues i +
            Real.sqrt (Δ_src (G.adjEigenvalues i))) / 2) +
        (Finset.univ.val.map fun i ↦
          (α * r * (m + 2) + (1 - α) * G.adjEigenvalues i -
            Real.sqrt (Δ_src (G.adjEigenvalues i))) / 2)
    G.Connected ∧ G.IsRegularOfDegree r ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ i, 0 < Δ_src (G.adjEigenvalues i)) ∧
      (G.multiSplittingGraph m).convexAdjSpectrum α ≠ S_src := by
  intro G r m α Δ_src S_src
  have hreg : G.IsRegularOfDegree r := isRegularOfDegree_cycleGraph_four
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hΔ_pos : ∀ i, 0 < Δ_src (G.adjEigenvalues i) := fun i ↦ by
    have hid : Δ_src (G.adjEigenvalues i) =
        (G.adjEigenvalues i / 2 + 1) ^ 2 + G.adjEigenvalues i ^ 2 + 8 := by
      dsimp only [Δ_src, r, m, α]; norm_num; ring
    rw [hid]; positivity
  refine ⟨connected_cycleGraph_four, hreg, hα, hΔ_pos, fun heq ↦ ?_⟩
  have hspec := convexAdjSpectrum_multiSplittingGraph G hreg (by decide : 1 ≤ m) α
  have hsq := congrArg (fun s : Multiset ℝ ↦ (s.map (· ^ 2)).sum) (hspec.symm.trans heq)
  let Δ_true : ℝ → ℝ := fun μ ↦
    (α * m * r) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * μ ^ 2 + 2 * α * m * r * (1 - α) * μ
  dsimp only [S_src] at hsq
  simp only [m, Nat.sub_self, zero_mul, Multiset.replicate_zero, zero_add, Multiset.map_add,
    Multiset.map_map, Multiset.sum_add, ← Finset.sum_eq_multiset_sum, Function.comp_apply] at hsq
  rw [sum_adjEigenvalues_cycleGraph_four (fun μ ↦ ((α * r * ((1 : ℕ) + 2) + (1 - α) * μ +
        Real.sqrt ((α * (1 : ℕ) * r) ^ 2 + (1 + 4 * (1 : ℕ)) * (1 - α) ^ 2 * μ ^ 2 +
          2 * α * (1 : ℕ) * r * (1 - α) * μ)) / 2) ^ 2),
    sum_adjEigenvalues_cycleGraph_four (fun μ ↦ ((α * r * ((1 : ℕ) + 2) + (1 - α) * μ -
        Real.sqrt ((α * (1 : ℕ) * r) ^ 2 + (1 + 4 * (1 : ℕ)) * (1 - α) ^ 2 * μ ^ 2 +
          2 * α * (1 : ℕ) * r * (1 - α) * μ)) / 2) ^ 2),
    sum_adjEigenvalues_cycleGraph_four
      (fun μ ↦ ((α * r * ((1 : ℕ) + 2) + (1 - α) * μ + Real.sqrt (Δ_src μ)) / 2) ^ 2),
    sum_adjEigenvalues_cycleGraph_four
      (fun μ ↦ ((α * r * ((1 : ℕ) + 2) + (1 - α) * μ - Real.sqrt (Δ_src μ)) / 2) ^ 2)] at hsq
  dsimp only [Δ_src, r, α] at hsq
  have hs4 : Real.sqrt 4 = 2 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs9 : Real.sqrt 9 = 3 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs16 : Real.sqrt 16 = 4 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  norm_num [sqrt_eight_eq, sqrt_twelve_eq, hs4, hs9, hs16] at hsq
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- On the connected `2`-regular graph `cycleGraph 4` at `m = 1` and `α = 1 / 2 ∈ [0, 1)`,
`convexAdjEnergy ((cycleGraph 4).multiSplittingGraph 1) (1 / 2) = 4 + 2 * √2`, whereas the sum
with `(α * r * (m + 2)) ^ 2` evaluates to `10 + 2 * √3` (`4 + 2 * √2 < 10 + 2 * √3`). -/
theorem convexAdjEnergy_multiSplittingGraph_cycleGraph_four_one_half_ne :
    let G := cycleGraph 4
    let r : ℕ := 2
    let m : ℕ := 1
    let α : ℝ := 1 / 2
    let bad_sum : ℝ := ∑ i : Fin (Fintype.card (Fin 4)),
      Real.sqrt ((α * r * (m + 2)) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
        2 * α * m * r * (1 - α) * G.adjEigenvalues i)
    G.Connected ∧ G.IsRegularOfDegree r ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      convexAdjEnergy (G.multiSplittingGraph m) α = 4 + 2 * Real.sqrt 2 ∧
      bad_sum = 10 + 2 * Real.sqrt 3 ∧
      convexAdjEnergy (G.multiSplittingGraph m) α ≠ bad_sum := by
  intro G r m α bad_sum
  have hreg : G.IsRegularOfDegree r := isRegularOfDegree_cycleGraph_four
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hs4 : Real.sqrt 4 = 2 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs9 : Real.sqrt 9 = 3 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs16 : Real.sqrt 16 = 4 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have htrue : convexAdjEnergy (G.multiSplittingGraph m) α = 4 + 2 * Real.sqrt 2 := by
    rw [convexAdjEnergy_multiSplittingGraph_one G hreg α,
      sum_adjEigenvalues_cycleGraph_four (fun μ ↦
        Real.sqrt ((α * r) ^ 2 + 5 * (1 - α) ^ 2 * μ ^ 2 + 2 * α * r * (1 - α) * μ))]
    dsimp only [r, α]; norm_num [sqrt_eight_eq, hs4]; ring
  have hbad : bad_sum = 10 + 2 * Real.sqrt 3 := by
    dsimp only [bad_sum]
    rw [sum_adjEigenvalues_cycleGraph_four (fun μ ↦
      Real.sqrt ((α * r * (m + 2)) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * μ ^ 2 +
        2 * α * m * r * (1 - α) * μ))]
    dsimp only [r, m, α]; norm_num [sqrt_twelve_eq, hs9, hs16]; ring
  refine ⟨connected_cycleGraph_four, hreg, hα, htrue, hbad, ?_⟩
  rw [htrue, hbad]
  have hs2 : Real.sqrt 2 < 3 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  linarith [Real.sqrt_nonneg 3]

/-- On the connected `2`-regular graph `cycleGraph 4` at `m = 2` and `α = 1 / 2 ∈ [0, 1)`,
`convexAdjEnergy ((cycleGraph 4).multiSplittingGraph 2) (1 / 2)` equals `29 / 3 + √17`, which
strictly exceeds the quadratic-only sum `7 + √17` (omitting the `(m - 1) * p` eigenvalue `α * r`
contribution `8 / 3`) and is unequal to the unadjusted sum with `(α * r * (m + 2)) ^ 2`. -/
theorem convexAdjEnergy_multiSplittingGraph_cycleGraph_four_two_half_gt_sum :
    let G := cycleGraph 4
    let r : ℕ := 2
    let m : ℕ := 2
    let α : ℝ := 1 / 2
    let quad_sum : ℝ := ∑ i : Fin (Fintype.card (Fin 4)),
      Real.sqrt ((α * m * r) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
        2 * α * m * r * (1 - α) * G.adjEigenvalues i)
    let bad_sum : ℝ := ∑ i : Fin (Fintype.card (Fin 4)),
      Real.sqrt ((α * r * (m + 2)) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
        2 * α * m * r * (1 - α) * G.adjEigenvalues i)
    G.Connected ∧ G.IsRegularOfDegree r ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      convexAdjEnergy (G.multiSplittingGraph m) α = 29 / 3 + Real.sqrt 17 ∧
      quad_sum = 7 + Real.sqrt 17 ∧
      quad_sum < convexAdjEnergy (G.multiSplittingGraph m) α ∧
      convexAdjEnergy (G.multiSplittingGraph m) α ≠ bad_sum := by
  intro G r m α quad_sum bad_sum
  have hreg : G.IsRegularOfDegree r := isRegularOfDegree_cycleGraph_four
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hs4 : Real.sqrt 4 = 2 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs9 : Real.sqrt 9 = 3 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs16 : Real.sqrt 16 = 4 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hquad : quad_sum = 7 + Real.sqrt 17 := by
    dsimp only [quad_sum]
    rw [sum_adjEigenvalues_cycleGraph_four (fun μ ↦
      Real.sqrt ((α * m * r) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * μ ^ 2 +
        2 * α * m * r * (1 - α) * μ))]
    dsimp only [r, m, α]; norm_num [hs4, hs9]; ring
  have htrue : convexAdjEnergy (G.multiSplittingGraph m) α = 29 / 3 + Real.sqrt 17 := by
    rw [convexAdjEnergy_multiSplittingGraph G hreg (by decide : 1 ≤ m) hα.1]
    change ↑(m - 1) * ↑(Fintype.card (Fin 4)) * (α * ↑m * ↑r / (↑m + 1)) + quad_sum = _
    rw [hquad, Fintype.card_fin]
    dsimp only [r, m, α]; norm_num; ring
  have hbad_gt : 17 < bad_sum := by
    dsimp only [bad_sum]
    rw [sum_adjEigenvalues_cycleGraph_four (fun μ ↦
      Real.sqrt ((α * r * (m + 2)) ^ 2 + (1 + 4 * m) * (1 - α) ^ 2 * μ ^ 2 +
        2 * α * m * r * (1 - α) * μ))]
    have hs29 : (5 : ℝ) < Real.sqrt 29 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
    have hs21 : (4 : ℝ) < Real.sqrt 21 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
    dsimp only [r, m, α]; norm_num [hs16]; linarith
  have htrue_lt : convexAdjEnergy (G.multiSplittingGraph m) α < 15 := by
    rw [htrue]
    have hs17 : Real.sqrt 17 < 5 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
    linarith
  refine ⟨connected_cycleGraph_four, hreg, hα, htrue, hquad, ?_, by linarith⟩
  rw [htrue, hquad]; linarith

end MultiSplittingCounterexamples

/-! ### Closed Splitting Graph Energy Shift Counterexample -/

section ClosedSplittingCounterexample

/-- On the connected `3`-regular complete graph `⊤ : SimpleGraph (Fin 4)` (`p = 4, r = 3`) at
`α = 1 / 5 ∈ [0, 1)`, all closed-splitting radicands are strictly positive,
`convexAdjEnergy (closedSplittingGraph (⊤ : SimpleGraph (Fin 4))) (1 / 5) = (√1249 + 12) / 5`,
and replacing `(1 - α) * λ_i` with `(α * r + (1 - α) * λ_i) - 2 * α` yields `(√1249 + 9) / 5`. -/
theorem convexAdjEnergy_closedSplittingGraph_top_four_fifth_ne :
    let K₄ := (⊤ : SimpleGraph (Fin 4))
    let r : ℕ := 3
    let α : ℝ := 1 / 5
    let lamA : ℝ → ℝ := fun μ ↦ α * r + (1 - α) * μ
    let Δ : ℝ → ℝ := fun μ ↦
      (2 * α * (1 + r) + lamA μ) ^ 2 - 4 * α * (1 + r) * (α * (1 + r) + lamA μ) +
        4 * (1 - α) ^ 2 * (μ + 1) ^ 2
    let bad_energy : ℝ := (1 / 2 : ℝ) * ∑ i : Fin (Fintype.card (Fin 4)),
      (|lamA (K₄.adjEigenvalues i) - 2 * α + Real.sqrt (Δ (K₄.adjEigenvalues i))| +
        |lamA (K₄.adjEigenvalues i) - 2 * α - Real.sqrt (Δ (K₄.adjEigenvalues i))|)
    K₄.Connected ∧ K₄.IsRegularOfDegree r ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ i, 0 < Δ (K₄.adjEigenvalues i)) ∧
      convexAdjEnergy (closedSplittingGraph K₄) α = (Real.sqrt 1249 + 12) / 5 ∧
      bad_energy = (Real.sqrt 1249 + 9) / 5 ∧
      convexAdjEnergy (closedSplittingGraph K₄) α ≠ bad_energy := by
  intro K₄ r α lamA Δ bad_energy
  have hreg : K₄.IsRegularOfDegree r := by
    simpa [K₄, r, Fintype.card_fin] using IsRegularOfDegree.top (V := Fin 4)
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hΔ_pos : ∀ i, 0 < Δ (K₄.adjEigenvalues i) := fun i ↦ by
    have hmem : K₄.adjEigenvalues i ∈ ((K₄.adjMatrix ℝ).charpoly).roots := by
      rw [K₄.roots_charpoly_adjMatrix_real]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [roots_charpoly_top_fin_four] at hmem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    dsimp only [Δ, lamA, r, α]
    rcases hmem with hv | hv | hv | hv <;> rw [hv] <;> norm_num
  have hs1249 : (13 : ℝ) < Real.sqrt 1249 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs25 : Real.sqrt (25 : ℝ) = 5 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs1_25 : Real.sqrt (1 / 25 : ℝ) = 1 / 5 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hsqrt_div : Real.sqrt (1249 / 25 : ℝ) = Real.sqrt 1249 / 5 := by
    rw [Real.sqrt_div (by norm_num), hs25]
  have htrue : convexAdjEnergy (closedSplittingGraph K₄) α = (Real.sqrt 1249 + 12) / 5 := by
    rw [convexAdjEnergy_closedSplittingGraph K₄ hreg α,
      sum_adjEigenvalues_top_fin_four
        (fun μ ↦ |(1 - α) * μ + Real.sqrt (Δ μ)| + |(1 - α) * μ - Real.sqrt (Δ μ)|)]
    dsimp only [Δ, lamA, r, α]; norm_num [hsqrt_div, hs1_25]
    rw [abs_of_nonneg (by linarith : 0 ≤ 12 / 5 + Real.sqrt 1249 / 5),
      abs_of_nonpos (by linarith : 12 / 5 - Real.sqrt 1249 / 5 ≤ 0)]; ring
  have hbad : bad_energy = (Real.sqrt 1249 + 9) / 5 := by
    dsimp only [bad_energy]
    rw [sum_adjEigenvalues_top_fin_four
      (fun μ ↦ |lamA μ - 2 * α + Real.sqrt (Δ μ)| + |lamA μ - 2 * α - Real.sqrt (Δ μ)|)]
    dsimp only [Δ, lamA, r, α]; norm_num [hsqrt_div, hs1_25]
    rw [abs_of_nonneg (by linarith : 0 ≤ 13 / 5 + Real.sqrt 1249 / 5),
      abs_of_nonpos (by linarith : 13 / 5 - Real.sqrt 1249 / 5 ≤ 0)]; ring
  refine ⟨connected_top_fin, hreg, hα, hΔ_pos, htrue, hbad, ?_⟩
  rw [htrue, hbad]; linarith

end ClosedSplittingCounterexample

/-! ### Iterated Line Graph Counterexamples -/

section IteratedLineCounterexamples

private def lineGraphIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.lineGraph ≃g H.lineGraph where
  toFun x := ⟨x.1.map e, by
    obtain ⟨s, hs⟩ := x
    induction s using Sym2.ind with | _ u v => simpa [mem_edgeSet, e.map_rel_iff] using hs⟩
  invFun y := ⟨y.1.map e.symm, by
    obtain ⟨s, hs⟩ := y
    induction s using Sym2.ind with | _ u v => simpa [mem_edgeSet, e.symm.map_rel_iff] using hs⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
  map_rel_iff' {x y} := by
    obtain ⟨s₁, hs₁⟩ := x; obtain ⟨s₂, hs₂⟩ := y
    rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, w, hw₁, hw₂⟩
      refine ⟨fun h ↦ hne (Subtype.ext (by simp [h])), e.symm w, ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hw₁
        rwa [e.symm_apply_apply]
      · obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hw₂
        rwa [e.symm_apply_apply]
    · rintro ⟨hne, v, hv₁, hv₂⟩
      refine ⟨fun h ↦ hne (Subtype.ext ?_), e v, ?_, ?_⟩
      · have hm := congrArg (Sym2.map e.symm) (Subtype.ext_iff.mp h)
        simpa [Sym2.map_map] using hm
      · induction s₁ using Sym2.ind with | _ u₁ u₂ => simpa [Sym2.mem_iff] using hv₁
      · induction s₂ using Sym2.ind with | _ u₁ u₂ => simpa [Sym2.mem_iff] using hv₂

private def cycleGraphFourLineIso : (cycleGraph 4).lineGraph ≃g cycleGraph 4 :=
  let e01 : (cycleGraph 4).edgeSet := ⟨s(0, 1), by decide⟩
  let e12 : (cycleGraph 4).edgeSet := ⟨s(1, 2), by decide⟩
  let e23 : (cycleGraph 4).edgeSet := ⟨s(2, 3), by decide⟩
  let e30 : (cycleGraph 4).edgeSet := ⟨s(3, 0), by decide⟩
  SimpleGraph.Iso.symm
    { toFun := ![e01, e12, e23, e30]
      invFun := fun x ↦ if x = e01 then 0 else if x = e12 then 1 else if x = e23 then 2 else 3
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := by
        rintro ⟨e, he⟩; revert he
        refine Sym2.ind (fun u v he ↦ ?_) e
        fin_cases u <;> fin_cases v <;> revert he <;> decide
      map_rel_iff' := fun {i j} ↦ by
        rw [lineGraph_adj_iff_exists]
        fin_cases i <;> fin_cases j <;> decide }

/-- On the connected `3`-regular complete graph `⊤ : SimpleGraph (Fin 4)` (`p = 4, r = 3`) at
`k = 1` (`L^2(K_4)`) and `α = 1 / 2 ∈ [0, 1)`, `convexAdjEnergy (iteratedLineGraph
(⊤ : SimpleGraph (Fin 4)) 2) (1 / 2) = 12` and `(iteratedLineGraph (⊤ : SimpleGraph (Fin 4))
2).energy = 24`, whereas `2 * p * (r - 2) * ∏ i ∈ Finset.Icc 1 (k - 1), (2^i * r - 2^(i+1) + 2)`
evaluates to `8`. -/
theorem convexAdjEnergy_iteratedLineGraph_top_four_two_half_ne :
    let K₄ := (⊤ : SimpleGraph (Fin 4))
    let p : ℝ := Fintype.card (Fin 4)
    let r : ℕ := 3
    let k : ℕ := 1
    let α : ℝ := 1 / 2
    let unscaled_prod : ℝ :=
      2 * p * ((r : ℝ) - 2) *
        ∏ i ∈ Finset.Icc 1 (k - 1), ((2 : ℝ) ^ i * (r : ℝ) - (2 : ℝ) ^ (i + 1) + 2)
    K₄.Connected ∧ K₄.IsRegularOfDegree r ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      convexAdjEnergy (iteratedLineGraph K₄ (k + 1)) α = 12 ∧
      (iteratedLineGraph K₄ (k + 1)).energy = 24 ∧
      unscaled_prod = 8 ∧
      convexAdjEnergy (iteratedLineGraph K₄ (k + 1)) α ≠ unscaled_prod ∧
      (iteratedLineGraph K₄ (k + 1)).energy ≠ unscaled_prod := by
  intro K₄ p r k α unscaled_prod
  have hreg : K₄.IsRegularOfDegree r := by
    simpa [K₄, r, Fintype.card_fin] using IsRegularOfDegree.top (V := Fin 4)
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hEa : convexAdjEnergy (iteratedLineGraph K₄ (k + 1)) α = 12 := by
    rw [convexAdjEnergy_iteratedLineGraph_succ K₄ hreg (by decide : 3 ≤ r) (by decide : 1 ≤ k) hα]
    dsimp only [K₄, r, k, α]; rw [Fintype.card_fin, Finset.prod_range_one]; norm_num
  have hE0 : (iteratedLineGraph K₄ (k + 1)).energy = 24 := by
    rw [energy_iteratedLineGraph_succ K₄ hreg (by decide : 3 ≤ r) (by decide : 1 ≤ k)]
    dsimp only [K₄, r, k]; rw [Fintype.card_fin, Finset.prod_range_one]; norm_num
  have hunsc : unscaled_prod = 8 := by
    dsimp only [unscaled_prod, p, r, k]
    rw [Fintype.card_fin, show Finset.Icc 1 (1 - 1) = (∅ : Finset ℕ) by decide, Finset.prod_empty]
    norm_num
  refine ⟨connected_top_fin, hreg, hα, hEa, hE0, hunsc, ?_, ?_⟩ <;> linarith

/-- On the connected `2`-regular graph `cycleGraph 4` (`r = 2`), the factor `r - 2` vanishes, yet
`iteratedLineGraph (cycleGraph 4) 2` is isomorphic to `cycleGraph 4` and has adjacency energy
`4 ≠ 0` and $A_{1/2}$-energy `2 ≠ 0`, showing that `3 ≤ r` is required in
`energy_iteratedLineGraph_succ` and `convexAdjEnergy_iteratedLineGraph_succ`. -/
theorem energy_iteratedLineGraph_cycleGraph_four_two_ne_zero :
    let G := cycleGraph 4
    G.Connected ∧ G.IsRegularOfDegree 2 ∧
      (iteratedLineGraph G 2).energy = 4 ∧
      convexAdjEnergy (iteratedLineGraph G 2) (1 / 2) = 2 ∧
      (iteratedLineGraph G 2).energy ≠ 0 := by
  intro G
  have e2 : iteratedLineGraph G 2 ≃g G :=
    (lineGraphIsoOfIso cycleGraphFourLineIso).trans cycleGraphFourLineIso
  have hEC4 : G.energy = 4 := by
    rw [energy_def, sum_adjEigenvalues_cycleGraph_four abs]; norm_num
  have hE2 : (iteratedLineGraph G 2).energy = 4 := e2.energy_eq.trans hEC4
  have hEa2 : convexAdjEnergy (iteratedLineGraph G 2) (1 / 2) = 2 := by
    rw [Iso.convexAdjEnergy_eq e2 (1 / 2),
      IsRegularOfDegree.convexAdjEnergy_eq isRegularOfDegree_cycleGraph_four (by norm_num), hEC4]
    norm_num
  exact ⟨connected_cycleGraph_four, isRegularOfDegree_cycleGraph_four, hE2, hEa2, by linarith⟩

end IteratedLineCounterexamples

/-! ### Double Shadow and Splitting Graph Counterexamples -/

section ObservationCounterexamples

private def joinBotCompleteBipartiteIso (U W : Type*) :
    (⊥ : SimpleGraph U).join (⊥ : SimpleGraph W) ≃g completeBipartiteGraph U W where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by rcases x with u | w <;> rcases y with u' | w' <;> simp

private lemma convexAdjSpectrum_join_bot_bot {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W] (α : ℝ) :
    ((⊥ : SimpleGraph U).join (⊥ : SimpleGraph W)).convexAdjSpectrum α =
      {completeBipartiteLapRootPlus (Fintype.card U) (Fintype.card W) α,
        completeBipartiteLapRootMinus (Fintype.card U) (Fintype.card W) α} +
        Multiset.replicate (Fintype.card W - 1) (α * (Fintype.card U : ℝ)) +
        Multiset.replicate (Fintype.card U - 1) (α * (Fintype.card W : ℝ)) := by
  classical
  rw [(joinBotCompleteBipartiteIso U W).convexAdjSpectrum_eq α,
    ← (IsBipartite.completeBipartiteGraph U W).convexLapSpectrum_eq_convexAdjSpectrum α,
    convexLapSpectrum_completeBipartiteGraph]

private def pathGraphThreeDoubleShadowIso :
    (pathGraph 3).doubleShadowGraph ≃g
      (⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4)) where
  toFun | .inl 1 => .inl 0 | .inr 1 => .inl 1 | .inl 0 => .inr 0
        | .inl 2 => .inr 1 | .inr 0 => .inr 2 | .inr 2 => .inr 3
  invFun | .inl 0 => .inl 1 | .inl 1 => .inr 1 | .inr 0 => .inl 0
         | .inr 1 => .inl 2 | .inr 2 => .inr 0 | .inr 3 => .inr 2
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv y := by rcases y with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

private def pathGraphThreeBipartiteDoubleCoverIso :
    (pathGraph 3).bipartiteDoubleCover ≃g
      ((⊥ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))) ⊕g
        ((⊥ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))) where
  toFun | .inl 1 => .inl (.inl 0) | .inr 0 => .inl (.inr 0) | .inr 2 => .inl (.inr 1)
        | .inr 1 => .inr (.inl 0) | .inl 0 => .inr (.inr 0) | .inl 2 => .inr (.inr 1)
  invFun | .inl (.inl 0) => .inl 1 | .inl (.inr 0) => .inr 0 | .inl (.inr 1) => .inr 2
         | .inr (.inl 0) => .inr 1 | .inr (.inr 0) => .inl 0 | .inr (.inr 1) => .inl 2
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv y := by
    rcases y with (i | j) | (i | j) <;> [fin_cases i; fin_cases j; fin_cases i; fin_cases j] <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

private lemma convexAdjSpectrum_sum_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (α : ℝ) :
    (G₁ ⊕g G₂).convexAdjSpectrum α = G₁.convexAdjSpectrum α + G₂.convexAdjSpectrum α := by
  have hblk : (G₁ ⊕g G₂).convexAdjMatrix α =
      Matrix.fromBlocks (G₁.convexAdjMatrix α) 0 0 (G₂.convexAdjMatrix α) := by
    rw [convexAdjMatrix_def, degMatrix_sum, adjMatrix_sum_eq_fromBlocks, convexAdjMatrix_def,
      convexAdjMatrix_def]
    refine Matrix.ext fun x y ↦ ?_
    rcases x with u | u <;> rcases y with v | v <;> simp
  have hcp : (G₁ ⊕g G₂).convexAdjCharpoly α =
      G₁.convexAdjCharpoly α * G₂.convexAdjCharpoly α := by
    rw [convexAdjCharpoly_def, hblk, Matrix.charpoly_fromBlocks_zero₁₂, ← convexAdjCharpoly_def,
      ← convexAdjCharpoly_def]
  rw [convexAdjSpectrum_def, hcp, Polynomial.roots_mul
    (mul_ne_zero (G₁.monic_convexAdjCharpoly α).ne_zero (G₂.monic_convexAdjCharpoly α).ne_zero),
    ← convexAdjSpectrum_def, ← convexAdjSpectrum_def]

/-- On the connected non-regular graph `pathGraph 3` at `α = 1 / 2 ∈ [0, 1)`,
`convexAdjEnergy (pathGraph 3).doubleShadowGraph (1 / 2) = 14 / 3` and
`convexAdjEnergy (pathGraph 3).bipartiteDoubleCover (1 / 2) = 10 / 3`, so `doubleShadowGraph` and
`bipartiteDoubleCover` are not $A_\alpha$-equienergetic at `1 / 2` without regularity. -/
theorem not_areConvexAdjEquienergeticAt_pathGraph_three_half :
    let G := pathGraph 3
    G.Connected ∧ (¬ ∃ r : ℕ, G.IsRegularOfDegree r) ∧ (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      convexAdjEnergy G.doubleShadowGraph (1 / 2) = 14 / 3 ∧
      convexAdjEnergy G.bipartiteDoubleCover (1 / 2) = 10 / 3 ∧
      ¬ AreConvexAdjEquienergeticAt G.doubleShadowGraph G.bipartiteDoubleCover (1 / 2) := by
  intro G
  have hconn : G.Connected := by
    have h0 : ∀ v : Fin 3, G.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : G.Adj 0 1)).trans (Adj.reachable (by decide))
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have hnotreg : ¬ ∃ r : ℕ, G.IsRegularOfDegree r := fun ⟨r, hr⟩ ↦ by
    have h0 := hr 0; have h1 := hr 1
    have hd0 : G.degree 0 = 1 := by decide
    have hd1 : G.degree 1 = 2 := by decide
    omega
  have hs9 : Real.sqrt 9 = 3 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs9_4 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hDS : convexAdjEnergy G.doubleShadowGraph (1 / 2) = 14 / 3 := by
    rw [Iso.convexAdjEnergy_eq pathGraphThreeDoubleShadowIso (1 / 2), convexAdjEnergy_def,
      convexAdjSpectrum_join_bot_bot,
      show ((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))).edgeFinset.card = 8 by decide,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    simp only [completeBipartiteLapRootPlus_apply, completeBipartiteLapRootMinus_apply,
      Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul]; norm_num [hs9]
  have hBDC : convexAdjEnergy G.bipartiteDoubleCover (1 / 2) = 10 / 3 := by
    have hcardE : G.bipartiteDoubleCover.edgeFinset.card = 4 := by decide
    rw [convexAdjEnergy_def, pathGraphThreeBipartiteDoubleCoverIso.convexAdjSpectrum_eq (1 / 2),
      convexAdjSpectrum_sum_eq, convexAdjSpectrum_join_bot_bot, hcardE,
      Fintype.card_sum, Fintype.card_fin]
    simp only [Fintype.card_fin, Nat.sub_self, Multiset.replicate_zero, add_zero,
      completeBipartiteLapRootPlus_apply, completeBipartiteLapRootMinus_apply, Multiset.map_add,
      Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]; norm_num [hs9_4]
  refine ⟨hconn, hnotreg, ⟨by norm_num, by norm_num⟩, hDS, hBDC, ?_⟩
  rw [areConvexAdjEquienergeticAt_iff, hDS, hBDC]; norm_num

/-- On the connected `2`-regular graph `cycleGraph 4` at `α = 3 / 10 ∈ [0, 1)` (`α ≥ 3 / 10`),
`convexAdjEnergy (cycleGraph 4).splittingGraph (3 / 10) < 49 / 5 = convexAdjEnergy
(⊤ : SimpleGraph (Fin 4 ⊕ Fin 4)) (3 / 10)`, so `(cycleGraph 4).splittingGraph` is not
$A_\alpha$-hyperenergetic at `3 / 10`. -/
theorem not_convexAdjHyperenergeticAt_splittingGraph_cycleFour_threeTenths :
    let G := cycleGraph 4
    G.Connected ∧ G.IsRegularOfDegree 2 ∧ (3 / 10 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      ¬ IsConvexAdjHyperenergeticAt G.splittingGraph (3 / 10) := by
  intro G
  have hreg : G.IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph_four
  refine ⟨connected_cycleGraph_four, hreg, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [isConvexAdjHyperenergeticAt_iff, not_le, convexAdjEnergy_splittingGraph G hreg (3 / 10),
    sum_adjEigenvalues_cycleGraph_four (fun μ ↦
      Real.sqrt (((3 / 10 : ℝ) * (2 : ℕ)) ^ 2 + 5 * (1 - 3 / 10) ^ 2 * μ ^ 2 +
        2 * (3 / 10) * (2 : ℕ) * (1 - 3 / 10) * μ)),
    convexAdjEnergy_top (by norm_num), Fintype.card_sum, Fintype.card_fin]
  have hs25 : Real.sqrt (25 : ℝ) = 5 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs1 : Real.sqrt 296 < 35 / 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 9 = 3 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hs3 : Real.sqrt 212 < 15 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.sqrt_div, hs25, hs2]; linarith

/-- On the connected `2`-regular graph `cycleGraph 4` at `α = 1 / 2 ∈ [0, 1)`,
`convexAdjEnergy (cycleGraph 4).splittingGraph (1 / 2) = 4 + 2 * √2 < 7 = convexAdjEnergy
(⊤ : SimpleGraph (Fin 4 ⊕ Fin 4)) (1 / 2)`, so `(cycleGraph 4).splittingGraph` is not
$A_\alpha$-hyperenergetic at `1 / 2`. -/
theorem not_isConvexAdjHyperenergeticAt_splittingGraph_cycleGraph_four_half :
    let G := cycleGraph 4
    G.Connected ∧ G.IsRegularOfDegree 2 ∧ (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      convexAdjEnergy G.splittingGraph (1 / 2) = 4 + 2 * Real.sqrt 2 ∧
      ¬ IsConvexAdjHyperenergeticAt G.splittingGraph (1 / 2) := by
  intro G
  have hreg : G.IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph_four
  have hs4 : Real.sqrt 4 = 2 := sqrt_eq_of_sq_eq (by norm_num) (by norm_num)
  have hE : convexAdjEnergy G.splittingGraph (1 / 2) = 4 + 2 * Real.sqrt 2 := by
    rw [convexAdjEnergy_splittingGraph G hreg (1 / 2),
      sum_adjEigenvalues_cycleGraph_four (fun μ ↦
        Real.sqrt (((1 / 2 : ℝ) * (2 : ℕ)) ^ 2 + 5 * (1 - 1 / 2) ^ 2 * μ ^ 2 +
          2 * (1 / 2) * (2 : ℕ) * (1 - 1 / 2) * μ))]
    norm_num [sqrt_eight_eq, hs4]; ring
  refine ⟨connected_cycleGraph_four, hreg, ⟨by norm_num, by norm_num⟩, hE, ?_⟩
  rw [isConvexAdjHyperenergeticAt_iff, not_le, hE, convexAdjEnergy_top (by norm_num),
    Fintype.card_sum, Fintype.card_fin]
  have hs2 : 2 * Real.sqrt 2 < 3 := by
    rw [← sqrt_eight_eq]; exact sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  norm_num; linarith

end ObservationCounterexamples

end Papers.arxiv_2404_03905
