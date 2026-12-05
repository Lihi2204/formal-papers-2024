module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.Defs
public import Papers.arxiv_2405_18177.Defs

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Papers.arxiv_2405_18177.LaplacianSpectrum

/-!
# Concrete Resistance-Regular and Counterexample Graphs

Formalizes the concrete finite graph examples and figure matrices from Sections 1 and 3 of
Haritha T and Chithra A, "On the resistance regular graphs" (`arXiv:2405.18177`):
Figure 1, Figure `fig7.11`, and Figure `fig7.1`.

## Main declarations

- **Figure 1**: `fig1Graph`, `fig1Graph_def`, `fig1Graph_adj`, `instDecidableRelFig1GraphAdj`,
  `fig1Graph_connected`, `fig1Graph_isRegularOfDegree`, `fig1Graph_isResRegularOf`.
- **Figure `fig7.11`**: `fig7_11Graph`, `fig7_11Graph_def`, `fig7_11Graph_adj`,
  `instDecidableRelFig711GraphAdj`, `fig7_11Graph_connected`, `fig7_11Graph_resMatrix_eq`,
  `fig7_11Graph_isResRegularOf`, `fig7_11Graph_not_isDistanceRegularGraph`,
  `fig7_11Graph_not_isDistanceRegular`.
- **Figure `fig7.1`**: `fig7_1Graph`, `fig7_1Graph_def`, `fig7_1Graph_adj`,
  `instDecidableRelFig71GraphAdj`, `fig7_1Graph_connected`, `fig7_1Graph_isRegularOfDegree`,
  `fig7_1Graph_resMatrix_eq`, `fig7_1Graph_not_isResRegular`.

## Source correspondence

- `resreg.tex:111-130` (Figure 1): `fig1Graph`, `fig1Graph_connected`,
  `fig1Graph_isRegularOfDegree`, `fig1Graph_isResRegularOf`.
- `resreg.tex:231, 233-270` (Figure `fig7.11`): `fig7_11Graph`, `fig7_11Graph_connected`,
  `fig7_11Graph_resMatrix_eq`, `fig7_11Graph_isResRegularOf`,
  `fig7_11Graph_not_isDistanceRegularGraph`, `fig7_11Graph_not_isDistanceRegular`.
- `resreg.tex:273-317` (Figure `fig7.1`): `fig7_1Graph`, `fig7_1Graph_connected`,
  `fig7_1Graph_isRegularOfDegree`, `fig7_1Graph_resMatrix_eq`, `fig7_1Graph_not_isResRegular`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph

section ConcreteFigures

private lemma shiftedLaplacianInv_eq_smul_map_int {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (M_Z X_Z : Matrix (Fin n) (Fin n) ℤ)
    {D : ℤ} (hD : 0 < D)
    (hM_def : M_Z = Matrix.of fun i j : Fin n ↦
      if i = j then ((n * d + 1 : ℕ) : ℤ) else if G.Adj i j then (1 - (n : ℤ)) else 1)
    (hMX : M_Z * X_Z = ((n : ℤ) * D) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    shiftedLaplacianInv G = (D : ℝ)⁻¹ • X_Z.map (Int.castRingHom ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hD_ne : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD.ne'
  have hM_real :
      G.lapMatrix ℝ + (Fintype.card (Fin n) : ℝ)⁻¹ • allOnesMatrix (Fin n) =
        (n : ℝ)⁻¹ • M_Z.map (Int.castRingHom ℝ) := by
    ext i j
    rw [Fintype.card_fin, hM_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul, mul_one,
      Matrix.map_apply, Matrix.of_apply, eq_intCast]
    rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, G.loopless.irrefl, sub_zero, hreg i]
      push_cast
      field_simp [hn_ne]
    · by_cases hadj : G.Adj i j
      · simp only [hij, ↓reduceIte, hadj, zero_sub]
        push_cast
        field_simp [hn_ne]
        ring
      · simp only [hij, ↓reduceIte, hadj, sub_zero, zero_add, Int.cast_one, mul_one]
  have hmul :
      (G.lapMatrix ℝ + (Fintype.card (Fin n) : ℝ)⁻¹ • allOnesMatrix (Fin n)) *
          ((D : ℝ)⁻¹ • X_Z.map (Int.castRingHom ℝ)) = 1 := by
    have hmap : (M_Z * X_Z).map (Int.castRingHom ℝ) =
        (((n : ℤ) * D) • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.castRingHom ℝ) :=
      congrArg (Matrix.map · (Int.castRingHom ℝ)) hMX
    rw [Matrix.map_mul] at hmap
    rw [hM_real, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmap]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul,
        eq_intCast, Int.cast_mul, Int.cast_natCast, mul_one]
      field_simp [hn_ne, hD_ne]
    · rw [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        smul_zero, map_zero, smul_zero, Matrix.one_apply_ne hij]
  rw [shiftedLaplacianInv_def]
  exact Matrix.inv_eq_right_inv hmul

private lemma resMatrix_eq_map_rat {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected)
    (X_Z : Matrix (Fin n) (Fin n) ℤ) {D : ℤ}
    (hX : shiftedLaplacianInv G = (D : ℝ)⁻¹ • X_Z.map (Int.castRingHom ℝ))
    (R_Q : Matrix (Fin n) (Fin n) ℚ)
    (hR : Matrix.of (fun i j : Fin n ↦
      ((X_Z i i + X_Z j j - 2 * X_Z i j : ℤ) : ℚ) / (D : ℚ)) = R_Q) :
    resMatrix G = R_Q.map (Rat.castHom ℝ) := by
  ext i j
  rw [resMatrix_apply, resDist_eq_shiftedLaplacianInv_entry hG i j, hX]
  simp only [Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul,
    Rat.coe_castHom]
  have hij := congrFun (congrFun hR i) j
  simp only [Matrix.of_apply] at hij
  have hijR := congrArg (Rat.cast : ℚ → ℝ) hij
  push_cast at hijR
  rw [← hijR, div_eq_inv_mul]
  ring

private def fig1Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 5), (0, 7), (0, 8),
   (1, 2), (1, 6), (1, 8),
   (2, 3), (2, 6), (2, 7),
   (3, 4), (3, 7), (3, 8),
   (4, 5), (4, 6), (4, 8),
   (5, 6), (5, 7)]

/-- **Figure 1 (`resreg.tex:111-130`)**: a `4`-regular and `4`-resistance regular graph on `9`
vertices (`0..8` matching `1..9`). -/
def fig1Graph : SimpleGraph (Fin 9) where
  Adj i j := (min i.val j.val, max i.val j.val) ∈ fig1Edges
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp [fig1Edges] at h⟩

theorem fig1Graph_def :
    fig1Graph =
      { Adj := fun i j ↦
          (min i.val j.val, max i.val j.val) ∈
            ([(0, 1), (0, 5), (0, 7), (0, 8),
              (1, 2), (1, 6), (1, 8),
              (2, 3), (2, 6), (2, 7),
              (3, 4), (3, 7), (3, 8),
              (4, 5), (4, 6), (4, 8),
              (5, 6), (5, 7)] : List (ℕ × ℕ))
        symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem fig1Graph_adj (i j : Fin 9) :
    fig1Graph.Adj i j ↔
      (min i.val j.val, max i.val j.val) ∈
        ([(0, 1), (0, 5), (0, 7), (0, 8),
          (1, 2), (1, 6), (1, 8),
          (2, 3), (2, 6), (2, 7),
          (3, 4), (3, 7), (3, 8),
          (4, 5), (4, 6), (4, 8),
          (5, 6), (5, 7)] : List (ℕ × ℕ)) :=
  Iff.rfl

instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun i j ↦ decidable_of_iff _ (fig1Graph_adj i j).symm

/-- `fig1Graph` is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected := by
  have h0 : ∀ v : Fin 9, fig1Graph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide)).trans (Adj.reachable (by decide) : fig1Graph.Reachable 1 2)
    · exact (Adj.reachable (by decide)).trans (Adj.reachable (by decide) : fig1Graph.Reachable 7 3)
    · exact (Adj.reachable (by decide)).trans (Adj.reachable (by decide) : fig1Graph.Reachable 5 4)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide)).trans (Adj.reachable (by decide) : fig1Graph.Reachable 1 6)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  exact Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- `fig1Graph` is `4`-regular. -/
theorem fig1Graph_isRegularOfDegree : fig1Graph.IsRegularOfDegree 4 := by
  intro i
  fin_cases i <;> decide

private def fig1M_Z : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j : Fin 9 ↦
    if i = j then 37 else if fig1Graph.Adj i j then -8 else 1

private def fig1X_Z : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j : Fin 9 ↦
    if i = j then 6 else if fig1Graph.Adj i j then 2 else 1

private lemma fig1_mul_eq :
    fig1M_Z * fig1X_Z = (9 * 18 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  decide

/-- `fig1Graph` is `4`-resistance regular (`resreg.tex:110, 129`). -/
theorem fig1Graph_isResRegularOf : IsResRegularOf fig1Graph 4 := by
  have hX := shiftedLaplacianInv_eq_smul_map_int fig1Graph_isRegularOfDegree
    fig1M_Z fig1X_Z (D := 18) (by norm_num) (by ext i j; rfl) fig1_mul_eq
  have hpinv : ∀ u : Fin 9, (fig1Graph.lapMatrix ℝ).hermitianPseudoInverse u u = 2 / 9 := by
    intro u
    have hu := congrFun (congrFun hX u) u
    rw [shiftedLaplacianInv_eq_pinv_add fig1Graph fig1Graph_connected] at hu
    simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply, Fintype.card_fin,
      smul_eq_mul, mul_one, Matrix.map_apply, eq_intCast, fig1X_Z, Matrix.of_apply,
      ↓reduceIte] at hu
    norm_num at hu ⊢
    linarith
  rw [isResRegularOf_iff]
  intro i
  rw [resDegree_eq_card_mul_pinv_diag_add_trace fig1Graph_connected i, Fintype.card_fin,
    Matrix.trace]
  simp only [Matrix.diag_apply, hpinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

private def fig7_11Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 3), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)]

/-- **Figure `fig7.11` (`resreg.tex:233-270`)**: resistance-regular graph on `6` vertices (`0..5`
matching `1..6`) that is not distance-regular. -/
def fig7_11Graph : SimpleGraph (Fin 6) where
  Adj i j := (min i.val j.val, max i.val j.val) ∈ fig7_11Edges
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp [fig7_11Edges] at h⟩

theorem fig7_11Graph_def :
    fig7_11Graph =
      { Adj := fun i j ↦
          (min i.val j.val, max i.val j.val) ∈
            ([(0, 1), (0, 3), (0, 5), (1, 2), (1, 5),
              (2, 3), (2, 4), (3, 4), (4, 5)] : List (ℕ × ℕ))
        symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem fig7_11Graph_adj (i j : Fin 6) :
    fig7_11Graph.Adj i j ↔
      (min i.val j.val, max i.val j.val) ∈
        ([(0, 1), (0, 3), (0, 5), (1, 2), (1, 5),
          (2, 3), (2, 4), (3, 4), (4, 5)] : List (ℕ × ℕ)) :=
  Iff.rfl

instance instDecidableRelFig711GraphAdj : DecidableRel fig7_11Graph.Adj :=
  fun i j ↦ decidable_of_iff _ (fig7_11Graph_adj i j).symm

/-- `fig7_11Graph` is connected. -/
theorem fig7_11Graph_connected : fig7_11Graph.Connected := by
  have h0 : ∀ v : Fin 6, fig7_11Graph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide)).trans
        (Adj.reachable (by decide) : fig7_11Graph.Reachable 1 2)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide)).trans
        (Adj.reachable (by decide) : fig7_11Graph.Reachable 3 4)
    · exact Adj.reachable (by decide)
  exact Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

private lemma fig7_11Graph_isRegularOfDegree : fig7_11Graph.IsRegularOfDegree 3 := by
  intro i
  fin_cases i <;> decide

private def fig7_11M_Z : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j : Fin 6 ↦
    if i = j then 19 else if fig7_11Graph.Adj i j then -5 else 1

private def fig7_11X_Z : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![77, 29, 11, 23, 11, 29],
              ![29, 77, 23, 11, 11, 29],
              ![11, 23, 77, 29, 29, 11],
              ![23, 11, 29, 77, 29, 11],
              ![11, 11, 29, 29, 77, 23],
              ![29, 29, 11, 11, 23, 77]]

private def fig7_11R_Q : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of ![![0, 8 / 15, 11 / 15, 3 / 5, 11 / 15, 8 / 15],
              ![8 / 15, 0, 3 / 5, 11 / 15, 11 / 15, 8 / 15],
              ![11 / 15, 3 / 5, 0, 8 / 15, 8 / 15, 11 / 15],
              ![3 / 5, 11 / 15, 8 / 15, 0, 8 / 15, 11 / 15],
              ![11 / 15, 11 / 15, 8 / 15, 8 / 15, 0, 3 / 5],
              ![8 / 15, 8 / 15, 11 / 15, 11 / 15, 3 / 5, 0]]

private lemma fig7_11_mul_eq :
    fig7_11M_Z * fig7_11X_Z = (6 * 180 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide

private lemma fig7_11_res_rat_eq :
    Matrix.of (fun i j : Fin 6 ↦
      ((fig7_11X_Z i i + fig7_11X_Z j j - 2 * fig7_11X_Z i j : ℤ) : ℚ) / 180) =
      fig7_11R_Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fig7_11X_Z, fig7_11R_Q] <;> norm_num

/-- Explicit resistance distance matrix `R(G)` for Figure `fig7.11` (`resreg.tex:253-265`). -/
theorem fig7_11Graph_resMatrix_eq :
    resMatrix fig7_11Graph =
      Matrix.of ![![0, 8 / 15, 11 / 15, 3 / 5, 11 / 15, 8 / 15],
                  ![8 / 15, 0, 3 / 5, 11 / 15, 11 / 15, 8 / 15],
                  ![11 / 15, 3 / 5, 0, 8 / 15, 8 / 15, 11 / 15],
                  ![3 / 5, 11 / 15, 8 / 15, 0, 8 / 15, 11 / 15],
                  ![11 / 15, 11 / 15, 8 / 15, 8 / 15, 0, 3 / 5],
                  ![8 / 15, 8 / 15, 11 / 15, 11 / 15, 3 / 5, 0]] := by
  have hX := shiftedLaplacianInv_eq_smul_map_int
    fig7_11Graph_isRegularOfDegree fig7_11M_Z fig7_11X_Z (D := 180) (by norm_num)
    (by ext i j; rfl) fig7_11_mul_eq
  rw [resMatrix_eq_map_rat fig7_11Graph_connected fig7_11X_Z (D := 180) hX
    fig7_11R_Q fig7_11_res_rat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fig7_11R_Q]

/-- Figure `fig7.11` is `(47 / 15)`-resistance regular (`resreg.tex:231, 253-265`). -/
theorem fig7_11Graph_isResRegularOf : IsResRegularOf fig7_11Graph (47 / 15) := by
  rw [isResRegularOf_iff]
  intro i
  rw [resDegree_def]
  simp_rw [← resMatrix_apply fig7_11Graph i, fig7_11Graph_resMatrix_eq]
  fin_cases i <;> (simp [Fin.sum_univ_succ]; norm_num)

private lemma fig7_11Graph_commonNeighbors_ncard :
    fig7_11Graph.Adj 0 3 ∧ fig7_11Graph.Adj 0 1 ∧
      (fig7_11Graph.commonNeighbors 0 3).ncard = 0 ∧
      (fig7_11Graph.commonNeighbors 0 1).ncard = 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have hempty : fig7_11Graph.commonNeighbors 0 3 = ∅ := by
      ext x
      fin_cases x <;> decide
    rw [hempty, Set.ncard_empty]
  · have hsing : fig7_11Graph.commonNeighbors 0 1 = {5} := by
      ext x
      fin_cases x <;> decide
    rw [hsing, Set.ncard_singleton]

/-- Figure `fig7.11` is not distance-regular in the sense of `SimpleGraph.IsDistanceRegularGraph`:
adjacent vertices `(0, 3)` have `0` common neighbors while adjacent vertices `(0, 1)` have `1`
common neighbor (`resreg.tex:231`). -/
theorem fig7_11Graph_not_isDistanceRegularGraph : ¬ fig7_11Graph.IsDistanceRegularGraph := by
  intro hdr
  obtain ⟨_, l, _, hl⟩ := hdr.exists_isRegularOfDegree_and_card_commonNeighbors
  obtain ⟨hadj03, hadj01, hc03, hc01⟩ := fig7_11Graph_commonNeighbors_ncard
  have h1 : (fig7_11Graph.commonNeighbors 0 3).ncard = l := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact hl 0 3 hadj03
  have h2 : (fig7_11Graph.commonNeighbors 0 1).ncard = l := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact hl 0 1 hadj01
  omega

/-- Figure `fig7.11` is not distance-regular (`SimpleGraph.IsDistanceRegular`) for any
parameters `k, ρ, arr` (`resreg.tex:231`). -/
theorem fig7_11Graph_not_isDistanceRegular (k ρ : ℕ) (arr : IntersectionArray ρ) :
    ¬ fig7_11Graph.IsDistanceRegular k ρ arr := by
  intro hdr
  obtain ⟨hadj03, hadj01, hc03, hc01⟩ := fig7_11Graph_commonNeighbors_ncard
  have ha03 := hdr.aVal_spec (u := 0) (v := 3) (l := 1) (dist_eq_one_iff_adj.mpr hadj03)
  have ha01 := hdr.aVal_spec (u := 0) (v := 1) (l := 1) (dist_eq_one_iff_adj.mpr hadj01)
  have hcn : ∀ u v : Fin 6,
      fig7_11Graph.neighborSphereCount u v 1 = (fig7_11Graph.commonNeighbors u v).ncard := by
    intro u v
    rw [neighborSphereCount_def, distSphere_one, Set.inter_comm]
    rfl
  rw [hcn] at ha03 ha01
  omega

private def fig7_1Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 3), (0, 4), (0, 5),
   (1, 2), (1, 4), (1, 7),
   (2, 3), (2, 7), (2, 8),
   (3, 5), (3, 8),
   (4, 5), (4, 6),
   (5, 6),
   (6, 7), (6, 8),
   (7, 8)]

/-- **Figure `fig7.1` (`resreg.tex:273-317`)**: `4`-regular graph on `9` vertices (`0..8` matching
`1..9`) that is not resistance regular. -/
def fig7_1Graph : SimpleGraph (Fin 9) where
  Adj i j := (min i.val j.val, max i.val j.val) ∈ fig7_1Edges
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp [fig7_1Edges] at h⟩

theorem fig7_1Graph_def :
    fig7_1Graph =
      { Adj := fun i j ↦
          (min i.val j.val, max i.val j.val) ∈
            ([(0, 1), (0, 3), (0, 4), (0, 5),
              (1, 2), (1, 4), (1, 7),
              (2, 3), (2, 7), (2, 8),
              (3, 5), (3, 8),
              (4, 5), (4, 6),
              (5, 6),
              (6, 7), (6, 8),
              (7, 8)] : List (ℕ × ℕ))
        symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem fig7_1Graph_adj (i j : Fin 9) :
    fig7_1Graph.Adj i j ↔
      (min i.val j.val, max i.val j.val) ∈
        ([(0, 1), (0, 3), (0, 4), (0, 5),
          (1, 2), (1, 4), (1, 7),
          (2, 3), (2, 7), (2, 8),
          (3, 5), (3, 8),
          (4, 5), (4, 6),
          (5, 6),
          (6, 7), (6, 8),
          (7, 8)] : List (ℕ × ℕ)) :=
  Iff.rfl

instance instDecidableRelFig71GraphAdj : DecidableRel fig7_1Graph.Adj :=
  fun i j ↦ decidable_of_iff _ (fig7_1Graph_adj i j).symm

/-- `fig7_1Graph` is connected. -/
theorem fig7_1Graph_connected : fig7_1Graph.Connected := by
  have h0 : ∀ v : Fin 9, fig7_1Graph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide)).trans
        (Adj.reachable (by decide) : fig7_1Graph.Reachable 1 2)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide)).trans
        (Adj.reachable (by decide) : fig7_1Graph.Reachable 4 6)
    · exact (Adj.reachable (by decide)).trans
        (Adj.reachable (by decide) : fig7_1Graph.Reachable 1 7)
    · exact (Adj.reachable (by decide)).trans
        (Adj.reachable (by decide) : fig7_1Graph.Reachable 3 8)
  exact Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- `fig7_1Graph` is `4`-regular. -/
theorem fig7_1Graph_isRegularOfDegree : fig7_1Graph.IsRegularOfDegree 4 := by
  intro i
  fin_cases i <;> decide

private def fig7_1M_Z : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j : Fin 9 ↦
    if i = j then 37 else if fig7_1Graph.Adj i j then -8 else 1

private def fig7_1X_Z : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of ![![31, 10,  4, 10, 12, 12,  5,  3,  3],
              ![10, 30, 10,  5, 10,  5,  5, 10,  5],
              ![ 4, 10, 31, 10,  3,  3,  5, 12, 12],
              ![10,  5, 10, 30,  5, 10,  5,  5, 10],
              ![12, 10,  3,  5, 31, 12, 10,  4,  3],
              ![12,  5,  3, 10, 12, 31, 10,  3,  4],
              ![ 5,  5,  5,  5, 10, 10, 30, 10, 10],
              ![ 3, 10, 12,  5,  4,  3, 10, 31, 12],
              ![ 3,  5, 12, 10,  3,  4, 10, 12, 31]]

private def fig7_1R_Q : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.of
    ![![0, 41 / 90, 3 / 5, 41 / 90, 19 / 45, 19 / 45, 17 / 30, 28 / 45, 28 / 45],
      ![41 / 90, 0, 41 / 90, 5 / 9, 41 / 90, 17 / 30, 5 / 9, 41 / 90, 17 / 30],
      ![3 / 5, 41 / 90, 0, 41 / 90, 28 / 45, 28 / 45, 17 / 30, 19 / 45, 19 / 45],
      ![41 / 90, 5 / 9, 41 / 90, 0, 17 / 30, 41 / 90, 5 / 9, 17 / 30, 41 / 90],
      ![19 / 45, 41 / 90, 28 / 45, 17 / 30, 0, 19 / 45, 41 / 90, 3 / 5, 28 / 45],
      ![19 / 45, 17 / 30, 28 / 45, 41 / 90, 19 / 45, 0, 41 / 90, 28 / 45, 3 / 5],
      ![17 / 30, 5 / 9, 17 / 30, 5 / 9, 41 / 90, 41 / 90, 0, 41 / 90, 41 / 90],
      ![28 / 45, 41 / 90, 19 / 45, 17 / 30, 3 / 5, 28 / 45, 41 / 90, 0, 19 / 45],
      ![28 / 45, 17 / 30, 19 / 45, 41 / 90, 28 / 45, 3 / 5, 41 / 90, 19 / 45, 0]]

private lemma fig7_1_mul_eq :
    fig7_1M_Z * fig7_1X_Z = (9 * 90 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  decide

private lemma fig7_1_res_rat_eq :
    Matrix.of (fun i j : Fin 9 ↦
      ((fig7_1X_Z i i + fig7_1X_Z j j - 2 * fig7_1X_Z i j : ℤ) : ℚ) / 90) =
      fig7_1R_Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fig7_1X_Z, fig7_1R_Q] <;> norm_num

/-- Explicit resistance distance matrix `R(G)` for Figure `fig7.1` (`resreg.tex:288-306`). -/
theorem fig7_1Graph_resMatrix_eq :
    resMatrix fig7_1Graph =
      Matrix.of
        ![![0, 41 / 90, 3 / 5, 41 / 90, 19 / 45, 19 / 45, 17 / 30, 28 / 45, 28 / 45],
          ![41 / 90, 0, 41 / 90, 5 / 9, 41 / 90, 17 / 30, 5 / 9, 41 / 90, 17 / 30],
          ![3 / 5, 41 / 90, 0, 41 / 90, 28 / 45, 28 / 45, 17 / 30, 19 / 45, 19 / 45],
          ![41 / 90, 5 / 9, 41 / 90, 0, 17 / 30, 41 / 90, 5 / 9, 17 / 30, 41 / 90],
          ![19 / 45, 41 / 90, 28 / 45, 17 / 30, 0, 19 / 45, 41 / 90, 3 / 5, 28 / 45],
          ![19 / 45, 17 / 30, 28 / 45, 41 / 90, 19 / 45, 0, 41 / 90, 28 / 45, 3 / 5],
          ![17 / 30, 5 / 9, 17 / 30, 5 / 9, 41 / 90, 41 / 90, 0, 41 / 90, 41 / 90],
          ![28 / 45, 41 / 90, 19 / 45, 17 / 30, 3 / 5, 28 / 45, 41 / 90, 0, 19 / 45],
          ![28 / 45, 17 / 30, 19 / 45, 41 / 90, 28 / 45, 3 / 5, 41 / 90, 19 / 45, 0]] := by
  have hX := shiftedLaplacianInv_eq_smul_map_int
    fig7_1Graph_isRegularOfDegree fig7_1M_Z fig7_1X_Z (D := 90) (by norm_num)
    (by ext i j; rfl) fig7_1_mul_eq
  rw [resMatrix_eq_map_rat fig7_1Graph_connected fig7_1X_Z (D := 90) hX
    fig7_1R_Q fig7_1_res_rat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fig7_1R_Q]

/-- Figure `fig7.1` is not resistance regular: `resDegree fig7_1Graph 0 = 25 / 6` whereas
`resDegree fig7_1Graph 1 = 61 / 15` (`resreg.tex:271, 314-315`). -/
theorem fig7_1Graph_not_isResRegular : ¬ IsResRegular fig7_1Graph := by
  intro hrr
  have heq := (isResRegular_iff_all_eq fig7_1Graph).mp hrr 0 1
  have hd0 : resDegree fig7_1Graph 0 = 25 / 6 := by
    rw [resDegree_def]
    simp_rw [← resMatrix_apply fig7_1Graph 0, fig7_1Graph_resMatrix_eq]
    simp [Fin.sum_univ_succ]
    norm_num
  have hd1 : resDegree fig7_1Graph 1 = 61 / 15 := by
    rw [resDegree_def]
    simp_rw [← resMatrix_apply fig7_1Graph 1, fig7_1Graph_resMatrix_eq]
    simp [Fin.sum_univ_succ]
    norm_num
  rw [hd0, hd1] at heq
  norm_num at heq

end ConcreteFigures

end Papers.arxiv_2405_18177
