module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Fidalgo-Díaz, Umberto
   Martínez-Peñas, "Distributed matrix multiplication with straggler tolerance over very small
   field", arXiv:2411.19065 (v1), https://arxiv.org/abs/2411.19065. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19065/README.md.
-/

public import Papers.arxiv_2411_19065.MatdotCardinality
public import Papers.arxiv_2411_19065.PolynomialCodesConstructions

/-!
# Figures and Complete Benchmark Tables (Appendix B)

This module formally verifies the two lattice figures (Figure 2 `Images/hyperbolic_sets.tex` and
Figure 3 `Images/half_hyperbolic.tex`) and every row of all eight tables in Appendix B
(`Tables/table1_poly_box.tex` through `Tables/table2_matdot.tex`) of Adrián Fidalgo-Díaz and
Umberto Martínez-Peñas, *Distributed matrix multiplication with straggler tolerance over very small
fields* (`arXiv:2411.19065v1`), together with strict non-maximality witnesses for the fixed
$\mathbf{d} = (\lfloor (q - 1) / 2 \rfloor, \ldots, \lfloor (q - 1) / 2 \rfloor)$ entries in
Table 7 (rows 7–8) and Table 8 (rows 2–8).

## Source correspondence

* Figure 2 (`Images/hyperbolic_sets.tex`, `main.tex` lines 211–217): `fig2_hyperbolic_sets`.
* Figure 3 (`Images/half_hyperbolic.tex`, `main.tex` lines 591–597): `fig3_half_hyperbolic_set`.
* Table 1 (`Tables/table1_poly_box.tex`, `q = 19, ℓ = 2`): `table1_row1` – `table1_row6`.
* Table 2 (`Tables/table2_poly_box.tex`, `q = 25, ℓ = 2`): `table2_row1` – `table2_row6`.
* Table 3 (`Tables/table3_poly_varsep.tex`, `q = 2, ℓ = 10`): `table3_row1` – `table3_row4`.
* Table 4 (`Tables/table4_poly_varsep.tex`, `q = 2, ℓ = 20`): `table4_row1` – `table4_row9`.
* Table 5 (`Tables/table5_poly_varsep.tex`, `q = 64, ℓ = 2`): `table5_row1` – `table5_row5`.
* Table 6 (`Tables/table6_poly_varsep.tex`, `q = 128, ℓ = 2`): `table6_row1` – `table6_row6`.
* Table 7 (`Tables/table1_matdot.tex`, `q = 8, ℓ = 3`): `table7_row1` – `table7_row8`, plus
  `table7_row7_nonmaximal`, `table7_row8_nonmaximal`.
* Table 8 (`Tables/table2_matdot.tex`, `q = 32, ℓ = 3`): `table8_row1` – `table8_row8`, plus
  `table8_row2_nonmaximal` – `table8_row8_nonmaximal`.
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2411_19065

/-! ### Part 1. Lattice Figures (`Images/hyperbolic_sets.tex` and `Images/half_hyperbolic.tex`) -/

private lemma mem_hyp2_of {q F a b : ℕ} (ha : a < q) (hb : b < q) (hprod : F ≤ (q - a) * (q - b)) :
    (![a, b] : Fin 2 → ℕ) ∈ hyperbolicSet q F 2 := by
  rw [mem_hyperbolicSet_iff, TauCeti.mem_reducedExponents_iff, pointFootprint_def,
    Fin.prod_univ_two]
  exact ⟨fun i ↦ by fin_cases i <;> assumption, hprod⟩

/-- **Figure 2 (`Images/hyperbolic_sets.tex`, `main.tex` lines 211–217)**: over $q = 11, \ell = 2$,
$\mathrm{Hyp}_{11}(53, 2) \subseteq \mathrm{Hyp}_{11}(24, 2) \subseteq \mathrm{Hyp}_{11}(8, 2)$,
and every boundary corner vertex plotted in Figure 2 lies in its corresponding hyperbolic set. -/
theorem fig2_hyperbolic_sets :
    hyperbolicSet 11 53 2 ⊆ hyperbolicSet 11 24 2 ∧
      hyperbolicSet 11 24 2 ⊆ hyperbolicSet 11 8 2 ∧
      (∀ v ∈ ({![0, 6], ![5, 2], ![2, 5], ![6, 0]} : Finset (Fin 2 → ℕ)),
        v ∈ hyperbolicSet 11 53 2) ∧
      (∀ v ∈ ({![0, 8], ![3, 8], ![5, 7], ![7, 5], ![8, 3], ![8, 0]} : Finset (Fin 2 → ℕ)),
        v ∈ hyperbolicSet 11 24 2) ∧
      (∀ v ∈ ({![0, 10], ![3, 10], ![7, 9], ![9, 7], ![10, 3], ![10, 0]} : Finset (Fin 2 → ℕ)),
        v ∈ hyperbolicSet 11 8 2) := by
  refine ⟨hyperbolicSet_anti (by decide), hyperbolicSet_anti (by decide), ?_, ?_, ?_⟩
  · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact mem_hyp2_of (by decide) (by decide) (by decide)
  · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_hyp2_of (by decide) (by decide) (by decide)
  · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_hyp2_of (by decide) (by decide) (by decide)

/-- **Figure 3 (`Images/half_hyperbolic.tex`, `main.tex` lines 591–597)**: for $q = 15, F = 45,
\mathbf{d} = (5, 5)$, the half-hyperbolic set contains the hexagon vertices $(0, 5), (0, 2), (2, 0),
(5, 0), (5, 3), (3, 5)$ while excluding $(0, 0), (0, 1), (1, 0)$, and its Minkowski sum $D + D$
contains the doubled vertices $(0, 10), (0, 4), (4, 0), (10, 0), (10, 6), (6, 10)$. -/
theorem fig3_half_hyperbolic_set :
    let D := halfHyperbolicSet 15 45 (![5, 5] : Fin 2 → ℕ)
    let pts : Finset (Fin 2 → ℕ) :=
      {![0, 5], ![0, 2], ![2, 0], ![5, 0], ![5, 3], ![3, 5]}
    (∀ v ∈ pts, v ∈ D) ∧
      (∀ v ∈ ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → ℕ)), v ∉ D) ∧
      (∀ v ∈ pts, (v + v) ∈ minkowskiSum D D) := by
  intro D pts
  have hmem : ∀ v ∈ pts, v ∈ D := by
    intro v hv; rw [mem_halfHyperbolicSet_iff_of_two_mul_lt (by decide) (by decide)]
    simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · refine ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
          by rw [pointFootprint_def, Fin.prod_univ_two]; decide,
          by rw [pointFootprint_def, Fin.prod_univ_two]; decide⟩
  refine ⟨hmem, ?_, fun v hv ↦ mem_minkowskiSum_iff.mpr ⟨v, hmem v hv, v, hmem v hv, rfl⟩⟩
  intro v hv hD
  rw [mem_halfHyperbolicSet_iff_of_two_mul_lt (by decide) (by decide)] at hD
  have hfp := hD.2.2.2; rw [pointFootprint_def, Fin.prod_univ_two] at hfp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> exact absurd hfp (by decide)

/-! ### Part 2. Tables 1 and 2 (`table1_poly_box.tex` and `table2_poly_box.tex`) -/

private lemma card_hyperbolicSet_two_le {q F k : ℕ} (hq : 1 ≤ q) (hF : 1 ≤ F)
    (hk : k ≤ ∑ i ∈ Finset.Icc 1 q, (q + 1 - (F + i - 1) / i)) :
    k ≤ #(hyperbolicSet q F 2) := by
  rwa [card_hyperbolicSet_two_nat hq hF]

private lemma card_hyperbolicSet_two_lt {q F k : ℕ} (hq : 1 ≤ q) (hF : 1 ≤ F)
    (hk : ∑ i ∈ Finset.Icc 1 q, (q + 1 - (F + i - 1) / i) < k) :
    #(hyperbolicSet q F 2) < k := by
  rwa [card_hyperbolicSet_two_nat hq hF]

private def betterBoxTwoSum (q mi F : ℕ) : ℕ :=
  ∑ b ∈ Finset.range ((q - mi) / mi + 1),
    Int.toNat (max 0 ((((q - mi + 1 : ℕ) : ℤ) -
      (((F + ((q - mi + 1) - mi * b) - 1) /
        ((q - mi + 1) - mi * b) : ℕ) : ℤ)) / (mi : ℤ) + 1))

private lemma card_betterBoxDB_const_two {q mi F : ℕ} (hF : 1 ≤ F) (hmi : 1 ≤ mi) (hmq : mi ≤ q) :
    #(betterBoxDB q ![mi, mi] F) = betterBoxTwoSum q mi F := by
  have hm : ∀ i : Fin 2, 1 ≤ (![mi, mi] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> exact hmi
  have hmq' : ∀ i : Fin 2, (![mi, mi] : Fin 2 → ℕ) i ≤ q := fun i ↦ by fin_cases i <;> exact hmq
  rw [card_betterBoxDB_two hF hm hmq']
  simp only [shiftedFieldSize_def]
  have hm0 : (![mi, mi] : Fin 2 → ℕ) 0 = mi := rfl
  have hm1 : (![mi, mi] : Fin 2 → ℕ) 1 = mi := rfl
  have hsub : q - mi + 1 - 1 = q - mi := by omega
  rw [hm0, hm1, hsub]
  rfl

private lemma polyBoxTableRowSpec {q mi ni m n ntilde FB xi xitilde k1 : ℕ} (hq : 2 ≤ q)
    (hmi : 1 ≤ mi) (hni : 1 ≤ ni) (hmnq : mi * ni ≤ q) (hni_eq : (2 * q) / (3 * mi) = ni)
    (hm_eq : mi * mi = m) (hn_eq : ni * ni = n) (hFB_eq : (q - mi * ni + 1) ^ 2 = FB)
    (hk_eq : q ^ 2 - FB + 1 = k1) (hFB_pos : 1 ≤ FB) (hxi_pos : 1 ≤ xi) (hxi_le : xi ≤ q ^ 2)
    (hxit_pos : 1 ≤ xitilde) (hxit_le : xitilde ≤ q ^ 2)
    (hnt_eq : betterBoxTwoSum q mi FB = ntilde)
    (hxi_lo : m * n ≤ ∑ i ∈ Finset.Icc 1 q, (q + 1 - (xi + i - 1) / i))
    (hxi_hi : ∑ i ∈ Finset.Icc 1 q, (q + 1 - (xi + 1 + i - 1) / i) < m * n)
    (hxit_lo : m * ntilde ≤ ∑ i ∈ Finset.Icc 1 q, (q + 1 - (xitilde + i - 1) / i))
    (hxit_hi : ∑ i ∈ Finset.Icc 1 q, (q + 1 - (xitilde + 1 + i - 1) / i) < m * ntilde) :
    let mv : Fin 2 → ℕ := ![mi, mi]
    let nv : Fin 2 → ℕ := ![ni, ni]
    let DA := boxPolyDA mv
    let DB := boxPolyDB mv nv
    let DBt := betterBoxDB q mv FB
    (2 * q) / (3 * mi) = ni ∧
      IsPolyCodeSolution q 2 m n DA DB ∧
      setFootprint q (minkowskiSumMod q DA DB) = FB ∧
      recoveryThreshold q 2 (minkowskiSumMod q DA DB) = k1 ∧
      IsPolyCodeSolution q 2 m ntilde DA DBt ∧
      setFootprint q (minkowskiSumMod q DA DBt) = FB ∧
      recoveryThreshold q 2 (minkowskiSumMod q DA DBt) = k1 ∧
      polyBoundXi q 2 m n = xi ∧ polyBoundXi q 2 m ntilde = xitilde := by
  intro mv nv DA DB DBt
  have hm1 : ∀ i : Fin 2, 1 ≤ mv i := fun i ↦ by fin_cases i <;> exact hmi
  have hn1 : ∀ i : Fin 2, 1 ≤ nv i := fun i ↦ by fin_cases i <;> exact hni
  have hmn : ∀ i : Fin 2, mv i * nv i ≤ q := fun i ↦ by fin_cases i <;> exact hmnq
  have hmq : ∀ i : Fin 2, mv i ≤ q := fun i ↦
    (Nat.le_mul_of_pos_right (mv i) (hn1 i)).trans (hmn i)
  have hprod_m : (∏ i : Fin 2, mv i) = m := by rw [Fin.prod_univ_two]; exact hm_eq
  have hprod_n : (∏ i : Fin 2, nv i) = n := by rw [Fin.prod_univ_two]; exact hn_eq
  have hsol_box : IsPolyCodeSolution q 2 m n DA DB := by
    have h := boxPoly_isPolyCodeSolution hm1 hn1 hmn
    rwa [hprod_m, hprod_n] at h
  have hmv0 : mv 0 = mi := rfl; have hmv1 : mv 1 = mi := rfl
  have hnv0 : nv 0 = ni := rfl; have hnv1 : nv 1 = ni := rfl
  have hfp_prod : (∏ i : Fin 2, (q - mv i * nv i + 1)) = FB := by
    rw [Fin.prod_univ_two, hmv0, hmv1, hnv0, hnv1, ← sq]; exact hFB_eq
  have hfp_box : setFootprint q (minkowskiSumMod q DA DB) = FB := by
    rw [boxPoly_minkowskiSumMod_eq hmn, (boxPoly_setFootprint hm1 hn1 hmn).1, hfp_prod]
  have hrt_box : recoveryThreshold q 2 (minkowskiSumMod q DA DB) = k1 := by
    rw [recoveryThreshold_def, hfp_box, hk_eq]
  have hmiq : mi ≤ q := (Nat.le_mul_of_pos_right mi hni).trans hmnq
  have hcard_DBt : #DBt = ntilde := by
    dsimp [DBt, mv]; rw [card_betterBoxDB_const_two hFB_pos hmi hmiq, hnt_eq]
  have hsol_better : IsPolyCodeSolution q 2 m ntilde DA DBt := by
    have h := betterBox_isPolyCodeSolution hm1 hmq (F := FB)
    rwa [hprod_m, hcard_DBt] at h
  have hDB_sub : DB ⊆ DBt := by
    have h := (boxPolyDB_subset_betterBoxDB hm1 hn1 hmn).1
    rwa [hfp_prod] at h
  have hsum_sub : minkowskiSumMod q DA DB ⊆ minkowskiSumMod q DA DBt := by
    intro c hc; rcases mem_minkowskiSumMod_iff.mp hc with ⟨a, ha, b, hb, rfl⟩
    exact mem_minkowskiSumMod_iff.mpr ⟨a, ha, b, hDB_sub hb, rfl⟩
  have hDB_ne : DB.Nonempty := by
    rw [← Finset.card_pos, card_boxPolyDB hm1, hprod_n, ← hn_eq]; exact Nat.mul_pos hni hni
  have hDA_ne : DA.Nonempty := by dsimp [DA]; rw [boxPolyDA_def]; exact boxSet_nonempty_iff.mpr hm1
  have hDBt_ne : DBt.Nonempty := hDB_ne.mono hDB_sub
  have hfp_le : setFootprint q (minkowskiSumMod q DA DBt) ≤ FB := by
    have h1 := setFootprint_anti (q := q) (minkowskiSumMod_nonempty hDA_ne hDB_ne) hsum_sub
    rwa [hfp_box] at h1
  have hfp_ge : FB ≤ setFootprint q (minkowskiSumMod q DA DBt) := by
    rw [betterBox_minkowskiSumMod_eq hmq]
    exact (betterBox_setFootprint_ge hm1 hmq hDBt_ne).1
  have hfp_better : setFootprint q (minkowskiSumMod q DA DBt) = FB := le_antisymm hfp_le hfp_ge
  have hrt_better : recoveryThreshold q 2 (minkowskiSumMod q DA DBt) = k1 := by
    rw [recoveryThreshold_def, hfp_better, hk_eq]
  have hxi : polyBoundXi q 2 m n = xi :=
    polyBoundXi_eq_of_card hxi_le (card_hyperbolicSet_two_le (by omega) hxi_pos hxi_lo)
      (card_hyperbolicSet_two_lt (by omega) (by omega) hxi_hi)
  have hxit : polyBoundXi q 2 m ntilde = xitilde :=
    polyBoundXi_eq_of_card hxit_le (card_hyperbolicSet_two_le (by omega) hxit_pos hxit_lo)
      (card_hyperbolicSet_two_lt (by omega) (by omega) hxit_hi)
  exact ⟨hni_eq, hsol_box, hfp_box, hrt_box, hsol_better, hfp_better, hrt_better, hxi, hxit⟩

/-- **Table 1 (`Tables/table1_poly_box.tex`), Row 1**: $q=19, m_i=1, n_i=12$. -/
theorem table1_row1 :
    let mv : Fin 2 → ℕ := ![1, 1]; let nv : Fin 2 → ℕ := ![12, 12]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 19 mv 64
    (2 * 19) / (3 * 1) = 12 ∧ IsPolyCodeSolution 19 2 1 144 DA DB ∧
      setFootprint 19 (minkowskiSumMod 19 DA DB) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DB) = 298 ∧
      IsPolyCodeSolution 19 2 1 204 DA DBt ∧
      setFootprint 19 (minkowskiSumMod 19 DA DBt) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DBt) = 298 ∧
      polyBoundXi 19 2 1 144 = 102 ∧ polyBoundXi 19 2 1 204 = 64 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 1 (`Tables/table1_poly_box.tex`), Row 2**: $q=19, m_i=2, n_i=6$. -/
theorem table1_row2 :
    let mv : Fin 2 → ℕ := ![2, 2]; let nv : Fin 2 → ℕ := ![6, 6]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 19 mv 64
    (2 * 19) / (3 * 2) = 6 ∧ IsPolyCodeSolution 19 2 4 36 DA DB ∧
      setFootprint 19 (minkowskiSumMod 19 DA DB) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DB) = 298 ∧
      IsPolyCodeSolution 19 2 4 48 DA DBt ∧
      setFootprint 19 (minkowskiSumMod 19 DA DBt) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DBt) = 298 ∧
      polyBoundXi 19 2 4 36 = 102 ∧ polyBoundXi 19 2 4 48 = 70 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 1 (`Tables/table1_poly_box.tex`), Row 3**: $q=19, m_i=3, n_i=4$. -/
theorem table1_row3 :
    let mv : Fin 2 → ℕ := ![3, 3]; let nv : Fin 2 → ℕ := ![4, 4]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 19 mv 64
    (2 * 19) / (3 * 3) = 4 ∧ IsPolyCodeSolution 19 2 9 16 DA DB ∧
      setFootprint 19 (minkowskiSumMod 19 DA DB) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DB) = 298 ∧
      IsPolyCodeSolution 19 2 9 20 DA DBt ∧
      setFootprint 19 (minkowskiSumMod 19 DA DBt) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DBt) = 298 ∧
      polyBoundXi 19 2 9 16 = 102 ∧ polyBoundXi 19 2 9 20 = 77 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 1 (`Tables/table1_poly_box.tex`), Row 4**: $q=19, m_i=4, n_i=3$. -/
theorem table1_row4 :
    let mv : Fin 2 → ℕ := ![4, 4]; let nv : Fin 2 → ℕ := ![3, 3]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 19 mv 64
    (2 * 19) / (3 * 4) = 3 ∧ IsPolyCodeSolution 19 2 16 9 DA DB ∧
      setFootprint 19 (minkowskiSumMod 19 DA DB) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DB) = 298 ∧
      IsPolyCodeSolution 19 2 16 11 DA DBt ∧
      setFootprint 19 (minkowskiSumMod 19 DA DBt) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DBt) = 298 ∧
      polyBoundXi 19 2 16 9 = 102 ∧ polyBoundXi 19 2 16 11 = 80 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 1 (`Tables/table1_poly_box.tex`), Row 5**: $q=19, m_i=5, n_i=2$. -/
theorem table1_row5 :
    let mv : Fin 2 → ℕ := ![5, 5]; let nv : Fin 2 → ℕ := ![2, 2]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 19 mv 100
    (2 * 19) / (3 * 5) = 2 ∧ IsPolyCodeSolution 19 2 25 4 DA DB ∧
      setFootprint 19 (minkowskiSumMod 19 DA DB) = 100 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DB) = 262 ∧
      IsPolyCodeSolution 19 2 25 4 DA DBt ∧
      setFootprint 19 (minkowskiSumMod 19 DA DBt) = 100 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DBt) = 262 ∧
      polyBoundXi 19 2 25 4 = 143 ∧ polyBoundXi 19 2 25 4 = 143 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 1 (`Tables/table1_poly_box.tex`), Row 6**: $q=19, m_i=6, n_i=2$. -/
theorem table1_row6 :
    let mv : Fin 2 → ℕ := ![6, 6]; let nv : Fin 2 → ℕ := ![2, 2]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 19 mv 64
    (2 * 19) / (3 * 6) = 2 ∧ IsPolyCodeSolution 19 2 36 4 DA DB ∧
      setFootprint 19 (minkowskiSumMod 19 DA DB) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DB) = 298 ∧
      IsPolyCodeSolution 19 2 36 4 DA DBt ∧
      setFootprint 19 (minkowskiSumMod 19 DA DBt) = 64 ∧
      recoveryThreshold 19 2 (minkowskiSumMod 19 DA DBt) = 298 ∧
      polyBoundXi 19 2 36 4 = 102 ∧ polyBoundXi 19 2 36 4 = 102 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 2 (`Tables/table2_poly_box.tex`), Row 1**: $q=25, m_i=1, n_i=16$. -/
theorem table2_row1 :
    let mv : Fin 2 → ℕ := ![1, 1]; let nv : Fin 2 → ℕ := ![16, 16]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 25 mv 100
    (2 * 25) / (3 * 1) = 16 ∧ IsPolyCodeSolution 25 2 1 256 DA DB ∧
      setFootprint 25 (minkowskiSumMod 25 DA DB) = 100 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DB) = 526 ∧
      IsPolyCodeSolution 25 2 1 364 DA DBt ∧
      setFootprint 25 (minkowskiSumMod 25 DA DBt) = 100 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DBt) = 526 ∧
      polyBoundXi 25 2 1 256 = 168 ∧ polyBoundXi 25 2 1 364 = 100 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 2 (`Tables/table2_poly_box.tex`), Row 2**: $q=25, m_i=2, n_i=8$. -/
theorem table2_row2 :
    let mv : Fin 2 → ℕ := ![2, 2]; let nv : Fin 2 → ℕ := ![8, 8]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 25 mv 100
    (2 * 25) / (3 * 2) = 8 ∧ IsPolyCodeSolution 25 2 4 64 DA DB ∧
      setFootprint 25 (minkowskiSumMod 25 DA DB) = 100 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DB) = 526 ∧
      IsPolyCodeSolution 25 2 4 84 DA DBt ∧
      setFootprint 25 (minkowskiSumMod 25 DA DBt) = 100 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DBt) = 526 ∧
      polyBoundXi 25 2 4 64 = 168 ∧ polyBoundXi 25 2 4 84 = 115 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 2 (`Tables/table2_poly_box.tex`), Row 3**: $q=25, m_i=3, n_i=5$. -/
theorem table2_row3 :
    let mv : Fin 2 → ℕ := ![3, 3]; let nv : Fin 2 → ℕ := ![5, 5]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 25 mv 121
    (2 * 25) / (3 * 3) = 5 ∧ IsPolyCodeSolution 25 2 9 25 DA DB ∧
      setFootprint 25 (minkowskiSumMod 25 DA DB) = 121 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DB) = 505 ∧
      IsPolyCodeSolution 25 2 9 31 DA DBt ∧
      setFootprint 25 (minkowskiSumMod 25 DA DBt) = 121 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DBt) = 505 ∧
      polyBoundXi 25 2 9 25 = 192 ∧ polyBoundXi 25 2 9 31 = 152 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 2 (`Tables/table2_poly_box.tex`), Row 4**: $q=25, m_i=4, n_i=4$. -/
theorem table2_row4 :
    let mv : Fin 2 → ℕ := ![4, 4]; let nv : Fin 2 → ℕ := ![4, 4]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 25 mv 100
    (2 * 25) / (3 * 4) = 4 ∧ IsPolyCodeSolution 25 2 16 16 DA DB ∧
      setFootprint 25 (minkowskiSumMod 25 DA DB) = 100 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DB) = 526 ∧
      IsPolyCodeSolution 25 2 16 20 DA DBt ∧
      setFootprint 25 (minkowskiSumMod 25 DA DBt) = 100 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DBt) = 526 ∧
      polyBoundXi 25 2 16 16 = 168 ∧ polyBoundXi 25 2 16 20 = 126 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 2 (`Tables/table2_poly_box.tex`), Row 5**: $q=25, m_i=5, n_i=3$. -/
theorem table2_row5 :
    let mv : Fin 2 → ℕ := ![5, 5]; let nv : Fin 2 → ℕ := ![3, 3]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 25 mv 121
    (2 * 25) / (3 * 5) = 3 ∧ IsPolyCodeSolution 25 2 25 9 DA DB ∧
      setFootprint 25 (minkowskiSumMod 25 DA DB) = 121 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DB) = 505 ∧
      IsPolyCodeSolution 25 2 25 11 DA DBt ∧
      setFootprint 25 (minkowskiSumMod 25 DA DBt) = 121 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DBt) = 505 ∧
      polyBoundXi 25 2 25 9 = 192 ∧ polyBoundXi 25 2 25 11 = 154 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 2 (`Tables/table2_poly_box.tex`), Row 6**: $q=25, m_i=6, n_i=2$. -/
theorem table2_row6 :
    let mv : Fin 2 → ℕ := ![6, 6]; let nv : Fin 2 → ℕ := ![2, 2]
    let DA := boxPolyDA mv; let DB := boxPolyDB mv nv; let DBt := betterBoxDB 25 mv 196
    (2 * 25) / (3 * 6) = 2 ∧ IsPolyCodeSolution 25 2 36 4 DA DB ∧
      setFootprint 25 (minkowskiSumMod 25 DA DB) = 196 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DB) = 430 ∧
      IsPolyCodeSolution 25 2 36 4 DA DBt ∧
      setFootprint 25 (minkowskiSumMod 25 DA DBt) = 196 ∧
      recoveryThreshold 25 2 (minkowskiSumMod 25 DA DBt) = 430 ∧
      polyBoundXi 25 2 36 4 = 270 ∧ polyBoundXi 25 2 36 4 = 270 :=
  polyBoxTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Part 3. Tables 3 and 4 ($q = 2$ Separation of Variables, Reed–Muller Case) -/

private lemma setFootprint_hyperbolicSet_two_pow {m' α : ℕ} (hα : α ≤ m') :
    (hyperbolicSet 2 (2 ^ α) m').Nonempty ∧
      setFootprint 2 (hyperbolicSet 2 (2 ^ α) m') = 2 ^ α := by
  let a₀ : Fin m' → ℕ := fun i ↦ if i.val < m' - α then 1 else 0
  have ha₀_red : a₀ ∈ TauCeti.reducedExponents 2 m' :=
    TauCeti.mem_reducedExponents_iff.mpr fun i ↦ by dsimp [a₀]; split_ifs <;> decide
  have hwt : expWeight a₀ = m' - α := by
    rw [expWeight_def]
    have hfilt : (Finset.univ.filter (fun i : Fin m' ↦ a₀ i ≠ 0)) =
        Finset.univ.filter (fun i : Fin m' ↦ i.val < m' - α) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a₀]
      split_ifs <;> simp <;> omega
    rw [hfilt]
    refine (Finset.card_bij (fun (i : Fin m') _ ↦ i.val) ?_ ?_ ?_).trans
      (Finset.card_range (m' - α))
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro k hk; have hk' := Finset.mem_range.mp hk
      exact ⟨⟨k, hk'.trans_le (Nat.sub_le m' α)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩,
        rfl⟩
  have hfp_a₀ : pointFootprint 2 a₀ = 2 ^ α := by
    rw [pointFootprint_two_eq ha₀_red, hwt, Nat.sub_sub_self hα]
  have ha₀_mem : a₀ ∈ hyperbolicSet 2 (2 ^ α) m' :=
    mem_hyperbolicSet_iff.mpr ⟨ha₀_red, by rw [hfp_a₀]⟩
  have hne : (hyperbolicSet 2 (2 ^ α) m').Nonempty := ⟨a₀, ha₀_mem⟩
  refine ⟨hne, le_antisymm
    ((setFootprint_le_pointFootprint (q := 2) ha₀_mem).trans_eq hfp_a₀)
    ((le_setFootprint_iff hne).mpr fun _ ha ↦ (mem_hyperbolicSet_iff.mp ha).2)⟩

private lemma varSepTwoTableRowSpec {m' n' α m FB xi r k1 : ℕ} (hα : α ≤ m') (hn' : m' = n')
    (hm_eq : ∑ i ∈ Finset.range (m' - α + 1), m'.choose i = m) (hm_pos : 1 ≤ m)
    (hFB_eq : (2 ^ α) * (2 ^ α) = FB) (hk_eq : 2 ^ (m' + n') - FB + 1 = k1)
    (hr_le : r ≤ m' + n')
    (hxi_eq : 2 ^ (m' + n' - r) = xi)
    (hxi_le : m * m ≤ ∑ i ∈ Finset.range (r + 1), (m' + n').choose i)
    (hxi_gt : ∑ i ∈ Finset.range r, (m' + n').choose i < m * m) :
    let F := 2 ^ α
    let DA := varSepDA 2 m' n' F
    let DB := varSepDB 2 m' n' F
    IsPolyCodeSolution 2 (m' + n') m m DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = FB ∧
      recoveryThreshold 2 (m' + n') (minkowskiSumMod 2 DA DB) = k1 ∧
      polyBoundXi 2 (m' + n') m m = xi := by
  intro F DA DB
  have hcard_A : #(hyperbolicSet 2 F m') = m := by
    rw [← hm_eq]
    simpa [F, Nat.clog_pow _ _ one_lt_two] using
      card_hyperbolicSet_two_field (Nat.pow_le_pow_right (by decide) hα)
  have hcard_B : #(hyperbolicSet 2 F n') = m := by subst hn'; exact hcard_A
  have hsol : IsPolyCodeSolution 2 (m' + n') m m DA DB := by
    have h := varSep_isPolyCodeSolution (q := 2) (m' := m') (n' := n') (FA := F) (FB := F)
      (by decide)
    rwa [hcard_A, hcard_B] at h
  obtain ⟨hneA, hfpA⟩ := setFootprint_hyperbolicSet_two_pow hα
  have hαB : α ≤ n' := hn' ▸ hα
  obtain ⟨hneB, hfpB⟩ := setFootprint_hyperbolicSet_two_pow hαB
  have hfp : setFootprint 2 (minkowskiSumMod 2 DA DB) = FB := by
    rw [varSep_minkowskiSumMod_eq, varSep_setFootprint_eq_mul hneA hneB, hfpA, hfpB, hFB_eq]
  have hrt : recoveryThreshold 2 (m' + n') (minkowskiSumMod 2 DA DB) = k1 := by
    rw [recoveryThreshold_def, hfp, hk_eq]
  have hxi : polyBoundXi 2 (m' + n') m m = xi := by
    rw [← hxi_eq]
    exact polyBoundXi_two_eq_pow_of_bounds hr_le (Nat.mul_pos hm_pos hm_pos) hxi_le (Or.inr hxi_gt)
  exact ⟨hsol, hfp, hrt, hxi⟩

/-- **Table 3 (`Tables/table3_poly_varsep.tex`), Row 1**: $q=2, \ell=10, F=2, m=31$. -/
theorem table3_row1 :
    let DA := varSepDA 2 5 5 2; let DB := varSepDB 2 5 5 2
    IsPolyCodeSolution 2 (5 + 5) 31 31 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 4 ∧
      recoveryThreshold 2 (5 + 5) (minkowskiSumMod 2 DA DB) = 1021 ∧
      polyBoundXi 2 (5 + 5) 31 31 = 8 :=
  varSepTwoTableRowSpec (α := 1) (r := 7) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 3 (`Tables/table3_poly_varsep.tex`), Row 2**: $q=2, \ell=10, F=4, m=26$. -/
theorem table3_row2 :
    let DA := varSepDA 2 5 5 4; let DB := varSepDB 2 5 5 4
    IsPolyCodeSolution 2 (5 + 5) 26 26 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 16 ∧
      recoveryThreshold 2 (5 + 5) (minkowskiSumMod 2 DA DB) = 1009 ∧
      polyBoundXi 2 (5 + 5) 26 26 = 16 :=
  varSepTwoTableRowSpec (α := 2) (r := 6) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 3 (`Tables/table3_poly_varsep.tex`), Row 3**: $q=2, \ell=10, F=8, m=16$. -/
theorem table3_row3 :
    let DA := varSepDA 2 5 5 8; let DB := varSepDB 2 5 5 8
    IsPolyCodeSolution 2 (5 + 5) 16 16 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 64 ∧
      recoveryThreshold 2 (5 + 5) (minkowskiSumMod 2 DA DB) = 961 ∧
      polyBoundXi 2 (5 + 5) 16 16 = 64 :=
  varSepTwoTableRowSpec (α := 3) (r := 4) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 3 (`Tables/table3_poly_varsep.tex`), Row 4**: $q=2, \ell=10, F=16, m=6$. -/
theorem table3_row4 :
    let DA := varSepDA 2 5 5 16; let DB := varSepDB 2 5 5 16
    IsPolyCodeSolution 2 (5 + 5) 6 6 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 256 ∧
      recoveryThreshold 2 (5 + 5) (minkowskiSumMod 2 DA DB) = 769 ∧
      polyBoundXi 2 (5 + 5) 6 6 = 256 :=
  varSepTwoTableRowSpec (α := 4) (r := 2) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 4 (`Tables/table4_poly_varsep.tex`), Row 1**: $q=2, \ell=20, F=2, m=1023$. -/
theorem table4_row1 :
    let DA := varSepDA 2 10 10 2; let DB := varSepDB 2 10 10 2
    IsPolyCodeSolution 2 (10 + 10) 1023 1023 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 4 ∧
      recoveryThreshold 2 (10 + 10) (minkowskiSumMod 2 DA DB) = 1048573 ∧
      polyBoundXi 2 (10 + 10) 1023 1023 = 16 :=
  varSepTwoTableRowSpec (α := 1) (r := 16) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 4 (`Tables/table4_poly_varsep.tex`), Row 2**: $q=2, \ell=20, F=4, m=1013$. -/
theorem table4_row2 :
    let DA := varSepDA 2 10 10 4; let DB := varSepDB 2 10 10 4
    IsPolyCodeSolution 2 (10 + 10) 1013 1013 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 16 ∧
      recoveryThreshold 2 (10 + 10) (minkowskiSumMod 2 DA DB) = 1048561 ∧
      polyBoundXi 2 (10 + 10) 1013 1013 = 64 :=
  varSepTwoTableRowSpec (α := 2) (r := 14) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 4 (`Tables/table4_poly_varsep.tex`), Row 3**: $q=2, \ell=20, F=8, m=968$. -/
theorem table4_row3 :
    let DA := varSepDA 2 10 10 8; let DB := varSepDB 2 10 10 8
    IsPolyCodeSolution 2 (10 + 10) 968 968 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 64 ∧
      recoveryThreshold 2 (10 + 10) (minkowskiSumMod 2 DA DB) = 1048513 ∧
      polyBoundXi 2 (10 + 10) 968 968 = 128 :=
  varSepTwoTableRowSpec (α := 3) (r := 13) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 4 (`Tables/table4_poly_varsep.tex`), Row 4**: $q=2, \ell=20, F=16, m=848$. -/
theorem table4_row4 :
    let DA := varSepDA 2 10 10 16; let DB := varSepDB 2 10 10 16
    IsPolyCodeSolution 2 (10 + 10) 848 848 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 256 ∧
      recoveryThreshold 2 (10 + 10) (minkowskiSumMod 2 DA DB) = 1048321 ∧
      polyBoundXi 2 (10 + 10) 848 848 = 512 :=
  varSepTwoTableRowSpec (α := 4) (r := 11) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 4 (`Tables/table4_poly_varsep.tex`), Row 5**: $q=2, \ell=20, F=32, m=638$. -/
theorem table4_row5 :
    let DA := varSepDA 2 10 10 32; let DB := varSepDB 2 10 10 32
    IsPolyCodeSolution 2 (10 + 10) 638 638 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 1024 ∧
      recoveryThreshold 2 (10 + 10) (minkowskiSumMod 2 DA DB) = 1047553 ∧
      polyBoundXi 2 (10 + 10) 638 638 = 2048 :=
  varSepTwoTableRowSpec (α := 5) (r := 9) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 4 (`Tables/table4_poly_varsep.tex`), Row 6**: $q=2, \ell=20, F=64, m=386$. -/
theorem table4_row6 :
    let DA := varSepDA 2 10 10 64; let DB := varSepDB 2 10 10 64
    IsPolyCodeSolution 2 (10 + 10) 386 386 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 4096 ∧
      recoveryThreshold 2 (10 + 10) (minkowskiSumMod 2 DA DB) = 1044481 ∧
      polyBoundXi 2 (10 + 10) 386 386 = 4096 :=
  varSepTwoTableRowSpec (α := 6) (r := 8) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 4 (`Tables/table4_poly_varsep.tex`), Row 7**: $q=2, \ell=20, F=128, m=176$. -/
theorem table4_row7 :
    let DA := varSepDA 2 10 10 128; let DB := varSepDB 2 10 10 128
    IsPolyCodeSolution 2 (10 + 10) 176 176 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 16384 ∧
      recoveryThreshold 2 (10 + 10) (minkowskiSumMod 2 DA DB) = 1032193 ∧
      polyBoundXi 2 (10 + 10) 176 176 = 16384 :=
  varSepTwoTableRowSpec (α := 7) (r := 6) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 4 (`Tables/table4_poly_varsep.tex`), Row 8**: $q=2, \ell=20, F=256, m=56$. -/
theorem table4_row8 :
    let DA := varSepDA 2 10 10 256; let DB := varSepDB 2 10 10 256
    IsPolyCodeSolution 2 (10 + 10) 56 56 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 65536 ∧
      recoveryThreshold 2 (10 + 10) (minkowskiSumMod 2 DA DB) = 983041 ∧
      polyBoundXi 2 (10 + 10) 56 56 = 65536 :=
  varSepTwoTableRowSpec (α := 8) (r := 4) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Table 4 (`Tables/table4_poly_varsep.tex`), Row 9**: $q=2, \ell=20, F=512, m=11$. -/
theorem table4_row9 :
    let DA := varSepDA 2 10 10 512; let DB := varSepDB 2 10 10 512
    IsPolyCodeSolution 2 (10 + 10) 11 11 DA DB ∧
      setFootprint 2 (minkowskiSumMod 2 DA DB) = 262144 ∧
      recoveryThreshold 2 (10 + 10) (minkowskiSumMod 2 DA DB) = 786433 ∧
      polyBoundXi 2 (10 + 10) 11 11 = 262144 :=
  varSepTwoTableRowSpec (α := 9) (r := 2) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Part 4. Tables 5 and 6 ($q = 64, 128$ Separation of Variables, $\ell = 2$) -/

private lemma setFootprint_hyperbolicSet_one {q F : ℕ} (hF : 1 ≤ F) (hFq : F ≤ q) :
    (hyperbolicSet q F 1).Nonempty ∧ setFootprint q (hyperbolicSet q F 1) = F := by
  let a₀ : Fin 1 → ℕ := ![q - F]
  have ha₀_red : a₀ ∈ TauCeti.reducedExponents q 1 :=
    TauCeti.mem_reducedExponents_iff.mpr fun i ↦ by rw [Fin.eq_zero i]; change q - F < q; omega
  have ha₀_fp : pointFootprint q a₀ = F := by
    rw [pointFootprint_def, Fin.prod_univ_one]; change q - (q - F) = F; omega
  have ha₀_mem : a₀ ∈ hyperbolicSet q F 1 := mem_hyperbolicSet_iff.mpr ⟨ha₀_red, by omega⟩
  have hne : (hyperbolicSet q F 1).Nonempty := ⟨a₀, ha₀_mem⟩
  refine ⟨hne, le_antisymm
    ((setFootprint_le_pointFootprint ha₀_mem).trans_eq ha₀_fp)
    ((le_setFootprint_iff hne).mpr fun _ ha ↦ (mem_hyperbolicSet_iff.mp ha).2)⟩

private lemma sum_Icc_one_128 (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 128, f i =
      (∑ i ∈ Finset.Icc 1 64, f i) + ∑ i ∈ Finset.Icc 1 64, f (i + 64) := by
  have hdisj : Disjoint (Finset.Icc 1 64) (Finset.Icc 65 128) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have hunion : Finset.Icc 1 128 = Finset.Icc 1 64 ∪ Finset.Icc 65 128 := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]
  refine congrArg _ (Finset.sum_bij (fun x _ ↦ x - 64) ?_ ?_ ?_ ?_)
  · intro x hx; have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have := (Finset.mem_Icc.mp hx₁).1; have := (Finset.mem_Icc.mp hx₂).1; omega
  · intro y hy; have := Finset.mem_Icc.mp hy
    exact ⟨y + 64, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro x hx; have := (Finset.mem_Icc.mp hx).1; congr 1; omega

private lemma varSepOneTableRowSpec {q F m FB xi k1 : ℕ} (hq : 1 ≤ q) (hF : 1 ≤ F) (hFq : F ≤ q)
    (hm_eq : q + 1 - F = m) (hFB_eq : F * F = FB) (hk_eq : q ^ 2 - FB + 1 = k1)
    (hxi_pos : 1 ≤ xi) (hxi_le : xi ≤ q ^ 2)
    (hxi_lo : m * m ≤ ∑ i ∈ Finset.Icc 1 q, (q + 1 - (xi + i - 1) / i))
    (hxi_hi : ∑ i ∈ Finset.Icc 1 q, (q + 1 - (xi + 1 + i - 1) / i) < m * m) :
    let DA := varSepDA q 1 1 F
    let DB := varSepDB q 1 1 F
    IsPolyCodeSolution q (1 + 1) m m DA DB ∧
      setFootprint q (minkowskiSumMod q DA DB) = FB ∧
      recoveryThreshold q (1 + 1) (minkowskiSumMod q DA DB) = k1 ∧
      polyBoundXi q 2 m m = xi := by
  intro DA DB
  have hcard : #(hyperbolicSet q F 1) = m := by
    rw [card_hyperbolicSet_one_nat hF, hm_eq]
  have hsol : IsPolyCodeSolution q (1 + 1) m m DA DB := by
    have h := varSep_isPolyCodeSolution (q := q) (m' := 1) (n' := 1) (FA := F) (FB := F) hq
    rwa [hcard] at h
  obtain ⟨hne, hfp_hyp⟩ := setFootprint_hyperbolicSet_one hF hFq
  have hfp : setFootprint q (minkowskiSumMod q DA DB) = FB := by
    rw [varSep_minkowskiSumMod_eq, varSep_setFootprint_eq_mul hne hne, hfp_hyp, hFB_eq]
  have hrt : recoveryThreshold q (1 + 1) (minkowskiSumMod q DA DB) = k1 := by
    rw [recoveryThreshold_def, hfp, hk_eq]
  have hxi : polyBoundXi q 2 m m = xi :=
    polyBoundXi_eq_of_card hxi_le (card_hyperbolicSet_two_le hq hxi_pos hxi_lo)
      (card_hyperbolicSet_two_lt hq (by omega) hxi_hi)
  exact ⟨hsol, hfp, hrt, hxi⟩

private lemma varSep128TableRowSpec {F m FB xi k1 : ℕ} (hF : 1 ≤ F) (hFq : F ≤ 128)
    (hm_eq : 128 + 1 - F = m) (hFB_eq : F * F = FB) (hk_eq : 128 ^ 2 - FB + 1 = k1)
    (hxi_pos : 1 ≤ xi) (hxi_le : xi ≤ 128 ^ 2)
    (hxi_lo : m * m ≤ (∑ i ∈ Finset.Icc 1 64, (128 + 1 - (xi + i - 1) / i)) +
      ∑ i ∈ Finset.Icc 1 64, (128 + 1 - (xi + (i + 64) - 1) / (i + 64)))
    (hxi_hi : (∑ i ∈ Finset.Icc 1 64, (128 + 1 - (xi + 1 + i - 1) / i)) +
      (∑ i ∈ Finset.Icc 1 64, (128 + 1 - (xi + 1 + (i + 64) - 1) / (i + 64))) < m * m) :
    let DA := varSepDA 128 1 1 F
    let DB := varSepDB 128 1 1 F
    IsPolyCodeSolution 128 (1 + 1) m m DA DB ∧
      setFootprint 128 (minkowskiSumMod 128 DA DB) = FB ∧
      recoveryThreshold 128 (1 + 1) (minkowskiSumMod 128 DA DB) = k1 ∧
      polyBoundXi 128 2 m m = xi :=
  varSepOneTableRowSpec (by decide) hF hFq hm_eq hFB_eq hk_eq hxi_pos hxi_le
    (by rw [sum_Icc_one_128]; exact hxi_lo) (by rw [sum_Icc_one_128]; exact hxi_hi)

/-- **Table 5 (`Tables/table5_poly_varsep.tex`), Row 1**: $q=64, \ell=2, F=2, m=63$. -/
theorem table5_row1 :
    let DA := varSepDA 64 1 1 2; let DB := varSepDB 64 1 1 2
    IsPolyCodeSolution 64 2 63 63 DA DB ∧
      setFootprint 64 (minkowskiSumMod 64 DA DB) = 4 ∧
      recoveryThreshold 64 2 (minkowskiSumMod 64 DA DB) = 4093 ∧
      polyBoundXi 64 2 63 63 = 35 :=
  varSepOneTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 5 (`Tables/table5_poly_varsep.tex`), Row 2**: $q=64, \ell=2, F=4, m=61$. -/
theorem table5_row2 :
    let DA := varSepDA 64 1 1 4; let DB := varSepDB 64 1 1 4
    IsPolyCodeSolution 64 2 61 61 DA DB ∧
      setFootprint 64 (minkowskiSumMod 64 DA DB) = 16 ∧
      recoveryThreshold 64 2 (minkowskiSumMod 64 DA DB) = 4081 ∧
      polyBoundXi 64 2 61 61 = 92 :=
  varSepOneTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 5 (`Tables/table5_poly_varsep.tex`), Row 3**: $q=64, \ell=2, F=8, m=57$. -/
theorem table5_row3 :
    let DA := varSepDA 64 1 1 8; let DB := varSepDB 64 1 1 8
    IsPolyCodeSolution 64 2 57 57 DA DB ∧
      setFootprint 64 (minkowskiSumMod 64 DA DB) = 64 ∧
      recoveryThreshold 64 2 (minkowskiSumMod 64 DA DB) = 4033 ∧
      polyBoundXi 64 2 57 57 = 236 :=
  varSepOneTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 5 (`Tables/table5_poly_varsep.tex`), Row 4**: $q=64, \ell=2, F=16, m=49$. -/
theorem table5_row4 :
    let DA := varSepDA 64 1 1 16; let DB := varSepDB 64 1 1 16
    IsPolyCodeSolution 64 2 49 49 DA DB ∧
      setFootprint 64 (minkowskiSumMod 64 DA DB) = 256 ∧
      recoveryThreshold 64 2 (minkowskiSumMod 64 DA DB) = 3841 ∧
      polyBoundXi 64 2 49 49 = 600 :=
  varSepOneTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 5 (`Tables/table5_poly_varsep.tex`), Row 5**: $q=64, \ell=2, F=32, m=33$. -/
theorem table5_row5 :
    let DA := varSepDA 64 1 1 32; let DB := varSepDB 64 1 1 32
    IsPolyCodeSolution 64 2 33 33 DA DB ∧
      setFootprint 64 (minkowskiSumMod 64 DA DB) = 1024 ∧
      recoveryThreshold 64 2 (minkowskiSumMod 64 DA DB) = 3073 ∧
      polyBoundXi 64 2 33 33 = 1540 :=
  varSepOneTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 6 (`Tables/table6_poly_varsep.tex`), Row 1**: $q=128, \ell=2, F=2, m=127$. -/
theorem table6_row1 :
    let DA := varSepDA 128 1 1 2; let DB := varSepDB 128 1 1 2
    IsPolyCodeSolution 128 2 127 127 DA DB ∧
      setFootprint 128 (minkowskiSumMod 128 DA DB) = 4 ∧
      recoveryThreshold 128 2 (minkowskiSumMod 128 DA DB) = 16381 ∧
      polyBoundXi 128 2 127 127 = 60 :=
  varSep128TableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 6 (`Tables/table6_poly_varsep.tex`), Row 2**: $q=128, \ell=2, F=4, m=125$. -/
theorem table6_row2 :
    let DA := varSepDA 128 1 1 4; let DB := varSepDB 128 1 1 4
    IsPolyCodeSolution 128 2 125 125 DA DB ∧
      setFootprint 128 (minkowskiSumMod 128 DA DB) = 16 ∧
      recoveryThreshold 128 2 (minkowskiSumMod 128 DA DB) = 16369 ∧
      polyBoundXi 128 2 125 125 = 156 :=
  varSep128TableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 6 (`Tables/table6_poly_varsep.tex`), Row 3**: $q=128, \ell=2, F=8, m=121$. -/
theorem table6_row3 :
    let DA := varSepDA 128 1 1 8; let DB := varSepDB 128 1 1 8
    IsPolyCodeSolution 128 2 121 121 DA DB ∧
      setFootprint 128 (minkowskiSumMod 128 DA DB) = 64 ∧
      recoveryThreshold 128 2 (minkowskiSumMod 128 DA DB) = 16321 ∧
      polyBoundXi 128 2 121 121 = 396 :=
  varSep128TableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 6 (`Tables/table6_poly_varsep.tex`), Row 4**: $q=128, \ell=2, F=16, m=113$. -/
theorem table6_row4 :
    let DA := varSepDA 128 1 1 16; let DB := varSepDB 128 1 1 16
    IsPolyCodeSolution 128 2 113 113 DA DB ∧
      setFootprint 128 (minkowskiSumMod 128 DA DB) = 256 ∧
      recoveryThreshold 128 2 (minkowskiSumMod 128 DA DB) = 16129 ∧
      polyBoundXi 128 2 113 113 = 980 :=
  varSep128TableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 6 (`Tables/table6_poly_varsep.tex`), Row 5**: $q=128, \ell=2, F=32, m=97$. -/
theorem table6_row5 :
    let DA := varSepDA 128 1 1 32; let DB := varSepDB 128 1 1 32
    IsPolyCodeSolution 128 2 97 97 DA DB ∧
      setFootprint 128 (minkowskiSumMod 128 DA DB) = 1024 ∧
      recoveryThreshold 128 2 (minkowskiSumMod 128 DA DB) = 15361 ∧
      polyBoundXi 128 2 97 97 = 2440 :=
  varSep128TableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Table 6 (`Tables/table6_poly_varsep.tex`), Row 6**: $q=128, \ell=2, F=64, m=65$. -/
theorem table6_row6 :
    let DA := varSepDA 128 1 1 64; let DB := varSepDB 128 1 1 64
    IsPolyCodeSolution 128 2 65 65 DA DB ∧
      setFootprint 128 (minkowskiSumMod 128 DA DB) = 4096 ∧
      recoveryThreshold 128 2 (minkowskiSumMod 128 DA DB) = 12289 ∧
      polyBoundXi 128 2 65 65 = 6215 :=
  varSep128TableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-! ### Part 5. Tables 7 and 8 (Half-Hyperbolic Matdot Codes and Non-Maximality Witnesses) -/

private def halfHypThreeSum (q F d0 d1 d2 : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (d2 + 1),
    let F1 := (F + (q - 2 * a) - 1) / (q - 2 * a)
    let G1 := (F + (q - 2 * d2 + 2 * a) - 1) / (q - 2 * d2 + 2 * a)
    ∑ b ∈ Finset.range (d1 + 1),
      let F2 := (F1 + (q - 2 * b) - 1) / (q - 2 * b)
      let G2 := (G1 + (q - 2 * d1 + 2 * b) - 1) / (q - 2 * d1 + 2 * b)
      if q < F2 then 0
      else min d0 ((q - F2) / 2) + 1 -
        (if G2 + 2 * d0 ≤ q then 0 else (G2 + 2 * d0 - q + 1) / 2)

private lemma matdotThreeTableRowSpec {q F d0 d1 d2 m k1 : ℕ} (hq : 1 ≤ q)
    (hm_pos : 1 ≤ m) (hd0 : 2 * d0 < q) (hd1 : 2 * d1 < q) (hd2 : 2 * d2 < q)
    (hsum : halfHypThreeSum q F d0 d1 d2 = m) (hk_eq : q ^ 3 - F + 1 = k1) :
    let d : Fin 3 → ℕ := ![d0, d1, d2]
    let D := halfHyperbolicSet q F d
    #D = m ∧ IsMatdotSolution q 3 m D D d ∧
      F ≤ setFootprint q (minkowskiSumMod q D D) ∧
      recoveryThreshold q 3 (minkowskiSumMod q D D) ≤ k1 := by
  intro d D
  have hd : ∀ i : Fin 3, 2 * d i < q := fun i ↦ by fin_cases i <;> assumption
  have hd_red : d ∈ TauCeti.reducedExponents q 3 :=
    TauCeti.mem_reducedExponents_iff.mpr fun i ↦ by have := hd i; omega
  have hcard : #D = m := by
    dsimp [D]
    rw [← halfHyperbolicGenSet_self_eq, card_halfHyperbolicGenSet_three hq hd]
    exact hsum
  have hne : D.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hm_pos)
  have hsol : IsMatdotSolution q 3 m D D d := by
    have h := halfHyperbolic_isMatdotSolution (F := F) hd_red
    dsimp only at h
    rwa [hcard] at h
  have hfp := halfHyperbolic_setFootprint_ge (F := F) hne
  exact ⟨hcard, hsol, hfp.1, by rw [← hk_eq]; exact hfp.2⟩

/-- **Table 7 (`Tables/table1_matdot.tex`), Row 1**: $q=8, \ell=3, F=1, m=64, k+1=512$. -/
theorem table7_row1 :
    let d : Fin 3 → ℕ := ![3, 3, 3]; let D := halfHyperbolicSet 8 1 d
    #D = 64 ∧ IsMatdotSolution 8 3 64 D D d ∧
      1 ≤ setFootprint 8 (minkowskiSumMod 8 D D) ∧
      recoveryThreshold 8 3 (minkowskiSumMod 8 D D) ≤ 512 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Table 7 (`Tables/table1_matdot.tex`), Row 2**: $q=8, \ell=3, F=9, m=62, k+1=504$. -/
theorem table7_row2 :
    let d : Fin 3 → ℕ := ![3, 3, 3]; let D := halfHyperbolicSet 8 9 d
    #D = 62 ∧ IsMatdotSolution 8 3 62 D D d ∧
      9 ≤ setFootprint 8 (minkowskiSumMod 8 D D) ∧
      recoveryThreshold 8 3 (minkowskiSumMod 8 D D) ≤ 504 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Table 7 (`Tables/table1_matdot.tex`), Row 3**: $q=8, \ell=3, F=17, m=56, k+1=496$. -/
theorem table7_row3 :
    let d : Fin 3 → ℕ := ![3, 3, 3]; let D := halfHyperbolicSet 8 17 d
    #D = 56 ∧ IsMatdotSolution 8 3 56 D D d ∧
      17 ≤ setFootprint 8 (minkowskiSumMod 8 D D) ∧
      recoveryThreshold 8 3 (minkowskiSumMod 8 D D) ≤ 496 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Table 7 (`Tables/table1_matdot.tex`), Row 4**: $q=8, \ell=3, F=25, m=50, k+1=488$. -/
theorem table7_row4 :
    let d : Fin 3 → ℕ := ![3, 3, 3]; let D := halfHyperbolicSet 8 25 d
    #D = 50 ∧ IsMatdotSolution 8 3 50 D D d ∧
      25 ≤ setFootprint 8 (minkowskiSumMod 8 D D) ∧
      recoveryThreshold 8 3 (minkowskiSumMod 8 D D) ≤ 488 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Table 7 (`Tables/table1_matdot.tex`), Row 5**: $q=8, \ell=3, F=33, m=38, k+1=480$. -/
theorem table7_row5 :
    let d : Fin 3 → ℕ := ![3, 3, 3]; let D := halfHyperbolicSet 8 33 d
    #D = 38 ∧ IsMatdotSolution 8 3 38 D D d ∧
      33 ≤ setFootprint 8 (minkowskiSumMod 8 D D) ∧
      recoveryThreshold 8 3 (minkowskiSumMod 8 D D) ≤ 480 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Table 7 (`Tables/table1_matdot.tex`), Row 6**: $q=8, \ell=3, F=41, m=38, k+1=472$. -/
theorem table7_row6 :
    let d : Fin 3 → ℕ := ![3, 3, 3]; let D := halfHyperbolicSet 8 41 d
    #D = 38 ∧ IsMatdotSolution 8 3 38 D D d ∧
      41 ≤ setFootprint 8 (minkowskiSumMod 8 D D) ∧
      recoveryThreshold 8 3 (minkowskiSumMod 8 D D) ≤ 472 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Table 7 (`Tables/table1_matdot.tex`), Row 7**: $q=8, \ell=3, F=49$, $\mathbf{d} = (3, 3, 3)$
gives $m = 26$ (matching the printed table entry). -/
theorem table7_row7 :
    let d : Fin 3 → ℕ := ![3, 3, 3]; let D := halfHyperbolicSet 8 49 d
    #D = 26 ∧ IsMatdotSolution 8 3 26 D D d ∧
      49 ≤ setFootprint 8 (minkowskiSumMod 8 D D) ∧
      recoveryThreshold 8 3 (minkowskiSumMod 8 D D) ≤ 464 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Non-maximality witness for Table 7, Row 7**: at $q=8, F=49$, $\mathbf{d} = (2, 2, 3)$ yields
a valid Construction 5 solution with $m = 30 > 26$. -/
theorem table7_row7_nonmaximal :
    let d : Fin 3 → ℕ := ![2, 2, 3]; let D := halfHyperbolicSet 8 49 d
    #(halfHyperbolicSet 8 49 (![3, 3, 3] : Fin 3 → ℕ)) < #D ∧ #D = 30 ∧
      IsMatdotSolution 8 3 30 D D d ∧ 49 ≤ setFootprint 8 (minkowskiSumMod 8 D D) := by
  have h := matdotThreeTableRowSpec (q := 8) (F := 49) (d0 := 2) (d1 := 2) (d2 := 3) (m := 30)
    (k1 := 464) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨by rw [table7_row7.1, h.1]; decide, h.1, h.2.1, h.2.2.1⟩

/-- **Table 7 (`Tables/table1_matdot.tex`), Row 8**: $q=8, \ell=3, F=57$, $\mathbf{d} = (3, 3, 3)$
gives $m = 26$ (matching the printed table entry). -/
theorem table7_row8 :
    let d : Fin 3 → ℕ := ![3, 3, 3]; let D := halfHyperbolicSet 8 57 d
    #D = 26 ∧ IsMatdotSolution 8 3 26 D D d ∧
      57 ≤ setFootprint 8 (minkowskiSumMod 8 D D) ∧
      recoveryThreshold 8 3 (minkowskiSumMod 8 D D) ≤ 456 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Non-maximality witness for Table 7, Row 8**: at $q=8, F=57$, $\mathbf{d} = (2, 2, 3)$ yields
a valid Construction 5 solution with $m = 30 > 26$. -/
theorem table7_row8_nonmaximal :
    let d : Fin 3 → ℕ := ![2, 2, 3]; let D := halfHyperbolicSet 8 57 d
    #(halfHyperbolicSet 8 57 (![3, 3, 3] : Fin 3 → ℕ)) < #D ∧ #D = 30 ∧
      IsMatdotSolution 8 3 30 D D d ∧ 57 ≤ setFootprint 8 (minkowskiSumMod 8 D D) := by
  have h := matdotThreeTableRowSpec (q := 8) (F := 57) (d0 := 2) (d1 := 2) (d2 := 3) (m := 30)
    (k1 := 456) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨by rw [table7_row8.1, h.1]; decide, h.1, h.2.1, h.2.2.1⟩

/-- **Table 8 (`Tables/table2_matdot.tex`), Row 1**: $q=32, \ell=3, F=1, m=4096, k+1=32768$. -/
theorem table8_row1 :
    let d : Fin 3 → ℕ := ![15, 15, 15]; let D := halfHyperbolicSet 32 1 d
    #D = 4096 ∧ IsMatdotSolution 32 3 4096 D D d ∧
      1 ≤ setFootprint 32 (minkowskiSumMod 32 D D) ∧
      recoveryThreshold 32 3 (minkowskiSumMod 32 D D) ≤ 32768 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Table 8 (`Tables/table2_matdot.tex`), Row 2**: $q=32, \ell=3, F=513, \mathbf{d}=(15,15,15)$
gives $m=3044, k+1=32256$. -/
theorem table8_row2 :
    let d : Fin 3 → ℕ := ![15, 15, 15]; let D := halfHyperbolicSet 32 513 d
    #D = 3044 ∧ IsMatdotSolution 32 3 3044 D D d ∧
      513 ≤ setFootprint 32 (minkowskiSumMod 32 D D) ∧
      recoveryThreshold 32 3 (minkowskiSumMod 32 D D) ≤ 32256 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Non-maximality witness for Table 8, Row 2**: at $q=32, F=513$, $\mathbf{d}=(14, 14, 15)$
gives $m = 3084 > 3044$. -/
theorem table8_row2_nonmaximal :
    let d : Fin 3 → ℕ := ![14, 14, 15]; let D := halfHyperbolicSet 32 513 d
    #(halfHyperbolicSet 32 513 (![15, 15, 15] : Fin 3 → ℕ)) < #D ∧ #D = 3084 ∧
      IsMatdotSolution 32 3 3084 D D d ∧ 513 ≤ setFootprint 32 (minkowskiSumMod 32 D D) := by
  have h := matdotThreeTableRowSpec (q := 32) (F := 513) (d0 := 14) (d1 := 14) (d2 := 15)
    (m := 3084) (k1 := 32256) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by rw [table8_row2.1, h.1]; decide, h.1, h.2.1, h.2.2.1⟩

/-- **Table 8 (`Tables/table2_matdot.tex`), Row 3**: $q=32, \ell=3, F=1025, \mathbf{d}=(15,15,15)$
gives $m=2106, k+1=31744$. -/
theorem table8_row3 :
    let d : Fin 3 → ℕ := ![15, 15, 15]; let D := halfHyperbolicSet 32 1025 d
    #D = 2106 ∧ IsMatdotSolution 32 3 2106 D D d ∧
      1025 ≤ setFootprint 32 (minkowskiSumMod 32 D D) ∧
      recoveryThreshold 32 3 (minkowskiSumMod 32 D D) ≤ 31744 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Non-maximality witness for Table 8, Row 3**: at $q=32, F=1025$, $\mathbf{d}=(14, 14, 14)$
gives $m = 2545 > 2106$. -/
theorem table8_row3_nonmaximal :
    let d : Fin 3 → ℕ := ![14, 14, 14]; let D := halfHyperbolicSet 32 1025 d
    #(halfHyperbolicSet 32 1025 (![15, 15, 15] : Fin 3 → ℕ)) < #D ∧ #D = 2545 ∧
      IsMatdotSolution 32 3 2545 D D d ∧ 1025 ≤ setFootprint 32 (minkowskiSumMod 32 D D) := by
  have h := matdotThreeTableRowSpec (q := 32) (F := 1025) (d0 := 14) (d1 := 14) (d2 := 14)
    (m := 2545) (k1 := 31744) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by rw [table8_row3.1, h.1]; decide, h.1, h.2.1, h.2.2.1⟩

/-- **Table 8 (`Tables/table2_matdot.tex`), Row 4**: $q=32, \ell=3, F=1537, \mathbf{d}=(15,15,15)$
gives $m=1440, k+1=31232$. -/
theorem table8_row4 :
    let d : Fin 3 → ℕ := ![15, 15, 15]; let D := halfHyperbolicSet 32 1537 d
    #D = 1440 ∧ IsMatdotSolution 32 3 1440 D D d ∧
      1537 ≤ setFootprint 32 (minkowskiSumMod 32 D D) ∧
      recoveryThreshold 32 3 (minkowskiSumMod 32 D D) ≤ 31232 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Non-maximality witness for Table 8, Row 4**: at $q=32, F=1537$, $\mathbf{d}=(13, 13, 13)$
gives $m = 2180 > 1440$. -/
theorem table8_row4_nonmaximal :
    let d : Fin 3 → ℕ := ![13, 13, 13]; let D := halfHyperbolicSet 32 1537 d
    #(halfHyperbolicSet 32 1537 (![15, 15, 15] : Fin 3 → ℕ)) < #D ∧ #D = 2180 ∧
      IsMatdotSolution 32 3 2180 D D d ∧ 1537 ≤ setFootprint 32 (minkowskiSumMod 32 D D) := by
  have h := matdotThreeTableRowSpec (q := 32) (F := 1537) (d0 := 13) (d1 := 13) (d2 := 13)
    (m := 2180) (k1 := 31232) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by rw [table8_row4.1, h.1]; decide, h.1, h.2.1, h.2.2.1⟩

/-- **Table 8 (`Tables/table2_matdot.tex`), Row 5**: $q=32, \ell=3, F=2049, \mathbf{d}=(15,15,15)$
gives $m=976, k+1=30720$. -/
theorem table8_row5 :
    let d : Fin 3 → ℕ := ![15, 15, 15]; let D := halfHyperbolicSet 32 2049 d
    #D = 976 ∧ IsMatdotSolution 32 3 976 D D d ∧
      2049 ≤ setFootprint 32 (minkowskiSumMod 32 D D) ∧
      recoveryThreshold 32 3 (minkowskiSumMod 32 D D) ≤ 30720 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Non-maximality witness for Table 8, Row 5**: at $q=32, F=2049$, $\mathbf{d}=(12, 12, 13)$
gives $m = 1872 > 976$. -/
theorem table8_row5_nonmaximal :
    let d : Fin 3 → ℕ := ![12, 12, 13]; let D := halfHyperbolicSet 32 2049 d
    #(halfHyperbolicSet 32 2049 (![15, 15, 15] : Fin 3 → ℕ)) < #D ∧ #D = 1872 ∧
      IsMatdotSolution 32 3 1872 D D d ∧ 2049 ≤ setFootprint 32 (minkowskiSumMod 32 D D) := by
  have h := matdotThreeTableRowSpec (q := 32) (F := 2049) (d0 := 12) (d1 := 12) (d2 := 13)
    (m := 1872) (k1 := 30720) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by rw [table8_row5.1, h.1]; decide, h.1, h.2.1, h.2.2.1⟩

/-- **Table 8 (`Tables/table2_matdot.tex`), Row 6**: $q=32, \ell=3, F=2561, \mathbf{d}=(15,15,15)$
gives $m=622, k+1=30208$. -/
theorem table8_row6 :
    let d : Fin 3 → ℕ := ![15, 15, 15]; let D := halfHyperbolicSet 32 2561 d
    #D = 622 ∧ IsMatdotSolution 32 3 622 D D d ∧
      2561 ≤ setFootprint 32 (minkowskiSumMod 32 D D) ∧
      recoveryThreshold 32 3 (minkowskiSumMod 32 D D) ≤ 30208 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Non-maximality witness for Table 8, Row 6**: at $q=32, F=2561$, $\mathbf{d}=(12, 12, 12)$
gives $m = 1657 > 622$. -/
theorem table8_row6_nonmaximal :
    let d : Fin 3 → ℕ := ![12, 12, 12]; let D := halfHyperbolicSet 32 2561 d
    #(halfHyperbolicSet 32 2561 (![15, 15, 15] : Fin 3 → ℕ)) < #D ∧ #D = 1657 ∧
      IsMatdotSolution 32 3 1657 D D d ∧ 2561 ≤ setFootprint 32 (minkowskiSumMod 32 D D) := by
  have h := matdotThreeTableRowSpec (q := 32) (F := 2561) (d0 := 12) (d1 := 12) (d2 := 12)
    (m := 1657) (k1 := 30208) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by rw [table8_row6.1, h.1]; decide, h.1, h.2.1, h.2.2.1⟩

/-- **Table 8 (`Tables/table2_matdot.tex`), Row 7**: $q=32, \ell=3, F=3073, \mathbf{d}=(15,15,15)$
gives $m=374, k+1=29696$. -/
theorem table8_row7 :
    let d : Fin 3 → ℕ := ![15, 15, 15]; let D := halfHyperbolicSet 32 3073 d
    #D = 374 ∧ IsMatdotSolution 32 3 374 D D d ∧
      3073 ≤ setFootprint 32 (minkowskiSumMod 32 D D) ∧
      recoveryThreshold 32 3 (minkowskiSumMod 32 D D) ≤ 29696 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Non-maximality witness for Table 8, Row 7**: at $q=32, F=3073$, $\mathbf{d}=(11, 11, 12)$
gives $m = 1470 > 374$. -/
theorem table8_row7_nonmaximal :
    let d : Fin 3 → ℕ := ![11, 11, 12]; let D := halfHyperbolicSet 32 3073 d
    #(halfHyperbolicSet 32 3073 (![15, 15, 15] : Fin 3 → ℕ)) < #D ∧ #D = 1470 ∧
      IsMatdotSolution 32 3 1470 D D d ∧ 3073 ≤ setFootprint 32 (minkowskiSumMod 32 D D) := by
  have h := matdotThreeTableRowSpec (q := 32) (F := 3073) (d0 := 11) (d1 := 11) (d2 := 12)
    (m := 1470) (k1 := 29696) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by rw [table8_row7.1, h.1]; decide, h.1, h.2.1, h.2.2.1⟩

/-- **Table 8 (`Tables/table2_matdot.tex`), Row 8**: $q=32, \ell=3, F=3585, \mathbf{d}=(15,15,15)$
gives $m=176, k+1=29184$. -/
theorem table8_row8 :
    let d : Fin 3 → ℕ := ![15, 15, 15]; let D := halfHyperbolicSet 32 3585 d
    #D = 176 ∧ IsMatdotSolution 32 3 176 D D d ∧
      3585 ≤ setFootprint 32 (minkowskiSumMod 32 D D) ∧
      recoveryThreshold 32 3 (minkowskiSumMod 32 D D) ≤ 29184 :=
  matdotThreeTableRowSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **Non-maximality witness for Table 8, Row 8**: at $q=32, F=3585$, $\mathbf{d}=(11, 11, 11)$
gives $m = 1326 > 176$. -/
theorem table8_row8_nonmaximal :
    let d : Fin 3 → ℕ := ![11, 11, 11]; let D := halfHyperbolicSet 32 3585 d
    #(halfHyperbolicSet 32 3585 (![15, 15, 15] : Fin 3 → ℕ)) < #D ∧ #D = 1326 ∧
      IsMatdotSolution 32 3 1326 D D d ∧ 3585 ≤ setFootprint 32 (minkowskiSumMod 32 D D) := by
  have h := matdotThreeTableRowSpec (q := 32) (F := 3585) (d0 := 11) (d1 := 11) (d2 := 11)
    (m := 1326) (k1 := 29184) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by rw [table8_row8.1, h.1]; decide, h.1, h.2.1, h.2.2.1⟩

end Papers.arxiv_2411_19065
