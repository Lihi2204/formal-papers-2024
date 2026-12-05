module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import Papers.arxiv_2406_17344.RecurrenceCharacterization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path and Ray Counterexamples and Infinite Essential Component Witnesses

Finite path counterexample (`ex1PathGraph`), infinite ray counterexamples (`ex2RayGraph`), and
intended-domain joint non-vacuity witness on infinite essential components over `Hyperreal`.

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 5, lines 1146–1284):
  - `\label{ex1}`, `\label{fig::P52}` (Example 5.6, Figure 2): `ex1PathGraph`,
    `isOrderedFieldGraph_ex1PathGraph`, `isConnectedSubset_ex1PathGraph`,
    `capFin_div_vertexWeight_ex1PathGraph`, `greenFin_ex1PathGraph`,
    `isTransientVertex_ex1PathGraph`, `exists_ex1_hyperreal`.
  - `\label{ex2}`, `\label{Fig1inf}` (Example 5.7, Figure 3): `ex2RayGraph`, `ex2Exhaustion`,
    `isOrderedFieldGraph_ex2RayGraph`, `isExhaustion_ex2RayGraph`, `capFin_ex2RayGraph`,
    `capFin_div_vertexWeight_ex2RayGraph`, `isTransientVertex_ex2RayGraph`,
    `greenLim_ex2RayGraph_tau`, `greenLim_ex2RayGraph_tau_sq`, `exists_ex2_hyperreal`.
  - `\label{thm:charGesscomp}`: `exists_infinite_essential_recurrent_and_transient_witness`.

## Formalization Notes

None.
-/

public section
open scoped ENNReal
namespace Papers.arxiv_2406_17344

private theorem isInfinitesimal_hyperreal_epsilon : IsInfinitesimal Hyperreal.epsilon :=
  isInfinitesimal_iff.mpr (ValuationSubring.standardPartHom_eq_zero_iff.mp
    ValuationSubring.standardPartHom_hyperreal_epsilon)

private theorem realTransMat_eq_zero_of_edge_eq_zero {V K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {b : V → V → K} (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    (U : Set V) {x y : V} (hx : x ∈ U) (hb0 : b x y = 0) : realTransMat b U x y = 0 := by
  rw [realTransMat_of_mem hb hlf hx y,
    show (⟨normWeight b x y, normWeight_mem_archimedean hb hlf x y⟩ :
      ValuationSubring.archimedean K) = 0 from Subtype.ext (by simp [normWeight_def, hb0]),
    realPart_zero]

/-! ### Finite path graph counterexample with boundary -/
section Ex1PathGraph

/-- Five-vertex path graph on `Fin 5` with `b(0,1)=(τ^2)⁻¹`, `b(1,2)=τ⁻¹`, `b(2,3)=b(3,4)=1`. -/
noncomputable def ex1PathGraph {K : Type*} [Field K] (τ : K) (i j : Fin 5) : K :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (τ ^ 2)⁻¹
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then τ⁻¹
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
  else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
  else 0

theorem ex1PathGraph_def {K : Type*} [Field K] (τ : K) (i j : Fin 5) :
    ex1PathGraph τ i j =
      (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (τ ^ 2)⁻¹
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then τ⁻¹
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
      else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1 else 0) := by rfl

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem isGraphPath_ex1_interval {τ : K} (hτ : 0 < τ) {U : Set (Fin 5)}
    {x y : Fin 5} (hxy : x.1 ≤ y.1) (hmem : ∀ k : Fin 5, x.1 ≤ k.1 → k.1 ≤ y.1 → k ∈ U) :
    ∃ (n : ℕ) (γ : Fin (n + 1) → Fin 5),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath (ex1PathGraph τ) U γ := by
  let n := y.1 - x.1; let γ : Fin (n + 1) → Fin 5 := fun k ↦ ⟨x.1 + k.1, by omega⟩
  refine ⟨n, γ, by ext; simp [γ], by ext; simp [γ, Fin.last, n]; omega,
    isGraphPath_iff.mpr ⟨fun k ↦ hmem (γ k) (by simp [γ]) (by simp [γ]; omega), fun i ↦ ?_⟩⟩
  rw [graphAdj_iff]
  have hi : (γ i.succ).1 = (γ i.castSucc).1 + 1 := by simp [γ]; omega
  generalize hu : γ i.castSucc = u; generalize hv : γ i.succ = v
  rw [hu, hv] at hi; fin_cases u <;> fin_cases v <;> simp_all [ex1PathGraph_def]

/-- For `0 < τ`, `ex1PathGraph τ` is a connected locally finite weighted graph on `Fin 5`. -/
theorem isOrderedFieldGraph_ex1PathGraph {τ : K} (hτ : 0 < τ) :
    IsOrderedFieldGraph (ex1PathGraph τ) := by
  have hb : IsWeightedGraph (ex1PathGraph τ) := isWeightedGraph_iff.mpr
    ⟨fun i j ↦ by simp only [ex1PathGraph_def]; split_ifs <;> positivity,
     fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ex1PathGraph_def],
     fun i ↦ by fin_cases i <;> simp [ex1PathGraph_def]⟩
  refine isOrderedFieldGraph_iff.mpr ⟨hb, isConnectedGraph_iff.mpr fun x y ↦ ?_,
    isLocallyFiniteGraph_iff.mpr fun _ ↦ Set.toFinite _⟩
  rcases le_total x.1 y.1 with hxy | hyx
  · exact isGraphPath_ex1_interval hτ hxy fun _ _ _ ↦ Set.mem_univ _
  · obtain ⟨n, γ, h0, hlast, hp⟩ :=
      isGraphPath_ex1_interval hτ hyx fun _ _ _ ↦ Set.mem_univ _
    exact ⟨n, fun k ↦ γ k.rev, by simpa using hlast, by simpa using h0, hp.reverse hb⟩

/-- `{0, 1, 2, 3}` is a connected subset of `ex1PathGraph τ` for `0 < τ`. -/
theorem isConnectedSubset_ex1PathGraph {τ : K} (hτ : 0 < τ) :
    IsConnectedSubset (ex1PathGraph τ) ({0, 1, 2, 3} : Set (Fin 5)) := by
  have hb := (isOrderedFieldGraph_ex1PathGraph hτ).isWeighted
  have hmem : ∀ x y : Fin 5, x ∈ ({0, 1, 2, 3} : Set (Fin 5)) →
      y ∈ ({0, 1, 2, 3} : Set (Fin 5)) → ∀ k : Fin 5, x.1 ≤ k.1 → k.1 ≤ y.1 →
      k ∈ ({0, 1, 2, 3} : Set (Fin 5)) := by
    intro x y hx hy k hxk hky; fin_cases x <;> fin_cases y <;> fin_cases k <;> simp_all
  refine isConnectedSubset_iff.mpr fun x hx y hy ↦ ?_
  rcases le_total x.1 y.1 with hxy | hyx
  · exact isGraphPath_ex1_interval hτ hxy (hmem x y hx hy)
  · obtain ⟨n, γ, h0, hlast, hp⟩ := isGraphPath_ex1_interval hτ hyx (hmem y x hy hx)
    exact ⟨n, fun k ↦ γ k.rev, by simpa using hlast, by simpa using h0, hp.reverse hb⟩

/-- Normalized capacity `cap_U(2) / b(2) = τ / (2 + 2 * τ)` for `ex1PathGraph τ` on `{0,1,2,3}`.
-/
theorem capFin_div_vertexWeight_ex1PathGraph {τ : K} (hτ : 0 < τ) :
    capFin (ex1PathGraph τ) ({0, 1, 2, 3} : Set (Fin 5)) 2 /
      vertexWeight (ex1PathGraph τ) 2 = τ / (2 + 2 * τ) := by
  have hg := isOrderedFieldGraph_ex1PathGraph hτ
  let U : Set (Fin 5) := {0, 1, 2, 3}; let v : Fin 5 → K := ![1, 1, 1, (2 : K)⁻¹, 0]
  have hv_sol : IsDirichletSolution (ex1PathGraph τ) U 2 v := by
    refine isDirichletSolution_iff.mpr ⟨fun x hxU hx2 ↦ ?_, rfl, fun x hxU ↦ ?_⟩
    · suffices vertexWeight (ex1PathGraph τ) x * graphLaplacian (ex1PathGraph τ) v x = 0 from
        (mul_eq_zero.mp this).resolve_left (vertexWeight_pos hg x).ne'
      rw [vertexWeight_mul_graphLaplacian hg.isWeighted hg.isLocallyFinite,
        finsum_eq_sum_of_fintype, Fin.sum_univ_five]
      rcases hxU with rfl | rfl | rfl | rfl
      · simp [v, ex1PathGraph_def]
      · simp [v, ex1PathGraph_def]
      · exact (hx2 rfl).elim
      · simp [v, ex1PathGraph_def]; ring
    · fin_cases x <;> simp_all [U, v]
  have hv_eq := eq_dirichletSol_of_isDirichletSolution hg.isWeighted hg.isLocallyFinite
    (Set.toFinite U) (isConnectedSubset_ex1PathGraph hτ) (by simp [U]) hv_sol
  have hcap : capFin (ex1PathGraph τ) U 2 = (2 : K)⁻¹ := by
    rw [capFin_def, ← hv_eq, mul_comm,
      vertexWeight_mul_graphLaplacian hg.isWeighted hg.isLocallyFinite,
      finsum_eq_sum_of_fintype, Fin.sum_univ_five]
    simp [v, ex1PathGraph_def]; ring
  have hbw2 : vertexWeight (ex1PathGraph τ) 2 = τ⁻¹ + 1 := by
    rw [vertexWeight_def, finsum_eq_sum_of_fintype, Fin.sum_univ_five]; simp [ex1PathGraph_def]
  have hden1 : τ⁻¹ + 1 ≠ 0 := (add_pos (inv_pos.mpr hτ) one_pos).ne'
  have hden2 : 2 + 2 * τ ≠ 0 := (by linarith : (0 : K) < 2 + 2 * τ).ne'
  rw [hcap, hbw2]; field_simp [hτ.ne', hden1, hden2]

private theorem isInfinitesimal_of_nonneg_le {a b : K} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb : IsInfinitesimal b) : IsInfinitesimal a :=
  isInfinitesimal_iff.mpr fun n hn ↦ by
    have hbn := isInfinitesimal_iff.mp hb n hn
    rw [abs_of_nonneg ha0]; exact (hab.trans (le_abs_self b)).trans_lt hbn

/-- When `τ` is a positive infinitesimal, `greenFin (ex1PathGraph τ) {0, 1, 2, 3} 2 = ⊤`. -/
theorem greenFin_ex1PathGraph {τ : K} (hτ : 0 < τ) (hinf : IsInfinitesimal τ) :
    greenFin (ex1PathGraph τ) ({0, 1, 2, 3} : Set (Fin 5)) 2 = ⊤ := by
  have hg := isOrderedFieldGraph_ex1PathGraph hτ
  rw [greenFin_eq_top_iff_isInfinitesimal hg.isWeighted hg.isLocallyFinite,
    capFin_div_vertexWeight_ex1PathGraph hτ]
  exact isInfinitesimal_of_nonneg_le (div_nonneg hτ.le (by linarith))
    (div_le_self hτ.le (by linarith)) hinf

/-- For positive infinitesimal `τ`, `2` is transient on `{0, 1, 2, 3}` in `ex1PathGraph τ`. -/
theorem isTransientVertex_ex1PathGraph {τ : K} (hτ : 0 < τ) (hinf : IsInfinitesimal τ) :
    IsTransientVertex (ex1PathGraph τ) ({0, 1, 2, 3} : Set (Fin 5)) 2 := by
  have hg := isOrderedFieldGraph_ex1PathGraph hτ
  let U : Set (Fin 5) := {0, 1, 2, 3}; let π := realTransMat (ex1PathGraph τ) U
  have hπ := isTransitionMatrix_realTransMat hg U
  have h0 : ∀ x ∈ U, ∀ y : Fin 5, ex1PathGraph τ x y = 0 → π x y = 0 := fun x hxU y hb0 ↦
    realTransMat_eq_zero_of_edge_eq_zero hg.isWeighted hg.isLocallyFinite U hxU hb0
  have hbw1 : vertexWeight (ex1PathGraph τ) 1 = (τ ^ 2)⁻¹ + τ⁻¹ := by
    rw [vertexWeight_def, finsum_eq_sum_of_fintype, Fin.sum_univ_five]; simp [ex1PathGraph_def]
  have hbw2 : vertexWeight (ex1PathGraph τ) 2 = τ⁻¹ + 1 := by
    rw [vertexWeight_def, finsum_eq_sum_of_fintype, Fin.sum_univ_five]; simp [ex1PathGraph_def]
  have hπ12 : π 1 2 = 0 := by
    apply realTransMat_eq_zero_of_asympLt (by decide)
    refine (asympLt_iff_div (by simp [ex1PathGraph_def, hτ]) (by rw [hbw1]; positivity)).mpr
      fun q hq ↦ ?_
    have hle : ex1PathGraph τ 1 2 / vertexWeight (ex1PathGraph τ) 1 ≤ τ := by
      rw [hbw1]; simp only [ex1PathGraph_def]; norm_num; rw [div_le_iff₀ (by positivity)]
      have h1 : τ * ((τ ^ 2)⁻¹ + τ⁻¹) = τ⁻¹ + 1 := by field_simp [hτ.ne']
      linarith [inv_pos.mpr hτ]
    have hlt := isInfinitesimal_iff_forall_rat_pos.mp hinf q hq
    rw [abs_of_pos hτ] at hlt; exact hle.trans_lt hlt
  have hπ23 : π 2 3 = 0 := by
    apply realTransMat_eq_zero_of_asympLt (by decide)
    refine (asympLt_iff_div (by simp [ex1PathGraph_def]) (by rw [hbw2]; positivity)).mpr
      fun q hq ↦ ?_
    have hle : ex1PathGraph τ 2 3 / vertexWeight (ex1PathGraph τ) 2 ≤ τ := by
      rw [hbw2]; simp only [ex1PathGraph_def]; norm_num
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : τ * (τ⁻¹ + 1) = 1 + τ := by field_simp [hτ.ne']
      linarith
    have hlt := isInfinitesimal_iff_forall_rat_pos.mp hinf q hq
    rw [abs_of_pos hτ] at hlt; exact hle.trans_lt hlt
  have hclosed01 : IsClosedStateSet π ({0, 1} : Set (Fin 5)) := by
    refine isClosedStateSet_iff_forall_adjStep.mpr fun u hu y hadj ↦ ?_
    by_contra hy01; have hne0 := adjStep_iff.mp hadj
    rcases hu with rfl | rfl <;> fin_cases y
    · exact hy01 (by simp)
    · exact hy01 (by simp)
    · exact hne0 (h0 0 (by simp [U]) 2 (by simp [ex1PathGraph_def]))
    · exact hne0 (h0 0 (by simp [U]) 3 (by simp [ex1PathGraph_def]))
    · exact hne0 (h0 0 (by simp [U]) 4 (by simp [ex1PathGraph_def]))
    · exact hy01 (by simp)
    · exact hy01 (by simp)
    · exact hne0 hπ12
    · exact hne0 (h0 1 (by simp [U]) 3 (by simp [ex1PathGraph_def]))
    · exact hne0 (h0 1 (by simp [U]) 4 (by simp [ex1PathGraph_def]))
  have hpow0 : ∀ k : ℕ, transMatPow π (k + 1) 2 2 = 0 := fun k ↦ by
    rw [transMatPow_succ, tsum_eq_single 1]
    · rw [hclosed01.transMatPow_eq_zero_of_notMem (by simp) (by simp) k, mul_zero]
    · intro z hz1
      fin_cases z
      · change π 2 0 * transMatPow π k 0 2 = 0
        rw [h0 2 (by simp [U]) 0 (by simp [ex1PathGraph_def]), zero_mul]
      · exact (hz1 rfl).elim
      · change π 2 2 * transMatPow π k 2 2 = 0
        rw [h0 2 (by simp [U]) 2 (by simp [ex1PathGraph_def]), zero_mul]
      · change π 2 3 * transMatPow π k 3 2 = 0; rw [hπ23, zero_mul]
      · change π 2 4 * transMatPow π k 4 2 = 0
        rw [h0 2 (by simp [U]) 4 (by simp [ex1PathGraph_def]), zero_mul]
  rw [isTransientVertex_iff, hπ.isTransientState_iff_tsum_lt_top,
    tsum_eq_single 0 fun n hn0 ↦ ?_]
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    change ENNReal.ofReal (transMatPow π (k + 1) 2 2) = 0; rw [hpow0 k, ENNReal.ofReal_zero]

/-- Concrete `Hyperreal` witness for the finite path counterexample with boundary. -/
theorem exists_ex1_hyperreal :
    ∃ τ : Hyperreal, 0 < τ ∧ IsInfinitesimal τ ∧
      IsOrderedFieldGraph (ex1PathGraph τ) ∧
      capFin (ex1PathGraph τ) ({0, 1, 2, 3} : Set (Fin 5)) 2 /
        vertexWeight (ex1PathGraph τ) 2 = τ / (2 + 2 * τ) ∧
      greenFin (ex1PathGraph τ) ({0, 1, 2, 3} : Set (Fin 5)) 2 = ⊤ ∧
      IsTransientVertex (ex1PathGraph τ) ({0, 1, 2, 3} : Set (Fin 5)) 2 :=
  ⟨Hyperreal.epsilon, Hyperreal.epsilon_pos, isInfinitesimal_hyperreal_epsilon,
    isOrderedFieldGraph_ex1PathGraph Hyperreal.epsilon_pos,
    capFin_div_vertexWeight_ex1PathGraph Hyperreal.epsilon_pos,
    greenFin_ex1PathGraph Hyperreal.epsilon_pos isInfinitesimal_hyperreal_epsilon,
    isTransientVertex_ex1PathGraph Hyperreal.epsilon_pos isInfinitesimal_hyperreal_epsilon⟩

end Ex1PathGraph

/-! ### Half-line ray helper and infinite path counterexample (`ex2RayGraph`) -/
section Ex2RayGraph

private def natRayGraph {F : Type*} [Field F] (c : ℕ → F) (i j : ℕ) : F :=
  if j = i + 1 then c i else if i = j + 1 then c j else 0

private theorem natRayGraph_succ_right {F : Type*} [Field F] (c : ℕ → F) (i : ℕ) :
    natRayGraph c i (i + 1) = c i := by simp [natRayGraph]

private theorem natRayGraph_succ_left {F : Type*} [Field F] (c : ℕ → F) (j : ℕ) :
    natRayGraph c (j + 1) j = c j := by
  dsimp [natRayGraph]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private theorem natRayGraph_eq_zero_of_ne {F : Type*} [Field F] (c : ℕ → F) {i j : ℕ}
    (h1 : j ≠ i + 1) (h2 : i ≠ j + 1) : natRayGraph c i j = 0 := by
  simp [natRayGraph, h1, h2]

private theorem vertexWeight_natRayGraph_zero {F : Type*} [Field F] (c : ℕ → F) :
    vertexWeight (natRayGraph c) 0 = c 0 := by
  rw [vertexWeight_def, finsum_eq_single _ 1 (fun y hy1 ↦
    natRayGraph_eq_zero_of_ne c hy1 (by omega)), natRayGraph_succ_right]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem isWeightedGraph_natRayGraph {c : ℕ → K} (hc : ∀ k, 0 < c k) :
    IsWeightedGraph (natRayGraph c) :=
  isWeightedGraph_iff.mpr
    ⟨fun i j ↦ by dsimp [natRayGraph]; split_ifs <;> positivity [hc i, hc j],
     fun i j ↦ by dsimp [natRayGraph]; split_ifs with h1 h2 h3 <;> first | rfl | omega,
     fun i ↦ natRayGraph_eq_zero_of_ne c (by omega) (by omega)⟩

private theorem isConnectedSubset_natRayGraph_Iic {c : ℕ → K} (hc : ∀ k, 0 < c k) (N : ℕ) :
    IsConnectedSubset (natRayGraph c) (Set.Iic N) := by
  have hb := isWeightedGraph_natRayGraph hc
  have hfwd : ∀ u v : ℕ, u ≤ v → v ≤ N →
      ∃ (m : ℕ) (γ : Fin (m + 1) → ℕ),
        γ 0 = u ∧ γ (Fin.last m) = v ∧ IsGraphPath (natRayGraph c) (Set.Iic N) γ :=
    fun u v huv hvN ↦ by
      refine ⟨v - u, fun k ↦ u + k.1, by simp, by simp [Fin.last]; omega,
        isGraphPath_iff.mpr ⟨fun k ↦ by rw [Set.mem_Iic]; omega, fun i ↦ ?_⟩⟩
      rw [graphAdj_iff, show u + i.succ.1 = (u + i.castSucc.1) + 1 by simp; omega,
        natRayGraph_succ_right]; exact hc _
  refine isConnectedSubset_iff.mpr fun x hx y hy ↦ ?_
  rcases le_total x y with hxy | hyx
  · exact hfwd x y hxy hy
  · obtain ⟨m, γ, h0, hlast, hp⟩ := hfwd y x hyx hx
    exact ⟨m, fun k ↦ γ k.rev, by simpa using hlast, by simpa using h0, hp.reverse hb⟩

private theorem isOrderedFieldGraph_natRayGraph {c : ℕ → K} (hc : ∀ k, 0 < c k) :
    IsOrderedFieldGraph (natRayGraph c) := by
  refine isOrderedFieldGraph_iff.mpr ⟨isWeightedGraph_natRayGraph hc,
    isConnectedGraph_iff.mpr fun x y ↦ ?_,
    isLocallyFiniteGraph_iff.mpr fun i ↦
      ({i - 1, i + 1} : Finset ℕ).finite_toSet.subset fun j hj ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rw [Set.mem_ofPred_eq, graphAdj_iff] at hj
        by_contra hne; push Not at hne
        rw [natRayGraph_eq_zero_of_ne c hne.2 (by omega)] at hj; exact lt_irrefl 0 hj⟩
  obtain ⟨m, γ, h0, hlast, hp⟩ :=
    (isConnectedSubset_natRayGraph_Iic hc (max x y)).exists_path (le_max_left x y)
      (le_max_right x y)
  exact ⟨m, γ, h0, hlast, hp.mono (Set.subset_univ _)⟩

private theorem isExhaustion_natRayGraph_Iic {c : ℕ → K} (hc : ∀ k, 0 < c k) (N₀ : ℕ) :
    IsExhaustion (natRayGraph c) (fun n ↦ Set.Iic (n + N₀)) :=
  isExhaustion_iff.mpr
    ⟨fun _ _ hmn _ hx ↦ hx.trans (Nat.add_le_add_right hmn N₀),
     fun n ↦ Set.finite_Iic (n + N₀),
     fun n ↦ isConnectedSubset_natRayGraph_Iic hc (n + N₀),
     Set.eq_univ_of_forall fun k ↦ Set.mem_iUnion.mpr ⟨k, Nat.le_add_right k N₀⟩⟩

private theorem vertexWeight_natRayGraph_succ {c : ℕ → K} (hc : ∀ k, 0 < c k) (k : ℕ) :
    vertexWeight (natRayGraph c) (k + 1) = c k + c (k + 1) := by
  have _ := isOrderedFieldGraph_natRayGraph hc
  rw [vertexWeight_def, finsum_eq_sum_of_support_subset _ (s := ({k, k + 2} : Finset ℕ)),
    Finset.sum_pair (by omega), natRayGraph_succ_left, natRayGraph_succ_right]
  intro y hy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Function.mem_support] at hy ⊢
  by_contra hne; push Not at hne; exact hy (natRayGraph_eq_zero_of_ne c hne.2 (by omega))

private theorem capFin_natRayGraph_Iic {c : ℕ → K} (hc : ∀ k, 0 < c k) (N : ℕ) :
    capFin (natRayGraph c) (Set.Iic N) 0 = (∑ k ∈ Finset.range (N + 1), (c k)⁻¹)⁻¹ := by
  have hg := isOrderedFieldGraph_natRayGraph hc
  let R : K := ∑ k ∈ Finset.range (N + 1), (c k)⁻¹
  have hR_pos : 0 < R := Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hc k))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let v : ℕ → K := fun x ↦
    if x ≤ N + 1 then (∑ k ∈ Finset.Ico x (N + 1), (c k)⁻¹) / R else 0
  have hv_le : ∀ x ≤ N + 1, v x = (∑ k ∈ Finset.Ico x (N + 1), (c k)⁻¹) / R :=
    fun x hx ↦ by simp [v, hx]
  have hIco_split : ∀ m ≤ N, ∑ k ∈ Finset.Ico m (N + 1), (c k)⁻¹ =
      (c m)⁻¹ + ∑ k ∈ Finset.Ico (m + 1) (N + 1), (c k)⁻¹ := fun m hm ↦ by
    have heq : Finset.Ico m (N + 1) = insert m (Finset.Ico (m + 1) (N + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [heq, Finset.sum_insert (by simp)]
  have hv_sol : IsDirichletSolution (natRayGraph c) (Set.Iic N) 0 v := by
    refine isDirichletSolution_iff.mpr ⟨fun x hxN hx0 ↦ ?_, ?_, fun x hxN ↦ ?_⟩
    · rw [Set.mem_Iic] at hxN; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
      suffices vertexWeight (natRayGraph c) (m + 1) *
          graphLaplacian (natRayGraph c) v (m + 1) = 0 from
        (mul_eq_zero.mp this).resolve_left (vertexWeight_pos hg (m + 1)).ne'
      rw [vertexWeight_mul_graphLaplacian hg.isWeighted hg.isLocallyFinite,
        finsum_eq_sum_of_support_subset _ (s := ({m, m + 2} : Finset ℕ))]
      · rw [Finset.sum_pair (by omega), natRayGraph_succ_left, natRayGraph_succ_right,
          hv_le m (by omega), hv_le (m + 1) (by omega), hv_le (m + 2) (by omega),
          hIco_split m (by omega), hIco_split (m + 1) (by omega)]
        field_simp [(hc m).ne', (hc (m + 1)).ne', hR_pos.ne']; ring
      · intro y hy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Function.mem_support] at hy ⊢
        by_contra hne; push Not at hne
        exact left_ne_zero_of_mul hy (natRayGraph_eq_zero_of_ne c hne.2 (by omega))
    · rw [hv_le 0 (Nat.zero_le _), Nat.Ico_zero_eq_range]; exact div_self hR_pos.ne'
    · rw [Set.mem_Iic, not_le] at hxN
      by_cases hx1 : x = N + 1
      · subst hx1; simp [v]
      · simp [v, show ¬ x ≤ N + 1 by omega]
  have hv_eq := eq_dirichletSol_of_isDirichletSolution hg.isWeighted hg.isLocallyFinite
    (Set.finite_Iic N) (isConnectedSubset_natRayGraph_Iic hc N) (Nat.zero_le N) hv_sol
  rw [capFin_def, ← hv_eq, mul_comm,
    vertexWeight_mul_graphLaplacian hg.isWeighted hg.isLocallyFinite,
    finsum_eq_single _ 1 fun y hy1 ↦ by simp [natRayGraph_eq_zero_of_ne c hy1 (by omega)],
    natRayGraph_succ_right, hv_le 0 (Nat.zero_le _), hv_le 1 (by omega),
    hIco_split 0 (Nat.zero_le _)]
  dsimp [R]; field_simp [(hc 0).ne', hR_pos.ne']; ring

/-- Infinite half-line ray graph on `ℕ` with `b(0,1)=τ`, `b(1,2)=1`, `b(2,3)=w`, `b(3,4)=1`,
and `b(k,k+1)=τ^(3-(k:ℤ))` for `k ≥ 4`. -/
noncomputable def ex2RayGraph {F : Type*} [Field F] (τ w : F) (i j : ℕ) : F :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then τ
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then w
  else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
  else if 4 ≤ i ∧ j = i + 1 then τ ^ (3 - (i : ℤ))
  else if 4 ≤ j ∧ i = j + 1 then τ ^ (3 - (j : ℤ))
  else 0

theorem ex2RayGraph_def {F : Type*} [Field F] (τ w : F) (i j : ℕ) :
    ex2RayGraph τ w i j =
      (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then τ
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then w
      else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
      else if 4 ≤ i ∧ j = i + 1 then τ ^ (3 - (i : ℤ))
      else if 4 ≤ j ∧ i = j + 1 then τ ^ (3 - (j : ℤ)) else 0) := by rfl

/-- Exhaustion `ex2Exhaustion n = Set.Iic (n + 4)` of `ℕ` for `ex2RayGraph`. -/
def ex2Exhaustion (n : ℕ) : Set ℕ := Set.Iic (n + 4)

theorem ex2Exhaustion_def (n : ℕ) : ex2Exhaustion n = Set.Iic (n + 4) := by rfl

private noncomputable def ex2Cond {F : Type*} [Field F] (τ w : F) : ℕ → F
  | 0 => τ
  | 1 => 1
  | 2 => w
  | 3 => 1
  | k + 4 => τ ^ (3 - ((k + 4 : ℕ) : ℤ))

private theorem ex2RayGraph_eq_natRayGraph {F : Type*} [Field F] (τ w : F) :
    ex2RayGraph τ w = natRayGraph (ex2Cond τ w) := by
  ext i j
  by_cases h1 : j = i + 1
  · subst h1; rw [natRayGraph_succ_right, ex2RayGraph_def]
    rcases i with _ | _ | _ | _ | i <;> simp [ex2Cond]
    congr 2
  · by_cases h2 : i = j + 1
    · subst h2; rw [natRayGraph_succ_left, ex2RayGraph_def]
      rcases j with _ | _ | _ | _ | j <;> simp [ex2Cond]
      congr 2
    · rw [natRayGraph_eq_zero_of_ne _ h1 h2, ex2RayGraph_def]; split_ifs <;> first | rfl | omega

private theorem ex2Cond_pos {τ w : K} (hτ : 0 < τ) (hw : 0 < w) : ∀ k : ℕ, 0 < ex2Cond τ w k
  | 0 => hτ | 1 => one_pos | 2 => hw | 3 => one_pos | _ + 4 => zpow_pos hτ _

/-- For `0 < τ` and `0 < w`, `ex2RayGraph τ w` is an `IsOrderedFieldGraph` on `ℕ`. -/
theorem isOrderedFieldGraph_ex2RayGraph {τ w : K} (hτ : 0 < τ) (hw : 0 < w) :
    IsOrderedFieldGraph (ex2RayGraph τ w) := by
  rw [ex2RayGraph_eq_natRayGraph]; exact isOrderedFieldGraph_natRayGraph (ex2Cond_pos hτ hw)

/-- `ex2Exhaustion` is an exhaustion of `ℕ` for `ex2RayGraph τ w` when `0 < τ`, `0 < w`. -/
theorem isExhaustion_ex2RayGraph {τ w : K} (hτ : 0 < τ) (hw : 0 < w) :
    IsExhaustion (ex2RayGraph τ w) ex2Exhaustion := by
  rw [ex2RayGraph_eq_natRayGraph]; exact isExhaustion_natRayGraph_Iic (ex2Cond_pos hτ hw) 4

/-- Exact finite-exhaustion capacity on `ex2Exhaustion n` at `0`:
`capFin (ex2RayGraph τ w) (ex2Exhaustion n) 0 = (w⁻¹ + τ⁻¹ + 1 + ∑ i ∈ range (n + 2), τ ^ i)⁻¹`. -/
theorem capFin_ex2RayGraph {τ w : K} (hτ : 0 < τ) (hw : 0 < w) (n : ℕ) :
    capFin (ex2RayGraph τ w) (ex2Exhaustion n) 0 =
      (w⁻¹ + τ⁻¹ + 1 + ∑ i ∈ Finset.range (n + 2), τ ^ i)⁻¹ := by
  rw [ex2RayGraph_eq_natRayGraph, ex2Exhaustion_def,
    capFin_natRayGraph_Iic (ex2Cond_pos hτ hw) (n + 4)]
  congr 1
  have hsplit : ∑ k ∈ Finset.range (n + 5), (ex2Cond τ w k)⁻¹ =
      (∑ k ∈ Finset.range 4, (ex2Cond τ w k)⁻¹) +
        ∑ j ∈ Finset.range (n + 1), (ex2Cond τ w (j + 4))⁻¹ := by
    rw [show n + 5 = 4 + (n + 1) by omega, Finset.sum_range_add]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm 4 j])
  have hfirst4 : ∑ k ∈ Finset.range 4, (ex2Cond τ w k)⁻¹ = τ⁻¹ + 1 + w⁻¹ + 1 := by
    simp [Finset.sum_range_succ, ex2Cond]
  have htail : ∑ j ∈ Finset.range (n + 1), (ex2Cond τ w (j + 4))⁻¹ =
      ∑ j ∈ Finset.range (n + 1), τ ^ (j + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [ex2Cond]
      have hexp : (3 : ℤ) - ((j + 4 : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [show (3 : ℤ) - ((j : ℤ) + 4) = 3 - ((j + 4 : ℕ) : ℤ) by push_cast; ring, hexp,
        zpow_neg, zpow_natCast, inv_inv]
  have hgeom : ∑ i ∈ Finset.range (n + 2), τ ^ i =
      1 + ∑ j ∈ Finset.range (n + 1), τ ^ (j + 1) := by
    rw [Finset.sum_range_succ']; simp only [pow_zero, add_comm]
  rw [hsplit, hfirst4, htail, hgeom]; ring

/-- Normalized finite-exhaustion capacity formula at `0` for `ex2RayGraph τ w`. -/
theorem capFin_div_vertexWeight_ex2RayGraph {τ w : K} (hτ : 0 < τ) (hw : 0 < w) (n : ℕ) :
    capFin (ex2RayGraph τ w) (ex2Exhaustion n) 0 / vertexWeight (ex2RayGraph τ w) 0 =
      ((w⁻¹ + τ⁻¹ + 1 + ∑ i ∈ Finset.range (n + 2), τ ^ i) * τ)⁻¹ := by
  have hbw0 : vertexWeight (ex2RayGraph τ w) 0 = τ := by
    rw [ex2RayGraph_eq_natRayGraph, vertexWeight_natRayGraph_zero]; rfl
  rw [capFin_ex2RayGraph hτ hw n, hbw0, div_eq_mul_inv, mul_inv]

/-- Whenever `τ` and `w` are positive infinitesimals, vertex `0` is transient in `ex2RayGraph τ w`.
-/
theorem isTransientVertex_ex2RayGraph {τ w : K} (hτ : 0 < τ) (hw : 0 < w)
    (hinfτ : IsInfinitesimal τ) (hinfw : IsInfinitesimal w) :
    IsTransientVertex (ex2RayGraph τ w) Set.univ 0 := by
  have hg := isOrderedFieldGraph_ex2RayGraph hτ hw
  let π := realTransMat (ex2RayGraph τ w) Set.univ
  have hπ := isTransitionMatrix_realTransMat hg Set.univ
  have h0 : ∀ x y : ℕ, ex2RayGraph τ w x y = 0 → π x y = 0 := fun x y hb0 ↦
    realTransMat_eq_zero_of_edge_eq_zero hg.isWeighted hg.isLocallyFinite Set.univ (Set.mem_univ x)
      hb0
  have hbw1 : vertexWeight (ex2RayGraph τ w) 1 = τ + 1 := by
    rw [ex2RayGraph_eq_natRayGraph, vertexWeight_natRayGraph_succ (ex2Cond_pos hτ hw) 0]; rfl
  have hbw2 : vertexWeight (ex2RayGraph τ w) 2 = 1 + w := by
    rw [ex2RayGraph_eq_natRayGraph, vertexWeight_natRayGraph_succ (ex2Cond_pos hτ hw) 1]; rfl
  have hπ10 : π 1 0 = 0 := by
    apply realTransMat_eq_zero_of_asympLt (by decide)
    refine (asympLt_iff_div (by simp [ex2RayGraph_def, hτ]) (by rw [hbw1]; linarith)).mpr
      fun q hq ↦ ?_
    have hle : ex2RayGraph τ w 1 0 / vertexWeight (ex2RayGraph τ w) 1 ≤ τ := by
      rw [hbw1]; simp only [ex2RayGraph_def]; norm_num; exact div_le_self hτ.le (by linarith)
    have hlt := isInfinitesimal_iff_forall_rat_pos.mp hinfτ q hq
    rw [abs_of_pos hτ] at hlt; exact hle.trans_lt hlt
  have hπ23 : π 2 3 = 0 := by
    apply realTransMat_eq_zero_of_asympLt (by decide)
    refine (asympLt_iff_div (by simp [ex2RayGraph_def, hw]) (by rw [hbw2]; linarith)).mpr
      fun q hq ↦ ?_
    have hle : ex2RayGraph τ w 2 3 / vertexWeight (ex2RayGraph τ w) 2 ≤ w := by
      rw [hbw2]; simp only [ex2RayGraph_def]; norm_num; exact div_le_self hw.le (by linarith)
    have hlt := isInfinitesimal_iff_forall_rat_pos.mp hinfw q hq
    rw [abs_of_pos hw] at hlt; exact hle.trans_lt hlt
  have hclosed12 : IsClosedStateSet π ({1, 2} : Set ℕ) := by
    refine isClosedStateSet_iff_forall_adjStep.mpr fun u hu y hadj ↦ ?_
    by_contra hy12; have hne0 := adjStep_iff.mp hadj
    rcases hu with rfl | rfl
    · rcases y with _ | _ | _ | y
      · exact hne0 hπ10
      · exact hy12 (by simp)
      · exact hy12 (by simp)
      · refine hne0 (h0 1 (y + 3) ?_)
        rw [ex2RayGraph_eq_natRayGraph]; exact natRayGraph_eq_zero_of_ne _ (by omega) (by omega)
    · rcases y with _ | _ | _ | _ | y
      · exact hne0 (h0 2 0 (by simp [ex2RayGraph_def]))
      · exact hy12 (by simp)
      · exact hy12 (by simp)
      · exact hne0 hπ23
      · refine hne0 (h0 2 (y + 4) ?_)
        rw [ex2RayGraph_eq_natRayGraph]; exact natRayGraph_eq_zero_of_ne _ (by omega) (by omega)
  have hpow0 : ∀ k : ℕ, transMatPow π (k + 1) 0 0 = 0 := fun k ↦ by
    rw [transMatPow_succ, tsum_eq_single 1]
    · rw [hclosed12.transMatPow_eq_zero_of_notMem (by simp) (by simp) k, mul_zero]
    · intro z hz1; rcases z with _ | _ | z
      · rw [h0 0 0 (by simp [ex2RayGraph_def]), zero_mul]
      · exact (hz1 rfl).elim
      · have hz0 : ex2RayGraph τ w 0 (z + 2) = 0 := by
          rw [ex2RayGraph_eq_natRayGraph]; exact natRayGraph_eq_zero_of_ne _ (by omega) (by omega)
        rw [h0 0 (z + 2) hz0, zero_mul]
  rw [isTransientVertex_iff, hπ.isTransientState_iff_tsum_lt_top, tsum_eq_single 0 fun n hn0 ↦ ?_]
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    change ENNReal.ofReal (transMatPow π (k + 1) 0 0) = 0; rw [hpow0 k, ENNReal.ofReal_zero]

private theorem isInfinitesimal_pow_succ {τ : K} (hinf : IsInfinitesimal τ) :
    ∀ k : ℕ, IsInfinitesimal (τ ^ (k + 1))
  | 0 => by simpa using hinf
  | k + 1 => by
    rw [pow_succ]; exact (isInfinitesimal_pow_succ hinf k).mul_isAtMostFinite hinf.isAtMostFinite

/-- When `b(2, 3) = τ` with `0 < τ` and `IsInfinitesimal τ`, `greenLim` at `0` equals `2`. -/
theorem greenLim_ex2RayGraph_tau {τ : K} (hτ : 0 < τ) (hinf : IsInfinitesimal τ) :
    greenLim (ex2RayGraph τ τ) ex2Exhaustion 0 = 2 := by
  have hg := isOrderedFieldGraph_ex2RayGraph hτ hτ
  have hfin_eq : ∀ n : ℕ, greenFin (ex2RayGraph τ τ) (ex2Exhaustion n) 0 = 2 := fun n ↦ by
    let S : K := τ + ∑ i ∈ Finset.range (n + 2), τ ^ (i + 1)
    have hS_inf : IsInfinitesimal S :=
      hinf.add (isInfinitesimal_sum fun i _ ↦ isInfinitesimal_pow_succ hinf i)
    let twoSub : ValuationSubring.archimedean K := ((2 : ℚ) : ValuationSubring.archimedean K)
    let u2S : ValuationSubring.archimedean K :=
      twoSub + ⟨S, isAtMostFinite_iff_mem_archimedean.mp hS_inf.isAtMostFinite⟩
    have hu2S_coe : (u2S : K) = 2 + S := by change ((2 : ℚ) : K) + S = 2 + S; norm_num
    have hrp_2S : realPart K u2S = 2 := by
      dsimp [u2S, twoSub]; rw [realPart_add, realPart_ratCast, realPart_of_isInfinitesimal hS_inf]
      norm_num
    have hrp_ne : realPart K u2S ≠ 0 := by rw [hrp_2S]; norm_num
    have hratio : capFin (ex2RayGraph τ τ) (ex2Exhaustion n) 0 /
        vertexWeight (ex2RayGraph τ τ) 0 = (u2S : K)⁻¹ := by
      rw [capFin_div_vertexWeight_ex2RayGraph hτ hτ n, hu2S_coe]; congr 1
      have hsum_mul : (∑ i ∈ Finset.range (n + 2), τ ^ i) * τ =
          ∑ i ∈ Finset.range (n + 2), τ ^ (i + 1) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (pow_succ τ i).symm
      dsimp [S]
      calc (τ⁻¹ + τ⁻¹ + 1 + ∑ i ∈ Finset.range (n + 2), τ ^ i) * τ
          = τ⁻¹ * τ + τ⁻¹ * τ + τ + (∑ i ∈ Finset.range (n + 2), τ ^ i) * τ := by ring
        _ = 2 + (τ + ∑ i ∈ Finset.range (n + 2), τ ^ (i + 1)) := by
            rw [inv_mul_cancel₀ hτ.ne', hsum_mul]; ring
    rw [greenFin_eq_inv_ofReal hg.isWeighted hg.isLocallyFinite]
    have hsub_eq : (⟨capFin (ex2RayGraph τ τ) (ex2Exhaustion n) 0 /
        vertexWeight (ex2RayGraph τ τ) 0,
        capFin_div_vertexWeight_mem_archimedean hg.isWeighted hg.isLocallyFinite
          (ex2Exhaustion n) 0⟩ : ValuationSubring.archimedean K) =
        ⟨(u2S : K)⁻¹, inv_mem_archimedean_of_realPart_ne_zero hrp_ne⟩ := Subtype.ext hratio
    rw [hsub_eq, realPart_inv hrp_ne, hrp_2S, ENNReal.ofReal_inv_of_pos two_pos, inv_inv]; norm_num
  rw [greenLim_def]; simp [hfin_eq]

/-- When `b(2, 3) = τ ^ 2` with `0 < τ` and `IsInfinitesimal τ`, `greenLim` at `0` equals `⊤`. -/
theorem greenLim_ex2RayGraph_tau_sq {τ : K} (hτ : 0 < τ) (hinf : IsInfinitesimal τ) :
    greenLim (ex2RayGraph τ (τ ^ 2)) ex2Exhaustion 0 = ⊤ := by
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hg := isOrderedFieldGraph_ex2RayGraph hτ hτ2
  have hfin_eq : ∀ n : ℕ, greenFin (ex2RayGraph τ (τ ^ 2)) (ex2Exhaustion n) 0 = ⊤ := fun n ↦ by
    rw [greenFin_eq_top_iff_isInfinitesimal hg.isWeighted hg.isLocallyFinite,
      capFin_div_vertexWeight_ex2RayGraph hτ hτ2 n]
    let R : K := 1 + τ + τ ^ 2 + ∑ i ∈ Finset.range (n + 2), τ ^ i * τ ^ 2
    have hR_ge1 : 1 ≤ R := by
      have hnn : 0 ≤ τ + τ ^ 2 + ∑ i ∈ Finset.range (n + 2), τ ^ i * τ ^ 2 :=
        add_nonneg (add_nonneg hτ.le hτ2.le)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hτ.le i) hτ2.le)
      dsimp [R]; linarith
    have hid : (((τ ^ 2)⁻¹ + τ⁻¹ + 1 + ∑ i ∈ Finset.range (n + 2), τ ^ i) * τ)⁻¹ = τ / R := by
      have hsum_mul : (∑ i ∈ Finset.range (n + 2), τ ^ i) * τ ^ 2 =
          ∑ i ∈ Finset.range (n + 2), τ ^ i * τ ^ 2 := Finset.sum_mul _ _ _
      have hmul : ((τ ^ 2)⁻¹ + τ⁻¹ + 1 + ∑ i ∈ Finset.range (n + 2), τ ^ i) * τ = R / τ := by
        dsimp [R]; rw [← hsum_mul]; field_simp [hτ.ne']
      rw [hmul, inv_div]
    rw [hid]
    exact isInfinitesimal_of_nonneg_le
      (div_nonneg hτ.le (zero_lt_one.trans_le hR_ge1).le) (div_le_self hτ.le hR_ge1) hinf
  rw [greenLim_def]; simp [hfin_eq]

/-- Concrete `Hyperreal` witness for both branches (`w = τ` and `w = τ ^ 2`) of `ex2RayGraph`. -/
theorem exists_ex2_hyperreal :
    ∃ τ : Hyperreal, 0 < τ ∧ IsInfinitesimal τ ∧
      IsOrderedFieldGraph (ex2RayGraph τ τ) ∧ IsOrderedFieldGraph (ex2RayGraph τ (τ ^ 2)) ∧
      IsExhaustion (ex2RayGraph τ τ) ex2Exhaustion ∧
      IsExhaustion (ex2RayGraph τ (τ ^ 2)) ex2Exhaustion ∧
      IsTransientVertex (ex2RayGraph τ τ) Set.univ 0 ∧
      IsTransientVertex (ex2RayGraph τ (τ ^ 2)) Set.univ 0 ∧
      greenLim (ex2RayGraph τ τ) ex2Exhaustion 0 = 2 ∧
      greenLim (ex2RayGraph τ (τ ^ 2)) ex2Exhaustion 0 = ⊤ := by
  have hε := Hyperreal.epsilon_pos; have hinf := isInfinitesimal_hyperreal_epsilon
  have hε2 : 0 < Hyperreal.epsilon ^ 2 := sq_pos_of_pos hε
  have hinf2 : IsInfinitesimal (Hyperreal.epsilon ^ 2) := by
    simpa [sq] using hinf.mul_isAtMostFinite hinf.isAtMostFinite
  exact ⟨Hyperreal.epsilon, hε, hinf, isOrderedFieldGraph_ex2RayGraph hε hε,
    isOrderedFieldGraph_ex2RayGraph hε hε2, isExhaustion_ex2RayGraph hε hε,
    isExhaustion_ex2RayGraph hε hε2, isTransientVertex_ex2RayGraph hε hε hinf hinf,
    isTransientVertex_ex2RayGraph hε hε2 hinf hinf2,
    greenLim_ex2RayGraph_tau hε hinf, greenLim_ex2RayGraph_tau_sq hε hinf⟩

end Ex2RayGraph

/-! ### Intended-domain joint non-vacuity witness on infinite essential components -/
section InfiniteEssentialWitness

private theorem isEssentialComponent_univ_natRayGraph {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c : ℕ → K} (hc : ∀ k, 0 < c k)
    (hstep : ∀ k : ℕ, AsympEq (c (k + 1)) (c k)) :
    IsEssentialComponent (natRayGraph c) Set.univ Set.univ := by
  have hg := isOrderedFieldGraph_natRayGraph hc
  have hb := hg.isWeighted; have hlf := hg.isLocallyFinite
  have hadj_fwd : ∀ k : ℕ, AdjStep (realTransMat (natRayGraph c) Set.univ) k (k + 1) := fun k ↦ by
    refine (adjStep_realTransMat_iff hb hlf).mpr (.inr ⟨Set.mem_univ k, ?_⟩)
    rw [normWeight_def, natRayGraph_succ_right, asympEq_div_one_iff (vertexWeight_pos hg k).ne']
    rcases k with _ | m
    · rw [vertexWeight_natRayGraph_zero]; exact .refl _
    · rw [vertexWeight_natRayGraph_succ hc m]
      refine asympEq_iff.mpr ⟨asympLe_iff.mpr ⟨1, one_pos, ?_⟩, ?_⟩
      · rw [Rat.cast_one, one_mul, abs_of_pos (hc (m + 1)),
          abs_of_pos (add_pos (hc m) (hc (m + 1)))]; linarith [hc m]
      · obtain ⟨q, hq, hle⟩ := asympLe_iff.mp (asympEq_iff.mp (hstep m).symm).1
        rw [abs_of_pos (hc m), abs_of_pos (hc (m + 1))] at hle
        refine asympLe_iff.mpr ⟨q + 1, by positivity, ?_⟩
        rw [abs_of_pos (add_pos (hc m) (hc (m + 1))), abs_of_pos (hc (m + 1))]; push_cast; linarith
  have hadj_bwd : ∀ k : ℕ, AdjStep (realTransMat (natRayGraph c) Set.univ) (k + 1) k := fun k ↦ by
    refine (adjStep_realTransMat_iff hb hlf).mpr (.inr ⟨Set.mem_univ (k + 1), ?_⟩)
    rw [normWeight_def, natRayGraph_succ_left,
      asympEq_div_one_iff (vertexWeight_pos hg (k + 1)).ne', vertexWeight_natRayGraph_succ hc k]
    refine asympEq_iff.mpr ⟨asympLe_iff.mpr ⟨1, one_pos, ?_⟩, ?_⟩
    · rw [Rat.cast_one, one_mul, abs_of_pos (hc k),
        abs_of_pos (add_pos (hc k) (hc (k + 1)))]; linarith [hc (k + 1)]
    · obtain ⟨q, hq, hle⟩ := asympLe_iff.mp (asympEq_iff.mp (hstep k)).1
      rw [abs_of_pos (hc (k + 1)), abs_of_pos (hc k)] at hle
      refine asympLe_iff.mpr ⟨1 + q, by positivity, ?_⟩
      rw [abs_of_pos (add_pos (hc k) (hc (k + 1))), abs_of_pos (hc k)]; push_cast; linarith
  have hcomm0 : ∀ y : ℕ, Communicates (realTransMat (natRayGraph c) Set.univ) 0 y := by
    intro y; induction y with
    | zero => exact Communicates.refl 0
    | succ k ih =>
      exact ih.trans (communicates_iff.mpr
        ⟨AdjStep.reaches (hadj_fwd k), AdjStep.reaches (hadj_bwd k)⟩)
  have hirr_univ : irreducibleClass (realTransMat (natRayGraph c) Set.univ) 0 = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ mem_irreducibleClass_iff.mpr (hcomm0 y)
  have hirrC := isIrreducibleClass_irreducibleClass (realTransMat (natRayGraph c) Set.univ) 0
  rw [hirr_univ] at hirrC
  have hess : IsEssentialClass (realTransMat (natRayGraph c) Set.univ) Set.univ :=
    isEssentialClass_iff_isClosedStateSet.mpr
      ⟨hirrC, isClosedStateSet_iff.mpr fun _ _ _ _ ↦ Set.mem_univ _⟩
  exact (isEssentialComponent_iff_isEssentialClass_and_subset hg).mpr ⟨hess, Set.Subset.rfl⟩

/-- Intended-domain joint non-vacuity witness on `ℕ` over `Hyperreal`: exhibits infinite essential
components realizing both recurrent (`G(0) = ⊤`) and transient (`G(0) = 2 < ⊤`) cases. -/
theorem exists_infinite_essential_recurrent_and_transient_witness :
    ¬ Archimedean Hyperreal ∧
      ∃ (b_rec b_tr : ℕ → ℕ → Hyperreal) (Kseq : ℕ → Set ℕ),
        (Set.univ : Set ℕ).Infinite ∧
        IsOrderedFieldGraph b_rec ∧ IsExhaustion b_rec Kseq ∧
        IsEssentialComponent b_rec Set.univ Set.univ ∧ greenLim b_rec Kseq 0 = ⊤ ∧
        IsRecurrentClass (realTransMat b_rec Set.univ) Set.univ ∧
        IsOrderedFieldGraph b_tr ∧ IsExhaustion b_tr Kseq ∧
        IsEssentialComponent b_tr Set.univ Set.univ ∧ greenLim b_tr Kseq 0 = 2 ∧
        IsTransientClass (realTransMat b_tr Set.univ) Set.univ := by
  let ε : Hyperreal := Hyperreal.epsilon
  have h1ε_pos : 0 < 1 + ε := by linarith [Hyperreal.epsilon_pos]
  let c_rec : ℕ → Hyperreal := fun _ ↦ 1 + ε
  let c_tr : ℕ → Hyperreal := fun k ↦ (2 : Hyperreal) ^ k * (1 + ε)
  have hc_rec : ∀ k, 0 < c_rec k := fun _ ↦ h1ε_pos
  have hc_tr : ∀ k, 0 < c_tr k := fun k ↦ mul_pos (pow_pos two_pos k) h1ε_pos
  let b_rec := natRayGraph c_rec; let b_tr := natRayGraph c_tr
  let Kseq : ℕ → Set ℕ := fun n ↦ Set.Iic (n + 1)
  have hg_rec := isOrderedFieldGraph_natRayGraph hc_rec
  have hg_tr := isOrderedFieldGraph_natRayGraph hc_tr
  have hEx_rec := isExhaustion_natRayGraph_Iic hc_rec 1
  have hEx_tr := isExhaustion_natRayGraph_Iic hc_tr 1
  have hess_rec : IsEssentialComponent b_rec Set.univ Set.univ :=
    isEssentialComponent_univ_natRayGraph hc_rec fun _ ↦ AsympEq.refl _
  have hess_tr : IsEssentialComponent b_tr Set.univ Set.univ :=
    isEssentialComponent_univ_natRayGraph hc_tr fun k ↦ by
      refine asympEq_iff.mpr ⟨asympLe_iff.mpr ⟨2, two_pos, ?_⟩,
        asympLe_iff.mpr ⟨2⁻¹, by norm_num, ?_⟩⟩
      · rw [abs_of_pos (hc_tr (k + 1)), abs_of_pos (hc_tr k)]
        dsimp [c_tr]; rw [pow_succ]; push_cast; linarith
      · rw [abs_of_pos (hc_tr k), abs_of_pos (hc_tr (k + 1))]
        dsimp [c_tr]; rw [pow_succ]; push_cast; linarith
  have hG_rec : greenLim b_rec Kseq 0 = ⊤ := by
    have hfin_rec : ∀ n : ℕ, greenFin b_rec (Kseq n) 0 = ((n + 2 : ℕ) : ℝ≥0∞) := fun n ↦ by
      have hratio : capFin b_rec (Kseq n) 0 / vertexWeight b_rec 0 =
          (((n + 2 : ℕ)⁻¹ : ℚ) : Hyperreal) := by
        rw [capFin_natRayGraph_Iic hc_rec (n + 1), vertexWeight_natRayGraph_zero]
        dsimp [c_rec]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; field_simp [h1ε_pos.ne']; ring
      rw [greenFin_eq_inv_ofReal hg_rec.isWeighted hg_rec.isLocallyFinite]
      have hsub : (⟨capFin b_rec (Kseq n) 0 / vertexWeight b_rec 0,
          capFin_div_vertexWeight_mem_archimedean hg_rec.isWeighted hg_rec.isLocallyFinite
            (Kseq n) 0⟩ : ValuationSubring.archimedean Hyperreal) =
          (((n + 2 : ℕ)⁻¹ : ℚ) : ValuationSubring.archimedean Hyperreal) := Subtype.ext hratio
      rw [hsub, realPart_ratCast]; push_cast
      rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2), inv_inv]; norm_cast
    refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.ne
    have hle := greenFin_le_greenLim hg_rec.isWeighted hg_rec.isLocallyFinite hEx_rec
      (n := n) (Nat.zero_le (n + 1))
    rw [hfin_rec n] at hle
    exact hn.le.trans ((Nat.cast_le.mpr (Nat.le_add_right n 2)).trans hle)
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), ((2⁻¹ : ℚ) : Hyperreal) ^ k =
      ((2 - (2⁻¹ : ℚ) ^ m : ℚ) : Hyperreal) := fun m ↦ by
    induction m with
    | zero => simp; norm_num
    | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hG_tr : greenLim b_tr Kseq 0 = 2 := by
    have hfin_tr : ∀ n : ℕ, greenFin b_tr (Kseq n) 0 =
        ENNReal.ofReal (2 - (2⁻¹ : ℝ) ^ (n + 1)) := fun n ↦ by
      let qn : ℚ := 2 - (2⁻¹ : ℚ) ^ (n + 1)
      have hpow_le : (2⁻¹ : ℚ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hqn_pos : 0 < qn := by dsimp [qn]; linarith
      have hratio : capFin b_tr (Kseq n) 0 / vertexWeight b_tr 0 = ((qn⁻¹ : ℚ) : Hyperreal) := by
        rw [capFin_natRayGraph_Iic hc_tr (n + 1), vertexWeight_natRayGraph_zero]
        have hsum : ∑ k ∈ Finset.range (n + 2), (c_tr k)⁻¹ =
            (1 + ε)⁻¹ * ∑ k ∈ Finset.range (n + 2), ((2⁻¹ : ℚ) : Hyperreal) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [c_tr]; push_cast; rw [mul_inv, inv_pow]; ring
        rw [hsum, hgeom (n + 1)]; dsimp [c_tr, qn]; push_cast
        have hqH_ne : (2 : Hyperreal) - (2⁻¹ : Hyperreal) ^ (n + 1) ≠ 0 := by
          have hqH_pos : (0 : Hyperreal) < (qn : Hyperreal) := by exact_mod_cast hqn_pos
          dsimp [qn] at hqH_pos; push_cast at hqH_pos; exact hqH_pos.ne'
        field_simp [h1ε_pos.ne', hqH_ne]
      rw [greenFin_eq_inv_ofReal hg_tr.isWeighted hg_tr.isLocallyFinite]
      have hsub : (⟨capFin b_tr (Kseq n) 0 / vertexWeight b_tr 0,
          capFin_div_vertexWeight_mem_archimedean hg_tr.isWeighted hg_tr.isLocallyFinite
            (Kseq n) 0⟩ : ValuationSubring.archimedean Hyperreal) =
          ((qn⁻¹ : ℚ) : ValuationSubring.archimedean Hyperreal) := Subtype.ext hratio
      rw [hsub, realPart_ratCast, Rat.cast_inv,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hqn_pos : (0 : ℝ) < qn), inv_inv]
      dsimp [qn]; push_cast; rfl
    have htend_real : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) - (2⁻¹ : ℝ) ^ (n + 1)) Filter.atTop
        (nhds 2) := by
      have hp0 := (Filter.tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
      simpa using tendsto_const_nhds.sub hp0
    have htend_enn : Filter.Tendsto (fun n ↦ greenFin b_tr (Kseq n) 0) Filter.atTop
        (nhds (2 : ℝ≥0∞)) := by
      simp_rw [hfin_tr]
      simpa only [Function.comp_def, ENNReal.ofReal_ofNat] using
        (ENNReal.continuous_ofReal.tendsto 2).comp htend_real
    exact tendsto_nhds_unique
      (tendsto_greenFin_greenLim hg_tr.isWeighted hg_tr.isLocallyFinite hEx_tr 0) htend_enn
  exact ⟨Hyperreal.not_archimedean, b_rec, b_tr, Kseq, Set.infinite_univ, hg_rec, hEx_rec,
    hess_rec, hG_rec, (hess_rec.isRecurrentClass_iff_exists_greenLim_eq_top hg_rec hEx_rec).mpr
      ⟨0, Set.mem_univ 0, hG_rec⟩,
    hg_tr, hEx_tr, hess_tr, hG_tr,
    (hess_tr.isTransientClass_iff_exists_greenLim_lt_top hg_tr hEx_tr).mpr
      ⟨0, Set.mem_univ 0, by rw [hG_tr]; exact ENNReal.ofNat_lt_top⟩⟩

end InfiniteEssentialWitness
end Papers.arxiv_2406_17344
end
