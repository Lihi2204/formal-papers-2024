module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Vistnes, Vijay Venu Vadlamudi,
   Oddbjørn Gjerde, "A Fast and Scalable Iterative Solution of a Socio-Economic
   Security-Constrained Optimal Power Flow with Two-Stage Post-Contingency Control",
   arXiv:2407.14124 (v1), https://arxiv.org/abs/2407.14124. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14124.ShermanMorrisonPTDF

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Outage Radial System Separation and Source-Errata Counterexamples

Formalizes the single-outage radial system-separation modification for Sherman--Morrison contingency
power flow and PTDF calculations (Methods I and III) by zeroing out cut-off rows and columns in the
pre-contingency susceptance matrix, together with compiling counterexamples to literal
Eqs. (15)--(16) and Eqs. (20)--(21) on the three-bus triangle network and concrete four-bus
benchmarks under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_14124.PowerGrid.RefIslandBus`, `PowerGrid.refIslandSusceptanceMatrix`,
  `PowerGrid.posDef_refIslandSusceptanceMatrix`, `PowerGrid.islandedPreSusceptanceMatrix`,
  `PowerGrid.islandedContSusceptanceMatrix`, `PowerGrid.refIslandCapDenom`,
  `PowerGrid.liftedRefIslandInvSusceptanceMatrix`, `PowerGrid.islandedMethod1IntermediateAngles`,
  `PowerGrid.islandedMethod1Angles`, `PowerGrid.islandedMethod1Flows`, `PowerGrid.islandedPTDFRow`:
  zeroed-cut-off-bus reference-island Sherman--Morrison operators and exact post-contingency flow
  recovery under single-outage radial system separation.
- `literalEq13Eq14_counterexample_triangleGrid`, `literalEq18Eq19_counterexample_triangleGrid`,
  `fourBusLoopRadialGrid_meshed_outage_methods_equiv`,
  `fourBusLoopRadialGrid_radial_outage_separation_equiv`: compiling source-errata counterexamples
  and multi-bus benchmark verifications.

## Source correspondence

Formalizes the single-outage radial system-separation modification in Subsection III-B.2 (p. 3) and
Subsection III-C (p. 4), together with the numerical verification of Eqs. (15)--(16) and (20)--(21),
of Matias Vistnes, Vijay Venu Vadlamudi, and Oddbjørn Gjerde, `arXiv:2407.14124v1`.
-/

public section

open Matrix

namespace Papers.arxiv_2407_14124

namespace PowerGrid

private lemma sum_univ_eq_sum_nonRef {V E : Type*} [Fintype V] [DecidableEq V]
    (G : PowerGrid V E) (f : V → ℝ) (hf : f G.refBus = 0) :
    ∑ v : V, f v = ∑ u : {v : V // v ≠ G.refBus}, f u.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.refBus), hf, zero_add]
  exact Finset.sum_subtype (Finset.univ.erase G.refBus) (p := (· ≠ G.refBus)) (fun x ↦ by simp) f

/-! ### 4. Single-Outage Radial System Separation for Methods I and III -/

section RadialSeparation

variable {V E : Type*}

/-- Subtype of non-reference buses remaining reachable from `G.refBus` after outaging `l`. -/
abbrev RefIslandBus (G : PowerGrid V E) (l : E) : Type _ :=
  {v : V // G.IsPostRefReachable l v ∧ v ≠ G.refBus}
theorem RefIslandBus_def (G : PowerGrid V E) (l : E) :
    G.RefIslandBus l = {v : V // G.IsPostRefReachable l v ∧ v ≠ G.refBus} := rfl

section IncidenceVecs

variable [DecidableEq V]

/-- Reduced branch incidence vector with cut-off bus coordinates zeroed out. -/
@[expose] noncomputable def islandedIncidenceVec (G : PowerGrid V E) (l : E) :
    {v : V // v ≠ G.refBus} → ℝ :=
  fun u ↦ @ite _ (G.IsPostRefReachable l u.1) (Classical.propDecidable _)
    (G.branchIncidenceVec l u) 0
theorem islandedIncidenceVec_def (G : PowerGrid V E) (l : E) : G.islandedIncidenceVec l =
    fun u ↦ @ite _ (G.IsPostRefReachable l u.1) (Classical.propDecidable _)
      (G.branchIncidenceVec l u) 0 := rfl
@[simp, grind =] theorem islandedIncidenceVec_apply (G : PowerGrid V E) (l : E)
    (u : {v : V // v ≠ G.refBus}) :
    G.islandedIncidenceVec l u = @ite _ (G.IsPostRefReachable l u.1) (Classical.propDecidable _)
      (G.branchIncidenceVec l u) 0 := rfl

end IncidenceVecs

section IslandedMatrices

variable [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Principal submatrix of `G.contFullSusceptanceMatrix l` on `G.RefIslandBus l`. -/
@[expose] noncomputable def refIslandSusceptanceMatrix (G : PowerGrid V E) (l : E) :
    Matrix (G.RefIslandBus l) (G.RefIslandBus l) ℝ :=
  (G.contFullSusceptanceMatrix l).submatrix Subtype.val Subtype.val
theorem refIslandSusceptanceMatrix_def (G : PowerGrid V E) (l : E) :
    G.refIslandSusceptanceMatrix l =
      (G.contFullSusceptanceMatrix l).submatrix Subtype.val Subtype.val := rfl
@[simp, grind =] theorem refIslandSusceptanceMatrix_apply (G : PowerGrid V E) (l : E)
    (u w : G.RefIslandBus l) :
    G.refIslandSusceptanceMatrix l u w = G.contFullSusceptanceMatrix l u.1 w.1 := rfl

/-- Reduced pre-contingency susceptance matrix with rows and columns of cut-off buses zeroed out
off-diagonally (and pinned to `1` on the cut-off diagonal) for single-outage radial separation. -/
@[expose] noncomputable def islandedPreSusceptanceMatrix (G : PowerGrid V E) (l : E) :
    Matrix {v : V // v ≠ G.refBus} {v : V // v ≠ G.refBus} ℝ :=
  Matrix.of fun u w ↦
    @ite _ (G.IsPostRefReachable l u.1) (Classical.propDecidable _)
      (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _) (G.susceptanceMatrix u w) 0)
      (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _) 0 (if u = w then 1 else 0))
theorem islandedPreSusceptanceMatrix_def (G : PowerGrid V E) (l : E) :
    G.islandedPreSusceptanceMatrix l = Matrix.of fun u w ↦
      @ite _ (G.IsPostRefReachable l u.1) (Classical.propDecidable _)
        (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _)
          (G.susceptanceMatrix u w) 0)
        (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _)
          0 (if u = w then 1 else 0)) := rfl
@[simp, grind =] theorem islandedPreSusceptanceMatrix_apply (G : PowerGrid V E) (l : E)
    (u w : {v : V // v ≠ G.refBus}) : G.islandedPreSusceptanceMatrix l u w =
      @ite _ (G.IsPostRefReachable l u.1) (Classical.propDecidable _)
        (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _)
          (G.susceptanceMatrix u w) 0)
        (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _)
          0 (if u = w then 1 else 0)) := rfl

/-- Reduced post-contingency susceptance matrix with cut-off buses decoupled and pinned to `1` on
the cut-off diagonal. -/
@[expose] noncomputable def islandedContSusceptanceMatrix (G : PowerGrid V E) (l : E) :
    Matrix {v : V // v ≠ G.refBus} {v : V // v ≠ G.refBus} ℝ :=
  Matrix.of fun u w ↦
    @ite _ (G.IsPostRefReachable l u.1) (Classical.propDecidable _)
      (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _)
        (G.contSusceptanceMatrix l u w) 0)
      (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _) 0 (if u = w then 1 else 0))
theorem islandedContSusceptanceMatrix_def (G : PowerGrid V E) (l : E) :
    G.islandedContSusceptanceMatrix l = Matrix.of fun u w ↦
      @ite _ (G.IsPostRefReachable l u.1) (Classical.propDecidable _)
        (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _)
          (G.contSusceptanceMatrix l u w) 0)
        (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _)
          0 (if u = w then 1 else 0)) := rfl
@[simp, grind =] theorem islandedContSusceptanceMatrix_apply (G : PowerGrid V E) (l : E)
    (u w : {v : V // v ≠ G.refBus}) : G.islandedContSusceptanceMatrix l u w =
      @ite _ (G.IsPostRefReachable l u.1) (Classical.propDecidable _)
        (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _)
          (G.contSusceptanceMatrix l u w) 0)
        (@ite _ (G.IsPostRefReachable l w.1) (Classical.propDecidable _)
          0 (if u = w then 1 else 0)) := rfl

/-- Exact rank-one Sherman–Morrison relation after zeroing out cut-off rows and columns in
$\bm{H}^0$. -/
theorem islandedContSusceptanceMatrix_eq_sub_vecMulVec (G : PowerGrid V E) (l : E) :
    G.islandedContSusceptanceMatrix l = G.islandedPreSusceptanceMatrix l -
      G.susceptance l • Matrix.vecMulVec (G.islandedIncidenceVec l) (G.islandedIncidenceVec l) := by
  ext u w
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    islandedContSusceptanceMatrix_apply, islandedPreSusceptanceMatrix_apply,
    islandedIncidenceVec_apply, islandedIncidenceVec_apply]
  split_ifs
  · simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply] using
      congrFun (congrFun (G.contSusceptanceMatrix_eq_sub_vecMulVec l) u) w
  all_goals ring

/-- When `G.IsPostRefConnected l`, `islandedContSusceptanceMatrix l` equals
`contSusceptanceMatrix l`. -/
theorem islandedContSusceptanceMatrix_of_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) :
    G.islandedContSusceptanceMatrix l = G.contSusceptanceMatrix l := by
  classical
  ext u w
  rw [islandedContSusceptanceMatrix_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd (hpost u.1) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (hpost w.1) h]

/-- Symmetry of `islandedContSusceptanceMatrix`. -/
theorem isSymm_islandedContSusceptanceMatrix (G : PowerGrid V E) (l : E) :
    (G.islandedContSusceptanceMatrix l).IsSymm := by
  classical
  rw [Matrix.IsSymm]; ext u w
  rw [Matrix.transpose_apply, islandedContSusceptanceMatrix_apply,
    islandedContSusceptanceMatrix_apply]
  by_cases hu : G.IsPostRefReachable l u.1 <;> by_cases hw : G.IsPostRefReachable l w.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
      ite_eq_left_iff.mpr fun h ↦ absurd hu h, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
    exact (G.isSymm_contSusceptanceMatrix l).apply u w
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
      ite_eq_left_iff.mpr fun h ↦ absurd hu h, ite_eq_right_iff.mpr fun h ↦ absurd h hw]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, ite_eq_right_iff.mpr fun h ↦ absurd h hu,
      ite_eq_right_iff.mpr fun h ↦ absurd h hu, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, ite_eq_right_iff.mpr fun h ↦ absurd h hu,
      ite_eq_right_iff.mpr fun h ↦ absurd h hu, ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    by_cases hwu : w = u
    · subst hwu; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwu, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hwu]

private lemma islandedContSusceptanceMatrix_mulVec_of_not_reachable [Fintype V] (G : PowerGrid V E)
    (l : E) (y : {v : V // v ≠ G.refBus} → ℝ) {u : {v : V // v ≠ G.refBus}}
    (hu : ¬ G.IsPostRefReachable l u.1) :
    (G.islandedContSusceptanceMatrix l *ᵥ y) u = y u := by
  classical
  simp only [mulVec, dotProduct]
  have hterm : ∀ w : {v : V // v ≠ G.refBus},
      G.islandedContSusceptanceMatrix l u w * y w = if w = u then y u else 0 := fun w ↦ by
    rw [islandedContSusceptanceMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    by_cases hw : G.IsPostRefReachable l w.1
    · have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hwu, zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      by_cases hwu : w = u
      · subst hwu; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hwu,
          ite_eq_right_iff.mpr fun h ↦ absurd h hwu, zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Positive definiteness of `islandedContSusceptanceMatrix l` for every `G` and every branch `l`.
-/
theorem posDef_islandedContSusceptanceMatrix [Finite V] (G : PowerGrid V E) (l : E) :
    (G.islandedContSusceptanceMatrix l).PosDef := by
  classical
  have := Fintype.ofFinite V
  have hsymm := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_islandedContSusceptanceMatrix l)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun y hy ↦ ?_
  change 0 < y ⬝ᵥ (G.islandedContSusceptanceMatrix l *ᵥ y)
  let θ : V → ℝ := fun v ↦
    if hv : G.IsPostRefReachable l v ∧ v ≠ G.refBus then y ⟨v, hv.2⟩ else 0
  have hθ_in : ∀ {u : {v : V // v ≠ G.refBus}}, G.IsPostRefReachable l u.1 → θ u.1 = y u := by
    intro u hu; dsimp only [θ]
    split_ifs with h
    · rfl
    · exact absurd ⟨hu, u.2⟩ h
  have hθ_out : ∀ {v : V}, ¬ (G.IsPostRefReachable l v ∧ v ≠ G.refBus) → θ v = 0 := by
    intro v hv_not; simp only [θ, hv_not, ↓reduceDIte]
  let sR := Finset.univ.filter fun u : {v : V // v ≠ G.refBus} ↦ G.IsPostRefReachable l u.1
  let sC := Finset.univ.filter fun u : {v : V // v ≠ G.refBus} ↦ ¬ G.IsPostRefReachable l u.1
  have hmul_R : ∀ u ∈ sR,
      (G.islandedContSusceptanceMatrix l *ᵥ y) u = (G.contFullSusceptanceMatrix l *ᵥ θ) u.1 := by
    intro u hu
    have hu_r : G.IsPostRefReachable l u.1 := (Finset.mem_filter.mp hu).2
    rw [mulVec, dotProduct, mulVec, dotProduct,
      G.sum_univ_eq_sum_nonRef (fun v ↦ G.contFullSusceptanceMatrix l u.1 v * θ v)
        (by rw [hθ_out (fun h ↦ h.2 rfl), mul_zero])]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [islandedContSusceptanceMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hu_r h]
    by_cases hw : G.IsPostRefReachable l w.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, contSusceptanceMatrix_apply, hθ_in hw]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, hθ_out fun h ↦ hw h.1, mul_zero, zero_mul]
  have hquad_R : ∑ u ∈ sR, y u * (G.islandedContSusceptanceMatrix l *ᵥ y) u =
      ∑ m : E, G.contSusceptance l m * (θ (G.fromNode m) - θ (G.toNode m)) ^ 2 := by
    have h1 : ∑ u ∈ sR, y u * (G.islandedContSusceptanceMatrix l *ᵥ y) u =
        ∑ u ∈ sR, θ u.1 * (G.contFullSusceptanceMatrix l *ᵥ θ) u.1 :=
      Finset.sum_congr rfl fun u hu ↦ by rw [hθ_in (Finset.mem_filter.mp hu).2, hmul_R u hu]
    have h2 : ∑ u ∈ sR, θ u.1 * (G.contFullSusceptanceMatrix l *ᵥ θ) u.1 =
        ∑ u : {v : V // v ≠ G.refBus}, θ u.1 * (G.contFullSusceptanceMatrix l *ᵥ θ) u.1 :=
      Finset.sum_subset (Finset.subset_univ sR) fun u _ hu ↦ by
        have hu' : ¬ G.IsPostRefReachable l u.1 := fun h ↦ hu (Finset.mem_filter.mpr ⟨by simp, h⟩)
        rw [hθ_out (fun h ↦ hu' h.1), zero_mul]
    rw [h1, h2, ← G.sum_univ_eq_sum_nonRef
      (fun v ↦ θ v * (G.contFullSusceptanceMatrix l *ᵥ θ) v)
      (by rw [hθ_out (fun h ↦ h.2 rfl), zero_mul]), G.contFullSusceptanceMatrix_def l]
    exact ElectricalNetwork.dotProduct_busSusceptanceMatrix_mulVec
      G.fromNode G.toNode (G.contSusceptance l) θ
  have hquad_C : ∑ u ∈ sC, y u * (G.islandedContSusceptanceMatrix l *ᵥ y) u =
      ∑ u ∈ sC, (y u) ^ 2 := Finset.sum_congr rfl fun u hu ↦ by
    rw [G.islandedContSusceptanceMatrix_mulVec_of_not_reachable l y (Finset.mem_filter.mp hu).2, sq]
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : {v : V // v ≠ G.refBus} ↦ G.IsPostRefReachable l u.1), hquad_R, hquad_C]
  have hnonneg1 : ∀ m ∈ (Finset.univ : Finset E),
      0 ≤ G.contSusceptance l m * (θ (G.fromNode m) - θ (G.toNode m)) ^ 2 :=
    fun m _ ↦ mul_nonneg (G.contSusceptance_nonneg l m) (sq_nonneg _)
  have hnonneg2 : ∀ u ∈ sC, 0 ≤ (y u) ^ 2 := fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg hnonneg1) (Finset.sum_nonneg hnonneg2))
    fun hzero ↦ hy ?_
  have hs1 : ∑ m : E, G.contSusceptance l m * (θ (G.fromNode m) - θ (G.toNode m)) ^ 2 = 0 :=
    by linarith [Finset.sum_nonneg hnonneg1, Finset.sum_nonneg hnonneg2]
  have hs2 : ∑ u ∈ sC, (y u) ^ 2 = 0 :=
    by linarith [Finset.sum_nonneg hnonneg1, Finset.sum_nonneg hnonneg2]
  have hedge : ∀ m : E, m ≠ l → θ (G.fromNode m) = θ (G.toNode m) := fun m hml ↦ by
    have hpos := (G.contSusceptance_pos_iff l m).mpr hml
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg1).mp hs1 m (Finset.mem_univ m)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hpos.ne'))
  have hadj_eq : ∀ {a b : V}, (G.contActiveGraph l).Adj a b → θ a = θ b := by
    rintro a b ⟨_, m, hml, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hedge m hml
    · exact (hedge m hml).symm
  ext u
  by_cases hu : G.IsPostRefReachable l u.1
  · have hreach_zero : ∀ w : V, G.IsPostRefReachable l w → θ w = 0 := by
      intro w hw
      have hrt := (SimpleGraph.reachable_iff_reflTransGen G.refBus w).mp hw
      clear hw
      induction hrt with
      | refl => exact hθ_out (fun h ↦ h.2 rfl)
      | tail _ hadj ih => exact (hadj_eq hadj).symm.trans ih
    rw [← hθ_in hu, hreach_zero u.1 hu]; rfl
  · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg2).mp hs2 u
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))

/-- Positive definiteness of `islandedPreSusceptanceMatrix l` for every `G` and every branch `l`. -/
theorem posDef_islandedPreSusceptanceMatrix [Finite V] (G : PowerGrid V E) (l : E) :
    (G.islandedPreSusceptanceMatrix l).PosDef := by
  classical
  have := Fintype.ofFinite V
  have hcont := G.posDef_islandedContSusceptanceMatrix l
  have hdecomp : G.islandedPreSusceptanceMatrix l = G.islandedContSusceptanceMatrix l +
      G.susceptance l •
        Matrix.vecMulVec (G.islandedIncidenceVec l) (G.islandedIncidenceVec l) := by
    rw [G.islandedContSusceptanceMatrix_eq_sub_vecMulVec l, sub_add_cancel]
  have hsymm : (G.islandedPreSusceptanceMatrix l).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, hdecomp, Matrix.IsSymm, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec,
      Matrix.isHermitian_iff_isSymm.mp hcont.isHermitian]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun y hy ↦ ?_
  change 0 < y ⬝ᵥ (G.islandedPreSusceptanceMatrix l *ᵥ y)
  have hquad : y ⬝ᵥ (G.islandedPreSusceptanceMatrix l *ᵥ y) =
      y ⬝ᵥ (G.islandedContSusceptanceMatrix l *ᵥ y) +
        G.susceptance l * (G.islandedIncidenceVec l ⬝ᵥ y) ^ 2 := by
    rw [hdecomp, Matrix.add_mulVec, Matrix.smul_mulVec]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec,
      Matrix.vecMulVec_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, sq]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  have h1 : 0 < y ⬝ᵥ (G.islandedContSusceptanceMatrix l *ᵥ y) := hcont.dotProduct_mulVec_pos hy
  have h2 : 0 ≤ G.susceptance l * (G.islandedIncidenceVec l ⬝ᵥ y) ^ 2 :=
    mul_nonneg (G.susceptance_nonneg l) (sq_nonneg _)
  linarith

/-- The reference-island post-contingency susceptance submatrix `G.refIslandSusceptanceMatrix l` is
positive definite for every `G` and every branch `l`. -/
theorem posDef_refIslandSusceptanceMatrix [Finite V] (G : PowerGrid V E) (l : E) :
    (G.refIslandSusceptanceMatrix l).PosDef := by
  classical
  let emb : G.RefIslandBus l → {v : V // v ≠ G.refBus} := fun u ↦ ⟨u.1, u.2.2⟩
  have hinj : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  have heq : G.refIslandSusceptanceMatrix l =
      (G.islandedContSusceptanceMatrix l).submatrix emb emb := by
    ext u w
    rw [refIslandSusceptanceMatrix_apply, submatrix_apply, islandedContSusceptanceMatrix_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd u.2.1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd w.2.1 h]
    rfl
  rw [heq]; exact (G.posDef_islandedContSusceptanceMatrix l).submatrix hinj

variable [Fintype V]

/-- Reference-island Sherman–Morrison capacitance denominator after zeroing out cut-off rows and
columns in $\bm{H}^0$. -/
@[expose] noncomputable def refIslandCapDenom (G : PowerGrid V E) (l : E) : ℝ :=
  1 - G.susceptance l *
    (G.islandedIncidenceVec l ⬝ᵥ
      ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l))
theorem refIslandCapDenom_def (G : PowerGrid V E) (l : E) : G.refIslandCapDenom l =
    1 - G.susceptance l * (G.islandedIncidenceVec l ⬝ᵥ
      ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l)) := rfl
@[simp, grind =] theorem refIslandCapDenom_apply (G : PowerGrid V E) (l : E) :
    G.refIslandCapDenom l = 1 - G.susceptance l * (G.islandedIncidenceVec l ⬝ᵥ
      ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l)) := rfl

/-- **Unconditional Positivity of `refIslandCapDenom`**: for every `G` and every branch `l`
(whether meshed or system-separating), `0 < G.refIslandCapDenom l`. -/
theorem refIslandCapDenom_pos (G : PowerGrid V E) (l : E) : 0 < G.refIslandCapDenom l := by
  have hpre := G.posDef_islandedPreSusceptanceMatrix l
  have hcont := G.posDef_islandedContSusceptanceMatrix l
  have hsmul : G.islandedContSusceptanceMatrix l = G.islandedPreSusceptanceMatrix l +
      Matrix.vecMulVec ((-G.susceptance l) • G.islandedIncidenceVec l)
        (G.islandedIncidenceVec l) := by
    rw [G.islandedContSusceptanceMatrix_eq_sub_vecMulVec l, sub_eq_add_neg]
    ext u w; simp [Matrix.vecMulVec_apply]
  have hdet : (G.islandedContSusceptanceMatrix l).det =
      (G.islandedPreSusceptanceMatrix l).det * G.refIslandCapDenom l := by
    rw [hsmul, Matrix.det_add_vecMulVec hpre.isUnit]; congr 1
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, refIslandCapDenom_apply]; ring
  have hdet_cont := hcont.det_pos
  rw [hdet] at hdet_cont; exact pos_of_mul_pos_right hdet_cont hpre.det_pos.le

/-- **Reference-Island Sherman–Morrison Inverse Formula**: valid unconditionally (with strictly
positive denominator `refIslandCapDenom`) for every single-branch contingency `l`. -/
theorem inv_islandedContSusceptanceMatrix_eq (G : PowerGrid V E) (l : E) :
    (G.islandedContSusceptanceMatrix l)⁻¹ = (G.islandedPreSusceptanceMatrix l)⁻¹ +
      (G.susceptance l / G.refIslandCapDenom l) •
        Matrix.vecMulVec ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l)
          ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l) := by
  have hpre := G.posDef_islandedPreSusceptanceMatrix l
  have hsymm_pre : (G.islandedPreSusceptanceMatrix l)⁻¹.IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp hpre.isHermitian).inv
  have hvec : G.islandedIncidenceVec l ᵥ* (G.islandedPreSusceptanceMatrix l)⁻¹ =
      (G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l := by
    ext u; simp only [vecMul, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hsymm_pre.apply u w, mul_comm]
  have hadd : G.islandedContSusceptanceMatrix l = G.islandedPreSusceptanceMatrix l +
      (-G.susceptance l) •
        Matrix.vecMulVec (G.islandedIncidenceVec l) (G.islandedIncidenceVec l) := by
    rw [G.islandedContSusceptanceMatrix_eq_sub_vecMulVec l, sub_eq_add_neg, neg_smul]
  have hden : 1 + (-G.susceptance l) * (G.islandedIncidenceVec l ⬝ᵥ
      ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l)) =
      G.refIslandCapDenom l := by rw [refIslandCapDenom_apply]; ring
  have hd : 1 + (-G.susceptance l) * (G.islandedIncidenceVec l ⬝ᵥ
      ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l)) ≠ 0 := by
    rw [hden]; exact (G.refIslandCapDenom_pos l).ne'
  have hsm := Matrix.sherman_morrison_inv_add_smul_vecMulVec hpre.isUnit (-G.susceptance l) hd
  rw [← hadd, hvec, hden] at hsm; rw [hsm, neg_div, neg_smul, sub_neg_eq_add]

/-- Full-bus zero-padded lift of `(G.islandedContSusceptanceMatrix l)⁻¹` supported on the
reference island `{v | G.IsPostRefReachable l v ∧ v ≠ G.refBus}`. -/
@[expose] noncomputable def liftedRefIslandInvSusceptanceMatrix (G : PowerGrid V E) (l : E) :
    Matrix V V ℝ :=
  Matrix.of fun v w ↦ @ite _ (G.IsPostRefReachable l v) (Classical.propDecidable _)
    (@ite _ (G.IsPostRefReachable l w) (Classical.propDecidable _)
      (ElectricalNetwork.slackLiftMatrix G.refBus (G.islandedContSusceptanceMatrix l)⁻¹ v w) 0) 0
theorem liftedRefIslandInvSusceptanceMatrix_def (G : PowerGrid V E) (l : E) :
    G.liftedRefIslandInvSusceptanceMatrix l = Matrix.of fun v w ↦
      @ite _ (G.IsPostRefReachable l v) (Classical.propDecidable _)
        (@ite _ (G.IsPostRefReachable l w) (Classical.propDecidable _)
          (ElectricalNetwork.slackLiftMatrix G.refBus
            (G.islandedContSusceptanceMatrix l)⁻¹ v w) 0) 0 := rfl
@[simp, grind =] theorem liftedRefIslandInvSusceptanceMatrix_apply (G : PowerGrid V E) (l : E)
    (v w : V) : G.liftedRefIslandInvSusceptanceMatrix l v w =
      @ite _ (G.IsPostRefReachable l v) (Classical.propDecidable _)
        (@ite _ (G.IsPostRefReachable l w) (Classical.propDecidable _)
          (ElectricalNetwork.slackLiftMatrix G.refBus
            (G.islandedContSusceptanceMatrix l)⁻¹ v w) 0) 0 := rfl

private lemma liftedRefIslandInv_mulVec_refBus (G : PowerGrid V E) (l : E) (P : V → ℝ) :
    (G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P) G.refBus = 0 := by
  simp only [mulVec, dotProduct, liftedRefIslandInvSusceptanceMatrix_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  split_ifs <;> simp [ElectricalNetwork.slackLiftMatrix_apply]

private lemma liftedRefIslandInv_mulVec_of_not_reachable (G : PowerGrid V E) (l : E) (P : V → ℝ)
    {v : V} (hv : ¬ G.IsPostRefReachable l v) :
    (G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P) v = 0 := by
  classical
  simp only [mulVec, dotProduct, liftedRefIslandInvSusceptanceMatrix_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, zero_mul]

private lemma liftedRefIslandInv_mulVec_of_reachable (G : PowerGrid V E) (l : E) {P : V → ℝ}
    (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0)
    {u : {v : V // v ≠ G.refBus}} (hu : G.IsPostRefReachable l u.1) :
    (G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P) u.1 =
      ((G.islandedContSusceptanceMatrix l)⁻¹ *ᵥ fun w : {v : V // v ≠ G.refBus} ↦ P w.1) u := by
  classical
  let P_red : {v : V // v ≠ G.refBus} → ℝ := fun w ↦ P w.1
  rw [mulVec, dotProduct, G.sum_univ_eq_sum_nonRef
    (fun w ↦ G.liftedRefIslandInvSusceptanceMatrix l u.1 w * P w)
    (by rw [liftedRefIslandInvSusceptanceMatrix_apply]
        split_ifs <;> simp [ElectricalNetwork.slackLiftMatrix_apply])]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [liftedRefIslandInvSusceptanceMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  by_cases h2 : G.IsPostRefReachable l w.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    simp [ElectricalNetwork.slackLiftMatrix_apply, u.2, w.2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    rw [zero_mul, hP_cut w.1 h2, mul_zero]

/-- For every single-branch contingency `l` and every balanced injection `P` vanishing on the
cut-off island, `G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P` solves the full post-contingency
nodal DC power balance on all buses `V`. -/
theorem contFullSusceptanceMatrix_mulVec_liftedRefIslandInv_eq (G : PowerGrid V E) (l : E)
    {P : V → ℝ} (hbal : ∑ v : V, P v = 0)
    (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0) :
    G.contFullSusceptanceMatrix l *ᵥ (G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P) = P := by
  classical
  let P_red : {v : V // v ≠ G.refBus} → ℝ := fun u ↦ P u.1
  let z : {v : V // v ≠ G.refBus} → ℝ := (G.islandedContSusceptanceMatrix l)⁻¹ *ᵥ P_red
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (G.posDef_islandedContSusceptanceMatrix l).isUnit
  have hAz : G.islandedContSusceptanceMatrix l *ᵥ z = P_red := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  set θ_k := G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P
  have hθ_ref : θ_k G.refBus = 0 := G.liftedRefIslandInv_mulVec_refBus l P
  have hθ_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → θ_k v = 0 :=
    fun _ hv ↦ G.liftedRefIslandInv_mulVec_of_not_reachable l P hv
  have hθ_reach : ∀ u : {v : V // v ≠ G.refBus}, G.IsPostRefReachable l u.1 → θ_k u.1 = z u :=
    fun _ hu ↦ G.liftedRefIslandInv_mulVec_of_reachable l hP_cut hu
  have hnonref : ∀ v : V, v ≠ G.refBus → (G.contFullSusceptanceMatrix l *ᵥ θ_k) v = P v := by
    intro v hv
    by_cases hreach : G.IsPostRefReachable l v
    · have hrow : (G.contFullSusceptanceMatrix l *ᵥ θ_k) v =
          (G.islandedContSusceptanceMatrix l *ᵥ z) ⟨v, hv⟩ := by
        rw [mulVec, dotProduct,
          G.sum_univ_eq_sum_nonRef (fun w ↦ G.contFullSusceptanceMatrix l v w * θ_k w)
            (by rw [hθ_ref, mul_zero]), mulVec, dotProduct]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [islandedContSusceptanceMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hreach h]
        by_cases h2 : G.IsPostRefReachable l w.1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, contSusceptanceMatrix_apply, hθ_reach w h2]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, hθ_cut w.1 h2, mul_zero, zero_mul]
      rw [hrow, hAz]
    · rw [hP_cut v hreach, G.contFullSusceptanceMatrix_def l,
        ElectricalNetwork.busSusceptanceMatrix_mulVec_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [contSusceptance_apply]
      by_cases hml : m = l
      · simp [hml]
      · simp only [hml, ↓reduceIte]
        have hiff := G.isPostRefReachable_fromNode_iff_toNode_of_ne hml
        by_cases hm_r : G.IsPostRefReachable l (G.fromNode m)
        · simp [show v ≠ G.fromNode m from fun h ↦ hreach (h ▸ hm_r),
            show v ≠ G.toNode m from fun h ↦ hreach (h ▸ hiff.mp hm_r)]
        · rw [hθ_cut _ hm_r, hθ_cut _ (fun h ↦ hm_r (hiff.mpr h)), sub_self, mul_zero, mul_zero]
  ext v
  by_cases hv : v = G.refBus
  · subst hv
    have hsum0 : ∑ n : V, (G.contFullSusceptanceMatrix l *ᵥ θ_k) n = 0 := by
      rw [G.contFullSusceptanceMatrix_def l]
      exact ElectricalNetwork.sum_busSusceptanceMatrix_mulVec
        G.fromNode G.toNode (G.contSusceptance l) θ_k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.refBus)] at hsum0 hbal
    have herase := Finset.sum_congr (s₁ := Finset.univ.erase G.refBus) rfl
      fun x hx ↦ hnonref x (Finset.ne_of_mem_erase hx)
    linarith
  · exact hnonref v hv

/-- Under single-outage radial separation and zero net injection on the cut-off island,
`G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P` agrees with `G.liftedInvSusceptanceMatrix *ᵥ P` on
every bus in the reference island, and induces identical post-contingency branch flows on all
branches `E`. -/
theorem contLineSusceptance_mulVec_liftedRefIslandInv_eq_ptdf_of_islanded {G : PowerGrid V E}
    {l : E} (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) {P : V → ℝ}
    (hbal : ∑ v : V, P v = 0) (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0) :
    (∀ v : V, G.IsPostRefReachable l v →
        (G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P) v =
          (G.liftedInvSusceptanceMatrix *ᵥ P) v) ∧
      G.contLineSusceptance l *ᵥ (G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P) =
        G.ptdfMatrix *ᵥ P := by
  classical
  set θ_k := G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P
  set θ' := G.liftedInvSusceptanceMatrix *ᵥ P
  have hBk_θk := G.contFullSusceptanceMatrix_mulVec_liftedRefIslandInv_eq l hbal hP_cut
  have hBk_θ' := G.contFullSusceptanceMatrix_mulVec_liftedInv_of_islanded hconn hsep hbal hP_cut
  have hθk_ref : θ_k G.refBus = 0 := G.liftedRefIslandInv_mulVec_refBus l P
  have hθ'_ref : θ' G.refBus = 0 := G.liftedInvSusceptanceMatrix_mulVec_refBus P
  have hθk_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → θ_k v = 0 :=
    fun _ hv ↦ G.liftedRefIslandInv_mulVec_of_not_reachable l P hv
  let d : {v : V // v ≠ G.refBus} → ℝ := fun u ↦
    if G.IsPostRefReachable l u.1 then θ_k u.1 - θ' u.1 else 0
  have hmul_d : G.islandedContSusceptanceMatrix l *ᵥ d = 0 := by
    ext u
    by_cases hu : G.IsPostRefReachable l u.1
    · have hdiff_u : ((G.contFullSusceptanceMatrix l *ᵥ θ_k) u.1 -
          (G.contFullSusceptanceMatrix l *ᵥ θ') u.1) = 0 := by rw [hBk_θk, hBk_θ', sub_self]
      have hrhs : (G.contFullSusceptanceMatrix l *ᵥ (θ_k - θ')) u.1 =
          ∑ w : {v : V // v ≠ G.refBus},
            G.contFullSusceptanceMatrix l u.1 w.1 * (θ_k - θ') w.1 := by
        rw [mulVec, dotProduct, G.sum_univ_eq_sum_nonRef
          (fun w ↦ G.contFullSusceptanceMatrix l u.1 w * (θ_k - θ') w)
          (by simp [hθk_ref, hθ'_ref])]
      rw [Pi.zero_apply, ← hdiff_u, ← Pi.sub_apply, ← Matrix.mulVec_sub, hrhs, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [islandedContSusceptanceMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
      by_cases h2 : G.IsPostRefReachable l w.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        simp only [d, h2, ↓reduceIte, Pi.sub_apply, contSusceptanceMatrix_apply]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        have hentry : G.contFullSusceptanceMatrix l u.1 w.1 = 0 := by
          rw [contFullSusceptanceMatrix_apply]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [contSusceptance_apply]
          by_cases hml : m = l
          · simp [hml]
          · simp only [hml, ↓reduceIte]
            have hiff := G.isPostRefReachable_fromNode_iff_toNode_of_ne hml
            by_cases hm_r : G.IsPostRefReachable l (G.fromNode m)
            · have hzero : G.fullConnectivityMatrix m w.1 = 0 :=
                G.fullConnectivityMatrix_apply_of_ne (fun h ↦ h2 (by rw [h]; exact hm_r))
                  (fun h ↦ h2 (by rw [h]; exact hiff.mp hm_r))
              rw [hzero, mul_zero, mul_zero]
            · rw [G.fullConnectivityMatrix_apply_of_ne (fun h ↦ hm_r (by rw [← h]; exact hu))
                (fun h ↦ hm_r (hiff.mpr (by rw [← h]; exact hu))), zero_mul]
        rw [zero_mul, hentry, zero_mul]
    · rw [Pi.zero_apply, G.islandedContSusceptanceMatrix_mulVec_of_not_reachable l d hu]
      dsimp only [d]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
  have hd_zero : d = 0 :=
    Matrix.mulVec_injective_of_isUnit (G.posDef_islandedContSusceptanceMatrix l).isUnit
      (by rw [hmul_d, mulVec_zero])
  have hagree : ∀ v : V, G.IsPostRefReachable l v → θ_k v = θ' v := fun v hv ↦ by
    by_cases hv_ref : v = G.refBus
    · subst hv_ref; rw [hθk_ref, hθ'_ref]
    · have hdu := congrFun hd_zero ⟨v, hv_ref⟩
      simp only [d, hv, ↓reduceIte, Pi.zero_apply] at hdu; exact sub_eq_zero.mp hdu
  refine ⟨hagree, ?_⟩
  rw [← G.contLineSusceptance_mulVec_liftedInv_eq_ptdf_of_islanded hconn hsep hbal hP_cut]
  ext m
  rw [contLineSusceptance_mulVec_apply, contLineSusceptance_mulVec_apply, contSusceptance_apply]
  split_ifs with hml
  · ring
  · have hiff := G.isPostRefReachable_fromNode_iff_toNode_of_ne hml
    by_cases hm_r : G.IsPostRefReachable l (G.fromNode m)
    · rw [hagree _ hm_r, hagree _ (hiff.mp hm_r)]
    · have hm_to : ¬ G.IsPostRefReachable l (G.toNode m) := fun h ↦ hm_r (hiff.mpr h)
      rw [hθk_cut _ hm_r, hθk_cut _ hm_to,
        G.liftedInv_eq_fromNode_of_not_isPostRefReachable hconn hsep hbal hP_cut hm_r,
        G.liftedInv_eq_fromNode_of_not_isPostRefReachable hconn hsep hbal hP_cut hm_to,
        sub_self, sub_self]

/-- Unified single-outage full-bus PTDF row operator guarded explicitly on
`G.IsPostRefConnected l`: equals `method3FullPTDFRow l m` when post-contingency connected, and
`0` (for `m = l`) or `G.ptdfMatrix m` (for `m ≠ l`) under single-outage radial separation. -/
@[expose] noncomputable def islandedPTDFRow (G : PowerGrid V E) (l m : E) : V → ℝ :=
  @ite _ (G.IsPostRefConnected l) (Classical.propDecidable _)
    (G.method3FullPTDFRow l m) (if m = l then 0 else G.ptdfMatrix m)
theorem islandedPTDFRow_def (G : PowerGrid V E) (l m : E) : G.islandedPTDFRow l m =
    @ite _ (G.IsPostRefConnected l) (Classical.propDecidable _)
      (G.method3FullPTDFRow l m) (if m = l then 0 else G.ptdfMatrix m) := rfl
@[simp, grind =] theorem islandedPTDFRow_apply (G : PowerGrid V E) (l m : E) (v : V) :
    G.islandedPTDFRow l m v = (@ite _ (G.IsPostRefConnected l) (Classical.propDecidable _)
      (G.method3FullPTDFRow l m) (if m = l then 0 else G.ptdfMatrix m)) v := rfl

/-- When `G.IsPostRefConnected l`, `islandedPTDFRow l m` equals `method3FullPTDFRow l m` and row `m`
of `contPTDFMatrix l`. -/
theorem islandedPTDFRow_of_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (m : E) :
    G.islandedPTDFRow l m = G.method3FullPTDFRow l m ∧
      G.islandedPTDFRow l m = G.contPTDFMatrix l m := by
  classical
  have h1 : G.islandedPTDFRow l m = G.method3FullPTDFRow l m := by
    rw [islandedPTDFRow_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpost h)]
  exact ⟨h1, h1.trans (method3FullPTDFRow_eq_contPTDFMatrix_row hpost m)⟩

/-- When `¬ G.IsPostRefConnected l`, `islandedPTDFRow l m` equals `0` on `m = l` and
`G.ptdfMatrix m` on `m ≠ l`. -/
theorem islandedPTDFRow_of_not_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hsep : ¬ G.IsPostRefConnected l) (m : E) :
    G.islandedPTDFRow l m = if m = l then 0 else G.ptdfMatrix m := by
  classical
  rw [islandedPTDFRow_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hsep)]

/-- Under single-outage radial separation, pairing `islandedPTDFRow l m` with any balanced injection
`P` vanishing on the cut-off island produces the exact post-contingency directed flow on every
branch `m`. -/
theorem islandedPTDFRow_dotProduct_eq_flows_of_islanded {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) {P : V → ℝ}
    (hbal : ∑ v : V, P v = 0) (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0) (m : E) :
    G.islandedPTDFRow l m ⬝ᵥ P =
        (G.contLineSusceptance l *ᵥ (G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P)) m ∧
      G.islandedPTDFRow l m ⬝ᵥ P =
        (G.contLineSusceptance l *ᵥ (G.liftedInvSusceptanceMatrix *ᵥ P)) m := by
  have hflow_ref :=
    (G.contLineSusceptance_mulVec_liftedRefIslandInv_eq_ptdf_of_islanded hconn hsep hbal hP_cut).2
  have hflow_pre := G.contLineSusceptance_mulVec_liftedInv_eq_ptdf_of_islanded
    hconn hsep hbal hP_cut
  suffices hdot : G.islandedPTDFRow l m ⬝ᵥ P =
      (G.contLineSusceptance l *ᵥ (G.liftedInvSusceptanceMatrix *ᵥ P)) m by
    exact ⟨by rw [hdot, hflow_pre, hflow_ref], hdot⟩
  rw [islandedPTDFRow_of_not_isPostRefConnected hsep m]; split_ifs with hml
  · subst hml
    rw [zero_dotProduct, G.contLineSusceptance_mulVec_liftedInv_eq_zero_of_islanded
      hconn hsep hbal hP_cut (Or.inl rfl)]
  · rw [hflow_pre]; rfl

/-- Reference-island Method I intermediate reduced voltage angles
`(G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ P_red` after zeroing out cut-off rows and columns in
$\bm{H}^0$. -/
@[expose] noncomputable def islandedMethod1IntermediateAngles (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : {v : V // v ≠ G.refBus} → ℝ :=
  (G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ P_red
theorem islandedMethod1IntermediateAngles_def (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.islandedMethod1IntermediateAngles l P_red = (G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ P_red :=
  rfl
@[simp, grind =] theorem islandedMethod1IntermediateAngles_apply (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) (u : {v : V // v ≠ G.refBus}) :
    G.islandedMethod1IntermediateAngles l P_red u =
      ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ P_red) u := rfl

/-- Reference-island Method I post-contingency reduced bus voltage angles using
`islandedPreSusceptanceMatrix`, `islandedIncidenceVec`, and the strictly positive denominator
`refIslandCapDenom l > 0` (avoiding any `0 / 0` division under single-outage radial separation). -/
@[expose] noncomputable def islandedMethod1Angles (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : {v : V // v ≠ G.refBus} → ℝ :=
  let θ' := G.islandedMethod1IntermediateAngles l P_red
  let δ := (G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l
  θ' + ((G.susceptance l * (G.islandedIncidenceVec l ⬝ᵥ θ')) / G.refIslandCapDenom l) • δ
theorem islandedMethod1Angles_def (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.islandedMethod1Angles l P_red =
      G.islandedMethod1IntermediateAngles l P_red +
        ((G.susceptance l *
            (G.islandedIncidenceVec l ⬝ᵥ G.islandedMethod1IntermediateAngles l P_red)) /
          G.refIslandCapDenom l) •
          ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l) :=
  rfl
@[simp, grind =] theorem islandedMethod1Angles_apply (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) (u : {v : V // v ≠ G.refBus}) :
    G.islandedMethod1Angles l P_red u =
      G.islandedMethod1IntermediateAngles l P_red u +
        ((G.susceptance l *
            (G.islandedIncidenceVec l ⬝ᵥ G.islandedMethod1IntermediateAngles l P_red)) /
          G.refIslandCapDenom l) *
          ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l) u := rfl

/-- Reference-island Method I post-contingency directed branch flows
`contDiagSusceptanceMatrix l *ᵥ (contConnectivityMatrix l *ᵥ islandedMethod1Angles l P_red)`. -/
@[expose] noncomputable def islandedMethod1Flows (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : E → ℝ :=
  G.contDiagSusceptanceMatrix l *ᵥ
    (G.contConnectivityMatrix l *ᵥ G.islandedMethod1Angles l P_red)
theorem islandedMethod1Flows_def (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.islandedMethod1Flows l P_red =
      G.contDiagSusceptanceMatrix l *ᵥ
        (G.contConnectivityMatrix l *ᵥ G.islandedMethod1Angles l P_red) := rfl
@[simp, grind =] theorem islandedMethod1Flows_apply (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) (m : E) :
    G.islandedMethod1Flows l P_red m =
      (G.contDiagSusceptanceMatrix l *ᵥ
        (G.contConnectivityMatrix l *ᵥ G.islandedMethod1Angles l P_red)) m := rfl

/-- Unconditional equivalence between `islandedMethod1Angles` and the direct inverse
`(G.islandedContSusceptanceMatrix l)⁻¹ *ᵥ P_red`, with strictly positive denominator
`refIslandCapDenom l > 0`. -/
theorem islandedMethod1Angles_eq_inv_islandedContSusceptanceMatrix_mulVec (G : PowerGrid V E)
    (l : E) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.islandedMethod1Angles l P_red = (G.islandedContSusceptanceMatrix l)⁻¹ *ᵥ P_red := by
  have hpre := G.posDef_islandedPreSusceptanceMatrix l
  have hsymm_pre : (G.islandedPreSusceptanceMatrix l)⁻¹.IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp hpre.isHermitian).inv
  have hvec : G.islandedIncidenceVec l ᵥ* (G.islandedPreSusceptanceMatrix l)⁻¹ =
      (G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l := by
    ext u; simp only [vecMul, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hsymm_pre.apply u w, mul_comm]
  have hdot : ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l) ⬝ᵥ P_red =
      G.islandedIncidenceVec l ⬝ᵥ ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ P_red) := by
    rw [← hvec, ← Matrix.dotProduct_mulVec]
  rw [inv_islandedContSusceptanceMatrix_eq, Matrix.add_mulVec, Matrix.smul_mulVec,
    islandedMethod1Angles_def, islandedMethod1IntermediateAngles_def]
  congr 1; ext u
  simp only [Pi.smul_apply, mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc,
    ← Finset.mul_sum, smul_eq_mul]
  change ((G.susceptance l *
        (G.islandedIncidenceVec l ⬝ᵥ ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ P_red))) /
      G.refIslandCapDenom l) *
      ((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l) u =
    (G.susceptance l / G.refIslandCapDenom l) *
      (((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l) u *
        (((G.islandedPreSusceptanceMatrix l)⁻¹ *ᵥ G.islandedIncidenceVec l) ⬝ᵥ P_red))
  rw [hdot, div_eq_mul_inv]; ring

/-- On non-separating contingencies (`G.IsPostRefConnected l`), `islandedMethod1Angles` coincides
with `method1Angles` and `method2Angles`. -/
theorem islandedMethod1Angles_of_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.islandedMethod1Angles l P_red = G.method1Angles l P_red ∧
      G.islandedMethod1Angles l P_red = G.method2Angles l P_red := by
  have h2 : G.islandedMethod1Angles l P_red = G.method2Angles l P_red := by
    rw [islandedMethod1Angles_eq_inv_islandedContSusceptanceMatrix_mulVec,
      islandedContSusceptanceMatrix_of_isPostRefConnected hpost, method2Angles_def]
  exact ⟨h2.trans (method1Angles_eq_method2Angles hpost P_red).symm, h2⟩

/-- On non-separating contingencies (`G.IsPostRefConnected l`), `islandedMethod1Flows` coincides
with `method1Flows` and `method2Flows`. -/
theorem islandedMethod1Flows_of_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hpost : G.IsPostRefConnected l) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.islandedMethod1Flows l P_red = G.method1Flows l P_red ∧
      G.islandedMethod1Flows l P_red = G.method2Flows l P_red := by
  have h1 := (islandedMethod1Angles_of_isPostRefConnected hpost P_red).1
  have h2 := (islandedMethod1Angles_of_isPostRefConnected hpost P_red).2
  exact ⟨by rw [islandedMethod1Flows_def, h1, method1Flows_def],
    by rw [islandedMethod1Flows_def, h2, method2Flows_def]⟩

/-- On any non-reference bus disconnected from `G.refBus` after outaging `l`,
`islandedMethod1Angles` evaluates directly to `P_red u` (and hence `0` when `P_red u = 0`). -/
theorem islandedMethod1Angles_of_not_reachable (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) {u : {v : V // v ≠ G.refBus}}
    (hu : ¬ G.IsPostRefReachable l u.1) :
    G.islandedMethod1Angles l P_red u = P_red u := by
  rw [islandedMethod1Angles_eq_inv_islandedContSusceptanceMatrix_mulVec]
  set z := (G.islandedContSusceptanceMatrix l)⁻¹ *ᵥ P_red
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (G.posDef_islandedContSusceptanceMatrix l).isUnit
  have hAz : G.islandedContSusceptanceMatrix l *ᵥ z = P_red := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [← G.islandedContSusceptanceMatrix_mulVec_of_not_reachable l z hu, hAz]

/-- Under single-outage radial separation and zero injection on the cut-off island,
`reducedAngleDiff (G.method1IntermediateAngles P_red) l = 0`, `islandedMethod1Angles` agrees with
`method1IntermediateAngles` on the reference island and vanishes on the cut-off island, and
`islandedMethod1Flows` recovers `ptdfMatrix *ᵥ P` (without evaluating `0 / 0`). -/
theorem method1_eq_ptdf_of_islanded {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) {P : V → ℝ}
    (hbal : ∑ v : V, P v = 0) (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0) :
    let P_red : {v : V // v ≠ G.refBus} → ℝ := fun u ↦ P u.1
    G.reducedAngleDiff (G.method1IntermediateAngles P_red) l = 0 ∧
      (∀ u : {v : V // v ≠ G.refBus},
        (G.IsPostRefReachable l u.1 →
          G.islandedMethod1Angles l P_red u = G.method1IntermediateAngles P_red u) ∧
        (¬ G.IsPostRefReachable l u.1 → G.islandedMethod1Angles l P_red u = 0)) ∧
      G.islandedMethod1Flows l P_red = G.ptdfMatrix *ᵥ P := by
  classical
  intro P_red
  have hdiff0 : G.reducedAngleDiff (G.method1IntermediateAngles P_red) l = 0 := by
    rw [G.reducedAngleDiff_method1IntermediateAngles P l,
      G.liftedInv_fromNode_eq_toNode_of_islanded hconn hsep hbal hP_cut, sub_self]
  have hagree_ref : ∀ u : {v : V // v ≠ G.refBus},
      G.islandedMethod1Angles l P_red u = (G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P) u.1 := by
    intro u
    by_cases hu : G.IsPostRefReachable l u.1
    · rw [islandedMethod1Angles_eq_inv_islandedContSusceptanceMatrix_mulVec,
        ← G.liftedRefIslandInv_mulVec_of_reachable l hP_cut hu]
    · rw [G.islandedMethod1Angles_of_not_reachable l P_red hu,
        G.liftedRefIslandInv_mulVec_of_not_reachable l P hu]
      exact hP_cut u.1 hu
  have hang : ∀ u : {v : V // v ≠ G.refBus},
      (G.IsPostRefReachable l u.1 →
        G.islandedMethod1Angles l P_red u = G.method1IntermediateAngles P_red u) ∧
      (¬ G.IsPostRefReachable l u.1 → G.islandedMethod1Angles l P_red u = 0) := fun u ↦ by
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · rw [hagree_ref u,
        (G.contLineSusceptance_mulVec_liftedRefIslandInv_eq_ptdf_of_islanded
          hconn hsep hbal hP_cut).1 u.1 hu,
        G.liftedInvSusceptanceMatrix_mulVec_of_ne P u.2, method1IntermediateAngles_apply]
    · rw [G.islandedMethod1Angles_of_not_reachable l P_red hu]
      exact hP_cut u.1 hu
  refine ⟨hdiff0, hang, ?_⟩
  rw [islandedMethod1Flows_def, Matrix.mulVec_mulVec,
    ← G.contLineSusceptance_submatrix_eq_mul_contConnectivityMatrix l,
    ← (G.contLineSusceptance_mulVec_liftedRefIslandInv_eq_ptdf_of_islanded
      hconn hsep hbal hP_cut).2]
  ext m
  rw [mulVec, dotProduct, mulVec, dotProduct, G.sum_univ_eq_sum_nonRef
    (fun v ↦ G.contLineSusceptance l m v * (G.liftedRefIslandInvSusceptanceMatrix l *ᵥ P) v)
    (by rw [G.liftedRefIslandInv_mulVec_refBus l P, mul_zero])]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [submatrix_apply, id_eq, hagree_ref u]

end IslandedMatrices

end RadialSeparation

end PowerGrid

/-! ### 5. Source-Errata Counterexamples and Multi-Bus Benchmark Evaluations -/

section CounterexamplesAndBenchmarks

section LiteralFormulas

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Literal intermediate vector `(x_l / H^0[i,j]) • (X^0[:,i] - X^0[:,j])` as printed in the source
statement of Method I. -/
@[expose] noncomputable def literalEq14Delta (G : PowerGrid V E) (l : E)
    (i j : {v : V // v ≠ G.refBus}) : {v : V // v ≠ G.refBus} → ℝ :=
  (G.reactance l / G.susceptanceMatrix i j) • G.immlColDiffReduced l
theorem literalEq14Delta_def (G : PowerGrid V E) (l : E) (i j : {v : V // v ≠ G.refBus}) :
    literalEq14Delta G l i j =
      (G.reactance l / G.susceptanceMatrix i j) • G.immlColDiffReduced l := rfl
@[simp, grind =] theorem literalEq14Delta_apply (G : PowerGrid V E) (l : E)
    (i j u : {v : V // v ≠ G.refBus}) : literalEq14Delta G l i j u =
      (G.reactance l / G.susceptanceMatrix i j) * G.immlColDiffReduced l u := rfl

/-- Literal reduced angle formula using `literalEq14Delta`. -/
@[expose]
noncomputable def literalEq13Angles (G : PowerGrid V E) (l : E) (i j : {v : V // v ≠ G.refBus})
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : {v : V // v ≠ G.refBus} → ℝ :=
  let θ' := G.method1IntermediateAngles P_red; let δ := literalEq14Delta G l i j
  θ' - ((θ' i - θ' j) / ((G.susceptanceMatrix i j)⁻¹ + δ i - δ j)) • δ
theorem literalEq13Angles_def (G : PowerGrid V E) (l : E) (i j : {v : V // v ≠ G.refBus})
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : literalEq13Angles G l i j P_red =
      let θ' := G.method1IntermediateAngles P_red; let δ := literalEq14Delta G l i j
      θ' - ((θ' i - θ' j) / ((G.susceptanceMatrix i j)⁻¹ + δ i - δ j)) • δ := rfl
@[simp, grind =] theorem literalEq13Angles_apply (G : PowerGrid V E) (l : E)
    (i j : {v : V // v ≠ G.refBus}) (P_red : {v : V // v ≠ G.refBus} → ℝ)
    (u : {v : V // v ≠ G.refBus}) : literalEq13Angles G l i j P_red u =
      let θ' := G.method1IntermediateAngles P_red; let δ := literalEq14Delta G l i j
      θ' u - ((θ' i - θ' j) / ((G.susceptanceMatrix i j)⁻¹ + δ i - δ j)) * δ u := rfl

/-- Literal Method III scalar sensitivity factor with leading denominator term `1 / x_l`. -/
@[expose] noncomputable def literalEq19Alpha (G : PowerGrid V E) (l m : E) : ℝ :=
  ((G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode m) -
      G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode m)) -
    (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode m) -
      G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode m))) /
    ((G.reactance l)⁻¹ + (G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode l) -
      G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode l)) -
      (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode l) -
        G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode l)))
theorem literalEq19Alpha_def (G : PowerGrid V E) (l m : E) : literalEq19Alpha G l m =
    ((G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode m) -
        G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode m)) -
      (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode m) -
        G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode m))) /
      ((G.reactance l)⁻¹ + (G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode l) -
        G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode l)) -
        (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode l) -
          G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode l))) := rfl
@[simp, grind =] theorem literalEq19Alpha_apply (G : PowerGrid V E) (l m : E) :
    literalEq19Alpha G l m =
      ((G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode m) -
          G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode m)) -
        (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode m) -
          G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode m))) /
        ((G.reactance l)⁻¹ + (G.liftedInvSusceptanceMatrix (G.fromNode l) (G.toNode l) -
          G.liftedInvSusceptanceMatrix (G.fromNode l) (G.fromNode l)) -
          (G.liftedInvSusceptanceMatrix (G.toNode l) (G.toNode l) -
            G.liftedInvSusceptanceMatrix (G.toNode l) (G.fromNode l))) := rfl

/-- Literal Method III reduced row formula with leading factor `x_m` and `literalEq19Alpha`. -/
@[expose] noncomputable def literalEq18PTDFRow (G : PowerGrid V E) (l m : E) :
    {v : V // v ≠ G.refBus} → ℝ :=
  fun u ↦ G.reactance m * ((G.liftedInvSusceptanceMatrix u.1 (G.fromNode m) -
      G.liftedInvSusceptanceMatrix u.1 (G.toNode m)) -
    literalEq19Alpha G l m * (G.liftedInvSusceptanceMatrix u.1 (G.fromNode l) -
      G.liftedInvSusceptanceMatrix u.1 (G.toNode l)))
theorem literalEq18PTDFRow_def (G : PowerGrid V E) (l m : E) : literalEq18PTDFRow G l m =
    fun u ↦ G.reactance m * ((G.liftedInvSusceptanceMatrix u.1 (G.fromNode m) -
        G.liftedInvSusceptanceMatrix u.1 (G.toNode m)) -
      literalEq19Alpha G l m * (G.liftedInvSusceptanceMatrix u.1 (G.fromNode l) -
        G.liftedInvSusceptanceMatrix u.1 (G.toNode l))) := rfl
@[simp, grind =] theorem literalEq18PTDFRow_apply (G : PowerGrid V E) (l m : E)
    (u : {v : V // v ≠ G.refBus}) : literalEq18PTDFRow G l m u =
      G.reactance m * ((G.liftedInvSusceptanceMatrix u.1 (G.fromNode m) -
          G.liftedInvSusceptanceMatrix u.1 (G.toNode m)) -
        literalEq19Alpha G l m * (G.liftedInvSusceptanceMatrix u.1 (G.fromNode l) -
          G.liftedInvSusceptanceMatrix u.1 (G.toNode l))) := rfl

end LiteralFormulas

/-- Dimensional incompatibility witness for literal Method IV (`Φ^k[m,:] · Ψ^k`) on the three-bus
triangle grid: each row of `contConnectivityMatrix` has length `2` (`N - 1 = 2`), whereas
`contDiagSusceptanceMatrix` is `3 × 3` (`B = 3`). -/
theorem triangleGrid_method4_dim_mismatch :
    let G := triangleGrid 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    Fintype.card {v : Fin 3 // v ≠ G.refBus} = 2 ∧ Fintype.card (Fin 3) = 3 ∧
      Fintype.card {v : Fin 3 // v ≠ G.refBus} ≠ Fintype.card (Fin 3) := by
  refine ⟨?_, rfl, ?_⟩ <;> decide

private lemma sum_nonRef_triangle (c : ℝ) (hc : 0 < c)
    (f : {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus} → ℝ) :
    ∑ u : {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus}, f u =
      f ⟨1, (by decide : (1 : Fin 3) ≠ 0)⟩ + f ⟨2, (by decide : (2 : Fin 3) ≠ 0)⟩ := by
  let r := (triangleGrid c c c hc hc hc).refBus
  have hr : r = 0 := rfl
  let g : Fin 3 → ℝ := fun v ↦ if hv : v ≠ r then f ⟨v, hv⟩ else 0
  have hg0 : g 0 = 0 := by simp [g, hr]
  have h1 : ∑ v : Fin 3, g v = ∑ u : {v : Fin 3 // v ≠ r}, g u.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), show g r = 0 by simp [g], zero_add]
    exact Finset.sum_subtype (Finset.univ.erase r) (p := (· ≠ r)) (fun x ↦ by simp) g
  have h2 : ∑ u : {v : Fin 3 // v ≠ r}, g u.1 = ∑ u : {v : Fin 3 // v ≠ r}, f u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [g]; split_ifs with h <;> [rfl; exact absurd u.2 h]
  have hg1 : g 1 = f ⟨1, (by decide : (1 : Fin 3) ≠ 0)⟩ := by
    dsimp only [g]; exact dite_eq_left_iff.mpr fun h ↦ absurd (by decide : (1 : Fin 3) ≠ 0) h
  have hg2 : g 2 = f ⟨2, (by decide : (2 : Fin 3) ≠ 0)⟩ := by
    dsimp only [g]; exact dite_eq_left_iff.mpr fun h ↦ absurd (by decide : (2 : Fin 3) ≠ 0) h
  rw [← h2, ← h1, Fin.sum_univ_three, hg0, zero_add, hg1, hg2]

private lemma uniform_triangleGrid_susceptanceMatrix (c : ℝ) (hc : 0 < c)
    (u w : {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus}) :
    (triangleGrid c c c hc hc hc).susceptanceMatrix u w = if u = w then 2 * c⁻¹ else -c⁻¹ := by
  rcases u with ⟨u, hu⟩; rcases w with ⟨w, hw⟩
  rw [PowerGrid.susceptanceMatrix_apply, PowerGrid.fullSusceptanceMatrix_apply, Fin.sum_univ_three]
  fin_cases u <;> fin_cases w
  all_goals try exact absurd rfl hu
  all_goals try exact absurd rfl hw
  all_goals simp [PowerGrid.fullConnectivityMatrix_apply]
  all_goals ring

private lemma uniform_triangleGrid_invSusceptanceMatrix (c : ℝ) (hc : 0 < c)
    (u w : {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus}) :
    (triangleGrid c c c hc hc hc).invSusceptanceMatrix u w =
      if u = w then 2 * c / 3 else c / 3 := by
  have hc_ne : c ≠ 0 := hc.ne'
  let B : Matrix {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus}
      {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus} ℝ :=
    fun a b ↦ if a = b then 2 * c / 3 else c / 3
  have hmul : (triangleGrid c c c hc hc hc).susceptanceMatrix * B = 1 := by
    ext a b; rw [Matrix.mul_apply, sum_nonRef_triangle c hc]
    rw [uniform_triangleGrid_susceptanceMatrix c hc, uniform_triangleGrid_susceptanceMatrix c hc]
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    fin_cases a <;> fin_cases b
    all_goals try exact absurd rfl ha
    all_goals try exact absurd rfl hb
    all_goals simp [B, Matrix.one_apply, Subtype.ext_iff]
    all_goals field_simp
    all_goals norm_num
  rw [PowerGrid.invSusceptanceMatrix_apply, Matrix.inv_eq_right_inv hmul]

private lemma uniform_triangleGrid_invContSusceptanceMatrix_two (c : ℝ) (hc : 0 < c)
    (u w : {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus}) :
    ((triangleGrid c c c hc hc hc).contSusceptanceMatrix 2)⁻¹ u w =
      if u = w then c else 0 := by
  have hc_ne : c ≠ 0 := hc.ne'
  let B : Matrix {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus}
      {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus} ℝ :=
    fun a b ↦ if a = b then c else 0
  have hcont : ∀ a b : {v : Fin 3 // v ≠ (triangleGrid c c c hc hc hc).refBus},
      (triangleGrid c c c hc hc hc).contSusceptanceMatrix 2 a b = if a = b then c⁻¹ else 0 := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [PowerGrid.contSusceptanceMatrix_apply, PowerGrid.contFullSusceptanceMatrix_apply,
      Fin.sum_univ_three]
    fin_cases a <;> fin_cases b
    all_goals try exact absurd rfl ha
    all_goals try exact absurd rfl hb
    all_goals simp [PowerGrid.fullConnectivityMatrix_apply, PowerGrid.contSusceptance_apply]
  have hmul : (triangleGrid c c c hc hc hc).contSusceptanceMatrix 2 * B = 1 := by
    ext a b; rw [Matrix.mul_apply, sum_nonRef_triangle c hc, hcont, hcont]
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    fin_cases a <;> fin_cases b
    all_goals try exact absurd rfl ha
    all_goals try exact absurd rfl hb
    all_goals simp [B, Matrix.one_apply, Subtype.ext_iff]
    all_goals field_simp
  rw [Matrix.inv_eq_right_inv hmul]

/-- **Compiling Counterexample to Literal Method I (`arXiv:2407.14124v1`, Eqs. (15)--(16))**: on the
unit-reactance three-bus triangle grid (`x = 1`), outaging branch `2` (`1 → 2`) under balanced
injection `P = ![-1, 1, 0]` satisfies all standing assumptions (`IsRefConnected`,
`IsPostRefConnected 2`, distinct non-reference endpoints `1 ≠ 2`, unique branch between `1` and `2`,
nonzero `H^0[1,2] = -1`, nonzero literal denominator `-5/3`), yet literal Eqs. (15)--(16) evaluate
to `3/5` at bus `1` whereas the true post-contingency angle (`method2Angles` = `method1Angles` =
`repairedEq13Angles`) at bus `1` is `1`. -/
theorem literalEq13Eq14_counterexample_triangleGrid :
    let G := triangleGrid 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    let i : {v : Fin 3 // v ≠ G.refBus} := ⟨1, by decide⟩
    let j : {v : Fin 3 // v ≠ G.refBus} := ⟨2, by decide⟩
    let P : Fin 3 → ℝ := ![-1, 1, 0]
    let P_red : {v : Fin 3 // v ≠ G.refBus} → ℝ := fun u ↦ P u.1
    G.IsRefConnected ∧ G.IsPostRefConnected 2 ∧ i ≠ j ∧
      i.1 = G.fromNode 2 ∧ j.1 = G.toNode 2 ∧ ∑ v : Fin 3, P v = 0 ∧
      G.susceptanceMatrix i j = -1 ∧
      (G.susceptanceMatrix i j)⁻¹ + literalEq14Delta G 2 i j i -
        literalEq14Delta G 2 i j j = -5 / 3 ∧
      G.method2Angles 2 P_red i = 1 ∧ G.method1Angles 2 P_red i = 1 ∧
      G.repairedEq13Angles 2 i j P_red i = 1 ∧
      literalEq13Angles G 2 i j P_red i = 3 / 5 ∧
      literalEq13Angles G 2 i j P_red ≠ G.method2Angles 2 P_red := by
  intro G i j P P_red
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hpost : G.IsPostRefConnected 2 := triangleGrid_isPostRefConnected 1 1 1 h1 h1 h1 2
  have hconn : G.IsRefConnected := triangleGrid_isRefConnected 1 1 1 h1 h1 h1
  have hij : i ≠ j := by decide
  have hji : j ≠ i := by decide
  have hHij : G.susceptanceMatrix i j = -1 := by
    rw [uniform_triangleGrid_susceptanceMatrix 1 h1 i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    norm_num
  have hX : ∀ u w : {v : Fin 3 // v ≠ G.refBus},
      G.invSusceptanceMatrix u w = if u = w then 2 / 3 else 1 / 3 := fun u w ↦ by
    have h := uniform_triangleGrid_invSusceptanceMatrix 1 h1 u w; norm_num at h; exact h
  have hXk : ∀ u w : {v : Fin 3 // v ≠ G.refBus},
      (G.contSusceptanceMatrix 2)⁻¹ u w = if u = w then 1 else 0 :=
    uniform_triangleGrid_invContSusceptanceMatrix_two 1 h1
  have hf2 : G.fromNode 2 = 1 := rfl
  have ht2 : G.toNode 2 = 2 := rfl
  have hbi_i : G.branchIncidenceVec 2 i = 1 := by
    rw [PowerGrid.branchIncidenceVec_apply, PowerGrid.connectivityMatrix_apply,
      PowerGrid.fullConnectivityMatrix_apply, hf2, ht2]
    change (if (1 : Fin 3) = 1 then (1 : ℝ) else 0) - (if (1 : Fin 3) = 2 then 1 else 0) = 1
    norm_num
  have hbi_j : G.branchIncidenceVec 2 j = -1 := by
    rw [PowerGrid.branchIncidenceVec_apply, PowerGrid.connectivityMatrix_apply,
      PowerGrid.fullConnectivityMatrix_apply, hf2, ht2]
    change (if (2 : Fin 3) = 1 then (1 : ℝ) else 0) - (if (2 : Fin 3) = 2 then 1 else 0) = -1
    norm_num
  have hcol_i : G.immlColDiffReduced 2 i = 1 / 3 := by
    rw [PowerGrid.immlColDiffReduced_apply, mulVec, dotProduct, sum_nonRef_triangle 1 h1]
    change G.invSusceptanceMatrix i i * G.branchIncidenceVec 2 i +
      G.invSusceptanceMatrix i j * G.branchIncidenceVec 2 j = 1 / 3
    rw [hX, hX, hbi_i, hbi_j]; simp [hij]; norm_num
  have hcol_j : G.immlColDiffReduced 2 j = -1 / 3 := by
    rw [PowerGrid.immlColDiffReduced_apply, mulVec, dotProduct, sum_nonRef_triangle 1 h1]
    change G.invSusceptanceMatrix j i * G.branchIncidenceVec 2 i +
      G.invSusceptanceMatrix j j * G.branchIncidenceVec 2 j = -1 / 3
    rw [hX, hX, hbi_i, hbi_j]; simp [hji]; norm_num
  have hPi : P_red i = 1 := rfl
  have hPj : P_red j = 0 := rfl
  have hθ'_i : G.method1IntermediateAngles P_red i = 2 / 3 := by
    rw [PowerGrid.method1IntermediateAngles_apply, mulVec, dotProduct, sum_nonRef_triangle 1 h1]
    change G.invSusceptanceMatrix i i * P_red i + G.invSusceptanceMatrix i j * P_red j = 2 / 3
    rw [hX, hX, hPi, hPj]; simp
  have hθ'_j : G.method1IntermediateAngles P_red j = 1 / 3 := by
    rw [PowerGrid.method1IntermediateAngles_apply, mulVec, dotProduct, sum_nonRef_triangle 1 h1]
    change G.invSusceptanceMatrix j i * P_red i + G.invSusceptanceMatrix j j * P_red j = 1 / 3
    rw [hX, hX, hPi, hPj]; simp [hji]
  have hm2 : G.method2Angles 2 P_red i = 1 := by
    rw [PowerGrid.method2Angles_apply, mulVec, dotProduct, sum_nonRef_triangle 1 h1]
    change (G.contSusceptanceMatrix 2)⁻¹ i i * P_red i +
      (G.contSusceptanceMatrix 2)⁻¹ i j * P_red j = 1
    rw [hXk, hXk, hPi, hPj]; simp
  have hm1 : G.method1Angles 2 P_red i = 1 := by
    rw [PowerGrid.method1Angles_eq_method2Angles hpost P_red, hm2]
  have hrep : G.repairedEq13Angles 2 i j P_red i = 1 := by
    rw [(PowerGrid.repairedEq13Angles_eq_method1Angles hij rfl rfl hpost P_red).2, hm1]
  have hr2 : G.reactance 2 = 1 := rfl
  have hlit_den : (G.susceptanceMatrix i j)⁻¹ + literalEq14Delta G 2 i j i -
      literalEq14Delta G 2 i j j = -5 / 3 := by
    rw [literalEq14Delta_apply, literalEq14Delta_apply, hHij, hcol_i, hcol_j, hr2]; norm_num
  have hlit_val : literalEq13Angles G 2 i j P_red i = 3 / 5 := by
    rw [literalEq13Angles_apply]; dsimp only
    rw [hlit_den, hθ'_i, hθ'_j, literalEq14Delta_apply, hHij, hcol_i, hr2]; norm_num
  refine ⟨hconn, hpost, hij, rfl, rfl, by simp [P, Fin.sum_univ_three], hHij, hlit_den, hm2, hm1,
    hrep, hlit_val, fun h ↦ ?_⟩
  have hi_eq := congrFun h i; rw [hlit_val, hm2] at hi_eq; norm_num at hi_eq

private lemma liftedInvSusceptanceMatrix_of_ne {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : PowerGrid V E) {i j : V} (hi : i ≠ G.refBus)
    (hj : j ≠ G.refBus) :
    G.liftedInvSusceptanceMatrix i j = G.invSusceptanceMatrix ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [PowerGrid.liftedInvSusceptanceMatrix_apply]
  split_ifs
  rfl

/-- **Compiling Counterexample to Literal Method III (`arXiv:2407.14124v1`, Eqs. (20)--(21))**: on
the uniform reactance-`2` three-bus triangle grid (`x = 2`), outaging branch `2` (`1 → 2`) and
monitoring active branch `0` (`1 → 0`, `0 ≠ 2`) satisfies all standing assumptions
(`IsRefConnected`, `IsPostRefConnected 2`, nonzero literal denominator `-5/6`), yet literal
Eqs. (20)--(21) evaluate at bus `1` to `8/5` whereas the true post-contingency PTDF entry
(`contReducedPTDFMatrix` = `method4PTDFRow` = `method3PTDFRow`) is `1`. -/
theorem literalEq18Eq19_counterexample_triangleGrid :
    let G := triangleGrid 2 2 2 (by norm_num) (by norm_num) (by norm_num)
    let u₁ : {v : Fin 3 // v ≠ G.refBus} := ⟨1, by decide⟩
    G.IsRefConnected ∧ G.IsPostRefConnected 2 ∧ (0 : Fin 3) ≠ 2 ∧
      (G.reactance 2)⁻¹ +
          (G.liftedInvSusceptanceMatrix (G.fromNode 2) (G.toNode 2) -
            G.liftedInvSusceptanceMatrix (G.fromNode 2) (G.fromNode 2)) -
          (G.liftedInvSusceptanceMatrix (G.toNode 2) (G.toNode 2) -
            G.liftedInvSusceptanceMatrix (G.toNode 2) (G.fromNode 2)) = -5 / 6 ∧
      G.contReducedPTDFMatrix 2 0 u₁ = 1 ∧ G.method4PTDFRow 2 0 u₁ = 1 ∧
      G.method3PTDFRow 2 0 u₁ = 1 ∧ literalEq18PTDFRow G 2 0 u₁ = 8 / 5 ∧
      literalEq18PTDFRow G 2 0 ≠ G.contReducedPTDFMatrix 2 0 := by
  intro G u₁
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpost : G.IsPostRefConnected 2 := triangleGrid_isPostRefConnected 2 2 2 h2 h2 h2 2
  have hconn : G.IsRefConnected := triangleGrid_isRefConnected 2 2 2 h2 h2 h2
  have hX : ∀ u w : {v : Fin 3 // v ≠ G.refBus},
      G.invSusceptanceMatrix u w = if u = w then 4 / 3 else 2 / 3 := fun u w ↦ by
    have h := uniform_triangleGrid_invSusceptanceMatrix 2 h2 u w; norm_num at h; exact h
  have href : G.refBus = 0 := rfl
  have h1ne : (1 : Fin 3) ≠ G.refBus := by rw [href]; decide
  have h2ne : (2 : Fin 3) ≠ G.refBus := by rw [href]; decide
  have h12_ne : (1 : Fin 3) ≠ 2 := by decide
  have h21_ne : (2 : Fin 3) ≠ 1 := by decide
  have hf2 : G.fromNode 2 = 1 := rfl; have ht2 : G.toNode 2 = 2 := rfl
  have hf0 : G.fromNode 0 = 1 := rfl; have ht0 : G.toNode 0 = 0 := rfl
  have hr2 : G.reactance 2 = 2 := rfl; have hr0 : G.reactance 0 = 2 := rfl
  have hX11 : G.liftedInvSusceptanceMatrix 1 1 = 4 / 3 := by
    rw [liftedInvSusceptanceMatrix_of_ne G h1ne h1ne, hX]; rfl
  have hX12 : G.liftedInvSusceptanceMatrix 1 2 = 2 / 3 := by
    rw [liftedInvSusceptanceMatrix_of_ne G h1ne h2ne, hX,
      ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) h12_ne]
  have hX21 : G.liftedInvSusceptanceMatrix 2 1 = 2 / 3 := by
    rw [liftedInvSusceptanceMatrix_of_ne G h2ne h1ne, hX,
      ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) h21_ne]
  have hX22 : G.liftedInvSusceptanceMatrix 2 2 = 4 / 3 := by
    rw [liftedInvSusceptanceMatrix_of_ne G h2ne h2ne, hX]; rfl
  have hX10 : G.liftedInvSusceptanceMatrix 1 0 = 0 := by
    rw [← href, G.liftedInvSusceptanceMatrix_refBus_right]
  have hX20 : G.liftedInvSusceptanceMatrix 2 0 = 0 := by
    rw [← href, G.liftedInvSusceptanceMatrix_refBus_right]
  have hu₁_val : u₁.1 = 1 := rfl
  have hm3 : G.method3PTDFRow 2 0 u₁ = 1 := by
    rw [PowerGrid.method3PTDFRow_apply, PowerGrid.immlColDiff_apply, PowerGrid.immlColDiff_apply,
      PowerGrid.method3Alpha_apply, PowerGrid.immlReactanceDenom_eq_liftedInv_form,
      PowerGrid.susceptance_apply, hu₁_val, hf0, ht0, hf2, ht2, hr0, hr2, hX11, hX12, hX21, hX22,
      hX10, hX20]
    split_ifs with h02 <;> [exact absurd h02 (by decide : (0 : Fin 3) ≠ 2); norm_num]
  have hcont_ptdf : G.contReducedPTDFMatrix 2 0 u₁ = 1 := by
    rw [← PowerGrid.method3PTDFRow_eq_contReducedPTDFMatrix_row hpost 0, hm3]
  have hm4 : G.method4PTDFRow 2 0 u₁ = 1 := by
    rw [PowerGrid.method4PTDFRow_eq_contReducedPTDFMatrix_row, hcont_ptdf]
  have hlit_den : (G.reactance 2)⁻¹ +
      (G.liftedInvSusceptanceMatrix (G.fromNode 2) (G.toNode 2) -
        G.liftedInvSusceptanceMatrix (G.fromNode 2) (G.fromNode 2)) -
      (G.liftedInvSusceptanceMatrix (G.toNode 2) (G.toNode 2) -
        G.liftedInvSusceptanceMatrix (G.toNode 2) (G.fromNode 2)) = -5 / 6 := by
    rw [hf2, ht2, hr2, hX11, hX12, hX21, hX22]; norm_num
  have hlit_val : literalEq18PTDFRow G 2 0 u₁ = 8 / 5 := by
    rw [literalEq18PTDFRow_apply, literalEq19Alpha_apply, hlit_den, hu₁_val, hf0, ht0, hf2, ht2,
      hr0, hX11, hX12, hX21, hX10, hX20]; norm_num
  refine ⟨hconn, hpost, by decide, hlit_den, hcont_ptdf, hm4, hm3, hlit_val, fun h ↦ ?_⟩
  have hu₁_eq := congrFun h u₁; rw [hlit_val, hcont_ptdf] at hu₁_eq; norm_num at hu₁_eq

/-- Concrete verification on `fourBusLoopRadialGrid` under meshed loop outage `l = 2`: strict
positivity of the Sherman–Morrison reactance denominator and four-method agreement across Methods
I--IV. -/
theorem fourBusLoopRadialGrid_meshed_outage_methods_equiv
    (P_red : {v : Fin 4 // v ≠ fourBusLoopRadialGrid.refBus} → ℝ) :
    0 < fourBusLoopRadialGrid.immlReactanceDenom 2 ∧
      fourBusLoopRadialGrid.method1Angles 2 P_red =
        fourBusLoopRadialGrid.method2Angles 2 P_red ∧
      fourBusLoopRadialGrid.method1Flows 2 P_red =
        fourBusLoopRadialGrid.method2Flows 2 P_red ∧
      ∀ m : Fin 4,
        fourBusLoopRadialGrid.method3PTDFRow 2 m = fourBusLoopRadialGrid.method4PTDFRow 2 m := by
  have h := PowerGrid.methods_one_two_three_four_equiv
    fourBusLoopRadialGrid_isPostRefConnected_two P_red
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1⟩

/-- Concrete verification on `fourBusLoopRadialGrid` under radial spur outage `l = 3`: vanishing of
the full-network reactance denominator, positive definiteness of `refIslandSusceptanceMatrix 3`,
strict positivity of `refIslandCapDenom 3`, and exact post-contingency flow recovery across all four
branches via both `islandedPTDFRow` and `liftedRefIslandInvSusceptanceMatrix`. -/
theorem fourBusLoopRadialGrid_radial_outage_separation_equiv :
    let G := fourBusLoopRadialGrid
    let P : Fin 4 → ℝ := ![-1, 1, 0, 0]
    G.immlReactanceDenom 3 = 0 ∧ (G.refIslandSusceptanceMatrix 3).PosDef ∧
      0 < G.refIslandCapDenom 3 ∧
      (∀ m : Fin 4, G.islandedPTDFRow 3 m ⬝ᵥ P =
        (G.contLineSusceptance 3 *ᵥ (G.liftedRefIslandInvSusceptanceMatrix 3 *ᵥ P)) m) ∧
      G.contLineSusceptance 3 *ᵥ (G.liftedRefIslandInvSusceptanceMatrix 3 *ᵥ P) =
        G.ptdfMatrix *ᵥ P := by
  intro G P
  have hbal : ∑ v : Fin 4, P v = 0 := by simp [P, Fin.sum_univ_four]
  have hP_cut : ∀ v : Fin 4, ¬ G.IsPostRefReachable 3 v → P v = 0 := by
    intro v hv
    rcases rfl : not_not.mp ((fourBusLoopRadialGrid_isPostRefReachable_three_iff v).not.mp hv)
    rfl
  exact ⟨PowerGrid.immlReactanceDenom_eq_zero_of_not_isPostRefConnected
      fourBusLoopRadialGrid_isRefConnected fourBusLoopRadialGrid_not_isPostRefConnected_three,
    G.posDef_refIslandSusceptanceMatrix 3, G.refIslandCapDenom_pos 3,
    fun m ↦ (PowerGrid.islandedPTDFRow_dotProduct_eq_flows_of_islanded
      fourBusLoopRadialGrid_isRefConnected fourBusLoopRadialGrid_not_isPostRefConnected_three
      hbal hP_cut m).1,
    (PowerGrid.contLineSusceptance_mulVec_liftedRefIslandInv_eq_ptdf_of_islanded
      fourBusLoopRadialGrid_isRefConnected fourBusLoopRadialGrid_not_isPostRefConnected_three
      hbal hP_cut).2⟩

end CounterexamplesAndBenchmarks

end Papers.arxiv_2407_14124
