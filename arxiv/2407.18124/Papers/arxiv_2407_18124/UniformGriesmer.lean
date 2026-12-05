module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk D. L. Hollmann, Martin Puškin,
   Ago-Erik Riet, "PIR Codes, Unequal-Data-Demand Codes, and the Griesmer Bound",
   arXiv:2407.18124 (v1), https://arxiv.org/abs/2407.18124. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18124.ILPBound
public import Papers.arxiv_2407_18124.PIRCodes
public import Papers.arxiv_2407_18124.ProjectiveILP

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# Uniform Griesmer-Bound Derivations and UEP–ILP Equivalence

Feasibility of generator-matrix column multiplicities of linear unequal-data-demand (UDD) PIR
codes, linear codes, and linear unequal error protection (UEP) codes for `ILP(T)`, uniform
derivations of the PIR, classical, and UEP Griesmer bounds from the `ILP(T)` lower bound, and
the converse matrix construction and UEP–ILP equivalence under standard Lean axioms.

## Main definitions and results

* `exists_mem_notMem_orthHyperplane_of_isRecoverySet`, `udd_pir_le_outsideSum_colMult`,
  `udd_pir_le_outsideSum_colMult_of_antitone`, `udd_pir_isILPFeasible_colMult`,
  `ilpOpt_le_card_sub_colMult_zero_of_isLinearUDDPIR`, `ilpOpt_le_card_of_isLinearUDDPIR`:
  hyperplane-outside column bounds, `ILP(T)` feasibility, and blocklength bounds via `ilpOpt`.
* `uepGriesmerBound_le_ilpOpt`, `udd_pir_griesmer_sub_colMult_zero_via_ilp`,
  `udd_pir_griesmer_via_ilp`, `udd_pir_griesmer_general_via_ilp`,
  `linear_pir_griesmer_via_ilp`: second proof of the UDD PIR Griesmer bound via `ILP(T)`.
* `le_hammingMinDist_iff_forall_ne_zero_outsideSum`,
  `le_hammingMinDist_iff_isILPFeasible_const`,
  `le_hammingMinDist_iff_card_col_in_orthHyperplane_add_le`, `linear_code_griesmer_via_ilp`:
  hyperplane characterizations of minimum distance and classical Griesmer bound from `ILP(T)`.
* `uep_outsideSum_colMult_chain`, `uep_isILPFeasible_colMult`,
  `uep_griesmer_sub_colMult_zero_via_ilp`, `uep_griesmer_via_ilp`,
  `uep_griesmer_via_ilp_of_antitone`: UEP column feasibility and UEP Griesmer bound via `ILP`.
* `ilpColEquiv`, `matrixOfILP`, `colMult_matrixOfILP_nonzero`, `colMult_matrixOfILP_zero`,
  `le_matrixSepVec_matrixOfILP`, `sInf_matrix_uep_length_eq_ilpOpt`,
  `linearIndependent_row_matrixOfILP_of_pos`, `sInf_fullRank_uep_length_eq_ilpOpt`,
  `ilpOpt_zmod_two_two_zero`, `three_le_of_fullRank_uep_two_zero`,
  `sInf_fullRank_uep_length_two_zero`: converse generator matrix from `ILP(T)`, minimum-length
  equivalence on matrices and full-row-rank codes with positive demands, and `T = ![2, 0]`
  full-row-rank separation.
* `ternaryPIRMatrix`, `joint_nonvacuity_binary_three_two`, `joint_nonvacuity_ternary_two_two`:
  binary and ternary joint non-vacuity and sharpness benchmarks.

## Source correspondence

* `arXiv:2407.18124v1`, Section 7: Theorem 7.1 (Equation (4)) and `n ≥ n - n_0 ≥ μ(T)`
  (`ILP(T)`, Equation (5)), combined with Section 8 Theorem 8.1 (Equation (9)) to give the
  second proof of Theorem 6.2.
* `arXiv:2407.18124v1`, Section 9: uniform derivations of the classical linear code Griesmer
  bound and linear UEP Griesmer bound from `ILP(T)`, together with the converse construction
  and UEP–ILP minimum-length equivalence.
-/

public section

namespace Papers.arxiv_2407_18124

open Function TauCeti
open PaperLib.CodingTheory
open scoped Matrix

/-- Decidable membership in `orthHyperplane a` when equality on `F` is decidable. -/
scoped instance instDecidableMemOrthHyperplane {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (a : Fin k → F) : DecidablePred (· ∈ orthHyperplane a) :=
  fun v ↦ decidable_of_iff (a ⬝ᵥ v = 0) mem_orthHyperplane.symm

/-! ### Column multiplicities and `ILP(T)` feasibility of linear UDD PIR codes -/

/-- For any `k × |ι|` matrix `G`, `ilpObj` of its nonzero column multiplicities equals
`|ι| - colMult G 0`. -/
theorem ilpObj_colMult_eq_card_sub_colMult_zero {F ι : Type*} [Zero F] [Fintype F]
    [DecidableEq F] [Fintype ι] {k : ℕ} (G : Matrix (Fin k) ι F) :
    ilpObj (fun v : NonzeroVec F k ↦ colMult G v.1) = Fintype.card ι - colMult G 0 := by
  have hsum := sum_colMult_nonzero_add_zero G; rw [ilpObj_apply]; omega

/-- If `u j ≠ 0`, every recovery set `R` for symbol `j` of `G` contains `l ∈ R` with
`G.col l ∉ orthHyperplane u`. -/
theorem exists_mem_notMem_orthHyperplane_of_isRecoverySet {F ι : Type*} [Field F] {k : ℕ}
    {G : Matrix (Fin k) ι F} {j : Fin k} {R : Finset ι} {u : Fin k → F}
    (hu : u j ≠ 0) (hR : IsRecoverySet G j R) :
    ∃ l ∈ R, G.col l ∉ orthHyperplane u := by
  by_contra! hall
  have hsub : G.col '' (R : Set ι) ⊆ (orthHyperplane u : Set (Fin k → F)) := by
    rintro _ ⟨l, hl, rfl⟩; exact hall l (Finset.mem_coe.mp hl)
  have hmem : Pi.single j (1 : F) ∈ orthHyperplane u :=
    Submodule.span_le.mpr hsub (isRecoverySet_iff.mp hR)
  rw [mem_orthHyperplane, dotProduct_single, mul_one] at hmem; exact hu hmem

/-- If `G` generates a linear UDD `T`-PIR code and `u j ≠ 0`, then at least `T j` columns of
`G` lie outside `orthHyperplane u`. -/
theorem udd_pir_demand_le_outsideSum_colMult_of_ne_zero {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {k : ℕ} {G : Matrix (Fin k) ι F} {T : Fin k → ℕ}
    (hG : IsLinearUDDPIR G T) {u : Fin k → F} {j : Fin k} (hu : u j ≠ 0) :
    T j ≤ ∑ v : NonzeroVec F k with dotProduct v.1 u ≠ 0, colMult G v.1 := by
  classical
  obtain ⟨R, hdisj, hR⟩ := isLinearUDDPIR_iff_isRecoverySet.mp hG j
  have hex : ∀ r : Fin (T j), ∃ l ∈ R r, G.col l ∉ orthHyperplane u := fun r ↦
    exists_mem_notMem_orthHyperplane_of_isRecoverySet hu (hR r)
  let f : Fin (T j) → ι := fun r ↦ (hex r).choose
  have hf_mem : ∀ r : Fin (T j), f r ∈ R r := fun r ↦ (hex r).choose_spec.1
  have hf_dot : ∀ r : Fin (T j), dotProduct (G.col (f r)) u ≠ 0 := fun r ↦ by
    rw [dotProduct_comm]; exact mt mem_orthHyperplane.mpr (hex r).choose_spec.2
  have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hf_mem r₁) (heq ▸ hf_mem r₂)
  have himg_sub :
      Finset.univ.image f ⊆ Finset.univ.filter (fun l : ι ↦ dotProduct (G.col l) u ≠ 0) := by
    intro l hl; obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_dot r⟩
  rw [sum_colMult_dotProduct_ne_zero_eq_card_filter]
  calc T j = (Finset.univ : Finset (Fin (T j))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.univ.filter (fun l : ι ↦ dotProduct (G.col l) u ≠ 0)).card :=
        Finset.card_le_card himg_sub

/-- For any `G : Matrix (Fin k) ι F` generating a linear UDD `T`-PIR code and `h : NormRep F k`,
`T (leadIdx h) ≤ ∑_{⟨v, h⟩ ≠ 0} colMult G v`. -/
theorem udd_pir_le_outsideSum_colMult {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {k : ℕ} {G : Matrix (Fin k) ι F} {T : Fin k → ℕ}
    (hG : IsLinearUDDPIR G T) (h : NormRep F k) :
    T (leadIdx h) ≤ ∑ v : NonzeroVec F k with dotProduct v.1 h.1 ≠ 0, colMult G v.1 :=
  udd_pir_demand_le_outsideSum_colMult_of_ne_zero hG
    (by rw [val_apply_leadIdx]; exact one_ne_zero)

/-- Antitone-demand form: when `Antitone T` and `IsLinearUDDPIR G T`, `T (leadIdx h)` dominates
`T j` over all `h.1 j ≠ 0` and is bounded above by `outsideSum (fun v ↦ colMult G v.1) h.1`. -/
theorem udd_pir_le_outsideSum_colMult_of_antitone {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {k : ℕ} {G : Matrix (Fin k) ι F} {T : Fin k → ℕ}
    (hT : Antitone T) (hG : IsLinearUDDPIR G T) (h : NormRep F k) :
    (∀ j : Fin k, h.1 j ≠ 0 → T j ≤ T (leadIdx h)) ∧
      T (leadIdx h) ≤ outsideSum (fun v : NonzeroVec F k ↦ colMult G v.1) h.1 :=
  ⟨fun _ hj ↦ hT (leadIdx_le_of_ne_zero h hj),
    by rw [outsideSum_apply]; exact udd_pir_le_outsideSum_colMult hG h⟩

/-- Nonzero column multiplicities of any linear UDD `T`-PIR matrix `G` are feasible for
`ILP(T)`. -/
theorem udd_pir_isILPFeasible_colMult {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {k : ℕ} {G : Matrix (Fin k) ι F} {T : Fin k → ℕ} (hG : IsLinearUDDPIR G T) :
    IsILPFeasible F T (fun v : NonzeroVec F k ↦ colMult G v.1) :=
  isILPFeasible_iff.mpr (udd_pir_le_outsideSum_colMult hG)

/-- If `G` generates a linear UDD `T`-PIR code, then `ilpOpt F T ≤ |ι| - colMult G 0`. -/
theorem ilpOpt_le_card_sub_colMult_zero_of_isLinearUDDPIR {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {k : ℕ} {G : Matrix (Fin k) ι F} {T : Fin k → ℕ}
    (hG : IsLinearUDDPIR G T) : ilpOpt F T ≤ Fintype.card ι - colMult G 0 :=
  (ilpOpt_le_of_isILPFeasible (udd_pir_isILPFeasible_colMult hG)).trans_eq
    (ilpObj_colMult_eq_card_sub_colMult_zero G)

/-- If `G` generates a linear UDD `T`-PIR code, then `ilpOpt F T ≤ |ι|`. -/
theorem ilpOpt_le_card_of_isLinearUDDPIR {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {k : ℕ} {G : Matrix (Fin k) ι F} {T : Fin k → ℕ} (hG : IsLinearUDDPIR G T) :
    ilpOpt F T ≤ Fintype.card ι :=
  (ilpOpt_le_card_sub_colMult_zero_of_isLinearUDDPIR hG).trans (Nat.sub_le _ _)

/-! ### Second proof of the UDD PIR Griesmer bound via `ILP(T)` -/

/-- The generalized Griesmer bound `uepGriesmerBound |F| T` is bounded above by `ilpOpt F T`. -/
theorem uepGriesmerBound_le_ilpOpt (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (T : Fin k → ℕ) : uepGriesmerBound (Fintype.card F) T ≤ ilpOpt F T := by
  rw [uepGriesmerBound_def]; exact griesmerSum_le_ilpOpt F T

/-- Antitone specialization of `uepGriesmerBound |F| T ≤ ilpOpt F T`. -/
theorem uepGriesmerBound_le_ilpOpt_of_antitone (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} {T : Fin k → ℕ} (hT : Antitone T) :
    uepGriesmerBound (Fintype.card F) T ≤ ilpOpt F T := by
  rw [uepGriesmerBound_def]; exact griesmerSum_le_ilpOpt_of_antitone F hT

/-- Nonzero-column Griesmer bound `uepGriesmerBound |F| T ≤ |ι| - colMult G 0` for linear UDD
`T`-PIR codes, proved purely via `ILP(T)` without `Antitone T`. -/
theorem udd_pir_griesmer_sub_colMult_zero_via_ilp {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {k : ℕ} {G : Matrix (Fin k) ι F} {T : Fin k → ℕ}
    (hG : IsLinearUDDPIR G T) :
    uepGriesmerBound (Fintype.card F) T ≤ Fintype.card ι - colMult G 0 :=
  (uepGriesmerBound_le_ilpOpt F T).trans (ilpOpt_le_card_sub_colMult_zero_of_isLinearUDDPIR hG)

/-- Second proof of the Griesmer bound for linear UDD `T`-PIR codes with antitone demands `T`,
derived purely from `uepGriesmerBound_le_ilpOpt_of_antitone` and `ILP(T)` feasibility. -/
theorem udd_pir_griesmer_via_ilp {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {k : ℕ}
    {G : Matrix (Fin k) ι F} {T : Fin k → ℕ} (hT : Antitone T) (hG : IsLinearUDDPIR G T) :
    uepGriesmerBound (Fintype.card F) T ≤ Fintype.card ι := by
  classical
  exact (uepGriesmerBound_le_ilpOpt_of_antitone F hT).trans
    (ilpOpt_le_card_of_isLinearUDDPIR hG)

/-- Unordered Griesmer bound `uepGriesmerBound |F| T ≤ |ι|` for linear UDD `T`-PIR codes,
proved purely via `ILP(T)`. -/
theorem udd_pir_griesmer_general_via_ilp {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {k : ℕ} {G : Matrix (Fin k) ι F} {T : Fin k → ℕ} (hG : IsLinearUDDPIR G T) :
    uepGriesmerBound (Fintype.card F) T ≤ Fintype.card ι := by
  classical
  exact (udd_pir_griesmer_sub_colMult_zero_via_ilp hG).trans (Nat.sub_le _ _)

/-- Uniform `t`-PIR Griesmer bound derived from `udd_pir_griesmer_via_ilp`. -/
theorem linear_pir_griesmer_via_ilp {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {k t : ℕ}
    {G : Matrix (Fin k) ι F} (hG : IsLinearPIR G t) :
    griesmerBound (Fintype.card F) k t ≤ Fintype.card ι := by
  rw [← uepGriesmerBound_const]
  exact udd_pir_griesmer_via_ilp antitone_const (isLinearUDDPIR_const_iff.mpr hG)

/-! ### Classical linear code Griesmer bound from `ILP(T)` -/

/-- For a full-row-rank `k × |ι|` generator matrix `G` (`1 ≤ k`) of `C`, `d ≤ C.hammingMinDist`
holds iff `d ≤ ∑_{⟨v, h⟩ ≠ 0} colMult G v` for every nonzero `h : Fin k → F`. -/
theorem le_hammingMinDist_iff_forall_ne_zero_outsideSum {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {k : ℕ} {G : Matrix (Fin k) ι F}
    (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) {d : ℕ} :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔
      ∀ h : Fin k → F, h ≠ 0 →
        d ≤ ∑ v : NonzeroVec F k with dotProduct v.1 h ≠ 0, colMult G v.1 := by
  have hfin : Module.finrank F C = k := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
    rwa [Fintype.card_fin, eq_comm] at hcard
  have hC_add : C.toAddSubgroup ≠ ⊥ := by
    intro hbot; have hC0 : C = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hC0, finrank_bot] at hfin; omega
  have hinj : Function.Injective (fun h : Fin k → F ↦ h ᵥ* G) :=
    (injective_vecMul_iff_linearIndependent_row G).mpr hli
  have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  rw [← Submodule.coe_toAddSubgroup C, Set.le_hammingMinDist_iff_hammingNorm hC_add]
  refine ⟨fun hd h hh ↦ ?_, fun hall x hx hx0 ↦ ?_⟩
  · rw [sum_colMult_dotProduct_ne_zero_eq_hammingNorm_vecMul]
    exact hd (h ᵥ* G) (hgen ▸ Matrix.mem_generatedBy_iff.mpr ⟨h, rfl⟩)
      fun h0 ↦ hh (hinj (h0.trans (Matrix.zero_vecMul G).symm))
  · obtain ⟨h, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hgen.symm ▸ hx)
    rw [← sum_colMult_dotProduct_ne_zero_eq_hammingNorm_vecMul]
    exact hall h fun h0 ↦ hx0 (by simp [h0])

/-- For a full-row-rank `k × |ι|` generator matrix `G` (`1 ≤ k`) of `C`, `d ≤ C.hammingMinDist`
holds iff the column multiplicities of `G` are feasible for `ILP(fun _ ↦ d)`. -/
theorem le_hammingMinDist_iff_isILPFeasible_const {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {k : ℕ} {G : Matrix (Fin k) ι F}
    (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) {d : ℕ} :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔
      IsILPFeasible F (fun _ : Fin k ↦ d) (fun v : NonzeroVec F k ↦ colMult G v.1) := by
  rw [le_hammingMinDist_iff_forall_ne_zero_outsideSum hk hG hli, isILPFeasible_iff]
  exact ⟨fun hall h ↦ hall h.1 h.2.ne_zero, fun hfeas u hu ↦
    (hfeas (normRepOfNeZero hu)).trans_eq (by congr 1; ext v; simp)⟩

/-- Hyperplane-outside characterization of minimum distance: for a full-row-rank generator
matrix `G` (`1 ≤ k`) of `C` over a finite field, `d ≤ C.hammingMinDist` iff at least `d`
columns of `G` lie outside every hyperplane `orthHyperplane h.1`. -/
theorem le_hammingMinDist_iff_le_card_col_notMem_orthHyperplane {F ι : Type*} [Field F]
    [Finite F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {k : ℕ}
    {G : Matrix (Fin k) ι F} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) {d : ℕ} :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔
      ∀ h : NormRep F k,
        d ≤ (Finset.univ.filter (fun l : ι ↦ G.col l ∉ orthHyperplane h.1)).card := by
  cases nonempty_fintype F
  rw [le_hammingMinDist_iff_isILPFeasible_const hk hG hli, isILPFeasible_iff]
  refine forall_congr' fun h ↦ ?_
  rw [sum_colMult_dotProduct_ne_zero_eq_card_filter,
    show Finset.univ.filter (fun l : ι ↦ dotProduct (G.col l) h.1 ≠ 0) =
      Finset.univ.filter (fun l : ι ↦ G.col l ∉ orthHyperplane h.1) by
        ext l; simp [mem_orthHyperplane, dotProduct_comm]]

/-- Hyperplane-containment characterization of minimum distance: for a full-row-rank generator
matrix `G` (`1 ≤ k`) of `C` over a finite field, `d ≤ C.hammingMinDist` iff every hyperplane
`orthHyperplane h.1` contains at most `|ι| - d` columns of `G` (`card + d ≤ |ι|`). -/
theorem le_hammingMinDist_iff_card_col_in_orthHyperplane_add_le {F ι : Type*} [Field F]
    [Finite F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {k : ℕ}
    {G : Matrix (Fin k) ι F} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) {d : ℕ} :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔
      ∀ h : NormRep F k,
        (Finset.univ.filter (fun l : ι ↦ G.col l ∈ orthHyperplane h.1)).card + d ≤
          Fintype.card ι := by
  rw [le_hammingMinDist_iff_le_card_col_notMem_orthHyperplane hk hG hli]
  refine forall_congr' fun h ↦ ?_
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (p := fun l : ι ↦ G.col l ∈ orthHyperplane h.1)
  rw [Finset.card_univ] at hpart; omega

/-- Classical Griesmer bound for any nonzero linear code `C : LinearCode F ι`, derived solely
from generator-matrix column multiplicities and the `ILP` lower bound. -/
theorem linear_code_griesmer_via_ilp {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} (hC : C ≠ ⊥) :
    griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist ≤
      Fintype.card ι := by
  set k := Module.finrank F C
  set d := (C : Set (ι → F)).hammingMinDist
  have hk : 1 ≤ k := by by_contra hnot; exact hC (Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  have hfeas : IsILPFeasible F (fun _ : Fin k ↦ d) (fun v : NonzeroVec F k ↦ colMult G v.1) :=
    (le_hammingMinDist_iff_isILPFeasible_const hk hG hli).mp le_rfl
  calc griesmerBound (Fintype.card F) k d
      = uepGriesmerBound (Fintype.card F) (fun _ : Fin k ↦ d) :=
          (uepGriesmerBound_const (Fintype.card F) k d).symm
    _ ≤ ilpOpt F (fun _ : Fin k ↦ d) := uepGriesmerBound_le_ilpOpt F (fun _ : Fin k ↦ d)
    _ ≤ ilpObj (fun v : NonzeroVec F k ↦ colMult G v.1) := ilpOpt_le_of_isILPFeasible hfeas
    _ = Fintype.card ι - colMult G 0 := ilpObj_colMult_eq_card_sub_colMult_zero G
    _ ≤ Fintype.card ι := Nat.sub_le _ _

/-! ### Linear UEP code Griesmer bound from `ILP(T)` -/

/-- Explicit column-multiplicity identity and separation inequality for `G : Matrix (Fin k) ι F`
at any normalized representative `h : NormRep F k`. -/
theorem uep_outsideSum_colMult_chain {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {k : ℕ} (G : Matrix (Fin k) ι F) (h : NormRep F k) :
    (∑ v : NonzeroVec F k with dotProduct v.1 h.1 ≠ 0, colMult G v.1) =
        (Finset.univ.filter (fun l : ι ↦ dotProduct h.1 (G.col l) ≠ 0)).card ∧
      (Finset.univ.filter (fun l : ι ↦ dotProduct h.1 (G.col l) ≠ 0)).card =
        hammingNorm (h.1 ᵥ* G) ∧
      matrixSepVec G (leadIdx h) ≤ hammingNorm (h.1 ᵥ* G) := by
  have hcard :
      (Finset.univ.filter (fun l : ι ↦ dotProduct (G.col l) h.1 ≠ 0)).card =
        (Finset.univ.filter (fun l : ι ↦ dotProduct h.1 (G.col l) ≠ 0)).card := by
    congr 1; ext l; simp [dotProduct_comm]
  refine ⟨(sum_colMult_dotProduct_ne_zero_eq_card_filter G h.1).trans hcard, ?_,
    matrixSepVec_le_hammingNorm (by rw [val_apply_leadIdx]; exact one_ne_zero)⟩
  rw [← hcard, ← sum_colMult_dotProduct_ne_zero_eq_card_filter,
    sum_colMult_dotProduct_ne_zero_eq_hammingNorm_vecMul]

/-- Nonzero column multiplicities of `G` satisfy `IsILPFeasible F (matrixSepVec G) ...`. -/
theorem uep_isILPFeasible_colMult {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {k : ℕ} (G : Matrix (Fin k) ι F) :
    IsILPFeasible F (matrixSepVec G) (fun v : NonzeroVec F k ↦ colMult G v.1) :=
  isILPFeasible_iff.mpr fun h ↦ (matrixSepVec_le_hammingNorm
    (by rw [val_apply_leadIdx]; exact one_ne_zero)).trans_eq
    (sum_colMult_dotProduct_ne_zero_eq_hammingNorm_vecMul G h.1).symm

/-- Nonzero-column UEP bound `uepGriesmerBound |F| (matrixSepVec G) ≤ |ι| - colMult G 0`
proved solely from `uep_isILPFeasible_colMult` and `griesmerSum_le_ilpObj_of_isILPFeasible`. -/
theorem uep_griesmer_sub_colMult_zero_via_ilp {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {k : ℕ} (G : Matrix (Fin k) ι F) :
    uepGriesmerBound (Fintype.card F) (matrixSepVec G) ≤ Fintype.card ι - colMult G 0 := by
  rw [uepGriesmerBound_def]
  exact (griesmerSum_le_ilpObj_of_isILPFeasible (uep_isILPFeasible_colMult G)).trans_eq
    (ilpObj_colMult_eq_card_sub_colMult_zero G)

/-- UEP Griesmer bound `uepGriesmerBound |F| (matrixSepVec G) ≤ |ι|` proved via `ILP(T)`. -/
theorem uep_griesmer_via_ilp {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {k : ℕ} (G : Matrix (Fin k) ι F) :
    uepGriesmerBound (Fintype.card F) (matrixSepVec G) ≤ Fintype.card ι :=
  (uep_griesmer_sub_colMult_zero_via_ilp G).trans (Nat.sub_le _ _)

/-- Antitone UEP Griesmer bounds derived via `uepGriesmerBound_le_ilpOpt_of_antitone`. -/
theorem uep_griesmer_via_ilp_of_antitone {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {k : ℕ} {G : Matrix (Fin k) ι F} (hs : Antitone (matrixSepVec G)) :
    uepGriesmerBound (Fintype.card F) (matrixSepVec G) ≤ Fintype.card ι - colMult G 0 ∧
      uepGriesmerBound (Fintype.card F) (matrixSepVec G) ≤ Fintype.card ι := by
  have hsub := (uepGriesmerBound_le_ilpOpt_of_antitone F hs).trans
    ((ilpOpt_le_of_isILPFeasible (uep_isILPFeasible_colMult G)).trans_eq
      (ilpObj_colMult_eq_card_sub_colMult_zero G))
  exact ⟨hsub, hsub.trans (Nat.sub_le _ _)⟩

/-! ### Converse matrix construction from `ILP(T)` and UEP–ILP equivalence -/

/-- Canonical bijection between column indices `Fin (ilpObj m)` and multiplicity pairs
`Σ v : NonzeroVec F k, Fin (m v)`. -/
noncomputable def ilpColEquiv {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) : Fin (ilpObj m) ≃ Σ v : NonzeroVec F k, Fin (m v) :=
  (Fintype.equivFinOfCardEq (by simp [ilpObj_apply])).symm
/-- Unapplied definitional form of `ilpColEquiv`. -/
theorem ilpColEquiv_def {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) :
    ilpColEquiv m = (Fintype.equivFinOfCardEq (by simp [ilpObj_apply])).symm := by rfl

/-- Converse `k × ilpObj m` generator matrix having `m v` columns equal to `v.1` for each
`v : NonzeroVec F k` and no all-zero columns. -/
noncomputable def matrixOfILP {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) : Matrix (Fin k) (Fin (ilpObj m)) F :=
  Matrix.of fun i l ↦ (ilpColEquiv m l).1.1 i
/-- Unapplied definitional form of `matrixOfILP`. -/
theorem matrixOfILP_def {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) :
    matrixOfILP m = Matrix.of fun i l ↦ (ilpColEquiv m l).1.1 i := by rfl
/-- Entrywise evaluation of `matrixOfILP m`. -/
@[simp] theorem matrixOfILP_apply {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) (i : Fin k) (l : Fin (ilpObj m)) :
    matrixOfILP m i l = (ilpColEquiv m l).1.1 i := by rfl
/-- Column `l` of `matrixOfILP m` equals `(ilpColEquiv m l).1.1`. -/
@[simp] theorem col_matrixOfILP {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) (l : Fin (ilpObj m)) :
    (matrixOfILP m).col l = (ilpColEquiv m l).1.1 := by rfl

private lemma sigma_fin_ext {α : Type*} {m : α → ℕ} {p q : Σ w : α, Fin (m w)}
    (h₁ : p.1 = q.1) (h₂ : (p.2 : ℕ) = (q.2 : ℕ)) : p = q := by
  rcases p with ⟨w₁, s₁⟩; rcases q with ⟨w₂, s₂⟩; dsimp only at h₁ h₂; subst h₁
  exact congrArg (Sigma.mk w₁) (Fin.ext h₂)

/-- For every `v : NonzeroVec F k`, `matrixOfILP m` has `m v` columns equal to `v.1`. -/
theorem colMult_matrixOfILP_nonzero {F : Type*} [Zero F] [Fintype F] [DecidableEq F]
    {k : ℕ} (m : NonzeroVec F k → ℕ) (v : NonzeroVec F k) :
    colMult (matrixOfILP m) v.1 = m v := by
  rw [colMult_apply, ← Fintype.card_subtype]
  let e : {l : Fin (ilpObj m) // (matrixOfILP m).col l = v.1} ≃ Fin (m v) :=
    { toFun := fun l ↦ Fin.cast
        (congrArg m (Subtype.ext (by simpa using l.2))) (ilpColEquiv m l.1).2
      invFun := fun r ↦ ⟨(ilpColEquiv m).symm ⟨v, r⟩, by simp⟩
      left_inv := fun ⟨l, hl⟩ ↦ Subtype.ext <| by
        dsimp only; rw [Equiv.symm_apply_eq]
        exact sigma_fin_ext (Subtype.ext (by simpa using hl)).symm (by simp)
      right_inv := fun r ↦ Fin.ext <| by
        simpa using congrArg (fun p : Σ w : NonzeroVec F k, Fin (m w) ↦ (p.2 : ℕ))
          ((ilpColEquiv m).apply_symm_apply ⟨v, r⟩) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin (m v))

/-- `matrixOfILP m` contains zero all-zero columns. -/
theorem colMult_matrixOfILP_zero {F : Type*} [Zero F] [Fintype F] [DecidableEq F]
    {k : ℕ} (m : NonzeroVec F k → ℕ) : colMult (matrixOfILP m) 0 = 0 := by
  rw [colMult_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l _; rw [col_matrixOfILP]; exact (ilpColEquiv m l).1.2

/-- If `T` is antitone and `m` is feasible for `ILP(T)`, then `matrixOfILP m` achieves
separation `T j ≤ matrixSepVec (matrixOfILP m) j` at every coordinate `j`. -/
theorem le_matrixSepVec_matrixOfILP {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T : Fin k → ℕ} (hT : Antitone T) {m : NonzeroVec F k → ℕ} (hm : IsILPFeasible F T m)
    (j : Fin k) : T j ≤ matrixSepVec (matrixOfILP m) j := by
  rw [le_matrixSepVec_iff]; intro u huj
  have hu : u ≠ 0 := fun h0 ↦ huj (by simp [h0])
  let h : NormRep F k := normRepOfNeZero hu
  have hsum_eq :
      (∑ v : NonzeroVec F k with dotProduct v.1 h.1 ≠ 0, m v) =
        hammingNorm (u ᵥ* matrixOfILP m) := by
    rw [← sum_colMult_dotProduct_ne_zero_eq_hammingNorm_vecMul (matrixOfILP m) u]
    have hf : Finset.univ.filter (fun v : NonzeroVec F k ↦ dotProduct v.1 h.1 ≠ 0) =
        Finset.univ.filter (fun v : NonzeroVec F k ↦ dotProduct v.1 u ≠ 0) := by ext v; simp [h]
    rw [hf]; exact Finset.sum_congr rfl fun v _ ↦ (colMult_matrixOfILP_nonzero m v).symm
  exact (hT (leadIdx_normRepOfNeZero_le_of_ne_zero hu huj)).trans
    ((isILPFeasible_iff.mp hm h).trans_eq hsum_eq)

/-- For every `T : Fin k → ℕ` over a finite field `F`, there exists a `k × n` matrix `G` with
`∀ j, T j ≤ matrixSepVec G j`. -/
theorem nonempty_matrix_uep_length (F : Type*) [Field F] [Finite F] [DecidableEq F] {k : ℕ}
    (T : Fin k → ℕ) :
    {n : ℕ | ∃ G : Matrix (Fin k) (Fin n) F, ∀ j : Fin k, T j ≤ matrixSepVec G j}.Nonempty := by
  cases nonempty_fintype F
  obtain ⟨m, hm⟩ := exists_isILPFeasible F (fun _ : Fin k ↦ ∑ i : Fin k, T i)
  exact ⟨ilpObj m, matrixOfILP m, fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (le_matrixSepVec_matrixOfILP antitone_const hm j)⟩

/-- Exact matrix-level UEP–ILP equivalence: for antitone `T : Fin k → ℕ`, the smallest length
`n` of a `k × n` matrix `G` over `F` with `∀ j, T j ≤ matrixSepVec G j` equals `ilpOpt F T`. -/
theorem sInf_matrix_uep_length_eq_ilpOpt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {T : Fin k → ℕ} (hT : Antitone T) :
    sInf {n : ℕ | ∃ G : Matrix (Fin k) (Fin n) F, ∀ j : Fin k, T j ≤ matrixSepVec G j} =
      ilpOpt F T := by
  let S : Set ℕ := {n : ℕ | ∃ G : Matrix (Fin k) (Fin n) F, ∀ j : Fin k, T j ≤ matrixSepVec G j}
  change sInf S = ilpOpt F T; apply le_antisymm
  · obtain ⟨m, hm, hobj⟩ := exists_isILPFeasible_ilpObj_eq_ilpOpt F T
    exact hobj ▸ Nat.sInf_le ⟨matrixOfILP m, le_matrixSepVec_matrixOfILP hT hm⟩
  · obtain ⟨G, hG⟩ := Nat.sInf_mem (nonempty_matrix_uep_length F T : S.Nonempty)
    calc ilpOpt F T
        ≤ ilpOpt F (matrixSepVec G) := ilpOpt_mono (T₁ := T) (T₂ := matrixSepVec G) hG
      _ ≤ ilpObj (fun v : NonzeroVec F k ↦ colMult G v.1) :=
          ilpOpt_le_of_isILPFeasible (uep_isILPFeasible_colMult G)
      _ = Fintype.card (Fin (sInf S)) - colMult G 0 := ilpObj_colMult_eq_card_sub_colMult_zero G
      _ ≤ sInf S := by rw [Fintype.card_fin]; exact Nat.sub_le _ _

/-- When `T` is antitone and `∀ j, 1 ≤ T j`, every `ILP(T)`-feasible multiplicity assignment
`m` produces a full-row-rank matrix `matrixOfILP m`. -/
theorem linearIndependent_row_matrixOfILP_of_pos {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} {T : Fin k → ℕ} {m : NonzeroVec F k → ℕ}
    (hT : Antitone T) (hpos : ∀ j : Fin k, 1 ≤ T j) (hm : IsILPFeasible F T m) :
    LinearIndependent F (matrixOfILP m).row := by
  rw [Fintype.linearIndependent_iff]; intro g hg j; by_contra hgj
  have hmul : g ᵥ* matrixOfILP m = 0 := by
    ext l; simpa [Matrix.vecMul, dotProduct, Matrix.row_apply] using congrFun hg l
  have hwt : 1 ≤ hammingNorm (g ᵥ* matrixOfILP m) := (hpos j).trans
    ((le_matrixSepVec_matrixOfILP hT hm j).trans (matrixSepVec_le_hammingNorm hgj))
  simp [hmul] at hwt

/-- Sharp `k`-dimensional linear UEP–ILP equivalence: when `Antitone T` and `∀ j, 1 ≤ T j`, the
full-row-rank UEP length set is nonempty and its minimum equals `ilpOpt F T`. -/
theorem sInf_fullRank_uep_length_eq_ilpOpt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {T : Fin k → ℕ} (hT : Antitone T) (hpos : ∀ j : Fin k, 1 ≤ T j) :
    {n : ℕ | ∃ (C : LinearCode F (Fin n)) (G : Matrix (Fin k) (Fin n) F),
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
        ∀ j : Fin k, T j ≤ matrixSepVec G j}.Nonempty ∧
    sInf {n : ℕ | ∃ (C : LinearCode F (Fin n)) (G : Matrix (Fin k) (Fin n) F),
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
        ∀ j : Fin k, T j ≤ matrixSepVec G j} = ilpOpt F T := by
  let S : Set ℕ := {n : ℕ | ∃ (C : LinearCode F (Fin n)) (G : Matrix (Fin k) (Fin n) F),
    C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧ ∀ j : Fin k, T j ≤ matrixSepVec G j}
  obtain ⟨m, hm, hobj⟩ := exists_isILPFeasible_ilpObj_eq_ilpOpt F T
  have hmem : ilpObj m ∈ S :=
    ⟨(matrixOfILP m).generatedBy, matrixOfILP m, Matrix.isGeneratorMatrix_generatedBy _,
      linearIndependent_row_matrixOfILP_of_pos hT hpos hm, le_matrixSepVec_matrixOfILP hT hm⟩
  have hne : S.Nonempty := ⟨ilpObj m, hmem⟩
  refine ⟨hne, le_antisymm (hobj ▸ Nat.sInf_le hmem) ?_⟩
  rw [← sInf_matrix_uep_length_eq_ilpOpt hT]
  obtain ⟨_, G₀, -, -, hG₀⟩ := Nat.sInf_mem hne; exact Nat.sInf_le ⟨G₀, hG₀⟩

/-! ### Counterexample to full-row-rank equivalence when `t_k = 0` -/

/-- Over `ZMod 2` with `k = 2`, `T = ![2, 0]` is antitone and `ilpOpt (ZMod 2) ![2, 0] = 2`. -/
theorem ilpOpt_zmod_two_two_zero :
    Antitone (![2, 0] : Fin 2 → ℕ) ∧ ilpOpt (ZMod 2) ![2, 0] = 2 := by
  have hant : Antitone (![2, 0] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨hant, by rw [ilpOpt_zmod_two_fin_two hant]; decide⟩

/-- Every `2`-dimensional binary linear code `C : LinearCode (ZMod 2) (Fin n)` with
full-row-rank generator matrix `G` satisfying `∀ j, (![2, 0] : Fin 2 → ℕ) j ≤ matrixSepVec G j`
has blocklength `3 ≤ n`. -/
theorem three_le_of_fullRank_uep_two_zero {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {G : Matrix (Fin 2) (Fin n) (ZMod 2)} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent (ZMod 2) G.row)
    (hsep : ∀ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j ≤ matrixSepVec G j) : 3 ≤ n := by
  have hsep1 : 1 ≤ matrixSepVec G 1 := le_matrixSepVec_iff.mpr fun h hh1 ↦ by
    have hh_ne : h ≠ 0 := fun h0 ↦ hh1 (by simp [h0])
    have hcw_ne : ((hG.encodingEquiv hli h : C) : Fin n → ZMod 2) ≠ 0 :=
      Subtype.coe_ne_coe.mpr ((LinearEquiv.map_ne_zero_iff (hG.encodingEquiv hli)).mpr hh_ne)
    rw [hG.coe_encodingEquiv_apply hli h] at hcw_ne
    exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hcw_ne)
  have hdom : ∀ j : Fin 2, (![2, 1] : Fin 2 → ℕ) j ≤ matrixSepVec G j := fun j ↦ by
    fin_cases j <;> [exact hsep 0; exact hsep1]
  calc 3 = uepGriesmerBound (Fintype.card (ZMod 2)) ![2, 1] := by
          rw [ZMod.card, uepGriesmerBound_def]; decide
    _ ≤ uepGriesmerBound (Fintype.card (ZMod 2)) (matrixSepVec G) :=
        uepGriesmerBound_mono _ hdom
    _ ≤ Fintype.card (Fin n) := uep_griesmer_via_ilp G
    _ = n := Fintype.card_fin n

/-- For `T = ![2, 0]` over `ZMod 2`, the full-row-rank `2`-dimensional UEP length set is
nonempty (attained at `n = 3` by `Matrix.of ![![1, 1, 0], ![0, 0, 1]]`) and has minimum
`3 ≠ 2 = ilpOpt (ZMod 2) ![2, 0]`. -/
theorem sInf_fullRank_uep_length_two_zero :
    {n : ℕ | ∃ (C : LinearCode (ZMod 2) (Fin n)) (G : Matrix (Fin 2) (Fin n) (ZMod 2)),
      C.IsGeneratorMatrix G ∧ LinearIndependent (ZMod 2) G.row ∧
        ∀ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j ≤ matrixSepVec G j}.Nonempty ∧
    sInf {n : ℕ | ∃ (C : LinearCode (ZMod 2) (Fin n)) (G : Matrix (Fin 2) (Fin n) (ZMod 2)),
      C.IsGeneratorMatrix G ∧ LinearIndependent (ZMod 2) G.row ∧
        ∀ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j ≤ matrixSepVec G j} = 3 ∧
    sInf {n : ℕ | ∃ (C : LinearCode (ZMod 2) (Fin n)) (G : Matrix (Fin 2) (Fin n) (ZMod 2)),
      C.IsGeneratorMatrix G ∧ LinearIndependent (ZMod 2) G.row ∧
        ∀ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j ≤ matrixSepVec G j} ≠
      ilpOpt (ZMod 2) ![2, 0] := by
  let S : Set ℕ := {n : ℕ | ∃ (C : LinearCode (ZMod 2) (Fin n))
    (G : Matrix (Fin 2) (Fin n) (ZMod 2)), C.IsGeneratorMatrix G ∧
      LinearIndependent (ZMod 2) G.row ∧
      ∀ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j ≤ matrixSepVec G j}
  let G₃ : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 1, 0], ![0, 0, 1]]
  have hli₃ : LinearIndependent (ZMod 2) G₃.row := Fintype.linearIndependent_iff.mpr
    fun g hg j ↦ by fin_cases g <;> first | fin_cases j <;> rfl | (exfalso; revert hg; decide)
  have hsep₃ : ∀ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j ≤ matrixSepVec G₃ j := fun j ↦ by
    fin_cases j
    · rw [le_matrixSepVec_iff]; intro h hh; fin_cases h <;> first | exact absurd rfl hh | decide
    · exact Nat.zero_le _
  have hmem₃ : 3 ∈ S :=
    ⟨G₃.generatedBy, G₃, Matrix.isGeneratorMatrix_generatedBy G₃, hli₃, hsep₃⟩
  have hne : S.Nonempty := ⟨3, hmem₃⟩
  have heq : sInf S = 3 := le_antisymm (Nat.sInf_le hmem₃) <| by
    obtain ⟨C, G, hG, hli, hsep⟩ := Nat.sInf_mem hne
    exact three_le_of_fullRank_uep_two_zero hG hli hsep
  exact ⟨hne, heq, by rw [heq, ilpOpt_zmod_two_two_zero.2]; decide⟩

/-! ### Binary and ternary joint non-vacuity and sharpness benchmarks -/

/-- Joint binary non-vacuity and sharpness witness on `exampleGenMatrix` (`q = 2`, `k = 2`,
`n = 4`, `T = ![3, 2]`). -/
theorem joint_nonvacuity_binary_three_two :
    IsLinearUDDPIR exampleGenMatrix ![3, 2] ∧ LinearIndependent (ZMod 2) exampleGenMatrix.row ∧
      Antitone (![3, 2] : Fin 2 → ℕ) ∧ (∀ j : Fin 2, 1 ≤ (![3, 2] : Fin 2 → ℕ) j) ∧
      uepGriesmerBound 2 ![3, 2] = 4 ∧ ilpOpt (ZMod 2) ![3, 2] = 4 := by
  have hant : Antitone (![3, 2] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨isLinearUDDPIR_exampleGenMatrix, linearIndependent_row_exampleGenMatrix, hant,
    fun j ↦ by fin_cases j <;> decide, by rw [uepGriesmerBound_def]; decide,
    by rw [ilpOpt_zmod_two_fin_two hant]; decide⟩

/-- Ternary `2 × 3` generator matrix over `ZMod 3` with rows `(1, 0, 1)` and `(0, 1, 1)`. -/
def ternaryPIRMatrix : Matrix (Fin 2) (Fin 3) (ZMod 3) := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
/-- Unapplied definitional form of `ternaryPIRMatrix`. -/
theorem ternaryPIRMatrix_def :
    ternaryPIRMatrix = Matrix.of ![![(1 : ZMod 3), 0, 1], ![0, 1, 1]] := by rfl
/-- Entrywise evaluation of `ternaryPIRMatrix`. -/
@[simp] theorem ternaryPIRMatrix_apply (i : Fin 2) (l : Fin 3) :
    ternaryPIRMatrix i l = ![![(1 : ZMod 3), 0, 1], ![0, 1, 1]] i l := by rfl

/-- Joint non-vacuity and sharpness witness over `ZMod 3` (`q = 3 > 2`, `k = 2`, `n = 3`,
`T = ![2, 2]`): `ternaryPIRMatrix` is a full-row-rank `(2, 2)`-PIR generator matrix attaining
`uepGriesmerBound 3 ![2, 2] = 3 = ilpOpt (ZMod 3) ![2, 2]`. -/
theorem joint_nonvacuity_ternary_two_two :
    IsLinearUDDPIR ternaryPIRMatrix ![2, 2] ∧ LinearIndependent (ZMod 3) ternaryPIRMatrix.row ∧
      uepGriesmerBound 3 ![2, 2] = 3 ∧ ilpOpt (ZMod 3) ![2, 2] = 3 := by
  have hpir : IsLinearUDDPIR ternaryPIRMatrix ![2, 2] := by
    rw [isLinearUDDPIR_iff_isRecoverySet]; intro j; fin_cases j
    · refine ⟨![{0}, {1, 2}], fun r₁ r₂ _ ↦ by
        fin_cases r₁ <;> fin_cases r₂ <;> first | contradiction | decide, fun r ↦ ?_⟩
      fin_cases r <;> [exact isRecoverySet_of_sum_col_eq (by rw [ternaryPIRMatrix_def]; decide);
        exact isRecoverySet_iff_exists_sum_smul.mpr ⟨![0, -1, 1],
          by rw [ternaryPIRMatrix_def]; decide⟩]
    · refine ⟨![{1}, {0, 2}], fun r₁ r₂ _ ↦ by
        fin_cases r₁ <;> fin_cases r₂ <;> first | contradiction | decide, fun r ↦ ?_⟩
      fin_cases r <;> [exact isRecoverySet_of_sum_col_eq (by rw [ternaryPIRMatrix_def]; decide);
        exact isRecoverySet_iff_exists_sum_smul.mpr ⟨![-1, 0, 1],
          by rw [ternaryPIRMatrix_def]; decide⟩]
  have hli : LinearIndependent (ZMod 3) ternaryPIRMatrix.row :=
    linearIndependent_row_of_isLinearUDDPIR (fun j ↦ by fin_cases j <;> decide) hpir
  have hgries : uepGriesmerBound 3 ![2, 2] = 3 := by rw [uepGriesmerBound_def]; decide
  have hilp : ilpOpt (ZMod 3) ![2, 2] = 3 := le_antisymm
    ((ilpOpt_le_card_of_isLinearUDDPIR hpir).trans_eq (Fintype.card_fin 3)) <| by
      have hlow := uepGriesmerBound_le_ilpOpt (ZMod 3) ![2, 2]; rwa [ZMod.card, hgries] at hlow
  exact ⟨hpir, hli, hgries, hilp⟩

end Papers.arxiv_2407_18124
