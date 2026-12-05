module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Michael Kerber and Florian Russold, "Graphcode: Learning from multiparameter persistent homology
   using graph neural networks", arXiv:2405.14302v1, https://arxiv.org/abs/2405.14302v1. Original
   paper copyright (c) 2024 Michael Kerber and Florian Russold, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See Papers/arxiv_2405_14302/README.md. -/
public import Papers.arxiv_2405_14302.BarcodeBasis
public import Papers.arxiv_2405_14302.MatrixReduction
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
/-!
# Boundary Matrix Reduction, 1-Critical Bifiltrations, and On-the-Fly Graphcode Edges
Filtration-respecting simplex orders, ordered `ZMod 2` boundary matrices, barcode bases from
column reduction, 1-critical simplicial bifiltrations, batched slice barcode bases, and on-the-fly
cycle transition traces under standard Lean axioms.
## Main declarations
* `simplexEntranceTime`, `RespectsFiltrationOrder`, `exists_equiv_respectsFiltrationOrder`,
  `zmodTwoBoundaryMatrix`, `chainFunEquiv`, `chainFunEquiv_mulVecLin_zmodTwoBoundaryMatrix`.
* `reducedColCycle`, `cycleDeathIndex_reducedColCycle`, `cycleBirthIndex_reducedColCycle`,
  `barcodeBasisOfReduceCols`, `IsOneCriticalBifiltration`, `oneCritHorizFiltration`,
  `oneCritSlice_le_top`, `oneCritSlice_step_le`, `batchedSliceCycle`,
  `barcodeBasisOfBatchedReduced`, `batchedReduced_cycleMap_repr_iff`.
* `oneCritBifiltrationOfWeights`, `isOneCriticalBifiltration_of_faceMonotone_pair`,
  `twoTriOneCritBifiltration`, `twoTriOneCritBifiltration_bars_and_edges`.
## Source correspondence
* `arXiv:2405.14302v1`, Section 4 (`\label{sec:computation}`, lines 423–456) and Appendix B
  (`\label{app:computation}`, lines 736–837).
## Formalization Notes
None. -/
@[expose] public section
namespace Papers.arxiv_2405_14302
open PreAbstractSimplicialComplex
universe u
local notation "PASC" => PreAbstractSimplicialComplex
local notation "SFil" => SimplicialFiltration
local notation "ZSub" => zmodTwoCycleSubmodule
local notation "BSub" => zmodTwoBoundarySubmodule
local notation "Zlast" => filtrationTerminalCycle
local notation "TrivLast" => HasTrivialTerminalHomology
local notation "CycSub" => filtrationCycleSubmodule
local notation "BdySub" => filtrationBoundarySubmodule
local notation "Span2" => Submodule.span (ZMod 2)
local notation "rCols" => reduceCols
local notation "bRed" => batchedReduced
local notation "ltop" => Fin.last _
local notation "gtop" => (Fin.last _, Fin.last _)
local notation "BGrid" => fun V m n ↦ Fin (m + 1) × Fin (n + 1) →o PreAbstractSimplicialComplex V

section BoundaryMatrix
variable {V : Type u} {n : ℕ}
/-- Minimal stage `i : Fin (n + 1)` at which a terminal simplex `σ` enters the filtration `F`. -/
noncomputable def simplexEntranceTime (F : SFil V n) {q : ℕ} (σ : (F ltop).Simplex q) :
    Fin (n + 1) := @Fin.find (n + 1) (fun i ↦ ∀ ℓ, i ≤ ℓ → σ.1 ∈ F ℓ) (Classical.decPred _)
  ⟨ltop, fun ℓ hℓ ↦ by rw [le_antisymm (Fin.le_last ℓ) hℓ]; exact σ.2.1⟩
/-- `simplexEntranceTime F σ ≤ i` if and only if `σ.1 ∈ F i`. -/
@[simp, grind =] theorem simplexEntranceTime_le_iff (F : SFil V n) {q : ℕ}
    (σ : (F ltop).Simplex q) (i : Fin (n + 1)) : simplexEntranceTime F σ ≤ i ↔ σ.1 ∈ F i := by
  unfold simplexEntranceTime; rw [@Fin.find_le_iff _ _ (Classical.decPred _)]
  exact ⟨fun ⟨m, hmi, hm⟩ ↦ hm i hmi, fun hi ↦ ⟨i, le_rfl, fun ℓ hiℓ ↦ F.monotone hiℓ hi⟩⟩
/-- Face monotonicity of `simplexEntranceTime`: if `τ.1 ⊆ σ.1`, `τ` enters no later than `σ`. -/
theorem simplexEntranceTime_mono_of_subset (F : SFil V n) {p q : ℕ} {τ : (F ltop).Simplex p}
    {σ : (F ltop).Simplex q} (hsub : τ.1 ⊆ σ.1) :
    simplexEntranceTime F τ ≤ simplexEntranceTime F σ :=
  (simplexEntranceTime_le_iff F τ _).mpr (((F (simplexEntranceTime F σ)).isRelLowerSet_faces
    ((simplexEntranceTime_le_iff F σ _).mp le_rfl)).2 hsub ((F ltop).isRelLowerSet_faces τ.2.1).1)
/-- An enumeration `e` respects `F` if strictly earlier entrance times get smaller indices. -/
def RespectsFiltrationOrder (F : SFil V n) {q N : ℕ} (e : Fin N ≃ (F ltop).Simplex q) : Prop :=
  ∀ i j : Fin N, simplexEntranceTime F (e i) < simplexEntranceTime F (e j) → i < j
/-- `RespectsFiltrationOrder F e` holds iff `i ↦ simplexEntranceTime F (e i)` is monotone. -/
@[simp] theorem respectsFiltrationOrder_iff_monotone (F : SFil V n) {q N : ℕ}
    (e : Fin N ≃ (F ltop).Simplex q) :
    RespectsFiltrationOrder F e ↔ Monotone (fun i ↦ simplexEntranceTime F (e i)) :=
  ⟨fun h _ _ hij ↦ by_contra fun hnot ↦ not_le_of_gt (h _ _ (not_le.mp hnot)) hij,
   fun hmono _ _ hlt ↦ by_contra fun hnot ↦ not_le_of_gt hlt (hmono (not_lt.mp hnot))⟩
private lemma exists_equiv_monotone_fin {X : Type*} [Finite X] (f : X → Fin (n + 1)) :
    ∃ (N : ℕ) (e : Fin N ≃ X), Monotone (fun i ↦ f (e i)) := by
  classical let _ : Fintype X := Fintype.ofFinite X; let e₀ := (Fintype.equivFin X).symm
  exact ⟨Fintype.card X, (Tuple.sort (fun i ↦ f (e₀ i))).trans e₀,
    fun _ _ h ↦ Tuple.monotone_sort (fun i ↦ f (e₀ i)) h⟩
/-- Every finite-face terminal complex admits a filtration-respecting `q`-simplex enumeration. -/
theorem exists_equiv_respectsFiltrationOrder (F : SFil V n) (hF : (F ltop).faces.Finite) (q : ℕ) :
    ∃ (N : ℕ) (e : Fin N ≃ (F ltop).Simplex q), RespectsFiltrationOrder F e := by
  have : Finite ((F ltop).Simplex q) := finite_simplex_of_finite hF q
  obtain ⟨N, e, hmono⟩ := exists_equiv_monotone_fin (simplexEntranceTime F (q := q))
  exact ⟨N, e, (respectsFiltrationOrder_iff_monotone F e).mpr hmono⟩
/-- Unoriented `ZMod 2` boundary matrix of `K` in degree `p` for `rowEquiv` and `colEquiv`. -/
noncomputable def zmodTwoBoundaryMatrix (K : PASC V) {p r c : ℕ} (rowEquiv : Fin r ≃ K.Simplex p)
    (colEquiv : Fin c ≃ K.Simplex (p + 1)) : Matrix (Fin r) (Fin c) (ZMod 2) := by
  classical exact Matrix.of fun i j ↦ if (rowEquiv i).1 ⊆ (colEquiv j).1 then 1 else 0
/-- Entry formula for `zmodTwoBoundaryMatrix`. -/
@[simp, grind =] theorem zmodTwoBoundaryMatrix_apply [DecidableEq V] (K : PASC V) {p r c : ℕ}
    (rowEquiv : Fin r ≃ K.Simplex p) (colEquiv : Fin c ≃ K.Simplex (p + 1)) (i : Fin r)
    (j : Fin c) : zmodTwoBoundaryMatrix K rowEquiv colEquiv i j =
      if (rowEquiv i).1 ⊆ (colEquiv j).1 then 1 else 0 := by
  unfold zmodTwoBoundaryMatrix; simp only [Matrix.of_apply]; split_ifs <;> rfl
/-- Coordinate `ZMod 2`-linear equivalence `(Fin N → ZMod 2) ≃ₗ[ZMod 2] K.ZModTwoChain q`. -/
noncomputable def chainFunEquiv {K : PASC V} {q N : ℕ} (e : Fin N ≃ K.Simplex q) :
    (Fin N → ZMod 2) ≃ₗ[ZMod 2] K.ZModTwoChain q := by
  classical let _ : Fintype (K.Simplex q) := Fintype.ofEquiv (Fin N) e
  exact (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).trans
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (K.Simplex q)).symm
/-- Evaluation of `chainFunEquiv e v` at `e i` equals `v i`. -/
@[grind =] theorem chainFunEquiv_apply_equiv {K : PASC V} {q N : ℕ} (e : Fin N ≃ K.Simplex q)
    (v : Fin N → ZMod 2) (i : Fin N) : chainFunEquiv e v (e i) = v i := by
  classical unfold chainFunEquiv; simp [LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply]
/-- Evaluation of `chainFunEquiv e v` at an arbitrary `q`-simplex `σ` equals `v (e.symm σ)`. -/
@[simp] theorem chainFunEquiv_apply {K : PASC V} {q N : ℕ} (e : Fin N ≃ K.Simplex q)
    (v : Fin N → ZMod 2) (σ : K.Simplex q) : chainFunEquiv e v σ = v (e.symm σ) := by
  simpa using chainFunEquiv_apply_equiv e v (e.symm σ)
/-- Evaluation of `(chainFunEquiv e).symm c` at `i` equals `c (e i)`. -/
@[simp, grind =] theorem chainFunEquiv_symm_apply {K : PASC V} {q N : ℕ} (e : Fin N ≃ K.Simplex q)
    (c : K.ZModTwoChain q) (i : Fin N) : (chainFunEquiv e).symm c i = c (e i) := by
  rw [← chainFunEquiv_apply_equiv e ((chainFunEquiv e).symm c) i, LinearEquiv.apply_symm_apply]
/-- Image of column `j` of `zmodTwoBoundaryMatrix` under `chainFunEquiv` is boundary cell `j`. -/
@[simp] theorem chainFunEquiv_colVec_zmodTwoBoundaryMatrix (K : PASC V) {p r c : ℕ}
    (rowEquiv : Fin r ≃ K.Simplex p) (colEquiv : Fin c ≃ K.Simplex (p + 1)) (j : Fin c) :
    chainFunEquiv rowEquiv (colVec (zmodTwoBoundaryMatrix K rowEquiv colEquiv) j) =
      K.zmodTwoBoundaryCell (colEquiv j) := by
  classical
  ext τ; obtain ⟨i, rfl⟩ := rowEquiv.surjective τ
  rw [chainFunEquiv_apply_equiv, colVec_apply, zmodTwoBoundaryMatrix_apply]
  split_ifs with hsub <;> [exact (K.zmodTwoBoundaryCell_apply_of_subset hsub).symm;
    exact (K.zmodTwoBoundaryCell_apply_of_not_subset hsub).symm]
/-- Matrix-vector multiplication by `zmodTwoBoundaryMatrix` represents `K.zmodTwoBoundary p`. -/
theorem chainFunEquiv_mulVecLin_zmodTwoBoundaryMatrix (K : PASC V) {p r c : ℕ}
    (rowEquiv : Fin r ≃ K.Simplex p) (colEquiv : Fin c ≃ K.Simplex (p + 1)) (v : Fin c → ZMod 2) :
    chainFunEquiv rowEquiv (Matrix.mulVecLin (zmodTwoBoundaryMatrix K rowEquiv colEquiv) v) =
      K.zmodTwoBoundary p (chainFunEquiv colEquiv v) := by
  classical
  have hv : v = ∑ j : Fin c, v j • Pi.single j 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul]; congr 1
  have hcol : Matrix.mulVecLin (zmodTwoBoundaryMatrix K rowEquiv colEquiv) (Pi.single j 1) =
      colVec (zmodTwoBoundaryMatrix K rowEquiv colEquiv) j := by ext i; simp [Matrix.mulVec_single]
  have hsingle : chainFunEquiv colEquiv (Pi.single j 1) = Finsupp.single (colEquiv j) 1 := by
    ext σ; obtain ⟨k, rfl⟩ := colEquiv.surjective σ
    rw [chainFunEquiv_apply_equiv, Pi.single_apply, Finsupp.single_apply_left colEquiv.injective]
    by_cases hkj : k = j <;> simp [hkj]
  rw [hcol, hsingle, zmodTwoBoundary_single, one_smul, chainFunEquiv_colVec_zmodTwoBoundaryMatrix]
end BoundaryMatrix
local notation "BMat" => zmodTwoBoundaryMatrix
section BarcodeBasisFromReduction
variable {V : Type u} {n : ℕ}
private lemma zmodTwo_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | exact absurd rfl hx | rfl
private lemma mem_map_zmodTwoBoundarySubmodule_iff {L K : PASC V} (ht : L ≤ K) {p r c : ℕ}
    (rowEquiv : Fin r ≃ K.Simplex p) (colEquiv : Fin c ≃ K.Simplex (p + 1)) (x : K.ZModTwoChain p) :
    x ∈ (BSub L p).map (zmodTwoChainMap ht p) ↔ (chainFunEquiv rowEquiv).symm x ∈
      Span2 {w | ∃ j : Fin c, (colEquiv j).1 ∈ L ∧ colVec (BMat K rowEquiv colEquiv) j = w} := by
  rw [zmodTwoBoundarySubmodule_def, zmodTwoBoundary_def, Finsupp.range_linearCombination,
    Submodule.map_span]
  have hcell : ∀ τ : L.Simplex (p + 1), zmodTwoChainMap ht p (L.zmodTwoBoundaryCell τ) =
      K.zmodTwoBoundaryCell (Simplex.mapOfLE ht τ) := fun τ ↦ by
    simpa [LinearMap.comp_apply] using
      (LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap ht p) (Finsupp.single τ 1)).symm
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmap := Submodule.mem_map_of_mem (f := (chainFunEquiv rowEquiv).symm.toLinearMap) hx
    rw [Submodule.map_span] at hmap; refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨_, ⟨τ, rfl⟩, rfl⟩, rfl⟩; let j := colEquiv.symm (Simplex.mapOfLE ht τ)
    have hj_eq : colEquiv j = Simplex.mapOfLE ht τ := colEquiv.apply_symm_apply _
    refine ⟨j, hj_eq ▸ τ.2.1, ?_⟩
    change colVec _ j = (chainFunEquiv rowEquiv).symm (zmodTwoChainMap ht p _)
    rw [hcell τ, ← hj_eq, ← chainFunEquiv_colVec_zmodTwoBoundaryMatrix _ rowEquiv colEquiv j,
      LinearEquiv.symm_apply_apply]
  · have hmap := Submodule.mem_map_of_mem (f := (chainFunEquiv rowEquiv).toLinearMap) hx
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap; rintro _ ⟨_, ⟨j, hjL, rfl⟩, rfl⟩
    let τ : L.Simplex (p + 1) := ⟨(colEquiv j).1, hjL, (colEquiv j).2.2⟩
    refine ⟨L.zmodTwoBoundaryCell τ, ⟨τ, rfl⟩, ?_⟩
    rw [hcell τ, show Simplex.mapOfLE ht τ = colEquiv j from Subtype.ext rfl,
      ← chainFunEquiv_colVec_zmodTwoBoundaryMatrix _ rowEquiv colEquiv j]; rfl
/-- Coordinate characterization of `zmodTwoBoundarySubmodule K p` as the column span of `BMat`. -/
theorem mem_zmodTwoBoundarySubmodule_iff_mem_span_colVec (K : PASC V) {p r c : ℕ}
    (rowEquiv : Fin r ≃ K.Simplex p) (colEquiv : Fin c ≃ K.Simplex (p + 1)) (x : K.ZModTwoChain p) :
    x ∈ BSub K p ↔
      (chainFunEquiv rowEquiv).symm x ∈ Span2 (Set.range (colVec (BMat K rowEquiv colEquiv))) := by
  have h := mem_map_zmodTwoBoundarySubmodule_iff (le_refl K) rowEquiv colEquiv x
  rw [zmodTwoChainMap_id, Submodule.map_id, show {w | ∃ j : Fin c, (colEquiv j).1 ∈ K ∧
    colVec (BMat K rowEquiv colEquiv) j = w} = Set.range (colVec (BMat K rowEquiv colEquiv)) from
      Set.ext fun _ ↦ ⟨fun ⟨j, _, hw⟩ ↦ ⟨j, hw⟩, fun ⟨j, hw⟩ ↦ ⟨j, (colEquiv j).2.1, hw⟩⟩] at h
  exact h
/-- Coordinate characterization of `filtrationBoundarySubmodule F p t` by columns entering `≤ t`. -/
theorem mem_filtrationBoundarySubmodule_iff_mem_span_colVec (F : SFil V n) {p r c : ℕ}
    (rowEquiv : Fin r ≃ (F ltop).Simplex p) (colEquiv : Fin c ≃ (F ltop).Simplex (p + 1))
    (t : Fin (n + 1)) (α : Zlast F p) : α ∈ BdySub F p t ↔ (chainFunEquiv rowEquiv).symm α.1 ∈
      Span2 {w | ∃ j : Fin c, simplexEntranceTime F (colEquiv j) ≤ t ∧
        colVec (BMat (F ltop) rowEquiv colEquiv) j = w} :=
  (show α.1 ∈ (BSub (F t) p).map (zmodTwoChainMap (F.monotone (Fin.le_last t)) p) ↔ _ from
    mem_map_zmodTwoBoundarySubmodule_iff (F.monotone (Fin.le_last t)) rowEquiv colEquiv α.1).trans
    (by simp only [simplexEntranceTime_le_iff])
/-- Terminal `p`-cycle represented by column `j` of the reduced boundary matrix. -/
noncomputable def reducedColCycle (F : SFil V n) {p r c : ℕ} (rowEquiv : Fin r ≃ (F ltop).Simplex p)
    (colEquiv : Fin c ≃ (F ltop).Simplex (p + 1)) (j : Fin c) : Zlast F p :=
  ⟨chainFunEquiv rowEquiv (colVec (rCols (BMat (F ltop) rowEquiv colEquiv)) j),
    zmodTwoBoundarySubmodule_le_zmodTwoCycleSubmodule (F ltop) p <| by
      rw [mem_zmodTwoBoundarySubmodule_iff_mem_span_colVec _ rowEquiv colEquiv,
        LinearEquiv.symm_apply_apply, ← span_colVec_reduceCols]
      exact Submodule.subset_span ⟨j, rfl⟩⟩
/-- Underlying chain of `reducedColCycle F rowEquiv colEquiv j`. -/
@[simp, grind =] theorem coe_reducedColCycle (F : SFil V n) {p r c : ℕ}
    (rowEquiv : Fin r ≃ (F ltop).Simplex p) (colEquiv : Fin c ≃ (F ltop).Simplex (p + 1))
    (j : Fin c) : (reducedColCycle F rowEquiv colEquiv j : (F ltop).ZModTwoChain p) =
      chainFunEquiv rowEquiv (colVec (rCols (BMat (F ltop) rowEquiv colEquiv)) j) := rfl
private lemma pred_of_mem_span_of_linearIndependent {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {ι : Type*} {v : ι → W} (hv : LinearIndependent (ZMod 2) v) {P : ι → Prop} {i : ι}
    (hmem : v i ∈ Span2 (Set.range fun k : {k : ι // P k} ↦ v k.1)) : P i := by
  classical obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hEq : Finsupp.linearCombination (ZMod 2) v (c.mapDomain Subtype.val) =
      Finsupp.linearCombination (ZMod 2) v (Finsupp.single i 1) := by
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single, one_smul]; exact hc
  have h1 : (c.mapDomain Subtype.val) i = 1 := by rw [hv hEq, Finsupp.single_eq_same]
  by_contra hni; rw [Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨k, hk⟩ ↦ hni (hk ▸ k.2))] at h1
  exact zero_ne_one h1
private lemma cycleDeathIndex_of_isColReduced {F : SFil V n} {p r c : ℕ} (htriv : TrivLast F p)
    {R : Matrix (Fin r) (Fin c) (ZMod 2)} (hR : IsColReduced R) (colCycle : Fin c → Zlast F p)
    {emb : Zlast F p →ₗ[ZMod 2] (Fin r → ZMod 2)}
    (hemb_col : ∀ j : Fin c, emb (colCycle j) = colVec R j) {colDeath : Fin c → Fin (n + 1)}
    (hBdy : ∀ (t : Fin (n + 1)) (α : Zlast F p), α ∈ BdySub F p t ↔ emb α ∈
      Span2 (Set.range fun k : {k : Fin c // colVec R k ≠ 0 ∧ colDeath k ≤ t} ↦ colVec R k.1))
    {j : Fin c} (hj : colVec R j ≠ 0) : cycleDeathIndex F htriv (colCycle j) = colDeath j := by
  refine le_antisymm (by rw [cycleDeathIndex_le_iff, hBdy, hemb_col]; exact
    Submodule.subset_span ⟨⟨j, hj, le_rfl⟩, rfl⟩) ?_
  set t := cycleDeathIndex F htriv (colCycle j)
  have hmem := (hBdy t (colCycle j)).mp ((cycleDeathIndex_le_iff F htriv _ t).mp le_rfl)
  rw [hemb_col] at hmem
  refine pred_of_mem_span_of_linearIndependent (linearIndependent_colVec_of_isColReduced hR)
    (P := fun k : {k : Fin c // colVec R k ≠ 0} ↦ colDeath k.1 ≤ t) (i := ⟨j, hj⟩) ?_
  refine (Submodule.span_mono ?_) hmem; rintro _ ⟨⟨k, hk, hkt⟩, rfl⟩; exact ⟨⟨⟨k, hk⟩, hkt⟩, rfl⟩
/-- General `BarcodeBasis` constructor from a column-reduced matrix with pivot-monotone births. -/
noncomputable def barcodeBasisOfColReduced {F : SFil V n} {p r c : ℕ} (htriv : TrivLast F p)
    {R : Matrix (Fin r) (Fin c) (ZMod 2)} (hR : IsColReduced R) (colCycle : Fin c → Zlast F p)
    {emb : Zlast F p →ₗ[ZMod 2] (Fin r → ZMod 2)} (hemb_inj : Function.Injective emb)
    (hemb_col : ∀ j : Fin c, emb (colCycle j) = colVec R j) {rowBirth : Fin r → Fin (n + 1)}
    (hRowMono : Monotone rowBirth) {colDeath : Fin c → Fin (n + 1)}
    (hBdy : ∀ (t : Fin (n + 1)) (α : Zlast F p), α ∈ BdySub F p t ↔ emb α ∈
      Span2 (Set.range fun k : {k : Fin c // colVec R k ≠ 0 ∧ colDeath k ≤ t} ↦ colVec R k.1))
    (hRowMem : ∀ (t : Fin (n + 1)) (γ : Zlast F p),
      γ ∈ CycSub F p t → ∀ i : Fin r, emb γ i ≠ 0 → rowBirth i ≤ t)
    (hBirth : ∀ (j : Fin c) (i : Fin r),
      colPivot (colVec R j) = some i → cycleBirthIndex F (colCycle j) = rowBirth i) :
    BarcodeBasis F p htriv {j : Fin c // colVec R j ≠ 0} :=
  let b : Module.Basis {j : Fin c // colVec R j ≠ 0} (ZMod 2) (Zlast F p) :=
    Module.Basis.mk (v := fun j ↦ colCycle j.1)
      (LinearIndependent.of_comp emb ((show emb ∘ (fun j : {j : Fin c // colVec R j ≠ 0} ↦
        colCycle j.1) = fun j ↦ colVec R j.1 from funext fun j ↦ hemb_col j.1).symm ▸
          linearIndependent_colVec_of_isColReduced hR))
      (fun α _ ↦ by
        have hαB : α ∈ BdySub F p ltop := by rw [filtrationBoundarySubmodule_last F htriv]; trivial
        have hsub : Span2 (Set.range fun k :
              {k : Fin c // colVec R k ≠ 0 ∧ colDeath k ≤ ltop} ↦ colVec R k.1) ≤
            (Span2 (Set.range fun j : {j : Fin c // colVec R j ≠ 0} ↦ colCycle j.1)).map emb := by
          rw [Submodule.span_le]; rintro _ ⟨⟨j, hj, -⟩, rfl⟩
          exact ⟨colCycle j, Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩, hemb_col j⟩
        rcases hsub ((hBdy ltop α).mp hαB) with ⟨β, hβ, hβEq⟩; exact hemb_inj hβEq ▸ hβ)
  have hb : ∀ k : {j : Fin c // colVec R j ≠ 0}, b k = colCycle k.1 := Module.Basis.mk_apply _ _
  { basis := b
    span_hasDiedAt := fun t ↦ by
      refine le_antisymm (Submodule.span_le.mpr ?_) fun α hα ↦ ?_
      · rintro _ ⟨⟨k, hk⟩, -, rfl⟩; exact (cycleDeathIndex_le_iff F htriv (b k) t).mp hk
      · have hsub : Span2 (Set.range fun k : {k : Fin c // colVec R k ≠ 0 ∧ colDeath k ≤ t} ↦
              colVec R k.1) ≤ (basisSubspan b (fun k ↦ HasDiedAt F htriv (b k) t)).map emb := by
          rw [Submodule.span_le]; rintro _ ⟨⟨j, hj, hjt⟩, rfl⟩
          have hd : HasDiedAt F htriv (b ⟨j, hj⟩) t := by
            change cycleDeathIndex F htriv (b ⟨j, hj⟩) ≤ t
            rw [hb, cycleDeathIndex_of_isColReduced htriv hR colCycle hemb_col hBdy hj]; exact hjt
          exact ⟨b ⟨j, hj⟩, Submodule.subset_span ⟨⟨⟨j, hj⟩, hd⟩, Set.mem_univ _, rfl⟩,
            (congrArg emb (hb ⟨j, hj⟩)).trans (hemb_col j)⟩
        rcases hsub ((hBdy t α).mp hα) with ⟨β, hβ, hβEq⟩; exact hemb_inj hβEq ▸ hβ
    span_isAlreadyBornAt := fun t ↦ by
      classical
      refine le_antisymm (Submodule.span_le.mpr ?_) fun γ hγ ↦ ?_
      · rintro _ ⟨⟨k, hk⟩, -, rfl⟩; exact (cycleBirthIndex_le_iff F (b k) t).mp hk
      · let S := (b.repr γ).support
        have hγ_sum : γ = ∑ k ∈ S, b k := by
          have hlc := (b.linearCombination_repr γ).symm
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc
          exact hlc.trans (Finset.sum_congr rfl fun k hk ↦ by
            rw [zmodTwo_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hk), one_smul])
        by_cases hS : S.Nonempty
        · obtain ⟨_, _, pmax, _, hsum_one, hall_piv⟩ := max_colPivot_of_sum_isColReduced hR hS
          rw [Finset.sum_apply] at hsum_one
          have hemb_pmax : emb γ pmax = 1 := by
            have hmap := congrArg (fun v : Fin r → ZMod 2 ↦ v pmax) (congrArg emb hγ_sum)
            rw [map_sum, Finset.sum_apply] at hmap
            exact hmap.trans ((Finset.sum_congr rfl fun k _ ↦ by rw [hb, hemb_col]).trans hsum_one)
          have hpmax_le := hRowMem t γ hγ pmax (by rw [hemb_pmax]; exact one_ne_zero)
          rw [hγ_sum]; refine Submodule.sum_mem _ fun k hkS ↦ ?_
          obtain ⟨pk, hpk_le, hpk_piv⟩ := hall_piv k hkS
          have hborn : IsAlreadyBornAt F (b k) t := by
            change cycleBirthIndex F (b k) ≤ t
            rw [hb, hBirth k.1 pk hpk_piv]; exact (hRowMono hpk_le).trans hpmax_le
          exact Submodule.subset_span ⟨⟨k, hborn⟩, Set.mem_univ _, rfl⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty] at hγ_sum
          rw [hγ_sum]; exact zero_mem _ }
/-- Death-index formula for `reducedColCycle`: nonzero column `j` dies at `colEquiv j` entrance. -/
theorem cycleDeathIndex_reducedColCycle (F : SFil V n) {p r c : ℕ} (htriv : TrivLast F p)
    (rowEquiv : Fin r ≃ (F ltop).Simplex p) {colEquiv : Fin c ≃ (F ltop).Simplex (p + 1)}
    (hCol : RespectsFiltrationOrder F colEquiv)
    {j : Fin c} (hj : colVec (rCols (BMat (F ltop) rowEquiv colEquiv)) j ≠ 0) :
    cycleDeathIndex F htriv (reducedColCycle F rowEquiv colEquiv j) =
      simplexEntranceTime F (colEquiv j) :=
  let bdyMat := BMat (F ltop) rowEquiv colEquiv
  let colDeath : Fin c →o Fin (n + 1) :=
    ⟨fun k ↦ simplexEntranceTime F (colEquiv k), (respectsFiltrationOrder_iff_monotone F _).mp hCol⟩
  cycleDeathIndex_of_isColReduced htriv (isColReduced_reduceCols bdyMat)
    (reducedColCycle F rowEquiv colEquiv)
    (emb := (chainFunEquiv rowEquiv).symm.toLinearMap.comp (Zlast F p).subtype) (by simp [bdyMat])
    (fun t α ↦ (mem_filtrationBoundarySubmodule_iff_mem_span_colVec F rowEquiv colEquiv t α).trans
      ⟨fun h ↦ (span_colDeath_le_reduceCols bdyMat colDeath t).symm.le h,
       fun h ↦ (span_colDeath_le_reduceCols bdyMat colDeath t).le h⟩) hj
/-- Birth-index formula for `reducedColCycle`: pivot `some i` gives birth at `rowEquiv i`. -/
theorem cycleBirthIndex_reducedColCycle (F : SFil V n) {p r c : ℕ}
    {rowEquiv : Fin r ≃ (F ltop).Simplex p} (hRow : RespectsFiltrationOrder F rowEquiv)
    (colEquiv : Fin c ≃ (F ltop).Simplex (p + 1)) {j : Fin c} {i : Fin r}
    (hpiv : colPivot (colVec (rCols (BMat (F ltop) rowEquiv colEquiv)) j) = some i) :
    cycleBirthIndex F (reducedColCycle F rowEquiv colEquiv j) =
      simplexEntranceTime F (rowEquiv i) := by
  apply le_antisymm
  · rw [cycleBirthIndex_le_iff, mem_filtrationCycleSubmodule_iff_apply_eq_zero]
    intro σ hσ; obtain ⟨i', rfl⟩ := rowEquiv.surjective σ
    rw [coe_reducedColCycle, chainFunEquiv_apply_equiv]
    exact eq_zero_of_gt_of_colPivot_eq_some hpiv (hRow i i'
      (not_le.mp fun hle ↦ hσ ((simplexEntranceTime_le_iff F (rowEquiv i') _).mp hle)))
  · set t := cycleBirthIndex F (reducedColCycle F rowEquiv colEquiv j)
    have hmem := (mem_filtrationCycleSubmodule_iff_apply_eq_zero F p t _).mp
      ((cycleBirthIndex_le_iff F _ t).mp le_rfl)
    rw [simplexEntranceTime_le_iff]; by_contra hnot; have h0 := hmem (rowEquiv i) hnot
    rw [coe_reducedColCycle, chainFunEquiv_apply_equiv] at h0
    exact ne_zero_of_colPivot_eq_some hpiv h0
/-- `BarcodeBasis` constructed by left-to-right `ZMod 2` column reduction of `BMat`. -/
noncomputable def barcodeBasisOfReduceCols (F : SFil V n) {p r c : ℕ} (htriv : TrivLast F p)
    {rowEquiv : Fin r ≃ (F ltop).Simplex p} (hRow : RespectsFiltrationOrder F rowEquiv)
    {colEquiv : Fin c ≃ (F ltop).Simplex (p + 1)} (hCol : RespectsFiltrationOrder F colEquiv) :
    BarcodeBasis F p htriv {j : Fin c // colVec (rCols (BMat (F ltop) rowEquiv colEquiv)) j ≠ 0} :=
  let bdyMat := BMat (F ltop) rowEquiv colEquiv
  let colDeath : Fin c →o Fin (n + 1) :=
    ⟨fun k ↦ simplexEntranceTime F (colEquiv k), (respectsFiltrationOrder_iff_monotone F _).mp hCol⟩
  barcodeBasisOfColReduced htriv (isColReduced_reduceCols bdyMat)
    (reducedColCycle F rowEquiv colEquiv)
    (emb := (chainFunEquiv rowEquiv).symm.toLinearMap.comp (Zlast F p).subtype)
    ((chainFunEquiv rowEquiv).symm.injective.comp Subtype.val_injective) (fun k ↦ by simp)
    ((respectsFiltrationOrder_iff_monotone F rowEquiv).mp hRow)
    (fun t α ↦ (mem_filtrationBoundarySubmodule_iff_mem_span_colVec F rowEquiv colEquiv t α).trans
      ⟨fun h ↦ (span_colDeath_le_reduceCols bdyMat colDeath t).symm.le h,
       fun h ↦ (span_colDeath_le_reduceCols bdyMat colDeath t).le h⟩)
    (fun t γ hγ i hne ↦ (simplexEntranceTime_le_iff F (rowEquiv i) t).mpr <| by
      by_contra hnot; exact hne (((mem_filtrationCycleSubmodule_iff_apply_eq_zero F p t γ).mp hγ
        (rowEquiv i) hnot).symm ▸ by simp))
    (fun j i hpiv ↦ cycleBirthIndex_reducedColCycle F hRow colEquiv hpiv)
/-- Evaluation of `(barcodeBasisOfReduceCols ...).basis` at `j`. -/
@[simp] theorem barcodeBasisOfReduceCols_basis_apply (F : SFil V n) {p r c : ℕ}
    (htriv : TrivLast F p) {rowEquiv : Fin r ≃ (F ltop).Simplex p}
    (hRow : RespectsFiltrationOrder F rowEquiv) {colEquiv : Fin c ≃ (F ltop).Simplex (p + 1)}
    (hCol : RespectsFiltrationOrder F colEquiv)
    (j : {j : Fin c // colVec (rCols (BMat (F ltop) rowEquiv colEquiv)) j ≠ 0}) :
    (barcodeBasisOfReduceCols F htriv hRow hCol).basis j =
      reducedColCycle F rowEquiv colEquiv j.1 := by
  unfold barcodeBasisOfReduceCols barcodeBasisOfColReduced; dsimp only
  exact Module.Basis.mk_apply (R := ZMod 2) (M := Zlast F p) _ _ j
end BarcodeBasisFromReduction

section OneCriticalBatched
variable {V : Type u} {m n : ℕ}
/-- A bifiltration `B` on `Fin (m + 1) × Fin (n + 1)` is `1`-critical if every terminal simplex
has a unique minimal entrance pair `(i₀, j₀)`. -/
def IsOneCriticalBifiltration (B : BGrid V m n) : Prop :=
  ∀ σ ∈ B gtop, ∃ p₀ : Fin (m + 1) × Fin (n + 1), ∀ i j, σ ∈ B (i, j) ↔ p₀.1 ≤ i ∧ p₀.2 ≤ j
local notation "OneCrit" => IsOneCriticalBifiltration
/-- Unique critical entrance pair `(i₀, j₀)` of a terminal face `σ` in a `1`-critical `B`. -/
noncomputable def IsOneCriticalBifiltration.criticalPair {B : BGrid V m n} (hB : OneCrit B)
    {σ : Finset V} (hσ : σ ∈ B gtop) : Fin (m + 1) × Fin (n + 1) := (hB σ hσ).choose
/-- Membership characterization via `IsOneCriticalBifiltration.criticalPair`. -/
@[simp, grind =] theorem IsOneCriticalBifiltration.mem_iff_criticalPair_le {B : BGrid V m n}
    (hB : OneCrit B) {σ : Finset V} (hσ : σ ∈ B gtop) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    σ ∈ B (i, j) ↔ (hB.criticalPair hσ).1 ≤ i ∧ (hB.criticalPair hσ).2 ≤ j :=
  (hB σ hσ).choose_spec i j
/-- Uniqueness of the critical entrance pair in a `1`-critical bifiltration. -/
theorem IsOneCriticalBifiltration.criticalPair_unique {B : BGrid V m n} (hB : OneCrit B)
    {σ : Finset V} (hσ : σ ∈ B gtop) {q : Fin (m + 1) × Fin (n + 1)}
    (hq : ∀ i j, σ ∈ B (i, j) ↔ q.1 ≤ i ∧ q.2 ≤ j) : hB.criticalPair hσ = q := by
  have h1 := (hB.mem_iff_criticalPair_le hσ q.1 q.2).mp ((hq q.1 q.2).mpr ⟨le_rfl, le_rfl⟩)
  have h2 := (hq (hB.criticalPair hσ).1 (hB.criticalPair hσ).2).mp
    ((hB.mem_iff_criticalPair_le hσ _ _).mpr ⟨le_rfl, le_rfl⟩)
  exact Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)
/-- Face monotonicity of `IsOneCriticalBifiltration.criticalPair` under `τ ⊆ σ`. -/
theorem IsOneCriticalBifiltration.criticalPair_mono {B : BGrid V m n} (hB : OneCrit B)
    {τ σ : Finset V} (hτ : τ ∈ B gtop) (hσ : σ ∈ B gtop) (hsub : τ ⊆ σ) :
    hB.criticalPair hτ ≤ hB.criticalPair hσ := by
  set pσ := hB.criticalPair hσ
  have hσ_mem : σ ∈ B pσ := (hB.mem_iff_criticalPair_le hσ pσ.1 pσ.2).mpr ⟨le_rfl, le_rfl⟩
  exact (hB.mem_iff_criticalPair_le hτ pσ.1 pσ.2).mp (((B pσ).isRelLowerSet_faces hσ_mem).2 hsub
    ((B gtop).isRelLowerSet_faces hτ).1)
/-- Horizontal slice filtration `j ↦ B (ℓ, j)` at vertical index `ℓ : Fin (m + 1)`. -/
def oneCritHorizFiltration (B : BGrid V m n) (ℓ : Fin (m + 1)) : SFil V n :=
  ⟨fun j ↦ B (ℓ, j), fun _ _ h ↦ B.monotone ⟨le_rfl, h⟩⟩
local notation "HFil" => oneCritHorizFiltration
/-- Stage evaluation of `oneCritHorizFiltration`. -/
@[grind =] theorem oneCritHorizFiltration_apply (B : BGrid V m n) (ℓ : Fin (m + 1))
    (j : Fin (n + 1)) : HFil B ℓ j = B (ℓ, j) := rfl
/-- Subcomplex inclusion of slice `ℓ` terminal stage into `B (Fin.last m, Fin.last n)`. -/
theorem oneCritSlice_le_top (B : BGrid V m n) (ℓ : Fin (m + 1)) : HFil B ℓ ltop ≤ B gtop :=
  B.monotone (a := (ℓ, ltop)) (b := gtop) ⟨Fin.le_last ℓ, le_rfl⟩
/-- Subcomplex inclusion between consecutive horizontal slice terminal complexes. -/
theorem oneCritSlice_step_le (B : BGrid V m n) (k : Fin m) :
    HFil B k.castSucc ltop ≤ HFil B k.succ ltop :=
  B.monotone (a := (k.castSucc, ltop)) (b := (k.succ, ltop)) ⟨Fin.castSucc_le_succ k, le_rfl⟩
/-- On horizontal slice `ℓ`, entrance time of `σ` equals its second critical coordinate. -/
@[simp] theorem simplexEntranceTime_oneCritHorizFiltration {B : BGrid V m n} (hB : OneCrit B)
    (ℓ : Fin (m + 1)) {q : ℕ} (σ : (HFil B ℓ ltop).Simplex q) :
    simplexEntranceTime (HFil B ℓ) σ = (hB.criticalPair (oneCritSlice_le_top B ℓ σ.2.1)).2 := by
  have hσ_top : σ.1 ∈ B gtop := oneCritSlice_le_top B ℓ σ.2.1
  refine le_antisymm ?_ (((hB.mem_iff_criticalPair_le hσ_top ℓ _).mp
    ((simplexEntranceTime_le_iff (HFil B ℓ) σ _).mp le_rfl)).2)
  rw [simplexEntranceTime_le_iff, oneCritHorizFiltration_apply, hB.mem_iff_criticalPair_le hσ_top]
  exact ⟨((hB.mem_iff_criticalPair_le hσ_top ℓ ltop).mp σ.2.1).1, le_rfl⟩
/-- Vertical critical coordinate `j ↦ (criticalPair (colEquiv j)).1` indexing batch entrance. -/
noncomputable abbrev oneCritColLevel {B : BGrid V m n} (hB : OneCrit B) {p c : ℕ}
    (colEquiv : Fin c ≃ (B gtop).Simplex (p + 1)) (j : Fin c) : Fin (m + 1) :=
  (hB.criticalPair (colEquiv j).2.1).1
local notation "cLvl" => oneCritColLevel
/-- Pullback of an ambient `p`-cycle `x ∈ Z_p(K)` supported on `L ≤ K` to `Z_p(L)`. -/
noncomputable def pullbackCycleOfSupport {L K : PASC V} (h : L ≤ K) {p : ℕ}
    (x : K.ZModTwoChain p) (hx : x ∈ ZSub K p) (hsupp : ∀ σ : K.Simplex p, σ.1 ∉ L → x σ = 0) :
    ZSub L p :=
  let cL := Finsupp.comapDomain (Simplex.mapOfLE h) x (Simplex.mapOfLE_injective h).injOn
  have hm : zmodTwoChainMap h p cL = x := Finsupp.mapDomain_comapDomain (Simplex.mapOfLE h)
    (Simplex.mapOfLE_injective h) x fun σ hσ ↦
      ⟨⟨σ.1, by_contra fun hn ↦ (Finsupp.mem_support_iff.mp hσ) (hsupp σ hn), σ.2.2⟩,
        Subtype.ext rfl⟩
  ⟨cL, (zmodTwoChainMap_mem_zmodTwoCycleSubmodule_iff h).mp (hm.symm ▸ hx)⟩
@[simp] private lemma zmodTwoCycleMap_pullbackCycleOfSupport {L K : PASC V} (h : L ≤ K) {p : ℕ}
    (x : K.ZModTwoChain p) (hx : x ∈ ZSub K p) (hsupp : ∀ σ : K.Simplex p, σ.1 ∉ L → x σ = 0) :
    zmodTwoCycleMap h p (pullbackCycleOfSupport h x hx hsupp) = ⟨x, hx⟩ :=
  Subtype.ext (Finsupp.mapDomain_comapDomain (Simplex.mapOfLE h) (Simplex.mapOfLE_injective h) x
    fun σ hσ ↦ ⟨⟨σ.1, by_contra fun hn ↦ (Finsupp.mem_support_iff.mp hσ) (hsupp σ hn), σ.2.2⟩,
      Subtype.ext rfl⟩)
@[simp] private lemma pullbackCycleOfSupport_apply {L K : PASC V} (h : L ≤ K) {p : ℕ}
    (x : K.ZModTwoChain p) (hx : x ∈ ZSub K p) (hsupp : ∀ σ : K.Simplex p, σ.1 ∉ L → x σ = 0)
    (τ : L.Simplex p) : (pullbackCycleOfSupport h x hx hsupp).1 τ = x (Simplex.mapOfLE h τ) :=
  Finsupp.comapDomain_apply _ _ _ _
/-- Every nonzero entry `(i, j)` of `batchedReduced` at slice `ℓ` has row critical level `≤ ℓ`. -/
theorem batchedReduced_rowCrit_le {B : BGrid V m n} (hB : OneCrit B) {p r c : ℕ}
    (rowEquiv : Fin r ≃ (B gtop).Simplex p) (colEquiv : Fin c ≃ (B gtop).Simplex (p + 1))
    (ℓ : Fin (m + 1)) {i : Fin r} {j : Fin c}
    (hne : colVec (bRed (BMat (B gtop) rowEquiv colEquiv) (cLvl hB colEquiv) ℓ) j i ≠ 0) :
    (hB.criticalPair (rowEquiv i).2.1).1 ≤ ℓ := by
  classical
  set bdyMat := BMat (B gtop) rowEquiv colEquiv; set colLevel := cLvl hB colEquiv
  have hmem : colVec (bRed bdyMat colLevel ℓ) j ∈
      Span2 {v | ∃ j' : Fin c, (j' : ℕ) < c ∧ colVec (sliceMatrix bdyMat colLevel ℓ) j' = v} := by
    rw [← span_prefix_colVec_batchedReduced bdyMat colLevel ℓ c]
    exact Submodule.subset_span ⟨j, j.2, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ ∀ i' : Fin r, v i' ≠ 0 → (hB.criticalPair (rowEquiv i').2.1).1 ≤ ℓ)
    ?_ (fun _ h0 ↦ absurd rfl h0)
    (fun u w _ _ hu hw i' hs ↦ by
      by_cases h0 : u i' = 0; · rw [Pi.add_apply, h0, zero_add] at hs; exact hw i' hs
      · exact hu i' h0)
    (fun _ u _ hu i' hs ↦ hu i' fun h0 ↦ hs (by rw [Pi.smul_apply, h0, smul_zero])) hmem i hne
  rintro _ ⟨j', -, rfl⟩ i' hi'; rw [colVec_apply, sliceMatrix_apply] at hi'
  split_ifs at hi' with hle
  · dsimp only [bdyMat] at hi'; rw [zmodTwoBoundaryMatrix_apply] at hi'
    split_ifs at hi' with hsub
    · exact (hB.criticalPair_mono (rowEquiv i').2.1 (colEquiv j').2.1 hsub).1.trans hle
    · exact absurd rfl hi'
  · exact absurd rfl hi'
/-- Terminal `p`-cycle on slice `oneCritHorizFiltration B ℓ` represented by column `j`. -/
noncomputable def batchedSliceCycle {B : BGrid V m n} (hB : OneCrit B) {p r c : ℕ}
    (rowEquiv : Fin r ≃ (B gtop).Simplex p) (colEquiv : Fin c ≃ (B gtop).Simplex (p + 1))
    (ℓ : Fin (m + 1)) (j : Fin c) : Zlast (HFil B ℓ) p :=
  let bdyMat := BMat (B gtop) rowEquiv colEquiv; let colLevel := cLvl hB colEquiv
  let v := colVec (bRed bdyMat colLevel ℓ) j
  pullbackCycleOfSupport (oneCritSlice_le_top B ℓ) (chainFunEquiv rowEquiv v)
    (zmodTwoBoundarySubmodule_le_zmodTwoCycleSubmodule (B gtop) p <| by
      rw [mem_zmodTwoBoundarySubmodule_iff_mem_span_colVec _ rowEquiv colEquiv,
        LinearEquiv.symm_apply_apply]
      have hmem : v ∈ Span2
          {w | ∃ j' : Fin c, (j' : ℕ) < c ∧ colVec (sliceMatrix bdyMat colLevel ℓ) j' = w} := by
        rw [← span_prefix_colVec_batchedReduced bdyMat colLevel ℓ c]
        exact Submodule.subset_span ⟨j, j.2, rfl⟩
      refine (Submodule.span_le.mpr ?_) hmem; rintro _ ⟨j', -, rfl⟩
      by_cases hle : colLevel j' ≤ ℓ
      · rw [sliceMatrix_colVec_of_le bdyMat colLevel hle]; exact Submodule.subset_span ⟨j', rfl⟩
      · rw [sliceMatrix_colVec_of_gt bdyMat colLevel (not_le.mp hle)]; exact zero_mem _)
    (fun σ hσ ↦ by
      obtain ⟨i, rfl⟩ := rowEquiv.surjective σ; rw [chainFunEquiv_apply_equiv]
      by_contra hne; apply hσ
      rw [oneCritHorizFiltration_apply, hB.mem_iff_criticalPair_le (rowEquiv i).2.1]
      exact ⟨batchedReduced_rowCrit_le hB rowEquiv colEquiv ℓ hne, Fin.le_last _⟩)
/-- Pushing `batchedSliceCycle` into `B (Fin.last m, Fin.last n)` gives column `j` of `bRed`. -/
theorem coe_zmodTwoCycleMap_batchedSliceCycle {B : BGrid V m n} (hB : OneCrit B)
    {p r c : ℕ} (rowEquiv : Fin r ≃ (B gtop).Simplex p)
    (colEquiv : Fin c ≃ (B gtop).Simplex (p + 1)) (ℓ : Fin (m + 1)) (j : Fin c) :
    ((zmodTwoCycleMap (oneCritSlice_le_top B ℓ) p
      (batchedSliceCycle hB rowEquiv colEquiv ℓ j) : ZSub (B gtop) p) : (B gtop).ZModTwoChain p) =
      chainFunEquiv rowEquiv (colVec (bRed (BMat (B gtop) rowEquiv colEquiv)
        (cLvl hB colEquiv) ℓ) j) := by
  rw [batchedSliceCycle, zmodTwoCycleMap_pullbackCycleOfSupport]
/-- Coordinate characterization of `BdySub` on `HFil B ℓ` by columns with critical pair `≤(ℓ,t)`. -/
theorem mem_filtrationBoundarySubmodule_oneCritHorizFiltration_iff {B : BGrid V m n}
    (hB : OneCrit B) {p r c : ℕ} (rowEquiv : Fin r ≃ (B gtop).Simplex p)
    (colEquiv : Fin c ≃ (B gtop).Simplex (p + 1)) (ℓ : Fin (m + 1)) (t : Fin (n + 1))
    (α : Zlast (HFil B ℓ) p) : α ∈ BdySub (HFil B ℓ) p t ↔
      (chainFunEquiv rowEquiv).symm (zmodTwoCycleMap (oneCritSlice_le_top B ℓ) p α).1 ∈
        Span2 {w | ∃ j : Fin c, cLvl hB colEquiv j ≤ ℓ ∧
          (hB.criticalPair (colEquiv j).2.1).2 ≤ t ∧
          colVec (BMat (B gtop) rowEquiv colEquiv) j = w} := by
  let hℓ_top := oneCritSlice_le_top B ℓ; let ht_ℓ := (HFil B ℓ).monotone (Fin.le_last t)
  have hinj : α ∈ BdySub (HFil B ℓ) p t ↔ (zmodTwoCycleMap hℓ_top p α).1 ∈
      (BSub ((HFil B ℓ) t) p).map (zmodTwoChainMap (ht_ℓ.trans hℓ_top) p) :=
    ⟨fun ⟨c, hc, hcEq⟩ ↦ ⟨c, hc, (LinearMap.congr_fun (zmodTwoChainMap_comp ht_ℓ hℓ_top p)
      c).symm.trans (congrArg (zmodTwoChainMap hℓ_top p) hcEq)⟩,
     fun ⟨c, hc, hcEq⟩ ↦ ⟨c, hc, zmodTwoChainMap_injective hℓ_top p
      ((LinearMap.congr_fun (zmodTwoChainMap_comp ht_ℓ hℓ_top p) c).trans hcEq)⟩⟩
  refine hinj.trans ((mem_map_zmodTwoBoundarySubmodule_iff (ht_ℓ.trans hℓ_top) rowEquiv colEquiv
    _).trans ?_)
  rw [show {w | ∃ j : Fin c, (colEquiv j).1 ∈ (HFil B ℓ) t ∧
      colVec (BMat (B gtop) rowEquiv colEquiv) j = w} =
    {w | ∃ j : Fin c, cLvl hB colEquiv j ≤ ℓ ∧ (hB.criticalPair (colEquiv j).2.1).2 ≤ t ∧
      colVec (BMat (B gtop) rowEquiv colEquiv) j = w} from Set.ext fun _ ↦ exists_congr fun j ↦ by
        rw [oneCritHorizFiltration_apply, hB.mem_iff_criticalPair_le (colEquiv j).2.1 ℓ t,
          and_assoc]]
/-- Death-index formula for `batchedSliceCycle` at slice `ℓ`. -/
theorem cycleDeathIndex_batchedSliceCycle {B : BGrid V m n} (hB : OneCrit B) {p r c : ℕ}
    (rowEquiv : Fin r ≃ (B gtop).Simplex p) {colEquiv : Fin c ≃ (B gtop).Simplex (p + 1)}
    (hCol : Monotone (fun j ↦ (hB.criticalPair (colEquiv j).2.1).2))
    (ℓ : Fin (m + 1)) (htrivℓ : TrivLast (HFil B ℓ) p) {j : Fin c}
    (hj : colVec (bRed (BMat (B gtop) rowEquiv colEquiv) (cLvl hB colEquiv) ℓ) j ≠ 0) :
    cycleDeathIndex (HFil B ℓ) htrivℓ (batchedSliceCycle hB rowEquiv colEquiv ℓ j) =
      (hB.criticalPair (colEquiv j).2.1).2 := by
  let bdyMat := BMat (B gtop) rowEquiv colEquiv; let colLevel := cLvl hB colEquiv
  let colDeath : Fin c →o Fin (n + 1) := ⟨fun k ↦ (hB.criticalPair (colEquiv k).2.1).2, hCol⟩
  exact cycleDeathIndex_of_isColReduced htrivℓ (isColReduced_batchedReduced bdyMat colLevel ℓ)
    (batchedSliceCycle hB rowEquiv colEquiv ℓ)
    (emb := (chainFunEquiv rowEquiv).symm.toLinearMap.comp
      ((ZSub (B gtop) p).subtype.comp (zmodTwoCycleMap (oneCritSlice_le_top B ℓ) p)))
    (fun k ↦ by
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, coe_zmodTwoCycleMap_batchedSliceCycle,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl)
    (fun t α ↦ (mem_filtrationBoundarySubmodule_oneCritHorizFiltration_iff hB rowEquiv colEquiv
      ℓ t α).trans
      ⟨fun h ↦ (span_colDeath_le_batchedReduced bdyMat colLevel colDeath ℓ t).symm.le h,
       fun h ↦ (span_colDeath_le_batchedReduced bdyMat colLevel colDeath ℓ t).le h⟩) hj
/-- Birth-index formula for `batchedSliceCycle` at slice `ℓ` from column pivot `some i`. -/
theorem cycleBirthIndex_batchedSliceCycle {B : BGrid V m n} (hB : OneCrit B) {p r c : ℕ}
    {rowEquiv : Fin r ≃ (B gtop).Simplex p}
    (hRow : Monotone (fun i ↦ (hB.criticalPair (rowEquiv i).2.1).2))
    (colEquiv : Fin c ≃ (B gtop).Simplex (p + 1)) (ℓ : Fin (m + 1)) {j : Fin c} {i : Fin r}
    (hpiv : colPivot (colVec (bRed (BMat (B gtop) rowEquiv colEquiv)
      (cLvl hB colEquiv) ℓ) j) = some i) :
    cycleBirthIndex (HFil B ℓ) (batchedSliceCycle hB rowEquiv colEquiv ℓ j) =
      (hB.criticalPair (rowEquiv i).2.1).2 := by
  let hℓ_top := oneCritSlice_le_top B ℓ; have hi_ne := ne_zero_of_colPivot_eq_some hpiv
  have hi_1 : (hB.criticalPair (rowEquiv i).2.1).1 ≤ ℓ :=
    batchedReduced_rowCrit_le hB rowEquiv colEquiv ℓ hi_ne
  apply le_antisymm
  · rw [cycleBirthIndex_le_iff, mem_filtrationCycleSubmodule_iff_apply_eq_zero]
    intro σ hσ; let i' := rowEquiv.symm (Simplex.mapOfLE hℓ_top σ)
    have hi'_eq : rowEquiv i' = Simplex.mapOfLE hℓ_top σ := rowEquiv.apply_symm_apply _
    have hi'_1 : (hB.criticalPair (rowEquiv i').2.1).1 ≤ ℓ :=
      ((hB.mem_iff_criticalPair_le (rowEquiv i').2.1 ℓ ltop).mp (hi'_eq ▸ σ.2.1)).1
    have hlt2 : (hB.criticalPair (rowEquiv i).2.1).2 < (hB.criticalPair (rowEquiv i').2.1).2 := by
      by_contra hnot; apply hσ
      rw [oneCritHorizFiltration_apply, show σ.1 = (rowEquiv i').1 from
        congrArg Subtype.val hi'_eq.symm, hB.mem_iff_criticalPair_le (rowEquiv i').2.1]
      exact ⟨hi'_1, not_lt.mp hnot⟩
    rw [batchedSliceCycle, pullbackCycleOfSupport_apply, ← hi'_eq, chainFunEquiv_apply_equiv]
    exact eq_zero_of_gt_of_colPivot_eq_some hpiv
      (by_contra fun hnot ↦ not_le_of_gt hlt2 (hRow (not_lt.mp hnot)))
  · set t := cycleBirthIndex (HFil B ℓ) (batchedSliceCycle hB rowEquiv colEquiv ℓ j)
    have hmem := (mem_filtrationCycleSubmodule_iff_apply_eq_zero _ p t _).mp
      ((cycleBirthIndex_le_iff _ _ t).mp le_rfl)
    let τ : (HFil B ℓ ltop).Simplex p := ⟨(rowEquiv i).1,
      (hB.mem_iff_criticalPair_le (rowEquiv i).2.1 ℓ ltop).mpr ⟨hi_1, Fin.le_last _⟩,
      (rowEquiv i).2.2⟩
    have hτ_mem : τ.1 ∈ B (ℓ, t) := by
      by_contra hnot; have h0 := hmem τ hnot
      rw [batchedSliceCycle, pullbackCycleOfSupport_apply,
        show Simplex.mapOfLE hℓ_top τ = rowEquiv i from Subtype.ext rfl,
        chainFunEquiv_apply_equiv] at h0
      exact hi_ne h0
    exact ((hB.mem_iff_criticalPair_le (rowEquiv i).2.1 ℓ t).mp hτ_mem).2
/-- Batched `BarcodeBasis` on slice `oneCritHorizFiltration B ℓ` from nonzero columns of `bRed`. -/
noncomputable def barcodeBasisOfBatchedReduced {B : BGrid V m n} (hB : OneCrit B) {p r c : ℕ}
    {rowEquiv : Fin r ≃ (B gtop).Simplex p}
    (hRow : Monotone (fun i ↦ (hB.criticalPair (rowEquiv i).2.1).2))
    {colEquiv : Fin c ≃ (B gtop).Simplex (p + 1)}
    (hCol : Monotone (fun j ↦ (hB.criticalPair (colEquiv j).2.1).2))
    (ℓ : Fin (m + 1)) (htrivℓ : TrivLast (HFil B ℓ) p) :
    BarcodeBasis (HFil B ℓ) p htrivℓ
      {j : Fin c // colVec (bRed (BMat (B gtop) rowEquiv colEquiv) (cLvl hB colEquiv) ℓ) j ≠ 0} :=
  let hℓ_top := oneCritSlice_le_top B ℓ; let bdyMat := BMat (B gtop) rowEquiv colEquiv
  let colLevel := cLvl hB colEquiv
  let colDeath : Fin c →o Fin (n + 1) := ⟨fun k ↦ (hB.criticalPair (colEquiv k).2.1).2, hCol⟩
  let emb := (chainFunEquiv rowEquiv).symm.toLinearMap.comp
    ((ZSub (B gtop) p).subtype.comp (zmodTwoCycleMap hℓ_top p))
  barcodeBasisOfColReduced htrivℓ (isColReduced_batchedReduced bdyMat colLevel ℓ)
    (batchedSliceCycle hB rowEquiv colEquiv ℓ) (emb := emb)
    ((chainFunEquiv rowEquiv).symm.injective.comp
      (Subtype.val_injective.comp (zmodTwoCycleMap_injective hℓ_top p)))
    (fun k ↦ by
      dsimp only [emb]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, coe_zmodTwoCycleMap_batchedSliceCycle,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
    hRow
    (fun t α ↦ (mem_filtrationBoundarySubmodule_oneCritHorizFiltration_iff hB rowEquiv colEquiv
      ℓ t α).trans
      ⟨fun h ↦ (span_colDeath_le_batchedReduced bdyMat colLevel colDeath ℓ t).symm.le h,
       fun h ↦ (span_colDeath_le_batchedReduced bdyMat colLevel colDeath ℓ t).le h⟩)
    (fun t γ hγ i hne ↦ by
      have hne' : zmodTwoChainMap hℓ_top p γ.1 (rowEquiv i) ≠ 0 := by
        dsimp only [emb] at hne
        simpa only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
          chainFunEquiv_symm_apply, coe_zmodTwoCycleMap] using hne
      have hi_mem : (rowEquiv i).1 ∈ B (ℓ, ltop) := by_contra fun hnot ↦
        hne' (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨τ, hτ⟩ ↦ hnot (hτ ▸ τ.2.1))
      let τ : (HFil B ℓ ltop).Simplex p := ⟨(rowEquiv i).1, hi_mem, (rowEquiv i).2.2⟩
      have hγτ : γ.1 τ ≠ 0 := fun h0 ↦ hne' <| by
        classical
        rw [← show Simplex.mapOfLE hℓ_top τ = rowEquiv i from Subtype.ext rfl, zmodTwoChainMap_def,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_; dsimp only; rw [Finsupp.single_apply]
        split_ifs with hEq <;> [exact Simplex.mapOfLE_injective hℓ_top hEq ▸ h0; rfl]
      exact ((hB.mem_iff_criticalPair_le (rowEquiv i).2.1 ℓ t).mp (by_contra fun hnot ↦
        hγτ ((mem_filtrationCycleSubmodule_iff_apply_eq_zero _ p t γ).mp hγ τ hnot))).2)
    (fun j i hpiv ↦ cycleBirthIndex_batchedSliceCycle hB hRow colEquiv ℓ hpiv)
/-- Evaluation of `(barcodeBasisOfBatchedReduced ...).basis` at `j`. -/
@[simp] theorem barcodeBasisOfBatchedReduced_basis_apply {B : BGrid V m n} (hB : OneCrit B)
    {p r c : ℕ} {rowEquiv : Fin r ≃ (B gtop).Simplex p}
    (hRow : Monotone (fun i ↦ (hB.criticalPair (rowEquiv i).2.1).2))
    {colEquiv : Fin c ≃ (B gtop).Simplex (p + 1)}
    (hCol : Monotone (fun j ↦ (hB.criticalPair (colEquiv j).2.1).2))
    (ℓ : Fin (m + 1)) (htrivℓ : TrivLast (HFil B ℓ) p)
    (j : {j : Fin c // colVec (bRed (BMat (B gtop) rowEquiv colEquiv)
      (cLvl hB colEquiv) ℓ) j ≠ 0}) :
    (barcodeBasisOfBatchedReduced hB hRow hCol ℓ htrivℓ).basis j =
      batchedSliceCycle hB rowEquiv colEquiv ℓ j.1 := by
  unfold barcodeBasisOfBatchedReduced barcodeBasisOfColReduced; dsimp only
  exact Module.Basis.mk_apply (R := ZMod 2) (M := Zlast (HFil B ℓ) p) _ _ j
private lemma basis_repr_eq_one_iff_of_sum {M₁ W : Type*} [AddCommGroup M₁] [Module (ZMod 2) M₁]
    [AddCommGroup W] [Module (ZMod 2) W] {c : ℕ} {v₁ : Fin c → W}
    (b₁ : Module.Basis {u : Fin c // v₁ u ≠ 0} (ZMod 2) M₁) {ψ : M₁ →ₗ[ZMod 2] W}
    (hψ : Function.Injective ψ) (hb₁ : ∀ u : {u : Fin c // v₁ u ≠ 0}, ψ (b₁ u) = v₁ u.1)
    {y : M₁} {L : List (Fin c)} {j₀ : Fin c} (hnd : j₀ ∉ L) (hL_nz : ∀ m ∈ L, v₁ m ≠ 0)
    (hy : ψ y = (∑ m ∈ L.toFinset, v₁ m) + v₁ j₀) (i : {u : Fin c // v₁ u ≠ 0}) :
    b₁.repr y i = 1 ↔ i.1 ∈ L ∨ i.1 = j₀ := by
  classical
  let yS : M₁ := ∑ m ∈ L.toFinset.attach, b₁ ⟨m.1, hL_nz m.1 (List.mem_toFinset.mp m.2)⟩
  have hsum : ψ yS = ∑ m ∈ L.toFinset, v₁ m := by
    dsimp only [yS]; rw [map_sum, Finset.sum_congr rfl fun m _ ↦ hb₁ _,
      Finset.sum_attach L.toFinset v₁]
  have hD : ∃ yD : M₁, ψ yD = v₁ j₀ ∧ b₁.repr yD i = if i.1 = j₀ then 1 else 0 := by
    by_cases hj : v₁ j₀ = 0
    · refine ⟨0, by rw [map_zero, hj], ?_⟩
      rw [map_zero, Finsupp.zero_apply, ite_eq_right_iff.mpr fun h ↦ ?_]
      rw [← h] at hj; exact (i.2 hj).elim
    · refine ⟨b₁ ⟨j₀, hj⟩, hb₁ ⟨j₀, hj⟩, ?_⟩; by_cases hij : i.1 = j₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
          show (⟨j₀, hj⟩ : {u : Fin c // v₁ u ≠ 0}) = i from Subtype.ext hij.symm,
          b₁.repr_self, Finsupp.single_eq_same]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          b₁.repr_self, Finsupp.single_eq_of_ne (fun hEq ↦ hij (congrArg Subtype.val hEq))]
  rcases hD with ⟨yD, hyD_ψ, hyD_r⟩
  have hy_eq : y = yS + yD := hψ (by rw [hy, map_add, hsum, hyD_ψ])
  have hS : b₁.repr yS i = if i.1 ∈ L then 1 else 0 := by
    dsimp only [yS]; rw [map_sum, Finsupp.finsetSum_apply]; by_cases him : i.1 ∈ L
    · have hiF : i.1 ∈ L.toFinset := List.mem_toFinset.mpr him
      rw [ite_eq_left_iff.mpr fun h ↦ absurd him h, Finset.sum_eq_single ⟨i.1, hiF⟩]
      · rw [show (⟨i.1, hL_nz i.1 him⟩ : {u : Fin c // v₁ u ≠ 0}) = i from Subtype.ext rfl,
          b₁.repr_self, Finsupp.single_eq_same]
      · rintro ⟨m, _⟩ _ hne; rw [b₁.repr_self, Finsupp.single_eq_of_ne]
        exact fun hEq ↦ hne (Subtype.ext (congrArg Subtype.val hEq : i.1 = m).symm)
      · exact fun hn ↦ (hn (Finset.mem_attach _ ⟨i.1, hiF⟩)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h him]
      refine Finset.sum_eq_zero fun ⟨m, hmF⟩ _ ↦ ?_; rw [b₁.repr_self, Finsupp.single_eq_of_ne]
      exact fun hEq ↦ him ((congrArg Subtype.val hEq) ▸ List.mem_toFinset.mp hmF)
  rw [hy_eq, map_add, Finsupp.add_apply, hS, hyD_r]
  by_cases h1 : i.1 ∈ L <;> by_cases h2 : i.1 = j₀
  · exact absurd (h2 ▸ h1) hnd
  all_goals simp [h1, h2, hnd]
/-- On-the-fly Graphcode edge theorem: between consecutive slices `k.castSucc` and `k.succ`, the
transition coordinate of `j` along `i` is `1` iff `i.1 ∈ reduceColTrace B_step j.1 ∨ i.1 = j.1`. -/
theorem batchedReduced_cycleMap_repr_iff {B : BGrid V m n} (hB : OneCrit B) {p r c : ℕ}
    {rowEquiv : Fin r ≃ (B gtop).Simplex p}
    (hRow : Monotone (fun i ↦ (hB.criticalPair (rowEquiv i).2.1).2))
    {colEquiv : Fin c ≃ (B gtop).Simplex (p + 1)}
    (hCol : Monotone (fun j ↦ (hB.criticalPair (colEquiv j).2.1).2)) (k : Fin m)
    (htriv₀ : TrivLast (HFil B k.castSucc) p) (htriv₁ : TrivLast (HFil B k.succ) p)
    (j : {j : Fin c // colVec (bRed (BMat (B gtop) rowEquiv colEquiv)
      (cLvl hB colEquiv) k.castSucc) j ≠ 0})
    (i : {i : Fin c // colVec (bRed (BMat (B gtop) rowEquiv colEquiv)
      (cLvl hB colEquiv) k.succ) i ≠ 0}) :
    let bdyMat := BMat (B gtop) rowEquiv colEquiv; let colLevel := cLvl hB colEquiv
    let B_step := insertBatch (bRed bdyMat colLevel k.castSucc) bdyMat colLevel k.succ
    (barcodeBasisOfBatchedReduced hB hRow hCol k.succ htriv₁).basis.repr
        (zmodTwoCycleMap (oneCritSlice_step_le B k) p
          ((barcodeBasisOfBatchedReduced hB hRow hCol k.castSucc htriv₀).basis j)) i = 1 ↔
      i.1 ∈ reduceColTrace B_step j.1 ∨ i.1 = j.1 := by
  classical intro bdyMat colLevel B_step
  let h₁_top := oneCritSlice_le_top B k.succ; let h_inc := oneCritSlice_step_le B k
  let ψ := (chainFunEquiv rowEquiv).symm.toLinearMap.comp
    ((ZSub (B gtop) p).subtype.comp (zmodTwoCycleMap h₁_top p))
  have hψ_inj : Function.Injective ψ := (chainFunEquiv rowEquiv).symm.injective.comp
    (Subtype.val_injective.comp (zmodTwoCycleMap_injective h₁_top p))
  have hj_le : colLevel j.1 ≤ k.castSucc :=
    not_lt.mp fun hlt ↦ j.2 (batchedReduced_colVec_eq_zero_of_lt bdyMat colLevel hlt)
  rcases batchedReduced_step_decomposition bdyMat colLevel k hj_le with ⟨hcol_eq, htrace_nz, _, _⟩
  refine basis_repr_eq_one_iff_of_sum
    (barcodeBasisOfBatchedReduced hB hRow hCol k.succ htriv₁).basis hψ_inj
    (fun u ↦ ?_) (fun h ↦ lt_irrefl _ (htrace_nz j.1 h).1) (fun m hm ↦ (htrace_nz m hm).2) ?_ i
  · change (chainFunEquiv rowEquiv).symm (zmodTwoCycleMap h₁_top p _).1 = _
    rw [barcodeBasisOfBatchedReduced_basis_apply, coe_zmodTwoCycleMap_batchedSliceCycle,
      LinearEquiv.symm_apply_apply]
  · have hcomp := LinearMap.congr_fun (zmodTwoCycleMap_comp h_inc h₁_top p)
      ((barcodeBasisOfBatchedReduced hB hRow hCol k.castSucc htriv₀).basis j)
    simp only [LinearMap.comp_apply] at hcomp
    change (chainFunEquiv rowEquiv).symm (zmodTwoCycleMap h₁_top p _).1 = _
    rw [hcomp, barcodeBasisOfBatchedReduced_basis_apply, coe_zmodTwoCycleMap_batchedSliceCycle,
      LinearEquiv.symm_apply_apply]; exact hcol_eq
end OneCriticalBatched
section OneCriticalWitness
variable {V : Type u} {m n : ℕ}
/-- Simplicial bifiltration on `Fin (m + 1) × Fin (n + 1)` induced by two face-monotone weights. -/
def oneCritBifiltrationOfWeights (K : PASC V) {w₁ : Finset V → Fin (m + 1)}
    {w₂ : Finset V → Fin (n + 1)} (hw₁ : K.IsFaceMonotone w₁) (hw₂ : K.IsFaceMonotone w₂) :
    BGrid V m n where
  toFun p := ⟨{σ | σ ∈ K ∧ w₁ σ ≤ p.1 ∧ w₂ σ ≤ p.2}, fun {_} hσ ↦
    ⟨(K.isRelLowerSet_faces hσ.1).1, fun _ hτσ hτ ↦ ⟨(K.isRelLowerSet_faces hσ.1).2 hτσ hτ,
      (hw₁ hσ.1 hτ hτσ).trans hσ.2.1, (hw₂ hσ.1 hτ hτσ).trans hσ.2.2⟩⟩⟩
  monotone' _ _ hpq _ hσ := ⟨hσ.1, hσ.2.1.trans hpq.1, hσ.2.2.trans hpq.2⟩
/-- Membership characterization for `oneCritBifiltrationOfWeights`. -/
@[simp, grind =] theorem mem_oneCritBifiltrationOfWeights_iff (K : PASC V)
    {w₁ : Finset V → Fin (m + 1)} {w₂ : Finset V → Fin (n + 1)} (hw₁ : K.IsFaceMonotone w₁)
    (hw₂ : K.IsFaceMonotone w₂) (p : Fin (m + 1) × Fin (n + 1)) (σ : Finset V) :
    σ ∈ oneCritBifiltrationOfWeights K hw₁ hw₂ p ↔ σ ∈ K ∧ w₁ σ ≤ p.1 ∧ w₂ σ ≤ p.2 := Iff.rfl
/-- Terminal complex of `oneCritBifiltrationOfWeights K hw₁ hw₂` equals `K`. -/
@[simp] theorem oneCritBifiltrationOfWeights_last (K : PASC V) {w₁ : Finset V → Fin (m + 1)}
    {w₂ : Finset V → Fin (n + 1)} (hw₁ : K.IsFaceMonotone w₁) (hw₂ : K.IsFaceMonotone w₂) :
    oneCritBifiltrationOfWeights K hw₁ hw₂ gtop = K := SetLike.ext fun _ ↦ by simp [Fin.le_last]
/-- Any pair of face-monotone weights on `K` induces a `1`-critical simplicial bifiltration. -/
theorem isOneCriticalBifiltration_of_faceMonotone_pair (K : PASC V) {w₁ : Finset V → Fin (m + 1)}
    {w₂ : Finset V → Fin (n + 1)} (hw₁ : K.IsFaceMonotone w₁) (hw₂ : K.IsFaceMonotone w₂) :
    IsOneCriticalBifiltration (oneCritBifiltrationOfWeights K hw₁ hw₂) :=
  fun σ hσ ↦ ⟨(w₁ σ, w₂ σ), fun _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hσ.1, h⟩⟩⟩
/-- Critical entrance pair of `σ` in `oneCritBifiltrationOfWeights K hw₁ hw₂` is `(w₁ σ, w₂ σ)`. -/
@[simp] theorem criticalPair_oneCritBifiltrationOfWeights (K : PASC V)
    {w₁ : Finset V → Fin (m + 1)} {w₂ : Finset V → Fin (n + 1)} (hw₁ : K.IsFaceMonotone w₁)
    (hw₂ : K.IsFaceMonotone w₂) {σ : Finset V}
    (hσ : σ ∈ oneCritBifiltrationOfWeights K hw₁ hw₂ gtop) :
    (isOneCriticalBifiltration_of_faceMonotone_pair K hw₁ hw₂).criticalPair hσ = (w₁ σ, w₂ σ) :=
  (isOneCriticalBifiltration_of_faceMonotone_pair K hw₁ hw₂).criticalPair_unique hσ fun _ _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨hσ.1, h⟩⟩
/-- Decidable membership in `fig3TerminalComplex`. -/
local instance instDecidableMemFig3TerminalBifil : DecidablePred (· ∈ fig3TerminalComplex) :=
  fun σ ↦ inferInstanceAs (Decidable (σ.Nonempty ∧ (σ ⊆ {0, 1, 3} ∨ σ ⊆ {1, 2, 3})))
/-- Vertical critical weight `w₁ : Finset (Fin 4) → Fin 2` placing `{1, 2, 3}` on slice `0`. -/
def twoTriCritWeight₁ (σ : Finset (Fin 4)) : Fin 2 := if (0 : Fin 4) ∈ σ then 1 else 0
/-- Horizontal critical weight `w₂ : Finset (Fin 4) → Fin 3` on `fig3TerminalComplex`. -/
def twoTriCritWeight₂ (σ : Finset (Fin 4)) : Fin 3 :=
  if σ = {1, 2, 3} then 2 else if {1, 3} ⊆ σ then 1 else 0
/-- Concrete two-slice `1`-critical simplicial bifiltration on `fig3TerminalComplex`. -/
def twoTriOneCritBifiltration : Fin 2 × Fin 3 →o PASC (Fin 4) :=
  oneCritBifiltrationOfWeights fig3TerminalComplex
    (isFaceMonotone_iff.mpr fun σ τ hσ hτ hτσ ↦ (by decide : ∀ s ∈ fig3TerminalComplex,
      ∀ t : Finset (Fin 4), t.Nonempty → t ⊆ s → twoTriCritWeight₁ t ≤ twoTriCritWeight₁ s)
      σ hσ τ hτ hτσ)
    (isFaceMonotone_iff.mpr fun σ τ hσ hτ hτσ ↦ (by decide : ∀ s ∈ fig3TerminalComplex,
      ∀ t : Finset (Fin 4), t.Nonempty → t ⊆ s → twoTriCritWeight₂ t ≤ twoTriCritWeight₂ s)
      σ hσ τ hτ hτσ)
local notation "TT" => twoTriOneCritBifiltration
/-- `twoTriOneCritBifiltration` is a `1`-critical bifiltration. -/
theorem isOneCritical_twoTriOneCritBifiltration : IsOneCriticalBifiltration TT :=
  isOneCriticalBifiltration_of_faceMonotone_pair _ _ _
/-- Critical entrance pair of `σ` in `twoTriOneCritBifiltration`. -/
@[simp] theorem criticalPair_twoTriOneCritBifiltration {σ : Finset (Fin 4)} (hσ : σ ∈ TT gtop) :
    isOneCritical_twoTriOneCritBifiltration.criticalPair hσ =
      (twoTriCritWeight₁ σ, twoTriCritWeight₂ σ) :=
  criticalPair_oneCritBifiltrationOfWeights _ _ _ hσ
/-- Decidable membership in `twoTriOneCritBifiltration p`. -/
local instance instDecidableMemTwoTriBifil (p : Fin 2 × Fin 3) : DecidablePred (· ∈ TT p) :=
  fun σ ↦ decidable_of_iff (_ ∧ _ ∧ _) (mem_oneCritBifiltrationOfWeights_iff _ _ _ p σ).symm
/-- Enumeration helper building `Fin N ≃ L.Simplex q` from an injective exhaustive tuple. -/
noncomputable def simplexEquivOfFin {L : PASC (Fin 4)} {q N : ℕ} (f : Fin N → L.Simplex q)
    (hinj : Function.Injective (fun i ↦ (f i).1))
    (hsurj : ∀ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard (q + 1),
      s ∈ L → ∃ i : Fin N, (f i).1 = s) : Fin N ≃ L.Simplex q :=
  Equiv.ofBijective f ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun σ ↦
    let ⟨i, hi⟩ := hsurj σ.1 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, σ.2.2⟩) σ.2.1
    ⟨i, Subtype.ext hi⟩⟩
@[simp] private lemma simplexEquivOfFin_apply {L : PASC (Fin 4)} {q N : ℕ} (f : Fin N → L.Simplex q)
    (hinj : Function.Injective (fun i ↦ (f i).1))
    (hsurj : ∀ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard (q + 1),
      s ∈ L → ∃ i : Fin N, (f i).1 = s) (i : Fin N) : simplexEquivOfFin f hinj hsurj i = f i := rfl
/-- Triviality of terminal degree-`1` homology on slice `0` of `twoTriOneCritBifiltration`. -/
theorem hasTrivialTerminalHomology_twoTriSlice₀ : TrivLast (oneCritHorizFiltration TT 0) 1 := by
  let K₀ := TT (0, ltop); change Subsingleton (ZModTwoHomology K₀ 1)
  let vFun : Fin 3 → K₀.Simplex 0 := ![⟨{1}, by decide⟩, ⟨{2}, by decide⟩, ⟨{3}, by decide⟩]
  let eFun : Fin 3 → K₀.Simplex 1 :=
    ![⟨{1, 2}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩]
  let tFun : Fin 1 → K₀.Simplex 2 := ![⟨{1, 2, 3}, by decide⟩]
  let vEq := simplexEquivOfFin vFun (by decide) (by decide)
  let eEq := simplexEquivOfFin eFun (by decide) (by decide)
  let tEq := simplexEquivOfFin tFun (by decide) (by decide)
  let M₀ : Matrix (Fin 3) (Fin 3) (ZMod 2) := .of fun i j ↦ if (vFun i).1 ⊆ (eFun j).1 then 1 else 0
  let M₁ : Matrix (Fin 3) (Fin 1) (ZMod 2) := .of fun i j ↦ if (eFun i).1 ⊆ (tFun j).1 then 1 else 0
  have hM₀ : BMat K₀ vEq eEq = M₀ := by ext i j; simp [vEq, eEq, M₀]; split_ifs with h <;> simp [h]
  have hM₁ : BMat K₀ eEq tEq = M₁ := by ext i j; simp [eEq, tEq, M₁]; split_ifs with h <;> simp [h]
  rw [subsingleton_zmodTwoHomology_iff]
  refine le_antisymm (zmodTwoBoundarySubmodule_le_zmodTwoCycleSubmodule K₀ 1) fun c hc ↦ ?_
  rw [mem_zmodTwoBoundarySubmodule_iff_mem_span_colVec K₀ eEq tEq c, hM₁]
  let u := (chainFunEquiv eEq).symm c; change u ∈ _
  have hbd := chainFunEquiv_mulVecLin_zmodTwoBoundaryMatrix K₀ vEq eEq u
  rw [hM₀, LinearEquiv.apply_symm_apply, mem_zmodTwoCycleSubmodule_succ.mp hc,
    LinearEquiv.map_eq_zero_iff] at hbd
  rw [(by decide : ∀ w : Fin 3 → ZMod 2, M₀.mulVec w = 0 → w = w 0 • colVec M₁ 0) u hbd]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
/-- Triviality of terminal degree-`1` homology on slice `1` of `twoTriOneCritBifiltration`. -/
theorem hasTrivialTerminalHomology_twoTriSlice₁ : TrivLast (oneCritHorizFiltration TT 1) 1 := by
  have hEq : oneCritHorizFiltration TT ltop ltop = fig3TerminalComplex := by
    rw [oneCritHorizFiltration_apply, twoTriOneCritBifiltration, oneCritBifiltrationOfWeights_last]
  change Subsingleton (ZModTwoHomology (oneCritHorizFiltration TT ltop ltop) 1)
  rw [hEq]; exact subsingleton_zmodTwoHomology_fig3Terminal
/-- Ordered `1`-simplices of `twoTriOneCritBifiltration (Fin.last 1, Fin.last 2)`. -/
def twoTriRowFun : Fin 5 → (TT gtop).Simplex 1 := ![⟨{0, 1}, by decide⟩, ⟨{0, 3}, by decide⟩,
  ⟨{1, 2}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩]
/-- Ordered `2`-simplices of `twoTriOneCritBifiltration (Fin.last 1, Fin.last 2)`. -/
def twoTriColFun : Fin 2 → (TT gtop).Simplex 2 := ![⟨{0, 1, 3}, by decide⟩, ⟨{1, 2, 3}, by decide⟩]
/-- Second-coordinate-monotone `1`-simplex enumeration for `twoTriOneCritBifiltration`. -/
noncomputable def twoTriRowEquiv : Fin 5 ≃ (TT gtop).Simplex 1 :=
  simplexEquivOfFin twoTriRowFun (by decide) (by decide)
/-- Second-coordinate-monotone `2`-simplex enumeration for `twoTriOneCritBifiltration`. -/
noncomputable def twoTriColEquiv : Fin 2 ≃ (TT gtop).Simplex 2 :=
  simplexEquivOfFin twoTriColFun (by decide) (by decide)
/-- Monotonicity of second critical coordinates along `twoTriRowEquiv`. -/
theorem twoTriRowEquiv_monotone : Monotone (fun i ↦
    (isOneCritical_twoTriOneCritBifiltration.criticalPair (twoTriRowEquiv i).2.1).2) := by
  rw [show (fun i ↦ (isOneCritical_twoTriOneCritBifiltration.criticalPair (twoTriRowEquiv i).2.1).2)
    = fun i ↦ twoTriCritWeight₂ (twoTriRowFun i).1 by ext i; simp [twoTriRowEquiv]]; decide
/-- Monotonicity of second critical coordinates along `twoTriColEquiv`. -/
theorem twoTriColEquiv_monotone : Monotone (fun j ↦
    (isOneCritical_twoTriOneCritBifiltration.criticalPair (twoTriColEquiv j).2.1).2) := by
  rw [show (fun j ↦ (isOneCritical_twoTriOneCritBifiltration.criticalPair (twoTriColEquiv j).2.1).2)
    = fun j ↦ twoTriCritWeight₂ (twoTriColFun j).1 by ext j; simp [twoTriColEquiv]]; decide
/-- Computable `5 × 2` degree-`1` boundary matrix of `twoTriOneCritBifiltration`. -/
def twoTriBdyMat : Matrix (Fin 5) (Fin 2) (ZMod 2) :=
  .of fun i j ↦ if (twoTriRowFun i).1 ⊆ (twoTriColFun j).1 then 1 else 0
/-- Computable vertical column-entrance level `![1, 0]` of `twoTriOneCritBifiltration`. -/
def twoTriColLevel : Fin 2 → Fin 2 := fun j ↦ twoTriCritWeight₁ (twoTriColFun j).1
@[simp] private lemma zmodTwoBoundaryMatrix_twoTri_eq :
    BMat (TT gtop) twoTriRowEquiv twoTriColEquiv = twoTriBdyMat := by
  ext i j; simp [twoTriRowEquiv, twoTriColEquiv, twoTriBdyMat]; split_ifs with h <;> simp [h]
@[simp] private lemma oneCritColLevel_twoTri_eq :
    oneCritColLevel isOneCritical_twoTriOneCritBifiltration twoTriColEquiv = twoTriColLevel := by
  ext j; simp [oneCritColLevel, twoTriColEquiv, twoTriColLevel]
private lemma reducePrefixCols_two {r : ℕ} (A : Matrix (Fin r) (Fin 2) (ZMod 2)) :
    reducePrefixCols A 2 =
      let res0 := reduceVecStep A 0 (colVec A 0); let M1 := A.updateCol 0 res0.1
      let res1 := reduceVecStep M1 1 (colVec M1 1)
      (M1.updateCol 1 res1.1, fun i ↦ if i = 1 then res1.2 else if i = 0 then res0.2 else []) := by
  rw [reducePrefixCols_succ_of_lt A (k := 1) (by decide),
    reducePrefixCols_succ_of_lt A (k := 0) (by decide), reducePrefixCols_zero]
  dsimp only
  refine Prod.ext rfl (funext fun i ↦ ?_)
  fin_cases i <;> rfl
private lemma twoTri_reduce_eval :
    colVec (bRed twoTriBdyMat twoTriColLevel 0) 1 = ![0, 0, 1, 1, 1] ∧
    colVec (bRed twoTriBdyMat twoTriColLevel 1) 0 = ![1, 1, 0, 0, 1] ∧
    colVec (bRed twoTriBdyMat twoTriColLevel 1) 1 = ![1, 1, 1, 1, 0] ∧
    reduceColTrace (insertBatch (bRed twoTriBdyMat twoTriColLevel 0)
      twoTriBdyMat twoTriColLevel 1) 1 = [0] := by
  have hR0 : bRed twoTriBdyMat twoTriColLevel 0 =
      .of fun i (j : Fin 2) ↦ if j = 0 then 0 else (![0, 0, 1, 1, 1] : Fin 5 → ZMod 2) i := by
    ext i j; rw [batchedReduced_zero, reduceCols_def, reducePrefixCols_two]; dsimp only
    rw [reduceVecStep_of_none (by decide)]; dsimp only; rw [reduceVecStep_of_none (by decide)]
    fin_cases i <;> fin_cases j <;> decide
  rw [hR0]; set B1 := insertBatch
    (.of fun i (j : Fin 2) ↦ if j = 0 then 0 else (![0, 0, 1, 1, 1] : Fin 5 → ZMod 2) i)
    twoTriBdyMat twoTriColLevel 1
  have h0 := reduceVecStep_of_none (R := B1) (k := 0) (cur := colVec B1 0) (by decide)
  set B10 := B1.updateCol 0 (colVec B1 0)
  have h1 : reduceVecStep B10 1 (colVec B10 1) = (colVec B10 0 + colVec B10 1, [0]) := by
    rw [reduceVecStep_of_some (i := 0) (by decide)]; dsimp only
    rw [reduceVecStep_of_none (by decide)]
  have hB12 : reducePrefixCols B1 2 =
      (B10.updateCol 1 (colVec B10 0 + colVec B10 1), fun i ↦ if i = 1 then [0] else []) := by
    rw [reducePrefixCols_two, h0]; dsimp only; rw [h1]
    exact Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp)
  have hb1 : bRed twoTriBdyMat twoTriColLevel 1 = B10.updateCol 1 (colVec B10 0 + colVec B10 1) :=
    by change bRed twoTriBdyMat twoTriColLevel (Fin.succ 0) = _; rw [batchedReduced_succ,
      Fin.castSucc_zero, Fin.succ_zero_eq_one, hR0, reduceCols_def, hB12]
  refine ⟨by ext i; fin_cases i <;> decide, by ext i; rw [hb1]; fin_cases i <;> decide,
    by ext i; rw [hb1]; fin_cases i <;> decide, by rw [reduceColTrace_def, hB12]; simp⟩
/-- Non-empty batched column-addition trace `[0]` when reducing column `1` at slice `1`. -/
theorem twoTriOneCritBifiltration_trace_eq : reduceColTrace (insertBatch
    (bRed twoTriBdyMat twoTriColLevel 0) twoTriBdyMat twoTriColLevel 1) 1 = [0] :=
  twoTri_reduce_eval.2.2.2
/-- End-to-end verification on `twoTriOneCritBifiltration`: exact slice persistence bars `(1, 2)`
at slice `0` and `(1, 1), (0, 2)` at slice `1`, plus nonzero on-the-fly Graphcode transition
coordinates on both trace (`i = 0`) and diagonal (`i = 1`) basis elements. -/
theorem twoTriOneCritBifiltration_bars_and_edges :
    let hB := isOneCritical_twoTriOneCritBifiltration
    let hRow := twoTriRowEquiv_monotone; let hCol := twoTriColEquiv_monotone
    let bdyMat := BMat (TT gtop) twoTriRowEquiv twoTriColEquiv; let colLevel := oneCritColLevel hB _
    ∃ (h10 : colVec (bRed bdyMat colLevel 0) 1 ≠ 0) (h01 : colVec (bRed bdyMat colLevel 1) 0 ≠ 0)
      (h11 : colVec (bRed bdyMat colLevel 1) 1 ≠ 0),
      let BB₀ := barcodeBasisOfBatchedReduced hB hRow hCol 0 hasTrivialTerminalHomology_twoTriSlice₀
      let BB₁ := barcodeBasisOfBatchedReduced hB hRow hCol 1 hasTrivialTerminalHomology_twoTriSlice₁
      cycleBar _ hasTrivialTerminalHomology_twoTriSlice₀ (BB₀.basis ⟨1, h10⟩) = (1, 2) ∧
      cycleBar _ hasTrivialTerminalHomology_twoTriSlice₁ (BB₁.basis ⟨0, h01⟩) = (1, 1) ∧
      cycleBar _ hasTrivialTerminalHomology_twoTriSlice₁ (BB₁.basis ⟨1, h11⟩) = (0, 2) ∧
      BB₁.basis.repr (zmodTwoCycleMap (oneCritSlice_step_le TT 0) 1 (BB₀.basis ⟨1, h10⟩))
        ⟨0, h01⟩ = 1 ∧
      BB₁.basis.repr (zmodTwoCycleMap (oneCritSlice_step_le TT 0) 1 (BB₀.basis ⟨1, h10⟩))
        ⟨1, h11⟩ = 1 := by
  intro hB hRow hCol bdyMat colLevel; rcases twoTri_reduce_eval with ⟨hc10, hc01, hc11, htr⟩
  have hbdy : bdyMat = twoTriBdyMat := zmodTwoBoundaryMatrix_twoTri_eq
  have hlvl : colLevel = twoTriColLevel := oneCritColLevel_twoTri_eq
  have h10 : colVec (bRed bdyMat colLevel 0) 1 ≠ 0 := by rw [hbdy, hlvl, hc10]; decide
  have h01 : colVec (bRed bdyMat colLevel 1) 0 ≠ 0 := by rw [hbdy, hlvl, hc01]; decide
  have h11 : colVec (bRed bdyMat colLevel 1) 1 ≠ 0 := by rw [hbdy, hlvl, hc11]; decide
  refine ⟨h10, h01, h11, ?_⟩; intro BB₀ BB₁
  have hbar (ℓ : Fin 2) (ht : TrivLast (oneCritHorizFiltration TT ℓ) 1) (j : Fin 2)
      (hj : colVec (bRed bdyMat colLevel ℓ) j ≠ 0) (i : Fin 5)
      (hp : colPivot (colVec (bRed bdyMat colLevel ℓ) j) = some i) :
      cycleBar _ ht ((barcodeBasisOfBatchedReduced hB hRow hCol ℓ ht).basis ⟨j, hj⟩) =
        (twoTriCritWeight₂ (twoTriRowFun i).1, twoTriCritWeight₂ (twoTriColFun j).1) := by
    rw [barcodeBasisOfBatchedReduced_basis_apply]
    refine Prod.ext ((cycleBirthIndex_batchedSliceCycle hB hRow twoTriColEquiv ℓ hp).trans ?_)
      ((cycleDeathIndex_batchedSliceCycle hB twoTriRowEquiv hCol ℓ ht hj).trans ?_) <;>
      (dsimp only [hB]; simp [twoTriRowEquiv, twoTriColEquiv])
  refine ⟨(hbar 0 _ 1 h10 4 (by rw [hbdy, hlvl, hc10]; decide)).trans (by decide),
    (hbar 1 _ 0 h01 4 (by rw [hbdy, hlvl, hc01]; decide)).trans (by decide),
    (hbar 1 _ 1 h11 3 (by rw [hbdy, hlvl, hc11]; decide)).trans (by decide),
    (batchedReduced_cycleMap_repr_iff hB hRow hCol (0 : Fin 1) _ _ ⟨1, h10⟩ ⟨0, h01⟩).mpr (Or.inl <|
      by change (0 : Fin 2) ∈ reduceColTrace (insertBatch (bRed bdyMat colLevel 0) bdyMat colLevel
           1) 1; rw [hbdy, hlvl, htr]; simp),
    (batchedReduced_cycleMap_repr_iff hB hRow hCol (0 : Fin 1) _ _ ⟨1, h10⟩ ⟨1, h11⟩).mpr
      (Or.inr rfl)⟩
end OneCriticalWitness
end Papers.arxiv_2405_14302
