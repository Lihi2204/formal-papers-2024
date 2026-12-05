module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Fernanda M.
   Vasconcellos, "Li-Yorke Chaotic Weighted Composition Operators", arXiv:2407.19091,
   https://arxiv.org/abs/2407.19091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Chaos.LiYorke
public import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
public import PaperLib.Analysis.SequenceSpace.FrechetShift
public import PaperLib.Analysis.SequenceSpace.UnilateralShift.Basic
public import PaperLib.Analysis.SequenceSpace.ShiftHypercyclicity
public import PaperLib.Analysis.SequenceSpace.WeightedLp

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Li--Yorke Chaos for Weighted Shifts on Fr\'echet Sequence Spaces

Formalization of Section 4 (before K\"othe sequence spaces) of Bernardes and Vasconcellos,
"Li-Yorke Chaotic Weighted Composition Operators" (`arXiv:2407.19091`), establishing:

- Paper-indexed unilateral and bilateral weighted backward shifts (`paperUniShift`, `paperBiShift`)
  together with coordinate and basis-iterate formulas.
- The Li--Yorke trichotomy on Fr\'echet spaces (`trichotomy_exclusive`, `trichotomy_disj`),
  together with Parts (A) and (B) (`isLiYorkeChaotic_of_not_isClosed_nullOrbitSet`,
  `isDenselyLiYorkeChaotic_of_dense_not_isClosed_nullOrbitSet`) and the remark on generically
  Li--Yorke chaotic operators (`isClosed_nullOrbitSet_of_isGenericallyLiYorkeChaotic`).
- Dichotomy and characterization of Li--Yorke chaos for unilateral weighted backward shifts
  (`uwbs`, `uwbs_isLiYorkeChaotic_iff`) and concrete realizations on `C₀(ℕ, 𝕜)`, `ℓ^p(ℕ, 𝕜)`,
  and `ℕ → 𝕜`.
- Dichotomy and characterization of Li--Yorke chaos for bilateral weighted backward shifts
  (`bwbs`, `bwbsThm`) with concrete realizations on `C₀(ℤ, 𝕜)`, `ℓ^p(ℤ, 𝕜)`, and `ℤ → 𝕜`,
  including the `ℓ²(ℤ, 𝕜)` counterexample (`unweighted_l2_neither`).
- A bilateral unweighted shift on a weighted `ℓ^p(ℤ, ν)` space (`1 ≤ p < ∞`) that is densely
  Li--Yorke chaotic yet not hypercyclic (`weightedLp_liYorke_not_hypercyclic`).
-/

public section

namespace Papers.arxiv_2407_19091

open Filter Set Topology Dynamics SequenceSpace
open scoped BigOperators ENNReal NNReal ZeroAtInfty

section ShiftWrappers

/-- Adapts a 0-based unilateral shift weight `w : ℕ → 𝕜` (`B_w(x)_j = w_j x_{j+1}`) to the
shifted indexing `w' (j + 1) = w j` of `uniBackwardShiftCLM`. -/
def shiftWeightNat {𝕜 : Type*} [One 𝕜] (w : ℕ → 𝕜) : ℕ → 𝕜
  | 0 => 1
  | n + 1 => w n

/-- Value at `0` for `shiftWeightNat`. -/
@[simp] theorem shiftWeightNat_zero {𝕜 : Type*} [One 𝕜] (w : ℕ → 𝕜) :
    shiftWeightNat w 0 = 1 := by rfl

/-- Coordinate shift identity `shiftWeightNat w (n + 1) = w n`. -/
@[simp] theorem shiftWeightNat_succ {𝕜 : Type*} [One 𝕜] (w : ℕ → 𝕜) (n : ℕ) :
    shiftWeightNat w (n + 1) = w n := by rfl

section
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [IsFrechetSequenceSpace 𝕜 ℕ X]

/-- Paper-indexed unilateral weighted backward shift `(B_w x)_j = w j * x (j + 1)`. -/
noncomputable def paperUniShift (w : ℕ → 𝕜)
    (hw : IsUniBackwardInv 𝕜 X (shiftWeightNat w)) : X →L[𝕜] X :=
  uniBackwardShiftCLM (shiftWeightNat w) hw

/-- Definitional equality for `paperUniShift`. -/
theorem paperUniShift_def (w : ℕ → 𝕜)
    (hw : IsUniBackwardInv 𝕜 X (shiftWeightNat w)) :
    paperUniShift w hw = uniBackwardShiftCLM (shiftWeightNat w) hw := by rfl

/-- Coordinate action of `paperUniShift`: `(B_w x)_j = w j * x (j + 1)`. -/
@[simp] theorem seqCoord_paperUniShift (w : ℕ → 𝕜)
    (hw : IsUniBackwardInv 𝕜 X (shiftWeightNat w)) (x : X) (j : ℕ) :
    seqCoord 𝕜 ℕ j (paperUniShift w hw x) = w j * seqCoord 𝕜 ℕ (j + 1) x := by
  rw [paperUniShift_def, coord_uniBackwardShiftCLM, shiftWeightNat_succ]

/-- Iterate coordinate action of `paperUniShift`. -/
theorem seqCoord_paperUniShift_pow (w : ℕ → 𝕜)
    (hw : IsUniBackwardInv 𝕜 X (shiftWeightNat w)) (n : ℕ) (x : X) (j : ℕ) :
    seqCoord 𝕜 ℕ j (((paperUniShift w hw) ^ n) x) =
      (∏ i ∈ Finset.range n, w (j + i)) * seqCoord 𝕜 ℕ (j + n) x := by
  rw [paperUniShift_def, coord_uniBackwardShiftCLM_pow]
  exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ shiftWeightNat_succ w (j + i))

/-- Action of `(paperUniShift w hw) ^ n` on the canonical unilateral basis vector `e_j`. -/
theorem paperUniShift_pow_e [HasCanonicalBasisNat 𝕜 X] (w : ℕ → 𝕜)
    (hw : IsUniBackwardInv 𝕜 X (shiftWeightNat w)) (n j : ℕ) :
    ((paperUniShift w hw) ^ n) (HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := X) j) =
      if n ≤ j then (∏ i ∈ Finset.range n, w (j - n + i)) •
        HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := X) (j - n) else 0 := by
  rw [paperUniShift_def, uniBackwardShiftCLM_pow_e]
  split_ifs with h
  · exact congrArg (· • _) (Finset.prod_congr rfl fun i _ ↦ shiftWeightNat_succ w _)
  · rfl

end

/-- Adapts a bilateral shift weight `w : ℤ → 𝕜` (`B_w(x)_j = w_j x_{j+1}`) to the shifted
indexing `w' (j + 1) = w j` of `biBackwardShiftCLM`. -/
def shiftWeightInt {𝕜 : Type*} (w : ℤ → 𝕜) (j : ℤ) : 𝕜 := w (j - 1)

/-- Definitional equality for `shiftWeightInt`. -/
theorem shiftWeightInt_def {𝕜 : Type*} (w : ℤ → 𝕜) :
    shiftWeightInt w = fun j ↦ w (j - 1) := by rfl

/-- Evaluation formula for `shiftWeightInt`. -/
@[simp] theorem shiftWeightInt_apply {𝕜 : Type*} (w : ℤ → 𝕜) (j : ℤ) :
    shiftWeightInt w j = w (j - 1) := by rfl

section
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [IsFrechetSequenceSpace 𝕜 ℤ X]

/-- Paper-indexed bilateral weighted backward shift `(B_w x)_j = w j * x (j + 1)`. -/
noncomputable def paperBiShift (w : ℤ → 𝕜)
    (hw : IsBiBackwardInv 𝕜 X (shiftWeightInt w)) : X →L[𝕜] X :=
  biBackwardShiftCLM (shiftWeightInt w) hw

/-- Definitional equality for `paperBiShift`. -/
theorem paperBiShift_def (w : ℤ → 𝕜)
    (hw : IsBiBackwardInv 𝕜 X (shiftWeightInt w)) :
    paperBiShift w hw = biBackwardShiftCLM (shiftWeightInt w) hw := by rfl

/-- Coordinate action of `paperBiShift`: `(B_w x)_j = w j * x (j + 1)`. -/
@[simp] theorem seqCoord_paperBiShift (w : ℤ → 𝕜)
    (hw : IsBiBackwardInv 𝕜 X (shiftWeightInt w)) (x : X) (j : ℤ) :
    seqCoord 𝕜 ℤ j (paperBiShift w hw x) = w j * seqCoord 𝕜 ℤ (j + 1) x := by
  rw [paperBiShift_def, coord_biBackwardShiftCLM, shiftWeightInt_apply, add_sub_cancel_right]

/-- Iterate coordinate action of `paperBiShift`. -/
theorem seqCoord_paperBiShift_pow (w : ℤ → 𝕜)
    (hw : IsBiBackwardInv 𝕜 X (shiftWeightInt w)) (n : ℕ) (x : X) (j : ℤ) :
    seqCoord 𝕜 ℤ j (((paperBiShift w hw) ^ n) x) =
      (∏ i ∈ Finset.range n, w (j + (i : ℤ))) * seqCoord 𝕜 ℤ (j + (n : ℤ)) x := by
  rw [paperBiShift_def, coord_biBackwardShiftCLM_pow]
  exact congrArg (· * _)
    (Finset.prod_congr rfl fun i _ ↦ by rw [shiftWeightInt_apply, add_sub_cancel_right])

/-- Action of `(paperBiShift w hw) ^ n` on the canonical bilateral basis vector `e_j`. -/
theorem paperBiShift_pow_e [HasBilateralBasisInt 𝕜 X] (w : ℤ → 𝕜)
    (hw : IsBiBackwardInv 𝕜 X (shiftWeightInt w)) (n : ℕ) (j : ℤ) :
    ((paperBiShift w hw) ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) j) =
      (∏ i ∈ Finset.range n, w (j - (n : ℤ) + (i : ℤ))) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (j - (n : ℤ)) := by
  rw [paperBiShift_def, biBackwardShiftCLM_pow_e]
  exact congrArg (· • _)
    (Finset.prod_congr rfl fun i _ ↦ by rw [shiftWeightInt_apply, add_sub_cancel_right])

end

end ShiftWrappers

section Trichotomy

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [hX : IsFrechetSpace 𝕜 X]

/-- Mutual exclusivity of the three alternatives in the Fr\'echet Li--Yorke trichotomy. -/
theorem trichotomy_exclusive (T : X →L[𝕜] X) :
    ¬ (({x : X | IsIrregularVector T x} ∈ residual X) ∧
        (∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0))) ∧
    ¬ (({x : X | IsIrregularVector T x} ∈ residual X) ∧ ¬ Dense (nullOrbitSet T)) ∧
    ¬ ((∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0)) ∧
        ¬ Dense (nullOrbitSet T)) := by
  have := hX.isUniformAddGroup; have := hX.t2Space; have := hX.firstCountableTopology
  have := hX.baireSpace; have : Nonempty X := ⟨0⟩
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨ha, hc⟩ ↦ ?_, fun ⟨hb, hc⟩ ↦ ?_⟩
  · obtain ⟨x, (hx : IsIrregularVector T x)⟩ := (dense_of_mem_residual ha).nonempty
    exact hx.isSemiIrregularVector.2 (hb x)
  · exact hc ((dense_of_mem_residual ha).mono
      (fun _ hx ↦ hx.1 : {x : X | IsIrregularVector T x} ⊆ nullOrbitSet T))
  · exact hc (Set.eq_univ_of_forall (fun x ↦ mem_nullOrbitSet_of_tendsto_zero (hb x)) ▸ dense_univ)

/-- **Li--Yorke Trichotomy on Fr\'echet spaces**: for any continuous linear operator `T` on a
Fr\'echet space `X`, either (a) `T` has a residual set of irregular vectors, or (b) `T^n x → 0`
for every `x : X`, or (c) `NS(T)` is not dense in `X`. -/
theorem trichotomy_disj (T : X →L[𝕜] X) :
    ({x : X | IsIrregularVector T x} ∈ residual X) ∨
      (∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0)) ∨
      ¬ Dense (nullOrbitSet T) := by
  have := hX.isUniformAddGroup; have := hX.t2Space; have := hX.firstCountableTopology
  have := hX.baireSpace; have : Uncountable 𝕜 := uncountable_of_rcLike 𝕜
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  by_cases hdense : Dense (nullOrbitSet T)
  · by_cases hirr : ∃ y : X, IsIrregularVector T y
    · exact Or.inl (residual_isIrregularVector_of_exists hdense hirr)
    · refine Or.inr (Or.inl fun x ↦ ?_)
      have hno_semi : ¬ ∃ y : X, IsSemiIrregularVector T y := fun hs ↦
        hirr ((isLiYorkeChaotic_iff_exists_isIrregularVector T).mp
          ((isLiYorkeChaotic_iff_exists_isSemiIrregularVector T).mpr hs))
      have hNS_eq : nullOrbitSet T = {z : X | Tendsto (fun n : ℕ ↦ (T ^ n) z) atTop (nhds 0)} :=
        Set.ext fun z ↦ ⟨fun hz ↦ by_contra fun hnot ↦ hno_semi ⟨z, hz, hnot⟩,
          mem_nullOrbitSet_of_tendsto_zero⟩
      let f : X ≃ₜ X := Homeomorph.addLeft x
      have hres : nullOrbitSet T ∈ residual X := residual_nullOrbitSet hdense
      have hf_res : f ⁻¹' nullOrbitSet T ∈ residual X := by
        have heq : f.symm '' (nullOrbitSet T)ᶜ = (f ⁻¹' nullOrbitSet T)ᶜ := by
          ext z; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage]
          exact ⟨fun ⟨w, hw, hwz⟩ hm ↦ hw (by simpa [← hwz] using hm),
            fun hz ↦ ⟨f z, hz, f.symm_apply_apply z⟩⟩
        have hm := heq ▸ f.symm.isInducing.isMeagre_image (by rwa [IsMeagre, compl_compl])
        rwa [IsMeagre, compl_compl] at hm
      have : Nonempty X := ⟨0⟩
      obtain ⟨y, hy1, hy2⟩ := (dense_of_mem_residual (Filter.inter_mem hres hf_res)).nonempty
      rw [show (fun n : ℕ ↦ (T ^ n) x) = fun n ↦ (T ^ n) (x + y) - (T ^ n) y from
        funext fun n ↦ by rw [map_add, add_sub_cancel_right]]
      have hy2' : Tendsto (fun n : ℕ ↦ (T ^ n) (x + y)) atTop (nhds 0) := by
        rw [Set.mem_preimage, hNS_eq] at hy2; exact hy2
      have hy1' : Tendsto (fun n : ℕ ↦ (T ^ n) y) atTop (nhds 0) := by
        rw [hNS_eq] at hy1; exact hy1
      simpa only [sub_zero] using hy2'.sub hy1'
  · exact Or.inr (Or.inr hdense)

/-- **Trichotomy Part (A)**: if `NS(T)` is not closed in `X`, then `T` is Li--Yorke chaotic. -/
theorem isLiYorkeChaotic_of_not_isClosed_nullOrbitSet (T : X →L[𝕜] X)
    (hclosed : ¬ IsClosed (nullOrbitSet T)) : IsLiYorkeChaotic T := by
  have := hX.isUniformAddGroup; have := hX.t2Space; have := hX.firstCountableTopology
  have : Uncountable 𝕜 := uncountable_of_rcLike 𝕜
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  by_contra hnot
  have hno_semi : ¬ ∃ x : X, IsSemiIrregularVector T x :=
    fun hs ↦ hnot ((isLiYorkeChaotic_iff_exists_isSemiIrregularVector T).mpr hs)
  let M : Submodule 𝕜 X :=
    { carrier := {x : X | Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0)}
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ by simpa [map_add] using hx.add hy
      smul_mem' := fun c _ hx ↦ by simpa [map_smul] using hx.const_smul c }
  have hNS_eq : nullOrbitSet T = (M : Set X) :=
    Set.ext fun x ↦ ⟨fun hx ↦ by_contra fun hnx ↦ hno_semi ⟨x, hx, hnx⟩,
      mem_nullOrbitSet_of_tendsto_zero⟩
  let Y : Submodule 𝕜 X := M.topologicalClosure
  have hY_closed : IsClosed (Y : Set X) := M.isClosed_topologicalClosure
  have hT_inv : ∀ y ∈ Y, T y ∈ Y := (hY_closed.preimage T.continuous).closure_subset_iff.mpr
    fun z (hz : Tendsto (fun n : ℕ ↦ (T ^ n) z) atTop (nhds 0)) ↦ M.le_topologicalClosure <|
      show Tendsto (fun n : ℕ ↦ (T ^ n) (T z)) atTop (nhds 0) from by
        simpa [Function.comp_def, pow_succ, mul_apply_eq_comp] using
          hz.comp (tendsto_add_atTop_nat 1)
  let S : Y →L[𝕜] Y :=
    { toFun := fun y ↦ ⟨T y.1, hT_inv y.1 y.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add T a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul T c a.1)
      cont := IsInducing.subtypeVal.continuous_iff.mpr (T.continuous.comp continuous_subtype_val) }
  have hS_pow (n : ℕ) (y : Y) : ((S ^ n) y : X) = (T ^ n) (y : X) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congrArg T ih
  have : IsFrechetSpace 𝕜 Y := hX.submodule_of_isClosed hY_closed
  have hS_dense : Dense (nullOrbitSet S) := by
    have hM_sub : (fun y : Y ↦ (y : X)) ⁻¹' (M : Set X) ⊆ nullOrbitSet S := fun y hy ↦
      mem_nullOrbitSet_of_tendsto_zero (IsInducing.subtypeVal.tendsto_nhds_iff.mpr (by
        have hy' : Tendsto (fun n : ℕ ↦ (T ^ n) (y : X)) atTop (nhds 0) := hy
        simpa only [Function.comp_def, hS_pow, Submodule.coe_zero] using hy'))
    refine Dense.mono hM_sub ?_; rw [dense_iff_closure_eq]; ext ⟨y, hy⟩
    simp only [Set.mem_univ, iff_true, mem_closure_iff_nhds]; intro V hV
    rw [IsInducing.subtypeVal.nhds_eq_comap] at hV
    obtain ⟨W, hW_nhds, hWV⟩ := Filter.mem_comap.mp hV
    obtain ⟨z, hzW, hzM⟩ := mem_closure_iff_nhds.mp (hy : y ∈ closure (M : Set X)) W hW_nhds
    exact ⟨⟨z, M.le_topologicalClosure hzM⟩, hWV hzW, hzM⟩
  rcases trichotomy_disj S with ha | hb | hc
  · have : BaireSpace Y := IsFrechetSpace.baireSpace (𝕜 := 𝕜) (E := Y); have : Nonempty Y := ⟨0⟩
    obtain ⟨y, hy⟩ := (dense_of_mem_residual ha).nonempty
    obtain ⟨⟨φ, hφ, hφ_lim⟩, hnot_lim⟩ := hy.isSemiIrregularVector
    exact hno_semi ⟨y.1, ⟨φ, hφ, by
      simpa only [Function.comp_def, hS_pow, Submodule.coe_zero] using
        (continuous_subtype_val.tendsto 0).comp hφ_lim⟩,
      fun hlim ↦ hnot_lim <| IsInducing.subtypeVal.tendsto_nhds_iff.mpr <| by
        simpa only [Function.comp_def, hS_pow, Submodule.coe_zero] using hlim⟩
  · apply hclosed
    have hMY : (M : Set X) = (Y : Set X) := Set.ext fun x ↦ ⟨fun hx ↦ M.le_topologicalClosure hx,
      fun hx ↦ show Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0) from by
        simpa only [Function.comp_def, Submodule.coe_zero, hS_pow] using
          (continuous_subtype_val.tendsto 0).comp (hb ⟨x, hx⟩)⟩
    rw [hNS_eq, hMY]; exact hY_closed
  · exact hc hS_dense

/-- **Trichotomy Part (B)**: if `X` is separable and `NS(T)` is dense and not closed in `X`,
then `T` is densely Li--Yorke chaotic. -/
theorem isDenselyLiYorkeChaotic_of_dense_not_isClosed_nullOrbitSet
    [TopologicalSpace.SeparableSpace X] (T : X →L[𝕜] X)
    (hdense : Dense (nullOrbitSet T)) (hclosed : ¬ IsClosed (nullOrbitSet T)) :
    IsDenselyLiYorkeChaotic T := by
  have : Uncountable 𝕜 := uncountable_of_rcLike 𝕜
  exact IsDenselyLiYorkeChaotic.of_dense_nullOrbitSet_of_exists_isIrregularVector hdense
    ((isLiYorkeChaotic_iff_exists_isIrregularVector T).mp
      (isLiYorkeChaotic_of_not_isClosed_nullOrbitSet T hclosed))

/-- Remark: for every generically Li--Yorke chaotic operator `T` on a Fr\'echet space `X`,
`NS(T) = X` (hence `NS(T)` is closed and dense), showing that the converses of Parts (A) and (B)
fail in general. -/
theorem isClosed_nullOrbitSet_of_isGenericallyLiYorkeChaotic (T : X →L[𝕜] X)
    (hgen : IsGenericallyLiYorkeChaotic T) :
    nullOrbitSet T = Set.univ ∧ IsClosed (nullOrbitSet T) ∧ Dense (nullOrbitSet T) := by
  have := hX.t2Space; have := hX.firstCountableTopology
  have := hX.isUniformAddGroup; have := hX.baireSpace
  exact ⟨hgen.nullOrbitSet_eq_univ, hgen.nullOrbitSet_eq_univ ▸ isClosed_univ,
    hgen.nullOrbitSet_eq_univ ▸ dense_univ⟩

end Trichotomy

section BasisSeparability

private lemma separableSpace_of_dense_range {𝕜 J X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] [Countable J]
    (v : J → X) (hv : Dense (Submodule.span 𝕜 (Set.range v) : Set X)) :
    TopologicalSpace.SeparableSpace X := by
  have : TopologicalSpace.SeparableSpace 𝕜 := by
    let φ : ℝ × ℝ → 𝕜 := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
    rw [← TopologicalSpace.isSeparable_univ_iff, ← show Set.range φ = Set.univ from
      Set.eq_univ_of_forall fun z ↦ ⟨(RCLike.re z, RCLike.im z), RCLike.re_add_im z⟩]
    exact TopologicalSpace.isSeparable_range ((RCLike.continuous_ofReal.comp continuous_fst).add
      ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const))
  set S : Set X := ⋃ j : J, Set.range fun c : 𝕜 ↦ c • v j
  have hS : TopologicalSpace.IsSeparable S :=
    .iUnion fun j ↦ TopologicalSpace.isSeparable_range (continuous_id.smul continuous_const)
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hsmul (c : 𝕜) {y : X} (hy : y ∈ (Submodule.span ℕ S : Set X)) :
      c • y ∈ (Submodule.span ℕ S : Set X) := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simpa [smul_add] using Submodule.add_mem _ ha hb)
      (fun k a _ ha ↦ by simpa [smul_comm c k a] using Submodule.smul_mem _ k ha) hy
    rintro z hz; obtain ⟨j, a, rfl⟩ := Set.mem_iUnion.mp hz
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, c * a, mul_smul c a (v j)⟩)
  refine (hS.span (R := ℕ)).closure.mono fun x _ ↦ closure_mono (fun y hy ↦ ?_) (hv x)
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb) (fun c _ _ hz ↦ hsmul c hz) hy
  rintro z ⟨j, rfl⟩; exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, 1, one_smul 𝕜 (v j)⟩)

private lemma separableSpace_of_hasCanonicalBasisNat (𝕜 X : Type*) [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hFS : IsFrechetSequenceSpace 𝕜 ℕ X]
    [HasCanonicalBasisNat 𝕜 X] : TopologicalSpace.SeparableSpace X := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  exact separableSpace_of_dense_range (HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := X)) fun x ↦
    mem_closure_of_tendsto (HasCanonicalBasisNat.tendsto_partialSum (𝕜 := 𝕜) x)
      (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

private lemma separableSpace_of_hasBilateralBasisInt (𝕜 X : Type*) [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hFS : IsFrechetSequenceSpace 𝕜 ℤ X]
    [HasBilateralBasisInt 𝕜 X] : TopologicalSpace.SeparableSpace X := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  exact separableSpace_of_dense_range (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X))
    (HasBilateralBasisInt.dense_span_e (𝕜 := 𝕜) (E := X))

end BasisSeparability

section PiInstances

/-- Canonical `IsFrechetSequenceSpace` structure on the product space `J → 𝕜` for countable `J`. -/
scoped instance instIsFrechetSequenceSpacePi (𝕜 J : Type*) [RCLike 𝕜] [Countable J] :
    IsFrechetSequenceSpace 𝕜 J (J → 𝕜) where
  toIsFrechetSpace := let _ : IsFrechetSpace 𝕜 𝕜 := IsFrechetSpace.of_normed; IsFrechetSpace.pi
  coord j := ContinuousLinearMap.proj j
  coord_injective _ _ h := funext fun j ↦ congrFun h j

/-- Coordinate evaluation on `J → 𝕜` is function application. -/
@[simp] theorem seqCoord_pi_apply {𝕜 J : Type*} [RCLike 𝕜] [Countable J] (j : J)
    (x : J → 𝕜) : seqCoord 𝕜 J j x = x j := by rfl

/-- Canonical `HasCanonicalBasisNat` structure on `ℕ → 𝕜`. -/
scoped instance instHasCanonicalBasisNatPi (𝕜 : Type*) [RCLike 𝕜] :
    HasCanonicalBasisNat 𝕜 (ℕ → 𝕜) where
  e j := Pi.single (M := fun _ : ℕ ↦ 𝕜) j (1 : 𝕜)
  coord_e i j := by rw [seqCoord_pi_apply, Pi.single_apply]
  tendsto_partialSum x := tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨i + 1, fun n hn ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, seqCoord_pi_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i < n) h).symm⟩)

/-- Canonical basis vector evaluation on `ℕ → 𝕜`. -/
@[simp] theorem e_pi_nat_apply {𝕜 : Type*} [RCLike 𝕜] (j i : ℕ) :
    HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := ℕ → 𝕜) j i =
      Pi.single (M := fun _ : ℕ ↦ 𝕜) j (1 : 𝕜) i := by rfl

/-- Canonical `HasBilateralBasisInt` structure on `ℤ → 𝕜`. -/
scoped instance instHasBilateralBasisIntPi (𝕜 : Type*) [RCLike 𝕜] :
    HasBilateralBasisInt 𝕜 (ℤ → 𝕜) where
  e j := Pi.single (M := fun _ : ℤ ↦ 𝕜) j (1 : 𝕜)
  coord_e i j := by rw [seqCoord_pi_apply, Pi.single_apply]
  tendsto_partialSum x := tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr'
    (eventually_prod_iff.mpr ⟨fun m : ℕ ↦ -(m : ℤ) ≤ i,
      eventually_atTop.mpr ⟨(-i).toNat, fun m hm ↦ by omega⟩, fun n : ℕ ↦ i ≤ (n : ℤ),
      eventually_atTop.mpr ⟨i.toNat, fun n hn ↦ by omega⟩, fun {_} hm {_} hn ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, seqCoord_pi_apply, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_Icc]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hn⟩ h).symm⟩)

/-- Canonical bilateral basis vector evaluation on `ℤ → 𝕜`. -/
@[simp] theorem e_pi_int_apply {𝕜 : Type*} [RCLike 𝕜] (j i : ℤ) :
    HasBilateralBasisInt.e (𝕜 := 𝕜) (E := ℤ → 𝕜) j i =
      Pi.single (M := fun _ : ℤ ↦ 𝕜) j (1 : 𝕜) i := by rfl

end PiInstances

section UWBS

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [hFS : IsFrechetSequenceSpace 𝕜 ℕ X] [HasCanonicalBasisNat 𝕜 X]

private lemma dense_nullOrbitSet_paperUniShift (w : ℕ → 𝕜)
    (hmem : IsUniBackwardInv 𝕜 X (shiftWeightNat w)) :
    Dense (nullOrbitSet (paperUniShift w hmem)) := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  let B := paperUniShift w hmem
  have he_null (j : ℕ) : (B ^ (j + 1)) (HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := X) j) = 0 := by
    rw [paperUniShift_pow_e, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hspan_sub :
      (Submodule.span 𝕜 (Set.range (HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := X))) : Set X) ⊆
        nullOrbitSet B := fun x hx ↦ mem_nullOrbitSet_of_tendsto_zero <| by
    refine Submodule.span_induction ?_ (by simp only [map_zero, tendsto_const_nhds])
      (fun a b _ _ ha hb ↦ by simpa only [map_add, add_zero] using ha.add hb)
      (fun c a _ ha ↦ by simpa only [map_smul, smul_zero] using ha.const_smul c) hx
    rintro _ ⟨j, rfl⟩; refine tendsto_atTop_of_eventually_const (i₀ := j + 1) fun n hn ↦ ?_
    rw [show n = (n - (j + 1)) + (j + 1) by omega, pow_add, mul_apply_eq_comp, he_null, map_zero]
  exact Dense.mono hspan_sub fun x ↦ mem_closure_of_tendsto
    (HasCanonicalBasisNat.tendsto_partialSum (𝕜 := 𝕜) x)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))

/-- Corollary `UWBS`: every continuous unilateral weighted backward shift `B_w` on a Fr\'echet
sequence space with canonical basis `(e_n)_{n ∈ ℕ}` is either densely Li--Yorke chaotic or
satisfies `B_w^n x → 0` for all `x ∈ X`. -/
theorem uwbs (w : ℕ → 𝕜) (_hw : ∀ n : ℕ, w n ≠ 0)
    (hmem : IsUniBackwardInv 𝕜 X (shiftWeightNat w)) :
    IsDenselyLiYorkeChaotic (paperUniShift w hmem) ∨
      ∀ x : X, Tendsto (fun n : ℕ ↦ ((paperUniShift w hmem) ^ n) x) atTop (nhds 0) := by
  let _ : IsFrechetSpace 𝕜 X := hFS.toIsFrechetSpace
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_hasCanonicalBasisNat 𝕜 X
  rcases trichotomy_disj (paperUniShift w hmem) with ha | hb | hc
  · exact Or.inl (IsDenselyLiYorkeChaotic.of_residual_isIrregularVector ha)
  · exact Or.inr hb
  · exact absurd (dense_nullOrbitSet_paperUniShift w hmem) hc

/-- Characterization of Li--Yorke chaos for unilateral weighted backward shifts: `B_w` is
Li--Yorke chaotic iff some vector `x ∈ X` fails `B_w^n x → 0`. -/
theorem uwbs_isLiYorkeChaotic_iff (w : ℕ → 𝕜) (hw : ∀ n : ℕ, w n ≠ 0)
    (hmem : IsUniBackwardInv 𝕜 X (shiftWeightNat w)) :
    IsLiYorkeChaotic (paperUniShift w hmem) ↔
      ∃ x : X, ¬ Tendsto (fun n : ℕ ↦ ((paperUniShift w hmem) ^ n) x) atTop (nhds 0) := by
  let _ : IsFrechetSpace 𝕜 X := hFS.toIsFrechetSpace
  have := hFS.toIsFrechetSpace.isUniformAddGroup; have := hFS.toIsFrechetSpace.t2Space
  have := hFS.toIsFrechetSpace.firstCountableTopology
  have : Uncountable 𝕜 := uncountable_of_rcLike 𝕜
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  refine ⟨fun hc ↦ let ⟨x, hx⟩ :=
      (isLiYorkeChaotic_iff_exists_isSemiIrregularVector _).mp hc; ⟨x, hx.2⟩,
    fun ⟨x, hx⟩ ↦ (uwbs w hw hmem).elim (fun hd ↦ hd.isLiYorkeChaotic) fun h0 ↦ absurd (h0 x) hx⟩

/-- Equivalence of Li--Yorke chaos and dense Li--Yorke chaos for `paperUniShift`. -/
theorem uwbs_isDenselyLiYorkeChaotic_iff (w : ℕ → 𝕜) (hw : ∀ n : ℕ, w n ≠ 0)
    (hmem : IsUniBackwardInv 𝕜 X (shiftWeightNat w)) :
    IsDenselyLiYorkeChaotic (paperUniShift w hmem) ↔
      ∃ x : X, ¬ Tendsto (fun n : ℕ ↦ ((paperUniShift w hmem) ^ n) x) atTop (nhds 0) :=
  ⟨fun hd ↦ (uwbs_isLiYorkeChaotic_iff w hw hmem).mp hd.isLiYorkeChaotic,
    fun ⟨x, hx⟩ ↦ (uwbs w hw hmem).elim id fun h0 ↦ absurd (h0 x) hx⟩

end UWBS

section UWBSExamples

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Backward-shift invariance of `C₀(ℕ, 𝕜)` for the unit weight. -/
theorem isUniBackwardInv_c0_one :
    IsUniBackwardInv 𝕜 C₀(ℕ, 𝕜) (shiftWeightNat (fun _ : ℕ ↦ (1 : 𝕜))) := by
  rw [show shiftWeightNat (fun _ : ℕ ↦ (1 : 𝕜)) = fun _ ↦ ((1 : ℝ) : 𝕜) from
    funext fun n ↦ by cases n <;> simp]
  exact isUniBackwardInv_c0 (𝕜 := 𝕜) (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩

/-- For the unweighted unilateral backward shift on `C₀(ℕ, 𝕜)`, all orbits converge to `0` and
the shift is not Li--Yorke chaotic. -/
theorem unweighted_uwbs_c0_not_liYorke :
    let B := paperUniShift (𝕜 := 𝕜) (X := C₀(ℕ, 𝕜)) (fun _ ↦ 1) (isUniBackwardInv_c0_one 𝕜)
    (∀ x : C₀(ℕ, 𝕜), Tendsto (fun n : ℕ ↦ (B ^ n) x) atTop (nhds 0)) ∧ ¬ IsLiYorkeChaotic B := by
  intro B
  have hlim : ∀ x : C₀(ℕ, 𝕜), Tendsto (fun n : ℕ ↦ (B ^ n) x) atTop (nhds 0) := fun x ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (Nat.cofinite_eq_atTop ▸ ZeroAtInftyContinuousMap.tendsto_cofinite x) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨j, hj⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm ((B ^ n) x)
    have hc := seqCoord_paperUniShift_pow (𝕜 := 𝕜) (X := C₀(ℕ, 𝕜))
      (fun _ ↦ 1) (isUniBackwardInv_c0_one 𝕜) n x j
    simpa [B, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← hj,
      show ((B ^ n) x) j = x (j + n) by simpa [B] using hc] using hN (j + n) (by omega)
  exact ⟨hlim, fun hc ↦ let ⟨x, hx⟩ := (uwbs_isLiYorkeChaotic_iff (𝕜 := 𝕜) (X := C₀(ℕ, 𝕜))
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (isUniBackwardInv_c0_one 𝕜)).mp hc; hx (hlim x)⟩

/-- Backward-shift invariance of `ℓ^p(ℕ, 𝕜)` for the unit weight. -/
theorem isUniBackwardInv_lp_one (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsUniBackwardInv 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) (shiftWeightNat (fun _ : ℕ ↦ (1 : 𝕜))) := by
  rw [show shiftWeightNat (fun _ : ℕ ↦ (1 : 𝕜)) = fun _ ↦ ((1 : ℝ) : 𝕜) from
    funext fun n ↦ by cases n <;> simp]
  exact isUniBackwardInv_lp (𝕜 := 𝕜) (p := p) (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩

/-- For the unweighted unilateral backward shift on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), all orbits
converge to `0` and the shift is not Li--Yorke chaotic. -/
theorem unweighted_uwbs_lp_not_liYorke (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    let B := paperUniShift (𝕜 := 𝕜) (X := lp (fun _ : ℕ ↦ 𝕜) p)
      (fun _ ↦ 1) (isUniBackwardInv_lp_one 𝕜 p)
    (∀ x : lp (fun _ : ℕ ↦ 𝕜) p, Tendsto (fun n : ℕ ↦ (B ^ n) x) atTop (nhds 0)) ∧
      ¬ IsLiYorkeChaotic B := by
  intro B; let _ := hasCanonicalBasisNatLp 𝕜 p hp
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hlim : ∀ x : lp (fun _ : ℕ ↦ 𝕜) p,
      Tendsto (fun n : ℕ ↦ (B ^ n) x) atTop (nhds 0) := fun x ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum : Summable fun k : ℕ ↦ ‖x k‖ ^ p.toReal := (lp.memℓp x).summable hp0
    have hpow_lim : Tendsto (fun n : ℕ ↦ ‖(B ^ n) x‖ ^ p.toReal) atTop (nhds 0) := by
      have htsum : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, ‖x (j + n)‖ ^ p.toReal) atTop (nhds 0) := by
        rw [show (fun n : ℕ ↦ ∑' j : ℕ, ‖x (j + n)‖ ^ p.toReal) = fun n ↦
            (∑' k : ℕ, ‖x k‖ ^ p.toReal) - ∑ k ∈ Finset.range n, ‖x k‖ ^ p.toReal from
          funext fun n ↦ by
            have := hsum.sum_add_tsum_nat_add n
            have hs : (∑' j : ℕ, ‖x (j + n)‖ ^ p.toReal) = ∑' j : ℕ, ‖x (n + j)‖ ^ p.toReal :=
              tsum_congr fun j ↦ by rw [add_comm]
            linarith]
        simpa [sub_self] using
          (tendsto_const_nhds (x := ∑' k : ℕ, ‖x k‖ ^ p.toReal)).sub hsum.hasSum.tendsto_sum_nat
      refine htsum.congr fun n ↦ ?_; rw [(lp.hasSum_norm hp0 ((B ^ n) x)).tsum_eq.symm]
      refine tsum_congr fun j ↦ ?_
      have hc := seqCoord_paperUniShift_pow (𝕜 := 𝕜) (X := lp (fun _ : ℕ ↦ 𝕜) p)
        (fun _ ↦ 1) (isUniBackwardInv_lp_one 𝕜 p) n x j
      rw [show ((B ^ n) x) j = x (j + n) by simpa [B] using hc]
    rw [show (fun n : ℕ ↦ ‖(B ^ n) x‖) = fun n ↦ (‖(B ^ n) x‖ ^ p.toReal) ^ p.toReal⁻¹ from
      funext fun n ↦ by
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp0.ne', Real.rpow_one]]
    simpa [Real.zero_rpow (inv_ne_zero hp0.ne')] using
      hpow_lim.rpow_const (Or.inr (inv_nonneg.mpr hp0.le))
  exact ⟨hlim, fun hc ↦ let ⟨x, hx⟩ := (uwbs_isLiYorkeChaotic_iff (𝕜 := 𝕜)
    (X := lp (fun _ : ℕ ↦ 𝕜) p) (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (isUniBackwardInv_lp_one 𝕜 p)).mp hc; hx (hlim x)⟩

/-- Backward-shift invariance of `ℕ → 𝕜` for the unit weight. -/
theorem isUniBackwardInv_pi_one :
    IsUniBackwardInv 𝕜 (ℕ → 𝕜) (shiftWeightNat (fun _ : ℕ ↦ (1 : 𝕜))) :=
  fun x ↦ ⟨fun j ↦ shiftWeightNat (fun _ : ℕ ↦ (1 : 𝕜)) (j + 1) * x (j + 1), fun _ ↦ rfl⟩

/-- The unweighted unilateral backward shift on `ℕ → 𝕜` is densely Li--Yorke chaotic (and
hence Li--Yorke chaotic). -/
theorem unweighted_uwbs_pi_denselyLiYorke :
    let B := paperUniShift (𝕜 := 𝕜) (X := ℕ → 𝕜) (fun _ ↦ 1) (isUniBackwardInv_pi_one 𝕜)
    IsDenselyLiYorkeChaotic B ∧ IsLiYorkeChaotic B := by
  intro B
  have hx : ¬ Tendsto (fun n : ℕ ↦ (B ^ n) (fun _ : ℕ ↦ (1 : 𝕜))) atTop (nhds 0) := fun hlim ↦ by
    have hconst : (fun n : ℕ ↦ ((B ^ n) (fun _ : ℕ ↦ (1 : 𝕜))) 0) = fun _ ↦ (1 : 𝕜) :=
      funext fun n ↦ by
        simpa [B] using seqCoord_paperUniShift_pow (𝕜 := 𝕜) (X := ℕ → 𝕜)
          (fun _ ↦ 1) (isUniBackwardInv_pi_one 𝕜) n (fun _ : ℕ ↦ (1 : 𝕜)) 0
    exact one_ne_zero (tendsto_const_nhds_iff.mp (hconst ▸ (tendsto_pi_nhds.mp hlim) 0))
  have hd : IsDenselyLiYorkeChaotic B :=
    (uwbs_isDenselyLiYorkeChaotic_iff (𝕜 := 𝕜) (X := ℕ → 𝕜)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (isUniBackwardInv_pi_one 𝕜)).mpr ⟨fun _ ↦ 1, hx⟩
  exact ⟨hd, hd.isLiYorkeChaotic⟩

end UWBSExamples

section BWBS

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [hFS : IsFrechetSequenceSpace 𝕜 ℤ X] [HasBilateralBasisInt 𝕜 X]

private lemma prod_range_neg_sub_one_eq (w : ℤ → 𝕜) (m : ℕ) :
    (∏ r ∈ Finset.range m, w (-(r : ℤ) - 1)) = ∏ i ∈ Finset.range m, w (-(m : ℤ) + (i : ℤ)) := by
  conv_rhs => rw [← Finset.prod_range_reflect (fun i ↦ w (-(m : ℤ) + (i : ℤ))) m]
  exact Finset.prod_congr rfl fun r hr ↦ congrArg w (by have := Finset.mem_range.mp hr; omega)

private lemma paperBiShift_pow_e_zero (w : ℤ → 𝕜)
    (hmem : IsBiBackwardInv 𝕜 X (shiftWeightInt w)) (m : ℕ) :
    ((paperBiShift w hmem) ^ m) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0) =
      (∏ r ∈ Finset.range m, w (-(r : ℤ) - 1)) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(m : ℤ)) := by
  rw [paperBiShift_pow_e, zero_sub, prod_range_neg_sub_one_eq]

private lemma dense_nullOrbitSet_paperBiShift (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 X (shiftWeightInt w))
    (hsub : ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j : ℕ, 1 ≤ n j) ∧
      Tendsto (fun j : ℕ ↦ (∏ r ∈ Finset.range (n j), w (-(r : ℤ) - 1)) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n j : ℤ))) atTop (nhds 0)) :
    Dense (nullOrbitSet (paperBiShift w hmem)) := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  let B := paperBiShift w hmem; let e := HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X)
  obtain ⟨n, hn_mono, _, hn_lim⟩ := hsub
  have hB0 : Tendsto (fun j : ℕ ↦ (B ^ (n j)) (e 0)) atTop (nhds 0) :=
    hn_lim.congr fun j ↦ (paperBiShift_pow_e_zero w hmem (n j)).symm
  have hBk (m : ℕ) (k : ℤ) (hk : k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)) :
      Tendsto (fun j : ℕ ↦ (B ^ (n j + m)) (e k)) atTop (nhds 0) := by
    rw [Finset.mem_Icc] at hk
    by_cases hk0 : 0 ≤ k
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      let a : 𝕜 := ∏ i ∈ Finset.range r, w (i : ℤ)
      have hpow_r : (B ^ r) (e (r : ℤ)) = a • e 0 := by
        dsimp only [B, e]; rw [paperBiShift_pow_e]; simp [a]
      rw [show (fun j : ℕ ↦ (B ^ (n j + m)) (e (r : ℤ))) =
          fun j ↦ a • ((B ^ (m - r)) ((B ^ (n j)) (e 0))) from funext fun j ↦ by
        rw [show n j + m = (m - r) + n j + r by omega, pow_add, pow_add,
          mul_apply_eq_comp, mul_apply_eq_comp, hpow_r, map_smul, map_smul]]
      simpa only [Function.comp_def, map_zero, smul_zero] using
        (((B ^ (m - r)).continuous.tendsto 0).comp hB0).const_smul a
    · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      rw [show k = -(r : ℤ) by omega]
      let b : 𝕜 := ∏ i ∈ Finset.range r, w (-(r : ℤ) + (i : ℤ))
      have he_eq : e (-(r : ℤ)) = b⁻¹ • (B ^ r) (e 0) := by
        have hpow_r : (B ^ r) (e 0) = b • e (-(r : ℤ)) := by
          dsimp only [B, e]; rw [paperBiShift_pow_e, zero_sub]
        rw [hpow_r, smul_smul, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hw _),
          one_smul]
      rw [show (fun j : ℕ ↦ (B ^ (n j + m)) (e (-(r : ℤ)))) =
          fun j ↦ b⁻¹ • ((B ^ (m + r)) ((B ^ (n j)) (e 0))) from funext fun j ↦ by
        rw [he_eq, map_smul, ← mul_apply_eq_comp, ← pow_add,
          show n j + m + r = (m + r) + n j by omega,
          pow_add (B : X →L[𝕜] X) (m + r) (n j), mul_apply_eq_comp]]
      simpa only [Function.comp_def, map_zero, smul_zero] using
        (((B ^ (m + r)).continuous.tendsto 0).comp hB0).const_smul b⁻¹
  have hpart_mem (x : X) (m : ℕ) :
      (∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), seqCoord 𝕜 ℤ k x • e k) ∈ nullOrbitSet B := by
    refine ⟨fun j ↦ n j + m, fun a b hab ↦ Nat.add_lt_add_right (hn_mono hab) m, ?_⟩
    simp_rw [map_sum, map_smul]
    have hsum : ∀ s : Finset ℤ, s ⊆ Finset.Icc (-(m : ℤ)) (m : ℤ) →
        Tendsto (fun j ↦ ∑ k ∈ s, seqCoord 𝕜 ℤ k x • ((B ^ (n j + m)) (e k)))
          atTop (nhds 0) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp [tendsto_const_nhds]
      | insert a s ha ih =>
        intro hs; simp_rw [Finset.sum_insert ha]
        simpa only [add_zero, smul_zero] using
          ((hBk m a (hs (Finset.mem_insert_self a s))).const_smul (seqCoord 𝕜 ℤ a x)).add
            (ih fun b hb ↦ hs (Finset.mem_insert_of_mem hb))
    exact hsum _ Subset.rfl
  exact fun x ↦ mem_closure_of_tendsto (HasBilateralBasisInt.tendsto_symmPartialSum (𝕜 := 𝕜) x)
    (Eventually.of_forall (hpart_mem x))

/-- Corollary `BWBS`: if `(w_{-n} ⋯ w_{-1} e_{-n})_{n ≥ 1}` admits a subsequence converging to `0`,
then `B_w` is either densely Li--Yorke chaotic or satisfies `B_w^n x → 0` for all `x ∈ X`. -/
theorem bwbs (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0) (hmem : IsBiBackwardInv 𝕜 X (shiftWeightInt w))
    (hsub : ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j : ℕ, 1 ≤ n j) ∧
      Tendsto (fun j : ℕ ↦ (∏ r ∈ Finset.range (n j), w (-(r : ℤ) - 1)) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n j : ℤ))) atTop (nhds 0)) :
    IsDenselyLiYorkeChaotic (paperBiShift w hmem) ∨
      ∀ x : X, Tendsto (fun n : ℕ ↦ ((paperBiShift w hmem) ^ n) x) atTop (nhds 0) := by
  let _ : IsFrechetSpace 𝕜 X := hFS.toIsFrechetSpace
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_hasBilateralBasisInt 𝕜 X
  rcases trichotomy_disj (paperBiShift w hmem) with ha | hb | hc
  · exact Or.inl (IsDenselyLiYorkeChaotic.of_residual_isIrregularVector ha)
  · exact Or.inr hb
  · exact absurd (dense_nullOrbitSet_paperBiShift w hw hmem hsub) hc

/-- Theorem `BWBSThm`: `B_w` on a Fr\'echet sequence space over `ℤ` with canonical bilateral basis
`(e_n)_{n ∈ ℤ}` is Li--Yorke chaotic iff (a) `(w_{-n} ⋯ w_{-1} e_{-n})_{n ≥ 1}` has a
subsequence converging to `0` and (b) there exists `x ∈ X` with `B_w^n x ↛ 0`. -/
theorem bwbsThm (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 X (shiftWeightInt w)) :
    IsLiYorkeChaotic (paperBiShift w hmem) ↔
      (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j : ℕ, 1 ≤ n j) ∧
        Tendsto (fun j : ℕ ↦ (∏ r ∈ Finset.range (n j), w (-(r : ℤ) - 1)) •
          HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n j : ℤ))) atTop (nhds 0)) ∧
      ∃ x : X, ¬ Tendsto (fun n : ℕ ↦ ((paperBiShift w hmem) ^ n) x) atTop (nhds 0) := by
  let _ : IsFrechetSpace 𝕜 X := hFS.toIsFrechetSpace
  have := hFS.toIsFrechetSpace.isUniformAddGroup; have := hFS.toIsFrechetSpace.t2Space
  have := hFS.toIsFrechetSpace.firstCountableTopology
  have : Uncountable 𝕜 := uncountable_of_rcLike 𝕜
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  let B := paperBiShift w hmem; let e := HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X)
  refine ⟨fun hchaos ↦ ?_, fun ⟨ha, ⟨x, hx⟩⟩ ↦
    (bwbs w hw hmem ha).elim (fun hd ↦ hd.isLiYorkeChaotic) fun h0 ↦ absurd (h0 x) hx⟩
  obtain ⟨x, hx⟩ := (isLiYorkeChaotic_iff_exists_isSemiIrregularVector B).mp hchaos
  refine ⟨?_, ⟨x, hx.2⟩⟩
  obtain ⟨k, hkx⟩ : ∃ k : ℤ, seqCoord 𝕜 ℤ k x ≠ 0 := by
    by_contra! hall
    exact hx.ne_zero ((IsFrechetSequenceSpace.eq_zero_iff (𝕜 := 𝕜) (J := ℤ)).mpr hall)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := mem_nullOrbitSet_iff.mp hx.1
  obtain ⟨q, hq_mono, hq⟩ := hFS.toIsFrechetSpace.exists_monotone_nat
  have hcoord_lim : Tendsto (fun j : ℕ ↦
      (∏ i ∈ Finset.range (φ j), w (k - (φ j : ℤ) + (i : ℤ))) • e (k - (φ j : ℤ)))
      atTop (nhds 0) := by
    rw [hq.tendsto_nhds _ 0]; intro r ε hε
    obtain ⟨m_r, D, hD, hbound⟩ := HasBilateralBasisInt.exists_bound_coord_smul_e hq hq_mono r
    have hkx_pos : 0 < ‖seqCoord 𝕜 ℤ k x‖ := norm_pos_iff.mpr hkx
    have hlim_mr : Tendsto (fun j : ℕ ↦ q m_r ((B ^ (φ j)) x)) atTop (nhds 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((hq.continuous_seminorm m_r).tendsto 0).comp hφ_lim
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim_mr.eventually
      (Iio_mem_nhds (show 0 < ε * ‖seqCoord 𝕜 ℤ k x‖ / D by positivity)))
    refine eventually_atTop.mpr ⟨J, fun j hj ↦ ?_⟩; rw [sub_zero]
    have hmul : seqCoord 𝕜 ℤ k x •
        ((∏ i ∈ Finset.range (φ j), w (k - (φ j : ℤ) + (i : ℤ))) • e (k - (φ j : ℤ))) =
        seqCoord 𝕜 ℤ (k - (φ j : ℤ)) ((B ^ (φ j)) x) • e (k - (φ j : ℤ)) := by
      rw [smul_smul, mul_comm (seqCoord 𝕜 ℤ k x)]
      have hc := seqCoord_paperBiShift_pow w hmem (φ j) x (k - (φ j : ℤ))
      rw [show k - (φ j : ℤ) + (φ j : ℤ) = k by ring] at hc; rw [← hc]
    have hq_le := hbound ((B ^ (φ j)) x) (k - (φ j : ℤ)); rw [← hmul, map_smul_eq_mul] at hq_le
    have hlt : D * q m_r ((B ^ (φ j)) x) < ε * ‖seqCoord 𝕜 ℤ k x‖ :=
      (mul_lt_mul_of_pos_left (hJ j hj) hD).trans_eq (by field_simp [hD.ne'])
    exact lt_of_mul_lt_mul_left (by linarith : ‖seqCoord 𝕜 ℤ k x‖ * q r _ < _) (norm_nonneg _)
  by_cases hk0 : 0 ≤ k
  · obtain ⟨k₀, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    let n : ℕ → ℕ := fun j ↦ φ (j + k₀ + 1) - k₀
    have hn_ge (j : ℕ) : k₀ + 1 ≤ φ (j + k₀ + 1) :=
      (Nat.add_assoc j k₀ 1 ▸ Nat.le_add_left (k₀ + 1) j).trans (hφ_mono.id_le (j + k₀ + 1))
    let c : 𝕜 := ∏ i ∈ Finset.range k₀, w (i : ℤ)
    have heq (j : ℕ) : (∏ r ∈ Finset.range (n j), w (-(r : ℤ) - 1)) • e (-(n j : ℤ)) =
        c⁻¹ • ((∏ i ∈ Finset.range (φ (j + k₀ + 1)),
          w ((k₀ : ℤ) - (φ (j + k₀ + 1) : ℤ) + (i : ℤ))) •
          e ((k₀ : ℤ) - (φ (j + k₀ + 1) : ℤ))) := by
      have hφeq : φ (j + k₀ + 1) = n j + k₀ := by have := hn_ge j; dsimp only [n]; omega
      have hidx : (k₀ : ℤ) - (φ (j + k₀ + 1) : ℤ) = -(n j : ℤ) := by rw [hφeq]; push_cast; ring
      have hsplit : ∏ i ∈ Finset.range (φ (j + k₀ + 1)),
          w ((k₀ : ℤ) - (φ (j + k₀ + 1) : ℤ) + (i : ℤ)) =
          (∏ i ∈ Finset.range (n j), w (-(n j : ℤ) + (i : ℤ))) * c := by
        rw [hidx, hφeq, Finset.prod_range_add]
        exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ by congr 1; push_cast; ring)
      conv_rhs => rw [hsplit, hidx]
      rw [smul_smul, mul_comm _ c, ← mul_assoc,
        inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hw _), one_mul,
        prod_range_neg_sub_one_eq]
    refine ⟨n, fun a b hab ↦ ?_, fun j ↦ by have := hn_ge j; dsimp only [n]; omega,
      Tendsto.congr (fun j ↦ (heq j).symm) ?_⟩
    · have hlt := hφ_mono (show a + k₀ + 1 < b + k₀ + 1 by omega)
      have ha := hn_ge a; have hb := hn_ge b; dsimp only [n]; omega
    · simpa only [Function.comp_def, smul_zero, add_assoc] using
        (hcoord_lim.comp (tendsto_add_atTop_nat (k₀ + 1))).const_smul c⁻¹
  · obtain ⟨k₀, hk₀⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    let n : ℕ → ℕ := fun j ↦ φ (j + 1) + k₀
    let c : 𝕜 := ∏ i ∈ Finset.range k₀, w (-(k₀ : ℤ) + (i : ℤ))
    have heq (j : ℕ) : (∏ r ∈ Finset.range (n j), w (-(r : ℤ) - 1)) • e (-(n j : ℤ)) =
        c • ((∏ i ∈ Finset.range (φ (j + 1)), w (k - (φ (j + 1) : ℤ) + (i : ℤ))) •
          e (k - (φ (j + 1) : ℤ))) := by
      have hidx : k - (φ (j + 1) : ℤ) = -(n j : ℤ) := by dsimp only [n]; omega
      have hsplit : ∏ i ∈ Finset.range (n j), w (-(n j : ℤ) + (i : ℤ)) =
          (∏ i ∈ Finset.range (φ (j + 1)), w (k - (φ (j + 1) : ℤ) + (i : ℤ))) * c := by
        dsimp only [n]; rw [Finset.prod_range_add]
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by congr 1; omega)
          (Finset.prod_congr rfl fun i _ ↦ by congr 1; omega)
      rw [prod_range_neg_sub_one_eq, hsplit, ← hidx, smul_smul, mul_comm]
    refine ⟨n, fun a b hab ↦ Nat.add_lt_add_right (hφ_mono (Nat.add_lt_add_right hab 1)) k₀,
      fun j ↦ by dsimp only [n]; omega, Tendsto.congr (fun j ↦ (heq j).symm) ?_⟩
    simpa only [Function.comp_def, smul_zero] using
      (hcoord_lim.comp (tendsto_add_atTop_nat 1)).const_smul c

/-- Equivalence of dense Li--Yorke chaos and the conditions of `bwbsThm`. -/
theorem bwbsThm_isDenselyLiYorkeChaotic_iff (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 X (shiftWeightInt w)) :
    IsDenselyLiYorkeChaotic (paperBiShift w hmem) ↔
      (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j : ℕ, 1 ≤ n j) ∧
        Tendsto (fun j : ℕ ↦ (∏ r ∈ Finset.range (n j), w (-(r : ℤ) - 1)) •
          HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n j : ℤ))) atTop (nhds 0)) ∧
      ∃ x : X, ¬ Tendsto (fun n : ℕ ↦ ((paperBiShift w hmem) ^ n) x) atTop (nhds 0) :=
  ⟨fun hd ↦ (bwbsThm w hw hmem).mp hd.isLiYorkeChaotic,
    fun ⟨ha, ⟨x, hx⟩⟩ ↦ (bwbs w hw hmem ha).elim id fun h0 ↦ absurd (h0 x) hx⟩

end BWBS

section BWBSExamples

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Backward-shift invariance of `C₀(ℤ, 𝕜)` for the unit weight. -/
theorem isBiBackwardInv_c0_one :
    IsBiBackwardInv 𝕜 C₀(ℤ, 𝕜) (shiftWeightInt (fun _ : ℤ ↦ (1 : 𝕜))) :=
  fun f ↦ ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (fun j ↦ f (j + 1))
    (f.tendsto_cofinite.comp (Equiv.addRight (1 : ℤ)).injective.tendsto_cofinite), fun j ↦ by
      rw [seqCoord_c0_apply, seqCoord_c0_apply, shiftWeightInt_apply, one_mul]
      exact congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) j⟩

/-- Backward-shift invariance of `ℓ^p(ℤ, 𝕜)` for the unit weight. -/
theorem isBiBackwardInv_lp_one (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBiBackwardInv 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) (shiftWeightInt (fun _ : ℤ ↦ (1 : 𝕜))) := fun f ↦ by
  refine ⟨⟨fun j ↦ f (j + 1), ?_⟩, fun j ↦ by simp⟩
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · obtain ⟨B, hB⟩ := f.2.bddAbove
    exact memℓp_infty ⟨B, by rintro _ ⟨j, rfl⟩; exact hB ⟨j + 1, rfl⟩⟩
  · exact memℓp_gen ((Equiv.addRight (1 : ℤ)).summable_iff.mpr
      (f.2.summable (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top)))

/-- For the unweighted bilateral backward shift on `ℓ^p(ℤ, 𝕜)` (`1 ≤ p < ∞`), both alternatives
in `bwbs` fail (`¬ IsDenselyLiYorkeChaotic`, in fact `¬ IsLiYorkeChaotic`, and
`¬ ∀ x, B^n x → 0`). -/
theorem unweighted_bwbs_lp_neither (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    let B := paperBiShift (𝕜 := 𝕜) (X := lp (fun _ : ℤ ↦ 𝕜) p)
      (fun _ ↦ 1) (isBiBackwardInv_lp_one 𝕜 p)
    ¬ IsLiYorkeChaotic B ∧ ¬ IsDenselyLiYorkeChaotic B ∧
      ¬ ∀ x : lp (fun _ : ℤ ↦ 𝕜) p, Tendsto (fun n : ℕ ↦ (B ^ n) x) atTop (nhds 0) := by
  intro B; let _ := hasBilateralBasisIntLp 𝕜 p hp
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  have hnot_chaos : ¬ IsLiYorkeChaotic B := fun hchaos ↦ by
    obtain ⟨⟨n, _, _, hn_lim⟩, _⟩ := (bwbsThm (𝕜 := 𝕜) (X := lp (fun _ : ℤ ↦ 𝕜) p)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (isBiBackwardInv_lp_one 𝕜 p)).mp hchaos
    have h1 (j : ℕ) : ‖(∏ r ∈ Finset.range (n j), (1 : 𝕜)) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := lp (fun _ : ℤ ↦ 𝕜) p) (-(n j : ℤ))‖ = 1 := by
      rw [Finset.prod_const_one, one_smul, hasBilateralBasisIntLp_e,
        lp.norm_single hp_pos, norm_one]
    exact one_ne_zero (tendsto_const_nhds_iff.mp (by simpa only [h1, norm_zero] using hn_lim.norm))
  have hnot_lim : ¬ ∀ x : lp (fun _ : ℤ ↦ 𝕜) p,
      Tendsto (fun n : ℕ ↦ (B ^ n) x) atTop (nhds 0) := fun hlim ↦ by
    have h1 (n : ℕ) : ‖(B ^ n) (lp.single p (0 : ℤ) (1 : 𝕜))‖ = 1 := by
      have hp_e := paperBiShift_pow_e (𝕜 := 𝕜) (X := lp (fun _ : ℤ ↦ 𝕜) p)
        (fun _ ↦ 1) (isBiBackwardInv_lp_one 𝕜 p) n 0
      simp only [hasBilateralBasisIntLp_e, Finset.prod_const_one, one_smul] at hp_e
      change ‖(B ^ n) (lp.single p 0 (1 : 𝕜))‖ = 1; rw [hp_e, lp.norm_single hp_pos, norm_one]
    exact one_ne_zero (tendsto_const_nhds_iff.mp
      (by simpa only [h1, norm_zero] using (hlim (lp.single p (0 : ℤ) (1 : 𝕜))).norm))
  exact ⟨hnot_chaos, fun hd ↦ hnot_chaos hd.isLiYorkeChaotic, hnot_lim⟩

/-- Counterexample for `bwbs`: for the unweighted bilateral backward shift on `ℓ²(ℤ, 𝕜)`, both
(a) `IsDenselyLiYorkeChaotic` and (b) `∀ x, B^n x → 0` fail. -/
theorem unweighted_l2_neither :
    let B := paperBiShift (𝕜 := 𝕜) (X := lp (fun _ : ℤ ↦ 𝕜) 2)
      (fun _ ↦ 1) (isBiBackwardInv_lp_one 𝕜 2)
    ¬ IsDenselyLiYorkeChaotic B ∧
      ¬ ∀ x : lp (fun _ : ℤ ↦ 𝕜) 2, Tendsto (fun n : ℕ ↦ (B ^ n) x) atTop (nhds 0) :=
  let h := unweighted_bwbs_lp_neither 𝕜 2 ENNReal.ofNat_ne_top; ⟨h.2.1, h.2.2⟩

/-- The unweighted bilateral backward shift on `C₀(ℤ, 𝕜)` is not Li--Yorke chaotic. -/
theorem unweighted_bwbs_c0_not_liYorke :
    let B := paperBiShift (𝕜 := 𝕜) (X := C₀(ℤ, 𝕜)) (fun _ ↦ 1) (isBiBackwardInv_c0_one 𝕜)
    ¬ IsLiYorkeChaotic B := by
  intro B hchaos
  obtain ⟨⟨n, _, _, hn_lim⟩, _⟩ := (bwbsThm (𝕜 := 𝕜) (X := C₀(ℤ, 𝕜))
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (isBiBackwardInv_c0_one 𝕜)).mp hchaos
  have h1 (j : ℕ) : ‖(∏ r ∈ Finset.range (n j), (1 : 𝕜)) •
      HasBilateralBasisInt.e (𝕜 := 𝕜) (E := C₀(ℤ, 𝕜)) (-(n j : ℤ))‖ = 1 := by
    rw [Finset.prod_const_one, one_smul, e_c0_eq_single,
      ZeroAtInftyContinuousMap.norm_single, norm_one]
  exact one_ne_zero (tendsto_const_nhds_iff.mp (by simpa only [h1, norm_zero] using hn_lim.norm))

/-- Backward-shift invariance of `ℤ → 𝕜` for the unit weight. -/
theorem isBiBackwardInv_pi_one :
    IsBiBackwardInv 𝕜 (ℤ → 𝕜) (shiftWeightInt (fun _ : ℤ ↦ (1 : 𝕜))) :=
  fun x ↦ ⟨fun j ↦ shiftWeightInt (fun _ : ℤ ↦ (1 : 𝕜)) (j + 1) * x (j + 1), fun _ ↦ rfl⟩

/-- The unweighted bilateral backward shift on `ℤ → 𝕜` is densely Li--Yorke chaotic (and hence
Li--Yorke chaotic). -/
theorem unweighted_bwbs_pi_denselyLiYorke :
    let B := paperBiShift (𝕜 := 𝕜) (X := ℤ → 𝕜) (fun _ ↦ 1) (isBiBackwardInv_pi_one 𝕜)
    IsDenselyLiYorkeChaotic B ∧ IsLiYorkeChaotic B := by
  intro B
  have ha : Tendsto (fun j : ℕ ↦ (∏ r ∈ Finset.range (j + 1), (1 : 𝕜)) •
      HasBilateralBasisInt.e (𝕜 := 𝕜) (E := ℤ → 𝕜) (-((j + 1 : ℕ) : ℤ))) atTop (nhds 0) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr' <|
      eventually_atTop.mpr ⟨(-i).toNat + 1, fun j hj ↦ by
        simp [Finset.prod_const_one, e_pi_int_apply,
          Pi.single_eq_of_ne (show i ≠ -1 + -(j : ℤ) by omega)]⟩
  have hb : ¬ Tendsto (fun n : ℕ ↦ (B ^ n) (fun _ : ℤ ↦ (1 : 𝕜))) atTop (nhds 0) := fun hlim ↦ by
    have hconst : (fun n : ℕ ↦ ((B ^ n) (fun _ : ℤ ↦ (1 : 𝕜))) 0) = fun _ ↦ (1 : 𝕜) :=
      funext fun n ↦ by
        simpa [B] using seqCoord_paperBiShift_pow (𝕜 := 𝕜) (X := ℤ → 𝕜)
          (fun _ ↦ 1) (isBiBackwardInv_pi_one 𝕜) n (fun _ : ℤ ↦ (1 : 𝕜)) 0
    exact one_ne_zero (tendsto_const_nhds_iff.mp (hconst ▸ (tendsto_pi_nhds.mp hlim) 0))
  have hd : IsDenselyLiYorkeChaotic B :=
    (bwbsThm_isDenselyLiYorkeChaotic_iff (𝕜 := 𝕜) (X := ℤ → 𝕜)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (isBiBackwardInv_pi_one 𝕜)).mpr
      ⟨⟨fun j ↦ j + 1, fun a b hab ↦ Nat.add_lt_add_right hab 1,
        fun j ↦ Nat.le_add_left 1 j, ha⟩, ⟨fun _ ↦ 1, hb⟩⟩
  exact ⟨hd, hd.isLiYorkeChaotic⟩

end BWBSExamples

section WeightedLpCounterexample

/-- Block index `m ≥ 1` containing `k : ℕ`, satisfying `(m - 1) * m ≤ k < m * (m + 1)`. -/
def nuBlock (k : ℕ) : ℕ := (Nat.sqrt (4 * k + 1) + 1) / 2

private lemma nuBlock_bounds (k : ℕ) :
    1 ≤ nuBlock k ∧ (nuBlock k - 1) * nuBlock k ≤ k ∧ k < nuBlock k * (nuBlock k + 1) := by
  set s := Nat.sqrt (4 * k + 1)
  have hs1 : 1 ≤ s := Nat.sqrt_one ▸ Nat.sqrt_le_sqrt (by omega)
  have hlo : s * s ≤ 4 * k + 1 := Nat.sqrt_le (4 * k + 1)
  have hhi : 4 * k + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (4 * k + 1)
  set m := (s + 1) / 2; have hm1 : 1 ≤ m := by omega
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hcases : s = 2 * m' + 1 ∨ s = 2 * (m' + 1) := by omega
  refine ⟨hm1, ?_, ?_⟩
  · change (m - 1) * m ≤ k; rw [hm', Nat.succ_sub_one]; rcases hcases with h | h <;> nlinarith
  · change k < m * (m + 1); rw [hm']; rcases hcases with h | h <;> nlinarith

private lemma nuBlock_eq_of_mem {k m : ℕ} (hm : 1 ≤ m) (hlo : (m - 1) * m ≤ k)
    (hhi : k < m * (m + 1)) : nuBlock k = m := by
  obtain ⟨_, hb_lo, hb_hi⟩ := nuBlock_bounds k; set b := nuBlock k; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : b * (b + 1) ≤ (m - 1) * m := Nat.mul_le_mul (by omega) hlt; omega
  · have : m * (m + 1) ≤ (b - 1) * b := Nat.mul_le_mul (by omega) hgt; omega

/-- Block-triangle exponent at index `k : ℕ`: `m - |k - m^2|` where `m = nuBlock k`. -/
def nuExp (k : ℕ) : ℕ := nuBlock k - ((k : ℤ) - (nuBlock k : ℤ) ^ 2).natAbs

/-- Weight sequence `ν : ℤ → ℝ`: `ν_{-n} = 1 / n` for `n ≥ 1`, and `(ν_k)_{k ≥ 0}`
concatenates blocks `(1, 2, 2^2, ..., 2^m, ..., 2^2, 2)` for `m ≥ 1`. -/
noncomputable def nuWeight (k : ℤ) : ℝ :=
  if 0 ≤ k then (2 : ℝ) ^ nuExp k.toNat else 1 / ((-k).toNat : ℝ)

/-- Positivity of `nuWeight k` for every `k : ℤ`. -/
theorem nuWeight_pos (k : ℤ) : 0 < nuWeight k := by
  rw [nuWeight]; split_ifs
  · positivity
  · have : (0 : ℝ) < ((-k).toNat : ℝ) := Nat.cast_pos.mpr (by omega); positivity

/-- At `k = 0`, `nuWeight 0 = 1`. -/
theorem nuWeight_zero : nuWeight 0 = 1 := by
  have hb : nuBlock 0 = 1 := nuBlock_eq_of_mem le_rfl (by norm_num) (by norm_num)
  simp [nuWeight, nuExp, hb]

/-- For every `k : ℕ`, `1 ≤ nuWeight k`. -/
theorem nuWeight_one_le_of_nonneg (k : ℕ) : 1 ≤ nuWeight (k : ℤ) := by
  rw [nuWeight, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg k) h]
  exact one_le_pow₀ (by norm_num)

/-- At block starts `n * (n + 1)` (`n : ℕ`), `nuWeight (n * (n + 1)) = 1`. -/
theorem nuWeight_mul_succ (n : ℕ) : nuWeight ((n * (n + 1) : ℕ) : ℤ) = 1 := by
  have hb : nuBlock (n * (n + 1)) = n + 1 :=
    nuBlock_eq_of_mem (by omega) (by simp only [Nat.add_sub_cancel]; exact le_rfl) (by nlinarith)
  have he : nuExp (n * (n + 1)) = 0 := by
    rw [nuExp, hb, show ((n * (n + 1) : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) ^ 2 = -((n + 1 : ℕ) : ℤ)
      by push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_self]
  rw [nuWeight, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg _) h,
    Int.toNat_natCast, he, pow_zero]

/-- At block peaks `n^2` (`n ≥ 1`), `nuWeight (n^2) = 2^n`. -/
theorem nuWeight_sq (n : ℕ) (hn : 1 ≤ n) : nuWeight ((n ^ 2 : ℕ) : ℤ) = (2 : ℝ) ^ n := by
  have hb : nuBlock (n ^ 2) = n :=
    nuBlock_eq_of_mem hn (by simpa [sq] using Nat.mul_le_mul_right n (Nat.sub_le n 1))
      (by nlinarith)
  have he : nuExp (n ^ 2) = n := by
    rw [nuExp, hb, show ((n ^ 2 : ℕ) : ℤ) - (n : ℤ) ^ 2 = 0 by push_cast; ring,
      Int.natAbs_zero, Nat.sub_zero]
  rw [nuWeight, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg _) h,
    Int.toNat_natCast, he]

/-- At negative integers `-n` (`n ≥ 1`), `nuWeight (-n) = 1 / n`. -/
theorem nuWeight_neg_nat (n : ℕ) (hn : 1 ≤ n) : nuWeight (-(n : ℤ)) = 1 / (n : ℝ) := by
  rw [nuWeight, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), neg_neg, Int.toNat_natCast]

/-- Stepwise ratio bound `nuWeight k ≤ 2 * nuWeight (k + 1)` ensuring shift invariance. -/
theorem nuWeight_le_two_mul_succ (k : ℤ) : nuWeight k ≤ 2 * nuWeight (k + 1) := by
  rcases lt_trichotomy k (-1) with hk_lt | rfl | hk_gt
  · simp only [nuWeight, show ¬ (0 : ℤ) ≤ k by omega, show ¬ (0 : ℤ) ≤ k + 1 by omega, ↓reduceIte]
    have hpos : 0 < (-(k + 1)).toNat := by omega
    have hle : ((-(k + 1)).toNat : ℝ) ≤ ((-k).toNat : ℝ) := by
      exact_mod_cast (by omega : (-(k + 1)).toNat ≤ (-k).toNat)
    have hdiv := one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos : (0 : ℝ) < _) hle
    linarith [show (0 : ℝ) ≤ 1 / ((-(k + 1)).toNat : ℝ) by positivity]
  · rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, nuWeight_neg_nat 1 le_rfl,
      show (-((1 : ℕ) : ℤ) + 1 : ℤ) = 0 by ring, nuWeight_zero]; norm_num
  · obtain ⟨k₀, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    simp only [nuWeight, show 0 ≤ (k₀ : ℤ) by omega, show 0 ≤ (k₀ : ℤ) + 1 by omega, ↓reduceIte,
      Int.toNat_natCast, show ((k₀ : ℤ) + 1).toNat = k₀ + 1 by omega]
    have hexp : nuExp k₀ ≤ nuExp (k₀ + 1) + 1 := by
      obtain ⟨hm_pos, hm_lo, hm_hi⟩ := nuBlock_bounds k₀; set m := nuBlock k₀
      have hm_eq : nuBlock k₀ = m := rfl
      by_cases hsame : k₀ + 1 < m * (m + 1)
      · rw [nuExp, nuExp, hm_eq, nuBlock_eq_of_mem hm_pos (by omega) hsame, Nat.cast_succ]; omega
      · have hlastZ : ((k₀ + 1 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
          exact_mod_cast (by omega : k₀ + 1 = m * (m + 1))
        have hdiff0 : (k₀ : ℤ) - (m : ℤ) ^ 2 = (m : ℤ) - 1 := by push_cast at hlastZ; linarith
        have hk0_abs : ((k₀ : ℤ) - (m : ℤ) ^ 2).natAbs = m - 1 := by rw [hdiff0]; omega
        rw [nuExp, hm_eq, hk0_abs]; omega
    exact (pow_le_pow_right₀ (by norm_num) hexp).trans_eq (pow_succ' (2 : ℝ) _)

/-- Positive `L^p`-scaled weight `ν_j ^ (1 / p)` for `WeightedLp`. -/
noncomputable def nuSqrtWeight (p : ℝ) (j : ℤ) : ℝ := (nuWeight j) ^ (1 / p)

/-- Positivity of `nuSqrtWeight p j` for all `p : ℝ` and `j : ℤ`. -/
theorem nuSqrtWeight_pos (p : ℝ) (j : ℤ) : 0 < nuSqrtWeight p j :=
  Real.rpow_pos_of_pos (nuWeight_pos j) _

/-- Canonical `IsFrechetSequenceSpace` structure on `WeightedLp q w hw 𝕜` (`1 ≤ q ≤ ∞`). -/
noncomputable scoped instance instIsFrechetSequenceSpaceWeightedLpInt (𝕜 : Type*) [RCLike 𝕜]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (w : ℤ → ℝ) (hw : ∀ j : ℤ, 0 < w j) :
    IsFrechetSequenceSpace 𝕜 ℤ (WeightedLp q w hw 𝕜) where
  toIsFrechetSpace := IsFrechetSpace.of_normed
  coord := WeightedLp.evalCLM 𝕜
  coord_injective _ _ h := WeightedLp.ext fun j ↦ by
    simpa only [WeightedLp.evalCLM_apply] using congrFun h j

private lemma seqCoord_weightedLp_apply {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : ℤ → ℝ} {hw : ∀ j : ℤ, 0 < w j} (j : ℤ) (f : WeightedLp q w hw 𝕜) :
    seqCoord 𝕜 ℤ j f = f j := rfl

@[instance_reducible] private noncomputable def hasBilateralBasisIntWeightedLp (𝕜 : Type*)
    [RCLike 𝕜] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤) (w : ℤ → ℝ) (hw : ∀ j : ℤ, 0 < w j) :
    HasBilateralBasisInt 𝕜 (WeightedLp q w hw 𝕜) :=
  HasBilateralBasisInt.ofHasSum (fun j : ℤ ↦ WeightedLp.single q j (1 : 𝕜))
    (fun i j ↦ by rw [seqCoord_weightedLp_apply, WeightedLp.single_apply, Pi.single_apply])
    (fun f ↦ by
      let e := WeightedLp.toLpEquiv (p := q) (w := w) (hw := hw) (X := 𝕜) 𝕜
      let φ : lp (fun i ↦ ScaledNorm (w i) (hw i) 𝕜) q →+ WeightedLp q w hw 𝕜 :=
        { toFun := e.symm, map_zero' := map_zero e.symm, map_add' := map_add e.symm }
      refine ((lp.hasSum_single hq f.toLp).map φ e.symm.continuous).congr fun s ↦
        Finset.sum_congr rfl fun j _ ↦ WeightedLp.ext fun i ↦ ?_
      change (e.symm (lp.single q j (f.toLp j))) i =
        (seqCoord 𝕜 ℤ j f • (WeightedLp.single q j (1 : 𝕜) : WeightedLp q w hw 𝕜)) i
      rw [WeightedLp.smul_apply, seqCoord_weightedLp_apply, WeightedLp.single_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      change ((lp.single (E := fun i ↦ ScaledNorm (w i) (hw i) 𝕜) q j (f.toLp j)) i).val =
        if i = j then f j else 0
      by_cases hij : i = j
      · subst hij
        rw [lp.single_apply, Pi.single_eq_same, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; rfl
      · rw [lp.single_apply, Pi.single_eq_of_ne hij, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        rfl)

/-- Backward-shift invariance of `ℓ^p(ℤ, ν)` (`1 ≤ p < ∞`) for the unweighted bilateral shift. -/
theorem isBiBackwardInv_nuWeight (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    IsBiBackwardInv 𝕜 (WeightedLp (ENNReal.ofReal p) (nuSqrtWeight p) (nuSqrtWeight_pos p) 𝕜)
      (shiftWeightInt (fun _ : ℤ ↦ (1 : 𝕜))) := by
  have hp0 : 0 < p := by linarith
  have hq_pos : 0 < (ENNReal.ofReal p).toReal := by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0
  have hpow (j : ℤ) (a : ℝ) (ha : 0 ≤ a) : (nuSqrtWeight p j * a) ^ p = nuWeight j * a ^ p := by
    rw [Real.mul_rpow (nuSqrtWeight_pos p j).le ha, nuSqrtWeight,
      ← Real.rpow_mul (nuWeight_pos j).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  intro f
  have hsum_f : Summable fun j : ℤ ↦ (nuSqrtWeight p j * ‖f j‖) ^ p := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using WeightedLp.summable_mul_norm_rpow hq_pos f
  have hsum_g : Summable fun j : ℤ ↦
      (nuSqrtWeight p j * ‖f (j + 1)‖) ^ (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    refine (((Equiv.addRight (1 : ℤ)).summable_iff.mpr hsum_f).mul_left 2).of_nonneg_of_le
      (fun j ↦ Real.rpow_nonneg (mul_nonneg (nuSqrtWeight_pos p j).le (norm_nonneg _)) p)
      fun j ↦ by
        dsimp only [Function.comp_def, Equiv.coe_addRight]
        rw [hpow j _ (norm_nonneg _), hpow (j + 1) _ (norm_nonneg _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (nuWeight_le_two_mul_succ j)
          (Real.rpow_nonneg (norm_nonneg _) p)
  exact ⟨WeightedLp.ofSummableRpow (fun j : ℤ ↦ f (j + 1)) hq_pos hsum_g, fun j ↦ by
    simp [seqCoord_weightedLp_apply, WeightedLp.ofSummableRpow_apply]⟩

/-- Weighted `ℓ^p(ℤ, ν)` example: for every `p ∈ [1, ∞)`, the unweighted bilateral backward
shift `B` on `ℓ^p(ℤ, ν)` is densely Li--Yorke chaotic (hence Li--Yorke chaotic) yet not
hypercyclic. -/
theorem weightedLp_liYorke_not_hypercyclic (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    let B := paperBiShift (𝕜 := 𝕜)
      (X := WeightedLp (ENNReal.ofReal p) (nuSqrtWeight p) (nuSqrtWeight_pos p) 𝕜)
      (fun _ ↦ 1) (isBiBackwardInv_nuWeight 𝕜 hp)
    IsDenselyLiYorkeChaotic B ∧ IsLiYorkeChaotic B ∧ ¬ IsHypercyclic B := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let X := WeightedLp q (nuSqrtWeight p) (nuSqrtWeight_pos p) 𝕜
  let B := paperBiShift (𝕜 := 𝕜) (X := X) (fun _ ↦ 1) (isBiBackwardInv_nuWeight 𝕜 hp)
  have hp0 : 0 < p := by linarith
  have hq_pos : 0 < q := zero_lt_one.trans_le Fact.out
  let _ := hasBilateralBasisIntWeightedLp 𝕜 q ENNReal.ofReal_ne_top (nuSqrtWeight p)
    (nuSqrtWeight_pos p)
  have he_eq (j : ℤ) :
      HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) j = WeightedLp.single q j (1 : 𝕜) :=
    congrFun (HasBilateralBasisInt.ofHasSum_e _ _ _) j
  have ha : Tendsto (fun j : ℕ ↦ (∏ r ∈ Finset.range (j + 1), (1 : 𝕜)) •
      HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-((j + 1 : ℕ) : ℤ))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, show (fun j : ℕ ↦ ‖(∏ r ∈ Finset.range (j + 1),
        (1 : 𝕜)) • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-((j + 1 : ℕ) : ℤ))‖) =
        fun j : ℕ ↦ (1 / ((j + 1 : ℕ) : ℝ)) ^ (1 / p) from funext fun j ↦ by
      rw [Finset.prod_const_one, one_smul, he_eq, WeightedLp.norm_single hq_pos, norm_one,
        mul_one, nuSqrtWeight, nuWeight_neg_nat (j + 1) (by omega)]]
    have hbase : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [one_div, Real.zero_rpow (inv_ne_zero hp0.ne')] using
      hbase.rpow_const (Or.inr (inv_nonneg.mpr hp0.le))
  let jSeq : ℕ → ℤ := fun n ↦ (((n + 1) * (n + 2) : ℕ) : ℤ)
  have hj_inj : Function.Injective jSeq := StrictMono.injective fun a b hab ↦
    by dsimp only [jSeq] at *; exact_mod_cast (by nlinarith : (a + 1) * (a + 2) < (b + 1) * (b + 2))
  let term : ℕ → X := fun n ↦
    (((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) / p) : ℝ) : 𝕜) • WeightedLp.single q (jSeq n) (1 : 𝕜)
  have hterm_norm (n : ℕ) : ‖term n‖ = ((2 : ℝ) ^ (-(1 / p))) ^ (n + 1) := by
    dsimp only [term]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),
      WeightedLp.norm_single hq_pos, norm_one, mul_one, nuSqrtWeight, nuWeight_mul_succ (n + 1),
      Real.one_rpow, mul_one, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / p))) (n + 1),
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hsum_term : Summable term := Summable.of_norm <| by
    have hr_lt : (2 : ℝ) ^ (-(1 / p)) < 1 := by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (neg_lt_zero.mpr (one_div_pos.mpr hp0))
    simp_rw [hterm_norm, pow_succ]
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr_lt).mul_right _
  let x : X := ∑' n : ℕ, term n
  have hx_coord (n : ℕ) : x (jSeq n) = (((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) / p) : ℝ) : 𝕜) := by
    rw [show x (jSeq n) = ∑' m : ℕ, (term m) (jSeq n) from
      (WeightedLp.evalCLM (p := q) (w := nuSqrtWeight p) (hw := nuSqrtWeight_pos p) 𝕜
        (jSeq n)).map_tsum hsum_term, tsum_eq_single n fun m hm ↦ by
      dsimp only [term]; rw [WeightedLp.smul_apply, WeightedLp.single_apply,
        Pi.single_eq_of_ne (fun h ↦ hm (hj_inj h.symm)), smul_zero]]
    dsimp only [term]
    rw [WeightedLp.smul_apply, WeightedLp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have hb_ge (n : ℕ) : 1 ≤ ‖(B ^ (n + 1)) x‖ := by
    let k : ℤ := (((n + 1) ^ 2 : ℕ) : ℤ)
    have hc := seqCoord_paperBiShift_pow (𝕜 := 𝕜) (X := X) (fun _ ↦ 1)
      (isBiBackwardInv_nuWeight 𝕜 hp) (n + 1) x k
    simp only [Finset.prod_const_one, one_mul] at hc
    change ((B ^ (n + 1)) x) k = x (k + ((n + 1 : ℕ) : ℤ)) at hc
    rw [show k + ((n + 1 : ℕ) : ℤ) = jSeq n by dsimp only [k, jSeq]; push_cast; ring,
      hx_coord n] at hc
    have hle := WeightedLp.norm_mul_apply_le_norm hq_pos.ne' ((B ^ (n + 1)) x) k
    have hprod : nuSqrtWeight p k * ‖((B ^ (n + 1)) x) k‖ = 1 := by
      rw [hc, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _), nuSqrtWeight,
        nuWeight_sq (n + 1) (by omega), ← Real.rpow_natCast (2 : ℝ) (n + 1),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        show ((n + 1 : ℕ) : ℝ) * (1 / p) + -((n + 1 : ℕ) : ℝ) / p = 0 by ring, Real.rpow_zero]
    linarith
  have hb : ∃ y : X, ¬ Tendsto (fun n : ℕ ↦ (B ^ n) y) atTop (nhds 0) := ⟨x, fun hlim ↦ by
    have h0 := (hlim.comp (tendsto_add_atTop_nat 1)).norm; rw [norm_zero] at h0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 (1 / 2) (by norm_num)
    have h1 := hN N le_rfl; dsimp only [Function.comp_def] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1; linarith [hb_ge N]⟩
  have hd : IsDenselyLiYorkeChaotic B :=
    (bwbsThm_isDenselyLiYorkeChaotic_iff (𝕜 := 𝕜) (X := X)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (isBiBackwardInv_nuWeight 𝕜 hp)).mpr
      ⟨⟨fun j ↦ j + 1, fun a b hab ↦ Nat.add_lt_add_right hab 1,
        fun j ↦ Nat.le_add_left 1 j, ha⟩, hb⟩
  have hnot_hyp : ¬ IsHypercyclic B := fun hhyp ↦ by
    obtain ⟨n, _, ⟨u, huU, rfl⟩, huV⟩ := (isTopologicallyTransitive_clm_iff B).mp
      hhyp.isTopologicallyTransitive (Metric.ball 0 (1 / 3))
      (Metric.ball (WeightedLp.single q (0 : ℤ) (1 : 𝕜)) (1 / 3)) Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self (by norm_num)⟩ Metric.isOpen_ball
      ⟨_, Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at huU; rw [Metric.mem_ball, dist_eq_norm] at huV
    have hnu_ge : 1 ≤ nuSqrtWeight p (n : ℤ) := by
      simpa [nuSqrtWeight, Real.one_rpow] using
        Real.rpow_le_rpow zero_le_one (nuWeight_one_le_of_nonneg n) (one_div_nonneg.mpr hp0.le)
    have hu_n : ‖u (n : ℤ)‖ < 1 / 3 := by
      have := le_mul_of_one_le_left (norm_nonneg (u (n : ℤ))) hnu_ge
      have := WeightedLp.norm_mul_apply_le_norm hq_pos.ne' u (n : ℤ); linarith
    have hu_sub : ‖u (n : ℤ) - 1‖ < 1 / 3 := by
      have hc := seqCoord_paperBiShift_pow (𝕜 := 𝕜) (X := X) (fun _ ↦ 1)
        (isBiBackwardInv_nuWeight 𝕜 hp) n u 0
      simp only [Finset.prod_const_one, one_mul, zero_add] at hc
      change ((B ^ n) u) 0 = u (n : ℤ) at hc
      have h2 := WeightedLp.norm_mul_apply_le_norm hq_pos.ne'
        ((B ^ n) u - WeightedLp.single q (0 : ℤ) (1 : 𝕜)) 0
      rw [show nuSqrtWeight p 0 = 1 by simp [nuSqrtWeight, nuWeight_zero], one_mul,
        WeightedLp.sub_apply, WeightedLp.single_apply_self, hc] at h2; linarith
    have := (norm_sub_le (u (n : ℤ)) (u (n : ℤ) - 1)).trans_eq' (by rw [sub_sub_cancel, norm_one])
    linarith
  exact ⟨hd, hd.isLiYorkeChaotic, hnot_hyp⟩

end WeightedLpCounterexample

end Papers.arxiv_2407_19091
