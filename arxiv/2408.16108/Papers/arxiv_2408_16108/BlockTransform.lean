module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Joux, Karol Węgrzycki, "Improving
   Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach",
   arXiv:2408.16108, https://arxiv.org/abs/2408.16108. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_16108/README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2408_16108.HermiteBlock
import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# Unimodular Block Transformations and Projected-Block Isometry

Helper infrastructure for proving unconditional existence of block-Mordell (slide) reduced bases
in `Papers.arxiv_2408_16108.SlideReduction`:

* Unimodular extension of primitive integer vectors (`exists_unimodular_first_row`).
* Block unimodular basis updates (`applyBlockMatrix`) and prefix Gram determinants
  (`prefixGramDet`).
* Isometric invariance of projected block primal and dual minima under prefix-span-preserving
  updates (`minimum_projBlockBasis_eq_of_span_prefix`).
-/

public section

namespace Papers.arxiv_2408_16108

open Cslib.Algorithms.LatticeReduction InnerProductSpace Matrix Module

/-! ### Unconditional existence of a block-Mordell-reduced basis (`exists_blockMordell_basis`) -/

/-- Every primitive integer vector `c : Fin k → ℤ` (`gcdᵢ |cᵢ| = 1`) extends to a unimodular
matrix `U : Matrix (Fin k) (Fin k) ℤ` (`|U.det| = 1`) with first row `c`. -/
theorem exists_unimodular_first_row {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ)
    (hprim : Finset.gcd Finset.univ (fun i ↦ (c i).natAbs) = 1) :
    ∃ U : Matrix (Fin k) (Fin k) ℤ, |U.det| = 1 ∧ ∀ j : Fin k, U ⟨0, hk⟩ j = c j := by
  classical
  have hc_ne : c ≠ 0 := by
    intro h0
    subst h0
    have hz : Finset.gcd (Finset.univ : Finset (Fin k)) (fun _ ↦ (0 : ℕ)) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
    simp [hz] at hprim
  let S : Submodule ℤ (Fin k → ℤ) := Submodule.span ℤ {c}
  have htf : Module.IsTorsionFree ℤ ((Fin k → ℤ) ⧸ S) := by
    refine Submodule.isTorsionFree_quotient_of_smul_mem S ?_
    intro r z hr hrz
    rw [Submodule.mem_span_singleton] at hrz ⊢
    rcases hrz with ⟨m, hm⟩
    have hr_dvd_m : r ∣ m := by
      have hdiv_all : ∀ i : Fin k, r.natAbs ∣ (m * c i).natAbs := by
        intro i
        have hi : m * c i = r * z i := by
          have := congr_fun hm i
          simpa [zsmul_eq_mul] using this
        rw [hi, Int.natAbs_mul]
        exact dvd_mul_right _ _
      have hdiv_nat : r.natAbs ∣ m.natAbs := by
        have hg : r.natAbs ∣ Finset.gcd Finset.univ (fun i : Fin k ↦ (m * c i).natAbs) :=
          Finset.dvd_gcd fun i _ ↦ hdiv_all i
        have hpull : Finset.gcd Finset.univ (fun i : Fin k ↦ (m * c i).natAbs) =
            m.natAbs * Finset.gcd Finset.univ (fun i : Fin k ↦ (c i).natAbs) := by
          simp_rw [Int.natAbs_mul]
          rw [Finset.gcd_mul_left]
          simp
        rw [hpull, hprim, mul_one] at hg
        exact hg
      exact Int.natAbs_dvd_natAbs.mp hdiv_nat
    rcases hr_dvd_m with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    ext i
    have hi := congr_fun hm i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact mul_left_cancel₀ hr (by linarith)
  have ⟨T, hcompl⟩ : ∃ T : Submodule ℤ (Fin k → ℤ), IsCompl S T :=
    (Submodule.exists_isCompl_iff_isTorsionFree_quotient S).mpr htf
  have hT_tf : Module.IsTorsionFree ℤ T :=
    T.subtype_injective.moduleIsTorsionFree T.subtype (fun _ _ ↦ map_smul T.subtype _ _)
  have hT_free : Module.Free ℤ T := Module.free_of_finite_type_torsion_free'
  let bT := Module.Free.chooseBasis ℤ T
  let hS_iso : ℤ ≃ₗ[ℤ] S :=
    LinearEquiv.ofBijective
      ((LinearMap.toSpanSingleton ℤ (Fin k → ℤ) c).codRestrict S
        (fun a ↦ Submodule.mem_span_singleton.mpr ⟨a, rfl⟩))
      ⟨fun a₁ a₂ h ↦ by
        have h1 : a₁ • c = a₂ • c := congrArg Subtype.val h
        have ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
          by_contra h'; push Not at h'; exact hc_ne (funext h')
        have hi' := congr_fun h1 i
        simp only [Pi.smul_apply, zsmul_eq_mul] at hi'
        exact mul_right_cancel₀ hi hi',
      fun ⟨x, hx⟩ ↦ by
        rw [Submodule.mem_span_singleton] at hx
        rcases hx with ⟨a, rfl⟩
        exact ⟨a, rfl⟩⟩
  let eProd : (ℤ × T) ≃ₗ[ℤ] (Fin k → ℤ) :=
    (hS_iso.prodCongr (LinearEquiv.refl ℤ T)).trans (Submodule.prodEquivOfIsCompl S T hcompl)
  have hcard_T : Fintype.card (Module.Free.ChooseBasisIndex ℤ T) = k - 1 := by
    have hfin := eProd.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun,
      Module.finrank_eq_card_chooseBasisIndex] at hfin
    omega
  let eIdx : Fin (k - 1) ≃ Module.Free.ChooseBasisIndex ℤ T :=
    (Equiv.cast (congrArg Fin hcard_T.symm)).trans
      (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ T)).symm
  -- Build the combined `ℤ`-basis `B : Fin k → (Fin k → ℤ)` with `B 0 = c`.
  let rowFun : Fin k → (Fin k → ℤ) := fun i ↦
    if hi : i.val = 0 then c else (bT (eIdx ⟨i.val - 1, by omega⟩) : Fin k → ℤ)
  let U : Matrix (Fin k) (Fin k) ℤ := Matrix.of rowFun
  -- Show `rowFun` is a `ℤ`-basis of `Fin k → ℤ`, hence `|U.det| = 1`.
  have hspan_row : Submodule.span ℤ (Set.range rowFun) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := eProd.apply_symm_apply x
    rcases heq_pair : eProd.symm x with ⟨a, ⟨t, ht⟩⟩
    rw [heq_pair] at hx
    have hxt : x = a • c + t := by
      rw [← hx]
      rfl
    rw [hxt]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨0, hk⟩, ?_⟩)
      simp [rowFun]
    · have ht_mem : (⟨t, ht⟩ : T) ∈ Submodule.span ℤ (Set.range bT) := by
        rw [bT.span_eq]; trivial
      have hmap := Submodule.apply_mem_span_image_of_mem_span T.subtype ht_mem
      have hsub : T.subtype '' Set.range bT ⊆ Set.range rowFun := by
        rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
        let r := eIdx.symm idx
        refine ⟨⟨r.val + 1, by omega⟩, ?_⟩
        have hne : r.val + 1 ≠ 0 := by omega
        simp only [rowFun, hne, ↓reduceDIte]
        have heq : (⟨r.val + 1 - 1, by omega⟩ : Fin (k - 1)) = r := Fin.ext (by simp)
        rw [heq, Equiv.apply_symm_apply]
        rfl
      exact Submodule.span_mono hsub hmap
  have hV_ex : ∀ i : Fin k, ∃ v : Fin k → ℤ, ∑ m : Fin k, v m • rowFun m = Pi.single i 1 := by
    intro i
    have hmem : (Pi.single i (1 : ℤ) : Fin k → ℤ) ∈ Submodule.span ℤ (Set.range rowFun) := by
      rw [hspan_row]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  choose V hV using hV_ex
  have hVU : Matrix.of V * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, U, Matrix.one_apply]
    have hi := congr_fun (hV i) j
    simpa [zsmul_eq_mul, Pi.single_apply, eq_comm] using hi
  have hdet_prod : (Matrix.of V).det * U.det = 1 := by
    rw [← Matrix.det_mul, hVU, Matrix.det_one]
  have hUabs : |U.det| = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_prod with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  exact ⟨U, hUabs, fun j ↦ by simp [U, rowFun]⟩

/-- Apply a `k × k` integer matrix `U` to rows `s, …, s + k - 1` of an integer basis `B`, leaving
all other rows untouched. -/
def applyBlockMatrix {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    (U : Matrix (Fin k) (Fin k) ℤ) (B : Vector (Vector ℤ n) n) : Vector (Vector ℤ n) n :=
  Vector.ofFn fun i : Fin n ↦
    if hi : s ≤ i.val ∧ i.val < s + k then
      Vector.ofFn fun j : Fin n ↦
        ∑ t : Fin k, U ⟨i.val - s, by omega⟩ t * rows B ⟨s + t.val, by omega⟩ j
    else
      B[i]

/-- Rows inside `[s, s+k)` after `applyBlockMatrix`. -/
theorem rows_applyBlockMatrix_of_mem {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    (U : Matrix (Fin k) (Fin k) ℤ) (B : Vector (Vector ℤ n) n) (t : Fin k) :
    rows (applyBlockMatrix s hsk U B) ⟨s + t.val, by omega⟩ =
      fun j ↦ ∑ r : Fin k, U t r * rows B ⟨s + r.val, by omega⟩ j := by
  ext j
  have hcond : s ≤ s + t.val ∧ s + t.val < s + k := by omega
  have h1 : rows (applyBlockMatrix s hsk U B) ⟨s + t.val, by omega⟩ j =
      ∑ r : Fin k, U ⟨s + t.val - s, by omega⟩ r * rows B ⟨s + r.val, by omega⟩ j := by
    rw [rows_apply]
    simp [applyBlockMatrix, hcond]
  rw [h1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 2
  exact Fin.ext (by dsimp; omega)

/-- Rows outside `[s, s+k)` are unchanged by `applyBlockMatrix`. -/
theorem rows_applyBlockMatrix_of_not_mem {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    (U : Matrix (Fin k) (Fin k) ℤ) (B : Vector (Vector ℤ n) n) {i : Fin n}
    (hi : ¬ (s ≤ i.val ∧ i.val < s + k)) :
    rows (applyBlockMatrix s hsk U B) i = rows B i := by
  ext j
  simp [rows_apply, applyBlockMatrix, hi]

/-- Real rows inside `[s, s+k)` after `applyBlockMatrix`. -/
theorem realRows_applyBlockMatrix_of_mem {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    (U : Matrix (Fin k) (Fin k) ℤ) (B : Vector (Vector ℤ n) n) (t : Fin k) :
    realRows (applyBlockMatrix s hsk U B) ⟨s + t.val, by omega⟩ =
      ∑ r : Fin k, U t r • realRows B ⟨s + r.val, by omega⟩ := by
  rw [realRows_eq_intToEuclidean, rows_applyBlockMatrix_of_mem]
  have heq : (fun j ↦ ∑ r : Fin k, U t r * rows B ⟨s + r.val, by omega⟩ j) =
      ∑ r : Fin k, U t r • rows B ⟨s + r.val, by omega⟩ := by
    ext j; simp [zsmul_eq_mul]
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_zsmul, realRows_eq_intToEuclidean]

/-- Unimodular `applyBlockMatrix` preserves the `ℤ`-lattice span. -/
theorem span_applyBlockMatrix_eq {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : |U.det| = 1) (B : Vector (Vector ℤ n) n) :
    Submodule.span ℤ (Set.range (realRows (applyBlockMatrix s hsk U B))) =
      Submodule.span ℤ (Set.range (realRows B)) := by
  have hunit : IsUnit U.det := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU with h1 | h1
    · rw [h1]; exact isUnit_one
    · rw [h1]; exact isUnit_neg_one
  have hinv_l : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hunit
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : s ≤ i.val ∧ i.val < s + k
    · let t : Fin k := ⟨i.val - s, by omega⟩
      have hi_eq : i = ⟨s + t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [hi_eq, realRows_applyBlockMatrix_of_mem]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s + r.val, by omega⟩, rfl⟩)
    · rw [realRows_eq_intToEuclidean, rows_applyBlockMatrix_of_not_mem s hsk U B hi,
        ← realRows_eq_intToEuclidean]
      exact Submodule.subset_span ⟨i, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : s ≤ i.val ∧ i.val < s + k
    · let t : Fin k := ⟨i.val - s, by omega⟩
      have hrec : realRows B i =
          ∑ r : Fin k, U⁻¹ t r • realRows (applyBlockMatrix s hsk U B) ⟨s + r.val, by omega⟩ := by
        simp_rw [realRows_applyBlockMatrix_of_mem, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single t]
        · rw [← Finset.sum_smul]
          have h1 : ∑ r : Fin k, U⁻¹ t r * U r t = 1 := by
            have := congrArg (fun M : Matrix (Fin k) (Fin k) ℤ ↦ M t t) hinv_l
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
          rw [h1, one_smul]
          congr 1; ext; dsimp [t]; omega
        · intro m _ hmt
          rw [← Finset.sum_smul]
          have h0 : ∑ r : Fin k, U⁻¹ t r * U r m = 0 := by
            have := congrArg (fun M : Matrix (Fin k) (Fin k) ℤ ↦ M t m) hinv_l
            simpa [Matrix.mul_apply, Matrix.one_apply, hmt.symm] using this
          rw [h0, zero_smul]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      rw [hrec]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s + r.val, by omega⟩, rfl⟩)
    · have heq : realRows B i = realRows (applyBlockMatrix s hsk U B) i := by
        rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean,
          rows_applyBlockMatrix_of_not_mem s hsk U B hi]
      rw [heq]
      exact Submodule.subset_span ⟨i, rfl⟩

/-- Unimodular `applyBlockMatrix` preserves linear independence. -/
theorem linearIndependent_applyBlockMatrix {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : |U.det| = 1) {B : Vector (Vector ℤ n) n}
    (hB : LinearIndependent ℝ (realRows B)) :
    LinearIndependent ℝ (realRows (applyBlockMatrix s hsk U B)) := by
  -- Both `realRows B` and `realRows B'` span the same `ℤ`-lattice, hence the same `ℝ`-span = `⊤`.
  have hspanZ := span_applyBlockMatrix_eq s hsk hU B
  have hspanR : Submodule.span ℝ (Set.range (realRows (applyBlockMatrix s hsk U B))) = ⊤ := by
    have hBtop : Submodule.span ℝ (Set.range (realRows B)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hB]; simp)
    rw [eq_top_iff, ← hBtop, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem :
        realRows B i ∈ Submodule.span ℤ (Set.range (realRows (applyBlockMatrix s hsk U B))) :=
      hspanZ.symm ▸ Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    rw [← hc]
    exact Submodule.sum_mem _ fun j _ ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hspanR.ge (by simp)

/-- Gram–Schmidt vectors `< s` are unchanged by `applyBlockMatrix`. -/
theorem gramSchmidt_applyBlockMatrix_lt {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    (U : Matrix (Fin k) (Fin k) ℤ) (B : Vector (Vector ℤ n) n) {i : Fin n} (hi : i.val < s) :
    gramSchmidt ℝ (realRows (applyBlockMatrix s hsk U B)) i = gramSchmidt ℝ (realRows B) i := by
  refine gramSchmidt_congr_Iic fun j hj ↦ ?_
  have hj_lt : j.val < s := lt_of_le_of_lt hj hi
  rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean,
    rows_applyBlockMatrix_of_not_mem s hsk U B (by omega)]

/-- Prefix `ℝ`-span invariance for `m ≤ s` or `s + k ≤ m` under `applyBlockMatrix`. -/
theorem span_prefix_applyBlockMatrix {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : |U.det| = 1) (B : Vector (Vector ℤ n) n)
    {m : ℕ} (hm : m ≤ s ∨ s + k ≤ m) :
    Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m} ↦
        realRows (applyBlockMatrix s hsk U B) i.1) =
      Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m} ↦ realRows B i.1) := by
  have hunit : IsUnit U.det := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU with h1 | h1
    · rw [h1]; exact isUnit_one
    · rw [h1]; exact isUnit_neg_one
  have hinv_l : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hunit
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    dsimp only
    by_cases hmem : s ≤ i.val ∧ i.val < s + k
    · have hsk_m : s + k ≤ m := hm.resolve_left (by omega)
      let t : Fin k := ⟨i.val - s, by omega⟩
      have hi_eq : i = ⟨s + t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [hi_eq, realRows_applyBlockMatrix_of_mem]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨⟨s + r.val, by omega⟩, by dsimp; omega⟩, rfl⟩)
    · rw [realRows_eq_intToEuclidean, rows_applyBlockMatrix_of_not_mem s hsk U B hmem,
        ← realRows_eq_intToEuclidean]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    dsimp only
    by_cases hmem : s ≤ i.val ∧ i.val < s + k
    · have hsk_m : s + k ≤ m := hm.resolve_left (by omega)
      let t : Fin k := ⟨i.val - s, by omega⟩
      have hrec : realRows B i =
          ∑ r : Fin k, U⁻¹ t r • realRows (applyBlockMatrix s hsk U B) ⟨s + r.val, by omega⟩ := by
        simp_rw [realRows_applyBlockMatrix_of_mem, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single t]
        · rw [← Finset.sum_smul]
          have h1 : ∑ r : Fin k, U⁻¹ t r * U r t = 1 := by
            have := congrArg (fun M : Matrix (Fin k) (Fin k) ℤ ↦ M t t) hinv_l
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
          rw [h1, one_smul]; congr 1; ext; dsimp [t]; omega
        · intro r' _ hr'
          rw [← Finset.sum_smul]
          have h0 : ∑ r : Fin k, U⁻¹ t r * U r r' = 0 := by
            have := congrArg (fun M : Matrix (Fin k) (Fin k) ℤ ↦ M t r') hinv_l
            simpa [Matrix.mul_apply, Matrix.one_apply, hr'.symm] using this
          rw [h0, zero_smul]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      rw [hrec]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨⟨s + r.val, by omega⟩, by dsimp; omega⟩, rfl⟩)
    · have heq : realRows B i = realRows (applyBlockMatrix s hsk U B) i := by
        rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean,
          rows_applyBlockMatrix_of_not_mem s hsk U B hmem]
      rw [heq]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- Integer Gram determinant of the first `m` rows of `B`: equals `∏_{i < m} ‖b*ᵢ‖²`. -/
noncomputable def prefixGramDet {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (B : Vector (Vector ℤ n) n) : ℕ :=
  (Matrix.of fun i j : Fin m ↦
    dotProduct (rows B ⟨i.val, by omega⟩) (rows B ⟨j.val, by omega⟩)).det.natAbs

/-- Real cast of `prefixGramDet` equals `∏_{i < m} ‖b*ᵢ‖²`. -/
theorem prefixGramDet_cast {n : ℕ} (m : ℕ) (hm : m ≤ n) (B : Vector (Vector ℤ n) n) :
    (prefixGramDet m hm B : ℝ) =
      ∏ i : Fin m, ‖gramSchmidt ℝ (realRows B) ⟨i.val, by omega⟩‖ ^ 2 := by
  let sub : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ realRows B ⟨i.val, by omega⟩
  have hgram : Matrix.gram ℝ sub =
      (Matrix.of fun i j : Fin m ↦
        dotProduct (rows B ⟨i.val, by omega⟩) (rows B ⟨j.val, by omega⟩)).map
          (Int.castRingHom ℝ) := by
    ext i j
    simp [Matrix.gram_apply, sub, inner_realRows]
  have hgs_eq : ∀ i : Fin m,
      gramSchmidt ℝ sub i = gramSchmidt ℝ (realRows B) ⟨i.val, by omega⟩ := by
    intro i
    exact gramSchmidt_comp (𝕜 := ℝ) (realRows B)
      (e := fun j : Fin m ↦ (⟨j.val, by omega⟩ : Fin n))
      (fun _ _ hab ↦ Fin.mk_lt_mk.mpr hab)
      (by rintro a b hba ⟨j, rfl⟩; have : b.val ≤ j.val := hba; exact ⟨⟨b.val, by omega⟩, rfl⟩) i
  have hdet_eq : ((Matrix.of fun i j : Fin m ↦
      dotProduct (rows B ⟨i.val, by omega⟩) (rows B ⟨j.val, by omega⟩)).det : ℝ) =
      ∏ i : Fin m, ‖gramSchmidt ℝ (realRows B) ⟨i.val, by omega⟩‖ ^ 2 := by
    have h1 := det_gram_eq_prod_norm_gramSchmidt_sq (𝕜 := ℝ) sub
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [hgram, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast] at h1
    rw [h1]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hgs_eq i]
  have hnonneg : (0 : ℝ) ≤ ((Matrix.of fun i j : Fin m ↦
      dotProduct (rows B ⟨i.val, by omega⟩) (rows B ⟨j.val, by omega⟩)).det : ℝ) := by
    rw [hdet_eq]
    exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hnonnegZ : 0 ≤ (Matrix.of fun i j : Fin m ↦
      dotProduct (rows B ⟨i.val, by omega⟩) (rows B ⟨j.val, by omega⟩)).det := by
    exact_mod_cast hnonneg
  unfold prefixGramDet
  have hcast : (((Matrix.of fun i j : Fin m ↦
      dotProduct (rows B ⟨i.val, by omega⟩) (rows B ⟨j.val, by omega⟩)).det.natAbs : ℕ) : ℤ) =
      (Matrix.of fun i j : Fin m ↦
        dotProduct (rows B ⟨i.val, by omega⟩) (rows B ⟨j.val, by omega⟩)).det :=
    Int.natAbs_of_nonneg hnonnegZ
  have hcastR : (((Matrix.of fun i j : Fin m ↦
      dotProduct (rows B ⟨i.val, by omega⟩) (rows B ⟨j.val, by omega⟩)).det.natAbs : ℕ) : ℝ) =
      ((Matrix.of fun i j : Fin m ↦
        dotProduct (rows B ⟨i.val, by omega⟩) (rows B ⟨j.val, by omega⟩)).det : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), hcast]
  rw [hcastR, hdet_eq]

/-- `prefixGramDet` is strictly positive for linearly independent rows. -/
theorem prefixGramDet_pos {n : ℕ} (m : ℕ) (hm : m ≤ n)
    {B : Vector (Vector ℤ n) n} (hB : LinearIndependent ℝ (realRows B)) :
    0 < prefixGramDet m hm B := by
  have h := prefixGramDet_cast m hm B
  have hpos : (0 : ℝ) < (prefixGramDet m hm B : ℝ) := by
    rw [h]
    exact Finset.prod_pos fun i _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero _ hB))
  exact Nat.cast_pos.mp hpos

/-- `prefixGramDet` depends only on the `m`-prefix `ℤ`-span. -/
theorem prefixGramDet_eq_of_span_prefix_eq {n : ℕ} (m : ℕ) (hm : m ≤ n)
    {B B' : Vector (Vector ℤ n) n} (hB : LinearIndependent ℝ (realRows B))
    (hspan : Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m} ↦ realRows B' i.1) =
      Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m} ↦ realRows B i.1)) :
    prefixGramDet m hm B' = prefixGramDet m hm B := by
  let subB : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ realRows B ⟨i.val, by omega⟩
  let subB' : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ realRows B' ⟨i.val, by omega⟩
  have hspan_m : Submodule.span ℤ (Set.range subB') = Submodule.span ℤ (Set.range subB) := by
    have hr : ∀ C : Vector (Vector ℤ n) n,
        Set.range (fun i : Fin m ↦ realRows C ⟨i.val, by omega⟩) =
          Set.range (fun i : {i : Fin n // i.val < m} ↦ realRows C i.1) := by
      intro C; ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨⟨i.val, by omega⟩, i.isLt⟩, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩
    change Submodule.span ℤ (Set.range fun i : Fin m ↦ realRows B' ⟨i.val, by omega⟩) =
      Submodule.span ℤ (Set.range fun i : Fin m ↦ realRows B ⟨i.val, by omega⟩)
    rw [hr B', hr B, hspan]
  have hex_U : ∀ i : Fin m, ∃ u : Fin m → ℤ, ∑ k : Fin m, u k • subB k = subB' i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan_m ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hex_V : ∀ i : Fin m, ∃ v : Fin m → ℤ, ∑ k : Fin m, v k • subB' k = subB i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan_m.symm ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose U hU using hex_U
  choose V hV using hex_V
  let Um : Matrix (Fin m) (Fin m) ℤ := Matrix.of U
  let Vm : Matrix (Fin m) (Fin m) ℤ := Matrix.of V
  have hgram_rel : Matrix.gram ℝ subB' =
      Um.map (Int.castRingHom ℝ) * Matrix.gram ℝ subB * (Um.map (Int.castRingHom ℝ))ᵀ := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      eq_intCast, Um, Matrix.of_apply]
    rw [← hU i, ← hU j, sum_inner]
    simp_rw [inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    ring
  have hVU_id : Vm * Um = 1 := by
    have hli_sub : LinearIndependent ℝ subB :=
      hB.comp (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin n)) (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; exact this))
    ext i j
    have hi : ∑ r : Fin m, (∑ a : Fin m, V i a * U a r) • subB r = subB i := by
      have h1 := hV i
      simp_rw [← hU, Finset.smul_sum, smul_smul] at h1
      rw [Finset.sum_comm] at h1
      simpa [Finset.sum_smul] using h1
    have hsub0 : ∑ r : Fin m, ((∑ a : Fin m, V i a * U a r : ℤ) - (if r = i then 1 else 0) : ℝ) •
        subB r = 0 := by
      have hsub : (∑ r : Fin m, (∑ a : Fin m, V i a * U a r) • subB r) - subB i = 0 :=
        sub_eq_zero.mpr hi
      rw [← hsub, sub_eq_add_neg]
      simp_rw [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul ℝ]
      rw [sub_eq_add_neg]
      congr 1
      rw [neg_inj, Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [hri]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hzero := Fintype.linearIndependent_iff.mp hli_sub _ hsub0 j
    have hcast : ((∑ a : Fin m, V i a * U a j : ℤ) : ℝ) =
        (((if j = i then (1 : ℤ) else 0) : ℤ) : ℝ) := by
      have := sub_eq_zero.mp hzero
      split_ifs with hji
      · simpa [hji] using this
      · simpa [hji] using this
    have hint : (∑ a : Fin m, V i a * U a j : ℤ) = if j = i then 1 else 0 :=
      Int.cast_injective (α := ℝ) hcast
    simpa [Vm, Um, Matrix.mul_apply, Matrix.one_apply, eq_comm] using hint
  have hdet_VU : Vm.det * Um.det = 1 := by rw [← Matrix.det_mul, hVU_id, Matrix.det_one]
  have hUdet_sq : (Um.det : ℝ) ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_VU with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hdet_gram_eq : (Matrix.gram ℝ subB').det = (Matrix.gram ℝ subB).det := by
    rw [hgram_rel, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
    have : (Um.det : ℝ) * (Matrix.gram ℝ subB).det * (Um.det : ℝ) =
        (Um.det : ℝ) ^ 2 * (Matrix.gram ℝ subB).det := by ring
    rw [this, hUdet_sq, one_mul]
  have h1 := prefixGramDet_cast m hm B
  have h2 := prefixGramDet_cast m hm B'
  have hg1 : (Matrix.gram ℝ subB).det = (prefixGramDet m hm B : ℝ) := by
    rw [det_gram_eq_prod_norm_gramSchmidt_sq (𝕜 := ℝ), h1]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcomp := gramSchmidt_comp (𝕜 := ℝ) (realRows B)
      (e := fun j : Fin m ↦ (⟨j.val, by omega⟩ : Fin n))
      (fun _ _ hab ↦ Fin.mk_lt_mk.mpr hab)
      (by rintro a b hba ⟨j, rfl⟩; have : b.val ≤ j.val := hba; exact ⟨⟨b.val, by omega⟩, rfl⟩) i
    rw [show subB = realRows B ∘ fun j : Fin m ↦ (⟨j.val, by omega⟩ : Fin n) from rfl, hcomp]
  have hg2 : (Matrix.gram ℝ subB').det = (prefixGramDet m hm B' : ℝ) := by
    rw [det_gram_eq_prod_norm_gramSchmidt_sq (𝕜 := ℝ), h2]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcomp := gramSchmidt_comp (𝕜 := ℝ) (realRows B')
      (e := fun j : Fin m ↦ (⟨j.val, by omega⟩ : Fin n))
      (fun _ _ hab ↦ Fin.mk_lt_mk.mpr hab)
      (by rintro a b hba ⟨j, rfl⟩; have : b.val ≤ j.val := hba; exact ⟨⟨b.val, by omega⟩, rfl⟩) i
    rw [show subB' = realRows B' ∘ fun j : Fin m ↦ (⟨j.val, by omega⟩ : Fin n) from rfl, hcomp]
  have heqR : (prefixGramDet m hm B' : ℝ) = (prefixGramDet m hm B : ℝ) := by linarith
  exact_mod_cast heqR

/-- Full orthonormal Gram–Schmidt basis `i ↦ ‖b*ᵢ‖⁻¹ • b*ᵢ` of `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def gsoOrthonormalBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  have hu_orth : Orthonormal ℝ (fun i : Fin n ↦ (‖gramSchmidt ℝ b i‖⁻¹) • gramSchmidt ℝ b i) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hpos := norm_pos_iff.mpr (gramSchmidt_ne_zero i hb)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    · dsimp only
      rw [inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℝ b hij, mul_zero, mul_zero]
  OrthonormalBasis.mkOfOrthogonalEqBot hu_orth (by
    rw [Submodule.orthogonal_eq_bot_iff]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hu_orth.linearIndependent]; simp)

private theorem gsoOrthonormalBasis_apply {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (i : Fin n) :
    gsoOrthonormalBasis hb i = (‖gramSchmidt ℝ b i‖⁻¹) • gramSchmidt ℝ b i := by
  unfold gsoOrthonormalBasis
  exact congr_fun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk _ _) i

/-- When `U` is applied to `[s, s + k)` of `B`, the orthogonal projections `π_s(b'_{s+t})` equal
`∑_r U_{t, r} · π_s(b_{s+r})`, i.e., `projBlockBasis B' s k` is orthogonally equivalent to
`U · projBlockBasis B s k` (same norm for every integer combination, same dual norm for every
integer combination). -/
theorem norm_sum_projBlockBasis_applyBlockMatrix {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : |U.det| = 1) {B : Vector (Vector ℤ n) n}
    (hB : LinearIndependent ℝ (realRows B)) (c : Fin k → ℤ) :
    ‖∑ t : Fin k, c t • projBlockBasis (realRows (applyBlockMatrix s hsk U B)) s k hsk t‖ =
      ‖∑ r : Fin k, (∑ t : Fin k, c t * U t r) • projBlockBasis (realRows B) s k hsk r‖ := by
  let B' := applyBlockMatrix s hsk U B
  have hB' := linearIndependent_applyBlockMatrix s hsk hU hB
  -- Both vectors have squared norm equal to `‖π_s(v)‖²`, where
  -- `v = ∑_t c_t b'_{s+t} = ∑_r d_r b_{s+r}` and `π_s` is the orthogonal projection onto
  -- `(span ℝ {b_0, ..., b_{s-1}})ᗮ`, which is the same subspace for `B` and `B'` because `B` and
  -- `B'` agree on `< s`.
  let d : Fin k → ℤ := fun r ↦ ∑ t : Fin k, c t * U t r
  let v : EuclideanSpace ℝ (Fin n) := ∑ t : Fin k, c t • realRows B' ⟨s + t.val, by omega⟩
  have hv_eq : v = ∑ r : Fin k, d r • realRows B ⟨s + r.val, by omega⟩ := by
    simp only [v, B', realRows_applyBlockMatrix_of_mem, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_smul]
  have hnorm_formula : ∀ (C : Vector (Vector ℤ n) n) (hC : LinearIndependent ℝ (realRows C))
      (coeff : Fin k → ℤ),
      ‖∑ t : Fin k, coeff t • projBlockBasis (realRows C) s k hsk t‖ ^ 2 =
        ‖∑ t : Fin k, coeff t • realRows C ⟨s + t.val, by omega⟩‖ ^ 2 -
          ∑ m : Fin s, (inner ℝ (∑ t : Fin k, coeff t • realRows C ⟨s + t.val, by omega⟩)
            ((‖gramSchmidt ℝ (realRows C) ⟨m.val, by omega⟩‖⁻¹) •
              gramSchmidt ℝ (realRows C) ⟨m.val, by omega⟩)) ^ 2 := by
    intro C hC coeff
    let x : EuclideanSpace ℝ (Fin n) := ∑ t : Fin k, coeff t • realRows C ⟨s + t.val, by omega⟩
    let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
      (‖gramSchmidt ℝ (realRows C) i‖⁻¹) • gramSchmidt ℝ (realRows C) i
    let ob := gsoOrthonormalBasis hC
    have hparseval : ‖x‖ ^ 2 = ∑ i : Fin n, (inner ℝ x (u i)) ^ 2 := by
      have h1 := ob.sum_sq_norm_inner_right x
      have hob : ∀ i : Fin n, ob i = u i := fun i ↦ gsoOrthonormalBasis_apply hC i
      simpa [hob, Real.norm_eq_abs, sq_abs, real_inner_comm] using h1.symm
    have hzero_hi : ∀ i : Fin n, s + k ≤ i.val → inner ℝ x (u i) = 0 := by
      intro i hi
      rw [sum_inner]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
        real_inner_comm]
      have hlt : (⟨s + t.val, by omega⟩ : Fin n) < i := Fin.mk_lt_mk.mpr (by omega)
      rw [gramSchmidt_inv_triangular ℝ (realRows C) hlt, mul_zero, mul_zero]
    have hsplit : ∑ i : Fin n, (inner ℝ x (u i)) ^ 2 =
        (∑ m : Fin s, (inner ℝ x (u ⟨m.val, by omega⟩)) ^ 2) +
          ∑ j : Fin k, (inner ℝ x (u ⟨s + j.val, by omega⟩)) ^ 2 := by
      let S1 : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < s
      let S2 : Finset (Fin n) := Finset.univ.filter fun i ↦ s ≤ i.val ∧ i.val < s + k
      have hsub : S1 ∪ S2 ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        rw [Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin s))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := s)) h)
          · intro m _; exact ⟨⟨m.val, by omega⟩, by simp [S1], rfl⟩
          · intro i _; rfl
        · refine Finset.sum_bij (fun i hi ↦ (⟨i.val - s, by
              have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            have := (Finset.mem_filter.mp ha).2
            have := (Finset.mem_filter.mp hb).2
            have := congrArg Fin.val h; dsimp at this
            exact Fin.ext (by omega)
          · intro j _
            exact ⟨⟨s + j.val, by omega⟩,
              by simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
              by ext; dsimp; omega⟩
          · intro i hi
            have := (Finset.mem_filter.mp hi).2
            congr 3; ext; dsimp; omega
      · intro i _ hi
        simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hzero_hi i (by omega), zero_pow two_ne_zero]
    have hlhs : ‖∑ t : Fin k, coeff t • projBlockBasis (realRows C) s k hsk t‖ ^ 2 =
        ∑ j : Fin k, (inner ℝ x (u ⟨s + j.val, by omega⟩)) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [x, sum_inner, PiLp.smul_apply, zsmul_eq_mul,
        projBlockBasis_apply, gsoFrame_eq, u]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, RCLike.conj_to_real]
    linarith
  have h1 := hnorm_formula B' hB' c
  have h2 := hnorm_formula B hB d
  have hsum_eq :
      ∑ m : Fin s, (inner ℝ v
          ((‖gramSchmidt ℝ (realRows B') ⟨m.val, by omega⟩‖⁻¹) •
            gramSchmidt ℝ (realRows B') ⟨m.val, by omega⟩)) ^ 2 =
        ∑ m : Fin s, (inner ℝ v
          ((‖gramSchmidt ℝ (realRows B) ⟨m.val, by omega⟩‖⁻¹) •
            gramSchmidt ℝ (realRows B) ⟨m.val, by omega⟩)) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [gramSchmidt_applyBlockMatrix_lt s hsk U B m.isLt]
  have hsq : ‖∑ t : Fin k, c t • projBlockBasis (realRows B') s k hsk t‖ ^ 2 =
      ‖∑ r : Fin k, d r • projBlockBasis (realRows B) s k hsk r‖ ^ 2 := by
    rw [h1, h2]
    change ‖v‖ ^ 2 - _ = _
    rw [← hv_eq, hsum_eq]
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

/-- Isometric embedding of `EuclideanSpace ℝ (Fin k)` into `EuclideanSpace ℝ (Fin n)` via the
orthonormal Gram–Schmidt frame `gsoFrame b s k hsk`. -/
noncomputable def gsoEmbed {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := ∑ t : Fin k, v t • gsoFrame b s k hsk t
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by simp [add_smul]
  map_smul' r v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by simp [mul_smul]

/-- Evaluation formula for `gsoEmbed`. -/
theorem gsoEmbed_apply {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) (v : EuclideanSpace ℝ (Fin k)) :
    gsoEmbed b s k hsk v = ∑ t : Fin k, v t • gsoFrame b s k hsk t := by rfl

/-- Orthonormality of `gsoFrame`. -/
theorem inner_gsoFrame {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) (i j : Fin k) :
    inner ℝ (gsoFrame b s k hsk i) (gsoFrame b s k hsk j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, gsoFrame_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖gramSchmidt ℝ b ⟨s + i.val, by omega⟩‖ :=
      norm_pos_iff.mpr (gramSchmidt_ne_zero _ hb)
    field_simp [hpos.ne']
  · simp only [hij, ↓reduceIte, gsoFrame_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hne : (⟨s + i.val, by omega⟩ : Fin n) ≠ ⟨s + j.val, by omega⟩ := by
      intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
    rw [gramSchmidt_orthogonal ℝ b hne, mul_zero, mul_zero]

/-- `gsoEmbed` preserves inner products. -/
theorem inner_gsoEmbed {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) (u v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (gsoEmbed b s k hsk u) (gsoEmbed b s k hsk v) = inner ℝ u v := by
  simp only [gsoEmbed, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_gsoFrame hb s k hsk i i]
    simp [mul_comm]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_gsoFrame hb s k hsk j i]
    simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `gsoEmbed` preserves norms. -/
theorem norm_gsoEmbed {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) (u : EuclideanSpace ℝ (Fin k)) :
    ‖gsoEmbed b s k hsk u‖ = ‖u‖ := by
  have hsq : ‖gsoEmbed b s k hsk u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_gsoEmbed hb s k hsk]
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

/-- The coordinate adjoint `π_W` projecting `ℝ^n` onto `ℝ^k` via `gsoFrame b s k hsk`. -/
noncomputable def gsoProj {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 fun j : Fin k ↦ inner ℝ x (gsoFrame b s k hsk j)
  map_add' x y := by ext j; simp [inner_add_left]
  map_smul' r x := by ext j; simp [inner_smul_left]

/-- Coordinate evaluation formula for `gsoProj`. -/
theorem gsoProj_apply {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) (x : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    gsoProj b s k hsk x j = inner ℝ x (gsoFrame b s k hsk j) := by rfl

/-- Applying `gsoProj` to `b_{s+i}` gives `projBlockBasis b s k hsk i`. -/
theorem gsoProj_self_eq_projBlockBasis {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) (i : Fin k) :
    gsoProj b s k hsk (b ⟨s + i.val, by omega⟩) = projBlockBasis b s k hsk i := by
  ext j
  rw [gsoProj_apply, projBlockBasis_apply]

/-- `gsoProj` is a left inverse to `gsoEmbed`. -/
theorem gsoProj_comp_gsoEmbed {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) (u : EuclideanSpace ℝ (Fin k)) :
    gsoProj b s k hsk (gsoEmbed b s k hsk u) = u := by
  ext j
  simp only [gsoProj, gsoEmbed, LinearMap.coe_mk, AddHom.coe_mk, sum_inner]
  rw [Finset.sum_eq_single j]
  · rw [inner_smul_left, RCLike.conj_to_real, inner_gsoFrame hb s k hsk j j]
    simp
  · intro i _ hij
    rw [inner_smul_left, RCLike.conj_to_real, inner_gsoFrame hb s k hsk i j]
    simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- `gsoProj` annihilates basis vectors with index `< s`. -/
theorem gsoProj_apply_lt_eq_zero {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (s k : ℕ) (hsk : s + k ≤ n) {i : Fin n} (hi : i.val < s) :
    gsoProj b s k hsk (b i) = 0 := by
  ext j
  simp only [gsoProj, LinearMap.coe_mk, AddHom.coe_mk, gsoFrame_eq, inner_smul_right,
    PiLp.zero_apply]
  have hlt : i < ⟨s + j.val, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  rw [real_inner_comm, gramSchmidt_inv_triangular ℝ b hlt, mul_zero]

/-- `gsoEmbed ∘ gsoProj` is the identity on `(prefix s)ᗮ ∩ prefix (s+k)`. -/
theorem gsoEmbed_gsoProj_eq_self_of_mem {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx_span : x ∈ Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ b i.1))
    (hx_orth : ∀ i : Fin n, i.val < s → inner ℝ (b i) x = 0) :
    gsoEmbed b s k hsk (gsoProj b s k hsk x) = x := by
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    (‖gramSchmidt ℝ b i‖⁻¹) • gramSchmidt ℝ b i
  let ob := gsoOrthonormalBasis hb
  have hob : ∀ i : Fin n, ob i = u i := fun i ↦ gsoOrthonormalBasis_apply hb i
  have hsum := (ob.sum_repr' x).symm
  have hinner_lt : ∀ i : Fin n, i.val < s → inner ℝ (u i) x = 0 := by
    intro i hi
    have hmem : gramSchmidt ℝ b i ∈ Submodule.span ℝ (b '' Set.Iic i) :=
      gramSchmidt_mem_span ℝ b (le_refl i)
    have h0 : inner ℝ (gramSchmidt ℝ b i) x = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmem
      rintro _ ⟨j, hj, rfl⟩
      exact hx_orth j (lt_of_le_of_lt hj hi)
    rw [show u i = (‖gramSchmidt ℝ b i‖⁻¹) • gramSchmidt ℝ b i from rfl,
      inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
  have hinner_ge : ∀ i : Fin n, s + k ≤ i.val → inner ℝ (u i) x = 0 := by
    intro i hi
    have h0 : inner ℝ (gramSchmidt ℝ b i) x = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun a c _ _ ha hc ↦ by rw [inner_add_right, ha, hc, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hx_span
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact gramSchmidt_inv_triangular ℝ b (Fin.mk_lt_mk.mpr (by omega))
    rw [show u i = (‖gramSchmidt ℝ b i‖⁻¹) • gramSchmidt ℝ b i from rfl,
      inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
  conv_rhs => rw [hsum]
  simp only [gsoEmbed, gsoProj, LinearMap.coe_mk, AddHom.coe_mk]
  have hsub : (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val ∧ i.val < s + k) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun t _ ↦ (⟨s + t.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro t _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val - s, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro t _
      rw [hob, real_inner_comm]
      simp only [gsoFrame_eq, u]
  · intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hob]
    by_cases hlt : i.val < s
    · rw [hinner_lt i hlt, zero_smul]
    · rw [hinner_ge i (by omega), zero_smul]

/-- Master invariance lemma for projected block lattices: if two linearly independent bases `b, b'`
have the same `ℤ`-span on `< s` and the same `ℤ`-span on `< s + k`, then there is a linear
isometry `Q` of `EuclideanSpace ℝ (Fin k)` mapping `L_b` onto `L_{b'}` and `L_b†` onto `L_{b'}†`,
so both primal and dual first minima `λ₁` agree. -/
theorem minimum_projBlockBasis_eq_of_span_prefix {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n)
    {b b' : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (hb' : LinearIndependent ℝ b')
    (hpref_s : Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < s} ↦ b' i.1) =
      Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < s} ↦ b i.1))
    (hpref_sk : Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ b' i.1) =
      Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ b i.1)) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (projBlockBasis b' s k hsk))) =
        ZLattice.minimum (Submodule.span ℤ (Set.range (projBlockBasis b s k hsk))) ∧
      ZLattice.minimum (Submodule.span ℤ (Set.range (revDualBasis (projBlockBasis b' s k hsk)))) =
        ZLattice.minimum
          (Submodule.span ℤ (Set.range (revDualBasis (projBlockBasis b s k hsk)))) := by
  -- Real span equality from `ℤ`-span equality.
  have hspanR_of_Z : ∀ (m : ℕ),
      Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m} ↦ b' i.1) =
        Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m} ↦ b i.1) →
      Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < m} ↦ b' i.1) =
        Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < m} ↦ b i.1) := by
    intro m hZ
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hmem : b' i.1 ∈ Submodule.span ℤ (Set.range fun j : {j : Fin n // j.val < m} ↦ b j.1) :=
        hZ ▸ Submodule.subset_span ⟨i, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      rw [← hc]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hmem : b i.1 ∈ Submodule.span ℤ (Set.range fun j : {j : Fin n // j.val < m} ↦ b' j.1) :=
        hZ.symm ▸ Submodule.subset_span ⟨i, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      rw [← hc]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hRs := hspanR_of_Z s hpref_s
  have hRsk := hspanR_of_Z (s + k) hpref_sk
  let Q : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (gsoProj b' s k hsk).comp (gsoEmbed b s k hsk)
  let Qinv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (gsoProj b s k hsk).comp (gsoEmbed b' s k hsk)
  have hmem_W : ∀ (f : Fin n → EuclideanSpace ℝ (Fin n)) (hf : LinearIndependent ℝ f)
      (u : EuclideanSpace ℝ (Fin k)),
      gsoEmbed f s k hsk u ∈
          Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ f i.1) ∧
      ∀ i : Fin n, i.val < s → inner ℝ (f i) (gsoEmbed f s k hsk u) = 0 := by
    intro f _ u
    constructor
    · rw [gsoEmbed_apply]
      refine Submodule.sum_mem _ fun t _ ↦ ?_
      rw [gsoFrame_eq]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      have hgm := gramSchmidt_mem_span ℝ f (le_refl (⟨s + t.val, by omega⟩ : Fin n))
      refine Submodule.span_mono ?_ hgm
      rintro _ ⟨j, hj, rfl⟩
      have hj_lt : j.val < s + k := by
        have : j.val ≤ s + t.val := hj
        omega
      exact ⟨⟨j, hj_lt⟩, rfl⟩
    · intro i hi
      simp only [gsoEmbed, LinearMap.coe_mk, AddHom.coe_mk, inner_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [inner_smul_right, gsoFrame_eq, inner_smul_right, real_inner_comm,
        gramSchmidt_inv_triangular ℝ f (Fin.mk_lt_mk.mpr (by omega)), mul_zero, mul_zero]
  have horth_transfer : ∀ (x : EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n, i.val < s → inner ℝ (b i) x = 0) →
      ∀ i : Fin n, i.val < s → inner ℝ (b' i) x = 0 := by
    intro x hx i hi
    have hmem : b' i ∈ Submodule.span ℝ (Set.range fun j : {j : Fin n // j.val < s} ↦ b j.1) :=
      hRs ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmem
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact hx j hj
  have horth_transfer' : ∀ (x : EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n, i.val < s → inner ℝ (b' i) x = 0) →
      ∀ i : Fin n, i.val < s → inner ℝ (b i) x = 0 := by
    intro x hx i hi
    have hmem : b i ∈ Submodule.span ℝ (Set.range fun j : {j : Fin n // j.val < s} ↦ b' j.1) :=
      hRs.symm ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmem
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact hx j hj
  have hQ_embed : ∀ u : EuclideanSpace ℝ (Fin k),
      gsoEmbed b' s k hsk (Q u) = gsoEmbed b s k hsk u := by
    intro u
    obtain ⟨hsp, hor⟩ := hmem_W b hb u
    exact gsoEmbed_gsoProj_eq_self_of_mem hb' s k hsk (hRsk.symm ▸ hsp) (horth_transfer _ hor)
  have hQinv_embed : ∀ u : EuclideanSpace ℝ (Fin k),
      gsoEmbed b s k hsk (Qinv u) = gsoEmbed b' s k hsk u := by
    intro u
    obtain ⟨hsp, hor⟩ := hmem_W b' hb' u
    exact gsoEmbed_gsoProj_eq_self_of_mem hb s k hsk (hRsk ▸ hsp) (horth_transfer' _ hor)
  have hQ_inner : ∀ u v, inner ℝ (Q u) (Q v) = inner ℝ u v := fun u v ↦ by
    rw [← inner_gsoEmbed hb' s k hsk, hQ_embed, hQ_embed, inner_gsoEmbed hb s k hsk]
  have hQ_norm : ∀ u, ‖Q u‖ = ‖u‖ := fun u ↦ by
    rw [← norm_gsoEmbed hb' s k hsk, hQ_embed, norm_gsoEmbed hb s k hsk]
  have hQinv_Q : ∀ u, Qinv (Q u) = u := fun u ↦ by
    simp only [Qinv, LinearMap.comp_apply, hQ_embed, gsoProj_comp_gsoEmbed hb s k hsk]
  have hQ_Qinv : ∀ u, Q (Qinv u) = u := fun u ↦ by
    simp only [Q, LinearMap.comp_apply, hQinv_embed, gsoProj_comp_gsoEmbed hb' s k hsk]
  -- Show `Q` maps `L_b` onto `L_{b'}`.
  have hproj_span : ∀ (f : Fin n → EuclideanSpace ℝ (Fin n)),
      Submodule.span ℤ (Set.range (projBlockBasis f s k hsk)) =
        Submodule.map ((gsoProj f s k hsk).restrictScalars ℤ)
          (Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ f i.1)) := by
    intro f
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨f ⟨s + t.val, by omega⟩,
        Submodule.subset_span ⟨⟨⟨s + t.val, by omega⟩, by dsimp; omega⟩, rfl⟩,
        gsoProj_self_eq_projBlockBasis f s k hsk t⟩
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, Submodule.mem_comap]
      by_cases his : i.val < s
      · change gsoProj f s k hsk (f i) ∈ _
        rw [gsoProj_apply_lt_eq_zero s k hsk his]
        exact Submodule.zero_mem _
      · change gsoProj f s k hsk (f i) ∈ _
        let t : Fin k := ⟨i.val - s, by omega⟩
        have hi_eq : i = ⟨s + t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        rw [hi_eq, gsoProj_self_eq_projBlockBasis]
        exact Submodule.subset_span ⟨t, rfl⟩
  have hQ_proj : ∀ x ∈ Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ b i.1),
      Q (gsoProj b s k hsk x) = gsoProj b' s k hsk x := by
    intro x hx
    have hsub : x - gsoEmbed b s k hsk (gsoProj b s k hsk x) ∈
        Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s} ↦ b i.1) := by
      -- Check orthogonality to `gsoFrame`.
      have horth_k : ∀ t : Fin k,
          inner ℝ (x - gsoEmbed b s k hsk (gsoProj b s k hsk x)) (gsoFrame b s k hsk t) = 0 := by
        intro t
        rw [inner_sub_left]
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v t)
          (gsoProj_comp_gsoEmbed hb s k hsk (gsoProj b s k hsk x))
        exact sub_eq_zero.mpr h1.symm
      -- Show `x - gsoEmbed (gsoProj x)` lies in `span {b_0, ..., b_{s-1}}` using the GSO basis.
      let y := x - gsoEmbed b s k hsk (gsoProj b s k hsk x)
      have hy_span :
          y ∈ Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ b i.1) :=
        Submodule.sub_mem _ hx (hmem_W b hb _).1
      -- Expand `y` in the orthonormal GSO basis of `ℝ^n`: all coords `≥ s` vanish!
      let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
        (‖gramSchmidt ℝ b i‖⁻¹) • gramSchmidt ℝ b i
      let ob := gsoOrthonormalBasis hb
      have hob : ∀ i : Fin n, ob i = u i := fun i ↦ gsoOrthonormalBasis_apply hb i
      change y ∈ _
      rw [← ob.sum_repr' y]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [hob]
      by_cases his : i.val < s
      · refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
        refine Submodule.span_mono ?_ (gramSchmidt_mem_span ℝ b (le_refl i))
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨⟨j, lt_of_le_of_lt hj his⟩, rfl⟩
      · have h0 : inner ℝ (u i) y = 0 := by
          by_cases hik : i.val < s + k
          · rw [real_inner_comm]
            have h := horth_k ⟨i.val - s, by omega⟩
            have hi_eq : (⟨s + (i.val - s), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
            simpa [gsoFrame_eq, u, hi_eq] using h
          · have h0' : inner ℝ (gramSchmidt ℝ b i) y = 0 := by
              refine Submodule.span_induction ?_ (by simp)
                (fun a c _ _ ha hc ↦ by rw [inner_add_right, ha, hc, add_zero])
                (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy_span
              rintro _ ⟨⟨j, hj⟩, rfl⟩
              exact gramSchmidt_inv_triangular ℝ b (Fin.mk_lt_mk.mpr (by omega))
            rw [show u i = (‖gramSchmidt ℝ b i‖⁻¹) • gramSchmidt ℝ b i from rfl,
              inner_smul_left, RCLike.conj_to_real, h0', mul_zero]
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
    have hproj'_zero : gsoProj b' s k hsk (x - gsoEmbed b s k hsk (gsoProj b s k hsk x)) = 0 := by
      have hmem' : x - gsoEmbed b s k hsk (gsoProj b s k hsk x) ∈
          Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s} ↦ b' i.1) := hRs.symm ▸ hsub
      refine Submodule.span_induction ?_ (by simp)
        (fun a c _ _ ha hc ↦ by rw [map_add, ha, hc, add_zero])
        (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hmem'
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact gsoProj_apply_lt_eq_zero s k hsk hi
    rw [map_sub, sub_eq_zero] at hproj'_zero
    exact hproj'_zero.symm
  have hQ_maps : ∀ u : EuclideanSpace ℝ (Fin k),
      u ∈ Submodule.span ℤ (Set.range (projBlockBasis b s k hsk)) ↔
        Q u ∈ Submodule.span ℤ (Set.range (projBlockBasis b' s k hsk)) := by
    intro u
    rw [hproj_span b, hproj_span b', Submodule.mem_map, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hpref_sk.symm ▸ hx, ?_⟩
      have hxR : x ∈ Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ b i.1) := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        rcases hx with ⟨c, rfl⟩
        exact Submodule.sum_mem _ fun i _ ↦ by
          rw [← Int.cast_smul_eq_zsmul ℝ]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact (hQ_proj x hxR).symm
    · rintro ⟨x, hx, hxq⟩
      have hx_b : x ∈ Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ b i.1) :=
        hpref_sk ▸ hx
      have hxR : x ∈ Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s + k} ↦ b i.1) := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hx_b
        rcases hx_b with ⟨c, rfl⟩
        exact Submodule.sum_mem _ fun i _ ↦ by
          rw [← Int.cast_smul_eq_zsmul ℝ]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      refine ⟨x, hx_b, ?_⟩
      have h1 : Q (gsoProj b s k hsk x) = Q u := (hQ_proj x hxR).trans hxq
      have h2 := congrArg Qinv h1
      rwa [hQinv_Q, hQinv_Q] at h2
  have hQ_maps_dual : ∀ y : EuclideanSpace ℝ (Fin k),
      y ∈ Submodule.span ℤ (Set.range (revDualBasis (projBlockBasis b s k hsk))) ↔
        Q y ∈ Submodule.span ℤ (Set.range (revDualBasis (projBlockBasis b' s k hsk))) := by
    intro y
    rw [span_revDualBasis_eq_dualSubmodule (linearIndependent_projBlockBasis hb s k hsk),
      span_revDualBasis_eq_dualSubmodule (linearIndependent_projBlockBasis hb' s k hsk),
      LinearMap.BilinForm.mem_dualSubmodule, LinearMap.BilinForm.mem_dualSubmodule]
    constructor
    · intro hy v hv
      have hu : Qinv v ∈ Submodule.span ℤ (Set.range (projBlockBasis b s k hsk)) :=
        (hQ_maps (Qinv v)).mpr (by rwa [hQ_Qinv])
      obtain ⟨c, hc⟩ := hy (Qinv v) hu
      refine ⟨c, ?_⟩
      simpa only [innerₗ_apply_apply, ← hQ_inner y (Qinv v), hQ_Qinv] using hc
    · intro hQy u hu
      obtain ⟨c, hc⟩ := hQy (Q u) ((hQ_maps u).mp hu)
      refine ⟨c, ?_⟩
      simpa only [innerₗ_apply_apply, hQ_inner y u] using hc
  -- Conclude equality of both `ZLattice.minimum` values via the norm-preserving bijection `Q`.
  have hmin_of_iso : ∀ {f₁ f₂ : Fin k → EuclideanSpace ℝ (Fin k)},
      LinearIndependent ℝ f₁ → LinearIndependent ℝ f₂ →
      (∀ u, u ∈ Submodule.span ℤ (Set.range f₁) ↔ Q u ∈ Submodule.span ℤ (Set.range f₂)) →
      ZLattice.minimum (Submodule.span ℤ (Set.range f₂)) =
        ZLattice.minimum (Submodule.span ℤ (Set.range f₁)) := by
    intro f₁ f₂ hf₁ hf₂ hiff
    by_cases hk0 : k = 0
    · subst hk0
      have hbot1 : Submodule.span ℤ (Set.range f₁) = ⊥ := by
        rw [Set.range_eq_empty_iff.mpr inferInstance, Submodule.span_empty]
      have hbot2 : Submodule.span ℤ (Set.range f₂) = ⊥ := by
        rw [Set.range_eq_empty_iff.mpr inferInstance, Submodule.span_empty]
      rw [hbot1, hbot2]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨hdisc₁, _⟩ := discrete_and_isZLattice_span hf₁
      obtain ⟨hdisc₂, _⟩ := discrete_and_isZLattice_span hf₂
      have hne₁ : Submodule.span ℤ (Set.range f₁) ≠ ⊥ := by
        intro hbot
        have hmem : f₁ ⟨0, hkpos⟩ ∈ (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) :=
          hbot ▸ Submodule.subset_span ⟨⟨0, hkpos⟩, rfl⟩
        exact hf₁.ne_zero ⟨0, hkpos⟩ (by simpa using hmem)
      have hne₂ : Submodule.span ℤ (Set.range f₂) ≠ ⊥ := by
        intro hbot
        have hmem : f₂ ⟨0, hkpos⟩ ∈ (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) :=
          hbot ▸ Submodule.subset_span ⟨⟨0, hkpos⟩, rfl⟩
        exact hf₂.ne_zero ⟨0, hkpos⟩ (by simpa using hmem)
      apply le_antisymm
      · obtain ⟨u, hu, hu0, hunorm⟩ := ZLattice.exists_norm_eq_minimum hne₁
        have hQu_ne : Q u ≠ 0 := fun h0 ↦ hu0 (by
          have := congrArg Qinv h0; rwa [hQinv_Q, map_zero] at this)
        have hle := ZLattice.minimum_le_norm ((hiff u).mp hu) hQu_ne
        rwa [hQ_norm u, hunorm] at hle
      · obtain ⟨v, hv, hv0, hvnorm⟩ := ZLattice.exists_norm_eq_minimum hne₂
        have hQinv_ne : Qinv v ≠ 0 := fun h0 ↦ hv0 (by
          have := congrArg Q h0; rwa [hQ_Qinv, map_zero] at this)
        have hle := ZLattice.minimum_le_norm ((hiff (Qinv v)).mpr (by rwa [hQ_Qinv])) hQinv_ne
        rwa [← hQ_norm (Qinv v), hQ_Qinv, hvnorm] at hle
  exact ⟨hmin_of_iso (linearIndependent_projBlockBasis hb s k hsk)
      (linearIndependent_projBlockBasis hb' s k hsk) hQ_maps,
    hmin_of_iso (linearIndependent_revDualBasis (linearIndependent_projBlockBasis hb s k hsk))
      (linearIndependent_revDualBasis (linearIndependent_projBlockBasis hb' s k hsk)) hQ_maps_dual⟩

end Papers.arxiv_2408_16108
