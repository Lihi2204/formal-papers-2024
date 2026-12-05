module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19026.DualSubspaces
public import Papers.arxiv_2406_19026.RankCodesGeometry

import all Papers.arxiv_2406_19026.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Completely Decomposable Rank-Metric Codes

Section 3 (`mainnew2.tex` L492–752) of Paolo Santonastaso, *"Completely decomposable rank-metric
codes"* (`arXiv:2406.19026`): `lem:MRDnondegen`, `th:characterization1dim`, nondegeneracy,
associated product systems (`rk:systemassociatedtype`), uniqueness of type, minimal codewords
(`prop:descriptionminimal`), and geometric dual preservation.

## Formalization Notes
* `th:characterization1dim` (L534–593): `(3)` requires `IsNondegenerateCode F C`.
* `prop:descriptionminimal` (L684–701): non-minimality repaired for `ns i₀ + ns i₁ ≤ [E : F]` over
  finite fields; two-block minimal codewords characterized via `isRankMinimalCodeword_two_block`.
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Submodule TauCeti

/-! ### 1. One-Dimensional MRD Codes (`lem:MRDnondegen`) -/

section OneDimMRD

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- A `1`-dimensional code spanned by `c ≠ 0` has minimum rank distance `rankWeight F c`. -/
theorem rankMinDist_span_singleton {n : ℕ} {c : Fin n → E} (hc : c ≠ 0) :
    rankMinDist F (span E {c}) = rankWeight F c := by
  rw [rankMinDist_eq_sInf_weight, show {d : ℕ | ∃ v ∈ span E {c}, v ≠ 0 ∧ rankWeight F v = d} =
      {rankWeight F c} by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_span_singleton]
    exact ⟨fun ⟨_, ⟨α, hα⟩, hv0, hd⟩ ↦ hd ▸ hα ▸
      rankWeight_smul_of_ne_zero F (fun h0 ↦ hv0 (by simp [← hα, h0])) c,
      fun h ↦ ⟨c, ⟨1, one_smul E c⟩, hc, h.symm⟩⟩, csInf_singleton]

/-- **`lem:MRDnondegen` (L504–515)**: for an `[n, 1]` code `C`, being MRD, nondegenerate, and
spanned by a vector of rank weight `n` are equivalent. -/
theorem isMRDCode_one_iff_isNondegenerateCode [FiniteDimensional F E] {n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} (hk : Module.finrank E C = 1) :
    (IsMRDCode F E n 1 (rankMinDist F C) C ↔ IsNondegenerateCode F C) ∧
      (IsNondegenerateCode F C ↔ ∃ c : Fin n → E, C = span E {c} ∧ rankWeight F c = n) := by
  obtain ⟨c₀, hc₀C, hc₀0⟩ := exists_mem_ne_zero_of_ne_bot (p := C)
    (fun h0 ↦ by rw [h0, finrank_bot] at hk; omega)
  have hC : C = span E {c₀} := (eq_of_le_of_finrank_eq
    (span_le.mpr (Set.singleton_subset_iff.mpr hc₀C))
    (by rw [hk, finrank_span_singleton hc₀0])).symm
  have hd := hC ▸ rankMinDist_span_singleton F hc₀0
  have hw1 := Nat.pos_of_ne_zero (mt (rankWeight_eq_zero_iff F).mp hc₀0)
  have hwn := rankWeight_le_length F c₀; have hwm := rankWeight_le_finrank F c₀
  have hnd : IsNondegenerateCode F C ↔ rankWeight F c₀ = n := by
    have hsup : codeSupport F C = rankSupport F c₀ := hC ▸ (codeSupport_def F _).trans
      (le_antisymm (iSup₂_le fun _ hv ↦ let ⟨α, hα⟩ := mem_span_singleton.mp hv
        hα ▸ rankSupport_smul_le F α c₀) (le_iSup₂_of_le c₀ (subset_span rfl) le_rfl))
    change codeSupport F C = ⊤ ↔ rankWeight F c₀ = n
    rw [hsup]
    refine ⟨fun h ↦ by
        rw [← finrank_rankSupport_eq_rankWeight, h, finrank_top, Module.finrank_fin_fun],
      fun h ↦ eq_top_of_finrank_eq
        (by rw [finrank_rankSupport_eq_rankWeight, Module.finrank_fin_fun, h])⟩
  refine ⟨?_, hnd.trans ⟨fun h ↦ ⟨c₀, hC, h⟩, fun ⟨c, hCc, hw⟩ ↦ by
    have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hw; omega
    have h' : rankMinDist F C = n := by rw [hCc, rankMinDist_span_singleton F hc_ne, hw]
    exact hd.symm.trans h'⟩⟩
  rw [hnd]; change (Module.finrank E C = 1 ∧ 1 ≤ 1 ∧ rankMinDist F C = rankMinDist F C ∧
    rankMinDist F C ≤ min n (Module.finrank F E) + 1 ∧ Module.finrank F E * 1 =
      max (Module.finrank F E) n * (min n (Module.finrank F E) - rankMinDist F C + 1)) ↔ _
  rw [hd]; refine ⟨fun ⟨_, _, _, _, heq⟩ ↦ ?_, fun hw ↦ ⟨hk, le_rfl, rfl, by omega, by
    rw [mul_one, max_eq_left (hw ▸ hwm), min_eq_left (hw ▸ hwm), hw, Nat.sub_self,
      zero_add, mul_one]⟩⟩
  rw [mul_one] at heq; set m := Module.finrank F E; by_cases hnm : n ≤ m
  · rw [max_eq_left hnm, min_eq_left hnm] at heq
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
      (by simpa [mul_one] using heq.symm : m * (n - rankWeight F c₀ + 1) = m * 1); omega
  · rw [max_eq_right (by omega), min_eq_right (by omega)] at heq
    have := Nat.le_mul_of_pos_right n (by omega : 1 ≤ m - rankWeight F c₀ + 1); omega

end OneDimMRD

/-! ### 2. Block-Diagonal Codes, Supports, and `th:characterization1dim` -/

section Characterization

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

private lemma vecMul_blockDiag_apply {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i, Fin (ns i) → E)
    (α : Fin k → E) (i : Fin k) (j : Fin (ns i)) :
    (α ᵥ* blockDiagMatrix us) (finSigmaFinEquiv ⟨i, j⟩) = α i * us i j := by
  simp only [vecMul, dotProduct, blockDiagMatrix_apply]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by rw [blockEmbed_apply_of_ne ns h.symm, mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ _))), blockEmbed_apply_self]

private lemma evalVec_two_block {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i : Fin k, Fin (ns i) → E)
    {i₀ i₁ : Fin k} (hne : i₀ ≠ i₁) (a b : E) (x : Fin (∑ i, ns i) → F) :
    evalVec F (a • blockEmbed ns i₀ (us i₀) + b • blockEmbed ns i₁ (us i₁)) x =
      a * evalVec F (us i₀) (fun j ↦ x (finSigmaFinEquiv ⟨i₀, j⟩)) +
        b * evalVec F (us i₁) (fun j ↦ x (finSigmaFinEquiv ⟨i₁, j⟩)) := by
  rw [evalVec_apply, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_eq_add i₀ i₁ hne
    (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [blockEmbed_apply_of_ne ns hi.1, blockEmbed_apply_of_ne ns hi.2])
    (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _))),
    evalVec_apply, evalVec_apply, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [blockEmbed_apply_of_ne ns hne, blockEmbed_apply_of_ne ns hne.symm, Algebra.smul_def]; ring

private noncomputable def glVecMulEquiv {K : Type*} [Field K] {k : ℕ}
    (B : Matrix.GeneralLinearGroup (Fin k) K) : (Fin k → K) ≃ₗ[K] (Fin k → K) where
  toFun := Matrix.vecMulLinear B.1; invFun := Matrix.vecMulLinear B⁻¹.1
  left_inv _ := by simp [Matrix.vecMul_vecMul]
  right_inv _ := by simp [Matrix.vecMul_vecMul]
  map_add' := map_add _; map_smul' := map_smul _

private lemma codeMulMatrix_inv_eq {n : ℕ} {C D : TauCeti.LinearCode E (Fin n)}
    {A : Matrix.GeneralLinearGroup (Fin n) F} (h : D = codeMulMatrix F C A.1) :
    C = codeMulMatrix F D A⁻¹.1 := by
  ext v; simp only [mem_codeMulMatrix_iff, h]
  exact ⟨fun hv ↦ ⟨v ᵥ* A.1.map (algebraMap F E), ⟨v, hv, rfl⟩, by
      rw [Matrix.vecMul_vecMul, ← Matrix.map_mul]; simp⟩,
    fun ⟨_, ⟨c, hc, rfl⟩, hv⟩ ↦ by rw [Matrix.vecMul_vecMul, ← Matrix.map_mul] at hv; simpa [← hv]⟩

/-- The `i`-th block subspace of `Fin (∑ j, ns j) → F` supported on block `i`. -/
def blockSubspace {k : ℕ} (ns : Fin k → ℕ) (i : Fin k) : Submodule F (Fin (∑ j, ns j) → F) where
  carrier := {x | ∀ i' (j : Fin (ns i')), i' ≠ i → x (finSigmaFinEquiv ⟨i', j⟩) = 0}
  zero_mem' _ _ _ := rfl; add_mem' hx hy i' j h := by simp [hx i' j h, hy i' j h]
  smul_mem' _ _ hx i' j h := by simp [hx i' j h]

/-- The block subspaces `blockSubspace F ns i` are independent in `Fin (∑ j, ns j) → F`. -/
theorem iSupIndep_blockSubspace {k : ℕ} (ns : Fin k → ℕ) :
    iSupIndep (fun i : Fin k ↦ blockSubspace F ns i) := by
  rw [iSupIndep_def]; intro i; rw [disjoint_iff, eq_bot_iff]; intro x hx; rw [mem_bot]
  ext idx; obtain ⟨⟨i', j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx; by_cases h : i' = i
  · subst h; exact (iSup₂_le fun l hli _ hz ↦ hz i' j hli.symm : (⨆ l ≠ i', blockSubspace F ns l) ≤
      LinearMap.ker (LinearMap.proj (R := F) (finSigmaFinEquiv ⟨i', j⟩))) hx.2
  · exact hx.1 i' j h

/-- `blockSubspace F ns i` is linearly equivalent to `Fin (ns i) → F`. -/
noncomputable def blockSubspaceEquiv {k : ℕ} (ns : Fin k → ℕ) (i : Fin k) :
    blockSubspace F ns i ≃ₗ[F] (Fin (ns i) → F) where
  toFun x j := x.1 (finSigmaFinEquiv ⟨i, j⟩)
  invFun u := ⟨blockEmbed (E := F) ns i u, fun _ _ hne ↦ blockEmbed_apply_of_ne ns hne u _⟩
  left_inv x := Subtype.ext <| funext fun idx ↦ by
    obtain ⟨⟨i', j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    rcases eq_or_ne i' i with rfl | h
    · dsimp only; exact blockEmbed_apply_self (E := F) ns i' _ j
    · simp [blockEmbed_apply_of_ne ns h, x.2 i' j h]
  right_inv _ := funext fun j ↦ blockEmbed_apply_self (E := F) ns i _ j
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- The rank weight of `blockEmbed ns i u` equals `rankWeight F u`. -/
theorem rankWeight_blockEmbed {k : ℕ} (ns : Fin k → ℕ) (i : Fin k) (u : Fin (ns i) → E) :
    rankWeight F (blockEmbed ns i u) = rankWeight F u := by
  rw [rankWeight_def, rankWeight_def, show span F (Set.range (blockEmbed ns i u)) =
    span F (Set.range u) from le_antisymm (span_le.mpr fun _ ⟨idx, h⟩ ↦ by
      subst h; obtain ⟨⟨i', j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
      rcases eq_or_ne i' i with rfl | hi
      · rw [blockEmbed_apply_self]; exact subset_span ⟨j, rfl⟩
      · rw [blockEmbed_apply_of_ne ns hi]; exact zero_mem _)
    (span_le.mpr fun _ ⟨j, h⟩ ↦ h ▸
      subset_span ⟨finSigmaFinEquiv ⟨i, j⟩, blockEmbed_apply_self ns i u j⟩)]

/-- When `rankWeight F u = ns i`, `rankSupport F (blockEmbed ns i u) = blockSubspace F ns i`. -/
theorem rankSupport_blockEmbed_eq {k : ℕ} (ns : Fin k → ℕ) (i : Fin k) {u : Fin (ns i) → E}
    (hu : rankWeight F u = ns i) : rankSupport F (blockEmbed ns i u) = blockSubspace F ns i := by
  classical
  refine eq_of_le_of_finrank_eq (fun x hx i' j hne ↦ ?_) (by
    rw [finrank_rankSupport_eq_rankWeight, rankWeight_blockEmbed, hu,
      (blockSubspaceEquiv F ns i).finrank_eq, Module.finrank_fin_fun])
  rw [rankSupport_def, mem_euclideanDual] at hx
  simpa [dotProduct, Pi.single_apply] using hx (Pi.single (finSigmaFinEquiv ⟨i', j⟩) 1) (by
    simp [LinearMap.mem_ker, evalVec_apply, Pi.single_apply, blockEmbed_apply_of_ne ns hne])

/-- The code generated by `blockDiagMatrix us` is `piDirectSum (fun i ↦ span E {us i})`. -/
theorem generatedBy_blockDiagMatrix {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i : Fin k, Fin (ns i) → E) :
    (blockDiagMatrix us).generatedBy = piDirectSum fun i : Fin k ↦ span E {us i} := by
  ext c; rw [Matrix.mem_generatedBy_iff, mem_piDirectSum_iff]
  refine ⟨fun ⟨a, ha⟩ i ↦ mem_span_singleton.mpr
    ⟨a i, funext fun j ↦ (ha ▸ vecMul_blockDiag_apply us a i j).symm⟩, fun hc ↦ ?_⟩
  choose a ha using fun i ↦ mem_span_singleton.mp (hc i)
  exact ⟨a, funext fun idx ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    rw [vecMul_blockDiag_apply]; exact congrFun (ha i) j⟩

/-- The associated system of `blockDiagMatrix us` is the product of `span F (Set.range (us i))`. -/
theorem systemOfMatrix_blockDiagMatrix {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i : Fin k, Fin (ns i) → E) :
    systemOfMatrix F (blockDiagMatrix us) =
      Submodule.pi Set.univ fun i : Fin k ↦ span F (Set.range (us i)) := by
  classical
  rw [systemOfMatrix_def]; refine le_antisymm (span_le.mpr ?_) fun v hv ↦ ?_
  · rintro _ ⟨idx, rfl⟩ i _; obtain ⟨⟨i', j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    rcases eq_or_ne i' i with rfl | h
    · simpa [blockDiagMatrix_apply] using subset_span (Set.mem_range_self j)
    · simp [blockDiagMatrix_apply, blockEmbed_apply_of_ne ns h, zero_mem]
  · rw [show v = ∑ i : Fin k, Pi.single i (v i) by ext i; simp [Finset.sum_apply, Pi.single_apply]]
    refine sum_mem fun i _ ↦ span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸
        subset_span ⟨finSigmaFinEquiv ⟨i, j⟩, funext fun i' ↦ by
          rcases eq_or_ne i i' with rfl | h <;>
            simp [blockDiagMatrix_apply, blockEmbed_apply_of_ne ns, *]⟩) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [Pi.single_add]; exact add_mem hx hy)
      (fun r _ _ hx ↦ by rw [Pi.single_smul]; exact smul_mem _ r hx) (hv i trivial)

private lemma iSupIndep_iff_finrank_iSup_eq_sum {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] {ι : Type*} [Fintype ι] (p : ι → Submodule K M) :
    iSupIndep p ↔ Module.finrank K ↥(⨆ i : ι, p i) = ∑ i : ι, Module.finrank K (p i) := by
  classical
  have hle : ∀ s : Finset ι, Module.finrank K ↥(⨆ i ∈ s, p i) ≤ ∑ i ∈ s, Module.finrank K (p i) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s has ih ↦ by
      rw [Finset.sum_insert has, Finset.iSup_insert]
      have := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ s, p i); omega
  refine ⟨fun hind ↦ ?_, fun heq ↦ iSupIndep_def.mpr fun i ↦ ?_⟩
  · rw [show (⨆ i : ι, p i) = ⨆ i ∈ (Finset.univ : Finset ι), p i by simp]
    refine Finset.induction_on Finset.univ (by simp) fun a s has ih ↦ ?_
    rw [Finset.sum_insert has, Finset.iSup_insert]
    have hdisj : Disjoint (p a) (⨆ i ∈ s, p i) := (iSupIndep_def.mp hind a).mono_right
      (iSup₂_le fun b hb ↦ le_iSup₂_of_le b (fun h : b = a ↦ has (h ▸ hb)) le_rfl)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ s, p i)
    rwa [disjoint_iff.mp hdisj, finrank_bot, add_zero, ih] at hmod
  · have h1 : (⨆ j : ι, p j) = p i ⊔ ⨆ j ∈ Finset.univ.erase i, p j := le_antisymm
      (iSup_le fun j ↦ if hij : j = i then hij ▸ le_sup_left else
        le_sup_of_le_right
          (le_iSup₂_of_le j (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) le_rfl))
      (sup_le (le_iSup p i) (iSup₂_le fun j _ ↦ le_iSup p j))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (p i) (⨆ j ∈ Finset.univ.erase i, p j)
    rw [← h1, heq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hmod
    have := hle (Finset.univ.erase i)
    rw [show (⨆ j ≠ i, p j) = ⨆ j ∈ Finset.univ.erase i, p j by simp [Finset.mem_erase],
      disjoint_iff]; exact finrank_eq_zero.mp (by omega)

private lemma blockDiag_generator_basis {k : ℕ} {ns : Fin k → ℕ}
    {C : TauCeti.LinearCode E (Fin (∑ i, ns i))} {us : ∀ i : Fin k, Fin (ns i) → E}
    (hu0 : ∀ i, us i ≠ 0) {A : Matrix.GeneralLinearGroup (Fin (∑ i, ns i)) F}
    (hA : (piDirectSum fun i : Fin k ↦ span E {us i}) = codeMulMatrix F C A.1) :
    let G := blockDiagMatrix us * A⁻¹.1.map (algebraMap F E)
    ∃ hG : C.IsGeneratorMatrix G, ∃ hli : LinearIndependent E G.row,
      ∀ i, (Module.Basis.ofEquivFun (hG.encodingEquiv hli).symm i).1 =
        blockEmbed ns i (us i) ᵥ* A⁻¹.1.map (algebraMap F E) := by
  intro G
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, generatedBy_mul_right,
      generatedBy_blockDiagMatrix, ← codeMulMatrix_inv_eq F hA]
  have hli : LinearIndependent E G.row := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have hgb : g ᵥ* blockDiagMatrix us = 0 := by
      have hg' : (g ᵥ* blockDiagMatrix us) ᵥ* A⁻¹.1.map (algebraMap F E) = 0 := by
        rw [Matrix.vecMul_vecMul]; exact funext fun j ↦ by
          simpa [G, vecMul, dotProduct, Finset.sum_apply] using congrFun hg j
      have h := congrArg (· ᵥ* A.1.map (algebraMap F E)) hg'
      rw [Matrix.vecMul_vecMul, ← Matrix.map_mul] at h; simpa using h
    exact (smul_eq_zero.mp (funext fun j ↦ by
      simpa [vecMul_blockDiag_apply] using congrFun hgb (finSigmaFinEquiv ⟨i, j⟩))).resolve_right
      (hu0 i)
  refine ⟨hG, hli, fun i ↦ ?_⟩
  classical
  rw [show (Module.Basis.ofEquivFun (hG.encodingEquiv hli).symm i : C) =
      hG.encodingEquiv hli (Pi.single i 1) by
      rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm],
    TauCeti.LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply, ← Matrix.vecMul_vecMul,
    show Pi.single i (1 : E) ᵥ* blockDiagMatrix us = blockEmbed ns i (us i) by
      ext; simp [vecMul, dotProduct, Pi.single_apply]]

/-- Equivalence between `IsCompletelyDecomposableType` and condition `(1)` of
`th:characterization1dim` (external direct sum of `1`-dimensional MRD codes). -/
theorem isCompletelyDecomposableType_iff_piDirectSum_mrd [FiniteDimensional F E] {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ} :
    IsCompletelyDecomposableType F C ns ↔
      Antitone ns ∧ (∀ i, 1 ≤ ns i) ∧ (∀ i, ns i < Module.finrank F E) ∧
        ∃ (hn : n = ∑ i, ns i) (Cs : ∀ i : Fin k, TauCeti.LinearCode E (Fin (ns i))),
          (∀ i, IsMRDCode F E (ns i) 1 (rankMinDist F (Cs i)) (Cs i)) ∧
            AreRankCodeEquiv F
              (C.map (LinearEquiv.funCongrLeft E E (finCongr hn).symm).toLinearMap)
              (piDirectSum Cs) := by
  refine ⟨fun ⟨hant, hge, hlt, hn, us, hus, heq⟩ ↦ ⟨hant, hge, hlt, hn, fun i ↦ span E {us i},
      fun i ↦ ?_, heq⟩, fun ⟨hant, hge, hlt, hn, Cs, hmrd, heq⟩ ↦ ?_⟩
  · have hu0 : us i ≠ 0 := fun h0 ↦ by have := hus i; simp [h0] at this; have := hge i; omega
    have h1 := finrank_span_singleton (K := E) hu0
    exact (isMRDCode_one_iff_isNondegenerateCode F h1).1.mpr
      ((isMRDCode_one_iff_isNondegenerateCode F h1).2.mpr ⟨us i, rfl, hus i⟩)
  · choose us hCsu hus using fun i ↦ (isMRDCode_one_iff_isNondegenerateCode F (hmrd i).1).2.mp
      ((isMRDCode_one_iff_isNondegenerateCode F (hmrd i).1).1.mp (hmrd i))
    exact ⟨hant, hge, hlt, hn, us, hus, by simpa [funext hCsu] using heq⟩

/-- **Unconditional characterization (`th:characterization1dim`, exact form)**:
for `m > n_1 ≥ ... ≥ n_k ≥ 1`, conditions `(1)`, `(2)`, `(4)`, and `(IsNondegenerateCode F C ∧ (3))`
are unconditionally equivalent. -/
theorem isCompletelyDecomposableType_tfae [FiniteDimensional F E] {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hant : Antitone ns) (hge : ∀ i : Fin k, 1 ≤ ns i)
    (hlt : ∀ i : Fin k, ns i < Module.finrank F E) :
    (IsCompletelyDecomposableType F C ns ↔
        n = ∑ i, ns i ∧ ∃ b : Module.Basis (Fin k) E C,
          (∀ i, Module.finrank F (rankSupport F (b i).1) = ns i) ∧
            codeSupport F C = ⨆ i, rankSupport F (b i).1 ∧
            iSupIndep (fun i ↦ rankSupport F (b i).1)) ∧
      (IsCompletelyDecomposableType F C ns ↔
        IsNondegenerateCode F C ∧ n = ∑ i, ns i ∧
          ∃ b : Module.Basis (Fin k) E C, ∀ i, rankWeight F (b i).1 = ns i) ∧
      (IsCompletelyDecomposableType F C ns ↔
        ∃ (hn : n = ∑ i, ns i) (C' : TauCeti.LinearCode E (Fin (∑ i, ns i)))
          (G : Matrix (Fin k) (Fin (∑ i, ns i)) E),
          AreRankCodeEquiv F
            (C.map (LinearEquiv.funCongrLeft E E (finCongr hn).symm).toLinearMap) C' ∧
          C'.IsGeneratorMatrix G ∧ HasWeightComplementaryForm F ns G) := by
  have h12 : IsCompletelyDecomposableType F C ns →
      n = ∑ i, ns i ∧ ∃ b : Module.Basis (Fin k) E C,
        (∀ i, Module.finrank F (rankSupport F (b i).1) = ns i) ∧
          codeSupport F C = ⨆ i, rankSupport F (b i).1 ∧
          iSupIndep (fun i ↦ rankSupport F (b i).1) := by
    rintro ⟨_, _, _, hn, us, hus, A, hA⟩; subst hn
    rw [show C.map (LinearEquiv.funCongrLeft E E (finCongr rfl).symm).toLinearMap = C by
      ext; simp] at hA
    have hu0 : ∀ i, us i ≠ 0 := fun i h ↦ by have := hus i; simp [h] at this; have := hge i; omega
    obtain ⟨hG, hli, hb⟩ := blockDiag_generator_basis F hu0 hA
    let b := Module.Basis.ofEquivFun (hG.encodingEquiv hli).symm
    refine ⟨rfl, b, fun i ↦ by
        rw [finrank_rankSupport_eq_rankWeight, hb i, rankWeight_vecMul_gl, rankWeight_blockEmbed,
          hus i], codeSupport_eq_iSup_basis F b, ?_⟩
    simp_rw [fun i ↦ show rankSupport F (b i).1 =
        (blockSubspace F ns i).map (glVecMulEquiv A⁻¹).toLinearMap by
      rw [hb i, rankSupport_vecMul_map, rankSupport_blockEmbed_eq F ns i (hus i)]; rfl]
    rw [iSupIndep_iff_finrank_iSup_eq_sum, ← Submodule.map_iSup,
      LinearEquiv.finrank_map_eq (glVecMulEquiv A⁻¹),
      (iSupIndep_iff_finrank_iSup_eq_sum _).mp (iSupIndep_blockSubspace F ns)]
    exact Finset.sum_congr rfl fun i _ ↦
      (LinearEquiv.finrank_map_eq (glVecMulEquiv A⁻¹) (blockSubspace F ns i)).symm
  have h2nd3 : (n = ∑ i, ns i ∧ ∃ b : Module.Basis (Fin k) E C,
        (∀ i, Module.finrank F (rankSupport F (b i).1) = ns i) ∧
          codeSupport F C = ⨆ i, rankSupport F (b i).1 ∧
          iSupIndep (fun i ↦ rankSupport F (b i).1)) ↔
      IsNondegenerateCode F C ∧ n = ∑ i, ns i ∧
        ∃ b : Module.Basis (Fin k) E C, ∀ i, rankWeight F (b i).1 = ns i :=
    ⟨fun ⟨hn, b, hdim, hsup, hind⟩ ↦ ⟨eq_top_of_finrank_eq (by
        rw [hsup, (iSupIndep_iff_finrank_iSup_eq_sum _).mp hind, Module.finrank_fin_fun]
        exact (Finset.sum_congr rfl fun i _ ↦ hdim i).trans hn.symm), hn, b,
      fun i ↦ (finrank_rankSupport_eq_rankWeight F _).symm.trans (hdim i)⟩,
     fun ⟨hnd, hn, b, hw⟩ ↦
      let hdim := fun i ↦ (finrank_rankSupport_eq_rankWeight F _).trans (hw i)
      ⟨hn, b, hdim, codeSupport_eq_iSup_basis F b, (iSupIndep_iff_finrank_iSup_eq_sum _).mpr (by
        rw [← codeSupport_eq_iSup_basis F b, show codeSupport F C = ⊤ from hnd, finrank_top,
          Module.finrank_fin_fun]
        exact hn.trans (Finset.sum_congr rfl fun i _ ↦ (hdim i).symm))⟩⟩
  have hnd31 : (IsNondegenerateCode F C ∧ n = ∑ i, ns i ∧
        ∃ b : Module.Basis (Fin k) E C, ∀ i, rankWeight F (b i).1 = ns i) →
      IsCompletelyDecomposableType F C ns := by
    rintro ⟨hnd, hn, b, hw⟩; subst hn
    let G' : Matrix (Fin k) (Fin (∑ i, ns i)) E := Matrix.of fun i j ↦ (b i).1 j
    have hG' : C.IsGeneratorMatrix G' := (TauCeti.LinearCode.isGeneratorMatrix_def C G').mpr <|
      (Matrix.generatedBy_eq_span_rows G').trans
        ((span_range_subtype_eq_top_iff C fun i ↦ (b i).2).mp b.span_eq)
    let Us : Fin k → Submodule F E := fun i ↦ span F (Set.range (b i).1)
    have hUs_dim : ∀ i, Module.finrank F (Us i) = ns i := fun i ↦ by rw [← rankWeight_def, hw i]
    have hU'_eq : systemOfMatrix F G' = Submodule.pi Set.univ Us := eq_of_le_of_finrank_eq
      (by rw [systemOfMatrix_def, span_le]; rintro _ ⟨j, rfl⟩ i _; exact subset_span ⟨j, rfl⟩)
      (by rw [(isNondegenerateCode_iff_finrank_systemOfMatrix F hG').mp hnd,
            ← piProdSubmodule_def Us, finrank_piProdSubmodule Us]
          exact Finset.sum_congr rfl fun i _ ↦ (hUs_dim i).symm)
    let bU := fun i ↦ (Module.finBasis F (Us i)).reindex (finCongr (hUs_dim i))
    let us : ∀ i, Fin (ns i) → E := fun i j ↦ (bU i j).1
    have hus_sp : ∀ i, span F (Set.range (us i)) = Us i := fun i ↦
      (span_range_subtype_eq_top_iff (Us i) fun j ↦ (bU i j).2).mp (bU i).span_eq
    have heq := areRankCodeEquiv_of_systemOfMatrix_eq F (show systemOfMatrix F G' =
        systemOfMatrix F (blockDiagMatrix us) by
      rw [hU'_eq, systemOfMatrix_blockDiagMatrix]
      exact congrArg (Submodule.pi Set.univ) (funext fun i ↦ (hus_sp i).symm))
    rw [(TauCeti.LinearCode.isGeneratorMatrix_def C G').mp hG', generatedBy_blockDiagMatrix] at heq
    refine ⟨hant, hge, hlt, rfl, us, fun i ↦ by rw [rankWeight_def, hus_sp i, hUs_dim i], ?_⟩
    rwa [show C.map (LinearEquiv.funCongrLeft E E (finCongr rfl).symm).toLinearMap = C by ext; simp]
  exact ⟨⟨h12, fun h ↦ hnd31 (h2nd3.mp h)⟩, ⟨fun h ↦ h2nd3.mp (h12 h), hnd31⟩,
    ⟨fun ⟨_, _, _, hn, us, hus, heq⟩ ↦ ⟨hn, piDirectSum fun i ↦ span E {us i}, blockDiagMatrix us,
        heq, (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr (generatedBy_blockDiagMatrix us),
        ⟨us, hus, rfl⟩⟩,
      fun ⟨hn, C', _, heq, hG, us, hus, hGeq⟩ ↦ ⟨hant, hge, hlt, hn, us, hus, by
        subst hGeq; rwa [((TauCeti.LinearCode.isGeneratorMatrix_def C' _).mp hG).symm.trans
          (generatedBy_blockDiagMatrix us)] at heq⟩⟩⟩

/-- **Repaired 4-way equivalence (`th:characterization1dim`)**: for a *nondegenerate* code `C`,
conditions `(1)`, `(2)`, `(3)`, and `(4)` are all equivalent. -/
theorem isCompletelyDecomposableType_iff_basis_weights_of_nondegenerate [FiniteDimensional F E]
    {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hant : Antitone ns) (hge : ∀ i : Fin k, 1 ≤ ns i)
    (hlt : ∀ i : Fin k, ns i < Module.finrank F E) (hnd : IsNondegenerateCode F C) :
    IsCompletelyDecomposableType F C ns ↔
      n = ∑ i, ns i ∧ ∃ b : Module.Basis (Fin k) E C, ∀ i, rankWeight F (b i).1 = ns i :=
  (isCompletelyDecomposableType_tfae F hant hge hlt).2.1.trans ⟨And.right, fun h ↦ ⟨hnd, h⟩⟩

end Characterization

/-! ### 3. Nondegeneracy, Associated Product System, and Uniqueness of Type -/

section NondegeneracyAndUniqueness

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Nondegeneracy Proposition (L605–607)**: every completely decomposable code is nondegenerate
and has `E`-dimension `k`. -/
theorem isNondegenerateCode_of_isCompletelyDecomposableType [FiniteDimensional F E] {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (h : IsCompletelyDecomposableType F C ns) :
    IsNondegenerateCode F C ∧ Module.finrank E C = k := by
  obtain ⟨hnd, _, b, _⟩ := (isCompletelyDecomposableType_tfae F h.1 h.2.1 h.2.2.1).2.1.mp h
  exact ⟨hnd, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]⟩

/-- **`rk:systemassociatedtype` (L616–622)**: a completely decomposable code `C` of type `ns` admits
a `k × n` generator matrix `G` whose associated system is `Submodule.pi Set.univ Us` with
`dim_F (Us i) = ns i`. -/
theorem exists_generatorMatrix_systemOfMatrix_pi {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (h : IsCompletelyDecomposableType F C ns) :
    ∃ (G : Matrix (Fin k) (Fin n) E) (Us : Fin k → Submodule F E),
      C.IsGeneratorMatrix G ∧ systemOfMatrix F G = Submodule.pi Set.univ Us ∧
      ∀ i : Fin k, Module.finrank F (Us i) = ns i := by
  obtain ⟨_, _, _, hn, us, hus, A, hA⟩ := h; subst hn
  rw [show C.map (LinearEquiv.funCongrLeft E E (finCongr rfl).symm).toLinearMap = C by
    ext; simp] at hA
  exact ⟨blockDiagMatrix us * A⁻¹.1.map (algebraMap F E), fun i ↦ span F (Set.range (us i)),
    by rw [TauCeti.LinearCode.isGeneratorMatrix_def, generatedBy_mul_right,
      generatedBy_blockDiagMatrix, ← codeMulMatrix_inv_eq F hA],
    by rw [systemOfMatrix_mul_map_gl, systemOfMatrix_blockDiagMatrix],
    fun i ↦ (rankWeight_def F (us i)).symm.trans (hus i)⟩

private lemma sum_ge_antitone_tail {k : ℕ} {ns : Fin k → ℕ} (hant : Antitone ns)
    {s : Finset (Fin k)} {t : ℕ} (ht : t ≤ k) (hcard : s.card = k - t) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ t ≤ i.1), ns i ≤ ∑ i ∈ s, ns i := by
  let tail : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ t ≤ i.1)
  have htail_card : tail.card = k - t := by
    let emb : Fin t ↪ Fin k := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ by
      cases a; cases b; simp_all⟩
    have hlt_card : (Finset.univ.filter (fun i : Fin k ↦ i.1 < t)).card = t := by
      rw [show Finset.univ.filter (fun i : Fin k ↦ i.1 < t) = Finset.univ.map emb by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩,
        Finset.card_map, Finset.card_fin]
    rw [show tail = (Finset.univ.filter fun i : Fin k ↦ i.1 < t)ᶜ by ext; simp [tail],
      Finset.card_compl, Fintype.card_fin, hlt_card]
  have hdiff : (s \ tail).card = (tail \ s).card := by
    have h1 := Finset.card_sdiff_add_card_inter s tail
    have h2 := Finset.card_sdiff_add_card_inter tail s; rw [Finset.inter_comm] at h2; omega
  rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := s) (s₂ := tail)),
    ← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s) (s₂ := tail)),
    show tail \ (s ∩ tail) = tail \ s by ext; simp,
    show s \ (s ∩ tail) = s \ tail by ext; simp, Finset.inter_comm s tail]
  refine Nat.add_le_add_right ?_ _
  rcases (tail \ s).eq_empty_or_nonempty with he | hempty; · simp [he]
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (tail \ s) ns hempty
  refine (Finset.sum_le_sum hmax).trans ?_
  rw [Finset.sum_const, smul_eq_mul, ← hdiff, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun a ha ↦ hant (Fin.le_def.mpr (by
    have ha' : a.1 < t := by simpa [tail] using (Finset.mem_sdiff.mp ha).2
    have hb' : t ≤ b₀.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb₀).1).2; omega))

private lemma type_lt_contra [FiniteDimensional F E] {n k : ℕ}
    {D D' : TauCeti.LinearCode E (Fin n)} {a b : Fin k → ℕ}
    (hD : IsCompletelyDecomposableType F D a) (hD' : IsCompletelyDecomposableType F D' b)
    (heqD : AreRankCodeEquiv F D D') (l : Fin k) (hprev : ∀ i : Fin k, i < l → a i = b i)
    (hlt : b l < a l) : False := by
  classical
  obtain ⟨G, Us, hG, hU, hUs⟩ := exists_generatorMatrix_systemOfMatrix_pi F hD
  obtain ⟨G', Us', hG', hU', hUs'⟩ := exists_generatorMatrix_systemOfMatrix_pi F hD'
  obtain ⟨B, hUB⟩ := areSystemEquiv_of_areRankCodeEquiv F
    (isNondegenerateCode_of_isCompletelyDecomposableType F hD).2 hG hG' heqD
  rw [hU, hU'] at hUB
  let U := Submodule.pi Set.univ Us; let U' := Submodule.pi Set.univ Us'; let eB := glVecMulEquiv B
  let W : Submodule E (Fin k → E) :=
    span E (Set.range fun j : {i : Fin k // i ≤ l} ↦ Pi.single j.1 (1 : E))
  let W' : Submodule E (Fin k → E) := W.map eB.toLinearMap
  have hmap : U' ⊓ W'.restrictScalars F =
      (U ⊓ W.restrictScalars F).map (eB.restrictScalars F).toLinearMap := by
    change Submodule.pi Set.univ Us' ⊓ W'.restrictScalars F = _
    rw [hUB, systemMulMatrix_def]; ext y; simp only [mem_inf, mem_map, restrictScalars_mem]
    exact ⟨fun ⟨⟨x, hx, hxy⟩, ⟨w, hw, hwy⟩⟩ ↦
        ⟨x, ⟨hx, eB.injective (hxy.trans hwy.symm) ▸ hw⟩, hxy⟩,
      fun ⟨x, ⟨hx, hw⟩, hxy⟩ ↦ ⟨⟨x, hx, hxy⟩, ⟨x, hw, hxy⟩⟩⟩
  have hUW_eq : U ⊓ W.restrictScalars F =
      Submodule.pi Set.univ (fun i : Fin k ↦ if i ≤ l then Us i else ⊥) := by
    ext v; simp only [U, mem_inf, restrictScalars_mem, Submodule.mem_pi, Set.mem_univ,
      forall_true_left]
    refine ⟨fun ⟨hvU, hvW⟩ i ↦ ?_, fun hv ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · split_ifs with hi
      · exact hvU i
      · exact (span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ by
          simp [Pi.single_eq_of_ne (fun h : i = j.1 ↦ hi (h ▸ j.2))] :
          W ≤ LinearMap.ker (LinearMap.proj (R := E) i)) hvW
    · specialize hv i; split_ifs at hv
      · exact hv
      · rw [(Submodule.mem_bot F).mp hv]; exact zero_mem _
    · rw [show v = ∑ i ∈ Finset.univ.filter (· ≤ l), v i • Pi.single i (1 : E) by
        ext j; rw [Finset.sum_apply]; by_cases hj : j ≤ l
        · rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
            (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)))]; simp
        · rw [show v j = 0 by simpa [hj] using hv j]
          exact (Finset.sum_eq_zero fun i hi ↦ by
            simp [Pi.single_eq_of_ne fun h : j = i ↦
              hj (h ▸ (Finset.mem_filter.mp hi).2)]).symm]
      exact sum_mem fun i hi ↦ smul_mem _ _ (subset_span ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  have hUW : Module.finrank F ↥(U' ⊓ W'.restrictScalars F) =
      ∑ i ∈ Finset.univ.filter (· ≤ l), a i := by
    rw [hmap, LinearEquiv.finrank_map_eq (eB.restrictScalars F), hUW_eq,
      ← piProdSubmodule_def (fun i : Fin k ↦ if i ≤ l then Us i else ⊥),
      finrank_piProdSubmodule (fun i : Fin k ↦ if i ≤ l then Us i else ⊥),
      Finset.sum_congr rfl fun i _ ↦ (by
        simp only [apply_ite (fun S : Submodule F E ↦ Module.finrank F ↥S), hUs i, finrank_bot] :
        Module.finrank F ↥(if i ≤ l then Us i else ⊥) = if i ≤ l then a i else 0),
      Finset.sum_ite, Finset.sum_const_zero, add_zero]
  let q := W'.mkQ
  obtain ⟨κ, f, hfinj, hfspan, hfli⟩ :=
    exists_linearIndependent' E (fun i : Fin k ↦ q (Pi.single i (1 : E)))
  have hQspan : span E (Set.range (fun i : Fin k ↦ q (Pi.single i (1 : E)))) = ⊤ := by
    rw [show Set.range (fun i : Fin k ↦ q (Pi.single i (1 : E))) =
        q '' Set.range (fun i : Fin k ↦ Pi.single i (1 : E)) by ext; simp, ← map_span,
      show span E (Set.range fun i : Fin k ↦ Pi.single i (1 : E)) = ⊤ by
        convert (Pi.basisFun E (Fin k)).span_eq; ext i; simp [Pi.basisFun_apply],
      Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective W')]
  have hQdim : Module.finrank E ((Fin k → E) ⧸ W') = k - (l.1 + 1) := by
    have hliW : LinearIndependent E
        (fun j : {i : Fin k // i ≤ l} ↦ (Pi.single j.1 (1 : E) : Fin k → E)) :=
      Fintype.linearIndependent_iff.mpr fun g hg j ↦ by
        simpa [Finset.sum_apply, Pi.single_apply, Subtype.ext_iff.symm] using congrFun hg j.1
    have h := Submodule.finrank_quotient_add_finrank W'
    rw [LinearEquiv.finrank_map_eq eB, finrank_span_eq_card hliW,
      show Fintype.card {i : Fin k // i ≤ l} = (Finset.Iic l).card from by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp),
      Fin.card_Iic, Module.finrank_fin_fun] at h; omega
  have : Finite κ := Finite.of_injective f hfinj; let : Fintype κ := Fintype.ofFinite κ
  let s : Finset (Fin k) := Finset.univ.image f
  have hscard : s.card = k - (l.1 + 1) := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, ← Module.finrank_eq_card_basis
      (Module.Basis.mk hfli (le_of_eq (hfspan.trans hQspan).symm)), hQdim]
  let Φ : (↥(U' ⊓ W'.restrictScalars F) × (∀ c : κ, Us' (f c))) →ₗ[F] U' :=
    { toFun := fun p ↦ ⟨p.1.1 + ∑ c : κ, Pi.single (f c) (p.2 c).1, add_mem p.1.2.1 <|
        sum_mem fun c _ ↦ fun j _ ↦ by
          rcases eq_or_ne j (f c) with rfl | hj <;> simp [*, Pi.single_eq_of_ne]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
        simp [Finset.sum_add_distrib, Pi.single_add, add_add_add_comm]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
        simp [Finset.smul_sum, Pi.single_smul] }
  have hΦinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun ⟨w, u⟩ h0 ↦ by
    have h0v : w.1 + ∑ c : κ, Pi.single (f c) (u c).1 = 0 := congrArg Subtype.val h0
    have hq0 : ∑ c : κ, (u c).1 • q (Pi.single (f c) (1 : E)) = 0 := by
      have h := congrArg q h0v
      rw [map_add, show q w.1 = 0 from (Submodule.Quotient.mk_eq_zero W').mpr w.2.2, zero_add,
        map_sum, map_zero] at h
      exact (Finset.sum_congr rfl fun c _ ↦ by
        rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]).trans h
    have hu0 : u = 0 := funext fun c ↦ Subtype.ext (Fintype.linearIndependent_iff.mp hfli _ hq0 c)
    subst hu0; exact Prod.ext (Subtype.ext (by simpa using h0v)) rfl
  have hsum_le : Module.finrank F ↥(U' ⊓ W'.restrictScalars F) + ∑ i ∈ s, b i ≤ ∑ i : Fin k, b i :=
    by
    have h := LinearMap.finrank_le_finrank_of_injective hΦinj
    rw [Module.finrank_prod, Module.finrank_pi_fintype,
      show Module.finrank F U' = ∑ i : Fin k, b i by
        rw [show U' = Submodule.pi Set.univ Us' from rfl, ← piProdSubmodule_def Us',
          finrank_piProdSubmodule Us']; exact Finset.sum_congr rfl fun i _ ↦ hUs' i,
      Finset.sum_congr rfl fun c _ ↦ hUs' (f c),
      (Finset.sum_image (f := b) (g := f) (fun _ _ _ _ h ↦ hfinj h)).symm] at h; exact h
  have htail := sum_ge_antitone_tail hD'.1 (t := l.1 + 1) (by omega) hscard
  have hsplit : ∑ i : Fin k, b i = ∑ i ∈ Finset.univ.filter (· ≤ l), b i +
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ l.1 + 1 ≤ i.1), b i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ l) b]; congr 2; ext; simp [not_le]
  have hstrict : ∑ i ∈ Finset.univ.filter (· ≤ l), b i < ∑ i ∈ Finset.univ.filter (· ≤ l), a i :=
    Finset.sum_lt_sum (fun i hi ↦ by
      rcases lt_or_eq_of_le (Finset.mem_filter.mp hi).2 with hlt' | rfl
      · exact le_of_eq (hprev i hlt').symm
      · exact le_of_lt hlt) ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hlt⟩
  rw [hUW] at hsum_le; omega

/-- **Uniqueness of type Proposition (L638–676)**: if equivalent codes `C` and `C'` are completely
decomposable of types `ns` and `ns'`, then `ns = ns'`. -/
theorem type_eq_of_areRankCodeEquiv [FiniteDimensional F E] {n k : ℕ}
    {C C' : TauCeti.LinearCode E (Fin n)} {ns ns' : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) (hC' : IsCompletelyDecomposableType F C' ns')
    (heq : AreRankCodeEquiv F C C') : ns = ns' := by
  classical
  by_contra hne
  have hex : ∃ j : ℕ, ∃ hj : j < k, ns ⟨j, hj⟩ ≠ ns' ⟨j, hj⟩ := by
    by_contra! hall; exact hne (funext fun i ↦ hall i.1 i.2)
  let m := Nat.find hex; obtain ⟨hm, hne_m⟩ := Nat.find_spec hex
  have hprev : ∀ i : Fin k, i < ⟨m, hm⟩ → ns i = ns' i := fun i hi ↦ by
    by_contra h; exact Nat.find_min hex hi ⟨i.2, h⟩
  rcases lt_or_gt_of_ne hne_m with hlt | hgt
  · exact type_lt_contra F hC' hC (areRankCodeEquiv_symm F heq) ⟨m, hm⟩
      (fun i hi ↦ (hprev i hi).symm) hlt
  · exact type_lt_contra F hC hC' heq ⟨m, hm⟩ hprev hgt

end NondegeneracyAndUniqueness

/-! ### 4. Minimal Codewords (`prop:descriptionminimal`, Repaired & Sharp) -/

section MinimalCodewords

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

private lemma coeff_eq_zero_of_ker_le {k : ℕ} {ns : Fin k → ℕ}
    {us : ∀ i : Fin k, Fin (ns i) → E} (hu0 : ∀ j, us j ≠ 0) {α β : Fin k → E}
    (hker : LinearMap.ker (evalVec F (α ᵥ* blockDiagMatrix us)) ≤
      LinearMap.ker (evalVec F (β ᵥ* blockDiagMatrix us))) {j : Fin k} (hαj : α j = 0) :
    β j = 0 := by
  classical
  have hev : ∀ (γ : Fin k → E) (r : Fin (ns j)),
      evalVec F (γ ᵥ* blockDiagMatrix us) (Pi.single (finSigmaFinEquiv ⟨j, r⟩) 1) =
        γ j * us j r := fun γ r ↦ by
    simp [evalVec_apply, Pi.single_apply, vecMul_blockDiag_apply]
  by_contra hβj; refine hu0 j (funext fun r ↦ (mul_eq_zero.mp ?_).resolve_left hβj)
  have h0 := hker (show Pi.single (finSigmaFinEquiv ⟨j, r⟩) 1 ∈ _ by
    rw [LinearMap.mem_ker, hev, hαj, zero_mul])
  rwa [LinearMap.mem_ker, hev] at h0

/-- Every nonzero single-block codeword `α • blockEmbed ns i (us i)` is minimal. -/
theorem isRankMinimalCodeword_blockEmbed {k : ℕ} {ns : Fin k → ℕ}
    {us : ∀ i : Fin k, Fin (ns i) → E} (hge : ∀ i, 1 ≤ ns i)
    (hus : ∀ i, rankWeight F (us i) = ns i) (i : Fin k) {α : E} (hα : α ≠ 0) :
    IsRankMinimalCodeword F (piDirectSum fun j : Fin k ↦ span E {us j})
      (α • blockEmbed ns i (us i)) := by
  classical
  have hu0 : ∀ j, us j ≠ 0 := fun j h0 ↦ by have := hus j; simp [h0] at this; have := hge j; omega
  have hceq : α • blockEmbed ns i (us i) = Pi.single i α ᵥ* blockDiagMatrix us :=
    funext fun _ ↦ by simp [vecMul, dotProduct, Pi.single_apply]
  refine ⟨(generatedBy_blockDiagMatrix us) ▸ Matrix.mem_generatedBy_iff.mpr ⟨_, hceq.symm⟩,
    fun h0 ↦ hu0 i <| funext fun j ↦ by
      simpa using congrFun ((smul_eq_zero.mp h0).resolve_left hα) (finSigmaFinEquiv ⟨i, j⟩),
    fun c' hc' hc'0 hle ↦ ?_⟩
  rw [← generatedBy_blockDiagMatrix, Matrix.mem_generatedBy_iff] at hc'; obtain ⟨β, rfl⟩ := hc'
  have hker_le : LinearMap.ker (evalVec F (Pi.single i α ᵥ* blockDiagMatrix us)) ≤
      LinearMap.ker (evalVec F (β ᵥ* blockDiagMatrix us)) := by
    rwa [← hceq, ← euclideanDual_le_euclideanDual_iff, ← rankSupport_def, ← rankSupport_def]
  have hβ_zero : ∀ j : Fin k, j ≠ i → β j = 0 := fun j hji ↦
    coeff_eq_zero_of_ker_le F hu0 hker_le (by simp [Pi.single_eq_of_ne hji])
  have hβi : β i ≠ 0 := fun h0 ↦ hc'0 <| funext fun idx ↦ by
    obtain ⟨⟨j, r⟩, rfl⟩ := finSigmaFinEquiv.surjective idx; rw [vecMul_blockDiag_apply]
    rcases eq_or_ne j i with rfl | hji <;> [simp [h0]; simp [hβ_zero j hji]]
  refine ⟨α * (β i)⁻¹, mul_ne_zero hα (inv_ne_zero hβi), funext fun idx ↦ ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  rcases eq_or_ne j i with rfl | hji
  · simp [vecMul_blockDiag_apply, mul_assoc, inv_mul_cancel_left₀ hβi]
  · simp [vecMul_blockDiag_apply, blockEmbed_apply_of_ne ns hji, hβ_zero j hji]

/-- Exact characterization of minimal two-block codewords `α₀ u_{i₀} + α₁ u_{i₁}` (`α₀, α₁ ≠ 0`,
`i₀ ≠ i₁`): minimal iff `⟨α₀ u_{i₀}⟩_F` and `⟨α₁ u_{i₁}⟩_F` are NOT disjoint. -/
theorem isRankMinimalCodeword_two_block {k : ℕ} {ns : Fin k → ℕ}
    {us : ∀ i : Fin k, Fin (ns i) → E} (hge : ∀ i, 1 ≤ ns i)
    (hus : ∀ i, rankWeight F (us i) = ns i) {i₀ i₁ : Fin k} (hne : i₀ ≠ i₁) {α : Fin k → E}
    (hα0 : α i₀ ≠ 0) (hα1 : α i₁ ≠ 0) (hα_oth : ∀ j, j ≠ i₀ → j ≠ i₁ → α j = 0) :
    IsRankMinimalCodeword F (piDirectSum fun i ↦ span E {us i}) (α ᵥ* blockDiagMatrix us) ↔
      ¬ Disjoint (span F (Set.range (α i₀ • us i₀))) (span F (Set.range (α i₁ • us i₁))) := by
  classical
  have hu0 : ∀ i, us i ≠ 0 := fun i h0 ↦ by have := hus i; simp [h0] at this; have := hge i; omega
  have hev_smul : ∀ (i : Fin k) (c : E) (x : Fin (ns i) → F),
      evalVec F (c • us i) x = c * evalVec F (us i) x := fun i c x ↦ by
    rw [evalVec_apply, evalVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.smul_def]; ring
  have hdecomp : ∀ γ : Fin k → E, (∀ j, j ≠ i₀ → j ≠ i₁ → γ j = 0) →
      γ ᵥ* blockDiagMatrix us =
        γ i₀ • blockEmbed ns i₀ (us i₀) + γ i₁ • blockEmbed ns i₁ (us i₁) := fun γ hγ ↦ by
    ext idx; obtain ⟨⟨j, r⟩, rfl⟩ := finSigmaFinEquiv.surjective idx; rw [vecMul_blockDiag_apply]
    rcases eq_or_ne j i₀ with rfl | hj0; · simp [blockEmbed_apply_of_ne ns hne]
    rcases eq_or_ne j i₁ with rfl | hj1; · simp [blockEmbed_apply_of_ne ns hne.symm]
    simp [hγ j hj0 hj1, blockEmbed_apply_of_ne ns hj0, blockEmbed_apply_of_ne ns hj1]
  refine ⟨fun hmin hdisj ↦ ?_, fun hndisj ↦ ?_⟩
  · let c' := blockEmbed ns i₀ (us i₀)
    have hsupp_le : rankSupport F c' ≤ rankSupport F (α ᵥ* blockDiagMatrix us) := by
      rw [rankSupport_def, rankSupport_def, euclideanDual_le_euclideanDual_iff]
      intro x hx; rw [LinearMap.mem_ker] at hx ⊢
      have hsum : evalVec F (α i₀ • us i₀) (fun j ↦ x (finSigmaFinEquiv ⟨i₀, j⟩)) +
          evalVec F (α i₁ • us i₁) (fun j ↦ x (finSigmaFinEquiv ⟨i₁, j⟩)) = 0 := by
        rw [hev_smul, hev_smul, ← evalVec_two_block F us hne, ← hdecomp α hα_oth]; exact hx
      have hin : evalVec F (α i₀ • us i₀) (fun j ↦ x (finSigmaFinEquiv ⟨i₀, j⟩)) ∈
          span F (Set.range (α i₀ • us i₀)) ⊓ span F (Set.range (α i₁ • us i₁)) :=
        ⟨(range_evalVec F (α i₀ • us i₀)) ▸ ⟨_, rfl⟩,
          eq_neg_of_add_eq_zero_left hsum ▸ neg_mem ((range_evalVec F (α i₁ • us i₁)) ▸ ⟨_, rfl⟩)⟩
      rw [disjoint_iff.mp hdisj, mem_bot, hev_smul] at hin
      have h0 := (mul_eq_zero.mp hin).resolve_left hα0
      rw [evalVec_apply, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i₀
        (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [c', blockEmbed_apply_of_ne ns hi])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simpa [c', evalVec_apply] using h0
    have hc'C : c' ∈ piDirectSum fun i ↦ span E {us i} := (generatedBy_blockDiagMatrix us) ▸
      Matrix.mem_generatedBy_iff.mpr ⟨Pi.single i₀ 1, funext fun _ ↦ by
        simp [c', vecMul, dotProduct, Pi.single_apply]⟩
    have hc'0 : c' ≠ 0 := fun h ↦ hu0 i₀ (funext fun j ↦ by
      simpa [c'] using congrFun h (finSigmaFinEquiv ⟨i₀, j⟩))
    obtain ⟨γ, _, hγeq⟩ := hmin.2.2 c' hc'C hc'0 hsupp_le
    exact hu0 i₁ <| funext fun j ↦ (mul_eq_zero.mp <| by
      simpa [c', vecMul_blockDiag_apply, blockEmbed_apply_of_ne ns hne.symm] using
        congrFun hγeq (finSigmaFinEquiv ⟨i₁, j⟩)).resolve_left hα1
  · rw [disjoint_iff] at hndisj; obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot hndisj
    obtain ⟨x₀, hx₀⟩ : w ∈ LinearMap.range (evalVec F (α i₀ • us i₀)) :=
      (range_evalVec F (α i₀ • us i₀)).symm ▸ hw.1
    obtain ⟨x₁, hx₁⟩ : w ∈ LinearMap.range (evalVec F (α i₁ • us i₁)) :=
      (range_evalVec F (α i₁ • us i₁)).symm ▸ hw.2
    rw [hev_smul] at hx₀ hx₁
    refine ⟨(generatedBy_blockDiagMatrix us) ▸ Matrix.mem_generatedBy_iff.mpr ⟨α, rfl⟩,
      fun h0 ↦ hu0 i₀ <| funext fun r ↦ (mul_eq_zero.mp <| by
        simpa [vecMul_blockDiag_apply] using
          congrFun h0 (finSigmaFinEquiv ⟨i₀, r⟩)).resolve_left hα0,
      fun c' hc' hc'0 hle ↦ ?_⟩
    rw [← generatedBy_blockDiagMatrix, Matrix.mem_generatedBy_iff] at hc'; obtain ⟨β, rfl⟩ := hc'
    have hker_le : LinearMap.ker (evalVec F (α ᵥ* blockDiagMatrix us)) ≤
        LinearMap.ker (evalVec F (β ᵥ* blockDiagMatrix us)) := by
      rwa [← euclideanDual_le_euclideanDual_iff, ← rankSupport_def, ← rankSupport_def]
    have hβ_oth : ∀ j, j ≠ i₀ → j ≠ i₁ → β j = 0 := fun j hj0 hj1 ↦
      coeff_eq_zero_of_ker_le F hu0 hker_le (hα_oth j hj0 hj1)
    let z : Fin (∑ i, ns i) → F := blockEmbed ns i₀ x₀ - blockEmbed ns i₁ x₁
    have heval_z : ∀ γ : Fin k → E, (∀ j, j ≠ i₀ → j ≠ i₁ → γ j = 0) →
        evalVec F (γ ᵥ* blockDiagMatrix us) z =
          γ i₀ * evalVec F (us i₀) x₀ - γ i₁ * evalVec F (us i₁) x₁ := fun γ hγ ↦ by
      rw [hdecomp γ hγ]
      simpa [z, blockEmbed_apply_of_ne ns hne, blockEmbed_apply_of_ne ns hne.symm, sub_eq_add_neg]
        using evalVec_two_block F us hne (γ i₀) (γ i₁) z
    have hβ_rel : β i₀ * evalVec F (us i₀) x₀ = β i₁ * evalVec F (us i₁) x₁ := by
      have h := hker_le (show z ∈ LinearMap.ker (evalVec F (α ᵥ* blockDiagMatrix us)) by
        rw [LinearMap.mem_ker, heval_z α hα_oth, hx₀, hx₁, sub_self])
      rwa [LinearMap.mem_ker, heval_z β hβ_oth, sub_eq_zero] at h
    have hβ0_ne : β i₀ ≠ 0 := fun h0 ↦ by
      have h1 : β i₁ = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul] at hβ_rel; exact hβ_rel.symm)
        ).resolve_right fun h ↦ hw0 (by rw [← hx₁, h, mul_zero])
      exact hc'0 <| funext fun idx ↦ by
        obtain ⟨⟨j, r⟩, rfl⟩ := finSigmaFinEquiv.surjective idx; rw [vecMul_blockDiag_apply]
        rcases eq_or_ne j i₀ with rfl | hj0; · simp [h0]
        rcases eq_or_ne j i₁ with rfl | hj1 <;> [simp [h1]; simp [hβ_oth j hj0 hj1]]
    have hβ1_eq : (α i₀ * (β i₀)⁻¹) * β i₁ = α i₁ := by
      have h1 : β i₀ * (α i₀)⁻¹ * w = β i₁ * (α i₁)⁻¹ * w := by
        rw [show evalVec F (us i₀) x₀ = (α i₀)⁻¹ * w by rw [← hx₀, inv_mul_cancel_left₀ hα0],
          show evalVec F (us i₁) x₁ = (α i₁)⁻¹ * w by rw [← hx₁, inv_mul_cancel_left₀ hα1]]
          at hβ_rel
        simpa [mul_assoc] using hβ_rel
      have h2 := congrArg (fun t ↦ α i₀ * (β i₀)⁻¹ * (α i₁ * t)) (mul_right_cancel₀ hw0 h1)
      field_simp [hα0, hα1, hβ0_ne] at h2 ⊢; linear_combination -h2
    refine ⟨α i₀ * (β i₀)⁻¹, mul_ne_zero hα0 (inv_ne_zero hβ0_ne), funext fun idx ↦ ?_⟩
    obtain ⟨⟨j, r⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    simp only [Pi.smul_apply, smul_eq_mul, vecMul_blockDiag_apply]
    rcases eq_or_ne j i₀ with rfl | hj0; · simp [mul_assoc, inv_mul_cancel_left₀ hβ0_ne]
    rcases eq_or_ne j i₁ with rfl | hj1; · rw [← mul_assoc, hβ1_eq]
    rw [hα_oth j hj0 hj1, hβ_oth j hj0 hj1, zero_mul, mul_zero]

/-- **Repaired non-minimality criterion (`prop:descriptionminimal`, finite fields)**:
if `[Finite E]` and `∃ i₀ ≠ i₁, ns i₀ + ns i₁ ≤ [E : F]`, then the code is NOT minimal. -/
theorem not_isRankMinimalCode_of_add_le_finrank [Finite E] {k : ℕ}
    {ns : Fin k → ℕ} {us : ∀ i : Fin k, Fin (ns i) → E} (hge : ∀ i, 1 ≤ ns i)
    (hus : ∀ i, rankWeight F (us i) = ns i) {i₀ i₁ : Fin k} (hne : i₀ ≠ i₁)
    (hle : ns i₀ + ns i₁ ≤ Module.finrank F E) :
    ¬ IsRankMinimalCode F (piDirectSum fun i ↦ span E {us i}) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  let : Fintype F := Fintype.ofFinite F
  let U₀ := span F (Set.range (us i₀)); let U₁ := span F (Set.range (us i₁))
  let S : Finset E := (Finset.univ.filter fun a : E ↦ a ∈ U₀ ∧ a ≠ 0).biUnion fun a ↦
    (Finset.univ.filter fun b : E ↦ b ∈ U₁ ∧ b ≠ 0).image fun b ↦ a * b⁻¹
  have hcard_nz : ∀ (U : Submodule F E) (d : ℕ), Module.finrank F U = d →
      (Finset.univ.filter fun a : E ↦ a ∈ U ∧ a ≠ 0).card = Fintype.card F ^ d - 1 := fun U d hd ↦
    by rw [show (Finset.univ.filter fun a : E ↦ a ∈ U ∧ a ≠ 0) =
          (Finset.univ.filter (· ∈ U)).erase 0 by ext; simp [and_comm],
        Finset.card_erase_of_mem (by simp [zero_mem]), ← Fintype.card_subtype,
        Module.card_eq_pow_finrank (K := F), hd]
  have hScard : S.card < (Finset.univ.erase (0 : E)).card := by
    have h1 : S.card ≤ (Fintype.card F ^ ns i₀ - 1) * (Fintype.card F ^ ns i₁ - 1) :=
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans <| by
        rw [Finset.sum_const, smul_eq_mul,
          hcard_nz U₀ _ ((rankWeight_def F (us i₀)).symm.trans (hus i₀)),
          hcard_nz U₁ _ ((rankWeight_def F (us i₁)).symm.trans (hus i₁))]
    have hE : (Finset.univ.erase (0 : E)).card = Fintype.card F ^ Module.finrank F E - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Module.card_eq_pow_finrank (K := F)]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hpow := (pow_add (Fintype.card F) (ns i₀) (ns i₁)).symm ▸
      Nat.pow_le_pow_right (by omega) hle
    set A := Fintype.card F ^ ns i₀; set B := Fintype.card F ^ ns i₁
    have hp0 : 2 ≤ A := hq.trans (Nat.le_self_pow (by have := hge i₀; omega) _)
    have hp1 : 2 ≤ B := hq.trans (Nat.le_self_pow (by have := hge i₁; omega) _)
    have : (A - 1) * (B - 1) + A + B = A * B + 1 := by
      zify [show 1 ≤ A by omega, show 1 ≤ B by omega]; ring
    omega
  obtain ⟨γ, hγ_mem, hγ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hScard
  have hγ0 : γ ≠ 0 := (Finset.mem_erase.mp hγ_mem).1
  let α : Fin k → E := Pi.single i₀ 1 + Pi.single i₁ γ
  have hα0 : α i₀ = 1 := by simp [α, hne]
  have hα1 : α i₁ = γ := by simp [α, hne.symm]
  have hu0 : us i₀ ≠ 0 := fun h0 ↦ by have := hus i₀; simp [h0] at this; have := hge i₀; omega
  have hdisj : Disjoint (span F (Set.range (α i₀ • us i₀)))
      (span F (Set.range (α i₁ • us i₁))) := by
    rw [hα0, one_smul, hα1, show span F (Set.range (γ • us i₁)) = leftMulSubspace γ U₁ by
      rw [leftMulSubspace_def, map_span]; congr 1; ext; simp [Set.mem_range],
      disjoint_iff, eq_bot_iff]
    intro x hx; rw [mem_bot]; obtain ⟨b, hb1, rfl⟩ := mem_leftMulSubspace_iff.mp hx.2
    by_contra hgb0; have hb0 : b ≠ 0 := fun h ↦ hgb0 (by simp [h])
    exact hγ_not (Finset.mem_biUnion.mpr ⟨γ * b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1, hgb0⟩,
      Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1, hb0⟩, by
        rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]⟩⟩)
  intro hmin
  refine (isRankMinimalCodeword_two_block F hge hus hne (hα0 ▸ one_ne_zero) (hα1 ▸ hγ0)
    (fun j h0 h1 ↦ by simp [α, h0, h1])).mp (hmin _
      ((generatedBy_blockDiagMatrix us) ▸ Matrix.mem_generatedBy_iff.mpr ⟨α, rfl⟩)
      (fun h0 ↦ hu0 <| funext fun r ↦ by
        simpa [vecMul_blockDiag_apply, hα0] using congrFun h0 (finSigmaFinEquiv ⟨i₀, r⟩))) hdisj

end MinimalCodewords

/-! ### 5. Geometric Dual Preservation (L732–752) -/

section GeometricDual

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

private lemma inf_span_map_gl {k : ℕ} (U : Submodule F (Fin k → E))
    (B : Matrix.GeneralLinearGroup (Fin k) E) (w : Fin k → E) :
    systemMulMatrix E U B.1 ⊓ (span E {w ᵥ* B.1}).restrictScalars F =
      (U ⊓ (span E {w}).restrictScalars F).map
        ((glVecMulEquiv B).restrictScalars F).toLinearMap := by
  let eB := glVecMulEquiv B; rw [systemMulMatrix_def]; ext y
  simp only [mem_inf, mem_map, restrictScalars_mem, mem_span_singleton]
  exact ⟨fun ⟨⟨x, hx, hxy⟩, α, hα⟩ ↦
      ⟨x, ⟨hx, α, eB.injective (by rw [map_smul]; exact hα.trans hxy.symm)⟩, hxy⟩,
    fun ⟨x, ⟨hx, α, hα⟩, hxy⟩ ↦ ⟨⟨x, hx, hxy⟩, α, by
      have h : eB (α • w) = α • (w ᵥ* B.1) := map_smul eB α w
      rw [← hxy, ← hα]; exact h.symm⟩⟩

/-- **Geometric dual preservation Proposition (L732–752), Part 1**: for any associated system `U`
of a completely decomposable code `C`, `dim_F (U ∩ ⟨v⟩_E) < [E : F]` for every `v : Fin k → E`. -/
theorem finrank_inf_span_lt_of_isCompletelyDecomposableType [FiniteDimensional F E] {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) (hG : C.IsGeneratorMatrix G) (v : Fin k → E) :
    Module.finrank F ↥(systemOfMatrix F G ⊓ (span E {v}).restrictScalars F) <
      Module.finrank F E := by
  obtain ⟨G₀, Us, hG₀, hU₀, hUs⟩ := exists_generatorMatrix_systemOfMatrix_pi F hC
  obtain ⟨B, hUB⟩ := areSystemEquiv_of_areRankCodeEquiv F
    (isNondegenerateCode_of_isCompletelyDecomposableType F hC).2 hG₀ hG (areRankCodeEquiv_refl F C)
  let w := v ᵥ* B⁻¹.1
  rw [hUB, hU₀, show v = w ᵥ* B.1 by simp [w, Matrix.vecMul_vecMul], inf_span_map_gl,
    LinearEquiv.finrank_map_eq ((glVecMulEquiv B).restrictScalars F)]
  by_cases hw : w = 0
  · rw [hw, span_zero_singleton, restrictScalars_bot, inf_bot_eq, finrank_bot]
    exact Module.finrank_pos
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by by_contra! hall; exact hw (funext hall)
    let proj : ↥(Submodule.pi Set.univ Us ⊓ (span E {w}).restrictScalars F) →ₗ[F] Us j :=
      { toFun := fun x ↦ ⟨x.1 j, x.2.1 j trivial⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective proj := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      obtain ⟨α, hα⟩ := mem_span_singleton.mp x.2.2
      have hα0 : α = 0 :=
        (mul_eq_zero.mp (by simpa [proj, ← hα] using congrArg Subtype.val hx)).resolve_right hj
      exact Subtype.ext (by rw [← hα, hα0, zero_smul]; rfl)
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_lt (hUs j ▸ hC.2.2.1 j)

/-- **Geometric dual preservation Proposition (L732–752), generator-matrix form**: a nondegenerate
geometric dual `C'` of a completely decomposable `[n, k]` code `C` of type `ns` has length
`k * [E : F] - n` and is completely decomposable of reversed complementary type
`fun i ↦ [E : F] - ns (Fin.rev i)`. -/
theorem isCompletelyDecomposableType_geometricDual_of_generatorMatrix [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) {n n' k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {C' : TauCeti.LinearCode E (Fin n')}
    {G : Matrix (Fin k) (Fin n) E} {G' : Matrix (Fin k) (Fin n') E} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) (hG : C.IsGeneratorMatrix G)
    (hG' : C'.IsGeneratorMatrix G') (hnd' : IsNondegenerateCode F C')
    (hdual : systemOfMatrix F G' = traceDual F (systemOfMatrix F G)) :
    n' = k * Module.finrank F E - n ∧
      IsCompletelyDecomposableType F C' (fun i : Fin k ↦ Module.finrank F E - ns (Fin.rev i)) := by
  classical
  obtain ⟨G₀, Us, hG₀, hU₀, hUs⟩ := exists_generatorMatrix_systemOfMatrix_pi F hC
  have ⟨hnd, hkC⟩ := isNondegenerateCode_of_isCompletelyDecomposableType F hC
  obtain ⟨B, hUB⟩ := areSystemEquiv_of_areRankCodeEquiv F hkC hG₀ hG (areRankCodeEquiv_refl F C)
  let ns' : Fin k → ℕ := fun i ↦ Module.finrank F E - ns (Fin.rev i)
  have hns'_ant : Antitone ns' := fun _ _ hij ↦
    Nat.sub_le_sub_left (hC.1 (Fin.rev_le_rev.mpr hij)) _
  have hns'_ge : ∀ i, 1 ≤ ns' i := fun i ↦ by have := hC.2.2.1 (Fin.rev i); dsimp [ns']; omega
  have hns'_lt : ∀ i, ns' i < Module.finrank F E := fun i ↦ by
    have := hC.2.1 (Fin.rev i); have := hC.2.2.1 (Fin.rev i); dsimp [ns']; omega
  have hcodim := finrank_traceDual_add_finrank htr (systemOfMatrix F G)
  rw [← hdual, (isNondegenerateCode_iff_finrank_systemOfMatrix F hG').mp hnd',
    (isNondegenerateCode_iff_finrank_systemOfMatrix F hG).mp hnd] at hcodim
  have hn'_eq : n' = ∑ i : Fin k, ns' i := by
    have hsum : ∑ i : Fin k, ns' i + ∑ i : Fin k, ns (Fin.rev i) = k * Module.finrank F E := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin k, ns' i + ns (Fin.rev i) = Module.finrank F E := fun i ↦ by
        have := hC.2.2.1 (Fin.rev i); dsimp [ns']; omega
      simp [hterm]
    have hrev : ∑ i : Fin k, ns (Fin.rev i) = ∑ i : Fin k, ns i := Equiv.sum_comp Fin.revPerm ns
    have hn_eq := hC.2.2.2.1; omega
  let G'' : Matrix (Fin k) (Fin n') E := (B.1 * G').submatrix Fin.revPerm id
  have hG'' : C'.IsGeneratorMatrix G'' := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def]; ext c
    rw [Matrix.mem_generatedBy_iff, ← (TauCeti.LinearCode.isGeneratorMatrix_def C' G').mp hG',
      ← generatedBy_gl_mul B, Matrix.mem_generatedBy_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x ∘ Fin.revPerm, hx ▸ funext fun j ↦ by
        simpa [G'', vecMul, dotProduct] using
          (Equiv.sum_comp Fin.revPerm fun i ↦ x (Fin.revPerm i) * (B.1 * G') i j).symm⟩,
      fun ⟨y, hy⟩ ↦ ⟨y ∘ Fin.revPerm, hy ▸ funext fun j ↦ by
        simpa [G'', vecMul, dotProduct, Fin.rev_rev] using
          Equiv.sum_comp Fin.revPerm fun i ↦ y i * (B.1 * G') i j⟩⟩
  have hli'' : LinearIndependent E G''.row := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have hv0 : (g ∘ Fin.revPerm) ᵥ* B.1 = 0 := by
      by_contra hv_ne
      have hd := finrank_traceDual_inf_span_add_rankWeight F htr G' hv_ne
      have hvg : ((g ∘ Fin.revPerm) ᵥ* B.1) ᵥ* G' = 0 := by
        rw [Matrix.vecMul_vecMul]; ext j
        exact (Equiv.sum_comp Fin.revPerm fun r ↦ g (Fin.rev r) * (B.1 * G') r j).symm.trans
          (by simpa [G'', Fin.rev_rev, Finset.sum_apply] using congrFun hg j)
      rw [hvg, rankWeight_zero, add_zero, hdual, traceDual_traceDual htr] at hd
      exact (hd ▸ finrank_inf_span_lt_of_isCompletelyDecomposableType F hC hG _).false
    have hg0 := congrArg (· ᵥ* B⁻¹.1) hv0; rw [Matrix.vecMul_vecMul] at hg0
    simpa [Fin.rev_rev] using congrFun hg0 (Fin.rev i)
  let b' := Module.Basis.ofEquivFun (hG''.encodingEquiv hli'').symm
  refine ⟨by omega, (isCompletelyDecomposableType_iff_basis_weights_of_nondegenerate F
    hns'_ant hns'_ge hns'_lt hnd').mpr ⟨hn'_eq, b', fun i ↦ ?_⟩⟩
  have hbi : (b' i).1 = (Pi.single (Fin.rev i) (1 : E) ᵥ* B.1) ᵥ* G' := by
    rw [show b' i = (hG''.encodingEquiv hli'') (Pi.single i 1) by
        rw [show b' = _ from rfl, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm],
      TauCeti.LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply, Matrix.vecMul_vecMul]
    ext j; simp [G'', vecMul, dotProduct, Pi.single_apply]
  have hv_ne : Pi.single (Fin.rev i) (1 : E) ᵥ* B.1 ≠ 0 := fun h0 ↦ by
    have h := congrArg (· ᵥ* B⁻¹.1) h0; rw [Matrix.vecMul_vecMul] at h
    simpa using congrFun h (Fin.rev i)
  have htr_dual := finrank_traceDual_inf_span_add_rankWeight F htr G' hv_ne
  rw [← hbi, hdual, traceDual_traceDual htr, hUB, hU₀, inf_span_map_gl,
    LinearEquiv.finrank_map_eq ((glVecMulEquiv B).restrictScalars F),
    show Submodule.pi Set.univ Us ⊓ (span E {Pi.single (Fin.rev i) (1 : E)}).restrictScalars F =
        (Us (Fin.rev i)).map (LinearMap.single F (fun _ : Fin k ↦ E) (Fin.rev i)) by
      ext v; simp only [mem_inf, restrictScalars_mem, mem_span_singleton, mem_map,
        LinearMap.single_apply]
      exact ⟨fun ⟨hvU, α, hα⟩ ↦ ⟨α, by simpa [← hα] using hvU (Fin.rev i) trivial,
          funext fun j ↦ by simp [← hα, Pi.single_apply]⟩,
        fun ⟨α, hα, hv⟩ ↦ ⟨fun j _ ↦ by
            rw [← hv]; rcases eq_or_ne j (Fin.rev i) with rfl | hne
            · simpa using hα
            · simp [Pi.single_eq_of_ne hne],
          α, funext fun j ↦ by simp [← hv, Pi.single_apply]⟩⟩,
    (equivMapOfInjective _ (Pi.single_injective (M := fun _ : Fin k ↦ E) (Fin.rev i)) _
      ).symm.finrank_eq, hUs (Fin.rev i)] at htr_dual
  dsimp [ns']; omega

/-- **Geometric dual preservation Proposition (L732–752), Part 2**: any geometric dual `C'`
(`IsGeometricDual F E C C'`) of a completely decomposable `[n, k]` code `C` of type `ns` has
length `n' = k * [E : F] - n` and is completely decomposable of reversed complementary type
`fun i ↦ [E : F] - ns (Fin.rev i)`. -/
theorem isCompletelyDecomposableType_geometricDual [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) {n n' k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {C' : TauCeti.LinearCode E (Fin n')} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) (hdual : IsGeometricDual F E C C') :
    n' = k * Module.finrank F E - n ∧
      IsCompletelyDecomposableType F C' (fun i : Fin k ↦ Module.finrank F E - ns (Fin.rev i)) := by
  obtain ⟨_, hnd', k', G, G', hk', hG, hG', _, hsys⟩ := hdual
  have hkk' : k' = k := hk'.symm.trans (isNondegenerateCode_of_isCompletelyDecomposableType F hC).2
  subst hkk'
  exact isCompletelyDecomposableType_geometricDual_of_generatorMatrix F htr hC hG hG' hnd' hsys

/-- **Existence of geometric duals (L721–752)**: whenever `Algebra.trace F E ≠ 0` in a finite
extension `E / F`, every completely decomposable `[n, k]` code `C` admits a geometric dual `C'`
of length `k * [E : F] - n`. -/
theorem exists_isGeometricDual_of_isCompletelyDecomposableType [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) :
    ∃ C' : TauCeti.LinearCode E (Fin (k * Module.finrank F E - n)),
      IsGeometricDual F E C C' := by
  obtain ⟨hnd, hk⟩ := isNondegenerateCode_of_isCompletelyDecomposableType F hC
  obtain ⟨G, _, hG, _, _⟩ := exists_generatorMatrix_systemOfMatrix_pi F hC
  let U := systemOfMatrix F G
  have hU_dim : Module.finrank F U = n :=
    (isNondegenerateCode_iff_finrank_systemOfMatrix F hG).mp hnd
  have hcod := finrank_traceDual_add_finrank htr U
  rw [hU_dim] at hcod
  let b' := Module.finBasis F (traceDual F U)
  let e : Fin (Module.finrank F (traceDual F U)) ≃ Fin (k * Module.finrank F E - n) :=
    finCongr (by omega)
  let G' : Matrix (Fin k) (Fin (k * Module.finrank F E - n)) E :=
    Matrix.of fun i j ↦ (b' (e.symm j)).1 i
  let C' : TauCeti.LinearCode E (Fin (k * Module.finrank F E - n)) := G'.generatedBy
  have hG' : C'.IsGeneratorMatrix G' := (TauCeti.LinearCode.isGeneratorMatrix_def C' G').mpr rfl
  have hsys' : systemOfMatrix F G' = traceDual F U := by
    rw [systemOfMatrix_def]
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact (b' (e.symm j)).2
    · intro x hx
      have hval : x = ∑ j : Fin (Module.finrank F (traceDual F U)),
          b'.repr ⟨x, hx⟩ j • (b' j).1 := by
        simpa only [coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b'.sum_repr ⟨x, hx⟩).symm
      rw [hval]
      refine sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨e j, funext fun i ↦ ?_⟩)
      simp [G', Equiv.symm_apply_apply]
  have hnd' : IsNondegenerateCode F C' :=
    (isNondegenerateCode_iff_finrank_systemOfMatrix F hG').mpr (by rw [hsys']; omega)
  refine ⟨C', hnd, hnd', k, G, G', hk, hG, hG',
    fun v ↦ finrank_inf_span_lt_of_isCompletelyDecomposableType F hC hG v, hsys'⟩

private lemma isGeometricDual_map_finCongr {n k₁ k₂ : ℕ}
    (hk : k₁ = k₂) {C : TauCeti.LinearCode E (Fin n)} {C' : TauCeti.LinearCode E (Fin k₁)}
    (hdual : IsGeometricDual F E C C') :
    IsGeometricDual F E C
      (C'.map (LinearEquiv.funCongrLeft E E (finCongr hk).symm).toLinearMap) := by
  subst hk
  have hmap : C'.map (LinearEquiv.funCongrLeft E E (finCongr rfl).symm).toLinearMap = C' := by
    ext; simp
  rwa [hmap]

/-- **Non-vacuity of `IsGeometricDual`**: for every finite-dimensional extension `E / F` with
`2 ≤ [E : F]` and `Algebra.trace F E ≠ 0`, the `[1, 1]` code `⟨![1]⟩_E` admits a completely
decomposable geometric dual of type `(m - 1)`. -/
theorem exists_isGeometricDual_rank_one [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) (hm : 2 ≤ Module.finrank F E) :
    let C : TauCeti.LinearCode E (Fin 1) := span E {![(1 : E)]}
    ∃ C' : TauCeti.LinearCode E (Fin (Module.finrank F E - 1)),
      IsGeometricDual F E C C' ∧ IsCompletelyDecomposableType F C ![1] ∧
        IsCompletelyDecomposableType F C' ![Module.finrank F E - 1] := by
  let u : Fin 1 → E := ![(1 : E)]
  let C : TauCeti.LinearCode E (Fin 1) := span E {u}
  have hu_wt : rankWeight F u = 1 := by
    rw [rankWeight_def, show Set.range u = {(1 : E)} by ext x; simp [u],
      finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0)]
  have hsum : (1 : ℕ) = ∑ _ : Fin 1, (1 : ℕ) := by simp
  have hpi : C.map (LinearEquiv.funCongrLeft E E (finCongr hsum).symm).toLinearMap =
      piDirectSum fun _ : Fin 1 ↦ span E {u} := by
    ext v
    rw [mem_map, mem_piDirectSum_iff, Fin.forall_fin_one]
    refine ⟨?_, fun hv ↦ ⟨v ∘ finCongr hsum, ?_, funext fun x ↦ ?_⟩⟩
    · rintro ⟨c, hc, rfl⟩
      have heq : (fun j : Fin 1 ↦
          (LinearEquiv.funCongrLeft E E (finCongr hsum).symm c)
            (finSigmaFinEquiv ⟨0, j⟩)) = c :=
        funext fun j ↦ by
          change c ((finCongr hsum).symm (finSigmaFinEquiv ⟨0, j⟩)) = c j
          exact congrArg c (Subsingleton.elim _ j)
      simpa only [LinearEquiv.coe_coe, heq] using hc
    · have heq : v ∘ finCongr hsum = fun j : Fin 1 ↦ v (finSigmaFinEquiv ⟨0, j⟩) :=
        funext fun j ↦
          congrArg v ((finCongr hsum).symm.injective (Subsingleton.elim _ _))
      rwa [heq]
    · change v (finCongr hsum ((finCongr hsum).symm x)) = v x
      simp
  have hC₀ : IsCompletelyDecomposableType F C (fun _ : Fin 1 ↦ 1) :=
    ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ hm, hsum, fun _ ↦ u, fun _ ↦ hu_wt,
      by rw [hpi]; exact areRankCodeEquiv_refl F _⟩
  have hns_eq : (fun _ : Fin 1 ↦ (1 : ℕ)) = ![1] := funext fun i ↦ by fin_cases i; rfl
  have hC : IsCompletelyDecomposableType F C ![1] := hns_eq ▸ hC₀
  have hlen : 1 * Module.finrank F E - 1 = Module.finrank F E - 1 := by rw [one_mul]
  obtain ⟨C₀', hdual₀⟩ := exists_isGeometricDual_of_isCompletelyDecomposableType F htr hC₀
  let C' : TauCeti.LinearCode E (Fin (Module.finrank F E - 1)) :=
    C₀'.map (LinearEquiv.funCongrLeft E E (finCongr hlen).symm).toLinearMap
  have hdual : IsGeometricDual F E C C' := isGeometricDual_map_finCongr F hlen hdual₀
  have hcomp := (isCompletelyDecomposableType_geometricDual F htr hC₀ hdual).2
  have hns : (fun _ : Fin 1 ↦ Module.finrank F E - (1 : ℕ)) =
      ![Module.finrank F E - 1] := funext fun i ↦ by fin_cases i; rfl
  rw [hns] at hcomp
  exact ⟨C', hdual, hC, hcomp⟩

end GeometricDual

end Papers.arxiv_2406_19026
