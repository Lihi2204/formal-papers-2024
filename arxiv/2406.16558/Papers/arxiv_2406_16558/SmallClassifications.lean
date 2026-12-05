module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "Unisingular Specht
   Modules", arXiv:2406.16558, https://arxiv.org/abs/2406.16558. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2406_16558.Defs
public import Papers.arxiv_2406_16558.GammaShaped
public import Papers.arxiv_2406_16558.LinearAlgebra
public import Papers.arxiv_2406_16558.TwoTwoTabloids
public import Papers.arxiv_2406_16558.TwoTwoUnisingular

import PaperLib.RepresentationTheory.Symmetric.TwoRowPermutation
import Mathlib.Data.ZMod.Defs
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Combinatorics.Enumerative.Partition.Small
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.LinearAlgebra.Charpoly.Permutation
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Non-Exceptional Offending Classes, Two-Row Subset Infrastructure, and Small-`n` Classifications

This module formalizes:
1. **Example 1(1) and offending-class characterizations for non-exceptional families**
   (`main.tex:185, 801, 804, 846`): non-unisingularity and odd-class characterization of
   `S^{(1^n)}`, and uniqueness of the offending class `C_{(n-2, 2)}` for `S^{(2^2, 1^{n-4})}` when
   `n ≥ 5` is odd.
2. **Two-row Young step and general `r`-subset cycle decompositions** (`main.tex:849-851`):
   `M^{(n-(r+1), r+1)} ≅ S^{(n-(r+1), r+1)} ⊕ M^{(n-r, r)}` over `ℂ`, prime-order and coprime cycle
   decompositions on `Set.powersetCard`, and sum-block splitting of `π₁.sumCongr π₂`.
3. **Boundary case `n = 4` (`S^{(2,2)}`) and exhaustive small-`n` (`2 ≤ n ≤ 5`) classifications**
   (`main.tex:180, 457, 459, 822-828`, `README.md#formalization-notes` #2): characteristic
   polynomial `Φ_3(X)` of
   `3`-cycles on `S^{(2,2)}` in `S_4`, disproof of `basic_lem` at `n = 4`, non-unisingularity of
   `S^{(2,2)}` on `S_4` and `A_4`, and complete Specht classifications for `n = 2, 3, 4, 5`.
-/

public section

namespace Papers.arxiv_2406_16558

open CategoryTheory Limits MonoidalCategory Polynomial PaperLib
open scoped Pointwise

/-! ### 1. Example 1(1) and Offending Classes for Non-Exceptional Families -/

section NonExceptionalFamilies

private theorem not_hasEigenvalue_one_ones_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ¬ Module.End.HasEigenvalue
        ((TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.ones n)).ρ σ) 1 ↔
      Equiv.Perm.sign σ = -1 := by
  rw [hasEigenvalue_iff_of_nonempty_iso (nonempty_iso_spechtModuleℂ_ones_sign n) σ 1,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_ofLinearCharacter,
    Polynomial.IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero,
    TauCeti.coe_signLinearCharacter_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
  · rw [hpos]; norm_num
  · rw [hneg]; norm_num

/-- Example 1(1) (`main.tex:185`): for every `n ≥ 2`, the sign Specht module `S^{(1^n)}` is not
unisingular. -/
theorem not_isUnisingular_spechtModuleℂ_ones {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUnisingular (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.ones n)) := by
  rw [not_isUnisingular_iff_exists_not_hasEigenvalue]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  refine ⟨Equiv.swap i₀ i₁, ?_⟩
  rw [not_hasEigenvalue_one_ones_iff]
  exact Equiv.Perm.sign_swap hne

/-- Section 5 note 1 (`main.tex:801`): for `n ≥ 1`, a conjugacy class `C_μ` is an offending class
for `S^{(1^n)}` if and only if `μ` has an odd number of even parts. -/
theorem isOffendingClass_ones_iff {n : ℕ} (_hn : 1 ≤ n) (μ : n.Partition) :
    IsOffendingClass (TauCeti.Nat.Partition.ones n) μ ↔ Odd (evenPartCount μ) := by
  rw [isOffendingClass_iff_forall]
  obtain ⟨τ, rfl⟩ := exists_perm_permPartition_eq μ
  have hev_eq : ∀ σ : Equiv.Perm (Fin n), permPartition σ = permPartition τ →
      evenPartCount σ.partition = evenPartCount (permPartition τ) := by
    intro σ hσ
    rw [evenPartCount_def, ← parts_permPartition σ, hσ, ← evenPartCount_def]
  constructor
  · intro hall
    have hneg := (not_hasEigenvalue_one_ones_iff τ).mp (hall τ rfl)
    rw [← hev_eq τ rfl]
    exact (sign_perm_eq_neg_one_iff_odd_evenPartCount τ).mp hneg
  · intro hodd σ hσ
    rw [not_hasEigenvalue_one_ones_iff, sign_perm_eq_neg_one_iff_odd_evenPartCount, hev_eq σ hσ]
    exact hodd

/-- Section 5 note 4 and uniqueness observation (`main.tex:804, 846`): for odd `n ≥ 5`, a
conjugacy class `C_μ` is an offending class for `S^{(2^2, 1^{n-4})}` if and only if
`μ = (n - 2, 2)`. -/
theorem isOffendingClass_twoTwoOnes_iff_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    (μ : n.Partition) :
    IsOffendingClass (Nat.Partition.twoRow n 2 (by omega)).conjugate μ ↔
      μ = Nat.Partition.twoRow n 2 (by omega) := by
  rw [isOffendingClass_iff_forall]
  constructor
  · intro hall
    obtain ⟨σ, rfl⟩ := exists_perm_permPartition_eq μ
    have hnot := hall σ rfl
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
    · exact absurd (hasEigenvalue_one_twoTwoOnes_of_even hn hpos) hnot
    · by_contra hne
      apply hnot
      rw [hasEigenvalue_one_iff_neg_one_conjugate_of_odd _ hneg, Nat.Partition.conjugate_conjugate]
      exact hasEigenvalue_neg_one_specht_twoRow_two_of_odd_perm (by omega) hneg hne
  · rintro rfl σ hσ
    exact not_hasEigenvalue_one_twoTwoOnes_of_partition_twoRow_two_of_odd hn hodd hσ

end NonExceptionalFamilies

/-! ### 2. Two-Row Young Step and Subset Cycle Decomposition Infrastructure -/

section TwoRowInfrastructure

/-- Young's rule for two-row complex permutation modules (`main.tex:849-851`): for `2 * r ≤ n`,
`M^{(n-r, r)}` is isomorphic over `ℂ` to `⨁_{j=0}^r S^{(n-j, j)}`. -/
theorem nonempty_iso_twoRow_permutationModule_sum_specht_ℂ {n r : ℕ} (hr : 2 * r ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n r hr) ≅
      FDRep.finBiprod fun j : Fin (r + 1) ↦
        TauCeti.spechtModuleℂ (Nat.Partition.twoRow n j.1 (by omega))) :=
  FDRep.nonempty_iso_permutationModuleFDRep_twoRow_sum_ℂ hr

/-- Inductive Young step for two-row complex permutation modules: for `2 * (r + 1) ≤ n`,
`M^{(n-(r+1), r+1)} ≅ S^{(n-(r+1), r+1)} ⊞ M^{(n-r, r)}`. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_step_ℂ {n r : ℕ} (hr : 2 * (r + 1) ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n (r + 1) hr) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow n (r + 1) hr) ⊞
        TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n r (by omega))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  have hchar_eq : ∀ μ : n.Partition,
      (TauCeti.permutationModuleFDRep (R := ℂ) μ).character σ =
        (TauCeti.permutationModule (R := ℂ) μ).ρ.character σ :=
    fun μ ↦ (TauCeti.char_permutationModuleFDRep μ σ).trans
      (TauCeti.char_permutationModule μ σ).symm
  rw [FDRep.char_biprod, Pi.add_apply, TauCeti.character_spechtModuleℂ_intCast,
    hchar_eq, hchar_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ hr σ,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ (by omega : 2 * r ≤ n) σ,
    Fin.sum_univ_castSucc]
  dsimp only [Fin.val_castSucc, Fin.val_last]
  ring

/-- Characteristic polynomial step for two-row complex permutation modules (`2 * (r + 1) ≤ n`):
`charpoly(M^{(n-(r+1), r+1)}, σ) = charpoly(S^{(n-(r+1), r+1)}, σ) * charpoly(M^{(n-r, r)}, σ)`. -/
theorem charpoly_permutationModuleFDRep_twoRow_step_ℂ {n r : ℕ} (hr : 2 * (r + 1) ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n (r + 1) hr)).ρ σ).charpoly =
      ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n (r + 1) hr)).ρ σ).charpoly *
        ((TauCeti.permutationModuleFDRep (R := ℂ)
          (Nat.Partition.twoRow n r (by omega))).ρ σ).charpoly := by
  rw [charpoly_eq_of_nonempty_iso (nonempty_iso_permutationModuleFDRep_twoRow_step_ℂ hr) σ,
    FDRep.charpoly_biprod]

/-- Dimension formula for two-row complex Specht modules (`2 * (r + 1) ≤ n`):
`dim_ℂ S^{(n-(r+1), r+1)} = n.choose (r + 1) - n.choose r`. -/
theorem finrank_spechtModuleℂ_twoRow_succ {n r : ℕ} (hr : 2 * (r + 1) ≤ n) :
    Module.finrank ℂ (TauCeti.spechtModuleℂ (Nat.Partition.twoRow n (r + 1) hr)) =
      n.choose (r + 1) - n.choose r := by
  have hcp := charpoly_permutationModuleFDRep_twoRow_step_ℂ hr 1
  have hdeg := congrArg Polynomial.natDegree hcp
  rw [LinearMap.charpoly_natDegree, Polynomial.natDegree_mul
      (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero,
    LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree,
    Rep.finrank_permutationModule_twoRow ℂ n (r + 1) hr,
    Rep.finrank_permutationModule_twoRow ℂ n r (by omega)] at hdeg
  omega

/-- Conjugate complex Specht modules have equal dimension. -/
theorem finrank_spechtModuleℂ_conjugate {n : ℕ} (lam : n.Partition) :
    Module.finrank ℂ (TauCeti.spechtModuleℂ lam.conjugate) =
      Module.finrank ℂ (TauCeti.spechtModuleℂ lam) := by
  have hcp := charpoly_spechtModuleℂ_conjugate_of_even lam (σ := 1) (by simp)
  have hdeg := congrArg Polynomial.natDegree hcp
  rwa [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree] at hdeg

/-- Over `ℂ`, the characteristic polynomial of `σ ∈ S_n` on `M^{(n-r, r)}` (`2 * r ≤ n`) equals
`∏ d ∈ (MulAction.toPerm σ).fullCycleType, (X ^ d - 1)` on `Set.powersetCard (Fin n) r`. -/
theorem charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction {n r : ℕ} (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n r hr)).ρ σ).charpoly =
      ((MulAction.toPerm σ :
        Equiv.Perm (Set.powersetCard (Fin n) r)).fullCycleType.map fun d ↦ X ^ d - 1).prod := by
  rw [FDRep.of_ρ', Representation.charpoly_permutationModule_twoRow ℂ hr σ,
    Representation.charpoly_ofMulAction]

/-- Membership characterization for the permutation action on `Set.powersetCard α r`. -/
theorem mem_smul_powersetCard_iff_inv {α : Type*} [DecidableEq α] {r : ℕ}
    (g : Equiv.Perm α) (s : Set.powersetCard α r) (x : α) :
    x ∈ ((g • s : Set.powersetCard α r) : Finset α) ↔ g⁻¹ x ∈ (s : Finset α) := by
  rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hy' : y = g⁻¹ x := by
      rw [Equiv.Perm.smul_def] at hyx
      rw [← hyx, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rwa [hy'] at hy
  · intro hx
    refine ⟨g⁻¹ x, hx, ?_⟩
    rw [Equiv.Perm.smul_def, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- Equivalence `Set.powersetCard α r ≃ Set.powersetCard β r` induced by `e : α ≃ β`. -/
noncomputable def powersetCardCongrEquiv {α β : Type*}
    (e : α ≃ β) (r : ℕ) : Set.powersetCard α r ≃ Set.powersetCard β r where
  toFun s := ⟨s.1.map e.toEmbedding, by
    rw [Set.powersetCard.mem_iff, Finset.card_map]
    exact Set.powersetCard.mem_iff.mp s.2⟩
  invFun t := ⟨t.1.map e.symm.toEmbedding, by
    rw [Set.powersetCard.mem_iff, Finset.card_map]
    exact Set.powersetCard.mem_iff.mp t.2⟩
  left_inv s := Subtype.ext (by ext x; simp)
  right_inv t := Subtype.ext (by ext y; simp)

/-- Naturality of `MulAction.toPerm` on `Set.powersetCard` under `powersetCardCongrEquiv`. -/
theorem powersetCardCongrEquiv_permCongr_toPerm {α β : Type*}
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (r : ℕ) (σ : Equiv.Perm α) :
    (powersetCardCongrEquiv e r).permCongr (MulAction.toPerm σ) =
      MulAction.toPerm (e.permCongr σ) := by
  let τ : Equiv.Perm β := e.permCongr σ
  have hinv : ∀ u : β, τ⁻¹ u = e (σ⁻¹ (e.symm u)) := fun u ↦ by
    apply τ.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    symm
    dsimp only [τ]
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply,
      mul_inv_cancel, Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  refine Equiv.Perm.ext fun t ↦ Subtype.ext (Finset.ext fun y ↦ ?_)
  change y ∈ ((powersetCardCongrEquiv e r
      ((MulAction.toPerm σ) ((powersetCardCongrEquiv e r).symm t)) :
      Set.powersetCard β r) : Finset β) ↔
    y ∈ ((MulAction.toPerm τ t : Set.powersetCard β r) : Finset β)
  rw [MulAction.toPerm_apply τ, mem_smul_powersetCard_iff_inv τ t y, hinv]
  simp only [powersetCardCongrEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Finset.mem_map,
    Equiv.toEmbedding_apply, MulAction.toPerm_apply, mem_smul_powersetCard_iff_inv]
  constructor
  · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
    have hz_eq : z = e (σ⁻¹ (e.symm (e x))) := by
      rw [Equiv.symm_apply_apply, ← hzx, Equiv.apply_symm_apply]
    rwa [← hz_eq]
  · intro hy
    exact ⟨e.symm y, ⟨e (σ⁻¹ (e.symm y)), hy, Equiv.symm_apply_apply e _⟩,
      Equiv.apply_symm_apply e y⟩

private abbrev isLeftSum {α β : Type*} (x : α ⊕ β) : Prop := x.isLeft = true

/-- Additivity of `fullCycleType` under `Equiv.Perm.sumCongr`. -/
theorem fullCycleType_sumCongr_perm {a b : ℕ}
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) :
    (π₁.sumCongr π₂).fullCycleType = π₁.fullCycleType + π₂.fullCycleType := by
  have hinvL : ∀ x : Fin a ⊕ Fin b, isLeftSum ((π₁.sumCongr π₂) x) ↔ isLeftSum x := by
    rintro (i | j) <;> simp [Equiv.Perm.sumCongr, isLeftSum]
  rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm _ isLeftSum hinvL]
  let eL : {x : Fin a ⊕ Fin b // isLeftSum x} ≃ Fin a :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with | Sum.inl i => i | Sum.inr _ => by simp [isLeftSum] at hx
      invFun := fun i ↦ ⟨Sum.inl i, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => simp [isLeftSum] at hx
      right_inv := fun _ ↦ rfl }
  let eR : {x : Fin a ⊕ Fin b // ¬ isLeftSum x} ≃ Fin b :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with | Sum.inr j => j | Sum.inl _ => by simp [isLeftSum] at hx
      invFun := fun j ↦ ⟨Sum.inr j, by simp [isLeftSum]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inr _ => rfl | inl _ => simp [isLeftSum] at hx
      right_inv := fun _ ↦ rfl }
  have hL : eL.permCongr ((π₁.sumCongr π₂).subtypePerm hinvL) = π₁ := by
    ext i; simp [eL, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, Equiv.Perm.sumCongr]
  have hR : eR.permCongr ((π₁.sumCongr π₂).subtypePerm fun x ↦ not_congr (hinvL x)) = π₂ := by
    ext j; simp [eR, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, Equiv.Perm.sumCongr]
  rw [← Equiv.Perm.fullCycleType_permCongr eL, hL, ← Equiv.Perm.fullCycleType_permCongr eR, hR]

private theorem fullCycleType_sigmaCongrRight_fin :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (τ : ∀ i, Equiv.Perm (α i)),
      (Equiv.Perm.sigmaCongrRight τ).fullCycleType = ∑ i : Fin m, (τ i).fullCycleType
  | 0, α, _, _, τ => by
    have : IsEmpty (Σ i : Fin 0, α i) := ⟨fun x ↦ Fin.elim0 x.1⟩
    rw [Equiv.Perm.fullCycleType_of_isEmpty, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, α, _, _, τ => by
    let pLast : (Σ i : Fin (m + 1), α i) → Prop := fun x ↦ x.1 = Fin.last m
    have hp : ∀ x : Σ i : Fin (m + 1), α i,
        pLast (Equiv.Perm.sigmaCongrRight τ x) ↔ pLast x := fun _ ↦ Iff.rfl
    rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm _ pLast hp]
    let eLast : {x : Σ i : Fin (m + 1), α i // pLast x} ≃ α (Fin.last m) :=
      { toFun := fun ⟨⟨i, y⟩, hi⟩ ↦ hi ▸ y
        invFun := fun y ↦ ⟨⟨Fin.last m, y⟩, rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hi⟩ ↦ by cases hi; rfl
        right_inv := fun _ ↦ rfl }
    have hLast : eLast.permCongr ((Equiv.Perm.sigmaCongrRight τ).subtypePerm hp) =
        τ (Fin.last m) := by
      refine Equiv.Perm.ext fun y ↦ ?_
      rw [Equiv.permCongr_apply]
      rfl
    have hlt_iff : ∀ i : Fin (m + 1), ¬ i = Fin.last m ↔ i.1 < m := by
      intro i
      rw [Fin.ext_iff, Fin.val_last]
      have := i.2
      omega
    let eInit : {x : Σ i : Fin (m + 1), α i // ¬ pLast x} ≃ Σ j : Fin m, α j.castSucc :=
      { toFun := fun ⟨⟨i, y⟩, hi⟩ ↦
          let j : Fin m := ⟨i.1, (hlt_iff i).mp hi⟩
          have hij : j.castSucc = i := Fin.ext rfl
          ⟨j, hij ▸ y⟩
        invFun := fun ⟨j, y⟩ ↦ ⟨⟨j.castSucc, y⟩, (hlt_iff j.castSucc).mpr j.2⟩
        left_inv := fun ⟨⟨i, y⟩, hi⟩ ↦ by
          apply Subtype.ext
          have hij : (⟨i.1, (hlt_iff i).mp hi⟩ : Fin m).castSucc = i := Fin.ext rfl
          cases hij
          rfl
        right_inv := fun ⟨j, y⟩ ↦ rfl }
    have hInit : eInit.permCongr ((Equiv.Perm.sigmaCongrRight τ).subtypePerm
        (fun x ↦ not_congr (hp x))) =
        Equiv.Perm.sigmaCongrRight (fun j : Fin m ↦ τ j.castSucc) := by
      refine Equiv.Perm.ext fun ⟨j, y⟩ ↦ ?_
      rw [Equiv.permCongr_apply]
      rfl
    rw [← Equiv.Perm.fullCycleType_permCongr eLast, hLast,
      ← Equiv.Perm.fullCycleType_permCongr eInit, hInit,
      fullCycleType_sigmaCongrRight_fin, Fin.sum_univ_castSucc, add_comm]

private noncomputable def sumPowersetCardEquiv (a b r : ℕ) :
    Set.powersetCard (Fin a ⊕ Fin b) r ≃
      Σ j : Fin (r + 1), Set.powersetCard (Fin a) (r - j.1) × Set.powersetCard (Fin b) j.1 := by
  let embL : Fin a ↪ Fin a ⊕ Fin b := ⟨Sum.inl, Sum.inl_injective⟩
  let embR : Fin b ↪ Fin a ⊕ Fin b := ⟨Sum.inr, Sum.inr_injective⟩
  have hpart_union : ∀ s : Finset (Fin a ⊕ Fin b),
      (s.preimage Sum.inl Sum.inl_injective.injOn).map embL ∪
        (s.preimage Sum.inr Sum.inr_injective.injOn).map embR = s := by
    intro s
    ext x
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
    cases x with
    | inl i =>
      constructor
      · rintro (⟨w, hw, hw_eq⟩ | ⟨_, _, hw_eq⟩)
        · exact (Sum.inl.inj hw_eq) ▸ Finset.mem_preimage.mp hw
        · simp [embR] at hw_eq
      · intro hx; exact Or.inl ⟨i, Finset.mem_preimage.mpr hx, rfl⟩
    | inr j =>
      constructor
      · rintro (⟨_, _, hw_eq⟩ | ⟨w, hw, hw_eq⟩)
        · simp [embL] at hw_eq
        · exact (Sum.inr.inj hw_eq) ▸ Finset.mem_preimage.mp hw
      · intro hx; exact Or.inr ⟨j, Finset.mem_preimage.mpr hx, rfl⟩
  have hdisj : ∀ (u : Finset (Fin a)) (v : Finset (Fin b)),
      Disjoint (u.map embL) (v.map embR) := by
    intro u v
    rw [Finset.disjoint_left]
    intro x hxu hxv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxu
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hxv
    simp [embL, embR] at hj
  have hcard_split : ∀ s : Finset (Fin a ⊕ Fin b),
      (s.preimage Sum.inl Sum.inl_injective.injOn).card +
        (s.preimage Sum.inr Sum.inr_injective.injOn).card = s.card := by
    intro s
    have hu := congrArg Finset.card (hpart_union s)
    rw [Finset.card_union_of_disjoint (hdisj _ _), Finset.card_map, Finset.card_map] at hu
    exact hu
  have hsigma_eq : ∀ {j₁ j₂ : Fin (r + 1)}
      {p₁ : Set.powersetCard (Fin a) (r - j₁.1) × Set.powersetCard (Fin b) j₁.1}
      {p₂ : Set.powersetCard (Fin a) (r - j₂.1) × Set.powersetCard (Fin b) j₂.1},
      j₁.1 = j₂.1 → p₁.1.1 = p₂.1.1 → p₁.2.1 = p₂.2.1 →
      (⟨j₁, p₁⟩ : Σ k : Fin (r + 1),
        Set.powersetCard (Fin a) (r - k.1) × Set.powersetCard (Fin b) k.1) = ⟨j₂, p₂⟩ := by
    intro j₁ j₂ p₁ p₂ hj hL hR
    cases Fin.ext hj
    exact congrArg (Sigma.mk j₁) (Prod.ext (Subtype.ext hL) (Subtype.ext hR))
  exact
    { toFun := fun s ↦
        let sL := s.1.preimage Sum.inl Sum.inl_injective.injOn
        let sR := s.1.preimage Sum.inr Sum.inr_injective.injOn
        have hsum : sL.card + sR.card = r :=
          (hcard_split s.1).trans (Set.powersetCard.mem_iff.mp s.2)
        ⟨⟨sR.card, by omega⟩,
          ⟨⟨sL, Set.powersetCard.mem_iff.mpr (by dsimp; omega)⟩,
            ⟨sR, Set.powersetCard.mem_iff.mpr rfl⟩⟩⟩
      invFun := fun ⟨j, tL, tR⟩ ↦
        ⟨tL.1.map embL ∪ tR.1.map embR, by
          rw [Set.powersetCard.mem_iff, Finset.card_union_of_disjoint (hdisj _ _),
            Finset.card_map, Finset.card_map,
            Set.powersetCard.mem_iff.mp tL.2, Set.powersetCard.mem_iff.mp tR.2]
          have := j.2
          omega⟩
      left_inv := fun s ↦ Subtype.ext (hpart_union s.1)
      right_inv := fun ⟨j, tL, tR⟩ ↦ by
        have hpreL : (tL.1.map embL ∪ tR.1.map embR).preimage Sum.inl Sum.inl_injective.injOn =
            tL.1 := by
          ext i
          rw [Finset.mem_preimage, Finset.mem_union, Finset.mem_map, Finset.mem_map]
          constructor
          · rintro (⟨w, hw, hw_eq⟩ | ⟨_, _, hw_eq⟩)
            · exact (Sum.inl.inj hw_eq) ▸ hw
            · simp [embR] at hw_eq
          · intro hi; exact Or.inl ⟨i, hi, rfl⟩
        have hpreR : (tL.1.map embL ∪ tR.1.map embR).preimage Sum.inr Sum.inr_injective.injOn =
            tR.1 := by
          ext k
          rw [Finset.mem_preimage, Finset.mem_union, Finset.mem_map, Finset.mem_map]
          constructor
          · rintro (⟨_, _, hw_eq⟩ | ⟨w, hw, hw_eq⟩)
            · simp [embL] at hw_eq
            · exact (Sum.inr.inj hw_eq) ▸ hw
          · intro hk; exact Or.inr ⟨k, hk, rfl⟩
        have hcardR : ((tL.1.map embL ∪ tR.1.map embR).preimage Sum.inr
            Sum.inr_injective.injOn).card = j.1 := by
          rw [hpreR, Set.powersetCard.mem_iff.mp tR.2]
        exact hsigma_eq hcardR hpreL hpreR }

/-- Sum-block cycle decomposition on `r`-subsets (`Set.powersetCard (Fin a ⊕ Fin b) r`):
`π₁.sumCongr π₂` splits over `j : Fin (r + 1)` into product actions on
`Set.powersetCard (Fin a) (r - j) × Set.powersetCard (Fin b) j`. -/
theorem fullCycleType_powersetCard_sumCongr {a b r : ℕ}
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) :
    (MulAction.toPerm (π₁.sumCongr π₂) :
      Equiv.Perm (Set.powersetCard (Fin a ⊕ Fin b) r)).fullCycleType =
      ∑ j : Fin (r + 1),
        Equiv.Perm.fullCycleType
          ((MulAction.toPerm π₁ : Equiv.Perm (Set.powersetCard (Fin a) (r - j.1))).prodCongr
            (MulAction.toPerm π₂ : Equiv.Perm (Set.powersetCard (Fin b) j.1))) := by
  let e := sumPowersetCardEquiv a b r
  let embL : Fin a ↪ Fin a ⊕ Fin b := ⟨Sum.inl, Sum.inl_injective⟩
  let embR : Fin b ↪ Fin a ⊕ Fin b := ⟨Sum.inr, Sum.inr_injective⟩
  have he_symm : ∀ (j : Fin (r + 1)) (tL : Set.powersetCard (Fin a) (r - j.1))
      (tR : Set.powersetCard (Fin b) j.1),
      (e.symm ⟨j, tL, tR⟩).1 = tL.1.map embL ∪ tR.1.map embR := fun _ _ _ ↦ rfl
  have hconj : e.permCongr (MulAction.toPerm (π₁.sumCongr π₂)) =
      Equiv.Perm.sigmaCongrRight (fun j : Fin (r + 1) ↦
        (MulAction.toPerm π₁ : Equiv.Perm (Set.powersetCard (Fin a) (r - j.1))).prodCongr
          (MulAction.toPerm π₂ : Equiv.Perm (Set.powersetCard (Fin b) j.1))) := by
    refine Equiv.Perm.ext fun ⟨j, tL, tR⟩ ↦ ?_
    apply e.symm.injective
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    refine Subtype.ext (Finset.ext fun x ↦ ?_)
    change x ∈ ((MulAction.toPerm (π₁.sumCongr π₂) (e.symm ⟨j, tL, tR⟩) :
        Set.powersetCard (Fin a ⊕ Fin b) r) : Finset _) ↔
      x ∈ (e.symm ⟨j, MulAction.toPerm π₁ tL, MulAction.toPerm π₂ tR⟩).1
    rw [MulAction.toPerm_apply, mem_smul_powersetCard_iff_inv, he_symm, he_symm,
      Finset.mem_union, Finset.mem_union]
    cases x with
    | inl u =>
      have hinv : (π₁.sumCongr π₂)⁻¹ (Sum.inl u) = Sum.inl (π₁⁻¹ u) := by
        simp [Equiv.Perm.sumCongr]
      rw [hinv, Finset.mem_map, Finset.mem_map, Finset.mem_map, Finset.mem_map]
      constructor
      · rintro (⟨w, hw, hw_eq⟩ | ⟨_, _, hw_eq⟩)
        · left
          refine ⟨u, ?_, rfl⟩
          rw [MulAction.toPerm_apply, mem_smul_powersetCard_iff_inv]
          exact (Sum.inl.inj hw_eq) ▸ hw
        · simp [embR] at hw_eq
      · rintro (⟨w, hw, hw_eq⟩ | ⟨_, _, hw_eq⟩)
        · left
          rw [MulAction.toPerm_apply, mem_smul_powersetCard_iff_inv] at hw
          exact ⟨π₁⁻¹ u, (Sum.inl.inj hw_eq) ▸ hw, rfl⟩
        · simp [embR] at hw_eq
    | inr v =>
      have hinv : (π₁.sumCongr π₂)⁻¹ (Sum.inr v) = Sum.inr (π₂⁻¹ v) := by
        simp [Equiv.Perm.sumCongr]
      rw [hinv, Finset.mem_map, Finset.mem_map, Finset.mem_map, Finset.mem_map]
      constructor
      · rintro (⟨_, _, hw_eq⟩ | ⟨w, hw, hw_eq⟩)
        · simp [embL] at hw_eq
        · right
          refine ⟨v, ?_, rfl⟩
          rw [MulAction.toPerm_apply, mem_smul_powersetCard_iff_inv]
          exact (Sum.inr.inj hw_eq) ▸ hw
      · rintro (⟨_, _, hw_eq⟩ | ⟨w, hw, hw_eq⟩)
        · simp [embL] at hw_eq
        · right
          rw [MulAction.toPerm_apply, mem_smul_powersetCard_iff_inv] at hw
          exact ⟨π₂⁻¹ v, (Sum.inr.inj hw_eq) ▸ hw, rfl⟩
  rw [← Equiv.Perm.fullCycleType_permCongr e, hconj, fullCycleType_sigmaCongrRight_fin]

/-! #### Minimal-period and orbit-size lemmas on subset and product actions -/

private theorem minimalPeriod_eq_of_sameCycle {α : Type*}
    (σ : Equiv.Perm α) {x y : α} (h : σ.SameCycle x y) :
    Function.minimalPeriod σ x = Function.minimalPeriod σ y := by
  rw [← Equiv.Perm.ncard_setOf_sameCycle, ← Equiv.Perm.ncard_setOf_sameCycle]
  congr 1
  ext z
  exact ⟨fun hxz ↦ (h.symm).trans hxz, fun hyz ↦ h.trans hyz⟩

/-- Every part `d` in `σ.fullCycleType` equals `Function.minimalPeriod σ x` for some `x : α`. -/
theorem exists_minimalPeriod_eq_of_mem_fullCycleType {α : Type*}
    [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) {d : ℕ} (hd : d ∈ σ.fullCycleType) :
    ∃ x : α, Function.minimalPeriod σ x = d := by
  classical
  let f : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ :=
    Quotient.lift (Function.minimalPeriod σ) (fun _ _ h ↦ minimalPeriod_eq_of_sameCycle σ h)
  have hf := Equiv.Perm.fullCycleType_eq_map_univ σ (Equiv.refl _) (f := f) (fun _ ↦ rfl)
  rw [hf, Multiset.mem_map] at hd
  obtain ⟨q, _, rfl⟩ := hd
  refine Quotient.inductionOn q fun x ↦ ⟨x, rfl⟩

/-- `(σ ^ m) x = x` if and only if `Function.minimalPeriod σ x ∣ m`. -/
theorem pow_apply_eq_self_iff_minimalPeriod_dvd {α : Type*}
    (σ : Equiv.Perm α) (x : α) (m : ℕ) :
    (σ ^ m) x = x ↔ Function.minimalPeriod σ x ∣ m := by
  have hper : Function.IsPeriodicPt σ m x ↔ (σ ^ m) x = x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
  rw [← hper]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- Minimal period of a product permutation `τ₁.prodCongr τ₂` at `p = (x, y)` is the `lcm` of the
component minimal periods. -/
theorem minimalPeriod_prodCongr {α β : Type*}
    (τ₁ : Equiv.Perm α) (τ₂ : Equiv.Perm β) (p : α × β) :
    Function.minimalPeriod (τ₁.prodCongr τ₂) p =
      Nat.lcm (Function.minimalPeriod τ₁ p.1) (Function.minimalPeriod τ₂ p.2) := by
  let π : Equiv.Perm (α × β) := τ₁.prodCongr τ₂
  have hpow_prod : ∀ m : ℕ, (π ^ m) p = ((τ₁ ^ m) p.1, (τ₂ ^ m) p.2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', pow_succ']
      rfl
  apply Nat.dvd_antisymm
  · rw [← pow_apply_eq_self_iff_minimalPeriod_dvd, hpow_prod]
    exact Prod.ext
      ((pow_apply_eq_self_iff_minimalPeriod_dvd τ₁ p.1 _).mpr (Nat.dvd_lcm_left _ _))
      ((pow_apply_eq_self_iff_minimalPeriod_dvd τ₂ p.2 _).mpr (Nat.dvd_lcm_right _ _))
  · have hself : (π ^ Function.minimalPeriod π p) p = p :=
      (pow_apply_eq_self_iff_minimalPeriod_dvd π p _).mpr dvd_rfl
    rw [hpow_prod] at hself
    exact Nat.lcm_dvd
      ((pow_apply_eq_self_iff_minimalPeriod_dvd τ₁ p.1 _).mp (congrArg Prod.fst hself))
      ((pow_apply_eq_self_iff_minimalPeriod_dvd τ₂ p.2 _).mp (congrArg Prod.snd hself))

/-- If every cycle of `σ` has length `d > 0`, then `σ.fullCycleType` consists of
`Fintype.card α / d` copies of `d`. -/
theorem fullCycleType_eq_replicate_of_forall_mem {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {d : ℕ} (hd : 0 < d) (hall : ∀ c ∈ σ.fullCycleType, c = d) :
    σ.fullCycleType = Multiset.replicate (Fintype.card α / d) d := by
  have hrep : σ.fullCycleType = Multiset.replicate σ.fullCycleType.card d :=
    Multiset.eq_replicate_card.mpr hall
  have hsum := Equiv.Perm.sum_fullCycleType σ
  rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hcard : σ.fullCycleType.card = Fintype.card α / d := by
    rw [← hsum, Nat.mul_div_cancel _ hd]
  rwa [hcard] at hrep

/-- Full cycle type of `τ₁.prodCongr τ₂` when all elements of `α` have minimal period `d₁` and all
elements of `β` have minimal period `d₂`. -/
theorem fullCycleType_prodCongr_of_replicate {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (τ₁ : Equiv.Perm α) (τ₂ : Equiv.Perm β) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h₁ : ∀ x : α, Function.minimalPeriod τ₁ x = d₁)
    (h₂ : ∀ y : β, Function.minimalPeriod τ₂ y = d₂) :
    Equiv.Perm.fullCycleType (τ₁.prodCongr τ₂) =
      Multiset.replicate ((Fintype.card α * Fintype.card β) / Nat.lcm d₁ d₂) (Nat.lcm d₁ d₂) := by
  have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁ hd₂
  rw [fullCycleType_eq_replicate_of_forall_mem (τ₁.prodCongr τ₂) hlcm_pos, Fintype.card_prod]
  intro c hc
  obtain ⟨p, rfl⟩ := exists_minimalPeriod_eq_of_mem_fullCycleType (τ₁.prodCongr τ₂) hc
  rw [minimalPeriod_prodCongr, h₁ p.1, h₂ p.2]

private theorem minimalPeriod_eq_of_prime_pow_eq_one_no_fixed {α : Type*}
    {p : ℕ} (hp : Nat.Prime p) (τ : Equiv.Perm α) (hpow : τ ^ p = 1)
    (hnofix : ∀ x : α, τ x ≠ x) (x : α) :
    Function.minimalPeriod τ x = p := by
  have hdvd : Function.minimalPeriod τ x ∣ p := by
    rw [← pow_apply_eq_self_iff_minimalPeriod_dvd, hpow, Equiv.Perm.one_apply]
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exfalso
    have hfix : (τ ^ 1) x = x :=
      (pow_apply_eq_self_iff_minimalPeriod_dvd τ x 1).mpr (h1 ▸ dvd_rfl)
    exact hnofix x (by simpa using hfix)
  · exact hp_eq

open scoped Fin.CommRing in
/-- The `m`-th power of `finRotate m` is the identity permutation. -/
theorem finRotate_pow_self (m : ℕ) : (finRotate m) ^ m = 1 := by
  rcases m with _ | m
  · ext x; exact Fin.elim0 x
  · have : NeZero (m + 1) := ⟨by omega⟩
    have hpow : ∀ (k : ℕ) (x : Fin (m + 1)),
        ((finRotate (m + 1) ^ k) : Equiv.Perm (Fin (m + 1))) x = x + (↑k : Fin (m + 1)) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]
        push_cast; ring
    refine Equiv.Perm.ext fun x ↦ ?_
    have h0 : (↑(m + 1) : Fin (m + 1)) = 0 := Fin.ext (by simp)
    rw [hpow (m + 1) x, h0, add_zero, Equiv.Perm.one_apply]

open scoped Fin.CommRing in
private theorem toPerm_powersetCard_finRotate_no_fixed {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m)
    (s : Set.powersetCard (Fin m) r) :
    (MulAction.toPerm (finRotate m) : Equiv.Perm (Set.powersetCard (Fin m) r)) s ≠ s := by
  have : NeZero m := ⟨by omega⟩
  intro hfix
  have hpow_smul : ∀ k : ℕ, ((finRotate m ^ k) • s : Set.powersetCard (Fin m) r) = s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih]
      exact hfix
  have hpow_fin : ∀ (k : ℕ) (x : Fin m),
      ((finRotate m ^ k) : Equiv.Perm (Fin m)) x = x + (↑k : Fin m) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]
      push_cast; ring
  have hc_pos : 0 < s.1.card := by rw [Set.powersetCard.mem_iff.mp s.2]; omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hc_pos
  have huniv : s.1 = Finset.univ := by
    ext y
    simp only [Finset.mem_univ, iff_true]
    let k : ℕ := (y - x₀).val
    have hk : ((finRotate m ^ k)⁻¹) y = x₀ := by
      apply (finRotate m ^ k).injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hpow_fin]
      have hcast : (↑k : Fin m) = y - x₀ := by dsimp [k]; simp
      rw [hcast]; abel
    have hmem : y ∈ (((finRotate m ^ k) • s : Set.powersetCard (Fin m) r) : Finset (Fin m)) := by
      rw [mem_smul_powersetCard_iff_inv, hk]
      exact hx₀
    rwa [hpow_smul k] at hmem
  have hcard := Set.powersetCard.mem_iff.mp s.2
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- For prime `p` and `1 ≤ r < p`, every `r`-subset of `Fin p` has minimal period `p` under
`finRotate p`. -/
theorem minimalPeriod_toPerm_powersetCard_finRotate_prime {p r : ℕ}
    (hp : Nat.Prime p) (hr1 : 1 ≤ r) (hrp : r < p)
    (s : Set.powersetCard (Fin p) r) :
    Function.minimalPeriod
      (MulAction.toPerm (finRotate p) : Equiv.Perm (Set.powersetCard (Fin p) r)) s = p := by
  refine minimalPeriod_eq_of_prime_pow_eq_one_no_fixed hp _ ?_
    (toPerm_powersetCard_finRotate_no_fixed hr1 hrp) s
  change (((MulAction.toPermHom (Equiv.Perm (Fin p))
    (Set.powersetCard (Fin p) r)) (finRotate p)) ^ p) = 1
  rw [← map_pow, finRotate_pow_self p, map_one]

/-- `Set.powersetCard α 0` has a unique element (`∅`). -/
abbrev uniquePowersetCardZero (α : Type*) : Unique (Set.powersetCard α 0) where
  default := ⟨∅, by simp [Set.powersetCard.mem_iff]⟩
  uniq s := Subtype.ext (Finset.card_eq_zero.mp (Set.powersetCard.mem_iff.mp s.2))

/-- `Set.powersetCard (Fin m) m` has a unique element (`Finset.univ`). -/
abbrev uniquePowersetCardSelf (m : ℕ) : Unique (Set.powersetCard (Fin m) m) where
  default := ⟨Finset.univ, by simp [Set.powersetCard.mem_iff]⟩
  uniq s := Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.subset_univ s.1)
    (by rw [Set.powersetCard.mem_iff.mp s.2, Finset.card_univ, Fintype.card_fin]))

/-- Every element of a subsingleton type has minimal period `1` under any permutation. -/
theorem minimalPeriod_of_subsingleton {α : Type*} [Subsingleton α]
    (σ : Equiv.Perm α) (x : α) : Function.minimalPeriod σ x = 1 := by
  apply Nat.dvd_antisymm
  · rw [← pow_apply_eq_self_iff_minimalPeriod_dvd]
    exact Subsingleton.elim _ _
  · have hpos : 0 < Function.minimalPeriod σ x :=
      Function.minimalPeriod_pos_of_mem_periodicPts (by
        rw [Function.mem_periodicPts]
        exact ⟨1, Nat.zero_lt_one, Subsingleton.elim _ _⟩)
    exact Nat.one_dvd _

/-- Every permutation of a `Unique` finite type has `fullCycleType = {1}`. -/
theorem fullCycleType_of_unique {α : Type*} [Fintype α] [DecidableEq α] [Unique α]
    (σ : Equiv.Perm α) : σ.fullCycleType = {1} := by
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle (x := default) σ
    (fun y ↦ by rw [Unique.eq_default y]), Fintype.card_unique]

/-- `Set.powersetCard (Fin m) r` is empty whenever `m < r`. -/
theorem isEmpty_powersetCard_of_gt {m r : ℕ} (h : m < r) :
    IsEmpty (Set.powersetCard (Fin m) r) :=
  ⟨fun s ↦ by
    have hc := Finset.card_le_univ s.1
    rw [Set.powersetCard.mem_iff.mp s.2, Fintype.card_fin] at hc
    omega⟩

end TwoRowInfrastructure

/-! ### 3. Boundary Case `n = 4` (`S^{(2,2)}`) and Small-`n` Classifications (`2 ≤ n ≤ 5`) -/

section SmallNAndFourErratum

private noncomputable def threeCycleFour : Equiv.Perm (Fin 4) :=
  (finSumFinEquiv.trans (finCongr (by decide : 3 + 1 = 4))).permCongr
    ((finRotate 3).sumCongr (finRotate 1))

private theorem parts_partition_threeCycleFour :
    threeCycleFour.partition.parts = {3, 1} := by
  rw [threeCycleFour, Equiv.Perm.parts_partition_permCongr, ← Equiv.Perm.fullCycleType_def,
    fullCycleType_sumCongr_perm, Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
    TauCeti.parts_partition_finRotate (by decide), TauCeti.parts_partition_finRotate (by decide)]
  rfl

private theorem sign_threeCycleFour : Equiv.Perm.sign threeCycleFour = 1 := by
  rw [sign_perm_eq_neg_one_pow_evenPartCount, evenPartCount_def, parts_partition_threeCycleFour]
  decide

/-- Erratum 2 (`main.tex:180, 457, 459, 826`): on `S_4`, every `3`-cycle `σ ∈ C_{(3, 1)}` has
characteristic polynomial `Φ_3(X) = X^2 + X + 1` on `S^{(2, 2)}`. -/
theorem charpoly_spechtModuleℂ_twoRow_two_four_three_cycle {σ : Equiv.Perm (Fin 4)}
    (hσ : σ.partition.parts = {3, 1}) :
    ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 4 2 (by decide))).ρ σ).charpoly =
      Polynomial.cyclotomic 3 ℂ := by
  have hparts : σ.partition.parts = threeCycleFour.partition.parts :=
    hσ.trans parts_partition_threeCycleFour.symm
  rw [charpoly_eq_of_parts_partition_eq _ hparts]
  have hstep := FDRep.charpoly_permutationModuleFDRep_twoRow_two_ℂ (n := 4) (by decide)
    threeCycleFour
  have hM1 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 4 1 (by decide))).ρ threeCycleFour).charpoly =
      (X ^ 3 - 1) * (X - 1) := by
    rw [charpoly_permutationModuleFDRep_twoRow_one_ℂ (by decide) threeCycleFour,
      parts_partition_threeCycleFour]
    simp [pow_one]
  have hM2 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 4 2 (by decide))).ρ threeCycleFour).charpoly =
      (X ^ 3 - 1) ^ 2 := by
    rw [charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction (by decide) threeCycleFour,
      threeCycleFour, ← powersetCardCongrEquiv_permCongr_toPerm _ 2 _,
      Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_sumCongr,
      Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero]
    have _ : Unique (Set.powersetCard (Fin 1) 0) := uniquePowersetCardZero _
    have _ : Unique (Set.powersetCard (Fin 1) 1) := uniquePowersetCardSelf 1
    have _ : IsEmpty (Set.powersetCard (Fin 1) 2) := isEmpty_powersetCard_of_gt (by decide)
    have _ : IsEmpty (Set.powersetCard (Fin 3) 0 × Set.powersetCard (Fin 1) 2) := inferInstance
    have h0 : Equiv.Perm.fullCycleType
        ((MulAction.toPerm (finRotate 3) : Equiv.Perm (Set.powersetCard (Fin 3) 2)).prodCongr
          (MulAction.toPerm (finRotate 1) : Equiv.Perm (Set.powersetCard (Fin 1) 0))) = {3} := by
      rw [fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 3) (by decide : 0 < 1)
        (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 2)
          (by decide) (by decide))
        (minimalPeriod_of_subsingleton _)]
      have hc : Fintype.card (Set.powersetCard (Fin 3) 2) *
          Fintype.card (Set.powersetCard (Fin 1) 0) = 3 := by
        rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin, Fintype.card_unique]
        decide
      rw [hc]; rfl
    have h1 : Equiv.Perm.fullCycleType
        ((MulAction.toPerm (finRotate 3) : Equiv.Perm (Set.powersetCard (Fin 3) 1)).prodCongr
          (MulAction.toPerm (finRotate 1) : Equiv.Perm (Set.powersetCard (Fin 1) 1))) = {3} := by
      rw [fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 3) (by decide : 0 < 1)
        (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 1)
          (by decide) (by decide))
        (minimalPeriod_of_subsingleton _)]
      have hc : Fintype.card (Set.powersetCard (Fin 3) 1) *
          Fintype.card (Set.powersetCard (Fin 1) 1) = 3 := by
        rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin, Fintype.card_unique]
        decide
      rw [hc]; rfl
    have h2 : Equiv.Perm.fullCycleType
        ((MulAction.toPerm (finRotate 3) : Equiv.Perm (Set.powersetCard (Fin 3) 0)).prodCongr
          (MulAction.toPerm (finRotate 1) : Equiv.Perm (Set.powersetCard (Fin 1) 2))) = 0 :=
      Equiv.Perm.fullCycleType_of_isEmpty _
    rw [h0, h1, h2, add_zero]
    simp [sq]
  rw [hM2, hM1] at hstep
  have hcyc : Polynomial.cyclotomic 3 ℂ * ((X ^ 3 - 1) * (X - 1)) = (X ^ 3 - 1 : ℂ[X]) ^ 2 := by
    rw [Polynomial.cyclotomic_three]; ring
  have hne : ((X ^ 3 - 1 : ℂ[X]) * (X - 1)) ≠ 0 :=
    mul_ne_zero (monic_X_pow_sub_C (1 : ℂ) (by decide)).ne_zero (Polynomial.X_sub_C_ne_zero 1)
  exact mul_right_cancel₀ hne (hstep.symm.trans hcyc.symm)

/-- Counterexample to Lemma `basic_lem` at `n = 4` (`main.tex:459`,
`README.md#formalization-notes` #2): there exists
an even permutation in `S_4` without `1` as an eigenvalue on `S^{(2, 2)} = S^{(2^2, 1^0)}`. -/
theorem exists_even_perm_not_hasEigenvalue_one_twoRow_two_four :
    ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧
      ¬ Module.End.HasEigenvalue
        ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 4 2 (by decide))).ρ σ) 1 := by
  refine ⟨threeCycleFour, sign_threeCycleFour, ?_⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_spechtModuleℂ_twoRow_two_four_three_cycle parts_partition_threeCycleFour,
    Polynomial.cyclotomic_three, Polynomial.IsRoot.def]
  norm_num

/-- Non-unisingularity of `S^{(2, 2)}` on `S_4` (`README.md#formalization-notes` #2). -/
theorem not_isUnisingular_spechtModuleℂ_twoRow_two_four :
    ¬ IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 4 2 (by decide))) := by
  rw [not_isUnisingular_iff_exists_not_hasEigenvalue]
  obtain ⟨σ, _, hnot⟩ := exists_even_perm_not_hasEigenvalue_one_twoRow_two_four
  exact ⟨σ, hnot⟩

/-- Non-unisingularity of `S^{(2, 2)}|_{A_4}` (`README.md#formalization-notes` #2). -/
theorem not_isUnisingular_res_alternatingGroup_twoRow_two_four :
    ¬ IsUnisingular ((alternatingGroup (Fin 4)).resFDRep
      (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 4 2 (by decide)))) := by
  rw [isUnisingular_res_alternatingGroup_iff]
  push Not
  exact exists_even_perm_not_hasEigenvalue_one_twoRow_two_four

private theorem partition_eq_of_sort_eq_list {n : ℕ} {μ ν : n.Partition} {L : List ℕ}
    (hμ : μ.parts.sort (· ≥ ·) = L) (hν : ν.parts = Multiset.ofList L) : μ = ν := by
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq (r := (· ≥ ·)) μ.parts, hμ, hν]

private theorem sort_parts_two (μ : Nat.Partition 2) :
    μ.parts.sort (· ≥ ·) = [2] ∨ μ.parts.sort (· ≥ ·) = [1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 2 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  all_goals simp_all
  all_goals omega

private theorem sort_parts_three (μ : Nat.Partition 3) :
    μ.parts.sort (· ≥ ·) = [3] ∨ μ.parts.sort (· ≥ ·) = [2, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 3 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

/-- Exhaustive Specht unisingularity classification for `S_2` (`main.tex:822`, `1` of `2`
unisingular): `S^μ` is unisingular iff `μ = (2)`. -/
theorem isUnisingular_classification_two (μ : Nat.Partition 2) :
    IsUnisingular (TauCeti.spechtModuleℂ μ) ↔ μ.parts.sort (· ≥ ·) = [2] := by
  rcases sort_parts_two μ with h | h
  · have hμ : μ = Nat.Partition.indiscrete 2 :=
      partition_eq_of_sort_eq_list h (Nat.Partition.indiscrete_parts (by decide))
    rw [h, hμ]
    exact ⟨fun _ ↦ rfl, fun _ ↦ isUnisingular_spechtModuleℂ_indiscrete 2⟩
  · have hμ : μ = TauCeti.Nat.Partition.ones 2 :=
      partition_eq_of_sort_eq_list h (TauCeti.Nat.Partition.ones_parts 2)
    rw [h, hμ]
    exact ⟨fun hu ↦ absurd hu (not_isUnisingular_spechtModuleℂ_ones (by decide)),
      fun hc ↦ by cases hc⟩

/-- Exhaustive Specht unisingularity classification for `S_3` (`main.tex:824`, `1` of `3`
unisingular): `S^μ` is unisingular iff `μ = (3)`. -/
theorem isUnisingular_classification_three (μ : Nat.Partition 3) :
    IsUnisingular (TauCeti.spechtModuleℂ μ) ↔ μ.parts.sort (· ≥ ·) = [3] := by
  rcases sort_parts_three μ with h | h | h
  · have hμ : μ = Nat.Partition.indiscrete 3 :=
      partition_eq_of_sort_eq_list h (Nat.Partition.indiscrete_parts (by decide))
    rw [h, hμ]
    exact ⟨fun _ ↦ rfl, fun _ ↦ isUnisingular_spechtModuleℂ_indiscrete 3⟩
  · have hμ : μ = Nat.Partition.hookPartition 3 1 :=
      partition_eq_of_sort_eq_list h (by rw [Nat.Partition.hookPartition_parts (by decide)]; rfl)
    rw [h, hμ]
    exact ⟨fun hu ↦ absurd hu (not_isUnisingular_spechtModuleℂ_hookPartition_one (by decide)),
      fun hc ↦ by cases hc⟩
  · have hμ : μ = TauCeti.Nat.Partition.ones 3 :=
      partition_eq_of_sort_eq_list h (TauCeti.Nat.Partition.ones_parts 3)
    rw [h, hμ]
    exact ⟨fun hu ↦ absurd hu (not_isUnisingular_spechtModuleℂ_ones (by decide)),
      fun hc ↦ by cases hc⟩

/-- Exhaustive Specht unisingularity classification for `S_4` (`main.tex:826`,
`README.md#formalization-notes` #2):
among the `5` irreducible Specht modules of `S_4`, exactly `2` — `S^{(4)}` and `S^{(2, 1, 1)}` —
are unisingular (`S^{(3, 1)}`, `S^{(2, 2)}`, and `S^{(1^4)}` are not). -/
theorem isUnisingular_classification_four (μ : Nat.Partition 4) :
    IsUnisingular (TauCeti.spechtModuleℂ μ) ↔
      μ.parts.sort (· ≥ ·) = [4] ∨ μ.parts.sort (· ≥ ·) = [2, 1, 1] := by
  rcases μ.sort_parts_four with h | h | h | h | h
  · have hμ : μ = Nat.Partition.indiscrete 4 :=
      partition_eq_of_sort_eq_list h (Nat.Partition.indiscrete_parts (by decide))
    rw [h, hμ]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isUnisingular_spechtModuleℂ_indiscrete 4⟩
  · have hμ : μ = Nat.Partition.hookPartition 4 1 :=
      partition_eq_of_sort_eq_list h (by rw [Nat.Partition.hookPartition_parts (by decide)]; rfl)
    rw [h, hμ]
    exact ⟨fun hu ↦ absurd hu (not_isUnisingular_spechtModuleℂ_hookPartition_one (by decide)),
      by rintro (hc | hc) <;> cases hc⟩
  · have hμ : μ = Nat.Partition.twoRow 4 2 (by decide) :=
      partition_eq_of_sort_eq_list h (by
        rw [Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 2)]; rfl)
    rw [h, hμ]
    exact ⟨fun hu ↦ absurd hu not_isUnisingular_spechtModuleℂ_twoRow_two_four,
      by rintro (hc | hc) <;> cases hc⟩
  · have hμ : μ = Nat.Partition.hookPartition 4 (4 - 2) :=
      partition_eq_of_sort_eq_list h (by rw [Nat.Partition.hookPartition_parts (by decide)]; rfl)
    rw [h, hμ]
    have huni : IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition 4 (4 - 2))) :=
      (isUnisingular_spechtModuleℂ_two_ones_iff (n := 4) (by decide)).mpr (by decide)
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ huni⟩
  · have hμ : μ = TauCeti.Nat.Partition.ones 4 :=
      partition_eq_of_sort_eq_list h (TauCeti.Nat.Partition.ones_parts 4)
    rw [h, hμ]
    exact ⟨fun hu ↦ absurd hu (not_isUnisingular_spechtModuleℂ_ones (by decide)),
      by rintro (hc | hc) <;> cases hc⟩

/-- Exhaustive Specht unisingularity classification for `S_5` (`main.tex:828`, `3` of `7`
unisingular): among the `7` Specht modules of `S_5`, `S^{(5)}`, `S^{(3, 2)}`, and `S^{(3, 1, 1)}`
are unisingular, while `S^{(4, 1)}`, `S^{(2, 2, 1)}`, `S^{(2, 1, 1, 1)}`, and `S^{(1^5)}` are
not. -/
theorem isUnisingular_classification_five (μ : Nat.Partition 5) :
    IsUnisingular (TauCeti.spechtModuleℂ μ) ↔
      μ.parts.sort (· ≥ ·) = [5] ∨ μ.parts.sort (· ≥ ·) = [3, 2] ∨
        μ.parts.sort (· ≥ ·) = [3, 1, 1] := by
  rcases μ.sort_parts_five with h | h | h | h | h | h | h
  · have hμ : μ = Nat.Partition.indiscrete 5 :=
      partition_eq_of_sort_eq_list h (Nat.Partition.indiscrete_parts (by decide))
    rw [h, hμ]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isUnisingular_spechtModuleℂ_indiscrete 5⟩
  · have hμ : μ = Nat.Partition.hookPartition 5 1 :=
      partition_eq_of_sort_eq_list h (by rw [Nat.Partition.hookPartition_parts (by decide)]; rfl)
    rw [h, hμ]
    exact ⟨fun hu ↦ absurd hu (not_isUnisingular_spechtModuleℂ_hookPartition_one (by decide)),
      by rintro (hc | hc | hc) <;> cases hc⟩
  · have hμ : μ = Nat.Partition.twoRow 5 2 (by decide) :=
      partition_eq_of_sort_eq_list h (by
        rw [Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 2)]; rfl)
    rw [h, hμ]
    exact ⟨fun _ ↦ Or.inr (Or.inl rfl),
      fun _ ↦ isUnisingular_spechtModuleℂ_twoRow_two (n := 5) (by decide)⟩
  · have hμ : μ = Nat.Partition.hookPartition 5 2 :=
      partition_eq_of_sort_eq_list h (by rw [Nat.Partition.hookPartition_parts (by decide)]; rfl)
    rw [h, hμ]
    have huni := (mainthm_gammaShaped (n := 5) (by decide)).2.1 2 (by decide) (by decide)
    exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ huni⟩
  · have hμ : μ = (Nat.Partition.twoRow 5 2 (by decide)).conjugate :=
      partition_eq_of_sort_eq_list h (by rw [twoTwoOnes_parts (by decide)]; rfl)
    rw [h, hμ]
    exact ⟨fun hu ↦ absurd hu (not_isUnisingular_spechtModuleℂ_twoTwoOnes_of_odd (by decide)
      (by decide)), by rintro (hc | hc | hc) <;> cases hc⟩
  · have hμ : μ = Nat.Partition.hookPartition 5 (5 - 2) :=
      partition_eq_of_sort_eq_list h (by rw [Nat.Partition.hookPartition_parts (by decide)]; rfl)
    rw [h, hμ]
    have hnot : ¬ IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition 5 (5 - 2))) :=
      fun hu ↦ absurd ((isUnisingular_spechtModuleℂ_two_ones_iff (n := 5) (by decide)).mp hu)
        (by decide)
    exact ⟨fun hu ↦ absurd hu hnot, by rintro (hc | hc | hc) <;> cases hc⟩
  · have hμ : μ = TauCeti.Nat.Partition.ones 5 :=
      partition_eq_of_sort_eq_list h (TauCeti.Nat.Partition.ones_parts 5)
    rw [h, hμ]
    exact ⟨fun hu ↦ absurd hu (not_isUnisingular_spechtModuleℂ_ones (by decide)),
      by rintro (hc | hc | hc) <;> cases hc⟩

end SmallNAndFourErratum

end Papers.arxiv_2406_16558
