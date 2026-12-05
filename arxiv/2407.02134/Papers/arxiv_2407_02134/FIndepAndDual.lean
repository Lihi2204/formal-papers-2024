module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Lang, Clélia de Mulatier, Rick Quax,
   Patrick Forré, "Abstract Markov Random Fields", arXiv:2407.02134 (v1),
   https://arxiv.org/abs/2407.02134v1, DOI: https://doi.org/10.46298/compositionality-8-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02134.HuTheorem
public import Papers.arxiv_2407_02134.Separoids

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# $CR$-Independence, Separoid Structure, and $CR$-Dual Total Correlation

Formalization of Sections 4.2 and 4.3 (`def:F_independence`, `pro:F-separoid`,
`pro:weird_conditioning_trick`, `def:conditional_mutual_independence_F`,
`pro:weird_mutual_conditioning_trick`, `pro:pairwise_independence_characterization`,
`def:(dual)_total_correlation`, `thm:charac_using_dual`) of Leon Lang, Clélia de Mulatier,
Rick Quax, and Patrick Forré, *Abstract Markov Random Fields* (`arXiv:2407.02134v1`,
DOI `10.46298/compositionality-8-1`).

## Main declarations

- `fIndep`, `fIndep_def`, `fIndep_iff`, `fIndep_eq_add_sub`, `fIndep.symm`,
  `isSeparoid_fIndep`, `fIndep.mul_cond`.
- `IsFCondMutIndep`, `isFCondMutIndep_def`, `isFCondMutIndep_iff`, `IsFCondMutIndep.mul_cond`,
  `isFCondMutIndep_zero`, `isFCondMutIndep_one`.
- `fIndep_iff_smul_mul`, `fIndep_iff_smul_mul_cond`, `fIndep_iff_smul_left`,
  `fIndep_iff_smul_right`, `tfae_fIndep`.
- `totalCorrelation`, `totalCorrelation_def`, `finsetTotalCorrelation`,
  `finsetTotalCorrelation_def`, `finsetTotalCorrelation_univ`, `totalCorrelation_zero_n`,
  `totalCorrelation_one`, `totalCorrelation_two`, `finsetTotalCorrelation_empty`,
  `finsetTotalCorrelation_singleton`, `totalCorrelation_comp_orderIsoOfFin`,
  `finsetTotalCorrelation_Icc_zero_last`, `finsetTotalCorrelation_Icc_eq_totalCorrelation`.
- `dualTotalCorrelation`, `dualTotalCorrelation_def`, `finsetDualTotalCorrelation`,
  `finsetDualTotalCorrelation_def`, `finsetDualTotalCorrelation_univ`,
  `dualTotalCorrelation_zero_n`, `dualTotalCorrelation_one`, `dualTotalCorrelation_two`,
  `finsetDualTotalCorrelation_empty`, `finsetDualTotalCorrelation_singleton`,
  `dualTotalCorrelation_comp_orderIsoOfFin`, `finsetDualTotalCorrelation_Icc_zero_last`,
  `finsetDualTotalCorrelation_Icc_eq_dualTotalCorrelation`.
- `tfae_isFCondMutIndep_dual`, `isFCondMutIndep_iff_smul_dualTotalCorrelation`,
  `isFCondMutIndep_iff_finsetIterCR`, `isFCondMutIndep_iff_forall_erase`.

## Source correspondence

From `markov_random_fields.tex` (`arXiv:2407.02134v1`):
- `def:F_independence` (L753–761): `fIndep`, `fIndep_def`, `fIndep_iff`, `fIndep_eq_add_sub`.
- `pro:F-separoid` (L1315–1369): `isSeparoid_fIndep`.
- `pro:weird_conditioning_trick` (L1373–1385): `fIndep.mul_cond`.
- `def:conditional_mutual_independence_F` (L1417–1426): `IsFCondMutIndep`.
- `pro:weird_mutual_conditioning_trick` (L1430–1441): `IsFCondMutIndep.mul_cond`.
- `pro:pairwise_independence_characterization` (L1448–1480): `tfae_fIndep` and individual
  `fIndep_iff_*` equivalences.
- `def:(dual)_total_correlation` (L1491–1509): `totalCorrelation`, `dualTotalCorrelation`,
  `finsetTotalCorrelation`, `finsetDualTotalCorrelation`.
- `thm:charac_using_dual` (L1523–1584): `tfae_isFCondMutIndep_dual` and individual
  `isFCondMutIndep_iff_*` equivalences.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators

section FIndep

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Conditional `F`-independence `X ⊥_F Y | Z`, defined by `Z • iterCR F ![X, Y] = 0`
(`def:F_independence`). -/
def fIndep (F : M → G) (X Y Z : M) : Prop :=
  Z • iterCR F ![X, Y] = 0

/-- Definitional equality for `fIndep`. -/
lemma fIndep_def (F : M → G) (X Y Z : M) :
    fIndep F X Y Z = (Z • iterCR F ![X, Y] = 0) := rfl

/-- Characterization of `fIndep`. -/
@[simp, grind =] lemma fIndep_iff {F : M → G} {X Y Z : M} :
    fIndep F X Y Z ↔ Z • iterCR F ![X, Y] = 0 := Iff.rfl

/-- Under `IsChainRule F`, `fIndep F X Y Z` is equivalent to `Z • (F X + F Y - F (X * Y)) = 0`. -/
theorem fIndep_eq_add_sub {F : M → G} (hF : IsChainRule F) (X Y Z : M) :
    fIndep F X Y Z ↔ Z • (F X + F Y - F (X * Y)) = 0 := by
  rw [fIndep_iff, iterCR_two_of_isChainRule hF]

/-- Symmetry of `fIndep` under `IsChainRule F`. -/
theorem fIndep.symm {F : M → G} (hF : IsChainRule F) {X Y Z : M} (h : fIndep F X Y Z) :
    fIndep F Y X Z := by
  rw [fIndep_eq_add_sub hF] at h ⊢
  rwa [add_comm (F Y), mul_comm Y X]

private lemma finsetProd_pair {n : ℕ} (V : Fin n → M) {i j : Fin n} (hij : i ≠ j) :
    finsetProd V {i, j} = V i * V j := by
  rw [finsetProd_insert V (Finset.notMem_singleton.mpr hij), finsetProd_singleton]

private lemma unionDisk_pair {n : ℕ} (i j : Fin n) :
    unionDisk ({i, j} : Finset (Fin n)) = disk i ∪ disk j := by
  rw [← Finset.singleton_union, unionDisk_union, unionDisk_singleton, unionDisk_singleton]

private lemma huMeasure_sdiff_eq_smul {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (V : Fin n → M) (A J : Finset (Fin n)) :
    huMeasure F V (unionDisk A \ unionDisk J) = finsetProd V J • F (finsetProd V A) := by
  have h := huMeasure_eq_iterCR hF hidem V J ![A]
  have hinter : (⋂ k : Fin 1, unionDisk (![A] k)) = unionDisk A := by
    ext p; simp only [Set.mem_iInter, Fin.forall_fin_one]; rfl
  simpa only [hinter, iterCR_zero, Matrix.cons_val_zero] using h

private lemma huMeasure_inter_sdiff_eq_iterCR {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (V : Fin n → M) (A B J : Finset (Fin n)) :
    huMeasure F V ((unionDisk A ∩ unionDisk B) \ unionDisk J) =
      finsetProd V J • iterCR F ![finsetProd V A, finsetProd V B] := by
  have h := huMeasure_eq_iterCR hF hidem V J ![A, B]
  have hinter : (⋂ k : Fin 2, unionDisk (![A, B] k)) = unionDisk A ∩ unionDisk B := by
    ext p; simp only [Set.mem_iInter, Fin.forall_fin_two, Set.mem_inter_iff]; rfl
  have hvec : (fun k : Fin 2 ↦ finsetProd V (![A, B] k)) =
      ![finsetProd V A, finsetProd V B] := by
    funext k; fin_cases k <;> rfl
  rw [hinter, hvec] at h
  exact h

/-- `(M, fIndep F)` forms a separoid whenever `F` satisfies the chain rule and `M` is idempotent
(`pro:F-separoid`). -/
theorem isSeparoid_fIndep {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) : IsSeparoid (fIndep F) := by
  refine isSeparoid_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y Z h
    let V : Fin 3 → M := ![X, Y, Z]
    have h1 := huMeasure_inter_sdiff_eq_iterCR hF hidem V {0} {1} {2}
    have h2 := huMeasure_inter_sdiff_eq_iterCR hF hidem V {1} {0} {2}
    simp only [finsetProd_singleton, V, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h1 h2
    rw [fIndep_iff] at h ⊢
    rw [← h2, Set.inter_comm (unionDisk {1}) (unionDisk {0}), h1, h]
  · intro W Y Z hWZ
    let V : Fin 3 → M := ![W, Y, Z]
    have hbase := huMeasure_sdiff_eq_smul hF hidem V {0} {2}
    simp only [finsetProd_singleton, V, Matrix.cons_val_zero, Matrix.cons_val] at hbase
    have hZ : Z • F W = 0 := hF.smul_eq_zero_of_mul_eq (mul_comm Z W ▸ hWZ)
    rw [hZ] at hbase
    have hsub : (unionDisk ({0} : Finset (Fin 3)) ∩ unionDisk {1}) \ unionDisk {2} ⊆
        unionDisk ({0} : Finset (Fin 3)) \ unionDisk {2} :=
      Set.sdiff_subset_sdiff_left Set.inter_subset_left
    have hzero := subset_determination_eq_zero hF hidem V hbase hsub
    have h2 := huMeasure_inter_sdiff_eq_iterCR hF hidem V {0} {1} {2}
    simp only [finsetProd_singleton, V, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h2
    rw [fIndep_iff, ← h2, hzero]
  · intro W X Y Z h
    let V : Fin 4 → M := ![W, X, Y, Z]
    have h1 := huMeasure_inter_sdiff_eq_iterCR hF hidem V {0, 1} {2} {3}
    have h2 := huMeasure_inter_sdiff_eq_iterCR hF hidem V {1} {2} {3}
    rw [finsetProd_pair V (by decide), finsetProd_singleton, finsetProd_singleton] at h1
    rw [finsetProd_singleton, finsetProd_singleton, finsetProd_singleton] at h2
    simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
    rw [fIndep_iff] at h ⊢
    rw [h] at h1
    have hsub : (unionDisk ({1} : Finset (Fin 4)) ∩ unionDisk {2}) \ unionDisk {3} ⊆
        (unionDisk ({0, 1} : Finset (Fin 4)) ∩ unionDisk {2}) \ unionDisk {3} := by
      simp only [unionDisk_singleton, unionDisk_pair]
      intro p hp
      exact ⟨⟨Or.inr hp.1.1, hp.1.2⟩, hp.2⟩
    rw [← h2]
    exact subset_determination_eq_zero hF hidem V h1 hsub
  · intro W X Y Z h
    let V : Fin 4 → M := ![W, X, Y, Z]
    have h1 := huMeasure_inter_sdiff_eq_iterCR hF hidem V {0, 1} {2} {3}
    have h2 := huMeasure_inter_sdiff_eq_iterCR hF hidem V {0} {2} {1, 3}
    rw [finsetProd_pair V (by decide), finsetProd_singleton, finsetProd_singleton] at h1
    rw [finsetProd_pair V (by decide), finsetProd_singleton, finsetProd_singleton] at h2
    simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
    rw [fIndep_iff] at h ⊢
    rw [h] at h1
    have hsub : (unionDisk ({0} : Finset (Fin 4)) ∩ unionDisk {2}) \ unionDisk {1, 3} ⊆
        (unionDisk ({0, 1} : Finset (Fin 4)) ∩ unionDisk {2}) \ unionDisk {3} := by
      intro p hp
      simp only [unionDisk_singleton, unionDisk_pair, Set.mem_sdiff, Set.mem_inter_iff,
        Set.mem_union, not_or] at hp ⊢
      exact ⟨⟨Or.inl hp.1.1, hp.1.2⟩, hp.2.2⟩
    rw [← h2]
    exact subset_determination_eq_zero hF hidem V h1 hsub
  · intro W X Y Z h₁ h₂
    let V : Fin 4 → M := ![W, X, Y, Z]
    have hA := huMeasure_inter_sdiff_eq_iterCR hF hidem V {0, 1} {2} {3}
    have hB := huMeasure_inter_sdiff_eq_iterCR hF hidem V {0} {2} {1, 3}
    have hC := huMeasure_inter_sdiff_eq_iterCR hF hidem V {1} {2} {3}
    rw [finsetProd_pair V (by decide), finsetProd_singleton, finsetProd_singleton] at hA
    rw [finsetProd_pair V (by decide), finsetProd_singleton, finsetProd_singleton] at hB
    rw [finsetProd_singleton, finsetProd_singleton, finsetProd_singleton] at hC
    let B : Set (Atom 4) := (unionDisk {0} ∩ unionDisk {2}) \ unionDisk {1, 3}
    let C : Set (Atom 4) := (unionDisk {1} ∩ unionDisk {2}) \ unionDisk {3}
    let A : Set (Atom 4) := (unionDisk {0, 1} ∩ unionDisk {2}) \ unionDisk {3}
    have hdisj : Disjoint B C := by
      rw [Set.disjoint_left]
      intro p hpB hpC
      simp only [B, C, unionDisk_singleton, unionDisk_pair, Set.mem_sdiff, Set.mem_inter_iff,
        Set.mem_union, not_or] at hpB hpC
      exact hpB.2.1 hpC.1.1
    have hunion : B ∪ C = A := by
      ext p
      simp only [A, B, C, unionDisk_singleton, unionDisk_pair, Set.mem_union, Set.mem_sdiff,
        Set.mem_inter_iff, not_or]
      tauto
    have hadd := (huMeasure_isGroupValuedMeasure F V) hdisj
    rw [hunion] at hadd
    dsimp only [A, B, C, V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hA hB hC hadd
    rw [fIndep_iff] at h₁ h₂ ⊢
    rw [← hA, hadd, hB, hC, h₁, h₂, add_zero]

/-- Preserving `fIndep` under additional conditioning (`pro:weird_conditioning_trick`). -/
theorem fIndep.mul_cond {F : M → G} {X Y Z : M} (h : fIndep F X Y Z) (W : M) :
    fIndep F X Y (W * Z) := by
  rw [fIndep_iff] at h ⊢
  rw [mul_smul, h, smul_zero]

end FIndep

section CondMutIndepAndPairwise

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Conditional mutual `F`-independence of `X : Fin n → M` given `Y : M`
(`def:conditional_mutual_independence_F`). -/
def IsFCondMutIndep {n : ℕ} (F : M → G) (X : Fin n → M) (Y : M) : Prop :=
  IsCondMutIndep (fIndep F) X Y

/-- Definitional equality for `IsFCondMutIndep`. -/
lemma isFCondMutIndep_def {n : ℕ} (F : M → G) (X : Fin n → M) (Y : M) :
    IsFCondMutIndep F X Y = IsCondMutIndep (fIndep F) X Y := rfl

/-- Characterization of `IsFCondMutIndep`. -/
@[simp, grind =] lemma isFCondMutIndep_iff {n : ℕ} {F : M → G} {X : Fin n → M} {Y : M} :
    IsFCondMutIndep F X Y ↔ IsCondMutIndep (fIndep F) X Y := Iff.rfl

/-- Preserving `IsFCondMutIndep` under additional conditioning
(`pro:weird_mutual_conditioning_trick`). -/
theorem IsFCondMutIndep.mul_cond {n : ℕ} {F : M → G} {X : Fin n → M} {Y : M}
    (h : IsFCondMutIndep F X Y) (W : M) :
    IsFCondMutIndep F X (W * Y) :=
  isFCondMutIndep_iff.mpr (isCondMutIndep_iff.mpr fun i ↦
    ((isCondMutIndep_iff.mp (isFCondMutIndep_iff.mp h)) i).mul_cond W)

/-- Any empty family `X : Fin 0 → M` is mutually `F`-independent given any `Y : M`. -/
theorem isFCondMutIndep_zero (F : M → G) (X : Fin 0 → M) (Y : M) :
    IsFCondMutIndep F X Y :=
  isFCondMutIndep_iff.mpr (isCondMutIndep_iff.mpr fun i ↦ Fin.elim0 i)

/-- Any singleton family `X : Fin 1 → M` is mutually `F`-independent given any `Y : M`. -/
theorem isFCondMutIndep_one (F : M → G) (X : Fin 1 → M) (Y : M) :
    IsFCondMutIndep F X Y := by
  rw [isFCondMutIndep_iff, isCondMutIndep_iff]
  intro i
  rcases Fin.eq_zero i with rfl
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
  rw [fIndep_iff, herase, finsetProd_empty, iterCR_two, one_smul, sub_self, smul_zero]

private lemma pair_hu_decomps {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X₁ X₂ Y : M) :
    (Y • F (X₁ * X₂) = Y • F X₁ + Y • F X₂ - Y • iterCR F ![X₁, X₂]) ∧
    (Y • F (X₁ * X₂) = (Y * X₂) • F X₁ + (Y * X₁) • F X₂ + Y • iterCR F ![X₁, X₂]) ∧
    (Y • F X₁ = (Y * X₂) • F X₁ + Y • iterCR F ![X₁, X₂]) ∧
    (Y • F X₂ = (Y * X₁) • F X₂ + Y • iterCR F ![X₁, X₂]) := by
  let V : Fin 3 → M := ![X₁, X₂, Y]
  have hμ := huMeasure_isGroupValuedMeasure F V
  let P : Set (Atom 3) := unionDisk {0} \ unionDisk {1, 2}
  let Q : Set (Atom 3) := unionDisk {1} \ unionDisk {0, 2}
  let R : Set (Atom 3) := (unionDisk {0} ∩ unionDisk {1}) \ unionDisk {2}
  have hP : huMeasure F V P = (Y * X₂) • F X₁ := by
    have h := huMeasure_sdiff_eq_smul hF hidem V {0} {1, 2}
    rw [finsetProd_pair V (by decide), finsetProd_singleton] at h
    simpa only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_comm X₂ Y] using h
  have hQ : huMeasure F V Q = (Y * X₁) • F X₂ := by
    have h := huMeasure_sdiff_eq_smul hF hidem V {1} {0, 2}
    rw [finsetProd_pair V (by decide), finsetProd_singleton] at h
    simpa only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_comm X₁ Y] using h
  have hR : huMeasure F V R = Y • iterCR F ![X₁, X₂] := by
    have h := huMeasure_inter_sdiff_eq_iterCR hF hidem V {0} {1} {2}
    simp only [finsetProd_singleton, V, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    exact h
  have hdisj_PR : Disjoint P R := by
    rw [Set.disjoint_left]
    intro p hpP hpR
    simp only [P, R, unionDisk_singleton, unionDisk_pair, Set.mem_sdiff, Set.mem_inter_iff,
      Set.mem_union, not_or] at hpP hpR
    exact hpP.2.1 hpR.1.2
  have hdisj_QR : Disjoint Q R := by
    rw [Set.disjoint_left]
    intro p hpQ hpR
    simp only [Q, R, unionDisk_singleton, unionDisk_pair, Set.mem_sdiff, Set.mem_inter_iff,
      Set.mem_union, not_or] at hpQ hpR
    exact hpQ.2.1 hpR.1.1
  have hdisj_PQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    intro p hpP hpQ
    simp only [P, Q, unionDisk_singleton, unionDisk_pair, Set.mem_sdiff, Set.mem_union,
      not_or] at hpP hpQ
    exact hpP.2.1 hpQ.1
  have hunion_1 : P ∪ R = unionDisk {0} \ unionDisk {2} := by
    ext p; simp only [P, R, unionDisk_singleton, unionDisk_pair, Set.mem_union, Set.mem_sdiff,
      Set.mem_inter_iff, not_or]; tauto
  have hunion_2 : Q ∪ R = unionDisk {1} \ unionDisk {2} := by
    ext p; simp only [Q, R, unionDisk_singleton, unionDisk_pair, Set.mem_union, Set.mem_sdiff,
      Set.mem_inter_iff, not_or]; tauto
  have hunion_12 : (P ∪ Q) ∪ R = unionDisk {0, 1} \ unionDisk {2} := by
    ext p; simp only [P, Q, R, unionDisk_singleton, unionDisk_pair, Set.mem_union, Set.mem_sdiff,
      Set.mem_inter_iff, not_or]; tauto
  have hFX₁ : Y • F X₁ = (Y * X₂) • F X₁ + Y • iterCR F ![X₁, X₂] := by
    have h := huMeasure_sdiff_eq_smul hF hidem V {0} {2}
    simp only [finsetProd_singleton, V, Matrix.cons_val_zero, Matrix.cons_val] at h
    rw [← h, ← hunion_1, hμ hdisj_PR, hP, hR]
  have hFX₂ : Y • F X₂ = (Y * X₁) • F X₂ + Y • iterCR F ![X₁, X₂] := by
    have h := huMeasure_sdiff_eq_smul hF hidem V {1} {2}
    simp only [finsetProd_singleton, V, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [← h, ← hunion_2, hμ hdisj_QR, hQ, hR]
  have hFX₁₂ : Y • F (X₁ * X₂) = (Y * X₂) • F X₁ + (Y * X₁) • F X₂ + Y • iterCR F ![X₁, X₂] := by
    have h := huMeasure_sdiff_eq_smul hF hidem V {0, 1} {2}
    rw [finsetProd_pair V (by decide), finsetProd_singleton] at h
    simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [← h, ← hunion_12, hμ (Disjoint.union_left hdisj_PR hdisj_QR), hμ hdisj_PQ, hP, hQ, hR]
  refine ⟨?_, hFX₁₂, hFX₁, hFX₂⟩
  rw [hFX₁₂, hFX₁, hFX₂]
  abel

/-- Five-way characterization of pairwise conditional `F`-independence
(`pro:pairwise_independence_characterization`). -/
theorem tfae_fIndep {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X₁ X₂ Y : M) :
    List.TFAE [
      fIndep F X₁ X₂ Y,
      Y • F (X₁ * X₂) = Y • F X₁ + Y • F X₂,
      Y • F (X₁ * X₂) = (Y * X₂) • F X₁ + (Y * X₁) • F X₂,
      Y • F X₁ = (Y * X₂) • F X₁,
      Y • F X₂ = (Y * X₁) • F X₂
    ] := by
  obtain ⟨h12, h13, h14, h15⟩ := pair_hu_decomps hF hidem X₁ X₂ Y
  tfae_have 1 ↔ 2 := by
    rw [fIndep_iff]
    constructor
    · intro h; rw [h12, h, sub_zero]
    · intro h
      have hsub : Y • F (X₁ * X₂) - (Y • F X₁ + Y • F X₂) = 0 := sub_eq_zero.mpr h
      rw [h12] at hsub
      simpa using hsub
  tfae_have 1 ↔ 3 := by
    rw [fIndep_iff]
    constructor
    · intro h; rw [h13, h, add_zero]
    · intro h
      have hsub : Y • F (X₁ * X₂) - ((Y * X₂) • F X₁ + (Y * X₁) • F X₂) = 0 := sub_eq_zero.mpr h
      rw [h13] at hsub
      simpa using hsub
  tfae_have 1 ↔ 4 := by
    rw [fIndep_iff]
    constructor
    · intro h; rw [h14, h, add_zero]
    · intro h
      have hsub : Y • F X₁ - (Y * X₂) • F X₁ = 0 := sub_eq_zero.mpr h
      rw [h14] at hsub
      simpa using hsub
  tfae_have 1 ↔ 5 := by
    rw [fIndep_iff]
    constructor
    · intro h; rw [h15, h, add_zero]
    · intro h
      have hsub : Y • F X₂ - (Y * X₁) • F X₂ = 0 := sub_eq_zero.mpr h
      rw [h15] at hsub
      simpa using hsub
  tfae_finish

/-- Equivalence between `fIndep F X₁ X₂ Y` and `Y • F (X₁ * X₂) = Y • F X₁ + Y • F X₂`. -/
theorem fIndep_iff_smul_mul {F : M → G} (hF : IsChainRule F) (X₁ X₂ Y : M) :
    fIndep F X₁ X₂ Y ↔ Y • F (X₁ * X₂) = Y • F X₁ + Y • F X₂ := by
  rw [fIndep_eq_add_sub hF, smul_sub, smul_add, sub_eq_zero, eq_comm]

/-- Equivalence between `fIndep F X₁ X₂ Y` and
`Y • F (X₁ * X₂) = (Y * X₂) • F X₁ + (Y * X₁) • F X₂`. -/
theorem fIndep_iff_smul_mul_cond {F : M → G} (hF : IsChainRule F) (X₁ X₂ Y : M) :
    fIndep F X₁ X₂ Y ↔ Y • F (X₁ * X₂) = (Y * X₂) • F X₁ + (Y * X₁) • F X₂ := by
  rw [fIndep_iff]
  have hdec : Y • F (X₁ * X₂) - ((Y * X₂) • F X₁ + (Y * X₁) • F X₂) = Y • iterCR F ![X₁, X₂] := by
    rw [hF.apply X₁ X₂, iterCR_two, smul_add, smul_sub, ← mul_smul, ← mul_smul]
    abel
  rw [← hdec, sub_eq_zero]

/-- Equivalence between `fIndep F X₁ X₂ Y` and `Y • F X₁ = (Y * X₂) • F X₁`. -/
theorem fIndep_iff_smul_left (F : M → G) (X₁ X₂ Y : M) :
    fIndep F X₁ X₂ Y ↔ Y • F X₁ = (Y * X₂) • F X₁ := by
  rw [fIndep_iff, iterCR_two, smul_sub, ← mul_smul, sub_eq_zero]

/-- Equivalence between `fIndep F X₁ X₂ Y` and `Y • F X₂ = (Y * X₁) • F X₂`. -/
theorem fIndep_iff_smul_right {F : M → G} (hF : IsChainRule F) (X₁ X₂ Y : M) :
    fIndep F X₁ X₂ Y ↔ Y • F X₂ = (Y * X₁) • F X₂ := by
  rw [fIndep_eq_add_sub hF, hF.apply X₁ X₂, add_sub_add_left_eq_sub, smul_sub, ← mul_smul,
    sub_eq_zero]

end CondMutIndepAndPairwise

section TotalAndDualTotalCorrelation

variable {M G : Type*} [CommMonoid M] [AddCommGroup G]

/-- `F`-total correlation `TC_F(X₁; ...; Xₙ) = ∑ i, F (X i) - F (∏ i, X i)`
(`def:(dual)_total_correlation`). -/
def totalCorrelation {n : ℕ} (F : M → G) (X : Fin n → M) : G :=
  (∑ i : Fin n, F (X i)) - F (finsetProd X Finset.univ)

/-- Definitional equality for `totalCorrelation`. -/
lemma totalCorrelation_def {n : ℕ} (F : M → G) (X : Fin n → M) :
    totalCorrelation F X = (∑ i : Fin n, F (X i)) - F (finsetProd X Finset.univ) := rfl

/-- Subset-indexed `F`-total correlation `TC_F(;_{i ∈ I} Xᵢ)` (`def:(dual)_total_correlation`). -/
def finsetTotalCorrelation {n : ℕ} (F : M → G) (X : Fin n → M) (I : Finset (Fin n)) : G :=
  (∑ i ∈ I, F (X i)) - F (finsetProd X I)

/-- Definitional equality for `finsetTotalCorrelation`. -/
lemma finsetTotalCorrelation_def {n : ℕ} (F : M → G) (X : Fin n → M) (I : Finset (Fin n)) :
    finsetTotalCorrelation F X I = (∑ i ∈ I, F (X i)) - F (finsetProd X I) := rfl

/-- On `Finset.univ`, `finsetTotalCorrelation` reduces to `totalCorrelation`. -/
@[simp] lemma finsetTotalCorrelation_univ {n : ℕ} (F : M → G) (X : Fin n → M) :
    finsetTotalCorrelation F X Finset.univ = totalCorrelation F X := rfl

/-- On `∅`, `finsetTotalCorrelation` equals `- F 1`. -/
@[simp] lemma finsetTotalCorrelation_empty {n : ℕ} (F : M → G) (X : Fin n → M) :
    finsetTotalCorrelation F X ∅ = - F 1 := by
  rw [finsetTotalCorrelation_def, Finset.sum_empty, finsetProd_empty, zero_sub]

/-- On a singleton `{i}`, `finsetTotalCorrelation` vanishes. -/
@[simp] lemma finsetTotalCorrelation_singleton {n : ℕ} (F : M → G) (X : Fin n → M) (i : Fin n) :
    finsetTotalCorrelation F X {i} = 0 := by
  rw [finsetTotalCorrelation_def, Finset.sum_singleton, finsetProd_singleton, sub_self]

/-- On `Fin 0`, `totalCorrelation F X` vanishes whenever `IsChainRule F`. -/
theorem totalCorrelation_zero_n [DistribMulAction M G] {F : M → G} (hF : IsChainRule F)
    (X : Fin 0 → M) : totalCorrelation F X = 0 := by
  rw [totalCorrelation_def, Fin.sum_univ_zero, finsetProd_def, Finset.univ_eq_empty,
    Finset.prod_empty, hF.map_one, sub_self]

/-- On `Fin 1`, `totalCorrelation F X` vanishes identically. -/
theorem totalCorrelation_one (F : M → G) (X : Fin 1 → M) :
    totalCorrelation F X = 0 := by
  rw [totalCorrelation_def, Fin.sum_univ_one, finsetProd_def, Fin.prod_univ_one, sub_self]

/-- On a 2-tuple `![X₁, X₂]`, `totalCorrelation F ![X₁, X₂] = F X₁ + F X₂ - F (X₁ * X₂)`. -/
lemma totalCorrelation_two (F : M → G) (X₁ X₂ : M) :
    totalCorrelation F ![X₁, X₂] = F X₁ + F X₂ - F (X₁ * X₂) := by
  rw [totalCorrelation_def, Fin.sum_univ_two, finsetProd_def, Fin.prod_univ_two]
  rfl

/-- Subset-indexed `finsetTotalCorrelation` agrees with `totalCorrelation` on the `orderIsoOfFin`
reindexing of `X` along `I`. -/
theorem totalCorrelation_comp_orderIsoOfFin {n k : ℕ} (F : M → G) (X : Fin n → M)
    (I : Finset (Fin n)) (hk : I.card = k) :
    totalCorrelation F (fun j : Fin k ↦ X (I.orderIsoOfFin hk j)) =
      finsetTotalCorrelation F X I := by
  let e : Fin k ≃o I := I.orderIsoOfFin hk
  rw [totalCorrelation_def, finsetTotalCorrelation_def, finsetProd_def, finsetProd_def]
  have hsum : (∑ j : Fin k, F (X (e j))) = ∑ i ∈ I, F (X i) := by
    refine Finset.sum_bij (fun j _ ↦ (e j).1) (fun j _ ↦ (e j).2) ?_ ?_ (fun _ _ ↦ rfl)
    · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
    · intro i hi
      exact ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  have hprod : (∏ j : Fin k, X (e j)) = ∏ i ∈ I, X i := by
    refine Finset.prod_bij (fun j _ ↦ (e j).1) (fun j _ ↦ (e j).2) ?_ ?_ (fun _ _ ↦ rfl)
    · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
    · intro i hi
      exact ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  rw [hsum, hprod]

/-- On `Finset.Icc 0 (Fin.last m)`, `finsetTotalCorrelation` reduces to `totalCorrelation`. -/
lemma finsetTotalCorrelation_Icc_zero_last {m : ℕ} (F : M → G) (X : Fin (m + 1) → M) :
    finsetTotalCorrelation F X (Finset.Icc (0 : Fin (m + 1)) (Fin.last m)) =
      totalCorrelation F X := by
  have hIcc : Finset.Icc (0 : Fin (m + 1)) (Fin.last m) = Finset.univ := by
    ext i; simp only [Finset.mem_Icc, Fin.zero_le, Fin.le_last, and_self, Finset.mem_univ]
  rw [hIcc, finsetTotalCorrelation_univ]

/-- On any interval `Finset.Icc a b`, `finsetTotalCorrelation` equals `totalCorrelation` on the
`orderIsoOfFin`-reindexed family. -/
theorem finsetTotalCorrelation_Icc_eq_totalCorrelation {n : ℕ} (F : M → G) (X : Fin n → M)
    (a b : Fin n) :
    finsetTotalCorrelation F X (Finset.Icc a b) =
      totalCorrelation F
        (fun j : Fin (Finset.Icc a b).card ↦ X ((Finset.Icc a b).orderIsoOfFin rfl j)) :=
  (totalCorrelation_comp_orderIsoOfFin F X (Finset.Icc a b) rfl).symm

section DualTotalCorrelation

variable [DistribMulAction M G]

/-- `F`-dual total correlation
`DTC_F(X₁; ...; Xₙ) = F (∏ i, X i) - ∑ i, (∏ j ≠ i, X j) • F (X i)`
(`def:(dual)_total_correlation`). -/
def dualTotalCorrelation {n : ℕ} (F : M → G) (X : Fin n → M) : G :=
  F (finsetProd X Finset.univ) - ∑ i : Fin n, finsetProd X (Finset.univ.erase i) • F (X i)

/-- Definitional equality for `dualTotalCorrelation`. -/
lemma dualTotalCorrelation_def {n : ℕ} (F : M → G) (X : Fin n → M) :
    dualTotalCorrelation F X =
      F (finsetProd X Finset.univ) -
        ∑ i : Fin n, finsetProd X (Finset.univ.erase i) • F (X i) := rfl

/-- Subset-indexed `F`-dual total correlation `DTC_F(;_{i ∈ I} Xᵢ)`
(`def:(dual)_total_correlation`). -/
def finsetDualTotalCorrelation {n : ℕ} (F : M → G) (X : Fin n → M)
    (I : Finset (Fin n)) : G :=
  F (finsetProd X I) - ∑ i ∈ I, finsetProd X (I.erase i) • F (X i)

/-- Definitional equality for `finsetDualTotalCorrelation`. -/
lemma finsetDualTotalCorrelation_def {n : ℕ} (F : M → G) (X : Fin n → M)
    (I : Finset (Fin n)) :
    finsetDualTotalCorrelation F X I =
      F (finsetProd X I) - ∑ i ∈ I, finsetProd X (I.erase i) • F (X i) := rfl

/-- On `Finset.univ`, `finsetDualTotalCorrelation` reduces to `dualTotalCorrelation`. -/
@[simp] lemma finsetDualTotalCorrelation_univ {n : ℕ} (F : M → G) (X : Fin n → M) :
    finsetDualTotalCorrelation F X Finset.univ = dualTotalCorrelation F X := rfl

/-- On `∅`, `finsetDualTotalCorrelation` equals `F 1`. -/
@[simp] lemma finsetDualTotalCorrelation_empty {n : ℕ} (F : M → G) (X : Fin n → M) :
    finsetDualTotalCorrelation F X ∅ = F 1 := by
  rw [finsetDualTotalCorrelation_def, finsetProd_empty, Finset.sum_empty, sub_zero]

/-- On a singleton `{i}`, `finsetDualTotalCorrelation` vanishes. -/
@[simp] lemma finsetDualTotalCorrelation_singleton {n : ℕ} (F : M → G) (X : Fin n → M)
    (i : Fin n) : finsetDualTotalCorrelation F X {i} = 0 := by
  rw [finsetDualTotalCorrelation_def, finsetProd_singleton, Finset.sum_singleton,
    Finset.erase_singleton, finsetProd_empty, one_smul, sub_self]

/-- On `Fin 0`, `dualTotalCorrelation F X` vanishes whenever `IsChainRule F`. -/
theorem dualTotalCorrelation_zero_n {F : M → G} (hF : IsChainRule F) (X : Fin 0 → M) :
    dualTotalCorrelation F X = 0 := by
  rw [dualTotalCorrelation_def, Fin.sum_univ_zero, finsetProd_def, Finset.univ_eq_empty,
    Finset.prod_empty, hF.map_one, sub_zero]

/-- On `Fin 1`, `dualTotalCorrelation F X` vanishes identically. -/
theorem dualTotalCorrelation_one (F : M → G) (X : Fin 1 → M) :
    dualTotalCorrelation F X = 0 := by
  rw [dualTotalCorrelation_def, Fin.sum_univ_one, finsetProd_def, Fin.prod_univ_one,
    show Finset.univ.erase (0 : Fin 1) = ∅ by decide, finsetProd_empty, one_smul, sub_self]

/-- On a 2-tuple `![X₁, X₂]`,
`dualTotalCorrelation F ![X₁, X₂] = F (X₁ * X₂) - (X₂ • F X₁ + X₁ • F X₂)`. -/
lemma dualTotalCorrelation_two (F : M → G) (X₁ X₂ : M) :
    dualTotalCorrelation F ![X₁, X₂] = F (X₁ * X₂) - (X₂ • F X₁ + X₁ • F X₂) := by
  rw [dualTotalCorrelation_def, Fin.sum_univ_two, finsetProd_def, Fin.prod_univ_two]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [he0, he1, finsetProd_singleton, finsetProd_singleton]
  rfl

/-- Subset-indexed `finsetDualTotalCorrelation` agrees with `dualTotalCorrelation` on the
`orderIsoOfFin` reindexing of `X` along `I`. -/
theorem dualTotalCorrelation_comp_orderIsoOfFin {n k : ℕ} (F : M → G) (X : Fin n → M)
    (I : Finset (Fin n)) (hk : I.card = k) :
    dualTotalCorrelation F (fun j : Fin k ↦ X (I.orderIsoOfFin hk j)) =
      finsetDualTotalCorrelation F X I := by
  let e : Fin k ≃o I := I.orderIsoOfFin hk
  rw [dualTotalCorrelation_def, finsetDualTotalCorrelation_def, finsetProd_def, finsetProd_def]
  have hprod_all : (∏ j : Fin k, X (e j)) = ∏ i ∈ I, X i := by
    refine Finset.prod_bij (fun j _ ↦ (e j).1) (fun j _ ↦ (e j).2) ?_ ?_ (fun _ _ ↦ rfl)
    · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
    · intro i hi
      exact ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  have hsum : (∑ j : Fin k, finsetProd (fun m ↦ X (e m)) (Finset.univ.erase j) • F (X (e j))) =
      ∑ i ∈ I, finsetProd X (I.erase i) • F (X i) := by
    refine Finset.sum_bij (fun j _ ↦ (e j).1) (fun j _ ↦ (e j).2) ?_ ?_ ?_
    · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
    · intro i hi
      exact ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
    · intro j _
      congr 1
      simp only [finsetProd_def]
      refine Finset.prod_bij (fun m _ ↦ (e m).1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro m hm
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hm).1 (e.injective (Subtype.ext h)), (e m).2⟩
      · intro m₁ _ m₂ _ h; exact e.injective (Subtype.ext h)
      · intro i hi
        refine ⟨e.symm ⟨i, (Finset.mem_erase.mp hi).2⟩,
          Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
          congrArg Subtype.val (e.apply_symm_apply ⟨i, (Finset.mem_erase.mp hi).2⟩)⟩
        intro h
        exact (Finset.mem_erase.mp hi).1 (by
          have h' := congrArg (fun x ↦ (e x).1) h
          rwa [e.apply_symm_apply] at h')
  rw [hprod_all, hsum]

/-- On `Finset.Icc 0 (Fin.last m)`, `finsetDualTotalCorrelation` reduces to
`dualTotalCorrelation`. -/
lemma finsetDualTotalCorrelation_Icc_zero_last {m : ℕ} (F : M → G) (X : Fin (m + 1) → M) :
    finsetDualTotalCorrelation F X (Finset.Icc (0 : Fin (m + 1)) (Fin.last m)) =
      dualTotalCorrelation F X := by
  have hIcc : Finset.Icc (0 : Fin (m + 1)) (Fin.last m) = Finset.univ := by
    ext i; simp only [Finset.mem_Icc, Fin.zero_le, Fin.le_last, and_self, Finset.mem_univ]
  rw [hIcc, finsetDualTotalCorrelation_univ]

/-- On any interval `Finset.Icc a b`, `finsetDualTotalCorrelation` equals `dualTotalCorrelation`
on the `orderIsoOfFin`-reindexed family. -/
theorem finsetDualTotalCorrelation_Icc_eq_dualTotalCorrelation {n : ℕ} (F : M → G) (X : Fin n → M)
    (a b : Fin n) :
    finsetDualTotalCorrelation F X (Finset.Icc a b) =
      dualTotalCorrelation F
        (fun j : Fin (Finset.Icc a b).card ↦ X ((Finset.Icc a b).orderIsoOfFin rfl j)) :=
  (dualTotalCorrelation_comp_orderIsoOfFin F X (Finset.Icc a b) rfl).symm

end DualTotalCorrelation

end TotalAndDualTotalCorrelation

section DualCharacterization

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

private lemma orderIso_fin_lt_eq {α : Type*} [LinearOrder α] {k : ℕ}
    (f g : Fin k ≃o α) (hnot : ∃ j : Fin k, f j ≠ g j) :
    ∃ j : Fin k, (∀ j' : Fin k, j' < j → f j' = g j') ∧ f j ≠ g j := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦ f j ≠ g j
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hnot
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  refine ⟨S.min' hS, fun j' hj' ↦ ?_, (Finset.mem_filter.mp (S.min'_mem hS)).2⟩
  by_contra hne
  exact absurd (Finset.min'_le S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hne⟩))
    (not_le_of_gt hj')

private lemma orderIso_fin_min_not_lt {α : Type*} [LinearOrder α] {k : ℕ}
    (f g : Fin k ≃o α) {j : Fin k} (hmin : ∀ j' : Fin k, j' < j → f j' = g j') :
    ¬ f j < g j := by
  intro hlt
  let j' := g.symm (f j)
  have hgj' : g j' = f j := g.apply_symm_apply (f j)
  have hj'_lt : j' < j := g.lt_iff_lt.mp (hgj'.symm ▸ hlt)
  have heq := (hmin j' hj'_lt).trans hgj'
  exact hj'_lt.ne (f.injective heq)

private lemma orderIso_fin_unique {α : Type*} [LinearOrder α] {k : ℕ} (f g : Fin k ≃o α) :
    f = g := by
  by_contra hne
  obtain ⟨j, hmin, hj⟩ := orderIso_fin_lt_eq f g (DFunLike.ne_iff.mp hne)
  rcases lt_trichotomy (f j) (g j) with hlt | heq | hgt
  · exact orderIso_fin_min_not_lt f g hmin hlt
  · exact hj heq
  · exact orderIso_fin_min_not_lt g f (fun j' hj' ↦ (hmin j' hj').symm) hgt

private lemma iterCR_congr_eq {F : M → G} {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (Y₁ : Fin (q₁ + 1) → M) (Y₂ : Fin (q₂ + 1) → M)
    (hY : ∀ j : Fin (q₁ + 1), Y₁ j = Y₂ ⟨j.val, by omega⟩) :
    iterCR F Y₁ = iterCR F Y₂ := by
  subst hq
  congr 1
  funext j
  exact hY j

private lemma finsetIterCR_map_castSucc {n : ℕ} (F : M → G) (X : Fin n → M) (Y : M)
    (I : Finset (Fin n)) (hI : I.Nonempty) (hI' : (I.map Fin.castSuccEmb).Nonempty) :
    finsetIterCR F (Fin.snoc X Y) (I.map Fin.castSuccEmb) hI' = finsetIterCR F X I hI := by
  let I' : Finset (Fin (n + 1)) := I.map Fin.castSuccEmb
  have hcard : I'.card = I.card := Finset.card_map Fin.castSuccEmb
  have hlt : ∀ b ∈ I', b.val < n := fun b hb ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hb
    exact a.isLt
  have hmem : ∀ b (hb : b ∈ I'), (⟨b.val, hlt b hb⟩ : Fin n) ∈ I := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact ha
  let e : I ≃o I' :=
    { toFun := fun a ↦ ⟨a.1.castSucc, Finset.mem_map_of_mem Fin.castSuccEmb a.2⟩
      invFun := fun b ↦ ⟨⟨b.1.val, hlt b.1 b.2⟩, hmem b.1 b.2⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' := Iff.rfl }
  let finIso : Fin (I.card - 1 + 1) ≃o Fin (I'.card - 1 + 1) :=
    { toFun := fun k ↦ ⟨k.val, by omega⟩
      invFun := fun k ↦ ⟨k.val, by omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := Iff.rfl }
  let iso₁ := I.orderIsoOfFin (Nat.sub_add_cancel hI.card_pos).symm
  let iso₂ := I'.orderIsoOfFin (Nat.sub_add_cancel hI'.card_pos).symm
  have hiso : finIso.trans iso₂ = iso₁.trans e := orderIso_fin_unique _ _
  rw [finsetIterCR_def, finsetIterCR_def]
  refine iterCR_congr_eq (by dsimp only [I'] at hcard; omega) _ _ fun j ↦ ?_
  let j' : Fin (I.card - 1 + 1) := ⟨j.val, by dsimp only [I'] at hcard; omega⟩
  have heq := congrArg (fun f : Fin (I.card - 1 + 1) ≃o I' ↦ (f j').1) hiso
  dsimp only [OrderIso.trans_apply, finIso, e] at heq
  have hj_eq : finIso j' = j := Fin.ext rfl
  have hval : (iso₂ j).1 = (iso₁ j').1.castSucc := by rw [← hj_eq, heq]; rfl
  dsimp only [iso₁, iso₂, I'] at hval
  exact (congrArg (Fin.snoc X Y) hval).trans (by simp only [Fin.snoc_castSucc]; rfl)

private lemma finsetProd_init_univ {m : ℕ} (X : Fin (m + 1) → M) :
    finsetProd X Finset.univ = finsetProd (Fin.init X) Finset.univ * X (Fin.last m) := by
  simp only [finsetProd_def, Fin.prod_univ_castSucc, Fin.init_def]

private lemma finsetProd_erase_last {m : ℕ} (X : Fin (m + 1) → M) :
    finsetProd X (Finset.univ.erase (Fin.last m)) = finsetProd (Fin.init X) Finset.univ := by
  have herase : Finset.univ.erase (Fin.last m) = Finset.univ.map Fin.castSuccEmb := by
    ext k
    cases k using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.castSucc_ne_last]
  rw [herase, finsetProd_def, Finset.prod_map]
  rfl

private lemma finsetProd_erase_castSucc {m : ℕ} (X : Fin (m + 1) → M) (i : Fin m) :
    finsetProd X (Finset.univ.erase i.castSucc) =
      X (Fin.last m) * finsetProd (Fin.init X) (Finset.univ.erase i) := by
  have herase : Finset.univ.erase i.castSucc =
      insert (Fin.last m) ((Finset.univ.erase i).map Fin.castSuccEmb) := by
    ext k
    cases k using Fin.lastCases with
    | last => simp [(Fin.castSucc_ne_last i).symm]
    | cast j => simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
  have hnmem : Fin.last m ∉ (Finset.univ.erase i).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Finset.mem_erase, Fin.castSuccEmb_apply, Fin.castSucc_ne_last,
      and_false, exists_false, not_false_eq_true]
  rw [herase, finsetProd_insert X hnmem, finsetProd_def, Finset.prod_map]
  rfl

private lemma finsetProd_snoc_sdiff_map_castSucc {n : ℕ} (X : Fin n → M) (Y : M)
    (I : Finset (Fin n)) :
    finsetProd (Fin.snoc X Y) (Finset.univ \ I.map Fin.castSuccEmb) =
      Y * finsetProd X (Finset.univ \ I) := by
  have hsdiff : Finset.univ \ I.map Fin.castSuccEmb =
      insert (Fin.last n) ((Finset.univ \ I).map Fin.castSuccEmb) := by
    ext k
    cases k using Fin.lastCases with
    | last => simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_ne_last, and_false, exists_false, not_false_eq_true, and_self,
        Finset.mem_insert, true_or]
    | cast j => simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, Finset.mem_insert,
        Fin.castSucc_ne_last, false_or]
  have hnmem : Fin.last n ∉ (Finset.univ \ I).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false,
      exists_false, not_false_eq_true]
  rw [hsdiff, finsetProd_insert _ hnmem, Fin.snoc_last, finsetProd_def, Finset.prod_map]
  simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc, finsetProd_def]

private lemma smul_dualTotalCorrelation_eq_zero_of_isFCondMutIndep
    {F : M → G} (hF : IsChainRule F) (hidem : ∀ m : M, IsIdempotentElem m) :
    ∀ {n : ℕ} (X : Fin n → M) (Y : M),
      IsFCondMutIndep F X Y → Y • dualTotalCorrelation F X = 0
  | 0, X, Y, _ => by
    rw [dualTotalCorrelation_zero_n hF X, smul_zero]
  | m + 1, X, Y, h => by
    have hsucc := (isCondMutIndep_succ_iff (isSeparoid_fIndep hF hidem) X Y).mp
      (isFCondMutIndep_iff.mp h)
    have hinit : IsFCondMutIndep F (Fin.init X) Y := isFCondMutIndep_iff.mpr hsucc.1
    have hlast : fIndep F (X (Fin.last m)) (finsetProd (Fin.init X) Finset.univ) Y := hsucc.2
    have hih := smul_dualTotalCorrelation_eq_zero_of_isFCondMutIndep hF hidem
      (Fin.init X) (X (Fin.last m) * Y) (hinit.mul_cond (X (Fin.last m)))
    rw [dualTotalCorrelation_def, smul_sub, sub_eq_zero, Finset.smul_sum] at hih
    have hpair := ((tfae_fIndep hF hidem (X (Fin.last m))
      (finsetProd (Fin.init X) Finset.univ) Y).out 1 3).mp hlast
    rw [mul_comm (X (Fin.last m)) (finsetProd (Fin.init X) Finset.univ),
      ← finsetProd_init_univ X, mul_comm Y (X (Fin.last m)), hih,
      ← finsetProd_erase_last X] at hpair
    have hsum : (∑ i : Fin m, (X (Fin.last m) * Y) •
        (finsetProd (Fin.init X) (Finset.univ.erase i) • F (Fin.init X i))) =
        ∑ i : Fin m, Y • (finsetProd X (Finset.univ.erase i.castSucc) • F (X i.castSucc)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm (X (Fin.last m)) Y, mul_smul, ← mul_smul (X (Fin.last m)),
        ← finsetProd_erase_castSucc X i]
      rfl
    have htot : (∑ i : Fin (m + 1), Y • (finsetProd X (Finset.univ.erase i) • F (X i))) =
        Y • (finsetProd X (Finset.univ.erase (Fin.last m)) • F (X (Fin.last m))) +
          ∑ i : Fin m, Y • (finsetProd X (Finset.univ.erase i.castSucc) • F (X i.castSucc)) :=
      (Fin.sum_univ_castSucc _).trans (add_comm _ _)
    rw [hsum, mul_smul Y (finsetProd X (Finset.univ.erase (Fin.last m))), ← htot,
      ← Finset.smul_sum] at hpair
    rw [dualTotalCorrelation_def, smul_sub, sub_eq_zero, hpair]

private lemma smul_dualTotalCorrelation_eq_huMeasure {n : ℕ} {F : M → G}
    (hF : IsChainRule F) (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (Y : M) :
    Y • dualTotalCorrelation F X =
      huMeasure F (Fin.snoc X Y)
        {p : Atom (n + 1) | Fin.last n ∉ p.supp ∧ 2 ≤ p.supp.card} := by
  let V : Fin (n + 1) → M := Fin.snoc X Y
  let S : Set (Atom (n + 1)) := {p | Fin.last n ∉ p.supp ∧ 2 ≤ p.supp.card}
  let f : Fin n → Atom (n + 1) := fun i ↦ ⟨{i.castSucc}, Finset.singleton_nonempty _⟩
  let T : Set (Atom (n + 1)) := {p | ∃ i : Fin n, p = f i}
  let top : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    have hsupp := congrArg Atom.supp h
    exact Fin.castSucc_injective n (Finset.singleton_injective hsupp)
  have hprod_top : finsetProd V top = finsetProd X Finset.univ := by
    simpa only [V, Fin.init_snoc] using finsetProd_erase_last V
  have hfull : Y • F (finsetProd X Finset.univ) =
      huMeasure F V (unionDisk top \ disk (Fin.last n)) := by
    have h := huMeasure_sdiff_eq_smul hF hidem V top {Fin.last n}
    rw [unionDisk_singleton, finsetProd_singleton, hprod_top] at h
    simpa only [V, Fin.snoc_last] using h.symm
  have hsing : ∀ i : Fin n,
      Y • (finsetProd X (Finset.univ.erase i) • F (X i)) = huMeasure F V {f i} := fun i ↦ by
    have h := huMeasure_singleton_atom hF hidem V (f i)
    have hmap : ({i.castSucc} : Finset (Fin (n + 1))) =
        ({i} : Finset (Fin n)).map Fin.castSuccEmb :=
      (Finset.map_singleton Fin.castSuccEmb i).symm
    have hprod_sdiff : finsetProd V (Finset.univ \ ({i.castSucc} : Finset (Fin (n + 1)))) =
        Y * finsetProd X (Finset.univ.erase i) := by
      rw [hmap, finsetProd_snoc_sdiff_map_castSucc, Finset.sdiff_singleton_eq_erase]
    have hiter : finsetIterCR F V (f i).supp (f i).nonempty = F (X i) := by
      simpa only [f, V, Fin.snoc_castSucc] using finsetIterCR_singleton F V i.castSucc
    rw [hprod_sdiff, hiter] at h
    rw [← mul_smul, ← h]
  have hT_fin : (Set.toFinite T).toFinset = Finset.univ.image f := by
    ext p; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, T, Finset.mem_image,
      Finset.mem_univ, true_and, eq_comm]
  have hT_meas : huMeasure F V T =
      ∑ i : Fin n, Y • (finsetProd X (Finset.univ.erase i) • F (X i)) := by
    rw [huMeasure_eq_sum_atoms F V T, hT_fin, Finset.sum_image (fun i₁ _ i₂ _ h ↦ hf_inj h)]
    exact Finset.sum_congr rfl fun i _ ↦ (hsing i).symm
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro p ⟨_, hp2⟩ ⟨i, rfl⟩
    simp only [f, Finset.card_singleton] at hp2
    omega
  have hunion : S ∪ T = unionDisk top \ disk (Fin.last n) := by
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, mem_unionDisk_iff,
      mem_disk_iff, S, T]
    constructor
    · rintro (⟨hlast, _⟩ | ⟨i, rfl⟩)
      · obtain ⟨k, hk⟩ := p.nonempty
        refine ⟨⟨k, Finset.mem_erase.mpr ⟨fun h ↦ hlast ?_, Finset.mem_univ k⟩, hk⟩, hlast⟩
        rwa [← h]
      · refine ⟨⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩,
            Finset.mem_singleton_self _⟩, ?_⟩
        intro h
        exact Fin.castSucc_ne_last i (Finset.mem_singleton.mp h).symm
    · rintro ⟨_, hlast⟩
      have hpos : 1 ≤ p.supp.card := p.nonempty.card_pos
      rcases Nat.eq_or_lt_of_le hpos with h1 | h2
      · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1.symm
        cases k using Fin.lastCases with
        | last => exact absurd (hk ▸ Finset.mem_singleton_self _) hlast
        | cast i => exact Or.inr ⟨i, Atom.ext hk⟩
      · exact Or.inl ⟨hlast, h2⟩
  have hadd := (huMeasure_isGroupValuedMeasure F V) hdisj
  rw [hunion] at hadd
  rw [dualTotalCorrelation_def, smul_sub, Finset.smul_sum, hfull, ← hT_meas, hadd,
    add_sub_cancel_right]

/-- Four-way characterization of conditional mutual `F`-independence via `F`-dual total correlation
and `CR`-diagram atoms (`thm:charac_using_dual`). -/
theorem tfae_isFCondMutIndep_dual {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (Y : M) :
    List.TFAE [
      IsFCondMutIndep F X Y,
      Y • dualTotalCorrelation F X = 0,
      ∀ (I : Finset (Fin n)) (hI : 2 ≤ I.card),
        (Y * finsetProd X (Finset.univ \ I)) •
          finsetIterCR F X I (Finset.card_pos.mp (by omega)) = 0,
      ∀ i : Fin n, Y • iterCR F ![X i, finsetProd X (Finset.univ.erase i)] = 0
    ] := by
  let V : Fin (n + 1) → M := Fin.snoc X Y
  tfae_have 1 → 2 := fun h ↦ smul_dualTotalCorrelation_eq_zero_of_isFCondMutIndep hF hidem X Y h
  tfae_have 2 → 3 := by
    intro hDTC I hI
    rw [smul_dualTotalCorrelation_eq_huMeasure hF hidem X Y] at hDTC
    let I' : Finset (Fin (n + 1)) := I.map Fin.castSuccEmb
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    have hI'_ne : I'.Nonempty := Finset.Nonempty.map hI_ne
    let p : Atom (n + 1) := ⟨I', hI'_ne⟩
    have hp_mem : p ∈ {q : Atom (n + 1) | Fin.last n ∉ q.supp ∧ 2 ≤ q.supp.card} := by
      refine ⟨?_, ?_⟩
      · simp only [p, I', Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last,
          and_false, exists_false, not_false_eq_true]
      · simpa only [p, I', Finset.card_map] using hI
    have hzero := (subset_determination hF hidem V hDTC).1 p hp_mem
    rw [huMeasure_singleton_atom hF hidem V p] at hzero
    simpa only [p, I', V, finsetProd_snoc_sdiff_map_castSucc,
      finsetIterCR_map_castSucc F X Y I hI_ne hI'_ne] using hzero
  tfae_have 3 → 4 := by
    intro h3 i
    let E : Finset (Fin (n + 1)) := (Finset.univ.erase i).map Fin.castSuccEmb
    let A : Set (Atom (n + 1)) :=
      (unionDisk {i.castSucc} ∩ unionDisk E) \ unionDisk {Fin.last n}
    have hA : Y • iterCR F ![X i, finsetProd X (Finset.univ.erase i)] = huMeasure F V A := by
      have h := huMeasure_inter_sdiff_eq_iterCR hF hidem V {i.castSucc} E {Fin.last n}
      have hprod_E : finsetProd V E = finsetProd X (Finset.univ.erase i) := by
        simp only [E, V, finsetProd_def, Finset.prod_map, Fin.castSuccEmb_apply,
          Fin.snoc_castSucc]
      rw [finsetProd_singleton, finsetProd_singleton, hprod_E] at h
      simpa only [V, Fin.snoc_last, Fin.snoc_castSucc] using h.symm
    rw [hA, huMeasure_eq_sum_atoms F V A]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpA := (Set.toFinite A).mem_toFinset.mp hp
    simp only [A, Set.mem_sdiff, Set.mem_inter_iff, unionDisk_singleton, mem_disk_iff,
      mem_unionDisk_iff, E, Finset.mem_map, Finset.mem_erase, Fin.castSuccEmb_apply] at hpA
    obtain ⟨⟨hi_mem, ⟨_, ⟨j, ⟨hji, _⟩, rfl⟩, hj_mem⟩⟩, hnlast⟩ := hpA
    let I : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.castSucc ∈ p.supp
    have hI_map : I.map Fin.castSuccEmb = p.supp := by
      ext k
      cases k using Fin.lastCases with
      | last => simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last,
          and_false, exists_false, hnlast]
      | cast k => simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_mem⟩
    have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_mem⟩
    have hI_card : 2 ≤ I.card := Finset.one_lt_card.mpr ⟨i, hiI, j, hjI, hji.symm⟩
    have hI_ne : I.Nonempty := ⟨i, hiI⟩
    have hI'_ne : (I.map Fin.castSuccEmb).Nonempty := Finset.Nonempty.map hI_ne
    have hsing_eq : huMeasure F V {p} =
        (Y * finsetProd X (Finset.univ \ I)) • finsetIterCR F X I hI_ne := by
      have hp_eq : p = ⟨I.map Fin.castSuccEmb, hI'_ne⟩ := Atom.ext hI_map.symm
      rw [hp_eq, huMeasure_singleton_atom hF hidem V ⟨I.map Fin.castSuccEmb, hI'_ne⟩,
        finsetProd_snoc_sdiff_map_castSucc, finsetIterCR_map_castSucc F X Y I hI_ne hI'_ne]
    rw [hsing_eq]
    exact h3 I hI_card
  tfae_have 4 → 1 := fun h4 ↦ isFCondMutIndep_iff.mpr (isCondMutIndep_iff.mpr fun i ↦
    fIndep_iff.mpr (h4 i))
  tfae_finish

/-- Equivalence between `IsFCondMutIndep F X Y` and `Y • dualTotalCorrelation F X = 0`. -/
theorem isFCondMutIndep_iff_smul_dualTotalCorrelation {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (Y : M) :
    IsFCondMutIndep F X Y ↔ Y • dualTotalCorrelation F X = 0 :=
  (tfae_isFCondMutIndep_dual hF hidem X Y).out 1 2

/-- Equivalence between `IsFCondMutIndep F X Y` and vanishing of all `≥ 2`-order
conditional `finsetIterCR` terms. -/
theorem isFCondMutIndep_iff_finsetIterCR {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (Y : M) :
    IsFCondMutIndep F X Y ↔
      ∀ (I : Finset (Fin n)) (hI : 2 ≤ I.card),
        (Y * finsetProd X (Finset.univ \ I)) •
          finsetIterCR F X I (Finset.card_pos.mp (by omega)) = 0 :=
  (tfae_isFCondMutIndep_dual hF hidem X Y).out 1 3

/-- Equivalence between `IsFCondMutIndep F X Y` and the pairwise erase form
`∀ i, Y • iterCR F ![X i, finsetProd X (Finset.univ.erase i)] = 0`. -/
theorem isFCondMutIndep_iff_forall_erase {n : ℕ} (F : M → G) (X : Fin n → M) (Y : M) :
    IsFCondMutIndep F X Y ↔
      ∀ i : Fin n, Y • iterCR F ![X i, finsetProd X (Finset.univ.erase i)] = 0 :=
  Iff.rfl

end DualCharacterization

end Papers.arxiv_2407_02134
