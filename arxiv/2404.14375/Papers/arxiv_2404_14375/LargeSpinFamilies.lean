module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Đoković, "Two classes of
   Hadamard matrices of Goethals-Seidel type", arXiv:2404.14375,
   https://arxiv.org/abs/2404.14375v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14375.Defs

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Spin-Type Goethals–Seidel Difference Families with `v > 100`

This module formalizes Section 3 ("Spin-type GS-difference families with `v > 100`",
lines 428–546) and the corresponding headline matrix existence results from the Abstract
(lines 53–62) of Dragomir Ž. Đoković, *"Two classes of Hadamard matrices of Goethals-Seidel
type"* (`arXiv:2404.14375v1`):

1. **Unit-subgroup orbit invariance and sign-twisted spin-to-slide transition**:
   `orbitUnitSubgroup`, certifying the subgroup orders `|H| ∈ {7, 9, 11, 13, 15}` in `(ZMod v)ˣ`
   and `H`-invariance of all four blocks, together with
   `hasSlideStructure_generatedFamily_neg_of_hasSpinStructure` showing that negating `μ ↦ -μ`
   converts any spin pair with non-symmetric `X₁` into a slide pair.
2. **`v = 127` good matrix and block-size `70` complement** (`main.tex`, lines 430–453):
   `(127; 63, 57, 57, 57; 107)`, good symmetry `(ks)` (`IsGoodGSFamily`), `μ = 19` of order `3`,
   `|H| = 7`, `X₀` fixed by `μ`, skew-Hadamard matrix of order `508`, and its complemented spin
   family of block size `70` on `X₁, X₂, X₃`.
3. **`v = 129`, `v = 271`, and `v = 331` spin families** (`main.tex`, lines 461–483):
   Hadamard matrix of order `516` (`|H| = 7`) and pairs of distinct `(k*)` spin families giving
   distinct skew-Hadamard matrices of orders `1084` (`|H| = 9`) and `1324` (`|H| = 11`).
4. **`v = 397` — new skew-Hadamard matrices of order `1588`** (`main.tex`, Abstract &
   lines 485–506): four pairwise distinct spin families (`|H| = 11`, `X₀` fixed in all four),
   with `1)` and `2)` of symmetry `(k*)` yielding two distinct skew-Hadamard matrices of
   previously open order `4 · 397 = 1588`, and `3)` and `4)` of symmetry `(s*)` yielding two
   distinct Hadamard matrices of order `1588`.
5. **`v = 547` and `v = 631` — largest order `2524` and repaired slide companions**
   (`main.tex`, Abstract & lines 508–545): `(k*)` spin family at `v = 547` (`|H| = 13`, `X₀`
   fixed, skew-Hadamard order `2188`), five pairwise distinct `(k*)` spin families at `v = 631`
   (`|H| = 15`, `X₀` skew and fixed, five distinct skew-Hadamard matrices of order `2524`), and
   their five repaired slide-structure companions at `μ = -2` (`629 ∈ ZMod 631`).

Every declaration in this module is proved under standard Lean axioms.

## Source correspondence

- `main.tex`, Abstract (lines 55–61) & Section 3 (lines 428–546):
  - Lines 430–453 (`v = 127`): `spinFamily127`, `hasSpinStructure_spinFamily127`,
    `isGoodGSFamily_spinFamily127`, `orderOf_zmodUnit_127_19`, `spinFamily127_zero_fixed`,
    `spinFamily127Compl`, `hasSpinStructure_spinFamily127Compl`, `isSkewHadamard_spinFamily127`.
  - Lines 461–465 (`v = 129`): `spinFamily129`, `hasSpinStructure_spinFamily129`,
    `isHadamard_spinFamily129`.
  - Lines 467–474 (`v = 271`): `spinFamilies271`, `hasSpinStructure_spinFamilies271`,
    `isSkewHadamard_spinFamilies271`, `injective_spinFamilies271`.
  - Lines 476–483 (`v = 331`): `spinFamilies331`, `hasSpinStructure_spinFamilies331`,
    `isSkewHadamard_spinFamilies331`, `injective_spinFamilies331`.
  - Lines 485–506 (`v = 397`): `spinFamilies397`, `skewHadamard1588_1`, `skewHadamard1588_2`,
    `skewHadamard1588_1_ne_2`, `exists_two_skewHadamard_order_1588`.
  - Lines 508–518 (`v = 547`): `spinFamily547`, `isSkewHadamard_spinFamily547`.
  - Lines 521–545 (`v = 631`): `spinFamilies631`, `skewHadamard2524`, `slideFamilies631`,
    `hasSlideStructure_slideFamilies631`, `isSkewHadamard_slideFamilies631`.
-/

public section

namespace Papers.arxiv_2404_14375

open scoped BigOperators Pointwise Matrix Finset

/-! ### 0. Subgroup Certification, Matrix Injectivity & Sign-Twisted Slide Helpers -/

private lemma checkHSubgroup_spec {v : ℕ} {H : List ℕ} (hc : checkHSubgroup v H = true) :
    ∀ h₁ ∈ H, Nat.Coprime h₁ v ∧ ∀ h₂ ∈ H, ∃ h₃ ∈ H, h₃ % v = (h₁ * h₂) % v := by
  change (H.all fun h₁ ↦ (Nat.gcd h₁ v == 1) &&
    H.all fun h₂ ↦ H.any fun h₃ ↦ (h₃ % v == (h₁ * h₂) % v)) = true at hc
  simpa only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] using hc

private lemma mul_mem_orbitFinset_one {v : ℕ} {H : List ℕ}
    (hc : checkHSubgroup v H = true) {a b : (ZMod v)ˣ}
    (ha : (a : ZMod v) ∈ orbitFinset v H [1]) (hb : (b : ZMod v) ∈ orbitFinset v H [1]) :
    (((a * b : (ZMod v)ˣ) : ZMod v)) ∈ orbitFinset v H [1] := by
  have hspec := checkHSubgroup_spec hc
  rw [mem_orbitFinset] at ha hb ⊢
  rcases ha with ⟨h₁, hh₁, r₁, hr₁, ha_eq⟩; rcases hb with ⟨h₂, hh₂, r₂, hr₂, hb_eq⟩
  simp only [List.mem_singleton] at hr₁ hr₂; subst hr₁; subst hr₂
  obtain ⟨h₃, hh₃, hmod⟩ := (hspec h₁ hh₁).2 h₂ hh₂
  refine ⟨h₃, hh₃, 1, List.Mem.head _, ?_⟩
  rw [mul_one, ← ZMod.natCast_mod h₃ v, hmod, ZMod.natCast_mod, Nat.cast_mul, Units.val_mul]
  simpa only [mul_one] using congrArg₂ (· * ·) ha_eq hb_eq

private lemma pow_mem_orbitFinset_one {v : ℕ} {H : List ℕ} (h1 : 1 ∈ H)
    (hc : checkHSubgroup v H = true) {a : (ZMod v)ˣ}
    (ha : (a : ZMod v) ∈ orbitFinset v H [1]) :
    ∀ n : ℕ, (((a ^ n : (ZMod v)ˣ) : ZMod v)) ∈ orbitFinset v H [1]
  | 0 => mem_orbitFinset.mpr ⟨1, h1, 1, List.Mem.head _, by simp⟩
  | n + 1 => pow_succ a n ▸
      mul_mem_orbitFinset_one hc (pow_mem_orbitFinset_one h1 hc ha n) ha

/-- The unit subgroup `H ≤ (ZMod v)ˣ` determined by a multiplicatively closed residue list
`H : List ℕ` containing `1`. -/
def orbitUnitSubgroup (v : ℕ) [NeZero v] (H : List ℕ) (h1 : 1 ∈ H)
    (hc : checkHSubgroup v H = true) : Subgroup (ZMod v)ˣ where
  carrier := {u : (ZMod v)ˣ | (u : ZMod v) ∈ orbitFinset v H [1]}
  one_mem' := mem_orbitFinset.mpr ⟨1, h1, 1, List.Mem.head _, by simp⟩
  mul_mem' ha hb := mul_mem_orbitFinset_one hc ha hb
  inv_mem' {a} ha := by
    have hinv : a⁻¹ = a ^ (orderOf a - 1) := inv_eq_of_mul_eq_one_right <| by
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
    exact hinv ▸ pow_mem_orbitFinset_one h1 hc ha (orderOf a - 1)

theorem orbitUnitSubgroup_def (v : ℕ) [NeZero v] (H : List ℕ) (h1 : 1 ∈ H)
    (hc : checkHSubgroup v H = true) :
    (orbitUnitSubgroup v H h1 hc : Set (ZMod v)ˣ) =
      {u : (ZMod v)ˣ | (u : ZMod v) ∈ orbitFinset v H [1]} := by rfl

@[simp, grind =] theorem mem_orbitUnitSubgroup_iff {v : ℕ} [NeZero v] {H : List ℕ}
    {h1 : 1 ∈ H} {hc : checkHSubgroup v H = true} {u : (ZMod v)ˣ} :
    u ∈ orbitUnitSubgroup v H h1 hc ↔ (u : ZMod v) ∈ orbitFinset v H [1] := by rfl

theorem card_orbitUnitSubgroup (v : ℕ) [NeZero v] (H : List ℕ) (h1 : 1 ∈ H)
    (hc : checkHSubgroup v H = true) :
    Nat.card (orbitUnitSubgroup v H h1 hc) = popCount v (orbitMask v H [1]) := by
  have hspec := checkHSubgroup_spec hc
  rw [← card_orbitFinset_eq_popCount v H [1], ← Fintype.card_coe (orbitFinset v H [1]),
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun u ↦ ⟨(u.1 : ZMod v), u.2⟩)
    ⟨fun u₁ u₂ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h)), ?_⟩)
  rintro ⟨x, hx⟩
  simp only [mem_orbitFinset, List.mem_singleton] at hx
  rcases hx with ⟨h, hh, _, rfl, rfl⟩
  let u : (ZMod v)ˣ := ZMod.unitOfCoprime h (hspec h hh).1
  have hu_val : (u : ZMod v) = ((h * 1 : ℕ) : ZMod v) := by simp [u, ZMod.coe_unitOfCoprime]
  exact ⟨⟨u, mem_orbitFinset.mpr ⟨h, hh, 1, List.Mem.head _, hu_val.symm⟩⟩, Subtype.ext hu_val⟩

theorem unitMulFinset_generatedFamily_of_mem_orbitUnitSubgroup {v : ℕ} [NeZero v] {H : List ℕ}
    {h1 : 1 ∈ H} {hc : checkHSubgroup v H = true} {u : (ZMod v)ˣ}
    (hu : u ∈ orbitUnitSubgroup v H h1 hc) (μ : (ZMod v)ˣ) (reps₀ reps₁ : List ℕ) (i : Fin 4) :
    unitMulFinset u
      (generatedFamily v μ (orbitFinset v H reps₀) (orbitFinset v H reps₁) i) =
      generatedFamily v μ (orbitFinset v H reps₀) (orbitFinset v H reps₁) i := by
  have hspec := checkHSubgroup_spec hc
  rcases mem_orbitFinset.mp (mem_orbitUnitSubgroup_iff.mp hu) with ⟨h₁, hh₁, r, hr, heq⟩
  simp only [List.mem_singleton] at hr; subst hr
  have hu_eq : (u : ZMod v) = (h₁ : ZMod v) := by simpa using heq.symm
  have hstab : ∀ reps : List ℕ, unitMulFinset u (orbitFinset v H reps) = orbitFinset v H reps :=
    fun reps ↦ Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      rcases mem_unitMulFinset.mp hy with ⟨_, hx, rfl⟩
      rcases mem_orbitFinset.mp hx with ⟨h₂, hh₂, r, hr, rfl⟩
      obtain ⟨h₃, hh₃, hmod⟩ := (hspec h₁ hh₁).2 h₂ hh₂
      refine mem_orbitFinset.mpr ⟨h₃, hh₃, r, hr, ?_⟩
      have hc3 : (h₃ : ZMod v) = (h₁ : ZMod v) * (h₂ : ZMod v) := by
        rw [← ZMod.natCast_mod h₃ v, hmod, ZMod.natCast_mod, Nat.cast_mul]
      rw [Nat.cast_mul, hc3, hu_eq, Nat.cast_mul, mul_assoc]) (card_unitMulFinset u _).ge
  fin_cases i
  · change unitMulFinset u (generatedFamily v μ _ _ 0) = generatedFamily v μ _ _ 0
    rw [generatedFamily_zero]; exact hstab reps₀
  · change unitMulFinset u (generatedFamily v μ _ _ 1) = generatedFamily v μ _ _ 1
    rw [generatedFamily_one]; exact hstab reps₁
  · change unitMulFinset u (generatedFamily v μ _ _ 2) = generatedFamily v μ _ _ 2
    rw [generatedFamily_two, ← unitMulFinset_mul, mul_comm u μ, unitMulFinset_mul, hstab]
  · change unitMulFinset u (generatedFamily v μ _ _ 3) = generatedFamily v μ _ _ 3
    rw [generatedFamily_three, ← unitMulFinset_mul, mul_comm u (μ ^ 2), unitMulFinset_mul, hstab]

/-- Replacing `μ` by `-μ` in `generatedFamily` converts a spin pair `(X, μ)` with non-symmetric
block `X₁` into a slide pair `(X̃, -μ)` sharing `X₀`, `X₁`, and `X₃` while negating `X₂`. -/
theorem hasSlideStructure_generatedFamily_neg_of_hasSpinStructure {v k₀ k lam : ℕ} [NeZero v]
    {μ : (ZMod v)ˣ} {X₀ X₁ : Finset (ZMod v)}
    (hspin : HasSpinStructure k₀ k lam (generatedFamily v μ X₀ X₁) μ)
    (hnsym : ¬ X₁.IsNegClosed) :
    HasSlideStructure k₀ k lam (generatedFamily v (-μ) X₀ X₁) (-μ) := by
  set X := generatedFamily v μ X₀ X₁
  set Y := generatedFamily v (-μ) X₀ X₁
  have hdf := hspin.isGoethalsSeidelDifferenceFamily.isDifferenceFamily
  have hY0 : Y 0 = X 0 := by simp [Y, X]
  have hY1 : Y 1 = X 1 := by simp [Y, X]
  have hY2 : Y 2 = -(X 2) := by
    simp only [Y, X, generatedFamily_two]
    rw [neg_eq_neg_one_mul μ, unitMulFinset_mul, unitMulFinset_neg_one]
  have hY3 : Y 3 = X 3 := by simp [Y, X]
  have hGS : Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam Y := by
    refine Finset.isGoethalsSeidelDifferenceFamily_iff.mpr
      ⟨Finset.isDifferenceFamily_iff.mpr ⟨hdf.card_group, fun i ↦ ?_, fun g hg ↦ ?_⟩,
        hspin.isGoethalsSeidelDifferenceFamily.order_eq⟩
    · fin_cases i
      · change #(Y 0) = k₀; rw [hY0]; exact hdf.card_block 0
      · change #(Y 1) = k; rw [hY1]; exact hdf.card_block 1
      · change #(Y 2) = k; rw [hY2, ← unitMulFinset_neg_one, card_unitMulFinset]
        exact hdf.card_block 2
      · change #(Y 3) = k; rw [hY3]; exact hdf.card_block 3
    · have hneg2 : Finset.addDiffCount (Y 2) (Y 2) g = Finset.addDiffCount (X 2) (X 2) g := by
        rw [hY2, ← unitMulFinset_neg_one]
        simpa using (addDiffCount_unitMulFinset (-1) (X 2) (X 2) (-g)).trans
          (Finset.addDiffCount_neg (X 2) g)
      have hs := hdf.sum_addDiffCount_eq hg; rw [Fin.sum_univ_four] at hs ⊢
      simpa only [hY0, hY1, hneg2, hY3] using hs
  refine hasSlideStructure_iff.mpr ⟨isMultiplierPair_iff.mpr ⟨hGS, by simp [Y], ?_⟩, fun heq ↦ ?_⟩
  · simp only [Y, generatedFamily_two, generatedFamily_three, ← unitMulFinset_mul, ← sq]
  · rw [hY3, neg_eq_neg_one_mul μ, unitMulFinset_mul, (hasSpinStructure_iff.mp hspin).2,
      unitMulFinset_neg_one] at heq
    simp only [Y, X, generatedFamily_one] at heq
    exact hnsym ((Finset.isNegClosed_iff_neg_eq X₁).mpr heq)

private lemma not_isNegClosed_orbitFinset_of_mask_beq_false {v : ℕ} [NeZero v]
    {H reps : List ℕ} (h : (orbitMask v H (negReps v reps) == orbitMask v H reps) = false) :
    ¬ (orbitFinset v H reps).IsNegClosed := fun hsym ↦ by
  have heq : orbitFinset v H (negReps v reps) = orbitFinset v H reps := by
    rw [← neg_orbitFinset, (Finset.isNegClosed_iff_neg_eq _).mp hsym]
  exact Bool.noConfusion <| h.symm.trans <| beq_iff_eq.mpr <|
    (orbitFinset_eq_iff_orbitMask_eq v H (negReps v reps) H reps).mp heq

private lemma isSkewSubset_generatedFamily_zero {v : ℕ} [NeZero v] (μ : (ZMod v)ˣ)
    {H reps₀ : List ℕ} (X₁ : Finset (ZMod v)) (hc : checkOrbitSkew v H reps₀ = true) :
    (generatedFamily v μ (orbitFinset v H reps₀) X₁ 0).IsSkewSubset := by
  rw [generatedFamily_zero]; exact isSkewSubset_orbitFinset_of_check hc

private lemma isNegClosed_generatedFamily_zero {v : ℕ} [NeZero v] (μ : (ZMod v)ˣ)
    {H reps₀ : List ℕ} (X₁ : Finset (ZMod v)) (hc : checkOrbitSymm v H reps₀ = true) :
    (generatedFamily v μ (orbitFinset v H reps₀) X₁ 0).IsNegClosed := by
  rw [generatedFamily_zero]; exact isNegClosed_orbitFinset_of_check hc
private lemma generatedFamily_zero_fixed {v u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ : List ℕ} (X₁ : Finset (ZMod v)) (hc : checkOrbitFixed v u H reps₀ = true) :
    unitMulFinset (zmodUnit v u hu)
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) X₁ 0) =
      generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) X₁ 0 := by
  rw [generatedFamily_zero]; exact unitMulFinset_orbitFinset_eq_of_check hu hc
private lemma cyclicGSBlock_injective {v : ℕ} [NeZero v] :
    Function.Injective (Finset.cyclicGSBlock (v := v)) := fun D₁ D₂ h ↦ by
  ext x; have hj := congr($h 0 ((ZMod.finEquiv v).symm x))
  simp only [Finset.cyclicGSBlock_apply, sub_zero, RingEquiv.apply_symm_apply] at hj
  by_cases hx₁ : x ∈ D₁ <;> by_cases hx₂ : x ∈ D₂ <;> simp_all
private lemma mul_exchangeMatrix_inj {v : ℕ} {A B : Matrix (Fin v) (Fin v) ℤ}
    (h : A * Matrix.exchangeMatrix v ℤ = B * Matrix.exchangeMatrix v ℤ) : A = B := by
  have hR : Matrix.exchangeMatrix v ℤ * Matrix.exchangeMatrix v ℤ = 1 := by
    simpa only [(Matrix.isSymm_exchangeMatrix v ℤ).eq] using
      Matrix.exchangeMatrix_mul_transpose v ℤ
  simpa only [Matrix.mul_assoc, hR, Matrix.mul_one] using
    congrArg (· * Matrix.exchangeMatrix v ℤ) h

private lemma cyclicGSMatrix_injective {v : ℕ} [NeZero v] :
    Function.Injective (cyclicGSMatrix (v := v)) := fun X Y h ↦ by
  rw [cyclicGSMatrix_def, cyclicGSMatrix_def, Matrix.goethalsSeidelMatrix_def,
    Matrix.goethalsSeidelMatrix_def] at h
  have harr : Matrix.goethalsSeidelArray (Finset.cyclicGSBlock (X 0))
      (Finset.cyclicGSBlock (X 1)) (Finset.cyclicGSBlock (X 2)) (Finset.cyclicGSBlock (X 3))
      (Matrix.exchangeMatrix v ℤ) =
    Matrix.goethalsSeidelArray (Finset.cyclicGSBlock (Y 0))
      (Finset.cyclicGSBlock (Y 1)) (Finset.cyclicGSBlock (Y 2)) (Finset.cyclicGSBlock (Y 3))
      (Matrix.exchangeMatrix v ℤ) := by
    ext p q
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] using
      congr($h (finProdFinEquiv p) (finProdFinEquiv q))
  have hblk : ∀ b : Fin 4,
      Matrix.goethalsSeidelBlock (Finset.cyclicGSBlock (X 0)) (Finset.cyclicGSBlock (X 1))
        (Finset.cyclicGSBlock (X 2)) (Finset.cyclicGSBlock (X 3))
        (Matrix.exchangeMatrix v ℤ) 0 b =
      Matrix.goethalsSeidelBlock (Finset.cyclicGSBlock (Y 0)) (Finset.cyclicGSBlock (Y 1))
        (Finset.cyclicGSBlock (Y 2)) (Finset.cyclicGSBlock (Y 3))
        (Matrix.exchangeMatrix v ℤ) 0 b :=
    fun b ↦ Matrix.ext fun i j ↦ by
      simpa only [Matrix.goethalsSeidelArray_apply] using congr($harr (0, i) (b, j))
  funext b; fin_cases b
  · exact cyclicGSBlock_injective (by simpa using hblk 0)
  · exact cyclicGSBlock_injective (mul_exchangeMatrix_inj (by simpa using hblk 1))
  · exact cyclicGSBlock_injective (mul_exchangeMatrix_inj (by simpa using hblk 2))
  · exact cyclicGSBlock_injective (mul_exchangeMatrix_inj (by simpa using hblk 3))

private lemma generatedFamily_ne_and_cyclicGSMatrix_ne {v : ℕ} [NeZero v]
    (μ₁ μ₂ : (ZMod v)ˣ) (X₀ Y₀ : Finset (ZMod v)) {H reps₁ reps₂ : List ℕ}
    (h : (orbitMask v H reps₁ == orbitMask v H reps₂) = false) :
    generatedFamily v μ₁ X₀ (orbitFinset v H reps₁) ≠
      generatedFamily v μ₂ Y₀ (orbitFinset v H reps₂) ∧
    cyclicGSMatrix (generatedFamily v μ₁ X₀ (orbitFinset v H reps₁)) ≠
      cyclicGSMatrix (generatedFamily v μ₂ Y₀ (orbitFinset v H reps₂)) := by
  have hne1 : orbitFinset v H reps₁ ≠ orbitFinset v H reps₂ := fun heq ↦
    Bool.noConfusion <| h.symm.trans <| beq_iff_eq.mpr <|
      (orbitFinset_eq_iff_orbitMask_eq v H reps₁ H reps₂).mp heq
  have hfam : generatedFamily v μ₁ X₀ (orbitFinset v H reps₁) ≠
      generatedFamily v μ₂ Y₀ (orbitFinset v H reps₂) := fun heq ↦
    hne1 (by simpa using congrFun heq 1)
  exact ⟨hfam, fun hm ↦ hfam (cyclicGSMatrix_injective hm)⟩

private lemma injective_and_cyclicGSMatrix_injective_of_ne {m v : ℕ} [NeZero v]
    {F : Fin m → Fin 4 → Finset (ZMod v)} (hne : ∀ s t : Fin m, s ≠ t → F s ≠ F t) :
    Function.Injective F ∧ Function.Injective (fun t ↦ cyclicGSMatrix (F t)) :=
  ⟨fun s t heq ↦ Classical.byContradiction fun h ↦ hne s t h heq,
   fun s t heq ↦ Classical.byContradiction fun h ↦ hne s t h (cyclicGSMatrix_injective heq)⟩

/-! ### 1. `v = 127`: Good Matrix of Order `508` and Block-Size `70` Complement -/

/-- Elements of the order-`7` unit subgroup `H ⊂ (ZMod 127)ˣ`. -/
@[expose] def spinSubgroupList127 : List ℕ := [1, 2, 4, 8, 16, 32, 64]
/-- `H`-orbit representatives `(reps₀, reps₁)` for `(127; 63, 57, 57, 57; 107)`. -/
@[expose] def spinReps127 : List ℕ × List ℕ :=
  ([1, 3, 7, 9, 11, 19, 21, 23, 47], [0, 3, 7, 9, 11, 15, 29, 31, 55])

/-- The subgroup `H ≤ (ZMod 127)ˣ` of order `7` generated by `2`. -/
def spinSubgroup127 : Subgroup (ZMod 127)ˣ :=
  orbitUnitSubgroup 127 spinSubgroupList127 (List.Mem.head _) rfl
theorem spinSubgroup127_def :
    spinSubgroup127 = orbitUnitSubgroup 127 spinSubgroupList127 (List.Mem.head _) rfl := by rfl
theorem card_spinSubgroup127 : Nat.card spinSubgroup127 = 7 :=
  (card_orbitUnitSubgroup 127 spinSubgroupList127 (List.Mem.head _) rfl).trans rfl

/-- Spin-type Goethals–Seidel difference family for `(127; 63, 57, 57, 57; 107)` (`μ = 19`). -/
def spinFamily127 : Fin 4 → Finset (ZMod 127) :=
  generatedFamily 127 (zmodUnit 127 19) (orbitFinset 127 spinSubgroupList127 spinReps127.1)
    (orbitFinset 127 spinSubgroupList127 spinReps127.2)
theorem spinFamily127_def : spinFamily127 =
    generatedFamily 127 (zmodUnit 127 19) (orbitFinset 127 spinSubgroupList127 spinReps127.1)
      (orbitFinset 127 spinSubgroupList127 spinReps127.2) := by rfl
@[simp, grind =] theorem spinFamily127_apply (i : Fin 4) : spinFamily127 i =
    generatedFamily 127 (zmodUnit 127 19) (orbitFinset 127 spinSubgroupList127 spinReps127.1)
      (orbitFinset 127 spinSubgroupList127 spinReps127.2) i := by rfl

theorem spinFamily127_invariant {u : (ZMod 127)ˣ} (hu : u ∈ spinSubgroup127) (i : Fin 4) :
    unitMulFinset u (spinFamily127 i) = spinFamily127 i :=
  unitMulFinset_generatedFamily_of_mem_orbitUnitSubgroup hu _ _ _ i

theorem orderOf_zmodUnit_127_19 : orderOf (zmodUnit 127 19) = 3 := by
  have hcube : (zmodUnit 127 19) ^ 3 = 1 := Units.ext (by decide)
  have hne1 : zmodUnit 127 19 ≠ 1 := fun h ↦ by have := congrArg Units.val h; revert this; decide
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hcube) with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hne1
  · exact h

theorem hasSpinStructure_spinFamily127 :
    HasSpinStructure 63 57 107 spinFamily127 (zmodUnit 127 19) :=
  hasSpinStructure_of_checkSpinGenerated (by decide) rfl
theorem spinFamily127_one_ne_two : spinFamily127 1 ≠ spinFamily127 2 :=
  generatedFamily_one_ne_two_of_check (by decide) _ rfl
theorem isSpinTypeParamSet_127 : IsSpinTypeParamSet 127 63 57 107 :=
  hasSpinStructure_spinFamily127.isSpinTypeParamSet ⟨63, rfl⟩ (by decide) (by decide)
    spinFamily127_one_ne_two
theorem isGoodGSFamily_spinFamily127 : IsGoodGSFamily spinFamily127 :=
  isGoodGSFamily_of_check (by decide) hasSpinStructure_spinFamily127.isMultiplierPair rfl rfl
theorem spinFamily127_zero_fixed :
    unitMulFinset (zmodUnit 127 19) (spinFamily127 0) = spinFamily127 0 :=
  generatedFamily_zero_fixed (by decide) _ rfl

/-- Original uncomplemented `(127; 63, 70, 70, 70; 146)` spin family with block size `70` on
`X₁, X₂, X₃` whose complements give `spinFamily127`. -/
def spinFamily127Compl : Fin 4 → Finset (ZMod 127) :=
  ![spinFamily127 0, Finset.univ \ spinFamily127 1,
    Finset.univ \ spinFamily127 2, Finset.univ \ spinFamily127 3]
theorem spinFamily127Compl_def : spinFamily127Compl =
    ![spinFamily127 0, Finset.univ \ spinFamily127 1,
      Finset.univ \ spinFamily127 2, Finset.univ \ spinFamily127 3] := by rfl
@[simp, grind =] theorem spinFamily127Compl_apply (i : Fin 4) : spinFamily127Compl i =
    ![spinFamily127 0, Finset.univ \ spinFamily127 1,
      Finset.univ \ spinFamily127 2, Finset.univ \ spinFamily127 3] i := by rfl

theorem hasSpinStructure_spinFamily127Compl :
    HasSpinStructure 63 70 146 spinFamily127Compl (zmodUnit 127 19) :=
  hasSpinStructure_spinFamily127.compl_blocks123 (by decide)
theorem card_spinFamily127Compl_blocks :
    #(spinFamily127Compl 0) = 63 ∧ #(spinFamily127Compl 1) = 70 ∧
      #(spinFamily127Compl 2) = 70 ∧ #(spinFamily127Compl 3) = 70 := by
  have hdf :=
    hasSpinStructure_spinFamily127Compl.isGoethalsSeidelDifferenceFamily.isDifferenceFamily
  exact ⟨hdf.card_block 0, hdf.card_block 1, hdf.card_block 2, hdf.card_block 3⟩
theorem isSkewHadamard_spinFamily127 :
    (cyclicGSMatrix spinFamily127 : Matrix (Fin 508) (Fin 508) ℤ).IsSkewHadamard :=
  isSkewHadamard_of_checkSpinGenerated 63 57 107 (by decide) rfl rfl

/-! ### 2. `v = 129`: Spin Family and Hadamard Matrix of Order `516` -/

/-- Elements of the order-`7` unit subgroup `H ⊂ (ZMod 129)ˣ`. -/
@[expose] def spinSubgroupList129 : List ℕ := [1, 4, 16, 64, 97, 121, 127]
/-- `H`-orbit representatives `(reps₀, reps₁)` for `(129; 63, 58, 58, 58; 108)`. -/
@[expose] def spinReps129 : List ℕ × List ℕ :=
  ([1, 9, 10, 14, 19, 21, 23, 26, 27], [2, 5, 9, 10, 13, 18, 22, 27, 43, 86])

/-- The subgroup `H ≤ (ZMod 129)ˣ` of order `7`. -/
def spinSubgroup129 : Subgroup (ZMod 129)ˣ :=
  orbitUnitSubgroup 129 spinSubgroupList129 (List.Mem.head _) rfl
theorem spinSubgroup129_def :
    spinSubgroup129 = orbitUnitSubgroup 129 spinSubgroupList129 (List.Mem.head _) rfl := by rfl
theorem card_spinSubgroup129 : Nat.card spinSubgroup129 = 7 :=
  (card_orbitUnitSubgroup 129 spinSubgroupList129 (List.Mem.head _) rfl).trans rfl

/-- Spin-type Goethals–Seidel difference family for `(129; 63, 58, 58, 58; 108)` (`μ = 13`). -/
def spinFamily129 : Fin 4 → Finset (ZMod 129) :=
  generatedFamily 129 (zmodUnit 129 13) (orbitFinset 129 spinSubgroupList129 spinReps129.1)
    (orbitFinset 129 spinSubgroupList129 spinReps129.2)
theorem spinFamily129_def : spinFamily129 =
    generatedFamily 129 (zmodUnit 129 13) (orbitFinset 129 spinSubgroupList129 spinReps129.1)
      (orbitFinset 129 spinSubgroupList129 spinReps129.2) := by rfl
@[simp, grind =] theorem spinFamily129_apply (i : Fin 4) : spinFamily129 i =
    generatedFamily 129 (zmodUnit 129 13) (orbitFinset 129 spinSubgroupList129 spinReps129.1)
      (orbitFinset 129 spinSubgroupList129 spinReps129.2) i := by rfl

theorem spinFamily129_invariant {u : (ZMod 129)ˣ} (hu : u ∈ spinSubgroup129) (i : Fin 4) :
    unitMulFinset u (spinFamily129 i) = spinFamily129 i :=
  unitMulFinset_generatedFamily_of_mem_orbitUnitSubgroup hu _ _ _ i
theorem hasSpinStructure_spinFamily129 :
    HasSpinStructure 63 58 108 spinFamily129 (zmodUnit 129 13) :=
  hasSpinStructure_of_checkSpinGenerated (by decide) rfl
theorem spinFamily129_one_ne_two : spinFamily129 1 ≠ spinFamily129 2 :=
  generatedFamily_one_ne_two_of_check (by decide) _ rfl
theorem isSpinTypeParamSet_129 : IsSpinTypeParamSet 129 63 58 108 :=
  hasSpinStructure_spinFamily129.isSpinTypeParamSet ⟨64, rfl⟩ (by decide) (by decide)
    spinFamily129_one_ne_two
theorem isHadamard_spinFamily129 :
    (cyclicGSMatrix spinFamily129 : Matrix (Fin 516) (Fin 516) ℤ).IsHadamard :=
  isHadamard_of_checkSpinGenerated 63 58 108 (by decide) rfl

/-! ### 3. `v = 271`: Two `(k*)` Spin Families and Skew-Hadamard Matrices of Order `1084` -/

/-- Elements of the order-`9` unit subgroup `H ⊂ (ZMod 271)ˣ`. -/
@[expose] def spinSubgroupList271 : List ℕ := [1, 28, 106, 125, 169, 178, 242, 248, 258]
/-- `H`-orbit representative pairs `(reps₀, reps₁)` for the two `v = 271` spin families. -/
@[expose] def spinReps271 : Fin 2 → List ℕ × List ℕ :=
  ![([1, 4, 5, 7, 8, 11, 14, 16, 19, 21, 22, 25, 31, 43, 44],
     [1, 2, 3, 5, 7, 8, 12, 19, 22, 27, 38, 42, 44, 51]),
    ([1, 2, 4, 5, 7, 8, 9, 11, 14, 16, 17, 22, 25, 31, 44],
     [1, 3, 5, 9, 12, 14, 17, 19, 21, 22, 33, 44, 71, 86])]

/-- The subgroup `H ≤ (ZMod 271)ˣ` of order `9`. -/
def spinSubgroup271 : Subgroup (ZMod 271)ˣ :=
  orbitUnitSubgroup 271 spinSubgroupList271 (List.Mem.head _) rfl
theorem spinSubgroup271_def :
    spinSubgroup271 = orbitUnitSubgroup 271 spinSubgroupList271 (List.Mem.head _) rfl := by rfl
theorem card_spinSubgroup271 : Nat.card spinSubgroup271 = 9 :=
  (card_orbitUnitSubgroup 271 spinSubgroupList271 (List.Mem.head _) rfl).trans rfl

/-- The two `(271; 135, 126, 126, 126; 242)` spin difference families (`μ = 5`). -/
def spinFamilies271 (t : Fin 2) : Fin 4 → Finset (ZMod 271) :=
  generatedFamily 271 (zmodUnit 271 5) (orbitFinset 271 spinSubgroupList271 (spinReps271 t).1)
    (orbitFinset 271 spinSubgroupList271 (spinReps271 t).2)
theorem spinFamilies271_def : spinFamilies271 = fun t ↦
    generatedFamily 271 (zmodUnit 271 5) (orbitFinset 271 spinSubgroupList271 (spinReps271 t).1)
      (orbitFinset 271 spinSubgroupList271 (spinReps271 t).2) := by rfl
@[simp, grind =] theorem spinFamilies271_apply (t : Fin 2) (i : Fin 4) : spinFamilies271 t i =
    generatedFamily 271 (zmodUnit 271 5) (orbitFinset 271 spinSubgroupList271 (spinReps271 t).1)
      (orbitFinset 271 spinSubgroupList271 (spinReps271 t).2) i := by rfl

theorem spinFamilies271_invariant {u : (ZMod 271)ˣ} (hu : u ∈ spinSubgroup271)
    (t : Fin 2) (i : Fin 4) :
    unitMulFinset u (spinFamilies271 t i) = spinFamilies271 t i :=
  unitMulFinset_generatedFamily_of_mem_orbitUnitSubgroup hu _ _ _ i
theorem hasSpinStructure_spinFamilies271 (t : Fin 2) :
    HasSpinStructure 135 126 242 (spinFamilies271 t) (zmodUnit 271 5) := by
  fin_cases t <;> exact hasSpinStructure_of_checkSpinGenerated (by decide) rfl
theorem isSkewSubset_spinFamilies271_zero (t : Fin 2) : (spinFamilies271 t 0).IsSkewSubset := by
  fin_cases t <;> exact isSkewSubset_generatedFamily_zero _ _ rfl
theorem spinFamilies271_one_ne_two (t : Fin 2) :
    spinFamilies271 t 1 ≠ spinFamilies271 t 2 := by
  fin_cases t <;> exact generatedFamily_one_ne_two_of_check (by decide) _ rfl
theorem isSpinTypeParamSet_271 : IsSpinTypeParamSet 271 135 126 242 :=
  (hasSpinStructure_spinFamilies271 0).isSpinTypeParamSet ⟨135, rfl⟩ (by decide) (by decide)
    (spinFamilies271_one_ne_two 0)
theorem isSkewHadamard_spinFamilies271 (t : Fin 2) :
    (cyclicGSMatrix (spinFamilies271 t) : Matrix (Fin 1084) (Fin 1084) ℤ).IsSkewHadamard :=
  isSkewHadamard_cyclicGSMatrix
    (hasSpinStructure_spinFamilies271 t).isGoethalsSeidelDifferenceFamily
    (isSkewSubset_spinFamilies271_zero t)
theorem injective_spinFamilies271 :
    Function.Injective spinFamilies271 ∧
      Function.Injective (fun t ↦ cyclicGSMatrix (spinFamilies271 t)) := by
  apply injective_and_cyclicGSMatrix_injective_of_ne; intro s t hne
  fin_cases s <;> fin_cases t <;>
    first | exact absurd rfl hne | exact (generatedFamily_ne_and_cyclicGSMatrix_ne _ _ _ _ rfl).1

/-! ### 4. `v = 331`: Two `(k*)` Spin Families and Skew-Hadamard Matrices of Order `1324` -/

/-- Elements of the order-`11` unit subgroup `H ⊂ (ZMod 331)ˣ`. -/
@[expose] def spinSubgroupList331 : List ℕ := [1, 74, 80, 85, 111, 120, 167, 180, 270, 274, 293]
/-- `H`-orbit representative pairs `(reps₀, reps₁)` for the two `v = 331` spin families. -/
@[expose] def spinReps331 : Fin 2 → List ℕ × List ℕ :=
  ![([5, 10, 11, 13, 16, 19, 20, 22, 32, 38, 53, 56, 64, 76, 101],
     [0, 4, 11, 16, 20, 28, 31, 37, 41, 49, 53, 56, 73, 88, 101]),
    ([4, 5, 13, 14, 16, 19, 20, 22, 32, 38, 49, 53, 56, 64, 76],
     [0, 11, 13, 14, 19, 22, 31, 37, 44, 49, 56, 62, 73, 76, 88])]

/-- The subgroup `H ≤ (ZMod 331)ˣ` of order `11`. -/
def spinSubgroup331 : Subgroup (ZMod 331)ˣ :=
  orbitUnitSubgroup 331 spinSubgroupList331 (List.Mem.head _) rfl
theorem spinSubgroup331_def :
    spinSubgroup331 = orbitUnitSubgroup 331 spinSubgroupList331 (List.Mem.head _) rfl := by rfl
theorem card_spinSubgroup331 : Nat.card spinSubgroup331 = 11 :=
  (card_orbitUnitSubgroup 331 spinSubgroupList331 (List.Mem.head _) rfl).trans rfl

/-- The two `(331; 165, 155, 155, 155; 299)` spin difference families (`μ = 31`). -/
def spinFamilies331 (t : Fin 2) : Fin 4 → Finset (ZMod 331) :=
  generatedFamily 331 (zmodUnit 331 31) (orbitFinset 331 spinSubgroupList331 (spinReps331 t).1)
    (orbitFinset 331 spinSubgroupList331 (spinReps331 t).2)
theorem spinFamilies331_def : spinFamilies331 = fun t ↦
    generatedFamily 331 (zmodUnit 331 31) (orbitFinset 331 spinSubgroupList331 (spinReps331 t).1)
      (orbitFinset 331 spinSubgroupList331 (spinReps331 t).2) := by rfl
@[simp, grind =] theorem spinFamilies331_apply (t : Fin 2) (i : Fin 4) : spinFamilies331 t i =
    generatedFamily 331 (zmodUnit 331 31) (orbitFinset 331 spinSubgroupList331 (spinReps331 t).1)
      (orbitFinset 331 spinSubgroupList331 (spinReps331 t).2) i := by rfl

theorem spinFamilies331_invariant {u : (ZMod 331)ˣ} (hu : u ∈ spinSubgroup331)
    (t : Fin 2) (i : Fin 4) :
    unitMulFinset u (spinFamilies331 t i) = spinFamilies331 t i :=
  unitMulFinset_generatedFamily_of_mem_orbitUnitSubgroup hu _ _ _ i
theorem hasSpinStructure_spinFamilies331 (t : Fin 2) :
    HasSpinStructure 165 155 299 (spinFamilies331 t) (zmodUnit 331 31) := by
  fin_cases t <;> exact hasSpinStructure_of_checkSpinGenerated (by decide) rfl
theorem isSkewSubset_spinFamilies331_zero (t : Fin 2) : (spinFamilies331 t 0).IsSkewSubset := by
  fin_cases t <;> exact isSkewSubset_generatedFamily_zero _ _ rfl
theorem spinFamilies331_one_ne_two (t : Fin 2) :
    spinFamilies331 t 1 ≠ spinFamilies331 t 2 := by
  fin_cases t <;> exact generatedFamily_one_ne_two_of_check (by decide) _ rfl
theorem isSpinTypeParamSet_331 : IsSpinTypeParamSet 331 165 155 299 :=
  (hasSpinStructure_spinFamilies331 0).isSpinTypeParamSet ⟨165, rfl⟩ (by decide) (by decide)
    (spinFamilies331_one_ne_two 0)
theorem isSkewHadamard_spinFamilies331 (t : Fin 2) :
    (cyclicGSMatrix (spinFamilies331 t) : Matrix (Fin 1324) (Fin 1324) ℤ).IsSkewHadamard :=
  isSkewHadamard_cyclicGSMatrix
    (hasSpinStructure_spinFamilies331 t).isGoethalsSeidelDifferenceFamily
    (isSkewSubset_spinFamilies331_zero t)
theorem injective_spinFamilies331 :
    Function.Injective spinFamilies331 ∧
      Function.Injective (fun t ↦ cyclicGSMatrix (spinFamilies331 t)) := by
  apply injective_and_cyclicGSMatrix_injective_of_ne; intro s t hne
  fin_cases s <;> fin_cases t <;>
    first | exact absurd rfl hne | exact (generatedFamily_ne_and_cyclicGSMatrix_ne _ _ _ _ rfl).1

/-! ### 5. `v = 397`: New Skew-Hadamard and Hadamard Matrices of Order `1588` -/

/-- Elements of the order-`11` unit subgroup `H ⊂ (ZMod 397)ˣ`. -/
@[expose] def spinSubgroupList397 : List ℕ :=
  [1, 16, 31, 99, 126, 167, 256, 273, 290, 333, 393]
/-- `H`-orbit representative pairs `(reps₀, reps₁)` for all four `v = 397` spin families:
indices `0, 1` have symmetry `(k*)` and indices `2, 3` have symmetry `(s*)`. -/
@[expose] def spinReps397 : Fin 4 → List ℕ × List ℕ :=
  ![([1, 6, 7, 8, 9, 10, 11, 12, 17, 18, 20, 21, 29, 34, 46, 47, 53, 106],
     [2, 11, 12, 17, 18, 20, 24, 27, 33, 34, 36, 40, 46, 47, 53, 58, 71]),
    ([3, 4, 6, 7, 8, 17, 18, 20, 21, 23, 27, 30, 33, 36, 40, 44, 46, 53],
     [1, 8, 12, 17, 18, 20, 24, 27, 33, 34, 40, 44, 46, 47, 53, 58, 71]),
    ([3, 5, 9, 10, 11, 12, 18, 20, 21, 23, 29, 33, 36, 40, 44, 47, 61, 72],
     [2, 3, 6, 10, 17, 22, 24, 33, 34, 36, 40, 46, 47, 53, 58, 71, 72]),
    ([1, 2, 4, 6, 7, 8, 15, 17, 22, 24, 27, 30, 34, 46, 53, 58, 71, 106],
     [3, 5, 6, 11, 15, 17, 20, 22, 23, 27, 33, 34, 46, 47, 53, 58, 71])]

/-- The subgroup `H ≤ (ZMod 397)ˣ` of order `11`. -/
def spinSubgroup397 : Subgroup (ZMod 397)ˣ :=
  orbitUnitSubgroup 397 spinSubgroupList397 (List.Mem.head _) rfl
theorem spinSubgroup397_def :
    spinSubgroup397 = orbitUnitSubgroup 397 spinSubgroupList397 (List.Mem.head _) rfl := by rfl
theorem card_spinSubgroup397 : Nat.card spinSubgroup397 = 11 :=
  (card_orbitUnitSubgroup 397 spinSubgroupList397 (List.Mem.head _) rfl).trans rfl

/-- The four `(397; 198, 187, 187, 187; 362)` spin difference families (`μ = 34`). -/
def spinFamilies397 (t : Fin 4) : Fin 4 → Finset (ZMod 397) :=
  generatedFamily 397 (zmodUnit 397 34) (orbitFinset 397 spinSubgroupList397 (spinReps397 t).1)
    (orbitFinset 397 spinSubgroupList397 (spinReps397 t).2)
theorem spinFamilies397_def : spinFamilies397 = fun t ↦
    generatedFamily 397 (zmodUnit 397 34) (orbitFinset 397 spinSubgroupList397 (spinReps397 t).1)
      (orbitFinset 397 spinSubgroupList397 (spinReps397 t).2) := by rfl
@[simp, grind =] theorem spinFamilies397_apply (t i : Fin 4) : spinFamilies397 t i =
    generatedFamily 397 (zmodUnit 397 34) (orbitFinset 397 spinSubgroupList397 (spinReps397 t).1)
      (orbitFinset 397 spinSubgroupList397 (spinReps397 t).2) i := by rfl

theorem spinFamilies397_invariant {u : (ZMod 397)ˣ} (hu : u ∈ spinSubgroup397) (t i : Fin 4) :
    unitMulFinset u (spinFamilies397 t i) = spinFamilies397 t i :=
  unitMulFinset_generatedFamily_of_mem_orbitUnitSubgroup hu _ _ _ i
theorem hasSpinStructure_spinFamilies397 (t : Fin 4) :
    HasSpinStructure 198 187 362 (spinFamilies397 t) (zmodUnit 397 34) := by
  fin_cases t <;> exact hasSpinStructure_of_checkSpinGenerated (by decide) rfl
theorem spinFamilies397_zero_fixed (t : Fin 4) :
    unitMulFinset (zmodUnit 397 34) (spinFamilies397 t 0) = spinFamilies397 t 0 := by
  fin_cases t <;> exact generatedFamily_zero_fixed (by decide) _ rfl
theorem isSkewSubset_spinFamilies397_zero :
    (spinFamilies397 0 0).IsSkewSubset ∧ (spinFamilies397 1 0).IsSkewSubset :=
  ⟨isSkewSubset_generatedFamily_zero _ _ rfl, isSkewSubset_generatedFamily_zero _ _ rfl⟩
theorem isNegClosed_spinFamilies397_zero :
    (spinFamilies397 2 0).IsNegClosed ∧ (spinFamilies397 3 0).IsNegClosed :=
  ⟨isNegClosed_generatedFamily_zero _ _ rfl, isNegClosed_generatedFamily_zero _ _ rfl⟩
theorem spinFamilies397_one_ne_two (t : Fin 4) :
    spinFamilies397 t 1 ≠ spinFamilies397 t 2 := by
  fin_cases t <;> exact generatedFamily_one_ne_two_of_check (by decide) _ rfl
theorem isSpinTypeParamSet_397 : IsSpinTypeParamSet 397 198 187 362 :=
  (hasSpinStructure_spinFamilies397 0).isSpinTypeParamSet ⟨198, rfl⟩ (by decide) (by decide)
    (spinFamilies397_one_ne_two 0)

/-- First new skew-Hadamard matrix of order `1588 = 4 · 397`. -/
def skewHadamard1588_1 : Matrix (Fin 1588) (Fin 1588) ℤ := cyclicGSMatrix (spinFamilies397 0)
theorem skewHadamard1588_1_def :
    skewHadamard1588_1 = cyclicGSMatrix (spinFamilies397 0) := by rfl
@[simp, grind =] theorem skewHadamard1588_1_apply (i j : Fin 1588) :
    skewHadamard1588_1 i j = cyclicGSMatrix (spinFamilies397 0) i j := by rfl

/-- Second new skew-Hadamard matrix of order `1588 = 4 · 397`. -/
def skewHadamard1588_2 : Matrix (Fin 1588) (Fin 1588) ℤ := cyclicGSMatrix (spinFamilies397 1)
theorem skewHadamard1588_2_def :
    skewHadamard1588_2 = cyclicGSMatrix (spinFamilies397 1) := by rfl
@[simp, grind =] theorem skewHadamard1588_2_apply (i j : Fin 1588) :
    skewHadamard1588_2 i j = cyclicGSMatrix (spinFamilies397 1) i j := by rfl

theorem isSkewHadamard_skewHadamard1588_1 : skewHadamard1588_1.IsSkewHadamard :=
  isSkewHadamard_cyclicGSMatrix
    (hasSpinStructure_spinFamilies397 0).isGoethalsSeidelDifferenceFamily
    isSkewSubset_spinFamilies397_zero.1
theorem isSkewHadamard_skewHadamard1588_2 : skewHadamard1588_2.IsSkewHadamard :=
  isSkewHadamard_cyclicGSMatrix
    (hasSpinStructure_spinFamilies397 1).isGoethalsSeidelDifferenceFamily
    isSkewSubset_spinFamilies397_zero.2
theorem isHadamard_spinFamilies397 (t : Fin 4) :
    (cyclicGSMatrix (spinFamilies397 t) : Matrix (Fin 1588) (Fin 1588) ℤ).IsHadamard :=
  (hasSpinStructure_spinFamilies397 t).isHadamard_cyclicGSMatrix

theorem injective_spinFamilies397 :
    Function.Injective spinFamilies397 ∧
      Function.Injective (fun t ↦ cyclicGSMatrix (spinFamilies397 t)) := by
  apply injective_and_cyclicGSMatrix_injective_of_ne; intro s t hne
  fin_cases s <;> fin_cases t <;>
    first | exact absurd rfl hne | exact (generatedFamily_ne_and_cyclicGSMatrix_ne _ _ _ _ rfl).1
theorem spinFamilies397_zero_ne_one : spinFamilies397 0 ≠ spinFamilies397 1 :=
  fun h ↦ absurd (injective_spinFamilies397.1 h) (by decide)
theorem skewHadamard1588_1_ne_2 : skewHadamard1588_1 ≠ skewHadamard1588_2 :=
  fun h ↦ absurd (injective_spinFamilies397.2 h) (by decide)

/-- Existence of two distinct skew-Hadamard matrices of previously open order `1588 = 4 · 397`. -/
theorem exists_two_skewHadamard_order_1588 :
    ∃ H₁ H₂ : Matrix (Fin 1588) (Fin 1588) ℤ,
      H₁ ≠ H₂ ∧ H₁.IsSkewHadamard ∧ H₂.IsSkewHadamard :=
  ⟨skewHadamard1588_1, skewHadamard1588_2, skewHadamard1588_1_ne_2,
    isSkewHadamard_skewHadamard1588_1, isSkewHadamard_skewHadamard1588_2⟩

/-! ### 6. `v = 547`: `(k*)` Spin Family and Skew-Hadamard Matrix of Order `2188` -/

/-- Elements of the order-`13` unit subgroup `H ⊂ (ZMod 547)ˣ`. -/
@[expose] def spinSubgroupList547 : List ℕ :=
  [1, 46, 237, 261, 293, 350, 353, 375, 440, 475, 509, 517, 519]
/-- `H`-orbit representatives `(reps₀, reps₁)` for `(547; 273, 260, 260, 260; 506)`. -/
@[expose] def spinReps547 : List ℕ × List ℕ :=
  ([1, 4, 5, 6, 10, 11, 13, 14, 17, 25, 29, 34, 35, 40, 49, 52, 55, 64, 69, 110, 123],
   [1, 4, 5, 11, 16, 17, 20, 26, 32, 33, 34, 41, 49, 52, 55, 64, 70, 80, 123, 207])

/-- The subgroup `H ≤ (ZMod 547)ˣ` of order `13`. -/
def spinSubgroup547 : Subgroup (ZMod 547)ˣ :=
  orbitUnitSubgroup 547 spinSubgroupList547 (List.Mem.head _) rfl
theorem spinSubgroup547_def :
    spinSubgroup547 = orbitUnitSubgroup 547 spinSubgroupList547 (List.Mem.head _) rfl := by rfl
theorem card_spinSubgroup547 : Nat.card spinSubgroup547 = 13 :=
  (card_orbitUnitSubgroup 547 spinSubgroupList547 (List.Mem.head _) rfl).trans rfl

/-- Spin-type Goethals–Seidel difference family for `(547; 273, 260, 260, 260; 506)` (`μ = 40`). -/
def spinFamily547 : Fin 4 → Finset (ZMod 547) :=
  generatedFamily 547 (zmodUnit 547 40) (orbitFinset 547 spinSubgroupList547 spinReps547.1)
    (orbitFinset 547 spinSubgroupList547 spinReps547.2)
theorem spinFamily547_def : spinFamily547 =
    generatedFamily 547 (zmodUnit 547 40) (orbitFinset 547 spinSubgroupList547 spinReps547.1)
      (orbitFinset 547 spinSubgroupList547 spinReps547.2) := by rfl
@[simp, grind =] theorem spinFamily547_apply (i : Fin 4) : spinFamily547 i =
    generatedFamily 547 (zmodUnit 547 40) (orbitFinset 547 spinSubgroupList547 spinReps547.1)
      (orbitFinset 547 spinSubgroupList547 spinReps547.2) i := by rfl

theorem spinFamily547_invariant {u : (ZMod 547)ˣ} (hu : u ∈ spinSubgroup547) (i : Fin 4) :
    unitMulFinset u (spinFamily547 i) = spinFamily547 i :=
  unitMulFinset_generatedFamily_of_mem_orbitUnitSubgroup hu _ _ _ i
theorem hasSpinStructure_spinFamily547 :
    HasSpinStructure 273 260 506 spinFamily547 (zmodUnit 547 40) :=
  hasSpinStructure_of_checkSpinGenerated (by decide) rfl
theorem isSkewSubset_spinFamily547_zero : (spinFamily547 0).IsSkewSubset :=
  isSkewSubset_generatedFamily_zero _ _ rfl
theorem spinFamily547_zero_fixed :
    unitMulFinset (zmodUnit 547 40) (spinFamily547 0) = spinFamily547 0 :=
  generatedFamily_zero_fixed (by decide) _ rfl
theorem spinFamily547_one_ne_two : spinFamily547 1 ≠ spinFamily547 2 :=
  generatedFamily_one_ne_two_of_check (by decide) _ rfl
theorem isSpinTypeParamSet_547 : IsSpinTypeParamSet 547 273 260 506 :=
  hasSpinStructure_spinFamily547.isSpinTypeParamSet ⟨273, rfl⟩ (by decide) (by decide)
    spinFamily547_one_ne_two
theorem isSkewHadamard_spinFamily547 :
    (cyclicGSMatrix spinFamily547 : Matrix (Fin 2188) (Fin 2188) ℤ).IsSkewHadamard :=
  isSkewHadamard_of_checkSpinGenerated 273 260 506 (by decide) rfl rfl

/-! ### 7. `v = 631`: Largest Order `2524` Spin Families & Repaired Slide Companions -/

/-- Elements of the order-`15` unit subgroup `H ⊂ (ZMod 631)ˣ`. -/
@[expose] def spinSubgroupList631 : List ℕ :=
  [1, 8, 43, 64, 79, 188, 228, 242, 279, 310, 339, 344, 512, 562, 587]
/-- `H`-orbit representative pairs `(reps₀, reps₁)` for all five `v = 631` families. -/
@[expose] def spinReps631 : Fin 5 → List ℕ × List ℕ :=
  ![([1, 2, 3, 4, 6, 7, 12, 13, 14, 17, 19, 21, 26, 27, 31, 38, 42, 52, 62, 76, 124],
     [0, 11, 13, 14, 18, 19, 21, 22, 29, 35, 39, 46, 62, 63, 65, 66, 67, 92, 117, 124, 187]),
    ([11, 13, 19, 22, 26, 29, 31, 33, 38, 39, 44, 52, 62, 65, 66, 67, 76, 78, 117, 124, 187],
     [0, 2, 6, 7, 12, 13, 19, 21, 27, 31, 35, 44, 52, 63, 66, 76, 78, 92, 124, 126, 187]),
    ([1, 2, 4, 5, 7, 9, 14, 17, 18, 21, 23, 27, 31, 33, 42, 46, 62, 66, 67, 92, 124],
     [0, 4, 5, 9, 13, 14, 19, 21, 22, 27, 29, 31, 33, 35, 44, 63, 76, 92, 124, 126, 187]),
    ([1, 2, 4, 7, 13, 14, 23, 26, 27, 31, 33, 46, 52, 62, 65, 66, 67, 92, 117, 124, 187],
     [0, 3, 4, 6, 12, 13, 17, 18, 19, 23, 26, 27, 29, 31, 35, 46, 62, 65, 67, 76, 92]),
    ([1, 2, 3, 4, 6, 7, 12, 13, 14, 17, 19, 21, 26, 27, 31, 38, 42, 52, 62, 76, 124],
     [0, 2, 5, 6, 7, 13, 18, 19, 21, 27, 33, 39, 44, 52, 62, 63, 76, 78, 92, 117, 126])]

/-- The subgroup `H ≤ (ZMod 631)ˣ` of order `15`. -/
def spinSubgroup631 : Subgroup (ZMod 631)ˣ :=
  orbitUnitSubgroup 631 spinSubgroupList631 (List.Mem.head _) rfl
theorem spinSubgroup631_def :
    spinSubgroup631 = orbitUnitSubgroup 631 spinSubgroupList631 (List.Mem.head _) rfl := by rfl
theorem card_spinSubgroup631 : Nat.card spinSubgroup631 = 15 :=
  (card_orbitUnitSubgroup 631 spinSubgroupList631 (List.Mem.head _) rfl).trans rfl

/-- The five `(631; 315, 301, 301, 301; 587)` spin difference families (`μ = 2`). -/
def spinFamilies631 (t : Fin 5) : Fin 4 → Finset (ZMod 631) :=
  generatedFamily 631 (zmodUnit 631 2) (orbitFinset 631 spinSubgroupList631 (spinReps631 t).1)
    (orbitFinset 631 spinSubgroupList631 (spinReps631 t).2)
theorem spinFamilies631_def : spinFamilies631 = fun t ↦
    generatedFamily 631 (zmodUnit 631 2) (orbitFinset 631 spinSubgroupList631 (spinReps631 t).1)
      (orbitFinset 631 spinSubgroupList631 (spinReps631 t).2) := by rfl
@[simp, grind =] theorem spinFamilies631_apply (t : Fin 5) (i : Fin 4) : spinFamilies631 t i =
    generatedFamily 631 (zmodUnit 631 2) (orbitFinset 631 spinSubgroupList631 (spinReps631 t).1)
      (orbitFinset 631 spinSubgroupList631 (spinReps631 t).2) i := by rfl

theorem spinFamilies631_invariant {u : (ZMod 631)ˣ} (hu : u ∈ spinSubgroup631)
    (t : Fin 5) (i : Fin 4) :
    unitMulFinset u (spinFamilies631 t i) = spinFamilies631 t i :=
  unitMulFinset_generatedFamily_of_mem_orbitUnitSubgroup hu _ _ _ i
theorem hasSpinStructure_spinFamilies631 (t : Fin 5) :
    HasSpinStructure 315 301 587 (spinFamilies631 t) (zmodUnit 631 2) := by
  fin_cases t <;> exact hasSpinStructure_of_checkSpinGenerated (by decide) rfl
theorem isSkewSubset_spinFamilies631_zero (t : Fin 5) :
    (spinFamilies631 t 0).IsSkewSubset := by
  fin_cases t <;> exact isSkewSubset_generatedFamily_zero _ _ rfl
theorem spinFamilies631_zero_fixed (t : Fin 5) :
    unitMulFinset (zmodUnit 631 2) (spinFamilies631 t 0) = spinFamilies631 t 0 := by
  fin_cases t <;> exact generatedFamily_zero_fixed (by decide) _ rfl
theorem spinFamilies631_one_ne_two (t : Fin 5) :
    spinFamilies631 t 1 ≠ spinFamilies631 t 2 := by
  fin_cases t <;> exact generatedFamily_one_ne_two_of_check (by decide) _ rfl
theorem isSpinTypeParamSet_631 : IsSpinTypeParamSet 631 315 301 587 :=
  (hasSpinStructure_spinFamilies631 0).isSpinTypeParamSet ⟨315, rfl⟩ (by decide) (by decide)
    (spinFamilies631_one_ne_two 0)

/-- Indexed tuple of the five skew-Hadamard matrices of largest spin order `2524 = 4 · 631`. -/
def skewHadamard2524 (t : Fin 5) : Matrix (Fin 2524) (Fin 2524) ℤ :=
  cyclicGSMatrix (spinFamilies631 t)
theorem skewHadamard2524_def :
    skewHadamard2524 = fun t ↦ cyclicGSMatrix (spinFamilies631 t) := by rfl
@[simp, grind =] theorem skewHadamard2524_apply (t : Fin 5) (i j : Fin 2524) :
    skewHadamard2524 t i j = cyclicGSMatrix (spinFamilies631 t) i j := by rfl

theorem isSkewHadamard_skewHadamard2524 (t : Fin 5) : (skewHadamard2524 t).IsSkewHadamard := by
  rw [show skewHadamard2524 t = cyclicGSMatrix (spinFamilies631 t) from
    congrFun skewHadamard2524_def t]
  exact isSkewHadamard_cyclicGSMatrix
    (hasSpinStructure_spinFamilies631 t).isGoethalsSeidelDifferenceFamily
    (isSkewSubset_spinFamilies631_zero t)
theorem injective_spinFamilies631 :
    Function.Injective spinFamilies631 ∧ Function.Injective skewHadamard2524 := by
  rw [skewHadamard2524_def]
  apply injective_and_cyclicGSMatrix_injective_of_ne; intro s t hne
  fin_cases s <;> fin_cases t <;>
    first | exact absurd rfl hne | exact (generatedFamily_ne_and_cyclicGSMatrix_ne _ _ _ _ rfl).1

/-! #### Repaired `v = 631` Slide-Structure Companions (`μ = -2 = 629`) -/

theorem zmodUnit_631_629_eq_neg_two :
    zmodUnit 631 629 = -zmodUnit 631 2 ∧ ((zmodUnit 631 629 : (ZMod 631)ˣ) : ZMod 631) = -2 :=
  ⟨Units.ext (by decide), by decide⟩

/-- The five repaired `v = 631` slide-structure difference families (`μ = 629 ≡ -2 (mod 631)`). -/
def slideFamilies631 (t : Fin 5) : Fin 4 → Finset (ZMod 631) :=
  generatedFamily 631 (zmodUnit 631 629) (orbitFinset 631 spinSubgroupList631 (spinReps631 t).1)
    (orbitFinset 631 spinSubgroupList631 (spinReps631 t).2)
theorem slideFamilies631_def : slideFamilies631 = fun t ↦
    generatedFamily 631 (zmodUnit 631 629) (orbitFinset 631 spinSubgroupList631 (spinReps631 t).1)
      (orbitFinset 631 spinSubgroupList631 (spinReps631 t).2) := by rfl
@[simp, grind =] theorem slideFamilies631_apply (t : Fin 5) (i : Fin 4) : slideFamilies631 t i =
    generatedFamily 631 (zmodUnit 631 629) (orbitFinset 631 spinSubgroupList631 (spinReps631 t).1)
      (orbitFinset 631 spinSubgroupList631 (spinReps631 t).2) i := by rfl

theorem hasSlideStructure_slideFamilies631 (t : Fin 5) :
    HasSlideStructure 315 301 587 (slideFamilies631 t) (zmodUnit 631 629) ∧
      ¬ HasSpinStructure 315 301 587 (slideFamilies631 t) (zmodUnit 631 629) := by
  have hs : HasSlideStructure 315 301 587 (slideFamilies631 t) (zmodUnit 631 629) := by
    rw [show slideFamilies631 t = generatedFamily 631 (zmodUnit 631 629)
        (orbitFinset 631 spinSubgroupList631 (spinReps631 t).1)
        (orbitFinset 631 spinSubgroupList631 (spinReps631 t).2) from
      congrFun slideFamilies631_def t, zmodUnit_631_629_eq_neg_two.1]
    refine hasSlideStructure_generatedFamily_neg_of_hasSpinStructure
      (hasSpinStructure_spinFamilies631 t) ?_
    fin_cases t <;> exact not_isNegClosed_orbitFinset_of_mask_beq_false rfl
  exact ⟨hs, fun hsp ↦ (hasSlideStructure_iff.mp hs).2 (hasSpinStructure_iff.mp hsp).2⟩
theorem isSkewHadamard_slideFamilies631 (t : Fin 5) :
    (cyclicGSMatrix (slideFamilies631 t) : Matrix (Fin 2524) (Fin 2524) ℤ).IsSkewHadamard := by
  refine isSkewHadamard_cyclicGSMatrix
    (hasSlideStructure_slideFamilies631 t).1.isGoethalsSeidelDifferenceFamily ?_
  fin_cases t <;> exact isSkewSubset_generatedFamily_zero _ _ rfl
theorem injective_slideFamilies631 :
    Function.Injective slideFamilies631 ∧
      Function.Injective (fun t ↦ cyclicGSMatrix (slideFamilies631 t)) := by
  apply injective_and_cyclicGSMatrix_injective_of_ne; intro s t hne
  fin_cases s <;> fin_cases t <;>
    first | exact absurd rfl hne | exact (generatedFamily_ne_and_cyclicGSMatrix_ne _ _ _ _ rfl).1

end Papers.arxiv_2404_14375
