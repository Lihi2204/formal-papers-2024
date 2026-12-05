module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, Rubén
   Rodríguez-Ballesteros, "Linear codes in the folded Hamming distance and the quasi MDS
   property", arXiv:2406.13355 (v1), https://arxiv.org/abs/2406.13355. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.13355/README.md.
-/

public import Papers.arxiv_2406_13355.MatrixCharacterization

import Mathlib.Data.Finset.Sort

/-!
# Restricted and Shortened Folded Linear Codes

This module formalizes block projection, restriction, null subcodes, and shortening in the folded
Hamming metric, proves their duality and closure properties for QMDS and dually QMDS codes, and
verifies the `[3, 3, 4, 2]` counterexample (`arXiv:2406.13355v1`, Section 3).

## Main declarations

* `blockProj`, `blockRestrict`, `blockNullSubcode`, `blockShorten`, `foldedDual_blockRestrict`,
  `foldedDual_blockShorten`: block projection, restriction, null subcode, shortening, and their
  duality (Definitions 18–19).
* `IsQMDS.blockRestrict`, `IsQMDS.blockShorten_of_mul_lt`,
  `isQMDS_iff_forall_finrank_blockRestrict`, `isQMDS_iff_forall_blockShorten_eq_bot`: behavior of
  QMDS codes under restriction and shortening (Proposition 20, `\label{prop restricted QMDS}`).
* `isDuallyQMDS_iff_forall_finrank_blockRestrict`, `isDuallyQMDS_iff_forall_finrank_blockShorten`,
  `IsDuallyQMDS.blockRestrict`, `IsDuallyQMDS.blockShorten`: dimension characterizations and
  closure of dually QMDS codes under restriction and shortening (Theorem 1,
  `\label{th restricted dually qmds}`).
* `example23_finrank_blockRestrict`, `example23_finrank_blockShorten`: counterexample showing
  Theorem 1 fails for non-dually QMDS codes (Example 21, `\label{ex shortening not QMDS}`).
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2406_13355

/-! ### 1. Projection, restriction, null subcode, shortening, and duality (Definitions 18–19) -/

section RestrictionAndShortening

variable {F : Type*} [Field F] {n r : ℕ}

/-- **Definition 18 (`\pi_I`)**: block projection from `Fin n → (Fin r → F)` onto the block
coordinates in `I : Finset (Fin n)`, ordered canonically via `I.orderIsoOfFin rfl`. -/
noncomputable def blockProj (I : Finset (Fin n)) :
    (Fin n → (Fin r → F)) →ₗ[F] (Fin I.card → (Fin r → F)) where
  toFun c j := c ((I.orderIsoOfFin rfl j).1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem blockProj_apply (I : Finset (Fin n)) (c : Fin n → (Fin r → F)) (j : Fin I.card) :
    blockProj I c j = c ((I.orderIsoOfFin rfl j).1) := rfl

/-- Zero-extension right inverse to `blockProj I`, supported inside `I`. -/
noncomputable def blockExtendZero (I : Finset (Fin n))
    (y : Fin I.card → (Fin r → F)) : Fin n → (Fin r → F) :=
  fun i ↦ by
    classical
    exact if hi : i ∈ I then y ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

theorem blockProj_blockExtendZero (I : Finset (Fin n)) (y : Fin I.card → (Fin r → F)) :
    blockProj I (blockExtendZero I y) = y := by
  classical
  ext j a
  have hj : (I.orderIsoOfFin rfl j).1 ∈ I := (I.orderIsoOfFin rfl j).2
  simp only [blockProj_apply, blockExtendZero, hj, ↓reduceDIte]
  have hsub : (⟨(I.orderIsoOfFin rfl j).1, hj⟩ : I) = I.orderIsoOfFin rfl j := Subtype.ext rfl
  rw [hsub, OrderIso.symm_apply_apply]

theorem blockExtendZero_eq_zero_of_not_mem (I : Finset (Fin n))
    (y : Fin I.card → (Fin r → F)) {i : Fin n} (hi : i ∉ I) :
    blockExtendZero I y i = 0 := by
  classical
  simp [blockExtendZero, hi]

theorem blockProj_surjective (I : Finset (Fin n)) :
    Function.Surjective (blockProj (F := F) (r := r) I) :=
  fun y ↦ ⟨blockExtendZero I y, blockProj_blockExtendZero I y⟩

theorem sum_dotProduct_blockExtendZero (I : Finset (Fin n)) (c : Fin n → (Fin r → F))
    (y : Fin I.card → (Fin r → F)) :
    ∑ i : Fin n, c i ⬝ᵥ blockExtendZero I y i =
      ∑ j : Fin I.card, blockProj I c j ⬝ᵥ y j := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · rw [← Finset.sum_attach I]
    refine (Fintype.sum_equiv (I.orderIsoOfFin rfl).toEquiv _ _ fun j ↦ ?_).symm
    have hj : (I.orderIsoOfFin rfl j).1 ∈ I := (I.orderIsoOfFin rfl j).2
    simp only [RelIso.coe_fn_toEquiv, blockProj_apply, blockExtendZero, hj, ↓reduceDIte]
    have hsub : (⟨(I.orderIsoOfFin rfl j).1, hj⟩ : I) = I.orderIsoOfFin rfl j := Subtype.ext rfl
    rw [hsub, OrderIso.symm_apply_apply]
  · intro i _ hi
    simp [blockExtendZero, hi]

/-- **Definition 19 (`C^I`)**: the restricted folded linear code `π_I(C)`. -/
noncomputable def blockRestrict (C : LinearArrayCode F (Fin n) (Fin r)) (I : Finset (Fin n)) :
    LinearArrayCode F (Fin I.card) (Fin r) :=
  C.map (blockProj I)

/-- **Definition 19 (`C(I)`)**: the null subcode `C ∩ ker(π_I)`. -/
noncomputable def blockNullSubcode (C : LinearArrayCode F (Fin n) (Fin r)) (I : Finset (Fin n)) :
    LinearArrayCode F (Fin n) (Fin r) :=
  C ⊓ LinearMap.ker (blockProj I)

/-- **Definition 19 (`C_I`)**: the shortened folded linear code `π_I(C([n] \ I))`. -/
noncomputable def blockShorten (C : LinearArrayCode F (Fin n) (Fin r)) (I : Finset (Fin n)) :
    LinearArrayCode F (Fin I.card) (Fin r) :=
  (blockNullSubcode C (Finset.univ \ I)).map (blockProj I)

theorem mem_blockNullSubcode_iff {C : LinearArrayCode F (Fin n) (Fin r)} {I : Finset (Fin n)}
    {c : Fin n → (Fin r → F)} :
    c ∈ blockNullSubcode C I ↔ c ∈ C ∧ ∀ i ∈ I, c i = 0 := by
  rw [blockNullSubcode, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi
    have hj := congrFun h ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    rw [blockProj_apply, OrderIso.apply_symm_apply] at hj
    exact hj
  · intro h
    ext j
    simp only [blockProj_apply, Pi.zero_apply]
    exact congrFun (h _ (I.orderIsoOfFin rfl j).2) _

theorem mem_blockShorten_iff {C : LinearArrayCode F (Fin n) (Fin r)} {I : Finset (Fin n)}
    {y : Fin I.card → (Fin r → F)} :
    y ∈ blockShorten C I ↔ blockExtendZero I y ∈ C := by
  rw [blockShorten, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_blockNullSubcode_iff] at hc
    have hce : blockExtendZero I (blockProj I c) = c := by
      classical
      ext i
      by_cases hi : i ∈ I
      · simp only [blockExtendZero, hi, ↓reduceDIte, blockProj_apply]
        have heq : (I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 = i :=
          congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        rw [heq]
      · have hi_sdiff : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        simp [blockExtendZero, hi, hc.2 i hi_sdiff]
    rw [hce]
    exact hc.1
  · intro hy
    refine ⟨blockExtendZero I y, ?_, blockProj_blockExtendZero I y⟩
    rw [mem_blockNullSubcode_iff]
    refine ⟨hy, fun i hi ↦ ?_⟩
    rw [Finset.mem_sdiff] at hi
    exact blockExtendZero_eq_zero_of_not_mem I y hi.2

/-- Dimension relation `dim(C) = dim(C^I) + dim(C(I))`. -/
theorem finrank_blockRestrict_add_finrank_blockNullSubcode
    (C : LinearArrayCode F (Fin n) (Fin r)) (I : Finset (Fin n)) :
    Module.finrank F (blockRestrict C I) + Module.finrank F (blockNullSubcode C I) =
      Module.finrank F C := by
  let f : C →ₗ[F] (Fin I.card → (Fin r → F)) := (blockProj I).domRestrict C
  have hrng : LinearMap.range f = blockRestrict C I := by
    ext y
    simp [f, blockRestrict]
  have hker : LinearMap.ker f = (blockNullSubcode C I).comap C.subtype := by
    ext ⟨c, hc⟩
    simp [f, blockNullSubcode]
  have hker_fin : Module.finrank F (LinearMap.ker f) = Module.finrank F (blockNullSubcode C I) := by
    rw [hker]
    refine LinearEquiv.finrank_eq ?_
    exact
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, (Submodule.mem_inf.mp y.2).1⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have h := f.finrank_range_add_finrank_ker
  rw [hrng, hker_fin] at h
  exact h

/-- `dim(C_I) = dim(C([n] \ I))`. -/
theorem finrank_blockShorten_eq_finrank_blockNullSubcode
    (C : LinearArrayCode F (Fin n) (Fin r)) (I : Finset (Fin n)) :
    Module.finrank F (blockShorten C I) =
      Module.finrank F (blockNullSubcode C (Finset.univ \ I)) := by
  have hinj :
      Function.Injective ((blockProj I).domRestrict (blockNullSubcode C (Finset.univ \ I))) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, hc⟩ h0
    rw [mem_blockNullSubcode_iff] at hc
    ext i j
    by_cases hi : i ∈ I
    · have hj := congrFun h0 ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)
      dsimp only [LinearMap.domRestrict_apply, blockProj_apply, Pi.zero_apply] at hj
      rw [OrderIso.apply_symm_apply] at hj
      exact congrFun hj j
    · have hi_sdiff : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      simp [hc.2 i hi_sdiff]
  have hrng : LinearMap.range ((blockProj I).domRestrict (blockNullSubcode C (Finset.univ \ I))) =
      blockShorten C I := by
    ext y
    simp [blockShorten]
  rw [← hrng, LinearMap.finrank_range_of_inj hinj]

/-- `dim(C) = dim(C^{[n] \ I}) + dim(C_I)`. -/
theorem finrank_blockRestrict_compl_add_finrank_blockShorten
    (C : LinearArrayCode F (Fin n) (Fin r)) (I : Finset (Fin n)) :
    Module.finrank F (blockRestrict C (Finset.univ \ I)) + Module.finrank F (blockShorten C I) =
      Module.finrank F C := by
  rw [finrank_blockShorten_eq_finrank_blockNullSubcode,
    finrank_blockRestrict_add_finrank_blockNullSubcode]

/-- Duality between restriction and shortening (`\cite[Th. 1.5.7]{pless}`):
`(C^I)^⊥ = (C^⊥)_I`. -/
theorem foldedDual_blockRestrict (C : LinearArrayCode F (Fin n) (Fin r)) (I : Finset (Fin n)) :
    foldedDual (blockRestrict C I) = blockShorten (foldedDual C) I := by
  ext y
  rw [mem_foldedDual, mem_blockShorten_iff, mem_foldedDual]
  constructor
  · intro hy c hc
    rw [sum_dotProduct_blockExtendZero]
    exact hy (blockProj I c) (Submodule.mem_map_of_mem hc)
  · rintro hy _ ⟨c, hc, rfl⟩
    rw [← sum_dotProduct_blockExtendZero]
    exact hy c hc

/-- Duality between shortening and restriction: `(C_I)^⊥ = (C^⊥)^I`. -/
theorem foldedDual_blockShorten (C : LinearArrayCode F (Fin n) (Fin r)) (I : Finset (Fin n)) :
    foldedDual (blockShorten C I) = blockRestrict (foldedDual C) I := by
  apply foldedDual_injective
  rw [foldedDual_foldedDual, foldedDual_blockRestrict, foldedDual_foldedDual]

/-- Minimum distance of `C_I` is at least `foldedMinDist C` whenever `C_I ≠ ⊥`. -/
theorem foldedMinDist_le_foldedMinDist_blockShorten
    {C : LinearArrayCode F (Fin n) (Fin r)} {I : Finset (Fin n)} (hCI : blockShorten C I ≠ ⊥) :
    foldedMinDist C ≤ foldedMinDist (blockShorten C I) := by
  classical
  have hC : C ≠ ⊥ := by
    intro hbot
    apply hCI
    ext y
    rw [mem_blockShorten_iff, hbot, Submodule.mem_bot]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by ext i j; simp [blockExtendZero]⟩
    have := congrArg (blockProj I) h
    rwa [blockProj_blockExtendZero, map_zero] at this
  rw [le_foldedMinDist_iff hCI]
  intro y hy hy0
  rw [mem_blockShorten_iff] at hy
  have hext_ne : blockExtendZero I y ≠ 0 := by
    intro h0
    apply hy0
    have := congrArg (blockProj I) h0
    rwa [blockProj_blockExtendZero, map_zero] at this
  have hwt_eq : foldedWeight (blockExtendZero I y) = foldedWeight y := by
    rw [foldedWeight_eq_card_filter, foldedWeight_eq_card_filter]
    refine (Finset.card_bij (fun (j : Fin I.card) _ ↦ (I.orderIsoOfFin rfl j).1)
      (fun j hj ↦ ?_)
      (fun j₁ _ j₂ _ h ↦ (I.orderIsoOfFin rfl).injective (Subtype.ext h))
      (fun i hi ↦ ?_)).symm
    · have hyj := (Finset.mem_filter.mp hj).2
      have hmem := (I.orderIsoOfFin rfl j).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [blockExtendZero, hmem, ↓reduceDIte]
      have hsub : (⟨(I.orderIsoOfFin rfl j).1, hmem⟩ : I) = I.orderIsoOfFin rfl j := Subtype.ext rfl
      rw [hsub, OrderIso.symm_apply_apply]
      exact hyj
    · have hi_ne := (Finset.mem_filter.mp hi).2
      have hiI : i ∈ I := by
        by_contra hnot
        exact hi_ne (blockExtendZero_eq_zero_of_not_mem I y hnot)
      refine ⟨(I.orderIsoOfFin rfl).symm ⟨i, hiI⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq_idx : (I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hiI⟩)).1 = i :=
          congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiI⟩)
        simpa [blockExtendZero, hiI, heq_idx] using hi_ne
      · exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiI⟩)
  rw [← hwt_eq]
  exact foldedMinDist_le_foldedWeight hy hext_ne

end RestrictionAndShortening

/-! ### 2. Restriction and shortening of QMDS and dually QMDS codes (Proposition 20, Theorem 1) -/

section RestrictedAndShortenedQMDS

variable {F : Type*} [Field F] {n r : ℕ}

/-- **Proposition 20, Item 1 (`\label{prop restricted QMDS}`)**: `C` is QMDS iff `dim(C^I) = dim(C)`
for all `I` with `r * |I| ≥ dim(C)`. -/
theorem isQMDS_iff_forall_finrank_blockRestrict {C : LinearArrayCode F (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hC : C ≠ ⊥) :
    IsQMDS C ↔ ∀ I : Finset (Fin n), Module.finrank F C ≤ r * I.card →
      Module.finrank F (blockRestrict C I) = Module.finrank F C := by
  have hk_pos : 0 < Module.finrank F C := by
    have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    exact Module.finrank_pos
  have hk_le : Module.finrank F C ≤ r * n := finrank_le_mul C
  have hmul_comm : n * r = r * n := Nat.mul_comm n r
  have hq_lt : (Module.finrank F C - 1) / r < n := by
    rw [Nat.div_lt_iff_lt_mul hr]; omega
  obtain ⟨G, hG, hGrk⟩ := exists_isFoldedGeneratorMatrix C
  have hblockCols_eq : ∀ I : Finset (Fin n),
      (blockCols G I).rank = Module.finrank F (blockRestrict C I) := by
    intro I
    rw [← Matrix.finrank_generatedBy]
    let e : (I × Fin r → F) ≃ₗ[F] (Fin I.card → (Fin r → F)) :=
      { toFun := fun z j a ↦ z (I.orderIsoOfFin rfl j, a)
        invFun := fun y p ↦ y ((I.orderIsoOfFin rfl).symm p.1) p.2
        left_inv := fun z ↦ by ext ⟨p, a⟩; simp
        right_inv := fun y ↦ by ext j a; simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hmap : (blockCols G I).generatedBy.map e.toLinearMap = blockRestrict C I := by
      ext y
      rw [Submodule.mem_map_equiv]
      simp only [Matrix.mem_generatedBy_iff, blockRestrict, Submodule.mem_map]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨(arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm (a ᵥ* G), ?_, ?_⟩
        · rw [← mem_flattenCode, ← hG.eq, Matrix.mem_generatedBy_iff]
          exact ⟨a, rfl⟩
        · ext j a'
          have hja := congrFun ha (I.orderIsoOfFin rfl j, a')
          simpa [e, Matrix.vecMul, dotProduct] using hja
      · rintro ⟨c, hc, rfl⟩
        have hflat : arrayFlattenLinearEquiv F (Fin n) (Fin r) c ∈ G.generatedBy := by
          rw [hG.eq, mem_flattenCode, LinearEquiv.symm_apply_apply]; exact hc
        obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hflat
        refine ⟨a, ?_⟩
        ext ⟨p, a'⟩
        have hpa := congrFun ha (p.1, a')
        simpa [e, Matrix.vecMul, dotProduct] using hpa
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq e (blockCols G I).generatedBy).symm
  rw [isQMDS_iff_forall_blockCols_gen_rank hG rfl hr hC]
  simp only [hblockCols_eq]
  constructor
  · intro hall I hI_ge
    have hq_le_I : (Module.finrank F C - 1) / r + 1 ≤ I.card := by
      have hmod : Module.finrank F C - 1 =
          r * ((Module.finrank F C - 1) / r) + (Module.finrank F C - 1) % r :=
        (Nat.div_add_mod _ r).symm
      have hrem : (Module.finrank F C - 1) % r < r := Nat.mod_lt _ hr
      by_contra hlt
      have hle' : I.card ≤ (Module.finrank F C - 1) / r := by omega
      have hmul' : r * I.card ≤ r * ((Module.finrank F C - 1) / r) := Nat.mul_le_mul_left r hle'
      omega
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hq_le_I
    have hrkJ := hall J hJ
    apply le_antisymm
    · exact Submodule.finrank_map_le (blockProj I) C
    · rw [← hrkJ]
      let πJI : (Fin I.card → (Fin r → F)) →ₗ[F] (Fin J.card → (Fin r → F)) :=
        { toFun := fun y j ↦ y ((I.orderIsoOfFin rfl).symm ⟨(J.orderIsoOfFin rfl j).1,
            hJI (J.orderIsoOfFin rfl j).2⟩)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hcomp : (blockRestrict C I).map πJI = blockRestrict C J := by
        ext z
        simp only [blockRestrict, Submodule.mem_map]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
          exact ⟨c, hc, by ext j; simp [πJI]⟩
        · rintro ⟨c, hc, rfl⟩
          exact ⟨blockProj I c, ⟨c, hc, rfl⟩, by ext j; simp [πJI]⟩
      rw [← hcomp]
      exact Submodule.finrank_map_le πJI (blockRestrict C I)
  · intro hall I hI
    apply hall I
    rw [hI]
    have hmod : Module.finrank F C - 1 =
        r * ((Module.finrank F C - 1) / r) + (Module.finrank F C - 1) % r :=
      (Nat.div_add_mod _ r).symm
    have hrem : (Module.finrank F C - 1) % r < r := Nat.mod_lt _ hr
    rw [mul_add, mul_one]
    omega

/-- **Proposition 20, Item 3 (`\label{prop restricted QMDS}`)**: `C` is QMDS iff `C_I = ⊥` for all
`I` with `r * (n - |I|) ≥ dim(C)`. -/
theorem isQMDS_iff_forall_blockShorten_eq_bot {C : LinearArrayCode F (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hC : C ≠ ⊥) :
    IsQMDS C ↔ ∀ I : Finset (Fin n), Module.finrank F C ≤ r * (n - I.card) →
      blockShorten C I = ⊥ := by
  have h1 := isQMDS_iff_forall_finrank_blockRestrict hr hC
  rw [h1]
  constructor
  · intro hall I hI
    let J := Finset.univ \ I
    have hJ_card : J.card = n - I.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    have hfinJ := hall J (by rw [hJ_card]; exact hI)
    have hsum := finrank_blockRestrict_compl_add_finrank_blockShorten C I
    change Module.finrank F (blockRestrict C J) + Module.finrank F (blockShorten C I) =
      Module.finrank F C at hsum
    have h0 : Module.finrank F (blockShorten C I) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  · intro hall I hI
    let J := Finset.univ \ I
    have hI_le_n : I.card ≤ n := by simpa using Finset.card_le_univ I
    have hJ_card : n - J.card = I.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      omega
    have hbot := hall J (by rw [hJ_card]; exact hI)
    have hsum := finrank_blockRestrict_compl_add_finrank_blockShorten C J
    have hJJ : Finset.univ \ J = I := Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)
    rw [hJJ, hbot] at hsum
    simpa using hsum

/-- **Proposition 20, Item 2 (`\label{prop restricted QMDS}`)**: if `C` is QMDS, `I` is nonempty,
and `r * |I| < dim(C)`, then `r * (|I| - 1) < dim(C^I) ≤ r * |I|`. -/
theorem IsQMDS.lt_finrank_blockRestrict_of_mul_lt {C : LinearArrayCode F (Fin n) (Fin r)}
    (hC : IsQMDS C) {I : Finset (Fin n)} (hI_ne : I.Nonempty)
    (hI : r * I.card < Module.finrank F C) :
    r * (I.card - 1) < Module.finrank F (blockRestrict C I) ∧
      Module.finrank F (blockRestrict C I) ≤ r * I.card := by
  refine ⟨?_, finrank_le_mul (blockRestrict C I)⟩
  rcases hC with ⟨hr, hne, hd⟩
  have hI_pos : 1 ≤ I.card := Finset.one_le_card.mpr hI_ne
  set k := Module.finrank F C
  have hk_pos : 0 < k := by
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne
    exact Module.finrank_pos
  have hk_le : k ≤ r * n := finrank_le_mul C
  let m := (k + r - 1) / r
  have hm_le_n : m ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hr]
    have : n * r = r * n := Nat.mul_comm n r
    omega
  have hI_lt_m : I.card < m := by
    rw [Nat.lt_div_iff_mul_lt hr]
    have : I.card * r = r * I.card := Nat.mul_comm _ _
    omega
  have hm_le_univ : m ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa [Fintype.card_fin] using hm_le_n
  obtain ⟨S, hIS, hS_card⟩ :=
    Finset.exists_superset_card_eq (Nat.le_of_lt hI_lt_m) hm_le_univ
  obtain ⟨G, hG, -⟩ := exists_isFoldedGeneratorMatrix C
  have hm_eq : m = (Module.finrank F C - 1) / r + 1 := by
    dsimp only [m, k]
    have hnum : Module.finrank F C + r - 1 = (Module.finrank F C - 1) + 1 * r := by omega
    rw [hnum, Nat.add_mul_div_right _ _ hr]
  have hS_rank : (blockCols G S).rank = k :=
    (isQMDS_iff_forall_blockCols_gen_rank hG rfl hr hne).mp ⟨hr, hne, hd⟩ S (hS_card.trans hm_eq)
  let eIdx : (Fin I.card × Fin r) ≃ (↥I × Fin r) :=
    Equiv.prodCongr (I.orderIsoOfFin rfl).toEquiv (Equiv.refl (Fin r))
  have hgenerated_I : (blockCols G I).generatedBy =
      (flattenCode (blockRestrict C I)).map
        (LinearEquiv.funCongrLeft F F eIdx.symm).toLinearMap := by
    ext x
    rw [Matrix.mem_generatedBy_iff, Submodule.mem_map_equiv, mem_flattenCode, blockRestrict,
      Submodule.mem_map]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨(arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm (a ᵥ* G), ?_, ?_⟩
      · rw [← mem_flattenCode, ← hG.eq, Matrix.mem_generatedBy_iff]
        exact ⟨a, rfl⟩
      · ext j b
        simp [eIdx, blockProj_apply, blockCols_apply, Matrix.vecMul, dotProduct]
    · rintro ⟨c, hc, hcx⟩
      have hflat : arrayFlattenLinearEquiv F (Fin n) (Fin r) c ∈ G.generatedBy := by
        rw [hG.eq, mem_flattenCode, LinearEquiv.symm_apply_apply]
        exact hc
      obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hflat
      refine ⟨a, ?_⟩
      ext ⟨j, b⟩
      have hpa := congrFun ha (j.1, b)
      have hxjb : blockProj I c ((I.orderIsoOfFin rfl).symm j) b = x (j, b) := by
        have h1 := congrFun (congrFun hcx ((I.orderIsoOfFin rfl).symm j)) b
        simpa [eIdx] using h1
      have hord : (I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm j)).1 = j.1 :=
        congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply j)
      simp only [blockProj_apply, hord] at hxjb
      simpa [blockCols_apply, Matrix.vecMul, dotProduct] using hpa.trans hxjb
  have hI_rank : (blockCols G I).rank = Module.finrank F (blockRestrict C I) := by
    rw [← Matrix.finrank_generatedBy, hgenerated_I, LinearEquiv.finrank_map_eq, finrank_flattenCode]
  have hgenerated_transpose : ∀ (J : Finset (Fin n)),
      (blockCols G J)ᵀ.generatedBy = Submodule.span F (Set.range (blockCols G J)ᵀ.row) := by
    intro J
    ext x
    rw [Matrix.mem_generatedBy_iff, Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm a, ?_⟩
      ext row
      simp [Matrix.vecMul, dotProduct, Finsupp.sum_fintype]
    · rintro ⟨f, rfl⟩
      refine ⟨fun p ↦ f p, ?_⟩
      ext row
      simp [Matrix.vecMul, dotProduct, Finsupp.sum_fintype]
  let T : Finset (↥S × Fin r) := Finset.univ.filter fun p : ↥S × Fin r ↦ p.1.1 ∈ I
  have hspan_le : Submodule.span F (Set.range (blockCols G S)ᵀ.row) ≤
      Submodule.span F (Set.range fun p : T ↦ (blockCols G S)ᵀ.row p.1) ⊔
        Submodule.span F (Set.range fun p : ↥(Finset.univ \ T) ↦ (blockCols G S)ᵀ.row p.1) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    by_cases hp : p ∈ T
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩)
    · refine Submodule.mem_sup_right (Submodule.subset_span ⟨⟨p, ?_⟩, rfl⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
  have hT_le_I : Submodule.span F (Set.range fun p : T ↦ (blockCols G S)ᵀ.row p.1) ≤
      Submodule.span F (Set.range (blockCols G I)ᵀ.row) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨⟨j, b⟩, hp⟩, rfl⟩
    have hjI : j.1 ∈ I := (Finset.mem_filter.mp hp).2
    refine Submodule.subset_span ⟨(⟨j.1, hjI⟩, b), ?_⟩
    ext row
    simp [blockCols_apply]
  have hT_card : T.card = I.card * r := by
    have hbij : T = (Finset.univ.filter fun j : ↥S ↦ j.1 ∈ I) ×ˢ Finset.univ := by
      ext ⟨j, b⟩
      simp [T]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, hIS hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
  have hcompl_finrank : Module.finrank F
      (Submodule.span F (Set.range fun p : ↥(Finset.univ \ T) ↦ (blockCols G S)ᵀ.row p.1)) ≤
      (S.card - I.card) * r := by
    classical
    have hle := finrank_span_le_card
      (R := F) (Set.range fun p : ↥(Finset.univ \ T) ↦ (blockCols G S)ᵀ.row p.1)
    have hcard_range : (Set.range fun p : ↥(Finset.univ \ T) ↦
        (blockCols G S)ᵀ.row p.1).toFinset.card ≤ (S.card - I.card) * r := by
      rw [Set.toFinset_range]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ T),
        Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hT_card,
        Nat.sub_mul]
    exact hle.trans hcard_range
  have hk_ub : k ≤ Module.finrank F (blockRestrict C I) + (S.card - I.card) * r := by
    rw [← hS_rank, ← Matrix.rank_transpose, ← Matrix.finrank_generatedBy, hgenerated_transpose S,
      ← hI_rank, ← Matrix.rank_transpose, ← Matrix.finrank_generatedBy, hgenerated_transpose I]
    have h1 := Submodule.finrank_mono hspan_le
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F (Set.range fun p : T ↦ (blockCols G S)ᵀ.row p.1))
      (Submodule.span F (Set.range fun p : ↥(Finset.univ \ T) ↦ (blockCols G S)ᵀ.row p.1))
    have h3 := Submodule.finrank_mono hT_le_I
    omega
  have hm_mul_lt : m * r < k + r := by
    have hdiv := Nat.div_mul_le_self (k + r - 1) r
    dsimp only [m]
    omega
  have hS_sub_mul : (S.card - I.card) * r + I.card * r = m * r := by
    rw [← Nat.add_mul, hS_card, Nat.sub_add_cancel (Nat.le_of_lt hI_lt_m)]
  have hI_sub_mul : (I.card - 1) * r + r = I.card * r := by
    have : I.card - 1 + 1 = I.card := by omega
    conv_rhs => rw [← this, Nat.add_mul, Nat.one_mul]
  have hcomm1 : r * (I.card - 1) = (I.card - 1) * r := Nat.mul_comm _ _
  omega

/-- **Proposition 20 (closure of QMDS under restriction)**: if `C` is QMDS and `I.Nonempty`, then
`blockRestrict C I` is QMDS. -/
theorem IsQMDS.blockRestrict {C : LinearArrayCode F (Fin n) (Fin r)} (hC : IsQMDS C)
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    IsQMDS (Papers.arxiv_2406_13355.blockRestrict C I) := by
  have hr := hC.1
  have hne := hC.2.1
  have hI_pos : 1 ≤ I.card := Finset.one_le_card.mpr hI
  have hCI_ne : Papers.arxiv_2406_13355.blockRestrict C I ≠ ⊥ := by
    intro hbot
    by_cases hge : Module.finrank F C ≤ r * I.card
    · have hfin := (isQMDS_iff_forall_finrank_blockRestrict hr hne).mp hC I hge
      have h0 : Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) = 0 := by
        rw [hbot]; exact finrank_bot F _
      have hk_pos : 0 < Module.finrank F C := by
        have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne
        exact Module.finrank_pos
      omega
    · have hlt_mul : r * I.card < Module.finrank F C := Nat.lt_of_not_ge hge
      have hlt := (hC.lt_finrank_blockRestrict_of_mul_lt hI hlt_mul).1
      have h0 : Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) = 0 := by
        rw [hbot]; exact finrank_bot F _
      omega
  by_cases hge : Module.finrank F C ≤ r * I.card
  · have hfin := (isQMDS_iff_forall_finrank_blockRestrict hr hne).mp hC I hge
    rw [isQMDS_iff_forall_finrank_blockRestrict hr hCI_ne]
    intro J hJ
    rw [hfin] at hJ
    let emb : Fin I.card ↪o Fin n := I.orderEmbOfFin rfl
    let J' : Finset (Fin n) := J.map emb.toEmbedding
    have hJ'_card : J'.card = J.card := Finset.card_map _
    have hfinJ' := (isQMDS_iff_forall_finrank_blockRestrict hr hne).mp hC J'
      (by rw [hJ'_card]; exact hJ)
    let f : Fin J.card ↪o Fin n := (J.orderEmbOfFin rfl).trans emb
    have hrange_f : Set.range f = (J' : Set (Fin n)) := by
      ext x
      simp only [Set.mem_range, RelEmbedding.coe_trans, Function.comp_apply, f, J',
        Finset.coe_map, Set.mem_image, Finset.mem_coe, emb]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨J.orderEmbOfFin rfl a, Finset.orderEmbOfFin_mem J rfl a, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hyr : y ∈ Set.range (J.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hy
        obtain ⟨a, rfl⟩ := hyr
        exact ⟨a, rfl⟩
    have hf_eq : (f : Fin J.card → Fin n) = J'.orderEmbOfFin hJ'_card :=
      Finset.orderEmbOfFin_unique hJ'_card
        (fun a ↦ by rw [← Finset.mem_coe, ← hrange_f]; exact Set.mem_range_self a) f.strictMono
    let eCast : (Fin J.card → (Fin r → F)) ≃ₗ[F] (Fin J'.card → (Fin r → F)) :=
      LinearEquiv.funCongrLeft F (Fin r → F) (finCongr hJ'_card)
    have hsub_eq : (Papers.arxiv_2406_13355.blockRestrict
        (Papers.arxiv_2406_13355.blockRestrict C I) J).map eCast.toLinearMap =
        Papers.arxiv_2406_13355.blockRestrict C J' := by
      ext z
      rw [Submodule.mem_map_equiv]
      simp only [Papers.arxiv_2406_13355.blockRestrict, Submodule.mem_map]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hcz⟩
        refine ⟨c, hc, ?_⟩
        ext a b
        let a₀ : Fin J.card := finCongr hJ'_card a
        have ha := congrFun (congrFun hcz a₀) b
        have hfa := congrFun hf_eq a₀
        dsimp only [eCast, LinearEquiv.funCongrLeft, LinearEquiv.coe_mk, Equiv.arrowCongr,
          Equiv.coe_fn_mk, finCongr_symm, finCongr_apply, blockProj_apply] at ha ⊢
        change c (f a₀) b = z ((finCongr hJ'_card).symm a₀) b at ha
        have ha₀ : (finCongr hJ'_card).symm a₀ = a := Equiv.symm_apply_apply _ a
        rw [ha₀, hfa] at ha
        exact ha
      · rintro ⟨c, hc, rfl⟩
        refine ⟨blockProj I c, ⟨c, hc, rfl⟩, ?_⟩
        ext a b
        have hfa := congrFun hf_eq a
        dsimp only [eCast, LinearEquiv.funCongrLeft, LinearEquiv.coe_mk, Equiv.arrowCongr,
          Equiv.coe_fn_mk, finCongr_symm, finCongr_apply, blockProj_apply]
        change c (f a) b = c ((J'.orderIsoOfFin rfl ((finCongr hJ'_card).symm a)).1) b
        have h_eq' : (J'.orderIsoOfFin rfl ((finCongr hJ'_card).symm a)).1 =
            J'.orderEmbOfFin hJ'_card a := rfl
        rw [hf_eq, h_eq']
    rw [← LinearEquiv.finrank_map_eq eCast, hsub_eq, hfinJ', hfin]
  · have hlt_mul : r * I.card < Module.finrank F C := Nat.lt_of_not_ge hge
    obtain ⟨hlt, hle⟩ := hC.lt_finrank_blockRestrict_of_mul_lt hI hlt_mul
    have hdiv : (Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1) / r =
        I.card - 1 := by
      have hmod : Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1 =
          r * ((Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1) / r) +
            (Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1) % r :=
        (Nat.div_add_mod _ r).symm
      have hrem : (Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1) % r < r :=
        Nat.mod_lt _ hr
      have hsub_le : Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1 ≤
          r * (I.card - 1) + (r - 1) := by
        have : r * (I.card - 1) + r = r * I.card := by
          have : I.card - 1 + 1 = I.card := by omega
          conv_rhs => rw [← this, mul_add, mul_one]
        omega
      by_cases hlt_q :
          (Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1) / r < I.card - 1
      · have : r * ((Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1) / r + 1) ≤
            r * (I.card - 1) := Nat.mul_le_mul_left r (by omega)
        rw [mul_add, mul_one] at this
        omega
      · by_cases hgt_q :
            I.card - 1 < (Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1) / r
        · have : r * (I.card - 1 + 1) ≤
              r * ((Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C I) - 1) / r) :=
            Nat.mul_le_mul_left r (by omega)
          rw [mul_add, mul_one] at this
          omega
        · omega
    have hd_le := folded_singleton_bound_dist hCI_ne hr
    have hd_pos : 1 ≤ foldedMinDist (Papers.arxiv_2406_13355.blockRestrict C I) :=
      foldedMinDist_pos_iff.mpr hCI_ne
    refine ⟨hr, hCI_ne, ?_⟩
    rw [hdiv] at hd_le ⊢
    omega

/-- **Proposition 20, Item 4 (`\label{prop restricted QMDS}`)**: if `C` is QMDS and
`r * (n - |I|) < dim(C)`, then `blockShorten C I` is QMDS with
`dim(C) - r * (n - |I|) ≤ dim(C_I) < dim(C) - r * (n - |I|) + r`. -/
theorem IsQMDS.blockShorten_of_mul_lt {C : LinearArrayCode F (Fin n) (Fin r)} (hC : IsQMDS C)
    (I : Finset (Fin n)) (hI : r * (n - I.card) < Module.finrank F C) :
    IsQMDS (blockShorten C I) ∧
      Module.finrank F C - r * (n - I.card) ≤ Module.finrank F (blockShorten C I) ∧
      Module.finrank F (blockShorten C I) < Module.finrank F C - r * (n - I.card) + r := by
  rcases hC with ⟨hr, hne, hd⟩
  have hsum := finrank_blockRestrict_compl_add_finrank_blockShorten C I
  have hcompl_card : (Finset.univ \ I).card = n - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  have hcompl_le :
      Module.finrank F (Papers.arxiv_2406_13355.blockRestrict C (Finset.univ \ I)) ≤
        r * (n - I.card) := by
    rw [← hcompl_card]; exact finrank_le_mul _
  have hCI_pos : 0 < Module.finrank F (blockShorten C I) := by omega
  have hCI_ne : blockShorten C I ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank F (blockShorten C I) = 0 := by
      rw [hbot]; exact finrank_bot F _
    omega
  have hd_short_lb : foldedMinDist C ≤ foldedMinDist (blockShorten C I) :=
    foldedMinDist_le_foldedMinDist_blockShorten hCI_ne
  set q₁ := (Module.finrank F (blockShorten C I) - 1) / r
  set q₂ := (Module.finrank F C - 1) / r
  have hd_short_ub : foldedMinDist (blockShorten C I) ≤ I.card - q₁ :=
    folded_singleton_bound_dist hCI_ne hr
  have hCI_le_mul : Module.finrank F (blockShorten C I) ≤ r * I.card := finrank_le_mul _
  have hq₁_lt : q₁ < I.card := by
    have : I.card * r = r * I.card := Nat.mul_comm _ _
    rw [Nat.div_lt_iff_lt_mul hr]; omega
  have hq₂_lt : q₂ < n := by
    have := finrank_le_mul C
    have : n * r = r * n := Nat.mul_comm n r
    rw [Nat.div_lt_iff_lt_mul hr]; omega
  have hI_le_n : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hmod1 : Module.finrank F (blockShorten C I) - 1 =
      r * q₁ + (Module.finrank F (blockShorten C I) - 1) % r := (Nat.div_add_mod _ r).symm
  have hmod2 : Module.finrank F C - 1 =
      r * q₂ + (Module.finrank F C - 1) % r := (Nat.div_add_mod _ r).symm
  have hrem1 : (Module.finrank F (blockShorten C I) - 1) % r < r := Nat.mod_lt _ hr
  rw [hd] at hd_short_lb
  change n - q₂ ≤ foldedMinDist (blockShorten C I) at hd_short_lb
  simp only [q₁, q₂] at *
  have hq_le : (Module.finrank F (blockShorten C I) - 1) / r + (n - I.card) ≤
      (Module.finrank F C - 1) / r := by omega
  have hmul_le : r * ((Module.finrank F (blockShorten C I) - 1) / r + (n - I.card)) ≤
      r * ((Module.finrank F C - 1) / r) :=
    Nat.mul_le_mul_left r hq_le
  rw [mul_add] at hmul_le
  have hq_ge : (Module.finrank F C - 1) / r ≤
      (Module.finrank F (blockShorten C I) - 1) / r + (n - I.card) := by
    have hmul_ge : r * ((Module.finrank F C - 1) / r) <
        r * ((Module.finrank F (blockShorten C I) - 1) / r + (n - I.card) + 1) := by
      rw [mul_add, mul_add, mul_one]
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hmul_ge)
  have hd_eq : foldedMinDist (blockShorten C I) =
      I.card - (Module.finrank F (blockShorten C I) - 1) / r := by omega
  have hC_pos : 0 < Module.finrank F C := by
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne
    exact Module.finrank_pos
  have hupper_k :
      Module.finrank F (blockShorten C I) < Module.finrank F C - r * (n - I.card) + r := by
    omega
  exact ⟨⟨hr, hCI_ne, hd_eq⟩, by omega, hupper_k⟩

/-- **Theorem 1 (`\label{th restricted dually qmds}`)**: characterization of dually QMDS codes
via dimensions of restrictions. -/
theorem isDuallyQMDS_iff_forall_finrank_blockRestrict {C : LinearArrayCode F (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥) :
    IsDuallyQMDS C ↔
      ∀ I : Finset (Fin n),
        (Module.finrank F C ≤ r * I.card →
          Module.finrank F (blockRestrict C I) = Module.finrank F C) ∧
        (r * I.card < Module.finrank F C →
          Module.finrank F (blockRestrict C I) = r * I.card) := by
  constructor
  · intro ⟨hQMDS, hQMDS_dual⟩ I
    refine ⟨(isQMDS_iff_forall_finrank_blockRestrict hr hC).mp hQMDS I, fun hlt ↦ ?_⟩
    have hfin_dual := finrank_foldedDual C
    have hI_le_n : I.card ≤ n := by simpa using Finset.card_le_univ I
    have hsplit_rn : r * n = r * (n - I.card) + r * I.card := by
      rw [← mul_add]; congr 1; omega
    have hshort_bot : blockShorten (foldedDual C) I = ⊥ := by
      apply (isQMDS_iff_forall_blockShorten_eq_bot hr hCdual).mp hQMDS_dual I
      omega
    have hdual_rest : Module.finrank F (foldedDual (blockRestrict C I)) = 0 := by
      rw [foldedDual_blockRestrict, hshort_bot, finrank_bot]
    have hrest_sum := finrank_add_finrank_foldedDual (blockRestrict C I)
    omega
  · intro hall
    refine ⟨(isQMDS_iff_forall_finrank_blockRestrict hr hC).mpr fun I hI ↦ (hall I).1 hI, ?_⟩
    rw [isQMDS_iff_forall_blockShorten_eq_bot hr hCdual]
    intro I hI
    have hfin_dual := finrank_foldedDual C
    have hI_le_n : I.card ≤ n := by simpa using Finset.card_le_univ I
    have hsplit_rn : r * n = r * (n - I.card) + r * I.card := by
      rw [← mul_add]; congr 1; omega
    have hrest_full : Module.finrank F (blockRestrict C I) = r * I.card := by
      rcases lt_or_eq_of_le (by omega : r * I.card ≤ Module.finrank F C) with hlt | heq
      · exact (hall I).2 hlt
      · rw [(hall I).1 (le_of_eq heq.symm), heq]
    have hrest_sum := finrank_add_finrank_foldedDual (blockRestrict C I)
    rw [foldedDual_blockRestrict, hrest_full] at hrest_sum
    have h0 : Module.finrank F (blockShorten (foldedDual C) I) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0

/-- **Theorem 1 (shortening characterization, `\label{th restricted dually qmds}`)**: a nontrivial
proper folded linear code `C` is dually QMDS iff `dim(C_I) = dim(C) - r * (n - |I|)` whenever
`r * (n - |I|) ≤ dim(C)` and `dim(C_I) = 0` whenever `dim(C) < r * (n - |I|)`. -/
theorem isDuallyQMDS_iff_forall_finrank_blockShorten {C : LinearArrayCode F (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥) :
    IsDuallyQMDS C ↔
      ∀ I : Finset (Fin n),
        (r * (n - I.card) ≤ Module.finrank F C →
          Module.finrank F (blockShorten C I) = Module.finrank F C - r * (n - I.card)) ∧
        (Module.finrank F C < r * (n - I.card) →
          Module.finrank F (blockShorten C I) = 0) := by
  rw [isDuallyQMDS_iff_forall_finrank_blockRestrict hr hC hCdual]
  constructor
  · intro hall I
    let J := Finset.univ \ I
    have hJ_card : J.card = n - I.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    have hsum := finrank_blockRestrict_compl_add_finrank_blockShorten C I
    change Module.finrank F (blockRestrict C J) + Module.finrank F (blockShorten C I) =
      Module.finrank F C at hsum
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · rcases lt_or_eq_of_le hle with hlt' | heq'
      · have hr' := (hall J).2 (by rw [hJ_card]; exact hlt')
        have hr'' : Module.finrank F (blockRestrict C J) = r * (n - I.card) := by
          rw [hr', hJ_card]
        omega
      · have hr' := (hall J).1 (by rw [hJ_card]; exact le_of_eq heq'.symm)
        omega
    · have hr' := (hall J).1 (by rw [hJ_card]; exact le_of_lt hlt)
      omega
  · intro hall I
    let J := Finset.univ \ I
    have hI_le_n : I.card ≤ n := by simpa using Finset.card_le_univ I
    have hJ_card : n - J.card = I.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      omega
    have hJJ : Finset.univ \ J = I := Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)
    have hsum := finrank_blockRestrict_compl_add_finrank_blockShorten C J
    rw [hJJ] at hsum
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · rcases lt_or_eq_of_le hle with hlt' | heq'
      · have hs := (hall J).2 (by rw [hJ_card]; exact hlt')
        omega
      · have hs := (hall J).1 (by rw [hJ_card]; exact le_of_eq heq'.symm)
        rw [hJ_card] at hs
        omega
    · have hs := (hall J).1 (by rw [hJ_card]; exact le_of_lt hlt)
      rw [hJ_card] at hs
      omega

/-- **Theorem 1 (closure under restriction, `\label{th restricted dually qmds}`)**: if `C` is
dually QMDS and `blockRestrict C I` is nontrivial and proper, then `blockRestrict C I` is dually
QMDS. -/
theorem IsDuallyQMDS.blockRestrict {C : LinearArrayCode F (Fin n) (Fin r)} (hC : IsDuallyQMDS C)
    {I : Finset (Fin n)} (hCI : Papers.arxiv_2406_13355.blockRestrict C I ≠ ⊥)
    (hCI_dual : foldedDual (Papers.arxiv_2406_13355.blockRestrict C I) ≠ ⊥) :
    IsDuallyQMDS (Papers.arxiv_2406_13355.blockRestrict C I) := by
  have hI : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hCI_dual
    ext y
    simp only [Submodule.mem_bot]
    refine ⟨fun _ ↦ ?_, fun hy ↦ hy ▸ Submodule.zero_mem _⟩
    funext a
    exact Fin.elim0 (Fin.cast Finset.card_empty a)
  refine ⟨hC.1.blockRestrict hI, ?_⟩
  rw [foldedDual_blockRestrict]
  have hshort_ne : blockShorten (foldedDual C) I ≠ ⊥ := by
    rwa [← foldedDual_blockRestrict]
  have hr := hC.2.1
  have hmul : r * (n - I.card) < Module.finrank F (foldedDual C) := by
    by_contra hge
    have hle : Module.finrank F (foldedDual C) ≤ r * (n - I.card) := Nat.le_of_not_gt hge
    have hbot := (isQMDS_iff_forall_blockShorten_eq_bot hr hC.2.2.1).mp hC.2 I hle
    exact hshort_ne hbot
  exact (hC.2.blockShorten_of_mul_lt I hmul).1

/-- **Theorem 1 (closure under shortening, `\label{th restricted dually qmds}`)**: if `C` is
dually QMDS and `blockShorten C I` is nontrivial and proper, then `blockShorten C I` is dually
QMDS. -/
theorem IsDuallyQMDS.blockShorten {C : LinearArrayCode F (Fin n) (Fin r)} (hC : IsDuallyQMDS C)
    {I : Finset (Fin n)} (hCI : blockShorten C I ≠ ⊥)
    (hCI_dual : foldedDual (blockShorten C I) ≠ ⊥) :
    IsDuallyQMDS (blockShorten C I) := by
  have hdual_is : IsDuallyQMDS (foldedDual C) :=
    ⟨hC.2, by simpa only [foldedDual_foldedDual] using hC.1⟩
  have hrest_ne : Papers.arxiv_2406_13355.blockRestrict (foldedDual C) I ≠ ⊥ := by
    rwa [← foldedDual_blockShorten]
  have hrest_dual_ne :
      foldedDual (Papers.arxiv_2406_13355.blockRestrict (foldedDual C) I) ≠ ⊥ := by
    rw [foldedDual_blockRestrict, foldedDual_foldedDual]
    exact hCI
  have hdual_short := IsDuallyQMDS.blockRestrict hdual_is hrest_ne hrest_dual_ne
  rw [← foldedDual_blockShorten] at hdual_short
  exact ⟨by simpa only [foldedDual_foldedDual] using hdual_short.2, hdual_short.1⟩

end RestrictedAndShortenedQMDS

/-! ### 3. Example 21: failure of Theorem 1 for non-dually QMDS codes -/

section Example23

variable (F : Type*) [Field F]

/-- Example 21 (`\label{ex shortening not QMDS}`): for `C = example10Code F` of type `[3, 3, 4, 2]`
and `I = {2}`, `dim(C^I) = 2 ≠ 3`. -/
theorem example23_finrank_blockRestrict :
    Module.finrank F (blockRestrict (example10Code F) ({2} : Finset (Fin 3))) = 2 := by
  let I₀ : Finset (Fin 3) := {2}
  have hI₀ : I₀.card = 1 := rfl
  let eI : Fin I₀.card ≃ Fin 1 := finCongr hI₀
  let G_I : Matrix (Fin 4) (Fin 1 × Fin 3) F :=
    Matrix.of fun row p ↦ example10GenMatrix F row (2, p.2)
  have hord : (I₀.orderIsoOfFin rfl (eI.symm 0)).1 = 2 :=
    Finset.mem_singleton.mp (I₀.orderIsoOfFin rfl (eI.symm 0)).2
  let eFlat : (Fin I₀.card → (Fin 3 → F)) ≃ₗ[F] (Fin 1 × Fin 3 → F) :=
    (LinearEquiv.funCongrLeft F (Fin 3 → F) eI.symm).trans
      (arrayFlattenLinearEquiv F (Fin 1) (Fin 3))
  have hmap : (blockRestrict (example10Code F) I₀).map eFlat.toLinearMap = G_I.generatedBy := by
    ext x
    rw [Submodule.mem_map_equiv, Matrix.mem_generatedBy_iff, blockRestrict, Submodule.mem_map]
    constructor
    · rintro ⟨c, hc, hcx⟩
      have hflat : arrayFlattenLinearEquiv F (Fin 3) (Fin 3) c ∈
          (example10GenMatrix F).generatedBy := by
        rw [(isFoldedGeneratorMatrix_example10Code F).eq, mem_flattenCode,
          LinearEquiv.symm_apply_apply]
        exact hc
      obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hflat
      refine ⟨a, ?_⟩
      ext ⟨j, b⟩
      fin_cases j
      have hpa := congrFun ha (2, b)
      have hx0 : eFlat (blockProj I₀ c) (0, b) = x (0, b) := by
        rw [hcx, LinearEquiv.apply_symm_apply]
      have hlhs : eFlat (blockProj I₀ c) (0, b) = (a ᵥ* example10GenMatrix F) (2, b) := by
        simpa [eFlat, blockProj_apply, hord] using hpa.symm
      simpa [G_I, Matrix.vecMul, dotProduct] using hlhs.symm.trans hx0
    · rintro ⟨a, ha⟩
      let c : Fin 3 → (Fin 3 → F) :=
        (arrayFlattenLinearEquiv F (Fin 3) (Fin 3)).symm (a ᵥ* example10GenMatrix F)
      refine ⟨c, ?_, ?_⟩
      · rw [← mem_flattenCode, ← (isFoldedGeneratorMatrix_example10Code F).eq,
          Matrix.mem_generatedBy_iff]
        exact ⟨a, rfl⟩
      · ext j b
        have hj0 : j = eI.symm 0 := eI.injective (Subsingleton.elim _ _)
        subst hj0
        have hpa := congrFun ha (0, b)
        simpa [eFlat, c, G_I, blockProj_apply, hord, Matrix.vecMul, dotProduct] using hpa
  have hfin_eq : Module.finrank F (blockRestrict (example10Code F) I₀) = G_I.rank := by
    rw [← Matrix.finrank_generatedBy, ← hmap, LinearEquiv.finrank_map_eq]
  rw [hfin_eq, Matrix.rank_eq_finrank_span_row]
  have hspan : Submodule.span F (Set.range G_I.row) =
      Submodule.span F ({G_I.row 2, G_I.row 3} : Set (Fin 1 × Fin 3 → F)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      fin_cases r
      · have hr0 : G_I.row 0 = 0 := by
          ext ⟨j, b⟩; fin_cases j; fin_cases b <;> simp [G_I]
        change G_I.row 0 ∈ Submodule.span F {G_I.row 2, G_I.row 3}
        rw [hr0]; exact Submodule.zero_mem _
      · have hr1 : G_I.row 1 = 0 := by
          ext ⟨j, b⟩; fin_cases j; fin_cases b <;> simp [G_I]
        change G_I.row 1 ∈ Submodule.span F {G_I.row 2, G_I.row 3}
        rw [hr1]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
  rw [hspan]
  have hli2 : LinearIndependent F (fun b : Fin 2 ↦ if b = 0 then G_I.row 2 else G_I.row 3) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0 := congrFun ha (0, 0)
    have h1 := congrFun ha (0, 1)
    simp [Fin.sum_univ_two, G_I] at h0 h1
    fin_cases i <;> simp [h0, h1]
  have hrange : Set.range (fun b : Fin 2 ↦ if b = 0 then G_I.row 2 else G_I.row 3) =
      {G_I.row 2, G_I.row 3} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [← hrange, finrank_span_eq_card hli2, Fintype.card_fin]

/-- Example 21 (`\label{ex shortening not QMDS}`): for `C = example10Code F` of type `[3, 3, 4, 2]`
and `I = {0, 1}`, `dim(C_I) = 2 ≠ 1`. -/
theorem example23_finrank_blockShorten :
    Module.finrank F (blockShorten (example10Code F) ({0, 1} : Finset (Fin 3))) = 2 := by
  have hsum := finrank_blockRestrict_compl_add_finrank_blockShorten
    (example10Code F) ({0, 1} : Finset (Fin 3))
  have hcompl : (Finset.univ \ ({0, 1} : Finset (Fin 3))) = ({2} : Finset (Fin 3)) := by
    decide
  rw [hcompl, example23_finrank_blockRestrict F, finrank_example10Code F] at hsum
  omega

end Example23

end Papers.arxiv_2406_13355
