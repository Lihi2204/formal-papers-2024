module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmet I. Seven and İbrahim Ünal,
"Congruence invariants of matrix mutation", arXiv:2403.10626 (v2),
https://arxiv.org/abs/2403.10626 (DOI: https://doi.org/10.1016/j.jpaa.2025.107920).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2403.10626/README.md.
-/

public import Papers.arxiv_2403_10626.QuadraticForms
import PaperLib.LinearAlgebra.QuadraticForm.ArfClassification

/-!
# Explicit Bases and Dimensions of Modulo-2 Subspaces for Modulo-4 Normal Forms

This module analyzes the modulo-$2$ subspaces `subspaceV0Bar`, `subspaceV00Bar`, and
`subspaceV000Bar` and the associated $\mathbb{F}_2$-quadratic form `assocQuadForm` for integer
matrices in or admitting a modulo-$4$ normal form `(r, s, t, p, m)` of Seven and Ünal
(`arXiv:2403.10626v2`). We construct explicit $\mathbb{F}_2$-bases for the three subspaces,
establish exact dimension formulas, and prove the image-dichotomy characterizations of `p`.

## Main declarations

- `Papers.«arxiv-2403.10626».equivalent_assocQuadForm_of_isCongruentInt`
- `Papers.«arxiv-2403.10626».basisSubspaceV0Bar`,
  `Papers.«arxiv-2403.10626».basisSubspaceV0BarOfCongr`,
  `Papers.«arxiv-2403.10626».basisSubspaceV000Bar`,
  `Papers.«arxiv-2403.10626».basisSubspaceV000BarOfCongr`,
  `Papers.«arxiv-2403.10626».basisSubspaceV00BarOfPEqOne`,
  `Papers.«arxiv-2403.10626».basisSubspaceV00BarOfPEqOneCongr`,
  `Papers.«arxiv-2403.10626».coe_basisSubspaceV00BarOfPEqOneCongr_apply`,
  `Papers.«arxiv-2403.10626».basisSubspaceV00BarOfPEqTwo`,
  `Papers.«arxiv-2403.10626».basisSubspaceV00BarOfPEqTwoCongr`,
  `Papers.«arxiv-2403.10626».coe_basisSubspaceV00BarOfPEqTwoCongr_apply`
- `Papers.«arxiv-2403.10626».subspaceV0Bar_eq_subspaceV00Bar_of_p_eq_zero`,
  `Papers.«arxiv-2403.10626».finrank_subspaceV0Bar_of_hasNormalFormMod4`,
  `Papers.«arxiv-2403.10626».finrank_subspaceV000Bar_of_hasNormalFormMod4`,
  `Papers.«arxiv-2403.10626».finrank_subspaceV00Bar_of_hasNormalFormMod4`,
  `Papers.«arxiv-2403.10626».assocQuadForm_eq_zero_on_subspaceV0Bar_iff`,
  `Papers.«arxiv-2403.10626».assocQuadForm_image_subspaceV0Bar_eq_singleton_zero_iff`,
  `Papers.«arxiv-2403.10626».assocQuadForm_image_subspaceV0Bar_eq_univ_iff`

## Source correspondence

- `lem:q-congruence`, `lem:q-V0`: Lemmas 2.6 and 2.7 (parts (i)–(iii) and (vi)) of
  `arXiv:2403.10626v2`.
-/

public section

open Matrix

namespace Papers.arxiv_2403_10626

/-! ### 1. Congruence Invariance of Associated Quadratic Forms and Subspaces -/

section CongruenceInvariance

/-- Two even-diagonal symmetric integer matrices that are unimodularly congruent over `ℤ` have
equivalent associated quadratic forms over `ZMod 2`. -/
theorem equivalent_assocQuadForm_of_isCongruentInt {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') (hcong : IsCongruentInt A A') :
    (assocQuadForm A hA).Equivalent (assocQuadForm A' hA') :=
  hcong.isMod4Congruent.equivalent_assocQuadForm hA hA'

/-- `ZMod 2`-linear automorphism `u ↦ mod2Map P *ᵥ u` induced by a unimodular integer matrix `P`. -/
noncomputable def mod2MulVecEquiv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toLinearMap := Matrix.mulVecLin (mod2Map P)
  invFun u := mod2Map P⁻¹ *ᵥ u
  left_inv u := by
    change mod2Map P⁻¹ *ᵥ (mod2Map P *ᵥ u) = u
    rw [Matrix.mulVec_mulVec, ← mod2Map_mul, hP.inv_mul, mod2Map_one, Matrix.one_mulVec]
  right_inv u := by
    change mod2Map P *ᵥ (mod2Map P⁻¹ *ᵥ u) = u
    rw [Matrix.mulVec_mulVec, ← mod2Map_mul, hP.mul_inv, mod2Map_one, Matrix.one_mulVec]

@[simp, grind =]
theorem mod2MulVecEquiv_apply {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P)
    (u : Fin n → ZMod 2) : mod2MulVecEquiv hP u = mod2Map P *ᵥ u := by rfl

@[simp, grind =]
theorem mod2MulVecEquiv_symm_apply {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P)
    (u : Fin n → ZMod 2) : (mod2MulVecEquiv hP).symm u = mod2Map P⁻¹ *ᵥ u := by rfl

private noncomputable def submoduleEquivOfMod2MulVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsUnimodular P) {S T : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hiff : ∀ u : Fin n → ZMod 2, u ∈ S ↔ mod2Map P *ᵥ u ∈ T) : S ≃ₗ[ZMod 2] T where
  toFun u := ⟨mod2Map P *ᵥ u.1, (hiff u.1).mp u.2⟩
  map_add' x y := Subtype.ext (Matrix.mulVec_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (Matrix.mulVec_smul _ c x.1)
  invFun u := ⟨mod2Map P⁻¹ *ᵥ u.1, (hiff _).mpr (by
    simpa only [← mod2MulVecEquiv_apply hP, ← mod2MulVecEquiv_symm_apply hP,
      LinearEquiv.apply_symm_apply] using u.2)⟩
  left_inv u := Subtype.ext ((mod2MulVecEquiv hP).left_inv u.1)
  right_inv u := Subtype.ext ((mod2MulVecEquiv hP).right_inv u.1)

/-- Membership in `subspaceV0Bar (Pᵀ * A * P)` under unimodular congruence. -/
theorem mem_subspaceV0Bar_congr_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) {u : Fin n → ZMod 2} :
    u ∈ subspaceV0Bar (Pᵀ * A * P) ↔ mod2Map P *ᵥ u ∈ subspaceV0Bar A := by
  rw [mem_subspaceV0Bar_iff_mod2Bilin, mem_subspaceV0Bar_iff_mod2Bilin]
  constructor
  · intro hu w
    have hw : mod2Map P *ᵥ (mod2Map P⁻¹ *ᵥ w) = w := (mod2MulVecEquiv hP).apply_symm_apply w
    rw [← hw, ← mod2Bilin_congr]
    exact hu _
  · intro hu w
    rw [mod2Bilin_congr]
    exact hu _

/-- Membership in `subspaceV000Bar (Pᵀ * A * P)` under unimodular congruence. -/
theorem mem_subspaceV000Bar_congr_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) {u : Fin n → ZMod 2} :
    u ∈ subspaceV000Bar (Pᵀ * A * P) ↔ mod2Map P *ᵥ u ∈ subspaceV000Bar A := by
  rw [mem_subspaceV000Bar_iff, mem_subspaceV000Bar_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨P *ᵥ v, (mem_submoduleV000_congr_iff hP).mp hv, mod2Proj_mulVec P v⟩
  · rintro ⟨v, hv, hvu⟩
    refine ⟨P⁻¹ *ᵥ v, ?_, ?_⟩
    · rw [mem_submoduleV000_congr_iff hP, Matrix.mulVec_mulVec, hP.mul_inv, Matrix.one_mulVec]
      exact hv
    · rw [mod2Proj_mulVec, hvu]
      exact (mod2MulVecEquiv hP).left_inv u

/-- Membership in `subspaceV00Bar (Pᵀ * A * P)` under unimodular congruence. -/
theorem mem_subspaceV00Bar_congr_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P)
    {u : Fin n → ZMod 2} :
    u ∈ subspaceV00Bar (Pᵀ * A * P) (hA.congr P) ↔ mod2Map P *ᵥ u ∈ subspaceV00Bar A hA := by
  rw [mem_subspaceV00Bar_iff (hA.congr P), mem_subspaceV00Bar_iff hA,
    mem_subspaceV0Bar_congr_iff A hP, assocQuadForm_congr hA P u]

/-- Linear equivalence `subspaceV0Bar (Pᵀ * A * P) ≃ₗ[ZMod 2] subspaceV0Bar A` induced by a
unimodular integer matrix `P`. -/
noncomputable def subspaceV0BarCongrEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    subspaceV0Bar (Pᵀ * A * P) ≃ₗ[ZMod 2] subspaceV0Bar A :=
  submoduleEquivOfMod2MulVec hP fun _ ↦ mem_subspaceV0Bar_congr_iff A hP

/-- Linear equivalence `subspaceV000Bar (Pᵀ * A * P) ≃ₗ[ZMod 2] subspaceV000Bar A` induced by a
unimodular integer matrix `P`. -/
noncomputable def subspaceV000BarCongrEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    subspaceV000Bar (Pᵀ * A * P) ≃ₗ[ZMod 2] subspaceV000Bar A :=
  submoduleEquivOfMod2MulVec hP fun _ ↦ mem_subspaceV000Bar_congr_iff A hP

/-- Linear equivalence `subspaceV00Bar (Pᵀ * A * P) ≃ₗ[ZMod 2] subspaceV00Bar A` induced by a
unimodular integer matrix `P`. -/
noncomputable def subspaceV00BarCongrEquiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    subspaceV00Bar (Pᵀ * A * P) (hA.congr P) ≃ₗ[ZMod 2] subspaceV00Bar A hA :=
  submoduleEquivOfMod2MulVec hP fun _ ↦ mem_subspaceV00Bar_congr_iff hA hP

@[simp, grind =]
theorem coe_subspaceV0BarCongrEquiv_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) (u : subspaceV0Bar (Pᵀ * A * P)) :
    (subspaceV0BarCongrEquiv A hP u : Fin n → ZMod 2) = mod2Map P *ᵥ u.1 := by rfl

@[simp, grind =]
theorem coe_subspaceV0BarCongrEquiv_symm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) (u : subspaceV0Bar A) :
    ((subspaceV0BarCongrEquiv A hP).symm u : Fin n → ZMod 2) = mod2Map P⁻¹ *ᵥ u.1 := by rfl

@[simp, grind =]
theorem coe_subspaceV000BarCongrEquiv_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) (u : subspaceV000Bar (Pᵀ * A * P)) :
    (subspaceV000BarCongrEquiv A hP u : Fin n → ZMod 2) = mod2Map P *ᵥ u.1 := by rfl

@[simp, grind =]
theorem coe_subspaceV000BarCongrEquiv_symm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) (u : subspaceV000Bar A) :
    ((subspaceV000BarCongrEquiv A hP).symm u : Fin n → ZMod 2) = mod2Map P⁻¹ *ᵥ u.1 := by rfl

@[simp, grind =]
theorem coe_subspaceV00BarCongrEquiv_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P)
    (u : subspaceV00Bar (Pᵀ * A * P) (hA.congr P)) :
    (subspaceV00BarCongrEquiv hA hP u : Fin n → ZMod 2) = mod2Map P *ᵥ u.1 := by rfl

@[simp, grind =]
theorem coe_subspaceV00BarCongrEquiv_symm_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P)
    (u : subspaceV00Bar A hA) :
    ((subspaceV00BarCongrEquiv hA hP).symm u : Fin n → ZMod 2) = mod2Map P⁻¹ *ᵥ u.1 := by rfl

end CongruenceInvariance

/-! ### 2. Block-Diagonal Decomposition of Subspaces and Quadratic Forms -/

section BlockDecomp

private theorem intBilin_diagJoin {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ)
    (v w : Fin (m₁ + m₂) → ℤ) :
    intBilin (diagJoin M₁ M₂) v w =
      intBilin M₁ (v ∘ Fin.castAdd m₂) (w ∘ Fin.castAdd m₂) +
        intBilin M₂ (v ∘ Fin.natAdd m₁) (w ∘ Fin.natAdd m₁) := by
  simp only [intBilin_apply_sum, Function.comp_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hL : ∀ i : Fin m₁, ∑ j : Fin (m₁ + m₂),
      v (finSumFinEquiv (.inl i)) * diagJoin M₁ M₂ (finSumFinEquiv (.inl i)) j * w j =
      ∑ j : Fin m₁, v (Fin.castAdd m₂ i) * M₁ i j * w (Fin.castAdd m₂ j) := fun i ↦ by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hR : ∀ i : Fin m₂, ∑ j : Fin (m₁ + m₂),
      v (finSumFinEquiv (.inr i)) * diagJoin M₁ M₂ (finSumFinEquiv (.inr i)) j * w j =
      ∑ j : Fin m₂, v (Fin.natAdd m₁ i) * M₂ i j * w (Fin.natAdd m₁ j) := fun i ↦ by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  simp_rw [hL, hR]

private theorem mod2Bilin_diagJoin {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ)
    (u w : Fin (m₁ + m₂) → ZMod 2) :
    mod2Bilin (diagJoin M₁ M₂) u w =
      mod2Bilin M₁ (u ∘ Fin.castAdd m₂) (w ∘ Fin.castAdd m₂) +
        mod2Bilin M₂ (u ∘ Fin.natAdd m₁) (w ∘ Fin.natAdd m₁) := by
  obtain ⟨v, rfl⟩ := mod2Proj_surjective (m₁ + m₂) u
  obtain ⟨z, rfl⟩ := mod2Proj_surjective (m₁ + m₂) w
  have hc : ∀ x : Fin (m₁ + m₂) → ℤ,
      mod2Proj (m₁ + m₂) x ∘ Fin.castAdd m₂ = mod2Proj m₁ (x ∘ Fin.castAdd m₂) := fun _ ↦ rfl
  have hn : ∀ x : Fin (m₁ + m₂) → ℤ,
      mod2Proj (m₁ + m₂) x ∘ Fin.natAdd m₁ = mod2Proj m₂ (x ∘ Fin.natAdd m₁) := fun _ ↦ rfl
  rw [mod2Bilin_mod2Proj, hc, hc, hn, hn, mod2Bilin_mod2Proj, mod2Bilin_mod2Proj,
    intBilin_diagJoin, Int.cast_add]

private def joinVec {m₁ m₂ : ℕ} {α : Type*} (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) :
    Fin (m₁ + m₂) → α := Sum.elim v₁ v₂ ∘ finSumFinEquiv.symm

private theorem joinVec_castAdd {m₁ m₂ : ℕ} {α : Type*} (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) :
    joinVec v₁ v₂ ∘ Fin.castAdd m₂ = v₁ := funext fun i ↦ by
  simp [joinVec, ← finSumFinEquiv_apply_left]

private theorem joinVec_natAdd {m₁ m₂ : ℕ} {α : Type*} (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) :
    joinVec v₁ v₂ ∘ Fin.natAdd m₁ = v₂ := funext fun i ↦ by
  simp [joinVec, ← finSumFinEquiv_apply_right]

private theorem mem_subspaceV0Bar_diagJoin_iff {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ)
    (u : Fin (m₁ + m₂) → ZMod 2) :
    u ∈ subspaceV0Bar (diagJoin M₁ M₂) ↔
      u ∘ Fin.castAdd m₂ ∈ subspaceV0Bar M₁ ∧ u ∘ Fin.natAdd m₁ ∈ subspaceV0Bar M₂ := by
  rw [mem_subspaceV0Bar_iff_mod2Bilin, mem_subspaceV0Bar_iff_mod2Bilin,
    mem_subspaceV0Bar_iff_mod2Bilin]
  refine ⟨fun hu ↦ ⟨fun w₁ ↦ ?_, fun w₂ ↦ ?_⟩, fun ⟨hu₁, hu₂⟩ w ↦ by
    rw [mod2Bilin_diagJoin, hu₁ _, hu₂ _, add_zero]⟩
  · have h := hu (joinVec w₁ 0)
    rwa [mod2Bilin_diagJoin, joinVec_castAdd, joinVec_natAdd, map_zero, add_zero] at h
  · have h := hu (joinVec 0 w₂)
    rwa [mod2Bilin_diagJoin, joinVec_castAdd, joinVec_natAdd, map_zero, zero_add] at h

private theorem mem_submoduleV000_diagJoin_iff {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ)
    (v : Fin (m₁ + m₂) → ℤ) :
    v ∈ submoduleV000 (diagJoin M₁ M₂) ↔
      v ∘ Fin.castAdd m₂ ∈ submoduleV000 M₁ ∧ v ∘ Fin.natAdd m₁ ∈ submoduleV000 M₂ := by
  rw [mem_submoduleV000_iff, mem_submoduleV000_iff, mem_submoduleV000_iff]
  refine ⟨fun hv ↦ ⟨fun w₁ ↦ ?_, fun w₂ ↦ ?_⟩, fun ⟨hv₁, hv₂⟩ w ↦ by
    rw [intBilin_diagJoin, Int.cast_add, hv₁ _, hv₂ _, add_zero]⟩
  · have h := hv (joinVec w₁ 0)
    rwa [intBilin_diagJoin, joinVec_castAdd, joinVec_natAdd, map_zero, add_zero] at h
  · have h := hv (joinVec 0 w₂)
    rwa [intBilin_diagJoin, joinVec_castAdd, joinVec_natAdd, map_zero, zero_add] at h

private theorem mem_subspaceV000Bar_diagJoin_iff {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ)
    (u : Fin (m₁ + m₂) → ZMod 2) :
    u ∈ subspaceV000Bar (diagJoin M₁ M₂) ↔
      u ∘ Fin.castAdd m₂ ∈ subspaceV000Bar M₁ ∧ u ∘ Fin.natAdd m₁ ∈ subspaceV000Bar M₂ := by
  rw [mem_subspaceV000Bar_iff, mem_subspaceV000Bar_iff, mem_subspaceV000Bar_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_submoduleV000_diagJoin_iff] at hv
    exact ⟨⟨v ∘ Fin.castAdd m₂, hv.1, rfl⟩, ⟨v ∘ Fin.natAdd m₁, hv.2, rfl⟩⟩
  · rintro ⟨⟨v₁, hv₁, hv₁u⟩, ⟨v₂, hv₂, hv₂u⟩⟩
    refine ⟨joinVec v₁ v₂, (mem_submoduleV000_diagJoin_iff M₁ M₂ _).mpr ?_, ?_⟩
    · rw [joinVec_castAdd, joinVec_natAdd]
      exact ⟨hv₁, hv₂⟩
    · ext i
      rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
      cases s with
      | inl i₁ => simpa [joinVec, finSumFinEquiv_apply_left] using congr_fun hv₁u i₁
      | inr i₂ => simpa [joinVec, finSumFinEquiv_apply_right] using congr_fun hv₂u i₂

private theorem assocQuadForm_diagJoin {m₁ m₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin m₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin m₂) ℤ}
    (h₁ : IsEvenDiagSymm M₁) (h₂ : IsEvenDiagSymm M₂)
    (h : IsEvenDiagSymm (diagJoin M₁ M₂)) (u : Fin (m₁ + m₂) → ZMod 2) :
    assocQuadForm (diagJoin M₁ M₂) h u =
      assocQuadForm M₁ h₁ (u ∘ Fin.castAdd m₂) +
        assocQuadForm M₂ h₂ (u ∘ Fin.natAdd m₁) := by
  obtain ⟨v, rfl⟩ := mod2Proj_surjective (m₁ + m₂) u
  have hc : mod2Proj (m₁ + m₂) v ∘ Fin.castAdd m₂ = mod2Proj m₁ (v ∘ Fin.castAdd m₂) := rfl
  have hn : mod2Proj (m₁ + m₂) v ∘ Fin.natAdd m₁ = mod2Proj m₂ (v ∘ Fin.natAdd m₁) := rfl
  rw [assocQuadForm_mod2Proj h v, hc, hn,
    assocQuadForm_mod2Proj h₁, assocQuadForm_mod2Proj h₂, intBilin_diagJoin]
  rcases even_intBilin_self h₁ (v ∘ Fin.castAdd m₂) with ⟨k₁, hk₁⟩
  rcases even_intBilin_self h₂ (v ∘ Fin.natAdd m₁) with ⟨k₂, hk₂⟩
  have hd₁ : intBilin M₁ (v ∘ Fin.castAdd m₂) (v ∘ Fin.castAdd m₂) / 2 = k₁ := by omega
  have hd₂ : intBilin M₂ (v ∘ Fin.natAdd m₁) (v ∘ Fin.natAdd m₁) / 2 = k₂ := by omega
  have hd₁₂ : (intBilin M₁ (v ∘ Fin.castAdd m₂) (v ∘ Fin.castAdd m₂) +
      intBilin M₂ (v ∘ Fin.natAdd m₁) (v ∘ Fin.natAdd m₁)) / 2 = k₁ + k₂ := by omega
  rw [hd₁, hd₂, hd₁₂, Int.cast_add]

private theorem subspaceV0Bar_block212Int : subspaceV0Bar block212Int = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [mem_subspaceV0Bar_iff_mod2Bilin] at hu
  simp only [mod2Bilin_apply] at hu
  have h : ∀ u : Fin 2 → ZMod 2,
      (∀ w : Fin 2 → ZMod 2, u ⬝ᵥ mod2Map block212Int *ᵥ w = 0) → u = 0 := by decide
  exact h u hu

private theorem subspaceV0Bar_block010Int : subspaceV0Bar block010Int = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [mem_subspaceV0Bar_iff_mod2Bilin] at hu
  simp only [mod2Bilin_apply] at hu
  have h : ∀ u : Fin 2 → ZMod 2,
      (∀ w : Fin 2 → ZMod 2, u ⬝ᵥ mod2Map block010Int *ᵥ w = 0) → u = 0 := by decide
  exact h u hu

private theorem zero_of_comp_castAdd_natAdd {m₁ m₂ : ℕ} {α : Type*} [Zero α]
    {u : Fin (m₁ + m₂) → α} (h₁ : u ∘ Fin.castAdd m₂ = 0) (h₂ : u ∘ Fin.natAdd m₁ = 0) :
    u = 0 := by
  ext i
  rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
  cases s with
  | inl i₁ => exact congr_fun h₁ i₁
  | inr i₂ => exact congr_fun h₂ i₂

private theorem subspaceV0Bar_block020Int : subspaceV0Bar block020Int = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [mem_subspaceV0Bar_iff_mod2Bilin]
  intro w
  rw [mod2Bilin_apply]
  have h : ∀ a b : Fin 2 → ZMod 2, a ⬝ᵥ mod2Map block020Int *ᵥ b = 0 := by decide
  exact h u w

private theorem subspaceV000Bar_block020Int : subspaceV000Bar block020Int = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨v, hv, rfl⟩
  have hv' := mem_submoduleV000_iff.mp hv
  have hv1 : ((2 * v 1 : ℤ) : ZMod 4) = 0 := by
    have h := hv' ![1, 0]; rw [intBilin_apply_sum] at h
    simpa [Fin.sum_univ_two, mul_comm] using h
  have hv0 : ((2 * v 0 : ℤ) : ZMod 4) = 0 := by
    have h := hv' ![0, 1]; rw [intBilin_apply_sum] at h
    simpa [Fin.sum_univ_two, mul_comm] using h
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hv0 with ⟨k₀, hk₀⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hv1 with ⟨k₁, hk₁⟩
  ext i; fin_cases i
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0) 2).mpr ⟨k₀, by omega⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v 1) 2).mpr ⟨k₁, by omega⟩

private theorem subspaceV0Bar_repeatBlock2_eq_bot (k : ℕ) {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : subspaceV0Bar B = ⊥) : subspaceV0Bar (repeatBlock2 k B) = ⊥ := by
  induction k with
  | zero => rw [eq_bot_iff]; intro u _; ext i; exact i.elim0
  | succ k ih =>
    rw [eq_bot_iff]; intro u hu
    rw [repeatBlock2_succ, mem_subspaceV0Bar_diagJoin_iff, ih, hB] at hu
    exact zero_of_comp_castAdd_natAdd hu.1 hu.2

private theorem subspaceV0Bar_repeatBlock2_eq_top (k : ℕ) {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : subspaceV0Bar B = ⊤) : subspaceV0Bar (repeatBlock2 k B) = ⊤ := by
  induction k with
  | zero => rw [eq_top_iff]; intro u _; rw [mem_subspaceV0Bar_iff_mod2Bilin]; intro w; simp
  | succ k ih =>
    rw [eq_top_iff]; intro u _
    rw [repeatBlock2_succ, mem_subspaceV0Bar_diagJoin_iff, ih, hB]; exact ⟨trivial, trivial⟩

private theorem subspaceV000Bar_repeatBlock2_eq_bot (k : ℕ) {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : subspaceV000Bar B = ⊥) : subspaceV000Bar (repeatBlock2 k B) = ⊥ := by
  induction k with
  | zero => rw [eq_bot_iff]; intro u _; ext i; exact i.elim0
  | succ k ih =>
    rw [eq_bot_iff]; intro u hu
    rw [repeatBlock2_succ, mem_subspaceV000Bar_diagJoin_iff, ih, hB] at hu
    exact zero_of_comp_castAdd_natAdd hu.1 hu.2

private theorem subspaceV0Bar_repeatBlock1_two (p : ℕ) : subspaceV0Bar (repeatBlock1 p 2) = ⊤ := by
  rw [eq_top_iff]; intro u _; rw [mem_subspaceV0Bar_iff_mod2Bilin]; intro w
  have hm : mod2Map (repeatBlock1 p 2) = 0 := by
    ext i j; simp only [mod2Map_apply, repeatBlock1_apply, Matrix.zero_apply]; split_ifs <;> decide
  rw [mod2Bilin_apply, hm, Matrix.zero_mulVec, dotProduct_zero]

private theorem subspaceV000Bar_repeatBlock1_two (p : ℕ) :
    subspaceV000Bar (repeatBlock1 p 2) = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨v, hv, rfl⟩
  have hv' := mem_submoduleV000_iff.mp hv
  ext i
  have hvi : ((2 * v i : ℤ) : ZMod 4) = 0 := by
    simpa [intBilin_apply, repeatBlock1_def, Matrix.mulVec_diagonal, dotProduct_single,
      mul_comm] using hv' (Pi.single i 1)
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hvi with ⟨k, hk⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).mpr ⟨k, by omega⟩

private theorem subspaceV0Bar_repeatBlock1_zero (m : ℕ) : subspaceV0Bar (repeatBlock1 m 0) = ⊤ := by
  rw [eq_top_iff]; intro u _; rw [mem_subspaceV0Bar_iff_mod2Bilin]; intro w
  simp [mod2Bilin_apply, repeatBlock1_def]

private theorem subspaceV000Bar_repeatBlock1_zero (m : ℕ) :
    subspaceV000Bar (repeatBlock1 m 0) = ⊤ := by
  rw [eq_top_iff]; intro u _
  obtain ⟨v, rfl⟩ := mod2Proj_surjective m u
  exact ⟨v, mem_submoduleV000_iff.mpr fun w ↦ by simp [intBilin_apply, repeatBlock1_def], rfl⟩

private theorem assocQuadForm_repeatBlock2_block020Int (t : ℕ)
    (h : IsEvenDiagSymm (repeatBlock2 t block020Int)) (u : Fin (2 * t) → ZMod 2) :
    assocQuadForm (repeatBlock2 t block020Int) h u = 0 := by
  induction t with
  | zero => simp [assocQuadForm_apply]
  | succ t ih =>
    have hb : ∀ x : Fin 2 → ZMod 2, assocQuadForm block020Int isEvenDiagSymm_block020Int x = 0 :=
      by decide
    exact (assocQuadForm_diagJoin (isEvenDiagSymm_repeatBlock2 t isEvenDiagSymm_block020Int)
      isEvenDiagSymm_block020Int h u).trans (by rw [ih, hb, add_zero])

private theorem assocQuadForm_repeatBlock1_zero (m : ℕ)
    (h : IsEvenDiagSymm (repeatBlock1 m 0)) (u : Fin m → ZMod 2) :
    assocQuadForm (repeatBlock1 m 0) h u = 0 := by
  simp [assocQuadForm_apply]

private theorem assocQuadForm_repeatBlock1_two (p : ℕ)
    (h : IsEvenDiagSymm (repeatBlock1 p 2)) (u : Fin p → ZMod 2) :
    assocQuadForm (repeatBlock1 p 2) h u = ∑ j : Fin p, u j := by
  rw [assocQuadForm_apply]
  have hupper : ∑ i : Fin p, ∑ j ∈ Finset.Ioi i,
      ((repeatBlock1 p (2 : ℤ) i j : ℤ) : ZMod 2) * (u i * u j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      simp [ne_of_lt (Finset.mem_Ioi.mp hj)]
  rw [hupper, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : ∀ x : ZMod 2, x ^ 2 = x := by decide
  simp [hsq]

private theorem comp_castAdd_eq_zero_iff {m₁ m₂ : ℕ} {α : Type*} [Zero α]
    (u : Fin (m₁ + m₂) → α) :
    u ∘ Fin.castAdd m₂ = 0 ↔ ∀ i : Fin (m₁ + m₂), i.val < m₁ → u i = 0 := by
  constructor
  · intro h i hi
    have hi_eq : i = Fin.castAdd m₂ ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hi_eq]
    exact congr_fun h ⟨i.val, hi⟩
  · intro h
    ext j
    exact h (Fin.castAdd m₂ j) j.isLt

/-- Coordinate characterization of `subspaceV0Bar` on `mod4NormalFormInt r s t p m`. -/
theorem mem_subspaceV0Bar_mod4NormalFormInt {r s t p m : ℕ}
    (u : Fin (2 * r + 2 * s + 2 * t + p + m) → ZMod 2) :
    u ∈ subspaceV0Bar (mod4NormalFormInt r s t p m) ↔
      ∀ i : Fin (2 * r + 2 * s + 2 * t + p + m), i.val < 2 * r + 2 * s → u i = 0 := by
  rw [mod4NormalFormInt_def, mem_subspaceV0Bar_diagJoin_iff,
    subspaceV0Bar_repeatBlock1_zero, mem_subspaceV0Bar_diagJoin_iff,
    subspaceV0Bar_repeatBlock1_two, mem_subspaceV0Bar_diagJoin_iff,
    subspaceV0Bar_repeatBlock2_eq_top t subspaceV0Bar_block020Int,
    mem_subspaceV0Bar_diagJoin_iff,
    subspaceV0Bar_repeatBlock2_eq_bot r subspaceV0Bar_block212Int,
    subspaceV0Bar_repeatBlock2_eq_bot s subspaceV0Bar_block010Int]
  simp only [Submodule.mem_top, Submodule.mem_bot, and_true]
  set w := ((u ∘ Fin.castAdd m) ∘ Fin.castAdd p) ∘ Fin.castAdd (2 * t)
  have hw : w = 0 ↔ w ∘ Fin.castAdd (2 * s) = 0 ∧ w ∘ Fin.natAdd (2 * r) = 0 :=
    ⟨fun h ↦ by simp [h], fun ⟨h₁, h₂⟩ ↦ zero_of_comp_castAdd_natAdd h₁ h₂⟩
  rw [← hw]; dsimp only [w]
  exact ⟨fun h i hi ↦ by simpa [Function.comp_apply] using congr_fun h ⟨i.val, hi⟩,
    fun h ↦ funext fun j ↦ h ⟨j.val, by omega⟩ j.isLt⟩

/-- Coordinate characterization of `subspaceV000Bar` on `mod4NormalFormInt r s t p m`. -/
theorem mem_subspaceV000Bar_mod4NormalFormInt {r s t p m : ℕ}
    (u : Fin (2 * r + 2 * s + 2 * t + p + m) → ZMod 2) :
    u ∈ subspaceV000Bar (mod4NormalFormInt r s t p m) ↔
      ∀ i : Fin (2 * r + 2 * s + 2 * t + p + m),
        i.val < 2 * r + 2 * s + 2 * t + p → u i = 0 := by
  rw [mod4NormalFormInt_def, mem_subspaceV000Bar_diagJoin_iff,
    subspaceV000Bar_repeatBlock1_zero, mem_subspaceV000Bar_diagJoin_iff,
    subspaceV000Bar_repeatBlock1_two, mem_subspaceV000Bar_diagJoin_iff,
    subspaceV000Bar_repeatBlock2_eq_bot t subspaceV000Bar_block020Int,
    mem_subspaceV000Bar_diagJoin_iff,
    subspaceV000Bar_repeatBlock2_eq_bot r (eq_bot_iff.mpr
      ((subspaceV000Bar_le_subspaceV0Bar block212Int).trans subspaceV0Bar_block212Int.le)),
    subspaceV000Bar_repeatBlock2_eq_bot s (eq_bot_iff.mpr
      ((subspaceV000Bar_le_subspaceV0Bar block010Int).trans subspaceV0Bar_block010Int.le))]
  simp only [Submodule.mem_top, Submodule.mem_bot, and_true]
  rw [← comp_castAdd_eq_zero_iff u]
  refine ⟨fun ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ ↦
    zero_of_comp_castAdd_natAdd
      (zero_of_comp_castAdd_natAdd (zero_of_comp_castAdd_natAdd h₁ h₂) h₃) h₄,
    fun hv ↦ by simp [hv]⟩

/-- Coordinate characterization of `subspaceV0Bar A` when `IsNormalFormMod4 A r s t p m`. -/
theorem mem_subspaceV0Bar_of_isNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) (u : Fin n → ZMod 2) :
    u ∈ subspaceV0Bar A ↔ ∀ i : Fin n, i.val < 2 * r + 2 * s → u i = 0 := by
  obtain ⟨hn, hmap⟩ := hNF
  subst hn
  have hmap' : mod4Map A = mod4Map (mod4NormalFormInt r s t p m) := by
    simpa [mod4NormalForm_def] using hmap
  rw [subspaceV0Bar_eq_of_mod4Map_eq hmap', mem_subspaceV0Bar_mod4NormalFormInt]

/-- Coordinate characterization of `subspaceV000Bar A` when `IsNormalFormMod4 A r s t p m`. -/
theorem mem_subspaceV000Bar_of_isNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) (u : Fin n → ZMod 2) :
    u ∈ subspaceV000Bar A ↔ ∀ i : Fin n, i.val < 2 * r + 2 * s + 2 * t + p → u i = 0 := by
  obtain ⟨hn, hmap⟩ := hNF
  subst hn
  have hmap' : mod4Map A = mod4Map (mod4NormalFormInt r s t p m) := by
    simpa [mod4NormalForm_def] using hmap
  rw [subspaceV000Bar_eq_of_mod4Map_eq hmap', mem_subspaceV000Bar_mod4NormalFormInt]

/-- Linear formula for `assocQuadForm A hA` on `subspaceV0Bar A` when
`IsNormalFormMod4 A r s t p m`. -/
theorem assocQuadForm_apply_of_mem_subspaceV0Bar {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m)
    {u : Fin n → ZMod 2} (hu : u ∈ subspaceV0Bar A) :
    assocQuadForm A hA u =
      ∑ j : Fin p, u ⟨2 * r + 2 * s + 2 * t + j.val, by have := hNF.size_eq; omega⟩ := by
  have hsz := hNF.size_eq
  have hrhs : (∑ j : Fin p, u ⟨2 * r + 2 * s + 2 * t + j.val, by have := hNF.size_eq; omega⟩) =
      ∑ j : Fin p, u ⟨2 * r + 2 * s + 2 * t + j.val, by omega⟩ := rfl
  rw [hrhs]
  obtain ⟨hn, hmap⟩ := hNF
  subst hn
  have hmap' : mod4Map A = mod4Map (mod4NormalFormInt r s t p m) := by
    simpa [mod4NormalForm_def] using hmap
  have hA₀ := isEvenDiagSymm_mod4NormalFormInt r s t p m
  rw [assocQuadForm_eq_of_mod4Map_eq hA hA₀ hmap']
  have hu₀ : u ∈ subspaceV0Bar (mod4NormalFormInt r s t p m) := by
    rwa [← subspaceV0Bar_eq_of_mod4Map_eq hmap']
  have hzero : (((u ∘ Fin.castAdd m) ∘ Fin.castAdd p) ∘ Fin.castAdd (2 * t)) = 0 := by
    ext i
    exact (mem_subspaceV0Bar_mod4NormalFormInt u).mp hu₀ ⟨i.val, by omega⟩ i.isLt
  have hL₁ := (isEvenDiagSymm_repeatBlock2 r isEvenDiagSymm_block212Int).diagJoin
    (isEvenDiagSymm_repeatBlock2 s isEvenDiagSymm_block010Int)
  have hL₂ := hL₁.diagJoin (isEvenDiagSymm_repeatBlock2 t isEvenDiagSymm_block020Int)
  have hL₃ := hL₂.diagJoin (isEvenDiagSymm_repeatBlock1 p even_two)
  refine (assocQuadForm_diagJoin hL₃ (isEvenDiagSymm_repeatBlock1 m Even.zero) hA₀ u).trans ?_
  rw [assocQuadForm_repeatBlock1_zero, add_zero]
  refine (assocQuadForm_diagJoin hL₂ (isEvenDiagSymm_repeatBlock1 p even_two) hL₃ _).trans ?_
  rw [assocQuadForm_diagJoin hL₁ (isEvenDiagSymm_repeatBlock2 t isEvenDiagSymm_block020Int) hL₂,
    hzero, map_zero, zero_add, assocQuadForm_repeatBlock2_block020Int, zero_add,
    assocQuadForm_repeatBlock1_two]
  rfl

end BlockDecomp

/-! ### 3. Explicit Bases and Dimension Formulas for Modulo-2 Subspaces -/

section SubspaceBases

private theorem single_eq_zero_of_val_ne {n : ℕ} {i j : Fin n} (h : i.val ≠ j.val) :
    (Pi.single i 1 : Fin n → ZMod 2) j = 0 := by
  rw [Pi.single_eq_of_ne]; exact fun heq ↦ h (congr_arg Fin.val heq).symm

private theorem single_eq_one_of_val_eq {n : ℕ} {i j : Fin n} (h : i.val = j.val) :
    (Pi.single i 1 : Fin n → ZMod 2) j = 1 := by
  rw [Fin.ext h, Pi.single_eq_same]

private theorem tailFamily_linearIndependent {n k d : ℕ} (hkd : k + d = n)
    {S : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hmem : ∀ l : Fin d, Pi.single ⟨k + l.val, by omega⟩ 1 ∈ S) :
    LinearIndependent (ZMod 2)
      (fun l : Fin d ↦ (⟨Pi.single ⟨k + l.val, by omega⟩ 1, hmem l⟩ : S)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc l
  have h0 := congr_fun (congr_arg Subtype.val hc) ⟨k + l.val, by omega⟩
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
    Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
  rw [Finset.sum_eq_single l] at h0
  · simpa using h0
  · intro j _ hjl; have : j.val ≠ l.val := fun h ↦ hjl (Fin.ext h)
    rw [single_eq_zero_of_val_ne (by dsimp; omega), mul_zero]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private theorem tailFamily_top_le_span {n k d : ℕ} (hkd : k + d = n)
    {S : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hS : ∀ u : Fin n → ZMod 2, u ∈ S ↔ ∀ i : Fin n, i.val < k → u i = 0)
    (hmem : ∀ l : Fin d, Pi.single ⟨k + l.val, by omega⟩ 1 ∈ S) :
    (⊤ : Submodule (ZMod 2) S) ≤ Submodule.span (ZMod 2)
      (Set.range fun l : Fin d ↦ (⟨Pi.single ⟨k + l.val, by omega⟩ 1, hmem l⟩ : S)) := by
  rintro ⟨u, hu⟩ _
  have heq : (⟨u, hu⟩ : S) = ∑ l : Fin d,
      u ⟨k + l.val, by omega⟩ • ⟨Pi.single ⟨k + l.val, by omega⟩ 1, hmem l⟩ := by
    ext i; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val < k
    · rw [(hS u).mp hu i hi, eq_comm]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [single_eq_zero_of_val_ne (by dsimp; omega), mul_zero]
    · rw [Finset.sum_eq_single ⟨i.val - k, by omega⟩]
      · simp [(Fin.ext (by dsimp; omega) : (⟨k + (i.val - k), by omega⟩ : Fin n) = i)]
      · intro l _ hl; have : l.val ≠ i.val - k := fun h ↦ hl (Fin.ext h)
        rw [single_eq_zero_of_val_ne (by dsimp; omega), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [heq]
  exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem single_mem_subspaceV0Bar {n r s t p m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hNF : IsNormalFormMod4 A r s t p m) (l : Fin (2 * t + p + m)) :
    Pi.single ⟨2 * r + 2 * s + l.val, by have := hNF.size_eq; omega⟩ 1 ∈ subspaceV0Bar A :=
  (mem_subspaceV0Bar_of_isNormalFormMod4 hNF _).mpr fun _ hi ↦
    single_eq_zero_of_val_ne (by dsimp; omega)

private theorem single_mem_subspaceV000Bar {n r s t p m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hNF : IsNormalFormMod4 A r s t p m) (l : Fin m) :
    Pi.single ⟨2 * r + 2 * s + 2 * t + p + l.val, by have := hNF.size_eq; omega⟩ 1 ∈
      subspaceV000Bar A :=
  (mem_subspaceV000Bar_of_isNormalFormMod4 hNF _).mpr fun _ hi ↦
    single_eq_zero_of_val_ne (by dsimp; omega)

/-- Explicit `ZMod 2`-basis `{g_1, ..., g_{2t}, a_1, ..., a_p, h_1, ..., h_m}` of `subspaceV0Bar A`
given by the last `2 * t + p + m` standard basis vectors when `IsNormalFormMod4 A r s t p m`. -/
noncomputable def basisSubspaceV0Bar {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r s t p m : ℕ}
    (hNF : IsNormalFormMod4 A r s t p m) :
    Module.Basis (Fin (2 * t + p + m)) (ZMod 2) (subspaceV0Bar A) :=
  Module.Basis.mk
    (tailFamily_linearIndependent (by have := hNF.size_eq; omega) (single_mem_subspaceV0Bar hNF))
    (tailFamily_top_le_span (by have := hNF.size_eq; omega)
      (mem_subspaceV0Bar_of_isNormalFormMod4 hNF) (single_mem_subspaceV0Bar hNF))

@[simp, grind =]
theorem coe_basisSubspaceV0Bar_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r s t p m : ℕ}
    (hNF : IsNormalFormMod4 A r s t p m) (l : Fin (2 * t + p + m)) :
    (basisSubspaceV0Bar hNF l : Fin n → ZMod 2) =
      Pi.single ⟨2 * r + 2 * s + l.val, by have := hNF.size_eq; omega⟩ 1 := by
  simp [basisSubspaceV0Bar]

/-- Explicit `ZMod 2`-basis of `subspaceV0Bar A` formed by the modulo-`2` images of the last
`2 * t + p + m` columns of a unimodular matrix `P` satisfying
`IsNormalFormMod4 (Pᵀ * A * P) r s t p m`. -/
noncomputable def basisSubspaceV0BarOfCongr {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hP : IsUnimodular P) (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t p m) :
    Module.Basis (Fin (2 * t + p + m)) (ZMod 2) (subspaceV0Bar A) :=
  (basisSubspaceV0Bar hNF).map (subspaceV0BarCongrEquiv A hP)

@[simp, grind =]
theorem coe_basisSubspaceV0BarOfCongr_apply {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hP : IsUnimodular P) (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t p m)
    (l : Fin (2 * t + p + m)) :
    (basisSubspaceV0BarOfCongr hP hNF l : Fin n → ZMod 2) =
      mod2Map P *ᵥ Pi.single ⟨2 * r + 2 * s + l.val, by have := hNF.size_eq; omega⟩ 1 := by
  simp [basisSubspaceV0BarOfCongr]

/-- Explicit `ZMod 2`-basis `{h_1, ..., h_m}` of `subspaceV000Bar A` consisting of the last `m`
standard basis vectors when `IsNormalFormMod4 A r s t p m`. -/
noncomputable def basisSubspaceV000Bar {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r s t p m : ℕ}
    (hNF : IsNormalFormMod4 A r s t p m) :
    Module.Basis (Fin m) (ZMod 2) (subspaceV000Bar A) :=
  Module.Basis.mk
    (tailFamily_linearIndependent hNF.size_eq (single_mem_subspaceV000Bar hNF))
    (tailFamily_top_le_span hNF.size_eq (mem_subspaceV000Bar_of_isNormalFormMod4 hNF)
      (single_mem_subspaceV000Bar hNF))

@[simp, grind =]
theorem coe_basisSubspaceV000Bar_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r s t p m : ℕ}
    (hNF : IsNormalFormMod4 A r s t p m) (l : Fin m) :
    (basisSubspaceV000Bar hNF l : Fin n → ZMod 2) =
      Pi.single ⟨2 * r + 2 * s + 2 * t + p + l.val, by have := hNF.size_eq; omega⟩ 1 := by
  simp [basisSubspaceV000Bar]

/-- Explicit `ZMod 2`-basis of `subspaceV000Bar A` formed by the modulo-`2` images of the last `m`
columns of a unimodular matrix `P` satisfying `IsNormalFormMod4 (Pᵀ * A * P) r s t p m`. -/
noncomputable def basisSubspaceV000BarOfCongr {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hP : IsUnimodular P) (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t p m) :
    Module.Basis (Fin m) (ZMod 2) (subspaceV000Bar A) :=
  (basisSubspaceV000Bar hNF).map (subspaceV000BarCongrEquiv A hP)

@[simp, grind =]
theorem coe_basisSubspaceV000BarOfCongr_apply {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hP : IsUnimodular P) (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t p m)
    (l : Fin m) :
    (basisSubspaceV000BarOfCongr hP hNF l : Fin n → ZMod 2) =
      mod2Map P *ᵥ
        Pi.single ⟨2 * r + 2 * s + 2 * t + p + l.val, by have := hNF.size_eq; omega⟩ 1 := by
  simp [basisSubspaceV000BarOfCongr]

/-- Dimension of `subspaceV0Bar A` when `IsNormalFormMod4 A r s t p m`. -/
theorem finrank_subspaceV0Bar_of_isNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2) (subspaceV0Bar A) = 2 * t + p + m := by
  rw [Module.finrank_eq_card_basis (basisSubspaceV0Bar hNF), Fintype.card_fin]

/-- Dimension of `subspaceV0Bar A` for any matrix admitting modulo-`4` normal form
`(r, s, t, p, m)`. -/
theorem finrank_subspaceV0Bar_of_hasNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2) (subspaceV0Bar A) = 2 * t + p + m := by
  obtain ⟨P, hP, hNFP⟩ := hNF
  rw [Module.finrank_eq_card_basis (basisSubspaceV0BarOfCongr hP hNFP), Fintype.card_fin]

/-- Dimension of `subspaceV000Bar A` when `IsNormalFormMod4 A r s t p m`. -/
theorem finrank_subspaceV000Bar_of_isNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2) (subspaceV000Bar A) = m := by
  rw [Module.finrank_eq_card_basis (basisSubspaceV000Bar hNF), Fintype.card_fin]

/-- Dimension of `subspaceV000Bar A` for any matrix admitting modulo-`4` normal form
`(r, s, t, p, m)`. -/
theorem finrank_subspaceV000Bar_of_hasNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2) (subspaceV000Bar A) = m := by
  obtain ⟨P, hP, hNFP⟩ := hNF
  rw [Module.finrank_eq_card_basis (basisSubspaceV000BarOfCongr hP hNFP), Fintype.card_fin]

/-- `assocQuadForm A hA` vanishes identically on `subspaceV0Bar A` if and only if `p = 0`. -/
theorem assocQuadForm_eq_zero_on_subspaceV0Bar_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    (∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0) ↔ p = 0 := by
  obtain ⟨hn, hcong⟩ := hasNormalFormMod4_iff_isMod4Congruent.mp hNF
  subst hn
  have hA₀ := isEvenDiagSymm_mod4NormalFormInt r s t p m
  have hNF₀ := isNormalFormMod4_mod4NormalFormInt r s t p m
  have hcong' : IsMod4Congruent A (mod4NormalFormInt r s t p m) := by simpa using hcong
  obtain ⟨φ⟩ := hcong'.symm.equivalent_assocQuadForm hA₀ hA
  have himg := QuadraticForm.image_ker_polarBilin_eq_of_isometryEquiv φ
  have hiff : (∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0) ↔
      (∀ u ∈ subspaceV0Bar (mod4NormalFormInt r s t p m),
        assocQuadForm (mod4NormalFormInt r s t p m) hA₀ u = 0) := by
    rw [subspaceV0Bar_eq_ker_mod2Bilin A, subspaceV0Bar_eq_ker_mod2Bilin _,
      ← polarBilin_assocQuadForm A hA, ← polarBilin_assocQuadForm _ hA₀,
      QuadraticForm.forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton,
      QuadraticForm.forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton, himg]
  rw [hiff]
  refine ⟨fun h0 ↦ ?_, fun hp u hu ↦ by
    subst hp; rw [assocQuadForm_apply_of_mem_subspaceV0Bar hA₀ hNF₀ hu]; simp⟩
  by_contra hp
  let a₁ : Fin (2 * r + 2 * s + 2 * t + p + m) → ZMod 2 :=
    Pi.single ⟨2 * r + 2 * s + 2 * t, by omega⟩ 1
  have ha₁ : a₁ ∈ subspaceV0Bar (mod4NormalFormInt r s t p m) :=
    (mem_subspaceV0Bar_mod4NormalFormInt a₁).mpr fun _ hi ↦
      single_eq_zero_of_val_ne (by dsimp; omega)
  have hqa₁ := h0 a₁ ha₁
  rw [assocQuadForm_apply_of_mem_subspaceV0Bar hA₀ hNF₀ ha₁,
    Finset.sum_eq_single ⟨0, by omega⟩] at hqa₁
  · simp [a₁] at hqa₁
  · intro j _ hj; have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    exact single_eq_zero_of_val_ne (by dsimp; omega)
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Image characterization `assocQuadForm A hA '' subspaceV0Bar A = {0} ↔ p = 0` for any matrix
admitting modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem assocQuadForm_image_subspaceV0Bar_eq_singleton_zero_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A) {r s t p m : ℕ}
    (hNF : HasNormalFormMod4 A r s t p m) :
    assocQuadForm A hA '' (subspaceV0Bar A : Set (Fin n → ZMod 2)) = {0} ↔ p = 0 := by
  rw [subspaceV0Bar_eq_ker_mod2Bilin A, ← polarBilin_assocQuadForm A hA,
    ← QuadraticForm.forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton,
    polarBilin_assocQuadForm A hA, ← subspaceV0Bar_eq_ker_mod2Bilin A,
    assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA hNF]

/-- Image characterization `assocQuadForm A hA '' subspaceV0Bar A = Set.univ ↔ 1 ≤ p` for any
matrix admitting modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem assocQuadForm_image_subspaceV0Bar_eq_univ_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    assocQuadForm A hA '' (subspaceV0Bar A : Set (Fin n → ZMod 2)) = Set.univ ↔ 1 ≤ p := by
  have hdic := (assocQuadForm A hA).image_ker_polarBilin_dichotomy
  rw [polarBilin_assocQuadForm A hA, ← subspaceV0Bar_eq_ker_mod2Bilin A] at hdic
  have h0 := assocQuadForm_image_subspaceV0Bar_eq_singleton_zero_iff hA hNF
  have hne : ({0} : Set (ZMod 2)) ≠ Set.univ := fun h ↦
    one_ne_zero (Set.mem_singleton_iff.mp (by rw [h]; trivial))
  rcases hdic with hs | hu
  · rw [hs]; have hp0 := h0.mp hs; exact ⟨fun h ↦ absurd h hne, fun hp1 ↦ by omega⟩
  · rw [hu]; have hp_ne : p ≠ 0 := fun hp0 ↦ hne ((h0.mpr hp0).symm.trans hu)
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

/-- When `p = 0`, `subspaceV0Bar A` coincides with `subspaceV00Bar A hA`. -/
theorem subspaceV0Bar_eq_subspaceV00Bar_of_p_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) (hp : p = 0) :
    subspaceV0Bar A = subspaceV00Bar A hA := by
  have h0 := (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA hNF).mpr hp
  ext u; rw [mem_subspaceV00Bar_iff hA]; exact ⟨fun hu ↦ ⟨hu, h0 u hu⟩, fun hu ↦ hu.1⟩

/-- Exact dimension formula for `subspaceV00Bar A hA` for any even-diagonal symmetric matrix `A`
admitting modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem finrank_subspaceV00Bar_of_hasNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2) (subspaceV00Bar A hA) =
      if p = 0 then 2 * t + m else 2 * t + p - 1 + m := by
  by_cases hp : p = 0
  · rw [ite_eq_left hp, ← subspaceV0Bar_eq_subspaceV00Bar_of_p_eq_zero hA hNF hp,
      finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF, hp, add_zero]
  · rw [ite_eq_right hp]
    have huniv := (assocQuadForm_image_subspaceV0Bar_eq_univ_iff hA hNF).mpr (by omega)
    rw [subspaceV0Bar_eq_ker_mod2Bilin A, ← polarBilin_assocQuadForm A hA,
      ← QuadraticForm.exists_mem_ker_polarBilin_eq_one_iff_image_eq_univ] at huniv
    have hcodim := QuadraticForm.finrank_radical_add_one_eq_finrank_ker_polarBilin huniv
    rw [← subspaceV00Bar_eq_radical A hA, polarBilin_assocQuadForm A hA,
      ← subspaceV0Bar_eq_ker_mod2Bilin A,
      finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF] at hcodim
    omega

/-- Exact dimension formula for `subspaceV00Bar A hA` when `IsNormalFormMod4 A r s t p m`. -/
theorem finrank_subspaceV00Bar_of_isNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2) (subspaceV00Bar A hA) =
      if p = 0 then 2 * t + m else 2 * t + p - 1 + m :=
  finrank_subspaceV00Bar_of_hasNormalFormMod4 hA hNF.hasNormalFormMod4

private noncomputable def basisOfFinrankEq {ι M : Type*} [Fintype ι] [AddCommGroup M]
    [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M] {v : ι → M}
    (hli : LinearIndependent (ZMod 2) v)
    (hcard : Fintype.card ι = Module.finrank (ZMod 2) M) :
    Module.Basis ι (ZMod 2) M :=
  Module.Basis.mk hli
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans hcard)).ge

/-- Vector family `{g_1, ..., g_{2t}, h_1, ..., h_m}` for `subspaceV00Bar` when `p = 1`. -/
@[expose]
def vecSubspaceV00BarPEqOne {n r s t m : ℕ} (hn : 2 * r + 2 * s + 2 * t + 1 + m = n)
    (l : Fin (2 * t + m)) : Fin n → ZMod 2 :=
  if hl : l.val < 2 * t then
    Pi.single ⟨2 * r + 2 * s + l.val, by omega⟩ 1
  else
    Pi.single ⟨2 * r + 2 * s + 2 * t + 1 + (l.val - 2 * t), by omega⟩ 1

theorem vecSubspaceV00BarPEqOne_def {n r s t m : ℕ} (hn : 2 * r + 2 * s + 2 * t + 1 + m = n)
    (l : Fin (2 * t + m)) :
    vecSubspaceV00BarPEqOne hn l =
      if hl : l.val < 2 * t then
        Pi.single ⟨2 * r + 2 * s + l.val, by omega⟩ 1
      else
        Pi.single ⟨2 * r + 2 * s + 2 * t + 1 + (l.val - 2 * t), by omega⟩ 1 := by rfl

private theorem vecSubspaceV00BarPEqOne_mem {n r s t m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hNF : IsNormalFormMod4 A r s t 1 m) (l : Fin (2 * t + m)) :
    vecSubspaceV00BarPEqOne hNF.size_eq l ∈ subspaceV00Bar A hA := by
  have hsz := hNF.size_eq
  have hv0 : vecSubspaceV00BarPEqOne hsz l ∈ subspaceV0Bar A :=
    (mem_subspaceV0Bar_of_isNormalFormMod4 hNF _).mpr fun i hi ↦ by
      dsimp only [vecSubspaceV00BarPEqOne]
      split_ifs <;> exact single_eq_zero_of_val_ne (by dsimp; omega)
  rw [mem_subspaceV00Bar_iff hA]
  refine ⟨hv0, ?_⟩
  rw [assocQuadForm_apply_of_mem_subspaceV0Bar hA hNF hv0, Fin.sum_univ_one]
  dsimp only [vecSubspaceV00BarPEqOne, Fin.val_zero, add_zero]
  split_ifs <;> exact single_eq_zero_of_val_ne (by dsimp; omega)

private theorem vecSubspaceV00BarPEqOne_linearIndependent {n r s t m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A)
    (hNF : IsNormalFormMod4 A r s t 1 m) :
    LinearIndependent (ZMod 2) (fun l : Fin (2 * t + m) ↦
      (⟨vecSubspaceV00BarPEqOne hNF.size_eq l, vecSubspaceV00BarPEqOne_mem hA hNF l⟩ :
        subspaceV00Bar A hA)) := by
  have hsz := hNF.size_eq
  let idx : Fin (2 * t + m) → Fin n := fun l ↦
    if hl : l.val < 2 * t then ⟨2 * r + 2 * s + l.val, by omega⟩
    else ⟨2 * r + 2 * s + 2 * t + 1 + (l.val - 2 * t), by omega⟩
  have hvec : ∀ l, vecSubspaceV00BarPEqOne hsz l = Pi.single (idx l) 1 := fun l ↦ by
    dsimp only [vecSubspaceV00BarPEqOne, idx]; split_ifs <;> rfl
  have hinj : Function.Injective idx := fun l₁ l₂ h ↦ by
    have hv := congr_arg Fin.val h; dsimp only [idx] at hv
    by_cases h1 : l₁.val < 2 * t <;> by_cases h2 : l₂.val < 2 * t <;>
      simp only [h1, h2, dite_true, dite_false] at hv <;> exact Fin.ext (by omega)
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h0 := congr_fun (congr_arg Subtype.val hc) (idx l)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
    Pi.zero_apply, hvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
  rw [Finset.sum_eq_single l] at h0
  · simpa using h0
  · intro j _ hjl; simp [hinj.ne hjl.symm]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Explicit `ZMod 2`-basis `{g_1, ..., g_{2t}, h_1, ..., h_m}` of `subspaceV00Bar A hA`
when `p = 1` and `IsNormalFormMod4 A r s t 1 m`. -/
noncomputable def basisSubspaceV00BarOfPEqOne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hNF : IsNormalFormMod4 A r s t 1 m) :
    Module.Basis (Fin (2 * t + m)) (ZMod 2) (subspaceV00Bar A hA) :=
  basisOfFinrankEq (vecSubspaceV00BarPEqOne_linearIndependent hA hNF)
    (by rw [Fintype.card_fin, finrank_subspaceV00Bar_of_isNormalFormMod4 hA hNF]; simp)

@[simp, grind =]
theorem coe_basisSubspaceV00BarOfPEqOne_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hNF : IsNormalFormMod4 A r s t 1 m)
    (l : Fin (2 * t + m)) :
    (basisSubspaceV00BarOfPEqOne hA hNF l : Fin n → ZMod 2) =
      vecSubspaceV00BarPEqOne hNF.size_eq l := by
  simp [basisSubspaceV00BarOfPEqOne, basisOfFinrankEq]

/-- Explicit `ZMod 2`-basis of `subspaceV00Bar A hA` when `p = 1` and
`IsNormalFormMod4 (Pᵀ * A * P) r s t 1 m` for a unimodular matrix `P`. -/
@[expose]
noncomputable def basisSubspaceV00BarOfPEqOneCongr {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hP : IsUnimodular P)
    (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t 1 m) :
    Module.Basis (Fin (2 * t + m)) (ZMod 2) (subspaceV00Bar A hA) :=
  (basisSubspaceV00BarOfPEqOne (hA.congr P) hNF).map (subspaceV00BarCongrEquiv hA hP)

theorem basisSubspaceV00BarOfPEqOneCongr_def {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hP : IsUnimodular P)
    (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t 1 m) :
    basisSubspaceV00BarOfPEqOneCongr hA hP hNF =
      (basisSubspaceV00BarOfPEqOne (hA.congr P) hNF).map (subspaceV00BarCongrEquiv hA hP) := rfl

@[simp, grind =]
theorem coe_basisSubspaceV00BarOfPEqOneCongr_apply {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hP : IsUnimodular P)
    (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t 1 m) (l : Fin (2 * t + m)) :
    (basisSubspaceV00BarOfPEqOneCongr hA hP hNF l : Fin n → ZMod 2) =
      mod2Map P *ᵥ vecSubspaceV00BarPEqOne hNF.size_eq l := by
  simp [basisSubspaceV00BarOfPEqOneCongr]

/-- Vector family `{g_1, ..., g_{2t}, a_1 + a_2, h_1, ..., h_m}` for `subspaceV00Bar` when
`p = 2`. -/
@[expose]
def vecSubspaceV00BarPEqTwo {n r s t m : ℕ} (hn : 2 * r + 2 * s + 2 * t + 2 + m = n)
    (l : Fin (2 * t + 1 + m)) : Fin n → ZMod 2 :=
  if hl₁ : l.val < 2 * t then
    Pi.single ⟨2 * r + 2 * s + l.val, by omega⟩ 1
  else if hl₂ : l.val = 2 * t then
    Pi.single ⟨2 * r + 2 * s + 2 * t, by omega⟩ 1 +
      Pi.single ⟨2 * r + 2 * s + 2 * t + 1, by omega⟩ 1
  else
    Pi.single ⟨2 * r + 2 * s + 2 * t + 2 + (l.val - (2 * t + 1)), by omega⟩ 1

theorem vecSubspaceV00BarPEqTwo_def {n r s t m : ℕ} (hn : 2 * r + 2 * s + 2 * t + 2 + m = n)
    (l : Fin (2 * t + 1 + m)) :
    vecSubspaceV00BarPEqTwo hn l =
      if hl₁ : l.val < 2 * t then
        Pi.single ⟨2 * r + 2 * s + l.val, by omega⟩ 1
      else if hl₂ : l.val = 2 * t then
        Pi.single ⟨2 * r + 2 * s + 2 * t, by omega⟩ 1 +
          Pi.single ⟨2 * r + 2 * s + 2 * t + 1, by omega⟩ 1
      else
        Pi.single ⟨2 * r + 2 * s + 2 * t + 2 + (l.val - (2 * t + 1)), by omega⟩ 1 := by rfl

private theorem vecSubspaceV00BarPEqTwo_mem {n r s t m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hNF : IsNormalFormMod4 A r s t 2 m) (l : Fin (2 * t + 1 + m)) :
    vecSubspaceV00BarPEqTwo hNF.size_eq l ∈ subspaceV00Bar A hA := by
  have hsz := hNF.size_eq
  have hv0 : vecSubspaceV00BarPEqTwo hsz l ∈ subspaceV0Bar A :=
    (mem_subspaceV0Bar_of_isNormalFormMod4 hNF _).mpr fun i hi ↦ by
      dsimp only [vecSubspaceV00BarPEqTwo]
      split_ifs with hl₁ hl₂
      · exact single_eq_zero_of_val_ne (by dsimp; omega)
      · rw [Pi.add_apply, single_eq_zero_of_val_ne (by dsimp; omega),
          single_eq_zero_of_val_ne (by dsimp; omega), add_zero]
      · exact single_eq_zero_of_val_ne (by dsimp; omega)
  rw [mem_subspaceV00Bar_iff hA]
  refine ⟨hv0, ?_⟩
  rw [assocQuadForm_apply_of_mem_subspaceV0Bar hA hNF hv0, Fin.sum_univ_two]
  dsimp only [vecSubspaceV00BarPEqTwo, Fin.val_zero, Fin.val_one]
  split_ifs with hl₁ hl₂
  · rw [single_eq_zero_of_val_ne (by dsimp; omega),
      single_eq_zero_of_val_ne (by dsimp; omega), add_zero]
  · rw [Pi.add_apply, Pi.add_apply, single_eq_one_of_val_eq (by dsimp),
      single_eq_zero_of_val_ne (by dsimp; omega),
      single_eq_zero_of_val_ne (by dsimp; omega),
      single_eq_one_of_val_eq (by dsimp)]
    decide
  · rw [single_eq_zero_of_val_ne (by dsimp; omega),
      single_eq_zero_of_val_ne (by dsimp; omega), add_zero]

private theorem vecSubspaceV00BarPEqTwo_linearIndependent {n r s t m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A)
    (hNF : IsNormalFormMod4 A r s t 2 m) :
    LinearIndependent (ZMod 2) (fun l : Fin (2 * t + 1 + m) ↦
      (⟨vecSubspaceV00BarPEqTwo hNF.size_eq l, vecSubspaceV00BarPEqTwo_mem hA hNF l⟩ :
        subspaceV00Bar A hA)) := by
  have hsz := hNF.size_eq
  let idx : Fin (2 * t + 1 + m) → Fin n := fun l ↦
    if hl₁ : l.val < 2 * t then ⟨2 * r + 2 * s + l.val, by omega⟩
    else if hl₂ : l.val = 2 * t then ⟨2 * r + 2 * s + 2 * t, by omega⟩
    else ⟨2 * r + 2 * s + 2 * t + 2 + (l.val - (2 * t + 1)), by omega⟩
  have heval : ∀ j l : Fin (2 * t + 1 + m),
      vecSubspaceV00BarPEqTwo hsz j (idx l) = if j = l then 1 else 0 := fun j l ↦ by
    by_cases hjl : j = l
    · subst hjl
      rw [ite_eq_left rfl]
      dsimp only [vecSubspaceV00BarPEqTwo, idx]
      split_ifs with h1 h2
      · simp
      · rw [Pi.add_apply, Pi.single_eq_same, single_eq_zero_of_val_ne (by dsimp; omega), add_zero]
      · simp
    · have hjlv : j.val ≠ l.val := fun h ↦ hjl (Fin.ext h)
      rw [ite_eq_right hjl]
      dsimp only [vecSubspaceV00BarPEqTwo]
      split_ifs with hj1 hj2
      · refine single_eq_zero_of_val_ne ?_
        dsimp only [idx]; split_ifs <;> dsimp <;> omega
      · rw [Pi.add_apply, single_eq_zero_of_val_ne ?_, single_eq_zero_of_val_ne ?_, add_zero]
        · dsimp only [idx]; split_ifs <;> dsimp <;> omega
        · dsimp only [idx]; split_ifs <;> dsimp <;> omega
      · refine single_eq_zero_of_val_ne ?_
        dsimp only [idx]; split_ifs <;> dsimp <;> omega
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h0 := congr_fun (congr_arg Subtype.val hc) (idx l)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
    Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heval] at h0
  simpa using h0

/-- Explicit `ZMod 2`-basis `{g_1, ..., g_{2t}, a_1 + a_2, h_1, ..., h_m}` of `subspaceV00Bar A hA`
when `p = 2` and `IsNormalFormMod4 A r s t 2 m`. -/
noncomputable def basisSubspaceV00BarOfPEqTwo {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hNF : IsNormalFormMod4 A r s t 2 m) :
    Module.Basis (Fin (2 * t + 1 + m)) (ZMod 2) (subspaceV00Bar A hA) :=
  basisOfFinrankEq (vecSubspaceV00BarPEqTwo_linearIndependent hA hNF)
    (by rw [Fintype.card_fin, finrank_subspaceV00Bar_of_isNormalFormMod4 hA hNF]; simp)

@[simp, grind =]
theorem coe_basisSubspaceV00BarOfPEqTwo_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hNF : IsNormalFormMod4 A r s t 2 m)
    (l : Fin (2 * t + 1 + m)) :
    (basisSubspaceV00BarOfPEqTwo hA hNF l : Fin n → ZMod 2) =
      vecSubspaceV00BarPEqTwo hNF.size_eq l := by
  simp [basisSubspaceV00BarOfPEqTwo, basisOfFinrankEq]

/-- Explicit `ZMod 2`-basis of `subspaceV00Bar A hA` when `p = 2` and
`IsNormalFormMod4 (Pᵀ * A * P) r s t 2 m` for a unimodular matrix `P`. -/
@[expose]
noncomputable def basisSubspaceV00BarOfPEqTwoCongr {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hP : IsUnimodular P)
    (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t 2 m) :
    Module.Basis (Fin (2 * t + 1 + m)) (ZMod 2) (subspaceV00Bar A hA) :=
  (basisSubspaceV00BarOfPEqTwo (hA.congr P) hNF).map (subspaceV00BarCongrEquiv hA hP)

theorem basisSubspaceV00BarOfPEqTwoCongr_def {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hP : IsUnimodular P)
    (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t 2 m) :
    basisSubspaceV00BarOfPEqTwoCongr hA hP hNF =
      (basisSubspaceV00BarOfPEqTwo (hA.congr P) hNF).map (subspaceV00BarCongrEquiv hA hP) := rfl

@[simp, grind =]
theorem coe_basisSubspaceV00BarOfPEqTwoCongr_apply {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t m : ℕ} (hP : IsUnimodular P)
    (hNF : IsNormalFormMod4 (Pᵀ * A * P) r s t 2 m) (l : Fin (2 * t + 1 + m)) :
    (basisSubspaceV00BarOfPEqTwoCongr hA hP hNF l : Fin n → ZMod 2) =
      mod2Map P *ᵥ vecSubspaceV00BarPEqTwo hNF.size_eq l := by
  simp [basisSubspaceV00BarOfPEqTwoCongr]

end SubspaceBases

end Papers.arxiv_2403_10626
