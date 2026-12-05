module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v1),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.AnisotropicDecay
public import Papers.arxiv_2407_16416.OffDiagonalJaffard
public import Papers.arxiv_2407_16416.BaskakovAlgebra

import Mathlib.Basic.Real.Basic

/-!
# Anisotropic Decay Corollaries for arXiv:2407.16416 (§6 Corollaries 6.4–6.6)

Formalization of Corollaries 6.4, 6.5, and 6.6 of Köhldorfer and Balazs,
*Wiener pairs of Banach algebras of operator-valued matrices* (`arXiv:2407.16416`), obtained by
instantiating Theorem 6.3 (`anisotropicA`) on the Jaffard, Schur, and Baskakov–Gohberg–Sjöstrand
solid matrix algebras and characterizing membership in the resulting anisotropic algebras.
-/

public section

noncomputable section

open StarAlgebra PaperLib
open scoped ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

section AnisotropicCorollaries

private lemma prod_one_add_abs_neg_rpow_eq {d : ℕ} (α : Fin d → ℕ)
    (k l : EuclideanSpace ℝ (Fin d)) :
    (∏ j : Fin d, (1 + |k j - l j|) ^ (-(α j : ℝ))) =
      (∏ j : Fin d, (1 + |k j - l j|) ^ α j)⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

section PolyAndSchur

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Solid unital Banach `⋆`-algebra realization of `J_{s, α}(X; B(H))` (`s > d`). -/
def anisotropicPolyAlgebra (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (α : Fin d → ℕ) : SolidMatrixAlgebra X H :=
  AnisotropicSolidAlgebra (jaffardSolidMatrixAlgebra hX hs) α

/-- **Corollary 6.4**: for relatively separated `X ⊆ ℝ^d`,
`s > d`, and `α : Fin d → ℕ`, the class of matrices satisfying
`‖A k l‖ ≤ C (1 + ‖k - l‖)^(-s) ∏_j (1 + |k_j - l_j|)^(-α_j)` is a solid unital Banach
`⋆`-algebra (`anisotropicPolyAlgebra`), inverse-closed in `B(ℓ²(X; H))` and symmetric. -/
theorem anisotropicpolynomial (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (α : Fin d → ℕ) :
    IsWienerPair (anisotropicPolyAlgebra (X := X) (H := H) hX hs α).toOp.toAlgHom ∧
      IsSymmetricStarAlgebra (anisotropicPolyAlgebra (X := X) (H := H) hX hs α).Carrier ∧
      (∀ a : (anisotropicPolyAlgebra (X := X) (H := H) hX hs α).Carrier,
        spectrum ℂ ((anisotropicPolyAlgebra (X := X) (H := H) hX hs α).toOp a) =
          spectrum ℂ a) ∧
      (∀ T : BoundedHilbertSeqOp X H,
        T ∈ (anisotropicPolyAlgebra (X := X) (H := H) hX hs α).toStarSubalgebra ↔
          ∃ C > 0, ∀ k l : X, ‖InnerProductSpace.opMatrix T k l‖ ≤
            C * (1 + ‖k.1 - l.1‖) ^ (-s) *
              ∏ j : Fin d, (1 + |k.1 j - l.1 j|) ^ (-(α j : ℝ))) := by
  let 𝒜 := jaffardSolidMatrixAlgebra (X := X) (H := H) hX hs
  have hW : IsWienerPair 𝒜.toOp.toAlgHom :=
    (jaffardSolidMatrixAlgebra_isWienerPair (X := X) (H := H) hX hs).1
  have hmain := anisotropicA 𝒜 hW α
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, fun T ↦ ?_⟩
  have hmem_𝒜_iff (N : BoundedHilbertSeqOp X H) :
      N ∈ 𝒜.toStarSubalgebra ↔
        ∃ C > 0, ∀ k l : X, ‖InnerProductSpace.opMatrix N k l‖ ≤ C * (1 + ‖k.1 - l.1‖) ^ (-s) :=
    jaffardSolidMatrixAlgebra_mem_iff hX hs N
  rw [anisotropicPolyAlgebra, mem_anisotropicSolidAlgebra_iff]
  constructor
  · rintro ⟨a, rfl, w, hw⟩
    obtain ⟨C, hC, hbd⟩ := (hmem_𝒜_iff (𝒜.toOp w)).mp ((𝒜.mem_toStarSubalgebra_iff _).mpr ⟨w, rfl⟩)
    refine ⟨C, hC, fun k l ↦ ?_⟩
    have hwk := hbd k l
    rw [← 𝒜.mat_apply, hw k l, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (anisoFactor_nonneg α k l)] at hwk
    have hpos : 0 < anisoFactor α k l := lt_of_lt_of_le zero_lt_one (one_le_anisoFactor α k l)
    calc ‖InnerProductSpace.opMatrix (𝒜.toOp a) k l‖
        = ‖𝒜.mat a k l‖ := by rw [𝒜.mat_apply]
      _ = (anisoFactor α k l * ‖𝒜.mat a k l‖) * (anisoFactor α k l)⁻¹ := by
          rw [mul_comm (anisoFactor _ _ _), mul_inv_cancel_right₀ hpos.ne']
      _ ≤ (C * (1 + ‖k.1 - l.1‖) ^ (-s)) * (anisoFactor α k l)⁻¹ :=
          mul_le_mul_of_nonneg_right hwk (inv_nonneg.mpr hpos.le)
      _ = C * (1 + ‖k.1 - l.1‖) ^ (-s) *
            ∏ j : Fin d, (1 + |k.1 j - l.1 j|) ^ (-(α j : ℝ)) := by
          rw [prod_one_add_abs_neg_rpow_eq α k.1 l.1, anisoFactor_apply]
  · rintro ⟨C, hC, hbd⟩
    have hT_mem : T ∈ 𝒜.toStarSubalgebra := (hmem_𝒜_iff T).mpr ⟨C, hC, fun k l ↦ by
      refine (hbd k l).trans ?_
      have hprod : ∏ j : Fin d, (1 + |k.1 j - l.1 j|) ^ (-(α j : ℝ)) ≤ 1 := by
        rw [prod_one_add_abs_neg_rpow_eq, ← anisoFactor_apply]
        exact inv_le_one_of_one_le₀ (one_le_anisoFactor α k l)
      exact mul_le_of_le_one_right (mul_nonneg hC.le (by positivity)) hprod⟩
    obtain ⟨a, ha⟩ := (𝒜.mem_toStarSubalgebra_iff T).mp hT_mem
    let W_mat : OpMatrix X H := fun k l ↦ (anisoFactor α k l : ℂ) • 𝒜.mat a k l
    have hW_bd : ∀ k l : X, ‖W_mat k l‖ ≤ C * (1 + ‖k.1 - l.1‖) ^ (-s) := fun k l ↦ by
      have hkl := hbd k l
      rw [← ha, ← 𝒜.mat_apply, prod_one_add_abs_neg_rpow_eq α k.1 l.1, ← anisoFactor_apply] at hkl
      have ha_pos : 0 < anisoFactor α k l := lt_of_lt_of_le zero_lt_one (one_le_anisoFactor α k l)
      have h1 : ‖𝒜.mat a k l‖ * anisoFactor α k l ≤ C * (1 + ‖k.1 - l.1‖) ^ (-s) :=
        (mul_le_mul_of_nonneg_right hkl ha_pos.le).trans_eq (by
          rw [mul_assoc, inv_mul_cancel₀ ha_pos.ne', mul_one])
      simpa only [W_mat, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (anisoFactor_nonneg α k l), mul_comm (anisoFactor α k l)] using h1
    obtain ⟨w, hw⟩ := jaffardSolidMatrixAlgebra_exists_of_bound hX hs W_mat hW_bd
    exact ⟨a, ha, w, hw⟩

/-- Solid unital Banach `⋆`-algebra realization of the anisotropic Schur algebra
`S_{ν, α}^1(X; B(H))`. -/
def anisotropicSchurAlgebra (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)] (α : Fin d → ℕ) : SolidMatrixAlgebra X H :=
  AnisotropicSolidAlgebra (SchurMatrix.solidMatrixAlgebra (X := X) (H := H) (ν := ν)) α

/-- **Corollary 6.5**: for relatively separated `X ⊆ ℝ^d`,
admissible `ν` with `ν(x) ≥ C (1 + ‖x‖)^δ` (`δ ∈ (0, 1]`, `C > 0`), and `α : Fin d → ℕ`, the
anisotropic Schur class is a solid unital Banach `⋆`-algebra (`anisotropicSchurAlgebra`), forms a
Wiener pair in `B(ℓ²(X; H))`, and is symmetric. -/
theorem anisotropicschur (hX : WeightSpace.IsRelativelySeparated X)
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)]
    (hweak : ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ x, C * WeightSpace.polyWeight δ x ≤ ν x)
    (α : Fin d → ℕ) :
    IsWienerPair (anisotropicSchurAlgebra (X := X) (H := H) ν α).toOp.toAlgHom ∧
      IsSymmetricStarAlgebra (anisotropicSchurAlgebra (X := X) (H := H) ν α).Carrier ∧
      (∀ a : (anisotropicSchurAlgebra (X := X) (H := H) ν α).Carrier,
        spectrum ℂ ((anisotropicSchurAlgebra (X := X) (H := H) ν α).toOp a) =
          spectrum ℂ a) ∧
      (∀ T : BoundedHilbertSeqOp X H,
        T ∈ (anisotropicSchurAlgebra (X := X) (H := H) ν α).toStarSubalgebra ↔
          schurENorm ν 1 X (fun k l ↦
            (∏ j : Fin d, (1 + |k.1 j - l.1 j|) ^ α j : ℝ) •
              InnerProductSpace.opMatrix T k l) < ∞) := by
  let 𝒜 := SchurMatrix.solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)
  have hW : IsWienerPair 𝒜.toOp.toAlgHom :=
    SchurMatrix.solidMatrixAlgebra_isWienerPair hX hν hweak
  have hmain := anisotropicA 𝒜 hW α
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, fun T ↦ ?_⟩
  rw [anisotropicSchurAlgebra, mem_anisotropicSolidAlgebra_iff]
  constructor
  · rintro ⟨a, rfl, w, hw⟩
    have hnorm : schurENorm ν 1 X (fun k l ↦
        (∏ j : Fin d, (1 + |k.1 j - l.1 j|) ^ α j : ℝ) •
          InnerProductSpace.opMatrix (𝒜.toOp a) k l) =
        schurENorm ν 1 X (fun k l ↦ 𝒜.mat w k l) := by
      congr 1; funext k l
      rw [← 𝒜.mat_apply, hw k l, anisoFactor_apply]; rfl
    rw [hnorm]
    have hw_mem : 𝒜.toOp w ∈ 𝒜.toStarSubalgebra := (𝒜.mem_toStarSubalgebra_iff _).mpr ⟨w, rfl⟩
    rw [SchurMatrix.solidMatrixAlgebra_mem_iff] at hw_mem
    simpa only [𝒜.mat_apply] using hw_mem
  · intro hlt
    have hT_lt : schurENorm ν 1 X (InnerProductSpace.opMatrix T) < ∞ := by
      refine lt_of_le_of_lt (schurENorm_mono (fun x ↦ (hν.isPosWeight x).le) 1 fun k l ↦ ?_) hlt
      rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (by simpa only [anisoFactor_apply] using one_le_anisoFactor α k l)
    have hT_mem : T ∈ 𝒜.toStarSubalgebra :=
      (SchurMatrix.solidMatrixAlgebra_mem_iff T).mpr hT_lt
    obtain ⟨a, haT⟩ := (𝒜.mem_toStarSubalgebra_iff T).mp hT_mem
    have hM_lt : schurENorm ν 1 X (fun k l ↦ (anisoFactor α k l : ℂ) • 𝒜.mat a k l) < ∞ := by
      have heq : (fun k l ↦ (anisoFactor α k l : ℂ) • 𝒜.mat a k l) = fun k l ↦
          (∏ j : Fin d, (1 + |k.1 j - l.1 j|) ^ α j : ℝ) • InnerProductSpace.opMatrix T k l := by
        funext k l
        rw [𝒜.mat_apply, haT, anisoFactor_apply]; rfl
      rwa [heq]
    obtain ⟨w, hw⟩ := SchurMatrix.solidMatrixAlgebra_exists_of_enorm
      (fun k l ↦ (anisoFactor α k l : ℂ) • 𝒜.mat a k l) hM_lt
    exact ⟨a, haT, w, hw⟩

end PolyAndSchur

section BaskakovAnisotropic

private noncomputable def rangeIntVecEquiv (d : ℕ) :
    (Fin d → ℤ) ≃ Set.range (DiscreteConvolution.intVec (d := d)) :=
  Equiv.ofInjective (DiscreteConvolution.intVec (d := d))
    (DiscreteConvolution.intVec_injective (d := d))

private lemma rangeIntVecEquiv_apply (d : ℕ) (k : Fin d → ℤ) :
    (rangeIntVecEquiv d k).1 = DiscreteConvolution.intVec k := rfl

private lemma memℓp_comp_rangeIntVecEquiv {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    {f : Set.range (DiscreteConvolution.intVec (d := d)) → H} :
    Memℓp (fun k : Fin d → ℤ ↦ f (rangeIntVecEquiv d k)) 2 ↔ Memℓp f 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp, memℓp_gen_iff hp]
  exact (rangeIntVecEquiv d).summable_iff (f := fun x ↦ ‖f x‖ ^ (2 : ℝ≥0∞).toReal)

private lemma memℓp_comp_rangeIntVecEquiv_symm {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    {f : (Fin d → ℤ) → H} :
    Memℓp (fun x : Set.range (DiscreteConvolution.intVec (d := d)) ↦
      f ((rangeIntVecEquiv d).symm x)) 2 ↔ Memℓp f 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp, memℓp_gen_iff hp]
  exact (rangeIntVecEquiv d).symm.summable_iff (f := fun k ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal)

private noncomputable def hilbertSeqRangeEquiv (d : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    HilbertSeq (Fin d → ℤ) H ≃ₗᵢ[ℂ]
      HilbertSeq (Set.range (DiscreteConvolution.intVec (d := d))) H where
  toFun := fun f ↦
    ⟨fun x ↦ f ((rangeIntVecEquiv d).symm x), memℓp_comp_rangeIntVecEquiv_symm.mpr (lp.memℓp f)⟩
  invFun := fun g ↦
    ⟨fun k ↦ g (rangeIntVecEquiv d k), memℓp_comp_rangeIntVecEquiv.mpr (lp.memℓp g)⟩
  left_inv := fun f ↦ lp.ext (funext fun k ↦ by
    dsimp only; rw [(rangeIntVecEquiv d).symm_apply_apply])
  right_inv := fun g ↦ lp.ext (funext fun x ↦ by
    dsimp only; rw [(rangeIntVecEquiv d).apply_symm_apply])
  map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl)
  map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl)
  norm_map' := fun f ↦ by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn hp.ne' (lp.norm_nonneg' _) (lp.norm_nonneg' _) ?_
    change (‖(⟨fun x ↦ f ((rangeIntVecEquiv d).symm x),
      memℓp_comp_rangeIntVecEquiv_symm.mpr (lp.memℓp f)⟩ :
        HilbertSeq (Set.range (DiscreteConvolution.intVec (d := d))) H)‖) ^ (2 : ℝ≥0∞).toReal =
      ‖f‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum (E := fun _ ↦ H) hp, lp.norm_rpow_eq_tsum (E := fun _ ↦ H) hp]
    exact (rangeIntVecEquiv d).symm.tsum_eq fun k ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal

private lemma hilbertSeqRangeEquiv_apply {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : HilbertSeq (Fin d → ℤ) H) (x : Set.range (DiscreteConvolution.intVec (d := d))) :
    hilbertSeqRangeEquiv d H f x = f ((rangeIntVecEquiv d).symm x) := rfl

private lemma hilbertSeqRangeEquiv_symm_apply {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : HilbertSeq (Set.range (DiscreteConvolution.intVec (d := d))) H) (k : Fin d → ℤ) :
    (hilbertSeqRangeEquiv d H).symm g k = g (rangeIntVecEquiv d k) := rfl

private lemma hilbertSeqRangeEquiv_symm_single {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (l : Fin d → ℤ) (v : H) :
    (hilbertSeqRangeEquiv d H).symm
      (InnerProductSpace.singleLpCLM (𝕜 := ℂ) (rangeIntVecEquiv d l) v) =
      InnerProductSpace.singleLpCLM (𝕜 := ℂ) l v := by
  classical
  ext k
  rw [hilbertSeqRangeEquiv_symm_apply]
  by_cases hkl : k = l
  · subst hkl; simp only [InnerProductSpace.singleLpCLM_apply_self]
  · have hne : rangeIntVecEquiv d k ≠ rangeIntVecEquiv d l :=
      fun h ↦ hkl ((rangeIntVecEquiv d).injective h)
    rw [InnerProductSpace.singleLpCLM_apply_ne hne, InnerProductSpace.singleLpCLM_apply_ne hkl]

private noncomputable def boundedOpRangeConj (d : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    BoundedHilbertSeqOp (Fin d → ℤ) H ≃⋆ₐ[ℂ]
      BoundedHilbertSeqOp (Set.range (DiscreteConvolution.intVec (d := d))) H :=
  (hilbertSeqRangeEquiv d H).conjStarAlgEquiv

private lemma norm_conjStarAlgEquiv_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) :
    ‖e.conjStarAlgEquiv T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.norm_map]
    exact (T.le_opNorm (e.symm y)).trans_eq (by rw [e.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hnorm : ‖T x‖ = ‖e.conjStarAlgEquiv T (e x)‖ := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply, e.norm_map]
    rw [hnorm]
    exact ((e.conjStarAlgEquiv T).le_opNorm (e x)).trans_eq (by rw [e.norm_map])

private lemma continuous_boundedOpRangeConj (d : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Continuous (boundedOpRangeConj d H) :=
  (AddMonoidHomClass.isometry_of_norm (boundedOpRangeConj d H).toAddMonoidHom fun T ↦
    norm_conjStarAlgEquiv_eq (hilbertSeqRangeEquiv d H) T).continuous

private lemma continuous_boundedOpRangeConj_symm (d : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Continuous (boundedOpRangeConj d H).symm :=
  (AddMonoidHomClass.isometry_of_norm (boundedOpRangeConj d H).symm.toAddMonoidHom fun S ↦ by
    change ‖(hilbertSeqRangeEquiv d H).conjStarAlgEquiv.symm S‖ = ‖S‖
    rw [LinearIsometryEquiv.symm_conjStarAlgEquiv]
    exact norm_conjStarAlgEquiv_eq (hilbertSeqRangeEquiv d H).symm S).continuous

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem opMatrix_boundedOpRangeConj (T : BoundedHilbertSeqOp (Fin d → ℤ) H)
    (k l : Fin d → ℤ) :
    InnerProductSpace.opMatrix (boundedOpRangeConj d H T) (rangeIntVecEquiv d k)
      (rangeIntVecEquiv d l) = InnerProductSpace.opMatrix T k l := by
  ext v
  rw [InnerProductSpace.opMatrix_apply, InnerProductSpace.opMatrix_apply]
  rw [boundedOpRangeConj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [hilbertSeqRangeEquiv_apply, (rangeIntVecEquiv d).symm_apply_apply,
    hilbertSeqRangeEquiv_symm_single]

private theorem opMatrix_boundedOpRangeConj_symm
    (S : BoundedHilbertSeqOp (Set.range (DiscreteConvolution.intVec (d := d))) H)
    (k l : Fin d → ℤ) :
    InnerProductSpace.opMatrix ((boundedOpRangeConj d H).symm S) k l =
      InnerProductSpace.opMatrix S (rangeIntVecEquiv d k) (rangeIntVecEquiv d l) := by
  have h := opMatrix_boundedOpRangeConj ((boundedOpRangeConj d H).symm S) k l
  rw [(boundedOpRangeConj d H).apply_symm_apply] at h
  exact h.symm

private noncomputable def baskakovRangeSolidMatrixAlgebra (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)] :
    SolidMatrixAlgebra (Set.range (DiscreteConvolution.intVec (d := d))) H where
  Carrier := BaskakovMatrix ν H
  toOp := (boundedOpRangeConj d H).toStarAlgHom.comp BaskakovMatrix.toOpStarAlgHom
  toOp_injective :=
    (boundedOpRangeConj d H).injective.comp BaskakovMatrix.toOpStarAlgHom_injective
  toOp_continuous :=
    (continuous_boundedOpRangeConj d H).comp BaskakovMatrix.continuous_toOpStarAlgHom
  solid a M hM := by
    let M0 : OpMatrix (Fin d → ℤ) H :=
      fun k l ↦ M (rangeIntVecEquiv d k) (rangeIntVecEquiv d l)
    have hM0 : ∀ k l : Fin d → ℤ, ‖M0 k l‖ ≤ ‖a.toMatrix k l‖ := fun k l ↦ by
      have h := hM (rangeIntVecEquiv d k) (rangeIntVecEquiv d l)
      change ‖M0 k l‖ ≤ ‖InnerProductSpace.opMatrix
        (boundedOpRangeConj d H
          (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H) a))
        (rangeIntVecEquiv d k) (rangeIntVecEquiv d l)‖ at h
      rwa [opMatrix_boundedOpRangeConj, BaskakovMatrix.toOpStarAlgHom_apply,
        BaskakovMatrix.opMatrix_toOp] at h
    let b : BaskakovMatrix ν H :=
      BaskakovMatrix.ofMatrix M0 ((baskakovENorm_mono ν hM0).trans_lt a.baskakovENorm_lt_top)
    refine ⟨b, funext₂ fun x y ↦ ?_, ?_⟩
    · have hbx := opMatrix_boundedOpRangeConj
        (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H) b)
        ((rangeIntVecEquiv d).symm x) ((rangeIntVecEquiv d).symm y)
      rw [(rangeIntVecEquiv d).apply_symm_apply, (rangeIntVecEquiv d).apply_symm_apply] at hbx
      change InnerProductSpace.opMatrix (boundedOpRangeConj d H
        (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H) b)) x y = M x y
      rw [hbx, BaskakovMatrix.toOpStarAlgHom_apply, BaskakovMatrix.opMatrix_toOp]
      simp only [b, M0, (rangeIntVecEquiv d).apply_symm_apply]
    · rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg a),
        BaskakovMatrix.ofReal_norm_eq_baskakovENorm, BaskakovMatrix.ofReal_norm_eq_baskakovENorm]
      exact baskakovENorm_mono ν hM0

private lemma baskakovRangeSolidMatrixAlgebra_toOp_eq (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)] (a : BaskakovMatrix ν H) :
    (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν).toOp a =
      boundedOpRangeConj d H (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H) a) := rfl

private lemma baskakovRangeSolidMatrixAlgebra_mat_apply (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)]
    (a : (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν).Carrier) (k l : Fin d → ℤ) :
    (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν).mat a
        (rangeIntVecEquiv d k) (rangeIntVecEquiv d l) =
      (a : BaskakovMatrix ν H).toMatrix k l := by
  let aB : BaskakovMatrix ν H := a
  change (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν).mat aB
      (rangeIntVecEquiv d k) (rangeIntVecEquiv d l) = aB.toMatrix k l
  rw [SolidMatrixAlgebra.mat_apply]
  change InnerProductSpace.opMatrix
    ((baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν).toOp aB)
    (rangeIntVecEquiv d k) (rangeIntVecEquiv d l) = aB.toMatrix k l
  rw [baskakovRangeSolidMatrixAlgebra_toOp_eq,
    opMatrix_boundedOpRangeConj, BaskakovMatrix.toOpStarAlgHom_apply,
    BaskakovMatrix.opMatrix_toOp]

/-- Solid unital Banach `⋆`-algebra realization of the anisotropic Baskakov algebra
`C_{ν, α}(ℤ^d; B(H))`. -/
def anisotropicBaskakovAlgebra (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)] (α : Fin d → ℕ) :
    SolidMatrixAlgebra (Fin d → ℤ) H where
  Carrier :=
    (AnisotropicSolidAlgebra (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν) α).Carrier
  toOp := (boundedOpRangeConj d H).symm.toStarAlgHom.comp
    (AnisotropicSolidAlgebra (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν) α).toOp
  toOp_injective := (boundedOpRangeConj d H).symm.injective.comp
    (AnisotropicSolidAlgebra
      (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν) α).toOp_injective
  toOp_continuous := (continuous_boundedOpRangeConj_symm d H).comp
    (AnisotropicSolidAlgebra
      (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν) α).toOp_continuous
  solid a M hM := by
    let 𝒜0 := baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν
    let 𝒜 := AnisotropicSolidAlgebra 𝒜0 α
    let M_range : OpMatrix (Set.range (DiscreteConvolution.intVec (d := d))) H :=
      fun x y ↦ M ((rangeIntVecEquiv d).symm x) ((rangeIntVecEquiv d).symm y)
    have hM_range : ∀ x y, ‖M_range x y‖ ≤ ‖InnerProductSpace.opMatrix (𝒜.toOp a) x y‖ :=
      fun x y ↦ by
        have h := hM ((rangeIntVecEquiv d).symm x) ((rangeIntVecEquiv d).symm y)
        change ‖M ((rangeIntVecEquiv d).symm x) ((rangeIntVecEquiv d).symm y)‖ ≤
          ‖InnerProductSpace.opMatrix ((boundedOpRangeConj d H).symm (𝒜.toOp a))
            ((rangeIntVecEquiv d).symm x) ((rangeIntVecEquiv d).symm y)‖ at h
        rw [opMatrix_boundedOpRangeConj_symm, (rangeIntVecEquiv d).apply_symm_apply,
          (rangeIntVecEquiv d).apply_symm_apply] at h
        exact h
    obtain ⟨b, hbM, hbnorm⟩ := 𝒜.solid a M_range hM_range
    refine ⟨b, funext₂ fun k l ↦ ?_, hbnorm⟩
    change InnerProductSpace.opMatrix ((boundedOpRangeConj d H).symm (𝒜.toOp b)) k l = M k l
    rw [opMatrix_boundedOpRangeConj_symm]
    have hxy := congrFun (congrFun hbM (rangeIntVecEquiv d k)) (rangeIntVecEquiv d l)
    simpa only [M_range, (rangeIntVecEquiv d).symm_apply_apply] using hxy

private lemma anisotropicBaskakovAlgebra_mem_iff
    (ν : EuclideanSpace ℝ (Fin d) → ℝ) [Fact (∀ x, 0 < ν x)]
    [Fact (WeightSpace.IsSubmultWeight ν)] [Fact (WeightSpace.IsSymmWeight ν)]
    (α : Fin d → ℕ) (T : BoundedHilbertSeqOp (Fin d → ℤ) H) :
    T ∈ (anisotropicBaskakovAlgebra (d := d) (H := H) ν α).toStarSubalgebra ↔
      boundedOpRangeConj d H T ∈
        (AnisotropicSolidAlgebra
          (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν) α).toStarSubalgebra := by
  rw [(anisotropicBaskakovAlgebra (d := d) (H := H) ν α).mem_toStarSubalgebra_iff,
    (AnisotropicSolidAlgebra (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν)
      α).mem_toStarSubalgebra_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have ha' : (boundedOpRangeConj d H).symm
        ((AnisotropicSolidAlgebra (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν)
          α).toOp a) = T := ha
    simpa only [← ha'] using ((boundedOpRangeConj d H).apply_symm_apply _).symm
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change (boundedOpRangeConj d H).symm
      ((AnisotropicSolidAlgebra (baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν)
        α).toOp a) = T
    rw [ha, (boundedOpRangeConj d H).symm_apply_apply]

/-- **Corollary 6.6**: for any positive, submultiplicative, symmetric
weight `ν` on `ℝ^d` satisfying the GRS condition and any `α : Fin d → ℕ`, the anisotropic
Baskakov–Gohberg–Sjöstrand class of matrices satisfying
`∑_{l ∈ ℤ^d} (∏_j (1 + |l_j|)^{α_j}) * (sup_{k ∈ ℤ^d} ‖A_{k, k-l}‖) * ν(l) < ∞`
is a solid unital Banach `⋆`-algebra (`anisotropicBaskakovAlgebra`), forms a Wiener pair in
`B(ℓ²(ℤ^d; H))`, and is symmetric. -/
theorem anisotropicCv {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)] (hgrs : WeightSpace.HasGRSCondition ν)
    (α : Fin d → ℕ) :
    IsWienerPair (anisotropicBaskakovAlgebra (d := d) (H := H) ν α).toOp.toAlgHom ∧
      IsSymmetricStarAlgebra (anisotropicBaskakovAlgebra (d := d) (H := H) ν α).Carrier ∧
      (∀ a : (anisotropicBaskakovAlgebra (d := d) (H := H) ν α).Carrier,
        spectrum ℂ ((anisotropicBaskakovAlgebra (d := d) (H := H) ν α).toOp a) =
          spectrum ℂ a) ∧
      (∀ T : BoundedHilbertSeqOp (Fin d → ℤ) H,
        T ∈ (anisotropicBaskakovAlgebra (d := d) (H := H) ν α).toStarSubalgebra ↔
          (∑' l : Fin d → ℤ,
            ENNReal.ofReal (∏ j : Fin d, (1 + |(l j : ℝ)|) ^ α j) *
              baskakovDiagENorm (InnerProductSpace.opMatrix T) l *
              ENNReal.ofReal (ν (DiscreteConvolution.intVec l))) < ∞) := by
  let 𝒜0 := baskakovRangeSolidMatrixAlgebra (d := d) (H := H) ν
  let 𝒜 := AnisotropicSolidAlgebra 𝒜0 α
  let conj := boundedOpRangeConj d H
  have hW_bask : IsWienerPair
      (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H)).toAlgHom :=
    baskakov_isWienerPair hgrs
  have hW0 : IsWienerPair 𝒜0.toOp.toAlgHom := by
    rw [isWienerPair_iff] at hW_bask ⊢
    refine ⟨𝒜0.toOp_injective, fun a ha ↦ ?_⟩
    apply hW_bask.2 a
    have heq : conj.symm (𝒜0.toOp a) =
        BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H) a :=
      conj.symm_apply_apply (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H) a)
    exact heq ▸ ha.map conj.symm.toRingHom
  have hmain := anisotropicA 𝒜0 hW0 α
  have hW_aniso : IsWienerPair
      (anisotropicBaskakovAlgebra (d := d) (H := H) ν α).toOp.toAlgHom := by
    have heq : (anisotropicBaskakovAlgebra (d := d) (H := H) ν α).toOp.toAlgHom =
        conj.symm.toAlgEquiv.toAlgHom.comp 𝒜.toOp.toAlgHom := by
      ext1 a; rfl
    rw [heq]
    have hconj_W : IsWienerPair conj.symm.toAlgEquiv.toAlgHom := by
      rw [isWienerPair_iff]
      refine ⟨conj.symm.injective, fun x hx ↦ ?_⟩
      change IsUnit (conj.symm x) at hx
      have hx' : IsUnit (conj (conj.symm x)) := hx.map conj.toRingHom
      rwa [conj.apply_symm_apply] at hx'
    exact hconj_W.comp hmain.1
  have hsym : IsSymmetricStarAlgebra
      (anisotropicBaskakovAlgebra (d := d) (H := H) ν α).Carrier := by
    change IsSymmetricStarAlgebra 𝒜.Carrier
    exact hmain.2.1
  have hspec : ∀ a : (anisotropicBaskakovAlgebra (d := d) (H := H) ν α).Carrier,
      spectrum ℂ ((anisotropicBaskakovAlgebra (d := d) (H := H) ν α).toOp a) =
        spectrum ℂ a := ((isWienerPair_iff_spectrum_eq _).mp hW_aniso).2
  refine ⟨hW_aniso, hsym, hspec, fun T ↦ ?_⟩
  have hfactor (l : Fin d → ℤ) (k : Fin d → ℤ) :
      anisoFactor α (rangeIntVecEquiv d k) (rangeIntVecEquiv d (k - l)) =
        ∏ j : Fin d, (1 + |(l j : ℝ)|) ^ α j := by
    rw [anisoFactor_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [rangeIntVecEquiv_apply, rangeIntVecEquiv_apply, DiscreteConvolution.intVec_apply,
      DiscreteConvolution.intVec_apply, Pi.sub_apply]
    push_cast
    rw [show (k j : ℝ) - ((k j : ℝ) - (l j : ℝ)) = (l j : ℝ) by ring]
  have hprod_eq (M : OpMatrix (Fin d → ℤ) H) :
      (∑' l : Fin d → ℤ,
        ENNReal.ofReal (∏ j : Fin d, (1 + |(l j : ℝ)|) ^ α j) *
          baskakovDiagENorm M l *
          ENNReal.ofReal (ν (DiscreteConvolution.intVec l))) =
        baskakovENorm ν (fun k m ↦
          ((∏ j : Fin d, (1 + |((k - m) j : ℝ)|) ^ α j : ℝ) : ℂ) • M k m) := by
    rw [baskakovENorm_def]
    refine tsum_congr fun l ↦ ?_
    congr 1
    rw [baskakovDiagENorm_def, baskakovDiagENorm_def, ENNReal.mul_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [sub_sub_cancel, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _),
      ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _)]
  rw [anisotropicBaskakovAlgebra_mem_iff, mem_anisotropicSolidAlgebra_iff]
  constructor
  · rintro ⟨a, haT, w, hw⟩
    let aB : BaskakovMatrix ν H := a
    let wB : BaskakovMatrix ν H := w
    have hnorm_eq : (∑' l : Fin d → ℤ,
        ENNReal.ofReal (∏ j : Fin d, (1 + |(l j : ℝ)|) ^ α j) *
          baskakovDiagENorm (InnerProductSpace.opMatrix T) l *
          ENNReal.ofReal (ν (DiscreteConvolution.intVec l))) =
        baskakovENorm ν wB.toMatrix := by
      rw [hprod_eq]
      congr 1; funext k l
      have hwk := hw (rangeIntVecEquiv d k) (rangeIntVecEquiv d l)
      rw [baskakovRangeSolidMatrixAlgebra_mat_apply ν w,
        baskakovRangeSolidMatrixAlgebra_mat_apply ν a] at hwk
      have hfk : anisoFactor α (rangeIntVecEquiv d k) (rangeIntVecEquiv d l) =
          ∏ j : Fin d, (1 + |((k - l) j : ℝ)|) ^ α j := by
        simpa only [sub_sub_cancel] using hfactor (k - l) k
      have hmat : InnerProductSpace.opMatrix T k l = aB.toMatrix k l := by
        rw [← opMatrix_boundedOpRangeConj T k l, ← haT, ← 𝒜0.mat_apply,
          baskakovRangeSolidMatrixAlgebra_mat_apply ν a]
      rw [hmat, ← hfk]
      exact hwk.symm
    rw [hnorm_eq]; exact wB.baskakovENorm_lt_top
  · intro hlt
    have hT_lt : baskakovENorm ν (InnerProductSpace.opMatrix T) < ∞ := by
      refine lt_of_le_of_lt ?_ hlt
      rw [baskakovENorm_def]
      refine tsum_le_tsum fun l ↦ ?_
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (∏ j : Fin d, (1 + |(l j : ℝ)|) ^ α j) := by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        exact Finset.prod_induction (fun j ↦ (1 + |(l j : ℝ)|) ^ α j) (fun r ↦ 1 ≤ r)
          (fun _ _ ha hb ↦ by nlinarith) le_rfl
          fun j _ ↦ one_le_pow₀ (by linarith [abs_nonneg (l j : ℝ)])
      calc baskakovDiagENorm (InnerProductSpace.opMatrix T) l *
            ENNReal.ofReal (ν (DiscreteConvolution.intVec l))
          = 1 * baskakovDiagENorm (InnerProductSpace.opMatrix T) l *
              ENNReal.ofReal (ν (DiscreteConvolution.intVec l)) := by rw [one_mul]
        _ ≤ ENNReal.ofReal (∏ j : Fin d, (1 + |(l j : ℝ)|) ^ α j) *
              baskakovDiagENorm (InnerProductSpace.opMatrix T) l *
              ENNReal.ofReal (ν (DiscreteConvolution.intVec l)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 bot_le) bot_le
    let a0 : 𝒜0.Carrier := BaskakovMatrix.ofMatrix (InnerProductSpace.opMatrix T) hT_lt
    have ha0_op : 𝒜0.toOp a0 = conj T := by
      change conj (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H) a0) = conj T
      congr 1; apply InnerProductSpace.eq_of_opMatrix_eq; funext k l
      rw [BaskakovMatrix.toOpStarAlgHom_apply, BaskakovMatrix.opMatrix_toOp]
    let W_mat : OpMatrix (Fin d → ℤ) H :=
      fun k l ↦ ((∏ j : Fin d, (1 + |((k - l) j : ℝ)|) ^ α j : ℝ) : ℂ) •
        InnerProductSpace.opMatrix T k l
    have hW_lt : baskakovENorm ν W_mat < ∞ := by rwa [← hprod_eq]
    let w : 𝒜0.Carrier := BaskakovMatrix.ofMatrix W_mat hW_lt
    have hw : ∀ x y, 𝒜0.mat w x y = (anisoFactor α x y : ℂ) • 𝒜0.mat a0 x y := fun x y ↦ by
      let kx := (rangeIntVecEquiv d).symm x
      let ky := (rangeIntVecEquiv d).symm y
      have hxk : x = rangeIntVecEquiv d kx := ((rangeIntVecEquiv d).apply_symm_apply x).symm
      have hyk : y = rangeIntVecEquiv d ky := ((rangeIntVecEquiv d).apply_symm_apply y).symm
      rw [hxk, hyk, baskakovRangeSolidMatrixAlgebra_mat_apply ν w,
        baskakovRangeSolidMatrixAlgebra_mat_apply ν a0]
      have hfk : anisoFactor α (rangeIntVecEquiv d kx) (rangeIntVecEquiv d ky) =
          ∏ j : Fin d, (1 + |((kx - ky) j : ℝ)|) ^ α j := by
        simpa only [sub_sub_cancel] using hfactor (kx - ky) kx
      rw [hfk]
    exact ⟨a0, ha0_op, w, hw⟩

end BaskakovAnisotropic

end AnisotropicCorollaries

end Papers.arxiv_2407_16416
