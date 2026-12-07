module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengtang Tan, Shouchuan Zhang,
   "Classification of quasi-affine Generalized Dynkin Diagrams with Rank 3 and Rank 2",
   arXiv:2406.12867 (v1), https://arxiv.org/abs/2406.12867. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12867.Part3_Rank2SporadicAndClassical

import Mathlib.Tactic.Group

/-!
# Section 5 Appendix: Omitting One Vertex in Rank-3 GDDs (`arXiv:2406.12867`)

Formalizes all 26 vertex-omission theorems (22 linear chains and 4 three-cycles, covering 48
individual sub-diagram classifications) in Section 5 (`Appendix: Omitting one vertex in GDDs with
rank 3`, `main.tex` L167787–167858) of Tan and Zhang (`arXiv:2406.12867v1`) for the chambers of
Rows 7, 9, 13, 15, 16, 17, and 18 of Heckenberger's Table 2. Every theorem is proved unconditionally
under standard Lean axioms alone (`0` megatheorems).
-/

public section

open scoped Matrix
open NicholsAlgebra
open NicholsAlgebra.GeneralizedDynkinDiagram
open PaperLib.NicholsAlgebra
open PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

namespace Papers.arxiv_2406_12867

/-! ### 1. Reusable rank-2 target-class recognition lemmas for `mkFin2` -/

private lemma mkFin2_swap_isIso {K : Type*} [CommRing K] (d₀ e d₁ : Kˣ) :
    (mkFin2 d₀ e d₁).IsIso (mkFin2 d₁ e d₀) := by
  rw [isIso_mkFin2_iff]
  exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

private lemma isClassicalType7GDD_mkFin2_of_hold {K : Type*} [Field K] {d₀ e d₁ : Kˣ}
    (he : e ≠ 1) (h0 : d₀ * e = 1 ∨ d₀ = -1) (h1 : d₁ * e = 1 ∨ d₁ = -1) :
    IsClassicalType7GDD (mkFin2 d₀ e d₁) := by
  rw [isClassicalType7GDD_fin2_iff_isSimpleChainGDD, isSimpleChainGDD_iff, isSimpleChain_iff]
  have hc : (mkFin2 d₀ e d₁).IsConnected := (isConnected_mkFin2_iff d₀ e d₁).mpr he
  refine ⟨(isLabelledChain_fin2_iff_isConnected _).mpr hc, fun k ↦ ?_⟩
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl
  · rw [simpleChainVertexCond_fin2_zero_iff, mkFin2_vertexLabel_zero, mkFin2_edgeLabel_zero_one]
    exact h0
  · rw [simpleChainVertexCond_fin2_one_iff, mkFin2_vertexLabel_one, mkFin2_edgeLabel_zero_one]
    exact h1

private lemma prim3_sq_ne_one {K : Type*} [Field K] {ζ : Kˣ} (hζ : IsPrimRoot 3 ζ) :
    (ζ : K) ^ 2 ≠ 1 := by
  intro hsq
  have hprim := isPrimRoot_iff.mp hζ
  have hdvd : 3 ∣ 2 := hprim.dvd_of_pow_eq_one 2 hsq
  omega

private lemma prim3_ne_one {K : Type*} [CommRing K] {ζ : Kˣ} (hζ : IsPrimRoot 3 ζ) :
    ζ ≠ 1 := by
  intro h1
  exact (isPrimRoot_iff.mp hζ).ne_one (by decide) (by simpa using congrArg Units.val h1)

private lemma prim6_sq_ne_one {K : Type*} [Field K] {q : Kˣ} (hq : IsPrimRoot 6 q) :
    (q : K) ^ 2 ≠ 1 := by
  intro hsq
  have hdvd : 6 ∣ 2 := (isPrimRoot_iff.mp hq).dvd_of_pow_eq_one 2 hsq
  omega

private lemma prim6_ne_one {K : Type*} [CommRing K] {q : Kˣ} (hq : IsPrimRoot 6 q) :
    q ≠ 1 := by
  intro h1
  exact (isPrimRoot_iff.mp hq).ne_one (by decide) (by simpa using congrArg Units.val h1)

private lemma neg_one_ne_one_units {K : Type*} [Field K] [CharZero K] :
    (-1 : Kˣ) ≠ 1 := by
  intro h
  have hv : (-1 : K) = 1 := by simpa using congrArg Units.val h
  norm_num at hv

private lemma neg_prim3_ne_one {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) : -ζ ≠ 1 := by
  intro h
  have h1 : ζ = -1 := neg_eq_iff_eq_neg.mp h
  have hcube := (isPrimRoot_iff.mp hζ).pow_eq_one
  have hv : (ζ : K) = -1 := by simpa using congrArg Units.val h1
  rw [hv] at hcube
  norm_num at hcube

private lemma neg_prim3_cube_ne_one {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) : ((-ζ : Kˣ) : K) ^ 3 ≠ 1 := by
  intro h
  have hcube := (isPrimRoot_iff.mp hζ).pow_eq_one
  have hneg : (-(ζ : K)) ^ 3 = -((ζ : K) ^ 3) := by ring
  push_cast at h
  rw [hneg, hcube] at h
  norm_num at h

private lemma isRow6GDD1_mkFin2_neg_one {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) : IsRow6GDD1 (mkFin2 ζ (-1) (-1)) := by
  rw [isRow6GDD1_iff, isTableA1Row6_def]
  refine ⟨ζ, -1, isPrimRoot_iff.mp hζ, neg_one_ne_one_units, ?_, ?_⟩
  · norm_num
  · have hinv : (-1 : Kˣ)⁻¹ = -1 := Units.ext (by norm_num)
    rw [hinv]
    exact IsIso.refl _

private lemma isRow6GDD1_mkFin2_neg_zeta {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) : IsRow6GDD1 (mkFin2 ζ (-ζ)⁻¹ (-ζ)) := by
  rw [isRow6GDD1_iff, isTableA1Row6_def]
  exact ⟨ζ, -ζ, isPrimRoot_iff.mp hζ, neg_prim3_ne_one hζ, neg_prim3_cube_ne_one hζ,
    IsIso.refl _⟩

/-! ### 2. Linear-chain rank-3 omissions (`main.tex` L167793–167846) -/

/-- **Row 7, GDD 1 (`main.tex` L167793)**: omitting vertex 1 (`0`) yields GDD 1 of Row 11, and
omitting vertex 3 (`2`) yields Type 7. -/
theorem appendix_row7_gdd1_omit {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    let D : GDD 3 K := mkChain3 (-1) q⁻¹ q (q⁻¹ ^ 3) (q ^ 3)
    D.omitVertex 0 = mkFin2 q (q⁻¹ ^ 3) (q ^ 3) ∧
      IsRow11GDD1 (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) q⁻¹ q ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  have hq1 : q ≠ 1 := fun h ↦ hq2 (by rw [h, Units.val_one, one_pow])
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isRow11GDD1_iff, isTableA1Row11_def]
    exact ⟨q, hq2, hq3, IsIso.refl _⟩
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr hq1)
      (Or.inr rfl) (Or.inl (mul_inv_cancel q))

/-- **Row 7, GDD 2 (`main.tex` L167796)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is Type 7. -/
theorem appendix_row7_gdd2_omit {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    let D : GDD 3 K := mkChain3 (-1) q (-1) (q⁻¹ ^ 3) (q ^ 3)
    D.omitVertex 0 = mkFin2 (-1) (q⁻¹ ^ 3) (q ^ 3) ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) q (-1) ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  have hq1 : q ≠ 1 := fun h ↦ hq2 (by rw [h, Units.val_one, one_pow])
  have hq3_inv : q⁻¹ ^ 3 ≠ 1 := by
    intro h1
    rw [inv_pow, inv_eq_one] at h1
    exact hq3 (by simpa using congrArg Units.val h1)
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold hq3_inv (Or.inr rfl) (Or.inl (by group))
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold hq1 (Or.inr rfl) (Or.inr rfl)

/-- **Row 7, GDD 4 (`main.tex` L167799)**: omitting vertex 1 (`0`) is Type 3, and omitting vertex 3
(`2`) is Type 7. -/
theorem appendix_row7_gdd4_omit {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    let D : GDD 3 K := mkChain3 (q ^ 3) (q⁻¹ ^ 3) (-1) (q ^ 2) (-q⁻¹)
    D.omitVertex 0 = mkFin2 (-1) (q ^ 2) (-q⁻¹) ∧
      IsClassicalType3GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (q ^ 3) (q⁻¹ ^ 3) (-1) ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  have hq3_inv : q⁻¹ ^ 3 ≠ 1 := by
    intro h1
    rw [inv_pow, inv_eq_one] at h1
    exact hq3 (by simpa using congrArg Units.val h1)
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isClassicalType3GDD_iff, isClassicalType3_def]
    refine ⟨by decide, q, {0}, hq2, ?_⟩
    rw [chainAttachRight_fin2_eq_mkFin2]
    simpa using IsIso.refl (mkFin2 (-1) (q ^ 2) (-q⁻¹))
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold hq3_inv (Or.inl (by group)) (Or.inr rfl)

/-- **Row 9, GDD 1 (`main.tex` L167802)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is Type 7. -/
theorem appendix_row9_gdd1_omit {K : Type*} [Field K] {q r : Kˣ}
    (hq : q ≠ 1) (hr : r ≠ 1) :
    let D : GDD 3 K := mkChain3 q q⁻¹ (-1) r⁻¹ r
    D.omitVertex 0 = mkFin2 (-1) r⁻¹ r ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 q q⁻¹ (-1) ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr hr)
      (Or.inr rfl) (Or.inl (mul_inv_cancel r))
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr hq)
      (Or.inl (mul_inv_cancel q)) (Or.inr rfl)

/-- **Row 13, GDD 1 (`main.tex` L167805)**: for `q ∈ R_3 ∪ R_6`, omitting vertex 1 (`0`) is Type 2,
and omitting vertex 3 (`2`) is Type 7. -/
theorem appendix_row13_gdd1_omit {K : Type*} [Field K] {q : Kˣ}
    (hq : IsPrimRoot 3 q ∨ IsPrimRoot 6 q) :
    let D : GDD 3 K := mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (-1)
    D.omitVertex 0 = mkFin2 q (q⁻¹ ^ 2) (-1) ∧
      IsClassicalType2GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 q q⁻¹ q ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  have hq2 : (q : K) ^ 2 ≠ 1 := hq.elim prim3_sq_ne_one prim6_sq_ne_one
  have hq1 : q ≠ 1 := hq.elim prim3_ne_one prim6_ne_one
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isClassicalType2GDD_fin2_iff]
    exact ⟨q, hq2, Or.inr (mkFin2_swap_isIso _ _ _)⟩
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr hq1)
      (Or.inl (mul_inv_cancel q)) (Or.inl (mul_inv_cancel q))

/-- **Row 13, GDD 2 (`main.tex` L167808)**: omitting vertex 1 (`0`) is Type 3 (`q ∈ R_3 ∪ R_6`),
while omitting vertex 3 (`2`) is Type 3 when `q ∈ R_3` and Type 4 when `q ∈ R_6`. -/
theorem appendix_row13_gdd2_omit {K : Type*} [Field K] [CharZero K] (q : Kˣ) :
    let D : GDD 3 K := mkChain3 q q⁻¹ (-q⁻¹) (q ^ 2) (-1)
    D.omitVertex 0 = mkFin2 (-q⁻¹) (q ^ 2) (-1) ∧
      D.omitVertex 2 = mkFin2 q q⁻¹ (-q⁻¹) ∧
      ((IsPrimRoot 3 q ∨ IsPrimRoot 6 q) → IsClassicalType3GDD (D.omitVertex 0)) ∧
      (IsPrimRoot 3 q → IsClassicalType3GDD (D.omitVertex 2)) ∧
      (IsPrimRoot 6 q → IsClassicalType4GDD (D.omitVertex 2)) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, mkChain3_omitVertex_two _ _ _ _ _, ?_, ?_, ?_⟩
  · intro hq
    have hq2 : (q : K) ^ 2 ≠ 1 := hq.elim prim3_sq_ne_one prim6_sq_ne_one
    rw [mkChain3_omitVertex_zero, isClassicalType3GDD_iff, isClassicalType3_def]
    refine ⟨by decide, q, {0}, hq2, ?_⟩
    rw [chainAttachRight_fin2_eq_mkFin2]
    simpa using mkFin2_swap_isIso (-q⁻¹) (q ^ 2) (-1)
  · intro hq3
    have hcube : q ^ 3 = 1 := Units.ext (by simpa using (isPrimRoot_iff.mp hq3).pow_eq_one)
    have hq_inv_sq : q⁻¹ ^ 2 = q := by
      calc
        q⁻¹ ^ 2 = q ^ 3 * q⁻¹ ^ 2 := by rw [hcube, one_mul]
        _ = q := by group
    have hq_sq : q ^ 2 = q⁻¹ := by
      calc
        q ^ 2 = q ^ 3 * q⁻¹ := by group
        _ = q⁻¹ := by rw [hcube, one_mul]
    rw [mkChain3_omitVertex_two, isClassicalType3GDD_iff, isClassicalType3_def]
    refine ⟨by decide, q, ∅, prim3_sq_ne_one hq3, ?_⟩
    rw [chainAttachRight_fin2_eq_mkFin2]
    simpa [hq_inv_sq, hq_sq] using IsIso.refl (mkFin2 q q⁻¹ (-q⁻¹))
  · intro hq6
    have hp6 := isPrimRoot_iff.mp hq6
    have hq3_sq : ((q : K) ^ 3) ^ 2 = 1 := by
      rw [← pow_mul]
      exact hp6.pow_eq_one
    have hq3_ne1 : (q : K) ^ 3 ≠ 1 := hp6.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hq3_eq : (q : K) ^ 3 = -1 := (sq_eq_one_iff.mp hq3_sq).resolve_left hq3_ne1
    set r : Kˣ := -q⁻¹
    have hr3 : IsPrimRoot 3 r := by
      rw [isPrimRoot_iff, IsPrimitiveRoot.iff_def]
      refine ⟨?_, fun l hl ↦ ?_⟩
      · have hval : (r : K) ^ 3 = (-((q⁻¹ : Kˣ) : K)) ^ 3 := rfl
        rw [hval]
        have hinv3 : ((q⁻¹ : Kˣ) : K) ^ 3 = ((q : K) ^ 3)⁻¹ := by simp [inv_pow]
        have hneg3 : (-((q⁻¹ : Kˣ) : K)) ^ 3 = -(((q⁻¹ : Kˣ) : K) ^ 3) := by ring
        rw [hneg3, hinv3, hq3_eq]
        norm_num
      · by_contra hndvd
        have hrem : l % 3 = 1 ∨ l % 3 = 2 := by omega
        have hr_cube : (r : K) ^ 3 = 1 := by
          have hinv3 : ((q⁻¹ : Kˣ) : K) ^ 3 = ((q : K) ^ 3)⁻¹ := by simp [inv_pow]
          have hneg3 : (-((q⁻¹ : Kˣ) : K)) ^ 3 = -(((q⁻¹ : Kˣ) : K) ^ 3) := by ring
          calc
            (r : K) ^ 3 = (-((q⁻¹ : Kˣ) : K)) ^ 3 := rfl
            _ = -(((q⁻¹ : Kˣ) : K) ^ 3) := hneg3
            _ = 1 := by rw [hinv3, hq3_eq]; norm_num
        have hdiv_mod : (r : K) ^ l = (r : K) ^ (l % 3) := by
          conv_lhs => rw [← Nat.div_add_mod l 3]
          rw [pow_add, pow_mul, hr_cube, one_pow, one_mul]
        rw [hdiv_mod] at hl
        rcases hrem with h1 | h2
        · rw [h1, pow_one] at hl
          have hqm1 : (q : K) = -1 := by
            have hru : r = 1 := Units.ext hl
            have hqi : q⁻¹ = -1 := by
              calc
                q⁻¹ = -r := Units.ext (by simp [r])
                _ = -1 := by rw [hru]
            have hqu : q = -1 := by
              calc
                q = (q⁻¹)⁻¹ := (inv_inv q).symm
                _ = -1 := by rw [hqi]; exact Units.ext (by norm_num)
            exact congrArg Units.val hqu
          have hq2 : (q : K) ^ 2 = 1 := by rw [hqm1]; norm_num
          exact prim6_sq_ne_one hq6 hq2
        · rw [h2] at hl
          have hr2 : (r : K) ^ 2 = ((q⁻¹ : Kˣ) : K) ^ 2 := by
            change (-((q⁻¹ : Kˣ) : K)) ^ 2 = _
            ring
          rw [hr2] at hl
          have hqu2 : q⁻¹ ^ 2 = 1 := Units.ext (by simpa using hl)
          rw [inv_pow, inv_eq_one] at hqu2
          exact prim6_sq_ne_one hq6 (by simpa using congrArg Units.val hqu2)
    rw [mkChain3_omitVertex_two, isClassicalType4GDD_fin2_iff]
    refine ⟨r, hr3, Or.inl ?_⟩
    have h1 : -r⁻¹ = q := Units.ext (by simp [r])
    have h2 : -r = q⁻¹ := Units.ext (by simp [r])
    rw [h1, h2]
    exact IsIso.refl _

/-- **Row 15, GDD 1 (`main.tex` L167811)**: omitting vertex 1 (`0`) is Type 3, and omitting vertex 3
(`2`) is Type 7. -/
theorem appendix_row15_gdd1_omit {K : Type*} [Field K] {q : Kˣ} (hq : IsPrimRoot 3 q) :
    let D : GDD 3 K := mkChain3 (-1) q⁻¹ q (q⁻¹ ^ 2) (-1)
    D.omitVertex 0 = mkFin2 q (q⁻¹ ^ 2) (-1) ∧
      IsClassicalType3GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) q⁻¹ q ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isClassicalType3GDD_fin2_iff_isClassicalType2GDD,
      isClassicalType2GDD_fin2_iff]
    exact ⟨q, prim3_sq_ne_one hq, Or.inr (mkFin2_swap_isIso _ _ _)⟩
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (prim3_ne_one hq))
      (Or.inr rfl) (Or.inl (mul_inv_cancel q))

/-- **Row 15, GDD 2 (`main.tex` L167815)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is Type 7. -/
theorem appendix_row15_gdd2_omit {K : Type*} [Field K] {q : Kˣ} (hq : IsPrimRoot 3 q) :
    let D : GDD 3 K := mkChain3 (-1) q (-1) (q⁻¹ ^ 2) (-1)
    D.omitVertex 0 = mkFin2 (-1) (q⁻¹ ^ 2) (-1) ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) q (-1) ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  have hqinv2 : q⁻¹ ^ 2 ≠ 1 := by
    intro h1
    rw [inv_pow, inv_eq_one] at h1
    exact prim3_sq_ne_one hq (by simpa using congrArg Units.val h1)
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold hqinv2 (Or.inr rfl) (Or.inr rfl)
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (prim3_ne_one hq) (Or.inr rfl) (Or.inr rfl)

/-- **Row 15, GDD 4 (`main.tex` L167818)**: omitting vertex 1 (`0`) is Type 3, and omitting vertex 3
(`2`) is Type 3. -/
theorem appendix_row15_gdd4_omit {K : Type*} [Field K] {q : Kˣ} (hq : IsPrimRoot 3 q) :
    let D : GDD 3 K := mkChain3 (-1) (q ^ 2) (-q⁻¹) (q ^ 2) (-1)
    D.omitVertex 0 = mkFin2 (-q⁻¹) (q ^ 2) (-1) ∧
      IsClassicalType3GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) (q ^ 2) (-q⁻¹) ∧
      IsClassicalType3GDD (D.omitVertex 2) := by
  intro D
  have hq2 := prim3_sq_ne_one hq
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isClassicalType3GDD_iff, isClassicalType3_def]
    refine ⟨by decide, q, {0}, hq2, ?_⟩
    rw [chainAttachRight_fin2_eq_mkFin2]
    simpa using mkFin2_swap_isIso (-q⁻¹) (q ^ 2) (-1)
  · rw [mkChain3_omitVertex_two, isClassicalType3GDD_iff, isClassicalType3_def]
    refine ⟨by decide, q, {0}, hq2, ?_⟩
    rw [chainAttachRight_fin2_eq_mkFin2]
    simpa using IsIso.refl (mkFin2 (-1) (q ^ 2) (-q⁻¹))

/-- **Row 16, GDD 1 (`main.tex` L167820)**: under the `ζ ∈ R_3` parameterization matching `L167824–
167826`, omitting vertex 1 (`0`) is GDD 1 of Row 6 (with `q = -ζ ∈ R_6`, `ξ = ζ ∈ R_3`), and
omitting vertex 3 (`2`) is Type 7. -/
theorem appendix_row16_gdd1_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 (-1) ζ⁻¹ ζ (-ζ)⁻¹ (-ζ)
    D.omitVertex 0 = mkFin2 ζ (-ζ)⁻¹ (-ζ) ∧
      IsRow6GDD1 (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) ζ⁻¹ ζ ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isRow6GDD1_mkFin2_neg_zeta hζ
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (prim3_ne_one hζ))
      (Or.inr rfl) (Or.inl (mul_inv_cancel ζ))

/-- **Row 16, GDD 2 (`main.tex` L167822)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is Type 7. -/
theorem appendix_row16_gdd2_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 (-1) ζ (-1) (-ζ)⁻¹ (-ζ)
    D.omitVertex 0 = mkFin2 (-1) (-ζ)⁻¹ (-ζ) ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) ζ (-1) ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (neg_prim3_ne_one hζ))
      (Or.inr rfl) (Or.inl (mul_inv_cancel (-ζ)))
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (prim3_ne_one hζ) (Or.inr rfl) (Or.inr rfl)

/-- **Row 16, GDD 4 (`main.tex` L167824)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is GDD 1 of Row 6 (`q = -1`, `ξ = ζ`). -/
theorem appendix_row16_gdd4_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 ζ (-1) (-1) (-ζ)⁻¹ (-ζ)
    D.omitVertex 0 = mkFin2 (-1) (-ζ)⁻¹ (-ζ) ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 ζ (-1) (-1) ∧
      IsRow6GDD1 (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (neg_prim3_ne_one hζ))
      (Or.inr rfl) (Or.inl (mul_inv_cancel (-ζ)))
  · rw [mkChain3_omitVertex_two]
    exact isRow6GDD1_mkFin2_neg_one hζ

/-- **Row 16, GDD 5 (`main.tex` L167826)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is GDD 1 of Row 6 (`q = -ζ`, `ξ = ζ`). -/
theorem appendix_row16_gdd5_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 ζ (-ζ)⁻¹ (-ζ) (-ζ)⁻¹ (-ζ)
    D.omitVertex 0 = mkFin2 (-ζ) (-ζ)⁻¹ (-ζ) ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 ζ (-ζ)⁻¹ (-ζ) ∧
      IsRow6GDD1 (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (neg_prim3_ne_one hζ))
      (Or.inl (mul_inv_cancel (-ζ))) (Or.inl (mul_inv_cancel (-ζ)))
  · rw [mkChain3_omitVertex_two]
    exact isRow6GDD1_mkFin2_neg_zeta hζ

/-- **Row 17, GDD 1 (`main.tex` L167828)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is Type 7. -/
theorem appendix_row17_gdd1_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 (-1) ζ⁻¹ (-1) (-1) (-1)
    D.omitVertex 0 = mkFin2 (-1) (-1) (-1) ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) ζ⁻¹ (-1) ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold neg_one_ne_one_units (Or.inr rfl) (Or.inr rfl)
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (prim3_ne_one hζ))
      (Or.inr rfl) (Or.inr rfl)

/-- **Row 17, GDD 2 (`main.tex` L167830)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is GDD 1 of Row 6 (`q = -1`, `ξ = ζ`). -/
theorem appendix_row17_gdd2_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 (-1) (-1) ζ ζ⁻¹ (-1)
    D.omitVertex 0 = mkFin2 ζ ζ⁻¹ (-1) ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) (-1) ζ ∧
      IsRow6GDD1 (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (prim3_ne_one hζ))
      (Or.inl (mul_inv_cancel ζ)) (Or.inr rfl)
  · rw [mkChain3_omitVertex_two, isRow6GDD1_iff, isTableA1Row6_def]
    refine ⟨ζ, -1, isPrimRoot_iff.mp hζ, neg_one_ne_one_units, by norm_num, ?_⟩
    have hinv : (-1 : Kˣ)⁻¹ = -1 := Units.ext (by norm_num)
    rw [hinv]
    exact mkFin2_swap_isIso (-1) (-1) ζ

/-- **Row 17, GDD 4 (`main.tex` L167833)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is Type 7. -/
theorem appendix_row17_gdd4_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 (-1) ζ⁻¹ (-1) (-ζ)⁻¹ (-1)
    D.omitVertex 0 = mkFin2 (-1) (-ζ)⁻¹ (-1) ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) ζ⁻¹ (-1) ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (neg_prim3_ne_one hζ))
      (Or.inr rfl) (Or.inr rfl)
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (prim3_ne_one hζ))
      (Or.inr rfl) (Or.inr rfl)

/-- **Row 17, GDD 5 (`main.tex` L167835)**: omitting vertex 1 (`0`) is Type 7, and omitting vertex 3
(`2`) is Type 3. -/
theorem appendix_row17_gdd5_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 (-1) ζ (-ζ) (-ζ)⁻¹ (-1)
    D.omitVertex 0 = mkFin2 (-ζ) (-ζ)⁻¹ (-1) ∧
      IsClassicalType7GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) ζ (-ζ) ∧
      IsClassicalType3GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (neg_prim3_ne_one hζ))
      (Or.inl (mul_inv_cancel (-ζ))) (Or.inr rfl)
  · rw [mkChain3_omitVertex_two, isClassicalType3GDD_fin2_iff_isClassicalType2GDD,
      isClassicalType2GDD_fin2_iff]
    have hcube : ζ ^ 3 = 1 := Units.ext (by simpa using (isPrimRoot_iff.mp hζ).pow_eq_one)
    have hneg_sq : ((-ζ : Kˣ) : K) ^ 2 ≠ 1 := by
      intro h1
      have hval : (ζ : K) ^ 2 = 1 := by
        push_cast at h1
        rwa [neg_sq] at h1
      exact prim3_sq_ne_one hζ hval
    refine ⟨-ζ, hneg_sq, Or.inr ?_⟩
    have heq : (-ζ)⁻¹ ^ 2 = ζ := by
      have h1 : (-ζ : Kˣ)⁻¹ ^ 2 = ζ⁻¹ ^ 2 := by
        have hi : (-ζ : Kˣ)⁻¹ = -(ζ⁻¹) := Units.ext (by simp)
        rw [hi, neg_sq]
      rw [h1]
      calc
        ζ⁻¹ ^ 2 = ζ ^ 3 * ζ⁻¹ ^ 2 := by rw [hcube, one_mul]
        _ = ζ := by group
    rw [heq]
    exact IsIso.refl _

/-- **Row 17, GDD 6 (`main.tex` L167837)**: omitting vertex 1 (`0`) is Type 4, and omitting vertex 3
(`2`) is Type 2. -/
theorem appendix_row17_gdd6_omit {K : Type*} [Field K] {ζ : Kˣ} (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 (-1) (ζ⁻¹ ^ 2) ζ (-ζ) (-1)
    D.omitVertex 0 = mkFin2 ζ (-ζ) (-1) ∧
      IsClassicalType4GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) (ζ⁻¹ ^ 2) ζ ∧
      IsClassicalType2GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isClassicalType4GDD_fin2_iff]
    exact ⟨ζ, hζ, Or.inr (mkFin2_swap_isIso ζ (-ζ) (-1))⟩
  · rw [mkChain3_omitVertex_two, isClassicalType2GDD_fin2_iff]
    exact ⟨ζ, prim3_sq_ne_one hζ, Or.inr (IsIso.refl _)⟩

/-- **Row 17, GDD 7 (`main.tex` L167840`, noting the second sentence's printed `GDD 6` is a
typographical slip for `GDD 7`)**: omitting vertex 1 (`0`) is Type 4, and omitting vertex 3 (`2`)
is Type 7. -/
theorem appendix_row17_gdd7_omit {K : Type*} [Field K] {ζ : Kˣ} (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 (-1) ζ⁻¹ ζ (-ζ) (-1)
    D.omitVertex 0 = mkFin2 ζ (-ζ) (-1) ∧
      IsClassicalType4GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) ζ⁻¹ ζ ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isClassicalType4GDD_fin2_iff]
    exact ⟨ζ, hζ, Or.inr (mkFin2_swap_isIso ζ (-ζ) (-1))⟩
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr (prim3_ne_one hζ))
      (Or.inr rfl) (Or.inl (mul_inv_cancel ζ))

/-- **Row 17, GDD 9 (`main.tex` L167842)**: omitting vertex 1 (`0`) is Type 4, and omitting vertex 3
(`2`) is Type 7. -/
theorem appendix_row17_gdd9_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkChain3 (-1) (-1) (-1) (-ζ) ζ
    D.omitVertex 0 = mkFin2 (-1) (-ζ) ζ ∧
      IsClassicalType4GDD (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 (-1) (-1) (-1) ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isClassicalType4GDD_fin2_iff]
    exact ⟨ζ, hζ, Or.inr (IsIso.refl _)⟩
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold neg_one_ne_one_units (Or.inr rfl) (Or.inr rfl)

private lemma prim9_inv_cube_prim3 {K : Type*} [CommRing K] {ζ : Kˣ} (hζ : IsPrimRoot 9 ζ) :
    IsPrimitiveRoot ((ζ⁻¹ ^ 3 : Kˣ) : K) 3 := by
  have hord : mulOrderENat (ζ⁻¹ ^ 3) = 3 := by
    simpa using mulOrderENat_inv_pow_of_isPrimitiveRoot (by decide : 1 ≤ 9)
      (isPrimRoot_iff.mp hζ) 3
  exact (mulOrderENat_units_eq_coe_iff (by decide : 1 ≤ 3)).mp hord

/-- **Row 18, GDD 1 (`main.tex` L167844)**: for `ζ ∈ R_9`, omitting vertex 1 (`0`) is GDD 1 of
Row 6 (`q = ζ`, `ξ = ζ⁻³`), and omitting vertex 3 (`2`) is Type 7. -/
theorem appendix_row18_gdd1_omit {K : Type*} [Field K] {ζ : Kˣ} (hζ : IsPrimRoot 9 ζ) :
    let D : GDD 3 K := mkChain3 ζ ζ⁻¹ ζ ζ⁻¹ (ζ⁻¹ ^ 3)
    D.omitVertex 0 = mkFin2 ζ ζ⁻¹ (ζ⁻¹ ^ 3) ∧
      IsRow6GDD1 (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 ζ ζ⁻¹ ζ ∧
      IsClassicalType7GDD (D.omitVertex 2) := by
  intro D
  have hp9 := isPrimRoot_iff.mp hζ
  have hζ1 : ζ ≠ 1 := fun h ↦ hp9.ne_one (by decide) (by simpa using congrArg Units.val h)
  have hζ3 : (ζ : K) ^ 3 ≠ 1 := hp9.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isRow6GDD1_iff, isTableA1Row6_def]
    exact ⟨ζ⁻¹ ^ 3, ζ, prim9_inv_cube_prim3 hζ, hζ1, hζ3, mkFin2_swap_isIso _ _ _⟩
  · rw [mkChain3_omitVertex_two]
    exact isClassicalType7GDD_mkFin2_of_hold (inv_ne_one.mpr hζ1)
      (Or.inl (mul_inv_cancel ζ)) (Or.inl (mul_inv_cancel ζ))

/-- **Row 18, GDD 2 (`main.tex` L167846)**: for `ζ ∈ R_9`, omitting vertex 1 (`0`) is GDD 1 of
Row 6 (`q = ζ⁻⁴`, `ξ = ζ⁻³`), and omitting vertex 3 (`2`) is Type 2. -/
theorem appendix_row18_gdd2_omit {K : Type*} [Field K] {ζ : Kˣ} (hζ : IsPrimRoot 9 ζ) :
    let D : GDD 3 K := mkChain3 ζ ζ⁻¹ (ζ⁻¹ ^ 4) (ζ ^ 4) (ζ⁻¹ ^ 3)
    D.omitVertex 0 = mkFin2 (ζ⁻¹ ^ 4) (ζ ^ 4) (ζ⁻¹ ^ 3) ∧
      IsRow6GDD1 (D.omitVertex 0) ∧
      D.omitVertex 2 = mkFin2 ζ ζ⁻¹ (ζ⁻¹ ^ 4) ∧
      IsClassicalType2GDD (D.omitVertex 2) := by
  intro D
  have hp9 := isPrimRoot_iff.mp hζ
  have hord_q : mulOrderENat (ζ⁻¹ ^ 4) = 9 := by
    simpa using mulOrderENat_inv_pow_of_isPrimitiveRoot (by decide : 1 ≤ 9) hp9 4
  have hp_q : IsPrimitiveRoot ((ζ⁻¹ ^ 4 : Kˣ) : K) 9 :=
    (mulOrderENat_units_eq_coe_iff (by decide : 1 ≤ 9)).mp hord_q
  have hq1 : ζ⁻¹ ^ 4 ≠ 1 := fun h ↦ hp_q.ne_one (by decide) (by simpa using congrArg Units.val h)
  have hq3 : ((ζ⁻¹ ^ 4 : Kˣ) : K) ^ 3 ≠ 1 :=
    hp_q.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hq2 : ((ζ⁻¹ ^ 4 : Kˣ) : K) ^ 2 ≠ 1 :=
    hp_q.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hpow9 : ζ ^ 9 = 1 := Units.ext (by simpa using hp9.pow_eq_one)
  refine ⟨mkChain3_omitVertex_zero _ _ _ _ _, ?_, mkChain3_omitVertex_two _ _ _ _ _, ?_⟩
  · rw [mkChain3_omitVertex_zero, isRow6GDD1_iff, isTableA1Row6_def]
    refine ⟨ζ⁻¹ ^ 3, ζ⁻¹ ^ 4, prim9_inv_cube_prim3 hζ, hq1, hq3, ?_⟩
    have hinv4 : (ζ⁻¹ ^ 4)⁻¹ = ζ ^ 4 := by group
    rw [hinv4]
    exact mkFin2_swap_isIso _ _ _
  · rw [mkChain3_omitVertex_two, isClassicalType2GDD_fin2_iff]
    refine ⟨ζ⁻¹ ^ 4, hq2, Or.inl ?_⟩
    have hsq1 : (ζ⁻¹ ^ 4) ^ 2 = ζ := by
      calc
        (ζ⁻¹ ^ 4) ^ 2 = ζ ^ 9 * (ζ⁻¹ ^ 4) ^ 2 := by rw [hpow9, one_mul]
        _ = ζ := by group
    have hsq2 : (ζ⁻¹ ^ 4)⁻¹ ^ 2 = ζ⁻¹ := by
      calc
        (ζ⁻¹ ^ 4)⁻¹ ^ 2 = ζ ^ 9 * ζ⁻¹ := by group
        _ = ζ⁻¹ := by rw [hpow9, one_mul]
    rw [hsq1, hsq2]
    exact IsIso.refl _

/-! ### 3. Three-cycle rank-3 omissions (`For Cycle.`, `main.tex` L167849–167858) -/

/-- **Cycle — Row 7, GDD 3 (`main.tex` L167851)**: omitting vertex 2 (`1`) yields Type 2. -/
theorem appendix_cycle_row7_gdd3_omit {K : Type*} [CommRing K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) :
    let D : GDD 3 K := mkCycle3 (-1) (-1) q (q ^ 3) q⁻¹ (q⁻¹ ^ 2)
    D.omitVertex 1 = mkFin2 (-1) (q⁻¹ ^ 2) q ∧
      IsClassicalType2GDD (D.omitVertex 1) := by
  intro D
  refine ⟨mkCycle3_omitVertex_one _ _ _ _ _ _, ?_⟩
  rw [mkCycle3_omitVertex_one, isClassicalType2GDD_fin2_iff]
  exact ⟨q, hq2, Or.inr (IsIso.refl _)⟩

/-- **Cycle — Row 16, GDD 3 (`main.tex` L167853)**: omitting vertex 2 (`1`) yields GDD 1 of Row 6
with `q = -1`, `ξ = ζ`. -/
theorem appendix_cycle_row16_gdd3_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkCycle3 ζ (-1) (-1) ζ⁻¹ (-ζ) (-1)
    D.omitVertex 1 = mkFin2 ζ (-1) (-1) ∧
      IsRow6GDD1 (D.omitVertex 1) := by
  intro D
  refine ⟨mkCycle3_omitVertex_one _ _ _ _ _ _, ?_⟩
  rw [mkCycle3_omitVertex_one]
  exact isRow6GDD1_mkFin2_neg_one hζ

/-- **Cycle — Row 17, GDD 8 (`main.tex` L167855)**: omitting vertex 2 (`1`) yields Type 4. -/
theorem appendix_cycle_row17_gdd8_omit {K : Type*} [CommRing K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkCycle3 (-1) (-1) ζ (-1) ζ⁻¹ (-ζ)
    D.omitVertex 1 = mkFin2 (-1) (-ζ) ζ ∧
      IsClassicalType4GDD (D.omitVertex 1) := by
  intro D
  refine ⟨mkCycle3_omitVertex_one _ _ _ _ _ _, ?_⟩
  rw [mkCycle3_omitVertex_one, isClassicalType4GDD_fin2_iff]
  exact ⟨ζ, hζ, Or.inr (IsIso.refl _)⟩

/-- **Cycle — Row 17, GDD 3 (`main.tex` L167857)**: omitting vertex 3 (`2`) yields GDD 1 of Row 6
with `q = -ζ`, `ξ = ζ`. -/
theorem appendix_cycle_row17_gdd3_omit {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimRoot 3 ζ) :
    let D : GDD 3 K := mkCycle3 ζ (-ζ) (-1) (-ζ)⁻¹ (-ζ)⁻¹ ζ⁻¹
    D.omitVertex 2 = mkFin2 ζ (-ζ)⁻¹ (-ζ) ∧
      IsRow6GDD1 (D.omitVertex 2) := by
  intro D
  refine ⟨mkCycle3_omitVertex_two _ _ _ _ _ _, ?_⟩
  rw [mkCycle3_omitVertex_two]
  exact isRow6GDD1_mkFin2_neg_zeta hζ

end Papers.arxiv_2406_12867
