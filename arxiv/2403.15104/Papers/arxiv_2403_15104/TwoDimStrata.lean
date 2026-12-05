module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Bekbaev, "On finite dimensional algebras
   with only trivial derivations(automorphisms) and simple algebras", arXiv:2403.15104,
   https://arxiv.org/abs/2403.15104. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15104/README.md.
-/

public import Papers.arxiv_2403_15104.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.Algebra.TwoDimAlgebra.ClassificationCharNe
import PaperLib.Algebra.TwoDimAlgebra.Ideals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_15104.Automorphisms
import Papers.arxiv_2403_15104.Derivations
import Papers.arxiv_2403_15104.TwoDimCharNe

/-!
# Shared Two-Dimensional Coordinate and Strata Helpers (`arXiv:2403.15104`)

Shared `GL₂` basis-change criteria (`gl2_eq_one`, `gl2_ext_eq`, `gl2Lower_def`), trace-stratum
normalizations (`normalize_stratumIIa`, `normalize_stratumIIb`, `stratumIII_trichotomy`),
rational-function non-power lemma, and simplicity/ideal obstructions used across the
characteristic `2` and `3` Section 7 modules.
-/

public section

namespace Papers.arxiv_2403_15104

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section CoordinateHelpers

theorem eq_zero_of_mul_right {K : Type*} [Field K] {x y : K} (hy : y ≠ 0) (h : x * y = 0) :
    x = 0 := (mul_eq_zero.mp h).resolve_right hy


theorem changeBasis_gl2Mk_eq_iff {F : Type*} [Field F] (M N : StructMatrix F)
    (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    M.changeBasis (gl2Mk a b c d hdet) = N ↔
      M.mkVec a c * M.mkVec a c = N.α₁ • M.mkVec a c + N.β₁ • M.mkVec b d ∧
      M.mkVec a c * M.mkVec b d = N.α₂ • M.mkVec a c + N.β₂ • M.mkVec b d ∧
      M.mkVec b d * M.mkVec a c = N.α₃ • M.mkVec a c + N.β₃ • M.mkVec b d ∧
      M.mkVec b d * M.mkVec b d = N.α₄ • M.mkVec a c + N.β₄ • M.mkVec b d := by
  have hcoord (p : M.Alg) (x y : F) :
      ((d * p.fst - b * p.snd) * (a * d - b * c)⁻¹ = x ∧
       (-c * p.fst + a * p.snd) * (a * d - b * c)⁻¹ = y) ↔
        p = x • M.mkVec a c + y • M.mkVec b d := by
    rw [Alg.ext_iff]; simp only [add_fst, add_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hc1 := (mul_inv_eq_iff_eq_mul₀ hdet).mp h1
      have hc2 := (mul_inv_eq_iff_eq_mul₀ hdet).mp h2
      exact ⟨mul_left_cancel₀ hdet (by linear_combination a * hc1 + b * hc2),
        mul_left_cancel₀ hdet (by linear_combination c * hc1 + d * hc2)⟩
    · rw [h1, h2]; constructor <;> exact (mul_inv_eq_iff_eq_mul₀ hdet).mpr (by ring)
  have hf (x₁ y₁ x₂ y₂ : F) : (M.mkVec x₁ y₁ * M.mkVec x₂ y₂).fst =
      M.α₁ * x₁ * x₂ + M.α₂ * x₁ * y₂ + M.α₃ * y₁ * x₂ + M.α₄ * y₁ * y₂ := by simp; ring
  have hs (x₁ y₁ x₂ y₂ : F) : (M.mkVec x₁ y₁ * M.mkVec x₂ y₂).snd =
      M.β₁ * x₁ * x₂ + M.β₂ * x₁ * y₂ + M.β₃ * y₁ * x₂ + M.β₄ * y₁ * y₂ := by simp; ring
  rw [StructMatrix.ext_iff, changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
    changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
    changeBasis_gl2Mk_β₄, ← hf a c a c, ← hs a c a c, ← hf a c b d, ← hs a c b d,
    ← hf b d a c, ← hs b d a c, ← hf b d b d, ← hs b d b d,
    ← hcoord _ N.α₁ N.β₁, ← hcoord _ N.α₂ N.β₂, ← hcoord _ N.α₃ N.β₃, ← hcoord _ N.α₄ N.β₄]
  tauto

/-- Cast non-unital algebra isomorphism along an equality of structure matrices. -/
def castAlgEquiv {F : Type*} [CommRing F] {M N : StructMatrix F} (h : M = N) :
    M.Alg ≃ₙₐ[F] N.Alg where
  toFun u := ⟨u.fst, u.snd⟩; invFun u := ⟨u.fst, u.snd⟩; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := (by cases h; rfl); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma gl2_det {F : Type*} [Field F] (g : GL (Fin 2) F) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using Matrix.GeneralLinearGroup.det_ne_zero g

theorem gl2_ext_eq {F : Type*} [Field F] {g : GL (Fin 2) F} {a b c d : F}
    (ha : g 0 0 = a) (hb : g 0 1 = b) (hc : g 1 0 = c) (hd : g 1 1 = d)
    (hdet : a * d - b * c ≠ 0) : g = gl2Mk a b c d hdet :=
  Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

theorem gl2_eq_one {F : Type*} [Field F] {g : GL (Fin 2) F}
    (ha : g 0 0 = 1) (hb : g 0 1 = 0) (hc : g 1 0 = 0) (hd : g 1 1 = 1) : g = 1 :=
  Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

private lemma gl2_eq_mk {F : Type*} [Field F] (g : GL (Fin 2) F) :
    g = gl2Mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) (gl2_det g) := gl2_ext_eq rfl rfl rfl rfl (gl2_det g)

theorem hasTrivAut_iff_forall_changeBasis_eq_one {F : Type*} [Field F] (M : StructMatrix F) :
    HasTrivAut F M.Alg ↔ ∀ g : GL (Fin 2) F, M.changeBasis g = M → g = 1 := by
  rw [hasTrivAut_iff]; refine ⟨fun h g hg ↦ ?_, fun h φ ↦ ?_⟩
  · have hf (u : M.Alg) :=
      congrArg (· u) (h ((M.changeBasisAlgEquiv g).trans (castAlgEquiv hg)))
    have hc1 : castAlgEquiv hg (M.changeBasis g).e₁ = M.e₁ := by ext <;> rfl
    have hc2 : castAlgEquiv hg (M.changeBasis g).e₂ = M.e₂ := by ext <;> rfl
    have h1 := hf ((M.changeBasisAlgEquiv g).symm (M.changeBasis g).e₁)
    have h2 := hf ((M.changeBasisAlgEquiv g).symm (M.changeBasis g).e₂)
    change castAlgEquiv hg (M.changeBasisAlgEquiv g
      ((M.changeBasisAlgEquiv g).symm (M.changeBasis g).e₁)) =
      (M.changeBasisAlgEquiv g).symm (M.changeBasis g).e₁ at h1
    change castAlgEquiv hg (M.changeBasisAlgEquiv g
      ((M.changeBasisAlgEquiv g).symm (M.changeBasis g).e₂)) =
      (M.changeBasisAlgEquiv g).symm (M.changeBasis g).e₂ at h2
    rw [NonUnitalAlgEquiv.apply_symm_apply, hc1] at h1
    rw [NonUnitalAlgEquiv.apply_symm_apply, hc2] at h2
    exact gl2_eq_one (by simpa using (congrArg Alg.fst h1).symm)
      (by simpa using (congrArg Alg.fst h2).symm)
      (by simpa using (congrArg Alg.snd h1).symm)
      (by simpa using (congrArg Alg.snd h2).symm)
  · let mkM (f : M.Alg ≃ₙₐ[F] M.Alg) : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (f M.e₁).fst else (f M.e₂).fst)
      else (if j = 0 then (f M.e₁).snd else (f M.e₂).snd)
    have hlin (f : M.Alg ≃ₙₐ[F] M.Alg) (u : M.Alg) : f u = u.fst • f M.e₁ + u.snd • f M.e₂ := by
      conv_lhs => rw [show u = u.fst • M.e₁ + u.snd • M.e₂ by ext <;> simp]
      simp [map_add, map_smul]
    have hmul (f₁ f₂ : M.Alg ≃ₙₐ[F] M.Alg) (hf : ∀ u, f₁ (f₂ u) = u) : mkM f₁ * mkM f₂ = 1 := by
      have h1 := hf M.e₁; have h2 := hf M.e₂; rw [hlin f₁] at h1 h2
      ext i j; fin_cases i <;> fin_cases j <;>
        [simpa [mkM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h1;
         simpa [mkM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h2;
         simpa [mkM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h1;
         simpa [mkM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h2]
    let g : GL (Fin 2) F :=
      ⟨mkM φ.symm, mkM φ, hmul _ _ φ.symm_apply_apply, hmul _ _ φ.apply_symm_apply⟩
    have hm (u v : M.Alg) (x y : F) (huv : u * v = x • M.e₁ + y • M.e₂) :
        φ.symm u * φ.symm v = x • φ.symm M.e₁ + y • φ.symm M.e₂ := by
      simpa [map_mul, map_add, map_smul] using congrArg φ.symm huv
    have hcb : M.changeBasis g = M := by
      rw [gl2_eq_mk g, changeBasis_gl2Mk_eq_iff,
        show M.mkVec (g 0 0) (g 1 0) = φ.symm M.e₁ by ext <;> simp [g, mkM],
        show M.mkVec (g 0 1) (g 1 1) = φ.symm M.e₂ by ext <;> simp [g, mkM]]
      exact ⟨hm _ _ M.α₁ M.β₁ (by ext <;> simp), hm _ _ M.α₂ M.β₂ (by ext <;> simp),
        hm _ _ M.α₃ M.β₃ (by ext <;> simp), hm _ _ M.α₄ M.β₄ (by ext <;> simp)⟩
    have hc (i j : Fin 2) :=
      congrFun (congrFun (congrArg (fun x : GL (Fin 2) F ↦ x.val) (h g hcb)) i) j
    have hs1 : φ.symm M.e₁ = M.e₁ := by
      ext <;> [simpa [g, mkM] using hc 0 0; simpa [g, mkM] using hc 1 0]
    have hs2 : φ.symm M.e₂ = M.e₂ := by
      ext <;> [simpa [g, mkM] using hc 0 1; simpa [g, mkM] using hc 1 1]
    ext u : 1
    exact (congrArg φ (by rw [hlin φ.symm u, hs1, hs2]; ext <;> simp : φ.symm u = u)).symm.trans
      (φ.apply_symm_apply u)

theorem not_hasTrivAut_of_gl2Mk {F : Type*} [Field F] {M : StructMatrix F}
    (a b c d : F) (hdet : a * d - b * c ≠ 0) (hne : a ≠ 1 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 1)
    (h1 : M.mkVec a c * M.mkVec a c = M.α₁ • M.mkVec a c + M.β₁ • M.mkVec b d)
    (h2 : M.mkVec a c * M.mkVec b d = M.α₂ • M.mkVec a c + M.β₂ • M.mkVec b d)
    (h3 : M.mkVec b d * M.mkVec a c = M.α₃ • M.mkVec a c + M.β₃ • M.mkVec b d)
    (h4 : M.mkVec b d * M.mkVec b d = M.α₄ • M.mkVec a c + M.β₄ • M.mkVec b d) :
    ¬ HasTrivAut F M.Alg := fun haut ↦ by
  rw [hasTrivAut_structMatrix_iff] at haut; have hid := haut a b c d hdet h1 h2 h3 h4; tauto

theorem hasTrivAut_congr_struct {F : Type*} [Field F] {M N : StructMatrix F}
    (g : GL (Fin 2) F) (hg : M.changeBasis g = N) : HasTrivAut F M.Alg ↔ HasTrivAut F N.Alg :=
  hasTrivAut_congr (hg ▸ M.changeBasisAlgEquiv g)

theorem mscPaperA1_hasTrivDer' {K : Type*} [Field K] (α₁ α₂ α₄ β₁ : K) :
    HasTrivDer K (mscPaperA1 α₁ α₂ α₄ β₁).Alg :=
  (hasTrivDer_congr (structMatrixAlgEquiv _)).mp (mscPaperA1_hasTrivDer α₁ α₂ α₄ β₁)

theorem mscPaperA1_hasTrivAut' {K : Type*} [Field K] (α₁ α₂ α₄ β₁ : K) :
    HasTrivAut K (mscPaperA1 α₁ α₂ α₄ β₁).Alg :=
  (hasTrivAut_congr (structMatrixAlgEquiv _)).mp (mscPaperA1_hasTrivAut α₁ α₂ α₄ β₁)

theorem exists_changeBasis_mscPaperA1 {F : Type*} [Field F] (M : StructMatrix F)
    (hdet : M.traceDet ≠ 0) :
    ∃ (α₁ α₂ α₄ β₁ : F) (g : GL (Fin 2) F), M.changeBasis g = mscPaperA1 α₁ α₂ α₄ β₁ := by
  obtain ⟨α₁, α₂, α₄, β₁, g, hg⟩ := exists_changeBasis_mscA1_of_traceDet_ne_zero M hdet
  exact ⟨α₁, α₂, α₄, β₁, g, hg.trans (by ext <;> simp [add_comm, sub_eq_add_neg])⟩

theorem eq_of_traces_and_entries {F : Type*} [Field F] {P Q : StructMatrix F}
    (hl1 : P.leftTrace₁ = Q.leftTrace₁) (hl2 : P.leftTrace₂ = Q.leftTrace₂)
    (hr1 : P.rightTrace₁ = Q.rightTrace₁) (hr2 : P.rightTrace₂ = Q.rightTrace₂)
    (hα₁ : P.α₁ = Q.α₁) (hα₂ : P.α₂ = Q.α₂) (hα₄ : P.α₄ = Q.α₄) (hβ₁ : P.β₁ = Q.β₁) : P = Q := by
  rw [leftTrace₁_def, leftTrace₁_def] at hl1; rw [leftTrace₂_def, leftTrace₂_def] at hl2
  rw [rightTrace₁_def, rightTrace₁_def] at hr1; rw [rightTrace₂_def, rightTrace₂_def] at hr2
  ext <;> [exact hα₁; exact hα₂; linear_combination hl2 - hr2 + hα₂; exact hα₄; exact hβ₁;
    linear_combination hl1 - hα₁; linear_combination hr1 - hα₁; linear_combination hr2 - hα₂]

theorem eq_of_traces_zero {F : Type*} [Field F] {P Q : StructMatrix F}
    (hl1 : P.leftTrace₁ = Q.leftTrace₁) (hl2 : P.leftTrace₂ = 0)
    (hr1 : P.rightTrace₁ = Q.rightTrace₁) (hr2 : P.rightTrace₂ = 0)
    (hα₁ : P.α₁ = Q.α₁) (hα₂ : P.α₂ = Q.α₂) (hα₄ : P.α₄ = Q.α₄) (hβ₁ : P.β₁ = Q.β₁)
    (hQl2 : Q.leftTrace₂ = 0 := by simp [leftTrace₂_def])
    (hQr2 : Q.rightTrace₂ = 0 := by simp [rightTrace₂_def]) : P = Q :=
  eq_of_traces_and_entries hl1 (hl2.trans hQl2.symm) hr1 (hr2.trans hQr2.symm) hα₁ hα₂ hα₄ hβ₁

/-- Lower-triangular `2 × 2` invertible matrix `[[1, 0], [c, d]]`. -/
def gl2Lower {F : Type*} [Field F] (c d : F) (hd : d ≠ 0) : GL (Fin 2) F :=
  gl2Mk 1 0 c d (by simpa using hd)

theorem gl2Lower_def {F : Type*} [Field F] (c d : F) (hd : d ≠ 0) :
    gl2Lower c d hd = gl2Mk 1 0 c d (by simpa using hd) := (rfl)

theorem gl2Lower_α₁ {F : Type*} [Field F] (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).α₁ = M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄ := by
  rw [gl2Lower, changeBasis_gl2Mk_α₁, show (1 : F) * d - 0 * c = d by ring]; field_simp [hd]; ring

theorem gl2Lower_α₂ {F : Type*} [Field F] (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).α₂ = d * (M.α₂ + c * M.α₄) := by
  rw [gl2Lower, changeBasis_gl2Mk_α₂, show (1 : F) * d - 0 * c = d by ring]; field_simp [hd]; ring

theorem gl2Lower_α₄ {F : Type*} [Field F] (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).α₄ = d ^ 2 * M.α₄ := by
  rw [gl2Lower, changeBasis_gl2Mk_α₄, show (1 : F) * d - 0 * c = d by ring]; field_simp [hd]; ring

theorem gl2Lower_β₁_zero {F : Type*} [Field F] (M : StructMatrix F) {d : F} (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower 0 d hd)).β₁ = d⁻¹ * M.β₁ := by
  rw [gl2Lower, changeBasis_gl2Mk_β₁, show (1 : F) * d - 0 * 0 = d by ring]; simp [mul_comm]

theorem gl2Lower_traces_zero {F : Type*} [Field F] (M : StructMatrix F) (c d : F)
    (hd : d ≠ 0) (hl2 : M.leftTrace₂ = 0) (hr2 : M.rightTrace₂ = 0) :
    (M.changeBasis (gl2Lower c d hd)).leftTrace₁ = M.leftTrace₁ ∧
    (M.changeBasis (gl2Lower c d hd)).leftTrace₂ = 0 ∧
    (M.changeBasis (gl2Lower c d hd)).rightTrace₁ = M.rightTrace₁ ∧
    (M.changeBasis (gl2Lower c d hd)).rightTrace₂ = 0 := by
  simp [gl2Lower, leftTrace₁_changeBasis, leftTrace₂_changeBasis,
    rightTrace₁_changeBasis, rightTrace₂_changeBasis, hl2, hr2]

theorem exists_gl2_normalize_vec {F : Type*} [Field F] {v₁ v₂ : F} (h : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    ∃ g : GL (Fin 2) F, g 0 0 * v₁ + g 1 0 * v₂ = 1 ∧ g 0 1 * v₁ + g 1 1 * v₂ = 0 := by
  by_cases hv₁ : v₁ ≠ 0
  · exact ⟨gl2Mk v₁⁻¹ (-v₂) 0 v₁ (by simp [inv_mul_cancel₀ hv₁]),
      by simp [inv_mul_cancel₀ hv₁], by simp [mul_comm]⟩
  · have hv₂ := h.resolve_left hv₁
    refine ⟨gl2Mk 0 1 v₂⁻¹ 0 (by simp [hv₂]), ?_, ?_⟩ <;> simp [not_not.mp hv₁, inv_mul_cancel₀ hv₂]

theorem normalize_stratumIIa {F : Type*} [Field F] {M : StructMatrix F}
    (hdet : M.traceDet = 0) (hrt : M.rightTrace₁ ≠ 0 ∨ M.rightTrace₂ ≠ 0) :
    ∃ g : GL (Fin 2) F, (M.changeBasis g).rightTrace₁ = 1 ∧
      (M.changeBasis g).rightTrace₂ = 0 ∧ (M.changeBasis g).leftTrace₂ = 0 := by
  obtain ⟨g, hr1, hr2⟩ := exists_gl2_normalize_vec hrt
  refine ⟨g, by rw [rightTrace₁_changeBasis]; exact hr1,
    by rw [rightTrace₂_changeBasis]; exact hr2, ?_⟩
  have hdet' := (traceDet_eq_zero_iff_of_changeBasis M g).mpr hdet
  rw [traceDet_def, rightTrace₁_changeBasis, rightTrace₂_changeBasis, hr1, hr2] at hdet'
  linear_combination -hdet'

theorem normalize_stratumIIb {F : Type*} [Field F] {M : StructMatrix F}
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0)
    (hlt : M.leftTrace₁ ≠ 0 ∨ M.leftTrace₂ ≠ 0) :
    ∃ g : GL (Fin 2) F, (M.changeBasis g).leftTrace₁ = 1 ∧ (M.changeBasis g).leftTrace₂ = 0 ∧
      (M.changeBasis g).rightTrace₁ = 0 ∧ (M.changeBasis g).rightTrace₂ = 0 := by
  obtain ⟨g, hl1, hl2⟩ := exists_gl2_normalize_vec hlt
  exact ⟨g, by rw [leftTrace₁_changeBasis]; exact hl1, by rw [leftTrace₂_changeBasis]; exact hl2,
    by simp [rightTrace₁_changeBasis, hr1, hr2], by simp [rightTrace₂_changeBasis, hr1, hr2]⟩

theorem exists_gl2_stratumII_alpha4_ne_zero {K : Type*} [Field K] {P : StructMatrix K}
    (hl2 : P.leftTrace₂ = 0) (hr2 : P.rightTrace₂ = 0) (hα₄ : P.α₄ ≠ 0) :
    ∃ R : StructMatrix K, Nonempty (P.Alg ≃ₙₐ[K] R.Alg) ∧
      R.leftTrace₁ = P.leftTrace₁ ∧ R.leftTrace₂ = 0 ∧
      R.rightTrace₁ = P.rightTrace₁ ∧ R.rightTrace₂ = 0 ∧
      R.α₂ = 0 ∧ R.α₄ ≠ 0 ∧ (R.β₁ = 0 ∨ R.β₁ = 1) := by
  let g₁ := gl2Lower (-P.α₂ * P.α₄⁻¹) 1 one_ne_zero; set Q := P.changeBasis g₁
  have hQα₄ : Q.α₄ = P.α₄ := by rw [gl2Lower_α₄, one_pow, one_mul]
  have hQα₂ : Q.α₂ = 0 := by rw [gl2Lower_α₂]; field_simp [hα₄]; ring
  obtain ⟨hQl1, hQl2, hQr1, hQr2⟩ := gl2Lower_traces_zero P _ 1 one_ne_zero hl2 hr2
  by_cases hQβ₁ : Q.β₁ = 0
  · exact ⟨Q, ⟨P.changeBasisAlgEquiv g₁⟩, hQl1, hQl2, hQr1, hQr2, hQα₂,
      hQα₄.symm ▸ hα₄, Or.inl hQβ₁⟩
  · let g₂ := gl2Lower 0 Q.β₁ hQβ₁; set R := Q.changeBasis g₂
    obtain ⟨hRl1, hRl2, hRr1, hRr2⟩ := gl2Lower_traces_zero Q 0 Q.β₁ hQβ₁ hQl2 hQr2
    exact ⟨R, ⟨(P.changeBasisAlgEquiv g₁).trans (Q.changeBasisAlgEquiv g₂)⟩,
      hRl1.trans hQl1, hRl2, hRr1.trans hQr1, hRr2, by rw [gl2Lower_α₂, hQα₂]; ring,
      by rw [gl2Lower_α₄]; exact mul_ne_zero (pow_ne_zero 2 hQβ₁) (hQα₄.symm ▸ hα₄),
      Or.inr (by rw [gl2Lower_β₁_zero, inv_mul_cancel₀ hQβ₁])⟩

theorem stratumIIa_alpha4_ne_zero {K : Type*} [Field K] {P : StructMatrix K}
    (hl2 : P.leftTrace₂ = 0) (hr1 : P.rightTrace₁ = 1) (hr2 : P.rightTrace₂ = 0)
    (hα₄ : P.α₄ ≠ 0) :
    (∃ (α₁ α₄ β₂ : K), α₄ ≠ 0 ∧ Nonempty (P.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
      (∃ (α₁ α₄ β₂ : K), α₄ ≠ 0 ∧ Nonempty (P.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) := by
  obtain ⟨R, ⟨e⟩, _, hRl2, hRr1, hRr2, hRα₂, hRα₄, hRβ₁⟩ :=
    exists_gl2_stratumII_alpha4_ne_zero hl2 hr2 hα₄
  rcases hRβ₁ with hb | hb <;> [refine Or.inr ⟨R.α₁, R.α₄, R.β₂, hRα₄, ⟨e.trans ?_⟩⟩;
      refine Or.inl ⟨R.α₁, R.α₄, R.β₂, hRα₄, ⟨e.trans ?_⟩⟩] <;>
    exact castAlgEquiv (eq_of_traces_zero (by simp [leftTrace₁_def]) hRl2
      (by rw [hRr1, hr1]; simp [rightTrace₁_def]) hRr2 (by simp) (by simp [hRα₂])
      (by simp) (by simp [hb]))

theorem stratumIIb_alpha4_ne_zero {K : Type*} [Field K] {P : StructMatrix K}
    (hl1 : P.leftTrace₁ = 1) (hl2 : P.leftTrace₂ = 0)
    (hr1 : P.rightTrace₁ = 0) (hr2 : P.rightTrace₂ = 0) (hα₄ : P.α₄ ≠ 0) :
    (∃ (α₁ α₄ : K), α₄ ≠ 0 ∧ Nonempty (P.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
      (∃ (α₁ α₄ : K), α₄ ≠ 0 ∧ Nonempty (P.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg)) := by
  obtain ⟨R, ⟨e⟩, hRl1, hRl2, hRr1, hRr2, hRα₂, hRα₄, hRβ₁⟩ :=
    exists_gl2_stratumII_alpha4_ne_zero hl2 hr2 hα₄
  rcases hRβ₁ with hb | hb <;> [refine Or.inr ⟨R.α₁, R.α₄, hRα₄, ⟨e.trans ?_⟩⟩;
      refine Or.inl ⟨R.α₁, R.α₄, hRα₄, ⟨e.trans ?_⟩⟩] <;>
    exact castAlgEquiv (eq_of_traces_zero (by rw [hRl1, hl1]; simp [leftTrace₁_def]) hRl2
      (by rw [hRr1, hr1]; simp [rightTrace₁_def]) hRr2 (by simp) (by simp [hRα₂])
      (by simp) (by simp [hb]))

theorem not_hasTrivDer_stratumII_alpha2_alpha4_zero {K : Type*} [Field K] {M : StructMatrix K}
    (hα₂ : M.α₂ = 0) (hα₃ : M.α₃ = 0) (hα₄ : M.α₄ = 0) (hβ₄ : M.β₄ = 0) :
    ¬ HasTrivDer K M.Alg := by
  rw [hasTrivDer_structMatrix_iff]; intro h; by_cases hβ₁ : M.β₁ = 0
  · refine one_ne_zero (h 0 0 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.2.2 <;> simp [hα₂, hα₃, hα₄, hβ₄, hβ₁]
  · refine one_ne_zero (h 0 0 1 ((M.β₂ + M.β₃ - M.α₁) / M.β₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.2.1 <;>
      simp [hα₂, hα₃, hα₄, hβ₄]; field_simp [hβ₁]; ring

theorem not_hasTrivAut_of_diag_flip {K : Type*} [Field K] {M : StructMatrix K}
    (h2 : (2 : K) ≠ 0) (h11 : M.β₁ = 0) (h12 : M.α₂ = 0) (h21 : M.α₃ = 0) (h22 : M.β₄ = 0) :
    ¬ HasTrivAut K M.Alg :=
  not_hasTrivAut_of_gl2Mk 1 0 0 (-1) (by norm_num) (Or.inr <| Or.inr <| Or.inr fun h ↦ h2
    (by linear_combination -h)) (by ext <;> simp [h11]) (by ext <;> simp [h12])
    (by ext <;> simp [h21]) (by ext <;> simp [h22])

theorem not_hasTrivAut_of_upper_flip {K : Type*} [Field K] {M : StructMatrix K}
    (h2 : (2 : K) ≠ 0) (h11 : M.α₁ = 0) (h12 : M.β₂ = 0) (h21 : M.β₃ = 0) (h22 : M.α₄ = 0) :
    ¬ HasTrivAut K M.Alg :=
  not_hasTrivAut_of_gl2Mk (-1) 0 0 1 (by norm_num) (Or.inl fun h ↦ h2 (by linear_combination -h))
    (by ext <;> simp [h11]) (by ext <;> simp [h12]) (by ext <;> simp [h21]) (by ext <;> simp [h22])

theorem not_hasTrivAut_stratumII_alpha4_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {M : StructMatrix K} (hα₂ : M.α₂ = 0) (hα₃ : M.α₃ = 0) (hα₄ : M.α₄ = 0) (hβ₄ : M.β₄ = 0) :
    ¬ HasTrivAut K M.Alg := by
  by_cases hβ₁ : M.β₁ = 0
  · exact not_hasTrivAut_of_diag_flip h2 hβ₁ hα₂ hα₃ hβ₄
  · rw [hasTrivAut_structMatrix_iff]; intro h; set k := M.β₂ + M.β₃ - M.α₁
    by_cases hk1 : 1 + k / M.β₁ = 0
    · have hk' : k = -M.β₁ := by
        rw [(div_eq_iff hβ₁).mp (eq_neg_of_add_eq_zero_right hk1)]; ring
      refine h2 (by linear_combination (h 1 0 2 (-1) (by norm_num) ?_ ?_ ?_ ?_).2.2.1) <;>
        ext <;> simp [hα₂, hα₃, hα₄, hβ₄]; dsimp [k] at hk'; linear_combination 2 * hk'
    · refine one_ne_zero (h 1 0 1 (1 + k / M.β₁) (by simpa using hk1) ?_ ?_ ?_ ?_).2.2.1 <;>
        ext <;> simp [hα₂, hα₃, hα₄, hβ₄]; dsimp [k]; field_simp [hβ₁]; ring

theorem upper_rt {K : Type*} [Field K] {M : StructMatrix K}
    (h1 : M.rightTrace₁ = 1 := by simp [rightTrace₁_def])
    (h2 : M.rightTrace₂ = 0 := by simp [rightTrace₂_def]) :
    ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0 := fun g hg ↦
  let ha : g 0 0 = 1 := by simpa [rightTrace₁_changeBasis, h1, h2] using congrArg rightTrace₁ hg
  let hb : g 0 1 = 0 := by simpa [rightTrace₂_changeBasis, h1, h2] using congrArg rightTrace₂ hg
  ⟨ha, hb, by simpa [ha, hb] using gl2_det g⟩

theorem upper_lt {K : Type*} [Field K] {M : StructMatrix K}
    (h1 : M.leftTrace₁ = 1 := by simp [leftTrace₁_def])
    (h2 : M.leftTrace₂ = 0 := by simp [leftTrace₂_def]) :
    ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0 := fun g hg ↦
  let ha : g 0 0 = 1 := by simpa [leftTrace₁_changeBasis, h1, h2] using congrArg leftTrace₁ hg
  let hb : g 0 1 = 0 := by simpa [leftTrace₂_changeBasis, h1, h2] using congrArg leftTrace₂ hg
  ⟨ha, hb, by simpa [ha, hb] using gl2_det g⟩

theorem hasTrivDer_stratumII_iff {K : Type*} [Field K] {M : StructMatrix K} (h2 : (2 : K) ≠ 0)
    (hα₂ : M.α₂ = 0 := by simp) (hα₃ : M.α₃ = 0 := by simp) (hβ₄ : M.β₄ = 0 := by simp)
    (htr : M.rightTrace₁ = 1 ∨ M.leftTrace₁ = 1) : HasTrivDer K M.Alg ↔ M.α₄ ≠ 0 := by
  refine ⟨fun h h0 ↦ not_hasTrivDer_stratumII_alpha2_alpha4_zero hα₂ hα₃ h0 hβ₄ h, fun hα₄ ↦ ?_⟩
  rw [hasTrivDer_structMatrix_iff]; intro a b c d h1 _ h3 h4 h5 h6 h7 h8
  have ⟨ha, hb⟩ : a = 0 ∧ b = 0 := by
    rcases htr with hr | hl <;> [rw [rightTrace₁_def] at hr; rw [leftTrace₁_def] at hl]
    · exact ⟨by linear_combination h1 + h6 - a * hr - c * (hα₂ + hβ₄),
        by linear_combination h3 + h8 - b * hr - d * (hα₂ + hβ₄)⟩
    · exact ⟨by linear_combination h1 + h4 - a * hl - c * (hα₃ + hβ₄),
        by linear_combination h5 + h8 - b * hl - d * (hα₃ + hβ₄)⟩
  exact ⟨ha, hb, eq_zero_of_mul_right hα₄
      (by linear_combination -h8 + (M.β₂ + M.β₃) * hb + d * hβ₄),
    eq_zero_of_mul_right (mul_ne_zero h2 hα₄)
      (by linear_combination h7 + M.α₄ * ha - (M.α₂ + M.α₃ - M.β₄) * hb)⟩

theorem hasTrivAut_upper_of_alpha2_zero {K : Type*} [Field K] {M : StructMatrix K}
    (hup : ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0)
    (hα₂ : M.α₂ = 0) (hβ₁ : M.β₁ = 1) (hα₄ : M.α₄ ≠ 0) : HasTrivAut K M.Alg := by
  rw [hasTrivAut_iff_forall_changeBasis_eq_one]; intro g hg; obtain ⟨ha, hb, hd⟩ := hup g hg
  have hdet : 1 * g 1 1 - 0 * g 1 0 ≠ 0 := by simpa using hd
  have hgmk := gl2_ext_eq ha hb rfl rfl hdet
  have hα₂' := congrArg StructMatrix.α₂ hg; rw [hgmk, changeBasis_gl2Mk_α₂, hα₂, zero_mul] at hα₂'
  have hc : g 1 0 = 0 := eq_zero_of_mul_right (pow_ne_zero 2 hd) <| eq_zero_of_mul_right hα₄ <|
    by linear_combination (mul_eq_zero.mp hα₂').resolve_right (inv_ne_zero hdet)
  have hβ₁' := congrArg StructMatrix.β₁ hg; rw [hgmk, changeBasis_gl2Mk_β₁, hc, hβ₁] at hβ₁'
  exact gl2_eq_one ha hb hc
    (inv_injective ((by simpa using hβ₁'.symm : (g 1 1)⁻¹ = 1).trans inv_one.symm))

theorem hasTrivAut_upper_of_alpha1_zero {K : Type*} [Field K] {M : StructMatrix K}
    (h2 : (2 : K) ≠ 0)
    (hup : ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0)
    (hα₁ : M.α₁ = 0) (hα₂ : M.α₂ = 1) (hα₃ : M.α₃ = 1) (hα₄ : M.α₄ = 0) :
    HasTrivAut K M.Alg := by
  rw [hasTrivAut_iff_forall_changeBasis_eq_one]; intro g hg; obtain ⟨ha, hb, hd⟩ := hup g hg
  have hdet : 1 * g 1 1 - 0 * g 1 0 ≠ 0 := by simpa using hd
  have hgmk := gl2_ext_eq ha hb rfl rfl hdet
  have hα₂' := congrArg StructMatrix.α₂ hg
  rw [hgmk, changeBasis_gl2Mk_α₂, hα₁, hα₂, hα₃, hα₄] at hα₂'
  have hd1 : g 1 1 = 1 :=
    mul_left_cancel₀ hd (by linear_combination (mul_inv_eq_iff_eq_mul₀ hdet).mp hα₂')
  have hα₁' := congrArg StructMatrix.α₁ hg
  rw [hgmk, changeBasis_gl2Mk_α₁, hd1, hα₁, hα₂, hα₃, hα₄,
    show (1 : K) * 1 - 0 * g 1 0 = 1 by ring, inv_one] at hα₁'
  exact gl2_eq_one ha hb (eq_zero_of_mul_right h2 (by linear_combination hα₁' : g 1 0 * 2 = 0)) hd1

theorem stratumIII_trichotomy {K : Type*} [Field K] {M : StructMatrix K}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    (∃ g : GL (Fin 2) K, (M.changeBasis g).α₄ = 0) ∨
      (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg)) ∨
      (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) := by
  have hα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have hβ₂ : M.β₂ = -M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
  have hβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
  have hβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  let F (x y : K) := -M.β₁ * x ^ 3 + 3 * M.α₁ * x ^ 2 * y + 3 * M.α₂ * x * y ^ 2 + M.α₄ * y ^ 3
  let Q (x y : K) := (M.α₁ ^ 2 + M.α₂ * M.β₁) * x ^ 2 +
    (M.α₁ * M.α₂ + M.α₄ * M.β₁) * x * y + (M.α₂ ^ 2 - M.α₁ * M.α₄) * y ^ 2
  let q (x y : K) := 2 * M.α₁ ^ 3 * x ^ 3 + 3 * M.α₁ ^ 2 * M.α₂ * x ^ 2 * y +
    6 * M.α₁ ^ 2 * M.α₄ * x * y ^ 2 - 3 * M.α₁ * M.α₂ ^ 2 * x * y ^ 2 +
    3 * M.α₁ * M.α₂ * M.α₄ * y ^ 3 + 3 * M.α₁ * M.α₂ * M.β₁ * x ^ 3 -
    3 * M.α₁ * M.α₄ * M.β₁ * x ^ 2 * y - 2 * M.α₂ ^ 3 * y ^ 3 +
    6 * M.α₂ ^ 2 * M.β₁ * x ^ 2 * y + 3 * M.α₂ * M.α₄ * M.β₁ * x * y ^ 2 +
    M.α₄ ^ 2 * M.β₁ * y ^ 3 + M.α₄ * M.β₁ ^ 2 * x ^ 3
  have hF_eq (x y : K) : (M.mkVec x y * M.mkVec x y).fst * y -
      x * (M.mkVec x y * M.mkVec x y).snd = F x y := by simp [hα₃, hβ₂, hβ₃, hβ₄, F]; ring
  have hv_v2 (x y : K) : M.mkVec x y * (M.mkVec x y * M.mkVec x y) = Q x y • M.mkVec x y := by
    ext <;> (simp only [mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd,
      hα₃, hβ₂, hβ₃, hβ₄, Q]; ring)
  have hv2_v2 (x y : K) : (M.mkVec x y * M.mkVec x y) * (M.mkVec x y * M.mkVec x y) =
      (-Q x y) • (M.mkVec x y * M.mkVec x y) + q x y • M.mkVec x y := by
    ext <;> (simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst,
      mkVec_snd, hα₃, hβ₂, hβ₃, hβ₄, Q, q]; ring)
  by_cases hC1 : ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ F x y = 0
  · obtain ⟨x, y, hxy, hF0⟩ := hC1
    by_cases hx0 : x = 0
    · refine Or.inl ⟨1, ?_⟩; simp only [changeBasis_one]
      exact eq_zero_of_mul_right (pow_ne_zero 3 (hxy.resolve_left (not_not.mpr hx0)))
        (by simpa [F, hx0] using hF0)
    · refine Or.inl ⟨gl2Mk 0 x 1 y (by simpa using neg_ne_zero.mpr hx0), ?_⟩
      rw [changeBasis_gl2Mk_α₄, hα₃, hβ₂, hβ₃, hβ₄]
      exact mul_eq_zero_of_left (by dsimp [F] at hF0; linear_combination hF0) _
  · by_cases hC2 : ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ Q x y = 0
    · obtain ⟨x, y, hxy, hQ0⟩ := hC2; set v := M.mkVec x y; set v2 := v * v
      let g := gl2Mk v2.fst x v2.snd y (by rw [hF_eq]; exact fun h0 ↦ hC1 ⟨x, y, hxy, h0⟩)
      have hcb : M.changeBasis g = mscPaperA11 (q x y) := by
        rw [changeBasis_gl2Mk_eq_iff, show M.mkVec v2.fst v2.snd = v2 by ext <;> rfl]
        have hvv2 : v * v2 = 0 := by simpa [hQ0] using hv_v2 x y
        simp only [mscPaperA11_entries, zero_smul, one_smul, add_zero, zero_add]
        have hv2v : v2 * v = v * v2 := by
          ext <;> (simp only [mul_fst, mul_snd, hα₃, hβ₂, hβ₃, hβ₄]; ring)
        exact ⟨by simpa [hQ0] using hv2_v2 x y, hv2v.trans hvv2, hvv2, rfl⟩
      exact Or.inr (Or.inl ⟨q x y, ⟨(M.changeBasisAlgEquiv g).trans (castAlgEquiv hcb)⟩⟩)
    · set A := M.α₁ ^ 2 + M.α₂ * M.β₁
      have hA : A ≠ 0 := fun h0 ↦ hC2 ⟨1, 0, Or.inl one_ne_zero, by simpa [Q] using h0⟩
      set xp := (M.α₁ ^ 3 + 2 * M.α₁ * M.α₂ * M.β₁ + M.α₄ * M.β₁ ^ 2) / A ^ 2; set yp := -M.β₁ / A
      have hQ1 : Q xp yp = 1 := by dsimp only [Q, xp, yp]; field_simp [hA]; ring
      have hxy : xp ≠ 0 ∨ yp ≠ 0 := by
        by_contra h0; push Not at h0; exact one_ne_zero (hQ1.symm.trans (by simp [Q, h0.1, h0.2]))
      set v := M.mkVec xp yp; set v2 := v * v
      have hdet : (v2.fst + xp) * yp - xp * (v2.snd + yp) ≠ 0 := by
        rw [show (v2.fst + xp) * yp - xp * (v2.snd + yp) = v2.fst * yp - xp * v2.snd by ring,
          hF_eq]; exact fun h0 ↦ hC1 ⟨xp, yp, hxy, h0⟩
      let g := gl2Mk (v2.fst + xp) xp (v2.snd + yp) yp hdet
      have hcb : M.changeBasis g = mscPaperA10 (q xp yp + 2) := by
        rw [changeBasis_gl2Mk_eq_iff,
          show M.mkVec (v2.fst + xp) (v2.snd + yp) = v2 + v by ext <;> rfl]
        have hvv2 : v * v2 = v := by simpa [hQ1] using hv_v2 xp yp
        have hv2v2 : v2 * v2 = -v2 + q xp yp • v := by simpa [hQ1] using hv2_v2 xp yp
        have hv2v : v2 * v = v := by
          have hcomm : v2 * v = v * v2 := by
            ext <;> (simp only [mul_fst, mul_snd, hα₃, hβ₂, hβ₃, hβ₄]; ring)
          exact hcomm.trans hvv2
        simp only [mscPaperA10_entries, zero_smul, one_smul, neg_smul, add_zero, zero_add]
        refine ⟨?_, (add_mul v2 v v).trans (by rw [hv2v, show v * v = v2 from rfl, add_comm]),
          (mul_add v v2 v).trans (by rw [hvv2, show v * v = v2 from rfl, add_comm]),
          (add_neg_cancel_right v2 v).symm⟩
        change (v2 + v) * (v2 + v) = (q xp yp + 2) • v
        rw [add_mul, mul_add, mul_add, hv2v2, hv2v, hvv2, show v * v = v2 from rfl]
        ext <;> simp only [add_fst, add_snd, neg_fst, neg_snd, smul_fst, smul_snd] <;> ring
      exact Or.inr (Or.inr ⟨q xp yp + 2, ⟨(M.changeBasisAlgEquiv g).trans (castAlgEquiv hcb)⟩⟩)

theorem ratFunc_X_pow_ne_pow {K : Type*} [Field K] {k m : ℕ} (hm : m ≠ 0)
    (hnd : ¬ m ∣ k) (t : RatFunc K) : (RatFunc.X : RatFunc K) ^ k ≠ t ^ m := by
  intro heq; have hden : t.denom ^ m ≠ 0 := pow_ne_zero m t.denom_ne_zero
  have hpoly : Polynomial.X ^ k * t.denom ^ m = t.num ^ m := by
    apply RatFunc.algebraMap_injective K; rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
    have htd : t = algebraMap (Polynomial K) (RatFunc K) t.num /
        algebraMap (Polynomial K) (RatFunc K) t.denom := (RatFunc.num_div_denom t).symm
    rw [htd, div_pow] at heq
    simpa only [map_pow] using
      (eq_div_iff (pow_ne_zero m (RatFunc.algebraMap_ne_zero t.denom_ne_zero))).mp heq
  have hnum : t.num ≠ 0 := fun h0 ↦
    mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hden (by rw [hpoly, h0, zero_pow hm])
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero) hden,
    Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
  refine hnd ⟨t.num.natDegree - t.denom.natDegree, ?_⟩; rw [Nat.mul_sub]; omega

theorem not_isSimple_of_spanE2 {F : Type*} [Field F] {M : StructMatrix F}
    (h2 : M.α₂ = 0) (h3 : M.α₃ = 0) (h4 : M.α₄ = 0) : ¬ NonAssocAlgebra.IsSimple F M.Alg := by
  rw [NonAssocAlgebra.isSimple_iff_nontrivialTwoSidedIdeals_eq_empty M.finrank_alg]; intro he
  have hm : M.spanE2 ∈ NonAssocAlgebra.nontrivialTwoSidedIdeals F M.Alg :=
    ⟨M.isTwoSidedIdealSubmodule_spanE2_iff.mpr ⟨h2, h3, h4⟩, M.spanE2_ne_bot, M.spanE2_ne_top⟩
  rw [he] at hm; exact hm

theorem not_isSimple_of_spanVec {F : Type*} [Field F] {M : StructMatrix F} (y : F)
    (hy : y ∈ M.twoSidedIdealSlopeSet) : ¬ NonAssocAlgebra.IsSimple F M.Alg := by
  rw [NonAssocAlgebra.isSimple_iff_nontrivialTwoSidedIdeals_eq_empty M.finrank_alg]; intro he
  have hm : M.spanVec y ∈ NonAssocAlgebra.nontrivialTwoSidedIdeals F M.Alg :=
    ⟨(M.isTwoSidedIdealSubmodule_spanVec_iff y).mpr hy, M.spanVec_ne_bot y, M.spanVec_ne_top y⟩
  rw [he] at hm; exact hm

theorem rightTrace_eq_zero_congr {F : Type*} [Field F] {M N : StructMatrix F}
    (e : M.Alg ≃ₙₐ[F] N.Alg) :
    (M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) ↔ (N.rightTrace₁ = 0 ∧ N.rightTrace₂ = 0) := by
  obtain ⟨g, rfl⟩ := (nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩; have hd := gl2_det g
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by simp [rightTrace₁_changeBasis, h1, h2],
      by simp [rightTrace₂_changeBasis, h1, h2]⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [rightTrace₁_changeBasis] at h1; rw [rightTrace₂_changeBasis] at h2
  exact ⟨mul_left_cancel₀ hd (by linear_combination g 1 1 * h1 - g 1 0 * h2),
    mul_left_cancel₀ hd (by linear_combination -g 0 1 * h1 + g 0 0 * h2)⟩

end CoordinateHelpers

end Papers.arxiv_2403_15104
