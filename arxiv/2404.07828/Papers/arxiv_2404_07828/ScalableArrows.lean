module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07828.ScalableRegisters

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Scalable ZX-Calculus: Matrix Arrows and Block Rules

This module formalizes matrix arrows (Section 1.2, Eqs. `eq:arrow-def`, `eq:arrow-copy`,
`eq:arrow-block-matrix`) of Kissinger and van de Wetering (`arXiv:2404.07828`):

* **Matrix arrows (`rowArrow`, `arrow`)**: Eq. `eq:arrow-def`, with exact linear-map semantics
  `sem_rowArrow` and `sem_arrow` (`|x⟩ ↦ |A *ᵥ x⟩` up to nonzero scalar).
* **Row-arrow rules**: `rowArrow_zero`, `rowArrow_add` (using the derived Hopf law
  `CliffordZXEq.hopf`), `rowArrow_copy_z`, `rowArrow_delete_z`, `rowArrow_comp_arrow`, and
  `rowArrow_append`.
* **Scalable arrow rules in `CliffordZXEq`**:
  * `arrow_copy_z`, `arrow_delete_z`, and `arrow_copy_x` (Eq. `eq:arrow-copy`),
  * `arrow_comp` (`arrow A ∘ arrow B ≈ arrow (A * B)`),
  * `arrow_vstack`, `arrow_hstack`, and `arrow_block` (Eq. `eq:arrow-block-matrix`),
  * `arrow_id`, `arrow_perm` (`arrow (permMatrix e) ≈ wire e`), `wire_comp_arrow`,
    `arrow_comp_wire`, and `zCopy_wire`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram

/-! ### 1. Matrix arrows (`rowArrow`, `arrow`) and linear-map semantics -/

/-- Single-row linear map arrow `v : Fin m → ZMod 2` (`m → 1`), sending `|x⟩ ↦ |v ⬝ᵥ x⟩`. -/
@[expose] def rowArrow : {m : ℕ} → (Fin m → ZMod 2) → ZXDiagram m 1
  | 0, _ => xSpider 0 1 0
  | m + 1, v =>
    if v (Fin.last m) = 1 then
      comp (xSpider 2 1 0) (tens (rowArrow (fun i ↦ v i.castSucc)) (id 1))
    else
      comp (wire (finCongr (Nat.add_zero 1)))
        (tens (rowArrow (fun i ↦ v i.castSucc)) (zSpider 1 0 0))

/-- Matrix arrow `arrow A : m → n` (Eq. `eq:arrow-def`), sending `|x⟩ ↦ |A *ᵥ x⟩` up to nonzero
scalar factor. -/
@[expose] def arrow : {n m : ℕ} → Matrix (Fin n) (Fin m) (ZMod 2) → ZXDiagram m n
  | 0, m, _ => zEffectLayer m 0
  | n + 1, m, A =>
    comp (tens (arrow (fun i j ↦ A i.castSucc j)) (rowArrow (A (Fin.last n)))) (zCopy m)

theorem rowArrow_zero_cols (v : Fin 0 → ZMod 2) : rowArrow v = xSpider 0 1 0 := rfl
theorem rowArrow_succ {m : ℕ} (v : Fin (m + 1) → ZMod 2) :
    rowArrow v =
      if v (Fin.last m) = 1 then
        comp (xSpider 2 1 0) (tens (rowArrow (fun i ↦ v i.castSucc)) (id 1))
      else
        comp (wire (finCongr (Nat.add_zero 1)))
          (tens (rowArrow (fun i ↦ v i.castSucc)) (zSpider 1 0 0)) := rfl
theorem arrow_zero_rows {m : ℕ} (A : Matrix (Fin 0) (Fin m) (ZMod 2)) :
    arrow A = zEffectLayer m 0 := rfl
theorem arrow_succ {n m : ℕ} (A : Matrix (Fin (n + 1)) (Fin m) (ZMod 2)) :
    arrow A =
      comp (tens (arrow (fun i j ↦ A i.castSucc j)) (rowArrow (A (Fin.last n)))) (zCopy m) := rfl

private theorem zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem vecToZMod2_bitLeft_castSucc {m : ℕ} (x : Fin (m + 1) → Bool) (i : Fin m) :
    vecToZMod2 (bitLeft x) i = vecToZMod2 x i.castSucc := by
  simp only [vecToZMod2_apply, bitLeft_apply]; rfl

/-- Linear-map semantics of `rowArrow v`: `|x⟩ ↦ |v ⬝ᵥ x⟩` up to nonzero scalar. -/
theorem sem_rowArrow {m : ℕ} (v : Fin m → ZMod 2) :
    ScalarEq (rowArrow v).sem
      (Matrix.of fun y x ↦ if boolToZMod2 (y 0) = v ⬝ᵥ vecToZMod2 x then 1 else 0) := by
  induction m with
  | zero =>
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine ⟨(Real.sqrt 2 : ℂ), hsqrt_ne, ?_⟩
    ext y x
    rw [rowArrow, sem_xSpider_zero_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hsq : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (0 + 1) = (Real.sqrt 2 : ℂ) := by
      rw [zero_add, pow_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hpos.ne']
      exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [dotProduct]
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, hsq]
    by_cases h : boolToZMod2 (y 0) = 0 <;> simp [h]
  | succ m ih =>
    rcases ih (fun i ↦ v i.castSucc) with ⟨c, hc, hih⟩
    rw [rowArrow]
    by_cases hv : v (Fin.last m) = 1
    · simp only [hv, ↓reduceIte]
      have hsqrt_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
      refine ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c, mul_ne_zero hsqrt_ne hc, ?_⟩
      ext y x
      rw [sem_comp, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      let b0 : Bool := decide ((fun i : Fin m ↦ v i.castSucc) ⬝ᵥ vecToZMod2 (bitLeft x) = 1)
      let z0 : Fin (1 + 1) → Bool := bitAppend (fun _ ↦ b0) (bitRight x)
      have hb0 : boolToZMod2 b0 = (fun i : Fin m ↦ v i.castSucc) ⬝ᵥ vecToZMod2 (bitLeft x) := by
        simp only [b0]
        rcases zmod2_eq_zero_or_one ((fun i : Fin m ↦ v i.castSucc) ⬝ᵥ vecToZMod2 (bitLeft x))
          with h | h <;> simp [h]
      rw [Finset.sum_eq_single z0]
      · rw [sem_xSpider_zero_apply, sem_tens_apply, hih, sem_id]
        have hz0l : bitLeft z0 = fun _ ↦ b0 := bitLeft_bitAppend _ _
        have hz0r : bitRight z0 = bitRight x := bitRight_bitAppend _ _
        rw [hz0l, hz0r, Matrix.one_apply_eq]
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hb0, ↓reduceIte, mul_one]
        have hsq : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 + 1) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          have h2 : (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) = 1 := by
            rw [pow_two, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            push_cast; norm_num
          calc (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 + 1) =
              ((2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by ring
            _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rw [h2, one_mul]
        rw [hsq]
        have hdot : v ⬝ᵥ vecToZMod2 x =
            (fun i : Fin m ↦ v i.castSucc) ⬝ᵥ vecToZMod2 (bitLeft x) +
              boolToZMod2 (x (Fin.last m)) := by
          rw [dotProduct, dotProduct, Fin.sum_univ_castSucc, hv, one_mul]
          simp only [vecToZMod2_bitLeft_castSucc]
          simp only [vecToZMod2_apply]
        have hsum2 : (∑ i : Fin 2, boolToZMod2 (z0 i)) = v ⬝ᵥ vecToZMod2 x := by
          rw [Fin.sum_univ_two, hdot, ← hb0]; rfl
        simp only [Fin.sum_univ_one, hsum2]
        split_ifs <;> ring
      · intro z _ hz
        rw [sem_tens_apply, hih, sem_id, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.one_apply]
        by_cases hr : bitRight z = bitRight x
        · have hl : boolToZMod2 (bitLeft z 0) ≠
              (fun i : Fin m ↦ v i.castSucc) ⬝ᵥ vecToZMod2 (bitLeft x) := by
            intro heq
            apply hz
            ext k
            refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
            · fin_cases i
              have hb : bitLeft z 0 = b0 := by
                rw [← hb0] at heq
                cases h1 : bitLeft z 0 <;> cases h2 : b0 <;> simp [h1, h2] at heq ⊢
              change z (Fin.castAdd 1 0) = bitAppend (fun _ ↦ b0) (bitRight x) (Fin.castAdd 1 0)
              rw [bitAppend_castAdd]
              exact hb
            · change z (Fin.natAdd 1 j) = bitAppend (fun _ ↦ b0) (bitRight x) (Fin.natAdd 1 j)
              rw [bitAppend_natAdd]
              exact congrFun hr j
          simp [hl]
        · simp [hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hv0 : v (Fin.last m) = 0 := by
        rcases zmod2_eq_zero_or_one (v (Fin.last m)) with h | h
        · exact h
        · exact absurd h hv
      simp only [hv, ↓reduceIte]
      refine ⟨c, hc, ?_⟩
      ext y x
      rw [sem_wire_comp, sem_tens_apply, hih]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, sem_zSpider_apply,
        Fin.forall_fin_one, Fin.forall_fin_zero, Fin.isValue, and_true, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero]
      have hz1 : (if bitRight x 0 = false then (1 : ℂ) else 0) +
          (if bitRight x 0 = true then 1 else 0) = 1 := by
        cases bitRight x 0 <;> simp
      rw [hz1, mul_one]
      have hdot : v ⬝ᵥ vecToZMod2 x =
          (fun i : Fin m ↦ v i.castSucc) ⬝ᵥ vecToZMod2 (bitLeft x) := by
        rw [dotProduct, dotProduct, Fin.sum_univ_castSucc, hv0, zero_mul, add_zero]
        simp only [vecToZMod2_bitLeft_castSucc]
      have hy0 : bitLeft (y ∘ finCongr (Nat.add_zero 1)) 0 = y 0 := rfl
      rw [hy0, hdot]

/-- **Semantics of scalable matrix arrows** (Eq. `eq:arrow-def`):
`⟦arrow A⟧ ∝ (|x⟩ ↦ |A *ᵥ x⟩)`. -/
theorem sem_arrow {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    ScalarEq (arrow A).sem
      (Matrix.of fun y x ↦ if vecToZMod2 y = A *ᵥ vecToZMod2 x then 1 else 0) := by
  induction n with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    ext y x
    rw [arrow, sem_zEffectLayer_zero, one_smul, Matrix.of_apply]
    have heq : vecToZMod2 y = A *ᵥ vecToZMod2 x := funext fun i ↦ i.elim0
    simp [heq]
  | succ n ih =>
    rcases ih (fun i j ↦ A i.castSucc j) with ⟨c₁, hc₁, h1⟩
    rcases sem_rowArrow (A (Fin.last n)) with ⟨c₂, hc₂, h2⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    ext y x
    rw [arrow, sem_comp, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [Finset.sum_eq_single (bitAppend x x)]
    · rw [sem_tens_apply, sem_zCopy_apply, h1, h2]
      simp only [bitLeft_bitAppend, bitRight_bitAppend, and_self, ↓reduceIte, mul_one,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      have hcond : (vecToZMod2 y = A *ᵥ vecToZMod2 x) ↔
          (vecToZMod2 (bitLeft y) = (fun i j ↦ A i.castSucc j) *ᵥ vecToZMod2 x) ∧
          (boolToZMod2 (bitRight y 0) = A (Fin.last n) ⬝ᵥ vecToZMod2 x) := by
        have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by ext; simp
        constructor
        · intro h
          refine ⟨funext fun i ↦ ?_, ?_⟩
          · rw [vecToZMod2_bitLeft_castSucc]
            exact congrFun h i.castSucc
          · have hl := congrFun h (Fin.last n)
            simpa [Matrix.mulVec, vecToZMod2_apply, bitRight_apply, hlast] using hl
        · rintro ⟨hl, hr⟩
          ext k
          refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · simpa [Matrix.mulVec, vecToZMod2_apply, bitRight_apply, hlast] using hr
          · rw [← vecToZMod2_bitLeft_castSucc]
            exact congrFun hl i
      rw [if_congr hcond rfl rfl]
      by_cases hA : vecToZMod2 (bitLeft y) = (fun i j ↦ A i.castSucc j) *ᵥ vecToZMod2 x <;>
        by_cases hB : boolToZMod2 (bitRight y 0) = A (Fin.last n) ⬝ᵥ vecToZMod2 x <;>
        simp [hA, hB]
    · intro z _ hz
      rw [sem_zCopy_apply]
      have hne : ¬ (bitLeft z = x ∧ bitRight z = x) := by
        rintro ⟨hl, hr⟩
        exact hz (by rw [← bitAppend_bitLeft_bitRight z, hl, hr])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### 2. Row-arrow laws in `CliffordZXEq` -/

/-- Zero row arrow decomposes as `xSpider 0 1 0 ∘ zEffectLayer m 0`. -/
theorem CliffordZXEq.rowArrow_zero (m : ℕ) :
    CliffordZXEq (rowArrow (0 : Fin m → ZMod 2)) (comp (xSpider 0 1 0) (zEffectLayer m 0)) := by
  induction m with
  | zero => exact CliffordZXEq.symm (CliffordZXEq.comp_id _)
  | succ m ih =>
    have h0 : (0 : Fin (m + 1) → ZMod 2) (Fin.last m) ≠ 1 := by simp
    have hsub : (fun i : Fin m ↦ (0 : Fin (m + 1) → ZMod 2) i.castSucc) = 0 := rfl
    rw [rowArrow]
    simp only [h0, ↓reduceIte, hsub]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong ih (CliffordZXEq.symm (CliffordZXEq.id_comp _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_zero_right (xSpider 0 1 0)) (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)

/-- **Row-arrow addition (Hopf-powered)**:
`xSpider 2 1 0 ∘ (rowArrow u ⊗ rowArrow v) ∘ zCopy m ≈ rowArrow (u + v)`. -/
theorem CliffordZXEq.rowArrow_add {m : ℕ} (u v : Fin m → ZMod 2) :
    CliffordZXEq
      (comp (xSpider 2 1 0) (comp (tens (rowArrow u) (rowArrow v)) (zCopy m)))
      (rowArrow (u + v)) := by
  induction m with
  | zero =>
    have h1 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    have hx : CliffordZXEq (comp (xSpider 2 1 0) (tens (xSpider 0 1 0) (xSpider 0 1 0)))
        (xSpider 0 1 0) := by
      have hsp : CliffordZXEq (tens (xSpider 0 1 0) (xSpider 0 1 0))
          (comp (tens (xSpider 0 1 0) (id 1)) (tens (id 0) (xSpider 0 1 0))) :=
        CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsp) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      have hzl := CliffordZXEq.xSpider_zero_left
      rw [h1] at hzl
      have hzl' : CliffordZXEq (comp (xSpider 2 1 0) (tens (xSpider 0 1 0) (id 1))) (id 1) :=
        CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hzl
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hzl' (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
      have hz0 := CliffordZXEq.tens_zero_left (xSpider 0 1 0)
      have h00 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      rw [h1, h00] at hz0
      exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans hz0 (CliffordZXEq.comp_id _))
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_id _)) hx
  | succ m ih =>
    let u' : Fin m → ZMod 2 := fun i ↦ u i.castSucc
    let v' : Fin m → ZMod 2 := fun i ↦ v i.castSucc
    have huv' : (fun i : Fin m ↦ (u + v) i.castSucc) = u' + v' := rfl
    have hx3 : CliffordZXEq (comp (xSpider 2 1 0) (tens (xSpider 2 1 0) (id 1)))
        (xSpider 3 1 0) := by
      have hf := CliffordZXEq.xSpider_fuse 2 0 1 1 0 0
      have hz := CliffordZXEq.tens_zero_left (xSpider 2 1 0)
      have ha0 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      have ha2 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
      have ha_ass : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by
        ext i; fin_cases i <;> rfl
      rw [ha0, ha2] at hz; rw [ha_ass] at hf
      have hfx' : CliffordZXEq
          (comp (tens (id 0) (xSpider 2 1 0)) (comp (wire (Equiv.refl (Fin 2)))
            (tens (xSpider 2 1 0) (id 1))))
          (xSpider 3 1 0) := by simpa using hf
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.trans
        (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.id_comp _))) hfx')
    have h4x : CliffordZXEq
        (comp (xSpider 2 1 0) (comp (tens (xSpider 2 1 0) (xSpider 2 1 0))
          (wire (midSwap 1 1 1 1))))
        (comp (xSpider 2 1 0) (tens (xSpider 2 1 0) (xSpider 2 1 0))) := by
      have hx4 : CliffordZXEq (comp (xSpider 2 1 0) (tens (xSpider 2 1 0) (xSpider 2 1 0)))
          (xSpider 4 1 0) := by
        have hstep2 : CliffordZXEq (comp (xSpider 3 1 0) (tens (id 2) (xSpider 2 1 0)))
            (xSpider 4 1 0) := by
          have hf := CliffordZXEq.xSpider_fuse 2 0 2 1 0 0
          have hz := CliffordZXEq.tens_zero_left (xSpider 3 1 0)
          have ha0 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
          have ha3 : finCongr (Nat.zero_add 3) = Equiv.refl (Fin 3) := by ext i; fin_cases i <;> rfl
          have ha_ass : finCongr (Nat.add_assoc 0 1 2) = Equiv.refl (Fin 3) := by
            ext i; fin_cases i <;> rfl
          rw [ha0, ha3] at hz; rw [ha_ass] at hf
          have hfx' : CliffordZXEq
              (comp (tens (id 0) (xSpider 3 1 0)) (comp (wire (Equiv.refl (Fin 3)))
                (tens (xSpider 2 1 0) (id 2))))
              (xSpider 4 1 0) := by simpa using hf
          have hsw := CliffordZXEq.tens_swap (xSpider 2 1 0) (id 2)
          have hinv2 : CliffordZXEq (comp (wire (blockSwap 2 2)) (wire (blockSwap 2 2))) (id 4) :=
            CliffordZXEq.trans (CliffordZXEq.wire_comp _ _)
              (CliffordZXEq.wire_eq_id (by ext i; fin_cases i <;> decide))
          have hp3 : CliffordZXEq (comp (xSpider 3 1 0) (wire (blockSwap 1 2))) (xSpider 3 1 0) :=
            CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.xSpider_perm (blockSwap 1 2) (Equiv.refl (Fin 1)) 0)
          have hp4 : CliffordZXEq (comp (xSpider 4 1 0) (wire (blockSwap 2 2))) (xSpider 4 1 0) :=
            CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.xSpider_perm (blockSwap 2 2) (Equiv.refl (Fin 1)) 0)
          refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm hinv2)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
              (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                (CliffordZXEq.symm hsw))
                (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
                  (CliffordZXEq.comp_cong hp3 (CliffordZXEq.refl _)))))
            (CliffordZXEq.refl _)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong
            (CliffordZXEq.trans
              (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.trans
                (CliffordZXEq.symm (CliffordZXEq.id_comp _))
                (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _))
              (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                (CliffordZXEq.symm (CliffordZXEq.id_comp _))) hfx'))
            (CliffordZXEq.refl _)) hp4
        have hsp : CliffordZXEq (tens (xSpider 2 1 0) (xSpider 2 1 0))
            (comp (tens (xSpider 2 1 0) (id 1)) (tens (id 2) (xSpider 2 1 0))) :=
          CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
            (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsp)
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.trans (CliffordZXEq.comp_cong hx3 (CliffordZXEq.refl _)) hstep2))
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hx4 (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans ?_ (CliffordZXEq.symm hx4)
      exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.xSpider_perm (midSwap 1 1 1 1) (Equiv.refl (Fin 1)) 0)
    -- Case split on `(u (Fin.last m), v (Fin.last m)) ∈ {0, 1}²`
    rcases zmod2_eq_zero_or_one (u (Fin.last m)) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (v (Fin.last m)) with hv | hv
    · -- Case `(0, 0)`
      have huv0 : (u + v) (Fin.last m) = 0 := by simp [hu, hv]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [rowArrow, hu, hv, huv0, h01, ↓reduceIte, huv']
      have hz20 : CliffordZXEq (comp (tens (zSpider 1 0 0) (zSpider 1 0 0)) (zSpider 1 2 0))
          (comp (wire (finCongr (Nat.add_zero 0)).symm) (zSpider 1 0 0)) := by
        have hsp : CliffordZXEq (tens (zSpider 1 0 0) (zSpider 1 0 0))
            (comp (tens (zSpider 1 0 0) (id 0)) (tens (id 1) (zSpider 1 0 0))) :=
          CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
            (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
        have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
        have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
        have htz := CliffordZXEq.tens_zero_right (zSpider 1 0 0)
        rw [h00, h10] at htz; rw [h00]
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (by have hdr := CliffordZXEq.zSpider_delete_right; rw [h10] at hdr; exact hdr))) ?_
        exact CliffordZXEq.trans (CliffordZXEq.comp_id _)
          (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      have hnat := CliffordZXEq.midSwap_natural (rowArrow u') (rowArrow v')
        (zSpider 1 0 0) (zSpider 1 0 0)
      have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      have hw_top : CliffordZXEq
          (comp (tens (wire (finCongr (Nat.add_zero 1))) (wire (finCongr (Nat.add_zero 1))))
            (wire (midSwap 1 1 0 0)))
          (wire (finCongr (Nat.add_zero 2))) := by
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
          (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.wire_comp_eq ?_
        ext k; fin_cases k <;> decide
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.tens_comp
            (wire (finCongr (Nat.add_zero 1))) (tens (rowArrow u') (zSpider 1 0 0))
            (wire (finCongr (Nat.add_zero 1))) (tens (rowArrow v') (zSpider 1 0 0))))
          (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat) (CliffordZXEq.refl _))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hw_top (CliffordZXEq.tens_comp _ _ _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.tens_zero_right (xSpider 2 1 0)))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.tens_cong (ih u' v') ?_
      rw [h00] at hz20
      exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans hz20 (CliffordZXEq.id_comp _))
    · -- Case `(0, 1)`
      have huv1 : (u + v) (Fin.last m) = 1 := by simp [hu, hv]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [rowArrow, hu, hv, huv1, h01, ↓reduceIte, huv']
      have hnat := CliffordZXEq.midSwap_natural (rowArrow u') (rowArrow v')
        (zSpider 1 0 0) (id 1)
      have hw_top : CliffordZXEq
          (comp (xSpider 2 1 0)
            (comp (tens (wire (finCongr (Nat.add_zero 1))) (xSpider 2 1 0))
              (wire (midSwap 1 1 0 1))))
          (comp (xSpider 2 1 0) (tens (xSpider 2 1 0) (wire (finCongr (Nat.zero_add 1))))) := by
        have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
        have hm_eq : midSwap 1 1 0 1 = finCongr (Nat.add_assoc 1 1 1) := by
          ext i; fin_cases i <;> decide
        rw [h10, hm_eq]
        exact CliffordZXEq.symm CliffordZXEq.xSpider_add_assoc
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.tens_comp
            (wire (finCongr (Nat.add_zero 1))) (tens (rowArrow u') (zSpider 1 0 0))
            (xSpider 2 1 0) (tens (rowArrow v') (id 1))))
          (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat) (CliffordZXEq.refl _))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.tens_comp _ _ _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hw_top (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (ih u' v') CliffordZXEq.zSpider_delete_left)
    · -- Case `(1, 0)`
      have huv1 : (u + v) (Fin.last m) = 1 := by simp [hu, hv]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [rowArrow, hu, hv, huv1, h01, ↓reduceIte, huv']
      have hnat := CliffordZXEq.midSwap_natural (rowArrow u') (rowArrow v')
        (id 1) (zSpider 1 0 0)
      have hw_top : CliffordZXEq
          (comp (xSpider 2 1 0)
            (comp (tens (xSpider 2 1 0) (wire (finCongr (Nat.add_zero 1))))
              (wire (midSwap 1 1 1 0))))
          (comp (xSpider 2 1 0) (tens (xSpider 2 1 0) (wire (finCongr (Nat.add_zero 1))))) := by
        have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
        rw [h10]
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong hx3 (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans ?_ (CliffordZXEq.symm hx3)
        exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.xSpider_perm (midSwap 1 1 1 0) (Equiv.refl (Fin 1)) 0)
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.tens_comp
            (xSpider 2 1 0) (tens (rowArrow u') (id 1))
            (wire (finCongr (Nat.add_zero 1))) (tens (rowArrow v') (zSpider 1 0 0))))
          (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat) (CliffordZXEq.refl _))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.tens_comp _ _ _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hw_top (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (ih u' v') CliffordZXEq.zSpider_delete_right)
    · -- Case `(1, 1)` — uses the Hopf law `CliffordZXEq.hopf`!
      have huv0 : (u + v) (Fin.last m) = 0 := by simp only [Pi.add_apply, hu, hv]; decide
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [rowArrow, hu, hv, huv0, h01, ↓reduceIte, huv']
      have hnat := CliffordZXEq.midSwap_natural (rowArrow u') (rowArrow v') (id 1) (id 1)
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.tens_comp
            (xSpider 2 1 0) (tens (rowArrow u') (id 1))
            (xSpider 2 1 0) (tens (rowArrow v') (id 1))))
          (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat) (CliffordZXEq.refl _))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong h4x (CliffordZXEq.tens_comp _ _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (ih u' v')
            (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_tens_id 1 1)
                (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _)))
              CliffordZXEq.hopf)))) ?_
      have hsep : CliffordZXEq
          (tens (rowArrow (u' + v')) (comp (xSpider 0 1 0) (zSpider 1 0 0)))
          (comp (tens (id 1) (xSpider 0 1 0)) (tens (rowArrow (u' + v')) (zSpider 1 0 0))) :=
        CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _)))
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsep) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      have hxr := CliffordZXEq.xSpider_zero_right
      have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
      rw [h10] at hxr
      have hxr' : CliffordZXEq (comp (xSpider 2 1 0) (tens (id 1) (xSpider 0 1 0)))
          (wire (finCongr (Nat.add_zero 1))) := by
        rw [h10]
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hxr
      exact CliffordZXEq.comp_cong hxr' (CliffordZXEq.refl _)

/-- `zSpider 1 2 0` copies `rowArrow v`. -/
theorem CliffordZXEq.rowArrow_copy_z {m : ℕ} (v : Fin m → ZMod 2) :
    CliffordZXEq (comp (zSpider 1 2 0) (rowArrow v))
      (comp (tens (rowArrow v) (rowArrow v)) (zCopy m)) := by
  induction m with
  | zero =>
    have h0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    refine CliffordZXEq.trans (CliffordZXEq.copy_state 2 0) ?_
    refine CliffordZXEq.trans (CliffordZXEq.xStateLayer_add 1 1 0) ?_
    have h1 : CliffordZXEq (xStateLayer 1 0) (xSpider 0 1 0) := by
      have hz := CliffordZXEq.tens_zero_left (xSpider 0 1 0)
      have h10 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      have h00 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      rw [h10, h00] at hz
      change CliffordZXEq (comp (tens (id 0) (xSpider 0 1 0)) (wire (finCongr (Nat.add_zero 0)))) _
      rw [h0]
      exact CliffordZXEq.trans (CliffordZXEq.comp_id _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))
    rw [h0]
    exact CliffordZXEq.trans (CliffordZXEq.comp_id _)
      (CliffordZXEq.trans (CliffordZXEq.tens_cong h1 h1)
        (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
  | succ m ih =>
    let v' : Fin m → ZMod 2 := fun i ↦ v i.castSucc
    rw [rowArrow]
    by_cases hv : v (Fin.last m) = 1
    · simp only [hv, ↓reduceIte]
      have hnat := CliffordZXEq.midSwap_natural (rowArrow v') (rowArrow v') (id 1) (id 1)
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong CliffordZXEq.bialgebra
        (CliffordZXEq.refl _)) ?_
      rw [← midSwap_ones]
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
              (CliffordZXEq.tens_cong (ih v') (CliffordZXEq.comp_id _)))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
            (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
              (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 1))
                (CliffordZXEq.refl _)))
              (CliffordZXEq.symm (CliffordZXEq.tens_comp
                (tens (rowArrow v') (rowArrow v')) (zCopy m)
                (tens (id 1) (id 1)) (zSpider 1 2 0))))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hnat (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.tens_comp _ _ _ _) (CliffordZXEq.refl _)
    · simp only [hv, ↓reduceIte]
      have hz20 : CliffordZXEq (zSpider 1 0 0)
          (comp (wire (finCongr (Nat.add_zero 0)))
            (comp (tens (zSpider 1 0 0) (zSpider 1 0 0)) (zSpider 1 2 0))) := by
        have hsp : CliffordZXEq (tens (zSpider 1 0 0) (zSpider 1 0 0))
            (comp (tens (zSpider 1 0 0) (id 0)) (tens (id 1) (zSpider 1 0 0))) :=
          CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
            (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
        have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
        have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
        have htz := CliffordZXEq.tens_zero_right (zSpider 1 0 0)
        rw [h00, h10] at htz; rw [h00]
        refine CliffordZXEq.symm ?_
        refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (by have hdr := CliffordZXEq.zSpider_delete_right; rw [h10] at hdr; exact hdr))) ?_
        exact CliffordZXEq.comp_id _
      have hnat := CliffordZXEq.midSwap_natural (rowArrow v') (rowArrow v')
        (zSpider 1 0 0) (zSpider 1 0 0)
      have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      have hw : CliffordZXEq
          (wire (finCongr (Nat.add_zero 2)))
          (comp (tens (wire (finCongr (Nat.add_zero 1))) (wire (finCongr (Nat.add_zero 1))))
            (wire (midSwap 1 1 0 0))) := by
        refine CliffordZXEq.symm ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
          (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.wire_comp_eq ?_
        ext k; fin_cases k <;> decide
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.tens_zero_right (zSpider 1 2 0)))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (ih v') (CliffordZXEq.trans (CliffordZXEq.id_comp _) hz20)))) ?_
      rw [h00]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.tens_comp
          (tens (rowArrow v') (rowArrow v')) (zCopy m)
          (tens (zSpider 1 0 0) (zSpider 1 0 0)) (zSpider 1 2 0)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hw (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hnat (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.tens_comp _ _ _ _) (CliffordZXEq.refl _)

/-- `zSpider 1 0 0` deletes `rowArrow v`. -/
theorem CliffordZXEq.rowArrow_delete_z {m : ℕ} (v : Fin m → ZMod 2) :
    CliffordZXEq (comp (zSpider 1 0 0) (rowArrow v)) (zEffectLayer m 0) := by
  induction m with
  | zero => exact CliffordZXEq.zEffect_copy_x 0 0
  | succ m ih =>
    let v' : Fin m → ZMod 2 := fun i ↦ v i.castSucc
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [rowArrow]
    by_cases hv : v (Fin.last m) = 1
    · simp only [hv, ↓reduceIte]
      have hz2 : CliffordZXEq (zEffectLayer 2 0)
          (comp (wire (finCongr (Nat.add_zero 0))) (tens (zSpider 1 0 0) (zSpider 1 0 0))) := by
        have h1 : CliffordZXEq (zEffectLayer 1 0) (zSpider 1 0 0) := by
          have hz := CliffordZXEq.tens_zero_left (zSpider 1 0 0)
          have h10 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
          have h00' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
          rw [h10, h00'] at hz
          change CliffordZXEq (comp (wire (finCongr (Nat.add_zero 0)))
            (tens (id 0) (zSpider 1 0 0))) _
          rw [h00]
          exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))
        exact CliffordZXEq.trans (CliffordZXEq.zEffectLayer_add 1 1 0)
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.tens_cong h1 h1))
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.zEffect_copy_x 2 0) hz2) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (ih v') (CliffordZXEq.comp_id _))
    · simp only [hv, ↓reduceIte]
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.tens_zero_right (zSpider 1 0 0)))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (ih v') (CliffordZXEq.id_comp _))


end ZXDiagram

end Papers.arxiv_2404_07828
