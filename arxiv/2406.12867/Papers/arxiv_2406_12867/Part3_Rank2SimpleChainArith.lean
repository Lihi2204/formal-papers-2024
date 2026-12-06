module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengtang Tan, Shouchuan Zhang,
   "Classification of quasi-affine Generalized Dynkin Diagrams with Rank $3$ and Rank $2$",
   arXiv:2406.12867 (v1), https://arxiv.org/abs/2406.12867. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12867.Part3_Rank2SporadicAndClassical

import Mathlib.Tactic.Group

/-!
# Unconditional Arithmeticity of Rank-2 Simple Chains (`arXiv:2406.12867`)

Proves directly from Weyl-groupoid reflections (`ArithmeticRootSystem`) under standard Lean axioms
(`0` megatheorems) that every rank-2 simple chain (`IsSimpleChainGDD` / `IsClassicalType7GDD`) over
a characteristic-zero field is arithmetic (`IsArithmeticGDD`).
-/

public section

open scoped Matrix
open NicholsAlgebra
open NicholsAlgebra.GeneralizedDynkinDiagram
open PaperLib.NicholsAlgebra
open PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

namespace Papers.arxiv_2406_12867

private def IsRank2SimpleChainChamber {K : Type*} [CommRing K]
    (q : Matrix (Fin 2) (Fin 2) Kˣ) : Prop :=
  mutualBraiding q 0 1 ≠ 1 ∧
    (q 0 0 * mutualBraiding q 0 1 = 1 ∨ q 0 0 = -1) ∧
    (q 1 1 * mutualBraiding q 0 1 = 1 ∨ q 1 1 = -1)

private lemma neg_one_ne_one_unit {K : Type*} [Field K] [CharZero K] :
    (-1 : Kˣ) ≠ 1 := by
  intro h
  have hv : (-1 : K) = 1 := by simpa using congrArg Units.val h
  norm_num at hv

private lemma isRank2SimpleChainChamber_diag_ne_one {K : Type*} [Field K] [CharZero K]
    {q : Matrix (Fin 2) (Fin 2) Kˣ} (hq : IsRank2SimpleChainChamber q) (i : Fin 2) :
    q i i ≠ 1 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rcases hq.2.1 with hmul | hm1
    · intro h1; rw [h1, one_mul] at hmul; exact hq.1 hmul
    · rw [hm1]; exact neg_one_ne_one_unit
  · rcases hq.2.2 with hmul | hm1
    · intro h1; rw [h1, one_mul] at hmul; exact hq.1 hmul
    · rw [hm1]; exact neg_one_ne_one_unit

private lemma isRank2SimpleChainChamber_cartan {K : Type*} [Field K]
    {q : Matrix (Fin 2) (Fin 2) Kˣ} (hq : IsRank2SimpleChainChamber q)
    {i j : Fin 2} (hij : i ≠ j) :
    IsAdmissibleAt (valMatrix q) i j ∧
      rootStringLen (valMatrix q) i j = 1 ∧
      braidedCartanInt (valMatrix q) i j = -1 := by
  have hm_eq : mutualBraiding q i j = mutualBraiding q 0 1 := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · rfl
    · exact mutualBraiding_symm q 0 1
    · exact absurd rfl hij
  have hcond : q i i * mutualBraiding q i j = 1 ∨ q i i = -1 := by
    rw [hm_eq]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact hq.2.1
    · exact hq.2.2
  have hz0 : serreFactor (valMatrix q) i j 0 ≠ 0 := by
    rw [serreFactor_zero, mutualBraiding_valMatrix, hm_eq, sub_ne_zero]
    intro h1
    exact hq.1 (Units.ext h1.symm)
  have hz1 : serreFactor (valMatrix q) i j 1 = 0 := by
    rw [serreFactor_def, valMatrix_apply, mutualBraiding_valMatrix,
      QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    rcases hcond with hmul | hm1
    · rw [← Units.val_mul, hmul, Units.val_one, sub_self, mul_zero]
    · rw [hm1, Units.val_neg, Units.val_one, add_neg_cancel, zero_mul]
  have hmin : ∀ s < 1, serreFactor (valMatrix q) i j s ≠ 0 := by
    intro s hs
    obtain rfl : s = 0 := by omega
    exact hz0
  have hadm_len := rootStringLen_eq_of_serreFactor_eq_zero hij hz1 hmin
  refine ⟨hadm_len.1, hadm_len.2, ?_⟩
  rw [braidedCartanInt_of_ne _ hij, hadm_len.2]
  rfl

private lemma isRank2SimpleChainChamber_reflMatrix {K : Type*} [Field K]
    {q : Matrix (Fin 2) (Fin 2) Kˣ} (hq : IsRank2SimpleChainChamber q) (i : Fin 2) :
    IsRank2SimpleChainChamber (reflMatrix q i) := by
  have hc_self : braidedCartanInt (valMatrix q) i i = 2 := braidedCartanInt_self _ i
  have step_aux : ∀ (d_s d_o m : Kˣ), m ≠ 1 → (d_s * m = 1 ∨ d_s = -1) →
      (d_o * m = 1 ∨ d_o = -1) →
      let m' := d_s ^ (2 * (-1 : ℤ)) * m⁻¹
      let d_o' := d_o * d_s ^ ((-1 : ℤ) ^ 2) * m ^ (-(-1 : ℤ))
      m' ≠ 1 ∧ (d_s * m' = 1 ∨ d_s = -1) ∧ (d_o' * m' = 1 ∨ d_o' = -1) := by
    intro d_s d_o m hm hs ho
    dsimp only
    have hexp1 : d_s ^ (2 * (-1 : ℤ)) = (d_s ^ 2)⁻¹ := by
      rw [show (2 : ℤ) * (-1 : ℤ) = -((2 : ℕ) : ℤ) by ring, zpow_neg, zpow_natCast]
    have hexp2 : d_o * d_s ^ ((-1 : ℤ) ^ 2) * m ^ (-(-1 : ℤ)) = d_o * (d_s * m) := by
      rw [show (-1 : ℤ) ^ 2 = 1 by ring, neg_neg, zpow_one, zpow_one, mul_assoc]
    rw [hexp1, hexp2]
    rcases hs with hsm | hsm1
    · have hds : d_s = m⁻¹ := eq_inv_of_mul_eq_one_left hsm
      have hm' : (d_s ^ 2)⁻¹ * m⁻¹ = m := by rw [hds]; group
      rw [hm', hsm, mul_one]
      exact ⟨hm, Or.inl rfl, ho⟩
    · have hm' : (d_s ^ 2)⁻¹ * m⁻¹ = m⁻¹ := by rw [hsm1, neg_sq, one_pow, inv_one, one_mul]
      rw [hm']
      refine ⟨inv_ne_one.mpr hm, Or.inr hsm1, ?_⟩
      rcases ho with hom | hom1
      · right
        calc
          d_o * (d_s * m) = (d_o * m) * (-1) := by rw [hsm1, ← mul_assoc, mul_right_comm]
          _ = -1 := by rw [hom, one_mul]
      · left
        rw [hom1, hsm1]
        simp [mul_inv_cancel]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · have hc01 : braidedCartanInt (valMatrix q) 0 1 = -1 :=
      (isRank2SimpleChainChamber_cartan hq (by decide : (0 : Fin 2) ≠ 1)).2.2
    have hm' : mutualBraiding (reflMatrix q 0) 0 1 =
        q 0 0 ^ (2 * (-1 : ℤ)) * (mutualBraiding q 0 1)⁻¹ := by
      rw [reflMatrix, mutualBraiding_reflectBraiding_self_left hc_self, hc01]
    have hd0' : reflMatrix q 0 0 0 = q 0 0 := reflMatrix_self_self q 0
    have hd1' : reflMatrix q 0 1 1 =
        q 1 1 * q 0 0 ^ ((-1 : ℤ) ^ 2) * (mutualBraiding q 0 1) ^ (-(-1 : ℤ)) := by
      rw [reflMatrix, reflectBraiding_diag, hc01]
    rcases step_aux (q 0 0) (q 1 1) (mutualBraiding q 0 1) hq.1 hq.2.1 hq.2.2 with ⟨h1, h2, h3⟩
    exact ⟨hm' ▸ h1, by rwa [hd0', hm'], by rwa [hd1', hm']⟩
  · have hc10 : braidedCartanInt (valMatrix q) 1 0 = -1 :=
      (isRank2SimpleChainChamber_cartan hq (by decide : (1 : Fin 2) ≠ 0)).2.2
    have hm_sym : mutualBraiding q 1 0 = mutualBraiding q 0 1 := mutualBraiding_symm q 0 1
    have hm' : mutualBraiding (reflMatrix q 1) 0 1 =
        q 1 1 ^ (2 * (-1 : ℤ)) * (mutualBraiding q 0 1)⁻¹ := by
      rw [reflMatrix, mutualBraiding_reflectBraiding_self_right hc_self, hc10]
    have hd1' : reflMatrix q 1 1 1 = q 1 1 := reflMatrix_self_self q 1
    have hd0' : reflMatrix q 1 0 0 =
        q 0 0 * q 1 1 ^ ((-1 : ℤ) ^ 2) * (mutualBraiding q 0 1) ^ (-(-1 : ℤ)) := by
      rw [reflMatrix, reflectBraiding_diag, hc10, hm_sym]
    rcases step_aux (q 1 1) (q 0 0) (mutualBraiding q 0 1) hq.1 hq.2.2 hq.2.1 with ⟨h1, h2, h3⟩
    exact ⟨hm' ▸ h1, by rwa [hd0', hm'], by rwa [hd1', hm']⟩

private lemma isRank2SimpleChainChamber_reflMatrixWord {K : Type*} [Field K]
    {q : Matrix (Fin 2) (Fin 2) Kˣ} (hq : IsRank2SimpleChainChamber q) (w : List (Fin 2)) :
    IsRank2SimpleChainChamber (reflMatrixWord q w) := by
  induction w generalizing q with
  | nil => exact hq
  | cons i w ih => exact ih (isRank2SimpleChainChamber_reflMatrix hq i)

private noncomputable def rank2A2RootSet : Set (Fin 2 →₀ ℤ) :=
  let e0 : Fin 2 →₀ ℤ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℤ := Finsupp.single 1 1
  {e0, -e0, e1, -e1, e0 + e1, -(e0 + e1)}

private lemma rank2A2RootSet_finite : rank2A2RootSet.Finite := by
  unfold rank2A2RootSet
  exact Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))))

private lemma reflectVec_mem_rank2A2RootSet (i : Fin 2) {c : Fin 2 → ℤ}
    (hc_self : c i = 2) (hc_ne : ∀ j : Fin 2, i ≠ j → c j = -1)
    {v : Fin 2 →₀ ℤ} (hv : v ∈ rank2A2RootSet) :
    reflectVec i c v ∈ rank2A2RootSet := by
  let e0 : Fin 2 →₀ ℤ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℤ := Finsupp.single 1 1
  have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi_cases with rfl | rfl
  · have h0 : reflectVec 0 c e0 = -e0 := reflectVec_single_self 0 hc_self
    have h1 : reflectVec 0 c e1 = e0 + e1 := by
      rw [reflectVec_single_of_ne 0 c, hc_ne 1 (by decide)]
      abel
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0]; exact Or.inr (Or.inl rfl)
    · rw [reflectVec_neg, h0, neg_neg]; exact Or.inl rfl
    · rw [h1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [reflectVec_neg, h1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rw [reflectVec_add, h0, h1, neg_add_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [reflectVec_neg, reflectVec_add, h0, h1, neg_add_cancel_left]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have h1 : reflectVec 1 c e1 = -e1 := reflectVec_single_self 1 hc_self
    have h0 : reflectVec 1 c e0 = e0 + e1 := by
      rw [reflectVec_single_of_ne 1 c, hc_ne 0 (by decide)]
      abel
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [reflectVec_neg, h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rw [h1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [reflectVec_neg, h1, neg_neg]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [reflectVec_add, h0, h1, add_neg_cancel_right]; exact Or.inl rfl
    · rw [reflectVec_neg, reflectVec_add, h0, h1, add_neg_cancel_right]
      exact Or.inr (Or.inl rfl)

/-- Over any field of characteristic zero, every rank-2 simple chain (`IsSimpleChainGDD`) is
unconditionally arithmetic (`IsArithmeticGDD`), proved directly from Weyl-groupoid reflections
under standard Lean axioms (`0` megatheorems). -/
theorem IsSimpleChainGDD.isArithmeticGDD_fin2 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (hsc : IsSimpleChainGDD (by decide : 2 ≤ 2) D) : IsArithmeticGDD D := by
  rw [isSimpleChainGDD_iff, isSimpleChain_iff] at hsc
  have hconn : D.IsConnected := (isLabelledChain_fin2_iff_isConnected D).mp hsc.1
  have h0 := (simpleChainVertexCond_fin2_zero_iff D).mp (hsc.2 0)
  have h1 := (simpleChainVertexCond_fin2_one_iff D).mp (hsc.2 1)
  have hch : IsRank2SimpleChainChamber D.toUpperBraiding := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mutualBraiding_toUpperBraiding_of_ne D (by decide)]
      exact (isConnected_fin2_iff D).mp hconn
    · rw [toUpperBraiding_apply_self, mutualBraiding_toUpperBraiding_of_ne D (by decide)]
      exact h0
    · rw [toUpperBraiding_apply_self, mutualBraiding_toUpperBraiding_of_ne D (by decide)]
      exact h1
  rw [isArithmeticGDD_iff, isArithmetic_iff_toUpperBraiding, isArithmeticBraiding_iff]
  refine ⟨fun w i j ↦ ?_, fun w i ↦ ?_, rank2A2RootSet_finite.subset ?_⟩
  · by_cases hij : i = j
    · subst hij; exact isAdmissibleAt_self _ i
    · exact (isRank2SimpleChainChamber_cartan
        (isRank2SimpleChainChamber_reflMatrixWord hch w) hij).1
  · exact isRank2SimpleChainChamber_diag_ne_one
      (isRank2SimpleChainChamber_reflMatrixWord hch w) i
  · intro v hv
    rw [mem_weylRealRoots_iff] at hv
    rcases hv with ⟨w, j, rfl⟩
    have hmem : ∀ (l : List (Fin 2)) (q : Matrix (Fin 2) (Fin 2) Kˣ),
        IsRank2SimpleChainChamber q → ∀ u ∈ rank2A2RootSet,
          reflectVecWord q l u ∈ rank2A2RootSet := by
      intro l
      induction l with
      | nil => intro _ _ u hu; exact hu
      | cons i l ih =>
        intro q hq u hu
        rw [reflectVecWord_cons]
        exact reflectVec_mem_rank2A2RootSet i (braidedCartanInt_self _ i)
          (fun k hik ↦ (isRank2SimpleChainChamber_cartan hq hik).2.2)
          (ih (reflMatrix q i) (isRank2SimpleChainChamber_reflMatrix hq i) u hu)
    refine hmem w D.toUpperBraiding hch (Finsupp.single j 1) ?_
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- Unconditional arithmeticity of rank-2 `IsClassicalType7GDD` diagrams under standard Lean
axioms (`0` megatheorems). -/
theorem IsClassicalType7GDD.isArithmeticGDD_fin2_standard {K : Type*} [Field K] [CharZero K]
    {D : GDD 2 K} (h7 : IsClassicalType7GDD D) : IsArithmeticGDD D :=
  IsSimpleChainGDD.isArithmeticGDD_fin2 ((isClassicalType7GDD_fin2_iff_isSimpleChainGDD D).mp h7)

end Papers.arxiv_2406_12867
