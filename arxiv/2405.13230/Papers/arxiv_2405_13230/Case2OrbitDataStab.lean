module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.Case2OrbitDataBase

import Mathlib.Tactic.FinCases

/-!
# Case 2 Hyperplane Embeddings, Involutions, and Flag Stabilizer Factorization

Defines the explicit embeddings `phi1Equiv`, `phi2Equiv` ($H_1, H_2 \simeq \mathbb{F}_2^5$),
the involutions `tau5GL` and `tau6GL`, and the exact flag-stabilizer factorization
`Stab_{GL(5, 2)}(R, r₁, badexSolid1) = {1, tau5GL} * M₉₆ * T₁₆` together with the lift
`liftT16GL : Fin 16 → GL (Fin 6) (ZMod 2)` intertwining `t16GL` with `phi1Sub`, for Case 2 of
Crnković, De Boeck, Pavese, and Švob (`arXiv:2405.13230`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph
open scoped Matrix

section LocalBitHelpers

private def bitMat5Eq (a b : BitMat5) : Bool :=
  a.r0 == b.r0 && a.r1 == b.r1 && a.r2 == b.r2 && a.r3 == b.r3 && a.r4 == b.r4

private lemma bitMat5_eq_of_bool {a b : BitMat5} (h : bitMat5Eq a b = true) : a = b := by
  cases a; cases b
  simp only [bitMat5Eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  subst h0 h1 h2 h3 h4; rfl

private lemma bitMat5_ext {a b : BitMat5} (h0 : a.r0 = b.r0) (h1 : a.r1 = b.r1)
    (h2 : a.r2 = b.r2) (h3 : a.r3 = b.r3) (h4 : a.r4 = b.r4) : a = b := by
  cases a; cases b; dsimp at h0 h1 h2 h3 h4; subst h0 h1 h2 h3 h4; rfl

private lemma bitMat5_ext_of_toFun {a b : BitMat5} (h : a.toFun = b.toFun) : a = b :=
  bitMat5_ext (congrFun h 0) (congrFun h 1) (congrFun h 2) (congrFun h 3) (congrFun h 4)

private def bitMat6Eq (a b : BitMat6) : Bool :=
  a.r0 == b.r0 && a.r1 == b.r1 && a.r2 == b.r2 &&
    a.r3 == b.r3 && a.r4 == b.r4 && a.r5 == b.r5

private lemma bitMat6_eq_of_bool {a b : BitMat6} (h : bitMat6Eq a b = true) : a = b := by
  cases a; cases b
  simp only [bitMat6Eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  subst h0 h1 h2 h3 h4 h5; rfl

private lemma bitMat5_toMat_one :
    bitOneMat5.toMat = (1 : Matrix (Fin 5) (Fin 5) (ZMod 2)) :=
  matrix5ToBit_injective (by rw [matrix5ToBit_toMat]; ext i; fin_cases i <;> decide)

private lemma matrix5ToBit_one : matrix5ToBit (1 : Matrix (Fin 5) (Fin 5) (ZMod 2)) =
    bitOneMat5.toFun := by
  rw [← bitMat5_toMat_one, matrix5ToBit_toMat]

private lemma bitMat6_toMat_one :
    bitOneMat6.toMat = (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) :=
  matrix6ToBit_injective (by rw [matrix6ToBit_toMat]; ext i; fin_cases i <;> decide)

private lemma matrix6ToBit_one : matrix6ToBit (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) =
    bitOneMat6.toFun := by
  rw [← bitMat6_toMat_one, matrix6ToBit_toMat]

private lemma bitMat5_mul_toMat (a b : BitMat5) : (a.mul b).toMat = a.toMat * b.toMat := by
  apply matrix5ToBit_injective
  rw [matrix5ToBit_mul, matrix5ToBit_toMat, matrix5ToBit_toMat, matrix5ToBit_toMat, BitMat5.mul_eq]

private lemma bitMat5_mul_assoc (a b c : BitMat5) : (a.mul b).mul c = a.mul (b.mul c) := by
  apply bitMat5_ext_of_toFun
  rw [← matrix5ToBit_toMat, ← matrix5ToBit_toMat (a.mul (b.mul c))]
  congr 1
  rw [bitMat5_mul_toMat, bitMat5_mul_toMat, bitMat5_mul_toMat, bitMat5_mul_toMat, Matrix.mul_assoc]

private lemma bitMat5_one_mul (a : BitMat5) : bitOneMat5.mul a = a := by
  apply bitMat5_ext_of_toFun
  rw [← matrix5ToBit_toMat, bitMat5_mul_toMat, bitMat5_toMat_one, Matrix.one_mul,
    matrix5ToBit_toMat]

private lemma bitMat5_mul_one (a : BitMat5) : a.mul bitOneMat5 = a := by
  apply bitMat5_ext_of_toFun
  rw [← matrix5ToBit_toMat, bitMat5_mul_toMat, bitMat5_toMat_one, Matrix.mul_one,
    matrix5ToBit_toMat]

private lemma bitMat5_vecMul_assoc (a b : BitMat5) (v : Fin 32) :
    (a.mul b).vecMul v = b.vecMul (a.vecMul v) := by
  let w := vec5Equiv.symm v
  have h1 : (a.mul b).vecMul v = vec5Equiv (w ᵥ* (a.mul b).toMat) := by
    rw [vec5Equiv_vecMul, matrix5ToBit_toMat, ← BitMat5.vecMul_eq, vec5Equiv.apply_symm_apply]
  have h2 : b.vecMul (a.vecMul v) = vec5Equiv ((w ᵥ* a.toMat) ᵥ* b.toMat) := by
    rw [vec5Equiv_vecMul, matrix5ToBit_toMat, ← BitMat5.vecMul_eq,
      vec5Equiv_vecMul, matrix5ToBit_toMat, ← BitMat5.vecMul_eq, vec5Equiv.apply_symm_apply]
  rw [h1, h2, bitMat5_mul_toMat, Matrix.vecMul_vecMul]

private lemma matrix5ToBit_mul_bit {a b : GL (Fin 5) (ZMod 2)} {A B : BitMat5}
    (ha : matrix5ToBit a.1 = A.toFun) (hb : matrix5ToBit b.1 = B.toFun) :
    matrix5ToBit (a * b).1 = (A.mul B).toFun := by
  rw [Matrix.GeneralLinearGroup.coe_mul, matrix5ToBit_mul, ha, hb, ← BitMat5.mul_eq]

private lemma matrix6ToBit_mul_bit {a b : GL (Fin 6) (ZMod 2)} {A B : BitMat6}
    (ha : matrix6ToBit a.1 = A.toFun) (hb : matrix6ToBit b.1 = B.toFun) :
    matrix6ToBit (a * b).1 = (A.mul B).toFun := by
  rw [Matrix.GeneralLinearGroup.coe_mul, matrix6ToBit_mul, ha, hb, ← BitMat6.mul_eq]

private lemma mem_h0Sub_iff_dotZeroBit6 (v : Fin 6 → ZMod 2) :
    v ∈ h0Sub ↔ dotZeroBit6 32 (vec6Equiv v) = true := by
  rw [h0Sub_def, mem_hyperplane6OfNormal_iff, dotZeroBit6_eq_true_iff, vec6Equiv.symm_apply_apply]

private lemma mem_h1Sub_iff_dotZeroBit6 (v : Fin 6 → ZMod 2) :
    v ∈ h1Sub ↔ dotZeroBit6 27 (vec6Equiv v) = true := by
  rw [h1Sub_def, mem_hyperplane6OfNormal_iff, dotZeroBit6_eq_true_iff, vec6Equiv.symm_apply_apply]

private lemma mem_h2Sub_iff_dotZeroBit6 (v : Fin 6 → ZMod 2) :
    v ∈ h2Sub ↔ dotZeroBit6 59 (vec6Equiv v) = true := by
  rw [h2Sub_def, mem_hyperplane6OfNormal_iff, dotZeroBit6_eq_true_iff, vec6Equiv.symm_apply_apply]

private lemma mem_sigma0Sub_iff_dotZeroBit6 (v : Fin 6 → ZMod 2) :
    v ∈ sigma0Sub ↔
      dotZeroBit6 32 (vec6Equiv v) = true ∧ dotZeroBit6 27 (vec6Equiv v) = true := by
  rw [sigma0Sub_def, Submodule.mem_inf, mem_h0Sub_iff_dotZeroBit6, mem_h1Sub_iff_dotZeroBit6]

end LocalBitHelpers

section PhiAndTau

/-- Bit-packed $5 \times 6$ matrix for $\varphi_1 : \mathbb{F}_2^5 \xrightarrow{\sim} H_1$. -/
@[expose] def phi1BitMat : BitMat56 := ⟨32, 35, 10, 39, 49⟩

/-- Bit-packed $5 \times 6$ matrix for $\varphi_2 : \mathbb{F}_2^5 \xrightarrow{\sim} H_2$. -/
@[expose] def phi2BitMat : BitMat56 := ⟨33, 34, 14, 38, 48⟩

private def phi1InvBit : BitMat6 := ⟨0, 3, 10, 7, 17, 1⟩
private def phi2InvBit : BitMat6 := ⟨0, 3, 10, 13, 17, 1⟩

private lemma phi1_mem_h1_dec :
    (List.finRange 32).all (fun k ↦ dotZeroBit6 27 (phi1BitMat.vecMul k)) = true := by decide

private lemma phi1_left_inv_dec :
    (List.finRange 32).all (fun k ↦
      (phi1InvBit.vecMul (phi1BitMat.vecMul k)).1 % 32 == k.1) = true := by decide

private lemma phi1_right_inv_dec :
    (List.finRange 64).all (fun w ↦ !dotZeroBit6 27 w ||
      phi1BitMat.vecMul ⟨(phi1InvBit.vecMul w).1 % 32, Nat.mod_lt _ (by decide)⟩ == w) =
      true := by decide

private lemma phi2_mem_h2_dec :
    (List.finRange 32).all (fun k ↦ dotZeroBit6 59 (phi2BitMat.vecMul k)) = true := by decide

private lemma phi2_left_inv_dec :
    (List.finRange 32).all (fun k ↦
      (phi2InvBit.vecMul (phi2BitMat.vecMul k)).1 % 32 == k.1) = true := by decide

private lemma phi2_right_inv_dec :
    (List.finRange 64).all (fun w ↦ !dotZeroBit6 59 w ||
      phi2BitMat.vecMul ⟨(phi2InvBit.vecMul w).1 % 32, Nat.mod_lt _ (by decide)⟩ == w) =
      true := by decide

/-- Linear isomorphism $\varphi_1 : \mathbb{F}_2^5 \xrightarrow{\sim} H_1$. -/
def phi1Equiv : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] h1Sub where
  toFun v := ⟨phi1BitMat.toLin v, by
    rw [mem_h1Sub_iff_dotZeroBit6, vec6Equiv_bitMat56_toLin]
    exact List.all_eq_true.mp phi1_mem_h1_dec (vec5Equiv v) (List.mem_finRange _)⟩
  map_add' u v := Subtype.ext (phi1BitMat.toLin.map_add u v)
  map_smul' c v := Subtype.ext (phi1BitMat.toLin.map_smul c v)
  invFun u := vec5Equiv.symm
    ⟨(phi1InvBit.vecMul (vec6Equiv u.1)).1 % 32, Nat.mod_lt _ (by decide)⟩
  left_inv v := by
    apply vec5Equiv.injective
    rw [vec5Equiv.apply_symm_apply]
    ext1
    change (phi1InvBit.vecMul (vec6Equiv (phi1BitMat.toLin v))).1 % 32 = (vec5Equiv v).1
    rw [vec6Equiv_bitMat56_toLin]
    exact beq_iff_eq.mp (List.all_eq_true.mp phi1_left_inv_dec (vec5Equiv v) (List.mem_finRange _))
  right_inv u := Subtype.ext (vec6Equiv.injective (by
    change vec6Equiv (phi1BitMat.toLin (vec5Equiv.symm _)) = vec6Equiv u.1
    rw [vec6Equiv_bitMat56_toLin, vec5Equiv.apply_symm_apply]
    have hd := List.all_eq_true.mp phi1_right_inv_dec (vec6Equiv u.1) (List.mem_finRange _)
    have hu := (mem_h1Sub_iff_dotZeroBit6 u.1).mp u.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, hu] at hd
    exact hd.resolve_left (not_not.mpr rfl)))

/-- Linear isomorphism $\varphi_2 : \mathbb{F}_2^5 \xrightarrow{\sim} H_2$. -/
def phi2Equiv : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] h2Sub where
  toFun v := ⟨phi2BitMat.toLin v, by
    rw [mem_h2Sub_iff_dotZeroBit6, vec6Equiv_bitMat56_toLin]
    exact List.all_eq_true.mp phi2_mem_h2_dec (vec5Equiv v) (List.mem_finRange _)⟩
  map_add' u v := Subtype.ext (phi2BitMat.toLin.map_add u v)
  map_smul' c v := Subtype.ext (phi2BitMat.toLin.map_smul c v)
  invFun u := vec5Equiv.symm
    ⟨(phi2InvBit.vecMul (vec6Equiv u.1)).1 % 32, Nat.mod_lt _ (by decide)⟩
  left_inv v := by
    apply vec5Equiv.injective
    rw [vec5Equiv.apply_symm_apply]
    ext1
    change (phi2InvBit.vecMul (vec6Equiv (phi2BitMat.toLin v))).1 % 32 = (vec5Equiv v).1
    rw [vec6Equiv_bitMat56_toLin]
    exact beq_iff_eq.mp (List.all_eq_true.mp phi2_left_inv_dec (vec5Equiv v) (List.mem_finRange _))
  right_inv u := Subtype.ext (vec6Equiv.injective (by
    change vec6Equiv (phi2BitMat.toLin (vec5Equiv.symm _)) = vec6Equiv u.1
    rw [vec6Equiv_bitMat56_toLin, vec5Equiv.apply_symm_apply]
    have hd := List.all_eq_true.mp phi2_right_inv_dec (vec6Equiv u.1) (List.mem_finRange _)
    have hu := (mem_h2Sub_iff_dotZeroBit6 u.1).mp u.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, hu] at hd
    exact hd.resolve_left (not_not.mpr rfl)))

/-- Linear embedding $\varphi_1 : \mathbb{F}_2^5 \hookrightarrow \mathbb{F}_2^6$ with image
$H_1$. -/
def phi1Sub : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
  h1Sub.subtype.comp phi1Equiv.toLinearMap

/-- Linear embedding $\varphi_2 : \mathbb{F}_2^5 \hookrightarrow \mathbb{F}_2^6$ with image
$H_2$. -/
def phi2Sub : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
  h2Sub.subtype.comp phi2Equiv.toLinearMap

lemma phi1Sub_def : phi1Sub = h1Sub.subtype.comp phi1Equiv.toLinearMap := by
  unfold phi1Sub; rfl

lemma phi2Sub_def : phi2Sub = h2Sub.subtype.comp phi2Equiv.toLinearMap := by
  unfold phi2Sub; rfl

@[simp, grind =]
lemma phi1Sub_apply (v : Fin 5 → ZMod 2) : phi1Sub v = phi1BitMat.toLin v := by
  rw [phi1Sub_def]; rfl

@[simp, grind =]
lemma phi2Sub_apply (v : Fin 5 → ZMod 2) : phi2Sub v = phi2BitMat.toLin v := by
  rw [phi2Sub_def]; rfl

lemma phi1Equiv_apply (v : Fin 5 → ZMod 2) :
    (phi1Equiv v : Fin 6 → ZMod 2) = phi1Sub v := by
  rw [phi1Sub_def]; rfl

lemma phi2Equiv_apply (v : Fin 5 → ZMod 2) :
    (phi2Equiv v : Fin 6 → ZMod 2) = phi2Sub v := by
  rw [phi2Sub_def]; rfl

lemma vec6Equiv_phi1Sub (v : Fin 5 → ZMod 2) :
    vec6Equiv (phi1Sub v) = phi1BitMat.vecMul (vec5Equiv v) := by
  rw [phi1Sub_apply, vec6Equiv_bitMat56_toLin]

lemma vec6Equiv_phi2Sub (v : Fin 5 → ZMod 2) :
    vec6Equiv (phi2Sub v) = phi2BitMat.vecMul (vec5Equiv v) := by
  rw [phi2Sub_apply, vec6Equiv_bitMat56_toLin]

lemma phi1Sub_injective : Function.Injective phi1Sub := by
  rw [phi1Sub_def]
  exact h1Sub.injective_subtype.comp phi1Equiv.injective

lemma phi2Sub_injective : Function.Injective phi2Sub := by
  rw [phi2Sub_def]
  exact h2Sub.injective_subtype.comp phi2Equiv.injective

lemma phi1Sub_mem_h1Sub (v : Fin 5 → ZMod 2) : phi1Sub v ∈ h1Sub := (phi1Equiv v).2

lemma phi2Sub_mem_h2Sub (v : Fin 5 → ZMod 2) : phi2Sub v ∈ h2Sub := (phi2Equiv v).2

lemma mem_h1Sub_iff_exists_phi1Sub {v : Fin 6 → ZMod 2} :
    v ∈ h1Sub ↔ ∃ w : Fin 5 → ZMod 2, phi1Sub w = v :=
  ⟨fun hv ↦ ⟨phi1Equiv.symm ⟨v, hv⟩, by
      rw [← phi1Equiv_apply, phi1Equiv.apply_symm_apply]⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ phi1Sub_mem_h1Sub w⟩

lemma mem_h2Sub_iff_exists_phi2Sub {v : Fin 6 → ZMod 2} :
    v ∈ h2Sub ↔ ∃ w : Fin 5 → ZMod 2, phi2Sub w = v :=
  ⟨fun hv ↦ ⟨phi2Equiv.symm ⟨v, hv⟩, by
      rw [← phi2Equiv_apply, phi2Equiv.apply_symm_apply]⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ phi2Sub_mem_h2Sub w⟩

private lemma badexSolid1_dotZeroBit6 {v : Fin 5 → ZMod 2} (hv : v ∈ badexSolid1) :
    dotZeroBit6 32 ⟨(vec5Equiv v).1, by omega⟩ = true ∧
      dotZeroBit6 27 ⟨(vec5Equiv v).1, by omega⟩ = true := by
  have hm : embed5to6 v ∈ sigma0Sub :=
    sigma0Sub_eq_map_badexSolid1 ▸ Submodule.mem_map_of_mem hv
  rw [mem_sigma0Sub_iff_dotZeroBit6] at hm
  rwa [show vec6Equiv (embed5to6 v) = ⟨(vec5Equiv v).1, by omega⟩ from
    Fin.ext (vec6Equiv_embed5to6 v)] at hm

private lemma badexSolid1_map_bitMat56_eq_sigma0Sub
    (φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)) (hinj : Function.Injective φ)
    (M : BitMat56) (hvec : ∀ v, vec6Equiv (φ v) = M.vecMul (vec5Equiv v))
    (hdec : (List.finRange 32).all (fun k ↦
      !(dotZeroBit6 32 ⟨k.1, by omega⟩ && dotZeroBit6 27 ⟨k.1, by omega⟩) ||
        (dotZeroBit6 32 (M.vecMul k) && dotZeroBit6 27 (M.vecMul k))) = true) :
    badexSolid1.map φ = sigma0Sub := by
  have : FiniteDimensional (ZMod 2) sigma0Sub :=
    Module.finite_of_finrank_pos (by rw [finrank_sigma0Sub]; decide)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    have hv' := badexSolid1_dotZeroBit6 hv
    have hd := List.all_eq_true.mp hdec (vec5Equiv v) (List.mem_finRange _)
    rw [hv'.1, hv'.2] at hd
    change (!(true && true) || (dotZeroBit6 32 (M.vecMul (vec5Equiv v)) &&
      dotZeroBit6 27 (M.vecMul (vec5Equiv v)))) = true at hd
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hd
    rw [mem_sigma0Sub_iff_dotZeroBit6, hvec]
    exact hd
  · rw [(Submodule.equivMapOfInjective φ hinj _).symm.finrank_eq, finrank_sigma0Sub]
    exact (badexSolid_characterization.2 badexSolid1 (by simp)).1

lemma badexSolid1_map_phi1Sub : badexSolid1.map phi1Sub = sigma0Sub :=
  badexSolid1_map_bitMat56_eq_sigma0Sub phi1Sub phi1Sub_injective phi1BitMat vec6Equiv_phi1Sub
    (by decide)

lemma badexSolid1_map_phi2Sub : badexSolid1.map phi2Sub = sigma0Sub :=
  badexSolid1_map_bitMat56_eq_sigma0Sub phi2Sub phi2Sub_injective phi2BitMat vec6Equiv_phi2Sub
    (by decide)

lemma r1Sub5_map_phi1Sub : r1Sub5.map phi1Sub = r1Sub6 := by
  have : FiniteDimensional (ZMod 2) r1Sub6 :=
    Module.finite_of_finrank_pos (by rw [finrank_r1Sub6]; decide)
  have h4 : phi1Sub (vec5Equiv.symm 4) = vec6Equiv.symm 10 := vec6Equiv.injective (by
    rw [vec6Equiv_phi1Sub, vec5Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]; decide)
  have h10 : phi1Sub (vec5Equiv.symm 10) = vec6Equiv.symm 4 := vec6Equiv.injective (by
    rw [vec6Equiv_phi1Sub, vec5Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]; decide)
  rw [r1Sub5_def, r1Sub6_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
    h4, h10, Set.pair_comm]

lemma r1Sub5_map_phi2Sub : r1Sub5.map phi2Sub = r1Sub6 := by
  have h4 : phi2Sub (vec5Equiv.symm 4) = vec6Equiv.symm 14 := vec6Equiv.injective (by
    rw [vec6Equiv_phi2Sub, vec5Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]; decide)
  have h10 : phi2Sub (vec5Equiv.symm 10) = vec6Equiv.symm 4 := vec6Equiv.injective (by
    rw [vec6Equiv_phi2Sub, vec5Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]; decide)
  have h14 : vec6Equiv.symm (14 : Fin 64) = vec6Equiv.symm 4 + vec6Equiv.symm 10 :=
    vec6Equiv.injective (by simp only [vec6Equiv_add, vec6Equiv.apply_symm_apply]; decide)
  rw [r1Sub5_def, r1Sub6_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton, h4, h10]
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, h14]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [← r1Sub6_def, ← line6OfBits_def, finrank_r1Sub6,
      finrank_line6OfBits (by decide) (by decide) (by decide)]

lemma badexP3_map_phi1Sub : badexP3.1.map phi1Sub = ptQ1_6.1 := by
  have h4 : phi1Sub ![0, 0, 1, 0, 0] = vec6Equiv.symm 10 := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4)]
    exact vec6Equiv.injective (by
      rw [vec6Equiv_phi1Sub, vec5Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]; decide)
  rw [coe_badexP3, coe_ptQ1_6, Submodule.map_span, Set.image_singleton, h4]

lemma badexP3_map_phi2Sub : badexP3.1.map phi2Sub = ptQ2_6.1 := by
  have h4 : phi2Sub ![0, 0, 1, 0, 0] = vec6Equiv.symm 14 := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4)]
    exact vec6Equiv.injective (by
      rw [vec6Equiv_phi2Sub, vec5Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]; decide)
  rw [coe_badexP3, coe_ptQ2_6, Submodule.map_span, Set.image_singleton, h4]

lemma liftVertex_phi1Equiv_badexP3 :
    liftVertex h1Sub (mapVertex phi1Equiv badexP3) = ptQ1_6 := by
  apply Subtype.ext
  rw [coe_liftVertex, coe_mapVertex, ← Submodule.map_comp, ← phi1Sub_def, badexP3_map_phi1Sub]

lemma liftVertex_phi2Equiv_badexP3 :
    liftVertex h2Sub (mapVertex phi2Equiv badexP3) = ptQ2_6 := by
  apply Subtype.ext
  rw [coe_liftVertex, coe_mapVertex, ← Submodule.map_comp, ← phi2Sub_def, badexP3_map_phi2Sub]

/-- Bit-packed $5 \times 5$ matrix for the involution $\tau_5 \in \mathrm{GL}(5, 2)$. -/
@[expose] def tau5BitMat : BitMat5 := ⟨1, 2, 4, 12, 19⟩

/-- Bit-packed $6 \times 6$ matrix for the involution $\tau_6 \in \mathrm{GL}(6, 2)$. -/
@[expose] def tau6BitMat : BitMat6 := ⟨1, 2, 4, 12, 19, 32⟩

/-- Involution $\tau_5 \in \mathrm{Stab}_{\mathrm{GL}(5, 2)}(\mathcal{E}_0, R, r_1, \Sigma_0)$. -/
def tau5GL : GL (Fin 5) (ZMod 2) :=
  bitMat5ToGL tau5BitMat tau5BitMat
    (bitMat5_eq_of_bool (by decide)) (bitMat5_eq_of_bool (by decide))

/-- Involution $\tau_6 \in \mathrm{Stab}_{\mathrm{GL}(6, 2)}(E_0, \Sigma_0)$ swapping
$Q_1 \leftrightarrow Q_2$ while preserving $H_0, H_1, H_2$. -/
def tau6GL : GL (Fin 6) (ZMod 2) :=
  bitMat6ToGL tau6BitMat tau6BitMat
    (bitMat6_eq_of_bool (by decide)) (bitMat6_eq_of_bool (by decide))

lemma matrix5ToBit_tau5GL : matrix5ToBit tau5GL.1 = tau5BitMat.toFun :=
  matrix5ToBit_bitMat5ToGL _ _ _ _

lemma matrix6ToBit_tau6GL : matrix6ToBit tau6GL.1 = tau6BitMat.toFun :=
  matrix6ToBit_bitMat6ToGL _ _ _ _

lemma tau5GL_sq : tau5GL * tau5GL = 1 :=
  Units.ext (matrix5ToBit_injective (by
    change matrix5ToBit (tau5GL * tau5GL).1 = matrix5ToBit (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))
    rw [matrix5ToBit_mul_bit matrix5ToBit_tau5GL matrix5ToBit_tau5GL, matrix5ToBit_one,
      congrArg BitMat5.toFun (bitMat5_eq_of_bool
        (by decide : bitMat5Eq (tau5BitMat.mul tau5BitMat) bitOneMat5 = true))]))

lemma tau6GL_sq : tau6GL * tau6GL = 1 :=
  Units.ext (matrix6ToBit_injective (by
    change matrix6ToBit (tau6GL * tau6GL).1 = matrix6ToBit (1 : Matrix (Fin 6) (Fin 6) (ZMod 2))
    rw [matrix6ToBit_mul_bit matrix6ToBit_tau6GL matrix6ToBit_tau6GL, matrix6ToBit_one,
      congrArg BitMat6.toFun (bitMat6_eq_of_bool
        (by decide : bitMat6Eq (tau6BitMat.mul tau6BitMat) bitOneMat6 = true))]))

lemma tau5GL_inv : tau5GL⁻¹ = tau5GL :=
  inv_eq_of_mul_eq_one_right tau5GL_sq

lemma tau6GL_inv : tau6GL⁻¹ = tau6GL :=
  inv_eq_of_mul_eq_one_right tau6GL_sq

lemma tau5GL_mem_stabilizerGL : tau5GL ∈ stabilizerGL badexLines := by
  rw [mem_stabilizerGL_iff]
  have hdec : badex5Pairs.all (fun p ↦ badex5Pairs.any (fun q ↦
      (tau5BitMat.vecMul p.1 == q.1 || tau5BitMat.vecMul p.1 == q.2 ||
        tau5BitMat.vecMul p.1 == bitAdd5 q.1 q.2) &&
      (tau5BitMat.vecMul p.2 == q.1 || tau5BitMat.vecMul p.2 == q.2 ||
        tau5BitMat.vecMul p.2 == bitAdd5 q.1 q.2) &&
      tau5BitMat.vecMul p.1 != 0 && tau5BitMat.vecMul p.2 != 0 &&
      tau5BitMat.vecMul p.1 != tau5BitMat.vecMul p.2)) = true := by decide
  have hpairs : ∀ p ∈ badex5Pairs, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
    have h : badex5Pairs.all (fun p ↦ p.1 != 0 && p.2 != 0 && p.1 != p.2) = true := by decide
    intro p hp; have h' := List.all_eq_true.mp h p hp
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h'; exact ⟨h'.1.1, h'.1.2, h'.2⟩
  have hsub : (Submodule.map (rowEquiv tau5GL).toLinearMap) '' badexLines ⊆ badexLines := by
    rintro _ ⟨e, he, rfl⟩
    rw [badexLines_eq_badex5Pairs] at he ⊢
    obtain ⟨p, hp, rfl⟩ := he
    have h1 := List.all_eq_true.mp hdec p hp
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at h1
    obtain ⟨q, hq, ⟨⟨⟨⟨hm1, hm2⟩, hnz1⟩, hnz2⟩, hne12⟩⟩ := h1
    refine ⟨q, hq, ?_⟩
    obtain ⟨hq1, hq2, hq12⟩ := hpairs q hq
    have hmap : ∀ k : Fin 32,
        rowEquiv tau5GL (vec5Equiv.symm k) = vec5Equiv.symm (tau5BitMat.vecMul k) := fun k ↦ by
      apply vec5Equiv.injective
      rw [vec5Equiv_rowEquiv_bit _ _ matrix5ToBit_tau5GL, vec5Equiv.apply_symm_apply,
        vec5Equiv.apply_symm_apply]
    have hmem : ∀ z : Fin 32,
        z = q.1 ∨ z = q.2 ∨ z = bitAdd5 q.1 q.2 → vec5Equiv.symm z ∈ line5OfBits q.1 q.2 := by
      intro z hz
      rw [line5OfBits_def, mem_span_pair_zmod_two]
      have hadd : vec5Equiv.symm q.1 + vec5Equiv.symm q.2 =
          vec5Equiv.symm (bitAdd5 q.1 q.2) := vec5Equiv.injective (by simp)
      rw [hadd]
      rcases hz with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hdim_q : Module.finrank (ZMod 2) (line5OfBits q.1 q.2) = 2 := by
      rw [line5OfBits_def, ← span_pair_eq_sup_zmod_two (symm_bit5_ne_zero hq1)
        (symm_bit5_ne_zero hq2)]
      exact finrank_sup_vertex fun h ↦ hq12 (by
        have h' := congrArg vec5Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
        rwa [vec5Equiv.apply_symm_apply, vec5Equiv.apply_symm_apply] at h')
    have hdim_p : Module.finrank (ZMod 2)
        ((line5OfBits p.1 p.2).map (rowEquiv tau5GL).toLinearMap) = 2 := by
      rw [LinearEquiv.finrank_map_eq, line5OfBits_def, ← span_pair_eq_sup_zmod_two
        (symm_bit5_ne_zero (hpairs p hp).1) (symm_bit5_ne_zero (hpairs p hp).2.1)]
      exact finrank_sup_vertex fun h ↦ (hpairs p hp).2.2 (by
        have h' := congrArg vec5Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
        rwa [vec5Equiv.apply_symm_apply, vec5Equiv.apply_symm_apply] at h')
    have : FiniteDimensional (ZMod 2) (line5OfBits q.1 q.2) :=
      Module.finite_of_finrank_pos (by omega)
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · dsimp only
      rw [line5OfBits_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
        LinearEquiv.coe_coe, hmap, hmap, Submodule.span_le]
      rintro x (rfl | rfl)
      · exact hmem _ (by simpa [or_assoc] using hm1)
      · exact hmem _ (by simpa [or_assoc] using hm2)
    · rw [hdim_q, hdim_p]
  refine Set.Subset.antisymm hsub fun e he ↦ ?_
  have htau : e.map (rowEquiv tau5GL).toLinearMap ∈ badexLines := hsub ⟨e, he, rfl⟩
  refine ⟨e.map (rowEquiv tau5GL).toLinearMap, htau, ?_⟩
  rw [← Submodule.map_comp]
  have hid : ((rowEquiv tau5GL).toLinearMap.comp (rowEquiv tau5GL).toLinearMap) =
      LinearMap.id := LinearMap.ext fun v ↦ by
    change rowEquiv tau5GL (rowEquiv tau5GL v) = v
    rw [← rowEquiv_mul, tau5GL_sq, rowEquiv_one]; rfl
  rw [hid, Submodule.map_id]

private lemma rowEquiv_tau5GL_symm_bit (k : Fin 32) :
    rowEquiv tau5GL (vec5Equiv.symm k) = vec5Equiv.symm (tau5BitMat.vecMul k) :=
  vec5Equiv.injective (by
    rw [vec5Equiv_rowEquiv_bit _ _ matrix5ToBit_tau5GL, vec5Equiv.apply_symm_apply,
      vec5Equiv.apply_symm_apply])

lemma tau5GL_preserves_badexQ : mapVertex (rowEquiv tau5GL) '' badexQ = badexQ := by
  have hpt : ∀ (a b : Fin 5 → ZMod 2) (ha : a ≠ 0) (hb : b ≠ 0),
      rowEquiv tau5GL a = b →
      mapVertex (rowEquiv tau5GL) (lineVertex (ZMod 2) ha) = lineVertex (ZMod 2) hb := by
    intro a b ha hb hab
    apply Subtype.ext
    rw [coe_mapVertex, coe_lineVertex, coe_lineVertex, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_coe, hab]
  have h1 : rowEquiv tau5GL ![1, 0, 0, 0, 0] = ![1, 0, 0, 0, 0] := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 0, 0, 0] = 1),
      rowEquiv_tau5GL_symm_bit]; decide
  have h2 : rowEquiv tau5GL ![0, 1, 0, 0, 0] = ![0, 1, 0, 0, 0] := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 0, 0] = 2),
      rowEquiv_tau5GL_symm_bit]; decide
  have h3 : rowEquiv tau5GL ![0, 0, 1, 0, 0] = ![0, 0, 1, 0, 0] := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4),
      rowEquiv_tau5GL_symm_bit]; decide
  have h4 : rowEquiv tau5GL ![0, 0, 0, 1, 0] = ![0, 0, 1, 1, 0] := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 1, 0] = 8),
      rowEquiv_tau5GL_symm_bit,
      ← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 1, 0] = 12)]; decide
  have h5 : rowEquiv tau5GL ![0, 0, 0, 0, 1] = ![1, 1, 0, 0, 1] := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 0, 1] = 16),
      rowEquiv_tau5GL_symm_bit,
      ← symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 0, 1] = 19)]; decide
  have h6 : rowEquiv tau5GL ![1, 1, 0, 0, 1] = ![0, 0, 0, 0, 1] := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 0, 1] = 19),
      rowEquiv_tau5GL_symm_bit,
      ← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 0, 1] = 16)]; decide
  have h7 : rowEquiv tau5GL ![0, 0, 1, 1, 0] = ![0, 0, 0, 1, 0] := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 1, 0] = 12),
      rowEquiv_tau5GL_symm_bit,
      ← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 1, 0] = 8)]; decide
  have hsub : mapVertex (rowEquiv tau5GL) '' badexQ ⊆ badexQ := by
    rintro _ ⟨P, hP, rfl⟩
    rw [mem_badexQ_iff] at hP ⊢
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact (by rw [badexP1_def]; exact hpt _ _ _ _ h1)
    · right; left; exact (by rw [badexP2_def]; exact hpt _ _ _ _ h2)
    · right; right; left; exact (by rw [badexP3_def]; exact hpt _ _ _ _ h3)
    · right; right; right; right; right; right
      exact (by rw [badexP4_def, badexP7_def]; exact hpt _ _ _ _ h4)
    · right; right; right; right; right; left
      exact (by rw [badexP5_def, badexP6_def]; exact hpt _ _ _ _ h5)
    · right; right; right; right; left
      exact (by rw [badexP6_def, badexP5_def]; exact hpt _ _ _ _ h6)
    · right; right; right; left
      exact (by rw [badexP7_def, badexP4_def]; exact hpt _ _ _ _ h7)
  refine Set.Subset.antisymm hsub fun P hP ↦ ?_
  refine ⟨mapVertex (rowEquiv tau5GL) P, hsub ⟨P, hP, rfl⟩, ?_⟩
  apply Subtype.ext
  rw [coe_mapVertex, coe_mapVertex, ← Submodule.map_comp]
  have hid : ((rowEquiv tau5GL).toLinearMap.comp (rowEquiv tau5GL).toLinearMap) =
      LinearMap.id := LinearMap.ext fun v ↦ by
    change rowEquiv tau5GL (rowEquiv tau5GL v) = v
    rw [← rowEquiv_mul, tau5GL_sq, rowEquiv_one]; rfl
  rw [hid, Submodule.map_id]

lemma tau5GL_fix_badexP3 : mapVertex (rowEquiv tau5GL) badexP3 = badexP3 := by
  apply Subtype.ext
  rw [coe_mapVertex, coe_badexP3, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
  have h3 : rowEquiv tau5GL ![0, 0, 1, 0, 0] = ![0, 0, 1, 0, 0] := by
    rw [← symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4),
      rowEquiv_tau5GL_symm_bit]; decide
  rw [h3]

lemma tau5GL_preserves_r1Sub5 : r1Sub5.map (rowEquiv tau5GL).toLinearMap = r1Sub5 := by
  have : FiniteDimensional (ZMod 2) r1Sub5 :=
    Module.finite_of_finrank_pos (by rw [finrank_r1Sub5]; decide)
  have h4 : rowEquiv tau5GL (vec5Equiv.symm 4) = vec5Equiv.symm 4 := by
    rw [rowEquiv_tau5GL_symm_bit]; rfl
  have h10 : rowEquiv tau5GL (vec5Equiv.symm 10) = vec5Equiv.symm 14 := by
    rw [rowEquiv_tau5GL_symm_bit]; rfl
  have h14 : vec5Equiv.symm (14 : Fin 32) = vec5Equiv.symm 4 + vec5Equiv.symm 10 :=
    vec5Equiv.injective (by simp only [vec5Equiv_add, vec5Equiv.apply_symm_apply]; decide)
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [r1Sub5_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
      LinearEquiv.coe_coe, h4, h10, Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, h14]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [LinearEquiv.finrank_map_eq]

lemma tau5GL_preserves_badexSolid1 :
    badexSolid1.map (rowEquiv tau5GL).toLinearMap = badexSolid1 := by
  have : FiniteDimensional (ZMod 2) badexSolid1 :=
    Module.finite_of_finrank_pos (by
      rw [(badexSolid_characterization.2 badexSolid1 (by simp)).1]; decide)
  have hdec : (List.finRange 32).all (fun k ↦
      !(dotZeroBit6 32 ⟨k.1, by omega⟩ && dotZeroBit6 27 ⟨k.1, by omega⟩) ||
        dotZeroBit6 27 ⟨(tau5BitMat.vecMul k).1, by omega⟩) = true := by decide
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    have hv' := badexSolid1_dotZeroBit6 hv
    have hd := List.all_eq_true.mp hdec (vec5Equiv v) (List.mem_finRange _)
    rw [hv'.1, hv'.2] at hd
    change (!(true && true) || dotZeroBit6 27 ⟨(tau5BitMat.vecMul (vec5Equiv v)).1, by omega⟩) =
      true at hd
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hd
    rw [dotZeroBit6_eq_true_iff] at hd
    have hv27 : (vec6Equiv.symm 27) ⬝ᵥ embed5to6 (rowEquiv tau5GL v) = 0 := by
      have heq : vec6Equiv (embed5to6 (rowEquiv tau5GL v)) =
          ⟨(tau5BitMat.vecMul (vec5Equiv v)).1, by omega⟩ := by
        apply Fin.ext
        rw [vec6Equiv_embed5to6, vec5Equiv_rowEquiv_bit _ _ matrix5ToBit_tau5GL]
      rwa [← heq, vec6Equiv.symm_apply_apply] at hd
    have hmem : embed5to6 (rowEquiv tau5GL v) ∈ sigma0Sub := by
      rw [mem_sigma0Sub_iff]
      refine ⟨embed5to6_apply_last _, ?_⟩
      rw [← mem_h1Sub_iff, h1Sub_def, mem_hyperplane6OfNormal_iff]
      exact hv27
    rw [sigma0Sub_eq_map_badexSolid1, Submodule.mem_map] at hmem
    obtain ⟨w, hw, hwe⟩ := hmem
    exact embed5to6_injective hwe ▸ hw
  · rw [LinearEquiv.finrank_map_eq]

lemma rowEquiv_tau6GL_embed5to6 (v : Fin 5 → ZMod 2) :
    rowEquiv tau6GL (embed5to6 v) = embed5to6 (rowEquiv tau5GL v) := by
  apply vec6Equiv.injective
  rw [vec6Equiv_rowEquiv_bit _ _ matrix6ToBit_tau6GL]
  have hdec : (List.finRange 32).all (fun k ↦
      (tau6BitMat.vecMul ⟨k.1, by omega⟩).1 == (tau5BitMat.vecMul k).1) = true := by decide
  have hk := beq_iff_eq.mp (List.all_eq_true.mp hdec (vec5Equiv v) (List.mem_finRange _))
  apply Fin.ext
  rw [vec6Equiv_embed5to6, vec5Equiv_rowEquiv_bit _ _ matrix5ToBit_tau5GL, ← hk]
  congr 2
  exact Fin.ext (vec6Equiv_embed5to6 v)

private lemma tau6_preserves_dotZero (c : Fin 64)
    (hdec : (List.finRange 64).all (fun k ↦
      !dotZeroBit6 c k || dotZeroBit6 c (tau6BitMat.vecMul k)) = true)
    (v : Fin 6 → ZMod 2) (hv : dotZeroBit6 c (vec6Equiv v) = true) :
    dotZeroBit6 c (vec6Equiv (rowEquiv tau6GL v)) = true := by
  rw [vec6Equiv_rowEquiv_bit _ _ matrix6ToBit_tau6GL]
  have hd := List.all_eq_true.mp hdec (vec6Equiv v) (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, hv] at hd
  exact hd.resolve_left (not_not.mpr rfl)

lemma tau6GL_preserves_h0Sub : h0Sub.map (rowEquiv tau6GL).toLinearMap = h0Sub := by
  have : FiniteDimensional (ZMod 2) h0Sub :=
    Module.finite_of_finrank_pos (by rw [finrank_h0Sub]; decide)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    change v ∈ h0Sub at hv
    rw [mem_h0Sub_iff_dotZeroBit6] at hv ⊢
    exact tau6_preserves_dotZero 32 (by decide) v hv
  · rw [LinearEquiv.finrank_map_eq]

lemma tau6GL_preserves_h1Sub : h1Sub.map (rowEquiv tau6GL).toLinearMap = h1Sub := by
  have : FiniteDimensional (ZMod 2) h1Sub :=
    Module.finite_of_finrank_pos (by rw [finrank_h1Sub]; decide)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    change v ∈ h1Sub at hv
    rw [mem_h1Sub_iff_dotZeroBit6] at hv ⊢
    exact tau6_preserves_dotZero 27 (by decide) v hv
  · rw [LinearEquiv.finrank_map_eq]

lemma tau6GL_preserves_h2Sub : h2Sub.map (rowEquiv tau6GL).toLinearMap = h2Sub := by
  have : FiniteDimensional (ZMod 2) h2Sub :=
    Module.finite_of_finrank_pos (by rw [finrank_h2Sub]; decide)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    change v ∈ h2Sub at hv
    rw [mem_h2Sub_iff_dotZeroBit6] at hv ⊢
    exact tau6_preserves_dotZero 59 (by decide) v hv
  · rw [LinearEquiv.finrank_map_eq]

lemma tau6GL_preserves_sigma0Sub :
    sigma0Sub.map (rowEquiv tau6GL).toLinearMap = sigma0Sub := by
  rw [sigma0Sub_def, Submodule.map_inf _ (rowEquiv tau6GL).injective,
    tau6GL_preserves_h0Sub, tau6GL_preserves_h1Sub]

lemma tau6GL_preserves_r1Sub6 : r1Sub6.map (rowEquiv tau6GL).toLinearMap = r1Sub6 := by
  rw [r1Sub6_eq_map_r1Sub5, ← Submodule.map_comp]
  have hcomp : (rowEquiv tau6GL).toLinearMap.comp embed5to6 =
      embed5to6.comp (rowEquiv tau5GL).toLinearMap :=
    LinearMap.ext fun v ↦ rowEquiv_tau6GL_embed5to6 v
  rw [hcomp, Submodule.map_comp, tau5GL_preserves_r1Sub5]

lemma tau6GL_preserves_badex6Lines :
    (Submodule.map (rowEquiv tau6GL).toLinearMap) '' badex6Lines = badex6Lines := by
  rw [badex6Lines_def, ← Set.image_comp]
  have hcomp : (Submodule.map (rowEquiv tau6GL).toLinearMap) ∘ (Submodule.map embed5to6) =
      (Submodule.map embed5to6) ∘ (Submodule.map (rowEquiv tau5GL).toLinearMap) := by
    ext1 e
    dsimp only [Function.comp_apply]
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun v ↦ rowEquiv_tau6GL_embed5to6 v
  rw [hcomp, Set.image_comp, (mem_stabilizerGL_iff).mp tau5GL_mem_stabilizerGL]

lemma tau6GL_preserves_badex6Q : mapVertex (rowEquiv tau6GL) '' badex6Q = badex6Q := by
  rw [badex6Q_def, ← Set.image_comp]
  have hcomp : mapVertex (rowEquiv tau6GL) ∘ liftVertex5 =
      liftVertex5 ∘ mapVertex (rowEquiv tau5GL) := by
    ext1 P; apply Subtype.ext
    dsimp only [Function.comp_apply]
    rw [coe_mapVertex, coe_liftVertex5, coe_liftVertex5, coe_mapVertex,
      ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun v ↦ rowEquiv_tau6GL_embed5to6 v
  rw [hcomp, Set.image_comp, tau5GL_preserves_badexQ]

private lemma rowEquiv_tau6GL_symm_bit (k : Fin 64) :
    rowEquiv tau6GL (vec6Equiv.symm k) = vec6Equiv.symm (tau6BitMat.vecMul k) :=
  vec6Equiv.injective (by
    rw [vec6Equiv_rowEquiv_bit _ _ matrix6ToBit_tau6GL, vec6Equiv.apply_symm_apply,
      vec6Equiv.apply_symm_apply])

lemma tau6GL_fix_ptR6 : mapVertex (rowEquiv tau6GL) ptR6 = ptR6 := by
  apply Subtype.ext
  rw [coe_mapVertex, coe_ptR6, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe,
    rowEquiv_tau6GL_symm_bit]
  rfl

lemma tau6GL_swap_ptQ1_ptQ2 : mapVertex (rowEquiv tau6GL) ptQ1_6 = ptQ2_6 := by
  apply Subtype.ext
  rw [coe_mapVertex, coe_ptQ1_6, coe_ptQ2_6, Submodule.map_span, Set.image_singleton,
    LinearEquiv.coe_coe, rowEquiv_tau6GL_symm_bit]
  rfl

lemma tau6GL_swap_ptQ2_ptQ1 : mapVertex (rowEquiv tau6GL) ptQ2_6 = ptQ1_6 := by
  apply Subtype.ext
  rw [coe_mapVertex, coe_ptQ2_6, coe_ptQ1_6, Submodule.map_span, Set.image_singleton,
    LinearEquiv.coe_coe, rowEquiv_tau6GL_symm_bit]
  rfl

end PhiAndTau

section FlagStabilizer

/-- The 96 representative matrices $M_{96} \le \mathrm{GL}(5, 2)$ in standard basis. -/
@[expose] def m96Table : Array BitMat5 := #[
  ⟨1, 2, 4, 8, 16⟩, ⟨1, 2, 4, 8, 20⟩, ⟨1, 2, 4, 8, 26⟩, ⟨1, 2, 4, 8, 30⟩,
  ⟨1, 6, 4, 12, 16⟩, ⟨1, 6, 4, 12, 20⟩, ⟨1, 6, 4, 12, 26⟩, ⟨1, 6, 4, 12, 30⟩,
  ⟨1, 8, 4, 2, 16⟩, ⟨1, 8, 4, 2, 20⟩, ⟨1, 8, 4, 2, 26⟩, ⟨1, 8, 4, 2, 30⟩,
  ⟨1, 12, 4, 6, 16⟩, ⟨1, 12, 4, 6, 20⟩, ⟨1, 12, 4, 6, 26⟩, ⟨1, 12, 4, 6, 30⟩,
  ⟨1, 2, 4, 8, 19⟩, ⟨1, 2, 4, 8, 23⟩, ⟨1, 2, 4, 8, 25⟩, ⟨1, 2, 4, 8, 29⟩,
  ⟨1, 6, 4, 12, 19⟩, ⟨1, 6, 4, 12, 23⟩, ⟨1, 6, 4, 12, 25⟩, ⟨1, 6, 4, 12, 29⟩,
  ⟨1, 8, 4, 2, 19⟩, ⟨1, 8, 4, 2, 23⟩, ⟨1, 8, 4, 2, 25⟩, ⟨1, 8, 4, 2, 29⟩,
  ⟨1, 12, 4, 6, 19⟩, ⟨1, 12, 4, 6, 23⟩, ⟨1, 12, 4, 6, 25⟩, ⟨1, 12, 4, 6, 29⟩,
  ⟨1, 16, 4, 26, 2⟩, ⟨1, 16, 4, 26, 6⟩, ⟨1, 16, 4, 26, 8⟩, ⟨1, 16, 4, 26, 12⟩,
  ⟨1, 20, 4, 30, 2⟩, ⟨1, 20, 4, 30, 6⟩, ⟨1, 20, 4, 30, 8⟩, ⟨1, 20, 4, 30, 12⟩,
  ⟨1, 26, 4, 16, 2⟩, ⟨1, 26, 4, 16, 6⟩, ⟨1, 26, 4, 16, 8⟩, ⟨1, 26, 4, 16, 12⟩,
  ⟨1, 30, 4, 20, 2⟩, ⟨1, 30, 4, 20, 6⟩, ⟨1, 30, 4, 20, 8⟩, ⟨1, 30, 4, 20, 12⟩,
  ⟨1, 16, 4, 26, 19⟩, ⟨1, 16, 4, 26, 23⟩, ⟨1, 16, 4, 26, 25⟩, ⟨1, 16, 4, 26, 29⟩,
  ⟨1, 20, 4, 30, 19⟩, ⟨1, 20, 4, 30, 23⟩, ⟨1, 20, 4, 30, 25⟩, ⟨1, 20, 4, 30, 29⟩,
  ⟨1, 26, 4, 16, 19⟩, ⟨1, 26, 4, 16, 23⟩, ⟨1, 26, 4, 16, 25⟩, ⟨1, 26, 4, 16, 29⟩,
  ⟨1, 30, 4, 20, 19⟩, ⟨1, 30, 4, 20, 23⟩, ⟨1, 30, 4, 20, 25⟩, ⟨1, 30, 4, 20, 29⟩,
  ⟨1, 19, 4, 25, 2⟩, ⟨1, 19, 4, 25, 6⟩, ⟨1, 19, 4, 25, 8⟩, ⟨1, 19, 4, 25, 12⟩,
  ⟨1, 23, 4, 29, 2⟩, ⟨1, 23, 4, 29, 6⟩, ⟨1, 23, 4, 29, 8⟩, ⟨1, 23, 4, 29, 12⟩,
  ⟨1, 25, 4, 19, 2⟩, ⟨1, 25, 4, 19, 6⟩, ⟨1, 25, 4, 19, 8⟩, ⟨1, 25, 4, 19, 12⟩,
  ⟨1, 29, 4, 23, 2⟩, ⟨1, 29, 4, 23, 6⟩, ⟨1, 29, 4, 23, 8⟩, ⟨1, 29, 4, 23, 12⟩,
  ⟨1, 19, 4, 25, 16⟩, ⟨1, 19, 4, 25, 20⟩, ⟨1, 19, 4, 25, 26⟩, ⟨1, 19, 4, 25, 30⟩,
  ⟨1, 23, 4, 29, 16⟩, ⟨1, 23, 4, 29, 20⟩, ⟨1, 23, 4, 29, 26⟩, ⟨1, 23, 4, 29, 30⟩,
  ⟨1, 25, 4, 19, 16⟩, ⟨1, 25, 4, 19, 20⟩, ⟨1, 25, 4, 19, 26⟩, ⟨1, 25, 4, 19, 30⟩,
  ⟨1, 29, 4, 23, 16⟩, ⟨1, 29, 4, 23, 20⟩, ⟨1, 29, 4, 23, 26⟩, ⟨1, 29, 4, 23, 30⟩
]

private def m96InvTable : Array BitMat5 := #[
  ⟨1, 2, 4, 8, 16⟩, ⟨1, 2, 4, 8, 20⟩, ⟨1, 2, 4, 8, 26⟩, ⟨1, 2, 4, 8, 30⟩,
  ⟨1, 6, 4, 12, 16⟩, ⟨1, 6, 4, 12, 20⟩, ⟨1, 6, 4, 12, 26⟩, ⟨1, 6, 4, 12, 30⟩,
  ⟨1, 8, 4, 2, 16⟩, ⟨1, 8, 4, 2, 20⟩, ⟨1, 8, 4, 2, 26⟩, ⟨1, 8, 4, 2, 30⟩,
  ⟨1, 12, 4, 6, 16⟩, ⟨1, 12, 4, 6, 20⟩, ⟨1, 12, 4, 6, 26⟩, ⟨1, 12, 4, 6, 30⟩,
  ⟨1, 2, 4, 8, 19⟩, ⟨1, 2, 4, 8, 23⟩, ⟨1, 2, 4, 8, 25⟩, ⟨1, 2, 4, 8, 29⟩,
  ⟨1, 6, 4, 12, 23⟩, ⟨1, 6, 4, 12, 19⟩, ⟨1, 6, 4, 12, 29⟩, ⟨1, 6, 4, 12, 25⟩,
  ⟨1, 8, 4, 2, 25⟩, ⟨1, 8, 4, 2, 29⟩, ⟨1, 8, 4, 2, 19⟩, ⟨1, 8, 4, 2, 23⟩,
  ⟨1, 12, 4, 6, 29⟩, ⟨1, 12, 4, 6, 25⟩, ⟨1, 12, 4, 6, 23⟩, ⟨1, 12, 4, 6, 19⟩,
  ⟨1, 16, 4, 26, 2⟩, ⟨1, 20, 4, 30, 2⟩, ⟨1, 26, 4, 16, 2⟩, ⟨1, 30, 4, 20, 2⟩,
  ⟨1, 16, 4, 26, 6⟩, ⟨1, 20, 4, 30, 6⟩, ⟨1, 26, 4, 16, 6⟩, ⟨1, 30, 4, 20, 6⟩,
  ⟨1, 16, 4, 26, 8⟩, ⟨1, 20, 4, 30, 8⟩, ⟨1, 26, 4, 16, 8⟩, ⟨1, 30, 4, 20, 8⟩,
  ⟨1, 16, 4, 26, 12⟩, ⟨1, 20, 4, 30, 12⟩, ⟨1, 26, 4, 16, 12⟩, ⟨1, 30, 4, 20, 12⟩,
  ⟨1, 19, 4, 25, 2⟩, ⟨1, 23, 4, 29, 2⟩, ⟨1, 25, 4, 19, 2⟩, ⟨1, 29, 4, 23, 2⟩,
  ⟨1, 23, 4, 29, 6⟩, ⟨1, 19, 4, 25, 6⟩, ⟨1, 29, 4, 23, 6⟩, ⟨1, 25, 4, 19, 6⟩,
  ⟨1, 25, 4, 19, 8⟩, ⟨1, 29, 4, 23, 8⟩, ⟨1, 19, 4, 25, 8⟩, ⟨1, 23, 4, 29, 8⟩,
  ⟨1, 29, 4, 23, 12⟩, ⟨1, 25, 4, 19, 12⟩, ⟨1, 23, 4, 29, 12⟩, ⟨1, 19, 4, 25, 12⟩,
  ⟨1, 16, 4, 26, 19⟩, ⟨1, 20, 4, 30, 23⟩, ⟨1, 26, 4, 16, 25⟩, ⟨1, 30, 4, 20, 29⟩,
  ⟨1, 16, 4, 26, 23⟩, ⟨1, 20, 4, 30, 19⟩, ⟨1, 26, 4, 16, 29⟩, ⟨1, 30, 4, 20, 25⟩,
  ⟨1, 16, 4, 26, 25⟩, ⟨1, 20, 4, 30, 29⟩, ⟨1, 26, 4, 16, 19⟩, ⟨1, 30, 4, 20, 23⟩,
  ⟨1, 16, 4, 26, 29⟩, ⟨1, 20, 4, 30, 25⟩, ⟨1, 26, 4, 16, 23⟩, ⟨1, 30, 4, 20, 19⟩,
  ⟨1, 19, 4, 25, 16⟩, ⟨1, 23, 4, 29, 20⟩, ⟨1, 25, 4, 19, 26⟩, ⟨1, 29, 4, 23, 30⟩,
  ⟨1, 23, 4, 29, 16⟩, ⟨1, 19, 4, 25, 20⟩, ⟨1, 29, 4, 23, 26⟩, ⟨1, 25, 4, 19, 30⟩,
  ⟨1, 25, 4, 19, 16⟩, ⟨1, 29, 4, 23, 20⟩, ⟨1, 19, 4, 25, 26⟩, ⟨1, 23, 4, 29, 30⟩,
  ⟨1, 29, 4, 23, 16⟩, ⟨1, 25, 4, 19, 20⟩, ⟨1, 23, 4, 29, 26⟩, ⟨1, 19, 4, 25, 30⟩
]

/-- The 16 transvection matrices $T_{16} \le \mathrm{GL}(5, 2)$ fixing `badexSolid1` pointwise. -/
@[expose] def t16Table : Array BitMat5 := #[
  ⟨1, 2, 4, 8, 16⟩, ⟨5, 6, 4, 12, 20⟩, ⟨11, 8, 4, 2, 26⟩, ⟨15, 12, 4, 6, 30⟩,
  ⟨2, 1, 4, 11, 19⟩, ⟨6, 5, 4, 15, 23⟩, ⟨8, 11, 4, 1, 25⟩, ⟨12, 15, 4, 5, 29⟩,
  ⟨16, 19, 4, 25, 1⟩, ⟨20, 23, 4, 29, 5⟩, ⟨26, 25, 4, 19, 11⟩, ⟨30, 29, 4, 23, 15⟩,
  ⟨19, 16, 4, 26, 2⟩, ⟨23, 20, 4, 30, 6⟩, ⟨25, 26, 4, 16, 8⟩, ⟨29, 30, 4, 20, 12⟩
]

/-- Row 5 bitmasks for the 16 lifted transvections `liftT16GL`. -/
@[expose] def liftT16R5 : Array (Fin 64) :=
  #[32, 42, 36, 46, 35, 41, 39, 45, 49, 59, 53, 63, 50, 56, 54, 60]

/-- Bit-packed $5 \times 5$ matrix for `m96GL m`. -/
@[expose] def m96Bit (m : Fin 96) : BitMat5 :=
  m96Table[m.1]'(by have : m96Table.size = 96 := rfl; omega)

private def m96InvBit (m : Fin 96) : BitMat5 :=
  m96InvTable[m.1]'(by have : m96InvTable.size = 96 := rfl; omega)

/-- Bit-packed $5 \times 5$ matrix for `t16GL t`. -/
@[expose] def t16Bit (t : Fin 16) : BitMat5 :=
  t16Table[t.1]'(by have : t16Table.size = 16 := rfl; omega)

/-- Bit-packed $6 \times 6$ matrix for `liftT16GL t`. -/
@[expose] def liftT16Bit (t : Fin 16) : BitMat6 :=
  ⟨1, 2, 4, 8, 16, liftT16R5[t.1]'(by have : liftT16R5.size = 16 := rfl; omega)⟩

private lemma m96Bit_mul_inv (m : Fin 96) : (m96Bit m).mul (m96InvBit m) = bitOneMat5 := by
  have hdec : (List.finRange 96).all
      (fun k ↦ bitMat5Eq ((m96Bit k).mul (m96InvBit k)) bitOneMat5) = true := by decide
  exact bitMat5_eq_of_bool (List.all_eq_true.mp hdec m (List.mem_finRange _))

private lemma m96InvBit_mul (m : Fin 96) : (m96InvBit m).mul (m96Bit m) = bitOneMat5 := by
  have hdec : (List.finRange 96).all
      (fun k ↦ bitMat5Eq ((m96InvBit k).mul (m96Bit k)) bitOneMat5) = true := by decide
  exact bitMat5_eq_of_bool (List.all_eq_true.mp hdec m (List.mem_finRange _))

private lemma t16Bit_sq (t : Fin 16) : (t16Bit t).mul (t16Bit t) = bitOneMat5 := by
  have hdec : (List.finRange 16).all
      (fun k ↦ bitMat5Eq ((t16Bit k).mul (t16Bit k)) bitOneMat5) = true := by decide
  exact bitMat5_eq_of_bool (List.all_eq_true.mp hdec t (List.mem_finRange _))

private lemma liftT16Bit_sq (t : Fin 16) : (liftT16Bit t).mul (liftT16Bit t) = bitOneMat6 := by
  have hdec : (List.finRange 16).all
      (fun k ↦ bitMat6Eq ((liftT16Bit k).mul (liftT16Bit k)) bitOneMat6) = true := by decide
  exact bitMat6_eq_of_bool (List.all_eq_true.mp hdec t (List.mem_finRange _))

/-- Representative matrix $m \in M_{96} \le \mathrm{GL}(5, 2)$. -/
def m96GL (m : Fin 96) : GL (Fin 5) (ZMod 2) :=
  bitMat5ToGL (m96Bit m) (m96InvBit m) (m96Bit_mul_inv m) (m96InvBit_mul m)

/-- Transvection $t \in T_{16} \le \mathrm{GL}(5, 2)$ fixing `badexSolid1` pointwise. -/
def t16GL (t : Fin 16) : GL (Fin 5) (ZMod 2) :=
  bitMat5ToGL (t16Bit t) (t16Bit t) (t16Bit_sq t) (t16Bit_sq t)

/-- Lifted transvection in $\mathrm{GL}(6, 2)$ fixing $H_0$ pointwise and intertwining
$\varphi_1$ with $t \in T_{16}$. -/
def liftT16GL (t : Fin 16) : GL (Fin 6) (ZMod 2) :=
  bitMat6ToGL (liftT16Bit t) (liftT16Bit t) (liftT16Bit_sq t) (liftT16Bit_sq t)

lemma matrix5ToBit_m96GL (m : Fin 96) : matrix5ToBit (m96GL m).1 = (m96Bit m).toFun :=
  matrix5ToBit_bitMat5ToGL _ _ _ _

lemma matrix5ToBit_t16GL (t : Fin 16) : matrix5ToBit (t16GL t).1 = (t16Bit t).toFun :=
  matrix5ToBit_bitMat5ToGL _ _ _ _

lemma matrix6ToBit_liftT16GL (t : Fin 16) :
    matrix6ToBit (liftT16GL t).1 = (liftT16Bit t).toFun :=
  matrix6ToBit_bitMat6ToGL _ _ _ _

lemma t16GL_sq (t : Fin 16) : t16GL t * t16GL t = 1 :=
  Units.ext (matrix5ToBit_injective (by
    change matrix5ToBit (t16GL t * t16GL t).1 = matrix5ToBit (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))
    rw [matrix5ToBit_mul_bit (matrix5ToBit_t16GL t) (matrix5ToBit_t16GL t), matrix5ToBit_one,
      congrArg BitMat5.toFun (t16Bit_sq t)]))

lemma t16GL_inv (t : Fin 16) : (t16GL t)⁻¹ = t16GL t :=
  inv_eq_of_mul_eq_one_right (t16GL_sq t)

lemma liftT16GL_sq (t : Fin 16) : liftT16GL t * liftT16GL t = 1 :=
  Units.ext (matrix6ToBit_injective (by
    change matrix6ToBit (liftT16GL t * liftT16GL t).1 =
      matrix6ToBit (1 : Matrix (Fin 6) (Fin 6) (ZMod 2))
    rw [matrix6ToBit_mul_bit (matrix6ToBit_liftT16GL t) (matrix6ToBit_liftT16GL t),
      matrix6ToBit_one, congrArg BitMat6.toFun (liftT16Bit_sq t)]))

lemma liftT16GL_inv (t : Fin 16) : (liftT16GL t)⁻¹ = liftT16GL t :=
  inv_eq_of_mul_eq_one_right (liftT16GL_sq t)

lemma t16GL_fix_badexSolid1 (t : Fin 16) {v : Fin 5 → ZMod 2} (hv : v ∈ badexSolid1) :
    rowEquiv (t16GL t) v = v := by
  have hdec : (List.finRange 16).all (fun s ↦ (List.finRange 32).all (fun k ↦
      !(dotZeroBit6 32 ⟨k.1, by omega⟩ && dotZeroBit6 27 ⟨k.1, by omega⟩) ||
        (t16Bit s).vecMul k == k)) = true := by decide
  have hm : embed5to6 v ∈ sigma0Sub := sigma0Sub_eq_map_badexSolid1 ▸
    Submodule.mem_map_of_mem hv
  rw [mem_sigma0Sub_iff_dotZeroBit6] at hm
  have hm' : dotZeroBit6 32 ⟨(vec5Equiv v).1, by omega⟩ = true ∧
      dotZeroBit6 27 ⟨(vec5Equiv v).1, by omega⟩ = true := by
    rwa [show vec6Equiv (embed5to6 v) = ⟨(vec5Equiv v).1, by omega⟩ from
      Fin.ext (vec6Equiv_embed5to6 v)] at hm
  have hd := List.all_eq_true.mp (List.all_eq_true.mp hdec t (List.mem_finRange _))
    (vec5Equiv v) (List.mem_finRange _)
  rw [hm'.1, hm'.2] at hd
  change (!(true && true) || (t16Bit t).vecMul (vec5Equiv v) == vec5Equiv v) = true at hd
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
  apply vec5Equiv.injective
  rw [vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL t)]
  exact hd

lemma liftT16GL_fix_h0 (t : Fin 16) {v : Fin 6 → ZMod 2} (hv : v ∈ h0Sub) :
    rowEquiv (liftT16GL t) v = v := by
  have hdec : (List.finRange 16).all (fun s ↦ (List.finRange 32).all (fun k ↦
      (liftT16Bit s).vecMul ⟨k.1, by omega⟩ == ⟨k.1, by omega⟩)) = true := by decide
  let w : Fin 5 → ZMod 2 := embed5to6Equiv.symm ⟨v, hv⟩
  have hvw : embed5to6 w = v := by
    rw [← embed5to6Equiv_apply, embed5to6Equiv.apply_symm_apply]
  have hd := List.all_eq_true.mp (List.all_eq_true.mp hdec t (List.mem_finRange _))
    (vec5Equiv w) (List.mem_finRange _)
  rw [beq_iff_eq] at hd
  conv_lhs => rw [← hvw]
  conv_rhs => rw [← hvw]
  apply vec6Equiv.injective
  rw [vec6Equiv_rowEquiv_bit _ _ (matrix6ToBit_liftT16GL t)]
  have heq : vec6Equiv (embed5to6 w) = ⟨(vec5Equiv w).1, by omega⟩ :=
    Fin.ext (vec6Equiv_embed5to6 w)
  rw [heq, hd]

lemma liftT16GL_preserves_h0Sub (t : Fin 16) :
    h0Sub.map (rowEquiv (liftT16GL t)).toLinearMap = h0Sub := by
  ext v
  refine ⟨?_, fun hv ↦ ⟨v, hv, by simp [liftT16GL_fix_h0 t hv]⟩⟩
  rintro ⟨w, hw, rfl⟩
  simpa [liftT16GL_fix_h0 t hw] using hw

lemma liftT16GL_preserves_sigma0Sub (t : Fin 16) :
    sigma0Sub.map (rowEquiv (liftT16GL t)).toLinearMap = sigma0Sub := by
  have h0 : sigma0Sub ≤ h0Sub := sigma0Sub_def ▸ inf_le_left
  ext v
  refine ⟨?_, fun hv ↦ ⟨v, hv, by simp [liftT16GL_fix_h0 t (h0 hv)]⟩⟩
  rintro ⟨w, hw, rfl⟩
  simpa [liftT16GL_fix_h0 t (h0 hw)] using hw

lemma liftT16GL_preserves_r1Sub6 (t : Fin 16) :
    r1Sub6.map (rowEquiv (liftT16GL t)).toLinearMap = r1Sub6 := by
  have hr0 : r1Sub6 ≤ h0Sub := by
    rw [r1Sub6_eq_map_r1Sub5]
    rintro _ ⟨w, _, rfl⟩
    exact mem_h0Sub_iff.mpr (embed5to6_apply_last w)
  ext v
  refine ⟨?_, fun hv ↦ ⟨v, hv, by simp [liftT16GL_fix_h0 t (hr0 hv)]⟩⟩
  rintro ⟨w, hw, rfl⟩
  simpa [liftT16GL_fix_h0 t (hr0 hw)] using hw

lemma liftT16GL_preserves_badex6Lines (t : Fin 16) :
    (Submodule.map (rowEquiv (liftT16GL t)).toLinearMap) '' badex6Lines = badex6Lines := by
  have hfix : ∀ e ∈ badex6Lines, e.map (rowEquiv (liftT16GL t)).toLinearMap = e := fun e he ↦ by
    ext v
    refine ⟨?_, fun hv ↦ ⟨v, hv, by
      simp [liftT16GL_fix_h0 t (badex6Lines_subset_le_h0Sub he hv)]⟩⟩
    rintro ⟨w, hw, rfl⟩
    simpa [liftT16GL_fix_h0 t (badex6Lines_subset_le_h0Sub he hw)] using hw
  ext e
  refine ⟨?_, fun he ↦ ⟨e, he, hfix e he⟩⟩
  rintro ⟨e', he', rfl⟩
  rwa [hfix e' he']

lemma liftT16GL_preserves_badex6Q (t : Fin 16) :
    mapVertex (rowEquiv (liftT16GL t)) '' badex6Q = badex6Q := by
  have hfix : ∀ P ∈ badex6Q, mapVertex (rowEquiv (liftT16GL t)) P = P := fun P hP ↦ by
    apply Subtype.ext
    rw [coe_mapVertex]
    ext v
    refine ⟨?_, fun hv ↦ ⟨v, hv, by
      simp [liftT16GL_fix_h0 t (badex6Q_subset_le_h0Sub hP hv)]⟩⟩
    rintro ⟨w, hw, rfl⟩
    simpa [liftT16GL_fix_h0 t (badex6Q_subset_le_h0Sub hP hw)] using hw
  ext P
  refine ⟨?_, fun hP ↦ ⟨P, hP, hfix P hP⟩⟩
  rintro ⟨Q, hQ, rfl⟩
  rwa [hfix Q hQ]

lemma liftT16GL_preserves_h1Sub (t : Fin 16) :
    h1Sub.map (rowEquiv (liftT16GL t)).toLinearMap = h1Sub := by
  have : FiniteDimensional (ZMod 2) h1Sub :=
    Module.finite_of_finrank_pos (by rw [finrank_h1Sub]; decide)
  have hdec : (List.finRange 16).all (fun s ↦ (List.finRange 64).all (fun k ↦
      !dotZeroBit6 27 k || dotZeroBit6 27 ((liftT16Bit s).vecMul k))) = true := by decide
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    change v ∈ h1Sub at hv
    rw [mem_h1Sub_iff_dotZeroBit6] at hv ⊢
    change dotZeroBit6 27 (vec6Equiv (rowEquiv (liftT16GL t) v)) = true
    rw [vec6Equiv_rowEquiv_bit _ _ (matrix6ToBit_liftT16GL t)]
    have hd := List.all_eq_true.mp (List.all_eq_true.mp hdec t (List.mem_finRange _))
      (vec6Equiv v) (List.mem_finRange _)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, hv] at hd
    exact hd.resolve_left (not_not.mpr rfl)
  · rw [LinearEquiv.finrank_map_eq]

lemma liftT16GL_preserves_h2Sub (t : Fin 16) :
    h2Sub.map (rowEquiv (liftT16GL t)).toLinearMap = h2Sub := by
  have : FiniteDimensional (ZMod 2) h2Sub :=
    Module.finite_of_finrank_pos (by rw [finrank_h2Sub]; decide)
  have hdec : (List.finRange 16).all (fun s ↦ (List.finRange 64).all (fun k ↦
      !dotZeroBit6 59 k || dotZeroBit6 59 ((liftT16Bit s).vecMul k))) = true := by decide
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    change v ∈ h2Sub at hv
    rw [mem_h2Sub_iff_dotZeroBit6] at hv ⊢
    change dotZeroBit6 59 (vec6Equiv (rowEquiv (liftT16GL t) v)) = true
    rw [vec6Equiv_rowEquiv_bit _ _ (matrix6ToBit_liftT16GL t)]
    have hd := List.all_eq_true.mp (List.all_eq_true.mp hdec t (List.mem_finRange _))
      (vec6Equiv v) (List.mem_finRange _)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, hv] at hd
    exact hd.resolve_left (not_not.mpr rfl)
  · rw [LinearEquiv.finrank_map_eq]

lemma rowEquiv_liftT16GL_phi1Sub (t : Fin 16) (v : Fin 5 → ZMod 2) :
    rowEquiv (liftT16GL t) (phi1Sub v) = phi1Sub (rowEquiv (t16GL t) v) := by
  have hdec : (List.finRange 16).all (fun s ↦ (List.finRange 5).all (fun i ↦
      ((phi1BitMat.mul6 (liftT16Bit s)).toFun i) ==
        (((t16Bit s).mul56 phi1BitMat).toFun i))) = true := by decide
  have hmul : phi1BitMat.mul6 (liftT16Bit t) = (t16Bit t).mul56 phi1BitMat := by
    have ht := List.all_eq_true.mp hdec t (List.mem_finRange _)
    have h0 := beq_iff_eq.mp (List.all_eq_true.mp ht 0 (List.mem_finRange _))
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp ht 1 (List.mem_finRange _))
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp ht 2 (List.mem_finRange _))
    have h3 := beq_iff_eq.mp (List.all_eq_true.mp ht 3 (List.mem_finRange _))
    have h4 := beq_iff_eq.mp (List.all_eq_true.mp ht 4 (List.mem_finRange _))
    cases hA : phi1BitMat.mul6 (liftT16Bit t) with
    | mk a0 a1 a2 a3 a4 =>
      cases hB : (t16Bit t).mul56 phi1BitMat with
      | mk b0 b1 b2 b3 b4 =>
        rw [hA, hB] at h0 h1 h2 h3 h4
        change a0 = b0 at h0; change a1 = b1 at h1; change a2 = b2 at h2
        change a3 = b3 at h3; change a4 = b4 at h4
        subst h0 h1 h2 h3 h4; rfl
  apply vec6Equiv.injective
  rw [vec6Equiv_rowEquiv_bit _ _ (matrix6ToBit_liftT16GL t), vec6Equiv_phi1Sub,
    ← BitMat56.vecMul6_assoc, hmul, BitMat5.vecMul56_assoc, vec6Equiv_phi1Sub,
    vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL t)]

private def bAdBit : BitMat5 := ⟨4, 10, 3, 17, 1⟩
private def bInvBit : BitMat5 := ⟨16, 20, 1, 22, 24⟩
private def tau5AdBit : BitMat5 := ⟨1, 3, 4, 12, 16⟩

private lemma bAd_mul_bInv : bAdBit.mul bInvBit = bitOneMat5 :=
  bitMat5_eq_of_bool (by decide)

private lemma bInv_mul_bAd : bInvBit.mul bAdBit = bitOneMat5 :=
  bitMat5_eq_of_bool (by decide)

private lemma bAd_tau5_bInv : (bAdBit.mul tau5BitMat).mul bInvBit = tau5AdBit :=
  bitMat5_eq_of_bool (by decide)

private def gl2Idx (c2 c3 : ℕ) : ℕ :=
  if c2 = 1 then (if c3 = 2 then 0 else 1)
  else if c2 = 2 then (if c3 = 1 then 2 else 3)
  else (if c3 = 1 then 4 else 5)

private def findM96 (r2 r3 : Fin 16) : Fin 96 :=
  ⟨(gl2Idx (r2.1 / 4) (r3.1 / 4) * 16 + (r2.1 % 4) * 4 + (r3.1 % 4)) % 96,
    Nat.mod_lt _ (by decide)⟩

private lemma findM96_spec_dec :
    (List.finRange 16).all (fun r2 ↦ (List.finRange 16).all (fun r3 ↦
      !(r2.1 / 4 != 0 && r3.1 / 4 != 0 && r2.1 / 4 != r3.1 / 4) ||
        bitMat5Eq ((bAdBit.mul (m96Bit (findM96 r2 r3))).mul bInvBit)
          ⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩)) = true := by decide

private lemma t16_ad_dec :
    (List.finRange 16).all (fun t ↦
      bitMat5Eq ((bAdBit.mul (t16Bit t)).mul bInvBit)
        ⟨1, 2, 4, 8, ⟨16 + t.1, by omega⟩⟩) = true := by decide

private lemma gl2_of_inj_dec :
    ([2, 3] : List (Fin 32)).all (fun r1 ↦
      (List.finRange 16).all (fun r2 ↦ (List.finRange 16).all (fun r3 ↦
        (List.finRange 4).any (fun k ↦
          let M : BitMat5 := ⟨1, r1, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩
          M.vecMul ⟨k.1, by omega⟩ == M.vecMul 4 ||
          M.vecMul ⟨k.1, by omega⟩ == M.vecMul 8 ||
          M.vecMul ⟨k.1, by omega⟩ == M.vecMul 12) ||
        (r2.1 / 4 != 0 && r3.1 / 4 != 0 && r2.1 / 4 != r3.1 / 4)))) = true := by decide

private lemma m96_mul_t16_ad (r2 r3 : Fin 16) (t : Fin 16) :
    (⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩ : BitMat5).mul
        ⟨1, 2, 4, 8, ⟨16 + t.1, by omega⟩⟩ =
      ⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, ⟨16 + t.1, by omega⟩⟩ := by
  have hdec : (List.finRange 16).all (fun t' ↦
      let T : BitMat5 := ⟨1, 2, 4, 8, ⟨16 + t'.1, by omega⟩⟩
      (List.finRange 16).all (fun x ↦ T.vecMul ⟨x.1, by omega⟩ == ⟨x.1, by omega⟩) &&
      T.vecMul 16 == ⟨16 + t'.1, by omega⟩) = true := by decide
  have ht := List.all_eq_true.mp hdec t (List.mem_finRange _)
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ht
  have hx := fun (x : Fin 16) ↦ ht.1 x (List.mem_finRange _)
  apply bitMat5_ext
  · exact hx 1
  · exact hx 2
  · exact hx r2
  · exact hx r3
  · exact ht.2

private lemma iteTrueEq {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma iteFalseEq {α : Type*} {p : Prop} [Decidable p] (hp : ¬p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma bitMat5_vecMul_1 (B : BitMat5) : B.vecMul 1 = B.r0 := by
  apply Fin.ext
  change (if 1 % 2 = 1 then B.r0.1 else 0) ^^^ ((if (1 / 2) % 2 = 1 then B.r1.1 else 0) ^^^
    ((if (1 / 4) % 2 = 1 then B.r2.1 else 0) ^^^ ((if (1 / 8) % 2 = 1 then B.r3.1 else 0) ^^^
      (if (1 / 16) % 2 = 1 then B.r4.1 else 0)))) = B.r0.1
  rw [iteTrueEq (by decide : 1 % 2 = 1), iteFalseEq (by decide : ¬ (1 / 2) % 2 = 1),
    iteFalseEq (by decide : ¬ (1 / 4) % 2 = 1), iteFalseEq (by decide : ¬ (1 / 8) % 2 = 1),
    iteFalseEq (by decide : ¬ (1 / 16) % 2 = 1), Nat.xor_zero, Nat.xor_zero, Nat.xor_zero,
    Nat.xor_zero]

private lemma bitMat5_vecMul_2 (B : BitMat5) : B.vecMul 2 = B.r1 := by
  apply Fin.ext
  change (if 2 % 2 = 1 then B.r0.1 else 0) ^^^ ((if (2 / 2) % 2 = 1 then B.r1.1 else 0) ^^^
    ((if (2 / 4) % 2 = 1 then B.r2.1 else 0) ^^^ ((if (2 / 8) % 2 = 1 then B.r3.1 else 0) ^^^
      (if (2 / 16) % 2 = 1 then B.r4.1 else 0)))) = B.r1.1
  rw [iteFalseEq (by decide : ¬ 2 % 2 = 1), iteTrueEq (by decide : (2 / 2) % 2 = 1),
    iteFalseEq (by decide : ¬ (2 / 4) % 2 = 1), iteFalseEq (by decide : ¬ (2 / 8) % 2 = 1),
    iteFalseEq (by decide : ¬ (2 / 16) % 2 = 1), Nat.zero_xor, Nat.xor_zero, Nat.xor_zero,
    Nat.xor_zero]

private lemma bitMat5_vecMul_4 (B : BitMat5) : B.vecMul 4 = B.r2 := by
  apply Fin.ext
  change (if 4 % 2 = 1 then B.r0.1 else 0) ^^^ ((if (4 / 2) % 2 = 1 then B.r1.1 else 0) ^^^
    ((if (4 / 4) % 2 = 1 then B.r2.1 else 0) ^^^ ((if (4 / 8) % 2 = 1 then B.r3.1 else 0) ^^^
      (if (4 / 16) % 2 = 1 then B.r4.1 else 0)))) = B.r2.1
  rw [iteFalseEq (by decide : ¬ 4 % 2 = 1), iteFalseEq (by decide : ¬ (4 / 2) % 2 = 1),
    iteTrueEq (by decide : (4 / 4) % 2 = 1), iteFalseEq (by decide : ¬ (4 / 8) % 2 = 1),
    iteFalseEq (by decide : ¬ (4 / 16) % 2 = 1), Nat.zero_xor, Nat.zero_xor, Nat.xor_zero,
    Nat.xor_zero]

private lemma bitMat5_vecMul_8 (B : BitMat5) : B.vecMul 8 = B.r3 := by
  apply Fin.ext
  change (if 8 % 2 = 1 then B.r0.1 else 0) ^^^ ((if (8 / 2) % 2 = 1 then B.r1.1 else 0) ^^^
    ((if (8 / 4) % 2 = 1 then B.r2.1 else 0) ^^^ ((if (8 / 8) % 2 = 1 then B.r3.1 else 0) ^^^
      (if (8 / 16) % 2 = 1 then B.r4.1 else 0)))) = B.r3.1
  rw [iteFalseEq (by decide : ¬ 8 % 2 = 1), iteFalseEq (by decide : ¬ (8 / 2) % 2 = 1),
    iteFalseEq (by decide : ¬ (8 / 4) % 2 = 1), iteTrueEq (by decide : (8 / 8) % 2 = 1),
    iteFalseEq (by decide : ¬ (8 / 16) % 2 = 1), Nat.zero_xor, Nat.zero_xor, Nat.zero_xor,
    Nat.xor_zero]

private lemma bitMat5_vecMul_16 (B : BitMat5) : B.vecMul 16 = B.r4 := by
  apply Fin.ext
  change (if 16 % 2 = 1 then B.r0.1 else 0) ^^^ ((if (16 / 2) % 2 = 1 then B.r1.1 else 0) ^^^
    ((if (16 / 4) % 2 = 1 then B.r2.1 else 0) ^^^
      ((if (16 / 8) % 2 = 1 then B.r3.1 else 0) ^^^
        (if (16 / 16) % 2 = 1 then B.r4.1 else 0)))) = B.r4.1
  rw [iteFalseEq (by decide : ¬ 16 % 2 = 1), iteFalseEq (by decide : ¬ (16 / 2) % 2 = 1),
    iteFalseEq (by decide : ¬ (16 / 4) % 2 = 1), iteFalseEq (by decide : ¬ (16 / 8) % 2 = 1),
    iteTrueEq (by decide : (16 / 16) % 2 = 1), Nat.zero_xor, Nat.zero_xor, Nat.zero_xor,
    Nat.zero_xor]

private lemma bitMat5_vecMul_3 (B : BitMat5) (h0 : B.r0 = 1) :
    B.vecMul 3 = ⟨1 ^^^ B.r1.1, Nat.xor_lt_two_pow (n := 5) (by decide) B.r1.2⟩ := by
  apply Fin.ext
  change (if 3 % 2 = 1 then B.r0.1 else 0) ^^^ ((if (3 / 2) % 2 = 1 then B.r1.1 else 0) ^^^
    ((if (3 / 4) % 2 = 1 then B.r2.1 else 0) ^^^ ((if (3 / 8) % 2 = 1 then B.r3.1 else 0) ^^^
      (if (3 / 16) % 2 = 1 then B.r4.1 else 0)))) = 1 ^^^ B.r1.1
  rw [iteTrueEq (by decide : 3 % 2 = 1), iteTrueEq (by decide : (3 / 2) % 2 = 1),
    iteFalseEq (by decide : ¬ (3 / 4) % 2 = 1), iteFalseEq (by decide : ¬ (3 / 8) % 2 = 1),
    iteFalseEq (by decide : ¬ (3 / 16) % 2 = 1), Nat.xor_zero, Nat.xor_zero, Nat.xor_zero,
    h0, Fin.val_one]

private lemma bitMat5_vecMul_12 (B : BitMat5) :
    B.vecMul 12 = ⟨B.r2.1 ^^^ B.r3.1, Nat.xor_lt_two_pow (n := 5) B.r2.2 B.r3.2⟩ := by
  apply Fin.ext
  change (if 12 % 2 = 1 then B.r0.1 else 0) ^^^ ((if (12 / 2) % 2 = 1 then B.r1.1 else 0) ^^^
    ((if (12 / 4) % 2 = 1 then B.r2.1 else 0) ^^^
      ((if (12 / 8) % 2 = 1 then B.r3.1 else 0) ^^^
        (if (12 / 16) % 2 = 1 then B.r4.1 else 0)))) = B.r2.1 ^^^ B.r3.1
  rw [iteFalseEq (by decide : ¬ 12 % 2 = 1), iteFalseEq (by decide : ¬ (12 / 2) % 2 = 1),
    iteTrueEq (by decide : (12 / 4) % 2 = 1), iteTrueEq (by decide : (12 / 8) % 2 = 1),
    iteFalseEq (by decide : ¬ (12 / 16) % 2 = 1), Nat.xor_zero, Nat.zero_xor, Nat.zero_xor]

private lemma bitMat5_vecMul_lt16 (A B : BitMat5) (h0 : A.r0 = B.r0) (h1 : A.r1 = B.r1)
    (h2 : A.r2 = B.r2) (h3 : A.r3 = B.r3) {k : ℕ} (hk : k < 16) :
    A.vecMul ⟨k, by omega⟩ = B.vecMul ⟨k, by omega⟩ := by
  have hA4 : (if (k / 16) % 2 = 1 then A.r4.1 else 0) = 0 := iteFalseEq (by omega) _ _
  have hB4 : (if (k / 16) % 2 = 1 then B.r4.1 else 0) = 0 := iteFalseEq (by omega) _ _
  apply Fin.ext
  change (if k % 2 = 1 then A.r0.1 else 0) ^^^ ((if (k / 2) % 2 = 1 then A.r1.1 else 0) ^^^
    ((if (k / 4) % 2 = 1 then A.r2.1 else 0) ^^^ ((if (k / 8) % 2 = 1 then A.r3.1 else 0) ^^^
      (if (k / 16) % 2 = 1 then A.r4.1 else 0)))) =
    (if k % 2 = 1 then B.r0.1 else 0) ^^^ ((if (k / 2) % 2 = 1 then B.r1.1 else 0) ^^^
      ((if (k / 4) % 2 = 1 then B.r2.1 else 0) ^^^ ((if (k / 8) % 2 = 1 then B.r3.1 else 0) ^^^
        (if (k / 16) % 2 = 1 then B.r4.1 else 0))))
  rw [h0, h1, h2, h3, hA4, hB4]

/-- Exact factorization of the flag stabilizer in $\mathrm{PG}(4, 2)$:
$\mathrm{Stab}_{\mathrm{GL}(5, 2)}(R, r_1, \Sigma_0) = \{I_5, \tau_5\} M_{96} T_{16}$. -/
theorem stab_flag_pg4_factorization (g : GL (Fin 5) (ZMod 2))
    (hR : mapVertex (rowEquiv g) badexP3 = badexP3)
    (hr1 : r1Sub5.map (rowEquiv g).toLinearMap = r1Sub5)
    (hS : badexSolid1.map (rowEquiv g).toLinearMap = badexSolid1) :
    ∃ (a : Bool) (m : Fin 96) (t : Fin 16),
      g = (if a then tau5GL else 1) * m96GL m * t16GL t := by
  let G : BitMat5 := ⟨matrix5ToBit g.1 0, matrix5ToBit g.1 1, matrix5ToBit g.1 2,
    matrix5ToBit g.1 3, matrix5ToBit g.1 4⟩
  have hG : matrix5ToBit g.1 = G.toFun := by
    ext i; fin_cases i <;> rfl
  have hG_vec : ∀ v : Fin 5 → ZMod 2, vec5Equiv (rowEquiv g v) = G.vecMul (vec5Equiv v) :=
    fun v ↦ vec5Equiv_rowEquiv_bit g G hG v
  have hG_inj : Function.Injective G.vecMul := fun x y hxy ↦ by
    have h1 := hG_vec (vec5Equiv.symm x)
    have h2 := hG_vec (vec5Equiv.symm y)
    rw [vec5Equiv.apply_symm_apply] at h1 h2
    exact vec5Equiv.symm.injective ((rowEquiv g).injective (vec5Equiv.injective
      (h1.trans (hxy.trans h2.symm))))
  have hbit_one_vec : ∀ v : Fin 32, bitOneMat5.vecMul v = v := by decide
  have hbInv_inj : Function.Injective bInvBit.vecMul := fun x y hxy ↦ by
    have h := congrArg bAdBit.vecMul hxy
    rwa [← bitMat5_vecMul_assoc, ← bitMat5_vecMul_assoc, bInv_mul_bAd, hbit_one_vec,
      hbit_one_vec] at h
  have hbAd_inj : Function.Injective bAdBit.vecMul := fun x y hxy ↦ by
    have h := congrArg bInvBit.vecMul hxy
    rwa [← bitMat5_vecMul_assoc, ← bitMat5_vecMul_assoc, bAd_mul_bInv, hbit_one_vec,
      hbit_one_vec] at h
  let M : BitMat5 := (bAdBit.mul G).mul bInvBit
  have hM_vec : ∀ k : Fin 32, M.vecMul k = bInvBit.vecMul (G.vecMul (bAdBit.vecMul k)) :=
    fun k ↦ by dsimp [M]; rw [bitMat5_vecMul_assoc, bitMat5_vecMul_assoc]
  have hM_inj : Function.Injective M.vecMul := fun x y hxy ↦ by
    dsimp only at hxy
    rw [hM_vec, hM_vec] at hxy
    exact hbAd_inj (hG_inj (hbInv_inj hxy))
  have hG0 : G.vecMul 0 = 0 := by
    have h := hG_vec 0
    rw [map_zero, vec5Equiv_zero] at h
    exact h.symm
  have hG4 : G.vecMul 4 = 4 := by
    have hcoe := congrArg (fun P : Vertex (ZMod 2) (Fin 5 → ZMod 2) ↦ P.1) hR
    rw [coe_mapVertex, coe_badexP3] at hcoe
    have hm : rowEquiv g ![0, 0, 1, 0, 0] ∈
        ((ZMod 2) ∙ (![0, 0, 1, 0, 0] : Fin 5 → ZMod 2)) := by
      rw [← hcoe]
      exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
    rw [mem_span_singleton_zmod_two] at hm
    have hne : rowEquiv g ![0, 0, 1, 0, 0] ≠ 0 := fun h ↦ by
      have h0 : (![(0 : ZMod 2), 0, 1, 0, 0] : Fin 5 → ZMod 2) = 0 :=
        (rowEquiv g).injective (h.trans (map_zero _).symm)
      exact absurd h0 (by decide)
    have heq := hm.resolve_left hne
    have h4 : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4 := by decide
    have hv := congrArg vec5Equiv heq
    rwa [hG_vec, h4] at hv
  have hr0_eq : M.r0 = 1 := by
    rw [← bitMat5_vecMul_1 M, hM_vec, (by decide : bAdBit.vecMul 1 = 4), hG4]; decide
  have hr1_eq : M.r1 = 2 ∨ M.r1 = 3 := by
    have hm : rowEquiv g (vec5Equiv.symm 10) ∈ r1Sub5 := by
      rw [← hr1]
      refine Submodule.mem_map_of_mem ?_
      rw [r1Sub5_def]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [r1Sub5_def, mem_span_pair_zmod_two] at hm
    have h14 : vec5Equiv.symm (4 : Fin 32) + vec5Equiv.symm 10 = vec5Equiv.symm 14 :=
      vec5Equiv.injective (by simp only [vec5Equiv_add, vec5Equiv.apply_symm_apply]; decide)
    rw [h14] at hm
    have hG10 : G.vecMul 10 = 10 ∨ G.vecMul 10 = 14 := by
      have h10_ne0 : G.vecMul 10 ≠ 0 := fun h ↦ by
        have := hG_inj (h.trans hG0.symm); exact absurd this (by decide)
      have h10_ne4 : G.vecMul 10 ≠ 4 := fun h ↦ by
        have := hG_inj (h.trans hG4.symm); exact absurd this (by decide)
      rcases hm with h | h | h | h
      · have h0 := congrArg vec5Equiv h
        rw [hG_vec, vec5Equiv.apply_symm_apply, vec5Equiv_zero] at h0
        exact absurd h0 h10_ne0
      · have h4' := congrArg vec5Equiv h
        rw [hG_vec, vec5Equiv.apply_symm_apply, vec5Equiv.apply_symm_apply] at h4'
        exact absurd h4' h10_ne4
      · left
        have h10' := congrArg vec5Equiv h
        rwa [hG_vec, vec5Equiv.apply_symm_apply] at h10'
      · right
        have h14' := congrArg vec5Equiv h
        rwa [hG_vec, vec5Equiv.apply_symm_apply, vec5Equiv.apply_symm_apply] at h14'
    rw [← bitMat5_vecMul_2 M, hM_vec, (by decide : bAdBit.vecMul 2 = 10)]
    rcases hG10 with h | h <;> rw [h]
    · left; decide
    · right; decide
  have hS_lt : ∀ k : Fin 32, vec5Equiv.symm k ∈ badexSolid1 ↔ (bInvBit.vecMul k).1 < 16 := by
    intro k; rw [mem_badexSolid1_iff]; revert k; decide
  have hS_pres : ∀ k : Fin 32,
      vec5Equiv.symm k ∈ badexSolid1 ↔ vec5Equiv.symm (G.vecMul k) ∈ badexSolid1 := by
    intro k
    have hgv : vec5Equiv.symm (G.vecMul k) = rowEquiv g (vec5Equiv.symm k) :=
      vec5Equiv.injective (by rw [hG_vec, vec5Equiv.apply_symm_apply, vec5Equiv.apply_symm_apply])
    rw [hgv]
    constructor
    · intro hk
      have hm : rowEquiv g (vec5Equiv.symm k) ∈ badexSolid1.map (rowEquiv g).toLinearMap :=
        Submodule.mem_map_of_mem hk
      rwa [hS] at hm
    · intro hk
      rw [← hS, Submodule.mem_map] at hk
      obtain ⟨w, hw, hwe⟩ := hk
      exact (rowEquiv g).injective hwe ▸ hw
  have hr2_lt : M.r2.1 < 16 := by
    rw [← bitMat5_vecMul_4 M, hM_vec, (by decide : bAdBit.vecMul 4 = 3), ← hS_lt, ← hS_pres]
    rw [hS_lt]; decide
  have hr3_lt : M.r3.1 < 16 := by
    rw [← bitMat5_vecMul_8 M, hM_vec, (by decide : bAdBit.vecMul 8 = 17), ← hS_lt, ← hS_pres]
    rw [hS_lt]; decide
  have hr4_ge : 16 ≤ M.r4.1 := by
    rw [← bitMat5_vecMul_16 M, hM_vec, (by decide : bAdBit.vecMul 16 = 1)]
    by_contra hlt
    have h16 : (bInvBit.vecMul (G.vecMul 1)).1 < 16 := by omega
    rw [← hS_lt, ← hS_pres, hS_lt] at h16
    exact absurd h16 (by decide)
  let a : Bool := decide (M.r1 = 3)
  let M' : BitMat5 := if a then tau5AdBit.mul M else M
  have htau5Ad_sq : tau5AdBit.mul tau5AdBit = bitOneMat5 := bitMat5_eq_of_bool (by decide)
  have htau5_sq : tau5BitMat.mul tau5BitMat = bitOneMat5 := bitMat5_eq_of_bool (by decide)
  have hM'_inj : Function.Injective M'.vecMul := by
    by_cases ha : a = true
    · simp only [M', ha, ↓reduceIte]
      intro x y hxy
      have hxy1 : M.vecMul (tau5AdBit.vecMul x) = M.vecMul (tau5AdBit.vecMul y) := by
        simpa [bitMat5_vecMul_assoc] using hxy
      have hxy' := congrArg tau5AdBit.vecMul (hM_inj hxy1)
      rwa [← bitMat5_vecMul_assoc, ← bitMat5_vecMul_assoc, htau5Ad_sq, hbit_one_vec,
        hbit_one_vec] at hxy'
    · simp only [M', ha, Bool.false_eq_true, ↓reduceIte]; exact hM_inj
  have hM'_rows : M'.r0 = 1 ∧ M'.r1 = 2 ∧ M'.r2.1 < 16 ∧ M'.r3.1 < 16 ∧ 16 ≤ M'.r4.1 := by
    have hr_mul : ∀ B : BitMat5, (tau5AdBit.mul B).r0 = B.r0 ∧
        (tau5AdBit.mul B).r1 = B.vecMul 3 ∧ (tau5AdBit.mul B).r2 = B.r2 ∧
        (tau5AdBit.mul B).r3 = B.vecMul 12 ∧ (tau5AdBit.mul B).r4 = B.r4 := fun B ↦
      ⟨bitMat5_vecMul_1 B, rfl, bitMat5_vecMul_4 B, rfl, bitMat5_vecMul_16 B⟩
    have hM_vec3 : M.vecMul 3 = ⟨1 ^^^ M.r1.1,
        Nat.xor_lt_two_pow (n := 5) (by decide) M.r1.2⟩ :=
      bitMat5_vecMul_3 M hr0_eq
    have hM_vec12 : M.vecMul 12 = ⟨M.r2.1 ^^^ M.r3.1,
        Nat.xor_lt_two_pow (n := 5) M.r2.2 M.r3.2⟩ :=
      bitMat5_vecMul_12 M
    by_cases ha : a = true
    · have ha3 : M.r1 = 3 := by simpa [a] using ha
      have h13 : (⟨1 ^^^ (3 : Fin 32).1,
          Nat.xor_lt_two_pow (n := 5) (by decide) (3 : Fin 32).2⟩ : Fin 32) = 2 := by decide
      simp only [M', ha, ↓reduceIte, hr_mul, hr0_eq, hr2_lt, hr4_ge, hM_vec3, ha3, h13,
        hM_vec12, true_and]
      exact ⟨Nat.xor_lt_two_pow (n := 4) hr2_lt hr3_lt, trivial⟩
    · have ha3 : M.r1 ≠ 3 := by simpa [a] using ha
      have ha2 : M.r1 = 2 := hr1_eq.resolve_right ha3
      simp only [M', ha, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hr0_eq, ha2, hr2_lt, hr3_lt, hr4_ge⟩
  obtain ⟨hM'0, hM'1, hM'2, hM'3, hM'4⟩ := hM'_rows
  let r2 : Fin 16 := ⟨M'.r2.1, hM'2⟩
  let r3 : Fin 16 := ⟨M'.r3.1, hM'3⟩
  have hM'_prefix : ∀ (k : ℕ) (hk : k < 16), M'.vecMul ⟨k, by omega⟩ =
      (⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩ : BitMat5).vecMul ⟨k, by omega⟩ :=
    fun k hk ↦ bitMat5_vecMul_lt16 M' ⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩
      hM'0 hM'1 rfl rfl hk
  have hgl2 : r2.1 / 4 ≠ 0 ∧ r3.1 / 4 ≠ 0 ∧ r2.1 / 4 ≠ r3.1 / 4 := by
    have hdec := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp gl2_of_inj_dec 2
      (by decide)) r2 (List.mem_finRange _)) r3 (List.mem_finRange _)
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hdec
    rcases hdec with hbad | ⟨⟨h1, h2⟩, h3⟩
    · exfalso
      obtain ⟨k, _, hkeq⟩ := List.any_eq_true.mp hbad
      simp only [Bool.or_eq_true, beq_iff_eq] at hkeq
      have hk' := hM'_prefix k.1 (by omega)
      have h4' : M'.vecMul 4 =
          (⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩ : BitMat5).vecMul 4 :=
        hM'_prefix 4 (by decide)
      have h8' : M'.vecMul 8 =
          (⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩ : BitMat5).vecMul 8 :=
        hM'_prefix 8 (by decide)
      have h12' : M'.vecMul 12 =
          (⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩ : BitMat5).vecMul 12 :=
        hM'_prefix 12 (by decide)
      change M'.vecMul ⟨k.1, by omega⟩ =
          (⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩ : BitMat5).vecMul ⟨k.1, by omega⟩
        at hk'
      rw [← hk', ← h4', ← h8', ← h12'] at hkeq
      rcases hkeq with (h | h) | h
      · have := hM'_inj h; exact absurd (congrArg Fin.val this) (by dsimp; omega)
      · have := hM'_inj h; exact absurd (congrArg Fin.val this) (by dsimp; omega)
      · have := hM'_inj h; exact absurd (congrArg Fin.val this) (by dsimp; omega)
    · exact ⟨h1, h2, h3⟩
  let m : Fin 96 := findM96 r2 r3
  let t : Fin 16 := ⟨M'.r4.1 - 16, by omega⟩
  have hm_eq : (bAdBit.mul (m96Bit m)).mul bInvBit =
      ⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, 16⟩ := by
    have hdec := List.all_eq_true.mp (List.all_eq_true.mp findM96_spec_dec r2
      (List.mem_finRange _)) r3 (List.mem_finRange _)
    have hcond : (r2.1 / 4 != 0 && r3.1 / 4 != 0 && r2.1 / 4 != r3.1 / 4) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨⟨hgl2.1, hgl2.2.1⟩, hgl2.2.2⟩
    rw [hcond] at hdec
    exact bitMat5_eq_of_bool hdec
  have ht_eq : (bAdBit.mul (t16Bit t)).mul bInvBit =
      ⟨1, 2, 4, 8, ⟨16 + t.1, by omega⟩⟩ :=
    bitMat5_eq_of_bool (List.all_eq_true.mp t16_ad_dec t (List.mem_finRange _))
  have hM'_eq_ad : M' = (bAdBit.mul ((m96Bit m).mul (t16Bit t))).mul bInvBit := by
    have hM'_struct : M' =
        ⟨1, 2, ⟨r2.1, by omega⟩, ⟨r3.1, by omega⟩, ⟨16 + t.1, by omega⟩⟩ :=
      bitMat5_ext hM'0 hM'1 rfl rfl (Fin.ext (by dsimp [t]; omega))
    rw [hM'_struct, ← m96_mul_t16_ad r2 r3 t, ← hm_eq, ← ht_eq]
    calc ((bAdBit.mul (m96Bit m)).mul bInvBit).mul ((bAdBit.mul (t16Bit t)).mul bInvBit)
        = (bAdBit.mul (m96Bit m)).mul
            ((bInvBit.mul bAdBit).mul ((t16Bit t).mul bInvBit)) := by
          simp only [bitMat5_mul_assoc]
      _ = (bAdBit.mul ((m96Bit m).mul (t16Bit t))).mul bInvBit := by
          rw [bInv_mul_bAd, bitMat5_one_mul]
          simp only [bitMat5_mul_assoc]
  have hG_eq : G = ((if a then tau5BitMat else bitOneMat5).mul (m96Bit m)).mul (t16Bit t) := by
    have had : (bAdBit.mul G).mul bInvBit =
        (bAdBit.mul (((if a then tau5BitMat else bitOneMat5).mul (m96Bit m)).mul (t16Bit t))).mul
          bInvBit := by
      by_cases ha : a = true
      · simp only [ha, ↓reduceIte]
        have h1 : tau5AdBit.mul M =
            (bAdBit.mul (tau5BitMat.mul G)).mul bInvBit := by
          rw [← bAd_tau5_bInv]
          dsimp [M]
          calc ((bAdBit.mul tau5BitMat).mul bInvBit).mul ((bAdBit.mul G).mul bInvBit)
              = (bAdBit.mul tau5BitMat).mul ((bInvBit.mul bAdBit).mul (G.mul bInvBit)) := by
                simp only [bitMat5_mul_assoc]
            _ = (bAdBit.mul (tau5BitMat.mul G)).mul bInvBit := by
                rw [bInv_mul_bAd, bitMat5_one_mul]; simp only [bitMat5_mul_assoc]
        have hM'_a : M' = tau5AdBit.mul M := by simp [M', ha]
        rw [← hM'_a, hM'_eq_ad] at h1
        have h2 := congrArg (fun X : BitMat5 ↦ (bInvBit.mul X).mul bAdBit) h1
        have hcancel : ∀ Y : BitMat5,
            (bInvBit.mul ((bAdBit.mul Y).mul bInvBit)).mul bAdBit = Y := fun Y ↦ by
          calc (bInvBit.mul ((bAdBit.mul Y).mul bInvBit)).mul bAdBit
              = ((bInvBit.mul bAdBit).mul Y).mul (bInvBit.mul bAdBit) := by
                simp only [bitMat5_mul_assoc]
            _ = Y := by rw [bInv_mul_bAd, bitMat5_one_mul, bitMat5_mul_one]
        rw [hcancel, hcancel] at h2
        have h3 := congrArg (fun Y : BitMat5 ↦ tau5BitMat.mul Y) h2
        rw [← bitMat5_mul_assoc tau5BitMat tau5BitMat G, htau5_sq, bitMat5_one_mul,
          ← bitMat5_mul_assoc tau5BitMat (m96Bit m) (t16Bit t)] at h3
        exact congrArg (fun X : BitMat5 ↦ (bAdBit.mul X).mul bInvBit) h3.symm
      · have ha' : a = false := Bool.eq_false_iff.mpr ha
        simp only [ha', Bool.false_eq_true, ↓reduceIte, bitMat5_one_mul]
        have hM'_a : M' = M := by simp [M', ha']
        change M = _
        rw [← hM'_a]
        exact hM'_eq_ad
    have hcancel : ∀ Y : BitMat5,
        (bInvBit.mul ((bAdBit.mul Y).mul bInvBit)).mul bAdBit = Y := fun Y ↦ by
      calc (bInvBit.mul ((bAdBit.mul Y).mul bInvBit)).mul bAdBit
          = ((bInvBit.mul bAdBit).mul Y).mul (bInvBit.mul bAdBit) := by
            simp only [bitMat5_mul_assoc]
        _ = Y := by rw [bInv_mul_bAd, bitMat5_one_mul, bitMat5_mul_one]
    have had' := congrArg (fun X : BitMat5 ↦ (bInvBit.mul X).mul bAdBit) had
    rwa [hcancel, hcancel] at had'
  refine ⟨a, m, t, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
  have hbit_rhs : matrix5ToBit (((if a then tau5GL else 1) * m96GL m * t16GL t).1) =
      (((if a then tau5BitMat else bitOneMat5).mul (m96Bit m)).mul (t16Bit t)).toFun := by
    have ha_bit : matrix5ToBit (if a then tau5GL else 1).1 =
        (if a then tau5BitMat else bitOneMat5).toFun := by
      cases a <;> simp [matrix5ToBit_tau5GL, matrix5ToBit_one]
    exact matrix5ToBit_mul_bit (matrix5ToBit_mul_bit ha_bit (matrix5ToBit_m96GL m))
      (matrix5ToBit_t16GL t)
  have hmat := matrix5ToBit_injective
    (hG.trans ((congrArg BitMat5.toFun hG_eq).trans hbit_rhs.symm))
  exact congrFun (congrFun hmat i) j

end FlagStabilizer

end Papers.arxiv_2405_13230
