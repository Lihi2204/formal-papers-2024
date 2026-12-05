module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Apruzzi, Sakura Schafer-Nameki,
   Alison Warman, "Non-Invertible Symmetries in 6d from Green-Schwarz Automorphisms",
   arXiv:2411.09674 (v1), https://arxiv.org/abs/2411.09674v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Papers.arxiv_2411_09674.DefectGroupAndGS
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Triality

/-!
# $S_3$ Green-Schwarz Automorphisms, Table 1, $(\sigma, \tau)$, and 't Hooft Anomaly

Formalization of the $S_3$ Green-Schwarz automorphism group action on `checkerboardLattice 4`,
the Table 1 multiplication table, topological operations $(\sigma, \tau)$ on polarizations,
duality/triality defect closure, and the 't Hooft anomaly obstructing any $S_3$-invariant or
$\mathbb{Z}_3$-invariant Lagrangian subgroup (`arXiv:2411.09674v1`, Section 2.2, Table 1,
Eqs. (2.21), (3.13), (3.25), (3.29), (4.41), Lines 1844–1852). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09674

open Matrix TauCeti TauCeti.IntegralLattice

private lemma swap_mem_checkerboardCarrier {x : Fin 4 → ℚ} (hx : x ∈ checkerboardCarrier 4) :
    (![x 0, x 1, x 2, -x 3] : Fin 4 → ℚ) ∈ checkerboardCarrier 4 := by
  obtain ⟨hxZ, m, hm⟩ := (mem_checkerboardCarrier_iff x).1 hx
  choose z hz using hxZ
  simp only [Fin.sum_univ_four, hz] at hm
  have hm' : z 0 + z 1 + z 2 + z 3 = 2 * m := by exact_mod_cast hm
  refine mem_checkerboardCarrier_of_even_sum ![z 0, z 1, z 2, -z 3] (fun i ↦ ?_) ⟨m - z 3, by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hm'⟩
  fin_cases i <;> simp [hz]

/-- The order-2 Green-Schwarz reflection isometry $\mathrm{GS2}^{(V)}$ on `checkerboardLattice 4`,
acting by $(x_0, x_1, x_2, x_3) \mapsto (x_0, x_1, x_2, -x_3)$ (eq. (2.9)). -/
noncomputable def checkerboardSwap :
    Isometry (checkerboardLattice 4) (checkerboardLattice 4) where
  toIsometryEquiv :=
    { toLinearEquiv :=
        { toFun := fun x ↦ ![x 0, x 1, x 2, -x 3]
          invFun := fun x ↦ ![x 0, x 1, x 2, -x 3]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
      map_app' := fun x y ↦ by
        rw [checkerboardLattice_form_apply, checkerboardLattice_form_apply]
        simp [Fin.sum_univ_four] }
  map_carrier := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
      checkerboardLattice_carrier]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ swap_mem_checkerboardCarrier hy,
      fun hx ↦ ⟨![x 0, x 1, x 2, -x 3], swap_mem_checkerboardCarrier hx,
        by ext i; fin_cases i <;> simp⟩⟩

/-- Evaluation of `checkerboardSwap` in coordinates. -/
@[simp] theorem checkerboardSwap_apply (x : Fin 4 → ℚ) :
    checkerboardSwap x = ![x 0, x 1, x 2, -x 3] := by ext i; fin_cases i <;> rfl

/-- `checkerboardSwap` has order `2`. -/
@[simp] theorem checkerboardSwap_sq : checkerboardSwap ^ 2 = 1 :=
  Isometry.ext fun x ↦ by
    ext i; fin_cases i <;> simp [pow_two, Isometry.mul_apply, Isometry.one_apply]

/-- `checkerboardSwap` swaps the two fork simple roots of $D_4$ via `TauCeti.graphPermD 4`. -/
theorem checkerboardSwap_checkerboardSimpleRoot (i : Fin 4) :
    checkerboardSwap (checkerboardSimpleRoot 4 le_rfl i) =
      checkerboardSimpleRoot 4 le_rfl (TauCeti.graphPermD 4 (by decide : 2 ≤ 4) i) := by
  have h0 : TauCeti.graphPermD 4 (by decide : 2 ≤ 4) ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
    TauCeti.graphPermD_apply_of_ne_of_ne 4 (by decide : 2 ≤ 4) ⟨0, by decide⟩
      (by decide) (by decide)
  have h1 : TauCeti.graphPermD 4 (by decide : 2 ≤ 4) ⟨1, by decide⟩ = ⟨1, by decide⟩ :=
    TauCeti.graphPermD_apply_of_ne_of_ne 4 (by decide : 2 ≤ 4) ⟨1, by decide⟩
      (by decide) (by decide)
  have h2 : TauCeti.graphPermD 4 (by decide : 2 ≤ 4) ⟨2, by decide⟩ = ⟨3, by decide⟩ :=
    TauCeti.graphPermD_apply_left 4 (by decide : 2 ≤ 4)
  have h3 : TauCeti.graphPermD 4 (by decide : 2 ≤ 4) ⟨3, by decide⟩ = ⟨2, by decide⟩ :=
    TauCeti.graphPermD_apply_right 4 (by decide : 2 ≤ 4)
  fin_cases i
  · change checkerboardSwap (checkerboardSimpleRoot 4 le_rfl 0) =
      checkerboardSimpleRoot 4 le_rfl (TauCeti.graphPermD 4 (by decide : 2 ≤ 4) ⟨0, by decide⟩)
    rw [h0]; ext j; fin_cases j <;> norm_num
  · change checkerboardSwap (checkerboardSimpleRoot 4 le_rfl 1) =
      checkerboardSimpleRoot 4 le_rfl (TauCeti.graphPermD 4 (by decide : 2 ≤ 4) ⟨1, by decide⟩)
    rw [h1]; ext j; fin_cases j <;> norm_num
  · change checkerboardSwap (checkerboardSimpleRoot 4 le_rfl 2) =
      checkerboardSimpleRoot 4 le_rfl (TauCeti.graphPermD 4 (by decide : 2 ≤ 4) ⟨2, by decide⟩)
    rw [h2]; ext j; fin_cases j <;> norm_num
  · change checkerboardSwap (checkerboardSimpleRoot 4 le_rfl 3) =
      checkerboardSimpleRoot 4 le_rfl (TauCeti.graphPermD 4 (by decide : 2 ≤ 4) ⟨3, by decide⟩)
    rw [h3]; ext j; fin_cases j <;> norm_num

/-- `checkerboardSwap` fixes the vector class $V$. -/
@[simp] theorem discriminantGroupEquiv_checkerboardSwap_vectorClass :
    checkerboardSwap.discriminantGroupEquiv vectorClass = vectorClass := by
  have hvec : (Submodule.Quotient.mk ⟨checkerboardVector 4, checkerboardVector_mem_dualCarrier⟩ :
      So8DefectGroup) = vectorClass :=
    (mk_eq_checkerboardVectorClass_iff ⟨checkerboardVector 4, _⟩).2 (by simp)
  conv_lhs => rw [← hvec]
  rw [Isometry.discriminantGroupEquiv_mk]
  change Submodule.Quotient.mk (checkerboardSwap.dualCarrierEquiv ⟨checkerboardVector 4, _⟩) =
    checkerboardVectorClass 4
  rw [mk_eq_checkerboardVectorClass_iff, Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum ![0, 0, 0, -2] (fun i ↦ ?_) ⟨-1, by decide⟩
  fin_cases i <;> norm_num [Fin.ext_iff]

/-- `checkerboardSwap` maps the spinor class $S$ to the cospinor class $C$. -/
@[simp] theorem discriminantGroupEquiv_checkerboardSwap_spinorClass :
    checkerboardSwap.discriminantGroupEquiv spinorClass = cospinorClass := by
  rw [spinorClass_def, cospinorClass_def, checkerboardSpinorClass_def,
    Isometry.discriminantGroupEquiv_mk, mk_eq_checkerboardCospinorClass_iff,
    Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum 0 (fun i ↦ ?_) ⟨0, by decide⟩
  fin_cases i <;> norm_num [Fin.ext_iff]

/-- `checkerboardSwap` maps the cospinor class $C$ to the spinor class $S$. -/
@[simp] theorem discriminantGroupEquiv_checkerboardSwap_cospinorClass :
    checkerboardSwap.discriminantGroupEquiv cospinorClass = spinorClass := by
  have hcosp : (Submodule.Quotient.mk ⟨checkerboardCospinor 4,
      checkerboardCospinor_mem_dualCarrier⟩ : So8DefectGroup) = cospinorClass :=
    (mk_eq_checkerboardCospinorClass_iff ⟨checkerboardCospinor 4, _⟩).2 (by simp)
  conv_lhs => rw [← hcosp]
  rw [Isometry.discriminantGroupEquiv_mk]
  change Submodule.Quotient.mk (checkerboardSwap.dualCarrierEquiv ⟨checkerboardCospinor 4, _⟩) =
    checkerboardSpinorClass 4
  rw [mk_eq_checkerboardSpinorClass_iff, Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum 0 (fun i ↦ ?_) ⟨0, by decide⟩
  fin_cases i <;> norm_num [Fin.ext_iff]

/-- Order-2 permutation $\mathrm{GS2}^{(I)}$ of `TrialityLabel` fixing `I` (eq. (2.9)). -/
def gs2Perm : TrialityLabel → Equiv.Perm TrialityLabel
  | .S => Equiv.swap .C .V | .C => Equiv.swap .S .V | .V => Equiv.swap .S .C
/-- Order-3 cyclic permutation $\mathrm{GS3}$ ($V \to C \to S \to V$) (eq. (2.10)). -/
def gs3Perm : Equiv.Perm TrialityLabel := Equiv.swap .V .S * Equiv.swap .V .C
/-- Inverse order-3 cyclic permutation $\overline{\mathrm{GS3}}$ ($V \to S \to C \to V$)
(eq. (2.10)). -/
def gs3BarPerm : Equiv.Perm TrialityLabel := gs3Perm⁻¹

/-- Evaluation of `gs3Perm` on `TrialityLabel`. -/
@[simp] theorem gs3Perm_apply (x : TrialityLabel) :
    gs3Perm x = match x with | .V => .C | .C => .S | .S => .V := by cases x <;> rfl
/-- Evaluation of `gs2Perm` on `TrialityLabel`. -/
@[simp] theorem gs2Perm_apply (I x : TrialityLabel) :
    gs2Perm I x = match I, x with
      | .S, .C => .V | .S, .V => .C | .C, .S => .V | .C, .V => .S
      | .V, .S => .C | .V, .C => .S | _, _ => x := by cases I <;> cases x <;> rfl
/-- Evaluation of `gs3BarPerm` on `TrialityLabel`. -/
@[simp] theorem gs3BarPerm_apply (x : TrialityLabel) :
    gs3BarPerm x = match x with | .V => .S | .S => .C | .C => .V := by
  rw [gs3BarPerm, Equiv.Perm.inv_eq_iff_eq]; cases x <;> rfl

/-- Order-3 Green-Schwarz triality isometry $\mathrm{GS3}$ on `checkerboardLattice 4`. -/
noncomputable abbrev gs3 : Isometry (checkerboardLattice 4) (checkerboardLattice 4) :=
  checkerboardTriality
/-- Order-2 Green-Schwarz duality isometry $\mathrm{GS2}^{(V)}$ on `checkerboardLattice 4`. -/
noncomputable abbrev gs2V : Isometry (checkerboardLattice 4) (checkerboardLattice 4) :=
  checkerboardSwap

private inductive GsElem | id | a | a2 | b | ab | a2b deriving DecidableEq

private def gsElemOfPerm (π : Equiv.Perm TrialityLabel) : GsElem :=
  match π .V, π .S with
  | .V, .S => .id | .C, .V => .a | .S, .C => .a2
  | .V, .C => .b | .C, .S => .ab | _, _ => .a2b

private def permOfGsElem : GsElem → Equiv.Perm TrialityLabel
  | .id => 1 | .a => gs3Perm | .a2 => gs3Perm ^ 2
  | .b => gs2Perm .V | .ab => gs3Perm * gs2Perm .V | .a2b => gs3Perm ^ 2 * gs2Perm .V

@[simp] private lemma permOfGsElem_apply (e : GsElem) (x : TrialityLabel) :
    permOfGsElem e x = match e, x with
      | .id, x => x
      | .a, .V => .C | .a, .C => .S | .a, .S => .V
      | .a2, .V => .S | .a2, .S => .C | .a2, .C => .V
      | .b, .S => .C | .b, .C => .S | .b, .V => .V
      | .ab, .S => .S | .ab, .V => .C | .ab, .C => .V
      | .a2b, .C => .C | .a2b, .S => .V | .a2b, .V => .S := by
  cases e <;> cases x <;> simp [permOfGsElem, Equiv.Perm.mul_apply, pow_two]

private def mulGsElem : GsElem → GsElem → GsElem
  | .id, y => y | x, .id => x
  | .a, .a => .a2 | .a, .a2 => .id | .a, .b => .ab | .a, .ab => .a2b | .a, .a2b => .b
  | .a2, .a => .id | .a2, .a2 => .a | .a2, .b => .a2b | .a2, .ab => .b | .a2, .a2b => .ab
  | .b, .a => .a2b | .b, .a2 => .ab | .b, .b => .id | .b, .ab => .a2 | .b, .a2b => .a
  | .ab, .a => .b | .ab, .a2 => .a2b | .ab, .b => .a | .ab, .ab => .id | .ab, .a2b => .a2
  | .a2b, .a => .ab | .a2b, .a2 => .b | .a2b, .b => .a2 | .a2b, .ab => .a | .a2b, .a2b => .id

private noncomputable def isoOfGsElem :
    GsElem → Isometry (checkerboardLattice 4) (checkerboardLattice 4)
  | .id => 1 | .a => gs3 | .a2 => gs3 ^ 2 | .b => gs2V | .ab => gs3 * gs2V | .a2b => gs3 ^ 2 * gs2V

private lemma permOfGsElem_gsElemOfPerm (π : Equiv.Perm TrialityLabel) :
    permOfGsElem (gsElemOfPerm π) = π := by
  have hinj := π.injective
  ext x
  cases hV : π .V <;> cases hS : π .S <;> cases hC : π .C <;> cases x <;>
    first
    | exact absurd (hinj (hV.trans hS.symm)) (by decide)
    | exact absurd (hinj (hV.trans hC.symm)) (by decide)
    | exact absurd (hinj (hS.trans hC.symm)) (by decide)
    | simp [gsElemOfPerm, permOfGsElem_apply, hV, hS, hC]

private lemma gsElemOfPerm_mul (x y : GsElem) :
    gsElemOfPerm (permOfGsElem x * permOfGsElem y) = mulGsElem x y := by
  cases x <;> cases y <;> simp [gsElemOfPerm, mulGsElem]

private lemma gs2V_mul_gs3_eq : gs2V * gs3 = gs3 ^ 2 * gs2V :=
  Isometry.ext fun x ↦ by
    ext i; fin_cases i <;>
      simp [pow_two, Isometry.mul_apply, checkerboardTriality_apply, checkerboardSwap_apply] <;>
      ring

private lemma gs2V_mul_gs3_sq_eq : gs2V * gs3 ^ 2 = gs3 * gs2V := by
  calc gs2V * gs3 ^ 2 = (gs2V * gs3) * gs3 := by rw [pow_two, mul_assoc]
    _ = (gs3 ^ 2 * gs2V) * gs3 := by rw [gs2V_mul_gs3_eq]
    _ = gs3 ^ 2 * (gs2V * gs3) := by rw [mul_assoc]
    _ = gs3 ^ 2 * (gs3 ^ 2 * gs2V) := by rw [gs2V_mul_gs3_eq]
    _ = (gs3 ^ 3 * gs3) * gs2V := by
      rw [← mul_assoc, show gs3 ^ 2 * gs3 ^ 2 = gs3 ^ 3 * gs3 by group]
    _ = gs3 * gs2V := by rw [checkerboardTriality_pow_three, one_mul]

private lemma isoOfGsElem_mul (x y : GsElem) :
    isoOfGsElem (mulGsElem x y) = isoOfGsElem x * isoOfGsElem y := by
  have h3 : gs3 ^ 3 = 1 := checkerboardTriality_pow_three
  have h3' : gs3 * gs3 ^ 2 = 1 := by rw [← pow_succ', h3]
  have h3'' : gs3 ^ 2 * gs3 = 1 := by rw [← pow_succ, h3]
  have h2 : gs2V * gs2V = 1 := by rw [← pow_two]; exact checkerboardSwap_sq
  have ha : gs3 ^ 2 * gs3 ^ 2 = gs3 := by
    calc gs3 ^ 2 * gs3 ^ 2 = (gs3 ^ 2 * gs3) * gs3 := by rw [pow_two gs3, ← mul_assoc _ gs3 gs3]
      _ = gs3 := by rw [h3'', one_mul]
  have hgs3sq : gs3 * gs3 = gs3 ^ 2 := (pow_two gs3).symm
  cases x <;> cases y <;> dsimp only [mulGsElem, isoOfGsElem]
  all_goals try exact (one_mul _).symm
  all_goals try exact (mul_one _).symm
  all_goals (
    try simp only [mul_assoc]
    try rw [gs2V_mul_gs3_eq]
    try rw [gs2V_mul_gs3_sq_eq]
    try simp only [← mul_assoc]
    try rw [gs2V_mul_gs3_eq]
    try rw [gs2V_mul_gs3_sq_eq]
    try rw [hgs3sq]
    try rw [h3', one_mul]
    try rw [h3'', one_mul]
    try rw [ha]
    try (rw [mul_assoc, h2, mul_one])
    try exact h2.symm)
  · exact h3'.symm
  · exact h3''.symm
  · calc (1 : Isometry (checkerboardLattice 4) (checkerboardLattice 4))
        = (gs3 * gs3 ^ 2) * (gs2V * gs2V) := by rw [h3', h2, mul_one]
      _ = gs3 * ((gs3 ^ 2 * gs2V) * gs2V) := by simp only [mul_assoc]
      _ = gs3 * ((gs2V * gs3) * gs2V) := by rw [← gs2V_mul_gs3_eq]
      _ = gs3 * gs2V * gs3 * gs2V := by simp only [mul_assoc]
  · calc gs3 ^ 2 = (gs3 * gs3) * (gs2V * gs2V) := by rw [hgs3sq, h2, mul_one]
      _ = gs3 * ((gs3 * gs2V) * gs2V) := by simp only [mul_assoc]
      _ = gs3 * ((gs2V * gs3 ^ 2) * gs2V) := by rw [← gs2V_mul_gs3_sq_eq]
      _ = gs3 * gs2V * gs3 ^ 2 * gs2V := by simp only [mul_assoc]
  · calc gs3 = (gs3 ^ 2 * gs3 ^ 2) * (gs2V * gs2V) := by rw [ha, h2, mul_one]
      _ = gs3 ^ 2 * ((gs3 ^ 2 * gs2V) * gs2V) := by simp only [mul_assoc]
      _ = gs3 ^ 2 * ((gs2V * gs3) * gs2V) := by rw [← gs2V_mul_gs3_eq]
      _ = gs3 ^ 2 * gs2V * gs3 * gs2V := by simp only [mul_assoc]
  · calc (1 : Isometry (checkerboardLattice 4) (checkerboardLattice 4))
        = (gs3 ^ 2 * gs3) * (gs2V * gs2V) := by rw [h3'', h2, mul_one]
      _ = gs3 ^ 2 * ((gs3 * gs2V) * gs2V) := by simp only [mul_assoc]
      _ = gs3 ^ 2 * ((gs2V * gs3 ^ 2) * gs2V) := by rw [← gs2V_mul_gs3_sq_eq]
      _ = gs3 ^ 2 * gs2V * gs3 ^ 2 * gs2V := by simp only [mul_assoc]

/-- Group homomorphism embedding $S_3 = \mathrm{Perm}(\{S, C, V\})$ into the self-isometry
group of `checkerboardLattice 4`. -/
@[no_expose] noncomputable def gsIsometry :
    Equiv.Perm TrialityLabel →* Isometry (checkerboardLattice 4) (checkerboardLattice 4) where
  toFun π := match π .V, π .S with
    | .V, .S => 1 | .C, .V => gs3 | .S, .C => gs3 ^ 2
    | .V, .C => gs2V | .C, .S => gs3 * gs2V | _, _ => gs3 ^ 2 * gs2V
  map_one' := rfl
  map_mul' π₁ π₂ := by
    have hmatch (π : Equiv.Perm TrialityLabel) :
        (match π .V, π .S with
          | .V, .S => (1 : Isometry (checkerboardLattice 4) (checkerboardLattice 4))
          | .C, .V => gs3 | .S, .C => gs3 ^ 2 | .V, .C => gs2V
          | .C, .S => gs3 * gs2V | _, _ => gs3 ^ 2 * gs2V) = isoOfGsElem (gsElemOfPerm π) := by
      have hinj := π.injective
      cases hV : π .V <;> cases hS : π .S <;>
        first
        | exact absurd (hinj (hV.trans hS.symm)) (by decide)
        | simp [gsElemOfPerm, isoOfGsElem, hV, hS]
    rw [hmatch, hmatch, hmatch]
    conv_lhs => rw [← permOfGsElem_gsElemOfPerm π₁, ← permOfGsElem_gsElemOfPerm π₂,
      gsElemOfPerm_mul, isoOfGsElem_mul]

/-- `gsIsometry` sends `gs3Perm` to `gs3 = checkerboardTriality`. -/
@[simp] theorem gsIsometry_gs3Perm : gsIsometry gs3Perm = gs3 := by
  have h1 : gs3Perm .V = .C := by simp
  have h2 : gs3Perm .S = .V := by simp
  change (match gs3Perm .V, gs3Perm .S with
    | .V, .S => (1 : Isometry (checkerboardLattice 4) (checkerboardLattice 4))
    | .C, .V => gs3 | .S, .C => gs3 ^ 2 | .V, .C => gs2V
    | .C, .S => gs3 * gs2V | _, _ => gs3 ^ 2 * gs2V) = gs3
  rw [h1, h2]

/-- `gsIsometry` sends `gs2Perm .V` to `gs2V = checkerboardSwap`. -/
@[simp] theorem gsIsometry_gs2V : gsIsometry (gs2Perm .V) = gs2V := by
  have h1 : gs2Perm .V .V = .V := by simp
  have h2 : gs2Perm .V .S = .C := by simp
  change (match gs2Perm .V .V, gs2Perm .V .S with
    | .V, .S => (1 : Isometry (checkerboardLattice 4) (checkerboardLattice 4))
    | .C, .V => gs3 | .S, .C => gs3 ^ 2 | .V, .C => gs2V
    | .C, .S => gs3 * gs2V | _, _ => gs3 ^ 2 * gs2V) = gs2V
  rw [h1, h2]

/-- Order-2 Green-Schwarz duality isometry $\mathrm{GS2}^{(I)}$ on `checkerboardLattice 4`. -/
noncomputable def gs2 (I : TrialityLabel) :
    Isometry (checkerboardLattice 4) (checkerboardLattice 4) :=
  gsIsometry (gs2Perm I)
/-- Defining equation of `gs2`. -/
theorem gs2_def (I : TrialityLabel) : gs2 I = gsIsometry (gs2Perm I) := rfl
/-- Inverse order-3 Green-Schwarz triality isometry $\overline{\mathrm{GS3}}$ on
`checkerboardLattice 4`. -/
noncomputable def gs3Bar :
    Isometry (checkerboardLattice 4) (checkerboardLattice 4) :=
  gsIsometry gs3BarPerm
/-- Defining equation of `gs3Bar`. -/
theorem gs3Bar_def : gs3Bar = gsIsometry gs3BarPerm := rfl

/-- Action of `gsIsometry π` on `So8DefectGroup` permutes `defectClass I` by `π`
(eq. (2.9)–(2.10)). -/
@[simp] theorem gsIsometry_discriminantGroupEquiv_defectClass
    (π : Equiv.Perm TrialityLabel) (I : TrialityLabel) :
    (gsIsometry π).discriminantGroupEquiv (defectClass I) = defectClass (π I) := by
  have h3S : gs3.discriminantGroupEquiv spinorClass = vectorClass :=
    discriminantGroupEquiv_checkerboardTriality_checkerboardSpinorClass
  have h3C : gs3.discriminantGroupEquiv cospinorClass = spinorClass :=
    discriminantGroupEquiv_checkerboardTriality_checkerboardCospinorClass
  have h3V : gs3.discriminantGroupEquiv vectorClass = cospinorClass :=
    discriminantGroupEquiv_checkerboardTriality_checkerboardVectorClass
  have h3 : ∀ J, gs3.discriminantGroupEquiv (defectClass J) = defectClass (gs3Perm J) := by
    intro J; cases J <;> simp [defectClass_S, defectClass_C, defectClass_V, h3S, h3C, h3V]
  have h2 : ∀ J, gs2V.discriminantGroupEquiv (defectClass J) = defectClass (gs2Perm .V J) := by
    intro J; cases J <;> simp [defectClass_S, defectClass_C, defectClass_V]
  have hmatch (σ : Equiv.Perm TrialityLabel) :
      gsIsometry σ = isoOfGsElem (gsElemOfPerm σ) := by
    change (match σ .V, σ .S with
      | .V, .S => (1 : Isometry (checkerboardLattice 4) (checkerboardLattice 4))
      | .C, .V => gs3 | .S, .C => gs3 ^ 2 | .V, .C => gs2V
      | .C, .S => gs3 * gs2V | _, _ => gs3 ^ 2 * gs2V) = _
    have hinj := σ.injective
    cases hV : σ .V <;> cases hS : σ .S <;>
      first
      | exact absurd (hinj (hV.trans hS.symm)) (by decide)
      | simp [gsElemOfPerm, isoOfGsElem, hV, hS]
  have hmul : ∀ (g h : Isometry (checkerboardLattice 4) (checkerboardLattice 4))
      (x : So8DefectGroup),
      (g * h).discriminantGroupEquiv x = g.discriminantGroupEquiv (h.discriminantGroupEquiv x) := by
    intro g h x
    rw [Isometry.mul_def, Isometry.discriminantGroupEquiv_trans, LinearEquiv.trans_apply]
  have hpow : ∀ J, (gs3 ^ 2).discriminantGroupEquiv (defectClass J) =
      gs3.discriminantGroupEquiv (gs3.discriminantGroupEquiv (defectClass J)) := by
    intro J; rw [pow_two, hmul]
  rw [hmatch]
  conv_rhs => rw [← permOfGsElem_gsElemOfPerm π]
  cases h : gsElemOfPerm π <;> cases I <;>
    simp [isoOfGsElem, hmul, hpow, h3, h2, Isometry.one_def, Isometry.discriminantGroupEquiv_refl]

/-- `gsIsometry` is injective: faithful $S_3$ action on `checkerboardLattice 4`. -/
theorem gsIsometry_injective : Function.Injective gsIsometry := by
  intro π₁ π₂ h; ext I; apply defectClass_injective
  rw [← gsIsometry_discriminantGroupEquiv_defectClass π₁ I,
    ← gsIsometry_discriminantGroupEquiv_defectClass π₂ I, h]

/-- The induced $S_3$ action on `So8DefectGroup` is faithful. -/
theorem gsIsometry_discriminant_injective :
    Function.Injective (fun π : Equiv.Perm TrialityLabel ↦
      (gsIsometry π).discriminantGroupEquiv) := by
  intro π₁ π₂ h; ext I; apply defectClass_injective
  simpa using LinearEquiv.congr_fun h (defectClass I)

/-- Presentation relations $a^3 = 1$, $b^2 = 1$, $b a^2 = a b$ for $a = \mathrm{GS3}$ and
$b = \mathrm{GS2}^{(V)}$ (eq. (2.11)–(2.15)). -/
theorem gs_presentation_relations :
    gs3 ^ 3 = 1 ∧ gs2V ^ 2 = 1 ∧ gs2V * gs3 ^ 2 = gs3 * gs2V := by
  refine ⟨checkerboardTriality_pow_three, checkerboardSwap_sq, ?_⟩
  rw [← gsIsometry_gs3Perm, ← gsIsometry_gs2V, ← map_pow, ← map_mul, ← map_mul]
  congr 1; ext x; cases x <;> simp [Equiv.Perm.mul_apply, pow_two]

/-- Table 1 (`tab:GS_S3_mult1`): all 25 fusion/composition laws for the $S_3$ Green-Schwarz
interfaces (`X.trans Y = Y * X`). -/
theorem gs_table1_multiplication :
    (gs2 .S * gs2 .S = 1 ∧ gs2V * gs2 .S = gs3Bar ∧ gs2 .C * gs2 .S = gs3 ∧
      gs3 * gs2 .S = gs2 .C ∧ gs3Bar * gs2 .S = gs2V) ∧
    (gs2 .S * gs2V = gs3 ∧ gs2V * gs2V = 1 ∧ gs2 .C * gs2V = gs3Bar ∧
      gs3 * gs2V = gs2 .S ∧ gs3Bar * gs2V = gs2 .C) ∧
    (gs2 .S * gs2 .C = gs3Bar ∧ gs2V * gs2 .C = gs3 ∧ gs2 .C * gs2 .C = 1 ∧
      gs3 * gs2 .C = gs2V ∧ gs3Bar * gs2 .C = gs2 .S) ∧
    (gs2 .S * gs3 = gs2V ∧ gs2V * gs3 = gs2 .C ∧ gs2 .C * gs3 = gs2 .S ∧
      gs3 * gs3 = gs3Bar ∧ gs3Bar * gs3 = 1) ∧
    (gs2 .S * gs3Bar = gs2 .C ∧ gs2V * gs3Bar = gs2 .S ∧ gs2 .C * gs3Bar = gs2V ∧
      gs3 * gs3Bar = 1 ∧ gs3Bar * gs3Bar = gs3) := by
  dsimp only [gs2, gs3Bar]
  rw [← gsIsometry_gs3Perm, ← gsIsometry_gs2V]
  simp only [← map_mul]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals solve
    | (rw [gs3BarPerm, mul_inv_cancel, map_one])
    | (rw [gs3BarPerm, inv_mul_cancel, map_one])
    | (rw [← map_one gsIsometry]; congr 1; ext x; cases x <;> simp [Equiv.Perm.mul_apply])
    | (congr 1; ext x; cases x <;> simp [Equiv.Perm.mul_apply])

/-- The unique third label $K \neq J, I$ in $\{S, C, V\}$ for distinct $J \neq I$. -/
def thirdLabel : TrialityLabel → TrialityLabel → TrialityLabel
  | .S, .C | .C, .S => .V | .S, .V | .V, .S => .C | .C, .V | .V, .C => .S
  | .S, .S => .C | .C, .C => .V | .V, .V => .S

/-- For distinct $J \neq I$, `thirdLabel J I` differs from $J$. -/
theorem thirdLabel_ne_left {J I : TrialityLabel} (h : J ≠ I) : thirdLabel J I ≠ J := by
  cases J <;> cases I <;> solve | exact absurd rfl h | decide

/-- Gauging operation $\sigma : (L_J, \overline{L}_I) \mapsto (L_I, \overline{L}_J)$
(eq. (2.21)). -/
def sigmaOp (p : PolarizationPair) : PolarizationPair :=
  ⟨p.magnetic, p.electric, p.ne.symm⟩
/-- Electric label of `sigmaOp p`. -/
@[simp] theorem sigmaOp_electric (p : PolarizationPair) :
    (sigmaOp p).electric = p.magnetic := rfl
/-- Magnetic label of `sigmaOp p`. -/
@[simp] theorem sigmaOp_magnetic (p : PolarizationPair) :
    (sigmaOp p).magnetic = p.electric := rfl
/-- Defining equation of `sigmaOp`. -/
theorem sigmaOp_def (p : PolarizationPair) :
    sigmaOp p = ⟨p.magnetic, p.electric, p.ne.symm⟩ := rfl
/-- SPT stacking operation $\tau : (L_J, \overline{L}_I) \mapsto (L_J, \overline{L}_K)$ with
$K \neq J, I$ (eq. (2.21)). -/
def tauOp (p : PolarizationPair) : PolarizationPair :=
  ⟨p.electric, thirdLabel p.electric p.magnetic, (thirdLabel_ne_left p.ne).symm⟩
/-- Electric label of `tauOp p`. -/
@[simp] theorem tauOp_electric (p : PolarizationPair) :
    (tauOp p).electric = p.electric := rfl
/-- Magnetic label of `tauOp p`. -/
@[simp] theorem tauOp_magnetic (p : PolarizationPair) :
    (tauOp p).magnetic = thirdLabel p.electric p.magnetic := rfl
/-- Defining equation of `tauOp`. -/
theorem tauOp_def (p : PolarizationPair) :
    tauOp p = ⟨p.electric, thirdLabel p.electric p.magnetic, (thirdLabel_ne_left p.ne).symm⟩ := rfl
/-- $\sigma^2 = \mathrm{id}$ on polarization pairs (eq. (3.8)). -/
@[simp] theorem sigmaOp_sigmaOp (p : PolarizationPair) : sigmaOp (sigmaOp p) = p := rfl
/-- $\tau^2 = \mathrm{id}$ on polarization pairs. -/
@[simp] theorem tauOp_tauOp (p : PolarizationPair) : tauOp (tauOp p) = p := by
  obtain ⟨J, I, hne⟩ := p; cases J <;> cases I <;> solve | exact absurd rfl hne | rfl
/-- $(\tau \circ \sigma)^3 = \mathrm{id}$ on polarization pairs (eq. (3.40)). -/
theorem tauOp_sigmaOp_pow_three (p : PolarizationPair) : (tauOp ∘ sigmaOp)^[3] p = p := by
  obtain ⟨J, I, hne⟩ := p; cases J <;> cases I <;> solve | exact absurd rfl hne | rfl
/-- $(\sigma \circ \tau)^3 = \mathrm{id}$ on polarization pairs (eq. (3.40)). -/
theorem sigmaOp_tauOp_pow_three (p : PolarizationPair) : (sigmaOp ∘ tauOp)^[3] p = p := by
  obtain ⟨J, I, hne⟩ := p; cases J <;> cases I <;> solve | exact absurd rfl hne | rfl

/-- Left action of $S_3 = \mathrm{Perm}(\{S, C, V\})$ on `PolarizationPair`. -/
instance : MulAction (Equiv.Perm TrialityLabel) PolarizationPair where
  smul π p := ⟨π p.electric, π p.magnetic, π.injective.ne p.ne⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Electric label of `π • p` is `π p.electric`. -/
@[simp] theorem perm_smul_polarizationPair_electric (π : Equiv.Perm TrialityLabel)
    (p : PolarizationPair) : (π • p).electric = π p.electric := rfl
/-- Magnetic label of `π • p` is `π p.magnetic`. -/
@[simp] theorem perm_smul_polarizationPair_magnetic (π : Equiv.Perm TrialityLabel)
    (p : PolarizationPair) : (π • p).magnetic = π p.magnetic := rfl

/-- The $S_3$ action on `PolarizationPair` is faithful. -/
theorem gsIsometry_pair_injective :
    Function.Injective (fun (π : Equiv.Perm TrialityLabel) (p : PolarizationPair) ↦ π • p) := by
  intro π₁ π₂ h; ext I; cases I
  · exact congrArg PolarizationPair.electric (congrFun h ss8Plus)
  · exact congrArg PolarizationPair.electric (congrFun h sc8Plus)
  · exact congrArg PolarizationPair.electric (congrFun h so8Plus)

/-- Web compatibility (`fig:GS2_GS3`): every $S_3$ GS automorphism commutes with $\sigma$ and
$\tau$. -/
theorem gs_comm_sigmaOp_and_tauOp (π : Equiv.Perm TrialityLabel) (p : PolarizationPair) :
    π • sigmaOp p = sigmaOp (π • p) ∧ π • tauOp p = tauOp (π • p) := by
  obtain ⟨J, I, hne⟩ := p
  rw [← permOfGsElem_gsElemOfPerm π]
  cases gsElemOfPerm π <;> cases J <;> cases I <;> solve
    | exact absurd rfl hne
    | simp [PolarizationPair.ext_iff, sigmaOp, tauOp, thirdLabel]

/-- Duality defect closure: $\mathrm{GS2}^{(K)}(\sigma(L_J, \overline{L}_I)) = (L_J,
\overline{L}_I)$ where $K \neq J, I$ (eq. (3.13)). -/
theorem duality_defect_closure (p : PolarizationPair) :
    gs2Perm (thirdLabel p.electric p.magnetic) • sigmaOp p = p := by
  obtain ⟨J, I, hne⟩ := p; cases J <;> cases I <;> solve
    | exact absurd rfl hne | simp [PolarizationPair.ext_iff, sigmaOp, thirdLabel]

/-- Triality defect closure: one of $\{\mathrm{GS3}, \overline{\mathrm{GS3}}\}$ maps
$\sigma(\tau(p))$ back to $p$ and the other maps $\tau(\sigma(p))$ back to $p$
(eq. (3.25), (3.29)). -/
theorem triality_defect_closure (p : PolarizationPair) :
    (gs3Perm • sigmaOp (tauOp p) = p ∧ gs3BarPerm • tauOp (sigmaOp p) = p) ∨
      (gs3BarPerm • sigmaOp (tauOp p) = p ∧ gs3Perm • tauOp (sigmaOp p) = p) := by
  obtain ⟨J, I, hne⟩ := p; cases J <;> cases I <;> solve
    | exact absurd rfl hne
    | (left; simp [PolarizationPair.ext_iff, sigmaOp, tauOp, thirdLabel])
    | (right; simp [PolarizationPair.ext_iff, sigmaOp, tauOp, thirdLabel])

private noncomputable def actSubgroup
    (g : Isometry (checkerboardLattice 4) (checkerboardLattice 4))
    (H : AddSubgroup So8DefectGroup) : AddSubgroup So8DefectGroup :=
  H.map g.discriminantGroupEquiv.toAddEquiv.toAddMonoidHom

private lemma actSubgroup_one (H : AddSubgroup So8DefectGroup) : actSubgroup 1 H = H := by
  rw [actSubgroup, Isometry.one_def, Isometry.discriminantGroupEquiv_refl]
  exact AddSubgroup.map_id H

private lemma actSubgroup_mul (g h : Isometry (checkerboardLattice 4) (checkerboardLattice 4))
    (H : AddSubgroup So8DefectGroup) :
    actSubgroup (g * h) H = actSubgroup g (actSubgroup h H) := by
  ext x; simp [actSubgroup, Isometry.mul_def, Isometry.discriminantGroupEquiv_trans,
    AddSubgroup.mem_map]

/-- First 't Hooft anomaly obstruction (lines 1844–1852): no `lagrangianSubgroup I` is fixed
by `gs3`. -/
theorem gs3_not_fixed_lagrangianSubgroup (I : TrialityLabel) :
    (lagrangianSubgroup I).map gs3.discriminantGroupEquiv.toAddEquiv ≠
      lagrangianSubgroup I := by
  intro h
  have hmap : (lagrangianSubgroup I).map gs3.discriminantGroupEquiv.toAddEquiv =
      lagrangianSubgroup (gs3Perm I) := by
    rw [lagrangianSubgroup_def, AddMonoidHom.map_zmultiples, ← gsIsometry_gs3Perm]
    congr 1; exact gsIsometry_discriminantGroupEquiv_defectClass gs3Perm I
  have heq : gs3Perm I = I := lagrangianSubgroup_injective (hmap.symm.trans h)
  cases I <;> exact absurd heq (by decide)

/-- No order-2 subgroup of `So8DefectGroup` is fixed by `gs3`. -/
theorem no_order_two_subgroup_fixed_by_gs3 :
    ¬ ∃ H : AddSubgroup So8DefectGroup,
      Nat.card H = 2 ∧ H.map gs3.discriminantGroupEquiv.toAddEquiv = H := by
  rintro ⟨H, hcard, hfix⟩
  obtain ⟨I, rfl, -⟩ := eq_lagrangianSubgroup_of_natCard_eq_two hcard
  exact gs3_not_fixed_lagrangianSubgroup I hfix

private lemma natCard_eq_two_of_isLagrangian {H : AddSubgroup So8DefectGroup}
    (hL : so8DefectQuadModule.toFiniteBilinearModule.IsLagrangian H) :
    Nat.card H = 2 := by
  have hL' := (so8DefectQuadModule.toFiniteBilinearModule.isLagrangian_def H).mp hL
  have hdvd : Nat.card H ∣ 4 := by
    have h := AddSubgroup.card_dvd_of_le (le_top : H ≤ ⊤)
    rwa [AddSubgroup.card_top, natCard_discriminantGroup_checkerboardLattice 4] at h
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hle : Nat.card H ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : Nat.card H
  · exfalso
    obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.mp h
    have hbot : H = ⊥ := eq_bot_iff.mpr fun x hx ↦
      Subtype.ext_iff.mp (@Subsingleton.elim H hsub ⟨x, hx⟩ 0)
    have hcomp : so8DefectQuadModule.toFiniteBilinearModule.orthogonalComplement H = ⊤ := by
      rw [hbot]; exact FiniteBilinearModule.orthogonalComplement_bot _
    have htop : (⊥ : AddSubgroup So8DefectGroup) = ⊤ := hbot.symm.trans (hL'.trans hcomp)
    have h14 : Nat.card So8DefectGroup = 1 := by
      rw [← AddSubgroup.card_top, ← htop, AddSubgroup.card_bot]
    rw [natCard_discriminantGroup_checkerboardLattice 4] at h14; omega
  · rfl
  · omega
  · exfalso
    have htop : H = ⊤ := AddSubgroup.eq_top_of_card_eq H
      (h.trans (natCard_discriminantGroup_checkerboardLattice 4).symm)
    have hcomp : so8DefectQuadModule.toFiniteBilinearModule.orthogonalComplement H = ⊥ := by
      rw [htop]; exact FiniteBilinearModule.IsNondegenerate.orthogonalComplement_top_eq_bot _
        (isNondegenerate_discriminantQuadraticModule _ _)
    have hbot : (⊤ : AddSubgroup So8DefectGroup) = ⊥ := htop.symm.trans (hL'.trans hcomp)
    have h41 : Nat.card So8DefectGroup = 1 := by
      rw [← AddSubgroup.card_top, hbot, AddSubgroup.card_bot]
    rw [natCard_discriminantGroup_checkerboardLattice 4] at h41; omega

/-- No bilinear Lagrangian subgroup of `So8DefectGroup` is fixed by `gs3` (lines 1844–1852). -/
theorem no_lagrangian_subgroup_fixed_by_gs3 :
    ¬ ∃ H : AddSubgroup So8DefectGroup,
      so8DefectQuadModule.toFiniteBilinearModule.IsLagrangian H ∧
        H.map gs3.discriminantGroupEquiv.toAddEquiv = H := by
  rintro ⟨H, hL, hfix⟩
  exact no_order_two_subgroup_fixed_by_gs3 ⟨H, natCard_eq_two_of_isLagrangian hL, hfix⟩

/-- No bilinear Lagrangian subgroup of `So8DefectGroup` is fixed by $\mathbb{Z}_3 =
\langle \mathrm{GS3} \rangle$. -/
theorem no_lagrangian_subgroup_fixed_by_z3 :
    ¬ ∃ H : AddSubgroup So8DefectGroup,
      so8DefectQuadModule.toFiniteBilinearModule.IsLagrangian H ∧
        ∀ g ∈ Subgroup.zpowers gs3, H.map g.discriminantGroupEquiv.toAddEquiv = H := by
  rintro ⟨H, hL, hfix⟩
  exact no_lagrangian_subgroup_fixed_by_gs3 ⟨H, hL, hfix gs3 (Subgroup.mem_zpowers gs3)⟩

/-- No bilinear Lagrangian subgroup of `So8DefectGroup` is fixed by the $S_3$ GS action. -/
theorem no_lagrangian_subgroup_fixed_by_s3 :
    ¬ ∃ H : AddSubgroup So8DefectGroup,
      so8DefectQuadModule.toFiniteBilinearModule.IsLagrangian H ∧
        ∀ π : Equiv.Perm TrialityLabel,
          H.map (gsIsometry π).discriminantGroupEquiv.toAddEquiv = H := by
  rintro ⟨H, hL, hfix⟩
  have hfix3 := hfix gs3Perm
  rw [gsIsometry_gs3Perm] at hfix3
  exact no_lagrangian_subgroup_fixed_by_gs3 ⟨H, hL, hfix3⟩

/-- By contrast, $\langle \mathrm{GS2}^{(I)} \rangle$ fixes `lagrangianSubgroup I` for each $I$. -/
theorem zpowers_gs2_fixes_lagrangianSubgroup (I : TrialityLabel) :
    ∀ g ∈ Subgroup.zpowers (gs2 I),
      (lagrangianSubgroup I).map g.discriminantGroupEquiv.toAddEquiv = lagrangianSubgroup I := by
  have hgen : actSubgroup (gs2 I) (lagrangianSubgroup I) = lagrangianSubgroup I := by
    rw [actSubgroup, lagrangianSubgroup_def, AddMonoidHom.map_zmultiples, gs2]
    have hfix : gs2Perm I I = I := by cases I <;> decide
    congr 1; simp [hfix]
  have hinv : actSubgroup (gs2 I)⁻¹ (lagrangianSubgroup I) = lagrangianSubgroup I := calc
    actSubgroup (gs2 I)⁻¹ (lagrangianSubgroup I)
      = actSubgroup (gs2 I)⁻¹ (actSubgroup (gs2 I) (lagrangianSubgroup I)) := by rw [hgen]
    _ = actSubgroup ((gs2 I)⁻¹ * gs2 I) (lagrangianSubgroup I) := (actSubgroup_mul _ _ _).symm
    _ = lagrangianSubgroup I := by rw [inv_mul_cancel, actSubgroup_one]
  rintro g ⟨k, rfl⟩
  change actSubgroup (gs2 I ^ k) (lagrangianSubgroup I) = lagrangianSubgroup I
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, actSubgroup_one]
  | succ n ih => rw [_root_.zpow_add, _root_.zpow_one, actSubgroup_mul, hgen, ih]
  | pred n ih =>
    rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, actSubgroup_mul, hinv, ih]

/-- Every polarization pair $p = (L_J, \overline{L}_I)$ has trivial stabilizer under $S_3$
(eq. (4.41)). -/
theorem stabilizer_polarizationPair_eq_bot (p : PolarizationPair) :
    MulAction.stabilizer (Equiv.Perm TrialityLabel) p = ⊥ := by
  rw [eq_bot_iff]; intro π hπ; rw [MulAction.mem_stabilizer_iff] at hπ
  have he : π p.electric = p.electric := congrArg PolarizationPair.electric hπ
  have hm : π p.magnetic = p.magnetic := congrArg PolarizationPair.magnetic hπ
  obtain ⟨e, heq⟩ : ∃ e, gsElemOfPerm π = e := ⟨_, rfl⟩
  have hπe : π = permOfGsElem e := (permOfGsElem_gsElemOfPerm π).symm.trans (congrArg _ heq)
  rw [hπe] at he hm ⊢
  obtain ⟨J, I, hne⟩ := p
  cases e <;> cases J <;> cases I <;> solve
    | exact absurd rfl hne | rfl | (simp at he hm)

/-- Every polarization pair has stabilizer cardinality $|\mathrm{Stab}(p)| = 1$ (eq. (4.41)). -/
theorem natCard_stabilizer_polarizationPair (p : PolarizationPair) :
    Nat.card (MulAction.stabilizer (Equiv.Perm TrialityLabel) p) = 1 := by
  rw [stabilizer_polarizationPair_eq_bot p, Subgroup.card_bot]

/-- The $S_3$ action on `PolarizationPair` is transitive (eq. (4.41)). -/
instance : MulAction.IsPretransitive (Equiv.Perm TrialityLabel) PolarizationPair where
  exists_smul_eq p q := by
    obtain ⟨J₁, I₁, hne₁⟩ := p; obtain ⟨J₂, I₂, hne₂⟩ := q
    cases J₁ <;> cases I₁ <;> cases J₂ <;> cases I₂ <;> solve
      | exact absurd rfl hne₁ | exact absurd rfl hne₂
      | exact ⟨1, rfl⟩ | exact ⟨gs3Perm, rfl⟩ | exact ⟨gs3BarPerm, rfl⟩
      | exact ⟨gs2Perm .V, rfl⟩ | exact ⟨gs2Perm .S, rfl⟩ | exact ⟨gs2Perm .C, rfl⟩

/-- The $S_3$ orbit of any polarization pair spans all of `PolarizationPair` (eq. (4.41)). -/
theorem orbit_polarizationPair_eq_top (p : PolarizationPair) :
    MulAction.orbit (Equiv.Perm TrialityLabel) p = ⊤ :=
  MulAction.orbit_eq_univ (Equiv.Perm TrialityLabel) p

/-- The $S_3$ orbit of any polarization pair has size `6` (eq. (4.41)). -/
theorem natCard_orbit_polarizationPair (p : PolarizationPair) :
    Nat.card (MulAction.orbit (Equiv.Perm TrialityLabel) p) = 6 := by
  rw [orbit_polarizationPair_eq_top p]
  change Nat.card (Set.univ : Set PolarizationPair) = 6
  rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, card_polarizationPair]

end Papers.arxiv_2411_09674
