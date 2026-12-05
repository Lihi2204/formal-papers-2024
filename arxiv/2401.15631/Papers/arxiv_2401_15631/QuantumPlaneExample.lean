module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Chacón, María Camila Ramírez,
   Armando Reyes, "Maps between schematic semi-graded rings", arXiv:2401.15631,
   https://arxiv.org/abs/2401.15631. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2401_15631.BasePolyGrading
public import Papers.arxiv_2401_15631.ClosedImmersion
public import Papers.arxiv_2401_15631.SkewQuadExample
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Non-Commutative `ℕ`-Graded Quantum Plane Witness and Joint Non-Vacuity

Concrete intended-domain witnesses for Theorem 3.14 (`\label{Smith2003Theorem3.2Generalization}`)
and Corollary 3.15 (`\label{Smith2003Theorem3.2}`) of Andrés Chacón, María Camila Ramírez, and
Armando Reyes, *Maps between schematic semi-graded rings* (`arXiv:2401.15631v1`):

- `QuantumPlane`, the non-commutative `ℕ`-graded quantum plane
  $\mathbb{Q}_{-1}[x,z][w]/(w^2 - z^2)$ with $w x = -x w$ and $w z = z w$ where $\deg(x) =
  \deg(z) = \deg(w) = 1$, realized as a `Subring (Matrix (Fin 2) (Fin 2) BasePoly)`;
- `isNGradedRing_quantumPlaneNatPiece`, `isSchematicRing_quantumPlanePiece`,
  `isGradedIdeal_quantumPlaneNatIdealX`, `isCompatibleSGIdeal_quantumPlaneIdealX`, and
  `quantumPlaneIdealX_star_condition`;
- Joint non-vacuity instantiations `skewQuad_closedImmersion` (Theorem 3.14 on `SkewQuadRing`) and
  `quantumPlane_projNC_closedImmersion` (Corollary 3.15 on `QuantumPlane`).
-/

@[expose] public section

namespace Papers.arxiv_2401_15631

open DirectSum OreLocalization
open scoped Pointwise

section QuantumPlaneWitness

/-- `2 × 2` matrix over `BasePoly` representing `a + b w` in `ℚ_{-1}[x,z][w]/(w^2 - z^2)`. -/
noncomputable def quantumPlaneMat (a b : BasePoly) : Matrix (Fin 2) (Fin 2) BasePoly :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b * zBase ^ 2)
    else (if j = 0 then skewBaseEquiv b else skewBaseEquiv a)

/-- The subring of `2 × 2` matrices over `BasePoly` isomorphic to
`ℚ_{-1}[x,z][w]/(w^2 - z^2)`. -/
noncomputable def quantumPlaneSubring : Subring (Matrix (Fin 2) (Fin 2) BasePoly) where
  carrier := {M | ∃ a b : BasePoly, M = quantumPlaneMat a b}
  one_mem' := ⟨1, 0, by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [quantumPlaneMat]⟩
  zero_mem' := ⟨0, 0, by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [quantumPlaneMat]⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [quantumPlaneMat, add_mul, map_add]
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [quantumPlaneMat, neg_mul, map_neg]
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ + b₁ * skewBaseEquiv b₂ * zBase ^ 2, a₁ * b₂ + b₁ * skewBaseEquiv a₂, ?_⟩
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [quantumPlaneMat, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] <;> ring

/-- Non-commutative `ℕ`-graded quantum plane `ℚ_{-1}[x,z][w]/(w^2 - z^2)` with `w x = -x w` and
`w z = z w`. -/
noncomputable abbrev QuantumPlane := quantumPlaneSubring

/-- Construct `a + b w` in `QuantumPlane`. -/
noncomputable def QuantumPlane.mk (a b : BasePoly) : QuantumPlane :=
  ⟨quantumPlaneMat a b, a, b, rfl⟩

/-- Constant coefficient `a` in `a + b w`. -/
def QuantumPlane.fst (p : QuantumPlane) : BasePoly := p.1 0 0

/-- Coefficient `b` of `w` in `a + b w`. -/
noncomputable def QuantumPlane.snd (p : QuantumPlane) : BasePoly := skewBaseEquiv (p.1 1 0)

@[simp] theorem quantumPlane_mk_fst (a b : BasePoly) :
    QuantumPlane.fst (QuantumPlane.mk a b) = a := by
  simp [QuantumPlane.mk, QuantumPlane.fst, quantumPlaneMat]

@[simp] theorem quantumPlane_mk_snd (a b : BasePoly) :
    QuantumPlane.snd (QuantumPlane.mk a b) = b := by
  simp [QuantumPlane.mk, QuantumPlane.snd, quantumPlaneMat]

@[ext] theorem quantumPlane_ext {p q : QuantumPlane}
    (h1 : QuantumPlane.fst p = QuantumPlane.fst q)
    (h2 : QuantumPlane.snd p = QuantumPlane.snd q) : p = q := by
  rcases p with ⟨M, a, b, rfl⟩; rcases q with ⟨N, c, d, rfl⟩
  simp only [QuantumPlane.fst, QuantumPlane.snd, quantumPlaneMat, Matrix.of_apply, ↓reduceIte,
    one_ne_zero, skewBaseEquiv_involutive] at h1 h2
  subst h1; subst h2; rfl

@[simp] theorem quantumPlane_zero_fst : QuantumPlane.fst (0 : QuantumPlane) = 0 := by
  simp [QuantumPlane.fst]
@[simp] theorem quantumPlane_zero_snd : QuantumPlane.snd (0 : QuantumPlane) = 0 := by
  simp [QuantumPlane.snd]
@[simp] theorem quantumPlane_one_fst : QuantumPlane.fst (1 : QuantumPlane) = 1 := by
  simp [QuantumPlane.fst]
@[simp] theorem quantumPlane_one_snd : QuantumPlane.snd (1 : QuantumPlane) = 0 := by
  simp [QuantumPlane.snd]
@[simp] theorem quantumPlane_add_fst (p q : QuantumPlane) :
    QuantumPlane.fst (p + q) = QuantumPlane.fst p + QuantumPlane.fst q := by
  simp [QuantumPlane.fst]
@[simp] theorem quantumPlane_add_snd (p q : QuantumPlane) :
    QuantumPlane.snd (p + q) = QuantumPlane.snd p + QuantumPlane.snd q := by
  simp [QuantumPlane.snd]
@[simp] theorem quantumPlane_neg_fst (p : QuantumPlane) :
    QuantumPlane.fst (-p) = -QuantumPlane.fst p := by
  simp [QuantumPlane.fst]
@[simp] theorem quantumPlane_neg_snd (p : QuantumPlane) :
    QuantumPlane.snd (-p) = -QuantumPlane.snd p := by
  simp [QuantumPlane.snd]
@[simp] theorem quantumPlane_sub_fst (p q : QuantumPlane) :
    QuantumPlane.fst (p - q) = QuantumPlane.fst p - QuantumPlane.fst q := by
  simp [QuantumPlane.fst]
@[simp] theorem quantumPlane_sub_snd (p q : QuantumPlane) :
    QuantumPlane.snd (p - q) = QuantumPlane.snd p - QuantumPlane.snd q := by
  simp [QuantumPlane.snd]
@[simp] theorem quantumPlane_mul_fst (p q : QuantumPlane) :
    QuantumPlane.fst (p * q) =
      QuantumPlane.fst p * QuantumPlane.fst q +
        QuantumPlane.snd p * skewBaseEquiv (QuantumPlane.snd q) * zBase ^ 2 := by
  rcases p with ⟨M, a, b, rfl⟩; rcases q with ⟨N, c, d, rfl⟩
  simp [QuantumPlane.fst, QuantumPlane.snd, quantumPlaneMat, Matrix.mul_apply, Fin.sum_univ_two]
  ring
@[simp] theorem quantumPlane_mul_snd (p q : QuantumPlane) :
    QuantumPlane.snd (p * q) =
      QuantumPlane.fst p * QuantumPlane.snd q +
        QuantumPlane.snd p * skewBaseEquiv (QuantumPlane.fst q) := by
  rcases p with ⟨M, a, b, rfl⟩; rcases q with ⟨N, c, d, rfl⟩
  simp [QuantumPlane.fst, QuantumPlane.snd, quantumPlaneMat, Matrix.mul_apply, Fin.sum_univ_two,
    map_add, map_mul]
  ring

noncomputable instance instModuleBasePolyQuantumPlane : Module BasePoly QuantumPlane where
  smul a p := QuantumPlane.mk (a * QuantumPlane.fst p) (a * QuantumPlane.snd p)
  one_smul p := by dsimp only [HSMul.hSMul, SMul.smul]; apply quantumPlane_ext <;> simp
  mul_smul a b p := by
    dsimp only [HSMul.hSMul, SMul.smul]; apply quantumPlane_ext <;> simp [mul_assoc]
  smul_zero a := by dsimp only [HSMul.hSMul, SMul.smul]; apply quantumPlane_ext <;> simp
  smul_add a p q := by
    dsimp only [HSMul.hSMul, SMul.smul]; apply quantumPlane_ext <;> simp [mul_add]
  add_smul a b p := by
    dsimp only [HSMul.hSMul, SMul.smul]; apply quantumPlane_ext <;> simp [add_mul]
  zero_smul p := by dsimp only [HSMul.hSMul, SMul.smul]; apply quantumPlane_ext <;> simp

@[simp] theorem quantumPlane_smul_fst (a : BasePoly) (p : QuantumPlane) :
    QuantumPlane.fst (a • p) = a * QuantumPlane.fst p := by
  change QuantumPlane.fst (QuantumPlane.mk (a * QuantumPlane.fst p) (a * QuantumPlane.snd p)) =
    a * QuantumPlane.fst p
  simp

@[simp] theorem quantumPlane_smul_snd (a : BasePoly) (p : QuantumPlane) :
    QuantumPlane.snd (a • p) = a * QuantumPlane.snd p := by
  change QuantumPlane.snd (QuantumPlane.mk (a * QuantumPlane.fst p) (a * QuantumPlane.snd p)) =
    a * QuantumPlane.snd p
  simp

theorem quantumPlane_smul_eq_mul (a : BasePoly) (p : QuantumPlane) :
    a • p = QuantumPlane.mk a 0 * p := by
  apply quantumPlane_ext <;> simp

theorem isNoetherianRing_quantumPlane : IsNoetherianRing QuantumPlane :=
  isNoetherianRing_of_pairBasePoly QuantumPlane.mk QuantumPlane.fst QuantumPlane.snd
    (fun _ ↦ by apply quantumPlane_ext <;> simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    (fun a p ↦ ⟨⟨by simp, by simp⟩, quantumPlane_smul_eq_mul a p⟩)

/-- `QuantumPlane` is non-commutative: `w * x = -x * w ≠ x * w`. -/
theorem quantumPlane_not_comm : ∃ a b : QuantumPlane, a * b ≠ b * a := by
  refine ⟨QuantumPlane.mk 0 1, QuantumPlane.mk xBase 0, fun h ↦ ?_⟩
  have hsnd := congrArg QuantumPlane.snd h
  simp only [quantumPlane_mul_snd, quantumPlane_mk_fst, quantumPlane_mk_snd, zero_mul, one_mul,
    skewBaseEquiv_xBase, zero_add, add_zero, mul_one] at hsnd
  have hc := congrArg (fun p : BasePoly ↦ (p.coeff 0).coeff 1) hsnd
  rw [xBase_def] at hc
  simp at hc
  norm_num at hc

/-- The `n`-th homogeneous piece of `QuantumPlane` (`n : ℤ`), giving a strict `ℤ`-grading where
`x, z, w` all have degree `1`. -/
def quantumPlanePiece (n : ℤ) : AddSubgroup QuantumPlane where
  carrier := {p : QuantumPlane |
    QuantumPlane.fst p ∈ basePiece n ∧ QuantumPlane.snd p ∈ basePiece (n - 1)}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, quantumPlane_add_fst, quantumPlane_add_snd]
    exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  neg_mem' ha := by
    simp only [Set.mem_ofPred_eq, quantumPlane_neg_fst, quantumPlane_neg_snd]
    exact ⟨neg_mem ha.1, neg_mem ha.2⟩

@[simp] theorem mem_quantumPlanePiece_iff {n : ℤ} {p : QuantumPlane} :
    p ∈ quantumPlanePiece n ↔
      QuantumPlane.fst p ∈ basePiece n ∧ QuantumPlane.snd p ∈ basePiece (n - 1) := Iff.rfl

noncomputable instance instDecompositionQuantumPlanePiece :
    DirectSum.Decomposition quantumPlanePiece :=
  decompositionPairPiece QuantumPlane.mk QuantumPlane.fst QuantumPlane.snd
    (fun _ _ h1 h2 ↦ quantumPlane_ext h1 h2) (by apply quantumPlane_ext <;> simp)
    (fun _ _ _ _ ↦ by apply quantumPlane_ext <;> simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) quantumPlanePiece (fun _ _ ↦ Iff.rfl)

theorem isPositivelySemiGraded_quantumPlanePiece : IsPositivelySemiGraded quantumPlanePiece := by
  intro n hn
  refine le_bot_iff.mp fun p ⟨hp1, hp2⟩ ↦ ?_
  rw [basePiece_eq_bot_of_neg hn] at hp1
  rw [basePiece_eq_bot_of_neg (by omega)] at hp2
  apply quantumPlane_ext
  · exact (AddSubgroup.mem_bot.mp hp1).trans quantumPlane_zero_fst.symm
  · exact (AddSubgroup.mem_bot.mp hp2).trans quantumPlane_zero_snd.symm

/-- `QuantumPlane` is strictly `ℤ`-graded: `R_m * R_n ⊆ R_{m + n}`. -/
theorem quantumPlanePiece_graded :
    ∀ m n : ℤ, ∀ a ∈ quantumPlanePiece m, ∀ b ∈ quantumPlanePiece n,
      a * b ∈ quantumPlanePiece (m + n) := by
  intro m n p hp q hq
  refine ⟨?_, ?_⟩
  · simp only [quantumPlane_mul_fst]
    refine add_mem (mul_mem_basePiece hp.1 hq.1) ?_
    have hz2 : zBase ^ 2 ∈ basePiece 2 := by
      rw [sq]; exact mul_mem_basePiece zBase_mem_basePiece_one zBase_mem_basePiece_one
    exact (show ((m - 1) + (n - 1)) + 2 = m + n by omega) ▸
      mul_mem_basePiece (mul_mem_basePiece hp.2 (skewBaseEquiv_mem_basePiece hq.2)) hz2
  · simp only [quantumPlane_mul_snd]
    refine add_mem ?_ ?_
    · exact (show m + (n - 1) = m + n - 1 by omega) ▸ mul_mem_basePiece hp.1 hq.2
    · exact (show (m - 1) + n = m + n - 1 by omega) ▸
        mul_mem_basePiece hp.2 (skewBaseEquiv_mem_basePiece hq.1)

theorem isSemiGradedRing_quantumPlanePiece : IsSemiGradedRing quantumPlanePiece :=
  ⟨⟨by simp [one_mem_basePiece_zero], by simp⟩, fun m n a ha b hb ↦
    AddSubgroup.mem_iSup_of_mem (m + n)
      (AddSubgroup.mem_iSup_of_mem (le_refl _) (quantumPlanePiece_graded m n a ha b hb))⟩

/-- The `ℕ`-indexed homogeneous pieces of `QuantumPlane`. -/
def quantumPlaneNatPiece (m : ℕ) : AddSubgroup QuantumPlane :=
  quantumPlanePiece (m : ℤ)

@[simp] theorem mem_quantumPlaneNatPiece_iff {m : ℕ} {p : QuantumPlane} :
    p ∈ quantumPlaneNatPiece m ↔ p ∈ quantumPlanePiece (m : ℤ) := Iff.rfl

theorem natToIntPiece_quantumPlaneNatPiece :
    natToIntPiece quantumPlaneNatPiece = quantumPlanePiece := by
  ext n p
  rcases lt_or_ge n 0 with hn | hn
  · rw [natToIntPiece_of_neg _ hn, isPositivelySemiGraded_quantumPlanePiece n hn]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [natToIntPiece_ofNat]; rfl

noncomputable instance instDecompositionQuantumPlaneNatPiece :
    DirectSum.Decomposition quantumPlaneNatPiece := by
  classical
  let injFun : (n : ℤ) → quantumPlanePiece n → ⨁ m : ℕ, quantumPlaneNatPiece m := fun n x ↦
    if hn : 0 ≤ n then
      DirectSum.of (fun m : ℕ ↦ quantumPlaneNatPiece m) n.toNat
        ⟨(x : QuantumPlane), by
          change (x : QuantumPlane) ∈ quantumPlanePiece ((n.toNat : ℕ) : ℤ)
          rw [Int.toNat_of_nonneg hn]
          exact x.2⟩
    else 0
  let inj : (n : ℤ) → quantumPlanePiece n →+ ⨁ m : ℕ, quantumPlaneNatPiece m := fun n ↦
    { toFun := injFun n
      map_zero' := by
        dsimp only [injFun]
        split_ifs with hn
        · change DirectSum.of (fun m : ℕ ↦ quantumPlaneNatPiece m) n.toNat 0 = 0
          exact map_zero _
        · rfl
      map_add' := fun x y ↦ by
        dsimp only [injFun]
        by_cases hn : 0 ≤ n
        · simp only [dite_eq_left hn, ← map_add]; rfl
        · simp only [dite_eq_right hn, add_zero] }
  let decompHom : QuantumPlane →+ ⨁ m : ℕ, quantumPlaneNatPiece m :=
    (DirectSum.toAddMonoid inj).comp
      (DirectSum.decomposeAddEquiv quantumPlanePiece).toAddMonoidHom
  have hcoe : ∀ d : ⨁ n : ℤ, quantumPlanePiece n,
      DirectSum.coeAddMonoidHom quantumPlaneNatPiece (DirectSum.toAddMonoid inj d) =
        DirectSum.coeAddMonoidHom quantumPlanePiece d := fun d ↦ by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      simp only [DirectSum.toAddMonoid_of, DirectSum.coeAddMonoidHom_of]
      dsimp only [inj, injFun]
      split_ifs with hn
      · simp
      · have hx0 : (x : QuantumPlane) = 0 :=
          AddSubgroup.mem_bot.mp
            ((isPositivelySemiGraded_quantumPlanePiece n (not_le.mp hn)) ▸ x.2)
        exact hx0.symm
    | add _ _ iha ihb => simp [iha, ihb]
  refine DirectSum.Decomposition.ofAddHom (ℳ := quantumPlaneNatPiece) decompHom ?_ ?_
  · refine AddMonoidHom.ext fun p ↦ ?_
    simp only [decompHom, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, DirectSum.decomposeAddEquiv_apply, hcoe]
    exact (DirectSum.decompose quantumPlanePiece).symm_apply_apply p
  · refine DirectSum.addHom_ext fun m ⟨x, hx⟩ ↦ ?_
    simp only [decompHom, AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
      AddMonoidHom.id_apply, AddEquiv.coe_toAddMonoidHom, DirectSum.decomposeAddEquiv_apply]
    rw [DirectSum.decompose_of_mem quantumPlanePiece hx, DirectSum.toAddMonoid_of]
    change injFun (m : ℤ) ⟨x, hx⟩ = _
    dsimp only [injFun]
    rw [dite_eq_left (Nat.cast_nonneg m)]
    simp only [Int.toNat_natCast]

/-- `QuantumPlane` is an `ℕ`-graded ring (`IsNGradedRing quantumPlaneNatPiece`). -/
theorem isNGradedRing_quantumPlaneNatPiece : IsNGradedRing quantumPlaneNatPiece :=
  ⟨by simp [quantumPlaneNatPiece, one_mem_basePiece_zero], fun m n a ha b hb ↦ by
    change a * b ∈ quantumPlanePiece ((m + n : ℕ) : ℤ)
    rw [Nat.cast_add]
    exact quantumPlanePiece_graded (m : ℤ) (n : ℤ) a ha b hb⟩

/-- Sign-flip automorphism `a + b w ↦ a - b w` of `QuantumPlane`, implementing conjugation by
`s₂Quantum = QuantumPlane.mk xBase 0`. -/
noncomputable def quantumPlaneTwist : QuantumPlane ≃+* QuantumPlane where
  toFun p := QuantumPlane.mk (QuantumPlane.fst p) (-QuantumPlane.snd p)
  invFun p := QuantumPlane.mk (QuantumPlane.fst p) (-QuantumPlane.snd p)
  left_inv p := by apply quantumPlane_ext <;> simp
  right_inv p := by apply quantumPlane_ext <;> simp
  map_mul' p q := by
    apply quantumPlane_ext
    · simp [map_neg]
    · simp; ring
  map_add' p q := by
    apply quantumPlane_ext <;> simp [add_comm]

@[simp] theorem quantumPlaneTwist_apply_fst (p : QuantumPlane) :
    QuantumPlane.fst (quantumPlaneTwist p) = QuantumPlane.fst p := by
  simp [quantumPlaneTwist]

@[simp] theorem quantumPlaneTwist_apply_snd (p : QuantumPlane) :
    QuantumPlane.snd (quantumPlaneTwist p) = -QuantumPlane.snd p := by
  simp [quantumPlaneTwist]

@[simp] theorem quantumPlaneTwist_symm_apply_fst (p : QuantumPlane) :
    QuantumPlane.fst (quantumPlaneTwist.symm p) = QuantumPlane.fst p := by
  change QuantumPlane.fst (QuantumPlane.mk (QuantumPlane.fst p) (-QuantumPlane.snd p)) = _
  simp

@[simp] theorem quantumPlaneTwist_symm_apply_snd (p : QuantumPlane) :
    QuantumPlane.snd (quantumPlaneTwist.symm p) = -QuantumPlane.snd p := by
  change QuantumPlane.snd (QuantumPlane.mk (QuantumPlane.fst p) (-QuantumPlane.snd p)) = _
  simp

/-- Central homogeneous element `z = QuantumPlane.mk zBase 0 ∈ (QuantumPlane)_1`. -/
noncomputable def s₁Quantum : QuantumPlane := QuantumPlane.mk zBase 0

/-- Normal homogeneous element `x = QuantumPlane.mk xBase 0 ∈ (QuantumPlane)_1`. -/
noncomputable def s₂Quantum : QuantumPlane := QuantumPlane.mk xBase 0

theorem s₁Quantum_mem_strictTwoSidedPiece :
    s₁Quantum ∈ strictTwoSidedPiece quantumPlanePiece 1 := by
  have hs1 : s₁Quantum ∈ quantumPlanePiece 1 :=
    ⟨by simp [s₁Quantum, zBase_mem_basePiece_one], by simp [s₁Quantum]⟩
  refine ⟨⟨hs1, fun m h hh ↦ quantumPlanePiece_graded 1 m s₁Quantum hs1 h hh⟩,
    fun m h hh ↦ ?_⟩
  rw [add_comm]
  exact quantumPlanePiece_graded m 1 h hh s₁Quantum hs1

theorem s₂Quantum_mem_strictTwoSidedPiece :
    s₂Quantum ∈ strictTwoSidedPiece quantumPlanePiece 1 := by
  have hs2 : s₂Quantum ∈ quantumPlanePiece 1 :=
    ⟨by simp [s₂Quantum, xBase_mem_basePiece_one], by simp [s₂Quantum]⟩
  refine ⟨⟨hs2, fun m h hh ↦ quantumPlanePiece_graded 1 m s₂Quantum hs2 h hh⟩,
    fun m h hh ↦ ?_⟩
  rw [add_comm]
  exact quantumPlanePiece_graded m 1 h hh s₂Quantum hs2

/-- The `ℕ`-graded quantum plane `QuantumPlane` is a schematic semi-graded ring. -/
theorem isSchematicRing_quantumPlanePiece : IsSchematicRing quantumPlanePiece := by
  refine isSchematicRingOfTwoNormalGenerators quantumPlanePiece isSemiGradedRing_quantumPlanePiece
    isPositivelySemiGraded_quantumPlanePiece isNoetherianRing_quantumPlane
    s₁Quantum_mem_strictTwoSidedPiece s₂Quantum_mem_strictTwoSidedPiece quantumPlaneTwist
    (fun p ↦ by
      apply quantumPlane_ext
      · simp only [quantumPlane_mul_fst, s₁Quantum, quantumPlane_mk_fst, quantumPlane_mk_snd,
          mul_zero, map_zero, zero_mul, add_zero]; ring
      · simp only [quantumPlane_mul_snd, s₁Quantum, quantumPlane_mk_fst, quantumPlane_mk_snd,
          mul_zero, skewBaseEquiv_zBase, zero_mul, add_zero, zero_add]; ring)
    (fun p hp ↦ by
      have h1 := congrArg QuantumPlane.fst hp; have h2 := congrArg QuantumPlane.snd hp
      simp only [quantumPlane_mul_fst, quantumPlane_mul_snd, quantumPlane_zero_fst,
        quantumPlane_zero_snd, s₁Quantum, quantumPlane_mk_fst, quantumPlane_mk_snd, mul_zero,
        map_zero, skewBaseEquiv_zBase, zero_mul, add_zero, zero_add, mul_eq_zero] at h1 h2
      have hz : zBase ≠ 0 := Polynomial.X_ne_zero
      apply quantumPlane_ext
      · rw [quantumPlane_zero_fst]; exact h1.resolve_right hz
      · rw [quantumPlane_zero_snd]; exact h2.resolve_right hz)
    (fun p ↦ by
      apply quantumPlane_ext
      · simp only [quantumPlane_mul_fst, s₂Quantum, quantumPlane_mk_fst, quantumPlane_mk_snd,
          mul_zero, map_zero, zero_mul, add_zero, quantumPlaneTwist_apply_fst]; ring
      · simp only [quantumPlane_mul_snd, s₂Quantum, quantumPlane_mk_fst, quantumPlane_mk_snd,
          mul_zero, skewBaseEquiv_xBase, mul_neg, zero_mul, add_zero, zero_add,
          quantumPlaneTwist_apply_snd]; ring)
    (fun p hp ↦ by
      have h1 := congrArg QuantumPlane.fst hp; have h2 := congrArg QuantumPlane.snd hp
      simp only [quantumPlane_mul_fst, quantumPlane_mul_snd, quantumPlane_zero_fst,
        quantumPlane_zero_snd, s₂Quantum, quantumPlane_mk_fst, quantumPlane_mk_snd, mul_zero,
        map_zero, skewBaseEquiv_xBase, zero_mul, add_zero, mul_neg, zero_add, neg_eq_zero,
        mul_eq_zero] at h1 h2
      have hx : xBase ≠ 0 := Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
      apply quantumPlane_ext
      · rw [quantumPlane_zero_fst]; exact h1.resolve_right hx
      · rw [quantumPlane_zero_snd]; exact h2.resolve_right hx)
    (fun m r hr ↦ ⟨⟨by simpa using hr.1.1, by simpa using neg_mem hr.1.2⟩,
      fun k h hh ↦ by
        have hinv : quantumPlaneTwist.symm (quantumPlaneTwist.symm h) = h := by
          apply quantumPlane_ext <;> simp
        have hmul : quantumPlaneTwist.symm r * h =
            quantumPlaneTwist.symm (r * quantumPlaneTwist.symm h) := by
          rw [map_mul, hinv]
        rw [hmul]
        have hrew := hr.2 k (quantumPlaneTwist.symm h)
          ⟨by simpa using hh.1, by simpa using neg_mem hh.2⟩
        exact ⟨by simpa using hrew.1, by simpa [add_comm] using neg_mem hrew.2⟩⟩)
    (fun k₁ k₂ m hm q hq ↦ ?_)
  have hs₁_pow : s₁Quantum ^ k₁ = QuantumPlane.mk (zBase ^ k₁) 0 := by
    induction k₁ with
    | zero => apply quantumPlane_ext <;> simp
    | succ k ih =>
      rw [pow_succ, ih (by omega)]; apply quantumPlane_ext <;> simp [s₁Quantum, pow_succ]
  have hs₂_pow : s₂Quantum ^ k₂ = QuantumPlane.mk (xBase ^ k₂) 0 := by
    induction k₂ with
    | zero => apply quantumPlane_ext <;> simp
    | succ k ih =>
      rw [pow_succ, ih (by omega)]; apply quantumPlane_ext <;> simp [s₂Quantum, pow_succ]
  have hm0 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hm1 : ((m - 1).toNat : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
  obtain ⟨a₁, a₂, ha⟩ :=
    exists_eq_mul_zBase_pow_add_mul_xBase_pow (k₁ := k₁) (k₂ := k₂) (d := m.toNat)
      (mem_basePiece_iff.mp hq.1).2 (by omega)
  obtain ⟨b₁, b₂, hb⟩ :=
    exists_eq_mul_zBase_pow_add_mul_xBase_pow (k₁ := k₁) (k₂ := k₂) (d := (m - 1).toNat)
      (mem_basePiece_iff.mp hq.2).2 (by omega)
  have hskew_xpow : skewBaseEquiv (xBase ^ k₂) = (-1 : BasePoly) ^ k₂ * xBase ^ k₂ := by
    rw [map_pow, skewBaseEquiv_xBase, neg_eq_neg_one_mul, mul_pow]
  have hsign : (-1 : BasePoly) ^ k₂ * (-1 : BasePoly) ^ k₂ = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨QuantumPlane.mk a₁ b₁, QuantumPlane.mk a₂ ((-1 : BasePoly) ^ k₂ * b₂), ?_⟩
  apply quantumPlane_ext
  · rw [hs₁_pow, hs₂_pow]
    simp only [quantumPlane_add_fst, quantumPlane_mul_fst, quantumPlane_mk_fst,
      quantumPlane_mk_snd, map_zero, mul_zero, ha]
    ring
  · rw [hs₁_pow, hs₂_pow]
    simp only [quantumPlane_add_snd, quantumPlane_mul_snd, quantumPlane_mk_fst,
      quantumPlane_mk_snd, mul_zero, zero_add]
    rw [hskew_xpow, hb]
    calc b₁ * zBase ^ k₁ + b₂ * xBase ^ k₂
        = b₁ * skewBaseEquiv (zBase ^ k₁) +
            ((-1 : BasePoly) ^ k₂ * (-1 : BasePoly) ^ k₂) * (b₂ * xBase ^ k₂) := by
            rw [map_pow, skewBaseEquiv_zBase, hsign, one_mul]
      _ = b₁ * skewBaseEquiv (zBase ^ k₁) +
            (-1 : BasePoly) ^ k₂ * b₂ * ((-1 : BasePoly) ^ k₂ * xBase ^ k₂) := by ring

/-- Principal graded two-sided ideal `J = (x)` of `QuantumPlane` generated by `s₂Quantum`. -/
noncomputable def quantumPlaneIdealX : TwoSidedIdeal QuantumPlane :=
  TwoSidedIdeal.span {s₂Quantum}

theorem mem_quantumPlaneIdealX_iff (p : QuantumPlane) :
    p ∈ quantumPlaneIdealX ↔ ∃ u v : BasePoly, p = QuantumPlane.mk (xBase * u) (xBase * v) := by
  let L : TwoSidedIdeal QuantumPlane :=
    TwoSidedIdeal.mk'
      {q : QuantumPlane | ∃ u v : BasePoly, q = QuantumPlane.mk (xBase * u) (xBase * v)}
      ⟨0, 0, by apply quantumPlane_ext <;> simp⟩
      (fun ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩ ↦
        ⟨u₁ + u₂, v₁ + v₂, by
          apply quantumPlane_ext
          · simp only [quantumPlane_add_fst, h₁, h₂, quantumPlane_mk_fst, mul_add]
          · simp only [quantumPlane_add_snd, h₁, h₂, quantumPlane_mk_snd, mul_add]⟩)
      (fun ⟨u, v, h⟩ ↦ ⟨-u, -v, by
        apply quantumPlane_ext
        · simp only [quantumPlane_neg_fst, h, quantumPlane_mk_fst, mul_neg]
        · simp only [quantumPlane_neg_snd, h, quantumPlane_mk_snd, mul_neg]⟩)
      (fun {a _} ⟨u, v, h⟩ ↦
        ⟨QuantumPlane.fst a * u - QuantumPlane.snd a * skewBaseEquiv v * zBase ^ 2,
         QuantumPlane.fst a * v - QuantumPlane.snd a * skewBaseEquiv u, by
          apply quantumPlane_ext
          · simp only [quantumPlane_mul_fst, h, quantumPlane_mk_fst, quantumPlane_mk_snd, map_mul,
              skewBaseEquiv_xBase]; ring
          · simp only [quantumPlane_mul_snd, h, quantumPlane_mk_fst, quantumPlane_mk_snd, map_mul,
              skewBaseEquiv_xBase]; ring⟩)
      (fun {_ a} ⟨u, v, h⟩ ↦
        ⟨u * QuantumPlane.fst a + v * skewBaseEquiv (QuantumPlane.snd a) * zBase ^ 2,
         u * QuantumPlane.snd a + v * skewBaseEquiv (QuantumPlane.fst a), by
          apply quantumPlane_ext
          · simp only [quantumPlane_mul_fst, h, quantumPlane_mk_fst, quantumPlane_mk_snd]; ring
          · simp only [quantumPlane_mul_snd, h, quantumPlane_mk_fst, quantumPlane_mk_snd]; ring⟩)
  have hL_mem : ∀ q : QuantumPlane,
      q ∈ L ↔ ∃ u v : BasePoly, q = QuantumPlane.mk (xBase * u) (xBase * v) :=
    fun q ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ q
  have hEq : quantumPlaneIdealX = L := by
    apply le_antisymm
    · rw [quantumPlaneIdealX, TwoSidedIdeal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, hL_mem]
      exact ⟨1, 0, by apply quantumPlane_ext <;> simp [s₂Quantum]⟩
    · intro q hq
      rcases (hL_mem q).mp hq with ⟨u, v, rfl⟩
      have hprod :
          QuantumPlane.mk (xBase * u) (xBase * v) = s₂Quantum * QuantumPlane.mk u v := by
        apply quantumPlane_ext <;> simp [s₂Quantum]
      rw [hprod]
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton _))
  rw [hEq, hL_mem]

theorem decompose_quantumPlanePiece_fst (p : QuantumPlane) (k : ℤ) :
    QuantumPlane.fst (DirectSum.decompose quantumPlanePiece p k : QuantumPlane) =
      baseComp k (QuantumPlane.fst p) := by
  classical
  let d := DirectSum.decompose quantumPlanePiece p
  have hsum : ∑ i ∈ d.support, QuantumPlane.fst (d i : QuantumPlane) = QuantumPlane.fst p := by
    have hp := DirectSum.sum_support_decompose quantumPlanePiece p
    have hfst : ∀ s : Finset ℤ,
        QuantumPlane.fst (∑ i ∈ s, (d i : QuantumPlane)) =
          ∑ i ∈ s, QuantumPlane.fst (d i : QuantumPlane) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [← hfst, hp]
  have hbc_sum : ∀ (s : Finset ℤ) (f : ℤ → BasePoly),
      baseComp k (∑ i ∈ s, f i) = ∑ i ∈ s, baseComp k (f i) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      ext i j; simp [coeff_coeff_baseComp]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      ext i j; simp only [coeff_coeff_baseComp, Polynomial.coeff_add]; split_ifs <;> simp
  rw [← hsum, hbc_sum]
  by_cases hk : k ∈ d.support
  · rw [Finset.sum_eq_single k
      (fun i _ hik ↦ baseComp_of_mem_ne (d i).2.1 hik)
      (fun hnot ↦ absurd hk hnot)]
    exact (baseComp_of_mem (d k).2.1).symm
  · have hdk0 : (d k : QuantumPlane) = 0 := by
      have : d k = 0 := DFinsupp.notMem_support_iff.mp hk
      rw [this, ZeroMemClass.coe_zero]
    rw [hdk0, quantumPlane_zero_fst]
    exact (Finset.sum_eq_zero fun i hi ↦
      baseComp_of_mem_ne (d i).2.1 (fun (hik : i = k) ↦ hk (hik ▸ hi))).symm

theorem decompose_quantumPlanePiece_snd (p : QuantumPlane) (k : ℤ) :
    QuantumPlane.snd (DirectSum.decompose quantumPlanePiece p k : QuantumPlane) =
      baseComp (k - 1) (QuantumPlane.snd p) := by
  classical
  let d := DirectSum.decompose quantumPlanePiece p
  have hsum : ∑ i ∈ d.support, QuantumPlane.snd (d i : QuantumPlane) = QuantumPlane.snd p := by
    have hp := DirectSum.sum_support_decompose quantumPlanePiece p
    have hsnd : ∀ s : Finset ℤ,
        QuantumPlane.snd (∑ i ∈ s, (d i : QuantumPlane)) =
          ∑ i ∈ s, QuantumPlane.snd (d i : QuantumPlane) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [← hsnd, hp]
  have hbc_sum : ∀ (s : Finset ℤ) (f : ℤ → BasePoly),
      baseComp (k - 1) (∑ i ∈ s, f i) = ∑ i ∈ s, baseComp (k - 1) (f i) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      ext i j; simp [coeff_coeff_baseComp]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      ext i j; simp only [coeff_coeff_baseComp, Polynomial.coeff_add]; split_ifs <;> simp
  rw [← hsum, hbc_sum]
  by_cases hk : k ∈ d.support
  · rw [Finset.sum_eq_single k
      (fun i _ hik ↦ baseComp_of_mem_ne (d i).2.2 (fun h : i - 1 = k - 1 ↦ hik (by omega)))
      (fun hnot ↦ absurd hk hnot)]
    exact (baseComp_of_mem (d k).2.2).symm
  · have hdk0 : (d k : QuantumPlane) = 0 := by
      have : d k = 0 := DFinsupp.notMem_support_iff.mp hk
      rw [this, ZeroMemClass.coe_zero]
    rw [hdk0, quantumPlane_zero_snd]
    exact (Finset.sum_eq_zero fun i hi ↦
      baseComp_of_mem_ne (d i).2.2
        (fun (hik : i - 1 = k - 1) ↦ hk ((sub_left_inj.mp hik) ▸ hi))).symm

theorem isSemiGradedIdeal_quantumPlaneIdealX :
    IsSemiGradedIdeal quantumPlanePiece quantumPlaneIdealX := by
  intro k p hp
  rw [mem_quantumPlaneIdealX_iff] at hp ⊢
  rcases hp with ⟨u, v, rfl⟩
  refine ⟨baseComp (k - 1) u, baseComp (k - 2) v, ?_⟩
  apply quantumPlane_ext
  · rw [decompose_quantumPlanePiece_fst]
    simp only [quantumPlane_mk_fst]
    exact baseComp_xBase_mul k u
  · rw [decompose_quantumPlanePiece_snd]
    simp only [quantumPlane_mk_snd]
    have hdeg : (k - 1) - 1 = k - 2 := by ring
    rw [baseComp_xBase_mul (k - 1) v, hdeg]

/-- `quantumPlaneIdealX` is a graded two-sided ideal of the `ℕ`-graded ring `QuantumPlane`. -/
theorem isGradedIdeal_quantumPlaneNatIdealX :
    IsGradedIdeal quantumPlaneNatPiece quantumPlaneIdealX := by
  intro m p hp
  have hcomp : (DirectSum.decompose quantumPlaneNatPiece p m : QuantumPlane) =
      (DirectSum.decompose quantumPlanePiece p (m : ℤ) : QuantumPlane) := by
    have hsum := congrArg
      (fun q : QuantumPlane ↦ (DirectSum.decompose quantumPlanePiece q (m : ℤ) : QuantumPlane))
      (DirectSum.sum_support_decompose quantumPlaneNatPiece p)
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
      at hsum
    have hleft : (DirectSum.decompose quantumPlaneNatPiece p m : QuantumPlane) =
        ∑ i ∈ (DirectSum.decompose quantumPlaneNatPiece p).support,
          (DirectSum.decompose quantumPlanePiece
            (DirectSum.decompose quantumPlaneNatPiece p i : QuantumPlane) (m : ℤ) :
              QuantumPlane) := by
      by_cases hm : m ∈ (DirectSum.decompose quantumPlaneNatPiece p).support
      · rw [Finset.sum_eq_single m
          (fun k _ hkm ↦
            DirectSum.decompose_of_mem_ne quantumPlanePiece
              (DirectSum.decompose quantumPlaneNatPiece p k).2 (by omega))
          (fun hnot ↦ absurd hm hnot),
          DirectSum.decompose_of_mem_same quantumPlanePiece
            (DirectSum.decompose quantumPlaneNatPiece p m).2]
      · have h0 : (DirectSum.decompose quantumPlaneNatPiece p m : QuantumPlane) = 0 :=
          congrArg Subtype.val
            (DFinsupp.notMem_support_iff
              (f := DirectSum.decompose quantumPlaneNatPiece p).mp hm)
        rw [h0]
        exact (Finset.sum_eq_zero fun k hk_supp ↦
          DirectSum.decompose_of_mem_ne quantumPlanePiece
            (DirectSum.decompose quantumPlaneNatPiece p k).2
            (fun hkm ↦ absurd ((Nat.cast_injective hkm) ▸ hk_supp) hm)).symm
    exact hleft.trans hsum
  rw [hcomp]
  exact isSemiGradedIdeal_quantumPlaneIdealX (m : ℤ) hp

/-- Every graded ideal in a `ℤ`-graded ring is a compatible semi-graded ideal:
`quantumPlaneIdealX` satisfies `IsCompatibleSGIdeal quantumPlanePiece quantumPlaneIdealX`. -/
theorem isCompatibleSGIdeal_quantumPlaneIdealX :
    IsCompatibleSGIdeal quantumPlanePiece quantumPlaneIdealX := by
  refine ⟨isSemiGradedIdeal_quantumPlaneIdealX, fun k ↦ le_antisymm ?_
    (map_strictRightPiece_le quantumPlanePiece quantumPlaneIdealX k)⟩
  rintro a_bar ⟨⟨r, hr, rfl⟩, _⟩
  refine ⟨r, ⟨hr, fun m h hh ↦ quantumPlanePiece_graded k m r hr h hh⟩, rfl⟩

/-- `quantumPlaneIdealX` satisfies condition `(*)`. -/
theorem quantumPlaneIdealX_star_condition :
    SatisfiesStarCondition quantumPlanePiece quantumPlaneIdealX := by
  intro n t x ⟨hxJ, _⟩
  refine ⟨n, t, fun a ha ↦ ?_⟩
  rcases (mem_quantumPlaneIdealX_iff x).mp hxJ with ⟨u, v, rfl⟩
  have hx_eq :
      QuantumPlane.mk (xBase * u) (xBase * v) = s₂Quantum * QuantumPlane.mk u v := by
    apply quantumPlane_ext <;> simp [s₂Quantum]
  have hcomm_a : a * s₂Quantum = s₂Quantum * quantumPlaneTwist a := by
    apply quantumPlane_ext
    · simp only [quantumPlane_mul_fst, s₂Quantum, quantumPlane_mk_fst, quantumPlane_mk_snd,
        mul_zero, map_zero, zero_mul, add_zero, quantumPlaneTwist_apply_fst]; ring
    · simp only [quantumPlane_mul_snd, s₂Quantum, quantumPlane_mk_fst, quantumPlane_mk_snd,
        mul_zero, skewBaseEquiv_xBase, mul_neg, zero_mul, add_zero, zero_add,
        quantumPlaneTwist_apply_snd]; ring
  rw [hx_eq, ← mul_assoc, hcomm_a, mul_assoc]
  have htwist_mem : quantumPlaneTwist a ∈ (tailTwoSidedIdeal quantumPlanePiece t) ^ n :=
    ringEquiv_mem_tailTwoSidedIdeal_pow quantumPlanePiece quantumPlaneTwist
      (fun _ p hp ↦ ⟨by simpa using hp.1, by simpa using neg_mem hp.2⟩) t n ha
  exact TwoSidedIdeal.mul_mem_mul
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    (TwoSidedIdeal.mul_mem_right _ _ (QuantumPlane.mk u v) htwist_mem)

end QuantumPlaneWitness

section JointNonVacuity

private theorem directSumDecomposition_eq {M : Type*} [AddCommGroup M] (ℳ : ℤ → AddSubgroup M)
    (d₁ d₂ : DirectSum.Decomposition ℳ) : d₁ = d₂ := by
  cases d₁ with | mk f₁ l₁ r₁ =>
  cases d₂ with | mk f₂ l₂ r₂ =>
  have hf : f₁ = f₂ := by
    funext x
    let _ : DirectSum.Decomposition ℳ := ⟨f₁, l₁, r₁⟩
    exact (DirectSum.Decomposition.isInternal ℳ).injective ((l₁ x).trans (l₂ x).symm)
  subst hf; rfl

private theorem isSchematicRing_of_piece_eq {R : Type*} [Ring R]
    {P₁ P₂ : ℤ → AddSubgroup R} (d₁ : DirectSum.Decomposition P₁) (d₂ : DirectSum.Decomposition P₂)
    (hP : P₁ = P₂) (hSchem : @IsSchematicRing R _ P₂ d₂) : @IsSchematicRing R _ P₁ d₁ := by
  subst hP
  rw [directSumDecomposition_eq P₁ d₁ d₂]
  exact hSchem

private theorem starCondition_of_piece_eq {R : Type*} [Ring R]
    {P₁ P₂ : ℤ → AddSubgroup R} (d₁ : DirectSum.Decomposition P₁) (d₂ : DirectSum.Decomposition P₂)
    {J : TwoSidedIdeal R} (hP : P₁ = P₂) (hStar : @SatisfiesStarCondition R _ P₂ d₂ J) :
    @SatisfiesStarCondition R _ P₁ d₁ J := by
  subst hP
  rw [directSumDecomposition_eq P₁ d₁ d₂]
  exact hStar

theorem isSchematicRing_natToInt_quantumPlaneNatPiece :
    @IsSchematicRing QuantumPlane _ (natToIntPiece quantumPlaneNatPiece)
      (natToIntDecomposition quantumPlaneNatPiece) :=
  isSchematicRing_of_piece_eq (natToIntDecomposition quantumPlaneNatPiece)
    instDecompositionQuantumPlanePiece natToIntPiece_quantumPlaneNatPiece
    isSchematicRing_quantumPlanePiece

theorem starCondition_natToInt_quantumPlaneNatPiece :
    @SatisfiesStarCondition QuantumPlane _ (natToIntPiece quantumPlaneNatPiece)
      (natToIntDecomposition quantumPlaneNatPiece) quantumPlaneIdealX :=
  starCondition_of_piece_eq (natToIntDecomposition quantumPlaneNatPiece)
    instDecompositionQuantumPlanePiece natToIntPiece_quantumPlaneNatPiece
    quantumPlaneIdealX_star_condition

/-- Joint non-vacuity witness for Theorem 3.14 (`closedImmersion_of_compatible_star`): on the
non-commutative, strictly non-graded schematic semi-graded ring `SkewQuadRing` with compatible
semi-graded ideal `skewQuadIdealX` satisfying `(*)`, the induced map
`𝒞-(SkewQuadRing / skewQuadIdealX) ⟶ 𝒞-SkewQuadRing` is a closed immersion of non-commutative
spaces. -/
theorem skewQuad_closedImmersion :
    (inducedClosedImmersionTriple.{0, 0} skewQuadPiece
      isSemiGradedRing_skewQuadPiece isSchematicRing_skewQuadPiece
      isCompatibleSGIdeal_skewQuadIdealX skewQuadIdealX_star_condition).IsClosedImmersion :=
  closedImmersion_of_compatible_star.{0, 0} skewQuadPiece
    isSemiGradedRing_skewQuadPiece isSchematicRing_skewQuadPiece
    isCompatibleSGIdeal_skewQuadIdealX skewQuadIdealX_star_condition

/-- Joint non-vacuity witness for Corollary 3.15 (`projNC_closedImmersion_of_graded_star`): on
the non-commutative `ℕ`-graded schematic ring `QuantumPlane` with graded two-sided ideal
`quantumPlaneIdealX` satisfying `(*)`, the canonical quotient map induces a closed immersion
`Proj_nc (QuantumPlane / quantumPlaneIdealX) ⟶ Proj_nc QuantumPlane`. -/
theorem quantumPlane_projNC_closedImmersion :
    (@inducedClosedImmersionTriple.{0, 0} QuantumPlane _ (natToIntPiece quantumPlaneNatPiece)
      (natToIntDecomposition quantumPlaneNatPiece)
      isNGradedRing_quantumPlaneNatPiece.isSemiGradedRing
      isSchematicRing_natToInt_quantumPlaneNatPiece
      quantumPlaneIdealX
      (isGradedIdeal_quantumPlaneNatIdealX.isCompatibleSGIdeal isNGradedRing_quantumPlaneNatPiece)
      starCondition_natToInt_quantumPlaneNatPiece).IsClosedImmersion :=
  projNC_closedImmersion_of_graded_star.{0, 0} quantumPlaneNatPiece
    isNGradedRing_quantumPlaneNatPiece
    isSchematicRing_natToInt_quantumPlaneNatPiece
    isGradedIdeal_quantumPlaneNatIdealX
    starCondition_natToInt_quantumPlaneNatPiece

end JointNonVacuity

end Papers.arxiv_2401_15631
