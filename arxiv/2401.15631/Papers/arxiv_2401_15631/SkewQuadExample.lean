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
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Non-Commutative Strictly Semi-Graded Schematic Ring Witness (`SkewQuadRing`)

Concrete intended-domain witness for Theorem 3.14 (`\label{Smith2003Theorem3.2Generalization}`) of
Andrés Chacón, María Camila Ramírez, and Armando Reyes, *Maps between schematic semi-graded rings*
(`arXiv:2401.15631v1`):

- `SkewQuadRing`, the skew quadratic extension $\mathbb{Q}[x][z][w;\sigma]/(w^2 - z)$ where
  $\sigma(x) = -x$ and $\sigma(z) = z$: a positively semi-graded, left Noetherian, non-commutative
  schematic semi-graded ring (`isSchematicRing_skewQuadPiece`) that is strictly not
  $\mathbb{Z}$-graded (`skewQuadPiece_not_graded`, since $w \in R_1$ while
  $w^2 = z \in R_1 \setminus R_2$), together with the principal two-sided ideal $J = (x)$
  (`skewQuadIdealX`) satisfying compatibility (`isCompatibleSGIdeal_skewQuadIdealX`) and
  condition `(*)` (`skewQuadIdealX_star_condition`).
-/

@[expose] public section

namespace Papers.arxiv_2401_15631

open DirectSum OreLocalization
open scoped Pointwise

section SkewQuadWitness

/-- `2 × 2` matrix over `BasePoly` representing `a + b w` in `ℚ[x][z][w; σ]/(w^2 - z)`. -/
noncomputable def skewQuadMat (a b : BasePoly) : Matrix (Fin 2) (Fin 2) BasePoly :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b * zBase)
    else (if j = 0 then skewBaseEquiv b else skewBaseEquiv a)

/-- The subring of `2 × 2` matrices over `BasePoly` isomorphic to `ℚ[x][z][w; σ]/(w^2 - z)`. -/
noncomputable def skewQuadSubring : Subring (Matrix (Fin 2) (Fin 2) BasePoly) where
  carrier := {M | ∃ a b : BasePoly, M = skewQuadMat a b}
  one_mem' := ⟨1, 0, by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [skewQuadMat]⟩
  zero_mem' := ⟨0, 0, by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [skewQuadMat]⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [skewQuadMat, add_mul, map_add]
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [skewQuadMat, neg_mul, map_neg]
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ + b₁ * skewBaseEquiv b₂ * zBase, a₁ * b₂ + b₁ * skewBaseEquiv a₂, ?_⟩
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [skewQuadMat, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] <;> ring

/-- Skew quadratic extension `ℚ[x][z][w; σ]/(w^2 - z)` where `σ(x) = -x` and `σ(z) = z`. -/
noncomputable abbrev SkewQuadRing := skewQuadSubring

/-- Construct `a + b w` in `SkewQuadRing`. -/
noncomputable def SkewQuadRing.mk (a b : BasePoly) : SkewQuadRing :=
  ⟨skewQuadMat a b, a, b, rfl⟩

/-- Constant coefficient `a` in `a + b w`. -/
def SkewQuadRing.fst (p : SkewQuadRing) : BasePoly := p.1 0 0

/-- Coefficient `b` of `w` in `a + b w`. -/
noncomputable def SkewQuadRing.snd (p : SkewQuadRing) : BasePoly := skewBaseEquiv (p.1 1 0)

@[simp] theorem skewQuad_mk_fst (a b : BasePoly) :
    SkewQuadRing.fst (SkewQuadRing.mk a b) = a := by
  simp [SkewQuadRing.mk, SkewQuadRing.fst, skewQuadMat]

@[simp] theorem skewQuad_mk_snd (a b : BasePoly) :
    SkewQuadRing.snd (SkewQuadRing.mk a b) = b := by
  simp [SkewQuadRing.mk, SkewQuadRing.snd, skewQuadMat]

@[ext] theorem skewQuad_ext {p q : SkewQuadRing}
    (h1 : SkewQuadRing.fst p = SkewQuadRing.fst q)
    (h2 : SkewQuadRing.snd p = SkewQuadRing.snd q) : p = q := by
  rcases p with ⟨M, a, b, rfl⟩; rcases q with ⟨N, c, d, rfl⟩
  simp only [SkewQuadRing.fst, SkewQuadRing.snd, skewQuadMat, Matrix.of_apply, ↓reduceIte,
    one_ne_zero, skewBaseEquiv_involutive] at h1 h2
  subst h1; subst h2; rfl

@[simp] theorem skewQuad_zero_fst : SkewQuadRing.fst (0 : SkewQuadRing) = 0 := by
  simp [SkewQuadRing.fst]
@[simp] theorem skewQuad_zero_snd : SkewQuadRing.snd (0 : SkewQuadRing) = 0 := by
  simp [SkewQuadRing.snd]
@[simp] theorem skewQuad_one_fst : SkewQuadRing.fst (1 : SkewQuadRing) = 1 := by
  simp [SkewQuadRing.fst]
@[simp] theorem skewQuad_one_snd : SkewQuadRing.snd (1 : SkewQuadRing) = 0 := by
  simp [SkewQuadRing.snd]
@[simp] theorem skewQuad_add_fst (p q : SkewQuadRing) :
    SkewQuadRing.fst (p + q) = SkewQuadRing.fst p + SkewQuadRing.fst q := by
  simp [SkewQuadRing.fst]
@[simp] theorem skewQuad_add_snd (p q : SkewQuadRing) :
    SkewQuadRing.snd (p + q) = SkewQuadRing.snd p + SkewQuadRing.snd q := by
  simp [SkewQuadRing.snd]
@[simp] theorem skewQuad_neg_fst (p : SkewQuadRing) :
    SkewQuadRing.fst (-p) = -SkewQuadRing.fst p := by
  simp [SkewQuadRing.fst]
@[simp] theorem skewQuad_neg_snd (p : SkewQuadRing) :
    SkewQuadRing.snd (-p) = -SkewQuadRing.snd p := by
  simp [SkewQuadRing.snd]
@[simp] theorem skewQuad_sub_fst (p q : SkewQuadRing) :
    SkewQuadRing.fst (p - q) = SkewQuadRing.fst p - SkewQuadRing.fst q := by
  simp [SkewQuadRing.fst]
@[simp] theorem skewQuad_sub_snd (p q : SkewQuadRing) :
    SkewQuadRing.snd (p - q) = SkewQuadRing.snd p - SkewQuadRing.snd q := by
  simp [SkewQuadRing.snd]
@[simp] theorem skewQuad_mul_fst (p q : SkewQuadRing) :
    SkewQuadRing.fst (p * q) =
      SkewQuadRing.fst p * SkewQuadRing.fst q +
        SkewQuadRing.snd p * skewBaseEquiv (SkewQuadRing.snd q) * zBase := by
  rcases p with ⟨M, a, b, rfl⟩; rcases q with ⟨N, c, d, rfl⟩
  simp [SkewQuadRing.fst, SkewQuadRing.snd, skewQuadMat, Matrix.mul_apply, Fin.sum_univ_two]
  ring
@[simp] theorem skewQuad_mul_snd (p q : SkewQuadRing) :
    SkewQuadRing.snd (p * q) =
      SkewQuadRing.fst p * SkewQuadRing.snd q +
        SkewQuadRing.snd p * skewBaseEquiv (SkewQuadRing.fst q) := by
  rcases p with ⟨M, a, b, rfl⟩; rcases q with ⟨N, c, d, rfl⟩
  simp [SkewQuadRing.fst, SkewQuadRing.snd, skewQuadMat, Matrix.mul_apply, Fin.sum_univ_two,
    map_add, map_mul]
  ring

noncomputable instance instModuleBasePolySkewQuadRing : Module BasePoly SkewQuadRing where
  smul a p := SkewQuadRing.mk (a * SkewQuadRing.fst p) (a * SkewQuadRing.snd p)
  one_smul p := by dsimp only [HSMul.hSMul, SMul.smul]; apply skewQuad_ext <;> simp
  mul_smul a b p := by
    dsimp only [HSMul.hSMul, SMul.smul]; apply skewQuad_ext <;> simp [mul_assoc]
  smul_zero a := by dsimp only [HSMul.hSMul, SMul.smul]; apply skewQuad_ext <;> simp
  smul_add a p q := by
    dsimp only [HSMul.hSMul, SMul.smul]; apply skewQuad_ext <;> simp [mul_add]
  add_smul a b p := by
    dsimp only [HSMul.hSMul, SMul.smul]; apply skewQuad_ext <;> simp [add_mul]
  zero_smul p := by dsimp only [HSMul.hSMul, SMul.smul]; apply skewQuad_ext <;> simp

@[simp] theorem skewQuad_smul_fst (a : BasePoly) (p : SkewQuadRing) :
    SkewQuadRing.fst (a • p) = a * SkewQuadRing.fst p := by
  change SkewQuadRing.fst (SkewQuadRing.mk (a * SkewQuadRing.fst p) (a * SkewQuadRing.snd p)) =
    a * SkewQuadRing.fst p
  simp

@[simp] theorem skewQuad_smul_snd (a : BasePoly) (p : SkewQuadRing) :
    SkewQuadRing.snd (a • p) = a * SkewQuadRing.snd p := by
  change SkewQuadRing.snd (SkewQuadRing.mk (a * SkewQuadRing.fst p) (a * SkewQuadRing.snd p)) =
    a * SkewQuadRing.snd p
  simp

theorem skewQuad_smul_eq_mul (a : BasePoly) (p : SkewQuadRing) :
    a • p = SkewQuadRing.mk a 0 * p := by
  apply skewQuad_ext <;> simp

/-- `SkewQuadRing` is left Noetherian since it is a finitely generated module over the
Noetherian bivariate polynomial ring `BasePoly = ℚ[x][z]`. -/
theorem isNoetherianRing_skewQuadRing : IsNoetherianRing SkewQuadRing :=
  isNoetherianRing_of_pairBasePoly SkewQuadRing.mk SkewQuadRing.fst SkewQuadRing.snd
    (fun _ ↦ by apply skewQuad_ext <;> simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    (fun a p ↦ ⟨⟨by simp, by simp⟩, skewQuad_smul_eq_mul a p⟩)

/-- `SkewQuadRing` is non-commutative: `w * x = -x * w ≠ x * w`. -/
theorem skewQuadRing_not_comm : ∃ a b : SkewQuadRing, a * b ≠ b * a := by
  refine ⟨SkewQuadRing.mk 0 1, SkewQuadRing.mk xBase 0, fun h ↦ ?_⟩
  have hsnd := congrArg SkewQuadRing.snd h
  simp only [skewQuad_mul_snd, skewQuad_mk_fst, skewQuad_mk_snd, zero_mul, one_mul,
    skewBaseEquiv_xBase, zero_add, add_zero, mul_one] at hsnd
  have hc := congrArg (fun p : BasePoly ↦ (p.coeff 0).coeff 1) hsnd
  rw [xBase_def] at hc
  simp at hc
  norm_num at hc

/-- The `n`-th homogeneous piece of `SkewQuadRing`, consisting of pairs `(a, b)` where `a` has
total `(x, z)`-degree `n` and `b` has total `(x, z)`-degree `n - 1`. -/
def skewQuadPiece (n : ℤ) : AddSubgroup SkewQuadRing where
  carrier := {p : SkewQuadRing |
    SkewQuadRing.fst p ∈ basePiece n ∧ SkewQuadRing.snd p ∈ basePiece (n - 1)}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, skewQuad_add_fst, skewQuad_add_snd]
    exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  neg_mem' ha := by
    simp only [Set.mem_ofPred_eq, skewQuad_neg_fst, skewQuad_neg_snd]
    exact ⟨neg_mem ha.1, neg_mem ha.2⟩

@[simp] theorem mem_skewQuadPiece_iff {n : ℤ} {p : SkewQuadRing} :
    p ∈ skewQuadPiece n ↔
      SkewQuadRing.fst p ∈ basePiece n ∧ SkewQuadRing.snd p ∈ basePiece (n - 1) := Iff.rfl

noncomputable instance instDecompositionSkewQuadPiece :
    DirectSum.Decomposition skewQuadPiece :=
  decompositionPairPiece SkewQuadRing.mk SkewQuadRing.fst SkewQuadRing.snd
    (fun _ _ h1 h2 ↦ skewQuad_ext h1 h2) (by apply skewQuad_ext <;> simp)
    (fun _ _ _ _ ↦ by apply skewQuad_ext <;> simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) skewQuadPiece (fun _ _ ↦ Iff.rfl)

theorem isPositivelySemiGraded_skewQuadPiece : IsPositivelySemiGraded skewQuadPiece := by
  intro n hn
  refine le_bot_iff.mp fun p ⟨hp1, hp2⟩ ↦ ?_
  rw [basePiece_eq_bot_of_neg hn] at hp1
  rw [basePiece_eq_bot_of_neg (by omega)] at hp2
  apply skewQuad_ext
  · exact (AddSubgroup.mem_bot.mp hp1).trans skewQuad_zero_fst.symm
  · exact (AddSubgroup.mem_bot.mp hp2).trans skewQuad_zero_snd.symm

theorem isSemiGradedRing_skewQuadPiece : IsSemiGradedRing skewQuadPiece := by
  refine ⟨⟨by simp [one_mem_basePiece_zero], by simp⟩, fun m n p hp q hq ↦ ?_⟩
  have h1 : SkewQuadRing.mk (SkewQuadRing.fst p * SkewQuadRing.fst q)
      (SkewQuadRing.fst p * SkewQuadRing.snd q +
        SkewQuadRing.snd p * skewBaseEquiv (SkewQuadRing.fst q)) ∈ skewQuadPiece (m + n) := by
    refine ⟨by simp [mul_mem_basePiece hp.1 hq.1], ?_⟩
    simp only [skewQuad_mk_snd]
    refine add_mem ?_ ?_
    · exact (show m + (n - 1) = m + n - 1 by omega) ▸ mul_mem_basePiece hp.1 hq.2
    · exact (show (m - 1) + n = m + n - 1 by omega) ▸
        mul_mem_basePiece hp.2 (skewBaseEquiv_mem_basePiece hq.1)
  have h2 : SkewQuadRing.mk
      (SkewQuadRing.snd p * skewBaseEquiv (SkewQuadRing.snd q) * zBase) 0 ∈
      skewQuadPiece (m + n - 1) := by
    refine ⟨?_, by simp⟩
    simp only [skewQuad_mk_fst]
    exact (show ((m - 1) + (n - 1)) + 1 = m + n - 1 by omega) ▸
      mul_mem_basePiece (mul_mem_basePiece hp.2 (skewBaseEquiv_mem_basePiece hq.2))
        zBase_mem_basePiece_one
  have hsplit : p * q =
      SkewQuadRing.mk (SkewQuadRing.fst p * SkewQuadRing.fst q)
        (SkewQuadRing.fst p * SkewQuadRing.snd q +
          SkewQuadRing.snd p * skewBaseEquiv (SkewQuadRing.fst q)) +
        SkewQuadRing.mk
          (SkewQuadRing.snd p * skewBaseEquiv (SkewQuadRing.snd q) * zBase) 0 := by
    apply skewQuad_ext <;> simp [add_comm]
  rw [hsplit]
  exact add_mem
    (AddSubgroup.mem_iSup_of_mem (m + n) (AddSubgroup.mem_iSup_of_mem (le_refl _) h1))
    (AddSubgroup.mem_iSup_of_mem (m + n - 1) (AddSubgroup.mem_iSup_of_mem (by omega) h2))

/-- `SkewQuadRing` is strictly not `ℤ`-graded (hence not `ℕ`-graded) with respect to
`skewQuadPiece`: `w = SkewQuadRing.mk 0 1 ∈ skewQuadPiece 1`, while
`w * w = SkewQuadRing.mk zBase 0 ∈ skewQuadPiece 1` and `w * w ∉ skewQuadPiece 2`. -/
theorem skewQuadPiece_not_graded :
    ¬ (∀ m n : ℤ, ∀ a ∈ skewQuadPiece m, ∀ b ∈ skewQuadPiece n, a * b ∈ skewQuadPiece (m + n)) := by
  intro hgr
  let w : SkewQuadRing := SkewQuadRing.mk 0 1
  have hw : w ∈ skewQuadPiece 1 := ⟨by simp [w], by simp [w, one_mem_basePiece_zero]⟩
  have hww := hgr 1 1 w hw w hw
  have hcoeff := (mem_basePiece_iff.mp hww.1).2 1 0 (by decide)
  simp only [w, skewQuad_mul_fst, skewQuad_mk_fst, skewQuad_mk_snd, zero_mul, one_mul,
    map_one, zero_add] at hcoeff
  rw [zBase_def] at hcoeff
  simp at hcoeff

/-- Sign-flip automorphism `a + b w ↦ a - b w` of `SkewQuadRing`, implementing conjugation by
`s₂Skew = SkewQuadRing.mk xBase 0`. -/
noncomputable def skewQuadTwist : SkewQuadRing ≃+* SkewQuadRing where
  toFun p := SkewQuadRing.mk (SkewQuadRing.fst p) (-SkewQuadRing.snd p)
  invFun p := SkewQuadRing.mk (SkewQuadRing.fst p) (-SkewQuadRing.snd p)
  left_inv p := by apply skewQuad_ext <;> simp
  right_inv p := by apply skewQuad_ext <;> simp
  map_mul' p q := by
    apply skewQuad_ext
    · simp [map_neg]
    · simp; ring
  map_add' p q := by
    apply skewQuad_ext <;> simp [add_comm]

@[simp] theorem skewQuadTwist_apply_fst (p : SkewQuadRing) :
    SkewQuadRing.fst (skewQuadTwist p) = SkewQuadRing.fst p := by
  simp [skewQuadTwist]

@[simp] theorem skewQuadTwist_apply_snd (p : SkewQuadRing) :
    SkewQuadRing.snd (skewQuadTwist p) = -SkewQuadRing.snd p := by
  simp [skewQuadTwist]

@[simp] theorem skewQuadTwist_symm_apply_fst (p : SkewQuadRing) :
    SkewQuadRing.fst (skewQuadTwist.symm p) = SkewQuadRing.fst p := by
  change SkewQuadRing.fst (SkewQuadRing.mk (SkewQuadRing.fst p) (-SkewQuadRing.snd p)) = _
  simp

@[simp] theorem skewQuadTwist_symm_apply_snd (p : SkewQuadRing) :
    SkewQuadRing.snd (skewQuadTwist.symm p) = -SkewQuadRing.snd p := by
  change SkewQuadRing.snd (SkewQuadRing.mk (SkewQuadRing.fst p) (-SkewQuadRing.snd p)) = _
  simp

/-- Central homogeneous element `z = SkewQuadRing.mk zBase 0 ∈ (SkewQuadRing)''_1`. -/
noncomputable def s₁Skew : SkewQuadRing := SkewQuadRing.mk zBase 0

/-- Normal homogeneous element `x = SkewQuadRing.mk xBase 0 ∈ (SkewQuadRing)''_1`. -/
noncomputable def s₂Skew : SkewQuadRing := SkewQuadRing.mk xBase 0

theorem s₁Skew_mem_strictTwoSidedPiece : s₁Skew ∈ strictTwoSidedPiece skewQuadPiece 1 := by
  refine ⟨⟨⟨by simp [s₁Skew, zBase_mem_basePiece_one], by simp [s₁Skew]⟩, fun m h hh ↦ ?_⟩,
    fun m h hh ↦ ?_⟩
  · refine ⟨by simp [s₁Skew, mul_mem_basePiece zBase_mem_basePiece_one hh.1], ?_⟩
    simp only [skewQuad_mul_snd, s₁Skew, skewQuad_mk_fst, skewQuad_mk_snd, zero_mul, add_zero]
    exact (show 1 + (m - 1) = (1 + m) - 1 by omega) ▸
      mul_mem_basePiece zBase_mem_basePiece_one hh.2
  · refine ⟨?_, ?_⟩
    · simp only [skewQuad_mul_fst, s₁Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero, map_zero,
        zero_mul, add_zero]
      exact (show m + 1 = 1 + m by omega) ▸ mul_mem_basePiece hh.1 zBase_mem_basePiece_one
    · simp only [skewQuad_mul_snd, s₁Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero,
        skewBaseEquiv_zBase, zero_add]
      exact (show (m - 1) + 1 = (1 + m) - 1 by omega) ▸
        mul_mem_basePiece hh.2 zBase_mem_basePiece_one

theorem s₂Skew_mem_strictTwoSidedPiece : s₂Skew ∈ strictTwoSidedPiece skewQuadPiece 1 := by
  refine ⟨⟨⟨by simp [s₂Skew, xBase_mem_basePiece_one], by simp [s₂Skew]⟩, fun m h hh ↦ ?_⟩,
    fun m h hh ↦ ?_⟩
  · refine ⟨by simp [s₂Skew, mul_mem_basePiece xBase_mem_basePiece_one hh.1], ?_⟩
    simp only [skewQuad_mul_snd, s₂Skew, skewQuad_mk_fst, skewQuad_mk_snd, zero_mul, add_zero]
    exact (show 1 + (m - 1) = (1 + m) - 1 by omega) ▸
      mul_mem_basePiece xBase_mem_basePiece_one hh.2
  · refine ⟨?_, ?_⟩
    · simp only [skewQuad_mul_fst, s₂Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero, map_zero,
        zero_mul, add_zero]
      exact (show m + 1 = 1 + m by omega) ▸ mul_mem_basePiece hh.1 xBase_mem_basePiece_one
    · simp only [skewQuad_mul_snd, s₂Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero,
        skewBaseEquiv_xBase, mul_neg, zero_add]
      exact neg_mem ((show (m - 1) + 1 = (1 + m) - 1 by omega) ▸
        mul_mem_basePiece hh.2 xBase_mem_basePiece_one)

/-- `SkewQuadRing` is a schematic semi-graded ring (`IsSchematicRing skewQuadPiece`), covered
by the two non-trivial good left Ore sets `Submonoid.powers s₁Skew` and
`Submonoid.powers s₂Skew`. -/
theorem isSchematicRing_skewQuadPiece : IsSchematicRing skewQuadPiece := by
  refine isSchematicRingOfTwoNormalGenerators skewQuadPiece isSemiGradedRing_skewQuadPiece
    isPositivelySemiGraded_skewQuadPiece isNoetherianRing_skewQuadRing
    s₁Skew_mem_strictTwoSidedPiece s₂Skew_mem_strictTwoSidedPiece skewQuadTwist
    (fun p ↦ by
      apply skewQuad_ext
      · simp only [skewQuad_mul_fst, s₁Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero, map_zero,
          zero_mul, add_zero]; ring
      · simp only [skewQuad_mul_snd, s₁Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero,
          skewBaseEquiv_zBase, zero_mul, add_zero, zero_add]; ring)
    (fun p hp ↦ by
      have h1 := congrArg SkewQuadRing.fst hp; have h2 := congrArg SkewQuadRing.snd hp
      simp only [skewQuad_mul_fst, skewQuad_mul_snd, skewQuad_zero_fst, skewQuad_zero_snd,
        s₁Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero, map_zero, skewBaseEquiv_zBase,
        zero_mul, add_zero, zero_add, mul_eq_zero] at h1 h2
      have hz : zBase ≠ 0 := Polynomial.X_ne_zero
      apply skewQuad_ext
      · rw [skewQuad_zero_fst]; exact h1.resolve_right hz
      · rw [skewQuad_zero_snd]; exact h2.resolve_right hz)
    (fun p ↦ by
      apply skewQuad_ext
      · simp only [skewQuad_mul_fst, s₂Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero, map_zero,
          zero_mul, add_zero, skewQuadTwist_apply_fst]; ring
      · simp only [skewQuad_mul_snd, s₂Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero,
          skewBaseEquiv_xBase, mul_neg, zero_mul, add_zero, zero_add,
          skewQuadTwist_apply_snd]; ring)
    (fun p hp ↦ by
      have h1 := congrArg SkewQuadRing.fst hp; have h2 := congrArg SkewQuadRing.snd hp
      simp only [skewQuad_mul_fst, skewQuad_mul_snd, skewQuad_zero_fst, skewQuad_zero_snd,
        s₂Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero, map_zero, skewBaseEquiv_xBase,
        zero_mul, add_zero, mul_neg, zero_add, neg_eq_zero, mul_eq_zero] at h1 h2
      have hx : xBase ≠ 0 := Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
      apply skewQuad_ext
      · rw [skewQuad_zero_fst]; exact h1.resolve_right hx
      · rw [skewQuad_zero_snd]; exact h2.resolve_right hx)
    (fun m r hr ↦ ⟨⟨by simpa using hr.1.1, by simpa using neg_mem hr.1.2⟩,
      fun k h hh ↦ by
        have hinv : skewQuadTwist.symm (skewQuadTwist.symm h) = h := by
          apply skewQuad_ext <;> simp
        have hmul : skewQuadTwist.symm r * h =
            skewQuadTwist.symm (r * skewQuadTwist.symm h) := by
          rw [map_mul, hinv]
        rw [hmul]
        have hrew := hr.2 k (skewQuadTwist.symm h)
          ⟨by simpa using hh.1, by simpa using neg_mem hh.2⟩
        exact ⟨by simpa using hrew.1, by simpa [add_comm] using neg_mem hrew.2⟩⟩)
    (fun k₁ k₂ m hm q hq ↦ ?_)
  have hs₁_pow : s₁Skew ^ k₁ = SkewQuadRing.mk (zBase ^ k₁) 0 := by
    induction k₁ with
    | zero => apply skewQuad_ext <;> simp
    | succ k ih => rw [pow_succ, ih (by omega)]; apply skewQuad_ext <;> simp [s₁Skew, pow_succ]
  have hs₂_pow : s₂Skew ^ k₂ = SkewQuadRing.mk (xBase ^ k₂) 0 := by
    induction k₂ with
    | zero => apply skewQuad_ext <;> simp
    | succ k ih => rw [pow_succ, ih (by omega)]; apply skewQuad_ext <;> simp [s₂Skew, pow_succ]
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
  refine ⟨SkewQuadRing.mk a₁ b₁, SkewQuadRing.mk a₂ ((-1 : BasePoly) ^ k₂ * b₂), ?_⟩
  apply skewQuad_ext
  · rw [hs₁_pow, hs₂_pow]
    simp only [skewQuad_add_fst, skewQuad_mul_fst, skewQuad_mk_fst, skewQuad_mk_snd, map_zero,
      mul_zero, ha]
    ring
  · rw [hs₁_pow, hs₂_pow]
    simp only [skewQuad_add_snd, skewQuad_mul_snd, skewQuad_mk_fst, skewQuad_mk_snd,
      mul_zero, zero_add]
    rw [hskew_xpow, hb]
    calc b₁ * zBase ^ k₁ + b₂ * xBase ^ k₂
        = b₁ * skewBaseEquiv (zBase ^ k₁) +
            ((-1 : BasePoly) ^ k₂ * (-1 : BasePoly) ^ k₂) * (b₂ * xBase ^ k₂) := by
            rw [map_pow, skewBaseEquiv_zBase, hsign, one_mul]
      _ = b₁ * skewBaseEquiv (zBase ^ k₁) +
            (-1 : BasePoly) ^ k₂ * b₂ * ((-1 : BasePoly) ^ k₂ * xBase ^ k₂) := by ring

/-- Principal two-sided ideal `J = (x)` of `SkewQuadRing` generated by `s₂Skew`. -/
noncomputable def skewQuadIdealX : TwoSidedIdeal SkewQuadRing :=
  TwoSidedIdeal.span {s₂Skew}

theorem mem_skewQuadIdealX_iff (p : SkewQuadRing) :
    p ∈ skewQuadIdealX ↔ ∃ u v : BasePoly, p = SkewQuadRing.mk (xBase * u) (xBase * v) := by
  let L : TwoSidedIdeal SkewQuadRing :=
    TwoSidedIdeal.mk'
      {q : SkewQuadRing | ∃ u v : BasePoly, q = SkewQuadRing.mk (xBase * u) (xBase * v)}
      ⟨0, 0, by apply skewQuad_ext <;> simp⟩
      (fun ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩ ↦
        ⟨u₁ + u₂, v₁ + v₂, by
          apply skewQuad_ext
          · simp only [skewQuad_add_fst, h₁, h₂, skewQuad_mk_fst, mul_add]
          · simp only [skewQuad_add_snd, h₁, h₂, skewQuad_mk_snd, mul_add]⟩)
      (fun ⟨u, v, h⟩ ↦ ⟨-u, -v, by
        apply skewQuad_ext
        · simp only [skewQuad_neg_fst, h, skewQuad_mk_fst, mul_neg]
        · simp only [skewQuad_neg_snd, h, skewQuad_mk_snd, mul_neg]⟩)
      (fun {a _} ⟨u, v, h⟩ ↦
        ⟨SkewQuadRing.fst a * u - SkewQuadRing.snd a * skewBaseEquiv v * zBase,
         SkewQuadRing.fst a * v - SkewQuadRing.snd a * skewBaseEquiv u, by
          apply skewQuad_ext
          · simp only [skewQuad_mul_fst, h, skewQuad_mk_fst, skewQuad_mk_snd, map_mul,
              skewBaseEquiv_xBase]; ring
          · simp only [skewQuad_mul_snd, h, skewQuad_mk_fst, skewQuad_mk_snd, map_mul,
              skewBaseEquiv_xBase]; ring⟩)
      (fun {_ a} ⟨u, v, h⟩ ↦
        ⟨u * SkewQuadRing.fst a + v * skewBaseEquiv (SkewQuadRing.snd a) * zBase,
         u * SkewQuadRing.snd a + v * skewBaseEquiv (SkewQuadRing.fst a), by
          apply skewQuad_ext
          · simp only [skewQuad_mul_fst, h, skewQuad_mk_fst, skewQuad_mk_snd]; ring
          · simp only [skewQuad_mul_snd, h, skewQuad_mk_fst, skewQuad_mk_snd]; ring⟩)
  have hL_mem : ∀ q : SkewQuadRing,
      q ∈ L ↔ ∃ u v : BasePoly, q = SkewQuadRing.mk (xBase * u) (xBase * v) :=
    fun q ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ q
  have hEq : skewQuadIdealX = L := by
    apply le_antisymm
    · rw [skewQuadIdealX, TwoSidedIdeal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, hL_mem]
      exact ⟨1, 0, by apply skewQuad_ext <;> simp [s₂Skew]⟩
    · intro q hq
      rcases (hL_mem q).mp hq with ⟨u, v, rfl⟩
      have hprod : SkewQuadRing.mk (xBase * u) (xBase * v) = s₂Skew * SkewQuadRing.mk u v := by
        apply skewQuad_ext <;> simp [s₂Skew]
      rw [hprod]
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton _))
  rw [hEq, hL_mem]

theorem decompose_skewQuadPiece_fst (p : SkewQuadRing) (k : ℤ) :
    SkewQuadRing.fst (DirectSum.decompose skewQuadPiece p k : SkewQuadRing) =
      baseComp k (SkewQuadRing.fst p) := by
  classical
  let d := DirectSum.decompose skewQuadPiece p
  have hsum : ∑ i ∈ d.support, SkewQuadRing.fst (d i : SkewQuadRing) = SkewQuadRing.fst p := by
    have hp := DirectSum.sum_support_decompose skewQuadPiece p
    have hfst : ∀ s : Finset ℤ,
        SkewQuadRing.fst (∑ i ∈ s, (d i : SkewQuadRing)) =
          ∑ i ∈ s, SkewQuadRing.fst (d i : SkewQuadRing) := fun s ↦ by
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
  · have hdk0 : (d k : SkewQuadRing) = 0 := by
      have : d k = 0 := DFinsupp.notMem_support_iff.mp hk
      rw [this, ZeroMemClass.coe_zero]
    rw [hdk0, skewQuad_zero_fst]
    exact (Finset.sum_eq_zero fun i hi ↦
      baseComp_of_mem_ne (d i).2.1 (fun (hik : i = k) ↦ hk (hik ▸ hi))).symm

theorem decompose_skewQuadPiece_snd (p : SkewQuadRing) (k : ℤ) :
    SkewQuadRing.snd (DirectSum.decompose skewQuadPiece p k : SkewQuadRing) =
      baseComp (k - 1) (SkewQuadRing.snd p) := by
  classical
  let d := DirectSum.decompose skewQuadPiece p
  have hsum : ∑ i ∈ d.support, SkewQuadRing.snd (d i : SkewQuadRing) = SkewQuadRing.snd p := by
    have hp := DirectSum.sum_support_decompose skewQuadPiece p
    have hsnd : ∀ s : Finset ℤ,
        SkewQuadRing.snd (∑ i ∈ s, (d i : SkewQuadRing)) =
          ∑ i ∈ s, SkewQuadRing.snd (d i : SkewQuadRing) := fun s ↦ by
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
  · have hdk0 : (d k : SkewQuadRing) = 0 := by
      have : d k = 0 := DFinsupp.notMem_support_iff.mp hk
      rw [this, ZeroMemClass.coe_zero]
    rw [hdk0, skewQuad_zero_snd]
    exact (Finset.sum_eq_zero fun i hi ↦
      baseComp_of_mem_ne (d i).2.2
        (fun (hik : i - 1 = k - 1) ↦ hk ((sub_left_inj.mp hik) ▸ hi))).symm

theorem isSemiGradedIdeal_skewQuadIdealX : IsSemiGradedIdeal skewQuadPiece skewQuadIdealX := by
  intro k p hp
  rw [mem_skewQuadIdealX_iff] at hp ⊢
  rcases hp with ⟨u, v, rfl⟩
  refine ⟨baseComp (k - 1) u, baseComp (k - 2) v, ?_⟩
  apply skewQuad_ext
  · rw [decompose_skewQuadPiece_fst]
    simp only [skewQuad_mk_fst]
    exact baseComp_xBase_mul k u
  · rw [decompose_skewQuadPiece_snd]
    simp only [skewQuad_mk_snd]
    have hdeg : (k - 1) - 1 = k - 2 := by ring
    rw [baseComp_xBase_mul (k - 1) v, hdeg]

/-- `skewQuadIdealX` is a compatible semi-graded two-sided ideal of `SkewQuadRing`. -/
theorem isCompatibleSGIdeal_skewQuadIdealX :
    IsCompatibleSGIdeal skewQuadPiece skewQuadIdealX := by
  refine ⟨isSemiGradedIdeal_skewQuadIdealX, fun k ↦ le_antisymm ?_
    (map_strictRightPiece_le skewQuadPiece skewQuadIdealX k)⟩
  rintro a_bar ⟨⟨r, hr, rfl⟩, hright⟩
  let b₁ : BasePoly := (SkewQuadRing.snd r).sum fun i q ↦
    Polynomial.monomial i (q.sum fun j c ↦ if j = 0 then 0 else Polynomial.monomial (j - 1) c)
  let b₀ : BasePoly := (SkewQuadRing.snd r).sum fun i q ↦
    Polynomial.monomial i (Polynomial.C (q.coeff 0))
  have hb₀_coeff : ∀ i j : ℕ, (b₀.coeff i).coeff j =
      if j = 0 then ((SkewQuadRing.snd r).coeff i).coeff 0 else 0 := fun i j ↦ by
    dsimp only [b₀]
    rw [Polynomial.sum_def, coeff_finset_sum]
    by_cases hi : i ∈ (SkewQuadRing.snd r).support
    · rw [Finset.sum_eq_single i
        (fun i' _ hii ↦ by simp [Polynomial.coeff_monomial, hii])
        (fun hnot ↦ absurd hi hnot), Polynomial.coeff_monomial_same, Polynomial.coeff_C]
    · rw [Finset.sum_eq_zero (fun i' hi' ↦ by
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with hii
        · exact absurd (hii ▸ hi') hi
        · rfl),
        Polynomial.coeff_zero, Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero,
        ite_self]
  have hb₁_coeff : ∀ i j : ℕ, (b₁.coeff i).coeff j = ((SkewQuadRing.snd r).coeff i).coeff (j + 1) :=
      fun i j ↦ by
    dsimp only [b₁]
    rw [Polynomial.sum_def, coeff_finset_sum]
    by_cases hi : i ∈ (SkewQuadRing.snd r).support
    · rw [Finset.sum_eq_single i
        (fun i' _ hii ↦ by simp [Polynomial.coeff_monomial, hii])
        (fun hnot ↦ absurd hi hnot), Polynomial.coeff_monomial_same,
        Polynomial.sum_def, coeff_finset_sum]
      by_cases hj1 : j + 1 ∈ ((SkewQuadRing.snd r).coeff i).support
      · rw [Finset.sum_eq_single (j + 1)
          (fun m _ hm ↦ by
            split_ifs with hm0
            · exact Polynomial.coeff_zero _
            · simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
              split_ifs with hmj
              · omega
              · rfl)
          (fun hnot ↦ absurd hj1 hnot), ite_eq_right_iff.mpr (by omega),
          Nat.add_sub_cancel, Polynomial.coeff_monomial_same]
      · rw [Polynomial.notMem_support_iff.mp hj1]
        exact Finset.sum_eq_zero fun m hm ↦ by
          split_ifs with hm0
          · exact Polynomial.coeff_zero _
          · simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
            split_ifs with hmj
            · exact absurd ((show m = j + 1 by omega) ▸ hm) hj1
            · rfl
    · rw [Finset.sum_eq_zero (fun i' hi' ↦ by
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with hii
        · exact absurd (hii ▸ hi') hi
        · rfl),
        Polynomial.coeff_zero, Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero]
  have hb_split : SkewQuadRing.snd r = xBase * b₁ + b₀ := by
    ext i j
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hb₀_coeff]
    have hmul : ((xBase * b₁).coeff i).coeff j =
        if j = 0 then 0 else (b₁.coeff i).coeff (j - 1) := by
      rw [xBase_def]
      rcases j with _ | j <;> simp [Polynomial.C_mul']
    rw [hmul, hb₁_coeff]
    rcases j with _ | j <;> simp
  have hb₀_mem : b₀ ∈ basePiece (k - 1) := by
    rcases mem_basePiece_iff.mp hr.2 with ⟨hk1, hhom⟩
    refine ⟨fun hk ↦ ?_, fun i j hij ↦ ?_⟩
    · ext i j; rw [hb₀_coeff, hk1 hk]; simp
    · rw [hb₀_coeff]
      split_ifs with hj0
      · subst hj0; exact hhom i 0 hij
      · rfl
  let r' : SkewQuadRing := SkewQuadRing.mk (SkewQuadRing.fst r) b₀
  have hrr' : skewQuadIdealX.ringCon.mk' r' = skewQuadIdealX.ringCon.mk' r := by
    apply skewQuadIdealX.ringCon.eq.mpr
    rw [skewQuadIdealX.rel_iff, mem_skewQuadIdealX_iff]
    refine ⟨0, -b₁, ?_⟩
    apply skewQuad_ext
    · simp [r']
    · simp [r', hb_split]
  have hb₀_zero : b₀ = 0 := by
    let w : SkewQuadRing := SkewQuadRing.mk 0 1
    have hw : w ∈ skewQuadPiece 1 := by
      refine ⟨by simp [w], ?_⟩
      simp only [w, skewQuad_mk_snd, sub_self]
      exact one_mem_basePiece_zero
    have hprod := hright 1 (skewQuadIdealX.ringCon.mk' w) ⟨w, hw, rfl⟩
    change skewQuadIdealX.ringCon.mk' r * skewQuadIdealX.ringCon.mk' w ∈
      quotientRingPiece skewQuadPiece skewQuadIdealX (k + 1) at hprod
    rw [← hrr', ← map_mul skewQuadIdealX.ringCon.mk' r' w] at hprod
    rcases hprod with ⟨y, hy, hy_eq⟩
    have hy_sub : r' * w - y ∈ skewQuadIdealX := by
      have h1 := (skewQuadIdealX.rel_iff (r' * w) y).mp
        (skewQuadIdealX.ringCon.eq.mp hy_eq.symm)
      simpa using h1
    have hcomp_k : (DirectSum.decompose skewQuadPiece (r' * w - y) k : SkewQuadRing) ∈
        skewQuadIdealX := isSemiGradedIdeal_skewQuadIdealX k hy_sub
    have hrw_split : r' * w =
        SkewQuadRing.mk 0 (SkewQuadRing.fst r') + SkewQuadRing.mk (b₀ * zBase) 0 := by
      apply skewQuad_ext <;> simp [r', w]
    have hmem_k1 : SkewQuadRing.mk 0 (SkewQuadRing.fst r') ∈ skewQuadPiece (k + 1) :=
      ⟨by simp, by simpa [r'] using hr.1⟩
    have hmem_k : SkewQuadRing.mk (b₀ * zBase) 0 ∈ skewQuadPiece k := by
      refine ⟨?_, by simp⟩
      simp only [skewQuad_mk_fst]
      exact (show (k - 1) + 1 = k by omega) ▸ mul_mem_basePiece hb₀_mem zBase_mem_basePiece_one
    have hdec_rw : (DirectSum.decompose skewQuadPiece (r' * w) k : SkewQuadRing) =
        SkewQuadRing.mk (b₀ * zBase) 0 := by
      rw [hrw_split, DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add,
        DirectSum.decompose_of_mem_ne skewQuadPiece hmem_k1 (by omega),
        DirectSum.decompose_of_mem_same skewQuadPiece hmem_k, zero_add]
    have hdec_y : (DirectSum.decompose skewQuadPiece y k : SkewQuadRing) = 0 := by
      rw [DirectSum.decompose_of_mem_ne skewQuadPiece hy (by omega)]
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroup.coe_sub, hdec_rw, hdec_y,
      sub_zero, mem_skewQuadIdealX_iff] at hcomp_k
    rcases hcomp_k with ⟨u, _, hu⟩
    have hfst := congrArg SkewQuadRing.fst hu
    simp only [skewQuad_mk_fst] at hfst
    ext i j
    rw [hb₀_coeff, Polynomial.coeff_zero, Polynomial.coeff_zero]
    split_ifs with hj0
    · subst hj0
      have h1 := congrArg (fun p : BasePoly ↦ (p.coeff (i + 1)).coeff 0) hfst
      rw [zBase_def, xBase_def] at h1
      simp [Polynomial.C_mul'] at h1
      have h2 := hb₀_coeff i 0
      simp only [↓reduceIte] at h2
      linarith
    · rfl
  refine ⟨r', ⟨⟨by simpa [r'] using hr.1, by simpa [r'] using hb₀_mem⟩, fun m h hh ↦ ?_⟩, hrr'⟩
  have hmul : r' * h =
      SkewQuadRing.mk (SkewQuadRing.fst r * SkewQuadRing.fst h)
        (SkewQuadRing.fst r * SkewQuadRing.snd h) := by
    apply skewQuad_ext <;> simp [r', hb₀_zero]
  rw [hmul]
  refine ⟨by simp [mul_mem_basePiece hr.1 hh.1], ?_⟩
  simp only [skewQuad_mk_snd]
  exact (show k + (m - 1) = (k + m) - 1 by omega) ▸ mul_mem_basePiece hr.1 hh.2

/-- `skewQuadIdealX` satisfies the Artin-Rees / compatibility condition `(*)`. -/
theorem skewQuadIdealX_star_condition :
    ∀ n t : ℕ, ∀ x ∈ (skewQuadIdealX : Set SkewQuadRing) ∩
      (((tailTwoSidedIdeal skewQuadPiece t) ^ n : TwoSidedIdeal SkewQuadRing) :
        Set SkewQuadRing),
      ∃ n_x t_x : ℕ, ∀ a ∈ (tailTwoSidedIdeal skewQuadPiece t_x) ^ n_x,
        a * x ∈ ((skewQuadIdealX * (tailTwoSidedIdeal skewQuadPiece t) ^ n :
          TwoSidedIdeal SkewQuadRing) : Set SkewQuadRing) := by
  intro n t x ⟨hxJ, _⟩
  refine ⟨n, t, fun a ha ↦ ?_⟩
  rcases (mem_skewQuadIdealX_iff x).mp hxJ with ⟨u, v, rfl⟩
  have hx_eq : SkewQuadRing.mk (xBase * u) (xBase * v) = s₂Skew * SkewQuadRing.mk u v := by
    apply skewQuad_ext <;> simp [s₂Skew]
  have hcomm_a : a * s₂Skew = s₂Skew * skewQuadTwist a := by
    apply skewQuad_ext
    · simp only [skewQuad_mul_fst, s₂Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero, map_zero,
        zero_mul, add_zero, skewQuadTwist_apply_fst]; ring
    · simp only [skewQuad_mul_snd, s₂Skew, skewQuad_mk_fst, skewQuad_mk_snd, mul_zero,
        skewBaseEquiv_xBase, mul_neg, zero_mul, add_zero, zero_add, skewQuadTwist_apply_snd]; ring
  rw [hx_eq, ← mul_assoc, hcomm_a, mul_assoc]
  have htwist_mem : skewQuadTwist a ∈ (tailTwoSidedIdeal skewQuadPiece t) ^ n :=
    ringEquiv_mem_tailTwoSidedIdeal_pow skewQuadPiece skewQuadTwist
      (fun _ p hp ↦ ⟨by simpa using hp.1, by simpa using neg_mem hp.2⟩) t n ha
  exact TwoSidedIdeal.mul_mem_mul
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    (TwoSidedIdeal.mul_mem_right _ _ (SkewQuadRing.mk u v) htwist_mem)

end SkewQuadWitness

end Papers.arxiv_2401_15631
