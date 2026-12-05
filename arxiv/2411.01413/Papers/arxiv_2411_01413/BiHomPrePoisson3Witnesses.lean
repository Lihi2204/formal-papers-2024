module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomPrePoisson3Ops

import PaperLib.Algebra.DirectSum.GradedExtension
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# Section 4 Non-Degenerate Witnesses for Noncommutative 3-BiHom-Pre-Poisson Color Algebras

Explicit non-degenerate `(ℤ × ℤ)`-graded `K`-witnesses over any characteristic-zero field `K` and
non-symmetric commutation factor `CommutationFactor.skewExpIntProd 2` inhabiting:
- the Yau twisting theorem `NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist`
  (`main.tex` lines 1139–1171),
- the repaired weight-zero Rota–Baxter corollary `NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter`
  (`main.tex` lines 1250–1252), and
- the genuine `V ≠ g` Kupershmidt theorem `NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt`
  (`main.tex` lines 1207–1249)

from Section 4 of Othmen Ncib and Sergei Silvestrov (`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.exists_nontrivial_noncommPrePoisson3_twist_witness`.
- `Papers.arxiv_2411_01413.exists_nontrivial_noncommBiHomPrePoisson3_rotaBaxter_witness`.
- `Papers.arxiv_2411_01413.exists_nontrivial_noncommBiHomPrePoisson3_kupershmidt_witness`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 4, lines 1139–1252):
  witnesses for `NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist`, `ofKupershmidt`, and
  `ofRotaBaxter`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

section Witness

private def witPPStdVec (K : Type*) [Field K] (i : Fin 6) : Fin 6 → K :=
  Pi.single i 1

private lemma witPPStdVec_apply {K : Type*} [Field K] (i l : Fin 6) :
    witPPStdVec K i l = if i = l then 1 else 0 := by
  simp [witPPStdVec, Pi.single_apply, eq_comm]

private def witPPDeg : Fin 6 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (2, 2)
  | 4 => (0, 0)
  | 5 => (0, 0)

private def witPPGrading (K : Type*) [Field K] (a : ℤ × ℤ) : Submodule K (Fin 6 → K) :=
  Submodule.span K (witPPStdVec K '' {i | witPPDeg i = a})

private lemma witPPStdVec_mem {K : Type*} [Field K] (i : Fin 6) :
    witPPStdVec K i ∈ witPPGrading K (witPPDeg i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

private theorem witPPGrading_isInternal (K : Type*) [Field K] :
    DirectSum.IsInternal (witPPGrading K) := by
  have h := (_root_.Pi.basisFun K (Fin 6)).isInternal_span_image_fiber witPPDeg
  have hfam : (fun a : ℤ × ℤ ↦
      Submodule.span K (_root_.Pi.basisFun K (Fin 6) '' {i | witPPDeg i = a})) =
      witPPGrading K := by
    funext a; simp only [witPPGrading]; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, _root_.Pi.basisFun_apply]
    rfl
  rwa [hfam] at h

private lemma mem_witPPGrading_zero_coords {K : Type*} [Field K]
    {a : ℤ × ℤ} {w : Fin 6 → K} (hw : w ∈ witPPGrading K a) :
    (a ≠ (1, 0) → w 0 = 0) ∧
    (a ≠ (0, 1) → w 1 = 0) ∧
    (a ≠ (1, 1) → w 2 = 0) ∧
    (a ≠ (0, 0) → w 4 = 0 ∧ w 5 = 0) := by
  refine Submodule.span_induction
    (p := fun w' _ ↦
      (a ≠ (1, 0) → w' 0 = 0) ∧
      (a ≠ (0, 1) → w' 1 = 0) ∧
      (a ≠ (1, 1) → w' 2 = 0) ∧
      (a ≠ (0, 0) → w' 4 = 0 ∧ w' 5 = 0))
    ?_ (by simp)
    (fun u v _ _ hu hv ↦ by
      refine ⟨fun h ↦ by simp [hu.1 h, hv.1 h], fun h ↦ by simp [hu.2.1 h, hv.2.1 h],
        fun h ↦ by simp [hu.2.2.1 h, hv.2.2.1 h],
        fun h ↦ ⟨by simp [(hu.2.2.2 h).1, (hv.2.2.2 h).1],
          by simp [(hu.2.2.2 h).2, (hv.2.2.2 h).2]⟩⟩)
    (fun r u _ hu ↦ by
      refine ⟨fun h ↦ by simp [hu.1 h], fun h ↦ by simp [hu.2.1 h],
        fun h ↦ by simp [hu.2.2.1 h],
        fun h ↦ ⟨by simp [(hu.2.2.2 h).1], by simp [(hu.2.2.2 h).2]⟩⟩) hw
  rintro _ ⟨i, (hi : witPPDeg i = a), rfl⟩
  subst hi
  fin_cases i <;> simp [witPPStdVec_apply, witPPDeg]

private def witPPVec3 {K : Type*} [Field K] (c3 : K) (l : Fin 6) : K :=
  if l = 3 then c3 else 0

private lemma witPPVec3_add {K : Type*} [Field K] (a b : K) :
    witPPVec3 a + witPPVec3 b = witPPVec3 (a + b) := by
  funext l; fin_cases l <;> simp [witPPVec3]

private lemma witPPVec3_smul {K : Type*} [Field K] (r a : K) :
    r • witPPVec3 a = witPPVec3 (r * a) := by
  funext l; fin_cases l <;> simp [witPPVec3]

private def witPPVec45 {K : Type*} [Field K] (c4 c5 : K) (l : Fin 6) : K :=
  if l = 4 then c4 else if l = 5 then c5 else 0

private lemma witPPVec45_add {K : Type*} [Field K] (a4 a5 b4 b5 : K) :
    witPPVec45 a4 a5 + witPPVec45 b4 b5 = witPPVec45 (a4 + b4) (a5 + b5) := by
  funext l; fin_cases l <;> simp [witPPVec45]

private lemma witPPVec45_smul {K : Type*} [Field K] (r c4 c5 : K) :
    r • witPPVec45 c4 c5 = witPPVec45 (r * c4) (r * c5) := by
  funext l; fin_cases l <;> simp [witPPVec45]

private def witPPMul (K : Type*) [Field K] : (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦ witPPVec45 (x 4 * y 4) (x 4 * y 5 + x 5 * y 4))
    (fun _ _ _ ↦ by rw [witPPVec45_add]; congr 1 <;> (simp only [Pi.add_apply]; ring))
    (fun _ _ _ ↦ by
      rw [witPPVec45_smul]; congr 1 <;> (simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by rw [witPPVec45_add]; congr 1 <;> (simp only [Pi.add_apply]; ring))
    (fun _ _ _ ↦ by
      rw [witPPVec45_smul]; congr 1 <;> (simp only [Pi.smul_apply, smul_eq_mul]; ring))

private lemma witPPMul_apply {K : Type*} [Field K] (x y : Fin 6 → K) (l : Fin 6) :
    witPPMul K x y l = witPPVec45 (x 4 * y 4) (x 4 * y 5 + x 5 * y 4) l := rfl

private def witPPDet {K : Type*} [Field K] (x y z : Fin 6 → K) : K :=
  4 * x 0 * y 1 * z 2 - 8 * x 0 * y 2 * z 1 - 2 * x 1 * y 0 * z 2 +
    x 1 * y 2 * z 0 + 4 * x 2 * y 0 * z 1 - 2 * x 2 * y 1 * z 0

private def witPPBracket (K : Type*) [Field K] :
    (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := fun z ↦ witPPVec3 (witPPDet x y z)
        map_add' := fun u v ↦ by
          have h : witPPDet x y (u + v) = witPPDet x y u + witPPDet x y v := by
            simp only [witPPDet, Pi.add_apply]; ring
          rw [h, witPPVec3_add]
        map_smul' := fun r u ↦ by
          have h : witPPDet x y (r • u) = r * witPPDet x y u := by
            simp only [witPPDet, Pi.smul_apply, smul_eq_mul]; ring
          rw [h, witPPVec3_smul]; rfl })
    (fun x₁ x₂ y ↦ LinearMap.ext fun z ↦ by
      have h : witPPDet (x₁ + x₂) y z = witPPDet x₁ y z + witPPDet x₂ y z := by
        simp only [witPPDet, Pi.add_apply]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      rw [h, witPPVec3_add])
    (fun r x y ↦ LinearMap.ext fun z ↦ by
      have h : witPPDet (r • x) y z = r * witPPDet x y z := by
        simp only [witPPDet, Pi.smul_apply, smul_eq_mul]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
      rw [h, witPPVec3_smul])
    (fun x y₁ y₂ ↦ LinearMap.ext fun z ↦ by
      have h : witPPDet x (y₁ + y₂) z = witPPDet x y₁ z + witPPDet x y₂ z := by
        simp only [witPPDet, Pi.add_apply]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      rw [h, witPPVec3_add])
    (fun r x y ↦ LinearMap.ext fun z ↦ by
      have h : witPPDet x (r • y) z = r * witPPDet x y z := by
        simp only [witPPDet, Pi.smul_apply, smul_eq_mul]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
      rw [h, witPPVec3_smul])

private lemma witPPBracket_apply {K : Type*} [Field K] (x y z : Fin 6 → K) (l : Fin 6) :
    witPPBracket K x y z l = witPPVec3 (witPPDet x y z) l := rfl

private def witPPDiag {K : Type*} [Field K] (c : Fin 6 → K) : (Fin 6 → K) →ₗ[K] (Fin 6 → K) where
  toFun x l := c l * x l
  map_add' _ _ := by funext l; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by
    funext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def witPPRB (K : Type*) [Field K] : (Fin 6 → K) →ₗ[K] (Fin 6 → K) where
  toFun x l := if l = 1 then x 1 else if l = 2 then x 2 else if l = 5 then x 4 else 0
  map_add' _ _ := by funext l; fin_cases l <;> simp
  map_smul' _ _ := by funext l; fin_cases l <;> simp

private lemma witPPDiag_isEven {K : Type*} [Field K] (c : Fin 6 → K) :
    IsEvenLinear (witPPGrading K) (witPPGrading K) (witPPDiag c) := by
  intro a x hx
  refine Submodule.span_induction
    (p := fun x' _ ↦ witPPDiag c x' ∈ witPPGrading K a)
    ?_ (by simp only [map_zero, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r h1) hx
  rintro _ ⟨i, rfl, rfl⟩
  have heq : witPPDiag c (witPPStdVec K i) = c i • witPPStdVec K i := by
    funext l; by_cases hli : i = l <;> simp [witPPDiag, witPPStdVec_apply, hli]
  rw [heq]
  exact Submodule.smul_mem _ _ (witPPStdVec_mem i)

private lemma witPPDiag_bijective {K : Type*} [Field K] {c d : Fin 6 → K}
    (hcd : ∀ i, c i * d i = 1) : Function.Bijective (witPPDiag c) :=
  ⟨fun x y h ↦ by
      funext i; have hi := congrArg (· i) h; dsimp [witPPDiag] at hi
      calc x i = (c i * d i) * x i := by rw [hcd i, one_mul]
        _ = d i * (c i * x i) := by ring
        _ = d i * (c i * y i) := by rw [hi]
        _ = (c i * d i) * y i := by ring
        _ = y i := by rw [hcd i, one_mul],
    fun y ↦ ⟨witPPDiag d y, by
      funext i; dsimp [witPPDiag]
      calc c i * (d i * y i) = (c i * d i) * y i := by ring
        _ = y i := by rw [hcd i, one_mul]⟩⟩

private lemma witPPRB_isEven (K : Type*) [Field K] :
    IsEvenLinear (witPPGrading K) (witPPGrading K) (witPPRB K) := by
  intro a x hx
  refine Submodule.span_induction
    (p := fun x' _ ↦ witPPRB K x' ∈ witPPGrading K a)
    ?_ (by simp only [map_zero, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r h1) hx
  rintro _ ⟨i, rfl, rfl⟩
  fin_cases i
  · have hz : witPPRB K (witPPStdVec K 0) = 0 := by
      funext l; fin_cases l <;> simp [witPPRB, witPPStdVec_apply]
    change witPPRB K (witPPStdVec K 0) ∈ witPPGrading K (witPPDeg 0)
    rw [hz]; exact Submodule.zero_mem _
  · have hid : witPPRB K (witPPStdVec K 1) = witPPStdVec K 1 := by
      funext l; fin_cases l <;> simp [witPPRB, witPPStdVec_apply]
    change witPPRB K (witPPStdVec K 1) ∈ witPPGrading K (witPPDeg 1)
    rw [hid]; exact witPPStdVec_mem 1
  · have hid : witPPRB K (witPPStdVec K 2) = witPPStdVec K 2 := by
      funext l; fin_cases l <;> simp [witPPRB, witPPStdVec_apply]
    change witPPRB K (witPPStdVec K 2) ∈ witPPGrading K (witPPDeg 2)
    rw [hid]; exact witPPStdVec_mem 2
  · have hz : witPPRB K (witPPStdVec K 3) = 0 := by
      funext l; fin_cases l <;> simp [witPPRB, witPPStdVec_apply]
    change witPPRB K (witPPStdVec K 3) ∈ witPPGrading K (witPPDeg 3)
    rw [hz]; exact Submodule.zero_mem _
  · have heq : witPPRB K (witPPStdVec K 4) = witPPStdVec K 5 := by
      funext l; fin_cases l <;> simp [witPPRB, witPPStdVec_apply]
    change witPPRB K (witPPStdVec K 4) ∈ witPPGrading K (witPPDeg 4)
    rw [heq]; exact witPPStdVec_mem 5
  · have hz : witPPRB K (witPPStdVec K 5) = 0 := by
      funext l; fin_cases l <;> simp [witPPRB, witPPStdVec_apply]
    change witPPRB K (witPPStdVec K 5) ∈ witPPGrading K (witPPDeg 5)
    rw [hz]; exact Submodule.zero_mem _

private lemma witPPMul_isEven (K : Type*) [Field K] :
    IsEvenBilinear (witPPGrading K) (witPPGrading K) (witPPGrading K) (witPPMul K) := by
  intro a b x y hx hy
  refine Submodule.span_induction
    (p := fun x' _ ↦ witPPMul K x' y ∈ witPPGrading K (a + b))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h1) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ witPPMul K (witPPStdVec K i) y' ∈ witPPGrading K (witPPDeg i + b))
    ?_ (by simp only [map_zero, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r h1) hy
  rintro _ ⟨j, rfl, rfl⟩
  have hbasis : witPPMul K (witPPStdVec K i) (witPPStdVec K j) =
      witPPMul K (witPPStdVec K i) (witPPStdVec K j) 4 • witPPStdVec K 4 +
        witPPMul K (witPPStdVec K i) (witPPStdVec K j) 5 • witPPStdVec K 5 := by
    funext l
    fin_cases l <;>
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, witPPMul_apply, witPPVec45] <;>
      simp [witPPStdVec_apply]
  rw [hbasis]
  refine Submodule.add_mem _ ?_ ?_
  · by_cases hij : (i = 4 ∧ j = 4)
    · rcases hij with ⟨rfl, rfl⟩; exact Submodule.smul_mem _ _ (witPPStdVec_mem 4)
    · have h0 : witPPMul K (witPPStdVec K i) (witPPStdVec K j) 4 = 0 := by
        fin_cases i <;> fin_cases j <;>
          simp_all [witPPMul_apply, witPPVec45, witPPStdVec_apply]
      rw [h0, zero_smul]; exact Submodule.zero_mem _
  · by_cases hij : (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)
    · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact Submodule.smul_mem _ _ (witPPStdVec_mem 5)
    · have h0 : witPPMul K (witPPStdVec K i) (witPPStdVec K j) 5 = 0 := by
        fin_cases i <;> fin_cases j <;>
          simp_all [witPPMul_apply, witPPVec45, witPPStdVec_apply]
      rw [h0, zero_smul]; exact Submodule.zero_mem _

private lemma witPPStdVec_term3_zero {K : Type*} [Field K] {i j k a b c : Fin 6}
    (hne : (2, 2) ≠ witPPDeg i + witPPDeg j + witPPDeg k)
    (hdeg : witPPDeg a + witPPDeg b + witPPDeg c = (2, 2)) :
    witPPStdVec K i a * (witPPStdVec K j b * witPPStdVec K k c) = 0 := by
  by_cases ha : i = a <;> by_cases hb : j = b <;> by_cases hc : k = c
  · subst ha hb hc; exact absurd hdeg.symm hne
  all_goals simp [witPPStdVec_apply, ha, hb, hc]

private lemma witPPBracket_isEven (K : Type*) [Field K] :
    IsEvenTrilinear (witPPGrading K) (witPPGrading K) (witPPGrading K) (witPPGrading K)
      (witPPBracket K) := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction
    (p := fun x' _ ↦ witPPBracket K x' y z ∈ witPPGrading K (a + b + c))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h1) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦
      witPPBracket K (witPPStdVec K i) y' z ∈ witPPGrading K (witPPDeg i + b + c))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h1) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z' _ ↦
      witPPBracket K (witPPStdVec K i) (witPPStdVec K j) z' ∈
        witPPGrading K (witPPDeg i + witPPDeg j + c))
    ?_ (by simp only [map_zero, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r h1) hz
  rintro _ ⟨k, rfl, rfl⟩
  have hbasis : witPPBracket K (witPPStdVec K i) (witPPStdVec K j) (witPPStdVec K k) =
      witPPDet (witPPStdVec K i) (witPPStdVec K j) (witPPStdVec K k) • witPPStdVec K 3 := by
    funext l; fin_cases l <;> simp [witPPBracket_apply, witPPVec3, witPPStdVec_apply]
  rw [hbasis]
  by_cases hdeg : (2, 2) = witPPDeg i + witPPDeg j + witPPDeg k
  · rw [← hdeg]; exact Submodule.smul_mem _ _ (witPPStdVec_mem 3)
  · have hzero : witPPDet (witPPStdVec K i) (witPPStdVec K j) (witPPStdVec K k) = 0 := by
      dsimp only [witPPDet]
      simp only [mul_assoc]
      rw [witPPStdVec_term3_zero (K := K) (a := 0) (b := 1) (c := 2) hdeg (by decide),
        witPPStdVec_term3_zero (K := K) (a := 0) (b := 2) (c := 1) hdeg (by decide),
        witPPStdVec_term3_zero (K := K) (a := 1) (b := 0) (c := 2) hdeg (by decide),
        witPPStdVec_term3_zero (K := K) (a := 1) (b := 2) (c := 0) hdeg (by decide),
        witPPStdVec_term3_zero (K := K) (a := 2) (b := 0) (c := 1) hdeg (by decide),
        witPPStdVec_term3_zero (K := K) (a := 2) (b := 1) (c := 0) hdeg (by decide)]
      norm_num
    rw [hzero, zero_smul]; exact Submodule.zero_mem _

private lemma witPPBracket_skew12 {K : Type*} [Field K] [CharZero K]
    {a b : ℤ × ℤ} {x y z : Fin 6 → K}
    (hx : x ∈ witPPGrading K a) (hy : y ∈ witPPGrading K b) :
    witPPBracket K x y z =
      -(CommutationFactor.skewExpIntProd (Units.mk0 (2 : K) two_ne_zero) a b •
        witPPBracket K y x z) := by
  have hx0 := mem_witPPGrading_zero_coords hx
  have hy0 := mem_witPPGrading_zero_coords hy
  funext l
  simp only [Pi.neg_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul,
    CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    witPPBracket_apply]
  fin_cases l
  · simp [witPPVec3]
  · simp [witPPVec3]
  · simp [witPPVec3]
  · simp only [witPPVec3, witPPDet]
    by_cases ha : a = (1, 0) ∨ a = (0, 1) ∨ a = (1, 1)
    · by_cases hb : b = (1, 0) ∨ b = (0, 1) ∨ b = (1, 1)
      · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          simp only [hx0.1, hx0.2.1, hx0.2.2.1, hy0.1, hy0.2.1, hy0.2.2.1,
            ne_eq, Prod.mk.injEq, and_self, not_false_eq_true, one_ne_zero, zero_ne_one,
            true_and, false_and] <;>
          norm_num <;> field_simp <;> ring
      · rcases not_or.mp hb with ⟨hb10, hb'⟩
        rcases not_or.mp hb' with ⟨hb01, hb11⟩
        simp [hy0.1 hb10, hy0.2.1 hb01, hy0.2.2.1 hb11]
    · rcases not_or.mp ha with ⟨ha10, ha'⟩
      rcases not_or.mp ha' with ⟨ha01, ha11⟩
      simp [hx0.1 ha10, hx0.2.1 ha01, hx0.2.2.1 ha11]
  · simp [witPPVec3]
  · simp [witPPVec3]

private lemma witPPBracket_skew23 {K : Type*} [Field K] [CharZero K]
    {b c : ℤ × ℤ} {x y z : Fin 6 → K}
    (hy : y ∈ witPPGrading K b) (hz : z ∈ witPPGrading K c) :
    witPPBracket K x y z =
      -(CommutationFactor.skewExpIntProd (Units.mk0 (2 : K) two_ne_zero) b c •
        witPPBracket K x z y) := by
  have hy0 := mem_witPPGrading_zero_coords hy
  have hz0 := mem_witPPGrading_zero_coords hz
  funext l
  simp only [Pi.neg_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul,
    CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    witPPBracket_apply]
  fin_cases l
  · simp [witPPVec3]
  · simp [witPPVec3]
  · simp [witPPVec3]
  · simp only [witPPVec3, witPPDet]
    by_cases hb : b = (1, 0) ∨ b = (0, 1) ∨ b = (1, 1)
    · by_cases hc : c = (1, 0) ∨ c = (0, 1) ∨ c = (1, 1)
      · rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
          simp only [hy0.1, hy0.2.1, hy0.2.2.1, hz0.1, hz0.2.1, hz0.2.2.1,
            ne_eq, Prod.mk.injEq, and_self, not_false_eq_true, one_ne_zero, zero_ne_one,
            true_and, false_and] <;>
          norm_num <;> field_simp <;> ring
      · rcases not_or.mp hc with ⟨hc10, hc'⟩
        rcases not_or.mp hc' with ⟨hc01, hc11⟩
        simp [hz0.1 hc10, hz0.2.1 hc01, hz0.2.2.1 hc11]
    · rcases not_or.mp hb with ⟨hb10, hb'⟩
      rcases not_or.mp hb' with ⟨hb01, hb11⟩
      simp [hy0.1 hb10, hy0.2.1 hb01, hy0.2.2.1 hb11]
  · simp [witPPVec3]
  · simp [witPPVec3]

private lemma witPPBracket_vec3 {K : Type*} [Field K] (x y p q r : Fin 6 → K) :
    witPPBracket K x y (witPPBracket K p q r) = 0 := by
  funext l; fin_cases l <;> simp [witPPBracket_apply, witPPVec3, witPPDet]

private lemma witPPBracket_vec45 {K : Type*} [Field K] (x y p q : Fin 6 → K) :
    witPPBracket K x y (witPPMul K p q) = 0 := by
  funext l
  fin_cases l <;> simp [witPPBracket_apply, witPPVec3, witPPDet, witPPMul_apply, witPPVec45]

private lemma witPPMul_vec3_left {K : Type*} [Field K] (x y z w : Fin 6 → K) :
    witPPMul K (witPPBracket K x y z) w = 0 := by
  funext l; fin_cases l <;> simp [witPPMul_apply, witPPVec45, witPPBracket_apply, witPPVec3]

private lemma witPPMul_vec3_right {K : Type*} [Field K] (w x y z : Fin 6 → K) :
    witPPMul K w (witPPBracket K x y z) = 0 := by
  funext l; fin_cases l <;> simp [witPPMul_apply, witPPVec45, witPPBracket_apply, witPPVec3]

private lemma witPPBracket_diag {K : Type*} [Field K] (c : Fin 6 → K) (hc : c 0 * c 1 * c 2 = c 3)
    (x y z : Fin 6 → K) :
    witPPDiag c (witPPBracket K x y z) =
      witPPBracket K (witPPDiag c x) (witPPDiag c y) (witPPDiag c z) := by
  funext l
  fin_cases l
  · simp [witPPDiag, witPPBracket_apply, witPPVec3]
  · simp [witPPDiag, witPPBracket_apply, witPPVec3]
  · simp [witPPDiag, witPPBracket_apply, witPPVec3]
  · change c 3 * witPPDet x y z =
      witPPDet (fun k ↦ c k * x k) (fun k ↦ c k * y k) (fun k ↦ c k * z k)
    dsimp only [witPPDet]
    calc c 3 * (4 * x 0 * y 1 * z 2 - 8 * x 0 * y 2 * z 1 - 2 * x 1 * y 0 * z 2 +
          x 1 * y 2 * z 0 + 4 * x 2 * y 0 * z 1 - 2 * x 2 * y 1 * z 0)
        = (c 0 * c 1 * c 2) * (4 * x 0 * y 1 * z 2 - 8 * x 0 * y 2 * z 1 - 2 * x 1 * y 0 * z 2 +
            x 1 * y 2 * z 0 + 4 * x 2 * y 0 * z 1 - 2 * x 2 * y 1 * z 0) := by rw [hc]
      _ = _ := by ring
  · simp [witPPDiag, witPPBracket_apply, witPPVec3]
  · simp [witPPDiag, witPPBracket_apply, witPPVec3]

private lemma witPPRB_bracket_zero {K : Type*} [Field K] (x y z : Fin 6 → K) :
    witPPRB K (witPPBracket K x y z) = 0 := by
  funext l; fin_cases l <;> simp [witPPRB, witPPBracket_apply, witPPVec3]

private lemma witPPMul_RB_identity {K : Type*} [Field K] (x y : Fin 6 → K) :
    witPPMul K (witPPRB K x) (witPPRB K y) =
      witPPRB K (witPPMul K (witPPRB K x) y + witPPMul K x (witPPRB K y)) := by
  funext l; fin_cases l <;> simp [witPPMul_apply, witPPVec45, witPPRB]

private lemma witPPBracket_RB_identity {K : Type*} [Field K] (x y z : Fin 6 → K) :
    witPPBracket K (witPPRB K x) (witPPRB K y) (witPPRB K z) =
      witPPRB K (witPPBracket K (witPPRB K x) (witPPRB K y) z +
        witPPBracket K (witPPRB K x) y (witPPRB K z) +
        witPPBracket K x (witPPRB K y) (witPPRB K z)) := by
  have hlhs : witPPBracket K (witPPRB K x) (witPPRB K y) (witPPRB K z) = 0 := by
    funext l; fin_cases l <;> simp [witPPBracket_apply, witPPVec3, witPPDet, witPPRB]
  simp only [hlhs, map_add, witPPRB_bracket_zero, add_zero]

private lemma witPPDiag_RB_comm {K : Type*} [Field K] (c : Fin 6 → K) (hc : c 4 = c 5)
    (x : Fin 6 → K) :
    witPPDiag c (witPPRB K x) = witPPRB K (witPPDiag c x) := by
  funext l; fin_cases l <;> simp [witPPDiag, witPPRB, hc]

@[instance_reducible]
private noncomputable def witPPDecomp (K : Type*) [Field K] :
    DirectSum.Decomposition (witPPGrading K) :=
  (witPPGrading_isInternal K).chooseDecomposition

private def witPPUnit (K : Type*) [Field K] [CharZero K] : Kˣ :=
  Units.mk0 (2 : K) two_ne_zero

private abbrev witPPEps (K : Type*) [Field K] [CharZero K] : CommutationFactor (ℤ × ℤ) K :=
  CommutationFactor.skewExpIntProd (witPPUnit K)

private def witPPBaseP (K : Type*) [Field K] [CharZero K] :
    NoncommPoisson3ColorAlg (witPPGrading K) (witPPEps K) where
  mul := witPPMul K
  toLie3 :=
    { bracket := witPPBracket K
      bracket_even := witPPBracket_isEven K
      skew_12 := fun _ _ _ _ _ _ hx hy _ ↦ witPPBracket_skew12 hx hy
      skew_23 := fun _ _ _ _ _ _ _ hy hz ↦ witPPBracket_skew23 hy hz
      fundamental := fun _ _ _ _ _ x y z t u _ _ _ _ _ ↦ by
        have hz1 : witPPBracket K (witPPBracket K x y z) t u = 0 := by
          funext l; fin_cases l <;> simp [witPPBracket_apply, witPPVec3, witPPDet]
        have hz2 : witPPBracket K z (witPPBracket K x y t) u = 0 := by
          funext l; fin_cases l <;> simp [witPPBracket_apply, witPPVec3, witPPDet]
        simp only [hz1, hz2, witPPBracket_vec3, smul_zero, add_zero] }
  mul_even := witPPMul_isEven K
  mul_assoc := fun _ _ _ x y z _ _ _ ↦ by
    funext l; fin_cases l <;> simp [witPPMul_apply, witPPVec45] <;> ring
  leibniz := fun _ _ _ _ x y z t _ _ _ _ ↦ by
    rw [witPPBracket_vec45, witPPMul_vec3_left, witPPMul_vec3_right, smul_zero, add_zero]

private def witPPAlpha (K : Type*) [Field K] : (Fin 6 → K) →ₗ[K] (Fin 6 → K) :=
  witPPDiag ![2, 3, 5, 30, 1, 1]

private def witPPBeta (K : Type*) [Field K] : (Fin 6 → K) →ₗ[K] (Fin 6 → K) :=
  witPPDiag ![7, 11, 13, 1001, 1, 1]

private lemma witPPAlphaBeta_comm {K : Type*} [Field K] (x : Fin 6 → K) :
    witPPAlpha K (witPPBeta K x) = witPPBeta K (witPPAlpha K x) := by
  funext l; simp [witPPAlpha, witPPBeta, witPPDiag]; ring

private lemma witPPAlpha_isEven (K : Type*) [Field K] :
    IsEvenLinear (witPPGrading K) (witPPGrading K) (witPPAlpha K) :=
  witPPDiag_isEven _

private lemma witPPBeta_isEven (K : Type*) [Field K] :
    IsEvenLinear (witPPGrading K) (witPPGrading K) (witPPBeta K) :=
  witPPDiag_isEven _

private lemma witPPAlpha_RB_comm {K : Type*} [Field K] (x : Fin 6 → K) :
    witPPAlpha K (witPPRB K x) = witPPRB K (witPPAlpha K x) :=
  witPPDiag_RB_comm _ rfl x

private lemma witPPBeta_RB_comm {K : Type*} [Field K] (x : Fin 6 → K) :
    witPPBeta K (witPPRB K x) = witPPRB K (witPPBeta K x) :=
  witPPDiag_RB_comm _ rfl x

private lemma witPPAlpha_bijective (K : Type*) [Field K] [CharZero K] :
    Function.Bijective (witPPAlpha K) :=
  witPPDiag_bijective (d := ![1 / 2, 1 / 3, 1 / 5, 1 / 30, 1, 1])
    (fun i ↦ by fin_cases i <;> norm_num)

private lemma witPPBeta_bijective (K : Type*) [Field K] [CharZero K] :
    Function.Bijective (witPPBeta K) :=
  witPPDiag_bijective (d := ![1 / 7, 1 / 11, 1 / 13, 1 / 1001, 1, 1])
    (fun i ↦ by fin_cases i <;> norm_num)

private lemma witPPAlpha_mul {K : Type*} [Field K] [CharZero K]
    ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄
    (_ : x ∈ witPPGrading K a) (_ : y ∈ witPPGrading K b) :
    (witPPBaseP K).mul (witPPAlpha K x) (witPPAlpha K y) =
      witPPAlpha K ((witPPBaseP K).mul x y) := by
  funext l; fin_cases l <;>
    simp [witPPBaseP, witPPAlpha, witPPMul_apply, witPPVec45, witPPDiag]

private lemma witPPBeta_mul {K : Type*} [Field K] [CharZero K]
    ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄
    (_ : x ∈ witPPGrading K a) (_ : y ∈ witPPGrading K b) :
    (witPPBaseP K).mul (witPPBeta K x) (witPPBeta K y) =
      witPPBeta K ((witPPBaseP K).mul x y) := by
  funext l; fin_cases l <;>
    simp [witPPBaseP, witPPBeta, witPPMul_apply, witPPVec45, witPPDiag]

private lemma witPPAlpha_br {K : Type*} [Field K] [CharZero K]
    ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 6 → K⦄
    (_ : x ∈ witPPGrading K a) (_ : y ∈ witPPGrading K b) (_ : z ∈ witPPGrading K c) :
    witPPAlpha K ((witPPBaseP K).toLie3.bracket x y z) =
      (witPPBaseP K).toLie3.bracket (witPPAlpha K x) (witPPAlpha K y) (witPPAlpha K z) :=
  witPPBracket_diag _ (by norm_num) x y z

private lemma witPPBeta_br {K : Type*} [Field K] [CharZero K]
    ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 6 → K⦄
    (_ : x ∈ witPPGrading K a) (_ : y ∈ witPPGrading K b) (_ : z ∈ witPPGrading K c) :
    witPPBeta K ((witPPBaseP K).toLie3.bracket x y z) =
      (witPPBaseP K).toLie3.bracket (witPPBeta K x) (witPPBeta K y) (witPPBeta K z) :=
  witPPBracket_diag _ (by norm_num) x y z

private def witPPAlg (K : Type*) [Field K] [CharZero K] :
    NoncommBiHomPoisson3ColorAlg (witPPGrading K) (witPPEps K) :=
  NoncommBiHomPoisson3ColorAlg.ofPoissonTwist (witPPBaseP K) (witPPAlpha K) (witPPBeta K)
    (witPPAlpha_isEven K) (witPPBeta_isEven K) witPPAlphaBeta_comm
    witPPAlpha_mul witPPBeta_mul witPPAlpha_br witPPBeta_br

private lemma witPPAlg_alpha (K : Type*) [Field K] [CharZero K] :
    (witPPAlg K).alpha = witPPAlpha K := rfl

private lemma witPPAlg_beta (K : Type*) [Field K] [CharZero K] :
    (witPPAlg K).beta = witPPBeta K := rfl

private lemma witPPAlg_mul (K : Type*) [Field K] [CharZero K] :
    (witPPAlg K).mul = twistMul (witPPBaseP K).mul (witPPAlpha K) (witPPBeta K) := rfl

private lemma witPPAlg_bracket (K : Type*) [Field K] [CharZero K] :
    (witPPAlg K).bracket =
      twistBracket (witPPBaseP K).toLie3 (witPPAlpha K) (witPPBeta K) := rfl

private lemma witPPAlg_isRegular (K : Type*) [Field K] [CharZero K] :
    (witPPAlg K).IsRegular :=
  ⟨NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_isMultiplicative (witPPBaseP K)
      (witPPAlpha K) (witPPBeta K) (witPPAlpha_isEven K) (witPPBeta_isEven K)
      witPPAlphaBeta_comm witPPAlpha_mul witPPBeta_mul witPPAlpha_br witPPBeta_br,
    witPPAlpha_bijective K, witPPBeta_bijective K⟩

private lemma witPPRB_isRB (K : Type*) [Field K] [CharZero K] :
    IsNoncommBiHomPoisson3RotaBaxter (witPPAlg K) (witPPRB K) :=
  ⟨⟨witPPRB_isEven K,
    LinearMap.ext fun x ↦ by
      rw [NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_alpha, witPPAlg_alpha]
      exact (witPPAlpha_RB_comm x).symm,
    LinearMap.ext fun x ↦ by
      rw [NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_beta, witPPAlg_beta]
      exact (witPPBeta_RB_comm x).symm,
    fun _ _ x y _ _ ↦ by
      rw [NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_mul, witPPAlg_mul]
      simp only [twistMul_apply, witPPBaseP]
      rw [witPPAlpha_RB_comm x, witPPBeta_RB_comm y, witPPMul_RB_identity,
        map_add, ← witPPAlpha_RB_comm x, ← witPPBeta_RB_comm y]⟩,
   ⟨witPPRB_isEven K,
    LinearMap.ext fun x ↦ by
      rw [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha, witPPAlg_alpha]
      exact witPPAlpha_RB_comm x,
    LinearMap.ext fun x ↦ by
      rw [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta, witPPAlg_beta]
      exact witPPBeta_RB_comm x,
    fun _ _ _ x y z _ _ _ ↦ by
      simp only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket, witPPAlg_bracket,
        twistBracket_apply, witPPBaseP]
      rw [witPPAlpha_RB_comm x, witPPAlpha_RB_comm y, witPPBeta_RB_comm z,
        witPPBracket_RB_identity, map_add, map_add,
        ← witPPAlpha_RB_comm x, ← witPPAlpha_RB_comm y, ← witPPBeta_RB_comm z]⟩⟩

private lemma witPPAlg_isBiHomCommutative (K : Type*) [Field K] [CharZero K] :
    (witPPAlg K).IsBiHomCommutative := by
  rw [NoncommBiHomPoisson3ColorAlg.isBiHomCommutative_iff]
  intro a b x y hx hy
  have hmem_deg : ∀ ⦃d : ℤ × ℤ⦄ ⦃w : Fin 6 → K⦄, w ∈ witPPGrading K d →
      (w 4 ≠ 0 ∨ w 5 ≠ 0) → d = (0, 0) := by
    intro d w hw hne
    by_contra hd
    have h0 := (mem_witPPGrading_zero_coords hw).2.2.2 hd
    rcases hne with h4 | h5 <;> [exact h4 h0.1; exact h5 h0.2]
  simp only [witPPAlg_mul, witPPAlg_alpha, witPPAlg_beta, twistMul_apply]
  by_cases hx45 : x 4 = 0 ∧ x 5 = 0
  · funext l
    fin_cases l <;>
      simp [witPPBaseP, witPPAlpha, witPPBeta, witPPMul_apply, witPPVec45, witPPDiag,
        hx45.1, hx45.2]
  · by_cases hy45 : y 4 = 0 ∧ y 5 = 0
    · funext l
      fin_cases l <;>
        simp [witPPBaseP, witPPAlpha, witPPBeta, witPPMul_apply, witPPVec45, witPPDiag,
          hy45.1, hy45.2]
    · have ha : a = (0, 0) := hmem_deg hx (not_and_or.mp hx45)
      have hb : b = (0, 0) := hmem_deg hy (not_and_or.mp hy45)
      subst ha hb
      have heps : witPPEps K (0, 0) (0, 0) = 1 := by simp [witPPEps]
      rw [heps, one_smul]
      funext l
      fin_cases l <;>
        simp [witPPBaseP, witPPAlpha, witPPBeta, witPPMul_apply, witPPVec45, witPPDiag] <;> ring

private noncomputable def witPPBasePrePoisson (K : Type*) [Field K] [CharZero K] :
    let _ := witPPDecomp K
    NoncommPrePoisson3ColorAlg (witPPGrading K) (witPPEps K) :=
  let _ := witPPDecomp K
  let P₀ : NoncommBiHomPoisson3ColorAlg (witPPGrading K) (witPPEps K) :=
    NoncommBiHomPoisson3ColorAlg.ofPoissonTwist (witPPBaseP K) LinearMap.id LinearMap.id
      (isEvenLinear_id _) (isEvenLinear_id _) (fun _ ↦ rfl)
      (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
      (fun _ _ _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
  have hreg₀ : P₀.IsRegular :=
    ⟨NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_isMultiplicative (witPPBaseP K) LinearMap.id
        LinearMap.id (isEvenLinear_id _) (isEvenLinear_id _) (fun _ ↦ rfl)
        (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
        (fun _ _ _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ _ _ ↦ rfl),
      Function.bijective_id, Function.bijective_id⟩
  have hRB₀ : IsNoncommBiHomPoisson3RotaBaxter P₀ (witPPRB K) :=
    ⟨⟨witPPRB_isEven K, rfl, rfl, fun _ _ x y _ _ ↦ witPPMul_RB_identity x y⟩,
     ⟨witPPRB_isEven K, rfl, rfl, fun _ _ _ x y z _ _ _ ↦ witPPBracket_RB_identity x y z⟩⟩
  let B₀ := NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P₀ hreg₀ (witPPRB K) hRB₀
  { toPreLie3 :=
      { brace := B₀.toPreLie3.brace
        brace_even := B₀.toPreLie3.brace_even
        brace_skew_12 := fun _ _ _ _ _ _ hx hy hz ↦ B₀.toPreLie3.brace_skew_12 hx hy hz
        preLie_id1 := B₀.toPreLie3.preLie_id1
        preLie_id2 := B₀.toPreLie3.preLie_id2 }
    toDendriform :=
      { prec := B₀.toDendriform.prec
        succ := B₀.toDendriform.succ
        prec_even := B₀.toDendriform.prec_even
        succ_even := B₀.toDendriform.succ_even
        dend_prec_prec := B₀.toDendriform.dend_prec_prec
        dend_succ_prec := B₀.toDendriform.dend_succ_prec
        dend_succ_succ := B₀.toDendriform.dend_succ_succ }
    compat_prec := B₀.compat_prec
    compat_succ := B₀.compat_succ
    compat_mid := B₀.compat_mid }

private lemma witPPBasePrePoisson_brace (K : Type*) [Field K] [CharZero K]
    (x y z : Fin 6 → K) :
    (let _ := witPPDecomp K; (witPPBasePrePoisson K).toPreLie3.brace x y z) =
      (witPPBaseP K).toLie3.bracket (witPPRB K x) (witPPRB K y) z := rfl

private lemma witPPBasePrePoisson_prec (K : Type*) [Field K] [CharZero K]
    (x y : Fin 6 → K) :
    (let _ := witPPDecomp K; (witPPBasePrePoisson K).toDendriform.prec x y) =
      (witPPBaseP K).mul x (witPPRB K y) := rfl

private lemma witPPBasePrePoisson_succ (K : Type*) [Field K] [CharZero K]
    (x y : Fin 6 → K) :
    (let _ := witPPDecomp K; (witPPBasePrePoisson K).toDendriform.succ x y) =
      (witPPBaseP K).mul (witPPRB K x) y := rfl

/-- Non-degenerate joint witness for `NoncommPrePoisson3ColorAlg` and
`NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist`: over any characteristic-zero field `K`,
on a `6`-dimensional `(ℤ × ℤ)`-graded `K`-algebra with non-symmetric commutation factor
`skewExpIntProd 2`, there exist an untwisted noncommutative `3`-pre-Poisson color algebra `U`
(with nonzero `brace`, `prec`, and `succ`) and commuting even automorphisms `α ≠ β` satisfying all
Yau twisting hypotheses of `NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist`, yielding a
genuinely twisted noncommutative `3`-BiHom-pre-Poisson color algebra `B` with
`¬ B.IsPrePoisson3Color` and nonzero brace, `prec`, `succ`, and sub-adjacent bracket. -/
theorem exists_nontrivial_noncommPrePoisson3_twist_witness {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 6 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : CommutationFactor (ℤ × ℤ) K)
      (U : let _ := h𝒢; NoncommPrePoisson3ColorAlg 𝒢 ε)
      (α β : (Fin 6 → K) →ₗ[K] (Fin 6 → K))
      (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
      (hcomm : α.comp β = β.comp α)
      (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
      (hα_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 6 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
        α (U.toPreLie3.brace x y z) = U.toPreLie3.brace (α x) (α y) (α z))
      (hβ_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 6 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
        β (U.toPreLie3.brace x y z) = U.toPreLie3.brace (β x) (β y) (β z))
      (hα_prec : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
        α (U.toDendriform.prec x y) = U.toDendriform.prec (α x) (α y))
      (hβ_prec : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
        β (U.toDendriform.prec x y) = U.toDendriform.prec (β x) (β y))
      (hα_succ : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
        α (U.toDendriform.succ x y) = U.toDendriform.succ (α x) (α y))
      (hβ_succ : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
        β (U.toDendriform.succ x y) = U.toDendriform.succ (β x) (β y)),
      let _ := h𝒢
      let B := NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist U α β hα hβ hcomm
        hα_bij hβ_bij hα_br hβ_br hα_prec hβ_prec hα_succ hβ_succ
      ¬ ε.IsSymmetric ∧ α ≠ β ∧
        (∃ x y z, U.toPreLie3.brace x y z ≠ 0) ∧
        (∃ x y, U.toDendriform.prec x y ≠ 0) ∧
        (∃ x y, U.toDendriform.succ x y ≠ 0) ∧
        ¬ B.IsPrePoisson3Color ∧
        (∃ x y z, B.toPreLie3.brace x y z ≠ 0) ∧
        (∃ x y, B.toDendriform.prec x y ≠ 0) ∧
        (∃ x y, B.toDendriform.succ x y ≠ 0) ∧
        (∃ x y z, B.subAdjacent.bracket x y z ≠ 0) := by
  let _ := witPPDecomp K
  let U := witPPBasePrePoisson K
  have hcomm : (witPPAlpha K).comp (witPPBeta K) = (witPPBeta K).comp (witPPAlpha K) :=
    LinearMap.ext witPPAlphaBeta_comm
  have hα_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 6 → K⦄,
      x ∈ witPPGrading K a → y ∈ witPPGrading K b → z ∈ witPPGrading K c →
      witPPAlpha K (U.toPreLie3.brace x y z) =
        U.toPreLie3.brace (witPPAlpha K x) (witPPAlpha K y) (witPPAlpha K z) := by
    intro a b c x y z hx hy hz
    simp only [U, witPPBasePrePoisson_brace]
    rw [witPPAlpha_br (witPPRB_isEven K hx) (witPPRB_isEven K hy) hz,
      witPPAlpha_RB_comm x, witPPAlpha_RB_comm y]
  have hβ_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 6 → K⦄,
      x ∈ witPPGrading K a → y ∈ witPPGrading K b → z ∈ witPPGrading K c →
      witPPBeta K (U.toPreLie3.brace x y z) =
        U.toPreLie3.brace (witPPBeta K x) (witPPBeta K y) (witPPBeta K z) := by
    intro a b c x y z hx hy hz
    simp only [U, witPPBasePrePoisson_brace]
    rw [witPPBeta_br (witPPRB_isEven K hx) (witPPRB_isEven K hy) hz,
      witPPBeta_RB_comm x, witPPBeta_RB_comm y]
  have hα_prec : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄,
      x ∈ witPPGrading K a → y ∈ witPPGrading K b →
      witPPAlpha K (U.toDendriform.prec x y) =
        U.toDendriform.prec (witPPAlpha K x) (witPPAlpha K y) := by
    intro a b x y hx hy
    simp only [U, witPPBasePrePoisson_prec]
    rw [← witPPAlpha_mul hx (witPPRB_isEven K hy), witPPAlpha_RB_comm y]
  have hβ_prec : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄,
      x ∈ witPPGrading K a → y ∈ witPPGrading K b →
      witPPBeta K (U.toDendriform.prec x y) =
        U.toDendriform.prec (witPPBeta K x) (witPPBeta K y) := by
    intro a b x y hx hy
    simp only [U, witPPBasePrePoisson_prec]
    rw [← witPPBeta_mul hx (witPPRB_isEven K hy), witPPBeta_RB_comm y]
  have hα_succ : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄,
      x ∈ witPPGrading K a → y ∈ witPPGrading K b →
      witPPAlpha K (U.toDendriform.succ x y) =
        U.toDendriform.succ (witPPAlpha K x) (witPPAlpha K y) := by
    intro a b x y hx hy
    simp only [U, witPPBasePrePoisson_succ]
    rw [← witPPAlpha_mul (witPPRB_isEven K hx) hy, witPPAlpha_RB_comm x]
  have hβ_succ : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 6 → K⦄,
      x ∈ witPPGrading K a → y ∈ witPPGrading K b →
      witPPBeta K (U.toDendriform.succ x y) =
        U.toDendriform.succ (witPPBeta K x) (witPPBeta K y) := by
    intro a b x y hx hy
    simp only [U, witPPBasePrePoisson_succ]
    rw [← witPPBeta_mul (witPPRB_isEven K hx) hy, witPPBeta_RB_comm x]
  let B := NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist U (witPPAlpha K) (witPPBeta K)
    (witPPAlpha_isEven K) (witPPBeta_isEven K) hcomm
    (witPPAlpha_bijective K) (witPPBeta_bijective K)
    hα_br hβ_br hα_prec hβ_prec hα_succ hβ_succ
  have hu : witPPUnit K ^ 2 ≠ 1 := fun h ↦ by
    have hval : (2 : K) ^ 2 = 1 := by simpa [witPPUnit] using congrArg Units.val h
    norm_num at hval
  have hne_ab : witPPAlpha K ≠ witPPBeta K := fun h ↦ by
    have h0 := congrArg (fun f ↦ f (witPPStdVec K 0) 0) h
    norm_num [witPPAlpha, witPPBeta, witPPDiag, witPPStdVec_apply] at h0
  have hU_brace : ∃ x y z, U.toPreLie3.brace x y z ≠ 0 := by
    refine ⟨witPPStdVec K 1, witPPStdVec K 2, witPPStdVec K 0, fun h ↦ ?_⟩
    have h3 := congrArg (· 3) h
    norm_num [U, witPPBasePrePoisson_brace, witPPBaseP, witPPBracket_apply, witPPVec3, witPPDet,
      witPPRB, witPPStdVec_apply] at h3
  have hU_prec : ∃ x y, U.toDendriform.prec x y ≠ 0 := by
    refine ⟨witPPStdVec K 4, witPPStdVec K 4, fun h ↦ ?_⟩
    have h5 := congrArg (· 5) h
    norm_num [U, witPPBasePrePoisson_prec, witPPBaseP, witPPMul_apply, witPPVec45, witPPRB,
      witPPStdVec_apply] at h5
  have hU_succ : ∃ x y, U.toDendriform.succ x y ≠ 0 := by
    refine ⟨witPPStdVec K 4, witPPStdVec K 4, fun h ↦ ?_⟩
    have h5 := congrArg (· 5) h
    norm_num [U, witPPBasePrePoisson_succ, witPPBaseP, witPPMul_apply, witPPVec45, witPPRB,
      witPPStdVec_apply] at h5
  have hne_id : ¬ B.IsPrePoisson3Color := by
    rintro ⟨hαid, _⟩
    have h0 := congrArg (fun f ↦ f (witPPStdVec K 0) 0) hαid
    rw [NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist_alpha] at h0
    norm_num [witPPAlpha, witPPDiag, witPPStdVec_apply] at h0
  have hB_brace : ∃ x y z, B.toPreLie3.brace x y z ≠ 0 := by
    refine ⟨witPPStdVec K 1, witPPStdVec K 2, witPPStdVec K 0, fun h ↦ ?_⟩
    have h3 := congrArg (· 3) h
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist_brace,
      twistPreLieBrace_apply, U, witPPBasePrePoisson_brace, witPPBaseP, witPPBracket_apply,
      witPPVec3, witPPDet, witPPAlpha, witPPBeta, witPPDiag, witPPRB, witPPStdVec_apply] at h3
  have hB_prec : ∃ x y, B.toDendriform.prec x y ≠ 0 := by
    refine ⟨witPPStdVec K 4, witPPStdVec K 4, fun h ↦ ?_⟩
    have h5 := congrArg (· 5) h
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist_prec,
      twistMul_apply, U, witPPBasePrePoisson_prec, witPPBaseP, witPPMul_apply, witPPVec45,
      witPPAlpha, witPPBeta, witPPDiag, witPPRB, witPPStdVec_apply] at h5
  have hB_succ : ∃ x y, B.toDendriform.succ x y ≠ 0 := by
    refine ⟨witPPStdVec K 4, witPPStdVec K 4, fun h ↦ ?_⟩
    have h5 := congrArg (· 5) h
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist_succ,
      twistMul_apply, U, witPPBasePrePoisson_succ, witPPBaseP, witPPMul_apply, witPPVec45,
      witPPAlpha, witPPBeta, witPPDiag, witPPRB, witPPStdVec_apply] at h5
  have hB_sub : ∃ x y z, B.subAdjacent.bracket x y z ≠ 0 := by
    refine ⟨witPPStdVec K 0, witPPStdVec K 1, witPPStdVec K 2, fun h ↦ ?_⟩
    have h3 := congrArg (· 3) h
    rw [NoncommBiHomPrePoisson3ColorAlg.subAdjacent_bracket] at h3
    change (BiHomPreLie3ColorAlg.ofPreLie3Twist U.toPreLie3 (witPPAlpha K) (witPPBeta K)
      (witPPAlpha_isEven K) (witPPBeta_isEven K) hcomm
      (witPPAlpha_bijective K) (witPPBeta_bijective K) hα_br hβ_br).commutator
      (witPPStdVec K 0) (witPPStdVec K 1) (witPPStdVec K 2) 3 = 0 at h3
    rw [BiHomPreLie3ColorAlg.ofPreLie3Twist_commutator U.toPreLie3 (witPPAlpha K) (witPPBeta K)
        (witPPAlpha_isEven K) (witPPBeta_isEven K) hcomm
        (witPPAlpha_bijective K) (witPPBeta_bijective K) hα_br hβ_br
        (witPPStdVec_mem 0) (witPPStdVec_mem 1) (witPPStdVec_mem 2),
      untwistedPreLie3Comm_of_mem (witPPGrading K) (witPPEps K) U.toPreLie3.brace
        (witPPAlpha_isEven K (witPPStdVec_mem 0)) (witPPAlpha_isEven K (witPPStdVec_mem 1))
        (witPPBeta_isEven K (witPPStdVec_mem 2))] at h3
    norm_num [U, witPPBasePrePoisson_brace, witPPBaseP, witPPBracket_apply, witPPVec3, witPPDet,
      witPPAlpha, witPPBeta, witPPDiag, witPPRB, witPPStdVec_apply, witPPEps, witPPDeg,
      Units.smul_def, witPPUnit] at h3
  exact ⟨witPPGrading K, witPPDecomp K, witPPEps K, U, witPPAlpha K, witPPBeta K,
    witPPAlpha_isEven K, witPPBeta_isEven K, hcomm,
    witPPAlpha_bijective K, witPPBeta_bijective K,
    hα_br, hβ_br, hα_prec, hβ_prec, hα_succ, hβ_succ,
    CommutationFactor.not_isSymmetric_skewExpIntProd hu, hne_ab,
    hU_brace, hU_prec, hU_succ, hne_id, hB_brace, hB_prec, hB_succ, hB_sub⟩

/-- Non-degenerate `(ℤ × ℤ)`-graded `K`-witness for Section 4 (`NoncommBiHomPrePoisson3ColorAlg`
and `ofRotaBaxter`): over any characteristic-zero field `K` and non-symmetric commutation factor
`skewExpIntProd 2`, there exists a regular, BiHom-commutative, genuinely twisted (`α ≠ β`)
`3`-BiHom-Poisson color algebra `P` with a weight-zero Rota–Baxter operator `Rop` inducing a
non-degenerate twisted (`α ≠ β`, `¬ B.IsPrePoisson3Color`) noncommutative `3`-BiHom-pre-Poisson
color algebra `B = ofRotaBaxter` whose ternary pre-Lie brace, dendriform operations `prec`/`succ`,
and sub-adjacent bracket are all nonzero. -/
theorem exists_nontrivial_noncommBiHomPrePoisson3_rotaBaxter_witness
    {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 6 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : CommutationFactor (ℤ × ℤ) K)
      (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
      (Rop : (Fin 6 → K) →ₗ[K] (Fin 6 → K)) (hRB : IsNoncommBiHomPoisson3RotaBaxter P Rop),
      let _ := h𝒢
      let B := NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hRB
      ¬ ε.IsSymmetric ∧ P.IsBiHomCommutative ∧ B.toPreLie3.alpha ≠ B.toPreLie3.beta ∧
        ¬ B.IsPrePoisson3Color ∧
        (∃ x y z, B.toPreLie3.brace x y z ≠ 0) ∧
        (∃ x y, B.toDendriform.prec x y ≠ 0) ∧
        (∃ x y, B.toDendriform.succ x y ≠ 0) ∧
        (∃ x y z, B.subAdjacent.bracket x y z ≠ 0) := by
  let _ := witPPDecomp K
  let B := NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter (witPPAlg K) (witPPAlg_isRegular K)
    (witPPRB K) (witPPRB_isRB K)
  have hu : witPPUnit K ^ 2 ≠ 1 := fun h ↦ by
    have hval : (2 : K) ^ 2 = 1 := by simpa [witPPUnit] using congrArg Units.val h
    norm_num at hval
  have hne_ab : B.toPreLie3.alpha ≠ B.toPreLie3.beta := by
    intro h
    have h0 := congrArg (fun f ↦ f (witPPStdVec K 0) 0) h
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_alpha,
      NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_beta, witPPAlg_alpha, witPPAlg_beta,
      witPPAlpha, witPPBeta, witPPDiag, witPPStdVec_apply] at h0
  have hne_id : ¬ B.IsPrePoisson3Color := by
    rintro ⟨hαid, _⟩
    have h0 := congrArg (fun f ↦ f (witPPStdVec K 0) 0) hαid
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_alpha,
      witPPAlg_alpha, witPPAlpha, witPPDiag, witPPStdVec_apply] at h0
  have hbrace_ne : ∃ x y z, B.toPreLie3.brace x y z ≠ 0 := by
    refine ⟨witPPStdVec K 1, witPPStdVec K 2, witPPStdVec K 0, fun h ↦ ?_⟩
    have h3 := congrArg (· 3) h
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_brace, rotaBaxterPreLieBrace_apply,
      witPPAlg_bracket, witPPAlg_alpha, witPPAlg_beta, witPPBaseP, witPPAlpha, witPPBeta,
      twistBracket_apply, witPPBracket_apply, witPPVec3, witPPDet, witPPDiag, witPPRB,
      witPPStdVec_apply] at h3
  have hprec_ne : ∃ x y, B.toDendriform.prec x y ≠ 0 := by
    refine ⟨witPPStdVec K 4, witPPStdVec K 4, fun h ↦ ?_⟩
    have h5 := congrArg (· 5) h
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_prec, rbPrec_apply,
      witPPAlg_mul, witPPAlg_alpha, witPPAlg_beta, witPPBaseP, witPPAlpha, witPPBeta,
      twistMul_apply, witPPMul_apply, witPPVec45, witPPDiag, witPPRB, witPPStdVec_apply] at h5
  have hsucc_ne : ∃ x y, B.toDendriform.succ x y ≠ 0 := by
    refine ⟨witPPStdVec K 4, witPPStdVec K 4, fun h ↦ ?_⟩
    have h5 := congrArg (· 5) h
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_succ, rbSucc_apply,
      witPPAlg_mul, witPPAlg_alpha, witPPAlg_beta, witPPBaseP, witPPAlpha, witPPBeta,
      twistMul_apply, witPPMul_apply, witPPVec45, witPPDiag, witPPRB, witPPStdVec_apply] at h5
  have hsub_ne : ∃ x y z, B.subAdjacent.bracket x y z ≠ 0 := by
    refine ⟨witPPStdVec K 0, witPPStdVec K 1, witPPStdVec K 2, fun h ↦ ?_⟩
    have h3 := congrArg (· 3) h
    rw [NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_subAdjacent_bracket (witPPAlg K)
      (witPPAlg_isRegular K) (witPPRB K) (witPPRB_isRB K)
      (witPPStdVec_mem 0) (witPPStdVec_mem 1) (witPPStdVec_mem 2)] at h3
    norm_num [rotaBaxterBracket_apply, witPPAlg_bracket, witPPAlg_alpha, witPPAlg_beta,
      witPPBaseP, witPPAlpha, witPPBeta, twistBracket_apply, witPPBracket_apply, witPPVec3,
      witPPDet, witPPDiag, witPPRB, witPPStdVec_apply] at h3
  exact ⟨witPPGrading K, witPPDecomp K, witPPEps K, witPPAlg K, witPPAlg_isRegular K,
    witPPRB K, witPPRB_isRB K, CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    witPPAlg_isBiHomCommutative K, hne_ab, hne_id, hbrace_ne, hprec_ne, hsucc_ne, hsub_ne⟩

private def witPPQ0Grading (K : Type*) [Field K] (a : ℤ × ℤ) : Submodule K K :=
  if a = (0, 0) then ⊤ else ⊥

@[instance_reducible]
private noncomputable def witPPQ0Decomp (K : Type*) [Field K] :
    DirectSum.Decomposition (witPPQ0Grading K) :=
  let incl : K →ₗ[K] witPPQ0Grading K (0, 0) :=
    { toFun := fun q ↦ ⟨q, by simp [witPPQ0Grading]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  DirectSum.Decomposition.ofLinearMap (witPPQ0Grading K)
    ((DirectSum.lof K (ℤ × ℤ) (fun a ↦ witPPQ0Grading K a) (0, 0)).comp incl)
    (LinearMap.ext fun q ↦ by simp [incl])
    (DirectSum.linearMap_ext K fun a ↦ LinearMap.ext fun y ↦ by
      by_cases ha : a = (0, 0)
      · subst ha; simp [incl]
      · have hy0 : y = 0 := Subtype.ext (by
          have hy' : (y : K) ∈ witPPQ0Grading K a := y.2
          simpa [witPPQ0Grading, ha] using hy')
        subst hy0; simp)

private def witPPPullMap {K : Type*} [Field K]
    (F : (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K)) :
    (Fin 6 → K) →ₗ[K] ((Fin 6 → K) × K) →ₗ[K] ((Fin 6 → K) × K) where
  toFun x := (LinearMap.inl K (Fin 6 → K) K).comp
    ((F x).comp (LinearMap.fst K (Fin 6 → K) K))
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp

private lemma witPPPullMap_fst {K : Type*} [Field K]
    (F : (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K))
    (x : Fin 6 → K) (p : (Fin 6 → K) × K) : (witPPPullMap F x p).1 = F x p.1 := rfl

private lemma witPPPullMap_snd {K : Type*} [Field K]
    (F : (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K))
    (x : Fin 6 → K) (p : (Fin 6 → K) × K) : (witPPPullMap F x p).2 = 0 := rfl

private def witPPPullBiEnd {K : Type*} [Field K]
    (G : (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K)) :
    (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] ((Fin 6 → K) × K) →ₗ[K] ((Fin 6 → K) × K) where
  toFun x := witPPPullMap (G x)
  map_add' _ _ := LinearMap.ext₂ fun _ _ ↦ by
    simp only [witPPPullMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, map_add]
  map_smul' _ _ := LinearMap.ext₂ fun _ _ ↦ by
    simp only [witPPPullMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, RingHom.id_apply, map_smul]

private lemma witPPPullBiEnd_fst {K : Type*} [Field K]
    (G : (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K))
    (x y : Fin 6 → K) (p : (Fin 6 → K) × K) :
    (witPPPullBiEnd G x y p).1 = G x y p.1 := rfl

private lemma witPPPullBiEnd_snd {K : Type*} [Field K]
    (G : (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] (Fin 6 → K))
    (x y : Fin 6 → K) (p : (Fin 6 → K) × K) : (witPPPullBiEnd G x y p).2 = 0 := rfl

private noncomputable def witPPKupM (K : Type*) [Field K] [CharZero K] :
    NoncommBiHomPoisson3Rep (witPPAlg K) (prodGrading (witPPGrading K) (witPPQ0Grading K)) :=
  let _ := witPPDecomp K
  let R₀ := (witPPAlg K).regularRep (witPPAlg_isRegular K)
  { toBimodule :=
      { l := witPPPullMap R₀.toBimodule.l
        r := witPPPullMap R₀.toBimodule.r
        alphaV := (witPPAlg K).alpha.prodMap LinearMap.id
        betaV := (witPPAlg K).beta.prodMap LinearMap.id
        l_even := fun _ _ _ _ hx hv ↦ mem_prodGrading_iff.mpr
          ⟨R₀.toBimodule.l_even hx (mem_prodGrading_iff.mp hv).1, Submodule.zero_mem _⟩
        r_even := fun _ _ _ _ hx hv ↦ mem_prodGrading_iff.mpr
          ⟨R₀.toBimodule.r_even hx (mem_prodGrading_iff.mp hv).1, Submodule.zero_mem _⟩
        alphaV_even := (witPPAlg K).alpha_even.prodMap (isEvenLinear_id (witPPQ0Grading K))
        betaV_even := (witPPAlg K).beta_even.prodMap (isEvenLinear_id (witPPQ0Grading K))
        alphaV_betaV_comm := fun ⟨u, _⟩ ↦ Prod.ext ((witPPAlg K).alpha_beta_comm u) rfl
        alphaV_l := fun _ _ _ ⟨u, _⟩ hx hv ↦
          Prod.ext (R₀.toBimodule.alphaV_l hx (mem_prodGrading_iff.mp hv).1) rfl
        betaV_l := fun _ _ _ ⟨u, _⟩ hx hv ↦
          Prod.ext (R₀.toBimodule.betaV_l hx (mem_prodGrading_iff.mp hv).1) rfl
        alphaV_r := fun _ _ _ ⟨u, _⟩ hx hv ↦
          Prod.ext (R₀.toBimodule.alphaV_r hx (mem_prodGrading_iff.mp hv).1) rfl
        betaV_r := fun _ _ _ ⟨u, _⟩ hx hv ↦
          Prod.ext (R₀.toBimodule.betaV_r hx (mem_prodGrading_iff.mp hv).1) rfl
        l_mul := fun _ _ _ _ _ ⟨u, _⟩ hx hy hv ↦
          Prod.ext (R₀.toBimodule.l_mul hx hy (mem_prodGrading_iff.mp hv).1) rfl
        l_r_comm := fun _ _ _ _ _ ⟨u, _⟩ hx hy hv ↦
          Prod.ext (R₀.toBimodule.l_r_comm hx hy (mem_prodGrading_iff.mp hv).1)
            (by simp only [Prod.smul_snd, witPPPullMap_snd, smul_zero])
        r_mul := fun _ _ _ _ _ ⟨u, _⟩ hx hy hv ↦
          Prod.ext (R₀.toBimodule.r_mul hx hy (mem_prodGrading_iff.mp hv).1)
            (by simp only [Prod.smul_snd, witPPPullMap_snd, smul_zero]) }
    toLie3Rep :=
      { rho := witPPPullBiEnd R₀.toLie3Rep.rho
        alphaV := (witPPAlg K).alpha.prodMap LinearMap.id
        betaV := (witPPAlg K).beta.prodMap LinearMap.id
        comm := LinearMap.ext fun ⟨u, _⟩ ↦ Prod.ext ((witPPAlg K).alpha_beta_comm u) rfl
        alphaV_even := (witPPAlg K).alpha_even.prodMap (isEvenLinear_id (witPPQ0Grading K))
        betaV_even := (witPPAlg K).beta_even.prodMap (isEvenLinear_id (witPPQ0Grading K))
        rho_even := fun _ _ _ _ _ _ hx hy hv ↦ mem_prodGrading_iff.mpr
          ⟨R₀.toLie3Rep.rho_even hx hy (mem_prodGrading_iff.mp hv).1, Submodule.zero_mem _⟩
        rho_skew := fun _ _ _ _ hx hy ↦ LinearMap.ext fun ⟨u, _⟩ ↦
          Prod.ext (LinearMap.congr_fun (R₀.toLie3Rep.rho_skew hx hy) u)
            (by simp only [LinearMap.neg_apply, LinearMap.smul_apply, Prod.snd_neg, Prod.smul_snd,
              witPPPullBiEnd_snd, smul_zero, neg_zero])
        rho_alpha := fun _ _ _ _ hx hy ↦ LinearMap.ext fun ⟨u, _⟩ ↦
          Prod.ext (LinearMap.congr_fun (R₀.toLie3Rep.rho_alpha hx hy) u) rfl
        rho_beta := fun _ _ _ _ hx hy ↦ LinearMap.ext fun ⟨u, _⟩ ↦
          Prod.ext (LinearMap.congr_fun (R₀.toLie3Rep.rho_beta hx hy) u) rfl
        rho_comp := fun _ _ _ _ _ _ _ _ hu hv hx hy ↦ LinearMap.ext fun ⟨w, _⟩ ↦
          Prod.ext (LinearMap.congr_fun (R₀.toLie3Rep.rho_comp hu hv hx hy) w)
            (by simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
              Prod.snd_add, Prod.smul_snd, witPPPullBiEnd_snd, smul_zero, add_zero])
        rho_bracket := fun _ _ _ _ _ _ _ _ hu hv hx hy ↦ LinearMap.ext fun ⟨w, _⟩ ↦
          Prod.ext (LinearMap.congr_fun (R₀.toLie3Rep.rho_bracket hu hv hx hy) w)
            (by simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
              Prod.snd_add, Prod.smul_snd, witPPPullBiEnd_snd, smul_zero, add_zero]) }
    alphaV_eq := rfl
    betaV_eq := rfl
    rho_l := fun _ _ _ _ _ _ hx hy hz ↦ LinearMap.ext fun ⟨w, _⟩ ↦
      Prod.ext (LinearMap.congr_fun (R₀.rho_l hx hy hz) w)
        (by simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          Prod.snd_add, Prod.smul_snd, witPPPullBiEnd_snd, witPPPullMap_snd, smul_zero, add_zero])
    rho_r := fun _ _ _ _ _ _ hx hy hz ↦ LinearMap.ext fun ⟨w, _⟩ ↦
      Prod.ext (LinearMap.congr_fun (R₀.rho_r hx hy hz) w)
        (by simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          Prod.snd_add, Prod.smul_snd, witPPPullBiEnd_snd, witPPPullMap_snd, smul_zero, add_zero])
    rho_mul := fun _ _ _ _ _ _ hx hy hz ↦ LinearMap.ext fun ⟨w, _⟩ ↦
      Prod.ext (LinearMap.congr_fun (R₀.rho_mul hx hy hz) w)
        (by simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          Prod.snd_add, Prod.smul_snd, witPPPullBiEnd_snd, witPPPullMap_snd, smul_zero,
          add_zero]) }

private lemma witPPKupM_alphaV_fst {K : Type*} [Field K] [CharZero K]
    (p : (Fin 6 → K) × K) :
    ((witPPKupM K).toLie3Rep.alphaV p).1 = (witPPAlg K).alpha p.1 := rfl

private lemma witPPKupM_betaV_fst {K : Type*} [Field K] [CharZero K]
    (p : (Fin 6 → K) × K) :
    ((witPPKupM K).toLie3Rep.betaV p).1 = (witPPAlg K).beta p.1 := rfl

private lemma witPPKupM_l (K : Type*) [Field K] [CharZero K] :
    (witPPKupM K).toBimodule.l = witPPPullMap (witPPAlg K).mul := rfl

private lemma witPPKupM_r_fst {K : Type*} [Field K] [CharZero K]
    (x : Fin 6 → K) (p : (Fin 6 → K) × K) :
    ((witPPKupM K).toBimodule.r x p).1 =
      (let _ := witPPDecomp K; (witPPAlg K).toBiHomAssoc.rightMulAction x p.1) := rfl

private lemma witPPKupM_rho (K : Type*) [Field K] [CharZero K] :
    (witPPKupM K).toLie3Rep.rho = witPPPullBiEnd (witPPAlg K).bracket := rfl

/-- Non-degenerate genuine `V ≠ g` Kupershmidt witness for Section 4
(`NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt`): over any characteristic-zero field `K`, on
`V = (Fin 6 → K) × K` with pullback representation `M` and non-injective nonzero Kupershmidt
operator `T = witPPRB K ∘ fst`, `ofKupershmidt` yields a genuinely twisted (`α_V ≠ β_V`,
`¬ B.IsPrePoisson3Color`) noncommutative `3`-BiHom-pre-Poisson color algebra over
`skewExpIntProd 2` with nonzero brace, `prec`, `succ`, and sub-adjacent bracket. -/
theorem exists_nontrivial_noncommBiHomPrePoisson3_kupershmidt_witness
    {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 6 → K)) (_h𝒢 : DirectSum.Decomposition 𝒢)
      (𝒱 : ℤ × ℤ → Submodule K ((Fin 6 → K) × K)) (h𝒱 : DirectSum.Decomposition 𝒱)
      (ε : CommutationFactor (ℤ × ℤ) K)
      (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
      (hαV : Function.Bijective M.toLie3Rep.alphaV)
      (hβV : Function.Bijective M.toLie3Rep.betaV)
      (T : ((Fin 6 → K) × K) →ₗ[K] (Fin 6 → K))
      (hK : IsNoncommBiHomPoisson3Kupershmidt P M hαV hβV T),
      let _ := h𝒱
      let B := NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P M hαV hβV T hK
      ¬ ε.IsSymmetric ∧ P.IsBiHomCommutative ∧ T ≠ 0 ∧ ¬ Function.Injective T ∧
        B.toPreLie3.alpha ≠ B.toPreLie3.beta ∧ ¬ B.IsPrePoisson3Color ∧
        (∃ u v w, B.toPreLie3.brace u v w ≠ 0) ∧
        (∃ u v, B.toDendriform.prec u v ≠ 0) ∧
        (∃ u v, B.toDendriform.succ u v ≠ 0) ∧
        (∃ u v w, B.subAdjacent.bracket u v w ≠ 0) := by
  let _ := witPPDecomp K
  let _ := witPPQ0Decomp K
  let 𝒱 := prodGrading (witPPGrading K) (witPPQ0Grading K)
  let h𝒱 : DirectSum.Decomposition 𝒱 :=
    decompositionProdGrading (witPPGrading K) (witPPQ0Grading K)
  let T : ((Fin 6 → K) × K) →ₗ[K] (Fin 6 → K) :=
    (witPPRB K).comp (LinearMap.fst K (Fin 6 → K) K)
  have hαV : Function.Bijective (witPPKupM K).toLie3Rep.alphaV :=
    ⟨fun p₁ p₂ h ↦ by
        change ((witPPAlg K).alpha p₁.1, p₁.2) = ((witPPAlg K).alpha p₂.1, p₂.2) at h
        have hf := congrArg Prod.fst h
        have hs := congrArg Prod.snd h
        exact Prod.ext ((witPPAlg_isRegular K).2.1.1 hf) hs,
     fun ⟨y, q⟩ ↦ by
       obtain ⟨x, hx⟩ := (witPPAlg_isRegular K).2.1.2 y
       exact ⟨(x, q), Prod.ext hx rfl⟩⟩
  have hβV : Function.Bijective (witPPKupM K).toLie3Rep.betaV :=
    ⟨fun p₁ p₂ h ↦ by
        change ((witPPAlg K).beta p₁.1, p₁.2) = ((witPPAlg K).beta p₂.1, p₂.2) at h
        have hf := congrArg Prod.fst h
        have hs := congrArg Prod.snd h
        exact Prod.ext ((witPPAlg_isRegular K).2.2.1 hf) hs,
     fun ⟨y, q⟩ ↦ by
       obtain ⟨x, hx⟩ := (witPPAlg_isRegular K).2.2.2 y
       exact ⟨(x, q), Prod.ext hx rfl⟩⟩
  have hRB_reg :=
    (isNoncommBiHomPoisson3RotaBaxter_iff_kupershmidt_regular (witPPAlg K)
      (witPPAlg_isRegular K) (witPPRB K)).mp (witPPRB_isRB K)
  have hαsymm_fst : ∀ (v : Fin 6 → K) (q : K),
      ((LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.alphaV hαV).symm
        ((witPPKupM K).toLie3Rep.betaV (v, q))).1 =
        (LinearEquiv.ofBijective (witPPAlg K).alpha (witPPAlg_isRegular K).2.1).symm
          ((witPPAlg K).beta v) := by
    intro v q
    apply (witPPAlg_isRegular K).2.1.1
    have h1 := congrArg Prod.fst ((LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.alphaV
      hαV).apply_symm_apply ((witPPKupM K).toLie3Rep.betaV (v, q)))
    dsimp only [LinearEquiv.ofBijective_apply] at h1
    rw [witPPKupM_alphaV_fst, witPPKupM_betaV_fst] at h1
    exact h1.trans ((LinearEquiv.ofBijective (witPPAlg K).alpha
      (witPPAlg_isRegular K).2.1).apply_symm_apply ((witPPAlg K).beta v)).symm
  have hβsymm_fst : ∀ (v : Fin 6 → K) (q : K),
      ((LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.betaV hβV).symm (v, q)).1 =
        (LinearEquiv.ofBijective (witPPAlg K).beta (witPPAlg_isRegular K).2.2).symm v := by
    intro v q
    apply (witPPAlg_isRegular K).2.2.1
    have h1 := congrArg Prod.fst ((LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.betaV
      hβV).apply_symm_apply (v, q))
    dsimp only [LinearEquiv.ofBijective_apply] at h1
    rw [witPPKupM_betaV_fst] at h1
    exact h1.trans ((LinearEquiv.ofBijective (witPPAlg K).beta
      (witPPAlg_isRegular K).2.2).apply_symm_apply v).symm
  have hK : IsNoncommBiHomPoisson3Kupershmidt (witPPAlg K) (witPPKupM K) hαV hβV T :=
    ⟨⟨(witPPRB_isEven K).comp (isEvenLinear_fst (witPPGrading K) (witPPQ0Grading K)),
      LinearMap.ext fun ⟨u, _⟩ ↦
        LinearMap.congr_fun hRB_reg.toAssocKupershmidt.2.1 u,
      LinearMap.ext fun ⟨u, _⟩ ↦
        LinearMap.congr_fun hRB_reg.toAssocKupershmidt.2.2.1 u,
      fun _ _ ⟨x, _⟩ ⟨y, _⟩ hx hy ↦
        hRB_reg.toAssocKupershmidt.2.2.2
          (mem_prodGrading_iff.mp hx).1 (mem_prodGrading_iff.mp hy).1⟩,
     ⟨(witPPRB_isEven K).comp (isEvenLinear_fst (witPPGrading K) (witPPQ0Grading K)),
      LinearMap.ext fun ⟨u, _⟩ ↦
        LinearMap.congr_fun hRB_reg.toLie3Kupershmidt.comm_alpha u,
      LinearMap.ext fun ⟨u, _⟩ ↦
        LinearMap.congr_fun hRB_reg.toLie3Kupershmidt.comm_beta u,
      fun a b c ⟨x, q₁⟩ ⟨y, q₂⟩ ⟨z, q⟩ hx hy hz ↦ by
        have hk := hRB_reg.toLie3Kupershmidt.kupershmidt
          (mem_prodGrading_iff.mp hx).1 (mem_prodGrading_iff.mp hy).1
          (mem_prodGrading_iff.mp hz).1
        simp only [T, LinearMap.comp_apply, LinearMap.fst_apply]
        change (witPPAlg K).bracket (witPPRB K x) (witPPRB K y) (witPPRB K z) =
          witPPRB K
            (((witPPAlg K).regularRep (witPPAlg_isRegular K)).toLie3Rep.rho
                (witPPRB K x) (witPPRB K y) z -
              witPPEps K b c •
                ((witPPAlg K).regularRep (witPPAlg_isRegular K)).toLie3Rep.rho
                  (witPPRB K x)
                  (witPPRB K ((LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.alphaV hαV).symm
                    ((witPPKupM K).toLie3Rep.betaV (z, q))).1)
                  ((witPPKupM K).toLie3Rep.alphaV
                    ((LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.betaV hβV).symm
                      (y, q₂))).1 +
              witPPEps K a (b + c) •
                ((witPPAlg K).regularRep (witPPAlg_isRegular K)).toLie3Rep.rho
                  (witPPRB K y)
                  (witPPRB K ((LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.alphaV hαV).symm
                    ((witPPKupM K).toLie3Rep.betaV (z, q))).1)
                  ((witPPKupM K).toLie3Rep.alphaV
                    ((LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.betaV hβV).symm
                      (x, q₁))).1)
        rw [witPPKupM_alphaV_fst, witPPKupM_alphaV_fst, hαsymm_fst, hβsymm_fst, hβsymm_fst]
        exact hk⟩⟩
  let B := NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt (witPPAlg K) (witPPKupM K) hαV hβV T hK
  have hu : witPPUnit K ^ 2 ≠ 1 := fun h ↦ by
    have hval : (2 : K) ^ 2 = 1 := by simpa [witPPUnit] using congrArg Units.val h
    norm_num at hval
  have hT_ne : T ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f ↦ f (witPPStdVec K 1, 0) 1) h
    norm_num [T, witPPRB, witPPStdVec_apply] at h1
  have hT_ninj : ¬ Function.Injective T := fun hinj ↦ by
    have heq : T (0, 1) = T (0, 0) := by simp [T]
    have h01 := congrArg Prod.snd (hinj heq)
    norm_num at h01
  have hne_ab : B.toPreLie3.alpha ≠ B.toPreLie3.beta := fun h ↦ by
    have h0 := congrArg (fun f ↦ (f (witPPStdVec K 0, 0)).1 0) h
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_alpha,
      NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_beta, witPPKupM, witPPAlg_alpha,
      witPPAlg_beta, witPPAlpha, witPPBeta, witPPDiag, witPPStdVec_apply] at h0
  have hne_id : ¬ B.IsPrePoisson3Color := by
    rintro ⟨hαid, _⟩
    have h0 := congrArg (fun f ↦ (f (witPPStdVec K 0, 0)).1 0) hαid
    norm_num [B, NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_alpha,
      witPPKupM, witPPAlg_alpha, witPPAlpha, witPPDiag, witPPStdVec_apply] at h0
  have hbrace_ne : ∃ u v w, B.toPreLie3.brace u v w ≠ 0 := by
    refine ⟨(witPPStdVec K 1, 0), (witPPStdVec K 2, 0), (witPPStdVec K 0, 0), fun h ↦ ?_⟩
    have h3 := congrArg (fun p ↦ p.1 3) h
    simp only [B, NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_brace, kupershmidtPreLieBrace_apply,
      witPPKupM_rho, witPPPullBiEnd_fst] at h3
    norm_num [T, witPPAlg_bracket, witPPAlg_alpha, witPPAlg_beta, witPPBaseP, twistBracket_apply,
      witPPBracket_apply, witPPVec3, witPPDet, witPPAlpha, witPPBeta, witPPDiag, witPPRB,
      witPPStdVec_apply] at h3
  have hprec_ne : ∃ u v, B.toDendriform.prec u v ≠ 0 := by
    refine ⟨(witPPStdVec K 4, 0), (witPPStdVec K 4, 0), fun h ↦ ?_⟩
    have h5 := congrArg (fun p ↦ p.1 5) h
    have h4m : (witPPStdVec K 4, (0 : K)) ∈ 𝒱 (witPPDeg 4) :=
      mem_prodGrading_iff.mpr ⟨witPPStdVec_mem 4, Submodule.zero_mem _⟩
    rw [NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_prec,
      kupershmidtPrec_of_mem (witPPKupM K).toBimodule T h4m h4m] at h5
    simp only [Prod.smul_fst, witPPKupM_r_fst] at h5
    have hT4m : T (witPPStdVec K 4, (0 : K)) ∈ witPPGrading K (witPPDeg 4) :=
      hK.toAssocKupershmidt.even h4m
    rw [(witPPAlg K).toBiHomAssoc.rightMulAction_of_mem hT4m (witPPStdVec_mem 4)] at h5
    norm_num [T, witPPAlg_mul, witPPAlg_alpha, witPPAlg_beta, witPPBaseP, twistMul_apply,
      witPPMul_apply, witPPVec45, witPPAlpha, witPPBeta, witPPDiag, witPPRB, witPPStdVec_apply,
      witPPEps, witPPDeg] at h5
  have hsucc_ne : ∃ u v, B.toDendriform.succ u v ≠ 0 := by
    refine ⟨(witPPStdVec K 4, 0), (witPPStdVec K 4, 0), fun h ↦ ?_⟩
    have h5 := congrArg (fun p ↦ p.1 5) h
    simp only [B, NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_succ, kupershmidtSucc_apply,
      witPPKupM_l, witPPPullMap_fst] at h5
    norm_num [T, witPPAlg_mul, witPPAlg_alpha, witPPAlg_beta, witPPBaseP, twistMul_apply,
      witPPMul_apply, witPPVec45, witPPAlpha, witPPBeta, witPPDiag, witPPRB,
      witPPStdVec_apply] at h5
  have hsub_ne : ∃ u v w, B.subAdjacent.bracket u v w ≠ 0 := by
    refine ⟨(witPPStdVec K 0, 0), (witPPStdVec K 1, 0), (witPPStdVec K 2, 0), fun h ↦ ?_⟩
    have h3 := congrArg (fun p ↦ p.1 3) h
    have h0m : (witPPStdVec K 0, (0 : K)) ∈ 𝒱 (witPPDeg 0) :=
      mem_prodGrading_iff.mpr ⟨witPPStdVec_mem 0, Submodule.zero_mem _⟩
    have h1m : (witPPStdVec K 1, (0 : K)) ∈ 𝒱 (witPPDeg 1) :=
      mem_prodGrading_iff.mpr ⟨witPPStdVec_mem 1, Submodule.zero_mem _⟩
    have h2m : (witPPStdVec K 2, (0 : K)) ∈ 𝒱 (witPPDeg 2) :=
      mem_prodGrading_iff.mpr ⟨witPPStdVec_mem 2, Submodule.zero_mem _⟩
    have h_inv_z : (LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.alphaV hαV).symm
        ((witPPKupM K).toLie3Rep.betaV (witPPStdVec K 2, 0)) =
        ((13 / 5 : K) • witPPStdVec K 2, 0) := by
      rw [LinearEquiv.symm_apply_eq]
      ext l
      · change (witPPAlg K).beta (witPPStdVec K 2) l =
          (witPPAlg K).alpha ((13 / 5 : K) • witPPStdVec K 2) l
        rw [witPPAlg_beta, witPPAlg_alpha]
        fin_cases l <;> norm_num [witPPAlpha, witPPBeta, witPPDiag, witPPStdVec_apply]
      · rfl
    have h_inv_y : (LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.betaV hβV).symm
        (witPPStdVec K 1, 0) = ((1 / 11 : K) • witPPStdVec K 1, 0) := by
      rw [LinearEquiv.symm_apply_eq]
      ext l
      · change witPPStdVec K 1 l = (witPPAlg K).beta ((1 / 11 : K) • witPPStdVec K 1) l
        rw [witPPAlg_beta]
        fin_cases l <;> norm_num [witPPBeta, witPPDiag, witPPStdVec_apply]
      · rfl
    have h_inv_x : (LinearEquiv.ofBijective (witPPKupM K).toLie3Rep.betaV hβV).symm
        (witPPStdVec K 0, 0) = ((1 / 7 : K) • witPPStdVec K 0, 0) := by
      rw [LinearEquiv.symm_apply_eq]
      ext l
      · change witPPStdVec K 0 l = (witPPAlg K).beta ((1 / 7 : K) • witPPStdVec K 0) l
        rw [witPPAlg_beta]
        fin_cases l <;> norm_num [witPPBeta, witPPDiag, witPPStdVec_apply]
      · rfl
    rw [NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_subAdjacent_bracket (witPPAlg K)
        (witPPKupM K) hαV hβV T hK h0m h1m h2m,
      kupershmidtBracket_of_mem (witPPKupM K).toLie3Rep hαV hβV T h0m h1m h2m,
      h_inv_z, h_inv_y, h_inv_x] at h3
    simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, witPPKupM_rho, witPPPullBiEnd_fst,
      witPPKupM_alphaV_fst] at h3
    norm_num [T, witPPAlg_bracket, witPPAlg_alpha, witPPAlg_beta, witPPBaseP, twistBracket_apply,
      witPPBracket_apply, witPPVec3, witPPDet, witPPAlpha, witPPBeta, witPPDiag, witPPRB,
      witPPStdVec_apply, witPPEps, witPPDeg, Units.smul_def, witPPUnit] at h3
  exact ⟨witPPGrading K, witPPDecomp K, 𝒱, h𝒱, witPPEps K, witPPAlg K, witPPKupM K,
    hαV, hβV, T, hK, CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    witPPAlg_isBiHomCommutative K, hT_ne, hT_ninj, hne_ab, hne_id,
    hbrace_ne, hprec_ne, hsucc_ne, hsub_ne⟩

end Witness

end Papers.arxiv_2411_01413
