module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Omid Hasanzadeh, Arash
   Javan, Ahmad Moussavi, "Rings whose Non-Invertible Elements are Strongly Nil-Clean",
   arXiv:2404.10651, https://arxiv.org/abs/2404.10651. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Morita.FormalMatrix.Defs
public import Papers.arxiv_2404_10651.GsncMoritaExtensions

import Mathlib.Tactic.FinCases

/-!
# Generalized and Formal Matrix Rings for GSNC Rings

This module formalizes Section 4 (Part 3E-2: Corollary 4.39 and Corollary 4.40, labeled
`\label{cor3.38}` at line 1261 and `\label{cor3.39}` in the TeX source) of Peter Danchev, Omid
Hasanzadeh, Arash Javan, and Ahmad Moussavi, *Rings whose Non-Invertible Elements are Strongly
Nil-Clean* (`arXiv:2404.10651v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_10651.generalizedMatrixMoritaContext`,
  `Papers.arxiv_2404_10651.GeneralizedMatrixRing`,
  `Papers.arxiv_2404_10651.isGSNC_generalizedMatrixRing_iff`: generalized matrix rings
  $\mathrm{K}_s(R)$ and Corollary 4.39 (`\label{cor3.38}`, `main.tex:1261`).
- `Papers.arxiv_2404_10651.formalMatrixPairing`,
  `Papers.arxiv_2404_10651.FormalMatrixRing`,
  `Papers.arxiv_2404_10651.formalMatrixRingTwoRingEquiv`,
  `Papers.arxiv_2404_10651.cor3_39_counterexample_two_by_two`,
  `Papers.arxiv_2404_10651.isGSNC_formalMatrixRing_imp`,
  `Papers.arxiv_2404_10651.isGSNC_formalMatrixRing_of_isStronglyNilCleanRing`: formal matrix
  rings $\mathrm{M}_n(R; s)$ via `Ring.FormalMatrix` and Corollary 4.40 (`\label{cor3.39}`,
  repaired with `3 ≤ n`).

## Source correspondence

- Section 4, Corollary 4.39 (`\label{cor3.38}` at `main.tex:1261`):
  `isGSNC_generalizedMatrixRing_iff`.
- Section 4, Corollary 4.40: `isGSNC_formalMatrixRing_imp`,
  `isGSNC_formalMatrixRing_of_isStronglyNilCleanRing`, `cor3_39_counterexample_two_by_two`.

## Formalization notes

- Corollary 4.40(i) requires `3 ≤ n` for $s \in J(R)$, since
  $\mathrm{M}_2(\mathbb{Z}_2; 1) \cong \mathrm{M}_2(\mathbb{Z}_2)$ is GSNC while
  $1 \notin J(\mathbb{Z}_2)$ (`cor3_39_counterexample_two_by_two`). See
  `Papers/arxiv_2404_10651/README.md`.
-/

public section

namespace Papers.arxiv_2404_10651

open PaperLib

universe u v

/-! ### Generalized matrix rings $\mathrm{K}_s(R)$ and formal matrix rings $\mathrm{M}_n(R; s)$ -/

section FormalMatrices

private theorem isStronglyNilCleanRing_pi' {ι : Type*} [Finite ι] {S : Type*} [Ring S]
    (hS : Ring.IsStronglyNilCleanRing S) : Ring.IsStronglyNilCleanRing (ι → S) :=
  @Ring.instIsStronglyNilCleanRingPi ι (fun _ ↦ S) _ _ (fun _ ↦ hS)

/-- The Morita context defining the generalized matrix ring $\mathrm{K}_s(R)$ for central
$s \in \mathrm{Z}(R)$. -/
def generalizedMatrixMoritaContext (R : Type u) [Ring R] (s : R) (hs : s ∈ Subring.center R) :
    Algebra.MoritaPairing ℤ R R R R where
  fstPairing :=
    { toFun := fun x ↦
        { toFun := fun y ↦ s * (x * y)
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun n y ↦ by simp only [RingHom.id_apply, mul_smul_comm] }
      map_add' := fun _ _ ↦ by ext y; simp [add_mul, mul_add]
      map_smul' := fun n x ↦ by
        ext y
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_mul_assoc, mul_smul_comm] }
  sndPairing :=
    { toFun := fun y ↦
        { toFun := fun x ↦ s * (y * x)
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun n x ↦ by simp only [RingHom.id_apply, mul_smul_comm] }
      map_add' := fun _ _ ↦ by ext x; simp [add_mul, mul_add]
      map_smul' := fun n y ↦ by
        ext x
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_mul_assoc, mul_smul_comm] }
  fstPairing_smul_left a x y := by
    change s * ((a * x) * y) = a * (s * (x * y))
    simp only [← mul_assoc, (Subring.mem_center_iff.mp hs a).symm]
  fstPairing_smul_right a x y := by
    change s * (x * (MulOpposite.op a • y)) = s * (x * y) * a
    simp only [op_smul_eq_mul, mul_assoc]
  fstPairing_balance b x y := by
    change s * ((MulOpposite.op b • x) * y) = s * (x * (b * y))
    simp only [op_smul_eq_mul, mul_assoc]
  sndPairing_smul_left b y x := by
    change s * ((b * y) * x) = b * (s * (y * x))
    simp only [← mul_assoc, (Subring.mem_center_iff.mp hs b).symm]
  sndPairing_smul_right b y x := by
    change s * (y * (MulOpposite.op b • x)) = s * (y * x) * b
    simp only [op_smul_eq_mul, mul_assoc]
  sndPairing_balance a y x := by
    change s * ((MulOpposite.op a • y) * x) = s * (y * (a * x))
    simp only [op_smul_eq_mul, mul_assoc]
  fstPairing_smul_eq_sndPairing x₁ x₂ y := by
    change (s * (x₁ * y)) * x₂ = MulOpposite.op (s * (y * x₂)) • x₁
    simp only [op_smul_eq_mul]
    calc (s * (x₁ * y)) * x₂ = ((s * x₁) * y) * x₂ := by simp only [mul_assoc]
      _ = ((x₁ * s) * y) * x₂ := by rw [Subring.mem_center_iff.mp hs x₁]
      _ = x₁ * (s * (y * x₂)) := by simp only [mul_assoc]
  sndPairing_smul_eq_fstPairing y₁ y₂ x := by
    change (s * (y₁ * x)) * y₂ = MulOpposite.op (s * (x * y₂)) • y₁
    simp only [op_smul_eq_mul]
    calc (s * (y₁ * x)) * y₂ = ((s * y₁) * x) * y₂ := by simp only [mul_assoc]
      _ = ((y₁ * s) * x) * y₂ := by rw [Subring.mem_center_iff.mp hs y₁]
      _ = y₁ * (s * (x * y₂)) := by simp only [mul_assoc]

/-- The generalized matrix ring $\mathrm{K}_s(R) = \begin{pmatrix} R & R \\ R & R \end{pmatrix}_s$
over $R$ with central parameter $s \in \mathrm{Z}(R)$. -/
abbrev GeneralizedMatrixRing (R : Type u) [Ring R] (s : R) (hs : s ∈ Subring.center R) :=
  (generalizedMatrixMoritaContext R s hs).MatrixRing

private lemma generalizedMatrixMoritaContext_trace_pow_le {R : Type u} [Ring R]
    {s : R} (hs : s ∈ Subring.center R)
    (I : TwoSidedIdeal R) (hI : I ≤ TwoSidedIdeal.span ({s} : Set R)) :
    ∀ k : ℕ, I ^ k ≤ TwoSidedIdeal.span ({s ^ k} : Set R)
  | 0 => fun a _ ↦ by
    rw [pow_zero]
    simpa [mul_one] using
      TwoSidedIdeal.mul_mem_left _ a 1 (TwoSidedIdeal.subset_span (s := ({(1 : R)} : Set R)) rfl)
  | k + 1 => by
    rw [pow_succ]
    refine (TwoSidedIdeal.mul_le_mul
      (generalizedMatrixMoritaContext_trace_pow_le hs I hI k) hI).trans ?_
    rw [TwoSidedIdeal.span_singleton_mul_span_singleton, TwoSidedIdeal.span_le]
    rintro _ ⟨r, rfl⟩
    dsimp only
    have hEq : s ^ k * r * s = s ^ (k + 1) * r := by
      rw [pow_succ, mul_assoc, Subring.mem_center_iff.mp hs r, ← mul_assoc]
    rw [hEq]
    exact TwoSidedIdeal.mul_mem_right _ _ r (TwoSidedIdeal.subset_span rfl)

/-- **Corollary 4.39**: For any ring $R$ and central nilpotent
$s \in \mathrm{Z}(R) \cap \mathrm{Nil}(R)$, $\mathrm{K}_s(R)$ is GSNC if and only if $R$ is
strongly nil-clean. -/
theorem isGSNC_generalizedMatrixRing_iff (R : Type u) [Ring R]
    (s : R) (hs : s ∈ Subring.center R) (hsnil : IsNilpotent s) :
    IsGSNC (GeneralizedMatrixRing R s hs) ↔ Ring.IsStronglyNilCleanRing R := by
  by_cases hnt : Nontrivial R
  · obtain ⟨k, hk⟩ := hsnil
    let C := generalizedMatrixMoritaContext R s hs
    have hfst_le : C.fstTraceIdeal ≤ TwoSidedIdeal.span ({s} : Set R) := by
      rw [C.fstTraceIdeal_def, TwoSidedIdeal.span_le]
      rintro _ ⟨p, q, rfl⟩
      exact TwoSidedIdeal.mul_mem_right _ _ (p * q) (TwoSidedIdeal.subset_span rfl)
    have hsnd_le : C.sndTraceIdeal ≤ TwoSidedIdeal.span ({s} : Set R) := by
      rw [C.sndTraceIdeal_def, TwoSidedIdeal.span_le]
      rintro _ ⟨q, p, rfl⟩
      exact TwoSidedIdeal.mul_mem_right _ _ (q * p) (TwoSidedIdeal.subset_span rfl)
    have hspan0 : TwoSidedIdeal.span ({s ^ k} : Set R) = ⊥ := by
      rw [hk]
      exact le_antisymm (TwoSidedIdeal.span_le.mpr (by
        rintro _ rfl; exact zero_mem _)) bot_le
    have hfst_nil : IsNilpotent C.fstTraceIdeal := ⟨k, by
      rw [TwoSidedIdeal.zero_eq_bot]
      exact le_antisymm
        ((generalizedMatrixMoritaContext_trace_pow_le hs C.fstTraceIdeal hfst_le k).trans
          (le_of_eq hspan0))
        bot_le⟩
    have hsnd_nil : IsNilpotent C.sndTraceIdeal := ⟨k, by
      rw [TwoSidedIdeal.zero_eq_bot]
      exact le_antisymm
        ((generalizedMatrixMoritaContext_trace_pow_le hs C.sndTraceIdeal hsnd_le k).trans
          (le_of_eq hspan0))
        bot_le⟩
    exact (isGSNC_moritaContextRing_iff C hfst_nil hsnd_nil).trans and_self_iff
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsub : Subsingleton (GeneralizedMatrixRing R s hs) :=
      ⟨fun x y ↦ Algebra.MoritaPairing.MatrixRing.ext
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    exact ⟨fun _ ↦ Ring.isStronglyNilCleanRing_iff.mpr fun _ ↦
        ⟨0, 0, by simp, ⟨1, by simp⟩, Commute.zero_left 0, Subsingleton.elim _ _⟩,
      fun _ _ _ ↦ ⟨0, 0, by simp, ⟨1, by simp⟩, Commute.zero_left 0,
        @Subsingleton.elim _ hsub _ _⟩⟩

/-- The Krylov--Tuganbaev formal matrix pairing defining $\mathrm{M}_n(R; s)$ for central
$s \in \mathrm{Z}(R)$, with diagonal pairing $(x, y) \mapsto s^2 xy$ ($\delta_{iki} = 2$ for
$i \neq k$) and off-diagonal pairing $(x, y) \mapsto s xy$ ($\delta_{ikj} = 1$ for pairwise
distinct $i, k, j$). -/
@[expose] def formalMatrixPairing (R : Type*) [Ring R] (n : ℕ) (s : R)
    (hs : s ∈ Subring.center R) :
    Ring.FormalMatrixPairing (fun _ : Fin n ↦ R) (fun _ _ : Fin n ↦ R) where
  mulDiag {_ _} _ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ s ^ 2 * (x * y)
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp [mul_add] }
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [add_mul, mul_add] }
  mulOff {_ _ _} _ _ _ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ s * (x * y)
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp [mul_add] }
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [add_mul, mul_add] }
  mulDiag_smul_left _ r x y := by
    change s ^ 2 * ((r * x) * y) = r * (s ^ 2 * (x * y))
    have hs2 : r * s ^ 2 = s ^ 2 * r :=
      Subring.mem_center_iff.mp ((Subring.center R).pow_mem hs 2) r
    simp only [← mul_assoc, hs2]
  mulDiag_smul_right _ r x y := by
    change s ^ 2 * (x * (MulOpposite.op r • y)) = s ^ 2 * (x * y) * r
    simp only [op_smul_eq_mul, mul_assoc]
  mulDiag_balance _ t x y := by
    change s ^ 2 * ((MulOpposite.op t • x) * y) = s ^ 2 * (x * (t * y))
    simp only [op_smul_eq_mul, mul_assoc]
  mulOff_smul_left _ _ _ r x y := by
    change s * ((r * x) * y) = r * (s * (x * y))
    simp only [← mul_assoc, (Subring.mem_center_iff.mp hs r).symm]
  mulOff_smul_right _ _ _ t x y := by
    change s * (x * (MulOpposite.op t • y)) = MulOpposite.op t • (s * (x * y))
    simp only [op_smul_eq_mul, mul_assoc]
  mulOff_balance _ _ _ t x y := by
    change s * ((MulOpposite.op t • x) * y) = s * (x * (t * y))
    simp only [op_smul_eq_mul, mul_assoc]
  assoc_diag_self _ x y z := by
    change (s ^ 2 * (x * y)) * z = MulOpposite.op (s ^ 2 * (y * z)) • x
    have hs2 : x * s ^ 2 = s ^ 2 * x :=
      Subring.mem_center_iff.mp ((Subring.center R).pow_mem hs 2) x
    simp only [op_smul_eq_mul]
    calc s ^ 2 * (x * y) * z = (s ^ 2 * x) * (y * z) := by simp only [mul_assoc]
      _ = (x * s ^ 2) * (y * z) := by rw [hs2]
      _ = x * (s ^ 2 * (y * z)) := by simp only [mul_assoc]
  assoc_diag_off _ _ _ x y z := by
    change (s ^ 2 * (x * y)) * z = s * (x * (s * (y * z)))
    calc s ^ 2 * (x * y) * z = (s * s) * x * (y * z) := by rw [sq]; simp only [mul_assoc]
      _ = s * (s * x) * (y * z) := by simp only [mul_assoc]
      _ = s * (x * s) * (y * z) := by rw [Subring.mem_center_iff.mp hs x]
      _ = s * (x * (s * (y * z))) := by simp only [mul_assoc]
  assoc_off_diag _ _ _ x y z := by
    change s * ((s * (x * y)) * z) = MulOpposite.op (s ^ 2 * (y * z)) • x
    have hs2 : x * s ^ 2 = s ^ 2 * x :=
      Subring.mem_center_iff.mp ((Subring.center R).pow_mem hs 2) x
    simp only [op_smul_eq_mul]
    calc s * (s * (x * y) * z) = (s * s) * x * (y * z) := by simp only [mul_assoc]
      _ = (s ^ 2 * x) * (y * z) := by rw [sq]
      _ = (x * s ^ 2) * (y * z) := by rw [hs2]
      _ = x * (s ^ 2 * (y * z)) := by simp only [mul_assoc]
  assoc_off_self _ _ _ x y z := by
    change s ^ 2 * ((s * (x * y)) * z) = s ^ 2 * (x * (s * (y * z)))
    calc s ^ 2 * (s * (x * y) * z) = s ^ 2 * ((s * x) * (y * z)) := by simp only [mul_assoc]
      _ = s ^ 2 * ((x * s) * (y * z)) := by rw [Subring.mem_center_iff.mp hs x]
      _ = s ^ 2 * (x * (s * (y * z))) := by simp only [mul_assoc]
  assoc_off_off _ _ _ _ _ _ x y z := by
    change s * ((s * (x * y)) * z) = s * (x * (s * (y * z)))
    calc s * (s * (x * y) * z) = s * ((s * x) * (y * z)) := by simp only [mul_assoc]
      _ = s * ((x * s) * (y * z)) := by rw [Subring.mem_center_iff.mp hs x]
      _ = s * (x * (s * (y * z))) := by simp only [mul_assoc]

@[simp] theorem formalMatrixPairing_mulDiag (R : Type*) [Ring R] (n : ℕ) (s : R)
    (hs : s ∈ Subring.center R) {i j : Fin n} (hij : i ≠ j) (x y : R) :
    (formalMatrixPairing R n s hs).mulDiag hij x y = s ^ 2 * (x * y) := rfl

@[simp] theorem formalMatrixPairing_mulOff (R : Type*) [Ring R] (n : ℕ) (s : R)
    (hs : s ∈ Subring.center R) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x y : R) :
    (formalMatrixPairing R n s hs).mulOff hij hjk hik x y = s * (x * y) := rfl

/-- The $n \times n$ formal matrix ring $\mathrm{M}_n(R; s)$ over $R$ with central parameter
$s \in \mathrm{Z}(R)$. -/
abbrev FormalMatrixRing (R : Type*) [Ring R] (n : ℕ) (s : R) (hs : s ∈ Subring.center R) :=
  Ring.FormalMatrix (formalMatrixPairing R n s hs)

/-- The $2 \times 2$ formal matrix ring $\mathrm{M}_2(R; s)$ is isomorphic to the generalized
matrix ring $\mathrm{K}_{s^2}(R)$. -/
def formalMatrixRingTwoRingEquiv (R : Type u) [Ring R] (s : R) (hs : s ∈ Subring.center R) :
    FormalMatrixRing R 2 s hs ≃+*
      GeneralizedMatrixRing R (s ^ 2) ((Subring.center R).pow_mem hs 2) where
  toFun A := ⟨A.diag 0, A.offDiag 0 1 (by decide), A.offDiag 1 0 (by decide), A.diag 1⟩
  invFun x := ⟨fun i ↦ if i = 0 then x.tl else x.br,
    fun i _ _ ↦ if i = 0 then x.tr else x.bl⟩
  left_inv A := by
    ext i j hij
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rfl
      · rfl
      · exact absurd rfl hij
  right_inv _ := rfl
  map_mul' A B := by
    refine Algebra.MoritaPairing.MatrixRing.ext ?_ ?_ ?_ ?_
    · rw [Algebra.MoritaPairing.MatrixRing.mul_tl, Ring.FormalMatrix.mul_diag, Fin.sum_univ_two]
      dsimp [generalizedMatrixMoritaContext]
      simp
    · rw [Algebra.MoritaPairing.MatrixRing.mul_tr, Ring.FormalMatrix.mul_offDiag, Fin.sum_univ_two]
      simp [add_comm]
    · rw [Algebra.MoritaPairing.MatrixRing.mul_bl, Ring.FormalMatrix.mul_offDiag, Fin.sum_univ_two]
      simp [add_comm]
    · rw [Algebra.MoritaPairing.MatrixRing.mul_br, Ring.FormalMatrix.mul_diag, Fin.sum_univ_two]
      dsimp [generalizedMatrixMoritaContext]
      simp [add_comm]
  map_add' _ _ := by
    refine Algebra.MoritaPairing.MatrixRing.ext ?_ ?_ ?_ ?_ <;> rfl

/-- Counterexample showing Corollary 4.40(i) requires $n \ge 3$ for
$s \in J(R)$: for $n = 2$, $R = \mathbb{Z}_2$, and $s = 1 \in \mathrm{Z}(\mathbb{Z}_2)$,
$\mathrm{M}_2(\mathbb{Z}_2; 1) \cong \mathrm{M}_2(\mathbb{Z}_2)$ is GSNC whereas
$1 \notin J(\mathbb{Z}_2)$. -/
theorem cor3_39_counterexample_two_by_two :
    IsGSNC (FormalMatrixRing (ZMod 2) 2 (1 : ZMod 2) (Subring.one_mem _)) ∧
      (1 : ZMod 2) ∉ Ring.jacobson (ZMod 2) := by
  let e : FormalMatrixRing (ZMod 2) 2 (1 : ZMod 2) (Subring.one_mem _) ≃+*
      Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    { toFun := fun A ↦ Matrix.of fun i j ↦ if hij : i = j then A.diag i else A.offDiag i j hij
      invFun := fun M ↦ ⟨fun i ↦ M i i, fun i j _ ↦ M i j⟩
      left_inv := fun A ↦ by
        ext i j hij
        · simp
        · simp [hij]
      right_inv := fun M ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
      map_mul' := fun A B ↦ Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Ring.FormalMatrix.mul_diag,
            Ring.FormalMatrix.mul_offDiag, add_comm]
      map_add' := fun A B ↦ Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij] }
  refine ⟨isGSNC_of_ringEquiv e.symm isGSNC_matrix2_zmod_two, fun h1 ↦ ?_⟩
  have hnu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h1) 1
  rw [mul_one] at hnu
  have h0 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h0] at hnu
  exact not_isUnit_zero hnu

private def formalMatrixCornerThreeIdem (R : Type u) [Ring R] (n : ℕ) (s : R)
    (hs : s ∈ Subring.center R) : FormalMatrixRing R n s hs :=
  ⟨fun i ↦ if i.val < 3 then 1 else 0, fun _ _ _ ↦ 0⟩

private lemma formalMatrixCornerThree_mul_diag {R : Type u} [Ring R] {n : ℕ} {s : R}
    {hs : s ∈ Subring.center R} (Y : FormalMatrixRing R n s hs) (i : Fin n) :
    (formalMatrixCornerThreeIdem R n s hs * Y * formalMatrixCornerThreeIdem R n s hs).diag i =
      if i.val < 3 then Y.diag i else 0 := by
  simp only [Ring.FormalMatrix.mul_diag, formalMatrixCornerThreeIdem, map_zero,
    AddMonoidHom.zero_apply]
  simp only [show (∑ k : Fin n, if hk : i ≠ k then (0 : R) else 0) = 0 from
    Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> rfl, add_zero]
  by_cases hi : i.val < 3 <;> simp [hi]

private lemma formalMatrixCornerThree_mul_offDiag {R : Type u} [Ring R] {n : ℕ} {s : R}
    {hs : s ∈ Subring.center R} (Y : FormalMatrixRing R n s hs) (i j : Fin n) (hij : i ≠ j) :
    (formalMatrixCornerThreeIdem R n s hs * Y *
        formalMatrixCornerThreeIdem R n s hs).offDiag i j hij =
      if i.val < 3 ∧ j.val < 3 then Y.offDiag i j hij else 0 := by
  simp only [Ring.FormalMatrix.mul_offDiag, formalMatrixCornerThreeIdem, op_smul_eq_mul,
    smul_eq_mul, map_zero, AddMonoidHom.zero_apply, zero_mul, mul_zero, add_zero, zero_add]
  simp only [show (∑ k : Fin n, if hk : i ≠ k ∧ k ≠ j then (0 : R) else 0) = 0 from
    Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> rfl, add_zero]
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp [hi, hj]

private lemma isIdempotentElem_formalMatrixCornerThreeIdem (R : Type u) [Ring R] (n : ℕ) (s : R)
    (hs : s ∈ Subring.center R) : IsIdempotentElem (formalMatrixCornerThreeIdem R n s hs) := by
  ext i j hij
  · simp only [Ring.FormalMatrix.mul_diag, formalMatrixCornerThreeIdem, map_zero]
    simp only [show (∑ k : Fin n, if hk : i ≠ k then (0 : R) else 0) = 0 from
      Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> rfl, add_zero]
    split_ifs <;> simp
  · simp [Ring.FormalMatrix.mul_offDiag, formalMatrixCornerThreeIdem]

private def embedThree {R : Type u} [Ring R] (n : ℕ) (s : R) (hs : s ∈ Subring.center R)
    (A : FormalMatrixRing R 3 s hs) : FormalMatrixRing R n s hs where
  diag i := if h : i.val < 3 then A.diag ⟨i.1, h⟩ else 0
  offDiag i j hij := if h : i.val < 3 ∧ j.val < 3 then
    A.offDiag ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ (fun h' ↦ hij (Fin.ext (Fin.mk.inj h')))
  else 0

@[simp] private lemma embedThree_diag {R : Type u} [Ring R] {n : ℕ} {s : R}
    {hs : s ∈ Subring.center R} (A : FormalMatrixRing R 3 s hs) (i : Fin n) :
    (embedThree n s hs A).diag i = if h : i.val < 3 then A.diag ⟨i.1, h⟩ else 0 := rfl

@[simp] private lemma embedThree_offDiag {R : Type u} [Ring R] {n : ℕ} {s : R}
    {hs : s ∈ Subring.center R} (A : FormalMatrixRing R 3 s hs) (i j : Fin n) (hij : i ≠ j) :
    (embedThree n s hs A).offDiag i j hij = if h : i.val < 3 ∧ j.val < 3 then
      A.offDiag ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ (fun h' ↦ hij (Fin.ext (Fin.mk.inj h'))) else 0 := rfl

private def formalMatrixCornerThreeEquiv {R : Type u} [Ring R] {n : ℕ} (hn : 3 ≤ n) (s : R)
    (hs : s ∈ Subring.center R) :
    FormalMatrixRing R 3 s hs ≃+*
      (isIdempotentElem_formalMatrixCornerThreeIdem R n s hs).Corner where
  toFun A :=
    ⟨embedThree n s hs A, ⟨embedThree n s hs A, by
      ext i j hij
      · rw [formalMatrixCornerThree_mul_diag]
        by_cases hi : i.val < 3 <;> simp [hi]
      · rw [formalMatrixCornerThree_mul_offDiag]
        by_cases h : i.val < 3 ∧ j.val < 3 <;> simp [h]⟩⟩
  invFun x :=
    { diag := fun i ↦ x.1.diag ⟨i.1, by omega⟩
      offDiag := fun i j hij ↦ x.1.offDiag ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        (fun h ↦ hij (Fin.ext (Fin.mk.inj h))) }
  left_inv A := by
    ext i j hij
    · simp [i.isLt]
    · simp [i.isLt, j.isLt]
  right_inv x := by
    obtain ⟨y, hy⟩ := x.2
    refine Subtype.ext ?_
    ext i j hij
    · by_cases hi : i.val < 3
      · simp [hi]
      · have hxy : x.1.diag i =
            (formalMatrixCornerThreeIdem R n s hs * y *
              formalMatrixCornerThreeIdem R n s hs).diag i :=
          congrArg (fun Z : FormalMatrixRing R n s hs ↦ Z.diag i) hy.symm
        rw [hxy, formalMatrixCornerThree_mul_diag]
        simp [hi]
    · by_cases h : i.val < 3 ∧ j.val < 3
      · simp [h]
      · have hxy : x.1.offDiag i j hij =
            (formalMatrixCornerThreeIdem R n s hs * y *
              formalMatrixCornerThreeIdem R n s hs).offDiag i j hij :=
          congrArg (fun Z : FormalMatrixRing R n s hs ↦ Z.offDiag i j hij) hy.symm
        rw [hxy, formalMatrixCornerThree_mul_offDiag]
        simp [h]
  map_mul' A B := Subtype.ext (by
    ext i j hij
    · change (embedThree n s hs (A * B)).diag i =
        (embedThree n s hs A * embedThree n s hs B).diag i
      simp only [embedThree_diag, Ring.FormalMatrix.mul_diag, embedThree_offDiag]
      by_cases hi : i.val < 3
      · simp only [hi, ↓reduceDIte]; congr 1
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
            (fun k : Fin 3 ↦ (⟨k.1, by omega⟩ : Fin n))))
          (fun k _ hk ↦ by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
            have h3 : ¬ k.val < 3 := fun hk3 ↦ hk ⟨k.1, hk3⟩ (Fin.ext rfl)
            by_cases hnik : i ≠ k <;> simp [hnik, h3])]
        refine Finset.sum_nbij (fun k : Fin 3 ↦ (⟨k.1, by omega⟩ : Fin n))
          (fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k))
          (fun k₁ _ k₂ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
          (fun k hk ↦ by
            obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hk
            exact ⟨k', Finset.mem_univ _, rfl⟩)
          (fun k _ ↦ by
            by_cases hik : (⟨i.1, hi⟩ : Fin 3) = k
            · have hnik : i = ⟨k.1, by omega⟩ := Fin.ext (Fin.mk.inj hik)
              simp [hnik]
            · have hnik : i ≠ ⟨k.1, by omega⟩ := fun h ↦ hik (Fin.ext (Fin.mk.inj h))
              simp [hik, hnik, k.isLt])
      · simp only [hi, ↓reduceDIte, zero_mul, zero_add]; symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : i ≠ k <;> simp [hk]
    · change (embedThree n s hs (A * B)).offDiag i j hij =
        (embedThree n s hs A * embedThree n s hs B).offDiag i j hij
      simp only [embedThree_offDiag, Ring.FormalMatrix.mul_offDiag, embedThree_diag]
      by_cases h : i.val < 3 ∧ j.val < 3
      · rcases h with ⟨hi, hj⟩
        simp only [hi, hj, and_self, ↓reduceDIte]; congr 1
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
            (fun k : Fin 3 ↦ (⟨k.1, by omega⟩ : Fin n))))
          (fun k _ hk ↦ by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
            have h3 : ¬ k.val < 3 := fun hk3 ↦ hk ⟨k.1, hk3⟩ (Fin.ext rfl)
            by_cases hnk : i ≠ k ∧ k ≠ j <;> simp [hnk, h3])]
        refine Finset.sum_nbij (fun k : Fin 3 ↦ (⟨k.1, by omega⟩ : Fin n))
          (fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k))
          (fun k₁ _ k₂ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
          (fun k hk ↦ by
            obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hk
            exact ⟨k', Finset.mem_univ _, rfl⟩)
          (fun k _ ↦ by
            by_cases hik : (⟨i.1, hi⟩ : Fin 3) = k
            · have hnik : i = ⟨k.1, by omega⟩ := Fin.ext (Fin.mk.inj hik)
              simp [hnik]
            · by_cases hkj : k = (⟨j.1, hj⟩ : Fin 3)
              · have hnkj : (⟨k.1, by omega⟩ : Fin n) = j := Fin.ext (Fin.mk.inj hkj)
                simp [hkj]
              · have hnik : i ≠ ⟨k.1, by omega⟩ := fun h' ↦ hik (Fin.ext (Fin.mk.inj h'))
                have hnkj : (⟨k.1, by omega⟩ : Fin n) ≠ j :=
                  fun h' ↦ hkj (Fin.ext (Fin.mk.inj h'))
                simp [hik, hkj, hnik, hnkj, k.isLt])
      · by_cases hi : i.val < 3
        · have hj : ¬ j.val < 3 := fun hj3 ↦ h ⟨hi, hj3⟩
          simp [hi, hj]
        · simp [hi])
  map_add' A B := Subtype.ext (by
    ext i j hij
    · change (embedThree n s hs (A + B)).diag i = (embedThree n s hs A + embedThree n s hs B).diag i
      by_cases hi : i.val < 3 <;> simp [hi]
    · change (embedThree n s hs (A + B)).offDiag i j hij =
        (embedThree n s hs A + embedThree n s hs B).offDiag i j hij
      by_cases h : i.val < 3 ∧ j.val < 3 <;> simp [h])

private lemma isStronglyNilCleanRing_of_isGSNC_formalMatrixThree {R : Type u} [Ring R] {s : R}
    {hs : s ∈ Subring.center R} (hM3 : IsGSNC (FormalMatrixRing R 3 s hs)) :
    Ring.IsStronglyNilCleanRing R := by
  by_cases hnt : Nontrivial R
  · refine Ring.isStronglyNilCleanRing_iff.mpr fun a ↦ ?_
    let C : FormalMatrixRing R 3 s hs := ⟨fun i ↦ if i = 0 then a else 0, fun _ _ _ ↦ 0⟩
    have hC_nu : ¬ IsUnit C := by
      rintro ⟨u, hu⟩
      have h1 : (C * u.inv).diag 1 = 1 :=
        congrArg (fun X : FormalMatrixRing R 3 s hs ↦ X.diag 1) (hu ▸ u.val_inv)
      simp [C] at h1
    obtain ⟨m, hm⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hM3 C hC_nu
    have hpow00 : ∀ (X : FormalMatrixRing R 3 s hs) (k : ℕ),
        (∀ i j hij, X.offDiag i j hij = 0) →
        (X ^ k).diag 0 = X.diag 0 ^ k ∧ ∀ i j hij, (X ^ k).offDiag i j hij = 0 := by
      intro X k hX; induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨ihd, iho⟩ := ih
        refine ⟨?_, fun i j hij ↦ ?_⟩
        · simp [pow_succ, Ring.FormalMatrix.mul_diag, ihd, iho, hX]
        · simp [pow_succ, Ring.FormalMatrix.mul_offDiag, iho, hX]
    rw [isStronglyNilCleanElem_iff_sub_sq_isNilpotent]
    refine ⟨m, ?_⟩
    have h00 := congrArg (fun X : FormalMatrixRing R 3 s hs ↦ X.diag 0) hm
    have hsub_off : ∀ i j hij, (C - C ^ 2).offDiag i j hij = 0 := fun i j hij ↦ by
      have hC2_off := (hpow00 C 2 (fun _ _ _ ↦ rfl)).2 i j hij
      simp [C, hC2_off]
    rw [(hpow00 (C - C ^ 2) m hsub_off).1] at h00
    have hC200 : (C ^ 2).diag 0 = a ^ 2 := (hpow00 C 2 (fun _ _ _ ↦ rfl)).1
    simpa [C, hC200] using h00
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Ring.isStronglyNilCleanRing_iff.mpr fun _ ↦
      ⟨0, 0, by simp, ⟨1, by simp⟩, Commute.zero_left 0, Subsingleton.elim _ _⟩

private def formalMatrixCornerIdem {R : Type u} [Ring R] (e q : R)
    (hs : e + q ∈ Subring.center R) : FormalMatrixRing R 3 (e + q) hs :=
  ⟨fun _ ↦ e, fun _ _ _ ↦ 0⟩

private lemma isIdempotentElem_formalMatrixCornerIdem {R : Type u} [Ring R] {e q : R}
    (he : IsIdempotentElem e) (hs : e + q ∈ Subring.center R) :
    IsIdempotentElem (formalMatrixCornerIdem e q hs) := by
  ext i j hij
  · simp [Ring.FormalMatrix.mul_diag, formalMatrixCornerIdem, he.eq]
  · simp [Ring.FormalMatrix.mul_offDiag, formalMatrixCornerIdem]

private lemma formalMatrixCornerIdem_mul_diag {R : Type u} [Ring R] {e q : R}
    {hs : e + q ∈ Subring.center R} (Y : FormalMatrixRing R 3 (e + q) hs) (i : Fin 3) :
    (formalMatrixCornerIdem e q hs * Y * formalMatrixCornerIdem e q hs).diag i =
      e * Y.diag i * e := by
  simp [Ring.FormalMatrix.mul_diag, formalMatrixCornerIdem]

private lemma formalMatrixCornerIdem_mul_offDiag {R : Type u} [Ring R] {e q : R}
    {hs : e + q ∈ Subring.center R} (Y : FormalMatrixRing R 3 (e + q) hs)
    (i j : Fin 3) (hij : i ≠ j) :
    (formalMatrixCornerIdem e q hs * Y * formalMatrixCornerIdem e q hs).offDiag i j hij =
      e * Y.offDiag i j hij * e := by
  simp [Ring.FormalMatrix.mul_offDiag, formalMatrixCornerIdem]

private def formalMatrixCornerIdemEquiv {R : Type u} [Ring R] {e q : R}
    (he : IsIdempotentElem e) (hs : e + q ∈ Subring.center R)
    (u : he.Corner) (hu : u.1 = e * (e + q) * e) (hu_center : u ∈ Subring.center he.Corner) :
    FormalMatrixRing he.Corner 3 u hu_center ≃+*
      (isIdempotentElem_formalMatrixCornerIdem he hs).Corner where
  toFun A :=
    let X : FormalMatrixRing R 3 (e + q) hs :=
      ⟨fun i ↦ (A.diag i).1, fun i j hij ↦ (A.offDiag i j hij).1⟩
    ⟨X, ⟨X, by
      ext i j hij
      · rw [formalMatrixCornerIdem_mul_diag]; simp [X]
      · rw [formalMatrixCornerIdem_mul_offDiag]; simp [X]⟩⟩
  invFun x :=
    { diag := fun i ↦ ⟨x.1.diag i, by
        obtain ⟨Y, hY⟩ := x.2
        have h := congrArg (fun Z : FormalMatrixRing R 3 (e + q) hs ↦ Z.diag i) hY.symm
        rw [formalMatrixCornerIdem_mul_diag] at h; exact ⟨Y.diag i, h.symm⟩⟩
      offDiag := fun i j hij ↦ ⟨x.1.offDiag i j hij, by
        obtain ⟨Y, hY⟩ := x.2
        have h :=
          congrArg (fun Z : FormalMatrixRing R 3 (e + q) hs ↦ Z.offDiag i j hij) hY.symm
        rw [formalMatrixCornerIdem_mul_offDiag] at h; exact ⟨Y.offDiag i j hij, h.symm⟩⟩ }
  left_inv _ := by ext <;> rfl
  right_inv _ := Subtype.ext (by ext <;> rfl)
  map_mul' A B := Subtype.ext (by
    have hu_pow_mul : ∀ (m : ℕ) (a b : he.Corner),
        (u ^ m).1 * (a.1 * b.1) = (e + q) ^ m * (a.1 * b.1) := fun m a b ↦ by
      obtain ⟨y, hy⟩ := a.2
      have ha : e * a.1 = a.1 := by
        have h1 : e * (e * y) = e * y := by rw [← mul_assoc, he.eq]
        rw [← hy, ← mul_assoc e (e * y) e, h1]
      induction m with
      | zero =>
        rw [pow_zero, pow_zero, one_mul]; exact (mul_assoc e a.1 b.1).symm.trans (by rw [ha])
      | succ m ih =>
        rw [pow_succ', pow_succ']; change (u * u ^ m).1 * (a.1 * b.1) = _
        have hu1 : u.1 = (e + q) * e := by
          calc u.1 = e * (e + q) * e := hu
            _ = ((e + q) * e) * e := by rw [Subring.mem_center_iff.mp hs e]
            _ = (e + q) * (e * e) := by simp only [mul_assoc]
            _ = (e + q) * e := by rw [he.eq]
        have hmul : (u * u ^ m).1 = u.1 * (u ^ m).1 := rfl
        rw [hmul, hu1, mul_assoc, mul_assoc, ih, ← mul_assoc e]
        have he_comm : e * (e + q) ^ m = (e + q) ^ m * e :=
          (Commute.pow_right (Subring.mem_center_iff.mp hs e) m).eq
        rw [he_comm, mul_assoc, ← mul_assoc e, ha, ← mul_assoc]
    have hcoe_add : ∀ a b : he.Corner, (a + b).1 = a.1 + b.1 := fun _ _ ↦ rfl
    have hcoe_mul : ∀ a b : he.Corner, (a * b).1 = a.1 * b.1 := fun _ _ ↦ rfl
    ext i j hij
    · change ((A * B).diag i).1 =
        (({ diag := fun i ↦ (A.diag i).1, offDiag := fun i j hij ↦ (A.offDiag i j hij).1 } :
            FormalMatrixRing R 3 (e + q) hs) *
          { diag := fun i ↦ (B.diag i).1,
            offDiag := fun i j hij ↦ (B.offDiag i j hij).1 }).diag i
      simp only [Ring.FormalMatrix.mul_diag, Fin.sum_univ_three, hcoe_add, hcoe_mul]
      have ht : ∀ k : Fin 3, (if hk : i ≠ k then
          (formalMatrixPairing he.Corner 3 u hu_center).mulDiag hk
            (A.offDiag i k hk) (B.offDiag k i hk.symm) else 0).1 =
          if hk : i ≠ k then (formalMatrixPairing R 3 (e + q) hs).mulDiag hk
            (A.offDiag i k hk).1 (B.offDiag k i hk.symm).1 else 0 := fun k ↦ by
        by_cases hik : i = k
        · simp [hik]
        · simp [hik, hu_pow_mul 2]
      simp only [ht]
    · change ((A * B).offDiag i j hij).1 =
        (({ diag := fun i ↦ (A.diag i).1, offDiag := fun i j hij ↦ (A.offDiag i j hij).1 } :
            FormalMatrixRing R 3 (e + q) hs) *
          { diag := fun i ↦ (B.diag i).1,
            offDiag := fun i j hij ↦ (B.offDiag i j hij).1 }).offDiag i j hij
      simp only [Ring.FormalMatrix.mul_offDiag, Fin.sum_univ_three, hcoe_add, hcoe_mul,
        op_smul_eq_mul, smul_eq_mul]
      have ht : ∀ k : Fin 3, (if hk : i ≠ k ∧ k ≠ j then
          (formalMatrixPairing he.Corner 3 u hu_center).mulOff hk.1 hk.2 hij
            (A.offDiag i k hk.1) (B.offDiag k j hk.2) else 0).1 =
          if hk : i ≠ k ∧ k ≠ j then (formalMatrixPairing R 3 (e + q) hs).mulOff hk.1 hk.2 hij
            (A.offDiag i k hk.1).1 (B.offDiag k j hk.2).1 else 0 := fun k ↦ by
        by_cases hk : i ≠ k ∧ k ≠ j
        · simp [hk]
          simpa only [pow_one] using hu_pow_mul 1 (A.offDiag i k hk.1) (B.offDiag k j hk.2)
        · simp [hk]
      simp only [ht])
  map_add' _ _ := Subtype.ext (by ext <;> rfl)

private noncomputable def matrixThreeEquivFormalMatrixUnit {S : Type u} [Ring S] (u : S)
    (hu_center : u ∈ Subring.center S) (hu_unit : IsUnit u) :
    Matrix (Fin 3) (Fin 3) S ≃+* FormalMatrixRing S 3 u hu_center :=
  let huinv : S := ↑hu_unit.unit⁻¹
  have hu_huinv : u * huinv = 1 := hu_unit.mul_val_inv
  have huinv_hu : huinv * u = 1 := hu_unit.val_inv_mul
  have huc : ∀ r : S, r * u = u * r := Subring.mem_center_iff.mp hu_center
  have huinv_c : ∀ r : S, r * huinv = huinv * r := fun r ↦ by
    calc r * huinv = (huinv * u) * (r * huinv) := by rw [huinv_hu, one_mul]
      _ = huinv * (u * r) * huinv := by simp only [mul_assoc]
      _ = huinv * (r * u) * huinv := by rw [huc]
      _ = huinv * r * (u * huinv) := by simp only [mul_assoc]
      _ = huinv * r := by rw [hu_huinv, mul_one]
  { toFun := fun M ↦ ⟨fun i ↦ M i i, fun i j _ ↦ huinv * M i j⟩
    invFun := fun A ↦ Matrix.of fun i j ↦ if hij : i = j then A.diag i else u * A.offDiag i j hij
    left_inv := fun M ↦ Matrix.ext fun i j ↦ by
      by_cases hij : i = j <;> simp [hij, ← mul_assoc, hu_huinv]
    right_inv := fun A ↦ by
      ext i j hij
      · simp
      · simp [hij, ← mul_assoc, huinv_hu]
    map_mul' := fun M N ↦ by
      ext i j hij
      · simp only [Ring.FormalMatrix.mul_diag, Matrix.mul_apply, formalMatrixPairing_mulDiag]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        rw [← Finset.sum_erase_add Finset.univ (fun k ↦ if hk : i ≠ k then
            u ^ 2 * ((huinv * M i k) * (huinv * N k i)) else 0) (Finset.mem_univ i)]
        simp only [ne_eq, not_true_eq_false, ↓reduceDIte, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp only [hik, sq]
        calc M i k * N k i
            = (u * (huinv * M i k)) * (u * (huinv * N k i)) := by
              simp only [← mul_assoc, hu_huinv, one_mul]
          _ = u * ((huinv * M i k) * u) * (huinv * N k i) := by simp only [mul_assoc]
          _ = u * (u * (huinv * M i k)) * (huinv * N k i) := by rw [huc]
          _ = u * u * (huinv * M i k * (huinv * N k i)) := by simp only [mul_assoc]
      · simp only [Ring.FormalMatrix.mul_offDiag, Matrix.mul_apply, op_smul_eq_mul,
          smul_eq_mul, Finset.mul_sum, formalMatrixPairing_mulOff]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hsum : (∑ k : Fin 3, if hk : i ≠ k ∧ k ≠ j then
              u * ((huinv * M i k) * (huinv * N k j)) else 0) =
            ∑ k ∈ (Finset.univ.erase i).erase j, huinv * (M i k * N k j) := by
          rw [← Finset.sum_erase_add Finset.univ (fun k ↦ if hk : i ≠ k ∧ k ≠ j then
              u * ((huinv * M i k) * (huinv * N k j)) else 0) (Finset.mem_univ i),
            ← Finset.sum_erase_add (Finset.univ.erase i) (fun k ↦ if hk : i ≠ k ∧ k ≠ j then
              u * ((huinv * M i k) * (huinv * N k j)) else 0)
              (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceDIte, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
          simp only [hik, hkj, and_self]
          calc u * ((huinv * M i k) * (huinv * N k j))
              = (u * (huinv * M i k)) * (huinv * N k j) := by simp only [mul_assoc]
            _ = M i k * (huinv * N k j) := by rw [← mul_assoc u, hu_huinv, one_mul]
            _ = (M i k * huinv) * N k j := by simp only [mul_assoc]
            _ = (huinv * M i k) * N k j := by rw [huinv_c]
            _ = huinv * (M i k * N k j) := by simp only [mul_assoc]
        rw [hsum, ← mul_assoc, ← huinv_c (M i i), mul_assoc, ← mul_assoc huinv (M i j), add_assoc]
    map_add' := fun M N ↦ by ext i j hij <;> simp [mul_add] }

/-- **Corollary 4.40(i)**: For $n \ge 3$ and $s \in \mathrm{Z}(R)$, if
$\mathrm{M}_n(R; s)$ is GSNC, then $R$ is GSNC and $s \in J(R)$. -/
theorem isGSNC_formalMatrixRing_imp (R : Type u) [Ring R] {n : ℕ} (hn : 3 ≤ n)
    (s : R) (hs : s ∈ Subring.center R)
    (hM : IsGSNC (FormalMatrixRing R n s hs)) :
    IsGSNC R ∧ s ∈ Ring.jacobson R := by
  have hM3 : IsGSNC (FormalMatrixRing R 3 s hs) :=
    isGSNC_of_ringEquiv (formalMatrixCornerThreeEquiv hn s hs).symm
      (hM.isGSNC_corner (isIdempotentElem_formalMatrixCornerThreeIdem R n s hs))
  have hSNC : Ring.IsStronglyNilCleanRing R :=
    isStronglyNilCleanRing_of_isGSNC_formalMatrixThree hM3
  refine ⟨@isGSNC_of_isStronglyNilCleanRing R _ hSNC, ?_⟩
  by_contra hsJ
  obtain ⟨e, q, he, ⟨kq, hkq⟩, hcomm, rfl⟩ := Ring.isStronglyNilCleanRing_iff.mp hSNC s
  have he0 : e ≠ 0 := by
    rintro rfl; rw [zero_add] at hsJ; apply hsJ
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]; intro r
    have hrq : IsNilpotent (r * q) := ⟨kq, by
      have hc : Commute r q := by
        have := Subring.mem_center_iff.mp hs r; rwa [zero_add] at this
      rw [hc.mul_pow, hkq, mul_zero]⟩
    exact hrq.isUnit_one_add
  have hntC : Nontrivial he.Corner :=
    ⟨⟨⟨e, ⟨e, by simp [he.eq]⟩⟩, 0, fun h ↦ he0 (congrArg Subtype.val h)⟩⟩
  let u : he.Corner := ⟨e * (e + q) * e, ⟨e + q, rfl⟩⟩
  have hu_center : u ∈ Subring.center he.Corner := Subring.mem_center_iff.mpr fun x ↦ by
    obtain ⟨y, hy⟩ := x.2
    set rx : R := x.1
    have hx_eq : e * rx * e = rx := by
      have h1 : e * (e * y) = e * y := by rw [← mul_assoc, he.eq]
      have h2 : (e * y * e) * e = e * y * e := by rw [mul_assoc (e * y), he.eq]
      have h3 : rx = e * y * e := hy.symm
      rw [h3]
      calc e * (e * y * e) * e
          = (e * (e * y) * e) * e := by simp only [mul_assoc]
        _ = (e * y * e) * e := by rw [h1]
        _ = e * y * e := h2
    have hrx_e : rx * e = rx := by rw [← hx_eq, mul_assoc, he.eq]
    have he_rx : e * rx = rx := by
      calc e * rx = e * (e * rx * e) := by rw [hx_eq]
        _ = (e * e) * rx * e := by simp only [mul_assoc]
        _ = e * rx * e := by rw [he.eq]
        _ = rx := hx_eq
    have hsc : rx * (e + q) = (e + q) * rx := Subring.mem_center_iff.mp hs rx
    refine Subtype.ext ?_
    change rx * (e * (e + q) * e) = e * (e + q) * e * rx
    calc rx * (e * (e + q) * e)
        = ((rx * e) * (e + q)) * e := by simp only [mul_assoc]
      _ = (rx * (e + q)) * e := by rw [hrx_e]
      _ = ((e + q) * rx) * e := by rw [hsc]
      _ = (e + q) * (rx * e) := by simp only [mul_assoc]
      _ = (e + q) * rx := by rw [hrx_e]
      _ = (e + q) * (e * rx) := by rw [he_rx]
      _ = ((e + q) * e) * rx := by simp only [mul_assoc]
      _ = (e * (e + q)) * rx := by rw [Subring.mem_center_iff.mp hs e]
      _ = (e * (e + q)) * (e * rx) := by rw [he_rx]
      _ = e * (e + q) * e * rx := by simp only [mul_assoc]
  have hu_unit : IsUnit u := by
    let q' : he.Corner := ⟨e * q * e, ⟨q, rfl⟩⟩
    have hq'_nil : IsNilpotent q' := by
      refine ⟨kq, Subtype.ext ?_⟩
      have hpow : ∀ m : ℕ, (q' ^ (m + 1)).1 = e * q ^ (m + 1) * e := fun m ↦ by
        induction m with
        | zero => rw [Nat.zero_add, pow_one, pow_one]
        | succ m ih =>
          rw [pow_succ]; change (q' ^ (m + 1)).1 * (e * q * e) = _; rw [ih]
          calc e * q ^ (m + 1) * e * (e * q * e)
              = e * q ^ (m + 1) * (e * e) * q * e := by simp only [mul_assoc]
            _ = e * (q ^ (m + 1) * e) * q * e := by rw [he.eq]; simp only [mul_assoc]
            _ = e * (e * q ^ (m + 1)) * q * e := by rw [← (hcomm.pow_right (m + 1)).eq]
            _ = (e * e) * (q ^ (m + 1) * q) * e := by simp only [mul_assoc]
            _ = e * q ^ (m + 2) * e := by rw [he.eq, ← pow_succ]
      rcases Nat.eq_zero_or_pos kq with rfl | hkpos
      · simp at hkq; have : Subsingleton R := subsingleton_of_zero_eq_one hkq.symm
        exact Subsingleton.elim _ _
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : kq ≠ 0)
        rw [hpow m, hkq, mul_zero, zero_mul]; rfl
    have hu_eq : u = 1 + q' := Subtype.ext (by
      change e * (e + q) * e = e + e * q * e; rw [mul_add, add_mul, he.eq, he.eq])
    rw [hu_eq]; exact hq'_nil.isUnit_one_add
  exact not_isGSNC_matrix_three (S := he.Corner)
    (isGSNC_of_ringEquiv (matrixThreeEquivFormalMatrixUnit u hu_center hu_unit).symm
      (isGSNC_of_ringEquiv (formalMatrixCornerIdemEquiv he hs u rfl hu_center).symm
        (hM3.isGSNC_corner (isIdempotentElem_formalMatrixCornerIdem he hs))))

private lemma formalMatrix_nil_pow_factor {R : Type u} [Ring R] {n : ℕ} {s : R}
    {hs : s ∈ Subring.center R} (A : FormalMatrixRing R n s hs)
    (hdiag : ∀ i : Fin n, ∃ c : R, A.diag i = s * c) :
    ∀ t : ℕ,
      (∀ i, ∃ c, (A ^ (2 * t)).diag i = s ^ t * c) ∧
      (∀ i j hij, ∃ c, (A ^ (2 * t)).offDiag i j hij = s ^ t * c) ∧
      (∀ i, ∃ c, (A ^ (2 * t + 1)).diag i = s ^ (t + 1) * c) ∧
      (∀ i j hij, ∃ c, (A ^ (2 * t + 1)).offDiag i j hij = s ^ t * c) := by
  have hs_c : ∀ r : R, r * s = s * r := fun r ↦ Subring.mem_center_iff.mp hs r
  have hsc : ∀ (m : ℕ) (r : R), r * s ^ m = s ^ m * r := fun m r ↦
    (Commute.pow_right (Subring.mem_center_iff.mp hs r) m).eq
  intro t; induction t with
  | zero =>
    refine ⟨fun i ↦ ⟨1, by simp⟩, fun i j hij ↦ ⟨0, by simp⟩,
      fun i ↦ by simpa using hdiag i, fun i j hij ↦ ⟨A.offDiag i j hij, by simp⟩⟩
  | succ t ih =>
    obtain ⟨_, _, ih_od, ih_oo⟩ := ih
    have heven_d : ∀ i, ∃ c, (A ^ (2 * (t + 1))).diag i = s ^ (t + 1) * c := fun i ↦ by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, pow_succ, Ring.FormalMatrix.mul_diag]
      obtain ⟨c0, hc0⟩ := ih_od i
      have hsum : ∃ c, (∑ k : Fin n, if hk : i ≠ k then
          (formalMatrixPairing R n s hs).mulDiag hk ((A ^ (2 * t + 1)).offDiag i k hk)
            (A.offDiag k i hk.symm) else 0) = s ^ (t + 1) * c := by
        have hterm : ∀ k : Fin n, ∃ c, (if hk : i ≠ k then
            (formalMatrixPairing R n s hs).mulDiag hk ((A ^ (2 * t + 1)).offDiag i k hk)
              (A.offDiag k i hk.symm) else 0) = s ^ (t + 1) * c := fun k ↦ by
          split_ifs with hk
          · obtain ⟨c1, hc1⟩ := ih_oo i k hk
            refine ⟨s * (c1 * A.offDiag k i hk.symm), ?_⟩
            rw [formalMatrixPairing_mulDiag, hc1, sq, show s ^ (t + 1) =
              s ^ t * s from pow_succ s t]
            calc s * s * (s ^ t * c1 * A.offDiag k i hk.symm)
                = ((s * s) * s ^ t) * (c1 * A.offDiag k i hk.symm) := by simp only [mul_assoc]
              _ = (s ^ t * (s * s)) * (c1 * A.offDiag k i hk.symm) := by rw [hsc t (s * s)]
              _ = (s ^ t * s) * (s * (c1 * A.offDiag k i hk.symm)) := by simp only [mul_assoc]
          · exact ⟨0, (mul_zero _).symm⟩
        choose cf hcf using hterm
        exact ⟨∑ k : Fin n, cf k, by simp_rw [hcf, ← Finset.mul_sum]⟩
      obtain ⟨cs, hcs⟩ := hsum
      exact ⟨c0 * A.diag i + cs, by rw [hc0, hcs, mul_add, mul_assoc]⟩
    have heven_o : ∀ i j hij,
        ∃ c, (A ^ (2 * (t + 1))).offDiag i j hij = s ^ (t + 1) * c := fun i j hij ↦ by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, pow_succ, Ring.FormalMatrix.mul_offDiag]
      obtain ⟨c1, hc1⟩ := ih_od i
      obtain ⟨c2, hc2⟩ := ih_oo i j hij
      obtain ⟨c3, hc3⟩ := hdiag j
      have h2 : MulOpposite.op (A.diag j) • (A ^ (2 * t + 1)).offDiag i j hij =
          s ^ (t + 1) * (c2 * c3) := by
        rw [op_smul_eq_mul, hc2, hc3, pow_succ']
        calc (s ^ t * c2) * (s * c3) = s ^ t * ((c2 * s) * c3) := by simp only [mul_assoc]
          _ = s ^ t * ((s * c2) * c3) := by rw [hs_c c2]
          _ = (s ^ t * s) * (c2 * c3) := by simp only [mul_assoc]
          _ = (s * s ^ t) * (c2 * c3) := by rw [hsc t s]
      have hsum : ∃ c, (∑ k : Fin n, if hk : i ≠ k ∧ k ≠ j then
          (formalMatrixPairing R n s hs).mulOff hk.1 hk.2 hij
            ((A ^ (2 * t + 1)).offDiag i k hk.1) (A.offDiag k j hk.2) else 0) =
          s ^ (t + 1) * c := by
        have hterm : ∀ k : Fin n, ∃ c, (if hk : i ≠ k ∧ k ≠ j then
            (formalMatrixPairing R n s hs).mulOff hk.1 hk.2 hij
              ((A ^ (2 * t + 1)).offDiag i k hk.1) (A.offDiag k j hk.2) else 0) =
            s ^ (t + 1) * c := fun k ↦ by
          split_ifs with hk
          · obtain ⟨c4, hc4⟩ := ih_oo i k hk.1
            refine ⟨c4 * A.offDiag k j hk.2, ?_⟩
            rw [formalMatrixPairing_mulOff, hc4, pow_succ']
            simp only [mul_assoc]
          · exact ⟨0, (mul_zero _).symm⟩
        choose cf hcf using hterm
        exact ⟨∑ k : Fin n, cf k, by simp_rw [hcf, ← Finset.mul_sum]⟩
      obtain ⟨cs, hcs⟩ := hsum
      refine ⟨c1 * A.offDiag i j hij + c2 * c3 + cs, ?_⟩
      rw [smul_eq_mul, hc1, h2, hcs, mul_add, mul_add, mul_assoc]
    refine ⟨heven_d, heven_o, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [pow_succ, Ring.FormalMatrix.mul_diag]
      obtain ⟨c1, hc1⟩ := heven_d i
      obtain ⟨c2, hc2⟩ := hdiag i
      have h1 : (A ^ (2 * (t + 1))).diag i * A.diag i = s ^ (t + 2) * (c1 * c2) := by
        rw [hc1, hc2, show s ^ (t + 2) = s ^ (t + 1) * s from pow_succ s (t + 1)]
        calc (s ^ (t + 1) * c1) * (s * c2)
            = s ^ (t + 1) * ((c1 * s) * c2) := by simp only [mul_assoc]
          _ = s ^ (t + 1) * ((s * c1) * c2) := by rw [hs_c c1]
          _ = (s ^ (t + 1) * s) * (c1 * c2) := by simp only [mul_assoc]
      have hsum : ∃ c, (∑ k : Fin n, if hk : i ≠ k then
          (formalMatrixPairing R n s hs).mulDiag hk ((A ^ (2 * (t + 1))).offDiag i k hk)
            (A.offDiag k i hk.symm) else 0) = s ^ (t + 2) * c := by
        have hterm : ∀ k : Fin n, ∃ c, (if hk : i ≠ k then
            (formalMatrixPairing R n s hs).mulDiag hk ((A ^ (2 * (t + 1))).offDiag i k hk)
              (A.offDiag k i hk.symm) else 0) = s ^ (t + 2) * c := fun k ↦ by
          split_ifs with hk
          · obtain ⟨c3, hc3⟩ := heven_o i k hk
            refine ⟨s * (c3 * A.offDiag k i hk.symm), ?_⟩
            rw [formalMatrixPairing_mulDiag, hc3, sq,
              show s ^ (t + 2) = s * s ^ (t + 1) from pow_succ' s (t + 1)]
            calc s * s * (s ^ (t + 1) * c3 * A.offDiag k i hk.symm)
                = s * (s * s ^ (t + 1)) * (c3 * A.offDiag k i hk.symm) := by simp only [mul_assoc]
              _ = s * (s ^ (t + 1) * s) * (c3 * A.offDiag k i hk.symm) := by rw [hsc (t + 1) s]
              _ = (s * s ^ (t + 1)) * (s * (c3 * A.offDiag k i hk.symm)) := by
                simp only [mul_assoc]
          · exact ⟨0, (mul_zero _).symm⟩
        choose cf hcf using hterm
        exact ⟨∑ k : Fin n, cf k, by simp_rw [hcf, ← Finset.mul_sum]⟩
      obtain ⟨cs, hcs⟩ := hsum
      exact ⟨c1 * c2 + cs, by rw [h1, hcs, mul_add]⟩
    · rw [pow_succ, Ring.FormalMatrix.mul_offDiag]
      obtain ⟨c1, hc1⟩ := heven_d i
      obtain ⟨c2, hc2⟩ := heven_o i j hij
      obtain ⟨c3, hc3⟩ := hdiag j
      have h2 : MulOpposite.op (A.diag j) • (A ^ (2 * (t + 1))).offDiag i j hij =
          s ^ (t + 1) * (c2 * (s * c3)) := by
        rw [op_smul_eq_mul, hc2, hc3, mul_assoc]
      have hsum : ∃ c, (∑ k : Fin n, if hk : i ≠ k ∧ k ≠ j then
          (formalMatrixPairing R n s hs).mulOff hk.1 hk.2 hij
            ((A ^ (2 * (t + 1))).offDiag i k hk.1) (A.offDiag k j hk.2) else 0) =
          s ^ (t + 1) * c := by
        have hterm : ∀ k : Fin n, ∃ c, (if hk : i ≠ k ∧ k ≠ j then
            (formalMatrixPairing R n s hs).mulOff hk.1 hk.2 hij
              ((A ^ (2 * (t + 1))).offDiag i k hk.1) (A.offDiag k j hk.2) else 0) =
            s ^ (t + 1) * c := fun k ↦ by
          split_ifs with hk
          · obtain ⟨c4, hc4⟩ := heven_o i k hk.1
            refine ⟨s * (c4 * A.offDiag k j hk.2), ?_⟩
            rw [formalMatrixPairing_mulOff, hc4]
            calc s * (s ^ (t + 1) * c4 * A.offDiag k j hk.2)
                = (s * s ^ (t + 1)) * (c4 * A.offDiag k j hk.2) := by simp only [mul_assoc]
              _ = (s ^ (t + 1) * s) * (c4 * A.offDiag k j hk.2) := by rw [← hsc (t + 1) s]
              _ = s ^ (t + 1) * (s * (c4 * A.offDiag k j hk.2)) := by simp only [mul_assoc]
          · exact ⟨0, (mul_zero _).symm⟩
        choose cf hcf using hterm
        exact ⟨∑ k : Fin n, cf k, by simp_rw [hcf, ← Finset.mul_sum]⟩
      obtain ⟨cs, hcs⟩ := hsum
      refine ⟨c1 * A.offDiag i j hij + c2 * (s * c3) + cs, ?_⟩
      rw [smul_eq_mul, hc1, h2, hcs, mul_add, mul_add, mul_assoc]

/-- **Corollary 4.40(ii)**: If $R$ is strongly nil-clean and
$s \in \mathrm{Z}(R) \cap \mathrm{Nil}(R)$, then $\mathrm{M}_n(R; s)$ is GSNC. -/
theorem isGSNC_formalMatrixRing_of_isStronglyNilCleanRing (R : Type u) [Ring R] (n : ℕ)
    (s : R) (hs : s ∈ Subring.center R) (hR : Ring.IsStronglyNilCleanRing R)
    (hsnil : IsNilpotent s) :
    IsGSNC (FormalMatrixRing R n s hs) := by
  let Is := Ideal.span {s}
  have _ : Is.IsTwoSided := ideal_span_singleton_isTwoSided fun r ↦
    (Subring.mem_center_iff.mp hs r).symm
  let π : FormalMatrixRing R n s hs →+* (Fin n → (R ⧸ Is)) :=
    { toFun := fun A i ↦ Ideal.Quotient.mk Is (A.diag i)
      map_one' := funext fun i ↦ by rw [Ring.FormalMatrix.one_diag, map_one]; rfl
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_mul' := fun A B ↦ funext fun i ↦ by
        rw [Pi.mul_apply, Ring.FormalMatrix.mul_diag, map_add, map_mul, map_sum]
        have hzero : (∑ k : Fin n, Ideal.Quotient.mk Is (if hk : i ≠ k then
            (formalMatrixPairing R n s hs).mulDiag hk
              (A.offDiag i k hk) (B.offDiag k i hk.symm) else 0)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            split_ifs with hk
            · rw [formalMatrixPairing_mulDiag, sq, mul_assoc]
              exact Ideal.Quotient.eq_zero_iff_mem.mpr
                (Ideal.mul_mem_right _ Is (Ideal.subset_span (Set.mem_singleton s)))
            · simp
        rw [hzero, add_zero] }
  have hsurj : Function.Surjective π := fun f ↦ by
    choose g hg using fun i ↦ Ideal.Quotient.mk_surjective (f i)
    exact ⟨⟨g, fun _ _ _ ↦ 0⟩, funext fun i ↦ by simp [π, hg]⟩
  have hker : ∀ A : FormalMatrixRing R n s hs, π A = 0 → IsNilpotent A := by
    intro A hA0
    have hdiag : ∀ i : Fin n, ∃ c : R, A.diag i = s * c := fun i ↦ by
      have hm : A.diag i ∈ Is := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hA0 i)
      rw [Submodule.mem_span_singleton] at hm; obtain ⟨c, hc⟩ := hm
      exact ⟨c, by rw [← hc, smul_eq_mul, (Subring.mem_center_iff.mp hs c).symm]⟩
    obtain ⟨m, hm⟩ := hsnil
    refine ⟨2 * m, ?_⟩
    ext i j hij
    · obtain ⟨c, hc⟩ := (formalMatrix_nil_pow_factor A hdiag m).1 i
      simp [hc, hm]
    · obtain ⟨c, hc⟩ := (formalMatrix_nil_pow_factor A hdiag m).2.1 i j hij
      simp [hc, hm]
  rw [isGSNC_iff_of_surjective_nil_ker π hsurj hker]
  have hRq : Ring.IsStronglyNilCleanRing (R ⧸ Is) := Ring.isStronglyNilCleanRing_iff.mpr fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨e, q0, he, ⟨k, hk⟩, hcomm, rfl⟩ := Ring.isStronglyNilCleanRing_iff.mp hR r
    exact ⟨Ideal.Quotient.mk Is e, Ideal.Quotient.mk Is q0,
      by rw [IsIdempotentElem, ← map_mul, he.eq], ⟨k, by rw [← map_pow, hk, map_zero]⟩,
      by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hcomm.eq], map_add _ _ _⟩
  exact @isGSNC_of_isStronglyNilCleanRing (Fin n → (R ⧸ Is)) _ (isStronglyNilCleanRing_pi' hRq)

end FormalMatrices

end Papers.arxiv_2404_10651
