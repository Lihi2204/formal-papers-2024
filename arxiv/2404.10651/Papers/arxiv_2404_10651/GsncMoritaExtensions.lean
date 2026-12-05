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

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Morita.Context.Defs
public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Papers.arxiv_2404_10651.GsncExtensions

import Mathlib.Tactic.FinCases

/-!
# Morita Contexts and Triangular Matrix Rings for GSNC Rings

This module formalizes Section 4 (Part 3E-1: Theorem 4.36 through Corollary 4.38 and Corollary
4.43, labeled `\label{thm3.35}` through `\label{cor3.37}` and `\label{cor3.38}` at line 1320 in
the TeX source) of Peter Danchev, Omid Hasanzadeh, Arash Javan, and Ahmad Moussavi, *Rings whose
Non-Invertible Elements are Strongly Nil-Clean* (`arXiv:2404.10651v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_10651.isGSNC_moritaContextRing_iff`: Theorem 4.36 (`\label{thm3.35}`,
  repaired with `[Nontrivial A] [Nontrivial B]`) on canonical Morita context rings
  `C.MatrixRing` (`Algebra.MoritaPairing ℤ A B M N`) with nilpotent trace ideals
  `C.fstTraceIdeal` and `C.sndTraceIdeal`.
- `Papers.arxiv_2404_10651.isGSNC_formalTriangular_iff`,
  `Papers.arxiv_2404_10651.thm3_35_cor3_36_counterexample_zero_factor`: Corollary 4.37 on formal
  triangular matrix rings `FormalTriangular R S M` and the zero-factor counterexample (`B = 0`).
- `Papers.arxiv_2404_10651.isGSNC_upperTriangular_iff`,
  `Papers.arxiv_2404_10651.cor3_37_counterexample_one`: Corollary 4.38 (`\label{cor3.37}`,
  repaired with `2 ≤ n`) and the $n = 1$ counterexample $\mathrm{T}_1(\mathbb{Z}_3)$.
- `Papers.arxiv_2404_10651.isGSNC_trivialMoritaContext_iff`: Corollary 4.43 (`\label{cor3.38}`,
  `main.tex:1320`, repaired with `[Nontrivial A] [Nontrivial B]`) on `C.MatrixRing`.

## Source correspondence

- Section 4, Theorem 4.36: `isGSNC_moritaContextRing_iff`,
  `thm3_35_cor3_36_counterexample_zero_factor`.
- Section 4, Corollary 4.37: `isGSNC_formalTriangular_iff`,
  `thm3_35_cor3_36_counterexample_zero_factor`.
- Section 4, Corollary 4.38: `isGSNC_upperTriangular_iff`,
  `cor3_37_counterexample_one`.
- Section 4, Corollary 4.43 (`\label{cor3.38}` at `main.tex:1320`):
  `isGSNC_trivialMoritaContext_iff`.

## Formalization notes

- Theorem 4.36, Corollary 4.37, and Corollary 4.43
  (`\label{cor3.38}` at `main.tex:1320`) require `[Nontrivial A] [Nontrivial B]`
  (`thm3_35_cor3_36_counterexample_zero_factor`). Corollary 4.37 also contains a minor typo
  writing "$A$ and $B$" instead of "$R$ and $S$".
- Corollary 4.38 states $n \ge 1$, whereas $\mathrm{T}_1(\mathbb{Z}_3) \cong
  \mathbb{Z}_3$ is GSNC while $\mathbb{Z}_3$ is not strongly nil-clean
  (`cor3_37_counterexample_one`); the equivalence holds for `2 ≤ n`. See
  `Papers/arxiv_2404_10651/README.md`.
-/

public section

namespace Papers.arxiv_2404_10651

open PaperLib

universe u v

/-! ### Morita contexts and triangular matrix rings (`thm3.35`–`cor3.37`, `cor3.38`) -/

section MoritaContexts

private theorem isStronglyNilCleanRing_of_ringEquiv {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) (hR : Ring.IsStronglyNilCleanRing R) : Ring.IsStronglyNilCleanRing S :=
  Ring.isStronglyNilCleanRing_iff.mpr fun y ↦ by
    simpa using (Ring.isStronglyNilCleanElement_ringEquiv_iff e (x := e.symm y)).mpr
      (Ring.isStronglyNilCleanRing_iff.mp hR (e.symm y))

private theorem isStronglyNilCleanRing_pi {ι : Type*} [Finite ι] {S : Type*} [Ring S]
    (hS : Ring.IsStronglyNilCleanRing S) : Ring.IsStronglyNilCleanRing (ι → S) :=
  @Ring.instIsStronglyNilCleanRingPi ι (fun _ ↦ S) _ _ (fun _ ↦ hS)

private theorem isGSNC_prod_iff {A : Type u} {B : Type v} [Ring A] [Ring B]
    [Nontrivial A] [Nontrivial B] :
    IsGSNC (A × B) ↔ Ring.IsStronglyNilCleanRing A ∧ Ring.IsStronglyNilCleanRing B := by
  refine ⟨fun h ↦ ⟨Ring.isStronglyNilCleanRing_iff.mpr fun a ↦ ?_,
      Ring.isStronglyNilCleanRing_iff.mpr fun b ↦ ?_⟩,
    fun ⟨hA, hB⟩ ↦ @isGSNC_of_isStronglyNilCleanRing (A × B) _
      (@Ring.instIsStronglyNilCleanRingProd A B _ _ hA hB)⟩
  · have ha_nu : ¬ IsUnit ((a, 0) : A × B) := by
      rintro ⟨u, hu⟩
      have h1 : (0 : B) = 1 := by
        have h := congrArg Prod.snd u.val_inv
        simp [hu] at h
      exact zero_ne_one h1
    obtain ⟨e, q, he, ⟨k, hk⟩, hcomm, heq⟩ := h (a, 0) ha_nu
    exact ⟨e.1, q.1, congrArg Prod.fst he.eq, ⟨k, congrArg Prod.fst hk⟩,
      congrArg Prod.fst hcomm.eq, congrArg Prod.fst heq⟩
  · have hb_nu : ¬ IsUnit ((0, b) : A × B) := by
      rintro ⟨u, hu⟩
      have h1 : (0 : A) = 1 := by
        have h := congrArg Prod.fst u.val_inv
        simp [hu] at h
      exact zero_ne_one h1
    obtain ⟨e, q, he, ⟨k, hk⟩, hcomm, heq⟩ := h (0, b) hb_nu
    exact ⟨e.2, q.2, congrArg Prod.snd he.eq, ⟨k, congrArg Prod.snd hk⟩,
      congrArg Prod.snd hcomm.eq, congrArg Prod.snd heq⟩

private lemma moritaContextRing_ker_nilpotent {A : Type u} {B : Type v} {M : Type*} {N : Type*}
    [Ring A] [Ring B] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [Module B N] [Module Aᵐᵒᵖ N] [SMulCommClass B Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing ℤ A B M N)
    {kA kB : ℕ} (hkA : C.fstTraceIdeal ^ kA = 0) (hkB : C.sndTraceIdeal ^ kB = 0)
    (x : C.MatrixRing) (hxa : x.tl ∈ C.fstTraceIdeal) (hxb : x.br ∈ C.sndTraceIdeal) :
    IsNilpotent x := by
  set I := C.fstTraceIdeal
  set J := C.sndTraceIdeal
  have hMN_JB : ∀ (m : M) (b : B) (n : N), b ∈ J →
      ∀ r, (∀ n', C.fstPairing m n' ∈ I ^ r) → C.fstPairing m (b • n) ∈ I ^ (r + 1) := by
    intro m b n hb r hm
    obtain ⟨l, q, p, rfl⟩ := C.mem_sndTraceIdeal_iff.mp hb
    rw [Finset.sum_smul, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [C.sndPairing_smul_eq_fstPairing, C.fstPairing_smul_right, pow_succ]
    exact TwoSidedIdeal.mul_mem_mul (hm (q i)) (C.fstPairing_mem_fstTraceIdeal (p i) n)
  have hNM_JA : ∀ (n : N) (a : A) (m : M), a ∈ I →
      ∀ r, (∀ m', C.sndPairing n m' ∈ J ^ r) → C.sndPairing n (a • m) ∈ J ^ (r + 1) := by
    intro n a m ha r hn
    obtain ⟨l, p, q, rfl⟩ := C.mem_fstTraceIdeal_iff.mp ha
    rw [Finset.sum_smul, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [C.fstPairing_smul_eq_sndPairing, C.sndPairing_smul_right, pow_succ]
    exact TwoSidedIdeal.mul_mem_mul (hn (p i)) (C.sndPairing_mem_sndTraceIdeal (q i) m)
  let z := x * x
  have hza : z.tl ∈ I :=
    add_mem (I.mul_mem_left x.tl x.tl hxa) (C.fstPairing_mem_fstTraceIdeal x.tr x.bl)
  have hzb : z.br ∈ J :=
    add_mem (C.sndPairing_mem_sndTraceIdeal x.bl x.tr) (J.mul_mem_left x.br x.br hxb)
  have hstep : ∀ r : ℕ,
      (x ^ (2 * r + 1)).tl ∈ I ^ (r + 1) ∧ (x ^ (2 * r + 1)).br ∈ J ^ (r + 1) ∧
      (∀ n', C.fstPairing (x ^ (2 * r + 1)).tr n' ∈ I ^ (r + 1)) ∧
      (∀ m', C.sndPairing (x ^ (2 * r + 1)).bl m' ∈ J ^ (r + 1)) := by
    intro r; induction r with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, pow_one]
      exact ⟨hxa, hxb, fun n' ↦ C.fstPairing_mem_fstTraceIdeal x.tr n',
        fun m' ↦ C.sndPairing_mem_sndTraceIdeal x.bl m'⟩
    | succ r ih =>
      obtain ⟨iha, ihb, ihm, ihn⟩ := ih
      generalize hy_def : x ^ (2 * r + 1) = y at iha ihb ihm ihn
      have hpow_eq : x ^ (2 * (r + 1) + 1) = y * z := by
        rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, sq, hy_def]
      rw [hpow_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Algebra.MoritaPairing.MatrixRing.mul_tl, Algebra.MoritaPairing.MatrixRing.mul_bl,
          map_add, C.fstPairing_smul_right]
        exact add_mem
          (pow_succ I (r + 1) ▸ TwoSidedIdeal.mul_mem_mul iha hza)
          (add_mem (pow_succ I (r + 1) ▸ TwoSidedIdeal.mul_mem_mul (ihm x.bl) hxa)
            (hMN_JB y.tr x.br x.bl hxb (r + 1) ihm))
      · rw [Algebra.MoritaPairing.MatrixRing.mul_br, Algebra.MoritaPairing.MatrixRing.mul_tr,
          map_add, C.sndPairing_smul_right]
        exact add_mem
          (add_mem (hNM_JA y.bl x.tl x.tr hxa (r + 1) ihn)
            (pow_succ J (r + 1) ▸ TwoSidedIdeal.mul_mem_mul (ihn x.tr) hxb))
          (pow_succ J (r + 1) ▸ TwoSidedIdeal.mul_mem_mul ihb hzb)
      · intro n'
        rw [Algebra.MoritaPairing.MatrixRing.mul_tr, Algebra.MoritaPairing.MatrixRing.mul_tr,
          smul_add, smul_comm y.tl (MulOpposite.op x.br) x.tr, map_add, LinearMap.add_apply,
          map_add, LinearMap.add_apply, C.fstPairing_smul_left, C.fstPairing_smul_left,
          C.fstPairing_balance, C.fstPairing_balance, C.fstPairing_smul_left]
        exact add_mem
          (add_mem
            (pow_succ I (r + 1) ▸ TwoSidedIdeal.mul_mem_mul iha
              (I.mul_mem_left x.tl _ (C.fstPairing_mem_fstTraceIdeal x.tr n')))
            (pow_succ I (r + 1) ▸ TwoSidedIdeal.mul_mem_mul iha
              (C.fstPairing_mem_fstTraceIdeal x.tr (x.br • n'))))
          (hMN_JB y.tr z.br n' hzb (r + 1) ihm)
      · intro m'
        rw [Algebra.MoritaPairing.MatrixRing.mul_bl, Algebra.MoritaPairing.MatrixRing.mul_bl,
          smul_add, smul_comm y.br (MulOpposite.op x.tl) x.bl, map_add, LinearMap.add_apply,
          map_add, LinearMap.add_apply, C.sndPairing_balance, C.sndPairing_balance,
          C.sndPairing_smul_left, C.sndPairing_smul_left, C.sndPairing_smul_left]
        exact add_mem
          (hNM_JA y.bl z.tl m' hza (r + 1) ihn)
          (add_mem
            (pow_succ J (r + 1) ▸ TwoSidedIdeal.mul_mem_mul ihb
              (C.sndPairing_mem_sndTraceIdeal x.bl (x.tl • m')))
            (pow_succ J (r + 1) ▸ TwoSidedIdeal.mul_mem_mul ihb
              (J.mul_mem_left x.br _ (C.sndPairing_mem_sndTraceIdeal x.bl m'))))
  let R0 := max kA kB
  obtain ⟨ha0, hb0, hm0, hn0⟩ := hstep R0
  have hI0 : ∀ a ∈ I ^ (R0 + 1), a = 0 := fun a ha ↦ by
    have hmem : a ∈ (⊥ : TwoSidedIdeal A) := by
      rw [← TwoSidedIdeal.zero_eq_bot, ← hkA]
      exact TwoSidedIdeal.pow_anti (by omega : kA ≤ R0 + 1) ha
    exact (TwoSidedIdeal.mem_bot A).mp hmem
  have hJ0 : ∀ b ∈ J ^ (R0 + 1), b = 0 := fun b hb ↦ by
    have hmem : b ∈ (⊥ : TwoSidedIdeal B) := by
      rw [← TwoSidedIdeal.zero_eq_bot, ← hkB]
      exact TwoSidedIdeal.pow_anti (by omega : kB ≤ R0 + 1) hb
    exact (TwoSidedIdeal.mem_bot B).mp hmem
  have ha' : (x ^ (2 * R0 + 1)).tl = 0 := hI0 _ ha0
  have hb' : (x ^ (2 * R0 + 1)).br = 0 := hJ0 _ hb0
  have hm' : C.fstPairing (x ^ (2 * R0 + 1)).tr (x ^ (2 * R0 + 1)).bl = 0 := hI0 _ (hm0 _)
  have hn' : C.sndPairing (x ^ (2 * R0 + 1)).bl (x ^ (2 * R0 + 1)).tr = 0 := hJ0 _ (hn0 _)
  refine ⟨(2 * R0 + 1) + (2 * R0 + 1), ?_⟩
  rw [pow_add]
  ext
  · simp [ha', hm']
  · simp [ha', hb']
  · simp [ha', hb']
  · simp [hn', hb']

/-- **Theorem 4.36**: For a Morita context $\begin{pmatrix} A & M \\ N & B
\end{pmatrix}$ over nontrivial rings $A, B$ whose trace ideals $MN$ and $NM$ are nilpotent,
the Morita context ring is GSNC if and only if both $A$ and $B$ are strongly nil-clean. -/
theorem isGSNC_moritaContextRing_iff {A : Type u} {B : Type v} {M : Type*} {N : Type*}
    [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [Module B N] [Module Aᵐᵒᵖ N] [SMulCommClass B Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing ℤ A B M N)
    (hMN : IsNilpotent C.fstTraceIdeal) (hNM : IsNilpotent C.sndTraceIdeal) :
    IsGSNC C.MatrixRing ↔
      Ring.IsStronglyNilCleanRing A ∧ Ring.IsStronglyNilCleanRing B := by
  obtain ⟨kA, hkA⟩ := hMN
  obtain ⟨kB, hkB⟩ := hNM
  have hAnil : ∀ a ∈ C.fstTraceIdeal, IsNilpotent a := fun a ha ↦ ⟨kA, by
    have hmem : a ^ kA ∈ (⊥ : TwoSidedIdeal A) := by
      rw [← TwoSidedIdeal.zero_eq_bot, ← hkA]
      exact TwoSidedIdeal.pow_mem_pow ha kA
    exact (TwoSidedIdeal.mem_bot A).mp hmem⟩
  have hBnil : ∀ b ∈ C.sndTraceIdeal, IsNilpotent b := fun b hb ↦ ⟨kB, by
    have hmem : b ^ kB ∈ (⊥ : TwoSidedIdeal B) := by
      rw [← TwoSidedIdeal.zero_eq_bot, ← hkB]
      exact TwoSidedIdeal.pow_mem_pow hb kB
    exact (TwoSidedIdeal.mem_bot B).mp hmem⟩
  have : Nontrivial (A ⧸ C.fstTraceIdeal.asIdeal) := ⟨⟨0, 1, fun h01 ↦ by
    have h1 : (1 : A) ∈ C.fstTraceIdeal :=
      TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp h01.symm)
    obtain ⟨m, hm⟩ := hAnil 1 h1
    rw [one_pow] at hm
    exact one_ne_zero hm⟩⟩
  have : Nontrivial (B ⧸ C.sndTraceIdeal.asIdeal) := ⟨⟨0, 1, fun h01 ↦ by
    have h1 : (1 : B) ∈ C.sndTraceIdeal :=
      TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp h01.symm)
    obtain ⟨m, hm⟩ := hBnil 1 h1
    rw [one_pow] at hm
    exact one_ne_zero hm⟩⟩
  let π : C.MatrixRing →+*
      (A ⧸ C.fstTraceIdeal.asIdeal) × (B ⧸ C.sndTraceIdeal.asIdeal) :=
    { toFun := fun x ↦
        (Ideal.Quotient.mk C.fstTraceIdeal.asIdeal x.tl,
         Ideal.Quotient.mk C.sndTraceIdeal.asIdeal x.br)
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun x y ↦ Prod.ext
        (Ideal.Quotient.eq.mpr (TwoSidedIdeal.mem_asIdeal.mpr (by
          rw [Algebra.MoritaPairing.MatrixRing.mul_tl, add_sub_cancel_left]
          exact C.fstPairing_mem_fstTraceIdeal x.tr y.bl)))
        (Ideal.Quotient.eq.mpr (TwoSidedIdeal.mem_asIdeal.mpr (by
          rw [Algebra.MoritaPairing.MatrixRing.mul_br, add_sub_cancel_right]
          exact C.sndPairing_mem_sndTraceIdeal x.bl y.tr))) }
  have hker : ∀ x : C.MatrixRing, π x = 0 → IsNilpotent x := fun x hx0 ↦
    moritaContextRing_ker_nilpotent C hkA hkB x
      (TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hx0)))
      (TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hx0)))
  have hsurj : Function.Surjective π := fun ⟨qa, qb⟩ ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective qa
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective qb
    exact ⟨⟨a, 0, 0, b⟩, rfl⟩
  rw [isGSNC_iff_of_surjective_nil_ker π hsurj hker, isGSNC_prod_iff]
  exact and_congr
    (isStronglyNilCleanRing_iff_quotient_of_nil_ideal C.fstTraceIdeal hAnil).symm
    (isStronglyNilCleanRing_iff_quotient_of_nil_ideal C.sndTraceIdeal hBnil).symm

/-- **Corollary 4.43 (`\label{cor3.38}` at line 1320)**: For nontrivial rings $A, B$ and a trivial
Morita context $\begin{pmatrix} A & M \\ N & B \end{pmatrix}$ ($MN = 0$ and $NM = 0$), the
context ring is GSNC if and only if $A$ and $B$ are strongly nil-clean. -/
theorem isGSNC_trivialMoritaContext_iff {A : Type u} {B : Type v} {M : Type*} {N : Type*}
    [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [Module B N] [Module Aᵐᵒᵖ N] [SMulCommClass B Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing ℤ A B M N)
    (hMN0 : ∀ m n, C.fstPairing m n = 0) (hNM0 : ∀ n m, C.sndPairing n m = 0) :
    IsGSNC C.MatrixRing ↔
      Ring.IsStronglyNilCleanRing A ∧ Ring.IsStronglyNilCleanRing B := by
  refine isGSNC_moritaContextRing_iff C ?_ ?_
  · refine ⟨1, ?_⟩
    rw [pow_one, TwoSidedIdeal.zero_eq_bot, C.fstTraceIdeal_def]
    exact le_antisymm (TwoSidedIdeal.span_le.mpr (by
      rintro _ ⟨p, q, rfl⟩; rw [hMN0 p q]; exact zero_mem _)) bot_le
  · refine ⟨1, ?_⟩
    rw [pow_one, TwoSidedIdeal.zero_eq_bot, C.sndTraceIdeal_def]
    exact le_antisymm (TwoSidedIdeal.span_le.mpr (by
      rintro _ ⟨q, p, rfl⟩; rw [hNM0 q p]; exact zero_mem _)) bot_le

private def formalTriangularMoritaPairing (R : Type u) (S : Type v) (M : Type*)
    [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] :
    Algebra.MoritaPairing ℤ R S M PUnit.{1} where
  fstPairing := 0
  sndPairing := 0
  fstPairing_smul_left _ _ _ := by simp
  fstPairing_smul_right _ _ _ := by simp
  fstPairing_balance _ _ _ := rfl
  sndPairing_smul_left _ _ _ := by simp
  sndPairing_smul_right _ _ _ := by simp
  sndPairing_balance _ _ _ := rfl
  fstPairing_smul_eq_sndPairing _ _ _ := by simp
  sndPairing_smul_eq_fstPairing _ _ _ := rfl

private def formalTriangularEquivMorita (R : Type u) (S : Type v) (M : Type*)
    [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] :
    FormalTriangular R S M ≃+* (formalTriangularMoritaPairing R S M).MatrixRing where
  toFun x := ⟨x.fst, x.offDiag, (), x.snd⟩
  invFun y := ⟨y.tl, y.tr, y.br⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply Algebra.MoritaPairing.MatrixRing.ext
    · rw [Algebra.MoritaPairing.MatrixRing.mul_tl]
      simp [FormalTriangular.mul_fst, formalTriangularMoritaPairing]
    · simp [Algebra.MoritaPairing.MatrixRing.mul_tr, FormalTriangular.mul_offDiag]
    · rfl
    · rw [Algebra.MoritaPairing.MatrixRing.mul_br]
      simp [FormalTriangular.mul_snd, formalTriangularMoritaPairing]
  map_add' _ _ := rfl

/-- Counterexample showing Theorem 4.36 and Corollary 4.37
require both rings to be nontrivial: for $A = \mathbb{Z}_3$, $B = 0$ (`PUnit`), and $M = 0$, the
formal triangular matrix ring $\mathrm{T}(\mathbb{Z}_3, 0, 0) \cong \mathbb{Z}_3$ is GSNC even
though $\mathbb{Z}_3$ is not strongly nil-clean. -/
theorem thm3_35_cor3_36_counterexample_zero_factor :
    IsGSNC (FormalTriangular (ZMod 3) PUnit.{1} PUnit.{1}) ∧
      ¬ Ring.IsStronglyNilCleanRing (ZMod 3) := by
  let e : FormalTriangular (ZMod 3) PUnit.{1} PUnit.{1} ≃+* ZMod 3 :=
    { toFun := FormalTriangular.fst
      invFun := fun a ↦ ⟨a, (), ()⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨isGSNC_of_ringEquiv e.symm isGUNC_zmod_three.isGSNC, fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := isStronglyNilCleanElem_iff_sub_sq_isNilpotent.mp
    (Ring.isStronglyNilCleanRing_iff.mp h (2 : ZMod 3))
  have hsub : (2 : ZMod 3) - 2 ^ 2 = 1 := by decide
  rw [hsub, one_pow] at hk
  exact one_ne_zero hk

/-- **Corollary 4.37**: For nontrivial rings $R, S$ and an $(R, S)$-bimodule
$M$, `FormalTriangular R S M` is GSNC if and only if $R$ and $S$ are strongly nil-clean. -/
theorem isGSNC_formalTriangular_iff (R : Type u) (S : Type v) (M : Type*)
    [Ring R] [Ring S] [Nontrivial R] [Nontrivial S]
    [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M] :
    IsGSNC (FormalTriangular R S M) ↔
      Ring.IsStronglyNilCleanRing R ∧ Ring.IsStronglyNilCleanRing S :=
  let e := formalTriangularEquivMorita R S M
  Iff.trans ⟨isGSNC_of_ringEquiv e, isGSNC_of_ringEquiv e.symm⟩
    (isGSNC_trivialMoritaContext_iff (formalTriangularMoritaPairing R S M)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

private instance instModuleUpperTriangularRow (R : Type u) [Ring R] (m : ℕ) :
    Module (Matrix.upperTriangularSubring (Fin m) R)ᵐᵒᵖ (Fin m → R) where
  smul A v j := ∑ i : Fin m, v i * A.unop.1 i j
  one_smul v := funext fun j ↦ by
    change ∑ i : Fin m, v i * (1 : Matrix (Fin m) (Fin m) R) i j = v j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  mul_smul A B v := funext fun j ↦ by
    change ∑ i : Fin m, v i * (B.unop.1 * A.unop.1) i j =
      ∑ k : Fin m, (∑ i : Fin m, v i * B.unop.1 i k) * A.unop.1 k j
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_assoc]
  smul_zero _ := funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ zero_mul _
  smul_add A u v := funext fun j ↦ by
    change ∑ i : Fin m, (u i + v i) * A.unop.1 i j =
      (∑ i : Fin m, u i * A.unop.1 i j) + ∑ i : Fin m, v i * A.unop.1 i j
    simp only [add_mul, Finset.sum_add_distrib]
  add_smul A B v := funext fun j ↦ by
    change ∑ i : Fin m, v i * (A.unop.1 i j + B.unop.1 i j) =
      (∑ i : Fin m, v i * A.unop.1 i j) + ∑ i : Fin m, v i * B.unop.1 i j
    simp only [mul_add, Finset.sum_add_distrib]
  zero_smul v := funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ mul_zero _

private instance instSMulCommClassUpperTriangularRow (R : Type u) [Ring R] (m : ℕ) :
    SMulCommClass R (Matrix.upperTriangularSubring (Fin m) R)ᵐᵒᵖ (Fin m → R) where
  smul_comm r A v := funext fun j ↦ by
    change r * ∑ i : Fin m, v i * A.unop.1 i j = ∑ i : Fin m, (r * v i) * A.unop.1 i j
    simp only [Finset.mul_sum, mul_assoc]

/-- Counterexample showing Corollary 4.38 requires $n \ge 2$: for $n = 1$
and $R = \mathbb{Z}_3$, $\mathrm{T}_1(\mathbb{Z}_3) \cong \mathbb{Z}_3$ is GSNC even though
$\mathbb{Z}_3$ is not strongly nil-clean. -/
theorem cor3_37_counterexample_one :
    IsGSNC (Matrix.upperTriangularSubring (Fin 1) (ZMod 3)) ∧
      ¬ Ring.IsStronglyNilCleanRing (ZMod 3) := by
  let e : Matrix.upperTriangularSubring (Fin 1) (ZMod 3) ≃+* ZMod 3 :=
    { toFun := fun A ↦ A.1 0 0
      invFun := fun r ↦ ⟨Matrix.diagonal (fun _ ↦ r),
        Matrix.mem_upperTriangularSubring.mpr fun i j hij ↦
          Matrix.diagonal_apply_ne _ (ne_of_gt hij)⟩
      left_inv := fun A ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        fin_cases i; fin_cases j; rfl)
      right_inv := fun _ ↦ rfl
      map_mul' := fun A B ↦ by
        change (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0
        simp [Matrix.mul_apply]
      map_add' := fun _ _ ↦ rfl }
  exact ⟨isGSNC_of_ringEquiv e.symm isGUNC_zmod_three.isGSNC,
    thm3_35_cor3_36_counterexample_zero_factor.2⟩

/-- **Corollary 4.38**: For any ring $R$ and $n \ge 2$, $\mathrm{T}_n(R)$ is
GSNC if and only if $R$ is strongly nil-clean. -/
theorem isGSNC_upperTriangular_iff (R : Type u) [Ring R] {n : ℕ} (hn : 2 ≤ n) :
    IsGSNC (Matrix.upperTriangularSubring (Fin n) R) ↔ Ring.IsStronglyNilCleanRing R := by
  have hSNC_ut : ∀ m : ℕ, 1 ≤ m →
      (Ring.IsStronglyNilCleanRing (Matrix.upperTriangularSubring (Fin m) R) ↔
        Ring.IsStronglyNilCleanRing R) := by
    intro m hm
    let π : Matrix.upperTriangularSubring (Fin m) R →+* (Fin m → R) :=
      { toFun := fun A i ↦ A.1 i i
        map_one' := funext fun i ↦ by
          change (1 : Matrix (Fin m) (Fin m) R) i i = 1
          exact Matrix.one_apply_eq i
        map_zero' := funext fun _ ↦ rfl
        map_add' := fun _ _ ↦ funext fun _ ↦ rfl
        map_mul' := fun A B ↦ funext fun i ↦ by
          change (A.1 * B.1) i i = A.1 i i * B.1 i i
          simp only [Matrix.mul_apply]
          rw [Finset.sum_eq_single i]
          · intro k _ hki; rcases lt_or_gt_of_ne hki with hlt | hgt
            · rw [Matrix.mem_upperTriangularSubring.mp A.2 hlt, zero_mul]
            · rw [Matrix.mem_upperTriangularSubring.mp B.2 hgt, mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ i)) }
    let I : TwoSidedIdeal (Matrix.upperTriangularSubring (Fin m) R) :=
      TwoSidedIdeal.mk' {A | ∀ i, A.1 i i = 0}
        (fun _ ↦ rfl) (fun ha hb i ↦ by simp [ha i, hb i]) (fun ha i ↦ by simp [ha i])
        (fun {A B} hB i ↦ by
          change (A.1 * B.1) i i = 0; simp only [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rcases lt_trichotomy i k with hlt | rfl | hgt
          · rw [Matrix.mem_upperTriangularSubring.mp B.2 hlt, mul_zero]
          · rw [hB i, mul_zero]
          · rw [Matrix.mem_upperTriangularSubring.mp A.2 hgt, zero_mul])
        (fun {A B} hA i ↦ by
          change (A.1 * B.1) i i = 0; simp only [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rcases lt_trichotomy i k with hlt | rfl | hgt
          · rw [Matrix.mem_upperTriangularSubring.mp B.2 hlt, mul_zero]
          · rw [hA i, zero_mul]
          · rw [Matrix.mem_upperTriangularSubring.mp A.2 hgt, zero_mul])
    let e : (Matrix.upperTriangularSubring (Fin m) R ⧸ I.asIdeal) ≃+* (Fin m → R) :=
      RingEquiv.ofBijective (Ideal.Quotient.lift I.asIdeal π fun A hA ↦ by
        have hA' : ∀ i, A.1 i i = 0 := fun i ↦ by
          simpa [sub_zero] using (TwoSidedIdeal.mem_asIdeal.mp hA) i
        exact funext fun i ↦ hA' i)
        ⟨fun x y hxy ↦ by
          obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective y
          refine sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr
            fun i ↦ ?_))
          have hij : A.1 i i = B.1 i i := congrFun hxy i
          simp [hij],
         fun f ↦ ⟨Ideal.Quotient.mk I.asIdeal ⟨Matrix.diagonal f,
           Matrix.mem_upperTriangularSubring.mpr fun i j hij ↦
             Matrix.diagonal_apply_ne f (ne_of_gt hij)⟩,
           funext fun i ↦ Matrix.diagonal_apply_eq f i⟩⟩
    rw [isStronglyNilCleanRing_iff_quotient_of_nil_ideal I fun A hA ↦ ⟨m, Subtype.ext (by
      rw [Subring.coe_pow, ZeroMemClass.coe_zero]
      refine matrix_pow_eq_zero_of_strictly_upper A.1 fun i j hji ↦ ?_
      rcases lt_or_eq_of_le hji with hlt | heq
      · exact Matrix.mem_upperTriangularSubring.mp A.2 hlt
      · subst heq; simpa [sub_zero] using hA j)⟩]
    refine ⟨fun hQ ↦ ?_,
      fun hR ↦ isStronglyNilCleanRing_of_ringEquiv e.symm (isStronglyNilCleanRing_pi hR)⟩
    have hpi := isStronglyNilCleanRing_of_ringEquiv e hQ
    refine Ring.isStronglyNilCleanRing_iff.mpr fun r ↦ ?_
    obtain ⟨idF, qF, hid, ⟨k, hk⟩, hcomm, heq⟩ :=
      Ring.isStronglyNilCleanRing_iff.mp hpi (fun _ ↦ r)
    let i0 : Fin m := ⟨0, by omega⟩
    exact ⟨idF i0, qF i0, congrFun hid.eq i0, ⟨k, congrFun hk i0⟩,
      congrFun hcomm.eq i0, congrFun heq i0⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = (k + 1) + 1 := ⟨n - 2, by omega⟩
  let e : Matrix.upperTriangularSubring (Fin ((k + 1) + 1)) R ≃+*
      FormalTriangular R (Matrix.upperTriangularSubring (Fin (k + 1)) R) (Fin (k + 1) → R) :=
    { toFun := fun A ↦ ⟨A.1 0 0, fun j ↦ A.1 0 j.succ,
        ⟨fun i j ↦ A.1 i.succ j.succ, Matrix.mem_upperTriangularSubring.mpr fun i j hij ↦
          Matrix.mem_upperTriangularSubring.mp A.2 (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
      invFun := fun x ↦ ⟨Matrix.of fun i j ↦
        Fin.cases (Fin.cases x.fst (fun _ ↦ 0) j) (fun _ ↦ 0) i +
          Fin.cases (Fin.cases 0 x.offDiag j)
            (fun i' ↦ Fin.cases 0 (fun j' ↦ x.snd.1 i' j') j) i,
        Matrix.mem_upperTriangularSubring.mpr fun i j hij ↦ by
          induction i using Fin.cases with
          | zero => simp at hij
          | succ i' =>
            induction j using Fin.cases with
            | zero => simp
            | succ j' =>
              have hlt : j' < i' := Fin.succ_lt_succ_iff.mp hij
              simp [Matrix.mem_upperTriangularSubring.mp x.snd.2 hlt]⟩
      left_inv := fun A ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => simp
          | succ j' => simp
        | succ i' =>
          induction j using Fin.cases with
          | zero =>
            simp only [Matrix.of_apply, Fin.cases_succ, zero_add, Fin.cases_zero]
            exact (Matrix.mem_upperTriangularSubring.mp A.2 (Fin.succ_pos i')).symm
          | succ j' => simp)
      right_inv := fun x ↦ FormalTriangular.ext
        (by simp [Matrix.of_apply])
        (funext fun j ↦ by simp [Matrix.of_apply])
        (Subtype.ext (Matrix.ext fun i j ↦ by simp [Matrix.of_apply]))
      map_mul' := fun A B ↦ by
        have hA0 : ∀ i : Fin (k + 1), A.1 i.succ 0 = 0 := fun i ↦
          Matrix.mem_upperTriangularSubring.mp A.2 (Fin.succ_pos i)
        have hB0 : ∀ i : Fin (k + 1), B.1 i.succ 0 = 0 := fun i ↦
          Matrix.mem_upperTriangularSubring.mp B.2 (Fin.succ_pos i)
        refine FormalTriangular.ext ?_ ?_ ?_
        · change (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp [hB0]
        · refine funext fun j ↦ ?_
          change (A.1 * B.1) 0 j.succ =
            A.1 0 0 * B.1 0 j.succ + ∑ i : Fin (k + 1), A.1 0 i.succ * B.1 i.succ j.succ
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
        · refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
          change (A.1 * B.1) i.succ j.succ =
            ∑ l : Fin (k + 1), A.1 i.succ l.succ * B.1 l.succ j.succ
          rw [Matrix.mul_apply, Fin.sum_univ_succ, hA0 i, zero_mul, zero_add]
      map_add' := fun _ _ ↦ FormalTriangular.ext rfl rfl rfl }
  by_cases hnt : Nontrivial R
  · have hntB : Nontrivial (Matrix.upperTriangularSubring (Fin (k + 1)) R) :=
      ⟨⟨0, 1, zero_ne_one⟩⟩
    exact ⟨fun hT ↦ ((isGSNC_formalTriangular_iff R _ _).mp (isGSNC_of_ringEquiv e hT)).1,
      fun hR ↦ isGSNC_of_ringEquiv e.symm ((isGSNC_formalTriangular_iff R _ _).mpr
        ⟨hR, (hSNC_ut (k + 1) (by omega)).mpr hR⟩)⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsub : Subsingleton (Matrix.upperTriangularSubring (Fin ((k + 1) + 1)) R) :=
      ⟨fun A B ↦ Subtype.ext (Matrix.ext fun i j ↦ Subsingleton.elim _ _)⟩
    exact ⟨fun _ ↦ Ring.isStronglyNilCleanRing_iff.mpr fun _ ↦
        ⟨0, 0, by simp, ⟨1, by simp⟩, Commute.zero_left 0, Subsingleton.elim _ _⟩,
      fun _ _ _ ↦ ⟨0, 0, by simp, ⟨1, by simp⟩, Commute.zero_left 0,
        @Subsingleton.elim _ hsub _ _⟩⟩

end MoritaContexts

end Papers.arxiv_2404_10651
