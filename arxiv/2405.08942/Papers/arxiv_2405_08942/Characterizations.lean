module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Reversibility of rings with respect to the Zhou Radical", arXiv:2405.08942,
   https://arxiv.org/abs/2405.08942v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08942/README.md.
-/

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Papers.arxiv_2405_08942.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Characterizations and Examples of $\delta$-Reversible Rings

This module formalizes Examples 2.5, 2.10, and 2.16, Propositions 2.8 and 2.18, Corollaries 2.9,
2.17, and 2.19, Lemma 2.11, and Theorem 2.12 of Tugce Pekacar Calci and Serhat Emirhan Soycan,
*"Reversibility of rings with respect to the Zhou Radical"* (`arXiv:2405.08942v1`):

1. **Example 2.5 (`\label{tersornek}`, `main.tex:137-161`)**: $M_2(\mathbb{Z}_3)$ is
   $\delta$-reversible (with $\delta(M_2(\mathbb{Z}_3)) = M_2(\mathbb{Z}_3)$) but not
   $J$-reversible (with $J(M_2(\mathbb{Z}_3)) = 0$).
2. **Proposition 2.8 (`\label{abel1}`, `main.tex:188-201`) and Corollary 2.9
   (`\label{idempoentli}`, `main.tex:203-206`)**: if $R$ is $\delta$-reversible and idempotents
   lift modulo $\delta(R)$, then $R / \delta(R)$ is abelian (`Ring.IsIdempotentCentral`); for any
   idempotent $e \in R$ of a $\delta$-reversible ring,
   $e R (1 - e) + (1 - e) R e \subseteq \delta(R)$.
3. **Example 2.10 (`\label{matrixring}`, `main.tex:211-225`)**: $\delta(\mathbb{Z}) = 0$,
   $\delta(M_2(\mathbb{Z})) = 0$, and $M_2(\mathbb{Z})$ is not $\delta$-reversible.
4. **Lemma 2.11 (`main.tex:240-248`)**: three-way equivalence between $\delta$-reversibility,
   $r^2 = 0 \implies r \in \delta(R)$, and $r^2 = 0 \implies \forall m, r m - m r \in \delta(R)$.
5. **Theorem 2.12 (`main.tex:253-268`)**: annihilator characterizations of $\delta$-reversibility
   in terms of $a \, l_R(a) \subseteq \delta(R)$ and $r_R(a) \, a \subseteq \delta(R)$.
6. **$\delta^\#(R)$ (`main.tex:316-356`, Example 2.16, Corollary 2.17, Proposition 2.18,
   Corollary 2.19)**: the radical closure $\delta^\#(R) = \{x \in R \mid \exists n, x^n \in
   \delta(R)\}$, its strict containment of $\delta(R)$ on $M_2(\mathbb{Z})$, equality for local
   rings, and sufficiency of $\delta^\#(R) = \delta(R)$ (in particular, of $R / \delta(R)$ being
   reduced) for $\delta$-reversibility.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2405_08942

open MulOpposite

variable {R : Type*} [Ring R]

/-! ### 1. Example 2.5: $M_2(\mathbb{Z}_3)$ is $\delta$-reversible but not $J$-reversible -/

private theorem jacobson_eq_bot_of_isSimpleRing {S : Type*} [Ring S] [IsSimpleRing S] :
    Ring.jacobson S = ⊥ := by
  have hS := (isSimpleRing_iff_isTwoSided_imp.mp (inferInstance : IsSimpleRing S))
  rcases hS.2 (Ring.jacobson S) inferInstance with hbot | htop
  · exact hbot
  · have : Nontrivial S := hS.1
    have h1 : (1 : S) ∈ Ring.jacobson S := by rw [htop]; trivial
    have hu : IsUnit (0 : S) := by
      simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp h1 (-1)
    exact absurd (isUnit_zero_iff.mp hu) zero_ne_one

private theorem isSemisimpleModule_op_of_isSemisimpleRing {S : Type*} [Ring S]
    [IsSemisimpleRing S] : IsSemisimpleModule Sᵐᵒᵖ S := by
  have hop : IsSemisimpleRing Sᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  exact (LinearEquiv.isSemisimpleModule_iff (opLinearEquiv Sᵐᵒᵖ)).mpr hop

private theorem isSimpleRing_matrix_fin_two_zmod (p : ℕ) [Fact p.Prime] :
    IsSimpleRing (Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have : IsSimpleRing (ZMod p) :=
    (isSimpleRing_iff_isField (ZMod p)).mpr (Field.toIsField (ZMod p))
  infer_instance

/-- The Zhou radical of $M_2(\mathbb{Z}_3)$ is the entire ring (Example 2.5, `main.tex:138-141`). -/
theorem zhouRadical_matrix_fin_two_zmod_three :
    zhouRadical (Matrix (Fin 2) (Fin 2) (ZMod 3)) = ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hSimple : IsSimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    isSimpleRing_matrix_fin_two_zmod 3
  have hArt : IsArtinianRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    IsArtinianRing.of_finite (ZMod 3) (Matrix (Fin 2) (Fin 2) (ZMod 3))
  have hSS : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr hArt
  have hSSop : IsSemisimpleModule (Matrix (Fin 2) (Fin 2) (ZMod 3))ᵐᵒᵖ
      (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    isSemisimpleModule_op_of_isSemisimpleRing
  exact zhouRadical_eq_top_iff.mpr hSSop

/-- $M_2(\mathbb{Z}_3)$ is $\delta$-reversible (Example 2.5, `main.tex:141-142`). -/
theorem isDeltaReversible_matrix_fin_two_zmod_three :
    IsDeltaReversible (Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  rw [isDeltaReversible_iff]
  intro a b _
  rw [zhouRadical_matrix_fin_two_zmod_three]
  trivial

/-- The Jacobson radical of $M_2(\mathbb{Z}_3)$ is zero (Example 2.5, `main.tex:142-147`). -/
theorem jacobson_matrix_fin_two_zmod_three :
    Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod 3)) = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsSimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    isSimpleRing_matrix_fin_two_zmod 3
  exact jacobson_eq_bot_of_isSimpleRing

/-- $M_2(\mathbb{Z}_3)$ is not $J$-reversible, witnessed by
$A = \begin{bmatrix} 1 & 2 \\ 0 & 0 \end{bmatrix}$ and
$B = \begin{bmatrix} 2 & 0 \\ 2 & 0 \end{bmatrix}$ (Example 2.5, `main.tex:147-160`). -/
theorem not_isJReversible_matrix_fin_two_zmod_three :
    ¬ IsJReversible (Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  intro hJ
  let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 2; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![2, 0; 2, 0]
  have hAB : A * B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      decide
    all_goals simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA_mem : B * A ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    isJReversible_iff.mp hJ hAB
  rw [jacobson_matrix_fin_two_zmod_three, Ideal.mem_bot] at hBA_mem
  have h00 : (B * A) 0 0 = 0 := by rw [hBA_mem]; rfl
  have h00_val : (B * A) 0 0 = (2 : ZMod 3) := by
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00_val] at h00
  exact absurd h00 (by decide)

/-- Example 2.5 (`\label{tersornek}`, `main.tex:137-161`): $M_2(\mathbb{Z}_3)$ is
$\delta$-reversible but not $J$-reversible. -/
theorem example_2_5 :
    IsDeltaReversible (Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧
      ¬ IsJReversible (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  ⟨isDeltaReversible_matrix_fin_two_zmod_three, not_isJReversible_matrix_fin_two_zmod_three⟩

/-! ### 2. Proposition 2.8 and Corollary 2.9: Idempotents and Abelian Quotients -/

variable (R) in
/-- Idempotents of $R / \delta(R)$ lift to idempotents of $R$ (Proposition 2.8,
`main.tex:188-191`). -/
def IdempotentsLiftModZhou : Prop :=
  ∀ f : R, IsIdempotentElem (Ideal.Quotient.mk (zhouRadical R) f) →
    ∃ e : R, IsIdempotentElem e ∧ e - f ∈ zhouRadical R

variable (R) in
/-- Definitional unfolding of `IdempotentsLiftModZhou`. -/
theorem idempotentsLiftModZhou_def :
    IdempotentsLiftModZhou R =
      (∀ f : R, IsIdempotentElem (Ideal.Quotient.mk (zhouRadical R) f) →
        ∃ e : R, IsIdempotentElem e ∧ e - f ∈ zhouRadical R) := by
  rfl

/-- Characterization of `IdempotentsLiftModZhou R`. -/
@[simp]
theorem idempotentsLiftModZhou_iff :
    IdempotentsLiftModZhou R ↔
      ∀ f : R, IsIdempotentElem (Ideal.Quotient.mk (zhouRadical R) f) →
        ∃ e : R, IsIdempotentElem e ∧ e - f ∈ zhouRadical R := by
  rfl

/-- First Peirce corner inclusion of Corollary 2.9 (`\label{idempoentli}`, `main.tex:203-206`):
in a $\delta$-reversible ring $R$, $e x (1 - e) \in \delta(R)$ for every idempotent $e$ and
$x \in R$. -/
theorem mul_mul_one_sub_mem_zhouRadical_of_isDeltaReversible (hR : IsDeltaReversible R)
    {e : R} (he : IsIdempotentElem e) (x : R) :
    e * x * (1 - e) ∈ zhouRadical R := by
  have h0 : x * (1 - e) * e = 0 := by
    rw [mul_assoc, he.one_sub_mul_self, mul_zero]
  have hmem : e * (x * (1 - e)) ∈ zhouRadical R := isDeltaReversible_iff.mp hR h0
  rwa [← mul_assoc] at hmem

/-- Second Peirce corner inclusion of Corollary 2.9 (`\label{idempoentli}`, `main.tex:203-206`):
in a $\delta$-reversible ring $R$, $(1 - e) x e \in \delta(R)$ for every idempotent $e$ and
$x \in R$. -/
theorem one_sub_mul_mul_mem_zhouRadical_of_isDeltaReversible (hR : IsDeltaReversible R)
    {e : R} (he : IsIdempotentElem e) (x : R) :
    (1 - e) * x * e ∈ zhouRadical R := by
  have h0 : e * ((1 - e) * x) = 0 := by
    rw [← mul_assoc, he.mul_one_sub_self, zero_mul]
  exact isDeltaReversible_iff.mp hR h0

/-- Corollary 2.9 (`\label{idempoentli}`, `main.tex:203-206`): in a $\delta$-reversible ring $R$,
$e x (1 - e) + (1 - e) y e \in \delta(R)$ for every idempotent $e \in R$ and $x, y \in R$. -/
theorem mul_mul_one_sub_add_one_sub_mul_mul_mem_zhouRadical (hR : IsDeltaReversible R)
    {e : R} (he : IsIdempotentElem e) (x y : R) :
    e * x * (1 - e) + (1 - e) * y * e ∈ zhouRadical R :=
  (zhouRadical R).add_mem
    (mul_mul_one_sub_mem_zhouRadical_of_isDeltaReversible hR he x)
    (one_sub_mul_mul_mem_zhouRadical_of_isDeltaReversible hR he y)

/-- Proposition 2.8 (`\label{abel1}`, `main.tex:188-201`): if $R$ is $\delta$-reversible and
idempotents lift modulo $\delta(R)$, then $R / \delta(R)$ is an abelian ring
(`Ring.IsIdempotentCentral`). -/
theorem isIdempotentCentral_quotient_zhouRadical (hR : IsDeltaReversible R)
    (hlift : IdempotentsLiftModZhou R) :
    Ring.IsIdempotentCentral (R ⧸ zhouRadical R) := by
  refine ⟨fun {q} hq ↦ Subsemiring.mem_center_iff.mpr fun y ↦ ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨e, he, hef⟩ := hlift f hq
  have hq_eq : Ideal.Quotient.mk (zhouRadical R) e = Ideal.Quotient.mk (zhouRadical R) f :=
    Ideal.Quotient.eq.mpr hef
  rw [← hq_eq, ← map_mul, ← map_mul, Ideal.Quotient.eq]
  have h1 : e * x - e * x * e ∈ zhouRadical R := by
    have hmem := mul_mul_one_sub_mem_zhouRadical_of_isDeltaReversible hR he x
    rwa [mul_sub, mul_one] at hmem
  have h2 : x * e - e * x * e ∈ zhouRadical R := by
    have hmem := one_sub_mul_mul_mem_zhouRadical_of_isDeltaReversible hR he x
    rwa [sub_mul, one_mul, sub_mul] at hmem
  have hsub : x * e - e * x = (x * e - e * x * e) - (e * x - e * x * e) := by abel
  rw [hsub]
  exact (zhouRadical R).sub_mem h2 h1

/-! ### 3. Example 2.10: $\delta(\mathbb{Z}) = 0$, $\delta(M_2(\mathbb{Z})) = 0$, and
$M_2(\mathbb{Z})$ is not $\delta$-reversible -/

/-- The right socle of $\mathbb{Z}$ is zero (`main.tex:216`). -/
theorem rightSocleIdeal_int : rightSocleIdeal ℤ = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [mem_rightSocleIdeal_iff] at ha
  have hsoc : TauCeti.socle ℤᵐᵒᵖ ℤ = ⊥ := by
    rw [eq_bot_iff]
    refine TauCeti.socle_le fun m hm ↦ ?_
    exfalso
    have hatom : IsAtom m := isSimpleModule_iff_isAtom.mp hm
    have hne : m ≠ ⊥ := hatom.1
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨b, hb_mem, hb_ne⟩ := hne
    let K : Submodule ℤᵐᵒᵖ ℤ := Submodule.span ℤᵐᵒᵖ ({2 * b} : Set ℤ)
    have hK_le : K ≤ m := by
      rw [Submodule.span_singleton_le_iff_mem]
      have h2b : op (2 : ℤ) • b = 2 * b := by
        change b * 2 = 2 * b
        ring
      exact h2b ▸ m.smul_mem (op (2 : ℤ)) hb_mem
    have hK_ne : K ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨2 * b, Submodule.subset_span (Set.mem_singleton _), by omega⟩
    have hK_eq : K = m := (hatom.le_iff.mp hK_le).resolve_left hK_ne
    have hbK : b ∈ K := hK_eq ▸ hb_mem
    rw [Submodule.mem_span_singleton] at hbK
    rcases hbK with ⟨⟨k⟩, hk⟩
    change (2 * b) * k = b at hk
    have hfac : b * (2 * k - 1) = 0 := by linarith
    have hk1 : 2 * k - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hb_ne
    omega
  rw [hsoc] at ha
  simpa using ha

/-- The Zhou radical of $\mathbb{Z}$ is zero (`main.tex:216`). -/
theorem zhouRadical_int : zhouRadical ℤ = ⊥ := by
  have hJ : Ring.jacobson ℤ = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have hu : IsUnit (1 + a * (2 * a)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp ha (2 * a)
    rw [Int.isUnit_iff] at hu
    have ha0 : a = 0 := by
      rcases hu with h1 | h2
      · have hsq : a * a = 0 := by linarith
        exact mul_self_eq_zero.mp hsq
      · have hnn : 0 ≤ a * a := mul_self_nonneg a
        linarith
    simp [ha0]
  rw [zhouRadical_eq_jacobson_of_rightSocleIdeal_le
    (by rw [rightSocleIdeal_int]; exact bot_le), hJ]

/-- The right socle of $M_2(\mathbb{Z})$ is zero (Example 2.10, `main.tex:211-216`). -/
theorem rightSocleIdeal_matrix_fin_two_int :
    rightSocleIdeal (Matrix (Fin 2) (Fin 2) ℤ) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [mem_rightSocleIdeal_iff] at hA
  have hsoc :
      TauCeti.socle (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℤ) = ⊥ := by
    rw [eq_bot_iff]
    refine TauCeti.socle_le fun m hm ↦ ?_
    exfalso
    have hatom : IsAtom m := isSimpleModule_iff_isAtom.mp hm
    let twoM : Matrix (Fin 2) (Fin 2) ℤ := 2
    let f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[(Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ]
        Matrix (Fin 2) (Fin 2) ℤ :=
      LinearMap.mulLeft _ twoM
    let K : Submodule (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℤ) := m.map f
    have htwo_mul : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, twoM * M = (2 : ℤ) • M := fun M ↦ by
      change (2 : Matrix (Fin 2) (Fin 2) ℤ) * M = (2 : ℤ) • M
      rw [two_mul, two_zsmul]
    have hK_le : K ≤ m := by
      rintro _ ⟨M, hM, rfl⟩
      have heq : f M = op twoM • M := by
        change (2 : Matrix (Fin 2) (Fin 2) ℤ) * M = M * (2 : Matrix (Fin 2) (Fin 2) ℤ)
        rw [two_mul, mul_two]
      exact heq ▸ m.smul_mem (op twoM) hM
    have hne : m ≠ ⊥ := hatom.1
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨M, hM_mem, hM_ne⟩ := hne
    have hK_ne : K ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨f M, ⟨M, hM_mem, rfl⟩, fun h0 ↦ hM_ne ?_⟩
      ext i j
      have hij : (f M) i j = 0 := by rw [h0, Matrix.zero_apply]
      change (twoM * M) i j = 0 at hij
      rw [htwo_mul] at hij
      change 2 * M i j = 0 at hij
      simp only [Matrix.zero_apply]
      omega
    have hK_eq : K = m := (hatom.le_iff.mp hK_le).resolve_left hK_ne
    have hdiv : ∀ n : ℕ, ∀ B ∈ m, ∃ C ∈ m, ((2 : ℤ) ^ n) • C = B := by
      intro n
      induction n with
      | zero =>
        intro B hB
        exact ⟨B, hB, by simp⟩
      | succ n ih =>
        intro B hB
        have hBK : B ∈ K := hK_eq ▸ hB
        rcases hBK with ⟨B', hB', hB'eq⟩
        obtain ⟨C, hC, hCeq⟩ := ih B' hB'
        refine ⟨C, hC, ?_⟩
        calc ((2 : ℤ) ^ (n + 1)) • C
            = (2 : ℤ) • (((2 : ℤ) ^ n) • C) := by
              rw [pow_succ', mul_smul]
          _ = (2 : ℤ) • B' := by rw [hCeq]
          _ = f B' := (htwo_mul B').symm
          _ = B := hB'eq
    have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hM_ne (Matrix.ext hall)
    obtain ⟨i, j, hij⟩ := hex
    let n : ℕ := (M i j).natAbs + 1
    obtain ⟨C, _, hC⟩ := hdiv n M hM_mem
    have hval : (2 : ℤ) ^ n * C i j = M i j := by
      have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) hC
      simpa using this
    have hdvd : (2 : ℕ) ^ n ∣ (M i j).natAbs := by
      have h1 : ((2 : ℤ) ^ n) ∣ M i j := ⟨C i j, hval.symm⟩
      rw [← Int.natCast_dvd]
      simpa [Nat.cast_pow] using h1
    have hpos : 0 < (M i j).natAbs := Int.natAbs_pos.mpr hij
    have hle : 2 ^ n ≤ (M i j).natAbs := Nat.le_of_dvd hpos hdvd
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  rw [hsoc] at hA
  simpa using hA

/-- The Jacobson radical of $M_2(\mathbb{Z})$ is zero (Example 2.10, `main.tex:211-216`). -/
theorem jacobson_matrix_fin_two_int :
    Ring.jacobson (Matrix (Fin 2) (Fin 2) ℤ) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [Ideal.mem_bot]
  ext i j
  by_contra hij
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((A i j).natAbs + 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  let φ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    RingHom.mapMatrix (Int.castRingHom (ZMod p))
  have hφ_surj : Function.Surjective φ := fun M ↦
    ⟨Matrix.of fun r c ↦ ((M r c).val : ℤ), by
      ext r c
      change (((M r c).val : ℤ) : ZMod p) = M r c
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have hφA : φ A ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro Y
    obtain ⟨B, rfl⟩ := hφ_surj Y
    have hu : IsUnit (1 + A * B) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hA B
    simpa [map_add, map_one, map_mul] using hu.map φ
  have : IsSimpleRing (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    isSimpleRing_matrix_fin_two_zmod p
  have hJ_bot : Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod p)) = ⊥ :=
    jacobson_eq_bot_of_isSimpleRing
  rw [hJ_bot, Ideal.mem_bot] at hφA
  have h0 : ((A i j : ℤ) : ZMod p) = 0 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ X i j) hφA
    simpa [φ] using this
  have hdvd : (p : ℤ) ∣ A i j := (ZMod.intCast_zmod_eq_zero_iff_dvd (A i j) p).mp h0
  have hdvd_nat : p ∣ (A i j).natAbs := Int.natCast_dvd.mp hdvd
  have hle : p ≤ (A i j).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hij) hdvd_nat
  omega

/-- The Zhou radical of $M_2(\mathbb{Z})$ is zero (Example 2.10, `main.tex:212-216`). -/
theorem zhouRadical_matrix_fin_two_int :
    zhouRadical (Matrix (Fin 2) (Fin 2) ℤ) = ⊥ :=
  (zhouRadical_eq_jacobson_of_rightSocleIdeal_le
    (by rw [rightSocleIdeal_matrix_fin_two_int]; exact bot_le)).trans
    jacobson_matrix_fin_two_int

/-- Example 2.10 (`\label{matrixring}`, `main.tex:211-225`): $M_2(\mathbb{Z})$ is not
$\delta$-reversible, proved via Corollary 2.9 using $e = \begin{bmatrix} 1 & 0 \\ 0 & 0
\end{bmatrix}$. -/
theorem not_isDeltaReversible_matrix_fin_two_int :
    ¬ IsDeltaReversible (Matrix (Fin 2) (Fin 2) ℤ) := by
  intro hR
  let e : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
  let x : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
  let z : Matrix (Fin 2) (Fin 2) ℤ := 0
  have he : IsIdempotentElem e := by
    change e * e = e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_two]
  have hmem := mul_mul_one_sub_add_one_sub_mul_mul_mem_zhouRadical hR he x z
  rw [zhouRadical_matrix_fin_two_int, Ideal.mem_bot] at hmem
  have h01 : (e * x * (1 - e) + (1 - e) * z * e) 0 1 = 0 := by rw [hmem, Matrix.zero_apply]
  have h01_val : (e * x * (1 - e) + (1 - e) * z * e) 0 1 = 1 := by
    simp [e, x, z, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  omega

/-! ### 4. Lemma 2.11: Square-Zero Characterizations of $\delta$-Reversibility -/

/-- Lemma 2.11 (`main.tex:240-248`): three-way equivalence characterizing $\delta$-reversible
rings via elements of square zero. -/
theorem isDeltaReversible_sq_zero_tfae :
    List.TFAE
      [IsDeltaReversible R,
       ∀ r : R, r ^ 2 = 0 → r ∈ zhouRadical R,
       ∀ r : R, r ^ 2 = 0 → ∀ m : R, r * m - m * r ∈ zhouRadical R] := by
  tfae_have 1 → 2 := fun h r hr ↦ by
    refine mem_zhouRadical_of_forall_mul_mul_mem fun s ↦ ?_
    have h0 : r * (r * s) = 0 := by
      rw [← mul_assoc, ← sq, hr, zero_mul]
    have hmem : r * s * r ∈ zhouRadical R := isDeltaReversible_iff.mp h h0
    exact hmem
  tfae_have 2 → 3 := fun h r hr m ↦ by
    have hr_mem : r ∈ zhouRadical R := h r hr
    exact (zhouRadical R).sub_mem
      (Ideal.mul_mem_right m (zhouRadical R) hr_mem)
      (Ideal.mul_mem_left (zhouRadical R) m hr_mem)
  tfae_have 3 → 2 := fun h r hr ↦ by
    refine mem_zhouRadical_of_forall_mul_mul_mem fun m ↦ ?_
    have hcomm : r * m - m * r ∈ zhouRadical R := h r hr m
    have hmul : (r * m - m * r) * r ∈ zhouRadical R :=
      Ideal.mul_mem_right r (zhouRadical R) hcomm
    have heq : (r * m - m * r) * r = r * m * r := by
      rw [sub_mul, mul_assoc m r r, ← sq, hr, mul_zero, sub_zero]
    rwa [heq] at hmul
  tfae_have 2 → 1 := fun h ↦ isDeltaReversible_iff.mpr fun a b hab ↦ by
    apply h (b * a)
    rw [sq, mul_assoc, ← mul_assoc a b a, hab, zero_mul, mul_zero]
  tfae_finish

/-- Lemma 2.11(1 $\iff$ 2) (`main.tex:240-244`): $R$ is $\delta$-reversible if and only if every
square-zero element lies in $\delta(R)$. -/
theorem isDeltaReversible_iff_sq_zero_mem_zhouRadical :
    IsDeltaReversible R ↔ ∀ r : R, r ^ 2 = 0 → r ∈ zhouRadical R :=
  (isDeltaReversible_sq_zero_tfae (R := R)).out 1 2

/-- Lemma 2.11(1 $\iff$ 3) (`main.tex:240-247`): $R$ is $\delta$-reversible if and only if every
square-zero element commutes with all elements modulo $\delta(R)$. -/
theorem isDeltaReversible_iff_sq_zero_commutator_mem_zhouRadical :
    IsDeltaReversible R ↔ ∀ r : R, r ^ 2 = 0 → ∀ m : R, r * m - m * r ∈ zhouRadical R :=
  (isDeltaReversible_sq_zero_tfae (R := R)).out 1 3

/-! ### 5. Theorem 2.12: Annihilator Characterizations of $\delta$-Reversibility -/

/-- Theorem 2.12 (`main.tex:253-268`): three-way equivalence characterizing $\delta$-reversible
rings via left and right annihilators of singletons. -/
theorem isDeltaReversible_annihilator_tfae :
    List.TFAE
      [IsDeltaReversible R,
       ∀ a : R, ∀ x ∈ Ring.leftAnnihilator ({a} : Set R), a * x ∈ zhouRadical R,
       ∀ a : R, ∀ x ∈ Ring.rightAnnihilator ({a} : Set R), x * a ∈ zhouRadical R] := by
  tfae_have 1 → 2 := fun h a x hx ↦ by
    have hxa : x * a = 0 := (Ring.mem_leftAnnihilator.mp hx) a (Set.mem_singleton a)
    exact isDeltaReversible_iff.mp h hxa
  tfae_have 2 → 3 := fun h a x hx ↦ by
    have hax : a * x = 0 := (Ring.mem_rightAnnihilator.mp hx) a (Set.mem_singleton a)
    have ha : a ∈ Ring.leftAnnihilator ({x} : Set R) :=
      Ring.mem_leftAnnihilator.mpr fun s hs ↦ by rwa [Set.mem_singleton_iff.mp hs]
    exact h x a ha
  tfae_have 3 → 1 := fun h ↦ isDeltaReversible_iff.mpr fun a b hab ↦ by
    have hb : b ∈ Ring.rightAnnihilator ({a} : Set R) :=
      Ring.mem_rightAnnihilator.mpr fun s hs ↦ by rwa [Set.mem_singleton_iff.mp hs]
    exact h a b hb
  tfae_finish

/-- Theorem 2.12(1 $\iff$ 2) (`main.tex:253-257`): $R$ is $\delta$-reversible if and only if
$a \, l_R(a) \subseteq \delta(R)$ for all $a \in R$. -/
theorem isDeltaReversible_iff_forall_mem_leftAnnihilator :
    IsDeltaReversible R ↔
      ∀ a : R, ∀ x ∈ Ring.leftAnnihilator ({a} : Set R), a * x ∈ zhouRadical R :=
  (isDeltaReversible_annihilator_tfae (R := R)).out 1 2

/-- Theorem 2.12(1 $\iff$ 3) (`main.tex:253-259`): $R$ is $\delta$-reversible if and only if
$r_R(a) \, a \subseteq \delta(R)$ for all $a \in R$. -/
theorem isDeltaReversible_iff_forall_mem_rightAnnihilator :
    IsDeltaReversible R ↔
      ∀ a : R, ∀ x ∈ Ring.rightAnnihilator ({a} : Set R), x * a ∈ zhouRadical R :=
  (isDeltaReversible_annihilator_tfae (R := R)).out 1 3

/-! ### 6. The Radical Closure $\delta^\#(R)$ (Ex. 2.16, Cor. 2.17, Prop. 2.18, Cor. 2.19) -/

variable (R) in
/-- The radical closure $\delta^\#(R) = \{x \in R \mid \exists n \in \mathbb{N},\; x^n \in
\delta(R)\}$ of the Zhou radical (`main.tex:316-317`). -/
def zhouRadicalRad : Set R :=
  {x : R | ∃ n : ℕ, x ^ n ∈ zhouRadical R}

variable (R) in
/-- Definitional unfolding of `zhouRadicalRad`. -/
theorem zhouRadicalRad_def :
    zhouRadicalRad R = {x : R | ∃ n : ℕ, x ^ n ∈ zhouRadical R} := by
  rfl

/-- Membership in `zhouRadicalRad R`. -/
@[simp]
theorem mem_zhouRadicalRad_iff {x : R} :
    x ∈ zhouRadicalRad R ↔ ∃ n : ℕ, x ^ n ∈ zhouRadical R := by
  rfl

/-- Positive-exponent membership characterization of `zhouRadicalRad R`: requiring `0 < n` gives
the same set because `x ^ 0 = 1 ∈ δ(R)` already implies `x = x * 1 ∈ δ(R)`. -/
theorem mem_zhouRadicalRad_iff_pos {x : R} :
    x ∈ zhouRadicalRad R ↔ ∃ n : ℕ, 0 < n ∧ x ^ n ∈ zhouRadical R := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  cases n with
  | zero =>
    rw [pow_zero] at hn
    refine ⟨1, Nat.one_pos, ?_⟩
    simpa [pow_one] using Ideal.mul_mem_left (zhouRadical R) x hn
  | succ k =>
    exact ⟨k + 1, Nat.succ_pos k, hn⟩

/-- The inclusion $\delta(R) \subseteq \delta^\#(R)$ (`main.tex:317`). -/
theorem zhouRadical_subset_zhouRadicalRad :
    (zhouRadical R : Set R) ⊆ zhouRadicalRad R :=
  fun _ hx ↦ ⟨1, by simpa using hx⟩

/-- Example 2.16 (`main.tex:318-331`): for $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix} \in
M_2(\mathbb{Z})$, we have $A \notin \delta(M_2(\mathbb{Z}))$ and
$A \in \delta^\#(M_2(\mathbb{Z}))$, so $\delta^\#(M_2(\mathbb{Z})) \neq \delta(M_2(\mathbb{Z}))$. -/
theorem example_2_16 :
    (!![(0 : ℤ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ∉
        zhouRadical (Matrix (Fin 2) (Fin 2) ℤ) ∧
      (!![(0 : ℤ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ∈
        zhouRadicalRad (Matrix (Fin 2) (Fin 2) ℤ) ∧
      zhouRadicalRad (Matrix (Fin 2) (Fin 2) ℤ) ≠
        (zhouRadical (Matrix (Fin 2) (Fin 2) ℤ) : Set (Matrix (Fin 2) (Fin 2) ℤ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
  have hnot : A ∉ zhouRadical (Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [zhouRadical_matrix_fin_two_int, Ideal.mem_bot]
    intro hA0
    have h01 : A 0 1 = 0 := by rw [hA0]; rfl
    have h01_val : A 0 1 = 1 := rfl
    omega
  have hmem : A ∈ zhouRadicalRad (Matrix (Fin 2) (Fin 2) ℤ) := by
    refine ⟨2, ?_⟩
    have hA2 : A ^ 2 = 0 := by
      rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hA2]
    exact (zhouRadical _).zero_mem
  refine ⟨hnot, hmem, fun heq ↦ hnot ?_⟩
  have : A ∈ (zhouRadical (Matrix (Fin 2) (Fin 2) ℤ) : Set (Matrix (Fin 2) (Fin 2) ℤ)) :=
    heq ▸ hmem
  exact this

/-- Corollary 2.17 (`main.tex:332-338`): if $R$ is a local ring, then
$\delta^\#(R) = \delta(R)$. -/
theorem zhouRadicalRad_eq_zhouRadical_of_isLocalRing [IsLocalRing R] :
    zhouRadicalRad R = (zhouRadical R : Set R) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) zhouRadical_subset_zhouRadicalRad
  obtain ⟨n, hn⟩ := hx
  by_cases hu : IsUnit x
  · have htop : zhouRadical R = ⊤ := (zhouRadical R).eq_top_of_isUnit_mem hn (hu.pow n)
    change x ∈ zhouRadical R
    rw [htop]
    trivial
  · exact jacobson_le_zhouRadical (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hu)

/-- Proposition 2.18 (`main.tex:342-348`): if $\delta^\#(R) = \delta(R)$, then $R$ is
$\delta$-reversible. -/
theorem isDeltaReversible_of_zhouRadicalRad_eq
    (h : zhouRadicalRad R = (zhouRadical R : Set R)) :
    IsDeltaReversible R := by
  rw [isDeltaReversible_iff]
  intro a b hab
  have hba : b * a ∈ zhouRadicalRad R := by
    refine ⟨2, ?_⟩
    have hsq : (b * a) ^ 2 = 0 := by
      rw [sq, mul_assoc, ← mul_assoc a b a, hab, zero_mul, mul_zero]
    rw [hsq]
    exact (zhouRadical R).zero_mem
  have : b * a ∈ (zhouRadical R : Set R) := h ▸ hba
  exact this

/-- Corollary 2.19 (`main.tex:350-356`): if $R / \delta(R)$ is reduced, then $R$ is
$\delta$-reversible. -/
theorem isDeltaReversible_of_isReduced_quotient_zhouRadical
    (h : IsReduced (R ⧸ zhouRadical R)) :
    IsDeltaReversible R := by
  apply isDeltaReversible_of_zhouRadicalRad_eq
  refine Set.Subset.antisymm (fun x ⟨n, hn⟩ ↦ ?_) zhouRadical_subset_zhouRadicalRad
  have hnil : IsNilpotent (Ideal.Quotient.mk (zhouRadical R) x) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hn
  have h0 : Ideal.Quotient.mk (zhouRadical R) x = 0 := isNilpotent_iff_eq_zero.mp hnil
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

end Papers.arxiv_2405_08942
