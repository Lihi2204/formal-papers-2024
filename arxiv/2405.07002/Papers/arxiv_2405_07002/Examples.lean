module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Florian Walsh, "Computing
   the unit group of a commutative finite $\mathbb{Z}$-algebra", arXiv:2405.07002,
   https://arxiv.org/abs/2405.07002v3, DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Basic
public import Papers.arxiv_2405_07002.ExponentLattice
public import Papers.arxiv_2405_07002.NilradicalUnits
public import Papers.arxiv_2405_07002.Preliminaries

import PaperLib.RingTheory.Huber.Kaehler
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Explicit Presentations (`arXiv:2405.07002`, Sections 3–5)

Formalizes four worked examples from Sections 3–5 of Martin Kreuzer and Florian Walsh, *Computing
the unit group of a commutative finite $\mathbb{Z}$-algebra* (`arXiv:2405.07002`), together with
a concrete non-degenerate `ExplicitFiniteZAlgebra` presentation realizing the ring isomorphism
`quotientEquiv` on an actual finite $\mathbb{Z}$-algebra from the paper.

## Main declarations

* **Worked Example 1** (`\label{example:gb_lcm}`, Section 3):
  `exampleGbLcmIdeal`, `example_gb_lcm_saturation`.
* **Worked Example 2** (Hensel exponent lattice example, Section 3):
  `exampleHenselIdeal`, `exampleHensel_finite`, `exampleHensel_exponentLattice`.
* **Worked Example 3** (Non-coprime minimal primes, Section 4):
  `example_noncoprime_minimal_primes`.
* **Worked Example 4** (Non-reduced Macaulay unit group, Section 5):
  `exampleNonReducedIdeal`, `exampleNonReduced_finite`, `exampleNonReduced_nilradical`,
  `exampleNonReduced_unitGroup_generators`.
* **Non-vacuity presentation witness** (`ExplicitFiniteZAlgebra`, Section 2):
  `eisensteinMod8Presentation`, `eisensteinMod8Presentation_quotientEquiv`.

## Source correspondence

* `unit_group_paper.tex` (`arXiv:2405.07002`):
  * Remark (`\label{remark:input}`, lines 197–214): `eisensteinMod8Presentation`,
    `eisensteinMod8Presentation_quotientEquiv`.
  * Example (`\label{example:gb_lcm}`, lines 372–376): `exampleGbLcmIdeal`,
    `example_gb_lcm_saturation`.
  * Example (Section 3 Hensel lifting, lines 438–454): `exampleHenselIdeal`,
    `exampleHensel_finite`, `exampleHensel_exponentLattice`.
  * Example (Section 4 non-coprime minimal primes, lines 644–649):
    `example_noncoprime_minimal_primes`.
  * Example (Section 5 non-reduced unit group, lines 1108–1131): `exampleNonReducedIdeal`,
    `exampleNonReduced_finite`, `exampleNonReduced_nilradical`,
    `exampleNonReduced_unitGroup_generators`.

-/

public section

namespace Papers.arxiv_2405_07002

open MvPolynomial
open scoped MonomialOrder

private abbrev P2 := MvPolynomial (Fin 2) ℤ
private abbrev P3 := MvPolynomial (Fin 3) ℤ

/-! ### Worked Example 1: Strong Gröbner basis LCM saturation (`example:gb_lcm`) -/

section ExampleGbLcm

/-- The ideal `I = ⟨x^2, y^2, z^2, xz + yz, xy, 2x - y, 3z⟩ ⊆ ℤ[x, y, z]` from the
Gröbner-basis saturation example in Section 3. -/
noncomputable def exampleGbLcmIdeal : Ideal (MvPolynomial (Fin 3) ℤ) :=
  Ideal.span {X 0 ^ 2, X 1 ^ 2, X 2 ^ 2, X 0 * X 2 + X 1 * X 2, X 0 * X 1,
    C 2 * X 0 - X 1, C 3 * X 2}

private lemma exampleGbLcm_linear_decomp (f : P3) :
    ∃ a b c d e : ℤ,
      f - (C a + C b * X 0 + C c * X 1 + C d * X 2 + C e * (X 0 * X 2)) ∈
        exampleGbLcmIdeal := by
  have hx2 : (X 0 : P3) ^ 2 ∈ exampleGbLcmIdeal := Ideal.subset_span (by simp)
  have hy2 : (X 1 : P3) ^ 2 ∈ exampleGbLcmIdeal := Ideal.subset_span (by simp)
  have hz2 : (X 2 : P3) ^ 2 ∈ exampleGbLcmIdeal := Ideal.subset_span (by simp)
  have hxy : (X 0 * X 1 : P3) ∈ exampleGbLcmIdeal := Ideal.subset_span (by simp)
  have hxzyz : (X 0 * X 2 + X 1 * X 2 : P3) ∈ exampleGbLcmIdeal := Ideal.subset_span (by simp)
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨r, 0, 0, 0, 0, by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨a1, b1, c1, d1, e1, hp⟩; rcases ihq with ⟨a2, b2, c2, d2, e2, hq⟩
    refine ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2, e1 + e2, ?_⟩
    have heq : p + q - (C (a1 + a2) + C (b1 + b2) * X 0 + C (c1 + c2) * X 1 +
        C (d1 + d2) * X 2 + C (e1 + e2) * (X 0 * X 2)) =
        (p - (C a1 + C b1 * X 0 + C c1 * X 1 + C d1 * X 2 + C e1 * (X 0 * X 2))) +
        (q - (C a2 + C b2 * X 0 + C c2 * X 1 + C d2 * X 2 + C e2 * (X 0 * X 2))) := by
      simp only [map_add]; ring
    rw [heq]; exact Ideal.add_mem _ hp hq
  | mul_X p i ih =>
    rcases ih with ⟨a, b, c, d, e, hp⟩
    fin_cases i
    · refine ⟨0, a, 0, 0, d, ?_⟩
      change p * X 0 - (C 0 + C a * X 0 + C 0 * X 1 + C 0 * X 2 + C d * (X 0 * X 2)) ∈
        exampleGbLcmIdeal
      have heq : p * X 0 - (C 0 + C a * X 0 + C 0 * X 1 + C 0 * X 2 + C d * (X 0 * X 2)) =
          (p - (C a + C b * X 0 + C c * X 1 + C d * X 2 + C e * (X 0 * X 2))) * X 0 +
          (C b + C e * X 2) * X 0 ^ 2 + C c * (X 0 * X 1) := by simp only [map_zero]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
        (Ideal.mul_mem_left _ _ hx2)) (Ideal.mul_mem_left _ _ hxy)
    · refine ⟨0, 0, a, 0, -d, ?_⟩
      change p * X 1 - (C 0 + C 0 * X 0 + C a * X 1 + C 0 * X 2 + C (-d) * (X 0 * X 2)) ∈
        exampleGbLcmIdeal
      have heq : p * X 1 - (C 0 + C 0 * X 0 + C a * X 1 + C 0 * X 2 + C (-d) * (X 0 * X 2)) =
          (p - (C a + C b * X 0 + C c * X 1 + C d * X 2 + C e * (X 0 * X 2))) * X 1 +
          (C b + C e * X 2) * (X 0 * X 1) + C c * X 1 ^ 2 +
          C d * (X 0 * X 2 + X 1 * X 2) := by simp only [map_zero, map_neg]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
        (Ideal.mul_mem_left _ _ hxy)) (Ideal.mul_mem_left _ _ hy2)) (Ideal.mul_mem_left _ _ hxzyz)
    · refine ⟨0, 0, 0, a, b - c, ?_⟩
      change p * X 2 - (C 0 + C 0 * X 0 + C 0 * X 1 + C a * X 2 + C (b - c) * (X 0 * X 2)) ∈
        exampleGbLcmIdeal
      have heq : p * X 2 - (C 0 + C 0 * X 0 + C 0 * X 1 + C a * X 2 + C (b - c) * (X 0 * X 2)) =
          (p - (C a + C b * X 0 + C c * X 1 + C d * X 2 + C e * (X 0 * X 2))) * X 2 +
          C c * (X 0 * X 2 + X 1 * X 2) + (C d + C e * X 0) * X 2 ^ 2 := by
        simp only [map_zero, map_sub]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
        (Ideal.mul_mem_left _ _ hxzyz)) (Ideal.mul_mem_left _ _ hz2)

/-- For `I = ⟨x^2, y^2, z^2, xz + yz, xy, 2x - y, 3z⟩ ⊆ ℤ[x, y, z]`, we have
`I : ⟨3⟩ = I : ⟨6⟩ = I : ⟨6⟩^∞`. -/
theorem example_gb_lcm_saturation :
    exampleGbLcmIdeal.colon
        ((Ideal.span {C (3 : ℤ)} : Ideal (MvPolynomial (Fin 3) ℤ)) : Set _) =
      exampleGbLcmIdeal.colon
        ((Ideal.span {C (6 : ℤ)} : Ideal (MvPolynomial (Fin 3) ℤ)) : Set _) ∧
    exampleGbLcmIdeal.elemSaturation (C (6 : ℤ)) =
      exampleGbLcmIdeal.colon
        ((Ideal.span {C (3 : ℤ)} : Ideal (MvPolynomial (Fin 3) ℤ)) : Set _) := by
  let _ : Module ℤᵐᵒᵖ (ℤ × ZMod 3) := TrivSqZeroExt.symmOpModule ℤ (ℤ × ZMod 3)
  have _ : IsCentralScalar ℤ (ℤ × ZMod 3) :=
    TrivSqZeroExt.isCentralScalar_symmOpModule ℤ (ℤ × ZMod 3)
  let I3 : Ideal P3 := Ideal.span {C (3 : ℤ)}
  let I6 : Ideal P3 := Ideal.span {C (6 : ℤ)}
  have hcol3_le_col6 : exampleGbLcmIdeal.colon (I3 : Set P3) ≤
      exampleGbLcmIdeal.colon (I6 : Set P3) := by
    intro f hf
    rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul] at hf ⊢
    have heq : f * C (6 : ℤ) = C 2 * (f * C 3) := by simp only [map_ofNat]; ring
    rw [heq]; exact Ideal.mul_mem_left _ _ hf
  let evVal : Fin 3 → TrivSqZeroExt ℤ (ℤ × ZMod 3)
    | 0 => TrivSqZeroExt.inr (1, 0)
    | 1 => TrivSqZeroExt.inr (2, 0)
    | 2 => TrivSqZeroExt.inr (0, 1)
  let φ : P3 →+* TrivSqZeroExt ℤ (ℤ × ZMod 3) :=
    MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℤ (ℤ × ZMod 3)) evVal
  have hφC : ∀ n : ℤ, φ (C n) = TrivSqZeroExt.inl n := fun n ↦
    eval₂Hom_C (TrivSqZeroExt.inlHom ℤ (ℤ × ZMod 3)) _ n
  have hφX : ∀ i : Fin 3, φ (X i) = evVal i := fun i ↦
    eval₂Hom_X' (TrivSqZeroExt.inlHom ℤ (ℤ × ZMod 3)) _ i
  have hφ_ker : exampleGbLcmIdeal ≤ RingHom.ker φ := by
    rw [exampleGbLcmIdeal, Ideal.span_le]; rintro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [map_pow, hφX, sq]; apply TrivSqZeroExt.ext <;> simp [evVal]
    · rw [map_pow, hφX, sq]; apply TrivSqZeroExt.ext <;> simp [evVal]
    · rw [map_pow, hφX, sq]; apply TrivSqZeroExt.ext <;> simp [evVal]
    · rw [map_add, map_mul, map_mul, hφX, hφX, hφX]; apply TrivSqZeroExt.ext <;> simp [evVal]
    · rw [map_mul, hφX, hφX]; apply TrivSqZeroExt.ext <;> simp [evVal]
    · rw [map_sub, map_mul, hφC, hφX, hφX]
      apply TrivSqZeroExt.ext
      · simp [evVal]
      · apply Prod.ext <;> simp [evVal]
    · rw [map_mul, hφC, hφX]
      apply TrivSqZeroExt.ext
      · simp [evVal]
      · apply Prod.ext
        · simp [evVal]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, MulOpposite.op_zero, zero_smul, add_zero,
            evVal, zsmul_eq_mul, TrivSqZeroExt.snd_zero, Prod.snd_zero]
          decide
  have hsat_le_col3 : exampleGbLcmIdeal.elemSaturation (C (6 : ℤ)) ≤
      exampleGbLcmIdeal.colon (I3 : Set P3) := by
    intro f hf
    rcases Ideal.mem_elemSaturation_iff.mp hf with ⟨k, hk⟩
    have hφ0 : φ (C (6 : ℤ) ^ k * f) = 0 := hφ_ker hk
    have hfst : (φ f).fst = 0 := by
      have h1 := congrArg TrivSqZeroExt.fst hφ0
      simp only [map_mul, map_pow, hφC, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero k (by decide))
    have hsnd1 : (φ f).snd.1 = 0 := by
      have h2 := congrArg (fun z ↦ (TrivSqZeroExt.snd z).1) hφ0
      simp only [map_mul, map_pow, hφC, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_pow,
        TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_zero, smul_zero, add_zero, Prod.smul_fst, smul_eq_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero k (by decide))
    obtain ⟨a, b, c, d, e, hsub⟩ := exampleGbLcm_linear_decomp f
    have hφ_eq : φ f = φ (C a + C b * X 0 + C c * X 1 + C d * X 2 + C e * (X 0 * X 2)) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact hφ_ker hsub)
    have ha0 : a = 0 := by
      have h := congrArg TrivSqZeroExt.fst hφ_eq; rw [hfst] at h
      simp only [map_add, map_mul, hφC, hφX, evVal, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, mul_zero, add_zero] at h
      exact h.symm
    have hbc : b + 2 * c = 0 := by
      have h := congrArg (fun z ↦ (TrivSqZeroExt.snd z).1) hφ_eq; rw [hsnd1] at h
      simp only [map_add, map_mul, hφC, hφX, evVal, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, MulOpposite.op_zero, zero_smul, add_zero, zero_add, smul_zero,
        Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero] at h
      linarith
    rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul]
    have hf3 : f * C 3 =
        (f - (C a + C b * X 0 + C c * X 1 + C d * X 2 + C e * (X 0 * X 2))) * C 3 +
        C (-3 * c) * (C 2 * X 0 - X 1) + (C d + C e * X 0) * (C 3 * X 2) := by
      have hb : b = -2 * c := by omega
      rw [ha0, hb]; simp only [map_zero, map_neg, map_mul, map_ofNat]; ring
    rw [hf3]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hsub)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hcol6_le_sat : exampleGbLcmIdeal.colon (I6 : Set P3) ≤
      exampleGbLcmIdeal.elemSaturation (C (6 : ℤ)) := by
    rw [Ideal.elemSaturation_def]; exact Ideal.colon_le_idealSaturation _ _
  exact ⟨le_antisymm hcol3_le_col6 (le_trans hcol6_le_sat hsat_le_col3),
    le_antisymm hsat_le_col3 (le_trans hcol3_le_col6 hcol6_le_sat)⟩

end ExampleGbLcm

/-! ### Worked Example 2: Section 3 Hensel exponent lattice (`lines 438–454`) -/

section ExampleHensel

/-- The ideal `I = ⟨x^2 + x + 1, y^2 + y + 1, 8⟩ ⊆ ℤ[x, y]` from the Hensel lifting example. -/
noncomputable def exampleHenselIdeal : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {X 0 ^ 2 + X 0 + 1, X 1 ^ 2 + X 1 + 1, C 8}

/-- Explicit 4-coordinate ring model `(ZMod 8)^4` with multiplication matching
`ℤ[x, y] / ⟨x^2 + x + 1, y^2 + y + 1, 8⟩` in basis `{1, x, y, xy}`. -/
private structure HenselRing where
  c0 : ZMod 8
  c1 : ZMod 8
  c2 : ZMod 8
  c3 : ZMod 8
  deriving DecidableEq

private lemma HenselRing.ext {a b : HenselRing}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; congr

private def HenselRing.add (a b : HenselRing) : HenselRing :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

private def HenselRing.neg (a : HenselRing) : HenselRing :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩

private def HenselRing.mul (a b : HenselRing) : HenselRing :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1 - a.c2 * b.c2 + a.c3 * b.c3,
   a.c0 * b.c1 + a.c1 * b.c0 - a.c1 * b.c1 - a.c2 * b.c3 - a.c3 * b.c2 + a.c3 * b.c3,
   a.c0 * b.c2 + a.c2 * b.c0 - a.c1 * b.c3 - a.c3 * b.c1 - a.c2 * b.c2 + a.c3 * b.c3,
   a.c0 * b.c3 + a.c3 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 - a.c1 * b.c3 - a.c3 * b.c1 -
     a.c2 * b.c3 - a.c3 * b.c2 + a.c3 * b.c3⟩

private lemma HenselRing.mul_assoc (a b c : HenselRing) : (a.mul b).mul c = a.mul (b.mul c) := by
  apply HenselRing.ext <;> dsimp only [HenselRing.mul] <;> ring
private lemma HenselRing.one_mul (a : HenselRing) : (⟨1, 0, 0, 0⟩ : HenselRing).mul a = a := by
  apply HenselRing.ext <;> dsimp only [HenselRing.mul] <;> ring
private lemma HenselRing.left_distrib (a b c : HenselRing) :
    a.mul (b.add c) = (a.mul b).add (a.mul c) := by
  apply HenselRing.ext <;> dsimp only [HenselRing.add, HenselRing.mul] <;> ring
private lemma HenselRing.zero_mul (a : HenselRing) :
    (⟨0, 0, 0, 0⟩ : HenselRing).mul a = ⟨0, 0, 0, 0⟩ := by
  apply HenselRing.ext <;> dsimp only [HenselRing.mul] <;> ring
private lemma HenselRing.mul_comm (a b : HenselRing) : a.mul b = b.mul a := by
  apply HenselRing.ext <;> dsimp only [HenselRing.mul] <;> ring

private local instance instCommRingHenselRing : CommRing HenselRing where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 0⟩
  add := HenselRing.add
  neg := HenselRing.neg
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩
  nsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2, n • a.c3⟩
  zsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2, n • a.c3⟩
  mul := HenselRing.mul
  nsmul_zero a := HenselRing.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := HenselRing.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
    (succ_nsmul _ _)
  zsmul_zero' a := HenselRing.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := HenselRing.ext (SubNegMonoid.zsmul_succ' n a.c0)
    (SubNegMonoid.zsmul_succ' n a.c1) (SubNegMonoid.zsmul_succ' n a.c2)
    (SubNegMonoid.zsmul_succ' n a.c3)
  zsmul_neg' n a := HenselRing.ext (SubNegMonoid.zsmul_neg' n a.c0)
    (SubNegMonoid.zsmul_neg' n a.c1) (SubNegMonoid.zsmul_neg' n a.c2)
    (SubNegMonoid.zsmul_neg' n a.c3)
  add_assoc a b c := HenselRing.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _)
  zero_add a := HenselRing.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero a := HenselRing.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm a b := HenselRing.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := HenselRing.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _)
  sub_eq_add_neg a b := HenselRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc := HenselRing.mul_assoc
  one_mul := HenselRing.one_mul
  mul_one a := (HenselRing.mul_comm a _).trans (HenselRing.one_mul a)
  left_distrib := HenselRing.left_distrib
  right_distrib a b c := by
    change (a.add b).mul c = (a.mul c).add (b.mul c)
    rw [HenselRing.mul_comm, HenselRing.left_distrib, HenselRing.mul_comm c, HenselRing.mul_comm c]
  zero_mul := HenselRing.zero_mul
  mul_zero a := (HenselRing.mul_comm a _).trans (HenselRing.zero_mul a)
  mul_comm := HenselRing.mul_comm

private lemma HenselRing.add_eq (a b : HenselRing) : a + b = HenselRing.add a b := rfl
private lemma HenselRing.neg_eq (a : HenselRing) : -a = HenselRing.neg a := rfl
private lemma HenselRing.mul_eq (a b : HenselRing) : a * b = HenselRing.mul a b := rfl
private lemma HenselRing.zero_eq : (0 : HenselRing) = ⟨0, 0, 0, 0⟩ := rfl
private lemma HenselRing.one_eq : (1 : HenselRing) = ⟨1, 0, 0, 0⟩ := rfl

private def henselRingIntHom : ℤ →+* HenselRing where
  toFun k := ⟨(k : ZMod 8), 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply HenselRing.ext <;> simp [HenselRing.mul_eq, HenselRing.mul]
  map_zero' := rfl
  map_add' a b := by apply HenselRing.ext <;> simp [HenselRing.add_eq, HenselRing.add]

private def henselRingEval : P2 →+* HenselRing :=
  MvPolynomial.eval₂Hom henselRingIntHom
    (fun i : Fin 2 ↦ if i = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩)

private lemma henselRingEval_C (n : ℤ) :
    henselRingEval (C n) = ⟨(n : ZMod 8), 0, 0, 0⟩ :=
  eval₂Hom_C henselRingIntHom _ n

private lemma henselRingEval_X0 : henselRingEval (X 0) = ⟨0, 1, 0, 0⟩ := by simp [henselRingEval]

private lemma henselRingEval_X1 : henselRingEval (X 1) = ⟨0, 0, 1, 0⟩ := by simp [henselRingEval]

private lemma henselRingEval_lin (a0 a1 a2 a3 : ℤ) :
    henselRingEval (C a0 + C a1 * X 0 + C a2 * X 1 + C a3 * (X 0 * X 1)) =
      ⟨(a0 : ZMod 8), (a1 : ZMod 8), (a2 : ZMod 8), (a3 : ZMod 8)⟩ := by
  simp only [map_add, map_mul, henselRingEval_C, henselRingEval_X0, henselRingEval_X1]
  apply HenselRing.ext <;>
    simp [HenselRing.add_eq, HenselRing.mul_eq, HenselRing.add, HenselRing.mul]

private lemma hensel_basis_decomp (f : P2) :
    ∃ a0 a1 a2 a3 : ℤ,
      f - (C a0 + C a1 * X 0 + C a2 * X 1 + C a3 * (X 0 * X 1)) ∈ exampleHenselIdeal := by
  have hx2 : (X 0 ^ 2 + X 0 + 1 : P2) ∈ exampleHenselIdeal := Ideal.subset_span (by simp)
  have hy2 : (X 1 ^ 2 + X 1 + 1 : P2) ∈ exampleHenselIdeal := Ideal.subset_span (by simp)
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨c, 0, 0, 0, by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨a0, a1, a2, a3, hp⟩; rcases ihq with ⟨b0, b1, b2, b3, hq⟩
    refine ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, ?_⟩
    have heq : p + q - (C (a0 + b0) + C (a1 + b1) * X 0 + C (a2 + b2) * X 1 +
        C (a3 + b3) * (X 0 * X 1)) =
        (p - (C a0 + C a1 * X 0 + C a2 * X 1 + C a3 * (X 0 * X 1))) +
        (q - (C b0 + C b1 * X 0 + C b2 * X 1 + C b3 * (X 0 * X 1))) := by
      simp only [map_add]; ring
    rw [heq]; exact Ideal.add_mem _ hp hq
  | mul_X p i ih =>
    rcases ih with ⟨a0, a1, a2, a3, hp⟩; fin_cases i
    · refine ⟨-a1, a0 - a1, -a3, a2 - a3, ?_⟩
      change p * X 0 - (C (-a1) + C (a0 - a1) * X 0 + C (-a3) * X 1 +
        C (a2 - a3) * (X 0 * X 1)) ∈ exampleHenselIdeal
      have heq : p * X 0 - (C (-a1) + C (a0 - a1) * X 0 + C (-a3) * X 1 +
          C (a2 - a3) * (X 0 * X 1)) =
          (p - (C a0 + C a1 * X 0 + C a2 * X 1 + C a3 * (X 0 * X 1))) * X 0 +
          (C a1 + C a3 * X 1) * (X 0 ^ 2 + X 0 + 1) := by simp only [map_neg, map_sub]; ring
      rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hx2)
    · refine ⟨-a2, -a3, a0 - a2, a1 - a3, ?_⟩
      change p * X 1 - (C (-a2) + C (-a3) * X 0 + C (a0 - a2) * X 1 +
        C (a1 - a3) * (X 0 * X 1)) ∈ exampleHenselIdeal
      have heq : p * X 1 - (C (-a2) + C (-a3) * X 0 + C (a0 - a2) * X 1 +
          C (a1 - a3) * (X 0 * X 1)) =
          (p - (C a0 + C a1 * X 0 + C a2 * X 1 + C a3 * (X 0 * X 1))) * X 1 +
          (C a2 + C a3 * X 0) * (X 1 ^ 2 + X 1 + 1) := by simp only [map_neg, map_sub]; ring
      rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hy2)

private lemma henselRingEval_ker_eq : RingHom.ker henselRingEval = exampleHenselIdeal := by
  have hker : exampleHenselIdeal ≤ RingHom.ker henselRingEval := by
    rw [exampleHenselIdeal, Ideal.span_le]; rintro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hg with rfl | rfl | rfl
    · simp only [sq, map_add, map_mul, map_one, henselRingEval_X0, HenselRing.add_eq,
        HenselRing.mul_eq, HenselRing.one_eq, HenselRing.zero_eq]; decide
    · simp only [sq, map_add, map_mul, map_one, henselRingEval_X1, HenselRing.add_eq,
        HenselRing.mul_eq, HenselRing.one_eq, HenselRing.zero_eq]; decide
    · rw [henselRingEval_C, HenselRing.zero_eq]; decide
  refine le_antisymm (fun f hf ↦ ?_) hker
  obtain ⟨a0, a1, a2, a3, hsub⟩ := hensel_basis_decomp f
  have hev : henselRingEval (C a0 + C a1 * X 0 + C a2 * X 1 + C a3 * (X 0 * X 1)) = 0 := by
    have h0 : henselRingEval (f - (C a0 + C a1 * X 0 + C a2 * X 1 + C a3 * (X 0 * X 1))) = 0 :=
      hker hsub
    rw [map_sub, RingHom.mem_ker.mp hf, zero_sub, neg_eq_zero] at h0; exact h0
  rw [henselRingEval_lin] at hev
  have hd0 : ((8 : ℕ) : ℤ) ∣ a0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a0 8).mp (congrArg HenselRing.c0 hev)
  have hd1 : ((8 : ℕ) : ℤ) ∣ a1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a1 8).mp (congrArg HenselRing.c1 hev)
  have hd2 : ((8 : ℕ) : ℤ) ∣ a2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a2 8).mp (congrArg HenselRing.c2 hev)
  have hd3 : ((8 : ℕ) : ℤ) ∣ a3 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a3 8).mp (congrArg HenselRing.c3 hev)
  rcases hd0 with ⟨q0, rfl⟩; rcases hd1 with ⟨q1, rfl⟩
  rcases hd2 with ⟨q2, rfl⟩; rcases hd3 with ⟨q3, rfl⟩
  have h8 : (C 8 : P2) ∈ exampleHenselIdeal := Ideal.subset_span (by simp)
  have hlin : (C (((8 : ℕ) : ℤ) * q0) + C (((8 : ℕ) : ℤ) * q1) * X 0 +
      C (((8 : ℕ) : ℤ) * q2) * X 1 + C (((8 : ℕ) : ℤ) * q3) * (X 0 * X 1) : P2) =
      (C q0 + C q1 * X 0 + C q2 * X 1 + C q3 * (X 0 * X 1)) * C 8 := by
    simp only [Nat.cast_ofNat, map_mul, map_ofNat]; ring
  have hlin_mem : (C (((8 : ℕ) : ℤ) * q0) + C (((8 : ℕ) : ℤ) * q1) * X 0 +
      C (((8 : ℕ) : ℤ) * q2) * X 1 + C (((8 : ℕ) : ℤ) * q3) * (X 0 * X 1) : P2) ∈
      exampleHenselIdeal := by rw [hlin]; exact Ideal.mul_mem_left _ _ h8
  simpa using Ideal.add_mem exampleHenselIdeal hsub hlin_mem

private lemma henselRingEval_surjective : Function.Surjective henselRingEval := by
  rintro ⟨b0, b1, b2, b3⟩
  refine ⟨C (b0.val : ℤ) + C (b1.val : ℤ) * X 0 + C (b2.val : ℤ) * X 1 +
    C (b3.val : ℤ) * (X 0 * X 1), ?_⟩
  rw [henselRingEval_lin]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

private noncomputable def exampleHenselEquiv :
    (P2 ⧸ exampleHenselIdeal) ≃+* HenselRing :=
  (Ideal.quotEquivOfEq henselRingEval_ker_eq.symm).trans
    (RingHom.quotientKerEquivOfSurjective henselRingEval_surjective)

private lemma exampleHenselEquiv_mk (f : P2) :
    exampleHenselEquiv (Ideal.Quotient.mk exampleHenselIdeal f) = henselRingEval f := by
  simp only [exampleHenselEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- `ℤ[x, y] / ⟨x^2 + x + 1, y^2 + y + 1, 8⟩` is a finite `ℤ`-algebra. -/
theorem exampleHensel_finite :
    Module.Finite ℤ (MvPolynomial (Fin 2) ℤ ⧸ exampleHenselIdeal) := by
  classical
  refine Module.Finite.of_fg_top ⟨{Ideal.Quotient.mk exampleHenselIdeal 1,
    Ideal.Quotient.mk exampleHenselIdeal (X 0), Ideal.Quotient.mk exampleHenselIdeal (X 1),
    Ideal.Quotient.mk exampleHenselIdeal (X 0 * X 1)}, ?_⟩
  rw [eq_top_iff]; intro q _; rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
  obtain ⟨a0, a1, a2, a3, hsub⟩ := hensel_basis_decomp f
  have hmk : Ideal.Quotient.mk exampleHenselIdeal f =
      a0 • Ideal.Quotient.mk exampleHenselIdeal 1 +
      a1 • Ideal.Quotient.mk exampleHenselIdeal (X 0) +
      a2 • Ideal.Quotient.mk exampleHenselIdeal (X 1) +
      a3 • Ideal.Quotient.mk exampleHenselIdeal (X 0 * X 1) := by
    rw [← sub_eq_zero]
    simpa [map_sub, map_add, map_mul, zsmul_eq_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr hsub
  rw [hmk]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- In `R = ℤ[x, y] / ⟨x^2 + x + 1, y^2 + y + 1, 8⟩`, the elements `f₁ = 2x + 1`, `f₂ = 4y + 1`,
and `f₃ = -2y - 1` define units whose exponent lattice in `ℤ^3` is spanned by
`(0, 2, 0)`, `(2, 0, 2)`, and `(-2, 0, 2)`. -/
theorem exampleHensel_exponentLattice :
    let R := MvPolynomial (Fin 2) ℤ ⧸ exampleHenselIdeal
    ∃ u : Fin 3 → Rˣ,
      (u 0 : R) = Ideal.Quotient.mk exampleHenselIdeal (C 2 * X 0 + 1) ∧
      (u 1 : R) = Ideal.Quotient.mk exampleHenselIdeal (C 4 * X 1 + 1) ∧
      (u 2 : R) = Ideal.Quotient.mk exampleHenselIdeal (-C 2 * X 1 - 1) ∧
      exponentLattice u =
        Submodule.span ℤ {![(0 : ℤ), 2, 0], ![(2 : ℤ), 0, 2], ![(-2 : ℤ), 0, 2]} := by
  intro R
  let r0 : HenselRing := ⟨1, 2, 0, 0⟩
  let r1 : HenselRing := ⟨1, 0, 4, 0⟩
  let r2 : HenselRing := ⟨7, 0, 6, 0⟩
  have hr0_inv : r0 * ⟨5, 2, 0, 0⟩ = 1 := by
    rw [HenselRing.mul_eq, HenselRing.one_eq]; decide
  have hr1_inv : r1 * r1 = 1 := by rw [HenselRing.mul_eq, HenselRing.one_eq]; decide
  have hr2_inv : r2 * ⟨3, 0, 6, 0⟩ = 1 := by
    rw [HenselRing.mul_eq, HenselRing.one_eq]; decide
  let u0H : HenselRingˣ := ⟨r0, ⟨5, 2, 0, 0⟩, hr0_inv, (mul_comm _ _).trans hr0_inv⟩
  let u1H : HenselRingˣ := ⟨r1, r1, hr1_inv, hr1_inv⟩
  let u2H : HenselRingˣ := ⟨r2, ⟨3, 0, 6, 0⟩, hr2_inv, (mul_comm _ _).trans hr2_inv⟩
  have hr0_2 : r0 ^ (2 : ℕ) = ⟨5, 0, 0, 0⟩ := by
    rw [sq, HenselRing.mul_eq]; decide
  have hr0_3 : r0 ^ (3 : ℕ) = ⟨5, 2, 0, 0⟩ := by
    rw [pow_succ, hr0_2, HenselRing.mul_eq]; decide
  have hr0_4 : r0 ^ (4 : ℕ) = 1 := by
    rw [pow_succ', hr0_3, hr0_inv]
  have hr2_2 : r2 ^ (2 : ℕ) = ⟨5, 0, 0, 0⟩ := by
    rw [sq, HenselRing.mul_eq]; decide
  have hr2_3 : r2 ^ (3 : ℕ) = ⟨3, 0, 6, 0⟩ := by
    rw [pow_succ, hr2_2, HenselRing.mul_eq]; decide
  have hr2_4 : r2 ^ (4 : ℕ) = 1 := by
    rw [pow_succ', hr2_3, hr2_inv]
  have hpow0 : u0H ^ (4 : ℕ) = 1 := Units.ext hr0_4
  have hpow1 : u1H ^ (2 : ℕ) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, sq]; exact hr1_inv)
  have hpow2 : u2H ^ (4 : ℕ) = 1 := Units.ext hr2_4
  let eU : Rˣ ≃* HenselRingˣ := Units.mapEquiv exampleHenselEquiv.toMulEquiv
  let u : Fin 3 → Rˣ := ![eU.symm u0H, eU.symm u1H, eU.symm u2H]
  have heU_val : ∀ x : Rˣ, exampleHenselEquiv (x : R) = (eU x : HenselRing) := fun _ ↦ rfl
  have hu0 : (u 0 : R) = Ideal.Quotient.mk exampleHenselIdeal (C 2 * X 0 + 1) := by
    apply exampleHenselEquiv.injective
    have hev : exampleHenselEquiv (Ideal.Quotient.mk exampleHenselIdeal (C 2 * X 0 + 1)) = r0 := by
      rw [exampleHenselEquiv_mk, map_add, map_mul, map_one, henselRingEval_C, henselRingEval_X0,
        HenselRing.add_eq, HenselRing.mul_eq, HenselRing.one_eq]; decide
    rw [hev, heU_val, show u 0 = eU.symm u0H from rfl, eU.apply_symm_apply]
  have hu1 : (u 1 : R) = Ideal.Quotient.mk exampleHenselIdeal (C 4 * X 1 + 1) := by
    apply exampleHenselEquiv.injective
    have hev : exampleHenselEquiv (Ideal.Quotient.mk exampleHenselIdeal (C 4 * X 1 + 1)) = r1 := by
      rw [exampleHenselEquiv_mk, map_add, map_mul, map_one, henselRingEval_C, henselRingEval_X1,
        HenselRing.add_eq, HenselRing.mul_eq, HenselRing.one_eq]; decide
    rw [hev, heU_val, show u 1 = eU.symm u1H from rfl, eU.apply_symm_apply]
  have hu2 : (u 2 : R) = Ideal.Quotient.mk exampleHenselIdeal (-C 2 * X 1 - 1) := by
    apply exampleHenselEquiv.injective
    have hev : exampleHenselEquiv (Ideal.Quotient.mk exampleHenselIdeal (-C 2 * X 1 - 1)) = r2 := by
      rw [exampleHenselEquiv_mk, map_sub, map_mul, map_neg, map_one, henselRingEval_C,
        henselRingEval_X1, sub_eq_add_neg, HenselRing.add_eq, HenselRing.neg_eq, HenselRing.neg_eq,
        HenselRing.mul_eq, HenselRing.one_eq]; decide
    rw [hev, heU_val, show u 2 = eU.symm u2H from rfl, eU.apply_symm_apply]
  have hlat_eq : exponentLattice u = exponentLattice ![u0H, u1H, u2H] := by
    have hcomp : Units.map exampleHenselEquiv.toRingHom.toMonoidHom ∘ u = ![u0H, u1H, u2H] := by
      funext i; apply Units.ext
      fin_cases i <;> exact congrArg Units.val (eU.apply_symm_apply _)
    rw [← hcomp, exponentLattice_map_ringEquiv]
  refine ⟨u, hu0, hu1, hu2, ?_⟩
  rw [hlat_eq]
  have hmem_iff : ∀ a : Fin 3 → ℤ, a ∈ exponentLattice ![u0H, u1H, u2H] ↔
      (a 0 : ZMod 4) = (a 2 : ZMod 4) ∧ (2 : ℤ) ∣ a 0 ∧ (2 : ℤ) ∣ a 1 := by
    intro a
    rw [mem_exponentLattice_iff, Fin.prod_univ_three]
    change u0H ^ a 0 * u1H ^ a 1 * u2H ^ a 2 = 1 ↔ _
    have hred : ∀ (w : HenselRingˣ) (n : ℕ) (hn : 0 < n) (hw : w ^ n = 1) (k : ℤ),
        w ^ k = w ^ (k % (n : ℤ)).toNat := fun w n hn hw k ↦ by
      have hdiv := Int.emod_add_mul_ediv k (n : ℤ)
      have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
      have hk_eq : k = ((k % (n : ℤ)).toNat : ℤ) + (n : ℤ) * (k / (n : ℤ)) := by
        rw [Int.toNat_of_nonneg hnn]; linarith
      conv_lhs => rw [hk_eq]
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hw, one_zpow, mul_one]
    rw [hred u0H 4 (by omega) hpow0 (a 0), hred u1H 2 (by omega) hpow1 (a 1),
      hred u2H 4 (by omega) hpow2 (a 2)]
    simp only [Nat.cast_ofNat]
    set r0' := (a 0 % 4).toNat; set r1' := (a 1 % 2).toNat; set r2' := (a 2 % 4).toNat
    have hr0_lt : r0' < 4 := by
      have := Int.emod_lt_of_pos (a 0) (by decide : (0 : ℤ) < 4)
      have := Int.emod_nonneg (a 0) (by decide : (4 : ℤ) ≠ 0); omega
    have hr1_lt : r1' < 2 := by
      have := Int.emod_lt_of_pos (a 1) (by decide : (0 : ℤ) < 2)
      have := Int.emod_nonneg (a 1) (by decide : (2 : ℤ) ≠ 0); omega
    have hr2_lt : r2' < 4 := by
      have := Int.emod_lt_of_pos (a 2) (by decide : (0 : ℤ) < 4)
      have := Int.emod_nonneg (a 2) (by decide : (4 : ℤ) ≠ 0); omega
    have hmod_iff :
        ((a 0 : ZMod 4) = (a 2 : ZMod 4) ∧ (2 : ℤ) ∣ a 0 ∧ (2 : ℤ) ∣ a 1) ↔
        (r0' = r2' ∧ r0' % 2 = 0 ∧ r1' = 0) := by
      have h0e : a 0 % 4 = (r0' : ℤ) := (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))).symm
      have h1e : a 1 % 2 = (r1' : ℤ) := (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))).symm
      have h2e : a 2 % 4 = (r2' : ℤ) := (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))).symm
      constructor
      · rintro ⟨h02, ⟨k0, hk0⟩, ⟨k1, hk1⟩⟩
        have h4 : ((4 : ℕ) : ℤ) ∣ (a 0 - a 2) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by rw [Int.cast_sub, h02, sub_self])
        rcases h4 with ⟨q, hq⟩; omega
      · rintro ⟨hr02, hr0even, hr10⟩
        refine ⟨?_, ⟨2 * (a 0 / 4) + (r0' / 2 : ℕ), by omega⟩, ⟨a 1 / 2, by omega⟩⟩
        have h4 : ((4 : ℕ) : ℤ) ∣ (a 0 - a 2) := ⟨a 0 / 4 - a 2 / 4, by omega⟩
        exact sub_eq_zero.mp (by
          rw [← Int.cast_sub]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4)
    rw [hmod_iff]
    have hval_iff : u0H ^ r0' * u1H ^ r1' * u2H ^ r2' = 1 ↔
        r0 ^ r0' * r1 ^ r1' * r2 ^ r2' = (1 : HenselRing) :=
      ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩
    rw [hval_iff]
    interval_cases r0' <;> interval_cases r1' <;> interval_cases r2' <;>
      simp only [pow_zero, pow_one, hr0_2, hr0_3, hr2_2, hr2_3, HenselRing.mul_eq,
        HenselRing.one_eq] <;> decide
  refine le_antisymm ?_ ?_
  · intro a ha
    obtain ⟨h02, ⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := (hmem_iff a).mp ha
    have h4 : ((4 : ℕ) : ℤ) ∣ (a 0 - a 2) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by rw [Int.cast_sub, h02, sub_self])
    rcases h4 with ⟨q, hq⟩
    have hc : a = k1 • ![(0 : ℤ), 2, 0] + (k0 - q) • ![(2 : ℤ), 0, 2] +
        (-q) • ![(-2 : ℤ), 0, 2] := by ext i; fin_cases i <;> dsimp <;> omega
    rw [hc]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]; rintro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rw [SetLike.mem_coe, hmem_iff]
    rcases hv with rfl | rfl | rfl
    · exact ⟨rfl, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
    · exact ⟨rfl, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨by decide, ⟨-1, rfl⟩, ⟨0, rfl⟩⟩

end ExampleHensel

/-! ### Worked Example 3: Section 4 non-coprime minimal primes (`lines 644–649`) -/

section ExampleNoncoprimePrimes

private lemma cyclo3_irreducible :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).natDegree = 2 := by
    compute_degree!
  have hmon : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hne : ¬ IsUnit (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hne, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
  have hb0 : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab]; exact hmon.leadingCoeff
  by_cases ha : a.natDegree = 0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
    have hca : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
    simpa [Polynomial.leadingCoeff, ha] using hca.map Polynomial.C
  · by_cases hb : b.natDegree = 0
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      have hcb : IsUnit b.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans hlc⟩
      simpa [Polynomial.leadingCoeff, hb] using hcb.map Polynomial.C
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have ha_u : a.leadingCoeff = 1 ∨ a.leadingCoeff = -1 :=
        Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, hlc⟩)
      have ha_eq : a = Polynomial.C (a.coeff 0) + Polynomial.C a.leadingCoeff * Polynomial.X := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
            Polynomial.coeff_C_mul_X, ↓reduceIte, Polynomial.leadingCoeff, ha1]
        · have hgt : a.natDegree < n + 2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_add,
            Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_C_mul_X]
          simp
      have hroot : ∃ r : ℤ, Polynomial.eval r a = 0 := by
        rcases ha_u with h1 | h1
        · exact ⟨-a.coeff 0, by rw [ha_eq, h1]; simp⟩
        · exact ⟨a.coeff 0, by rw [ha_eq, h1]; simp⟩
      rcases hroot with ⟨r, hr⟩
      have hval : r ^ 2 + r + 1 = 0 := by
        simpa [hr] using congrArg (Polynomial.eval r) hab
      nlinarith [sq_nonneg (2 * r + 1)]

/-- For `I = ⟨x^2 + x + 1, y^2 + y + 1⟩ ⊆ ℤ[x, y]`, the ideals `p₁ = ⟨x - y, y^2 + y + 1⟩` and
`p₂ = ⟨x + y + 1, y^2 + y + 1⟩` are prime ideals satisfying `I = p₁ ⊓ p₂` and
`p₁ ⊔ p₂ = ⟨x + 2, y + 2, 3⟩ ≠ ⊤`. -/
theorem example_noncoprime_minimal_primes :
    let I : Ideal (MvPolynomial (Fin 2) ℤ) :=
      Ideal.span {X 0 ^ 2 + X 0 + 1, X 1 ^ 2 + X 1 + 1}
    let p₁ : Ideal (MvPolynomial (Fin 2) ℤ) := Ideal.span {X 0 - X 1, X 1 ^ 2 + X 1 + 1}
    let p₂ : Ideal (MvPolynomial (Fin 2) ℤ) := Ideal.span {X 0 + X 1 + 1, X 1 ^ 2 + X 1 + 1}
    I = p₁ ⊓ p₂ ∧
    p₁.IsPrime ∧
    p₂.IsPrime ∧
    p₁ ⊔ p₂ = Ideal.span {X 0 + C 2, X 1 + C 2, C 3} ∧
    p₁ ⊔ p₂ ≠ ⊤ := by
  intro I p₁ p₂
  let cyc : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.X + 1
  have hI_le_p1 : I ≤ p₁ := by
    rw [Ideal.span_le]; rintro g (rfl | rfl)
    · have : (X 0 ^ 2 + X 0 + 1 : P2) = (X 0 + X 1 + 1) * (X 0 - X 1) + (X 1 ^ 2 + X 1 + 1) := by
        ring
      rw [SetLike.mem_coe, this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
  have hI_le_p2 : I ≤ p₂ := by
    rw [Ideal.span_le]; rintro g (rfl | rfl)
    · have : (X 0 ^ 2 + X 0 + 1 : P2) = (X 0 - X 1) * (X 0 + X 1 + 1) + (X 1 ^ 2 + X 1 + 1) := by
        ring
      rw [SetLike.mem_coe, this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
  have hp_prime : (Ideal.span {cyc}).IsPrime :=
    (Ideal.span_singleton_prime (by
      intro h; have := congrArg (fun q : Polynomial ℤ ↦ q.coeff 0) h; simp [cyc] at this)).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp cyclo3_irreducible)
  let ev1 : P2 →+* Polynomial ℤ := MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
  let ev2 : P2 →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ if i = 0 then -Polynomial.X - 1 else Polynomial.X)
  have hred_gen : ∀ (ev : P2 →+* Polynomial ℤ) (g : P2),
      (∀ c, ev (C c) = Polynomial.C c) →
      (X 0 - Polynomial.aeval (X 1 : P2) (ev (X 0)) ∈ Ideal.span {g}) →
      ev (X 1) = Polynomial.X →
      ∀ f : P2, f - Polynomial.aeval (X 1 : P2) (ev f) ∈ Ideal.span {g} := by
    intro ev g hC hX0 hX1 f
    induction f using MvPolynomial.induction_on with
    | C c => rw [hC]; simp
    | add a b iha ihb =>
      have : a + b - Polynomial.aeval (X 1 : P2) (ev (a + b)) =
          (a - Polynomial.aeval (X 1 : P2) (ev a)) + (b - Polynomial.aeval (X 1 : P2) (ev b)) := by
        simp only [map_add]; ring
      rw [this]; exact Ideal.add_mem _ iha ihb
    | mul_X a i iha =>
      have hXi : X i - Polynomial.aeval (X 1 : P2) (ev (X i)) ∈ Ideal.span {g} := by
        fin_cases i
        · exact hX0
        · simp [hX1]
      have heq : a * X i - Polynomial.aeval (X 1 : P2) (ev (a * X i)) =
          (a - Polynomial.aeval (X 1 : P2) (ev a)) * X i +
            Polynomial.aeval (X 1 : P2) (ev a) *
              (X i - Polynomial.aeval (X 1 : P2) (ev (X i))) := by
        simp only [map_mul]; ring
      rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ iha) (Ideal.mul_mem_left _ _ hXi)
  have hp1_eq : p₁ = Ideal.comap ev1 (Ideal.span {cyc}) := by
    refine le_antisymm ?_ fun f hf ↦ ?_
    · rw [Ideal.span_le]; rintro g (rfl | rfl)
      · rw [SetLike.mem_coe, Ideal.mem_comap]; simp [ev1]
      · rw [SetLike.mem_coe, Ideal.mem_comap]
        have : ev1 (X 1 ^ 2 + X 1 + 1) = cyc := by simp [ev1, cyc]
        rw [this]; exact Ideal.mem_span_singleton_self _
    · have hred := hred_gen ev1 (X 0 - X 1) (fun _ ↦ by simp [ev1]) (by simp [ev1])
        (by simp [ev1]) f
      rcases Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hf) with ⟨r, hr⟩
      have haev : Polynomial.aeval (X 1 : P2) (ev1 f) ∈ p₁ := by
        rw [hr, map_mul]; simp only [cyc, map_add, map_pow, Polynomial.aeval_X, map_one]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      have hsub : Ideal.span {(X 0 - X 1 : P2)} ≤ p₁ :=
        (Ideal.span_singleton_le_iff_mem p₁).mpr (Ideal.subset_span (by simp))
      simpa using Ideal.add_mem p₁ (hsub hred) haev
  have hp2_eq : p₂ = Ideal.comap ev2 (Ideal.span {cyc}) := by
    refine le_antisymm ?_ fun f hf ↦ ?_
    · rw [Ideal.span_le]; rintro g (rfl | rfl)
      · rw [SetLike.mem_coe, Ideal.mem_comap]
        have : ev2 (X 0 + X 1 + 1) = 0 := by simp [ev2]; ring
        rw [this]; exact Ideal.zero_mem _
      · rw [SetLike.mem_coe, Ideal.mem_comap]
        have : ev2 (X 1 ^ 2 + X 1 + 1) = cyc := by simp [ev2, cyc]
        rw [this]; exact Ideal.mem_span_singleton_self _
    · have hred := hred_gen ev2 (X 0 + X 1 + 1) (fun _ ↦ by simp [ev2]) (by
        have : (X 0 : P2) - Polynomial.aeval (X 1 : P2) (ev2 (X 0)) = X 0 + X 1 + 1 := by
          simp [ev2]; ring
        rw [this]; exact Ideal.mem_span_singleton_self _) (by simp [ev2]) f
      rcases Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hf) with ⟨r, hr⟩
      have haev : Polynomial.aeval (X 1 : P2) (ev2 f) ∈ p₂ := by
        rw [hr, map_mul]; simp only [cyc, map_add, map_pow, Polynomial.aeval_X, map_one]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      have hsub : Ideal.span {(X 0 + X 1 + 1 : P2)} ≤ p₂ :=
        (Ideal.span_singleton_le_iff_mem p₂).mpr (Ideal.subset_span (by simp))
      simpa using Ideal.add_mem p₂ (hsub hred) haev
  have hred1_all : ∀ g : P2,
      ∃ a b : P2, g - (a * X 0 + b) ∈ I ∧ a.degreeOf 0 = 0 ∧ b.degreeOf 0 = 0 := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => exact ⟨0, C c, by simp, by simp, by rw [degreeOf_C]⟩
    | add f₁ f₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, b₁, hf₁, ha₁, hb₁⟩; rcases ih₂ with ⟨a₂, b₂, hf₂, ha₂, hb₂⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_,
        Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le ha₁.le ha₂.le)),
        Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le hb₁.le hb₂.le))⟩
      have : f₁ + f₂ - ((a₁ + a₂) * X 0 + (b₁ + b₂)) =
          (f₁ - (a₁ * X 0 + b₁)) + (f₂ - (a₂ * X 0 + b₂)) := by ring
      rw [this]; exact Ideal.add_mem _ hf₁ hf₂
    | mul_X f₁ i ih =>
      rcases ih with ⟨a, b, hf₁, ha, hb⟩; fin_cases i
      · refine ⟨b - a, -a, ?_,
          Nat.eq_zero_of_le_zero (le_trans (degreeOf_sub_le _ _ _) (max_le hb.le ha.le)),
          by simpa [degreeOf_neg] using ha⟩
        change f₁ * X 0 - ((b - a) * X 0 + -a) ∈ I
        have : f₁ * X 0 - ((b - a) * X 0 + -a) =
            (f₁ - (a * X 0 + b)) * X 0 + a * (X 0 ^ 2 + X 0 + 1) := by ring
        rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf₁)
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · refine ⟨a * X 1, b * X 1, ?_,
          Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) (by simp [ha, degreeOf_X])),
          Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) (by simp [hb, degreeOf_X]))⟩
        change f₁ * X 1 - (a * X 1 * X 0 + b * X 1) ∈ I
        have : f₁ * X 1 - (a * X 1 * X 0 + b * X 1) = (f₁ - (a * X 0 + b)) * X 1 := by ring
        rw [this]; exact Ideal.mul_mem_right _ _ hf₁
  have hI_eq : I = p₁ ⊓ p₂ := by
    refine le_antisymm (le_inf hI_le_p1 hI_le_p2) fun f ⟨hf1, hf2⟩ ↦ ?_
    rcases hred1_all f with ⟨a, b, hfab, ha0, hb0⟩
    have hdeg0_ev : ∀ g : P2, g.degreeOf 0 = 0 →
        ev1 g = ev2 g ∧ g = Polynomial.aeval (X 1 : P2) (ev1 g) := fun g hg ↦ by
      have hmon : ∀ c ∈ g.support, monomial c (g.coeff c) = C (g.coeff c) * X 1 ^ (c 1) :=
          fun c hc ↦ by
        have hc0 : c 0 = 0 := Nat.eq_zero_of_le_zero (hg ▸ le_degreeOf_of_mem_support 0 hc)
        have hc_eq : c = Finsupp.single 1 (c 1) := by ext i; fin_cases i <;> simp [hc0]
        rw [X_pow_eq_monomial, C_mul_monomial, mul_one, ← hc_eq]
      have hev1C : ∀ z : ℤ, ev1 (C z) = Polynomial.C z := fun z ↦ eval₂Hom_C Polynomial.C _ z
      have hev2C : ∀ z : ℤ, ev2 (C z) = Polynomial.C z := fun z ↦ eval₂Hom_C Polynomial.C _ z
      refine ⟨?_, ?_⟩
      · rw [g.as_sum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun c hc ↦ by
          rw [hmon c hc, map_mul, map_mul, map_pow, map_pow, hev1C, hev2C]; simp [ev1, ev2]
      · conv_lhs => rw [g.as_sum]
        conv_rhs => rw [g.as_sum]
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun c hc ↦ by
          rw [hmon c hc, map_mul, map_pow, hev1C]; simp [ev1]
    have hab1 : ev1 a * Polynomial.X + ev1 b ∈ Ideal.span {cyc} := by
      have h : a * X 0 + b ∈ p₁ := by simpa using Ideal.sub_mem p₁ hf1 (hI_le_p1 hfab)
      rw [hp1_eq, Ideal.mem_comap] at h; simpa [ev1] using h
    have hab2 : ev1 a * (-Polynomial.X - 1) + ev1 b ∈ Ideal.span {cyc} := by
      have h : a * X 0 + b ∈ p₂ := by simpa using Ideal.sub_mem p₂ hf2 (hI_le_p2 hfab)
      rw [hp2_eq, Ideal.mem_comap] at h
      simpa [ev2, (hdeg0_ev a ha0).1, (hdeg0_ev b hb0).1] using h
    have hdiff : ev1 a * (2 * Polynomial.X + 1) ∈ Ideal.span {cyc} := by
      have : ev1 a * (2 * Polynomial.X + 1) =
          (ev1 a * Polynomial.X + ev1 b) - (ev1 a * (-Polynomial.X - 1) + ev1 b) := by ring
      rw [this]; exact Ideal.sub_mem _ hab1 hab2
    have h2X1_notMem : (2 * Polynomial.X + 1 : Polynomial ℤ) ∉ Ideal.span {cyc} := by
      intro hmem; rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by
        rintro rfl; rw [mul_zero] at hq
        have := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hq; simp at this
      have hdl : (2 * Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
      have hcyc_deg : cyc.natDegree = 2 := by dsimp [cyc]; compute_degree!
      have hcyc0 : cyc ≠ 0 := fun h ↦ by
        have := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h; simp [cyc] at this
      have hdr : (cyc * q).natDegree = 2 + q.natDegree := by
        rw [Polynomial.natDegree_mul hcyc0 hq0, hcyc_deg]
      have := congrArg Polynomial.natDegree hq; omega
    have ha_div : ev1 a ∈ Ideal.span {cyc} := (hp_prime.mem_or_mem hdiff).resolve_right h2X1_notMem
    have hb_div : ev1 b ∈ Ideal.span {cyc} := by
      have : ev1 b = (ev1 a * Polynomial.X + ev1 b) - ev1 a * Polynomial.X := by ring
      rw [this]; exact Ideal.sub_mem _ hab1 (Ideal.mul_mem_right _ _ ha_div)
    have hback : ∀ g : P2, g.degreeOf 0 = 0 → ev1 g ∈ Ideal.span {cyc} → g ∈ I := fun g hg hd ↦ by
      rcases Ideal.mem_span_singleton.mp hd with ⟨r, hr⟩
      rw [(hdeg0_ev g hg).2, hr, map_mul]
      simp only [cyc, map_add, map_pow, Polynomial.aeval_X, map_one]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    have hsum_mem : f - (a * X 0 + b) + (a * X 0 + b) ∈ I :=
      Ideal.add_mem I hfab
        (Ideal.add_mem I (Ideal.mul_mem_right (X 0) I (hback a ha0 ha_div)) (hback b hb0 hb_div))
    simpa using hsum_mem
  have hsup : p₁ ⊔ p₂ = Ideal.span {X 0 + C 2, X 1 + C 2, C 3} := by
    have h2y1 : (C 2 * X 1 + 1 : P2) ∈ p₁ ⊔ p₂ := by
      have : (C 2 * X 1 + 1 : P2) = (X 0 + X 1 + 1) - (X 0 - X 1) := by simp only [map_ofNat]; ring
      rw [this]; exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
        (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    have h3 : (C 3 : P2) ∈ p₁ ⊔ p₂ := by
      have : (C 3 : P2) = C 4 * (X 1 ^ 2 + X 1 + 1) - (C 2 * X 1 + 1) * (C 2 * X 1 + 1) := by
        simp only [map_ofNat]; ring
      rw [this]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ h2y1)
    have hy2 : (X 1 + C 2 : P2) ∈ p₁ ⊔ p₂ := by
      have : (X 1 + C 2 : P2) = C 2 * (C 2 * X 1 + 1) - C 3 * X 1 := by simp only [map_ofNat]; ring
      rw [this]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2y1) (Ideal.mul_mem_right _ _ h3)
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [Ideal.span_le]; rintro g (rfl | rfl)
      · have : (X 0 - X 1 : P2) = (X 0 + C 2) - (X 1 + C 2) := by ring
        rw [SetLike.mem_coe, this]
        exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      · have : (X 1 ^ 2 + X 1 + 1 : P2) = (X 1 - 1) * (X 1 + C 2) + C 3 := by
          simp only [map_ofNat]; ring
        rw [SetLike.mem_coe, this]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp))
    · rw [Ideal.span_le]; rintro g (rfl | rfl)
      · have : (X 0 + X 1 + 1 : P2) = (X 0 + C 2) + (X 1 + C 2) - C 3 := by
          simp only [map_ofNat]; ring
        rw [SetLike.mem_coe, this]
        exact Ideal.sub_mem _
          (Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp))
      · have : (X 1 ^ 2 + X 1 + 1 : P2) = (X 1 - 1) * (X 1 + C 2) + C 3 := by
          simp only [map_ofNat]; ring
        rw [SetLike.mem_coe, this]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp))
    · rw [Ideal.span_le]; rintro g (rfl | rfl | rfl)
      · have : (X 0 + C 2 : P2) = (X 0 - X 1) + (X 1 + C 2) := by ring
        rw [SetLike.mem_coe, this]
        exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp))) hy2
      · exact hy2
      · exact h3
  have hne_top : p₁ ⊔ p₂ ≠ ⊤ := by
    rw [hsup]
    let ev3 : P2 →+* ZMod 3 := MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 3)) (fun _ ↦ 1)
    intro htop
    have hle : Ideal.span {X 0 + C 2, X 1 + C 2, C 3} ≤ RingHom.ker ev3 := by
      rw [Ideal.span_le]; rintro g (rfl | rfl | rfl) <;>
        (rw [SetLike.mem_coe, RingHom.mem_ker]; simp only [ev3, map_add, eval₂Hom_X',
          map_ofNat]; decide)
    have h1 : (1 : P2) ∈ RingHom.ker ev3 := hle (htop.symm ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1; exact absurd h1 (by decide)
  exact ⟨hI_eq, hp1_eq ▸ Ideal.IsPrime.comap ev1, hp2_eq ▸ Ideal.IsPrime.comap ev2, hsup, hne_top⟩

end ExampleNoncoprimePrimes

/-! ### Worked Example 4: Section 5 non-reduced unit group (`lines 1108–1131`) -/

section ExampleNonReduced

/-- The ideal `I = ⟨x^3, 6x^2, y^2 + y + 1⟩ ⊆ ℤ[x, y]` from the non-reduced unit group example. -/
noncomputable def exampleNonReducedIdeal : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {X 0 ^ 3, C 6 * X 0 ^ 2, X 1 ^ 2 + X 1 + 1}

/-- Concrete model of the Eisenstein integers `ℤ[ω] = ℤ[y] / ⟨y^2 + y + 1⟩`. -/
private structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

private lemma EisensteinInt.ext {a b : EisensteinInt} (h0 : a.re = b.re) (h1 : a.im = b.im) :
    a = b := by cases a; cases b; congr

private def EisensteinInt.add (a b : EisensteinInt) : EisensteinInt := ⟨a.re + b.re, a.im + b.im⟩
private def EisensteinInt.neg (a : EisensteinInt) : EisensteinInt := ⟨-a.re, -a.im⟩
private def EisensteinInt.mul (a b : EisensteinInt) : EisensteinInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩

private lemma EisensteinInt.mul_assoc (a b c : EisensteinInt) :
    (a.mul b).mul c = a.mul (b.mul c) := by
  apply EisensteinInt.ext <;> dsimp only [EisensteinInt.mul] <;> ring
private lemma EisensteinInt.one_mul (a : EisensteinInt) : (⟨1, 0⟩ : EisensteinInt).mul a = a := by
  apply EisensteinInt.ext <;> dsimp only [EisensteinInt.mul] <;> ring
private lemma EisensteinInt.left_distrib (a b c : EisensteinInt) :
    a.mul (b.add c) = (a.mul b).add (a.mul c) := by
  apply EisensteinInt.ext <;> dsimp only [EisensteinInt.add, EisensteinInt.mul] <;> ring
private lemma EisensteinInt.zero_mul (a : EisensteinInt) :
    (⟨0, 0⟩ : EisensteinInt).mul a = ⟨0, 0⟩ := by
  apply EisensteinInt.ext <;> dsimp only [EisensteinInt.mul] <;> ring
private lemma EisensteinInt.mul_comm (a b : EisensteinInt) : a.mul b = b.mul a := by
  apply EisensteinInt.ext <;> dsimp only [EisensteinInt.mul] <;> ring

private local instance instCommRingEisensteinInt : CommRing EisensteinInt where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := EisensteinInt.add
  neg := EisensteinInt.neg
  sub a b := ⟨a.re - b.re, a.im - b.im⟩
  nsmul n a := ⟨n • a.re, n • a.im⟩
  zsmul n a := ⟨n • a.re, n • a.im⟩
  mul := EisensteinInt.mul
  nsmul_zero a := EisensteinInt.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := EisensteinInt.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := EisensteinInt.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := EisensteinInt.ext (SubNegMonoid.zsmul_succ' n a.re)
    (SubNegMonoid.zsmul_succ' n a.im)
  zsmul_neg' n a := EisensteinInt.ext (SubNegMonoid.zsmul_neg' n a.re)
    (SubNegMonoid.zsmul_neg' n a.im)
  add_assoc a b c := EisensteinInt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := EisensteinInt.ext (zero_add _) (zero_add _)
  add_zero a := EisensteinInt.ext (add_zero _) (add_zero _)
  add_comm a b := EisensteinInt.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := EisensteinInt.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := EisensteinInt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc := EisensteinInt.mul_assoc
  one_mul := EisensteinInt.one_mul
  mul_one a := (EisensteinInt.mul_comm a _).trans (EisensteinInt.one_mul a)
  left_distrib := EisensteinInt.left_distrib
  right_distrib a b c := by
    change (a.add b).mul c = (a.mul c).add (b.mul c)
    rw [EisensteinInt.mul_comm, EisensteinInt.left_distrib, EisensteinInt.mul_comm c,
      EisensteinInt.mul_comm c]
  zero_mul := EisensteinInt.zero_mul
  mul_zero a := (EisensteinInt.mul_comm a _).trans (EisensteinInt.zero_mul a)
  mul_comm := EisensteinInt.mul_comm

private lemma EisensteinInt.add_eq (a b : EisensteinInt) : a + b = EisensteinInt.add a b := rfl
private lemma EisensteinInt.mul_eq (a b : EisensteinInt) : a * b = EisensteinInt.mul a b := rfl
private lemma EisensteinInt.zero_eq : (0 : EisensteinInt) = ⟨0, 0⟩ := rfl
private lemma EisensteinInt.one_eq : (1 : EisensteinInt) = ⟨1, 0⟩ := rfl

private def eisensteinNorm (z : EisensteinInt) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

private lemma eisensteinNorm_mul (a b : EisensteinInt) :
    eisensteinNorm (a * b) = eisensteinNorm a * eisensteinNorm b := by
  rw [EisensteinInt.mul_eq]; dsimp [eisensteinNorm, EisensteinInt.mul]; ring

private lemma eisensteinInt_noZeroDivisors (a b : EisensteinInt) (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  have hn : eisensteinNorm a * eisensteinNorm b = 0 := by rw [← eisensteinNorm_mul, h]; rfl
  rcases mul_eq_zero.mp hn with ha | hb
  · left; rw [EisensteinInt.zero_eq]
    apply EisensteinInt.ext <;> dsimp only [eisensteinNorm] at ha ⊢ <;>
      nlinarith [sq_nonneg (a.re - 2 * a.im), sq_nonneg (2 * a.re - a.im)]
  · right; rw [EisensteinInt.zero_eq]
    apply EisensteinInt.ext <;> dsimp only [eisensteinNorm] at hb ⊢ <;>
      nlinarith [sq_nonneg (b.re - 2 * b.im), sq_nonneg (2 * b.re - b.im)]

private lemma eisensteinInt_unit_mem_powers (u : EisensteinIntˣ) :
    ∃ k : Fin 6, u.1 = (⟨1, 1⟩ : EisensteinInt) ^ k.1 := by
  have hnm : eisensteinNorm u.1 * eisensteinNorm u.inv = 1 := by
    rw [← eisensteinNorm_mul, u.val_inv]; rfl
  have hge0 : ∀ z : EisensteinInt, 0 ≤ eisensteinNorm z := fun z ↦ by
    dsimp [eisensteinNorm]; nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
  have hn1 : eisensteinNorm u.1 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnm with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · linarith [hge0 u.1]
  have hre : -1 ≤ u.1.re ∧ u.1.re ≤ 1 := by
    dsimp [eisensteinNorm] at hn1; constructor <;> nlinarith [sq_nonneg (u.1.re - 2 * u.1.im)]
  have him : -1 ≤ u.1.im ∧ u.1.im ≤ 1 := by
    dsimp [eisensteinNorm] at hn1; constructor <;> nlinarith [sq_nonneg (2 * u.1.re - u.1.im)]
  have hp2 : (⟨1, 1⟩ : EisensteinInt) ^ (2 : ℕ) = ⟨0, 1⟩ := by
    rw [sq, EisensteinInt.mul_eq]; decide
  have hp3 : (⟨1, 1⟩ : EisensteinInt) ^ (3 : ℕ) = ⟨-1, 0⟩ := by
    rw [pow_succ, hp2, EisensteinInt.mul_eq]; decide
  have hp4 : (⟨1, 1⟩ : EisensteinInt) ^ (4 : ℕ) = ⟨-1, -1⟩ := by
    rw [pow_succ, hp3, EisensteinInt.mul_eq]; decide
  have hp5 : (⟨1, 1⟩ : EisensteinInt) ^ (5 : ℕ) = ⟨0, -1⟩ := by
    rw [pow_succ, hp4, EisensteinInt.mul_eq]; decide
  rcases u with ⟨⟨a, b⟩, _, _, _⟩
  dsimp [eisensteinNorm] at hn1 hre him
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals norm_num at hn1
  · exact ⟨4, hp4.symm⟩
  · exact ⟨3, hp3.symm⟩
  · exact ⟨5, hp5.symm⟩
  · exact ⟨2, hp2.symm⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, (pow_one _).symm⟩

private lemma nonReduced_basis_decomp (f : P2) :
    ∃ a0 a1 a2 a3 a4 a5 : ℤ,
      f - (C a0 + C a1 * X 1 + C a2 * X 0 + C a3 * (X 0 * X 1) +
        C a4 * X 0 ^ 2 + C a5 * (X 0 ^ 2 * X 1)) ∈ exampleNonReducedIdeal := by
  have hx3 : (X 0 ^ 3 : P2) ∈ exampleNonReducedIdeal := Ideal.subset_span (by simp)
  have hy2 : (X 1 ^ 2 + X 1 + 1 : P2) ∈ exampleNonReducedIdeal := Ideal.subset_span (by simp)
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨c, 0, 0, 0, 0, 0, by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨a0, a1, a2, a3, a4, a5, hp⟩; rcases ihq with ⟨b0, b1, b2, b3, b4, b5, hq⟩
    refine ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5, ?_⟩
    have heq : p + q - (C (a0 + b0) + C (a1 + b1) * X 1 + C (a2 + b2) * X 0 +
        C (a3 + b3) * (X 0 * X 1) + C (a4 + b4) * X 0 ^ 2 + C (a5 + b5) * (X 0 ^ 2 * X 1)) =
        (p - (C a0 + C a1 * X 1 + C a2 * X 0 + C a3 * (X 0 * X 1) +
          C a4 * X 0 ^ 2 + C a5 * (X 0 ^ 2 * X 1))) +
        (q - (C b0 + C b1 * X 1 + C b2 * X 0 + C b3 * (X 0 * X 1) +
          C b4 * X 0 ^ 2 + C b5 * (X 0 ^ 2 * X 1))) := by simp only [map_add]; ring
    rw [heq]; exact Ideal.add_mem _ hp hq
  | mul_X p i ih =>
    rcases ih with ⟨a0, a1, a2, a3, a4, a5, hp⟩; fin_cases i
    · refine ⟨0, 0, a0, a1, a2, a3, ?_⟩
      change p * X 0 - (C 0 + C 0 * X 1 + C a0 * X 0 + C a1 * (X 0 * X 1) +
        C a2 * X 0 ^ 2 + C a3 * (X 0 ^ 2 * X 1)) ∈ exampleNonReducedIdeal
      have heq : p * X 0 - (C 0 + C 0 * X 1 + C a0 * X 0 + C a1 * (X 0 * X 1) +
          C a2 * X 0 ^ 2 + C a3 * (X 0 ^ 2 * X 1)) =
          (p - (C a0 + C a1 * X 1 + C a2 * X 0 + C a3 * (X 0 * X 1) +
            C a4 * X 0 ^ 2 + C a5 * (X 0 ^ 2 * X 1))) * X 0 +
          (C a4 + C a5 * X 1) * X 0 ^ 3 := by simp only [map_zero]; ring
      rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hx3)
    · refine ⟨-a1, a0 - a1, -a3, a2 - a3, -a5, a4 - a5, ?_⟩
      change p * X 1 - (C (-a1) + C (a0 - a1) * X 1 + C (-a3) * X 0 +
        C (a2 - a3) * (X 0 * X 1) + C (-a5) * X 0 ^ 2 + C (a4 - a5) * (X 0 ^ 2 * X 1)) ∈
        exampleNonReducedIdeal
      have heq : p * X 1 - (C (-a1) + C (a0 - a1) * X 1 + C (-a3) * X 0 +
          C (a2 - a3) * (X 0 * X 1) + C (-a5) * X 0 ^ 2 + C (a4 - a5) * (X 0 ^ 2 * X 1)) =
          (p - (C a0 + C a1 * X 1 + C a2 * X 0 + C a3 * (X 0 * X 1) +
            C a4 * X 0 ^ 2 + C a5 * (X 0 ^ 2 * X 1))) * X 1 +
          (C a1 + C a3 * X 0 + C a5 * X 0 ^ 2) * (X 1 ^ 2 + X 1 + 1) := by
        simp only [map_neg, map_sub]; ring
      rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hy2)

/-- `ℤ[x, y] / ⟨x^3, 6x^2, y^2 + y + 1⟩` is a finite `ℤ`-algebra. -/
theorem exampleNonReduced_finite :
    Module.Finite ℤ (MvPolynomial (Fin 2) ℤ ⧸ exampleNonReducedIdeal) := by
  classical
  refine Module.Finite.of_fg_top ⟨{Ideal.Quotient.mk exampleNonReducedIdeal 1,
    Ideal.Quotient.mk exampleNonReducedIdeal (X 1), Ideal.Quotient.mk exampleNonReducedIdeal (X 0),
    Ideal.Quotient.mk exampleNonReducedIdeal (X 0 * X 1),
    Ideal.Quotient.mk exampleNonReducedIdeal (X 0 ^ 2),
    Ideal.Quotient.mk exampleNonReducedIdeal (X 0 ^ 2 * X 1)}, ?_⟩
  rw [eq_top_iff]; intro q _; rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, hsub⟩ := nonReduced_basis_decomp f
  have hmk : Ideal.Quotient.mk exampleNonReducedIdeal f =
      a0 • Ideal.Quotient.mk exampleNonReducedIdeal 1 +
      a1 • Ideal.Quotient.mk exampleNonReducedIdeal (X 1) +
      a2 • Ideal.Quotient.mk exampleNonReducedIdeal (X 0) +
      a3 • Ideal.Quotient.mk exampleNonReducedIdeal (X 0 * X 1) +
      a4 • Ideal.Quotient.mk exampleNonReducedIdeal (X 0 ^ 2) +
      a5 • Ideal.Quotient.mk exampleNonReducedIdeal (X 0 ^ 2 * X 1) := by
    rw [← sub_eq_zero]
    simpa [map_sub, map_add, map_mul, zsmul_eq_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr hsub
  rw [hmk]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private def eisensteinIntHom : ℤ →+* EisensteinInt where
  toFun k := ⟨k, 0⟩
  map_one' := rfl
  map_mul' a b := by apply EisensteinInt.ext <;> simp [EisensteinInt.mul_eq, EisensteinInt.mul]
  map_zero' := rfl
  map_add' a b := by apply EisensteinInt.ext <;> simp [EisensteinInt.add_eq, EisensteinInt.add]

private def nonReducedToEisenstein : P2 →+* EisensteinInt :=
  MvPolynomial.eval₂Hom eisensteinIntHom (fun i : Fin 2 ↦ if i = 0 then 0 else ⟨0, 1⟩)

private lemma nonReducedToEisenstein_C (n : ℤ) :
    nonReducedToEisenstein (C n) = ⟨n, 0⟩ := eval₂Hom_C eisensteinIntHom _ n

private lemma nonReducedToEisenstein_X0 : nonReducedToEisenstein (X 0) = 0 := by
  simp [nonReducedToEisenstein]

private lemma nonReducedToEisenstein_X1 : nonReducedToEisenstein (X 1) = ⟨0, 1⟩ := by
  simp [nonReducedToEisenstein]

private lemma nonReducedToEisenstein_ker_le :
    exampleNonReducedIdeal ≤ RingHom.ker nonReducedToEisenstein := by
  rw [exampleNonReducedIdeal, Ideal.span_le]; rintro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases hg with rfl | rfl | rfl
  · simp [nonReducedToEisenstein_X0]
  · simp [nonReducedToEisenstein_X0]
  · simp only [sq, map_add, map_mul, map_one, nonReducedToEisenstein_X1,
      EisensteinInt.add_eq, EisensteinInt.mul_eq, EisensteinInt.one_eq, EisensteinInt.zero_eq]
    decide

private noncomputable def nonReducedModXHom :
    (P2 ⧸ exampleNonReducedIdeal) →+* EisensteinInt :=
  Ideal.Quotient.lift exampleNonReducedIdeal nonReducedToEisenstein
    (fun _ h ↦ nonReducedToEisenstein_ker_le h)

private lemma nonReducedModXHom_ker :
    RingHom.ker nonReducedModXHom =
      Ideal.span {Ideal.Quotient.mk exampleNonReducedIdeal (X 0)} := by
  refine le_antisymm ?_ ?_
  · intro q hq; rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    obtain ⟨a0, a1, a2, a3, a4, a5, hsub⟩ := nonReduced_basis_decomp f
    have h0 : nonReducedToEisenstein (C a0 + C a1 * X 1 + C a2 * X 0 + C a3 * (X 0 * X 1) +
        C a4 * X 0 ^ 2 + C a5 * (X 0 ^ 2 * X 1)) = 0 := by
      have hs := nonReducedToEisenstein_ker_le hsub
      rw [RingHom.mem_ker, map_sub] at hs
      have hfq : nonReducedToEisenstein f = 0 := hq
      rw [hfq, zero_sub, neg_eq_zero] at hs; exact hs
    have heval : nonReducedToEisenstein (C a0 + C a1 * X 1 + C a2 * X 0 + C a3 * (X 0 * X 1) +
        C a4 * X 0 ^ 2 + C a5 * (X 0 ^ 2 * X 1)) = ⟨a0, a1⟩ := by
      simp only [map_add, map_mul, map_pow, nonReducedToEisenstein_C,
        nonReducedToEisenstein_X0, nonReducedToEisenstein_X1,
        zero_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      apply EisensteinInt.ext <;>
        simp [EisensteinInt.add_eq, EisensteinInt.mul_eq, EisensteinInt.add, EisensteinInt.mul]
    rw [heval] at h0
    have ha0 : a0 = 0 := congrArg EisensteinInt.re h0
    have ha1 : a1 = 0 := congrArg EisensteinInt.im h0
    rw [ha0, ha1, map_zero, zero_mul, add_zero, zero_add] at hsub
    have hmk : Ideal.Quotient.mk exampleNonReducedIdeal f =
        Ideal.Quotient.mk exampleNonReducedIdeal
          (C a2 + C a3 * X 1 + C a4 * X 0 + C a5 * (X 0 * X 1)) *
        Ideal.Quotient.mk exampleNonReducedIdeal (X 0) := by
      rw [← map_mul, Ideal.Quotient.eq]
      have heq : f - (C a2 + C a3 * X 1 + C a4 * X 0 + C a5 * (X 0 * X 1)) * X 0 =
          f - (C a2 * X 0 + C a3 * (X 0 * X 1) + C a4 * X 0 ^ 2 + C a5 * (X 0 ^ 2 * X 1)) := by
        ring
      rw [heq]; exact hsub
    rw [hmk]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact nonReducedToEisenstein_X0

/-- The nilradical of `R = ℤ[x, y] / ⟨x^3, 6x^2, y^2 + y + 1⟩` is `⟨x̄⟩`, satisfying
`nilradical R ^ 3 = ⊥` and `nilradical R ^ 2 ≠ ⊥`. -/
theorem exampleNonReduced_nilradical :
    let R := MvPolynomial (Fin 2) ℤ ⧸ exampleNonReducedIdeal
    nilradical R = Ideal.span {Ideal.Quotient.mk exampleNonReducedIdeal (X 0)} ∧
      nilradical R ^ 3 = ⊥ ∧
      nilradical R ^ 2 ≠ ⊥ := by
  intro R
  have hnil : nilradical R = Ideal.span {Ideal.Quotient.mk exampleNonReducedIdeal (X 0)} := by
    refine le_antisymm ?_ ?_
    · intro q hq; rw [← nonReducedModXHom_ker, RingHom.mem_ker]
      rcases mem_nilradical.mp hq with ⟨k, hk⟩
      have hpow : nonReducedModXHom q ^ k = 0 := by rw [← map_pow, hk, map_zero]
      clear hk
      induction k with
      | zero => rw [pow_zero] at hpow; exact absurd (congrArg EisensteinInt.re hpow) (by decide)
      | succ m ih =>
        rw [pow_succ] at hpow
        rcases eisensteinInt_noZeroDivisors _ _ hpow with hm | hq0
        · exact ih hm
        · exact hq0
    · rw [Ideal.span_singleton_le_iff_mem]; refine mem_nilradical.mpr ⟨3, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  have hpow3 : nilradical R ^ 3 = ⊥ := by
    rw [hnil, Ideal.span_singleton_pow, eq_bot_iff, Ideal.span_singleton_le_iff_mem, Ideal.mem_bot,
      ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hpow2 : nilradical R ^ 2 ≠ ⊥ := by
    rw [hnil, Ideal.span_singleton_pow]; intro hbot
    have hmem : Ideal.Quotient.mk exampleNonReducedIdeal (X 0 ^ 2) = 0 := by
      simpa [map_pow] using Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))
    let IT3 : Ideal (Polynomial (ZMod 3)) := Ideal.span {(Polynomial.X : Polynomial (ZMod 3)) ^ 3}
    let ev3 : P2 →+* Polynomial (ZMod 3) ⧸ IT3 :=
      MvPolynomial.eval₂Hom
        ((Ideal.Quotient.mk IT3).comp (Polynomial.C.comp (Int.castRingHom (ZMod 3))))
        (fun i : Fin 2 ↦ if i = 0 then Ideal.Quotient.mk IT3 Polynomial.X else 1)
    have hev3X0 : ev3 (X 0) = Ideal.Quotient.mk IT3 Polynomial.X := by simp [ev3]
    have hev3X1 : ev3 (X 1) = 1 := by simp [ev3]
    have hker3 : exampleNonReducedIdeal ≤ RingHom.ker ev3 := by
      rw [exampleNonReducedIdeal, Ideal.span_le]; rintro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hg with rfl | rfl | rfl
      · rw [map_pow, hev3X0, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      · have h6 : ev3 (C 6) = 0 := by
          rw [eval₂Hom_C]; change Ideal.Quotient.mk IT3 (Polynomial.C ((6 : ℤ) : ZMod 3)) = 0
          rw [show ((6 : ℤ) : ZMod 3) = 0 by decide, map_zero, map_zero]
        rw [map_mul, h6, zero_mul]
      · rw [map_add, map_add, map_pow, map_one, hev3X1, one_pow,
          ← map_one (Ideal.Quotient.mk IT3), ← map_add, ← map_add,
          ← map_one Polynomial.C, ← map_add, ← map_add,
          show (1 + 1 + 1 : ZMod 3) = 0 by decide, map_zero, map_zero]
    have h0 := hker3 (Ideal.Quotient.eq_zero_iff_mem.mp hmem)
    rw [RingHom.mem_ker, map_pow, hev3X0, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h0
    rcases h0 with ⟨q, hq⟩
    have hc2 := congrArg (fun p : Polynomial (ZMod 3) ↦ p.coeff 2) hq
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul'] at hc2
  exact ⟨hnil, hpow3, hpow2⟩

/-- In `R = ℤ[x, y] / ⟨x^3, 6x^2, y^2 + y + 1⟩`, the five elements
`1 + ȳ`, `1 + x̄`, `1 + x̄^2`, `1 + x̄ȳ`, and `1 + x̄^2 ȳ` are units generating `Rˣ`. -/
theorem exampleNonReduced_unitGroup_generators :
    let R := MvPolynomial (Fin 2) ℤ ⧸ exampleNonReducedIdeal
    ∃ g : Fin 5 → Rˣ,
      (g 0 : R) = 1 + Ideal.Quotient.mk exampleNonReducedIdeal (X 1) ∧
      (g 1 : R) = 1 + Ideal.Quotient.mk exampleNonReducedIdeal (X 0) ∧
      (g 2 : R) = 1 + Ideal.Quotient.mk exampleNonReducedIdeal (X 0 ^ 2) ∧
      (g 3 : R) = 1 + Ideal.Quotient.mk exampleNonReducedIdeal (X 0 * X 1) ∧
      (g 4 : R) = 1 + Ideal.Quotient.mk exampleNonReducedIdeal (X 0 ^ 2 * X 1) ∧
      Subgroup.closure (Set.range g) = ⊤ := by
  intro R
  let mk := Ideal.Quotient.mk exampleNonReducedIdeal
  have hx3 : (mk (X 0)) ^ 3 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  have hy2 : mk (X 1) ^ 2 + mk (X 1) + 1 = 0 := by
    rw [← map_one mk, ← map_pow, ← map_add, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have h1y_inv : (1 + mk (X 1)) * (-mk (X 1)) = 1 := by linear_combination -hy2
  let g0 : Rˣ := ⟨1 + mk (X 1), -mk (X 1), h1y_inv, (mul_comm _ _).trans h1y_inv⟩
  have hnil1 : IsNilpotent (mk (X 0)) := ⟨3, hx3⟩
  have hnil2 : IsNilpotent (mk (X 0 ^ 2)) := ⟨2, by
    rw [← map_pow, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, map_mul, map_pow, hx3, zero_mul]⟩
  have hnil3 : IsNilpotent (mk (X 0 * X 1)) := ⟨3, by rw [map_mul, mul_pow, hx3, zero_mul]⟩
  have hnil4 : IsNilpotent (mk (X 0 ^ 2 * X 1)) := ⟨2, by
    rw [map_mul, mul_pow, ← map_pow, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, map_mul,
      map_pow, hx3, zero_mul, zero_mul]⟩
  let g1 : Rˣ := oneAddNilpotentUnit _ hnil1; let g2 : Rˣ := oneAddNilpotentUnit _ hnil2
  let g3 : Rˣ := oneAddNilpotentUnit _ hnil3; let g4 : Rˣ := oneAddNilpotentUnit _ hnil4
  let g : Fin 5 → Rˣ := ![g0, g1, g2, g3, g4]
  refine ⟨g, rfl, oneAddNilpotentUnit_coe _ hnil1, oneAddNilpotentUnit_coe _ hnil2,
    oneAddNilpotentUnit_coe _ hnil3, oneAddNilpotentUnit_coe _ hnil4, ?_⟩
  let 𝒢 : Set R := {1, mk (X 1), mk (X 0), mk (X 0 * X 1), mk (X 0 ^ 2), mk (X 0 ^ 2 * X 1)}
  have h𝒢 : Submodule.span ℤ 𝒢 = ⊤ := by
    rw [eq_top_iff]; intro q _; rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    obtain ⟨a0, a1, a2, a3, a4, a5, hsub⟩ := nonReduced_basis_decomp f
    have hmk : mk f = a0 • (1 : R) + a1 • mk (X 1) + a2 • mk (X 0) +
        a3 • mk (X 0 * X 1) + a4 • mk (X 0 ^ 2) + a5 • mk (X 0 ^ 2 * X 1) := by
      rw [← sub_eq_zero]
      simpa [mk, map_sub, map_add, map_mul, zsmul_eq_mul] using
        Ideal.Quotient.eq_zero_iff_mem.mpr hsub
    rw [hmk]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [𝒢]))
  have hF : Ideal.span ({mk (X 0)} : Set R) = nilradical R := exampleNonReduced_nilradical.1.symm
  have hpow3 : nilradical R ^ 3 = ⊥ := exampleNonReduced_nilradical.2.1
  have honeAdd : oneAddIdealSubgroup (nilradical R) le_rfl ≤ Subgroup.closure (Set.range g) := by
    rw [← one_add_nilradical_generated_by_additive_gens_and_ideal_gens (by omega : 1 ≤ 3)
      hpow3 h𝒢 hF, Subgroup.closure_le]
    intro w hw; rw [mem_oneAddPowerGenerators_iff] at hw
    rcases hw with ⟨r, hr1, hr3, b, hb, a, ha, hweq⟩
    have ha_eq : ∀ j : Fin r, a j = mk (X 0) := fun j ↦ Set.mem_singleton_iff.mp (ha j)
    have hprod_eq : (∏ j : Fin r, a j) = mk (X 0) ^ r := by simp [ha_eq]
    rw [hprod_eq] at hweq
    have hmk_eq : ∀ (p : P2), (w : R) = 1 + mk p →
        (∃ i : Fin 5, (g i : R) = 1 + mk p) ∨ mk p = 0 →
        w ∈ Subgroup.closure (Set.range g) := fun p hwp hcase ↦ by
      rcases hcase with ⟨i, hi⟩ | hp0
      · have : w = g i := Units.ext (hwp.trans hi.symm)
        rw [this]; exact Subgroup.subset_closure ⟨i, rfl⟩
      · have : w = 1 := Units.ext (by rw [hwp, hp0, add_zero]; rfl)
        rw [this]; exact Subgroup.one_mem _
    have hx4 : mk (X 0) ^ 4 = 0 := by rw [pow_succ, hx3, zero_mul]
    simp only [𝒢, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    interval_cases r
    · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmk_eq (X 0) (by simpa using hweq) (Or.inl ⟨1, oneAddNilpotentUnit_coe _ hnil1⟩)
      · exact hmk_eq (X 0 * X 1) (by simpa [map_mul, mul_comm] using hweq)
          (Or.inl ⟨3, oneAddNilpotentUnit_coe _ hnil3⟩)
      · exact hmk_eq (X 0 ^ 2) (by simpa [map_pow, sq] using hweq)
          (Or.inl ⟨2, oneAddNilpotentUnit_coe _ hnil2⟩)
      · exact hmk_eq (X 0 ^ 2 * X 1) (by rw [hweq, pow_one, map_mul, map_mul, map_pow]; ring)
          (Or.inl ⟨4, oneAddNilpotentUnit_coe _ hnil4⟩)
      · exact hmk_eq (X 0 ^ 3) (by rw [hweq, pow_one, map_pow, map_pow]; ring)
          (Or.inr (by rw [map_pow]; exact hx3))
      · exact hmk_eq (X 0 ^ 3 * X 1) (by
          rw [hweq, pow_one, map_mul, map_mul, map_pow, map_pow]; ring)
          (Or.inr (by rw [map_mul, map_pow, hx3, zero_mul]))
    · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmk_eq (X 0 ^ 2) (by simpa [map_pow] using hweq)
          (Or.inl ⟨2, oneAddNilpotentUnit_coe _ hnil2⟩)
      · exact hmk_eq (X 0 ^ 2 * X 1) (by rw [hweq, map_mul, map_pow, mul_comm])
          (Or.inl ⟨4, oneAddNilpotentUnit_coe _ hnil4⟩)
      · exact hmk_eq (X 0 ^ 3) (by rw [hweq, map_pow]; ring)
          (Or.inr (by rw [map_pow]; exact hx3))
      · exact hmk_eq (X 0 ^ 3 * X 1) (by rw [hweq, map_mul, map_mul, map_pow]; ring)
          (Or.inr (by rw [map_mul, map_pow, hx3, zero_mul]))
      · exact hmk_eq (X 0 ^ 4) (by rw [hweq, map_pow, map_pow]; ring)
          (Or.inr (by rw [map_pow]; exact hx4))
      · exact hmk_eq (X 0 ^ 4 * X 1) (by rw [hweq, map_mul, map_mul, map_pow, map_pow]; ring)
          (Or.inr (by rw [map_mul, map_pow, hx4, zero_mul]))
  rw [eq_top_iff]; intro u _
  obtain ⟨k, hk⟩ := eisensteinInt_unit_mem_powers (Units.map nonReducedModXHom.toMonoidHom u)
  let v : Rˣ := u * (g0 ^ (k.1 : ℤ))⁻¹
  have hg0_img : nonReducedModXHom g0.1 = ⟨1, 1⟩ := by
    change nonReducedModXHom (1 + Ideal.Quotient.mk exampleNonReducedIdeal (X 1)) = ⟨1, 1⟩
    rw [map_add, map_one, show nonReducedModXHom (Ideal.Quotient.mk exampleNonReducedIdeal (X 1)) =
      nonReducedToEisenstein (X 1) from rfl, nonReducedToEisenstein_X1,
      EisensteinInt.add_eq, EisensteinInt.one_eq]; decide
  have hv_mod : nonReducedModXHom v.1 = 1 := by
    have hk' : nonReducedModXHom u.1 = (⟨1, 1⟩ : EisensteinInt) ^ k.1 := hk
    have hinv : nonReducedModXHom ((g0 ^ (k.1 : ℤ))⁻¹ : Rˣ).1 *
        nonReducedModXHom (g0 ^ (k.1 : ℤ) : Rˣ).1 = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have hgk : nonReducedModXHom (g0 ^ (k.1 : ℤ) : Rˣ).1 = (⟨1, 1⟩ : EisensteinInt) ^ k.1 := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, hg0_img]
    change nonReducedModXHom (u.1 * ((g0 ^ (k.1 : ℤ))⁻¹ : Rˣ).1) = 1
    rw [map_mul, hk', ← hgk, mul_comm, hinv]
  have hv_oneAdd : v ∈ oneAddIdealSubgroup (nilradical R) le_rfl := by
    rw [mem_oneAddIdealSubgroup_iff, exampleNonReduced_nilradical.1, ← nonReducedModXHom_ker,
      RingHom.mem_ker, map_sub, hv_mod, map_one, sub_self]
  have hu_eq : u = v * g0 ^ (k.1 : ℤ) := by simp [v]
  rw [hu_eq]
  have hg0_mem : g0 ∈ Subgroup.closure (Set.range g) := Subgroup.subset_closure ⟨0, rfl⟩
  exact Subgroup.mul_mem _ (honeAdd hv_oneAdd) (Subgroup.zpow_mem _ hg0_mem _)

end ExampleNonReduced

/-! ### Non-vacuity witness for `ExplicitFiniteZAlgebra` (`remark:input`) -/

section ExplicitPresentationWitness

attribute [local instance] instCommRingHenselRing

private lemma henselEquiv_gens (k : Fin (3 + 1)) :
    exampleHenselEquiv
      (![1, Ideal.Quotient.mk exampleHenselIdeal (X 0),
        Ideal.Quotient.mk exampleHenselIdeal (X 1),
        Ideal.Quotient.mk exampleHenselIdeal (X 0 * X 1)] k) =
      (![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] : Fin (3 + 1) → HenselRing) k := by
  fin_cases k
  · exact (map_one exampleHenselEquiv).trans HenselRing.one_eq
  · exact (exampleHenselEquiv_mk _).trans henselRingEval_X0
  · exact (exampleHenselEquiv_mk _).trans henselRingEval_X1
  · change exampleHenselEquiv (Ideal.Quotient.mk exampleHenselIdeal (X 0 * X 1)) = ⟨0, 0, 0, 1⟩
    rw [exampleHenselEquiv_mk, map_mul, henselRingEval_X0, henselRingEval_X1, HenselRing.mul_eq]
    decide

private lemma HenselRing.zsmul_eq (a : ℤ) (r : HenselRing) :
    a • r = ⟨(a : ZMod 8) * r.c0, (a : ZMod 8) * r.c1,
      (a : ZMod 8) * r.c2, (a : ZMod 8) * r.c3⟩ :=
  HenselRing.ext (zsmul_eq_mul _ _) (zsmul_eq_mul _ _) (zsmul_eq_mul _ _) (zsmul_eq_mul _ _)

/-- Concrete non-degenerate `ExplicitFiniteZAlgebra` presentation of
`R = ℤ[x, y] / ⟨x^2 + x + 1, y^2 + y + 1, 8⟩` (`n = 3`, `m = 4`), with additive generators
`1, x̄, ȳ, x̄ȳ` and syzygy matrix `8 • I₄`. -/
noncomputable def eisensteinMod8Presentation :
    ExplicitFiniteZAlgebra (MvPolynomial (Fin 2) ℤ ⧸ exampleHenselIdeal) 3 4 where
  gens := ![1, Ideal.Quotient.mk exampleHenselIdeal (X 0),
    Ideal.Quotient.mk exampleHenselIdeal (X 1),
    Ideal.Quotient.mk exampleHenselIdeal (X 0 * X 1)]
  gens_zero := rfl
  span_gens := by
    rw [eq_top_iff]; intro q _; rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    obtain ⟨a0, a1, a2, a3, hsub⟩ := hensel_basis_decomp f
    have hmk : Ideal.Quotient.mk exampleHenselIdeal f =
        a0 • (1 : P2 ⧸ exampleHenselIdeal) +
        a1 • Ideal.Quotient.mk exampleHenselIdeal (X 0) +
        a2 • Ideal.Quotient.mk exampleHenselIdeal (X 1) +
        a3 • Ideal.Quotient.mk exampleHenselIdeal (X 0 * X 1) := by
      rw [← sub_eq_zero]
      simpa [map_sub, map_add, map_mul, zsmul_eq_mul] using
        Ideal.Quotient.eq_zero_iff_mem.mpr hsub
    rw [hmk]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  syzMatrix := fun l k : Fin 4 ↦ if l = k then (8 : ℤ) else 0
  syz_mem := fun l ↦ by
    have h8 : ((8 : ℤ) : P2 ⧸ exampleHenselIdeal) = 0 := by
      change Ideal.Quotient.mk exampleHenselIdeal (C 8) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
    have h8x : ∀ x : P2 ⧸ exampleHenselIdeal, (8 : ℤ) • x = 0 := fun x ↦ by
      rw [zsmul_eq_mul, h8, zero_mul]
    rw [Finset.sum_eq_single l]
    · simp [h8x]
    · intro k _ hkl; simp [Ne.symm hkl]
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  syz_complete := fun v hv ↦ by
    have hev := congrArg exampleHenselEquiv hv
    rw [map_sum, map_zero, Fin.sum_univ_four] at hev
    simp only [map_zsmul, henselEquiv_gens, HenselRing.zsmul_eq,
      HenselRing.add_eq, HenselRing.zero_eq] at hev
    change (⟨(v 0 : ZMod 8) * 1 + (v 1 : ZMod 8) * 0 + (v 2 : ZMod 8) * 0 + (v 3 : ZMod 8) * 0,
      (v 0 : ZMod 8) * 0 + (v 1 : ZMod 8) * 1 + (v 2 : ZMod 8) * 0 + (v 3 : ZMod 8) * 0,
      (v 0 : ZMod 8) * 0 + (v 1 : ZMod 8) * 0 + (v 2 : ZMod 8) * 1 + (v 3 : ZMod 8) * 0,
      (v 0 : ZMod 8) * 0 + (v 1 : ZMod 8) * 0 + (v 2 : ZMod 8) * 0 + (v 3 : ZMod 8) * 1⟩ :
      HenselRing) = ⟨0, 0, 0, 0⟩ at hev
    have h0 : ((8 : ℕ) : ℤ) ∣ v 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0) 8).mp
      (by simpa using congrArg HenselRing.c0 hev)
    have h1 : ((8 : ℕ) : ℤ) ∣ v 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 1) 8).mp
      (by simpa using congrArg HenselRing.c1 hev)
    have h2 : ((8 : ℕ) : ℤ) ∣ v 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 2) 8).mp
      (by simpa using congrArg HenselRing.c2 hev)
    have h3 : ((8 : ℕ) : ℤ) ∣ v 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 3) 8).mp
      (by simpa using congrArg HenselRing.c3 hev)
    rcases h0 with ⟨w0, hw0⟩; rcases h1 with ⟨w1, hw1⟩
    rcases h2 with ⟨w2, hw2⟩; rcases h3 with ⟨w3, hw3⟩
    refine ⟨![w0, w1, w2, w3], fun k ↦ ?_⟩
    rw [Finset.sum_eq_single k]
    · fin_cases k <;> simp [hw0, hw1, hw2, hw3, mul_comm]
    · intro l _ hlk; simp [hlk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  structConst := fun i j k ↦
    let table : Fin 4 → Fin 4 → Fin 4 → ℤ :=
      ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
        ![![0, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, -1]],
        ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, -1, 0], ![0, -1, 0, -1]],
        ![![0, 0, 0, 1], ![0, 0, -1, -1], ![0, -1, 0, -1], ![1, 1, 1, 1]]]
    table i j k
  mul_gens := fun i j ↦ by
    apply exampleHenselEquiv.injective
    rw [map_mul, map_sum, Fin.sum_univ_four]
    simp only [map_zsmul, henselEquiv_gens, HenselRing.zsmul_eq, HenselRing.add_eq,
      HenselRing.mul_eq]
    fin_cases i <;> fin_cases j <;> decide

/-- Non-vacuity verification of `ExplicitFiniteZAlgebra.quotientEquiv` on
`eisensteinMod8Presentation`: the presentation isomorphism maps `X 0 ↦ x̄`, `X 1 ↦ ȳ`,
and `X 2 ↦ x̄ȳ` in `ℤ[x, y] / ⟨x^2 + x + 1, y^2 + y + 1, 8⟩`. -/
theorem eisensteinMod8Presentation_quotientEquiv :
    eisensteinMod8Presentation.quotientEquiv
        (Ideal.Quotient.mk eisensteinMod8Presentation.presentationIdeal (X 0)) =
        Ideal.Quotient.mk exampleHenselIdeal (X 0) ∧
      eisensteinMod8Presentation.quotientEquiv
        (Ideal.Quotient.mk eisensteinMod8Presentation.presentationIdeal (X 1)) =
        Ideal.Quotient.mk exampleHenselIdeal (X 1) ∧
      eisensteinMod8Presentation.quotientEquiv
        (Ideal.Quotient.mk eisensteinMod8Presentation.presentationIdeal (X 2)) =
        Ideal.Quotient.mk exampleHenselIdeal (X 0 * X 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [ExplicitFiniteZAlgebra.quotientEquiv_mk, ExplicitFiniteZAlgebra.evalHom_X]; rfl)

end ExplicitPresentationWitness

end Papers.arxiv_2405_07002
