module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma, Dhiren Kumar Basnet,
   "Construction of Permutation Polynomials over Finite Fields with the help of SCR
   polynomials", arXiv:2404.00927, https://arxiv.org/abs/2404.00927. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00927.Preliminaries
public import Mathlib.FieldTheory.Finite.Trace

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Self-Conjugate Reciprocal Polynomials and Quadratic Root Criteria in Even Characteristic

This module formalizes self-conjugate reciprocal (SCR) polynomials over quadratic extensions
`E / F` of finite fields, the Artin-Schreier trace criterion in characteristic `2`, and the
root criterion in `mu F E` for even-characteristic quadratic SCR polynomials.

## Main declarations

- `Papers.«arxiv-2404.00927».IsSCR`: self-conjugate reciprocal polynomials over `E` (`\label{2.3}`).
- `Papers.«arxiv-2404.00927».IsSCR.beta_mem_mu`: the SCR scaling constant lies in `mu F E`.
- `Papers.«arxiv-2404.00927».IsSCR.eval_inv`: evaluation identity `x ^ n * C^{(q)}(x⁻¹) = β * C(x)`.
- `Papers.«arxiv-2404.00927».exists_sq_add_self_eq_iff`: Artin-Schreier solvability criterion
  `∃ x, x ^ 2 + x = v ↔ Algebra.trace (ZMod 2) K v = 0` (`\label{2.6}`).
- `Papers.«arxiv-2404.00927».has_root_mu_quad_even_iff`: root criterion in `mu F E` for
  `α * x ^ 2 + β * x + α ^ q` in characteristic `2` (`\label{2.4}`).

## Source correspondence

- `main.tex` (`arXiv:2404.00927v1`), Section 2:
  `\label{2.3}`, `\label{2.4}`, and `\label{2.6}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00927

open Polynomial Finset

section SCRAndEvenQuad

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- A nonzero polynomial `C : E[X]` of degree `n = C.natDegree` is self-conjugate reciprocal
(SCR) if `∑ i ∈ range (n + 1), (C.coeff i) ^ q • X ^ (n - i) = C β * C` for some `β : E`,
equivalently `x ^ n * C^{(q)}(1 / x) = β * C(x)`. -/
def IsSCR (C : E[X]) : Prop :=
  C ≠ 0 ∧ ∃ β : E,
    ∑ i ∈ Finset.range (C.natDegree + 1), (C.coeff i) ^ qCard F • X ^ (C.natDegree - i) =
      Polynomial.C β * C

/-- The reciprocal-conjugate scaling constant `β` of an SCR polynomial belongs to `mu F E`. -/
theorem IsSCR.beta_mem_mu [Finite E] (hdeg : Module.finrank F E = 2) {C : E[X]}
    (hC : C ≠ 0) {β : E}
    (hrel : ∑ i ∈ Finset.range (C.natDegree + 1),
      (C.coeff i) ^ qCard F • X ^ (C.natDegree - i) = Polynomial.C β * C) :
    β ∈ mu F E := by
  let n := C.natDegree
  have hcoeff' : ∀ i ≤ n, (C.coeff i) ^ qCard F = β * C.coeff (n - i) := by
    intro i hi
    have h := congr_arg (Polynomial.lcoeff E (n - i)) hrel
    simp only [map_sum, map_smul, lcoeff_apply, smul_eq_mul, coeff_C_mul] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [n, coeff_X_pow] using h
    · intro j hj hji
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : n - i ≠ n - j := by omega
      simp [n, coeff_X_pow, hne]
    · intro hi_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi_not
  have hlead : C.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hC
  have h0 : (C.coeff 0) ^ qCard F = β * C.coeff n := by
    simpa [n] using hcoeff' 0 (Nat.zero_le n)
  have hn : (C.coeff n) ^ qCard F = β * C.coeff 0 := by
    simpa [n] using hcoeff' n le_rfl
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    rw [hβ0, zero_mul] at hn
    exact pow_ne_zero _ hlead hn
  have hqq : ((C.coeff n) ^ qCard F) ^ qCard F = C.coeff n := by
    simpa [frobq_apply] using frobq_frobq F E hdeg (C.coeff n)
  have hmain : β ^ (qCard F + 1) * C.coeff n = 1 * C.coeff n := by
    calc β ^ (qCard F + 1) * C.coeff n
        = β * (β ^ qCard F * C.coeff n) := by rw [pow_succ']; ring
      _ = β * (β ^ qCard F * (C.coeff 0 ^ qCard F / β)) := by
        rw [h0, mul_div_cancel_left₀ _ hβ_ne]
      _ = (β * C.coeff 0) ^ qCard F := by
        rw [mul_pow]
        field_simp [hβ_ne]
      _ = ((C.coeff n) ^ qCard F) ^ qCard F := by rw [← hn]
      _ = C.coeff n := hqq
      _ = 1 * C.coeff n := (one_mul _).symm
  rw [mem_mu_iff]
  exact mul_right_cancel₀ hlead hmain

/-- Evaluation identity for an SCR polynomial at `x ≠ 0`:
`x ^ C.natDegree * (C.map (frobq F E)).eval x⁻¹ = β * C.eval x`. -/
theorem IsSCR.eval_inv {C : E[X]} {β : E}
    (hrel : ∑ i ∈ Finset.range (C.natDegree + 1),
      (C.coeff i) ^ qCard F • X ^ (C.natDegree - i) = Polynomial.C β * C)
    {x : E} (hx : x ≠ 0) :
    x ^ C.natDegree * (C.map (frobq F E)).eval x⁻¹ = β * C.eval x := by
  have heval := congr_arg (Polynomial.evalRingHom x) hrel
  simp only [map_sum, coe_evalRingHom, eval_C_mul] at heval
  have hdeg_le : (C.map (frobq F E)).natDegree < C.natDegree + 1 :=
    (natDegree_map_le).trans_lt (Nat.lt_succ_self _)
  rw [eval_eq_sum_range' hdeg_le, Finset.mul_sum, ← heval]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ C.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [coeff_map, eval_smul, eval_X_pow, smul_eq_mul, frobq_apply, inv_pow]
  rw [← mul_assoc, mul_comm (x ^ C.natDegree), mul_assoc, ← pow_sub₀ _ hx hi_le]

/-- Artin-Schreier solvability criterion in characteristic `2`: for `v` in a finite field `K`
of characteristic `2`, `x ^ 2 + x = v` has a solution in `K` if and only if
`Algebra.trace (ZMod 2) K v = 0`. -/
theorem exists_sq_add_self_eq_iff (K : Type*) [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] (v : K) :
    (∃ x : K, x ^ 2 + x = v) ↔ Algebra.trace (ZMod 2) K v = 0 := by
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  let φ : K →ₗ[ZMod 2] K :=
    { toFun := fun x ↦ x ^ 2 + x
      map_add' := fun x y ↦ by
        rw [add_pow_char]
        ring
      map_smul' := fun c x ↦ by
        fin_cases c
        · change ((0 : ZMod 2) • x) ^ 2 + (0 : ZMod 2) • x =
            (RingHom.id (ZMod 2)) 0 • (x ^ 2 + x)
          simp
        · change ((1 : ZMod 2) • x) ^ 2 + (1 : ZMod 2) • x =
            (RingHom.id (ZMod 2)) 1 • (x ^ 2 + x)
          simp }
  have hker_eq : LinearMap.ker φ = Submodule.span (ZMod 2) {(1 : K)} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hx
      have hfac : x * (x + 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hfac with rfl | hx1
      · exact ⟨0, by simp⟩
      · refine ⟨1, ?_⟩
        simp only [one_smul]
        calc (1 : K) = (x + 1) - x + 2 := by rw [h2K]; ring
          _ = 0 - x + 2 := by rw [hx1]
          _ = x + (1 - x) * 2 := by ring
          _ = x := by rw [h2K]; ring
    · rintro ⟨c, rfl⟩
      fin_cases c
      · change ((0 : ZMod 2) • (1 : K)) ^ 2 + (0 : ZMod 2) • (1 : K) = 0
        simp
      · change ((1 : ZMod 2) • (1 : K)) ^ 2 + (1 : ZMod 2) • (1 : K) = 0
        simp only [one_smul, one_pow]
        calc (1 : K) + 1 = 2 := by ring
          _ = 0 := h2K
  have hfinrank_ker : Module.finrank (ZMod 2) (LinearMap.ker φ) = 1 := by
    rw [hker_eq]
    exact finrank_span_singleton one_ne_zero
  let tr : K →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) K
  have htr_surj : Function.Surjective tr := by
    have hex : ∃ b : K, tr b ≠ 0 := by
      by_contra! hall
      apply one_ne_zero (α := K)
      refine (traceForm_nondegenerate (ZMod 2) K).1 1 fun y ↦ ?_
      simp only [Algebra.traceForm_apply, one_mul]
      exact hall y
    obtain ⟨b, hb⟩ := hex
    intro c
    fin_cases c
    · exact ⟨0, map_zero tr⟩
    · refine ⟨b, ?_⟩
      generalize tr b = y at hb ⊢
      fin_cases y
      · exact absurd rfl hb
      · rfl
  have hfinrank_ker_tr :
      Module.finrank (ZMod 2) (LinearMap.ker tr) + 1 = Module.finrank (ZMod 2) K := by
    have h := LinearMap.finrank_range_add_finrank_ker tr
    rw [LinearMap.range_eq_top.mpr htr_surj, finrank_top, Module.finrank_self] at h
    omega
  have hle : LinearMap.range φ ≤ LinearMap.ker tr := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change tr (x ^ 2 + x) = 0
    rw [map_add]
    have htr_sq : tr (x ^ 2) = tr x := by
      apply (algebraMap (ZMod 2) K).injective
      simp only [tr, FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod]
      have hpos : 0 < Module.finrank (ZMod 2) K :=
        Module.finrank_pos (R := ZMod 2) (M := K)
      have hcard : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card]
      have htop : (x ^ 2) ^ (2 ^ (Module.finrank (ZMod 2) K - 1)) = x := by
        have hidx : Module.finrank (ZMod 2) K - 1 + 1 = Module.finrank (ZMod 2) K := by omega
        rw [← pow_mul, ← pow_succ', hidx, ← hcard]
        exact FiniteField.pow_card x
      rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, hm⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [hm, Nat.succ_sub_one, pow_zero, pow_one] at htop
        simpa [hm] using htop
      · rcases Nat.exists_eq_succ_of_ne_zero hm_pos.ne' with ⟨k, rfl⟩
        have h0 : (x ^ 2) ^ (2 ^ 0) = x ^ (2 ^ 1) := by ring
        have hmid : ∀ i ∈ Finset.range k,
            (x ^ 2) ^ (2 ^ (i + 1)) = x ^ (2 ^ (i + 1 + 1)) := by
          intro i _
          rw [← pow_mul, ← pow_succ']
        rw [hm, Nat.succ_sub_one] at htop
        rw [hm, Finset.sum_range_succ, Finset.sum_range_succ',
          h0, htop, Finset.sum_congr rfl hmid,
          Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [pow_zero, pow_one]
        ring
    rw [htr_sq]
    have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
    calc tr x + tr x = 2 * tr x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hrange_eq : LinearMap.range φ = LinearMap.ker tr := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfinrank_ker] at h
    omega
  change v ∈ LinearMap.range φ ↔ v ∈ LinearMap.ker tr
  rw [hrange_eq]

/-- In characteristic `2`, for `α : E` and `b : F` with `b ≠ 0`, the quadratic
`α * x ^ 2 + algebraMap F E b * x + frobq F E α` has a root in `mu F E` if and only if
`Algebra.trace (ZMod 2) F (Algebra.norm F α / b ^ 2) = 1`. -/
theorem has_root_mu_quad_even_iff [Finite E] (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F = 2) [Algebra (ZMod 2) F] (α : E) {b : F} (hb : b ≠ 0) :
    (∃ x ∈ mu F E, α * x ^ 2 + algebraMap F E b * x + frobq F E α = 0) ↔
      Algebra.trace (ZMod 2) F (Algebra.norm F α / b ^ 2) = 1 := by
  have : Fintype E := Fintype.ofFinite E
  have : Module.Finite F E := Module.Finite.of_finite
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F 2 := hchar ▸ ringChar.charP F
  have : CharP E 2 := charP_of_injective_algebraMap' F 2
  have : Algebra (ZMod 2) E := ZMod.algebra E 2
  have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have h2F : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have hnorm : algebraMap F E (Algebra.norm F α) = α ^ (qCard F + 1) := by
    rw [FiniteField.algebraMap_norm_eq_pow_sum, hdeg]
    simp [Finset.sum_range_succ, pow_add, pow_one, mul_comm]
  let β : E := algebraMap F E b
  have hβ0 : β ≠ 0 := by
    dsimp only [β]
    intro h0
    exact hb ((algebraMap F E).injective (by simpa using h0))
  have hfrobβ : frobq F E β = β := frobq_algebraMap F E b
  rcases eq_or_ne α 0 with rfl | hα0
  · simp only [zero_mul, zero_add, map_zero, add_zero]
    constructor
    · rintro ⟨x, hx, hbx⟩
      have hx0 : x = 0 := by
        rcases mul_eq_zero.mp hbx with hb0 | hx0
        · exact absurd hb0 hβ0
        · exact hx0
      exact absurd hx0 (ne_zero_of_mem_mu F E hx)
    · intro h1
      rw [Algebra.norm_zero, zero_div, map_zero] at h1
      exact absurd h1 zero_ne_one
  · let u : F := Algebra.norm F α / b ^ 2
    have huE : algebraMap F E u = α ^ (qCard F + 1) / β ^ 2 := by
      simp only [u, β, map_div₀, map_pow, hnorm]
    constructor
    · rintro ⟨x, hx, hroot⟩
      have hx0 : x ≠ 0 := ne_zero_of_mem_mu F E hx
      let z : E := α * x / β
      have hzq : frobq F E z = frobq F E α * x⁻¹ / β := by
        simp only [z, map_div₀, map_mul, hfrobβ, inv_eq_frobq_of_mem_mu F E hx]
      have hz_sum : z + frobq F E z = 1 := by
        rw [hzq]
        apply mul_right_cancel₀ (mul_ne_zero hβ0 hx0)
        calc (α * x / β + frobq F E α * x⁻¹ / β) * (β * x)
            = α * x ^ 2 + frobq F E α := by
              field_simp [hβ0, hx0]
          _ = (α * x ^ 2 + β * x + frobq F E α) - β * x := by ring
          _ = 0 - β * x := by rw [hroot]
          _ = 1 * (β * x) - (β * x) * 2 := by ring
          _ = 1 * (β * x) := by rw [h2E]; ring
      have hz_prod : z * frobq F E z = algebraMap F E u := by
        rw [hzq, huE]
        have hxq : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
        calc (α * x / β) * (frobq F E α * x⁻¹ / β)
            = (α * frobq F E α) * (x * x⁻¹) / β ^ 2 := by ring
          _ = α ^ (qCard F + 1) / β ^ 2 := by
              rw [hxq, mul_one, frobq_apply, pow_succ']
              ring
      have htr_ne0 : Algebra.trace (ZMod 2) F u ≠ 0 := by
        intro htr0
        obtain ⟨w, hw⟩ := (exists_sq_add_self_eq_iff F u).mpr htr0
        let wE : E := algebraMap F E w
        have hwE : wE ^ 2 + wE = algebraMap F E u := by
          simp only [wE, ← map_pow, ← map_add, hw]
        have hz_quad : z ^ 2 + z = algebraMap F E u := by
          calc z ^ 2 + z = z * (z + 1) := by ring
            _ = z * (z + (z + frobq F E z)) := by rw [hz_sum]
            _ = z * frobq F E z + z ^ 2 * 2 := by ring
            _ = algebraMap F E u := by rw [hz_prod, h2E]; ring
        have hdiff : (z + wE) ^ 2 + (z + wE) = 0 := by
          rw [add_pow_char]
          calc z ^ 2 + wE ^ 2 + (z + wE) = (z ^ 2 + z) + (wE ^ 2 + wE) := by ring
            _ = algebraMap F E u + algebraMap F E u := by rw [hz_quad, hwE]
            _ = algebraMap F E u * 2 := by ring
            _ = 0 := by rw [h2E, mul_zero]
        have hmem_F : z ∈ Set.range (algebraMap F E) := by
          have hfac : (z + wE) * (z + wE + 1) = 0 := by linear_combination hdiff
          rcases mul_eq_zero.mp hfac with h0 | h1
          · refine ⟨w, ?_⟩
            change wE = z
            calc wE = (z + wE) - z := by ring
              _ = 0 - z := by rw [h0]
              _ = z - z * 2 := by ring
              _ = z := by rw [h2E]; ring
          · refine ⟨w + 1, ?_⟩
            rw [map_add, map_one]
            change wE + 1 = z
            calc wE + 1 = (z + wE + 1) - z := by ring
              _ = 0 - z := by rw [h1]
              _ = z - z * 2 := by ring
              _ = z := by rw [h2E]; ring
        have hzq_eq : frobq F E z = z := (frobq_eq_self_iff F E z).mpr hmem_F
        rw [hzq_eq] at hz_sum
        have h10 : (1 : E) = 0 := by
          calc (1 : E) = z + z := hz_sum.symm
            _ = z * 2 := by ring
            _ = 0 := by rw [h2E, mul_zero]
        exact one_ne_zero h10
      generalize Algebra.trace (ZMod 2) F u = t at htr_ne0 ⊢
      fin_cases t
      · exact absurd rfl htr_ne0
      · rfl
    · intro htr1
      have htrE : Algebra.trace (ZMod 2) E (algebraMap F E u) = 0 := by
        have htower : IsScalarTower (ZMod 2) F E :=
          IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
        rw [← Algebra.trace_trace (R := ZMod 2) (S := F) (T := E), Algebra.trace_algebraMap,
          hdeg, nsmul_eq_mul, h2F, zero_mul, map_zero]
      obtain ⟨z, hz⟩ := (exists_sq_add_self_eq_iff E (algebraMap F E u)).mpr htrE
      have hz_not_F : z ∉ Set.range (algebraMap F E) := by
        rintro ⟨w, rfl⟩
        have hw : w ^ 2 + w = u :=
          (algebraMap F E).injective (by simpa [map_add, map_pow] using hz)
        have htr0 : Algebra.trace (ZMod 2) F u = 0 :=
          (exists_sq_add_self_eq_iff F u).mp ⟨w, hw⟩
        rw [htr0] at htr1
        exact zero_ne_one htr1
      have hzq_ne : frobq F E z ≠ z := by
        rwa [ne_eq, frobq_eq_self_iff F E z]
      have hzq_sol : (frobq F E z) ^ 2 + frobq F E z = algebraMap F E u := by
        rw [← map_pow, ← map_add, hz, frobq_algebraMap]
      have hzq_eq : frobq F E z = z + 1 := by
        have hfac : (frobq F E z + z) * (frobq F E z + z + 1) = 0 := by
          have hsq : (frobq F E z + z) ^ 2 + (frobq F E z + z) = 0 := by
            rw [add_pow_char]
            calc (frobq F E z) ^ 2 + z ^ 2 + (frobq F E z + z)
                = ((frobq F E z) ^ 2 + frobq F E z) + (z ^ 2 + z) := by ring
              _ = algebraMap F E u + algebraMap F E u := by rw [hzq_sol, hz]
              _ = algebraMap F E u * 2 := by ring
              _ = 0 := by rw [h2E, mul_zero]
          linear_combination hsq
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exfalso
          apply hzq_ne
          calc frobq F E z = (frobq F E z + z) - z := by ring
            _ = 0 - z := by rw [h0]
            _ = z - z * 2 := by ring
            _ = z := by rw [h2E]; ring
        · calc frobq F E z = (frobq F E z + z + 1) - (z + 1) := by ring
            _ = 0 - (z + 1) := by rw [h1]
            _ = (z + 1) - (z + 1) * 2 := by ring
            _ = z + 1 := by rw [h2E]; ring
      let x : E := β * z / α
      refine ⟨x, ?_, ?_⟩
      · rw [mem_mu_iff]
        have hz_prod : z * frobq F E z = algebraMap F E u := by
          rw [hzq_eq]
          linear_combination hz
        calc x ^ (qCard F + 1) = x * x ^ qCard F := pow_succ' _ _
          _ = x * frobq F E x := by rw [frobq_apply]
          _ = (β * z / α) * (β * frobq F E z / frobq F E α) := by
              simp only [x, map_div₀, map_mul, hfrobβ]
          _ = β ^ 2 * (z * frobq F E z) / (α * frobq F E α) := by ring
          _ = β ^ 2 * (algebraMap F E u) / α ^ (qCard F + 1) := by
              rw [hz_prod, frobq_apply, pow_succ']
              ring
          _ = 1 := by
              rw [huE]
              have hpow_ne : α ^ (qCard F + 1) ≠ 0 := pow_ne_zero _ hα0
              field_simp [hβ0, hpow_ne]
      · calc α * x ^ 2 + β * x + frobq F E α
            = (β ^ 2 / α) * (z ^ 2 + z) + frobq F E α := by
              simp only [x]
              field_simp [hα0]
          _ = (β ^ 2 / α) * (algebraMap F E u) + frobq F E α := by rw [hz]
          _ = frobq F E α * 2 := by
              rw [huE, frobq_apply, pow_succ']
              field_simp [hα0, hβ0]
              ring
          _ = 0 := by rw [h2E, mul_zero]

end SCRAndEvenQuad

end Papers.arxiv_2404_00927
