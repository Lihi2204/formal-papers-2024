module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2406_19026.Defs
public import Papers.arxiv_2406_19026.WeightDistribution

import all Papers.arxiv_2406_19026.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Papers.arxiv_2406_19026.SubspaceProduct

/-!
# Tower Trace-Duality and Lower-Bound Tightness for Completely Decomposable Codes

Formalization of tower trace-duality and lower-bound tightness in Subsection 4.2
(`mainnew2.tex` L1000–1019) of Paolo Santonastaso, *"Completely decomposable rank-metric codes"*
(`arXiv:2406.19026`):

1. **Tower trace-duality**: compatibility of `traceDualOne` with scalar restriction along an
   intermediate field `K : IntermediateField F E`, and explicit trace-dual of `K` via a primitive
   element `ξ` of `E / K`.
2. **Sharpness of the lower bound (`L1004–1019`, repaired `2 ≤ e`)**: explicit construction in
   `m = 2 * e` achieving `A_e(C) = (q^m - 1) * k`, plus a concrete non-vacuity witness over
   `GaloisField 3 4` / `ZMod 3`.

## Source correspondence

* `mainnew2.tex`:
  * Subsection 4.2 (L1004–1019): `lowerBoundTightness_codeWeightCount_min`,
    `exists_lowerBoundTightness_witness_galoisField_three_four`.

## Formalization Notes

* Lower-bound tightness (L1004–1015) requires `2 ≤ e` (`e = 1` gives
  `A_1 = (q^m - 1) (q^k - 1) / (q - 1)`, exceeding `(q^m - 1) k` for `k ≥ 2`).
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Polynomial Submodule TauCeti
open scoped IntermediateField

/-! ### 1. Tower Trace-Duality -/

section TowerTraceDual

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Tower compatibility of `traceDualOne`: for any intermediate field `K` of a finite extension
`E / F` with nonvanishing traces and any `K`-subspace `W ≤ E`,
`(W|_F)^{⊥*_{E/F}} = (W^{⊥*_{E/K}})|_F`. -/
theorem traceDualOne_restrictScalars [FiniteDimensional F E]
    (htrFE : Algebra.trace F E ≠ 0) (K : IntermediateField F E)
    (htrKE : Algebra.trace K E ≠ 0) (W : Submodule K E) :
    traceDualOne F (W.restrictScalars F) = (traceDualOne K W).restrictScalars F := by
  have _ : FiniteDimensional F K := FiniteDimensional.left F K E
  have _ : FiniteDimensional K E := FiniteDimensional.right F K E
  have hle : (traceDualOne K W).restrictScalars F ≤ traceDualOne F (W.restrictScalars F) := by
    intro b hb
    rw [Submodule.restrictScalars_mem, mem_traceDualOne_iff] at hb
    rw [mem_traceDualOne_iff]
    intro a ha
    rw [← Algebra.trace_trace (S := K) (a * b), hb a ha, map_zero]
  have hdim : Module.finrank F ↥((traceDualOne K W).restrictScalars F) =
      Module.finrank F (traceDualOne F (W.restrictScalars F)) := by
    have hcodFE := finrank_traceDualOne_add_finrank htrFE (W.restrictScalars F)
    have hcodKE := finrank_traceDualOne_add_finrank htrKE W
    have hmulW : Module.finrank F K * Module.finrank K W =
        Module.finrank F ↥(W.restrictScalars F) := by
      change Module.finrank F K * Module.finrank K W = Module.finrank F W
      exact Module.finrank_mul_finrank F K W
    have hmulD : Module.finrank F K * Module.finrank K (traceDualOne K W) =
        Module.finrank F ↥((traceDualOne K W).restrictScalars F) := by
      change Module.finrank F K * Module.finrank K (traceDualOne K W) =
        Module.finrank F (traceDualOne K W)
      exact Module.finrank_mul_finrank F K (traceDualOne K W)
    have hmulE := Module.finrank_mul_finrank F K E
    have hsum : Module.finrank F K *
          (Module.finrank K (traceDualOne K W) + Module.finrank K W) =
        Module.finrank F E := by
      rw [hcodKE, hmulE]
    rw [mul_add, hmulD, hmulW] at hsum
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- For any intermediate field `K` of a finite separable extension `E / F` with `[E : K] = r ≥ 1`
and `K⟮ξ⟯ = ⊤`, the `F`-trace-dual of `K` equals `δ⁻¹ ⟨1, ξ, ..., ξ^{r-2}⟩_K`, where
`δ = f'(ξ)` for `f = minpoly K ξ`. -/
theorem traceDualOne_intermediateField_eq [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (K : IntermediateField F E) {ξ : E} (hξ : K⟮ξ⟯ = ⊤) {r : ℕ} (hr : Module.finrank K E = r)
    (hr1 : 1 ≤ r) :
    traceDualOne F K.toSubmodule =
      (leftMulSubspace (aeval ξ (derivative (minpoly K ξ)))⁻¹
        (geomProgSubspace K ξ (r - 1))).restrictScalars F := by
  have _ : FiniteDimensional K E := FiniteDimensional.right F K E
  have _ : Algebra.IsSeparable K E := Algebra.isSeparable_tower_top_of_isSeparable F K E
  have htrFE : Algebra.trace F E ≠ 0 := trace_ne_zero_of_isSeparable
  have htrKE : Algebra.trace K E ≠ 0 := trace_ne_zero_of_isSeparable
  have hK_eq : K.toSubmodule = (geomProgSubspace K ξ 1).restrictScalars F := by
    ext x
    rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra,
      Submodule.restrictScalars_mem, geomProgSubspace_one, Submodule.mem_span_singleton]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, by simp [Algebra.smul_def]⟩
    · rintro ⟨c, rfl⟩
      simp [Algebra.smul_def]
  rw [hK_eq, traceDualOne_restrictScalars htrFE K htrKE (geomProgSubspace K ξ 1),
    traceDualOne_geomProgSubspace (F := K) (E := E) hξ (by omega), hr]

/-- The `F`-restriction of `leftMulSubspace (K := K) c W` coincides with
`leftMulSubspace (F := F) c (W.restrictScalars F)`. -/
theorem restrictScalars_leftMulSubspace (K : IntermediateField F E) (c : E)
    (W : Submodule K E) :
    (leftMulSubspace (F := K) c W).restrictScalars F =
      leftMulSubspace (F := F) c (W.restrictScalars F) := by
  ext x
  simp only [Submodule.restrictScalars_mem, mem_leftMulSubspace_iff]

end TowerTraceDual

/-! ### 2. Lower-Bound Tightness (`L1004–1019`, Repaired `2 ≤ e`) -/

section LowerBoundTightness

/-- In an extension `E / F` of degree `2 * e`, `ξ ^ (q ^ e + 1)` lies in the subfield
`frobeniusPow F E e` of degree `e`. -/
theorem pow_natCard_add_one_mem_frobeniusPow {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] {e : ℕ} (hm : Module.finrank F E = 2 * e) (ξ : E) :
    ξ ^ (Nat.card F ^ e + 1) ∈ IntermediateField.frobeniusPow F E e := by
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Nat.card F ^ (2 * e) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hm]
  rw [IntermediateField.mem_frobeniusPow, pow_add, pow_one, mul_pow,
    ← pow_mul, ← pow_add (Nat.card F) e e, show e + e = 2 * e by omega,
    ← hcard, FiniteField.pow_card, mul_comm]

private lemma add_pow_natCard_pow_mem_frobeniusPow {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] {e : ℕ} (hm : Module.finrank F E = 2 * e) (ξ : E) :
    ξ + ξ ^ Nat.card F ^ e ∈ IntermediateField.frobeniusPow F E e := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  let φ := FiniteField.frobeniusAlgHom F E ^ e
  have hφ : ∀ y : E, φ y = y ^ Nat.card F ^ e := fun y ↦ by
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card, pow_iterate]
  have hcard : Fintype.card E = Nat.card F ^ (2 * e) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hm]
  rw [IntermediateField.mem_frobeniusPow, ← hφ, map_add, hφ, hφ, ← pow_mul,
    ← pow_add (Nat.card F) e e, show e + e = 2 * e by omega, ← hcard, FiniteField.pow_card,
    add_comm]

private lemma frobenius_norm_pow_natCard {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] (x : K) :
    Algebra.norm F (x ^ Nat.card F) = Algebra.norm F x := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [map_pow, Nat.card_eq_fintype_card (α := F), FiniteField.pow_card]

private lemma frobenius_norm_pow_natCard_sub_one {F K : Type*} [Field F] [Finite F] [Field K]
    [Finite K] [Algebra F K] {x : K} (hx : x ≠ 0) :
    Algebra.norm F (x ^ (Nat.card F - 1)) = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hnx : Algebra.norm F x ≠ 0 := by
    intro h0
    exact hx (Algebra.norm_eq_zero_iff.mp h0)
  rw [map_pow, Nat.card_eq_fintype_card (α := F)]
  exact FiniteField.pow_card_sub_one_eq_one (Algebra.norm F x) hnx

private lemma linearIndependent_one_pair_of_notMem {K E : Type*} [Field K] [Field E] [Algebra K E]
    {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) :
    LinearIndependent K ![1, ξ] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : algebraMap K E (g 0) + algebraMap K E (g 1) * ξ = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply hξ
    refine ⟨-(g 0 / g 1), ?_⟩
    rw [map_neg, map_div₀]
    have hm1 : algebraMap K E (g 1) ≠ 0 := (map_ne_zero (algebraMap K E)).mpr h1
    rw [← neg_div, div_eq_iff hm1]
    linear_combination -h0
  have hg0 : g 0 = 0 := by
    rw [hg1, map_zero, zero_mul, add_zero] at h0
    exact (algebraMap K E).injective (h0.trans (map_zero _).symm)
  intro i
  fin_cases i <;> assumption

private lemma exists_decomp_finrank_two {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (hKE : Module.finrank K E = 2)
    {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) (z : E) :
    ∃ z₀ z₁ : K, z = algebraMap K E z₀ + ξ * algebraMap K E z₁ := by
  have hli := linearIndependent_one_pair_of_notMem hξ
  have hsp : Submodule.span K (Set.range (![(1 : E), ξ])) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hKE]
  have hz : z ∈ Submodule.span K (Set.range (![(1 : E), ξ])) := hsp ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, rfl⟩ := hz
  exact ⟨c 0, c 1, by simp [Fin.sum_univ_two, Algebra.smul_def, mul_comm]⟩

private lemma rankWeight_lowerBoundVec {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {e : ℕ} (hm : Module.finrank F E = 2 * e)
    {ξ : E} (hξ : ξ ∉ IntermediateField.frobeniusPow F E e)
    {lam : IntermediateField.frobeniusPow F E e}
    (hlam : F⟮lam⟯ = ⊤) (μ : IntermediateField.frobeniusPow F E e) :
    let K := IntermediateField.frobeniusPow F E e
    let q := Nat.card F
    let u : Fin e → E := fun r ↦ (lam : E) ^ (r : ℕ) + ξ * (μ : E) * ((lam : E) ^ (r : ℕ)) ^ q
    rankWeight F u = e ∧
      (Submodule.span F (Set.range u) : Set E) =
        {w : E | ∃ x : K, w = (x : E) + ξ * ((μ : E) * (x : E) ^ q)} := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  let K := IntermediateField.frobeniusPow F E e
  let q := Nat.card F
  let φE := FiniteField.frobeniusAlgHom F E
  have hφE : ∀ y : E, φE y = y ^ q := fun y ↦ by
    dsimp [q]
    rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card (α := F)]
  have hK_dim : Module.finrank F K = e :=
    IntermediateField.finrank_frobeniusPow_of_dvd ⟨2, hm.trans (mul_comm 2 e)⟩
  let u : Fin e → E := fun r ↦ (lam : E) ^ (r : ℕ) + ξ * (μ : E) * ((lam : E) ^ (r : ℕ)) ^ q
  have hli_lam : LinearIndependent F (geomProgVec lam e) := by
    refine linearIndependent_geomProgVec lam ?_
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral lam), hlam,
      IntermediateField.finrank_top', hK_dim]
  have hsp_lam : Submodule.span F (Set.range (geomProgVec lam e)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli_lam, Fintype.card_fin, hK_dim]
  have heval : ∀ c : Fin e → F,
      let a : K := evalVec F (geomProgVec lam e) c
      evalVec F u c = (a : E) + ξ * ((μ : E) * (a : E) ^ q) := by
    intro c a
    have ha_pow : (a : E) ^ q = ∑ r : Fin e, c r • ((lam : E) ^ (r : ℕ)) ^ q := by
      rw [← hφE, show (a : E) = ∑ r : Fin e, c r • (lam : E) ^ (r : ℕ) by
        simp [a, evalVec_apply, geomProgVec_apply], map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, hφE]
    calc evalVec F u c
        = ∑ r : Fin e, (c r • (lam : E) ^ (r : ℕ) +
            c r • (ξ * (μ : E) * ((lam : E) ^ (r : ℕ)) ^ q)) := by
          rw [evalVec_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [u, smul_add]
      _ = (∑ r : Fin e, c r • (lam : E) ^ (r : ℕ)) +
            ξ * (μ : E) * (∑ r : Fin e, c r • ((lam : E) ^ (r : ℕ)) ^ q) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Algebra.smul_def, Algebra.smul_def]
          ring
      _ = (a : E) + ξ * ((μ : E) * (a : E) ^ q) := by
          rw [← ha_pow, show (a : E) = ∑ r : Fin e, c r • (lam : E) ^ (r : ℕ) by
            simp [a, evalVec_apply, geomProgVec_apply]]
          ring
  have hK_closed : ∀ a : K, (a : E) ^ q ∈ K := by
    intro a
    have ha := (IntermediateField.mem_frobeniusPow (K := F) (L := E)).mp a.2
    rw [IntermediateField.mem_frobeniusPow, ← pow_mul, mul_comm q, pow_mul, ha]
  have hξ' : ξ ∉ Set.range (algebraMap K E) := fun ⟨y, hy⟩ ↦ hξ (hy ▸ y.2)
  have hli_pair := linearIndependent_one_pair_of_notMem hξ'
  have hinj : Function.Injective (evalVec F u) := (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
    rw [heval c] at hc
    let a : K := evalVec F (geomProgVec lam e) c
    let b : K := μ * ⟨(a : E) ^ q, hK_closed a⟩
    have hc' : (a : E) • (1 : E) + (b : E) • ξ = 0 := by
      simpa [a, b, mul_comm ξ] using hc
    have hcoeff := Fintype.linearIndependent_iff.mp hli_pair ![a, b]
      (by simpa [Fin.sum_univ_two, Algebra.smul_def] using hc') 0
    have ha0 : evalVec F (geomProgVec lam e) c = 0 := hcoeff
    have hinj_lam : Function.Injective (evalVec F (geomProgVec lam e)) :=
      (injective_iff_map_eq_zero _).mpr fun d hd ↦ by
        rw [evalVec_apply] at hd
        exact funext fun i ↦ Fintype.linearIndependent_iff.mp hli_lam d hd i
    exact hinj_lam (ha0.trans (map_zero _).symm)
  have hwt : rankWeight F u = e := by
    rw [rankWeight_def, ← range_evalVec, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun]
  refine ⟨hwt, ?_⟩
  ext w
  rw [SetLike.mem_coe, ← range_evalVec, LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨evalVec F (geomProgVec lam e) c, heval c⟩
  · rintro ⟨a, rfl⟩
    have ha : a ∈ LinearMap.range (evalVec F (geomProgVec lam e)) := by
      rw [range_evalVec, hsp_lam]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := ha
    exact ⟨c, (heval c).trans (by rw [hc])⟩

private lemma traceDualOne_subspaceMul_eq_bot_lowerBound {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {e : ℕ} (he2 : 2 ≤ e) (hm : Module.finrank F E = 2 * e)
    {ξ : E} (hξ : ξ ∉ IntermediateField.frobeniusPow F E e)
    {lam : IntermediateField.frobeniusPow F E e} (hlam : F⟮lam⟯ = ⊤)
    {μ₁ μ₂ : IntermediateField.frobeniusPow F E e}
    (hnorm_ne : Algebra.norm F μ₁ ≠ Algebra.norm F μ₂)
    (hnorm_prod : Algebra.norm F
      (μ₁ * μ₂ * ⟨ξ ^ (Nat.card F ^ e + 1), pow_natCard_add_one_mem_frobeniusPow hm ξ⟩) ≠ 1) :
    let q := Nat.card F
    let u₁ : Fin e → E := fun r ↦ (lam : E) ^ (r : ℕ) + ξ * (μ₁ : E) * ((lam : E) ^ (r : ℕ)) ^ q
    let u₂ : Fin e → E := fun r ↦ (lam : E) ^ (r : ℕ) + ξ * (μ₂ : E) * ((lam : E) ^ (r : ℕ)) ^ q
    traceDualOne F (subspaceMul (traceDualOne F (Submodule.span F (Set.range u₁)))
      (Submodule.span F (Set.range u₂))) = ⊥ := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  let K := IntermediateField.frobeniusPow F E e
  let _ : Fintype K := Fintype.ofFinite K
  have _ : FiniteDimensional K E := FiniteDimensional.right F K E
  let q := Nat.card F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hK_dim : Module.finrank F K = e :=
    IntermediateField.finrank_frobeniusPow_of_dvd ⟨2, hm.trans (mul_comm 2 e)⟩
  have hKE_dim : Module.finrank K E = 2 := by
    have hmul := Module.finrank_mul_finrank F K E
    rw [hK_dim, hm] at hmul
    nlinarith
  have hK_card : Fintype.card K = q ^ e := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := K), hK_dim]
  have hξ' : ξ ∉ Set.range (algebraMap K E) := fun ⟨y, hy⟩ ↦ hξ (hy ▸ y.2)
  have hli_pair := linearIndependent_one_pair_of_notMem hξ'
  have huniq : ∀ a b c d : K,
      (a : E) + ξ * (b : E) = (c : E) + ξ * (d : E) → a = c ∧ b = d := fun a b c d h ↦ by
    have h0 : ((a - c : K) : E) + ((b - d : K) : E) * ξ = 0 := by
      have ha : ((a - c : K) : E) = (a : E) - (c : E) := rfl
      have hb : ((b - d : K) : E) = (b : E) - (d : E) := rfl
      rw [ha, hb]
      linear_combination h
    have hf := Fintype.linearIndependent_iff.mp hli_pair ![a - c, b - d]
      (by simpa [Fin.sum_univ_two, Algebra.smul_def] using h0)
    exact ⟨sub_eq_zero.mp (hf 0), sub_eq_zero.mp (hf 1)⟩
  let T : K := ⟨ξ + ξ ^ q ^ e, add_pow_natCard_pow_mem_frobeniusPow hm ξ⟩
  let N : K := ⟨ξ ^ (q ^ e + 1), pow_natCard_add_one_mem_frobeniusPow hm ξ⟩
  have hξ2 : ξ ^ 2 = (T : E) * ξ - (N : E) := by
    dsimp only [T, N]
    rw [pow_add, pow_one]
    ring
  have hU₁ := (rankWeight_lowerBoundVec hm hξ hlam μ₁).2
  have hU₂ := (rankWeight_lowerBoundVec hm hξ hlam μ₂).2
  let φK := FiniteField.frobeniusAlgHom F K
  have hφK : ∀ y : K, φK y = y ^ q := fun y ↦ by
    dsimp [q]
    rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card (α := F)]
  have hφK_coe : ∀ y : K, ((φK y : K) : E) = (y : E) ^ q := fun y ↦ by
    rw [hφK]
    rfl
  rw [eq_bot_iff]
  intro z hz
  rw [mem_traceDualOne_subspaceMul_traceDualOne_iff F trace_ne_zero_of_finite] at hz
  obtain ⟨z₀, z₁, hz_eq⟩ := exists_decomp_finrank_two hKE_dim hξ' z
  change z = (z₀ : E) + ξ * (z₁ : E) at hz_eq
  have hpoly : ∀ x : K,
      z₁ * x + ((z₀ + T * z₁) * μ₂ - μ₁ * φK z₀) * x ^ q +
        (μ₁ * φK N * φK z₁ * φK μ₂) * x ^ (q ^ 2) = 0 := by
    intro x
    let b : E := (x : E) + ξ * ((μ₂ : E) * (x : E) ^ q)
    have hb : b ∈ Submodule.span F (Set.range (fun r : Fin e ↦
        (lam : E) ^ (r : ℕ) + ξ * (μ₂ : E) * ((lam : E) ^ (r : ℕ)) ^ q)) := by
      rw [← SetLike.mem_coe, hU₂]
      exact ⟨x, rfl⟩
    have hzb := hz b hb
    rw [← SetLike.mem_coe, hU₁] at hzb
    obtain ⟨y, hy⟩ := hzb
    let A : K := z₀ * x - N * z₁ * μ₂ * φK x
    let B : K := z₁ * x + (z₀ + T * z₁) * μ₂ * φK x
    have hzb_eq : z * b = (A : E) + ξ * (B : E) := by
      have hA_coe :
          (A : E) = (z₀ : E) * (x : E) - (N : E) * (z₁ : E) * (μ₂ : E) * (x : E) ^ q := by
        simp [A, hφK_coe]
      have hB_coe : (B : E) = (z₁ : E) * (x : E) +
          ((z₀ : E) + (T : E) * (z₁ : E)) * (μ₂ : E) * (x : E) ^ q := by
        simp [B, hφK_coe]
      calc z * b
          = ((z₀ : E) + ξ * (z₁ : E)) * ((x : E) + ξ * ((μ₂ : E) * (x : E) ^ q)) := by
            rw [hz_eq]
        _ = (z₀ : E) * (x : E) + ξ ^ 2 * ((z₁ : E) * (μ₂ : E) * (x : E) ^ q) +
              ξ * ((z₁ : E) * (x : E) + (z₀ : E) * (μ₂ : E) * (x : E) ^ q) := by ring
        _ = (A : E) + ξ * (B : E) := by
            rw [hξ2, hA_coe, hB_coe]
            ring
    have hxy : (y : E) + ξ * ((μ₁ : E) * (y : E) ^ q) = (A : E) + ξ * (B : E) :=
      hy.symm.trans hzb_eq
    have hy_coe : ((μ₁ * φK y : K) : E) = (μ₁ : E) * (y : E) ^ q := by
      simp [hφK_coe]
    rw [← hy_coe] at hxy
    obtain ⟨hyA, hB⟩ := huniq y (μ₁ * φK y) A B hxy
    have hB' : B = μ₁ * φK A := hyA ▸ hB.symm
    have hφA : φK A = φK z₀ * φK x - φK N * φK z₁ * φK μ₂ * x ^ (q ^ 2) := by
      dsimp only [A]
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, hφK (φK x), hφK x, ← pow_mul, ← pow_two]
    rw [hφA, hφK x] at hB'
    dsimp only [B] at hB'
    rw [hφK x] at hB'
    linear_combination hB'
  have hz₁0 : z₁ = 0 := by
    by_cases he3 : 3 ≤ e
    · let P : Polynomial K :=
        C z₁ * X + C ((z₀ + T * z₁) * μ₂ - μ₁ * φK z₀) * X ^ q +
          C (μ₁ * φK N * φK z₁ * φK μ₂) * X ^ (q ^ 2)
      have hdegP : P.natDegree < Fintype.card K := by
        have hlt : q ^ 2 < q ^ e := Nat.pow_lt_pow_right hq2 (by omega)
        have h1 : (C z₁ * X).natDegree ≤ q ^ 2 :=
          ((natDegree_C_mul_le z₁ X).trans (by rw [natDegree_X])).trans (by nlinarith)
        have h2 : (C ((z₀ + T * z₁) * μ₂ - μ₁ * φK z₀) * X ^ q).natDegree ≤ q ^ 2 :=
          (natDegree_C_mul_X_pow_le _ q).trans (by nlinarith)
        have h3 : (C (μ₁ * φK N * φK z₁ * φK μ₂) * X ^ (q ^ 2)).natDegree ≤ q ^ 2 :=
          natDegree_C_mul_X_pow_le _ (q ^ 2)
        have hsum : P.natDegree ≤ q ^ 2 :=
          (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
        omega
      have hP0 : P = 0 := Polynomial.eq_zero_of_forall_eval_zero_of_natDegree_lt_card P
        (fun x ↦ by simpa [P] using hpoly x)
        (by simpa [Cardinal.mk_fintype] using hdegP)
      have hc1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) hP0
      have h1q : (1 : ℕ) ≠ q := by omega
      have h1q2 : (1 : ℕ) ≠ q ^ 2 := by nlinarith
      simp only [P, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, h1q, h1q2, ↓reduceIte,
        add_zero, coeff_zero] at hc1
      exact hc1
    · have he_eq2 : e = 2 := by omega
      have hK_card2 : Fintype.card K = q ^ 2 := by rw [hK_card, he_eq2]
      let Q : Polynomial K :=
        C (z₁ + μ₁ * φK N * φK z₁ * φK μ₂) * X + C ((z₀ + T * z₁) * μ₂ - μ₁ * φK z₀) * X ^ q
      have hdegQ : Q.natDegree < Fintype.card K := by
        have h1 : (C (z₁ + μ₁ * φK N * φK z₁ * φK μ₂) * X).natDegree ≤ q :=
          ((natDegree_C_mul_le _ X).trans (by rw [natDegree_X])).trans (by omega)
        have h2 : (C ((z₀ + T * z₁) * μ₂ - μ₁ * φK z₀) * X ^ q).natDegree ≤ q :=
          natDegree_C_mul_X_pow_le _ q
        have hsum : Q.natDegree ≤ q := (natDegree_add_le _ _).trans (max_le h1 h2)
        have hlt : q < q ^ 2 := by nlinarith
        omega
      have hQ0 : Q = 0 := Polynomial.eq_zero_of_forall_eval_zero_of_natDegree_lt_card Q (fun x ↦ by
        have hxpow : x ^ (q ^ 2) = x := by
          rw [← hK_card2]
          exact FiniteField.pow_card x
        have hp := hpoly x
        rw [hxpow] at hp
        simpa [Q] using by linear_combination hp)
        (by simpa [Cardinal.mk_fintype] using hdegQ)
      have hc1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) hQ0
      have h1q : (1 : ℕ) ≠ q := by omega
      have hrel : z₁ + μ₁ * φK N * φK z₁ * φK μ₂ = 0 := by
        simp only [Q, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, h1q, ↓reduceIte, add_zero,
          coeff_zero] at hc1
        exact hc1
      by_contra hz1_ne
      have hprod : μ₁ * φK μ₂ * φK N * z₁ ^ (q - 1) = -1 := by
        have hz_fac : z₁ * (1 + μ₁ * φK μ₂ * φK N * z₁ ^ (q - 1)) = 0 := by
          calc z₁ * (1 + μ₁ * φK μ₂ * φK N * z₁ ^ (q - 1))
              = z₁ + μ₁ * φK N * (z₁ * z₁ ^ (q - 1)) * φK μ₂ := by ring
            _ = z₁ + μ₁ * φK N * z₁ ^ q * φK μ₂ := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            _ = z₁ + μ₁ * φK N * φK z₁ * φK μ₂ := by rw [hφK z₁]
            _ = 0 := hrel
        have h1 : 1 + μ₁ * φK μ₂ * φK N * z₁ ^ (q - 1) = 0 :=
          (mul_eq_zero.mp hz_fac).resolve_left hz1_ne
        exact eq_neg_of_add_eq_zero_left (by linear_combination h1)
      have hnorm_eq := congrArg (Algebra.norm F) hprod
      rw [map_mul, map_mul, map_mul, hφK μ₂, hφK N, frobenius_norm_pow_natCard,
        frobenius_norm_pow_natCard, frobenius_norm_pow_natCard_sub_one hz1_ne, mul_one] at hnorm_eq
      have hneg : Algebra.norm F (-1 : K) = 1 := by
        rw [show (-1 : K) = algebraMap F K (-1) by simp, Algebra.norm_algebraMap, hK_dim, he_eq2,
          neg_one_sq]
      rw [hneg, ← map_mul, ← map_mul] at hnorm_eq
      exact hnorm_prod hnorm_eq
  have hz₀_rel : z₀ * μ₂ = μ₁ * φK z₀ := by
    have hp := hpoly 1
    simp only [hz₁0, mul_zero, add_zero, zero_add, one_pow, mul_one, map_zero, zero_mul] at hp
    exact sub_eq_zero.mp hp
  have hz₀0 : z₀ = 0 := by
    by_contra hz0_ne
    have hnorm_z₀ : Algebra.norm F z₀ ≠ 0 := fun h0 ↦ hz0_ne (Algebra.norm_eq_zero_iff.mp h0)
    have hnorm_eq := congrArg (Algebra.norm F) hz₀_rel
    rw [map_mul, map_mul, hφK z₀, frobenius_norm_pow_natCard] at hnorm_eq
    have heq_norm : Algebra.norm F μ₂ = Algebra.norm F μ₁ :=
      mul_left_cancel₀ hnorm_z₀ (by linear_combination hnorm_eq)
    exact hnorm_ne heq_norm.symm
  rw [Submodule.mem_bot, hz_eq, hz₀0, hz₁0]
  simp

/-- **Sharpness of the lower bound (`L1004–1019`, repaired `2 ≤ e`)**: for `m = 2 * e` (`2 ≤ e`),
`1 ≤ k`, `K = frobeniusPow F E e`, `ξ ∉ K`, `K = F⟮lam⟯`, and `μ : Fin k → K` whose norms are
pairwise distinct and satisfy `N_{q^e/q}(μ_i μ_j ξ^{q^e+1}) ≠ 1` for `i ≠ j`, the block-diagonal
code generated by `u_i = (1 + ξ μ_i, lam + ξ μ_i lam^q, ..., lam^{e-1} + ξ μ_i (lam^{e-1})^q)` is
a completely decomposable `[k * e, k, e]_{E/F}` code of type `(e, ..., e)` attaining
`A_e(C) = (q^m - 1) * k`. -/
theorem lowerBoundTightness_codeWeightCount_min {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] {e k : ℕ} (he2 : 2 ≤ e) (hk : 1 ≤ k)
    (hm : Module.finrank F E = 2 * e) {ξ : E} (hξ : ξ ∉ IntermediateField.frobeniusPow F E e)
    {lam : IntermediateField.frobeniusPow F E e} (hlam : F⟮lam⟯ = ⊤)
    {μ : Fin k → IntermediateField.frobeniusPow F E e}
    (hnorm_ne : ∀ i j : Fin k, i ≠ j → Algebra.norm F (μ i) ≠ Algebra.norm F (μ j))
    (hnorm_prod : ∀ i j : Fin k, i ≠ j →
      Algebra.norm F
        (μ i * μ j * ⟨ξ ^ (Nat.card F ^ e + 1), pow_natCard_add_one_mem_frobeniusPow hm ξ⟩) ≠ 1) :
    let q := Nat.card F
    let us : Fin k → Fin e → E :=
      fun i r ↦ (lam : E) ^ (r : ℕ) + ξ * (μ i : E) * ((lam : E) ^ (r : ℕ)) ^ q
    let C := (blockDiagMatrix us).generatedBy
    IsCompletelyDecomposableType F C (fun _ : Fin k ↦ e) ∧
      Module.finrank E C = k ∧ rankMinDist F C = e ∧
      codeWeightCount F C e = (q ^ (2 * e) - 1) * k := by
  let q := Nat.card F
  let us : Fin k → Fin e → E :=
    fun i r ↦ (lam : E) ^ (r : ℕ) + ξ * (μ i : E) * ((lam : E) ^ (r : ℕ)) ^ q
  let C := (blockDiagMatrix us).generatedBy
  have hus : ∀ i : Fin k, rankWeight F (us i) = e :=
    fun i ↦ (rankWeight_lowerBoundVec hm hξ hlam (μ i)).1
  have hmap : C.map (LinearEquiv.funCongrLeft E E (finCongr rfl).symm).toLinearMap = C := by
    ext
    simp
  have hC : IsCompletelyDecomposableType F C (fun _ : Fin k ↦ e) := by
    refine ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by dsimp only; omega,
      fun _ ↦ by dsimp only; rw [hm]; omega, rfl, us, hus, ?_⟩
    rw [hmap]
    dsimp only [C]
    rw [generatedBy_blockDiagMatrix]
    exact areRankCodeEquiv_refl F _
  obtain ⟨hdim, hd⟩ := rankMinDist_eq_last_of_isCompletelyDecomposableType F hk hC
  have hcount := codeWeightCount_min_of_blockDiagMatrix F hk hC.1 hC.2.1 hus (l := k - 1)
    (by omega) (fun _ _ ↦ rfl) (fun _ hi ↦ by omega)
  have hsub0 : k - 1 - (k - 1) = 0 := Nat.sub_self (k - 1)
  have hj0 : ∀ i h : Fin k, i ≠ h →
      Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
        (Submodule.span F (Set.range (us h)))) = 2 * e := by
    intro i h hne
    have hbot := traceDualOne_subspaceMul_eq_bot_lowerBound he2 hm hξ hlam
      (hnorm_ne i h hne) (hnorm_prod i h hne)
    have hcod := finrank_traceDualOne_add_finrank (trace_ne_zero_of_finite (F := F) (E := E))
      (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
        (Submodule.span F (Set.range (us h))))
    rw [hbot, finrank_bot, zero_add, hm] at hcod
    exact hcod
  have hE : Nat.card E = q ^ (2 * e) := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hm]
  rw [hE] at hcount
  refine ⟨hC, hdim, hd, ?_⟩
  rw [hcount]
  split_ifs with hk1
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    ring
  · have hprod1 : ∀ i ∈ (Finset.Ico (k - 1 - (k - 1)) (k - 1)).attach,
        (∏ h ∈ (Finset.Ioo i.1 k).attach,
          q ^ (Module.finrank F E -
            Module.finrank F (subspaceMul
              (traceDualOne F (Submodule.span F (Set.range (us ⟨i.1,
                by have := (Finset.mem_Ico.mp i.2).2; omega⟩))))
              (Submodule.span F (Set.range (us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))))) = 1 := by
      intro i _
      refine Finset.prod_eq_one fun h _ ↦ ?_
      have hih := Finset.mem_Ioo.mp h.2
      rw [hj0 _ _ (Fin.ne_of_lt (Fin.lt_def.mpr hih.1)), hm, Nat.sub_self, pow_zero]
    rw [Finset.sum_congr rfl hprod1, Finset.sum_const, Finset.card_attach, hsub0, Nat.card_Ico,
      Nat.sub_zero, smul_eq_mul, mul_one, Nat.sub_add_cancel hk]

/-- Concrete joint non-vacuity witness for `lowerBoundTightness_codeWeightCount_min`: at
`q = 3, e = 2, m = 4, k = 2` (`F = ZMod 3`, `E = GaloisField 3 4`), there exist `ξ`, `lam`, and
`μ` satisfying all hypotheses and attaining `A_2(C) = (3^4 - 1) * 2 = 160`. -/
theorem exists_lowerBoundTightness_witness_galoisField_three_four :
    ∃ (ξ : GaloisField 3 4)
      (lam : IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2)
      (μ : Fin 2 → IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2),
      ξ ∉ IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2 ∧
      (ZMod 3)⟮lam⟯ = ⊤ ∧
      (∀ i j : Fin 2, i ≠ j → Algebra.norm (ZMod 3) (μ i) ≠ Algebra.norm (ZMod 3) (μ j)) ∧
      (∀ i j : Fin 2, i ≠ j →
        Algebra.norm (ZMod 3)
          (μ i * μ j * ⟨ξ ^ (Nat.card (ZMod 3) ^ 2 + 1),
            pow_natCard_add_one_mem_frobeniusPow
              (GaloisField.finrank (p := 3) (n := 4) (by decide : 4 ≠ 0)) ξ⟩) ≠ 1) ∧
      (let q := Nat.card (ZMod 3)
       let us : Fin 2 → Fin 2 → GaloisField 3 4 :=
         fun i r ↦ (lam : GaloisField 3 4) ^ (r : ℕ) +
           ξ * (μ i : GaloisField 3 4) * ((lam : GaloisField 3 4) ^ (r : ℕ)) ^ q
       codeWeightCount (ZMod 3) (blockDiagMatrix us).generatedBy 2 = 160) := by
  classical
  let F := ZMod 3
  let E := GaloisField 3 4
  let _ : Fintype E := Fintype.ofFinite E
  have hm : Module.finrank F E = 2 * 2 :=
    GaloisField.finrank (p := 3) (n := 4) (by decide : 4 ≠ 0)
  let K := IntermediateField.frobeniusPow F E 2
  have hK_dim : Module.finrank F K = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd ⟨2, hm.trans rfl⟩
  obtain ⟨lam, hlam⟩ := Field.exists_primitive_element F K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hE_card : Fintype.card E = 81 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 3) (n := 4) (by decide : 4 ≠ 0)]
    norm_num
  have hord : orderOf g = 80 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hE_card]
  let ξ : E := (g : E) ^ 2
  have hξ_not : ξ ∉ K := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
    intro h
    have hunit : g ^ 18 = g ^ 2 := Units.ext (by simpa [ξ, ← pow_mul] using h)
    have hpow16 : g ^ 16 = 1 := mul_right_cancel (b := g ^ 2) (by
      rw [← pow_add, hunit, one_mul])
    have hdvd : 80 ∣ 16 := hord ▸ orderOf_dvd_of_pow_eq_one hpow16
    omega
  have hξ_norm :
      Algebra.norm F (⟨ξ ^ (Nat.card F ^ 2 + 1),
        pow_natCard_add_one_mem_frobeniusPow hm ξ⟩ : K) = 1 := by
    let nξ : K := ⟨ξ ^ (Nat.card F ^ 2 + 1), pow_natCard_add_one_mem_frobeniusPow hm ξ⟩
    apply (algebraMap F E).injective
    have hcardF : Nat.card F = 3 := Nat.card_zmod 3
    have hK_card : Nat.card K = 9 := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := K), hK_dim, hcardF]
      norm_num
    have hpow_k : (algebraMap F K (Algebra.norm F nξ) : E) =
        ξ ^ ((Nat.card F ^ 2 + 1) * (1 + Nat.card F)) := by
      rw [FiniteField.algebraMap_norm_eq_pow, IntermediateField.coe_pow, hK_card, hcardF]
      dsimp only [nξ]
      rw [hcardF, ← pow_mul]
    change (algebraMap F K (Algebra.norm F nξ) : E) = algebraMap F E 1
    rw [hpow_k, map_one]
    have h80 : ξ ^ ((Nat.card F ^ 2 + 1) * (1 + Nat.card F)) = ((g ^ 80 : Eˣ) : E) := by
      rw [hcardF]
      simp only [ξ, ← pow_mul, Units.val_pow_eq_pow_val]
      congr 2
    rw [h80, ← hord, pow_orderOf_eq_one, Units.val_one]
  obtain ⟨u₂, hu₂⟩ := FiniteField.unitsMap_norm_surjective F K (Units.mk0 (2 : F) (by decide))
  have hu₂_norm : Algebra.norm F (u₂ : K) = 2 := by
    simpa [Units.ext_iff] using hu₂
  let μ : Fin 2 → K := ![1, (u₂ : K)]
  have hnorm_ne : ∀ i j : Fin 2, i ≠ j → Algebra.norm F (μ i) ≠ Algebra.norm F (μ j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Algebra.norm F (1 : K) ≠ Algebra.norm F (u₂ : K)
      rw [map_one, hu₂_norm]
      decide
    · change Algebra.norm F (u₂ : K) ≠ Algebra.norm F (1 : K)
      rw [map_one, hu₂_norm]
      decide
    · exact absurd rfl hij
  have hnorm_prod : ∀ i j : Fin 2, i ≠ j →
      Algebra.norm F
        (μ i * μ j * ⟨ξ ^ (Nat.card F ^ 2 + 1), pow_natCard_add_one_mem_frobeniusPow hm ξ⟩) ≠
          1 := by
    intro i j hij
    have hval : Algebra.norm F (μ i * μ j *
        ⟨ξ ^ (Nat.card F ^ 2 + 1), pow_natCard_add_one_mem_frobeniusPow hm ξ⟩) = 2 := by
      rw [map_mul, map_mul, hξ_norm, mul_one]
      fin_cases i <;> fin_cases j <;> simp_all [μ]
    rw [hval]
    decide
  have hmain := lowerBoundTightness_codeWeightCount_min (e := 2) (k := 2) le_rfl (by decide) hm
    hξ_not hlam hnorm_ne hnorm_prod
  refine ⟨ξ, lam, μ, hξ_not, hlam, hnorm_ne, hnorm_prod, ?_⟩
  have hres := hmain.2.2.2
  dsimp only [F] at hres
  dsimp only
  rw [hres, Nat.card_zmod]
  norm_num

end LowerBoundTightness

end Papers.arxiv_2406_19026
