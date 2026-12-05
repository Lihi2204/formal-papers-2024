module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaimi, "On the distances between
   Pisot numbers generating the same number field", arXiv:2402.06182,
   https://arxiv.org/abs/2402.06182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06182.Theorem1_3

import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Explicit Real Quadratic Fields, Propositions 2.1 and 2.2, and Minimal Quartic Salem Trace

Formalizes Section 2 of Toufik Zaïmi, *On the distances between Pisot numbers generating the same
number field* (`arXiv:2402.06182v1`, lines 273--389) for real quadratic fields
$K = \mathbb{Q}(\sqrt{m})$ ($m \ge 2$ squarefree):
- `isTotallyReal_of_sq_eq_natCast`: $K$ is totally real (`NumberField.IsTotallyReal K`).
- Proposition 2.1 (`m % 4 = 2 ∨ m % 4 = 3`): `mem_pisotFieldSet_iff_of_mod_four_ne_one`,
  `pisotSeq_of_mod_four_ne_one`, `consecDiffSet_of_mod_four_ne_one`, `prop_2_1_two`,
  `prop_2_1_three`, `prop_2_1_ge_six`.
- Proposition 2.2 (`m % 4 = 1`): `mem_pisotFieldSet_iff_of_mod_four_eq_one`,
  `pisotSeq_of_mod_four_eq_one`, `consecDiffSet_of_mod_four_eq_one`, `prop_2_2_even`,
  `prop_2_2_five`, `min_salemTraceSet_sqrt_five`, `prop_2_2_odd`.
- Minimal quadratic/quartic Salem trace: `sInf_salemTraceSet_sqrt_thirteen`,
  `isSalemTrace_one_add_sqrt_thirteen_div_two`, `min_salemTraceSet_real_quadratic`, and
  `smallest_quartic_salem_equation` ($\tau_0 + \tau_0^{-1} = (1 + \sqrt{13}) / 2$,
  $\tau_0^4 - \tau_0^3 - \tau_0^2 - \tau_0 + 1 = 0$).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex` (`arXiv:2402.06182v1`, Section 2, lines 273--389).
-/

namespace Papers.arxiv_2402_06182

open Polynomial NumberField
open scoped IntermediateField

public section

section Helpers

private lemma irrational_sqrt_of_two_le_of_squarefree {m : ℕ} (hm2 : 2 ≤ m)
    (hmsf : Squarefree m) : Irrational (Real.sqrt m) :=
  irrational_sqrt_natCast_iff.mpr (hmsf.not_isSquare (by rw [Nat.isUnit_iff]; omega))

private lemma irrational_int_mul_of_ne_zero {x : ℝ} (hx : Irrational x) {b : ℤ} (hb : b ≠ 0) :
    Irrational ((b : ℝ) * x) := by
  rintro ⟨q, hq⟩
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  exact hx.ne_rat (q / b) (by push_cast; field_simp [hbR]; linarith)

private lemma irrational_half_sub_one_of_irrational {x : ℝ} (hx : Irrational x) :
    Irrational ((x - 1) / 2) := by
  rintro ⟨q, hq⟩; exact hx.ne_rat (2 * q + 1) (by push_cast; linarith)

private lemma floor_lt_self_of_irrational {x : ℝ} (hx : Irrational x) : (⌊x⌋ : ℝ) < x :=
  lt_of_le_of_ne (Int.floor_le x) fun h ↦ hx.ne_int ⌊x⌋ h.symm

private lemma sqrt_nat_gt_of_sq_lt {m k : ℕ} (hk : k ^ 2 < m) : (k : ℝ) < Real.sqrt m := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
  exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hk)

private lemma sqrt_nat_lt_of_lt_sq {m k : ℕ} (hm : m < k ^ 2) : Real.sqrt m < (k : ℝ) := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
  exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hm)

private lemma isIntegral_of_sq_eq_natCast {K : Type*} [Ring K] {m : ℕ} {s : K}
    (hs2 : s ^ 2 = (m : K)) : IsIntegral ℤ s :=
  ⟨X ^ 2 - C (m : ℤ), monic_X_pow_sub_C _ two_ne_zero, by simp [hs2]⟩

private lemma gen_notMem_range_of_sq_eq_natCast {K : Type*} [Field K] [CharZero K] [Algebra K ℝ]
    {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m) {s : K} (hsR : algebraMap K ℝ s = Real.sqrt m) :
    s ∉ Set.range (algebraMap ℚ K) := by
  rintro ⟨q, rfl⟩
  exact (irrational_sqrt_of_two_le_of_squarefree hm2 hmsf).ne_rat q
    (by simpa [map_ratCast] using hsR.symm)

private lemma ringHom_eq_of_eq_on_adjoin_real {K : Type*} [Field K] [Algebra ℚ K] {a : K}
    (hadj : Algebra.adjoin ℚ {a} = ⊤) {R : Type*} [Field R] [Algebra ℚ R]
    {σ₁ σ₂ : K →+* R} (hσ₁ : σ₁.comp (algebraMap ℚ K) = algebraMap ℚ R)
    (hσ₂ : σ₂.comp (algebraMap ℚ K) = algebraMap ℚ R) (heq : σ₁ a = σ₂ a) :
    σ₁ = σ₂ := by
  have hsub : ∀ x ∈ Algebra.adjoin ℚ {a}, σ₁ x = σ₂ x := fun x hx ↦ by
    induction hx using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.mp hy, heq]
    | algebraMap r => exact (RingHom.congr_fun hσ₁ r).trans (RingHom.congr_fun hσ₂ r).symm
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
    | mul _ _ _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
  exact RingHom.ext fun x ↦ hsub x (hadj.symm ▸ Algebra.mem_top)

private lemma minpoly_rat_of_sq_eq_natCast {K : Type*} [Field K] [CharZero K] [Algebra K ℝ]
    {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    IsIntegral ℚ s ∧ minpoly ℚ s = X ^ 2 - C ((m : ℤ) : ℚ) := by
  have hint : IsIntegral ℚ s := (isIntegral_of_sq_eq_natCast hs2).tower_top
  have hp : aeval s (X ^ 2 - C ((m : ℤ) : ℚ)) = 0 := by simp [hs2]
  have hdvd : minpoly ℚ s ∣ X ^ 2 - C ((m : ℤ) : ℚ) := minpoly.dvd ℚ s hp
  have hle2 := natDegree_le_of_dvd hdvd
    (X_pow_sub_C_ne_zero (by omega : 0 < 2) ((m : ℤ) : ℚ))
  rw [natDegree_X_pow_sub_C] at hle2
  have hne1 : (minpoly ℚ s).natDegree ≠ 1 := fun h1 ↦
    gen_notMem_range_of_sq_eq_natCast hm2 hmsf hsR (minpoly.natDegree_eq_one_iff.mp h1)
  have hpos := minpoly.natDegree_pos hint
  have hdeg2 : (minpoly ℚ s).natDegree = 2 := by omega
  refine ⟨hint, (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_X_pow_sub_C _ two_ne_zero) hdvd (by rw [natDegree_X_pow_sub_C, hdeg2])).symm⟩

private lemma quadratic_gen_minpoly_and_adjoin {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m) {s : K}
    (hs2 : s ^ 2 = (m : K)) (hsR : algebraMap K ℝ s = Real.sqrt m) :
    let θ₀ : 𝓞 K := ⟨s, isIntegral_of_sq_eq_natCast hs2⟩
    minpoly ℤ θ₀ = X ^ 2 - C (m : ℤ) ∧ Algebra.adjoin ℚ {(θ₀ : K)} = ⊤ := by
  let θ₀ : 𝓞 K := ⟨s, isIntegral_of_sq_eq_natCast hs2⟩
  obtain ⟨hint_Q, hminQ⟩ := minpoly_rat_of_sq_eq_natCast hm2 hmsf hs2 hsR
  have hminZ : minpoly ℤ θ₀ = X ^ 2 - C (m : ℤ) := by
    have hrat := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ₀.isIntegral_coe
    rw [RingOfIntegers.minpoly_coe] at hrat
    have hθ₀s : algebraMap (𝓞 K) K θ₀ = s := rfl
    rw [hθ₀s, hminQ] at hrat
    have hmap : ((X ^ 2 - C (m : ℤ) : ℤ[X]).map (algebraMap ℤ ℚ)) =
        (X ^ 2 - C ((m : ℤ) : ℚ) : ℚ[X]) := by simp
    rw [← hmap] at hrat
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
      hrat.symm
  have hadj_if : ℚ⟮s⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top <| by
    rw [IntermediateField.finrank_top', hdeg, IntermediateField.adjoin.finrank hint_Q, hminQ,
      natDegree_X_pow_sub_C]
  exact ⟨hminZ, (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic s)).mp hadj_if⟩

/-- Any real quadratic field presented by a square root `s` of a squarefree natural `m ≥ 2` is
totally real (`NumberField.IsTotallyReal K`). -/
theorem isTotallyReal_of_sq_eq_natCast {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    {s : K} (hs2 : s ^ 2 = (m : K)) (hsR : algebraMap K ℝ s = Real.sqrt m) :
    NumberField.IsTotallyReal K := by
  obtain ⟨_, hadj⟩ := quadratic_gen_minpoly_and_adjoin hdeg hm2 hmsf hs2 hsR
  refine ⟨fun v ↦ ?_⟩
  rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  let φ := v.embedding
  have hφs2 : (φ s) ^ 2 = ((Real.sqrt m : ℝ) : ℂ) ^ 2 := by
    rw [← map_pow, hs2, map_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast
  have hφs_conj : starRingEnd ℂ (φ s) = φ s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hφs2 with h | h <;> simp [h]
  exact ringHom_eq_of_eq_on_adjoin_real hadj
    (RingHom.ext fun q ↦ by simp [ComplexEmbedding.conjugate])
    (RingHom.ext fun q ↦ by simp) hφs_conj

private lemma exists_ne_algebraMap_real_of_sq_eq_natCast {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    {s : K} (hs2 : s ^ 2 = (m : K)) (hsR : algebraMap K ℝ s = Real.sqrt m) :
    ∃ σ : K →+* ℝ, σ ≠ algebraMap K ℝ := by
  obtain ⟨hminZ, hadj⟩ := quadratic_gen_minpoly_and_adjoin hdeg hm2 hmsf hs2 hsR
  let τ : K ≃ₐ[ℚ] K := NumberField.quadraticConj hminZ hadj
  refine ⟨(algebraMap K ℝ).comp τ.toRingHom, fun h ↦ ?_⟩
  have h_eval : algebraMap K ℝ (τ s) = algebraMap K ℝ s := RingHom.congr_fun h s
  have hτs : τ s = -s := NumberField.quadraticConj_gen hminZ hadj
  rw [hτs, map_neg, hsR] at h_eval
  have hpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by positivity)
  linarith

private lemma non_id_real_embedding_apply_gen {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    {s : K} (hs2 : s ^ 2 = (m : K)) (hsR : algebraMap K ℝ s = Real.sqrt m)
    {σ : K →+* ℝ} (hσ : σ ≠ algebraMap K ℝ) :
    σ s = -Real.sqrt m := by
  obtain ⟨_, hadj⟩ := quadratic_gen_minpoly_and_adjoin hdeg hm2 hmsf hs2 hsR
  have hsq : (σ s) ^ 2 = (Real.sqrt m) ^ 2 := by
    rw [← map_pow, hs2, map_natCast, Real.sq_sqrt (by positivity)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exfalso
    exact hσ <| ringHom_eq_of_eq_on_adjoin_real hadj
      (RingHom.ext fun q ↦ by simp) (RingHom.ext fun q ↦ by simp) (h.trans hsR.symm)
  · exact h

private lemma ringOfIntegers_adjoin_int_coords {K : Type*} [Field K] {g : 𝓞 K} {A B : ℤ}
    (hg2 : g ^ 2 = algebraMap ℤ (𝓞 K) A * g + algebraMap ℤ (𝓞 K) B)
    (hadj : Algebra.adjoin ℤ {g} = (⊤ : Subalgebra ℤ (𝓞 K))) (z : 𝓞 K) :
    ∃ a b : ℤ, z = a • (1 : 𝓞 K) + b • g := by
  have hz : z ∈ Algebra.adjoin ℤ {g} := hadj.symm ▸ Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact ⟨0, 1, by simp⟩
  | algebraMap r => refine ⟨r, 0, ?_⟩; rw [Algebra.algebraMap_eq_smul_one]; simp
  | add _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨a₁, b₁, rfl⟩; rcases ih2 with ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by simp only [add_zsmul]; abel⟩
  | mul _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨a₁, b₁, rfl⟩; rcases ih2 with ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ + b₁ * b₂ * B, a₁ * b₂ + a₂ * b₁ + b₁ * b₂ * A, ?_⟩
    have hmul : (a₁ • (1 : 𝓞 K) + b₁ • g) * (a₂ • (1 : 𝓞 K) + b₂ • g) =
        (a₁ * a₂) • (1 : 𝓞 K) + (a₁ * b₂ + a₂ * b₁) • g + (b₁ * b₂) • g ^ 2 := by
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]; ring
    rw [hmul, hg2]
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, algebraMap_int_eq, eq_intCast]; ring

private lemma ringHom_int_linear {K : Type*} [Field K] (σ : K →+* ℝ) (a b : ℤ) (g : 𝓞 K) :
    σ ((a • (1 : 𝓞 K) + b • g : 𝓞 K) : K) = (a : ℝ) + (b : ℝ) * σ (g : K) := by
  have hcoe : ((a • (1 : 𝓞 K) + b • g : 𝓞 K) : K) = (a : K) + (b : K) * (g : K) := by
    simp [zsmul_eq_mul]
  rw [hcoe, map_add, map_mul, map_intCast, map_intCast]

private lemma pisotSeq_eq_of_strictMono_of_range_eq {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] {f : ℕ → ℝ} (hf_mono : StrictMono f)
    (hf_range : Set.range f = pisotFieldSet K) :
    ∀ n : ℕ, pisotSeq K n = f n := by
  intro n
  induction n with
  | zero =>
    have hmem : f 0 ∈ pisotFieldSet K := hf_range ▸ Set.mem_range_self 0
    have hmin : ∀ θ ∈ pisotFieldSet K, f 0 ≤ θ := fun θ hθ ↦ by
      rw [← hf_range] at hθ; rcases hθ with ⟨k, rfl⟩; exact hf_mono.monotone (Nat.zero_le k)
    rw [pisotSeq_zero, IsLeast.csInf_eq ⟨hmem, hmin⟩]
  | succ k ih =>
    have hmem : f (k + 1) ∈ {θ ∈ pisotFieldSet K | pisotSeq K k < θ} :=
      ⟨hf_range ▸ Set.mem_range_self (k + 1), ih ▸ hf_mono (Nat.lt_succ_self k)⟩
    have hmin : ∀ θ ∈ {θ ∈ pisotFieldSet K | pisotSeq K k < θ}, f (k + 1) ≤ θ := by
      rintro θ ⟨hθ, hlt⟩; rw [← hf_range] at hθ; rcases hθ with ⟨j, rfl⟩
      rw [ih, hf_mono.lt_iff_lt] at hlt; exact hf_mono.monotone (Nat.succ_le_of_lt hlt)
    rw [pisotSeq_succ, IsLeast.csInf_eq ⟨hmem, hmin⟩]

private lemma floor_add_eq_or_eq_add_one (x y : ℝ) :
    ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ ∨ ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ + 1 := by
  have hx1 := Int.floor_le x; have hx2 := Int.lt_floor_add_one x
  have hy1 := Int.floor_le y; have hy2 := Int.lt_floor_add_one y
  have hlo : ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hhi : ⌊x + y⌋ < ⌊x⌋ + ⌊y⌋ + 2 := Int.floor_lt.mpr (by push_cast; linarith)
  omega

private lemma exists_floor_succ_mul_eq_of_irrational {ω : ℝ} (hω : Irrational ω) :
    (∃ k : ℕ, ⌊((k + 2 : ℕ) : ℝ) * ω⌋ = ⌊((k + 1 : ℕ) : ℝ) * ω⌋ + ⌊ω⌋) ∧
      (∃ k : ℕ, ⌊((k + 2 : ℕ) : ℝ) * ω⌋ = ⌊((k + 1 : ℕ) : ℝ) * ω⌋ + ⌊ω⌋ + 1) := by
  let ωVec : Fin 1 → ℝ := fun _ ↦ ω
  have hlin : ∀ x : ℤ × (Fin 1 → ℤ), (x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * ωVec j = 0 → x = 0 := by
    intro x hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ωVec] at hx
    have hx2 : x.2 0 = 0 := by
      by_contra hne
      have hneR : (x.2 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
      exact hω.ne_rat ((-x.1 : ℚ) / (x.2 0 : ℚ)) (by push_cast; field_simp [hneR]; linarith)
    have hx1 : x.1 = 0 := by exact_mod_cast (by simpa [hx2] using hx : (x.1 : ℝ) = 0)
    exact Prod.ext hx1 (funext fun j ↦ by fin_cases j; exact hx2)
  set r : ℝ := Int.fract ω
  have hr_pos : 0 < r := lt_of_le_of_ne (Int.fract_nonneg ω) <| fun h0 ↦ by
    have hfl : (⌊ω⌋ : ℝ) + r = ω := Int.floor_add_fract ω
    rw [← h0, add_zero] at hfl; exact hω.ne_int ⌊ω⌋ hfl.symm
  have hr_lt : r < 1 := Int.fract_lt_one ω
  have hr_eq : ω = (⌊ω⌋ : ℝ) + r := (Int.floor_add_fract ω).symm
  have hstep : ∀ (x ε : ℝ) (hε : 0 < ε) (_ : 0 ≤ x - ε) (_ : x + ε ≤ 1) (δ : ℤ),
      (∀ q : ℝ, |q - x| < ε → (δ : ℝ) ≤ q + r ∧ q + r < (δ : ℝ) + 1) →
      ∃ k : ℕ, ⌊((k + 2 : ℕ) : ℝ) * ω⌋ = ⌊((k + 1 : ℕ) : ℝ) * ω⌋ + ⌊ω⌋ + δ := by
    intro x ε hε hx1 hx2 δ hδ
    obtain ⟨p, n, hn_pos, hp⟩ := lemma_3_0_kronecker hlin (fun _ ↦ x) 0 (ε := ε) hε
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.cast_pos.mp hn_pos)
    have hdiff := abs_lt.mp (hp 0); dsimp only [ωVec] at hdiff
    have hf1 : ⌊((k + 1 : ℕ) : ℝ) * ω⌋ = p 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hmul : ((k + 2 : ℕ) : ℝ) * ω = ((k + 1 : ℕ) : ℝ) * ω + (⌊ω⌋ : ℝ) + r := by
      push_cast; linarith [hr_eq]
    obtain ⟨hlo, hhi⟩ := hδ (((k + 1 : ℕ) : ℝ) * ω - p 0) (abs_lt.mpr hdiff)
    have hnext : ⌊((k + 2 : ℕ) : ℝ) * ω⌋ = p 0 + ⌊ω⌋ + δ := Int.floor_eq_iff.mpr
      ⟨by push_cast at hlo hmul ⊢; linarith, by push_cast at hhi hmul ⊢; linarith⟩
    exact ⟨k, hnext.trans (by rw [hf1])⟩
  refine ⟨?_, hstep (1 - r / 2) (r / 2) (by linarith) (by linarith) (by linarith) 1
    fun q hq ↦ ⟨by push_cast; linarith [(abs_lt.mp hq).1],
      by push_cast; linarith [(abs_lt.mp hq).2]⟩⟩
  simpa using hstep ((1 - r) / 2) ((1 - r) / 2) (by linarith) (by linarith) (by linarith) 0
    fun q hq ↦ ⟨by push_cast; linarith [(abs_lt.mp hq).1],
      by push_cast; linarith [(abs_lt.mp hq).2]⟩

private lemma adjoin_sqrt_spec (x : ℝ) (m : ℕ) (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hx : x = Real.sqrt m) :
    let K : IntermediateField ℚ ℝ := ℚ⟮x⟯
    let s : K := IntermediateField.AdjoinSimple.gen ℚ x
    NumberField K ∧ Module.finrank ℚ K = 2 ∧ s ^ 2 = (m : K) ∧
      algebraMap K ℝ s = Real.sqrt m := by
  let K : IntermediateField ℚ ℝ := ℚ⟮x⟯
  let s : K := IntermediateField.AdjoinSimple.gen ℚ x
  have hsq : x ^ 2 = (m : ℝ) := by rw [hx, Real.sq_sqrt (by positivity)]
  have hx_rat : x ∉ Set.range (algebraMap ℚ ℝ) := by
    rintro ⟨q, hq⟩
    exact (irrational_sqrt_of_two_le_of_squarefree hm2 hmsf).ne_rat q (hx ▸ hq.symm)
  have hint : IsIntegral ℚ x :=
    ⟨X ^ 2 - C (m : ℚ), monic_X_pow_sub_C _ two_ne_zero, by simp [hsq]⟩
  have _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint
  have hdvd : minpoly ℚ x ∣ X ^ 2 - C (m : ℚ) := minpoly.dvd ℚ _ (by simp [hsq])
  have hle2 := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero (by omega : 0 < 2) (m : ℚ))
  rw [natDegree_X_pow_sub_C] at hle2
  have hne1 : (minpoly ℚ x).natDegree ≠ 1 := fun h1 ↦ hx_rat (minpoly.natDegree_eq_one_iff.mp h1)
  have hpos := minpoly.natDegree_pos hint
  have hdeg2 : (minpoly ℚ x).natDegree = 2 := by omega
  exact ⟨⟨⟩, by rw [IntermediateField.adjoin.finrank hint, hdeg2],
    Subtype.ext <| by change x ^ 2 = (m : ℝ); exact hsq, hx⟩

private lemma sInf_salemTraceSet_of_consecDiffSet_eq_triple {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K)
    (hU : rootOfUnityTraceSet K = {1}) {x y : ℝ} (hx1 : 1 < x) (hxy : x < y)
    (hF : consecDiffSet K = {1, x, y}) :
    sInf (salemTraceSet K) = x ∧ x ∈ salemTraceSet K := by
  have h13 := consecDiffSet_eq_one_and_second_eq_min_salemTraceSet (K := K) hd
    (by rw [hU, Set.ncard_singleton])
  have hdiff : consecDiffSet K \ {1} = {x, y} := by
    rw [hF]; ext t; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨by rintro ⟨rfl | rfl | rfl, ht⟩ <;> tauto,
      by rintro (rfl | rfl) <;> refine ⟨by tauto, by linarith⟩⟩
  have hsInf_pair : sInf ({x, y} : Set ℝ) = x :=
    IsLeast.csInf_eq ⟨by simp, fun t ht ↦ by rcases ht with rfl | rfl <;> linarith⟩
  have hsInf_T : sInf (salemTraceSet K) = x := by rw [← h13.2.2.2.1, hdiff, hsInf_pair]
  exact ⟨hsInf_T, hsInf_T ▸ h13.2.2.2.2.1⟩

end Helpers

section QuadraticBasis

private lemma mem_pisotFieldSet_iff_of_basis {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] {g : 𝓞 K} {x y : ℝ} (hx1 : 1 < x) (hy0 : 0 ≤ y)
    (hy_irr : Irrational y) (hcoords : ∀ z : 𝓞 K, ∃ a b : ℤ, z = a • (1 : 𝓞 K) + b • g)
    (hval : ∀ a b : ℤ,
      algebraMap K ℝ ((a • (1 : 𝓞 K) + b • g : 𝓞 K) : K) = (a : ℝ) + (b : ℝ) * x)
    (hconj_val : ∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ → ∀ a b : ℤ,
      σ ((a • (1 : 𝓞 K) + b • g : 𝓞 K) : K) = (a : ℝ) - (b : ℝ) * y)
    (hσ_ex : ∃ σ : K →+* ℝ, σ ≠ algebraMap K ℝ) {θ : ℝ} :
    θ ∈ pisotFieldSet K ↔
      ∃ b : ℕ, 1 ≤ b ∧
        (θ = (⌊(b : ℝ) * y⌋ : ℝ) + (b : ℝ) * x ∨
         θ = (⌊(b : ℝ) * y⌋ : ℝ) + (b : ℝ) * x + 1) := by
  constructor
  · intro hθ
    obtain ⟨z, hzR, hgt1, hconj⟩ := mem_pisotFieldSet_iff_totallyReal.mp hθ
    obtain ⟨a, b, rfl⟩ := hcoords z
    have hθ_eq : (a : ℝ) + (b : ℝ) * x = θ := by rw [← hzR, hval a b]
    obtain ⟨σ, hσ⟩ := hσ_ex
    have hσ_abs : |(a : ℝ) - (b : ℝ) * y| < 1 := by
      have hlt := hconj σ hσ; rwa [hconj_val σ hσ a b] at hlt
    have ⟨hlo, hhi⟩ := abs_lt.mp hσ_abs
    have hb_pos : 1 ≤ b := by
      have hxy : 0 < x + y := by linarith
      have hmul : 0 < (b : ℝ) * (x + y) := by linarith
      have : (0 : ℤ) < b := by exact_mod_cast (mul_pos_iff_of_pos_right hxy).mp hmul
      omega
    have ha_ge : ⌊(b : ℝ) * y⌋ ≤ a := by
      have : ⌊(b : ℝ) * y⌋ - 1 < a := by
        exact_mod_cast (by linarith [Int.floor_le ((b : ℝ) * y)] : (⌊(b : ℝ) * y⌋ : ℝ) - 1 < a)
      omega
    have ha_le : a ≤ ⌊(b : ℝ) * y⌋ + 1 := by
      have : a < ⌊(b : ℝ) * y⌋ + 2 := by
        exact_mod_cast
          (by linarith [Int.lt_floor_add_one ((b : ℝ) * y)] : (a : ℝ) < ⌊(b : ℝ) * y⌋ + 2)
      omega
    refine ⟨b.toNat, by omega, ?_⟩
    rw [show (b.toNat : ℝ) = (b : ℝ) by rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)],
      ← hθ_eq]
    rcases (by omega : a = ⌊(b : ℝ) * y⌋ ∨ a = ⌊(b : ℝ) * y⌋ + 1) with rfl | rfl
    · left; ring
    · right; push_cast; ring
  · rintro ⟨b, hb1, hθ⟩
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have ha_nn : (0 : ℝ) ≤ ⌊(b : ℝ) * y⌋ := by
      exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    rcases hθ with rfl | rfl
    · let z : 𝓞 K := ⌊(b : ℝ) * y⌋ • (1 : 𝓞 K) + (b : ℤ) • g
      refine mem_pisotFieldSet_iff_totallyReal.mpr ⟨z, by simpa [z] using hval ⌊(b : ℝ) * y⌋ b,
        by nlinarith, fun σ hσ ↦ ?_⟩
      rw [hconj_val σ hσ, abs_lt]; push_cast
      have h1 := Int.sub_one_lt_floor ((b : ℝ) * y); have h2 := Int.floor_le ((b : ℝ) * y)
      constructor <;> linarith
    · let z : 𝓞 K := (⌊(b : ℝ) * y⌋ + 1) • (1 : 𝓞 K) + (b : ℤ) • g
      have hzR : algebraMap K ℝ (z : K) = (⌊(b : ℝ) * y⌋ : ℝ) + (b : ℝ) * x + 1 := by
        have h := hval (⌊(b : ℝ) * y⌋ + 1) (b : ℤ)
        change algebraMap K ℝ (z : K) = _ at h; rw [h]; push_cast; ring
      refine mem_pisotFieldSet_iff_totallyReal.mpr ⟨z, hzR, by nlinarith, fun σ hσ ↦ ?_⟩
      rw [hconj_val σ hσ, abs_lt]; push_cast
      have h1 := floor_lt_self_of_irrational
        (irrational_int_mul_of_ne_zero hy_irr (b := (b : ℤ)) (by omega))
      have h2 := Int.lt_floor_add_one ((b : ℝ) * y); push_cast at h1; constructor <;> linarith

private lemma pisotSeq_of_basis {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {x y : ℝ} (hx1 : 1 < x) (hy0 : 0 ≤ y)
    (hmem : ∀ θ : ℝ, θ ∈ pisotFieldSet K ↔
      ∃ b : ℕ, 1 ≤ b ∧
        (θ = (⌊(b : ℝ) * y⌋ : ℝ) + (b : ℝ) * x ∨
         θ = (⌊(b : ℝ) * y⌋ : ℝ) + (b : ℝ) * x + 1)) (k : ℕ) :
    pisotSeq K (2 * k) = (⌊((k + 1 : ℕ) : ℝ) * y⌋ : ℝ) + ((k + 1 : ℕ) : ℝ) * x ∧
      pisotSeq K (2 * k + 1) = (⌊((k + 1 : ℕ) : ℝ) * y⌋ : ℝ) + ((k + 1 : ℕ) : ℝ) * x + 1 := by
  let f : ℕ → ℝ := fun n ↦
    let base := (⌊((n / 2 + 1 : ℕ) : ℝ) * y⌋ : ℝ) + ((n / 2 + 1 : ℕ) : ℝ) * x
    if n % 2 = 0 then base else base + 1
  have hf_even (j : ℕ) :
      f (2 * j) = (⌊((j + 1 : ℕ) : ℝ) * y⌋ : ℝ) + ((j + 1 : ℕ) : ℝ) * x := by
    dsimp only [f]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (2 * j) % 2 = 0) h),
      show (2 * j) / 2 = j by omega]
  have hf_odd (j : ℕ) :
      f (2 * j + 1) = (⌊((j + 1 : ℕ) : ℝ) * y⌋ : ℝ) + ((j + 1 : ℕ) : ℝ) * x + 1 := by
    dsimp only [f]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), show (2 * j + 1) / 2 = j by omega]
  have hf_succ : ∀ n, f n < f (n + 1) := by
    intro n; rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rw [hf_even, hf_odd]; linarith
    · rw [hf_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, hf_even]
      have hfl := floor_add_eq_or_eq_add_one (((j + 1 : ℕ) : ℝ) * y) y
      rw [show (((j + 1 : ℕ) : ℝ) * y) + y = ((j + 1 + 1 : ℕ) : ℝ) * y by push_cast; ring] at hfl
      have hy_nn : (0 : ℤ) ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
      have hfl_geR : (⌊((j + 1 : ℕ) : ℝ) * y⌋ : ℝ) ≤ (⌊((j + 1 + 1 : ℕ) : ℝ) * y⌋ : ℝ) := by
        exact_mod_cast (by omega : ⌊((j + 1 : ℕ) : ℝ) * y⌋ ≤ ⌊((j + 1 + 1 : ℕ) : ℝ) * y⌋)
      push_cast at hfl_geR ⊢; linarith
  have hf_range : Set.range f = pisotFieldSet K := by
    ext θ; rw [hmem]; constructor
    · rintro ⟨n, rfl⟩; rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · exact ⟨j + 1, by omega, Or.inl (hf_even j)⟩
      · exact ⟨j + 1, by omega, Or.inr (hf_odd j)⟩
    · rintro ⟨b, hb1, hθ⟩; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hb1
      rcases hθ with rfl | rfl
      · exact ⟨2 * j, hf_even j⟩
      · exact ⟨2 * j + 1, hf_odd j⟩
  have hseq := pisotSeq_eq_of_strictMono_of_range_eq (strictMono_nat_of_lt_succ hf_succ) hf_range
  exact ⟨(hseq (2 * k)).trans (hf_even k), (hseq (2 * k + 1)).trans (hf_odd k)⟩

private lemma consecDiffSet_of_basis {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {x y : ℝ} (hy_irr : Irrational y)
    (hseq : ∀ k : ℕ,
      pisotSeq K (2 * k) = (⌊((k + 1 : ℕ) : ℝ) * y⌋ : ℝ) + ((k + 1 : ℕ) : ℝ) * x ∧
      pisotSeq K (2 * k + 1) = (⌊((k + 1 : ℕ) : ℝ) * y⌋ : ℝ) + ((k + 1 : ℕ) : ℝ) * x + 1) :
    consecDiffSet K = {1, (⌊y⌋ : ℝ) - 1 + x, (⌊y⌋ : ℝ) + x} := by
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := exists_floor_succ_mul_eq_of_irrational hy_irr
  ext t; rw [mem_consecDiffSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl⟩; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · left; rw [(hseq k).1, (hseq k).2]; ring
    · right
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, (hseq (k + 1)).1, (hseq k).2]
      have hfl := floor_add_eq_or_eq_add_one (((k + 1 : ℕ) : ℝ) * y) y
      rw [show (((k + 1 : ℕ) : ℝ) * y) + y = ((k + 1 + 1 : ℕ) : ℝ) * y by push_cast; ring] at hfl
      rcases hfl with h | h
      · left; rw [(by exact_mod_cast h : (⌊((k + 1 + 1 : ℕ) : ℝ) * y⌋ : ℝ) =
          (⌊((k + 1 : ℕ) : ℝ) * y⌋ : ℝ) + (⌊y⌋ : ℝ))]; push_cast; ring
      · right; rw [(by exact_mod_cast h : (⌊((k + 1 + 1 : ℕ) : ℝ) * y⌋ : ℝ) =
          (⌊((k + 1 : ℕ) : ℝ) * y⌋ : ℝ) + (⌊y⌋ : ℝ) + 1)]; push_cast; ring
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by rw [(hseq 0).1, (hseq 0).2]; ring⟩
    · refine ⟨2 * k₁ + 1, ?_⟩
      rw [show 2 * k₁ + 1 + 1 = 2 * (k₁ + 1) by omega, (hseq (k₁ + 1)).1, (hseq k₁).2,
        show k₁ + 1 + 1 = k₁ + 2 by ring,
        (by exact_mod_cast hk₁ : (⌊((k₁ + 2 : ℕ) : ℝ) * y⌋ : ℝ) =
          (⌊((k₁ + 1 : ℕ) : ℝ) * y⌋ : ℝ) + (⌊y⌋ : ℝ))]; push_cast; ring
    · refine ⟨2 * k₂ + 1, ?_⟩
      rw [show 2 * k₂ + 1 + 1 = 2 * (k₂ + 1) by omega, (hseq (k₂ + 1)).1, (hseq k₂).2,
        show k₂ + 1 + 1 = k₂ + 2 by ring,
        (by exact_mod_cast hk₂ : (⌊((k₂ + 2 : ℕ) : ℝ) * y⌋ : ℝ) =
          (⌊((k₂ + 1 : ℕ) : ℝ) * y⌋ : ℝ) + (⌊y⌋ : ℝ) + 1)]; push_cast; ring

end QuadraticBasis

section Proposition2_1

private lemma int_coords_of_mod_four_ne_one {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 2 ∨ m % 4 = 3) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    let θ₀ : 𝓞 K := ⟨s, isIntegral_of_sq_eq_natCast hs2⟩
    (∀ z : 𝓞 K, ∃ a b : ℤ, z = a • (1 : 𝓞 K) + b • θ₀) ∧
      (∀ a b : ℤ, algebraMap K ℝ ((a • (1 : 𝓞 K) + b • θ₀ : 𝓞 K) : K) =
        (a : ℝ) + (b : ℝ) * Real.sqrt m) ∧
      (∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ → ∀ a b : ℤ,
        σ ((a • (1 : 𝓞 K) + b • θ₀ : 𝓞 K) : K) = (a : ℝ) - (b : ℝ) * Real.sqrt m) := by
  obtain ⟨hminZ, hadj⟩ := quadratic_gen_minpoly_and_adjoin hdeg hm2 hmsf hs2 hsR
  let θ₀ : 𝓞 K := ⟨s, isIntegral_of_sq_eq_natCast hs2⟩
  have hm4Z : (m : ℤ) % 4 ≠ 1 := by omega
  have hadjZ : Algebra.adjoin ℤ {θ₀} = (⊤ : Subalgebra ℤ (𝓞 K)) :=
    NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hminZ hadj (Int.squarefree_natCast.mpr hmsf)
      hm4Z
  have hθ₀2 : θ₀ ^ 2 = algebraMap ℤ (𝓞 K) 0 * θ₀ + algebraMap ℤ (𝓞 K) m := by
    rw [map_zero, zero_mul, zero_add]; exact NumberField.gen_sq hminZ
  refine ⟨ringOfIntegers_adjoin_int_coords hθ₀2 hadjZ, ?_, ?_⟩
  · intro a b; rw [ringHom_int_linear (algebraMap K ℝ) a b θ₀, show (θ₀ : K) = s from rfl, hsR]
  · intro σ hσ a b
    have hσs := non_id_real_embedding_apply_gen hdeg hm2 hmsf hs2 hsR hσ
    rw [ringHom_int_linear σ a b θ₀, show (θ₀ : K) = s from rfl, hσs]; ring

/-- Explicit characterization of `pisotFieldSet K` when `K = ℚ(√m)` with `m ≥ 2` squarefree and
`m % 4 = 2 ∨ m % 4 = 3` (`main.tex:275-285`). -/
theorem mem_pisotFieldSet_iff_of_mod_four_ne_one {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m)
    (hmsf : Squarefree m) (hm4 : m % 4 = 2 ∨ m % 4 = 3) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) {θ : ℝ} :
    θ ∈ pisotFieldSet K ↔
      ∃ b : ℕ, 1 ≤ b ∧
        (θ = (⌊(b : ℝ) * Real.sqrt m⌋ : ℝ) + (b : ℝ) * Real.sqrt m ∨
         θ = (⌊(b : ℝ) * Real.sqrt m⌋ : ℝ) + (b : ℝ) * Real.sqrt m + 1) := by
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
  obtain ⟨hcoords, hval, hconj_val⟩ := int_coords_of_mod_four_ne_one hdeg hm2 hmsf hm4 hs2 hsR
  have hsqrt_gt1 : 1 < Real.sqrt m := by
    simpa using sqrt_nat_gt_of_sq_lt (m := m) (k := 1) (by omega)
  exact mem_pisotFieldSet_iff_of_basis hsqrt_gt1 (by positivity)
    (irrational_sqrt_of_two_le_of_squarefree hm2 hmsf) hcoords hval hconj_val
    (exists_ne_algebraMap_real_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR)

/-- Explicit formula for the canonical sequence `pisotSeq K` when `K = ℚ(√m)` with `m ≥ 2`
squarefree and `m % 4 = 2 ∨ m % 4 = 3` (`main.tex:300-305`). -/
theorem pisotSeq_of_mod_four_ne_one {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 2 ∨ m % 4 = 3) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) (k : ℕ) :
    pisotSeq K (2 * k) =
        (⌊((k + 1 : ℕ) : ℝ) * Real.sqrt m⌋ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.sqrt m ∧
      pisotSeq K (2 * k + 1) =
        (⌊((k + 1 : ℕ) : ℝ) * Real.sqrt m⌋ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.sqrt m + 1 :=
  pisotSeq_of_basis
    (by simpa using sqrt_nat_gt_of_sq_lt (m := m) (k := 1) (by omega)) (by positivity)
    (fun _ ↦ mem_pisotFieldSet_iff_of_mod_four_ne_one hdeg hm2 hmsf hm4 hs2 hsR) k

/-- Explicit three-element formula for `consecDiffSet K` when `K = ℚ(√m)` with `m ≥ 2`
squarefree and `m % 4 = 2 ∨ m % 4 = 3` (`main.tex:319-323`). -/
theorem consecDiffSet_of_mod_four_ne_one {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 2 ∨ m % 4 = 3) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    consecDiffSet K =
      {1, (⌊Real.sqrt m⌋ : ℝ) - 1 + Real.sqrt m, (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m} :=
  consecDiffSet_of_basis (irrational_sqrt_of_two_le_of_squarefree hm2 hmsf)
    (pisotSeq_of_mod_four_ne_one hdeg hm2 hmsf hm4 hs2 hsR)

private lemma rootOfUnityTraceSet_eq_of_mod_four_ne_one {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m)
    (hmsf : Squarefree m) (hm4 : m % 4 = 2 ∨ m % 4 = 3) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    rootOfUnityTraceSet K = if m ≤ 3 then {1, Real.sqrt m} else {1} := by
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
  obtain ⟨hcoords, hval, hconj_val⟩ := int_coords_of_mod_four_ne_one hdeg hm2 hmsf hm4 hs2 hsR
  obtain ⟨σ, hσ⟩ := exists_ne_algebraMap_real_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
  let θ₀ : 𝓞 K := ⟨s, isIntegral_of_sq_eq_natCast hs2⟩
  have hm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (by positivity)
  have hm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by positivity)
  have h_sqrt_mem_iff : m ≤ 3 → Real.sqrt m ∈ rootOfUnityTraceSet K := fun hm3 ↦ by
    rw [rootOfUnityTraceSet_eq_smallConjSet_inter_Ioo, Set.mem_inter_iff,
      mem_smallConjSet_iff_totallyReal]
    have hlt2 : Real.sqrt m < 2 := by
      simpa using sqrt_nat_lt_of_lt_sq (m := m) (k := 2) (by omega)
    refine ⟨⟨hm_pos, θ₀, hsR, fun σ' hσ' ↦ ?_⟩, hm_pos, hlt2⟩
    have hσ's := non_id_real_embedding_apply_gen hdeg hm2 hmsf hs2 hsR hσ'
    change σ' s ∈ Set.Ioo (-2 : ℝ) 2
    rw [hσ's, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩
  ext u
  rw [rootOfUnityTraceSet_eq_smallConjSet_inter_Ioo, Set.mem_inter_iff,
    mem_smallConjSet_iff_totallyReal]
  constructor
  · rintro ⟨⟨_, z, rfl, hconj⟩, hu_pos, hu_lt2⟩
    obtain ⟨a, b, rfl⟩ := hcoords z
    have hσ_Ioo := hconj σ hσ
    rw [hconj_val σ hσ a b, Set.mem_Ioo] at hσ_Ioo
    rw [hval a b] at hu_pos hu_lt2 ⊢
    have ha_bounds : -1 < a ∧ a < 2 :=
      ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < a),
       by exact_mod_cast (by linarith : (a : ℝ) < 2)⟩
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have hb_ne : b ≠ 0 := by rintro rfl; simp at hu_pos
      have hb_pos : 1 ≤ b := by
        have hposR : 0 < (b : ℝ) * Real.sqrt m := by simpa using hu_pos
        have : (0 : ℤ) < b := by exact_mod_cast (mul_pos_iff_of_pos_right hm_pos).mp hposR
        omega
      have hbm_lt2 : (b : ℝ) * Real.sqrt m < 2 := by simpa using hu_lt2
      have hsq_ltZ : b ^ 2 * (m : ℤ) < 4 := by
        exact_mod_cast (by nlinarith [hm_sq] : (b : ℝ) ^ 2 * m < 4)
      have hm3 : m ≤ 3 := by nlinarith
      have hb1 : b = 1 := by nlinarith
      subst hb1; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm3 h)]; simp
    · push_cast at hu_pos hu_lt2 hσ_Ioo
      have hbm_abs : |(b : ℝ) * Real.sqrt m| < 1 := by rw [abs_lt]; constructor <;> linarith
      have hsq_lt : (b : ℝ) ^ 2 * m < 1 := by
        have h1 : ((b : ℝ) * Real.sqrt m) ^ 2 < 1 ^ 2 :=
          sq_lt_sq' (abs_lt.mp hbm_abs).1 (abs_lt.mp hbm_abs).2
        nlinarith [hm_sq]
      have hsq_ltZ : b ^ 2 * (m : ℤ) < 1 := by exact_mod_cast hsq_lt
      have hb0 : b = 0 := by nlinarith
      subst hb0; split_ifs <;> simp
  · intro hu
    have hu_mem : u ∈ rootOfUnityTraceSet K := by
      split_ifs at hu with hm3
      · rcases hu with rfl | rfl
        · exact one_mem_rootOfUnityTraceSet K
        · exact h_sqrt_mem_iff hm3
      · rw [Set.mem_singleton_iff.mp hu]; exact one_mem_rootOfUnityTraceSet K
    rwa [rootOfUnityTraceSet_eq_smallConjSet_inter_Ioo, Set.mem_inter_iff,
      mem_smallConjSet_iff_totallyReal] at hu_mem

private lemma prop_2_1_small {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) (hmsf : Squarefree m)
    (hm4 : m % 4 = 2 ∨ m % 4 = 3) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    rootOfUnityTraceSet K = {1, Real.sqrt m} ∧
      consecDiffSet K = {1, Real.sqrt m, 1 + Real.sqrt m} ∧
      sInf (salemTraceSet K) = 1 + Real.sqrt m ∧
      1 + Real.sqrt m ∈ salemTraceSet K := by
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
  have hU : rootOfUnityTraceSet K = {1, Real.sqrt m} := by
    have h := rootOfUnityTraceSet_eq_of_mod_four_ne_one hdeg hm2 hmsf hm4 hs2 hsR
    rwa [ite_eq_left_iff.mpr (fun h' ↦ absurd hm3 h')] at h
  have hgt1 : 1 < Real.sqrt m := by simpa using sqrt_nat_gt_of_sq_lt (m := m) (k := 1) (by omega)
  have hlt2 : Real.sqrt m < 2 := by simpa using sqrt_nat_lt_of_lt_sq (m := m) (k := 2) (by omega)
  have hfl : ⌊Real.sqrt m⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hgt1.le, by exact_mod_cast hlt2⟩
  have hF : consecDiffSet K = {1, Real.sqrt m, 1 + Real.sqrt m} := by
    simpa [hfl] using consecDiffSet_of_mod_four_ne_one hdeg hm2 hmsf hm4 hs2 hsR
  have hT_mem : 1 + Real.sqrt m ∈ salemTraceSet K := by
    rw [salemTraceSet_eq_diffSet_inter_Ioi (by omega)]
    exact ⟨consecDiffSet_subset_diffSet K (by rw [hF]; simp), Set.mem_Ioi.mpr (by linarith)⟩
  have hT_le : ∀ β ∈ salemTraceSet K, 1 + Real.sqrt m ≤ β := by
    intro β hβ
    rw [mem_salemTraceSet_iff, mem_smallConjSet_iff_totallyReal] at hβ
    obtain ⟨⟨_, z, rfl, hconj⟩, hgt2⟩ := hβ
    obtain ⟨hcoords, hval, hconj_val⟩ := int_coords_of_mod_four_ne_one hdeg hm2 hmsf hm4 hs2 hsR
    obtain ⟨a, b, rfl⟩ := hcoords z
    obtain ⟨σ, hσ⟩ := exists_ne_algebraMap_real_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
    have hσ_Ioo := hconj σ hσ
    rw [hconj_val σ hσ a b, Set.mem_Ioo] at hσ_Ioo
    rw [hval a b] at hgt2 ⊢
    have haR : (1 : ℝ) ≤ a := by
      exact_mod_cast (by exact_mod_cast (by linarith : (0 : ℝ) < a) : (0 : ℤ) < a)
    have hbR : (1 : ℝ) ≤ b := by
      have hbm : 0 < (b : ℝ) * Real.sqrt m := by linarith
      exact_mod_cast (by exact_mod_cast (mul_pos_iff_of_pos_right (by positivity :
        0 < Real.sqrt m)).mp hbm : (0 : ℤ) < b)
    nlinarith
  exact ⟨hU, hF, IsLeast.csInf_eq ⟨hT_mem, hT_le⟩, hT_mem⟩

/-- **Proposition 2.1 (`m = 2`)** (`main.tex:333-338`): for `K = ℚ(√2)`,
`U_K = {1, √2}` (`√2 = 2 cos(2π/8)`), `ℱ_K = {1, √2, 1 + √2}`, and `min T_K = 1 + √2`. -/
theorem prop_2_1_two {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {s : K} (hs2 : s ^ 2 = (2 : K))
    (hsR : algebraMap K ℝ s = Real.sqrt 2) :
    rootOfUnityTraceSet K = {1, Real.sqrt 2} ∧
      Real.sqrt 2 = 2 * Real.cos (2 * Real.pi / 8) ∧
      consecDiffSet K = {1, Real.sqrt 2, 1 + Real.sqrt 2} ∧
      sInf (salemTraceSet K) = 1 + Real.sqrt 2 ∧
      1 + Real.sqrt 2 ∈ salemTraceSet K := by
  have hcos : Real.sqrt 2 = 2 * Real.cos (2 * Real.pi / 8) := by
    rw [show (2 : ℝ) * Real.pi / 8 = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
  have h := prop_2_1_small hdeg le_rfl (by omega) Nat.prime_two.squarefree (Or.inl rfl)
    (by simpa using hs2) (by simpa using hsR)
  exact ⟨by simpa using h.1, hcos, by simpa using h.2.1, by simpa using h.2.2.1,
    by simpa using h.2.2.2⟩

/-- **Proposition 2.1 (`m = 3`)** (`main.tex:333, 340-343`): for `K = ℚ(√3)`,
`U_K = {1, √3}` (`√3 = 2 cos(2π/12)`), `ℱ_K = {1, √3, 1 + √3}`, and `min T_K = 1 + √3`. -/
theorem prop_2_1_three {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {s : K} (hs2 : s ^ 2 = (3 : K))
    (hsR : algebraMap K ℝ s = Real.sqrt 3) :
    rootOfUnityTraceSet K = {1, Real.sqrt 3} ∧
      Real.sqrt 3 = 2 * Real.cos (2 * Real.pi / 12) ∧
      consecDiffSet K = {1, Real.sqrt 3, 1 + Real.sqrt 3} ∧
      sInf (salemTraceSet K) = 1 + Real.sqrt 3 ∧
      1 + Real.sqrt 3 ∈ salemTraceSet K := by
  have hcos : Real.sqrt 3 = 2 * Real.cos (2 * Real.pi / 12) := by
    rw [show (2 : ℝ) * Real.pi / 12 = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring
  have h := prop_2_1_small hdeg (by omega) le_rfl Nat.prime_three.squarefree (Or.inr rfl)
    (by simpa using hs2) (by simpa using hsR)
  exact ⟨by simpa using h.1, hcos, by simpa using h.2.1, by simpa using h.2.2.1,
    by simpa using h.2.2.2⟩

/-- **Proposition 2.1 (`m ≥ 6`)** (`main.tex:333, 345-348`): for `K = ℚ(√m)` with `m ≥ 6`
squarefree and `m % 4 = 2 ∨ m % 4 = 3`, `U_K = {1}`,
`ℱ_K = {1, ⌊√m⌋ - 1 + √m, ⌊√m⌋ + √m}`, and `min T_K = ⌊√m⌋ - 1 + √m`. -/
theorem prop_2_1_ge_six {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm6 : 6 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 2 ∨ m % 4 = 3) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    rootOfUnityTraceSet K = {1} ∧
      consecDiffSet K =
        {1, (⌊Real.sqrt m⌋ : ℝ) - 1 + Real.sqrt m, (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m} ∧
      sInf (salemTraceSet K) = (⌊Real.sqrt m⌋ : ℝ) - 1 + Real.sqrt m ∧
      (⌊Real.sqrt m⌋ : ℝ) - 1 + Real.sqrt m ∈ salemTraceSet K := by
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg (by omega) hmsf hs2 hsR
  have hU : rootOfUnityTraceSet K = {1} := by
    have h := rootOfUnityTraceSet_eq_of_mod_four_ne_one hdeg (by omega) hmsf hm4 hs2 hsR
    rwa [ite_eq_right_iff.mpr (fun h' ↦ by omega)] at h
  have hF := consecDiffSet_of_mod_four_ne_one hdeg (by omega) hmsf hm4 hs2 hsR
  have hsqrt_gt2 := sqrt_nat_gt_of_sq_lt (m := m) (k := 2) (by omega)
  have hfl_ge2 : (2 : ℝ) ≤ (⌊Real.sqrt m⌋ : ℝ) := by
    exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast hsqrt_gt2.le) : 2 ≤ ⌊Real.sqrt m⌋)
  have hT := sInf_salemTraceSet_of_consecDiffSet_eq_triple (K := K) (by omega) hU
    (by linarith) (by linarith) hF
  exact ⟨hU, hF, hT.1, hT.2⟩

end Proposition2_1

section Proposition2_2

private lemma half_coords_of_mod_four_eq_one {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 1) {s : K} (hs2 : s ^ 2 = (m : K)) (hsR : algebraMap K ℝ s = Real.sqrt m) :
    let ω := NumberField.halfGen (quadratic_gen_minpoly_and_adjoin hdeg hm2 hmsf hs2 hsR).1
      (by omega : (m : ℤ) % 4 = 1)
    (∀ z : 𝓞 K, ∃ a b : ℤ, z = a • (1 : 𝓞 K) + b • ω) ∧
      (∀ a b : ℤ,
        algebraMap K ℝ ((a • (1 : 𝓞 K) + b • ω : 𝓞 K) : K) =
          (a : ℝ) + (b : ℝ) * ((1 + Real.sqrt m) / 2)) ∧
      (∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ → ∀ a b : ℤ,
        σ ((a • (1 : 𝓞 K) + b • ω : 𝓞 K) : K) =
          (a : ℝ) - (b : ℝ) * ((Real.sqrt m - 1) / 2)) := by
  obtain ⟨hminZ, hadj⟩ := quadratic_gen_minpoly_and_adjoin hdeg hm2 hmsf hs2 hsR
  have hm4Z : (m : ℤ) % 4 = 1 := by omega
  let ω := NumberField.halfGen hminZ hm4Z
  have hadjZ : Algebra.adjoin ℤ {ω} = (⊤ : Subalgebra ℤ (𝓞 K)) :=
    NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one hminZ hadj
      (Int.squarefree_natCast.mpr hmsf) hm4Z
  have hω2 : ω ^ 2 = algebraMap ℤ (𝓞 K) 1 * ω + algebraMap ℤ (𝓞 K) (-((1 - (m : ℤ)) / 4)) := by
    have hae := minpoly.aeval ℤ ω
    rw [NumberField.minpoly_halfGen hminZ hm4Z] at hae
    simp only [map_add, map_sub, map_pow, aeval_X, aeval_C] at hae
    rw [map_one, one_mul, map_neg]; linear_combination hae
  have hω_coe : (ω : K) = (1 + s) / 2 := NumberField.coe_halfGen hminZ hm4Z
  refine ⟨ringOfIntegers_adjoin_int_coords hω2 hadjZ, ?_, ?_⟩
  · intro a b
    rw [ringHom_int_linear (algebraMap K ℝ) a b ω, hω_coe, map_div₀, map_add, map_one, map_ofNat,
      hsR]
  · intro σ hσ a b
    have hσs := non_id_real_embedding_apply_gen hdeg hm2 hmsf hs2 hsR hσ
    rw [ringHom_int_linear σ a b ω, hω_coe, map_div₀, map_add, map_one, map_ofNat, hσs]; ring

/-- Explicit characterization of `pisotFieldSet K` when `K = ℚ(√m)` with `m ≥ 2` squarefree and
`m % 4 = 1` (`main.tex:358-377`). -/
theorem mem_pisotFieldSet_iff_of_mod_four_eq_one {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m)
    (hmsf : Squarefree m) (hm4 : m % 4 = 1) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) {θ : ℝ} :
    θ ∈ pisotFieldSet K ↔
      ∃ b : ℕ, 1 ≤ b ∧
        (θ = (⌊(b : ℝ) * (Real.sqrt m - 1) / 2⌋ : ℝ) + (b : ℝ) * (1 + Real.sqrt m) / 2 ∨
         θ = (⌊(b : ℝ) * (Real.sqrt m - 1) / 2⌋ : ℝ) + (b : ℝ) * (1 + Real.sqrt m) / 2 + 1) := by
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
  obtain ⟨hcoords, hval, hconj_val⟩ := half_coords_of_mod_four_eq_one hdeg hm2 hmsf hm4 hs2 hsR
  have hm5 : 5 ≤ m := by omega
  have hsqrt5 : 2 < Real.sqrt m := by
    simpa using sqrt_nat_gt_of_sq_lt (m := m) (k := 2) (by omega)
  have hbase := mem_pisotFieldSet_iff_of_basis (by linarith : 1 < (1 + Real.sqrt m) / 2)
    (by linarith : 0 ≤ (Real.sqrt m - 1) / 2)
    (irrational_half_sub_one_of_irrational (irrational_sqrt_of_two_le_of_squarefree hm2 hmsf))
    hcoords hval hconj_val (exists_ne_algebraMap_real_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR)
    (θ := θ)
  convert hbase using 4 with b
  ring_nf

/-- Explicit formula for the canonical sequence `pisotSeq K` when `K = ℚ(√m)` with `m ≥ 2`
squarefree and `m % 4 = 1` (`main.tex:358-377`). -/
theorem pisotSeq_of_mod_four_eq_one {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 1) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) (k : ℕ) :
    pisotSeq K (2 * k) =
        (⌊((k + 1 : ℕ) : ℝ) * (Real.sqrt m - 1) / 2⌋ : ℝ) +
          ((k + 1 : ℕ) : ℝ) * (1 + Real.sqrt m) / 2 ∧
      pisotSeq K (2 * k + 1) =
        (⌊((k + 1 : ℕ) : ℝ) * (Real.sqrt m - 1) / 2⌋ : ℝ) +
          ((k + 1 : ℕ) : ℝ) * (1 + Real.sqrt m) / 2 + 1 := by
  have hm5 : 5 ≤ m := by omega
  have hsqrt5 : 2 < Real.sqrt m := by
    simpa using sqrt_nat_gt_of_sq_lt (m := m) (k := 2) (by omega)
  have h := pisotSeq_of_basis (K := K) (x := (1 + Real.sqrt m) / 2) (y := (Real.sqrt m - 1) / 2)
    (by linarith) (by linarith) (fun θ ↦ by
      rw [mem_pisotFieldSet_iff_of_mod_four_eq_one hdeg hm2 hmsf hm4 hs2 hsR]
      refine exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
      simp only [mul_div_assoc]) k
  simpa only [mul_div_assoc] using h

/-- Unified explicit three-element formula for `consecDiffSet K` when `K = ℚ(√m)` with `m ≥ 2`
squarefree and `m % 4 = 1`. -/
theorem consecDiffSet_of_mod_four_eq_one {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 1) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    consecDiffSet K =
      {1, (2 * (⌊(Real.sqrt m - 1) / 2⌋ : ℝ) - 1 + Real.sqrt m) / 2,
        (2 * (⌊(Real.sqrt m - 1) / 2⌋ : ℝ) + 1 + Real.sqrt m) / 2} := by
  have h := consecDiffSet_of_basis (K := K) (x := (1 + Real.sqrt m) / 2)
    (y := (Real.sqrt m - 1) / 2)
    (irrational_half_sub_one_of_irrational (irrational_sqrt_of_two_le_of_squarefree hm2 hmsf))
    (fun k ↦ by
      have hk := pisotSeq_of_mod_four_eq_one hdeg hm2 hmsf hm4 hs2 hsR k
      simpa only [mul_div_assoc] using hk)
  rw [h]; congr 3 <;> ring

private lemma two_mul_floor_half_sub_one_of_even {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (heven : Even ⌊Real.sqrt m⌋) :
    2 * (⌊(Real.sqrt m - 1) / 2⌋ : ℝ) = (⌊Real.sqrt m⌋ : ℝ) - 2 := by
  rcases heven with ⟨r, hr⟩
  have hlt_sqrt := floor_lt_self_of_irrational (irrational_sqrt_of_two_le_of_squarefree hm2 hmsf)
  have hlt1 := Int.lt_floor_add_one (Real.sqrt m)
  rw [hr] at hlt_sqrt hlt1; push_cast at hlt_sqrt hlt1
  have hfl : ⌊(Real.sqrt m - 1) / 2⌋ = r - 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl, hr]; push_cast; ring

private lemma two_mul_floor_half_sub_one_of_odd {m : ℕ} (hodd : Odd ⌊Real.sqrt m⌋) :
    2 * (⌊(Real.sqrt m - 1) / 2⌋ : ℝ) = (⌊Real.sqrt m⌋ : ℝ) - 1 := by
  rcases hodd with ⟨r, hr⟩
  have hle_sqrt := Int.floor_le (Real.sqrt m)
  have hlt1 := Int.lt_floor_add_one (Real.sqrt m)
  rw [hr] at hle_sqrt hlt1; push_cast at hle_sqrt hlt1
  have hfl : ⌊(Real.sqrt m - 1) / 2⌋ = r := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl, hr]; push_cast; ring

private lemma mem_rootOfUnityTraceSet_cases_of_mod_four_eq_one {K : Type*} [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] [Algebra K ℝ] (hdeg : Module.finrank ℚ K = 2)
    {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m) (hm4 : m % 4 = 1) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) {u : ℝ} (hu : u ∈ rootOfUnityTraceSet K) :
    u = 1 ∨ (Real.sqrt m < 3 ∧ (u = (-1 + Real.sqrt m) / 2 ∨ u = (1 + Real.sqrt m) / 2)) := by
  rw [rootOfUnityTraceSet_eq_smallConjSet_inter_Ioo, Set.mem_inter_iff,
    mem_smallConjSet_iff_totallyReal] at hu
  obtain ⟨⟨_, z, rfl, hconj⟩, hu_pos, hu_lt2⟩ := hu
  obtain ⟨hcoords, hval, hconj_val⟩ := half_coords_of_mod_four_eq_one hdeg hm2 hmsf hm4 hs2 hsR
  obtain ⟨σ, hσ⟩ := exists_ne_algebraMap_real_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
  obtain ⟨a, b, rfl⟩ := hcoords z
  have hσ_Ioo := hconj σ hσ
  rw [hconj_val σ hσ a b, Set.mem_Ioo] at hσ_Ioo
  rw [hval a b] at hu_pos hu_lt2 ⊢
  have hm5 : 5 ≤ m := by omega
  have hsqrt5 : (2 : ℝ) < Real.sqrt m := by
    simpa using sqrt_nat_gt_of_sq_lt (m := m) (k := 2) (by omega)
  set A : ℤ := 2 * a + b
  have hA_plus : 0 < (A : ℝ) + (b : ℝ) * Real.sqrt m ∧ (A : ℝ) + (b : ℝ) * Real.sqrt m < 4 := by
    push_cast [A]; constructor <;> linarith
  have hA_minus : -4 < (A : ℝ) - (b : ℝ) * Real.sqrt m ∧
      (A : ℝ) - (b : ℝ) * Real.sqrt m < 4 := by push_cast [A]; constructor <;> linarith
  have hA_bounds : -2 < A ∧ A < 4 :=
    ⟨by exact_mod_cast (by linarith : (-2 : ℝ) < A),
     by exact_mod_cast (by linarith : (A : ℝ) < 4)⟩
  have hA_le3 : (A : ℝ) ≤ 3 := by exact_mod_cast (by omega : A ≤ 3)
  have hA_ge_neg1 : (-1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : -1 ≤ A)
  have hb_ge0 : 0 ≤ b := by
    by_contra! hb_neg
    have hb_le : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
    have hbm : (b : ℝ) * Real.sqrt m ≤ -Real.sqrt m := by nlinarith
    linarith
  have hb_le1 : b ≤ 1 := by
    by_contra! hb2
    have hb_ge : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
    have hbm : 2 * Real.sqrt m ≤ (b : ℝ) * Real.sqrt m := by nlinarith
    linarith
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · left
    have ha1 : a = 1 := by
      have : (0 : ℤ) < a ∧ a < 2 := ⟨by exact_mod_cast (by linarith [hA_plus.1] : (0 : ℝ) < a),
        by exact_mod_cast (by linarith [hA_plus.2] : (a : ℝ) < 2)⟩
      omega
    subst ha1; norm_num
  · right; rcases (by omega : A = -1 ∨ A = 1 ∨ A = 3) with hA | hA | hA
    · have ha : a = -1 := by omega
      subst ha; rw [hA] at hA_minus; push_cast at hA_minus ⊢
      exact ⟨by linarith, Or.inl (by ring)⟩
    · have ha : a = 0 := by omega
      subst ha; rw [hA] at hA_plus; push_cast at hA_plus ⊢
      exact ⟨by linarith, Or.inr (by ring)⟩
    · exfalso; rw [hA] at hA_plus; push_cast at hA_plus; linarith

private lemma sqrt_five_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 :=
  ⟨by simpa using sqrt_nat_gt_of_sq_lt (m := 5) (k := 2) (by norm_num),
   by simpa using sqrt_nat_lt_of_lt_sq (m := 5) (k := 3) (by norm_num)⟩

private lemma floor_sqrt_five : ⌊Real.sqrt (5 : ℕ)⌋ = 2 := Int.floor_eq_iff.mpr
  ⟨by norm_num; exact sqrt_five_bounds.1.le, by norm_num; exact sqrt_five_bounds.2⟩

private lemma thirteen_le_of_mod_four_eq_one {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 1) (hm5 : m ≠ 5) : 13 ≤ m ∧ (3 : ℝ) < Real.sqrt m := by
  have hnot9 : m ≠ 9 := by rintro rfl; exact absurd (hmsf 3 (by norm_num)) (by decide)
  have hm13 : 13 ≤ m := by omega
  exact ⟨hm13, by simpa using sqrt_nat_gt_of_sq_lt (m := m) (k := 3) (by omega)⟩

private lemma rootOfUnityTraceSet_eq_singleton_of_mod_four_eq_one_of_ne_five {K : Type*} [Field K]
    [NumberField K] [Algebra K ℝ] (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m)
    (hmsf : Squarefree m) (hm4 : m % 4 = 1) (hm5 : m ≠ 5) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    rootOfUnityTraceSet K = {1} := by
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
  obtain ⟨_, hsqrt3⟩ := thirteen_le_of_mod_four_eq_one hm2 hmsf hm4 hm5
  ext u; simp only [Set.mem_singleton_iff]; constructor
  · intro hu
    rcases mem_rootOfUnityTraceSet_cases_of_mod_four_eq_one hdeg hm2 hmsf hm4 hs2 hsR hu with
      rfl | ⟨hlt3, _⟩
    · rfl
    · exact absurd hlt3 (not_lt.mpr hsqrt3.le)
  · rintro rfl; exact one_mem_rootOfUnityTraceSet K

/-- **Proposition 2.2 (`Even ⌊√m⌋`, `2 < ⌊√m⌋`)** (`main.tex:361-366`): for `K = ℚ(√m)` with
`m ≥ 2` squarefree, `m % 4 = 1`, `Even ⌊√m⌋`, and `2 < ⌊√m⌋`, we have `U_K = {1}`,
`ℱ_K = {1, (-3 + ⌊√m⌋ + √m) / 2, (-1 + ⌊√m⌋ + √m) / 2}`, and
`min T_K = (-3 + ⌊√m⌋ + √m) / 2`. -/
theorem prop_2_2_even {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 1) (heven : Even ⌊Real.sqrt m⌋) (hgt2 : 2 < ⌊Real.sqrt m⌋)
    {s : K} (hs2 : s ^ 2 = (m : K)) (hsR : algebraMap K ℝ s = Real.sqrt m) :
    rootOfUnityTraceSet K = {1} ∧
      consecDiffSet K =
        {1, (-3 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2,
          (-1 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2} ∧
      sInf (salemTraceSet K) = (-3 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2 ∧
      (-3 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2 ∈ salemTraceSet K := by
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
  have hfl_ge4 : 4 ≤ ⌊Real.sqrt m⌋ := by rcases heven with ⟨r, hr⟩; omega
  have hm5 : m ≠ 5 := by rintro rfl; rw [floor_sqrt_five] at hgt2; omega
  have hU := rootOfUnityTraceSet_eq_singleton_of_mod_four_eq_one_of_ne_five
    hdeg hm2 hmsf hm4 hm5 hs2 hsR
  have hF : consecDiffSet K =
      {1, (-3 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2,
        (-1 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2} := by
    have h := consecDiffSet_of_mod_four_eq_one hdeg hm2 hmsf hm4 hs2 hsR
    rw [two_mul_floor_half_sub_one_of_even hm2 hmsf heven] at h
    rw [h]; congr 3 <;> ring
  have hfl_ge4R : (4 : ℝ) ≤ (⌊Real.sqrt m⌋ : ℝ) := by exact_mod_cast hfl_ge4
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt m := hfl_ge4R.trans (Int.floor_le _)
  have hT := sInf_salemTraceSet_of_consecDiffSet_eq_triple (K := K) (by omega) hU
    (by linarith) (by linarith) hF
  exact ⟨hU, hF, hT.1, hT.2⟩

/-- **Proposition 2.2 (`m = 5`)** (`main.tex:368-370`): for `K = ℚ(√5)`,
`U_K = {(-1 + √5) / 2, 1, (1 + √5) / 2}`, with `(-1 + √5) / 2 = 2 cos(2π/5)`,
`(1 + √5) / 2 = 2 cos(2π/10)`, and `ℱ_K = U_K`. -/
theorem prop_2_2_five {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {s : K} (hs2 : s ^ 2 = (5 : K))
    (hsR : algebraMap K ℝ s = Real.sqrt 5) :
    rootOfUnityTraceSet K = {(-1 + Real.sqrt 5) / 2, 1, (1 + Real.sqrt 5) / 2} ∧
      (-1 + Real.sqrt 5) / 2 = 2 * Real.cos (2 * Real.pi / 5) ∧
      (1 + Real.sqrt 5) / 2 = 2 * Real.cos (2 * Real.pi / 10) ∧
      consecDiffSet K = rootOfUnityTraceSet K := by
  have hmsf : Squarefree 5 := (by decide : Nat.Prime 5).squarefree
  have hs2' : s ^ 2 = ((5 : ℕ) : K) := by simpa using hs2
  have hsR' : algebraMap K ℝ s = Real.sqrt (5 : ℕ) := by simpa using hsR
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg (by omega) hmsf hs2' hsR'
  have hcos1 : (-1 + Real.sqrt 5) / 2 = 2 * Real.cos (2 * Real.pi / 5) := by
    rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq5]; ring
  have hcos2 : (1 + Real.sqrt 5) / 2 = 2 * Real.cos (2 * Real.pi / 10) := by
    rw [show (2 : ℝ) * Real.pi / 10 = Real.pi / 5 by ring, Real.cos_pi_div_five]; ring
  obtain ⟨hsqrt5_gt2, hsqrt5_lt3⟩ := sqrt_five_bounds
  have hfl_half5 : ⌊(Real.sqrt 5 - 1) / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hF : consecDiffSet K = {1, (-1 + Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2} := by
    simpa [hfl_half5] using consecDiffSet_of_mod_four_eq_one hdeg (by omega) hmsf rfl hs2' hsR'
  have hU_sub_F : rootOfUnityTraceSet K ⊆ consecDiffSet K := fun u hu ↦ by
    rw [hF]
    rcases mem_rootOfUnityTraceSet_cases_of_mod_four_eq_one hdeg (by omega) hmsf rfl hs2' hsR' hu
      with rfl | ⟨_, rfl | rfl⟩ <;> simp
  have hF_sub_U : consecDiffSet K ⊆ rootOfUnityTraceSet K := fun u hu ↦
    consecDiffSet_inter_Ioo_subset_rootOfUnityTraceSet (by omega) ⟨hu, by
      rw [hF] at hu; rcases hu with rfl | rfl | rfl <;> refine ⟨by linarith, by linarith⟩⟩
  have hF_eq_U : consecDiffSet K = rootOfUnityTraceSet K := Set.Subset.antisymm hF_sub_U hU_sub_F
  have hU_eq : rootOfUnityTraceSet K = {(-1 + Real.sqrt 5) / 2, 1, (1 + Real.sqrt 5) / 2} := by
    rw [← hF_eq_U, hF]; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨hU_eq, hcos1, hcos2, hF_eq_U⟩

/-- **Minimal Salem trace in `ℚ(√5)`** (`main.tex:381-382`):
`sInf (salemTraceSet ℚ(√5)) = (3 + √5) / 2` and `(3 + √5) / 2 ∈ salemTraceSet ℚ(√5)`. -/
theorem min_salemTraceSet_sqrt_five {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {s : K} (hs2 : s ^ 2 = (5 : K))
    (hsR : algebraMap K ℝ s = Real.sqrt 5) :
    sInf (salemTraceSet K) = (3 + Real.sqrt 5) / 2 ∧
      (3 + Real.sqrt 5) / 2 ∈ salemTraceSet K := by
  have hmsf : Squarefree 5 := (by decide : Nat.Prime 5).squarefree
  have hs2' : s ^ 2 = ((5 : ℕ) : K) := by simpa using hs2
  have hsR' : algebraMap K ℝ s = Real.sqrt (5 : ℕ) := by simpa using hsR
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg (by omega) hmsf hs2' hsR'
  obtain ⟨hcoords, hval, hconj_val⟩ :=
    half_coords_of_mod_four_eq_one hdeg (by omega) hmsf rfl hs2' hsR'
  obtain ⟨σ, hσ⟩ := exists_ne_algebraMap_real_of_sq_eq_natCast hdeg (by omega) hmsf hs2' hsR'
  obtain ⟨hsqrt5_gt2, hsqrt5_lt3⟩ := sqrt_five_bounds
  let ω := NumberField.halfGen (quadratic_gen_minpoly_and_adjoin hdeg (by omega) hmsf hs2' hsR').1
    (by decide : (5 : ℤ) % 4 = 1)
  let z₀ : 𝓞 K := (1 : ℤ) • (1 : 𝓞 K) + (1 : ℤ) • ω
  have hT_mem : (3 + Real.sqrt 5) / 2 ∈ salemTraceSet K := by
    rw [mem_salemTraceSet_iff, mem_smallConjSet_iff_totallyReal]
    have hz₀_val : algebraMap K ℝ (z₀ : K) = (3 + Real.sqrt 5) / 2 := by
      have h := hval 1 1; change algebraMap K ℝ (z₀ : K) = _ at h; rw [h]; norm_num; ring
    refine ⟨⟨by linarith, z₀, hz₀_val, fun σ' hσ' ↦ ?_⟩, by linarith⟩
    have hconj := hconj_val σ' hσ' 1 1
    change σ' (z₀ : K) = _ at hconj; rw [hconj, Set.mem_Ioo]; norm_num; constructor <;> linarith
  have hT_le : ∀ β ∈ salemTraceSet K, (3 + Real.sqrt 5) / 2 ≤ β := by
    intro β hβ
    rw [mem_salemTraceSet_iff, mem_smallConjSet_iff_totallyReal] at hβ
    obtain ⟨⟨_, z, rfl, hconj⟩, hgt2⟩ := hβ
    obtain ⟨a, b, rfl⟩ := hcoords z
    have hσ_Ioo := hconj σ hσ
    rw [hconj_val σ hσ a b, Set.mem_Ioo] at hσ_Ioo
    rw [hval a b] at hgt2 ⊢; norm_num at hgt2 hσ_Ioo ⊢
    set A : ℤ := 2 * a + b
    have hA_plus : 4 < (A : ℝ) + (b : ℝ) * Real.sqrt 5 := by push_cast [A]; linarith
    have hA_minus : -4 < (A : ℝ) - (b : ℝ) * Real.sqrt 5 ∧
        (A : ℝ) - (b : ℝ) * Real.sqrt 5 < 4 := by push_cast [A]; constructor <;> linarith
    have hA1 : 1 ≤ A := by
      have : (0 : ℤ) < A := by exact_mod_cast (by linarith : (0 : ℝ) < (A : ℝ))
      omega
    have hb1 : 1 ≤ b := by
      have h0 : 0 < (b : ℝ) * Real.sqrt 5 := by linarith
      have : (0 : ℤ) < b := by
        exact_mod_cast (mul_pos_iff_of_pos_right (by positivity : 0 < Real.sqrt 5)).mp h0
      omega
    rw [show (a : ℝ) + (b : ℝ) * ((1 + Real.sqrt 5) / 2) =
      ((A : ℝ) + (b : ℝ) * Real.sqrt 5) / 2 by push_cast [A]; ring]
    rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
    · rcases (by omega : A = 1 ∨ 3 ≤ A) with hA | hA
      · exfalso; rw [hA] at hA_plus; push_cast at hA_plus; linarith
      · have : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        push_cast; linarith
    · have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
      nlinarith
  exact ⟨IsLeast.csInf_eq ⟨hT_mem, hT_le⟩, hT_mem⟩

/-- **Proposition 2.2 (`Odd ⌊√m⌋`)** (`main.tex:373-377`): for `K = ℚ(√m)` with `m ≥ 2`
squarefree, `m % 4 = 1`, and `Odd ⌊√m⌋`, we have `U_K = {1}`,
`ℱ_K = {1, (-2 + ⌊√m⌋ + √m) / 2, (⌊√m⌋ + √m) / 2}`, and
`min T_K = (-2 + ⌊√m⌋ + √m) / 2`. -/
theorem prop_2_2_odd {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m) (hmsf : Squarefree m)
    (hm4 : m % 4 = 1) (hodd : Odd ⌊Real.sqrt m⌋) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    rootOfUnityTraceSet K = {1} ∧
      consecDiffSet K =
        {1, (-2 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2,
          ((⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2} ∧
      sInf (salemTraceSet K) = (-2 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2 ∧
      (-2 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2 ∈ salemTraceSet K := by
  let _ : NumberField.IsTotallyReal K :=
    isTotallyReal_of_sq_eq_natCast hdeg hm2 hmsf hs2 hsR
  have hm5 : m ≠ 5 := by
    rintro rfl; rw [floor_sqrt_five] at hodd; exact absurd hodd (by decide)
  have hU := rootOfUnityTraceSet_eq_singleton_of_mod_four_eq_one_of_ne_five
    hdeg hm2 hmsf hm4 hm5 hs2 hsR
  have hF : consecDiffSet K =
      {1, (-2 + (⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2,
        ((⌊Real.sqrt m⌋ : ℝ) + Real.sqrt m) / 2} := by
    have h := consecDiffSet_of_mod_four_eq_one hdeg hm2 hmsf hm4 hs2 hsR
    rw [two_mul_floor_half_sub_one_of_odd hodd] at h
    rw [h]; congr 3 <;> ring
  obtain ⟨hm13, hsqrt3⟩ := thirteen_le_of_mod_four_eq_one hm2 hmsf hm4 hm5
  have hfl_ge3R : (3 : ℝ) ≤ (⌊Real.sqrt m⌋ : ℝ) := by
    exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast hsqrt3.le) : 3 ≤ ⌊Real.sqrt m⌋)
  have hT := sInf_salemTraceSet_of_consecDiffSet_eq_triple (K := K) (by omega) hU
    (by linarith) (by linarith) hF
  exact ⟨hU, hF, hT.1, hT.2⟩

end Proposition2_2

section MinimalQuadraticSalemTrace

/-- **Equality in `min_salemTraceSet_real_quadratic`**: on `K = ℚ(√13)`,
`sInf (salemTraceSet K) = (1 + √13) / 2` and `(1 + √13) / 2 ∈ salemTraceSet K`. -/
theorem sInf_salemTraceSet_sqrt_thirteen :
    let K : Type := ℚ⟮Real.sqrt 13⟯
    NumberField.IsTotallyReal K ∧ Module.finrank ℚ K = 2 ∧
      sInf (salemTraceSet K) = (1 + Real.sqrt 13) / 2 ∧
      (1 + Real.sqrt 13) / 2 ∈ salemTraceSet K := by
  have hmsf13 : Squarefree 13 := (by decide : Nat.Prime 13).squarefree
  obtain ⟨hnf, hfr, hs2, hsR⟩ :=
    adjoin_sqrt_spec (Real.sqrt 13) 13 (by omega) hmsf13 (by norm_num)
  let _ : NumberField ℚ⟮Real.sqrt 13⟯ := hnf
  have htr : NumberField.IsTotallyReal ℚ⟮Real.sqrt 13⟯ :=
    isTotallyReal_of_sq_eq_natCast hfr (by omega) hmsf13 hs2 hsR
  have hfl13 : ⌊Real.sqrt (13 : ℕ)⌋ = 3 := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast (sqrt_nat_gt_of_sq_lt (m := 13) (k := 3) (by norm_num)).le,
     by exact_mod_cast sqrt_nat_lt_of_lt_sq (m := 13) (k := 4) (by norm_num)⟩
  have h22 := prop_2_2_odd hfr (by omega) hmsf13 rfl (by rw [hfl13]; decide) hs2 hsR
  have hval : (-2 + (⌊Real.sqrt (13 : ℕ)⌋ : ℝ) + Real.sqrt (13 : ℕ)) / 2 =
      (1 + Real.sqrt 13) / 2 := by rw [hfl13]; norm_num
  exact ⟨htr, hfr, h22.2.2.1.trans hval, hval ▸ h22.2.2.2⟩

/-- The algebraic integer `(1 + √13) / 2` is a degree-`2` Salem trace number
(`main.tex:385-389`). -/
theorem isSalemTrace_one_add_sqrt_thirteen_div_two :
    IsSalemTrace ((1 + Real.sqrt 13) / 2) ∧
      (minpoly ℚ ((1 + Real.sqrt 13) / 2)).natDegree = 2 := by
  have hmsf13 : Squarefree 13 := (by decide : Nat.Prime 13).squarefree
  obtain ⟨hnf, _, _, _⟩ := adjoin_sqrt_spec (Real.sqrt 13) 13 (by omega) hmsf13 (by norm_num)
  let _ : NumberField ℚ⟮Real.sqrt 13⟯ := hnf
  obtain ⟨_, hfr, _, hmem⟩ := sInf_salemTraceSet_sqrt_thirteen
  have hnat := natDegree_of_mem_salemTraceSet (by omega) hmem
  exact ⟨hnat.1, hnat.2.trans hfr⟩

private lemma le_sInf_salemTraceSet_of_sq_eq_natCast {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hdeg : Module.finrank ℚ K = 2) {m : ℕ} (hm2 : 2 ≤ m)
    (hmsf : Squarefree m) {s : K} (hs2 : s ^ 2 = (m : K))
    (hsR : algebraMap K ℝ s = Real.sqrt m) :
    (1 + Real.sqrt 13) / 2 ≤ sInf (salemTraceSet K) := by
  have hsqrt13_lt4 : Real.sqrt 13 < 4 := by
    simpa using sqrt_nat_lt_of_lt_sq (m := 13) (k := 4) (by norm_num)
  have hsqrt13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with
      hm0 | hm1 | hm23 | hm23
  · exfalso; exact absurd (hmsf 2 (by simpa [sq] using Nat.dvd_of_mod_eq_zero hm0)) (by decide)
  · by_cases hm5 : m = 5
    · rw [hm5] at hs2 hsR
      rw [(min_salemTraceSet_sqrt_five hdeg (by simpa using hs2) (by simpa using hsR)).1]
      have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h1_lt_sqrt5 : 1 < Real.sqrt 5 := by
        simpa using sqrt_nat_gt_of_sq_lt (m := 5) (k := 1) (by norm_num)
      nlinarith [Real.sqrt_nonneg 13]
    · obtain ⟨hm13, hsqrt3⟩ := thirteen_le_of_mod_four_eq_one hm2 hmsf hm1 hm5
      have hsqrt13_le_m : Real.sqrt 13 ≤ Real.sqrt m :=
        Real.sqrt_le_sqrt (by exact_mod_cast hm13)
      rcases Int.even_or_odd ⌊Real.sqrt m⌋ with heven | hodd
      · have hfl_gt2 : 2 < ⌊Real.sqrt m⌋ := lt_of_lt_of_le (by decide : (2 : ℤ) < 3)
          (Int.le_floor.mpr (by exact_mod_cast hsqrt3.le))
        have hfl_ge4 : (4 : ℝ) ≤ (⌊Real.sqrt m⌋ : ℝ) := by
          exact_mod_cast (by rcases heven with ⟨r, hr⟩; omega : 4 ≤ ⌊Real.sqrt m⌋)
        rw [(prop_2_2_even hdeg hm2 hmsf hm1 heven hfl_gt2 hs2 hsR).2.2.1]; linarith
      · have hfl_ge3 : (3 : ℝ) ≤ (⌊Real.sqrt m⌋ : ℝ) := by
          exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast hsqrt3.le) : 3 ≤ ⌊Real.sqrt m⌋)
        rw [(prop_2_2_odd hdeg hm2 hmsf hm1 hodd hs2 hsR).2.2.1]; linarith
  all_goals
    by_cases hm2_eq : m = 2
    · rw [hm2_eq] at hs2 hsR
      rw [(prop_2_1_two hdeg (by simpa using hs2) (by simpa using hsR)).2.2.2.1]
      nlinarith [Real.one_lt_sqrt_two, Real.sqrt_nonneg 13]
    · by_cases hm3_eq : m = 3
      · rw [hm3_eq] at hs2 hsR
        rw [(prop_2_1_three hdeg (by simpa using hs2) (by simpa using hsR)).2.2.2.1]
        have hsqrt2_lt_3 : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
        nlinarith [Real.one_lt_sqrt_two, Real.sqrt_nonneg 13]
      · have hm6 : 6 ≤ m := by omega
        have hm4' : m % 4 = 2 ∨ m % 4 = 3 := by omega
        rw [(prop_2_1_ge_six hdeg hm6 hmsf hm4' hs2 hsR).2.2.1]
        have hsqrt2_lt_m : Real.sqrt 2 ≤ Real.sqrt m :=
          Real.sqrt_le_sqrt (by exact_mod_cast hm2)
        have hfl_ge2R : (2 : ℝ) ≤ (⌊Real.sqrt m⌋ : ℝ) := by
          exact_mod_cast Int.le_floor.mpr
            (by exact_mod_cast (sqrt_nat_gt_of_sq_lt (m := m) (k := 2) (by omega)).le)
        nlinarith [Real.one_lt_sqrt_two, Real.sqrt_nonneg 13]

/-- **Minimal quadratic Salem trace (`main.tex:381-386`)**: for any real quadratic number field
`K` (`Module.finrank ℚ K = 2`) and any `β ∈ salemTraceSet K`, we have `(1 + √13) / 2 ≤ β`. -/
theorem min_salemTraceSet_real_quadratic {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hdeg : Module.finrank ℚ K = 2)
    {β : ℝ} (hβ : β ∈ salemTraceSet K) :
    (1 + Real.sqrt 13) / 2 ≤ β := by
  obtain ⟨θ, d, hmin, hadj, hsf⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hdeg
  have hθ2 : (θ : K) ^ 2 = (d : K) := by
    simpa [algebraMap_int_eq, eq_intCast] using NumberField.coe_gen_sq hmin
  have hθR2 : (algebraMap K ℝ (θ : K)) ^ 2 = (d : ℝ) := by
    have h := congrArg (algebraMap K ℝ) hθ2; simpa [map_pow, map_intCast] using h
  have hd_nn : 0 ≤ d := by exact_mod_cast (hθR2 ▸ sq_nonneg _ : (0 : ℝ) ≤ d)
  have hd_ne0 : d ≠ 0 := hsf.ne_zero
  have hd_ne1 : d ≠ 1 := fun h1 ↦
    NumberField.not_isSquare_radicand hmin (by rw [h1]; exact IsSquare.one)
  let m : ℕ := d.toNat
  have hm_eq : (m : ℤ) = d := Int.toNat_of_nonneg hd_nn
  have hmsf : Squarefree m := Int.squarefree_natCast.mp (hm_eq.symm ▸ hsf)
  let s : K := if 0 ≤ algebraMap K ℝ (θ : K) then (θ : K) else -(θ : K)
  have hs2 : s ^ 2 = (m : K) := by
    have hmK : (m : K) = (d : K) := by exact_mod_cast hm_eq
    rw [hmK]; dsimp only [s]; split_ifs <;> simp [hθ2]
  have hsR_nn : 0 ≤ algebraMap K ℝ s := by
    dsimp only [s]; split_ifs with h
    · exact h
    · rw [map_neg]; linarith
  have hsR : algebraMap K ℝ s = Real.sqrt m := by
    symm; rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hsR_nn, ← sq, ← map_pow, hs2,
      map_natCast]
  exact (le_sInf_salemTraceSet_of_sq_eq_natCast hdeg (by omega) hmsf hs2 hsR).trans
    (sInf_salemTraceSet_le hβ)

private lemma quartic_salem_poly_factors :
    (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℝ[X]) =
      (X ^ 2 - C ((1 + Real.sqrt 13) / 2) * X + 1) *
        (X ^ 2 - C ((1 - Real.sqrt 13) / 2) * X + 1) := by
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hC_sum : C ((1 + Real.sqrt 13) / 2) + C ((1 - Real.sqrt 13) / 2) = (1 : ℝ[X]) := by
    rw [← map_add, show (1 + Real.sqrt 13) / 2 + (1 - Real.sqrt 13) / 2 = (1 : ℝ) by ring,
      map_one]
  have hC_mul : C ((1 + Real.sqrt 13) / 2) * C ((1 - Real.sqrt 13) / 2) = (-3 : ℝ[X]) := by
    rw [← map_mul, show ((1 + Real.sqrt 13) / 2) * ((1 - Real.sqrt 13) / 2) = (-3 : ℝ) by
      ring_nf; rw [hsq13]; ring, map_neg, map_ofNat]
  calc (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℝ[X])
      = X ^ 4 - (C ((1 + Real.sqrt 13) / 2) + C ((1 - Real.sqrt 13) / 2)) * X ^ 3 +
          (2 + C ((1 + Real.sqrt 13) / 2) * C ((1 - Real.sqrt 13) / 2)) * X ^ 2 -
          (C ((1 + Real.sqrt 13) / 2) + C ((1 - Real.sqrt 13) / 2)) * X + 1 := by
          rw [hC_sum, hC_mul]; ring
    _ = (X ^ 2 - C ((1 + Real.sqrt 13) / 2) * X + 1) *
          (X ^ 2 - C ((1 - Real.sqrt 13) / 2) * X + 1) := by ring

/-- **Smallest quartic Salem trace and defining equation (`main.tex:387-389`)**:
1. Every quartic Salem number `τ₀` satisfies `(1 + √13) / 2 ≤ τ₀ + τ₀⁻¹`.
2. Equality is achieved by the smallest quartic Salem number `τ₀`, which satisfies
   `τ₀ + τ₀⁻¹ = (1 + √13) / 2` and `minpoly ℚ τ₀ = X ^ 4 - X ^ 3 - X ^ 2 - X + 1`. -/
theorem smallest_quartic_salem_equation :
    (∀ τ₀ : ℝ, Real.IsSalem τ₀ → (minpoly ℚ τ₀).natDegree = 4 →
      (1 + Real.sqrt 13) / 2 ≤ τ₀ + τ₀⁻¹) ∧
    (∃ τ₀ : ℝ, Real.IsSalem τ₀ ∧ (minpoly ℚ τ₀).natDegree = 4 ∧
      τ₀ + τ₀⁻¹ = (1 + Real.sqrt 13) / 2 ∧
      τ₀ ^ 4 - τ₀ ^ 3 - τ₀ ^ 2 - τ₀ + 1 = 0 ∧
      minpoly ℚ τ₀ = X ^ 4 - X ^ 3 - X ^ 2 - X + 1 ∧
      ∀ τ : ℝ, Real.IsSalem τ → (minpoly ℚ τ).natDegree = 4 → τ₀ ≤ τ) := by
  have hbound : ∀ τ₀ : ℝ, Real.IsSalem τ₀ → (minpoly ℚ τ₀).natDegree = 4 →
      (1 + Real.sqrt 13) / 2 ≤ τ₀ + τ₀⁻¹ := by
    intro τ₀ hτ hdeg
    have hpow := lemma_3_3_salem_pow_trace (n := 1) (d := 2) hτ (by simpa using hdeg) le_rfl
    have hpow1 : τ₀ ^ 1 + (τ₀ ^ 1)⁻¹ = τ₀ + τ₀⁻¹ := by simp
    rw [hpow1] at hpow
    obtain ⟨_, _, hβ_salem, hβ_deg, hconjs⟩ := hpow
    set β : ℝ := τ₀ + τ₀⁻¹
    let K : IntermediateField ℚ ℝ := ℚ⟮β⟯
    have hint : IsIntegral ℚ β := hβ_salem.1.tower_top
    let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint
    let _ : NumberField K := ⟨⟩
    have hK_finrank : Module.finrank ℚ K = 2 := by
      rw [IntermediateField.adjoin.finrank hint, hβ_deg]
    let βK : K := IntermediateField.AdjoinSimple.gen ℚ β
    have hmin_eq : minpoly ℚ βK = minpoly ℚ β :=
      (minpoly.algHom_eq K.val K.val.injective βK).symm
    have hadj_K : Algebra.adjoin ℚ {βK} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic βK)).mp (IntermediateField.eq_of_le_of_finrank_le le_top
          (by rw [IntermediateField.finrank_top', hK_finrank,
            IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral βK), hmin_eq,
            hβ_deg]))
    have hK_tr : NumberField.IsTotallyReal K := by
      refine ⟨fun v ↦ ?_⟩
      rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff,
        ComplexEmbedding.isReal_iff]
      let φ := v.embedding
      have hcomp : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by ext q; simp
      have hroot : φ βK ∈ (minpoly ℚ β).rootSet ℂ :=
        (mem_rootSet_of_ne (minpoly.ne_zero hint)).mpr
          (by rw [← hmin_eq, aeval_def, ← hcomp, ← Polynomial.hom_eval₂, ← aeval_def,
            minpoly.aeval ℚ βK, map_zero])
      have him : (φ βK).im = 0 := by
        by_cases heq : φ βK = (β : ℂ)
        · simp [heq]
        · obtain ⟨_, _, _, _, _, _, hγ⟩ := hconjs (φ βK) hroot heq; rw [hγ, Complex.ofReal_im]
      exact ringHom_eq_of_eq_on_adjoin_real hadj_K
        (RingHom.ext fun q ↦ by simp [ComplexEmbedding.conjugate])
        hcomp (Complex.conj_eq_iff_im.mpr him)
    exact min_salemTraceSet_real_quadratic hK_finrank
      ((mem_salemTraceSet_iff_isSalemTrace (by omega)).mpr ⟨hβ_salem, βK, rfl, hadj_K⟩)
  refine ⟨hbound, ?_⟩
  obtain ⟨hs, hdeg13⟩ := isSalemTrace_one_add_sqrt_thirteen_div_two
  obtain ⟨τ₀, hτ₀, hdeg_τ₀, hsum_τ₀, hgt1⟩ := lemma_3_1_salem_of_trace hs
  have hdeg4 : (minpoly ℚ τ₀).natDegree = 4 := by rw [hdeg_τ₀, hdeg13]
  have hquad : τ₀ ^ 2 - ((1 + Real.sqrt 13) / 2) * τ₀ + 1 = 0 := by
    have hmul := congrArg (· * τ₀) hsum_τ₀.symm
    rw [add_mul, inv_mul_cancel₀ (zero_lt_one.trans hgt1).ne'] at hmul; linarith
  have heq4 : τ₀ ^ 4 - τ₀ ^ 3 - τ₀ ^ 2 - τ₀ + 1 = 0 := by
    have hev := congrArg (eval τ₀) quartic_salem_poly_factors
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_C] at hev
    rw [hquad, zero_mul] at hev; exact hev
  let P : ℚ[X] := X ^ 4 - X ^ 3 - X ^ 2 - X + 1
  have hmin_eq : minpoly ℚ τ₀ = P :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hτ₀.isIntegral.tower_top)
      (by dsimp only [P]; monicity!)
      (minpoly.dvd ℚ τ₀ (by dsimp only [P]; simpa [map_add, map_sub, map_pow, aeval_X, map_one]
        using heq4))
      (by rw [show P.natDegree = 4 by dsimp only [P]; compute_degree!, hdeg4])).symm
  refine ⟨τ₀, hτ₀, hdeg4, hsum_τ₀.symm, heq4, hmin_eq, fun τ hτ hdegτ ↦ ?_⟩
  have hτ_le := hbound τ hτ hdegτ
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ.one_lt
  have hτ₀_pos : 0 < τ₀ := zero_lt_one.trans hgt1
  have hdiff : (τ + τ⁻¹) - (τ₀ + τ₀⁻¹) = (τ - τ₀) * (1 - 1 / (τ * τ₀)) := by field_simp; ring
  have hfac : 0 < 1 - 1 / (τ * τ₀) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith [hτ.one_lt]
  have hnonneg : 0 ≤ (τ - τ₀) * (1 - 1 / (τ * τ₀)) := by linarith
  linarith [nonneg_of_mul_nonneg_left hnonneg hfac]

end MinimalQuadraticSalemTrace

end

end Papers.arxiv_2402_06182
