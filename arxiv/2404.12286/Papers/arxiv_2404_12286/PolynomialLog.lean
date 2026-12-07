module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v3),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2404_12286.AngleOperators
public import Papers.arxiv_2404_12286.Foundations

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial Logarithmic Conjugate Operators

Formalization of Section 4.4 of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v3`):
repaired Lemma 4.17 (`\label{T7}`), Example 4.18 (`\label{LLA}`), Theorem 4.19 (`\label{T3}`),
and Lemma 4.20 (Aiena Lemma 1.76).

## Main declarations

- `kStepFactOp`, `kStepRatioOp`, `opExp_one_rightShift_mem`, `opExp_numberOp_rightShift_mem`,
  `lemma_4_16_te3`, `lemma_4_16_te1`, `lemma_4_16_te2`: repaired `k`-step factorial diagonal
  operator `f!_k(N)` (excluding the `0`-index factor `f 0` so `h_n = n` is non-vanishing) and
  eqs. `\label{te3}` (`0 < k α < 2`), `\label{te1}`, `\label{te2}` (`0 < k α < 1`).
- `angleF0`, `angleG0`, `angleF1`, `angleG1`, `example_4_18_opLA0`, `example_4_18_opLA1`:
  Example 4.18 (`\label{LLA}`), reducing `L_{A0}` and `L_{A1}` to `(i/2) log L²` via Lemma 4.17.
- `lemma_4_19_ker_prod`, `lemma_4_19_iSupIndep`: Lemma 4.20 (Aiena Lemma 1.76) decomposing
  `ker (∏ (λ_j 1 - A)^{n_j})` as an independent internal direct sum.
- `polyCCRDomain`, `polySeriesSumDomain`, `theorem_4_18_part1`, `theorem_4_18_part2`:
  Theorem 4.19 (`\label{T3}`) on CCR-domains of `-(i/c) log p(L)` and finite-dimensionality
  when `p` is not a monomial.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v3`),
Section 4.4 (lines 1330–1483).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2404_12286

/-! ### 1. Shared Helpers -/

private lemma smul_pow_of_mem_poly {A : ell2 →ₗ.[ℂ] ell2} {α : ℂ} {m : ℕ} {x : ell2}
    (h : x ∈ (A.pow m).domain) :
    ∃ h1 : x ∈ ((α • A).pow m).domain, (α • A).pow m ⟨x, h1⟩ = α ^ m • A.pow m ⟨x, h⟩ := by
  induction m generalizing x with
  | zero =>
    refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top, ?_⟩
    rw [LinearPMap.pow_zero_apply, LinearPMap.pow_zero_apply, pow_zero, one_smul]
  | succ m ih =>
    have hx : x ∈ A.domain := LinearPMap.domainPow_succ_le_domain A m h
    have hAx : A ⟨x, hx⟩ ∈ (A.pow m).domain := LinearPMap.apply_mem_domainPow h
    obtain ⟨hsm, hsmeq⟩ := ih ((A.domainPow m).smul_mem α hAx)
    have h1 : x ∈ (α • A).domainPow (m + 1) := by
      rw [LinearPMap.mem_domainPow_succ]; exact ⟨hx, hsm⟩
    refine ⟨h1, ?_⟩
    rw [LinearPMap.pow_succ_apply, LinearPMap.pow_succ_apply]
    have hst : (⟨(α • A) ⟨x, hx⟩, LinearPMap.apply_mem_domainPow h1⟩ : ((α • A).pow m).domain) =
        ⟨α • A ⟨x, hx⟩, hsm⟩ := rfl
    rw [hst, hsmeq]
    have harg : (⟨α • A ⟨x, hx⟩, (A.domainPow m).smul_mem α hAx⟩ : (A.pow m).domain) =
        α • ⟨A ⟨x, hx⟩, hAx⟩ := rfl
    rw [harg, (A.pow m).map_smul, smul_smul, pow_succ]

private lemma tendsto_sum_xi_step_poly {s : ℕ} (hs : 1 ≤ s) (c : ℕ → ℂ)
    (hc : Summable fun k : ℕ ↦ ‖c k‖ ^ 2) :
    ∃ v : ell2, (∀ k : ℕ, v (s * k) = c k) ∧ (∀ n : ℕ, ¬ s ∣ n → v n = 0) ∧
      Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, c k • xi (s * k)) atTop (𝓝 v) := by
  have hinj : Function.Injective (fun k : ℕ ↦ s * k) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h
  have hsq : Summable fun n : ℕ ↦ ‖if s ∣ n then c (n / s) else 0‖ ^ 2 := by
    refine (hinj.summable_iff fun n hn ↦ ?_).mp (hc.congr fun k ↦ by
      simp [Function.comp_apply, Nat.mul_div_cancel_left k (by omega : 0 < s)])
    have hndiv : ¬ s ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [hndiv]
  let v : ell2 := mkEll2 (fun n ↦ if s ∣ n then c (n / s) else 0) hsq
  have hfull : HasSum (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (v n)) v :=
    lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) v
  have hsub : HasSum (fun k : ℕ ↦ c k • xi (s * k)) v := by
    refine ((hinj.hasSum_iff fun n hn ↦ ?_).mpr hfull).congr_fun fun k ↦ ?_
    · have hndiv : ¬ s ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
      simp [v, mkEll2_apply, hndiv]
    · ext j; simp [v, mkEll2_apply, xi_apply, lp.single_apply, Pi.single_apply,
        Nat.mul_div_cancel_left k (by omega : 0 < s)]
  exact ⟨v, fun k ↦ by simp [v, mkEll2_apply, Nat.mul_div_cancel_left k (by omega : 0 < s)],
    fun n hn ↦ by simp [v, mkEll2_apply, hn], hsub.tendsto_sum_nat⟩

private lemma hasSum_neg_log_series {z : ℂ} (hz : ‖1 - z‖ < 1) :
    HasSum (fun m : ℕ ↦ (-(((m + 1 : ℕ) : ℂ)⁻¹)) * (1 - z) ^ (m + 1)) (Complex.log z) := by
  have h := (Complex.hasSum_taylorSeries_neg_log' hz).neg
  simp only [sub_sub_cancel, neg_neg] at h
  exact h.congr_fun fun m ↦ by push_cast; rw [div_eq_inv_mul]; ring

private lemma opLog_of_eigenvec {A : ell2 →ₗ.[ℂ] ell2} {v : ell2} {z : ℂ}
    (hv : ∃ h : v ∈ A.domain, A ⟨v, h⟩ = z • v) (hz : ‖1 - z‖ < 1) :
    ∃ h : v ∈ (opLog A).domain, opLog A ⟨v, h⟩ = Complex.log z • v := by
  have hpow : ∀ m : ℕ, ∃ hm : v ∈ ((oneSubOp A).pow m).domain,
      (oneSubOp A).pow m ⟨v, hm⟩ = (1 - z) ^ m • v := fun m ↦ by
    induction m with
    | zero =>
      exact ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top,
        by rw [LinearPMap.pow_zero_apply, pow_zero, one_smul]⟩
    | succ m ih =>
      obtain ⟨hA, hAeq⟩ := hv
      obtain ⟨hm, hmeq⟩ := ih
      have h1 : v ∈ (oneSubOp A).domain := by simpa using hA
      have h1eq : oneSubOp A ⟨v, h1⟩ = (1 - z) • v := by
        change v - A ⟨v, hA⟩ = _; rw [hAeq, sub_smul, one_smul]
      have hmem : v ∈ (oneSubOp A).domainPow (m + 1) := by
        rw [LinearPMap.mem_domainPow_succ]
        exact ⟨h1, h1eq ▸ ((oneSubOp A).domainPow m).smul_mem _ hm⟩
      refine ⟨hmem, ?_⟩
      rw [LinearPMap.pow_succ_apply]
      have harg : (⟨oneSubOp A ⟨v, h1⟩, LinearPMap.apply_mem_domainPow hmem⟩ :
          ((oneSubOp A).pow m).domain) = (1 - z) • ⟨v, hm⟩ := Subtype.ext h1eq
      rw [harg, ((oneSubOp A).pow m).map_smul, hmeq, smul_smul, pow_succ']
  have hdom : ∀ m : ℕ, v ∈ ((-(((m + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (m + 1)).domain :=
    fun m ↦ (hpow (m + 1)).1
  have htend : Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range K,
      ((-(((m + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (m + 1)) ⟨v, hdom m⟩) atTop
      (𝓝 (Complex.log z • v)) := by
    have hcongr : (fun K : ℕ ↦ ∑ m ∈ Finset.range K,
        ((-(((m + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (m + 1)) ⟨v, hdom m⟩) =
        fun K : ℕ ↦ (∑ m ∈ Finset.range K, (-(((m + 1 : ℕ) : ℂ)⁻¹)) * (1 - z) ^ (m + 1)) • v := by
      funext K; rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change (-(((m + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (m + 1) ⟨v, hdom m⟩ = _
      rw [(hpow (m + 1)).2, smul_smul]
    rw [hcongr]
    exact (hasSum_neg_log_series hz).tendsto_sum_nat.smul_const v
  exact ⟨⟨hdom, _, htend⟩, opSeries_apply_eq hdom htend⟩

/-! ### 2. Lemma 4.17 (`\label{T7}`, Repaired) -/

/-- Repaired `k`-step factorial diagonal operator `f!_k(N)` on `ℓ²(ℕ)` whose diagonal entry at `n`
is `∏_{m=0}^{⌊n/k⌋ - 1} f(n - k m)`. For `n = j k` (`k ≥ 1`), this equals `∏_{r=1}^j f(r k)`,
excluding `f 0` so `h_n = n` is not annihilated. -/
@[expose]
def kStepFactOp (f : ℕ → ℂ) (k : ℕ) : ell2 →ₗ.[ℂ] ell2 :=
  diagOp (fun n ↦ ∏ m ∈ Finset.range (n / k), f (n - k * m))

/-- The ratio diagonal operator `C(N) = h!_k(N)⁻¹ f!_k(N)` (closure on `ℓ²(ℕ)`) of eq.
`\label{te2}`, where `h_n = n`. -/
@[expose]
def kStepRatioOp (f : ℕ → ℂ) (k : ℕ) : ell2 →ₗ.[ℂ] ell2 :=
  diagOp (fun n ↦
    (∏ m ∈ Finset.range (n / k), ((n - k * m : ℕ) : ℂ))⁻¹ *
      ∏ m ∈ Finset.range (n / k), f (n - k * m))

private lemma kStepFact_prod_mul (f : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (∏ m ∈ Finset.range ((j * k) / k), f (j * k - k * m)) =
      ∏ r ∈ Finset.range j, f ((r + 1) * k) := by
  rw [Nat.mul_div_cancel j (by omega : 0 < k), ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hmj : m < j := Finset.mem_range.mp hm
  have h1 : 1 ≤ j := by omega
  have h2 : m ≤ j - 1 := by omega
  have h3 : k * (j - 1 - m) ≤ j * k := by
    have : j - 1 - m ≤ j := by omega
    nlinarith
  congr 1; zify [h1, h2, h3]; ring

/-- Coordinate formula for `e^{α f_N (L*)^k} Ω` when `Ω` lies in its domain. -/
theorem opExp_diagRightShift_coords {f : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k) {α : ℂ}
    (hdom : vacuum ∈ (opExp (α • opComp (diagOp f)
      ((rightShift ^ k).toLinearMap.toPMap ⊤))).domain) :
    let v := opExp (α • opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)) ⟨vacuum, hdom⟩
    (∀ j : ℕ, v (j * k) = α ^ j / (j.factorial : ℂ) * ∏ r ∈ Finset.range j, f ((r + 1) * k)) ∧
    (∀ n : ℕ, ¬ k ∣ n → v n = 0) := by
  intro v
  obtain ⟨hterms, L, hL⟩ := mem_opSeriesDomain_iff.mp hdom
  have hvL : v = L := opSeries_apply_eq hterms hL
  have hterm_eq : ∀ j : ℕ,
      (((j.factorial : ℂ)⁻¹) • (α • opComp (diagOp f)
        ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow j) ⟨vacuum, hterms j⟩ =
      (α ^ j / (j.factorial : ℂ) * ∏ r ∈ Finset.range j, f ((r + 1) * k)) • xi (j * k) := fun j ↦ by
    change ((j.factorial : ℂ)⁻¹) • (α • opComp (diagOp f)
      ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow j ⟨vacuum, hterms j⟩ = _
    rw [(smul_pow_of_mem_poly (α := α) (diagRightShift_pow_vacuum_mem f k j)).2,
      diagRightShift_pow_vacuum_apply, smul_smul, smul_smul]
    congr 1; rw [div_eq_mul_inv]; ring
  have heval : ∀ n : ℕ, Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K,
      (α ^ j / (j.factorial : ℂ) * ∏ r ∈ Finset.range j, f ((r + 1) * k)) * xi (j * k) n)
      atTop (𝓝 (v n)) := fun n ↦ by
    have h1 := ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous.tendsto L).comp hL
    rw [← hvL] at h1
    refine h1.congr fun K ↦ ?_
    change (∑ j ∈ Finset.range K,
      (((j.factorial : ℂ)⁻¹) • (α • opComp (diagOp f)
        ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow j) ⟨vacuum, hterms j⟩ : ell2) n = _
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [hterm_eq j, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro j
    have hconst : ∀ᶠ K : ℕ in atTop,
        (∑ i ∈ Finset.range K,
          (α ^ i / (i.factorial : ℂ) * ∏ r ∈ Finset.range i, f ((r + 1) * k)) *
            xi (i * k) (j * k)) =
        α ^ j / (j.factorial : ℂ) * ∏ r ∈ Finset.range j, f ((r + 1) * k) :=
      eventually_atTop.mpr ⟨j + 1, fun K hK ↦ by
        rw [Finset.sum_eq_single j]
        · simp [xi_apply]
        · intro i _ hij
          have hne : j * k ≠ i * k := fun h ↦ hij (Nat.eq_of_mul_eq_mul_right (by omega) h).symm
          simp [xi_apply, hne]
        · intro hj; exact (hj (Finset.mem_range.mpr (by omega))).elim⟩
    exact tendsto_nhds_unique (heval (j * k))
      (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  · intro n hndiv
    have hzero : ∀ K : ℕ, (∑ j ∈ Finset.range K,
        (α ^ j / (j.factorial : ℂ) * ∏ r ∈ Finset.range j, f ((r + 1) * k)) * xi (j * k) n) = 0 :=
      fun K ↦ Finset.sum_eq_zero fun j _ ↦ by
        have hne : n ≠ j * k := fun h ↦ hndiv ⟨j, by rw [mul_comm]; exact h⟩
        simp [xi_apply, hne]
    simpa [hzero] using tendsto_nhds_unique (heval n) (by simp_rw [hzero]; exact tendsto_const_nhds)

/-- Eigenvector identity `(g_{N+k} L^k) e^{α f_N (L*)^k} Ω = (k α) e^{α f_N (L*)^k} Ω`. -/
theorem opExp_diagRightShift_eigenvec {f g : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hfg : ∀ n : ℕ, f n * g n = (n : ℂ)) {α : ℂ}
    (hdom : vacuum ∈ (opExp (α • opComp (diagOp f)
      ((rightShift ^ k).toLinearMap.toPMap ⊤))).domain) :
    let v := opExp (α • opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)) ⟨vacuum, hdom⟩
    let Lk := opComp (diagOp (fun n ↦ g (n + k))) ((leftShift ^ k).toLinearMap.toPMap ⊤)
    ∃ h : v ∈ Lk.domain, Lk ⟨v, h⟩ = ((k : ℂ) * α) • v := by
  intro v Lk
  obtain ⟨hdiv, hndiv⟩ := opExp_diagRightShift_coords hk hdom
  have hcoord : ∀ n : ℕ, g (n + k) * v (n + k) = ((k : ℂ) * α) * v n := fun n ↦ by
    by_cases hkn : k ∣ n
    · obtain ⟨j, rfl⟩ := hkn
      rw [mul_comm k j, show j * k + k = (j + 1) * k by ring, hdiv (j + 1), hdiv j,
        Finset.prod_range_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hfg' : f ((j + 1) * k) * g ((j + 1) * k) = (((j + 1) * k : ℕ) : ℂ) := hfg ((j + 1) * k)
      have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      calc g ((j + 1) * k) * (α ^ j * α / (((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ)) *
              ((∏ r ∈ Finset.range j, f ((r + 1) * k)) * f ((j + 1) * k)))
          = (f ((j + 1) * k) * g ((j + 1) * k)) * (α ^ j * α /
              (((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ)) *
              ∏ r ∈ Finset.range j, f ((r + 1) * k)) := by ring
        _ = (((j + 1) * k : ℕ) : ℂ) * (α ^ j * α /
              (((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ)) *
              ∏ r ∈ Finset.range j, f ((r + 1) * k)) := by rw [hfg']
        _ = (k : ℂ) * α * (α ^ j / (j.factorial : ℂ) * ∏ r ∈ Finset.range j, f ((r + 1) * k)) := by
            push_cast; field_simp [hj1, hjf]
    · have hkn' : ¬ k ∣ (n + k) := fun ⟨m, hm⟩ ↦ hkn ⟨m - 1, by
        have : 1 ≤ m := by nlinarith
        zify [this] at hm ⊢; linarith⟩
      rw [hndiv (n + k) hkn', hndiv n hkn, mul_zero, mul_zero]
  have hmem : v ∈ Lk.domain := mem_opCompDomain_iff.mpr ⟨Submodule.mem_top, by
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    exact ((ell2_summable_norm_sq v).mul_left (‖(k : ℂ) * α‖ ^ 2)).congr fun n ↦ by
      change ‖(k : ℂ) * α‖ ^ 2 * ‖v n‖ ^ 2 = ‖g (n + k)‖ ^ 2 * ‖(leftShift ^ k) v n‖ ^ 2
      rw [leftShift_pow_apply, ← mul_pow, ← norm_mul, ← hcoord n, norm_mul, mul_pow]⟩
  exact ⟨hmem, by
    ext n; change g (n + k) * (leftShift ^ k) v n = ((k : ℂ) * α) * v n
    rw [leftShift_pow_apply]; exact hcoord n⟩

/-- The vacuum lies in `D(e^{α (L*)^k})` for all `k ≥ 1` and `α ∈ ℂ`. -/
theorem opExp_one_rightShift_mem {k : ℕ} (hk : 1 ≤ k) (α : ℂ) :
    vacuum ∈ (opExp (α • opComp (diagOp (fun _ ↦ (1 : ℂ)))
      ((rightShift ^ k).toLinearMap.toPMap ⊤))).domain := by
  have hsq : Summable fun j : ℕ ↦ ‖α ^ j / (j.factorial : ℂ)‖ ^ 2 := by
    have hexp : Summable fun j : ℕ ↦ (‖α‖ ^ 2) ^ j / (j.factorial : ℝ) :=
      Real.summable_pow_div_factorial (‖α‖ ^ 2)
    refine hexp.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul, mul_comm j 2, pow_mul]
    have hle : (j.factorial : ℝ) ≤ (j.factorial : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      nlinarith
    exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg _) j)
      (by exact_mod_cast Nat.factorial_pos j) hle
  obtain ⟨v, _, _, ht⟩ := tendsto_sum_xi_step_poly hk (fun j ↦ α ^ j / (j.factorial : ℂ)) hsq
  have hdom : ∀ j : ℕ, vacuum ∈ (((j.factorial : ℂ)⁻¹) • (α • opComp (diagOp (fun _ ↦ (1 : ℂ)))
      ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow j).domain :=
    fun j ↦ (smul_pow_of_mem_poly (α := α) (diagRightShift_pow_vacuum_mem _ k j)).1
  refine ⟨hdom, v, ht.congr fun K ↦ Finset.sum_congr rfl fun j _ ↦ ?_⟩
  change _ = ((j.factorial : ℂ)⁻¹) • (α • opComp (diagOp (fun _ ↦ (1 : ℂ)))
    ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow j ⟨vacuum, hdom j⟩
  rw [(smul_pow_of_mem_poly (α := α) (diagRightShift_pow_vacuum_mem _ k j)).2,
    diagRightShift_pow_vacuum_apply, Finset.prod_const_one, one_smul, smul_smul, mul_comm k j]
  congr 1; rw [div_eq_mul_inv]; ring

/-- The vacuum lies in `D(e^{α N (L*)^k})` for `k ≥ 1`, `α > 0`, and `k α < 1`. -/
theorem opExp_numberOp_rightShift_mem {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hαk : (k : ℝ) * α < 1) :
    vacuum ∈ (opExp ((α : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
      ((rightShift ^ k).toLinearMap.toPMap ⊤))).domain := by
  have hprod : ∀ j : ℕ, (∏ r ∈ Finset.range j, (((r + 1) * k : ℕ) : ℂ)) =
      (j.factorial : ℂ) * (k : ℂ) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
  have hsq : Summable fun j : ℕ ↦ ‖(((k : ℂ) * (α : ℂ)) ^ j)‖ ^ 2 := by
    have hlt : ((k : ℝ) * α) ^ 2 < 1 := by nlinarith [mul_pos (by positivity : (0 : ℝ) < k) hα0]
    exact (summable_geometric_of_lt_one (sq_nonneg _) hlt).congr fun j ↦ by
      rw [norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hα0.le, ← pow_mul, mul_comm 2 j, pow_mul]
  obtain ⟨v, _, _, ht⟩ := tendsto_sum_xi_step_poly hk (fun j ↦ ((k : ℂ) * (α : ℂ)) ^ j) hsq
  have hdom : ∀ j : ℕ, vacuum ∈ (((j.factorial : ℂ)⁻¹) • ((α : ℂ) •
      opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
        ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow j).domain :=
    fun j ↦ (smul_pow_of_mem_poly (α := (α : ℂ)) (diagRightShift_pow_vacuum_mem _ k j)).1
  refine ⟨hdom, v, ht.congr fun K ↦ Finset.sum_congr rfl fun j _ ↦ ?_⟩
  change _ = ((j.factorial : ℂ)⁻¹) • ((α : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
    ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow j ⟨vacuum, hdom j⟩
  rw [(smul_pow_of_mem_poly (α := (α : ℂ)) (diagRightShift_pow_vacuum_mem _ k j)).2,
    diagRightShift_pow_vacuum_apply, hprod j, smul_smul, smul_smul, mul_comm k j]
  congr 1
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [mul_pow]; field_simp [hjf]

private lemma norm_one_sub_mul_lt_one {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hαk : (k : ℝ) * α < 2) :
    ‖1 - (k : ℂ) * (α : ℂ)‖ < 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) * α := mul_pos (by positivity) hα0
  have hreal : (1 : ℂ) - (k : ℂ) * (α : ℂ) = ((1 - (k : ℝ) * α : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
  constructor <;> linarith

private lemma opComp_diagOne_leftShift_pow (k : ℕ) :
    opComp (diagOp (fun _ : ℕ ↦ (1 : ℂ))) ((leftShift ^ k).toLinearMap.toPMap ⊤) =
      (leftShift ^ k).toLinearMap.toPMap ⊤ := by
  refine LinearPMap.ext ?_ fun x _ _ ↦ by
    ext n; change 1 * (leftShift ^ k) x n = (leftShift ^ k) x n; rw [one_mul]
  rw [opComp_domain, LinearMap.toPMap_domain, eq_top_iff]
  intro x _; exact mem_opCompDomain_iff.mpr ⟨Submodule.mem_top, by
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    simp only [norm_one, one_pow, one_mul]
    exact ell2_summable_norm_sq ((leftShift ^ k) x)⟩

/-- **Lemma 4.17 (`\label{T7}`, eq. `\label{te3}`, repaired, sharp `0 < k α < 2`)**:
`log(g_{N+k} L^k) e^{α f_N (L*)^k} Ω = f!_k(N) log((N + k 1) L^k) e^{α (L*)^k} Ω`. -/
theorem lemma_4_16_te3 {f g : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hfg : ∀ n : ℕ, f n * g n = (n : ℂ)) {α : ℝ} (hα0 : 0 < α) (hαk : (k : ℝ) * α < 2)
    (hdom : vacuum ∈ (opExp ((α : ℂ) • opComp (diagOp f)
      ((rightShift ^ k).toLinearMap.toPMap ⊤))).domain) :
    let vf := opExp ((α : ℂ) • opComp (diagOp f)
      ((rightShift ^ k).toLinearMap.toPMap ⊤)) ⟨vacuum, hdom⟩
    let v1 := opExp ((α : ℂ) • opComp (diagOp (fun _ ↦ (1 : ℂ)))
      ((rightShift ^ k).toLinearMap.toPMap ⊤)) ⟨vacuum, opExp_one_rightShift_mem hk (α : ℂ)⟩
    let Lgf := opComp (diagOp (fun n ↦ g (n + k))) ((leftShift ^ k).toLinearMap.toPMap ⊤)
    let Lnk := opComp (diagOp (fun n ↦ ((n + k : ℕ) : ℂ))) ((leftShift ^ k).toLinearMap.toPMap ⊤)
    ∃ (hf : vf ∈ (opLog Lgf).domain) (h1 : v1 ∈ (opLog Lnk).domain)
      (hfact : opLog Lnk ⟨v1, h1⟩ ∈ (kStepFactOp f k).domain),
      opLog Lgf ⟨vf, hf⟩ = kStepFactOp f k ⟨opLog Lnk ⟨v1, h1⟩, hfact⟩ := by
  intro vf v1 Lgf Lnk
  have hz := norm_one_sub_mul_lt_one hk hα0 hαk
  obtain ⟨hf, hfeq⟩ := opLog_of_eigenvec (opExp_diagRightShift_eigenvec hk hfg hdom) hz
  obtain ⟨h1, h1eq⟩ := opLog_of_eigenvec (opExp_diagRightShift_eigenvec hk
    (f := fun _ ↦ (1 : ℂ)) (g := fun n ↦ (n : ℂ)) (fun n ↦ one_mul _)
    (opExp_one_rightShift_mem hk (α : ℂ))) hz
  obtain ⟨hf_div, hf_ndiv⟩ := opExp_diagRightShift_coords hk hdom
  obtain ⟨h1_div, h1_ndiv⟩ := opExp_diagRightShift_coords hk (opExp_one_rightShift_mem hk (α : ℂ))
  have hmul_coord : ∀ n : ℕ, (∏ m ∈ Finset.range (n / k), f (n - k * m)) * v1 n = vf n := fun n ↦ by
    by_cases hkn : k ∣ n
    · obtain ⟨j, rfl⟩ := hkn
      rw [mul_comm k j, kStepFact_prod_mul f hk j, h1_div j, hf_div j, Finset.prod_const_one,
        mul_one, mul_comm]
    · rw [h1_ndiv n hkn, hf_ndiv n hkn, mul_zero]
  have hv1_dom : v1 ∈ (kStepFactOp f k).domain := by
    rw [kStepFactOp, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    exact (ell2_summable_norm_sq vf).congr fun n ↦ by rw [← hmul_coord n, norm_mul, mul_pow]
  have hfact : opLog Lnk ⟨v1, h1⟩ ∈ (kStepFactOp f k).domain :=
    h1eq ▸ (kStepFactOp f k).domain.smul_mem _ hv1_dom
  refine ⟨hf, h1, hfact, ?_⟩
  have harg : (⟨opLog Lnk ⟨v1, h1⟩, hfact⟩ : (kStepFactOp f k).domain) =
      Complex.log ((k : ℂ) * (α : ℂ)) • ⟨v1, hv1_dom⟩ := Subtype.ext h1eq
  rw [hfeq, harg, (kStepFactOp f k).map_smul]
  congr 1; ext n; exact (hmul_coord n).symm

/-- **Lemma 4.17 (`\label{T7}`, eq. `\label{te1}`, repaired, sharp `0 < k α < 1`)**:
`(log L^k) e^{α N (L*)^k} Ω = h!_k(N) log((N + k 1) L^k) e^{α (L*)^k} Ω` for `h_n = n`. -/
theorem lemma_4_16_te1 {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (hαk : (k : ℝ) * α < 1) :
    let vh := opExp ((α : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
      ((rightShift ^ k).toLinearMap.toPMap ⊤)) ⟨vacuum, opExp_numberOp_rightShift_mem hk hα0 hαk⟩
    let v1 := opExp ((α : ℂ) • opComp (diagOp (fun _ ↦ (1 : ℂ)))
      ((rightShift ^ k).toLinearMap.toPMap ⊤)) ⟨vacuum, opExp_one_rightShift_mem hk (α : ℂ)⟩
    let Lk := (leftShift ^ k).toLinearMap.toPMap ⊤
    let Lnk := opComp (diagOp (fun n ↦ ((n + k : ℕ) : ℂ))) ((leftShift ^ k).toLinearMap.toPMap ⊤)
    ∃ (hh : vh ∈ (opLog Lk).domain) (h1 : v1 ∈ (opLog Lnk).domain)
      (hfact : opLog Lnk ⟨v1, h1⟩ ∈ (kStepFactOp (fun n : ℕ ↦ (n : ℂ)) k).domain),
      opLog Lk ⟨vh, hh⟩ = kStepFactOp (fun n : ℕ ↦ (n : ℂ)) k ⟨opLog Lnk ⟨v1, h1⟩, hfact⟩ := by
  intro vh v1 Lk Lnk
  have h1 := lemma_4_16_te3 (f := fun n : ℕ ↦ (n : ℂ)) (g := fun _ ↦ (1 : ℂ))
    hk (fun n ↦ mul_one _) hα0 (by linarith) (opExp_numberOp_rightShift_mem hk hα0 hαk)
  change ∃ (hh : vh ∈ (opLog (opComp (diagOp (fun _ : ℕ ↦ (1 : ℂ))) Lk)).domain)
      (h1 : v1 ∈ (opLog Lnk).domain)
      (hfact : opLog Lnk ⟨v1, h1⟩ ∈ (kStepFactOp (fun n : ℕ ↦ (n : ℂ)) k).domain),
      opLog (opComp (diagOp (fun _ : ℕ ↦ (1 : ℂ))) Lk) ⟨vh, hh⟩ =
        kStepFactOp (fun n : ℕ ↦ (n : ℂ)) k ⟨opLog Lnk ⟨v1, h1⟩, hfact⟩ at h1
  rw [opComp_diagOne_leftShift_pow] at h1
  exact h1

/-- **Lemma 4.17 (`\label{T7}`, eq. `\label{te2}`, repaired, sharp `0 < k α < 1`)**:
`log(g_{N+k} L^k) e^{α f_N (L*)^k} Ω = h!_k(N)⁻¹ f!_k(N) (log L^k) e^{α N (L*)^k} Ω`. -/
theorem lemma_4_16_te2 {f g : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hfg : ∀ n : ℕ, f n * g n = (n : ℂ)) {α : ℝ} (hα0 : 0 < α) (hαk : (k : ℝ) * α < 1)
    (hdom : vacuum ∈ (opExp ((α : ℂ) • opComp (diagOp f)
      ((rightShift ^ k).toLinearMap.toPMap ⊤))).domain) :
    let vf := opExp ((α : ℂ) • opComp (diagOp f)
      ((rightShift ^ k).toLinearMap.toPMap ⊤)) ⟨vacuum, hdom⟩
    let vh := opExp ((α : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
      ((rightShift ^ k).toLinearMap.toPMap ⊤)) ⟨vacuum, opExp_numberOp_rightShift_mem hk hα0 hαk⟩
    let Lgf := opComp (diagOp (fun n ↦ g (n + k))) ((leftShift ^ k).toLinearMap.toPMap ⊤)
    let Lk := (leftShift ^ k).toLinearMap.toPMap ⊤
    ∃ (hf : vf ∈ (opLog Lgf).domain) (hh : vh ∈ (opLog Lk).domain)
      (hrat : opLog Lk ⟨vh, hh⟩ ∈ (kStepRatioOp f k).domain),
      opLog Lgf ⟨vf, hf⟩ = kStepRatioOp f k ⟨opLog Lk ⟨vh, hh⟩, hrat⟩ := by
  intro vf vh Lgf Lk
  have hz := norm_one_sub_mul_lt_one hk hα0 (by linarith)
  obtain ⟨hf, hfeq⟩ := opLog_of_eigenvec (opExp_diagRightShift_eigenvec hk hfg hdom) hz
  have hvh_ev : ∃ h : vh ∈ Lk.domain, Lk ⟨vh, h⟩ = ((k : ℂ) * (α : ℂ)) • vh := by
    have h := opExp_diagRightShift_eigenvec hk (f := fun n : ℕ ↦ (n : ℂ)) (g := fun _ ↦ (1 : ℂ))
      (fun n ↦ mul_one _) (opExp_numberOp_rightShift_mem hk hα0 hαk)
    have hLk := opComp_diagOne_leftShift_pow k
    change ∃ h : vh ∈ (opComp (diagOp (fun _ : ℕ ↦ (1 : ℂ))) Lk).domain,
      opComp (diagOp (fun _ : ℕ ↦ (1 : ℂ))) Lk ⟨vh, h⟩ = ((k : ℂ) * (α : ℂ)) • vh at h
    rw [hLk] at h; exact h
  obtain ⟨hh, hheq⟩ := opLog_of_eigenvec hvh_ev hz
  obtain ⟨hf_div, hf_ndiv⟩ := opExp_diagRightShift_coords hk hdom
  obtain ⟨hh_div, hh_ndiv⟩ := opExp_diagRightShift_coords hk
    (opExp_numberOp_rightShift_mem hk hα0 hαk)
  have hmul_coord : ∀ n : ℕ,
      ((∏ m ∈ Finset.range (n / k), ((n - k * m : ℕ) : ℂ))⁻¹ *
        ∏ m ∈ Finset.range (n / k), f (n - k * m)) * vh n = vf n := fun n ↦ by
    by_cases hkn : k ∣ n
    · obtain ⟨j, rfl⟩ := hkn
      rw [mul_comm k j, kStepFact_prod_mul (fun m : ℕ ↦ (m : ℂ)) hk j, kStepFact_prod_mul f hk j,
        hh_div j, hf_div j]
      have hne : (∏ r ∈ Finset.range j, (((r + 1) * k : ℕ) : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (by positivity)
      field_simp [hne]
    · rw [hh_ndiv n hkn, hf_ndiv n hkn, mul_zero]
  have hvh_dom : vh ∈ (kStepRatioOp f k).domain := by
    rw [kStepRatioOp, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    exact (ell2_summable_norm_sq vf).congr fun n ↦ by rw [← hmul_coord n, norm_mul, mul_pow]
  have hrat : opLog Lk ⟨vh, hh⟩ ∈ (kStepRatioOp f k).domain :=
    hheq ▸ (kStepRatioOp f k).domain.smul_mem _ hvh_dom
  refine ⟨hf, hh, hrat, ?_⟩
  have harg : (⟨opLog Lk ⟨vh, hh⟩, hrat⟩ : (kStepRatioOp f k).domain) =
      Complex.log ((k : ℂ) * (α : ℂ)) • ⟨vh, hvh_dom⟩ := Subtype.ext hheq
  rw [hfeq, harg, (kStepRatioOp f k).map_smul]
  congr 1; ext n; exact (hmul_coord n).symm

/-! ### 2b. Example 4.18 (`\label{LLA}`): Reduction of `L_{A0}` and `L_{A1}` to `(i/2) log L²` -/

/-- Weight `f_0(n) = √(n(n-1))` (`n ≥ 2`) for `L_{A0}` in Example 4.18 (`\label{LLA}`). -/
@[expose]
def angleF0 (n : ℕ) : ℂ :=
  if n ≤ 1 then (n : ℂ) else (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) : ℂ)

/-- Weight `g_0(n) = √(n/(n-1))` (`n ≥ 2`) for `L_{A0}` in Example 4.18 (`\label{LLA}`). -/
@[expose]
def angleG0 (n : ℕ) : ℂ :=
  if n ≤ 1 then 1 else (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) : ℂ)

/-- Weight `f_1(n) = n √(n/(n-1))` (`n ≥ 2`) for `L_{A1}` in Example 4.18 (`\label{LLA}`). -/
@[expose]
def angleF1 (n : ℕ) : ℂ :=
  if n ≤ 1 then (n : ℂ) else (((n : ℝ) * Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) : ℝ) : ℂ)

/-- Weight `g_1(n) = √((n-1)/n)` (`n ≥ 2`) for `L_{A1}` in Example 4.18 (`\label{LLA}`). -/
@[expose]
def angleG1 (n : ℕ) : ℂ :=
  if n ≤ 1 then 1 else (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) : ℂ)

private lemma angleF0_mul_angleG0 (n : ℕ) : angleF0 n * angleG0 n = (n : ℂ) := by
  simp only [angleF0, angleG0]
  split_ifs with h
  · rw [mul_one]
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hsub : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    have hcalc : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) / ((n : ℝ) - 1)) = (n : ℝ) * (n : ℝ) := by
      field_simp [hsub.ne']
    rw [hcalc, Real.sqrt_mul_self (by positivity), Complex.ofReal_natCast]

private lemma angleF1_mul_angleG1 (n : ℕ) : angleF1 n * angleG1 n = (n : ℂ) := by
  simp only [angleF1, angleG1]
  split_ifs with h
  · rw [mul_one]
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hsub : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [← Complex.ofReal_mul]
    have hreal : (n : ℝ) * Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) *
        Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      have hcalc : (n : ℝ) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / (n : ℝ)) = 1 := by
        field_simp [hsub.ne', hn0.ne']
      rw [hcalc, Real.sqrt_one, mul_one]
    rw [hreal, Complex.ofReal_natCast]

private lemma opComp_angleG0_eq_shiftB0 :
    opComp (diagOp (fun n ↦ angleG0 (n + 2))) ((leftShift ^ 2).toLinearMap.toPMap ⊤) =
      shiftB0CLM.toLinearMap.toPMap ⊤ := by
  have hg : ∀ n : ℕ, angleG0 (n + 2) =
      (Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) : ℂ) := fun n ↦ by
    simp only [angleG0, show ¬(n + 2 ≤ 1) by omega, ↓reduceIte]
    push_cast; congr 2; ring
  refine LinearPMap.ext ?_ fun x _ _ ↦ by
    ext n
    change angleG0 (n + 2) * (leftShift ^ 2) x n = shiftB0CLM x n
    rw [hg n, leftShift_pow_apply, shiftB0CLM_apply]
  rw [opComp_domain, LinearMap.toPMap_domain, eq_top_iff]
  intro x _
  refine mem_opCompDomain_iff.mpr ⟨Submodule.mem_top, ?_⟩
  rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  refine (ell2_summable_norm_sq (shiftB0CLM x)).congr fun n ↦ ?_
  change ‖shiftB0CLM x n‖ ^ 2 = ‖angleG0 (n + 2)‖ ^ 2 * ‖(leftShift ^ 2) x n‖ ^ 2
  rw [shiftB0CLM_apply, ← hg n, leftShift_pow_apply, norm_mul, mul_pow]

private lemma opComp_angleG1_eq_shiftB1 :
    opComp (diagOp (fun n ↦ angleG1 (n + 2))) ((leftShift ^ 2).toLinearMap.toPMap ⊤) =
      shiftB1CLM.toLinearMap.toPMap ⊤ := by
  have hg : ∀ n : ℕ, angleG1 (n + 2) =
      (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) := fun n ↦ by
    simp only [angleG1, show ¬(n + 2 ≤ 1) by omega, ↓reduceIte]
    push_cast; congr 2; ring
  refine LinearPMap.ext ?_ fun x _ _ ↦ by
    ext n
    change angleG1 (n + 2) * (leftShift ^ 2) x n = shiftB1CLM x n
    rw [hg n, leftShift_pow_apply, shiftB1CLM_apply]
  rw [opComp_domain, LinearMap.toPMap_domain, eq_top_iff]
  intro x _
  refine mem_opCompDomain_iff.mpr ⟨Submodule.mem_top, ?_⟩
  rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  refine (ell2_summable_norm_sq (shiftB1CLM x)).congr fun n ↦ ?_
  change ‖shiftB1CLM x n‖ ^ 2 = ‖angleG1 (n + 2)‖ ^ 2 * ‖(leftShift ^ 2) x n‖ ^ 2
  rw [shiftB1CLM_apply, ← hg n, leftShift_pow_apply, norm_mul, mul_pow]

private lemma opExp_diagRightShift_mem_of_summable {f : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hs : Summable fun j : ℕ ↦
      ‖((j.factorial : ℂ)⁻¹) * ((α : ℂ) ^ j) * ∏ r ∈ Finset.range j, f ((r + 1) * k)‖ ^ 2) :
    vacuum ∈ (opExp ((α : ℂ) • opComp (diagOp f)
      ((rightShift ^ k).toLinearMap.toPMap ⊤))).domain := by
  let coeff : ℕ → ℂ := fun j ↦
    ((j.factorial : ℂ)⁻¹) * ((α : ℂ) ^ j) * ∏ r ∈ Finset.range j, f ((r + 1) * k)
  obtain ⟨v, _, _, ht⟩ := tendsto_sum_xi_step_poly hk coeff hs
  have hdom : ∀ j : ℕ, vacuum ∈ (((j.factorial : ℂ)⁻¹) • ((α : ℂ) • opComp (diagOp f)
      ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow j).domain :=
    fun j ↦ (smul_pow_of_mem_poly (α := (α : ℂ)) (diagRightShift_pow_vacuum_mem _ k j)).1
  refine ⟨hdom, v, ht.congr fun K ↦ Finset.sum_congr rfl fun j _ ↦ ?_⟩
  change coeff j • xi (k * j) = ((j.factorial : ℂ)⁻¹) • ((α : ℂ) • opComp (diagOp f)
    ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow j ⟨vacuum, hdom j⟩
  rw [(smul_pow_of_mem_poly (α := (α : ℂ)) (diagRightShift_pow_vacuum_mem _ k j)).2,
    diagRightShift_pow_vacuum_apply, smul_smul, smul_smul, mul_comm k j]

/-- Domain membership `Ω ∈ D(e^{α f_0(N) (L*)²})` for `0 < α < 1/2` (Example 4.18). -/
theorem opExp_angleF0_mem {α : ℝ} (hα0 : 0 < α) (hα2 : 2 * α < 1) :
    vacuum ∈ (opExp ((α : ℂ) • opComp (diagOp angleF0)
      ((rightShift ^ 2).toLinearMap.toPMap ⊤))).domain := by
  refine opExp_diagRightShift_mem_of_summable (k := 2) (by omega) ?_
  have hgeom : Summable fun j : ℕ ↦ ((2 * α) ^ 2) ^ j :=
    summable_geometric_of_lt_one (by positivity) (by nlinarith)
  refine hgeom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
  have hprod : ‖∏ r ∈ Finset.range j, angleF0 ((r + 1) * 2)‖ ≤ 2 ^ j * (j.factorial : ℝ) := by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, norm_mul, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hstep : ‖angleF0 ((m + 1) * 2)‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        simp only [angleF0, show ¬((m + 1) * 2 ≤ 1) by omega, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hle' : (((m + 1) * 2 : ℕ) : ℝ) * ((((m + 1) * 2 : ℕ) : ℝ) - 1) ≤
            (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
        exact (Real.sqrt_le_sqrt hle').trans (by rw [Real.sqrt_sq (by positivity)])
      calc ‖∏ r ∈ Finset.range m, angleF0 ((r + 1) * 2)‖ * ‖angleF0 ((m + 1) * 2)‖
          ≤ (2 ^ m * (m.factorial : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul ih hstep (norm_nonneg _) (by positivity)
        _ = 2 ^ m * 2 * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by ring
  have hjf : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hnorm : ‖((j.factorial : ℂ)⁻¹) * ((α : ℂ) ^ j) *
      ∏ r ∈ Finset.range j, angleF0 ((r + 1) * 2)‖ ≤ (2 * α) ^ j := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hα0.le]
    calc (j.factorial : ℝ)⁻¹ * α ^ j * ‖∏ r ∈ Finset.range j, angleF0 ((r + 1) * 2)‖
        ≤ (j.factorial : ℝ)⁻¹ * α ^ j * (2 ^ j * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (2 * α) ^ j := by rw [mul_pow]; field_simp [hjf.ne']
  rw [← pow_mul, mul_comm 2 j, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Domain membership `Ω ∈ D(e^{α f_1(N) (L*)²})` for `0 < α < 1/2` (Example 4.18). -/
theorem opExp_angleF1_mem {α : ℝ} (hα0 : 0 < α) (hα2 : 2 * α < 1) :
    vacuum ∈ (opExp ((α : ℂ) • opComp (diagOp angleF1)
      ((rightShift ^ 2).toLinearMap.toPMap ⊤))).domain := by
  refine opExp_diagRightShift_mem_of_summable (k := 2) (by omega) ?_
  have hsum : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * ((2 * α) ^ 2) ^ j := by
    have h1 : Summable fun j : ℕ ↦ (j : ℝ) * ((2 * α) ^ 2) ^ j := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := (2 * α) ^ 2)
        (by rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)
    have h2 : Summable fun j : ℕ ↦ ((2 * α) ^ 2) ^ j :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith)
    exact (h1.add h2).congr fun j ↦ by ring
  refine hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
  have hprod : ‖∏ r ∈ Finset.range j, angleF1 ((r + 1) * 2)‖ ≤
      2 ^ j * (j.factorial : ℝ) * Real.sqrt ((j : ℝ) + 1) := by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, norm_mul, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hpos1 : (0 : ℝ) < (((m + 1) * 2 : ℕ) : ℝ) - 1 := by
        have : (1 : ℝ) < (((m + 1) * 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 < (m + 1) * 2 by omega)
        linarith
      have hrat : (((m + 1) * 2 : ℕ) : ℝ) / ((((m + 1) * 2 : ℕ) : ℝ) - 1) ≤
          ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
        rw [div_le_div_iff₀ hpos1 (by positivity)]; push_cast; nlinarith
      have hstep : ‖angleF1 ((m + 1) * 2)‖ ≤
          2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
        simp only [angleF1, show ¬((m + 1) * 2 ≤ 1) by omega, ↓reduceIte, Complex.norm_real]
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
        have hcast : (((m + 1) * 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast] at hrat ⊢
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrat)
          (show (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) by positivity)
      have hsqrt_mul : Real.sqrt ((m : ℝ) + 1) * Real.sqrt (((m : ℝ) + 2) / ((m : ℝ) + 1)) =
          Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
      calc ‖∏ r ∈ Finset.range m, angleF1 ((r + 1) * 2)‖ * ‖angleF1 ((m + 1) * 2)‖
          ≤ (2 ^ m * (m.factorial : ℝ) * Real.sqrt ((m : ℝ) + 1)) *
              (2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (((m : ℝ) + 2) / ((m : ℝ) + 1))) :=
            mul_le_mul ih hstep (norm_nonneg _) (by positivity)
        _ = 2 ^ m * 2 * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) *
              (Real.sqrt ((m : ℝ) + 1) * Real.sqrt (((m : ℝ) + 2) / ((m : ℝ) + 1))) := by ring
        _ = 2 ^ m * 2 * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) *
              Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by rw [hsqrt_mul]
  have hjf : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hnorm : ‖((j.factorial : ℂ)⁻¹) * ((α : ℂ) ^ j) *
      ∏ r ∈ Finset.range j, angleF1 ((r + 1) * 2)‖ ≤
      (2 * α) ^ j * Real.sqrt ((j : ℝ) + 1) := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hα0.le]
    calc (j.factorial : ℝ)⁻¹ * α ^ j * ‖∏ r ∈ Finset.range j, angleF1 ((r + 1) * 2)‖
        ≤ (j.factorial : ℝ)⁻¹ * α ^ j * (2 ^ j * (j.factorial : ℝ) * Real.sqrt ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (2 * α) ^ j * Real.sqrt ((j : ℝ) + 1) := by rw [mul_pow]; field_simp [hjf.ne']
  calc ‖((j.factorial : ℂ)⁻¹) * ((α : ℂ) ^ j) *
          ∏ r ∈ Finset.range j, angleF1 ((r + 1) * 2)‖ ^ 2
      ≤ ((2 * α) ^ j * Real.sqrt ((j : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ((j : ℝ) + 1) * ((2 * α) ^ 2) ^ j := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm j 2, pow_mul, mul_comm]

/-- **Example 4.18 (`\label{LLA}`, `L_{A0}` reduction)**: for `0 < α < 1/2`, Lemma 4.17
(`\label{T7}`, eq. `\label{te2}`) reduces `L_{A0} = (i/2) log(√((N+2)/(N+1)) L²)` on
`e^{α f_0(N) (L*)²} Ω` to `h!_2(N)⁻¹ f_0!_2(N)` applied to `((i/2) log L²) e^{α N (L*)²} Ω`. -/
theorem example_4_18_opLA0 {α : ℝ} (hα0 : 0 < α) (hα2 : 2 * α < 1) :
    let vf := opExp ((α : ℂ) • opComp (diagOp angleF0)
      ((rightShift ^ 2).toLinearMap.toPMap ⊤)) ⟨vacuum, opExp_angleF0_mem hα0 hα2⟩
    let vh := opExp ((α : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
      ((rightShift ^ 2).toLinearMap.toPMap ⊤))
      ⟨vacuum, opExp_numberOp_rightShift_mem (k := 2) (by omega) hα0 (by simpa using hα2)⟩
    let L2 := (Complex.I / 2) • opLog ((leftShift ^ 2).toLinearMap.toPMap ⊤)
    ∃ (hf : vf ∈ opLA0.domain) (hh : vh ∈ L2.domain)
      (hrat : L2 ⟨vh, hh⟩ ∈ (kStepRatioOp angleF0 2).domain),
      opLA0 ⟨vf, hf⟩ = kStepRatioOp angleF0 2 ⟨L2 ⟨vh, hh⟩, hrat⟩ := by
  intro vf vh L2
  have hte2 := lemma_4_16_te2 (k := 2) (by omega) angleF0_mul_angleG0 hα0 (by simpa using hα2)
    (opExp_angleF0_mem hα0 hα2)
  rw [opComp_angleG0_eq_shiftB0] at hte2
  obtain ⟨hf, hh, hrat, heq⟩ := hte2
  have hrat' : L2 ⟨vh, hh⟩ ∈ (kStepRatioOp angleF0 2).domain :=
    (kStepRatioOp angleF0 2).domain.smul_mem (Complex.I / 2) hrat
  refine ⟨hf, hh, hrat', ?_⟩
  change (Complex.I / 2) • opLog (shiftB0CLM.toLinearMap.toPMap ⊤) ⟨vf, hf⟩ = _
  rw [heq]
  have hsub : (⟨L2 ⟨vh, hh⟩, hrat'⟩ : (kStepRatioOp angleF0 2).domain) =
      (Complex.I / 2) • ⟨opLog ((leftShift ^ 2).toLinearMap.toPMap ⊤) ⟨vh, hh⟩, hrat⟩ := rfl
  rw [hsub, (kStepRatioOp angleF0 2).map_smul]

/-- **Example 4.18 (`\label{LLA}`, `L_{A1}` reduction)**: for `0 < α < 1/2`, Lemma 4.17
(`\label{T7}`, eq. `\label{te2}`) reduces `L_{A1} = (i/2) log(√((N+1)/(N+2)) L²)` on
`e^{α f_1(N) (L*)²} Ω` to `h!_2(N)⁻¹ f_1!_2(N)` applied to `((i/2) log L²) e^{α N (L*)²} Ω`. -/
theorem example_4_18_opLA1 {α : ℝ} (hα0 : 0 < α) (hα2 : 2 * α < 1) :
    let vf := opExp ((α : ℂ) • opComp (diagOp angleF1)
      ((rightShift ^ 2).toLinearMap.toPMap ⊤)) ⟨vacuum, opExp_angleF1_mem hα0 hα2⟩
    let vh := opExp ((α : ℂ) • opComp (diagOp (fun n : ℕ ↦ (n : ℂ)))
      ((rightShift ^ 2).toLinearMap.toPMap ⊤))
      ⟨vacuum, opExp_numberOp_rightShift_mem (k := 2) (by omega) hα0 (by simpa using hα2)⟩
    let L2 := (Complex.I / 2) • opLog ((leftShift ^ 2).toLinearMap.toPMap ⊤)
    ∃ (hf : vf ∈ opLA1.domain) (hh : vh ∈ L2.domain)
      (hrat : L2 ⟨vh, hh⟩ ∈ (kStepRatioOp angleF1 2).domain),
      opLA1 ⟨vf, hf⟩ = kStepRatioOp angleF1 2 ⟨L2 ⟨vh, hh⟩, hrat⟩ := by
  intro vf vh L2
  have hte2 := lemma_4_16_te2 (k := 2) (by omega) angleF1_mul_angleG1 hα0 (by simpa using hα2)
    (opExp_angleF1_mem hα0 hα2)
  rw [opComp_angleG1_eq_shiftB1] at hte2
  obtain ⟨hf, hh, hrat, heq⟩ := hte2
  have hrat' : L2 ⟨vh, hh⟩ ∈ (kStepRatioOp angleF1 2).domain :=
    (kStepRatioOp angleF1 2).domain.smul_mem (Complex.I / 2) hrat
  refine ⟨hf, hh, hrat', ?_⟩
  change (Complex.I / 2) • opLog (shiftB1CLM.toLinearMap.toPMap ⊤) ⟨vf, hf⟩ = _
  rw [heq]
  have hsub : (⟨L2 ⟨vh, hh⟩, hrat'⟩ : (kStepRatioOp angleF1 2).domain) =
      (Complex.I / 2) • ⟨opLog ((leftShift ^ 2).toLinearMap.toPMap ⊤) ⟨vh, hh⟩, hrat⟩ := rfl
  rw [hsub, (kStepRatioOp angleF1 2).map_smul]

/-! ### 3. Lemma 4.20 (Aiena Lemma 1.76) -/

private lemma ker_aeval_mul_of_isCoprime {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (A : K →L[ℂ] K) {p q : Polynomial ℂ} (hpq : IsCoprime p q) :
    LinearMap.ker (Polynomial.aeval A (p * q)).toLinearMap =
      LinearMap.ker (Polynomial.aeval A p).toLinearMap ⊔
        LinearMap.ker (Polynomial.aeval A q).toLinearMap ∧
    Disjoint (LinearMap.ker (Polynomial.aeval A p).toLinearMap)
      (LinearMap.ker (Polynomial.aeval A q).toLinearMap) := by
  obtain ⟨a, b, hab⟩ := hpq
  have h1 : Polynomial.aeval A a * Polynomial.aeval A p +
      Polynomial.aeval A b * Polynomial.aeval A q = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
  constructor
  · apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx' : Polynomial.aeval A (p * q) x = 0 := hx
      have hdecomp : x = Polynomial.aeval A b (Polynomial.aeval A q x) +
          Polynomial.aeval A a (Polynomial.aeval A p x) := by
        have := congrArg (fun T : K →L[ℂ] K ↦ T x) h1
        change Polynomial.aeval A a (Polynomial.aeval A p x) +
          Polynomial.aeval A b (Polynomial.aeval A q x) = x at this
        rw [add_comm] at this; exact this.symm
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker]
        change (Polynomial.aeval A p * (Polynomial.aeval A b * Polynomial.aeval A q)) x = 0
        rw [← map_mul, ← map_mul, show p * (b * q) = b * (p * q) by ring, map_mul]
        change Polynomial.aeval A b (Polynomial.aeval A (p * q) x) = 0
        rw [hx', map_zero]
      · rw [LinearMap.mem_ker]
        change (Polynomial.aeval A q * (Polynomial.aeval A a * Polynomial.aeval A p)) x = 0
        rw [← map_mul, ← map_mul, show q * (a * p) = a * (p * q) by ring, map_mul]
        change Polynomial.aeval A a (Polynomial.aeval A (p * q) x) = 0
        rw [hx', map_zero]
    · refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [LinearMap.mem_ker] at hx ⊢
        have hx' : Polynomial.aeval A p x = 0 := hx
        change Polynomial.aeval A (p * q) x = 0
        rw [mul_comm, map_mul]
        change Polynomial.aeval A q (Polynomial.aeval A p x) = 0; rw [hx', map_zero]
      · rw [LinearMap.mem_ker] at hx ⊢
        have hx' : Polynomial.aeval A q x = 0 := hx
        change Polynomial.aeval A (p * q) x = 0
        rw [map_mul]
        change Polynomial.aeval A p (Polynomial.aeval A q x) = 0; rw [hx', map_zero]
  · rw [Submodule.disjoint_def]
    intro x hxp hxq
    rw [LinearMap.mem_ker] at hxp hxq
    have hxp' : Polynomial.aeval A p x = 0 := hxp
    have hxq' : Polynomial.aeval A q x = 0 := hxq
    have := congrArg (fun T : K →L[ℂ] K ↦ T x) h1
    change Polynomial.aeval A a (Polynomial.aeval A p x) +
      Polynomial.aeval A b (Polynomial.aeval A q x) = x at this
    rw [hxp', hxq', map_zero, map_zero, add_zero] at this
    exact this.symm

private lemma isCoprime_linear_pow {μ ν : ℂ} (h : μ ≠ ν) (m n : ℕ) :
    IsCoprime ((Polynomial.C μ - Polynomial.X) ^ m) ((Polynomial.C ν - Polynomial.X) ^ n) := by
  have h1 : IsCoprime (Polynomial.C μ - Polynomial.X) (Polynomial.C ν - Polynomial.X) := by
    refine ⟨Polynomial.C ((μ - ν)⁻¹), Polynomial.C (-((μ - ν)⁻¹)), ?_⟩
    have hne : μ - ν ≠ 0 := sub_ne_zero.mpr h
    calc Polynomial.C ((μ - ν)⁻¹) * (Polynomial.C μ - Polynomial.X) +
          Polynomial.C (-((μ - ν)⁻¹)) * (Polynomial.C ν - Polynomial.X)
        = Polynomial.C ((μ - ν)⁻¹ * (μ - ν)) := by simp [map_sub, map_mul, map_neg]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
  exact h1.pow

private lemma aeval_sub_X_pow {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (A : K →L[ℂ] K) (μ : ℂ) (m : ℕ) :
    Polynomial.aeval A ((Polynomial.C μ - Polynomial.X) ^ m) =
      (μ • ContinuousLinearMap.id ℂ K - A) ^ m := by
  simp only [map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one]
  rfl

private lemma ker_aeval_finset_prod {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (A : K →L[ℂ] K) {r : ℕ} (n : Fin r → ℕ) (lam : Fin r → ℂ) (hlam : Function.Injective lam)
    (s : Finset (Fin r)) :
    LinearMap.ker (Polynomial.aeval A
      (∏ j ∈ s, (Polynomial.C (lam j) - Polynomial.X) ^ n j)).toLinearMap =
      ⨆ j ∈ s, LinearMap.ker ((lam j • ContinuousLinearMap.id ℂ K - A) ^ n j).toLinearMap := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, map_one, Finset.notMem_empty, iSup_false, iSup_bot]
    exact LinearMap.ker_id
  | insert a s ha ih =>
    have hcop : IsCoprime ((Polynomial.C (lam a) - Polynomial.X) ^ n a)
        (∏ j ∈ s, (Polynomial.C (lam j) - Polynomial.X) ^ n j) :=
      IsCoprime.prod_right fun j hj ↦
        isCoprime_linear_pow (fun h ↦ ha (by rwa [hlam h])) (n a) (n j)
    rw [Finset.prod_insert ha, (ker_aeval_mul_of_isCoprime A hcop).1, ih, Finset.iSup_insert,
      aeval_sub_X_pow]

/-- **Lemma 4.20 (Aiena Lemma 1.76, Part 1)**: For distinct `λ_1, ..., λ_r ∈ ℂ` and any bounded
operator `A` on `K`, `ker (∏ (λ_j 1 - A)^{n_j}) = ⨆_j ker (λ_j 1 - A)^{n_j}`. -/
theorem lemma_4_19_ker_prod {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (A : K →L[ℂ] K) (r : ℕ) (n : Fin r → ℕ) (lam : Fin r → ℂ) (hlam : Function.Injective lam) :
    LinearMap.ker ((List.ofFn fun j : Fin r ↦
        (lam j • ContinuousLinearMap.id ℂ K - A) ^ n j).prod).toLinearMap =
      ⨆ j : Fin r, LinearMap.ker ((lam j • ContinuousLinearMap.id ℂ K - A) ^ n j).toLinearMap := by
  have hprod : (List.ofFn fun j : Fin r ↦ (lam j • ContinuousLinearMap.id ℂ K - A) ^ n j).prod =
      Polynomial.aeval A (∏ j : Fin r, (Polynomial.C (lam j) - Polynomial.X) ^ n j) := by
    rw [Fin.prod_univ_def, map_list_prod, List.map_map]
    congr 1
    rw [List.ofFn_eq_map]
    exact List.map_congr_left fun j _ ↦ (aeval_sub_X_pow A (lam j) (n j)).symm
  rw [hprod, ker_aeval_finset_prod A n lam hlam Finset.univ]
  simp

/-- **Lemma 4.20 (Aiena Lemma 1.76, Part 2)**: The generalized eigenspaces
`ker (λ_j 1 - A)^{n_j}` for distinct `λ_j` are independent (`iSupIndep`). -/
theorem lemma_4_19_iSupIndep {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (A : K →L[ℂ] K) (r : ℕ) (n : Fin r → ℕ) (lam : Fin r → ℂ) (hlam : Function.Injective lam) :
    iSupIndep (fun j : Fin r ↦
      LinearMap.ker ((lam j • ContinuousLinearMap.id ℂ K - A) ^ n j).toLinearMap) := by
  classical
  rw [iSupIndep_def]
  intro i
  have hcop : IsCoprime ((Polynomial.C (lam i) - Polynomial.X) ^ n i)
      (∏ j ∈ Finset.univ.erase i, (Polynomial.C (lam j) - Polynomial.X) ^ n j) :=
    IsCoprime.prod_right fun j hj ↦
      isCoprime_linear_pow (fun h ↦ (Finset.mem_erase.mp hj).1 (hlam h.symm)) (n i) (n j)
  have hdisj := (ker_aeval_mul_of_isCoprime A hcop).2
  rw [ker_aeval_finset_prod A n lam hlam (Finset.univ.erase i), aeval_sub_X_pow] at hdisj
  convert hdisj using 1
  simp [Finset.mem_erase]

/-! ### 4. Theorem 4.19 (`\label{T3}`) -/

/-- The CCR-domain `D(p, c)` of Theorem 4.19 (`\label{T3}`). -/
@[expose]
def polyCCRDomain (p : Polynomial ℂ) (c : ℂ) : Submodule ℂ ell2 :=
  Submodule.span ℂ {φ : ell2 | φ ∈ numberOp.domain ∧ ∃ α : ℂ,
    ‖p.eval α - 1‖ < 1 ∧ α * (Polynomial.derivative p).eval α + c * p.eval α = 0 ∧
    leftShift φ = α • φ}

/-- The domain `D(∑_{k ≥ 1} k⁻¹ N (1 - p(L))^k)` of Theorem 4.19 (`\label{T3}`). -/
@[expose]
def polySeriesSumDomain (p : Polynomial ℂ) : Submodule ℂ ell2 :=
  opSeriesDomain (fun k : ℕ ↦
    (((k + 1 : ℕ) : ℂ)⁻¹) • opComp numberOp
      (((ContinuousLinearMap.id ℂ ell2 - Polynomial.aeval leftShift p) ^ (k + 1)).toLinearMap.toPMap
        ⊤))

private lemma aeval_leftShift_mem_numberOp_domain (q : Polynomial ℂ) {φ : ell2}
    (hφ : φ ∈ numberOp.domain) :
    (Polynomial.aeval leftShift q) φ ∈ numberOp.domain := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add]; exact numberOp.domain.add_mem ih₁ ih₂
  | monomial m a =>
    have hval : (Polynomial.aeval leftShift (Polynomial.monomial m a)) φ =
        a • (leftShift ^ m) φ := by
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [hval]; exact numberOp.domain.smul_mem a (leftShift_pow_mem_numberOp_domain hφ)

private lemma opComm_numberOp_aeval_leftShift (q : Polynomial ℂ) {φ : ell2}
    (hφ : φ ∈ numberOp.domain) :
    numberOp ⟨(Polynomial.aeval leftShift q) φ, aeval_leftShift_mem_numberOp_domain q hφ⟩ -
      (Polynomial.aeval leftShift q) (numberOp ⟨φ, hφ⟩) =
      -(Polynomial.aeval leftShift (Polynomial.X * Polynomial.derivative q)) φ := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    have hadd : (⟨(Polynomial.aeval leftShift (q₁ + q₂)) φ,
        aeval_leftShift_mem_numberOp_domain (q₁ + q₂) hφ⟩ : numberOp.domain) =
        ⟨(Polynomial.aeval leftShift q₁) φ, aeval_leftShift_mem_numberOp_domain q₁ hφ⟩ +
        ⟨(Polynomial.aeval leftShift q₂) φ, aeval_leftShift_mem_numberOp_domain q₂ hφ⟩ :=
      Subtype.ext (by simp)
    rw [hadd, numberOp.map_add, map_add, map_add, mul_add, map_add]
    change _ - ((Polynomial.aeval leftShift q₁) (numberOp ⟨φ, hφ⟩) +
        (Polynomial.aeval leftShift q₂) (numberOp ⟨φ, hφ⟩)) =
      -((Polynomial.aeval leftShift (Polynomial.X * Polynomial.derivative q₁)) φ +
        (Polynomial.aeval leftShift (Polynomial.X * Polynomial.derivative q₂)) φ)
    rw [neg_add, ← ih₁, ← ih₂]; abel
  | monomial m a =>
    have hval : (Polynomial.aeval leftShift (Polynomial.monomial m a)) φ =
        a • (leftShift ^ m) φ := by
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hvalN : (Polynomial.aeval leftShift (Polynomial.monomial m a)) (numberOp ⟨φ, hφ⟩) =
        a • (leftShift ^ m) (numberOp ⟨φ, hφ⟩) := by
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hsub : (⟨(Polynomial.aeval leftShift (Polynomial.monomial m a)) φ,
        aeval_leftShift_mem_numberOp_domain (Polynomial.monomial m a) hφ⟩ : numberOp.domain) =
        a • ⟨(leftShift ^ m) φ, leftShift_pow_mem_numberOp_domain hφ⟩ := Subtype.ext hval
    rw [hsub, numberOp.map_smul, hvalN, ← smul_sub, opComm_numberOp_leftShift_pow m hφ,
      Polynomial.derivative_monomial]
    cases m with
    | zero => simp
    | succ m =>
      rw [Polynomial.X_mul_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
      simp only [smul_smul, FunLike.coe_smul, Pi.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
        ← neg_smul]
      congr 1; push_cast; ring

private lemma aeval_leftShift_of_eigenvec (q : Polynomial ℂ) {φ : ell2} {α : ℂ}
    (hL : leftShift φ = α • φ) :
    (Polynomial.aeval leftShift q) φ = q.eval α • φ := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂, add_smul]
  | monomial m a =>
    have hpow : ∀ n : ℕ, (leftShift ^ n) φ = α ^ n • φ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hL, smul_smul, pow_succ, mul_comm]
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow m, smul_smul]

private lemma oneSub_poly_pow_mem (p : Polynomial ℂ) (k : ℕ) (ψ : ell2) :
    ψ ∈ ((oneSubOp ((Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤)).pow k).domain := by
  induction k generalizing ψ with
  | zero => rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
  | succ k ih =>
    rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
    exact ⟨by rw [oneSubOp_domain]; exact Submodule.mem_top, ih _⟩

private lemma oneSub_poly_pow_apply (p : Polynomial ℂ) (k : ℕ) (ψ : ell2)
    (h : ψ ∈ ((oneSubOp ((Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤)).pow k).domain) :
    (oneSubOp ((Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤)).pow k ⟨ψ, h⟩ =
      ((ContinuousLinearMap.id ℂ ell2 - Polynomial.aeval leftShift p) ^ k) ψ := by
  induction k generalizing ψ with
  | zero => rw [LinearPMap.pow_zero_apply]; rfl
  | succ k ih =>
    rw [LinearPMap.pow_succ_apply]
    have h1 : (oneSubOp ((Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤)).pow k
        ⟨oneSubOp ((Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤)
          ⟨ψ, LinearPMap.domainPow_succ_le_domain _ k h⟩, LinearPMap.apply_mem_domainPow h⟩ =
        ((ContinuousLinearMap.id ℂ ell2 - Polynomial.aeval leftShift p) ^ k)
          (oneSubOp ((Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤)
            ⟨ψ, LinearPMap.domainPow_succ_le_domain _ k h⟩) :=
      ih _ (LinearPMap.apply_mem_domainPow h)
    rw [h1, pow_succ]
    rfl

private lemma opComm_numberOp_oneSub_poly_pow (p : Polynomial ℂ) (k : ℕ) {φ : ell2}
    (hφ : φ ∈ numberOp.domain) :
    let B : ell2 →L[ℂ] ell2 := ContinuousLinearMap.id ℂ ell2 - Polynomial.aeval leftShift p
    ∃ hN : (B ^ (k + 1)) φ ∈ numberOp.domain,
      numberOp ⟨(B ^ (k + 1)) φ, hN⟩ - (B ^ (k + 1)) (numberOp ⟨φ, hφ⟩) =
        ((k + 1 : ℕ) : ℂ) • (B ^ k)
          ((Polynomial.aeval leftShift (Polynomial.X * Polynomial.derivative p)) φ) := by
  intro B
  have hB : B = Polynomial.aeval leftShift (1 - p) := by
    rw [map_sub, map_one]; rfl
  have hBk : B ^ (k + 1) = Polynomial.aeval leftShift ((1 - p) ^ (k + 1)) := by
    rw [hB, map_pow]
  have hmem := aeval_leftShift_mem_numberOp_domain ((1 - p) ^ (k + 1)) hφ
  have hcomm := opComm_numberOp_aeval_leftShift ((1 - p) ^ (k + 1)) hφ
  have hN : (B ^ (k + 1)) φ ∈ numberOp.domain := hBk ▸ hmem
  refine ⟨hN, ?_⟩
  have hsub : (⟨(B ^ (k + 1)) φ, hN⟩ : numberOp.domain) =
      ⟨(Polynomial.aeval leftShift ((1 - p) ^ (k + 1))) φ, hmem⟩ :=
    Subtype.ext (congrFun (congrArg DFunLike.coe hBk) φ)
  rw [hsub, hBk, hcomm]
  have hder : Polynomial.derivative ((1 - p) ^ (k + 1)) =
      -(Polynomial.C ((k + 1 : ℕ) : ℂ) * ((1 - p) ^ k * Polynomial.derivative p)) := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub]
    simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]; ring
  have hmul : Polynomial.X * Polynomial.derivative ((1 - p) ^ (k + 1)) =
      -(Polynomial.C ((k + 1 : ℕ) : ℂ) *
        ((1 - p) ^ k * (Polynomial.X * Polynomial.derivative p))) := by
    rw [hder]; ring
  rw [hmul, map_neg, neg_apply, neg_neg, map_mul, map_mul, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, map_pow, ← hB]
  rfl

/-- **Theorem 4.19 (`\label{T3}`, Part 1)**: If `c ≠ 0` and there exists `α ∈ 𝔻` with
`α p'(α) + c p(α) = 0` and `|p(α) - 1| < 1`, then `D(p, c) ≠ {0}` and
`[N, -(i/c) log p(L)] = -i 1` on `D(p, c)`. -/
theorem theorem_4_18_part1 (p : Polynomial ℂ) {c : ℂ} (hc : c ≠ 0)
    (hex : ∃ α : ℂ, ‖α‖ < 1 ∧ α * (Polynomial.derivative p).eval α + c * p.eval α = 0 ∧
      ‖p.eval α - 1‖ < 1) :
    polyCCRDomain p c ≠ ⊥ ∧
      IsCCRDomain numberOp
        ((-(Complex.I / c)) • opLog ((Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤))
        (polyCCRDomain p c) := by
  set P : ell2 →ₗ.[ℂ] ell2 := (Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤
  set S : ell2 →ₗ.[ℂ] ell2 := (-(Complex.I / c)) • opLog P
  set B : ell2 →L[ℂ] ell2 := ContinuousLinearMap.id ℂ ell2 - Polynomial.aeval leftShift p
  have hB_aeval : B = Polynomial.aeval leftShift (1 - p) := by rw [map_sub, map_one]; rfl
  have hne : polyCCRDomain p c ≠ ⊥ := by
    obtain ⟨α, hα, hroot, hdisk⟩ := hex
    have hN : shiftEigenvector α hα ∈ numberOp.domain := by
      rw [mem_numberOp_domain_iff]
      have hlt : ‖‖α‖ ^ 2‖ < 1 := by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg α]
      exact (summable_pow_mul_geometric_of_norm_lt_one 2 hlt).congr fun n ↦ by
        simp [shiftEigenvector_apply, norm_pow, ← pow_mul, mul_comm n 2]
    intro hbot
    have hmem : shiftEigenvector α hα ∈ polyCCRDomain p c :=
      Submodule.subset_span ⟨hN, α, hdisk, hroot, leftShift_shiftEigenvector α hα⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact shiftEigenvector_ne_zero α hα hmem
  have hgen : ∀ φ ∈ {φ : ell2 | φ ∈ numberOp.domain ∧ ∃ α : ℂ,
      ‖p.eval α - 1‖ < 1 ∧ α * (Polynomial.derivative p).eval α + c * p.eval α = 0 ∧
      leftShift φ = α • φ},
      ∃ h : φ ∈ (opComm numberOp S).domain, opComm numberOp S ⟨φ, h⟩ = (-Complex.I) • φ := by
    rintro φ ⟨hφN, α, hdisk, hroot, hL⟩
    have h1 : ‖1 - p.eval α‖ < 1 := by rwa [norm_sub_rev]
    have hpα : p.eval α ≠ 0 := fun hz ↦ by
      rw [hz, sub_zero, norm_one] at h1; exact lt_irrefl _ h1
    have hPφ : ∃ h : φ ∈ P.domain, P ⟨φ, h⟩ = p.eval α • φ :=
      ⟨Submodule.mem_top, aeval_leftShift_of_eigenvec p hL⟩
    obtain ⟨hlogφ, hlogφ_eq⟩ := opLog_of_eigenvec hPφ h1
    have hlogφS : φ ∈ S.domain := hlogφ
    have hNlogφ : S ⟨φ, hlogφS⟩ ∈ numberOp.domain := by
      change (-(Complex.I / c)) • opLog P ⟨φ, hlogφ⟩ ∈ numberOp.domain
      rw [hlogφ_eq]; exact numberOp.domain.smul_mem _ (numberOp.domain.smul_mem _ hφN)
    have hdomN : ∀ k : ℕ, numberOp ⟨φ, hφN⟩ ∈
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1)).domain :=
      fun k ↦ oneSub_poly_pow_mem p (k + 1) _
    have hNterm : ∀ k : ℕ,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1)) ⟨numberOp ⟨φ, hφN⟩, hdomN k⟩ =
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * (1 - p.eval α) ^ (k + 1)) • numberOp ⟨φ, hφN⟩ +
        ((1 - p.eval α) ^ k * (α * (Polynomial.derivative p).eval α)) • φ := fun k ↦ by
      change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1) ⟨numberOp ⟨φ, hφN⟩, hdomN k⟩ = _
      rw [oneSub_poly_pow_apply p (k + 1)]
      obtain ⟨hNB, hcomm⟩ := opComm_numberOp_oneSub_poly_pow p k hφN
      have hBφ : (B ^ (k + 1)) φ = (1 - p.eval α) ^ (k + 1) • φ := by
        rw [hB_aeval, ← map_pow, aeval_leftShift_of_eigenvec _ hL]
        simp [Polynomial.eval_pow]
      have hNB_eq : numberOp ⟨(B ^ (k + 1)) φ, hNB⟩ =
          (1 - p.eval α) ^ (k + 1) • numberOp ⟨φ, hφN⟩ := by
        have harg : (⟨(B ^ (k + 1)) φ, hNB⟩ : numberOp.domain) =
            (1 - p.eval α) ^ (k + 1) • ⟨φ, hφN⟩ := Subtype.ext hBφ
        rw [harg, numberOp.map_smul]
      have hB_xp : (B ^ k)
          ((Polynomial.aeval leftShift (Polynomial.X * Polynomial.derivative p)) φ) =
          ((1 - p.eval α) ^ k * (α * (Polynomial.derivative p).eval α)) • φ := by
        have h2 := aeval_leftShift_of_eigenvec
          ((1 - p) ^ k * (Polynomial.X * Polynomial.derivative p)) hL
        rw [map_mul, map_pow, ← hB_aeval] at h2
        simpa [Polynomial.eval_pow, Polynomial.eval_mul] using h2
      have hsolve : (B ^ (k + 1)) (numberOp ⟨φ, hφN⟩) =
          (1 - p.eval α) ^ (k + 1) • numberOp ⟨φ, hφN⟩ - ((k + 1 : ℕ) : ℂ) •
            (((1 - p.eval α) ^ k * (α * (Polynomial.derivative p).eval α)) • φ) := by
        rw [hNB_eq, hB_xp] at hcomm
        exact eq_sub_of_add_eq' (eq_add_of_sub_eq hcomm).symm
      rw [hsolve, smul_sub, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk1]
    have hgeom_sum : HasSum
        (fun k : ℕ ↦ (1 - p.eval α) ^ k * (α * (Polynomial.derivative p).eval α)) (-c) := by
      have h := (hasSum_geometric_of_norm_lt_one h1).mul_right
        (α * (Polynomial.derivative p).eval α)
      have hval : (1 - (1 - p.eval α))⁻¹ * (α * (Polynomial.derivative p).eval α) = -c := by
        rw [sub_sub_cancel]
        have heq : α * (Polynomial.derivative p).eval α = -c * p.eval α := by
          linear_combination hroot
        rw [heq]; field_simp [hpα]
      rwa [hval] at h
    have htendN : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1)) ⟨numberOp ⟨φ, hφN⟩, hdomN k⟩)
        atTop (𝓝 (Complex.log (p.eval α) • numberOp ⟨φ, hφN⟩ + (-c) • φ)) := by
      simp_rw [hNterm, Finset.sum_add_distrib, ← Finset.sum_smul]
      exact ((hasSum_neg_log_series h1).tendsto_sum_nat.smul_const _).add
        (hgeom_sum.tendsto_sum_nat.smul_const _)
    have hlogN : numberOp ⟨φ, hφN⟩ ∈ (opLog P).domain := ⟨hdomN, _, htendN⟩
    have hlogNS : numberOp ⟨φ, hφN⟩ ∈ S.domain := hlogN
    have hlogN_eq : opLog P ⟨numberOp ⟨φ, hφN⟩, hlogN⟩ =
        Complex.log (p.eval α) • numberOp ⟨φ, hφN⟩ + (-c) • φ :=
      opSeries_apply_eq hdomN htendN
    refine ⟨mem_opComm_domain_iff.mpr ⟨⟨hlogφS, hNlogφ⟩, ⟨hφN, hlogNS⟩⟩, ?_⟩
    rw [opComm_apply hlogφS hNlogφ hφN hlogNS]
    have harg : (⟨S ⟨φ, hlogφS⟩, hNlogφ⟩ : numberOp.domain) =
        (-(Complex.I / c) * Complex.log (p.eval α)) • ⟨φ, hφN⟩ := by
      apply Subtype.ext; change (-(Complex.I / c)) • opLog P ⟨φ, hlogφ⟩ = _
      rw [hlogφ_eq, smul_smul]; rfl
    rw [harg, numberOp.map_smul]
    change _ - (-(Complex.I / c)) • opLog P ⟨numberOp ⟨φ, hφN⟩, hlogN⟩ = _
    rw [hlogN_eq, smul_add, smul_smul, smul_smul, sub_add_eq_sub_sub, sub_self, zero_sub,
      ← neg_smul]
    congr 1; field_simp [hc]
  have hdom : polyCCRDomain p c ≤ (opComm numberOp S).domain :=
    Submodule.span_le.mpr fun φ hφ ↦ (hgen φ hφ).1
  refine ⟨hne, hne, hdom, fun ⟨φ, hφ⟩ ↦ Submodule.span_induction (fun g hg ↦ (hgen g hg).2)
    (by change opComm numberOp S 0 = _; simp)
    (fun x y hx hy ihx ihy ↦ by
      change opComm numberOp S (⟨x, hdom hx⟩ + ⟨y, hdom hy⟩) = (-Complex.I) • (x + y)
      rw [(opComm numberOp S).map_add, ihx, ihy, smul_add])
    (fun a x hx ihx ↦ by
      change opComm numberOp S (a • ⟨x, hdom hx⟩) = (-Complex.I) • (a • x)
      rw [(opComm numberOp S).map_smul, ihx, smul_comm]) hφ⟩

private lemma finite_ker_sub_leftShift_pow (μ : ℂ) (m : ℕ) :
    Module.Finite ℂ
      (LinearMap.ker ((μ • ContinuousLinearMap.id ℂ ell2 - leftShift) ^ m).toLinearMap) := by
  let ev : LinearMap.ker ((μ • ContinuousLinearMap.id ℂ ell2 - leftShift) ^ m).toLinearMap →ₗ[ℂ]
      (Fin m → ℂ) :=
    { toFun := fun φ i ↦ φ.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    have hrec : ∀ k : ℕ, ∀ φ : ell2,
        ((μ • ContinuousLinearMap.id ℂ ell2 - leftShift) ^ k) φ = 0 →
        (∀ i < k, φ i = 0) → φ = 0 := fun k ↦ by
      induction k with
      | zero => intro φ h0 _; simpa using h0
      | succ k ih =>
        intro φ h0 hinit
        set ψ : ell2 := (μ • ContinuousLinearMap.id ℂ ell2 - leftShift) φ
        have hψ0 : ((μ • ContinuousLinearMap.id ℂ ell2 - leftShift) ^ k) ψ = 0 := by
          simpa [ψ, pow_succ] using h0
        have hψinit : ∀ i < k, ψ i = 0 := fun i hi ↦ by
          change μ * φ i - φ (i + 1) = 0
          rw [hinit i (by omega), hinit (i + 1) (by omega)]; ring
        have hψ : ψ = 0 := ih ψ hψ0 hψinit
        ext n
        change φ n = 0
        induction n with
        | zero => exact hinit 0 (Nat.zero_lt_succ k)
        | succ n ihn =>
          have hn := congrArg (fun v : ell2 ↦ v n) hψ
          change μ * φ n - φ (n + 1) = 0 at hn
          rw [ihn, mul_zero, zero_sub, neg_eq_zero] at hn
          exact hn
    intro ⟨φ, hφ⟩ hev
    apply Subtype.ext
    exact hrec m φ hφ fun i hi ↦ congrFun hev ⟨i, hi⟩
  exact Module.Finite.of_injective ev hinj

private lemma finite_ker_aeval_leftShift {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    Module.Finite ℂ (LinearMap.ker (Polynomial.aeval leftShift Q).toLinearMap) := by
  classical
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hfac := hsplit.eq_prod_roots
  let s : Finset ℂ := Q.roots.toFinset
  let e : Fin s.card ≃ s := s.equivFin.symm
  let lam : Fin s.card → ℂ := fun j ↦ (e j).1
  let mult : Fin s.card → ℕ := fun j ↦ Q.roots.count (lam j)
  have hlam : Function.Injective lam := fun i j h ↦ e.injective (Subtype.ext h)
  have hprod_eq : (Q.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
      ∏ j : Fin s.card, (Polynomial.X - Polynomial.C (lam j)) ^ mult j := by
    rw [Finset.prod_multiset_map_count]
    change ∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ Q.roots.count a = _
    rw [← Finset.prod_coe_sort s (fun a ↦ (Polynomial.X - Polynomial.C a) ^ Q.roots.count a)]
    exact (Equiv.prod_comp e
      (fun x : s ↦ (Polynomial.X - Polynomial.C x.1) ^ Q.roots.count x.1)).symm
  let sign : ℂ := ∏ j : Fin s.card, (-1 : ℂ) ^ mult j
  have hQ_eq : Q = Polynomial.C (Q.leadingCoeff * sign) *
      ∏ j : Fin s.card, (Polynomial.C (lam j) - Polynomial.X) ^ mult j := by
    conv_lhs => rw [hfac, hprod_eq]
    have hflip : (∏ j : Fin s.card, (Polynomial.X - Polynomial.C (lam j)) ^ mult j) =
        Polynomial.C sign * ∏ j : Fin s.card, (Polynomial.C (lam j) - Polynomial.X) ^ mult j := by
      simp only [sign, map_prod, map_pow, map_neg, map_one, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← mul_pow]; congr 1; ring
    rw [hflip, ← mul_assoc, ← map_mul]
  have hcoeff_ne : Q.leadingCoeff * sign ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hprod_aeval : Polynomial.aeval leftShift
      (∏ j : Fin s.card, (Polynomial.C (lam j) - Polynomial.X) ^ mult j) =
      (List.ofFn fun j : Fin s.card ↦
        (lam j • ContinuousLinearMap.id ℂ ell2 - leftShift) ^ mult j).prod := by
    rw [Fin.prod_univ_def, map_list_prod, List.map_map, List.ofFn_eq_map]
    congr 1; exact List.map_congr_left fun j _ ↦ aeval_sub_X_pow leftShift (lam j) (mult j)
  have hker_eq : LinearMap.ker (Polynomial.aeval leftShift Q).toLinearMap =
      LinearMap.ker ((List.ofFn fun j : Fin s.card ↦
        (lam j • ContinuousLinearMap.id ℂ ell2 - leftShift) ^ mult j).prod).toLinearMap := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [hQ_eq, map_mul, hprod_aeval, mul_apply_eq_comp, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
    change (Q.leadingCoeff * sign) • ((List.ofFn fun j : Fin s.card ↦
      (lam j • ContinuousLinearMap.id ℂ ell2 - leftShift) ^ mult j).prod x) = 0 ↔ _
    rw [smul_eq_zero, or_iff_right hcoeff_ne]
  rw [hker_eq, lemma_4_19_ker_prod leftShift s.card mult lam hlam]
  have hfin_sup : ∀ U V : Submodule ℂ ell2,
      Module.Finite ℂ U → Module.Finite ℂ V → Module.Finite ℂ (U ⊔ V : Submodule ℂ ell2) :=
    fun U V _ _ ↦ by
      let f : U × V →ₗ[ℂ] (U ⊔ V : Submodule ℂ ell2) :=
        (Submodule.inclusion (le_sup_left : U ≤ U ⊔ V)).coprod
          (Submodule.inclusion (le_sup_right : V ≤ U ⊔ V))
      refine Module.Finite.of_surjective f ?_
      rintro ⟨z, hz⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  let K : Fin s.card → Submodule ℂ ell2 := fun j ↦
    LinearMap.ker ((lam j • ContinuousLinearMap.id ℂ ell2 - leftShift) ^ mult j).toLinearMap
  have hfin_finset : ∀ t : Finset (Fin s.card), Module.Finite ℂ ↥(⨆ j ∈ t, K j) :=
    fun t ↦ by
      induction t using Finset.induction with
      | empty =>
        have hbot : (⨆ j ∈ (∅ : Finset (Fin s.card)), K j) = (⊥ : Submodule ℂ ell2) := by simp
        rw [hbot]; infer_instance
      | insert a t _ iht =>
        rw [Finset.iSup_insert]
        exact hfin_sup (K a) (⨆ j ∈ t, K j) (finite_ker_sub_leftShift_pow (lam a) (mult a)) iht
  have huniv : (⨆ j : Fin s.card, K j) = ⨆ j ∈ Finset.univ, K j := by simp
  change Module.Finite ℂ ↥(⨆ j : Fin s.card, K j)
  rw [huniv]
  exact hfin_finset Finset.univ

/-- **Theorem 4.19 (`\label{T3}`, Part 2)**: If `p` is not a monomial `a X^m`, then any
CCR-domain `D ≤ D(∑ k⁻¹ N (1 - p(L))^k)` for `N` and `c' log p(L)` is finite-dimensional. -/
theorem theorem_4_18_part2 (p : Polynomial ℂ)
    (hnotmon : ¬ ∃ (a : ℂ) (m : ℕ), p = Polynomial.C a * Polynomial.X ^ m)
    (c' : ℂ) (D : Submodule ℂ ell2) (hD_le : D ≤ polySeriesSumDomain p)
    (hccr : IsCCRDomain numberOp
      (c' • opLog ((Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤)) D) :
    Module.Finite ℂ D := by
  set P : ell2 →ₗ.[ℂ] ell2 := (Polynomial.aeval leftShift p).toLinearMap.toPMap ⊤
  set B : ell2 →L[ℂ] ell2 := ContinuousLinearMap.id ℂ ell2 - Polynomial.aeval leftShift p
  obtain ⟨hne, hcomm_dom, hcomm_eq⟩ := hccr
  have hc' : c' ≠ 0 := by
    intro hc0; subst hc0
    obtain ⟨φ, hφD, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h := hcomm_eq ⟨φ, hφD⟩
    obtain ⟨⟨hlog, hNlog⟩, ⟨hN, hlogN⟩⟩ := mem_opComm_domain_iff.mp (hcomm_dom hφD)
    rw [opComm_apply hlog hNlog hN hlogN] at h
    have h0a : ((0 : ℂ) • opLog P) ⟨φ, hlog⟩ = 0 := by
      change (0 : ℂ) • opLog P ⟨φ, hlog⟩ = 0; simp
    have h0b : ((0 : ℂ) • opLog P) ⟨numberOp ⟨φ, hN⟩, hlogN⟩ = 0 := by
      change (0 : ℂ) • opLog P ⟨numberOp ⟨φ, hN⟩, hlogN⟩ = 0; simp
    have harg : (⟨((0 : ℂ) • opLog P) ⟨φ, hlog⟩, hNlog⟩ : numberOp.domain) = 0 := Subtype.ext h0a
    rw [harg, numberOp.map_zero, h0b, sub_zero] at h
    exact hφ0 ((smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  set c : ℂ := (-Complex.I) / c'
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc'
  set Q : Polynomial ℂ := Polynomial.X * Polynomial.derivative p + Polynomial.C c * p
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hcoeff : ∀ n : ℕ, ((n : ℂ) + c) * p.coeff n = 0 := fun n ↦ by
      have hn : Q.coeff n = 0 := by rw [hQ0, Polynomial.coeff_zero]
      cases n with
      | zero => simpa [Q] using hn
      | succ n =>
        simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
          Polynomial.coeff_C_mul] at hn
        push_cast at hn ⊢; linear_combination hn
    by_cases hex : ∃ m : ℕ, (m : ℂ) + c = 0
    · obtain ⟨m, hm⟩ := hex
      apply hnotmon; refine ⟨p.coeff m, m, ?_⟩
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hnm : n = m
      · subst hnm; simp
      · simp only [hnm, ↓reduceIte, mul_zero]
        have hne_nc : (n : ℂ) + c ≠ 0 :=
          fun h ↦ hnm (Nat.cast_injective (by linear_combination h - hm))
        exact (mul_eq_zero.mp (hcoeff n)).resolve_left hne_nc
    · apply hnotmon; refine ⟨0, 0, ?_⟩
      ext n; simp only [map_zero, zero_mul, Polynomial.coeff_zero]
      exact (mul_eq_zero.mp (hcoeff n)).resolve_left fun h ↦ hex ⟨n, h⟩
  have hD_ker : D ≤ LinearMap.ker (Polynomial.aeval leftShift Q).toLinearMap := by
    intro φ hφD
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    obtain ⟨⟨hlog, hNlog⟩, ⟨hN, hlogN⟩⟩ := mem_opComm_domain_iff.mp (hcomm_dom hφD)
    have hNlog' : opLog P ⟨φ, hlog⟩ ∈ numberOp.domain := by
      have h1 : (c'⁻¹) • (c' • opLog P) ⟨φ, hlog⟩ ∈ numberOp.domain :=
        numberOp.domain.smul_mem c'⁻¹ hNlog
      simpa [inv_smul_smul₀ hc'] using h1
    have hcomm_log : numberOp ⟨opLog P ⟨φ, hlog⟩, hNlog'⟩ -
        opLog P ⟨numberOp ⟨φ, hN⟩, hlogN⟩ = c • φ := by
      have h := hcomm_eq ⟨φ, hφD⟩
      rw [opComm_apply hlog hNlog hN hlogN] at h
      have harg : (⟨(c' • opLog P) ⟨φ, hlog⟩, hNlog⟩ : numberOp.domain) =
          c' • ⟨opLog P ⟨φ, hlog⟩, hNlog'⟩ := rfl
      rw [harg, numberOp.map_smul] at h
      change c' • numberOp ⟨opLog P ⟨φ, hlog⟩, hNlog'⟩ -
        c' • opLog P ⟨numberOp ⟨φ, hN⟩, hlogN⟩ = (-Complex.I) • φ at h
      rw [← smul_sub] at h
      have := congrArg (c'⁻¹ • ·) h
      rw [inv_smul_smul₀ hc', smul_smul] at this
      simpa [c, div_eq_inv_mul] using this
    obtain ⟨hSdom, L_S, hL_S⟩ := mem_opSeriesDomain_iff.mp (hD_le hφD)
    obtain ⟨hlog_dom, L_log, hL_log⟩ := mem_opSeriesDomain_iff.mp hlog
    obtain ⟨hlogN_dom, L_logN, hL_logN⟩ := mem_opSeriesDomain_iff.mp hlogN
    have hlog_eq : opLog P ⟨φ, hlog⟩ = L_log := opSeries_apply_eq hlog_dom hL_log
    have hlogN_eq : opLog P ⟨numberOp ⟨φ, hN⟩, hlogN⟩ = L_logN :=
      opSeries_apply_eq hlogN_dom hL_logN
    have hNL_eq : -L_S = numberOp ⟨opLog P ⟨φ, hlog⟩, hNlog'⟩ := by
      ext n
      have hev1 : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K,
          (((k + 1 : ℕ) : ℂ)⁻¹) • opComp numberOp ((B ^ (k + 1)).toLinearMap.toPMap ⊤)
            ⟨φ, hSdom k⟩) n) atTop (𝓝 (L_S n)) :=
        ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous.tendsto L_S).comp hL_S
      have hev2 : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1)) ⟨φ, hlog_dom k⟩) n)
          atTop (𝓝 (L_log n)) :=
        ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous.tendsto L_log).comp hL_log
      have hev2' : Tendsto (fun K : ℕ ↦ -((n : ℂ) * (∑ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1)) ⟨φ, hlog_dom k⟩) n))
          atTop (𝓝 (-((n : ℂ) * L_log n))) := (hev2.const_mul (n : ℂ)).neg
      have hcongr : ∀ K : ℕ,
          (∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℂ)⁻¹) •
            opComp numberOp ((B ^ (k + 1)).toLinearMap.toPMap ⊤) ⟨φ, hSdom k⟩) n =
          -((n : ℂ) * (∑ k ∈ Finset.range K,
            ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1)) ⟨φ, hlog_dom k⟩) n) := fun K ↦ by
        rw [lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (((k + 1 : ℕ) : ℂ)⁻¹) * ((n : ℂ) * (B ^ (k + 1)) φ n) =
          -((n : ℂ) * ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * ((oneSubOp P).pow (k + 1) ⟨φ, hlog_dom k⟩) n))
        rw [oneSub_poly_pow_apply p (k + 1)]; ring
      have huniq := tendsto_nhds_unique hev1 (hev2'.congr fun K ↦ (hcongr K).symm)
      change -(L_S n) = (n : ℂ) * opLog P ⟨φ, hlog⟩ n
      rw [huniq, neg_neg, hlog_eq]
    set w : ell2 := (Polynomial.aeval leftShift (Polynomial.X * Polynomial.derivative p)) φ
    have hT_eq : ∀ K : ℕ, (∑ k ∈ Finset.range K, (B ^ k) w) =
        (∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℂ)⁻¹) •
          opComp numberOp ((B ^ (k + 1)).toLinearMap.toPMap ⊤) ⟨φ, hSdom k⟩) +
        (∑ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1))
            ⟨numberOp ⟨φ, hN⟩, hlogN_dom k⟩) := fun K ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      obtain ⟨hNB, hcomm⟩ := opComm_numberOp_oneSub_poly_pow p k hN
      have h1 : (((k + 1 : ℕ) : ℂ)⁻¹) •
          opComp numberOp ((B ^ (k + 1)).toLinearMap.toPMap ⊤) ⟨φ, hSdom k⟩ =
          (((k + 1 : ℕ) : ℂ)⁻¹) • numberOp ⟨(B ^ (k + 1)) φ, hNB⟩ := rfl
      have h2 : ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1))
          ⟨numberOp ⟨φ, hN⟩, hlogN_dom k⟩ =
          (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (B ^ (k + 1)) (numberOp ⟨φ, hN⟩) := by
        change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp P).pow (k + 1)
          ⟨numberOp ⟨φ, hN⟩, hlogN_dom k⟩ = _
        rw [oneSub_poly_pow_apply p (k + 1)]
      rw [h1, h2, neg_smul, ← sub_eq_add_neg, ← smul_sub, hcomm, smul_smul]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [inv_mul_cancel₀ hk1, one_smul]
    have hT_tend : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, (B ^ k) w) atTop
        (𝓝 (L_S + L_logN)) := by
      simp_rw [hT_eq]; exact hL_S.add hL_logN
    have hlim_eq : L_S + L_logN = (-c) • φ := by
      have h1 : L_S = -numberOp ⟨opLog P ⟨φ, hlog⟩, hNlog'⟩ := by
        rw [← neg_neg L_S, hNL_eq]
      rw [h1, ← hlogN_eq, add_comm, ← sub_eq_add_neg, ← neg_sub, hcomm_log, neg_smul]
    rw [hlim_eq] at hT_tend
    have hBk_zero : Tendsto (fun K : ℕ ↦ (B ^ K) w) atTop (𝓝 0) := by
      have hdiff := (hT_tend.comp (tendsto_add_atTop_nat 1)).sub hT_tend
      rw [sub_self] at hdiff
      exact hdiff.congr fun K ↦ by
        simp only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left]
    have htele : ∀ K : ℕ, (Polynomial.aeval leftShift p) (∑ k ∈ Finset.range K, (B ^ k) w) =
        w - (B ^ K) w := fun K ↦ by
      have hP_eq : Polynomial.aeval leftShift p = ContinuousLinearMap.id ℂ ell2 - B := by
        simp [B]
      rw [hP_eq, map_sum]
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        change w - (B ^ K) w + ((B ^ K) w - B ((B ^ K) w)) = w - (B ^ (K + 1)) w
        rw [pow_succ', mul_apply_eq_comp]; abel
    have hlhs : Tendsto (fun K : ℕ ↦ (Polynomial.aeval leftShift p)
        (∑ k ∈ Finset.range K, (B ^ k) w)) atTop
        (𝓝 ((Polynomial.aeval leftShift p) ((-c) • φ))) :=
      ((Polynomial.aeval leftShift p).continuous.tendsto _).comp hT_tend
    have hrhs : Tendsto (fun K : ℕ ↦ w - (B ^ K) w) atTop (𝓝 w) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hBk_zero
    have heq := tendsto_nhds_unique hlhs (hrhs.congr fun K ↦ (htele K).symm)
    rw [map_smul, neg_smul] at heq
    have hQφ : (Polynomial.aeval leftShift Q) φ = w + c • (Polynomial.aeval leftShift p) φ := by
      simp [Q, w, Algebra.algebraMap_eq_smul_one]
    rw [hQφ, ← heq, neg_add_cancel]
  have : Module.Finite ℂ (LinearMap.ker (Polynomial.aeval leftShift Q).toLinearMap) :=
    finite_ker_aeval_leftShift hQ_ne
  exact Module.Finite.of_injective (Submodule.inclusion hD_ker)
    (Submodule.inclusion_injective hD_ker)

end Papers.arxiv_2404_12286

end
