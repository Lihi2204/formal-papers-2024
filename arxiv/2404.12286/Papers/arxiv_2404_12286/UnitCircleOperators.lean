module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v1),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.Classification
public import Papers.arxiv_2404_12286.ToeplitzBounded

import Mathlib.Analysis.PSeries

/-!
# Classification of Conjugate Operators on the Unit Circle: `𝒯_{∂𝔻}` (Theorem 6.4)

Formalization of Section 6.3 (**Theorem 6.4 (`\label{Y3}`)**) of Fumio Hiroshima and
Noriaki Teranishi, *Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v1`).

For `ω ∈ ∂𝔻` (`‖ω‖ = 1`) and `m ≥ 1`, the operator
`L_{m, ω} = (i / m) (Log(ω 1 - L^m) - Log(ω̄ 1 - (L*)^m))`
is bounded and symmetric on its dense domain `D(L_{m, ω}) ⊇ ell2Fin`, its closure is a bounded
self-adjoint Toeplitz operator on `ℓ²(ℕ)` (generalizing Galapon's time operator `T_G` at
`m = 1, ω = 1`), its CCR-domain `D(N L_{m, ω}) ∩ D(L_{m, ω} N)` is dense in `ℓ²(ℕ)` and
contained in `{φ ∈ ℓ¹(ℕ) | ∀ l < m, ∑' j, ω̄^j φ(l + m j) = 0}`, and
`[N, L_{m, ω}] φ = -i φ` holds on the entire commutator domain `D(N L_{m, ω}) ∩ D(L_{m, ω} N)`.

## Main declarations

- `opLOmega`: `L_{m, ω} = (i / m) (Log(ω 1 - L^m) - Log(ω̄ 1 - (L*)^m))`.
- `galaponMOp`: the bounded self-adjoint Toeplitz extension of `opLOmega ω m` on `ℓ²(ℕ)`.
- `opLOmega_eq_galaponMOp`: `opLOmega ω m` coincides with `galaponMOp` on its domain.
- `isBoundedOp_opLOmega`, `isSymmetricOp_opLOmega`: boundedness and symmetry of `opLOmega ω m`.
- `opCommDomain_numberOp_opLOmega_subset_zero_sum`: every `φ ∈ D(N L_{m, ω}) ∩ D(L_{m, ω} N)`
  satisfies `∑' j, ω̄^j φ(l + m j) = 0` for all `l < m`.
- `opComm_numberOp_opLOmega_on_domain`: `[N, L_{m, ω}] φ = -i φ` on `D(N L_{m, ω}) ∩ D(L_{m, ω} N)`.
- `dense_opCommDomain_numberOp_opLOmega`: `D(N L_{m, ω}) ∩ D(L_{m, ω} N)` is dense in `ℓ²(ℕ)`.
- `isTimeOperator_numberOp_opLOmega`: **Theorem 6.4 (`\label{Y3}`)** — `L_{m, ω}` is a bounded
  time operator of `N` with dense CCR-domain `D(N L_{m, ω}) ∩ D(L_{m, ω} N)`.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v1`):
Section 6 (lines 2050–2113; the `\iffalse...\fi` block at lines 2114–2154 is excluded).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

section RegimeUnitCircle

/-- Operator `L_{m, ω} = (i / m) (Log(ω 1 - L^m) - Log(ω̄ 1 - (L*)^m))` for `|ω| = 1`, `m ≥ 1`
(Theorem 6.4 `\label{Y3}`). -/
@[expose]
def opLOmega (ω : ℂ) (m : ℕ) : ell2 →ₗ.[ℂ] ell2 :=
  (Complex.I / (m : ℂ)) •
    (opLogShift ω ((leftShift ^ m).toLinearMap.toPMap ⊤) -
      opLogShift (star ω) ((rightShift ^ m).toLinearMap.toPMap ⊤))


/-! ### 3. Agreement of `opLOmega` with `galaponMOp` and Boundedness/Symmetry -/

private lemma oneSubOp_oneSubOp_pow_apply (c : ℂ) (B : ell2 →L[ℂ] ell2) (k : ℕ) (φ : ell2)
    (hdom : φ ∈ ((oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))).pow k).domain) :
    (oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))).pow k ⟨φ, hdom⟩ =
      ((c • B) ^ k) φ := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    have hdom' : φ ∈ (oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))).domainPow (k + 1) := hdom
    have hmem : oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))
        ⟨φ, LinearPMap.domainPow_succ_le_domain _ k hdom'⟩ ∈
        ((oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))).pow k).domain :=
      LinearPMap.apply_mem_domainPow hdom'
    have hstep : (oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))).pow (k + 1) ⟨φ, hdom⟩ =
        (oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))).pow k
          ⟨oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))
              ⟨φ, LinearPMap.domainPow_succ_le_domain _ k hdom'⟩, hmem⟩ := rfl
    rw [hstep, ih]
    have h1 : oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))
        ⟨φ, LinearPMap.domainPow_succ_le_domain _ k hdom'⟩ = (c • B) φ := by
      change φ - (φ - c • B φ) = c • B φ
      abel
    rw [h1, pow_succ, mul_apply_eq_comp]

private lemma oneSubOp_oneSubOp_pow_dom (c : ℂ) (B : ell2 →L[ℂ] ell2) (k : ℕ) (φ : ell2) :
    φ ∈ ((oneSubOp (oneSubOp (c • B.toLinearMap.toPMap ⊤))).pow k).domain := by
  induction k generalizing φ with
  | zero => rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
  | succ k ih =>
    rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
    exact ⟨by simp, ih _⟩

private lemma opLogShift_leftShift_apply_coord {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    {φ : ell2} (hφ : φ ∈ (opLogShift ω ((leftShift ^ m).toLinearMap.toPMap ⊤)).domain) (n : ℕ) :
    opLogShift ω ((leftShift ^ m).toLinearMap.toPMap ⊤) ⟨φ, hφ⟩ n =
      Complex.log ω * φ n -
        ∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (n + m * (k + 1)) := by
  obtain ⟨hdom, L, hL⟩ := hφ
  have hval : opLog (oneSubOp (ω⁻¹ • (leftShift ^ m).toLinearMap.toPMap ⊤))
      ⟨φ, ⟨hdom, L, hL⟩⟩ = L := hL.limUnder_eq
  rw [opLogShift_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change Complex.log ω * φ n +
      opLog (oneSubOp (ω⁻¹ • (leftShift ^ m).toLinearMap.toPMap ⊤)) ⟨φ, ⟨hdom, L, hL⟩⟩ n = _
  rw [hval]
  have hcont : Continuous fun x : ell2 ↦ x n :=
    (continuous_const.inner continuous_id).congr (fun x ↦ inner_xi_apply n x)
  have ht1 : Tendsto (fun K : ℕ ↦
      (∑ k ∈ Finset.range K,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          (oneSubOp (oneSubOp (ω⁻¹ • (leftShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1))
            ⟨φ, hdom k⟩) n) atTop (𝓝 (L n)) :=
    (hcont.tendsto L).comp hL
  have ht2 : Tendsto (fun K : ℕ ↦
      ∑ k ∈ Finset.range K,
        (-(((k + 1 : ℕ) : ℂ)⁻¹)) * (star ω) ^ (k + 1) * φ (n + m * (k + 1)))
      atTop (𝓝 (-(∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
        φ (n + m * (k + 1))))) := by
    have h := (toeplitz_tail_summable hω hm φ n).hasSum.tendsto_sum_nat.neg
    refine h.congr fun K ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hcongr : ∀ K : ℕ,
      (∑ k ∈ Finset.range K,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          (oneSubOp (oneSubOp (ω⁻¹ • (leftShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1))
            ⟨φ, hdom k⟩) n =
      ∑ k ∈ Finset.range K,
        (-(((k + 1 : ℕ) : ℂ)⁻¹)) * (star ω) ^ (k + 1) * φ (n + m * (k + 1)) := by
    intro K
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
      (oneSubOp (oneSubOp (ω⁻¹ • (leftShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1)
        ⟨φ, hdom k⟩) n = _
    rw [oneSubOp_oneSubOp_pow_apply, smul_pow, smul_apply,
      lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← pow_mul, leftShift_pow_apply, unit_inv_eq_star hω, mul_assoc]
  have hLn : L n = -(∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
      φ (n + m * (k + 1))) :=
    tendsto_nhds_unique (ht1.congr hcongr) ht2
  rw [hLn, sub_eq_add_neg]

private lemma opLogShift_rightShift_apply_coord {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    {φ : ell2} (hφ : φ ∈ (opLogShift (star ω) ((rightShift ^ m).toLinearMap.toPMap ⊤)).domain)
    (n : ℕ) :
    opLogShift (star ω) ((rightShift ^ m).toLinearMap.toPMap ⊤) ⟨φ, hφ⟩ n =
      Complex.log (star ω) * φ n -
        ∑ k ∈ Finset.range (n / m), (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1)) := by
  obtain ⟨hdom, L, hL⟩ := hφ
  have hval : opLog (oneSubOp ((star ω)⁻¹ • (rightShift ^ m).toLinearMap.toPMap ⊤))
      ⟨φ, ⟨hdom, L, hL⟩⟩ = L := hL.limUnder_eq
  rw [opLogShift_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change Complex.log (star ω) * φ n +
      opLog (oneSubOp ((star ω)⁻¹ • (rightShift ^ m).toLinearMap.toPMap ⊤)) ⟨φ, ⟨hdom, L, hL⟩⟩ n = _
  rw [hval]
  have hcont : Continuous fun x : ell2 ↦ x n :=
    (continuous_const.inner continuous_id).congr (fun x ↦ inner_xi_apply n x)
  have ht1 : Tendsto (fun K : ℕ ↦
      (∑ k ∈ Finset.range K,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          (oneSubOp (oneSubOp ((star ω)⁻¹ • (rightShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1))
            ⟨φ, hdom k⟩) n) atTop (𝓝 (L n)) :=
    (hcont.tendsto L).comp hL
  have hinv_star : (star ω)⁻¹ = ω := by
    have hst : ‖star ω‖ = 1 := by rwa [norm_star]
    rw [unit_inv_eq_star hst, star_star]
  have hev : ∀ K ≥ n / m,
      (∑ k ∈ Finset.range K,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          (oneSubOp (oneSubOp ((star ω)⁻¹ • (rightShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1))
            ⟨φ, hdom k⟩) n =
      -(∑ k ∈ Finset.range (n / m),
        (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1))) := by
    intro K hK
    rw [lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hK) ?_ ?_
    · intro k hk
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      have hgt : ¬(m * (k + 1) ≤ n) := by
        intro hle
        have : k + 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hle)
        omega
      change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
        (oneSubOp (oneSubOp ((star ω)⁻¹ • (rightShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1)
          ⟨φ, hdom k⟩) n = 0
      rw [oneSubOp_oneSubOp_pow_apply, smul_pow, smul_apply,
        lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← pow_mul, rightShift_pow_apply, ite_eq_right hgt, mul_zero, mul_zero]
    · intro k hk
      rw [Finset.mem_range] at hk
      have hle : m * (k + 1) ≤ n := by
        have := (Nat.le_div_iff_mul_le hm).mp (show k + 1 ≤ n / m by omega)
        linarith
      change -((((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1))) =
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          (oneSubOp (oneSubOp ((star ω)⁻¹ • (rightShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1)
            ⟨φ, hdom k⟩) n
      rw [oneSubOp_oneSubOp_pow_apply, smul_pow, smul_apply,
        lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← pow_mul, rightShift_pow_apply, ite_eq_left hle, hinv_star]
      ring
  have ht2 : Tendsto (fun K : ℕ ↦
      (∑ k ∈ Finset.range K,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          (oneSubOp (oneSubOp ((star ω)⁻¹ • (rightShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1))
            ⟨φ, hdom k⟩) n)
      atTop (𝓝 (-(∑ k ∈ Finset.range (n / m),
        (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1))))) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n / m, fun K hK ↦ (hev K hK).symm⟩)
  rw [tendsto_nhds_unique ht1 ht2, sub_eq_add_neg]

/-- On `D(L_{m, ω})`, the operator `opLOmega ω m` agrees identically with the bounded
self-adjoint Toeplitz operator `galaponMOp ω hω m hm`. -/
theorem opLOmega_eq_galaponMOp {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    (φ : (opLOmega ω m).domain) :
    opLOmega ω m φ = galaponMOp ω hω m hm (φ : ell2) := by
  ext n
  have h1 : (φ : ell2) ∈ (opLogShift ω ((leftShift ^ m).toLinearMap.toPMap ⊤)).domain := φ.2.1
  have h2 : (φ : ell2) ∈ (opLogShift (star ω) ((rightShift ^ m).toLinearMap.toPMap ⊤)).domain :=
    φ.2.2
  change ((Complex.I / (m : ℂ)) •
      (opLogShift ω ((leftShift ^ m).toLinearMap.toPMap ⊤) ⟨φ.1, h1⟩ -
        opLogShift (star ω) ((rightShift ^ m).toLinearMap.toPMap ⊤) ⟨φ.1, h2⟩)) n = _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sub, Pi.sub_apply,
    opLogShift_leftShift_apply_coord hω hm h1 n,
    opLogShift_rightShift_apply_coord hω hm h2 n,
    galaponMOp_def, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, galaponMCore_apply, toeplitzEntry_def, omegaLogShiftScalar_def]
  ring

/-- `opLOmega ω m` is a bounded operator on its domain (`‖L_{m, ω} φ‖ ≤ C ‖φ‖`). -/
theorem isBoundedOp_opLOmega {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m) :
    IsBoundedOp (opLOmega ω m) := by
  refine ⟨‖galaponMOp ω hω m hm‖, norm_nonneg _, fun φ ↦ ?_⟩
  rw [opLOmega_eq_galaponMOp hω hm φ]
  exact (galaponMOp ω hω m hm).le_opNorm φ.1

/-! ### 4. Inclusion `ell2Fin ≤ D(L_{m, ω})` and Dense CCR-Domain (Theorem 6.4) -/

private lemma xi_mem_opLOmega_domain {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    xi n ∈ (opLOmega ω m).domain := by
  change xi n ∈ (opLogShift ω ((leftShift ^ m).toLinearMap.toPMap ⊤)).domain ⊓
    (opLogShift (star ω) ((rightShift ^ m).toLinearMap.toPMap ⊤)).domain
  constructor
  · -- Left-shift series terminates at `K = n`
    let f : ℕ → ell2 := fun k ↦
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
        (oneSubOp (oneSubOp (ω⁻¹ • (leftShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1))
          ⟨xi n, oneSubOp_oneSubOp_pow_dom ω⁻¹ (leftShift ^ m) (k + 1) (xi n)⟩
    have hzero : ∀ k ≥ n, f k = 0 := fun k hk ↦ by
      ext r
      change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
        (oneSubOp (oneSubOp (ω⁻¹ • (leftShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1)
          ⟨xi n, _⟩) r = 0
      rw [oneSubOp_oneSubOp_pow_apply, smul_pow, smul_apply,
        lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← pow_mul, leftShift_pow_apply, xi_apply]
      have hne : r + m * (k + 1) ≠ n := by nlinarith
      simp [hne]
    refine ⟨fun k ↦ oneSubOp_oneSubOp_pow_dom ω⁻¹ (leftShift ^ m) (k + 1) (xi n),
      ∑ k ∈ Finset.range n, f k, ?_⟩
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun K hK ↦ ?_⟩)
    refine Finset.sum_subset (Finset.range_mono hK) fun k _ hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact hzero k (by omega)
  · -- Right-shift series converges in `ℓ²` by orthogonality of `xi (n + m * (k + 1))`
    have hinv_star : (star ω)⁻¹ = ω := by
      have hst : ‖star ω‖ = 1 := by rwa [norm_star]
      rw [unit_inv_eq_star hst, star_star]
    let g : ℕ → ℂ := fun r ↦
      if n < r ∧ (r - n) % m = 0 then
        (-((((r - n) / m : ℕ) : ℂ)⁻¹)) * ω ^ ((r - n) / m)
      else 0
    have h1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    have hgsumm : Summable (fun r : ℕ ↦ ‖g r‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (f := fun r ↦ if n < r ∧ (r - n) % m = 0 then ((((r - n) / m : ℕ) : ℝ) ^ 2)⁻¹ else 0)
        ?_ ?_
      · intro r
        dsimp only [g]
        split_ifs
        · rw [norm_mul, norm_neg, norm_inv, Complex.norm_natCast, norm_pow, hω, one_pow,
            mul_one, inv_pow]
        · simp
      · refine summable_of_sum_range_le (c := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)
          (fun _ ↦ by split_ifs <;> positivity) fun K ↦ ?_
        have hsub : ∀ r ∈ Finset.range K,
            (if n < r ∧ (r - n) % m = 0 then ((((r - n) / m : ℕ) : ℝ) ^ 2)⁻¹ else 0) ≤
            ∑ k ∈ Finset.range K, if r = n + m * (k + 1) then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 := by
          intro r hr
          rw [Finset.mem_range] at hr
          split_ifs with h
          · obtain ⟨hlt, hmod⟩ := h
            have hqpos : 0 < (r - n) / m := Nat.div_pos (by
              have hne : r - n ≠ 0 := by omega
              exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.dvd_of_mod_eq_zero hmod)) hm
            let k₀ := (r - n) / m - 1
            have hk₀_eq : k₀ + 1 = (r - n) / m := Nat.sub_add_cancel hqpos
            have hmul_eq : m * (k₀ + 1) = r - n := by
              rw [hk₀_eq]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
            have hk₀_lt : k₀ < K := by
              have : k₀ + 1 ≤ r - n := by rw [← hmul_eq]; exact Nat.le_mul_of_pos_left _ hm
              omega
            rw [Finset.sum_eq_single k₀]
            · rw [hmul_eq, show n + (r - n) = r by omega, ite_eq_left rfl, hk₀_eq]
            · intro k _ hne
              have : r ≠ n + m * (k + 1) := by
                intro heq
                have : m * (k + 1) = m * (k₀ + 1) := by omega
                have := mul_left_cancel₀ hm.ne' this; omega
              rw [ite_eq_right this]
            · intro hnot; exact (hnot (Finset.mem_range.mpr hk₀_lt)).elim
          · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        calc ∑ r ∈ Finset.range K,
                (if n < r ∧ (r - n) % m = 0 then ((((r - n) / m : ℕ) : ℝ) ^ 2)⁻¹ else 0)
            ≤ ∑ r ∈ Finset.range K, ∑ k ∈ Finset.range K,
                if r = n + m * (k + 1) then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 :=
              Finset.sum_le_sum hsub
          _ = ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range K,
                if r = n + m * (k + 1) then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 := Finset.sum_comm
          _ ≤ ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [Finset.sum_ite_eq']
              split_ifs
              · exact le_rfl
              · positivity
          _ ≤ ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
              h1.sum_le_tsum _ fun _ _ ↦ by positivity
    let L : ell2 := mkEll2 g hgsumm
    let term : ℕ → ell2 := fun k ↦
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
        (oneSubOp (oneSubOp ((star ω)⁻¹ • (rightShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1))
          ⟨xi n, oneSubOp_oneSubOp_pow_dom (star ω)⁻¹ (rightShift ^ m) (k + 1) (xi n)⟩
    have hterm_coord : ∀ k r : ℕ, term k r =
        if r = n + m * (k + 1) then (-(((k + 1 : ℕ) : ℂ)⁻¹)) * ω ^ (k + 1) else 0 := fun k r ↦ by
      change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
        (oneSubOp (oneSubOp ((star ω)⁻¹ •
          (rightShift ^ m).toLinearMap.toPMap ⊤))).pow (k + 1) ⟨xi n, _⟩) r = _
      rw [oneSubOp_oneSubOp_pow_apply, smul_pow, smul_apply,
        lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← pow_mul, rightShift_pow_apply, hinv_star]
      split_ifs with h1 h2 h2
      · rw [xi_apply, ite_eq_left (by omega), mul_one]
      · rw [xi_apply, ite_eq_right (by omega), mul_zero, mul_zero]
      · omega
      · simp
    refine ⟨fun k ↦ oneSubOp_oneSubOp_pow_dom (star ω)⁻¹ (rightShift ^ m) (k + 1) (xi n), L, ?_⟩
    change Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, term k) atTop (𝓝 L)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail : Tendsto (fun K : ℕ ↦
        (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) - ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)
        atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)).sub
        h1.hasSum.tendsto_sum_nat
      rwa [sub_self] at hsub
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun K hK ↦ ?_⟩
    rw [dist_eq_norm]
    have hnorm_sq : ‖(∑ k ∈ Finset.range K, term k) - L‖ ^ 2 ≤
        (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) -
          ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [ell2_norm_sq_eq_tsum]
      have hcoord : ∀ r : ℕ, ‖((∑ k ∈ Finset.range K, term k) - L) r‖ ^ 2 =
          if n + m * K < r ∧ (r - n) % m = 0 then ((((r - n) / m : ℕ) : ℝ) ^ 2)⁻¹ else 0 := by
        intro r
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, mkEll2_apply]
        have hsum_r : (∑ k ∈ Finset.range K, term k r) =
            if n < r ∧ r ≤ n + m * K ∧ (r - n) % m = 0 then
              (-((((r - n) / m : ℕ) : ℂ)⁻¹)) * ω ^ ((r - n) / m)
            else 0 := by
          simp_rw [hterm_coord]
          split_ifs with h
          · obtain ⟨hlt, hle, hmod⟩ := h
            have hqpos : 0 < (r - n) / m := Nat.div_pos (by
              have hne : r - n ≠ 0 := by omega
              exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.dvd_of_mod_eq_zero hmod)) hm
            let k₀ := (r - n) / m - 1
            have hk₀_eq : k₀ + 1 = (r - n) / m := Nat.sub_add_cancel hqpos
            have hmul_eq : m * (k₀ + 1) = r - n := by
              rw [hk₀_eq]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
            have hk₀_lt : k₀ < K := by
              have : m * (k₀ + 1) ≤ m * K := by omega
              have := (mul_le_mul_iff_right₀ hm).mp this; omega
            rw [Finset.sum_eq_single k₀]
            · rw [hmul_eq, show n + (r - n) = r by omega, ite_eq_left rfl, hk₀_eq]
            · intro k _ hne
              have : r ≠ n + m * (k + 1) := by
                intro heq
                have : m * (k + 1) = m * (k₀ + 1) := by omega
                have := mul_left_cancel₀ hm.ne' this; omega
              rw [ite_eq_right this]
            · intro hnot; exact (hnot (Finset.mem_range.mpr hk₀_lt)).elim
          · refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            have : r ≠ n + m * (k + 1) := by
              intro heq
              apply h
              refine ⟨by nlinarith, by nlinarith, ?_⟩
              rw [heq, Nat.add_sub_cancel_left, Nat.mul_mod_right]
            rw [ite_eq_right this]
        rw [hsum_r]
        dsimp only [g]
        split_ifs
        all_goals first
          | omega
          | (simp [sub_self]; done)
          | (rw [zero_sub, norm_neg, norm_mul, norm_neg, norm_inv, Complex.norm_natCast,
              norm_pow, hω, one_pow, mul_one, inv_pow])
      simp_rw [hcoord]
      have hsumm_lhs : Summable (fun r : ℕ ↦
          if n + m * K < r ∧ (r - n) % m = 0 then ((((r - n) / m : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by
        refine (ell2_summable_norm_sq _).congr fun r ↦ hcoord r
      refine hsumm_lhs.tsum_le_of_sum_range_le fun R ↦ ?_
      have hsum_R : ∑ r ∈ Finset.range R,
          (if n + m * K < r ∧ (r - n) % m = 0 then ((((r - n) / m : ℕ) : ℝ) ^ 2)⁻¹ else 0) ≤
          ∑ k ∈ Finset.Ico K (K + R), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have hsub : ∀ r ∈ Finset.range R,
            (if n + m * K < r ∧ (r - n) % m = 0 then ((((r - n) / m : ℕ) : ℝ) ^ 2)⁻¹ else 0) ≤
            ∑ k ∈ Finset.Ico K (K + R),
              if r = n + m * (k + 1) then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 := by
          intro r hr
          rw [Finset.mem_range] at hr
          split_ifs with h
          · obtain ⟨hlt, hmod⟩ := h
            have hqpos : 0 < (r - n) / m := Nat.div_pos (by
              have hne : r - n ≠ 0 := by omega
              exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.dvd_of_mod_eq_zero hmod)) hm
            let k₀ := (r - n) / m - 1
            have hk₀_eq : k₀ + 1 = (r - n) / m := Nat.sub_add_cancel hqpos
            have hmul_eq : m * (k₀ + 1) = r - n := by
              rw [hk₀_eq]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
            have hk₀_ge : K ≤ k₀ := by
              have : m * K < m * (k₀ + 1) := by omega
              have := (mul_lt_mul_iff_right₀ hm).mp this; omega
            have hk₀_lt : k₀ < K + R := by
              have : k₀ + 1 ≤ r - n := by rw [← hmul_eq]; exact Nat.le_mul_of_pos_left _ hm
              omega
            rw [Finset.sum_eq_single k₀]
            · rw [hmul_eq, show n + (r - n) = r by omega, ite_eq_left rfl, hk₀_eq]
            · intro k _ hne
              have : r ≠ n + m * (k + 1) := by
                intro heq
                have : m * (k + 1) = m * (k₀ + 1) := by omega
                have := mul_left_cancel₀ hm.ne' this; omega
              rw [ite_eq_right this]
            · intro hnot; exact (hnot (Finset.mem_Ico.mpr ⟨hk₀_ge, hk₀_lt⟩)).elim
          · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        calc ∑ r ∈ Finset.range R,
                (if n + m * K < r ∧ (r - n) % m = 0 then ((((r - n) / m : ℕ) : ℝ) ^ 2)⁻¹ else 0)
            ≤ ∑ r ∈ Finset.range R, ∑ k ∈ Finset.Ico K (K + R),
                if r = n + m * (k + 1) then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 :=
              Finset.sum_le_sum hsub
          _ = ∑ k ∈ Finset.Ico K (K + R), ∑ r ∈ Finset.range R,
                if r = n + m * (k + 1) then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 := Finset.sum_comm
          _ ≤ ∑ k ∈ Finset.Ico K (K + R), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [Finset.sum_ite_eq']
              split_ifs
              · exact le_rfl
              · positivity
      have hico : ∑ k ∈ Finset.Ico K (K + R), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
          (∑ k ∈ Finset.range (K + R), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) -
            ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_Ico_eq_sub _ (Nat.le_add_right K R)]
      exact hsum_R.trans (by
        rw [hico]
        exact sub_le_sub_right (h1.sum_le_tsum _ fun _ _ ↦ by positivity) _)
    have hK_lt := hN₀ K hK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr
      (h1.sum_le_tsum _ fun _ _ ↦ by positivity))] at hK_lt
    have hlt_sq : ‖(∑ k ∈ Finset.range K, term k) - L‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hnorm_sq hK_lt
    nlinarith [norm_nonneg ((∑ k ∈ Finset.range K, term k) - L)]

theorem ell2Fin_le_opLOmega_domain {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m) :
    ell2Fin ≤ (opLOmega ω m).domain := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  exact xi_mem_opLOmega_domain hω hm n

/-- `opLOmega ω m` is a densely defined symmetric operator on `D(L_{m, ω})`. -/
theorem isSymmetricOp_opLOmega {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m) :
    IsSymmetricOp (opLOmega ω m) := by
  refine ⟨ell2Fin_dense.mono (ell2Fin_le_opLOmega_domain hω hm), fun φ ψ ↦ ?_⟩
  rw [opLOmega_eq_galaponMOp hω hm φ, opLOmega_eq_galaponMOp hω hm ψ]
  exact inner_galaponMOp_symm hω hm φ.1 ψ.1

private lemma numberOp_domain_summable_norm {φ : ell2} (hφ : φ ∈ numberOp.domain) :
    Summable (fun n : ℕ ↦ ‖φ n‖) := by
  have h1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  have h2 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * ‖φ n‖ ^ 2) := by
    have hN := mem_numberOp_domain_iff.mp hφ
    have h0 := ell2_summable_norm_sq φ
    refine ((hN.mul_left 2).add (h0.mul_left 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 2 := by
      push_cast; nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖φ n‖)
    linarith
  refine (h1.add h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hsq : 0 ≤ ((((n + 1 : ℕ) : ℝ))⁻¹ - ((n + 1 : ℕ) : ℝ) * ‖φ n‖) ^ 2 := sq_nonneg _
  have hinv_sq : ((((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := inv_pow _ 2
  have hmul_c : (((n + 1 : ℕ) : ℝ))⁻¹ * (((n + 1 : ℕ) : ℝ) * ‖φ n‖) = ‖φ n‖ := by
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  nlinarith

private lemma residue_summable_of_numberOp_domain {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    {φ : ell2} (hφ : φ ∈ numberOp.domain) (l : ℕ) :
    Summable (fun r : ℕ ↦ (star ω) ^ r * φ (l + m * r)) := by
  refine Summable.of_norm ?_
  have hinj : Function.Injective (fun r : ℕ ↦ l + m * r) := fun a b hab ↦ by
    dsimp only at hab
    have hmul : m * a = m * b := by omega
    exact mul_left_cancel₀ hm.ne' hmul
  refine ((numberOp_domain_summable_norm hφ).comp_injective hinj).congr fun r ↦ ?_
  simp [norm_pow, hω]

private lemma galaponMOp_comm_coord {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    {φ : ell2} (hφ : φ ∈ numberOp.domain) (l j : ℕ) (hl : l < m) :
    ((l + m * j : ℕ) : ℂ) * galaponMOp ω hω m hm φ (l + m * j) -
        galaponMOp ω hω m hm (numberOp ⟨φ, hφ⟩) (l + m * j) =
      Complex.I * ω ^ j * (∑' r : ℕ, (star ω) ^ r * φ (l + m * r)) -
        Complex.I * φ (l + m * j) := by
  have hω_star : ω * star ω = 1 := unit_mul_star hω
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiv : (l + m * j) / m = j := by
    rw [Nat.add_mul_div_left l j hm, Nat.div_eq_of_lt hl, zero_add]
  simp only [galaponMOp_def, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, galaponMCore_apply, toeplitzEntry_def, numberOp_apply, hdiv]
  have hcancel_scalar :
      ((l + m * j : ℕ) : ℂ) * (omegaLogShiftScalar ω m * φ (l + m * j)) -
        omegaLogShiftScalar ω m * (((l + m * j : ℕ) : ℂ) * φ (l + m * j)) = 0 := by ring
  have htail_N := (toeplitz_tail_summable hω hm (numberOp ⟨φ, hφ⟩) (l + m * j)).congr
    fun k ↦ by rw [numberOp_apply]
  have htail_φ := toeplitz_tail_summable hω hm φ (l + m * j)
  have htail_diff :
      ((l + m * j : ℕ) : ℂ) *
          (∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
            φ (l + m * j + m * (k + 1))) -
        (∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
          (((l + m * j + m * (k + 1) : ℕ) : ℂ) * φ (l + m * j + m * (k + 1)))) =
      -(m : ℂ) * ∑' k : ℕ, (star ω) ^ (k + 1) * φ (l + m * j + m * (k + 1)) := by
    rw [← tsum_mul_left, ← (htail_φ.mul_left ((l + m * j : ℕ) : ℂ)).tsum_sub htail_N,
      ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    change ((l + m * j : ℕ) : ℂ) *
        ((((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (l + m * j + m * (k + 1))) -
      (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
        (((l + m * j + m * (k + 1) : ℕ) : ℂ) * φ (l + m * j + m * (k + 1))) = _
    push_cast
    field_simp [hk1]
    ring
  have hfin_diff :
      ((l + m * j : ℕ) : ℂ) *
          (∑ k ∈ Finset.range j, (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) *
            φ (l + m * j - m * (k + 1))) -
        (∑ k ∈ Finset.range j, (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) *
          (((l + m * j - m * (k + 1) : ℕ) : ℂ) * φ (l + m * j - m * (k + 1)))) =
      (m : ℂ) * ∑ k ∈ Finset.range j, ω ^ (k + 1) * φ (l + m * j - m * (k + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hle : m * (k + 1) ≤ l + m * j := by nlinarith
    have hsubC : ((l + m * j - m * (k + 1) : ℕ) : ℂ) =
        ((l + m * j : ℕ) : ℂ) - (m : ℂ) * ((k + 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hsubC]
    field_simp [hk1]
    ring
  have hcombine :
      ((l + m * j : ℕ) : ℂ) * ((Complex.I / (m : ℂ)) *
          ((∑ k ∈ Finset.range j,
              (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (l + m * j - m * (k + 1))) -
           (∑' k : ℕ,
              (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (l + m * j + m * (k + 1)))) +
          omegaLogShiftScalar ω m * φ (l + m * j)) -
        ((Complex.I / (m : ℂ)) *
          ((∑ k ∈ Finset.range j,
              (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) *
                (((l + m * j - m * (k + 1) : ℕ) : ℂ) * φ (l + m * j - m * (k + 1)))) -
           (∑' k : ℕ,
              (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
                (((l + m * j + m * (k + 1) : ℕ) : ℂ) * φ (l + m * j + m * (k + 1))))) +
          omegaLogShiftScalar ω m * (((l + m * j : ℕ) : ℂ) * φ (l + m * j))) =
      Complex.I * ((∑ k ∈ Finset.range j, ω ^ (k + 1) * φ (l + m * j - m * (k + 1))) +
        ∑' k : ℕ, (star ω) ^ (k + 1) * φ (l + m * j + m * (k + 1))) := by
    calc _ = (Complex.I / (m : ℂ)) *
            ((((l + m * j : ℕ) : ℂ) *
                (∑ k ∈ Finset.range j, (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) *
                  φ (l + m * j - m * (k + 1))) -
              (∑ k ∈ Finset.range j, (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) *
                (((l + m * j - m * (k + 1) : ℕ) : ℂ) * φ (l + m * j - m * (k + 1))))) -
             (((l + m * j : ℕ) : ℂ) *
                (∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
                  φ (l + m * j + m * (k + 1))) -
              (∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
                (((l + m * j + m * (k + 1) : ℕ) : ℂ) * φ (l + m * j + m * (k + 1)))))) := by ring
      _ = (Complex.I / (m : ℂ)) *
            ((m : ℂ) * (∑ k ∈ Finset.range j, ω ^ (k + 1) * φ (l + m * j - m * (k + 1))) -
              (-(m : ℂ) * ∑' k : ℕ, (star ω) ^ (k + 1) * φ (l + m * j + m * (k + 1)))) := by
          rw [hfin_diff, htail_diff]
      _ = Complex.I * ((∑ k ∈ Finset.range j, ω ^ (k + 1) * φ (l + m * j - m * (k + 1))) +
            ∑' k : ℕ, (star ω) ^ (k + 1) * φ (l + m * j + m * (k + 1))) := by
          field_simp [hmC]; ring
  rw [hcombine]
  have hres := residue_summable_of_numberOp_domain hω hm hφ l
  have hsplit := hres.sum_add_tsum_nat_add (j + 1)
  rw [Finset.sum_range_succ] at hsplit
  have hpart1 : ∑ k ∈ Finset.range j, ω ^ (k + 1) * φ (l + m * j - m * (k + 1)) =
      ω ^ j * ∑ r ∈ Finset.range j, (star ω) ^ r * φ (l + m * r) := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub_eq : j - 1 - k + 1 = j - k := by omega
    have hidx : l + m * j - m * (j - 1 - k + 1) = l + m * k := by
      rw [hsub_eq]
      have : m * k + m * (j - k) = m * j := by rw [← mul_add]; congr 1; omega
      omega
    have hpow : ω ^ j * (star ω) ^ k = ω ^ (j - 1 - k + 1) :=
      calc ω ^ j * (star ω) ^ k
          = ω ^ ((j - 1 - k + 1) + k) * (star ω) ^ k := by congr 2; omega
        _ = ω ^ (j - 1 - k + 1) * (ω * star ω) ^ k := by rw [pow_add, mul_assoc, mul_pow]
        _ = ω ^ (j - 1 - k + 1) := by rw [hω_star, one_pow, mul_one]
    rw [hidx, ← mul_assoc, hpow]
  have hpart2 : ∑' k : ℕ, (star ω) ^ (k + 1) * φ (l + m * j + m * (k + 1)) =
      ω ^ j * ∑' k : ℕ, (star ω) ^ (k + (j + 1)) * φ (l + m * (k + (j + 1))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hidx : l + m * (k + (j + 1)) = l + m * j + m * (k + 1) := by ring
    have hpow : ω ^ j * (star ω) ^ (k + (j + 1)) = (star ω) ^ (k + 1) := by
      rw [show k + (j + 1) = j + (k + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
        hω_star, one_pow, one_mul]
    rw [hidx, ← mul_assoc, hpow]
  have hdiag : ω ^ j * ((star ω) ^ j * φ (l + m * j)) = φ (l + m * j) := by
    rw [← mul_assoc, ← mul_pow, hω_star, one_pow, one_mul]
  rw [hpart1, hpart2, ← mul_add, ← hsplit]
  linear_combination -Complex.I * hdiag

/-- **Theorem 6.4 (`\label{Y3}`, domain inclusion)**: Every vector
`φ ∈ D(N L_{m, ω}) ∩ D(L_{m, ω} N)` lies in `ℓ¹(ℕ)` and satisfies the `m` vanishing-moment
conditions `∑' j, ω̄^j φ(l + m j) = 0` for all `l < m`. -/
theorem opCommDomain_numberOp_opLOmega_subset_zero_sum {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ}
    (hm : 0 < m) {φ : ell2} (hφ : φ ∈ (opComm numberOp (opLOmega ω m)).domain) :
    Summable (fun n : ℕ ↦ ‖φ n‖) ∧
      ∀ l < m, ∑' j : ℕ, (star ω) ^ j * φ (l + m * j) = 0 := by
  have h1 := mem_opComm_domain_iff.mp hφ
  have hφN : φ ∈ numberOp.domain := h1.2.1
  refine ⟨numberOp_domain_summable_norm hφN, fun l hl ↦ ?_⟩
  let S : ℂ := ∑' r : ℕ, (star ω) ^ r * φ (l + m * r)
  by_contra hS
  let w : ell2 := opComm numberOp (opLOmega ω m) ⟨φ, hφ⟩ + Complex.I • φ
  have h1eq : opLOmega ω m ⟨φ, h1.1.1⟩ = galaponMOp ω hω m hm φ :=
    opLOmega_eq_galaponMOp hω hm ⟨φ, h1.1.1⟩
  have h2eq : opLOmega ω m ⟨numberOp ⟨φ, hφN⟩, h1.2.2⟩ =
      galaponMOp ω hω m hm (numberOp ⟨φ, hφN⟩) :=
    opLOmega_eq_galaponMOp hω hm ⟨numberOp ⟨φ, hφN⟩, h1.2.2⟩
  have hw_coord : ∀ j : ℕ, w (l + m * j) = Complex.I * ω ^ j * S := fun j ↦ by
    dsimp only [w]
    rw [opComm_apply (A := numberOp) (B := opLOmega ω m) h1.1.1 h1.1.2 h1.2.1 h1.2.2,
      lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, numberOp_apply]
    change ((l + m * j : ℕ) : ℂ) * (opLOmega ω m ⟨φ, h1.1.1⟩) (l + m * j) -
        (opLOmega ω m ⟨numberOp ⟨φ, hφN⟩, h1.2.2⟩) (l + m * j) +
        Complex.I * φ (l + m * j) = Complex.I * ω ^ j * S
    rw [h1eq, h2eq, galaponMOp_comm_coord hω hm hφN l j hl]
    ring
  have hinj : Function.Injective (fun j : ℕ ↦ l + m * j) := fun a b hab ↦ by
    dsimp only at hab
    have hmul : m * a = m * b := by omega
    exact mul_left_cancel₀ hm.ne' hmul
  have hsumm := (ell2_summable_norm_sq w).comp_injective hinj
  have hconst : ∀ j : ℕ, ‖w (l + m * j)‖ ^ 2 = ‖S‖ ^ 2 := fun j ↦ by
    rw [hw_coord j, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, hω, one_pow, one_mul]
  have h0 : Tendsto (fun j : ℕ ↦ ‖S‖ ^ 2) atTop (𝓝 0) :=
    (hsumm.tendsto_atTop_zero).congr fun j ↦ hconst j
  have hS0 : ‖S‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  exact hS (norm_eq_zero.mp (sq_eq_zero_iff.mp hS0))

/-- **Theorem 6.4 (`\label{Y3}`, CCR identity)**: `[N, L_{m, ω}] φ = -i φ` for every
`φ ∈ D(N L_{m, ω}) ∩ D(L_{m, ω} N)`. -/
theorem opComm_numberOp_opLOmega_on_domain {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    (φ : (opComm numberOp (opLOmega ω m)).domain) :
    opComm numberOp (opLOmega ω m) φ = (-Complex.I) • (φ : ell2) := by
  have h1 := mem_opComm_domain_iff.mp φ.2
  have hzero := (opCommDomain_numberOp_opLOmega_subset_zero_sum hω hm φ.2).2
  have h1eq : opLOmega ω m ⟨φ.1, h1.1.1⟩ = galaponMOp ω hω m hm φ.1 :=
    opLOmega_eq_galaponMOp hω hm ⟨φ.1, h1.1.1⟩
  have h2eq : opLOmega ω m ⟨numberOp ⟨φ.1, h1.2.1⟩, h1.2.2⟩ =
      galaponMOp ω hω m hm (numberOp ⟨φ.1, h1.2.1⟩) :=
    opLOmega_eq_galaponMOp hω hm ⟨numberOp ⟨φ.1, h1.2.1⟩, h1.2.2⟩
  ext n
  have hl : n % m < m := Nat.mod_lt n hm
  have hdiv : n % m + m * (n / m) = n := Nat.mod_add_div n m
  rw [opComm_apply (A := numberOp) (B := opLOmega ω m) h1.1.1 h1.1.2 h1.2.1 h1.2.2,
    lp.coeFn_sub, Pi.sub_apply, numberOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change (n : ℂ) * (opLOmega ω m ⟨φ.1, h1.1.1⟩) n -
      (opLOmega ω m ⟨numberOp ⟨φ.1, h1.2.1⟩, h1.2.2⟩) n = (-Complex.I) * φ.1 n
  rw [h1eq, h2eq, ← hdiv, galaponMOp_comm_coord hω hm h1.2.1 (n % m) (n / m) hl, hzero (n % m) hl]
  ring

private lemma ell2Fin_le_numberOp_domain : ell2Fin ≤ numberOp.domain := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, mem_numberOp_domain_iff]
  refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
  rw [Finset.mem_singleton] at hk
  simp [xi_apply, hk]

private lemma finSupp_zero_sum_mem_opCommDomain {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    {φ : ell2} (hfin : φ ∈ ell2Fin)
    (hzero : ∀ l < m, ∑' r : ℕ, (star ω) ^ r * φ (l + m * r) = 0) :
    φ ∈ (opComm numberOp (opLOmega ω m)).domain := by
  have hφN : φ ∈ numberOp.domain := ell2Fin_le_numberOp_domain hfin
  have hφL : φ ∈ (opLOmega ω m).domain := ell2Fin_le_opLOmega_domain hω hm hfin
  have hNφFin : numberOp ⟨φ, hφN⟩ ∈ ell2Fin := by
    refine Submodule.span_induction
      (p := fun x hx ↦ numberOp ⟨x, ell2Fin_le_numberOp_domain hx⟩ ∈ ell2Fin)
      ?_ ?_ ?_ ?_ hfin
    · rintro _ ⟨n, rfl⟩
      have heq : numberOp ⟨xi n, ell2Fin_le_numberOp_domain (Submodule.subset_span ⟨n, rfl⟩)⟩ =
          (n : ℂ) • xi n := by
        ext k
        rw [numberOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply]
        split_ifs with h
        · rw [h]
        · ring
      rw [heq]; exact ell2Fin.smul_mem _ (Submodule.subset_span ⟨n, rfl⟩)
    · have : numberOp ⟨0, ell2Fin_le_numberOp_domain ell2Fin.zero_mem⟩ = 0 := numberOp.map_zero
      rw [this]; exact ell2Fin.zero_mem
    · intro x y hx hy ihx ihy
      have hsub : (⟨x + y, ell2Fin_le_numberOp_domain (ell2Fin.add_mem hx hy)⟩ : numberOp.domain) =
          ⟨x, ell2Fin_le_numberOp_domain hx⟩ + ⟨y, ell2Fin_le_numberOp_domain hy⟩ := rfl
      rw [hsub, numberOp.map_add]; exact ell2Fin.add_mem ihx ihy
    · intro c x hx ihx
      have hsub : (⟨c • x, ell2Fin_le_numberOp_domain (ell2Fin.smul_mem c hx)⟩ : numberOp.domain) =
          c • ⟨x, ell2Fin_le_numberOp_domain hx⟩ := rfl
      rw [hsub, numberOp.map_smul]; exact ell2Fin.smul_mem c ihx
  have hNφL : numberOp ⟨φ, hφN⟩ ∈ (opLOmega ω m).domain :=
    ell2Fin_le_opLOmega_domain hω hm hNφFin
  -- Show `opLOmega ω m φ ∈ numberOp.domain` using `O(1/n^2)` decay of `galaponMOp φ`
  have hLφN : opLOmega ω m ⟨φ, hφL⟩ ∈ numberOp.domain := by
    rw [opLOmega_eq_galaponMOp hω hm ⟨φ, hφL⟩, mem_numberOp_domain_iff]
    -- Find support bound `J` such that `φ n = 0` for all `n ≥ m * J`
    have hsupp : ∃ J : ℕ, ∀ n ≥ m * J, φ n = 0 := by
      refine Submodule.span_induction (p := fun x _ ↦ ∃ J : ℕ, ∀ n ≥ m * J, x n = 0)
        ?_ ?_ ?_ ?_ hfin
      · rintro _ ⟨k, rfl⟩
        exact ⟨k + 1, fun n hn ↦ by rw [xi_apply, ite_eq_right (by nlinarith)]⟩
      · exact ⟨0, fun n _ ↦ rfl⟩
      · rintro x y _ _ ⟨Jx, hx⟩ ⟨Jy, hy⟩
        exact ⟨max Jx Jy, fun n hn ↦ by
          rw [lp.coeFn_add, Pi.add_apply, hx n (by nlinarith [le_max_left Jx Jy]),
            hy n (by nlinarith [le_max_right Jx Jy]), add_zero]⟩
      · rintro c x _ ⟨Jx, hx⟩
        exact ⟨Jx, fun n hn ↦ by rw [lp.coeFn_smul, Pi.smul_apply, hx n hn, smul_zero]⟩
    obtain ⟨J, hJ⟩ := hsupp
    let C : ℝ := (∑ r ∈ Finset.range J, (r : ℝ) * ‖φ (0 + m * r)‖) +
      ∑ l ∈ Finset.range m, ∑ r ∈ Finset.range J, (r : ℝ) * ‖φ (l + m * r)‖
    -- For `n ≥ m * (2 * J + 1)`, `‖n * galaponMOp φ n‖ ≤ (2 * C / m) * (n / m)⁻¹`
    have htail_bound : ∀ n ≥ m * (2 * J + 1),
        (n : ℝ) ^ 2 * ‖galaponMOp ω hω m hm φ n‖ ^ 2 ≤
          ((4 * C + 4) ^ 2) * (((n / m : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro n hn
      set l := n % m
      set j := n / m
      have hl : l < m := Nat.mod_lt n hm
      have hdiv : l + m * j = n := Nat.mod_add_div n m
      have hj_ge : 2 * J + 1 ≤ j :=
        (Nat.le_div_iff_mul_le hm).mpr (by simpa only [mul_comm m (2 * J + 1)] using hn)
      have hφn : φ n = 0 := hJ n (by nlinarith)
      have htail0 : ∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
          φ (n + m * (k + 1)) = 0 := by
        have hz : ∀ k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
            φ (n + m * (k + 1)) = 0 := fun k ↦ by
          rw [hJ (n + m * (k + 1)) (by nlinarith), mul_zero]
        simp_rw [hz]; exact tsum_zero
      have hval : galaponMOp ω hω m hm φ n =
          ((Complex.I / (m : ℂ)) * ω ^ j) *
            ∑ r ∈ Finset.range J, ((((j - r : ℕ) : ℂ)⁻¹) - ((j : ℂ)⁻¹)) *
              ((star ω) ^ r * φ (l + m * r)) := by
        have hzero_fin : ∑ r ∈ Finset.range J, (star ω) ^ r * φ (l + m * r) = 0 := by
          have hz := hzero l hl
          rw [← hz]
          symm
          refine tsum_eq_sum fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          rw [hJ (l + m * r) (by nlinarith), mul_zero]
        have hω_star : ω * star ω = 1 := unit_mul_star hω
        simp only [galaponMOp_def, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, galaponMCore_apply, toeplitzEntry_def, hφn, mul_zero, add_zero, htail0,
          sub_zero]
        rw [mul_assoc]
        congr 1
        have hrew : ∑ k ∈ Finset.range j,
            (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1)) =
            ω ^ j * ∑ r ∈ Finset.range J,
              (((j - r : ℕ) : ℂ)⁻¹) * ((star ω) ^ r * φ (l + m * r)) := by
          rw [Finset.mul_sum]
          have hsub_range : ∑ r ∈ Finset.range j,
              ω ^ j * ((((j - r : ℕ) : ℂ)⁻¹) * ((star ω) ^ r * φ (l + m * r))) =
              ∑ r ∈ Finset.range J,
                ω ^ j * ((((j - r : ℕ) : ℂ)⁻¹) * ((star ω) ^ r * φ (l + m * r))) := by
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ ?_
            rw [Finset.mem_range] at hr
            rw [hJ (l + m * r) (by nlinarith), mul_zero, mul_zero, mul_zero]
          rw [← hsub_range, ← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hsub_eq : j - 1 - k + 1 = j - k := by omega
          have hidx : n - m * (j - 1 - k + 1) = l + m * k := by
            rw [hsub_eq]
            have : m * k + m * (j - k) = m * j := by rw [← mul_add]; congr 1; omega
            omega
          have hpow : ω ^ j * (star ω) ^ k = ω ^ (j - 1 - k + 1) :=
            calc ω ^ j * (star ω) ^ k
                = ω ^ ((j - 1 - k + 1) + k) * (star ω) ^ k := by congr 2; omega
              _ = ω ^ (j - 1 - k + 1) * (ω * star ω) ^ k := by rw [pow_add, mul_assoc, mul_pow]
              _ = ω ^ (j - 1 - k + 1) := by rw [hω_star, one_pow, mul_one]
          rw [hidx, ← hpow, hsub_eq]
          ring
        rw [hrew]
        congr 1
        have hsub0 : ∑ r ∈ Finset.range J,
            ((((j - r : ℕ) : ℂ)⁻¹) - (j : ℂ)⁻¹) * ((star ω) ^ r * φ (l + m * r)) =
            (∑ r ∈ Finset.range J, (((j - r : ℕ) : ℂ)⁻¹) * ((star ω) ^ r * φ (l + m * r))) -
            (j : ℂ)⁻¹ * (∑ r ∈ Finset.range J, (star ω) ^ r * φ (l + m * r)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hsub0, hzero_fin, mul_zero, sub_zero]
      rw [hval, norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_natCast, norm_pow,
        hω, one_pow, mul_one, one_div]
      have hsum_norm :
          ‖∑ r ∈ Finset.range J, ((((j - r : ℕ) : ℂ)⁻¹) - ((j : ℂ)⁻¹)) *
              ((star ω) ^ r * φ (l + m * r))‖ ≤
          2 * C / ((j : ℝ) ^ 2) := by
        have htri := norm_sum_le (Finset.range J) fun r ↦
          ((((j - r : ℕ) : ℂ)⁻¹) - ((j : ℂ)⁻¹)) * ((star ω) ^ r * φ (l + m * r))
        have hle_term : ∀ r ∈ Finset.range J,
            ‖((((j - r : ℕ) : ℂ)⁻¹) - ((j : ℂ)⁻¹)) * ((star ω) ^ r * φ (l + m * r))‖ ≤
            (2 / (j : ℝ) ^ 2) * ((r : ℝ) * ‖φ (l + m * r)‖) := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
          have hjr_ge : (j : ℝ) / 2 ≤ ((j - r : ℕ) : ℝ) := by
            have : j ≤ 2 * (j - r) := by omega
            have hR : (j : ℝ) ≤ 2 * ((j - r : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hjr_pos : (0 : ℝ) < ((j - r : ℕ) : ℝ) := by linarith
          have hdiff : ((((j - r : ℕ) : ℂ)⁻¹) - ((j : ℂ)⁻¹)) =
              ((r : ℂ) / (((j - r : ℕ) : ℂ) * (j : ℂ))) := by
            have h1 : ((j - r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hjr_pos.ne'
            have h2 : (j : ℂ) ≠ 0 := by exact_mod_cast hj_pos.ne'
            have h3 : ((j - r : ℕ) : ℂ) = (j : ℂ) - (r : ℂ) := by
              rw [Nat.cast_sub (by omega)]
            field_simp [h1, h2]; rw [h3]; ring
          rw [hdiff, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast,
            Complex.norm_natCast, Complex.norm_natCast, norm_pow, norm_star, hω, one_pow, one_mul]
          have hfrac : (r : ℝ) / (((j - r : ℕ) : ℝ) * (j : ℝ)) ≤
              2 * (r : ℝ) / ((j : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ (mul_pos hjr_pos hj_pos) (sq_pos_of_pos hj_pos)]
            have h1 : (r : ℝ) * (j : ℝ) ≤ 2 * (r : ℝ) * ((j - r : ℕ) : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) r]
            have h2 := mul_le_mul_of_nonneg_right h1 hj_pos.le
            linarith
          calc (r : ℝ) / (((j - r : ℕ) : ℝ) * (j : ℝ)) * ‖φ (l + m * r)‖
              ≤ (2 * (r : ℝ) / (j : ℝ) ^ 2) * ‖φ (l + m * r)‖ :=
                mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
            _ = (2 / (j : ℝ) ^ 2) * ((r : ℝ) * ‖φ (l + m * r)‖) := by ring
        have hsum_le : ∑ r ∈ Finset.range J, (r : ℝ) * ‖φ (l + m * r)‖ ≤ C := by
          dsimp only [C]
          have h1 : 0 ≤ ∑ r ∈ Finset.range J, (r : ℝ) * ‖φ (0 + m * r)‖ :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have h2 : ∑ r ∈ Finset.range J, (r : ℝ) * ‖φ (l + m * r)‖ ≤
              ∑ l' ∈ Finset.range m, ∑ r ∈ Finset.range J, (r : ℝ) * ‖φ (l' + m * r)‖ :=
            Finset.single_le_sum
              (f := fun l' ↦ ∑ r ∈ Finset.range J, (r : ℝ) * ‖φ (l' + m * r)‖)
              (fun l' _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
              (Finset.mem_range.mpr hl)
          linarith
        calc _ ≤ ∑ r ∈ Finset.range J, (2 / (j : ℝ) ^ 2) * ((r : ℝ) * ‖φ (l + m * r)‖) :=
              htri.trans (Finset.sum_le_sum hle_term)
          _ = (2 / (j : ℝ) ^ 2) * ∑ r ∈ Finset.range J, (r : ℝ) * ‖φ (l + m * r)‖ := by
              rw [← Finset.mul_sum]
          _ ≤ (2 / (j : ℝ) ^ 2) * C := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 2 * C / (j : ℝ) ^ 2 := by ring
      have hn_le : (n : ℝ) ≤ 2 * (m : ℝ) * (j : ℝ) := by
        have : n ≤ 2 * m * j := by nlinarith
        exact_mod_cast this
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      have hC_nn : 0 ≤ C := by
        dsimp only [C]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hprod : (n : ℝ) * ((m : ℝ)⁻¹ * ‖∑ r ∈ Finset.range J,
          ((((j - r : ℕ) : ℂ)⁻¹) - ((j : ℂ)⁻¹)) * ((star ω) ^ r * φ (l + m * r))‖) ≤
          (4 * C + 4) * ((j : ℝ))⁻¹ := by
        calc (n : ℝ) * ((m : ℝ)⁻¹ * _)
            ≤ (2 * (m : ℝ) * (j : ℝ)) * ((m : ℝ)⁻¹ * (2 * C / (j : ℝ) ^ 2)) :=
              mul_le_mul hn_le (mul_le_mul_of_nonneg_left hsum_norm (by positivity))
                (by positivity) (by positivity)
          _ = (4 * C) * ((j : ℝ))⁻¹ := by field_simp [hm_pos.ne', hj_pos.ne']; ring
          _ ≤ (4 * C + 4) * ((j : ℝ))⁻¹ := by
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) hprod 2
      simpa only [mul_pow, inv_pow] using hsq
    -- Summability of `((n / m : ℕ) : ℝ) ^ 2`⁻¹ for `n ≥ m * (2 * J + 1)`
    have htail_summ : Summable (fun k : ℕ ↦
        ((4 * C + 4) ^ 2) * ((((k + m * (2 * J + 1)) / m : ℕ) : ℝ) ^ 2)⁻¹) := by
      have h1 : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
      refine Summable.mul_left _ (summable_of_sum_range_le
        (c := (m : ℝ) * 4 * ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)
        (fun _ ↦ by positivity) fun K ↦ ?_)
      have hle_m : ∑ k ∈ Finset.range K,
          ((((k + m * (2 * J + 1)) / m : ℕ) : ℝ) ^ 2)⁻¹ ≤
          ∑ n ∈ Finset.range (m * (K + 2 * J + 1)),
            ((((n / m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * 4) := by
        have hstep : ∀ k ∈ Finset.range K,
            ((((k + m * (2 * J + 1)) / m : ℕ) : ℝ) ^ 2)⁻¹ ≤
            ((((k + m * (2 * J + 1)) / m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * 4 := by
          intro k _
          have hq : 1 ≤ (k + m * (2 * J + 1)) / m := by
            have := (Nat.le_div_iff_mul_le hm).mpr (show 1 * m ≤ k + m * (2 * J + 1) by nlinarith)
            exact this
          have hqR : (1 : ℝ) ≤ (((k + m * (2 * J + 1)) / m : ℕ) : ℝ) := by exact_mod_cast hq
          have h2 : (((k + m * (2 * J + 1)) / m + 1 : ℕ) : ℝ) ^ 2 ≤
              4 * (((k + m * (2 * J + 1)) / m : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
          have hpos1 : 0 < (((k + m * (2 * J + 1)) / m : ℕ) : ℝ) ^ 2 := by positivity
          have hpos2 : 0 < (((k + m * (2 * J + 1)) / m + 1 : ℕ) : ℝ) ^ 2 := by positivity
          rw [inv_le_iff_one_le_mul₀ hpos1]
          have : 1 ≤ (((((k + m * (2 * J + 1)) / m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * 4) *
              (((k + m * (2 * J + 1)) / m : ℕ) : ℝ) ^ 2 := by
            rw [mul_assoc, inv_mul_eq_div, one_le_div hpos2]; linarith
          linarith
        calc ∑ k ∈ Finset.range K, ((((k + m * (2 * J + 1)) / m : ℕ) : ℝ) ^ 2)⁻¹
            ≤ ∑ k ∈ Finset.range K,
                ((((k + m * (2 * J + 1)) / m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * 4 :=
              Finset.sum_le_sum hstep
          _ = ∑ n ∈ Finset.Ico (m * (2 * J + 1)) (K + m * (2 * J + 1)),
                ((((n / m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * 4) := by
              rw [Finset.sum_Ico_eq_sum_range]
              simp only [Nat.add_sub_cancel_right]
              refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k (m * (2 * J + 1))]
          _ ≤ ∑ n ∈ Finset.range (m * (K + 2 * J + 1)),
                ((((n / m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * 4) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro x hx
              rw [Finset.mem_Ico] at hx
              rw [Finset.mem_range]; nlinarith
      rw [sum_range_mul_eq_sum_sum] at hle_m
      have hconst_l : ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range (K + 2 * J + 1),
          (((((l + m * j) / m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * 4) =
          (m : ℝ) * 4 * ∑ j ∈ Finset.range (K + 2 * J + 1), (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have hinner : ∀ l ∈ Finset.range m,
            ∑ j ∈ Finset.range (K + 2 * J + 1),
              (((((l + m * j) / m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * 4) =
            4 * ∑ j ∈ Finset.range (K + 2 * J + 1), (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          intro l hl
          rw [Finset.mem_range] at hl
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.add_mul_div_left l j hm, Nat.div_eq_of_lt hl, zero_add, mul_comm]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← mul_assoc]
      rw [hconst_l] at hle_m
      exact hle_m.trans (mul_le_mul_of_nonneg_left
        (h1.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity))
    rw [← summable_nat_add_iff (m * (2 * J + 1))]
    exact htail_summ.of_nonneg_of_le (fun _ ↦ by positivity)
      fun k ↦ htail_bound (k + m * (2 * J + 1)) (Nat.le_add_left _ _)
  exact mem_opComm_domain_iff.mpr ⟨⟨hφL, hLφN⟩, ⟨hφN, hNφL⟩⟩

/-- **Theorem 6.4 (`\label{Y3}`, dense CCR-domain)**: The commutator domain
`D(N L_{m, ω}) ∩ D(L_{m, ω} N)` is dense in `ℓ²(ℕ)`. -/
theorem dense_opCommDomain_numberOp_opLOmega {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m) :
    (opComm numberOp (opLOmega ω m)).domain.topologicalClosure = ⊤ := by
  have hω_star : ω * star ω = 1 := unit_mul_star hω
  have hxi_mem : ∀ n : ℕ, xi n ∈ (opComm numberOp (opLOmega ω m)).domain.topologicalClosure := by
    intro n
    set l := n % m
    set j₀ := n / m
    have hl : l < m := Nat.mod_lt n hm
    have hdiv : l + m * j₀ = n := Nat.mod_add_div n m
    change xi n ∈ closure ((opComm numberOp (opLOmega ω m)).domain : Set ell2)
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- Choose `R ≥ 1` with `1 / √R < ε`
    obtain ⟨R, hR⟩ := exists_nat_gt (ε ^ 2)⁻¹
    have hRpos : 0 < R := by
      by_contra h0
      have hR0 : R = 0 := by omega
      rw [hR0, Nat.cast_zero] at hR
      linarith [inv_pos.mpr (sq_pos_of_pos hε)]
    let v : ell2 := xi n - ((R : ℂ)⁻¹) •
      ∑ r ∈ Finset.range R, (ω ^ (r + 1)) • xi (n + m * (r + 1))
    have hv_fin : v ∈ ell2Fin :=
      ell2Fin.sub_mem (Submodule.subset_span ⟨n, rfl⟩)
        (ell2Fin.smul_mem _ (ell2Fin.sum_mem fun r _ ↦
          ell2Fin.smul_mem _ (Submodule.subset_span ⟨n + m * (r + 1), rfl⟩)))
    have hv_zero : ∀ l' < m, ∑' k : ℕ, (star ω) ^ k * v (l' + m * k) = 0 := by
      intro l' hl'
      have hv_apply : ∀ k : ℕ, v (l' + m * k) =
          (if l' + m * k = n then (1 : ℂ) else 0) -
          ((R : ℂ)⁻¹) * ∑ r ∈ Finset.range R,
            ω ^ (r + 1) * (if l' + m * k = n + m * (r + 1) then (1 : ℂ) else 0) := fun k ↦ by
        dsimp only [v]
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.coeFn_sum, Finset.sum_apply, xi_apply]
        congr 2
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply]
      by_cases hll : l' = l
      · subst hll
        have htsum : ∑' k : ℕ, (star ω) ^ k * v (l + m * k) =
            ∑ k ∈ Finset.range (j₀ + R + 1), (star ω) ^ k * v (l + m * k) := by
          refine tsum_eq_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [hv_apply k]
          have h1 : l + m * k ≠ n := by nlinarith
          have h2 : ∀ r ∈ Finset.range R, l + m * k ≠ n + m * (r + 1) := by
            intro r hr; rw [Finset.mem_range] at hr; nlinarith
          rw [ite_eq_right h1,
            Finset.sum_eq_zero fun r hr ↦ by rw [ite_eq_right (h2 r hr), mul_zero],
            mul_zero, sub_zero, mul_zero]
        rw [htsum]
        simp_rw [hv_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.mul_sum]
        have hpart1 : ∑ k ∈ Finset.range (j₀ + R + 1),
            (star ω) ^ k * (if l + m * k = n then (1 : ℂ) else 0) = (star ω) ^ j₀ := by
          rw [Finset.sum_eq_single j₀]
          · rw [hdiv, ite_eq_left rfl, mul_one]
          · intro k _ hne
            have : l + m * k ≠ n := by
              intro heq; have : m * k = m * j₀ := by omega
              exact hne (mul_left_cancel₀ hm.ne' this)
            rw [ite_eq_right this, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        have hpart2 : ∑ k ∈ Finset.range (j₀ + R + 1),
            ((R : ℂ)⁻¹) * ∑ r ∈ Finset.range R,
              (star ω) ^ k * (ω ^ (r + 1) *
                (if l + m * k = n + m * (r + 1) then (1 : ℂ) else 0)) =
            (star ω) ^ j₀ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hinner : ∀ r ∈ Finset.range R,
              ∑ k ∈ Finset.range (j₀ + R + 1),
                (star ω) ^ k * (ω ^ (r + 1) *
                  (if l + m * k = n + m * (r + 1) then (1 : ℂ) else 0)) =
              (star ω) ^ j₀ := by
            intro r hr
            rw [Finset.mem_range] at hr
            rw [Finset.sum_eq_single (j₀ + r + 1)]
            · have heq : l + m * (j₀ + r + 1) = n + m * (r + 1) := by rw [← hdiv]; ring
              rw [ite_eq_left heq, mul_one, show j₀ + r + 1 = j₀ + (r + 1) by omega, pow_add,
                mul_assoc, ← mul_pow, mul_comm (star ω) ω, hω_star, one_pow, mul_one]
            · intro k _ hne
              have : l + m * k ≠ n + m * (r + 1) := by
                intro heq
                have : m * k = m * (j₀ + r + 1) := by rw [← hdiv] at heq; nlinarith
                exact hne (mul_left_cancel₀ hm.ne' this)
              rw [ite_eq_right this, mul_zero, mul_zero]
            · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hRpos.ne'), one_mul]
        rw [hpart1]
        have hre : ∑ k ∈ Finset.range (j₀ + R + 1),
            (star ω) ^ k * (((R : ℂ)⁻¹) * ∑ r ∈ Finset.range R,
              ω ^ (r + 1) * (if l + m * k = n + m * (r + 1) then (1 : ℂ) else 0)) =
            ∑ k ∈ Finset.range (j₀ + R + 1),
              ((R : ℂ)⁻¹) * ∑ r ∈ Finset.range R,
                (star ω) ^ k * (ω ^ (r + 1) *
                  (if l + m * k = n + m * (r + 1) then (1 : ℂ) else 0)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, mul_comm ((star ω) ^ k), mul_assoc, Finset.mul_sum]
        rw [hre, hpart2, sub_self]
      · have hzero_k : ∀ k : ℕ, (star ω) ^ k * v (l' + m * k) = 0 := fun k ↦ by
          rw [hv_apply k]
          have h1 : l' + m * k ≠ n := by
            intro heq
            have hmod := congrArg (· % m) heq
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl'] at hmod
            exact hll hmod
          have h2 : ∀ r ∈ Finset.range R, l' + m * k ≠ n + m * (r + 1) := by
            intro r _ heq
            have hmod := congrArg (· % m) heq
            rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hl'] at hmod
            exact hll hmod
          rw [ite_eq_right h1,
            Finset.sum_eq_zero fun r hr ↦ by rw [ite_eq_right (h2 r hr), mul_zero],
            mul_zero, sub_zero, mul_zero]
        simp_rw [hzero_k]; exact tsum_zero
    refine ⟨v, finSupp_zero_sum_mem_opCommDomain hω hm hv_fin hv_zero, ?_⟩
    have hdiff : v - xi n = -(((R : ℂ)⁻¹) •
        ∑ r ∈ Finset.range R, (ω ^ (r + 1)) • xi (n + m * (r + 1))) := by
      dsimp only [v]; abel
    rw [dist_eq_norm, norm_sub_rev, hdiff, norm_neg, norm_smul, norm_inv, Complex.norm_natCast]
    have hsum_norm_sq :
        ‖∑ r ∈ Finset.range R, (ω ^ (r + 1)) • xi (n + m * (r + 1))‖ ^ 2 = (R : ℝ) := by
      rw [ell2_norm_sq_eq_tsum]
      have hcoord : ∀ k : ℕ,
          ‖(∑ r ∈ Finset.range R, (ω ^ (r + 1)) • xi (n + m * (r + 1))) k‖ ^ 2 =
          ∑ r ∈ Finset.range R, if k = n + m * (r + 1) then (1 : ℝ) else 0 := fun k ↦ by
        rw [lp.coeFn_sum, Finset.sum_apply]
        by_cases hex : ∃ r ∈ Finset.range R, k = n + m * (r + 1)
        · obtain ⟨r₀, hr₀, hk⟩ := hex
          rw [Finset.sum_eq_single r₀, Finset.sum_eq_single r₀]
          · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply, ite_eq_left hk, mul_one,
              norm_pow, hω, one_pow, one_pow, ite_eq_left hk]
          · intro r _ hne
            have hnek : k ≠ n + m * (r + 1) := by
              intro h; have : m * (r + 1) = m * (r₀ + 1) := by omega
              have := mul_left_cancel₀ hm.ne' this; omega
            rw [ite_eq_right hnek]
          · intro hnot; exact (hnot hr₀).elim
          · intro r _ hne
            have hnek : k ≠ n + m * (r + 1) := by
              intro h; have : m * (r + 1) = m * (r₀ + 1) := by omega
              have := mul_left_cancel₀ hm.ne' this; omega
            rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply, ite_eq_right hnek, mul_zero]
          · intro hnot; exact (hnot hr₀).elim
        · push Not at hex
          rw [Finset.sum_eq_zero fun r hr ↦ by
              rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply, ite_eq_right (hex r hr),
                mul_zero],
            Finset.sum_eq_zero fun r hr ↦ by rw [ite_eq_right (hex r hr)], norm_zero, sq, mul_zero]
      simp_rw [hcoord]
      rw [tsum_eq_sum (s := Finset.range (n + m * (R + 1)))]
      · rw [Finset.sum_comm]
        have h1 : ∀ r ∈ Finset.range R,
            ∑ k ∈ Finset.range (n + m * (R + 1)),
              (if k = n + m * (r + 1) then (1 : ℝ) else 0) = 1 := fun r hr ↦ by
          rw [Finset.mem_range] at hr
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by nlinarith))]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · intro k hk
        rw [Finset.mem_range] at hk
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [ite_eq_right (by nlinarith)]
    have hlt_sq : (((R : ℝ)⁻¹) *
        ‖∑ r ∈ Finset.range R, (ω ^ (r + 1)) • xi (n + m * (r + 1))‖) ^ 2 < ε ^ 2 := by
      rw [mul_pow, inv_pow, hsum_norm_sq]
      have hRposR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hRpos
      have hsimp : ((R : ℝ) ^ 2)⁻¹ * (R : ℝ) = (R : ℝ)⁻¹ := by field_simp [hRposR.ne']
      rw [hsimp]
      exact (inv_lt_comm₀ hRposR (sq_pos_of_pos hε)).mpr hR
    nlinarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) R))
      (norm_nonneg (∑ r ∈ Finset.range R, (ω ^ (r + 1)) • xi (n + m * (r + 1))))]
  have hfin_le : ell2Fin ≤ (opComm numberOp (opLOmega ω m)).domain.topologicalClosure := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact hxi_mem n
  have htop : ell2Fin.topologicalClosure = ⊤ :=
    SetLike.coe_injective
      (by simpa [Submodule.topologicalClosure_coe] using ell2Fin_dense.closure_eq)
  exact top_unique (le_trans htop.ge (ell2Fin.topologicalClosure_minimal hfin_le isClosed_closure))

/-- **Theorem 6.4 (`\label{Y3}`)**: For every `ω ∈ ∂𝔻` (`‖ω‖ = 1`) and `m ≥ 1`, the operator
`L_{m, ω} = (i / m) (Log(ω 1 - L^m) - Log(ω̄ 1 - (L*)^m))` is a bounded time operator of `N`
with dense CCR-domain `D(N L_{m, ω}) ∩ D(L_{m, ω} N)`. -/
theorem isTimeOperator_numberOp_opLOmega {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m) :
    IsBoundedOp (opLOmega ω m) ∧
      IsTimeOperator numberOp (opLOmega ω m) ∧
      IsCCRDomain numberOp (opLOmega ω m) (opComm numberOp (opLOmega ω m)).domain ∧
      (opComm numberOp (opLOmega ω m)).domain.topologicalClosure = ⊤ := by
  have hdense := dense_opCommDomain_numberOp_opLOmega hω hm
  have hne : (opComm numberOp (opLOmega ω m)).domain ≠ ⊥ := by
    intro hbot
    have hbot_cl : (⊥ : Submodule ℂ ell2).topologicalClosure = ⊥ :=
      le_antisymm ((⊥ : Submodule ℂ ell2).topologicalClosure_minimal le_rfl
        (by rw [Submodule.bot_coe]; exact isClosed_singleton))
        (Submodule.le_topologicalClosure _)
    rw [hbot, hbot_cl] at hdense
    have hxi : xi 0 ∈ (⊥ : Submodule ℂ ell2) := hdense.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hxi
    have h0 := congrArg (fun f : ell2 ↦ f 0) hxi
    simp [xi_apply] at h0
  have hccr : IsCCRDomain numberOp (opLOmega ω m) (opComm numberOp (opLOmega ω m)).domain :=
    ⟨hne, le_rfl, fun φ ↦ opComm_numberOp_opLOmega_on_domain hω hm φ⟩
  exact ⟨isBoundedOp_opLOmega hω hm,
    ⟨⟨isSelfAdjoint_numberOp, (opComm numberOp (opLOmega ω m)).domain, hccr⟩,
      isSymmetricOp_opLOmega hω hm⟩,
    hccr, hdense⟩

end RegimeUnitCircle

end Papers.arxiv_2404_12286

end
