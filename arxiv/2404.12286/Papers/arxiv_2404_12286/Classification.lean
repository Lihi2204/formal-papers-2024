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

public import Papers.arxiv_2404_12286.WeakWeyl

import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Classification of Conjugate Operators `T_{ω, m}`: Regimes `ω = 0` and `0 < |ω| < 1`

Formalization of Sections 6.1–6.2 of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v1`), covering the
regimes `𝒯_{{0}}` (`ω = 0`) and `𝒯_{𝔻 \ {0}}` (`0 < |ω| < 1`). The unit-circle regime
`𝒯_{∂𝔻}` (**Theorem 6.4**) is formalized in `UnitCircleOperators.lean`.

## Main declarations

- `ell2SubM`, `opComm_numberOp_opT_zero_on_domain`, `not_finite_ccrDomain_opT_zero`,
  `isConjugateOperator_numberOp_opT_zero`: **Theorem 6.1 (`\label{Y1}`)** for `𝒯_{{0}}`.
- `ccrDomainOmega`, `finite_ccrDomainOmega`, `thm62_positive_repaired`,
  `thm62_no_infinite_dim_ccrDomain`: **Theorem 6.2 (`\label{Y2}`)** for `𝒯_{𝔻 \ {0}}`
  (repaired positive existence under `‖1 - ω‖ < 1` matching the proof on line 2030, plus
  unconditional finiteness of every CCR-domain for all `ω ≠ 0`, `m ≥ 1`, `c ≠ 0`).

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v1`):
Section 6 (lines 1966–2056).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Section 6.1: `𝒯_{{0}}` — Theorem 6.1 (`\label{Y1}`) -/

section RegimeZero

/-- Subspace `ℓ²_m = { φ ∈ ℓ²(ℕ) | (1 - L^m)^k φ → 0 as k → ∞ }` (Section 6, line 1991). -/
@[expose]
def ell2SubM (m : ℕ) : Submodule ℂ ell2 where
  carrier := {φ : ell2 |
    Tendsto (fun k : ℕ ↦ ((ContinuousLinearMap.id ℂ ell2 - leftShift ^ m) ^ k) φ) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := fun {φ ψ} hφ hψ ↦ by
    have h := hφ.add hψ
    rw [add_zero] at h
    exact h.congr fun k ↦ (map_add _ φ ψ).symm
  smul_mem' := fun c {φ} hφ ↦ by
    have h := hφ.const_smul c
    rw [smul_zero] at h
    exact h.congr fun k ↦ (map_smul _ c φ).symm

@[simp]
theorem mem_ell2SubM_iff {m : ℕ} {φ : ell2} :
    φ ∈ ell2SubM m ↔
      Tendsto (fun k : ℕ ↦ ((ContinuousLinearMap.id ℂ ell2 - leftShift ^ m) ^ k) φ) atTop (𝓝 0) :=
  Iff.rfl

private lemma leftShift_pow_comm_numberOp (m : ℕ) :
    (∀ v ∈ numberOp.domain, (leftShift ^ m) v ∈ numberOp.domain) ∧
      ∀ (v : ell2) (hv : v ∈ numberOp.domain),
        numberOp ⟨(leftShift ^ m) v, by
          rw [mem_numberOp_domain_iff]
          have hsum := (summable_nat_add_iff m).mpr (mem_numberOp_domain_iff.mp hv)
          refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
          rw [leftShift_pow_apply]
          have hle : (n : ℝ) ^ 2 ≤ ((n + m : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)⟩ -
          (leftShift ^ m) (numberOp ⟨v, hv⟩) = (-(m : ℂ)) • (leftShift ^ m) v := by
  have hdom : ∀ v ∈ numberOp.domain, (leftShift ^ m) v ∈ numberOp.domain := fun v hv ↦ by
    rw [mem_numberOp_domain_iff]
    have hsum := (summable_nat_add_iff m).mpr (mem_numberOp_domain_iff.mp hv)
    refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [leftShift_pow_apply]
    have hle : (n : ℝ) ^ 2 ≤ ((n + m : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  refine ⟨hdom, fun v hv ↦ ?_⟩
  ext n
  rw [lp.coeFn_sub, Pi.sub_apply, numberOp_apply, leftShift_pow_apply, leftShift_pow_apply,
    numberOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, leftShift_pow_apply]
  push_cast; ring

/-- **Theorem 6.1 (`\label{Y1}`, Part 1)**: For `m ≥ 1`, `[N, (i / m) log(L^m)] = -i 1` on
`ℓ²_m ∩ D(N log(L^m)) ∩ D((log L^m) N)`. -/
theorem opComm_numberOp_opLog_leftShift_pow {m : ℕ} (hm : 0 < m)
    {φ : ell2} (hφm : φ ∈ ell2SubM m)
    (hcomm : φ ∈ (opComm numberOp (opLog ((leftShift ^ m).toLinearMap.toPMap ⊤))).domain) :
    ∃ hcommT : φ ∈ (opComm numberOp ((Complex.I / (m : ℂ)) •
        opLog ((leftShift ^ m).toLinearMap.toPMap ⊤))).domain,
      opComm numberOp ((Complex.I / (m : ℂ)) •
        opLog ((leftShift ^ m).toLinearMap.toPMap ⊤)) ⟨φ, hcommT⟩ = (-Complex.I) • φ := by
  have h1 := mem_opComm_domain_iff.mp hcomm
  obtain ⟨hcommL, hLeq⟩ := opComm_numberOp_opLog_of_shift
    (leftShift_pow_comm_numberOp m).1 (leftShift_pow_comm_numberOp m).2
    h1.2.1 h1.1.1 h1.2.2 (mem_ell2SubM_iff.mp hφm)
  have hcommT : φ ∈ (opComm numberOp ((Complex.I / (m : ℂ)) •
      opLog ((leftShift ^ m).toLinearMap.toPMap ⊤))).domain := by
    rw [mem_opComm_domain_iff]
    refine ⟨⟨h1.1.1, ?_⟩, ⟨h1.2.1, h1.2.2⟩⟩
    change (Complex.I / (m : ℂ)) •
      opLog ((leftShift ^ m).toLinearMap.toPMap ⊤) ⟨φ, h1.1.1⟩ ∈ numberOp.domain
    exact numberOp.domain.smul_mem _ h1.1.2
  refine ⟨hcommT, ?_⟩
  rw [opComm_apply (A := numberOp) (B := (Complex.I / (m : ℂ)) •
      opLog ((leftShift ^ m).toLinearMap.toPMap ⊤))
    (mem_opComm_domain_iff.mp hcommT).1.1 (mem_opComm_domain_iff.mp hcommT).1.2
    (mem_opComm_domain_iff.mp hcommT).2.1 (mem_opComm_domain_iff.mp hcommT).2.2]
  have hsub : (⟨((Complex.I / (m : ℂ)) • opLog ((leftShift ^ m).toLinearMap.toPMap ⊤))
      ⟨φ, (mem_opComm_domain_iff.mp hcommT).1.1⟩, (mem_opComm_domain_iff.mp hcommT).1.2⟩ :
      numberOp.domain) = (Complex.I / (m : ℂ)) • ⟨opLog ((leftShift ^ m).toLinearMap.toPMap ⊤)
        ⟨φ, h1.1.1⟩, h1.1.2⟩ := rfl
  rw [hsub, numberOp.map_smul]
  change (Complex.I / (m : ℂ)) • numberOp ⟨opLog ((leftShift ^ m).toLinearMap.toPMap ⊤)
      ⟨φ, h1.1.1⟩, h1.1.2⟩ -
    (Complex.I / (m : ℂ)) • opLog ((leftShift ^ m).toLinearMap.toPMap ⊤)
      ⟨numberOp ⟨φ, h1.2.1⟩, h1.2.2⟩ = (-Complex.I) • φ
  rw [← smul_sub]
  have hdiff : numberOp ⟨opLog ((leftShift ^ m).toLinearMap.toPMap ⊤) ⟨φ, h1.1.1⟩, h1.1.2⟩ -
      opLog ((leftShift ^ m).toLinearMap.toPMap ⊤) ⟨numberOp ⟨φ, h1.2.1⟩, h1.2.2⟩ =
      (-(m : ℂ)) • φ := by
    simpa only [opComm_apply (A := numberOp) (B := opLog ((leftShift ^ m).toLinearMap.toPMap ⊤))
      (mem_opComm_domain_iff.mp hcommL).1.1 (mem_opComm_domain_iff.mp hcommL).1.2
      (mem_opComm_domain_iff.mp hcommL).2.1 (mem_opComm_domain_iff.mp hcommL).2.2] using hLeq
  rw [hdiff, smul_smul]
  congr 1
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hmC]

/-- Helper for a geometric eigenvector `v(α)` of `L`: for `B = ω • id - c₀ • L^m`, if
`‖1 - (ω - c₀ α^m)‖ < 1`, then `N v(α) ∈ D(opLog B)` and
`[N, opLog B] v(α) = (c₀ * m * α^m / (ω - c₀ * α^m)) • v(α)`. -/
private lemma opComm_numberOp_opLog_omegaSub_eigenvector (ω c₀ : ℂ) (m : ℕ) {α : ℂ}
    (hα : ‖α‖ < 1) (hlam : ‖1 - (ω - c₀ * α ^ m)‖ < 1) :
    let B : ell2 →L[ℂ] ell2 := ω • ContinuousLinearMap.id ℂ ell2 - c₀ • leftShift ^ m
    let v : ell2 := leftShiftEigenvector α hα
    ∃ hcomm : v ∈ (opComm numberOp (opLog (B.toLinearMap.toPMap ⊤))).domain,
      opComm numberOp (opLog (B.toLinearMap.toPMap ⊤)) ⟨v, hcomm⟩ =
        (c₀ * (m : ℂ) * α ^ m / (ω - c₀ * α ^ m)) • v := by
  intro B v
  let Bpmap : ell2 →ₗ.[ℂ] ell2 := B.toLinearMap.toPMap ⊤
  let Cclm : ell2 →L[ℂ] ell2 := ContinuousLinearMap.id ℂ ell2 - B
  set lam : ℂ := ω - c₀ * α ^ m
  set q : ℂ := 1 - lam
  have hq : ‖q‖ < 1 := hlam
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have h1 : ‖1 - lam‖ < 1 := hq
    rw [h0, sub_zero, norm_one] at h1
    exact lt_irrefl 1 h1
  have hvN : v ∈ numberOp.domain := leftShiftEigenvector_mem_numberOp_domain α hα
  set w : ell2 := numberOp ⟨v, hvN⟩
  have hBv : B v = lam • v := by
    change ω • v - c₀ • (leftShift ^ m) v = (ω - c₀ * α ^ m) • v
    rw [leftShift_pow_leftShiftEigenvector, smul_smul, ← sub_smul]
  have hCv : Cclm v = q • v :=
    calc Cclm v = v - B v := rfl
      _ = v - lam • v := by rw [hBv]
      _ = (1 - lam) • v := by rw [sub_smul (1 : ℂ) lam v, one_smul]
  have hLmw : (leftShift ^ m) w = (α ^ m) • w + ((m : ℂ) * α ^ m) • v := by
    have hcomm := (leftShift_pow_comm_numberOp m).2 v hvN
    have hLmv : (leftShift ^ m) v = (α ^ m) • v := leftShift_pow_leftShiftEigenvector α hα m
    have hsub : (⟨(leftShift ^ m) v, (leftShift_pow_comm_numberOp m).1 v hvN⟩ : numberOp.domain) =
        (α ^ m) • ⟨v, hvN⟩ := Subtype.ext hLmv
    rw [hsub, numberOp.map_smul, hLmv, smul_smul] at hcomm
    have h1 : (α ^ m) • w - (leftShift ^ m) w = (-(m : ℂ) * α ^ m) • v := hcomm
    calc (leftShift ^ m) w
        = (α ^ m) • w - ((α ^ m) • w - (leftShift ^ m) w) := (sub_sub_cancel _ _).symm
      _ = (α ^ m) • w - (-(m : ℂ) * α ^ m) • v := by rw [h1]
      _ = (α ^ m) • w + ((m : ℂ) * α ^ m) • v := by
            rw [neg_mul, neg_smul, sub_neg_eq_add]
  have hCw : Cclm w = q • w + (c₀ * (m : ℂ) * α ^ m) • v := by
    change w - (ω • w - c₀ • (leftShift ^ m) w) = _
    rw [hLmw, smul_add, smul_smul, smul_smul]
    have h1 : w - (ω • w - ((c₀ * α ^ m) • w + (c₀ * ((m : ℂ) * α ^ m)) • v)) =
        (1 - (ω - c₀ * α ^ m)) • w + (c₀ * (m : ℂ) * α ^ m) • v := by
      rw [sub_smul, sub_smul, one_smul, mul_assoc]; abel
    exact h1
  have hCpow_v : ∀ k : ℕ, (Cclm ^ k) v = (q ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, hCv, map_smul, ih, smul_smul, pow_succ']
  have hCpow_w : ∀ k : ℕ, (Cclm ^ (k + 1)) w =
      (q ^ (k + 1)) • w + (((k + 1 : ℕ) : ℂ) * (c₀ * (m : ℂ) * α ^ m) * q ^ k) • v := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, mul_one]; exact hCw
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, map_smul, hCw, hCv,
        smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]
      congr 1; congr 1; rw [pow_succ]; push_cast; ring
  have hpow_dom : ∀ (k : ℕ) (x : ell2), x ∈ ((oneSubOp Bpmap).pow k).domain := by
    intro k
    induction k with
    | zero =>
      intro x; rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
    | succ k ih =>
      intro x; rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      exact ⟨by simp [Bpmap], ih _⟩
  have hpow_eq : ∀ (k : ℕ) (x : ell2), (oneSubOp Bpmap).pow k ⟨x, hpow_dom k x⟩ = (Cclm ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x; rw [LinearPMap.pow_succ_apply, ih]
      change (Cclm ^ k) (Cclm x) = (Cclm ^ (k + 1)) x
      rw [pow_succ, mul_apply_eq_comp]
  have hsumm_log : Summable (fun k : ℕ ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) * q ^ (k + 1)) := by
    refine Summable.of_norm ?_
    have hgeom := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_neg, norm_inv, Complex.norm_natCast, norm_pow, pow_succ']
    have hinv : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    calc (((k + 1 : ℕ) : ℝ))⁻¹ * (‖q‖ * ‖q‖ ^ k)
        ≤ 1 * (‖q‖ * ‖q‖ ^ k) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = ‖q‖ * ‖q‖ ^ k := one_mul _
  set L0 : ℂ := ∑' k : ℕ, (-(((k + 1 : ℕ) : ℂ)⁻¹)) * q ^ (k + 1)
  have hLv_tendsto : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)) ⟨v, hpow_dom (k + 1) v⟩)
      atTop (𝓝 (L0 • v)) := by
    have ht := hsumm_log.hasSum.tendsto_sum_nat.smul_const v
    refine ht.congr fun K ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * q ^ (k + 1)) • v =
      (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨v, hpow_dom (k + 1) v⟩
    rw [hpow_eq, hCpow_v, smul_smul]
  have hgeom_q : HasSum (fun k : ℕ ↦ q ^ k) (1 - q)⁻¹ := hasSum_geometric_of_norm_lt_one hq
  have h1mq : 1 - q = lam := by simp [q]
  rw [h1mq] at hgeom_q
  have hLw_tendsto : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)) ⟨w, hpow_dom (k + 1) w⟩)
      atTop (𝓝 (L0 • w + (-(c₀ * (m : ℂ) * α ^ m / lam)) • v)) := by
    have ht1 := hsumm_log.hasSum.tendsto_sum_nat.smul_const w
    have ht2 := (hgeom_q.tendsto_sum_nat.const_mul (-(c₀ * (m : ℂ) * α ^ m))).smul_const v
    have hlim : (-(c₀ * (m : ℂ) * α ^ m)) * lam⁻¹ = -(c₀ * (m : ℂ) * α ^ m / lam) := by
      rw [div_eq_mul_inv, neg_mul]
    rw [hlim] at ht2
    refine (ht1.add ht2).congr fun K ↦ ?_
    rw [Finset.sum_smul, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * q ^ (k + 1)) • w +
        ((-(c₀ * (m : ℂ) * α ^ m)) * q ^ k) • v =
      (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨w, hpow_dom (k + 1) w⟩
    rw [hpow_eq, hCpow_w, smul_add, smul_smul, smul_smul]
    congr 2
    have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk1]
  have hvLog : v ∈ (opLog Bpmap).domain := ⟨fun k ↦ hpow_dom (k + 1) v, L0 • v, hLv_tendsto⟩
  have hwLog : w ∈ (opLog Bpmap).domain :=
    ⟨fun k ↦ hpow_dom (k + 1) w, L0 • w + (-(c₀ * (m : ℂ) * α ^ m / lam)) • v, hLw_tendsto⟩
  have hvLog_eq : opLog Bpmap ⟨v, hvLog⟩ = L0 • v := hLv_tendsto.limUnder_eq
  have hwLog_eq : opLog Bpmap ⟨w, hwLog⟩ = L0 • w + (-(c₀ * (m : ℂ) * α ^ m / lam)) • v :=
    hLw_tendsto.limUnder_eq
  have hLog_memN : opLog Bpmap ⟨v, hvLog⟩ ∈ numberOp.domain := by
    rw [hvLog_eq]; exact numberOp.domain.smul_mem L0 hvN
  have hcomm : v ∈ (opComm numberOp (opLog Bpmap)).domain := by
    rw [mem_opComm_domain_iff]
    exact ⟨⟨hvLog, hLog_memN⟩, ⟨hvN, hwLog⟩⟩
  refine ⟨hcomm, ?_⟩
  rw [opComm_apply (A := numberOp) (B := opLog Bpmap)
    (mem_opComm_domain_iff.mp hcomm).1.1 (mem_opComm_domain_iff.mp hcomm).1.2
    (mem_opComm_domain_iff.mp hcomm).2.1 (mem_opComm_domain_iff.mp hcomm).2.2]
  have hsub1 : (⟨opLog Bpmap ⟨v, (mem_opComm_domain_iff.mp hcomm).1.1⟩,
      (mem_opComm_domain_iff.mp hcomm).1.2⟩ : numberOp.domain) = L0 • ⟨v, hvN⟩ :=
    Subtype.ext hvLog_eq
  rw [hsub1, numberOp.map_smul]
  change L0 • w - opLog Bpmap ⟨w, hwLog⟩ = (c₀ * (m : ℂ) * α ^ m / lam) • v
  rw [hwLog_eq, neg_smul, ← sub_eq_add_neg, sub_sub_cancel]

/-- **Theorem 6.1 (`\label{Y1}`, Part 2)**: For every `m ≥ 1`, the CCR-domain
`ℓ²_m ∩ D(N log(L^m)) ∩ D((log L^m) N)` is infinite-dimensional. -/
theorem not_finite_ccrDomain_opLog_leftShift_pow {m : ℕ} (hm : 0 < m) :
    ¬ Module.Finite ℂ ((ell2SubM m ⊓
      (opComm numberOp (opLog ((leftShift ^ m).toLinearMap.toPMap ⊤))).domain :
      Submodule ℂ ell2)) := by
  let D : Submodule ℂ ell2 :=
    ell2SubM m ⊓ (opComm numberOp (opLog ((leftShift ^ m).toLinearMap.toPMap ⊤))).domain
  let α : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
  have hα0 : ∀ k : ℕ, 0 < α k := fun k ↦ by dsimp only [α]; positivity
  have hα1 : ∀ k : ℕ, α k < 1 := fun k ↦ by
    dsimp only [α]; rw [div_lt_one (by positivity)]; push_cast; linarith
  have hα_norm : ∀ k : ℕ, ‖(α k : ℂ)‖ < 1 := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hα0 k).le]; exact hα1 k
  have hα_inj : Function.Injective (fun k : ℕ ↦ (α k : ℂ)) := by
    intro i j hij
    have hR : α i = α j := Complex.ofReal_injective hij
    dsimp only [α] at hR
    have hi : ((i + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hj : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hi hj] at hR
    push_cast at hR
    ring_nf at hR
    exact Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ))
  let v : ℕ → ell2 := fun k ↦ leftShiftEigenvector (α k : ℂ) (hα_norm k)
  have hv_mem : ∀ k : ℕ, v k ∈ D := fun k ↦ by
    have hq_pos : 0 < α k ^ m := pow_pos (hα0 k) m
    have hq_lt1 : α k ^ m < 1 := pow_lt_one₀ (hα0 k).le (hα1 k) hm.ne'
    have h1m : ‖1 - ((α k : ℂ) ^ m)‖ < 1 := by
      have hrew : (1 : ℂ) - (α k : ℂ) ^ m = ((1 - α k ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [mem_ell2SubM_iff]
      have hpow : ∀ K : ℕ, ((ContinuousLinearMap.id ℂ ell2 - leftShift ^ m) ^ K) (v k) =
          ((1 - (α k : ℂ) ^ m) ^ K) • v k := fun K ↦ by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [pow_succ, mul_apply_eq_comp]
          have h1 : (ContinuousLinearMap.id ℂ ell2 - leftShift ^ m) (v k) =
              (1 - (α k : ℂ) ^ m) • v k := by
            change v k - (leftShift ^ m) (v k) = _
            rw [leftShift_pow_leftShiftEigenvector, sub_smul, one_smul]
          rw [h1, map_smul, ih, smul_smul, pow_succ']
      simp_rw [hpow]
      have h0 : Tendsto (fun K : ℕ ↦ (1 - (α k : ℂ) ^ m) ^ K) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1m
      simpa only [zero_smul] using h0.smul_const (v k)
    · have hB_eq : (0 : ℂ) • ContinuousLinearMap.id ℂ ell2 - (-1 : ℂ) • leftShift ^ m =
          leftShift ^ m := by ext φ n; simp
      have hlam : ‖1 - ((0 : ℂ) - (-1 : ℂ) * (α k : ℂ) ^ m)‖ < 1 := by
        simpa only [zero_sub, neg_one_mul, neg_neg] using h1m
      have hc := (opComm_numberOp_opLog_omegaSub_eigenvector 0 (-1) m (hα_norm k) hlam).1
      rwa [hB_eq] at hc
  -- Prove linear independence of `v` by induction on support size via `leftShift (v k) = α k • v k`
  have hli : LinearIndependent ℂ (fun k : ℕ ↦ (⟨v k, hv_mem k⟩ : D)) := by
    rw [linearIndependent_iff']
    intro s g hg
    induction s using Finset.strongInduction generalizing g with
    | H s ih =>
      intro i hi
      by_cases hcard : s.card ≤ 1
      · have hs : s = {i} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hi, fun j hj ↦ Finset.card_le_one_iff.mp hcard hj hi⟩
        rw [hs, Finset.sum_singleton] at hg
        have hval := congrArg Subtype.val hg
        simp only [Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
        exact (smul_eq_zero.mp hval).resolve_right (leftShiftEigenvector_ne_zero _ _)
      · have hne : (s.erase i).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have h1 : s.card ≤ 1 := by
            have := Finset.card_erase_of_mem hi
            rw [hempty, Finset.card_empty] at this
            omega
          exact hcard h1
        obtain ⟨j, hj_er⟩ := hne
        have hj : j ∈ s := Finset.mem_of_mem_erase hj_er
        have hji : j ≠ i := Finset.ne_of_mem_erase hj_er
        have hval : ∑ k ∈ s, g k • v k = 0 := by
          have := congrArg D.subtype hg
          simpa only [map_sum, map_smul, map_zero, Submodule.coe_subtype] using this
        have hshift := congrArg (fun x : ell2 ↦ leftShift x - (α j : ℂ) • x) hval
        simp only [map_zero, smul_zero, sub_zero, map_sum, map_smul, Finset.smul_sum,
          ← Finset.sum_sub_distrib] at hshift
        have hterm : ∀ k ∈ s, g k • leftShift (v k) - (α j : ℂ) • g k • v k =
            (g k * ((α k : ℂ) - (α j : ℂ))) • v k := fun k _ ↦ by
          rw [leftShift_leftShiftEigenvector, smul_smul, smul_smul, ← sub_smul]
          congr 1; ring
        rw [Finset.sum_congr rfl hterm] at hshift
        have herase : ∑ k ∈ s.erase j, (g k * ((α k : ℂ) - (α j : ℂ))) •
            (⟨v k, hv_mem k⟩ : D) = 0 := by
          apply Subtype.ext
          change D.subtype _ = D.subtype 0
          simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype]
          have hsplit := Finset.add_sum_erase s
            (fun k ↦ (g k * ((α k : ℂ) - (α j : ℂ))) • v k) hj
          simp only [sub_self, mul_zero, zero_smul, zero_add] at hsplit
          rw [hsplit]; exact hshift
        have hprod := ih (s.erase j) (Finset.erase_ssubset hj)
          (fun k ↦ g k * ((α k : ℂ) - (α j : ℂ))) herase i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
        have hdiff_ne : (α i : ℂ) - (α j : ℂ) ≠ 0 :=
          sub_ne_zero.mpr fun heq ↦ hji (hα_inj heq.symm)
        exact (mul_eq_zero.mp hprod).resolve_right hdiff_ne
  intro hfin
  have : Module.Finite ℂ D := hfin
  let d : ℕ := Module.finrank ℂ D
  have hli_fin : LinearIndependent ℂ (fun i : Fin (d + 1) ↦ (⟨v i.1, hv_mem i.1⟩ : D)) :=
    hli.comp Fin.val Fin.val_injective
  have hle := hli_fin.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-- **Theorem 6.1 (`\label{Y1}`, Part 3)**: `(i / m) log(L^m)` is a conjugate operator of `N`
for every `m ≥ 1`. -/
theorem isConjugateOperator_numberOp_opLog_leftShift_pow {m : ℕ} (hm : 0 < m) :
    IsConjugateOperator numberOp
      ((Complex.I / (m : ℂ)) • opLog ((leftShift ^ m).toLinearMap.toPMap ⊤)) := by
  let D : Submodule ℂ ell2 :=
    ell2SubM m ⊓ (opComm numberOp (opLog ((leftShift ^ m).toLinearMap.toPMap ⊤))).domain
  have hD_ne : D ≠ ⊥ := by
    intro hbot
    apply not_finite_ccrDomain_opLog_leftShift_pow hm
    change Module.Finite ℂ D
    rw [hbot]; infer_instance
  refine ⟨isSelfAdjoint_numberOp, D, hD_ne,
    fun φ hφ ↦ (opComm_numberOp_opLog_leftShift_pow hm hφ.1 hφ.2).1,
    fun φ ↦ (opComm_numberOp_opLog_leftShift_pow hm φ.2.1 φ.2.2).2⟩

end RegimeZero

/-! ### 2. Section 6.2: `𝒯_{𝔻 \ {0}}` — Theorem 6.2 (`\label{Y2}`) -/

section RegimePuncturedDisk

/-- CCR-domain `D(ω - z^m, c)` from Section 6 (line 2015). -/
@[expose]
def ccrDomainOmega (ω c : ℂ) (m : ℕ) : Submodule ℂ ell2 :=
  Submodule.span ℂ {φ : ell2 | ∃ α : ℂ, ‖1 - ω + α ^ m‖ < 1 ∧
    α ^ m = c * ((m : ℂ) + c)⁻¹ * ω ∧ leftShift φ = α • φ}

theorem ccrDomainOmega_def (ω c : ℂ) (m : ℕ) :
    ccrDomainOmega ω c m = Submodule.span ℂ {φ : ell2 | ∃ α : ℂ, ‖1 - ω + α ^ m‖ < 1 ∧
      α ^ m = c * ((m : ℂ) + c)⁻¹ * ω ∧ leftShift φ = α • φ} := rfl

private lemma eigvec_eq_smul_leftShiftEigenvector {α : ℂ} {φ : ell2}
    (hφ : φ ≠ 0) (heig : leftShift φ = α • φ) :
    ∃ hα : ‖α‖ < 1, φ = φ 0 • leftShiftEigenvector α hα := by
  have hcoord : ∀ n : ℕ, φ n = α ^ n * φ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := congrArg (fun f : ell2 ↦ f n) heig
      rw [leftShift_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih] at h1
      rw [h1, pow_succ']; ring
  have hφ0 : φ 0 ≠ 0 := by
    intro h0; apply hφ; ext n; rw [hcoord n, h0, mul_zero]; rfl
  have hα : ‖α‖ < 1 := by
    by_contra hge; push Not at hge
    have hsum := ell2_summable_norm_sq φ
    have ht := hsum.tendsto_atTop_zero
    have hge_term : ∀ n : ℕ, ‖φ 0‖ ^ 2 ≤ ‖φ n‖ ^ 2 := fun n ↦ by
      rw [hcoord n, norm_mul, mul_pow, norm_pow]
      have h1 : 1 ≤ (‖α‖ ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ hge)
      nlinarith [sq_nonneg ‖φ 0‖]
    have hlim_le : ‖φ 0‖ ^ 2 ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hge_term)
    have hpos : 0 < ‖φ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ0)
    linarith
  refine ⟨hα, ?_⟩
  ext n
  rw [hcoord n, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, leftShiftEigenvector_apply, mul_comm]

/-- For any nonzero polynomial `r : Polynomial ℂ`, `ker(r(L))` has finite dimension
`≤ r.natDegree`. -/
theorem finite_ker_poly_leftShift {r : Polynomial ℂ} (hr : r ≠ 0) :
    Module.Finite ℂ (LinearMap.ker (Polynomial.aeval leftShift r).toLinearMap) ∧
      Module.finrank ℂ (LinearMap.ker (Polynomial.aeval leftShift r).toLinearMap) ≤
        r.natDegree := by
  let K := LinearMap.ker (Polynomial.aeval leftShift r).toLinearMap
  let evalFin : K →ₗ[ℂ] (Fin r.natDegree → ℂ) :=
    { toFun := fun φ i ↦ φ.1 i.1
      map_add' := fun φ ψ ↦ rfl
      map_smul' := fun c φ ↦ rfl }
  have hpoly_apply : ∀ (φ : ell2) (k : ℕ),
      (Polynomial.aeval leftShift r) φ k =
        ∑ j ∈ Finset.range (r.natDegree + 1), r.coeff j * φ (k + j) := fun φ k ↦ by
    rw [Polynomial.aeval_eq_sum_range]
    have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ell2 →L[ℂ] ell2),
        (∑ j ∈ s, f j) φ k = ∑ j ∈ s, f j φ k := fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_apply, lp.coeFn_add, Pi.add_apply, ih]
    rw [hsum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, leftShift_pow_apply]
  have hinj : Function.Injective evalFin := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ0
    apply Subtype.ext
    ext n
    change φ.1 n = 0
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < r.natDegree
      · exact congrFun hφ0 ⟨n, hlt⟩
      · have hker : (Polynomial.aeval leftShift r) φ.1 (n - r.natDegree) = 0 := by
          have := LinearMap.mem_ker.mp φ.2
          exact congrArg (fun f : ell2 ↦ f (n - r.natDegree)) this
        rw [hpoly_apply, Finset.sum_range_succ] at hker
        have hprev : ∑ j ∈ Finset.range r.natDegree, r.coeff j * φ.1 (n - r.natDegree + j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [ih (n - r.natDegree + j) (by omega), mul_zero]
        rw [hprev, zero_add, show n - r.natDegree + r.natDegree = n by omega] at hker
        exact (mul_eq_zero.mp hker).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hr)
  have hfin : Module.Finite ℂ K := Module.Finite.of_injective evalFin hinj
  refine ⟨hfin, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi, Fintype.card_fin] using hle

/-- `ccrDomainOmega ω c m` is always finite-dimensional (of dimension `≤ m`) for `m ≥ 1`. -/
theorem finite_ccrDomainOmega (ω c : ℂ) {m : ℕ} (hm : 0 < m) :
    Module.Finite ℂ (ccrDomainOmega ω c m) ∧ Module.finrank ℂ (ccrDomainOmega ω c m) ≤ m := by
  let z : ℂ := c * ((m : ℂ) + c)⁻¹ * ω
  let r : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C z
  have hr_deg : r.natDegree = m := by
    dsimp only [r]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow m
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hm
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hr_deg; omega
  have hle_ker : ccrDomainOmega ω c m ≤
      LinearMap.ker (Polynomial.aeval leftShift r).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro φ ⟨α, _, hαm, heig⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have haeval : Polynomial.aeval leftShift r =
        leftShift ^ m - z • ContinuousLinearMap.id ℂ ell2 := by
      simp [r, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
    change (Polynomial.aeval leftShift r) φ = 0
    rw [haeval, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    have hpow : ∀ k : ℕ, (leftShift ^ k) φ = (α ^ k) • φ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, heig, map_smul, ih, smul_smul, pow_succ']
    rw [hpow m, hαm, sub_self]
  obtain ⟨hfinK, hrankK⟩ := finite_ker_poly_leftShift hr_ne
  have hinj : Function.Injective (Submodule.inclusion hle_ker) :=
    Submodule.inclusion_injective hle_ker
  have hfin : Module.Finite ℂ (ccrDomainOmega ω c m) :=
    Module.Finite.of_injective (Submodule.inclusion hle_ker) hinj
  refine ⟨hfin, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-- **Theorem 6.2 (`\label{Y2}`, Part 1 — repaired with `‖1 - ω‖ < 1`)**: For `m ≥ 1`, `ω ≠ 0`,
and `‖1 - ω‖ < 1` (which covers all `ω ∈ 𝔻 \ {0}` satisfying the condition `|ω - 1| < 1` used
in the proof on line 2030), for all sufficiently small `c ∈ ℂ \ {0}`, `D(ω - z^m, c)` is a
nonzero finite-dimensional CCR-domain for `N` and `-(i / c) log(ω 1 - L^m)`. -/
theorem thm62_positive_repaired {ω : ℂ} {m : ℕ} (hm : 0 < m) (hω0 : ω ≠ 0) (h1ω : ‖1 - ω‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℂ, c ≠ 0 → ‖c‖ < δ →
      ccrDomainOmega ω c m ≠ ⊥ ∧
      Module.Finite ℂ (ccrDomainOmega ω c m) ∧
      IsCCRDomain numberOp
        ((-(Complex.I / c)) •
          opLog ((ω • ContinuousLinearMap.id ℂ ell2 - leftShift ^ m).toLinearMap.toPMap ⊤))
        (ccrDomainOmega ω c m) := by
  let δ : ℝ := min ((m : ℝ) / 2) ((1 - ‖1 - ω‖) * (m : ℝ) / (2 * ‖ω‖ + 2))
  have hδ : 0 < δ := by
    refine lt_min (by positivity)
      (div_pos (mul_pos (sub_pos.mpr h1ω) (by positivity)) (by positivity))
  refine ⟨δ, hδ, fun c hc0 hcδ ↦ ?_⟩
  have hc_half : ‖c‖ < (m : ℝ) / 2 := lt_of_lt_of_le hcδ (min_le_left _ _)
  have hc_eps : ‖c‖ < (1 - ‖1 - ω‖) * (m : ℝ) / (2 * ‖ω‖ + 2) :=
    lt_of_lt_of_le hcδ (min_le_right _ _)
  have hmc_ge : (m : ℝ) / 2 < ‖(m : ℂ) + c‖ := by
    have htri := norm_sub_norm_le (m : ℂ) (-c)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at htri
    linarith
  have hmc_ne : (m : ℂ) + c ≠ 0 :=
    norm_pos_iff.mp (by linarith [show (0 : ℝ) < (m : ℝ) / 2 by positivity])
  let z : ℂ := c * ((m : ℂ) + c)⁻¹ * ω
  have hz_ne : z ≠ 0 := mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero hmc_ne)) hω0
  have hz_norm : ‖z‖ < 1 - ‖1 - ω‖ := by
    have h1 : ‖z‖ = (‖c‖ / ‖(m : ℂ) + c‖) * ‖ω‖ := by
      simp only [z, norm_mul, norm_inv, div_eq_mul_inv]
    have h2 : ‖c‖ / ‖(m : ℂ) + c‖ ≤ ‖c‖ / ((m : ℝ) / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg c) (by positivity) hmc_ge.le
    have h3 : (‖c‖ / ((m : ℝ) / 2)) * ‖ω‖ < 1 - ‖1 - ω‖ := by
      have hm_pos : (0 : ℝ) < m := by positivity
      have hden : (0 : ℝ) < 2 * ‖ω‖ + 2 := by positivity
      have hmul := (lt_div_iff₀ hden).mp hc_eps
      have h1' : (‖c‖ / ((m : ℝ) / 2)) * ‖ω‖ = 2 * ‖c‖ * ‖ω‖ / (m : ℝ) := by field_simp [hm_pos.ne']
      rw [h1', div_lt_iff₀ hm_pos]
      nlinarith [norm_nonneg c, norm_nonneg ω]
    have h4 : (‖c‖ / ‖(m : ℂ) + c‖) * ‖ω‖ ≤ (‖c‖ / ((m : ℝ) / 2)) * ‖ω‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg ω)
    linarith
  have hz_lt1 : ‖z‖ < 1 := by linarith [norm_nonneg (1 - ω)]
  let α : ℂ := z ^ ((m : ℂ)⁻¹)
  have hα_pow : α ^ m = z := Complex.cpow_nat_inv_pow z hm.ne'
  have hα_lt : ‖α‖ < 1 := by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ ‖α‖ ^ m := one_le_pow₀ hge
    rw [← norm_pow, hα_pow] at h1; linarith
  have h1ωz : ‖1 - ω + α ^ m‖ < 1 := by
    rw [hα_pow]
    calc ‖1 - ω + z‖ ≤ ‖1 - ω‖ + ‖z‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hne : ccrDomainOmega ω c m ≠ ⊥ := by
    intro hbot
    have hmem : leftShiftEigenvector α hα_lt ∈ ccrDomainOmega ω c m :=
      Submodule.subset_span ⟨α, h1ωz, hα_pow, leftShift_leftShiftEigenvector α hα_lt⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact leftShiftEigenvector_ne_zero α hα_lt hmem
  let B : ell2 →L[ℂ] ell2 := ω • ContinuousLinearMap.id ℂ ell2 - leftShift ^ m
  let Bpmap : ell2 →ₗ.[ℂ] ell2 := B.toLinearMap.toPMap ⊤
  have hgen : ∀ φ ∈ {ψ : ell2 | ∃ β : ℂ, ‖1 - ω + β ^ m‖ < 1 ∧
      β ^ m = c * ((m : ℂ) + c)⁻¹ * ω ∧ leftShift ψ = β • ψ},
      ∃ hcomm : φ ∈ (opComm numberOp ((-(Complex.I / c)) • opLog Bpmap)).domain,
        opComm numberOp ((-(Complex.I / c)) • opLog Bpmap) ⟨φ, hcomm⟩ = (-Complex.I) • φ := by
    rintro φ ⟨β, h1β, hβm, heig⟩
    by_cases hφ0 : φ = 0
    · subst hφ0
      refine ⟨(opComm numberOp _).domain.zero_mem, ?_⟩
      rw [smul_zero]
      exact (opComm numberOp _).map_zero
    · obtain ⟨hβ_lt, hφ_eq⟩ := eigvec_eq_smul_leftShiftEigenvector hφ0 heig
      have hlam : ‖1 - (ω - (1 : ℂ) * β ^ m)‖ < 1 := by
        rwa [show (1 : ℂ) - (ω - (1 : ℂ) * β ^ m) = 1 - ω + β ^ m by ring]
      have hB_eq : ω • ContinuousLinearMap.id ℂ ell2 - (1 : ℂ) • leftShift ^ m = B := by
        simp [B]
      have hP : (ω • ContinuousLinearMap.id ℂ ell2 -
          (1 : ℂ) • leftShift ^ m).toLinearMap.toPMap ⊤ = Bpmap :=
        congrArg (fun T : ell2 →L[ℂ] ell2 ↦ T.toLinearMap.toPMap ⊤) hB_eq
      have hpair : ∃ hcommv : leftShiftEigenvector β hβ_lt ∈
            (opComm numberOp (opLog Bpmap)).domain,
          opComm numberOp (opLog Bpmap) ⟨leftShiftEigenvector β hβ_lt, hcommv⟩ =
            ((1 : ℂ) * (m : ℂ) * β ^ m / (ω - (1 : ℂ) * β ^ m)) •
              leftShiftEigenvector β hβ_lt := by
        have h0 := opComm_numberOp_opLog_omegaSub_eigenvector ω 1 m hβ_lt hlam
        dsimp only at h0
        rwa [hP] at h0
      obtain ⟨hcommv, hveq⟩ := hpair
      have hratio : (1 : ℂ) * (m : ℂ) * β ^ m / (ω - (1 : ℂ) * β ^ m) = c := by
        rw [one_mul, one_mul, hβm]
        have hden : ω - c * ((m : ℂ) + c)⁻¹ * ω = (m : ℂ) * ((m : ℂ) + c)⁻¹ * ω := by
          field_simp [hmc_ne]; ring
        rw [hden]
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        field_simp [hmc_ne, hmC, hω0]
      rw [hratio] at hveq
      have hcommφ : φ ∈ (opComm numberOp (opLog Bpmap)).domain := by
        rw [hφ_eq]; exact (opComm numberOp (opLog Bpmap)).domain.smul_mem _ hcommv
      have hφeq : opComm numberOp (opLog Bpmap) ⟨φ, hcommφ⟩ = c • φ := by
        have hsub : (⟨φ, hcommφ⟩ : (opComm numberOp (opLog Bpmap)).domain) =
            φ 0 • ⟨leftShiftEigenvector β hβ_lt, hcommv⟩ := Subtype.ext hφ_eq
        rw [hsub, (opComm numberOp (opLog Bpmap)).map_smul, hveq, smul_smul, mul_comm,
          ← smul_smul, ← hφ_eq]
      have h1 := mem_opComm_domain_iff.mp hcommφ
      have hcommT : φ ∈ (opComm numberOp ((-(Complex.I / c)) • opLog Bpmap)).domain := by
        rw [mem_opComm_domain_iff]
        refine ⟨⟨h1.1.1, ?_⟩, ⟨h1.2.1, h1.2.2⟩⟩
        change (-(Complex.I / c)) • opLog Bpmap ⟨φ, h1.1.1⟩ ∈ numberOp.domain
        exact numberOp.domain.smul_mem _ h1.1.2
      refine ⟨hcommT, ?_⟩
      rw [opComm_apply (A := numberOp) (B := (-(Complex.I / c)) • opLog Bpmap)
        (mem_opComm_domain_iff.mp hcommT).1.1 (mem_opComm_domain_iff.mp hcommT).1.2
        (mem_opComm_domain_iff.mp hcommT).2.1 (mem_opComm_domain_iff.mp hcommT).2.2]
      have hsub1 : (⟨((-(Complex.I / c)) • opLog Bpmap) ⟨φ, (mem_opComm_domain_iff.mp hcommT).1.1⟩,
          (mem_opComm_domain_iff.mp hcommT).1.2⟩ : numberOp.domain) =
          (-(Complex.I / c)) • ⟨opLog Bpmap ⟨φ, h1.1.1⟩, h1.1.2⟩ := rfl
      rw [hsub1, numberOp.map_smul]
      change (-(Complex.I / c)) • numberOp ⟨opLog Bpmap ⟨φ, h1.1.1⟩, h1.1.2⟩ -
        (-(Complex.I / c)) • opLog Bpmap ⟨numberOp ⟨φ, h1.2.1⟩, h1.2.2⟩ = (-Complex.I) • φ
      rw [← smul_sub]
      have hdiff : numberOp ⟨opLog Bpmap ⟨φ, h1.1.1⟩, h1.1.2⟩ -
          opLog Bpmap ⟨numberOp ⟨φ, h1.2.1⟩, h1.2.2⟩ = c • φ := by
        simpa only [opComm_apply (A := numberOp) (B := opLog Bpmap)
          h1.1.1 h1.1.2 h1.2.1 h1.2.2] using hφeq
      rw [hdiff, smul_smul]
      congr 1; field_simp [hc0]
  have hle : ccrDomainOmega ω c m ≤ (opComm numberOp ((-(Complex.I / c)) • opLog Bpmap)).domain :=
    Submodule.span_le.mpr fun φ hφ ↦ (hgen φ hφ).1
  refine ⟨hne, (finite_ccrDomainOmega ω c hm).1, hne, hle, ?_⟩
  rintro ⟨φ, hφ⟩
  refine Submodule.span_induction (p := fun x hx ↦
    opComm numberOp ((-(Complex.I / c)) • opLog Bpmap) ⟨x, hle hx⟩ = (-Complex.I) • x)
    ?_ (by rw [smul_zero]; exact (opComm numberOp _).map_zero) ?_ ?_ hφ
  · intro x hx; exact (hgen x hx).2
  · intro x y hx hy ihx ihy
    have hsub : (⟨x + y, hle (Submodule.add_mem _ hx hy)⟩ :
        (opComm numberOp ((-(Complex.I / c)) • opLog Bpmap)).domain) =
        ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
    rw [hsub, (opComm numberOp _).map_add, ihx, ihy, smul_add]
  · intro a x hx ihx
    have hsub : (⟨a • x, hle (Submodule.smul_mem _ a hx)⟩ :
        (opComm numberOp ((-(Complex.I / c)) • opLog Bpmap)).domain) =
        a • ⟨x, hle hx⟩ := rfl
    rw [hsub, (opComm numberOp _).map_smul, ihx, smul_smul, mul_comm, ← smul_smul]

/-- **Theorem 6.2 (`\label{Y2}`, Part 2 — unconditional)**: For every `m ≥ 1`, `ω ≠ 0`, and
`c ≠ 0`, there is no infinite-dimensional CCR-domain for `N` and `c • log(ω 1 - L^m)`; in fact
every CCR-domain has dimension at most `m`. -/
theorem thm62_no_infinite_dim_ccrDomain {ω c : ℂ} {m : ℕ} (hm : 0 < m) (hω : ω ≠ 0) (hc : c ≠ 0)
    (D : Submodule ℂ ell2)
    (hD : IsCCRDomain numberOp
      (c • opLog ((ω • ContinuousLinearMap.id ℂ ell2 - leftShift ^ m).toLinearMap.toPMap ⊤)) D) :
    Module.Finite ℂ D ∧ Module.finrank ℂ D ≤ m := by
  let B : ell2 →L[ℂ] ell2 := ω • ContinuousLinearMap.id ℂ ell2 - leftShift ^ m
  let Bpmap : ell2 →ₗ.[ℂ] ell2 := B.toLinearMap.toPMap ⊤
  let Q : ell2 →L[ℂ] ell2 := ContinuousLinearMap.id ℂ ell2 - B
  set c' : ℂ := -Complex.I / c
  have hc' : c' ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc
  -- Polynomial `r(z) = (-(m : ℂ) - c') z^m + c' ω` has degree `≤ m` and constant term `c' ω ≠ 0`
  let r : Polynomial ℂ :=
    Polynomial.C (c' * ω) - Polynomial.C ((m : ℂ) + c') * Polynomial.X ^ m
  have hr_ne : r ≠ 0 := by
    intro h0
    have hcoeff0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h0
    simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, hm.ne, ↓reduceIte, mul_zero, sub_zero,
      Polynomial.coeff_zero] at hcoeff0
    exact mul_ne_zero hc' hω hcoeff0
  have hr_deg : r.natDegree ≤ m := by
    dsimp only [r]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]; exact Nat.zero_le m
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  -- Show `D ≤ ker (r(L))` by coordinatewise telescoping
  have hQ_dom : ∀ v ∈ numberOp.domain, Q v ∈ numberOp.domain := fun v hv ↦ by
    have hQeq : Q v = (1 - ω) • v + (leftShift ^ m) v := by
      change v - (ω • v - (leftShift ^ m) v) = _; rw [sub_smul, one_smul]; abel
    rw [hQeq]
    exact numberOp.domain.add_mem (numberOp.domain.smul_mem _ hv)
      ((leftShift_pow_comm_numberOp m).1 v hv)
  have hQ_comm : ∀ (v : ell2) (hv : v ∈ numberOp.domain),
      numberOp ⟨Q v, hQ_dom v hv⟩ - Q (numberOp ⟨v, hv⟩) = (-(m : ℂ)) • (leftShift ^ m) v := by
    intro v hv
    have hQeq : ∀ x : ell2, Q x = (1 - ω) • x + (leftShift ^ m) x := fun x ↦ by
      change x - (ω • x - (leftShift ^ m) x) = _; rw [sub_smul, one_smul]; abel
    have hsub : (⟨Q v, hQ_dom v hv⟩ : numberOp.domain) =
        (1 - ω) • ⟨v, hv⟩ + ⟨(leftShift ^ m) v, (leftShift_pow_comm_numberOp m).1 v hv⟩ :=
      Subtype.ext (hQeq v)
    rw [hsub, numberOp.map_add, numberOp.map_smul, hQeq (numberOp ⟨v, hv⟩)]
    have hLm := (leftShift_pow_comm_numberOp m).2 v hv
    calc (1 - ω) • numberOp ⟨v, hv⟩ + numberOp ⟨(leftShift ^ m) v, _⟩ -
            ((1 - ω) • numberOp ⟨v, hv⟩ + (leftShift ^ m) (numberOp ⟨v, hv⟩))
        = numberOp ⟨(leftShift ^ m) v, _⟩ - (leftShift ^ m) (numberOp ⟨v, hv⟩) := by abel
      _ = (-(m : ℂ)) • (leftShift ^ m) v := hLm
  have hQL_comm : ∀ x : ell2, Q ((leftShift ^ m) x) = (leftShift ^ m) (Q x) := fun x ↦ by
    have hQeq : ∀ y : ell2, Q y = (1 - ω) • y + (leftShift ^ m) y := fun y ↦ by
      change y - (ω • y - (leftShift ^ m) y) = _; rw [sub_smul, one_smul]; abel
    rw [hQeq, hQeq, map_add, map_smul]
  have hQpow_dom : ∀ (k : ℕ) (v : ell2), v ∈ numberOp.domain → (Q ^ k) v ∈ numberOp.domain := by
    intro k
    induction k with
    | zero => intro v hv; simpa using hv
    | succ k ih =>
      intro v hv; rw [pow_succ, mul_apply_eq_comp]; exact ih _ (hQ_dom v hv)
  have hQpow_comm : ∀ (k : ℕ) (v : ell2) (hv : v ∈ numberOp.domain),
      numberOp ⟨(Q ^ (k + 1)) v, hQpow_dom (k + 1) v hv⟩ - (Q ^ (k + 1)) (numberOp ⟨v, hv⟩) =
        (((k + 1 : ℕ) : ℂ) * (-(m : ℂ))) • (Q ^ k) ((leftShift ^ m) v) := by
    intro k
    induction k with
    | zero => intro v hv; simpa [pow_one] using hQ_comm v hv
    | succ k ih =>
      intro v hv
      have h1step : (Q ^ (k + 1 + 1)) v = Q ((Q ^ (k + 1)) v) := by
        rw [pow_succ', mul_apply_eq_comp]
      have h1stepN : (Q ^ (k + 1 + 1)) (numberOp ⟨v, hv⟩) =
          Q ((Q ^ (k + 1)) (numberOp ⟨v, hv⟩)) := by
        rw [pow_succ', mul_apply_eq_comp]
      have hsub : (⟨(Q ^ (k + 1 + 1)) v, hQpow_dom (k + 1 + 1) v hv⟩ : numberOp.domain) =
          ⟨Q ((Q ^ (k + 1)) v), hQ_dom _ (hQpow_dom (k + 1) v hv)⟩ := Subtype.ext h1step
      rw [hsub, h1stepN]
      have h1 := hQ_comm ((Q ^ (k + 1)) v) (hQpow_dom (k + 1) v hv)
      have h2 := congrArg Q (ih v hv)
      rw [map_sub, map_smul] at h2
      have hQLpow : ∀ (j : ℕ) (x : ell2),
          (leftShift ^ m) ((Q ^ j) x) = (Q ^ j) ((leftShift ^ m) x) := by
        intro j; induction j with
        | zero => intro x; simp
        | succ j ihj =>
          intro x; rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← hQL_comm, ihj]
      rw [hQLpow] at h1
      have hQstep : Q ((Q ^ k) ((leftShift ^ m) v)) = (Q ^ (k + 1)) ((leftShift ^ m) v) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hQstep] at h2
      calc numberOp ⟨Q ((Q ^ (k + 1)) v), hQ_dom _ (hQpow_dom (k + 1) v hv)⟩ -
            Q ((Q ^ (k + 1)) (numberOp ⟨v, hv⟩))
          = (numberOp ⟨Q ((Q ^ (k + 1)) v), hQ_dom _ (hQpow_dom (k + 1) v hv)⟩ -
              Q (numberOp ⟨(Q ^ (k + 1)) v, hQpow_dom (k + 1) v hv⟩)) +
            (Q (numberOp ⟨(Q ^ (k + 1)) v, hQpow_dom (k + 1) v hv⟩) -
              Q ((Q ^ (k + 1)) (numberOp ⟨v, hv⟩))) := (sub_add_sub_cancel _ _ _).symm
        _ = (-(m : ℂ)) • (Q ^ (k + 1)) ((leftShift ^ m) v) +
            (((k + 1 : ℕ) : ℂ) * (-(m : ℂ))) • (Q ^ (k + 1)) ((leftShift ^ m) v) := by rw [h1, h2]
        _ = (((k + 1 + 1 : ℕ) : ℂ) * (-(m : ℂ))) • (Q ^ (k + 1)) ((leftShift ^ m) v) := by
            rw [← add_smul]; congr 1; push_cast; ring
  have hBpow_dom : ∀ (k : ℕ) (x : ell2), x ∈ ((oneSubOp Bpmap).pow k).domain := by
    intro k
    induction k with
    | zero =>
      intro x; rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
    | succ k ih =>
      intro x; rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      exact ⟨by simp [Bpmap], ih _⟩
  have hBpow_eq : ∀ (k : ℕ) (x : ell2), (oneSubOp Bpmap).pow k ⟨x, hBpow_dom k x⟩ = (Q ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x; rw [LinearPMap.pow_succ_apply, ih]
      change (Q ^ k) (Q x) = (Q ^ (k + 1)) x; rw [pow_succ, mul_apply_eq_comp]
  have hle_ker : D ≤ LinearMap.ker (Polynomial.aeval leftShift r).toLinearMap := by
    intro φ hφ
    rw [LinearMap.mem_ker]
    obtain ⟨_, hDle, hDccr⟩ := hD
    have hcomm := hDle hφ
    have hccr := hDccr ⟨φ, hφ⟩
    have h1 := mem_opComm_domain_iff.mp hcomm
    have hvLog : φ ∈ (opLog Bpmap).domain := h1.1.1
    have hvN : φ ∈ numberOp.domain := h1.2.1
    have hwLog : numberOp ⟨φ, hvN⟩ ∈ (opLog Bpmap).domain := h1.2.2
    obtain ⟨_, Lv, hLv⟩ := hvLog
    obtain ⟨_, MNv, hMNv⟩ := hwLog
    have hLv_eq : opLog Bpmap ⟨φ, ⟨_, Lv, hLv⟩⟩ = Lv := hLv.limUnder_eq
    have hMNv_eq : opLog Bpmap ⟨numberOp ⟨φ, hvN⟩, ⟨_, MNv, hMNv⟩⟩ = MNv := hMNv.limUnder_eq
    have hLv_dom : Lv ∈ numberOp.domain := by
      have hcmem : c • Lv ∈ numberOp.domain := by
        have := h1.1.2; change c • opLog Bpmap ⟨φ, h1.1.1⟩ ∈ numberOp.domain at this
        rwa [hLv_eq] at this
      have := numberOp.domain.smul_mem c⁻¹ hcmem
      rwa [inv_smul_smul₀ hc] at this
    have hN_diff : numberOp ⟨Lv, hLv_dom⟩ - MNv = c' • φ := by
      rw [opComm_apply (A := numberOp) (B := c • opLog Bpmap)
        h1.1.1 h1.1.2 h1.2.1 h1.2.2] at hccr
      have hsub1 : (⟨(c • opLog Bpmap) ⟨φ, h1.1.1⟩, h1.1.2⟩ : numberOp.domain) =
          c • ⟨Lv, hLv_dom⟩ :=
        Subtype.ext (by change c • opLog Bpmap ⟨φ, h1.1.1⟩ = c • Lv; rw [hLv_eq])
      rw [hsub1, numberOp.map_smul] at hccr
      change c • numberOp ⟨Lv, hLv_dom⟩ - c • opLog Bpmap ⟨numberOp ⟨φ, hvN⟩, h1.2.2⟩ =
        (-Complex.I) • φ at hccr
      rw [hMNv_eq, ← smul_sub] at hccr
      have := congrArg (c⁻¹ • ·) hccr
      rw [inv_smul_smul₀ hc, smul_smul] at this
      convert this using 2; simp [c', div_eq_inv_mul]
    let S : ℕ → ell2 → ell2 := fun K x ↦
      ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (Q ^ (k + 1)) x
    let R : ℕ → ell2 := fun K ↦
      (m : ℂ) • ∑ k ∈ Finset.range K, (Q ^ k) ((leftShift ^ m) φ)
    have hS_dom : ∀ K : ℕ, S K φ ∈ numberOp.domain := fun K ↦
      numberOp.domain.sum_mem fun k _ ↦ numberOp.domain.smul_mem _ (hQpow_dom (k + 1) φ hvN)
    have hR_eq : ∀ K : ℕ, numberOp ⟨S K φ, hS_dom K⟩ - S K (numberOp ⟨φ, hvN⟩) = R K := fun K ↦ by
      have hsub : (⟨S K φ, hS_dom K⟩ : numberOp.domain) =
          ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) •
            ⟨(Q ^ (k + 1)) φ, hQpow_dom (k + 1) φ hvN⟩ := by apply Subtype.ext; simp [S]
      rw [hsub, show numberOp (∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) •
            ⟨(Q ^ (k + 1)) φ, hQpow_dom (k + 1) φ hvN⟩) =
          ∑ k ∈ Finset.range K, numberOp ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
            ⟨(Q ^ (k + 1)) φ, hQpow_dom (k + 1) φ hvN⟩) from map_sum numberOp.toFun _ _]
      dsimp only [S, R]
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [numberOp.map_smul, ← smul_sub, hQpow_comm k φ hvN, smul_smul]
      congr 1
      have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hk1]
    have hSv_t : Tendsto (fun K ↦ S K φ) atTop (𝓝 Lv) := by
      refine hLv.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨φ, _⟩ =
        (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (Q ^ (k + 1)) φ
      rw [hBpow_eq]
    have hSNv_t : Tendsto (fun K ↦ S K (numberOp ⟨φ, hvN⟩)) atTop (𝓝 MNv) := by
      refine hMNv.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨numberOp ⟨φ, hvN⟩, _⟩ =
        (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (Q ^ (k + 1)) (numberOp ⟨φ, hvN⟩)
      rw [hBpow_eq]
    -- Coordinatewise convergence `R K n → c' * φ n` for every `n : ℕ`
    have hR_coord : ∀ n : ℕ, Tendsto (fun K : ℕ ↦ R K n) atTop (𝓝 (c' * φ n)) := fun n ↦ by
      have hcont : Continuous (fun x : ell2 ↦ x n) :=
        (continuous_const.inner continuous_id).congr (fun x ↦ inner_xi_apply n x)
      have ht1 := ((hcont.tendsto Lv).comp hSv_t).const_mul (n : ℂ)
      have ht2 := (hcont.tendsto MNv).comp hSNv_t
      have hsub := ht1.sub ht2
      have hlim : (n : ℂ) * Lv n - MNv n = c' * φ n := by
        have := congrArg (fun x : ell2 ↦ x n) hN_diff
        rw [lp.coeFn_sub, Pi.sub_apply, numberOp_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul] at this
        exact this
      rw [hlim] at hsub
      refine hsub.congr fun K ↦ ?_
      have h1 := congrArg (fun x : ell2 ↦ x n) (hR_eq K)
      rw [lp.coeFn_sub, Pi.sub_apply, numberOp_apply] at h1
      exact h1
    -- For every `n`, `(Q^K (L^m φ)) n → 0`
    have hQtail_coord : ∀ n : ℕ,
        Tendsto (fun K : ℕ ↦ (m : ℂ) * (Q ^ K) ((leftShift ^ m) φ) n) atTop (𝓝 0) := fun n ↦ by
      have hdiff := ((hR_coord n).comp (tendsto_add_atTop_nat 1)).sub (hR_coord n)
      rw [sub_self] at hdiff
      refine hdiff.congr fun K ↦ ?_
      change R (K + 1) n - R K n = (m : ℂ) * (Q ^ K) ((leftShift ^ m) φ) n
      have hstep : R (K + 1) - R K = (m : ℂ) • (Q ^ K) ((leftShift ^ m) φ) := by
        dsimp only [R]; rw [Finset.sum_range_succ, smul_add, add_sub_cancel_left]
      have := congrArg (fun x : ell2 ↦ x n) hstep
      simpa only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using this
    -- Apply `B = 1 - Q` to `R K`: algebraically `B (R K) = m • (L^m φ - Q^K (L^m φ))`
    have hBR_eq : ∀ K : ℕ,
        B (R K) = (m : ℂ) • ((leftShift ^ m) φ - (Q ^ K) ((leftShift ^ m) φ)) := by
      intro K
      have hBQ : B = ContinuousLinearMap.id ℂ ell2 - Q := by
        ext x n; simp [Q]
      rw [hBQ]
      dsimp only [R]
      rw [map_smul, sub_apply, ContinuousLinearMap.id_apply, map_sum,
        ← Finset.sum_sub_distrib]
      congr 1
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : Q ((Q ^ K) ((leftShift ^ m) φ)) = (Q ^ (K + 1)) ((leftShift ^ m) φ) := by
          rw [pow_succ', mul_apply_eq_comp]
        rw [hstep]; abel
    -- Pass to the limit at coordinate `n`: LHS `→ c' * B φ n`, RHS `→ m * (L^m φ) n`
    have hcoord_eq : ∀ n : ℕ, c' * B φ n = (m : ℂ) * (leftShift ^ m) φ n := fun n ↦ by
      have hB_coord : ∀ x : ell2, B x n = ω * x n - x (n + m) := fun x ↦ by
        change (ω • x - (leftShift ^ m) x) n = _
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          leftShift_pow_apply]
      have htL : Tendsto (fun K : ℕ ↦ B (R K) n) atTop (𝓝 (c' * B φ n)) := by
        simp_rw [hB_coord]
        have ht := ((hR_coord n).const_mul ω).sub (hR_coord (n + m))
        convert ht using 2; ring
      have htR : Tendsto (fun K : ℕ ↦ B (R K) n) atTop (𝓝 ((m : ℂ) * (leftShift ^ m) φ n)) := by
        have hrew : ∀ K : ℕ, B (R K) n =
            (m : ℂ) * (leftShift ^ m) φ n - (m : ℂ) * (Q ^ K) ((leftShift ^ m) φ) n := fun K ↦ by
          rw [hBR_eq K, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sub, Pi.sub_apply,
            mul_sub]
        simp_rw [hrew]
        simpa only [sub_zero] using tendsto_const_nhds.sub (hQtail_coord n)
      exact tendsto_nhds_unique htL htR
    -- Rewrite `c' * (ω φ - L^m φ) = m * L^m φ` as `r(L) φ = 0`
    have haeval : Polynomial.aeval leftShift r =
        (c' * ω) • ContinuousLinearMap.id ℂ ell2 - ((m : ℂ) + c') • leftShift ^ m := by
      dsimp only [r]
      rw [map_sub, map_mul (Polynomial.aeval leftShift), Polynomial.aeval_C, Polynomial.aeval_C,
        map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ContinuousLinearMap.one_def]
    change (Polynomial.aeval leftShift r) φ = 0
    rw [haeval]
    ext n
    rw [sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply]
    have hcn := hcoord_eq n
    have hBφ : B φ n = ω * φ n - (leftShift ^ m) φ n := by
      change (ω • φ - (leftShift ^ m) φ) n = _
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [hBφ] at hcn
    linear_combination hcn
  obtain ⟨hfinK, hrankK⟩ := finite_ker_poly_leftShift hr_ne
  have hinj : Function.Injective (Submodule.inclusion hle_ker) :=
    Submodule.inclusion_injective hle_ker
  have hfin : Module.Finite ℂ D := Module.Finite.of_injective (Submodule.inclusion hle_ker) hinj
  refine ⟨hfin, le_trans (LinearMap.finrank_le_finrank_of_injective hinj) (le_trans hrankK hr_deg)⟩

end RegimePuncturedDisk

end Papers.arxiv_2404_12286

end
