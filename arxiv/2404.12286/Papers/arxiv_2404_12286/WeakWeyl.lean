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

public import Papers.arxiv_2404_12286.AngleTimeOperator

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Weak Weyl Relations, Time Evolutions, and Periodicity (Section 7)

Formalization of Section 7 (*Weak Weyl relations for `N`*) of Fumio Hiroshima and
Noriaki Teranishi, *Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v1`),
together with the shared definitions `opT` (`T_{ω, m}`) and `leftShiftEigenvector` used in
Section 6.

## Main declarations

- `leftShiftEigenvector`: geometric eigenvector `(α^n)_{n ≥ 0} ∈ ℓ²(ℕ)` of `L` for `‖α‖ < 1`.
- `opT`: family `T_{ω, m} = (i / m) log(ω 1 - L^m)` (Section 6 / Section 7).
- `timeEvol`: Heisenberg time evolution `A(t) = e^{i t N} A e^{-i t N}`.
- `pvmUnitaryGroup_numberOp_eq_expItN`: identification of the Stone unitary group of `N` with
  `expItN`.
- `not_exists_strong_time_operator_numberOp`: nonexistence of any strong time operator for `N`
  (Section 7, lines 2201–2202).
- `timeEvol_opT`, `timeEvol_opT_periodic`: **Theorem 7.2**
  (`T_{ω, m}(t) = (i/m) log(ω - e^{-itm} L^m)` and `2π/m`-periodicity).
- `timeEvol_opLA0_periodic`, `timeEvol_opLA1_periodic`: **Example 7.3** (`π`-periodicity of the
  angle-operator evolutions).
- `opLog_neg_exp_leftShift_pow_ne`: **Corollary 7.4** (failure of log additivity
  `log(-e^{-itm} L^m) ≠ log(e^{-itm}) + log(-L^m)` when `arg(e^{-itm}) ≠ 0`, proved rigorously
  via domain separation on geometric eigenvectors of `L`).

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v1`):
Section 7 (lines 2160–2277) and the `T_{ω, m}` definition in Section 6 (line 1969).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Geometric Eigenvectors of `L` and Operator Family `T_{ω, m}` -/

section LeftShiftEigenvectors

/-- Geometric eigenvector `v(α) = (α^n)_{n ≥ 0} ∈ ℓ²(ℕ)` of the left shift `L` for `‖α‖ < 1`. -/
@[expose]
def leftShiftEigenvector (α : ℂ) (hα : ‖α‖ < 1) : ell2 :=
  mkEll2 (fun n : ℕ ↦ α ^ n) (by
    have hsq : ‖α‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg α]
    have hgeom := summable_geometric_of_lt_one (sq_nonneg ‖α‖) hsq
    refine hgeom.congr fun n ↦ ?_
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul])

@[simp]
theorem leftShiftEigenvector_apply (α : ℂ) (hα : ‖α‖ < 1) (n : ℕ) :
    leftShiftEigenvector α hα n = α ^ n :=
  rfl

theorem leftShiftEigenvector_ne_zero (α : ℂ) (hα : ‖α‖ < 1) :
    leftShiftEigenvector α hα ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : ell2 ↦ f 0) h
  simp at h0

theorem leftShift_leftShiftEigenvector (α : ℂ) (hα : ‖α‖ < 1) :
    leftShift (leftShiftEigenvector α hα) = α • leftShiftEigenvector α hα := by
  ext n
  rw [leftShift_apply, leftShiftEigenvector_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    leftShiftEigenvector_apply, pow_succ']

theorem leftShift_pow_leftShiftEigenvector (α : ℂ) (hα : ‖α‖ < 1) (m : ℕ) :
    (leftShift ^ m) (leftShiftEigenvector α hα) = (α ^ m) • leftShiftEigenvector α hα := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, leftShift_leftShiftEigenvector, map_smul, ih,
      smul_smul, pow_succ, mul_comm]

theorem leftShiftEigenvector_mem_numberOp_domain (α : ℂ) (hα : ‖α‖ < 1) :
    leftShiftEigenvector α hα ∈ numberOp.domain := by
  rw [mem_numberOp_domain_iff]
  have hsq : ‖α‖ ^ 2 < 1 := by nlinarith [norm_nonneg α]
  have hsum := summable_pow_mul_geometric_of_norm_lt_one 2 (r := ‖α‖ ^ 2) (by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq)
  refine hsum.congr fun n ↦ ?_
  rw [leftShiftEigenvector_apply, norm_pow, ← pow_mul, mul_comm 2 n, pow_mul]

/-- Spectral membership criterion for `opLog B` on an eigenvector `B v = λ • v` with `v ≠ 0`:
`v ∈ D(opLog B)` holds whenever `‖1 - λ‖ < 1`, and fails whenever `1 < ‖1 - λ‖`. -/
theorem mem_opLog_domain_of_eigenvector {B : ell2 →L[ℂ] ell2} {v : ell2} {lam : ℂ}
    (hBv : B v = lam • v) (hlam : ‖1 - lam‖ < 1) :
    v ∈ (opLog (B.toLinearMap.toPMap ⊤)).domain := by
  let Bpmap : ell2 →ₗ.[ℂ] ell2 := B.toLinearMap.toPMap ⊤
  have hpow_dom : ∀ k : ℕ, v ∈ ((oneSubOp Bpmap).pow k).domain := by
    intro k
    induction k with
    | zero => rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
    | succ k ih =>
      rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      refine ⟨by simp [Bpmap], ?_⟩
      change v - B v ∈ ((oneSubOp Bpmap).pow k).domain
      rw [hBv, show v - lam • v = (1 - lam) • v by rw [sub_smul, one_smul]]
      exact ((oneSubOp Bpmap).pow k).domain.smul_mem _ ih
  have hpow_eq : ∀ k : ℕ,
      (oneSubOp Bpmap).pow k ⟨v, hpow_dom k⟩ = ((1 - lam) ^ k) • v := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ k ih =>
      rw [LinearPMap.pow_succ_apply]
      have h1 : oneSubOp Bpmap ⟨v, LinearPMap.domainPow_succ_le_domain _ k (hpow_dom (k + 1))⟩ =
          (1 - lam) • v := by
        change v - B v = (1 - lam) • v
        rw [hBv, sub_smul, one_smul]
      have hsub : (⟨oneSubOp Bpmap ⟨v, LinearPMap.domainPow_succ_le_domain _ k (hpow_dom (k + 1))⟩,
          LinearPMap.apply_mem_domainPow (hpow_dom (k + 1))⟩ :
          ((oneSubOp Bpmap).pow k).domain) = (1 - lam) • ⟨v, hpow_dom k⟩ := Subtype.ext h1
      rw [hsub, ((oneSubOp Bpmap).pow k).map_smul, ih, smul_smul, pow_succ']
  have hsumm : Summable (fun k : ℕ ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) * (1 - lam) ^ (k + 1)) := by
    refine Summable.of_norm ?_
    have hgeom := (summable_geometric_of_lt_one (norm_nonneg (1 - lam)) hlam).mul_left ‖1 - lam‖
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_neg, norm_inv, Complex.norm_natCast, norm_pow, pow_succ']
    have hinv : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    calc (((k + 1 : ℕ) : ℝ))⁻¹ * (‖1 - lam‖ * ‖1 - lam‖ ^ k)
        ≤ 1 * (‖1 - lam‖ * ‖1 - lam‖ ^ k) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = ‖1 - lam‖ * ‖1 - lam‖ ^ k := one_mul _
  refine ⟨fun k ↦ hpow_dom (k + 1),
    (∑' k : ℕ, (-(((k + 1 : ℕ) : ℂ)⁻¹)) * (1 - lam) ^ (k + 1)) • v, ?_⟩
  have ht := hsumm.hasSum.tendsto_sum_nat.smul_const v
  refine ht.congr fun K ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ((-(((k + 1 : ℕ) : ℂ)⁻¹)) * (1 - lam) ^ (k + 1)) • v =
    (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨v, hpow_dom (k + 1)⟩
  rw [hpow_eq (k + 1), smul_smul]

theorem not_mem_opLog_domain_of_eigenvector {B : ell2 →L[ℂ] ell2} {v : ell2} {lam : ℂ}
    (hv : v ≠ 0) (hBv : B v = lam • v) (hlam : 1 < ‖1 - lam‖) :
    v ∉ (opLog (B.toLinearMap.toPMap ⊤)).domain := by
  let Bpmap : ell2 →ₗ.[ℂ] ell2 := B.toLinearMap.toPMap ⊤
  rintro ⟨hdom, L, hL⟩
  have hpow_eq : ∀ k : ℕ,
      (oneSubOp Bpmap).pow k ⟨v, by
        cases k with
        | zero => rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
        | succ m => exact hdom m⟩ = ((1 - lam) ^ k) • v := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ k ih =>
      rw [LinearPMap.pow_succ_apply]
      have h1 : oneSubOp Bpmap ⟨v, LinearPMap.domainPow_succ_le_domain _ k (hdom k)⟩ =
          (1 - lam) • v := by
        change v - B v = (1 - lam) • v
        rw [hBv, sub_smul, one_smul]
      have hdomk : v ∈ ((oneSubOp Bpmap).pow k).domain := by
        cases k with
        | zero => rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
        | succ m => exact hdom m
      have hsub : (⟨oneSubOp Bpmap ⟨v, LinearPMap.domainPow_succ_le_domain _ k (hdom k)⟩,
          LinearPMap.apply_mem_domainPow (hdom k)⟩ :
          ((oneSubOp Bpmap).pow k).domain) = (1 - lam) • ⟨v, hdomk⟩ := Subtype.ext h1
      rw [hsub, ((oneSubOp Bpmap).pow k).map_smul, ih, smul_smul, pow_succ']
  have hterm_zero : Tendsto (fun k : ℕ ↦
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)) ⟨v, hdom k⟩) atTop (𝓝 0) := by
    have hshift : Tendsto (fun K : ℕ ↦
        (∑ k ∈ Finset.range (K + 1),
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)) ⟨v, hdom k⟩) -
        (∑ k ∈ Finset.range K,
          ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)) ⟨v, hdom k⟩))
        atTop (𝓝 (L - L)) :=
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hshift
    exact hshift.congr fun K ↦ by simp [Finset.sum_range_succ]
  have hnorm_zero : Tendsto (fun k : ℕ ↦
      ‖((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)) ⟨v, hdom k⟩‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hterm_zero.norm
  have hnorm_eq : ∀ k : ℕ,
      ‖((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1)) ⟨v, hdom k⟩‖ =
        (((k + 1 : ℕ) : ℝ)⁻¹ * ‖1 - lam‖ ^ (k + 1)) * ‖v‖ := fun k ↦ by
    change ‖(-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨v, hdom k⟩‖ = _
    rw [hpow_eq (k + 1), smul_smul, norm_smul, norm_mul, norm_neg, norm_inv,
      Complex.norm_natCast, norm_pow]
  simp_rw [hnorm_eq] at hnorm_zero
  have hdiv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ‖1 - lam‖ ^ (k + 1)) atTop (𝓝 0) := by
    have hvpos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have := hnorm_zero.div_const ‖v‖
    simpa [hvpos] using this
  -- Since `‖1 - lam‖ = 1 + δ` with `δ > 0`, `(1 + δ)^{k+1} / (k+1) ≥ δ^2 (k+1) / 2 → ∞`
  set δ : ℝ := ‖1 - lam‖ - 1
  have hδ : 0 < δ := sub_pos.mpr hlam
  have hge : ∀ k : ℕ, 1 ≤ k →
      (δ ^ 2 / 2) * (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ‖1 - lam‖ ^ (k + 1) := by
    intro k hk
    have hbin : 1 + ((k + 1 : ℕ) : ℝ) * δ +
        ((Nat.choose (k + 1) 2 : ℕ) : ℝ) * δ ^ 2 ≤ (1 + δ) ^ (k + 1) := by
      have hexp := add_pow δ 1 (k + 1)
      rw [add_comm] at hexp
      rw [hexp]
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (k + 2) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; omega
      have hle : ∑ i ∈ ({0, 1, 2} : Finset ℕ),
          δ ^ i * (1 : ℝ) ^ (k + 1 - i) * (Nat.choose (k + 1) i : ℝ) ≤
          ∑ i ∈ Finset.range (k + 2),
          δ ^ i * (1 : ℝ) ^ (k + 1 - i) * (Nat.choose (k + 1) i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
      have hsum3 : ∑ i ∈ ({0, 1, 2} : Finset ℕ),
          δ ^ i * (1 : ℝ) ^ (k + 1 - i) * (Nat.choose (k + 1) i : ℝ) =
          1 + ((k + 1 : ℕ) : ℝ) * δ + ((Nat.choose (k + 1) 2 : ℕ) : ℝ) * δ ^ 2 := by
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
          Nat.choose_one_right]
        ring
      linarith
    have hch : ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 = ((Nat.choose (k + 1) 2 : ℕ) : ℝ) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have heven : 2 ∣ (k + 1) * k := Nat.even_mul_pred_self (k + 1) |>.two_dvd
      have hnat : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' heven
      have hreal : (2 : ℝ) * (((k + 1) * k / 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
        exact_mod_cast hnat
      linarith
    have h1d : 1 + δ = ‖1 - lam‖ := by ring
    rw [h1d] at hbin
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← div_eq_inv_mul, le_div_iff₀ hk1_pos]
    have h1 : (δ ^ 2 / 2) * (k : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((Nat.choose (k + 1) 2 : ℕ) : ℝ) * δ ^ 2 := by
      rw [← hch]; ring
    nlinarith
  have hlt1 : ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ)⁻¹ * ‖1 - lam‖ ^ (k + 1) < 1 :=
    hdiv.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hlt1
  obtain ⟨N0, hN0⟩ := hlt1
  let K : ℕ := max N0 (max 1 (Nat.ceil (2 / δ ^ 2) + 1))
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK2 : (2 / δ ^ 2) < (K : ℝ) := by
    have hceil : 2 / δ ^ 2 ≤ (Nat.ceil (2 / δ ^ 2) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / δ ^ 2) + 1 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have hleR : (Nat.ceil (2 / δ ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hle
    linarith
  have hgeK := hge K hK1
  have hltK := hN0 K (le_max_left _ _)
  have hgt1 : (1 : ℝ) < (δ ^ 2 / 2) * (K : ℝ) := by
    have hpos : 0 < δ ^ 2 / 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hK2 hpos
    have hcancel : (δ ^ 2 / 2) * (2 / δ ^ 2) = 1 := by field_simp [hδ.ne']
    rwa [hcancel] at hmul
  linarith

/-- Family of operators `T_{ω, m} = (i / m) log(ω 1 - L^m)` (Section 6 / Section 7). -/
@[expose]
def opT (ω : ℂ) (m : ℕ) : ell2 →ₗ.[ℂ] ell2 :=
  (Complex.I / (m : ℂ)) •
    opLog ((ω • ContinuousLinearMap.id ℂ ell2 - leftShift ^ m).toLinearMap.toPMap ⊤)

/-- Heisenberg time evolution `A(t) = e^{i t N} A e^{-i t N}` on `ℓ²(ℕ)` (Section 7). -/
@[expose]
def timeEvol (A : ell2 →ₗ.[ℂ] ell2) (t : ℝ) : ell2 →ₗ.[ℂ] ell2 :=
  LinearPMap.unitaryConj (expItN t) A

end LeftShiftEigenvectors

/-! ### 2. Stone Unitary Group of `N` and Nonexistence of a Strong Time Operator -/

section WeakWeylNonexistence

/-- Identification of the Stone unitary group `pvmUnitaryGroup (N.realSpectralPVM _)` with
`expItN`: `(pvmUnitaryGroup (numberOp.realSpectralPVM _) t) φ = expItN t φ`. -/
theorem pvmUnitaryGroup_numberOp_eq_expItN (t : ℝ) (φ : ell2) :
    TauCeti.ProjValMeasure.pvmUnitaryGroup
      (numberOp.realSpectralPVM isSelfAdjoint_numberOp) t φ = expItN t φ := by
  let e : HilbertBasis ℕ ℂ ell2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ell2)
  have he_eq : ∀ n : ℕ, e n = xi n := fun n ↦ by
    simpa [e, xi_def] using e.repr_self n
  have he_eig : ∀ n : ℕ, ∃ h : e n ∈ numberOp.domain, numberOp ⟨e n, h⟩ = ((n : ℝ) : ℂ) • e n := by
    intro n
    have hdom : e n ∈ numberOp.domain := by
      rw [he_eq]; exact xi_mem_numberOp_domain n
    refine ⟨hdom, ?_⟩
    rw [show (⟨e n, hdom⟩ : numberOp.domain) = ⟨xi n, xi_mem_numberOp_domain n⟩ from
      Subtype.ext (he_eq n), numberOp_xi, he_eq, Complex.ofReal_natCast]
  have hpvm := LinearPMap.realSpectralPVM_eq_eigenbasisPVM isSelfAdjoint_numberOp e he_eig
  set U := TauCeti.ProjValMeasure.pvmUnitaryGroup (numberOp.realSpectralPVM isSelfAdjoint_numberOp)
  have hU_unit : U.IsUnitary := TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _
  have hU_basis : ∀ (s : ℝ) (n : ℕ), U s (e n) =
      Complex.exp (Complex.I * (s : ℂ) * (n : ℂ)) • e n := by
    intro s n
    change TauCeti.ProjValMeasure.pvmUnitaryGroup
        (numberOp.realSpectralPVM isSelfAdjoint_numberOp) s (e n) = _
    rw [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, hpvm,
      TauCeti.ProjValMeasure.integral_eigenbasisPVM_basis,
      TauCeti.ProjValMeasure.expISymbol_apply, Complex.ofReal_natCast]
  have hcoord : ∀ (ψ : ell2) (n : ℕ), ⟪e n, ψ⟫_ℂ = ψ n := fun ψ n ↦ by
    rw [he_eq, inner_xi_apply]
  ext n
  rw [← hcoord (U t φ) n, expItN_apply, ← hcoord φ n]
  have h1 : ⟪e n, U t φ⟫_ℂ = ⟪U (-t) (e n), U (-t) (U t φ)⟫_ℂ :=
    (hU_unit.inner_map_map (-t) (e n) (U t φ)).symm
  have hcancel : U (-t) (U t φ) = φ := by
    have hadd := congrArg (fun T ↦ T φ) (U.map_add (-t) t)
    simpa only [neg_add_cancel, U.map_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using hadd.symm
  rw [h1, hcancel, hU_basis (-t) n, inner_smul_left]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I]

theorem expItN_two_pi (φ : ell2) : expItN (2 * Real.pi) φ = φ := by
  ext n
  rw [expItN_apply]
  have h : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (n : ℂ)) = 1 := by
    have heq : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (n : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  rw [h, one_mul]

/-- **Section 7 (lines 2201–2202)**: The number operator `N` admits no strong time operator
(no symmetric operator `A` obeying the weak Weyl relation with `N`). -/
theorem not_exists_strong_time_operator_numberOp :
    ¬ ∃ A : ell2 →ₗ.[ℂ] ell2, ObeysWeakWeylRelation numberOp A := by
  rintro ⟨A, _, ⟨hdense, _⟩, hweyl⟩
  have hne : A.domain ≠ ⊥ := by
    intro hbot
    have h0_in : (0 : ell2) ∈ (A.domain : Set ell2) := A.domain.zero_mem
    have hcl : closure (A.domain : Set ell2) = {0} := by
      rw [hbot]; simp
    have hxi : xi 0 ∈ closure (A.domain : Set ell2) := hdense (xi 0)
    rw [hcl, Set.mem_singleton_iff] at hxi
    have h1 := congrArg (fun f : ell2 ↦ f 0) hxi
    simp [xi_apply] at h1
  obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hdom, heq⟩ := hweyl (2 * Real.pi)
  have hrel := heq ⟨φ, hφ_mem⟩
  have hUeq : ∀ ψ : ell2,
      TauCeti.ProjValMeasure.pvmUnitaryGroup
        (numberOp.realSpectralPVM isSelfAdjoint_numberOp) (-(2 * Real.pi)) ψ = ψ := fun ψ ↦ by
    rw [pvmUnitaryGroup_numberOp_eq_expItN, ← expItN_symm_eq]
    have h1 := congrArg (expItN (2 * Real.pi)).symm (expItN_two_pi ψ)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h1.symm
  have hsub : (⟨TauCeti.ProjValMeasure.pvmUnitaryGroup
      (numberOp.realSpectralPVM isSelfAdjoint_numberOp) (-(2 * Real.pi)) φ, hdom ⟨φ, hφ_mem⟩⟩ :
      A.domain) = ⟨φ, hφ_mem⟩ := Subtype.ext (hUeq φ)
  rw [hsub, hUeq] at hrel
  have hzero : ((2 * Real.pi : ℝ) : ℂ) • φ = 0 := by
    have h := congrArg (· - A ⟨φ, hφ_mem⟩) hrel
    simpa only [sub_self, add_sub_cancel_left] using h.symm
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  exact hφ_ne ((smul_eq_zero.mp hzero).resolve_left hpi_ne)

end WeakWeylNonexistence

/-! ### 3. Theorem 7.2, Example 7.3, and Corollary 7.4 -/

section TimeEvolution

private lemma linearPMap_congr_fun {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A B : H₁ →ₗ.[ℂ] H₂} (h : A = B) {x : A.domain} {y : B.domain} (hxy : x.1 = y.1) :
    A x = B y := by
  subst h
  exact congrArg A (Subtype.ext hxy)

private lemma unitaryConj_oneSubOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →ₗ.[ℂ] H₁) :
    LinearPMap.unitaryConj U (oneSubOp A) = oneSubOp (LinearPMap.unitaryConj U A) := by
  apply LinearPMap.ext
  · ext φ
    simp [LinearPMap.mem_unitaryConj_domain_iff]
  · intro x hx hy
    rw [LinearPMap.unitaryConj_apply]
    have hxA : U.symm x ∈ A.domain := by
      simpa [LinearPMap.mem_unitaryConj_domain_iff] using hx
    have hyA : x ∈ (LinearPMap.unitaryConj U A).domain := by simpa using hy
    change U (U.symm x - A ⟨U.symm x, hxA⟩) = x - LinearPMap.unitaryConj U A ⟨x, hyA⟩
    rw [map_sub, U.apply_symm_apply, LinearPMap.unitaryConj_apply]

private lemma unitaryConj_pow {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →ₗ.[ℂ] H₁) (k : ℕ) :
    LinearPMap.unitaryConj U (A.pow k) = (LinearPMap.unitaryConj U A).pow k := by
  induction k with
  | zero =>
    apply LinearPMap.ext
    · ext φ
      simp [LinearPMap.mem_unitaryConj_domain_iff]
    · intro x hx hy
      rw [LinearPMap.unitaryConj_apply]
      change U (U.symm x) = x
      exact U.apply_symm_apply x
  | succ k ih =>
    apply LinearPMap.ext
    · ext φ
      rw [LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.pow_domain,
        LinearPMap.mem_domainPow_succ, LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : φ ∈ (LinearPMap.unitaryConj U A).domain :=
          LinearPMap.mem_unitaryConj_domain_iff.mpr h1
        refine ⟨h1', ?_⟩
        have hdom_eq : ((LinearPMap.unitaryConj U A).pow k).domain =
            (LinearPMap.unitaryConj U (A.pow k)).domain := congrArg LinearPMap.domain ih.symm
        rw [← LinearPMap.pow_domain, hdom_eq, LinearPMap.mem_unitaryConj_domain_iff]
        change U.symm (LinearPMap.unitaryConj U A ⟨φ, h1'⟩) ∈ (A.pow k).domain
        rw [LinearPMap.unitaryConj_apply, U.symm_apply_apply]
        exact h2
      · rintro ⟨h1, h2⟩
        have h1' : U.symm φ ∈ A.domain := LinearPMap.mem_unitaryConj_domain_iff.mp h1
        refine ⟨h1', ?_⟩
        have hdom_eq : ((LinearPMap.unitaryConj U A).pow k).domain =
            (LinearPMap.unitaryConj U (A.pow k)).domain := congrArg LinearPMap.domain ih.symm
        rw [← LinearPMap.pow_domain, hdom_eq, LinearPMap.mem_unitaryConj_domain_iff] at h2
        change U.symm (LinearPMap.unitaryConj U A ⟨φ, h1⟩) ∈ (A.pow k).domain at h2
        rw [LinearPMap.unitaryConj_apply, U.symm_apply_apply] at h2
        exact h2
    · intro x hx hy
      rw [LinearPMap.unitaryConj_apply, LinearPMap.pow_succ_apply, LinearPMap.pow_succ_apply]
      have hx' : U.symm x ∈ (A.pow (k + 1)).domain := LinearPMap.mem_unitaryConj_domain_iff.mp hx
      have h1d : U.symm x ∈ A.domain := LinearPMap.domainPow_succ_le_domain A k hx'
      have h2d : x ∈ (LinearPMap.unitaryConj U A).domain :=
        LinearPMap.domainPow_succ_le_domain (LinearPMap.unitaryConj U A) k hy
      have hval : LinearPMap.unitaryConj U A ⟨x, h2d⟩ = U (A ⟨U.symm x, h1d⟩) :=
        LinearPMap.unitaryConj_apply U A ⟨x, h2d⟩
      have hmemL : U (A ⟨U.symm x, h1d⟩) ∈ (LinearPMap.unitaryConj U (A.pow k)).domain := by
        rw [LinearPMap.mem_unitaryConj_domain_iff, U.symm_apply_apply]
        exact LinearPMap.apply_mem_domainPow hx'
      have hlhs : U (A.pow k ⟨A ⟨U.symm x, h1d⟩, LinearPMap.apply_mem_domainPow hx'⟩) =
          LinearPMap.unitaryConj U (A.pow k) ⟨U (A ⟨U.symm x, h1d⟩), hmemL⟩ := by
        rw [LinearPMap.unitaryConj_apply]
        congr 2; exact Subtype.ext (U.symm_apply_apply _).symm
      rw [hlhs]
      exact linearPMap_congr_fun ih (x := ⟨U (A ⟨U.symm x, h1d⟩), hmemL⟩)
        (y := ⟨LinearPMap.unitaryConj U A ⟨x, h2d⟩, LinearPMap.apply_mem_domainPow hy⟩)
        hval.symm

/-- Unitary conjugation commutes with `opLog`: `U (opLog A) U* = opLog (U A U*)`. -/
theorem unitaryConj_opLog {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →ₗ.[ℂ] H₁) :
    LinearPMap.unitaryConj U (opLog A) = opLog (LinearPMap.unitaryConj U A) := by
  have hpow_eq : ∀ k : ℕ, LinearPMap.unitaryConj U ((oneSubOp A).pow k) =
      (oneSubOp (LinearPMap.unitaryConj U A)).pow k := fun k ↦ by
    rw [unitaryConj_pow, unitaryConj_oneSubOp]
  apply LinearPMap.ext
  · ext φ
    rw [LinearPMap.mem_unitaryConj_domain_iff]
    change U.symm φ ∈ (opLog A).domain ↔ φ ∈ (opLog (LinearPMap.unitaryConj U A)).domain
    constructor
    · rintro ⟨hdom, L, hL⟩
      have hdom' : ∀ k : ℕ, φ ∈ ((oneSubOp (LinearPMap.unitaryConj U A)).pow (k + 1)).domain :=
        fun k ↦ by
          rw [← hpow_eq (k + 1), LinearPMap.mem_unitaryConj_domain_iff]
          exact hdom k
      refine ⟨hdom', U L, ?_⟩
      have hcomp := (U.continuous.tendsto L).comp hL
      refine hcomp.congr fun K ↦ ?_
      simp only [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change U ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1) ⟨U.symm φ, hdom k⟩) =
        (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp (LinearPMap.unitaryConj U A)).pow (k + 1)
          ⟨φ, hdom' k⟩
      rw [map_smul]
      congr 1
      have h1 := linearPMap_congr_fun (hpow_eq (k + 1))
        (x := ⟨φ, LinearPMap.mem_unitaryConj_domain_iff.mpr (hdom k)⟩)
        (y := ⟨φ, hdom' k⟩) rfl
      rw [LinearPMap.unitaryConj_apply] at h1
      exact h1
    · rintro ⟨hdom, L, hL⟩
      have hdom' : ∀ k : ℕ, U.symm φ ∈ ((oneSubOp A).pow (k + 1)).domain := fun k ↦ by
        have h : φ ∈ ((oneSubOp (LinearPMap.unitaryConj U A)).pow (k + 1)).domain := hdom k
        rw [← hpow_eq (k + 1), LinearPMap.mem_unitaryConj_domain_iff] at h
        exact h
      refine ⟨hdom', U.symm L, ?_⟩
      have hcomp := (U.symm.continuous.tendsto L).comp hL
      refine hcomp.congr fun K ↦ ?_
      simp only [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change U.symm ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          (oneSubOp (LinearPMap.unitaryConj U A)).pow (k + 1) ⟨φ, hdom k⟩) =
        (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1) ⟨U.symm φ, hdom' k⟩
      rw [map_smul]
      congr 1
      have h1 := linearPMap_congr_fun (hpow_eq (k + 1))
        (x := ⟨φ, LinearPMap.mem_unitaryConj_domain_iff.mpr (hdom' k)⟩)
        (y := ⟨φ, hdom k⟩) rfl
      rw [LinearPMap.unitaryConj_apply] at h1
      rw [← h1, U.symm_apply_apply]
  · intro x hx hy
    rw [LinearPMap.unitaryConj_apply]
    have hx' : U.symm x ∈ (opLog A).domain := LinearPMap.mem_unitaryConj_domain_iff.mp hx
    obtain ⟨hdom, L, hL⟩ := hx'
    have hval1 : opLog A ⟨U.symm x, ⟨hdom, L, hL⟩⟩ = L := hL.limUnder_eq
    have hdom' : ∀ k : ℕ, x ∈ ((oneSubOp (LinearPMap.unitaryConj U A)).pow (k + 1)).domain :=
      fun k ↦ by
        rw [← hpow_eq (k + 1), LinearPMap.mem_unitaryConj_domain_iff]
        exact hdom k
    have hL' : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp (LinearPMap.unitaryConj U A)).pow (k + 1))
          ⟨x, hdom' k⟩) atTop (𝓝 (U L)) := by
      have hcomp := (U.continuous.tendsto L).comp hL
      refine hcomp.congr fun K ↦ ?_
      simp only [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change U ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1) ⟨U.symm x, hdom k⟩) =
        (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp (LinearPMap.unitaryConj U A)).pow (k + 1)
          ⟨x, hdom' k⟩
      rw [map_smul]
      congr 1
      have h1 := linearPMap_congr_fun (hpow_eq (k + 1))
        (x := ⟨x, LinearPMap.mem_unitaryConj_domain_iff.mpr (hdom k)⟩)
        (y := ⟨x, hdom' k⟩) rfl
      rw [LinearPMap.unitaryConj_apply] at h1
      exact h1
    have hval2 : opLog (LinearPMap.unitaryConj U A) ⟨x, hy⟩ = U L := hL'.limUnder_eq
    rw [hval1, hval2]

private lemma unitaryConj_smul {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (c : ℂ) (A : H₁ →ₗ.[ℂ] H₁) :
    LinearPMap.unitaryConj U (c • A) = c • LinearPMap.unitaryConj U A := by
  apply LinearPMap.ext
  · ext φ; simp [LinearPMap.mem_unitaryConj_domain_iff]
  · intro x hx hy
    rw [LinearPMap.unitaryConj_apply, LinearPMap.smul_apply, LinearPMap.smul_apply,
      LinearPMap.unitaryConj_apply, map_smul]

theorem expItN_conj_leftShift (t : ℝ) (φ : ell2) :
    expItN t (leftShift (expItN (-t) φ)) = Complex.exp (-Complex.I * (t : ℂ)) • leftShift φ := by
  ext n
  rw [expItN_apply, leftShift_apply, expItN_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    leftShift_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem expItN_conj_leftShift_pow (t : ℝ) (m : ℕ) (φ : ell2) :
    expItN t ((leftShift ^ m) (expItN (-t) φ)) =
      Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) • (leftShift ^ m) φ := by
  induction m generalizing φ with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, mul_zero, Complex.exp_zero,
      one_smul]
    rw [← expItN_symm_eq, LinearIsometryEquiv.apply_symm_apply]
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    have hstep : leftShift (expItN (-t) φ) =
        expItN (-t) (Complex.exp (-Complex.I * (t : ℂ)) • leftShift φ) := by
      rw [← expItN_conj_leftShift, ← expItN_symm_eq, LinearIsometryEquiv.symm_apply_apply]
    rw [hstep, map_smul, map_smul, map_smul, ih, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring

private lemma unitaryConj_expItN_omegaSubLeftShiftPow (ω : ℂ) (m : ℕ) (t : ℝ) :
    LinearPMap.unitaryConj (expItN t)
        ((ω • ContinuousLinearMap.id ℂ ell2 - leftShift ^ m).toLinearMap.toPMap ⊤) =
      ((ω • ContinuousLinearMap.id ℂ ell2 -
        Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) • leftShift ^ m).toLinearMap.toPMap ⊤) := by
  apply LinearPMap.ext
  · ext φ; simp [LinearPMap.mem_unitaryConj_domain_iff]
  · intro x hx hy
    rw [LinearPMap.unitaryConj_apply]
    change expItN t (ω • (expItN t).symm x - (leftShift ^ m) ((expItN t).symm x)) =
      ω • x - Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) • (leftShift ^ m) x
    rw [map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply, expItN_symm_eq,
      expItN_conj_leftShift_pow]

/-- **Theorem 7.2 (Part 1)**: `T_{ω, m}(t) = (i / m) log(ω 1 - e^{-i t m} L^m)`. -/
theorem timeEvol_opT (ω : ℂ) (m : ℕ) (t : ℝ) :
    timeEvol (opT ω m) t =
      (Complex.I / (m : ℂ)) •
        opLog ((ω • ContinuousLinearMap.id ℂ ell2 -
          Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) • leftShift ^ m).toLinearMap.toPMap ⊤) := by
  rw [timeEvol, opT, unitaryConj_smul, unitaryConj_opLog,
    unitaryConj_expItN_omegaSubLeftShiftPow]

/-- **Theorem 7.2 (Part 2)**: `T_{ω, m}(t)` is periodic with period `2π / m`. -/
theorem timeEvol_opT_periodic (ω : ℂ) {m : ℕ} (hm : 0 < m) (t : ℝ) (n : ℕ) :
    timeEvol (opT ω m) (t + (2 * Real.pi / (m : ℝ)) * (n : ℝ)) = timeEvol (opT ω m) t := by
  rw [timeEvol_opT, timeEvol_opT]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hexp : Complex.exp (-Complex.I *
        ((t + (2 * Real.pi / (m : ℝ)) * (n : ℝ) : ℝ) : ℂ) * (m : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) := by
    have hsplit : -Complex.I * ((t + (2 * Real.pi / (m : ℝ)) * (n : ℝ) : ℝ) : ℂ) * (m : ℂ) =
        (-Complex.I * (t : ℂ) * (m : ℂ)) +
          (((-(n : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hmC]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma expItN_conj_shiftB0CLM (t : ℝ) (φ : ell2) :
    expItN t (shiftB0CLM (expItN (-t) φ)) =
      Complex.exp (-Complex.I * (t : ℂ) * 2) • shiftB0CLM φ := by
  ext n
  rw [expItN_apply, shiftB0CLM_apply, expItN_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    shiftB0CLM_apply]
  have h1 : Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) *
      ((Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) : ℂ) *
        (Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ)) * φ (n + 2))) =
      (Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) *
        Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ))) *
        ((Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) : ℂ) * φ (n + 2)) := by ring
  rw [h1, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma expItN_conj_shiftB1CLM (t : ℝ) (φ : ell2) :
    expItN t (shiftB1CLM (expItN (-t) φ)) =
      Complex.exp (-Complex.I * (t : ℂ) * 2) • shiftB1CLM φ := by
  ext n
  rw [expItN_apply, shiftB1CLM_apply, expItN_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    shiftB1CLM_apply]
  have h1 : Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) *
      ((Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) *
        (Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ)) * φ (n + 2))) =
      (Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) *
        Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ))) *
        ((Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) * φ (n + 2)) := by ring
  rw [h1, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Example 7.3 (Part 1)**: The time evolution of `L_{A0}` is periodic with period `π`. -/
theorem timeEvol_opLA0_periodic (t : ℝ) (n : ℕ) :
    timeEvol opLA0 (t + Real.pi * (n : ℝ)) = timeEvol opLA0 t := by
  have hconj : ∀ s : ℝ, LinearPMap.unitaryConj (expItN s) (shiftB0CLM.toLinearMap.toPMap ⊤) =
      (Complex.exp (-Complex.I * (s : ℂ) * 2) • shiftB0CLM).toLinearMap.toPMap ⊤ := fun s ↦ by
    apply LinearPMap.ext
    · ext φ; simp [LinearPMap.mem_unitaryConj_domain_iff]
    · intro x hx hy
      rw [LinearPMap.unitaryConj_apply]
      change expItN s (shiftB0CLM ((expItN s).symm x)) =
        Complex.exp (-Complex.I * (s : ℂ) * 2) • shiftB0CLM x
      rw [expItN_symm_eq, expItN_conj_shiftB0CLM]
  rw [timeEvol, timeEvol, opLA0_def, unitaryConj_smul, unitaryConj_smul, unitaryConj_opLog,
    unitaryConj_opLog, hconj, hconj]
  have hexp : Complex.exp (-Complex.I * ((t + Real.pi * (n : ℝ) : ℝ) : ℂ) * 2) =
      Complex.exp (-Complex.I * (t : ℂ) * 2) := by
    have hsplit : -Complex.I * ((t + Real.pi * (n : ℝ) : ℝ) : ℂ) * 2 =
        (-Complex.I * (t : ℂ) * 2) + (((-(n : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- **Example 7.3 (Part 2)**: The time evolution of `L_{A1}` is periodic with period `π`. -/
theorem timeEvol_opLA1_periodic (t : ℝ) (n : ℕ) :
    timeEvol opLA1 (t + Real.pi * (n : ℝ)) = timeEvol opLA1 t := by
  have hconj : ∀ s : ℝ, LinearPMap.unitaryConj (expItN s) (shiftB1CLM.toLinearMap.toPMap ⊤) =
      (Complex.exp (-Complex.I * (s : ℂ) * 2) • shiftB1CLM).toLinearMap.toPMap ⊤ := fun s ↦ by
    apply LinearPMap.ext
    · ext φ; simp [LinearPMap.mem_unitaryConj_domain_iff]
    · intro x hx hy
      rw [LinearPMap.unitaryConj_apply]
      change expItN s (shiftB1CLM ((expItN s).symm x)) =
        Complex.exp (-Complex.I * (s : ℂ) * 2) • shiftB1CLM x
      rw [expItN_symm_eq, expItN_conj_shiftB1CLM]
  rw [timeEvol, timeEvol, opLA1_def, unitaryConj_smul, unitaryConj_smul, unitaryConj_opLog,
    unitaryConj_opLog, hconj, hconj]
  have hexp : Complex.exp (-Complex.I * ((t + Real.pi * (n : ℝ) : ℝ) : ℂ) * 2) =
      Complex.exp (-Complex.I * (t : ℂ) * 2) := by
    have hsplit : -Complex.I * ((t + Real.pi * (n : ℝ) : ℝ) : ℂ) * 2 =
        (-Complex.I * (t : ℂ) * 2) + (((-(n : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- **Corollary 7.4**: If `arg(e^{-i t m}) ≠ 0`, then
`log(-e^{-i t m} L^m) ≠ log(e^{-i t m}) + log(-L^m)` as operators on `ℓ²(ℕ)`.
(Proved rigorously via domain separation on a geometric eigenvector of `L`.) -/
theorem opLog_neg_exp_leftShift_pow_ne (m : ℕ) (t : ℝ)
    (harg : Complex.arg (Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ))) ≠ 0) :
    opLog ((-(Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ))) • leftShift ^ m).toLinearMap.toPMap ⊤) ≠
      (Complex.log (Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ))) •
        (LinearMap.id : ell2 →ₗ[ℂ] ell2)) +ᵥ
      opLog ((-leftShift ^ m).toLinearMap.toPMap ⊤) := by
  set w : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ))
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0
    apply harg
    simp [w]
  have hw_norm : ‖w‖ = 1 := by
    have heq : -Complex.I * (t : ℂ) * (m : ℂ) = ((-t * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show w = Complex.exp (((-t * (m : ℝ) : ℝ) : ℂ) * Complex.I) by rw [← heq]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hw_ne_one : w ≠ 1 := by
    intro h1
    apply harg; rw [h1, Complex.arg_one]
  -- Construct `lam ∈ ℂ` with `0 < ‖lam‖ < 1`, `‖1 - lam‖ < 1`, and `1 < ‖1 - w * lam‖`
  have hlam_exists : ∃ lam : ℂ, lam ≠ 0 ∧ ‖lam‖ < 1 ∧ ‖1 - lam‖ < 1 ∧ 1 < ‖1 - w * lam‖ := by
    have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 : Complex.normSq w = 1 := by
        rw [Complex.normSq_eq_norm_sq, hw_norm, one_pow]
      simpa [Complex.normSq_apply, sq] using h1
    by_cases hre : w.re ≤ 0
    · refine ⟨(1 / 2 : ℂ), by norm_num, by norm_num, by norm_num, ?_⟩
      have hnsq : 1 < Complex.normSq (1 - w * (1 / 2 : ℂ)) := by
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.one_im, zero_div, mul_zero, sub_zero, Complex.sub_im,
          Complex.mul_im, zero_sub]
        nlinarith [sq_nonneg w.im]
      rw [Complex.normSq_eq_norm_sq] at hnsq
      nlinarith [norm_nonneg (1 - w * (1 / 2 : ℂ))]
    · push Not at hre
      have him_ne : w.im ≠ 0 := by
        intro him0
        have hre1 : w.re = 1 := by nlinarith
        exact hw_ne_one (Complex.ext hre1 him0)
      have him_pos : 0 < w.im ^ 2 := sq_pos_of_ne_zero him_ne
      have him_lt1 : w.im ^ 2 < 1 := by nlinarith
      let lam : ℂ := ⟨w.im ^ 2 / 2, w.re * w.im / 2⟩
      have hlam_nsq : Complex.normSq lam = w.im ^ 2 / 4 := by
        rw [Complex.normSq_apply]
        change (w.im ^ 2 / 2) * (w.im ^ 2 / 2) + (w.re * w.im / 2) * (w.re * w.im / 2) = _
        have : w.im ^ 2 * (w.im ^ 2 + w.re ^ 2) = w.im ^ 2 := by nlinarith
        linarith
      have hlam_ne : lam ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        change w.im ^ 2 / 2 = 0 at this
        linarith
      have hlam_lt : ‖lam‖ < 1 := by
        have : ‖lam‖ ^ 2 < 1 := by rw [← Complex.normSq_eq_norm_sq, hlam_nsq]; linarith
        nlinarith [norm_nonneg lam]
      have h1m_lt : ‖1 - lam‖ < 1 := by
        have hnsq : Complex.normSq (1 - lam) = 1 - 3 * w.im ^ 2 / 4 := by
          rw [Complex.normSq_apply]
          change (1 - w.im ^ 2 / 2) * (1 - w.im ^ 2 / 2) +
            (0 - w.re * w.im / 2) * (0 - w.re * w.im / 2) = _
          nlinarith
        have : ‖1 - lam‖ ^ 2 < 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq]; linarith
        nlinarith [norm_nonneg (1 - lam)]
      have h1mw_gt : 1 < ‖1 - w * lam‖ := by
        have hwlam_re : (w * lam).re = 0 := by
          rw [Complex.mul_re]
          change w.re * (w.im ^ 2 / 2) - w.im * (w.re * w.im / 2) = 0
          ring
        have hwlam_nsq : Complex.normSq (w * lam) = w.im ^ 2 / 4 := by
          rw [map_mul, Complex.normSq_eq_norm_sq, hw_norm, one_pow, one_mul, hlam_nsq]
        have hnsq : Complex.normSq (1 - w * lam) = 1 + w.im ^ 2 / 4 := by
          rw [Complex.normSq_apply]
          have h1 : Complex.normSq (w * lam) = (w * lam).re ^ 2 + (w * lam).im ^ 2 := by
            simp [Complex.normSq_apply, sq]
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hwlam_re,
            sub_zero, zero_sub, mul_one, neg_mul, mul_neg, neg_neg]
          rw [hwlam_re] at h1
          nlinarith
        have : 1 < ‖1 - w * lam‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hnsq]; linarith
        nlinarith [norm_nonneg (1 - w * lam)]
      exact ⟨lam, hlam_ne, hlam_lt, h1m_lt, h1mw_gt⟩
  obtain ⟨lam, hlam_ne, hlam_lt, h1m_lt, h1mw_gt⟩ := hlam_exists
  -- Choose `α : ℂ` with `α ^ m = -lam` and `‖α‖ < 1`
  let α : ℂ := (-lam) ^ ((m : ℂ)⁻¹)
  have hα_pow : α ^ m = -lam := Complex.cpow_nat_inv_pow (-lam) hm.ne'
  have hα_lt : ‖α‖ < 1 := by
    have hpow_lt : ‖α‖ ^ m < 1 := by
      rw [← norm_pow, hα_pow, norm_neg]; exact hlam_lt
    by_contra hge
    push Not at hge
    have : 1 ≤ ‖α‖ ^ m := one_le_pow₀ hge
    linarith
  let v : ell2 := leftShiftEigenvector α hα_lt
  have hBv1 : (-leftShift ^ m) v = lam • v := by
    change -((leftShift ^ m) v) = lam • v
    rw [leftShift_pow_leftShiftEigenvector, hα_pow, neg_smul, neg_neg]
  have hBv2 : (-w • leftShift ^ m) v = (w * lam) • v := by
    change (-w) • (leftShift ^ m) v = (w * lam) • v
    rw [leftShift_pow_leftShiftEigenvector, hα_pow, smul_smul]
    congr 1; ring
  have hmem_rhs : v ∈ ((Complex.log w • (LinearMap.id : ell2 →ₗ[ℂ] ell2)) +ᵥ
      opLog ((-leftShift ^ m).toLinearMap.toPMap ⊤)).domain :=
    mem_opLog_domain_of_eigenvector hBv1 h1m_lt
  have hnot_lhs : v ∉ (opLog ((-w • leftShift ^ m).toLinearMap.toPMap ⊤)).domain :=
    not_mem_opLog_domain_of_eigenvector (leftShiftEigenvector_ne_zero α hα_lt) hBv2 h1mw_gt
  intro heq
  have hdom_eq := congrArg LinearPMap.domain heq
  rw [hdom_eq] at hnot_lhs
  exact hnot_lhs hmem_rhs

end TimeEvolution

end Papers.arxiv_2404_12286

end
