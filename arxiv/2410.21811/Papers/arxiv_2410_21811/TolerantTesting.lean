module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_21811.AdditiveComb
public import Papers.arxiv_2410_21811.StabilizerFidelity
public import Papers.arxiv_2410_21811.SymplecticSubspaces
public import Papers.arxiv_2410_21811.UncertaintyRelation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.SubGaussian

/-!
# Stabilizer Fidelity Sandwich and Tolerant Testing Algorithm

This module assembles the headline results of Section 4 of arXiv:2410.21811:

## Main definitions

* `Papers.arxiv_2410_21811.bellAcceptProb`: single-round Bell difference sampling acceptance
  probability `p_accept = (1/2) ∑_a q_ψ(a) (1 + ⟨ψ | W_a | ψ⟩²)` (`main.tex:501`).
* `Papers.arxiv_2410_21811.bellEmpiricalEst`: empirical estimator
  `γ̄ = (1/m) ∑_{i=1}^m (2 x_i - 1)` from `m` rounds of Bell difference sampling (`main.tex:783`).
* `Papers.arxiv_2410_21811.bellTesterAcceptProb`: probability that `m` independent rounds of
  Bell difference sampling output `γ̄ ≥ D` (decision rule of Theorem 1, `main.tex:786-789`).
* `Papers.arxiv_2410_21811.magicTState`: the 1-qubit non-stabilizer magic state
  `|T⟩ = (1/√2)|0⟩ + ((1+i)/2)|1⟩` used for non-vacuity verification.

## Main results

* `Papers.arxiv_2410_21811.isotropic_subspace_mass_lower_bound` (`coroll:main-lowerbound`,
  `main.tex:692-701`): existence of an isotropic subspace `V₀ ≤ V` capturing at least a
  `C₁ γ⁵⁵ / (1 + C₁ γ⁵⁵)` fraction of `∑_{x ∈ V} ⟨ψ | W_x | ψ⟩²`.
* `Papers.arxiv_2410_21811.fidelity_sandwich_explicit` and
  `Papers.arxiv_2410_21811.fidelity_sandwich` (`fidelitysandwich`, `main.tex:723-729`):
  `C γ¹¹² ≤ F_S(|ψ⟩) ≤ γ^{1/6}` for every `n`-qubit pure state `|ψ⟩`.
* `Papers.arxiv_2410_21811.chernoff_hoeffding` (`chernoffhoeffding`, `main.tex:764-767`):
  two-sided Chernoff–Hoeffding inequality for bounded independent random variables.
* `Papers.arxiv_2410_21811.theorem_one` (`theoremone`, `main.tex:337-343, 768-813`):
  tolerant stabilizer testing with polynomial gap `ε₂ ≤ C' ε₁^{672}` in `O(ε₁^{-12})` rounds of
  Bell difference sampling.
-/

public section

noncomputable section

open scoped Finset BigOperators InnerProductSpace NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2410_21811

section FidelitySandwich

/-- **Corollary 21 (`coroll:main-lowerbound`, `main.tex:692-701`)**: if a subspace `V ≤ 𝔽₂^{2n}`
satisfies `∑_{x ∈ V} ⟨ψ | W_x | ψ⟩² ≥ C₁ γ⁵⁵ |V|`, then there exists an isotropic subspace
`V₀ ≤ V` capturing at least a `C₁ γ⁵⁵ / (1 + C₁ γ⁵⁵)` fraction of the Weyl mass on `V`. -/
theorem isotropic_subspace_mass_lower_bound {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1)
    {C₁ γ : ℝ} (hC₁ : 0 < C₁) (hγ : 0 < γ) (V : Submodule (ZMod 2) (PhaseSpace n)) :
    let _ : DecidablePred (· ∈ V) := Classical.decPred _
    (∑ x : V, (weylExp ψ x.1) ^ 2) ≥ C₁ * γ ^ 55 * (Nat.card V : ℝ) →
    ∃ V₀ : Submodule (ZMod 2) (PhaseSpace n),
      let _ : DecidablePred (· ∈ V₀) := Classical.decPred _
      V₀ ≤ V ∧ IsIsotropic V₀ ∧
      (∑ x : V₀, (weylExp ψ x.1) ^ 2) ≥
        (C₁ * γ ^ 55 / (1 + C₁ * γ ^ 55)) * ∑ x : V, (weylExp ψ x.1) ^ 2 := by
  classical
  dsimp only
  intro hV
  obtain ⟨k, m, e, _, _, hsymp⟩ := exists_symplectic_decomp V
  obtain ⟨h1, h2, _⟩ := subspace_uncertainty_bound e hsymp hψ
  have hVpos : (0 : ℝ) < Nat.card V := by
    have : Nonempty V := ⟨0⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hCg_pos : 0 < C₁ * γ ^ 55 := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_le : (2 : ℝ) ^ k ≤ (C₁ * γ ^ 55)⁻¹ := by
    have hcomb : C₁ * γ ^ 55 * (Nat.card V : ℝ) ≤ (Nat.card V : ℝ) / (2 : ℝ) ^ k :=
      hV.trans (h1.trans h2)
    have hmul : C₁ * γ ^ 55 * (2 : ℝ) ^ k * (Nat.card V : ℝ) ≤ 1 * (Nat.card V : ℝ) := by
      have h' := mul_le_mul_of_nonneg_right hcomb h2k_pos.le
      rw [div_mul_cancel₀ _ h2k_pos.ne'] at h'
      linarith
    have hprod : C₁ * γ ^ 55 * (2 : ℝ) ^ k ≤ 1 := le_of_mul_le_mul_right hmul hVpos
    rw [le_inv_comm₀ h2k_pos hCg_pos]
    have h' := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr h2k_pos.le)
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ k)⁻¹, mul_assoc, inv_mul_cancel₀ h2k_pos.ne',
      mul_one] at h'
    linarith
  obtain ⟨L, hL_prop, hL_cover⟩ := exists_isotropic_cover e hsymp
  -- Cover sum bound: `∑_{x ∈ V} w(x) ≤ ∑_{i : Fin (2^k + 1)} ∑_{x ∈ L i} w(x)`.
  have hcover_sum : (∑ x : V, (weylExp ψ x.1) ^ 2) ≤
      ∑ i : Fin (2 ^ k + 1), ∑ x : L i, (weylExp ψ x.1) ^ 2 := by
    have hrewrite : ∀ W : Submodule (ZMod 2) (PhaseSpace n),
        (∑ x : W, (weylExp ψ x.1) ^ 2) =
          ∑ x : PhaseSpace n, if x ∈ W then (weylExp ψ x) ^ 2 else 0 := fun W ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (x : W) _ ↦ x.1)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hxV : x ∈ V
    · rw [ite_eq_left hxV]
      obtain ⟨i₀, hi₀⟩ := hL_cover x hxV
      have hle := Finset.single_le_sum
        (f := fun i : Fin (2 ^ k + 1) ↦ if x ∈ L i then (weylExp ψ x) ^ 2 else 0)
        (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀)
      simpa [hi₀] using hle
    · rw [ite_eq_right hxV]
      exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2 ^ k + 1)))
    (fun i ↦ ∑ x : L i, (weylExp ψ x.1) ^ 2) Finset.univ_nonempty
  refine ⟨L i₀, (hL_prop i₀).1, (hL_prop i₀).2, ?_⟩
  have hsum_le_mul : (∑ x : V, (weylExp ψ x.1) ^ 2) ≤
      ((2 : ℝ) ^ k + 1) * ∑ x : L i₀, (weylExp ψ x.1) ^ 2 := by
    calc (∑ x : V, (weylExp ψ x.1) ^ 2)
        ≤ ∑ i : Fin (2 ^ k + 1), ∑ x : L i, (weylExp ψ x.1) ^ 2 := hcover_sum
      _ ≤ ∑ _i : Fin (2 ^ k + 1), ∑ x : L i₀, (weylExp ψ x.1) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
      _ = ((2 : ℝ) ^ k + 1) * ∑ x : L i₀, (weylExp ψ x.1) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_L_nn : 0 ≤ ∑ x : L i₀, (weylExp ψ x.1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : (∑ x : V, (weylExp ψ x.1) ^ 2) ≤
      ((C₁ * γ ^ 55)⁻¹ + 1) * ∑ x : L i₀, (weylExp ψ x.1) ^ 2 :=
    hsum_le_mul.trans (mul_le_mul_of_nonneg_right (by linarith) hsum_L_nn)
  have hfac_pos : 0 < C₁ * γ ^ 55 / (1 + C₁ * γ ^ 55) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound hfac_pos.le
  have hcancel : (C₁ * γ ^ 55 / (1 + C₁ * γ ^ 55)) * ((C₁ * γ ^ 55)⁻¹ + 1) = 1 := by
    have hden : 1 + C₁ * γ ^ 55 ≠ 0 := by positivity
    field_simp [hCg_pos.ne', hden]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

/-- Concrete universal constant `C = C₁ C₂ / (1 + C₁) > 0` for Theorem 22 (`fidelitysandwich`). -/
@[expose] def fidelitySandwichConst : ℝ :=
  (1 / (4 * (6 : ℝ) ^ 31)) * (1 / (8 * (6 : ℝ) ^ 31)) / (1 + 1 / (4 * (6 : ℝ) ^ 31))

theorem fidelitySandwichConst_pos : 0 < fidelitySandwichConst := by
  unfold fidelitySandwichConst; positivity

/-- Explicit-constant form of **Theorem 22 (`fidelitysandwich`, `main.tex:723-729`)**. -/
theorem fidelity_sandwich_explicit {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    fidelitySandwichConst * (weylExpect ψ) ^ 112 ≤ stabilizerFidelity ψ ∧
      stabilizerFidelity ψ ≤ (weylExpect ψ) ^ ((1 : ℝ) / 6) := by
  classical
  refine ⟨?_, stabilizerFidelity_le_weylExpect_rpow ψ⟩
  set γ : ℝ := weylExpect ψ
  have hγ_pos : 0 < γ := by
    have h6 := weylExpect_eq_sum_sixth_pow ψ
    have hterm : (weylExp ψ 0) ^ 6 ≤ ∑ z : PhaseSpace n, (weylExp ψ z) ^ 6 :=
      Finset.single_le_sum (f := fun z : PhaseSpace n ↦ (weylExp ψ z) ^ 6)
        (fun z _ ↦ by positivity) (Finset.mem_univ 0)
    have h0 : (weylExp ψ 0) ^ 6 = 1 := by rw [weylExp_zero, hψ]; norm_num
    have hge : ((2 : ℝ) ^ n)⁻¹ ≤ γ := by
      rw [show γ = ((2 : ℝ) ^ n)⁻¹ * ∑ z : PhaseSpace n, (weylExp ψ z) ^ 6 from h6]
      calc ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ n)⁻¹ * 1 := (mul_one _).symm
        _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ z : PhaseSpace n, (weylExp ψ z) ^ 6 :=
            mul_le_mul_of_nonneg_left (h0 ▸ hterm) (by positivity)
    exact lt_of_lt_of_le (by positivity) hge
  have hγ_le1 : γ ≤ 1 := weylExpect_le_one hψ
  -- Choose `r : ℕ` large enough that `2^(n + r) ≥ 120000 * ln(1000 / γ) / γ^3`.
  obtain ⟨r, hr⟩ := exists_nat_gt (120000 * Real.log (1000 / γ) / γ ^ 3)
  have h2nr : (2 : ℝ) ^ (n + r) ≥ 120000 * Real.log (1000 / γ) / γ ^ 3 := by
    have hr_lt : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self (n := r)
    have hpow_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (n + r) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left r n)
    linarith
  let ψ' : QubitState (n + r) := padZeroStates r ψ
  have hψ' : ‖ψ'‖ = 1 := by rw [norm_padZeroStates, hψ]
  have hE' : weylExpect ψ' ≥ γ := by rw [weylExpect_padZeroStates]
  obtain ⟨V, hV1, hV2⟩ := tol_test_main_explicit hψ' hγ_pos.le hγ_le1 hE' h2nr
  let C₁ : ℝ := 1 / (4 * (6 : ℝ) ^ 31)
  let C₂ : ℝ := 1 / (8 * (6 : ℝ) ^ 31)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  obtain ⟨V₀, _, hV₀_iso, hV₀_mass⟩ :=
    isotropic_subspace_mass_lower_bound hψ' hC₁_pos hγ_pos V hV1
  obtain ⟨L, hV₀L, hL_lag⟩ := exists_lagrangian_of_isotropic hV₀_iso
  have hmass_L : (∑ x : L, (weylExp ψ' x.1) ^ 2) ≥ ∑ x : V₀, (weylExp ψ' x.1) ^ 2 := by
    let f : V₀ → L := fun x ↦ ⟨x.1, hV₀L x.2⟩
    have hinj : Function.Injective f := fun a b h ↦ Subtype.ext (congrArg (fun y : L ↦ y.1) h)
    calc ∑ x : V₀, (weylExp ψ' x.1) ^ 2
        = ∑ x ∈ Finset.univ.image f, (weylExp ψ' x.1) ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      _ ≤ ∑ x : L, (weylExp ψ' x.1) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hV₀_ge : (∑ x : V₀, (weylExp ψ' x.1) ^ 2) ≥
      fidelitySandwichConst * γ ^ 112 * (2 : ℝ) ^ (n + r) := by
    have h1 : (C₁ * γ ^ 55 / (1 + C₁ * γ ^ 55)) * (C₂ * γ ^ 57 * (2 : ℝ) ^ (n + r)) ≤
        ∑ x : V₀, (weylExp ψ' x.1) ^ 2 :=
      (mul_le_mul_of_nonneg_left hV2 (by positivity)).trans hV₀_mass
    have hden_le : 1 + C₁ * γ ^ 55 ≤ 1 + C₁ := by
      have hpow1 : γ ^ 55 ≤ 1 := pow_le_one₀ hγ_pos.le hγ_le1
      have := mul_le_mul_of_nonneg_left hpow1 hC₁_pos.le
      linarith
    have hfrac : fidelitySandwichConst * γ ^ 112 * (2 : ℝ) ^ (n + r) ≤
        (C₁ * γ ^ 55 / (1 + C₁ * γ ^ 55)) * (C₂ * γ ^ 57 * (2 : ℝ) ^ (n + r)) := by
      have hrew1 : fidelitySandwichConst * γ ^ 112 * (2 : ℝ) ^ (n + r) =
          (C₁ * C₂ * γ ^ 112 * (2 : ℝ) ^ (n + r)) / (1 + C₁) := by
        simp only [fidelitySandwichConst, C₁, C₂]; ring
      have hrew2 : (C₁ * γ ^ 55 / (1 + C₁ * γ ^ 55)) * (C₂ * γ ^ 57 * (2 : ℝ) ^ (n + r)) =
          (C₁ * C₂ * γ ^ 112 * (2 : ℝ) ^ (n + r)) / (1 + C₁ * γ ^ 55) := by
        have hden : 1 + C₁ * γ ^ 55 ≠ 0 := by positivity
        field_simp [hden]
      rw [hrew1, hrew2]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    exact hfrac.trans h1
  have hchar_L : fidelitySandwichConst * γ ^ 112 ≤ ∑ x : L, charDist ψ' x.1 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + r) := by positivity
    have heq : (∑ x : L, charDist ψ' x.1) =
        ((2 : ℝ) ^ (n + r))⁻¹ * ∑ x : L, (weylExp ψ' x.1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ rfl
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left (hV₀_ge.trans hmass_L) (inv_nonneg.mpr h2pos.le)
    have hcancel : ((2 : ℝ) ^ (n + r))⁻¹ * (fidelitySandwichConst * γ ^ 112 * (2 : ℝ) ^ (n + r)) =
        fidelitySandwichConst * γ ^ 112 := by
      field_simp [h2pos.ne']
    linarith
  have hfid' := hchar_L.trans (stabilizerFidelity_ge_sum_lagrangian hψ' hL_lag)
  rwa [stabilizerFidelity_padZeroStates] at hfid'

/-- **Theorem 22 (`fidelitysandwich`, `main.tex:723-729`)**:
there exists a universal constant `C > 0` such that for every `n`-qubit unit state `|ψ⟩` with
`γ = E_{x ~ q_ψ}[2^n p_ψ(x)]`, `C γ¹¹² ≤ F_S(|ψ⟩) ≤ γ^{1/6}`. -/
theorem fidelity_sandwich :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ψ : QubitState n), ‖ψ‖ = 1 →
      C * (weylExpect ψ) ^ 112 ≤ stabilizerFidelity ψ ∧
      stabilizerFidelity ψ ≤ (weylExpect ψ) ^ ((1 : ℝ) / 6) :=
  ⟨fidelitySandwichConst, fidelitySandwichConst_pos, fun _ _ hψ ↦ fidelity_sandwich_explicit hψ⟩

end FidelitySandwich

section ChernoffHoeffding

private theorem iIndepFun_comp_measurable {ι Ω : Type*} {β γ : ι → Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {mβ : ∀ i, MeasurableSpace (β i)}
    {mγ : ∀ i, MeasurableSpace (γ i)} {f : ∀ i, Ω → β i}
    (h : iIndepFun f μ) (g : ∀ i, β i → γ i) (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i ↦ g i ∘ f i) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  simpa only [Set.preimage_comp] using h S (sets := fun i ↦ g i ⁻¹' sets i) fun i hi ↦
    hg i (hsets i hi)

/-- **Lemma 23 (Chernoff–Hoeffding, `chernoffhoeffding`, `main.tex:764-767`)**:
for `m > 0` independent random variables `X₁, ..., X_m` taking values in `[a, b]` (`a < b`) almost
surely on a probability space `(Ω, μ)`, and any `δ ≥ 0`,
`Pr[|(1/m) ∑ X_i - E[(1/m) ∑ X_i]| ≥ δ] ≤ 2 exp(-2 δ² m / (b - a)²)`. -/
theorem chernoff_hoeffding {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    {a b : ℝ} (hab : a < b) (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | |(∑ i : Fin m, X i ω) / (m : ℝ) -
        ∫ ω', (∑ i : Fin m, X i ω') / (m : ℝ) ∂μ| ≥ δ} ≤
      2 * Real.exp (-2 * δ ^ 2 * (m : ℝ) / (b - a) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint : ∀ i : Fin m, Integrable (X i) μ := fun i ↦ by
    refine Integrable.of_bound (hmeas i).aestronglyMeasurable (max |a| |b|) ?_
    filter_upwards [hbound i] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [le_max_left |a| |b|, neg_abs_le a, hω.1]
    · linarith [le_max_right |a| |b|, le_abs_self b, hω.2]
  have hint_s : ∀ s : Finset (Fin m), Integrable (fun ω ↦ ∑ i ∈ s, X i ω) μ := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hint a).add ih
  have hint_sum : ∀ s : Finset (Fin m),
      (∫ ω', ∑ i ∈ s, X i ω' ∂μ) = ∑ i ∈ s, ∫ ω', X i ω' ∂μ := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hint a) (hint_s s), ih]
  have hint_avg : (∫ ω', (∑ i : Fin m, X i ω') / (m : ℝ) ∂μ) =
      (∑ i : Fin m, ∫ ω', X i ω' ∂μ) / (m : ℝ) := by
    rw [integral_div, hint_sum]
  let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  let Y : Fin m → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  have hY_indep : iIndepFun Y μ :=
    iIndepFun_comp_measurable hindep (fun i t ↦ t - ∫ ω', X i ω' ∂μ)
      fun i ↦ measurable_id.sub measurable_const
  have hY_subG : ∀ i : Fin m, HasSubgaussianMGF (Y i) c μ := fun i ↦
    hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbound i)
  have hZ_indep : iIndepFun (fun i ω ↦ -(Y i ω)) μ :=
    iIndepFun_comp_measurable hY_indep (fun _ t ↦ -t) fun _ ↦ measurable_neg
  have hZ_subG : ∀ i : Fin m, HasSubgaussianMGF (fun ω ↦ -(Y i ω)) c μ := fun i ↦
    (hY_subG i).neg
  have hε_nn : 0 ≤ (m : ℝ) * δ := mul_nonneg hm_pos.le hδ
  have hpos_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep
    (c := fun _ ↦ c) (s := Finset.univ) (fun i _ ↦ hY_subG i) hε_nn
  have hneg_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep
    (c := fun _ ↦ c) (s := Finset.univ) (fun i _ ↦ hZ_subG i) hε_nn
  have hset_sub : {ω | |(∑ i : Fin m, X i ω) / (m : ℝ) -
      ∫ ω', (∑ i : Fin m, X i ω') / (m : ℝ) ∂μ| ≥ δ} ⊆
      {ω | (m : ℝ) * δ ≤ ∑ i : Fin m, Y i ω} ∪
      {ω | (m : ℝ) * δ ≤ ∑ i : Fin m, -(Y i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, ge_iff_le, hint_avg, Set.mem_union] at hω ⊢
    have hdiff : (∑ i : Fin m, X i ω) / (m : ℝ) - (∑ i : Fin m, ∫ ω', X i ω' ∂μ) / (m : ℝ) =
        (∑ i : Fin m, Y i ω) / (m : ℝ) := by
      simp only [Y, Finset.sum_sub_distrib, sub_div]
    rw [hdiff, abs_div, abs_of_pos hm_pos, le_div_iff₀ hm_pos, mul_comm] at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · right
      rw [Finset.sum_neg_distrib]
      exact h2
  have hmeas_le : μ.real {ω | |(∑ i : Fin m, X i ω) / (m : ℝ) -
      ∫ ω', (∑ i : Fin m, X i ω') / (m : ℝ) ∂μ| ≥ δ} ≤
      μ.real {ω | (m : ℝ) * δ ≤ ∑ i : Fin m, Y i ω} +
      μ.real {ω | (m : ℝ) * δ ≤ ∑ i : Fin m, -(Y i ω)} :=
    (measureReal_mono hset_sub).trans (measureReal_union_le _ _)
  have hexp_eq : -((m : ℝ) * δ) ^ 2 / (2 * ↑(∑ _i : Fin m, c)) =
      -2 * δ ^ 2 * (m : ℝ) / (b - a) ^ 2 := by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hc_val : (c : ℝ) = (b - a) ^ 2 / 4 := by
      simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_eq_abs, abs_of_pos hba]
      ring
    have hsum_c : ((∑ _i : Fin m, c : ℝ≥0) : ℝ) = (m : ℝ) * ((b - a) ^ 2 / 4) := by
      rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hc_val]
    rw [hsum_c]
    field_simp [hm_pos.ne', hba.ne']
    ring
  rw [hexp_eq] at hpos_tail hneg_tail
  linarith

end ChernoffHoeffding

section TolerantTester

/-- Single-round Bell difference sampling acceptance probability (`paccept`, `main.tex:501`):
`p_accept = (1/2) ∑_{a ∈ 𝔽₂^{2n}} q_ψ(a) (1 + ⟨ψ | W_a | ψ⟩²)`. -/
@[expose] def bellAcceptProb {n : ℕ} (ψ : QubitState n) : ℝ :=
  (1 / 2) * ∑ a : PhaseSpace n, weylDist ψ a * (1 + (weylExp ψ a) ^ 2)

/-- **Equation (18) (`paccept`, `main.tex:501`)**:
`p_accept = 1/2 + (1/2) E_{x ~ q_ψ}[|⟨ψ | W_x | ψ⟩|²]`. -/
theorem bellAcceptProb_eq {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    bellAcceptProb ψ = 1 / 2 + (1 / 2) * weylExpect ψ := by
  unfold bellAcceptProb
  have hsplit : (∑ a : PhaseSpace n, weylDist ψ a * (1 + (weylExp ψ a) ^ 2)) =
      (∑ a : PhaseSpace n, weylDist ψ a) +
        ∑ a : PhaseSpace n, weylDist ψ a * (weylExp ψ a) ^ 2 := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
  rw [hsplit, sum_weylDist_eq_one hψ, sum_weylDist_mul_weylExp_sq ψ]
  ring

theorem bellAcceptProb_mem_Icc {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    1 / 2 ≤ bellAcceptProb ψ ∧ bellAcceptProb ψ ≤ 1 := by
  rw [bellAcceptProb_eq hψ]
  constructor
  · linarith [weylExpect_nonneg ψ]
  · linarith [weylExpect_le_one hψ]

/-- Empirical estimator `γ̄ = (1/m) ∑_{i=1}^m (2 x_i - 1)` from `m` Bell-difference-sampling
outcomes where `S ⊆ Fin m` is the set of accepting rounds (`main.tex:783`). -/
@[expose] def bellEmpiricalEst (m : ℕ) (S : Finset (Fin m)) : ℝ :=
  (∑ i : Fin m, if i ∈ S then (1 : ℝ) else -1) / (m : ℝ)

theorem bellEmpiricalEst_eq (m : ℕ) (S : Finset (Fin m)) :
    bellEmpiricalEst m S = (2 * (S.card : ℝ) - (m : ℝ)) / (m : ℝ) := by
  unfold bellEmpiricalEst
  congr 1
  have h1 : (∑ i : Fin m, if i ∈ S then (1 : ℝ) else -1) =
      (∑ i : Fin m, if i ∈ S then (2 : ℝ) else 0) - ∑ _i : Fin m, (1 : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> norm_num
  rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  simp [mul_comm]

/-- Acceptance probability of the `m`-round tolerant stabilizer testing algorithm of Theorem 1
(`main.tex:780-789`) with decision threshold `D`: outputs "close (`F_S ≥ ε₁`)" iff `γ̄ ≥ D`. -/
@[expose] def bellTesterAcceptProb {n : ℕ} (ψ : QubitState n) (m : ℕ) (D : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ bellEmpiricalEst m S ≥ D),
    bernoulliSubsetWeight Finset.univ (fun _ ↦ bellAcceptProb ψ) S

/-- **Theorem 1 (`theoremone`, `main.tex:337-343, 768-813`)**:
there exist universal constants `C' > 0` and `C_m > 0` such that for all `ε₁ ∈ (0, 1]` and
`ε₂ ∈ [0, C' ε₁^{672}]`, there is a threshold `D ∈ ℝ` such that whenever `m > C_m / ε₁^{12}`,
`m` rounds of Bell difference sampling distinguish `F_S(|ψ⟩) ≥ ε₁` (accepting with probability
`> 2/3`) from `F_S(|ψ⟩) ≤ ε₂` (accepting with probability `< 1/3`) for every `n`-qubit pure
state `|ψ⟩`. -/
theorem theorem_one :
    ∃ C' C_m : ℝ, 0 < C' ∧ 0 < C_m ∧
      ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ ≤ 1 → 0 ≤ ε₂ → ε₂ ≤ C' * ε₁ ^ 672 →
        ∃ D : ℝ, ∀ (m : ℕ), (m : ℝ) > C_m / ε₁ ^ 12 →
          ∀ (n : ℕ) (ψ : QubitState n), ‖ψ‖ = 1 →
            (stabilizerFidelity ψ ≥ ε₁ → bellTesterAcceptProb ψ m D > 2 / 3) ∧
            (stabilizerFidelity ψ ≤ ε₂ → bellTesterAcceptProb ψ m D < 1 / 3) := by
  let C : ℝ := fidelitySandwichConst
  have hC : 0 < C := fidelitySandwichConst_pos
  refine ⟨C / 2 ^ 112, 72 * Real.log 6, by positivity,
    mul_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  intro ε₁ ε₂ hε₁_pos hε₁_le1 hε₂_nn hgap
  let D₁ : ℝ := ε₁ ^ 6
  let D₂ : ℝ := (ε₂ / C) ^ ((1 : ℝ) / 112)
  let D : ℝ := (D₁ + D₂) / 2
  have hD₁_pos : 0 < D₁ := by positivity
  have hD₂_le : D₂ ≤ (1 / 2) * D₁ := by
    have hdiv : ε₂ / C ≤ (ε₁ ^ 6 / 2) ^ 112 := by
      rw [div_le_iff₀ hC]
      have heq : (ε₁ ^ 6 / 2) ^ 112 * C = (C / 2 ^ 112) * ε₁ ^ 672 := by ring
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 112)
    have hpow : ((ε₁ ^ 6 / 2) ^ (112 : ℕ)) ^ ((1 : ℝ) / 112) = (1 / 2) * D₁ := by
      rw [← Real.rpow_natCast (ε₁ ^ 6 / 2) 112, ← Real.rpow_mul (by positivity)]
      norm_num [D₁]; ring
    exact hr.trans_eq hpow
  have hgap_D : D₁ - D₂ ≥ (1 / 2) * D₁ := by linarith
  have hD_diff_pos : 0 < D₁ - D₂ := by linarith
  refine ⟨D, fun m hm n ψ hψ ↦ ?_⟩
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num : (1 : ℝ) < 6)
  have hm_pos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm_nat_pos : 0 < m := Nat.cast_pos.mp hm_pos
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := by
    have : Nonempty (Fin m) := ⟨⟨0, hm_nat_pos⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨hp_ge, hp_le⟩ := bellAcceptProb_mem_Icc hψ
  have hp0 : ∀ _i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ bellAcceptProb ψ := fun _ _ ↦ by linarith
  have hp1 : ∀ _i ∈ (Finset.univ : Finset (Fin m)), bellAcceptProb ψ ≤ 1 := fun _ _ ↦ hp_le
  have hμ_eq : (∑ _i : Fin m, bellAcceptProb ψ) = (m : ℝ) * bellAcceptProb ψ := by simp
  have hδ_pos : 0 < (m : ℝ) * (D₁ - D₂) / 4 := by positivity
  have hexp_lt : Real.exp (-2 * ((m : ℝ) * (D₁ - D₂) / 4) ^ 2 / (m : ℝ)) < 1 / 3 := by
    have h1 : (m : ℝ) * ε₁ ^ 12 > 72 * Real.log 6 := by
      have hmul := mul_lt_mul_of_pos_right hm (by positivity : 0 < ε₁ ^ 12)
      rwa [div_mul_cancel₀ _ (by positivity : ε₁ ^ 12 ≠ 0)] at hmul
    have hsq : ((1 / 2) * D₁) ^ 2 ≤ (D₁ - D₂) ^ 2 :=
      sq_le_sq' (by linarith) hgap_D
    have h2 : (m : ℝ) * ε₁ ^ 12 / 32 ≤ 2 * ((m : ℝ) * (D₁ - D₂) / 4) ^ 2 / (m : ℝ) := by
      have heq1 : 2 * ((m : ℝ) * (D₁ - D₂) / 4) ^ 2 / (m : ℝ) = (m : ℝ) * (D₁ - D₂) ^ 2 / 8 := by
        field_simp [hm_pos.ne']; ring
      have heq2 : (m : ℝ) * ((1 / 2) * D₁) ^ 2 / 8 = (m : ℝ) * ε₁ ^ 12 / 32 := by
        simp only [D₁]; ring
      rw [heq1, ← heq2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hm_pos.le) (by norm_num)
    have h3 : -2 * ((m : ℝ) * (D₁ - D₂) / 4) ^ 2 / (m : ℝ) < -Real.log 6 := by
      have hneg : -2 * ((m : ℝ) * (D₁ - D₂) / 4) ^ 2 / (m : ℝ) =
          -(2 * ((m : ℝ) * (D₁ - D₂) / 4) ^ 2 / (m : ℝ)) := by ring
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 6)]
    have hlt := Real.exp_lt_exp.mpr h3
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 6)] at hlt
    linarith
  obtain ⟨hsand_lo, hsand_hi⟩ := fidelity_sandwich_explicit hψ
  constructor
  · intro hfid
    have hγ_ge_D₁ : weylExpect ψ ≥ D₁ := by
      have h1 : ε₁ ≤ (weylExpect ψ) ^ ((1 : ℝ) / 6) := hfid.trans hsand_hi
      have hpow := pow_le_pow_left₀ hε₁_pos.le h1 6
      have hr : ((weylExpect ψ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = weylExpect ψ := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (weylExpect_nonneg ψ)]
        norm_num
      exact hpow.trans_eq hr
    have hcompl : bellTesterAcceptProb ψ m D +
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter
          (fun S ↦ ¬ (bellEmpiricalEst m S ≥ D)),
          bernoulliSubsetWeight Finset.univ (fun _ ↦ bellAcceptProb ψ) S) = 1 := by
      unfold bellTesterAcceptProb
      rw [Finset.sum_filter_add_sum_filter_not, sum_bernoulliSubsetWeight_eq_one]
    have hsub : (Finset.univ : Finset (Fin m)).powerset.filter
        (fun S ↦ ¬ (bellEmpiricalEst m S ≥ D)) ⊆
        (Finset.univ : Finset (Fin m)).powerset.filter
        (fun S ↦ (S.card : ℝ) ≤ (∑ _i : Fin m, bellAcceptProb ψ) - (m : ℝ) * (D₁ - D₂) / 4) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hlt⟩
      refine Finset.mem_filter.mpr ⟨hSp, ?_⟩
      have hlt' : bellEmpiricalEst m S < D := lt_of_not_ge hlt
      rw [bellEmpiricalEst_eq, div_lt_iff₀ hm_pos] at hlt'
      rw [hμ_eq, bellAcceptProb_eq hψ]
      have : (m : ℝ) * D₁ ≤ (m : ℝ) * weylExpect ψ := mul_le_mul_of_nonneg_left hγ_ge_D₁ hm_pos.le
      simp only [D] at hlt'
      linarith
    have hfail : (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter
        (fun S ↦ ¬ (bellEmpiricalEst m S ≥ D)),
        bernoulliSubsetWeight Finset.univ (fun _ ↦ bellAcceptProb ψ) S) ≤
        Real.exp (-2 * ((m : ℝ) * (D₁ - D₂) / 4) ^ 2 / (m : ℝ)) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦
        bernoulliSubsetWeight_nonneg hp0 hp1 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      have h2 := bernoulliSubset_hoeffding_lower huniv_ne hp0 hp1 hδ_pos.le
      simpa only [Finset.card_univ, Fintype.card_fin] using h1.trans h2
    linarith
  · intro hfid
    have hγ_le_D₂ : weylExpect ψ ≤ D₂ := by
      have h1 : C * (weylExpect ψ) ^ 112 ≤ ε₂ := hsand_lo.trans hfid
      have hdiv : (weylExpect ψ) ^ 112 ≤ ε₂ / C := (le_div_iff₀' hC).mpr h1
      have hr := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 112)
      have hl : ((weylExpect ψ) ^ (112 : ℕ)) ^ ((1 : ℝ) / 112) = weylExpect ψ := by
        rw [← Real.rpow_natCast _ 112, ← Real.rpow_mul (weylExpect_nonneg ψ)]
        norm_num
      exact hl ▸ hr
    have hsub : (Finset.univ : Finset (Fin m)).powerset.filter
        (fun S ↦ bellEmpiricalEst m S ≥ D) ⊆
        (Finset.univ : Finset (Fin m)).powerset.filter
        (fun S ↦ (S.card : ℝ) ≥ (∑ _i : Fin m, bellAcceptProb ψ) + (m : ℝ) * (D₁ - D₂) / 4) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hge⟩
      refine Finset.mem_filter.mpr ⟨hSp, ?_⟩
      rw [bellEmpiricalEst_eq, ge_iff_le, le_div_iff₀ hm_pos] at hge
      rw [hμ_eq, bellAcceptProb_eq hψ]
      have : (m : ℝ) * weylExpect ψ ≤ (m : ℝ) * D₂ := mul_le_mul_of_nonneg_left hγ_le_D₂ hm_pos.le
      simp only [D] at hge
      linarith
    have hacc : bellTesterAcceptProb ψ m D ≤
        Real.exp (-2 * ((m : ℝ) * (D₁ - D₂) / 4) ^ 2 / (m : ℝ)) := by
      unfold bellTesterAcceptProb
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦
        bernoulliSubsetWeight_nonneg hp0 hp1 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      have h2 := bernoulliSubset_hoeffding_upper huniv_ne hp0 hp1 hδ_pos.le
      simpa only [Finset.card_univ, Fintype.card_fin] using h1.trans h2
    exact lt_of_le_of_lt hacc hexp_lt

/-- Compiling arithmetic witness for the `log(3)` vs. `log(6)` constant note in the proof of
Theorem 1 (`main.tex:812`): `2 exp(-log 3) = 2/3` whereas `2 exp(-log 6) = 1/3`. -/
theorem theorem_one_log_factor_witness :
    2 * Real.exp (-Real.log 3) = 2 / 3 ∧ 2 * Real.exp (-Real.log 6) = 1 / 3 := by
  constructor <;> rw [Real.exp_neg, Real.exp_log (by norm_num)] <;> norm_num

end TolerantTester

section NonVacuityWitnesses

/-- Concrete non-degenerate stabilizer witness (`|0⟩` on 1 qubit): unit norm, stabilizer state,
`weylExpect = 1`, `stabilizerFidelity = 1`, and `bellAcceptProb = 1`. -/
theorem basisZeroState_one_witness :
    ‖basisZeroState 1‖ = 1 ∧ IsStabilizerState (basisZeroState 1) ∧
      weylExpect (basisZeroState 1) = 1 ∧ stabilizerFidelity (basisZeroState 1) = 1 ∧
      bellAcceptProb (basisZeroState 1) = 1 := by
  have hstab : IsStabilizerState (basisZeroState 1) := isStabilizerState_basisZero 1
  have hnorm : ‖basisZeroState 1‖ = 1 := hstab.1
  have hfid : stabilizerFidelity (basisZeroState 1) = 1 := by
    refine le_antisymm (stabilizerFidelity_le_one hnorm) ?_
    have hge := norm_inner_sq_le_stabilizerFidelity (basisZeroState 1) hstab
    have hself : ‖⟪basisZeroState 1, basisZeroState 1⟫_ℂ‖ ^ 2 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
    linarith
  have hweyl : weylExpect (basisZeroState 1) = 1 := by
    refine le_antisymm (weylExpect_le_one hnorm) ?_
    have hhi := stabilizerFidelity_le_weylExpect_rpow (basisZeroState 1)
    rw [hfid] at hhi
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hhi 6
    rw [one_pow, ← Real.rpow_natCast _ 6, ← Real.rpow_mul (weylExpect_nonneg _)] at hpow
    simpa using hpow
  have hbell : bellAcceptProb (basisZeroState 1) = 1 := by
    rw [bellAcceptProb_eq hnorm, hweyl]; norm_num
  exact ⟨hnorm, hstab, hweyl, hfid, hbell⟩

/-- The 1-qubit magic state `|T⟩ = (1/√2)|0⟩ + ((1 + i)/2)|1⟩` (`|0⟩ + e^{iπ/4}|1⟩` up to `1/√2`),
providing a concrete non-stabilizer witness with `0 < weylExpect |T⟩ = 5/8 < 1` and
`stabilizerFidelity |T⟩ < 1`. -/
@[expose] def magicTState : QubitState 1 :=
  WithLp.toLp 2 fun u : Fin 1 → ZMod 2 ↦
    if u 0 = 0 then ((Real.sqrt 2)⁻¹ : ℂ) else (1 + Complex.I) / 2

theorem magicTState_witness :
    ‖magicTState‖ = 1 ∧ weylExpect magicTState = 5 / 8 ∧
      stabilizerFidelity magicTState < 1 ∧ ¬ IsStabilizerState magicTState ∧
      bellAcceptProb magicTState = 13 / 16 := by
  have hnorm_sq : ‖magicTState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ u : Fin 1 → ZMod 2, ‖magicTState.ofLp u‖ ^ 2) =
        ‖magicTState.ofLp (fun _ ↦ 0)‖ ^ 2 + ‖magicTState.ofLp (fun _ ↦ 1)‖ ^ 2 := by
      let e : (Fin 1 → ZMod 2) ≃ ZMod 2 := Equiv.funUnique (Fin 1) (ZMod 2)
      rw [Fintype.sum_equiv e _ (fun a : ZMod 2 ↦ ‖magicTState.ofLp (fun _ ↦ a)‖ ^ 2) (fun u ↦ by
        have hu : (fun _ : Fin 1 ↦ e u) = u := funext fun i ↦ by fin_cases i; rfl
        rw [hu])]
      have h2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [h2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rw [hsum]
    have h0 : ‖magicTState.ofLp (fun _ ↦ 0)‖ ^ 2 = 1 / 2 := by
      simp only [magicTState, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        one_div]
    have h1 : ‖magicTState.ofLp (fun _ ↦ 1)‖ ^ 2 = 1 / 2 := by
      simp only [magicTState, one_ne_zero, ↓reduceIte]
      rw [← Complex.normSq_eq_norm_sq, map_div₀]
      simp [Complex.normSq_apply]
      norm_num
    rw [h0, h1]; norm_num
  have hnorm : ‖magicTState‖ = 1 := by
    nlinarith [norm_nonneg magicTState]
  -- Compute the four 1-qubit Weyl expectations directly: `I ↦ 1, Z ↦ 0, X ↦ 1/√2, Y ↦ 1/√2`.
  have hweyl_eval : ∀ a b : ZMod 2,
      weylExp magicTState (fun _ ↦ a, fun _ ↦ b) =
        match a, b with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => (Real.sqrt 2)⁻¹
        | 1, 1 => (Real.sqrt 2)⁻¹ := by
    intro a b
    have hsum_inner : ⟪magicTState, weylAction (fun _ ↦ a, fun _ ↦ b) magicTState⟫_ℂ =
        ∑ u : ZMod 2, (∑ v : ZMod 2,
          weylMatrix (n := 1) (fun _ ↦ a, fun _ ↦ b) (fun _ ↦ u) (fun _ ↦ v) *
            magicTState.ofLp (fun _ ↦ v)) * star (magicTState.ofLp (fun _ ↦ u)) := by
      rw [inner_weylAction_eq_sum]
      let e : (Fin 1 → ZMod 2) ≃ ZMod 2 := Equiv.funUnique (Fin 1) (ZMod 2)
      refine Fintype.sum_equiv e _ _ fun u ↦ ?_
      have hu : (fun _ : Fin 1 ↦ e u) = u := by ext i; fin_cases i; rfl
      rw [hu]; congr 1
      refine Fintype.sum_equiv e _ _ fun v ↦ ?_
      have hv : (fun _ : Fin 1 ↦ e v) = v := by ext i; fin_cases i; rfl
      rw [hv]
    have h2u : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have hmat : ∀ u v : ZMod 2,
        weylMatrix (n := 1) (fun _ ↦ a, fun _ ↦ b) (fun _ ↦ u) (fun _ ↦ v) =
          if u = v + a then Complex.I ^ (a.val * b.val) * (-1 : ℂ) ^ (b * v).val else 0 := by
      intro u v
      simp only [weylMatrix_apply, zmod2HammingDot_fin_one, zmod2Dot_fin_one]
      have hiff : ((fun _ : Fin 1 ↦ u) = (fun _ ↦ v) + (fun _ ↦ a)) ↔ u = v + a := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; ext i; exact h
      by_cases huv : u = v + a
      · rw [ite_eq_left (hiff.mpr huv), ite_eq_left huv]
      · rw [ite_eq_right (fun h ↦ huv (hiff.mp h)), ite_eq_right huv]
    have hre : weylExp magicTState (fun _ ↦ a, fun _ ↦ b) =
        (∑ u : ZMod 2, (∑ v : ZMod 2,
          (if u = v + a then Complex.I ^ (a.val * b.val) * (-1 : ℂ) ^ (b * v).val else 0) *
            magicTState.ofLp (fun _ ↦ v)) * star (magicTState.ofLp (fun _ ↦ u))).re := by
      rw [weylExp_eq_re_inner, hsum_inner]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hmat u v]
    rw [hre, h2u]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrt_half : Real.sqrt 2 * (1 / 2) = (Real.sqrt 2)⁻¹ := by
      field_simp [hrt_pos.ne']; linarith
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
    · simp [magicTState, h01, h10]; linarith
    · simp [magicTState, h01, h10, hval1]; linarith
    · simp [magicTState, h11, h01, h10, hval1]; linarith [hrt_half]
    · simp [magicTState, h11, h01, h10, hval1]; linarith [hrt_half]
  have hweyl : weylExpect magicTState = 5 / 8 := by
    rw [weylExpect_eq_sum_sixth_pow]
    let e : PhaseSpace 1 ≃ ZMod 2 × ZMod 2 :=
      (Equiv.funUnique (Fin 1) (ZMod 2)).prodCongr (Equiv.funUnique (Fin 1) (ZMod 2))
    have hsum : (∑ z : PhaseSpace 1, (weylExp magicTState z) ^ 6) =
        ∑ p : ZMod 2 × ZMod 2, (weylExp magicTState (fun _ ↦ p.1, fun _ ↦ p.2)) ^ 6 :=
      Fintype.sum_equiv e _ _ fun z ↦ by
        congr 2
        exact Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ by fin_cases i; rfl)
    rw [hsum, Fintype.sum_prod_type]
    have h2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [h2]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), hweyl_eval]
    have h6 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 6 = 1 / 8 := by
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc ((Real.sqrt 2)⁻¹ : ℝ) ^ 6 = (((Real.sqrt 2) ^ 2) ^ 3)⁻¹ := by ring
        _ = 1 / 8 := by rw [hsq]; norm_num
    rw [h6]; norm_num
  have hfid_lt : stabilizerFidelity magicTState < 1 := by
    have hhi := stabilizerFidelity_le_weylExpect_rpow magicTState
    rw [hweyl] at hhi
    have hlt : ((5 / 8 : ℝ)) ^ ((1 : ℝ) / 6) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    exact lt_of_le_of_lt hhi hlt
  have hnot_stab : ¬ IsStabilizerState magicTState := by
    intro hstab
    have hge := norm_inner_sq_le_stabilizerFidelity magicTState hstab
    have hself : ‖⟪magicTState, magicTState⟫_ℂ‖ ^ 2 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
    linarith
  have hbell : bellAcceptProb magicTState = 13 / 16 := by
    rw [bellAcceptProb_eq hnorm, hweyl]; norm_num
  exact ⟨hnorm, hweyl, hfid_lt, hnot_stab, hbell⟩

/-- Joint non-vacuity witness for `exists_nearly_linear_subset_explicit` and
`tol_test_main_explicit` at `n = 21`, `ψ = basisZeroState 21`, `γ = 1`. -/
theorem tol_test_main_joint_witness :
    ‖basisZeroState 21‖ = 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      weylExpect (basisZeroState 21) ≥ 1 ∧
      (2 : ℝ) ^ (21 : ℕ) ≥ 120000 * Real.log (1000 / 1) / (1 : ℝ) ^ 3 := by
  have hstab : IsStabilizerState (basisZeroState 21) := isStabilizerState_basisZero 21
  have hnorm : ‖basisZeroState 21‖ = 1 := hstab.1
  have hfid : stabilizerFidelity (basisZeroState 21) = 1 := by
    refine le_antisymm (stabilizerFidelity_le_one hnorm) ?_
    have hge := norm_inner_sq_le_stabilizerFidelity (basisZeroState 21) hstab
    have hself : ‖⟪basisZeroState 21, basisZeroState 21⟫_ℂ‖ ^ 2 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
    linarith
  have hweyl : weylExpect (basisZeroState 21) = 1 := by
    refine le_antisymm (weylExpect_le_one hnorm) ?_
    have hhi := stabilizerFidelity_le_weylExpect_rpow (basisZeroState 21)
    rw [hfid] at hhi
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hhi 6
    rw [one_pow, ← Real.rpow_natCast _ 6, ← Real.rpow_mul (weylExpect_nonneg _)] at hpow
    simpa using hpow
  have hlog : Real.log 1000 < 10 := by
    have h1 : (1000 : ℝ) < Real.exp 10 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
      rw [← Real.exp_nat_mul] at h10
      norm_num at h10 ⊢
      linarith
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 1000) h1
    rwa [Real.log_exp] at this
  refine ⟨hnorm, by norm_num, le_rfl, by linarith, ?_⟩
  simp only [div_one, one_pow]
  norm_num
  linarith

end NonVacuityWitnesses

end Papers.arxiv_2410_21811
