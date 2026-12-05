module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12006.LinkingGeometry
public import Papers.arxiv_2402_12006.PalaisSmale
public import Papers.arxiv_2402_12006.SpectralBasis

import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Main Multiplicity Theorems for the Fractional Schrödinger–Bessel System

This module proves Lemma 3.5 and Theorems 1.1–1.3
(`\label{maintheorem1}`–`\label{maintheorem3}`) of Shen, Squassina, and Zeng
(`arXiv:2402.12006`), together with concrete intended-domain inhabitation witnesses showing that
`(H₁)`–`(H₅)` are jointly satisfied under standard Lean axioms.

## Strategy

1. Transport the Euler–Lagrange functional `φ` from `Hs s` equipped with the spectral norm
   `specNorm s V` along `T.symm = (sqrtAbsFormOperatorCLE hV).symm` to `Φ x = φ (T.symm x)` on
   `(Hs s, ‖·‖)`.
2. Verify all hypotheses of `improvedFountainTheorem` for `Φ` and the `FountainSplitting`
   `(P, Q, e, Y, Z, f)` from `exists_fountainSplitting`: `C¹` smoothness, evenness, `(PS)_c`
   via `isPalaisSmaleAt_energyFunctional`, weak sequential continuity of `Φ'` via
   `tendsto_energyDeriv_of_weak`, `τ`-upper semicontinuity via
   `tendsto_toWeakSpace_of_isBounded_of_tauNorm`, `tendsto_nonlocalFunctional_of_weak`,
   `tendsto_nonlinFunctional_of_weak`, and `le_neg_half_specNorm_sq_of_weak`, and linking
   conditions `(A₁)`–`(A₄)` via `bddAbove_energyFunctional_submodule_specBall`,
   `exists_linking_radii_energyFunctional_of_forall`, and
   `exists_energyFunctional_le_of_posProj_lt`.
3. Extract an injective, strictly norm-divergent sequence of nontrivial critical points
   (`Lemma 3.5`), pair each with `φ_{u_n} = phiOf u_n` via `isWeakSolutionSystem_iff_fderiv_eq_zero`
   to prove Theorems 1.1–1.3 (`0 < t`, generalizing `0 < t < 1`), and verify joint non-vacuity of
   `(H₁)`–`(H₅)` with `V ≡ 1`, `K(x) = exp (-‖x‖)`, and `g(x) = ±exp (-‖x‖)`.

## Main declarations

* `Papers.arxiv_2402_12006.exists_unbounded_critPoints_energyFunctional`: Lemma 3.5, infinitely
  many nontrivial critical points of `φ` with `‖u_n‖ → +∞`.
* `Papers.arxiv_2402_12006.exists_unbounded_weakSolutions_sublinear`: Theorem 1.1, multiplicity
  under `(H₁)`–`(H₃)`.
* `Papers.arxiv_2402_12006.exists_unbounded_weakSolutions_subquadraticNeg`: Theorem 1.2,
  multiplicity under `(H₁)`–`(H₂)` and `(H₄)`.
* `Papers.arxiv_2402_12006.exists_unbounded_weakSolutions_superquadraticPos`: Theorem 1.3,
  multiplicity under `(H₁)`–`(H₂)` and `(H₅)`.
* `Papers.arxiv_2402_12006.hasSpectralGapPotential_one`,
  `Papers.arxiv_2402_12006.hasCouplingWeight_exp_neg_norm`,
  `Papers.arxiv_2402_12006.exists_weakSolutions_concrete_sublinear`,
  `Papers.arxiv_2402_12006.exists_weakSolutions_concrete_subquadraticNeg`,
  `Papers.arxiv_2402_12006.exists_weakSolutions_concrete_superquadraticPos`:
  intended-domain joint non-vacuity lemmas for `(H₁)`–`(H₅)`.

## Source correspondence

* `LMX24.tex`:
  * Theorem 1.1 (`\label{maintheorem1}`, lines 374–386):
    `exists_unbounded_weakSolutions_sublinear` (for all `0 < t`, generalizing `0 < t < 1`).
  * Theorem 1.2 (`\label{maintheorem2}`, lines 388–400):
    `exists_unbounded_weakSolutions_subquadraticNeg` (for all `0 < t`, generalizing `0 < t < 1`).
  * Theorem 1.3 (`\label{maintheorem3}`, lines 402–415):
    `exists_unbounded_weakSolutions_superquadraticPos` (for all `0 < t`, generalizing `0 < t < 1`).
  * Lemma 3.5 (`\label{solution}`, lines 1061–1079):
    `exists_unbounded_critPoints_energyFunctional`.

## Formalization Notes

None in this module; see `Papers/arxiv_2402_12006/Errata.lean` for Definition 2.1(2).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2402_12006

/-! ### Helper Lemmas for Transport Along `|L|^{1/2}` -/

section TransportHelpers

private lemma tendsto_toWeakSpace_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {x : ℕ → E} {x₀ : E}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ F (A (x n))) atTop (𝓝 (toWeakSpace ℝ F (A x₀))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
  intro L
  simpa only [ContinuousLinearMap.comp_apply] using hw (L.comp A)

private lemma hasFDerivAt_pullback_energyFunctional {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasSubcritNonlinWeight s q g) (x : Hs s) :
    HasFDerivAt
      (fun y : Hs s ↦ energyFunctional hs₀ hs₁ ht₀ V hK q g ((sqrtAbsFormOperatorCLE hV).symm y))
      ((energyDerivCLM hs₀ hs₁ ht₀ V hK hq ((sqrtAbsFormOperatorCLE hV).symm x)).comp
        ((sqrtAbsFormOperatorCLE hV).symm : Hs s →L[ℝ] Hs s))
      x :=
  (hasFDerivAt_energyFunctional hs₀ hs₁ ht₀ hV hK hq
    ((sqrtAbsFormOperatorCLE hV).symm x)).comp x
    ((sqrtAbsFormOperatorCLE hV).symm : Hs s →L[ℝ] Hs s).hasFDerivAt

private lemma fderiv_pullback_comp_cle {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasSubcritNonlinWeight s q g) (x : Hs s) :
    (fderiv ℝ (fun y : Hs s ↦
        energyFunctional hs₀ hs₁ ht₀ V hK q g ((sqrtAbsFormOperatorCLE hV).symm y)) x).comp
        ((sqrtAbsFormOperatorCLE hV : Hs s ≃L[ℝ] Hs s) : Hs s →L[ℝ] Hs s) =
      fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) ((sqrtAbsFormOperatorCLE hV).symm x) := by
  let T := sqrtAbsFormOperatorCLE hV
  rw [(hasFDerivAt_pullback_energyFunctional hs₀ hs₁ ht₀ hV hK hq x).fderiv,
    (hasFDerivAt_energyFunctional hs₀ hs₁ ht₀ hV hK hq (T.symm x)).fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, T,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma map_negProj_range_symm {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) :
    (LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s)).map
        ((sqrtAbsFormOperatorCLE hV).symm : Hs s →ₗ[ℝ] Hs s) =
      LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) := by
  ext u
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨w, hw⟩, rfl⟩
    refine ⟨(sqrtAbsFormOperatorCLE hV).symm w, ?_⟩
    change negProj s V ((sqrtAbsFormOperatorCLE hV).symm w) = (sqrtAbsFormOperatorCLE hV).symm y
    rw [negProj_sqrtAbsFormOperatorCLE_symm hV w]
    exact congrArg (sqrtAbsFormOperatorCLE hV).symm hw
  · rintro ⟨w, hw⟩
    refine ⟨negProj s V (sqrtAbsFormOperatorCLE hV w), LinearMap.mem_range_self _ _, ?_⟩
    change (sqrtAbsFormOperatorCLE hV).symm (negProj s V (sqrtAbsFormOperatorCLE hV w)) = u
    rw [← negProj_sqrtAbsFormOperatorCLE_symm hV, ContinuousLinearEquiv.symm_apply_apply]
    exact hw

private lemma image_pullback_eq {s : ℝ} {α : Type*} (T : Hs s ≃L[ℝ] Hs s) (φ : Hs s → α)
    {A B : Set (Hs s)} (hAB : ∀ x : Hs s, x ∈ A ↔ T.symm x ∈ B) :
    (fun x : Hs s ↦ φ (T.symm x)) '' A = φ '' B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨T.symm x, (hAB x).mp hx, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨T u, (hAB (T u)).mpr ?_, ?_⟩ <;> simp [hu]

private lemma exists_subseq_norm_strictMono {X : Type*} [NormedAddCommGroup X]
    {v : ℕ → X} (hv : Tendsto (fun k : ℕ ↦ ‖v k‖) atTop atTop) :
    ∃ σ : ℕ → ℕ, (∀ n : ℕ, 1 ≤ ‖v (σ n)‖) ∧
      (∀ m n : ℕ, m < n → ‖v (σ m)‖ < ‖v (σ n)‖) ∧
      Tendsto (fun n : ℕ ↦ ‖v (σ n)‖) atTop atTop := by
  have hstep : ∀ (k0 : ℕ) (B : ℝ), ∃ k : ℕ, k0 < k ∧ B ≤ ‖v k‖ := fun k0 B ↦ by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hv B
    exact ⟨max N (k0 + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self k0) (le_max_right _ _),
      hN _ (le_max_left _ _)⟩
  let next : ℕ → ℕ → ℕ := fun n prev ↦
    Classical.choose (hstep prev (max (‖v prev‖ + 1) ((n : ℝ) + 2)))
  let σ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 1)) next
  have hσ0 : 1 ≤ ‖v (σ 0)‖ := (Classical.choose_spec (hstep 0 1)).2
  have hσ_succ : ∀ n : ℕ,
      σ n < σ (n + 1) ∧ max (‖v (σ n)‖ + 1) ((n : ℝ) + 2) ≤ ‖v (σ (n + 1))‖ := fun n ↦
    Classical.choose_spec (hstep (σ n) (max (‖v (σ n)‖ + 1) ((n : ℝ) + 2)))
  have h1 : ∀ n : ℕ, 1 ≤ ‖v (σ n)‖ := fun n ↦ by
    induction n with
    | zero => exact hσ0
    | succ n ih => exact le_trans ih (le_trans (by linarith) (le_trans (le_max_left _ _)
        (hσ_succ n).2))
  have hstrict : StrictMono (fun n : ℕ ↦ ‖v (σ n)‖) :=
    strictMono_nat_of_lt_succ fun n ↦
      lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (hσ_succ n).2)
  have hlower : ∀ n : ℕ, (n : ℝ) + 1 ≤ ‖v (σ n)‖ := fun n ↦ by
    cases n with
    | zero => simpa using hσ0
    | succ n =>
      calc ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        _ ≤ max (‖v (σ n)‖ + 1) ((n : ℝ) + 2) := le_max_right _ _
        _ ≤ ‖v (σ (n + 1))‖ := (hσ_succ n).2
  have htend : Tendsto (fun n : ℕ ↦ ‖v (σ n)‖) atTop atTop :=
    tendsto_atTop_mono hlower (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨σ, h1, fun _ _ hmn ↦ hstrict hmn, htend⟩

end TransportHelpers

/-! ### Lemma 3.5: Infinitely Many Critical Points of `φ` -/

section MainMultiplicity

/-- **Lemma 3.5**: under `3/4 < s < 1`, `0 < t`, `(H₁)`–`(H₂)`, and any one
of `(H₃)`–`(H₅)`, the Euler–Lagrange functional `energyFunctional` possesses an infinite sequence
of pairwise distinct nontrivial critical points `{u_n} ⊂ H^s(ℝ³)` with
`lim_{n → ∞} ‖u_n‖_{H^s(ℝ³)} = +∞`. -/
theorem exists_unbounded_critPoints_energyFunctional {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g) :
    ∃ u : ℕ → Hs s,
      (∀ n : ℕ, u n ≠ 0) ∧
      Function.Injective u ∧
      (∀ n : ℕ, fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) (u n) = 0) ∧
      Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop := by
  have hs_pos : 0 < s := by linarith
  have hq_sub : HasSubcritNonlinWeight s q g := hq.hasSubcritNonlinWeight hs₀ hs₁
  obtain ⟨e, f, hsplit⟩ := exists_fountainSplitting hs_pos hV
  let T : Hs s ≃L[ℝ] Hs s := sqrtAbsFormOperatorCLE hV
  let P : Hs s →L[ℝ] Hs s := negProj s V
  let Q : Hs s →L[ℝ] Hs s := posProj s V
  let Y : Submodule ℝ (Hs s) := LinearMap.range (P : Hs s →ₗ[ℝ] Hs s)
  let Z : Submodule ℝ (Hs s) := LinearMap.range (Q : Hs s →ₗ[ℝ] Hs s)
  let Φ : Hs s → ℝ := fun x ↦ energyFunctional hs₀ hs₁ ht₀ V hK q g (T.symm x)
  have hΦ_cd : ContDiff ℝ 1 Φ :=
    (contDiff_energyFunctional hs₀ hs₁ ht₀ hV hK hq_sub).comp
      ((T.symm : Hs s →L[ℝ] Hs s).contDiff.of_le le_top)
  have hΦ_even : ∀ x : Hs s, Φ (-x) = Φ x := fun x ↦ by
    simp only [Φ, map_neg, energyFunctional_even]
  have hΦ_PS : ∀ c : ℝ, TauCeti.IsPalaisSmaleAt Φ c := fun c x hps ↦ by
    let u : ℕ → Hs s := fun n ↦ T.symm (x n)
    have hbd : ∀ n : ℕ, ‖fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) (u n)‖ ≤
        ‖fderiv ℝ Φ (x n)‖ * ‖(T : Hs s →L[ℝ] Hs s)‖ := fun n ↦ by
      change ‖fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) (T.symm (x n))‖ ≤
        ‖fderiv ℝ Φ (x n)‖ * ‖(T : Hs s →L[ℝ] Hs s)‖
      rw [← fderiv_pullback_comp_cle hs₀ hs₁ ht₀ hV hK hq_sub (x n)]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have hps_u : TauCeti.IsPalaisSmaleSeqAt (energyFunctional hs₀ hs₁ ht₀ V hK q g) c u :=
      ⟨hps.1, squeeze_zero (fun _ ↦ norm_nonneg _) hbd
        (by simpa only [zero_mul] using hps.2.mul_const ‖(T : Hs s →L[ℝ] Hs s)‖)⟩
    obtain ⟨u₀, σ, hσ, hlim⟩ :=
      isPalaisSmaleAt_energyFunctional hs₀ hs₁ ht₀ hV hK hq c u hps_u
    refine ⟨T u₀, σ, hσ, ?_⟩
    have hTlim := (T.continuous.tendsto u₀).comp hlim
    refine hTlim.congr fun n ↦ ?_
    simp [u, T]
  have hΦ_wsc : ∀ (x : ℕ → Hs s) (x₀ : Hs s),
      Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (x n)) atTop (𝓝 (toWeakSpace ℝ (Hs s) x₀)) →
        ∀ ψ : Hs s, Tendsto (fun n ↦ fderiv ℝ Φ (x n) ψ) atTop (𝓝 (fderiv ℝ Φ x₀ ψ)) := by
    intro x x₀ hw ψ
    have hw_u := tendsto_toWeakSpace_clm (T.symm : Hs s →L[ℝ] Hs s) hw
    have hev : ∀ y : Hs s,
        fderiv ℝ Φ y ψ = energyDeriv hs₀ hs₁ ht₀ V hK q g (T.symm y) (T.symm ψ) := fun y ↦ by
      rw [(hasFDerivAt_pullback_energyFunctional hs₀ hs₁ ht₀ hV hK hq_sub y).fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        energyDerivCLM_apply hs₀ hs₁ ht₀ hV.1.2 hK hq_sub]
    simp_rw [hev]
    exact tendsto_energyDeriv_of_weak hs₀ hs₁ ht₀ hV.1.2 hK hq_sub hw_u (T.symm ψ)
  have hΦ_tau_usc : ∀ (x : ℕ → Hs s) (x₀ : Hs s), Bornology.IsBounded (Set.range x) →
      Tendsto (fun n ↦ tauNorm P Q e (x n - x₀)) atTop (𝓝 0) →
        ∀ M : ℝ, (∀ n, M ≤ Φ (x n)) → M ≤ Φ x₀ := by
    intro x x₀ hx_bd htau M hM
    let u : ℕ → Hs s := fun n ↦ T.symm (x n)
    let u₀ : Hs s := T.symm x₀
    have hw_x : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (x n)) atTop
        (𝓝 (toWeakSpace ℝ (Hs s) x₀)) :=
      tendsto_toWeakSpace_of_isBounded_of_tauNorm hsplit hx_bd htau
    have hw_u : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
        (𝓝 (toWeakSpace ℝ (Hs s) u₀)) :=
      tendsto_toWeakSpace_clm (T.symm : Hs s →L[ℝ] Hs s) hw_x
    have hQ_norm : Tendsto (fun n ↦ ‖Q (x n) - Q x₀‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [← map_sub]
        exact (le_max_right _ _ : ‖Q (x n - x₀)‖ ≤ tauNorm P Q e (x n - x₀))) htau
    have hQ_u₀ : ‖Q x₀‖ = specNorm s V (Q u₀) := by
      change ‖Q x₀‖ = specNorm s V (Q (T.symm x₀))
      rw [posProj_sqrtAbsFormOperatorCLE_symm hV, specNorm_sqrtAbsFormOperatorCLE_symm hV]
    have hQ_spec : Tendsto (fun n ↦ specNorm s V (Q (u n))) atTop
        (𝓝 (specNorm s V (Q u₀))) := by
      have hsub : Tendsto (fun n ↦ ‖Q (x n)‖) atTop (𝓝 ‖Q x₀‖) :=
        (tendsto_iff_norm_sub_tendsto_zero.mpr hQ_norm).norm
      rw [← hQ_u₀]
      refine hsub.congr fun n ↦ ?_
      change ‖Q (x n)‖ = specNorm s V (Q (T.symm (x n)))
      rw [posProj_sqrtAbsFormOperatorCLE_symm hV, specNorm_sqrtAbsFormOperatorCLE_symm hV]
    have hQ_sq : Tendsto (fun n ↦ (1 / 2 : ℝ) * specNorm s V (Q (u n)) ^ 2) atTop
        (𝓝 ((1 / 2 : ℝ) * specNorm s V (Q u₀) ^ 2)) :=
      (hQ_spec.pow 2).const_mul (1 / 2 : ℝ)
    have hPsi : Tendsto (fun n ↦ (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK (u n)) atTop
        (𝓝 ((1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK u₀)) :=
      (tendsto_nonlocalFunctional_of_weak hs₀ hs₁ ht₀ hK hw_u).const_mul (1 / 4 : ℝ)
    have hG : Tendsto (fun n ↦ nonlinFunctional q g (u n)) atTop
        (𝓝 (nonlinFunctional q g u₀)) :=
      tendsto_nonlinFunctional_of_weak hs₀ hs₁ hq_sub hw_u
    let rem : Hs s → ℝ := fun w ↦
      (1 / 2 : ℝ) * specNorm s V (Q w) ^ 2 - (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK w -
        nonlinFunctional q g w
    have hrem : Tendsto (fun n ↦ rem (u n)) atTop (𝓝 (rem u₀)) :=
      (hQ_sq.sub hPsi).sub hG
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrem ε hε
    have hneg_tail : ∀ k : ℕ,
        M - (rem u₀ + ε) ≤ -(1 / 2 : ℝ) * specNorm s V (negProj s V (u (k + N))) ^ 2 := by
      intro k
      have hkN : N ≤ k + N := Nat.le_add_left N k
      have hrem_le : rem (u (k + N)) ≤ rem u₀ + ε := by
        have hd := Real.dist_eq (rem (u (k + N))) (rem u₀) ▸ hN (k + N) hkN
        linarith [(abs_lt.mp hd).2]
      have hMk :
          M ≤ rem (u (k + N)) - (1 / 2 : ℝ) * specNorm s V (negProj s V (u (k + N))) ^ 2 := by
        have hPhi := hM (k + N)
        dsimp only [Φ] at hPhi
        rw [energyFunctional_def] at hPhi
        dsimp only [rem, P, Q] at hPhi ⊢
        linarith
      linarith
    have hw_shift : Tendsto (fun k ↦ toWeakSpace ℝ (Hs s) (u (k + N))) atTop
        (𝓝 (toWeakSpace ℝ (Hs s) u₀)) :=
      hw_u.comp (tendsto_add_atTop_nat N)
    have hlim_neg := le_neg_half_specNorm_sq_of_weak V hw_shift hneg_tail
    have hΦ_eq : Φ x₀ = rem u₀ - (1 / 2 : ℝ) * specNorm s V (negProj s V u₀) ^ 2 := by
      dsimp only [Φ, u₀, rem, Q]
      rw [energyFunctional_def]
      ring
    linarith
  let F_seq : ℕ → Submodule ℝ (Hs s) := fun k ↦
    (fountainFinZ f (k + 1)).map (T.symm : Hs s →ₗ[ℝ] Hs s)
  let Z_seq : ℕ → Submodule ℝ (Hs s) := fun k ↦
    (fountainZ f k).map (T.symm : Hs s →ₗ[ℝ] Hs s)
  have hF_fin : ∀ k : ℕ, FiniteDimensional ℝ (F_seq k) := fun k ↦ by
    have _ : FiniteDimensional ℝ ↥(fountainFinZ f (k + 1)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range fun i : Fin (k + 1) ↦ (f i : Hs s))
    exact Module.Finite.map (fountainFinZ f (k + 1)) _
  have hF_sub : ∀ k : ℕ, F_seq k ≤ Z := by
    intro k u hu
    rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := fountainFinZ_le_Z f (k + 1) hx
    refine ⟨T.symm w, ?_⟩
    change Q (T.symm w) = T.symm x
    rw [posProj_sqrtAbsFormOperatorCLE_symm hV]
    exact congrArg T.symm hw
  have hZ_mono : ∀ k : ℕ, Z_seq (k + 1) ≤ Z_seq k := by
    intro k u hu
    rcases Submodule.mem_map.mp hu with ⟨z, ⟨hz_orth, hz_Z⟩, rfl⟩
    refine Submodule.mem_map.mpr ⟨z, ⟨(Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_, hz_Z⟩, rfl⟩
    have hw' : w ∈ fountainFinZ f (k + 1) := by
      rw [fountainFinZ_def] at hw ⊢
      refine Submodule.span_mono ?_ hw
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal hw' hz_orth
  have hZ_sub : ∀ k : ℕ, Z_seq k ≤ Z := by
    intro k u hu
    rcases Submodule.mem_map.mp hu with ⟨z, hz, rfl⟩
    obtain ⟨w, hw⟩ := hz.2
    refine ⟨T.symm w, ?_⟩
    change Q (T.symm w) = T.symm z
    rw [posProj_sqrtAbsFormOperatorCLE_symm hV]
    exact congrArg T.symm hw
  have hf_mem : ∀ k : ℕ, (f k : Hs s) ∈ fountainZ f k := fun k ↦ by
    refine ⟨(Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_, (f k).2⟩
    rw [fountainFinZ_def] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      change ⟪f i, f k⟫_ℝ = 0
      exact f.orthonormal.2 (Nat.ne_of_lt i.isLt)
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have hZ_ne : ∀ k : ℕ, ∃ z ∈ Z_seq k, z ≠ 0 := fun k ↦ by
    refine ⟨T.symm (f k : Hs s), Submodule.mem_map.mpr ⟨(f k : Hs s), hf_mem k, rfl⟩, ?_⟩
    intro h0
    have hfk0 : (f k : Hs s) = 0 := by
      have h1 := congrArg T h0
      simpa only [T, ContinuousLinearEquiv.apply_symm_apply, map_zero] using h1
    have hnorm : ‖(f k : Hs s)‖ = 1 := f.orthonormal.1 k
    rw [hfk0, norm_zero] at hnorm
    norm_num at hnorm
  have hZ_weak : ∀ z : ℕ → Hs s, (∀ k : ℕ, z k ∈ Z_seq k) →
      (∀ k : ℕ, specNorm s V (z k) = 1) →
      Tendsto (fun k ↦ toWeakSpace ℝ (Hs s) (z k)) atTop (𝓝 0) := by
    intro z hz_mem hz_norm
    let w : ℕ → Hs s := fun k ↦ T (z k)
    have hw_mem : ∀ k : ℕ, w k ∈ fountainZ f k := fun k ↦ by
      rcases Submodule.mem_map.mp (hz_mem k) with ⟨y, hy, hy_eq⟩
      dsimp only [w]
      rw [← hy_eq]
      change T (T.symm y) ∈ fountainZ f k
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    have hw_bd : ∃ M : ℝ, ∀ k : ℕ, ‖w k‖ ≤ M := ⟨1, fun k ↦ by
      dsimp only [w, T]
      rw [norm_sqrtAbsFormOperatorCLE hV, hz_norm k]⟩
    have hw_weak := tendsto_toWeakSpace_zero_of_mem_fountainZ hV hw_mem hw_bd
    rw [← map_zero (toWeakSpace ℝ (Hs s))] at hw_weak
    have hweak_z := tendsto_toWeakSpace_clm (T.symm : Hs s →L[ℝ] Hs s) hw_weak
    rw [map_zero, map_zero] at hweak_z
    refine hweak_z.congr fun k ↦ ?_
    dsimp only [w]
    exact ContinuousLinearEquiv.symm_apply_apply T (z k)
  obtain ⟨r, ρ, hr, hA2_all, hA3_all⟩ :=
    exists_linking_radii_energyFunctional_of_forall hs₀ hs₁ ht₀ hV hK hq
      F_seq hF_fin hF_sub Z_seq hZ_mono hZ_sub hZ_ne hZ_weak
  have hY_map : ∀ k : ℕ,
      (fountainY Y f (k + 1)).map (T.symm : Hs s →ₗ[ℝ] Hs s) = Y ⊔ F_seq k := fun k ↦ by
    rw [fountainY_def, Submodule.map_sup, map_negProj_range_symm hV]
  have hY_mem_iff : ∀ k (x : Hs s), x ∈ fountainY Y f (k + 1) ↔ T.symm x ∈ Y ⊔ F_seq k := by
    intro k x
    rw [← hY_map k, Submodule.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hy_eq⟩ ↦
      T.symm.injective hy_eq ▸ hy⟩
  have hZ_mem_iff : ∀ k (x : Hs s), x ∈ fountainZ f k ↔ T.symm x ∈ Z_seq k := by
    intro k x
    rw [Submodule.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hy_eq⟩ ↦
      T.symm.injective hy_eq ▸ hy⟩
  have hA1 : ∀ k, BddAbove (Φ '' {x : Hs s | x ∈ fountainY Y f (k + 1) ∧ ‖x‖ ≤ ρ k}) := by
    intro k
    rw [image_pullback_eq T (energyFunctional hs₀ hs₁ ht₀ V hK q g)
      (B := {u : Hs s | u ∈ Y ⊔ F_seq k ∧ specNorm s V u ≤ ρ k}) fun x ↦ by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hY_mem_iff k x,
          show ‖x‖ = specNorm s V (T.symm x) from
            (specNorm_sqrtAbsFormOperatorCLE_symm hV x).symm]]
    exact bddAbove_energyFunctional_submodule_specBall hs₀ hs₁ ht₀ hV hK hq (Y ⊔ F_seq k) (ρ k)
  have hA2 : ∀ k, ∃ a_k m_k : ℝ, a_k < m_k ∧
      (∀ x ∈ fountainY Y f (k + 1), ‖x‖ = ρ k → Φ x ≤ a_k) ∧
      (∀ z ∈ fountainZ f k, ‖z‖ ≤ r k → m_k ≤ Φ z) := by
    intro k
    obtain ⟨b, hb_lt, hb_le⟩ := hA2_all k
    have himg : (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
          {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z ≤ r k}) =
        (Φ '' {z : Hs s | z ∈ fountainZ f k ∧ ‖z‖ ≤ r k}) :=
      (image_pullback_eq T (energyFunctional hs₀ hs₁ ht₀ V hK q g) fun x ↦ by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hZ_mem_iff k x,
          show ‖x‖ = specNorm s V (T.symm x) from
            (specNorm_sqrtAbsFormOperatorCLE_symm hV x).symm]).symm
    let m_k : ℝ := sInf (Φ '' {z : Hs s | z ∈ fountainZ f k ∧ ‖z‖ ≤ r k})
    have hbdd_below : BddBelow (Φ '' {z : Hs s | z ∈ fountainZ f k ∧ ‖z‖ ≤ r k}) := by
      rw [← himg]
      exact bddBelow_energyFunctional_image_specBall hs₀ hs₁ ht₀ hV hK hq (Z_seq k : Set (Hs s))
        (r k)
    refine ⟨b, m_k, ?_, ?_, ?_⟩
    · simpa only [m_k, himg] using hb_lt
    · intro x hx_mem hx_norm
      have hu_mem : T.symm x ∈ Y ⊔ F_seq k := (hY_mem_iff k x).mp hx_mem
      have hu_norm : specNorm s V (T.symm x) = ρ k := by
        rw [specNorm_sqrtAbsFormOperatorCLE_symm hV, hx_norm]
      exact hb_le (T.symm x) hu_mem hu_norm
    · intro z hz_mem hz_norm
      exact csInf_le hbdd_below ⟨z, ⟨hz_mem, hz_norm⟩, rfl⟩
  have hA3 : Tendsto (fun k : ℕ ↦ sInf (Φ '' {z : Hs s | z ∈ fountainZ f k ∧ ‖z‖ = r k}))
      atTop atTop := by
    have heq : (fun k : ℕ ↦ sInf (Φ '' {z : Hs s | z ∈ fountainZ f k ∧ ‖z‖ = r k})) =
        fun k : ℕ ↦ sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
          {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = r k}) := by
      ext k
      congr 1
      exact image_pullback_eq T (energyFunctional hs₀ hs₁ ht₀ V hK q g) fun x ↦ by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hZ_mem_iff k x,
          show ‖x‖ = specNorm s V (T.symm x) from
            (specNorm_sqrtAbsFormOperatorCLE_symm hV x).symm]
    rw [heq]
    exact hA3_all
  have hA4 : ∀ σ : ℝ, 0 < σ → ∃ C_σ : ℝ, ∀ x : Hs s, tauNorm P Q e x < σ → Φ x ≤ C_σ := by
    intro σ hσ
    obtain ⟨C_σ, _, hC_σ⟩ := exists_energyFunctional_le_of_posProj_lt hs₀ hs₁ ht₀ hV hK hq hσ
    refine ⟨C_σ, fun x hx ↦ hC_σ (T.symm x) ?_⟩
    change specNorm s V (Q (T.symm x)) < σ
    rw [posProj_sqrtAbsFormOperatorCLE_symm hV, specNorm_sqrtAbsFormOperatorCLE_symm hV]
    exact (le_max_right _ _ : ‖Q x‖ ≤ tauNorm P Q e x).trans_lt hx
  obtain ⟨x, hx_crit, hx_tend⟩ := improvedFountainTheorem hsplit hΦ_cd hΦ_even hΦ_PS hΦ_wsc
    hΦ_tau_usc hr hA1 hA2 hA3 hA4
  let v : ℕ → Hs s := fun k ↦ T.symm (x k)
  have hv_crit : ∀ k : ℕ, fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) (v k) = 0 := fun k ↦ by
    dsimp only [v]
    rw [← fderiv_pullback_comp_cle hs₀ hs₁ ht₀ hV hK hq_sub (x k), hx_crit k,
      ContinuousLinearMap.zero_comp]
  have hv_tend : Tendsto (fun k ↦ ‖v k‖) atTop atTop := by
    obtain ⟨_, c₂, _, hc₂_pos, hc_equiv⟩ := exists_specNorm_equiv hV
    have hlower : ∀ k : ℕ, ‖x k‖ / c₂ ≤ ‖v k‖ := fun k ↦ by
      rw [div_le_iff₀ hc₂_pos]
      have hx_eq : ‖x k‖ = specNorm s V (v k) :=
        (specNorm_sqrtAbsFormOperatorCLE_symm hV (x k)).symm
      rw [hx_eq, mul_comm]
      exact (hc_equiv (v k)).2
    exact tendsto_atTop_mono hlower (hx_tend.atTop_div_const hc₂_pos)
  obtain ⟨σ, hσ_ge1, hσ_strict, hσ_tend⟩ := exists_subseq_norm_strictMono hv_tend
  refine ⟨fun n ↦ v (σ n), fun n ↦ ?_, fun m n hmn ↦ ?_, fun n ↦ hv_crit (σ n), hσ_tend⟩
  · intro h0
    dsimp only at h0
    have hle := hσ_ge1 n
    rw [h0, norm_zero] at hle
    linarith
  · by_contra hne
    dsimp only at hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have := hσ_strict m n hlt
      rw [hmn] at this
      exact (lt_self_iff_false _).mp this
    · exact absurd rfl hne
    · have := hσ_strict n m hgt
      rw [hmn] at this
      exact (lt_self_iff_false _).mp this

/-! ### Main Theorems 1.1, 1.2, and 1.3 -/

private lemma exists_unbounded_weakSolutions_of_assumption {s t q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g) :
    ∃ u : ℕ → Hs s,
      (∀ n : ℕ, u n ≠ 0) ∧
      Function.Injective u ∧
      (∀ n : ℕ, IsWeakSolutionSystem V K q g (u n) (phiOf hs₀ hs₁ ht₀ hK (u n))) ∧
      Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop := by
  have hq_sub := hq.hasSubcritNonlinWeight hs₀ hs₁
  obtain ⟨u, hu_ne, hu_inj, hu_crit, hu_tend⟩ :=
    exists_unbounded_critPoints_energyFunctional hs₀ hs₁ ht₀ hV hK hq
  refine ⟨u, hu_ne, hu_inj, fun n ↦ ?_, hu_tend⟩
  exact (isWeakSolutionSystem_iff_fderiv_eq_zero hs₀ hs₁ ht₀ hV hK hq_sub (u n)
    (phiOf hs₀ hs₁ ht₀ hK (u n))).mpr ⟨hu_crit n, rfl⟩

/-- **Theorem 1.1**: under `3/4 < s < 1`, `0 < t` (generalizing
`0 < t < 1`), `(H₁)` (`HasSpectralGapPotential`), `(H₂)` (`HasCouplingWeight`), and `(H₃)`
(`HasSublinearNonlinearity`), the coupled fractional Schrödinger–Bessel system
`\eqref{mainequation}` admits an infinite sequence of pairwise distinct nontrivial weak solutions
`{(u_n, φ_{u_n})} ⊂ H^s(ℝ³) × L^{t,2}(ℝ³)` satisfying `lim_{n → ∞} ‖u_n‖_{H^s(ℝ³)} = +∞`. -/
theorem exists_unbounded_weakSolutions_sublinear {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (h3 : HasSublinearNonlinearity s q g) :
    ∃ u : ℕ → Hs s,
      (∀ n : ℕ, u n ≠ 0) ∧
      Function.Injective u ∧
      (∀ n : ℕ, IsWeakSolutionSystem V K q g (u n) (phiOf hs₀ hs₁ ht₀ hK (u n))) ∧
      Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop :=
  exists_unbounded_weakSolutions_of_assumption hs₀ hs₁ ht₀ hV hK (Or.inl h3)

/-- **Theorem 1.2**: under `3/4 < s < 1`, `0 < t` (generalizing
`0 < t < 1`), `(H₁)`, `(H₂)`, and `(H₄)` (`HasSubquadraticNegNonlinearity`), the coupled fractional
Schrödinger–Bessel system `\eqref{mainequation}` admits an infinite sequence of pairwise distinct
nontrivial weak solutions `{(u_n, φ_{u_n})} ⊂ H^s(ℝ³) × L^{t,2}(ℝ³)` satisfying
`lim_{n → ∞} ‖u_n‖_{H^s(ℝ³)} = +∞`. -/
theorem exists_unbounded_weakSolutions_subquadraticNeg {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (h4 : HasSubquadraticNegNonlinearity s q g) :
    ∃ u : ℕ → Hs s,
      (∀ n : ℕ, u n ≠ 0) ∧
      Function.Injective u ∧
      (∀ n : ℕ, IsWeakSolutionSystem V K q g (u n) (phiOf hs₀ hs₁ ht₀ hK (u n))) ∧
      Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop :=
  exists_unbounded_weakSolutions_of_assumption hs₀ hs₁ ht₀ hV hK (Or.inr (Or.inl h4))

/-- **Theorem 1.3**: under `3/4 < s < 1`, `0 < t` (generalizing
`0 < t < 1`), `(H₁)`, `(H₂)`, and `(H₅)` (`HasSuperquadraticPosNonlinearity`), the coupled
fractional Schrödinger–Bessel system `\eqref{mainequation}` admits an infinite sequence of
pairwise distinct nontrivial weak solutions `{(u_n, φ_{u_n})} ⊂ H^s(ℝ³) × L^{t,2}(ℝ³)` satisfying
`lim_{n → ∞} ‖u_n‖_{H^s(ℝ³)} = +∞`. -/
theorem exists_unbounded_weakSolutions_superquadraticPos {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (h5 : HasSuperquadraticPosNonlinearity s q g) :
    ∃ u : ℕ → Hs s,
      (∀ n : ℕ, u n ≠ 0) ∧
      Function.Injective u ∧
      (∀ n : ℕ, IsWeakSolutionSystem V K q g (u n) (phiOf hs₀ hs₁ ht₀ hK (u n))) ∧
      Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop :=
  exists_unbounded_weakSolutions_of_assumption hs₀ hs₁ ht₀ hV hK (Or.inr (Or.inr h5))

end MainMultiplicity

/-! ### Intended-Domain Joint Non-Vacuity Witnesses for `(H₁)`–`(H₅)` -/

section NonVacuity

private lemma memLp_exp_neg_norm {p : ℝ} (hp : 0 < p) :
    MemLp (fun x : R3 ↦ Real.exp (-‖x‖)) (ENNReal.ofReal p) volume := by
  have hmeas : AEStronglyMeasurable (fun x : R3 ↦ Real.exp (-‖x‖)) volume :=
    (Real.continuous_exp.comp continuous_norm.neg).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  have heq : (fun x : R3 ↦ ‖Real.exp (-‖x‖)‖ ^ p) = fun x : R3 ↦ Real.exp (-(p * ‖x‖)) := by
    ext x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  rw [heq]
  exact TauCeti.integrable_exp_neg_mul_norm (volume : Measure R3) hp

private lemma memLp_top_exp_neg_norm :
    MemLp (fun x : R3 ↦ Real.exp (-‖x‖)) ⊤ volume := by
  refine memLp_top_of_bound (Real.continuous_exp.comp continuous_norm.neg).aestronglyMeasurable 1
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (norm_nonneg x)

/-- Concrete `(H₁)` witness: the constant potential `V ≡ 1` satisfies `HasSpectralGapPotential s V`
for every `s : ℝ`, with `formOperator s (fun _ ↦ 1) = 1`. -/
theorem formOperator_one (s : ℝ) :
    formOperator s (fun _ : R3 ↦ (1 : ℝ)) = 1 := by
  have hV_inf : MemLp (fun _ : R3 ↦ (1 : ℝ)) ⊤ volume :=
    memLp_top_of_bound continuous_const.aestronglyMeasurable 1 (.of_forall fun _ ↦ by norm_num)
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_formOperator hV_inf u v, formBilin_def, one_apply_eq_self,
    PaperLib.RealFracSobolev.inner_def, L2.inner_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- Concrete `(H₁)` witness: `V ≡ 1` satisfies `HasSpectralGapPotential s (fun _ ↦ 1)`. -/
theorem hasSpectralGapPotential_one (s : ℝ) :
    HasSpectralGapPotential s (fun _ : R3 ↦ (1 : ℝ)) := by
  refine ⟨⟨continuous_const, memLp_top_of_bound continuous_const.aestronglyMeasurable 1
    (.of_forall fun _ ↦ by norm_num)⟩, ?_⟩
  rw [formOperator_one s]
  exact (spectrum.zero_notMem_iff ℝ).mpr isUnit_one

/-- Concrete `(H₂)` witness: `K(x) = exp (-‖x‖)` satisfies `HasCouplingWeight s K` for all
`3/4 < s < 1`. -/
theorem hasCouplingWeight_exp_neg_norm {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) :
    HasCouplingWeight s (fun x : R3 ↦ Real.exp (-‖x‖)) :=
  ⟨memLp_exp_neg_norm (by linarith [three_lt_weightExp hs₀ hs₁]), memLp_top_exp_neg_norm,
    .of_forall fun _ ↦ Real.exp_pos _⟩

/-- Concrete `(H₃)` witness: `g(x) = exp (-‖x‖)` satisfies
`HasSublinearNonlinearity (4/5) (7/6) g`. -/
theorem hasSublinearNonlinearity_exp_neg_norm :
    HasSublinearNonlinearity (4 / 5) (7 / 6) (fun x : R3 ↦ Real.exp (-‖x‖)) := by
  refine ⟨by norm_num, by norm_num, memLp_exp_neg_norm ?_⟩
  have h1 := one_lt_nonlinExp (s := 4 / 5) (q := 7 / 6) (by norm_num) (by norm_num) (by norm_num)
    (by rw [critExp_def]; norm_num)
  linarith

/-- Concrete `(H₄)` witness: `g(x) = -exp (-‖x‖)` satisfies
`HasSubquadraticNegNonlinearity (4/5) (3/2) g`. -/
theorem hasSubquadraticNegNonlinearity_neg_exp_neg_norm :
    HasSubquadraticNegNonlinearity (4 / 5) (3 / 2) (fun x : R3 ↦ -Real.exp (-‖x‖)) := by
  refine ⟨by norm_num, by norm_num, (memLp_exp_neg_norm ?_).neg, .of_forall fun _ ↦ ?_⟩
  · have h1 := one_lt_nonlinExp (s := 4 / 5) (q := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by rw [critExp_def]; norm_num)
    linarith
  · exact neg_neg_of_pos (Real.exp_pos _)

/-- Concrete `(H₅)` witness: `g(x) = exp (-‖x‖)` satisfies
`HasSuperquadraticPosNonlinearity (4/5) 3 g`. -/
theorem hasSuperquadraticPosNonlinearity_exp_neg_norm :
    HasSuperquadraticPosNonlinearity (4 / 5) 3 (fun x : R3 ↦ Real.exp (-‖x‖)) := by
  have hcrit : (3 : ℝ) < critExp (4 / 5) := by rw [critExp_def]; norm_num
  refine ⟨by norm_num, hcrit, memLp_exp_neg_norm ?_, .of_forall fun _ ↦ Real.exp_pos _⟩
  linarith [one_lt_nonlinExp (s := 4 / 5) (q := 3) (by norm_num) (by norm_num) (by norm_num) hcrit]

/-- Joint non-vacuity of Theorem 1.1 (`exists_unbounded_weakSolutions_sublinear`) on a
non-degenerate intended-domain instance `(s = 4/5, t = 1/2, q = 7/6, V ≡ 1, K = g = exp (-‖·‖))`. -/
theorem exists_weakSolutions_concrete_sublinear :
    let V : R3 → ℝ := fun _ ↦ 1
    let K : R3 → ℝ := fun x ↦ Real.exp (-‖x‖)
    let g : R3 → ℝ := fun x ↦ Real.exp (-‖x‖)
    ∃ u : ℕ → Hs (4 / 5),
      (∀ n : ℕ, u n ≠ 0) ∧
      Function.Injective u ∧
      (∀ n : ℕ, IsWeakSolutionSystem V K (7 / 6) g (u n)
        (phiOf (by norm_num : (3 : ℝ) / 4 < 4 / 5) (by norm_num : (4 : ℝ) / 5 < 1)
          (by norm_num : (0 : ℝ) < 1 / 2)
          (hasCouplingWeight_exp_neg_norm (by norm_num) (by norm_num)) (u n))) ∧
      Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop :=
  exists_unbounded_weakSolutions_sublinear (by norm_num) (by norm_num) (by norm_num)
    (hasSpectralGapPotential_one (4 / 5))
    (hasCouplingWeight_exp_neg_norm (by norm_num) (by norm_num))
    hasSublinearNonlinearity_exp_neg_norm

/-- Joint non-vacuity of Theorem 1.2 (`exists_unbounded_weakSolutions_subquadraticNeg`) on a
non-degenerate intended-domain instance
`(s = 4/5, t = 1/2, q = 3/2, V ≡ 1, K = exp (-‖·‖), g = -exp (-‖·‖))`. -/
theorem exists_weakSolutions_concrete_subquadraticNeg :
    let V : R3 → ℝ := fun _ ↦ 1
    let K : R3 → ℝ := fun x ↦ Real.exp (-‖x‖)
    let g : R3 → ℝ := fun x ↦ -Real.exp (-‖x‖)
    ∃ u : ℕ → Hs (4 / 5),
      (∀ n : ℕ, u n ≠ 0) ∧
      Function.Injective u ∧
      (∀ n : ℕ, IsWeakSolutionSystem V K (3 / 2) g (u n)
        (phiOf (by norm_num : (3 : ℝ) / 4 < 4 / 5) (by norm_num : (4 : ℝ) / 5 < 1)
          (by norm_num : (0 : ℝ) < 1 / 2)
          (hasCouplingWeight_exp_neg_norm (by norm_num) (by norm_num)) (u n))) ∧
      Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop :=
  exists_unbounded_weakSolutions_subquadraticNeg (by norm_num) (by norm_num) (by norm_num)
    (hasSpectralGapPotential_one (4 / 5))
    (hasCouplingWeight_exp_neg_norm (by norm_num) (by norm_num))
    hasSubquadraticNegNonlinearity_neg_exp_neg_norm

/-- Joint non-vacuity of Theorem 1.3 (`exists_unbounded_weakSolutions_superquadraticPos`) on a
non-degenerate intended-domain instance `(s = 4/5, t = 1/2, q = 3, V ≡ 1, K = g = exp (-‖·‖))`. -/
theorem exists_weakSolutions_concrete_superquadraticPos :
    let V : R3 → ℝ := fun _ ↦ 1
    let K : R3 → ℝ := fun x ↦ Real.exp (-‖x‖)
    let g : R3 → ℝ := fun x ↦ Real.exp (-‖x‖)
    ∃ u : ℕ → Hs (4 / 5),
      (∀ n : ℕ, u n ≠ 0) ∧
      Function.Injective u ∧
      (∀ n : ℕ, IsWeakSolutionSystem V K 3 g (u n)
        (phiOf (by norm_num : (3 : ℝ) / 4 < 4 / 5) (by norm_num : (4 : ℝ) / 5 < 1)
          (by norm_num : (0 : ℝ) < 1 / 2)
          (hasCouplingWeight_exp_neg_norm (by norm_num) (by norm_num)) (u n))) ∧
      Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop :=
  exists_unbounded_weakSolutions_superquadraticPos (by norm_num) (by norm_num) (by norm_num)
    (hasSpectralGapPotential_one (4 / 5))
    (hasCouplingWeight_exp_neg_norm (by norm_num) (by norm_num))
    hasSuperquadraticPosNonlinearity_exp_neg_norm

end NonVacuity

end Papers.arxiv_2402_12006
