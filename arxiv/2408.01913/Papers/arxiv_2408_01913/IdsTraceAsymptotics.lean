module

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2408_01913.IdsInterlacing
public import Papers.arxiv_2408_01913.OperatorBridge
public import Papers.arxiv_2408_01913.ShnolTheorem

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Uniform Weyl–Weierstrass Functional Trace Convergence

This module formalizes the uniform-in-phase Weyl equidistribution and functional-trace Cauchy
convergence results on finite lattice boxes `latticeBoxFinset N`, bridging finite-volume
power traces of `qpHamiltonian` to `θ`-independent continuous functional traces
(`arXiv:2408.01913v1`).

## Main declarations

- `uniform_weyl_periodic_continuous`: uniform convergence of box averages of `1`-periodic
  continuous observables `g (θ + k · ω)` for Diophantine `ω`.
- `uniform_power_trace_tendsto`: uniform-in-`θ` convergence of normalized power traces
  `((#Λ_N)⁻¹ • (toSubMatrix (qpHamiltonian ... θ) Λ_N ^ m).trace)` to the `θ`-independent integral
  `∫ x in 0..1, opEntry (qpHamiltonian ... x ^ m) 0 0`.
- `uniform_functional_trace_cauchy`: uniform-in-`θ` Cauchy property of normalized continuous
  eigenvalue averages `(#Λ_N)⁻¹ * ∑ i, f (eigenvalues i)` via Weierstrass approximation.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 1.1.2 (`\eqref{ids}`,
lines 311–316) and Section 7.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Polynomial

/-! ### 1. Uniform Kronecker–Weyl Equidistribution on `latticeBoxFinset N` -/

section UniformWeylPeriodic

private lemma geom_sum_exp_bound_ids {β : ℝ} (hβ : Irrational β) {m : ℤ} (hm : m ≠ 0)
    (α : ℝ) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α + (k : ℝ) * β : ℝ) : ℂ))‖ ≤
      2 / ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) - 1‖ := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨l, hl⟩ := hz1
    have hre : (m : ℝ) * β = (l : ℝ) := by
      have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) * (β : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (l : ℂ) := by
        linear_combination hl
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact_mod_cast mul_left_cancel₀ h2piI hmul
    have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    apply hβ
    refine ⟨(l : ℚ) / (m : ℚ), ?_⟩
    push_cast
    exact (div_eq_iff hm0).2 (by linarith)
  have hz_norm : ‖z‖ = 1 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (β : ℂ) =
        ((2 * Real.pi * (m : ℝ) * β : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [z]
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hsum_eq : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α + (k : ℝ) * β : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α - (N : ℝ) * β : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range (2 * N + 1), z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ Int.toNat (k + N)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ) - (N : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hcast : ((Int.toNat (k + N) : ℕ) : ℝ) = (k : ℝ) + (N : ℝ) := by
        have hnn : 0 ≤ k + (N : ℤ) := by omega
        exact_mod_cast Int.toNat_of_nonneg hnn
      have hcastC : ((Int.toNat (k + N) : ℕ) : ℂ) = (k : ℂ) + (N : ℂ) := by
        exact_mod_cast hcast
      push_cast; rw [hcastC]; ring
  rw [hsum_eq, norm_mul]
  have hpre_norm :
      ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((α - (N : ℝ) * β : ℝ) : ℂ))‖ = 1 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((α - (N : ℝ) * β : ℝ) : ℂ) =
        ((2 * Real.pi * (m : ℝ) * (α - (N : ℝ) * β) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hpre_norm, one_mul, geom_sum_eq hz_ne_one, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖z ^ (2 * N + 1) - 1‖ ≤ ‖z ^ (2 * N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num

private lemma irrational_coord0_of_isDiophantine {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) : Irrational (ω ⟨0, hd⟩) := by
  classical
  rintro ⟨q, hq⟩
  let i₀ : Fin d := ⟨0, hd⟩
  let n : Fin d → ℤ := Pi.single i₀ (q.den : ℤ)
  have hn : n ≠ 0 := fun h0 ↦ q.den_nz <| by simpa [n] using congrFun h0 i₀
  have hωi₀ : ω i₀ = (q.num : ℝ) / (q.den : ℝ) := by
    change ω ⟨0, hd⟩ = _
    rw [← hq, Rat.cast_def]
  have hdot : dotOmega n ω = (q.num : ℝ) := by
    rw [dotOmega_def, Finset.sum_eq_single i₀
      (fun j _ hji ↦ by simp [n, Pi.single_eq_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    simp only [n, Pi.single_eq_same, Int.cast_natCast]
    rw [hωi₀]
    field_simp [Nat.cast_ne_zero.mpr q.den_nz]
  have hdio := ((isDiophantine_def τ γ ω).mp hω).2 n hn
  rw [hdot, torusRealNorm_int] at hdio
  linarith [div_pos hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) τ)]

private lemma uniform_weyl_fourier_mode {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ : ℝ,
      ‖(((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ : ℂ) *
        ∑ n ∈ latticeBoxFinset (d := d) N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((θ + dotOmega n ω : ℝ) : ℂ)) -
        (if k = 0 then (1 : ℂ) else 0)‖ < ε := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, fun N _ θ ↦ ?_⟩
    have hcard_pos : ((latticeBoxFinset (d := d) N).card : ℝ) ≠ 0 := by
      rw [card_latticeBoxFinset]; positivity
    have hsum : ∑ _n ∈ latticeBoxFinset (d := d) N, (1 : ℂ) =
        ((latticeBoxFinset (d := d) N).card : ℂ) := by
      simp
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte, hsum]
    have hinv : (((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ : ℂ) *
        ((latticeBoxFinset (d := d) N).card : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hcard_pos, Complex.ofReal_one]
    rw [hinv, sub_self, norm_zero]
    exact hε
  · have hirr := irrational_coord0_of_isDiophantine hd hγ hω
    let i₀ : Fin d := ⟨0, hd⟩
    let B : ℝ := 2 / ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω i₀ : ℂ)) - 1‖
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / ε)
    refine ⟨N₀, fun N hN θ ↦ ?_⟩
    simp only [hk0, ↓reduceIte, sub_zero]
    let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let Rest : Finset ({j : Fin d // j ≠ i₀} → ℤ) := Fintype.piFinset fun _ ↦ I
    let splitEquiv : (Fin d → ℤ) ≃ ℤ × ({j : Fin d // j ≠ i₀} → ℤ) :=
      { toFun := fun n ↦ (n i₀, fun j ↦ n j.1)
        invFun := fun p j ↦ if hj : j = i₀ then p.1 else p.2 ⟨j, hj⟩
        left_inv := fun n ↦ funext fun j ↦ by by_cases hj : j = i₀ <;> simp [hj]
        right_inv := fun ⟨a, r⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
    have hsplit_sum : ∑ n ∈ latticeBoxFinset (d := d) N,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((θ + dotOmega n ω : ℝ) : ℂ)) =
        ∑ r ∈ Rest, ∑ n₀ ∈ I,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
            (((θ + ∑ j : {j : Fin d // j ≠ i₀}, (r j : ℝ) * ω j.1) +
              (n₀ : ℝ) * ω i₀ : ℝ) : ℂ)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun n _ ↦ (fun j ↦ n j.1, n i₀)) ?_ ?_ ?_ ?_
      · intro n hn
        rw [mem_latticeBoxFinset] at hn
        exact Finset.mem_product.2
          ⟨Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 (hn j.1),
            Finset.mem_Icc.2 (hn i₀)⟩
      · intro n₁ _ n₂ _ heq
        have h1 : (fun j : {j : Fin d // j ≠ i₀} ↦ n₁ j.1) = fun j ↦ n₂ j.1 :=
          congrArg Prod.fst heq
        have h2 : n₁ i₀ = n₂ i₀ := congrArg Prod.snd heq
        funext j
        by_cases hj : j = i₀
        · subst hj; exact h2
        · exact congrFun h1 ⟨j, hj⟩
      · rintro ⟨r, n₀⟩ hmem
        rw [Finset.mem_product] at hmem
        refine ⟨splitEquiv.symm (n₀, r), ?_, ?_⟩
        · rw [mem_latticeBoxFinset]; intro j
          by_cases hj : j = i₀
          · subst hj; simpa [splitEquiv] using Finset.mem_Icc.1 hmem.2
          · simpa [splitEquiv, hj] using
              Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hmem.1 ⟨j, hj⟩)
        · exact Prod.ext (funext fun j ↦ by simp [splitEquiv, j.2]) (by simp [splitEquiv])
      · intro n _
        have hdot : dotOmega n ω =
            (∑ j : {j : Fin d // j ≠ i₀}, (n j.1 : ℝ) * ω j.1) + (n i₀ : ℝ) * ω i₀ := by
          rw [dotOmega_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
          congr 1
          refine (Finset.sum_bij (κ := Fin d) (fun (j : {j : Fin d // j ≠ i₀}) _ ↦ j.1)
            ?_ ?_ ?_ ?_).symm
          · intro j _; exact Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro j hj; exact ⟨⟨j, (Finset.mem_erase.1 hj).1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hdot]; congr 2; push_cast; ring
    have hRest_card : (Rest.card : ℝ) * (2 * (N : ℝ) + 1) =
        ((latticeBoxFinset (d := d) N).card : ℝ) := by
      rw [card_latticeBoxFinset, Fintype.card_piFinset]
      simp only [I, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
      have hI : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [hI]; norm_cast; rw [← pow_succ, Nat.sub_add_cancel hd]
    have h2Npos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hcard_pos : (0 : ℝ) < ((latticeBoxFinset (d := d) N).card : ℝ) := by
      rw [card_latticeBoxFinset]; positivity
    have hRest_pos : (0 : ℝ) < (Rest.card : ℝ) := by
      nlinarith [hRest_card, h2Npos, hcard_pos]
    have hnorm_le :
        ‖(((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ : ℂ) *
          ∑ n ∈ latticeBoxFinset (d := d) N,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((θ + dotOmega n ω : ℝ) : ℂ))‖ ≤
          B / (2 * (N : ℝ) + 1) := by
      rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hcard_pos), hsplit_sum]
      calc ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
            ‖∑ r ∈ Rest, ∑ n₀ ∈ I,
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                (((θ + ∑ j : {j : Fin d // j ≠ i₀}, (r j : ℝ) * ω j.1) +
                  (n₀ : ℝ) * ω i₀ : ℝ) : ℂ))‖
          ≤ ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
            ∑ r ∈ Rest, ‖∑ n₀ ∈ I,
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                (((θ + ∑ j : {j : Fin d // j ≠ i₀}, (r j : ℝ) * ω j.1) +
                  (n₀ : ℝ) * ω i₀ : ℝ) : ℂ))‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ * ∑ _r ∈ Rest, B := by
            gcongr with r; exact geom_sum_exp_bound_ids hirr hk0 _ N
        _ = ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ * ((Rest.card : ℝ) * B) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = B / (2 * (N : ℝ) + 1) := by
            rw [← hRest_card]
            field_simp [h2Npos.ne', hRest_pos.ne']
    have hB_lt : B / (2 * (N : ℝ) + 1) < ε := by
      have hN' : B / ε < 2 * (N : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact (div_lt_iff₀ h2Npos).2 (((div_lt_iff₀ hε).1 hN').trans_eq (mul_comm _ _))
    exact hnorm_le.trans_lt hB_lt

/-- Uniform Birkhoff/Weyl convergence on `latticeBoxFinset N`: for any `1`-periodic continuous
`g : ℝ → ℂ` and Diophantine `ω` (`1 ≤ d`, `0 < γ`), the box average of `n ↦ g (θ + n · ω)`
converges to `∫ x in (0 : ℝ)..1, g x` uniformly in `θ : ℝ`. -/
theorem uniform_weyl_periodic_continuous {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {g : ℝ → ℂ} (hper : Function.Periodic g 1)
    (hcont : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ : ℝ,
      ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
        ∑ n ∈ latticeBoxFinset (d := d) N, g (θ + dotOmega n ω) -
        ∫ x in (0 : ℝ)..1, g x‖ < ε := by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let gC : C(AddCircle (1 : ℝ), ℂ) := ⟨hper.lift, hcont.quotient_liftOn' _⟩
  have hdense :
      gC ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.1 hdense (ε / 3) (by positivity)
  change P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) at hP_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP_mem
  obtain ⟨c, hcP⟩ := hP_mem
  let S : Finset ℤ := c.support
  have hP_eval (x : ℝ) : P (x : AddCircle (1 : ℝ)) =
      ∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [← hcP, Finsupp.sum]
    simp only [S, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]
  have hP_int : ∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ)) = c 0 := by
    simp_rw [hP_eval]
    rw [intervalIntegral.integral_finsetSum (f := fun k x ↦
      c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) fun k _ ↦
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)]
    have hmode (k : ℤ) :
        ∫ x in (0 : ℝ)..1, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
          if k = 0 then c 0 else 0 := by
      rw [intervalIntegral.integral_const_mul]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [ite_eq_right hk]
        have hne : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
        have hcomp := integral_exp_mul_complex hne (a := (0 : ℝ)) (b := (1 : ℝ))
        have hrew : (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
            fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x) := rfl
        rw [hrew, hcomp]
        have hdiff : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) := by
          have hexp1 : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
            Complex.exp_int_mul_two_pi_mul_I k
          calc Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ))
              = Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
                  congr 1; push_cast; ring
            _ = 1 := hexp1
            _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) := by
                  simp [Complex.exp_zero]
        rw [hdiff, sub_self, zero_div, mul_zero]
    simp_rw [hmode]
    by_cases h0 : (0 : ℤ) ∈ S
    · simp [h0]
    · have hc0 : c 0 = 0 := by simpa [S, Finsupp.mem_support_iff] using h0
      simp [hc0]
  have hP_close (x : ℝ) : ‖P (x : AddCircle (1 : ℝ)) - g x‖ < ε / 3 := by
    have hg_eq : gC (x : AddCircle (1 : ℝ)) = g x := Function.Periodic.lift_coe hper x
    calc ‖P (x : AddCircle (1 : ℝ)) - g x‖
        = ‖P (x : AddCircle (1 : ℝ)) - gC (x : AddCircle (1 : ℝ))‖ := by rw [hg_eq]
      _ ≤ ‖P - gC‖ := ContinuousMap.norm_coe_le_norm (P - gC) _
      _ = dist gC P := by rw [dist_comm, dist_eq_norm]
      _ < ε / 3 := hP_dist
  have hInt_close : ‖∫ x in (0 : ℝ)..1, g x - P (x : AddCircle (1 : ℝ))‖ ≤ ε / 3 := by
    have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖g x - P (x : AddCircle (1 : ℝ))‖ ≤ ε / 3 :=
      fun x _ ↦ by rw [norm_sub_rev]; exact (hP_close x).le
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hInt_sub : (∫ x in (0 : ℝ)..1, g x) - c 0 =
      ∫ x in (0 : ℝ)..1, g x - P (x : AddCircle (1 : ℝ)) := by
    have h1 : (∫ x in (0 : ℝ)..1, g x - P (x : AddCircle (1 : ℝ))) =
        (∫ x in (0 : ℝ)..1, g x) - ∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ)) :=
      intervalIntegral.integral_sub (hcont.intervalIntegrable (0 : ℝ) 1)
        ((P.continuous.comp QuotientAddGroup.continuous_mk).intervalIntegrable (0 : ℝ) 1)
    rw [h1, hP_int]
  let C_sum : ℝ := ∑ k ∈ S, ‖c k‖
  let δ : ℝ := (ε / 3) / (C_sum + 1)
  have hδ : 0 < δ := by positivity
  have hmode : ∀ k ∈ S, ∃ N_k : ℕ, ∀ N ≥ N_k, ∀ θ : ℝ,
      ‖(((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ : ℂ) *
        ∑ n ∈ latticeBoxFinset (d := d) N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((θ + dotOmega n ω : ℝ) : ℂ)) -
        (if k = 0 then (1 : ℂ) else 0)‖ < δ :=
    fun k _ ↦ uniform_weyl_fourier_mode hd hγ hω k hδ
  choose N_k hN_k using hmode
  let N₀ : ℕ := S.sup fun k ↦ if hk : k ∈ S then N_k k hk else 0
  refine ⟨N₀, fun N hN θ ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < ((latticeBoxFinset (d := d) N).card : ℝ) := by
    rw [card_latticeBoxFinset]; positivity
  have hne_box : (latticeBoxFinset (d := d) N).Nonempty := by
    rw [← Finset.card_pos, card_latticeBoxFinset]; positivity
  have hAvg_close :
      ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
        ∑ n ∈ latticeBoxFinset (d := d) N, g (θ + dotOmega n ω) -
      ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
        ∑ n ∈ latticeBoxFinset (d := d) N, P ((θ + dotOmega n ω : ℝ) : AddCircle (1 : ℝ))‖ <
      ε / 3 := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcard_pos)]
    calc ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ‖∑ n ∈ latticeBoxFinset (d := d) N,
            (g (θ + dotOmega n ω) - P ((θ + dotOmega n ω : ℝ) : AddCircle (1 : ℝ)))‖
        ≤ ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ n ∈ latticeBoxFinset (d := d) N,
            ‖g (θ + dotOmega n ω) - P ((θ + dotOmega n ω : ℝ) : AddCircle (1 : ℝ))‖ := by
          gcongr; exact norm_sum_le _ _
      _ < ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ _n ∈ latticeBoxFinset (d := d) N, (ε / 3) := by
          refine mul_lt_mul_of_pos_left
            (Finset.sum_lt_sum_of_nonempty hne_box fun n _ ↦ ?_) (inv_pos.2 hcard_pos)
          rw [norm_sub_rev]; exact hP_close (θ + dotOmega n ω)
      _ = ε / 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  have hP_avg_c0 :
      ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
        ∑ n ∈ latticeBoxFinset (d := d) N, P ((θ + dotOmega n ω : ℝ) : AddCircle (1 : ℝ)) -
      c 0‖ < ε / 3 := by
    have hsum_eq :
        ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
          ∑ n ∈ latticeBoxFinset (d := d) N, P ((θ + dotOmega n ω : ℝ) : AddCircle (1 : ℝ)) -
        c 0 =
        ∑ k ∈ S, c k *
          ((((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ : ℂ) *
            ∑ n ∈ latticeBoxFinset (d := d) N,
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((θ + dotOmega n ω : ℝ) : ℂ)) -
            (if k = 0 then (1 : ℂ) else 0)) := by
      have hc0_sum : c 0 = ∑ k ∈ S, c k * (if k = 0 then (1 : ℂ) else 0) := by
        by_cases h0 : (0 : ℤ) ∈ S
        · simp [h0]
        · have hc0 : c 0 = 0 := by simpa [S, Finsupp.mem_support_iff] using h0
          simp [hc0, h0]
      simp_rw [hP_eval]
      rw [Finset.sum_comm]
      have hLHS :
          ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
            ∑ k ∈ S, ∑ n ∈ latticeBoxFinset (d := d) N,
              c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                ((θ + dotOmega n ω : ℝ) : ℂ)) =
            ∑ k ∈ S, c k * ((((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ : ℂ) *
              ∑ n ∈ latticeBoxFinset (d := d) N,
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                  ((θ + dotOmega n ω : ℝ) : ℂ))) := by
        rw [Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, mul_left_comm, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [hLHS, hc0_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum_eq]
    calc ‖∑ k ∈ S, c k *
            ((((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ : ℂ) *
              ∑ n ∈ latticeBoxFinset (d := d) N,
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                  ((θ + dotOmega n ω : ℝ) : ℂ)) -
              (if k = 0 then (1 : ℂ) else 0))‖
        ≤ ∑ k ∈ S, ‖c k‖ *
            ‖(((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ : ℂ) *
              ∑ n ∈ latticeBoxFinset (d := d) N,
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                  ((θ + dotOmega n ω : ℝ) : ℂ)) -
              (if k = 0 then (1 : ℂ) else 0)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      _ ≤ ∑ k ∈ S, ‖c k‖ * δ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hleN : N_k k hk ≤ N := by
            have hsup : N_k k hk ≤ N₀ := by
              have h1 := Finset.le_sup (f := fun k ↦ if hk : k ∈ S then N_k k hk else 0) hk
              simpa [hk] using h1
            exact hsup.trans hN
          have hmode_k := hN_k k hk N hleN θ
          have hcast :
              (((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ : ℂ) =
                ((latticeBoxFinset (d := d) N).card : ℂ)⁻¹ := by
            push_cast; rfl
          rw [hcast] at hmode_k ⊢
          exact mul_le_mul_of_nonneg_left hmode_k.le (norm_nonneg _)
      _ = C_sum * δ := by rw [← Finset.sum_mul]
      _ < ε / 3 := by
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < C_sum + 1)]
          nlinarith [show 0 ≤ C_sum from Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]
  calc ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
          ∑ n ∈ latticeBoxFinset (d := d) N, g (θ + dotOmega n ω) -
        ∫ x in (0 : ℝ)..1, g x‖
      = ‖(((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
            ∑ n ∈ latticeBoxFinset (d := d) N, g (θ + dotOmega n ω) -
          ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
            ∑ n ∈ latticeBoxFinset (d := d) N, P ((θ + dotOmega n ω : ℝ) : AddCircle (1 : ℝ))) +
          (((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
            ∑ n ∈ latticeBoxFinset (d := d) N, P ((θ + dotOmega n ω : ℝ) : AddCircle (1 : ℝ)) -
            c 0) -
          ((∫ x in (0 : ℝ)..1, g x) - c 0)‖ := by congr 1; ring
    _ ≤ ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
            ∑ n ∈ latticeBoxFinset (d := d) N, g (θ + dotOmega n ω) -
          ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
            ∑ n ∈ latticeBoxFinset (d := d) N, P ((θ + dotOmega n ω : ℝ) : AddCircle (1 : ℝ))‖ +
        ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
            ∑ n ∈ latticeBoxFinset (d := d) N, P ((θ + dotOmega n ω : ℝ) : AddCircle (1 : ℝ)) -
            c 0‖ +
        ‖(∫ x in (0 : ℝ)..1, g x) - c 0‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [hInt_sub]
        exact add_lt_add_of_lt_of_le (add_lt_add hAvg_close hP_avg_c0) hInt_close
    _ = ε := by ring

end UniformWeylPeriodic

/-! ### 2. Matrix-Power Trace Asymptotics and Polynomial Functional Calculus -/

section TraceAsymptotics

private lemma bddAbove_potential_real {d : ℕ} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0)) (t : ℝ) :
    BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((t : ℂ) + (dotOmega n ω : ℂ))‖) :=
  ⟨stripSupNorm 0 v, by
    rintro _ ⟨n, rfl⟩
    exact norm_le_stripSupNorm hper hcont (by simp [mem_complexStrip])⟩

private lemma sobolevNorm_qpHamiltonian_le_bound {d : ℕ} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ φ' : (Fin d → ℤ) → ℂ} {ε : ℂ}
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0))
    (hW_fin : sobolevNorm 0 (hoppingOp φ) < ⊤)
    (hW' : sobolevNorm 0 (hoppingOp φ') ≤ sobolevNorm 0 (hoppingOp φ)) (t : ℝ) :
    sobolevNorm 0 (qpHamiltonian v ω φ' ε (t : ℂ)) ≤
      ENNReal.ofReal (‖ε‖ * (sobolevNorm 0 (hoppingOp φ)).toReal + stripSupNorm 0 v + 1) := by
  have hW_nn : 0 ≤ (sobolevNorm 0 (hoppingOp φ)).toReal := ENNReal.toReal_nonneg
  have hD_norm : sobolevNorm 0 (diagOp fun n ↦ v ((t : ℂ) + (dotOmega n ω : ℂ))) ≤
      ENNReal.ofReal (stripSupNorm 0 v) := by
    rw [sobolevNorm_diagOp 0 (bddAbove_potential_real hper hcont t)]
    exact iSup_le fun n ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (norm_le_stripSupNorm hper hcont (by simp [mem_complexStrip]))
  rw [qpHamiltonian_def]
  calc sobolevNorm 0 (ε • hoppingOp φ' + diagOp fun n ↦ v ((t : ℂ) + (dotOmega n ω : ℂ)))
      ≤ sobolevNorm 0 (ε • hoppingOp φ') +
          sobolevNorm 0 (diagOp fun n ↦ v ((t : ℂ) + (dotOmega n ω : ℂ))) :=
        sobolevNorm_add_le 0 _ _
    _ ≤ (‖ε‖₊ : ℝ≥0∞) * sobolevNorm 0 (hoppingOp φ) + ENNReal.ofReal (stripSupNorm 0 v) := by
        refine add_le_add ?_ hD_norm
        rw [sobolevNorm_smul]
        exact mul_le_mul_of_nonneg_left hW' (by positivity)
    _ = ENNReal.ofReal (‖ε‖ * (sobolevNorm 0 (hoppingOp φ)).toReal + stripSupNorm 0 v) := by
        calc (‖ε‖₊ : ℝ≥0∞) * sobolevNorm 0 (hoppingOp φ) + ENNReal.ofReal (stripSupNorm 0 v)
            = ENNReal.ofReal ‖ε‖ * ENNReal.ofReal (sobolevNorm 0 (hoppingOp φ)).toReal +
                ENNReal.ofReal (stripSupNorm 0 v) := by
              rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_toReal hW_fin.ne]
          _ = ENNReal.ofReal (‖ε‖ * (sobolevNorm 0 (hoppingOp φ)).toReal) +
                ENNReal.ofReal (stripSupNorm 0 v) := by
              rw [← ENNReal.ofReal_mul (norm_nonneg ε)]
          _ = ENNReal.ofReal (‖ε‖ * (sobolevNorm 0 (hoppingOp φ)).toReal + stripSupNorm 0 v) := by
              rw [← ENNReal.ofReal_add (mul_nonneg (norm_nonneg ε) hW_nn)
                (stripSupNorm_nonneg 0 v)]
    _ ≤ ENNReal.ofReal (‖ε‖ * (sobolevNorm 0 (hoppingOp φ)).toReal + stripSupNorm 0 v + 1) :=
        ENNReal.ofReal_le_ofReal (by linarith)

private lemma opNorm_qpHamiltonian_le_bound {d : ℕ} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ φ' : (Fin d → ℤ) → ℂ} {ε : ℂ}
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0))
    (hW_fin : sobolevNorm 0 (hoppingOp φ) < ⊤)
    (hW' : sobolevNorm 0 (hoppingOp φ') ≤ sobolevNorm 0 (hoppingOp φ)) (t : ℝ) :
    ‖qpHamiltonian v ω φ' ε (t : ℂ)‖ ≤
      ‖ε‖ * (sobolevNorm 0 (hoppingOp φ)).toReal + stripSupNorm 0 v + 1 := by
  have hM : 0 ≤ ‖ε‖ * (sobolevNorm 0 (hoppingOp φ)).toReal + stripSupNorm 0 v + 1 :=
    add_nonneg (add_nonneg (mul_nonneg (norm_nonneg ε) ENNReal.toReal_nonneg)
      (stripSupNorm_nonneg 0 v)) zero_le_one
  exact (ENNReal.ofReal_le_ofReal_iff hM).1
    ((opNorm_le_sobolevNorm_zero _).trans
      (sobolevNorm_qpHamiltonian_le_bound hper hcont hW_fin hW' t))

private lemma matZeroNorm_qpHamiltonian_le_bound {d : ℕ} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ φ' : (Fin d → ℤ) → ℂ} {ε : ℂ}
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0))
    (hW_fin : sobolevNorm 0 (hoppingOp φ) < ⊤)
    (hW' : sobolevNorm 0 (hoppingOp φ') ≤ sobolevNorm 0 (hoppingOp φ)) (N : ℕ) (t : ℝ) :
    matZeroNorm (toSubMatrix (qpHamiltonian v ω φ' ε (t : ℂ)) (latticeBoxFinset N)) ≤
      ‖ε‖ * (sobolevNorm 0 (hoppingOp φ)).toReal + stripSupNorm 0 v + 1 := by
  have hM : 0 ≤ ‖ε‖ * (sobolevNorm 0 (hoppingOp φ)).toReal + stripSupNorm 0 v + 1 :=
    add_nonneg (add_nonneg (mul_nonneg (norm_nonneg ε) ENNReal.toReal_nonneg)
      (stripSupNorm_nonneg 0 v)) zero_le_one
  have hsub := (sobolevNorm_restrictSub_le 0 (qpHamiltonian v ω φ' ε (t : ℂ))
    ((latticeBoxFinset N : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))).trans
    (sobolevNorm_qpHamiltonian_le_bound hper hcont hW_fin hW' t)
  rw [sobolevNorm_zero_restrictSub_eq_matZeroNorm] at hsub
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 hsub

private lemma opNorm_pow_sub_pow_le {d : ℕ} (A B : L2Op d) {M : ℝ} (hM : 0 ≤ M)
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ∀ n : ℕ, ‖A ^ n - B ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖A - B‖
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := opNorm_pow_sub_pow_le A B hM hA hB (k + 1)
    have hsplit : A ^ (k + 2) - B ^ (k + 2) =
        (A - B) * A ^ (k + 1) + B * (A ^ (k + 1) - B ^ (k + 1)) := by
      rw [pow_succ' A (k + 1), pow_succ' B (k + 1)]
      noncomm_ring
    have hApow : ‖A ^ (k + 1)‖ ≤ M ^ (k + 1) :=
      (norm_pow_le' A (by omega)).trans (pow_le_pow_left₀ (norm_nonneg A) hA (k + 1))
    have hih : ‖A ^ (k + 1) - B ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * ‖A - B‖ := by
      simpa only [Nat.add_sub_cancel] using ih
    calc ‖A ^ (k + 2) - B ^ (k + 2)‖
        ≤ ‖(A - B) * A ^ (k + 1)‖ + ‖B * (A ^ (k + 1) - B ^ (k + 1))‖ := hsplit ▸ norm_add_le _ _
      _ ≤ ‖A - B‖ * ‖A ^ (k + 1)‖ + ‖B‖ * ‖A ^ (k + 1) - B ^ (k + 1)‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖A - B‖ * M ^ (k + 1) + M * (((k + 1 : ℕ) : ℝ) * M ^ k * ‖A - B‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hApow (norm_nonneg _))
            (mul_le_mul hB hih (norm_nonneg _) hM)
      _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖A - B‖ := by
          push_cast; ring

private lemma matZeroNorm_pow_sub_pow_le {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    {Λ : Finset ι} (A B : Matrix Λ Λ ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hA : matZeroNorm A ≤ M) (hB : matZeroNorm B ≤ M) :
    ∀ m : ℕ, matZeroNorm (A ^ m - B ^ m) ≤ (m : ℝ) * M ^ (m - 1) * matZeroNorm (A - B)
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := matZeroNorm_pow_sub_pow_le A B M hM hA hB (m + 1)
    have hsplit : A ^ (m + 2) - B ^ (m + 2) =
        (A - B) * A ^ (m + 1) + B * (A ^ (m + 1) - B ^ (m + 1)) := by
      rw [pow_succ' A (m + 1), pow_succ' B (m + 1)]
      noncomm_ring
    have hApow : matZeroNorm (A ^ (m + 1)) ≤ M ^ (m + 1) := by
      clear ih hsplit
      induction m with
      | zero => simpa using hA
      | succ k ihk =>
        rw [pow_succ' A (k + 1), pow_succ' M (k + 1)]
        exact (rectMatZeroNorm_mul_le A (A ^ (k + 1))).trans
          (mul_le_mul hA ihk (rectMatZeroNorm_nonneg _) hM)
    have hih : matZeroNorm (A ^ (m + 1) - B ^ (m + 1)) ≤
        ((m + 1 : ℕ) : ℝ) * M ^ m * matZeroNorm (A - B) := by
      simpa only [Nat.add_sub_cancel] using ih
    calc matZeroNorm (A ^ (m + 2) - B ^ (m + 2))
        = matZeroNorm ((A - B) * A ^ (m + 1) + B * (A ^ (m + 1) - B ^ (m + 1))) := by rw [hsplit]
      _ ≤ matZeroNorm ((A - B) * A ^ (m + 1)) + matZeroNorm (B * (A ^ (m + 1) - B ^ (m + 1))) :=
          rectMatZeroNorm_add_le _ _
      _ ≤ matZeroNorm (A - B) * matZeroNorm (A ^ (m + 1)) +
            matZeroNorm B * matZeroNorm (A ^ (m + 1) - B ^ (m + 1)) :=
          add_le_add (rectMatZeroNorm_mul_le _ _) (rectMatZeroNorm_mul_le _ _)
      _ ≤ matZeroNorm (A - B) * M ^ (m + 1) +
            M * (((m + 1 : ℕ) : ℝ) * M ^ m * matZeroNorm (A - B)) :=
          add_le_add (mul_le_mul_of_nonneg_left hApow (rectMatZeroNorm_nonneg _))
            (mul_le_mul hB hih (rectMatZeroNorm_nonneg _) hM)
      _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 1) * matZeroNorm (A - B) := by
          push_cast; ring

private lemma opEntry_qpHamiltonian_pow_eq_shift {d : ℕ} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0))
    (m : ℕ) (θ : ℝ) (j k : Fin d → ℤ) :
    opEntry ((qpHamiltonian v ω φ ε (θ : ℂ)) ^ m) j k =
      opEntry ((qpHamiltonian v ω φ ε ((θ + dotOmega k ω : ℝ) : ℂ)) ^ m) (j - k) 0 := by
  have hH_conj : shiftOp (-k) ∘L qpHamiltonian v ω φ ε (θ : ℂ) ∘L shiftOp k =
      qpHamiltonian v ω φ ε ((θ + dotOmega k ω : ℝ) : ℂ) := by
    have hT := conj_shiftOp_shiftedOp k v ω (φ := φ) ε (θ : ℂ) 0 hφ
      (bddAbove_potential_real hper hcont θ)
    simpa [shiftedOp_def] using hT
  have hpow_conj : shiftOp (-k) ∘L (qpHamiltonian v ω φ ε (θ : ℂ) ^ m) ∘L shiftOp k =
      (qpHamiltonian v ω φ ε ((θ + dotOmega k ω : ℝ) : ℂ)) ^ m := by
    induction m with
    | zero =>
      change shiftOp (-k) ∘L (1 : L2Op d) ∘L shiftOp k = 1
      change shiftOp (-k) ∘L ContinuousLinearMap.id ℂ (L2Lattice d) ∘L shiftOp k = 1
      rw [ContinuousLinearMap.id_comp, shiftOp_comp, neg_add_cancel, shiftOp_zero]
    | succ m ih =>
      have hstep :
          shiftOp (-k) ∘L
              (qpHamiltonian v ω φ ε (θ : ℂ) ∘L (qpHamiltonian v ω φ ε (θ : ℂ) ^ m)) ∘L
              shiftOp k =
            (shiftOp (-k) ∘L qpHamiltonian v ω φ ε (θ : ℂ) ∘L shiftOp k) ∘L
              (shiftOp (-k) ∘L (qpHamiltonian v ω φ ε (θ : ℂ) ^ m) ∘L shiftOp k) := by
        ext u l
        simp only [ContinuousLinearMap.comp_apply]
        have h1 : shiftOp k (shiftOp (-k) ((qpHamiltonian v ω φ ε (θ : ℂ) ^ m) (shiftOp k u))) =
            (qpHamiltonian v ω φ ε (θ : ℂ) ^ m) (shiftOp k u) := by
          have hk : shiftOp k ∘L shiftOp (-k) = 1 := by
            rw [shiftOp_comp, add_neg_cancel, shiftOp_zero]
          have := congrArg
            (fun M : L2Op d ↦ M ((qpHamiltonian v ω φ ε (θ : ℂ) ^ m) (shiftOp k u))) hk
          simpa [ContinuousLinearMap.comp_apply] using this
        rw [h1]
      rw [pow_succ', ContinuousLinearMap.mul_def]
      calc
        shiftOp (-k) ∘L
            (qpHamiltonian v ω φ ε (θ : ℂ) ∘L (qpHamiltonian v ω φ ε (θ : ℂ) ^ m)) ∘L
            shiftOp k
            = (shiftOp (-k) ∘L qpHamiltonian v ω φ ε (θ : ℂ) ∘L shiftOp k) ∘L
                (shiftOp (-k) ∘L (qpHamiltonian v ω φ ε (θ : ℂ) ^ m) ∘L shiftOp k) := hstep
        _ = qpHamiltonian v ω φ ε ((θ + dotOmega k ω : ℝ) : ℂ) ∘L
              ((qpHamiltonian v ω φ ε ((θ + dotOmega k ω : ℝ) : ℂ)) ^ m) := by
            rw [hH_conj, ih]
        _ = (qpHamiltonian v ω φ ε ((θ + dotOmega k ω : ℝ) : ℂ)) ^ (m + 1) := by
            rw [pow_succ', ContinuousLinearMap.mul_def]
  have hE := congrArg (fun M ↦ opEntry M (j - k) 0) hpow_conj
  rw [opEntry_conj_shiftOp, sub_add_cancel, zero_add] at hE
  rw [← hE]

private lemma continuous_qpHamiltonian_pow_entry {d : ℕ} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0)) (m : ℕ) :
    (∀ j k : Fin d → ℤ, Function.Periodic
      (fun θ : ℝ ↦ opEntry ((qpHamiltonian v ω φ ε (θ : ℂ)) ^ m) j k) 1) ∧
    (∀ j k : Fin d → ℤ, Continuous
      (fun θ : ℝ ↦ opEntry ((qpHamiltonian v ω φ ε (θ : ℂ)) ^ m) j k)) := by
  have hvbdd := bddAbove_potential_real (ω := ω) hper hcont
  have hH_per : ∀ t : ℝ, qpHamiltonian v ω φ ε ((t + 1 : ℝ) : ℂ) = qpHamiltonian v ω φ ε (t : ℂ) :=
    fun t ↦ by
      refine ext_opEntry fun j k ↦ ?_
      rw [opEntry_qpHamiltonian (ε := ε) (θ := ((t + 1 : ℝ) : ℂ)) hφ (hvbdd (t + 1)),
        opEntry_qpHamiltonian (ε := ε) (θ := (t : ℂ)) hφ (hvbdd t)]
      congr 1
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Complex.ofReal_add, Complex.ofReal_one]
        rw [add_right_comm, hper]
      · simp [hjk]
  have hcont_vR : Continuous fun x : ℝ ↦ v (x : ℂ) :=
    hcont.comp_continuous Complex.continuous_ofReal fun x ↦ by simp [mem_complexStrip]
  have hperR : Function.Periodic (fun x : ℝ ↦ v (x : ℂ)) 1 := fun x ↦ by
    change v ((x + 1 : ℝ) : ℂ) = v (x : ℂ)
    rw [Complex.ofReal_add, Complex.ofReal_one, hper]
  have hucont : UniformContinuous fun x : ℝ ↦ v (x : ℂ) := by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let vC : C(AddCircle (1 : ℝ), ℂ) := ⟨hperR.lift, hcont_vR.quotient_liftOn' _⟩
    have hvC_ucont : UniformContinuous vC :=
      CompactSpace.uniformContinuous_of_continuous vC.continuous
    rw [Metric.uniformContinuous_iff] at hvC_ucont ⊢
    intro η hη
    obtain ⟨r, hr_pos, hr⟩ := hvC_ucont η hη
    refine ⟨r, hr_pos, fun x y hxy ↦ ?_⟩
    have hdist_le : dist (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) < r := by
      have h1 : dist (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) =
          ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖ := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      rw [h1]
      exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
        (m := x - y)).trans_lt (by simpa [Real.dist_eq] using hxy)
    have hx_eq : v (x : ℂ) = vC (x : AddCircle (1 : ℝ)) := (Function.Periodic.lift_coe hperR x).symm
    have hy_eq : v (y : ℂ) = vC (y : AddCircle (1 : ℝ)) := (Function.Periodic.lift_coe hperR y).symm
    rw [hx_eq, hy_eq]
    exact hr hdist_le
  have hH_cont : Continuous fun t : ℝ ↦ qpHamiltonian v ω φ ε (t : ℂ) := by
    rw [Metric.continuous_iff]
    intro t₀ δ hδ
    obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.1 hucont (δ / 2) (by positivity)
    refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
    have hdb : BddAbove (Set.range fun n : Fin d → ℤ ↦
        ‖v ((t : ℂ) + (dotOmega n ω : ℂ)) - v ((t₀ : ℂ) + (dotOmega n ω : ℂ))‖) := by
      obtain ⟨C₁, hC₁⟩ := hvbdd t
      obtain ⟨C₂, hC₂⟩ := hvbdd t₀
      refine ⟨C₁ + C₂, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (norm_sub_le _ _).trans (add_le_add (hC₁ ⟨n, rfl⟩) (hC₂ ⟨n, rfl⟩))
    have hdiff : qpHamiltonian v ω φ ε (t : ℂ) - qpHamiltonian v ω φ ε (t₀ : ℂ) =
        diagOp fun n ↦ v ((t : ℂ) + (dotOmega n ω : ℂ)) - v ((t₀ : ℂ) + (dotOmega n ω : ℂ)) := by
      refine ext_opEntry fun j k ↦ ?_
      simp_rw [opEntry_sub, qpHamiltonian_def, opEntry_add]
      rw [opEntry_diagOp (hvbdd t), opEntry_diagOp (hvbdd t₀), opEntry_diagOp hdb]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    have hsob : sobolevNorm 0
        (diagOp fun n ↦ v ((t : ℂ) + (dotOmega n ω : ℂ)) - v ((t₀ : ℂ) + (dotOmega n ω : ℂ))) ≤
        ENNReal.ofReal (δ / 2) := by
      rw [sobolevNorm_diagOp 0 hdb]
      refine iSup_le fun n ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd_xy : dist (t + dotOmega n ω) (t₀ + dotOmega n ω) < r := by
        simpa [Real.dist_eq] using ht
      have hrn : dist (v ((t + dotOmega n ω : ℝ) : ℂ)) (v ((t₀ + dotOmega n ω : ℝ) : ℂ)) < δ / 2 :=
        hr hd_xy
      rw [Complex.dist_eq, Complex.ofReal_add, Complex.ofReal_add] at hrn
      exact hrn.le
    have hop := (opNorm_le_sobolevNorm_zero _).trans hsob
    rw [← hdiff] at hop
    have hnorm_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hop
    exact lt_of_le_of_lt ((dist_eq_norm (qpHamiltonian v ω φ ε (t : ℂ))
      (qpHamiltonian v ω φ ε (t₀ : ℂ))).trans_le hnorm_le) (by linarith)
  have hpow_cont : Continuous fun t : ℝ ↦ (qpHamiltonian v ω φ ε (t : ℂ)) ^ m := by
    induction m with
    | zero => simpa using continuous_const
    | succ m ih =>
      simp_rw [pow_succ']
      exact hH_cont.mul ih
  refine ⟨fun j k t ↦ ?_, fun j k ↦ ?_⟩
  · dsimp only
    rw [hH_per t]
  · simp_rw [opEntry_def]
    exact (innerSL ℂ (deltaBasis j)).continuous.comp
      ((ContinuousLinearMap.apply ℂ (L2Lattice d) (deltaBasis k)).continuous.comp hpow_cont)

private lemma toSubMatrix_pow_diag_eq_opEntry_pow_of_finite_range {d : ℕ} {v : ℂ → ℂ}
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} (θ : ℝ) (R₀ : ℕ)
    (hfin : ∀ k : Fin d → ℤ, k ∉ latticeBoxFinset R₀ → φ k = 0)
    (hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖)) :
    ∀ (m : ℕ) {N : ℕ}, m * R₀ ≤ N →
      ∀ (j : Fin d → ℤ), j ∈ latticeBoxFinset (N - m * R₀) →
        ∀ (hjN : j ∈ latticeBoxFinset N),
        ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) (latticeBoxFinset N)) ^ m) ⟨j, hjN⟩ ⟨j, hjN⟩ =
          opEntry ((qpHamiltonian v ω φ ε (θ : ℂ)) ^ m) j j := by
  have hφ_l1 : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ := by
    rw [tsum_eq_sum (s := latticeBoxFinset R₀) fun k hk ↦ by simp [hfin k hk]]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top
  let H := qpHamiltonian v ω φ ε (θ : ℂ)
  have hH_vanish (x y : Fin d → ℤ) (hxy : x - y ∉ latticeBoxFinset R₀) : opEntry H x y = 0 := by
    rw [opEntry_qpHamiltonian (ε := ε) (θ := (θ : ℂ)) hφ_l1 hvbdd, hfin _ hxy]
    by_cases heq : x = y
    · subst heq
      exfalso
      apply hxy
      rw [sub_self, mem_latticeBoxFinset]
      intro i
      simp
    · simp [heq]
  have hpow_col : ∀ (m : ℕ) {N : ℕ}, m * R₀ ≤ N →
      ∀ (x y : Fin d → ℤ) (hx : x ∈ latticeBoxFinset (N - m * R₀)) (hxN : x ∈ latticeBoxFinset N)
        (hyN : y ∈ latticeBoxFinset N),
        ((toSubMatrix H (latticeBoxFinset N)) ^ m) ⟨x, hxN⟩ ⟨y, hyN⟩ =
          opEntry (H ^ m) x y := by
    intro m
    induction m with
    | zero =>
      intro N _ x y _ hxN hyN
      simp [Matrix.one_apply, opEntry_one, Subtype.mk.injEq]
    | succ m ih =>
      intro N hmN x y hx hxN hyN
      have hm_le : m * R₀ ≤ N := le_trans (Nat.mul_le_mul_right R₀ (Nat.le_succ m)) hmN
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, opEntry_comp, Matrix.mul_apply]
      have hsub_cast : ((N - (m + 1) * R₀ : ℕ) : ℤ) + (R₀ : ℤ) = ((N - m * R₀ : ℕ) : ℤ) := by
        have h1 : (m + 1) * R₀ = m * R₀ + R₀ := by ring
        have h2 : m * R₀ + R₀ ≤ N := h1 ▸ hmN
        rw [Nat.cast_sub hmN, Nat.cast_sub hm_le, h1]
        push_cast
        ring
      have hN_cast : ((N - m * R₀ : ℕ) : ℤ) ≤ (N : ℤ) := by
        exact_mod_cast Nat.sub_le N (m * R₀)
      have hterm_zero : ∀ z : Fin d → ℤ, z ∉ latticeBoxFinset N →
          opEntry H x z * opEntry (H ^ m) z y = 0 := by
        intro z hz
        have hxz : x - z ∉ latticeBoxFinset R₀ := by
          intro hmem
          apply hz
          rw [mem_latticeBoxFinset] at hx hmem ⊢
          intro i
          have h1 := hx i
          have h2 := hmem i
          have hsub : (x - z) i = x i - z i := rfl
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hsub, hsub_cast, hN_cast]
        rw [hH_vanish x z hxz, zero_mul]
      rw [tsum_eq_sum (s := latticeBoxFinset N) hterm_zero,
        ← Finset.sum_attach (latticeBoxFinset N)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [toSubMatrix_apply]
      by_cases hxz : x - z.1 ∈ latticeBoxFinset R₀
      · have hz_in : z.1 ∈ latticeBoxFinset (N - m * R₀) := by
          rw [mem_latticeBoxFinset] at hx hxz ⊢
          intro i
          have h1 := hx i
          have h2 := hxz i
          have hsub : (x - z.1) i = x i - z.1 i := rfl
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hsub, hsub_cast]
        rw [ih hm_le z.1 y hz_in z.2 hyN]
      · rw [hH_vanish x z.1 hxz, zero_mul, zero_mul]
  intro m N hmN j hj hjN
  exact hpow_col m hmN j j hj hjN hjN

private lemma card_latticeBoxFinset_sub_div_tendsto_one (d L : ℕ) :
    Tendsto (fun N : ℕ ↦
      ((latticeBoxFinset (d := d) (N - L)).card : ℝ) / ((latticeBoxFinset (d := d) N).card : ℝ))
      atTop (nhds 1) := by
  have h1d : Tendsto (fun N : ℕ ↦ (2 * ((N - L : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1))
      atTop (nhds 1) := by
    have hrew : ∀ᶠ N : ℕ in atTop,
        (2 * ((N - L : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1) =
          1 - (2 * (L : ℝ)) / (2 * (N : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop L] with N hNL
      have hNpos : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.cast_sub hNL]
      field_simp [hNpos]
      ring
    rw [tendsto_congr' hrew]
    have hzero : Tendsto (fun N : ℕ ↦ (2 * (L : ℝ)) / (2 * (N : ℝ) + 1)) atTop (nhds 0) := by
      have hden : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop hden
    simpa using tendsto_const_nhds.sub hzero
  have hpow : Tendsto (fun N : ℕ ↦
      ((2 * ((N - L : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ d) atTop (nhds (1 ^ d)) :=
    h1d.pow d
  simp only [one_pow] at hpow
  refine hpow.congr fun N ↦ ?_
  rw [card_latticeBoxFinset, card_latticeBoxFinset, Nat.cast_pow, Nat.cast_pow, div_pow]
  push_cast; rfl

/-- Uniform-in-`θ` convergence of normalized power traces of `toSubMatrix (qpHamiltonian ... θ) Λ_N`
to the `θ`-independent limit `∫ x in 0..1, opEntry (qpHamiltonian ... x ^ m) 0 0`. -/
theorem uniform_power_trace_tendsto {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {v : ℂ → ℂ}
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0))
    {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤) (ε : ℂ) (m : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ : ℝ,
      ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
          ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ))
            (latticeBoxFinset (d := d) N)) ^ m).trace -
        ∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0‖ < δ := by
  classical
  have hvbdd := bddAbove_potential_real (ω := ω) hper hcont
  let W_norm : ℝ := (sobolevNorm 0 (hoppingOp φ)).toReal
  have hW_fin : sobolevNorm 0 (hoppingOp φ) < ⊤ := by
    rw [sobolevNorm_hoppingOp 0 hφ]
    simpa using hφ
  let M : ℝ := ‖ε‖ * W_norm + stripSupNorm 0 v + 1
  have hM : 0 ≤ M := add_nonneg (add_nonneg (mul_nonneg (norm_nonneg ε) ENNReal.toReal_nonneg)
    (stripSupNorm_nonneg 0 v)) zero_le_one
  let tailTarget : ℝ := (δ / 4) / (2 * ((m : ℝ) * M ^ (m - 1) + 1) * (‖ε‖ + 1))
  have htailTarget_pos : 0 < tailTarget := by positivity
  have hφ_sum_real : Summable fun k : Fin d → ℤ ↦ ‖φ k‖ := by
    have hnn := ENNReal.tsum_coe_ne_top_iff_summable.1 hφ.ne
    exact (NNReal.summable_coe.2 hnn).congr fun k ↦ rfl
  have htend_partial : Tendsto (fun R : ℕ ↦ ∑ k ∈ latticeBoxFinset (d := d) R, ‖φ k‖)
      atTop (nhds (∑' k : Fin d → ℤ, ‖φ k‖)) := by
    have hs := hφ_sum_real.hasSum
    rw [HasSum, SummationFilter.unconditional_filter] at hs
    refine hs.comp ?_
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun k : Fin d → ℤ ↦ Finset.univ.sup (fun i ↦ (k i).natAbs)), fun N hN k hk ↦ ?_⟩
    rw [mem_latticeBoxFinset]
    intro i
    have h1 : (k i).natAbs ≤ N :=
      (Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ i)).trans
        ((Finset.le_sup hk).trans hN)
    omega
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 htend_partial tailTarget htailTarget_pos
  have htail_lt : ∑' k : {k : Fin d → ℤ // k ∉ latticeBoxFinset (d := d) R₀}, ‖φ k.1‖ <
      tailTarget := by
    have hpart : ∑' k : Fin d → ℤ, ‖φ k‖ =
        (∑ k ∈ latticeBoxFinset (d := d) R₀, ‖φ k‖) +
          ∑' k : {k : Fin d → ℤ // k ∉ latticeBoxFinset (d := d) R₀}, ‖φ k.1‖ := by
      rw [← (Equiv.sumCompl (· ∈ latticeBoxFinset (d := d) R₀)).tsum_eq,
        Summable.tsum_sum (hφ_sum_real.subtype _) (hφ_sum_real.subtype _), tsum_fintype,
        ← Finset.sum_attach (latticeBoxFinset (d := d) R₀)]
      rfl
    have hdist := hR₀ R₀ le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg] at hdist
    · linarith
    · rw [hpart, add_sub_cancel_left]
      exact tsum_nonneg fun _ ↦ norm_nonneg _
  let φ_fin : (Fin d → ℤ) → ℂ := fun k ↦ if k ∈ latticeBoxFinset (d := d) R₀ then φ k else 0
  have hφ_fin_support : ∀ k : Fin d → ℤ, k ∉ latticeBoxFinset (d := d) R₀ → φ_fin k = 0 :=
    fun k hk ↦ by dsimp only [φ_fin]; exact ite_eq_right_iff.2 fun hmem ↦ (hk hmem).elim
  have hφ_fin_l1 : (∑' k : Fin d → ℤ, (‖φ_fin k‖₊ : ℝ≥0∞)) < ⊤ := by
    rw [tsum_eq_sum (s := latticeBoxFinset (d := d) R₀) fun k hk ↦ by
      rw [hφ_fin_support k hk]; simp]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top
  have hW_fin_le : sobolevNorm 0 (hoppingOp φ_fin) ≤ sobolevNorm 0 (hoppingOp φ) := by
    rw [sobolevNorm_hoppingOp 0 hφ_fin_l1, sobolevNorm_hoppingOp 0 hφ]
    refine CompleteLattice.summable.tsum_le_tsum (fun k ↦ ?_) CompleteLattice.summable
    by_cases hk : k ∈ latticeBoxFinset (d := d) R₀
    · dsimp only [φ_fin]; rw [ite_eq_left_iff.2 fun hnot ↦ (hnot hk).elim]
    · rw [hφ_fin_support k hk]; simp
  have hφ_diff_l1 : (∑' k : Fin d → ℤ, (‖φ k - φ_fin k‖₊ : ℝ≥0∞)) < ENNReal.ofReal tailTarget := by
    have hsum_diff : Summable fun k : Fin d → ℤ ↦ ‖φ k - φ_fin k‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hφ_sum_real
      by_cases hk : k ∈ latticeBoxFinset (d := d) R₀
      · dsimp only [φ_fin]
        rw [ite_eq_left_iff.2 fun hnot ↦ (hnot hk).elim, sub_self, norm_zero]
        exact norm_nonneg _
      · rw [hφ_fin_support k hk, sub_zero]
    have heq_tail : ∑' k : Fin d → ℤ, ‖φ k - φ_fin k‖ =
        ∑' k : {k : Fin d → ℤ // k ∉ latticeBoxFinset (d := d) R₀}, ‖φ k.1‖ := by
      have hs1 : Summable fun k : {k : Fin d → ℤ // k ∈ latticeBoxFinset (d := d) R₀} ↦
          ‖φ k.1 - φ_fin k.1‖ := hsum_diff.subtype _
      have hs2 : Summable fun k : {k : Fin d → ℤ // k ∉ latticeBoxFinset (d := d) R₀} ↦
          ‖φ k.1 - φ_fin k.1‖ := hsum_diff.subtype _
      have hsplit : ∑' k : Fin d → ℤ, ‖φ k - φ_fin k‖ =
          (∑' k : {k : Fin d → ℤ // k ∈ latticeBoxFinset (d := d) R₀}, ‖φ k.1 - φ_fin k.1‖) +
          (∑' k : {k : Fin d → ℤ // k ∉ latticeBoxFinset (d := d) R₀}, ‖φ k.1 - φ_fin k.1‖) := by
        rw [← (Equiv.sumCompl (· ∈ latticeBoxFinset (d := d) R₀)).tsum_eq]
        exact hs1.tsum_sum hs2
      rw [hsplit, tsum_fintype]
      have h0 : ∑ k : {k : Fin d → ℤ // k ∈ latticeBoxFinset (d := d) R₀},
          ‖φ k.1 - φ_fin k.1‖ = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [φ_fin]
        rw [ite_eq_left_iff.2 fun hnot ↦ (hnot k.2).elim, sub_self, norm_zero]
      rw [h0, zero_add]
      refine tsum_congr fun k ↦ ?_
      rw [hφ_fin_support k.1 k.2, sub_zero]
    have h_en : (∑' k : Fin d → ℤ, (‖φ k - φ_fin k‖₊ : ℝ≥0∞)) =
        ENNReal.ofReal (∑' k : Fin d → ℤ, ‖φ k - φ_fin k‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_diff]
      refine tsum_congr fun k ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    rw [h_en, heq_tail]
    exact (ENNReal.ofReal_lt_ofReal_iff htailTarget_pos).2 htail_lt
  have hDiff_sob (θ : ℝ) :
      sobolevNorm 0 (qpHamiltonian v ω φ ε (θ : ℂ) - qpHamiltonian v ω φ_fin ε (θ : ℂ)) ≤
        ENNReal.ofReal (‖ε‖ * tailTarget) := by
    have hdiff_l1 : (∑' l : Fin d → ℤ, (‖(φ - φ_fin) l‖₊ : ℝ≥0∞)) < ⊤ :=
      (by simpa [Pi.sub_apply] using hφ_diff_l1 :
        (∑' l : Fin d → ℤ, (‖(φ - φ_fin) l‖₊ : ℝ≥0∞)) < ENNReal.ofReal tailTarget).trans
        ENNReal.ofReal_lt_top
    have hHdiff : qpHamiltonian v ω φ ε (θ : ℂ) - qpHamiltonian v ω φ_fin ε (θ : ℂ) =
        ε • hoppingOp (φ - φ_fin) := by
      refine ext_opEntry fun j k ↦ ?_
      rw [opEntry_sub, opEntry_qpHamiltonian (ε := ε) (θ := (θ : ℂ)) hφ (hvbdd θ),
        opEntry_qpHamiltonian (ε := ε) (θ := (θ : ℂ)) hφ_fin_l1 (hvbdd θ),
        opEntry_smul, opEntry_hoppingOp hdiff_l1]
      simp only [Pi.sub_apply]
      ring
    rw [hHdiff, sobolevNorm_smul, sobolevNorm_hoppingOp 0 hdiff_l1]
    simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    have h1 : (∑' k : Fin d → ℤ, (‖(φ - φ_fin) k‖₊ : ℝ≥0∞)) ≤ ENNReal.ofReal tailTarget :=
      le_of_lt (by simpa [Pi.sub_apply] using hφ_diff_l1)
    calc (‖ε‖₊ : ℝ≥0∞) * ∑' k : Fin d → ℤ, (‖(φ - φ_fin) k‖₊ : ℝ≥0∞)
        ≤ (‖ε‖₊ : ℝ≥0∞) * ENNReal.ofReal tailTarget := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ENNReal.ofReal (‖ε‖ * tailTarget) := by
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_mul (norm_nonneg ε)]
  have hTail_lt_q : (m : ℝ) * M ^ (m - 1) * (‖ε‖ * tailTarget) < δ / 4 := by
    dsimp only [tailTarget]
    have hden : 0 < 2 * ((m : ℝ) * M ^ (m - 1) + 1) * (‖ε‖ + 1) := by positivity
    have hnum_le : (m : ℝ) * M ^ (m - 1) * ‖ε‖ <
        2 * ((m : ℝ) * M ^ (m - 1) + 1) * (‖ε‖ + 1) := by
      have ha : 0 ≤ (m : ℝ) * M ^ (m - 1) := by positivity
      have hb : 0 ≤ ‖ε‖ := norm_nonneg ε
      nlinarith
    calc (m : ℝ) * M ^ (m - 1) *
          (‖ε‖ * ((δ / 4) / (2 * ((m : ℝ) * M ^ (m - 1) + 1) * (‖ε‖ + 1))))
        = ((m : ℝ) * M ^ (m - 1) * ‖ε‖) /
            (2 * ((m : ℝ) * M ^ (m - 1) + 1) * (‖ε‖ + 1)) * (δ / 4) := by ring
      _ < 1 * (δ / 4) := by gcongr; rwa [div_lt_one hden]
      _ = δ / 4 := one_mul _
  have hDiff_op_le (t : ℝ) :
      ‖qpHamiltonian v ω φ ε (t : ℂ) ^ m - qpHamiltonian v ω φ_fin ε (t : ℂ) ^ m‖ ≤
        (m : ℝ) * M ^ (m - 1) * (‖ε‖ * tailTarget) := by
    have h1 : ‖qpHamiltonian v ω φ ε (t : ℂ) - qpHamiltonian v ω φ_fin ε (t : ℂ)‖ ≤
        ‖ε‖ * tailTarget :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg ε) htailTarget_pos.le)).1
        ((opNorm_le_sobolevNorm_zero _).trans (hDiff_sob t))
    exact (opNorm_pow_sub_pow_le _ _ hM
      (opNorm_qpHamiltonian_le_bound hper hcont hW_fin le_rfl t)
      (opNorm_qpHamiltonian_le_bound hper hcont hW_fin hW_fin_le t) m).trans (by gcongr)
  have hDiff_mat (N : ℕ) (θ : ℝ) :
      matZeroNorm ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) (latticeBoxFinset N)) ^ m -
        (toSubMatrix (qpHamiltonian v ω φ_fin ε (θ : ℂ)) (latticeBoxFinset N)) ^ m) < δ / 4 := by
    have hmat_diff :
        matZeroNorm (toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) (latticeBoxFinset N) -
          toSubMatrix (qpHamiltonian v ω φ_fin ε (θ : ℂ)) (latticeBoxFinset N)) ≤
          ‖ε‖ * tailTarget := by
      have hsub_eq :
          toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) (latticeBoxFinset N) -
            toSubMatrix (qpHamiltonian v ω φ_fin ε (θ : ℂ)) (latticeBoxFinset N) =
            toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ) - qpHamiltonian v ω φ_fin ε (θ : ℂ))
              (latticeBoxFinset N) := by
        ext j k; simp [toSubMatrix_apply]
      rw [hsub_eq]
      have h1 := (sobolevNorm_restrictSub_le 0
        (qpHamiltonian v ω φ ε (θ : ℂ) - qpHamiltonian v ω φ_fin ε (θ : ℂ))
        ((latticeBoxFinset N : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))).trans (hDiff_sob θ)
      rw [sobolevNorm_zero_restrictSub_eq_matZeroNorm] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg ε) htailTarget_pos.le)).1 h1
    calc matZeroNorm ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) (latticeBoxFinset N)) ^ m -
          (toSubMatrix (qpHamiltonian v ω φ_fin ε (θ : ℂ)) (latticeBoxFinset N)) ^ m)
        ≤ (m : ℝ) * M ^ (m - 1) *
            matZeroNorm (toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) (latticeBoxFinset N) -
              toSubMatrix (qpHamiltonian v ω φ_fin ε (θ : ℂ)) (latticeBoxFinset N)) :=
          matZeroNorm_pow_sub_pow_le _ _ M hM
            (matZeroNorm_qpHamiltonian_le_bound hper hcont hW_fin le_rfl N θ)
            (matZeroNorm_qpHamiltonian_le_bound hper hcont hW_fin hW_fin_le N θ) m
      _ ≤ (m : ℝ) * M ^ (m - 1) * (‖ε‖ * tailTarget) := by gcongr
      _ < δ / 4 := hTail_lt_q
  let g_fin : ℝ → ℂ := fun t ↦ opEntry ((qpHamiltonian v ω φ_fin ε (t : ℂ)) ^ m) 0 0
  have ⟨hg_per, hg_cont⟩ :=
    continuous_qpHamiltonian_pow_entry (ω := ω) (ε := ε) hφ_fin_l1 hper hcont m
  obtain ⟨N₁, hN₁⟩ := uniform_weyl_periodic_continuous hd hγ hω (hg_per 0 0) (hg_cont 0 0)
    (by positivity : 0 < δ / 4)
  have hBdy_lim := card_latticeBoxFinset_sub_div_tendsto_one d (m * R₀)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hBdy_lim ((δ / 4) / (2 * (M ^ m + 1)))
    (by positivity)
  refine ⟨max N₁ (max N₂ (m * R₀)), fun N hN θ ↦ ?_⟩
  have hN_ge_1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_ge_R : m * R₀ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hcard_pos : (0 : ℝ) < ((latticeBoxFinset (d := d) N).card : ℝ) := by
    rw [card_latticeBoxFinset]; positivity
  let A_N := toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ)) (latticeBoxFinset (d := d) N)
  let B_N := toSubMatrix (qpHamiltonian v ω φ_fin ε (θ : ℂ)) (latticeBoxFinset (d := d) N)
  have h1 : ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (A_N ^ m).trace -
      ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (B_N ^ m).trace‖ < δ / 4 := by
    rw [← smul_sub, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcard_pos), ← Matrix.trace_sub]
    calc ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ * ‖(A_N ^ m - B_N ^ m).trace‖
        ≤ ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
            ∑ j : latticeBoxFinset (d := d) N, ‖(A_N ^ m - B_N ^ m) j j‖ := by
          gcongr; exact norm_sum_le Finset.univ (Matrix.diag (A_N ^ m - B_N ^ m))
      _ ≤ ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
            ∑ _j : latticeBoxFinset (d := d) N, matZeroNorm (A_N ^ m - B_N ^ m) := by
          gcongr with j; exact norm_entry_le_rectMatZeroNorm _ j j
      _ = matZeroNorm (A_N ^ m - B_N ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            inv_mul_cancel_left₀ hcard_pos.ne']
      _ < δ / 4 := hDiff_mat N θ
  have hBdy_err :
      ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (B_N ^ m).trace -
        ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
          ∑ n ∈ latticeBoxFinset (d := d) N, g_fin (θ + dotOmega n ω)‖ < δ / 4 := by
    let innerBox : Finset (latticeBoxFinset (d := d) N) :=
      Finset.univ.filter fun x ↦ (x : Fin d → ℤ) ∈ latticeBoxFinset (d := d) (N - m * R₀)
    have hsub_univ : innerBox ⊆ Finset.univ := Finset.subset_univ _
    have hdiag_sum :
        (B_N ^ m).trace - ∑ n ∈ latticeBoxFinset (d := d) N, g_fin (θ + dotOmega n ω) =
          ∑ x ∈ Finset.univ \ innerBox,
            ((B_N ^ m) x x - g_fin (θ + dotOmega (x : Fin d → ℤ) ω)) := by
      have htr_BN : (B_N ^ m).trace =
          ∑ x : latticeBoxFinset (d := d) N, (B_N ^ m) x x := rfl
      have hg_sum : ∑ n ∈ latticeBoxFinset (d := d) N, g_fin (θ + dotOmega n ω) =
          ∑ x : latticeBoxFinset (d := d) N, g_fin (θ + dotOmega (x : Fin d → ℤ) ω) :=
        (Finset.sum_coe_sort (latticeBoxFinset (d := d) N)
          (fun n ↦ g_fin (θ + dotOmega n ω))).symm
      rw [htr_BN, hg_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sdiff hsub_univ]
      have hinner_zero : ∑ x ∈ innerBox,
          ((B_N ^ m) x x - g_fin (θ + dotOmega (x : Fin d → ℤ) ω)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx_in : (x : Fin d → ℤ) ∈ latticeBoxFinset (d := d) (N - m * R₀) :=
          (Finset.mem_filter.1 hx).2
        have hdiag_eq := toSubMatrix_pow_diag_eq_opEntry_pow_of_finite_range (ε := ε) θ R₀
          hφ_fin_support (hvbdd θ) m hN_ge_R x.1 hx_in x.2
        have hshift :=
          opEntry_qpHamiltonian_pow_eq_shift (ω := ω) (ε := ε) hφ_fin_l1 hper hcont m θ x.1 x.1
        rw [sub_self] at hshift
        change (B_N ^ m) ⟨x.1, x.2⟩ ⟨x.1, x.2⟩ - g_fin (θ + dotOmega x.1 ω) = 0
        rw [hdiag_eq, hshift]
        simp [g_fin]
      rw [hinner_zero, add_zero]
    rw [← smul_sub, hdiag_sum, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcard_pos)]
    have hB_pow : ∀ k : ℕ, matZeroNorm (B_N ^ k) ≤ M ^ k := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, pow_zero]
        have hne : (latticeBoxFinset (d := d) N).Nonempty := by
          rw [← Finset.card_pos, card_latticeBoxFinset]; positivity
        exact (matZeroNorm_one_of_nonempty hne).le
      | succ k ihk =>
        rw [pow_succ' B_N k, pow_succ' M k]
        exact (rectMatZeroNorm_mul_le _ _).trans
          (mul_le_mul (matZeroNorm_qpHamiltonian_le_bound hper hcont hW_fin hW_fin_le N θ)
            ihk (rectMatZeroNorm_nonneg _) hM)
    have hterm_bd : ∀ x ∈ (Finset.univ \ innerBox : Finset (latticeBoxFinset (d := d) N)),
        ‖(B_N ^ m) x x - g_fin (θ + dotOmega (x : Fin d → ℤ) ω)‖ ≤ 2 * M ^ m := by
      intro x _
      have h1 : ‖(B_N ^ m) x x‖ ≤ M ^ m :=
        (norm_entry_le_rectMatZeroNorm (B_N ^ m) x x).trans (hB_pow m)
      have h2 : ‖g_fin (θ + dotOmega (x : Fin d → ℤ) ω)‖ ≤ M ^ m := by
        dsimp only [g_fin]
        refine (norm_opEntry_le_opNorm _ 0 0).trans ?_
        by_cases hm : m = 0
        · subst hm
          rw [pow_zero, pow_zero]
          exact ContinuousLinearMap.norm_id_le
        · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hm)).trans
            (pow_le_pow_left₀ (norm_nonneg _)
              (opNorm_qpHamiltonian_le_bound hper hcont hW_fin hW_fin_le _) m)
      exact (norm_sub_le _ _).trans (by linarith)
    have hfrac_lt : ((Finset.univ \ innerBox : Finset (latticeBoxFinset (d := d) N)).card : ℝ) /
        ((latticeBoxFinset (d := d) N).card : ℝ) < (δ / 4) / (2 * (M ^ m + 1)) := by
      have hsub_box : latticeBoxFinset (d := d) (N - m * R₀) ⊆ latticeBoxFinset (d := d) N := by
        intro k hk; rw [mem_latticeBoxFinset] at hk ⊢; intro i; have := hk i; omega
      have hinner_card : innerBox.card = (latticeBoxFinset (d := d) (N - m * R₀)).card := by
        have hmap : innerBox.map ⟨Subtype.val, Subtype.val_injective⟩ =
            latticeBoxFinset (d := d) (N - m * R₀) := by
          ext k
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
            Finset.mem_univ, true_and, innerBox]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hk; exact ⟨⟨k, hsub_box hk⟩, hk, rfl⟩
        rw [← hmap, Finset.card_map]
      have hcard_sdiff :
          ((Finset.univ \ innerBox : Finset (latticeBoxFinset (d := d) N)).card : ℝ) =
            ((latticeBoxFinset (d := d) N).card : ℝ) -
              ((latticeBoxFinset (d := d) (N - m * R₀)).card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hsub_univ, Finset.card_univ, Fintype.card_coe, hinner_card,
          Nat.cast_sub (Finset.card_le_card hsub_box)]
      rw [hcard_sdiff, sub_div, div_self hcard_pos.ne']
      have hdist := hN₂ N hN_ge_2
      rw [Real.dist_eq, abs_sub_comm] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    calc ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ‖∑ x ∈ (Finset.univ \ innerBox : Finset (latticeBoxFinset (d := d) N)),
            ((B_N ^ m) x x - g_fin (θ + dotOmega (x : Fin d → ℤ) ω))‖
        ≤ ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ x ∈ (Finset.univ \ innerBox : Finset (latticeBoxFinset (d := d) N)),
            ‖(B_N ^ m) x x - g_fin (θ + dotOmega (x : Fin d → ℤ) ω)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ _x ∈ (Finset.univ \ innerBox : Finset (latticeBoxFinset (d := d) N)),
            (2 * M ^ m) := by
          gcongr with x hx; exact hterm_bd x hx
      _ = (((Finset.univ \ innerBox : Finset (latticeBoxFinset (d := d) N)).card : ℝ) /
            ((latticeBoxFinset (d := d) N).card : ℝ)) * (2 * M ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (((Finset.univ \ innerBox : Finset (latticeBoxFinset (d := d) N)).card : ℝ) /
            ((latticeBoxFinset (d := d) N).card : ℝ)) * (2 * (M ^ m + 1)) := by
          gcongr; linarith
      _ < ((δ / 4) / (2 * (M ^ m + 1))) * (2 * (M ^ m + 1)) :=
          mul_lt_mul_of_pos_right hfrac_lt (by positivity)
      _ = δ / 4 := by
          have hpos : 0 < 2 * (M ^ m + 1) := by positivity
          field_simp [hpos.ne']
  have hWeyl := hN₁ N hN_ge_1 θ
  have hInt_diff : ‖(∫ x in (0 : ℝ)..1, g_fin x) -
      ∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0‖ < δ / 4 := by
    obtain ⟨_, hg_cont_full⟩ :=
      continuous_qpHamiltonian_pow_entry (ω := ω) (ε := ε) hφ hper hcont m
    have hint1 : IntervalIntegrable g_fin volume 0 1 := (hg_cont 0 0).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0) volume 0 1 :=
      (hg_cont_full 0 0).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hbd_const : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
        ‖g_fin x - opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0‖ ≤
          (m : ℝ) * M ^ (m - 1) * (‖ε‖ * tailTarget) := fun x _ ↦ by
      have h1 : ‖g_fin x - opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0‖ ≤
          ‖qpHamiltonian v ω φ ε (x : ℂ) ^ m - qpHamiltonian v ω φ_fin ε (x : ℂ) ^ m‖ := by
        rw [← opEntry_sub, norm_sub_rev]
        exact norm_opEntry_le_opNorm _ 0 0
      exact h1.trans (hDiff_op_le x)
    have hint_le : ‖∫ x in (0 : ℝ)..1,
        (g_fin x - opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0)‖ ≤
        (m : ℝ) * M ^ (m - 1) * (‖ε‖ * tailTarget) := by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd_const
    exact hint_le.trans_lt hTail_lt_q
  calc ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (A_N ^ m).trace -
        ∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0‖
      = ‖(((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (A_N ^ m).trace -
            ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (B_N ^ m).trace) +
          (((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (B_N ^ m).trace -
            ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
              ∑ n ∈ latticeBoxFinset (d := d) N, g_fin (θ + dotOmega n ω)) +
          (((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
              ∑ n ∈ latticeBoxFinset (d := d) N, g_fin (θ + dotOmega n ω) -
            ∫ x in (0 : ℝ)..1, g_fin x) +
          ((∫ x in (0 : ℝ)..1, g_fin x) -
            ∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0)‖ := by
          congr 1; ring
    _ ≤ ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (A_N ^ m).trace -
            ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (B_N ^ m).trace‖ +
          ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ • (B_N ^ m).trace -
            ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
              ∑ n ∈ latticeBoxFinset (d := d) N, g_fin (θ + dotOmega n ω)‖ +
          ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
              ∑ n ∈ latticeBoxFinset (d := d) N, g_fin (θ + dotOmega n ω) -
            ∫ x in (0 : ℝ)..1, g_fin x‖ +
          ‖(∫ x in (0 : ℝ)..1, g_fin x) -
            ∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ < δ / 4 + δ / 4 + δ / 4 + δ / 4 := by
        exact add_lt_add (add_lt_add (add_lt_add h1 hBdy_err) hWeyl) hInt_diff
    _ = δ := by ring

/-- Uniform-in-`θ` Cauchy property for normalized continuous spectral averages on
`latticeBoxFinset N`. -/
theorem uniform_functional_trace_cauchy {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {v : ℂ → ℂ}
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0))
    {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤) {ε : ℂ}
    (hSA : ∀ θ : ℝ, IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ)))
    {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N₁ ≥ N₀, ∀ N₂ ≥ N₀, ∀ θ₁ θ₂ : ℝ,
      |((latticeBoxFinset (d := d) N₁).card : ℝ)⁻¹ *
          ∑ i : latticeBoxFinset (d := d) N₁,
            f ((isHermitian_toSubMatrix (hSA θ₁) (latticeBoxFinset (d := d) N₁)).eigenvalues i) -
        ((latticeBoxFinset (d := d) N₂).card : ℝ)⁻¹ *
          ∑ i : latticeBoxFinset (d := d) N₂,
            f ((isHermitian_toSubMatrix (hSA θ₂)
              (latticeBoxFinset (d := d) N₂)).eigenvalues i)| < δ := by
  let W_norm : ℝ := (sobolevNorm 0 (hoppingOp φ)).toReal
  have hW_fin : sobolevNorm 0 (hoppingOp φ) < ⊤ := by
    rw [sobolevNorm_hoppingOp 0 hφ]
    simpa using hφ
  let M : ℝ := ‖ε‖ * W_norm + stripSupNorm 0 v + 1
  have hH_le (t : ℝ) : ‖qpHamiltonian v ω φ ε (t : ℂ)‖ ≤ M :=
    opNorm_qpHamiltonian_le_bound hper hcont hW_fin le_rfl t
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf.continuousOn (δ / 4)
    (by positivity)
  let L_P : ℝ := ∑ m ∈ Finset.range (P.natDegree + 1), |P.coeff m|
  let η : ℝ := (δ / 4) / (L_P + 1)
  have hη : 0 < η := by positivity
  have hPow : ∀ m ∈ Finset.range (P.natDegree + 1), ∃ N_m : ℕ, ∀ N ≥ N_m, ∀ θ : ℝ,
      ‖((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
          ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ))
            (latticeBoxFinset (d := d) N)) ^ m).trace -
        ∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0‖ < η :=
    fun m _ ↦ uniform_power_trace_tendsto hd hγ hω hper hcont hφ ε m hη
  choose N_m hN_m using hPow
  let N₀ : ℕ := (Finset.range (P.natDegree + 1)).sup fun m ↦
    if hm : m ∈ Finset.range (P.natDegree + 1) then N_m m hm else 0
  let L_lim : ℝ := ∑ m ∈ Finset.range (P.natDegree + 1),
    P.coeff m * (∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0).re
  have hAvg_P (N : ℕ) (hN : N₀ ≤ N) (θ : ℝ) :
      |((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ i : latticeBoxFinset (d := d) N,
            P.eval ((isHermitian_toSubMatrix (hSA θ) (latticeBoxFinset (d := d) N)).eigenvalues i) -
        L_lim| < δ / 4 := by
    let hHN := isHermitian_toSubMatrix (hSA θ) (latticeBoxFinset (d := d) N)
    have hLHS :
        ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ i : latticeBoxFinset (d := d) N, P.eval (hHN.eigenvalues i) =
        ∑ m ∈ Finset.range (P.natDegree + 1),
          P.coeff m * (((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
            ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ))
              (latticeBoxFinset (d := d) N)) ^ m).trace.re) := by
      simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_comm
        (s := Finset.univ) (t := Finset.range (P.natDegree + 1)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m (_ : m ∈ Finset.range (P.natDegree + 1)) ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
      have htr_eq : ∑ i : latticeBoxFinset (d := d) N, hHN.eigenvalues i ^ m =
          ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ))
            (latticeBoxFinset (d := d) N)) ^ m).trace.re := by
        have htr := hHN.trace_pow_eq_sum_eigenvalues_pow m
        have htr_re := congrArg Complex.re htr
        rw [Complex.re_sum] at htr_re
        rw [htr_re]
        refine Finset.sum_congr rfl fun (i : latticeBoxFinset (d := d) N) _ ↦ ?_
        simp [← Complex.ofReal_pow]
      rw [htr_eq]
    rw [hLHS]
    dsimp only [L_lim]
    rw [← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.range (P.natDegree + 1),
          (P.coeff m * (((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
            ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ))
              (latticeBoxFinset (d := d) N)) ^ m).trace.re) -
          P.coeff m * (∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0).re)|
        ≤ ∑ m ∈ Finset.range (P.natDegree + 1),
          |P.coeff m * (((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
            ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ))
              (latticeBoxFinset (d := d) N)) ^ m).trace.re) -
          P.coeff m * (∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (P.natDegree + 1), |P.coeff m| * η := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hleN : N_m m hm ≤ N := by
            have h1 := Finset.le_sup (f := fun k ↦ if hk : k ∈ Finset.range (P.natDegree + 1)
              then N_m k hk else 0) hm
            simp only [hm, ↓reduceDIte] at h1
            exact h1.trans hN
          have hpow := hN_m m hm N hleN θ
          have hre_eq : (((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ •
                ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ))
                  (latticeBoxFinset (d := d) N)) ^ m).trace -
              ∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0).re =
              ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
                ((toSubMatrix (qpHamiltonian v ω φ ε (θ : ℂ))
                  (latticeBoxFinset (d := d) N)) ^ m).trace.re -
              (∫ x in (0 : ℝ)..1, opEntry ((qpHamiltonian v ω φ ε (x : ℂ)) ^ m) 0 0).re := by
            simp [Complex.real_smul]
          exact (hre_eq ▸ Complex.abs_re_le_norm _).trans hpow.le
      _ = L_P * η := by rw [← Finset.sum_mul]
      _ < δ / 4 := by
          dsimp only [η]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < L_P + 1)]
          nlinarith [show 0 ≤ L_P from Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  have hAvg_fP (N : ℕ) (θ : ℝ) :
      |((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ i : latticeBoxFinset (d := d) N,
            f ((isHermitian_toSubMatrix (hSA θ) (latticeBoxFinset (d := d) N)).eigenvalues i) -
        ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ i : latticeBoxFinset (d := d) N,
            P.eval ((isHermitian_toSubMatrix (hSA θ)
              (latticeBoxFinset (d := d) N)).eigenvalues i)| < δ / 4 := by
    let hHN := isHermitian_toSubMatrix (hSA θ) (latticeBoxFinset (d := d) N)
    have hcard_pos : (0 : ℝ) < ((latticeBoxFinset (d := d) N).card : ℝ) := by
      rw [card_latticeBoxFinset]; positivity
    have hne : (Finset.univ : Finset (latticeBoxFinset (d := d) N)).Nonempty :=
      ⟨⟨0, mem_latticeBoxFinset.2 fun _ ↦ by simp⟩, Finset.mem_univ _⟩
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hcard_pos), ← Finset.sum_sub_distrib]
    calc ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          |∑ i : latticeBoxFinset (d := d) N,
            (f (hHN.eigenvalues i) - P.eval (hHN.eigenvalues i))|
        ≤ ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ i : latticeBoxFinset (d := d) N,
            |f (hHN.eigenvalues i) - P.eval (hHN.eigenvalues i)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ < ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ _i : latticeBoxFinset (d := d) N, (δ / 4) := by
          refine mul_lt_mul_of_pos_left
            (Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_) (inv_pos.2 hcard_pos)
          have heig_mem : hHN.eigenvalues i ∈ Set.Icc (-M) M := by
            have hbd := (abs_eigenvalue_toSubMatrix_le hHN i).trans (hH_le θ)
            exact abs_le.1 hbd
          rw [abs_sub_comm]
          exact hP (hHN.eigenvalues i) heig_mem
      _ = δ / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            inv_mul_cancel_left₀ hcard_pos.ne']
  refine ⟨N₀, fun N₁ hN₁ N₂ hN₂ θ₁ θ₂ ↦ ?_⟩
  let a₁ := ((latticeBoxFinset (d := d) N₁).card : ℝ)⁻¹ *
    ∑ i : latticeBoxFinset (d := d) N₁,
      f ((isHermitian_toSubMatrix (hSA θ₁) (latticeBoxFinset (d := d) N₁)).eigenvalues i)
  let p₁ := ((latticeBoxFinset (d := d) N₁).card : ℝ)⁻¹ *
    ∑ i : latticeBoxFinset (d := d) N₁,
      P.eval ((isHermitian_toSubMatrix (hSA θ₁) (latticeBoxFinset (d := d) N₁)).eigenvalues i)
  let a₂ := ((latticeBoxFinset (d := d) N₂).card : ℝ)⁻¹ *
    ∑ i : latticeBoxFinset (d := d) N₂,
      f ((isHermitian_toSubMatrix (hSA θ₂) (latticeBoxFinset (d := d) N₂)).eigenvalues i)
  let p₂ := ((latticeBoxFinset (d := d) N₂).card : ℝ)⁻¹ *
    ∑ i : latticeBoxFinset (d := d) N₂,
      P.eval ((isHermitian_toSubMatrix (hSA θ₂) (latticeBoxFinset (d := d) N₂)).eigenvalues i)
  have h1 : |a₁ - p₁| < δ / 4 := hAvg_fP N₁ θ₁
  have h2 : |p₁ - L_lim| < δ / 4 := hAvg_P N₁ hN₁ θ₁
  have h3 : |L_lim - p₂| < δ / 4 := by rw [abs_sub_comm]; exact hAvg_P N₂ hN₂ θ₂
  have h4 : |p₂ - a₂| < δ / 4 := by rw [abs_sub_comm]; exact hAvg_fP N₂ θ₂
  calc |a₁ - a₂|
      = |(a₁ - p₁) + ((p₁ - L_lim) + ((L_lim - p₂) + (p₂ - a₂)))| := by congr 1; ring
    _ ≤ |a₁ - p₁| + |(p₁ - L_lim) + ((L_lim - p₂) + (p₂ - a₂))| := abs_add_le _ _
    _ ≤ |a₁ - p₁| + (|p₁ - L_lim| + |(L_lim - p₂) + (p₂ - a₂)|) :=
        add_le_add le_rfl (abs_add_le _ _)
    _ ≤ |a₁ - p₁| + (|p₁ - L_lim| + (|L_lim - p₂| + |p₂ - a₂|)) :=
        add_le_add le_rfl (add_le_add le_rfl (abs_add_le _ _))
    _ < δ / 4 + (δ / 4 + (δ / 4 + δ / 4)) :=
        add_lt_add h1 (add_lt_add h2 (add_lt_add h3 h4))
    _ = δ := by ring

end TraceAsymptotics

end Papers.arxiv_2408_01913
