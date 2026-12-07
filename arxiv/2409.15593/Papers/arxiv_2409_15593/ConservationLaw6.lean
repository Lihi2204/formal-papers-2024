module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rehana Naz, Willy Hereman, "Lie symmetries,
   closed-form solutions, and conservation laws of a constitutive equation modeling stress in
   elastic materials", arXiv:2409.15593 (v3), https://arxiv.org/abs/2409.15593v3. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15593.Basic
public import Papers.arxiv_2409_15593.ConservationLawsBase
public import Papers.arxiv_2409_15593.HypergeometricConservation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Rank Conservation Law 6 (Density Rank `2n + 3`)

Formalization of the first additional infinite family of higher-rank conservation laws
(Conservation Law 6, density rank `2n + 3`, flux rank `3n + 3`) for the constitutive
elastic-material PDE system `σ_y = δ u_{tt}`, `u_y = (1 / δ) σ (β + σ²)^n`, including the
general density ansatz, its on-shell divergence reduction to the first-order scalar ODE for
`F(σ)`, the Pfaff hypergeometric ODE solution, closed-form polynomial reductions at `n = 1, 2, 3`,
and a non-degenerate global solution witness, proved under standard Lean axioms.

## Main declarations

- `consLaw6Flux`, `consLaw6DensityAnsatz`, `consLaw6_ansatz_divergence`,
  `consLaw6Ansatz_isConservationLawOn_of_ode`:
  rank-`(3n + 3)` flux, rank-`(2n + 3)` density ansatz `σ³ F(σ) + δ² σ u_t²`, on-shell
  divergence-to-ODE reduction, and sufficiency of the generating scalar ODE.
- `consLaw6SolF`, `consLaw6SolF_ode`, `consLaw6Density`, `consLaw6Density_eq_solF`,
  `consLaw6Density_eq_ansatz`, `consLaw6_isConservationLawOn`, `consLaw6_rankUniform`:
  first-order ODE solution via `Real.ordinaryHypergeometricPfaff`, hypergeometric conserved
  density, conservation-law proof on `C¹ × C²` solutions, and rank uniformity.
- `consLaw6Density_n1_eq`..`consLaw6Flux_n3_eq`,
  `consLaw6_poly_n1_isConservationLawOn`..`consLaw6_poly_n3_isConservationLawOn`,
  `consLaw6_linearStress_witness`:
  closed-form polynomial reductions at `n = 1, 2, 3` (valid for all real `β`) and explicit
  strictly positive density witness on `linearStressSol`.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v3`), Section 6.5 (`\label{compute-newconslaw}`, lines 1932--2039):
`\label{Tyn1rank5}`,
`\label{Tyn-rank2nplus3-final}`.

## Formalization Notes

Documented with counterexamples in `README.md#formalization-notes` and `Errata.lean`:
- In `\label{Tyn1rank5}`, and
  `\label{formTyn-rank2nplus3}`, the quadratic `u_t²` term requires `δ² σ u_t²` (printed
  `δ σ u_t²` holds only at `δ = 1`); in `\label{Tyn-rank2nplus3-final}`, substituting `c = 0`
  from `\label{solFsigma}` into `σ³ F(σ) + δ² σ u_t²` gives coefficient `β^(n+1) / (n + 1)` on
  the first hypergeometric term (without the spurious `1 / 3`) plus `δ² σ u_t²`.
- In `\label{Ttn1rank12}` (`n = 3` flux of Law 6), expanding the printed factored line
  `(1 / 4) δ ((β - 7 σ²)(β + σ²)³ - β⁴) u_t - (1 / 3) δ³ u_t³` gives `(9 / 2) β² σ²` inside
  `-δ σ² (...) u_t` rather than `(9 / 10) β² σ²`.
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff

/-! ### 1. Internal Analytic Helpers -/

private lemma partialFst_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ c * F q) p = c * partialFst F p := by
  simpa only [smul_eq_mul] using partialFst_const_smul c F p

private lemma partialSnd_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ c * F q) p = c * partialSnd F p := by
  simpa only [smul_eq_mul] using partialSnd_const_smul c F p

private lemma neg_sq_div_lt_half {β : ℝ} (hβ : 0 < β) (s : ℝ) : -s ^ 2 / β < 1 / 2 := by
  have hle : -s ^ 2 / β ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s)) hβ.le
  linarith

private lemma contDiff_pfaff_neg_sq_div {a b c β : ℝ} (hβ : 0 < β) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun s : ℝ ↦ Real.ordinaryHypergeometricPfaff a b c (-s ^ 2 / β)) := by
  have harg : ContDiff ℝ k (fun s : ℝ ↦ -s ^ 2 / β) := ((contDiff_id.pow 2).neg).div_const β
  exact contDiffOn_univ.mp ((Real.contDiffOn_ordinaryHypergeometricPfaff a b c).comp
    harg.contDiffOn fun s _ ↦ neg_sq_div_lt_half hβ s)

private lemma eq_of_hasDerivAt_and_zero {f g f' : ℝ → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hg : ∀ x : ℝ, HasDerivAt g (f' x) x) (s : ℝ) :
    f s = g s := by
  have hd : ∀ x : ℝ, HasDerivAt (f - g) 0 x := fun x ↦
    ((hf x).sub (hg x)).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) s 0
  simp only [Pi.sub_apply, hf0, hg0, sub_self] at hconst
  exact sub_eq_zero.mp hconst

private noncomputable def stressPow (β n s : ℝ) : ℝ := s * (β + s ^ 2) ^ n

private noncomputable def stressPowDeriv (β n s : ℝ) : ℝ :=
  (β + s ^ 2) ^ n + 2 * n * s ^ 2 * (β + s ^ 2) ^ (n - 1)

private lemma contDiff_rpow_quad_scalar {β m : ℝ}
    (hm : 0 < β ∨ ∃ j : ℕ, m = j) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun s : ℝ ↦ (β + s ^ 2) ^ m) := by
  rcases hm with hβ_pos | ⟨j, rfl⟩
  · exact (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun s ↦ by positivity
  · have hfun : (fun s : ℝ ↦ (β + s ^ 2) ^ (j : ℝ)) = fun s ↦ (β + s ^ 2) ^ j :=
      funext fun s ↦ Real.rpow_natCast _ j
    rw [hfun]; exact (contDiff_const.add (contDiff_id.pow 2)).pow j

private lemma hasDerivAt_stressPow {β n : ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j) (s : ℝ) :
    HasDerivAt (stressPow β n) (stressPowDeriv β n s) s := by
  have hbase : HasDerivAt (fun x : ℝ ↦ β + x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add β
  rcases hβ with hβ_pos | ⟨j, rfl⟩
  · have hrpow := (Real.hasDerivAt_rpow_const (x := β + s ^ 2) (p := n)
      (Or.inl (by positivity))).comp s hbase
    exact ((hasDerivAt_id' s).mul hrpow).congr_deriv (by
      dsimp only [Function.comp_def, stressPowDeriv]; ring)
  · rcases j with _ | m
    · have hfun : stressPow β (0 : ℕ) = fun x ↦ x := by
        ext x; simp [stressPow]
      rw [hfun]
      exact (hasDerivAt_id' s).congr_deriv (by simp [stressPowDeriv])
    · have hfun : stressPow β ((m + 1 : ℕ) : ℝ) = fun x ↦ x * (β + x ^ 2) ^ (m + 1) := by
        ext x; dsimp only [stressPow]; rw [Real.rpow_natCast]
      rw [hfun]
      have hpow := (hasDerivAt_pow (m + 1) (β + s ^ 2)).comp s hbase
      refine ((hasDerivAt_id' s).mul hpow).congr_deriv ?_
      dsimp only [Function.comp_def, stressPowDeriv]
      rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast]
      push_cast; ring

private noncomputable def law67Factor (β n s : ℝ) : ℝ :=
  β ^ (n + 1) - (β - (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ n

private lemma law67Factor_eq_rpow_sub {β n : ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j) (s : ℝ) :
    law67Factor β n s =
      β ^ (n + 1) - (β + s ^ 2) ^ (n + 1) + 2 * (n + 1) * s * stressPow β n s := by
  dsimp only [law67Factor, stressPow]
  have hpow : (β + s ^ 2) ^ (n + 1) = (β + s ^ 2) * (β + s ^ 2) ^ n := by
    rcases hβ with hβ_pos | ⟨j, rfl⟩
    · rw [Real.rpow_add_one (by positivity) n, mul_comm]
    · rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast, Real.rpow_natCast, pow_succ']
  rw [hpow]; ring

private lemma contDiff_law67Factor {β n : ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j) {k : WithTop ℕ∞} :
    ContDiff ℝ k (law67Factor β n) :=
  contDiff_const.sub (((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).mul
    (contDiff_rpow_quad_scalar hβ)))

private lemma hasDerivAt_law67Factor {β n : ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j) (s : ℝ) :
    HasDerivAt (law67Factor β n) (2 * (n + 1) * s * stressPowDeriv β n s) s := by
  have hfun : law67Factor β n = fun x ↦
      β ^ (n + 1) - (β + x ^ 2) ^ (n + 1) + 2 * (n + 1) * (x * stressPow β n x) := by
    ext x; rw [law67Factor_eq_rpow_sub hβ x]; ring
  rw [hfun]
  have hbase : HasDerivAt (fun x : ℝ ↦ β + x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add β
  have hrpow1 : HasDerivAt (fun x : ℝ ↦ (β + x ^ 2) ^ (n + 1))
      (2 * (n + 1) * stressPow β n s) s := by
    rcases hβ with hβ_pos | ⟨j, rfl⟩
    · have hp := (Real.hasDerivAt_rpow_const (x := β + s ^ 2) (p := n + 1)
        (Or.inl (by positivity))).comp s hbase
      refine hp.congr_deriv ?_
      dsimp only [Function.comp_def, stressPow]
      rw [show n + 1 - 1 = n by ring]; ring
    · have hp : (fun x : ℝ ↦ (β + x ^ 2) ^ ((j : ℝ) + 1)) =
          fun x ↦ (β + x ^ 2) ^ (j + 1) := by
        ext x; rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
      rw [hp]
      refine ((hasDerivAt_pow (j + 1) (β + s ^ 2)).comp s hbase).congr_deriv ?_
      dsimp only [Function.comp_def, stressPow]
      rw [Nat.add_sub_cancel, Real.rpow_natCast]; push_cast; ring
  have hprod := ((hasDerivAt_id' s).mul (hasDerivAt_stressPow hβ s)).const_mul (2 * (n + 1))
  exact (((hasDerivAt_const s (β ^ (n + 1))).sub hrpow1).add hprod).congr_deriv (by ring)

/-! ### 2. Conservation Law 6: Density Ansatz, Generating ODE, and Hypergeometric Pair -/

/-- Conserved flux `T^t` of the rank-`(2n + 3)` conservation law (Conservation Law 6):
`(δ / (n + 1)) ((β - (2n + 1) σ²)(β + σ²)^n - β^(n + 1)) u_t - (1 / 3) δ³ u_t³`. -/
noncomputable def consLaw6Flux (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (δ / (n + 1)) * ((β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n - β ^ (n + 1)) *
      partialSnd u p -
    (1 / 3) * δ ^ 3 * partialSnd u p ^ 3

/-- Function-level definition of `consLaw6Flux`. -/
theorem consLaw6Flux_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw6Flux δ β n σ u = fun p ↦
      (δ / (n + 1)) * ((β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n - β ^ (n + 1)) *
          partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- Pointwise evaluation of `consLaw6Flux`. -/
@[simp] theorem consLaw6Flux_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw6Flux δ β n σ u p =
      (δ / (n + 1)) * ((β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n - β ^ (n + 1)) *
          partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- General rank-`(2n + 3)` conserved-density ansatz `T^y = σ³ F(σ) + δ² σ u_t²` with unknown
scalar function `F(σ)`. -/
noncomputable def consLaw6DensityAnsatz (δ : ℝ) (F : ℝ → ℝ) (σ u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  σ p ^ 3 * F (σ p) + δ ^ 2 * σ p * partialSnd u p ^ 2

/-- Function-level definition of `consLaw6DensityAnsatz`. -/
theorem consLaw6DensityAnsatz_def (δ : ℝ) (F : ℝ → ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw6DensityAnsatz δ F σ u = fun p ↦
      σ p ^ 3 * F (σ p) + δ ^ 2 * σ p * partialSnd u p ^ 2 := by rfl

/-- Pointwise evaluation of `consLaw6DensityAnsatz`. -/
@[simp] theorem consLaw6DensityAnsatz_apply (δ : ℝ) (F : ℝ → ℝ) (σ u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    consLaw6DensityAnsatz δ F σ u p =
      σ p ^ 3 * F (σ p) + δ ^ 2 * σ p * partialSnd u p ^ 2 := by rfl

/-- On `C¹ × C²` solutions of the constitutive PDE system (`0 < β` or natural `n`, `n + 1 ≠ 0`),
substituting `consLaw6DensityAnsatz δ F` and `consLaw6Flux δ β n` into `D_y T^y + D_t T^t` reduces
the divergence to the generating first-order scalar ODE residual multiplied by `σ_y`. -/
theorem consLaw6_ansatz_divergence {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {F : ℝ → ℝ}
    {σ u : ℝ × ℝ → ℝ} (hsol : IsConstitutiveSolOn δ β n Ω σ u)
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) (hn : n + 1 ≠ 0) (hF : ContDiff ℝ 1 F)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (consLaw6DensityAnsatz δ F σ u) p + partialSnd (consLaw6Flux δ β n σ u) p =
      (σ p ^ 3 * deriv F (σ p) + 3 * σ p ^ 2 * F (σ p) -
        (1 / (n + 1)) *
          (β ^ (n + 1) - (β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n)) *
        partialFst σ p := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ1, hu2, heq⟩
  have hut1 : ContDiffOn ℝ 1 (partialSnd u) Ω := hu2.partialSnd (n := 1) hΩ
  let P : ℝ → ℝ := fun s ↦ s ^ 3 * F s
  have hP_cd : ContDiff ℝ 1 P := (contDiff_id.pow 3).mul hF
  have hP_hd : HasDerivAt P (σ p ^ 3 * deriv F (σ p) + 3 * σ p ^ 2 * F (σ p)) (σ p) := by
    have hFd : DifferentiableAt ℝ F (σ p) := (hF.differentiable one_ne_zero) (σ p)
    exact ((hasDerivAt_pow 3 (σ p)).mul hFd.hasDerivAt).congr_deriv (by push_cast; ring)
  have hS_cd : ContDiffOn ℝ 1 (fun q ↦ P (σ q)) Ω := hP_cd.comp_contDiffOn hσ1
  have hU_cd : ContDiffOn ℝ 1 (fun q ↦ δ ^ 2 * (σ q * partialSnd u q ^ 2)) Ω :=
    contDiffOn_const.mul (hσ1.mul (hut1.pow 2))
  have hTy_eq : consLaw6DensityAnsatz δ F σ u = fun q ↦
      P (σ q) + δ ^ 2 * (σ q * partialSnd u q ^ 2) := by
    ext q; simp only [consLaw6DensityAnsatz_apply, P]; ring
  have hS_fst : partialFst (fun q ↦ P (σ q)) p =
      (σ p ^ 3 * deriv F (σ p) + 3 * σ p ^ 2 * F (σ p)) * partialFst σ p := by
    rw [← hP_hd.deriv]
    exact partialFst_comp_scalar hP_hd.differentiableAt (hσ1.differentiableAt_fst hΩ le_rfl hp)
  have hTy : partialFst (consLaw6DensityAnsatz δ F σ u) p =
      (σ p ^ 3 * deriv F (σ p) + 3 * σ p ^ 2 * F (σ p)) * partialFst σ p +
        δ ^ 2 * (partialFst σ p * partialSnd u p ^ 2 +
          2 * σ p * partialSnd u p * partialFst (partialSnd u) p) := by
    rw [hTy_eq, hS_cd.partialFst_add hU_cd hΩ hp, hS_fst, partialFst_const_mul_eq,
      hσ1.partialFst_mul (hut1.pow 2) hΩ hp,
      partialFst_pow 2 (hut1.differentiableAt_fst hΩ le_rfl hp)]
    push_cast; ring
  have hQ_cd : ContDiffOn ℝ 1 (fun q ↦ law67Factor β n (σ q)) Ω :=
    (contDiff_law67Factor hβ).comp_contDiffOn hσ1
  have hQ_snd : partialSnd (fun q ↦ law67Factor β n (σ q)) p =
      2 * (n + 1) * σ p * stressPowDeriv β n (σ p) * partialSnd σ p := by
    have hd := hasDerivAt_law67Factor hβ (σ p)
    rw [← hd.deriv]
    exact partialSnd_comp_scalar hd.differentiableAt (hσ1.differentiableAt_snd hΩ le_rfl hp)
  have hTt_eq : consLaw6Flux δ β n σ u = fun q ↦
      (-(δ / (n + 1))) * (law67Factor β n (σ q) * partialSnd u q) -
        ((1 / 3) * δ ^ 3) * partialSnd u q ^ 3 := by
    ext q; simp only [consLaw6Flux_apply, law67Factor]; ring
  have hTt : partialSnd (consLaw6Flux δ β n σ u) p =
      -(δ / (n + 1)) * (2 * (n + 1) * σ p * stressPowDeriv β n (σ p) * partialSnd σ p *
          partialSnd u p + law67Factor β n (σ p) * partialSnd (partialSnd u) p) -
        δ ^ 3 * partialSnd u p ^ 2 * partialSnd (partialSnd u) p := by
    rw [hTt_eq,
      (contDiffOn_const.mul (hQ_cd.mul hut1)).partialSnd_sub
        (contDiffOn_const.mul (hut1.pow 3)) hΩ hp,
      partialSnd_const_mul_eq, hQ_cd.partialSnd_mul hut1 hΩ hp, hQ_snd,
      partialSnd_const_mul_eq, partialSnd_pow 3 (hut1.differentiableAt_snd hΩ le_rfl hp)]
    push_cast; ring
  have hu_ty : partialFst (partialSnd u) p =
      (1 / δ) * stressPowDeriv β n (σ p) * partialSnd σ p := by
    have he2 : Set.EqOn (partialFst u) (fun q ↦ (1 / δ) * stressPow β n (σ q)) Ω := fun q hq ↦ by
      dsimp only [stressPow]; rw [(heq q hq).2]; ring
    have hP_snd : partialSnd (fun q ↦ stressPow β n (σ q)) p =
        stressPowDeriv β n (σ p) * partialSnd σ p := by
      have hd := hasDerivAt_stressPow hβ (σ p)
      rw [← hd.deriv]
      exact partialSnd_comp_scalar hd.differentiableAt (hσ1.differentiableAt_snd hΩ le_rfl hp)
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu2 hp,
      partialSnd_congrOn hΩ hp he2, partialSnd_const_mul_eq, hP_snd]; ring
  rw [hTy, hTt, hu_ty, (heq p hp).1]
  dsimp only [law67Factor]
  field_simp [hδ, hn]; ring

/-- Any `C¹` function `F` solving the first-order scalar ODE
`s³ F'(s) + 3 s² F(s) = (1 / (n + 1)) (β^(n + 1) - (β - (2n + 1) s²) (β + s²)^n)` yields a
conservation law `(consLaw6DensityAnsatz δ F, consLaw6Flux δ β n)` on `C¹ × C²` solutions. -/
theorem consLaw6Ansatz_isConservationLawOn_of_ode {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {F : ℝ → ℝ}
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) (hn : n + 1 ≠ 0) (hF : ContDiff ℝ 1 F)
    (hode : ∀ s : ℝ, s ^ 3 * deriv F s + 3 * s ^ 2 * F s =
      (1 / (n + 1)) * (β ^ (n + 1) - (β - (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ n)) :
    IsConservationLawOn 1 2 δ β n Ω (consLaw6DensityAnsatz δ F) (consLaw6Flux δ β n) := by
  rw [isConservationLawOn_iff]
  intro σ u hsol _ _ p hp
  rw [consLaw6_ansatz_divergence hsol hβ hn hF hp, hode (σ p), sub_self, zero_mul]

/-- General solution `F(σ)` of the first-order scalar ODE
`σ³ F' + 3 σ² F = (1 / (n + 1)) (β^(n+1) - (β - (2n + 1) σ²) (β + σ²)^n)` for the rank-`(2n + 3)`
conservation law, expressed globally via `Real.ordinaryHypergeometricPfaff`. -/
noncomputable def consLaw6SolF (β n c : ℝ) (s : ℝ) : ℝ :=
  β ^ (n + 1) / ((n + 1) * s ^ 2) + c / s ^ 3 -
    (β ^ (n + 1) / ((n + 1) * s ^ 2)) *
      Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-s ^ 2 / β) +
    ((2 * n + 1) / (3 * (n + 1))) * β ^ n *
      Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-s ^ 2 / β)

/-- Function-level definition of `consLaw6SolF`. -/
theorem consLaw6SolF_def (β n c : ℝ) :
    consLaw6SolF β n c = fun s ↦
      β ^ (n + 1) / ((n + 1) * s ^ 2) + c / s ^ 3 -
        (β ^ (n + 1) / ((n + 1) * s ^ 2)) *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-s ^ 2 / β) +
        ((2 * n + 1) / (3 * (n + 1))) * β ^ n *
          Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-s ^ 2 / β) := by rfl

/-- Pointwise evaluation of `consLaw6SolF`. -/
@[simp] theorem consLaw6SolF_apply (β n c : ℝ) (s : ℝ) :
    consLaw6SolF β n c s =
      β ^ (n + 1) / ((n + 1) * s ^ 2) + c / s ^ 3 -
        (β ^ (n + 1) / ((n + 1) * s ^ 2)) *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-s ^ 2 / β) +
        ((2 * n + 1) / (3 * (n + 1))) * β ^ n *
          Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-s ^ 2 / β) := by rfl

private noncomputable def consLaw6StressTerm (β n s : ℝ) : ℝ :=
  (β ^ (n + 1) / (n + 1)) * s -
    (β ^ (n + 1) / (n + 1)) * s *
      Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-s ^ 2 / β) +
    ((2 * n + 1) / (3 * (n + 1))) * β ^ n * s ^ 3 *
      Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-s ^ 2 / β)

private lemma contDiff_consLaw6StressTerm {β n : ℝ} (hβ : 0 < β) {k : WithTop ℕ∞} :
    ContDiff ℝ k (consLaw6StressTerm β n) := by
  refine ((contDiff_const.mul contDiff_id).sub
    ((contDiff_const.mul contDiff_id).mul (contDiff_pfaff_neg_sq_div hβ))).add
    ((contDiff_const.mul (contDiff_id.pow 3)).mul (contDiff_pfaff_neg_sq_div hβ))

private lemma hasDerivAt_consLaw6StressTerm {β n : ℝ} (hβ : 0 < β) (hn : n + 1 ≠ 0) (s : ℝ) :
    HasDerivAt (consLaw6StressTerm β n) ((1 / (n + 1)) * law67Factor β n s) s := by
  have hβpow : β ^ (n + 1) = β * β ^ n := by rw [Real.rpow_add_one hβ.ne' n, mul_comm]
  have hfun : consLaw6StressTerm β n = fun x ↦
      (β ^ (n + 1) / (n + 1)) * x -
        (β / (n + 1)) * (β ^ n * x *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-x ^ 2 / β)) +
        ((2 * n + 1) / (n + 1)) * ((1 / 3) * β ^ n * x ^ 3 *
          Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-x ^ 2 / β)) := by
    ext x; dsimp only [consLaw6StressTerm]; rw [hβpow]; field_simp [hn]
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ (β ^ (n + 1) / (n + 1)) * x) (β ^ (n + 1) / (n + 1)) s := by
    simpa using (hasDerivAt_id' s).const_mul (β ^ (n + 1) / (n + 1))
  have h2 := (hasDerivAt_sigma_mul_pfaff_half hβ n s).const_mul (β / (n + 1))
  have h3 := (hasDerivAt_sigma_cube_mul_pfaff_three_halves hβ n s).const_mul
    ((2 * n + 1) / (n + 1))
  refine ((h1.sub h2).add h3).congr_deriv ?_
  dsimp only [law67Factor]; field_simp [hn]; ring

/-- Pointwise verification of the first-order scalar ODE for `consLaw6SolF`: for `0 < β`,
`n + 1 ≠ 0`, `s ≠ 0`, `s³ F'(s) + 3 s² F(s) = (1/(n+1)) (β^(n+1) - (β - (2n+1) s²)(β + s²)^n)`. -/
theorem consLaw6SolF_ode {β n c s : ℝ} (hβ : 0 < β) (hn : n + 1 ≠ 0) (hs : s ≠ 0) :
    s ^ 3 * deriv (consLaw6SolF β n c) s + 3 * s ^ 2 * consLaw6SolF β n c s =
      (1 / (n + 1)) * (β ^ (n + 1) - (β - (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ n) := by
  have hG_hd := (hasDerivAt_consLaw6StressTerm hβ hn s).add_const c
  have hpow_ne : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  have hdiv_hd := hG_hd.div (hasDerivAt_pow 3 s) hpow_ne
  have hev : consLaw6SolF β n c =ᶠ[nhds s]
      fun x ↦ (consLaw6StressTerm β n x + c) / x ^ 3 := by
    filter_upwards [isOpen_ne.mem_nhds hs] with x hx
    dsimp only [consLaw6SolF, consLaw6StressTerm]
    field_simp [hx, hn]; ring
  have hF_hd := hdiv_hd.congr_of_eventuallyEq hev
  have hprod_hd := (hasDerivAt_pow 3 s).mul hF_hd
  have hev_prod : (fun x ↦ consLaw6StressTerm β n x + c) =ᶠ[nhds s]
      fun x ↦ x ^ 3 * consLaw6SolF β n c x := by
    filter_upwards [hev, isOpen_ne.mem_nhds hs] with x hx hx_ne
    rw [hx, mul_div_cancel₀ _ (pow_ne_zero 3 hx_ne)]
  have heq := (hprod_hd.congr_of_eventuallyEq hev_prod).unique hG_hd
  rw [← hF_hd.deriv] at heq
  dsimp only [law67Factor] at heq
  push_cast at heq
  linarith

/-- Conserved density `T^y` of the rank-`(2n + 3)` conservation law (Conservation Law 6),
obtained by substituting the `c = 0` solution `consLaw6SolF` into `σ³ F(σ) + δ² σ u_t²`. -/
noncomputable def consLaw6Density (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (β ^ (n + 1) / (n + 1)) * σ p -
    (β ^ (n + 1) / (n + 1)) * σ p *
      Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-σ p ^ 2 / β) +
    ((2 * n + 1) / (3 * (n + 1))) * β ^ n * σ p ^ 3 *
      Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-σ p ^ 2 / β) +
    δ ^ 2 * σ p * partialSnd u p ^ 2

/-- Function-level definition of `consLaw6Density`. -/
theorem consLaw6Density_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw6Density δ β n σ u = fun p ↦
      (β ^ (n + 1) / (n + 1)) * σ p -
        (β ^ (n + 1) / (n + 1)) * σ p *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-σ p ^ 2 / β) +
        ((2 * n + 1) / (3 * (n + 1))) * β ^ n * σ p ^ 3 *
          Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-σ p ^ 2 / β) +
        δ ^ 2 * σ p * partialSnd u p ^ 2 := by rfl

/-- Pointwise evaluation of `consLaw6Density`. -/
@[simp] theorem consLaw6Density_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw6Density δ β n σ u p =
      (β ^ (n + 1) / (n + 1)) * σ p -
        (β ^ (n + 1) / (n + 1)) * σ p *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-σ p ^ 2 / β) +
        ((2 * n + 1) / (3 * (n + 1))) * β ^ n * σ p ^ 3 *
          Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-σ p ^ 2 / β) +
        δ ^ 2 * σ p * partialSnd u p ^ 2 := by rfl

/-- Where `σ(p) ≠ 0`, `consLaw6Density` equals the density ansatz `σ³ F(σ) + δ² σ u_t²`
evaluated at the `c = 0` solution `consLaw6SolF β n 0 (σ p)`. -/
theorem consLaw6Density_eq_solF (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hσ : σ p ≠ 0) :
    consLaw6Density δ β n σ u p =
      σ p ^ 3 * consLaw6SolF β n 0 (σ p) + δ ^ 2 * σ p * partialSnd u p ^ 2 := by
  rw [consLaw6Density_apply, consLaw6SolF_apply]
  by_cases hn : n + 1 = 0
  · simp [hn]
  · field_simp [hσ, hn]; ring

/-- Where `σ(p) ≠ 0`, `consLaw6Density` coincides with `consLaw6DensityAnsatz` applied to
`consLaw6SolF β n 0`. -/
theorem consLaw6Density_eq_ansatz (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hσ : σ p ≠ 0) :
    consLaw6Density δ β n σ u p =
      consLaw6DensityAnsatz δ (consLaw6SolF β n 0) σ u p := by
  rw [consLaw6DensityAnsatz_apply]
  exact consLaw6Density_eq_solF δ β n σ u p hσ

private lemma consLaw6_gen_isConservationLawOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    {P : ℝ → ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j) (hn : n + 1 ≠ 0) (hΩ : IsOpen Ω)
    (hP_cd : ContDiff ℝ 1 P)
    (hP_hd : ∀ s : ℝ, HasDerivAt P ((1 / (n + 1)) * law67Factor β n s) s) :
    IsConservationLawOn 1 2 δ β n Ω
      (fun σ u p ↦ P (σ p) + δ ^ 2 * σ p * partialSnd u p ^ 2) (consLaw6Flux δ β n) := by
  rw [isConservationLawOn_iff]
  intro σ u hsol _ _ p hp
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨-, hδ, hσ1, hu2, heq⟩
  have hut1 : ContDiffOn ℝ 1 (partialSnd u) Ω := hu2.partialSnd (n := 1) hΩ
  have hS_cd : ContDiffOn ℝ 1 (fun q ↦ P (σ q)) Ω := hP_cd.comp_contDiffOn hσ1
  have hU_cd : ContDiffOn ℝ 1 (fun q ↦ δ ^ 2 * (σ q * partialSnd u q ^ 2)) Ω :=
    contDiffOn_const.mul (hσ1.mul (hut1.pow 2))
  have hTy_eq : (fun q ↦ P (σ q) + δ ^ 2 * σ q * partialSnd u q ^ 2) = fun q ↦
      P (σ q) + δ ^ 2 * (σ q * partialSnd u q ^ 2) := funext fun _ ↦ by ring
  have hS_fst : partialFst (fun q ↦ P (σ q)) p =
      (1 / (n + 1)) * law67Factor β n (σ p) * partialFst σ p := by
    have hd := hP_hd (σ p)
    rw [← hd.deriv]
    exact partialFst_comp_scalar hd.differentiableAt (hσ1.differentiableAt_fst hΩ le_rfl hp)
  have hTy : partialFst (fun q ↦ P (σ q) + δ ^ 2 * σ q * partialSnd u q ^ 2) p =
      (1 / (n + 1)) * law67Factor β n (σ p) * partialFst σ p +
        δ ^ 2 * (partialFst σ p * partialSnd u p ^ 2 +
          2 * σ p * partialSnd u p * partialFst (partialSnd u) p) := by
    rw [hTy_eq, hS_cd.partialFst_add hU_cd hΩ hp, hS_fst, partialFst_const_mul_eq,
      hσ1.partialFst_mul (hut1.pow 2) hΩ hp,
      partialFst_pow 2 (hut1.differentiableAt_fst hΩ le_rfl hp)]
    push_cast; ring
  have hQ_cd : ContDiffOn ℝ 1 (fun q ↦ law67Factor β n (σ q)) Ω :=
    (contDiff_law67Factor hβ).comp_contDiffOn hσ1
  have hQ_snd : partialSnd (fun q ↦ law67Factor β n (σ q)) p =
      2 * (n + 1) * σ p * stressPowDeriv β n (σ p) * partialSnd σ p := by
    have hd := hasDerivAt_law67Factor hβ (σ p)
    rw [← hd.deriv]
    exact partialSnd_comp_scalar hd.differentiableAt (hσ1.differentiableAt_snd hΩ le_rfl hp)
  have hTt_eq : consLaw6Flux δ β n σ u = fun q ↦
      (-(δ / (n + 1))) * (law67Factor β n (σ q) * partialSnd u q) -
        ((1 / 3) * δ ^ 3) * partialSnd u q ^ 3 := by
    ext q; simp only [consLaw6Flux_apply, law67Factor]; ring
  have hTt : partialSnd (consLaw6Flux δ β n σ u) p =
      -(δ / (n + 1)) * (2 * (n + 1) * σ p * stressPowDeriv β n (σ p) * partialSnd σ p *
          partialSnd u p + law67Factor β n (σ p) * partialSnd (partialSnd u) p) -
        δ ^ 3 * partialSnd u p ^ 2 * partialSnd (partialSnd u) p := by
    rw [hTt_eq,
      (contDiffOn_const.mul (hQ_cd.mul hut1)).partialSnd_sub
        (contDiffOn_const.mul (hut1.pow 3)) hΩ hp,
      partialSnd_const_mul_eq, hQ_cd.partialSnd_mul hut1 hΩ hp, hQ_snd,
      partialSnd_const_mul_eq, partialSnd_pow 3 (hut1.differentiableAt_snd hΩ le_rfl hp)]
    push_cast; ring
  have hu_ty : partialFst (partialSnd u) p =
      (1 / δ) * stressPowDeriv β n (σ p) * partialSnd σ p := by
    have he2 : Set.EqOn (partialFst u) (fun q ↦ (1 / δ) * stressPow β n (σ q)) Ω := fun q hq ↦ by
      dsimp only [stressPow]; rw [(heq q hq).2]; ring
    have hP_snd : partialSnd (fun q ↦ stressPow β n (σ q)) p =
        stressPowDeriv β n (σ p) * partialSnd σ p := by
      have hd := hasDerivAt_stressPow hβ (σ p)
      rw [← hd.deriv]
      exact partialSnd_comp_scalar hd.differentiableAt (hσ1.differentiableAt_snd hΩ le_rfl hp)
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu2 hp,
      partialSnd_congrOn hΩ hp he2, partialSnd_const_mul_eq, hP_snd]; ring
  rw [hTy, hTt, hu_ty, (heq p hp).1]
  field_simp [hδ, hn]; ring

/-- Conservation Law 6 holds on all `C¹ × C²` solutions of the constitutive PDE system on any open
planar set `Ω` when `0 < β` and `n + 1 ≠ 0`. -/
theorem consLaw6_isConservationLawOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    (hβ : 0 < β) (hn : n + 1 ≠ 0) (hΩ : IsOpen Ω) :
    IsConservationLawOn 1 2 δ β n Ω (consLaw6Density δ β n) (consLaw6Flux δ β n) :=
  consLaw6_gen_isConservationLawOn (Or.inl hβ) hn hΩ (contDiff_consLaw6StressTerm hβ)
    (hasDerivAt_consLaw6StressTerm hβ hn)

/-- Conservation Law 6 is uniform in rank with density rank `2n + 3`, flux rank `3n + 3`, and
total conservation-law rank `3n + 4` under the minimal weights `(1, n)`. -/
theorem consLaw6_rankUniform (n : ℝ) :
    IsConservationLawRankUniform n (n + 1) 1 1 n 2 (2 * n + 3) (3 * n + 3) (3 * n + 4) := by
  rw [rank_flux_conslaw_minimal_iff]; exact ⟨by ring, by ring, by ring⟩

/-! ### 3. Polynomial Reductions of Conservation Law 6 for `n = 1, 2, 3` and Witness -/

private lemma consLaw6_stressTerm_eq_poly {β n : ℝ} (hβ : 0 < β) (hn : n + 1 ≠ 0)
    {P : ℝ → ℝ} (hP0 : P 0 = 0)
    (hP_hd : ∀ s : ℝ, HasDerivAt P ((1 / (n + 1)) * law67Factor β n s) s) (s : ℝ) :
    consLaw6StressTerm β n s = P s :=
  eq_of_hasDerivAt_and_zero (by simp [consLaw6StressTerm]) hP0
    (hasDerivAt_consLaw6StressTerm hβ hn) hP_hd s

/-- Closed-form polynomial reduction of `consLaw6Density` at `n = 1` (`0 < β`). -/
theorem consLaw6Density_n1_eq {β : ℝ} (δ : ℝ) (hβ : 0 < β) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw6Density δ β 1 σ u p =
      σ p ^ 3 * ((1 / 3) * β + (3 / 10) * σ p ^ 2) + δ ^ 2 * σ p * partialSnd u p ^ 2 := by
  have hS := consLaw6_stressTerm_eq_poly (n := 1) hβ (by norm_num)
    (P := fun s ↦ s ^ 3 * ((1 / 3) * β + (3 / 10) * s ^ 2)) (by ring)
    (fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 3 * β) * x ^ 3 + (3 / 10 : ℝ) * x ^ 5)
          (s ^ 2 * (β + (3 / 2) * s ^ 2)) s :=
        (((hasDerivAt_pow 3 s).const_mul (1 / 3 * β)).add
          ((hasDerivAt_pow 5 s).const_mul (3 / 10 : ℝ))).congr_deriv (by push_cast; ring)
      have hfun : (fun x : ℝ ↦ (1 / 3 * β) * x ^ 3 + (3 / 10 : ℝ) * x ^ 5) =
          fun x ↦ x ^ 3 * ((1 / 3) * β + (3 / 10) * x ^ 2) := funext fun x ↦ by ring
      rw [← hfun]
      refine h1.congr_deriv ?_
      dsimp only [law67Factor]
      rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one]; ring) (σ p)
  have h : consLaw6Density δ β 1 σ u p =
      consLaw6StressTerm β 1 (σ p) + δ ^ 2 * σ p * partialSnd u p ^ 2 := by
    simp only [consLaw6Density_apply, consLaw6StressTerm]
  rw [h, hS]

/-- Expanded and factored polynomial forms of `consLaw6Flux` at `n = 1`. -/
theorem consLaw6Flux_n1_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw6Flux δ β 1 σ u p =
      -δ * σ p ^ 2 * (β + (3 / 2) * σ p ^ 2) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 ∧
      consLaw6Flux δ β 1 σ u p =
        (1 / 2) * δ * ((β - 3 * σ p ^ 2) * (β + σ p ^ 2) - β ^ 2) * partialSnd u p -
          (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by
  have h2 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
  refine ⟨?_, ?_⟩ <;>
    · rw [consLaw6Flux_apply, Real.rpow_one, h2, Real.rpow_natCast]; push_cast; ring

/-- Closed-form polynomial reduction of `consLaw6Density` at `n = 2` (`0 < β`). -/
theorem consLaw6Density_n2_eq {β : ℝ} (δ : ℝ) (hβ : 0 < β) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw6Density δ β 2 σ u p =
      σ p ^ 3 * ((1 / 3) * β ^ 2 + (3 / 5) * β * σ p ^ 2 + (5 / 21) * σ p ^ 4) +
        δ ^ 2 * σ p * partialSnd u p ^ 2 := by
  have hS := consLaw6_stressTerm_eq_poly (n := 2) hβ (by norm_num)
    (P := fun s ↦ s ^ 3 * ((1 / 3) * β ^ 2 + (3 / 5) * β * s ^ 2 + (5 / 21) * s ^ 4)) (by ring)
    (fun s ↦ by
      have h1 : HasDerivAt
          (fun x : ℝ ↦ (1 / 3 * β ^ 2) * x ^ 3 + (3 / 5 * β) * x ^ 5 + (5 / 21 : ℝ) * x ^ 7)
          (s ^ 2 * (β ^ 2 + 3 * β * s ^ 2 + (5 / 3) * s ^ 4)) s :=
        ((((hasDerivAt_pow 3 s).const_mul (1 / 3 * β ^ 2)).add
          ((hasDerivAt_pow 5 s).const_mul (3 / 5 * β))).add
          ((hasDerivAt_pow 7 s).const_mul (5 / 21 : ℝ))).congr_deriv (by push_cast; ring)
      have hfun : (fun x : ℝ ↦
          (1 / 3 * β ^ 2) * x ^ 3 + (3 / 5 * β) * x ^ 5 + (5 / 21 : ℝ) * x ^ 7) =
          fun x ↦ x ^ 3 * ((1 / 3) * β ^ 2 + (3 / 5) * β * x ^ 2 + (5 / 21) * x ^ 4) :=
        funext fun x ↦ by ring
      rw [← hfun]
      refine h1.congr_deriv ?_
      dsimp only [law67Factor]
      rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast,
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; ring) (σ p)
  have h : consLaw6Density δ β 2 σ u p =
      consLaw6StressTerm β 2 (σ p) + δ ^ 2 * σ p * partialSnd u p ^ 2 := by
    simp only [consLaw6Density_apply, consLaw6StressTerm]
  rw [h, hS]

/-- Expanded and factored polynomial forms of `consLaw6Flux` at `n = 2`. -/
theorem consLaw6Flux_n2_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw6Flux δ β 2 σ u p =
      -δ * σ p ^ 2 * (β ^ 2 + 3 * β * σ p ^ 2 + (5 / 3) * σ p ^ 4) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 ∧
      consLaw6Flux δ β 2 σ u p =
        (1 / 3) * δ * ((β - 5 * σ p ^ 2) * (β + σ p ^ 2) ^ 2 - β ^ 3) * partialSnd u p -
          (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by
  have h2 : (2 : ℝ) = (2 : ℕ) := by norm_num
  have h3 : (2 : ℝ) + 1 = (3 : ℕ) := by norm_num
  refine ⟨?_, ?_⟩ <;>
    · rw [consLaw6Flux_apply, h3, Real.rpow_natCast, h2, Real.rpow_natCast]; push_cast; ring

/-- Closed-form polynomial reduction of `consLaw6Density` at `n = 3` (`0 < β`). -/
theorem consLaw6Density_n3_eq {β : ℝ} (δ : ℝ) (hβ : 0 < β) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw6Density δ β 3 σ u p =
      σ p ^ 3 * ((1 / 3) * β ^ 3 + (9 / 10) * β ^ 2 * σ p ^ 2 +
          (5 / 7) * β * σ p ^ 4 + (7 / 36) * σ p ^ 6) +
        δ ^ 2 * σ p * partialSnd u p ^ 2 := by
  have hS := consLaw6_stressTerm_eq_poly (n := 3) hβ (by norm_num)
    (P := fun s ↦ s ^ 3 * ((1 / 3) * β ^ 3 + (9 / 10) * β ^ 2 * s ^ 2 +
      (5 / 7) * β * s ^ 4 + (7 / 36) * s ^ 6)) (by ring)
    (fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 3 * β ^ 3) * x ^ 3 + (9 / 10 * β ^ 2) * x ^ 5 +
            (5 / 7 * β) * x ^ 7 + (7 / 36 : ℝ) * x ^ 9)
          (s ^ 2 * (β ^ 3 + (9 / 2) * β ^ 2 * s ^ 2 + 5 * β * s ^ 4 + (7 / 4) * s ^ 6)) s :=
        (((((hasDerivAt_pow 3 s).const_mul (1 / 3 * β ^ 3)).add
          ((hasDerivAt_pow 5 s).const_mul (9 / 10 * β ^ 2))).add
          ((hasDerivAt_pow 7 s).const_mul (5 / 7 * β))).add
          ((hasDerivAt_pow 9 s).const_mul (7 / 36 : ℝ))).congr_deriv (by push_cast; ring)
      have hfun : (fun x : ℝ ↦ (1 / 3 * β ^ 3) * x ^ 3 + (9 / 10 * β ^ 2) * x ^ 5 +
            (5 / 7 * β) * x ^ 7 + (7 / 36 : ℝ) * x ^ 9) =
          fun x ↦ x ^ 3 * ((1 / 3) * β ^ 3 + (9 / 10) * β ^ 2 * x ^ 2 +
            (5 / 7) * β * x ^ 4 + (7 / 36) * x ^ 6) := funext fun x ↦ by ring
      rw [← hfun]
      refine h1.congr_deriv ?_
      dsimp only [law67Factor]
      rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; ring) (σ p)
  have h : consLaw6Density δ β 3 σ u p =
      consLaw6StressTerm β 3 (σ p) + δ ^ 2 * σ p * partialSnd u p ^ 2 := by
    simp only [consLaw6Density_apply, consLaw6StressTerm]
  rw [h, hS]

/-- Expanded (with coefficient `(9 / 2) β² σ²`) and factored polynomial forms of `consLaw6Flux`
at `n = 3`. -/
theorem consLaw6Flux_n3_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw6Flux δ β 3 σ u p =
      -δ * σ p ^ 2 * (β ^ 3 + (9 / 2) * β ^ 2 * σ p ^ 2 + 5 * β * σ p ^ 4 +
          (7 / 4) * σ p ^ 6) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 ∧
      consLaw6Flux δ β 3 σ u p =
        (1 / 4) * δ * ((β - 7 * σ p ^ 2) * (β + σ p ^ 2) ^ 3 - β ^ 4) * partialSnd u p -
          (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by
  have h3 : (3 : ℝ) = (3 : ℕ) := by norm_num
  have h4 : (3 : ℝ) + 1 = (4 : ℕ) := by norm_num
  refine ⟨?_, ?_⟩ <;>
    · rw [consLaw6Flux_apply, h4, Real.rpow_natCast, h3, Real.rpow_natCast]; push_cast; ring

/-- The polynomial `n = 1` Conservation Law 6 pair holds for all real `β` (without `0 < β`). -/
theorem consLaw6_poly_n1_isConservationLawOn (δ β : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsConservationLawOn 1 2 δ β 1 Ω
      (fun σ u p ↦ σ p ^ 3 * ((1 / 3) * β + (3 / 10) * σ p ^ 2) +
        δ ^ 2 * σ p * partialSnd u p ^ 2)
      (fun σ u p ↦ -δ * σ p ^ 2 * (β + (3 / 2) * σ p ^ 2) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3) := by
  have hlaw := consLaw6_gen_isConservationLawOn (δ := δ) (β := β) (n := 1)
    (P := fun x ↦ x ^ 3 * ((1 / 3) * β + (3 / 10) * x ^ 2))
    (Or.inr ⟨1, by norm_num⟩) (by norm_num) hΩ
    ((contDiff_id.pow 3).mul (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))))
    (fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 3 * β) * x ^ 3 + (3 / 10 : ℝ) * x ^ 5)
          ((1 / (1 + 1 : ℝ)) * law67Factor β 1 s) s := by
        refine (((hasDerivAt_pow 3 s).const_mul (1 / 3 * β)).add
          ((hasDerivAt_pow 5 s).const_mul (3 / 10 : ℝ))).congr_deriv ?_
        dsimp only [law67Factor]
        rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one]
        push_cast; ring
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring))
  have hflux : consLaw6Flux δ β 1 = fun σ u p ↦
      -δ * σ p ^ 2 * (β + (3 / 2) * σ p ^ 2) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 :=
    funext fun σ ↦ funext fun u ↦ funext fun p ↦ (consLaw6Flux_n1_eq δ β σ u p).1
  rwa [hflux] at hlaw

/-- The polynomial `n = 2` Conservation Law 6 pair holds for all real `β` (without `0 < β`). -/
theorem consLaw6_poly_n2_isConservationLawOn (δ β : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsConservationLawOn 1 2 δ β 2 Ω
      (fun σ u p ↦
        σ p ^ 3 * ((1 / 3) * β ^ 2 + (3 / 5) * β * σ p ^ 2 + (5 / 21) * σ p ^ 4) +
          δ ^ 2 * σ p * partialSnd u p ^ 2)
      (fun σ u p ↦
        -δ * σ p ^ 2 * (β ^ 2 + 3 * β * σ p ^ 2 + (5 / 3) * σ p ^ 4) * partialSnd u p -
          (1 / 3) * δ ^ 3 * partialSnd u p ^ 3) := by
  have hlaw := consLaw6_gen_isConservationLawOn (δ := δ) (β := β) (n := 2)
    (P := fun x ↦ x ^ 3 * ((1 / 3) * β ^ 2 + (3 / 5) * β * x ^ 2 + (5 / 21) * x ^ 4))
    (Or.inr ⟨2, by norm_num⟩) (by norm_num) hΩ
    ((contDiff_id.pow 3).mul ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).add
      (contDiff_const.mul (contDiff_id.pow 4))))
    (fun s ↦ by
      have h1 : HasDerivAt
          (fun x : ℝ ↦ (1 / 3 * β ^ 2) * x ^ 3 + (3 / 5 * β) * x ^ 5 + (5 / 21 : ℝ) * x ^ 7)
          ((1 / (2 + 1 : ℝ)) * law67Factor β 2 s) s := by
        refine ((((hasDerivAt_pow 3 s).const_mul (1 / 3 * β ^ 2)).add
          ((hasDerivAt_pow 5 s).const_mul (3 / 5 * β))).add
          ((hasDerivAt_pow 7 s).const_mul (5 / 21 : ℝ))).congr_deriv ?_
        dsimp only [law67Factor]
        rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast,
          show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; ring
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring))
  have hflux : consLaw6Flux δ β 2 = fun σ u p ↦
      -δ * σ p ^ 2 * (β ^ 2 + 3 * β * σ p ^ 2 + (5 / 3) * σ p ^ 4) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 :=
    funext fun σ ↦ funext fun u ↦ funext fun p ↦ (consLaw6Flux_n2_eq δ β σ u p).1
  rwa [hflux] at hlaw

/-- The polynomial `n = 3` Conservation Law 6 pair holds for all real `β` (without `0 < β`). -/
theorem consLaw6_poly_n3_isConservationLawOn (δ β : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsConservationLawOn 1 2 δ β 3 Ω
      (fun σ u p ↦
        σ p ^ 3 * ((1 / 3) * β ^ 3 + (9 / 10) * β ^ 2 * σ p ^ 2 +
            (5 / 7) * β * σ p ^ 4 + (7 / 36) * σ p ^ 6) +
          δ ^ 2 * σ p * partialSnd u p ^ 2)
      (fun σ u p ↦
        -δ * σ p ^ 2 * (β ^ 3 + (9 / 2) * β ^ 2 * σ p ^ 2 + 5 * β * σ p ^ 4 +
            (7 / 4) * σ p ^ 6) * partialSnd u p -
          (1 / 3) * δ ^ 3 * partialSnd u p ^ 3) := by
  have hlaw := consLaw6_gen_isConservationLawOn (δ := δ) (β := β) (n := 3)
    (P := fun x ↦ x ^ 3 * ((1 / 3) * β ^ 3 + (9 / 10) * β ^ 2 * x ^ 2 +
      (5 / 7) * β * x ^ 4 + (7 / 36) * x ^ 6))
    (Or.inr ⟨3, by norm_num⟩) (by norm_num) hΩ
    ((contDiff_id.pow 3).mul (((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).add
      (contDiff_const.mul (contDiff_id.pow 4))).add (contDiff_const.mul (contDiff_id.pow 6))))
    (fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 3 * β ^ 3) * x ^ 3 + (9 / 10 * β ^ 2) * x ^ 5 +
            (5 / 7 * β) * x ^ 7 + (7 / 36 : ℝ) * x ^ 9)
          ((1 / (3 + 1 : ℝ)) * law67Factor β 3 s) s := by
        refine (((((hasDerivAt_pow 3 s).const_mul (1 / 3 * β ^ 3)).add
           ((hasDerivAt_pow 5 s).const_mul (9 / 10 * β ^ 2))).add
          ((hasDerivAt_pow 7 s).const_mul (5 / 7 * β))).add
          ((hasDerivAt_pow 9 s).const_mul (7 / 36 : ℝ))).congr_deriv ?_
        dsimp only [law67Factor]
        rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast,
          show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; ring
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring))
  have hflux : consLaw6Flux δ β 3 = fun σ u p ↦
      -δ * σ p ^ 2 * (β ^ 3 + (9 / 2) * β ^ 2 * σ p ^ 2 + 5 * β * σ p ^ 4 +
          (7 / 4) * σ p ^ 6) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 :=
    funext fun σ ↦ funext fun u ↦ funext fun p ↦ (consLaw6Flux_n3_eq δ β σ u p).1
  rwa [hflux] at hlaw

/-- Non-degenerate witness evaluating Conservation Law 6 on `linearStressSol`: for `δ ≠ 0`,
`0 < β`, `0 ≤ n`, and `0 < C₇`, the conserved density is strictly positive at `(0, 1)` and
`D_y T^y + D_t T^t = 0` holds globally on `ℝ × ℝ`. -/
theorem consLaw6_linearStress_witness {δ β n C₇ C₈ : ℝ} (hδ : δ ≠ 0) (hβ : 0 < β)
    (hn : 0 ≤ n) (hC₇ : 0 < C₇) :
    let σ : ℝ × ℝ → ℝ := fun q ↦ δ * q.1 + C₇
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 2 / 2 +
      (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈
    0 < consLaw6Density δ β n σ u (0, 1) ∧
      consLaw6Density δ β n σ u (0, 1) ≠ 0 ∧
      ∀ p : ℝ × ℝ,
        partialFst (consLaw6Density δ β n σ u) p + partialSnd (consLaw6Flux δ β n σ u) p = 0 := by
  dsimp only
  have hn1_pos : 0 < n + 1 := by linarith
  let σ : ℝ × ℝ → ℝ := fun q ↦ δ * q.1 + C₇
  let u : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 2 / 2 +
    (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈
  have hsol := linearStressSol_isConstitutiveSolOn (C₇ := C₇) (C₈ := C₈) hδ hβ hn1_pos.ne'
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨-, -, hσ1, hu2, -⟩
  have hQ_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ law67Factor β n s := by
    have hmono : MonotoneOn (law67Factor β n) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hasDerivAt_law67Factor (n := n) (Or.inl hβ) x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hasDerivAt_law67Factor (n := n) (Or.inl hβ)
          x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hasDerivAt_law67Factor (n := n) (Or.inl hβ) x).deriv]
      dsimp only [stressPowDeriv]
      have hx_pos : 0 < x := hx
      positivity
    intro s hs
    have h0 : law67Factor β n 0 = 0 := by
      dsimp only [law67Factor]
      rw [sq, mul_zero, mul_zero, sub_zero, add_zero, Real.rpow_add_one hβ.ne' n, mul_comm,
        sub_self]
    rw [← h0]
    exact hmono le_rfl hs hs
  have hS_nonneg : 0 ≤ consLaw6StressTerm β n C₇ := by
    have hmono : MonotoneOn (consLaw6StressTerm β n) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hasDerivAt_consLaw6StressTerm hβ hn1_pos.ne' x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hasDerivAt_consLaw6StressTerm hβ hn1_pos.ne'
          x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hasDerivAt_consLaw6StressTerm hβ hn1_pos.ne' x).deriv]
      exact mul_nonneg (by positivity) (hQ_nonneg x (le_of_lt hx))
    have h0 : consLaw6StressTerm β n 0 = 0 := by simp [consLaw6StressTerm]
    rw [← h0]
    exact hmono le_rfl hC₇.le hC₇.le
  have hu_t : partialSnd u (0, 1) = 1 := by
    rw [partialSnd_def]; dsimp only [u]
    have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) 1 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
    exact ((ht.add_const _).add_const C₈).deriv
  have hpos : 0 < consLaw6Density δ β n σ u (0, 1) := by
    have hval : consLaw6Density δ β n σ u (0, 1) = consLaw6StressTerm β n C₇ + δ ^ 2 * C₇ := by
      simp only [consLaw6Density_apply, consLaw6StressTerm, σ, hu_t, mul_zero, zero_add, one_pow,
        mul_one]
    rw [hval]
    have hδC : 0 < δ ^ 2 * C₇ := mul_pos (sq_pos_of_ne_zero hδ) hC₇
    linarith
  refine ⟨hpos, hpos.ne', fun p ↦ ?_⟩
  exact (isConservationLawOn_iff.mp (consLaw6_isConservationLawOn hβ hn1_pos.ne' isOpen_univ))
    σ u hsol hσ1 hu2 p trivial

end Papers.arxiv_2409_15593
