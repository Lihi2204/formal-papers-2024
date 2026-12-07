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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Rank Conservation Law 7 (Density Rank `3n + 4`) and Euler-Operator ODE Derivation

Formalization of the second additional infinite family of higher-rank conservation laws
(Conservation Law 7, density rank `3n + 4`, flux rank `4n + 4`) for the constitutive
elastic-material PDE system `σ_y = δ u_{tt}`, `u_y = (1 / δ) σ (β + σ²)^n`, including the
general density ansatz `σ² u F(σ) σ_t - δ² σ u_t³`, its variational Euler-operator derivation
(`ℰ_{σ(t)} P = 0`, `ℰ_{u(t)} P = 0`) of the generating scalar ODE for `F(σ)`, the ODE solution
and nonsingular specialization, the conservation-law proof on `C² × C³` solutions, rank
uniformity, closed-form polynomial reductions at `n = 1, 2, 3`, and a non-degenerate global
solution witness, proved under standard Lean axioms.

## Main declarations

- `consLaw7DensityAnsatz`, `consLaw7AnsatzOnShellP`,
  `partialFst_consLaw7DensityAnsatz_eq_onShellP`, `eulerOpSigma_consLaw7AnsatzOnShellP`,
  `eulerOpU_consLaw7AnsatzOnShellP`, `euler_consLaw7AnsatzOnShellP_eq_zero_iff_ode`,
  `euler_consLaw7AnsatzOnShellP_global_iff_ode`:
  rank-`(3n + 4)` density ansatz, on-shell 1D `t`-jet divergence `P = D_y T^y`, explicit
  evaluations of `eulerOpSigma 1` and `eulerOpU 3`, and bidirectional equivalence with the
  generating scalar ODE `σ F' + 2 F = 6 (β + (2n + 1) σ²) (β + σ²)^(n - 1)`.
- `consLaw7SolF`, `consLaw7SolF_ode`, `consLaw7SolF_c1_eq`, `consLaw7Density`,
  `consLaw7Density_eq_solF`, `consLaw7Density_eq_ansatz`, `consLaw7Flux`,
  `consLaw7_isConservationLawOn`, `consLaw7_rankUniform`:
  first-order ODE solution, nonsingular specialization `c₁ = 3 β^(n + 1) / (n + 1)`, conserved
  density and flux for arbitrary `n`, conservation-law proof on `C² × C³` solutions, and rank
  uniformity.
- `consLaw7Density_n1_eq`..`consLaw7Flux_n3_eq`, `consLaw7_linearStress_witness`:
  closed-form polynomial reductions at `n = 1, 2, 3` and explicit global non-degenerate witness
  on `linearStressSol`.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v3`), Section 6.5 (`\label{compute-newconslaw}`, lines 2040--2183):
`\label{Tyn1r7-newest}`, `\label{Ttn-rank3nplus4-final}`.

## Formalization Notes

Documented with counterexamples in `README.md#formalization-notes` and `Errata.lean`:
- In `\label{Ttn1r8-newest}`, and
  `\label{Ttn-rank3nplus4-final}`, the quartic velocity term is `(1 / 4) δ³ u_t⁴` (printed
  `u_x⁴`), and in `\label{Ttn3r16-newest}` the `σ` power inside `δ σ² (...)` is `(21 / 8) σ⁶`
  (printed `(21 / 8) σ⁸`).
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff

/-! ### 1. Internal Analytic and `t`-Jet Helpers -/

private lemma partialFst_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ c * F q) p = c * partialFst F p := by
  simpa only [smul_eq_mul] using partialFst_const_smul c F p

private lemma partialSnd_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ c * F q) p = c * partialSnd F p := by
  simpa only [smul_eq_mul] using partialSnd_const_smul c F p

private lemma contDiff_deriv_nat {f : ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (deriv f) :=
  contDiffOn_univ.mp (hf.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_cast))

private lemma contDiffAt_deriv_nat {f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (deriv f) x := by
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp (hf.eventually (by simp))
  have hcd : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f U :=
    fun y hy ↦ (hU_sub y hy).contDiffWithinAt
  exact (hcd.deriv_of_isOpen hU_open (by norm_cast)).contDiffAt (hU_open.mem_nhds hxU)

private noncomputable def stressPow (β n s : ℝ) : ℝ := s * (β + s ^ 2) ^ n

private noncomputable def stressPowDeriv (β n s : ℝ) : ℝ :=
  (β + s ^ 2) ^ n + 2 * n * s ^ 2 * (β + s ^ 2) ^ (n - 1)

private lemma stressPowDeriv_eq_factor {β n : ℝ} (hβ : 0 < β) (s : ℝ) :
    stressPowDeriv β n s = (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1) := by
  dsimp only [stressPowDeriv]
  have hpow : (β + s ^ 2) ^ n = (β + s ^ 2) ^ (n - 1) * (β + s ^ 2) := by
    rw [← Real.rpow_add_one (by positivity) (n - 1), sub_add_cancel]
  rw [hpow]; ring

private lemma contDiff_rpow_quad_scalar {β m : ℝ}
    (hm : 0 < β ∨ ∃ j : ℕ, m = j) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun s : ℝ ↦ (β + s ^ 2) ^ m) := by
  rcases hm with hβ_pos | ⟨j, rfl⟩
  · exact (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun s ↦ by positivity
  · have hfun : (fun s : ℝ ↦ (β + s ^ 2) ^ (j : ℝ)) = fun s ↦ (β + s ^ 2) ^ j :=
      funext fun s ↦ Real.rpow_natCast _ j
    rw [hfun]; exact (contDiff_const.add (contDiff_id.pow 2)).pow j

private lemma contDiff_stressPow {β n : ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j) {k : WithTop ℕ∞} :
    ContDiff ℝ k (stressPow β n) :=
  contDiff_id.mul (contDiff_rpow_quad_scalar hβ)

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

private lemma contDiff_stressPowDeriv {β n : ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j) (m : ℕ) :
    ContDiff ℝ (m : WithTop ℕ∞) (stressPowDeriv β n) := by
  have heq : stressPowDeriv β n = deriv (stressPow β n) :=
    funext fun s ↦ ((hasDerivAt_stressPow hβ s).deriv).symm
  rw [heq]
  exact contDiff_deriv_nat (contDiff_stressPow hβ)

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

private noncomputable def law7StressBracket (β n s : ℝ) : ℝ :=
  3 * β ^ (2 * (n + 1)) + 6 * (2 * n + 1) * β ^ (n + 1) * (β + s ^ 2) ^ (n + 1) -
    3 * ((4 * n + 3) * β - (2 * n + 1) ^ 2 * s ^ 2) * (β + s ^ 2) ^ (2 * n + 1)

private lemma contDiff_law7StressBracket {β n : ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j)
    {k : WithTop ℕ∞} : ContDiff ℝ k (law7StressBracket β n) := by
  have h1 : 0 < β ∨ ∃ j : ℕ, n + 1 = j :=
    hβ.imp id fun ⟨j, hj⟩ ↦ ⟨j + 1, by rw [hj]; push_cast; ring⟩
  have h2 : 0 < β ∨ ∃ j : ℕ, 2 * n + 1 = j :=
    hβ.imp id fun ⟨j, hj⟩ ↦ ⟨2 * j + 1, by rw [hj]; push_cast; ring⟩
  exact (contDiff_const.add (contDiff_const.mul (contDiff_rpow_quad_scalar h1))).sub
    ((contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))).mul
      (contDiff_rpow_quad_scalar h2))

private lemma hasDerivAt_law7StressBracket {β n : ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j) (s : ℝ) :
    HasDerivAt (law7StressBracket β n)
      (12 * (n + 1) * (2 * n + 1) * stressPow β n s * law67Factor β n s) s := by
  have hbase : HasDerivAt (fun x : ℝ ↦ β + x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add β
  have hr1 : HasDerivAt (fun x : ℝ ↦ (β + x ^ 2) ^ (n + 1))
      (2 * (n + 1) * s * (β + s ^ 2) ^ n) s := by
    rcases hβ with hβ_pos | ⟨j, rfl⟩
    · refine ((Real.hasDerivAt_rpow_const (x := β + s ^ 2) (p := n + 1)
        (Or.inl (by positivity))).comp s hbase).congr_deriv ?_
      rw [show n + 1 - 1 = n by ring]; ring
    · have hp : (fun x : ℝ ↦ (β + x ^ 2) ^ ((j : ℝ) + 1)) = fun x ↦ (β + x ^ 2) ^ (j + 1) := by
        ext x; rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
      rw [hp]
      refine ((hasDerivAt_pow (j + 1) (β + s ^ 2)).comp s hbase).congr_deriv ?_
      rw [Nat.add_sub_cancel, Real.rpow_natCast]; push_cast; ring
  have hr2 : HasDerivAt (fun x : ℝ ↦ (β + x ^ 2) ^ (2 * n + 1))
      (2 * (2 * n + 1) * s * (β + s ^ 2) ^ (2 * n)) s := by
    rcases hβ with hβ_pos | ⟨j, rfl⟩
    · refine ((Real.hasDerivAt_rpow_const (x := β + s ^ 2) (p := 2 * n + 1)
        (Or.inl (by positivity))).comp s hbase).congr_deriv ?_
      rw [show 2 * n + 1 - 1 = 2 * n by ring]; ring
    · have hp : (fun x : ℝ ↦ (β + x ^ 2) ^ (2 * (j : ℝ) + 1)) =
          fun x ↦ (β + x ^ 2) ^ (2 * j + 1) := by
        ext x; rw [show 2 * (j : ℝ) + 1 = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hp]
      refine ((hasDerivAt_pow (2 * j + 1) (β + s ^ 2)).comp s hbase).congr_deriv ?_
      rw [Nat.add_sub_cancel, ← Real.rpow_natCast]; push_cast; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ (4 * n + 3) * β - (2 * n + 1) ^ 2 * x ^ 2)
      (-2 * (2 * n + 1) ^ 2 * s) s :=
    ((hasDerivAt_const s ((4 * n + 3) * β)).sub
      ((hasDerivAt_pow 2 s).const_mul ((2 * n + 1) ^ 2))).congr_deriv (by push_cast; ring)
  have hpow2n1 : (β + s ^ 2) ^ (2 * n + 1) = (β + s ^ 2) * (β + s ^ 2) ^ (2 * n) := by
    rcases hβ with hβ_pos | ⟨j, rfl⟩
    · rw [Real.rpow_add_one (by positivity) (2 * n), mul_comm]
    · rw [show 2 * (j : ℝ) + 1 = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring,
        show 2 * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast, pow_succ']
  have hpow2n : (β + s ^ 2) ^ (2 * n) = (β + s ^ 2) ^ n * (β + s ^ 2) ^ n := by
    rcases hβ with hβ_pos | ⟨j, rfl⟩
    · rw [← Real.rpow_add (by positivity), ← two_mul]
    · rw [show 2 * (j : ℝ) = ((j + j : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast, pow_add]
  have hd := ((hasDerivAt_const s (3 * β ^ (2 * (n + 1)))).add
    (hr1.const_mul (6 * (2 * n + 1) * β ^ (n + 1)))).sub ((hlin.mul hr2).const_mul 3)
  have hfun : law7StressBracket β n = fun x ↦
      3 * β ^ (2 * (n + 1)) + 6 * (2 * n + 1) * β ^ (n + 1) * (β + x ^ 2) ^ (n + 1) -
        3 * (((4 * n + 3) * β - (2 * n + 1) ^ 2 * x ^ 2) * (β + x ^ 2) ^ (2 * n + 1)) :=
    funext fun _ ↦ by dsimp only [law7StressBracket]; ring
  rw [hfun]
  refine hd.congr_deriv ?_
  dsimp only [stressPow, law67Factor]
  rw [hpow2n1, hpow2n]; ring

private lemma deriv_poly4 (c₀ c₁ c₂ c₃ c₄ x : ℝ) :
    deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) x =
      c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 + 4 * c₄ * x ^ 3 := by
  have hd : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4)
      (0 + c₁ * 1 + c₂ * ((2 : ℕ) * x ^ (2 - 1)) + c₃ * ((3 : ℕ) * x ^ (3 - 1)) +
        c₄ * ((4 : ℕ) * x ^ (4 - 1))) x :=
    (((((hasDerivAt_const x c₀).add ((hasDerivAt_id x).const_mul c₁)).add
      ((hasDerivAt_pow 2 x).const_mul c₂)).add
      ((hasDerivAt_pow 3 x).const_mul c₃)).add
      ((hasDerivAt_pow 4 x).const_mul c₄))
  rw [hd.deriv]; push_cast; ring

private lemma deriv_eq_of_poly4 (f : ℝ → ℝ) (c₀ c₁ c₂ c₃ c₄ x : ℝ)
    (hf : ∀ s, f s = c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) :
    deriv f x = c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 + 4 * c₄ * x ^ 3 := by
  rw [funext hf]; exact deriv_poly4 c₀ c₁ c₂ c₃ c₄ x

private lemma jetDt_congr_sigma {Φ Ψ : TJet3 → ℝ} {j : TJet3} {U : Set ℝ}
    (hU : U ∈ nhds j.σ) (h : ∀ m : TJet3, m.σ ∈ U → Φ m = Ψ m) :
    jetDt Φ j = jetDt Ψ j := by
  have hjU : j.σ ∈ U := mem_of_mem_nhds hU
  have hs0 : jetPartialSigma 0 Φ j = jetPartialSigma 0 Ψ j := by
    rw [jetPartialSigma_def, jetPartialSigma_def, sigmaAt_zero]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU] with x hx
    exact h (j.withSigmaAt 0 x) (by simpa only [withSigmaAt_zero] using hx)
  have hs1 : jetPartialSigma 1 Φ j = jetPartialSigma 1 Ψ j := by
    rw [jetPartialSigma_def, jetPartialSigma_def]
    congr 1; ext x
    exact h (j.withSigmaAt 1 x) (by simpa only [withSigmaAt_one] using hjU)
  have hs2 : jetPartialSigma 2 Φ j = jetPartialSigma 2 Ψ j := by
    rw [jetPartialSigma_def, jetPartialSigma_def]
    congr 1; ext x
    exact h (j.withSigmaAt 2 x) (by simpa only [withSigmaAt_two] using hjU)
  have hu (i : Fin 4) : jetPartialU i Φ j = jetPartialU i Ψ j := by
    rw [jetPartialU_def, jetPartialU_def]
    congr 1; ext x
    have hσ : (j.withUAt i x).σ = j.σ := by
      fin_cases i <;> simp [withUAt_zero, withUAt_one, withUAt_two, withUAt_three]
    exact h (j.withUAt i x) (hσ.symm ▸ hjU)
  simp only [jetDt_eq, hs0, hs1, hs2, hu]

private lemma jetDt_neg_fn (Φ : TJet3 → ℝ) (j : TJet3) :
    jetDt (fun m ↦ -Φ m) j = -jetDt Φ j := by
  have hneg : ∀ (g : ℝ → ℝ) x, deriv (fun t ↦ -g t) x = -deriv g x := fun _ _ ↦ deriv.neg
  simp only [jetDt_eq, jetPartialSigma_def, jetPartialU_def, hneg]; ring

private noncomputable def law7TemplateP (δ : ℝ) (R G G₁ H : ℝ → ℝ) (j : TJet3) : ℝ :=
  R j.σ * j.σ₁ + δ * j.u * G₁ j.σ * j.σ₁ * j.u₂ + δ * j.u * G j.σ * j.u₃ -
    δ ^ 3 * j.u₁ ^ 3 * j.u₂ - 3 * δ * H j.σ * j.σ₁ * j.u₁ ^ 2

private lemma law7TemplateP_partials (δ : ℝ) (R G G₁ H : ℝ → ℝ) (m : TJet3) :
    jetPartialSigma 1 (law7TemplateP δ R G G₁ H) m =
        R m.σ + δ * m.u * G₁ m.σ * m.u₂ - 3 * δ * H m.σ * m.u₁ ^ 2 ∧
      jetPartialU 0 (law7TemplateP δ R G G₁ H) m =
        δ * G₁ m.σ * m.σ₁ * m.u₂ + δ * G m.σ * m.u₃ ∧
      jetPartialU 1 (law7TemplateP δ R G G₁ H) m =
        -6 * δ * H m.σ * m.σ₁ * m.u₁ - 3 * δ ^ 3 * m.u₁ ^ 2 * m.u₂ ∧
      jetPartialU 2 (law7TemplateP δ R G G₁ H) m =
        δ * m.u * G₁ m.σ * m.σ₁ - δ ^ 3 * m.u₁ ^ 3 ∧
      jetPartialU 3 (law7TemplateP δ R G G₁ H) m = δ * m.u * G m.σ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [jetPartialSigma_def, sigmaAt_one]; simp only [withSigmaAt_one, law7TemplateP]
    exact (deriv_eq_of_poly4 _ (δ * m.u * G m.σ * m.u₃ - δ ^ 3 * m.u₁ ^ 3 * m.u₂)
      (R m.σ + δ * m.u * G₁ m.σ * m.u₂ - 3 * δ * H m.σ * m.u₁ ^ 2) 0 0 0 m.σ₁
      fun _ ↦ by ring).trans (by ring)
  · rw [jetPartialU_def, uAt_zero]; simp only [withUAt_zero, law7TemplateP]
    exact (deriv_eq_of_poly4 _
      (R m.σ * m.σ₁ - δ ^ 3 * m.u₁ ^ 3 * m.u₂ - 3 * δ * H m.σ * m.σ₁ * m.u₁ ^ 2)
      (δ * G₁ m.σ * m.σ₁ * m.u₂ + δ * G m.σ * m.u₃) 0 0 0 m.u fun _ ↦ by ring).trans (by ring)
  · rw [jetPartialU_def, uAt_one]; simp only [withUAt_one, law7TemplateP]
    exact (deriv_eq_of_poly4 _
      (R m.σ * m.σ₁ + δ * m.u * G₁ m.σ * m.σ₁ * m.u₂ + δ * m.u * G m.σ * m.u₃)
      0 (-3 * δ * H m.σ * m.σ₁) (-δ ^ 3 * m.u₂) 0 m.u₁ fun _ ↦ by ring).trans (by ring)
  · rw [jetPartialU_def, uAt_two]; simp only [withUAt_two, law7TemplateP]
    exact (deriv_eq_of_poly4 _
      (R m.σ * m.σ₁ + δ * m.u * G m.σ * m.u₃ - 3 * δ * H m.σ * m.σ₁ * m.u₁ ^ 2)
      (δ * m.u * G₁ m.σ * m.σ₁ - δ ^ 3 * m.u₁ ^ 3) 0 0 0 m.u₂ fun _ ↦ by ring).trans (by ring)
  · rw [jetPartialU_def, uAt_three]; simp only [withUAt_three, law7TemplateP]
    exact (deriv_eq_of_poly4 _
      (R m.σ * m.σ₁ + δ * m.u * G₁ m.σ * m.σ₁ * m.u₂ - δ ^ 3 * m.u₁ ^ 3 * m.u₂ -
        3 * δ * H m.σ * m.σ₁ * m.u₁ ^ 2)
      (δ * m.u * G m.σ) 0 0 0 m.u₃ fun _ ↦ by ring).trans (by ring)

private lemma eulerOpSigma_law7TemplateP {δ : ℝ} {R G G₁ H : ℝ → ℝ} {j : TJet3}
    (hR : DifferentiableAt ℝ R j.σ) (hG : HasDerivAt G (G₁ j.σ) j.σ)
    (hG₁ : DifferentiableAt ℝ G₁ j.σ) (hH : DifferentiableAt ℝ H j.σ) :
    eulerOpSigma 1 (law7TemplateP δ R G G₁ H) j =
      -δ * (G₁ j.σ - 6 * H j.σ) * j.u₁ * j.u₂ := by
  let P := law7TemplateP δ R G G₁ H
  have hpS0 : jetPartialSigma 0 P j =
      deriv R j.σ * j.σ₁ + δ * j.u * deriv G₁ j.σ * j.σ₁ * j.u₂ +
        δ * j.u * G₁ j.σ * j.u₃ - 3 * δ * deriv H j.σ * j.σ₁ * j.u₁ ^ 2 := by
    rw [jetPartialSigma_def, sigmaAt_zero]
    simp only [withSigmaAt_zero, P, law7TemplateP]
    have hd1 := hR.hasDerivAt.mul_const j.σ₁
    have hd2 := ((hG₁.hasDerivAt.const_mul (δ * j.u)).mul_const j.σ₁).mul_const j.u₂
    have hd3 := (hG.const_mul (δ * j.u)).mul_const j.u₃
    have hd4 := hasDerivAt_const j.σ (δ ^ 3 * j.u₁ ^ 3 * j.u₂)
    have hd5 := ((hH.hasDerivAt.const_mul (3 * δ)).mul_const j.σ₁).mul_const (j.u₁ ^ 2)
    exact (((((hd1.add hd2).add hd3).sub hd4).sub hd5).congr_deriv (by ring)).deriv
  have hpS1_fn : jetPartialSigma 1 P =
      fun m ↦ R m.σ + δ * m.u * G₁ m.σ * m.u₂ - 3 * δ * H m.σ * m.u₁ ^ 2 :=
    funext fun m ↦ (law7TemplateP_partials δ R G G₁ H m).1
  have hdtS1 : jetDt (jetPartialSigma 1 P) j =
      j.σ₁ * (deriv R j.σ + δ * j.u * deriv G₁ j.σ * j.u₂ - 3 * δ * deriv H j.σ * j.u₁ ^ 2) +
        j.u₁ * (δ * G₁ j.σ * j.u₂) +
        j.u₂ * (-6 * δ * H j.σ * j.u₁) +
        j.u₃ * (δ * j.u * G₁ j.σ) := by
    rw [hpS1_fn, jetDt_eq]
    simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
      uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
      withUAt_zero, withUAt_one, withUAt_two]
    have hdσ : deriv (fun x ↦ R x + δ * j.u * G₁ x * j.u₂ - 3 * δ * H x * j.u₁ ^ 2) j.σ =
        deriv R j.σ + δ * j.u * deriv G₁ j.σ * j.u₂ - 3 * δ * deriv H j.σ * j.u₁ ^ 2 :=
      (((hR.hasDerivAt.add ((hG₁.hasDerivAt.const_mul (δ * j.u)).mul_const j.u₂)).sub
        ((hH.hasDerivAt.const_mul (3 * δ)).mul_const (j.u₁ ^ 2))).congr_deriv (by ring)).deriv
    rw [hdσ,
      deriv_eq_of_poly4 _ (R j.σ - 3 * δ * H j.σ * j.u₁ ^ 2) (δ * G₁ j.σ * j.u₂) 0 0 0 j.u
        (fun _ ↦ by ring),
      deriv_const,
      deriv_eq_of_poly4 _ (R j.σ + δ * j.u * G₁ j.σ * j.u₂) 0 (-3 * δ * H j.σ) 0 0 j.u₁
        (fun _ ↦ by ring),
      deriv_const,
      deriv_eq_of_poly4 _ (R j.σ - 3 * δ * H j.σ * j.u₁ ^ 2) (δ * j.u * G₁ j.σ) 0 0 0 j.u₂
        (fun _ ↦ by ring)]
    ring
  rw [eulerOpSigma_def, Fin.sum_univ_four]
  simp only [show (0 : Fin 4) ≤ 1 by decide, show (1 : Fin 4) ≤ 1 by decide,
    show ¬ ((2 : Fin 4) ≤ 1) by decide, show ¬ ((3 : Fin 4) ≤ 1) by decide,
    ↓reduceIte, Fin.val_zero, Fin.val_one, iterNegDt_zero, iterNegDt_succ, add_zero]
  change jetPartialSigma 0 P j + -jetDt (jetPartialSigma 1 P) j = _
  rw [hpS0, hdtS1]; ring

private lemma dt1_templateU2 {δ : ℝ} {G₁ : ℝ → ℝ} {m : TJet3} (hG₁ : DifferentiableAt ℝ G₁ m.σ) :
    jetDt (fun k : TJet3 ↦ δ * k.u * G₁ k.σ * k.σ₁ - δ ^ 3 * k.u₁ ^ 3) m =
      δ * m.u * deriv G₁ m.σ * m.σ₁ ^ 2 + δ * G₁ m.σ * m.σ₁ * m.u₁ +
        δ * m.u * G₁ m.σ * m.σ₂ - 3 * δ ^ 3 * m.u₁ ^ 2 * m.u₂ := by
  rw [jetDt_eq]
  simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
    uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
    withUAt_zero, withUAt_one, withUAt_two]
  have hdσ : deriv (fun x ↦ δ * m.u * G₁ x * m.σ₁ - δ ^ 3 * m.u₁ ^ 3) m.σ =
      δ * m.u * deriv G₁ m.σ * m.σ₁ :=
    ((((hG₁.hasDerivAt.const_mul (δ * m.u)).mul_const m.σ₁).sub
      (hasDerivAt_const m.σ (δ ^ 3 * m.u₁ ^ 3))).congr_deriv (by ring)).deriv
  rw [hdσ,
    deriv_eq_of_poly4 _ (-δ ^ 3 * m.u₁ ^ 3) (δ * G₁ m.σ * m.σ₁) 0 0 0 m.u (fun _ ↦ by ring),
    deriv_eq_of_poly4 _ (-δ ^ 3 * m.u₁ ^ 3) (δ * m.u * G₁ m.σ) 0 0 0 m.σ₁ (fun _ ↦ by ring),
    deriv_eq_of_poly4 _ (δ * m.u * G₁ m.σ * m.σ₁) 0 0 (-δ ^ 3) 0 m.u₁ (fun _ ↦ by ring),
    deriv_const, deriv_const]
  ring

private lemma dt1_templateU3 {δ : ℝ} {G G₁ : ℝ → ℝ} {m : TJet3} (hG : HasDerivAt G (G₁ m.σ) m.σ) :
    jetDt (fun k : TJet3 ↦ δ * k.u * G k.σ) m =
      δ * m.u * G₁ m.σ * m.σ₁ + δ * G m.σ * m.u₁ := by
  rw [jetDt_eq]
  simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
    uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
    withUAt_zero, withUAt_one, withUAt_two]
  have hdσ : deriv (fun x ↦ δ * m.u * G x) m.σ = δ * m.u * G₁ m.σ :=
    (hG.const_mul (δ * m.u)).deriv
  rw [hdσ, deriv_eq_of_poly4 _ 0 (δ * G m.σ) 0 0 0 m.u (fun _ ↦ by ring),
    deriv_const, deriv_const, deriv_const, deriv_const]
  ring

private lemma dt2_templateU3 {δ : ℝ} {G G₁ : ℝ → ℝ} {m : TJet3}
    (hG : HasDerivAt G (G₁ m.σ) m.σ) (hG₁ : DifferentiableAt ℝ G₁ m.σ) :
    jetDt (fun k : TJet3 ↦ δ * k.u * G₁ k.σ * k.σ₁ + δ * G k.σ * k.u₁) m =
      δ * m.u * deriv G₁ m.σ * m.σ₁ ^ 2 + 2 * δ * G₁ m.σ * m.σ₁ * m.u₁ +
        δ * m.u * G₁ m.σ * m.σ₂ + δ * G m.σ * m.u₂ := by
  rw [jetDt_eq]
  simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
    uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
    withUAt_zero, withUAt_one, withUAt_two]
  have hdσ : deriv (fun x ↦ δ * m.u * G₁ x * m.σ₁ + δ * G x * m.u₁) m.σ =
      δ * m.u * deriv G₁ m.σ * m.σ₁ + δ * G₁ m.σ * m.u₁ :=
    ((((hG₁.hasDerivAt.const_mul (δ * m.u)).mul_const m.σ₁).add
      ((hG.const_mul δ).mul_const m.u₁)).congr_deriv (by ring)).deriv
  rw [hdσ,
    deriv_eq_of_poly4 _ (δ * G m.σ * m.u₁) (δ * G₁ m.σ * m.σ₁) 0 0 0 m.u (fun _ ↦ by ring),
    deriv_eq_of_poly4 _ (δ * G m.σ * m.u₁) (δ * m.u * G₁ m.σ) 0 0 0 m.σ₁ (fun _ ↦ by ring),
    deriv_eq_of_poly4 _ (δ * m.u * G₁ m.σ * m.σ₁) (δ * G m.σ) 0 0 0 m.u₁ (fun _ ↦ by ring),
    deriv_const, deriv_const]
  ring

private lemma eulerOpU_law7TemplateP {δ : ℝ} {R G G₁ H : ℝ → ℝ} {j : TJet3} {U : Set ℝ}
    (hU : IsOpen U) (hjU : j.σ ∈ U)
    (hG : ∀ x ∈ U, HasDerivAt G (G₁ x) x)
    (hG₁ : ∀ x ∈ U, DifferentiableAt ℝ G₁ x)
    (hdG₁ : DifferentiableAt ℝ (deriv G₁) j.σ)
    (hH : DifferentiableAt ℝ H j.σ) :
    eulerOpU 3 (law7TemplateP δ R G G₁ H) j =
      -δ * ((G₁ j.σ - 6 * H j.σ) * (j.σ₁ * j.u₂ + j.σ₂ * j.u₁) +
        (deriv G₁ j.σ - 6 * deriv H j.σ) * j.σ₁ ^ 2 * j.u₁) := by
  let P := law7TemplateP δ R G G₁ H
  have hUnhds : U ∈ nhds j.σ := hU.mem_nhds hjU
  have hpU0 := (law7TemplateP_partials δ R G G₁ H j).2.1
  have hpU1 : jetPartialU 1 P =
      fun m ↦ -6 * δ * H m.σ * m.σ₁ * m.u₁ - 3 * δ ^ 3 * m.u₁ ^ 2 * m.u₂ :=
    funext fun m ↦ (law7TemplateP_partials δ R G G₁ H m).2.2.1
  have hpU2 : jetPartialU 2 P = fun m ↦ δ * m.u * G₁ m.σ * m.σ₁ - δ ^ 3 * m.u₁ ^ 3 :=
    funext fun m ↦ (law7TemplateP_partials δ R G G₁ H m).2.2.2.1
  have hpU3 : jetPartialU 3 P = fun m ↦ δ * m.u * G m.σ :=
    funext fun m ↦ (law7TemplateP_partials δ R G G₁ H m).2.2.2.2
  have hdtU1 : jetDt (jetPartialU 1 P) j =
      -6 * δ * deriv H j.σ * j.σ₁ ^ 2 * j.u₁ - 6 * δ * H j.σ * j.σ₂ * j.u₁ -
        6 * δ * H j.σ * j.σ₁ * j.u₂ - 6 * δ ^ 3 * j.u₁ * j.u₂ ^ 2 -
        3 * δ ^ 3 * j.u₁ ^ 2 * j.u₃ := by
    rw [hpU1, jetDt_eq]
    simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
      uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
      withUAt_zero, withUAt_one, withUAt_two]
    have hdσ : deriv (fun x ↦ -6 * δ * H x * j.σ₁ * j.u₁ - 3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂) j.σ =
        -6 * δ * deriv H j.σ * j.σ₁ * j.u₁ :=
      (((((hH.hasDerivAt.const_mul (-6 * δ)).mul_const j.σ₁).mul_const j.u₁).sub
        (hasDerivAt_const j.σ (3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂))).congr_deriv (by ring)).deriv
    rw [hdσ, deriv_const,
      deriv_eq_of_poly4 _ (-3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂) (-6 * δ * H j.σ * j.u₁) 0 0 0 j.σ₁
        (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ 0 (-6 * δ * H j.σ * j.σ₁) (-3 * δ ^ 3 * j.u₂) 0 0 j.u₁
        (fun _ ↦ by ring),
      deriv_const,
      deriv_eq_of_poly4 _ (-6 * δ * H j.σ * j.σ₁ * j.u₁) (-3 * δ ^ 3 * j.u₁ ^ 2) 0 0 0 j.u₂
        (fun _ ↦ by ring)]
    ring
  let Q2 : TJet3 → ℝ := fun m ↦ δ * m.u * deriv G₁ m.σ * m.σ₁ ^ 2 +
    δ * G₁ m.σ * m.σ₁ * m.u₁ + δ * m.u * G₁ m.σ * m.σ₂ - 3 * δ ^ 3 * m.u₁ ^ 2 * m.u₂
  have hdt2U2 : jetDt (fun m ↦ -jetDt (jetPartialU 2 P) m) j =
      -(δ * j.u * deriv (deriv G₁) j.σ * j.σ₁ ^ 3 +
        2 * δ * deriv G₁ j.σ * j.σ₁ ^ 2 * j.u₁ +
        3 * δ * j.u * deriv G₁ j.σ * j.σ₁ * j.σ₂ +
        2 * δ * G₁ j.σ * j.σ₂ * j.u₁ + δ * G₁ j.σ * j.σ₁ * j.u₂ +
        δ * j.u * G₁ j.σ * j.σ₃ - 6 * δ ^ 3 * j.u₁ * j.u₂ ^ 2 -
        3 * δ ^ 3 * j.u₁ ^ 2 * j.u₃) := by
    rw [jetDt_neg_fn, jetDt_congr_sigma (Ψ := Q2) hUnhds fun m hm ↦ by
      rw [hpU2]; exact dt1_templateU2 (hG₁ m.σ hm)]
    rw [jetDt_eq]
    simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
      uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
      withUAt_zero, withUAt_one, withUAt_two, Q2]
    have hdσ : deriv (fun x ↦ δ * j.u * deriv G₁ x * j.σ₁ ^ 2 + δ * G₁ x * j.σ₁ * j.u₁ +
          δ * j.u * G₁ x * j.σ₂ - 3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂) j.σ =
        δ * j.u * deriv (deriv G₁) j.σ * j.σ₁ ^ 2 + δ * deriv G₁ j.σ * j.σ₁ * j.u₁ +
          δ * j.u * deriv G₁ j.σ * j.σ₂ :=
      ((((((hdG₁.hasDerivAt.const_mul (δ * j.u)).mul_const (j.σ₁ ^ 2)).add
        (((hG₁ j.σ hjU).hasDerivAt.const_mul δ).mul_const j.σ₁ |>.mul_const j.u₁)).add
        (((hG₁ j.σ hjU).hasDerivAt.const_mul (δ * j.u)).mul_const j.σ₂)).sub
        (hasDerivAt_const j.σ (3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂))).congr_deriv (by ring)).deriv
    rw [hdσ,
      deriv_eq_of_poly4 _ (δ * G₁ j.σ * j.σ₁ * j.u₁ - 3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂)
        (δ * deriv G₁ j.σ * j.σ₁ ^ 2 + δ * G₁ j.σ * j.σ₂) 0 0 0 j.u (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * G₁ j.σ * j.σ₂ - 3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂)
        (δ * G₁ j.σ * j.u₁) (δ * j.u * deriv G₁ j.σ) 0 0 j.σ₁ (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * deriv G₁ j.σ * j.σ₁ ^ 2 + δ * j.u * G₁ j.σ * j.σ₂)
        (δ * G₁ j.σ * j.σ₁) (-3 * δ ^ 3 * j.u₂) 0 0 j.u₁ (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * deriv G₁ j.σ * j.σ₁ ^ 2 + δ * G₁ j.σ * j.σ₁ * j.u₁ -
          3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂) (δ * j.u * G₁ j.σ) 0 0 0 j.σ₂ (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * deriv G₁ j.σ * j.σ₁ ^ 2 + δ * G₁ j.σ * j.σ₁ * j.u₁ +
          δ * j.u * G₁ j.σ * j.σ₂) (-3 * δ ^ 3 * j.u₁ ^ 2) 0 0 0 j.u₂ (fun _ ↦ by ring)]
    ring
  let Q3a : TJet3 → ℝ := fun k ↦ δ * k.u * G₁ k.σ * k.σ₁ + δ * G k.σ * k.u₁
  let Q3 : TJet3 → ℝ := fun m ↦ δ * m.u * deriv G₁ m.σ * m.σ₁ ^ 2 +
    2 * δ * G₁ m.σ * m.σ₁ * m.u₁ + δ * m.u * G₁ m.σ * m.σ₂ + δ * G m.σ * m.u₂
  have hdt2U3_on : ∀ m : TJet3, m.σ ∈ U →
      jetDt (fun k ↦ -jetDt (jetPartialU 3 P) k) m = -Q3 m := fun m hm ↦ by
    rw [jetDt_neg_fn, jetDt_congr_sigma (Ψ := Q3a) (hU.mem_nhds hm) fun k hk ↦ by
      rw [hpU3]; exact dt1_templateU3 (hG k.σ hk)]
    exact congrArg Neg.neg (dt2_templateU3 (hG m.σ hm) (hG₁ m.σ hm))
  have hdt3U3 : jetDt (fun m ↦ -jetDt (fun k ↦ -jetDt (jetPartialU 3 P) k) m) j =
      δ * j.u * deriv (deriv G₁) j.σ * j.σ₁ ^ 3 +
        3 * δ * deriv G₁ j.σ * j.σ₁ ^ 2 * j.u₁ +
        3 * δ * j.u * deriv G₁ j.σ * j.σ₁ * j.σ₂ +
        3 * δ * G₁ j.σ * j.σ₂ * j.u₁ + 3 * δ * G₁ j.σ * j.σ₁ * j.u₂ +
        δ * j.u * G₁ j.σ * j.σ₃ + δ * G j.σ * j.u₃ := by
    rw [jetDt_congr_sigma (Ψ := Q3) hUnhds fun m hm ↦ by rw [hdt2U3_on m hm, neg_neg]]
    rw [jetDt_eq]
    simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
      uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
      withUAt_zero, withUAt_one, withUAt_two, Q3]
    have hdσ : deriv (fun x ↦ δ * j.u * deriv G₁ x * j.σ₁ ^ 2 + 2 * δ * G₁ x * j.σ₁ * j.u₁ +
          δ * j.u * G₁ x * j.σ₂ + δ * G x * j.u₂) j.σ =
        δ * j.u * deriv (deriv G₁) j.σ * j.σ₁ ^ 2 + 2 * δ * deriv G₁ j.σ * j.σ₁ * j.u₁ +
          δ * j.u * deriv G₁ j.σ * j.σ₂ + δ * G₁ j.σ * j.u₂ :=
      ((((((hdG₁.hasDerivAt.const_mul (δ * j.u)).mul_const (j.σ₁ ^ 2)).add
        (((hG₁ j.σ hjU).hasDerivAt.const_mul (2 * δ)).mul_const j.σ₁ |>.mul_const j.u₁)).add
        (((hG₁ j.σ hjU).hasDerivAt.const_mul (δ * j.u)).mul_const j.σ₂)).add
        (((hG j.σ hjU).const_mul δ).mul_const j.u₂)).congr_deriv (by ring)).deriv
    rw [hdσ,
      deriv_eq_of_poly4 _ (2 * δ * G₁ j.σ * j.σ₁ * j.u₁ + δ * G j.σ * j.u₂)
        (δ * deriv G₁ j.σ * j.σ₁ ^ 2 + δ * G₁ j.σ * j.σ₂) 0 0 0 j.u (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * G₁ j.σ * j.σ₂ + δ * G j.σ * j.u₂)
        (2 * δ * G₁ j.σ * j.u₁) (δ * j.u * deriv G₁ j.σ) 0 0 j.σ₁ (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * deriv G₁ j.σ * j.σ₁ ^ 2 + δ * j.u * G₁ j.σ * j.σ₂ +
          δ * G j.σ * j.u₂) (2 * δ * G₁ j.σ * j.σ₁) 0 0 0 j.u₁ (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * deriv G₁ j.σ * j.σ₁ ^ 2 + 2 * δ * G₁ j.σ * j.σ₁ * j.u₁ +
          δ * G j.σ * j.u₂) (δ * j.u * G₁ j.σ) 0 0 0 j.σ₂ (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * deriv G₁ j.σ * j.σ₁ ^ 2 + 2 * δ * G₁ j.σ * j.σ₁ * j.u₁ +
          δ * j.u * G₁ j.σ * j.σ₂) (δ * G j.σ) 0 0 0 j.u₂ (fun _ ↦ by ring)]
    ring
  rw [eulerOpU_def, Fin.sum_univ_four]
  simp only [show (0 : Fin 4) ≤ 3 by decide, show (1 : Fin 4) ≤ 3 by decide,
    show (2 : Fin 4) ≤ 3 by decide, show (3 : Fin 4) ≤ 3 by decide,
    ↓reduceIte, show (0 : Fin 4).1 = 0 by rfl, show (1 : Fin 4).1 = 1 by rfl,
    show (2 : Fin 4).1 = 2 by rfl, show (3 : Fin 4).1 = 3 by rfl,
    iterNegDt_succ, iterNegDt_zero]
  have hi1 : iterNegDt 1 (jetPartialU 2 P) = fun m ↦ -jetDt (jetPartialU 2 P) m := by
    ext m; rw [iterNegDt_succ 0, iterNegDt_zero]
  have hi2 : iterNegDt 2 (jetPartialU 3 P) =
      fun m ↦ -jetDt (fun k ↦ -jetDt (jetPartialU 3 P) k) m := by
    ext m; rw [iterNegDt_succ 1, show iterNegDt 1 (jetPartialU 3 P) =
      fun k ↦ -jetDt (jetPartialU 3 P) k by ext k; rw [iterNegDt_succ 0, iterNegDt_zero]]
  change jetPartialU 0 P j + -jetDt (jetPartialU 1 P) j +
    -jetDt (iterNegDt 1 (jetPartialU 2 P)) j +
    -jetDt (iterNegDt 2 (jetPartialU 3 P)) j = _
  rw [hi1, hi2, hpU0, hdtU1, hdt2U2, hdt3U3]; ring

/-! ### 2. Law 7 Density Ansatz and Variational Euler-Operator Derivation of the Generating ODE -/

/-- General rank-`(3n + 4)` conserved-density ansatz `T^y = σ² u F(σ) σ_t - δ² σ u_t³` with unknown
scalar function `F(σ)`. -/
noncomputable def consLaw7DensityAnsatz (δ : ℝ) (F : ℝ → ℝ) (σ u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  σ p ^ 2 * u p * F (σ p) * partialSnd σ p - δ ^ 2 * σ p * partialSnd u p ^ 3

/-- Function-level definition of `consLaw7DensityAnsatz`. -/
theorem consLaw7DensityAnsatz_def (δ : ℝ) (F : ℝ → ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw7DensityAnsatz δ F σ u = fun p ↦
      σ p ^ 2 * u p * F (σ p) * partialSnd σ p - δ ^ 2 * σ p * partialSnd u p ^ 3 := by rfl

/-- Pointwise evaluation of `consLaw7DensityAnsatz`. -/
@[simp] theorem consLaw7DensityAnsatz_apply (δ : ℝ) (F : ℝ → ℝ) (σ u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    consLaw7DensityAnsatz δ F σ u p =
      σ p ^ 2 * u p * F (σ p) * partialSnd σ p - δ ^ 2 * σ p * partialSnd u p ^ 3 := by rfl

/-- On-shell 1D `t`-jet divergence `P = D_y (consLaw7DensityAnsatz δ F)` evaluated on solutions of
the constitutive PDE system. -/
noncomputable def consLaw7AnsatzOnShellP (δ β n : ℝ) (F : ℝ → ℝ) (j : TJet3) : ℝ :=
  (1 / δ) * j.σ ^ 3 * (β + j.σ ^ 2) ^ n * F j.σ * j.σ₁ +
    δ * j.u * (2 * j.σ * F j.σ + j.σ ^ 2 * deriv F j.σ) * j.σ₁ * j.u₂ +
    δ * j.u * j.σ ^ 2 * F j.σ * j.u₃ -
    δ ^ 3 * j.u₁ ^ 3 * j.u₂ -
    3 * δ * j.σ * ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) *
      j.σ₁ * j.u₁ ^ 2

/-- Function-level definition of `consLaw7AnsatzOnShellP`. -/
theorem consLaw7AnsatzOnShellP_def (δ β n : ℝ) (F : ℝ → ℝ) :
    consLaw7AnsatzOnShellP δ β n F = fun j ↦
      (1 / δ) * j.σ ^ 3 * (β + j.σ ^ 2) ^ n * F j.σ * j.σ₁ +
        δ * j.u * (2 * j.σ * F j.σ + j.σ ^ 2 * deriv F j.σ) * j.σ₁ * j.u₂ +
        δ * j.u * j.σ ^ 2 * F j.σ * j.u₃ -
        δ ^ 3 * j.u₁ ^ 3 * j.u₂ -
        3 * δ * j.σ * ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) *
          j.σ₁ * j.u₁ ^ 2 := by rfl

/-- Pointwise evaluation of `consLaw7AnsatzOnShellP`. -/
@[simp] theorem consLaw7AnsatzOnShellP_apply (δ β n : ℝ) (F : ℝ → ℝ) (j : TJet3) :
    consLaw7AnsatzOnShellP δ β n F j =
      (1 / δ) * j.σ ^ 3 * (β + j.σ ^ 2) ^ n * F j.σ * j.σ₁ +
        δ * j.u * (2 * j.σ * F j.σ + j.σ ^ 2 * deriv F j.σ) * j.σ₁ * j.u₂ +
        δ * j.u * j.σ ^ 2 * F j.σ * j.u₃ -
        δ ^ 3 * j.u₁ ^ 3 * j.u₂ -
        3 * δ * j.σ * ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) *
          j.σ₁ * j.u₁ ^ 2 := by rfl

/-- On `C² × C³` solutions of the constitutive PDE system (`0 < β` or natural `n`),
`D_y (consLaw7DensityAnsatz δ F σ u)` at `p ∈ Ω` equals `consLaw7AnsatzOnShellP` on `tjet3Of`. -/
theorem partialFst_consLaw7DensityAnsatz_eq_onShellP {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {F : ℝ → ℝ}
    {σ u : ℝ × ℝ → ℝ} (hsol : IsConstitutiveSolOn δ β n Ω σ u)
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 3 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (hF : ContDiffAt ℝ 1 F (σ p)) :
    partialFst (consLaw7DensityAnsatz δ F σ u) p =
      consLaw7AnsatzOnShellP δ β n F (tjet3Of σ u p) := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ1, hu2, heq⟩
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := eventually_nhds_iff.mp (hF.eventually (by simp))
  let W : Set (ℝ × ℝ) := Ω ∩ σ ⁻¹' U
  have hW_open : IsOpen W := hσ1.continuousOn.isOpen_inter_preimage hΩ hU_open
  have hpW : p ∈ W := ⟨hp, hpU⟩
  have hW_sub : W ⊆ Ω := Set.inter_subset_left
  have hW_U : Set.MapsTo σ W U := fun _ hq ↦ hq.2
  have hu1 : ContDiffOn ℝ 1 u W := (hu.of_le (by norm_num)).mono hW_sub
  have hσ1W : ContDiffOn ℝ 1 σ W := hσ1.mono hW_sub
  have hσt1 : ContDiffOn ℝ 1 (partialSnd σ) W := (hσ.partialSnd (n := 1) hΩ).mono hW_sub
  have hut1 : ContDiffOn ℝ 1 (partialSnd u) W :=
    ((hu.partialSnd (n := 2) hΩ).of_le (by norm_num)).mono hW_sub
  let G : ℝ → ℝ := fun s ↦ s ^ 2 * F s
  have hG_cdU : ContDiffOn ℝ 1 G U :=
    (contDiffOn_id.pow 2).mul (fun s hs ↦ (hU_sub s hs).contDiffWithinAt)
  have hGσ_cd : ContDiffOn ℝ 1 (fun q ↦ G (σ q)) W := hG_cdU.comp hσ1W hW_U
  have hG_hd : HasDerivAt G (2 * σ p * F (σ p) + σ p ^ 2 * deriv F (σ p)) (σ p) := by
    have hFd : DifferentiableAt ℝ F (σ p) := hF.differentiableAt one_ne_zero
    exact ((hasDerivAt_pow 2 (σ p)).mul hFd.hasDerivAt).congr_deriv (by push_cast; ring)
  have hG_fst : partialFst (fun q ↦ G (σ q)) p =
      (2 * σ p * F (σ p) + σ p ^ 2 * deriv F (σ p)) * partialFst σ p := by
    rw [← hG_hd.deriv]
    exact partialFst_comp_scalar hG_hd.differentiableAt
      (hσ1W.differentiableAt_fst hW_open le_rfl hpW)
  have hTy_eq : consLaw7DensityAnsatz δ F σ u = fun q ↦
      (u q * G (σ q)) * partialSnd σ q - δ ^ 2 * (σ q * partialSnd u q ^ 3) := by
    ext q; simp only [consLaw7DensityAnsatz_apply, G]; ring
  have hTy : partialFst (consLaw7DensityAnsatz δ F σ u) p =
      (partialFst u p * G (σ p) +
          u p * ((2 * σ p * F (σ p) + σ p ^ 2 * deriv F (σ p)) * partialFst σ p)) *
          partialSnd σ p +
        u p * G (σ p) * partialFst (partialSnd σ) p -
        δ ^ 2 * (partialFst σ p * partialSnd u p ^ 3 +
          3 * σ p * partialSnd u p ^ 2 * partialFst (partialSnd u) p) := by
    rw [hTy_eq,
      ((hu1.mul hGσ_cd).mul hσt1).partialFst_sub
        (contDiffOn_const.mul (hσ1W.mul (hut1.pow 3))) hW_open hpW,
      (hu1.mul hGσ_cd).partialFst_mul hσt1 hW_open hpW,
      hu1.partialFst_mul hGσ_cd hW_open hpW, hG_fst, partialFst_const_mul_eq,
      hσ1W.partialFst_mul (hut1.pow 3) hW_open hpW,
      partialFst_pow 3 (hut1.differentiableAt_fst hW_open le_rfl hpW)]
    push_cast; ring
  have hσ_ty : partialFst (partialSnd σ) p = δ * partialSnd (partialSnd (partialSnd u)) p := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hσ hp,
      partialSnd_congrOn hΩ hp (fun q hq ↦ (heq q hq).1), partialSnd_const_mul_eq]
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
  rw [hTy, (heq p hp).1, (heq p hp).2, hσ_ty, hu_ty]
  simp only [consLaw7AnsatzOnShellP_apply, tjet3Of_σ, tjet3Of_u, tjet3Of_σ₁, tjet3Of_u₁,
    tjet3Of_u₂, tjet3Of_u₃, G, stressPowDeriv]
  field_simp [hδ]; ring

/-- Variational Euler operator `ℰ_{σ(t)} P` evaluated on `consLaw7AnsatzOnShellP δ β n F` (`0 < β`,
`ContDiffAt ℝ 2 F j.σ`): all derivative monomials cancel except `-δ σ (...) u_t u_{tt}` multiplying
the generating scalar ODE residual. -/
theorem eulerOpSigma_consLaw7AnsatzOnShellP {δ β n : ℝ} {F : ℝ → ℝ} {j : TJet3}
    (hβ : 0 < β) (hF : ContDiffAt ℝ 2 F j.σ) :
    eulerOpSigma 1 (consLaw7AnsatzOnShellP δ β n F) j =
      -δ * j.σ *
        (j.σ * deriv F j.σ + 2 * F j.σ -
          6 * (β + (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ (n - 1)) *
        j.u₁ * j.u₂ := by
  let R : ℝ → ℝ := fun s ↦ (1 / δ) * s ^ 3 * (β + s ^ 2) ^ n * F s
  let G : ℝ → ℝ := fun s ↦ s ^ 2 * F s
  let G₁ : ℝ → ℝ := fun s ↦ 2 * s * F s + s ^ 2 * deriv F s
  let H : ℝ → ℝ := fun s ↦ s * stressPowDeriv β n s
  have hFd : DifferentiableAt ℝ F j.σ := (hF.of_le (by norm_num)).differentiableAt one_ne_zero
  have hdFd : DifferentiableAt ℝ (deriv F) j.σ :=
    (contDiffAt_deriv_nat (m := 1) (by simpa using hF)).differentiableAt one_ne_zero
  have hR : DifferentiableAt ℝ R j.σ :=
    (((differentiableAt_const (1 / δ)).mul (differentiableAt_id.pow 3)).mul
      ((contDiff_rpow_quad_scalar (Or.inl hβ)).differentiable one_ne_zero j.σ)).mul hFd
  have hG : HasDerivAt G (G₁ j.σ) j.σ :=
    ((hasDerivAt_pow 2 j.σ).mul hFd.hasDerivAt).congr_deriv (by push_cast; ring)
  have hG₁ : DifferentiableAt ℝ G₁ j.σ :=
    (((differentiableAt_const 2).mul differentiableAt_id).mul hFd).add
      ((differentiableAt_id.pow 2).mul hdFd)
  have hH : DifferentiableAt ℝ H j.σ :=
    differentiableAt_id.mul
      ((contDiff_stressPowDeriv (Or.inl hβ) 1).differentiable one_ne_zero j.σ)
  have hP_eq : consLaw7AnsatzOnShellP δ β n F = law7TemplateP δ R G G₁ H := by
    ext m
    simp only [consLaw7AnsatzOnShellP_apply, law7TemplateP, R, G, G₁, H, stressPowDeriv]
    ring
  rw [hP_eq, eulerOpSigma_law7TemplateP hR hG hG₁ hH]
  dsimp only [G₁, H]
  rw [stressPowDeriv_eq_factor hβ j.σ]; ring

/-- Variational Euler operator `ℰ_{u(t)} P` evaluated on `consLaw7AnsatzOnShellP δ β n F` (`0 < β`,
`ContDiffAt ℝ 3 F j.σ`), expressed in terms of the generating scalar ODE residual and its `σ`
derivative. -/
theorem eulerOpU_consLaw7AnsatzOnShellP {δ β n : ℝ} {F : ℝ → ℝ} {j : TJet3}
    (hβ : 0 < β) (hF : ContDiffAt ℝ 3 F j.σ) :
    eulerOpU 3 (consLaw7AnsatzOnShellP δ β n F) j =
      -δ *
        (j.σ * (j.σ * deriv F j.σ + 2 * F j.σ -
            6 * (β + (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ (n - 1)) *
          (j.σ₁ * j.u₂ + j.σ₂ * j.u₁) +
        deriv (fun s ↦ s * (s * deriv F s + 2 * F s -
            6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1))) j.σ *
          j.σ₁ ^ 2 * j.u₁) := by
  let R : ℝ → ℝ := fun s ↦ (1 / δ) * s ^ 3 * (β + s ^ 2) ^ n * F s
  let G : ℝ → ℝ := fun s ↦ s ^ 2 * F s
  let G₁ : ℝ → ℝ := fun s ↦ 2 * s * F s + s ^ 2 * deriv F s
  let H : ℝ → ℝ := fun s ↦ s * stressPowDeriv β n s
  obtain ⟨U, hU_sub, hU_open, hjU⟩ := eventually_nhds_iff.mp (hF.eventually (by simp))
  have hG : ∀ x ∈ U, HasDerivAt G (G₁ x) x := fun x hx ↦ by
    have hFd : DifferentiableAt ℝ F x :=
      ((hU_sub x hx).of_le (by norm_num)).differentiableAt one_ne_zero
    exact ((hasDerivAt_pow 2 x).mul hFd.hasDerivAt).congr_deriv (by push_cast; ring)
  have hG₁_cdU : ∀ x ∈ U, ContDiffAt ℝ 2 G₁ x := fun x hx ↦ by
    have hF2 : ContDiffAt ℝ 2 F x := (hU_sub x hx).of_le (by norm_num)
    have hdF2 : ContDiffAt ℝ 2 (deriv F) x :=
      contDiffAt_deriv_nat (m := 2) (by simpa using hU_sub x hx)
    exact ((contDiffAt_const.mul contDiffAt_id).mul hF2).add
      ((contDiffAt_id.pow 2).mul hdF2)
  have hG₁_diff : ∀ x ∈ U, DifferentiableAt ℝ G₁ x := fun x hx ↦
    ((hG₁_cdU x hx).of_le (by norm_num)).differentiableAt one_ne_zero
  have hdG₁ : DifferentiableAt ℝ (deriv G₁) j.σ :=
    (contDiffAt_deriv_nat (m := 1) (by simpa using hG₁_cdU j.σ hjU)).differentiableAt one_ne_zero
  have hH_cd : ContDiff ℝ 2 H := contDiff_id.mul (contDiff_stressPowDeriv (Or.inl hβ) 2)
  have hH : DifferentiableAt ℝ H j.σ := hH_cd.differentiable (by norm_num) j.σ
  have hP_eq : consLaw7AnsatzOnShellP δ β n F = law7TemplateP δ R G G₁ H := by
    ext m
    simp only [consLaw7AnsatzOnShellP_apply, law7TemplateP, R, G, G₁, H, stressPowDeriv]
    ring
  have hd_sub : deriv (fun s ↦ G₁ s - 6 * H s) j.σ = deriv G₁ j.σ - 6 * deriv H j.σ := by
    have h1 := (hG₁_diff j.σ hjU).hasDerivAt
    have h2 := hH.hasDerivAt.const_mul 6
    exact (h1.sub h2).deriv
  have hfun_sub : (fun s ↦ G₁ s - 6 * H s) = fun s ↦
      s * (s * deriv F s + 2 * F s -
        6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1)) := by
    ext s; dsimp only [G₁, H]; rw [stressPowDeriv_eq_factor hβ s]; ring
  rw [hP_eq, eulerOpU_law7TemplateP hU_open hjU hG hG₁_diff hdG₁ hH, ← hd_sub, hfun_sub]
  dsimp only [G₁, H]; rw [stressPowDeriv_eq_factor hβ j.σ]; ring

/-- Away from `σ = 0`, identical vanishing of both variational Euler operators
`ℰ_{σ(t)} P = 0` and `ℰ_{u(t)} P = 0` on `consLaw7AnsatzOnShellP δ β n F` (`δ ≠ 0`, `0 < β`)
is equivalent to the generating first-order ODE
`s F'(s) + 2 F(s) = 6 (β + (2n + 1) s²) (β + s²)^(n - 1)` for all `s ≠ 0`. -/
theorem euler_consLaw7AnsatzOnShellP_eq_zero_iff_ode {δ β n : ℝ} {F : ℝ → ℝ}
    (hδ : δ ≠ 0) (hβ : 0 < β) (hF : ∀ s : ℝ, s ≠ 0 → ContDiffAt ℝ 3 F s) :
    (∀ j : TJet3, j.σ ≠ 0 →
        eulerOpSigma 1 (consLaw7AnsatzOnShellP δ β n F) j = 0 ∧
          eulerOpU 3 (consLaw7AnsatzOnShellP δ β n F) j = 0) ↔
      ∀ s : ℝ, s ≠ 0 →
        s * deriv F s + 2 * F s =
          6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1) := by
  constructor
  · intro heul s hs
    let j : TJet3 := ⟨s, 0, 0, 1, 0, 1, 0, 0⟩
    have hjσ : j.σ = s := rfl
    have h1 := (heul j (hjσ ▸ hs)).1
    rw [eulerOpSigma_consLaw7AnsatzOnShellP hβ ((hF s hs).of_le (by norm_num))] at h1
    dsimp only [j] at h1
    have hmul : (δ * s) * (s * deriv F s + 2 * F s -
        6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hmul2 | hode
    · exact False.elim ((mul_ne_zero hδ hs) hmul2)
    · linarith
  · intro hode j hj
    have hsub : ∀ s : ℝ, s ≠ 0 →
        s * (s * deriv F s + 2 * F s -
          6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1)) = 0 := fun s hs ↦ by
      rw [hode s hs, sub_self, mul_zero]
    have hd0 : deriv (fun s ↦ s * (s * deriv F s + 2 * F s -
        6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1))) j.σ = 0 := by
      have hev : (fun s ↦ s * (s * deriv F s + 2 * F s -
          6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1))) =ᶠ[nhds j.σ] fun _ ↦ 0 := by
        filter_upwards [isOpen_ne.mem_nhds hj] with s hs
        exact hsub s hs
      rw [hev.deriv_eq, deriv_const]
    refine ⟨?_, ?_⟩
    · rw [eulerOpSigma_consLaw7AnsatzOnShellP hβ ((hF j.σ hj).of_le (by norm_num)),
        hode j.σ hj, sub_self]; ring
    · rw [eulerOpU_consLaw7AnsatzOnShellP hβ (hF j.σ hj), hode j.σ hj, sub_self, hd0]; ring

/-- Global `C³` version: for `δ ≠ 0`, `0 < β`, and `ContDiff ℝ 3 F`, identical vanishing of
`ℰ_{σ(t)} P = 0` and `ℰ_{u(t)} P = 0` for all `j : TJet3` is equivalent to the generating ODE
holding for all `s ∈ ℝ`. -/
theorem euler_consLaw7AnsatzOnShellP_global_iff_ode {δ β n : ℝ} {F : ℝ → ℝ}
    (hδ : δ ≠ 0) (hβ : 0 < β) (hF : ContDiff ℝ 3 F) :
    (∀ j : TJet3,
        eulerOpSigma 1 (consLaw7AnsatzOnShellP δ β n F) j = 0 ∧
          eulerOpU 3 (consLaw7AnsatzOnShellP δ β n F) j = 0) ↔
      ∀ s : ℝ,
        s * deriv F s + 2 * F s =
          6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1) := by
  constructor
  · intro heul s
    by_cases hs : s = 0
    · subst hs
      let j : TJet3 := ⟨0, 0, 1, 1, 0, 0, 0, 0⟩
      have h2 := (heul j).2
      rw [eulerOpU_consLaw7AnsatzOnShellP hβ hF.contDiffAt] at h2
      dsimp only [j] at h2
      let R : ℝ → ℝ := fun x ↦ x * deriv F x + 2 * F x -
        6 * (β + (2 * n + 1) * x ^ 2) * (β + x ^ 2) ^ (n - 1)
      have hR_diff : DifferentiableAt ℝ R 0 := by
        have hdF : ContDiff ℝ 2 (deriv F) := contDiff_deriv_nat (m := 2) (by simpa using hF)
        have hcd : ContDiff ℝ 1 R :=
          ((contDiff_id.mul (hdF.of_le (by norm_num))).add
            (contDiff_const.mul (hF.of_le (by norm_num)))).sub
            ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))).mul
              (contDiff_rpow_quad_scalar (Or.inl hβ)))
        exact hcd.differentiable one_ne_zero 0
      have hd0 : deriv (fun x ↦ x * R x) 0 = R 0 := by
        have hd : HasDerivAt (fun x ↦ x * R x) (1 * R 0 + 0 * deriv R 0) 0 :=
          (hasDerivAt_id' (0 : ℝ)).mul hR_diff.hasDerivAt
        rw [hd.deriv]; ring
      change -δ * (0 * R 0 * (1 * 0 + 0 * 1) + deriv (fun x ↦ x * R x) 0 * 1 ^ 2 * 1) = 0 at h2
      rw [hd0] at h2
      have hR0 : R 0 = 0 := by
        have hm : δ * R 0 = 0 := by linarith
        exact (mul_eq_zero.mp hm).resolve_left hδ
      dsimp only [R] at hR0
      linarith
    · exact (euler_consLaw7AnsatzOnShellP_eq_zero_iff_ode hδ hβ fun _ _ ↦ hF.contDiffAt).mp
        (fun j _ ↦ heul j) s hs
  · intro hode j
    have hfun : (fun s : ℝ ↦ s * (s * deriv F s + 2 * F s -
        6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1))) = fun _ ↦ 0 := by
      ext s; rw [hode s, sub_self, mul_zero]
    refine ⟨?_, ?_⟩
    · rw [eulerOpSigma_consLaw7AnsatzOnShellP hβ (hF.contDiffAt.of_le (by norm_num)),
        hode j.σ, sub_self]; ring
    · rw [eulerOpU_consLaw7AnsatzOnShellP hβ hF.contDiffAt, hfun, deriv_const,
        hode j.σ, sub_self]; ring

/-! ### 3. Conservation Law 7: ODE Solution, General-`n` Pair, Reductions, and Witness -/

/-- General solution `F(σ)` of the first-order scalar ODE
`σ F' + 2 F = 6 (β + (2n + 1) σ²) (β + σ²)^(n - 1)` for Conservation Law 7. -/
noncomputable def consLaw7SolF (β n c : ℝ) (s : ℝ) : ℝ :=
  -(3 / ((n + 1) * s ^ 2)) * (β - (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ n + c / s ^ 2

/-- Function-level definition of `consLaw7SolF`. -/
theorem consLaw7SolF_def (β n c : ℝ) :
    consLaw7SolF β n c = fun s ↦
      -(3 / ((n + 1) * s ^ 2)) * (β - (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ n + c / s ^ 2 := by
  rfl

/-- Pointwise evaluation of `consLaw7SolF`. -/
@[simp] theorem consLaw7SolF_apply (β n c : ℝ) (s : ℝ) :
    consLaw7SolF β n c s =
      -(3 / ((n + 1) * s ^ 2)) * (β - (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ n + c / s ^ 2 := by
  rfl

/-- Pointwise verification of the first-order scalar ODE for `consLaw7SolF`: for `0 < β`,
`n + 1 ≠ 0`, and `s ≠ 0`, `s F'(s) + 2 F(s) = 6 (β + (2n + 1) s²) (β + s²)^(n - 1)`. -/
theorem consLaw7SolF_ode {β n c s : ℝ} (hβ : 0 < β) (hn : n + 1 ≠ 0) (hs : s ≠ 0) :
    s * deriv (consLaw7SolF β n c) s + 2 * consLaw7SolF β n c s =
      6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1) := by
  let G : ℝ → ℝ := fun x ↦ (3 / (n + 1)) * law67Factor β n x - 3 * β ^ (n + 1) / (n + 1) + c
  have hG_hd : HasDerivAt G (6 * s * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1)) s := by
    have hd := (((hasDerivAt_law67Factor (n := n) (Or.inl hβ) s).const_mul
      (3 / (n + 1))).sub_const (3 * β ^ (n + 1) / (n + 1))).add_const c
    refine hd.congr_deriv ?_
    rw [stressPowDeriv_eq_factor hβ s]; field_simp [hn]; ring
  have hdiv_hd := hG_hd.div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs)
  have hev : consLaw7SolF β n c =ᶠ[nhds s] fun x ↦ G x / x ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hs] with x hx
    dsimp only [consLaw7SolF, G, law67Factor]
    field_simp [hx, hn]; ring
  have hF_hd := hdiv_hd.congr_of_eventuallyEq hev
  have hprod_hd := (hasDerivAt_pow 2 s).mul hF_hd
  have hev_prod : G =ᶠ[nhds s] fun x ↦ x ^ 2 * consLaw7SolF β n c x := by
    filter_upwards [hev, isOpen_ne.mem_nhds hs] with x hx hx_ne
    rw [hx, mul_div_cancel₀ _ (pow_ne_zero 2 hx_ne)]
  have heq := (hprod_hd.congr_of_eventuallyEq hev_prod).unique hG_hd
  rw [← hF_hd.deriv] at heq
  push_cast at heq
  have hmul : s * (s * deriv (consLaw7SolF β n c) s + 2 * consLaw7SolF β n c s) =
      s * (6 * (β + (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ (n - 1)) := by linarith
  exact mul_left_cancel₀ hs hmul

/-- Specialization of `consLaw7SolF` at `c = 3 β^(n + 1) / (n + 1)` eliminating the `c / σ²`
singularity at `σ = 0`. -/
theorem consLaw7SolF_c1_eq (β n s : ℝ) :
    consLaw7SolF β n (3 * β ^ (n + 1) / (n + 1)) s =
      (3 / ((n + 1) * s ^ 2)) * (β ^ (n + 1) - (β - (2 * n + 1) * s ^ 2) * (β + s ^ 2) ^ n) := by
  rw [consLaw7SolF_apply]
  by_cases hs : s = 0
  · simp [hs]
  · by_cases hn : n + 1 = 0
    · simp [hn]
    · field_simp [hs, hn]; ring

/-- Conserved density `T^y` of the rank-`(3n + 4)` conservation law (Conservation Law 7). -/
noncomputable def consLaw7Density (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (3 * u p / (n + 1)) * (β ^ (n + 1) - (β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n) *
      partialSnd σ p -
    δ ^ 2 * σ p * partialSnd u p ^ 3

/-- Function-level definition of `consLaw7Density`. -/
theorem consLaw7Density_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw7Density δ β n σ u = fun p ↦
      (3 * u p / (n + 1)) * (β ^ (n + 1) - (β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n) *
          partialSnd σ p -
        δ ^ 2 * σ p * partialSnd u p ^ 3 := by rfl

/-- Pointwise evaluation of `consLaw7Density`. -/
@[simp] theorem consLaw7Density_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw7Density δ β n σ u p =
      (3 * u p / (n + 1)) * (β ^ (n + 1) - (β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n) *
          partialSnd σ p -
        δ ^ 2 * σ p * partialSnd u p ^ 3 := by rfl

/-- Where `σ(p) ≠ 0`, `consLaw7Density` equals the density ansatz `σ² u F(σ) σ_t - δ² σ u_t³`
evaluated at `F = consLaw7SolF β n (3 β^(n + 1) / (n + 1))`. -/
theorem consLaw7Density_eq_solF (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hσ : σ p ≠ 0) :
    consLaw7Density δ β n σ u p =
      σ p ^ 2 * u p * consLaw7SolF β n (3 * β ^ (n + 1) / (n + 1)) (σ p) * partialSnd σ p -
        δ ^ 2 * σ p * partialSnd u p ^ 3 := by
  rw [consLaw7Density_apply, consLaw7SolF_c1_eq]
  by_cases hn : n + 1 = 0
  · simp [hn]
  · field_simp [hσ, hn]

/-- Where `σ(p) ≠ 0`, `consLaw7Density` coincides with `consLaw7DensityAnsatz` applied to
`consLaw7SolF β n (3 β^(n + 1) / (n + 1))`. -/
theorem consLaw7Density_eq_ansatz (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hσ : σ p ≠ 0) :
    consLaw7Density δ β n σ u p =
      consLaw7DensityAnsatz δ (consLaw7SolF β n (3 * β ^ (n + 1) / (n + 1))) σ u p := by
  rw [consLaw7DensityAnsatz_apply]
  exact consLaw7Density_eq_solF δ β n σ u p hσ

/-- Conserved flux `T^t` of the rank-`(3n + 4)` conservation law (Conservation Law 7). -/
noncomputable def consLaw7Flux (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / (4 * (n + 1) ^ 2 * (2 * n + 1) * δ)) *
      (3 * β ^ (2 * (n + 1)) +
        6 * (2 * n + 1) * β ^ (n + 1) * (β + σ p ^ 2) ^ (n + 1) -
        3 * ((4 * n + 3) * β - (2 * n + 1) ^ 2 * σ p ^ 2) * (β + σ p ^ 2) ^ (2 * n + 1)) +
    (3 * δ / (2 * (n + 1))) *
      (β ^ (n + 1) - (β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n) *
      (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
    (1 / 4) * δ ^ 3 * partialSnd u p ^ 4

/-- Function-level definition of `consLaw7Flux`. -/
theorem consLaw7Flux_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw7Flux δ β n σ u = fun p ↦
      -(1 / (4 * (n + 1) ^ 2 * (2 * n + 1) * δ)) *
          (3 * β ^ (2 * (n + 1)) +
            6 * (2 * n + 1) * β ^ (n + 1) * (β + σ p ^ 2) ^ (n + 1) -
            3 * ((4 * n + 3) * β - (2 * n + 1) ^ 2 * σ p ^ 2) * (β + σ p ^ 2) ^ (2 * n + 1)) +
        (3 * δ / (2 * (n + 1))) *
          (β ^ (n + 1) - (β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
        (1 / 4) * δ ^ 3 * partialSnd u p ^ 4 := by rfl

/-- Pointwise evaluation of `consLaw7Flux`. -/
@[simp] theorem consLaw7Flux_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw7Flux δ β n σ u p =
      -(1 / (4 * (n + 1) ^ 2 * (2 * n + 1) * δ)) *
          (3 * β ^ (2 * (n + 1)) +
            6 * (2 * n + 1) * β ^ (n + 1) * (β + σ p ^ 2) ^ (n + 1) -
            3 * ((4 * n + 3) * β - (2 * n + 1) ^ 2 * σ p ^ 2) * (β + σ p ^ 2) ^ (2 * n + 1)) +
        (3 * δ / (2 * (n + 1))) *
          (β ^ (n + 1) - (β - (2 * n + 1) * σ p ^ 2) * (β + σ p ^ 2) ^ n) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
        (1 / 4) * δ ^ 3 * partialSnd u p ^ 4 := by rfl

/-- Conservation Law 7 holds on all `C² × C³` solutions of the constitutive PDE system on any open
planar set `Ω` whenever `δ ≠ 0`, `n + 1 ≠ 0`, `2n + 1 ≠ 0`, and either `0 < β` or `n` is a natural
number. -/
theorem consLaw7_isConservationLawOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    (hδ : δ ≠ 0) (hn1 : n + 1 ≠ 0) (hn2 : 2 * n + 1 ≠ 0)
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) (hΩ : IsOpen Ω) :
    IsConservationLawOn 2 3 δ β n Ω (consLaw7Density δ β n) (consLaw7Flux δ β n) := by
  rw [isConservationLawOn_iff]
  intro σ u hsol hσ hu p hp
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨-, -, hσ1, hu2, heq⟩
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hσt1 : ContDiffOn ℝ 1 (partialSnd σ) Ω := hσ.partialSnd (n := 1) hΩ
  have hut2 : ContDiffOn ℝ 2 (partialSnd u) Ω := hu.partialSnd (n := 2) hΩ
  have hut1 : ContDiffOn ℝ 1 (partialSnd u) Ω := hut2.of_le (by norm_num)
  have hutt1 : ContDiffOn ℝ 1 (partialSnd (partialSnd u)) Ω := hut2.partialSnd (n := 1) hΩ
  let Q : ℝ × ℝ → ℝ := fun q ↦ law67Factor β n (σ q)
  have hQ_cd : ContDiffOn ℝ 1 Q Ω := (contDiff_law67Factor hβ).comp_contDiffOn hσ1
  have hQ_fst : partialFst Q p = 2 * (n + 1) * σ p * stressPowDeriv β n (σ p) * partialFst σ p := by
    have hd := hasDerivAt_law67Factor hβ (σ p)
    rw [← hd.deriv]
    exact partialFst_comp_scalar hd.differentiableAt (hσ1.differentiableAt_fst hΩ le_rfl hp)
  have hQ_snd : partialSnd Q p = 2 * (n + 1) * σ p * stressPowDeriv β n (σ p) * partialSnd σ p := by
    have hd := hasDerivAt_law67Factor hβ (σ p)
    rw [← hd.deriv]
    exact partialSnd_comp_scalar hd.differentiableAt (hσ1.differentiableAt_snd hΩ le_rfl hp)
  have hTy_eq : consLaw7Density δ β n σ u = fun q ↦
      (3 / (n + 1)) * ((u q * Q q) * partialSnd σ q) - δ ^ 2 * (σ q * partialSnd u q ^ 3) := by
    ext q; simp only [consLaw7Density_apply, Q, law67Factor]; ring
  have hTy : partialFst (consLaw7Density δ β n σ u) p =
      (3 / (n + 1)) * ((partialFst u p * Q p +
          u p * (2 * (n + 1) * σ p * stressPowDeriv β n (σ p) * partialFst σ p)) * partialSnd σ p +
        u p * Q p * partialFst (partialSnd σ) p) -
      δ ^ 2 * (partialFst σ p * partialSnd u p ^ 3 +
        3 * σ p * partialSnd u p ^ 2 * partialFst (partialSnd u) p) := by
    rw [hTy_eq,
      (contDiffOn_const.mul ((hu1.mul hQ_cd).mul hσt1)).partialFst_sub
        (contDiffOn_const.mul (hσ1.mul (hut1.pow 3))) hΩ hp,
      partialFst_const_mul_eq, (hu1.mul hQ_cd).partialFst_mul hσt1 hΩ hp,
      hu1.partialFst_mul hQ_cd hΩ hp, hQ_fst, partialFst_const_mul_eq,
      hσ1.partialFst_mul (hut1.pow 3) hΩ hp,
      partialFst_pow 3 (hut1.differentiableAt_fst hΩ le_rfl hp)]
    push_cast; ring
  let B : ℝ × ℝ → ℝ := fun q ↦ law7StressBracket β n (σ q)
  have hB_cd : ContDiffOn ℝ 1 B Ω := (contDiff_law7StressBracket hβ).comp_contDiffOn hσ1
  have hB_snd : partialSnd B p =
      12 * (n + 1) * (2 * n + 1) * stressPow β n (σ p) * Q p * partialSnd σ p := by
    have hd := hasDerivAt_law7StressBracket hβ (σ p)
    rw [← hd.deriv]
    simpa only [Q] using
      partialSnd_comp_scalar hd.differentiableAt (hσ1.differentiableAt_snd hΩ le_rfl hp)
  have hquad_cd : ContDiffOn ℝ 1
      (fun q ↦ partialSnd u q ^ 2 - 2 * (u q * partialSnd (partialSnd u) q)) Ω :=
    (hut1.pow 2).sub (contDiffOn_const.mul (hu1.mul hutt1))
  have hTt_eq : consLaw7Flux δ β n σ u = fun q ↦
      ((-(1 / (4 * (n + 1) ^ 2 * (2 * n + 1) * δ))) * B q +
        (3 * δ / (2 * (n + 1))) * (Q q *
          (partialSnd u q ^ 2 - 2 * (u q * partialSnd (partialSnd u) q)))) +
      ((1 / 4) * δ ^ 3) * partialSnd u q ^ 4 := by
    ext q; simp only [consLaw7Flux_apply, B, law7StressBracket, Q, law67Factor]; ring
  have hTt : partialSnd (consLaw7Flux δ β n σ u) p =
      (-(1 / (4 * (n + 1) ^ 2 * (2 * n + 1) * δ))) *
          (12 * (n + 1) * (2 * n + 1) * stressPow β n (σ p) * Q p * partialSnd σ p) +
        (3 * δ / (2 * (n + 1))) *
          (2 * (n + 1) * σ p * stressPowDeriv β n (σ p) * partialSnd σ p *
              (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) -
            2 * Q p * u p * partialSnd (partialSnd (partialSnd u)) p) +
        δ ^ 3 * partialSnd u p ^ 3 * partialSnd (partialSnd u) p := by
    rw [hTt_eq,
      ((contDiffOn_const.mul hB_cd).add (contDiffOn_const.mul (hQ_cd.mul hquad_cd))).partialSnd_add
        (contDiffOn_const.mul (hut1.pow 4)) hΩ hp,
      (contDiffOn_const.mul hB_cd).partialSnd_add
        (contDiffOn_const.mul (hQ_cd.mul hquad_cd)) hΩ hp,
      partialSnd_const_mul_eq, hB_snd, partialSnd_const_mul_eq,
      hQ_cd.partialSnd_mul hquad_cd hΩ hp, hQ_snd,
      (hut1.pow 2).partialSnd_sub (contDiffOn_const.mul (hu1.mul hutt1)) hΩ hp,
      partialSnd_pow 2 (hut1.differentiableAt_snd hΩ le_rfl hp),
      partialSnd_const_mul_eq, hu1.partialSnd_mul hutt1 hΩ hp,
      partialSnd_const_mul_eq, partialSnd_pow 4 (hut1.differentiableAt_snd hΩ le_rfl hp)]
    push_cast; ring
  have hσ_ty : partialFst (partialSnd σ) p = δ * partialSnd (partialSnd (partialSnd u)) p := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hσ hp,
      partialSnd_congrOn hΩ hp (fun q hq ↦ (heq q hq).1), partialSnd_const_mul_eq]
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
  have he2p : partialFst u p = (1 / δ) * stressPow β n (σ p) := by
    dsimp only [stressPow]; rw [(heq p hp).2]; ring
  have hn2' : 1 + n * 2 ≠ 0 := by intro h; exact hn2 (by linarith)
  have hinv : (1 + n * 2) * (1 + n * 2)⁻¹ = 1 := mul_inv_cancel₀ hn2'
  rw [hTy, hTt, hσ_ty, hu_ty, (heq p hp).1, he2p]
  field_simp [hδ, hn1, hn2]
  linear_combination -12 * stressPow β n (σ p) * Q p * partialSnd σ p * hinv

/-- Conservation Law 7 is uniform in rank with density rank `3n + 4`, flux rank `4n + 4`, and
total conservation-law rank `4n + 5` under the minimal weights `(1, n)`. -/
theorem consLaw7_rankUniform (n : ℝ) :
    IsConservationLawRankUniform n (n + 1) 1 1 n 2 (3 * n + 4) (4 * n + 4) (4 * n + 5) := by
  rw [rank_flux_conslaw_minimal_iff]; exact ⟨by ring, by ring, by ring⟩

/-- Closed-form polynomial reduction of `consLaw7Density` at `n = 1`. -/
theorem consLaw7Density_n1_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw7Density δ β 1 σ u p =
      σ p ^ 2 * u p * (3 * β + (9 / 2) * σ p ^ 2) * partialSnd σ p -
        δ ^ 2 * σ p * partialSnd u p ^ 3 := by
  rw [consLaw7Density_apply, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num]
  simp only [Real.rpow_natCast, Real.rpow_one]; push_cast; ring

/-- Closed-form polynomial reduction of `consLaw7Flux` at `n = 1`. -/
theorem consLaw7Flux_n1_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw7Flux δ β 1 σ u p =
      -(1 / δ) * σ p ^ 4 * ((3 / 4) * β ^ 2 + (5 / 4) * β * σ p ^ 2 + (9 / 16) * σ p ^ 4) +
        δ * σ p ^ 2 * ((3 / 2) * β + (9 / 4) * σ p ^ 2) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
        (1 / 4) * δ ^ 3 * partialSnd u p ^ 4 := by
  rw [consLaw7Flux_apply, show (2 : ℝ) * (1 + 1) = (4 : ℕ) by norm_num,
    show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, show (2 : ℝ) * 1 + 1 = (3 : ℕ) by norm_num]
  simp only [Real.rpow_natCast, Real.rpow_one]
  by_cases hδ : δ = 0
  · simp [hδ]
  · field_simp [hδ]; push_cast; ring

/-- Closed-form polynomial reduction of `consLaw7Density` at `n = 2`. -/
theorem consLaw7Density_n2_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw7Density δ β 2 σ u p =
      σ p ^ 2 * u p * (3 * β ^ 2 + 9 * β * σ p ^ 2 + 5 * σ p ^ 4) * partialSnd σ p -
        δ ^ 2 * σ p * partialSnd u p ^ 3 := by
  rw [consLaw7Density_apply, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num,
    show (2 : ℝ) = (2 : ℕ) by norm_num]
  simp only [Real.rpow_natCast]; push_cast; ring

/-- Closed-form polynomial reduction of `consLaw7Flux` at `n = 2`. -/
theorem consLaw7Flux_n2_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw7Flux δ β 2 σ u p =
      -(1 / δ) * σ p ^ 4 * ((3 / 4) * β ^ 4 + (5 / 2) * β ^ 3 * σ p ^ 2 +
          (13 / 4) * β ^ 2 * σ p ^ 4 + (19 / 10) * β * σ p ^ 6 + (5 / 12) * σ p ^ 8) +
        δ * σ p ^ 2 * ((3 / 2) * β ^ 2 + (9 / 2) * β * σ p ^ 2 + (5 / 2) * σ p ^ 4) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
        (1 / 4) * δ ^ 3 * partialSnd u p ^ 4 := by
  rw [consLaw7Flux_apply, show (2 : ℝ) * (2 + 1) = (6 : ℕ) by norm_num,
    show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, show (2 : ℝ) * 2 + 1 = (5 : ℕ) by norm_num,
    show (2 : ℝ) = (2 : ℕ) by norm_num]
  simp only [Real.rpow_natCast]
  by_cases hδ : δ = 0
  · simp [hδ]
  · field_simp [hδ]; push_cast; ring

/-- Closed-form polynomial reduction of `consLaw7Density` at `n = 3`. -/
theorem consLaw7Density_n3_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw7Density δ β 3 σ u p =
      σ p ^ 2 * u p * (3 * β ^ 3 + (27 / 2) * β ^ 2 * σ p ^ 2 + 15 * β * σ p ^ 4 +
          (21 / 4) * σ p ^ 6) * partialSnd σ p -
        δ ^ 2 * σ p * partialSnd u p ^ 3 := by
  rw [consLaw7Density_apply, show (3 : ℝ) + 1 = (4 : ℕ) by norm_num,
    show (3 : ℝ) = (3 : ℕ) by norm_num]
  simp only [Real.rpow_natCast]; push_cast; ring

/-- Closed-form polynomial reduction of `consLaw7Flux` at `n = 3` (with `(21 / 8) σ⁶` and
`(1 / 4) δ³ u_t⁴`). -/
theorem consLaw7Flux_n3_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw7Flux δ β 3 σ u p =
      -(1 / δ) * σ p ^ 4 * ((3 / 4) * β ^ 6 + (15 / 4) * β ^ 5 * σ p ^ 2 +
          (129 / 16) * β ^ 4 * σ p ^ 4 + (75 / 8) * β ^ 3 * σ p ^ 6 +
          (99 / 16) * β ^ 2 * σ p ^ 8 + (123 / 56) * β * σ p ^ 10 + (21 / 64) * σ p ^ 12) +
        δ * σ p ^ 2 * ((3 / 2) * β ^ 3 + (27 / 4) * β ^ 2 * σ p ^ 2 +
          (15 / 2) * β * σ p ^ 4 + (21 / 8) * σ p ^ 6) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
        (1 / 4) * δ ^ 3 * partialSnd u p ^ 4 := by
  rw [consLaw7Flux_apply, show (2 : ℝ) * (3 + 1) = (8 : ℕ) by norm_num,
    show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, show (2 : ℝ) * 3 + 1 = (7 : ℕ) by norm_num,
    show (3 : ℝ) = (3 : ℕ) by norm_num]
  simp only [Real.rpow_natCast]
  by_cases hδ : δ = 0
  · simp [hδ]
  · field_simp [hδ]; push_cast; ring

/-- Non-degenerate witness evaluating Conservation Law 7 on `linearStressSol`: for `δ ≠ 0`,
`0 < β`, `n + 1 ≠ 0`, `2n + 1 ≠ 0`, and `C₇ ≠ 0`, `consLaw7Density` evaluates to `-δ² C₇ ≠ 0` at
`(0, 1)` and `D_y T^y + D_t T^t = 0` holds globally on `ℝ × ℝ`. -/
theorem consLaw7_linearStress_witness {δ β n C₇ C₈ : ℝ} (hδ : δ ≠ 0) (hβ : 0 < β)
    (hn1 : n + 1 ≠ 0) (hn2 : 2 * n + 1 ≠ 0) (hC₇ : C₇ ≠ 0) :
    let σ : ℝ × ℝ → ℝ := fun q ↦ δ * q.1 + C₇
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 2 / 2 +
      (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈
    consLaw7Density δ β n σ u (0, 1) = -δ ^ 2 * C₇ ∧
      consLaw7Density δ β n σ u (0, 1) ≠ 0 ∧
      ∀ p : ℝ × ℝ,
        partialFst (consLaw7Density δ β n σ u) p + partialSnd (consLaw7Flux δ β n σ u) p = 0 := by
  dsimp only
  let σ : ℝ × ℝ → ℝ := fun q ↦ δ * q.1 + C₇
  let u : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 2 / 2 +
    (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈
  have hsol : IsConstitutiveSolOn δ β n univ σ u := linearStressSol_isConstitutiveSolOn hδ hβ hn1
  have hσ_cd : ContDiff ℝ 2 σ := (contDiff_const.mul contDiff_fst).add contDiff_const
  have hu_cd : ContDiff ℝ 3 u := by
    refine (((contDiff_snd.pow 2).div_const 2).add (contDiff_const.mul ?_)).add contDiff_const
    refine ContDiff.rpow_const_of_ne
      (contDiff_const.add (((contDiff_const.mul contDiff_fst).add contDiff_const).pow 2))
      fun _ ↦ by positivity
  have hσ_t : partialSnd σ (0, 1) = 0 := partialSnd_comp_fst (fun x ↦ δ * x + C₇) (0, 1)
  have hu_t : partialSnd u (0, 1) = 1 := by
    rw [partialSnd_def]; dsimp only [u]
    have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) 1 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
    exact ((ht.add_const _).add_const C₈).deriv
  have hval : consLaw7Density δ β n σ u (0, 1) = -δ ^ 2 * C₇ := by
    rw [consLaw7Density_apply, hσ_t, hu_t]; dsimp only [σ]; ring
  refine ⟨hval, ?_, fun p ↦ ?_⟩
  · rw [hval, neg_mul]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hδ) hC₇)
  · exact (isConservationLawOn_iff.mp
      (consLaw7_isConservationLawOn hδ hn1 hn2 (Or.inl hβ) isOpen_univ))
      σ u hsol hσ_cd.contDiffOn hu_cd.contDiffOn p trivial

end Papers.arxiv_2409_15593
