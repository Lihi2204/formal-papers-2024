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
public import Papers.arxiv_2409_15593.ConservationLaw7

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Scaling-Homotopy Flux Derivation for Conservation Law 7

Formalization of the one-dimensional `t`-jet scaling-homotopy integral `-ℋ_{u(t)}(P) = T^t`
reconstructing the conserved flux `consLaw7Flux δ β n` from the on-shell spatial divergence
`P = D_y (consLaw7Density δ β n)` for **arbitrary real exponents `n`** (`δ ≠ 0`, `n + 1 ≠ 0`,
`2n + 1 ≠ 0`, and `0 < β` or natural `n`), together with its explicit polynomial specialization
at `n = 1`, proved under standard Lean axioms.

## Main declarations

- `consLaw7OnShellP`, `partialFst_consLaw7Density_eq_onShellP`:
  general-`n` on-shell 1D `t`-jet expression `P = D_y T^y` of `consLaw7Density δ β n`.
- `consLaw7HomotopyIntegrand`, `homotopyIntegrands_consLaw7OnShellP_eq`,
  `neg_homotopyOp_consLaw7OnShellP_eq_consLaw7Flux`:
  evaluation of `homotopyIntegrandSigma 1 + homotopyIntegrandU 3` and fundamental-theorem-of-
  calculus proof that
  `-homotopyOp 1 3 (consLaw7OnShellP δ β n) (tjet3Of σ u p) = consLaw7Flux δ β n σ u p`
  for arbitrary `n`.
- `consLaw7OnShellPn1`, `consLaw7OnShellP_n1_eq`, `partialFst_consLaw7Density_n1_eq_onShellPn1`,
  `partialSnd_consLaw7Flux_n1_eq_neg_onShellPn1`, `consLaw7HomotopyIntegrandn1`,
  `homotopyIntegrands_consLaw7OnShellPn1_eq`, `neg_homotopyIntegral_consLaw7OnShellPn1_eq_flux`,
  `neg_homotopyOp_consLaw7OnShellPn1_eq_consLaw7Flux`:
  explicit polynomial `n = 1` specialization of the on-shell divergence and homotopy integral.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v3`), Section 6.5 (`\label{compute-newconslaw}`, lines 2150--2183):
`\label{Tyn-rank3nplus4-final}`, `\label{Ttn-rank3nplus4-final}` (homotopy step at line 2157),
and `\label{Ttn1r8-newest}`.

## Formalization Notes

Documented with counterexamples in `README.md#formalization-notes` and `Errata.lean`:
- Applying `-ℋ_{u(t)}` to `P = D_y T^y` yields quartic velocity term `+(1 / 4) δ³ u_t⁴` in
  `\label{Ttn-rank3nplus4-final}` and `\label{Ttn1r8-newest}` (printed `u_x⁴`).
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff Interval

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

private lemma law7StressBracket_zero {β n : ℝ} (hβ : 0 < β ∨ ∃ j : ℕ, n = j) :
    law7StressBracket β n 0 = 0 := by
  dsimp only [law7StressBracket]
  rw [sq (0 : ℝ), mul_zero, add_zero, mul_zero, sub_zero]
  rcases hβ with hβ_pos | ⟨j, rfl⟩
  · have h1 : β ^ (n + 1) * β ^ (n + 1) = β ^ (2 * (n + 1)) := by
      rw [← Real.rpow_add hβ_pos, ← two_mul]
    have h2 : 3 * ((4 * n + 3) * β) * β ^ (2 * n + 1) =
        3 * (4 * n + 3) * β ^ (2 * (n + 1)) := by
      have hb : β * β ^ (2 * n + 1) = β ^ (2 * (n + 1)) := by
        rw [mul_comm, ← Real.rpow_add_one hβ_pos.ne' (2 * n + 1)]
        congr 1; ring
      linear_combination 3 * (4 * n + 3) * hb
    rw [mul_assoc (6 * (2 * n + 1)), h1, h2]; ring
  · rw [show (2 : ℝ) * ((j : ℝ) + 1) = ((2 * j + 2 : ℕ) : ℝ) by push_cast; ring,
      show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      show 2 * (j : ℝ) + 1 = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    have h1 : β ^ (j + 1) * β ^ (j + 1) = β ^ (2 * j + 2) := by
      rw [← pow_add]; congr 1; omega
    have h2 : β * β ^ (2 * j + 1) = β ^ (2 * j + 2) := by rw [← pow_succ']
    push_cast
    linear_combination 6 * (2 * (j : ℝ) + 1) * h1 - 3 * (4 * (j : ℝ) + 3) * h2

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

private lemma jetDt_neg_fn (Φ : TJet3 → ℝ) (j : TJet3) :
    jetDt (fun m ↦ -Φ m) j = -jetDt Φ j := by
  have hneg : ∀ (g : ℝ → ℝ) x, deriv (fun t ↦ -g t) x = -deriv g x := fun _ _ ↦ deriv.neg
  simp only [jetDt_eq, jetPartialSigma_def, jetPartialU_def, hneg]; ring

private noncomputable def law7TemplateP (δ : ℝ) (R G G₁ H : ℝ → ℝ) (j : TJet3) : ℝ :=
  R j.σ * j.σ₁ + δ * j.u * G₁ j.σ * j.σ₁ * j.u₂ + δ * j.u * G j.σ * j.u₃ -
    δ ^ 3 * j.u₁ ^ 3 * j.u₂ - 3 * δ * H j.σ * j.σ₁ * j.u₁ ^ 2

private lemma homotopyIntegrands_law7TemplateP {δ : ℝ} {R G G₁ H : ℝ → ℝ} {j : TJet3}
    (hG : ∀ x : ℝ, HasDerivAt G (G₁ x) x) (hG₁ : ∀ x : ℝ, DifferentiableAt ℝ G₁ x) :
    homotopyIntegrandSigma 1 (law7TemplateP δ R G G₁ H) j +
      homotopyIntegrandU 3 (law7TemplateP δ R G G₁ H) j =
      j.σ * R j.σ + δ * (j.σ * G₁ j.σ + 2 * G j.σ) * j.u * j.u₂ -
        δ * (3 * j.σ * H j.σ + G j.σ) * j.u₁ ^ 2 +
        δ * j.u * (G₁ j.σ - 6 * H j.σ) * j.u₁ * j.σ₁ -
        δ ^ 3 * j.u₁ ^ 4 := by
  let P := law7TemplateP δ R G G₁ H
  have hpS1 : jetPartialSigma 1 P j =
      R j.σ + δ * j.u * G₁ j.σ * j.u₂ - 3 * δ * H j.σ * j.u₁ ^ 2 := by
    rw [jetPartialSigma_def, sigmaAt_one]; simp only [withSigmaAt_one, P, law7TemplateP]
    exact (deriv_eq_of_poly4 _ (δ * j.u * G j.σ * j.u₃ - δ ^ 3 * j.u₁ ^ 3 * j.u₂)
      (R j.σ + δ * j.u * G₁ j.σ * j.u₂ - 3 * δ * H j.σ * j.u₁ ^ 2) 0 0 0 j.σ₁
      fun _ ↦ by ring).trans (by ring)
  have hpU1 : jetPartialU 1 P j =
      -6 * δ * H j.σ * j.σ₁ * j.u₁ - 3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂ := by
    rw [jetPartialU_def, uAt_one]; simp only [withUAt_one, P, law7TemplateP]
    exact (deriv_eq_of_poly4 _
      (R j.σ * j.σ₁ + δ * j.u * G₁ j.σ * j.σ₁ * j.u₂ + δ * j.u * G j.σ * j.u₃)
      0 (-3 * δ * H j.σ * j.σ₁) (-δ ^ 3 * j.u₂) 0 j.u₁ fun _ ↦ by ring).trans (by ring)
  have hpU2 : jetPartialU 2 P = fun m ↦ δ * m.u * G₁ m.σ * m.σ₁ - δ ^ 3 * m.u₁ ^ 3 := by
    ext m; rw [jetPartialU_def, uAt_two]; simp only [withUAt_two, P, law7TemplateP]
    exact (deriv_eq_of_poly4 _
      (R m.σ * m.σ₁ + δ * m.u * G m.σ * m.u₃ - 3 * δ * H m.σ * m.σ₁ * m.u₁ ^ 2)
      (δ * m.u * G₁ m.σ * m.σ₁ - δ ^ 3 * m.u₁ ^ 3) 0 0 0 m.u₂ fun _ ↦ by ring).trans (by ring)
  have hpU3 : jetPartialU 3 P = fun m ↦ δ * m.u * G m.σ := by
    ext m; rw [jetPartialU_def, uAt_three]; simp only [withUAt_three, P, law7TemplateP]
    exact (deriv_eq_of_poly4 _
      (R m.σ * m.σ₁ + δ * m.u * G₁ m.σ * m.σ₁ * m.u₂ - δ ^ 3 * m.u₁ ^ 3 * m.u₂ -
        3 * δ * H m.σ * m.σ₁ * m.u₁ ^ 2)
      (δ * m.u * G m.σ) 0 0 0 m.u₃ fun _ ↦ by ring).trans (by ring)
  have hdtU2 : jetDt (jetPartialU 2 P) j =
      δ * j.u * deriv G₁ j.σ * j.σ₁ ^ 2 + δ * G₁ j.σ * j.σ₁ * j.u₁ +
        δ * j.u * G₁ j.σ * j.σ₂ - 3 * δ ^ 3 * j.u₁ ^ 2 * j.u₂ := by
    rw [hpU2, jetDt_eq]
    simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
      uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
      withUAt_zero, withUAt_one, withUAt_two]
    have hdσ : deriv (fun x ↦ δ * j.u * G₁ x * j.σ₁ - δ ^ 3 * j.u₁ ^ 3) j.σ =
        δ * j.u * deriv G₁ j.σ * j.σ₁ :=
      (((((hG₁ j.σ).hasDerivAt.const_mul (δ * j.u)).mul_const j.σ₁).sub
        (hasDerivAt_const j.σ (δ ^ 3 * j.u₁ ^ 3))).congr_deriv (by ring)).deriv
    rw [hdσ,
      deriv_eq_of_poly4 _ (-δ ^ 3 * j.u₁ ^ 3) (δ * G₁ j.σ * j.σ₁) 0 0 0 j.u (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (-δ ^ 3 * j.u₁ ^ 3) (δ * j.u * G₁ j.σ) 0 0 0 j.σ₁ (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * G₁ j.σ * j.σ₁) 0 0 (-δ ^ 3) 0 j.u₁ (fun _ ↦ by ring),
      deriv_const, deriv_const]
    ring
  have hdtU3_fn : jetDt (jetPartialU 3 P) =
      fun m ↦ δ * m.u * G₁ m.σ * m.σ₁ + δ * G m.σ * m.u₁ := by
    ext m; rw [hpU3, jetDt_eq]
    simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
      uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
      withUAt_zero, withUAt_one, withUAt_two]
    have hdσ : deriv (fun x ↦ δ * m.u * G x) m.σ = δ * m.u * G₁ m.σ :=
      ((hG m.σ).const_mul (δ * m.u)).deriv
    rw [hdσ, deriv_eq_of_poly4 _ 0 (δ * G m.σ) 0 0 0 m.u (fun _ ↦ by ring),
      deriv_const, deriv_const, deriv_const, deriv_const]
    ring
  have hdt2U3 : jetDt (fun m ↦ -jetDt (jetPartialU 3 P) m) j =
      -(δ * j.u * deriv G₁ j.σ * j.σ₁ ^ 2 + 2 * δ * G₁ j.σ * j.σ₁ * j.u₁ +
        δ * j.u * G₁ j.σ * j.σ₂ + δ * G j.σ * j.u₂) := by
    rw [jetDt_neg_fn, hdtU3_fn, jetDt_eq]
    simp only [jetPartialSigma_def, jetPartialU_def, sigmaAt_zero, sigmaAt_one, sigmaAt_two,
      uAt_zero, uAt_one, uAt_two, withSigmaAt_zero, withSigmaAt_one, withSigmaAt_two,
      withUAt_zero, withUAt_one, withUAt_two]
    have hdσ : deriv (fun x ↦ δ * j.u * G₁ x * j.σ₁ + δ * G x * j.u₁) j.σ =
        δ * j.u * deriv G₁ j.σ * j.σ₁ + δ * G₁ j.σ * j.u₁ :=
      (((((hG₁ j.σ).hasDerivAt.const_mul (δ * j.u)).mul_const j.σ₁).add
        (((hG j.σ).const_mul δ).mul_const j.u₁)).congr_deriv (by ring)).deriv
    rw [hdσ,
      deriv_eq_of_poly4 _ (δ * G j.σ * j.u₁) (δ * G₁ j.σ * j.σ₁) 0 0 0 j.u (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * G j.σ * j.u₁) (δ * j.u * G₁ j.σ) 0 0 0 j.σ₁ (fun _ ↦ by ring),
      deriv_eq_of_poly4 _ (δ * j.u * G₁ j.σ * j.σ₁) (δ * G j.σ) 0 0 0 j.u₁ (fun _ ↦ by ring),
      deriv_const, deriv_const]
    ring
  change homotopyIntegrandSigma 1 P j + homotopyIntegrandU 3 P j = _
  rw [homotopyIntegrandSigma_one_eq, homotopyIntegrandU_three_eq,
    hpS1, hpU1, congrFun hpU2 j, congrFun hpU3 j, hdtU2, hdt2U3, congrFun hdtU3_fn j]
  ring

/-! ### 2. General-`n` Homotopy-Operator Flux Derivation -/

/-- General-`n` on-shell 1D `t`-jet expression `P = D_y T^y` of `consLaw7Density δ β n`. -/
noncomputable def consLaw7OnShellP (δ β n : ℝ) (j : TJet3) : ℝ :=
  (3 / ((n + 1) * δ)) * j.σ * (β + j.σ ^ 2) ^ n *
      (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n) * j.σ₁ +
    6 * δ * j.u * j.σ *
      ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) * j.σ₁ * j.u₂ +
    (3 * δ / (n + 1)) * j.u *
      (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n) * j.u₃ -
    δ ^ 3 * j.u₁ ^ 3 * j.u₂ -
    3 * δ * j.σ *
      ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) * j.σ₁ * j.u₁ ^ 2

/-- Function-level definition of `consLaw7OnShellP`. -/
theorem consLaw7OnShellP_def (δ β n : ℝ) :
    consLaw7OnShellP δ β n = fun j ↦
      (3 / ((n + 1) * δ)) * j.σ * (β + j.σ ^ 2) ^ n *
          (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n) * j.σ₁ +
        6 * δ * j.u * j.σ *
          ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) * j.σ₁ * j.u₂ +
        (3 * δ / (n + 1)) * j.u *
          (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n) * j.u₃ -
        δ ^ 3 * j.u₁ ^ 3 * j.u₂ -
        3 * δ * j.σ *
          ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) * j.σ₁ * j.u₁ ^ 2 := by
  rfl

/-- Pointwise evaluation of `consLaw7OnShellP`. -/
@[simp] theorem consLaw7OnShellP_apply (δ β n : ℝ) (j : TJet3) :
    consLaw7OnShellP δ β n j =
      (3 / ((n + 1) * δ)) * j.σ * (β + j.σ ^ 2) ^ n *
          (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n) * j.σ₁ +
        6 * δ * j.u * j.σ *
          ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) * j.σ₁ * j.u₂ +
        (3 * δ / (n + 1)) * j.u *
          (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n) * j.u₃ -
        δ ^ 3 * j.u₁ ^ 3 * j.u₂ -
        3 * δ * j.σ *
          ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) * j.σ₁ * j.u₁ ^ 2 := by
  rfl

/-- On `C² × C³` solutions (`n + 1 ≠ 0`, `0 < β` or natural `n`),
`D_y (consLaw7Density δ β n σ u)` evaluates to `consLaw7OnShellP δ β n (tjet3Of σ u p)`. -/
theorem partialFst_consLaw7Density_eq_onShellP {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} (hsol : IsConstitutiveSolOn δ β n Ω σ u) (hn1 : n + 1 ≠ 0)
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 3 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (consLaw7Density δ β n σ u) p =
      consLaw7OnShellP δ β n (tjet3Of σ u p) := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ1, hu2, heq⟩
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hσt1 : ContDiffOn ℝ 1 (partialSnd σ) Ω := hσ.partialSnd (n := 1) hΩ
  have hut1 : ContDiffOn ℝ 1 (partialSnd u) Ω := (hu.partialSnd (n := 2) hΩ).of_le (by norm_num)
  let Q : ℝ × ℝ → ℝ := fun q ↦ law67Factor β n (σ q)
  have hQ_cd : ContDiffOn ℝ 1 Q Ω := (contDiff_law67Factor hβ).comp_contDiffOn hσ1
  have hQ_fst : partialFst Q p = 2 * (n + 1) * σ p * stressPowDeriv β n (σ p) * partialFst σ p := by
    have hd := hasDerivAt_law67Factor hβ (σ p)
    rw [← hd.deriv]
    exact partialFst_comp_scalar hd.differentiableAt (hσ1.differentiableAt_fst hΩ le_rfl hp)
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
  simp only [consLaw7OnShellP_apply, tjet3Of_σ, tjet3Of_u, tjet3Of_σ₁, tjet3Of_u₁,
    tjet3Of_u₂, tjet3Of_u₃, Q, law67Factor, stressPowDeriv]
  field_simp [hδ, hn1]; ring

/-- Combined 1D `t`-jet homotopy integrand `(I_{σ(t)} P + I_{u(t)} P)(j)` for
`P = consLaw7OnShellP δ β n` (`K_σ = 1`, `K_u = 3`) and arbitrary `n`. -/
noncomputable def consLaw7HomotopyIntegrand (δ β n : ℝ) (j : TJet3) : ℝ :=
  (3 / ((n + 1) * δ)) * j.σ ^ 2 * (β + j.σ ^ 2) ^ n *
      (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n) -
    δ * (3 * j.σ ^ 2 *
          ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) +
        (3 / (n + 1)) *
          (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n)) *
      (j.u₁ ^ 2 - 2 * j.u * j.u₂) -
    δ ^ 3 * j.u₁ ^ 4

/-- Function-level definition of `consLaw7HomotopyIntegrand`. -/
theorem consLaw7HomotopyIntegrand_def (δ β n : ℝ) :
    consLaw7HomotopyIntegrand δ β n = fun j ↦
      (3 / ((n + 1) * δ)) * j.σ ^ 2 * (β + j.σ ^ 2) ^ n *
          (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n) -
        δ * (3 * j.σ ^ 2 *
              ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) +
            (3 / (n + 1)) *
              (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n)) *
          (j.u₁ ^ 2 - 2 * j.u * j.u₂) -
        δ ^ 3 * j.u₁ ^ 4 := by rfl

/-- Pointwise evaluation of `consLaw7HomotopyIntegrand`. -/
@[simp] theorem consLaw7HomotopyIntegrand_apply (δ β n : ℝ) (j : TJet3) :
    consLaw7HomotopyIntegrand δ β n j =
      (3 / ((n + 1) * δ)) * j.σ ^ 2 * (β + j.σ ^ 2) ^ n *
          (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n) -
        δ * (3 * j.σ ^ 2 *
              ((β + j.σ ^ 2) ^ n + 2 * n * j.σ ^ 2 * (β + j.σ ^ 2) ^ (n - 1)) +
            (3 / (n + 1)) *
              (β ^ (n + 1) - (β - (2 * n + 1) * j.σ ^ 2) * (β + j.σ ^ 2) ^ n)) *
          (j.u₁ ^ 2 - 2 * j.u * j.u₂) -
        δ ^ 3 * j.u₁ ^ 4 := by rfl

/-- For `n + 1 ≠ 0` and either `0 < β` or natural `n`, the combined 1D `t`-jet homotopy integrand
`homotopyIntegrandSigma 1 + homotopyIntegrandU 3` on `consLaw7OnShellP δ β n` equals
`consLaw7HomotopyIntegrand δ β n`. -/
theorem homotopyIntegrands_consLaw7OnShellP_eq {β n : ℝ} (δ : ℝ) (hn1 : n + 1 ≠ 0)
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) (j : TJet3) :
    homotopyIntegrandSigma 1 (consLaw7OnShellP δ β n) j +
      homotopyIntegrandU 3 (consLaw7OnShellP δ β n) j =
      consLaw7HomotopyIntegrand δ β n j := by
  let R : ℝ → ℝ := fun s ↦ (3 / ((n + 1) * δ)) * stressPow β n s * law67Factor β n s
  let G : ℝ → ℝ := fun s ↦ (3 / (n + 1)) * law67Factor β n s
  let G₁ : ℝ → ℝ := fun s ↦ 6 * s * stressPowDeriv β n s
  let H : ℝ → ℝ := fun s ↦ s * stressPowDeriv β n s
  have hG : ∀ x : ℝ, HasDerivAt G (G₁ x) x := fun x ↦ by
    refine ((hasDerivAt_law67Factor hβ x).const_mul (3 / (n + 1))).congr_deriv ?_
    dsimp only [G₁]; field_simp [hn1]; ring
  have hG₁ : ∀ x : ℝ, DifferentiableAt ℝ G₁ x := fun x ↦
    ((contDiff_const.mul contDiff_id).mul
      (contDiff_stressPowDeriv hβ 1)).differentiable one_ne_zero x
  have hP_eq : consLaw7OnShellP δ β n = law7TemplateP δ R G G₁ H := by
    ext m
    simp only [consLaw7OnShellP_apply, law7TemplateP, R, G, G₁, H, stressPow, law67Factor,
      stressPowDeriv]
    ring
  rw [hP_eq, homotopyIntegrands_law7TemplateP hG hG₁, consLaw7HomotopyIntegrand_apply]
  dsimp only [R, G, G₁, H, stressPow, law67Factor, stressPowDeriv]; ring

/-- Applying the 1D scaling-homotopy operator `-homotopyOp 1 3` (`-ℋ_{u(t)}`) to the general-`n`
on-shell divergence `consLaw7OnShellP δ β n` on `tjet3Of σ u p` recovers `consLaw7Flux δ β n σ u p`
for arbitrary `n` (`δ ≠ 0`, `n + 1 ≠ 0`, `2n + 1 ≠ 0`, and `0 < β` or natural `n`). -/
theorem neg_homotopyOp_consLaw7OnShellP_eq_consLaw7Flux {δ β n : ℝ}
    (hδ : δ ≠ 0) (hn1 : n + 1 ≠ 0) (hn2 : 2 * n + 1 ≠ 0)
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    -homotopyOp 1 3 (consLaw7OnShellP δ β n) (tjet3Of σ u p) =
      consLaw7Flux δ β n σ u p := by
  let j := tjet3Of σ u p
  let K : ℝ → ℝ := fun s ↦
    (1 / (4 * (n + 1) ^ 2 * (2 * n + 1) * δ)) * law7StressBracket β n s
  let M : ℝ → ℝ := fun s ↦ (3 * δ / (2 * (n + 1))) * law67Factor β n s
  let C : ℝ := j.u₁ ^ 2 - 2 * j.u * j.u₂
  let antideriv : ℝ → ℝ := fun lam ↦
    K (lam * j.σ) - lam ^ 2 * M (lam * j.σ) * C - (1 / 4) * δ ^ 3 * lam ^ 4 * j.u₁ ^ 4
  let derivFn : ℝ → ℝ := fun lam ↦
    (3 / ((n + 1) * δ)) * j.σ * stressPow β n (lam * j.σ) * law67Factor β n (lam * j.σ) -
      lam * (2 * M (lam * j.σ) +
        lam * j.σ * (3 * δ * (lam * j.σ) * stressPowDeriv β n (lam * j.σ))) * C -
      δ ^ 3 * lam ^ 3 * j.u₁ ^ 4
  have hK_hd : ∀ lam : ℝ, HasDerivAt (fun t ↦ K (t * j.σ))
      ((3 / ((n + 1) * δ)) * j.σ * stressPow β n (lam * j.σ) *
        law67Factor β n (lam * j.σ)) lam := fun lam ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * j.σ) j.σ lam := by
      simpa using (hasDerivAt_id lam).mul_const j.σ
    have hd := ((hasDerivAt_law7StressBracket hβ (lam * j.σ)).const_mul
      (1 / (4 * (n + 1) ^ 2 * (2 * n + 1) * δ))).comp lam hlin
    refine hd.congr_deriv ?_
    have hn2' : n * 2 + 1 ≠ 0 := fun h ↦ hn2 (by linarith)
    field_simp; ring
  have hM_hd : ∀ lam : ℝ, HasDerivAt (fun t ↦ t ^ 2 * M (t * j.σ) * C)
      (lam * (2 * M (lam * j.σ) +
        lam * j.σ * (3 * δ * (lam * j.σ) * stressPowDeriv β n (lam * j.σ))) * C) lam :=
    fun lam ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * j.σ) j.σ lam := by
        simpa using (hasDerivAt_id lam).mul_const j.σ
      have hdM : HasDerivAt (fun t ↦ M (t * j.σ))
          (3 * δ * (lam * j.σ) * stressPowDeriv β n (lam * j.σ) * j.σ) lam := by
        refine (((hasDerivAt_law67Factor hβ (lam * j.σ)).const_mul
          (3 * δ / (2 * (n + 1)))).comp lam hlin).congr_deriv ?_
        field_simp
      exact (((hasDerivAt_pow 2 lam).mul hdM).mul_const C).congr_deriv (by push_cast; ring)
  have hQ_hd : ∀ lam : ℝ, HasDerivAt (fun t ↦ (1 / 4) * δ ^ 3 * t ^ 4 * j.u₁ ^ 4)
      (δ ^ 3 * lam ^ 3 * j.u₁ ^ 4) lam := fun lam ↦
    (((hasDerivAt_pow 4 lam).const_mul ((1 / 4) * δ ^ 3)).mul_const (j.u₁ ^ 4)).congr_deriv
      (by push_cast; ring)
  have hant_hd : ∀ lam : ℝ, HasDerivAt antideriv (derivFn lam) lam := fun lam ↦
    ((hK_hd lam).sub (hM_hd lam)).sub (hQ_hd lam)
  have hint_eq : ∀ lam : ℝ,
      consLaw7HomotopyIntegrand δ β n (lam • j) / lam = derivFn lam := fun lam ↦ by
    by_cases hlam : lam = 0
    · subst hlam
      simp only [div_zero, derivFn, zero_mul, stressPow, mul_zero]; ring
    · simp only [consLaw7HomotopyIntegrand_apply, smul_tjet3_σ, smul_tjet3_u, smul_tjet3_u₁,
        smul_tjet3_u₂, derivFn, M, C, stressPow, law67Factor, stressPowDeriv]
      field_simp; ring
  have hcont : Continuous derivFn := by
    have hc1 : Continuous (fun lam : ℝ ↦ stressPow β n (lam * j.σ)) :=
      (contDiff_stressPow (k := 1) hβ).continuous.comp (continuous_id.mul continuous_const)
    have hc2 : Continuous (fun lam : ℝ ↦ law67Factor β n (lam * j.σ)) :=
      (contDiff_law67Factor (k := 1) hβ).continuous.comp (continuous_id.mul continuous_const)
    have hc3 : Continuous (fun lam : ℝ ↦ stressPowDeriv β n (lam * j.σ)) :=
      (contDiff_stressPowDeriv hβ 1).continuous.comp (continuous_id.mul continuous_const)
    have hcM : Continuous (fun lam : ℝ ↦ M (lam * j.σ)) := continuous_const.mul hc2
    refine (((continuous_const.mul hc1).mul hc2).sub
      ((continuous_id.mul ((continuous_const.mul hcM).add
        ((continuous_id.mul continuous_const).mul
          ((continuous_const.mul (continuous_id.mul continuous_const)).mul hc3)))).mul
        continuous_const)).sub
      ((continuous_const.mul (continuous_pow 3)).mul continuous_const)
  change -homotopyOp 1 3 (consLaw7OnShellP δ β n) j = _
  rw [homotopyOp_def]
  simp_rw [homotopyIntegrands_consLaw7OnShellP_eq δ hn1 hβ, hint_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hant_hd x)
    (hcont.intervalIntegrable 0 1)]
  have ha0 : antideriv 0 = 0 := by
    dsimp only [antideriv, K]
    rw [zero_mul, law7StressBracket_zero hβ]; ring
  rw [ha0, sub_zero]
  simp only [antideriv, K, M, C, one_mul, one_pow, j, tjet3Of_σ, tjet3Of_u, tjet3Of_u₁,
    tjet3Of_u₂, consLaw7Flux_apply, law7StressBracket, law67Factor]
  ring

/-! ### 3. Polynomial `n = 1` Specialization of the Homotopy Derivation -/

/-- On-shell 1D `t`-jet expression `P = D_y T^y` of `consLaw7Density` specialized to `n = 1`. -/
noncomputable def consLaw7OnShellPn1 (δ β : ℝ) (j : TJet3) : ℝ :=
  (1 / δ) * j.σ ^ 3 * (β + j.σ ^ 2) * (3 * β + (9 / 2) * j.σ ^ 2) * j.σ₁ +
    δ * j.u * (6 * β * j.σ + 18 * j.σ ^ 3) * j.σ₁ * j.u₂ +
    δ * j.u * j.σ ^ 2 * (3 * β + (9 / 2) * j.σ ^ 2) * j.u₃ -
    δ ^ 3 * j.u₁ ^ 3 * j.u₂ -
    3 * δ * j.σ * (β + 3 * j.σ ^ 2) * j.σ₁ * j.u₁ ^ 2

/-- Function-level definition of `consLaw7OnShellPn1`. -/
theorem consLaw7OnShellPn1_def (δ β : ℝ) :
    consLaw7OnShellPn1 δ β = fun j ↦
      (1 / δ) * j.σ ^ 3 * (β + j.σ ^ 2) * (3 * β + (9 / 2) * j.σ ^ 2) * j.σ₁ +
        δ * j.u * (6 * β * j.σ + 18 * j.σ ^ 3) * j.σ₁ * j.u₂ +
        δ * j.u * j.σ ^ 2 * (3 * β + (9 / 2) * j.σ ^ 2) * j.u₃ -
        δ ^ 3 * j.u₁ ^ 3 * j.u₂ -
        3 * δ * j.σ * (β + 3 * j.σ ^ 2) * j.σ₁ * j.u₁ ^ 2 := by rfl

/-- Pointwise evaluation of `consLaw7OnShellPn1`. -/
@[simp] theorem consLaw7OnShellPn1_apply (δ β : ℝ) (j : TJet3) :
    consLaw7OnShellPn1 δ β j =
      (1 / δ) * j.σ ^ 3 * (β + j.σ ^ 2) * (3 * β + (9 / 2) * j.σ ^ 2) * j.σ₁ +
        δ * j.u * (6 * β * j.σ + 18 * j.σ ^ 3) * j.σ₁ * j.u₂ +
        δ * j.u * j.σ ^ 2 * (3 * β + (9 / 2) * j.σ ^ 2) * j.u₃ -
        δ ^ 3 * j.u₁ ^ 3 * j.u₂ -
        3 * δ * j.σ * (β + 3 * j.σ ^ 2) * j.σ₁ * j.u₁ ^ 2 := by rfl

/-- At `n = 1`, `consLaw7OnShellP δ β 1` simplifies identically to `consLaw7OnShellPn1 δ β`. -/
theorem consLaw7OnShellP_n1_eq (δ β : ℝ) (j : TJet3) :
    consLaw7OnShellP δ β 1 j = consLaw7OnShellPn1 δ β j := by
  rw [consLaw7OnShellP_apply, consLaw7OnShellPn1_apply,
    show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one, sub_self,
    Real.rpow_zero]
  by_cases hδ : δ = 0
  · simp [hδ]
  · field_simp [hδ]; push_cast; ring

/-- On `C² × C³` solutions (`n = 1`), `D_y (consLaw7Density δ β 1 σ u)` evaluates to
`consLaw7OnShellPn1 δ β (tjet3Of σ u p)`. -/
theorem partialFst_consLaw7Density_n1_eq_onShellPn1 {δ β : ℝ} {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} (hsol : IsConstitutiveSolOn δ β 1 Ω σ u)
    (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 3 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (consLaw7Density δ β 1 σ u) p =
      consLaw7OnShellPn1 δ β (tjet3Of σ u p) := by
  rw [partialFst_consLaw7Density_eq_onShellP hsol (by norm_num) (Or.inr ⟨1, by norm_num⟩)
    hσ hu hp, consLaw7OnShellP_n1_eq]

/-- Off-shell 1D total `t`-divergence identity `D_t (consLaw7Flux δ β 1 σ u) = -consLaw7OnShellPn1`
on any `C¹ × C³` planar fields `(σ, u)` (`δ ≠ 0`). -/
theorem partialSnd_consLaw7Flux_n1_eq_neg_onShellPn1 {δ β : ℝ} {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} (hδ : δ ≠ 0) (hΩ : IsOpen Ω)
    (hσ : ContDiffOn ℝ 1 σ Ω) (hu : ContDiffOn ℝ 3 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (consLaw7Flux δ β 1 σ u) p =
      -consLaw7OnShellPn1 δ β (tjet3Of σ u p) := by
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hut2 : ContDiffOn ℝ 2 (partialSnd u) Ω := hu.partialSnd (n := 2) hΩ
  have hut1 : ContDiffOn ℝ 1 (partialSnd u) Ω := hut2.of_le (by norm_num)
  have hutt1 : ContDiffOn ℝ 1 (partialSnd (partialSnd u)) Ω := hut2.partialSnd (n := 1) hΩ
  let K : ℝ → ℝ := fun s ↦ (3 / 4) * β ^ 2 * s ^ 4 + (5 / 4) * β * s ^ 6 + (9 / 16) * s ^ 8
  let M : ℝ → ℝ := fun s ↦ (3 / 2) * β * s ^ 2 + (9 / 4) * s ^ 4
  let Kσ : ℝ × ℝ → ℝ := fun q ↦ K (σ q)
  let Mσ : ℝ × ℝ → ℝ := fun q ↦ M (σ q)
  have hKσ_cd : ContDiffOn ℝ 1 Kσ Ω := (((contDiff_const.mul (contDiff_id.pow 4)).add
    (contDiff_const.mul (contDiff_id.pow 6))).add
    (contDiff_const.mul (contDiff_id.pow 8))).comp_contDiffOn hσ
  have hMσ_cd : ContDiffOn ℝ 1 Mσ Ω :=
    ((contDiff_const.mul (contDiff_id.pow 2)).add
      (contDiff_const.mul (contDiff_id.pow 4))).comp_contDiffOn hσ
  have hK_hd : HasDerivAt K (3 * β ^ 2 * σ p ^ 3 + (15 / 2) * β * σ p ^ 5 + (9 / 2) * σ p ^ 7)
      (σ p) :=
    ((((hasDerivAt_pow 4 (σ p)).const_mul ((3 / 4) * β ^ 2)).add
      ((hasDerivAt_pow 6 (σ p)).const_mul ((5 / 4) * β))).add
      ((hasDerivAt_pow 8 (σ p)).const_mul (9 / 16 : ℝ))).congr_deriv (by push_cast; ring)
  have hM_hd : HasDerivAt M (3 * β * σ p + 9 * σ p ^ 3) (σ p) :=
    (((hasDerivAt_pow 2 (σ p)).const_mul ((3 / 2) * β)).add
      ((hasDerivAt_pow 4 (σ p)).const_mul (9 / 4 : ℝ))).congr_deriv (by push_cast; ring)
  have hK_snd : partialSnd Kσ p =
      (3 * β ^ 2 * σ p ^ 3 + (15 / 2) * β * σ p ^ 5 + (9 / 2) * σ p ^ 7) * partialSnd σ p := by
    rw [← hK_hd.deriv]
    exact partialSnd_comp_scalar hK_hd.differentiableAt (hσ.differentiableAt_snd hΩ le_rfl hp)
  have hM_snd : partialSnd Mσ p = (3 * β * σ p + 9 * σ p ^ 3) * partialSnd σ p := by
    rw [← hM_hd.deriv]
    exact partialSnd_comp_scalar hM_hd.differentiableAt (hσ.differentiableAt_snd hΩ le_rfl hp)
  have hquad_cd : ContDiffOn ℝ 1
      (fun q ↦ partialSnd u q ^ 2 - 2 * (u q * partialSnd (partialSnd u) q)) Ω :=
    (hut1.pow 2).sub (contDiffOn_const.mul (hu1.mul hutt1))
  have hTt_eq : consLaw7Flux δ β 1 σ u = fun q ↦
      ((-(1 / δ)) * Kσ q +
        δ * (Mσ q * (partialSnd u q ^ 2 - 2 * (u q * partialSnd (partialSnd u) q)))) +
      ((1 / 4) * δ ^ 3) * partialSnd u q ^ 4 := by
    ext q; rw [consLaw7Flux_n1_eq]; dsimp only [Kσ, Mσ, K, M]; ring
  rw [hTt_eq,
    ((contDiffOn_const.mul hKσ_cd).add
      (contDiffOn_const.mul (hMσ_cd.mul hquad_cd))).partialSnd_add
      (contDiffOn_const.mul (hut1.pow 4)) hΩ hp,
    (contDiffOn_const.mul hKσ_cd).partialSnd_add
      (contDiffOn_const.mul (hMσ_cd.mul hquad_cd)) hΩ hp,
    partialSnd_const_mul_eq, hK_snd, partialSnd_const_mul_eq,
    hMσ_cd.partialSnd_mul hquad_cd hΩ hp, hM_snd,
    (hut1.pow 2).partialSnd_sub (contDiffOn_const.mul (hu1.mul hutt1)) hΩ hp,
    partialSnd_pow 2 (hut1.differentiableAt_snd hΩ le_rfl hp),
    partialSnd_const_mul_eq, hu1.partialSnd_mul hutt1 hΩ hp,
    partialSnd_const_mul_eq, partialSnd_pow 4 (hut1.differentiableAt_snd hΩ le_rfl hp)]
  simp only [consLaw7OnShellPn1_apply, tjet3Of_σ, tjet3Of_u, tjet3Of_σ₁, tjet3Of_u₁,
    tjet3Of_u₂, tjet3Of_u₃, Mσ, M]
  push_cast; field_simp [hδ]; ring

/-- Combined 1D `t`-jet homotopy integrand `(I_{σ(t)} P + I_{u(t)} P)(j)` specialized to `n = 1`. -/
noncomputable def consLaw7HomotopyIntegrandn1 (δ β : ℝ) (j : TJet3) : ℝ :=
  (1 / δ) * (3 * β ^ 2 * j.σ ^ 4 + (15 / 2) * β * j.σ ^ 6 + (9 / 2) * j.σ ^ 8) -
    δ * j.u₁ ^ 2 * (6 * β * j.σ ^ 2 + (27 / 2) * j.σ ^ 4) +
    δ * j.u * j.u₂ * (12 * β * j.σ ^ 2 + 27 * j.σ ^ 4) -
    δ ^ 3 * j.u₁ ^ 4

/-- Function-level definition of `consLaw7HomotopyIntegrandn1`. -/
theorem consLaw7HomotopyIntegrandn1_def (δ β : ℝ) :
    consLaw7HomotopyIntegrandn1 δ β = fun j ↦
      (1 / δ) * (3 * β ^ 2 * j.σ ^ 4 + (15 / 2) * β * j.σ ^ 6 + (9 / 2) * j.σ ^ 8) -
        δ * j.u₁ ^ 2 * (6 * β * j.σ ^ 2 + (27 / 2) * j.σ ^ 4) +
        δ * j.u * j.u₂ * (12 * β * j.σ ^ 2 + 27 * j.σ ^ 4) -
        δ ^ 3 * j.u₁ ^ 4 := by rfl

/-- Pointwise evaluation of `consLaw7HomotopyIntegrandn1`. -/
@[simp] theorem consLaw7HomotopyIntegrandn1_apply (δ β : ℝ) (j : TJet3) :
    consLaw7HomotopyIntegrandn1 δ β j =
      (1 / δ) * (3 * β ^ 2 * j.σ ^ 4 + (15 / 2) * β * j.σ ^ 6 + (9 / 2) * j.σ ^ 8) -
        δ * j.u₁ ^ 2 * (6 * β * j.σ ^ 2 + (27 / 2) * j.σ ^ 4) +
        δ * j.u * j.u₂ * (12 * β * j.σ ^ 2 + 27 * j.σ ^ 4) -
        δ ^ 3 * j.u₁ ^ 4 := by rfl

/-- The combined 1D `t`-jet homotopy integrand `homotopyIntegrandSigma 1 + homotopyIntegrandU 3`
evaluated on `consLaw7OnShellPn1 δ β` equals `consLaw7HomotopyIntegrandn1 δ β`. -/
theorem homotopyIntegrands_consLaw7OnShellPn1_eq (δ β : ℝ) (j : TJet3) :
    homotopyIntegrandSigma 1 (consLaw7OnShellPn1 δ β) j +
      homotopyIntegrandU 3 (consLaw7OnShellPn1 δ β) j = consLaw7HomotopyIntegrandn1 δ β j := by
  rw [← funext (consLaw7OnShellP_n1_eq δ β),
    homotopyIntegrands_consLaw7OnShellP_eq δ (by norm_num) (Or.inr ⟨1, by norm_num⟩) j,
    consLaw7HomotopyIntegrand_apply, consLaw7HomotopyIntegrandn1_apply,
    show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one, sub_self,
    Real.rpow_zero]
  by_cases hδ : δ = 0
  · simp [hδ]
  · field_simp [hδ]; push_cast; ring

/-- Evaluating the 1D scaling-homotopy integral `-∫_0^1 I(λ • j) dλ / λ` on `tjet3Of σ u p`
recovers `consLaw7Flux δ β 1 σ u p` with the quartic velocity term `(1 / 4) δ³ u_t⁴`. -/
theorem neg_homotopyIntegral_consLaw7OnShellPn1_eq_flux (δ β : ℝ) (σ u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    -(∫ lam in (0 : ℝ)..1,
      consLaw7HomotopyIntegrandn1 δ β (lam • tjet3Of σ u p) / lam) =
      consLaw7Flux δ β 1 σ u p := by
  let j := tjet3Of σ u p
  let c₃ : ℝ := (1 / δ) * 3 * β ^ 2 * j.σ ^ 4 - 6 * δ * β * j.σ ^ 2 * j.u₁ ^ 2 +
    12 * δ * β * j.σ ^ 2 * j.u * j.u₂ - δ ^ 3 * j.u₁ ^ 4
  let c₅ : ℝ := (1 / δ) * (15 / 2) * β * j.σ ^ 6 - (27 / 2) * δ * j.σ ^ 4 * j.u₁ ^ 2 +
    27 * δ * j.σ ^ 4 * j.u * j.u₂
  let c₇ : ℝ := (1 / δ) * (9 / 2) * j.σ ^ 8
  have hint : (fun lam : ℝ ↦ consLaw7HomotopyIntegrandn1 δ β (lam • j) / lam) =
      fun lam ↦ c₃ * lam ^ 3 + c₅ * lam ^ 5 + c₇ * lam ^ 7 := by
    ext lam
    simp only [consLaw7HomotopyIntegrandn1_apply, smul_tjet3_σ, smul_tjet3_u, smul_tjet3_u₁,
      smul_tjet3_u₂, c₃, c₅, c₇]
    by_cases hlam : lam = 0
    · simp [hlam]
    · field_simp [hlam]; ring
  change -(∫ lam in (0 : ℝ)..1, consLaw7HomotopyIntegrandn1 δ β (lam • j) / lam) = _
  rw [hint]
  have hi3 : IntervalIntegrable (fun lam : ℝ ↦ c₃ * lam ^ 3) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  have hi5 : IntervalIntegrable (fun lam : ℝ ↦ c₅ * lam ^ 5) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow 5)).intervalIntegrable 0 1
  have hi7 : IntervalIntegrable (fun lam : ℝ ↦ c₇ * lam ^ 7) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow 7)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi3.add hi5) hi7, intervalIntegral.integral_add hi3 hi5,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow,
    consLaw7Flux_n1_eq]
  dsimp only [c₃, c₅, c₇, j]
  simp only [tjet3Of_σ, tjet3Of_u, tjet3Of_u₁, tjet3Of_u₂]
  norm_num; ring

/-- Applying `-homotopyOp 1 3` directly to `consLaw7OnShellPn1 δ β` on `tjet3Of σ u p` recovers
`consLaw7Flux δ β 1 σ u p`. -/
theorem neg_homotopyOp_consLaw7OnShellPn1_eq_consLaw7Flux (δ β : ℝ) (σ u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    -homotopyOp 1 3 (consLaw7OnShellPn1 δ β) (tjet3Of σ u p) =
      consLaw7Flux δ β 1 σ u p := by
  rw [homotopyOp_def]
  simp_rw [homotopyIntegrands_consLaw7OnShellPn1_eq]
  exact neg_homotopyIntegral_consLaw7OnShellPn1_eq_flux δ β σ u p

end Papers.arxiv_2409_15593
