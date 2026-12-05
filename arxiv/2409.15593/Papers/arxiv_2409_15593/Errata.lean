module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rehana Naz, Willy Hereman, "Lie symmetries,
   closed-form solutions, and conservation laws of a constitutive equation modeling stress in
   elastic materials", arXiv:2409.15593 (v1), https://arxiv.org/abs/2409.15593v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15593.Basic
public import Papers.arxiv_2409_15593.ConservationLawsBase
public import Papers.arxiv_2409_15593.HypergeometricConservation
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Counterexamples on Smooth Global PDE Solutions for Printed Formula Discrepancies

Self-contained verification of the statement discrepancies documented in
`README.md#formalization-notes` for `arXiv:2409.15593v1`, using real-valued special functions
and smooth global solutions `(σ, u)` of the constitutive PDE system on `ℝ × ℝ`.

## Main declarations

- `printed_Y2_artanh_arg_not_mem_range_tanh`: for `y ≠ 0` and `0 < t ^ 2 - y ^ 2`,
  `|t / √(t ^ 2 - y ^ 2)| > 1` so `t / √(t ^ 2 - y ^ 2) ∉ Set.range Real.tanh`, whereas
  `√(t ^ 2 - y ^ 2) / t ∈ Set.Ioo (-1) 1` lies in `Set.range Real.tanh`.
- `printedConsLaw6DensityN1`, `printedConsLaw6FluxN1`, `not_isConservationLawOn_printedConsLaw6N1`,
  `printedConsLaw6DensityN2`, `printedConsLaw6FluxN2`, `not_isConservationLawOn_printedConsLaw6N2`:
  densities with linear `+ δ σ u_t²` (`δ = 2, β = 1`) do not satisfy `D_y T^y + D_t T^t = 0` on
  smooth global solutions.
- `printedConsLaw6DensityN3`, `printedConsLaw6FluxN3Line1`, `printedConsLaw6FluxN3Line2`,
  `printedConsLaw6FluxN3Line1_ne_line2`, `not_isConservationLawOn_printedConsLaw6N3Line1`:
  the expanded `(9 / 10) β² σ²` flux line differs from the factored line and does not satisfy
  `D_y T^y + D_t T^t = 0` even at `δ = 1, β = 1`.
- `printedConsLaw6DensityFinal`, `printedConsLaw6DensityFinal_n1_eq`,
  `not_isConservationLawOn_printedConsLaw6Final`: the hypergeometric density formula with a `1 / 3`
  prefactor on the first `₂F₁` term and without `+ δ² σ u_t²` does not form a conservation law at
  `δ = 1, β = 1, n = 1`.
- `printedConsLaw7DensityN3`, `printedConsLaw7FluxN3Sigma8`,
  `not_isConservationLawOn_printedConsLaw7N3Sigma8`, `printedConsLaw7DensityN1`,
  `printedConsLaw7FluxN1Uy4`, `not_isConservationLawOn_printedConsLaw7N1Uy4`: the `(21 / 8) σ^8`
  monomial in the `n = 3` rank-`16` flux and the spatial-derivative reading `u_y^4` of `u_x^4` fail
  `IsConservationLawOn` on smooth global solutions.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v1`):
- Table 3, `Y₂` row (`n = 1, λ = 0`).
- Section 6.5: `\label{Tyn1rank5}`, `\label{Ttn-rank3nplus4-final}`.

## Formalization Notes

Collects machine-checked counterexamples on smooth global PDE solutions accompanying the repaired
statements proved in `InvariantSolutions.lean`, `ConservationLaw6.lean`, and
`ConservationLaw7.lean`.
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff

/-! ### 1. Real Domain of the Inverse Hyperbolic Tangent Argument -/

/-- For every `(y, t) ∈ ℝ × ℝ` with `y ≠ 0` and `0 < t ^ 2 - y ^ 2`, the quotient
`t / √(t ^ 2 - y ^ 2)` has absolute value strictly exceeding `1` and lies outside the real range
of `Real.tanh`, whereas its reciprocal `√(t ^ 2 - y ^ 2) / t` lies in `(-1, 1)` and belongs to
`Set.range Real.tanh`. -/
theorem printed_Y2_artanh_arg_not_mem_range_tanh {y t : ℝ} (hy : y ≠ 0)
    (hyt : 0 < t ^ 2 - y ^ 2) :
    (1 < |t / Real.sqrt (t ^ 2 - y ^ 2)| ∧
      t / Real.sqrt (t ^ 2 - y ^ 2) ∉ Set.range Real.tanh) ∧
    (Real.sqrt (t ^ 2 - y ^ 2) / t ∈ Set.Ioo (-1) 1 ∧
      Real.sqrt (t ^ 2 - y ^ 2) / t ∈ Set.range Real.tanh) := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have ht2 : 0 < t ^ 2 := by linarith
  have ht : t ≠ 0 := fun h ↦ by simp [h] at ht2
  set s : ℝ := Real.sqrt (t ^ 2 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hyt
  have hs_sq : s ^ 2 = t ^ 2 - y ^ 2 := Real.sq_sqrt hyt.le
  have habs_t_pos : 0 < |t| := abs_pos.mpr ht
  have hs_lt : s < |t| := by nlinarith [sq_abs t]
  have hgt1 : 1 < |t / s| := by
    rw [abs_div, abs_of_pos hs_pos, one_lt_div hs_pos]; exact hs_lt
  have hnot_range : t / s ∉ Set.range Real.tanh := by
    rintro ⟨z, hz⟩
    have habs : |Real.tanh z| < 1 := abs_lt.mpr (Real.tanh_bijOn.mapsTo (Set.mem_univ z))
    rw [hz] at habs; linarith
  have hmem_Ioo : s / t ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine abs_lt.mp ?_
    rw [abs_div, abs_of_pos hs_pos, div_lt_one habs_t_pos]; exact hs_lt
  exact ⟨⟨hgt1, hnot_range⟩, ⟨hmem_Ioo, ⟨Real.artanh (s / t), Real.tanh_artanh hmem_Ioo⟩⟩⟩

/-! ### 2. Smooth Global PDE Solution Families for Counterexamples -/

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {d x₀ : ℝ} (hfg : ∀ x, f x = g x)
    (hg : HasDerivAt g d x₀) : HasDerivAt f d x₀ := by
  rwa [show f = g from funext hfg]

private def linSolSigma (δ : ℝ) (p : ℝ × ℝ) : ℝ := δ * p.1 + 1

private noncomputable def linSolU (δ : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 / 2 + (1 / (2 * δ ^ 2 * ((k : ℝ) + 1))) * (1 + (δ * p.1 + 1) ^ 2) ^ (k + 1)

private lemma contDiff_linSolSigma (δ : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (linSolSigma δ) :=
  (contDiff_const.mul contDiff_fst).add contDiff_const

private lemma contDiff_linSolU (δ : ℝ) (k : ℕ) {m : WithTop ℕ∞} : ContDiff ℝ m (linSolU δ k) :=
  ((contDiff_snd.pow 2).div_const 2).add
    (contDiff_const.mul ((contDiff_const.add
      (((contDiff_const.mul contDiff_fst).add contDiff_const).pow 2)).pow (k + 1)))

private lemma isConstitutiveSolOn_linSol {δ : ℝ} (hδ : δ ≠ 0) (k : ℕ) :
    IsConstitutiveSolOn δ 1 (k : ℝ) Set.univ (linSolSigma δ) (linSolU δ k) := by
  have hbase := linearStressSol_isConstitutiveSolOn (δ := δ) (β := 1) (n := (k : ℝ))
    (C₇ := 1) (C₈ := 0) hδ zero_lt_one (by positivity)
  refine hbase.congr (fun _ _ ↦ rfl) fun p _ ↦ ?_
  simp only [linSolU, add_zero]
  rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]

private lemma partialSnd_linSolU (δ : ℝ) (k : ℕ) :
    partialSnd (linSolU δ k) = fun q : ℝ × ℝ ↦ q.2 := by
  ext q; rw [partialSnd_def]
  have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) q.2 q.2 := by
    simpa using (hasDerivAt_pow 2 q.2).div_const 2
  exact (ht.add_const
    ((1 / (2 * δ ^ 2 * ((k : ℝ) + 1))) * (1 + (δ * q.1 + 1) ^ 2) ^ (k + 1))).deriv

private lemma not_isConservationLawOn_of_linSol {δ n : ℝ} (hδ : δ ≠ 0) (k : ℕ) (hn : n = (k : ℝ))
    {Ty Tt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {dy dt : ℝ}
    (hTy : HasDerivAt (fun x : ℝ ↦ Ty (linSolSigma δ) (linSolU δ k) (x, 1)) dy 0)
    (hTt : HasDerivAt (fun t : ℝ ↦ Tt (linSolSigma δ) (linSolU δ k) (0, t)) dt 1)
    (hne : dy + dt ≠ 0) :
    ¬ IsConservationLawOn 2 3 δ 1 n Set.univ Ty Tt := by
  rw [hn]
  intro hcl
  have heq := (isConservationLawOn_iff.mp hcl) (linSolSigma δ) (linSolU δ k)
    (isConstitutiveSolOn_linSol hδ k) (contDiff_linSolSigma δ).contDiffOn
    (contDiff_linSolU δ k).contDiffOn (0, 1) (Set.mem_univ _)
  rw [partialFst_def, hTy.deriv, partialSnd_def, hTt.deriv] at heq
  exact hne heq

private def polyPhiSucc (m : ℕ) (x : ℝ) : ℝ := x * (1 + x ^ 2) ^ (m + 1)

private noncomputable def polyPhiSuccDeriv (m : ℕ) (x : ℝ) : ℝ :=
  (1 + (2 * (m : ℝ) + 3) * x ^ 2) * (1 + x ^ 2) ^ m

private lemma hasDerivAt_polyPhiSucc (m : ℕ) (x : ℝ) :
    HasDerivAt (polyPhiSucc m) (polyPhiSuccDeriv m x) x := by
  have hquad : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have hpow : HasDerivAt (fun z : ℝ ↦ (1 + z ^ 2) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (1 + x ^ 2) ^ m * (2 * x)) x := by
    simpa [Function.comp_def] using (hasDerivAt_pow (m + 1) (1 + x ^ 2)).comp x hquad
  refine ((hasDerivAt_id' x).mul hpow).congr_deriv ?_
  simp only [polyPhiSuccDeriv, Nat.cast_add, Nat.cast_one, pow_succ]; ring

private lemma polyPhiSuccDeriv_pos (m : ℕ) (x : ℝ) : 0 < polyPhiSuccDeriv m x := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_pos (by positivity) (by positivity)

private lemma strictMono_polyPhiSucc (m : ℕ) : StrictMono (polyPhiSucc m) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_polyPhiSucc m x).deriv]; exact polyPhiSuccDeriv_pos m x

private lemma surjective_polyPhiSucc (m : ℕ) : Function.Surjective (polyPhiSucc m) := fun y ↦ by
  set a : ℝ := min y 0
  set b : ℝ := max y 0
  have hab : a ≤ b := le_trans (min_le_right y 0) (le_max_right y 0)
  have hcont : Continuous (polyPhiSucc m) :=
    continuous_id.mul ((continuous_const.add (continuous_id.pow 2)).pow (m + 1))
  have hb : y ≤ polyPhiSucc m b :=
    calc y ≤ b * 1 := by simp [b]
      _ ≤ b * (1 + b ^ 2) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by nlinarith [sq_nonneg b])) (le_max_right y 0)
  have ha : polyPhiSucc m a ≤ y :=
    calc a * (1 + a ^ 2) ^ (m + 1) ≤ a * 1 :=
        mul_le_mul_of_nonpos_left (one_le_pow₀ (by nlinarith [sq_nonneg a])) (min_le_right y 0)
      _ ≤ y := by simp [a]
  rcases intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩ with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

private noncomputable def polyPhiHomeomorph (m : ℕ) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (polyPhiSucc m)
    (strictMono_polyPhiSucc m) (surjective_polyPhiSucc m)).toHomeomorph

private lemma polyPhiHomeomorph_apply (m : ℕ) (x : ℝ) :
    polyPhiHomeomorph m x = x * (1 + x ^ 2) ^ (m + 1) := by
  simp [polyPhiHomeomorph, polyPhiSucc]

private lemma contDiff_polyPhiInv (m : ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (polyPhiHomeomorph m).symm := by
  have hcoe : (polyPhiHomeomorph m : ℝ → ℝ) = polyPhiSucc m :=
    funext (polyPhiHomeomorph_apply m)
  refine Homeomorph.contDiff_symm_deriv (polyPhiHomeomorph m) (f' := polyPhiSuccDeriv m)
    (fun x ↦ (polyPhiSuccDeriv_pos m x).ne')
    (fun x ↦ by rw [hcoe]; exact hasDerivAt_polyPhiSucc m x)
    (by rw [hcoe]; exact contDiff_id.mul ((contDiff_const.add (contDiff_id.pow 2)).pow (m + 1)))

private lemma polyPhiInv_apply_self (m : ℕ) (x : ℝ) :
    (polyPhiHomeomorph m).symm (x * (1 + x ^ 2) ^ (m + 1)) = x := by
  rw [← polyPhiHomeomorph_apply m x]; exact (polyPhiHomeomorph m).symm_apply_apply x

private lemma hasDerivAt_polyPhiInv (m : ℕ) (x : ℝ) :
    HasDerivAt (polyPhiHomeomorph m).symm
      (1 / polyPhiSuccDeriv m x) (x * (1 + x ^ 2) ^ (m + 1)) := by
  set y : ℝ := polyPhiHomeomorph m x
  have hy_eq : y = x * (1 + x ^ 2) ^ (m + 1) := polyPhiHomeomorph_apply m x
  have hsymm_y : (polyPhiHomeomorph m).symm y = x := (polyPhiHomeomorph m).symm_apply_apply x
  have hd_inv : HasDerivAt (polyPhiHomeomorph m).symm
      (deriv (polyPhiHomeomorph m).symm y) y :=
    ((contDiff_polyPhiInv m (r := (1 : ℕ))).differentiable one_ne_zero y).hasDerivAt
  have hd_fwd : HasDerivAt (polyPhiHomeomorph m : ℝ → ℝ)
      (polyPhiSuccDeriv m x) ((polyPhiHomeomorph m).symm y) := by
    rw [hsymm_y, show (polyPhiHomeomorph m : ℝ → ℝ) = polyPhiSucc m from
      funext (polyPhiHomeomorph_apply m)]
    exact hasDerivAt_polyPhiSucc m x
  have hcomp := hd_fwd.comp y hd_inv
  have hid : HasDerivAt (fun z : ℝ ↦ polyPhiHomeomorph m ((polyPhiHomeomorph m).symm z)) 1 y :=
    hasDerivAt_of_eq (fun z ↦ (polyPhiHomeomorph m).apply_symm_apply z) (hasDerivAt_id' y)
  have hmul : polyPhiSuccDeriv m x * deriv (polyPhiHomeomorph m).symm y = 1 := hcomp.unique hid
  have hne : polyPhiSuccDeriv m x ≠ 0 := (polyPhiSuccDeriv_pos m x).ne'
  have hval : deriv (polyPhiHomeomorph m).symm y = 1 / polyPhiSuccDeriv m x := by
    field_simp [hne]; linarith
  rw [← hy_eq, ← hval]; exact hd_inv

private noncomputable def invTimeSolSigma (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  (polyPhiHomeomorph m).symm p.2

private def invTimeSolU (p : ℝ × ℝ) : ℝ := p.2 * p.1

private lemma contDiff_invTimeSolSigma (m : ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (invTimeSolSigma m) :=
  (contDiff_polyPhiInv m).comp contDiff_snd

private lemma contDiff_invTimeSolU {r : WithTop ℕ∞} : ContDiff ℝ r invTimeSolU :=
  contDiff_snd.mul contDiff_fst

private lemma partialSnd_invTimeSolSigma (m : ℕ) (p : ℝ × ℝ) :
    partialSnd (invTimeSolSigma m) p = deriv (polyPhiHomeomorph m).symm p.2 := by
  rw [partialSnd_def]; rfl

private lemma partialFst_invTimeSolU : partialFst invTimeSolU = fun q : ℝ × ℝ ↦ q.2 := by
  ext q; rw [partialFst_def]
  exact (((hasDerivAt_id' q.1).const_mul q.2).congr_deriv (mul_one q.2)).deriv

private lemma partialSnd_invTimeSolU : partialSnd invTimeSolU = fun q : ℝ × ℝ ↦ q.1 := by
  ext q; rw [partialSnd_def]
  exact (((hasDerivAt_id' q.2).mul_const q.1).congr_deriv (one_mul q.1)).deriv

private lemma partialSnd_proj_fst (p : ℝ × ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ q.1) p = 0 := by
  rw [partialSnd_def]; exact deriv_const p.2 p.1

private lemma isConstitutiveSolOn_invTimeSol (m : ℕ) :
    IsConstitutiveSolOn 1 1 ((m + 1 : ℕ) : ℝ) Set.univ (invTimeSolSigma m) invTimeSolU := by
  refine isConstitutiveSolOn_iff.mpr
    ⟨isOpen_univ, one_ne_zero, (contDiff_invTimeSolSigma m).contDiffOn,
      contDiff_invTimeSolU.contDiffOn, fun p _ ↦ ?_⟩
  have hσ_y : partialFst (invTimeSolSigma m) p = 0 := by
    rw [partialFst_def]; exact deriv_const p.1 ((polyPhiHomeomorph m).symm p.2)
  have hu_tt : partialSnd (partialSnd invTimeSolU) p = 0 := by
    rw [partialSnd_invTimeSolU, partialSnd_proj_fst]
  refine ⟨by rw [hσ_y, hu_tt, mul_zero], ?_⟩
  rw [partialFst_invTimeSolU, Real.rpow_natCast, one_div, inv_one, one_mul]
  change p.2 = polyPhiHomeomorph m ((polyPhiHomeomorph m).symm p.2)
  exact ((polyPhiHomeomorph m).apply_symm_apply p.2).symm

private lemma not_isConservationLawOn_of_invTimeSol {n : ℝ} (m : ℕ) (hn : n = ((m + 1 : ℕ) : ℝ))
    (p : ℝ × ℝ) {Ty Tt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {dy dt : ℝ}
    (hTy : HasDerivAt (fun x : ℝ ↦ Ty (invTimeSolSigma m) invTimeSolU (x, p.2)) dy p.1)
    (hTt : HasDerivAt (fun t : ℝ ↦ Tt (invTimeSolSigma m) invTimeSolU (p.1, t)) dt p.2)
    (hne : dy + dt ≠ 0) :
    ¬ IsConservationLawOn 2 3 1 1 n Set.univ Ty Tt := by
  rw [hn]
  intro hcl
  have heq := (isConservationLawOn_iff.mp hcl) (invTimeSolSigma m) invTimeSolU
    (isConstitutiveSolOn_invTimeSol m) (contDiff_invTimeSolSigma m).contDiffOn
    contDiff_invTimeSolU.contDiffOn p (Set.mem_univ _)
  rw [partialFst_def, hTy.deriv, partialSnd_def, hTt.deriv] at heq
  exact hne heq

/-! ### 3. Conservation Law 6: Linear `δ σ u_t²` Coefficient for `n = 1` and `n = 2` -/

/-- Printed rank-`5` candidate density `T^y = σ³ ((1 / 3) β + (3 / 10) σ²) + δ σ u_t²` for `n = 1`
with linear `δ` factor on `σ u_t²`. -/
noncomputable def printedConsLaw6DensityN1 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  σ p ^ 3 * ((1 / 3) * β + (3 / 10) * σ p ^ 2) + δ * σ p * partialSnd u p ^ 2

/-- Function-level definition of `printedConsLaw6DensityN1`. -/
theorem printedConsLaw6DensityN1_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw6DensityN1 δ β σ u = fun p ↦
      σ p ^ 3 * ((1 / 3) * β + (3 / 10) * σ p ^ 2) + δ * σ p * partialSnd u p ^ 2 := by rfl

/-- Pointwise evaluation of `printedConsLaw6DensityN1`. -/
@[simp] theorem printedConsLaw6DensityN1_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw6DensityN1 δ β σ u p =
      σ p ^ 3 * ((1 / 3) * β + (3 / 10) * σ p ^ 2) + δ * σ p * partialSnd u p ^ 2 := by rfl

/-- Rank-`6` flux `T^t = -δ σ² (β + (3 / 2) σ²) u_t - (1 / 3) δ³ u_t³` for `n = 1`. -/
noncomputable def printedConsLaw6FluxN1 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -δ * σ p ^ 2 * (β + (3 / 2) * σ p ^ 2) * partialSnd u p - (1 / 3) * δ ^ 3 * partialSnd u p ^ 3

/-- Function-level definition of `printedConsLaw6FluxN1`. -/
theorem printedConsLaw6FluxN1_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw6FluxN1 δ β σ u = fun p ↦
      -δ * σ p ^ 2 * (β + (3 / 2) * σ p ^ 2) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- Pointwise evaluation of `printedConsLaw6FluxN1`. -/
@[simp] theorem printedConsLaw6FluxN1_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw6FluxN1 δ β σ u p =
      -δ * σ p ^ 2 * (β + (3 / 2) * σ p ^ 2) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- At `δ = 2, β = 1, n = 1`, `printedConsLaw6DensityN1 2 1` paired with `printedConsLaw6FluxN1 2 1`
does not form a conservation law on `ℝ × ℝ`, as witnessed by the smooth global linear-stress
solution at `(0, 1)`. -/
theorem not_isConservationLawOn_printedConsLaw6N1 :
    ¬ IsConservationLawOn 2 3 2 1 1 Set.univ
      (printedConsLaw6DensityN1 2 1) (printedConsLaw6FluxN1 2 1) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).add_const 1
  refine not_isConservationLawOn_of_linSol two_ne_zero 1 (by norm_num) (dy := 9) (dt := -13)
    ?_ ?_ (by norm_num)
  · exact hasDerivAt_of_eq
      (fun x ↦ by
        simp only [printedConsLaw6DensityN1_apply, linSolSigma, partialSnd_linSolU,
          Pi.add_apply, Pi.pow_apply]; ring)
      (((((hlin.pow 3).const_mul (1 / 3 : ℝ)).add ((hlin.pow 5).const_mul (3 / 10 : ℝ))).add
        (hlin.const_mul 2)).congr_deriv (by norm_num))
  · exact hasDerivAt_of_eq
      (fun t ↦ by
        simp only [printedConsLaw6FluxN1_apply, linSolSigma, partialSnd_linSolU,
          Pi.sub_apply]; ring)
      ((((hasDerivAt_id' (1 : ℝ)).const_mul (-5 : ℝ)).sub
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (8 / 3 : ℝ))).congr_deriv (by norm_num))

/-- Printed rank-`7` candidate density
`T^y = σ³ ((1 / 3) β² + (3 / 5) β σ² + (5 / 21) σ⁴) + δ σ u_t²` for `n = 2` with linear `δ`
factor on `σ u_t²`. -/
noncomputable def printedConsLaw6DensityN2 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  σ p ^ 3 * ((1 / 3) * β ^ 2 + (3 / 5) * β * σ p ^ 2 + (5 / 21) * σ p ^ 4) +
    δ * σ p * partialSnd u p ^ 2

/-- Function-level definition of `printedConsLaw6DensityN2`. -/
theorem printedConsLaw6DensityN2_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw6DensityN2 δ β σ u = fun p ↦
      σ p ^ 3 * ((1 / 3) * β ^ 2 + (3 / 5) * β * σ p ^ 2 + (5 / 21) * σ p ^ 4) +
        δ * σ p * partialSnd u p ^ 2 := by rfl

/-- Pointwise evaluation of `printedConsLaw6DensityN2`. -/
@[simp] theorem printedConsLaw6DensityN2_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw6DensityN2 δ β σ u p =
      σ p ^ 3 * ((1 / 3) * β ^ 2 + (3 / 5) * β * σ p ^ 2 + (5 / 21) * σ p ^ 4) +
        δ * σ p * partialSnd u p ^ 2 := by rfl

/-- Rank-`9` flux `T^t = -δ σ² (β² + 3 β σ² + (5 / 3) σ⁴) u_t - (1 / 3) δ³ u_t³` for `n = 2`. -/
noncomputable def printedConsLaw6FluxN2 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -δ * σ p ^ 2 * (β ^ 2 + 3 * β * σ p ^ 2 + (5 / 3) * σ p ^ 4) * partialSnd u p -
    (1 / 3) * δ ^ 3 * partialSnd u p ^ 3

/-- Function-level definition of `printedConsLaw6FluxN2`. -/
theorem printedConsLaw6FluxN2_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw6FluxN2 δ β σ u = fun p ↦
      -δ * σ p ^ 2 * (β ^ 2 + 3 * β * σ p ^ 2 + (5 / 3) * σ p ^ 4) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- Pointwise evaluation of `printedConsLaw6FluxN2`. -/
@[simp] theorem printedConsLaw6FluxN2_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw6FluxN2 δ β σ u p =
      -δ * σ p ^ 2 * (β ^ 2 + 3 * β * σ p ^ 2 + (5 / 3) * σ p ^ 4) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- At `δ = 2, β = 1, n = 2`, `printedConsLaw6DensityN2 2 1` paired with `printedConsLaw6FluxN2 2 1`
does not form a conservation law on `ℝ × ℝ`, as witnessed by the smooth global linear-stress
solution at `(0, 1)`. -/
theorem not_isConservationLawOn_printedConsLaw6N2 :
    ¬ IsConservationLawOn 2 3 2 1 2 Set.univ
      (printedConsLaw6DensityN2 2 1) (printedConsLaw6FluxN2 2 1) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).add_const 1
  refine not_isConservationLawOn_of_linSol two_ne_zero 2 (by norm_num) (dy := 46 / 3)
    (dt := -58 / 3) ?_ ?_ (by norm_num)
  · exact hasDerivAt_of_eq
      (fun x ↦ by
        simp only [printedConsLaw6DensityN2_apply, linSolSigma, partialSnd_linSolU,
          Pi.add_apply, Pi.pow_apply]; ring)
      ((((((hlin.pow 3).const_mul (1 / 3 : ℝ)).add ((hlin.pow 5).const_mul (3 / 5 : ℝ))).add
        ((hlin.pow 7).const_mul (5 / 21 : ℝ))).add (hlin.const_mul 2)).congr_deriv (by norm_num))
  · exact hasDerivAt_of_eq
      (fun t ↦ by
        simp only [printedConsLaw6FluxN2_apply, linSolSigma, partialSnd_linSolU,
          Pi.sub_apply]; ring)
      ((((hasDerivAt_id' (1 : ℝ)).const_mul (-34 / 3 : ℝ)).sub
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (8 / 3 : ℝ))).congr_deriv (by norm_num))

/-! ### 4. Conservation Law 6 (`n = 3` Flux) and Hypergeometric Density Prefactor -/

/-- Printed rank-`9` candidate density
`T^y = σ³ ((1 / 3) β³ + (9 / 10) β² σ² + (5 / 7) β σ⁴ + (7 / 36) σ⁶) + δ σ u_t²` for `n = 3`. -/
noncomputable def printedConsLaw6DensityN3 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  σ p ^ 3 * ((1 / 3) * β ^ 3 + (9 / 10) * β ^ 2 * σ p ^ 2 + (5 / 7) * β * σ p ^ 4 +
    (7 / 36) * σ p ^ 6) + δ * σ p * partialSnd u p ^ 2

/-- Function-level definition of `printedConsLaw6DensityN3`. -/
theorem printedConsLaw6DensityN3_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw6DensityN3 δ β σ u = fun p ↦
      σ p ^ 3 * ((1 / 3) * β ^ 3 + (9 / 10) * β ^ 2 * σ p ^ 2 + (5 / 7) * β * σ p ^ 4 +
        (7 / 36) * σ p ^ 6) + δ * σ p * partialSnd u p ^ 2 := by rfl

/-- Pointwise evaluation of `printedConsLaw6DensityN3`. -/
@[simp] theorem printedConsLaw6DensityN3_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw6DensityN3 δ β σ u p =
      σ p ^ 3 * ((1 / 3) * β ^ 3 + (9 / 10) * β ^ 2 * σ p ^ 2 + (5 / 7) * β * σ p ^ 4 +
        (7 / 36) * σ p ^ 6) + δ * σ p * partialSnd u p ^ 2 := by rfl

/-- First (expanded) line of the printed `n = 3` rank-`12` flux with `(9 / 10) β² σ²` coefficient:
`-δ σ² (β³ + (9 / 10) β² σ² + 5 β σ⁴ + (7 / 4) σ⁶) u_t - (1 / 3) δ³ u_t³`. -/
noncomputable def printedConsLaw6FluxN3Line1 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -δ * σ p ^ 2 * (β ^ 3 + (9 / 10) * β ^ 2 * σ p ^ 2 + 5 * β * σ p ^ 4 + (7 / 4) * σ p ^ 6) *
    partialSnd u p - (1 / 3) * δ ^ 3 * partialSnd u p ^ 3

/-- Function-level definition of `printedConsLaw6FluxN3Line1`. -/
theorem printedConsLaw6FluxN3Line1_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw6FluxN3Line1 δ β σ u = fun p ↦
      -δ * σ p ^ 2 * (β ^ 3 + (9 / 10) * β ^ 2 * σ p ^ 2 + 5 * β * σ p ^ 4 + (7 / 4) * σ p ^ 6) *
        partialSnd u p - (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- Pointwise evaluation of `printedConsLaw6FluxN3Line1`. -/
@[simp] theorem printedConsLaw6FluxN3Line1_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw6FluxN3Line1 δ β σ u p =
      -δ * σ p ^ 2 * (β ^ 3 + (9 / 10) * β ^ 2 * σ p ^ 2 + 5 * β * σ p ^ 4 + (7 / 4) * σ p ^ 6) *
        partialSnd u p - (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- Second (factored) line of the `n = 3` rank-`12` flux:
`(1 / 4) δ ((β - 7 σ²) (β + σ²)³ - β⁴) u_t - (1 / 3) δ³ u_t³`. -/
noncomputable def printedConsLaw6FluxN3Line2 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 4) * δ * ((β - 7 * σ p ^ 2) * (β + σ p ^ 2) ^ 3 - β ^ 4) * partialSnd u p -
    (1 / 3) * δ ^ 3 * partialSnd u p ^ 3

/-- Function-level definition of `printedConsLaw6FluxN3Line2`. -/
theorem printedConsLaw6FluxN3Line2_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw6FluxN3Line2 δ β σ u = fun p ↦
      (1 / 4) * δ * ((β - 7 * σ p ^ 2) * (β + σ p ^ 2) ^ 3 - β ^ 4) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- Pointwise evaluation of `printedConsLaw6FluxN3Line2`. -/
@[simp] theorem printedConsLaw6FluxN3Line2_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw6FluxN3Line2 δ β σ u p =
      (1 / 4) * δ * ((β - 7 * σ p ^ 2) * (β + σ p ^ 2) ^ 3 - β ^ 4) * partialSnd u p -
        (1 / 3) * δ ^ 3 * partialSnd u p ^ 3 := by rfl

/-- There exists a smooth global PDE solution `(σ, u)` at `δ = 1, β = 1, n = 3` on `ℝ × ℝ` at which
`printedConsLaw6FluxN3Line1 1 1` and `printedConsLaw6FluxN3Line2 1 1` take distinct values. -/
theorem printedConsLaw6FluxN3Line1_ne_line2 :
    ∃ σ u : ℝ × ℝ → ℝ,
      IsConstitutiveSolOn 1 1 3 Set.univ σ u ∧
        ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ u ∧
        printedConsLaw6FluxN3Line1 1 1 σ u (0, 1) ≠
          printedConsLaw6FluxN3Line2 1 1 σ u (0, 1) := by
  refine ⟨linSolSigma 1, linSolU 1 3, ?_, contDiff_linSolSigma 1, contDiff_linSolU 1 3, ?_⟩
  · simpa using isConstitutiveSolOn_linSol one_ne_zero 3
  · simp only [printedConsLaw6FluxN3Line1_apply, printedConsLaw6FluxN3Line2_apply,
      linSolSigma, partialSnd_linSolU]
    norm_num

/-- Even at `δ = 1, β = 1, n = 3` (where `δ = δ²`), `printedConsLaw6DensityN3 1 1` paired with
`printedConsLaw6FluxN3Line1 1 1` does not satisfy `IsConservationLawOn` on `ℝ × ℝ`. -/
theorem not_isConservationLawOn_printedConsLaw6N3Line1 :
    ¬ IsConservationLawOn 2 3 1 1 3 Set.univ
      (printedConsLaw6DensityN3 1 1) (printedConsLaw6FluxN3Line1 1 1) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).add_const 1
  refine not_isConservationLawOn_of_linSol one_ne_zero 3 (by norm_num) (dy := 53 / 4)
    (dt := -193 / 20) ?_ ?_ (by norm_num)
  · exact hasDerivAt_of_eq
      (fun x ↦ by
        simp only [printedConsLaw6DensityN3_apply, linSolSigma, partialSnd_linSolU,
          Pi.add_apply, Pi.pow_apply]; ring)
      (((((((hlin.pow 3).const_mul (1 / 3 : ℝ)).add ((hlin.pow 5).const_mul (9 / 10 : ℝ))).add
        ((hlin.pow 7).const_mul (5 / 7 : ℝ))).add ((hlin.pow 9).const_mul (7 / 36 : ℝ))).add
        hlin).congr_deriv (by norm_num))
  · exact hasDerivAt_of_eq
      (fun t ↦ by
        simp only [printedConsLaw6FluxN3Line1_apply, linSolSigma, partialSnd_linSolU,
          Pi.sub_apply]; ring)
      ((((hasDerivAt_id' (1 : ℝ)).const_mul (-173 / 20 : ℝ)).sub
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (1 / 3 : ℝ))).congr_deriv (by norm_num))

/-- Printed arbitrary-`n` hypergeometric density candidate
`(β^(n+1) / (n+1)) σ - (β^(n+1) / (3(n+1))) σ ₂F₁(1/2, -n; 3/2; -σ²/β)
 + ((2n+1) / (3(n+1))) β^n σ³ ₂F₁(3/2, -n; 5/2; -σ²/β)`. -/
noncomputable def printedConsLaw6DensityFinal (β n : ℝ) (σ _u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (β ^ (n + 1) / (n + 1)) * σ p -
    (β ^ (n + 1) / (3 * (n + 1))) * σ p *
      Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-σ p ^ 2 / β) +
    ((2 * n + 1) / (3 * (n + 1))) * β ^ n * σ p ^ 3 *
      Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-σ p ^ 2 / β)

/-- Function-level definition of `printedConsLaw6DensityFinal`. -/
theorem printedConsLaw6DensityFinal_def (β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw6DensityFinal β n σ u = fun p ↦
      (β ^ (n + 1) / (n + 1)) * σ p -
        (β ^ (n + 1) / (3 * (n + 1))) * σ p *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-σ p ^ 2 / β) +
        ((2 * n + 1) / (3 * (n + 1))) * β ^ n * σ p ^ 3 *
          Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-σ p ^ 2 / β) := by rfl

/-- Pointwise evaluation of `printedConsLaw6DensityFinal`. -/
@[simp] theorem printedConsLaw6DensityFinal_apply (β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw6DensityFinal β n σ u p =
      (β ^ (n + 1) / (n + 1)) * σ p -
        (β ^ (n + 1) / (3 * (n + 1))) * σ p *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-n) (3 / 2) (-σ p ^ 2 / β) +
        ((2 * n + 1) / (3 * (n + 1))) * β ^ n * σ p ^ 3 *
          Real.ordinaryHypergeometricPfaff (3 / 2) (-n) (5 / 2) (-σ p ^ 2 / β) := by rfl

private lemma eq_of_hasDerivAt_zero_at_zero {f g f' : ℝ → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hg : ∀ x : ℝ, HasDerivAt g (f' x) x) (s : ℝ) :
    f s = g s := by
  have hd : ∀ x : ℝ, HasDerivAt (f - g) 0 x := fun x ↦
    ((hf x).sub (hg x)).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) s 0
  simp only [Pi.sub_apply, hf0, hg0, sub_self] at hconst
  exact sub_eq_zero.mp hconst

/-- At `β = 1, n = 1`, `printedConsLaw6DensityFinal 1 1` simplifies to the polynomial
`(1 / 3) σ + (4 / 9) σ³ + (3 / 10) σ⁵`. -/
theorem printedConsLaw6DensityFinal_n1_eq (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw6DensityFinal 1 1 σ u p =
      (1 / 3) * σ p + (4 / 9) * σ p ^ 3 + (3 / 10) * σ p ^ 5 := by
  have hpf1 : ∀ s : ℝ,
      s * Real.ordinaryHypergeometricPfaff (1 / 2) (-1) (3 / 2) (-s ^ 2 / 1) =
        s + (1 / 3) * s ^ 3 :=
    eq_of_hasDerivAt_zero_at_zero (by simp) (by ring)
      (fun s ↦ by
        simpa [Real.rpow_one] using hasDerivAt_sigma_mul_pfaff_half_unscaled zero_lt_one 1 s)
      (fun s ↦ ((hasDerivAt_id' s).add
        ((hasDerivAt_pow 3 s).const_mul (1 / 3 : ℝ))).congr_deriv (by ring))
  have hpf2 : ∀ s : ℝ,
      (1 / 3) * s ^ 3 * Real.ordinaryHypergeometricPfaff (3 / 2) (-1) (5 / 2) (-s ^ 2 / 1) =
        (1 / 3) * s ^ 3 + (1 / 5) * s ^ 5 :=
    eq_of_hasDerivAt_zero_at_zero (by simp) (by ring)
      (fun s ↦ by
        simpa [Real.rpow_one] using
          hasDerivAt_sigma_cube_mul_pfaff_three_halves_unscaled zero_lt_one 1 s)
      (fun s ↦ (((hasDerivAt_pow 3 s).const_mul (1 / 3 : ℝ)).add
        ((hasDerivAt_pow 5 s).const_mul (1 / 5 : ℝ))).congr_deriv (by ring))
  rw [printedConsLaw6DensityFinal_apply, Real.one_rpow, Real.one_rpow]
  linear_combination -(1 / 6 : ℝ) * hpf1 (σ p) + (3 / 2 : ℝ) * hpf2 (σ p)

/-- At `δ = 1, β = 1, n = 1`, `printedConsLaw6DensityFinal 1 1` paired with
`printedConsLaw6FluxN1 1 1` does not satisfy `IsConservationLawOn` on `ℝ × ℝ`. -/
theorem not_isConservationLawOn_printedConsLaw6Final :
    ¬ IsConservationLawOn 2 3 1 1 1 Set.univ
      (printedConsLaw6DensityFinal 1 1) (printedConsLaw6FluxN1 1 1) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).add_const 1
  refine not_isConservationLawOn_of_linSol one_ne_zero 1 (by norm_num) (dy := 19 / 6)
    (dt := -7 / 2) ?_ ?_ (by norm_num)
  · exact hasDerivAt_of_eq
      (fun x ↦ by
        rw [printedConsLaw6DensityFinal_n1_eq]
        simp only [linSolSigma, Pi.add_apply, Pi.pow_apply]; ring)
      ((((hlin.const_mul (1 / 3 : ℝ)).add ((hlin.pow 3).const_mul (4 / 9 : ℝ))).add
        ((hlin.pow 5).const_mul (3 / 10 : ℝ))).congr_deriv (by norm_num))
  · exact hasDerivAt_of_eq
      (fun t ↦ by
        simp only [printedConsLaw6FluxN1_apply, linSolSigma, partialSnd_linSolU,
          Pi.sub_apply]; ring)
      ((((hasDerivAt_id' (1 : ℝ)).const_mul (-5 / 2 : ℝ)).sub
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (1 / 3 : ℝ))).congr_deriv (by norm_num))

/-! ### 5. Conservation Law 7: `σ^8` Exponent (`n = 3`) and `u_y^4` Reading of `u_x^4` (`n = 1`) -/

/-- Rank-`13` conserved density
`T^y = σ² u (3 β³ + (27 / 2) β² σ² + 15 β σ⁴ + (21 / 4) σ⁶) σ_t - δ² σ u_t³` for `n = 3`. -/
noncomputable def printedConsLaw7DensityN3 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  σ p ^ 2 * u p *
    (3 * β ^ 3 + (27 / 2) * β ^ 2 * σ p ^ 2 + 15 * β * σ p ^ 4 + (21 / 4) * σ p ^ 6) *
    partialSnd σ p - δ ^ 2 * σ p * partialSnd u p ^ 3

/-- Function-level definition of `printedConsLaw7DensityN3`. -/
theorem printedConsLaw7DensityN3_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw7DensityN3 δ β σ u = fun p ↦
      σ p ^ 2 * u p *
        (3 * β ^ 3 + (27 / 2) * β ^ 2 * σ p ^ 2 + 15 * β * σ p ^ 4 + (21 / 4) * σ p ^ 6) *
        partialSnd σ p - δ ^ 2 * σ p * partialSnd u p ^ 3 := by rfl

/-- Pointwise evaluation of `printedConsLaw7DensityN3`. -/
@[simp] theorem printedConsLaw7DensityN3_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw7DensityN3 δ β σ u p =
      σ p ^ 2 * u p *
        (3 * β ^ 3 + (27 / 2) * β ^ 2 * σ p ^ 2 + 15 * β * σ p ^ 4 + (21 / 4) * σ p ^ 6) *
        partialSnd σ p - δ ^ 2 * σ p * partialSnd u p ^ 3 := by rfl

/-- Printed `n = 3` rank-`16` candidate flux with `(21 / 8) σ^8` in place of `(21 / 8) σ^6`
inside the `(u_t² - 2 u u_{tt})` prefactor (using `(1 / 4) δ³ u_t⁴` for the final term so that
the `σ^8` exponent discrepancy is isolated). -/
noncomputable def printedConsLaw7FluxN3Sigma8 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / δ) * σ p ^ 4 *
    ((3 / 4) * β ^ 6 + (15 / 4) * β ^ 5 * σ p ^ 2 + (129 / 16) * β ^ 4 * σ p ^ 4 +
      (75 / 8) * β ^ 3 * σ p ^ 6 + (99 / 16) * β ^ 2 * σ p ^ 8 +
      (123 / 56) * β * σ p ^ 10 + (21 / 64) * σ p ^ 12) +
    δ * σ p ^ 2 *
      ((3 / 2) * β ^ 3 + (27 / 4) * β ^ 2 * σ p ^ 2 + (15 / 2) * β * σ p ^ 4 +
        (21 / 8) * σ p ^ 8) *
      (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
    (1 / 4) * δ ^ 3 * partialSnd u p ^ 4

/-- Function-level definition of `printedConsLaw7FluxN3Sigma8`. -/
theorem printedConsLaw7FluxN3Sigma8_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw7FluxN3Sigma8 δ β σ u = fun p ↦
      -(1 / δ) * σ p ^ 4 *
        ((3 / 4) * β ^ 6 + (15 / 4) * β ^ 5 * σ p ^ 2 + (129 / 16) * β ^ 4 * σ p ^ 4 +
          (75 / 8) * β ^ 3 * σ p ^ 6 + (99 / 16) * β ^ 2 * σ p ^ 8 +
          (123 / 56) * β * σ p ^ 10 + (21 / 64) * σ p ^ 12) +
        δ * σ p ^ 2 *
          ((3 / 2) * β ^ 3 + (27 / 4) * β ^ 2 * σ p ^ 2 + (15 / 2) * β * σ p ^ 4 +
            (21 / 8) * σ p ^ 8) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
        (1 / 4) * δ ^ 3 * partialSnd u p ^ 4 := by rfl

/-- Pointwise evaluation of `printedConsLaw7FluxN3Sigma8`. -/
@[simp] theorem printedConsLaw7FluxN3Sigma8_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw7FluxN3Sigma8 δ β σ u p =
      -(1 / δ) * σ p ^ 4 *
        ((3 / 4) * β ^ 6 + (15 / 4) * β ^ 5 * σ p ^ 2 + (129 / 16) * β ^ 4 * σ p ^ 4 +
          (75 / 8) * β ^ 3 * σ p ^ 6 + (99 / 16) * β ^ 2 * σ p ^ 8 +
          (123 / 56) * β * σ p ^ 10 + (21 / 64) * σ p ^ 12) +
        δ * σ p ^ 2 *
          ((3 / 2) * β ^ 3 + (27 / 4) * β ^ 2 * σ p ^ 2 + (15 / 2) * β * σ p ^ 4 +
            (21 / 8) * σ p ^ 8) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
        (1 / 4) * δ ^ 3 * partialSnd u p ^ 4 := by rfl

private noncomputable def fluxN3Sigma8Poly (s : ℝ) : ℝ :=
  -(3 / 4 : ℝ) * s ^ 4 - (15 / 4 : ℝ) * s ^ 6 - (129 / 16 : ℝ) * s ^ 8 -
    (75 / 8 : ℝ) * s ^ 10 - (99 / 16 : ℝ) * s ^ 12 - (123 / 56 : ℝ) * s ^ 14 -
    (21 / 64 : ℝ) * s ^ 16 + (3 / 2 : ℝ) * s ^ 2 + (27 / 4 : ℝ) * s ^ 4 +
    (15 / 2 : ℝ) * s ^ 6 + (21 / 8 : ℝ) * s ^ 10 + 1 / 4

/-- At `δ = 1, β = 1, n = 3`, `printedConsLaw7DensityN3 1 1` paired with
`printedConsLaw7FluxN3Sigma8 1 1` fails `IsConservationLawOn` on `ℝ × ℝ`, as witnessed by the
smooth global solution `σ(y, t) = P₄(t)`, `u(y, t) = t y` (`P₄(t) (1 + P₄(t)²)³ = t`) at
`(1, 250)` where `P₄(250) = 2`. -/
theorem not_isConservationLawOn_printedConsLaw7N3Sigma8 :
    ¬ IsConservationLawOn 2 3 1 1 3 Set.univ
      (printedConsLaw7DensityN3 1 1) (printedConsLaw7FluxN3Sigma8 1 1) := by
  have hval : (polyPhiHomeomorph 2).symm 250 = 2 := by
    simpa only [show (2 : ℝ) * (1 + (2 : ℝ) ^ 2) ^ (2 + 1) = 250 by norm_num] using
      polyPhiInv_apply_self 2 2
  have hhd_inv : HasDerivAt (polyPhiHomeomorph 2).symm (1 / 725) 250 := by
    have h := hasDerivAt_polyPhiInv 2 2
    rw [show (2 : ℝ) * (1 + (2 : ℝ) ^ 2) ^ (2 + 1) = 250 by norm_num] at h
    exact h.congr_deriv (by simp only [polyPhiSuccDeriv]; norm_num)
  have hpoly_at : HasDerivAt fluxN3Sigma8Poly (-617898) ((polyPhiHomeomorph 2).symm 250) := by
    rw [hval]
    refine hasDerivAt_of_eq (fun s ↦ by simp only [fluxN3Sigma8Poly]; ring)
      (((((((((((((hasDerivAt_pow 4 (2 : ℝ)).const_mul (-3 / 4 : ℝ)).fun_sub
        ((hasDerivAt_pow 6 (2 : ℝ)).const_mul (15 / 4 : ℝ))).fun_sub
        ((hasDerivAt_pow 8 (2 : ℝ)).const_mul (129 / 16 : ℝ))).fun_sub
        ((hasDerivAt_pow 10 (2 : ℝ)).const_mul (75 / 8 : ℝ))).fun_sub
        ((hasDerivAt_pow 12 (2 : ℝ)).const_mul (99 / 16 : ℝ))).fun_sub
        ((hasDerivAt_pow 14 (2 : ℝ)).const_mul (123 / 56 : ℝ))).fun_sub
        ((hasDerivAt_pow 16 (2 : ℝ)).const_mul (21 / 64 : ℝ))).fun_add
        ((hasDerivAt_pow 2 (2 : ℝ)).const_mul (3 / 2 : ℝ))).fun_add
        ((hasDerivAt_pow 4 (2 : ℝ)).const_mul (27 / 4 : ℝ))).fun_add
        ((hasDerivAt_pow 6 (2 : ℝ)).const_mul (15 / 2 : ℝ))).fun_add
        ((hasDerivAt_pow 10 (2 : ℝ)).const_mul (21 / 8 : ℝ)) |>.add_const (1 / 4 : ℝ)).congr_deriv
        (by norm_num))
  refine not_isConservationLawOn_of_invTimeSol 2 (by norm_num) (1, 250) (dy := 25146 / 29)
    (dt := -617898 / 725) ?_ ?_ (by norm_num)
  · exact hasDerivAt_of_eq
      (fun x ↦ by
        simp only [printedConsLaw7DensityN3_apply, invTimeSolSigma, invTimeSolU,
          partialSnd_invTimeSolSigma, partialSnd_invTimeSolU, hval, hhd_inv.deriv,
          Pi.sub_apply]; ring)
      ((((hasDerivAt_id' (1 : ℝ)).const_mul (25320 / 29 : ℝ)).sub
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul 2)).congr_deriv (by norm_num))
  · exact hasDerivAt_of_eq
      (fun t ↦ by
        simp only [printedConsLaw7FluxN3Sigma8_apply, invTimeSolSigma, invTimeSolU,
          partialSnd_invTimeSolU, partialSnd_proj_fst, Function.comp_apply, fluxN3Sigma8Poly]; ring)
      ((hpoly_at.comp 250 hhd_inv).congr_deriv (by norm_num))

/-- Rank-`7` conserved density `T^y = σ² u (3 β + (9 / 2) σ²) σ_t - δ² σ u_t³` for `n = 1`. -/
noncomputable def printedConsLaw7DensityN1 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  σ p ^ 2 * u p * (3 * β + (9 / 2) * σ p ^ 2) * partialSnd σ p - δ ^ 2 * σ p * partialSnd u p ^ 3

/-- Function-level definition of `printedConsLaw7DensityN1`. -/
theorem printedConsLaw7DensityN1_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw7DensityN1 δ β σ u = fun p ↦
      σ p ^ 2 * u p * (3 * β + (9 / 2) * σ p ^ 2) * partialSnd σ p -
        δ ^ 2 * σ p * partialSnd u p ^ 3 := by rfl

/-- Pointwise evaluation of `printedConsLaw7DensityN1`. -/
@[simp] theorem printedConsLaw7DensityN1_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw7DensityN1 δ β σ u p =
      σ p ^ 2 * u p * (3 * β + (9 / 2) * σ p ^ 2) * partialSnd σ p -
        δ ^ 2 * σ p * partialSnd u p ^ 3 := by rfl

/-- Candidate `n = 1` rank-`8` flux obtained by reading the printed `u_x^4` term as the fourth
power of the spatial derivative `u_y^4`:
`-(1 / δ) σ⁴ ((3 / 4) β² + (5 / 4) β σ² + (9 / 16) σ⁴)
 + δ σ² ((3 / 2) β + (9 / 4) σ²) (u_t² - 2 u u_{tt}) + (1 / 4) δ³ u_y⁴`. -/
noncomputable def printedConsLaw7FluxN1Uy4 (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / δ) * σ p ^ 4 * ((3 / 4) * β ^ 2 + (5 / 4) * β * σ p ^ 2 + (9 / 16) * σ p ^ 4) +
    δ * σ p ^ 2 * ((3 / 2) * β + (9 / 4) * σ p ^ 2) *
      (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
    (1 / 4) * δ ^ 3 * partialFst u p ^ 4

/-- Function-level definition of `printedConsLaw7FluxN1Uy4`. -/
theorem printedConsLaw7FluxN1Uy4_def (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) :
    printedConsLaw7FluxN1Uy4 δ β σ u = fun p ↦
      -(1 / δ) * σ p ^ 4 * ((3 / 4) * β ^ 2 + (5 / 4) * β * σ p ^ 2 + (9 / 16) * σ p ^ 4) +
        δ * σ p ^ 2 * ((3 / 2) * β + (9 / 4) * σ p ^ 2) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
        (1 / 4) * δ ^ 3 * partialFst u p ^ 4 := by rfl

/-- Pointwise evaluation of `printedConsLaw7FluxN1Uy4`. -/
@[simp] theorem printedConsLaw7FluxN1Uy4_apply (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    printedConsLaw7FluxN1Uy4 δ β σ u p =
      -(1 / δ) * σ p ^ 4 * ((3 / 4) * β ^ 2 + (5 / 4) * β * σ p ^ 2 + (9 / 16) * σ p ^ 4) +
        δ * σ p ^ 2 * ((3 / 2) * β + (9 / 4) * σ p ^ 2) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) +
        (1 / 4) * δ ^ 3 * partialFst u p ^ 4 := by rfl

/-- Interpreting `u_x^4` as the spatial-derivative power `u_y^4` in the `n = 1` rank-`8` flux
does not form a conservation law on `ℝ × ℝ`, as witnessed by the smooth global solution
`σ(y, t) = P₄(t)`, `u(y, t) = t y` (`P₄(t) (1 + P₄(t)²) = t`) at `(0, 2)` where `P₄(2) = 1`. -/
theorem not_isConservationLawOn_printedConsLaw7N1Uy4 :
    ¬ IsConservationLawOn 2 3 1 1 1 Set.univ
      (printedConsLaw7DensityN1 1 1) (printedConsLaw7FluxN1Uy4 1 1) := by
  have hval : (polyPhiHomeomorph 0).symm 2 = 1 := by
    simpa only [show (1 : ℝ) * (1 + (1 : ℝ) ^ 2) ^ (0 + 1) = 2 by norm_num] using
      polyPhiInv_apply_self 0 1
  have hhd_inv : HasDerivAt (polyPhiHomeomorph 0).symm (1 / 4) 2 := by
    have h := hasDerivAt_polyPhiInv 0 1
    rw [show (1 : ℝ) * (1 + (1 : ℝ) ^ 2) ^ (0 + 1) = 2 by norm_num] at h
    exact h.congr_deriv (by simp only [polyPhiSuccDeriv]; norm_num)
  have hpoly_at : HasDerivAt (fun s : ℝ ↦
      -(3 / 4 : ℝ) * s ^ 4 - (5 / 4 : ℝ) * s ^ 6 - (9 / 16 : ℝ) * s ^ 8)
      (-15) ((polyPhiHomeomorph 0).symm 2) := by
    rw [hval]
    exact hasDerivAt_of_eq (fun s ↦ by ring)
      (((((hasDerivAt_pow 4 (1 : ℝ)).const_mul (-3 / 4 : ℝ)).fun_sub
        ((hasDerivAt_pow 6 (1 : ℝ)).const_mul (5 / 4 : ℝ))).fun_sub
        ((hasDerivAt_pow 8 (1 : ℝ)).const_mul (9 / 16 : ℝ))).congr_deriv (by norm_num))
  refine not_isConservationLawOn_of_invTimeSol 0 (by norm_num) (0, 2) (dy := 15 / 4)
    (dt := 17 / 4) ?_ ?_ (by norm_num)
  · exact hasDerivAt_of_eq
      (fun x ↦ by
        simp only [printedConsLaw7DensityN1_apply, invTimeSolSigma, invTimeSolU,
          partialSnd_invTimeSolSigma, partialSnd_invTimeSolU, hval, hhd_inv.deriv,
          Pi.sub_apply]; ring)
      ((((hasDerivAt_id' (0 : ℝ)).const_mul (15 / 4 : ℝ)).sub
        (hasDerivAt_pow 3 (0 : ℝ))).congr_deriv (by norm_num))
  · exact hasDerivAt_of_eq
      (fun t ↦ by
        simp only [printedConsLaw7FluxN1Uy4_apply, invTimeSolSigma, invTimeSolU,
          partialFst_invTimeSolU, partialSnd_invTimeSolU, partialSnd_proj_fst,
          Pi.add_apply, Function.comp_apply]; ring)
      (((hpoly_at.comp 2 hhd_inv).add
        ((hasDerivAt_pow 4 (2 : ℝ)).const_mul (1 / 4 : ℝ))).congr_deriv (by norm_num))

end Papers.arxiv_2409_15593
