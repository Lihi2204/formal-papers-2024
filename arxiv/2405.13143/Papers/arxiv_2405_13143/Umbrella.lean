module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, symmetry, smoothing: I", arXiv:2405.13143,
   https://arxiv.org/abs/2405.13143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13143.Defs
public import Papers.arxiv_2405_13143.KrawtchoukBounds
public import Papers.arxiv_2405_13143.KrawtchoukLower
public import Papers.arxiv_2405_13143.OdonnellZhao
public import Papers.arxiv_2405_13143.SymmetricNoise
public import Papers.arxiv_2405_13143.DistAlpha
public import Papers.arxiv_2405_13143.SmallBiasLowerBounds
public import Papers.arxiv_2405_13143.BlockProduct
public import Papers.arxiv_2405_13143.Applications
public import Papers.arxiv_2405_13143.ShiftedSymmetric
public import Papers.arxiv_2405_13143.ShiftedSymmetricApps
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pseudorandomness, Symmetry, Smoothing: I (`arXiv:2405.13143`)

Formalization of *Pseudorandomness, symmetry, smoothing: I* by Harm Derksen, Peter Ivanov,
Chin Ho Lee, and Emanuele Viola (`arXiv:2405.13143`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers.arxiv_2405_13143.Defs`: symmetric functions/distributions, XOR convolution,
  coordinatewise noise `N_ρ`, normalized Krawtchouk polynomials, uniform weight layers, and
  foundational facts (`fact:coeff-sym-fcn`, `claim:sym-close-to-bin-implies-non-sym-close`,
  `claim:bias-unif-weight`, `fact:tvd-conditioning`).
- `Papers.arxiv_2405_13143.KrawtchoukBounds`: attainable tuples (`fact:truncation`,
  `lemma:tao`), elementary symmetric polynomial inequality (`lemma:elem-sym-ineq`), and Krawtchouk
  upper bounds (`cor:bijlsv-ineq`, `prop:Harm-bound-H`, `cor:Harm-bound`).
- `Papers.arxiv_2405_13143.KrawtchoukLower`: Krasikov ratio and Krawtchouk lower bounds
  (`claim:K-lb`, `claim:sK-lb`) with sharp boundary counterexamples.
- `Papers.arxiv_2405_13143.OdonnellZhao`: even-moment and tail bounds for bounded uniformity
  (`lemma:moment`, `cor:tail-bound`), Bonami `L²`–`L¹` hypercontractivity, and O'Donnell–Zhao
  closeness to bounded uniformity without and with noise (`lemma:OZ`, `lemma:OZ-noise`).
- `Papers.arxiv_2405_13143.SymmetricNoise`: bounded uniformity / small-bias plus noise fooling
  symmetric tests (`thm:bipnvssym` Parts (i)–(ii)) and typical shifts fooling symmetric tests
  (`thm:improve-Bazzi`).
- `Papers.arxiv_2405_13143.DistAlpha`: the level-`2k` distribution `D_α` and its properties
  (`claim:krawtchouk-even`, `claim:noise-invariant`, `claim:ptwise-lb`).
- `Papers.arxiv_2405_13143.SmallBiasLowerBounds`: the O'Donnell–Zhao distinguisher
  (`claim:OZ-distinguish`) and separations against uniform and bounded uniformity
  (`thm:sbpn-vs-uniform`, `thm:sbpn-vs-k-wise`).
- `Papers.arxiv_2405_13143.BlockProduct`: block-product padding with uniform tail bits,
  Chebyshev boosting, and the two-counter `ReadOnceProgram` for threshold-of-thresholds.
- `Papers.arxiv_2405_13143.Applications`: applications to threshold-of-thresholds / read-once
  branching programs (`cor:thr-thr-const-advant`) and `AC⁰` circuits (`cor:ac0-const-advant`).
- `Papers.arxiv_2405_13143.ShiftedSymmetric`: shifted symmetric small-bias distributions
  (`thm:shifted-sym-bias`, `thm:shifted-sym-bias-special`).
- `Papers.arxiv_2405_13143.ShiftedSymmetricApps`: shifted symmetric applications
  (`cor:shifted-sym-bias-special`, `thm:sym-xor-sym-fools-any`, `claim:shifted-sym-bias-lb`).
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString Cslib.Probability.PMF

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate joint witness for `IsSymmetricFun`, `IsSymmetricDist`, `IsKWiseIndependent`,
`IsSmallBias`, and `convolve` on `BitString 4` (with non-constant symmetric `f` and nontrivial
`2`-wise uniform `distAlpha 4 1` / noise `N_{1/2}`). -/
theorem nonvacuity_symmetric_and_noise_witness :
    ∃ (f : BitString 4 → ℝ) (D : PMF (BitString 4)),
      IsSymmetricFun f ∧ (∀ x, |f x| ≤ 1) ∧ (∃ x y, f x ≠ f y) ∧
      IsSymmetricDist D ∧ IsKWiseIndependent 1 D ∧
      IsSmallBias (1 / 2) D ∧ D ≠ uniformOfFintype (BitString 4) := by
  classical
  set α : ℝ := 1 / (5 * Real.exp 1)
  have hα_pos : 0 < α := by positivity
  let f : BitString 4 → ℝ := fun x => if weight x ≤ 2 then 1 else -1
  let D : PMF (BitString 4) := distAlpha 4 1 le_rfl (by omega) α hα_pos.le le_rfl
  refine ⟨f, D, fun x y hxy => by simp [f, hxy], fun x => by simp only [f]; split_ifs <;> norm_num,
    ⟨fun _ => false, fun _ => true, by
      have h1 : weight (fun _ : Fin 4 => false) = 0 := by simp [weight]
      have h2 : weight (fun _ : Fin 4 => true) = 4 := by simp [weight]
      simp only [f, h1, h2]
      norm_num⟩,
    isSymmetricDist_distAlpha le_rfl (by omega) hα_pos.le le_rfl,
    (distAlpha_properties (n := 4) (k := 1) le_rfl (by omega) hα_pos.le le_rfl).1, ?_, ?_⟩
  · refine (distAlpha_isSmallBias_pow (n := 4) (k := 1) le_rfl (by omega) hα_pos.le le_rfl).mono ?_
    simp only [α, pow_one, Nat.cast_one, Nat.cast_ofNat]
    have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : 2 * 1 * (1 / (5 * Real.exp 1)) / 4 = 1 / (10 * Real.exp 1) := by
      field_simp [(Real.exp_pos 1).ne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  · intro hEq
    have hb := congrArg (fun P => bias P ({0, 1} : Finset (Fin 4))) hEq
    rw [bias_distAlpha le_rfl (by omega) hα_pos.le le_rfl, bias_uniformOfFintype] at hb
    have hne : ({0, 1} : Finset (Fin 4)) ≠ ∅ := by decide
    have hcard : #({0, 1} : Finset (Fin 4)) = 2 * 1 := by decide
    simp only [hne, hcard, ↓reduceIte] at hb
    have hpos : 0 < α ^ 1 * (Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ := by
      have : (0 : ℝ) < ((4 : ℕ).choose 2 : ℝ) := by norm_num [Nat.choose]
      positivity
    linarith

/-- Non-degenerate witness for `IsAttainable` on `n = 3` with distinct roots `(1, 0, -1)`. -/
theorem nonvacuity_isAttainable_witness :
    ∃ s : ℕ → ℝ, IsAttainable 3 s ∧ s 1 = 0 ∧ s 2 = -(1 / 3 : ℝ) ∧ s 3 = 0 := by
  let s : ℕ → ℝ := fun k => match k with | 0 => 1 | 2 => -(1 / 3 : ℝ) | _ => 0
  let y : Fin 3 → ℝ := ![1, 0, -1]
  refine ⟨s, ⟨rfl, y, fun k hk => ?_⟩, rfl, rfl, rfl⟩
  rcases k with _ | _ | _ | _ | k
  · have hpc : (univ : Finset (Fin 3)).powersetCard 0 = {∅} := by decide
    rw [hpc]; simp [s]
  · have hpc : (univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
    rw [hpc]
    have hsum : ∑ S ∈ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))), ∏ i ∈ S, y i =
        y 0 + y 1 + y 2 := by
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp only [prod_singleton]; ring
    rw [hsum]; simp only [s, y]; norm_num
  · have hpc : (univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
    rw [hpc]
    have hsum : ∑ S ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))), ∏ i ∈ S, y i =
        y 0 * y 1 + y 0 * y 2 + y 1 * y 2 := by
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton,
        prod_pair (by decide), prod_pair (by decide), prod_pair (by decide)]
      ring
    rw [hsum]; simp only [s, y, Nat.choose]; norm_num
  · have hpc : (univ : Finset (Fin 3)).powersetCard 3 = {univ} := by decide
    rw [hpc, sum_singleton, Fin.prod_univ_three]
    simp only [s, y]; norm_num
  · omega

end Papers.arxiv_2405_13143
