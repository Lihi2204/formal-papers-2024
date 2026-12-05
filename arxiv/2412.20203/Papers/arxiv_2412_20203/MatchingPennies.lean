module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Christos H. Papadimitriou, Georgios Piliouras, Bary S. R. Pradelski, "No-regret learning in
   harmonic games: Extrapolation in the face of conflicting interests", arXiv:2412.20203 (v1),
   https://arxiv.org/abs/2412.20203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20203.Defs
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.GameTheory.ReplicatorDynamics
public import PaperLib.Analysis.SpecialFunctions.Softmax

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Pennies: Harmonic Structure, Invariants, and Vanilla FTRL Divergence

Formalization of the Matching Pennies analysis from Legacci, Mertikopoulos, Papadimitriou,
Piliouras, and Pradelski (2024), *"No-regret learning in harmonic games: Extrapolation in the
face of conflicting interests"* (`arXiv:2412.20203v1`), built on canonical
`GameTheory.matchingPenniesPayoff`, `GameTheory.matchingPenniesMatrix`, and
`GameTheory.replicatorParamField`.

## Main declarations

- **Canonical link (`unitSquare`, `mpMixedProfile`, `mpReducedPayoffField`)**: 1D `[0, 1]^2`
  parameterization of mixed profiles in `strategySpace (fun _ : Fin 2 ↦ Fin 2)`, exact
  formulas for `playerPayoffField` and `mixedPayoffVec` of `GameTheory.matchingPenniesPayoff`,
  and the inner-product identity connecting them to
  `mpReducedPayoffField p = ![4 * p 1 - 2, 2 - 4 * p 0]`.
- **Harmonicity, zero-sum, strategic center, unique NE**: proofs that
  `GameTheory.matchingPenniesPayoff` is two-player zero-sum (matching
  `GameTheory.zeroSumPayoff GameTheory.matchingPenniesMatrix`), uniformly harmonic
  (`IsUniformHarmonic`), has strategic center `((2, 2), mpCenter)` (and `((1, 1), mpCenter)`),
  and has `mpCenter` as its unique `IsStrategyMixedNE` (via
  `GameTheory.isMixedNashEquilibrium_matchingPennies_iff`).
- **Continuous-time invariants (`mpEuclideanDist`, `mpCircularOrbit`, `mpEntropicEnergy`,
  `mpProductInvariant`)**: constancy of the Euclidean distance `((x 0 - 1/2)^2 + (x 1 - 1/2)^2)/2`
  along the continuous-time ODE `x' = mpReducedPayoffField x`, closed-form periodic circular
  orbits inside `[0, 1]^2`, and constancy of both `mpEntropicEnergy` and `mpProductInvariant`
  along Matching Pennies replicator and logit-FTRL trajectories (`eq:energy-special`).
- **Discrete-time vanilla Euclidean FTRL spiral (`clamp01`, `mpEuclMirror`, `mpVanillaFtrlDual`,
  `mpVanillaFtrlPrimal`, `mpProjectedAscent`)**: exact `argmax` characterization of `clamp01`
  and `mpEuclMirror`, interior geometric growth `D_{n+1} = (1 + 16 * η^2) * D_n`, finite-time
  exit from `[0, 1]^2` for all `η > 0` and `x₀ ≠ (1/2, 1/2)`, Fenchel-coupling monotonicity
  bounding `mpVanillaFtrlPrimal` away from `(1/2, 1/2)` forever, and concrete non-terminating
  boundary cycles of best responses for `η = 1 / 2`.

## Source correspondence

- `Body/Dynamics.tex:153-163` (`eq:energy-special`): `mpEntropicEnergy`, `mpProductInvariant`,
  `mpEntropicEnergy_eq_const_of_replicator`, `mpProductInvariant_eq_const_of_replicator`,
  `mpEntropicEnergy_eq_const_of_logit_ftrl`, `mpProductInvariant_eq_const_of_logit_ftrl`.
- `Body/Algorithms.tex:45-58`: `mpMixedProfile`, `mpReducedPayoffField`,
  `isUniformHarmonic_matchingPennies`, `isStrategicCenter_matchingPennies`,
  `isStrategyMixedNE_matchingPennies_iff`, `mpEuclideanDist_eq_const_of_ode`,
  `mpCircularOrbit`, `mpVanillaFtrlPrimal_succ_of_mem_unitSquare`,
  `exists_mpVanillaFtrlDual_not_mem_unitSquare`, `mpEuclideanDist_mpVanillaFtrlPrimal_ge`,
  `mpProjectedAscent_cycle_four`, `mpVanillaFtrlPrimal_half_boundary_cycle`.
-/

public section

noncomputable section

open Finset Function Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2412_20203

section CanonicalLink

/-- Reduced strategy domain `[0, 1]^2` for Matching Pennies, where `p i` is player `i`'s
probability of choosing action `0`. -/
@[expose] def unitSquare : Set (Fin 2 → ℝ) :=
  {p | ∀ i : Fin 2, p i ∈ Set.Icc (0 : ℝ) 1}

/-- Unfolding formula for `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {p : Fin 2 → ℝ | ∀ i : Fin 2, p i ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare_iff {p : Fin 2 → ℝ} :
    p ∈ unitSquare ↔ ∀ i : Fin 2, p i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Reduced uniform center `(1 / 2, 1 / 2)` in `[0, 1]^2`. -/
@[expose] def mpReducedCenter : Fin 2 → ℝ :=
  fun _ ↦ 1 / 2

/-- Coordinate evaluation of `mpReducedCenter`. -/
@[simp]
theorem mpReducedCenter_apply (i : Fin 2) : mpReducedCenter i = 1 / 2 :=
  rfl

/-- `mpReducedCenter` lies in `unitSquare`. -/
theorem mpReducedCenter_mem_unitSquare : mpReducedCenter ∈ unitSquare :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- Embedding of `p : Fin 2 → ℝ` into `StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)` sending player `i`
to `(p i, 1 - p i)`. -/
@[expose] def mpMixedProfile (p : Fin 2 → ℝ) :
    StrategyAmbient (fun _ : Fin 2 ↦ Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ WithLp.toLp 2 ![p i, 1 - p i]

/-- Player `i`'s probability on action `0` under `mpMixedProfile p`. -/
@[simp]
theorem mpMixedProfile_apply_zero (p : Fin 2 → ℝ) (i : Fin 2) :
    mpMixedProfile p i 0 = p i :=
  rfl

/-- Player `i`'s probability on action `1` under `mpMixedProfile p`. -/
@[simp]
theorem mpMixedProfile_apply_one (p : Fin 2 → ℝ) (i : Fin 2) :
    mpMixedProfile p i 1 = 1 - p i :=
  rfl

/-- Injectivity of `mpMixedProfile`. -/
theorem mpMixedProfile_injective : Function.Injective mpMixedProfile := by
  intro p q hpq
  ext i
  exact congrArg (fun z : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2) ↦ z i 0) hpq

/-- `mpMixedProfile p` lies in `strategySpace` iff `p ∈ unitSquare`. -/
theorem mpMixedProfile_mem_strategySpace_iff (p : Fin 2 → ℝ) :
    mpMixedProfile p ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2) ↔ p ∈ unitSquare := by
  simp only [mem_strategySpace_iff, mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two,
    mpMixedProfile_apply_zero, mpMixedProfile_apply_one, add_sub_cancel, and_true,
    mem_unitSquare_iff, Set.mem_Icc]
  constructor <;> rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `mpMixedProfile p` lies in `strategySpaceInt` iff `p i ∈ (0, 1)` for `i = 0, 1`. -/
theorem mpMixedProfile_mem_strategySpaceInt_iff (p : Fin 2 → ℝ) :
    mpMixedProfile p ∈ strategySpaceInt (fun _ : Fin 2 ↦ Fin 2) ↔
      ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [mem_strategySpaceInt_iff, mem_simplexInt_iff, mem_simplexSet_iff,
    Fin.forall_fin_two, Fin.sum_univ_two, mpMixedProfile_apply_zero,
    mpMixedProfile_apply_one, add_sub_cancel, and_true, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨_, h00, h01⟩, ⟨_, h10, h11⟩⟩
    exact ⟨⟨h00, by linarith⟩, ⟨h10, by linarith⟩⟩
  · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
    exact ⟨⟨⟨h00.le, by linarith⟩, h00, by linarith⟩,
      ⟨⟨h10.le, by linarith⟩, h10, by linarith⟩⟩

/-- Every strategy profile in `strategySpace (fun _ : Fin 2 ↦ Fin 2)` equals `mpMixedProfile`
at its action-`0` weights. -/
theorem eq_mpMixedProfile_of_mem_strategySpace {x : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hx : x ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2)) :
    x = mpMixedProfile (fun i ↦ x i 0) := by
  ext i a
  have hsum : x i 0 + x i 1 = 1 := by simpa [Fin.sum_univ_two] using (hx i).2
  fin_cases a
  · rfl
  · change x i 1 = mpMixedProfile (fun i ↦ x i 0) i 1
    simp only [mpMixedProfile_apply_one]
    linarith

/-- Uniform mixed equilibrium `mpCenter` in `StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)`. -/
@[expose] def mpCenter : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2) :=
  mpMixedProfile mpReducedCenter

/-- Every coordinate of `mpCenter` equals `1 / 2`. -/
@[simp]
theorem mpCenter_apply (i a : Fin 2) : mpCenter i a = 1 / 2 := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> norm_num [mpCenter]

/-- `mpCenter` lies in `strategySpaceInt (fun _ : Fin 2 ↦ Fin 2)`. -/
theorem mpCenter_mem_strategySpaceInt :
    mpCenter ∈ strategySpaceInt (fun _ : Fin 2 ↦ Fin 2) :=
  (mpMixedProfile_mem_strategySpaceInt_iff mpReducedCenter).mpr fun _ ↦
    ⟨by norm_num, by norm_num⟩

/-- `mpCenter` lies in `strategySpace (fun _ : Fin 2 ↦ Fin 2)`. -/
theorem mpCenter_mem_strategySpace :
    mpCenter ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2) :=
  strategySpaceInt_subset_strategySpace _ mpCenter_mem_strategySpaceInt

/-- `mpCenter` equals `normalizedMeasureVec` of `uniformMeasure`. -/
theorem mpCenter_eq_normalizedMeasureVec :
    mpCenter = normalizedMeasureVec (uniformMeasure (fun _ : Fin 2 ↦ Fin 2)) := by
  ext i a
  have hm : measureMass (uniformMeasure (fun _ : Fin 2 ↦ Fin 2)) i = 2 := by
    rw [measureMass_def, Fin.sum_univ_two]
    change (1 : ℝ) + 1 = 2
    norm_num
  rw [mpCenter_apply, normalizedMeasureVec_apply, hm]
  rfl

/-- `stdSimplexProfile` of `mpCenter` is the uniform barycenter profile. -/
theorem stdSimplexProfile_mpCenter :
    stdSimplexProfile mpCenter_mem_strategySpace =
      fun _ ↦ Convexity.StdSimplex.barycenter := by
  ext i a
  simp [Convexity.StdSimplex.weights_barycenter_apply]

/-- Reduced 1D Matching Pennies payoff vector field
`v(x₁, x₂) = (4 x₂ - 2, 2 - 4 x₁)` (`Body/Algorithms.tex:47`). -/
@[expose] def mpReducedPayoffField (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![4 * p 1 - 2, 2 - 4 * p 0]

/-- Unfolding formula for `mpReducedPayoffField`. -/
theorem mpReducedPayoffField_def (p : Fin 2 → ℝ) :
    mpReducedPayoffField p = ![4 * p 1 - 2, 2 - 4 * p 0] :=
  rfl

/-- Player `0`'s reduced payoff field coordinate `4 * p 1 - 2`. -/
@[simp]
theorem mpReducedPayoffField_zero (p : Fin 2 → ℝ) :
    mpReducedPayoffField p 0 = 4 * p 1 - 2 :=
  rfl

/-- Player `1`'s reduced payoff field coordinate `2 - 4 * p 0`. -/
@[simp]
theorem mpReducedPayoffField_one (p : Fin 2 → ℝ) :
    mpReducedPayoffField p 1 = 2 - 4 * p 0 :=
  rfl

/-- `mpReducedPayoffField` vanishes at `mpReducedCenter`. -/
theorem mpReducedPayoffField_mpReducedCenter :
    mpReducedPayoffField mpReducedCenter = 0 := by
  ext i; fin_cases i <;> simp <;> norm_num

/-- Orthogonality of `mpReducedPayoffField p` to `p - mpReducedCenter`. -/
theorem mpReducedPayoffField_perp (p : Fin 2 → ℝ) :
    ∑ i : Fin 2, mpReducedPayoffField p i * (p i - 1 / 2) = 0 := by
  simp only [Fin.sum_univ_two, mpReducedPayoffField_zero, mpReducedPayoffField_one]
  ring

private lemma sum_fin_two_fun (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ a : Fin 2 → Fin 2, f a = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun a ↦ (a 0, a 1)
      invFun := fun q ↦ ![q.1, q.2]
      left_inv := fun a ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun q ↦ f ![q.1, q.2]) (fun a ↦ by
    congr 1; ext i; fin_cases i <;> rfl)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Player `0`, action `0` entry of `playerPayoffField GameTheory.matchingPenniesPayoff`. -/
theorem playerPayoffField_matchingPennies_zero_zero (p : Fin 2 → ℝ) :
    playerPayoffField GameTheory.matchingPenniesPayoff 0 (mpMixedProfile p) 0 =
      2 * p 1 - 1 := by
  rw [playerPayoffField_apply, GameTheory.multilinearPayoff_apply, sum_fin_two_fun]
  simp [Fin.prod_univ_two, GameTheory.matchingPenniesPayoff_zero]
  ring

/-- Player `0`, action `1` entry of `playerPayoffField GameTheory.matchingPenniesPayoff`. -/
theorem playerPayoffField_matchingPennies_zero_one (p : Fin 2 → ℝ) :
    playerPayoffField GameTheory.matchingPenniesPayoff 0 (mpMixedProfile p) 1 =
      1 - 2 * p 1 := by
  rw [playerPayoffField_apply, GameTheory.multilinearPayoff_apply, sum_fin_two_fun]
  simp [Fin.prod_univ_two, GameTheory.matchingPenniesPayoff_zero]
  ring

/-- Player `1`, action `0` entry of `playerPayoffField GameTheory.matchingPenniesPayoff`. -/
theorem playerPayoffField_matchingPennies_one_zero (p : Fin 2 → ℝ) :
    playerPayoffField GameTheory.matchingPenniesPayoff 1 (mpMixedProfile p) 0 =
      1 - 2 * p 0 := by
  rw [playerPayoffField_apply, GameTheory.multilinearPayoff_apply, sum_fin_two_fun]
  simp [Fin.prod_univ_two, GameTheory.matchingPenniesPayoff_one]
  ring

/-- Player `1`, action `1` entry of `playerPayoffField GameTheory.matchingPenniesPayoff`. -/
theorem playerPayoffField_matchingPennies_one_one (p : Fin 2 → ℝ) :
    playerPayoffField GameTheory.matchingPenniesPayoff 1 (mpMixedProfile p) 1 =
      2 * p 0 - 1 := by
  rw [playerPayoffField_apply, GameTheory.multilinearPayoff_apply, sum_fin_two_fun]
  simp [Fin.prod_univ_two, GameTheory.matchingPenniesPayoff_one]
  ring

/-- Action-difference identity `v_{i,0} - v_{i,1} = mpReducedPayoffField p i`. -/
theorem playerPayoffField_matchingPennies_diff_eq (p : Fin 2 → ℝ) (i : Fin 2) :
    playerPayoffField GameTheory.matchingPenniesPayoff i (mpMixedProfile p) 0 -
        playerPayoffField GameTheory.matchingPenniesPayoff i (mpMixedProfile p) 1 =
      mpReducedPayoffField p i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [playerPayoffField_matchingPennies_zero_zero,
      playerPayoffField_matchingPennies_zero_one, mpReducedPayoffField_zero]
    ring
  · rw [playerPayoffField_matchingPennies_one_zero,
      playerPayoffField_matchingPennies_one_one, mpReducedPayoffField_one]
    ring

/-- The two coordinates of `playerPayoffField GameTheory.matchingPenniesPayoff i x` sum to `0`
for every `x ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2)`. -/
theorem playerPayoffField_matchingPennies_sum_eq_zero
    {x : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hx : x ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2)) (i : Fin 2) :
    playerPayoffField GameTheory.matchingPenniesPayoff i x 0 +
        playerPayoffField GameTheory.matchingPenniesPayoff i x 1 = 0 := by
  rw [eq_mpMixedProfile_of_mem_strategySpace hx]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [playerPayoffField_matchingPennies_zero_zero,
      playerPayoffField_matchingPennies_zero_one]
    ring
  · rw [playerPayoffField_matchingPennies_one_zero,
      playerPayoffField_matchingPennies_one_one]
    ring

/-- Closed-form expected payoff of player `0` on `mpMixedProfile p`. -/
theorem mixedPayoffVec_matchingPennies_zero (p : Fin 2 → ℝ) :
    mixedPayoffVec GameTheory.matchingPenniesPayoff 0 (mpMixedProfile p) =
      (4 * p 1 - 2) * p 0 + (1 - 2 * p 1) := by
  rw [mixedPayoffVec_eq_inner_payoffField, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mpMixedProfile_apply_zero,
    mpMixedProfile_apply_one, playerPayoffField_matchingPennies_zero_zero,
    playerPayoffField_matchingPennies_zero_one]
  ring

/-- Closed-form expected payoff of player `1` on `mpMixedProfile p`. -/
theorem mixedPayoffVec_matchingPennies_one (p : Fin 2 → ℝ) :
    mixedPayoffVec GameTheory.matchingPenniesPayoff 1 (mpMixedProfile p) =
      (2 - 4 * p 0) * p 1 + (2 * p 0 - 1) := by
  rw [mixedPayoffVec_eq_inner_payoffField, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mpMixedProfile_apply_zero,
    mpMixedProfile_apply_one, playerPayoffField_matchingPennies_one_zero,
    playerPayoffField_matchingPennies_one_one]
  ring

/-- Inner-product equivalence between the full payoff field and `mpReducedPayoffField`. -/
theorem inner_playerPayoffField_matchingPennies_mpMixedProfile (p q : Fin 2 → ℝ) (i : Fin 2) :
    ⟪playerPayoffField GameTheory.matchingPenniesPayoff i (mpMixedProfile p),
        mpMixedProfile q i - mpMixedProfile p i⟫_ℝ =
      mpReducedPayoffField p i * (q i - p i) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    mpMixedProfile_apply_zero, mpMixedProfile_apply_one]
  rw [← playerPayoffField_matchingPennies_diff_eq p i]
  ring

end CanonicalLink

section HarmonicAndEquilibrium

/-- `GameTheory.matchingPenniesPayoff` is strictly zero-sum on every pure action profile. -/
theorem matchingPenniesPayoff_zeroSum (a : Fin 2 → Fin 2) :
    GameTheory.matchingPenniesPayoff 0 a + GameTheory.matchingPenniesPayoff 1 a = 0 := by
  simp only [GameTheory.matchingPenniesPayoff_zero, GameTheory.matchingPenniesPayoff_one]
  split_ifs <;> ring

/-- Canonical link between `GameTheory.matchingPenniesPayoff` and
`GameTheory.zeroSumPayoff GameTheory.matchingPenniesMatrix`. -/
theorem matchingPenniesPayoff_eq_zeroSumPayoff_matchingPenniesMatrix
    (i : Fin 2) (a : Fin 2 → Fin 2) :
    GameTheory.matchingPenniesPayoff i a =
      GameTheory.zeroSumPayoff GameTheory.matchingPenniesMatrix i
        (GameTheory.twoPlayerProfile (a 0) (a 1)) :=
  (GameTheory.zeroSumPayoff_matchingPenniesMatrix_twoPlayerProfile i a).symm

/-- Mixed expected payoffs of `GameTheory.matchingPenniesPayoff` sum to `0` everywhere. -/
theorem mixedPayoffVec_matchingPennies_zeroSum
    (x : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)) :
    mixedPayoffVec GameTheory.matchingPenniesPayoff 0 x +
      mixedPayoffVec GameTheory.matchingPenniesPayoff 1 x = 0 := by
  simp only [mixedPayoffVec_def, GameTheory.multilinearPayoff_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← mul_add, matchingPenniesPayoff_zeroSum a, mul_zero]

/-- `GameTheory.matchingPenniesPayoff` is a uniformly harmonic game (`IsUniformHarmonic`). -/
theorem isUniformHarmonic_matchingPennies :
    IsUniformHarmonic GameTheory.matchingPenniesPayoff := by
  rw [isUniformHarmonic_iff]
  intro a
  have ha : a = ![a 0, a 1] := by ext j; fin_cases j <;> rfl
  have h0 : a 0 = 0 ∨ a 0 = 1 := by omega
  have h1 : a 1 = 0 ∨ a 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    · rw [ha, h0, h1]
      simp [Fin.sum_univ_two, GameTheory.matchingPenniesPayoff_zero,
        GameTheory.matchingPenniesPayoff_one]

/-- `GameTheory.matchingPenniesPayoff` is a harmonic game (`IsHarmonic`). -/
theorem isHarmonic_matchingPennies :
    IsHarmonic GameTheory.matchingPenniesPayoff :=
  isUniformHarmonic_matchingPennies.isHarmonic

/-- `((fun _ ↦ 2), mpCenter)` is a strategic center of `GameTheory.matchingPenniesPayoff`. -/
theorem isStrategicCenter_matchingPennies :
    IsStrategicCenter GameTheory.matchingPenniesPayoff (fun _ ↦ 2) mpCenter := by
  refine ⟨fun _ ↦ by norm_num, mpCenter_mem_strategySpaceInt, fun x hx ↦ ?_⟩
  rw [eq_mpMixedProfile_of_mem_strategySpace hx, Fin.sum_univ_two, mpCenter]
  have h0 := inner_playerPayoffField_matchingPennies_mpMixedProfile
    (fun i ↦ x i 0) mpReducedCenter 0
  have h1 := inner_playerPayoffField_matchingPennies_mpMixedProfile
    (fun i ↦ x i 0) mpReducedCenter 1
  have hs0 : ⟪playerPayoffField GameTheory.matchingPenniesPayoff 0
        (mpMixedProfile fun i ↦ x i 0),
      mpMixedProfile (fun i ↦ x i 0) 0 - mpMixedProfile mpReducedCenter 0⟫_ℝ =
      -(mpReducedPayoffField (fun i ↦ x i 0) 0 * (mpReducedCenter 0 - x 0 0)) := by
    rw [← neg_sub (mpMixedProfile mpReducedCenter 0), inner_neg_right, h0]
  have hs1 : ⟪playerPayoffField GameTheory.matchingPenniesPayoff 1
        (mpMixedProfile fun i ↦ x i 0),
      mpMixedProfile (fun i ↦ x i 0) 1 - mpMixedProfile mpReducedCenter 1⟫_ℝ =
      -(mpReducedPayoffField (fun i ↦ x i 0) 1 * (mpReducedCenter 1 - x 1 0)) := by
    rw [← neg_sub (mpMixedProfile mpReducedCenter 1), inner_neg_right, h1]
  rw [hs0, hs1]
  have hperp := mpReducedPayoffField_perp (fun i ↦ x i 0)
  simp only [Fin.sum_univ_two, mpReducedCenter_apply] at hperp ⊢
  linarith

/-- Normalized strategic center `((fun _ ↦ 1), mpCenter)` of `GameTheory.matchingPenniesPayoff`. -/
theorem isStrategicCenter_matchingPennies_one :
    IsStrategicCenter GameTheory.matchingPenniesPayoff (fun _ ↦ 1) mpCenter := by
  refine ⟨fun _ ↦ one_pos, mpCenter_mem_strategySpaceInt, fun x hx ↦ ?_⟩
  have h2 := isStrategicCenter_matchingPennies.2.2 x hx
  simp only [Fin.sum_univ_two] at h2 ⊢
  linarith

/-- `mpCenter` is the unique mixed Nash equilibrium of `GameTheory.matchingPenniesPayoff` on
`strategySpace` (bridged to `GameTheory.isMixedNashEquilibrium_matchingPennies_iff`). -/
theorem isStrategyMixedNE_matchingPennies_iff
    (x : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)) :
    IsStrategyMixedNE GameTheory.matchingPenniesPayoff x ↔ x = mpCenter := by
  constructor
  · intro hx
    have hmem : x ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2) := hx.1
    have hne := (isStrategyMixedNE_iff_isMixedNashEquilibrium
      GameTheory.matchingPenniesPayoff hmem).mp hx
    have hbar := (GameTheory.isMixedNashEquilibrium_matchingPennies_iff
      (stdSimplexProfile hmem)).mp hne
    ext i a
    have hwa := congrArg (fun σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) ↦ (σ i).weights a) hbar
    simpa [stdSimplexProfile_weights, Convexity.StdSimplex.weights_barycenter_apply,
      mpCenter_apply] using hwa
  · rintro rfl
    rw [isStrategyMixedNE_iff_isMixedNashEquilibrium _ mpCenter_mem_strategySpace,
      stdSimplexProfile_mpCenter]
    exact GameTheory.isMixedNashEquilibrium_barycenter_matchingPennies

/-- Existence and uniqueness of `IsStrategyMixedNE GameTheory.matchingPenniesPayoff`. -/
theorem existsUnique_isStrategyMixedNE_matchingPennies :
    ∃! x : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2),
      IsStrategyMixedNE GameTheory.matchingPenniesPayoff x :=
  ⟨mpCenter, (isStrategyMixedNE_matchingPennies_iff mpCenter).mpr rfl,
    fun _ hx ↦ (isStrategyMixedNE_matchingPennies_iff _).mp hx⟩

/-- Reduced 1D characterization: `mpMixedProfile p` is a mixed NE iff `p = mpReducedCenter`. -/
theorem isStrategyMixedNE_matchingPennies_mpMixedProfile_iff (p : Fin 2 → ℝ) :
    IsStrategyMixedNE GameTheory.matchingPenniesPayoff (mpMixedProfile p) ↔
      p = mpReducedCenter := by
  rw [isStrategyMixedNE_matchingPennies_iff]
  exact mpMixedProfile_injective.eq_iff

end HarmonicAndEquilibrium

section ContinuousInvariants

/-- Squared Euclidean half-distance `D(p) = ((p 0 - 1/2)^2 + (p 1 - 1/2)^2) / 2` to
`mpReducedCenter` (`Body/Algorithms.tex:48`). -/
@[expose] def mpEuclideanDist (p : Fin 2 → ℝ) : ℝ :=
  ((p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2) / 2

/-- Unfolding formula for `mpEuclideanDist`. -/
theorem mpEuclideanDist_def (p : Fin 2 → ℝ) :
    mpEuclideanDist p = ((p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2) / 2 :=
  rfl

/-- `mpEuclideanDist p` is nonnegative. -/
theorem mpEuclideanDist_nonneg (p : Fin 2 → ℝ) : 0 ≤ mpEuclideanDist p := by
  rw [mpEuclideanDist_def]; positivity

/-- `mpEuclideanDist p = 0` iff `p = mpReducedCenter`. -/
theorem mpEuclideanDist_eq_zero_iff (p : Fin 2 → ℝ) :
    mpEuclideanDist p = 0 ↔ p = mpReducedCenter := by
  rw [mpEuclideanDist_def]
  constructor
  · intro h
    have h0 : p 0 - 1 / 2 = 0 := by nlinarith [sq_nonneg (p 1 - 1 / 2)]
    have h1 : p 1 - 1 / 2 = 0 := by nlinarith [sq_nonneg (p 0 - 1 / 2)]
    ext i; fin_cases i <;> simp [mpReducedCenter] <;> linarith
  · rintro rfl; simp

/-- Every `p ∈ unitSquare` has `mpEuclideanDist p ≤ 1 / 4`. -/
theorem mpEuclideanDist_le_one_fourth_of_mem_unitSquare {p : Fin 2 → ℝ}
    (hp : p ∈ unitSquare) : mpEuclideanDist p ≤ 1 / 4 := by
  have h0 : (p 0 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [(hp 0).1, (hp 0).2]
  have h1 : (p 1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [(hp 1).1, (hp 1).2]
  rw [mpEuclideanDist_def]
  linarith

/-- Any point with a coordinate in `{0, 1}` satisfies `1 / 8 ≤ mpEuclideanDist p`. -/
theorem mpEuclideanDist_ge_one_eighth_of_boundary {p : Fin 2 → ℝ}
    (hb : ∃ i : Fin 2, p i = 0 ∨ p i = 1) : 1 / 8 ≤ mpEuclideanDist p := by
  obtain ⟨i, hi⟩ := hb
  rw [mpEuclideanDist_def]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases hi with h | h <;> rw [h] <;>
    nlinarith [sq_nonneg (p 0 - 1 / 2), sq_nonneg (p 1 - 1 / 2)]

/-- Along any differentiable trajectory solving `x₁' = 4 x₂ - 2`, `x₂' = 2 - 4 x₁`, the
Euclidean distance `mpEuclideanDist (x t)` has derivative `0` (`Body/Algorithms.tex:46`). -/
theorem hasDerivAt_mpEuclideanDist_eq_zero {x : ℝ → Fin 2 → ℝ} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ x s 0) (4 * x t 1 - 2) t)
    (h1 : HasDerivAt (fun s ↦ x s 1) (2 - 4 * x t 0) t) :
    HasDerivAt (fun s ↦ mpEuclideanDist (x s)) 0 t := by
  have hd0 := (h0.sub_const (1 / 2 : ℝ)).pow 2
  have hd1 := (h1.sub_const (1 / 2 : ℝ)).pow 2
  have hsum := (hd0.add hd1).div_const (2 : ℝ)
  have hval : (↑(2 : ℕ) * (x t 0 - 1 / 2) ^ (2 - 1) * (4 * x t 1 - 2) +
      ↑(2 : ℕ) * (x t 1 - 1 / 2) ^ (2 - 1) * (2 - 4 * x t 0)) / 2 = 0 := by
    norm_num; ring
  convert hsum using 1
  · ext s; simp [mpEuclideanDist_def]
  · exact hval.symm

/-- `mpEuclideanDist (x t)` is constant along any global solution of
`x' = mpReducedPayoffField x`. -/
theorem mpEuclideanDist_eq_const_of_ode {x : ℝ → Fin 2 → ℝ}
    (hode : ∀ t, HasDerivAt (fun s ↦ x s 0) (4 * x t 1 - 2) t ∧
      HasDerivAt (fun s ↦ x s 1) (2 - 4 * x t 0) t) (t : ℝ) :
    mpEuclideanDist (x t) = mpEuclideanDist (x 0) := by
  have hderiv : ∀ s, HasDerivAt (fun r ↦ mpEuclideanDist (x r)) 0 s :=
    fun s ↦ hasDerivAt_mpEuclideanDist_eq_zero (hode s).1 (hode s).2
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Closed-form circular periodic orbit of continuous-time Euclidean FTRL in Matching Pennies. -/
@[expose] def mpCircularOrbit (p₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![1 / 2 + (p₀ 0 - 1 / 2) * Real.cos (4 * t) + (p₀ 1 - 1 / 2) * Real.sin (4 * t),
    1 / 2 - (p₀ 0 - 1 / 2) * Real.sin (4 * t) + (p₀ 1 - 1 / 2) * Real.cos (4 * t)]

/-- At `t = 0`, `mpCircularOrbit p₀ 0 = p₀`. -/
@[simp]
theorem mpCircularOrbit_zero (p₀ : Fin 2 → ℝ) : mpCircularOrbit p₀ 0 = p₀ := by
  ext i; fin_cases i <;> simp [mpCircularOrbit]

/-- `mpCircularOrbit p₀` solves `x' = mpReducedPayoffField x` at every `t : ℝ`. -/
theorem hasDerivAt_mpCircularOrbit (p₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ mpCircularOrbit p₀ s 0) (4 * mpCircularOrbit p₀ t 1 - 2) t ∧
      HasDerivAt (fun s ↦ mpCircularOrbit p₀ s 1) (2 - 4 * mpCircularOrbit p₀ t 0) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (4 * s)) (-Real.sin (4 * t) * 4) t :=
    (Real.hasDerivAt_cos (4 * t)).comp t hlin
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (4 * s)) (Real.cos (4 * t) * 4) t :=
    (Real.hasDerivAt_sin (4 * t)).comp t hlin
  constructor
  · have h := ((hcos.const_mul (p₀ 0 - 1 / 2)).const_add (1 / 2 : ℝ)).add
      (hsin.const_mul (p₀ 1 - 1 / 2))
    convert h using 1
    · ext s; simp [mpCircularOrbit, add_assoc]
    · simp only [mpCircularOrbit, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · have h := ((hsin.const_mul (p₀ 0 - 1 / 2)).const_sub (1 / 2 : ℝ)).add
      (hcos.const_mul (p₀ 1 - 1 / 2))
    convert h using 1
    · ext s; simp [mpCircularOrbit]
    · simp only [mpCircularOrbit, Matrix.cons_val_zero]; ring

/-- `mpCircularOrbit p₀` preserves `mpEuclideanDist` for all `t : ℝ`. -/
theorem mpEuclideanDist_mpCircularOrbit (p₀ : Fin 2 → ℝ) (t : ℝ) :
    mpEuclideanDist (mpCircularOrbit p₀ t) = mpEuclideanDist p₀ :=
  (mpEuclideanDist_eq_const_of_ode (hasDerivAt_mpCircularOrbit p₀) t).trans
    (by rw [mpCircularOrbit_zero])

/-- `mpCircularOrbit p₀` is periodic with period `Real.pi / 2`. -/
theorem mpCircularOrbit_periodic (p₀ : Fin 2 → ℝ) (t : ℝ) :
    mpCircularOrbit p₀ (t + Real.pi / 2) = mpCircularOrbit p₀ t := by
  have harg : 4 * (t + Real.pi / 2) = 4 * t + 2 * Real.pi := by ring
  ext i; fin_cases i <;>
    simp [mpCircularOrbit, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Whenever `mpEuclideanDist p₀ ≤ 1 / 8`, the circular orbit stays inside `unitSquare`. -/
theorem mpCircularOrbit_mem_unitSquare {p₀ : Fin 2 → ℝ} (hp₀ : mpEuclideanDist p₀ ≤ 1 / 8)
    (t : ℝ) : mpCircularOrbit p₀ t ∈ unitSquare := by
  have hd : mpEuclideanDist (mpCircularOrbit p₀ t) ≤ 1 / 8 := by
    rwa [mpEuclideanDist_mpCircularOrbit]
  rw [mpEuclideanDist_def] at hd
  intro i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hsq : (mpCircularOrbit p₀ t 0 - 1 / 2) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_nonneg (mpCircularOrbit p₀ t 1 - 1 / 2)]
    constructor <;> nlinarith
  · have hsq : (mpCircularOrbit p₀ t 1 - 1 / 2) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_nonneg (mpCircularOrbit p₀ t 0 - 1 / 2)]
    constructor <;> nlinarith

/-- Symmetric entropic energy `- ∑ i, ∑ a, (1 / 2) * log (z i a)` (`eq:energy-special` log
form). -/
@[expose] def mpEntropicEnergy (z : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  - ∑ i : Fin 2, ∑ a : Fin 2, (1 / 2 : ℝ) * Real.log (z i a)

/-- Unfolding formula for `mpEntropicEnergy`. -/
theorem mpEntropicEnergy_def (z : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)) :
    mpEntropicEnergy z = - ∑ i : Fin 2, ∑ a : Fin 2, (1 / 2 : ℝ) * Real.log (z i a) :=
  rfl

/-- Product constant of motion `∏ i, ∏ a, z i a` for uniform Matching Pennies
(`eq:energy-special`). -/
@[expose] def mpProductInvariant (z : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  ∏ i : Fin 2, ∏ a : Fin 2, z i a

/-- Unfolding formula for `mpProductInvariant`. -/
theorem mpProductInvariant_def (z : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)) :
    mpProductInvariant z = ∏ i : Fin 2, ∏ a : Fin 2, z i a :=
  rfl

/-- Equivalence `mpProductInvariant z = Real.exp (-2 * mpEntropicEnergy z)` on
`strategySpaceInt`. -/
theorem mpProductInvariant_eq_exp_mpEntropicEnergy
    {z : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hz : z ∈ strategySpaceInt (fun _ : Fin 2 ↦ Fin 2)) :
    mpProductInvariant z = Real.exp (-2 * mpEntropicEnergy z) := by
  have hpos : ∀ i a : Fin 2, 0 < z i a := fun i a ↦ (hz i).2 a
  rw [mpEntropicEnergy_def, mpProductInvariant_def]
  have hmul : -2 * (- ∑ i : Fin 2, ∑ a : Fin 2, (1 / 2 : ℝ) * Real.log (z i a)) =
      ∑ i : Fin 2, ∑ a : Fin 2, Real.log (z i a) := by
    simp only [Fin.sum_univ_two]; ring
  rw [hmul, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun a _ ↦ (Real.exp_log (hpos i a)).symm

/-- Along any interior Matching Pennies replicator trajectory, `mpEntropicEnergy (z t)` has
derivative `0`. -/
theorem hasDerivAt_mpEntropicEnergy_eq_zero
    {z : ℝ → StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)} {t : ℝ}
    (hz : z t ∈ strategySpaceInt (fun _ : Fin 2 ↦ Fin 2))
    (hode : ∀ i a : Fin 2, HasDerivAt (fun s ↦ z s i a)
      (z t i a * (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
        mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t))) t) :
    HasDerivAt (fun s ↦ mpEntropicEnergy (z s)) 0 t := by
  have hterm : ∀ i a : Fin 2, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.log (z s i a))
      ((1 / 2 : ℝ) * (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
        mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t))) t := by
    intro i a
    have hpos : z t i a ≠ 0 := ((hz i).2 a).ne'
    have hlog := (hode i a).log hpos
    have heq : (1 / 2 : ℝ) * ((z t i a *
        (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
          mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t))) / z t i a) =
        (1 / 2 : ℝ) * (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
          mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t)) := by
      field_simp [hpos]
    convert hlog.const_mul (1 / 2 : ℝ) using 1
    exact heq.symm
  have hsum : HasDerivAt
      (fun s ↦ - ∑ i : Fin 2, ∑ a : Fin 2, (1 / 2 : ℝ) * Real.log (z s i a))
      (- ∑ i : Fin 2, ∑ a : Fin 2, (1 / 2 : ℝ) *
        (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
          mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t))) t :=
    (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun a _ ↦ hterm i a).neg
  have hzero : - ∑ i : Fin 2, ∑ a : Fin 2, (1 / 2 : ℝ) *
      (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
        mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t)) = 0 := by
    have hmem := strategySpaceInt_subset_strategySpace _ hz
    have hs0 := playerPayoffField_matchingPennies_sum_eq_zero hmem 0
    have hs1 := playerPayoffField_matchingPennies_sum_eq_zero hmem 1
    have hzs := mixedPayoffVec_matchingPennies_zeroSum (z t)
    simp only [Fin.sum_univ_two] at hs0 hs1 ⊢
    linarith
  convert hsum using 1
  · ext s; simp [mpEntropicEnergy_def]
  · exact hzero.symm

/-- Along any interior Matching Pennies replicator trajectory, `mpProductInvariant (z t)` has
derivative `0`. -/
theorem hasDerivAt_mpProductInvariant_eq_zero
    {z : ℝ → StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)} {t : ℝ}
    (hz : z t ∈ strategySpaceInt (fun _ : Fin 2 ↦ Fin 2))
    (hode : ∀ i a : Fin 2, HasDerivAt (fun s ↦ z s i a)
      (z t i a * (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
        mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t))) t) :
    HasDerivAt (fun s ↦ mpProductInvariant (z s)) 0 t := by
  have hinner (i : Fin 2) : HasDerivAt (fun s ↦ ∏ a : Fin 2, z s i a)
      (z t i 0 * z t i 1 *
        (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) 0 +
          playerPayoffField GameTheory.matchingPenniesPayoff i (z t) 1 -
          2 * mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t))) t := by
    have hp := (hode i 0).mul (hode i 1)
    convert hp using 1
    · ext s; simp [Fin.prod_univ_two]
    · ring
  have hmem := strategySpaceInt_subset_strategySpace _ hz
  have hs0 := playerPayoffField_matchingPennies_sum_eq_zero hmem 0
  have hs1 := playerPayoffField_matchingPennies_sum_eq_zero hmem 1
  have hzs := mixedPayoffVec_matchingPennies_zeroSum (z t)
  have hprod := (hinner 0).mul (hinner 1)
  have hval : (z t 0 0 * z t 0 1 *
        (playerPayoffField GameTheory.matchingPenniesPayoff 0 (z t) 0 +
          playerPayoffField GameTheory.matchingPenniesPayoff 0 (z t) 1 -
          2 * mixedPayoffVec GameTheory.matchingPenniesPayoff 0 (z t))) *
        (z t 1 0 * z t 1 1) +
      (z t 0 0 * z t 0 1) * (z t 1 0 * z t 1 1 *
        (playerPayoffField GameTheory.matchingPenniesPayoff 1 (z t) 0 +
          playerPayoffField GameTheory.matchingPenniesPayoff 1 (z t) 1 -
          2 * mixedPayoffVec GameTheory.matchingPenniesPayoff 1 (z t))) = 0 := by
    rw [hs0, hs1]
    have heq : mixedPayoffVec GameTheory.matchingPenniesPayoff 1 (z t) =
        - mixedPayoffVec GameTheory.matchingPenniesPayoff 0 (z t) := by linarith
    rw [heq]; ring
  convert hprod using 1
  · ext s; simp [mpProductInvariant_def, Fin.prod_univ_two]
  · simp only [Fin.prod_univ_two]; exact hval.symm

/-- `mpEntropicEnergy` is constant along any global Matching Pennies replicator trajectory. -/
theorem mpEntropicEnergy_eq_const_of_replicator
    {z : ℝ → StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hz : ∀ t, z t ∈ strategySpaceInt (fun _ : Fin 2 ↦ Fin 2))
    (hode : ∀ t (i a : Fin 2), HasDerivAt (fun s ↦ z s i a)
      (z t i a * (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
        mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t))) t) (t : ℝ) :
    mpEntropicEnergy (z t) = mpEntropicEnergy (z 0) := by
  have hd : ∀ s, HasDerivAt (fun r ↦ mpEntropicEnergy (z r)) 0 s :=
    fun s ↦ hasDerivAt_mpEntropicEnergy_eq_zero (hz s) (hode s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- `mpProductInvariant` is constant along any global Matching Pennies replicator trajectory. -/
theorem mpProductInvariant_eq_const_of_replicator
    {z : ℝ → StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hz : ∀ t, z t ∈ strategySpaceInt (fun _ : Fin 2 ↦ Fin 2))
    (hode : ∀ t (i a : Fin 2), HasDerivAt (fun s ↦ z s i a)
      (z t i a * (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
        mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t))) t) (t : ℝ) :
    mpProductInvariant (z t) = mpProductInvariant (z 0) := by
  have hd : ∀ s, HasDerivAt (fun r ↦ mpProductInvariant (z r)) 0 s :=
    fun s ↦ hasDerivAt_mpProductInvariant_eq_zero (hz s) (hode s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

private lemma softmax_ftrl_replicator_ode
    {y z : ℝ → StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hz : ∀ t i a, z t i a = Finset.univ.softmax (fun b ↦ y t i b) a)
    (hode : ∀ t (i a : Fin 2), HasDerivAt (fun s ↦ y s i a)
      (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a) t) :
    (∀ t, z t ∈ strategySpaceInt (fun _ : Fin 2 ↦ Fin 2)) ∧
      (∀ t (i a : Fin 2), HasDerivAt (fun s ↦ z s i a)
        (z t i a * (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a -
          mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t))) t) := by
  refine ⟨fun t i ↦ ⟨⟨fun a ↦ ?_, ?_⟩, fun a ↦ ?_⟩, fun t i a ↦ ?_⟩
  · rw [hz t i a]; exact (Finset.softmax_pos Finset.univ_nonempty _ a).le
  · simp_rw [hz t i _]; exact Finset.sum_softmax Finset.univ_nonempty _
  · rw [hz t i a]; exact Finset.softmax_pos Finset.univ_nonempty _ a
  · have hy : HasDerivAt (fun s b ↦ y s i b)
        (fun b ↦ playerPayoffField GameTheory.matchingPenniesPayoff i (z t) b) t :=
      hasDerivAt_pi.mpr fun b ↦ hode t i b
    have hsm := (hasDerivAt_pi.mp (GameTheory.hasDerivAt_softmax_replicator hy)) a
    have hfun : (fun s ↦ z s i a) = fun s ↦ Finset.univ.softmax (fun b ↦ y s i b) a :=
      funext fun s ↦ hz s i a
    have hm : mixedPayoffVec GameTheory.matchingPenniesPayoff i (z t) =
        ∑ b : Fin 2, Finset.univ.softmax (fun c ↦ y t i c) b *
          playerPayoffField GameTheory.matchingPenniesPayoff i (z t) b := by
      rw [mixedPayoffVec_eq_inner_payoffField, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, hz t i b, mul_comm]
    rw [hfun]
    simpa only [GameTheory.replicatorParamField_apply, ← hz t i a, ← hm] using hsm

/-- Any continuous-time logit FTRL trajectory `z t i = softmax (y t i)` solving
`y' = payoffField matchingPenniesPayoff (z t)` preserves `mpEntropicEnergy`. -/
theorem mpEntropicEnergy_eq_const_of_logit_ftrl
    {y z : ℝ → StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hz : ∀ t i a, z t i a = Finset.univ.softmax (fun b ↦ y t i b) a)
    (hode : ∀ t (i a : Fin 2), HasDerivAt (fun s ↦ y s i a)
      (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a) t) (t : ℝ) :
    mpEntropicEnergy (z t) = mpEntropicEnergy (z 0) :=
  let hrep := softmax_ftrl_replicator_ode hz hode
  mpEntropicEnergy_eq_const_of_replicator hrep.1 hrep.2 t

/-- Any continuous-time logit FTRL trajectory `z t i = softmax (y t i)` solving
`y' = payoffField matchingPenniesPayoff (z t)` preserves `mpProductInvariant`
(`eq:energy-special`). -/
theorem mpProductInvariant_eq_const_of_logit_ftrl
    {y z : ℝ → StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hz : ∀ t i a, z t i a = Finset.univ.softmax (fun b ↦ y t i b) a)
    (hode : ∀ t (i a : Fin 2), HasDerivAt (fun s ↦ y s i a)
      (playerPayoffField GameTheory.matchingPenniesPayoff i (z t) a) t) (t : ℝ) :
    mpProductInvariant (z t) = mpProductInvariant (z 0) :=
  let hrep := softmax_ftrl_replicator_ode hz hode
  mpProductInvariant_eq_const_of_replicator hrep.1 hrep.2 t

end ContinuousInvariants

section DiscreteVanillaFTRL

/-- Scalar Euclidean projection `clamp(y, 0, 1) = max 0 (min 1 y)` onto `[0, 1]`. -/
@[expose] def clamp01 (y : ℝ) : ℝ :=
  max 0 (min 1 y)

/-- Unfolding formula for `clamp01`. -/
theorem clamp01_def (y : ℝ) : clamp01 y = max 0 (min 1 y) :=
  rfl

/-- `clamp01 y` always lies in `Set.Icc 0 1`. -/
theorem clamp01_mem_Icc (y : ℝ) : clamp01 y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 y)⟩

/-- `clamp01 y = 0` when `y ≤ 0`. -/
theorem clamp01_of_le_zero {y : ℝ} (hy : y ≤ 0) : clamp01 y = 0 := by
  rw [clamp01_def, min_eq_right (hy.trans zero_le_one), max_eq_left hy]

/-- `clamp01 y = 1` when `1 ≤ y`. -/
theorem clamp01_of_one_le {y : ℝ} (hy : 1 ≤ y) : clamp01 y = 1 := by
  rw [clamp01_def, min_eq_left hy, max_eq_right zero_le_one]

/-- `clamp01 y = y` iff `y ∈ Set.Icc 0 1`. -/
@[simp]
theorem clamp01_eq_self_iff {y : ℝ} : clamp01 y = y ↔ y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun h ↦ h ▸ clamp01_mem_Icc y, fun ⟨h0, h1⟩ ↦ ?_⟩
  rw [clamp01_def, min_eq_right h1, max_eq_right h0]

private lemma clamp01_var_ineq (y z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (y - clamp01 y) * (z - clamp01 y) ≤ 0 := by
  rcases le_total y 0 with hy0 | hy0
  · rw [clamp01_of_le_zero hy0, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hy0 hz.1
  · rcases le_total y 1 with hy1 | hy1
    · rw [clamp01_eq_self_iff.mpr ⟨hy0, hy1⟩, sub_self, zero_mul]
    · rw [clamp01_of_one_le hy1]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy1) (sub_nonpos.mpr hz.2)

/-- `clamp01 y` maximizes `z ↦ y * z - z ^ 2 / 2` over `z ∈ [0, 1]`. -/
theorem clamp01_isMaxOn (y : ℝ) :
    IsMaxOn (fun z : ℝ ↦ y * z - z ^ 2 / 2) (Set.Icc 0 1) (clamp01 y) := by
  intro z hz
  have hv := clamp01_var_ineq y z hz
  have hsq : 0 ≤ (z - clamp01 y) ^ 2 / 2 := by positivity
  have hid : (y * clamp01 y - clamp01 y ^ 2 / 2) - (y * z - z ^ 2 / 2) =
      (z - clamp01 y) ^ 2 / 2 - (y - clamp01 y) * (z - clamp01 y) := by ring
  change y * z - z ^ 2 / 2 ≤ y * clamp01 y - clamp01 y ^ 2 / 2
  linarith

/-- `clamp01 y` is the unique maximizer of `z ↦ y * z - z ^ 2 / 2` on `[0, 1]`. -/
theorem clamp01_unique_max {y z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ w ∈ Set.Icc (0 : ℝ) 1, y * w - w ^ 2 / 2 ≤ y * z - z ^ 2 / 2) :
    z = clamp01 y := by
  have hc := hmax (clamp01 y) (clamp01_mem_Icc y)
  have hv := clamp01_var_ineq y z hz
  have hid : (y * clamp01 y - clamp01 y ^ 2 / 2) - (y * z - z ^ 2 / 2) =
      (z - clamp01 y) ^ 2 / 2 - (y - clamp01 y) * (z - clamp01 y) := by ring
  have hsq : (z - clamp01 y) ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- `clamp01 y` minimizes `(z - y) ^ 2 / 2` over `z ∈ [0, 1]`. -/
theorem clamp01_isMinOn_sq (y : ℝ) :
    IsMinOn (fun z : ℝ ↦ (z - y) ^ 2 / 2) (Set.Icc 0 1) (clamp01 y) := by
  intro z hz
  have hm : y * z - z ^ 2 / 2 ≤ y * clamp01 y - clamp01 y ^ 2 / 2 := clamp01_isMaxOn y hz
  have hid : (z - y) ^ 2 / 2 - (clamp01 y - y) ^ 2 / 2 =
      (y * clamp01 y - clamp01 y ^ 2 / 2) - (y * z - z ^ 2 / 2) := by ring
  change (clamp01 y - y) ^ 2 / 2 ≤ (z - y) ^ 2 / 2
  linarith

/-- Coordinatewise Euclidean regularized choice map
`Q(y) = argmax_{z ∈ [0,1]^2} (⟨y, z⟩ - ‖z‖^2 / 2)`. -/
@[expose] def mpEuclMirror (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ clamp01 (y i)

/-- Coordinate evaluation of `mpEuclMirror`. -/
@[simp]
theorem mpEuclMirror_apply (y : Fin 2 → ℝ) (i : Fin 2) :
    mpEuclMirror y i = clamp01 (y i) :=
  rfl

/-- `mpEuclMirror y` always lies in `unitSquare`. -/
theorem mpEuclMirror_mem_unitSquare (y : Fin 2 → ℝ) : mpEuclMirror y ∈ unitSquare :=
  fun i ↦ clamp01_mem_Icc (y i)

/-- `mpEuclMirror y = y` iff `y ∈ unitSquare`. -/
@[simp]
theorem mpEuclMirror_eq_self_iff {y : Fin 2 → ℝ} :
    mpEuclMirror y = y ↔ y ∈ unitSquare := by
  simp only [funext_iff, mpEuclMirror_apply, clamp01_eq_self_iff, mem_unitSquare_iff]

/-- `mpEuclMirror y` maximizes `z ↦ ∑ i, (y i * z i - z i ^ 2 / 2)` over `unitSquare`. -/
theorem mpEuclMirror_isMaxOn (y : Fin 2 → ℝ) :
    IsMaxOn (fun z : Fin 2 → ℝ ↦ ∑ i : Fin 2, (y i * z i - z i ^ 2 / 2))
      unitSquare (mpEuclMirror y) := by
  intro z hz
  exact Finset.sum_le_sum fun i _ ↦ clamp01_isMaxOn (y i) (hz i)

/-- `mpEuclMirror y` is the unique maximizer of `z ↦ ∑ i, (y i * z i - z i ^ 2 / 2)` on
`unitSquare`. -/
theorem mpEuclMirror_unique_max {y z : Fin 2 → ℝ} (hz : z ∈ unitSquare)
    (hmax : ∀ w ∈ unitSquare,
      ∑ i : Fin 2, (y i * w i - w i ^ 2 / 2) ≤ ∑ i : Fin 2, (y i * z i - z i ^ 2 / 2)) :
    z = mpEuclMirror y := by
  have hm : ∑ i : Fin 2, (y i * z i - z i ^ 2 / 2) ≤
      ∑ i : Fin 2, (y i * mpEuclMirror y i - mpEuclMirror y i ^ 2 / 2) :=
    mpEuclMirror_isMaxOn y hz
  have heq : ∑ i : Fin 2, (y i * mpEuclMirror y i - mpEuclMirror y i ^ 2 / 2) =
      ∑ i : Fin 2, (y i * z i - z i ^ 2 / 2) :=
    le_antisymm (hmax (mpEuclMirror y) (mpEuclMirror_mem_unitSquare y)) hm
  have h0 : y 0 * z 0 - z 0 ^ 2 / 2 ≤
      y 0 * clamp01 (y 0) - clamp01 (y 0) ^ 2 / 2 := clamp01_isMaxOn (y 0) (hz 0)
  have h1 : y 1 * z 1 - z 1 ^ 2 / 2 ≤
      y 1 * clamp01 (y 1) - clamp01 (y 1) ^ 2 / 2 := clamp01_isMaxOn (y 1) (hz 1)
  simp only [Fin.sum_univ_two, mpEuclMirror_apply] at heq
  ext i
  refine clamp01_unique_max (hz i) fun w hw ↦ ?_
  have hw_le : y i * w - w ^ 2 / 2 ≤ y i * clamp01 (y i) - clamp01 (y i) ^ 2 / 2 :=
    clamp01_isMaxOn (y i) hw
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> linarith

/-- `mpEuclMirror y` minimizes `∑ i, (z i - y i) ^ 2 / 2` over `unitSquare`. -/
theorem mpEuclMirror_isMinOn_sq (y : Fin 2 → ℝ) :
    IsMinOn (fun z : Fin 2 → ℝ ↦ ∑ i : Fin 2, (z i - y i) ^ 2 / 2)
      unitSquare (mpEuclMirror y) := by
  intro z hz
  exact Finset.sum_le_sum fun i _ ↦ clamp01_isMinOn_sq (y i) (hz i)

/-- Dual score iterates `y_{n+1} = y_n + η v(Q(y_n))` of vanilla Euclidean FTRL (`eq:FTRL`). -/
@[expose] def mpVanillaFtrlDual (η : ℝ) (y₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => y₀
  | n + 1 => mpVanillaFtrlDual η y₀ n +
      η • mpReducedPayoffField (mpEuclMirror (mpVanillaFtrlDual η y₀ n))

/-- Initial condition of `mpVanillaFtrlDual`. -/
@[simp]
theorem mpVanillaFtrlDual_zero (η : ℝ) (y₀ : Fin 2 → ℝ) :
    mpVanillaFtrlDual η y₀ 0 = y₀ :=
  rfl

/-- Recurrence step of `mpVanillaFtrlDual`. -/
@[simp]
theorem mpVanillaFtrlDual_succ (η : ℝ) (y₀ : Fin 2 → ℝ) (n : ℕ) :
    mpVanillaFtrlDual η y₀ (n + 1) = mpVanillaFtrlDual η y₀ n +
      η • mpReducedPayoffField (mpEuclMirror (mpVanillaFtrlDual η y₀ n)) :=
  rfl

/-- Primal iterates `x_n = Q(y_n)` of vanilla Euclidean FTRL (`eq:FTRL`). -/
@[expose] def mpVanillaFtrlPrimal (η : ℝ) (y₀ : Fin 2 → ℝ) (n : ℕ) : Fin 2 → ℝ :=
  mpEuclMirror (mpVanillaFtrlDual η y₀ n)

/-- Unfolding formula for `mpVanillaFtrlPrimal`. -/
theorem mpVanillaFtrlPrimal_def (η : ℝ) (y₀ : Fin 2 → ℝ) (n : ℕ) :
    mpVanillaFtrlPrimal η y₀ n = mpEuclMirror (mpVanillaFtrlDual η y₀ n) :=
  rfl

/-- Every primal iterate `mpVanillaFtrlPrimal η y₀ n` lies in `unitSquare`. -/
theorem mpVanillaFtrlPrimal_mem_unitSquare (η : ℝ) (y₀ : Fin 2 → ℝ) (n : ℕ) :
    mpVanillaFtrlPrimal η y₀ n ∈ unitSquare :=
  mpEuclMirror_mem_unitSquare _

/-- Primal projected gradient ascent / Euclidean mirror descent `x_{n+1} = Q(x_n + η v(x_n))`,
matching vanilla FTRL identically in the interior and exhibiting boundary cycles. -/
@[expose] def mpProjectedAscent (η : ℝ) (x₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => x₀
  | n + 1 => mpEuclMirror (mpProjectedAscent η x₀ n +
      η • mpReducedPayoffField (mpProjectedAscent η x₀ n))

/-- Initial condition of `mpProjectedAscent`. -/
@[simp]
theorem mpProjectedAscent_zero (η : ℝ) (x₀ : Fin 2 → ℝ) :
    mpProjectedAscent η x₀ 0 = x₀ :=
  rfl

/-- Recurrence step of `mpProjectedAscent`. -/
@[simp]
theorem mpProjectedAscent_succ (η : ℝ) (x₀ : Fin 2 → ℝ) (n : ℕ) :
    mpProjectedAscent η x₀ (n + 1) = mpEuclMirror (mpProjectedAscent η x₀ n +
      η • mpReducedPayoffField (mpProjectedAscent η x₀ n)) :=
  rfl

/-- `mpProjectedAscent η x₀ n` lies in `unitSquare` for all `n ≥ 1` (and for `n = 0` when
`x₀ ∈ unitSquare`). -/
theorem mpProjectedAscent_mem_unitSquare {η : ℝ} {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ unitSquare)
    (n : ℕ) : mpProjectedAscent η x₀ n ∈ unitSquare := by
  cases n with
  | zero => exact hx₀
  | succ k => exact mpEuclMirror_mem_unitSquare _

/-- Exact quadratic expansion `D(p + η v(p)) = (1 + 16 η^2) D(p)` (`Body/Algorithms.tex:50-53`). -/
theorem mpEuclideanDist_add_smul_mpReducedPayoffField (p : Fin 2 → ℝ) (η : ℝ) :
    mpEuclideanDist (p + η • mpReducedPayoffField p) =
      (1 + 16 * η ^ 2) * mpEuclideanDist p := by
  simp only [mpEuclideanDist_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mpReducedPayoffField_zero, mpReducedPayoffField_one]
  ring

/-- Single interior step of vanilla Euclidean FTRL: while `y_n ∈ unitSquare` and
`x_n + η v(x_n) ∈ unitSquare`, `x_{n+1} = x_n + η v(x_n)` and `D_{n+1} = (1 + 16 η^2) D_n`. -/
theorem mpVanillaFtrlPrimal_succ_of_mem_unitSquare {η : ℝ} {y₀ : Fin 2 → ℝ} {n : ℕ}
    (hyn : mpVanillaFtrlDual η y₀ n ∈ unitSquare)
    (hnext : mpVanillaFtrlPrimal η y₀ n +
      η • mpReducedPayoffField (mpVanillaFtrlPrimal η y₀ n) ∈ unitSquare) :
    mpVanillaFtrlPrimal η y₀ (n + 1) = mpVanillaFtrlPrimal η y₀ n +
        η • mpReducedPayoffField (mpVanillaFtrlPrimal η y₀ n) ∧
      mpEuclideanDist (mpVanillaFtrlPrimal η y₀ (n + 1)) =
        (1 + 16 * η ^ 2) * mpEuclideanDist (mpVanillaFtrlPrimal η y₀ n) := by
  have hx : mpVanillaFtrlPrimal η y₀ n = mpVanillaFtrlDual η y₀ n :=
    mpEuclMirror_eq_self_iff.mpr hyn
  have hnext' : mpVanillaFtrlDual η y₀ (n + 1) ∈ unitSquare := by
    rw [mpVanillaFtrlDual_succ]
    change mpVanillaFtrlDual η y₀ n +
        η • mpReducedPayoffField (mpVanillaFtrlPrimal η y₀ n) ∈ unitSquare
    rw [← hx]
    exact hnext
  have hx1 : mpVanillaFtrlPrimal η y₀ (n + 1) =
      mpVanillaFtrlPrimal η y₀ n + η • mpReducedPayoffField (mpVanillaFtrlPrimal η y₀ n) := by
    rw [mpVanillaFtrlPrimal_def, mpEuclMirror_eq_self_iff.mpr hnext', mpVanillaFtrlDual_succ]
    change mpVanillaFtrlDual η y₀ n + η • mpReducedPayoffField (mpVanillaFtrlPrimal η y₀ n) = _
    rw [hx]
  exact ⟨hx1, hx1 ▸ mpEuclideanDist_add_smul_mpReducedPayoffField _ η⟩

/-- Single interior step of `mpProjectedAscent`. -/
theorem mpProjectedAscent_succ_of_mem_unitSquare {η : ℝ} {x₀ : Fin 2 → ℝ} {n : ℕ}
    (hnext : mpProjectedAscent η x₀ n +
      η • mpReducedPayoffField (mpProjectedAscent η x₀ n) ∈ unitSquare) :
    mpProjectedAscent η x₀ (n + 1) = mpProjectedAscent η x₀ n +
        η • mpReducedPayoffField (mpProjectedAscent η x₀ n) ∧
      mpEuclideanDist (mpProjectedAscent η x₀ (n + 1)) =
        (1 + 16 * η ^ 2) * mpEuclideanDist (mpProjectedAscent η x₀ n) := by
  have hstep : mpProjectedAscent η x₀ (n + 1) =
      mpProjectedAscent η x₀ n + η • mpReducedPayoffField (mpProjectedAscent η x₀ n) := by
    rw [mpProjectedAscent_succ, mpEuclMirror_eq_self_iff.mpr hnext]
  exact ⟨hstep, hstep ▸ mpEuclideanDist_add_smul_mpReducedPayoffField _ η⟩

/-- Multi-step geometric growth `D_n = (1 + 16 η^2)^n D_0` while dual iterates stay in
`unitSquare`. -/
theorem mpEuclideanDist_mpVanillaFtrlPrimal_of_mem_unitSquare {η : ℝ} {x₀ : Fin 2 → ℝ} {n : ℕ}
    (hstay : ∀ k ≤ n, mpVanillaFtrlDual η x₀ k ∈ unitSquare) :
    mpVanillaFtrlPrimal η x₀ n = mpVanillaFtrlDual η x₀ n ∧
      mpVanillaFtrlPrimal η x₀ n = mpProjectedAscent η x₀ n ∧
      mpEuclideanDist (mpVanillaFtrlPrimal η x₀ n) =
        (1 + 16 * η ^ 2) ^ n * mpEuclideanDist x₀ := by
  induction n with
  | zero =>
    have hx0 : mpVanillaFtrlPrimal η x₀ 0 = x₀ := by
      rw [mpVanillaFtrlPrimal_def, mpEuclMirror_eq_self_iff.mpr (hstay 0 le_rfl),
        mpVanillaFtrlDual_zero]
    simp [hx0]
  | succ k ih =>
    obtain ⟨ihp, ihproj, ihd⟩ := ih fun j hj ↦ hstay j (Nat.le_succ_of_le hj)
    have hk1 := hstay (k + 1) le_rfl
    have hstep : mpVanillaFtrlPrimal η x₀ (k + 1) =
        mpVanillaFtrlPrimal η x₀ k + η • mpReducedPayoffField (mpVanillaFtrlPrimal η x₀ k) := by
      rw [mpVanillaFtrlPrimal_def, mpEuclMirror_eq_self_iff.mpr hk1, mpVanillaFtrlDual_succ]
      change mpVanillaFtrlDual η x₀ k + η • mpReducedPayoffField (mpVanillaFtrlPrimal η x₀ k) = _
      rw [← ihp]
    have hproj : mpProjectedAscent η x₀ (k + 1) = mpVanillaFtrlPrimal η x₀ (k + 1) := by
      rw [mpProjectedAscent_succ, ← ihproj, ← hstep,
        mpEuclMirror_eq_self_iff.mpr (mpVanillaFtrlPrimal_mem_unitSquare _ _ _)]
    refine ⟨mpEuclMirror_eq_self_iff.mpr hk1, hproj.symm, ?_⟩
    rw [hstep, mpEuclideanDist_add_smul_mpReducedPayoffField, ihd]
    ring

/-- Finite-time exit for vanilla Euclidean FTRL (`Body/Algorithms.tex:55-56`): for any `η > 0`
and any initial dual state `y₀ ≠ (1/2, 1/2)` (in particular any `x₀ ∈ unitSquare` other than
`mpReducedCenter`), the dual iterate leaves `unitSquare` in finitely many steps. -/
theorem exists_mpVanillaFtrlDual_not_mem_unitSquare {η : ℝ} (hη : 0 < η)
    {y₀ : Fin 2 → ℝ} (hne : y₀ ≠ mpReducedCenter) :
    ∃ n : ℕ, mpVanillaFtrlDual η y₀ n ∉ unitSquare := by
  by_contra hall
  push Not at hall
  have hd0 : 0 < mpEuclideanDist y₀ := lt_of_le_of_ne (mpEuclideanDist_nonneg y₀)
    (fun h ↦ hne ((mpEuclideanDist_eq_zero_iff y₀).mp h.symm))
  have ha : 0 < 16 * η ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / (4 * mpEuclideanDist y₀) - 1) / (16 * η ^ 2))
  have hber : 1 + (N : ℝ) * (16 * η ^ 2) ≤ (1 + 16 * η ^ 2) ^ N :=
    one_add_mul_le_pow (by linarith) N
  have hlt_pow : 1 / (4 * mpEuclideanDist y₀) < (1 + 16 * η ^ 2) ^ N := by
    have hmul : 1 / (4 * mpEuclideanDist y₀) - 1 < (N : ℝ) * (16 * η ^ 2) :=
      (div_lt_iff₀ ha).mp hN
    linarith
  have hgt : 1 / 4 < (1 + 16 * η ^ 2) ^ N * mpEuclideanDist y₀ := by
    have hmul := mul_lt_mul_of_pos_right hlt_pow hd0
    have hlhs : (1 / (4 * mpEuclideanDist y₀)) * mpEuclideanDist y₀ = 1 / 4 := by
      field_simp [hd0.ne']
    linarith
  have hdn := (mpEuclideanDist_mpVanillaFtrlPrimal_of_mem_unitSquare (n := N)
    fun k _ ↦ hall k).2.2
  have hle : mpEuclideanDist (mpVanillaFtrlPrimal η y₀ N) ≤ 1 / 4 :=
    mpEuclideanDist_le_one_fourth_of_mem_unitSquare (mpVanillaFtrlPrimal_mem_unitSquare η y₀ N)
  linarith

/-- Finite-time boundary exit for `mpProjectedAscent`: for any `η > 0` and any `x₀ ∈ unitSquare`
with `x₀ ≠ (1/2, 1/2)`, some step `x_n + η v(x_n)` leaves `unitSquare`. -/
theorem exists_mpProjectedAscent_step_not_mem_unitSquare {η : ℝ} (hη : 0 < η)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ unitSquare) (hne : x₀ ≠ mpReducedCenter) :
    ∃ n : ℕ, mpProjectedAscent η x₀ n +
      η • mpReducedPayoffField (mpProjectedAscent η x₀ n) ∉ unitSquare := by
  by_contra hall
  push Not at hall
  have hdual : ∀ n : ℕ, mpVanillaFtrlDual η x₀ n = mpProjectedAscent η x₀ n ∧
      mpVanillaFtrlDual η x₀ n ∈ unitSquare := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hx₀⟩
    | succ k ih =>
      have hk_step : mpVanillaFtrlDual η x₀ (k + 1) =
          mpProjectedAscent η x₀ k + η • mpReducedPayoffField (mpProjectedAscent η x₀ k) := by
        rw [mpVanillaFtrlDual_succ, mpEuclMirror_eq_self_iff.mpr ih.2, ih.1]
      have hk1_mem : mpVanillaFtrlDual η x₀ (k + 1) ∈ unitSquare := hk_step ▸ hall k
      have hproj : mpProjectedAscent η x₀ (k + 1) = mpVanillaFtrlDual η x₀ (k + 1) := by
        rw [mpProjectedAscent_succ, ← hk_step, mpEuclMirror_eq_self_iff.mpr hk1_mem]
      exact ⟨hproj.symm, hk1_mem⟩
  obtain ⟨N, hN⟩ := exists_mpVanillaFtrlDual_not_mem_unitSquare hη hne
  exact hN (hdual N).2

/-- 1D convex conjugate `(z ↦ z^2 / 2)^*(y)` on `[0, 1]`. -/
@[expose] def mpEuclConj1 (y : ℝ) : ℝ :=
  y * clamp01 y - clamp01 y ^ 2 / 2

/-- Euclidean Fenchel coupling `F(x, y) = ∑ i, (x i ^ 2 / 2 + mpEuclConj1 (y i) - y i * x i)`
on `[0, 1]^2 × ℝ^2`. -/
@[expose] def mpEuclFenchel (x y : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, (x i ^ 2 / 2 + mpEuclConj1 (y i) - y i * x i)

/-- `0 ≤ mpEuclFenchel x y` for every `x ∈ unitSquare` and `y : Fin 2 → ℝ`. -/
theorem mpEuclFenchel_nonneg {x : Fin 2 → ℝ} (hx : x ∈ unitSquare) (y : Fin 2 → ℝ) :
    0 ≤ mpEuclFenchel x y := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hm : y i * x i - x i ^ 2 / 2 ≤ y i * clamp01 (y i) - clamp01 (y i) ^ 2 / 2 :=
    clamp01_isMaxOn (y i) (hx i)
  rw [mpEuclConj1]
  linarith

/-- When `y ∈ unitSquare`, `mpEuclFenchel mpReducedCenter y` equals `mpEuclideanDist y`. -/
theorem mpEuclFenchel_center_eq_dist_of_mem_unitSquare {y : Fin 2 → ℝ} (hy : y ∈ unitSquare) :
    mpEuclFenchel mpReducedCenter y = mpEuclideanDist y := by
  simp only [mpEuclFenchel, mpEuclConj1, mpReducedCenter_apply, Fin.sum_univ_two,
    clamp01_eq_self_iff.mpr (hy 0), clamp01_eq_self_iff.mpr (hy 1), mpEuclideanDist_def]
  ring

/-- Exact Fenchel-coupling growth identity along every vanilla FTRL step (even on the boundary). -/
theorem mpEuclFenchel_center_step (η : ℝ) (y : Fin 2 → ℝ) :
    mpEuclFenchel mpReducedCenter (y + η • mpReducedPayoffField (mpEuclMirror y)) =
      mpEuclFenchel mpReducedCenter y +
        mpEuclFenchel (mpEuclMirror y) (y + η • mpReducedPayoffField (mpEuclMirror y)) := by
  let y' := y + η • mpReducedPayoffField (mpEuclMirror y)
  have hperp := mpReducedPayoffField_perp (mpEuclMirror y)
  have hdiff : mpEuclFenchel mpReducedCenter y' - mpEuclFenchel mpReducedCenter y -
      mpEuclFenchel (mpEuclMirror y) y' =
      η * ∑ i : Fin 2, mpReducedPayoffField (mpEuclMirror y) i * (mpEuclMirror y i - 1 / 2) := by
    simp only [mpEuclFenchel, mpEuclConj1, mpReducedCenter_apply, mpEuclMirror_apply,
      Fin.sum_univ_two, y', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hperp, mul_zero] at hdiff
  linarith

/-- Monotonicity of `mpEuclFenchel mpReducedCenter` along `mpVanillaFtrlDual`. -/
theorem mpEuclFenchel_center_mono (η : ℝ) (y₀ : Fin 2 → ℝ) (n : ℕ) :
    mpEuclFenchel mpReducedCenter y₀ ≤
      mpEuclFenchel mpReducedCenter (mpVanillaFtrlDual η y₀ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [mpVanillaFtrlDual_succ, mpEuclFenchel_center_step]
    exact ih.trans (le_add_of_nonneg_right
      (mpEuclFenchel_nonneg (mpEuclMirror_mem_unitSquare _) _))

/-- All-time non-convergence of vanilla Euclidean FTRL: `mpVanillaFtrlPrimal η x₀ n` remains
bounded away from `mpReducedCenter` by at least `min (mpEuclideanDist x₀) (1 / 8)` for all `n`. -/
theorem mpEuclideanDist_mpVanillaFtrlPrimal_ge (η : ℝ) {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ unitSquare)
    (n : ℕ) :
    min (mpEuclideanDist x₀) (1 / 8) ≤ mpEuclideanDist (mpVanillaFtrlPrimal η x₀ n) := by
  by_cases hy : mpVanillaFtrlDual η x₀ n ∈ unitSquare
  · have hmono := mpEuclFenchel_center_mono η x₀ n
    rw [mpEuclFenchel_center_eq_dist_of_mem_unitSquare hx₀,
      mpEuclFenchel_center_eq_dist_of_mem_unitSquare hy] at hmono
    have hx : mpVanillaFtrlPrimal η x₀ n = mpVanillaFtrlDual η x₀ n :=
      mpEuclMirror_eq_self_iff.mpr hy
    rw [hx]
    exact (min_le_left _ _).trans hmono
  · simp only [mem_unitSquare_iff, not_forall] at hy
    obtain ⟨i, hi⟩ := hy
    have hb : ∃ j : Fin 2,
        mpVanillaFtrlPrimal η x₀ n j = 0 ∨ mpVanillaFtrlPrimal η x₀ n j = 1 := by
      refine ⟨i, ?_⟩
      rw [mpVanillaFtrlPrimal_def, mpEuclMirror_apply]
      rcases not_and_or.mp hi with hlt | hgt
      · exact Or.inl (clamp01_of_le_zero (not_le.mp hlt).le)
      · exact Or.inr (clamp01_of_one_le (not_le.mp hgt).le)
    exact (min_le_right _ _).trans (mpEuclideanDist_ge_one_eighth_of_boundary hb)

/-- Exact period-4 boundary cycle `(1, 1) → (1, 0) → (0, 0) → (0, 1) → (1, 1)` of
`mpProjectedAscent` for any learning rate `η ≥ 1 / 2`. -/
theorem mpProjectedAscent_cycle_four {η : ℝ} (hη : 1 / 2 ≤ η) :
    mpProjectedAscent η ![1, 1] 1 = ![1, 0] ∧
      mpProjectedAscent η ![1, 1] 2 = ![0, 0] ∧
      mpProjectedAscent η ![1, 1] 3 = ![0, 1] ∧
      mpProjectedAscent η ![1, 1] 4 = ![1, 1] ∧
      ∀ n : ℕ, mpProjectedAscent η ![1, 1] (n + 4) = mpProjectedAscent η ![1, 1] n := by
  have h1 : mpProjectedAscent η ![1, 1] 1 = ![1, 0] := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mpProjectedAscent_succ,
        mpProjectedAscent_zero, mpEuclMirror_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mpReducedPayoffField_zero, mpReducedPayoffField_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact clamp01_of_one_le (by linarith)
    · exact clamp01_of_le_zero (by linarith)
  have h2 : mpProjectedAscent η ![1, 1] 2 = ![0, 0] := by
    rw [mpProjectedAscent_succ, h1]
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mpEuclMirror_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mpReducedPayoffField_zero, mpReducedPayoffField_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact clamp01_of_le_zero (by linarith)
    · exact clamp01_of_le_zero (by linarith)
  have h3 : mpProjectedAscent η ![1, 1] 3 = ![0, 1] := by
    rw [mpProjectedAscent_succ, h2]
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mpEuclMirror_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mpReducedPayoffField_zero, mpReducedPayoffField_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact clamp01_of_le_zero (by linarith)
    · exact clamp01_of_one_le (by linarith)
  have h4 : mpProjectedAscent η ![1, 1] 4 = ![1, 1] := by
    rw [mpProjectedAscent_succ, h3]
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mpEuclMirror_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mpReducedPayoffField_zero, mpReducedPayoffField_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact clamp01_of_one_le (by linarith)
    · exact clamp01_of_one_le (by linarith)
  refine ⟨h1, h2, h3, h4, fun n ↦ ?_⟩
  induction n with
  | zero => exact h4
  | succ k ih =>
    have hk : k + 1 + 4 = (k + 4) + 1 := by omega
    rw [hk, mpProjectedAscent_succ, ih]
    rfl

/-- Concrete `η = 1 / 2` non-terminating best-response cycle witness for `mpProjectedAscent`. -/
theorem mpProjectedAscent_half_cycle (n : ℕ) :
    mpProjectedAscent (1 / 2) ![1, 1] (n + 4) = mpProjectedAscent (1 / 2) ![1, 1] n :=
  (mpProjectedAscent_cycle_four le_rfl).2.2.2.2 n

/-- Every step in the boundary 4-cycle of `mpProjectedAscent` is a simultaneous pure best response
in `GameTheory.matchingPenniesPayoff`. -/
theorem mpProjectedAscent_half_cycle_isBestResponse (n : ℕ) (i : Fin 2) :
    let act : ℕ → Fin 2 → Fin 2 := fun k j ↦
      if mpProjectedAscent (1 / 2) ![1, 1] k j = 1 then 0 else 1
    GameTheory.IsBestResponse GameTheory.matchingPenniesPayoff i (act n) (act (n + 1) i) := by
  intro act
  have hcyc := mpProjectedAscent_cycle_four (η := 1 / 2) le_rfl
  have hmod : ∀ k : ℕ, mpProjectedAscent (1 / 2) ![1, 1] k =
      mpProjectedAscent (1 / 2) ![1, 1] (k % 4) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < 4
      · rw [Nat.mod_eq_of_lt hk]
      · have hge : 4 ≤ k := not_lt.mp hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
        rw [hcyc.2.2.2.2 m, ih m (by omega), show (m + 4) % 4 = m % 4 by omega]
  have hsucc : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
  have ha_eq : ∀ k, act k = fun j ↦
      if mpProjectedAscent (1 / 2) ![1, 1] (k % 4) j = 1 then 0 else 1 := by
    intro k; ext j; dsimp [act]; rw [hmod k]
  rw [ha_eq n, ha_eq (n + 1), hsucc]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with
    h0 | h1 | h2 | h3 <;>
    [rw [h0]; rw [h1]; rw [h2]; rw [h3]] <;>
    simp only [mpProjectedAscent_zero, hcyc.1, hcyc.2.1, hcyc.2.2.1] <;>
    intro y <;>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
    simp [GameTheory.matchingPenniesPayoff_def]

/-- Concrete `η = 1 / 2` boundary cycle of `mpVanillaFtrlPrimal` visiting all four pure-strategy
corners `(1, 1) → (1, 0) → (0, 0) → (0, 1) → (1, 1)` at steps `0, 1, 3, 6, 10`. -/
theorem mpVanillaFtrlPrimal_half_boundary_cycle :
    mpVanillaFtrlPrimal (1 / 2) ![1, 1] 0 = ![1, 1] ∧
      mpVanillaFtrlPrimal (1 / 2) ![1, 1] 1 = ![1, 0] ∧
      mpVanillaFtrlPrimal (1 / 2) ![1, 1] 3 = ![0, 0] ∧
      mpVanillaFtrlPrimal (1 / 2) ![1, 1] 6 = ![0, 1] ∧
      mpVanillaFtrlPrimal (1 / 2) ![1, 1] 10 = ![1, 1] := by
  have step (y : Fin 2 → ℝ) (y0 y1 : ℝ) (h0 : y 0 = y0) (h1 : y 1 = y1) :
      y = ![y0, y1] := by
    ext i; fin_cases i <;> assumption
  have hx0 : mpVanillaFtrlPrimal (1 / 2) ![1, 1] 0 = ![1, 1] := by
    ext i; fin_cases i <;> norm_num [mpVanillaFtrlPrimal, mpEuclMirror, clamp01]
  have hy1 : mpVanillaFtrlDual (1 / 2) ![1, 1] 1 = ![2, 0] :=
    step _ 2 0 (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hx1 : mpVanillaFtrlPrimal (1 / 2) ![1, 1] 1 = ![1, 0] := by
    rw [mpVanillaFtrlPrimal_def, hy1]
    ext i; fin_cases i <;> norm_num [mpEuclMirror, clamp01]
  have hy2 : mpVanillaFtrlDual (1 / 2) ![1, 1] 2 = ![1, -1] := by
    rw [mpVanillaFtrlDual_succ, hy1]
    exact step _ 1 (-1) (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hy3 : mpVanillaFtrlDual (1 / 2) ![1, 1] 3 = ![0, -2] := by
    rw [mpVanillaFtrlDual_succ, hy2]
    exact step _ 0 (-2) (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hx3 : mpVanillaFtrlPrimal (1 / 2) ![1, 1] 3 = ![0, 0] := by
    rw [mpVanillaFtrlPrimal_def, hy3]
    ext i; fin_cases i <;> norm_num [mpEuclMirror, clamp01]
  have hy4 : mpVanillaFtrlDual (1 / 2) ![1, 1] 4 = ![-1, -1] := by
    rw [mpVanillaFtrlDual_succ, hy3]
    exact step _ (-1) (-1)
      (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hy5 : mpVanillaFtrlDual (1 / 2) ![1, 1] 5 = ![-2, 0] := by
    rw [mpVanillaFtrlDual_succ, hy4]
    exact step _ (-2) 0 (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hy6 : mpVanillaFtrlDual (1 / 2) ![1, 1] 6 = ![-3, 1] := by
    rw [mpVanillaFtrlDual_succ, hy5]
    exact step _ (-3) 1 (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hx6 : mpVanillaFtrlPrimal (1 / 2) ![1, 1] 6 = ![0, 1] := by
    rw [mpVanillaFtrlPrimal_def, hy6]
    ext i; fin_cases i <;> norm_num [mpEuclMirror, clamp01]
  have hy7 : mpVanillaFtrlDual (1 / 2) ![1, 1] 7 = ![-2, 2] := by
    rw [mpVanillaFtrlDual_succ, hy6]
    exact step _ (-2) 2 (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hy8 : mpVanillaFtrlDual (1 / 2) ![1, 1] 8 = ![-1, 3] := by
    rw [mpVanillaFtrlDual_succ, hy7]
    exact step _ (-1) 3 (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hy9 : mpVanillaFtrlDual (1 / 2) ![1, 1] 9 = ![0, 4] := by
    rw [mpVanillaFtrlDual_succ, hy8]
    exact step _ 0 4 (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hy10 : mpVanillaFtrlDual (1 / 2) ![1, 1] 10 = ![1, 5] := by
    rw [mpVanillaFtrlDual_succ, hy9]
    exact step _ 1 5 (by norm_num [mpEuclMirror, clamp01]) (by norm_num [mpEuclMirror, clamp01])
  have hx10 : mpVanillaFtrlPrimal (1 / 2) ![1, 1] 10 = ![1, 1] := by
    rw [mpVanillaFtrlPrimal_def, hy10]
    ext i; fin_cases i <;> norm_num [mpEuclMirror, clamp01]
  exact ⟨hx0, hx1, hx3, hx6, hx10⟩

end DiscreteVanillaFTRL

end Papers.arxiv_2412_20203
