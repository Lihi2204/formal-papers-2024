module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22563.PolytopeInvariance
public import Papers.arxiv_2410_22563.Lyapunov
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Main Robust-Chaos Theorem for the `n`-Dimensional BCNF and Concrete Examples

This module proves the main robust-chaos result for the `n`-dimensional border-collision normal
form (BCNF) studied by Ghosh and Simpson (`arXiv:2410.22563v1`), combining the perturbed trapping
regions `Ω_ν` from `PolytopeInvariance`, the contracting-invariant expanding cone `Ψ` from `Cone`,
and the directional upper Lyapunov exponent criterion from `Lyapunov`, and instantiates the main
theorem on the paper's concrete three-, ten-, and two-dimensional examples. All results are proved
under standard Lean axioms.

## Main declarations

* `firstCoord_fixedPointX_pos`, `bcnfMap_fixedPointX`, `iterate_bcnfMap_fixedPointX`,
  `fixedPointX_orbit_avoids_switchingManifold`, `fixedPointX_mem_trappingAttractor`:
  fixed-point orbit properties of `X` off the switching manifold `Σ`.
* `bcnf_robust_chaos_perturbedOmega`: explicit-perturbation main theorem on `Ω_ν` with the
  explicit `IsOneDirectionExpanding` hypothesis and explicit witness `X ∈ Λ`.
* `bcnf_robust_chaos`: main robust-chaos theorem in the existential `HasOneUnstableDirection`
  form matching `\label{as:main}` and `\label{th:main}`.
* `example3DaL`, `example3DaR`, `example3D_hasOneUnstableDirection`,
  `example3D_satisfies_main_conditions`, `example3D_robust_chaos`: three-dimensional witness
  (`\label{eq:3dexample}`).
* `example10DaL`, `example10DaR`, `example10D_hasOneUnstableDirection`,
  `example10D_satisfies_main_conditions`, `example10D_robust_chaos`: ten-dimensional witness
  (`\label{eq:10dexample}`).
* `example2DaL`, `example2DaR`, `example2D_hasOneUnstableDirection`,
  `example2D_main_conditions_iff`, `example2D_satisfies_main_conditions`,
  `example2D_robust_chaos`: two-dimensional witness family (`\label{eq:2dexample}`).

## Source correspondence

* `\label{th:main}`, `\label{thm:main}`, `\label{eq:rA}`, `\label{eq:rB}`, `\label{eq:rC}`,
  `\label{eq:mainProof1}`, `\label{eq:mainProof2}`: `bcnf_robust_chaos_perturbedOmega`,
  `bcnf_robust_chaos`.
* `\label{eq:3dexample}`: `example3DaL`, `example3DaR`, `example3D_hasOneUnstableDirection`,
  `example3D_satisfies_main_conditions`, `example3D_robust_chaos`.
* `\label{eq:10dexample}`: `example10DaL`, `example10DaR`, `example10D_hasOneUnstableDirection`,
  `example10D_satisfies_main_conditions`, `example10D_robust_chaos`.
* `\label{eq:2dexample}`: `example2DaL`, `example2DaR`, `example2D_hasOneUnstableDirection`,
  `example2D_main_conditions_iff`, `example2D_satisfies_main_conditions`,
  `example2D_robust_chaos`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2410_22563

/-! ### Orbit Properties of the Right Fixed Point `X` -/

/-- Under the one-direction-of-expansion condition, the right fixed point `X` lies in the open
right half-space `x₁ > 0` (`\label{eq:X}`). -/
lemma firstCoord_fixedPointX_pos {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) :
    0 < firstCoord (fixedPointX aR) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, _, _, _, _⟩
  have hn0 : 0 < n := by omega
  rw [firstCoord_eq_apply _ hn0, fixedPointX_apply]
  simp only [↓reduceIte]
  exact one_div_pos.mpr (bcnfDelta_pos_of_right h)

/-- Under the one-direction-of-expansion condition, `X` is a fixed point of the full BCNF map `f`
(`\label{eq:X}`). -/
lemma bcnfMap_fixedPointX {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) :
    bcnfMap aL aR (fixedPointX aR) = fixedPointX aR := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, _, _, _, _⟩
  rw [bcnfMap_of_firstCoord_nonneg aL aR (firstCoord_fixedPointX_pos h).le]
  exact bcnfRight_fixedPointX (by omega) (bcnfDelta_pos_of_right h).ne'

/-- Every forward iterate of the BCNF map fixes `X` (`\label{eq:X}`). -/
lemma iterate_bcnfMap_fixedPointX {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (j : ℕ) :
    (bcnfMap aL aR)^[j] (fixedPointX aR) = fixedPointX aR := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, bcnfMap_fixedPointX h]

/-- Under the one-direction-of-expansion condition, the forward orbit of `X` never meets the
switching manifold `Σ`. -/
lemma fixedPointX_orbit_avoids_switchingManifold {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (j : ℕ) :
    (bcnfMap aL aR)^[j] (fixedPointX aR) ∉ switchingManifold n := by
  rw [iterate_bcnfMap_fixedPointX h j, mem_switchingManifold_iff]
  exact (firstCoord_fixedPointX_pos h).ne'

/-- If a set `S` contains the right fixed point `X`, then `X` belongs to the associated attractor
`⋂_{k ≥ 0} f^k(S)`. -/
lemma fixedPointX_mem_trappingAttractor {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hX : fixedPointX aR ∈ S) :
    fixedPointX aR ∈ trappingAttractor (bcnfMap aL aR) S := by
  rw [trappingAttractor_def, Set.mem_iInter]
  intro k
  exact ⟨fixedPointX aR, hX, iterate_bcnfMap_fixedPointX h k⟩

/-! ### Main Robust-Chaos Theorem (`\label{th:main}`, `\label{thm:main}`) -/

/-- Explicit-perturbation form of the main robust-chaos theorem for the `n`-dimensional BCNF: for
every sufficiently small `ν > 0`, the perturbed polytope `Ω_ν` is a trapping region whose
attractor `Λ` contains `X` (whose orbit avoids `Σ`), and every point of `Λ` whose forward orbit
avoids `Σ` has positive upper Lyapunov exponent uniformly bounded below by `log c > 0` along every
nonzero vector in `Ψ` (`\label{th:main}`, `\label{eq:rA}`, `\label{eq:rB}`, `\label{eq:rC}`). -/
theorem bcnf_robust_chaos_perturbedOmega {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrB : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / β))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    ∃ (ν₀ : ℝ) (c : ℝ),
      0 < ν₀ ∧ 1 < c ∧
      (∃ v ∈ conePsi n α β r, v ≠ 0) ∧
      ∀ ν : ℝ, 0 < ν → ν < ν₀ →
        let S := perturbedOmega aL aR α r ν
        let Λ := trappingAttractor (bcnfMap aL aR) S
        IsTrappingRegion (bcnfMap aL aR) S ∧
        Λ.Nonempty ∧
        IsCompact Λ ∧
        bcnfMap aL aR '' Λ = Λ ∧
        Λ ⊆ interior S ∧
        fixedPointX aR ∈ Λ ∧
        (∀ j : ℕ, (bcnfMap aL aR)^[j] (fixedPointX aR) ∉ switchingManifold n) ∧
        ∀ x ∈ Λ, (∀ j : ℕ, (bcnfMap aL aR)^[j] x ∉ switchingManifold n) →
          (∀ k : ℕ, DifferentiableAt ℝ ((bcnfMap aL aR)^[k]) x) ∧
          ∀ v ∈ conePsi n α β r, v ≠ 0 →
            (∀ k : ℕ, 1 ≤ k → c ^ k * ‖v‖ ≤ ‖fderiv ℝ ((bcnfMap aL aR)^[k]) x v‖) ∧
            Real.log c ≤ upperLyapunovExp (bcnfMap aL aR) x v ∧
            0 < upperLyapunovExp (bcnfMap aL aR) x v := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  rcases exists_trappingRegion_perturbedOmega_with_fixedPointX h hrA hrC with ⟨ν₀, hν₀, htrapX⟩
  rcases conePsi_contractingInvariant_and_expanding h hrA hrB hrC with ⟨hcon, hexp⟩
  rcases (isExpandingCone_def ..).mp hexp with ⟨_, c, hc, hcexp⟩
  have hinv : IsInvariantCone {bcnfMatrix aL, bcnfMatrix aR} (conePsi n α β r) :=
    hcon.isInvariantCone
  have hv0 : ∃ v ∈ conePsi n α β r, v ≠ 0 :=
    exists_ne_zero_mem_conePsi (by omega) hα.le hβ.le hr0.le
  refine ⟨ν₀, c, hν₀, hc, hv0, fun ν hν0 hνlt ↦ ?_⟩
  rcases htrapX ν hν0 hνlt with ⟨hS, hX_int⟩
  have hcont : Continuous (bcnfMap aL aR) := continuous_bcnfMap aL aR
  exact ⟨hS, trappingAttractor_nonempty hcont hS, isCompact_trappingAttractor hcont hS,
    image_trappingAttractor hcont hS, trappingAttractor_subset_interior hS,
    fixedPointX_mem_trappingAttractor h (interior_subset hX_int),
    fixedPointX_orbit_avoids_switchingManifold h,
    fun x _ horbit ↦ bcnfMap_positive_lyapunov_of_orbit_avoids_Sigma_with_factor
      hc hinv hcexp horbit⟩

/-- Main robust-chaos theorem for the `n`-dimensional BCNF in existential eigenvalue form: under
the one-direction-of-expansion assumption and the three parameter bounds on `r (n - 1)`, the map
`f` admits a trapping region `S` whose compact strictly invariant attractor `Λ ⊆ int(S)` contains
orbits avoiding `Σ`, and every orbit in `Λ` avoiding `Σ` exhibits exponential derivative growth
and a strictly positive directional upper Lyapunov exponent along every nonzero vector in `Ψ`
(`\label{th:main}`, `\label{thm:main}`, `\label{eq:rA}`, `\label{eq:rB}`, `\label{eq:rC}`). -/
theorem bcnf_robust_chaos {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    (h : HasOneUnstableDirection (bcnfMatrix aL) (bcnfMatrix aR) α β r)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrB : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / β))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ),
      IsTrappingRegion (bcnfMap aL aR) S ∧
      let Λ := trappingAttractor (bcnfMap aL aR) S
      Λ.Nonempty ∧
      IsCompact Λ ∧
      bcnfMap aL aR '' Λ = Λ ∧
      Λ ⊆ interior S ∧
      (∃ x ∈ Λ, ∀ j : ℕ, (bcnfMap aL aR)^[j] x ∉ switchingManifold n) ∧
      1 < c ∧
      (∃ v ∈ conePsi n α β r, v ≠ 0) ∧
      ∀ x ∈ Λ, (∀ j : ℕ, (bcnfMap aL aR)^[j] x ∉ switchingManifold n) →
        (∀ k : ℕ, DifferentiableAt ℝ ((bcnfMap aL aR)^[k]) x) ∧
        ∀ v ∈ conePsi n α β r, v ≠ 0 →
          (∀ k : ℕ, 1 ≤ k → c ^ k * ‖v‖ ≤ ‖fderiv ℝ ((bcnfMap aL aR)^[k]) x v‖) ∧
          Real.log c ≤ upperLyapunovExp (bcnfMap aL aR) x v ∧
          0 < upperLyapunovExp (bcnfMap aL aR) x v := by
  rcases (hasOneUnstableDirection_bcnf_iff aL aR α β r).mp h with ⟨lamL, lamR, hExp⟩
  rcases bcnf_robust_chaos_perturbedOmega hExp hrA hrB hrC with
    ⟨ν₀, c, hν₀, hc, hv0, hmain⟩
  rcases hmain (ν₀ / 2) (by linarith) (by linarith) with
    ⟨hS, hne, hcomp, himg, hint, hXmem, hXorb, hlyap⟩
  exact ⟨perturbedOmega aL aR α r (ν₀ / 2), c, hS, hne, hcomp, himg, hint,
    ⟨fixedPointX aR, hXmem, hXorb⟩, hc, hv0, hlyap⟩

/-! ### Private Polynomial Factorization Helpers for Concrete Witnesses -/

private lemma quad_factor_eq (a b : ℂ) :
    (X - C a) * (X - C b) =
      X ^ 2 + C (-(a + b)) * X + C (a * b) := by
  simp only [map_neg, map_add, map_mul]
  ring

private lemma cubic_factor_eq (a b c : ℂ) :
    (X - C a) * ((X - C b) * (X - C c)) =
      X ^ 3 + C (-(a + b + c)) * X ^ 2 + C (a * b + a * c + b * c) * X + C (-(a * b * c)) := by
  simp only [map_neg, map_add, map_mul]
  ring

private lemma X_pow_sub_C_pow_eq_prod {m : ℕ} (hm : m ≠ 0) {w ζ : ℂ}
    (hw : w ≠ 0) (hζ : IsPrimitiveRoot ζ m) :
    X ^ m - C (w ^ m) = ∏ k : Fin m, (X - C (w * ζ ^ k.val)) := by
  let P : Polynomial ℂ := X ^ m - C (w ^ m)
  let Q : Polynomial ℂ := ∏ k : Fin m, (X - C (w * ζ ^ k.val))
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C (w ^ m) hm
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C (w ^ m)
  have hQ_deg : Q.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hcop : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      fun i j ↦ IsCoprime (X - C (w * ζ ^ i.val)) (X - C (w * ζ ^ j.val)) := by
    intro i _ j _ hij
    have hne : w * ζ ^ i.val ≠ w * ζ ^ j.val := by
      intro heq
      have hpow : ζ ^ i.val = ζ ^ j.val := mul_left_cancel₀ hw heq
      exact hij (Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr i.isLt)
        (Finset.mem_range.mpr j.isLt) hpow))
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hdvd_each : ∀ k ∈ (Finset.univ : Finset (Fin m)), X - C (w * ζ ^ k.val) ∣ P := by
    intro k _
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      mul_pow]
    rw [← pow_mul, mul_comm k.val m, pow_mul, hζ.pow_eq_one, one_pow, mul_one, sub_self]
  have hdvd : Q ∣ P := Finset.prod_dvd_of_coprime hcop hdvd_each
  rcases hdvd with ⟨R, hR⟩
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    exact hP_monic.ne_zero hR
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hP_deg, hQ_deg] at hdeg
    omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hR
    rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR_one : R = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    have h0 : R.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hR_deg] using hR_lc
    rw [h0, map_one]
  simpa [P, Q, hR_one] using hR

/-! ### Three-Dimensional Witness (`\label{eq:3dexample}`) -/

/-- Left companion-matrix parameter vector `a^L` of the three-dimensional BCNF example
(`\label{eq:3dexample}`). -/
noncomputable def example3DaL : Fin 3 → ℝ :=
  ![-7 / 5, -1 / 2500, 7 / 12500]

lemma example3DaL_def :
    example3DaL = ![-7 / 5, -1 / 2500, 7 / 12500] := by
  rfl

/-- Right companion-matrix parameter vector `a^R` of the three-dimensional BCNF example
(`\label{eq:3dexample}`). -/
noncomputable def example3DaR : Fin 3 → ℝ :=
  ![29 / 20, 1 / 2500, 29 / 50000]

lemma example3DaR_def :
    example3DaR = ![29 / 20, 1 / 2500, 29 / 50000] := by
  rfl

/-- The three-dimensional BCNF example satisfies the one-direction-of-expansion condition with
`α = 7 / 5`, `β = 29 / 20`, and `r = 1 / 50` (`\label{eq:3dexample}`). -/
theorem example3D_hasOneUnstableDirection :
    HasOneUnstableDirection (bcnfMatrix example3DaL) (bcnfMatrix example3DaR)
      (7 / 5) (29 / 20) (1 / 50) := by
  rw [hasOneUnstableDirection_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨![(1 / 50 : ℂ), -(1 / 50 : ℂ)], (isSingleUnstableEigenvalue_def ..).mpr ⟨?_, ?_⟩⟩
    · rw [charpoly_bcnfMatrix_complex, bcnfCharPoly_def, example3DaL_def]
      rw [Fin.sum_univ_three, Fin.prod_univ_two]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, pow_zero, pow_one, mul_one,
        show (3 - 1 - 0 : ℕ) = 2 by omega, show (3 - 1 - 1 : ℕ) = 1 by omega,
        show (3 - 1 - 2 : ℕ) = 0 by omega]
      rw [cubic_factor_eq]
      have h1 : algebraMap ℝ ℂ (-7 / 5) =
          -((((7 / 5 : ℝ) : ℂ)) + (1 / 50 : ℂ) + -(1 / 50 : ℂ)) := by
        norm_num
      have h2 : algebraMap ℝ ℂ (-1 / 2500) =
          (((7 / 5 : ℝ) : ℂ)) * (1 / 50 : ℂ) + (((7 / 5 : ℝ) : ℂ)) * -(1 / 50 : ℂ) +
            (1 / 50 : ℂ) * -(1 / 50 : ℂ) := by
        norm_num
      have h3 : algebraMap ℝ ℂ (7 / 12500) =
          -((((7 / 5 : ℝ) : ℂ)) * (1 / 50 : ℂ) * -(1 / 50 : ℂ)) := by
        norm_num
      rw [h1, h2, h3]
      ring
    · intro j
      fin_cases j <;> simp
  · refine ⟨![(1 / 50 : ℂ) * Complex.I, -(1 / 50 : ℂ) * Complex.I],
      (isSingleUnstableEigenvalue_def ..).mpr ⟨?_, ?_⟩⟩
    · rw [charpoly_bcnfMatrix_complex, bcnfCharPoly_def, example3DaR_def]
      rw [Fin.sum_univ_three, Fin.prod_univ_two]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, pow_zero, pow_one, mul_one,
        show (3 - 1 - 0 : ℕ) = 2 by omega, show (3 - 1 - 1 : ℕ) = 1 by omega,
        show (3 - 1 - 2 : ℕ) = 0 by omega]
      rw [cubic_factor_eq]
      have h1 : algebraMap ℝ ℂ (29 / 20) =
          -(((-(29 / 20) : ℝ) : ℂ) + (1 / 50 : ℂ) * Complex.I +
            -(1 / 50 : ℂ) * Complex.I) := by
        norm_num
      have h2 : algebraMap ℝ ℂ (1 / 2500) =
          ((-(29 / 20) : ℝ) : ℂ) * ((1 / 50 : ℂ) * Complex.I) +
            ((-(29 / 20) : ℝ) : ℂ) * (-(1 / 50 : ℂ) * Complex.I) +
            ((1 / 50 : ℂ) * Complex.I) * (-(1 / 50 : ℂ) * Complex.I) := by
        push_cast
        ring_nf
        norm_num [Complex.I_sq]
      have h3 : algebraMap ℝ ℂ (29 / 50000) =
          -(((-(29 / 20) : ℝ) : ℂ) * ((1 / 50 : ℂ) * Complex.I) *
            (-(1 / 50 : ℂ) * Complex.I)) := by
        push_cast
        ring_nf
        norm_num [Complex.I_sq]
      rw [h1, h2, h3]
      ring
    · intro j
      fin_cases j <;> simp [Complex.norm_I]

/-- The three-dimensional BCNF example strictly satisfies all three inequalities of the main
theorem (`\label{eq:3dexample}`, `\label{eq:rA}`, `\label{eq:rB}`, `\label{eq:rC}`). -/
theorem example3D_satisfies_main_conditions :
    (1 / 50 : ℝ) * ((3 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / (7 / 5)) ∧
    (1 / 50 : ℝ) * ((3 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / (29 / 20)) ∧
    (1 / 50 : ℝ) * ((3 : ℕ) - 1 : ℝ) < (1 / 10) * (1 / (7 / 5) + 1 / (29 / 20) - 1) := by
  norm_num

/-- Direct instantiation of the main robust-chaos theorem on the three-dimensional BCNF example
(`\label{th:main}`, `\label{eq:3dexample}`). -/
theorem example3D_robust_chaos :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ),
      IsTrappingRegion (bcnfMap example3DaL example3DaR) S ∧
      let Λ := trappingAttractor (bcnfMap example3DaL example3DaR) S
      Λ.Nonempty ∧
      IsCompact Λ ∧
      bcnfMap example3DaL example3DaR '' Λ = Λ ∧
      Λ ⊆ interior S ∧
      (∃ x ∈ Λ, ∀ j : ℕ, (bcnfMap example3DaL example3DaR)^[j] x ∉ switchingManifold 3) ∧
      1 < c ∧
      (∃ v ∈ conePsi 3 (7 / 5) (29 / 20) (1 / 50), v ≠ 0) ∧
      ∀ x ∈ Λ, (∀ j : ℕ, (bcnfMap example3DaL example3DaR)^[j] x ∉ switchingManifold 3) →
        (∀ k : ℕ, DifferentiableAt ℝ ((bcnfMap example3DaL example3DaR)^[k]) x) ∧
        ∀ v ∈ conePsi 3 (7 / 5) (29 / 20) (1 / 50), v ≠ 0 →
          (∀ k : ℕ, 1 ≤ k →
            c ^ k * ‖v‖ ≤ ‖fderiv ℝ ((bcnfMap example3DaL example3DaR)^[k]) x v‖) ∧
          Real.log c ≤ upperLyapunovExp (bcnfMap example3DaL example3DaR) x v ∧
          0 < upperLyapunovExp (bcnfMap example3DaL example3DaR) x v := by
  rcases example3D_satisfies_main_conditions with ⟨hrA, hrB, hrC⟩
  exact bcnf_robust_chaos example3D_hasOneUnstableDirection hrA hrB hrC

/-! ### Ten-Dimensional Witness (`\label{eq:10dexample}`) -/

/-- Left companion-matrix parameter vector `a^L` of the ten-dimensional BCNF example with
eigenvalues `α = 13 / 10` and `r exp(2 k i π / 9)` for `r = 39 / 10000`
(`\label{eq:10dexample}`). -/
noncomputable def example10DaL : Fin 10 → ℝ :=
  ![-(13 / 10), 0, 0, 0, 0, 0, 0, 0, -(39 / 10000) ^ 9, (13 / 10) * (39 / 10000) ^ 9]

lemma example10DaL_def :
    example10DaL =
      ![-(13 / 10), 0, 0, 0, 0, 0, 0, 0, -(39 / 10000) ^ 9, (13 / 10) * (39 / 10000) ^ 9] := by
  rfl

/-- Right companion-matrix parameter vector `a^R` of the ten-dimensional BCNF example with
eigenvalues `-β = -17 / 10` and `r exp((2 k + 1) i π / 9)` for `r = 39 / 10000`
(`\label{eq:10dexample}`). -/
noncomputable def example10DaR : Fin 10 → ℝ :=
  ![17 / 10, 0, 0, 0, 0, 0, 0, 0, (39 / 10000) ^ 9, (17 / 10) * (39 / 10000) ^ 9]

lemma example10DaR_def :
    example10DaR =
      ![17 / 10, 0, 0, 0, 0, 0, 0, 0, (39 / 10000) ^ 9, (17 / 10) * (39 / 10000) ^ 9] := by
  rfl

/-- The ten-dimensional BCNF example satisfies the one-direction-of-expansion condition with
`α = 13 / 10`, `β = 17 / 10`, and `r = 39 / 10000` (`\label{eq:10dexample}`). -/
theorem example10D_hasOneUnstableDirection :
    HasOneUnstableDirection (bcnfMatrix example10DaL) (bcnfMatrix example10DaR)
      (13 / 10) (17 / 10) (39 / 10000) := by
  let r₀ : ℝ := 39 / 10000
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 9)
  have hζ : IsPrimitiveRoot ζ 9 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 9 (by norm_num)
  have hnorm_ζ : ‖ζ‖ = 1 := by
    have hrew : (2 * Real.pi * Complex.I / 9 : ℂ) = ((2 * Real.pi / 9 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [show ζ = Complex.exp (((2 * Real.pi / 9 : ℝ) : ℂ) * Complex.I) by simp [ζ, hrew]]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hasOneUnstableDirection_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨fun k : Fin 9 ↦ (r₀ : ℂ) * ζ ^ k.val,
      (isSingleUnstableEigenvalue_def ..).mpr ⟨?_, ?_⟩⟩
    · rw [charpoly_bcnfMatrix_complex, bcnfCharPoly_def, example10DaL_def]
      have hfac := X_pow_sub_C_pow_eq_prod (by norm_num : (9 : ℕ) ≠ 0)
        (by norm_num [r₀] : (r₀ : ℂ) ≠ 0) hζ
      rw [← hfac]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_neg, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        map_zero, zero_mul, zero_add, map_neg, map_mul, map_pow]
      have ha0 : algebraMap ℝ ℂ (13 / 10) = ((13 / 10 : ℝ) : ℂ) := rfl
      have hr : algebraMap ℝ ℂ (39 / 10000) = (r₀ : ℂ) := rfl
      rw [ha0, hr]
      ring
    · intro k
      rw [norm_mul, norm_pow, hnorm_ζ, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num [r₀] : 0 ≤ r₀)]
  · let ω : ℂ := Complex.exp (Real.pi * Complex.I / 9)
    have hnorm_ω : ‖ω‖ = 1 := by
      have hrew : (Real.pi * Complex.I / 9 : ℂ) = ((Real.pi / 9 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [show ω = Complex.exp (((Real.pi / 9 : ℝ) : ℂ) * Complex.I) by simp [ω, hrew]]
      exact Complex.norm_exp_ofReal_mul_I _
    have hω_pow : ω ^ 9 = -1 := by
      rw [show ω ^ 9 = Complex.exp (9 * (Real.pi * Complex.I / 9)) by
        simpa [ω] using (Complex.exp_nat_mul (Real.pi * Complex.I / 9) 9).symm]
      have harg : (9 : ℂ) * (Real.pi * Complex.I / 9) = Real.pi * Complex.I := by ring
      rw [harg]
      exact Complex.exp_pi_mul_I
    have hw_ne : (r₀ : ℂ) * ω ≠ 0 :=
      mul_ne_zero (by norm_num [r₀]) (Complex.exp_ne_zero _)
    refine ⟨fun k : Fin 9 ↦ ((r₀ : ℂ) * ω) * ζ ^ k.val,
      (isSingleUnstableEigenvalue_def ..).mpr ⟨?_, ?_⟩⟩
    · rw [charpoly_bcnfMatrix_complex, bcnfCharPoly_def, example10DaR_def]
      have hfac := X_pow_sub_C_pow_eq_prod (by norm_num : (9 : ℕ) ≠ 0) hw_ne hζ
      rw [← hfac, mul_pow, hω_pow, mul_neg_one, map_neg, sub_neg_eq_add]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.map_mul, Polynomial.map_C, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        map_zero, zero_mul, zero_add, map_mul, map_pow]
      have ha0 : algebraMap ℝ ℂ (17 / 10) = ((17 / 10 : ℝ) : ℂ) := rfl
      have hneg : (((-(17 / 10) : ℝ) : ℂ)) = -((17 / 10 : ℝ) : ℂ) := by push_cast; ring
      have hr : algebraMap ℝ ℂ (39 / 10000) = (r₀ : ℂ) := rfl
      rw [ha0, hneg, map_neg, hr]
      ring
    · intro k
      rw [norm_mul, norm_mul, norm_pow, hnorm_ω, hnorm_ζ, one_pow, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num [r₀] : 0 ≤ r₀)]

/-- The ten-dimensional BCNF example strictly satisfies all three inequalities of the main theorem
(`\label{eq:10dexample}`, `\label{eq:rA}`, `\label{eq:rB}`, `\label{eq:rC}`). -/
theorem example10D_satisfies_main_conditions :
    (39 / 10000 : ℝ) * ((10 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / (13 / 10)) ∧
    (39 / 10000 : ℝ) * ((10 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / (17 / 10)) ∧
    (39 / 10000 : ℝ) * ((10 : ℕ) - 1 : ℝ) < (1 / 10) * (1 / (13 / 10) + 1 / (17 / 10) - 1) := by
  norm_num

/-- Direct instantiation of the main robust-chaos theorem on the ten-dimensional BCNF example
(`\label{th:main}`, `\label{eq:10dexample}`). -/
theorem example10D_robust_chaos :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 10))) (c : ℝ),
      IsTrappingRegion (bcnfMap example10DaL example10DaR) S ∧
      let Λ := trappingAttractor (bcnfMap example10DaL example10DaR) S
      Λ.Nonempty ∧
      IsCompact Λ ∧
      bcnfMap example10DaL example10DaR '' Λ = Λ ∧
      Λ ⊆ interior S ∧
      (∃ x ∈ Λ, ∀ j : ℕ, (bcnfMap example10DaL example10DaR)^[j] x ∉ switchingManifold 10) ∧
      1 < c ∧
      (∃ v ∈ conePsi 10 (13 / 10) (17 / 10) (39 / 10000), v ≠ 0) ∧
      ∀ x ∈ Λ, (∀ j : ℕ, (bcnfMap example10DaL example10DaR)^[j] x ∉ switchingManifold 10) →
        (∀ k : ℕ, DifferentiableAt ℝ ((bcnfMap example10DaL example10DaR)^[k]) x) ∧
        ∀ v ∈ conePsi 10 (13 / 10) (17 / 10) (39 / 10000), v ≠ 0 →
          (∀ k : ℕ, 1 ≤ k →
            c ^ k * ‖v‖ ≤ ‖fderiv ℝ ((bcnfMap example10DaL example10DaR)^[k]) x v‖) ∧
          Real.log c ≤ upperLyapunovExp (bcnfMap example10DaL example10DaR) x v ∧
          0 < upperLyapunovExp (bcnfMap example10DaL example10DaR) x v := by
  rcases example10D_satisfies_main_conditions with ⟨hrA, hrB, hrC⟩
  exact bcnf_robust_chaos example10D_hasOneUnstableDirection hrA hrB hrC

/-! ### Two-Dimensional Witness Family (`\label{eq:2dexample}`) -/

/-- Left companion-matrix parameter vector `a^L` of the two-dimensional BCNF family with
eigenvalues `α = 13 / 10` and `μL` (`\label{eq:2dexample}`). -/
noncomputable def example2DaL (μL : ℝ) : Fin 2 → ℝ :=
  ![-(13 / 10) - μL, (13 / 10) * μL]

lemma example2DaL_def (μL : ℝ) :
    example2DaL μL = ![-(13 / 10) - μL, (13 / 10) * μL] := by
  rfl

/-- Right companion-matrix parameter vector `a^R` of the two-dimensional BCNF family with
eigenvalues `-β = -13 / 10` and `μR` (`\label{eq:2dexample}`). -/
noncomputable def example2DaR (μR : ℝ) : Fin 2 → ℝ :=
  ![13 / 10 - μR, -(13 / 10) * μR]

lemma example2DaR_def (μR : ℝ) :
    example2DaR μR = ![13 / 10 - μR, -(13 / 10) * μR] := by
  rfl

/-- The two-dimensional BCNF family satisfies the one-direction-of-expansion condition with
`α = β = 13 / 10` whenever `0 < r < 1` and `|μL|, |μR| ≤ r` (`\label{eq:2dexample}`). -/
theorem example2D_hasOneUnstableDirection {r μL μR : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hμL : |μL| ≤ r) (hμR : |μR| ≤ r) :
    HasOneUnstableDirection (bcnfMatrix (example2DaL μL)) (bcnfMatrix (example2DaR μR))
      (13 / 10) (13 / 10) r := by
  rw [hasOneUnstableDirection_def]
  refine ⟨by norm_num, by norm_num, by norm_num, hr0, hr1, ?_, ?_⟩
  · refine ⟨![(μL : ℂ)], (isSingleUnstableEigenvalue_def ..).mpr ⟨?_, ?_⟩⟩
    · rw [charpoly_bcnfMatrix_complex, bcnfCharPoly_def, example2DaL_def]
      rw [Fin.sum_univ_two, Fin.prod_univ_one]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        pow_zero, pow_one, mul_one,
        show (2 - 1 - 0 : ℕ) = 1 by omega, show (2 - 1 - 1 : ℕ) = 0 by omega]
      rw [quad_factor_eq]
      have h1 : algebraMap ℝ ℂ (-(13 / 10) - μL) = -(((13 / 10 : ℝ) : ℂ) + (μL : ℂ)) := by
        change ((-(13 / 10) - μL : ℝ) : ℂ) = _
        push_cast
        ring
      have h2 : algebraMap ℝ ℂ ((13 / 10) * μL) = ((13 / 10 : ℝ) : ℂ) * (μL : ℂ) := by
        change (((13 / 10) * μL : ℝ) : ℂ) = _
        push_cast
        ring
      rw [h1, h2]
      ring
    · intro j
      fin_cases j
      simpa [Complex.norm_real, Real.norm_eq_abs] using hμL
  · refine ⟨![(μR : ℂ)], (isSingleUnstableEigenvalue_def ..).mpr ⟨?_, ?_⟩⟩
    · rw [charpoly_bcnfMatrix_complex, bcnfCharPoly_def, example2DaR_def]
      rw [Fin.sum_univ_two, Fin.prod_univ_one]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        pow_zero, pow_one, mul_one,
        show (2 - 1 - 0 : ℕ) = 1 by omega, show (2 - 1 - 1 : ℕ) = 0 by omega]
      rw [quad_factor_eq]
      have h1 : algebraMap ℝ ℂ (13 / 10 - μR) = -(((-(13 / 10) : ℝ) : ℂ) + (μR : ℂ)) := by
        change ((13 / 10 - μR : ℝ) : ℂ) = _
        push_cast
        ring
      have h2 : algebraMap ℝ ℂ (-(13 / 10) * μR) = ((-(13 / 10) : ℝ) : ℂ) * (μR : ℂ) := by
        change ((-(13 / 10) * μR : ℝ) : ℂ) = _
        push_cast
        ring
      rw [h1, h2]
      ring
    · intro j
      fin_cases j
      simpa [Complex.norm_real, Real.norm_eq_abs] using hμR

/-- Exact threshold characterization of the three main-theorem inequalities for the
two-dimensional example `α = β = 13 / 10`: all three hold if and only if `r < 7 / 130`
(`\label{eq:2dexample}`, `\label{eq:rA}`, `\label{eq:rB}`, `\label{eq:rC}`). -/
theorem example2D_main_conditions_iff (r : ℝ) :
    (r * ((2 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / (13 / 10)) ∧
      r * ((2 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / (13 / 10)) ∧
      r * ((2 : ℕ) - 1 : ℝ) < (1 / 10) * (1 / (13 / 10) + 1 / (13 / 10) - 1)) ↔
      r < 7 / 130 := by
  constructor
  · intro h
    linarith [h.2.2]
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The two-dimensional BCNF example with `α = β = 13 / 10` strictly satisfies all three
inequalities of the main theorem at `r = 1 / 20` (`\label{eq:2dexample}`, `\label{eq:rA}`,
`\label{eq:rB}`, `\label{eq:rC}`). -/
theorem example2D_satisfies_main_conditions :
    (1 / 20 : ℝ) * ((2 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / (13 / 10)) ∧
    (1 / 20 : ℝ) * ((2 : ℕ) - 1 : ℝ) < (3 / 7) * (1 - 1 / (13 / 10)) ∧
    (1 / 20 : ℝ) * ((2 : ℕ) - 1 : ℝ) < (1 / 10) * (1 / (13 / 10) + 1 / (13 / 10) - 1) := by
  norm_num

/-- Direct instantiation of the main robust-chaos theorem across the square `|μL|, |μR| ≤ 1 / 20`
for the two-dimensional BCNF example `α = β = 13 / 10` (`\label{th:main}`,
`\label{eq:2dexample}`). -/
theorem example2D_robust_chaos {μL μR : ℝ} (hμL : |μL| ≤ 1 / 20) (hμR : |μR| ≤ 1 / 20) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (c : ℝ),
      IsTrappingRegion (bcnfMap (example2DaL μL) (example2DaR μR)) S ∧
      let Λ := trappingAttractor (bcnfMap (example2DaL μL) (example2DaR μR)) S
      Λ.Nonempty ∧
      IsCompact Λ ∧
      bcnfMap (example2DaL μL) (example2DaR μR) '' Λ = Λ ∧
      Λ ⊆ interior S ∧
      (∃ x ∈ Λ, ∀ j : ℕ, (bcnfMap (example2DaL μL) (example2DaR μR))^[j] x ∉
        switchingManifold 2) ∧
      1 < c ∧
      (∃ v ∈ conePsi 2 (13 / 10) (13 / 10) (1 / 20), v ≠ 0) ∧
      ∀ x ∈ Λ, (∀ j : ℕ, (bcnfMap (example2DaL μL) (example2DaR μR))^[j] x ∉
          switchingManifold 2) →
        (∀ k : ℕ, DifferentiableAt ℝ ((bcnfMap (example2DaL μL) (example2DaR μR))^[k]) x) ∧
        ∀ v ∈ conePsi 2 (13 / 10) (13 / 10) (1 / 20), v ≠ 0 →
          (∀ k : ℕ, 1 ≤ k →
            c ^ k * ‖v‖ ≤
              ‖fderiv ℝ ((bcnfMap (example2DaL μL) (example2DaR μR))^[k]) x v‖) ∧
          Real.log c ≤ upperLyapunovExp (bcnfMap (example2DaL μL) (example2DaR μR)) x v ∧
          0 < upperLyapunovExp (bcnfMap (example2DaL μL) (example2DaR μR)) x v := by
  rcases example2D_satisfies_main_conditions with ⟨hrA, hrB, hrC⟩
  exact bcnf_robust_chaos
    (example2D_hasOneUnstableDirection (by norm_num) (by norm_num) hμL hμR) hrA hrB hrC

end Papers.arxiv_2410_22563
