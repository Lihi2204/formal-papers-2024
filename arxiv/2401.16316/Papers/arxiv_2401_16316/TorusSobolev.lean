module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v2),
   https://arxiv.org/abs/2401.16316v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import PaperLib.Analysis.TorusSobolev.Fractional
public import Papers.arxiv_2401_16316.ConvexSplitting
public import Papers.arxiv_2401_16316.TorusSpaces
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import PaperLib.Analysis.TorusSobolev.FractionalEmbedding
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Torus Sobolev Embeddings, Fatou Regularity, and Time-Space Interpolation

Continuous embeddings between periodic classical spaces `TorusCk m` ($C^m_{\mathrm{per}}(\Omega)$)
and periodic Sobolev spaces `UnitAddTorus.PeriodicSobolev 2 1 m` ($H^m_{\mathrm{per}}(\Omega)$),
Sobolev embedding $H^m_{\mathrm{per}}(\Omega) \hookrightarrow C^k_{\mathrm{per}}(\Omega)$ for
$m > k + 1$, Fatou membership under uniform $C^m$ limits, Lions--Magenes
$L^2(0,T; H^2) \cap H^1(0,T; L^2) \hookrightarrow L^\infty(0,T; H^1)$ bounds, and uniform
$C^k_{\mathrm{per}}$ bounds for compositions with the Flory--Huggins derivative.

## Main declarations

- `Papers.arxiv_2401_16316.TorusCk.toPeriodicSobolev`: continuous embedding
  $C^m_{\mathrm{per}}(\Omega) \to L(H^m_{\mathrm{per}}(\Omega))$.
- `Papers.arxiv_2401_16316.periodicSobolevToTorusCk`: continuous Sobolev embedding
  $H^m_{\mathrm{per}}(\Omega) \to C^k_{\mathrm{per}}(\Omega)$ for $k + 1 < m$.
- `Papers.arxiv_2401_16316.memPeriodicSobolev_of_tendsto` and
  `Papers.arxiv_2401_16316.torusCk4_of_tendsto_torusCk6`: Fatou Sobolev/$C^4_{\mathrm{per}}$
  regularity from uniform $C^6_{\mathrm{per}}$ bounds.
- `Papers.arxiv_2401_16316.lions_magenes_h1_bound`: uniform-in-time $H^1_{\mathrm{per}}$ bound
  for $H^1_t C^0_x \cap L^2_t C^2_x$ trajectories.
- `Papers.arxiv_2401_16316.floryHugginsDeriv_torusCk`: $C^k_{\mathrm{per}}$ regularity and
  norm estimate for $\ln((1+u)/(1-u))$ under separation $1 \pm u \ge \epsilon_0$.

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v2), Section 2.2--2.3:
  Sobolev consequences of `\label{assumption:regularity.1}` and `\label{assumption:separation}`.

## Formalization notes

None in the results established in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter TopologicalSpace Complex
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Complexification and Fourier Coefficients of `TorusCk` Derivatives -/

private lemma mFourierCoeff_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UnitAddTorus (Fin 2) → E} (h : f =ᵐ[volume] g) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff f n = UnitAddTorus.mFourierCoeff g n := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

namespace TorusCk

/-- Uniqueness of continuous torus functions agreeing in `L²`. -/
theorem eq_of_toPeriodicL2_eq {k₁ k₂ : ℕ} {u : TorusCk k₁} {v : TorusCk k₂}
    (h : toPeriodicL2 u = toPeriodicL2 v) (z : UnitAddTorus (Fin 2)) :
    u z = v z := by
  have hae : (u : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] v := by
    have hu := toPeriodicL2_ae u
    have hv := toPeriodicL2_ae v
    rw [h] at hu
    exact hu.symm.trans hv
  have hae_univ : (u : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume.restrict Set.univ] v := by
    rwa [Measure.restrict_univ]
  exact Measure.eqOn_open_of_ae_eq hae_univ isOpen_univ u.continuous.continuousOn
    v.continuous.continuousOn (Set.mem_univ z)

theorem toPeriodicL2_injective {k : ℕ} :
    Function.Injective (toPeriodicL2 (k := k)) := fun _ _ h ↦
  ext (eq_of_toPeriodicL2_eq h)

@[simp]
theorem toPeriodicL2_toLowerL {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (u : TorusCk k₂) :
    toPeriodicL2 (toLowerL h u) = toPeriodicL2 u := by
  apply Lp.ext
  have hae := toPeriodicL2_ae (toLowerL h u)
  have hae' := toPeriodicL2_ae u
  refine (UnitAddTorus.ae_periodicBoxMeasure_iff (d := 2) zero_lt_one).mpr ?_
  filter_upwards [hae, hae'] with z hz1 hz2
  rw [hz1, hz2, toLowerL_apply]

private def toComplexPeriodicLp {k : ℕ} (u : TorusCk k) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2)))
    (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one (toPeriodicL2 u))

private lemma toComplexPeriodicLp_ae {k : ℕ} (u : TorusCk k) :
    (toComplexPeriodicLp u : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun z ↦ (u z : ℂ) := by
  dsimp only [toComplexPeriodicLp]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL
      (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one (toPeriodicL2 u)),
    UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one (toPeriodicL2 u), toPeriodicL2_ae u] with
      z h1 h2 h3
  rw [h1, Complex.ofRealCLM_apply, h2, h3]

private lemma mFourierCoeff_toComplexPeriodicLp {k : ℕ} (u : TorusCk k) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (toComplexPeriodicLp u) n =
      UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n :=
  mFourierCoeff_congr_ae (toComplexPeriodicLp_ae u) n

private lemma mFourierCoeff_toPeriodicL2_eq {k : ℕ} (u : TorusCk k) (n : Fin 2 → ℤ) :
    ((UnitAddTorus.torusCosCoeff (toPeriodicL2 u) n : ℝ) : ℂ) +
        ((UnitAddTorus.torusSinCoeff (toPeriodicL2 u) n : ℝ) : ℂ) * Complex.I =
      UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n := by
  rw [← UnitAddTorus.mFourierCoeff_ofReal_periodicL2 (toPeriodicL2 u) n]
  exact mFourierCoeff_toComplexPeriodicLp u n

private lemma mFourierCoeff_partialDerivL (i : Fin 2) {k : ℕ} (u : TorusCk (k + 1))
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ (partialDerivL i u z : ℂ)) n =
      (2 * Real.pi * Complex.I * (n i : ℂ)) *
        UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n := by
  have hfg : ∀ z, HasDerivAt
      (fun t : ℝ ↦ (u (z + fun j ↦
        ((t * (Pi.single (M := fun _ ↦ ℝ) i 1 j) : ℝ) : UnitAddCircle)) : ℂ))
      (partialDerivL i u z : ℂ) 0 := fun z ↦ by
    have hfg0 : HasDerivAt
        (fun t : ℝ ↦ u (z + fun j ↦
          ((t * (Pi.single (M := fun _ ↦ ℝ) i 1 j) : ℝ) : UnitAddCircle)))
        (partialDerivL i u z) 0 := by
      convert hasDerivAt_partialDerivL i u z using 2 with t
      simp [Pi.single_apply]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfg0
  have hm := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
    (Complex.continuous_ofReal.comp u.continuous)
    (Complex.continuous_ofReal.comp (partialDerivL i u).continuous) hfg n
  have hsum : ∑ j : Fin 2, (n j : ℂ) * ((Pi.single (M := fun _ ↦ ℝ) i 1 j : ℝ) : ℂ) = n i := by
    fin_cases i <;> simp
  rw [hsum, smul_eq_mul] at hm
  exact hm

/-- Iterated coordinate partial derivative `∂_i^m : TorusCk m →L[ℝ] TorusCk 0`. -/
def iterPartialDerivL (i : Fin 2) : (m : ℕ) → TorusCk m →L[ℝ] TorusCk 0
  | 0 => ContinuousLinearMap.id ℝ (TorusCk 0)
  | m + 1 => (iterPartialDerivL i m).comp (partialDerivL i)

private lemma norm_iterPartialDerivL_le (i : Fin 2) :
    ∀ (m : ℕ) (u : TorusCk m), ‖iterPartialDerivL i m u‖ ≤ 3 ^ m * ‖u‖
  | 0, u => by simp [iterPartialDerivL]
  | m + 1, u => by
    have hm := norm_iterPartialDerivL_le i m (partialDerivL i u)
    have hpd : ‖partialDerivL i u‖ ≤ 3 * ‖u‖ := norm_partialDerivL_le i u
    calc ‖iterPartialDerivL i (m + 1) u‖
        = ‖iterPartialDerivL i m (partialDerivL i u)‖ := rfl
      _ ≤ 3 ^ m * ‖partialDerivL i u‖ := hm
      _ ≤ 3 ^ m * (3 * ‖u‖) := mul_le_mul_of_nonneg_left hpd (by positivity)
      _ = 3 ^ (m + 1) * ‖u‖ := by ring

private lemma mFourierCoeff_iterPartialDerivL (i : Fin 2) :
    ∀ (m : ℕ) (u : TorusCk m) (n : Fin 2 → ℤ),
      UnitAddTorus.mFourierCoeff (fun z ↦ (iterPartialDerivL i m u z : ℂ)) n =
        (2 * Real.pi * Complex.I * (n i : ℂ)) ^ m *
          UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n
  | 0, u, n => by simp [iterPartialDerivL]
  | m + 1, u, n => by
    have hm := mFourierCoeff_iterPartialDerivL i m (partialDerivL i u) n
    rw [iterPartialDerivL, ContinuousLinearMap.comp_apply, hm, mFourierCoeff_partialDerivL]
    ring

private lemma mFourierCoeff_laplacianL {k : ℕ} (u : TorusCk (k + 2)) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ (laplacianL u z : ℂ)) n =
      -(UnitAddTorus.periodicFreqSq 1 n : ℂ) *
        UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n := by
  have hi0 : Integrable (fun z ↦ (partialDerivL 0 (partialDerivL 0 u) z : ℂ))
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (Complex.continuous_ofReal.comp
      (partialDerivL 0 (partialDerivL 0 u)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi1 : Integrable (fun z ↦ (partialDerivL 1 (partialDerivL 1 u) z : ℂ))
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (Complex.continuous_ofReal.comp
      (partialDerivL 1 (partialDerivL 1 u)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hfun : (fun z ↦ (laplacianL u z : ℂ)) =
      (fun z ↦ (partialDerivL 0 (partialDerivL 0 u) z : ℂ)) +
        (fun z ↦ (partialDerivL 1 (partialDerivL 1 u) z : ℂ)) := by
    ext z
    simp [laplacianL_apply]
  rw [hfun, UnitAddTorus.mFourierCoeff_add hi0 hi1 n,
    mFourierCoeff_partialDerivL, mFourierCoeff_partialDerivL,
    mFourierCoeff_partialDerivL, mFourierCoeff_partialDerivL,
    UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_two]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (2 * ↑Real.pi * Complex.I * ↑(n 0)) *
        ((2 * ↑Real.pi * Complex.I * ↑(n 0)) *
          UnitAddTorus.mFourierCoeff (fun z ↦ ↑(u z)) n) +
      (2 * ↑Real.pi * Complex.I * ↑(n 1)) *
        ((2 * ↑Real.pi * Complex.I * ↑(n 1)) *
          UnitAddTorus.mFourierCoeff (fun z ↦ ↑(u z)) n)
      = Complex.I ^ 2 * ((2 * ↑Real.pi * ↑(n 0) / 1) ^ 2 +
          (2 * ↑Real.pi * ↑(n 1) / 1) ^ 2) *
          UnitAddTorus.mFourierCoeff (fun z ↦ ↑(u z)) n := by ring
    _ = -((2 * ↑Real.pi * ↑(n 0) / 1) ^ 2 + (2 * ↑Real.pi * ↑(n 1) / 1) ^ 2) *
          UnitAddTorus.mFourierCoeff (fun z ↦ ↑(u z)) n := by rw [hI2]; ring

/-! ### 2. Continuous Embedding `TorusCk m →L[ℝ] PeriodicSobolev 2 1 m` -/

private lemma torusBracketSq_pow_le_two_coords (m : ℕ) (n : Fin 2 → ℤ) :
    UnitAddTorus.torusBracketSq n ^ m ≤
      (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * ((n 0 : ℝ) ^ (2 * m) + (n 1 : ℝ) ^ (2 * m))) := by
  have hsq : UnitAddTorus.torusBracketSq n = 1 + ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) := by
    rw [UnitAddTorus.torusBracketSq_apply, Fin.sum_univ_two]
  have hnorm_le : ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) ^ m ≤
      (2 : ℝ) ^ m * ((n 0 : ℝ) ^ (2 * m) + (n 1 : ℝ) ^ (2 * m)) := by
    have hadd := add_pow_le (sq_nonneg (n 0 : ℝ)) (sq_nonneg (n 1 : ℝ)) m
    have hpow2 : ∀ x : ℝ, (x ^ 2) ^ m = x ^ (2 * m) := fun x ↦ by rw [← pow_mul]
    rw [hpow2, hpow2] at hadd
    exact hadd.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.sub_le m 1)) (by rw [pow_mul, pow_mul]; positivity))
  have hadd1 := add_pow_le zero_le_one (by positivity : 0 ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) m
  rw [one_pow] at hadd1
  calc UnitAddTorus.torusBracketSq n ^ m
      = (1 + ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2)) ^ m := by rw [hsq]
    _ ≤ (2 : ℝ) ^ (m - 1) * (1 + ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) ^ m) := hadd1
    _ ≤ (2 : ℝ) ^ m * (1 + ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.sub_le m 1)) (by positivity)
    _ ≤ (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * ((n 0 : ℝ) ^ (2 * m) + (n 1 : ℝ) ^ (2 * m))) := by
        gcongr

private lemma memFracSobolev_toComplexPeriodicLp {m : ℕ} (u : TorusCk m) :
    UnitAddTorus.MemFracSobolev (m : ℝ) (toComplexPeriodicLp u) := by
  refine UnitAddTorus.memFracSobolev_nat_of_contDiff_ae ?_ (toComplexPeriodicLp_ae u)
  have hcomp : (fun x : Fin 2 → ℝ ↦ (u (fun i ↦ (x i : UnitAddCircle)) : ℂ)) =
      Complex.ofRealCLM ∘ torusLift u := by
    funext x
    rw [Function.comp_apply, torusLift_apply]
    rfl
  rw [hcomp]
  exact Complex.ofRealCLM.contDiff.comp u.contDiff

private lemma memPeriodicSobolev_toPeriodicL2 {m : ℕ} (u : TorusCk m) :
    UnitAddTorus.MemPeriodicSobolev 1 m (toPeriodicL2 u) :=
  (UnitAddTorus.memFracSobolev_ofReal_iff_memPeriodicSobolev (toPeriodicL2 u)).mp
    (memFracSobolev_toComplexPeriodicLp u)

private lemma sq_norm_mFourierCoeff_eq {k : ℕ} (u : TorusCk k) (n : Fin 2 → ℤ) :
    ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 =
      UnitAddTorus.torusCosCoeff (toPeriodicL2 u) n ^ 2 +
        UnitAddTorus.torusSinCoeff (toPeriodicL2 u) n ^ 2 := by
  rw [← mFourierCoeff_toPeriodicL2_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma hasSum_sq_mFourierCoeff_torus {k : ℕ} (u : TorusCk k) :
    HasSum (fun n : Fin 2 → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2)
      (‖toPeriodicL2 u‖ ^ 2) := by
  refine (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one (toPeriodicL2 u)).congr_fun
    fun n ↦ ?_
  rw [one_pow, one_mul, sq_norm_mFourierCoeff_eq]

/-- Norm constant bounding `‖toPeriodicSobolev u‖ ≤ sobolevCkNormConst m * ‖u‖`. -/
def sobolevCkNormConst (m : ℕ) : ℝ :=
  (2 * Real.pi) ^ m * Real.sqrt ((2 : ℝ) ^ m * (1 + 2 * (2 : ℝ) ^ m * (3 : ℝ) ^ (2 * m)))

theorem sobolevCkNormConst_pos (m : ℕ) : 0 < sobolevCkNormConst m := by
  unfold sobolevCkNormConst
  have hpi : 0 < 2 * Real.pi := by positivity
  have hrad : 0 < (2 : ℝ) ^ m * (1 + 2 * (2 : ℝ) ^ m * (3 : ℝ) ^ (2 * m)) := by positivity
  exact mul_pos (pow_pos hpi m) (Real.sqrt_pos.mpr hrad)

/-- Continuous linear embedding `TorusCk m →L[ℝ] UnitAddTorus.PeriodicSobolev 2 1 m`. -/
def toPeriodicSobolev {m : ℕ} :
    TorusCk m →L[ℝ] UnitAddTorus.PeriodicSobolev 2 1 m :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨toPeriodicL2 u, memPeriodicSobolev_toPeriodicL2 u⟩
      map_add' := fun u v ↦ UnitAddTorus.PeriodicSobolev.ext <| by
        change toPeriodicL2 (u + v) = toPeriodicL2 u + toPeriodicL2 v
        exact map_add toPeriodicL2 u v
      map_smul' := fun c u ↦ UnitAddTorus.PeriodicSobolev.ext <| by
        change toPeriodicL2 (c • u) = c • toPeriodicL2 u
        exact map_smul toPeriodicL2 c u }
    (sobolevCkNormConst m) fun u ↦ by
      let P : UnitAddTorus.PeriodicSobolev 2 1 m :=
        ⟨toPeriodicL2 u, memPeriodicSobolev_toPeriodicL2 u⟩
      let F : UnitAddTorus.FracSobolev (Fin 2) (m : ℝ) := P.toFracSobolev
      change ‖P‖ ≤ sobolevCkNormConst m * ‖u‖
      have h0 := hasSum_sq_mFourierCoeff_torus u
      have hcoord : ∀ i : Fin 2,
          HasSum (fun n : Fin 2 → ℤ ↦
              (2 * Real.pi) ^ (2 * m) * (n i : ℝ) ^ (2 * m) *
                ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2)
            (‖toPeriodicL2 (iterPartialDerivL i m u)‖ ^ 2) := fun i ↦ by
        refine (hasSum_sq_mFourierCoeff_torus (iterPartialDerivL i m u)).congr_fun fun n ↦ ?_
        rw [mFourierCoeff_iterPartialDerivL, norm_mul, norm_pow, mul_pow]
        have hf : (‖(2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ))‖ ^ m) ^ 2 =
            (2 * Real.pi) ^ (2 * m) * (n i : ℝ) ^ (2 * m) := by
          have h1 : ‖(2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ))‖ =
              2 * Real.pi * |(n i : ℝ)| := by
            simp [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          rw [← pow_mul, mul_comm m 2, h1, mul_pow, pow_mul (2 * Real.pi),
            pow_mul (|(n i : ℝ)|), sq_abs, ← pow_mul (2 * Real.pi), ← pow_mul (n i : ℝ)]
        rw [mul_pow, hf, mul_pow]
      have hcoord_le : ∀ i : Fin 2,
          Summable (fun n : Fin 2 → ℤ ↦ (n i : ℝ) ^ (2 * m) *
            ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2) ∧
          ∑' n : Fin 2 → ℤ, (n i : ℝ) ^ (2 * m) *
            ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 ≤
            (3 ^ m * ‖u‖) ^ 2 := fun i ↦ by
        have hpos : 0 < (2 * Real.pi) ^ (2 * m) := by positivity
        have h1ge : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * m) :=
          one_le_pow₀ (by linarith [Real.two_le_pi])
        have hs : Summable (fun n : Fin 2 → ℤ ↦ (n i : ℝ) ^ (2 * m) *
            ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2) := by
          refine ((hcoord i).summable.mul_left (((2 * Real.pi) ^ (2 * m))⁻¹)).congr
            fun n ↦ ?_
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        refine ⟨hs, ?_⟩
        have hsum_eq : ∑' n, (2 * Real.pi) ^ (2 * m) * (n i : ℝ) ^ (2 * m) *
            ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 ≤ (3 ^ m * ‖u‖) ^ 2 := by
          rw [(hcoord i).tsum_eq]
          have hl2 := (norm_toPeriodicL2_le (iterPartialDerivL i m u)).trans
            (norm_iterPartialDerivL_le i m u)
          exact pow_le_pow_left₀ (norm_nonneg _) hl2 2
        have hle1 : ∑' n, (n i : ℝ) ^ (2 * m) *
            ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 ≤
            ∑' n, (2 * Real.pi) ^ (2 * m) * (n i : ℝ) ^ (2 * m) *
              ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hs (hcoord i).summable
          have hnn : 0 ≤ (n i : ℝ) ^ (2 * m) *
              ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 := by
            rw [pow_mul]
            positivity
          calc (n i : ℝ) ^ (2 * m) * ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2
              = 1 * ((n i : ℝ) ^ (2 * m) *
                  ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2) := (one_mul _).symm
            _ ≤ (2 * Real.pi) ^ (2 * m) * ((n i : ℝ) ^ (2 * m) *
                  ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2) :=
                mul_le_mul_of_nonneg_right h1ge hnn
            _ = _ := by ring
        exact hle1.trans hsum_eq
      let C₀ : ℝ := (2 : ℝ) ^ m * (1 + 2 * (2 : ℝ) ^ m * (3 : ℝ) ^ (2 * m))
      have hsqF : ‖F‖ ^ 2 ≤ (Real.sqrt C₀ * ‖u‖) ^ 2 := by
        rw [UnitAddTorus.FracSobolev.norm_sq_eq_tsum]
        have hsF := (UnitAddTorus.FracSobolev.hasSum_norm_sq F).summable
        have hfcoeff : ∀ n : Fin 2 → ℤ,
            UnitAddTorus.mFourierCoeff F.val n =
              UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n := fun n ↦ by
          dsimp only [F]
          rw [UnitAddTorus.PeriodicSobolev.val_toFracSobolev]
          exact mFourierCoeff_toComplexPeriodicLp u n
        have hsF' : Summable (fun n : Fin 2 → ℤ ↦
            UnitAddTorus.torusBracketSq n ^ (m : ℝ) *
              ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2) :=
          hsF.congr fun n ↦ by rw [hfcoeff]
        have hrhs : Summable (fun n : Fin 2 → ℤ ↦
            (2 : ℝ) ^ m * (‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 +
              (2 : ℝ) ^ m * (((n 0 : ℝ) ^ (2 * m) + (n 1 : ℝ) ^ (2 * m)) *
                ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2))) := by
          have hadd := ((hcoord_le 0).1.add (hcoord_le 1).1).congr fun n ↦ (add_mul _ _ _).symm
          exact (h0.summable.add (hadd.mul_left ((2 : ℝ) ^ m))).mul_left ((2 : ℝ) ^ m)
        have hle_sum : ∑' n : Fin 2 → ℤ,
            UnitAddTorus.torusBracketSq n ^ (m : ℝ) *
              ‖UnitAddTorus.mFourierCoeff F.val n‖ ^ 2 ≤
            ∑' n : Fin 2 → ℤ, (2 : ℝ) ^ m *
              (‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 +
                (2 : ℝ) ^ m * (((n 0 : ℝ) ^ (2 * m) + (n 1 : ℝ) ^ (2 * m)) *
                  ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2)) := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hsF hrhs
          rw [hfcoeff, Real.rpow_natCast]
          calc UnitAddTorus.torusBracketSq n ^ m *
                ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2
              ≤ (2 : ℝ) ^ m *
                  (1 + (2 : ℝ) ^ m * ((n 0 : ℝ) ^ (2 * m) + (n 1 : ℝ) ^ (2 * m))) *
                  ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (torusBracketSq_pow_le_two_coords m n) (sq_nonneg _)
            _ = _ := by ring
        have htsum_rhs : ∑' n : Fin 2 → ℤ, (2 : ℝ) ^ m *
              (‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 +
                (2 : ℝ) ^ m * (((n 0 : ℝ) ^ (2 * m) + (n 1 : ℝ) ^ (2 * m)) *
                  ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2)) ≤
            (Real.sqrt C₀ * ‖u‖) ^ 2 := by
          have hs0 := (hcoord_le 0).1
          have hs1 := (hcoord_le 1).1
          have hadd := (hs0.add hs1).congr fun n ↦ (add_mul _ _ _).symm
          rw [tsum_mul_left, Summable.tsum_add h0.summable (hadd.mul_left ((2 : ℝ) ^ m)),
            tsum_mul_left, h0.tsum_eq]
          have h01_eq : ∑' n : Fin 2 → ℤ, ((n 0 : ℝ) ^ (2 * m) + (n 1 : ℝ) ^ (2 * m)) *
              ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2 =
              (∑' n : Fin 2 → ℤ, (n 0 : ℝ) ^ (2 * m) *
                ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2) +
              (∑' n : Fin 2 → ℤ, (n 1 : ℝ) ^ (2 * m) *
                ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2) := by
            rw [← Summable.tsum_add hs0 hs1]
            exact congrArg tsum (funext fun n ↦ add_mul _ _ _)
          rw [h01_eq]
          have hbound0 := (hcoord_le 0).2
          have hbound1 := (hcoord_le 1).2
          have hbound_l2 : ‖toPeriodicL2 u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_toPeriodicL2_le u) 2
          have h3pow : ((3 : ℝ) ^ m) ^ 2 = (3 : ℝ) ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
          have hsqrt : (Real.sqrt C₀) ^ 2 = C₀ := Real.sq_sqrt (by dsimp only [C₀]; positivity)
          rw [mul_pow, hsqrt]
          dsimp only [C₀]
          calc (2 : ℝ) ^ m * (‖toPeriodicL2 u‖ ^ 2 + (2 : ℝ) ^ m *
                ((∑' n, (n 0 : ℝ) ^ (2 * m) *
                    ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2) +
                  (∑' n, (n 1 : ℝ) ^ (2 * m) *
                    ‖UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) n‖ ^ 2)))
              ≤ (2 : ℝ) ^ m * (‖u‖ ^ 2 + (2 : ℝ) ^ m *
                  ((3 ^ m * ‖u‖) ^ 2 + (3 ^ m * ‖u‖) ^ 2)) := by gcongr
            _ = (2 : ℝ) ^ m * (1 + 2 * (2 : ℝ) ^ m * (3 : ℝ) ^ (2 * m)) * ‖u‖ ^ 2 := by
                rw [mul_pow, h3pow]; ring
        exact hle_sum.trans htsum_rhs
      have hF_le : ‖F‖ ≤ Real.sqrt C₀ * ‖u‖ := by
        have hnn : 0 ≤ Real.sqrt C₀ * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
        nlinarith [norm_nonneg F]
      have hP_le := (UnitAddTorus.PeriodicSobolev.norm_le_two_pi_pow_mul_toFracSobolev P).trans
        (mul_le_mul_of_nonneg_left hF_le (by positivity))
      simpa only [sobolevCkNormConst, C₀, mul_assoc] using hP_le

@[simp]
theorem toPeriodicSobolev_val {m : ℕ} (u : TorusCk m) :
    (toPeriodicSobolev u).val = toPeriodicL2 u := by
  unfold toPeriodicSobolev
  rw [LinearMap.mkContinuous_apply]
  rfl

theorem toPeriodicSobolev_toL2 {m : ℕ} (u : TorusCk m) :
    UnitAddTorus.PeriodicSobolev.toL2 (toPeriodicSobolev u) = toPeriodicL2 u := by
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply, toPeriodicSobolev_val]

theorem norm_toPeriodicSobolev_le {m : ℕ} (u : TorusCk m) :
    ‖toPeriodicSobolev u‖ ≤ sobolevCkNormConst m * ‖u‖ := by
  have hop : ‖(toPeriodicSobolev (m := m))‖ ≤ sobolevCkNormConst m := by
    unfold toPeriodicSobolev
    exact LinearMap.mkContinuous_norm_le _ (sobolevCkNormConst_pos m).le _
  exact (toPeriodicSobolev.le_opNorm u).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u))

@[simp]
theorem toPeriodicSobolev_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : TorusCk m₂) :
    UnitAddTorus.PeriodicSobolev.toLower h (toPeriodicSobolev u) =
      toPeriodicSobolev (toLowerL h u) := by
  apply UnitAddTorus.PeriodicSobolev.ext
  rw [UnitAddTorus.PeriodicSobolev.val_toLower, toPeriodicSobolev_val, toPeriodicSobolev_val,
    toPeriodicL2_toLowerL]

@[simp]
theorem toPeriodicSobolev_laplacianL {k : ℕ} (u : TorusCk (k + 2)) :
    UnitAddTorus.periodicLaplacianL 2 1 k (toPeriodicSobolev u) =
      toPeriodicSobolev (laplacianL u) := by
  apply UnitAddTorus.PeriodicSobolev.ext
  apply UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one <;> intro n
  · rw [UnitAddTorus.torusCosCoeff_periodicLaplacianL, toPeriodicSobolev_val, toPeriodicSobolev_val]
    have h1 := mFourierCoeff_toPeriodicL2_eq (laplacianL u) n
    have h2 := mFourierCoeff_toPeriodicL2_eq u n
    have hml := mFourierCoeff_laplacianL u n
    rw [← h1, ← h2] at hml
    have hre := (congrArg Complex.re hml).symm
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
  · rw [UnitAddTorus.torusSinCoeff_periodicLaplacianL, toPeriodicSobolev_val, toPeriodicSobolev_val]
    have h1 := mFourierCoeff_toPeriodicL2_eq (laplacianL u) n
    have h2 := mFourierCoeff_toPeriodicL2_eq u n
    have hml := mFourierCoeff_laplacianL u n
    rw [← h1, ← h2] at hml
    have him := (congrArg Complex.im hml).symm
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him

end TorusCk

/-! ### 3. Sobolev Embedding `PeriodicSobolev 2 1 m →L[ℝ] TorusCk k` (`k + 1 < m`) -/

private lemma sobolevEmbedBound_exists {k m : ℕ} (hm : k + 1 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : UnitAddTorus.PeriodicSobolev 2 1 m) (j : Fin (k + 1)) (x : Fin 2 → ℝ),
      ‖iteratedFDeriv ℝ j (torusLift fun z ↦
        (UnitAddTorus.sobolevRep u.toFracSobolev.val z).re) x‖ ≤ C * ‖u‖ := by
  have hs : (k : ℝ) + (Fintype.card (Fin 2) : ℝ) / 2 < (m : ℝ) := by
    rw [Fintype.card_fin]
    have hlt : ((k + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
    push_cast at hlt ⊢
    linarith
  have hall := UnitAddTorus.exists_norm_iteratedFDeriv_sobolevRep_le (d := Fin 2) hs
  choose C hC using fun j : Fin (k + 1) ↦ hall j.1 (Nat.lt_succ_iff.mp j.2)
  let Cmax : ℝ := ∑ j : Fin (k + 1), C j
  refine ⟨Cmax, Finset.sum_nonneg fun j _ ↦ (hC j).1.le, fun u j x ↦ ?_⟩
  have hcd := UnitAddTorus.contDiff_sobolevRep_lift (d := Fin 2) hs u.toFracSobolev.mem
  have hcomp : (torusLift fun z ↦ (UnitAddTorus.sobolevRep u.toFracSobolev.val z).re) =
      Complex.reCLM ∘ (fun y : Fin 2 → ℝ ↦
        UnitAddTorus.sobolevRep u.toFracSobolev.val fun i ↦ (y i : UnitAddCircle)) := by
    funext y
    rw [torusLift_apply]
    rfl
  rw [hcomp, Complex.reCLM.iteratedFDeriv_comp_left hcd.contDiffAt (by exact_mod_cast j.is_le)]
  have hre : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [Complex.reCLM_apply, Real.norm_eq_abs, one_mul]
      have hsq : |z.re| ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg z.im]
      nlinarith [abs_nonneg z.re, norm_nonneg z]
  calc ‖Complex.reCLM.compContinuousMultilinearMap
        (iteratedFDeriv ℝ j (fun y : Fin 2 → ℝ ↦
          UnitAddTorus.sobolevRep u.toFracSobolev.val fun i ↦ (y i : UnitAddCircle)) x)‖
      ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ j (fun y : Fin 2 → ℝ ↦
          UnitAddTorus.sobolevRep u.toFracSobolev.val fun i ↦ (y i : UnitAddCircle)) x‖ :=
        Complex.reCLM.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * (C j * ‖u.toFracSobolev‖) :=
        mul_le_mul hre ((hC j).2 u.toFracSobolev x) (norm_nonneg _) zero_le_one
    _ ≤ C j * ‖u‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (UnitAddTorus.PeriodicSobolev.norm_toFracSobolev_le u)
          (hC j).1.le
    _ ≤ Cmax * ‖u‖ := by
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun l _ ↦ (hC l).1.le) (Finset.mem_univ j)) (norm_nonneg u)

private lemma hs_of_add_one_lt {k m : ℕ} (hm : k + 1 < m) :
    (k : ℝ) + (Fintype.card (Fin 2) : ℝ) / 2 < (m : ℝ) := by
  rw [Fintype.card_fin]
  have hlt : ((k + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
  push_cast at hlt ⊢
  linarith

private def periodicSobolevToTorusCkFun {k m : ℕ} (hm : k + 1 < m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hbdd : ∀ (u : UnitAddTorus.PeriodicSobolev 2 1 m) (j : Fin (k + 1)) (x : Fin 2 → ℝ),
      ‖iteratedFDeriv ℝ j (torusLift fun z ↦
        (UnitAddTorus.sobolevRep u.toFracSobolev.val z).re) x‖ ≤ C₀ * ‖u‖)
    (u : UnitAddTorus.PeriodicSobolev 2 1 m) : TorusCk k :=
  let f : UnitAddTorus (Fin 2) → ℝ := fun z ↦ (UnitAddTorus.sobolevRep u.toFracSobolev.val z).re
  let hs := hs_of_add_one_lt hm
  have hcomp : torusLift f = Complex.reCLM ∘ (fun y : Fin 2 → ℝ ↦
      UnitAddTorus.sobolevRep u.toFracSobolev.val fun i ↦ (y i : UnitAddCircle)) := by
    funext y
    rw [torusLift_apply]
    rfl
  have hcd : ContDiff ℝ k (torusLift f) := by
    rw [hcomp]
    exact Complex.reCLM.contDiff.comp (UnitAddTorus.contDiff_sobolevRep_lift hs u.toFracSobolev.mem)
  TorusCk.ofBounds (torusLift f) hcd
    (fun x m' ↦ by
      rw [torusLift_apply, torusLift_apply]
      exact TauCeti.UnitAddTorus.periodic_comp_coe f m' x)
    (fun _ ↦ C₀ * ‖u‖) (fun _ ↦ mul_nonneg hC₀ (norm_nonneg u))
    (fun j x ↦ hbdd u j x)

private lemma norm_periodicSobolevToTorusCkFun_le {k m : ℕ} (hm : k + 1 < m) (C₀ : ℝ)
    (hC₀ : 0 ≤ C₀)
    (hbdd : ∀ (u : UnitAddTorus.PeriodicSobolev 2 1 m) (j : Fin (k + 1)) (x : Fin 2 → ℝ),
      ‖iteratedFDeriv ℝ j (torusLift fun z ↦
        (UnitAddTorus.sobolevRep u.toFracSobolev.val z).re) x‖ ≤ C₀ * ‖u‖)
    (u : UnitAddTorus.PeriodicSobolev 2 1 m) :
    ‖periodicSobolevToTorusCkFun hm C₀ hC₀ hbdd u‖ ≤ ((k + 1 : ℕ) + 2 : ℝ) * C₀ * ‖u‖ := by
  dsimp only [periodicSobolevToTorusCkFun]
  have hsum : (∑ _i : Fin (k + 1), C₀ * ‖u‖) + 2 * (C₀ * ‖u‖) =
      ((k + 1 : ℕ) + 2 : ℝ) * C₀ * ‖u‖ := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  exact (TorusCk.norm_ofBounds_le _ _ _ _ _ _).trans_eq hsum

/-- Continuous Sobolev embedding `PeriodicSobolev 2 1 m →L[ℝ] TorusCk k` for `k + 1 < m`. -/
def periodicSobolevToTorusCk {k m : ℕ} (hm : k + 1 < m) :
    UnitAddTorus.PeriodicSobolev 2 1 m →L[ℝ] TorusCk k :=
  let ex := sobolevEmbedBound_exists hm
  let C₀ := ex.choose
  let hC₀ := ex.choose_spec
  LinearMap.mkContinuous
    { toFun := periodicSobolevToTorusCkFun hm C₀ hC₀.1 hC₀.2
      map_add' := fun u v ↦ by
        apply TorusCk.ext
        intro z
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        rw [TorusCk.coe_add, TorusCk.coe_toTorus, TorusCk.coe_toTorus, TorusCk.coe_toTorus]
        dsimp only [periodicSobolevToTorusCkFun]
        rw [congrFun (TorusCk.ofBounds_toCkHolderSpace _ _ _ _ _ _) x,
          congrFun (TorusCk.ofBounds_toCkHolderSpace _ _ _ _ _ _) x,
          congrFun (TorusCk.ofBounds_toCkHolderSpace _ _ _ _ _ _) x,
          torusLift_apply, torusLift_apply, torusLift_apply]
        have hs1 : (Fintype.card (Fin 2) : ℝ) / 2 < (m : ℝ) := by
          rw [Fintype.card_fin]
          have hlt : ((1 : ℕ) : ℝ) < (m : ℝ) := by
            exact_mod_cast Nat.lt_of_le_of_lt (Nat.le_add_left 1 k) hm
          push_cast at hlt ⊢
          linarith
        have hadd : (u + v).toFracSobolev.val = u.toFracSobolev.val + v.toFracSobolev.val := by
          rw [map_add, UnitAddTorus.FracSobolev.val_add]
        rw [hadd, UnitAddTorus.sobolevRep_add hs1 hs1 u.toFracSobolev.mem v.toFracSobolev.mem]
        simp
      map_smul' := fun c u ↦ by
        apply TorusCk.ext
        intro z
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        rw [RingHom.id_apply, TorusCk.coe_smul, TorusCk.coe_toTorus, TorusCk.coe_toTorus]
        dsimp only [periodicSobolevToTorusCkFun]
        rw [congrFun (TorusCk.ofBounds_toCkHolderSpace _ _ _ _ _ _) x,
          congrFun (TorusCk.ofBounds_toCkHolderSpace _ _ _ _ _ _) x,
          torusLift_apply, torusLift_apply]
        have hsm : (c • u).toFracSobolev.val = (c : ℂ) • u.toFracSobolev.val := by
          rw [map_smul, ← Complex.coe_smul c u.toFracSobolev, UnitAddTorus.FracSobolev.val_smul]
        rw [hsm, UnitAddTorus.sobolevRep_smul]
        simp }
    (((k + 1 : ℕ) + 2 : ℝ) * C₀)
    (norm_periodicSobolevToTorusCkFun_le hm C₀ hC₀.1 hC₀.2)

private lemma periodicSobolevToTorusCk_apply {k m : ℕ} (hm : k + 1 < m)
    (u : UnitAddTorus.PeriodicSobolev 2 1 m) (z : UnitAddTorus (Fin 2)) :
    periodicSobolevToTorusCk hm u z = (UnitAddTorus.sobolevRep u.toFracSobolev.val z).re := by
  unfold periodicSobolevToTorusCk
  rw [LinearMap.mkContinuous_apply]
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  rw [TorusCk.coe_toTorus]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, periodicSobolevToTorusCkFun]
  rw [congrFun (TorusCk.ofBounds_toCkHolderSpace _ _ _ _ _ _) x, torusLift_apply]

theorem toPeriodicL2_periodicSobolevToTorusCk {k m : ℕ} (hm : k + 1 < m)
    (u : UnitAddTorus.PeriodicSobolev 2 1 m) :
    TorusCk.toPeriodicL2 (periodicSobolevToTorusCk hm u) =
      UnitAddTorus.PeriodicSobolev.toL2 u := by
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply]
  apply (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one).injective
  apply Lp.ext
  have hs1 : (Fintype.card (Fin 2) : ℝ) / 2 < (m : ℝ) := by
    rw [Fintype.card_fin]
    have hlt : ((1 : ℕ) : ℝ) < (m : ℝ) := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.le_add_left 1 k) hm
    push_cast at hlt ⊢
    linarith
  have hae1 := UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one
    (TorusCk.toPeriodicL2 (periodicSobolevToTorusCk hm u))
  have hae2 := TorusCk.toPeriodicL2_ae (periodicSobolevToTorusCk hm u)
  have hae3 := UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one u.val
  have hae4 := UnitAddTorus.sobolevRep_ae_eq (d := Fin 2) hs1 u.toFracSobolev.mem
  have hae5 := Complex.ofRealCLM.coeFn_compLpL
    (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one u.val)
  filter_upwards [hae1, hae2, hae3, hae4, hae5] with z h1 h2 h3 h4 h5
  rw [h1, h2, h3, periodicSobolevToTorusCk_apply]
  rw [UnitAddTorus.PeriodicSobolev.val_toFracSobolev] at h4
  have hu_eq : UnitAddTorus.sobolevRep u.toFracSobolev.val z =
      ((UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one u.val z : ℝ) : ℂ) := by
    rw [UnitAddTorus.PeriodicSobolev.val_toFracSobolev]
    exact h4.symm.trans h5
  rw [hu_eq, Complex.ofReal_re, h3]

theorem toPeriodicSobolev_periodicSobolevToTorusCk {k m : ℕ} (hm : k + 1 < m)
    (u : UnitAddTorus.PeriodicSobolev 2 1 m) :
    TorusCk.toPeriodicSobolev (periodicSobolevToTorusCk hm u) =
      UnitAddTorus.PeriodicSobolev.toLower (by omega) u := by
  apply UnitAddTorus.PeriodicSobolev.ext
  rw [TorusCk.toPeriodicSobolev_val, toPeriodicL2_periodicSobolevToTorusCk,
    UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.val_toLower]

theorem eq_periodicSobolevToTorusCk_of_val {k m k₀ : ℕ} (hm : k + 1 < m)
    (u : UnitAddTorus.PeriodicSobolev 2 1 m) (v : TorusCk k₀)
    (hv : u.val = TorusCk.toPeriodicL2 v) (z : UnitAddTorus (Fin 2)) :
    periodicSobolevToTorusCk hm u z = v z := by
  apply TorusCk.eq_of_toPeriodicL2_eq
  rw [toPeriodicL2_periodicSobolevToTorusCk, UnitAddTorus.PeriodicSobolev.toL2_apply, hv]

theorem norm_periodicSobolevToTorusCk_le {k m : ℕ} (hm : k + 1 < m)
    (u : UnitAddTorus.PeriodicSobolev 2 1 m) :
    ‖periodicSobolevToTorusCk hm u‖ ≤
      ‖(periodicSobolevToTorusCk (k := k) (m := m) hm)‖ * ‖u‖ :=
  (periodicSobolevToTorusCk hm).le_opNorm u

/-! ### 4. Fatou Regularity, Lions--Magenes $H^1$ Bound, and Flory--Huggins $C^k$ Bounds -/

private lemma tendsto_finset_sum' {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ S, f i n) atTop (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_finset_sum' {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ i ∈ S, IntegrableOn (f i) s) :
    IntegrableOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
      have heq : (fun x ↦ ∑ j ∈ insert i S, f j x) =
          fun x ↦ f i x + ∑ j ∈ S, f j x := funext fun x ↦ Finset.sum_insert hi
      rw [heq]
      exact (hf i (Finset.mem_insert_self i S)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ i ∈ S, IntegrableOn (f i) s) :
    ∫ x in s, ∑ i ∈ S, f i x = ∑ i ∈ S, ∫ x in s, f i x := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
      have heq : (fun x ↦ ∑ j ∈ insert i S, f j x) =
          fun x ↦ f i x + ∑ j ∈ S, f j x := funext fun x ↦ Finset.sum_insert hi
      rw [heq, Finset.sum_insert hi, integral_add
        (hf i (Finset.mem_insert_self i S))
        (integrableOn_finset_sum' S fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Fatou / weak-star compactness in `PeriodicSobolev 2 1 m` under `L²` convergence. -/
theorem memPeriodicSobolev_of_tendsto {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {u : ℕ → UnitAddTorus.PeriodicSobolev 2 1 m} (hu_bd : ∀ n, ‖u n‖ ≤ B)
    {v : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)}
    (hu_lim : Tendsto (fun n ↦ UnitAddTorus.PeriodicSobolev.toL2 (u n)) atTop (𝓝 v)) :
    UnitAddTorus.MemPeriodicSobolev 1 m v ∧
      ∀ hv : UnitAddTorus.MemPeriodicSobolev 1 m v,
        ‖(⟨v, hv⟩ : UnitAddTorus.PeriodicSobolev 2 1 m)‖ ≤ B := by
  let u0 : ℕ → UnitAddTorus.PeriodicSobolev 2 1 0 := fun n ↦
    UnitAddTorus.PeriodicSobolev.toLower (Nat.zero_le m) (u n)
  let v0 : UnitAddTorus.PeriodicSobolev 2 1 0 :=
    ⟨v, UnitAddTorus.memPeriodicSobolev_zero_order zero_lt_one v⟩
  have hu0_lim : Tendsto u0 atTop (𝓝 v0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : (fun n ↦ ‖u0 n - v0‖) =
        fun n ↦ ‖UnitAddTorus.PeriodicSobolev.toL2 (u n) - v‖ := by
      funext n
      rw [UnitAddTorus.PeriodicSobolev.norm_zero_order, map_sub,
        UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply]
      dsimp only [u0, v0]
      rw [UnitAddTorus.PeriodicSobolev.val_toLower, UnitAddTorus.PeriodicSobolev.toL2_apply]
    rw [hnorm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
  have hcos : ∀ k : Fin 2 → ℤ,
      Tendsto (fun n ↦ UnitAddTorus.torusCosCoeff (u n).val k) atTop
        (𝓝 (UnitAddTorus.torusCosCoeff v k)) := fun k ↦ by
    have ht := ((UnitAddTorus.PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1)
      (m := 0) k).continuous.tendsto v0).comp hu0_lim
    dsimp only [Function.comp_def, u0, v0] at ht
    simpa only [UnitAddTorus.PeriodicSobolev.cosCoeffCLM_apply,
      UnitAddTorus.PeriodicSobolev.val_toLower] using ht
  have hsin : ∀ k : Fin 2 → ℤ,
      Tendsto (fun n ↦ UnitAddTorus.torusSinCoeff (u n).val k) atTop
        (𝓝 (UnitAddTorus.torusSinCoeff v k)) := fun k ↦ by
    have ht := ((UnitAddTorus.PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1)
      (m := 0) k).continuous.tendsto v0).comp hu0_lim
    dsimp only [Function.comp_def, u0, v0] at ht
    simpa only [UnitAddTorus.PeriodicSobolev.sinCoeffCLM_apply,
      UnitAddTorus.PeriodicSobolev.val_toLower] using ht
  have hsum_le : ∀ S : Finset (Fin 2 → ℤ),
      ∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m *
        (UnitAddTorus.torusCosCoeff v k ^ 2 + UnitAddTorus.torusSinCoeff v k ^ 2) ≤ B ^ 2 := by
    intro S
    have ht : Tendsto (fun n ↦ ∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m *
          (UnitAddTorus.torusCosCoeff (u n).val k ^ 2 +
            UnitAddTorus.torusSinCoeff (u n).val k ^ 2)) atTop
        (𝓝 (∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m *
          (UnitAddTorus.torusCosCoeff v k ^ 2 + UnitAddTorus.torusSinCoeff v k ^ 2))) :=
      tendsto_finset_sum' S fun k _ ↦ (((hcos k).pow 2).add ((hsin k).pow 2)).const_mul _
    refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
    have hhs := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq (u n)
    have hle1 : ∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m *
          (UnitAddTorus.torusCosCoeff (u n).val k ^ 2 +
            UnitAddTorus.torusSinCoeff (u n).val k ^ 2) ≤ ‖u n‖ ^ 2 := by
      have hs := hhs.summable.sum_le_tsum S fun _ _ ↦ by
        rw [one_pow, one_mul]
        exact mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 m _).le (by positivity)
      rw [hhs.tsum_eq] at hs
      simpa only [one_pow, one_mul] using hs
    exact hle1.trans (pow_le_pow_left₀ (norm_nonneg _) (hu_bd n) 2)
  have hv_mem : UnitAddTorus.MemPeriodicSobolev 1 m v := by
    rw [UnitAddTorus.memPeriodicSobolev_iff]
    exact summable_of_sum_le
      (fun k ↦ mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 m k).le (by positivity))
      hsum_le
  refine ⟨hv_mem, fun hv ↦ ?_⟩
  let P : UnitAddTorus.PeriodicSobolev 2 1 m := ⟨v, hv⟩
  have hsq : ‖P‖ ^ 2 ≤ B ^ 2 := by
    rw [UnitAddTorus.PeriodicSobolev.norm_sq_eq_tsum, one_pow, one_mul]
    exact Real.tsum_le_of_sum_le
      (fun k ↦ mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 m k).le (by positivity))
      hsum_le
  nlinarith [norm_nonneg P]

/-- Fatou `H^6_{\mathrm{per}}` and `C^4_{\mathrm{per}}` regularity from uniform `TorusCk 6`
bounds converging in `L²`. -/
theorem torusCk4_of_tendsto_torusCk6 {B : ℝ} (hB : 0 ≤ B) {u : ℕ → TorusCk 6}
    (hu_bd : ∀ n, ‖u n‖ ≤ B) {v : TorusCk 2}
    (hu_lim : Tendsto (fun n ↦ TorusCk.toPeriodicL2 (u n)) atTop
      (𝓝 (TorusCk.toPeriodicL2 v))) :
    UnitAddTorus.MemPeriodicSobolev 1 6 (TorusCk.toPeriodicL2 v) ∧
      ∃ w : TorusCk 4, (∀ z, w z = v z) ∧
        ‖w‖ ≤ ‖(periodicSobolevToTorusCk (k := 4) (m := 6) (by omega))‖ *
          (TorusCk.sobolevCkNormConst 6 * B) := by
  let uS : ℕ → UnitAddTorus.PeriodicSobolev 2 1 6 := fun n ↦ TorusCk.toPeriodicSobolev (u n)
  have huS_bd : ∀ n, ‖uS n‖ ≤ TorusCk.sobolevCkNormConst 6 * B := fun n ↦
    (TorusCk.norm_toPeriodicSobolev_le (u n)).trans
      (mul_le_mul_of_nonneg_left (hu_bd n) (TorusCk.sobolevCkNormConst_pos 6).le)
  have huS_lim : Tendsto (fun n ↦ UnitAddTorus.PeriodicSobolev.toL2 (uS n)) atTop
      (𝓝 (TorusCk.toPeriodicL2 v)) := by
    simpa only [uS, TorusCk.toPeriodicSobolev_toL2] using hu_lim
  obtain ⟨hv_mem, hv_bd⟩ := memPeriodicSobolev_of_tendsto
    (mul_nonneg (TorusCk.sobolevCkNormConst_pos 6).le hB) huS_bd huS_lim
  let P : UnitAddTorus.PeriodicSobolev 2 1 6 := ⟨TorusCk.toPeriodicL2 v, hv_mem⟩
  let w : TorusCk 4 := periodicSobolevToTorusCk (k := 4) (m := 6) (by omega) P
  refine ⟨hv_mem, w, fun z ↦ eq_periodicSobolevToTorusCk_of_val (by omega) P v rfl z, ?_⟩
  exact (norm_periodicSobolevToTorusCk_le (by omega) P).trans
    (mul_le_mul_of_nonneg_left (hv_bd hv_mem) (norm_nonneg _))

/-- Lions--Magenes uniform-in-time `H^1_{\mathrm{per}}` bound for trajectories in
`L^2(0,T; C^2_{\mathrm{per}}) ∩ H^1(0,T; C^0_{\mathrm{per}})`. -/
theorem lions_magenes_h1_bound {T : ℝ} (hT : 0 < T) (v : ℝ → TorusCk 2)
    (v' : ℝ → TorusCk 0) (w : ℝ → TorusCk 0)
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hvw_ae : (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (v t)) =ᵐ[volume.restrict (Ioo 0 T)] w)
    (hderiv : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (v t)) v' 1)
    (hv_int : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Ioo 0 T))
    (hv'_int : IntegrableOn (fun t ↦ ‖v' t‖ ^ 2) (Ioo 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    UnitAddTorus.MemPeriodicSobolev 1 1 (TorusCk.toPeriodicL2 (w t)) ∧
      ∀ hmem : UnitAddTorus.MemPeriodicSobolev 1 1 (TorusCk.toPeriodicL2 (w t)),
        ‖(⟨TorusCk.toPeriodicL2 (w t), hmem⟩ : UnitAddTorus.PeriodicSobolev 2 1 1)‖ ^ 2 ≤
          (1 / T + 1) * TorusCk.sobolevCkNormConst 2 ^ 2 * (∫ r in Ioo 0 T, ‖v r‖ ^ 2) +
            ∫ r in Ioo 0 T, ‖v' r‖ ^ 2 := by
  have hw_deriv : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ w v' 1 :=
    hderiv.congr_ae hvw_ae
  have hclm_sq_bound : ∀ (L : TorusCk 0 →L[ℝ] ℝ) (s : ℝ), s ∈ Icc 0 T →
      (L (w t)) ^ 2 - (L (w s)) ^ 2 ≤ ∫ r in (0 : ℝ)..T, 2 * |L (w r)| * |L (v' r)| := by
    intro L s hs
    have hLw_cont : ContinuousOn (fun r ↦ L (w r)) (Icc 0 T) :=
      L.continuous.comp_continuousOn hw_cont
    have hLw_deriv : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun r ↦ L (w r)) (fun r ↦ L (v' r)) 1 := hw_deriv.clm_comp L
    have hLv'_int : IntegrableOn (fun r ↦ L (v' r)) (Ioo 0 T) := by
      have hae : AEStronglyMeasurable (fun r ↦ L (v' r)) (volume.restrict (Ioo 0 T)) :=
        hLw_deriv.locallyIntegrableOn_deriv.aestronglyMeasurable
      have hc_int : IntegrableOn (fun _ : ℝ ↦ ‖L‖ ^ 2) (Ioo 0 T) :=
        (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hdom : IntegrableOn (fun r ↦ (‖L‖ ^ 2 + ‖v' r‖ ^ 2) / 2) (Ioo 0 T) :=
        (hc_int.add hv'_int).div_const 2
      refine hdom.mono' hae ?_
      filter_upwards with r
      rw [Real.norm_eq_abs]
      have h1 : |L (v' r)| ≤ ‖L‖ * ‖v' r‖ := by
        simpa only [Real.norm_eq_abs] using L.le_opNorm (v' r)
      nlinarith [sq_nonneg (‖L‖ - ‖v' r‖)]
    have hAC : AbsolutelyContinuousOnInterval (fun r ↦ L (w r)) 0 T :=
      hLw_deriv.absolutelyContinuousOnInterval hLv'_int hLw_cont EventuallyEq.rfl hT.le
    have hAE : ∀ᵐ r, r ∈ uIoc 0 T → HasDerivAt (fun r ↦ L (w r)) (L (v' r)) r :=
      hLw_deriv.ae_hasDerivAt (hLw_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl hT.le
    have hsub_uIcc : uIcc s t ⊆ uIcc 0 T :=
      uIcc_subset_uIcc (uIcc_of_le hT.le ▸ hs) (uIcc_of_le hT.le ▸ ht)
    have hsub_uIoc : uIoc s t ⊆ uIoc 0 T := by
      rw [uIoc_of_le hT.le]
      rcases le_total s t with hst | hts
      · rw [uIoc_of_le hst]; exact Ioc_subset_Ioc hs.1 ht.2
      · rw [Set.uIoc_comm, uIoc_of_le hts]; exact Ioc_subset_Ioc ht.1 hs.2
    have hftc := (hAC.mono hsub_uIcc).integral_fderiv_apply_eq_sub
      (hAE.mono fun r hr hmem ↦ hr (hsub_uIoc hmem)) (φ := fun x : ℝ ↦ x ^ 2)
      (contDiff_id.pow 2)
    have hfd : ∀ r, fderiv ℝ (fun x : ℝ ↦ x ^ 2) (L (w r)) (L (v' r)) =
        2 * L (w r) * L (v' r) := fun r ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * L (w r)) (L (w r)) := by
        simpa using hasDerivAt_pow 2 (L (w r))
      rw [hd.hasFDerivAt.fderiv]
      simp [smul_eq_mul]
      ring
    simp_rw [hfd] at hftc
    have hftc' : L (w t) ^ 2 - L (w s) ^ 2 = ∫ r in s..t, 2 * L (w r) * L (v' r) := hftc.symm
    rw [hftc']
    have hint_abs : IntervalIntegrable (fun r ↦ 2 * |L (w r)| * |L (v' r)|) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
      have h1 : IntegrableOn (fun r ↦ |L (w r)| ^ 2) (Ioo 0 T) :=
        ((hLw_cont.abs.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have h2 : IntegrableOn (fun r ↦ |L (v' r)| ^ 2) (Ioo 0 T) := by
        have hdom : IntegrableOn (fun r ↦ ‖L‖ ^ 2 * ‖v' r‖ ^ 2) (Ioo 0 T) :=
          hv'_int.const_mul (‖L‖ ^ 2)
        refine hdom.mono' (hLw_deriv.locallyIntegrableOn_deriv.aestronglyMeasurable.norm.pow 2) ?_
        filter_upwards with r
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : |L (v' r)| ≤ ‖L‖ * ‖v' r‖ := by
          simpa only [Real.norm_eq_abs] using L.le_opNorm (v' r)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have hae_m : AEStronglyMeasurable (fun r ↦ 2 * |L (w r)| * |L (v' r)|)
          (volume.restrict (Ioo 0 T)) :=
        (((hLw_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo).norm.const_mul 2).mul
          hLw_deriv.locallyIntegrableOn_deriv.aestronglyMeasurable.norm
      refine (h1.add h2).mono' hae_m ?_
      filter_upwards with r
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (|L (w r)| - |L (v' r)|)]
    have habs_eq : (fun r ↦ ‖2 * L (w r) * L (v' r)‖) = fun r ↦ 2 * |L (w r)| * |L (v' r)| := by
      funext r
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
    rcases le_total s t with hst | hts
    · refine (le_abs_self _).trans ?_
      have h1 := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun r ↦ 2 * L (w r) * L (v' r)) hst
      rw [habs_eq] at h1
      exact h1.trans (intervalIntegral.integral_mono_interval hs.1 hst ht.2
        (Eventually.of_forall fun _ ↦ by positivity) hint_abs)
    · rw [intervalIntegral.integral_symm]
      refine (neg_le_abs _).trans ?_
      have h1 := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun r ↦ 2 * L (w r) * L (v' r)) hts
      rw [habs_eq] at h1
      exact h1.trans (intervalIntegral.integral_mono_interval ht.1 hts hs.2
        (Eventually.of_forall fun _ ↦ by positivity) hint_abs)
  have hclm_avg : ∀ (L : TorusCk 0 →L[ℝ] ℝ),
      T * (L (w t)) ^ 2 ≤ (∫ r in Ioo 0 T, (L (w r)) ^ 2) +
        T * ∫ r in Ioo 0 T, 2 * |L (w r)| * |L (v' r)| := by
    intro L
    have hLw_cont : ContinuousOn (fun r ↦ L (w r)) (Icc 0 T) :=
      L.continuous.comp_continuousOn hw_cont
    have hLw_sq : IntervalIntegrable (fun s ↦ L (w s) ^ 2) volume 0 T :=
      (hLw_cont.pow 2).intervalIntegrable_of_Icc hT.le
    have hbound : ∀ s ∈ Icc 0 T, L (w t) ^ 2 ≤ L (w s) ^ 2 +
        ∫ r in (0 : ℝ)..T, 2 * |L (w r)| * |L (v' r)| := fun s hs ↦ by
      linarith [hclm_sq_bound L s hs]
    have hint_s := intervalIntegral.integral_mono_on hT.le
      intervalIntegrable_const (hLw_sq.add intervalIntegrable_const) hbound
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_add hLw_sq intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_s
    rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hT.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hint_s
    linarith
  let Lc (k : Fin 2 → ℤ) : TorusCk 0 →L[ℝ] ℝ :=
    (UnitAddTorus.PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := 0) k).comp
      (TorusCk.toPeriodicSobolev (m := 0))
  let Ls (k : Fin 2 → ℤ) : TorusCk 0 →L[ℝ] ℝ :=
    (UnitAddTorus.PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := 0) k).comp
      (TorusCk.toPeriodicSobolev (m := 0))
  have hLc_val : ∀ k (u : TorusCk 0),
      Lc k u = UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 u) k := fun k u ↦ by
    simp [Lc]
  have hLs_val : ∀ k (u : TorusCk 0),
      Ls k u = UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 u) k := fun k u ↦ by
    simp [Ls]
  let M : ℝ := (1 / T + 1) * TorusCk.sobolevCkNormConst 2 ^ 2 * (∫ r in Ioo 0 T, ‖v r‖ ^ 2) +
    ∫ r in Ioo 0 T, ‖v' r‖ ^ 2
  have hsum_le : ∀ S : Finset (Fin 2 → ℤ),
      ∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 1 *
        (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (w t)) k ^ 2 +
          UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (w t)) k ^ 2) ≤ M := by
    intro S
    let f1 : (Fin 2 → ℤ) → ℝ → ℝ := fun k r ↦
      (1 + UnitAddTorus.periodicFreqSq 1 k) * (Lc k (w r) ^ 2 + Ls k (w r) ^ 2)
    let f2 : (Fin 2 → ℤ) → ℝ → ℝ := fun k r ↦
      (1 + UnitAddTorus.periodicFreqSq 1 k) *
        (2 * |Lc k (w r)| * |Lc k (v' r)| + 2 * |Ls k (w r)| * |Ls k (v' r)|)
    have hwc_int : ∀ k, IntegrableOn (fun r ↦ Lc k (w r) ^ 2) (Ioo 0 T) := fun k ↦
      (((Lc k).continuous.comp_continuousOn hw_cont).pow 2 |>.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hws_int : ∀ k, IntegrableOn (fun r ↦ Ls k (w r) ^ 2) (Ioo 0 T) := fun k ↦
      (((Ls k).continuous.comp_continuousOn hw_cont).pow 2 |>.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hf1_int : ∀ k ∈ S, IntegrableOn (f1 k) (Ioo 0 T) := fun k _ ↦
      ((hwc_int k).add (hws_int k)).const_mul (1 + UnitAddTorus.periodicFreqSq 1 k)
    have hf2_int : ∀ k ∈ S, IntegrableOn (f2 k) (Ioo 0 T) := fun k _ ↦ by
      have hm_c := (hw_deriv.clm_comp (Lc k)).locallyIntegrableOn_deriv.aestronglyMeasurable
      have hm_s := (hw_deriv.clm_comp (Ls k)).locallyIntegrableOn_deriv.aestronglyMeasurable
      have hwc : AEStronglyMeasurable (fun r ↦ |Lc k (w r)|) (volume.restrict (Ioo 0 T)) :=
        ((Lc k).continuous.comp_continuousOn hw_cont).mono Ioo_subset_Icc_self
          |>.aestronglyMeasurable measurableSet_Ioo |>.norm
      have hws : AEStronglyMeasurable (fun r ↦ |Ls k (w r)|) (volume.restrict (Ioo 0 T)) :=
        ((Ls k).continuous.comp_continuousOn hw_cont).mono Ioo_subset_Icc_self
          |>.aestronglyMeasurable measurableSet_Ioo |>.norm
      have hae : AEStronglyMeasurable (f2 k) (volume.restrict (Ioo 0 T)) :=
        ((((hwc.const_mul 2).mul hm_c.norm).add
          ((hws.const_mul 2).mul hm_s.norm)).const_mul _)
      have hdom : IntegrableOn (fun r ↦ (1 + UnitAddTorus.periodicFreqSq 1 k) *
          (Lc k (w r) ^ 2 + Ls k (w r) ^ 2 +
            (‖Lc k‖ ^ 2 + ‖Ls k‖ ^ 2) * ‖v' r‖ ^ 2)) (Ioo 0 T) :=
        (((hwc_int k).add (hws_int k)).add
          (hv'_int.const_mul (‖Lc k‖ ^ 2 + ‖Ls k‖ ^ 2))).const_mul
            (1 + UnitAddTorus.periodicFreqSq 1 k)
      refine hdom.mono' hae ?_
      filter_upwards with r
      have hpos1 : 0 ≤ 1 + UnitAddTorus.periodicFreqSq 1 k :=
        UnitAddTorus.one_le_one_add_periodicFreqSq 1 k |> le_trans zero_le_one
      rw [Real.norm_of_nonneg (mul_nonneg hpos1 (by positivity))]
      have hlc : |Lc k (v' r)| ≤ ‖Lc k‖ * ‖v' r‖ := by
        simpa only [Real.norm_eq_abs] using (Lc k).le_opNorm (v' r)
      have hls : |Ls k (v' r)| ≤ ‖Ls k‖ * ‖v' r‖ := by
        simpa only [Real.norm_eq_abs] using (Ls k).le_opNorm (v' r)
      have h2c : 2 * |Lc k (w r)| * |Lc k (v' r)| ≤ Lc k (w r) ^ 2 + ‖Lc k‖ ^ 2 * ‖v' r‖ ^ 2 := by
        have : |Lc k (v' r)| ^ 2 ≤ ‖Lc k‖ ^ 2 * ‖v' r‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hlc 2
        nlinarith [sq_nonneg (|Lc k (w r)| - |Lc k (v' r)|), sq_abs (Lc k (w r)),
          sq_abs (Lc k (v' r))]
      have h2s : 2 * |Ls k (w r)| * |Ls k (v' r)| ≤ Ls k (w r) ^ 2 + ‖Ls k‖ ^ 2 * ‖v' r‖ ^ 2 := by
        have : |Ls k (v' r)| ^ 2 ≤ ‖Ls k‖ ^ 2 * ‖v' r‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hls 2
        nlinarith [sq_nonneg (|Ls k (w r)| - |Ls k (v' r)|), sq_abs (Ls k (w r)),
          sq_abs (Ls k (v' r))]
      refine mul_le_mul_of_nonneg_left ?_ hpos1
      linarith
    have hstep_sum : T * ∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 1 *
          (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (w t)) k ^ 2 +
            UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (w t)) k ^ 2) ≤
        (∫ r in Ioo 0 T, ∑ k ∈ S, f1 k r) +
          T * ∫ r in Ioo 0 T, ∑ k ∈ S, f2 k r := by
      rw [integral_finset_sum' S hf1_int, integral_finset_sum' S hf2_int, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hc := hclm_avg (Lc k)
      have hs := hclm_avg (Ls k)
      have hadd_avg : T * (Lc k (w t) ^ 2 + Ls k (w t) ^ 2) ≤
          (∫ r in Ioo 0 T, (Lc k (w r) ^ 2 + Ls k (w r) ^ 2)) +
            T * ∫ r in Ioo 0 T,
              (2 * |Lc k (w r)| * |Lc k (v' r)| + 2 * |Ls k (w r)| * |Ls k (v' r)|) := by
        have hi1c : IntegrableOn (fun r ↦ Lc k (w r) ^ 2) (Ioo 0 T) :=
          (((Lc k).continuous.comp_continuousOn hw_cont).pow 2 |>.integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hi1s : IntegrableOn (fun r ↦ Ls k (w r) ^ 2) (Ioo 0 T) :=
          (((Ls k).continuous.comp_continuousOn hw_cont).pow 2 |>.integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hfc : IntegrableOn (fun r ↦ 2 * |Lc k (w r)| * |Lc k (v' r)|) (Ioo 0 T) := by
          have h1 : IntegrableOn (fun r ↦ Lc k (w r) ^ 2 + ‖Lc k‖ ^ 2 * ‖v' r‖ ^ 2) (Ioo 0 T) :=
            hi1c.add (hv'_int.const_mul (‖Lc k‖ ^ 2))
          refine h1.mono' (((((Lc k).continuous.comp_continuousOn hw_cont).mono
              Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).norm.const_mul 2 |>.mul
              (hw_deriv.clm_comp (Lc k)).locallyIntegrableOn_deriv.aestronglyMeasurable.norm) ?_
          filter_upwards with r
          rw [Real.norm_of_nonneg (by positivity)]
          have hle : |Lc k (v' r)| ≤ ‖Lc k‖ * ‖v' r‖ := by
            simpa only [Real.norm_eq_abs] using (Lc k).le_opNorm (v' r)
          have hsq : |Lc k (v' r)| ^ 2 ≤ ‖Lc k‖ ^ 2 * ‖v' r‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          nlinarith [sq_nonneg (|Lc k (w r)| - |Lc k (v' r)|), sq_abs (Lc k (w r)),
            sq_abs (Lc k (v' r))]
        have hfs : IntegrableOn (fun r ↦ 2 * |Ls k (w r)| * |Ls k (v' r)|) (Ioo 0 T) := by
          have h1 : IntegrableOn (fun r ↦ Ls k (w r) ^ 2 + ‖Ls k‖ ^ 2 * ‖v' r‖ ^ 2) (Ioo 0 T) :=
            hi1s.add (hv'_int.const_mul (‖Ls k‖ ^ 2))
          refine h1.mono' (((((Ls k).continuous.comp_continuousOn hw_cont).mono
              Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).norm.const_mul 2 |>.mul
              (hw_deriv.clm_comp (Ls k)).locallyIntegrableOn_deriv.aestronglyMeasurable.norm) ?_
          filter_upwards with r
          rw [Real.norm_of_nonneg (by positivity)]
          have hle : |Ls k (v' r)| ≤ ‖Ls k‖ * ‖v' r‖ := by
            simpa only [Real.norm_eq_abs] using (Ls k).le_opNorm (v' r)
          have hsq : |Ls k (v' r)| ^ 2 ≤ ‖Ls k‖ ^ 2 * ‖v' r‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          nlinarith [sq_nonneg (|Ls k (w r)| - |Ls k (v' r)|), sq_abs (Ls k (w r)),
            sq_abs (Ls k (v' r))]
        rw [integral_add hi1c hi1s, integral_add hfc hfs]
        linarith
      have hpos1 : 0 ≤ 1 + UnitAddTorus.periodicFreqSq 1 k :=
        UnitAddTorus.one_le_one_add_periodicFreqSq 1 k |> le_trans zero_le_one
      have hmul := mul_le_mul_of_nonneg_left hadd_avg hpos1
      have hcon1 : (1 + UnitAddTorus.periodicFreqSq 1 k) *
          ∫ r in Ioo 0 T, (Lc k (w r) ^ 2 + Ls k (w r) ^ 2) = ∫ r in Ioo 0 T, f1 k r := by
        rw [← integral_const_mul]
      have hcon2 : (1 + UnitAddTorus.periodicFreqSq 1 k) *
          (T * ∫ r in Ioo 0 T,
            (2 * |Lc k (w r)| * |Lc k (v' r)| + 2 * |Ls k (w r)| * |Ls k (v' r)|)) =
          T * ∫ r in Ioo 0 T, f2 k r := by
        rw [mul_left_comm, ← integral_const_mul]
      conv_rhs at hmul => rw [mul_add, hcon1, hcon2]
      rw [pow_one, ← hLc_val, ← hLs_val]
      linarith
    have hrhs1 : ∫ r in Ioo 0 T, ∑ k ∈ S, f1 k r ≤
        TorusCk.sobolevCkNormConst 2 ^ 2 * ∫ r in Ioo 0 T, ‖v r‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict (integrableOn_finset_sum' S hf1_int)
        (hv_int.const_mul _) ?_
      filter_upwards [hvw_ae] with r hr
      calc ∑ k ∈ S, f1 k r
          = ∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) *
              (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (v r)) k ^ 2 +
                UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (v r)) k ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [f1]
            rw [hLc_val, hLs_val, ← hr, TorusCk.toPeriodicL2_toLowerL]
        _ ≤ ∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 2 *
              (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (v r)) k ^ 2 +
                UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (v r)) k ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 : 1 ≤ 1 + UnitAddTorus.periodicFreqSq 1 k :=
              UnitAddTorus.one_le_one_add_periodicFreqSq 1 k
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ ‖TorusCk.toPeriodicSobolev (v r)‖ ^ 2 := by
            have hhs := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq
              (TorusCk.toPeriodicSobolev (v r))
            have hs := hhs.summable.sum_le_tsum S fun _ _ ↦ by
              rw [one_pow, one_mul]
              exact mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 2 _).le
                (by positivity)
            rw [hhs.tsum_eq] at hs
            simpa only [one_pow, one_mul, TorusCk.toPeriodicSobolev_val] using hs
        _ ≤ (TorusCk.sobolevCkNormConst 2 * ‖v r‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (TorusCk.norm_toPeriodicSobolev_le (v r)) 2
        _ = TorusCk.sobolevCkNormConst 2 ^ 2 * ‖v r‖ ^ 2 := by ring
    have hrhs2 : ∫ r in Ioo 0 T, ∑ k ∈ S, f2 k r ≤
        (TorusCk.sobolevCkNormConst 2 ^ 2 * ∫ r in Ioo 0 T, ‖v r‖ ^ 2) +
          ∫ r in Ioo 0 T, ‖v' r‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_add (hv_int.const_mul _) hv'_int]
      refine setIntegral_mono_ae_restrict (integrableOn_finset_sum' S hf2_int)
        ((hv_int.const_mul _).add hv'_int) ?_
      filter_upwards [hvw_ae] with r hr
      calc ∑ k ∈ S, f2 k r
          ≤ ∑ k ∈ S, ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ 2 *
                (Lc k (w r) ^ 2 + Ls k (w r) ^ 2) +
              (Lc k (v' r) ^ 2 + Ls k (v' r) ^ 2)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            dsimp only [f2]
            have hcs1 : 2 * (1 + UnitAddTorus.periodicFreqSq 1 k) * |Lc k (w r)| * |Lc k (v' r)| ≤
                (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 2 * Lc k (w r) ^ 2 + Lc k (v' r) ^ 2 := by
              nlinarith [sq_nonneg ((1 + UnitAddTorus.periodicFreqSq 1 k) * |Lc k (w r)| -
                |Lc k (v' r)|), sq_abs (Lc k (w r)), sq_abs (Lc k (v' r))]
            have hcs2 : 2 * (1 + UnitAddTorus.periodicFreqSq 1 k) * |Ls k (w r)| * |Ls k (v' r)| ≤
                (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 2 * Ls k (w r) ^ 2 + Ls k (v' r) ^ 2 := by
              nlinarith [sq_nonneg ((1 + UnitAddTorus.periodicFreqSq 1 k) * |Ls k (w r)| -
                |Ls k (v' r)|), sq_abs (Ls k (w r)), sq_abs (Ls k (v' r))]
            linarith
        _ = (∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 2 *
                (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (v r)) k ^ 2 +
                  UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (v r)) k ^ 2)) +
              (∑ k ∈ S, (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (v' r)) k ^ 2 +
                UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (v' r)) k ^ 2)) := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
            · rw [hLc_val, hLs_val, ← hr, TorusCk.toPeriodicL2_toLowerL]
            · rw [hLc_val, hLs_val]
        _ ≤ ‖TorusCk.toPeriodicSobolev (v r)‖ ^ 2 + ‖TorusCk.toPeriodicL2 (v' r)‖ ^ 2 := by
            have hhs1 := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq
              (TorusCk.toPeriodicSobolev (v r))
            have hs1 := hhs1.summable.sum_le_tsum S fun _ _ ↦ by
              rw [one_pow, one_mul]
              exact mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 2 _).le
                (by positivity)
            rw [hhs1.tsum_eq] at hs1
            have hhs2 := UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one
              (TorusCk.toPeriodicL2 (v' r))
            have hs2 := hhs2.summable.sum_le_tsum S fun _ _ ↦ by
              rw [one_pow, one_mul]; exact by positivity
            rw [hhs2.tsum_eq] at hs2
            simp only [one_pow, one_mul, TorusCk.toPeriodicSobolev_val] at hs1 hs2
            exact add_le_add hs1 hs2
        _ ≤ (TorusCk.sobolevCkNormConst 2 * ‖v r‖) ^ 2 + ‖v' r‖ ^ 2 := by
            have b1 := pow_le_pow_left₀ (norm_nonneg _) (TorusCk.norm_toPeriodicSobolev_le (v r)) 2
            have b2 := pow_le_pow_left₀ (norm_nonneg _) (TorusCk.norm_toPeriodicL2_le (v' r)) 2
            exact add_le_add b1 b2
        _ = TorusCk.sobolevCkNormConst 2 ^ 2 * ‖v r‖ ^ 2 + ‖v' r‖ ^ 2 := by ring
    have htot := hstep_sum.trans (add_le_add hrhs1 (mul_le_mul_of_nonneg_left hrhs2 hT.le))
    have hdiv : T * ∑ k ∈ S, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 1 *
          (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (w t)) k ^ 2 +
            UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (w t)) k ^ 2) ≤ T * M := by
      refine htot.trans_eq ?_
      dsimp only [M]
      field_simp [hT.ne']
      ring
    exact le_of_mul_le_mul_left hdiv hT
  have hmem : UnitAddTorus.MemPeriodicSobolev 1 1 (TorusCk.toPeriodicL2 (w t)) := by
    rw [UnitAddTorus.memPeriodicSobolev_iff]
    exact summable_of_sum_le
      (fun k ↦ mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 1 k).le (by positivity))
      hsum_le
  refine ⟨hmem, fun hv ↦ ?_⟩
  let P : UnitAddTorus.PeriodicSobolev 2 1 1 := ⟨TorusCk.toPeriodicL2 (w t), hv⟩
  change ‖P‖ ^ 2 ≤ M
  rw [UnitAddTorus.PeriodicSobolev.norm_sq_eq_tsum, one_pow, one_mul]
  exact Real.tsum_le_of_sum_le
    (fun k ↦ mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 1 k).le (by positivity))
    hsum_le

private lemma contDiffOn_floryHugginsDeriv :
    ContDiffOn ℝ ⊤ floryHugginsDeriv (Ioo (-1) 1) := by
  have hfun : floryHugginsDeriv = fun x ↦ Real.log (1 + x) - Real.log (1 - x) :=
    funext floryHugginsDeriv_def
  rw [hfun]
  intro s hs
  have h1 : (1 + s) ≠ 0 := by linarith [hs.1]
  have h2 : (1 - s) ≠ 0 := by linarith [hs.2]
  have hc1 : ContDiffAt ℝ ⊤ (fun x ↦ Real.log (1 + x)) s :=
    (Real.contDiffAt_log.mpr h1).comp s (contDiffAt_const.add contDiffAt_id)
  have hc2 : ContDiffAt ℝ ⊤ (fun x ↦ Real.log (1 - x)) s :=
    (Real.contDiffAt_log.mpr h2).comp s (contDiffAt_const.sub contDiffAt_id)
  exact (hc1.sub hc2).contDiffWithinAt

/-- Composition of `floryHugginsDeriv` with a strictly interior `TorusCk k` function. -/
def floryHugginsDerivTorusCk {k : ℕ} (u : TorusCk k) (hu : ∀ z, -1 < u z ∧ u z < 1) :
    TorusCk k :=
  let hsub : Set.range (torusLift u) ⊆ Ioo (-1 : ℝ) 1 := by
    rintro _ ⟨x, rfl⟩
    rw [torusLift_apply]
    exact hu (fun i ↦ (x i : UnitAddCircle))
  let hcd : ContDiff ℝ k (torusLift fun z ↦ floryHugginsDeriv (u z)) := by
    have hcomp : torusLift (fun z ↦ floryHugginsDeriv (u z)) = floryHugginsDeriv ∘ torusLift u := by
      funext x
      rw [torusLift_apply, Function.comp_apply, torusLift_apply]
    rw [hcomp]
    exact (contDiffOn_floryHugginsDeriv.of_le le_top).comp_contDiff u.contDiff
      fun x ↦ hsub ⟨x, rfl⟩
  TorusCk.ofTorusContDiff (fun z ↦ floryHugginsDeriv (u z)) hcd

@[simp]
theorem floryHugginsDerivTorusCk_apply {k : ℕ} (u : TorusCk k)
    (hu : ∀ z, -1 < u z ∧ u z < 1) (z : UnitAddTorus (Fin 2)) :
    floryHugginsDerivTorusCk u hu z = floryHugginsDeriv (u z) := by
  unfold floryHugginsDerivTorusCk
  rw [TorusCk.coe_ofTorusContDiff]

/-- Uniform `TorusCk k` bound on `floryHugginsDerivTorusCk u hu` depending only on `k`, separation
`ε₀`, and `‖u‖ ≤ R`. -/
theorem exists_norm_floryHugginsDerivTorusCk_le (k : ℕ) {ε₀ R : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : TorusCk k) (hu : ∀ z, -1 < u z ∧ u z < 1),
      (∀ z, ε₀ ≤ 1 + u z ∧ ε₀ ≤ 1 - u z) → ‖u‖ ≤ R →
      ‖floryHugginsDerivTorusCk u hu‖ ≤ C := by
  let K : Set ℝ := Icc (-1 + ε₀) (1 - ε₀)
  rcases lt_or_ge (1 - ε₀) (-1 + ε₀) with hempty | hne
  · refine ⟨0, le_rfl, fun u hu hsep _ ↦ ?_⟩
    exfalso
    have h0 := hsep 0
    linarith
  have hK_sub : K ⊆ Ioo (-1 : ℝ) 1 := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hK_ne : K.Nonempty := ⟨-1 + ε₀, le_rfl, hne⟩
  have hMi : ∀ i : Fin (k + 1),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K, ‖iteratedFDeriv ℝ i floryHugginsDeriv s‖ ≤ M := fun i ↦ by
    have hcont : ContinuousOn (fun s ↦ ‖iteratedFDeriv ℝ i floryHugginsDeriv s‖) K := by
      refine ContinuousOn.norm ?_
      have hcd : ContDiffOn ℝ i floryHugginsDeriv (Ioo (-1) 1) :=
        contDiffOn_floryHugginsDeriv.of_le (by exact_mod_cast le_top)
      exact ((hcd.continuousOn_iteratedFDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).mono
        hK_sub).congr fun s hs ↦
          (iteratedFDerivWithin_of_isOpen i.1 isOpen_Ioo (hK_sub hs)).symm
    obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn hK_ne hcont
    exact ⟨max ‖iteratedFDeriv ℝ i floryHugginsDeriv s₀‖ 0, le_max_right _ _,
      fun s hs ↦ (hs₀ hs).trans (le_max_left _ _)⟩
  choose M hM0 hMb using hMi
  let Mmax : ℝ := ∑ i : Fin (k + 1), M i
  have hMmax : 0 ≤ Mmax := Finset.sum_nonneg fun i _ ↦ hM0 i
  let D : ℝ := max R 1
  have hD1 : 1 ≤ D := le_max_right R 1
  let B : Fin (k + 1) → ℝ := fun j ↦ (Nat.factorial j.1 : ℝ) * Mmax * D ^ j.1
  refine ⟨(∑ j : Fin (k + 1), B j) + 2 * B (Fin.last k), by
    refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
    fun u hu hsep huR ↦ ?_⟩
  have hsub : Set.range (torusLift u) ⊆ Ioo (-1 : ℝ) 1 := by
    rintro _ ⟨x, rfl⟩
    rw [torusLift_apply]
    exact hu (fun i ↦ (x i : UnitAddCircle))
  have hcd : ContDiff ℝ k (floryHugginsDeriv ∘ torusLift u) :=
    (contDiffOn_floryHugginsDeriv.of_le le_top).comp_contDiff u.contDiff fun x ↦ hsub ⟨x, rfl⟩
  have hper : ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ),
      (floryHugginsDeriv ∘ torusLift u) (x + fun i ↦ (m i : ℝ)) =
        (floryHugginsDeriv ∘ torusLift u) x := fun x m ↦ by
    rw [Function.comp_apply, Function.comp_apply, torusLift_apply, torusLift_apply]
    exact congrArg floryHugginsDeriv
      (TauCeti.UnitAddTorus.periodic_comp_coe (u : UnitAddTorus (Fin 2) → ℝ) m x)
  have hbdd : ∀ (j : Fin (k + 1)) (x : Fin 2 → ℝ),
      ‖iteratedFDeriv ℝ j (floryHugginsDeriv ∘ torusLift u) x‖ ≤ B j := fun j x ↦ by
    refine norm_iteratedFDeriv_comp_le' hsub isOpen_Ioo.uniqueDiffOn
      (contDiffOn_floryHugginsDeriv.of_le (by exact_mod_cast le_top)) u.contDiff
      (by exact_mod_cast Nat.lt_succ_iff.mp j.2) x
      (C := Mmax) (D := D) (fun i hij ↦ ?_) (fun i hi1 hij ↦ ?_)
    · have hzx : torusLift u x ∈ K := by
        rw [torusLift_apply]
        have hz := hsep (fun l ↦ (x l : UnitAddCircle))
        exact ⟨by linarith, by linarith⟩
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioo (hK_sub hzx)]
      let i' : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le (hij.trans (Nat.lt_succ_iff.mp j.2))⟩
      exact (hMb i' (torusLift u x) hzx).trans
        (Finset.single_le_sum (fun l _ ↦ hM0 l) (Finset.mem_univ i'))
    · rw [TorusCk.torusLift_coe]
      have h1 : ‖iteratedFDeriv ℝ i u.toCkHolderSpace x‖ ≤ ‖u‖ :=
        u.iteratedFDeriv_apply_le (hij.trans (Nat.lt_succ_iff.mp j.2)) x
      have h2 : ‖u‖ ≤ D := huR.trans (le_max_left R 1)
      have h3 : D ≤ D ^ i := by
        calc D = D ^ 1 := (pow_one D).symm
          _ ≤ D ^ i := pow_le_pow_right₀ hD1 hi1
      exact h1.trans (h2.trans h3)
  let w' : TorusCk k := TorusCk.ofBounds (floryHugginsDeriv ∘ torusLift u) hcd hper B
    (fun _ ↦ by positivity) hbdd
  have heq : floryHugginsDerivTorusCk u hu = w' := by
    apply TorusCk.ext
    intro z
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    rw [floryHugginsDerivTorusCk_apply, TorusCk.coe_toTorus (u := w'),
      congrFun (TorusCk.ofBounds_toCkHolderSpace _ _ _ _ _ _) x, Function.comp_apply,
      torusLift_apply]
  rw [heq]
  exact TorusCk.norm_ofBounds_le _ _ _ _ _ _

end Papers.arxiv_2401_16316
