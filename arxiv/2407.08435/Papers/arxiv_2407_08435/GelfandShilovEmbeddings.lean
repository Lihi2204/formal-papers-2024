module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.PilipovicSpaces

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Gel'fand–Shilov Space $\Sigma_1(\mathbf{R}^d)$ and Topological Vector Space Embeddings

Formalization of the Gel'fand–Shilov space $\Sigma_1(\mathbf{R}^d)$, its dual
$\Sigma_1'(\mathbf{R}^d)$, the coordinate-derivative bound `\eqref{Eq:Sigma1Coord}`, and the
continuous embedding chain `\eqref{Eq:TopVecSpacEmb}` from P. K. Ratnakumar, J. Toft, and J.
Vindas, *Non-isometric translation and modulation invariant Hilbert spaces* (`arXiv:2407.08435v1`,
Section 2), under standard Lean axioms.

## Main declarations

- `GelfandShilovSigmaOne`, `sigmaOneSeminorm`: Gel'fand–Shilov space $\Sigma_1(\mathbf{R}^d)$
  characterized via subexponential Hermite coefficient decay, with projective limit topology.
- `coordIteratedDeriv`, `GelfandShilovSigmaOne.exists_coordIteratedDeriv_bound`:
  coordinate-derivative bound `\eqref{Eq:Sigma1Coord}` on $\Sigma_1(\mathbf{R}^d)$.
- `GelfandShilovSigmaOneDual`, `GelfandShilovSigmaOneDualStep`: Gel'fand–Shilov ultradistribution
  dual $\Sigma_1'(\mathbf{R}^d)$ as an inductive limit of weighted sequence Banach spaces.
- `pilipovicFlatToSigmaOne`, `sigmaOneToSchwartz`, `schwartzToStrongDual`, `schwartzToTempered`,
  `strongDualToSigmaOneDual`, `sigmaOneDualToPilipovicDual`, `strongDualToPilipovicDual`,
  `temperedToPilipovicDualLM`: the continuous embedding chain `\eqref{Eq:TopVecSpacEmb}`,
  injectivity into $\mathcal{H}_\flat'(\mathbf{R}^d)$, and duality pairing compatibility.

## Source correspondence

- Section 2 (`\eqref{Eq:Sigma1Coord}`, `\eqref{Eq:TopVecSpacEmb}`): `GelfandShilovSigmaOne`,
  `GelfandShilovSigmaOneDual`, `pilipovicFlatToSigmaOne`, `sigmaOneToSchwartz`,
  `schwartzToStrongDual`, `schwartzToTempered`, `strongDualToSigmaOneDual`,
  `sigmaOneDualToPilipovicDual`, `strongDualToPilipovicDual`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2407_08435

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff LineDeriv NNReal SchwartzMap

/-! ### Gel'fand–Shilov space $\Sigma_1(\mathbf{R}^d)$ and its dual $\Sigma_1'(\mathbf{R}^d)$ -/

/-- Subexponential Hermite decay predicate defining $\Sigma_1(\mathbf{R}^d)$. -/
def InGelfandShilovSigmaOne (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  ∀ r : ℝ, 0 < r → BddAbove (Set.range fun α : Fin d → ℕ ↦
    ‖SchwartzMap.hermiteCoeffCLM d α f‖ * Real.exp (r * Real.sqrt (multiAbs α)))

/-- The Gel'fand–Shilov submodule $\Sigma_1(\mathbf{R}^d)$ inside Schwartz space. -/
def gelfandShilovSigmaOneSubmodule (d : ℕ) : Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) where
  carrier := {f | InGelfandShilovSigmaOne d f}
  zero_mem' _ _ := ⟨0, by rintro _ ⟨α, rfl⟩; simp⟩
  add_mem' {f g} hf hg r hr := bdd_range_add (hf r hr) (hg r hr) fun α ↦ by
    rw [map_add, ← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_nonneg _)
  smul_mem' c {f} hf r hr := bdd_range_smul (norm_nonneg c) (hf r hr) fun α ↦ by
    rw [map_smul, norm_smul, mul_assoc]

/-- The Gel'fand–Shilov space $\Sigma_1(\mathbf{R}^d)$. -/
abbrev GelfandShilovSigmaOne (d : ℕ) := gelfandShilovSigmaOneSubmodule d

/-- Projective limit seminorms on $\Sigma_1(\mathbf{R}^d)$ indexed by `r > 0`. -/
def sigmaOneSeminorm (d : ℕ) (r : {t : ℝ // 0 < t}) : Seminorm ℂ (GelfandShilovSigmaOne d) where
  toFun f := ⨆ α : Fin d → ℕ,
    ‖SchwartzMap.hermiteCoeffCLM d α f.1‖ * Real.exp (r.1 * Real.sqrt (multiAbs α))
  map_zero' := by simp
  add_le' f g := by
    refine ciSup_le fun α ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right
      (by rw [Submodule.coe_add, map_add]; exact norm_add_le _ _ :
        ‖SchwartzMap.hermiteCoeffCLM d α (f + g).1‖ ≤
          ‖SchwartzMap.hermiteCoeffCLM d α f.1‖ + ‖SchwartzMap.hermiteCoeffCLM d α g.1‖)
      (Real.exp_nonneg (r.1 * Real.sqrt (multiAbs α)))
    rw [add_mul] at h1
    exact h1.trans (add_le_add (le_ciSup (f.2 r.1 r.2) α) (le_ciSup (g.2 r.1 r.2) α))
  neg' f := by simp only [Submodule.coe_neg, map_neg, norm_neg]
  smul' c f := by
    simp only [Submodule.coe_smul, map_smul, norm_smul, mul_assoc]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

theorem term_le_sigmaOneSeminorm {d : ℕ} (r : {t : ℝ // 0 < t})
    (f : GelfandShilovSigmaOne d) (α : Fin d → ℕ) :
    ‖SchwartzMap.hermiteCoeffCLM d α f.1‖ * Real.exp (r.1 * Real.sqrt (multiAbs α)) ≤
      sigmaOneSeminorm d r f := le_ciSup (f.2 r.1 r.2) α

theorem norm_hermiteCoeffCLM_le_sigmaOneSeminorm {d : ℕ} (r : {t : ℝ // 0 < t})
    (f : GelfandShilovSigmaOne d) (α : Fin d → ℕ) :
    ‖SchwartzMap.hermiteCoeffCLM d α f.1‖ ≤
      sigmaOneSeminorm d r f * Real.exp (-r.1 * Real.sqrt (multiAbs α)) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact term_le_sigmaOneSeminorm r f α

instance (d : ℕ) : TopologicalSpace (GelfandShilovSigmaOne d) :=
  (SeminormFamily.moduleFilterBasis (sigmaOneSeminorm d)).topology
theorem withSeminorms_sigmaOne (d : ℕ) : WithSeminorms (sigmaOneSeminorm d) := ⟨rfl⟩
instance (d : ℕ) : IsTopologicalAddGroup (GelfandShilovSigmaOne d) :=
  (withSeminorms_sigmaOne d).isTopologicalAddGroup
instance (d : ℕ) : ContinuousSMul ℂ (GelfandShilovSigmaOne d) :=
  (withSeminorms_sigmaOne d).continuousSMul

/-! #### Coordinate-derivative decay bound `\eqref{Eq:Sigma1Coord}` on $\Sigma_1(\mathbf{R}^d)$ -/

/-- Repeated directional derivative operator along `v` on `𝓢(E, F)`. -/
def iterLineDerivCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] (v : E) :
    ℕ → 𝓢(E, F) →L[ℂ] 𝓢(E, F)
  | 0 => ContinuousLinearMap.id ℂ 𝓢(E, F)
  | k + 1 => (LineDeriv.lineDerivOpCLM ℂ 𝓢(E, F) v).comp (iterLineDerivCLM v k)

/-- Multi-index partial derivative operator `∂^β` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` along the
standard coordinate basis. -/
def coordIteratedDeriv (d : ℕ) (β : Fin d → ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (Finset.univ.toList).foldr
    (fun j acc ↦ (iterLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) (β j)).comp acc)
    (ContinuousLinearMap.id ℂ _)

theorem contDiff_top_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m f) := by
  induction m with | zero => simpa [iteratedDeriv_zero] using hf | succ m ih =>
    rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.1 ih).2

private theorem abs_hermite_rec_comb (n : ℕ) (A B : ℝ) :
    Real.sqrt (((n : ℝ) + 1) / 2) * |A| + Real.sqrt ((n : ℝ) / 2) * |B| ≤
      ((n : ℝ) + 1) * (|A| + |B|) := by
  have h1 : Real.sqrt (((n : ℝ) + 1) / 2) ≤ (n : ℝ) + 1 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have h2 : Real.sqrt ((n : ℝ) / 2) ≤ (n : ℝ) + 1 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  nlinarith [abs_nonneg A, abs_nonneg B]

theorem exists_abs_pow_mul_iteratedDeriv_hermiteFunction_le (k m : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (x : ℝ),
      |x| ^ k * |iteratedDeriv m (TauCeti.hermiteFunction n) x| ≤ C * ((n : ℝ) + 1) ^ N := by
  obtain ⟨C₀, hC₀, N₀, h0⟩ := SchwartzMap.exists_seminorm_hermitePiSchwartz_le 1 0 0
  have hbase : ∀ (n : ℕ) (x : ℝ), |TauCeti.hermiteFunction n x| ≤ C₀ * ((n : ℝ) + 1) ^ N₀ := by
    intro n x; have hsem := h0 (fun _ : Fin 1 ↦ n)
    have hpt := (SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ n)).le_seminorm ℂ 0 0
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ x))
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, SchwartzMap.hermitePiSchwartz_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
      Complex.norm_real, Real.norm_eq_abs, Finset.sum_singleton] at hsem hpt
    rw [add_comm] at hsem; exact hpt.trans hsem
  have hmain : ∀ s k m : ℕ, k + m = s → ∃ C > 0, ∀ (n : ℕ) (x : ℝ),
      |x| ^ k * |iteratedDeriv m (TauCeti.hermiteFunction n) x| ≤ C * ((n : ℝ) + 1) ^ (N₀ + s) := by
    intro s; induction s with
    | zero => intro k m hkm; obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := ⟨by omega, by omega⟩
              exact ⟨C₀, hC₀, fun n x ↦ by simpa [iteratedDeriv_zero] using hbase n x⟩
    | succ s ih =>
      intro k m hkm
      have hcomb : ∀ (k' m' : ℕ) (C : ℝ) (hC : 0 < C)
          (hih : ∀ (n : ℕ) (x : ℝ), |x| ^ k' * |iteratedDeriv m' (TauCeti.hermiteFunction n) x| ≤
            C * ((n : ℝ) + 1) ^ (N₀ + s)) (n : ℕ) (x : ℝ),
          |x| ^ k' * (Real.sqrt (((n : ℝ) + 1) / 2) *
              |iteratedDeriv m' (TauCeti.hermiteFunction (n + 1)) x| +
            Real.sqrt ((n : ℝ) / 2) *
              |iteratedDeriv m' (TauCeti.hermiteFunction (n - 1)) x|) ≤
            (C * 2 ^ (N₀ + s + 1)) * ((n : ℝ) + 1) ^ (N₀ + (s + 1)) := by
        intro k' m' C hC hih n x
        have hn1 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
        have hn0 : ((n - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          rcases n with _ | n <;> simp
        have hb1 : |x| ^ k' * |iteratedDeriv m' (TauCeti.hermiteFunction (n + 1)) x| ≤
            (C * 2 ^ (N₀ + s)) * ((n : ℝ) + 1) ^ (N₀ + s) :=
          (hih (n + 1) x).trans (by
            calc C * (((n + 1 : ℕ) : ℝ) + 1) ^ (N₀ + s)
                ≤ C * (2 * ((n : ℝ) + 1)) ^ (N₀ + s) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1 _) hC.le
              _ = (C * 2 ^ (N₀ + s)) * ((n : ℝ) + 1) ^ (N₀ + s) := by rw [mul_pow]; ring)
        have hb2 : |x| ^ k' * |iteratedDeriv m' (TauCeti.hermiteFunction (n - 1)) x| ≤
            (C * 2 ^ (N₀ + s)) * ((n : ℝ) + 1) ^ (N₀ + s) :=
          (hih (n - 1) x).trans (by
            have h1 : (((n - 1 : ℕ) : ℝ) + 1) ^ (N₀ + s) ≤ ((n : ℝ) + 1) ^ (N₀ + s) :=
              pow_le_pow_left₀ (by positivity) hn0 _
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (N₀ + s) := one_le_pow₀ (by norm_num)
            calc C * (((n - 1 : ℕ) : ℝ) + 1) ^ (N₀ + s)
                ≤ C * ((n : ℝ) + 1) ^ (N₀ + s) := mul_le_mul_of_nonneg_left h1 hC.le
              _ = (C * 1) * ((n : ℝ) + 1) ^ (N₀ + s) := by ring
              _ ≤ (C * 2 ^ (N₀ + s)) * ((n : ℝ) + 1) ^ (N₀ + s) := by gcongr)
        have hstep := abs_hermite_rec_comb n (iteratedDeriv m' (TauCeti.hermiteFunction (n + 1)) x)
          (iteratedDeriv m' (TauCeti.hermiteFunction (n - 1)) x)
        calc |x| ^ k' * (Real.sqrt (((n : ℝ) + 1) / 2) *
              |iteratedDeriv m' (TauCeti.hermiteFunction (n + 1)) x| +
              Real.sqrt ((n : ℝ) / 2) *
                |iteratedDeriv m' (TauCeti.hermiteFunction (n - 1)) x|)
            ≤ |x| ^ k' * (((n : ℝ) + 1) * (|iteratedDeriv m' (TauCeti.hermiteFunction (n + 1)) x| +
                |iteratedDeriv m' (TauCeti.hermiteFunction (n - 1)) x|)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = ((n : ℝ) + 1) * (|x| ^ k' * |iteratedDeriv m' (TauCeti.hermiteFunction (n + 1)) x| +
                |x| ^ k' * |iteratedDeriv m' (TauCeti.hermiteFunction (n - 1)) x|) := by ring
          _ ≤ ((n : ℝ) + 1) * ((C * 2 ^ (N₀ + s)) * ((n : ℝ) + 1) ^ (N₀ + s) +
                (C * 2 ^ (N₀ + s)) * ((n : ℝ) + 1) ^ (N₀ + s)) :=
              mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)
          _ = (C * 2 ^ (N₀ + s + 1)) * ((n : ℝ) + 1) ^ (N₀ + (s + 1)) := by
              rw [show N₀ + (s + 1) = (N₀ + s) + 1 by omega, pow_succ, pow_succ]; ring
      rcases m with _ | m
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨C, hC, hih⟩ := ih k 0 (by omega)
        refine ⟨C * 2 ^ (N₀ + s + 1), mul_pos hC (pow_pos (by norm_num) _), fun n x ↦ ?_⟩
        simp only [iteratedDeriv_zero]
        have hmul : x * TauCeti.hermiteFunction n x =
            Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x +
              Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x :=
          TauCeti.mul_hermiteFunction n x
        have habs : |x| ^ (k + 1) * |TauCeti.hermiteFunction n x| =
            |x| ^ k * |x * TauCeti.hermiteFunction n x| := by
          rw [pow_succ, abs_mul]; ring
        rw [habs, hmul]
        have htri : |Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x +
            Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x| ≤
            Real.sqrt (((n : ℝ) + 1) / 2) * |TauCeti.hermiteFunction (n + 1) x| +
            Real.sqrt ((n : ℝ) / 2) * |TauCeti.hermiteFunction (n - 1) x| :=
          (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _)])
        simpa only [iteratedDeriv_zero] using
          (mul_le_mul_of_nonneg_left htri (by positivity)).trans (hcomb k 0 C hC hih n x)
      · obtain ⟨C, hC, hih⟩ := ih k m (by omega)
        refine ⟨C * 2 ^ (N₀ + s + 1), mul_pos hC (pow_pos (by norm_num) _), fun n x ↦ ?_⟩
        have hd_eq : iteratedDeriv (m + 1) (TauCeti.hermiteFunction n) =
            iteratedDeriv m (deriv (TauCeti.hermiteFunction n)) := by
          rw [iteratedDeriv_succ']
        have hrec_fun : deriv (TauCeti.hermiteFunction n) = fun y : ℝ ↦
            Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) y -
              Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) y := by
          ext y; exact TauCeti.deriv_hermiteFunction n y
        have hcd1 : ContDiffAt ℝ m
            (fun y : ℝ ↦ Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) y) x :=
          (((TauCeti.contDiff_hermiteFunction (n - 1)).of_le le_top).const_smul
            (Real.sqrt ((n : ℝ) / 2))).contDiffAt.of_le (mod_cast le_top)
        have hcd2 : ContDiffAt ℝ m
            (fun y : ℝ ↦ Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) y) x :=
          (((TauCeti.contDiff_hermiteFunction (n + 1)).of_le le_top).const_smul
            (Real.sqrt (((n : ℝ) + 1) / 2))).contDiffAt.of_le (mod_cast le_top)
        have hsub : iteratedDeriv m (fun y : ℝ ↦
            Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) y -
              Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) y) x =
            iteratedDeriv m (fun y : ℝ ↦ Real.sqrt ((n : ℝ) / 2) *
              TauCeti.hermiteFunction (n - 1) y) x -
            iteratedDeriv m (fun y : ℝ ↦ Real.sqrt (((n : ℝ) + 1) / 2) *
              TauCeti.hermiteFunction (n + 1) y) x :=
          iteratedDeriv_sub hcd1 hcd2
        rw [hd_eq, hrec_fun, hsub,
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
        have htri : |Real.sqrt ((n : ℝ) / 2) * iteratedDeriv m (TauCeti.hermiteFunction (n - 1)) x -
            Real.sqrt (((n : ℝ) + 1) / 2) * iteratedDeriv m (TauCeti.hermiteFunction (n + 1)) x| ≤
            Real.sqrt (((n : ℝ) + 1) / 2) * |iteratedDeriv m (TauCeti.hermiteFunction (n + 1)) x| +
            Real.sqrt ((n : ℝ) / 2) * |iteratedDeriv m (TauCeti.hermiteFunction (n - 1)) x| :=
          (abs_sub _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _), add_comm])
        exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans (hcomb k m C hC hih n x)
  exact ⟨N₀ + (k + m), hmain (k + m) k m rfl⟩

private theorem iterLineDerivCLM_pi {d : ℕ} (i : Fin d) (m : ℕ) (g : Fin d → ℝ → ℝ)
    (hg : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (g j)) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hu : ∀ z, u z = ∏ j : Fin d, ((g j (z j) : ℝ) : ℂ)) (z : EuclideanSpace ℝ (Fin d)) :
    iterLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ i) m u z =
      ∏ j : Fin d, ((iteratedDeriv (if j = i then m else 0) (g j) (z j) : ℝ) : ℂ) := by
  induction m generalizing z with | zero => simp [iterLineDerivCLM, hu] | succ m ihm =>
    simp only [iterLineDerivCLM, ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply]
    let G : (Fin d → ℝ) → ℝ := fun w ↦
      ∏ j : Fin d, iteratedDeriv (if j = i then m else 0) (g j) (w j)
    have hG : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_prod fun j _ ↦
      (contDiff_top_iteratedDeriv (hg j) _).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    have hLb : L (EuclideanSpace.basisFun (Fin d) ℝ i) = Pi.single i (1 : ℝ) := by
      ext j; simp [L, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hprev_eq : ⇑(iterLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ i) m u) =
        Complex.ofRealCLM ∘ G ∘ L := funext fun w ↦ by simpa [G, L, Complex.ofReal_prod] using ihm w
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hprev_eq,
      (Complex.ofRealCLM.hasFDerivAt.comp z
        (((hG.differentiable (by simp) (L z)).hasFDerivAt).comp z L.hasFDerivAt)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, hLb, Complex.ofRealCLM_apply]
    have hpartial : fderiv ℝ G (L z) (Pi.single i (1 : ℝ)) =
        ∏ j : Fin d, iteratedDeriv (if j = i then m + 1 else 0) (g j) (z j) := by
      let curve : ℝ → (Fin d → ℝ) := fun t ↦ L z + t • Pi.single i (1 : ℝ)
      have hcurve : HasDerivAt curve (Pi.single i (1 : ℝ)) 0 := by
        simpa [curve] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add (L z)
      have hline : HasDerivAt (G ∘ curve) (fderiv ℝ G (L z) (Pi.single i (1 : ℝ))) 0 := by
        simpa [curve] using ((hG.differentiable (by simp) (curve 0)).hasFDerivAt).comp_hasDerivAt
          (x := (0 : ℝ)) hcurve
      have herase : ∀ t : ℝ, ∏ j ∈ Finset.univ.erase i,
          iteratedDeriv (if j = i then m else 0) (g j) (curve t j) =
          ∏ j ∈ Finset.univ.erase i, g j (z j) := fun t ↦ Finset.prod_congr rfl fun j hj ↦ by
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1; simp [curve, L, hji]
      have heq_fun : (G ∘ curve) = (fun t : ℝ ↦
          iteratedDeriv m (g i) (z i + t) * ∏ j ∈ Finset.univ.erase i, g j (z j)) := by
        ext t; simp only [Function.comp_apply, G]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), herase t]; simp [curve, L]
      have hd_i : HasDerivAt (fun t : ℝ ↦ iteratedDeriv m (g i) (z i + t))
          (iteratedDeriv (m + 1) (g i) (z i)) 0 := by
        have hcd : ContDiff ℝ 1 (iteratedDeriv m (g i)) :=
          (contDiff_top_iteratedDeriv (hg i) m).of_le (mod_cast le_top)
        rw [iteratedDeriv_succ]; simpa [Function.comp_def] using
          (hcd.differentiable (by simp) (z i + 0)).hasDerivAt.comp
            (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (z i))
      have hprod_rhs : ∏ j : Fin d, iteratedDeriv (if j = i then m + 1 else 0) (g j) (z j) =
          iteratedDeriv (m + 1) (g i) (z i) * ∏ j ∈ Finset.univ.erase i, g j (z j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp only [↓reduceIte]
        congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1; simp [hji]
      exact hline.unique (by rw [heq_fun, hprod_rhs]; exact hd_i.mul_const _)
    rw [hpartial, Complex.ofReal_prod]

theorem coordIteratedDeriv_hermitePiSchwartz (d : ℕ) (β γ : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordIteratedDeriv d β (SchwartzMap.hermitePiSchwartz d γ) x =
      ∏ j : Fin d, ((iteratedDeriv (β j) (TauCeti.hermiteFunction (γ j)) (x j) : ℝ) : ℂ) := by
  have hfold : ∀ (l : List (Fin d)) (_ : l.Nodup) (y : EuclideanSpace ℝ (Fin d)),
      (l.foldr (fun j acc ↦ (iterLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) (β j)).comp acc)
        (ContinuousLinearMap.id ℂ _)) (SchwartzMap.hermitePiSchwartz d γ) y =
        ∏ j : Fin d, ((iteratedDeriv (if j ∈ l then β j else 0)
          (TauCeti.hermiteFunction (γ j)) (y j) : ℝ) : ℂ) := by
    intro l; induction l with
    | nil => intro _ y; simp [SchwartzMap.hermitePiSchwartz_apply]
    | cons i l ih =>
      intro hl y; rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, ContinuousLinearMap.comp_apply]
      rw [iterLineDerivCLM_pi i (β i) _ (fun j ↦ contDiff_top_iteratedDeriv
        ((TauCeti.contDiff_hermiteFunction (γ j)).of_le le_top) _) _ (ih hl.2) y]
      refine Finset.prod_congr rfl fun j _ ↦ ?_; by_cases hji : j = i <;> simp [hji, hl.1]
  simpa [coordIteratedDeriv] using hfold Finset.univ.toList (Finset.nodup_toList _) x

/-- Coordinate-derivative growth bound `\eqref{Eq:Sigma1Coord}` on $\Sigma_1(\mathbf{R}^d)$:
for every `f : GelfandShilovSigmaOne d`, multi-indices `α β : Fin d → ℕ`, and `h > 0`, there
exists `C > 0` such that `‖x^α ∂^β f(x)‖ ≤ C * h ^ |α + β| * α! * β!` for all `x`. -/
theorem GelfandShilovSigmaOne.exists_coordIteratedDeriv_bound {d : ℕ}
    (f : GelfandShilovSigmaOne d) (α β : Fin d → ℕ) (h : ℝ) (hh : 0 < h) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖(∏ j : Fin d, ((x j : ℝ) : ℂ) ^ (α j)) * coordIteratedDeriv d β f.1 x‖ ≤
        C * h ^ (multiAbs α + multiAbs β) * (multiFactorial α : ℝ) * (multiFactorial β : ℝ) := by
  choose Nj Cj hCj hbj using fun j : Fin d ↦
    exists_abs_pow_mul_iteratedDeriv_hermiteFunction_le (α j) (β j)
  let K : ℕ := ∑ j : Fin d, Nj j; let Cprod : ℝ := ∏ j : Fin d, Cj j
  have hsum_coeff : Summable fun γ : Fin d → ℕ ↦
      ‖SchwartzMap.hermiteCoeffCLM d γ f.1‖ * (1 + (multiAbs γ : ℝ)) ^ K := by
    refine ((summable_one_add_multiAbs_pow_mul_exp_neg_sqrt d K 1 zero_lt_one).mul_left
      (sigmaOneSeminorm d ⟨1, zero_lt_one⟩ f)).of_nonneg_of_le (fun _ ↦ by positivity) fun γ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right
      (norm_hermiteCoeffCLM_le_sigmaOneSeminorm ⟨1, zero_lt_one⟩ f γ)
      (pow_nonneg (by positivity : 0 ≤ 1 + (multiAbs γ : ℝ)) K)
    linarith [show (sigmaOneSeminorm d ⟨1, zero_lt_one⟩ f *
        Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs γ))) * (1 + (multiAbs γ : ℝ)) ^ K =
      sigmaOneSeminorm d ⟨1, zero_lt_one⟩ f *
        ((1 + (multiAbs γ : ℝ)) ^ K * Real.exp (-1 * Real.sqrt (multiAbs γ))) by ring]
  let A : ℝ := Cprod *
    (∑' γ : Fin d → ℕ, ‖SchwartzMap.hermiteCoeffCLM d γ f.1‖ * (1 + (multiAbs γ : ℝ)) ^ K)
  let den : ℝ := h ^ (multiAbs α + multiAbs β) * (multiFactorial α : ℝ) * (multiFactorial β : ℝ)
  have hden_pos : 0 < den := mul_pos (mul_pos (pow_pos hh _)
    (Nat.cast_pos.2 (multiFactorial_pos α))) (Nat.cast_pos.2 (multiFactorial_pos β))
  refine ⟨max 1 (A / den), lt_max_of_lt_left zero_lt_one, fun x ↦ ?_⟩
  let ev : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ x).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
  have hseries : HasSum (fun γ : Fin d → ℕ ↦ ((∏ j : Fin d, ((x j : ℝ) : ℂ) ^ (α j)) *
      (SchwartzMap.hermiteCoeffCLM d γ f.1 *
        coordIteratedDeriv d β (SchwartzMap.hermitePiSchwartz d γ) x)))
      ((∏ j : Fin d, ((x j : ℝ) : ℂ) ^ (α j)) * coordIteratedDeriv d β f.1 x) :=
    (((ev.comp (coordIteratedDeriv d β)).hasSum
      (SchwartzMap.hasSum_hermite_expansion f.1)).mul_left _).congr_fun fun γ ↦ by
        simp [ev, map_smul, smul_eq_mul]
  have hterm_le : ∀ γ : Fin d → ℕ,
      ‖(∏ j : Fin d, ((x j : ℝ) : ℂ) ^ (α j)) * (SchwartzMap.hermiteCoeffCLM d γ f.1 *
        coordIteratedDeriv d β (SchwartzMap.hermitePiSchwartz d γ) x)‖ ≤
          Cprod * (‖SchwartzMap.hermiteCoeffCLM d γ f.1‖ * (1 + (multiAbs γ : ℝ)) ^ K) := by
    intro γ; rw [norm_mul, norm_mul, coordIteratedDeriv_hermitePiSchwartz, norm_prod, norm_prod]
    have hprod_le : (∏ j : Fin d, ‖((x j : ℝ) : ℂ) ^ (α j)‖) *
        (∏ j : Fin d, ‖((iteratedDeriv (β j) (TauCeti.hermiteFunction (γ j)) (x j) : ℝ) : ℂ)‖) ≤
          Cprod * (1 + (multiAbs γ : ℝ)) ^ K := by
      simp only [Cprod, K, ← Finset.prod_mul_distrib]
      have hfin : ∀ s : Finset (Fin d), ∏ j ∈ s, ‖((x j : ℝ) : ℂ) ^ (α j)‖ *
          ‖((iteratedDeriv (β j) (TauCeti.hermiteFunction (γ j)) (x j) : ℝ) : ℂ)‖ ≤
          ∏ j ∈ s, Cj j * (1 + (multiAbs γ : ℝ)) ^ (Nj j) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (mul_nonneg (hCj j).le (by positivity))
          simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have hγj : (γ j : ℝ) ≤ (multiAbs γ : ℝ) := by
            exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          exact (hbj j (γ j) (x j)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (hCj j).le)
      exact (hfin Finset.univ).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum])
    calc (∏ j : Fin d, ‖((x j : ℝ) : ℂ) ^ (α j)‖) *
          (‖SchwartzMap.hermiteCoeffCLM d γ f.1‖ *
            ∏ j : Fin d, ‖((iteratedDeriv (β j) (TauCeti.hermiteFunction (γ j)) (x j) : ℝ) : ℂ)‖)
        = ‖SchwartzMap.hermiteCoeffCLM d γ f.1‖ * ((∏ j : Fin d, ‖((x j : ℝ) : ℂ) ^ (α j)‖) *
            ∏ j : Fin d,
              ‖((iteratedDeriv (β j) (TauCeti.hermiteFunction (γ j)) (x j) : ℝ) : ℂ)‖) := by ring
      _ ≤ ‖SchwartzMap.hermiteCoeffCLM d γ f.1‖ * (Cprod * (1 + (multiAbs γ : ℝ)) ^ K) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = Cprod * (‖SchwartzMap.hermiteCoeffCLM d γ f.1‖ * (1 + (multiAbs γ : ℝ)) ^ K) := by ring
  have hnorm_le :
      ‖(∏ j : Fin d, ((x j : ℝ) : ℂ) ^ (α j)) * coordIteratedDeriv d β f.1 x‖ ≤ A := by
    rw [← hseries.tsum_eq]; exact (norm_tsum_le_tsum_norm hseries.summable.norm).trans
      ((Summable.tsum_le_tsum hterm_le hseries.summable.norm
        (hsum_coeff.mul_left Cprod)).trans_eq tsum_mul_left)
  calc _ ≤ A := hnorm_le
    _ = (A / den) * den := (div_mul_cancel₀ A hden_pos.ne').symm
    _ ≤ max 1 (A / den) * den := mul_le_mul_of_nonneg_right (le_max_right _ _) hden_pos.le
    _ = max 1 (A / den) * h ^ (multiAbs α + multiAbs β) *
          (multiFactorial α : ℝ) * (multiFactorial β : ℝ) := by simp only [den]; ring

/-! #### Dual space $\Sigma_1'(\mathbf{R}^d)$ -/

/-- The Gel'fand–Shilov dual space $\Sigma_1'(\mathbf{R}^d)$, represented by formal Hermite
coefficient sequences satisfying `‖coeff α‖ ≲ exp (r * √|α|)` for some `r > 0`. -/
@[ext]
structure GelfandShilovSigmaOneDual (d : ℕ) where
  /-- The `α`-th formal Hermite coefficient of a Gel'fand–Shilov functional. -/
  coeff : (Fin d → ℕ) → ℂ
  bdd' : ∃ r : ℝ, 0 < r ∧ BddAbove (Set.range fun α : Fin d → ℕ ↦
    ‖coeff α‖ * Real.exp (-r * Real.sqrt (multiAbs α)))

theorem sigmaOneDual_bdd_add {d : ℕ} {u v : (Fin d → ℕ) → ℂ} {r₁ r₂ : ℝ}
    (hu : BddAbove (Set.range fun α : Fin d → ℕ ↦ ‖u α‖ * Real.exp (-r₁ * Real.sqrt (multiAbs α))))
    (hv : BddAbove (Set.range fun α : Fin d → ℕ ↦
      ‖v α‖ * Real.exp (-r₂ * Real.sqrt (multiAbs α)))) :
    BddAbove (Set.range fun α : Fin d → ℕ ↦
      ‖u α + v α‖ * Real.exp (-max r₁ r₂ * Real.sqrt (multiAbs α))) :=
  bdd_range_add hu hv fun α ↦ by
    have he1 := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left r₁ r₂)) (Real.sqrt_nonneg (multiAbs α)))
    have he2 := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right r₁ r₂)) (Real.sqrt_nonneg (multiAbs α)))
    exact ((mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_nonneg _)).trans_eq
      (add_mul _ _ _)).trans (add_le_add (mul_le_mul_of_nonneg_left he1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left he2 (norm_nonneg _)))

instance (d : ℕ) : AddCommGroup (GelfandShilovSigmaOneDual d) where
  zero := ⟨0, 1, zero_lt_one, ⟨0, by rintro _ ⟨α, rfl⟩; simp⟩⟩
  add u v := ⟨u.coeff + v.coeff, max u.bdd'.choose v.bdd'.choose,
    lt_max_of_lt_left u.bdd'.choose_spec.1,
    sigmaOneDual_bdd_add u.bdd'.choose_spec.2 v.bdd'.choose_spec.2⟩
  neg u := ⟨-u.coeff, u.bdd'.choose, u.bdd'.choose_spec.1,
    bdd_range_smul zero_le_one u.bdd'.choose_spec.2 fun α ↦ by simp⟩
  sub u v := ⟨u.coeff - v.coeff, max u.bdd'.choose v.bdd'.choose,
    lt_max_of_lt_left u.bdd'.choose_spec.1, by
    simpa [sub_eq_add_neg] using sigmaOneDual_bdd_add u.bdd'.choose_spec.2
      (bdd_range_smul zero_le_one v.bdd'.choose_spec.2 fun α ↦ by simp)⟩
  nsmul n u := ⟨n • u.coeff, u.bdd'.choose, u.bdd'.choose_spec.1,
    bdd_range_smul (Nat.cast_nonneg n) u.bdd'.choose_spec.2 fun α ↦ by
      simp [nsmul_eq_mul, mul_assoc]⟩
  zsmul n u := ⟨n • u.coeff, u.bdd'.choose, u.bdd'.choose_spec.1,
    bdd_range_smul (Int.cast_nonneg (abs_nonneg n)) u.bdd'.choose_spec.2 fun α ↦ by
      simp [zsmul_eq_mul, Int.cast_abs, mul_assoc]⟩
  nsmul_zero _ := GelfandShilovSigmaOneDual.ext (zero_nsmul _)
  nsmul_succ _ _ := GelfandShilovSigmaOneDual.ext (succ_nsmul _ _)
  zsmul_zero' _ := GelfandShilovSigmaOneDual.ext (zero_zsmul _)
  zsmul_succ' n u :=
    GelfandShilovSigmaOneDual.ext (funext fun α ↦ SubNegMonoid.zsmul_succ' n (u.coeff α))
  zsmul_neg' n u :=
    GelfandShilovSigmaOneDual.ext (funext fun α ↦ SubNegMonoid.zsmul_neg' n (u.coeff α))
  add_assoc _ _ _ := GelfandShilovSigmaOneDual.ext (add_assoc _ _ _)
  zero_add _ := GelfandShilovSigmaOneDual.ext (zero_add _)
  add_zero _ := GelfandShilovSigmaOneDual.ext (add_zero _)
  neg_add_cancel _ := GelfandShilovSigmaOneDual.ext (neg_add_cancel _)
  add_comm _ _ := GelfandShilovSigmaOneDual.ext (add_comm _ _)
  sub_eq_add_neg _ _ := GelfandShilovSigmaOneDual.ext (sub_eq_add_neg _ _)

instance (d : ℕ) : Module ℂ (GelfandShilovSigmaOneDual d) where
  smul c u := ⟨c • u.coeff, u.bdd'.choose, u.bdd'.choose_spec.1,
    bdd_range_smul (norm_nonneg c) u.bdd'.choose_spec.2 fun α ↦ by simp [mul_assoc]⟩
  one_smul _ := GelfandShilovSigmaOneDual.ext (one_smul _ _)
  mul_smul _ _ _ := GelfandShilovSigmaOneDual.ext (mul_smul _ _ _)
  smul_zero _ := GelfandShilovSigmaOneDual.ext (smul_zero _)
  zero_smul u := GelfandShilovSigmaOneDual.ext (zero_smul ℂ u.coeff)
  smul_add c u v := GelfandShilovSigmaOneDual.ext (smul_add c u.coeff v.coeff)
  add_smul _ _ _ := GelfandShilovSigmaOneDual.ext (add_smul _ _ _)

@[simp] theorem sigmaOneDual_zero_coeff {d : ℕ} (α : Fin d → ℕ) :
    (0 : GelfandShilovSigmaOneDual d).coeff α = 0 := rfl
@[simp] theorem sigmaOneDual_add_coeff {d : ℕ} (u v : GelfandShilovSigmaOneDual d) (α : Fin d → ℕ) :
    (u + v).coeff α = u.coeff α + v.coeff α := rfl
@[simp] theorem sigmaOneDual_neg_coeff {d : ℕ} (u : GelfandShilovSigmaOneDual d) (α : Fin d → ℕ) :
    (-u).coeff α = -u.coeff α := rfl
@[simp] theorem sigmaOneDual_sub_coeff {d : ℕ} (u v : GelfandShilovSigmaOneDual d) (α : Fin d → ℕ) :
    (u - v).coeff α = u.coeff α - v.coeff α := rfl
@[simp] theorem sigmaOneDual_smul_coeff {d : ℕ} (c : ℂ) (u : GelfandShilovSigmaOneDual d)
    (α : Fin d → ℕ) : (c • u).coeff α = c * u.coeff α := rfl

/-- Step submodule of $\Sigma_1'(\mathbf{R}^d)$ at exponential rate `r : {t : ℝ // 0 < t}`. -/
def sigmaOneDualStepSubmodule (d : ℕ) (r : {t : ℝ // 0 < t}) :
    Submodule ℂ (GelfandShilovSigmaOneDual d) where
  carrier := {u | BddAbove (Set.range fun α : Fin d → ℕ ↦
    ‖u.coeff α‖ * Real.exp (-r.1 * Real.sqrt (multiAbs α)))}
  zero_mem' := ⟨0, by rintro _ ⟨α, rfl⟩; simp⟩
  add_mem' {u v} hu hv := by simpa [max_self] using sigmaOneDual_bdd_add hu hv
  smul_mem' c {u} hu := bdd_range_smul (norm_nonneg c) hu fun α ↦ by simp [mul_assoc]

/-- Step space of $\Sigma_1'(\mathbf{R}^d)$ at exponential rate `r : {t : ℝ // 0 < t}`. -/
def GelfandShilovSigmaOneDualStep (d : ℕ) (r : {t : ℝ // 0 < t}) :=
  ↥(sigmaOneDualStepSubmodule d r)
instance (d : ℕ) (r : {t : ℝ // 0 < t}) : AddCommGroup (GelfandShilovSigmaOneDualStep d r) :=
  Submodule.addCommGroup _
instance (d : ℕ) (r : {t : ℝ // 0 < t}) : Module ℂ (GelfandShilovSigmaOneDualStep d r) :=
  Submodule.module _

@[simp] theorem sigmaOneDualStep_coe_zero (d : ℕ) (r : {t : ℝ // 0 < t}) :
    (0 : GelfandShilovSigmaOneDualStep d r).1 = 0 := rfl
@[simp] theorem sigmaOneDualStep_coe_add {d : ℕ} {r : {t : ℝ // 0 < t}}
    (u v : GelfandShilovSigmaOneDualStep d r) : (u + v).1 = u.1 + v.1 := rfl
@[simp] theorem sigmaOneDualStep_coe_neg {d : ℕ} {r : {t : ℝ // 0 < t}}
    (u : GelfandShilovSigmaOneDualStep d r) : (-u).1 = -u.1 := rfl
@[simp] theorem sigmaOneDualStep_coe_sub {d : ℕ} {r : {t : ℝ // 0 < t}}
    (u v : GelfandShilovSigmaOneDualStep d r) : (u - v).1 = u.1 - v.1 := rfl
@[simp] theorem sigmaOneDualStep_coe_smul {d : ℕ} {r : {t : ℝ // 0 < t}} (c : ℂ)
    (u : GelfandShilovSigmaOneDualStep d r) : (c • u).1 = c • u.1 := rfl

/-- Weighted supremum norm on `GelfandShilovSigmaOneDualStep d r`. -/
def sigmaOneDualStepNorm (d : ℕ) (r : {t : ℝ // 0 < t})
    (u : GelfandShilovSigmaOneDualStep d r) : ℝ :=
  ⨆ α : Fin d → ℕ, ‖u.1.coeff α‖ * Real.exp (-r.1 * Real.sqrt (multiAbs α))

theorem sigmaOneDualStepNorm_nonneg {d : ℕ} {r : {t : ℝ // 0 < t}}
    (u : GelfandShilovSigmaOneDualStep d r) : 0 ≤ sigmaOneDualStepNorm d r u :=
  Real.iSup_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)

theorem term_le_sigmaOneDualStepNorm {d : ℕ} {r : {t : ℝ // 0 < t}}
    (u : GelfandShilovSigmaOneDualStep d r) (α : Fin d → ℕ) :
    ‖u.1.coeff α‖ * Real.exp (-r.1 * Real.sqrt (multiAbs α)) ≤ sigmaOneDualStepNorm d r u :=
  le_ciSup u.2 α

instance (d : ℕ) (r : {t : ℝ // 0 < t}) :
    NormedAddCommGroup (GelfandShilovSigmaOneDualStep d r) where
  norm := sigmaOneDualStepNorm d r
  dist u v := sigmaOneDualStepNorm d r (u - v)
  edist_dist _ _ := rfl
  dist_eq u v := by
    simp only [sigmaOneDualStepNorm, sigmaOneDualStep_coe_sub, sigmaOneDualStep_coe_add,
      sigmaOneDualStep_coe_neg]
    refine iSup_congr fun α ↦ ?_; congr 1
    change ‖u.1.coeff α - v.1.coeff α‖ = ‖-u.1.coeff α + v.1.coeff α‖
    rw [← norm_neg]; congr 1; ring
  dist_self u := by simp [sigmaOneDualStepNorm]
  dist_comm u v := by
    simp only [sigmaOneDualStepNorm, sigmaOneDualStep_coe_sub]
    refine iSup_congr fun α ↦ ?_; congr 1
    change ‖u.1.coeff α - v.1.coeff α‖ = ‖v.1.coeff α - u.1.coeff α‖; exact norm_sub_rev _ _
  dist_triangle u v w := by
    refine ciSup_le fun α ↦ ?_
    have hna : ‖(u - w).1.coeff α‖ ≤ ‖(u - v).1.coeff α‖ + ‖(v - w).1.coeff α‖ := by
      simpa [sigmaOneDualStep_coe_sub, sub_add_sub_cancel] using
        norm_add_le ((u - v).1.coeff α) ((v - w).1.coeff α)
    exact (mul_le_mul_of_nonneg_right hna (Real.exp_nonneg _)).trans_eq (add_mul _ _ _) |>.trans
      (add_le_add (term_le_sigmaOneDualStepNorm (u - v) α) (term_le_sigmaOneDualStepNorm (v - w) α))
  eq_of_dist_eq_zero {u v} huv := by
    apply Subtype.ext; ext α
    have hle := term_le_sigmaOneDualStepNorm (u - v) α; rw [huv] at hle
    rcases mul_eq_zero.1 (le_antisymm hle (by positivity)) with h1 | h2
    · rw [sigmaOneDualStep_coe_sub, sigmaOneDual_sub_coeff] at h1
      exact sub_eq_zero.1 (norm_eq_zero.1 h1)
    · exact absurd h2 (Real.exp_ne_zero _)

instance (d : ℕ) (r : {t : ℝ // 0 < t}) : NormedSpace ℂ (GelfandShilovSigmaOneDualStep d r) where
  norm_smul_le c u := by
    dsimp only [norm]; simp only [sigmaOneDualStepNorm, sigmaOneDualStep_coe_smul,
      sigmaOneDual_smul_coeff, norm_mul, mul_assoc]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).ge

/-- Canonical step inclusion into $\Sigma_1'(\mathbf{R}^d)$. -/
def sigmaOneDualStepIncl (d : ℕ) (r : {t : ℝ // 0 < t}) :
    GelfandShilovSigmaOneDualStep d r →ₗ[ℂ] GelfandShilovSigmaOneDual d :=
  (sigmaOneDualStepSubmodule d r).subtype

instance (d : ℕ) : TopologicalSpace (GelfandShilovSigmaOneDual d) :=
  locallyConvexInductiveTopology (sigmaOneDualStepIncl d)
theorem withSeminorms_sigmaOneDual (d : ℕ) :
    WithSeminorms (inductiveLimitSeminorms (sigmaOneDualStepIncl d)) :=
  withSeminorms_locallyConvexInductiveTopology (sigmaOneDualStepIncl d) rfl
instance (d : ℕ) : IsTopologicalAddGroup (GelfandShilovSigmaOneDual d) :=
  isTopologicalAddGroup_locallyConvexInductiveTopology (sigmaOneDualStepIncl d) rfl
instance (d : ℕ) : ContinuousSMul ℂ (GelfandShilovSigmaOneDual d) :=
  continuousSMul_locallyConvexInductiveTopology (sigmaOneDualStepIncl d) rfl

/-! ### Continuous embedding chain `\eqref{Eq:TopVecSpacEmb}` -/

private theorem pilipovicStep_exp_bound {d : ℕ} {h r M C : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hdom : ∀ α : Fin d → ℕ,
      h ^ multiAbs α * Real.exp (r * Real.sqrt (multiAbs α)) ≤ C * Real.sqrt (multiFactorial α))
    {z : ℂ} {α : Fin d → ℕ} (hz : ‖z‖ * Real.sqrt (multiFactorial α) / h ^ multiAbs α ≤ M) :
    ‖z‖ * Real.exp (r * Real.sqrt (multiAbs α)) ≤ M * C := by
  have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
  have h1 : ‖z‖ * Real.sqrt (multiFactorial α) ≤ M * h ^ multiAbs α := by
    have hmul := mul_le_mul_of_nonneg_right hz (pow_nonneg hh.le (multiAbs α))
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')] at hmul
  rw [← mul_div_cancel_right₀ (‖z‖ * Real.exp _) hsqrt_pos.ne', div_le_iff₀ hsqrt_pos]
  calc _ ≤ (M * h ^ multiAbs α) * Real.exp (r * Real.sqrt (multiAbs α)) := by
        nlinarith [Real.exp_nonneg (r * Real.sqrt (multiAbs α))]
    _ ≤ M * C * Real.sqrt (multiFactorial α) := by nlinarith [hdom α]

/-- Embedding $\mathcal{H}_\flat(\mathbf{R}^d) \hookrightarrow \Sigma_1(\mathbf{R}^d)$. -/
def pilipovicFlatToSigmaOne (d : ℕ) : PilipovicFlat d →L[ℂ] GelfandShilovSigmaOne d :=
  let lm : PilipovicFlat d →ₗ[ℂ] GelfandShilovSigmaOne d :=
    { toFun := fun f ↦ ⟨f.1, fun r hr ↦ by
        obtain ⟨h, hh, M, hM⟩ := f.2
        obtain ⟨C, _, hdom⟩ := exists_pow_mul_exp_sqrt_le_sqrt_multiFactorial d h r hh hr
        refine ⟨max 0 M * C, ?_⟩; rintro _ ⟨α, rfl⟩
        exact pilipovicStep_exp_bound hh
          (le_max_left 0 M) hdom ((hM (Set.mem_range_self α)).trans (le_max_right 0 M))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := lm
    cont := by
      refine (continuous_iff_forall_comp_inductiveLimit (withSeminorms_sigmaOne d)
        (pilipovicFlatStepIncl d) rfl lm).2 fun h ↦
        (withSeminorms_sigmaOne d).continuous_normedSpace_dom (PilipovicFlatStep d h) _ fun r ↦ ?_
      obtain ⟨C, _, hdom⟩ := exists_pow_mul_exp_sqrt_le_sqrt_multiFactorial d h.1 r.1 h.2 r.2
      refine ⟨C.toNNReal, fun ψ ↦ ciSup_le fun α ↦ ?_⟩
      exact ((pilipovicStep_exp_bound h.2 (pilipovicStepNorm_nonneg ψ) hdom
        (term_le_pilipovicStepNorm ψ α)).trans_eq (mul_comm _ C)).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (pilipovicStepNorm_nonneg ψ)) }

theorem injective_pilipovicFlatToSigmaOne (d : ℕ) :
    Function.Injective (pilipovicFlatToSigmaOne d) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : GelfandShilovSigmaOne d → _) h)

/-- Embedding $\Sigma_1(\mathbf{R}^d) \hookrightarrow \mathcal{S}(\mathbf{R}^d)$. -/
def sigmaOneToSchwartz (d : ℕ) :
    GelfandShilovSigmaOne d →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) where
  toLinearMap := (gelfandShilovSigmaOneSubmodule d).subtype
  cont := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms_sigmaOne d)
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
      (gelfandShilovSigmaOneSubmodule d).subtype (Seminorm.IsBounded.of_real fun ⟨k, m⟩ ↦ ?_)
    obtain ⟨C₁, _, N₁, hsem⟩ := SchwartzMap.exists_seminorm_hermitePiSchwartz_le d k m
    let r₁ : {t : ℝ // 0 < t} := ⟨1, zero_lt_one⟩
    have hS_sum := summable_one_add_multiAbs_pow_mul_exp_neg_sqrt d N₁ 1 zero_lt_one
    refine ⟨{r₁}, C₁ * ∑' α : Fin d → ℕ,
      (1 + (multiAbs α : ℝ)) ^ N₁ * Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs α)), fun f ↦ ?_⟩
    simp only [Finset.sup_singleton, Submodule.coe_subtype]
    have hterm : ∀ α : Fin d → ℕ, SchwartzMap.seminorm ℂ k m
        (SchwartzMap.hermiteCoeffCLM d α f.1 • SchwartzMap.hermitePiSchwartz d α) ≤
          (C₁ * sigmaOneSeminorm d r₁ f) *
            ((1 + (multiAbs α : ℝ)) ^ N₁ * Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs α))) := by
      intro α; rw [map_smul_eq_mul]
      exact (mul_le_mul (norm_hermiteCoeffCLM_le_sigmaOneSeminorm r₁ f α)
        (by simpa [multiAbs_def] using hsem α) (apply_nonneg _ _) (by positivity)).trans_eq
        (by simp only [r₁, multiAbs_def, Nat.cast_sum]; ring)
    have hsum_sem : Summable fun α : Fin d → ℕ ↦ SchwartzMap.seminorm ℂ k m
        (SchwartzMap.hermiteCoeffCLM d α f.1 • SchwartzMap.hermitePiSchwartz d α) :=
      (hS_sum.mul_left (C₁ * sigmaOneSeminorm d r₁ f)).of_nonneg_of_le
        (fun _ ↦ apply_nonneg _ _) hterm
    exact ((WithSeminorms.seminorm_le_tsum_of_hasSum
      ((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).continuous_seminorm (k, m))
      (SchwartzMap.hasSum_hermite_expansion f.1) hsum_sem).trans
      (Summable.tsum_le_tsum hterm hsum_sem (hS_sum.mul_left _))).trans_eq
      (by rw [tsum_mul_left]; ring)

theorem injective_sigmaOneToSchwartz (d : ℕ) : Function.Injective (sigmaOneToSchwartz d) :=
  fun _ _ h ↦ Subtype.ext h
instance (d : ℕ) : T2Space (GelfandShilovSigmaOne d) :=
  T2Space.of_injective_continuous (injective_sigmaOneToSchwartz d) (sigmaOneToSchwartz d).continuous

/-- Canonical continuous embedding of $\mathcal{S}(\mathbf{R}^d)$ into its strong dual. -/
def schwartzToStrongDual (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let I := SchwartzMap.integralCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let P := SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ).flip
  let lm : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    { toFun := fun f ↦ I.comp (P f), map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  { toLinearMap := lm
    cont := by
      refine continuous_of_continuousAt_zero lm ?_
      rw [ContinuousAt, map_zero, ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
      rintro ⟨B, V⟩ ⟨hB, hV⟩; obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 hV
      obtain ⟨k, C, hC, hL1⟩ := SchwartzMap.norm_toLp_le_seminorm ℂ ℂ 1
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
      obtain ⟨R, _, hBR⟩ := ((WithSeminorms.isVonNBounded_iff_finset_seminorm_bounded
        (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)).1 hB) (Finset.Iic (k, 0))
      let M : ℝ := C * R + 1
      filter_upwards [((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ
        ).hasBasis_zero_ball.mem_iff.2 ⟨⟨{(0, 0)}, ε / M⟩, div_pos hε (by positivity), Subset.rfl⟩)]
        with f hf g hgB
      apply hball; rw [Metric.mem_ball, dist_zero_right]
      have hf0 : SchwartzMap.seminorm ℂ 0 0 f < ε / M := by simpa [Seminorm.mem_ball_zero] using hf
      have hg_int : ∫ x : EuclideanSpace ℝ (Fin d), ‖g x‖ ≤ C * R := by
        rw [← SchwartzMap.norm_toLp_one]
        exact (hL1 g).trans (mul_le_mul_of_nonneg_left (hBR g hgB).le hC)
      have hIfg : ‖I (P f g)‖ ≤ (∫ x : EuclideanSpace ℝ (Fin d), ‖g x‖) *
          SchwartzMap.seminorm ℂ 0 0 f := by
        change ‖∫ x : EuclideanSpace ℝ (Fin d), g x * f x‖ ≤ _; rw [← integral_mul_const]
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ norm_nonneg _) (g.integrable.norm.mul_const _)
          (ae_of_all _ fun x ↦ ?_))
        dsimp only; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f x) (norm_nonneg _)
      have hle : ‖lm f g‖ ≤ M * SchwartzMap.seminorm ℂ 0 0 f := by
        change ‖I (P f g)‖ ≤ _; nlinarith [apply_nonneg (SchwartzMap.seminorm ℂ 0 0) f]
      exact hle.trans_lt ((mul_lt_mul_of_pos_left hf0 (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by positivity))) }

/-- Canonical continuous embedding of $\mathcal{S}(\mathbf{R}^d)$ into tempered distributions
$\mathcal{S}'(\mathbf{R}^d)$. -/
def schwartzToTempered (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin d)) ℂ volume

/-- Canonical continuous linear map from the strong dual of $\mathcal{S}(\mathbf{R}^d)$ to
tempered distributions $\mathcal{S}'(\mathbf{R}^d)$. -/
def strongDualToTempered (d : ℕ) :
    StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) ℂ

theorem exists_hermite_coeff_exp_bound {d : ℕ} (T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ) :
    BddAbove (Set.range fun α : Fin d → ℕ ↦
      ‖T (SchwartzMap.hermitePiSchwartz d α)‖ * Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs α))) := by
  obtain ⟨s, C₀, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
    ((normSeminorm ℂ ℂ).comp T.toLinearMap) (continuous_norm.comp T.continuous)
  choose Cp hCp Np hpp using fun p : ℕ × ℕ ↦
    SchwartzMap.exists_seminorm_hermitePiSchwartz_le d p.1 p.2
  let N : ℕ := s.sup Np; let C₁ : ℝ := ∑ p ∈ s, Cp p
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun p _ ↦ (hCp p).le
  obtain ⟨C₂, _, hexp⟩ := exists_one_add_pow_le_exp_sqrt N 1 zero_lt_one
  refine ⟨(C₀ : ℝ) * C₁ * C₂, fun _ ⟨α, hi⟩ ↦ ?_⟩; subst hi; dsimp only
  set W : ℝ := 1 + (multiAbs α : ℝ)
  have hW1 : 1 ≤ W := by linarith [Nat.cast_nonneg (α := ℝ) (multiAbs α)]
  have hsup_le : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
      (SchwartzMap.hermitePiSchwartz d α) ≤ C₁ * W ^ N :=
    Seminorm.finset_sup_apply_le (mul_nonneg hC₁ (by positivity)) fun p hp ↦
      (by simpa [W, multiAbs_def] using hpp p α :
        SchwartzMap.seminorm ℂ p.1 p.2 (SchwartzMap.hermitePiSchwartz d α) ≤ Cp p * W ^ Np p).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hp))
          (hCp p).le).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun q _ ↦ (hCp q).le) hp) (by positivity)))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc ‖T (SchwartzMap.hermitePiSchwartz d α)‖
      ≤ (C₀ : ℝ) * (C₁ * W ^ N) := (hs _).trans (mul_le_mul_of_nonneg_left hsup_le C₀.coe_nonneg)
    _ = ((C₀ : ℝ) * C₁) * W ^ N := by ring
    _ ≤ ((C₀ : ℝ) * C₁) * (C₂ * Real.exp (1 * Real.sqrt (multiAbs α))) :=
          mul_le_mul_of_nonneg_left (hexp (multiAbs α)) (mul_nonneg C₀.coe_nonneg hC₁)
    _ = (C₀ : ℝ) * C₁ * C₂ * Real.exp (1 * Real.sqrt (multiAbs α)) := by ring

/-- Continuous linear embedding from the strong dual of $\mathcal{S}(\mathbf{R}^d)$ into
$\Sigma_1'(\mathbf{R}^d)$ via Hermite coefficients `T ↦ (α ↦ T (Ψ_α))`. -/
def strongDualToSigmaOneDual (d : ℕ) :
    StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] GelfandShilovSigmaOneDual d :=
  let r₁ : {t : ℝ // 0 < t} := ⟨1, zero_lt_one⟩
  let toStep : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ]
      GelfandShilovSigmaOneDualStep d r₁ :=
    { toFun := fun T ↦ ⟨⟨fun α ↦ T (SchwartzMap.hermitePiSchwartz d α),
        1, zero_lt_one, exists_hermite_coeff_exp_bound T⟩, exists_hermite_coeff_exp_bound T⟩
      map_add' := fun _ _ ↦ Subtype.ext (GelfandShilovSigmaOneDual.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (GelfandShilovSigmaOneDual.ext (funext fun _ ↦ rfl)) }
  have hcont_step : Continuous toStep := by
    have hB : Bornology.IsVonNBounded ℂ (Set.range fun α : Fin d → ℕ ↦
        (Real.exp (-Real.sqrt (multiAbs α)) : ℂ) • SchwartzMap.hermitePiSchwartz d α) := by
      refine (WithSeminorms.isVonNBounded_iff_seminorm_bounded
        (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)).2 fun ⟨k, m⟩ ↦ ?_
      obtain ⟨C₁, hC₁, N₁, hsem⟩ := SchwartzMap.exists_seminorm_hermitePiSchwartz_le d k m
      obtain ⟨C₂, _, hexp⟩ := exists_one_add_pow_le_exp_sqrt N₁ 1 zero_lt_one
      refine ⟨C₁ * C₂ + 1, by positivity, fun _ ⟨α, hi⟩ ↦ ?_⟩; subst hi; dsimp only
      change SchwartzMap.seminorm ℂ k m
        ((Real.exp (-Real.sqrt (multiAbs α)) : ℂ) • SchwartzMap.hermitePiSchwartz d α) < _
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.exp_neg, inv_mul_eq_div]
      have hdiv : SchwartzMap.seminorm ℂ k m (SchwartzMap.hermitePiSchwartz d α) /
          Real.exp (Real.sqrt (multiAbs α)) ≤ C₁ * C₂ := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        calc SchwartzMap.seminorm ℂ k m (SchwartzMap.hermitePiSchwartz d α)
            ≤ C₁ * (1 + (multiAbs α : ℝ)) ^ N₁ := by simpa [multiAbs_def] using hsem α
          _ ≤ C₁ * C₂ * Real.exp (Real.sqrt (multiAbs α)) := by
                have h2 := hexp (multiAbs α); rw [one_mul] at h2; nlinarith
      linarith
    refine continuous_of_continuousAt_zero toStep ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [ContinuousLinearMap.eventually_nhds_zero_mapsTo hB
      (Metric.ball_mem_nhds (0 : ℂ) (half_pos hε))] with T hT
    rw [dist_zero_right]
    have hnorm_le : ‖toStep T‖ ≤ ε / 2 := ciSup_le fun α ↦ by
      have hmem := hT (Set.mem_range_self α)
      simp only [Metric.mem_ball, dist_zero_right, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)] at hmem
      change ‖T (SchwartzMap.hermitePiSchwartz d α)‖ *
        Real.exp (-r₁.1 * Real.sqrt (multiAbs α)) ≤ ε / 2
      simpa [r₁, mul_comm] using hmem.le
    linarith
  { toLinearMap := (sigmaOneDualStepIncl d r₁).comp toStep
    cont := (continuous_inductiveLimit_step (sigmaOneDualStepIncl d) rfl r₁).comp hcont_step }

/-- Linear embedding of tempered distributions $\mathcal{S}'(\mathbf{R}^d)$ into
$\Sigma_1'(\mathbf{R}^d)$ via Hermite coefficients. -/
def temperedToSigmaOneDualLM (d : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] GelfandShilovSigmaOneDual d where
  toFun T := ⟨fun α ↦ T (SchwartzMap.hermitePiSchwartz d α), 1, zero_lt_one,
    exists_hermite_coeff_exp_bound ((UniformConvergenceCLM.ofFun (RingHom.id ℂ) ℂ
      {s : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | Finite s}).symm T)⟩
  map_add' _ _ := GelfandShilovSigmaOneDual.ext rfl
  map_smul' _ _ := GelfandShilovSigmaOneDual.ext (funext fun _ ↦ rfl)

private theorem sigmaOneDual_pilipovic_bound {d : ℕ} {h r M C : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hdom : ∀ α : Fin d → ℕ, (1 / h) ^ multiAbs α * Real.exp (r * Real.sqrt (multiAbs α)) ≤
      C * Real.sqrt (multiFactorial α))
    {z : ℂ} {α : Fin d → ℕ} (hz : ‖z‖ * Real.exp (-r * Real.sqrt (multiAbs α)) ≤ M) :
    ‖z‖ / (Real.sqrt (multiFactorial α) * h ^ multiAbs α) ≤ M * C := by
  have h1 : ‖z‖ ≤ M * Real.exp (r * Real.sqrt (multiAbs α)) := by
    rwa [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hz
  have h2 := hdom α; rw [one_div, inv_pow, inv_mul_eq_div, div_le_iff₀ (pow_pos hh _)] at h2
  rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α)))
    (pow_pos hh _))]; nlinarith

/-- Continuous linear embedding
$\Sigma_1'(\mathbf{R}^d) \hookrightarrow \mathcal{H}_\flat'(\mathbf{R}^d)$. -/
def sigmaOneDualToPilipovicDual (d : ℕ) :
    GelfandShilovSigmaOneDual d →L[ℂ] PilipovicFlatDual d :=
  let lm : GelfandShilovSigmaOneDual d →ₗ[ℂ] PilipovicFlatDual d :=
    { toFun := fun u ↦ ⟨u.coeff, fun h hh ↦ by
        obtain ⟨r, hr, M, hM⟩ := u.bdd'
        obtain ⟨C, _, hdom⟩ := exists_pow_mul_exp_sqrt_le_sqrt_multiFactorial d
          (1 / h) r (one_div_pos.2 hh) hr
        exact ⟨max 0 M * C, fun _ ⟨α, hi⟩ ↦ hi ▸ sigmaOneDual_pilipovic_bound hh
          (le_max_left 0 M) hdom ((hM (Set.mem_range_self α)).trans (le_max_right 0 M))⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := lm
    cont := by
      refine (continuous_iff_forall_comp_inductiveLimit (withSeminorms_pilipovicDual d)
        (sigmaOneDualStepIncl d) rfl lm).2 fun r ↦
        (withSeminorms_pilipovicDual d).continuous_normedSpace_dom
          (GelfandShilovSigmaOneDualStep d r) _ fun h ↦ ?_
      obtain ⟨C, _, hdom⟩ := exists_pow_mul_exp_sqrt_le_sqrt_multiFactorial d
        (1 / h.1) r.1 (one_div_pos.2 h.2) r.2
      exact ⟨C.toNNReal, fun u ↦ ciSup_le fun α ↦ ((sigmaOneDual_pilipovic_bound h.2
        (sigmaOneDualStepNorm_nonneg u) hdom (term_le_sigmaOneDualStepNorm u α)).trans_eq
        (mul_comm _ C)).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (sigmaOneDualStepNorm_nonneg u))⟩ }

@[simp] theorem sigmaOneDualToPilipovicDual_coeff {d : ℕ} (u : GelfandShilovSigmaOneDual d) :
    (sigmaOneDualToPilipovicDual d u).coeff = u.coeff := rfl
theorem injective_sigmaOneDualToPilipovicDual (d : ℕ) :
    Function.Injective (sigmaOneDualToPilipovicDual d) := fun _ _ h ↦
  GelfandShilovSigmaOneDual.ext (congrArg PilipovicFlatDual.coeff h)

/-- Composite continuous linear embedding from the strong dual of $\mathcal{S}(\mathbf{R}^d)$
into $\mathcal{H}_\flat'(\mathbf{R}^d)$. -/
def strongDualToPilipovicDual (d : ℕ) :
    StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] PilipovicFlatDual d :=
  (sigmaOneDualToPilipovicDual d).comp (strongDualToSigmaOneDual d)

/-- Composite linear embedding from $\mathcal{S}'(\mathbf{R}^d)$ into
$\mathcal{H}_\flat'(\mathbf{R}^d)$. -/
def temperedToPilipovicDualLM (d : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] PilipovicFlatDual d :=
  (sigmaOneDualToPilipovicDual d).toLinearMap.comp (temperedToSigmaOneDualLM d)

@[simp] theorem strongDualToPilipovicDual_coeff {d : ℕ}
    (T : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (α : Fin d → ℕ) :
    (strongDualToPilipovicDual d T).coeff α = T (SchwartzMap.hermitePiSchwartz d α) := rfl
@[simp] theorem temperedToPilipovicDualLM_coeff {d : ℕ}
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (α : Fin d → ℕ) :
    (temperedToPilipovicDualLM d T).coeff α = T (SchwartzMap.hermitePiSchwartz d α) := rfl

theorem injective_strongDualToPilipovicDual (d : ℕ) :
    Function.Injective (strongDualToPilipovicDual d) := fun T₁ T₂ h ↦ by
  ext f; have hf := SchwartzMap.hasSum_hermite_expansion f
  have hc : ∀ α, T₁ (SchwartzMap.hermitePiSchwartz d α) = T₂ (SchwartzMap.hermitePiSchwartz d α) :=
    congrFun (congrArg PilipovicFlatDual.coeff h)
  exact ((T₁.hasSum hf).congr_fun fun α ↦ by rw [map_smul, map_smul, hc α]).unique (T₂.hasSum hf)

theorem injective_temperedToPilipovicDualLM (d : ℕ) :
    Function.Injective (temperedToPilipovicDualLM d) := fun _ _ h ↦
  (UniformConvergenceCLM.ofFun (RingHom.id ℂ) ℂ
    {s : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | Finite s}).symm.injective
    (injective_strongDualToPilipovicDual d h)

/-- `pilipovicDualPairing` extends the distributional duality pairing on
$\mathcal{S}'(\mathbf{R}^d)$ to
$\mathcal{H}_\flat'(\mathbf{R}^d) \times \mathcal{H}_\flat(\mathbf{R}^d)$. -/
theorem pilipovicDualPairing_temperedToPilipovicDualLM {d : ℕ}
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : PilipovicFlat d) :
    pilipovicDualPairing d (temperedToPilipovicDualLM d T) φ = T φ.1 := by
  rw [pilipovicDualPairing_def]
  let T' : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
    (UniformConvergenceCLM.ofFun (RingHom.id ℂ) ℂ
      {s : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | Finite s}).symm T
  have hf := SchwartzMap.hasSum_hermite_expansion φ.1
  have hT := (T'.hasSum hf).congr_fun fun α ↦ by
    rw [map_smul, smul_eq_mul, mul_comm]
  exact hT.tsum_eq

end Papers.arxiv_2407_08435
