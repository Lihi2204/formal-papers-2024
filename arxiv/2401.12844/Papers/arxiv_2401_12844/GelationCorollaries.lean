module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12844.Defs
public import Papers.arxiv_2401_12844.LagrangeFormula

import Papers.arxiv_2401_12844.BranchingSolution
import Papers.arxiv_2401_12844.BranchingTrajectory
import Papers.arxiv_2401_12844.GeneratingPDE
import Papers.arxiv_2401_12844.ProgenyClosedForm
import Papers.arxiv_2401_12844.ProgenySymmetry
import PaperLib.LinearAlgebra.Matrix.PerronSpectralBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid

/-!
# Gelation Time and Branching Solution for Multicomponent Coagulation

Formalization of the gelation-time characterization (`cor:gelation_time`), the explicit branching
process formula for the multicomponent Smoluchowski equation with monodisperse initial data
(`cor:sol_multicomponent_smolochukowski`), pre-gelation full-equation well-posedness, and an
intended-domain joint non-vacuity check on a non-degenerate two-component system, all proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.12844».mul_reducedSmoluchowskiSol_monodisperse_eq`,
  `Papers.«arxiv-2401.12844».reducedSmoluchowskiSol_eq_coagProgenyProb`,
  `Papers.«arxiv-2401.12844».reducedSmoluchowskiSol_eq_coagProgenyProb_of_isIrreducible`,
  `Papers.«arxiv-2401.12844».eq_coagProgenyProb_of_isSmoluchowskiSolution`: explicit branching
  total-progeny representation of solutions to the reduced and full multicomponent Smoluchowski
  equations with monodisperse initial data.
* `Papers.«arxiv-2401.12844».totalMassVec_reducedSmoluchowskiSol_monodisperse`,
  `Papers.«arxiv-2401.12844».isSmoluchowskiSolution_reducedSmoluchowskiSol_monodisperse`:
  exact extinction-probability formula for the total mass vector for all $t \ge 0$ and verification
  that `reducedSmoluchowskiSol` solves the full multicomponent Smoluchowski equation prior to
  gelation.
* `Papers.«arxiv-2401.12844».perronRoot_expectedOffspring_eq_one_iff`,
  `Papers.«arxiv-2401.12844».forall_multitypeExtinctionProb_coagOffspringPMF_eq_one_iff`,
  `Papers.«arxiv-2401.12844».isGelationTime_reducedSmoluchowskiSol_criticalGelationTime`,
  `Papers.«arxiv-2401.12844».isGelationTime_of_isGlobalSmoluchowskiSolution_monodisperse`:
  branching criticality characterization and identification of the gelation time
  $T_c = \rho(A P)^{-1}$ for both the reduced and full multicomponent Smoluchowski equations.
* `Papers.«arxiv-2401.12844».multicomponent_monodisperse_joint_nonvacuity`: concrete
  non-degenerate $m = 2$ system with unequal weights satisfying all standing assumptions and
  conclusions simultaneously.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (Corollary 2.4, Corollary 2.5) and Section 3.4
(proofs of Corollaries 2.4–2.6).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2401_12844

/-! ### 1. Integral Representation and Perturbation Continuity -/

section PerturbationContinuity

private lemma reducedSmoluchowskiSol_integral_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) {n : Fin m → ℕ} (_hn : n ≠ 0) (s : ℝ) :
    reducedSmoluchowskiSol A w₀ s n =
      Real.exp (-dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) * s) *
        (w₀ n + ∫ τ in (0 : ℝ)..s,
          Real.exp (dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) * τ) *
            ((1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
              if k = 0 ∨ k = n then 0
              else coagKernel A k (n - k) * reducedSmoluchowskiSol A w₀ τ k *
                reducedSmoluchowskiSol A w₀ τ (n - k))) := by
  let c := dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀)
  let g : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
    if k = 0 ∨ k = n then 0
    else coagKernel A k (n - k) * reducedSmoluchowskiSol A w₀ τ k *
      reducedSmoluchowskiSol A w₀ τ (n - k)
  have hg_eq : ∀ τ : ℝ, g τ = (1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
      coagKernel A k (n - k) * reducedSmoluchowskiSol A w₀ τ k *
        reducedSmoluchowskiSol A w₀ τ (n - k) := by
    intro τ
    dsimp only [g]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rcases hk with rfl | rfl
      · simp
      · have hk0 : k - k = 0 := funext fun j ↦ Nat.sub_self (k j)
        simp [hk0]
    · rfl
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (c * τ) * reducedSmoluchowskiSol A w₀ τ n
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (Real.exp (c * τ) * g τ) τ := by
    intro τ
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * τ) * c) τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).exp
    have hmul := hexp.mul (hasDerivAt_reducedSmoluchowskiSol A w₀ n τ)
    refine hmul.congr_deriv ?_
    rw [hg_eq τ]
    ring
  have hφ_cont : Continuous (fun τ ↦ Real.exp (c * τ) * g τ) := by
    refine (continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
    split_ifs
    · exact continuous_const
    · exact (continuous_const.mul (continuous_reducedSmoluchowskiSol A w₀ k)).mul
        (continuous_reducedSmoluchowskiSol A w₀ (n - k))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hφ_deriv τ)
    (hφ_cont.intervalIntegrable 0 s)
  have hφ0 : φ 0 = w₀ n := by simp [φ]
  have hφs : φ s = w₀ n + ∫ τ in (0 : ℝ)..s, Real.exp (c * τ) * g τ := by linarith
  calc
    reducedSmoluchowskiSol A w₀ s n
      = Real.exp (-c * s) * φ s := by
          dsimp only [φ]
          rw [← mul_assoc, ← Real.exp_add, show -c * s + c * s = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (-c * s) * (w₀ n + ∫ τ in (0 : ℝ)..s, Real.exp (c * τ) * g τ) := by rw [hφs]

private lemma continuous_reducedSmoluchowskiSol_perturb {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) :
    ∀ (N : ℕ) (n : Fin m → ℕ), clusterSize n ≤ N →
      Continuous (fun q : ℝ × ℝ ↦
        reducedSmoluchowskiSol (Matrix.of fun a b ↦ A a b + q.1)
          (monodisperseInit fun a ↦ p a + q.1) q.2 n) := by
  classical
  let Aε : ℝ → Matrix (Fin m) (Fin m) ℝ := fun ε ↦ Matrix.of fun a b ↦ A a b + ε
  let pε : ℝ → Fin m → ℝ := fun ε a ↦ p a + ε
  intro N
  induction N with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := clusterSize_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp_rw [reducedSmoluchowskiSol_zero_cluster, monodisperseInit_zero]
    exact continuous_const
  | succ N ih =>
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0
      simp_rw [reducedSmoluchowskiSol_zero_cluster, monodisperseInit_zero]
      exact continuous_const
    · have heq : (fun q : ℝ × ℝ ↦
          reducedSmoluchowskiSol (Aε q.1) (monodisperseInit (pε q.1)) q.2 n) =
          fun q : ℝ × ℝ ↦
            Real.exp (-dotProduct (fun i ↦ (n i : ℝ))
                (Aε q.1 *ᵥ totalMassVec (monodisperseInit (pε q.1))) * q.2) *
              (monodisperseInit (pε q.1) n + ∫ τ in (0 : ℝ)..q.2,
                Real.exp (dotProduct (fun i ↦ (n i : ℝ))
                    (Aε q.1 *ᵥ totalMassVec (monodisperseInit (pε q.1))) * τ) *
                  ((1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
                    if k = 0 ∨ k = n then 0
                    else coagKernel (Aε q.1) k (n - k) *
                      reducedSmoluchowskiSol (Aε q.1) (monodisperseInit (pε q.1)) τ k *
                      reducedSmoluchowskiSol (Aε q.1) (monodisperseInit (pε q.1)) τ (n - k))) :=
        funext fun q ↦ reducedSmoluchowskiSol_integral_eq _ _ hn0 q.2
      rw [heq]
      let c : ℝ → ℝ := fun ε ↦
        dotProduct (fun i ↦ (n i : ℝ)) (Aε ε *ᵥ totalMassVec (monodisperseInit (pε ε)))
      have hc_cont : Continuous c := by
        have hm : ∀ ε : ℝ, totalMassVec (monodisperseInit (pε ε)) = pε ε :=
          fun ε ↦ funext (totalMassVec_monodisperseInit (pε ε))
        dsimp only [c]
        simp_rw [hm]
        simp only [dotProduct, Matrix.mulVec, Aε, pε, Matrix.of_apply]
        fun_prop
      have hw0_cont : Continuous (fun ε : ℝ ↦ monodisperseInit (pε ε) n) := by
        simp only [monodisperseInit_def, pε]
        refine continuous_finsetSum _ fun i _ ↦ ?_
        split_ifs
        · fun_prop
        · exact continuous_const
      let F : ℝ → ℝ → ℝ := fun ε τ ↦
        Real.exp (c ε * τ) * ((1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
          if k = 0 ∨ k = n then 0
          else coagKernel (Aε ε) k (n - k) *
            reducedSmoluchowskiSol (Aε ε) (monodisperseInit (pε ε)) τ k *
            reducedSmoluchowskiSol (Aε ε) (monodisperseInit (pε ε)) τ (n - k))
      have hF_cont : Continuous F.uncurry := by
        dsimp only [Function.uncurry, F]
        refine (continuous_exp.comp ((hc_cont.comp continuous_fst).mul continuous_snd)).mul ?_
        refine continuous_const.mul (continuous_finsetSum _ fun k hk ↦ ?_)
        by_cases hkn : k = 0 ∨ k = n
        · simp only [hkn, ↓reduceIte]
          exact continuous_const
        · push Not at hkn
          simp only [hkn.1, hkn.2, or_self, ↓reduceIte]
          have hk_le : clusterSize k ≤ N :=
            Nat.lt_succ_iff.mp ((clusterSize_lt_of_mem_clusterBox hk hkn.2).trans_le hn)
          have hsub_le : clusterSize (n - k) ≤ N :=
            Nat.lt_succ_iff.mp ((clusterSize_sub_lt_of_mem_clusterBox hk hkn.1).trans_le hn)
          have hker_cont : Continuous (fun q : ℝ × ℝ ↦ coagKernel (Aε q.1) k (n - k)) := by
            simp only [coagKernel_apply, Aε, Matrix.of_apply]
            fun_prop
          exact (hker_cont.mul (ih k hk_le)).mul (ih (n - k) hsub_le)
      have hint_cont : Continuous (fun q : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..q.2, F q.1 τ) :=
        intervalIntegral.continuous_parametric_primitive_of_continuous hF_cont
      exact (continuous_exp.comp ((hc_cont.comp continuous_fst).neg.mul continuous_snd)).mul
        ((hw0_cont.comp continuous_fst).add hint_cont)

end PerturbationContinuity

/-! ### 2. Explicit Branching Formula, Total Mass, and Full Smoluchowski Solution -/

section MulticomponentSolution

/-- Global branching-process mass identity for `reducedSmoluchowskiSol` with monodisperse initial
data, holding for all $t \ge 0$, $i \in \{0, \ldots, m-1\}$, and $\mathbf{n} \in \mathbb{N}_0^m$:
$$n_i w_{\mathbf{n}}(t) = p_i \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n}).$$ -/
theorem mul_reducedSmoluchowskiSol_monodisperse_eq {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin m) (n : Fin m → ℕ) :
    (n i : ℝ) * reducedSmoluchowskiSol A (monodisperseInit p) t n =
      p i * coagProgenyProb A p t i n := by
  let Aε : ℝ → Matrix (Fin m) (Fin m) ℝ := fun ε ↦ Matrix.of fun a b ↦ A a b + ε
  let pε : ℝ → Fin m → ℝ := fun ε a ↦ p a + ε
  have : Nonempty (Fin m) := ⟨i⟩
  have hev : ∀ ε ∈ Set.Ioi (0 : ℝ),
      (n i : ℝ) * reducedSmoluchowskiSol (Aε ε) (monodisperseInit (pε ε)) t n =
        pε ε i * coagProgenyClosedForm (Aε ε) (pε ε) t i n := by
    intro ε hε
    have hε_pos : 0 < ε := hε
    have hAε_symm : (Aε ε).IsSymm := by
      ext a b
      simp [Aε, hA_symm.apply a b]
    have hAε_pos : ∀ a b, 0 < Aε ε a b := fun a b ↦ add_pos_of_nonneg_of_pos (hA_nn a b) hε_pos
    have hAε_nn : ∀ a b, 0 ≤ Aε ε a b := fun a b ↦ (hAε_pos a b).le
    have hAε_irr : (Aε ε).IsIrreducible :=
      (Matrix.isIrreducible_iff_forall_hasAccess hAε_nn).mpr fun a b ↦
        ⟨1, le_rfl, by simpa using hAε_pos a b⟩
    have hpε_pos : ∀ a, 0 < pε ε a := fun a ↦ add_pos_of_nonneg_of_pos (hp_nn a) hε_pos
    have hpε_nn : ∀ a, 0 ≤ pε ε a := fun a ↦ (hpε_pos a).le
    have hB_irr : (Aε ε * Matrix.diagonal (pε ε)).IsIrreducible :=
      Matrix.isIrreducible_mul_diagonal_of_pos hAε_irr hpε_pos
    have hTc_pos : 0 < criticalGelationTime (Aε ε) (pε ε) := by
      rw [criticalGelationTime_def]
      exact inv_pos.mpr (Matrix.perronRoot_pos_of_isIrreducible hB_irr)
    rw [← coagProgenyProb_eq_closedForm ht hAε_nn hpε_nn]
    exact mul_reducedSmoluchowskiSol_monodisperse_eq_of_pos_tc hAε_symm hAε_nn hpε_nn hTc_pos ht
      i n
  have hlhs_cont : Continuous (fun ε : ℝ ↦
      (n i : ℝ) * reducedSmoluchowskiSol (Aε ε) (monodisperseInit (pε ε)) t n) :=
    continuous_const.mul ((continuous_reducedSmoluchowskiSol_perturb A p (clusterSize n) n
      le_rfl).comp (continuous_id.prodMk continuous_const))
  have hrhs_cont : Continuous (fun ε : ℝ ↦ pε ε i * coagProgenyClosedForm (Aε ε) (pε ε) t i n) := by
    refine (by dsimp only [pε]; fun_prop : Continuous (fun ε ↦ pε ε i)).mul ?_
    simp_rw [coagProgenyClosedForm_def]
    refine continuous_finsetSum _ fun I _ ↦ ?_
    split_ifs
    · refine Continuous.mul ?_ (continuous_finsetProd _ fun l _ ↦ ?_)
      · simp only [coagJacSubsetCoeff_def]
        refine continuous_finsetSum _ fun σ _ ↦ ?_
        split_ifs
        · refine continuous_const.mul (continuous_finsetProd _ fun k _ ↦ ?_)
          simp only [Aε, pε, Matrix.of_apply]
          fun_prop
        · exact continuous_const
      · simp only [coagColRate_def, Aε, pε, Matrix.of_apply]
        fun_prop
    · exact continuous_const
  have hA0 : Aε 0 = A := by ext a b; simp [Aε]
  have hp0 : pε 0 = p := by ext a; simp [pε]
  have heq0 : (n i : ℝ) * reducedSmoluchowskiSol (Aε 0) (monodisperseInit (pε 0)) t n =
      pε 0 i * coagProgenyClosedForm (Aε 0) (pε 0) t i n := by
    refine tendsto_nhds_unique (l := 𝓝[Set.Ioi (0 : ℝ)] 0)
      (f := fun ε : ℝ ↦
        (n i : ℝ) * reducedSmoluchowskiSol (Aε ε) (monodisperseInit (pε ε)) t n)
      (hlhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    refine (hrhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hev ε hε).symm
  rw [hA0, hp0, ← coagProgenyProb_eq_closedForm ht hA_nn hp_nn] at heq0
  exact heq0

/-- At the zero multi-index $\mathbf{n} = \mathbf{0}$, `reducedSmoluchowskiSol` with monodisperse
initial data vanishes for all $t \in \mathbb{R}$. -/
theorem reducedSmoluchowskiSol_monodisperse_zero_cluster {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (t : ℝ) :
    reducedSmoluchowskiSol A (monodisperseInit p) t 0 = 0 := by
  rw [reducedSmoluchowskiSol_zero_cluster, monodisperseInit_zero]

/-- Explicit total-progeny representation of `reducedSmoluchowskiSol` with monodisperse initial
data for all $t \ge 0$ and every coordinate $i$ with $n_i > 0$. -/
theorem reducedSmoluchowskiSol_monodisperse_eq_coagProgenyProb_of_nonneg {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : 0 ≤ t) {n : Fin m → ℕ} {i : Fin m} (hni : 0 < n i) :
    reducedSmoluchowskiSol A (monodisperseInit p) t n =
      p i / (n i : ℝ) * coagProgenyProb A p t i n := by
  have hne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hni.ne'
  have hmul := mul_reducedSmoluchowskiSol_monodisperse_eq hA_symm hA_nn hp_nn ht i n
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
  exact hmul

/-- Pre-gelation explicit multitype-branching solution formula on $[0, T_c)$ under symmetry and
entrywise nonnegativity of $A$ and $p$. -/
theorem reducedSmoluchowskiSol_eq_coagProgenyProb {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Ico 0 (criticalGelationTime A p))
    {n : Fin m → ℕ} {i : Fin m} (hni : 0 < n i) :
    reducedSmoluchowskiSol A (monodisperseInit p) t n =
      p i / (n i : ℝ) * coagProgenyProb A p t i n :=
  reducedSmoluchowskiSol_monodisperse_eq_coagProgenyProb_of_nonneg hA_symm hA_nn hp_nn ht.1 hni

/-- Pre-gelation explicit multitype-branching solution formula on $[0, T_c)$ for symmetric
irreducible $A$ and nonnegative weights $p$. -/
theorem reducedSmoluchowskiSol_eq_coagProgenyProb_of_isIrreducible {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Ico 0 (criticalGelationTime A p))
    {n : Fin m → ℕ} {i : Fin m} (hni : 0 < n i) :
    reducedSmoluchowskiSol A (monodisperseInit p) t n =
      p i / (n i : ℝ) * coagProgenyProb A p t i n :=
  reducedSmoluchowskiSol_eq_coagProgenyProb hA_symm hA_irr.nonneg hp_nn ht hni

/-- Any mass-conserving solution of the full multicomponent Smoluchowski equation with monodisperse
initial data and summable first moments on $[0, T)$ satisfies the total-progeny formula
$w_{\mathbf{n}}(t) = \frac{p_i}{n_i} \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$. -/
theorem eq_coagProgenyProb_of_isSmoluchowskiSolution {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ} {T : ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    (hw : IsSmoluchowskiSolution A (monodisperseInit p) w T)
    (hw_mom : ∀ t ∈ Set.Ico 0 T, ∀ j : Fin m,
      Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * w t k))
    (hw_mass : ∀ t ∈ Set.Ico 0 T, ∀ j : Fin m,
      totalMassVec (w t) j = totalMassVec (monodisperseInit p) j)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) {n : Fin m → ℕ} {i : Fin m} (hni : 0 < n i) :
    w t n = p i / (n i : ℝ) * coagProgenyProb A p t i n := by
  rw [eq_reducedSmoluchowskiSol_of_isSmoluchowskiSolution hw hw_mom hw_mass ht n]
  exact reducedSmoluchowskiSol_monodisperse_eq_coagProgenyProb_of_nonneg
    hA_symm hA_nn hp_nn ht.1 hni

/-- Global first-moment summability of `reducedSmoluchowskiSol A (monodisperseInit p)` for all
$t \ge 0$. -/
theorem summable_coord_mul_reducedSmoluchowskiSol_monodisperse {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin m) :
    Summable (fun n : Fin m → ℕ ↦
      (n i : ℝ) * reducedSmoluchowskiSol A (monodisperseInit p) t n) := by
  have hsum : Summable (fun n : Fin m → ℕ ↦ p i * coagProgenyProb A p t i n) :=
    ((summable_multitypeProgenyPGF (coagOffspringPMF A p t) i (s := fun _ ↦ (1 : ℝ))
      (fun _ ↦ by norm_num)).congr fun n ↦ by
        simp [coagProgenyProb_def]).mul_left (p i)
  exact hsum.congr fun n ↦ (mul_reducedSmoluchowskiSol_monodisperse_eq
    hA_symm hA_nn hp_nn ht i n).symm

/-- Exact formula for the total mass vector of `reducedSmoluchowskiSol A (monodisperseInit p)` at
every $t \ge 0$ in terms of the multitype extinction probability:
$$m_i(t) = p_i \, \mathbb{P}_t(\lvert \mathbf{T}^{(i)} \rvert < \infty).$$ -/
theorem totalMassVec_reducedSmoluchowskiSol_monodisperse {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin m) :
    totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) t) i =
      p i * multitypeExtinctionProb (coagOffspringPMF A p t) i := by
  rw [totalMassVec_apply]
  simp_rw [mul_reducedSmoluchowskiSol_monodisperse_eq hA_symm hA_nn hp_nn ht i, tsum_mul_left,
    coagProgenyProb_def, tsum_multitypeProgenyProb_eq_extinctionProb]

private lemma vec_le_pow_mulVec_of_le_mulVec {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {u : Fin m → ℝ} (hu : ∀ i, u i ≤ (M *ᵥ u) i) :
    ∀ (k : ℕ) (i : Fin m), u i ≤ ((M ^ k) *ᵥ u) i
  | 0, i => by simp
  | k + 1, i => by
    have ih := vec_le_pow_mulVec_of_le_mulVec hM hu k
    have hpow_nn : ∀ a b, 0 ≤ (M ^ k) a b := by
      clear ih
      induction k with
      | zero => intro a b; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      | succ k ihk =>
        intro a b; rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (ihk a c) (hM c b)
    refine (ih i).trans ?_
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    change (∑ j : Fin m, (M ^ k) i j * u j) ≤ ∑ j : Fin m, (M ^ k) i j * (M *ᵥ u) j
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu j) (hpow_nn i j)

private lemma multitypeExtinctionProb_coagOffspringPMF_eq_one_of_perronRoot_lt_one {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i) {t : ℝ} (ht : 0 ≤ t)
    (hρ : Matrix.perronRoot (t • (A * Matrix.diagonal p)) < 1) (i : Fin m) :
    multitypeExtinctionProb (coagOffspringPMF A p t) i = 1 := by
  let M : Matrix (Fin m) (Fin m) ℝ := t • (A * Matrix.diagonal p)
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ by
    simp only [M, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    exact mul_nonneg ht (mul_nonneg (hA_nn a b) (hp_nn b))
  let q : Fin m → ℝ := multitypeExtinctionProb (coagOffspringPMF A p t)
  let u : Fin m → ℝ := fun a ↦ 1 - q a
  have hu_nn : ∀ a, 0 ≤ u a := fun a ↦ sub_nonneg.mpr (measureReal_le_one)
  have hq_eq : ∀ a, q a = Real.exp (-(M *ᵥ u) a) := by
    intro a
    have hfp := multitypeExtinctionProb_eq_offspringPGF (coagOffspringPMF A p t) a
    rw [multitypeOffspringPGF_coagOffspringPMF ht hA_nn hp_nn, ← Real.exp_sum] at hfp
    refine hfp.trans (congrArg Real.exp ?_)
    simp only [M, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [u, q]
    ring
  have hu_le : ∀ a, u a ≤ (M *ᵥ u) a := fun a ↦ by
    have hexp := Real.add_one_le_exp (-(M *ᵥ u) a)
    rw [← hq_eq a] at hexp
    dsimp only [u]
    linarith
  obtain ⟨C, hC_pos, ρ, hρ_mem, hpow_le⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  have hu_bound : ∀ k : ℕ, u i ≤ C * (∑ j : Fin m, u j) * ρ ^ k := by
    intro k
    calc
      u i ≤ ((M ^ k) *ᵥ u) i := vec_le_pow_mulVec_of_le_mulVec hM_nn hu_le k i
      _ = ∑ j : Fin m, (M ^ k) i j * u j := rfl
      _ ≤ ∑ j : Fin m, (C * ρ ^ k) * u j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hpow_le k i j)) (hu_nn j)
      _ = C * (∑ j : Fin m, u j) * ρ ^ k := by
          rw [← Finset.mul_sum]; ring
  have htend : Tendsto (fun k : ℕ ↦ C * (∑ j : Fin m, u j) * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).const_mul
      (C * ∑ j : Fin m, u j)
  have hu_le0 : u i ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hu_bound
  have hu0 : u i = 0 := le_antisymm hu_le0 (hu_nn i)
  dsimp only [u, q] at hu0
  linarith

/-- Pre-gelation conservation of the total mass vector for `reducedSmoluchowskiSol` with
monodisperse initial data on $[0, T_c)$. -/
theorem totalMassVec_reducedSmoluchowskiSol_monodisperse_preGelation {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Ico 0 (criticalGelationTime A p)) (i : Fin m) :
    totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) t) i =
      totalMassVec (monodisperseInit p) i := by
  have hρ_lt : Matrix.perronRoot (t • (A * Matrix.diagonal p)) < 1 := by
    rw [Matrix.perronRoot_smul_of_nonneg ht.1]
    by_cases hρ0 : Matrix.perronRoot (A * Matrix.diagonal p) = 0
    · simp [hρ0]
    · have hρ_pos : 0 < Matrix.perronRoot (A * Matrix.diagonal p) :=
        lt_of_le_of_ne (Matrix.perronRoot_nonneg _) (Ne.symm hρ0)
      have hlt := ht.2
      rw [criticalGelationTime_def] at hlt
      calc
        t * Matrix.perronRoot (A * Matrix.diagonal p)
          < (Matrix.perronRoot (A * Matrix.diagonal p))⁻¹ *
              Matrix.perronRoot (A * Matrix.diagonal p) :=
            mul_lt_mul_of_pos_right hlt hρ_pos
        _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
  rw [totalMassVec_reducedSmoluchowskiSol_monodisperse hA_symm hA_nn hp_nn ht.1 i,
    multitypeExtinctionProb_coagOffspringPMF_eq_one_of_perronRoot_lt_one hA_nn hp_nn ht.1 hρ_lt i,
    mul_one, totalMassVec_monodisperseInit]

/-- `reducedSmoluchowskiSol A (monodisperseInit p)` solves the full multicomponent Smoluchowski
coagulation equation on $[0, T_c)$. -/
theorem isSmoluchowskiSolution_reducedSmoluchowskiSol_monodisperse {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i) :
    IsSmoluchowskiSolution A (monodisperseInit p)
      (reducedSmoluchowskiSol A (monodisperseInit p)) (criticalGelationTime A p) :=
  isSmoluchowskiSolution_reducedSmoluchowskiSol A (monodisperseInit p)
    (criticalGelationTime A p) fun _ ht j ↦
      ⟨summable_coord_mul_reducedSmoluchowskiSol_monodisperse hA_symm hA_nn hp_nn ht.1 j,
        totalMassVec_reducedSmoluchowskiSol_monodisperse_preGelation
          hA_symm hA_nn hp_nn ht j⟩

end MulticomponentSolution

/-! ### 3. Branching Criticality and Gelation Time -/

section GelationTimeCriticality

/-- Positivity of the critical gelation time $T_c = \rho(A P)^{-1} > 0$ for an irreducible
matrix $A$ on a nonempty type set with strictly positive weights $p_i > 0$. -/
theorem criticalGelationTime_pos {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_irr : A.IsIrreducible) (hp_pos : ∀ i, 0 < p i) :
    0 < criticalGelationTime A p := by
  rw [criticalGelationTime_def]
  exact inv_pos.mpr (Matrix.perronRoot_pos_of_isIrreducible
    (Matrix.isIrreducible_mul_diagonal_of_pos hA_irr hp_pos))

/-- Criticality of the expected offspring matrix $M_t = t A P$: for $t \ge 0$,
$\rho(t A P) = 1$ if and only if $t = T_c = \rho(A P)^{-1}$. -/
theorem perronRoot_expectedOffspring_eq_one_iff {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_irr : A.IsIrreducible) (hp_pos : ∀ i, 0 < p i) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.perronRoot (t • (A * Matrix.diagonal p)) = 1 ↔ t = criticalGelationTime A p := by
  have hρ_pos : 0 < Matrix.perronRoot (A * Matrix.diagonal p) :=
    Matrix.perronRoot_pos_of_isIrreducible (Matrix.isIrreducible_mul_diagonal_of_pos hA_irr hp_pos)
  rw [Matrix.perronRoot_smul_of_nonneg ht, criticalGelationTime_def,
    mul_eq_one_iff_eq_inv₀ hρ_pos.ne']

/-- Identification of `coagOffspringPMF A p t` with `poissonOffspringPMF` of the expected
offspring matrix $t A P$ for $t \ge 0$ and nonnegative $A, p$. -/
theorem coagOffspringPMF_eq_poissonOffspringPMF_expected {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i) :
    coagOffspringPMF A p t =
      poissonOffspringPMF (fun k l ↦ Real.toNNReal ((t • (A * Matrix.diagonal p)) k l)) := by
  rw [coagOffspringPMF_def]
  congr 1
  funext k l
  congr 1
  rw [coagOffspringRate_eq_of_nonneg ht hA_nn hp_nn]
  simp [Matrix.smul_apply, Matrix.mul_diagonal, mul_assoc]

private lemma isIrreducible_smul_mul_diagonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} (hA_irr : A.IsIrreducible) (hp_pos : ∀ i, 0 < p i)
    {t : ℝ} (ht : 0 < t) :
    (t • (A * Matrix.diagonal p)).IsIrreducible := by
  have hB_irr : (A * Matrix.diagonal p).IsIrreducible :=
    Matrix.isIrreducible_mul_diagonal_of_pos hA_irr hp_pos
  have hM_nn : ∀ i j, 0 ≤ (t • (A * Matrix.diagonal p)) i j := fun i j ↦
    mul_nonneg ht.le (hB_irr.nonneg i j)
  refine (Matrix.isIrreducible_iff_forall_transGen hM_nn).mpr fun i j ↦ ?_
  exact ((Matrix.isIrreducible_iff_forall_transGen hB_irr.nonneg).mp hB_irr i j).lift id
    fun a b hab ↦ by simpa using mul_pos ht hab

/-- Almost sure extinction from all starting types holds for `coagOffspringPMF A p t` ($t \ge 0$)
if and only if $t \le T_c$. -/
theorem forall_multitypeExtinctionProb_coagOffspringPMF_eq_one_iff {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_irr : A.IsIrreducible) (hp_pos : ∀ i, 0 < p i) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i : Fin m, multitypeExtinctionProb (coagOffspringPMF A p t) i = 1) ↔
      t ≤ criticalGelationTime A p := by
  have hTc_pos := criticalGelationTime_pos hA_irr hp_pos
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · refine ⟨fun _ ↦ hTc_pos.le, fun _ i ↦ ?_⟩
    rw [← tsum_multitypeProgenyProb_eq_extinctionProb]
    have hprob0 : ∀ n : Fin m → ℕ,
        multitypeProgenyProb (coagOffspringPMF A p 0) i n =
          if n = Pi.single i 1 then 1 else 0 := by
      intro n
      rw [← coagProgenyProb_def, coagProgenyProb_eq_closedForm le_rfl hA_irr.nonneg
        (fun j ↦ (hp_pos j).le), coagProgenyClosedForm_zero_time]
    simp_rw [hprob0]
    simp
  · have hM_irr := isIrreducible_smul_mul_diagonal hA_irr hp_pos ht_pos
    rw [coagOffspringPMF_eq_poissonOffspringPMF_expected ht hA_irr.nonneg (fun j ↦ (hp_pos j).le),
      multitypeExtinctionProb_poissonOffspringPMF_eq_one_iff hM_irr,
      Matrix.perronRoot_smul_of_nonneg ht]
    have hρ_pos : 0 < Matrix.perronRoot (A * Matrix.diagonal p) :=
      Matrix.perronRoot_pos_of_isIrreducible
        (Matrix.isIrreducible_mul_diagonal_of_pos hA_irr hp_pos)
    rw [criticalGelationTime_def]
    refine ⟨fun h ↦ by rw [← one_div, le_div_iff₀ hρ_pos]; exact h, fun h ↦ ?_⟩
    calc
      t * Matrix.perronRoot (A * Matrix.diagonal p)
        ≤ (Matrix.perronRoot (A * Matrix.diagonal p))⁻¹ *
            Matrix.perronRoot (A * Matrix.diagonal p) :=
          mul_le_mul_of_nonneg_right h hρ_pos.le
      _ = 1 := inv_mul_cancel₀ hρ_pos.ne'

/-- In the supercritical regime $t > T_c$, the multitype Poisson branching process has strictly
sub-unit extinction probability from every starting type $i$. -/
theorem multitypeExtinctionProb_coagOffspringPMF_lt_one {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_irr : A.IsIrreducible) (hp_pos : ∀ i, 0 < p i)
    {t : ℝ} (ht : criticalGelationTime A p < t) (i : Fin m) :
    multitypeExtinctionProb (coagOffspringPMF A p t) i < 1 := by
  have ht_pos : 0 < t := (criticalGelationTime_pos hA_irr hp_pos).trans ht
  have hM_irr := isIrreducible_smul_mul_diagonal hA_irr hp_pos ht_pos
  have hρ_pos : 0 < Matrix.perronRoot (A * Matrix.diagonal p) :=
    Matrix.perronRoot_pos_of_isIrreducible (Matrix.isIrreducible_mul_diagonal_of_pos hA_irr hp_pos)
  have hsup : 1 < Matrix.perronRoot (t • (A * Matrix.diagonal p)) := by
    rw [Matrix.perronRoot_smul_of_nonneg ht_pos.le, criticalGelationTime_def] at *
    calc
      1 = (Matrix.perronRoot (A * Matrix.diagonal p))⁻¹ *
            Matrix.perronRoot (A * Matrix.diagonal p) := (inv_mul_cancel₀ hρ_pos.ne').symm
      _ < t * Matrix.perronRoot (A * Matrix.diagonal p) :=
          mul_lt_mul_of_pos_right ht hρ_pos
  rw [coagOffspringPMF_eq_poissonOffspringPMF_expected ht_pos.le hA_irr.nonneg
    (fun j ↦ (hp_pos j).le)]
  exact multitypeExtinctionProb_poissonOffspringPMF_lt_one hM_irr hsup i

/-- Mass conservation still holds at the critical gelation time $t = T_c$. -/
theorem totalMassVec_reducedSmoluchowskiSol_monodisperse_at_criticalGelationTime {m : ℕ}
    [Nonempty (Fin m)] {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp_pos : ∀ i, 0 < p i) (i : Fin m) :
    totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) (criticalGelationTime A p)) i =
      totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) 0) i := by
  have hTc_pos := criticalGelationTime_pos hA_irr hp_pos
  have hnn : ∀ j, 0 ≤ p j := fun j ↦ (hp_pos j).le
  have h0 : reducedSmoluchowskiSol A (monodisperseInit p) 0 = monodisperseInit p :=
    funext (reducedSmoluchowskiSol_zero_time A _)
  rw [totalMassVec_reducedSmoluchowskiSol_monodisperse hA_symm hA_irr.nonneg hnn hTc_pos.le i,
    ((forall_multitypeExtinctionProb_coagOffspringPMF_eq_one_iff hA_irr hp_pos hTc_pos.le).mpr
      le_rfl) i,
    mul_one, h0, totalMassVec_monodisperseInit]

/-- Strict mass loss occurs in every component $i$ for all supercritical times $t > T_c$. -/
theorem totalMassVec_reducedSmoluchowskiSol_monodisperse_lt_of_gt_criticalGelationTime {m : ℕ}
    [Nonempty (Fin m)] {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp_pos : ∀ i, 0 < p i)
    {t : ℝ} (ht : criticalGelationTime A p < t) (i : Fin m) :
    totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) t) i <
      totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) 0) i := by
  have ht_pos : 0 < t := (criticalGelationTime_pos hA_irr hp_pos).trans ht
  have hnn : ∀ j, 0 ≤ p j := fun j ↦ (hp_pos j).le
  have h0 : reducedSmoluchowskiSol A (monodisperseInit p) 0 = monodisperseInit p :=
    funext (reducedSmoluchowskiSol_zero_time A _)
  rw [totalMassVec_reducedSmoluchowskiSol_monodisperse hA_symm hA_irr.nonneg hnn ht_pos.le i,
    h0, totalMassVec_monodisperseInit]
  calc
    p i * multitypeExtinctionProb (coagOffspringPMF A p t) i
      < p i * 1 := mul_lt_mul_of_pos_left
          (multitypeExtinctionProb_coagOffspringPMF_lt_one hA_irr hp_pos ht i) (hp_pos i)
    _ = p i := mul_one _

/-- Gelation time of the reduced multicomponent Smoluchowski equation with monodisperse initial
data: `reducedSmoluchowskiSol A (monodisperseInit p)` undergoes gelation at
$T_c = \rho(A P)^{-1}$. -/
theorem isGelationTime_reducedSmoluchowskiSol_criticalGelationTime {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp_pos : ∀ i, 0 < p i) :
    IsGelationTime (reducedSmoluchowskiSol A (monodisperseInit p)) (criticalGelationTime A p) := by
  refine (isGelationTime_iff _ _).mpr ⟨criticalGelationTime_pos hA_irr hp_pos,
    fun t ht i ↦ summable_coord_mul_reducedSmoluchowskiSol_monodisperse
      hA_symm hA_irr.nonneg (fun j ↦ (hp_pos j).le) ht i, ?_, ?_⟩
  · intro t ht i
    have h0 : reducedSmoluchowskiSol A (monodisperseInit p) 0 = monodisperseInit p :=
      funext (reducedSmoluchowskiSol_zero_time A _)
    rw [h0]
    exact totalMassVec_reducedSmoluchowskiSol_monodisperse_preGelation
      hA_symm hA_irr.nonneg (fun j ↦ (hp_pos j).le) ht i
  · intro t ht
    obtain ⟨i⟩ := ‹Nonempty (Fin m)›
    exact ⟨i, totalMassVec_reducedSmoluchowskiSol_monodisperse_lt_of_gt_criticalGelationTime
      hA_symm hA_irr hp_pos ht i⟩

/-- Any nonnegative global solution of the full multicomponent Smoluchowski equation with
monodisperse initial data and summable first moments undergoes gelation at
$T_c = \rho(A P)^{-1}$. -/
theorem isGelationTime_of_isGlobalSmoluchowskiSolution_monodisperse {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ}
    (hA_symm : A.IsSymm) (hA_irr : A.IsIrreducible) (hp_pos : ∀ i, 0 < p i)
    (hw : IsGlobalSmoluchowskiSolution A (monodisperseInit p) w)
    (hw_nn : ∀ t ≥ 0, ∀ n, 0 ≤ w t n)
    (hw_mom : ∀ t ≥ 0, ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦ (n i : ℝ) * w t n)) :
    IsGelationTime w (criticalGelationTime A p) :=
  (isGelationTime_iff_reducedSmoluchowskiSol hA_symm hA_irr.nonneg hw hw_nn hw_mom
    (criticalGelationTime A p)).mpr
    (isGelationTime_reducedSmoluchowskiSol_criticalGelationTime hA_symm hA_irr hp_pos)

end GelationTimeCriticality

/-! ### 4. Intended-Domain Joint Non-Vacuity Check -/

section JointNonVacuity

private lemma support_monodisperseInit_finTwo {p : Fin 2 → ℝ}
    (hp0 : p 0 ≠ 0) (_hp1 : p 1 ≠ 0) :
    (Function.support (monodisperseInit p)).Finite ∧
      (Function.support (monodisperseInit p)).Nonempty := by
  refine ⟨(Finset.finite_toSet (Finset.univ.image fun i : Fin 2 ↦ Pi.single i (1 : ℕ))).subset
    fun n hn ↦ ?_, ⟨Pi.single 0 1, by simpa [Function.mem_support] using hp0⟩⟩
  rw [Function.mem_support] at hn
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra hnot
  push Not at hnot
  exact hn (monodisperseInit_of_ne fun i hi ↦ hnot i (Finset.mem_univ i) hi.symm)

/-- Joint non-vacuity check on a full-rank, symmetric, strictly positive two-component system
$A = \bigl(\begin{smallmatrix} 1 & 2 \\ 2 & 1 \end{smallmatrix}\bigr)$ with asymmetric positive
normalized monodisperse weights $p = (1/3, 2/3)$, simultaneously verifying all standing hypotheses
and main conclusions (full Smoluchowski solution on $[0, T_c)$, Burgers PDE solution, gelation at
$T_c \in (1/2, 3/4]$, explicit subcritical total-progeny representation, and strict post-gelation
mass drop). -/
theorem multicomponent_monodisperse_joint_nonvacuity :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, 1]]
    let p : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i j : Fin 2, 0 < A i j) ∧ A.det ≠ 0 ∧
      (∀ i : Fin 2, 0 < p i) ∧ p 0 ≠ p 1 ∧ ∑ i : Fin 2, p i = 1 ∧
      (∀ n : Fin 2 → ℕ, 0 ≤ monodisperseInit p n) ∧
      (∑' n : Fin 2 → ℕ, (clusterSize n : ℝ) * monodisperseInit p n = 1) ∧
      (Function.support (monodisperseInit p)).Finite ∧
      (Function.support (monodisperseInit p)).Nonempty ∧
      1 / 2 < criticalGelationTime A p ∧ criticalGelationTime A p ≤ 3 / 4 ∧
      (1 / 4 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) ∧
      criticalGelationTime A p < 1 ∧
      IsSmoluchowskiSolution A (monodisperseInit p)
        (reducedSmoluchowskiSol A (monodisperseInit p)) (criticalGelationTime A p) ∧
      SolvesCoagulationPDE A (fun _ ↦ p) (coagBranchingGF A p)
        (Set.Ioo 0 (criticalGelationTime A p) ×ˢ Set.pi Set.univ fun _ ↦ Set.Ici 0) ∧
      IsGelationTime (reducedSmoluchowskiSol A (monodisperseInit p))
        (criticalGelationTime A p) ∧
      reducedSmoluchowskiSol A (monodisperseInit p) (1 / 4) ![1, 1] =
        (1 / 3 : ℝ) * coagProgenyProb A p (1 / 4) 0 ![1, 1] ∧
      totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) (1 / 4)) 0 = p 0 ∧
      totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) 1) 0 < p 0 := by
  intro A p
  have hAs : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_pos : ∀ i j : Fin 2, 0 < A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_irr : A.IsIrreducible :=
    (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ (hA_pos i j).le).mpr fun i j ↦
      ⟨1, le_rfl, by simpa using hA_pos i j⟩
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hp_pos : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_ne : p 0 ≠ p 1 := by norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hcs_sum : (∑' n : Fin 2 → ℕ, (clusterSize n : ℝ) * monodisperseInit p n) = 1 := by
    let S : Finset (Fin 2 → ℕ) := Finset.univ.image fun i : Fin 2 ↦ Pi.single i (1 : ℕ)
    rw [tsum_eq_sum (s := S)]
    · rw [Finset.sum_image]
      · simpa using hp_sum
      · intro i _ j _ hij
        by_contra hne
        have hi := congr_fun hij i
        simp [Pi.single_eq_of_ne hne] at hi
    · intro n hn
      have hne : ∀ i : Fin 2, n ≠ Pi.single i (1 : ℕ) := fun i hi ↦
        hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
      rw [monodisperseInit_of_ne hne, mul_zero]
  obtain ⟨hsupp_fin, hsupp_ne⟩ := support_monodisperseInit_finTwo (hp_pos 0).ne' (hp_pos 1).ne'
  let B : Matrix (Fin 2) (Fin 2) ℝ := A * Matrix.diagonal p
  have hB_nn : ∀ i j : Fin 2, 0 ≤ B i j := fun i j ↦ by
    simp only [B, Matrix.mul_diagonal]
    exact mul_nonneg (hA_pos i j).le (hp_pos j).le
  have hB_row_ge : ∀ i : Fin 2, (4 / 3 : ℝ) ≤ ∑ j : Fin 2, B i j := fun i ↦ by
    fin_cases i <;> simp only [B, Matrix.mul_diagonal, Fin.sum_univ_two, A, p, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hB_row_lt : ∀ i : Fin 2, ∑ j : Fin 2, (B ^ 1) i j < 2 := fun i ↦ by
    fin_cases i <;> simp only [pow_one, B, Matrix.mul_diagonal, Fin.sum_univ_two, A, p,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hρ_ge : (4 / 3 : ℝ) ≤ Matrix.perronRoot B :=
    Matrix.le_perronRoot_of_le_rowSum hB_nn (by norm_num) hB_row_ge
  have hρ_lt : Matrix.perronRoot B < 2 := by
    simpa using Matrix.perronRoot_lt_of_pow_rowSum_lt hB_nn zero_lt_one hB_row_lt
  have hρ_pos : 0 < Matrix.perronRoot B := lt_of_lt_of_le (by norm_num) hρ_ge
  have hTc_gt : 1 / 2 < criticalGelationTime A p := by
    rw [criticalGelationTime_def]
    exact (lt_inv_comm₀ (by norm_num) hρ_pos).mpr (by simpa [one_div] using hρ_lt)
  have hTc_le : criticalGelationTime A p ≤ 3 / 4 := by
    rw [criticalGelationTime_def]
    exact (inv_le_comm₀ hρ_pos (by norm_num)).mpr (by norm_num at hρ_ge ⊢; exact hρ_ge)
  have ht_sub : (1 / 4 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) :=
    ⟨by norm_num, by linarith⟩
  have ht_sup : criticalGelationTime A p < 1 := by linarith
  have hhp_nn : ∀ i : Fin 2, 0 ≤ p i := fun i ↦ (hp_pos i).le
  have hsmol := isSmoluchowskiSolution_reducedSmoluchowskiSol_monodisperse
    hAs hA_irr.nonneg hhp_nn
  have hpde := solvesCoagulationPDE_coagBranchingGF hA_irr.nonneg hhp_nn
  have hgel := isGelationTime_reducedSmoluchowskiSol_criticalGelationTime hAs hA_irr hp_pos
  have hbranch := reducedSmoluchowskiSol_eq_coagProgenyProb_of_isIrreducible
    hAs hA_irr hhp_nn (Set.Ioo_subset_Ico_self ht_sub) (n := ![1, 1]) (i := 0) (by decide)
  have hbranch' : reducedSmoluchowskiSol A (monodisperseInit p) (1 / 4) ![1, 1] =
      (1 / 3 : ℝ) * coagProgenyProb A p (1 / 4) 0 ![1, 1] := by
    simpa [p] using hbranch
  have hmass_pre :
      totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) (1 / 4)) 0 = p 0 := by
    rw [totalMassVec_reducedSmoluchowskiSol_monodisperse_preGelation
      hAs hA_irr.nonneg hhp_nn (Set.Ioo_subset_Ico_self ht_sub) 0,
      totalMassVec_monodisperseInit]
  have hmass_post :
      totalMassVec (reducedSmoluchowskiSol A (monodisperseInit p) 1) 0 < p 0 := by
    have hlt := totalMassVec_reducedSmoluchowskiSol_monodisperse_lt_of_gt_criticalGelationTime
      hAs hA_irr hp_pos ht_sup 0
    have h0 : reducedSmoluchowskiSol A (monodisperseInit p) 0 = monodisperseInit p :=
      funext (reducedSmoluchowskiSol_zero_time A _)
    rwa [h0, totalMassVec_monodisperseInit] at hlt
  exact ⟨hAs, hA_irr, hA_pos, hdet, hp_pos, hp_ne, hp_sum,
    monodisperseInit_nonneg hhp_nn, hcs_sum, hsupp_fin, hsupp_ne,
    hTc_gt, hTc_le, ht_sub, ht_sup, hsmol, hpde, hgel, hbranch', hmass_pre, hmass_post⟩

end JointNonVacuity

end Papers.arxiv_2401_12844
