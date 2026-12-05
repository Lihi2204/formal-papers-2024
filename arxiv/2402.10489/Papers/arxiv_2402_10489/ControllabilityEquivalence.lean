module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut Munteanu, "A simple pole-shifting
   gain matrix $K$ which avoids solving Lyapunov equations", arXiv:2402.10489,
   https://arxiv.org/abs/2402.10489. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2402_10489.ComplexLyapunov
public import Papers.arxiv_2402_10489.ComplexODE

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Controlled Complex Systems, Finite-Time Controllability, and Kalman Rank Equivalence

This module formalizes finite-time controllability for continuous-time complex linear control
systems $\dot{x}(t) = A x(t) + B u(t)$ and establishes its equivalence with the Kalman rank
condition and positive definiteness of the finite-horizon continuous controllability Gramian:

1. **Controlled trajectories and finite-time controllability**: `IsControlledTrajectory`,
   equivalence with `linearVariationOfConstantsC`, and `IsControllableInTime` (with controls in
   $L^2(0, T; \mathbb{C}^m)$).
2. **Finite-horizon complex controllability Gramian**: `continuousGramianC`, Hermitian symmetry,
   quadratic-form integral identity, and positive semidefiniteness.
3. **Kalman controllability equivalence**: conjugate-transpose Kalman duality over $\mathbb{C}$,
   positive-definiteness equivalence `posDef_continuousGramianC_iff`, and full equivalences
   `isControllableInTime_iff_isControllable` and
   `isControllableInTime_iff_controllabilityRank_eq_card`.

## Main declarations

- `Papers.arxiv_2402_10489.IsControlledTrajectory`,
  `Papers.arxiv_2402_10489.isControlledTrajectory_def`,
  `Papers.arxiv_2402_10489.isControlledTrajectory_of_hasDerivAt`,
  `Papers.arxiv_2402_10489.isControlledTrajectory_iff_linearVariationOfConstantsC`.
- `Papers.arxiv_2402_10489.IsControllableInTime`,
  `Papers.arxiv_2402_10489.isControllableInTime_def`.
- `Papers.arxiv_2402_10489.continuousGramianC`,
  `Papers.arxiv_2402_10489.continuousGramianC_def`,
  `Papers.arxiv_2402_10489.continuous_exp_smul_mul_exp_smul_conjTranspose`,
  `Papers.arxiv_2402_10489.isHermitian_continuousGramianC`,
  `Papers.arxiv_2402_10489.quadForm_exp_mul_conjTranspose`,
  `Papers.arxiv_2402_10489.re_dotProduct_continuousGramianC_mulVec`,
  `Papers.arxiv_2402_10489.posSemidef_continuousGramianC`.
- `Papers.arxiv_2402_10489.isControllable_iff_isObservable_conjTranspose_complex`,
  `Papers.arxiv_2402_10489.exp_mulVec_eq_zero_of_unobservableC`,
  `Papers.arxiv_2402_10489.posDef_continuousGramianC_iff`,
  `Papers.arxiv_2402_10489.isControllableInTime_iff_isControllable`,
  `Papers.arxiv_2402_10489.isControllableInTime_iff_controllabilityRank_eq_card`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (equation `\eqref{e1}`,
lines 157–161) and Section 2 (Definition on lines 169–171, and Kalman rank condition equivalence
on lines 173–174).

## Formalization Notes

In `main.tex` line 170, the Definition writes $u \in L^2(0, T; \mathbb{C}^N)$ instead of
$L^2(0, T; \mathbb{C}^M)$ for $B \in \mathbb{C}^{N \times M}$; `IsControllableInTime` uses the
consistent input space $m \to \mathbb{C}$.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_10489

section PrivateHelpers

private noncomputable def mulVecRealCLMC {p q : Type*} [Fintype q] (M : Matrix p q ℂ) :
    (q → ℂ) →L[ℝ] (p → ℂ) :=
  (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap

private noncomputable def evalMulVecCLMC {n : Type*} [Fintype n] (v : n → ℂ) :
    Matrix n n ℂ →L[ℝ] (n → ℂ) :=
  let L : Matrix n n ℂ →ₗ[ℝ] (n → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec]
        rfl }
  L.toContinuousLinearMap

private noncomputable def conjTransposeCLM {n : Type*} [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  let L : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := fun M N ↦ Matrix.conjTranspose_add M N
      map_smul' := fun r M ↦ by ext i j; simp [Matrix.conjTranspose_apply] }
  L.toContinuousLinearMap

private noncomputable def quadFormCLMC {n : Type*} [Fintype n] (v : n → ℂ) :
    Matrix n n ℂ →L[ℝ] ℂ :=
  let L : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec,
          dotProduct_smul]
        rfl }
  L.toContinuousLinearMap

private lemma exp_smul_add_mulC {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (s t : ℝ) :
    NormedSpace.exp (((s + t : ℝ) : ℂ) • A) =
      NormedSpace.exp ((s : ℂ) • A) * NormedSpace.exp ((t : ℂ) • A) := by
  rw [Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute ((s : ℂ) • A) ((t : ℂ) • A)
    (((Commute.refl A).smul_left (s : ℂ)).smul_right (t : ℂ))

private lemma intervalIntegrable_continuousOn_mulVecC {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℂ} {f : ℝ → n → ℂ} {a b : ℝ} (hM : ContinuousOn M (Set.uIcc a b))
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ M s *ᵥ f s) volume a b := by
  classical
  have heq : (fun s ↦ M s *ᵥ f s) =
      ∑ i : n, ∑ j : n, fun s ↦ M s i j • Pi.single i (f s j) := by
    ext s i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun s ↦ M s i j) (Set.uIcc a b) :=
    ((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℂ ↦ N i))
      |>.comp_continuousOn hM
  let L : (n → ℂ) →L[ℝ] (n → ℂ) :=
    ((LinearMap.single ℂ (fun _ : n ↦ ℂ) i).restrictScalars ℝ).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℂ) j).restrictScalars ℝ)
  have hfij : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : n ↦ ℂ) i (f s j)) volume a b :=
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
  exact hfij.continuousOn_smul hMij

end PrivateHelpers

section ControllabilityInTime

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Carathéodory solution predicate on `[0, T]` for the complex controlled linear system
`x'(t) = A *ᵥ x(t) + B *ᵥ u(t)`. -/
def IsControlledTrajectory (A : Matrix n n ℂ) (B : Matrix n m ℂ) (u : ℝ → m → ℂ)
    (x : ℝ → n → ℂ) (T : ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, x t = x 0 + ∫ s in (0 : ℝ)..t, (A *ᵥ x s + B *ᵥ u s)

omit [DecidableEq n] in
/-- Defining formula for `IsControlledTrajectory`. -/
theorem isControlledTrajectory_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (u : ℝ → m → ℂ)
    (x : ℝ → n → ℂ) (T : ℝ) :
    IsControlledTrajectory A B u x T ↔
      ContinuousOn x (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, x t = x 0 + ∫ s in (0 : ℝ)..t, (A *ᵥ x s + B *ᵥ u s) := by
  rfl

omit [DecidableEq n] in
/-- Classical differential solutions on `(0, T)` that are continuous on `[0, T]` satisfy
`IsControlledTrajectory`. -/
theorem isControlledTrajectory_of_hasDerivAt {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {u : ℝ → m → ℂ} {x : ℝ → n → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hx : ContinuousOn x (Set.Icc 0 T)) (hu : IntervalIntegrable u volume 0 T)
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) :
    IsControlledTrajectory A B u x T := by
  refine ⟨hx, fun t ht ↦ ?_⟩
  have hBu : IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 t := by
    have hu_t : IntervalIntegrable u volume 0 t :=
      hu.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hT]))
    exact ⟨(mulVecRealCLMC B).integrable_comp hu_t.1, (mulVecRealCLMC B).integrable_comp hu_t.2⟩
  have hAx : IntervalIntegrable (fun s ↦ A *ᵥ x s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact (mulVecRealCLMC A).continuous.comp_continuousOn (hx.mono (Set.Icc_subset_Icc_right ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx.mono (Set.Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩) (hAx.add hBu)
  rw [hftc, add_sub_cancel]

/-- For `T ≥ 0` and interval-integrable control `u`, `IsControlledTrajectory A B u x T` holds if
and only if `x` agrees with the variation-of-constants formula on `[0, T]`. -/
theorem isControlledTrajectory_iff_linearVariationOfConstantsC {A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {u : ℝ → m → ℂ} {x : ℝ → n → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) :
    IsControlledTrajectory A B u x T ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        x t = linearVariationOfConstantsC A (fun s ↦ B *ᵥ u s) 0 (x 0) t := by
  have hBu : IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 T :=
    ⟨(mulVecRealCLMC B).integrable_comp hu.1, (mulVecRealCLMC B).integrable_comp hu.2⟩
  constructor
  · rintro ⟨hx, hint⟩
    exact eq_linearVariationOfConstantsC_of_integralEq hT hx hBu hint
  · intro hvoc
    have hcont : ContinuousOn x (Set.Icc 0 T) :=
      (continuousOn_linearVariationOfConstantsC A (x 0) hT hBu).congr (fun t ht ↦ hvoc t ht)
    refine ⟨hcont, fun t ht ↦ ?_⟩
    rw [hvoc t ht, integralEq_linearVariationOfConstantsC A (x 0) hT hBu t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc (0 : ℝ) T := by
      rw [Set.uIcc_of_le ht.1] at hs
      exact ⟨hs.1, hs.2.trans ht.2⟩
    rw [hvoc s hs_mem]

/-- Exact controllability in time `T > 0` for the complex linear system `(A, B)`: every pair of
states `x₀, x₁ : n → ℂ` can be joined on `[0, T]` by a controlled trajectory driven by an
`L²(0, T; ℂ^m)` input. -/
def IsControllableInTime (A : Matrix n n ℂ) (B : Matrix n m ℂ) (T : ℝ) : Prop :=
  0 < T ∧
    ∀ x₀ x₁ : n → ℂ, ∃ u : ℝ → m → ℂ,
      MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
        ∃ x : ℝ → n → ℂ, IsControlledTrajectory A B u x T ∧ x 0 = x₀ ∧ x T = x₁

omit [DecidableEq n] in
/-- Defining expansion of `IsControllableInTime`. -/
theorem isControllableInTime_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (T : ℝ) :
    IsControllableInTime A B T ↔
      0 < T ∧
        ∀ x₀ x₁ : n → ℂ, ∃ u : ℝ → m → ℂ,
          MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
            ∃ x : ℝ → n → ℂ, IsControlledTrajectory A B u x T ∧ x 0 = x₀ ∧ x T = x₁ := by
  rfl

private lemma memLp_restrict_Ioo_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T))) :
    IntervalIntegrable f volume 0 T := by
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) T) < ⊤) :=
    ⟨by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hint_ioo : IntegrableOn f (Set.Ioo (0 : ℝ) T) volume := hf.integrable one_le_two
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hint_ioo

section ContinuousGramian

/-- Finite-horizon complex continuous controllability Gramian on `[0, t]`:
`∫ s in 0..t, exp (s A) * (B * Bᴴ) * exp (s Aᴴ)`. -/
noncomputable def continuousGramianC (A : Matrix n n ℂ) (B : Matrix n m ℂ) (t : ℝ) :
    Matrix n n ℂ :=
  ∫ s in (0 : ℝ)..t,
    NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((s : ℂ) • Aᴴ)

/-- Defining integral formula for `continuousGramianC`. -/
theorem continuousGramianC_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (t : ℝ) :
    continuousGramianC A B t =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((s : ℂ) • Aᴴ) := by rfl

/-- Continuity of `s ↦ exp ((s : ℂ) • A) * Q * exp ((s : ℂ) • Aᴴ)`. -/
theorem continuous_exp_smul_mul_exp_smul_conjTranspose (A Q : Matrix n n ℂ) :
    Continuous fun s : ℝ ↦
      NormedSpace.exp ((s : ℂ) • A) * Q * NormedSpace.exp ((s : ℂ) • Aᴴ) :=
  ((continuous_exp_smulC A).mul continuous_const).mul (continuous_exp_smulC Aᴴ)

/-- `continuousGramianC A B t` is Hermitian for every `t : ℝ`. -/
theorem isHermitian_continuousGramianC (A : Matrix n n ℂ) (B : Matrix n m ℂ) (t : ℝ) :
    (continuousGramianC A B t).IsHermitian := by
  change (continuousGramianC A B t)ᴴ = continuousGramianC A B t
  rw [continuousGramianC_def]
  have hint :=
    (continuous_exp_smul_mul_exp_smul_conjTranspose A (B * Bᴴ)).intervalIntegrable (μ := volume) 0 t
  have h := (conjTransposeCLM (n := n)).intervalIntegral_comp_comm hint
  change conjTransposeCLM (∫ s in (0 : ℝ)..t, _) = _
  rw [← h]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change (NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((s : ℂ) • Aᴴ))ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose,
    ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, Complex.star_def,
    Complex.conj_ofReal]

/-- Quadratic-form factorization for the Gramian integrand `exp (s A) * B * Bᴴ * exp (s Aᴴ)`. -/
theorem quadForm_exp_mul_conjTranspose (A : Matrix n n ℂ) (B : Matrix n m ℂ) (s : ℝ)
    (v : n → ℂ) :
    star v ⬝ᵥ ((NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) *
        NormedSpace.exp ((s : ℂ) • Aᴴ)) *ᵥ v) =
      star (Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v)) ⬝ᵥ
        (Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v)) := by
  have hexpH : (NormedSpace.exp ((s : ℂ) • A))ᴴ = NormedSpace.exp ((s : ℂ) • Aᴴ) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
  calc star v ⬝ᵥ ((NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) *
          NormedSpace.exp ((s : ℂ) • Aᴴ)) *ᵥ v)
      = star v ⬝ᵥ (NormedSpace.exp ((s : ℂ) • A) *ᵥ
          ((B * Bᴴ) *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (star v ᵥ* NormedSpace.exp ((s : ℂ) • A)) ⬝ᵥ
          ((B * Bᴴ) *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v)) :=
          Matrix.dotProduct_mulVec _ _ _
    _ = star (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v) ⬝ᵥ
          (B *ᵥ (Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v))) := by
          have h1 : star v ᵥ* NormedSpace.exp ((s : ℂ) • A) =
              star (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v) := by
            rw [Matrix.star_mulVec, ← hexpH, Matrix.conjTranspose_conjTranspose]
          rw [h1, ← Matrix.mulVec_mulVec]
    _ = star (Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v)) ⬝ᵥ
          (Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v)) := by
          have h2 : star (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v) ᵥ* B =
              star (Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v)) := by
            rw [Matrix.star_mulVec (M := Bᴴ), Matrix.conjTranspose_conjTranspose]
          rw [Matrix.dotProduct_mulVec, h2]

/-- Quadratic-form integral identity for `continuousGramianC`. -/
theorem re_dotProduct_continuousGramianC_mulVec (A : Matrix n n ℂ) (B : Matrix n m ℂ) (t : ℝ)
    (v : n → ℂ) :
    (star v ⬝ᵥ (continuousGramianC A B t *ᵥ v)).re =
      ∫ s in (0 : ℝ)..t, euclideanNormSq (Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v)) := by
  rw [continuousGramianC_def]
  have hint :=
    (continuous_exp_smul_mul_exp_smul_conjTranspose A (B * Bᴴ)).intervalIntegrable (μ := volume) 0 t
  have hq := (quadFormCLMC v).intervalIntegral_comp_comm hint
  change (quadFormCLMC v (∫ s in (0 : ℝ)..t, _)).re = _
  rw [← hq]
  have hint_q : IntervalIntegrable
      (fun s : ℝ ↦ quadFormCLMC v
        (NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((s : ℂ) • Aᴴ)))
      volume 0 t :=
    ((quadFormCLMC v).continuous.comp
      (continuous_exp_smul_mul_exp_smul_conjTranspose A (B * Bᴴ))).intervalIntegrable
      (μ := volume) 0 t
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint_q
  change Complex.reCLM (∫ s in (0 : ℝ)..t, _) = _
  rw [← hre]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change (star v ⬝ᵥ ((NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) *
      NormedSpace.exp ((s : ℂ) • Aᴴ)) *ᵥ v)).re = _
  rw [quadForm_exp_mul_conjTranspose, euclideanNormSq_eq_re_dotProduct]

/-- For `0 ≤ t`, `continuousGramianC A B t` is positive semidefinite. -/
theorem posSemidef_continuousGramianC (A : Matrix n n ℂ) (B : Matrix n m ℂ) {t : ℝ}
    (ht : 0 ≤ t) :
    (continuousGramianC A B t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_continuousGramianC A B t)
    fun v ↦ ?_
  have him : (star v ⬝ᵥ (continuousGramianC A B t *ᵥ v)).im = 0 :=
    (isHermitian_continuousGramianC A B t).im_star_dotProduct_mulVec_self v
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  rw [re_dotProduct_continuousGramianC_mulVec]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ euclideanNormSq_nonneg _

/-- Conjugate-transpose Kalman controllability-observability duality over `ℂ`. -/
theorem isControllable_iff_isObservable_conjTranspose_complex {A : Matrix n n ℂ}
    {B : Matrix n m ℂ} :
    A.IsControllable B ↔ Aᴴ.IsObservable Bᴴ := by
  rw [Matrix.isControllable_iff_isObservable_transpose_field,
    ← Matrix.isObservable_map_iff (starRingEnd ℂ) Aᵀ Bᵀ]
  rfl

omit [Fintype m] in
private lemma forall_pow_mulVec_eq_zero_of_exp_zero_on_IooC {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {v : n → ℂ} {t : ℝ} (ht : 0 < t)
    (hzero : ∀ s ∈ Set.Icc (0 : ℝ) t, Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v) = 0) :
    ∀ k : ℕ, (Bᴴ * Aᴴ ^ k) *ᵥ (NormedSpace.exp (((t / 2 : ℝ) : ℂ) • Aᴴ) *ᵥ v) = 0 := by
  have hIoo : ∀ k : ℕ, ∀ s ∈ Set.Ioo (0 : ℝ) t,
      (Bᴴ * Aᴴ ^ k) *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v) = 0 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simpa [pow_zero, Matrix.mul_one] using hzero s ⟨hs.1.le, hs.2.le⟩
    | succ k ih =>
      intro s hs
      ext j
      let g : ℝ → ℂ := fun r ↦ ((Bᴴ * Aᴴ ^ k) *ᵥ (NormedSpace.exp ((r : ℂ) • Aᴴ) *ᵥ v)) j
      let L : (n → ℂ) →L[ℝ] ℂ :=
        ((ContinuousLinearMap.proj (R := ℂ) j).restrictScalars ℝ).comp
          (mulVecRealCLMC (Bᴴ * Aᴴ ^ k))
      have hderiv :
          HasDerivAt g (((Bᴴ * Aᴴ ^ (k + 1)) *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v)) j) s := by
        have hd := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_mulVecC Aᴴ v s)
        refine hd.congr_deriv ?_
        change ((Bᴴ * Aᴴ ^ k) *ᵥ ((Aᴴ * NormedSpace.exp ((s : ℂ) • Aᴴ)) *ᵥ v)) j = _
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, ← pow_succ,
          ← Matrix.mulVec_mulVec]
      have hev : g =ᶠ[𝓝 s] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact congrFun (ih r hr) j
      have hzero_deriv : HasDerivAt g 0 s :=
        (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev
      exact hderiv.unique hzero_deriv
  intro k
  exact hIoo k (t / 2) ⟨by linarith, by linarith⟩

omit [Fintype m] in
/-- Exponential vanishing along `Bᴴ *ᵥ (exp ((s : ℂ) • Aᴴ) *ᵥ v)` for unobservable initial
vectors `v`. -/
theorem exp_mulVec_eq_zero_of_unobservableC {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {v : n → ℂ} (hv : ∀ k : ℕ, (Bᴴ * Aᴴ ^ k) *ᵥ v = 0) (s : ℝ) :
    Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v) = 0 := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) :=
    { __ := (inferInstance : Algebra ℚ (Matrix n n ℂ))
      norm_smul_le q M := by
        rw [← Rat.cast_smul_eq_qsmul ℝ q M, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul]
        simp [← Real.norm_eq_abs, Rat.norm_cast_real] }
  let Lclm : Matrix n n ℂ →L[ℝ] (m → ℂ) :=
    (mulVecRealCLMC Bᴴ).comp (evalMulVecCLMC v)
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((s • Aᴴ) ^ k))
      (NormedSpace.exp (s • Aᴴ)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (s • Aᴴ)
  have hsumL := hsum.map Lclm.toAddMonoidHom Lclm.continuous
  have hzero : (Lclm.toAddMonoidHom ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((s • Aᴴ) ^ k)) = 0 := by
    funext k
    change Bᴴ *ᵥ (((k.factorial⁻¹ : ℚ) • ((s • Aᴴ) ^ k)) *ᵥ v) = 0
    rw [smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hv k, smul_zero, smul_zero]
  rw [hzero] at hsumL
  have hres := hsumL.unique hasSum_zero
  change Bᴴ *ᵥ (NormedSpace.exp (s • Aᴴ) *ᵥ v) = 0 at hres
  rwa [Complex.coe_smul]

private lemma exp_conjTranspose_mulVec_eq_zero_of_gramian_mulVec_eq_zero {A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {T : ℝ} (hT : 0 < T) {v : n → ℂ} (hv : continuousGramianC A B T *ᵥ v = 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v) = 0 := by
  have hq : (star v ⬝ᵥ (continuousGramianC A B T *ᵥ v)).re = 0 := by
    rw [hv, dotProduct_zero, Complex.zero_re]
  rw [re_dotProduct_continuousGramianC_mulVec] at hq
  let φ : ℝ → ℝ := fun s ↦ euclideanNormSq (Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v))
  have hφ_cont : Continuous φ := by
    have hBexp : Continuous fun s : ℝ ↦ Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v) :=
      (mulVecRealCLMC Bᴴ).continuous.comp
        ((evalMulVecCLMC v).continuous.comp (continuous_exp_smulC Aᴴ))
    have hφ_eq : φ =
        fun s : ℝ ↦ ∑ i : m, ‖(Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v)) i‖ ^ 2 := by
      ext s
      exact euclideanNormSq_def _
    rw [hφ_eq]
    fun_prop
  have hφ_zero : ∀ s ∈ Set.Icc (0 : ℝ) T, φ s = 0 := by
    intro s hs
    by_contra hne
    have hlt_int : (∫ r in (0 : ℝ)..T, (0 : ℝ)) < ∫ r in (0 : ℝ)..T, φ r :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
        continuousOn_const hφ_cont.continuousOn (fun r _ ↦ euclideanNormSq_nonneg _)
        ⟨s, hs, lt_of_le_of_ne (euclideanNormSq_nonneg _) (Ne.symm hne)⟩
    have hzero_int : (∫ r in (0 : ℝ)..T, (0 : ℝ)) = 0 := by simp
    have hpos : 0 < ∫ r in (0 : ℝ)..T, φ r := by linarith
    change 0 < ∫ r in (0 : ℝ)..T,
      euclideanNormSq (Bᴴ *ᵥ (NormedSpace.exp ((r : ℂ) • Aᴴ) *ᵥ v)) at hpos
    linarith
  exact fun s hs ↦ (euclideanNormSq_eq_zero_iff _).mp (hφ_zero s hs)

/-- Complex Kalman controllability equivalence for `continuousGramianC`: for `0 < T`,
`(continuousGramianC A B T).PosDef` if and only if `A.IsControllable B`. -/
theorem posDef_continuousGramianC_iff (A : Matrix n n ℂ) (B : Matrix n m ℂ) {T : ℝ} (hT : 0 < T) :
    (continuousGramianC A B T).PosDef ↔ A.IsControllable B := by
  rw [isControllable_iff_isObservable_conjTranspose_complex,
    Matrix.isObservable_iff_forall_eq_zero]
  constructor
  · intro hpd v hv
    have hq : (star v ⬝ᵥ (continuousGramianC A B T *ᵥ v)).re = 0 := by
      rw [re_dotProduct_continuousGramianC_mulVec]
      have hfun : (fun s : ℝ ↦
          euclideanNormSq (Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • Aᴴ) *ᵥ v))) = fun _ ↦ 0 := by
        funext s
        rw [exp_mulVec_eq_zero_of_unobservableC hv s, euclideanNormSq_zero]
      rw [hfun]
      simp
    have hq0 : star v ⬝ᵥ (continuousGramianC A B T *ᵥ v) = 0 := by
      have him : (star v ⬝ᵥ (continuousGramianC A B T *ᵥ v)).im = 0 :=
        (isHermitian_continuousGramianC A B T).im_star_dotProduct_mulVec_self v
      exact Complex.ext hq him
    exact hpd.mulVec_injective
      (((hpd.posSemidef.dotProduct_mulVec_zero_iff (x := v)).mp hq0).trans
        (Matrix.mulVec_zero _).symm)
  · intro hobs
    refine (posSemidef_continuousGramianC A B hT.le).posDef_iff_mulVec_injective.mpr ?_
    intro v₁ v₂ hv₁₂
    rw [← sub_eq_zero]
    set v : n → ℂ := v₁ - v₂
    have hv : continuousGramianC A B T *ᵥ v = 0 := by
      dsimp [v]
      rw [Matrix.mulVec_sub, hv₁₂, sub_self]
    have hB_zero := exp_conjTranspose_mulVec_eq_zero_of_gramian_mulVec_eq_zero hT hv
    have hpow := forall_pow_mulVec_eq_zero_of_exp_zero_on_IooC hT hB_zero
    have hexp_v : NormedSpace.exp (((T / 2 : ℝ) : ℂ) • Aᴴ) *ᵥ v = 0 := hobs _ hpow
    have hinv :
        NormedSpace.exp (((-(T / 2) : ℝ) : ℂ) • Aᴴ) *
          NormedSpace.exp (((T / 2 : ℝ) : ℂ) • Aᴴ) = 1 := by
      rw [← exp_smul_add_mulC, neg_add_cancel, Complex.ofReal_zero, zero_smul,
        NormedSpace.exp_zero]
    calc v = (1 : Matrix n n ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (NormedSpace.exp (((-(T / 2) : ℝ) : ℂ) • Aᴴ) *
            NormedSpace.exp (((T / 2 : ℝ) : ℂ) • Aᴴ)) *ᵥ v := by rw [hinv]
      _ = NormedSpace.exp (((-(T / 2) : ℝ) : ℂ) • Aᴴ) *ᵥ
            (NormedSpace.exp (((T / 2 : ℝ) : ℂ) • Aᴴ) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hexp_v, Matrix.mulVec_zero]

/-- Equivalence between finite-time controllability and Kalman controllability for `T > 0`. -/
theorem isControllableInTime_iff_isControllable (A : Matrix n n ℂ) (B : Matrix n m ℂ) {T : ℝ}
    (hT : 0 < T) :
    IsControllableInTime A B T ↔ A.IsControllable B := by
  constructor
  · rintro ⟨_, hreach⟩
    rw [← posDef_continuousGramianC_iff A B hT]
    refine (posSemidef_continuousGramianC A B hT.le).posDef_iff_mulVec_injective.mpr ?_
    intro v₁ v₂ hv₁₂
    rw [← sub_eq_zero]
    set v : n → ℂ := v₁ - v₂
    have hv : continuousGramianC A B T *ᵥ v = 0 := by
      dsimp [v]
      rw [Matrix.mulVec_sub, hv₁₂, sub_self]
    have hB_zero := exp_conjTranspose_mulVec_eq_zero_of_gramian_mulVec_eq_zero hT hv
    obtain ⟨u, hu_lp, x, hx_traj, hx0, hxT⟩ := hreach 0 v
    have hu_int : IntervalIntegrable u volume 0 T :=
      memLp_restrict_Ioo_intervalIntegrable hT.le hu_lp
    have hx_voc := (isControlledTrajectory_iff_linearVariationOfConstantsC hT.le hu_int).mp hx_traj
      T ⟨hT.le, le_rfl⟩
    rw [hx0, hxT, linearVariationOfConstantsC_def, Matrix.mulVec_zero, zero_add] at hx_voc
    have hdot_zero : star v ⬝ᵥ v = 0 := by
      have hBu_int : IntervalIntegrable
          (fun s ↦ NormedSpace.exp (((T - s : ℝ) : ℂ) • A) *ᵥ (B *ᵥ u s)) volume 0 T := by
        refine intervalIntegrable_continuousOn_mulVecC ?_
          ⟨(mulVecRealCLMC B).integrable_comp hu_int.1,
            (mulVecRealCLMC B).integrable_comp hu_int.2⟩
        exact ((continuous_exp_smulC A).comp (continuous_const.sub continuous_id)).continuousOn
      let dv : (n → ℂ) →L[ℝ] ℂ :=
        { toFun := fun y ↦ star v ⬝ᵥ y
          map_add' := fun y₁ y₂ ↦ dotProduct_add (star v) y₁ y₂
          map_smul' := fun r y ↦ by
            rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), dotProduct_smul]
            rfl
          cont := continuous_const.dotProduct continuous_id }
      have hcomm := dv.intervalIntegral_comp_comm hBu_int
      have hfun_zero : (fun s : ℝ ↦
          dv (NormedSpace.exp (((T - s : ℝ) : ℂ) • A) *ᵥ (B *ᵥ u s))) = fun s ↦
          star (Bᴴ *ᵥ (NormedSpace.exp (((T - s : ℝ) : ℂ) • Aᴴ) *ᵥ v)) ⬝ᵥ u s := by
        funext s
        change star v ⬝ᵥ (NormedSpace.exp (((T - s : ℝ) : ℂ) • A) *ᵥ (B *ᵥ u s)) = _
        have hexpH : (NormedSpace.exp (((T - s : ℝ) : ℂ) • A))ᴴ =
            NormedSpace.exp (((T - s : ℝ) : ℂ) • Aᴴ) := by
          rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal]
        rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
        congr 1
        have h1 : star v ᵥ* NormedSpace.exp (((T - s : ℝ) : ℂ) • A) =
            star (NormedSpace.exp (((T - s : ℝ) : ℂ) • Aᴴ) *ᵥ v) := by
          rw [Matrix.star_mulVec, ← hexpH, Matrix.conjTranspose_conjTranspose]
        rw [h1, Matrix.star_mulVec (M := Bᴴ), Matrix.conjTranspose_conjTranspose]
      calc star v ⬝ᵥ v
          = dv (∫ s in (0 : ℝ)..T,
              NormedSpace.exp (((T - s : ℝ) : ℂ) • A) *ᵥ (B *ᵥ u s)) := by
            rw [← hx_voc]; rfl
        _ = ∫ s in (0 : ℝ)..T,
              dv (NormedSpace.exp (((T - s : ℝ) : ℂ) • A) *ᵥ (B *ᵥ u s)) := hcomm.symm
        _ = ∫ s in (0 : ℝ)..T,
              star (Bᴴ *ᵥ (NormedSpace.exp (((T - s : ℝ) : ℂ) • Aᴴ) *ᵥ v)) ⬝ᵥ u s := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            exact congrFun hfun_zero s
        _ = ∫ _s in (0 : ℝ)..T, (0 : ℂ) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [Set.uIcc_of_le hT.le] at hs
            have hTs : T - s ∈ Set.Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
            rw [hB_zero (T - s) hTs, star_zero, zero_dotProduct]
        _ = 0 := intervalIntegral.integral_zero
    exact dotProduct_star_self_eq_zero.mp hdot_zero
  · intro hctrl
    refine ⟨hT, fun x₀ x₁ ↦ ?_⟩
    have hpd : (continuousGramianC A B T).PosDef :=
      (posDef_continuousGramianC_iff A B hT).mpr hctrl
    let G : Matrix n n ℂ := continuousGramianC A B T
    let w : n → ℂ := G⁻¹ *ᵥ (x₁ - NormedSpace.exp ((T : ℂ) • A) *ᵥ x₀)
    let u : ℝ → m → ℂ := fun s ↦ Bᴴ *ᵥ (NormedSpace.exp (((T - s : ℝ) : ℂ) • Aᴴ) *ᵥ w)
    have hu_cont : Continuous u :=
      (mulVecRealCLMC Bᴴ).continuous.comp
        ((evalMulVecCLMC w).continuous.comp
          ((continuous_exp_smulC Aᴴ).comp (continuous_const.sub continuous_id)))
    have hu_lp : MemLp u 2 (volume.restrict (Set.Ioo 0 T)) := by
      have hu_bdd : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)),
          ‖u s‖ ≤ sSup ((fun r ↦ ‖u r‖) '' Set.Icc 0 T) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hs
        exact le_csSup ⟨M, fun _ ⟨r, hr, hreq⟩ ↦ hreq ▸ hM r hr⟩ ⟨s, hsIcc, rfl⟩
      have hfin : Fact (volume (Set.Ioo (0 : ℝ) T) < ⊤) :=
        ⟨by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      exact MemLp.of_bound hu_cont.aestronglyMeasurable (sSup ((fun r ↦ ‖u r‖) '' Set.Icc 0 T))
        hu_bdd
    have hu_int : IntervalIntegrable u volume 0 T := hu_cont.intervalIntegrable 0 T
    let x : ℝ → n → ℂ := linearVariationOfConstantsC A (fun s ↦ B *ᵥ u s) 0 x₀
    have hx_traj : IsControlledTrajectory A B u x T := by
      rw [isControlledTrajectory_iff_linearVariationOfConstantsC hT.le hu_int]
      intro t _
      simp [x]
    have hx0 : x 0 = x₀ := linearVariationOfConstantsC_self A _ 0 x₀
    have hxT : x T = x₁ := by
      dsimp only [x]
      rw [linearVariationOfConstantsC_def, sub_zero]
      have hintegrand :
          (fun s : ℝ ↦ NormedSpace.exp (((T - s : ℝ) : ℂ) • A) *ᵥ (B *ᵥ u s)) =
          fun s : ℝ ↦
            evalMulVecCLMC w
              (NormedSpace.exp (((T - s : ℝ) : ℂ) • A) * (B * Bᴴ) *
                NormedSpace.exp (((T - s : ℝ) : ℂ) • Aᴴ)) := by
        funext s
        change NormedSpace.exp (((T - s : ℝ) : ℂ) • A) *ᵥ (B *ᵥ u s) =
          (NormedSpace.exp (((T - s : ℝ) : ℂ) • A) * (B * Bᴴ) *
            NormedSpace.exp (((T - s : ℝ) : ℂ) • Aᴴ)) *ᵥ w
        simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hint_M : IntervalIntegrable
          (fun s : ℝ ↦
            NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((s : ℂ) • Aᴴ))
          volume 0 T :=
        (continuous_exp_smul_mul_exp_smul_conjTranspose A (B * Bᴴ)).intervalIntegrable
          (μ := volume) 0 T
      have hint_rev : IntervalIntegrable
          (fun s : ℝ ↦
            NormedSpace.exp (((T - s : ℝ) : ℂ) • A) * (B * Bᴴ) *
              NormedSpace.exp (((T - s : ℝ) : ℂ) • Aᴴ))
          volume 0 T := by
        simpa [sub_zero, sub_self] using (hint_M.comp_sub_left T).symm
      have hcomm := (evalMulVecCLMC w).intervalIntegral_comp_comm hint_rev
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun r : ℝ ↦
          NormedSpace.exp ((r : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((r : ℂ) • Aᴴ)) T
        (a := (0 : ℝ)) (b := T)
      rw [sub_zero, sub_self] at hsub
      rw [hintegrand, hcomm]
      change NormedSpace.exp ((T : ℂ) • A) *ᵥ x₀ +
        (∫ s in (0 : ℝ)..T,
          NormedSpace.exp (((T - s : ℝ) : ℂ) • A) * (B * Bᴴ) *
            NormedSpace.exp (((T - s : ℝ) : ℂ) • Aᴴ)) *ᵥ w = x₁
      rw [hsub]
      change NormedSpace.exp ((T : ℂ) • A) *ᵥ x₀ + G *ᵥ w = x₁
      let _ : Invertible G := hpd.isUnit.invertible
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
      abel
    exact ⟨u, hu_lp, x, hx_traj, hx0, hxT⟩

/-- Kalman rank equivalence for finite-time controllability for `T > 0`. -/
theorem isControllableInTime_iff_controllabilityRank_eq_card (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) {T : ℝ} (hT : 0 < T) :
    IsControllableInTime A B T ↔ A.controllabilityRank B = Fintype.card n := by
  rw [isControllableInTime_iff_isControllable A B hT,
    Matrix.controllabilityRank_eq_card_iff_isControllable]

end ContinuousGramian

end ControllabilityInTime

end Papers.arxiv_2402_10489
