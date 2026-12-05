module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.MomentBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Example 5.1: Constitutive Gene Expression Network

Formalization of Example 5.1 (`\label{ex:cge}`, Figure 4) from
Badolle–Gupta–Khammash (`arXiv:2410.11471`, `main.tex`, Section 5)
under standard Lean axioms:

1. **Constitutive gene expression SRN**: `cgeNet`, `cgeParam`, `cgeInit`, `cgeMRNA`, `cgeObs`,
   `cgeNet_positiveDriftSet`, `cgeNet_satisfiesPropensityDynkinOn_posBox`,
   `cgeNet_satisfiesPropensityDynkinOn_paramBox`, `cgeNet_partialDeriv2_eq_zero`,
   `cgeNet_satisfiesPropensityRegularityOn` for all `(i, j) : Fin 4 × Fin 4`, and
   `cge_nominal_nonvacuity`.
2. **Closed-form moments**: `cgeNet_srnGenerator_cgeMRNA`, `cgeNet_srnGenerator_cgeObs`,
   `cge_expectedMRNA_eq`, `cge_expectedProtein_eq` (both $\theta_2 \ne \theta_3$ and
   $\theta_2 = \theta_3$), and `cge_expectedProtein_zero`.
3. **Closed-form sensitivities**: `cge_firstOrderSensitivity_eq` and Figure 4 panels
   `cge_secondOrderSensitivity_03_eq`, `cge_secondOrderSensitivity_13_eq`, and
   `cge_secondOrderSensitivity_23_eq`.

## Source correspondence

* `main.tex`: `\label{ex:cge}`, `\label{eq:prop_cge}`
  (lines 835–849), Figure 4 (`\label{fig:cge}`, lines 889–926).

## Source notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval NNReal Topology

namespace Papers.arxiv_2410_11471

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : Fin 4, P k := fun k ↦ by fin_cases k <;> assumption

/-! ### 1. Network Definition, Nominal Parameters, and Regularity -/

/-- Constitutive gene expression stochastic reaction network: transcription $\emptyset \to
\mathbf{S_1}$, translation
$\mathbf{S_1} \to \mathbf{S_1} + \mathbf{S_2}$, mRNA degradation
$\mathbf{S_1} \to \emptyset$, and protein degradation $\mathbf{S_2} \to \emptyset$. -/
def cgeNet : ReactionNetwork 2 4 4 where
  stoich := fun | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![-1, 0] | 3 => ![0, -1]
  propensity := fun
    | 0 => fun _ θ ↦ θ 0
    | 1 => fun x θ ↦ θ 1 * (x 0 : ℝ)
    | 2 => fun x θ ↦ θ 2 * (x 0 : ℝ)
    | 3 => fun x θ ↦ θ 3 * (x 1 : ℝ)

theorem cgeNet_def :
    cgeNet =
      { stoich := fun | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![-1, 0] | 3 => ![0, -1]
        propensity := fun
          | 0 => fun _ θ ↦ θ 0
          | 1 => fun x θ ↦ θ 1 * (x 0 : ℝ)
          | 2 => fun x θ ↦ θ 2 * (x 0 : ℝ)
          | 3 => fun x θ ↦ θ 3 * (x 1 : ℝ) } := by rfl

@[simp, grind =] theorem cgeNet_stoich_zero : cgeNet.stoich 0 = ![1, 0] := by rfl
@[simp, grind =] theorem cgeNet_stoich_one : cgeNet.stoich 1 = ![0, 1] := by rfl
@[simp, grind =] theorem cgeNet_stoich_two : cgeNet.stoich 2 = ![-1, 0] := by rfl
@[simp, grind =] theorem cgeNet_stoich_three : cgeNet.stoich 3 = ![0, -1] := by rfl
@[simp, grind =] theorem cgeNet_propensity_zero (x : Fin 2 → ℕ) (θ : Fin 4 → ℝ) :
    cgeNet.propensity 0 x θ = θ 0 := by rfl
@[simp, grind =] theorem cgeNet_propensity_one (x : Fin 2 → ℕ) (θ : Fin 4 → ℝ) :
    cgeNet.propensity 1 x θ = θ 1 * (x 0 : ℝ) := by rfl
@[simp, grind =] theorem cgeNet_propensity_two (x : Fin 2 → ℕ) (θ : Fin 4 → ℝ) :
    cgeNet.propensity 2 x θ = θ 2 * (x 0 : ℝ) := by rfl
@[simp, grind =] theorem cgeNet_propensity_three (x : Fin 2 → ℕ) (θ : Fin 4 → ℝ) :
    cgeNet.propensity 3 x θ = θ 3 * (x 1 : ℝ) := by rfl

/-- Nominal parameters $(0.6, 1.7329, 0.3466, 0.0023)$ for Example 5.1. -/
def cgeParam : Fin 4 → ℝ := ![0.6, 1.7329, 0.3466, 0.0023]
theorem cgeParam_def : cgeParam = ![0.6, 1.7329, 0.3466, 0.0023] := by rfl
@[simp, grind =] theorem cgeParam_apply (m : Fin 4) :
    cgeParam m = (![0.6, 1.7329, 0.3466, 0.0023] : Fin 4 → ℝ) m := by rfl
theorem cgeParam_pos (m : Fin 4) : 0 < cgeParam m := by fin_cases m <;> norm_num
theorem cgeParam_two_ne_three : cgeParam 2 ≠ cgeParam 3 := by norm_num

/-- Initial state $x = (0, 0)$ for Example 5.1. -/
def cgeInit : Fin 2 → ℕ := 0
theorem cgeInit_def : cgeInit = 0 := by rfl
@[simp, grind =] theorem cgeInit_apply (c : Fin 2) : cgeInit c = 0 := by rfl

/-- mRNA count observable $f_1(x) = x_0$. -/
def cgeMRNA (x : Fin 2 → ℕ) : ℝ := (x 0 : ℝ)
theorem cgeMRNA_def : cgeMRNA = fun x ↦ (x 0 : ℝ) := by rfl
@[simp, grind =] theorem cgeMRNA_apply (x : Fin 2 → ℕ) : cgeMRNA x = (x 0 : ℝ) := by rfl

/-- Protein output observable $f(x) = x_1$ (`cgeObs`) for Example 5.1. -/
def cgeObs (x : Fin 2 → ℕ) : ℝ := (x 1 : ℝ)
theorem cgeObs_def : cgeObs = fun x ↦ (x 1 : ℝ) := by rfl
@[simp, grind =] theorem cgeObs_apply (x : Fin 2 → ℕ) : cgeObs x = (x 1 : ℝ) := by rfl

private lemma coord_le_stateNorm {N : ℕ} (x : Fin N → ℕ) (c : Fin N) :
    (x c : ℝ) ≤ (stateNorm x : ℝ) := by
  rw [stateNorm_apply, Nat.cast_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ c)

private lemma hasPolyGrowth_coord {N : ℕ} (c : Fin N) :
    HasPolyGrowth (fun x : Fin N → ℕ ↦ (x c : ℝ)) := by
  rw [hasPolyGrowth_iff]; refine ⟨1, zero_le_one, 1, zero_le_one, fun x ↦ ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_one, one_mul]; linarith [coord_le_stateNorm x c]

theorem hasPolyGrowth_cgeMRNA : HasPolyGrowth cgeMRNA := hasPolyGrowth_coord 0
theorem hasPolyGrowth_cgeObs : HasPolyGrowth cgeObs := hasPolyGrowth_coord 1

/-- Only transcription ($k = 0$) and translation ($k = 1$) increase the total molecular count. -/
theorem cgeNet_positiveDriftSet : positiveDriftSet cgeNet.stoich = {0, 1} := by
  ext k; rw [mem_positiveDriftSet_iff]; fin_cases k <;> simp [Fin.sum_univ_two]

/-- On any bounded open positive region $\{\xi : \forall m, 0 < \xi_m < R\}$, `cgeNet` satisfies
`SatisfiesPropensityDynkinOn`. -/
theorem cgeNet_satisfiesPropensityDynkinOn_posBox {R : ℝ} (hR : 0 < R) :
    cgeNet.SatisfiesPropensityDynkinOn {ξ : Fin 4 → ℝ | ∀ m, 0 < ξ m ∧ ξ m < R} := by
  rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
  refine ⟨fun k x ξ hξ ↦ ?_, fun k x ξ hξ hpos ↦ ?_, 2 * R, by positivity, fun x ξ hξ ↦ ?_⟩
  · revert k; refine forall_fin4 (hξ 0).1.le (mul_nonneg (hξ 1).1.le (Nat.cast_nonneg _))
      (mul_nonneg (hξ 2).1.le (Nat.cast_nonneg _)) (mul_nonneg (hξ 3).1.le (Nat.cast_nonneg _))
  · rw [isAdmissibleStep_iff, Fin.forall_fin_two]; revert k hpos
    refine forall_fin4 (fun _ ↦ by simp; omega) (fun _ ↦ by simp; omega) (fun hp ↦ ?_) (fun hp ↦ ?_)
    · have h0 : 0 < x 0 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
      simp; omega
    · have h1 : 0 < x 1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
      simp; omega
  · rw [cgeNet_positiveDriftSet, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      cgeNet_propensity_zero, cgeNet_propensity_one]
    have h0 : ξ 0 ≤ R := (hξ 0).2.le
    have h1 : ξ 1 * (x 0 : ℝ) ≤ R * (stateNorm x : ℝ) :=
      mul_le_mul (hξ 1).2.le (coord_le_stateNorm x 0) (Nat.cast_nonneg _) hR.le
    nlinarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)]

/-- On any open box `paramBox θ ε` compactly inside the positive orthant, `cgeNet` satisfies
`SatisfiesPropensityDynkinOn`. -/
theorem cgeNet_satisfiesPropensityDynkinOn_paramBox {θ : Fin 4 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hθ : ∀ m : Fin 4, ε < θ m) : cgeNet.SatisfiesPropensityDynkinOn (paramBox θ ε) := by
  let R : ℝ := 1 + ∑ m : Fin 4, (θ m + ε)
  have hsum : 0 ≤ ∑ m : Fin 4, (θ m + ε) := Finset.sum_nonneg fun m _ ↦ by linarith [hθ m]
  have hR : 0 < R := by linarith
  have hsub : paramBox θ ε ⊆ {ξ : Fin 4 → ℝ | ∀ m, 0 < ξ m ∧ ξ m < R} := fun ξ hξ m ↦ by
    have hm := abs_lt.mp (mem_paramBox_iff.mp hξ m)
    have hle : θ m + ε ≤ ∑ j : Fin 4, (θ j + ε) :=
      Finset.single_le_sum (f := fun j : Fin 4 ↦ θ j + ε)
        (fun j _ ↦ by linarith [hθ j]) (Finset.mem_univ m)
    exact ⟨by linarith [hθ m], by linarith⟩
  obtain ⟨hnn, hadm, C, hC, hpos⟩ :=
    (ReactionNetwork.satisfiesPropensityDynkinOn_def cgeNet _).mp
      (cgeNet_satisfiesPropensityDynkinOn_posBox hR)
  rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
  exact ⟨fun k x ξ hξ ↦ hnn k x ξ (hsub hξ), fun k x ξ hξ ↦ hadm k x ξ (hsub hξ),
    C, hC, fun x ξ hξ ↦ hpos x ξ (hsub hξ)⟩

private lemma partialDeriv_mul_coord {d : ℕ} (i m : Fin d) (c : ℝ) (ξ : Fin d → ℝ) :
    partialDeriv i (fun v : Fin d → ℝ ↦ v m * c) ξ = if i = m then c else 0 := by
  rw [partialDeriv_apply]
  have heq : (fun s : ℝ ↦ (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) m * c) =
      fun s : ℝ ↦ ξ m * c + (if i = m then c else 0) * s := by
    ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h : i = m
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  have hd : HasDerivAt (fun s : ℝ ↦ ξ m * c + (if i = m then c else 0) * s)
      (if i = m then c else 0) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul (if i = m then c else 0)).const_add (ξ m * c)).congr_deriv
      (by ring)
  rw [heq, hd.deriv]

private lemma partialDeriv_cge (k i : Fin 4) (x : Fin 2 → ℕ) (ξ : Fin 4 → ℝ) :
    partialDeriv i (cgeNet.propensity k x) ξ =
      match k with
      | 0 => if i = 0 then 1 else 0
      | 1 => if i = 1 then (x 0 : ℝ) else 0
      | 2 => if i = 2 then (x 0 : ℝ) else 0
      | 3 => if i = 3 then (x 1 : ℝ) else 0 := by
  revert k; refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [show cgeNet.propensity 0 x = fun v ↦ v 0 * 1 from funext fun v ↦ by simp]
    exact partialDeriv_mul_coord i 0 1 ξ
  · rw [show cgeNet.propensity 1 x = fun v ↦ v 1 * (x 0 : ℝ) from
      funext (cgeNet_propensity_one x)]; exact partialDeriv_mul_coord i 1 (x 0 : ℝ) ξ
  · rw [show cgeNet.propensity 2 x = fun v ↦ v 2 * (x 0 : ℝ) from
      funext (cgeNet_propensity_two x)]; exact partialDeriv_mul_coord i 2 (x 0 : ℝ) ξ
  · rw [show cgeNet.propensity 3 x = fun v ↦ v 3 * (x 1 : ℝ) from
      funext (cgeNet_propensity_three x)]; exact partialDeriv_mul_coord i 3 (x 1 : ℝ) ξ

/-- All second-order parameter partial derivatives of `cgeNet` propensities vanish identically. -/
theorem cgeNet_partialDeriv2_eq_zero (k i j : Fin 4) (x : Fin 2 → ℕ) (ξ : Fin 4 → ℝ) :
    partialDeriv2 i j (cgeNet.propensity k x) ξ = 0 := by
  rw [partialDeriv2_apply, partialDeriv_apply,
    show (fun s : ℝ ↦ partialDeriv j (cgeNet.propensity k x)
      (ξ + s • (Pi.single i (1 : ℝ) : Fin 4 → ℝ))) =
      fun _ ↦ partialDeriv j (cgeNet.propensity k x) ξ from
      funext fun _ ↦ by rw [partialDeriv_cge, partialDeriv_cge], deriv_const]

/-- `cgeNet` satisfies `SatisfiesPropensityRegularityOn` globally on $\mathbb{R}^4$ for every
parameter index pair `(i, j)`. -/
theorem cgeNet_satisfiesPropensityRegularityOn_univ (i j : Fin 4) :
    cgeNet.SatisfiesPropensityRegularityOn Set.univ i j := by
  rw [ReactionNetwork.satisfiesPropensityRegularityOn_def]
  have hbound : ∀ (m k : Fin 4) (x : Fin 2 → ℕ) (ξ : Fin 4 → ℝ),
      |partialDeriv m (cgeNet.propensity k x) ξ| ≤ 1 * (1 + (stateNorm x : ℝ) ^ (1 : ℝ)) := by
    intro m k x ξ; rw [partialDeriv_cge, one_mul, Real.rpow_one]
    have hnn : 0 ≤ (stateNorm x : ℝ) := Nat.cast_nonneg _
    fin_cases k <;> dsimp only <;> split_ifs <;> first
      | (rw [abs_zero]; linarith) | (rw [abs_one]; linarith)
      | (rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [coord_le_stateNorm x 0])
      | (rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [coord_le_stateNorm x 1])
  refine ⟨fun k x ↦ ?_,
    fun k ↦ ⟨1, zero_le_one, 1, zero_le_one, fun x ξ _ ↦ hbound i k x ξ⟩,
    fun k ↦ ⟨1, zero_le_one, 1, zero_le_one, fun x ξ _ ↦ hbound j k x ξ⟩,
    fun k ↦ ⟨0, le_rfl, 0, le_rfl, fun x ξ _ ↦ by
      rw [cgeNet_partialDeriv2_eq_zero, abs_zero, zero_mul]⟩⟩
  revert k; refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [funext (cgeNet_propensity_zero x)]; fun_prop
  · rw [funext (cgeNet_propensity_one x)]; fun_prop
  · rw [funext (cgeNet_propensity_two x)]; fun_prop
  · rw [funext (cgeNet_propensity_three x)]; fun_prop

private lemma cge_regularity_mono {U : Set (Fin 4 → ℝ)} {i j : Fin 4}
    (h : cgeNet.SatisfiesPropensityRegularityOn Set.univ i j) :
    cgeNet.SatisfiesPropensityRegularityOn U i j := by
  rw [ReactionNetwork.satisfiesPropensityRegularityOn_def] at h ⊢
  rcases h with ⟨hcd, h1, h2, h3⟩
  refine ⟨fun k x ↦ (hcd k x).mono (Set.subset_univ U),
    fun k ↦ let ⟨C, hC, r, hr, hb⟩ := h1 k; ⟨C, hC, r, hr, fun x ξ _ ↦ hb x ξ trivial⟩,
    fun k ↦ let ⟨C, hC, r, hr, hb⟩ := h2 k; ⟨C, hC, r, hr, fun x ξ _ ↦ hb x ξ trivial⟩,
    fun k ↦ let ⟨C, hC, r, hr, hb⟩ := h3 k; ⟨C, hC, r, hr, fun x ξ _ ↦ hb x ξ trivial⟩⟩

/-- On any bounded open positive region $\{\xi : \forall m, 0 < \xi_m < R\}$, `cgeNet` satisfies
`SatisfiesPropensityRegularityOn` for every parameter pair `(i, j)`. -/
theorem cgeNet_satisfiesPropensityRegularityOn (R : ℝ) (i j : Fin 4) :
    cgeNet.SatisfiesPropensityRegularityOn {ξ : Fin 4 → ℝ | ∀ m, 0 < ξ m ∧ ξ m < R} i j :=
  cge_regularity_mono (cgeNet_satisfiesPropensityRegularityOn_univ i j)

/-- On any parameter box `paramBox θ ε`, `cgeNet` satisfies `SatisfiesPropensityRegularityOn` for
every parameter pair `(i, j)`. -/
theorem cgeNet_satisfiesPropensityRegularityOn_paramBox (θ : Fin 4 → ℝ) (ε : ℝ) (i j : Fin 4) :
    cgeNet.SatisfiesPropensityRegularityOn (paramBox θ ε) i j :=
  cge_regularity_mono (cgeNet_satisfiesPropensityRegularityOn_univ i j)

/-- The nominal parameter `cgeParam` lies in the bounded positive region with `R = 2`. -/
theorem cgeParam_mem_posBox : cgeParam ∈ {ξ : Fin 4 → ℝ | ∀ m, 0 < ξ m ∧ ξ m < 2} := fun m ↦ by
  fin_cases m <;> norm_num

/-- Nominal non-vacuity witness for Example 5.1: at `cgeParam` and `cgeInit = 0`, `cgeNet`
satisfies `SatisfiesPropensityDynkinOn` and `SatisfiesPropensityRegularityOn` on the open box
`paramBox cgeParam (1 / 1000)` for all `(i, j) : Fin 4 × Fin 4`, and `cgeObs` has polynomial
growth. -/
theorem cge_nominal_nonvacuity :
    cgeParam ∈ paramBox cgeParam (1 / 1000) ∧
      IsOpen (paramBox cgeParam (1 / 1000)) ∧
      cgeNet.SatisfiesPropensityDynkinOn (paramBox cgeParam (1 / 1000)) ∧
      (∀ i j : Fin 4, cgeNet.SatisfiesPropensityRegularityOn (paramBox cgeParam (1 / 1000)) i j) ∧
      HasPolyGrowth cgeObs ∧
      cgeInit = 0 :=
  ⟨self_mem_paramBox cgeParam (by norm_num),
   isOpen_paramBox cgeParam (1 / 1000),
   cgeNet_satisfiesPropensityDynkinOn_paramBox (by norm_num) (fun m ↦ by fin_cases m <;> norm_num),
   fun i j ↦ cgeNet_satisfiesPropensityRegularityOn_paramBox cgeParam (1 / 1000) i j,
   hasPolyGrowth_cgeObs,
   rfl⟩

/-! ### 2. Exact Generator Identities and Closed-Form Expected Moments -/

private lemma cge_displace_coord {k : Fin 4} {x : Fin 2 → ℕ} {c : Fin 2}
    (hadm : IsAdmissibleStep (cgeNet.stoich k) x) :
    (displaceState (cgeNet.stoich k) x c : ℝ) = (x c : ℝ) + (cgeNet.stoich k c : ℝ) := by
  exact_mod_cast displaceState_apply_of_admissible hadm c

private lemma cge_adm_01 (x : Fin 2 → ℕ) :
    IsAdmissibleStep (cgeNet.stoich 0) x ∧ IsAdmissibleStep (cgeNet.stoich 1) x :=
  ⟨by rw [isAdmissibleStep_iff, Fin.forall_fin_two]; simp; omega,
   by rw [isAdmissibleStep_iff, Fin.forall_fin_two]; simp; omega⟩

/-- Exact action of the CGE generator on the mRNA count observable `cgeMRNA`. -/
theorem cgeNet_srnGenerator_cgeMRNA (θ : Fin 4 → ℝ) (x : Fin 2 → ℕ) :
    cgeNet.srnGenerator θ cgeMRNA x = θ 0 - θ 2 * (x 0 : ℝ) := by
  rw [ReactionNetwork.srnGenerator_apply, Fin.sum_univ_four]
  simp only [cgeNet_propensity_zero, cgeNet_propensity_one, cgeNet_propensity_two,
    cgeNet_propensity_three, stateDiff_apply, cgeMRNA_apply]
  have d3 : (displaceState (cgeNet.stoich 3) x 0 : ℝ) = (x 0 : ℝ) := by
    by_cases h3 : IsAdmissibleStep (cgeNet.stoich 3) x
    · rw [cge_displace_coord h3, cgeNet_stoich_three]; simp
    · rw [displaceState_of_not_admissible h3]
  have d2 : θ 2 * (x 0 : ℝ) * ((displaceState (cgeNet.stoich 2) x 0 : ℝ) - (x 0 : ℝ)) =
      -(θ 2 * (x 0 : ℝ)) := by
    by_cases hx0 : x 0 = 0
    · simp [hx0]
    · have h2 : IsAdmissibleStep (cgeNet.stoich 2) x := by
        rw [isAdmissibleStep_iff, Fin.forall_fin_two]; simp; omega
      rw [cge_displace_coord h2, cgeNet_stoich_two]; simp
  rw [cge_displace_coord (cge_adm_01 x).1, cge_displace_coord (cge_adm_01 x).2, d3, d2,
    cgeNet_stoich_zero, cgeNet_stoich_one]; simp; ring

/-- Exact action of the CGE generator on the protein count observable `cgeObs`. -/
theorem cgeNet_srnGenerator_cgeObs (θ : Fin 4 → ℝ) (x : Fin 2 → ℕ) :
    cgeNet.srnGenerator θ cgeObs x = θ 1 * (x 0 : ℝ) - θ 3 * (x 1 : ℝ) := by
  rw [ReactionNetwork.srnGenerator_apply, Fin.sum_univ_four]
  simp only [cgeNet_propensity_zero, cgeNet_propensity_one, cgeNet_propensity_two,
    cgeNet_propensity_three, stateDiff_apply, cgeObs_apply]
  have d2 : (displaceState (cgeNet.stoich 2) x 1 : ℝ) = (x 1 : ℝ) := by
    by_cases h2 : IsAdmissibleStep (cgeNet.stoich 2) x
    · rw [cge_displace_coord h2, cgeNet_stoich_two]; simp
    · rw [displaceState_of_not_admissible h2]
  have d3 : θ 3 * (x 1 : ℝ) * ((displaceState (cgeNet.stoich 3) x 1 : ℝ) - (x 1 : ℝ)) =
      -(θ 3 * (x 1 : ℝ)) := by
    by_cases hx1 : x 1 = 0
    · simp [hx1]
    · have h3 : IsAdmissibleStep (cgeNet.stoich 3) x := by
        rw [isAdmissibleStep_iff, Fin.forall_fin_two]; simp; omega
      rw [cge_displace_coord h3, cgeNet_stoich_three]; simp
  rw [cge_displace_coord (cge_adm_01 x).1, cge_displace_coord (cge_adm_01 x).2, d2, d3,
    cgeNet_stoich_zero, cgeNet_stoich_one]; simp; ring

private lemma hasPolyGrowth_cgeNet_srnGenerator_cgeMRNA (θ : Fin 4 → ℝ) :
    HasPolyGrowth (cgeNet.srnGenerator θ cgeMRNA) := by
  rw [hasPolyGrowth_iff]; refine ⟨|θ 0| + |θ 2|, by positivity, 1, zero_le_one, fun x ↦ ?_⟩
  rw [cgeNet_srnGenerator_cgeMRNA, Real.rpow_one]
  have hle : |θ 0 - θ 2 * (x 0 : ℝ)| ≤ |θ 0| + |θ 2| * (x 0 : ℝ) := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (x 0))] using
      abs_sub (θ 0) (θ 2 * (x 0 : ℝ))
  nlinarith [coord_le_stateNorm x 0, abs_nonneg (θ 0), abs_nonneg (θ 2)]

private lemma hasPolyGrowth_cgeNet_srnGenerator_cgeObs (θ : Fin 4 → ℝ) :
    HasPolyGrowth (cgeNet.srnGenerator θ cgeObs) := by
  rw [hasPolyGrowth_iff]; refine ⟨|θ 1| + |θ 3|, by positivity, 1, zero_le_one, fun x ↦ ?_⟩
  rw [cgeNet_srnGenerator_cgeObs, Real.rpow_one]
  have hle : |θ 1 * (x 0 : ℝ) - θ 3 * (x 1 : ℝ)| ≤ |θ 1| * (x 0 : ℝ) + |θ 3| * (x 1 : ℝ) := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (x 0)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (x 1))] using
      abs_sub (θ 1 * (x 0 : ℝ)) (θ 3 * (x 1 : ℝ))
  nlinarith [coord_le_stateNorm x 0, coord_le_stateNorm x 1, abs_nonneg (θ 1), abs_nonneg (θ 3)]

private lemma cge_dynkin_pos {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) :
    ∃ R > (0 : ℝ), θ ∈ {ξ : Fin 4 → ℝ | ∀ m, 0 < ξ m ∧ ξ m < R} ∧
      cgeNet.SatisfiesPropensityDynkinOn {ξ : Fin 4 → ℝ | ∀ m, 0 < ξ m ∧ ξ m < R} := by
  let R : ℝ := 1 + ∑ m : Fin 4, θ m
  have hsum : 0 ≤ ∑ m : Fin 4, θ m := Finset.sum_nonneg fun m _ ↦ (hθ m).le
  have hR : 0 < R := by linarith
  refine ⟨R, hR, fun m ↦ ⟨hθ m, ?_⟩, cgeNet_satisfiesPropensityDynkinOn_posBox hR⟩
  linarith [Finset.single_le_sum (f := θ) (fun j _ ↦ (hθ j).le) (Finset.mem_univ m)]

private lemma cge_expectedOutput_zero {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m)
    {f : (Fin 2 → ℕ) → ℝ} (hf : HasPolyGrowth f) (hAf : HasPolyGrowth (cgeNet.srnGenerator θ f))
    (x : Fin 2 → ℕ) : cgeNet.expectedOutput θ x f 0 = f x := by
  obtain ⟨R, _, hmem, hdyn⟩ := cge_dynkin_pos hθ
  have hd := cgeNet.srn_dynkin_formula hdyn hmem hf hAf x 0
  simp only [NNReal.coe_zero, intervalIntegral.integral_same] at hd; linarith

private lemma cge_continuous_expectedOutput {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m)
    {f : (Fin 2 → ℕ) → ℝ} (hf : HasPolyGrowth f) (hAf : HasPolyGrowth (cgeNet.srnGenerator θ f))
    (x : Fin 2 → ℕ) : Continuous (fun s : ℝ ↦ cgeNet.expectedOutput θ x f s.toNNReal) := by
  obtain ⟨R, _, hmem, hdyn⟩ := cge_dynkin_pos hθ
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun s : ℝ ↦ cgeNet.expectedOutput θ x (cgeNet.srnGenerator θ f) s.toNNReal) volume a b := by
    intro a b
    obtain ⟨K, hK, c, hc, m, hbound⟩ := cgeNet.abs_expectedOutput_le_of_polyGrowth hdyn hAf
    have hm : StronglyMeasurable
        fun s : ℝ ↦ cgeNet.expectedOutput θ x (cgeNet.srnGenerator θ f) s.toNNReal := by
      simp_rw [ReactionNetwork.expectedOutput_def]
      exact (((measurable_of_countable _).comp (measurable_uncurry_jumpProcess.comp
        (measurable_real_toNNReal.prodMap measurable_id))).stronglyMeasurable).integral_prod_right'
    refine IntervalIntegrable.mono_fun
      (intervalIntegrable_const (c := K * Real.exp (c * max |a| |b|) * popLyapunov m x))
      hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_)
    have hs_le : (s.toNNReal : ℝ) ≤ max |a| |b| := by
      rcases le_or_gt s 0 with hs0 | hs0
      · rw [Real.toNNReal_of_nonpos hs0, NNReal.coe_zero]; exact le_max_of_le_left (abs_nonneg a)
      · rw [Real.coe_toNNReal s hs0.le]
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨_, hsb⟩ | ⟨_, hsa⟩
        · exact hsb.trans ((le_abs_self b).trans (le_max_right _ _))
        · exact hsa.trans ((le_abs_self a).trans (le_max_left _ _))
    dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (popLyapunov_nonneg m x))]
    exact (hbound θ hmem s.toNNReal x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hc)) hK)
      (popLyapunov_nonneg m x))
  refine continuousOn_univ.mp ?_; rw [← Set.Iic_union_Ici (a := (0 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · refine (continuousOn_const (c := f x)).congr fun s hs ↦ ?_
    rw [Real.toNNReal_of_nonpos hs, cge_expectedOutput_zero hθ hf hAf x]
  · refine ((continuous_const (y := f x)).add
      (intervalIntegral.continuous_primitive hint 0)).continuousOn.congr fun s hs ↦ ?_
    have hd := cgeNet.srn_dynkin_formula hdyn hmem hf hAf x s.toNNReal
    rw [Real.coe_toNNReal s hs] at hd; dsimp only [Pi.add_apply]; linarith

private lemma linear_ode_exp_factor {m g : ℝ → ℝ} (hm : Continuous m) (hg : Continuous g)
    (b : ℝ) (heq : ∀ s : ℝ, 0 ≤ s → m s = m 0 + ∫ u in (0 : ℝ)..s, (g u - b * m u))
    (t : ℝ≥0) :
    Real.exp (b * (t : ℝ)) * m (t : ℝ) - m 0 =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (b * s) * g s := by
  have hm_deriv : ∀ s : ℝ, 0 < s → HasDerivAt m (g s - b * m s) s := fun s hs ↦ by
    have hgc : Continuous (fun u : ℝ ↦ g u - b * m u) := hg.sub (continuous_const.mul hm)
    have hI := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 s)
      (hgc.stronglyMeasurableAtFilter volume (𝓝 s)) hgc.continuousAt
    exact (((hasDerivAt_const s (m 0)).fun_add hI).congr_deriv (zero_add _)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hs) fun u hu ↦ heq u (le_of_lt hu))
  let φ : ℝ → ℝ := fun s ↦ Real.exp (b * s) * m s
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 (t : ℝ), HasDerivAt φ (Real.exp (b * s) * g s) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (b * u)) (b * Real.exp (b * s)) s :=
      (((hasDerivAt_id' s).const_mul b).exp).congr_deriv (by ring)
    exact (hexp.fun_mul (hm_deriv s hs.1)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hm).continuousOn hφ_deriv
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg).intervalIntegrable
      0 (t : ℝ))
  dsimp only [Function.comp_def, Pi.mul_apply, id_eq] at hftc
  rw [mul_zero, Real.exp_zero, one_mul] at hftc; exact hftc.symm

/-- Closed-form expected mRNA abundance for Example 5.1 (`cgeNet`). -/
theorem cge_expectedMRNA_eq {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.expectedOutput θ x cgeMRNA t =
      Real.exp (-θ 2 * (t : ℝ)) * (x 0 : ℝ) +
        (θ 0 / θ 2) * (1 - Real.exp (-θ 2 * (t : ℝ))) := by
  obtain ⟨R, _, hmem, hdyn⟩ := cge_dynkin_pos hθ
  let m₁ : ℝ → ℝ := fun s ↦ cgeNet.expectedOutput θ x cgeMRNA s.toNNReal
  have hm₁0 : m₁ 0 = (x 0 : ℝ) := by
    simpa [m₁] using cge_expectedOutput_zero hθ hasPolyGrowth_cgeMRNA
      (hasPolyGrowth_cgeNet_srnGenerator_cgeMRNA θ) x
  have hm₁_cont : Continuous m₁ := cge_continuous_expectedOutput hθ hasPolyGrowth_cgeMRNA
    (hasPolyGrowth_cgeNet_srnGenerator_cgeMRNA θ) x
  have hode := linear_ode_exp_factor hm₁_cont (continuous_const (y := θ 0)) (θ 2) (fun s hs ↦ by
    have hd := cgeNet.srn_dynkin_formula hdyn hmem hasPolyGrowth_cgeMRNA
      (hasPolyGrowth_cgeNet_srnGenerator_cgeMRNA θ) x s.toNNReal
    rw [Real.coe_toNNReal s hs, cgeMRNA_apply] at hd
    have hlin : ∀ u : ℝ, cgeNet.expectedOutput θ x (cgeNet.srnGenerator θ cgeMRNA) u.toNNReal =
        θ 0 - θ 2 * m₁ u := fun u ↦ by
      dsimp only [m₁]; rw [ReactionNetwork.expectedOutput_def, ReactionNetwork.expectedOutput_def]
      have hgen : (fun ω ↦ cgeNet.srnGenerator θ cgeMRNA (jumpProcess ω u.toNNReal)) =
          fun ω ↦ θ 0 - θ 2 * cgeMRNA (jumpProcess ω u.toNNReal) := funext fun ω ↦ by
        rw [cgeNet_srnGenerator_cgeMRNA, cgeMRNA_apply]
      rw [hgen, integral_sub (integrable_const _)
        ((cgeNet.integrable_jumpProcess_of_polyGrowth hdyn hmem hasPolyGrowth_cgeMRNA
          u.toNNReal x).const_mul (θ 2)), integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul]
    simp_rw [hlin] at hd; rw [hm₁0]; change m₁ s - (x 0 : ℝ) = _ at hd; linarith) t
  simp_rw [mul_comm (Real.exp _) (θ 0), intervalIntegral.integral_const_mul,
    TauCeti.integral_exp_mul (hθ 2).ne', hm₁0, mul_zero, Real.exp_zero] at hode
  have hm₁t : m₁ (t : ℝ) = cgeNet.expectedOutput θ x cgeMRNA t := by simp [m₁]
  rw [hm₁t] at hode
  have hexp_mul : Real.exp (-θ 2 * (t : ℝ)) * Real.exp (θ 2 * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show -θ 2 * (t : ℝ) + θ 2 * (t : ℝ) = 0 by ring, Real.exp_zero]
  calc cgeNet.expectedOutput θ x cgeMRNA t
      = Real.exp (-θ 2 * (t : ℝ)) * (Real.exp (θ 2 * (t : ℝ)) *
          cgeNet.expectedOutput θ x cgeMRNA t) := by rw [← mul_assoc, hexp_mul, one_mul]
    _ = Real.exp (-θ 2 * (t : ℝ)) *
          ((x 0 : ℝ) + θ 0 * ((Real.exp (θ 2 * (t : ℝ)) - 1) / θ 2)) := by congr 1; linarith
    _ = Real.exp (-θ 2 * (t : ℝ)) * (x 0 : ℝ) +
          (θ 0 / θ 2) * (Real.exp (-θ 2 * (t : ℝ)) * Real.exp (θ 2 * (t : ℝ)) -
            Real.exp (-θ 2 * (t : ℝ))) := by ring
    _ = _ := by rw [hexp_mul]

private lemma cge_expectedProtein_integral_rep {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m)
    (x : Fin 2 → ℕ) (t : ℝ≥0) :
    Real.exp (θ 3 * (t : ℝ)) * cgeNet.expectedOutput θ x cgeObs t - (x 1 : ℝ) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) * Real.exp ((θ 3 - θ 2) * s) +
          (θ 0 * θ 1 / θ 2) * Real.exp (θ 3 * s)) := by
  obtain ⟨R, _, hmem, hdyn⟩ := cge_dynkin_pos hθ
  let m₁ : ℝ → ℝ := fun s ↦ cgeNet.expectedOutput θ x cgeMRNA s.toNNReal
  let m₂ : ℝ → ℝ := fun s ↦ cgeNet.expectedOutput θ x cgeObs s.toNNReal
  have hm₁_cont : Continuous m₁ := cge_continuous_expectedOutput hθ hasPolyGrowth_cgeMRNA
    (hasPolyGrowth_cgeNet_srnGenerator_cgeMRNA θ) x
  have hm₂_cont : Continuous m₂ := cge_continuous_expectedOutput hθ hasPolyGrowth_cgeObs
    (hasPolyGrowth_cgeNet_srnGenerator_cgeObs θ) x
  have hm₂0 : m₂ 0 = (x 1 : ℝ) := by
    simpa [m₂] using cge_expectedOutput_zero hθ hasPolyGrowth_cgeObs
      (hasPolyGrowth_cgeNet_srnGenerator_cgeObs θ) x
  have hode := linear_ode_exp_factor hm₂_cont ((continuous_const (y := θ 1)).mul hm₁_cont) (θ 3)
    (fun s hs ↦ by
      have hd := cgeNet.srn_dynkin_formula hdyn hmem hasPolyGrowth_cgeObs
        (hasPolyGrowth_cgeNet_srnGenerator_cgeObs θ) x s.toNNReal
      rw [Real.coe_toNNReal s hs, cgeObs_apply] at hd
      have hlin : ∀ u : ℝ, cgeNet.expectedOutput θ x (cgeNet.srnGenerator θ cgeObs) u.toNNReal =
          θ 1 * m₁ u - θ 3 * m₂ u := fun u ↦ by
        dsimp only [m₁, m₂]
        rw [ReactionNetwork.expectedOutput_def, ReactionNetwork.expectedOutput_def,
          ReactionNetwork.expectedOutput_def]
        have hgen : (fun ω ↦ cgeNet.srnGenerator θ cgeObs (jumpProcess ω u.toNNReal)) =
            fun ω ↦ θ 1 * cgeMRNA (jumpProcess ω u.toNNReal) -
              θ 3 * cgeObs (jumpProcess ω u.toNNReal) := funext fun ω ↦ by
          rw [cgeNet_srnGenerator_cgeObs, cgeMRNA_apply, cgeObs_apply]
        rw [hgen, integral_sub
          ((cgeNet.integrable_jumpProcess_of_polyGrowth hdyn hmem hasPolyGrowth_cgeMRNA
            u.toNNReal x).const_mul (θ 1))
          ((cgeNet.integrable_jumpProcess_of_polyGrowth hdyn hmem hasPolyGrowth_cgeObs
            u.toNNReal x).const_mul (θ 3)), integral_const_mul, integral_const_mul]
      simp_rw [hlin] at hd; rw [hm₂0]; change m₂ s - (x 1 : ℝ) = _ at hd
      dsimp only [Pi.mul_apply]; linarith) t
  have hm₂t : m₂ (t : ℝ) = cgeNet.expectedOutput θ x cgeObs t := by simp [m₂]
  rw [hm₂0, hm₂t] at hode; rw [hode]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hs
  have hm₁s : m₁ s = Real.exp (-θ 2 * s) * (x 0 : ℝ) + (θ 0 / θ 2) * (1 - Real.exp (-θ 2 * s)) := by
    have := cge_expectedMRNA_eq hθ x s.toNNReal; rwa [Real.coe_toNNReal s hs.1] at this
  have hexp_add : Real.exp (θ 3 * s) * Real.exp (-θ 2 * s) = Real.exp ((θ 3 - θ 2) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [Pi.mul_apply]; rw [hm₁s]
  calc Real.exp (θ 3 * s) *
          (θ 1 * (Real.exp (-θ 2 * s) * (x 0 : ℝ) + θ 0 / θ 2 * (1 - Real.exp (-θ 2 * s))))
      = θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) * (Real.exp (θ 3 * s) * Real.exp (-θ 2 * s)) +
          (θ 0 * θ 1 / θ 2) * Real.exp (θ 3 * s) := by ring
    _ = _ := by rw [hexp_add]

/-- Closed-form expected protein abundance for Example 5.1 when $\theta_2 \ne \theta_3$. -/
theorem cge_expectedProtein_eq_of_ne {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (hne : θ 2 ≠ θ 3)
    (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.expectedOutput θ x cgeObs t =
      Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
        θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) *
          ((Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ))) / (θ 3 - θ 2)) +
        (θ 0 * θ 1 / (θ 2 * θ 3)) * (1 - Real.exp (-θ 3 * (t : ℝ))) := by
  have hrep := cge_expectedProtein_integral_rep hθ x t
  have hc1 : Continuous (fun s : ℝ ↦ θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) *
      Real.exp ((θ 3 - θ 2) * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hc2 : Continuous (fun s : ℝ ↦ (θ 0 * θ 1 / θ 2) * Real.exp (θ 3 * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 (t : ℝ))
    (hc2.intervalIntegrable 0 (t : ℝ)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul (sub_ne_zero.mpr hne.symm),
    TauCeti.integral_exp_mul (hθ 3).ne'] at hrep
  simp only [mul_zero, Real.exp_zero] at hrep
  have he1 : Real.exp (-θ 3 * (t : ℝ)) * Real.exp ((θ 3 - θ 2) * (t : ℝ)) =
      Real.exp (-θ 2 * (t : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-θ 3 * (t : ℝ)) * Real.exp (θ 3 * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show -θ 3 * (t : ℝ) + θ 3 * (t : ℝ) = 0 by ring, Real.exp_zero]
  calc cgeNet.expectedOutput θ x cgeObs t
      = Real.exp (-θ 3 * (t : ℝ)) * (Real.exp (θ 3 * (t : ℝ)) *
          cgeNet.expectedOutput θ x cgeObs t) := by rw [← mul_assoc, he2, one_mul]
    _ = Real.exp (-θ 3 * (t : ℝ)) * ((x 1 : ℝ) +
          (θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) *
            ((Real.exp ((θ 3 - θ 2) * (t : ℝ)) - 1) / (θ 3 - θ 2)) +
          (θ 0 * θ 1 / θ 2) * ((Real.exp (θ 3 * (t : ℝ)) - 1) / θ 3))) := by congr 1; linarith
    _ = Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
          θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) *
            ((Real.exp (-θ 3 * (t : ℝ)) * Real.exp ((θ 3 - θ 2) * (t : ℝ)) -
              Real.exp (-θ 3 * (t : ℝ))) / (θ 3 - θ 2)) +
          (θ 0 * θ 1 / (θ 2 * θ 3)) *
            (Real.exp (-θ 3 * (t : ℝ)) * Real.exp (θ 3 * (t : ℝ)) -
              Real.exp (-θ 3 * (t : ℝ))) := by ring
    _ = _ := by rw [he1, he2]

/-- Closed-form expected protein abundance for Example 5.1 in the resonant case
$\theta_2 = \theta_3$. -/
theorem cge_expectedProtein_eq_of_eq {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (heq : θ 2 = θ 3)
    (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.expectedOutput θ x cgeObs t =
      Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
        θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) * (t : ℝ) * Real.exp (-θ 2 * (t : ℝ)) +
        (θ 0 * θ 1 / (θ 2 * θ 3)) * (1 - Real.exp (-θ 3 * (t : ℝ))) := by
  have hrep := cge_expectedProtein_integral_rep hθ x t
  have hc2 : Continuous (fun s : ℝ ↦ (θ 0 * θ 1 / θ 2) * Real.exp (θ 3 * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  simp_rw [sub_eq_zero.mpr heq.symm, zero_mul, Real.exp_zero, mul_one] at hrep
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc2.intervalIntegrable 0 (t : ℝ)),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul,
    TauCeti.integral_exp_mul (hθ 3).ne', mul_zero, Real.exp_zero] at hrep
  have he2 : Real.exp (-θ 3 * (t : ℝ)) * Real.exp (θ 3 * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show -θ 3 * (t : ℝ) + θ 3 * (t : ℝ) = 0 by ring, Real.exp_zero]
  have he23 : Real.exp (-θ 3 * (t : ℝ)) = Real.exp (-θ 2 * (t : ℝ)) := by rw [heq]
  calc cgeNet.expectedOutput θ x cgeObs t
      = Real.exp (-θ 3 * (t : ℝ)) * (Real.exp (θ 3 * (t : ℝ)) *
          cgeNet.expectedOutput θ x cgeObs t) := by rw [← mul_assoc, he2, one_mul]
    _ = Real.exp (-θ 3 * (t : ℝ)) * ((x 1 : ℝ) + ((t : ℝ) * (θ 1 * ((x 0 : ℝ) - θ 0 / θ 2)) +
          (θ 0 * θ 1 / θ 2) * ((Real.exp (θ 3 * (t : ℝ)) - 1) / θ 3))) := by congr 1; linarith
    _ = Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
          θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) * (t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) +
          (θ 0 * θ 1 / (θ 2 * θ 3)) *
            (Real.exp (-θ 3 * (t : ℝ)) * Real.exp (θ 3 * (t : ℝ)) -
              Real.exp (-θ 3 * (t : ℝ))) := by ring
    _ = _ := by rw [he2]; nth_rw 2 [he23]

/-- Unified closed-form expected protein abundance for Example 5.1 across both
$\theta_2 \ne \theta_3$ and $\theta_2 = \theta_3$. -/
theorem cge_expectedProtein_eq {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.expectedOutput θ x cgeObs t =
      if θ 2 = θ 3 then
        Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
          θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) * (t : ℝ) * Real.exp (-θ 2 * (t : ℝ)) +
          (θ 0 * θ 1 / (θ 2 * θ 3)) * (1 - Real.exp (-θ 3 * (t : ℝ)))
      else
        Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
          θ 1 * ((x 0 : ℝ) - θ 0 / θ 2) *
            ((Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ))) / (θ 3 - θ 2)) +
          (θ 0 * θ 1 / (θ 2 * θ 3)) * (1 - Real.exp (-θ 3 * (t : ℝ))) := by
  split_ifs with heq
  · exact cge_expectedProtein_eq_of_eq hθ heq x t
  · exact cge_expectedProtein_eq_of_ne hθ heq x t

/-- Closed-form expected protein abundance started from `cgeInit = (0, 0)`. -/
theorem cge_expectedProtein_zero {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (hne : θ 2 ≠ θ 3)
    (t : ℝ≥0) :
    cgeNet.expectedOutput θ cgeInit cgeObs t =
      (θ 0 * θ 1 / (θ 2 * θ 3)) * (1 - Real.exp (-θ 3 * (t : ℝ))) -
        (θ 0 * θ 1 / θ 2) *
          ((Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ))) / (θ 3 - θ 2)) := by
  rw [cge_expectedProtein_eq_of_ne hθ hne cgeInit t]
  simp only [cgeInit_apply, Nat.cast_zero, mul_zero, zero_sub]; ring

/-! ### 3. Closed-Form First- and Second-Order Parameter Sensitivities -/

private def cgeKerA (a b t : ℝ) : ℝ :=
  (Real.exp (-a * t) - Real.exp (-b * t)) / (b - a)
private def cgeKerA_da (a b t : ℝ) : ℝ :=
  (-t * Real.exp (-a * t) * (b - a) + (Real.exp (-a * t) - Real.exp (-b * t))) / (b - a) ^ 2
private def cgeKerA_db (a b t : ℝ) : ℝ :=
  (t * Real.exp (-b * t) * (b - a) - (Real.exp (-a * t) - Real.exp (-b * t))) / (b - a) ^ 2
private def cgeKerA_dadb (a b t : ℝ) : ℝ :=
  (t * (Real.exp (-a * t) + Real.exp (-b * t)) * (b - a) -
    2 * (Real.exp (-a * t) - Real.exp (-b * t))) / (b - a) ^ 3
private def cgeKerB (a b t : ℝ) : ℝ := (1 - Real.exp (-b * t)) / (a * b) - cgeKerA a b t / a
private def cgeKerB_da (a b t : ℝ) : ℝ :=
  -(1 - Real.exp (-b * t)) / (a ^ 2 * b) + cgeKerA a b t / a ^ 2 - cgeKerA_da a b t / a
private def cgeKerB_db (a b t : ℝ) : ℝ :=
  (t * Real.exp (-b * t) * b - (1 - Real.exp (-b * t))) / (a * b ^ 2) - cgeKerA_db a b t / a
private def cgeKerB_dadb (a b t : ℝ) : ℝ :=
  -(t * Real.exp (-b * t) * b - (1 - Real.exp (-b * t))) / (a ^ 2 * b ^ 2) +
    cgeKerA_db a b t / a ^ 2 - cgeKerA_dadb a b t / a

private lemma hasDerivAt_neg_mul_exp (a t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-u * t)) (-t * Real.exp (-a * t)) a :=
  (((hasDerivAt_id' a).fun_neg.mul_const t).exp).congr_deriv (by ring)

private lemma hasDerivAt_shift {f : ℝ → ℝ} {a f' : ℝ} (hf : HasDerivAt f f' a) :
    HasDerivAt (fun s : ℝ ↦ f (a + s)) f' 0 :=
  (hf.comp_of_eq 0 (((hasDerivAt_id' (0 : ℝ)).const_add a).congr_deriv (by ring))
    (add_zero a).symm).congr_deriv (mul_one _)

private lemma hasDerivAt_cgeKerA_left {a b t : ℝ} (hne : a ≠ b) :
    HasDerivAt (fun u ↦ cgeKerA u b t) (cgeKerA_da a b t) a := by
  refine (((hasDerivAt_neg_mul_exp a t).fun_sub (hasDerivAt_const a _)).fun_div
    ((hasDerivAt_const a b).fun_sub (hasDerivAt_id' a)) (sub_ne_zero.mpr hne.symm)).congr_deriv ?_
  dsimp only [cgeKerA_da]; field_simp [sub_ne_zero.mpr hne.symm]; ring

private lemma hasDerivAt_cgeKerA_right {a b t : ℝ} (hne : a ≠ b) :
    HasDerivAt (fun v ↦ cgeKerA a v t) (cgeKerA_db a b t) b := by
  refine (((hasDerivAt_const b _).fun_sub (hasDerivAt_neg_mul_exp b t)).fun_div
    ((hasDerivAt_id' b).fun_sub (hasDerivAt_const b a)) (sub_ne_zero.mpr hne.symm)).congr_deriv ?_
  dsimp only [cgeKerA_db]; field_simp [sub_ne_zero.mpr hne.symm]; ring

private lemma hasDerivAt_cgeKerA_db_left {a b t : ℝ} (hne : a ≠ b) :
    HasDerivAt (fun u ↦ cgeKerA_db u b t) (cgeKerA_dadb a b t) a := by
  have h1 := ((hasDerivAt_const a b).fun_sub (hasDerivAt_id' a)).const_mul (t * Real.exp (-b * t))
  have h2 := (hasDerivAt_neg_mul_exp a t).fun_sub (hasDerivAt_const a (Real.exp (-b * t)))
  have hden := ((hasDerivAt_const a b).fun_sub (hasDerivAt_id' a)).fun_pow 2
  refine ((h1.fun_sub h2).fun_div hden (pow_ne_zero 2 (sub_ne_zero.mpr hne.symm))).congr_deriv ?_
  dsimp only [cgeKerA_dadb]; field_simp [sub_ne_zero.mpr hne.symm]; ring

private lemma hasDerivAt_cgeKerB_left {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    HasDerivAt (fun u ↦ cgeKerB u b t) (cgeKerB_da a b t) a := by
  have h1 := (hasDerivAt_const a (1 - Real.exp (-b * t))).fun_div
    ((hasDerivAt_id' a).mul_const b) (mul_ne_zero ha hb)
  have h2 := (hasDerivAt_cgeKerA_left hne (t := t)).fun_div (hasDerivAt_id' a) ha
  refine (h1.fun_sub h2).congr_deriv ?_; dsimp only [cgeKerB_da]; field_simp [ha, hb]; ring

private lemma hasDerivAt_cgeKerB_right {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    HasDerivAt (fun v ↦ cgeKerB a v t) (cgeKerB_db a b t) b := by
  have h1 := ((hasDerivAt_const b (1 : ℝ)).fun_sub (hasDerivAt_neg_mul_exp b t)).fun_div
    ((hasDerivAt_id' b).const_mul a) (mul_ne_zero ha hb)
  refine (h1.fun_sub ((hasDerivAt_cgeKerA_right hne (t := t)).div_const a)).congr_deriv ?_
  dsimp only [cgeKerB_db]; field_simp [ha, hb]; ring

private lemma hasDerivAt_cgeKerB_db_left {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    HasDerivAt (fun u ↦ cgeKerB_db u b t) (cgeKerB_dadb a b t) a := by
  have h1 := (hasDerivAt_const a (t * Real.exp (-b * t) * b - (1 - Real.exp (-b * t)))).fun_div
    ((hasDerivAt_id' a).mul_const (b ^ 2)) (mul_ne_zero ha (pow_ne_zero 2 hb))
  have h2 := (hasDerivAt_cgeKerA_db_left hne (t := t)).fun_div (hasDerivAt_id' a) ha
  refine (h1.fun_sub h2).congr_deriv ?_; dsimp only [cgeKerB_dadb]; field_simp [ha, hb]; ring

private lemma cge_expectedProtein_eq_ker {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (hne : θ 2 ≠ θ 3)
    (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.expectedOutput θ x cgeObs t =
      Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
        θ 1 * (x 0 : ℝ) * cgeKerA (θ 2) (θ 3) (t : ℝ) +
        θ 0 * θ 1 * cgeKerB (θ 2) (θ 3) (t : ℝ) := by
  rw [cge_expectedProtein_eq_of_ne hθ hne x t]; dsimp only [cgeKerA, cgeKerB]
  field_simp [(hθ 2).ne', (hθ 3).ne', sub_ne_zero.mpr hne.symm]; ring

private lemma cge_pderiv_eq {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (hne : θ 2 ≠ θ 3) (i : Fin 4)
    (F : (Fin 4 → ℝ) → ℝ) (g : ℝ → ℝ) (d : ℝ)
    (hF : ∀ s : ℝ, (∀ m, 0 < (θ + s • (Pi.single i 1 : Fin 4 → ℝ)) m) →
      (θ + s • (Pi.single i 1 : Fin 4 → ℝ)) 2 ≠ (θ + s • (Pi.single i 1 : Fin 4 → ℝ)) 3 →
      F (θ + s • Pi.single i 1) = g s)
    (hd : HasDerivAt g d 0) : partialDeriv i F θ = d := by
  have hcont : Continuous fun s : ℝ ↦ θ + s • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpos : ∀ m : Fin 4,
      ∀ᶠ s : ℝ in 𝓝 0, 0 < (θ + s • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) m := fun m ↦
    ((continuous_apply m).comp hcont).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by simpa using hθ m))
  have hne' : ∀ᶠ s : ℝ in 𝓝 0,
      (θ + s • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) 2 ≠
        (θ + s • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) 3 :=
    ((((continuous_apply 2).comp hcont).sub
      ((continuous_apply 3).comp hcont)).continuousAt.eventually_ne
      (by simpa [sub_ne_zero] using hne)).mono fun s hs h ↦ hs (sub_eq_zero.mpr h)
  have hev : (fun s : ℝ ↦ F (θ + s • Pi.single i 1)) =ᶠ[𝓝 0] g :=
    ((eventually_all.mpr hpos).and hne').mono fun s hs ↦ hF s hs.1 hs.2
  rw [partialDeriv_apply, hev.deriv_eq, hd.deriv]

private lemma cge_firstOrder_ker_3 {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (hne : θ 2 ≠ θ 3)
    (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.firstOrderSensitivity 3 θ x cgeObs t =
      -(t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
        θ 1 * (x 0 : ℝ) * cgeKerA_db (θ 2) (θ 3) (t : ℝ) +
        θ 0 * θ 1 * cgeKerB_db (θ 2) (θ 3) (t : ℝ) := by
  rw [ReactionNetwork.firstOrderSensitivity_def]
  have hE := (hasDerivAt_shift (hasDerivAt_neg_mul_exp (θ 3) (t : ℝ))).mul_const (x 1 : ℝ)
  have hA := (hasDerivAt_shift (hasDerivAt_cgeKerA_right hne (t := (t : ℝ)))).const_mul
    (θ 1 * (x 0 : ℝ))
  have hB := (hasDerivAt_shift
    (hasDerivAt_cgeKerB_right (hθ 2).ne' (hθ 3).ne' hne (t := (t : ℝ)))).const_mul (θ 0 * θ 1)
  exact cge_pderiv_eq hθ hne 3 _
    (fun s ↦ Real.exp (-(θ 3 + s) * (t : ℝ)) * (x 1 : ℝ) +
      θ 1 * (x 0 : ℝ) * cgeKerA (θ 2) (θ 3 + s) (t : ℝ) +
      θ 0 * θ 1 * cgeKerB (θ 2) (θ 3 + s) (t : ℝ)) _
    (fun s hs1 hs2 ↦ by rw [cge_expectedProtein_eq_ker hs1 hs2 x t]; simp)
    (((hE.fun_add hA).fun_add hB).congr_deriv (by ring))

/-- Closed-form first-order parameter sensitivities of `cgeObs` in Example 5.1 whenever
$\theta > 0$ componentwise and $\theta_2 \ne \theta_3$. -/
theorem cge_firstOrderSensitivity_eq (j : Fin 4) {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m)
    (hne : θ 2 ≠ θ 3) (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.firstOrderSensitivity j θ x cgeObs t =
      match j with
      | 0 => θ 1 * ((1 - Real.exp (-θ 3 * (t : ℝ))) / (θ 2 * θ 3) -
          (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ))) / (θ 2 * (θ 3 - θ 2)))
      | 1 => (x 0 : ℝ) * ((Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ))) / (θ 3 - θ 2)) +
          θ 0 * ((1 - Real.exp (-θ 3 * (t : ℝ))) / (θ 2 * θ 3) -
            (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ))) / (θ 2 * (θ 3 - θ 2)))
      | 2 => θ 1 * (x 0 : ℝ) *
            ((-(t : ℝ) * Real.exp (-θ 2 * (t : ℝ)) * (θ 3 - θ 2) +
              (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) / (θ 3 - θ 2) ^ 2) +
          θ 0 * θ 1 * (-(1 - Real.exp (-θ 3 * (t : ℝ))) / (θ 2 ^ 2 * θ 3) +
            ((Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ))) / (θ 3 - θ 2)) / θ 2 ^ 2 -
            ((-(t : ℝ) * Real.exp (-θ 2 * (t : ℝ)) * (θ 3 - θ 2) +
              (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) /
                (θ 3 - θ 2) ^ 2) / θ 2)
      | 3 => -(t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
          θ 1 * (x 0 : ℝ) *
            (((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (θ 3 - θ 2) -
              (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) / (θ 3 - θ 2) ^ 2) +
          θ 0 * θ 1 * (((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * θ 3 -
              (1 - Real.exp (-θ 3 * (t : ℝ)))) / (θ 2 * θ 3 ^ 2) -
            (((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (θ 3 - θ 2) -
              (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) /
                (θ 3 - θ 2) ^ 2) / θ 2) := by
  revert j; refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [ReactionNetwork.firstOrderSensitivity_def]
    have h0 := cge_pderiv_eq hθ hne 0 (fun ξ ↦ cgeNet.expectedOutput ξ x cgeObs t)
      (fun s ↦ Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
        θ 1 * (x 0 : ℝ) * cgeKerA (θ 2) (θ 3) (t : ℝ) +
        (θ 0 + s) * θ 1 * cgeKerB (θ 2) (θ 3) (t : ℝ))
      (θ 1 * cgeKerB (θ 2) (θ 3) (t : ℝ))
      (fun s hs1 hs2 ↦ by rw [cge_expectedProtein_eq_ker hs1 hs2 x t]; simp)
      (((hasDerivAt_const (0 : ℝ) _).fun_add
        ((((hasDerivAt_id' (0 : ℝ)).const_add (θ 0)).mul_const (θ 1)).mul_const _)).congr_deriv
        (by ring))
    rw [h0]; simp only [cgeKerB, cgeKerA, div_div, mul_comm]
  · rw [ReactionNetwork.firstOrderSensitivity_def]
    have hd1 := (((hasDerivAt_id' (0 : ℝ)).const_add (θ 1)).mul_const (x 0 : ℝ)).mul_const
      (cgeKerA (θ 2) (θ 3) (t : ℝ))
    have hd2 := (((hasDerivAt_id' (0 : ℝ)).const_add (θ 1)).const_mul (θ 0)).mul_const
      (cgeKerB (θ 2) (θ 3) (t : ℝ))
    have h1 := cge_pderiv_eq hθ hne 1 (fun ξ ↦ cgeNet.expectedOutput ξ x cgeObs t)
      (fun s ↦ Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
        (θ 1 + s) * (x 0 : ℝ) * cgeKerA (θ 2) (θ 3) (t : ℝ) +
        θ 0 * (θ 1 + s) * cgeKerB (θ 2) (θ 3) (t : ℝ))
      ((x 0 : ℝ) * cgeKerA (θ 2) (θ 3) (t : ℝ) + θ 0 * cgeKerB (θ 2) (θ 3) (t : ℝ))
      (fun s hs1 hs2 ↦ by rw [cge_expectedProtein_eq_ker hs1 hs2 x t]; simp)
      ((((hasDerivAt_const (0 : ℝ) _).fun_add hd1).fun_add hd2).congr_deriv (by ring))
    rw [h1]; simp only [cgeKerB, cgeKerA, div_div, mul_comm]
  · rw [ReactionNetwork.firstOrderSensitivity_def]
    have hA := (hasDerivAt_shift (hasDerivAt_cgeKerA_left hne (t := (t : ℝ)))).const_mul
      (θ 1 * (x 0 : ℝ))
    have hB := (hasDerivAt_shift
      (hasDerivAt_cgeKerB_left (hθ 2).ne' (hθ 3).ne' hne (t := (t : ℝ)))).const_mul (θ 0 * θ 1)
    have h2 := cge_pderiv_eq hθ hne 2 (fun ξ ↦ cgeNet.expectedOutput ξ x cgeObs t)
      (fun s ↦ Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
        θ 1 * (x 0 : ℝ) * cgeKerA (θ 2 + s) (θ 3) (t : ℝ) +
        θ 0 * θ 1 * cgeKerB (θ 2 + s) (θ 3) (t : ℝ))
      (θ 1 * (x 0 : ℝ) * cgeKerA_da (θ 2) (θ 3) (t : ℝ) +
        θ 0 * θ 1 * cgeKerB_da (θ 2) (θ 3) (t : ℝ))
      (fun s hs1 hs2 ↦ by rw [cge_expectedProtein_eq_ker hs1 hs2 x t]; simp)
      ((((hasDerivAt_const (0 : ℝ) _).fun_add hA).fun_add hB).congr_deriv (by ring))
    rw [h2]; simp only [cgeKerB_da, cgeKerA_da, cgeKerA]
  · rw [cge_firstOrder_ker_3 hθ hne x t]; simp only [cgeKerB_db, cgeKerA_db]

/-- Closed-form second-order sensitivity $S_\theta^{(0,3)}(x, f, t)$ (panel `(1, 4)` in Figure 4)
for Example 5.1. -/
theorem cge_secondOrderSensitivity_03_eq {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (hne : θ 2 ≠ θ 3)
    (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.secondOrderSensitivity 0 3 θ x cgeObs t =
      θ 1 * (((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * θ 3 -
          (1 - Real.exp (-θ 3 * (t : ℝ)))) / (θ 2 * θ 3 ^ 2) -
        (((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (θ 3 - θ 2) -
          (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) / (θ 3 - θ 2) ^ 2) / θ 2) := by
  rw [ReactionNetwork.secondOrderSensitivity_eq_partialDeriv_first]
  have h := cge_pderiv_eq hθ hne 0 (fun ξ ↦ cgeNet.firstOrderSensitivity 3 ξ x cgeObs t)
    (fun s ↦ -(t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
      θ 1 * (x 0 : ℝ) * cgeKerA_db (θ 2) (θ 3) (t : ℝ) +
      (θ 0 + s) * θ 1 * cgeKerB_db (θ 2) (θ 3) (t : ℝ))
    (θ 1 * cgeKerB_db (θ 2) (θ 3) (t : ℝ))
    (fun s hs1 hs2 ↦ by rw [cge_firstOrder_ker_3 hs1 hs2 x t]; simp)
    (((hasDerivAt_const (0 : ℝ) _).fun_add
      ((((hasDerivAt_id' (0 : ℝ)).const_add (θ 0)).mul_const (θ 1)).mul_const _)).congr_deriv
      (by ring))
  rw [h]; simp only [cgeKerB_db, cgeKerA_db]

/-- Closed-form second-order sensitivity $S_\theta^{(1,3)}(x, f, t)$ (panel `(2, 4)` in Figure 4)
for Example 5.1. -/
theorem cge_secondOrderSensitivity_13_eq {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (hne : θ 2 ≠ θ 3)
    (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.secondOrderSensitivity 1 3 θ x cgeObs t =
      (x 0 : ℝ) * (((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (θ 3 - θ 2) -
          (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) / (θ 3 - θ 2) ^ 2) +
        θ 0 * (((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * θ 3 -
            (1 - Real.exp (-θ 3 * (t : ℝ)))) / (θ 2 * θ 3 ^ 2) -
          (((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (θ 3 - θ 2) -
            (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) /
              (θ 3 - θ 2) ^ 2) / θ 2) := by
  rw [ReactionNetwork.secondOrderSensitivity_eq_partialDeriv_first]
  have hd1 := (((hasDerivAt_id' (0 : ℝ)).const_add (θ 1)).mul_const (x 0 : ℝ)).mul_const
    (cgeKerA_db (θ 2) (θ 3) (t : ℝ))
  have hd2 := (((hasDerivAt_id' (0 : ℝ)).const_add (θ 1)).const_mul (θ 0)).mul_const
    (cgeKerB_db (θ 2) (θ 3) (t : ℝ))
  have h := cge_pderiv_eq hθ hne 1 (fun ξ ↦ cgeNet.firstOrderSensitivity 3 ξ x cgeObs t)
    (fun s ↦ -(t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
      (θ 1 + s) * (x 0 : ℝ) * cgeKerA_db (θ 2) (θ 3) (t : ℝ) +
      θ 0 * (θ 1 + s) * cgeKerB_db (θ 2) (θ 3) (t : ℝ))
    ((x 0 : ℝ) * cgeKerA_db (θ 2) (θ 3) (t : ℝ) + θ 0 * cgeKerB_db (θ 2) (θ 3) (t : ℝ))
    (fun s hs1 hs2 ↦ by rw [cge_firstOrder_ker_3 hs1 hs2 x t]; simp)
    ((((hasDerivAt_const (0 : ℝ) _).fun_add hd1).fun_add hd2).congr_deriv (by ring))
  rw [h]; simp only [cgeKerB_db, cgeKerA_db]

/-- Closed-form second-order sensitivity $S_\theta^{(2,3)}(x, f, t)$ (panel `(3, 4)` in Figure 4)
for Example 5.1. -/
theorem cge_secondOrderSensitivity_23_eq {θ : Fin 4 → ℝ} (hθ : ∀ m, 0 < θ m) (hne : θ 2 ≠ θ 3)
    (x : Fin 2 → ℕ) (t : ℝ≥0) :
    cgeNet.secondOrderSensitivity 2 3 θ x cgeObs t =
      θ 1 * (x 0 : ℝ) *
          (((t : ℝ) * (Real.exp (-θ 2 * (t : ℝ)) + Real.exp (-θ 3 * (t : ℝ))) * (θ 3 - θ 2) -
            2 * (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) / (θ 3 - θ 2) ^ 3) +
        θ 0 * θ 1 *
          (-((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * θ 3 - (1 - Real.exp (-θ 3 * (t : ℝ)))) /
              (θ 2 ^ 2 * θ 3 ^ 2) +
            (((t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (θ 3 - θ 2) -
              (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) /
                (θ 3 - θ 2) ^ 2) / θ 2 ^ 2 -
            (((t : ℝ) * (Real.exp (-θ 2 * (t : ℝ)) + Real.exp (-θ 3 * (t : ℝ))) * (θ 3 - θ 2) -
              2 * (Real.exp (-θ 2 * (t : ℝ)) - Real.exp (-θ 3 * (t : ℝ)))) /
                (θ 3 - θ 2) ^ 3) / θ 2) := by
  rw [ReactionNetwork.secondOrderSensitivity_eq_partialDeriv_first]
  have hA := (hasDerivAt_shift (hasDerivAt_cgeKerA_db_left hne (t := (t : ℝ)))).const_mul
    (θ 1 * (x 0 : ℝ))
  have hB := (hasDerivAt_shift
    (hasDerivAt_cgeKerB_db_left (hθ 2).ne' (hθ 3).ne' hne (t := (t : ℝ)))).const_mul (θ 0 * θ 1)
  have h := cge_pderiv_eq hθ hne 2 (fun ξ ↦ cgeNet.firstOrderSensitivity 3 ξ x cgeObs t)
    (fun s ↦ -(t : ℝ) * Real.exp (-θ 3 * (t : ℝ)) * (x 1 : ℝ) +
      θ 1 * (x 0 : ℝ) * cgeKerA_db (θ 2 + s) (θ 3) (t : ℝ) +
      θ 0 * θ 1 * cgeKerB_db (θ 2 + s) (θ 3) (t : ℝ))
    (θ 1 * (x 0 : ℝ) * cgeKerA_dadb (θ 2) (θ 3) (t : ℝ) +
      θ 0 * θ 1 * cgeKerB_dadb (θ 2) (θ 3) (t : ℝ))
    (fun s hs1 hs2 ↦ by rw [cge_firstOrder_ker_3 hs1 hs2 x t]; simp)
    ((((hasDerivAt_const (0 : ℝ) _).fun_add hA).fun_add hB).congr_deriv (by ring))
  rw [h]; simp only [cgeKerB_dadb, cgeKerA_dadb, cgeKerA_db]

end Papers.arxiv_2410_11471

end
