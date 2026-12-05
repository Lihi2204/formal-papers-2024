module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Shared Definitions, Semi-Norms, Cubes, Paraboloids, and Diminish of Oscillation

This module establishes the shared definitions and elementary analytical lemmas for
Héctor A. Chang-Lara, *A Visual Approach to the Regularity Theory for Fully Nonlinear Elliptic
Equations* (`arXiv:2401.14638v2`):

- Oscillation `osc` and Hölder / weighted Hölder / weighted `L^p` semi-norms in `ℝ≥0∞`
  (avoiding `sSup` totalization issues for unbounded functions).
- Axis-aligned open and closed cubes `openCube`, `closedCube` (`Q_ℓ(x₀)`, `\overline{Q_ℓ(x₀)}`).
- Concave paraboloids `paraboloid` (`φ_{y₀}^M`) and contact sets `contactSet` (`A_B^M`).
- Uniformly elliptic nonlinear operators `IsUniformlyEllipticOp` in terms of the canonical
  Pucci extremal operators `TauCeti.PDE.pucciMin` and `TauCeti.PDE.pucciMax`, together with
  unconditional producer and non-degenerate witness theorems (`isUniformlyEllipticOp_pucciMin`,
  `isUniformlyEllipticOp_pucciMax`, `isUniformlyEllipticOp_trace_mul`, and
  `isUniformlyEllipticOp_nondegenerate_witness`).
- Lemma 2.1 (`lem:dim_osc0`): characterization of Hölder continuity by diminish of oscillation.
- Lemma 2.2 (`lem:holder_weight`, `holder_weight_equiv`): equivalence of interior weighted Hölder
  semi-norms across inner radius ratios `μ ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix Topology
open MeasureTheory Metric Set TauCeti.PDE

/-! ### Oscillation in `ℝ≥0∞` -/

section Oscillation

variable {E : Type*}

/-- The oscillation `\mathrm{osc}_S u = \sup_{x, y \in S} |u(y) - u(x)|` in `ℝ≥0∞`. -/
noncomputable def osc (u : E → ℝ) (S : Set E) : ℝ≥0∞ :=
  ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal |u y - u x|

/-- Definitional unfolding of `osc`. -/
theorem osc_def (u : E → ℝ) (S : Set E) :
    osc u S = ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal |u y - u x| := by
  rw [osc]

/-- Pointwise bound by oscillation. -/
theorem ofReal_abs_sub_le_osc {u : E → ℝ} {S : Set E} {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ENNReal.ofReal |u y - u x| ≤ osc u S := by
  rw [osc_def]
  exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- Upper bound for `osc` from a uniform pairwise bound. -/
theorem osc_le_iff {u : E → ℝ} {S : Set E} {c : ℝ≥0∞} :
    osc u S ≤ c ↔ ∀ x ∈ S, ∀ y ∈ S, ENNReal.ofReal |u y - u x| ≤ c := by
  simp only [osc_def, iSup_le_iff]

/-- Monotonicity of oscillation in the set argument. -/
theorem osc_mono (u : E → ℝ) {S T : Set E} (hST : S ⊆ T) : osc u S ≤ osc u T :=
  osc_le_iff.2 fun _ hx _ hy => ofReal_abs_sub_le_osc (hST hx) (hST hy)

/-- Oscillation of a constant function is zero. -/
@[simp]
theorem osc_const (c : ℝ) (S : Set E) : osc (fun _ => c) S = 0 := by
  rw [← le_zero_iff, osc_le_iff]
  intro _ _ _ _
  simp

/-- Oscillation on the empty set is zero. -/
@[simp]
theorem osc_empty (u : E → ℝ) : osc u ∅ = 0 := by
  rw [← le_zero_iff, osc_le_iff]
  intro _ hx
  exact hx.elim

/-- Vertical translation leaves oscillation unchanged. -/
@[simp]
theorem osc_add_const (u : E → ℝ) (c : ℝ) (S : Set E) :
    osc (fun x => u x + c) S = osc u S := by
  simp only [osc_def, add_sub_add_right_eq_sub]

/-- Vertical translation by subtraction leaves oscillation unchanged. -/
@[simp]
theorem osc_sub_const (u : E → ℝ) (c : ℝ) (S : Set E) :
    osc (fun x => u x - c) S = osc u S := by
  simp only [osc_def, sub_sub_sub_cancel_right]

/-- Negation leaves oscillation unchanged. -/
@[simp]
theorem osc_neg (u : E → ℝ) (S : Set E) : osc (fun x => -u x) S = osc u S := by
  refine le_antisymm (osc_le_iff.2 fun x hx y hy => ?_) (osc_le_iff.2 fun x hx y hy => ?_)
  · have heq : |-u y - -u x| = |u x - u y| := by congr 1; ring
    rw [heq]
    exact ofReal_abs_sub_le_osc hy hx
  · have heq : |u y - u x| = |-u x - -u y| := by congr 1; ring
    rw [heq]
    exact ofReal_abs_sub_le_osc (u := fun z => -u z) hy hx

/-- Positive homogeneity of oscillation under scalar multiplication. -/
theorem osc_const_mul {c : ℝ} (hc : 0 ≤ c) (u : E → ℝ) (S : Set E) :
    osc (fun x => c * u x) S = ENNReal.ofReal c * osc u S := by
  simp only [osc_def]
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun hx => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun y => ?_
  rw [ENNReal.mul_iSup]

/-- Oscillation under composition with a map equals oscillation on the image. -/
theorem osc_comp {E' : Type*} (u : E' → ℝ) (f : E → E') (S : Set E) :
    osc (u ∘ f) S = osc u (f '' S) := by
  refine le_antisymm (osc_le_iff.2 fun x hx y hy => ?_) (osc_le_iff.2 fun a ha b hb => ?_)
  · exact ofReal_abs_sub_le_osc (u := u) (S := f '' S) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    exact ofReal_abs_sub_le_osc (u := u ∘ f) hx hy

/-- Oscillation vanishes if and only if the function is constant on `S`. -/
theorem osc_eq_zero_iff {u : E → ℝ} {S : Set E} :
    osc u S = 0 ↔ ∀ x ∈ S, ∀ y ∈ S, u y = u x := by
  rw [← le_zero_iff, osc_le_iff]
  constructor
  · intro h x hx y hy
    have h0 : |u y - u x| ≤ 0 := ENNReal.ofReal_eq_zero.1 (le_zero_iff.1 (h x hx y hy))
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  · intro h x hx y hy
    simp [h x hx y hy]

/-- Oscillation on `S` is bounded by `b - a` when `a ≤ u x ≤ b` on `S`. -/
theorem osc_le_of_bounds {u : E → ℝ} {S : Set E} {a b : ℝ}
    (hlo : ∀ x ∈ S, a ≤ u x) (hhi : ∀ x ∈ S, u x ≤ b) :
    osc u S ≤ ENNReal.ofReal (b - a) := by
  refine osc_le_iff.2 fun x hx y hy => ENNReal.ofReal_le_ofReal ?_
  rw [abs_le]
  constructor <;> linarith [hlo x hx, hhi x hx, hlo y hy, hhi y hy]

/-- Shifting a function with `osc u S ≤ ENNReal.ofReal M` (`0 ≤ M`) yields values in `[0, M]`. -/
theorem exists_shift_nonneg_le_of_osc_le {u : E → ℝ} {S : Set E} {M : ℝ} (hS : S.Nonempty)
    (hM : 0 ≤ M) (hosc : osc u S ≤ ENNReal.ofReal M) :
    ∃ m : ℝ, (∀ x ∈ S, 0 ≤ u x - m ∧ u x - m ≤ M) ∧
      ∀ ε > 0, ∃ x ∈ S, u x - m < ε := by
  have hbdd : BddBelow (u '' S) := by
    obtain ⟨x₀, hx₀⟩ := hS
    refine ⟨u x₀ - M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h := (ENNReal.ofReal_le_ofReal_iff hM).1 ((ofReal_abs_sub_le_osc hx₀ hy).trans hosc)
    linarith [(abs_le.1 h).1]
  refine ⟨sInf (u '' S), fun x hx => ⟨?_, ?_⟩, fun ε hε => ?_⟩
  · exact sub_nonneg.2 (csInf_le hbdd ⟨x, hx, rfl⟩)
  · rw [sub_le_iff_le_add]
    have hle : u x - M ≤ sInf (u '' S) := by
      refine le_csInf (hS.image u) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h := (ENNReal.ofReal_le_ofReal_iff hM).1 ((ofReal_abs_sub_le_osc hy hx).trans hosc)
      linarith [(abs_le.1 h).2]
    linarith
  · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (hS.image u) hε
    exact ⟨x, hx, by linarith⟩

/-- Affine image of an open ball in a normed space. -/
theorem image_affine_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ : V) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (fun z : V => r • z + x₀) '' ball 0 s = ball x₀ (r * s) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_of_pos_left hz hr
  · intro hy
    rw [mem_ball, dist_eq_norm] at hy
    refine ⟨r⁻¹ • (y - x₀), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      calc r⁻¹ * ‖y - x₀‖ < r⁻¹ * (r * s) := mul_lt_mul_of_pos_left hy (inv_pos.2 hr)
        _ = s := by field_simp [hr.ne']
    · simp [smul_smul, hr.ne']

/-- Oscillation of an affine rescaling `z ↦ u (r • z + x₀)` over `B_s`. -/
theorem osc_comp_affine_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : V → ℝ) (x₀ : V) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    osc (fun z => u (r • z + x₀)) (ball 0 s) = osc u (ball x₀ (r * s)) := by
  have h := osc_comp u (fun z : V => r • z + x₀) (ball 0 s)
  rw [image_affine_ball x₀ hr s] at h
  exact h

end Oscillation

/-! ### Lemma 2.1: Characterization of Hölder Continuity by Diminish of Oscillation -/

section DiminishOsc

variable {V : Type*} [NormedAddCommGroup V]

/-- **Lemma 2.1 (`lem:dim_osc0`)**: Geometric decay of oscillation
along radii `ρ^k` implies a Hölder modulus of continuity at the origin with exponent
`α = log (1 - θ) / log ρ` and constant `C = (1 - θ)⁻¹`. -/
theorem diminish_osc_holder_pow {ρ θ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {u : V → ℝ}
    (hstep : ∀ k : ℕ, osc u (ball 0 (ρ ^ (k + 1))) ≤
      ENNReal.ofReal (1 - θ) * osc u (ball 0 (ρ ^ k)))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    osc u (ball 0 r) ≤
      ENNReal.ofReal ((1 - θ)⁻¹ * r ^ (Real.log (1 - θ) / Real.log ρ)) * osc u (ball 0 1) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlogθ : Real.log (1 - θ) < 0 := Real.log_neg h1θ (by linarith)
  set α : ℝ := Real.log (1 - θ) / Real.log ρ with hα_def
  have hα_pos : 0 < α := div_pos_of_neg_of_neg hlogθ hlogρ
  have hpow : ∀ k : ℕ, osc u (ball 0 (ρ ^ k)) ≤
      ENNReal.ofReal ((1 - θ) ^ k) * osc u (ball 0 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc osc u (ball 0 (ρ ^ (k + 1)))
          ≤ ENNReal.ofReal (1 - θ) * osc u (ball 0 (ρ ^ k)) := hstep k
        _ ≤ ENNReal.ofReal (1 - θ) * (ENNReal.ofReal ((1 - θ) ^ k) * osc u (ball 0 1)) := by
            gcongr
        _ = ENNReal.ofReal ((1 - θ) ^ (k + 1)) * osc u (ball 0 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul h1θ.le, pow_succ']
  have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  have hdiv_nonneg : 0 ≤ Real.log r / Real.log ρ := div_nonneg_of_nonpos hlogr hlogρ.le
  set k : ℕ := ⌊Real.log r / Real.log ρ⌋₊
  have hk_le : (k : ℝ) ≤ Real.log r / Real.log ρ := Nat.floor_le hdiv_nonneg
  have hlt_k1 : Real.log r / Real.log ρ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_le_ρk : r ≤ ρ ^ k := by
    have h1 : (k : ℝ) * Real.log ρ ≥ Real.log r := (le_div_iff_of_neg hlogρ).1 hk_le
    calc r = Real.exp (Real.log r) := (Real.exp_log hr0).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log ρ) := Real.exp_le_exp.2 h1
      _ = ρ ^ k := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, mul_comm]
  have hρk1_lt_r : ρ ^ (k + 1) < r := by
    have h1 : Real.log r > ((k : ℝ) + 1) * Real.log ρ := (div_lt_iff_of_neg hlogρ).1 hlt_k1
    calc ρ ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log ρ) := by
          rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
            Real.rpow_def_of_pos hρ0, mul_comm]
      _ < Real.exp (Real.log r) := Real.exp_lt_exp.2 h1
      _ = r := Real.exp_log hr0
  have hρα : ρ ^ α = 1 - θ := by
    rw [Real.rpow_def_of_pos hρ0, hα_def, mul_div_cancel₀ _ hlogρ.ne, Real.exp_log h1θ]
  have hpow_eq : (1 - θ) ^ k = (1 - θ)⁻¹ * (ρ ^ (k + 1)) ^ α := by
    have h1 : (ρ ^ (k + 1)) ^ α = (1 - θ) ^ (k + 1) := by
      rw [← Real.rpow_natCast ρ (k + 1), ← Real.rpow_mul hρ0.le, mul_comm ((k + 1 : ℕ) : ℝ) α,
        Real.rpow_mul hρ0.le, hρα, Real.rpow_natCast]
    rw [h1, pow_succ', inv_mul_cancel_left₀ h1θ.ne']
  have hmono : osc u (ball 0 r) ≤ osc u (ball 0 (ρ ^ k)) :=
    osc_mono u (ball_subset_ball hr_le_ρk)
  calc osc u (ball 0 r)
      ≤ osc u (ball 0 (ρ ^ k)) := hmono
    _ ≤ ENNReal.ofReal ((1 - θ) ^ k) * osc u (ball 0 1) := hpow k
    _ ≤ ENNReal.ofReal ((1 - θ)⁻¹ * r ^ α) * osc u (ball 0 1) := by
        gcongr
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (pow_nonneg hρ0.le _) hρk1_lt_r.le hα_pos.le)
          (inv_nonneg.2 h1θ.le)

/-- **Lemma 2.1 (`lem:dim_osc0`)**: Characterization of Hölder continuity at the origin by
diminish of oscillation for all radii `r ∈ (0, 1]`. -/
theorem diminish_osc_holder {ρ θ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {u : V → ℝ}
    (hdim : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      osc u (ball 0 (ρ * r)) ≤ ENNReal.ofReal (1 - θ) * osc u (ball 0 r))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    osc u (ball 0 r) ≤
      ENNReal.ofReal ((1 - θ)⁻¹ * r ^ (Real.log (1 - θ) / Real.log ρ)) * osc u (ball 0 1) := by
  refine diminish_osc_holder_pow hρ0 hρ1 hθ0 hθ1 (fun k => ?_) hr0 hr1
  rw [pow_succ']
  exact hdim (ρ ^ k) ⟨pow_pos hρ0 k, pow_le_one₀ hρ0.le hρ1.le⟩

end DiminishOsc

/-! ### Hölder Semi-Norms and Interior Weighted Semi-Norms -/

section Seminorms

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The `α`-Hölder semi-norm `[u]_{C^{0,α}(S)} = \sup_{x, y \in S} \|u(y) - u(x)\| / \|y - x\|^α`
in `ℝ≥0∞`. -/
noncomputable def holderSeminorm (u : E → F) (α : ℝ) (S : Set E) : ℝ≥0∞ :=
  ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal (‖u y - u x‖ / ‖y - x‖ ^ α)

/-- Definitional unfolding of `holderSeminorm`. -/
theorem holderSeminorm_def (u : E → F) (α : ℝ) (S : Set E) :
    holderSeminorm u α S = ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal (‖u y - u x‖ / ‖y - x‖ ^ α) := by
  rw [holderSeminorm]

/-- Upper bound criterion for `holderSeminorm`. -/
theorem holderSeminorm_le_iff {u : E → F} {α : ℝ} {S : Set E} {c : ℝ≥0∞} :
    holderSeminorm u α S ≤ c ↔
      ∀ x ∈ S, ∀ y ∈ S, ENNReal.ofReal (‖u y - u x‖ / ‖y - x‖ ^ α) ≤ c := by
  simp only [holderSeminorm_def, iSup_le_iff]

/-- Pointwise bound from `holderSeminorm`. -/
theorem ofReal_norm_sub_div_le_holderSeminorm {u : E → F} {α : ℝ} {S : Set E} {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) :
    ENNReal.ofReal (‖u y - u x‖ / ‖y - x‖ ^ α) ≤ holderSeminorm u α S := by
  rw [holderSeminorm_def]
  exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- Monotonicity of `holderSeminorm` in the set argument. -/
theorem holderSeminorm_mono (u : E → F) (α : ℝ) {S T : Set E} (hST : S ⊆ T) :
    holderSeminorm u α S ≤ holderSeminorm u α T :=
  holderSeminorm_le_iff.2 fun _ hx _ hy =>
    ofReal_norm_sub_div_le_holderSeminorm (hST hx) (hST hy)

/-- The interior weighted Hölder semi-norm
`[u]_{C^{0,α}(Ω)}^{(β)} = \sup_{B_r(x₀) ⊆ Ω} r^β [u]_{C^{0,α}(B_{r/2}(x₀))}` in `ℝ≥0∞`. -/
noncomputable def weightedHolderSeminorm (u : E → F) (α β : ℝ) (Ω : Set E) : ℝ≥0∞ :=
  ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r) (_ : ball x₀ r ⊆ Ω),
    ENNReal.ofReal (r ^ β) * holderSeminorm u α (ball x₀ (r / 2))

/-- Definitional unfolding of `weightedHolderSeminorm`. -/
theorem weightedHolderSeminorm_def (u : E → F) (α β : ℝ) (Ω : Set E) :
    weightedHolderSeminorm u α β Ω =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r) (_ : ball x₀ r ⊆ Ω),
        ENNReal.ofReal (r ^ β) * holderSeminorm u α (ball x₀ (r / 2)) := by
  rw [weightedHolderSeminorm]

/-- Upper bound criterion for `weightedHolderSeminorm`. -/
theorem weightedHolderSeminorm_le_iff {u : E → F} {α β : ℝ} {Ω : Set E} {c : ℝ≥0∞} :
    weightedHolderSeminorm u α β Ω ≤ c ↔
      ∀ x₀ : E, ∀ r > 0, ball x₀ r ⊆ Ω →
        ENNReal.ofReal (r ^ β) * holderSeminorm u α (ball x₀ (r / 2)) ≤ c := by
  simp only [weightedHolderSeminorm_def, iSup_le_iff]

/-- Bound on a single ball from `weightedHolderSeminorm`. -/
theorem ball_le_weightedHolderSeminorm {u : E → F} {α β : ℝ} {Ω : Set E} {x₀ : E} {r : ℝ}
    (hr : 0 < r) (hsub : ball x₀ r ⊆ Ω) :
    ENNReal.ofReal (r ^ β) * holderSeminorm u α (ball x₀ (r / 2)) ≤
      weightedHolderSeminorm u α β Ω := by
  rw [weightedHolderSeminorm_def]
  exact le_iSup_of_le x₀ (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hsub le_rfl)))

/-- Monotonicity of `weightedHolderSeminorm` in the domain `Ω`. -/
theorem weightedHolderSeminorm_mono (u : E → F) (α β : ℝ) {Ω₁ Ω₂ : Set E} (h : Ω₁ ⊆ Ω₂) :
    weightedHolderSeminorm u α β Ω₁ ≤ weightedHolderSeminorm u α β Ω₂ :=
  weightedHolderSeminorm_le_iff.2 fun _ _ hr hsub =>
    ball_le_weightedHolderSeminorm hr (hsub.trans h)

private lemma weightedHolderSeminorm_radius_change_unif [NormedSpace ℝ E]
    {α β s t : ℝ} (hα0 : 0 < α)
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω : Set E) (u : E → F), ∀ x₀ : E, ∀ r > 0, ball x₀ r ⊆ Ω →
      ENNReal.ofReal (r ^ β) * holderSeminorm u α (ball x₀ (s * r)) ≤
        ENNReal.ofReal C *
          ⨆ (z : E) (ρ : ℝ) (_ : 0 < ρ) (_ : ball z ρ ⊆ Ω),
            ENNReal.ofReal (ρ ^ β) * holderSeminorm u α (ball z (t * ρ)) := by
  set N : ℕ := Nat.ceil (2 * s / (t * (1 - s))) + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have hstep : 2 * s / (N : ℝ) < t * (1 - s) := by
    have hlt : 2 * s / (t * (1 - s)) < (N : ℝ) := by
      have := Nat.le_ceil (2 * s / (t * (1 - s)))
      push_cast [N]
      linarith
    rw [div_lt_iff₀ hN_pos]
    calc 2 * s = (2 * s / (t * (1 - s))) * (t * (1 - s)) := by
          field_simp [ht0.ne', h1s.ne']
      _ < (N : ℝ) * (t * (1 - s)) := mul_lt_mul_of_pos_right hlt (mul_pos ht0 h1s)
      _ = t * (1 - s) * (N : ℝ) := by ring
  set C : ℝ := max 1 ((N : ℝ) * (1 - s) ^ (-β))
  refine ⟨C, le_max_left _ _, fun Ω u x₀ r hr hsub => ?_⟩
  set S : ℝ≥0∞ := ⨆ (z : E) (ρ : ℝ) (_ : 0 < ρ) (_ : ball z ρ ⊆ Ω),
    ENNReal.ofReal (ρ ^ β) * holderSeminorm u α (ball z (t * ρ))
  by_cases hS_top : S = ⊤
  · rw [hS_top, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (by linarith [le_max_left 1 ((N : ℝ) * (1 - s) ^ (-β))])).ne'
  rw [holderSeminorm_def, ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hx => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun y => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hy => ?_
  by_cases hxy : y = x
  · subst hxy
    simp
  have hdist_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hdist_lt : ‖y - x‖ < 2 * s * r := by
    rw [mem_ball, dist_eq_norm] at hx hy
    calc ‖y - x‖ = ‖(y - x₀) - (x - x₀)‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
      _ < s * r + s * r := add_lt_add hy hx
      _ = 2 * s * r := by ring
  let seg : Fin (N + 1) → E := fun i => x + ((i : ℝ) / (N : ℝ)) • (y - x)
  have hseg_mem : ∀ i : Fin (N + 1), seg i ∈ ball x₀ (s * r) := by
    intro i
    have hi0 : 0 ≤ (i : ℝ) / (N : ℝ) := by positivity
    have hi1 : (i : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      exact Nat.cast_le.2 (Nat.le_of_lt_succ i.isLt)
    have hconv := convex_ball x₀ (s * r) hx hy (sub_nonneg.2 hi1) hi0 (by ring)
    have heq : (1 - (i : ℝ) / (N : ℝ)) • x + ((i : ℝ) / (N : ℝ)) • y = seg i := by
      simp only [seg, smul_sub, sub_smul, one_smul]
      abel
    rwa [heq] at hconv
  set ρ : ℝ := (1 - s) * r
  have hρ_pos : 0 < ρ := mul_pos h1s hr
  have hball_sub : ∀ i : Fin N, ball (seg i.castSucc) ρ ⊆ Ω := by
    intro i z hz
    apply hsub
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hsi := hseg_mem i.castSucc
    rw [mem_ball, dist_eq_norm] at hsi
    calc ‖z - x₀‖ = ‖(z - seg i.castSucc) + (seg i.castSucc - x₀)‖ := by abel_nf
      _ ≤ ‖z - seg i.castSucc‖ + ‖seg i.castSucc - x₀‖ := norm_add_le _ _
      _ < (1 - s) * r + s * r := add_lt_add hz hsi
      _ = r := by ring
  have hstep_norm : ∀ i : Fin N,
      seg i.succ - seg i.castSucc = ((N : ℝ)⁻¹) • (y - x) := by
    intro i
    simp only [seg, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [add_div, add_smul, one_div]
    abel
  have hstep_mem : ∀ i : Fin N, seg i.succ ∈ ball (seg i.castSucc) (t * ρ) := by
    intro i
    rw [mem_ball, dist_eq_norm, hstep_norm i, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le)]
    calc (N : ℝ)⁻¹ * ‖y - x‖ < (N : ℝ)⁻¹ * (2 * s * r) :=
          mul_lt_mul_of_pos_left hdist_lt (inv_pos.2 hN_pos)
      _ = (2 * s / (N : ℝ)) * r := by ring
      _ < (t * (1 - s)) * r := mul_lt_mul_of_pos_right hstep hr
      _ = t * ρ := by ring
  have htri : ‖u y - u x‖ ≤ ∑ i : Fin N, ‖u (seg i.succ) - u (seg i.castSucc)‖ := by
    have htele : u y - u x = ∑ i : Fin N, (u (seg i.succ) - u (seg i.castSucc)) := by
      have hsum : ∀ (m : ℕ) (f : Fin (m + 1) → F),
          ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
        intro m
        induction m with
        | zero => intro f; simp
        | succ m ih =>
          intro f
          rw [Fin.sum_univ_castSucc]
          have hih := ih (fun j => f j.castSucc)
          simp only [Fin.castSucc_succ] at hih
          rw [hih]
          simp only [Fin.succ_last, Fin.castSucc_zero]
          abel
      have h0 : seg 0 = x := by simp [seg]
      have hN : seg (Fin.last N) = y := by
        simp [seg, hN_pos.ne']
      rw [hsum N (fun i => u (seg i)), h0, hN]
    rw [htele]
    exact norm_sum_le _ _
  have hstep_bound : ∀ i : Fin N,
      ENNReal.ofReal (r ^ β) *
        ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖y - x‖ ^ α) ≤
      ENNReal.ofReal ((1 - s) ^ (-β)) * S := by
    intro i
    have hS_i : ENNReal.ofReal (ρ ^ β) *
        holderSeminorm u α (ball (seg i.castSucc) (t * ρ)) ≤ S :=
      le_iSup_of_le (seg i.castSucc)
        (le_iSup_of_le ρ (le_iSup_of_le hρ_pos (le_iSup_of_le (hball_sub i) le_rfl)))
    have hpt := ofReal_norm_sub_div_le_holderSeminorm (u := u) (α := α)
      (mem_ball_self (mul_pos ht0 hρ_pos)) (hstep_mem i)
    have hnorm_step : ‖seg i.succ - seg i.castSucc‖ = (N : ℝ)⁻¹ * ‖y - x‖ := by
      rw [hstep_norm i, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le)]
    have hle_div : ‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖y - x‖ ^ α ≤
        ‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖seg i.succ - seg i.castSucc‖ ^ α := by
      rw [hnorm_step, Real.mul_rpow (inv_nonneg.2 hN_pos.le) (norm_nonneg _)]
      have hinv_le : (N : ℝ)⁻¹ ^ α ≤ 1 := by
        refine Real.rpow_le_one (inv_nonneg.2 hN_pos.le) ?_ hα0.le
        rw [inv_le_one₀ hN_pos]
        exact Nat.one_le_cast.2 (Nat.succ_pos _)
      have hdenom_pos : 0 < (N : ℝ)⁻¹ ^ α * ‖y - x‖ ^ α :=
        mul_pos (Real.rpow_pos_of_pos (inv_pos.2 hN_pos) α) (Real.rpow_pos_of_pos hdist_pos α)
      exact div_le_div_of_nonneg_left (norm_nonneg _) hdenom_pos
        (by nlinarith [Real.rpow_pos_of_pos hdist_pos α])
    have hr_eq : r ^ β = (1 - s) ^ (-β) * ρ ^ β := by
      rw [show ρ = (1 - s) * r from rfl, Real.mul_rpow h1s.le hr.le, ← mul_assoc,
        ← Real.rpow_add h1s, neg_add_cancel, Real.rpow_zero, one_mul]
    calc ENNReal.ofReal (r ^ β) *
            ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖y - x‖ ^ α)
        ≤ ENNReal.ofReal (r ^ β) *
            ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ /
              ‖seg i.succ - seg i.castSucc‖ ^ α) := by gcongr
      _ ≤ ENNReal.ofReal (r ^ β) *
            holderSeminorm u α (ball (seg i.castSucc) (t * ρ)) := by gcongr
      _ = ENNReal.ofReal ((1 - s) ^ (-β)) *
            (ENNReal.ofReal (ρ ^ β) *
              holderSeminorm u α (ball (seg i.castSucc) (t * ρ))) := by
          rw [hr_eq, ENNReal.ofReal_mul (Real.rpow_nonneg h1s.le _), mul_assoc]
      _ ≤ ENNReal.ofReal ((1 - s) ^ (-β)) * S := by gcongr
  calc ENNReal.ofReal (r ^ β) * ENNReal.ofReal (‖u y - u x‖ / ‖y - x‖ ^ α)
      ≤ ENNReal.ofReal (r ^ β) *
          ENNReal.ofReal ((∑ i : Fin N, ‖u (seg i.succ) - u (seg i.castSucc)‖) /
            ‖y - x‖ ^ α) := by
        gcongr
    _ = ENNReal.ofReal (r ^ β) *
          ∑ i : Fin N, ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ /
            ‖y - x‖ ^ α) := by
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    _ = ∑ i : Fin N, ENNReal.ofReal (r ^ β) *
          ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖y - x‖ ^ α) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal ((1 - s) ^ (-β)) * S :=
        Finset.sum_le_sum fun i _ => hstep_bound i
    _ = ENNReal.ofReal ((N : ℝ) * (1 - s) ^ (-β)) * S := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal C * S := by
        gcongr
        exact le_max_right _ _

/-- Line-segment subdivision lemma: bounding `r^β [u]_{C^{0,α}(B_{s r}(x₀))}` (for `0 < s < 1`)
by `sup_{B_ρ(z) ⊆ Ω} ρ^β [u]_{C^{0,α}(B_{t ρ}(z))}` (for `0 < t`). -/
theorem weightedHolderSeminorm_radius_change [NormedSpace ℝ E]
    (u : E → F) {α β s t : ℝ} (hα0 : 0 < α)
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (Ω : Set E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x₀ : E, ∀ r > 0, ball x₀ r ⊆ Ω →
      ENNReal.ofReal (r ^ β) * holderSeminorm u α (ball x₀ (s * r)) ≤
        ENNReal.ofReal C *
          ⨆ (z : E) (ρ : ℝ) (_ : 0 < ρ) (_ : ball z ρ ⊆ Ω),
            ENNReal.ofReal (ρ ^ β) * holderSeminorm u α (ball z (t * ρ)) :=
  let ⟨C, hC1, hC⟩ := weightedHolderSeminorm_radius_change_unif hα0 hs0 hs1 ht0
  ⟨C, hC1, hC Ω u⟩

/-- **Lemma 2.2 (`lem:holder_weight`)**: For `α > 0` and `μ ∈ (0, 1)`, there exists `C ≥ 1`
(independent of `Ω` and `u`) such that the weighted Hölder semi-norm with inner ratio `μ` is
equivalent to `weightedHolderSeminorm u α α Ω`. -/
theorem holder_weight_equiv [NormedSpace ℝ E] {α μ : ℝ} (hα0 : 0 < α)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω : Set E) (u : E → F),
      ENNReal.ofReal C⁻¹ * weightedHolderSeminorm u α α Ω ≤
        (⨆ (x : E) (ρ : ℝ) (_ : 0 < ρ) (_ : ball x ρ ⊆ Ω),
          ENNReal.ofReal (ρ ^ α) * holderSeminorm u α (ball x (μ * ρ))) ∧
      (⨆ (x : E) (ρ : ℝ) (_ : 0 < ρ) (_ : ball x ρ ⊆ Ω),
        ENNReal.ofReal (ρ ^ α) * holderSeminorm u α (ball x (μ * ρ))) ≤
        ENNReal.ofReal C * weightedHolderSeminorm u α α Ω := by
  obtain ⟨C₁, hC₁1, h₁⟩ :=
    weightedHolderSeminorm_radius_change_unif (E := E) (F := F) (β := α) (s := 1 / 2)
      hα0 (by norm_num) (by norm_num) hμ0
  obtain ⟨C₂, hC₂1, h₂⟩ :=
    weightedHolderSeminorm_radius_change_unif (E := E) (F := F) (β := α)
      hα0 hμ0 hμ1 (by norm_num : (0 : ℝ) < 1 / 2)
  set C : ℝ := max C₁ C₂
  have hC1 : 1 ≤ C := le_max_of_le_left hC₁1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hC1, fun Ω u => ?_⟩
  set Sμ : ℝ≥0∞ := ⨆ (x : E) (ρ : ℝ) (_ : 0 < ρ) (_ : ball x ρ ⊆ Ω),
    ENNReal.ofReal (ρ ^ α) * holderSeminorm u α (ball x (μ * ρ))
  have hright : Sμ ≤ ENNReal.ofReal C * weightedHolderSeminorm u α α Ω := by
    refine iSup_le fun x => iSup_le fun ρ => iSup_le fun hρ => iSup_le fun hsub => ?_
    have hstep := h₂ Ω u x ρ hρ hsub
    have heq : (⨆ (z : E) (r : ℝ) (_ : 0 < r) (_ : ball z r ⊆ Ω),
          ENNReal.ofReal (r ^ α) * holderSeminorm u α (ball z (1 / 2 * r))) =
        weightedHolderSeminorm u α α Ω := by
      rw [weightedHolderSeminorm_def]
      refine iSup_congr fun z => iSup_congr fun r => iSup_congr fun _ =>
        iSup_congr fun _ => ?_
      rw [show (1 / 2 : ℝ) * r = r / 2 by ring]
    rw [heq] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_max_right C₁ C₂)) zero_le)
  have hleft_mul : weightedHolderSeminorm u α α Ω ≤ ENNReal.ofReal C * Sμ := by
    refine weightedHolderSeminorm_le_iff.2 fun x₀ r hr hsub => ?_
    have hstep := h₁ Ω u x₀ r hr hsub
    rw [show (1 / 2 : ℝ) * r = r / 2 by ring] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_max_left C₁ C₂)) zero_le)
  have hleft : ENNReal.ofReal C⁻¹ * weightedHolderSeminorm u α α Ω ≤ Sμ := by
    calc ENNReal.ofReal C⁻¹ * weightedHolderSeminorm u α α Ω
        ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * Sμ) := by gcongr
      _ = (ENNReal.ofReal C⁻¹ * ENNReal.ofReal C) * Sμ := (mul_assoc _ _ _).symm
      _ = 1 * Sμ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hC_pos.le), inv_mul_cancel₀ hC_pos.ne',
            ENNReal.ofReal_one]
      _ = Sμ := one_mul Sμ
  exact ⟨hleft, hright⟩

/-- The interior weighted `L^p` semi-norm
`\|f\|_{L^p(Ω)}^{(β)} = \sup_{B_r(x₀) ⊆ Ω} r^β \|f\|_{L^p(B_{r/2}(x₀))}` in `ℝ≥0∞`. -/
noncomputable def weightedLpNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) (p β : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r) (_ : ball x₀ r ⊆ Ω),
    ENNReal.ofReal (r ^ β) * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ (r / 2)))

/-- Definitional unfolding of `weightedLpNorm`. -/
theorem weightedLpNorm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) (p β : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    weightedLpNorm f p β Ω =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r) (_ : ball x₀ r ⊆ Ω),
        ENNReal.ofReal (r ^ β) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ (r / 2))) := by
  rw [weightedLpNorm]

/-- Bound on a single ball from `weightedLpNorm`. -/
theorem ball_le_weightedLpNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F} {p β : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hsub : ball x₀ r ⊆ Ω) :
    ENNReal.ofReal (r ^ β) * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ (r / 2))) ≤
      weightedLpNorm f p β Ω := by
  rw [weightedLpNorm_def]
  exact le_iSup_of_le x₀ (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hsub le_rfl)))

/-- Monotonicity of `weightedLpNorm` in the domain `Ω`. -/
theorem weightedLpNorm_mono {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) (p β : ℝ)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (h : Ω₁ ⊆ Ω₂) :
    weightedLpNorm f p β Ω₁ ≤ weightedLpNorm f p β Ω₂ := by
  simp only [weightedLpNorm_def, iSup_le_iff]
  intro x₀ r hr hsub
  exact ball_le_weightedLpNorm hr (hsub.trans h)

/-- The interior weighted `L^p` semi-norm for `p ∈ [1, ∞]` (`p : ℝ≥0∞`). -/
noncomputable def weightedLpNormENN {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (p : ℝ≥0∞) (β : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r) (_ : ball x₀ r ⊆ Ω),
    ENNReal.ofReal (r ^ β) * eLpNorm f p (volume.restrict (ball x₀ (r / 2)))

/-- Definitional unfolding of `weightedLpNormENN`. -/
theorem weightedLpNormENN_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (p : ℝ≥0∞) (β : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    weightedLpNormENN f p β Ω =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r) (_ : ball x₀ r ⊆ Ω),
        ENNReal.ofReal (r ^ β) * eLpNorm f p (volume.restrict (ball x₀ (r / 2))) := by
  rw [weightedLpNormENN]

/-- Bound on a single ball from `weightedLpNormENN`. -/
theorem ball_le_weightedLpNormENN {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    {p : ℝ≥0∞} {β : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hsub : ball x₀ r ⊆ Ω) :
    ENNReal.ofReal (r ^ β) * eLpNorm f p (volume.restrict (ball x₀ (r / 2))) ≤
      weightedLpNormENN f p β Ω := by
  rw [weightedLpNormENN_def]
  exact le_iSup_of_le x₀ (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hsub le_rfl)))

/-- Monotonicity of `weightedLpNormENN` in the domain `Ω`. -/
theorem weightedLpNormENN_mono {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) (p : ℝ≥0∞) (β : ℝ)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (h : Ω₁ ⊆ Ω₂) :
    weightedLpNormENN f p β Ω₁ ≤ weightedLpNormENN f p β Ω₂ := by
  simp only [weightedLpNormENN_def, iSup_le_iff]
  intro x₀ r hr hsub
  exact ball_le_weightedLpNormENN hr (hsub.trans h)

/-- Compatibility of `weightedLpNormENN` at finite exponent `ENNReal.ofReal p` with
`weightedLpNorm`. -/
@[simp]
theorem weightedLpNormENN_ofReal {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) (p β : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    weightedLpNormENN f (ENNReal.ofReal p) β Ω = weightedLpNorm f p β Ω := by
  rw [weightedLpNormENN_def, weightedLpNorm_def]

end Seminorms

/-! ### Axis-Aligned Cubes in `ℝ^n` -/

section Cubes

variable {n : ℕ}

/-- Open cube `Q_ℓ(x₀) = \prod_{i=1}^n ((x₀)_i - ℓ/2, (x₀)_i + ℓ/2)` in
`EuclideanSpace ℝ (Fin n)`. -/
def openCube (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, |x.ofLp i - x₀.ofLp i| < ℓ / 2}

/-- Closed cube `\overline{Q_ℓ(x₀)} = \prod_{i=1}^n [(x₀)_i - ℓ/2, (x₀)_i + ℓ/2]`. -/
def closedCube (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, |x.ofLp i - x₀.ofLp i| ≤ ℓ / 2}

/-- Membership characterization for `openCube`. -/
@[simp]
theorem mem_openCube_iff {x₀ x : EuclideanSpace ℝ (Fin n)} {ℓ : ℝ} :
    x ∈ openCube x₀ ℓ ↔ ∀ i : Fin n, |x.ofLp i - x₀.ofLp i| < ℓ / 2 :=
  Iff.rfl

/-- Membership characterization for `closedCube`. -/
@[simp]
theorem mem_closedCube_iff {x₀ x : EuclideanSpace ℝ (Fin n)} {ℓ : ℝ} :
    x ∈ closedCube x₀ ℓ ↔ ∀ i : Fin n, |x.ofLp i - x₀.ofLp i| ≤ ℓ / 2 :=
  Iff.rfl

/-- The open cube is open. -/
theorem isOpen_openCube (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) :
    IsOpen (openCube x₀ ℓ) := by
  have heq : openCube x₀ ℓ = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) |
      |x.ofLp i - x₀.ofLp i| < ℓ / 2} := by ext x; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  exact isOpen_lt ((EuclideanSpace.proj i).continuous.sub continuous_const).abs continuous_const

/-- The closed cube is closed. -/
theorem isClosed_closedCube (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) :
    IsClosed (closedCube x₀ ℓ) := by
  have heq : closedCube x₀ ℓ = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) |
      |x.ofLp i - x₀.ofLp i| ≤ ℓ / 2} := by ext x; simp
  rw [heq]
  refine isClosed_iInter fun i => ?_
  exact isClosed_le ((EuclideanSpace.proj i).continuous.sub continuous_const).abs continuous_const

/-- `openCube x₀ ℓ` is contained in `closedCube x₀ ℓ`. -/
theorem openCube_subset_closedCube (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) :
    openCube x₀ ℓ ⊆ closedCube x₀ ℓ :=
  fun _ hx i => (hx i).le

/-- The Euclidean ball `B_{ℓ/2}(x₀)` is contained in `Q_ℓ(x₀)`. -/
theorem ball_subset_openCube (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) :
    ball x₀ (ℓ / 2) ⊆ openCube x₀ ℓ := by
  intro x hx i
  rw [mem_ball, dist_eq_norm] at hx
  calc |x.ofLp i - x₀.ofLp i| = ‖(x - x₀).ofLp i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) i
    _ < ℓ / 2 := hx

/-- The closed cube `\overline{Q_ℓ(x₀)}` is contained in the closed ball of radius `ℓ √n / 2`. -/
theorem closedCube_subset_closedBall (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    closedCube x₀ ℓ ⊆ closedBall x₀ (ℓ * Real.sqrt n / 2) := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin n, ‖(x - x₀).ofLp i‖ ^ 2 ≤ (ℓ * Real.sqrt n / 2) ^ 2 := by
    calc ∑ i : Fin n, ‖(x - x₀).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, (ℓ / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          have hi : |(x - x₀).ofLp i| ≤ ℓ / 2 := hx i
          exact sq_le_sq' (by linarith [abs_nonneg ((x - x₀).ofLp i)]) hi
      _ = (n : ℝ) * (ℓ / 2) ^ 2 := by simp
      _ = (ℓ * Real.sqrt n / 2) ^ 2 := by
          symm
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩

/-- The closed cube `\overline{Q_ℓ(x₀)}` is compact. -/
theorem isCompact_closedCube (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    IsCompact (closedCube x₀ ℓ) :=
  (isCompact_closedBall x₀ (ℓ * Real.sqrt n / 2)).of_isClosed_subset
    (isClosed_closedCube x₀ ℓ) (closedCube_subset_closedBall x₀ hℓ)

/-- Volume of an open cube `Q_ℓ(x₀)` equals `ℓ^n`. -/
theorem volume_openCube (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    volume (openCube x₀ ℓ) = ENNReal.ofReal (ℓ ^ n) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (ι := Fin n)
  have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹'
      Set.univ.pi (fun i : Fin n => Set.Ioo (x₀.ofLp i - ℓ / 2) (x₀.ofLp i + ℓ / 2)) =
      openCube x₀ ℓ := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_Ioo, mem_openCube_iff, abs_lt]
    constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]
  rw [← hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ioo, add_sub_sub_cancel, add_halves, Finset.prod_const, Finset.card_fin]
  rw [ENNReal.ofReal_pow hℓ]

/-- Volume of a closed cube `\overline{Q_ℓ(x₀)}` equals `ℓ^n`. -/
theorem volume_closedCube (x₀ : EuclideanSpace ℝ (Fin n)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    volume (closedCube x₀ ℓ) = ENNReal.ofReal (ℓ ^ n) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (ι := Fin n)
  have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹'
      Set.univ.pi (fun i : Fin n => Set.Icc (x₀.ofLp i - ℓ / 2) (x₀.ofLp i + ℓ / 2)) =
      closedCube x₀ ℓ := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_Icc, mem_closedCube_iff, abs_le]
    constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]
  rw [← hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, add_sub_sub_cancel, add_halves, Finset.prod_const, Finset.card_fin]
  rw [ENNReal.ofReal_pow hℓ]

end Cubes

/-! ### Concave Paraboloids, Contact Sets, and Uniformly Elliptic Operators -/

section ParaboloidsAndEllipticity

variable {n : ℕ}

/-- The concave paraboloid `\varphi_{y₀}^M(x) = -\frac{M}{2} |x - y₀|^2`. -/
noncomputable def paraboloid (M : ℝ) (y₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(M / 2) * ‖x - y₀‖ ^ 2

/-- Definitional unfolding of `paraboloid`. -/
theorem paraboloid_def (M : ℝ) (y₀ x : EuclideanSpace ℝ (Fin n)) :
    paraboloid M y₀ x = -(M / 2) * ‖x - y₀‖ ^ 2 := by
  rw [paraboloid]

/-- `paraboloid M y₀` is smooth (`C^∞`). -/
theorem contDiff_paraboloid (M : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (paraboloid M y₀) := by
  have heq : paraboloid M y₀ = fun x => -(M / 2) * ‖x - y₀‖ ^ 2 := funext (paraboloid_def M y₀)
  rw [heq]
  exact contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

/-- The gradient of `paraboloid M y₀` at `x` is `-M • (x - y₀)`. -/
theorem hasGradientAt_paraboloid (M : ℝ) (y₀ x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (paraboloid M y₀) (-M • (x - y₀)) x := by
  have heq : paraboloid M y₀ = fun z => -(M / 2) * ‖z - y₀‖ ^ 2 := funext (paraboloid_def M y₀)
  rw [heq]
  have h1 :
      HasGradientAt (fun z => -(M / 2) * ‖z - y₀‖ ^ 2)
        (-(M / 2) • ((2 : ℝ) • (x - y₀))) x := by
    have h0 := (TauCeti.hasGradientAt_norm_sq_sub y₀ x).hasFDerivAt.const_mul (-(M / 2))
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [map_smul] using h0
  rwa [show (-M : ℝ) • (x - y₀) = -(M / 2) • ((2 : ℝ) • (x - y₀)) by
    rw [smul_smul]; congr 1; ring]

/-- The coordinate Hessian matrix of `paraboloid M y₀` at `x` is `-M • 1`. -/
theorem hessianMatrix_paraboloid (M : ℝ) (y₀ x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (paraboloid M y₀) x = (-M) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hfderiv : fderiv ℝ (paraboloid M y₀) =
      fun z => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (-M • (z - y₀)) := by
    ext z v
    rw [(hasGradientAt_paraboloid M y₀ z).hasFDerivAt.fderiv]
  have haff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (-M) • (z - y₀))
      ((-M) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    ((hasFDerivAt_id x).sub_const y₀).const_smul (-M)
  have h2 : HasFDerivAt (fderiv ℝ (paraboloid M y₀))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        ((-M) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x := by
    rw [hfderiv]
    exact (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt.comp x haff
  ext i j
  rw [hessianMatrix_apply, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change ⟪(-M) • EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = _
  rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left]
  simp

/-- Lower contact set `A_B^M = ⋃_{y₀ ∈ B} \mathrm{argmin}_{B_1} (u - \varphi_{y₀}^M)`. -/
def contactSet (u : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ y₀ ∈ B, {x ∈ ball 0 1 | ∀ z ∈ ball 0 1, u x - paraboloid M y₀ x ≤ u z - paraboloid M y₀ z}

/-- Membership characterization for `contactSet`. -/
@[simp]
theorem mem_contactSet_iff {u : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ contactSet u M B ↔
      ∃ y₀ ∈ B, x ∈ ball 0 1 ∧ ∀ z ∈ ball 0 1,
        u x - paraboloid M y₀ x ≤ u z - paraboloid M y₀ z := by
  simp only [contactSet, mem_iUnion, mem_ofPred_eq, exists_prop]

/-- A nonlinear operator `F(M, x)` is uniformly elliptic with constants `lam ≤ Lam` on `Ω`
in the sense of Eq. (3.3) (`main.tex:675–678`, `\label{eq:ellip}`). -/
def IsUniformlyEllipticOp (F : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam Lam : ℝ) : Prop :=
  ∀ M N : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → N.IsSymm → ∀ x ∈ Ω,
    pucciMin lam Lam (M - N) ≤ F M x - F N x ∧ F M x - F N x ≤ pucciMax lam Lam (M - N)

/-- Definitional unfolding of `IsUniformlyEllipticOp`. -/
theorem isUniformlyEllipticOp_def (F : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam Lam : ℝ) :
    IsUniformlyEllipticOp F Ω lam Lam ↔
      ∀ M N : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → N.IsSymm → ∀ x ∈ Ω,
        pucciMin lam Lam (M - N) ≤ F M x - F N x ∧ F M x - F N x ≤ pucciMax lam Lam (M - N) :=
  Iff.rfl

/-- The minimal Pucci extremal operator `pucciMin lam Lam` is uniformly elliptic with constants
`lam ≤ Lam` on any domain `Ω`. -/
theorem isUniformlyEllipticOp_pucciMin {lam Lam : ℝ} (hlamLam : lam ≤ Lam)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyEllipticOp (fun M _ => pucciMin lam Lam M) Ω lam Lam := by
  rw [isUniformlyEllipticOp_def]
  intro M N _ _ _ _
  exact ⟨pucciMin_sub_le_pucciMin_sub_pucciMin hlamLam M N,
    pucciMin_sub_pucciMin_le_pucciMax_sub hlamLam M N⟩

/-- The maximal Pucci extremal operator `pucciMax lam Lam` is uniformly elliptic with constants
`lam ≤ Lam` on any domain `Ω`. -/
theorem isUniformlyEllipticOp_pucciMax {lam Lam : ℝ} (hlamLam : lam ≤ Lam)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyEllipticOp (fun M _ => pucciMax lam Lam M) Ω lam Lam := by
  rw [isUniformlyEllipticOp_def]
  intro M N _ _ _ _
  exact ⟨pucciMin_sub_le_pucciMax_sub_pucciMax hlamLam M N,
    pucciMax_sub_pucciMax_le_pucciMax_sub hlamLam M N⟩

/-- Any linear operator `(M, x) ↦ (A x * M).trace` whose coefficient matrix satisfies
`A x ∈ pucciAdmissibleSet (Fin n) lam Lam` for every `x ∈ Ω` is uniformly elliptic on `Ω`. -/
theorem isUniformlyEllipticOp_trace_mul {lam Lam : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ x ∈ Ω, A x ∈ pucciAdmissibleSet (Fin n) lam Lam) :
    IsUniformlyEllipticOp (fun M x => (A x * M).trace) Ω lam Lam := by
  rw [isUniformlyEllipticOp_def]
  intro M N _ _ x hx
  have hsub : (A x * M).trace - (A x * N).trace = (A x * (M - N)).trace := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub]
  rw [hsub]
  exact ⟨pucciMin_le_trace_mul (hA x hx) (M - N), trace_mul_le_pucciMax (hA x hx) (M - N)⟩

/-- Non-degenerate joint witness showing that `IsUniformlyEllipticOp` holds for the
variable-coefficient operator `(M, x) ↦ (1 + ‖x‖ ^ 2 / 2) * M.trace` on `ball 0 1 ⊆ ℝ²` with
constants `0 < 1 ≤ 2` and non-constant `C²` function `u x = ‖x‖ ^ 2`. -/
theorem isUniformlyEllipticOp_nondegenerate_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let F : Matrix (Fin 2) (Fin 2) ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun M x => (1 + ‖x‖ ^ 2 / 2) * M.trace
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ‖x‖ ^ 2
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 2 ∧ IsOpen Ω ∧ Ω.Nonempty ∧
      IsUniformlyEllipticOp F Ω 1 2 ∧ ContDiffOn ℝ 2 u Ω ∧ 0 < osc u Ω := by
  dsimp only
  have hF : IsUniformlyEllipticOp (fun M x => (1 + ‖x‖ ^ 2 / 2) * M.trace)
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 2 := by
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x => (1 + ‖x‖ ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hA : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        A x ∈ pucciAdmissibleSet (Fin 2) 1 2 := by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      have hnx0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      have hnx1 : ‖x‖ ^ 2 < 1 := by
        calc ‖x‖ ^ 2 = ‖x‖ * ‖x‖ := sq ‖x‖
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hx.le (norm_nonneg x)
          _ < 1 := by linarith
      exact smul_one_mem_pucciAdmissibleSet (by linarith) (by linarith)
    have htr : (fun (M : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) =>
        (1 + ‖x‖ ^ 2 / 2) * M.trace) = fun M x => (A x * M).trace := by
      ext M x
      simp only [A, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [htr]
    exact isUniformlyEllipticOp_trace_mul hA
  have hu : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) (ball 0 1) :=
    ((contDiff_id.norm_sq ℝ).of_le le_top).contDiffOn
  have hosc : 0 < osc (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) (ball 0 1) := by
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 => (1 / 2 : ℝ))
    have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_ball_self zero_lt_one
    have hy_sq : ‖y‖ ^ 2 = 1 / 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [y, Real.norm_eq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
    have hymem : y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg y), hy_sq, Real.sqrt_lt' zero_lt_one]
      norm_num
    have hpos : (0 : ℝ) < |‖y‖ ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2| := by
      rw [hy_sq]
      norm_num
    exact (ENNReal.ofReal_pos.2 hpos).trans_le
      (ofReal_abs_sub_le_osc (u := fun x => ‖x‖ ^ 2) h0mem hymem)
  exact ⟨zero_lt_one, by norm_num, isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩, hF, hu, hosc⟩

/-- Coordinate Hessian matrix under affine rescaling `z ↦ u (r • z + x₀)`. -/
theorem hessianMatrix_comp_affine {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ z : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hu : ContDiffAt ℝ 2 u (r • z + x₀)) :
    hessianMatrix (fun w => u (r • w + x₀)) z = r ^ 2 • hessianMatrix u (r • z + x₀) := by
  have hid : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) => w) := contDiff_id
  have haff : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) => r • w + x₀) z :=
    (((contDiff_const (c := r)).smul hid).add (contDiff_const (c := x₀))).contDiffAt
  have hfderiv_aff : ∀ w, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => r • y + x₀) w =
      r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := fun w =>
    (((hasFDerivAt_id w).const_smul r).add_const x₀).fderiv
  have h2aff : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => r • y + x₀)) z = 0 := by
    rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => r • y + x₀) =
        fun _ => r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) from
      funext hfderiv_aff]
    exact fderiv_const_apply _
  ext i j
  rw [hessianMatrix_apply, Matrix.smul_apply, hessianMatrix_apply, smul_eq_mul]
  have hcomp := TauCeti.fderiv_fderiv_comp_apply (φ := fun w => r • w + x₀) hu haff
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  change fderiv ℝ (fderiv ℝ (u ∘ fun w => r • w + x₀)) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [hcomp, hfderiv_aff, h2aff]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    zero_apply, map_smul, map_zero, add_zero, smul_eq_mul]
  ring

/-- Second-derivative test in matrix order: if `u - φ` has a local minimum at `x` and both are
`C²` at `x`, then `hessianMatrix φ x ≤ hessianMatrix u x` in the Loewner order. -/
theorem hessianMatrix_le_of_isLocalMin {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x)
    (hmin : IsLocalMin (fun z => u z - φ z) x) :
    hessianMatrix φ x ≤ hessianMatrix u x := by
  have hdiff : ContDiffAt ℝ 2 (fun z => u z - φ z) x := hu.sub hφ
  have hsym_u : (hessianMatrix u x).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hessianMatrix_isSymm hu).eq
  have hsym_φ : (hessianMatrix φ x).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hessianMatrix_isSymm hφ).eq
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym_u.sub hsym_φ, fun v => ?_⟩
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ (fun z => u z - φ z)) x w w :=
    TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
      ((hdiff.eventually (by simp)).mono fun z hz => hz.differentiableAt (by decide)) hmin w
  have hsub_fderiv : fderiv ℝ (fderiv ℝ (fun z => u z - φ z)) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ φ) x := by
    have h1 : fderiv ℝ (fun z => u z - φ z) =ᶠ[𝓝 x] fun z => fderiv ℝ u z - fderiv ℝ φ z := by
      have hu' := (hu.eventually (by simp)).mono fun z hz =>
        hz.differentiableAt (by decide)
      have hφ' := (hφ.eventually (by simp)).mono fun z hz =>
        hz.differentiableAt (by decide)
      exact (hu'.and hφ').mono fun z ⟨huz, hφz⟩ => fderiv_sub huz hφz
    rw [h1.fderiv_eq]
    exact fderiv_sub ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      ((hφ.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
  have hquad : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffAt ℝ 2 f x →
      fderiv ℝ (fderiv ℝ f) x w w =
        star v ⬝ᵥ (hessianMatrix f x *ᵥ v) := by
    intro f hf
    have hw : w = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext i
      simp [w, Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← hessianMatrix_apply, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
      conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(hessianMatrix_isSymm hf).apply j i]
    ring
  rw [hsub_fderiv, sub_apply, sub_apply, hquad u hu, hquad φ hφ] at hnonneg
  simpa [Matrix.sub_mulVec, dotProduct_sub] using hnonneg

/-- Eigenvalue upper bound for a symmetric matrix `M` satisfying `-K • I ≤ M` and controlled by
`pucciMin lam Lam M`: every eigenvalue `e` of `M` satisfies
`e ≤ (n * Lam / lam) * K + max (pucciMin lam Lam M) 0 / lam`. -/
theorem eigenvalue_le_of_pucciMin_of_lower_bound {lam Lam K : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hK : 0 ≤ K)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hlo : ∀ k : Fin n, -K ≤ hM.eigenvalues k) (k₀ : Fin n) :
    hM.eigenvalues k₀ ≤
      ((n : ℝ) * Lam / lam) * K + max (pucciMin lam Lam M) 0 / lam := by
  have hMsymm : M.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  have hsym : coefficientSymmetricPart M = M :=
    coefficientSymmetricPart_eq_self_of_isSymm hMsymm
  have hpucci : pucciMin lam Lam M =
      ∑ k : Fin n, (lam * max (hM.eigenvalues k) 0 + Lam * min (hM.eigenvalues k) 0) := by
    rw [pucciMin_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heig : (isHermitian_coefficientSymmetricPart M).eigenvalues k = hM.eigenvalues k := by
      congr 1
    rw [heig]
  have hsum_neg : ∑ k : Fin n, Lam * min (hM.eigenvalues k) 0 ≥ -((n : ℝ) * Lam * K) := by
    calc ∑ k : Fin n, Lam * min (hM.eigenvalues k) 0
        ≥ ∑ _k : Fin n, Lam * (-K) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (le_min (hlo k) (neg_nonpos.2 hK)) (hlam.le.trans hlamLam)
      _ = -((n : ℝ) * Lam * K) := by simp; ring
  have hterm : lam * max (hM.eigenvalues k₀) 0 ≤
      ∑ k : Fin n, lam * max (hM.eigenvalues k) 0 :=
    Finset.single_le_sum (fun k _ => mul_nonneg hlam.le (le_max_right _ _)) (Finset.mem_univ k₀)
  have hsum_split : pucciMin lam Lam M =
      (∑ k : Fin n, lam * max (hM.eigenvalues k) 0) +
        (∑ k : Fin n, Lam * min (hM.eigenvalues k) 0) := by
    rw [hpucci, Finset.sum_add_distrib]
  have hle1 : lam * hM.eigenvalues k₀ ≤
      (n : ℝ) * Lam * K + max (pucciMin lam Lam M) 0 := by
    have h1 : lam * hM.eigenvalues k₀ ≤ lam * max (hM.eigenvalues k₀) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.le
    have h2 : pucciMin lam Lam M ≤ max (pucciMin lam Lam M) 0 := le_max_left _ _
    linarith
  have hdiv : ((n : ℝ) * Lam / lam) * K + max (pucciMin lam Lam M) 0 / lam =
      ((n : ℝ) * Lam * K + max (pucciMin lam Lam M) 0) / lam := by ring
  rw [hdiv, le_div_iff₀ hlam]
  linarith

/-- Determinant bound for `I + c • M` when `M` is symmetric with `0 ≤ I + c • M`:
`0 ≤ det (I + c • M) ≤ C * (1 + (max (pucciMin lam Lam M) 0)^n)`. -/
theorem det_one_add_smul_le_of_pucciMin {lam Lam c : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hc : 0 < c)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hlo : ∀ k : Fin n, -(c⁻¹) ≤ hM.eigenvalues k) :
    0 ≤ (1 + c • M).det ∧
      (1 + c • M).det ≤
        (2 * (1 + (n : ℝ) * Lam / lam)) ^ n +
          (2 * c / lam) ^ n * (max (pucciMin lam Lam M) 0) ^ n := by
  have hdet : (1 + c • M).det = ∏ k : Fin n, (1 + c * hM.eigenvalues k) := by
    let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hUU : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hdiag : Uᵀ * M * U = Matrix.diagonal hM.eigenvalues := by
      have hconj := Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary hM
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hconj
    have hUdet : U.det * U.det = 1 := by
      have h1 := congr_arg Matrix.det hUU
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h1
    have h1 : (Uᵀ * (1 + c • M) * U).det = (1 + c • M).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc U.det * (1 + c • M).det * U.det = (U.det * U.det) * (1 + c • M).det := by ring
        _ = (1 + c • M).det := by rw [hUdet, one_mul]
    rw [← h1]
    have h2 : Uᵀ * (1 + c • M) * U =
        Matrix.diagonal (fun k => 1 + c * hM.eigenvalues k) := by
      calc Uᵀ * (1 + c • M) * U
          = Uᵀ * U + c • (Uᵀ * M * U) := by
            simp [Matrix.mul_add, Matrix.add_mul]
        _ = 1 + c • Matrix.diagonal hM.eigenvalues := by rw [hUU, hdiag]
        _ = Matrix.diagonal (fun k => 1 + c * hM.eigenvalues k) := by
            ext i j
            by_cases hij : i = j <;> simp [hij]
    rw [h2, Matrix.det_diagonal]
  have hfac_nonneg : ∀ k : Fin n, 0 ≤ 1 + c * hM.eigenvalues k := fun k => by
    have := mul_le_mul_of_nonneg_left (hlo k) hc.le
    rw [mul_neg, mul_inv_cancel₀ hc.ne'] at this
    linarith
  set A : ℝ := 1 + (n : ℝ) * Lam / lam
  set B : ℝ := c / lam * max (pucciMin lam Lam M) 0
  have hA : 0 ≤ A := add_nonneg zero_le_one
    (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hlam.le.trans hlamLam)) hlam.le)
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hc.le hlam.le) (le_max_right _ _)
  have hfac_le : ∀ k : Fin n, 1 + c * hM.eigenvalues k ≤ A + B := fun k => by
    have he := eigenvalue_le_of_pucciMin_of_lower_bound hlam hlamLam (inv_nonneg.2 hc.le) hM hlo k
    have hmul := mul_le_mul_of_nonneg_left he hc.le
    have hcancel : c * (((n : ℝ) * Lam / lam) * c⁻¹ + max (pucciMin lam Lam M) 0 / lam) =
        (n : ℝ) * Lam / lam + c / lam * max (pucciMin lam Lam M) 0 := by
      field_simp [hc.ne', hlam.ne']
    linarith
  refine ⟨by rw [hdet]; exact Finset.prod_nonneg fun k _ => hfac_nonneg k, ?_⟩
  rw [hdet]
  have hprod : ∏ k : Fin n, (1 + c * hM.eigenvalues k) ≤ (A + B) ^ n := by
    have haux : ∀ s : Finset (Fin n),
        ∏ k ∈ s, (1 + c * hM.eigenvalues k) ≤ ∏ _k ∈ s, (A + B) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfac_le a) ih (Finset.prod_nonneg fun k _ => hfac_nonneg k) (by linarith)
    calc ∏ k : Fin n, (1 + c * hM.eigenvalues k)
        ≤ ∏ _k : Fin n, (A + B) := haux Finset.univ
      _ = (A + B) ^ n := by simp
  have hab : (A + B) ^ n ≤ (2 * A) ^ n + (2 * B) ^ n := by
    rcases le_total A B with h | h
    · calc (A + B) ^ n ≤ (2 * B) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ ≤ (2 * A) ^ n + (2 * B) ^ n := le_add_of_nonneg_left (pow_nonneg (by positivity) n)
    · calc (A + B) ^ n ≤ (2 * A) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ ≤ (2 * A) ^ n + (2 * B) ^ n := le_add_of_nonneg_right (pow_nonneg (by positivity) n)
  calc ∏ k : Fin n, (1 + c * hM.eigenvalues k)
      ≤ (2 * A) ^ n + (2 * B) ^ n := hprod.trans hab
    _ = (2 * (1 + (n : ℝ) * Lam / lam)) ^ n +
          (2 * c / lam) ^ n * (max (pucciMin lam Lam M) 0) ^ n := by
        simp only [A, B]
        congr 1
        rw [show 2 * (c / lam * max (pucciMin lam Lam M) 0) =
            (2 * c / lam) * max (pucciMin lam Lam M) 0 by ring, mul_pow]

end ParaboloidsAndEllipticity

end Papers.arxiv_2401_14638
