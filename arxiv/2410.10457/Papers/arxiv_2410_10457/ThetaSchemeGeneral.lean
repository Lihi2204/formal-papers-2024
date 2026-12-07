module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457 (v1), https://arxiv.org/abs/2410.10457. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10457.Defs
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiChannelIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# General $\theta$-Scheme Theory for SDEs with One-Sided Lipschitz Drift (`arXiv:2410.10457`)

Section 3 (`Sec_3`, lines 1280–1935) of Do, Ngo, and Taguchi (`arXiv:2410.10457`): `Assump2`,
uniform grid (`gridStep`, `gridTime`, `brownianIncr`), 1-Lipschitz implicit solver
`implicitStepSol`, $\theta$-scheme `thetaScheme`, error terms (`approxErr`, `Rsigma`, `Rb`, `Rg`,
`rSigma`, `rb`, `rg`), recursive identity Eq. (23) (`approxErr_succ_ae`), and uniform
$L^2(P)$ moment bounds (`Assump2.exists_sq_norm_bound_V`, `Assump2.memLp_two_V`).
-/

namespace Papers.arxiv_2410_10457

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability

public section

variable {d r : ℕ}

/-! ### Section 1: Assumption 2 and Uniform Time Grid -/

/-- Assumption 2 (`Ass_2`, lines 1286–1318) of Do, Ngo, and Taguchi (`arXiv:2410.10457`) for an
SDE valued in an open set $D \subset \mathbb{R}^d$ with one-sided Lipschitz drift $g$. -/
structure Assump2 {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (D : Set (EuclideanSpace ℝ (Fin d)))
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d))
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (Lbs h₀ : ℝ) : Prop where
  /-- The state domain $D \subset \mathbb{R}^d$ is open. -/
  isOpen_D : IsOpen D
  /-- The deterministic initial condition $\xi$ belongs to $D$. -/
  xi_mem : ξ ∈ D
  /-- Joint measurability of $b$. -/
  b_meas : Measurable (Function.uncurry b)
  /-- Joint measurability of each entry of $\sigma$. -/
  sigma_meas : ∀ i j, Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ σ p.1 p.2 i j)
  /-- Joint measurability of $g$. -/
  g_meas : Measurable (Function.uncurry g)
  /-- $V$ is a strong solution on $[0, T]$ of
  $dV(t) = \sigma(t, V(t))\,dB(t) + (b(t, V(t)) + g(t, V(t)))\,dt$, $V(0) = \xi$. -/
  isSol : IsMultiBrownianSDESolution hB T (fun t x ↦ b t x + g t x) (clipTime T σ) (fun _ ↦ ξ) V
  /-- Assumption 2(i): $\mathbb{P}(V(t) \in D, \forall t \in [0, T]) = 1$. -/
  ae_mem_D : ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω ∈ D
  /-- Assumption 2(ii), radial bound: $\exists K > 0$, $\langle x, g(t, x) \rangle \le K$. -/
  g_growth : ∃ K > 0, ∀ t ≤ T, ∀ x ∈ D, ⟪x, g t x⟫_ℝ ≤ K
  /-- Assumption 2(ii), dissipativity: $\langle x - y, g(t, x) - g(t, y) \rangle \le 0$. -/
  g_dissipative : ∀ t ≤ T, ∀ x ∈ D, ∀ y ∈ D, ⟪x - y, g t x - g t y⟫_ℝ ≤ 0
  /-- Positivity of the regularity constant $L_{b,\sigma}$. -/
  hLbs_pos : 0 < Lbs
  /-- Assumption 2(iii): uniform $1/2$-Hölder continuity in time, spatial Lipschitz continuity of
  $b$ and $\sigma$, and uniform Frobenius bound on $\sigma$. -/
  coeff_reg : ∀ s ≤ T, ∀ t ≤ T, ∀ x y,
    ‖b t x - b s x‖ ≤ Lbs * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
    ‖b t x - b t y‖ ≤ Lbs * ‖x - y‖ ∧
    frobNorm (σ t x - σ s x) ≤ Lbs * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
    frobNorm (σ t x - σ t y) ≤ Lbs * ‖x - y‖ ∧
    frobNorm (σ t x) ≤ Lbs
  /-- Positivity of the implicit step-size threshold $h_0$. -/
  hh₀_pos : 0 < h₀
  /-- Assumption 2(iv): unique solvability of $y = x + h g(t, y)$ in $D$ for $h \in (0, h_0)$. -/
  implicit_unique : ∀ t ≤ T, ∀ x, ∀ h, 0 < h → h < h₀ → ∃! y, y ∈ D ∧ y = x + h • g t y

/-- Uniform grid step size $\Delta t = T / n$. -/
noncomputable def gridStep (T : ℝ≥0) (n : ℕ) : ℝ := (T : ℝ) / (n : ℝ)

/-- Unfolding lemma for `gridStep`. -/
lemma gridStep_def (T : ℝ≥0) (n : ℕ) : gridStep T n = (T : ℝ) / (n : ℝ) := by rfl

/-- Nonnegativity of `gridStep`. -/
lemma gridStep_nonneg (T : ℝ≥0) (n : ℕ) : 0 ≤ gridStep T n := by unfold gridStep; positivity

/-- Positivity of `gridStep` for `0 < T` and `1 ≤ n`. -/
lemma gridStep_pos {T : ℝ≥0} {n : ℕ} (hT : 0 < T) (hn : 1 ≤ n) : 0 < gridStep T n :=
  div_pos (by exact_mod_cast hT) (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)))

/-- For `1 ≤ n`, `gridStep T n ≤ T`. -/
lemma gridStep_le {T : ℝ≥0} {n : ℕ} (hn : 1 ≤ n) : gridStep T n ≤ (T : ℝ) :=
  div_le_self T.coe_nonneg (by exact_mod_cast hn)

/-- Grid time node $t_\ell = \ell \Delta t \in \mathbb{R}_{\ge 0}$. -/
noncomputable def gridTime (T : ℝ≥0) (n ℓ : ℕ) : ℝ≥0 :=
  ⟨(ℓ : ℝ) * gridStep T n, mul_nonneg (Nat.cast_nonneg _) (gridStep_nonneg T n)⟩

/-- Coercion of `gridTime` to `ℝ`. -/
@[simp] lemma gridTime_coe (T : ℝ≥0) (n ℓ : ℕ) :
    (gridTime T n ℓ : ℝ) = (ℓ : ℝ) * gridStep T n := by rfl

/-- `gridTime T n 0 = 0`. -/
@[simp] lemma gridTime_zero (T : ℝ≥0) (n : ℕ) : gridTime T n 0 = 0 := by ext; simp

/-- Monotonicity of `gridTime` in the step index. -/
lemma gridTime_mono (T : ℝ≥0) (n : ℕ) : Monotone (gridTime T n) := fun _ _ hij ↦
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (gridStep_nonneg T n)

/-- Every grid node with `ℓ ≤ n` satisfies `gridTime T n ℓ ≤ T`. -/
lemma gridTime_le_T {T : ℝ≥0} {n ℓ : ℕ} (hℓ : ℓ ≤ n) : gridTime T n ℓ ≤ T := by
  by_cases hn : n = 0
  · subst hn; simp [Nat.le_zero.mp hℓ]
  · have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    change (ℓ : ℝ) * ((T : ℝ) / (n : ℝ)) ≤ (T : ℝ)
    rw [mul_div_assoc', div_le_iff₀ hnr, mul_comm (T : ℝ) (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hℓ) T.coe_nonneg

/-- Terminal grid node `gridTime T n n = T` for `1 ≤ n`. -/
lemma gridTime_n {T : ℝ≥0} {n : ℕ} (hn : 1 ≤ n) : gridTime T n n = T := by
  ext; simp [gridStep, mul_div_cancel₀ _ (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0)]

/-- Step increment `gridTime T n (ℓ + 1) - gridTime T n ℓ = gridStep T n` in `ℝ`. -/
lemma gridTime_succ_sub (T : ℝ≥0) (n ℓ : ℕ) :
    (gridTime T n (ℓ + 1) : ℝ) - (gridTime T n ℓ : ℝ) = gridStep T n := by
  simp only [gridTime_coe, Nat.cast_add, Nat.cast_one]; ring

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
  {B : Fin r → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
  {T : ℝ≥0} {D : Set (EuclideanSpace ℝ (Fin d))}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
  {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ξ : EuclideanSpace ℝ (Fin d)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Lbs h₀ : ℝ}

/-- `Assump2` implies linear growth of `b` uniformly on `[0, T]`. -/
lemma Assump2.b_linear_growth (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖b t x‖ ≤ ‖b 0 0‖ + Lbs * Real.sqrt (T : ℝ) + Lbs * ‖x‖ := by
  have h1 := (hA.coeff_reg 0 zero_le t ht 0 0).1
  have h2 := (hA.coeff_reg t ht t ht x 0).2.1
  have hsqrt : Real.sqrt |(t : ℝ) - (0 : ℝ)| ≤ Real.sqrt (T : ℝ) := by
    rw [sub_zero, abs_of_nonneg t.coe_nonneg]; exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
  have htri : ‖b t x‖ ≤ ‖b 0 0‖ + ‖b t 0 - b 0 0‖ + ‖b t x - b t 0‖ := by
    calc ‖b t x‖ = ‖b 0 0 + (b t 0 - b 0 0) + (b t x - b t 0)‖ := by abel_nf
      _ ≤ ‖b 0 0 + (b t 0 - b 0 0)‖ + ‖b t x - b t 0‖ := norm_add_le _ _
      _ ≤ ‖b 0 0‖ + ‖b t 0 - b 0 0‖ + ‖b t x - b t 0‖ := by
          linarith [norm_add_le (b 0 0) (b t 0 - b 0 0)]
  have h1' : ‖b t 0 - b 0 0‖ ≤ Lbs * Real.sqrt (T : ℝ) :=
    (by simpa using h1 : ‖b t 0 - b 0 0‖ ≤ Lbs * Real.sqrt |(t : ℝ) - 0|).trans
      (mul_le_mul_of_nonneg_left hsqrt hA.hLbs_pos.le)
  have h2' : ‖b t x - b t 0‖ ≤ Lbs * ‖x‖ := by simpa using h2
  linarith

/-- Under `Assump2`, each clipped diffusion entry `clipTime T σ s (V s ω) i j` is globally
`BrownianIntegrable`. -/
lemma Assump2.brownianIntegrable_clipSigma (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    (i : Fin d) (j : Fin r) :
    BrownianIntegrable ℱ P (fun s ω ↦ clipTime T σ s (V s ω) i j) := by
  have := hB.isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ clipTime T σ s (V s ω) i j) :=
    (hA.isSol.locallyBrownianIntegrable_diff i j).isStronglyPredictable
  refine ⟨hpred, fun S ↦ ?_⟩
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) S)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable Lbs (.of_forall ?_)
  rintro ⟨s, ω⟩; change |clipTime T σ s (V s ω) i j| ≤ Lbs
  by_cases hs : s ≤ T
  · rw [clipTime_of_le hs]
    exact (abs_entry_le_frobNorm (σ s (V s ω)) i j).trans
      (hA.coeff_reg s hs s hs (V s ω) 0).2.2.2.2
  · rw [clipTime_of_gt (lt_of_not_ge hs)]; simp [hA.hLbs_pos.le]

end

/-! ### Section 2: Implicit Step Map `implicitStepSol` -/

/-- Unique solution map $x \mapsto y \in D$ solving $y = x + h g(t, y)$ when a unique solution
exists in $D$ (defaulting to $x$ otherwise). -/
noncomputable def implicitStepSol (D : Set (EuclideanSpace ℝ (Fin d)))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃! y, y ∈ D ∧ y = x + h • g t y) (Classical.propDecidable _)
    (fun hex ↦ hex.choose) (fun _ ↦ x)

section
variable {D : Set (EuclideanSpace ℝ (Fin d))}
  {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ≥0}

/-- Whenever `∃! y, y ∈ D ∧ y = x + h • g t y`, `implicitStepSol` lies in `D`. -/
lemma implicitStepSol_mem {h : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hex : ∃! y, y ∈ D ∧ y = x + h • g t y) : implicitStepSol D g t h x ∈ D := by
  unfold implicitStepSol; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec.1.1

/-- Whenever `∃! y, y ∈ D ∧ y = x + h • g t y`, `implicitStepSol` solves the implicit equation. -/
lemma implicitStepSol_eq {h : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hex : ∃! y, y ∈ D ∧ y = x + h • g t y) :
    implicitStepSol D g t h x = x + h • g t (implicitStepSol D g t h x) := by
  unfold implicitStepSol; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec.1.2

/-- Uniqueness characterization of `implicitStepSol`. -/
lemma implicitStepSol_unique {h : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hex : ∃! z, z ∈ D ∧ z = x + h • g t z) (hyD : y ∈ D) (hyeq : y = x + h • g t y) :
    y = implicitStepSol D g t h x := by
  unfold implicitStepSol; rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2 y ⟨hyD, hyeq⟩

/-- At step size `h = 0` and `x ∈ D`, `implicitStepSol D g t 0 x = x`. -/
lemma implicitStepSol_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    implicitStepSol D g t 0 x = x :=
  (implicitStepSol_unique ⟨x, ⟨hx, by simp⟩, fun _ hy ↦ by simpa using hy.2⟩ hx (by simp)).symm

/-- Non-expansiveness (1-Lipschitz continuity) of `implicitStepSol` under dissipativity of `g`. -/
theorem norm_implicitStepSol_sub_le {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u ∈ D, ∀ v ∈ D, ⟪u - v, g t u - g t v⟫_ℝ ≤ 0)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : ∃! y, y ∈ D ∧ y = x₁ + h • g t y) (h2 : ∃! y, y ∈ D ∧ y = x₂ + h • g t y) :
    ‖implicitStepSol D g t h x₁ - implicitStepSol D g t h x₂‖ ≤ ‖x₁ - x₂‖ := by
  set y₁ := implicitStepSol D g t h x₁; set y₂ := implicitStepSol D g t h x₂
  have hdiff : y₁ - y₂ = (x₁ - x₂) + h • (g t y₁ - g t y₂) := by
    have e1 := implicitStepSol_eq h1; have e2 := implicitStepSol_eq h2
    calc y₁ - y₂ = (x₁ + h • g t y₁) - (x₂ + h • g t y₂) := by rw [← e1, ← e2]
      _ = (x₁ - x₂) + h • (g t y₁ - g t y₂) := by rw [smul_sub]; abel
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ * ‖x₁ - x₂‖ := by
    calc ‖y₁ - y₂‖ ^ 2 = ⟪y₁ - y₂, y₁ - y₂⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪y₁ - y₂, x₁ - x₂⟫_ℝ + h * ⟪y₁ - y₂, g t y₁ - g t y₂⟫_ℝ := by
          rw [hdiff, inner_add_right, real_inner_smul_right]
      _ ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ + 0 := add_le_add_right
          (mul_nonpos_of_nonneg_of_nonpos hh (hdiss y₁ (implicitStepSol_mem h1) y₂
            (implicitStepSol_mem h2))) _
      _ ≤ ‖y₁ - y₂‖ * ‖x₁ - x₂‖ := by rw [add_zero]; exact real_inner_le_norm _ _
  by_cases h0 : ‖y₁ - y₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖y₁ - y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); nlinarith

/-- Continuity of `implicitStepSol D g t h` on `ℝ^d` under dissipativity and unique solvability. -/
theorem continuous_implicitStepSol {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u ∈ D, ∀ v ∈ D, ⟪u - v, g t u - g t v⟫_ℝ ≤ 0)
    (huniq : ∀ x, ∃! y, y ∈ D ∧ y = x + h • g t y) : Continuous (implicitStepSol D g t h) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ ↦ ?_).continuous
  simpa [dist_eq_norm] using norm_implicitStepSol_sub_le hh hdiss (huniq x₁) (huniq x₂)

/-- Measurability of `implicitStepSol D g t h` on `ℝ^d`. -/
theorem measurable_implicitStepSol {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u ∈ D, ∀ v ∈ D, ⟪u - v, g t u - g t v⟫_ℝ ≤ 0)
    (huniq : ∀ x, ∃! y, y ∈ D ∧ y = x + h • g t y) : Measurable (implicitStepSol D g t h) :=
  (continuous_implicitStepSol hh hdiss huniq).measurable

/-- Quadratic growth bound for `implicitStepSol` under the radial bound `⟪y, g t y⟫ ≤ K`:
`‖implicitStepSol D g t h x‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * h * K`. -/
theorem norm_sq_implicitStepSol_le {h K : ℝ} (hh : 0 ≤ h)
    (hgrowth : ∀ y ∈ D, ⟪y, g t y⟫_ℝ ≤ K) {x : EuclideanSpace ℝ (Fin d)}
    (hex : ∃! y, y ∈ D ∧ y = x + h • g t y) :
    ‖implicitStepSol D g t h x‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * h * K := by
  set y := implicitStepSol D g t h x
  have hx : x = y - h • g t y := eq_sub_of_add_eq (implicitStepSol_eq hex).symm
  have hexp : ‖x‖ ^ 2 = ‖y‖ ^ 2 - 2 * h * ⟪y, g t y⟫_ℝ + ‖h • g t y‖ ^ 2 := by
    rw [hx, norm_sub_sq_real, real_inner_smul_right]; ring
  have h1 := mul_le_mul_of_nonneg_left (hgrowth y (implicitStepSol_mem hex))
    (by linarith : 0 ≤ 2 * h)
  nlinarith [h1, sq_nonneg ‖h • g t y‖]

end

/-! ### Section 3: The $\theta$-Scheme $V^{(n,\theta)}$ -/

/-- Brownian increment vector $\Delta B_\ell = B(t_{\ell+1}) - B(t_\ell) \in \mathbb{R}^r$. -/
noncomputable def brownianIncr {Ω : Type*} (B : Fin r → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n ℓ : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun j : Fin r ↦ B j (gridTime T n (ℓ + 1)) ω - B j (gridTime T n ℓ) ω

/-- Coordinate evaluation of `brownianIncr`. -/
@[simp]
lemma brownianIncr_ofLp {Ω : Type*} (B : Fin r → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n ℓ : ℕ) (ω : Ω) (j : Fin r) :
    (brownianIncr B T n ℓ ω).ofLp j = B j (gridTime T n (ℓ + 1)) ω - B j (gridTime T n ℓ) ω := by
  rfl

/-- The implicit $\theta$-scheme $V^{(n,\theta)}(t_\ell)$ (Section 3, lines 1328–1351). -/
noncomputable def thetaScheme {Ω : Type*} (B : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (θ : ℝ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ ξ
  | ℓ + 1 => fun ω ↦
      let prev := thetaScheme B T D b σ g ξ n θ ℓ ω
      let tℓ := gridTime T n ℓ
      let tℓ1 := gridTime T n (ℓ + 1)
      let Δt := gridStep T n
      implicitStepSol D g tℓ1 ((1 - θ) * Δt)
        (prev + WithLp.toLp 2 ((σ tℓ prev).mulVec (brownianIncr B T n ℓ ω).ofLp) +
          Δt • b tℓ prev + (θ * Δt) • g tℓ prev)

/-- Initial value `thetaScheme ... 0 ω = ξ`. -/
@[simp]
lemma thetaScheme_zero {Ω : Type*} (B : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (θ : ℝ) (ω : Ω) :
    thetaScheme B T D b σ g ξ n θ 0 ω = ξ := by rfl

/-- Recursive step unfolding lemma for `thetaScheme`. -/
lemma thetaScheme_succ {Ω : Type*} (B : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) :
    thetaScheme B T D b σ g ξ n θ (ℓ + 1) ω =
      implicitStepSol D g (gridTime T n (ℓ + 1)) ((1 - θ) * gridStep T n)
        (thetaScheme B T D b σ g ξ n θ ℓ ω +
          WithLp.toLp 2 ((σ (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω)).mulVec
            (brownianIncr B T n ℓ ω).ofLp) +
          gridStep T n • b (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω) +
          (θ * gridStep T n) • g (gridTime T n ℓ)
            (thetaScheme B T D b σ g ξ n θ ℓ ω)) := by rfl

/-- When `T = 0`, `thetaScheme` is identically equal to `ξ` for all `ℓ`. -/
lemma thetaScheme_of_T_eq_zero {Ω : Type*} (B : Fin r → ℝ≥0 → Ω → ℝ)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ D) (n : ℕ) (θ : ℝ) :
    ∀ ℓ ω, thetaScheme B 0 D b σ g ξ n θ ℓ ω = ξ
  | 0, _ => rfl
  | ℓ + 1, ω => by
    have ih := thetaScheme_of_T_eq_zero B b σ g hξ n θ ℓ ω
    simp only [thetaScheme, ih, gridStep, NNReal.coe_zero, zero_div, mul_zero, zero_smul, add_zero]
    have hbr : (brownianIncr B 0 n ℓ ω).ofLp = 0 := by
      ext j; simp [brownianIncr, gridTime, gridStep]
    have hz : WithLp.toLp 2 (0 : Fin d → ℝ) = (0 : EuclideanSpace ℝ (Fin d)) := rfl
    rw [hbr, Matrix.mulVec_zero, hz, add_zero]
    exact implicitStepSol_zero hξ

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
  {B : Fin r → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
  {T : ℝ≥0} {D : Set (EuclideanSpace ℝ (Fin d))}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
  {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ξ : EuclideanSpace ℝ (Fin d)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Lbs h₀ : ℝ}

/-- Every iterate `thetaScheme ... ℓ ω` (`ℓ ≤ n`) belongs to `D`. -/
theorem thetaScheme_mem_D (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    ∀ ℓ ≤ n, ∀ ω, thetaScheme B T D b σ g ξ n θ ℓ ω ∈ D := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · subst hT0
    intro ℓ _ ω; rw [thetaScheme_of_T_eq_zero B b σ g hA.xi_mem n θ ℓ ω]; exact hA.xi_mem
  · intro ℓ hℓ ω
    cases ℓ with
    | zero => exact hA.xi_mem
    | succ m =>
      have hpos : 0 < (1 - θ) * gridStep T n := mul_pos (by linarith) (gridStep_pos hTpos hn)
      have hlt : (1 - θ) * gridStep T n < h₀ :=
        (mul_le_of_le_one_left (gridStep_nonneg T n) (by linarith)).trans_lt hh
      exact implicitStepSol_mem (hA.implicit_unique _ (gridTime_le_T hℓ) _ _ hpos hlt)

/-- The implicit $\theta$-scheme equation (lines 1333–1350) holds for all `ℓ < n`. -/
theorem thetaScheme_eq (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ < n) (ω : Ω) :
    thetaScheme B T D b σ g ξ n θ (ℓ + 1) ω =
      thetaScheme B T D b σ g ξ n θ ℓ ω +
        WithLp.toLp 2 ((σ (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω)).mulVec
          (brownianIncr B T n ℓ ω).ofLp) +
        gridStep T n • b (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω) +
        (θ * gridStep T n) • g (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω) +
        ((1 - θ) * gridStep T n) •
          g (gridTime T n (ℓ + 1)) (thetaScheme B T D b σ g ξ n θ (ℓ + 1) ω) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · subst hT0
    simp only [thetaScheme_of_T_eq_zero B b σ g hA.xi_mem n θ, gridStep, NNReal.coe_zero,
      zero_div, mul_zero, zero_smul, add_zero]
    have hbr : (brownianIncr B 0 n ℓ ω).ofLp = 0 := by
      ext j; simp [brownianIncr, gridTime, gridStep]
    have hz : WithLp.toLp 2 (0 : Fin d → ℝ) = (0 : EuclideanSpace ℝ (Fin d)) := rfl
    rw [hbr, Matrix.mulVec_zero, hz, add_zero]
  · have hpos : 0 < (1 - θ) * gridStep T n := mul_pos (by linarith) (gridStep_pos hTpos hn)
    have hlt : (1 - θ) * gridStep T n < h₀ :=
      (mul_le_of_le_one_left (gridStep_nonneg T n) (by linarith)).trans_lt hh
    exact implicitStepSol_eq (hA.implicit_unique _ (gridTime_le_T hℓ) _ _ hpos hlt)

/-- Adaptedness of `thetaScheme`: `thetaScheme ... ℓ` is `ℱ (gridTime T n ℓ)`-strongly measurable
for every `ℓ ≤ n`. -/
theorem thetaScheme_stronglyMeasurable (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    ∀ ℓ ≤ n, StronglyMeasurable[ℱ (gridTime T n ℓ)] (thetaScheme B T D b σ g ξ n θ ℓ) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · subst hT0; intro ℓ _
    rw [show thetaScheme B 0 D b σ g ξ n θ ℓ = fun _ ↦ ξ from
      funext (thetaScheme_of_T_eq_zero B b σ g hA.xi_mem n θ ℓ)]
    exact stronglyMeasurable_const
  · intro ℓ hℓ
    induction ℓ with
    | zero => exact stronglyMeasurable_const
    | succ m ih =>
      have hm_le : m ≤ n := Nat.le_of_succ_le hℓ
      have hprev_sm : StronglyMeasurable[ℱ (gridTime T n (m + 1))]
          (thetaScheme B T D b σ g ξ n θ m) :=
        (ih hm_le).mono (ℱ.mono (gridTime_mono T n (Nat.le_succ m)))
      have hA_b := hA.b_meas; have hA_g := hA.g_meas; have hA_σ := hA.sigma_meas
      have hpos : 0 < (1 - θ) * gridStep T n := mul_pos (by linarith) (gridStep_pos hTpos hn)
      have hlt : (1 - θ) * gridStep T n < h₀ :=
        (mul_le_of_le_one_left (gridStep_nonneg T n) (by linarith)).trans_lt hh
      have himp_m : Measurable (implicitStepSol D g (gridTime T n (m + 1))
          ((1 - θ) * gridStep T n)) :=
        measurable_implicitStepSol hpos.le (hA.g_dissipative _ (gridTime_le_T hℓ))
          (fun x ↦ hA.implicit_unique _ (gridTime_le_T hℓ) x _ hpos hlt)
      have hB_sm (j : Fin r) : StronglyMeasurable[ℱ (gridTime T n (m + 1))]
          (fun ω ↦ (brownianIncr B T n m ω).ofLp j) := by
        have hW := hB.coord_isFilteredPreBrownianReal j
        exact (hW.adapted (gridTime T n (m + 1))).stronglyMeasurable.sub
          (((hW.adapted (gridTime T n m)).mono
            (ℱ.mono (gridTime_mono T n (Nat.le_succ m))) le_rfl).stronglyMeasurable)
      let _ : MeasurableSpace Ω := ℱ (gridTime T n (m + 1))
      have hprev_m : Measurable (thetaScheme B T D b σ g ξ n θ m) := hprev_sm.measurable
      have hb_m : Measurable (fun ω ↦ b (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω)) :=
        (hA_b.comp (measurable_const.prodMk measurable_id)).comp hprev_m
      have hg_m : Measurable (fun ω ↦ g (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω)) :=
        (hA_g.comp (measurable_const.prodMk measurable_id)).comp hprev_m
      have hmul_m : Measurable (fun ω ↦ WithLp.toLp 2 ((σ (gridTime T n m)
          (thetaScheme B T D b σ g ξ n θ m ω)).mulVec (brownianIncr B T n m ω).ofLp)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ ?_)
        change Measurable (fun ω ↦ ∑ j : Fin r,
          σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) i j *
            (brownianIncr B T n m ω).ofLp j)
        exact Finset.measurable_sum Finset.univ fun j _ ↦
          (((hA_σ i j).comp (measurable_const.prodMk measurable_id)).comp hprev_m).mul
            (hB_sm j).measurable
      exact (himp_m.comp (((hprev_m.add hmul_m).add (hb_m.const_smul (gridStep T n))).add
        (hg_m.const_smul (θ * gridStep T n)))).stronglyMeasurable

/-- Auxiliary lemma: `brownianIncr B T n ℓ` belongs to `L²(P)`. -/
private lemma memLp_brownianIncr (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) (T : ℝ≥0) (n ℓ : ℕ) :
    MemLp (brownianIncr B T n ℓ) 2 P := by
  have := hB.isProbabilityMeasure
  have hcoord (j : Fin r) : MemLp (fun ω ↦ (brownianIncr B T n ℓ ω).ofLp j) 2 P := by
    have hW := hB.coord_isFilteredPreBrownianReal j
    have h1 := hW.memLp_itoIntegral (hc j)
      ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const (1 : ℝ)⟩)
    exact ((h1 _).ae_eq ((hW.itoIntegral_one_indist (hc j)).ae_eq_eval _)).sub
      ((h1 _).ae_eq ((hW.itoIntegral_one_indist (hc j)).ae_eq_eval _))
  have hasm : AEStronglyMeasurable (brownianIncr B T n ℓ) P :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦
        (hcoord j).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hasm,
    show (fun ω ↦ ‖brownianIncr B T n ℓ ω‖ ^ 2) = fun ω ↦ ∑ j : Fin r,
      (brownianIncr B T n ℓ ω).ofLp j ^ 2 from funext fun ω ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (hcoord j).integrable_sq

/-- Joint `L²(P)` integrability of `thetaScheme ... ℓ` and `g (t_ℓ, thetaScheme ... ℓ)` for all
`ℓ ≤ n`. -/
private lemma thetaScheme_and_g_memLp_two
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀)
    {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    ∀ ℓ ≤ n, MemLp (thetaScheme B T D b σ g ξ n θ ℓ) 2 P ∧
      MemLp (fun ω ↦ g (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω)) 2 P := by
  have := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · subst hT0; intro ℓ _
    rw [show thetaScheme B 0 D b σ g ξ n θ ℓ = fun _ ↦ ξ from
      funext (thetaScheme_of_T_eq_zero B b σ g hA.xi_mem n θ ℓ)]
    exact ⟨memLp_const ξ, memLp_const _⟩
  · rcases hA.g_growth with ⟨K, hKpos, hKg⟩
    intro ℓ hℓ
    induction ℓ with
    | zero => simp only [thetaScheme_zero]; exact ⟨memLp_const ξ, memLp_const _⟩
    | succ m ih =>
      have hm_le : m ≤ n := Nat.le_of_succ_le hℓ
      obtain ⟨hVm, hgm⟩ := ih hm_le
      have htm_le : gridTime T n m ≤ T := gridTime_le_T hm_le
      have htm1_le : gridTime T n (m + 1) ≤ T := gridTime_le_T hℓ
      have hVm_sm : StronglyMeasurable (thetaScheme B T D b σ g ξ n θ m) :=
        (thetaScheme_stronglyMeasurable hA hn hh hθ0 hθ1 m hm_le).mono (ℱ.le _)
      have hVm1_sm : StronglyMeasurable (thetaScheme B T D b σ g ξ n θ (m + 1)) :=
        (thetaScheme_stronglyMeasurable hA hn hh hθ0 hθ1 (m + 1) hℓ).mono (ℱ.le _)
      have hbm : MemLp (fun ω ↦ b (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω)) 2 P := by
        have hbm_sm : StronglyMeasurable
            (fun ω ↦ b (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω)) :=
          ((hA.b_meas.comp (measurable_const.prodMk measurable_id)).comp
            hVm_sm.measurable).stronglyMeasurable
        have hdom : MemLp (fun ω ↦ (‖b 0 0‖ + Lbs * Real.sqrt (T : ℝ)) +
            Lbs * ‖thetaScheme B T D b σ g ξ n θ m ω‖) 2 P :=
          (memLp_const _).add (hVm.norm.const_mul Lbs)
        refine hdom.mono hbm_sm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        have hLbs : 0 ≤ Lbs := hA.hLbs_pos.le
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hA.b_linear_growth htm_le _
      have hmul : MemLp (fun ω ↦ WithLp.toLp 2 ((σ (gridTime T n m)
          (thetaScheme B T D b σ g ξ n θ m ω)).mulVec (brownianIncr B T n m ω).ofLp)) 2 P := by
        have hmul_sm : StronglyMeasurable (fun ω ↦ WithLp.toLp 2 ((σ (gridTime T n m)
            (thetaScheme B T D b σ g ξ n θ m ω)).mulVec (brownianIncr B T n m ω).ofLp)) := by
          refine ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
            (Measurable.of_eval fun i ↦ ?_)).stronglyMeasurable
          change Measurable (fun ω ↦ ∑ j : Fin r,
            σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) i j *
              (brownianIncr B T n m ω).ofLp j)
          refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
          have hσij : Measurable (fun ω ↦ σ (gridTime T n m)
              (thetaScheme B T D b σ g ξ n θ m ω) i j) :=
            ((hA.sigma_meas i j).comp
              (measurable_const.prodMk measurable_id)).comp hVm_sm.measurable
          have hBj : Measurable (fun ω ↦ (brownianIncr B T n m ω).ofLp j) :=
            (((hB.coord_isFilteredPreBrownianReal j).adapted _).mono (ℱ.le _) le_rfl).sub
              (((hB.coord_isFilteredPreBrownianReal j).adapted _).mono (ℱ.le _) le_rfl)
          exact hσij.mul hBj
        refine ((memLp_brownianIncr hB hc T n m).norm.const_mul Lbs).mono
          hmul_sm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.hLbs_pos.le (norm_nonneg _))]
        exact (norm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
          (hA.coeff_reg _ htm_le _ htm_le _ 0).2.2.2.2 (norm_nonneg _))
      let Xm : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
        thetaScheme B T D b σ g ξ n θ m ω +
          WithLp.toLp 2 ((σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω)).mulVec
            (brownianIncr B T n m ω).ofLp) +
          gridStep T n • b (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) +
          (θ * gridStep T n) • g (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω)
      have hXm : MemLp Xm 2 P :=
        ((hVm.add hmul).add (hbm.const_smul (gridStep T n))).add
          (hgm.const_smul (θ * gridStep T n))
      have hpos : 0 < (1 - θ) * gridStep T n := mul_pos (by linarith) (gridStep_pos hTpos hn)
      have hlt : (1 - θ) * gridStep T n < h₀ :=
        (mul_le_of_le_one_left (gridStep_nonneg T n) (by linarith)).trans_lt hh
      have hVm1 : MemLp (thetaScheme B T D b σ g ξ n θ (m + 1)) 2 P := by
        rw [memLp_two_iff_integrable_sq_norm hVm1_sm.aestronglyMeasurable]
        refine (hXm.norm.integrable_sq.add
            (integrable_const (2 * ((1 - θ) * gridStep T n) * K))).mono'
          (hVm1_sm.norm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact norm_sq_implicitStepSol_le hpos.le (hKg _ htm1_le)
          (hA.implicit_unique _ htm1_le (Xm ω) _ hpos hlt)
      have hgm1 : MemLp (fun ω ↦ g (gridTime T n (m + 1))
          (thetaScheme B T D b σ g ξ n θ (m + 1) ω)) 2 P := by
        have heq : (fun ω ↦ g (gridTime T n (m + 1)) (thetaScheme B T D b σ g ξ n θ (m + 1) ω)) =
            ((1 - θ) * gridStep T n)⁻¹ • (thetaScheme B T D b σ g ξ n θ (m + 1) - Xm) := by
          funext ω
          have hsub : thetaScheme B T D b σ g ξ n θ (m + 1) ω - Xm ω =
              ((1 - θ) * gridStep T n) •
                g (gridTime T n (m + 1)) (thetaScheme B T D b σ g ξ n θ (m + 1) ω) :=
            sub_eq_of_eq_add' (thetaScheme_eq hA hn hh hθ0 hθ1 hℓ ω)
          change _ = ((1 - θ) * gridStep T n)⁻¹ • (thetaScheme B T D b σ g ξ n θ (m + 1) ω - Xm ω)
          rw [hsub, inv_smul_smul₀ hpos.ne']
        rw [heq]; exact (hVm1.sub hXm).const_smul _
      exact ⟨hVm1, hgm1⟩

/-- Every iterate `thetaScheme ... ℓ` (`ℓ ≤ n`) lies in `L²(P)`. -/
theorem thetaScheme_memLp_two (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    MemLp (thetaScheme B T D b σ g ξ n θ ℓ) 2 P :=
  (thetaScheme_and_g_memLp_two hc hA hn hh hθ0 hθ1 ℓ hℓ).1

/-- Every drift evaluation `g (t_ℓ, thetaScheme ... ℓ)` (`ℓ ≤ n`) lies in `L²(P)`. -/
theorem g_thetaScheme_memLp_two (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    MemLp (fun ω ↦ g (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω)) 2 P :=
  (thetaScheme_and_g_memLp_two hc hA hn hh hθ0 hθ1 ℓ hℓ).2

end

/-! ### Section 4: Error Decomposition and Recursive Identity Eq. (23) -/

section
variable {Ω : Type*} (B : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
  (D : Set (EuclideanSpace ℝ (Fin d)))
  (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
  (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (ξ : EuclideanSpace ℝ (Fin d)) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))

/-- Approximation error $e^{(n,\theta)}(\ell) = V(t_\ell) - V^{(n,\theta)}(t_\ell)$. -/
@[expose] noncomputable def approxErr (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  V (gridTime T n ℓ) ω - thetaScheme B T D b σ g ξ n θ ℓ ω

/-- Definitional unfolding of `approxErr`. -/
lemma approxErr_def (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) :
    approxErr B T D b σ g ξ V n θ ℓ ω =
      V (gridTime T n ℓ) ω - thetaScheme B T D b σ g ξ n θ ℓ ω := rfl

/-- Diffusion discretization error
$R^{(n,\theta)}(\sigma, \ell) =
  (\sigma(t_\ell, V(t_\ell)) - \sigma(t_\ell, V^{(n,\theta)}(t_\ell))) \Delta B_\ell$. -/
@[expose] noncomputable def Rsigma (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((σ (gridTime T n ℓ) (V (gridTime T n ℓ) ω) -
    σ (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω)).mulVec
      (brownianIncr B T n ℓ ω).ofLp)

/-- Definitional unfolding of `Rsigma`. -/
lemma Rsigma_def (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) :
    Rsigma B T D b σ g ξ V n θ ℓ ω =
      WithLp.toLp 2 ((σ (gridTime T n ℓ) (V (gridTime T n ℓ) ω) -
        σ (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω)).mulVec
          (brownianIncr B T n ℓ ω).ofLp) := rfl

/-- Drift difference term
$R^{(n,\theta)}(b, \ell) = (b(t_\ell, V(t_\ell)) - b(t_\ell, V^{(n,\theta)}(t_\ell))) \Delta t$. -/
@[expose] noncomputable def Rb (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  gridStep T n • (b (gridTime T n ℓ) (V (gridTime T n ℓ) ω) -
    b (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω))

/-- Definitional unfolding of `Rb`. -/
lemma Rb_def (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) :
    Rb B T D b σ g ξ V n θ ℓ ω =
      gridStep T n • (b (gridTime T n ℓ) (V (gridTime T n ℓ) ω) -
        b (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω)) := rfl

/-- Singular-drift difference term
$R^{(n,\theta)}(g, \ell) = (g(t_\ell, V(t_\ell)) - g(t_\ell, V^{(n,\theta)}(t_\ell))) \Delta t$. -/
@[expose] noncomputable def Rg (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  gridStep T n • (g (gridTime T n ℓ) (V (gridTime T n ℓ) ω) -
    g (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω))

/-- Definitional unfolding of `Rg`. -/
lemma Rg_def (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) :
    Rg B T D b σ g ξ V n θ ℓ ω =
      gridStep T n • (g (gridTime T n ℓ) (V (gridTime T n ℓ) ω) -
        g (gridTime T n ℓ) (thetaScheme B T D b σ g ξ n θ ℓ ω)) := rfl

/-- Drift local truncation error
$r^{(n)}(b, \ell) = \int_{t_\ell}^{t_{\ell+1}} (b(s, V(s)) - b(t_\ell, V(t_\ell))) \, ds$. -/
@[expose] noncomputable def rb (n ℓ : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∫ s in Set.Ioc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
    (b s (V s ω) - b (gridTime T n ℓ) (V (gridTime T n ℓ) ω)) ∂nnvolume

/-- Definitional unfolding of `rb`. -/
lemma rb_def (n ℓ : ℕ) (ω : Ω) :
    rb T b V n ℓ ω = ∫ s in Set.Ioc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      (b s (V s ω) - b (gridTime T n ℓ) (V (gridTime T n ℓ) ω)) ∂nnvolume := rfl

/-- One-sided Lipschitz drift local truncation error
$r^{(n)}(g, \ell) = \int_{t_\ell}^{t_{\ell+1}}
  (g(s, V(s)) - \theta g(t_\ell, V(t_\ell)) - (1 - \theta) g(t_{\ell+1}, V(t_{\ell+1}))) \, ds$. -/
noncomputable def rg (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∫ s in Set.Ioc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
    (g s (V s ω) - θ • g (gridTime T n ℓ) (V (gridTime T n ℓ) ω) -
      (1 - θ) • g (gridTime T n (ℓ + 1)) (V (gridTime T n (ℓ + 1)) ω)) ∂nnvolume

/-- Definitional unfolding of `rg`. -/
lemma rg_def (n : ℕ) (θ : ℝ) (ℓ : ℕ) (ω : Ω) :
    rg T g V n θ ℓ ω =
      ∫ s in Set.Ioc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
        (g s (V s ω) - θ • g (gridTime T n ℓ) (V (gridTime T n ℓ) ω) -
          (1 - θ) • g (gridTime T n (ℓ + 1)) (V (gridTime T n (ℓ + 1)) ω)) ∂nnvolume := by
  unfold rg; rfl
end

/-- Diffusion local truncation error
$r^{(n)}(\sigma, \ell) =
  \int_{t_\ell}^{t_{\ell+1}} (\sigma(s, V(s)) - \sigma(t_\ell, V(t_\ell))) \, dB(s)$. -/
@[expose] noncomputable def rSigma {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (n ℓ : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    indepMultiIto hB
      (fun j s ω' ↦ if gridTime T n ℓ < s ∧ s ≤ gridTime T n (ℓ + 1) then
        σ s (V s ω') i j - σ (gridTime T n ℓ) (V (gridTime T n ℓ) ω') i j else 0)
      (gridTime T n (ℓ + 1)) ω

/-- Definitional unfolding of `rSigma`. -/
lemma rSigma_def {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (n ℓ : ℕ) (ω : Ω) :
    rSigma hB T σ V n ℓ ω = WithLp.toLp 2 fun i : Fin d ↦ indepMultiIto hB
      (fun j s ω' ↦ if gridTime T n ℓ < s ∧ s ≤ gridTime T n (ℓ + 1) then
        σ s (V s ω') i j - σ (gridTime T n ℓ) (V (gridTime T n ℓ) ω') i j else 0)
      (gridTime T n (ℓ + 1)) ω := rfl

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
  {B : Fin r → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
  {T : ℝ≥0} {D : Set (EuclideanSpace ℝ (Fin d))}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
  {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ξ : EuclideanSpace ℝ (Fin d)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Lbs h₀ : ℝ}

/-- At `ℓ = 0`, `approxErr ... 0 =ᵐ[P] 0`. -/
lemma approxErr_zero_ae (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) (n : ℕ) (θ : ℝ) :
    approxErr B T D b σ g ξ V n θ 0 =ᵐ[P] 0 := by
  filter_upwards [hA.isSol.zero_ae_eq hc] with ω h0; simp [approxErr, h0]

/-- Almost-sure pathwise `nnvolume`-integrability of `b(s, V(s))` and `g(s, V(s))` on `Iic T`. -/
private lemma ae_integrableOn_b_and_g (hA : Assump2 hB T D b σ g ξ V Lbs h₀) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s (V s ω)) (Set.Iic T) nnvolume ∧
      IntegrableOn (fun s ↦ g s (V s ω)) (Set.Iic T) nnvolume := by
  have hfinT : nnvolume (Set.Iic T) < ⊤ := by rw [nnvolume_Iic]; exact ENNReal.coe_lt_top
  filter_upwards [hA.isSol.ae_continuous,
    ae_all_iff.mpr fun i ↦ hA.isSol.ae_integrableOn_drift i] with ω hcont hdrift
  have hbg_int : IntegrableOn (fun s ↦ b s (V s ω) + g s (V s ω)) (Set.Iic T) nnvolume := by
    rw [show (fun s ↦ b s (V s ω) + g s (V s ω)) = fun s ↦ ∑ i : Fin d,
        ((b s (V s ω) + g s (V s ω)).ofLp i) • EuclideanSpace.single i (1 : ℝ) from
      funext fun s ↦ by ext j; simp [PiLp.add_apply, EuclideanSpace.single, Pi.single_apply]]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hdrift i).smul_const _
  have hb_int : IntegrableOn (fun s ↦ b s (V s ω)) (Set.Iic T) nnvolume := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine IntegrableOn.of_bound hfinT
      (hA.b_meas.comp (measurable_id.prodMk hcont.measurable)).aestronglyMeasurable
      (‖b 0 0‖ + Lbs * Real.sqrt (T : ℝ) + Lbs * max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hVs : ‖V s ω‖ ≤ max M 0 := (hM s ⟨zero_le, hs⟩).trans (le_max_left M 0)
    have hLbs : 0 ≤ Lbs := hA.hLbs_pos.le
    exact (hA.b_linear_growth hs (V s ω)).trans (by gcongr)
  exact ⟨hb_int, by
    rw [show (fun s ↦ g s (V s ω)) = fun s ↦ (b s (V s ω) + g s (V s ω)) - b s (V s ω) by
      ext s; simp]
    exact hbg_int.sub hb_int⟩

/-- Recursive error identity Eq. (23) (lines 1358–1368) for every `ℓ < n`. -/
theorem approxErr_succ_ae (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ < n) :
    ∀ᵐ ω ∂P, approxErr B T D b σ g ξ V n θ (ℓ + 1) ω =
      approxErr B T D b σ g ξ V n θ ℓ ω +
        Rsigma B T D b σ g ξ V n θ ℓ ω +
        Rb B T D b σ g ξ V n θ ℓ ω +
        θ • Rg B T D b σ g ξ V n θ ℓ ω +
        (1 - θ) • Rg B T D b σ g ξ V n θ (ℓ + 1) ω +
        rSigma hB T σ V n ℓ ω + rb T b V n ℓ ω + rg T g V n θ ℓ ω := by
  have := hB.isProbabilityMeasure
  set tℓ := gridTime T n ℓ; set tℓ1 := gridTime T n (ℓ + 1)
  have htℓ_le : tℓ ≤ tℓ1 := gridTime_mono T n (Nat.le_succ ℓ)
  have htℓ1_T : tℓ1 ≤ T := gridTime_le_T hℓ
  have htℓ_T : tℓ ≤ T := htℓ_le.trans htℓ1_T
  let τ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then tℓ else tℓ1
  have hτ : MonotoneOn τ (Set.Iic 1) := fun a ha b hb hab ↦ by
    dsimp [τ]; split_ifs <;> first | exact le_rfl | exact htℓ_le | (exfalso; omega)
  have hcoord_ito (i : Fin d) :
      ∀ᵐ ω ∂P, (rSigma hB T σ V n ℓ ω).ofLp i =
        (multiLocalItoIntegral hB (fun j s ω' ↦ clipTime T σ s (V s ω') i j) tℓ1 ω -
          multiLocalItoIntegral hB (fun j s ω' ↦ clipTime T σ s (V s ω') i j) tℓ ω) -
        ∑ j : Fin r, σ tℓ (V tℓ ω) i j * (B j tℓ1 ω - B j tℓ ω) := by
    have hbi (j : Fin r) := hA.brownianIntegrable_clipSigma i j
    have ha_sm (j : Fin r) : StronglyMeasurable[ℱ tℓ] (fun ω ↦ σ tℓ (V tℓ ω) i j) :=
      (@Measurable.comp Ω _ _ (ℱ tℓ) _ _ _ _
        ((hA.sigma_meas i j).comp (measurable_const.prodMk measurable_id))
        (hA.isSol.isStronglyPredictable.stronglyAdapted tℓ).measurable).stronglyMeasurable
    have ha_lp (j : Fin r) : MemLp (fun ω ↦ σ tℓ (V tℓ ω) i j) 2 P :=
      MemLp.of_bound ((ha_sm j).mono (ℱ.le _)).aestronglyMeasurable Lbs (.of_forall fun ω ↦
        (abs_entry_le_frobNorm (σ tℓ (V tℓ ω)) i j).trans
          (hA.coeff_reg tℓ htℓ_T tℓ htℓ_T (V tℓ ω) 0).2.2.2.2)
    have hsimp_bi (j : Fin r) :
        BrownianIntegrable ℱ P (simpleHolding τ 1 (fun _ ω ↦ σ tℓ (V tℓ ω) i j)) :=
      brownianIntegrable_simpleHolding
        (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; simpa [τ] using ha_sm j) (fun _ _ ↦ ha_lp j)
    have hdecomp (j : Fin r) :
        (fun s ω' ↦ if tℓ < s ∧ s ≤ tℓ1 then σ s (V s ω') i j - σ tℓ (V tℓ ω') i j else 0) =
        ((fun s ω' ↦ if s ≤ tℓ1 then clipTime T σ s (V s ω') i j else 0) -
          (fun s ω' ↦ if s ≤ tℓ then clipTime T σ s (V s ω') i j else 0)) -
          simpleHolding τ 1 (fun _ ω' ↦ σ tℓ (V tℓ ω') i j) := by
      ext s ω'
      simp only [Pi.sub_apply, simpleHolding_def, Finset.range_one, Finset.sum_singleton, τ,
        ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      by_cases hs1 : s ≤ tℓ1
      · by_cases hs0 : tℓ < s
        · have hmem : s ∈ Set.Ioc tℓ tℓ1 := ⟨hs0, hs1⟩
          rw [ite_eq_left ⟨hs0, hs1⟩, ite_eq_left hs1, ite_eq_right (not_le.mpr hs0),
            Set.indicator_of_mem hmem, clipTime_of_le (hs1.trans htℓ1_T), sub_zero]
        · have hnmem : s ∉ Set.Ioc tℓ tℓ1 := fun h ↦ hs0 h.1
          rw [ite_eq_right (fun h ↦ hs0 h.1), ite_eq_left hs1, ite_eq_left (le_of_not_gt hs0),
            Set.indicator_of_notMem hnmem, sub_self, sub_zero]
      · have hnmem : s ∉ Set.Ioc tℓ tℓ1 := fun h ↦ hs1 h.2
        rw [ite_eq_right (fun h ↦ hs1 h.2), ite_eq_right hs1,
          ite_eq_right (fun h ↦ hs1 (h.trans htℓ_le)),
          Set.indicator_of_notMem hnmem, sub_self, sub_zero]
    have hch (j : Fin r) :
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ if tℓ < s ∧ s ≤ tℓ1 then σ s (V s ω') i j - σ tℓ (V tℓ ω') i j else 0) tℓ1
          =ᵐ[P] fun ω ↦
            ((hB.coord_isFilteredPreBrownianReal j).localItoIntegral
              (fun s ω' ↦ clipTime T σ s (V s ω') i j) tℓ1 ω -
            (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
              (fun s ω' ↦ clipTime T σ s (V s ω') i j) tℓ ω) -
            σ tℓ (V tℓ ω) i j * (B j tℓ1 ω - B j tℓ ω) := by
      have hW := hB.coord_isFilteredPreBrownianReal j
      filter_upwards [
        (hW.itoIntegral_sub_indist (hc j)
          ((hbi j).ite_le_const tℓ1 |>.sub ((hbi j).ite_le_const tℓ)) (hsimp_bi j)).ae_eq_eval tℓ1,
        (hW.itoIntegral_sub_indist (hc j)
          ((hbi j).ite_le_const tℓ1) ((hbi j).ite_le_const tℓ)).ae_eq_eval tℓ1,
        (hW.itoIntegral_indicator_Iic_indist (hc j) (hbi j) tℓ1).ae_eq_eval tℓ1,
        (hW.itoIntegral_indicator_Iic_indist (hc j) (hbi j) tℓ).ae_eq_eval tℓ1,
        (hW.itoIntegral_simpleHolding_indist (hc j) hτ (a := fun _ ω ↦ σ tℓ (V tℓ ω) i j)
          (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; simpa [τ] using ha_sm j)
          (fun _ _ ↦ ha_lp j)).ae_eq_eval tℓ1,
        (hW.localItoIntegral_eq_itoIntegral_indist (hc j) (hbi j)).ae_eq_eval tℓ1,
        (hW.localItoIntegral_eq_itoIntegral_indist (hc j) (hbi j)).ae_eq_eval tℓ] with
        ω hs1 hs2 hi1' hi0' hsg' hl1 hl0
      rw [hdecomp j]; simp only [Pi.sub_apply] at hs1 hs2
      rw [hs1, hs2, hi1', hi0', min_self, min_eq_right htℓ_le, hsg', hl1, hl0]
      simp [simpleGains_def, τ, min_eq_left htℓ_le]
    filter_upwards [ae_all_iff.mpr hch] with ω hω
    simp only [rSigma, indepMultiIto_apply, multiLocalItoIntegral_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hω j
  filter_upwards [ae_all_iff.mpr fun i ↦ hA.isSol.ae_eq_coord i,
    ae_all_iff.mpr hcoord_ito, ae_integrableOn_b_and_g hA] with ω hsol hito ⟨hb_int, hg_int⟩
  have hIoc_b : IntegrableOn (fun s ↦ b s (V s ω)) (Set.Ioc tℓ tℓ1) nnvolume :=
    hb_int.mono_set (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr htℓ1_T))
  have hIoc_g : IntegrableOn (fun s ↦ g s (V s ω)) (Set.Ioc tℓ tℓ1) nnvolume :=
    hg_int.mono_set (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr htℓ1_T))
  have hIoc_meas : nnvolume.real (Set.Ioc tℓ tℓ1) = gridStep T n := by
    rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub htℓ_le]
    exact gridTime_succ_sub T n ℓ
  have hconst_int (v : EuclideanSpace ℝ (Fin d)) :
      IntegrableOn (fun _ : ℝ≥0 ↦ v) (Set.Ioc tℓ tℓ1) nnvolume :=
    integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hrb_eq : rb T b V n ℓ ω =
      (∫ s in Set.Ioc tℓ tℓ1, b s (V s ω) ∂nnvolume) - gridStep T n • b tℓ (V tℓ ω) := by
    change ∫ s in Set.Ioc tℓ tℓ1, (b s (V s ω) - b tℓ (V tℓ ω)) ∂nnvolume = _
    rw [integral_sub hIoc_b (hconst_int _), setIntegral_const, hIoc_meas]
  have hrg_eq : rg T g V n θ ℓ ω =
      (∫ s in Set.Ioc tℓ tℓ1, g s (V s ω) ∂nnvolume) -
        (θ * gridStep T n) • g tℓ (V tℓ ω) -
        ((1 - θ) * gridStep T n) • g tℓ1 (V tℓ1 ω) := by
    change ∫ s in Set.Ioc tℓ tℓ1,
      (g s (V s ω) - θ • g tℓ (V tℓ ω) - (1 - θ) • g tℓ1 (V tℓ1 ω)) ∂nnvolume = _
    have hsub_int : IntegrableOn (fun s ↦ g s (V s ω) - θ • g tℓ (V tℓ ω))
        (Set.Ioc tℓ tℓ1) nnvolume := hIoc_g.sub (hconst_int _)
    rw [integral_sub hsub_int (hconst_int _),
      integral_sub hIoc_g (hconst_int _), setIntegral_const, setIntegral_const, hIoc_meas,
      smul_smul, smul_smul, mul_comm (gridStep T n) θ, mul_comm (gridStep T n) (1 - θ)]
  have hV_diff : V tℓ1 ω - V tℓ ω =
      (∫ s in Set.Ioc tℓ tℓ1, b s (V s ω) ∂nnvolume) +
      (∫ s in Set.Ioc tℓ tℓ1, g s (V s ω) ∂nnvolume) +
      WithLp.toLp 2 ((σ tℓ (V tℓ ω)).mulVec (brownianIncr B T n ℓ ω).ofLp) +
      rSigma hB T σ V n ℓ ω := by
    ext i
    let proj_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hdisj : Disjoint (Set.Iic tℓ) (Set.Ioc tℓ tℓ1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
    have hbg_i_tℓ : IntegrableOn (fun s ↦ (b s (V s ω) + g s (V s ω)).ofLp i)
        (Set.Iic tℓ) nnvolume :=
      proj_i.integrable_comp ((hb_int.add hg_int).mono_set (Set.Iic_subset_Iic.mpr htℓ_T))
    have hbg_i_Ioc : IntegrableOn (fun s ↦ (b s (V s ω) + g s (V s ω)).ofLp i)
        (Set.Ioc tℓ tℓ1) nnvolume := proj_i.integrable_comp (hIoc_b.add hIoc_g)
    have hint_diff : (∫ s in Set.Iic tℓ1, (b s (V s ω) + g s (V s ω)).ofLp i ∂nnvolume) -
        (∫ s in Set.Iic tℓ, (b s (V s ω) + g s (V s ω)).ofLp i ∂nnvolume) =
        (∫ s in Set.Ioc tℓ tℓ1, b s (V s ω) ∂nnvolume).ofLp i +
          (∫ s in Set.Ioc tℓ tℓ1, g s (V s ω) ∂nnvolume).ofLp i := by
      rw [(Set.Iic_union_Ioc_eq_Iic htℓ_le).symm,
        setIntegral_union hdisj measurableSet_Ioc hbg_i_tℓ hbg_i_Ioc, add_sub_cancel_left]
      have hproj_add : ∫ s in Set.Ioc tℓ tℓ1, (b s (V s ω) + g s (V s ω)).ofLp i ∂nnvolume =
          (∫ s in Set.Ioc tℓ tℓ1, (b s (V s ω)).ofLp i ∂nnvolume) +
            ∫ s in Set.Ioc tℓ tℓ1, (g s (V s ω)).ofLp i ∂nnvolume := by
        simpa [PiLp.add_apply, proj_i] using
          integral_add (proj_i.integrable_comp hIoc_b) (proj_i.integrable_comp hIoc_g)
      rw [hproj_add]
      exact congrArg₂ (· + ·) (proj_i.integral_comp_comm hIoc_b) (proj_i.integral_comp_comm hIoc_g)
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.mulVec, dotProduct, brownianIncr_ofLp]
    linarith [hsol i tℓ1 htℓ1_T, hsol i tℓ htℓ_T, hint_diff, hito i]
  set Sℓ := thetaScheme B T D b σ g ξ n θ ℓ ω; set Sℓ1 := thetaScheme B T D b σ g ξ n θ (ℓ + 1) ω
  have hS_diff : Sℓ1 - Sℓ =
      WithLp.toLp 2 ((σ tℓ Sℓ).mulVec (brownianIncr B T n ℓ ω).ofLp) + gridStep T n • b tℓ Sℓ +
        (θ * gridStep T n) • g tℓ Sℓ + ((1 - θ) * gridStep T n) • g tℓ1 Sℓ1 :=
    sub_eq_of_eq_add' (by simpa only [add_assoc] using thetaScheme_eq hA hn hh hθ0 hθ1 hℓ ω)
  have hmul_sub : WithLp.toLp 2 ((σ tℓ (V tℓ ω)).mulVec (brownianIncr B T n ℓ ω).ofLp) -
      WithLp.toLp 2 ((σ tℓ Sℓ).mulVec (brownianIncr B T n ℓ ω).ofLp) =
      Rsigma B T D b σ g ξ V n θ ℓ ω := by
    ext i; change _ = ((σ tℓ (V tℓ ω) - σ tℓ Sℓ).mulVec (brownianIncr B T n ℓ ω).ofLp) i
    simp [Matrix.sub_mulVec]
  calc approxErr B T D b σ g ξ V n θ (ℓ + 1) ω = V tℓ1 ω - Sℓ1 := rfl
    _ = approxErr B T D b σ g ξ V n θ ℓ ω + (V tℓ1 ω - V tℓ ω) - (Sℓ1 - Sℓ) := by
        simp only [approxErr, Sℓ, Sℓ1]; abel
    _ = approxErr B T D b σ g ξ V n θ ℓ ω + Rsigma B T D b σ g ξ V n θ ℓ ω +
          Rb B T D b σ g ξ V n θ ℓ ω + θ • Rg B T D b σ g ξ V n θ ℓ ω +
          (1 - θ) • Rg B T D b σ g ξ V n θ (ℓ + 1) ω + rSigma hB T σ V n ℓ ω +
          rb T b V n ℓ ω + rg T g V n θ ℓ ω := by
      rw [hV_diff, hS_diff, hrb_eq, hrg_eq, ← hmul_sub]
      change _ = approxErr B T D b σ g ξ V n θ ℓ ω +
          (WithLp.toLp 2 ((σ tℓ (V tℓ ω)).mulVec (brownianIncr B T n ℓ ω).ofLp) -
            WithLp.toLp 2 ((σ tℓ Sℓ).mulVec (brownianIncr B T n ℓ ω).ofLp)) +
          gridStep T n • (b tℓ (V tℓ ω) - b tℓ Sℓ) +
          θ • (gridStep T n • (g tℓ (V tℓ ω) - g tℓ Sℓ)) +
          (1 - θ) • (gridStep T n • (g tℓ1 (V tℓ1 ω) - g tℓ1 Sℓ1)) + rSigma hB T σ V n ℓ ω +
          ((∫ s in Set.Ioc tℓ tℓ1, b s (V s ω) ∂nnvolume) - gridStep T n • b tℓ (V tℓ ω)) +
          ((∫ s in Set.Ioc tℓ tℓ1, g s (V s ω) ∂nnvolume) -
            (θ * gridStep T n) • g tℓ (V tℓ ω) - ((1 - θ) * gridStep T n) • g tℓ1 (V tℓ1 ω))
      simp only [smul_sub, smul_smul]; abel

end

/-! ### Uniform $L^2(P)$ Second-Moment Bound for `V` under `Assump2` -/

/-- Explicit Gronwall bound constant independent of the a priori bound `M`. -/
private noncomputable def gronwallBound (T : ℝ≥0) (A B : ℝ) : ℝ :=
  Nat.rec A (fun _ c ↦ 2 * (A + (1 + B * (T : ℝ)) * c)) (Nat.ceil (2 * B * (T : ℝ)) + 1)

/-- Subinterval-splitting Gronwall bound on `[0, T]` with constant independent of `M`. -/
private lemma integral_gronwall_of_bounded {T : ℝ≥0} {u : ℝ≥0 → ℝ} {A B M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu_meas : Measurable u) (hu_nn : ∀ t ≤ T, 0 ≤ u t) (hu_bdd : ∀ t ≤ T, u t ≤ M)
    (hrec : ∀ t ≤ T, u t ≤ A + B * ∫ s in Set.Ioc 0 t, u s ∂nnvolume) :
    0 ≤ gronwallBound T A B ∧ ∀ t ≤ T, u t ≤ gronwallBound T A B := by
  let N : ℕ := Nat.ceil (2 * B * (T : ℝ)) + 1; let δ : ℝ≥0 := T / (N : ℝ≥0)
  have hBδ : B * (δ : ℝ) ≤ 1 / 2 := by
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.ceil (2 * B * (T : ℝ)))
    have hN_ge : 2 * B * (T : ℝ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    change B * ((T : ℝ) / (N : ℝ)) ≤ 1 / 2; rw [← mul_div_assoc, div_le_iff₀ hNr]; linarith
  let C : ℕ → ℝ := Nat.rec A fun _ c ↦ 2 * (A + (1 + B * (T : ℝ)) * c)
  have hC_nn (k : ℕ) : 0 ≤ C k := by
    induction k with | zero => exact hA | succ k ih => dsimp only [C]; positivity
  have hstep : ∀ k ≤ N, ∀ t ≤ min ((k : ℝ≥0) * δ) T, u t ≤ C k := by
    intro k; induction k with
    | zero =>
      intro _ t ht; obtain rfl : t = 0 := le_antisymm (by simpa using ht) zero_le
      simpa [C] using hrec 0 zero_le
    | succ k ih =>
      intro hkN
      let a : ℝ≥0 := min (((k + 1 : ℕ) : ℝ≥0) * δ) T; let S : ℝ := sSup (u '' Set.Iic a)
      have hbdd : BddAbove (u '' Set.Iic a) :=
        ⟨M, fun _ ⟨t, ht, h⟩ ↦ h ▸ hu_bdd t (ht.trans (min_le_right _ _))⟩
      have hu_le_S {t : ℝ≥0} (ht : t ≤ a) : u t ≤ S := le_csSup hbdd ⟨t, ht, rfl⟩
      have h0a : (0 : ℝ≥0) ≤ a := zero_le
      have hSnn : 0 ≤ S := (hu_nn 0 zero_le).trans (hu_le_S h0a)
      have hS_le : S ≤ (A + (1 + B * (T : ℝ)) * C k) + (1 / 2) * S := by
        refine csSup_le ⟨u 0, 0, h0a, rfl⟩ ?_; rintro _ ⟨t, ht, rfl⟩
        have htT : t ≤ T := ht.trans (min_le_right _ _)
        by_cases htk : t ≤ (k : ℝ≥0) * δ
        · have hle := ih (Nat.le_of_succ_le hkN) t (le_min htk htT)
          have hBT : 0 ≤ B * (T : ℝ) * C k := mul_nonneg (mul_nonneg hB T.coe_nonneg) (hC_nn k)
          linarith
        · push Not at htk
          have hu_int : IntegrableOn u (Set.Ioc 0 t) nnvolume :=
            IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
              hu_meas.aestronglyMeasurable M ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
                rw [Real.norm_of_nonneg (hu_nn s (hs.2.trans htT))]
                exact hu_bdd s (hs.2.trans htT))
          have h0k : (0 : ℝ≥0) ≤ (k : ℝ≥0) * δ := zero_le
          have hsplit : ∫ s in Set.Ioc 0 t, u s ∂nnvolume =
              (∫ s in Set.Ioc 0 ((k : ℝ≥0) * δ), u s ∂nnvolume) +
              (∫ s in Set.Ioc ((k : ℝ≥0) * δ) t, u s ∂nnvolume) := by
            rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hu_int.mono_set (Set.Ioc_subset_Ioc_right htk.le))
              (hu_int.mono_set (Set.Ioc_subset_Ioc_left h0k)),
              Set.Ioc_union_Ioc_eq_Ioc h0k htk.le]
          have h1 := setIntegral_mono_on (hu_int.mono_set (Set.Ioc_subset_Ioc_right htk.le))
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s hs ↦
              ih (Nat.le_of_succ_le hkN) s (le_min hs.2 (hs.2.trans (htk.le.trans htT)))
          rw [setIntegral_const, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
            smul_eq_mul] at h1
          have h2 := setIntegral_mono_on (hu_int.mono_set (Set.Ioc_subset_Ioc_left h0k))
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s hs ↦ hu_le_S (hs.2.trans ht)
          rw [setIntegral_const, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
            smul_eq_mul] at h2
          have htle : t ≤ ((k + 1 : ℕ) : ℝ≥0) * δ := ht.trans (min_le_left _ _)
          have hsub : ((t - (k : ℝ≥0) * δ : ℝ≥0) : ℝ) ≤ (δ : ℝ) :=
            NNReal.coe_le_coe.mpr (tsub_le_iff_left.mpr (by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at htle; exact htle))
          have hrec_t := hrec t htT; rw [hsplit] at hrec_t
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add
            (h1.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (htk.le.trans htT))
              (hC_nn k)))
            (h2.trans (mul_le_mul_of_nonneg_right hsub hSnn))) hB, hC_nn k]
      intro t ht; exact (hu_le_S ht).trans (by linarith)
  refine ⟨hC_nn N, fun t ht ↦ hstep N le_rfl t (le_min ?_ ht)⟩
  have hNne : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Nat.ceil (2 * B * (T : ℝ)))
  rw [show (N : ℝ≥0) * δ = T from mul_div_cancel₀ T hNne]; exact ht

/-- Lifting `localItoIntegral` to `ℱ.ambientNullAugmentation P` yields an indistinguishable
process. -/
private lemma localItoIntegral_ambientNullAugmentation_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral H ≡ᵐ[P] hW.ambientNullAugmentation.localItoIntegral H := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ℱ' := ℱ.ambientNullAugmentation P; let hW' := hW.ambientNullAugmentation
  have hle : ℱ ≤ ℱ' := ℱ.le_ambientNullAugmentation P
  have hH' := locallyBrownianIntegrable_mono hle hH
  have hbi_eq {G : ℝ≥0 → Ω → ℝ} (hG : BrownianIntegrable ℱ P G) :
      hW.itoIntegral G ≡ᵐ[P] hW'.itoIntegral G := by
    have hG' : BrownianIntegrable ℱ' P G :=
      ⟨hG.isStronglyPredictable.mono (predictable_mono hle), hG.2⟩
    rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hG)
      (hW'.ae_continuous_itoIntegral hc hG')]
    intro t
    obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hG.exists_seq_simpleHolding_tendsto_eLpNorm
    have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
      MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hb m j hj ω)
    have herr' : Tendsto (fun m ↦ eLpNorm (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 -
        G p.1 p.2) 2 ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using herr t
    exact ae_eq_of_tendsto_eLpNorm_two
      (fun m ↦ hW.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha₂ m) t)
      (hW.memLp_itoIntegral hc hG t) (hW'.memLp_itoIntegral hc hG' t)
      ((hW.isBrownianItoIntegral_itoIntegral hc hG).tendsto_simpleGains t n τ a
        (fun m ↦ (hτ m).monotoneOn) ha ha₂ herr')
      ((hW'.isBrownianItoIntegral_itoIntegral hc hG').tendsto_simpleGains t n τ a
        (fun m ↦ (hτ m).monotoneOn) (fun m j hj ↦ (ha m j hj).mono (hle _)) ha₂ herr')
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  have hstep (k : ℕ) : stoppedProcess (hW.localItoIntegral H) (τ k) ≡ᵐ[P]
      stoppedProcess (hW'.localItoIntegral H) (τ k) :=
    (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
      (hτ_loc.isStoppingTime k) (hτ_bi k)).trans ((hbi_eq (hτ_bi k)).trans
        (hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH'
          (fun t ↦ hle t _ (hτ_loc.isStoppingTime k t))
          ⟨(hτ_bi k).isStronglyPredictable.mono (predictable_mono hle), (hτ_bi k).2⟩).symm)
  filter_upwards [ae_all_iff.mpr hstep, hτ_loc.tendsto_top] with ω hω htop t
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htop).1 (t : WithTop ℝ≥0) (WithTop.coe_lt_top t)).exists
  have hmin : (min (t : WithTop ℝ≥0) (τ k ω)).untopA = t := by rw [min_eq_left hk.le]; rfl
  simpa only [stoppedProcess, hmin] using hω k t

private lemma untopA_min_le_left (t : ℝ≥0) (u : WithTop ℝ≥0) :
    (min (t : WithTop ℝ≥0) u).untopA ≤ t := by
  cases u with
  | top => rw [min_top_right]; exact le_rfl
  | coe v => rw [← WithTop.coe_min]; exact min_le_left t v

private lemma coe_untopA_min_le_right (t : ℝ≥0) (u : WithTop ℝ≥0) :
    ((min (t : WithTop ℝ≥0) u).untopA : WithTop ℝ≥0) ≤ u := by
  cases u with
  | top => exact le_top
  | coe v => rw [← WithTop.coe_min]; exact WithTop.coe_le_coe.mpr (min_le_right t v)

private lemma untopA_min_le_iff (t s : ℝ≥0) (u : WithTop ℝ≥0) :
    (min (t : WithTop ℝ≥0) u).untopA ≤ s ↔ min (t : WithTop ℝ≥0) u ≤ (s : WithTop ℝ≥0) := by
  cases u with
  | top => rw [min_top_right]; exact WithTop.coe_le_coe.symm
  | coe v => rw [← WithTop.coe_min]; exact WithTop.coe_le_coe.symm

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
  {B : Fin r → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
  {T : ℝ≥0} {D : Set (EuclideanSpace ℝ (Fin d))}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
  {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ξ : EuclideanSpace ℝ (Fin d)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Lbs h₀ : ℝ}

/-- Under `Assump2`, the strong SDE solution `V` has a uniform $L^2(P)$ bound on `[0, T]`. -/
theorem Assump2.exists_sq_norm_bound_V
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) :
    ∃ M ≥ 0, ∀ t ≤ T, MemLp (V t) 2 P ∧ ∫ ω, ‖V t ω‖ ^ 2 ∂P ≤ M := by
  classical
  have := hB.isProbabilityMeasure
  rcases hA.g_growth with ⟨K, hKpos, hKg⟩
  let bad : Set Ω := {ω | ¬ (Continuous (fun t ↦ V t ω) ∧ V 0 ω = ξ ∧ (∀ t ≤ T, V t ω ∈ D) ∧
    (∀ i : Fin d, IntegrableOn (fun s ↦ (b s (V s ω) + g s (V s ω)).ofLp i)
      (Set.Iic T) nnvolume) ∧
    (∀ t ≤ T, ‖V t ω‖ ^ 2 - ‖ξ‖ ^ 2 =
      multiLocalItoIntegral hB
        (fun j s ω' ↦ 2 * ∑ i : Fin d, (V s ω').ofLp i * clipTime T σ s (V s ω') i j) t ω +
      ∫ s in Set.Iic t, (2 * ⟪V s ω, b s (V s ω) + g s (V s ω)⟫_ℝ +
        ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (V s ω) i j) ^ 2) ∂nnvolume))}
  have hbad_null : P bad = 0 := by
    rw [← ae_iff]
    filter_upwards [hA.isSol.ae_continuous, hA.isSol.zero_ae_eq hc, hA.ae_mem_D,
      ae_all_iff.mpr fun i ↦ hA.isSol.ae_integrableOn_drift i,
      hA.isSol.ito_norm_sq hc] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N, hbadN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hbad_null
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa using hN_null)
  let Vc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ if ω ∈ N then ξ else V t ω
  have hgood {ω : Ω} (hω : ω ∉ N) := not_not.mp (show ¬ (ω ∈ bad) from fun hb ↦ hω (hbadN hb))
  have hVc_cont (ω : Ω) : Continuous (fun t ↦ Vc t ω) := by
    by_cases hω : ω ∈ N <;> simp only [Vc, hω, ↓reduceIte]
    · exact continuous_const
    · exact (hgood hω).1
  have hVc_zero (ω : Ω) : Vc 0 ω = ξ := by
    by_cases hω : ω ∈ N <;> simp only [Vc, hω, ↓reduceIte]; exact (hgood hω).2.1
  have hVc_ae (t : ℝ≥0) : V t =ᵐ[P] Vc t := hN_ae.mono fun ω hω ↦ by simp [Vc, hω]
  let ℱ' := ℱ.ambientNullAugmentation P; let hB' := hB.ambientNullAugmentation
  have hV_ad : Adapted ℱ V := fun t ↦ (hA.isSol.isStronglyPredictable.stronglyAdapted t).measurable
  have hVc_ad : Adapted ℱ' Vc := hV_ad.ambientNullAugmentation_of_ae_eq
    (fun t ↦ Measurable.ite hN_meas measurable_const
      ((hA.isSol.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable) hVc_ae
  let Cb : ℝ := ‖b 0 0‖ + Lbs * Real.sqrt (T : ℝ)
  let C0 : ℝ := 2 * K + Lbs ^ 2 + Cb ^ 2; let C1 : ℝ := 1 + 2 * Lbs
  let A_gron : ℝ := ‖ξ‖ ^ 2 + C0 * (T : ℝ)
  have hC0_nn : 0 ≤ C0 := by positivity [hKpos.le]
  have hC1_nn : 0 ≤ C1 := by positivity [hA.hLbs_pos.le]
  have hA_gron_nn : 0 ≤ A_gron := by positivity
  let hit (R : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter (fun u ω' ↦ ‖Vc u ω'‖) (Set.Ici (R : ℝ)) 0
  have hnorm_ad : Adapted ℱ' (fun u ω ↦ ‖Vc u ω‖) :=
    fun t ↦ continuous_norm.measurable.comp (hVc_ad t)
  have hhit_stop (R : ℕ) : IsStoppingTime ℱ' (hit R) :=
    hnorm_ad.isStoppingTime_hittingAfter_of_isClosed (fun ω ↦ (hVc_cont ω).norm) isClosed_Ici 0
  have hVc_le_of_le_hit {R : ℕ} (hR : ‖ξ‖ + 1 ≤ (R : ℝ)) (ω : Ω) {s : ℝ≥0}
      (hs : (s : WithTop ℝ≥0) ≤ hit R ω) : ‖Vc s ω‖ ≤ (R : ℝ) := by
    have hlt (u : ℝ≥0) (hu : (u : WithTop ℝ≥0) < hit R ω) : ‖Vc u ω‖ ≤ (R : ℝ) := by
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge ((isClosed_Ici.hittingAfter_le_iff (hVc_cont ω).norm).mpr
        ⟨u, ⟨zero_le, le_rfl⟩, hgt.le⟩) hu
    rcases lt_or_eq_of_le hs with h | heq
    · exact hlt s h
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs_pos
      · rw [hVc_zero ω]; linarith
      · let seq : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) / ((k : ℝ≥0) + 1)) * s
        have hseq_lt (k : ℕ) : seq k < s :=
          (mul_lt_mul_of_pos_right
            ((div_lt_one (by positivity)).mpr (lt_add_one (k : ℝ≥0))) hs_pos).trans_eq (one_mul s)
        have hseq_t : Tendsto seq atTop (𝓝 s) := by
          have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
          rw [sub_zero] at h1
          have h2 := h1.mul_const (s : ℝ); rw [one_mul] at h2
          refine NNReal.tendsto_coe.mp (h2.congr fun k ↦ ?_)
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          simp only [seq, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
            NNReal.coe_one]; field_simp [hk1]; ring
        exact le_of_tendsto (((hVc_cont ω).norm.tendsto s).comp hseq_t)
          (.of_forall fun k ↦ hlt (seq k) ((WithTop.coe_lt_coe.mpr (hseq_lt k)).trans_eq heq))
  have hVc_pred : IsStronglyPredictable ℱ' Vc := by
    have hpredV := hA.isSol.isStronglyPredictable.mono
      (predictable_mono (ℱ.le_ambientNullAugmentation P))
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ'.predictable
    have hN0 := ℱ.measurableSet_ambientNullAugmentation_of_null P 0 hN_meas hN_null
    have hN_pred : MeasurableSet[ℱ'.predictable] ((Set.univ : Set ℝ≥0) ×ˢ N) := by
      have heq : ((Set.univ : Set ℝ≥0) ×ˢ N) =
          ({0} ×ˢ N) ∪ ⋃ k : ℕ, (Set.Ioc 0 (k : ℝ≥0) ×ˢ N) := by
        ext ⟨s, ω⟩; simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ioc]
        refine ⟨fun hω ↦ ?_, fun h ↦ h.elim (·.2) fun ⟨_, _, h2⟩ ↦ h2⟩
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs
        · exact Or.inl ⟨rfl, hω⟩
        · obtain ⟨k, hk⟩ := exists_nat_ge s; exact Or.inr ⟨k, ⟨hs, hk⟩, hω⟩
      rw [heq]
      exact (measurableSet_predictable_singleton_bot_prod hN0).union
        (MeasurableSet.iUnion fun k ↦ measurableSet_predictable_Ioc_prod 0 (k : ℝ≥0) hN0)
    have heq_f : Function.uncurry Vc = fun p : ℝ≥0 × Ω ↦
        if p ∈ ((Set.univ : Set ℝ≥0) ×ˢ N) then ξ else Function.uncurry V p := by
      ext ⟨s, ω⟩; simp [Vc]
    change StronglyMeasurable[ℱ'.predictable] (Function.uncurry Vc)
    rw [heq_f]; exact stronglyMeasurable_const.ite hN_pred hpredV
  have hVc_prod_meas := (hVc_pred.mono ℱ'.predictable_le_prod).measurable
  have hmin_hit_meas (R : ℕ) :
      Measurable (fun p : ℝ≥0 × Ω ↦ (min (p.1 : WithTop ℝ≥0) (hit R p.2)).untopA) := by
    have htau_m : Measurable (hit R) := measurable_of_Iic fun a ↦ by
      cases a with | top => simp | coe t => exact ℱ'.le t _ (hhit_stop R t)
    refine measurable_of_Iic fun t ↦ ?_
    have heq : (fun p : ℝ≥0 × Ω ↦ (min (p.1 : WithTop ℝ≥0) (hit R p.2)).untopA) ⁻¹' Set.Iic t =
        (fun p : ℝ≥0 × Ω ↦ min (p.1 : WithTop ℝ≥0) (hit R p.2)) ⁻¹' Set.Iic (t : WithTop ℝ≥0) := by
      ext ⟨s, ω⟩; exact untopA_min_le_iff s t (hit R ω)
    rw [heq]
    exact measurableSet_Iic.preimage
      ((WithTop.measurable_coe.comp measurable_fst).min (htau_m.comp measurable_snd))
  have hR_bound (R : ℕ) (hR : ‖ξ‖ + 1 ≤ (R : ℝ)) :
      0 ≤ gronwallBound T A_gron C1 ∧
      ∀ t ≤ T, ∫ ω, ‖Vc ((min (t : WithTop ℝ≥0) (hit R ω)).untopA) ω‖ ^ 2 ∂P ≤
        gronwallBound T A_gron C1 := by
    let H : Fin r → ℝ≥0 → Ω → ℝ := fun j s ω ↦
      2 * ∑ i : Fin d, (V s ω).ofLp i * clipTime T σ s (V s ω) i j
    let Hc : Fin r → ℝ≥0 → Ω → ℝ := fun j s ω ↦
      if (s : WithTop ℝ≥0) ≤ hit R ω then
        2 * ∑ i : Fin d, (Vc s ω).ofLp i * clipTime T σ s (Vc s ω) i j else 0
    have hHc_bi (j : Fin r) : BrownianIntegrable ℱ' P (Hc j) := by
      have hpred : IsStronglyPredictable ℱ' (fun s ω ↦
          2 * ∑ i : Fin d, (Vc s ω).ofLp i * clipTime T σ s (Vc s ω) i j) := by
        have hσ_m := hA.sigma_meas; let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ'.predictable
        have hsm : Measurable (fun p : ℝ≥0 × Ω ↦
            ∑ i : Fin d, (Vc p.1 p.2).ofLp i * clipTime T σ p.1 (Vc p.1 p.2) i j) := by
          refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
          have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hVc_pred.measurable
          have h2 : Measurable (fun p : ℝ≥0 × Ω ↦ clipTime T σ p.1 (Vc p.1 p.2) i j) := by
            have heq : (fun p : ℝ≥0 × Ω ↦ clipTime T σ p.1 (Vc p.1 p.2) i j) =
                fun p ↦ if p.1 ≤ T then σ p.1 (Vc p.1 p.2) i j else 0 := by
              ext ⟨s, ω⟩; by_cases hs : s ≤ T
              · simp [hs]
              · simp [hs, clipTime_of_gt (lt_of_not_ge hs)]
            rw [heq]
            exact Measurable.ite ((measurableSet_Iic (a := T)).preimage
                ℱ'.measurable_fst_predictable)
              ((hσ_m i j).comp (ℱ'.measurable_fst_predictable.prodMk hVc_pred.measurable))
              measurable_const
          exact h1.mul h2
        exact (measurable_const.mul hsm).stronglyMeasurable
      have hpred_stop := IsStronglyPredictable.ite_le hpred (hhit_stop R)
      refine ⟨hpred_stop, fun S ↦ ?_⟩
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) S)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      refine MemLp.of_bound (hpred_stop.mono ℱ'.predictable_le_prod).aestronglyMeasurable
        (2 * (R : ℝ) * Lbs) (.of_forall fun ⟨s, ω⟩ ↦ ?_)
      change |Hc j s ω| ≤ 2 * (R : ℝ) * Lbs; dsimp only [Hc]; split_ifs with hs
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hinner : ⟪Vc s ω, matrixCol (clipTime T σ s (Vc s ω)) j⟫_ℝ =
            ∑ i : Fin d, (Vc s ω).ofLp i * clipTime T σ s (Vc s ω) i j := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [matrixCol_apply, RCLike.inner_apply, conj_trivial, mul_comm]
        have hcol : ‖matrixCol (clipTime T σ s (Vc s ω)) j‖ ≤
            frobNorm (clipTime T σ s (Vc s ω)) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (frobNorm_nonneg _)]
          refine Real.sqrt_le_sqrt ?_; rw [EuclideanSpace.norm_sq_eq]
          simpa [matrixCol_apply, Real.norm_eq_abs, sq_abs] using
            sum_col_sq_le_frobNorm_sq (clipTime T σ s (Vc s ω)) j
        have hσ_bd : frobNorm (clipTime T σ s (Vc s ω)) ≤ Lbs := by
          by_cases hsT : s ≤ T
          · rw [clipTime_of_le hsT]; exact (hA.coeff_reg s hsT s hsT (Vc s ω) 0).2.2.2.2
          · rw [clipTime_of_gt (lt_of_not_ge hsT), frobNorm_zero]; exact hA.hLbs_pos.le
        have hcs := (abs_real_inner_le_norm (Vc s ω) (matrixCol (clipTime T σ s (Vc s ω)) j)).trans
          (mul_le_mul (hVc_le_of_le_hit hR ω hs) (hcol.trans hσ_bd) (norm_nonneg _)
            (Nat.cast_nonneg R))
        rw [hinner] at hcs; linarith
      · rw [abs_zero]; positivity [hA.hLbs_pos.le]
    have hH_loc_orig (j : Fin r) : LocallyBrownianIntegrable ℱ P (H j) := by
      have hterm (i : Fin d) :=
        (hA.isSol.locallyBrownianIntegrable_diff i j).mul_continuous_predictable
          (by let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
              exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
                hA.isSol.isStronglyPredictable.measurable).stronglyMeasurable)
          (hA.isSol.ae_continuous.mono fun ω hω ↦
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω)
      have hsum : LocallyBrownianIntegrable ℱ P
          (fun s ω ↦ ∑ i : Fin d, (V s ω).ofLp i * clipTime T σ s (V s ω) i j) := by
        refine Finset.induction_on (Finset.univ : Finset (Fin d))
          (by simpa using ((brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
            ⟨stronglyMeasurable_const, memLp_const (0 : ℝ)⟩).locallyBrownianIntegrable) ?_
        intro i s hi ih
        have heq : (fun t ω ↦ ∑ k ∈ insert i s, (V t ω).ofLp k * clipTime T σ t (V t ω) k j) =
            (fun t ω ↦ (V t ω).ofLp i * clipTime T σ t (V t ω) i j) +
            (fun t ω ↦ ∑ k ∈ s, (V t ω).ofLp k * clipTime T σ t (V t ω) k j) := by
          ext t ω; simp [Finset.sum_insert hi]
        rw [heq]; exact (hterm i).add ih
      exact hsum.const_mul 2
    have hH_loc (j : Fin r) := locallyBrownianIntegrable_mono (ℱ.le_ambientNullAugmentation P)
      (hH_loc_orig j)
    have hstop_eq :
        stoppedProcess (multiLocalItoIntegral hB H) (hit R) ≡ᵐ[P] indepMultiIto hB' Hc := by
      have h1 := hB'.stoppedProcess_multiLocalItoIntegral_indist hc hH_loc (hhit_stop R)
      have h2 := hB'.multiLocalItoIntegral_eq_indepMultiIto_indist hc hHc_bi
      have h3 : multiLocalItoIntegral hB H ≡ᵐ[P] multiLocalItoIntegral hB' H := by
        filter_upwards [ae_all_iff.mpr fun j ↦ localItoIntegral_ambientNullAugmentation_indist
          (hB.coord_isFilteredPreBrownianReal j) (hc j) (hH_loc_orig j)] with ω hω t
        simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω j t
      have h4 : multiLocalItoIntegral hB'
          (fun j s ω ↦ if (s : WithTop ℝ≥0) ≤ hit R ω then H j s ω else 0) ≡ᵐ[P]
          multiLocalItoIntegral hB' Hc := by
        filter_upwards [ae_all_iff.mpr fun j ↦
          (hB'.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist (hc j)
            ((hH_loc j).ite_le (hhit_stop R)) (hHc_bi j).isStronglyPredictable fun _ ↦
              hN_ae.mono fun ω hω ↦ .of_forall fun s ↦ by
                simp only [H, Hc, Vc, hω, ↓reduceIte]] with ω hω t
        simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω j t
      filter_upwards [h1, h2, h3, h4] with ω h1ω h2ω h3ω h4ω t
      change multiLocalItoIntegral hB H ((min (t : WithTop ℝ≥0) (hit R ω)).untopA) ω = _
      rw [h3ω _]; exact (h1ω t).trans ((h4ω t).trans (h2ω t))
    let Xstop : ℝ≥0 → Ω → ℝ := fun t ω ↦ ‖Vc ((min (t : WithTop ℝ≥0) (hit R ω)).untopA) ω‖ ^ 2
    have hXstop_meas : Measurable (Function.uncurry Xstop) :=
      (continuous_norm.pow 2).measurable.comp
        (hVc_prod_meas.comp ((hmin_hit_meas R).prodMk measurable_snd))
    have hXstop_le (t : ℝ≥0) (ω : Ω) : Xstop t ω ≤ (R : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (hVc_le_of_le_hit hR ω (coe_untopA_min_le_right t (hit R ω))) 2
    have hX_t_int (t : ℝ≥0) : Integrable (Xstop t) P :=
      Integrable.of_bound
        (hXstop_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((R : ℝ) ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hXstop_le t ω)
    refine integral_gronwall_of_bounded (M := (R : ℝ) ^ 2) hA_gron_nn hC1_nn
      hXstop_meas.stronglyMeasurable.integral_prod_right.measurable
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun t _ ↦ (integral_mono (hX_t_int t) (integrable_const _) (hXstop_le t)).trans_eq (by simp))
      fun t ht ↦ ?_
    have hae_pt : ∀ᵐ ω ∂P, Xstop t ω ≤
        A_gron + indepMultiIto hB' Hc t ω + C1 * ∫ s in Set.Ioc 0 t, Xstop s ω ∂nnvolume := by
      filter_upwards [hN_ae, hstop_eq.ae_eq_eval t] with ω hω hst
      obtain ⟨hcont_ω, _, hD, hdrift_ω, hito⟩ := hgood hω
      set t' : ℝ≥0 := (min (t : WithTop ℝ≥0) (hit R ω)).untopA
      have ht'_le_t := untopA_min_le_left t (hit R ω)
      have ht'_le_τ := coe_untopA_min_le_right t (hit R ω)
      have ht'_le_T : t' ≤ T := ht'_le_t.trans ht
      have hito' := hito t' ht'_le_T
      have hX_eq : Xstop t ω = ‖V t' ω‖ ^ 2 := by simp [Xstop, Vc, hω, t']
      have hdrift_bd : ∫ s in Set.Iic t',
          (2 * ⟪V s ω, b s (V s ω) + g s (V s ω)⟫_ℝ +
            ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (V s ω) i j) ^ 2) ∂nnvolume ≤
          C0 * (T : ℝ) + C1 * ∫ s in Set.Ioc 0 t, Xstop s ω ∂nnvolume := by
        rw [show nnvolume.restrict (Set.Iic t') = nnvolume.restrict (Set.Ioc 0 t') by
          rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl]
        have hX_int_t : IntegrableOn (fun s ↦ Xstop s ω) (Set.Ioc 0 t) nnvolume :=
          IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            (hXstop_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
            ((R : ℝ) ^ 2) (.of_forall fun s ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hXstop_le s ω)
        have hdom_int : IntegrableOn (fun s : ℝ≥0 ↦ C0 + C1 * Xstop s ω) (Set.Ioc 0 t') nnvolume :=
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).add
            ((hX_int_t.mono_set (Set.Ioc_subset_Ioc_right ht'_le_t)).const_mul C1)
        have hpt (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 t') :
            2 * ⟪V s ω, b s (V s ω) + g s (V s ω)⟫_ℝ +
              ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (V s ω) i j) ^ 2 ≤
              C0 + C1 * Xstop s ω := by
          have hs_T : s ≤ T := hs.2.trans ht'_le_T
          have hXs : Xstop s ω = ‖V s ω‖ ^ 2 := by
            have hmin : (min (s : WithTop ℝ≥0) (hit R ω)).untopA = s := by
              rw [min_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans ht'_le_τ)]; rfl
            change ‖Vc ((min (s : WithTop ℝ≥0) (hit R ω)).untopA) ω‖ ^ 2 = ‖V s ω‖ ^ 2
            rw [hmin]; simp [Vc, hω]
          rw [hXs, inner_add_right, mul_add]
          have hσb : ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (V s ω) i j) ^ 2 ≤ Lbs ^ 2 := by
            rw [clipTime_of_le hs_T, ← frobNorm_sq]
            exact pow_le_pow_left₀ (frobNorm_nonneg _)
              (hA.coeff_reg s hs_T s hs_T (V s ω) 0).2.2.2.2 2
          dsimp only [C0, C1]
          nlinarith [hKg s hs_T (V s ω) (hD s hs_T), real_inner_le_norm (V s ω) (b s (V s ω)),
            mul_le_mul_of_nonneg_left (hA.b_linear_growth hs_T (V s ω)) (norm_nonneg (V s ω)),
            sq_nonneg (‖V s ω‖ - Cb)]
        have h1_int : IntegrableOn (fun s ↦ 2 * ⟪V s ω, b s (V s ω) + g s (V s ω)⟫_ℝ)
            (Set.Ioc 0 t') nnvolume := by
          have heq : (fun s ↦ 2 * ⟪V s ω, b s (V s ω) + g s (V s ω)⟫_ℝ) =
              fun s ↦ 2 * ∑ i : Fin d, (V s ω).ofLp i * (b s (V s ω) + g s (V s ω)).ofLp i := by
            ext s; rw [PiLp.inner_apply]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
          rw [heq]; refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul 2
          have hdi : IntegrableOn (fun s ↦ (b s (V s ω) + g s (V s ω)).ofLp i)
              (Set.Ioc 0 t') nnvolume :=
            (hdrift_ω i).mono_set
              (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr ht'_le_T))
          refine (hdi.norm.const_mul (R : ℝ)).mono'
            ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
              hcont_ω).measurable.aestronglyMeasurable).mul hdi.aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_right ((show |(V s ω).ofLp i| ≤ ‖V s ω‖ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (V s ω) i).trans ?_) (abs_nonneg _)
          simpa [Vc, hω] using hVc_le_of_le_hit hR ω ((WithTop.coe_le_coe.mpr hs.2).trans ht'_le_τ)
        have h2_int : IntegrableOn (fun s ↦
            ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (V s ω) i j) ^ 2)
            (Set.Ioc 0 t') nnvolume := by
          have h2_m : Measurable (fun s ↦
              ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (V s ω) i j) ^ 2) :=
            Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ by
              have heq : (fun s ↦ (clipTime T σ s (V s ω) i j) ^ 2) =
                  fun s ↦ (if s ≤ T then σ s (V s ω) i j else 0) ^ 2 := by
                ext s; by_cases hs : s ≤ T
                · simp [hs]
                · simp [hs, clipTime_of_gt (lt_of_not_ge hs)]
              rw [heq]
              exact (Measurable.ite (measurableSet_Iic (a := T))
                ((hA.sigma_meas i j).comp (measurable_id.prodMk hcont_ω.measurable))
                measurable_const).pow_const 2
          refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            h2_m.aestronglyMeasurable (Lbs ^ 2)
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
          have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin r, (clipTime T σ s (V s ω) i j) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          rw [Real.norm_of_nonneg hnn, clipTime_of_le (hs.2.trans ht'_le_T), ← frobNorm_sq]
          exact pow_le_pow_left₀ (frobNorm_nonneg _)
            (hA.coeff_reg s (hs.2.trans ht'_le_T) s (hs.2.trans ht'_le_T) (V s ω) 0).2.2.2.2 2
        have hstep1 := setIntegral_mono_on (h1_int.add h2_int) hdom_int measurableSet_Ioc hpt
        simp only [Pi.add_apply] at hstep1
        have hdom_eval : ∫ s in Set.Ioc 0 t', (C0 + C1 * Xstop s ω) ∂nnvolume =
            C0 * (t' : ℝ) + C1 * ∫ s in Set.Ioc 0 t', Xstop s ω ∂nnvolume := by
          rw [integral_add (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            ((hX_int_t.mono_set (Set.Ioc_subset_Ioc_right ht'_le_t)).const_mul C1),
            setIntegral_const, integral_const_mul, Measure.real, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, smul_eq_mul, mul_comm (t' : ℝ) C0]
        have hIoc_mono : ∫ s in Set.Ioc 0 t', Xstop s ω ∂nnvolume ≤
            ∫ s in Set.Ioc 0 t, Xstop s ω ∂nnvolume :=
          setIntegral_mono_set hX_int_t (.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht'_le_t))
        linarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht'_le_T) hC0_nn,
          mul_le_mul_of_nonneg_left hIoc_mono hC1_nn]
      have hM_eq : multiLocalItoIntegral hB H t' ω = indepMultiIto hB' Hc t ω := hst
      rw [hX_eq]; dsimp only [A_gron]; linarith
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hX_prod_int : Integrable (Function.uncurry Xstop)
        ((nnvolume.restrict (Set.Ioc 0 t)).prod P) :=
      Integrable.of_bound hXstop_meas.aestronglyMeasurable ((R : ℝ) ^ 2) (.of_forall fun p ↦ by
        change ‖Xstop p.1 p.2‖ ≤ (R : ℝ) ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hXstop_le p.1 p.2)
    have hM_int := (hB'.martingale_indepMultiIto hc hHc_bi).integrable t
    have hIoc_int := hX_prod_int.integral_prod_right
    have hmono := integral_mono_ae (hX_t_int t)
      (((integrable_const A_gron).add hM_int).add (hIoc_int.const_mul C1)) hae_pt
    have hadd1 := integral_add ((integrable_const A_gron).add hM_int) (hIoc_int.const_mul C1)
    have hadd2 := integral_add (integrable_const A_gron) hM_int
    have hconst : ∫ _ : Ω, A_gron ∂P = A_gron := by rw [integral_const, probReal_univ]; simp
    have hM0 := hB'.integral_indepMultiIto_eq_zero hc hHc_bi t
    have hswap : ∫ ω, C1 * ∫ s in Set.Ioc 0 t, Xstop s ω ∂nnvolume ∂P =
        C1 * ∫ s in Set.Ioc 0 t, (∫ ω, Xstop s ω ∂P) ∂nnvolume := by
      rw [integral_const_mul, ← integral_integral_swap hX_prod_int]
    simp only [Pi.add_apply, Function.uncurry_apply_pair] at hmono hadd1 hadd2
    change ∫ ω, Xstop t ω ∂P ≤ A_gron + C1 * ∫ s in Set.Ioc 0 t, (∫ ω, Xstop s ω ∂P) ∂nnvolume
    linarith
  let R₀ : ℕ := Nat.ceil (‖ξ‖ + 1)
  have hM_nn : 0 ≤ gronwallBound T A_gron C1 := (hR_bound R₀ (Nat.le_ceil _)).1
  refine ⟨gronwallBound T A_gron C1, hM_nn, fun t ht ↦ ?_⟩
  have hVt_sm : StronglyMeasurable (V t) :=
    (hA.isSol.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)
  have hlint : ∫⁻ ω, ‖Vc t ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (gronwallBound T A_gron C1) := by
    let f : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
      ‖Vc ((min (t : WithTop ℝ≥0) (hit (R₀ + k) ω)).untopA) ω‖ₑ ^ (2 : ℝ)
    have hf_m (k : ℕ) : Measurable (f k) :=
      ((hVc_prod_meas.comp (((hmin_hit_meas (R₀ + k)).comp
        (measurable_const.prodMk measurable_id)).prodMk measurable_id)).eNorm).pow_const (2 : ℝ)
    have hf_lim (ω : Ω) : Tendsto (fun k ↦ f k ω) atTop (𝓝 (‖Vc t ω‖ₑ ^ (2 : ℝ))) := by
      obtain ⟨Bω, hBω⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        (hVc_cont ω).continuousOn
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max Bω 0)
      refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop k₀).mono fun k hk ↦ ?_)
      have hτ_gt : (t : WithTop ℝ≥0) < hit (R₀ + k) ω := by
        by_contra hle; push Not at hle
        obtain ⟨u, hu, huR⟩ := (isClosed_Ici.hittingAfter_le_iff (hVc_cont ω).norm).mp hle
        have h1 : (k₀ : ℝ) ≤ ((R₀ + k : ℕ) : ℝ) := by
          exact_mod_cast hk.trans (Nat.le_add_left k R₀)
        linarith [hBω u ⟨hu.1, hu.2.trans ht⟩, Set.mem_Ici.mp huR, le_max_left Bω 0]
      change ‖Vc t ω‖ₑ ^ (2 : ℝ) = f k ω; dsimp only [f]
      rw [show (min (t : WithTop ℝ≥0) (hit (R₀ + k) ω)).untopA = t by
        rw [min_eq_left hτ_gt.le]; rfl]
    have hfatou : ∫⁻ ω, ‖Vc t ω‖ₑ ^ (2 : ℝ) ∂P ≤ liminf (fun k ↦ ∫⁻ ω, f k ω ∂P) atTop := by
      rw [show (fun ω ↦ ‖Vc t ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ liminf (fun k ↦ f k ω) atTop from
        funext fun ω ↦ (hf_lim ω).liminf_eq.symm]
      exact lintegral_liminf_le hf_m
    refine hfatou.trans (liminf_le_of_frequently_le' (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun k ↦ ?_)))
    have hRk : ‖ξ‖ + 1 ≤ ((R₀ + k : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right R₀ k)
    have hf_eq (ω : Ω) :
        f k ω = ENNReal.ofReal (‖Vc ((min (t : WithTop ℝ≥0) (hit (R₀ + k) ω)).untopA) ω‖ ^ 2) := by
      dsimp only [f]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    have hf_int : Integrable (fun ω ↦
        ‖Vc ((min (t : WithTop ℝ≥0) (hit (R₀ + k) ω)).untopA) ω‖ ^ 2) P :=
      Integrable.of_bound ((hf_m k).ennreal_toReal.aestronglyMeasurable.congr
        (.of_forall fun ω ↦ by dsimp only; rw [hf_eq ω, ENNReal.toReal_ofReal (sq_nonneg _)]))
        (((R₀ + k : ℕ) : ℝ) ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hVc_le_of_le_hit hRk ω (coe_untopA_min_le_right t _)) 2)
    simp_rw [hf_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hR_bound (R₀ + k) hRk).2 t ht)
  have hlint_V : ∫⁻ ω, ‖V t ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (gronwallBound T A_gron C1) :=
    (lintegral_congr_ae ((hVc_ae t).mono fun ω hω ↦ by show _ = _; rw [hω])).trans_le hlint
  have heq_V : (fun ω ↦ ENNReal.ofReal (‖V t ω‖ ^ 2)) = fun ω ↦ ‖V t ω‖ₑ ^ (2 : ℝ) :=
    funext fun ω ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  have hsq_int : Integrable (fun ω ↦ ‖V t ω‖ ^ 2) P :=
    ⟨(hVt_sm.norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
        (heq_V ▸ hlint_V.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hVt_sm.aestronglyMeasurable).mpr hsq_int,
    (ENNReal.ofReal_le_ofReal_iff hM_nn).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _), heq_V]
  exact hlint_V

/-- Under `Assump2`, `V t` lies in `L²(P)` for every `t ≤ T`. -/
theorem Assump2.memLp_two_V (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {t : ℝ≥0} (ht : t ≤ T) : MemLp (V t) 2 P :=
  (hA.exists_sq_norm_bound_V hc).choose_spec.2 t ht |>.1

end
end
end Papers.arxiv_2410_10457
