module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lamperski, Siddharth Salapaka,
   "Function Gradient Approximation with Random Shallow ReLU Networks with Control
   Applications", arXiv:2410.05071 (v1), https://arxiv.org/abs/2410.05071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Papers.arxiv_2410_05071.Defs

/-!
# Gradient Approximation by Random Shallow ReLU Networks (Section II-C, Lemma 3)

Formalizes Section II-C (lines 445–625) of `arXiv:2410.05071v1`:
1. A.e. Fréchet gradient of `shallowReluNet` and `importanceSamplingNet` (lines 446–453).
2. Linear halfspace class $\mathcal{L}$ and VC-dimension bound $\mathrm{VC}(\mathcal{L}) \le n + 1$
   (lines 545–569, Wainwright Proposition 4.20 & Sauer–Shelah Theorem).
3. Directional class $\mathcal{H}_v$, evaluation finset cardinality (Equation (7)), Rademacher
   complexity bound (line 572), and directional concentration (Equation (8), lines 483–584).
4. Union bound over the standard basis $e_1, \dots, e_n$ and Lemma 3 (`\label{lem:gradApprox}`,
   lines 460–478 & 586–624).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Gradient Topology

namespace Papers.arxiv_2410_05071

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### 1. Almost-Everywhere Fréchet Gradient of Shallow ReLU Networks (Lines 446–453) -/

/-- Every affine hyperplane $\{x \in \mathbb{R}^n \mid \langle \alpha, x \rangle = t\}$ with
$\alpha \in \mathbb{S}^{n-1}$ has Lebesgue measure zero. -/
theorem volume_hyperplane_unitSphere_eq_zero {n : ℕ} (α : UnitSphere n) (t : ℝ) :
    (volume : Measure (Euc n)) {x : Euc n | ⟪(α : Euc n), x⟫ = t} = 0 := by
  let v : Euc n := (α : Euc n)
  let L : Euc n →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  have hv_inner : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_coe_unitSphere, one_pow]
  have hv_mem : v ∉ LinearMap.ker L := by change ⟪v, v⟫ ≠ 0; rw [hv_inner]; exact one_ne_zero
  have hker : (volume : Measure (Euc n)) (LinearMap.ker L : Set _) = 0 :=
    Measure.addHaar_submodule volume _ (fun htop ↦ hv_mem (htop ▸ Submodule.mem_top))
  have hset : {x : Euc n | ⟪v, x⟫ = t} = (fun x ↦ x + -(t • v)) ⁻¹' (LinearMap.ker L : Set _) := by
    ext x; change ⟪v, x⟫ = t ↔ ⟪v, x + -(t • v)⟫ = 0
    rw [inner_add_right, inner_neg_right, inner_smul_right, hv_inner, mul_one,
      ← sub_eq_add_neg, sub_eq_zero]
  rw [hset, measure_preimage_add_right, hker]

/-- For any finite sample $\theta : \mathrm{Fin}\,m \to \mathbb{S}^{n-1} \times \mathbb{R}$,
Lebesgue-a.e. $x \in \mathbb{R}^n$ avoids all hyperplanes $\langle \alpha_i, x \rangle = t_i$. -/
theorem ae_forall_inner_ne_sampleParam {n m : ℕ} (θ : Fin m → SampleParam n) :
    ∀ᵐ x : Euc n ∂volume, ∀ i : Fin m, ⟪((θ i).1 : Euc n), x⟫ ≠ (θ i).2 := by
  rw [ae_all_iff]; intro i; rw [ae_iff]
  simpa [Classical.not_not] using volume_hyperplane_unitSphere_eq_zero (θ i).1 (θ i).2

/-- Scalar ReLU $\sigma(u) = \max(0, u)$ has derivative $\mathbf{1}(u \ge 0)$ at $u \ne 0$. -/
theorem hasDerivAt_relu_of_ne_zero {u : ℝ} (hu : u ≠ 0) : HasDerivAt Real.relu (reluStep u) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · rw [reluStep_of_neg hneg]; refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hneg] with y hy using Real.relu_of_nonpos hy.le
  · rw [reluStep_of_nonneg hpos.le]; refine (hasDerivAt_id u).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with y hy using Real.relu_of_nonneg hy.le

/-- Single ReLU neuron $x \mapsto \sigma(\langle \alpha, x \rangle - t)$ has Fréchet derivative
$\sigma'(\langle \alpha, x \rangle - t)\langle \alpha, \cdot \rangle$ when
$\langle \alpha, x \rangle \ne t$. -/
theorem hasFDerivAt_relu_inner_sub {n : ℕ} (α : UnitSphere n) (t : ℝ)
    {x : Euc n} (hx : ⟪(α : Euc n), x⟫ ≠ t) :
    HasFDerivAt (fun y : Euc n ↦ Real.relu (⟪α.1, y⟫ - t))
      (innerSL ℝ (reluStep (⟪α.1, x⟫ - t) • α.1)) x := by
  have hlin : HasFDerivAt (fun y : Euc n ↦ ⟪α.1, y⟫ - t) (innerSL ℝ α.1) x := by
    simpa using ((innerSL ℝ α.1).hasFDerivAt).sub_const t
  rw [map_smul]; exact (hasDerivAt_relu_of_ne_zero (sub_ne_zero.mpr hx)).comp_hasFDerivAt x hlin

/-- Outside $\langle \alpha_i, x \rangle = t_i$, `shallowReluNet a b c θ` has Fréchet derivative
`innerSL ℝ (shallowReluGrad a c θ x)`. -/
theorem hasFDerivAt_shallowReluNet {n m : ℕ} (a : Euc n) (b : ℝ) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) {x : Euc n} (hx : ∀ i : Fin m, ⟪((θ i).1 : Euc n), x⟫ ≠ (θ i).2) :
    HasFDerivAt (shallowReluNet a b c θ) (innerSL ℝ (shallowReluGrad a c θ x)) x := by
  have haff : HasFDerivAt (fun y : Euc n ↦ ⟪a, y⟫ + b) (innerSL ℝ a) x := by
    simpa using ((innerSL ℝ a).hasFDerivAt).add_const b
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasFDerivAt (fun y : Euc n ↦ c i * Real.relu (⟪(θ i).1.1, y⟫ - (θ i).2))
        (innerSL ℝ ((c i * reluStep (⟪(θ i).1.1, x⟫ - (θ i).2)) • (θ i).1.1)) x := fun i _ ↦ by
    have h1 := (hasFDerivAt_relu_inner_sub (θ i).1 (θ i).2 (hx i)).const_mul (c i)
    rw [map_smul, smul_smul] at h1; rw [map_smul]; exact h1
  have hsum : HasFDerivAt (fun y : Euc n ↦ ∑ i : Fin m, c i * Real.relu (⟪(θ i).1.1, y⟫ - (θ i).2))
      (∑ i : Fin m, innerSL ℝ ((c i * reluStep (⟪(θ i).1.1, x⟫ - (θ i).2)) • (θ i).1.1)) x := by
    convert HasFDerivAt.sum hterm using 1; ext y; simp
  rw [shallowReluGrad_def, map_add, map_sum]; exact haff.add hsum

/-- Outside $\langle \alpha_i, x \rangle = t_i$, the Fréchet gradient of `shallowReluNet a b c θ`
at $x$ equals `shallowReluGrad a c θ x`. -/
theorem gradient_shallowReluNet_eq {n m : ℕ} (a : Euc n) (b : ℝ) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) {x : Euc n} (hx : ∀ i : Fin m, ⟪((θ i).1 : Euc n), x⟫ ≠ (θ i).2) :
    ∇ (shallowReluNet a b c θ) x = shallowReluGrad a c θ x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_shallowReluNet a b c θ hx)).gradient

/-- Outside $\langle \alpha_i, x \rangle = t_i$,
$\nabla (\mathrm{importanceSamplingNet}\,a\,b\,g\,P\,\theta)(x) =
\mathrm{importanceSamplingGrad}\,a\,g\,P\,\theta\,x$ (lines 446–452). -/
theorem gradient_importanceSamplingNet_eq {n m : ℕ} (a : Euc n) (b : ℝ) (g P : SampleParam n → ℝ)
    (θ : Fin m → SampleParam n) {x : Euc n} (hx : ∀ i : Fin m, ⟪((θ i).1 : Euc n), x⟫ ≠ (θ i).2) :
    ∇ (importanceSamplingNet a b g P θ) x = importanceSamplingGrad a g P θ x := by
  have hfun : importanceSamplingNet a b g P θ = shallowReluNet a b (importanceCoeffs g P θ) θ :=
    funext fun y ↦ (shallowReluNet_importanceCoeffs a b g P θ y).symm
  rw [hfun, gradient_shallowReluNet_eq a b (importanceCoeffs g P θ) θ hx,
    shallowReluGrad_importanceCoeffs]

/-- For every sample $\theta$, $\nabla (\mathrm{shallowReluNet}\,a\,b\,c\,\theta)(x) =
\mathrm{shallowReluGrad}\,a\,c\,\theta\,x$ for Lebesgue-a.e. $x \in \mathbb{R}^n$. -/
theorem ae_gradient_shallowReluNet_eq {n m : ℕ} (a : Euc n) (b : ℝ) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) :
    ∀ᵐ x : Euc n ∂volume, ∇ (shallowReluNet a b c θ) x = shallowReluGrad a c θ x := by
  filter_upwards [ae_forall_inner_ne_sampleParam θ] with x hx using
    gradient_shallowReluNet_eq a b c θ hx

/-- For every sample $\theta$, $\nabla \mathbf{f}_I(x) =
\mathrm{importanceSamplingGrad}\,a\,g\,P\,\theta\,x$ for Lebesgue-a.e. $x \in \mathbb{R}^n$
(Section II-C, lines 446–452). -/
theorem ae_gradient_importanceSamplingNet_eq {n m : ℕ} (a : Euc n) (b : ℝ)
    (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n) : ∀ᵐ x : Euc n ∂volume,
      ∇ (importanceSamplingNet a b g P θ) x = importanceSamplingGrad a g P θ x := by
  filter_upwards [ae_forall_inner_ne_sampleParam θ] with x hx using
    gradient_importanceSamplingNet_eq a b g P θ hx

/-- The $(\infty, L_\infty(\mathcal{B}))$-norm of $\nabla \mathbf{f}_I - \nabla f$ agrees with that
of `importanceSamplingGrad a g P θ - ∇ f`. -/
theorem vecLInfLInfNormOnBall_gradient_importanceSamplingNet_sub {n m : ℕ} (R : ℝ)
    (f : Euc n → ℝ) (a : Euc n) (b : ℝ) (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n) :
    vecLInfLInfNormOnBall R (fun x ↦ ∇ (importanceSamplingNet a b g P θ) x - ∇ f x) =
      vecLInfLInfNormOnBall R (fun x ↦ importanceSamplingGrad a g P θ x - ∇ f x) := by
  rw [vecLInfLInfNormOnBall_def, vecLInfLInfNormOnBall_def]; congr 1
  refine eLpNormEssSup_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_gradient_importanceSamplingNet_eq a b g P θ)] with x hx
  rw [hx]

/-- The $(2, L_\infty(\mathcal{B}))$-norm of $\nabla \mathbf{f}_I - \nabla f$ agrees with that
of `importanceSamplingGrad a g P θ - ∇ f`. -/
theorem vecL2LInfNormOnBall_gradient_importanceSamplingNet_sub {n m : ℕ} (R : ℝ)
    (f : Euc n → ℝ) (a : Euc n) (b : ℝ) (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n) :
    vecL2LInfNormOnBall R (fun x ↦ ∇ (importanceSamplingNet a b g P θ) x - ∇ f x) =
      vecL2LInfNormOnBall R (fun x ↦ importanceSamplingGrad a g P θ x - ∇ f x) := by
  rw [vecL2LInfNormOnBall_def, vecL2LInfNormOnBall_def]; congr 1
  refine eLpNormEssSup_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_gradient_importanceSamplingNet_eq a b g P θ)] with x hx
  rw [hx]

/-! ### 2. Linear Halfspace Class $\mathcal{L}$ and VC-Dimension Bound (Lines 545–569) -/

/-- Homogeneous linear function $\ell((\alpha, t), (x, y)) = y t - \alpha^\top x$ (line 548). -/
def linearHalfspaceFun {n : ℕ} (z : Euc n × ℝ) (p : SampleParam n) : ℝ :=
  z.2 * p.2 - ⟪(p.1 : Euc n), z.1⟫
lemma linearHalfspaceFun_def {n : ℕ} (z : Euc n × ℝ) (p : SampleParam n) :
    linearHalfspaceFun z p = z.2 * p.2 - ⟪(p.1 : Euc n), z.1⟫ := rfl

/-- Family of nonpositive sublevel sets
$\mathcal{L} = \{\{(\alpha, t) \mid \ell((\alpha, t), z) \le 0\} \mid z \in \mathbb{R}^{n+1}\}$
(Section II-C, lines 553–556). -/
def linearHalfspaceSublevels (n : ℕ) : Set (Set (SampleParam n)) :=
  range fun z : Euc n × ℝ ↦ {p : SampleParam n | linearHalfspaceFun z p ≤ 0}
lemma linearHalfspaceSublevels_def (n : ℕ) : linearHalfspaceSublevels n = range fun z : Euc n × ℝ ↦
    {p : SampleParam n | linearHalfspaceFun z p ≤ 0} := rfl
theorem linearHalfspaceSublevels_nonempty (n : ℕ) : (linearHalfspaceSublevels n).Nonempty :=
  range_nonempty _

/-- **Wainwright Proposition 4.20** (Section II-C, line 568): `linearHalfspaceSublevels n` has
Vapnik–Chervonenkis dimension at most $n + 1$. -/
theorem hasVCDimLe_linearHalfspaceSublevels (n : ℕ) :
    HasVCDimLe (linearHalfspaceSublevels n) (n + 1) := by
  rw [hasVCDimLe_iff]; intro S hcard hshat
  let Phi : (S → ℝ) →ₗ[ℝ] (Euc n × ℝ) :=
    { toFun := fun w ↦ (∑ p : S, w p • p.1.1.1, ∑ p : S, w p * p.1.2)
      map_add' := fun _ _ ↦ by
        ext <;> simp [Pi.add_apply, add_smul, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext <;> simp [Pi.smul_apply, mul_smul, mul_assoc, Finset.smul_sum, Finset.mul_sum] }
  have hrank_lt : Module.finrank ℝ (Euc n × ℝ) < Module.finrank ℝ (S → ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      Module.finrank_pi, Fintype.card_coe, hcard]; omega
  have hnot_inj : ¬ Function.Injective Phi := fun hinj ↦
    not_le_of_gt hrank_lt (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
  obtain ⟨w, hw_ker, hw_ne⟩ := hnot_inj
  have hw_orth : ∀ z, ∑ p : S, w p * linearHalfspaceFun z p.1 = 0 := fun z ↦ by
    have hPhi1 : ∑ p : S, w p • p.1.1.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hw_ker)
    have hPhi2 : ∑ p : S, w p * p.1.2 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hw_ker)
    calc ∑ p : S, w p * linearHalfspaceFun z p.1
      _ = z.2 * (∑ p : S, w p * p.1.2) - ⟪∑ p : S, w p • p.1.1.1, z.1⟫ := by
          rw [Finset.mul_sum, sum_inner, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [linearHalfspaceFun_def, real_inner_smul_left]; ring
      _ = 0 := by rw [hPhi1, hPhi2, mul_zero, inner_zero_left, sub_self]
  obtain ⟨p₁, hp₁⟩ := Function.ne_iff.mp hw_ne
  let lam : S → ℝ := if 0 < w p₁ then w else -w
  have hlam_pos : 0 < lam p₁ := by
    dsimp [lam]; split_ifs with h
    · exact h
    · have hlt : w p₁ < 0 := lt_of_le_of_ne (not_lt.mp h) hp₁; change 0 < -w p₁; linarith
  have hlam_orth : ∀ z, ∑ p : S, lam p * linearHalfspaceFun z p.1 = 0 := fun z ↦ by
    by_cases h : 0 < w p₁ <;> simpa [lam, h, neg_mul, Finset.sum_neg_distrib] using hw_orth z
  let T : Set (SampleParam n) := Subtype.val '' {p : S | lam p ≤ 0}
  obtain ⟨_, ⟨z, rfl⟩, hSC⟩ := hshat (by rintro _ ⟨p, _, rfl⟩; exact p.2 : T ⊆ (S : Set _))
  have hiff : ∀ p : S, linearHalfspaceFun z p.1 ≤ 0 ↔ lam p ≤ 0 := fun p ↦ by
    have hmem : p.1 ∈ (S : Set (SampleParam n)) ∩ {q | linearHalfspaceFun z q ≤ 0} ↔ p.1 ∈ T :=
      by rw [hSC]
    simpa [T, p.2] using hmem
  have hnonneg : ∀ p ∈ (Finset.univ : Finset S), 0 ≤ lam p * linearHalfspaceFun z p.1 := fun p _ ↦
    (le_or_gt (lam p) 0).elim (fun hle ↦ mul_nonneg_of_nonpos_of_nonpos hle ((hiff p).mpr hle))
      (fun hgt ↦ mul_nonneg hgt.le (not_le.mp (mt (hiff p).mp (not_le.mpr hgt))).le)
  have hstrict : 0 < lam p₁ * linearHalfspaceFun z p₁.1 :=
    mul_pos hlam_pos (not_le.mp (mt (hiff p₁).mp (not_le.mpr hlam_pos)))
  exact (Finset.sum_pos' hnonneg ⟨p₁, Finset.mem_univ p₁, hstrict⟩).ne' (hlam_orth z)

/-- By Sauer–Shelah (`HasVCDimLe.card_tupleTrace_le_add_one_pow`), for any sample $\theta$,
$|\mathcal{L}(\theta_{1:m})| \le (m + 1)^{n + 1}$ (Section II-C, lines 562–568). -/
theorem card_tupleTrace_linearHalfspaceSublevels_le {n m : ℕ} (θ : Fin m → SampleParam n) :
    (tupleTrace (linearHalfspaceSublevels n) θ).card ≤ (m + 1) ^ (n + 1) := by
  simpa using (hasVCDimLe_linearHalfspaceSublevels n).card_tupleTrace_le_add_one_pow θ

/-! ### 3. Directional Function Class $\mathcal{H}_v$ and Rademacher Complexity (Lines 483–584) -/

/-- Importance weight $g(\alpha, t) / P(\alpha, t)$ restricted to $t \in [-R, R]$. -/
def clampedWeight {n : ℕ} (g P : SampleParam n → ℝ) (R : ℝ) (p : SampleParam n) : ℝ :=
  if p.2 ∈ Icc (-R) R then g p / P p else 0
lemma clampedWeight_def {n : ℕ} (g P : SampleParam n → ℝ) (R : ℝ) (p : SampleParam n) :
    clampedWeight g P R p = if p.2 ∈ Icc (-R) R then g p / P p else 0 := rfl
@[simp] theorem clampedWeight_of_mem {n : ℕ} (g P : SampleParam n → ℝ) {R : ℝ} {p : SampleParam n}
    (hp : p.2 ∈ Icc (-R) R) : clampedWeight g P R p = g p / P p := by simp [clampedWeight_def, hp]
theorem measurable_clampedWeight {n : ℕ} {g P : SampleParam n → ℝ} {R : ℝ}
    (hg : Measurable g) (hP : Measurable P) : Measurable (clampedWeight g P R) :=
  Measurable.ite (measurableSet_Icc.preimage measurable_snd) (hg.div hP) measurable_const

theorem abs_clampedWeight_le {n : ℕ} {g P : SampleParam n → ℝ} {R ρ Pmin : ℝ}
    (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) (hg : ∀ p : SampleParam n, |g p| ≤ 8 * π ^ 2 * ρ)
    (hP : ∀ p : SampleParam n, p.2 ∈ Icc (-R) R → Pmin ≤ P p) (p : SampleParam n) :
    |clampedWeight g P R p| ≤ 8 * π ^ 2 * ρ / Pmin := by
  rw [clampedWeight_def]; split_ifs with hp
  · rw [abs_div, abs_of_pos (hPmin.trans_le (hP p hp))]
    exact div_le_div₀ (by positivity) (hg p) hPmin (hP p hp)
  · rw [abs_zero]; positivity

/-- Directional gradient neuron term $h(\theta_i, x, v)$ (Section II-C, line 485). -/
def gradDirTerm {n : ℕ} (g P : SampleParam n → ℝ) (R : ℝ) (x v : Euc n) (p : SampleParam n) : ℝ :=
  clampedWeight g P R p * ⟪(p.1 : Euc n), v⟫ * reluStep (⟪(p.1 : Euc n), x⟫ - p.2)
lemma gradDirTerm_def {n : ℕ} (g P : SampleParam n → ℝ) (R : ℝ) (x v : Euc n) (p : SampleParam n) :
    gradDirTerm g P R x v p =
      clampedWeight g P R p * ⟪(p.1 : Euc n), v⟫ * reluStep (⟪(p.1 : Euc n), x⟫ - p.2) := rfl

/-- Directional function class $\mathcal{H}_v = \{h(\cdot, x, v) \mid \|x\|_2 \le R\}$
(Section II-C, line 486). -/
def dirGradClass {n : ℕ} (g P : SampleParam n → ℝ) (R : ℝ) (v : Euc n) : Set (SampleParam n → ℝ) :=
  (fun x : Euc n ↦ gradDirTerm g P R x v) '' closedBallR n R

theorem measurable_gradDirTerm {n : ℕ} {g P : SampleParam n → ℝ} {R : ℝ}
    (hg : Measurable g) (hP : Measurable P) (x v : Euc n) : Measurable (gradDirTerm g P R x v) := by
  have h1 : Continuous (fun p : SampleParam n ↦ p.1.1) := continuous_subtype_val.comp continuous_fst
  exact ((measurable_clampedWeight hg hP).mul (h1.inner continuous_const).measurable).mul
    (measurable_reluStep.comp ((h1.inner continuous_const).sub continuous_snd).measurable)

/-- Uniform bound $|h((\alpha, t), x, v)| \le 8\pi^2\rho / P_{\min}$ for $\|v\|_2 \le 1$
(Section II-C, line 506). -/
theorem abs_gradDirTerm_le {n : ℕ} {g P : SampleParam n → ℝ} {R ρ Pmin : ℝ}
    (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) (hg : ∀ p : SampleParam n, |g p| ≤ 8 * π ^ 2 * ρ)
    (hP : ∀ p : SampleParam n, p.2 ∈ Icc (-R) R → Pmin ≤ P p) {v : Euc n} (hv : ‖v‖ ≤ 1)
    (x : Euc n) (p : SampleParam n) : |gradDirTerm g P R x v p| ≤ 8 * π ^ 2 * ρ / Pmin := by
  rw [gradDirTerm_def, abs_mul, abs_mul]
  have h1 := abs_clampedWeight_le hρ hPmin hg hP p
  have h2 : |⟪p.1.1, v⟫| ≤ 1 := (abs_inner_unitSphere_le p.1 v).trans hv
  have h3 : |reluStep (⟪p.1.1, x⟫ - p.2)| ≤ 1 := abs_reluStep_le_one _
  calc |clampedWeight g P R p| * |⟪p.1.1, v⟫| * |reluStep (⟪p.1.1, x⟫ - p.2)|
    _ ≤ (8 * π ^ 2 * ρ / Pmin) * 1 * 1 := by gcongr
    _ = 8 * π ^ 2 * ρ / Pmin := by ring

/-- Almost every $p$ under `sampleBaseMeasure n R` satisfies $p_2 \in [-R, R]$. -/
theorem ae_mem_Icc_sampleBaseMeasure (n : ℕ) (R : ℝ) :
    ∀ᵐ p : SampleParam n ∂sampleBaseMeasure n R, p.2 ∈ Icc (-R) R := by
  rw [ae_iff, sampleBaseMeasure_def]
  have hset : {p : SampleParam n | ¬ p.2 ∈ Icc (-R) R} = univ ×ˢ (Icc (-R) R)ᶜ := by ext p; simp
  rw [hset, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl,
    compl_inter_self, measure_empty, mul_zero]

/-- Almost every $p$ under `sampleMeasure R P` satisfies $p_2 \in [-R, R]$. -/
theorem ae_mem_Icc_sampleMeasure {n : ℕ} (R : ℝ) (P : SampleParam n → ℝ) :
    ∀ᵐ p : SampleParam n ∂sampleMeasure R P, p.2 ∈ Icc (-R) R :=
  withDensity_absolutelyContinuous (sampleBaseMeasure n R) _ (ae_mem_Icc_sampleBaseMeasure n R)

/-- Under $(\mathrm{sampleMeasure}\,R\,P)^{\otimes m}$, a.e. $\theta$ has $t_i \in [-R, R]$. -/
theorem ae_forall_mem_Icc_pi_sampleMeasure {n m : ℕ} (R : ℝ) (P : SampleParam n → ℝ)
    [IsProbabilityMeasure (sampleMeasure R P)] :
    ∀ᵐ θ : Fin m → SampleParam n ∂Measure.pi (fun _ : Fin m ↦ sampleMeasure R P),
      ∀ i : Fin m, (θ i).2 ∈ Icc (-R) R :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin m ↦ sampleMeasure R P) i).quasiMeasurePreserving.ae
      (ae_mem_Icc_sampleMeasure R P)

/-- Unbiasedness of $h(\theta_i, x, v)$ for $x \in \mathcal{B}$:
$\mathbb{E}_{(\alpha, t) \sim P}[h((\alpha, t), x, v)] = (\nabla f(x) - a)^\top v$
(Section II-C, lines 493–496). -/
theorem integral_gradDirTerm_eq {n : ℕ} {f : Euc n → ℝ} {R ρ Pmin : ℝ} {g P : SampleParam n → ℝ}
    {a : Euc n} {b : ℝ} (hρ : 0 ≤ ρ) (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) (v : Euc n) {x : Euc n}
    (hx : x ∈ closedBallR n R) :
    ∫ p : SampleParam n, gradDirTerm g P R x v p ∂sampleMeasure R P = ⟪∇ f x - a, v⟫ := by
  rw [sampleMeasure_def, integral_withDensity_eq_integral_toReal_smul hP.2.2.1.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae : ∀ᵐ p : SampleParam n ∂sampleBaseMeasure n R,
      (ENNReal.ofReal (P p)).toReal • gradDirTerm g P R x v p =
        innerSL ℝ v ((g p * reluStep (⟪p.1.1, x⟫ - p.2)) • p.1.1) := by
    filter_upwards [ae_mem_Icc_sampleBaseMeasure n R] with p hp
    have hPp_pos : 0 < P p := hP.2.1.trans_le (hP.2.2.2.1 p hp)
    rw [ENNReal.toReal_ofReal hPp_pos.le, gradDirTerm_def, clampedWeight_of_mem g P hp,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_right, real_inner_comm v p.1.1]
    have hPne : P p ≠ 0 := hPp_pos.ne'; field_simp [hPne]
  rw [integral_congr_ae hae]
  have h1 : Continuous (fun p : SampleParam n ↦ p.1.1) := continuous_subtype_val.comp continuous_fst
  have hint : Integrable (fun p : SampleParam n ↦ (g p * reluStep (⟪p.1.1, x⟫ - p.2)) • p.1.1)
      (sampleBaseMeasure n R) := by
    refine Integrable.of_bound ((hrep.measurable_g.mul (measurable_reluStep.comp
      ((h1.inner continuous_const).sub continuous_snd).measurable)).smul
      h1.measurable).aestronglyMeasurable (8 * π ^ 2 * ρ) (ae_of_all _ fun p ↦ ?_)
    rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hrep.norm_g_le p) (abs_reluStep_le_one _) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  rw [(innerSL ℝ v).integral_comp_comm hint, innerSL_apply_apply, real_inner_comm v,
    eq_sub_of_add_eq (hrep.grad_f_eq_integral x hx).symm]

/-- For every sample $\theta$ with $t_i \in [-R, R]$ and every $x \in \mathcal{B}$,
$\langle \nabla \mathbf{f}_I(x) - \nabla f(x), v \rangle =
\frac{1}{m}\sum_{i=1}^m h(\theta_i, x, v) - \mathbb{E}[h(\theta, x, v)]$ (lines 493–496). -/
theorem inner_importanceSamplingGrad_sub_grad_eq {n m : ℕ} {f : Euc n → ℝ} {R ρ Pmin : ℝ}
    {g P : SampleParam n → ℝ} {a : Euc n} {b : ℝ} (hρ : 0 ≤ ρ)
    (hrep : IsIntegralRepresentation f R ρ g a b) (hP : SatisfiesPositiveDensityAssumption R P Pmin)
    {θ : Fin m → SampleParam n} (hθ : ∀ i : Fin m, (θ i).2 ∈ Icc (-R) R) (v : Euc n) {x : Euc n}
    (hx : x ∈ closedBallR n R) :
    ⟪importanceSamplingGrad a g P θ x - ∇ f x, v⟫ = empiricalExpectation θ (gradDirTerm g P R x v) -
        ∫ p : SampleParam n, gradDirTerm g P R x v p ∂sampleMeasure R P := by
  rw [integral_gradDirTerm_eq hρ hrep hP v hx, empiricalExpectation_def,
    Fintype.card_fin, importanceSamplingGrad_def]
  have hsum : ⟪(m : ℝ)⁻¹ • ∑ i : Fin m,
        ((g (θ i) / P (θ i)) * reluStep (⟪(θ i).1.1, x⟫ - (θ i).2)) • (θ i).1.1, v⟫ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, gradDirTerm g P R x v (θ i) := by
    rw [real_inner_smul_left, sum_inner]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, gradDirTerm_def, clampedWeight_of_mem g P (hθ i)]; ring
  rw [show a + (m : ℝ)⁻¹ • ∑ i : Fin m,
        ((g (θ i) / P (θ i)) * reluStep (⟪(θ i).1.1, x⟫ - (θ i).2)) • (θ i).1.1 - ∇ f x =
      ((m : ℝ)⁻¹ • ∑ i : Fin m,
        ((g (θ i) / P (θ i)) * reluStep (⟪(θ i).1.1, x⟫ - (θ i).2)) • (θ i).1.1) -
        (∇ f x - a) by abel,
    inner_sub_left, hsum]

/-- Finite set of evaluation vectors in $\mathbb{R}^m$ induced on $\theta_{1:m}$ by
`tupleTrace (linearHalfspaceSublevels n) θ` (Equation (7), lines 529–541). -/
def dirGradEvalFinset {n m : ℕ} (g P : SampleParam n → ℝ) (R : ℝ)
    (v : Euc n) (θ : Fin m → SampleParam n) : Finset (Fin m → ℝ) :=
  let _ := Classical.decEq (Fin m → ℝ)
  (tupleTrace (linearHalfspaceSublevels n) θ).image fun s i ↦
    if i ∈ s then clampedWeight g P R (θ i) * ⟪((θ i).1 : Euc n), v⟫ else 0

theorem dirGradEvalFinset_nonempty {n m : ℕ} (g P : SampleParam n → ℝ) (R : ℝ)
    (v : Euc n) (θ : Fin m → SampleParam n) : (dirGradEvalFinset g P R v θ).Nonempty := by
  let _ := Classical.decEq (Fin m → ℝ)
  exact (tupleTrace_nonempty_iff.mpr (linearHalfspaceSublevels_nonempty n)).image _

/-- Equation (7) combined with Sauer–Shelah (line 568):
`dirGradEvalFinset g P R v θ` has cardinality at most $(m + 1)^{n + 1}$. -/
theorem card_dirGradEvalFinset_le {n m : ℕ} (g P : SampleParam n → ℝ) (R : ℝ)
    (v : Euc n) (θ : Fin m → SampleParam n) :
    (dirGradEvalFinset g P R v θ).card ≤ (m + 1) ^ (n + 1) := by
  let _ := Classical.decEq (Fin m → ℝ)
  exact Finset.card_image_le.trans (card_tupleTrace_linearHalfspaceSublevels_le θ)

/-- Every $x \in \mathbb{R}^n$ induces an evaluation vector
$(h(\theta_1, x, v), \dots, h(\theta_m, x, v))$ in `dirGradEvalFinset g P R v θ`
(Equation (7), lines 529–541). -/
theorem eval_gradDirTerm_mem_dirGradEvalFinset {n m : ℕ} (g P : SampleParam n → ℝ) (R : ℝ)
    (v : Euc n) (θ : Fin m → SampleParam n) (x : Euc n) :
    (fun i : Fin m ↦ gradDirTerm g P R x v (θ i)) ∈ dirGradEvalFinset g P R v θ := by
  let _ := Classical.decEq (Fin m → ℝ); let _ := Classical.propDecidable
  let C : Set (SampleParam n) := {p : SampleParam n | linearHalfspaceFun (x, 1) p ≤ 0}
  have hC : C ∈ linearHalfspaceSublevels n := ⟨(x, 1), rfl⟩
  let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ θ i ∈ C
  refine Finset.mem_image.mpr ⟨s, filter_mem_tupleTrace hC θ, ?_⟩; ext i
  have hiff : i ∈ s ↔ 0 ≤ ⟪(θ i).1.1, x⟫ - (θ i).2 := by
    simp only [s, C, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
      linearHalfspaceFun_def, one_mul, sub_nonpos, sub_nonneg]
  by_cases hi : 0 ≤ ⟪(θ i).1.1, x⟫ - (θ i).2
  · simp [hiff.mpr hi, gradDirTerm_def, reluStep_of_nonneg hi]
  · simp [show i ∉ s from fun h ↦ hi (hiff.mp h), gradDirTerm_def, reluStep_of_neg (not_le.mp hi)]

theorem abs_apply_le_of_mem_dirGradEvalFinset {n m : ℕ} {g P : SampleParam n → ℝ} {R ρ Pmin : ℝ}
    (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) (hg : ∀ p : SampleParam n, |g p| ≤ 8 * π ^ 2 * ρ)
    (hP : ∀ p : SampleParam n, p.2 ∈ Icc (-R) R → Pmin ≤ P p) {v : Euc n} (hv : ‖v‖ ≤ 1)
    {θ : Fin m → SampleParam n} {w : Fin m → ℝ} (hw : w ∈ dirGradEvalFinset g P R v θ)
    (i : Fin m) : |w i| ≤ 8 * π ^ 2 * ρ / Pmin := by
  let _ := Classical.decEq (Fin m → ℝ)
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw; dsimp only; split_ifs
  · rw [abs_mul]
    exact (mul_le_mul (abs_clampedWeight_le hρ hPmin hg hP (θ i))
      ((abs_inner_unitSphere_le (θ i).1 v).trans hv) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  · rw [abs_zero]; positivity

private lemma sqrt_two_mul_log_two_mul_card_le {n m k : ℕ} (hn : 0 < n) (hm : n + 1 ≤ m)
    (hk_pos : 0 < k) (hk_le : k ≤ (m + 1) ^ (n + 1)) : sqrt (2 * log (2 * (k : ℝ)) / (m : ℝ)) ≤
      4 * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1) / (m : ℝ)) := by
  have hpow : 2 * k ≤ (m + 1) ^ (8 * (n + 1)) := by
    calc 2 * k ≤ (m + 1) * (m + 1) ^ (n + 1) := Nat.mul_le_mul (by omega) hk_le
      _ = (m + 1) ^ (n + 1 + 1) := (pow_succ' (m + 1) (n + 1)).symm
      _ ≤ (m + 1) ^ (8 * (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlog : log (2 * (k : ℝ)) ≤ 8 * ((n : ℝ) + 1) * log ((m : ℝ) + 1) := by
    have hcast : (2 * (k : ℝ)) ≤ ((m : ℝ) + 1) ^ (8 * (n + 1)) := by exact_mod_cast hpow
    have h1 := log_le_log (by positivity : (0 : ℝ) < 2 * k) hcast
    rw [log_pow] at h1; exact h1.trans_eq (by push_cast; ring)
  have h16 : (4 : ℝ) = sqrt 16 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [h16, ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]; refine sqrt_le_sqrt ?_; rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)

/-- Empirical Rademacher complexity bound for any subclass $\mathcal{G} \subseteq \mathcal{H}_v$
when $n \ge 1$, $m \ge n + 1$, and $\|v\|_2 \le 1$ (Section II-C, line 572). -/
theorem absEmpiricalRademacherComplexity_le_of_subset_dirGradClass {n m : ℕ}
    (hn : 0 < n) (hm : n + 1 ≤ m) {g P : SampleParam n → ℝ} {R ρ Pmin : ℝ}
    (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) (hg : ∀ p : SampleParam n, |g p| ≤ 8 * π ^ 2 * ρ)
    (hP : ∀ p : SampleParam n, p.2 ∈ Icc (-R) R → Pmin ≤ P p) {v : Euc n} (hv : ‖v‖ ≤ 1)
    {𝒢 : Set (SampleParam n → ℝ)} (h𝒢 : 𝒢 ⊆ dirGradClass g P R v) (θ : Fin m → SampleParam n) :
    absEmpiricalRademacherComplexity 𝒢 θ ≤
      4 * (8 * π ^ 2 * ρ / Pmin) * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1) / (m : ℝ)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have hS_ne : (dirGradEvalFinset g P R v θ).Nonempty := dirGradEvalFinset_nonempty g P R v θ
  have hsub : (fun f : SampleParam n → ℝ ↦ fun i : Fin m ↦ f (θ i)) '' 𝒢 ⊆
      (dirGradEvalFinset g P R v θ : Set (Fin m → ℝ)) := by
    rintro _ ⟨f, hf, rfl⟩; obtain ⟨x, _, rfl⟩ := h𝒢 hf
    exact eval_gradDirTerm_mem_dirGradEvalFinset g P R v θ x
  have hC : 0 ≤ 8 * π ^ 2 * ρ / Pmin := by positivity
  have hmassart := absEmpiricalRademacherComplexity_le_of_eval_finset
    hS_ne hsub hC (fun w hw i ↦ abs_apply_le_of_mem_dirGradEvalFinset hρ hPmin hg hP hv hw i)
  rw [Fintype.card_fin] at hmassart
  have hrad := sqrt_two_mul_log_two_mul_card_le hn hm hS_ne.card_pos
    (card_dirGradEvalFinset_le g P R v θ)
  exact hmassart.trans ((mul_le_mul_of_nonneg_left hrad hC).trans_eq (by ring))

/-- **Wainwright Lemma 4.14 Rademacher complexity bound** (Section II-C, line 572): for any
countable subclass $\mathcal{G} \subseteq \mathcal{H}_v$ with $n \ge 1$, $m \ge n + 1$, and
$\|v\|_2 \le 1$, $\mathcal{R}_m(\mathcal{G}) \le 4 c \sqrt{\frac{(n+1)\log(m+1)}{m}}$ where
$c = 8\pi^2\rho / P_{\min}$. -/
theorem absPopulationRademacherComplexity_le_of_subset_dirGradClass {n m : ℕ}
    (hn : 0 < n) (hm : n + 1 ≤ m) {f : Euc n → ℝ} {R ρ Pmin : ℝ} {g P : SampleParam n → ℝ}
    {a : Euc n} {b : ℝ} (hρ : 0 ≤ ρ) (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {v : Euc n} (hv : ‖v‖ ≤ 1)
    {𝒢 : Set (SampleParam n → ℝ)} (h𝒢 : 𝒢 ⊆ dirGradClass g P R v) (hcnt : 𝒢.Countable) :
    absPopulationRademacherComplexity (Fin m) (sampleMeasure R P) 𝒢 ≤
      4 * (8 * π ^ 2 * ρ / Pmin) * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1) / (m : ℝ)) := by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  have hC : 0 ≤ 8 * π ^ 2 * ρ / Pmin := by have := hP.2.1; positivity
  have hmeas : ∀ h ∈ 𝒢, Measurable h := fun h hh ↦ by
    obtain ⟨x, _, rfl⟩ := h𝒢 hh; exact measurable_gradDirTerm hrep.measurable_g hP.2.2.1 x v
  have hbdd : ∀ h ∈ 𝒢, ∀ p : SampleParam n, |h p| ≤ 8 * π ^ 2 * ρ / Pmin := fun h hh p ↦ by
    obtain ⟨x, _, rfl⟩ := h𝒢 hh
    exact abs_gradDirTerm_le hρ hP.2.1 hrep.norm_g_le hP.2.2.2.1 hv x p
  rw [absPopulationRademacherComplexity_def]; refine (integral_mono
    (integrable_absEmpiricalRademacherComplexity_of_bdd (sampleMeasure R P) hcnt hmeas hC hbdd)
    (integrable_const _) fun θ ↦ absEmpiricalRademacherComplexity_le_of_subset_dirGradClass
        hn hm hρ hP.2.1 hrep.norm_g_le hP.2.2.2.1 hv h𝒢 θ).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Dense-subset supremum bridge: for any dense subset $D \subseteq \mathcal{B}$, any sample
$\theta$ ($m \ge 1$) with $t_i \in [-R, R]$, and any $x \in \mathcal{B}$ avoiding the neuron
hyperplanes $\langle \alpha_i, x \rangle = t_i$,
$|\langle \nabla \mathbf{f}_I(x) - \nabla f(x), v \rangle|$ is bounded by the empirical supremum
discrepancy over $\{h(\cdot, q, v) \mid q \in D\}$. -/
theorem abs_inner_importanceSamplingGrad_sub_le_empiricalSupDiscrepancy_of_dense {n m : ℕ}
    (hm_pos : 0 < m) {f : Euc n → ℝ} {R ρ Pmin : ℝ} {g P : SampleParam n → ℝ}
    {a : Euc n} {b : ℝ} (hρ : 0 ≤ ρ) (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {v : Euc n} (hv : ‖v‖ ≤ 1)
    {D : Set (closedBallR n R)} (hD_dense : Dense D)
    {θ : Fin m → SampleParam n} (hθ : ∀ i : Fin m, (θ i).2 ∈ Icc (-R) R)
    {x : Euc n} (hx_ball : x ∈ closedBallR n R)
    (hx_ne : ∀ i : Fin m, ⟪((θ i).1 : Euc n), x⟫ ≠ (θ i).2) :
    |⟪importanceSamplingGrad a g P θ x - ∇ f x, v⟫| ≤
      empiricalSupDiscrepancy (sampleMeasure R P)
        ((fun q : closedBallR n R ↦ gradDirTerm g P R q.1 v) '' D) θ := by
  let 𝒢₀ : Set (SampleParam n → ℝ) := (fun q : closedBallR n R ↦ gradDirTerm g P R q.1 v) '' D
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  have hbdd_p : ∀ q : closedBallR n R, ∀ p, |gradDirTerm g P R q.1 v p| ≤ 8 * π ^ 2 * ρ / Pmin :=
    fun q p ↦ abs_gradDirTerm_le hρ hP.2.1 hrep.norm_g_le hP.2.2.2.1 hv q.1 p
  have hbdd_disc : BddAbove ((fun h : SampleParam n → ℝ ↦
      |empiricalExpectation θ h - ∫ p, h p ∂sampleMeasure R P|) '' 𝒢₀) := by
    refine bddAbove_empiricalSupDiscrepancy_of_osc (sampleMeasure R P)
      (B := 2 * (8 * π ^ 2 * ρ / Pmin)) ?_ ?_ θ
    · rintro _ ⟨q, _, rfl⟩
      exact Integrable.of_bound
        (measurable_gradDirTerm hrep.measurable_g hP.2.2.1 q.1 v).aestronglyMeasurable
        (8 * π ^ 2 * ρ / Pmin) (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd_p q p))
    · rintro _ ⟨q, _, rfl⟩ p₁ p₂
      linarith [abs_sub (gradDirTerm g P R q.1 v p₁) (gradDirTerm g P R q.1 v p₂),
        hbdd_p q p₁, hbdd_p q p₂]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let U₁ : Set (Euc n) := ⋂ i : Fin m,
    if 0 < ⟪(θ i).1.1, x⟫ - (θ i).2 then {y | 0 < ⟪(θ i).1.1, y⟫ - (θ i).2}
    else {y | ⟪(θ i).1.1, y⟫ - (θ i).2 < 0}
  have hU₁_open : IsOpen U₁ := isOpen_iInter_of_finite fun i ↦ by
    have hcont : Continuous (fun y : Euc n ↦ ⟪(θ i).1.1, y⟫ - (θ i).2) :=
      (continuous_const.inner continuous_id).sub continuous_const
    split_ifs <;> [exact isOpen_lt continuous_const hcont; exact isOpen_lt hcont continuous_const]
  have hxU₁ : x ∈ U₁ := mem_iInter.mpr fun i ↦ by
    have hne : ⟪(θ i).1.1, x⟫ - (θ i).2 ≠ 0 := sub_ne_zero.mpr (hx_ne i)
    split_ifs with hpos <;> [exact hpos; exact lt_of_le_of_ne (not_lt.mp hpos) hne]
  let U₂ : Set (Euc n) := {y | |⟪∇ f y, v⟫ - ⟪∇ f x, v⟫| < ε}
  have hU₂_open : IsOpen U₂ := isOpen_lt (continuous_abs.comp
    ((hrep.continuous_grad_f.inner continuous_const).sub continuous_const)) continuous_const
  have hxU₂ : x ∈ U₂ := by change |⟪∇ f x, v⟫ - ⟪∇ f x, v⟫| < ε; simpa using hε
  obtain ⟨q, hqV, hqD⟩ := hD_dense.inter_open_nonempty (Subtype.val ⁻¹' (U₁ ∩ U₂))
    ((hU₁_open.inter hU₂_open).preimage continuous_subtype_val) ⟨⟨x, hx_ball⟩, hxU₁, hxU₂⟩
  have hgrad_eq : importanceSamplingGrad a g P θ q.1 = importanceSamplingGrad a g P θ x := by
    rw [importanceSamplingGrad_def, importanceSamplingGrad_def]; congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := mem_iInter.mp hqV.1 i
    have hne : ⟪(θ i).1.1, x⟫ - (θ i).2 ≠ 0 := sub_ne_zero.mpr (hx_ne i)
    by_cases hpos : 0 < ⟪(θ i).1.1, x⟫ - (θ i).2
    · simp only [hpos, ↓reduceIte, mem_ofPred_eq] at hi
      rw [reluStep_of_nonneg hi.le, reluStep_of_nonneg hpos.le]
    · simp only [hpos, ↓reduceIte, mem_ofPred_eq] at hi
      rw [reluStep_of_neg hi, reluStep_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hne)]
  have hdiff : ⟪importanceSamplingGrad a g P θ x - ∇ f x, v⟫ =
      ⟪importanceSamplingGrad a g P θ q.1 - ∇ f q.1, v⟫ + (⟪∇ f q.1, v⟫ - ⟪∇ f x, v⟫) := by
    rw [hgrad_eq, inner_sub_left, inner_sub_left]; ring
  have hq_disc : |⟪importanceSamplingGrad a g P θ q.1 - ∇ f q.1, v⟫| ≤
      empiricalSupDiscrepancy (sampleMeasure R P) 𝒢₀ θ := by
    rw [inner_importanceSamplingGrad_sub_grad_eq hρ hrep hP hθ v q.2]
    exact abs_sub_le_empiricalSupDiscrepancy hbdd_disc ⟨q, hqD, rfl⟩
  have hq_err : |⟪∇ f q.1, v⟫ - ⟪∇ f x, v⟫| ≤ ε := le_of_lt hqV.2; rw [hdiff]
  linarith [abs_add_le ⟪importanceSamplingGrad a g P θ q.1 - ∇ f q.1, v⟫
    (⟪∇ f q.1, v⟫ - ⟪∇ f x, v⟫)]

/-- The bounding function $\tau(m, \delta) =
\frac{1}{\sqrt{m}}\frac{8\pi^2\rho}{P_{\min}}\left(8\sqrt{(n+1)\log(m+1)} +
\sqrt{2\log(\delta^{-1})}\right)$ (Equation (8), lines 578–583). -/
abbrev gradDirBound (n m : ℕ) (ρ Pmin δ : ℝ) : ℝ := (1 / sqrt (m : ℝ)) * (8 * π ^ 2 * ρ / Pmin) *
    (8 * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1)) + sqrt (2 * log (1 / δ)))
lemma gradDirBound_def (n m : ℕ) (ρ Pmin δ : ℝ) :
    gradDirBound n m ρ Pmin δ = (1 / sqrt (m : ℝ)) * (8 * π ^ 2 * ρ / Pmin) *
      (8 * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1)) + sqrt (2 * log (1 / δ))) := rfl
theorem gradDirBound_nonneg {n m : ℕ} {ρ Pmin δ : ℝ} (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) :
    0 ≤ gradDirBound n m ρ Pmin δ := by rw [gradDirBound_def]; positivity

private lemma two_mul_four_rad_add_eq_gradDirBound (n m : ℕ) (ρ Pmin δ : ℝ) :
    2 * (4 * (8 * π ^ 2 * ρ / Pmin) * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1) / (m : ℝ))) +
      (8 * π ^ 2 * ρ / Pmin) * sqrt (2 * log (1 / δ) / (m : ℝ)) =
    gradDirBound n m ρ Pmin δ := by
  rw [gradDirBound_def, sqrt_div' _ (Nat.cast_nonneg m), sqrt_div' _ (Nat.cast_nonneg m)]; ring

private lemma exists_measurableSet_ae_inner_grad_sub_le {n m : ℕ}
    (hn : 0 < n) (hm : n + 1 ≤ m) {f : Euc n → ℝ} {R ρ Pmin : ℝ} {g P : SampleParam n → ℝ}
    {a : Euc n} {b : ℝ} (hρ : 0 ≤ ρ) (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {v : Euc n} (hv : ‖v‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : ∃ E : Set (Fin m → SampleParam n),
      MeasurableSet E ∧ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real Eᶜ ≤ δ ∧
      ∀ θ ∈ E, (∀ᵐ x ∂volume.restrict (closedBallR n R),
          |⟪importanceSamplingGrad a g P θ x - ∇ f x, v⟫| ≤ gradDirBound n m ρ Pmin δ) ∧
        lInfNormOnBall R (fun x ↦ ⟪importanceSamplingGrad a g P θ x - ∇ f x, v⟫) ≤
          gradDirBound n m ρ Pmin δ := by
  have hm_pos : 0 < m := by omega
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  let μ : Measure (Fin m → SampleParam n) := Measure.pi fun _ : Fin m ↦ sampleMeasure R P
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (closedBallR n R)
  let 𝒢₀ : Set (SampleParam n → ℝ) := (fun q : closedBallR n R ↦ gradDirTerm g P R q.1 v) '' D
  have h𝒢₀_sub : 𝒢₀ ⊆ dirGradClass g P R v := by rintro _ ⟨q, _, rfl⟩; exact ⟨q.1, q.2, rfl⟩
  have h𝒢₀_cnt : 𝒢₀.Countable := hD_cnt.image _
  have h𝒢₀_meas : ∀ h ∈ 𝒢₀, Measurable h := by
    rintro _ ⟨q, _, rfl⟩; exact measurable_gradDirTerm hrep.measurable_g hP.2.2.1 q.1 v
  have hC : 0 ≤ 8 * π ^ 2 * ρ / Pmin := by have := hP.2.1; positivity
  have h𝒢₀_bdd : ∀ h ∈ 𝒢₀, ∀ p : SampleParam n, |h p| ≤ 8 * π ^ 2 * ρ / Pmin := by
    rintro _ ⟨q, _, rfl⟩ p
    exact abs_gradDirTerm_le hρ hP.2.1 hrep.norm_g_le hP.2.2.2.1 hv q.1 p
  have hpac := measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge
    (sampleMeasure R P) hm_pos (HasCountablePointwiseDense.of_countable h𝒢₀_cnt)
    h𝒢₀_meas hC h𝒢₀_bdd hδ0 hδ1
  have hrad := absPopulationRademacherComplexity_le_of_subset_dirGradClass
    hn hm hρ hrep hP hv h𝒢₀_sub h𝒢₀_cnt
  let E₀ : Set (Fin m → SampleParam n) :=
    {θ | empiricalSupDiscrepancy (sampleMeasure R P) 𝒢₀ θ ≤ gradDirBound n m ρ Pmin δ}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_le (measurable_empiricalSupDiscrepancy (sampleMeasure R P) h𝒢₀_cnt h𝒢₀_meas)
      measurable_const
  have hE₀_ge : 1 - δ ≤ μ.real E₀ := hpac.trans (measureReal_mono fun θ hθ ↦ by
    have hθ' : empiricalSupDiscrepancy (sampleMeasure R P) 𝒢₀ θ ≤
        2 * absPopulationRademacherComplexity (Fin m) (sampleMeasure R P) 𝒢₀ +
          (8 * π ^ 2 * ρ / Pmin) * sqrt (2 * log (1 / δ) / (m : ℝ)) := hθ
    exact hθ'.trans ((add_le_add (mul_le_mul_of_nonneg_left hrad zero_le_two) le_rfl).trans_eq
      (two_mul_four_rad_add_eq_gradDirBound n m ρ Pmin δ)))
  have hE₀_compl : μ.real E₀ᶜ ≤ δ := by
    have hsum : μ.real E₀ + μ.real E₀ᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hE₀_meas.compl, union_compl_self, probReal_univ]
    linarith
  let F : Set (Fin m → SampleParam n) := {θ | ∀ i : Fin m, (θ i).2 ∈ Icc (-R) R}
  have hF_meas : MeasurableSet F := by
    rw [show F = ⋂ i : Fin m, {θ : Fin m → SampleParam n | (θ i).2 ∈ Icc (-R) R} by
      ext θ; simp [F]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (measurable_snd.comp (measurable_pi_apply i))
  have hFc_zero : μ.real Fᶜ = 0 := by
    have h0 : μ Fᶜ = 0 := ae_iff.mp (ae_forall_mem_Icc_pi_sampleMeasure R P)
    simp [measureReal_def, h0]
  refine ⟨E₀ ∩ F, hE₀_meas.inter hF_meas, ?_, ?_⟩
  · rw [compl_inter]
    exact (measureReal_union_le _ _).trans (by rw [hFc_zero, add_zero]; exact hE₀_compl)
  · rintro θ ⟨hθE₀, hθF⟩
    have hae : ∀ᵐ x ∂volume.restrict (closedBallR n R),
        |⟪importanceSamplingGrad a g P θ x - ∇ f x, v⟫| ≤ gradDirBound n m ρ Pmin δ := by
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet,
        ae_restrict_of_ae (ae_forall_inner_ne_sampleParam θ)] with x hx_ball hx_ne
      exact (abs_inner_importanceSamplingGrad_sub_le_empiricalSupDiscrepancy_of_dense
        hm_pos hρ hrep hP hv hD_dense hθF hx_ball hx_ne).trans hθE₀
    refine ⟨hae, ?_⟩
    rw [lInfNormOnBall_def]
    have hae_norm : ∀ᵐ x ∂volume.restrict (closedBallR n R),
        ‖⟪importanceSamplingGrad a g P θ x - ∇ f x, v⟫‖ ≤ gradDirBound n m ρ Pmin δ := by
      filter_upwards [hae] with x hx; rwa [Real.norm_eq_abs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hae_norm)).trans_eq
      (ENNReal.toReal_ofReal (gradDirBound_nonneg hρ hP.2.1))

/-- **Equation (8)** (`\label{eq:empMeanBound}`, lines 578–584): for any $\|v\|_2 \le 1$,
$m \ge n + 1 \ge 2$, and $\delta \in (0, 1)$, with probability at least $1 - \delta$ over
$\theta \sim P^{\otimes m}$,
$\|\langle \nabla \mathbf{f}_I - \nabla f, v \rangle\|_{L_\infty(\mathcal{B})} \le
\tau(m, \delta)$. -/
theorem measureReal_lInfNormOnBall_inner_importanceSamplingGrad_sub_le_ge {n m : ℕ}
    (hn : 0 < n) (hm : n + 1 ≤ m) {f : Euc n → ℝ} {R ρ Pmin : ℝ} {g P : SampleParam n → ℝ}
    {a : Euc n} {b : ℝ} (hρ : 0 ≤ ρ) (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {v : Euc n} (hv : ‖v‖ ≤ 1)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real {θ : Fin m → SampleParam n |
        lInfNormOnBall R (fun x ↦ ⟪importanceSamplingGrad a g P θ x - ∇ f x, v⟫) ≤
          gradDirBound n m ρ Pmin δ} := by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  let μ : Measure (Fin m → SampleParam n) := Measure.pi fun _ : Fin m ↦ sampleMeasure R P
  obtain ⟨E, _, hEc_le, hE_prop⟩ := exists_measurableSet_ae_inner_grad_sub_le
    hn hm hρ hrep hP hv hδ.1 hδ.2.le
  let Target : Set (Fin m → SampleParam n) :=
    {θ | lInfNormOnBall R (fun x ↦ ⟪importanceSamplingGrad a g P θ x - ∇ f x, v⟫) ≤
      gradDirBound n m ρ Pmin δ}
  have huniv : (univ : Set (Fin m → SampleParam n)) ⊆ Target ∪ Eᶜ := fun θ _ ↦
    (Classical.em (θ ∈ E)).imp (fun hθ ↦ (hE_prop θ hθ).2) id
  have hsum : 1 ≤ μ.real Target + μ.real Eᶜ := (probReal_univ (μ := μ)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

/-! ### 4. Union Bound over the Standard Basis and Lemma 3 -/

/-- Upper bound $\tau(m, \delta / n) =
\frac{1}{\sqrt{m}}\frac{8\pi^2\rho}{P_{\min}}\left(8\sqrt{(n+1)\log(m+1)} +
\sqrt{2\log(n/\delta)}\right)$ on
$\|\nabla \mathbf{f}_I - \nabla f\|_{\infty, L_\infty(\mathcal{B})}$ in Lemma 3 (lines 466–469). -/
abbrev gradLInfBound (n m : ℕ) (ρ Pmin δ : ℝ) : ℝ := (1 / sqrt (m : ℝ)) * (8 * π ^ 2 * ρ / Pmin) *
    (8 * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1)) + sqrt (2 * log ((n : ℝ) / δ)))
lemma gradLInfBound_def (n m : ℕ) (ρ Pmin δ : ℝ) :
    gradLInfBound n m ρ Pmin δ = (1 / sqrt (m : ℝ)) * (8 * π ^ 2 * ρ / Pmin) *
      (8 * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1)) + sqrt (2 * log ((n : ℝ) / δ))) := rfl

/-- Upper bound $\sqrt{n}\,\tau(m, \delta / n) =
\frac{\sqrt{n}}{\sqrt{m}}\frac{8\pi^2\rho}{P_{\min}}\left(8\sqrt{(n+1)\log(m+1)} +
\sqrt{2\log(n/\delta)}\right)$ on $\|\nabla \mathbf{f}_I - \nabla f\|_{2, L_\infty(\mathcal{B})}$
in Lemma 3 (lines 470–475). -/
abbrev gradL2Bound (n m : ℕ) (ρ Pmin δ : ℝ) : ℝ :=
  (sqrt (n : ℝ) / sqrt (m : ℝ)) * (8 * π ^ 2 * ρ / Pmin) *
    (8 * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1)) + sqrt (2 * log ((n : ℝ) / δ)))
lemma gradL2Bound_def (n m : ℕ) (ρ Pmin δ : ℝ) :
    gradL2Bound n m ρ Pmin δ = (sqrt (n : ℝ) / sqrt (m : ℝ)) * (8 * π ^ 2 * ρ / Pmin) *
      (8 * sqrt (((n : ℝ) + 1) * log ((m : ℝ) + 1)) + sqrt (2 * log ((n : ℝ) / δ))) := rfl

theorem gradLInfBound_eq_gradDirBound_div (n m : ℕ) (ρ Pmin δ : ℝ) :
    gradLInfBound n m ρ Pmin δ = gradDirBound n m ρ Pmin (δ / (n : ℝ)) := by
  rw [gradLInfBound_def, gradDirBound_def, one_div_div]
theorem gradL2Bound_eq_sqrt_mul_gradLInfBound (n m : ℕ) (ρ Pmin δ : ℝ) :
    gradL2Bound n m ρ Pmin δ = sqrt (n : ℝ) * gradLInfBound n m ρ Pmin δ := by
  rw [gradL2Bound_def, gradLInfBound_def]; ring
theorem gradLInfBound_nonneg {n m : ℕ} {ρ Pmin δ : ℝ} (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) :
    0 ≤ gradLInfBound n m ρ Pmin δ := by
  rw [gradLInfBound_eq_gradDirBound_div]; exact gradDirBound_nonneg hρ hPmin
theorem gradL2Bound_nonneg {n m : ℕ} {ρ Pmin δ : ℝ} (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) :
    0 ≤ gradL2Bound n m ρ Pmin δ := by
  rw [gradL2Bound_eq_sqrt_mul_gradLInfBound]
  exact mul_nonneg (sqrt_nonneg _) (gradLInfBound_nonneg hρ hPmin)

private lemma inner_euclideanSpace_single_one {n : ℕ} (w : Euc n) (k : Fin n) :
    ⟪w, EuclideanSpace.single k (1 : ℝ)⟫ = (WithLp.ofLp w) k := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · simp [EuclideanSpace.single]
  · intro i _ hik; simp [EuclideanSpace.single, hik]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma norm_euclideanSpace_single_one_le {n : ℕ} (k : Fin n) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ ≤ 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_single_one]; simp [EuclideanSpace.single]
  have h1 := sqrt_le_sqrt hsq.le; rwa [sqrt_sq (norm_nonneg _), sqrt_one] at h1

/-- **Lemma 3** (`\label{lem:gradApprox}`, Section II-C, lines 460–478 & 586–624, formal gradient
form): for $n \ge 1$, $m \ge n + 1$, $\rho \ge 0$, `IsIntegralRepresentation f R ρ g a b`,
`SatisfiesPositiveDensityAssumption R P Pmin`, and $\delta \in (0, 1)$, with probability at least
$1 - \delta$ over $\theta \sim (\mathrm{sampleMeasure}\,R\,P)^{\otimes m}$, both the
$(\infty, L_\infty(\mathcal{B}))$ and $(2, L_\infty(\mathcal{B}))$ gradient approximation bounds
hold simultaneously. -/
theorem lemma3_importanceSamplingGrad_approx {n m : ℕ} (hn : 0 < n) (hm : n + 1 ≤ m)
    {f : Euc n → ℝ} {R ρ Pmin : ℝ} {g P : SampleParam n → ℝ} {a : Euc n} {b : ℝ}
    (hρ : 0 ≤ ρ) (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real {θ : Fin m → SampleParam n |
        vecLInfLInfNormOnBall R (fun x ↦ importanceSamplingGrad a g P θ x - ∇ f x) ≤
          gradLInfBound n m ρ Pmin δ ∧
        vecL2LInfNormOnBall R (fun x ↦ importanceSamplingGrad a g P θ x - ∇ f x) ≤
          gradL2Bound n m ρ Pmin δ} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  let μ : Measure (Fin m → SampleParam n) := Measure.pi fun _ : Fin m ↦ sampleMeasure R P
  have hδn_pos : 0 < δ / (n : ℝ) := div_pos hδ.1 hn_pos
  have hδn_le_one : δ / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (hδ.2.le.trans (by exact_mod_cast hn))
  have hex : ∀ k : Fin n, ∃ E : Set (Fin m → SampleParam n),
      MeasurableSet E ∧ μ.real Eᶜ ≤ δ / (n : ℝ) ∧ ∀ θ ∈ E, ∀ᵐ x ∂volume.restrict (closedBallR n R),
        |(WithLp.ofLp (importanceSamplingGrad a g P θ x - ∇ f x)) k| ≤
          gradLInfBound n m ρ Pmin δ := fun k ↦ by
    obtain ⟨E, hE_meas, hEc_le, hE_prop⟩ := exists_measurableSet_ae_inner_grad_sub_le
      hn hm hρ hrep hP (norm_euclideanSpace_single_one_le k) hδn_pos hδn_le_one
    refine ⟨E, hE_meas, hEc_le, fun θ hθ ↦ ?_⟩
    filter_upwards [(hE_prop θ hθ).1] with x hx
    rwa [inner_euclideanSpace_single_one, ← gradLInfBound_eq_gradDirBound_div] at hx
  choose E _ hEc_le hE_ae using hex
  let Good : Set (Fin m → SampleParam n) := ⋂ k : Fin n, E k
  have hGood_compl_le : μ.real Goodᶜ ≤ δ := by
    rw [show Goodᶜ = ⋃ k : Fin n, (E k)ᶜ by simp [Good]]
    calc μ.real (⋃ k : Fin n, (E k)ᶜ)
      _ ≤ ∑ k : Fin n, μ.real (E k)ᶜ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : Fin n, (δ / (n : ℝ)) := Finset.sum_le_sum fun k _ ↦ hEc_le k
      _ = δ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
  let Target : Set (Fin m → SampleParam n) :=
    {θ | vecLInfLInfNormOnBall R (fun x ↦ importanceSamplingGrad a g P θ x - ∇ f x) ≤
        gradLInfBound n m ρ Pmin δ ∧
      vecL2LInfNormOnBall R (fun x ↦ importanceSamplingGrad a g P θ x - ∇ f x) ≤
        gradL2Bound n m ρ Pmin δ}
  have hGood_sub : Good ⊆ Target := fun θ hθ ↦ by
    have hae_coord : ∀ k : Fin n, ∀ᵐ x ∂volume.restrict (closedBallR n R),
        |(WithLp.ofLp (importanceSamplingGrad a g P θ x - ∇ f x)) k| ≤
          gradLInfBound n m ρ Pmin δ := fun k ↦ hE_ae k θ (mem_iInter.mp hθ k)
    have hae_linf : ∀ᵐ x ∂volume.restrict (closedBallR n R),
        ‖WithLp.ofLp (importanceSamplingGrad a g P θ x - ∇ f x)‖ ≤ gradLInfBound n m ρ Pmin δ := by
      filter_upwards [ae_all_iff.mpr hae_coord] with x hx
      refine (pi_norm_le_iff_of_nonneg (gradLInfBound_nonneg hρ hP.2.1)).mpr fun k ↦ ?_
      simpa [Real.norm_eq_abs] using hx k
    have hae_l2 : ∀ᵐ x ∂volume.restrict (closedBallR n R),
        ‖importanceSamplingGrad a g P θ x - ∇ f x‖ ≤ gradL2Bound n m ρ Pmin δ := by
      filter_upwards [hae_linf] with x hx
      rw [gradL2Bound_eq_sqrt_mul_gradLInfBound]; exact (euclidean_norm_le_sqrt_mul_pi_norm _).trans
        (mul_le_mul_of_nonneg_left hx (sqrt_nonneg _))
    exact ⟨vecLInfLInfNormOnBall_le_of_ae (gradLInfBound_nonneg hρ hP.2.1) hae_linf,
      vecL2LInfNormOnBall_le_of_ae (gradL2Bound_nonneg hρ hP.2.1) hae_l2⟩
  have huniv : (univ : Set (Fin m → SampleParam n)) ⊆ Target ∪ Goodᶜ := fun θ _ ↦
    (Classical.em (θ ∈ Good)).imp (fun hθ ↦ hGood_sub hθ) id
  have hsum : 1 ≤ μ.real Target + μ.real Goodᶜ := (probReal_univ (μ := μ)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

/-- **Lemma 3** (`\label{lem:gradApprox}`, Section II-C, lines 460–478, Fréchet gradient form):
under the hypotheses of `lemma3_importanceSamplingGrad_approx`, with probability at least
$1 - \delta$ over $\theta \sim (\mathrm{sampleMeasure}\,R\,P)^{\otimes m}$, the Fréchet gradient
$\nabla \mathbf{f}_I(x) = \nabla(\mathrm{importanceSamplingNet}\,a\,b\,g\,P\,\theta)(x)$ satisfies
both $\|\nabla \mathbf{f}_I - \nabla f\|_{\infty, L_\infty(\mathcal{B})} \le
\mathrm{gradLInfBound}\,n\,m\,\rho\,P_{\min}\,\delta$ and
$\|\nabla \mathbf{f}_I - \nabla f\|_{2, L_\infty(\mathcal{B})} \le
\mathrm{gradL2Bound}\,n\,m\,\rho\,P_{\min}\,\delta$. -/
theorem lemma3_gradient_importanceSamplingNet_approx {n m : ℕ} (hn : 0 < n) (hm : n + 1 ≤ m)
    {f : Euc n → ℝ} {R ρ Pmin : ℝ} {g P : SampleParam n → ℝ} {a : Euc n} {b : ℝ}
    (hρ : 0 ≤ ρ) (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real {θ : Fin m → SampleParam n |
        vecLInfLInfNormOnBall R (fun x ↦ ∇ (importanceSamplingNet a b g P θ) x - ∇ f x) ≤
          gradLInfBound n m ρ Pmin δ ∧
        vecL2LInfNormOnBall R (fun x ↦ ∇ (importanceSamplingNet a b g P θ) x - ∇ f x) ≤
          gradL2Bound n m ρ Pmin δ} := by
  simp_rw [vecLInfLInfNormOnBall_gradient_importanceSamplingNet_sub,
    vecL2LInfNormOnBall_gradient_importanceSamplingNet_sub]
  exact lemma3_importanceSamplingGrad_approx hn hm hρ hrep hP hδ

end Papers.arxiv_2410_05071
