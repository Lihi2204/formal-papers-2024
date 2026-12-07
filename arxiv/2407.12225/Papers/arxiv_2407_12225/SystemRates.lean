module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v2),
   https://arxiv.org/abs/2407.12225v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12225.Defs

/-!
# Stochastic Trajectory Bridges and System Rate Consequences (`arXiv:2407.12225v2`)

Bridges from global `L²` multi-driver Itô processes (`IsVectorMultiItoProcess`) and affine-linear
SDE solutions (`IsLinearItoSDESolution`) to `IsStochTrajectory`, together with drift monotonicity,
quadratic/entrywise/trace diffusion bounds, global `BrownianIntegrable` promotion, and continuity
of `varianceFactor` under `HasBoundedSystemRates`.

## Main declarations

* `Papers.arxiv_2407_12225.isStochTrajectory_of_isVectorMultiItoProcess`: global `L²` vector Itô
  processes define `IsStochTrajectory`.
* `Papers.arxiv_2407_12225.isStochTrajectory_of_isLinearItoSDESolution`: affine-linear Itô SDE
  solutions define `IsStochTrajectory`.
* `Papers.arxiv_2407_12225.HasBoundedSystemRates.inner_drift_sub_le`: one-sided Lipschitz drift
  bound `\langle x - y, f(x, u, t) - f(y, u, t)\rangle \le c_t \|x - y\|^2`.
* `Papers.arxiv_2407_12225.HasBoundedSystemRates.sum_mulVec_diffusion_sq_le`: quadratic diffusion
  bound `\sum_j (\sum_i \ell_i g_{ij})^2 \le \sigma_t^2 \|\ell\|^2`.
* `Papers.arxiv_2407_12225.HasBoundedSystemRates.trace_transpose_mul_le`: Frobenius trace bound
  `\mathrm{tr}(g_t(x)^\top g_t(x)) \le n \sigma_t^2`.
* `Papers.arxiv_2407_12225.HasBoundedSystemRates.brownianIntegrable_diffusion`: global
  `BrownianIntegrable` promotion for every diffusion entry along an `IsStochTrajectory`.
* `Papers.arxiv_2407_12225.continuous_varianceFactor`: continuity of `t ↦ varianceFactor c σ t`.

## Source correspondence

* `main.tex` (`arXiv:2407.12225v2`, Section III):
  * `\eqref{eq:stochastic}`, `\eqref{eq:Psi}`: SDE carrier bridges and
    consequences of uniform Jacobian matrix-measure and Loewner diffusion bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

/-- Bridge from `IsVectorMultiItoProcess` (global `L²` Itô process) to `IsStochTrajectory`. -/
theorem isStochTrajectory_of_isVectorMultiItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hproc : IsVectorMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal X (fun _ ↦ x₀)
      (fun s ω ↦ f (X s ω) (u s) s)
      (fun j s ω ↦ WithLp.toLp 2 (fun i ↦ g s (X s ω) i j))) :
    IsStochTrajectory hW f g u x₀ X := by
  have := hW.isProbabilityMeasure
  have hbi_diff : ∀ (i : Fin n) (j : Fin m),
      BrownianIntegrable ℱ P (fun s ω ↦ g s (X s ω) i j) := fun i j ↦
    (hproc i).brownianIntegrable_diff j
  have hdrift_int_nat : ∀ (N : ℕ) (i : Fin n),
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (f (X s ω) (u s) s).ofLp i)
        (Set.Iic (N : ℝ≥0)) nnvolume := fun N i ↦ by
    have hprod : Integrable (Function.uncurry (fun s ω ↦ (f (X s ω) (u s) s).ofLp i))
        ((nnvolume.restrict (Set.Ioc 0 (N : ℝ≥0))).prod P) := by
      have hm := (((hproc i).brownianIntegrable_drift).2 (N : ℝ≥0)).integrable one_le_two
      rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm
    filter_upwards [hprod.prod_left_ae] with ω hω
    rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]
    exact hω
  have hdrift_int : ∀ T : ℝ≥0, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ f (X s ω) (u s) s) (Set.Iic T) nnvolume := fun T ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge T
    filter_upwards [ae_all_iff.mpr (hdrift_int_nat N)] with ω hω
    have hvec : IntegrableOn
        (fun s ↦ ∑ i : Fin n, ((f (X s ω) (u s) s).ofLp i) • EuclideanSpace.single i (1 : ℝ))
        (Set.Iic (N : ℝ≥0)) nnvolume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (hω i).smul_const (EuclideanSpace.single i (1 : ℝ))
    have heq : (fun s ↦ ∑ i : Fin n,
        ((f (X s ω) (u s) s).ofLp i) • EuclideanSpace.single i (1 : ℝ)) =
        fun s ↦ f (X s ω) (u s) s := by
      ext s j
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [heq] at hvec
    exact hvec.mono_set (Set.Iic_subset_Iic.mpr hN)
  have hloc_eq_ito : ∀ (i : Fin n) (j : Fin m),
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (fun s ω ↦ g s (X s ω) i j) ≡ᵐ[P]
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω ↦ g s (X s ω) i j) :=
    fun i j ↦ (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_itoIntegral_indist
      (hW_cont j) (hbi_diff i j)
  have hrhs_cont : ∀ i : Fin n, ∀ᵐ ω ∂P,
      Continuous (fun t : ℝ≥0 ↦ x₀.ofLp i +
        multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) t ω +
        ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp i ∂nnvolume) := fun i ↦ by
    have hm_cont := hW.ae_continuous_multiLocalItoIntegral hW_cont
      (fun j ↦ (hbi_diff i j).locallyBrownianIntegrable)
    have hd_all : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        IntegrableOn (fun s ↦ (f (X s ω) (u s) s).ofLp i) (Set.Ioc 0 T) nnvolume := by
      filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hdrift_int_nat N i] with ω hω T
      obtain ⟨N, hN⟩ := exists_nat_ge T
      have hN' : IntegrableOn (fun s ↦ (f (X s ω) (u s) s).ofLp i)
          (Set.Ioc 0 (N : ℝ≥0)) nnvolume := by
        have h := hω N
        rwa [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc] at h
      exact hN'.mono_set (Set.Ioc_subset_Ioc_right hN)
    filter_upwards [hm_cont, hd_all] with ω hcM hdω
    have hcD : Continuous (fun t : ℝ≥0 ↦
        ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp i ∂nnvolume) :=
      (continuous_integral_Ioc_of_forall_integrable hdω).congr fun t ↦ by
        rw [nnvolume_restrict_Iic_eq_Ioc]
    exact (continuous_const.add hcM).add hcD
  have hpointwise : ∀ (t : ℝ≥0) (i : Fin n), ∀ᵐ ω ∂P,
      (X t ω).ofLp i = x₀.ofLp i +
        multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) t ω +
        ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp i ∂nnvolume := fun t i ↦ by
    filter_upwards [(hproc i).ae_eq t, ae_all_iff.mpr (hloc_eq_ito i)] with ω h1 h2
    have hsum : ∑ j : Fin m,
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ g s (X s ω') i j) t ω =
        multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) t ω := by
      rw [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun j _ ↦ (h2 j t).symm
    have hint_eq : ∫ s in Set.Ioc 0 t, (f (X s ω) (u s) s).ofLp i ∂nnvolume =
        ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp i ∂nnvolume := by
      rw [nnvolume_restrict_Iic_eq_Ioc]
    rw [h1, hsum, hint_eq]
    ring
  have hall : ∀ i : Fin n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (X t ω).ofLp i = x₀.ofLp i +
        multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) t ω +
        ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp i ∂nnvolume := fun i ↦ by
    have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ q →
        (X (q : ℝ).toNNReal ω).ofLp i = x₀.ofLp i +
          multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) (q : ℝ).toNNReal ω +
          ∫ s in Set.Iic (q : ℝ).toNNReal, (f (X s ω) (u s) s).ofLp i ∂nnvolume := by
      rw [ae_all_iff]; intro q
      by_cases hq : 0 ≤ q
      · filter_upwards [hpointwise (q : ℝ).toNNReal i] with ω hω _
        exact hω
      · exact Eventually.of_forall fun _ hq' ↦ absurd hq' hq
    filter_upwards [(hproc i).ae_continuous_X, hrhs_cont i, hrat] with ω hcL hcR hq
    have hd : DenseRange (fun q : {q : ℚ // 0 ≤ q} ↦ ((q.1 : ℝ).toNNReal : ℝ≥0)) := by
      intro t
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
      have hq0_real : (0 : ℝ) ≤ (q : ℝ) := t.coe_nonneg.trans hq1.le
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0_real
      refine ⟨(q : ℝ).toNNReal, ?_, ⟨⟨q, hq0⟩, rfl⟩⟩
      apply hball
      rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal (q : ℝ) hq0_real,
        abs_of_nonneg (sub_nonneg.mpr hq1.le)]
      linarith
    have heq_fn := DenseRange.equalizer hd hcL hcR (funext fun ⟨q, hq0⟩ ↦ hq q hq0)
    exact congr_fun heq_fn
  exact ⟨hW_cont, hproc.isStronglyPredictable, hproc.ae_continuous,
    fun i j ↦ (hbi_diff i j).locallyBrownianIntegrable, hdrift_int,
    ae_all_iff.mpr hall |>.mono fun ω hω t i ↦ hω i t⟩

/-- Bridge from `IsLinearItoSDESolution` to `IsStochTrajectory` for affine-linear SDEs. -/
theorem isStochTrajectory_of_isLinearItoSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {A : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ≥0 → Matrix (Fin n) (Fin p) ℝ}
    {C : Fin m → ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    {σ_vec : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hsol : IsLinearItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal A
      (fun s _ ↦ WithLp.toLp 2 (B s *ᵥ (u s).ofLp)) C (fun j s _ ↦ σ_vec j s)
      (fun _ ↦ x₀) X) :
    IsStochTrajectory hW
      (fun x v s ↦ WithLp.toLp 2 (A s *ᵥ x.ofLp) + WithLp.toLp 2 (B s *ᵥ v.ofLp))
      (fun s x i j ↦ (C j s *ᵥ x.ofLp) i + (σ_vec j s).ofLp i)
      u x₀ X :=
  isStochTrajectory_of_isVectorMultiItoProcess hW hW_cont hsol.isVectorMultiItoProcess

/-- One-sided Lipschitz monotonicity bound on the drift under `HasBoundedSystemRates`. -/
theorem HasBoundedSystemRates.inner_drift_sub_le {n p m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {t : ℝ≥0} {u : EuclideanSpace ℝ (Fin p)} (hu : u ∈ 𝒰)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x - y, f x u t - f y u t⟫_ℝ ≤ c t * ‖x - y‖ ^ 2 :=
  (lemma_matrix_measure (fun z v hv ↦ hA.diff_x z v hv t)).mp
    (fun z v hv ↦ hA.matrixMeasure_le t v hv z) x y u hu

/-- Quadratic diffusion bound `∑ j, (∑ i, ℓ_i g_{ij})^2 ≤ σ_t^2 ‖ℓ‖^2` from
`g_t(x) g_t(x)^\top \preceq \sigma_t^2 I_n`. -/
theorem HasBoundedSystemRates.sum_mulVec_diffusion_sq_le {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    (t : ℝ≥0) (x ℓ : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin m, (∑ i : Fin n, ℓ.ofLp i * g t x i j) ^ 2 ≤ (σ t) ^ 2 * ‖ℓ‖ ^ 2 := by
  have hpsd : ((σ t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - g t x * (g t x)ᵀ).PosSemidef :=
    Matrix.le_iff.mp (hA.diffusion_le t x)
  have hdot := hpsd.re_dotProduct_nonneg ℓ.ofLp
  simp only [star_trivial, RCLike.re_to_real] at hdot
  have hsub : ℓ.ofLp ⬝ᵥ (((σ t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - g t x * (g t x)ᵀ) *ᵥ
      ℓ.ofLp) =
      (σ t) ^ 2 * ‖ℓ‖ ^ 2 - ∑ j : Fin m, (∑ i : Fin n, ℓ.ofLp i * g t x i j) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hnorm : ℓ.ofLp ⬝ᵥ ℓ.ofLp = ‖ℓ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Real.norm_eq_abs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq_abs, sq]
    have hgram : ℓ.ofLp ⬝ᵥ ((g t x * (g t x)ᵀ) *ᵥ ℓ.ofLp) =
        ∑ j : Fin m, (∑ i : Fin n, ℓ.ofLp i * g t x i j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
      calc ∑ i : Fin n, ℓ.ofLp i * ∑ a : Fin n, (∑ j : Fin m, g t x i j * g t x a j) * ℓ.ofLp a
        _ = ∑ i : Fin n, ∑ j : Fin m, ∑ a : Fin n,
              (ℓ.ofLp i * g t x i j) * (ℓ.ofLp a * g t x a j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin m, ∑ i : Fin n, ∑ a : Fin n,
              (ℓ.ofLp i * g t x i j) * (ℓ.ofLp a * g t x a j) := Finset.sum_comm
        _ = ∑ j : Fin m, (∑ i : Fin n, ℓ.ofLp i * g t x i j) *
              (∑ a : Fin n, ℓ.ofLp a * g t x a j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hnorm, hgram]
  linarith

/-- Entrywise squared diffusion bound `(g t x i j) ^ 2 ≤ (σ t) ^ 2` under
`HasBoundedSystemRates`. -/
theorem HasBoundedSystemRates.sq_diffusion_apply_le {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    (g t x i j) ^ 2 ≤ (σ t) ^ 2 := by
  let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hsq := hA.sum_mulVec_diffusion_sq_le t x e_i
  have he_norm : ‖e_i‖ = 1 := by simp [e_i]
  have hsingle : (g t x i j) ^ 2 ≤ ∑ k : Fin m, (∑ a : Fin n, e_i.ofLp a * g t x a k) ^ 2 := by
    have h1 : ∑ a : Fin n, e_i.ofLp a * g t x a j = g t x i j := by
      simp [e_i, EuclideanSpace.single]
    rw [← h1]
    exact Finset.single_le_sum
      (f := fun k : Fin m ↦ (∑ a : Fin n, e_i.ofLp a * g t x a k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [he_norm, one_pow, mul_one] at hsq
  exact hsingle.trans hsq

/-- Entrywise absolute diffusion bound `|g t x i j| ≤ |σ t|` under `HasBoundedSystemRates`. -/
theorem HasBoundedSystemRates.abs_diffusion_apply_le {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    |g t x i j| ≤ |σ t| := by
  have hsqrt := Real.sqrt_le_sqrt (hA.sq_diffusion_apply_le t x i j)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at hsqrt

/-- Exact Frobenius identity `Matrix.trace ((g t x)ᵀ * g t x) = ∑ i, ∑ j, (g t x i j) ^ 2`. -/
theorem trace_transpose_mul_self_eq_sum_sq {n m : ℕ} (G : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.trace (Gᵀ * G) = ∑ i : Fin n, ∑ j : Fin m, (G i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rw [Finset.sum_comm]

/-- Trace bound `Matrix.trace ((g t x)ᵀ * g t x) ≤ n * σ_t^2` under `HasBoundedSystemRates`. -/
theorem HasBoundedSystemRates.trace_transpose_mul_le {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.trace ((g t x)ᵀ * g t x) ≤ (n : ℝ) * (σ t) ^ 2 := by
  rw [trace_transpose_mul_self_eq_sum_sq]
  have hrow : ∀ i : Fin n, ∑ j : Fin m, (g t x i j) ^ 2 ≤ (σ t) ^ 2 := fun i ↦ by
    let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have hsq := hA.sum_mulVec_diffusion_sq_le t x e_i
    have he_norm : ‖e_i‖ = 1 := by simp [e_i]
    have hrew : (∑ j : Fin m, (∑ a : Fin n, e_i.ofLp a * g t x a j) ^ 2) =
        ∑ j : Fin m, (g t x i j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [e_i, EuclideanSpace.single]
    rw [hrew, he_norm, one_pow, mul_one] at hsq
    exact hsq
  calc ∑ i : Fin n, ∑ j : Fin m, (g t x i j) ^ 2
    _ ≤ ∑ _ : Fin n, (σ t) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (n : ℝ) * (σ t) ^ 2 := by simp

/-- Global `BrownianIntegrable` promotion for every diffusion entry along an `IsStochTrajectory`
under `HasBoundedSystemRates`. -/
theorem HasBoundedSystemRates.brownianIntegrable_diffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    (hX : IsStochTrajectory hW f g u x₀ X) (i : Fin n) (j : Fin m) :
    BrownianIntegrable ℱ P (fun s ω ↦ g s (X s ω) i j) := by
  have := hW.isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ g s (X s ω) i j
  have hpred : IsStronglyPredictable ℱ H :=
    (hX.locallyBrownianIntegrable_diffusion i j).isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  let μT := nnvolume.restrict (Set.Ioc 0 T)
  have hm : AEStronglyMeasurable (Function.uncurry H) (μT.prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hσ_int : Integrable (fun s : ℝ≥0 ↦ (σ s) ^ 2) μT := by
    have h := hA.integrable_sigma_sq T
    rwa [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc] at h
  have hdom : Integrable (fun q : ℝ≥0 × Ω ↦ (σ q.1) ^ 2) (μT.prod P) :=
    hσ_int.comp_fst P
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine hdom.mono' (hm.pow 2) (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  change |(g s (X s ω) i j) ^ 2| ≤ (σ s) ^ 2
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hA.sq_diffusion_apply_le s (X s ω) i j

/-- Local integrability of `s ↦ (σ s) ^ 2 * exp (-2 * rateIntegral c s)` on `Set.Iic T`. -/
theorem integrableOn_sigma_sq_mul_exp_neg_rateIntegral {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ (σ s) ^ 2 * Real.exp (-2 * rateIntegral c s)) (Set.Iic T) nnvolume := by
  have hcont : Continuous (fun s : ℝ≥0 ↦ Real.exp (-2 * rateIntegral c s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_rateIntegral hc))
  exact integrableOn_mul_continuousOn_Iic (hσ_sq T) hcont.continuousOn

/-- Continuity of `t ↦ varianceFactor c σ t` when `c` and `σ^2` are locally integrable. -/
theorem continuous_varianceFactor {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume) :
    Continuous (varianceFactor c σ) := by
  have h1 : Continuous (fun t : ℝ≥0 ↦ Real.exp (2 * rateIntegral c t)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_rateIntegral hc))
  have hint : ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ (σ s) ^ 2 * Real.exp (-2 * rateIntegral c s))
        (Set.Ioc 0 T) nnvolume := fun T ↦ by
    have h := integrableOn_sigma_sq_mul_exp_neg_rateIntegral hc hσ_sq T
    rwa [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc] at h
  have h2 : Continuous (fun t : ℝ≥0 ↦
      ∫ s in Set.Iic t, (σ s) ^ 2 * Real.exp (-2 * rateIntegral c s) ∂nnvolume) :=
    (continuous_integral_Ioc_of_forall_integrable hint).congr fun t ↦ by
      rw [nnvolume_restrict_Iic_eq_Ioc]
  exact (h1.mul h2).congr fun t ↦ (varianceFactor_def c σ t).symm

end Papers.arxiv_2407_12225
end
