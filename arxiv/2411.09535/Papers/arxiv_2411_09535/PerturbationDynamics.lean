module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v2), https://arxiv.org/abs/2411.09535v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2411_09535.Defs
public import Papers.arxiv_2411_09535.Mem1AntisymmDynamics
public import Papers.arxiv_2411_09535.ModelAndMarkov
public import Papers.arxiv_2411_09535.ReactiveAndMem1Appendix
public import Papers.arxiv_2411_09535.Z2SymmetryDynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2411_09535.ActionPlayerSymmetries
import TauCeti.Analysis.Calculus.Gradient

/-!
# Perturbation Dynamics, Mean-Value Bounds, and 4D Memory-1 Escape (Section 4.2.3)

Formalizes the general perturbation toolkit and four-dimensional memory-1 donation-game analysis
of Section 4.2.3 (`main.tex:1517-1617`) of `arXiv:2411.09535v2` under standard Lean axioms (with
the three-dimensional counting-strategy analysis in `CountingPerturbation.lean`):

* **Lemma 4.9 (`\label{st: lemma perturbation}`, `main.tex:1558-1565`)**:
  `norm_traj_perturbation_le` and signed wrapper `norm_perturbation_bound_of_bounded`.
* **Repaired Lemma 4.10 (`main.tex:1575-1580`)**: segment and convex open-set mean-value bounds
  (`exists_abs_sub_le_norm_gradient_mul`, `exists_abs_sub_le_norm_gradient_mul_of_convex`) plus
  disconnected open-set counterexample (`counterexample_lemma4_10_disconnected_open`).
* **Lipschitz Remark (`main.tex:1583-1585`)**: `lipschitzOnWith_of_coord` and its $C^1$
  compact-convex specialization `lipschitzOnWith_of_contDiffAt`.
* **Eq. (4.13) & 4D Perturbation/Escape (`main.tex:1524-1553, 1568-1569`)**:
  `symmPayoffDet_one_donation_eq_pressDyson4x4`, `antisymmPayoffDet_one_donation_eq_pressDyson4x4`,
  `adaptiveField_one_donation_decomp`, `mem1_perturbation_closeness`,
  `mem1_compact_escape_of_small_sub`, and `mem1_perturbation_and_finite_time_escape`.
-/

public section

namespace Papers.arxiv_2411_09535

open Matrix BigOperators

/-! ### Part 1: Lemma 4.9, Lemma 4.10, Counterexample, and Lipschitz Toolkit -/

private theorem contDiff_ofLp_coord {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem continuous_ofLp_coord {d : ℕ} (i : Fin d) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Coordinatewise `ContinuousAt` criterion on finite-dimensional `EuclideanSpace`. -/
theorem continuousAt_of_coord {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin d)}
    (h : ∀ i : Fin m, ContinuousAt (fun q ↦ (F q).ofLp i) x) : ContinuousAt F x :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt.comp (continuousAt_pi.mpr h)

/-- Coordinatewise boxes `[a i, b i]` in `EuclideanSpace ℝ (Fin d)` are convex. -/
theorem convex_coordBox {d : ℕ} (a b : Fin d → ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin d) | ∀ i, q.ofLp i ∈ Set.Icc (a i) (b i)} := by
  intro x hx y hy u v hu hv huv i
  have hxi := hx i; have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · calc a i = u * a i + v * a i := by rw [← add_mul, huv, one_mul]
      _ ≤ u * x.ofLp i + v * y.ofLp i :=
          add_le_add (mul_le_mul_of_nonneg_left hxi.1 hu) (mul_le_mul_of_nonneg_left hyi.1 hv)
  · calc u * x.ofLp i + v * y.ofLp i
        ≤ u * b i + v * b i :=
          add_le_add (mul_le_mul_of_nonneg_left hxi.2 hu) (mul_le_mul_of_nonneg_left hyi.2 hv)
      _ = b i := by rw [← add_mul, huv, one_mul]

/-- Coordinatewise boxes `[a i, b i]` in `EuclideanSpace ℝ (Fin d)` are compact. -/
theorem isCompact_coordBox {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact {q : EuclideanSpace ℝ (Fin d) | ∀ i, q.ofLp i ∈ Set.Icc (a i) (b i)} := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have heq : {q : EuclideanSpace ℝ (Fin d) | ∀ i, q.ofLp i ∈ Set.Icc (a i) (b i)} =
        ⋂ i : Fin d, (fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp i) ⁻¹' Set.Icc (a i) (b i) := by
      ext q; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  · have hb : Bornology.IsBounded
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
          (Real.sqrt (∑ i : Fin d, (a i ^ 2 + b i ^ 2)))) :=
      Metric.isBounded_closedBall
    refine hb.subset fun q hq ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hqi := hq i
    rw [Real.norm_eq_abs, sq_abs]
    rcases le_total (q.ofLp i) 0 with h | h <;> nlinarith [hqi.1, hqi.2]

/-- **Lemma 4.9** (`\label{st: lemma perturbation}`, `main.tex:1558-1565`): Grönwall perturbation
bound $\|x_\varepsilon(t) - x_0(t)\| \le \frac{\varepsilon M}{K}(e^{Kt} - 1)$ on $U$. -/
theorem norm_traj_perturbation_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f g : E → E} {K : NNReal} {M ε t : ℝ} {x₀ x_ε : ℝ → E}
    (hf_lip : LipschitzOnWith K f U) (hg_bound : ∀ x ∈ U, ‖g x‖ ≤ M)
    (hK : 0 < (K : ℝ)) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hx₀ : ∀ s ∈ Set.Icc 0 t, x₀ s ∈ U ∧ HasDerivAt x₀ (f (x₀ s)) s)
    (hx_ε : ∀ s ∈ Set.Icc 0 t, x_ε s ∈ U ∧ HasDerivAt x_ε (f (x_ε s) + ε • g (x_ε s)) s)
    (hinit : x_ε 0 = x₀ 0) :
    ‖x_ε t - x₀ t‖ ≤ (ε * M / (K : ℝ)) * (Real.exp ((K : ℝ) * t) - 1) := by
  have hdist := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ ↦ f) (s := fun _ ↦ U) (K := K)
    (f := x_ε) (f' := fun s ↦ f (x_ε s) + ε • g (x_ε s)) (g := x₀) (g' := fun s ↦ f (x₀ s))
    (a := 0) (b := t) (εf := ε * M) (εg := 0) (δ := 0)
    (fun _ _ ↦ hf_lip) (fun s hs ↦ (hx_ε s hs).2.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hx_ε s ⟨hs.1, hs.2.le⟩).2.hasDerivWithinAt)
    (fun s hs ↦ by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left (hg_bound _ (hx_ε s ⟨hs.1, hs.2.le⟩).1) hε)
    (fun s hs ↦ (hx_ε s ⟨hs.1, hs.2.le⟩).1)
    (fun s hs ↦ (hx₀ s hs).2.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hx₀ s ⟨hs.1, hs.2.le⟩).2.hasDerivWithinAt) (fun _ _ ↦ by simp)
    (fun s hs ↦ (hx₀ s ⟨hs.1, hs.2.le⟩).1) (by simp [hinit]) t ⟨ht, le_rfl⟩
  rw [dist_eq_norm, gronwallBound_of_K_ne_0 hK.ne'] at hdist
  simpa [sub_zero, zero_mul, zero_add, add_zero] using hdist

/-- **Repaired Lemma 4.10** (`main.tex:1575-1580`, segment form): multivariable mean value bound
along `segment ℝ x y ⊆ U`. -/
theorem exists_abs_sub_le_norm_gradient_mul {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hseg : segment ℝ x y ⊆ U) (hf : ∀ z ∈ U, DifferentiableAt ℝ f z) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, |f y - f x| ≤ ‖gradient f ((1 - c) • x + c • y)‖ * ‖y - x‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have heq : γ = fun s : ℝ ↦ x + s • (y - x) := by
      ext s i; simp only [γ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [heq]; simpa [one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hcomp_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1) := fun t ht ↦
    ((hf _ (hγ_mem t ht)).continuousAt.comp (hγ_deriv t).continuousAt).continuousWithinAt
  have hcomp_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (f ∘ γ) (inner ℝ (gradient f (γ t)) (y - x)) t := fun t ht ↦ by
    have hfg := hasGradientAt_iff_hasFDerivAt.mp (hf _ (hγ_mem t ⟨ht.1.le, ht.2.le⟩)).hasGradientAt
    have hcomp := hfg.comp_hasDerivAt t (hγ_deriv t)
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f ∘ γ)
    (fun t ↦ inner ℝ (gradient f (γ t)) (y - x)) zero_lt_one hcomp_cont hcomp_deriv
  have hdiff : f y - f x = inner ℝ (gradient f (γ c)) (y - x) := by
    have h0 : γ 0 = x := by simp [γ]
    have h1 : γ 1 = y := by simp [γ]
    rw [hslope, Function.comp_apply, Function.comp_apply, h0, h1, sub_zero, div_one]
  exact ⟨c, hc, hdiff ▸ abs_real_inner_le_norm (gradient f (γ c)) (y - x)⟩

/-- **Repaired Lemma 4.10** (`main.tex:1575-1580`, convex open-set form). -/
theorem exists_abs_sub_le_norm_gradient_mul_of_convex {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hopen : IsOpen U) (hconv : Convex ℝ U) (hf : DifferentiableOn ℝ f U)
    (hx : x ∈ U) (hy : y ∈ U) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ((1 - c) • x + c • y) ∈ U ∧
      |f y - f x| ≤ ‖gradient f ((1 - c) • x + c • y)‖ * ‖y - x‖ := by
  have hseg : segment ℝ x y ⊆ U := hconv.segment_subset hx hy
  obtain ⟨c, hc, hle⟩ := exists_abs_sub_le_norm_gradient_mul hseg
    fun z hz ↦ hf.differentiableAt (hopen.mem_nhds hz)
  exact ⟨c, hc, hseg ⟨1 - c, c, sub_nonneg.mpr hc.2.le, hc.1.le, sub_add_cancel 1 c, rfl⟩, hle⟩

/-- Disconnected open-set counterexample showing Lemma 4.10 (`main.tex:1575-1580`) fails without
convexity / segment inclusion (evaluated strictly inside the open domain $U$, with no
totalization outside $U$). -/
theorem counterexample_lemma4_10_disconnected_open :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x y : EuclideanSpace ℝ (Fin 1)),
      IsOpen U ∧ DifferentiableOn ℝ f U ∧ x ∈ U ∧ y ∈ U ∧
        ¬ ∃ c ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - c) • x + c • y) ∈ U ∧
            |f y - f x| ≤ ‖gradient f ((1 - c) • x + c • y)‖ * ‖y - x‖ := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj 0
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {z | p0 z < 0} ∪ {z | 1 < p0 z}
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ if p0 z < 0 then 0 else 1
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have hopen_neg : IsOpen {z : EuclideanSpace ℝ (Fin 1) | p0 z < 0} :=
    isOpen_lt p0.continuous continuous_const
  have hopen_gt1 : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 1 < p0 z} :=
    isOpen_lt continuous_const p0.continuous
  have heq_neg : ∀ z, p0 z < 0 → f =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := fun z hz ↦
    Filter.eventually_of_mem (hopen_neg.mem_nhds hz) fun w hw ↦ by
      have hw' : p0 w < 0 := hw; simp [f, hw']
  have heq_gt1 : ∀ z, 1 < p0 z → f =ᶠ[nhds z] fun _ ↦ (1 : ℝ) := fun z hz ↦
    Filter.eventually_of_mem (hopen_gt1.mem_nhds hz) fun w hw ↦ by
      have hw' : 0 ≤ p0 w := by linarith [show (1 : ℝ) < p0 w from hw]
      simp [f, not_lt.mpr hw']
  have hdiffU : DifferentiableOn ℝ f U := fun z hz ↦ hz.elim
    (fun h ↦ ((differentiableAt_const _).congr_of_eventuallyEq
      (heq_neg z h)).differentiableWithinAt)
    (fun h ↦ ((differentiableAt_const _).congr_of_eventuallyEq
      (heq_gt1 z h)).differentiableWithinAt)
  have hgrad0 : ∀ z ∈ U, gradient f z = 0 := fun z hz ↦ hz.elim
    (fun h ↦ by rw [(heq_neg z h).gradient_eq, gradient_fun_const])
    (fun h ↦ by rw [(heq_gt1 z h).gradient_eq, gradient_fun_const])
  refine ⟨U, f, x, y, hopen_neg.union hopen_gt1, hdiffU,
    Or.inl (by simp [p0, x]), Or.inr (by simp [p0, y]), ?_⟩
  rintro ⟨c, _, hzU, hle⟩
  rw [show f x = 0 by simp [f, p0, x], show f y = 1 by simp [f, p0, y], hgrad0 _ hzU, norm_zero,
    zero_mul] at hle
  norm_num at hle

/-- **Remark (`main.tex:1583-1585`)**: a vector field whose Euclidean coordinates are Lipschitz on
$U$ is Lipschitz on $U$. -/
theorem lipschitzOnWith_of_coord {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {K : Fin m → NNReal}
    (hF : ∀ i : Fin m, LipschitzOnWith (K i) (fun x ↦ (F x).ofLp i) U) :
    LipschitzOnWith (NNReal.sqrt (∑ i : Fin m, K i ^ 2)) F U := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  rw [← sq_le_sq₀ dist_nonneg (by positivity), EuclideanSpace.dist_sq_eq, mul_pow,
    ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_sum, Finset.sum_mul]
  calc ∑ i : Fin m, dist ((F x).ofLp i) ((F y).ofLp i) ^ 2
    _ ≤ ∑ i : Fin m, ((K i : ℝ) * dist x y) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq₀ dist_nonneg (by positivity) |>.mpr
          (lipschitzOnWith_iff_dist_le_mul.mp (hF i) x hx y hy)
    _ = ∑ i : Fin m, ((K i ^ 2 : NNReal) : ℝ) * dist x y ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, NNReal.coe_pow]

/-- Combining Lemma 4.10 and the componentwise Lipschitz remark: any $C^1$ map on an open
neighborhood $U$ of a compact convex set $Q$ is Lipschitz on $Q$ with a positive constant. -/
theorem lipschitzOnWith_of_contDiffAt {d m : ℕ}
    {U Q : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hQ_sub : Q ⊆ U) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hcd : ∀ i : Fin m, ∀ x ∈ U, ContDiffAt ℝ 1 (fun q ↦ (F q).ofLp i) x) :
    ∃ K : NNReal, 0 < (K : ℝ) ∧ LipschitzOnWith K F Q := by
  have hcoord : ∀ i : Fin m, ∃ K_i : NNReal,
      LipschitzOnWith K_i (fun q ↦ (F q).ofLp i) Q := fun i ↦ by
    have hgrad_cont : ContinuousOn (gradient fun q ↦ (F q).ofLp i) Q := fun z hz ↦
      ((hcd i z (hQ_sub hz)).gradient_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := hQ_comp.exists_bound_of_continuousOn hgrad_cont
    refine ⟨(max C 0).toNNReal, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    have hseg : segment ℝ x y ⊆ Q := hQ_conv.segment_subset hx hy
    obtain ⟨c, hc, hle⟩ := exists_abs_sub_le_norm_gradient_mul hseg
      fun z hz ↦ (hcd i z (hQ_sub hz)).differentiableAt one_ne_zero
    have hz_mem : (1 - c) • x + c • y ∈ Q :=
      hseg ⟨1 - c, c, sub_nonneg.mpr hc.2.le, hc.1.le, sub_add_cancel 1 c, rfl⟩
    have hnorm_le : ‖gradient (fun q ↦ (F q).ofLp i) ((1 - c) • x + c • y)‖ ≤
        ((max C 0).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (le_max_right C 0)]
      exact (hC _ hz_mem).trans (le_max_left C 0)
    rw [Real.dist_eq, abs_sub_comm, dist_eq_norm, norm_sub_rev]
    exact hle.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))
  choose K_coord hK_coord using hcoord
  let K₀ := NNReal.sqrt (∑ i : Fin m, K_coord i ^ 2)
  exact ⟨max K₀ 1, lt_of_lt_of_le zero_lt_one (by simp),
    (lipschitzOnWith_of_coord hK_coord).weaken (le_max_left K₀ 1)⟩

/-- Signed Grönwall perturbation bound deduced from Lemma 4.9 for `a • F₀` vs `a • F₀ + b • G`
when `|a| ≤ B` and `‖G‖ ≤ M` on `U`. -/
theorem norm_perturbation_bound_of_bounded {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {F₀ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K₀ : NNReal} {M : ℝ} (hF₀ : LipschitzOnWith K₀ F₀ U)
    (hG : ∀ x ∈ U, ‖G x‖ ≤ M) {B : ℝ} :
    ∃ K : NNReal, 0 < (K : ℝ) ∧
      ∀ {a b t : ℝ} {x₀ x_eps : ℝ → EuclideanSpace ℝ (Fin d)}, |a| ≤ B → 0 ≤ t →
        (∀ s ∈ Set.Icc 0 t, HasDerivAt x₀ (a • F₀ (x₀ s)) s) →
        (∀ s ∈ Set.Icc 0 t, HasDerivAt x_eps (a • F₀ (x_eps s) + b • G (x_eps s)) s) →
        (∀ s ∈ Set.Icc 0 t, x₀ s ∈ U) → (∀ s ∈ Set.Icc 0 t, x_eps s ∈ U) →
        x_eps 0 = x₀ 0 →
        ‖x_eps t - x₀ t‖ ≤ (|b| * M / (K : ℝ)) * (Real.exp ((K : ℝ) * t) - 1) := by
  let K : NNReal := max ((max B 1).toNNReal * K₀) 1
  have hK : 0 < (K : ℝ) := lt_of_lt_of_le zero_lt_one (by simp [K])
  refine ⟨K, hK, fun {a b t x₀ x_eps} ha ht hx₀ hx_eps hm₀ hm_eps hinit ↦ ?_⟩
  have hlip : LipschitzOnWith K (fun x ↦ a • F₀ x) U := by
    refine LipschitzOnWith.weaken ?_ (le_max_left _ _)
    rw [lipschitzOnWith_iff_dist_le_mul] at hF₀ ⊢
    intro x hx y hy
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    have hle : |a| ≤ ((max B 1).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]; exact ha.trans (le_max_left B 1)
    simpa [NNReal.coe_mul, mul_assoc] using
      mul_le_mul hle (hF₀ x hx y hy) dist_nonneg (by positivity)
  let signB : ℝ := if 0 ≤ b then 1 else -1
  let G' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ signB • G x
  have hG' : ∀ x ∈ U, ‖G' x‖ ≤ M := fun x hx ↦ by
    dsimp [G', signB]; split_ifs <;> simp [hG x hx]
  refine norm_traj_perturbation_le hlip hG' hK (abs_nonneg b) ht
    (fun s hs ↦ ⟨hm₀ s hs, hx₀ s hs⟩) (fun s hs ↦ ⟨hm_eps s hs, ?_⟩) hinit
  have hrew : |b| • G' (x_eps s) = b • G (x_eps s) := by
    dsimp [G', signB]; rw [smul_smul]; split_ifs with hb
    · rw [abs_of_nonneg hb, mul_one]
    · rw [abs_of_neg (not_le.mp hb), mul_neg_one, neg_neg]
  rw [hrew]; exact hx_eps s hs

/-- Linear-drift finite-time escape, absence of forward-invariant trajectories, and absence of
periodic trajectories inside a domain $S$ where $L(x) \in (a, b)$ and $L(F(x)) \le -\kappa < 0$. -/
theorem escape_and_nonperiodic_of_linear_drift {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {a b κ : ℝ} (hκ : 0 < κ) (hab : a < b)
    (hL_range : ∀ x ∈ S, L x ∈ Set.Ioo a b) (hL_drift : ∀ x ∈ S, L (F x) ≤ -κ) :
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin d),
      (∀ t ∈ Set.Icc 0 ((b - a) / κ), HasDerivAt γ (F (γ t)) t) →
      ¬ ∀ t ∈ Set.Icc 0 ((b - a) / κ), γ t ∈ S) ∧
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin d),
      (∀ t ∈ Set.Ici 0, HasDerivAt γ (F (γ t)) t) → ¬ ∀ t ∈ Set.Ici 0, γ t ∈ S) ∧
    (∀ (γ : ℝ → EuclideanSpace ℝ (Fin d)) (t₀ P : ℝ), 0 < P →
      (∀ t ∈ Set.Icc t₀ (t₀ + P), HasDerivAt γ (F (γ t)) t) →
      (∀ t ∈ Set.Icc t₀ (t₀ + P), γ t ∈ S) → γ (t₀ + P) ≠ γ t₀) := by
  have hdec : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u v : ℝ}, u ≤ v →
      (∀ t ∈ Set.Icc u v, HasDerivAt γ (F (γ t)) t) →
      (∀ t ∈ Set.Icc u v, γ t ∈ S) → L (γ v) - L (γ u) ≤ -κ * (v - u) := fun {γ u v} huv hγ hS ↦
    sub_le_mul_of_hasDerivAt_le huv
      (fun t ht ↦ L.hasFDerivAt.comp_hasDerivAt t (hγ t ht))
      fun t ht ↦ hL_drift _ (hS t ⟨ht.1.le, ht.2.le⟩)
  let T : ℝ := (b - a) / κ
  have hT : 0 ≤ T := by positivity
  have h1 : ∀ γ : ℝ → EuclideanSpace ℝ (Fin d),
      (∀ t ∈ Set.Icc 0 T, HasDerivAt γ (F (γ t)) t) → ¬ ∀ t ∈ Set.Icc 0 T, γ t ∈ S :=
    fun γ hγ hS ↦ by
      have hsub := hdec hT hγ hS
      have h0 := hL_range _ (hS 0 ⟨le_rfl, hT⟩)
      have hT_mem := hL_range _ (hS T ⟨hT, le_rfl⟩)
      have hκT : -κ * (T - 0) = -(b - a) := by dsimp [T]; rw [sub_zero]; field_simp [hκ.ne']
      linarith [h0.2, hT_mem.1]
  refine ⟨h1, fun γ hγ hS ↦ h1 γ (fun t ht ↦ hγ t ht.1) fun t htc ↦ hS t htc.1, ?_⟩
  intro γ t₀ P hP hγ hS hper
  have hsub := hdec (by linarith : t₀ ≤ t₀ + P) hγ hS
  rw [hper] at hsub; nlinarith

/-! ### Part 2: Eq. (4.13) Donation-Game Formulas and 4D Perturbation / Escape Theorems -/

/-- Unit symmetric donation-game payoff direction $\mathbf{v}_1 = (1, 1/2, 1/2, 0)$
satisfying $\frac{1}{2}(\mathbf{f}_1 + J_1^2 \mathbf{f}_1) = (b - c)\mathbf{v}_1$. -/
noncomputable def donationSymmUnitVec : StrategySpace 1 :=
  toStrategy ![1, 1 / 2, 1 / 2, 0]

theorem donationSymmUnitVec_def :
    donationSymmUnitVec = toStrategy ![1, 1 / 2, 1 / 2, 0] := by rfl

private theorem donation_symm_vec (b c : ℝ) :
    (1 / 2 : ℝ) • (payoffVec 1 (donationStageMatrix b c) +
      matVec (playerSwapMatrix 1) (payoffVec 1 (donationStageMatrix b c))) =
      toStrategy ![b - c, (b - c) / 2, (b - c) / 2, 0] := by
  rw [(donation_payoffVec_playerSwap_eq 1 b c).1]
  ext i; fin_cases i <;>
    simp [donationSymmVec_def, toStrategy_apply, roundPair_def] <;> ring

private theorem donation_antisymm_vec (b c : ℝ) :
    (1 / 2 : ℝ) • (payoffVec 1 (donationStageMatrix b c) -
      matVec (playerSwapMatrix 1) (payoffVec 1 (donationStageMatrix b c))) =
      toStrategy ![0, -(b + c) / 2, (b + c) / 2, 0] := by
  rw [(donation_payoffVec_playerSwap_eq 1 b c).2]
  ext i; fin_cases i <;>
    simp [donationAntisymmVec_def, toStrategy_apply, roundPair_def] <;> ring

/-- **Eq. (4.13), symmetric part** (`\label{eq: Asym for concrete case}`, `main.tex:1524-1538`). -/
theorem symmPayoffDet_one_donation_eq_pressDyson4x4 (b c : ℝ) (p q : StrategySpace 1) :
    symmPayoffDet 1 (payoffVec 1 (donationStageMatrix b c)) p q =
      (pressDysonMatrix1 p q (toStrategy ![b - c, (b - c) / 2, (b - c) / 2, 0])).det /
        (pressDysonMatrix1 p q (onesVec 1)).det := by
  rw [symmPayoffDet_eq_payoffDet, donation_symm_vec, payoffDet_one_eq_pressDyson4x4]

/-- **Eq. (4.13), anti-symmetric part** (`\label{eq: Asym for concrete case}`,
`main.tex:1538-1553`). -/
theorem antisymmPayoffDet_one_donation_eq_pressDyson4x4 (b c : ℝ) (p q : StrategySpace 1) :
    antisymmPayoffDet 1 (payoffVec 1 (donationStageMatrix b c)) p q =
      (pressDysonMatrix1 p q (toStrategy ![0, -(b + c) / 2, (b + c) / 2, 0])).det /
        (pressDysonMatrix1 p q (onesVec 1)).det := by
  rw [antisymmPayoffDet_eq_payoffDet, donation_antisymm_vec, payoffDet_one_eq_pressDyson4x4]

/-- Homogeneity of `mem1AppendixNum` in its payoff vector argument `f`. -/
theorem mem1AppendixNum_smul (r : ℝ) (f p : StrategySpace 1) (i : Fin 4) :
    mem1AppendixNum (r • f) p i = r * mem1AppendixNum f p i := by
  rcases i with ⟨i, hi⟩; interval_cases i
  · change mem1AppendixNum (r • f) p 0 = r * mem1AppendixNum f p 0
    simp only [mem1AppendixNum_zero, PiLp.smul_apply, smul_eq_mul]; ring
  · change mem1AppendixNum (r • f) p 1 = r * mem1AppendixNum f p 1
    simp only [mem1AppendixNum_one, PiLp.smul_apply, smul_eq_mul]; ring
  · change mem1AppendixNum (r • f) p 2 = r * mem1AppendixNum f p 2
    simp only [mem1AppendixNum_two, PiLp.smul_apply, smul_eq_mul]; ring
  · change mem1AppendixNum (r • f) p 3 = r * mem1AppendixNum f p 3
    simp only [mem1AppendixNum_three, PiLp.smul_apply, smul_eq_mul]; ring

/-- Continuity of each coordinate of `mem1AppendixNum f`. -/
theorem continuous_mem1AppendixNum_coord (f : StrategySpace 1) (i : Fin 4) :
    Continuous fun p : StrategySpace 1 ↦ mem1AppendixNum f p i := by
  have hc : ∀ k : Fin 4, Continuous fun x : StrategySpace 1 ↦ x.ofLp k :=
    fun k ↦ continuous_ofLp_coord k
  have hp0 := hc 0; have hp1 := hc 1; have hp2 := hc 2; have hp3 := hc 3
  rcases i with ⟨i, hi⟩; interval_cases i
  · change Continuous fun p : StrategySpace 1 ↦ mem1AppendixNum f p 0
    rw [funext (mem1AppendixNum_zero f)]; dsimp only; fun_prop
  · change Continuous fun p : StrategySpace 1 ↦ mem1AppendixNum f p 1
    rw [funext (mem1AppendixNum_one f)]; dsimp only; fun_prop
  · change Continuous fun p : StrategySpace 1 ↦ mem1AppendixNum f p 2
    rw [funext (mem1AppendixNum_two f)]; dsimp only; fun_prop
  · change Continuous fun p : StrategySpace 1 ↦ mem1AppendixNum f p 3
    rw [funext (mem1AppendixNum_three f)]; dsimp only; fun_prop

/-- Parameter-independent unit anti-symmetric memory-1 vector field on `StrategySpace 1`. -/
noncomputable def mem1AntisymmUnit (p : StrategySpace 1) : StrategySpace 1 :=
  mem1AntisymmFormula (toStrategy ![0, -1, 0, 0]) p

theorem mem1AntisymmUnit_def (p : StrategySpace 1) :
    mem1AntisymmUnit p = mem1AntisymmFormula (toStrategy ![0, -1, 0, 0]) p := by rfl

/-- Parameter-independent unit symmetric memory-1 vector field on `StrategySpace 1`. -/
noncomputable def mem1SymmUnit (p : StrategySpace 1) : StrategySpace 1 :=
  mem1AppendixField donationSymmUnitVec p

theorem mem1SymmUnit_def (p : StrategySpace 1) :
    mem1SymmUnit p = mem1AppendixField donationSymmUnitVec p := by rfl

private theorem antisymmAdaptiveField_one_donation_eq (b c : ℝ) {p : StrategySpace 1}
    (hdet : pressDysonDet 1 (onesVec 1) p p ≠ 0) :
    antisymmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c)) p =
      (b + c) • mem1AntisymmUnit p := by
  have hsub : (payoffVec 1 (donationStageMatrix b c)).ofLp 1 -
      (payoffVec 1 (donationStageMatrix b c)).ofLp 2 = -(b + c) := by
    have hrp1 : roundPair 1 1 0 = 1 := by ext; simp
    have hrp2 : roundPair 1 2 0 = 2 := by ext; simp
    simp only [payoffVec_apply, Fin.sum_univ_one, hrp1, hrp2, stageRoundPayoff_one,
      stageRoundPayoff_two, donationStageMatrix_01, donationStageMatrix_10, Nat.cast_one,
      div_one, one_mul]
    ring
  rw [antisymmAdaptiveField_one_eq_explicit _ hdet, mem1AntisymmUnit_def]
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, mem1AntisymmFormula_def, mem1AntisymmFormula_def,
    toStrategy_apply, toStrategy_apply]
  have hf : (toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 1 -
      (toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 2 = -1 := by
    simp [toStrategy_apply]
  rcases i with ⟨i, hi⟩; interval_cases i
  · change (p.ofLp 3 * ((payoffVec 1 (donationStageMatrix b c)).ofLp 1 -
        (payoffVec 1 (donationStageMatrix b c)).ofLp 2) *
        (-p.ofLp 3 * (p.ofLp 1 + p.ofLp 2) + 2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 3) /
        mem1AntisymmDenom p) =
      (b + c) * (p.ofLp 3 * ((toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 1 -
          (toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 2) *
        (-p.ofLp 3 * (p.ofLp 1 + p.ofLp 2) + 2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 3) /
        mem1AntisymmDenom p)
    rw [hsub, hf]; ring
  · change (-(p.ofLp 0 - 1) * p.ofLp 3 * ((payoffVec 1 (donationStageMatrix b c)).ofLp 1 -
        (payoffVec 1 (donationStageMatrix b c)).ofLp 2) * (p.ofLp 0 - p.ofLp 3 + 1) /
        mem1AntisymmDenom p) =
      (b + c) * (-(p.ofLp 0 - 1) * p.ofLp 3 * ((toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 1 -
          (toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 2) * (p.ofLp 0 - p.ofLp 3 + 1) /
        mem1AntisymmDenom p)
    rw [hsub, hf]; ring
  · change (-(p.ofLp 0 - 1) * p.ofLp 3 * ((payoffVec 1 (donationStageMatrix b c)).ofLp 1 -
        (payoffVec 1 (donationStageMatrix b c)).ofLp 2) * (p.ofLp 0 - p.ofLp 3 + 1) /
        mem1AntisymmDenom p) =
      (b + c) * (-(p.ofLp 0 - 1) * p.ofLp 3 * ((toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 1 -
          (toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 2) * (p.ofLp 0 - p.ofLp 3 + 1) /
        mem1AntisymmDenom p)
    rw [hsub, hf]; ring
  · change ((p.ofLp 0 - 1) * ((payoffVec 1 (donationStageMatrix b c)).ofLp 1 -
        (payoffVec 1 (donationStageMatrix b c)).ofLp 2) *
        (p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
          p.ofLp 1 + p.ofLp 2 - 1) / mem1AntisymmDenom p) =
      (b + c) * ((p.ofLp 0 - 1) * ((toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 1 -
          (toStrategy (N := 1) ![0, -1, 0, 0]).ofLp 2) *
        (p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 2 * p.ofLp 1 * p.ofLp 2 +
          p.ofLp 1 + p.ofLp 2 - 1) / mem1AntisymmDenom p)
    rw [hsub, hf]; ring

/-- Exact $(b+c, b-c)$ decomposition of the 4D donation-game `adaptiveField` on $C_1 = (0, 1)^4$. -/
theorem adaptiveField_one_donation_decomp (b c : ℝ) {p : StrategySpace 1}
    (hp : p ∈ openStrategyCube 1) :
    adaptiveField 1 (payoffVec 1 (donationStageMatrix b c)) p =
      (b + c) • mem1AntisymmUnit p + (b - c) • mem1SymmUnit p := by
  have hdet := pressDysonDet_onesVec_ne_zero (by decide) hp hp
  have hs : symmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c)) p =
      (b - c) • mem1SymmUnit p := by
    rw [symmAdaptiveField_def]
    have heq : (fun x ↦ symmPayoffDet 1 (payoffVec 1 (donationStageMatrix b c)) x p) =
        fun x ↦ payoffDet 1 ((b - c) • donationSymmUnitVec) x p := by
      ext x
      rw [symmPayoffDet_eq_payoffDet, donation_symm_vec]
      congr 1; ext i; fin_cases i <;> simp [donationSymmUnitVec_def] <;> ring
    rw [heq, ← adaptiveField_def, adaptiveField_one_eq_appendix _ hdet, mem1SymmUnit_def]
    ext i; rw [PiLp.smul_apply, smul_eq_mul, mem1AppendixField_def, mem1AppendixField_def,
      toStrategy_apply, toStrategy_apply, mem1AppendixNum_smul]; ring
  rw [adaptiveField_eq_antisymm_add_symm (by decide) _ hp,
    antisymmAdaptiveField_one_donation_eq b c hdet, hs]

private theorem mem1AntisymmDenom_pos_of_mem {p : StrategySpace 1}
    (hp : p ∈ openStrategyCube 1) : 0 < mem1AntisymmDenom p := by
  have hlt := pressDysonDet_onesVec_lt_zero (by decide) hp hp
  rw [pressDysonDet_one_onesVec_diag_eq] at hlt
  rw [mem1AntisymmDenom_def]; linarith

private theorem mem1AntisymmUnit_lipschitzOnWith {K : Set (StrategySpace 1)}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ openStrategyCube 1) :
    ∃ K_lip : NNReal, 0 < (K_lip : ℝ) ∧ LipschitzOnWith K_lip mem1AntisymmUnit K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, by simp⟩
  have hbounds : ∀ i : Fin 4, ∃ a b : ℝ, 0 < a ∧ b < 1 ∧
      ∀ p ∈ K, p.ofLp i ∈ Set.Icc a b := fun i ↦ by
    obtain ⟨pmin, hpmin_mem, hpmin⟩ := hK_comp.exists_isMinOn hK_ne
      (continuous_ofLp_coord (d := 4) i).continuousOn
    obtain ⟨pmax, hpmax_mem, hpmax⟩ := hK_comp.exists_isMaxOn hK_ne
      (continuous_ofLp_coord (d := 4) i).continuousOn
    exact ⟨pmin.ofLp i, pmax.ofLp i, (mem_openStrategyCube_iff.mp (hK_sub hpmin_mem) i).1,
      (mem_openStrategyCube_iff.mp (hK_sub hpmax_mem) i).2,
      fun p hp ↦ ⟨hpmin hp, hpmax hp⟩⟩
  choose a b ha hb hIcc using hbounds
  let Q : Set (StrategySpace 1) := {p | ∀ i, p.ofLp i ∈ Set.Icc (a i) (b i)}
  have hKQ : K ⊆ Q := fun p hp i ↦ hIcc i p hp
  have hQU : Q ⊆ openStrategyCube 1 := fun p hp ↦ mem_openStrategyCube_iff.mpr fun i ↦
    ⟨lt_of_lt_of_le (ha i) (hp i).1, lt_of_le_of_lt (hp i).2 (hb i)⟩
  have hc : ∀ k : Fin 4, ContDiff ℝ 1 fun x : StrategySpace 1 ↦ x.ofLp k :=
    fun k ↦ contDiff_ofLp_coord k
  have hp0 := hc 0; have hp1 := hc 1; have hp2 := hc 2; have hp3 := hc 3
  have hcd_den : ContDiff ℝ 1 mem1AntisymmDenom := by
    have heq : mem1AntisymmDenom = fun p : StrategySpace 1 ↦ 2 * (p.ofLp 1 - p.ofLp 2 - 1) *
        ((-2 * p.ofLp 0 + p.ofLp 1 + p.ofLp 2 + 1) * p.ofLp 3 ^ 2 +
          2 * (p.ofLp 0 ^ 2 - p.ofLp 1 * p.ofLp 2 - 1) * p.ofLp 3 -
          (p.ofLp 0 - 1) * (-2 * p.ofLp 2 * p.ofLp 1 + p.ofLp 1 + p.ofLp 2 +
            p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 1)) := by
      ext p; rw [mem1AntisymmDenom_def, mem1DenomQuad_def]
    rw [heq]; fun_prop
  obtain ⟨L, hL, hlipQ⟩ := lipschitzOnWith_of_contDiffAt (F := mem1AntisymmUnit)
    hQU (isCompact_coordBox a b) (convex_coordBox a b) fun (i : Fin 4) x hx ↦ by
    have hA_ne : mem1AntisymmDenom x ≠ 0 := (mem1AntisymmDenom_pos_of_mem hx).ne'
    rcases i with ⟨i, hi⟩; interval_cases i
    · have h : (fun p : StrategySpace 1 ↦ (mem1AntisymmUnit p).ofLp 0) =
          fun p ↦ (p.ofLp 3 * (-1 - 0) * (-p.ofLp 3 * (p.ofLp 1 + p.ofLp 2) +
            2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 3)) * (mem1AntisymmDenom p)⁻¹ := by
        ext p; rw [mem1AntisymmUnit_def, mem1AntisymmFormula_def, toStrategy_apply, div_eq_mul_inv]
        simp [toStrategy_apply]
      change ContDiffAt ℝ 1 (fun q ↦ (mem1AntisymmUnit q).ofLp 0) x
      rw [h]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt.mul (hcd_den.contDiffAt.inv hA_ne)
    · have h : (fun p : StrategySpace 1 ↦ (mem1AntisymmUnit p).ofLp 1) =
          fun p ↦ (-(p.ofLp 0 - 1) * p.ofLp 3 * (-1 - 0) * (p.ofLp 0 - p.ofLp 3 + 1)) *
            (mem1AntisymmDenom p)⁻¹ := by
        ext p; rw [mem1AntisymmUnit_def, mem1AntisymmFormula_def, toStrategy_apply, div_eq_mul_inv]
        simp [toStrategy_apply]; ring
      change ContDiffAt ℝ 1 (fun q ↦ (mem1AntisymmUnit q).ofLp 1) x
      rw [h]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt.mul (hcd_den.contDiffAt.inv hA_ne)
    · have h : (fun p : StrategySpace 1 ↦ (mem1AntisymmUnit p).ofLp 2) =
          fun p ↦ (-(p.ofLp 0 - 1) * p.ofLp 3 * (-1 - 0) * (p.ofLp 0 - p.ofLp 3 + 1)) *
            (mem1AntisymmDenom p)⁻¹ := by
        ext p; rw [mem1AntisymmUnit_def, mem1AntisymmFormula_def, toStrategy_apply, div_eq_mul_inv]
        simp [toStrategy_apply]; ring
      change ContDiffAt ℝ 1 (fun q ↦ (mem1AntisymmUnit q).ofLp 2) x
      rw [h]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt.mul (hcd_den.contDiffAt.inv hA_ne)
    · have h : (fun p : StrategySpace 1 ↦ (mem1AntisymmUnit p).ofLp 3) =
          fun p ↦ ((p.ofLp 0 - 1) * (-1 - 0) * (p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) -
            2 * p.ofLp 1 * p.ofLp 2 + p.ofLp 1 + p.ofLp 2 - 1)) * (mem1AntisymmDenom p)⁻¹ := by
        ext p; rw [mem1AntisymmUnit_def, mem1AntisymmFormula_def, toStrategy_apply, div_eq_mul_inv]
        simp [toStrategy_apply]; ring
      change ContDiffAt ℝ 1 (fun q ↦ (mem1AntisymmUnit q).ofLp 3) x
      rw [h]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt.mul (hcd_den.contDiffAt.inv hA_ne)
  exact ⟨L, hL, hlipQ.mono hKQ⟩

private theorem mem1SymmUnit_continuousOn :
    ContinuousOn mem1SymmUnit (openStrategyCube 1) := fun p hp ↦ by
  refine (continuousAt_of_coord fun i ↦ ?_).continuousWithinAt
  have hden : Continuous mem1AppendixDenom := by
    have heq : mem1AppendixDenom = fun q : StrategySpace 1 ↦ (q.ofLp 1 - q.ofLp 2 - 1) *
        ((-2 * q.ofLp 0 + q.ofLp 1 + q.ofLp 2 + 1) * q.ofLp 3 ^ 2 +
          2 * (q.ofLp 0 ^ 2 - q.ofLp 1 * q.ofLp 2 - 1) * q.ofLp 3 -
          (q.ofLp 0 - 1) * (-2 * q.ofLp 2 * q.ofLp 1 + q.ofLp 1 + q.ofLp 2 +
            q.ofLp 0 * (q.ofLp 1 + q.ofLp 2 - 1) - 1)) ^ 2 := by
      ext q; rw [mem1AppendixDenom_def, mem1DenomQuad_def]
    have hc : ∀ k : Fin 4, Continuous fun x : StrategySpace 1 ↦ x.ofLp k :=
      fun k ↦ continuous_ofLp_coord k
    have hp0 := hc 0; have hp1 := hc 1; have hp2 := hc 2; have hp3 := hc 3
    rw [heq]; fun_prop
  have hden_ne : mem1AppendixDenom p ≠ 0 := by
    have hlt := pressDysonDet_onesVec_lt_zero (by decide) hp hp
    rw [pressDysonDet_one_onesVec_diag_eq] at hlt
    rw [mem1AppendixDenom_def]
    exact mul_ne_zero (fun h ↦ by rw [h] at hlt; linarith)
      (pow_ne_zero 2 fun h ↦ by rw [h, mul_zero] at hlt; linarith)
  have hfun : (fun q ↦ (mem1SymmUnit q).ofLp i) =
      fun q ↦ mem1AppendixNum donationSymmUnitVec q i / mem1AppendixDenom q := by
    ext q; rw [mem1SymmUnit_def, mem1AppendixField_def, toStrategy_apply]
  rw [hfun]
  exact ((continuous_mem1AppendixNum_coord donationSymmUnitVec i).continuousAt.div
    hden.continuousAt hden_ne)

/-- **4D perturbation closeness (`main.tex:1568-1569`)**: for any compact $K \subseteq (0, 1)^4$,
bound $|b + c| \le B$, horizon $T$, and $\delta > 0$, full 4D trajectories in $K$ stay
$\delta$-close to the anti-symmetric 4D trajectory for small $|b - c|$. -/
theorem mem1_perturbation_closeness {K : Set (StrategySpace 1)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ openStrategyCube 1) {B T δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ b c : ℝ, |b + c| ≤ B → |b - c| < η →
      ∀ {p₀ p_eps : ℝ → StrategySpace 1},
        IsTrajectoryOn (antisymmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc 0 T) p₀ →
        IsTrajectoryOn (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc 0 T) p_eps →
        (∀ t ∈ Set.Icc 0 T, p₀ t ∈ K) → (∀ t ∈ Set.Icc 0 T, p_eps t ∈ K) →
        p_eps 0 = p₀ 0 → ∀ t ∈ Set.Icc 0 T, ‖p_eps t - p₀ t‖ < δ := by
  obtain ⟨K₀, _, hlip⟩ := mem1AntisymmUnit_lipschitzOnWith hK_comp hK_sub
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (mem1SymmUnit_continuousOn.mono hK_sub)
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨K_lip, hK_lip, hres⟩ := norm_perturbation_bound_of_bounded hlip
    (fun p hp ↦ (hM₀ p hp).trans (le_max_left M₀ 0)) (B := B)
  let η : ℝ := δ * (K_lip : ℝ) / ((M + 1) * Real.exp ((K_lip : ℝ) * T))
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun b c hB hbc {p₀ p_eps} hp₀ hp_eps hm₀ hm_eps hinit t ht ↦ ?_⟩
  have hp₀' : ∀ s ∈ Set.Icc 0 t, HasDerivAt p₀ ((b + c) • mem1AntisymmUnit (p₀ s)) s :=
    fun s hs ↦ by
      have hp_mem := hK_sub (hm₀ s ⟨hs.1, hs.2.trans ht.2⟩)
      have hdet := pressDysonDet_onesVec_ne_zero (by decide) hp_mem hp_mem
      have hd := (isTrajectoryOn_iff.mp hp₀) s ⟨hs.1, hs.2.trans ht.2⟩
      rwa [antisymmAdaptiveField_one_donation_eq b c hdet] at hd
  have hp_eps' : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt p_eps ((b + c) • mem1AntisymmUnit (p_eps s) +
        (b - c) • mem1SymmUnit (p_eps s)) s := fun s hs ↦ by
    have hp_mem := hK_sub (hm_eps s ⟨hs.1, hs.2.trans ht.2⟩)
    have hd := (isTrajectoryOn_iff.mp hp_eps) s ⟨hs.1, hs.2.trans ht.2⟩
    rwa [adaptiveField_one_donation_decomp b c hp_mem] at hd
  have hle := hres hB ht.1 hp₀' hp_eps' (fun s hs ↦ hm₀ s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hm_eps s ⟨hs.1, hs.2.trans ht.2⟩) hinit
  have hexp : Real.exp ((K_lip : ℝ) * t) - 1 < Real.exp ((K_lip : ℝ) * T) := by
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_lip.le); linarith
  have hmul : (|b - c| * M / (K_lip : ℝ)) * (Real.exp ((K_lip : ℝ) * t) - 1) ≤
      (|b - c| * (M + 1) / (K_lip : ℝ)) * Real.exp ((K_lip : ℝ) * T) := by
    have h1 : |b - c| * M / (K_lip : ℝ) ≤ |b - c| * (M + 1) / (K_lip : ℝ) := by
      gcongr; linarith
    have h2 : 0 ≤ Real.exp ((K_lip : ℝ) * t) - 1 := by
      have := Real.one_le_exp (mul_nonneg hK_lip.le ht.1); linarith
    exact mul_le_mul h1 hexp.le h2 (by positivity)
  have hlt : (|b - c| * (M + 1) / (K_lip : ℝ)) * Real.exp ((K_lip : ℝ) * T) < δ := by
    have hstep : (|b - c| * (M + 1) / (K_lip : ℝ)) * Real.exp ((K_lip : ℝ) * T) <
        (η * (M + 1) / (K_lip : ℝ)) * Real.exp ((K_lip : ℝ) * T) := by gcongr
    have hsimp : (η * (M + 1) / (K_lip : ℝ)) * Real.exp ((K_lip : ℝ) * T) = δ := by
      dsimp [η]; field_simp [hK_lip.ne']
    linarith
  linarith

/-- **4D compact-domain finite-time escape and non-periodicity (`main.tex:1568-1569`)**: on any
compact $K \subseteq (0, 1)^4$ and for any $s > 0$, whenever $s \le b + c$ and $|b - c|$ is
sufficiently small, $\dot{p}_{CC} \le -\kappa < 0$ on $K$, so every 4D trajectory escapes $K$ in
finite time and $K$ contains no forward-invariant or periodic trajectories. -/
theorem mem1_compact_escape_of_small_sub {K : Set (StrategySpace 1)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ openStrategyCube 1) {s : ℝ} (hs : 0 < s) :
    ∃ (η T_max : ℝ), 0 < η ∧ 0 < T_max ∧ ∀ b c : ℝ, s ≤ b + c → |b - c| < η →
      (∀ p : ℝ → StrategySpace 1,
        IsTrajectoryOn (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc 0 T_max) p →
        ¬ ∀ t ∈ Set.Icc 0 T_max, p t ∈ K) ∧
      (∀ p : ℝ → StrategySpace 1,
        IsTrajectoryOn (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c)))
          (Set.Ici 0) p →
        ¬ ∀ t ∈ Set.Ici 0, p t ∈ K) ∧
      (∀ (p : ℝ → StrategySpace 1) (t₀ P : ℝ), 0 < P →
        IsTrajectoryOn (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc t₀ (t₀ + P)) p →
        (∀ t ∈ Set.Icc t₀ (t₀ + P), p t ∈ K) → p (t₀ + P) ≠ p t₀) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ _ ↦ ⟨fun p _ h ↦ h 0 ⟨le_rfl, zero_le_one⟩,
      fun p _ h ↦ h 0 le_rfl,
      fun p t₀ P hP _ h ↦ False.elim (h t₀ ⟨le_rfl, by linarith⟩)⟩⟩
  have hanti_cont : ContinuousOn (fun p : StrategySpace 1 ↦ (mem1AntisymmUnit p).ofLp 0) K := by
    obtain ⟨_, _, hlip⟩ := mem1AntisymmUnit_lipschitzOnWith hK_comp hK_sub
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp_continuousOn hlip.continuousOn
  obtain ⟨p_max, hp_max_mem, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hanti_cont
  have hp_max_neg : (mem1AntisymmUnit p_max).ofLp 0 < 0 := by
    have hdet := pressDysonDet_onesVec_ne_zero (by decide) (hK_sub hp_max_mem) (hK_sub hp_max_mem)
    have hlt := antisymmAdaptiveField_one_cc_lt_zero
      (f := toStrategy ![0, -1, 0, 0]) (by norm_num [toStrategy_apply]) (hK_sub hp_max_mem)
    rwa [antisymmAdaptiveField_one_eq_explicit _ hdet, ← mem1AntisymmUnit_def] at hlt
  let c₀ : ℝ := -(mem1AntisymmUnit p_max).ofLp 0
  have hc₀ : 0 < c₀ := by linarith
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (mem1SymmUnit_continuousOn.mono hK_sub)
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  let η : ℝ := s * c₀ / (2 * (M + 1))
  let κ : ℝ := s * c₀ / 2
  have hη : 0 < η := by positivity
  have hκ : 0 < κ := by positivity
  refine ⟨η, 1 / κ, hη, by positivity, fun b c hbc_ge hbc_lt ↦ ?_⟩
  have hdrift : ∀ p ∈ K,
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
        (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c)) p) ≤ -κ := fun p hp ↦ by
    rw [EuclideanSpace.coe_proj, adaptiveField_one_donation_decomp b c (hK_sub hp)]
    dsimp only
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : (mem1AntisymmUnit p).ofLp 0 ≤ -c₀ := by
      have hle : (mem1AntisymmUnit p).ofLp 0 ≤ (mem1AntisymmUnit p_max).ofLp 0 := hp_max hp
      dsimp [c₀]; linarith
    have h2 : (b + c) * (mem1AntisymmUnit p).ofLp 0 ≤ -(s * c₀) := by
      have hpos : 0 < b + c := lt_of_lt_of_le hs hbc_ge
      nlinarith
    have h3 : (b - c) * (mem1SymmUnit p).ofLp 0 ≤ s * c₀ / 2 := by
      have hn : |(mem1SymmUnit p).ofLp 0| ≤ M :=
        (PiLp.norm_apply_le (mem1SymmUnit p) 0).trans ((hM₀ p hp).trans (le_max_left M₀ 0))
      have ha : |(b - c) * (mem1SymmUnit p).ofLp 0| ≤ |b - c| * (M + 1) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have hle : |b - c| * (M + 1) ≤ η * (M + 1) :=
        mul_le_mul_of_nonneg_right hbc_lt.le (by positivity)
      have heq : η * (M + 1) = s * c₀ / 2 := by
        dsimp [η]; field_simp [show (M + 1) ≠ 0 by linarith]
      linarith [le_abs_self ((b - c) * (mem1SymmUnit p).ofLp 0)]
    linarith [show -κ = -(s * c₀) + s * c₀ / 2 by dsimp [κ]; ring]
  have hres := escape_and_nonperiodic_of_linear_drift (d := 2 ^ (2 * 1))
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 ^ (2 * 1))))
    hκ zero_lt_one (fun p hp ↦ by simpa using mem_openStrategyCube_iff.mp (hK_sub hp) 0) hdrift
  have h10 : ((1 : ℝ) - 0) / κ = 1 / κ := by rw [sub_zero]
  rw [h10] at hres
  exact ⟨fun p hp ↦ hres.1 p (isTrajectoryOn_iff.mp hp),
    fun p hp ↦ hres.2.1 p (isTrajectoryOn_iff.mp hp),
    fun p t₀ P hP hp ↦ hres.2.2 p t₀ P hP (isTrajectoryOn_iff.mp hp)⟩

/-- Combined 4D perturbation closeness and compact-domain finite-time escape theorem
(`main.tex:1568-1569`). -/
theorem mem1_perturbation_and_finite_time_escape {K : Set (StrategySpace 1)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ openStrategyCube 1) {s B T δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ (η T_max : ℝ), 0 < η ∧ 0 < T_max ∧ ∀ b c : ℝ, s ≤ b + c → |b + c| ≤ B → |b - c| < η →
      (∀ {p₀ p_eps : ℝ → StrategySpace 1},
        IsTrajectoryOn (antisymmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc 0 T) p₀ →
        IsTrajectoryOn (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc 0 T) p_eps →
        (∀ t ∈ Set.Icc 0 T, p₀ t ∈ K) → (∀ t ∈ Set.Icc 0 T, p_eps t ∈ K) →
        p_eps 0 = p₀ 0 → ∀ t ∈ Set.Icc 0 T, ‖p_eps t - p₀ t‖ < δ) ∧
      (∀ p : ℝ → StrategySpace 1,
        IsTrajectoryOn (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc 0 T_max) p →
        ¬ ∀ t ∈ Set.Icc 0 T_max, p t ∈ K) ∧
      (∀ (p : ℝ → StrategySpace 1) (t₀ P : ℝ), 0 < P →
        IsTrajectoryOn (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc t₀ (t₀ + P)) p →
        (∀ t ∈ Set.Icc t₀ (t₀ + P), p t ∈ K) → p (t₀ + P) ≠ p t₀) := by
  obtain ⟨η₁, hη₁, hclose⟩ := mem1_perturbation_closeness hK_comp hK_sub hδ
  obtain ⟨η₂, T_max, hη₂, hT_max, hesc⟩ := mem1_compact_escape_of_small_sub hK_comp hK_sub hs
  refine ⟨min η₁ η₂, T_max, lt_min hη₁ hη₂, hT_max, fun b c hge hB hlt ↦ ?_⟩
  have he := hesc b c hge (lt_of_lt_of_le hlt (min_le_right _ _))
  exact ⟨fun h0 heps hm0 hmeps hinit ↦
      hclose b c hB (lt_of_lt_of_le hlt (min_le_left _ _)) h0 heps hm0 hmeps hinit,
    he.1, he.2.2⟩

end Papers.arxiv_2411_09535
