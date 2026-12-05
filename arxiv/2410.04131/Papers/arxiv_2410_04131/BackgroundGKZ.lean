module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikishan, Sneh Lata, Dinesh Singh, "A
   several variables Kowalski-S\lodkowski theorem for topological spaces", arXiv:2410.04131,
   https://arxiv.org/abs/2410.04131. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Section 1 Background Function-Space GKZ Theorems (`arXiv:2410.04131`)

This module gives self-contained proofs under standard Lean axioms of the three background
function-space Gleason–Kahane–Żelazko (GKZ) theorems stated in Section 1 of Jaikishan, Sneh Lata,
and Dinesh Singh, *"A several variables Kowalski-Słodkowski theorem for topological spaces"*
(`arXiv:2410.04131`, `KS-several-variables-3.tex`, lines 118–178):

1. `exp_eq_of_zero_free_exponential_type`: Every zero-free entire function $\varphi : \mathbb{C}
   \to \mathbb{C}$ of exponential type with $\varphi(0) = 1$ has the form $\varphi(z) = e^{c z}$.
2. `mashreghi_ransford_banach_space` (Theorem 1.4, Mashreghi–Ransford [2015,
   Theorem 3.1]): Function-space GKZ theorem on Banach spaces of functions on the open unit disc
   $\mathbb{D}$ satisfying $(\mathcal{X}1)$–$(\mathcal{X}3)$ and $(\mathcal{W}1)$–$(\mathcal{W}2)$.
3. `jaikishan_lata_singh_thm` (Theorem 1.5, Jaikishan–Lata–Singh [2024,
   Theorem B]): GKZ theorem on topological vector spaces of functions on $D(0, r)$ for continuous
   linear functionals non-vanishing on $\{(z - \lambda)^n : n \ge 0,\, |\lambda| \ge r\}$.
4. `sampat_several_variables_gkz` (Theorem 1.6, Sampat [2021, Theorem 1.4]):
   Several-variables GKZ theorem on Banach spaces satisfying $(\mathrm{JS}1)$–$(\mathrm{JS}3)$
   over an open set $U \subseteq \mathbb{C}^n$ for continuous linear functionals non-vanishing on
   $\{e^{v \cdot z} : v \in \mathbb{C}^n\}$.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2410_04131

/-! ### 0. Entire Zero-Free Functions of Exponential Type & Power-Series Extraction -/

/-- An entire zero-free complex function of exponential type normalized by $\varphi(0) = 1$ has the
form $\varphi(z) = e^{c z}$ for some $c \in \mathbb{C}$. -/
theorem exp_eq_of_zero_free_exponential_type {φ : ℂ → ℂ}
    (hdiff : Differentiable ℂ φ) (h0 : φ 0 = 1) (hne : ∀ z : ℂ, φ z ≠ 0)
    {C M : ℝ} (hC : 0 < C) (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖φ z‖ ≤ C * Real.exp (M * ‖z‖)) :
    ∃ c : ℂ, ∀ z : ℂ, φ z = Complex.exp (c * z) := by
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) :=
    convex_univ.isSimplyConnected Set.univ_nonempty
  have hne_img : (0 : ℂ) ∉ φ '' Set.univ := by
    rintro ⟨z, -, hz⟩
    exact hne z hz
  obtain ⟨h₀, hh₀_diff, hh₀_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_univ hdiff.differentiableOn hne_img
  let h : ℂ → ℂ := fun z ↦ h₀ z - h₀ 0
  have hh_diff : Differentiable ℂ h :=
    (differentiableOn_univ.mp hh₀_diff).sub (differentiable_const _)
  have hh0 : h 0 = 0 := sub_self _
  have hφ : ∀ z : ℂ, Complex.exp (h z) = φ z := fun z ↦ by
    have hz := hh₀_exp (Set.mem_univ z)
    have h0' := hh₀_exp (Set.mem_univ (0 : ℂ))
    simp only [Function.comp_apply] at hz h0'
    rw [show h z = h₀ z - h₀ 0 from rfl, Complex.exp_sub, hz, h0', h0, div_one]
  have hre : ∀ z : ℂ, (h z).re ≤ Real.log C + M * ‖z‖ := fun z ↦ by
    have hexp : Real.exp (h z).re ≤ Real.exp (Real.log C + M * ‖z‖) := by
      rw [← Complex.norm_exp, hφ z, Real.exp_add, Real.exp_log hC]
      exact hbound z
    exact Real.exp_le_exp.mp hexp
  let A : ℝ := max 1 (Real.log C)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlogC_le : Real.log C ≤ A := le_max_right _ _
  have hbigO : h =O[Bornology.cobounded ℂ] fun z : ℂ ↦ z ^ 1 := by
    refine Asymptotics.IsBigO.of_bound (2 * A + 4 * M) ?_
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (1 : ℝ)] with z hz1
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
    let R : ℝ := 2 * ‖z‖
    have hR_pos : 0 < R := by dsimp [R]; linarith
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [R]
      linarith
    let K : ℝ := A + 2 * M * ‖z‖
    have hK_pos : 0 < K := by
      have : 0 ≤ 2 * M * ‖z‖ := by positivity
      dsimp [K]
      linarith
    have hmaps : Set.MapsTo h (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ K} := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have h1 : (h w).re ≤ Real.log C + M * ‖w‖ := hre w
      have h2 : M * ‖w‖ ≤ M * R := mul_le_mul_of_nonneg_left hw.le hM
      dsimp [K, R] at h2 ⊢
      linarith
    have hbc := Complex.borelCaratheodory_zero hK_pos hh_diff.differentiableOn hmaps hR_pos
      hz_ball hh0
    have hRsub : R - ‖z‖ = ‖z‖ := by dsimp [R]; ring
    rw [hRsub, mul_div_cancel_right₀ _ hz_pos.ne'] at hbc
    have hle : 2 * K ≤ (2 * A + 4 * M) * ‖z‖ := by
      dsimp [K]
      have h2A : 2 * A ≤ 2 * A * ‖z‖ := by nlinarith
      linarith
    simpa [pow_one] using hbc.trans hle
  obtain ⟨p, hp_deg, hp_eq⟩ :=
    Differentiable.exists_eq_polynomial_eval_of_isBigO_pow hh_diff hbigO
  refine ⟨p.coeff 1, fun z ↦ ?_⟩
  have hp_form : ∀ w : ℂ, p.eval w = p.coeff 0 + p.coeff 1 * w := by
    intro w
    have hsum := Polynomial.as_sum_range_C_mul_X_pow p
    have hlt : p.natDegree + 1 ≤ 2 := by omega
    have hsum2 : p = ∑ i ∈ Finset.range 2, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [hsum]
      refine Finset.sum_subset (Finset.range_mono hlt) fun i _ hi ↦ ?_
      have hgt : p.natDegree < i := by
        rw [Finset.mem_range] at hi
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
    rw [hsum2]
    simp [Finset.sum_range_succ]
  have hp0 : p.coeff 0 = 0 := by
    have := congrArg (fun f : ℂ → ℂ ↦ f 0) hp_eq
    rw [hh0, hp_form 0, mul_zero, add_zero] at this
    exact this.symm
  have hz_eq : h z = p.coeff 1 * z := by
    have := congrArg (fun f : ℂ → ℂ ↦ f z) hp_eq
    rw [hp_form z, hp0, zero_add] at this
    exact this
  rw [← hφ z, hz_eq]

/-- If two power series $\sum a_k z^k$ and $\sum b_k z^k$ converge everywhere on $\mathbb{C}$ to
the same function, then $a_k = b_k$ for all $k \in \mathbb{N}$. -/
private theorem coeff_eq_of_forall_hasSum {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ z : ℂ, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z))
    (hb : ∀ z : ℂ, HasSum (fun k : ℕ ↦ b k * z ^ k) (f z)) :
    ∀ k : ℕ, a k = b k := by
  have mkSeries : ∀ (c : ℕ → ℂ),
      (∀ z : ℂ, HasSum (fun k : ℕ ↦ c k * z ^ k) (f z)) →
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    intro c hc
    have hrad : (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
      have hsumm : Summable (fun k : ℕ ↦ c k * (1 : ℂ) ^ k) := (hc 1).summable
      have htend : Tendsto (fun k : ℕ ↦ ‖c k‖) atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using hsumm.tendsto_cofinite_zero.norm
      obtain ⟨C, hC⟩ := htend.bddAbove_range
      refine FormalMultilinearSeries.le_radius_of_bound _ C fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      simpa using hC ⟨k, rfl⟩
    refine ⟨1, ⟨hrad, zero_lt_one, fun {y} _ ↦ ?_⟩⟩
    simpa [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm] using hc y
  have hEq : FormalMultilinearSeries.ofScalars ℂ a = FormalMultilinearSeries.ofScalars ℂ b :=
    (mkSeries a ha).eq_formalMultilinearSeries (mkSeries b hb)
  intro k
  have hk := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p k (fun _ : Fin k ↦ (1 : ℂ))) hEq
  simpa [FormalMultilinearSeries.ofScalars] using hk

/-- For a continuous linear operator $T$ on a complex Banach space $X$, if a continuous linear
functional $F$ satisfies $F(\exp(z T) x_0) = \exp(c z)$ for all $z \in \mathbb{C}$, then
$F(T^k x_0) = c^k$ for all $k \in \mathbb{N}$. -/
private theorem apply_pow_eq_of_apply_exp_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (x₀ : X) (F : X →L[ℂ] ℂ) (c : ℂ)
    (h : ∀ z : ℂ, F (NormedSpace.exp (z • T) x₀) = Complex.exp (c * z)) :
    ∀ k : ℕ, F ((T ^ k) x₀) = c ^ k := by
  let L : (X →L[ℂ] X) →L[ℂ] ℂ := F.comp (ContinuousLinearMap.apply ℂ X x₀)
  have ha : ∀ z : ℂ, HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * F ((T ^ k) x₀)) * z ^ k)
      (Complex.exp (c * z)) := by
    intro z
    have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • T)
    have hL : HasSum (fun k : ℕ ↦ L ((k.factorial : ℂ)⁻¹ • (z • T) ^ k))
        (L (NormedSpace.exp (z • T))) := L.hasSum hexp
    rw [show L (NormedSpace.exp (z • T)) = Complex.exp (c * z) from h z] at hL
    refine hL.congr_fun fun k ↦ ?_
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_pow, map_smul, smul_eq_mul]
    ring
  have hb : ∀ z : ℂ, HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * c ^ k) * z ^ k)
      (Complex.exp (c * z)) := by
    intro z
    have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * z)
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    refine hexp.congr_fun fun k ↦ ?_
    simp only [smul_eq_mul, mul_pow]
    ring
  intro k
  have hk := coeff_eq_of_forall_hasSum ha hb k
  have hfac : ((k.factorial : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  exact mul_left_cancel₀ hfac hk

/-- Evaluation of $\exp(z T) x_0$ under a continuous linear functional $E : X \to \mathbb{C}$ when
$E(T^k x_0) = \mu^k$ for all $k$. -/
private theorem apply_exp_eq_complex_exp_of_apply_pow {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (x₀ : X) (E : X →L[ℂ] ℂ) (μ : ℂ)
    (hpow : ∀ k : ℕ, E ((T ^ k) x₀) = μ ^ k) :
    E (NormedSpace.exp T x₀) = Complex.exp μ := by
  let L : (X →L[ℂ] X) →L[ℂ] ℂ := E.comp (ContinuousLinearMap.apply ℂ X x₀)
  have h1 : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * μ ^ k) (E (NormedSpace.exp T x₀)) := by
    have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T
    have hL : HasSum (fun k : ℕ ↦ L ((k.factorial : ℂ)⁻¹ • T ^ k))
        (L (NormedSpace.exp T)) := L.hasSum hexp
    refine hL.congr_fun fun k ↦ ?_
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      map_smul, smul_eq_mul, hpow k]
  have h2 : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * μ ^ k) (Complex.exp μ) := by
    have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    simpa [smul_eq_mul] using hexp
  exact h1.unique h2

/-! ### 1. Theorem 1.4: Mashreghi–Ransford (2015, Theorem 3.1) -/

/-- Mashreghi–Ransford function-space Gleason–Kahane–Żelazko theorem: let $\mathcal{X}$ be a complex
Banach space realized as a vector subspace of functions on the open unit disc $\mathbb{D}$
satisfying $(\mathcal{X}1)$–$(\mathcal{X}3)$ and let $\mathcal{W} \subseteq \mathcal{X}$ satisfy
$(\mathcal{W}1)$–$(\mathcal{W}2)$. If $F : \mathcal{X} \to \mathbb{C}$ is a continuous linear
functional with $F(1) = 1$ that never vanishes on $\mathcal{W}$, then there exists
$w \in \mathbb{D}$ such that $F(f) = f(w)$ for all $f \in \mathcal{X}$. -/
theorem mashreghi_ransford_banach_space {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (eval : X →ₗ[ℂ] (ℂ → ℂ))
    (heval_inj : ∀ f g : X, (∀ z ∈ Metric.ball (0 : ℂ) 1, eval f z = eval g z) → f = g)
    (hX1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, Continuous (fun f : X ↦ eval f w))
    (polyEmb : Polynomial ℂ →ₗ[ℂ] X)
    (hpoly : ∀ (p : Polynomial ℂ), ∀ z ∈ Metric.ball (0 : ℂ) 1, eval (polyEmb p) z = p.eval z)
    (hX2 : DenseRange polyEmb)
    (hX3 : ∀ f : X, ∃ g : X, ∀ z ∈ Metric.ball (0 : ℂ) 1, eval g z = z * eval f z)
    (W : Set X)
    (hW1 : ∀ f : X,
      (∃ c > (0 : ℝ), ∃ C : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, c ≤ ‖eval f z‖ ∧ ‖eval f z‖ ≤ C) →
      f ∈ W)
    (hW2 : ∀ lam : ℂ, ‖lam‖ = 1 → polyEmb (Polynomial.X - Polynomial.C lam) ∈ W)
    (F : X →L[ℂ] ℂ) (hF1 : F (polyEmb 1) = 1) (hFW : ∀ g ∈ W, F g ≠ 0) :
    ∃ w ∈ Metric.ball (0 : ℂ) 1, ∀ f : X, F f = eval f w := by
  classical
  -- Step 1: Construct the multiplication-by-z operator M : X →L[ℂ] X via Closed Graph Theorem.
  let Mfun : X → X := fun f ↦ Classical.choose (hX3 f)
  have hMfun : ∀ (f : X), ∀ z ∈ Metric.ball (0 : ℂ) 1, eval (Mfun f) z = z * eval f z :=
    fun f ↦ Classical.choose_spec (hX3 f)
  let Mlin : X →ₗ[ℂ] X :=
    { toFun := Mfun
      map_add' := fun f g ↦ heval_inj _ _ fun z hz ↦ by
        rw [hMfun _ z hz, map_add, map_add, Pi.add_apply, Pi.add_apply,
          hMfun _ z hz, hMfun _ z hz, mul_add]
      map_smul' := fun c f ↦ heval_inj _ _ fun z hz ↦ by
        rw [hMfun _ z hz, RingHom.id_apply, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
          hMfun _ z hz, smul_eq_mul, smul_eq_mul]
        ring }
  have hM_closed : IsClosed (Mlin.graph : Set (X × X)) := by
    have hgraph : (Mlin.graph : Set (X × X)) =
        ⋂ z ∈ Metric.ball (0 : ℂ) 1, {p : X × X | eval p.2 z = z * eval p.1 z} := by
      ext ⟨f, g⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h z hz
        rw [h]
        exact hMfun f z hz
      · intro h
        exact heval_inj g (Mlin f) fun z hz ↦ by
          rw [h z hz]
          exact (hMfun f z hz).symm
    rw [hgraph]
    refine isClosed_biInter fun z hz ↦ isClosed_eq ?_ ?_
    · exact (hX1 z hz).comp continuous_snd
    · exact continuous_const.mul ((hX1 z hz).comp continuous_fst)
  let M : X →L[ℂ] X := ⟨Mlin, Mlin.continuous_of_isClosed_graph hM_closed⟩
  have hM_eval : ∀ (f : X), ∀ z ∈ Metric.ball (0 : ℂ) 1, eval (M f) z = z * eval f z := hMfun
  have hM_pow : ∀ k : ℕ, (M ^ k) (polyEmb 1) = polyEmb (Polynomial.X ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine heval_inj _ _ fun z hz ↦ ?_
      rw [pow_succ', mul_apply_eq_comp, hM_eval _ z hz, ih,
        hpoly _ z hz, hpoly _ z hz]
      simp [pow_succ']
  -- Step 2: Evaluate exp(lam • M)(1) on 𝔻 to exp(lam * z), hence it lies in W.
  let e : ℂ → X := fun lam ↦ NormedSpace.exp (lam • M) (polyEmb 1)
  have he_eval : ∀ (lam : ℂ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
      eval (e lam) z = Complex.exp (lam * z) := by
    intro lam z hz
    let evz : X →L[ℂ] ℂ :=
      ⟨{ toFun := fun f ↦ eval f z
         map_add' := fun f g ↦ by simp
         map_smul' := fun c f ↦ by simp }, hX1 z hz⟩
    have hpow : ∀ k : ℕ, evz (((lam • M) ^ k) (polyEmb 1)) = (lam * z) ^ k := fun k ↦ by
      simp only [evz, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        smul_pow, smul_apply, map_smul, smul_eq_mul,
        hM_pow k, hpoly _ z hz, Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
    exact apply_exp_eq_complex_exp_of_apply_pow (lam • M) (polyEmb 1) evz (lam * z) hpow
  have he_mem_W : ∀ lam : ℂ, e lam ∈ W := by
    intro lam
    refine hW1 (e lam) ⟨Real.exp (-‖lam‖), Real.exp_pos _, Real.exp ‖lam‖, fun z hz ↦ ?_⟩
    rw [he_eval lam z hz, Complex.norm_exp]
    have hz1 : ‖z‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hz.le
    have habs : |(lam * z).re| ≤ ‖lam‖ := by
      calc |(lam * z).re| ≤ ‖lam * z‖ := Complex.abs_re_le_norm _
        _ = ‖lam‖ * ‖z‖ := norm_mul lam z
        _ ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
        _ = ‖lam‖ := mul_one _
    have hlo : -‖lam‖ ≤ (lam * z).re := (abs_le.mp habs).1
    have hhi : (lam * z).re ≤ ‖lam‖ := (abs_le.mp habs).2
    exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩
  -- Step 3: Apply exp_eq_of_zero_free_exponential_type to φ(lam) = F(e(lam)).
  let φ : ℂ → ℂ := fun lam ↦ F (e lam)
  have hφ_diff : Differentiable ℂ φ := by
    let L : (X →L[ℂ] X) →L[ℂ] ℂ := F.comp (ContinuousLinearMap.apply ℂ X (polyEmb 1))
    have h1 : Differentiable ℂ (fun lam : ℂ ↦ lam • M) :=
      differentiable_id.smul_const M
    have h2 : Differentiable ℂ (NormedSpace.exp : (X →L[ℂ] X) → (X →L[ℂ] X)) :=
      (NormedSpace.contDiff_exp (𝕂 := ℂ) (k := 1)).differentiable one_ne_zero
    exact L.differentiable.comp (h2.comp h1)
  have hφ0 : φ 0 = 1 := by
    simp [φ, e, NormedSpace.exp_zero, hF1]
  have hφ_ne : ∀ lam : ℂ, φ lam ≠ 0 := fun lam ↦ hFW (e lam) (he_mem_W lam)
  let C₀ : ℝ := max 1 (‖F‖ * ‖polyEmb 1‖)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφ_bound : ∀ lam : ℂ, ‖φ lam‖ ≤ C₀ * Real.exp (‖M‖ * ‖lam‖) := by
    intro lam
    have h1 : ‖φ lam‖ ≤ ‖F‖ * ‖e lam‖ := F.le_opNorm _
    have h2 : ‖e lam‖ ≤ ‖NormedSpace.exp (lam • M)‖ * ‖polyEmb 1‖ :=
      (NormedSpace.exp (lam • M)).le_opNorm _
    have h3 : ‖NormedSpace.exp (lam • M)‖ ≤ Real.exp (‖M‖ * ‖lam‖) :=
      TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le M lam
    have h4 : ‖F‖ * ‖polyEmb 1‖ ≤ C₀ := le_max_right _ _
    calc ‖φ lam‖
        ≤ ‖F‖ * (‖NormedSpace.exp (lam • M)‖ * ‖polyEmb 1‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg F))
      _ = (‖F‖ * ‖polyEmb 1‖) * ‖NormedSpace.exp (lam • M)‖ := by ring
      _ ≤ C₀ * Real.exp (‖M‖ * ‖lam‖) :=
          mul_le_mul h4 h3 (norm_nonneg _) hC₀_pos.le
  obtain ⟨w, hw_exp⟩ := exp_eq_of_zero_free_exponential_type hφ_diff hφ0 hφ_ne hC₀_pos
    (norm_nonneg M) hφ_bound
  -- Step 4: Match F(polyEmb p) = p.eval w on all polynomials.
  have hF_pow : ∀ k : ℕ, F (polyEmb (Polynomial.X ^ k)) = w ^ k := fun k ↦ by
    rw [← hM_pow k]
    exact apply_pow_eq_of_apply_exp_eq M (polyEmb 1) F w hw_exp k
  have hF_poly : ∀ p : Polynomial ℂ, F (polyEmb p) = p.eval w := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.eval_add, ihp, ihq]
    | monomial n a =>
      have hmono : Polynomial.monomial n a = a • (Polynomial.X ^ n : Polynomial ℂ) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
      rw [hmono, map_smul, map_smul, smul_eq_mul, hF_pow n,
        Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X]
  -- Step 5: Show w ∈ 𝔻 using (W1) and (W2).
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! hge
    have hzero : F (polyEmb (Polynomial.X - Polynomial.C w)) = 0 := by
      rw [hF_poly, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hFW _ (hW2 w heq.symm) hzero
    · refine hFW _ (hW1 _ ⟨‖w‖ - 1, sub_pos.mpr hgt, 1 + ‖w‖, fun z hz ↦ ?_⟩) hzero
      rw [hpoly _ z hz, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
      constructor
      · have hrev : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
        rw [norm_sub_rev] at hrev
        linarith
      · calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
          _ ≤ 1 + ‖w‖ := by linarith
  -- Step 6: Extend from dense polynomials to all of X by continuity.
  refine ⟨w, hw_ball, fun f ↦ ?_⟩
  have hEqFun : (F : X → ℂ) = fun x ↦ eval x w :=
    hX2.equalizer F.continuous (hX1 w hw_ball) (funext fun p ↦ by
      simp only [Function.comp_apply, hF_poly p, hpoly p w hw_ball])
  exact congrFun hEqFun f

/-! ### 2. Theorem 1.5: Jaikishan–Lata–Singh (2024, Theorem B) -/

/-- Elementary symmetric polynomial of the multiset `Finset.univ.val.map a` equals the sum of
products over `k`-element subsets of `Fin n`. -/
private theorem multiset_map_univ_esymm_eq_sum_powersetCard {n k : ℕ} (hk : k ≤ n)
    (a : Fin n → ℂ) :
    (Finset.univ.val.map a).esymm k =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, a i := by
  have h1 := Multiset.prod_X_add_C_coeff' (Finset.univ : Finset (Fin n)).val a (k := n - k)
    (by simp)
  have h2 := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n)) a (k := n - k)
    (by simp)
  have hsub : n - (n - k) = k := Nat.sub_sub_self hk
  simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin, hsub] at h1 h2
  change (Finset.univ.val.map fun i ↦ Polynomial.X + Polynomial.C (a i)).prod.coeff (n - k) = _
    at h1
  rw [← h1]
  exact h2

/-- Combinatorial comparison between $(\sum_{i=1}^n a_i)^k$ and $k!\, e_k(a_1, \dots, a_n)$ when
$|a_i| \le r$. -/
private theorem norm_sum_pow_sub_factorial_mul_esymm_le {n k : ℕ} (hk : k ≤ n)
    {r : ℝ} (a : Fin n → ℂ) (ha : ∀ i : Fin n, ‖a i‖ ≤ r) :
    ‖(∑ i : Fin n, a i) ^ k - (k.factorial : ℂ) * (Finset.univ.val.map a).esymm k‖ ≤
      ((n ^ k - n.descFactorial k : ℕ) : ℝ) * r ^ k := by
  classical
  have hexp : (∑ i : Fin n, a i) ^ k = ∑ f : Fin k → Fin n, ∏ j : Fin k, a (f j) := by
    rw [Fintype.sum_pow]
  let S_inj : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  let S_noninj : Finset (Fin k → Fin n) := Finset.univ.filter (fun f ↦ ¬ Function.Injective f)
  have hsplit : (∑ f : Fin k → Fin n, ∏ j : Fin k, a (f j)) =
      (∑ f ∈ S_inj, ∏ j : Fin k, a (f j)) + ∑ f ∈ S_noninj, ∏ j : Fin k, a (f j) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective _).symm
  have hmaps : ∀ f ∈ S_inj,
      Finset.image f Finset.univ ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hf.2, Finset.card_univ, Fintype.card_fin]
  have hfiber_card : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (S_inj.filter (fun f ↦ Finset.image f Finset.univ = s)).card = k.factorial := by
    intro s hs
    have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
    let eEquiv :
        (Fin k ≃ s) ≃ {f : Fin k → Fin n // f ∈ S_inj ∧ Finset.image f Finset.univ = s} :=
      { toFun := fun e ↦ ⟨fun j ↦ (e j).1, by
          refine ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun i j hij ↦ e.injective (Subtype.ext hij)⟩, ?_⟩
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩
            exact (e j).2
          · intro hx
            exact ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        invFun := fun f ↦ Equiv.ofBijective
          (fun j ↦ ⟨f.1 j,
            Eq.mp (congrArg (f.1 j ∈ ·) f.2.2) (Finset.mem_image_of_mem f.1 (Finset.mem_univ j))⟩)
          ⟨fun i j hij ↦ (Finset.mem_filter.mp f.2.1).2 (congrArg Subtype.val hij),
           fun ⟨x, hx⟩ ↦ by
            have hx' : x ∈ Finset.image f.1 Finset.univ :=
              Eq.mp (congrArg (x ∈ ·) f.2.2.symm) hx
            rw [Finset.mem_image] at hx'
            obtain ⟨j, -, rfl⟩ := hx'
            exact ⟨j, rfl⟩⟩
        left_inv := fun e ↦ by ext j; rfl
        right_inv := fun f ↦ by ext j; rfl }
    have hcard_eq : (S_inj.filter (fun f ↦ Finset.image f Finset.univ = s)).card =
        Fintype.card (Fin k ≃ s) := by
      rw [Fintype.card_congr eEquiv, Fintype.card_subtype]
      congr 1
      ext f
      simp
    rw [hcard_eq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hsc])), Fintype.card_fin]
  have hinj_sum : (∑ f ∈ S_inj, ∏ j : Fin k, a (f j)) =
      (k.factorial : ℂ) * (Finset.univ.val.map a).esymm k := by
    rw [multiset_map_univ_esymm_eq_sum_powersetCard hk,
      ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hconst : ∀ f ∈ S_inj.filter (fun f ↦ Finset.image f Finset.univ = s),
        (∏ j : Fin k, a (f j)) = ∏ i ∈ s, a i := by
      intro f hf
      rw [Finset.mem_filter] at hf
      have hf_inj := (Finset.mem_filter.mp hf.1).2
      rw [← hf.2, Finset.prod_image (fun x _ y _ hxy ↦ hf_inj hxy)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber_card s hs, nsmul_eq_mul]
  have hinj_card : S_inj.card = n.descFactorial k := by
    have hfilt : S_inj.filter (fun f ↦ Finset.image f Finset.univ ∈
        (Finset.univ : Finset (Fin n)).powersetCard k) = S_inj :=
      Finset.filter_true_of_mem hmaps
    rw [← hfilt, ← Finset.sum_card_fiberwise_eq_card_filter
      (g := fun f ↦ Finset.image f Finset.univ)
      (t := (Finset.univ : Finset (Fin n)).powersetCard k)]
    have hsum : ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (S_inj.filter (fun f ↦ Finset.image f Finset.univ = s)).card =
        ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, k.factorial :=
      Finset.sum_congr rfl fun s hs ↦ hfiber_card s hs
    rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hnoninj_card : S_noninj.card = n ^ k - n.descFactorial k := by
    have htot : S_inj.card + S_noninj.card = n ^ k := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k → Fin n))) Function.Injective
      simpa [S_inj, S_noninj, Fintype.card_fun, Fintype.card_fin] using this
    omega
  rw [hexp, hsplit, hinj_sum, add_sub_cancel_left]
  calc ‖∑ f ∈ S_noninj, ∏ j : Fin k, a (f j)‖
      ≤ ∑ f ∈ S_noninj, ‖∏ j : Fin k, a (f j)‖ := norm_sum_le _ _
    _ ≤ ∑ _f ∈ S_noninj, r ^ k := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        rw [norm_prod]
        calc ∏ j : Fin k, ‖a (f j)‖ ≤ ∏ _j : Fin k, r :=
              Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ ha (f j))
          _ = r ^ k := by simp
    _ = ((n ^ k - n.descFactorial k : ℕ) : ℝ) * r ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, hnoninj_card]

/-- Jaikishan–Lata–Singh topological-space Gleason–Kahane–Żelazko theorem: let $r \in \mathbb{R}$
and let $\mathcal{X}$ be a complex vector space equipped with a topology (not necessarily compatible
with the linear operations) and a linear evaluation map into functions on $D(0, r)$ such that point
evaluations on $D(0, r)$ are continuous and the complex polynomials embed densely into
$\mathcal{X}$. If $F : \mathcal{X} \to \mathbb{C}$ is a continuous linear functional with
$F(1) = 1$ and $F((z - \lambda)^n) \ne 0$ for all $n \ge 0$ and $|\lambda| \ge r$, then there
exists $w \in D(0, r)$ such that $F(f) = f(w)$ for all $f \in \mathcal{X}$. -/
theorem jaikishan_lata_singh_thm {r : ℝ} {X : Type*}
    [TopologicalSpace X] [AddCommGroup X] [Module ℂ X]
    (eval : X →ₗ[ℂ] (ℂ → ℂ))
    (hX1 : ∀ w ∈ Metric.ball (0 : ℂ) r, Continuous (fun f : X ↦ eval f w))
    (polyEmb : Polynomial ℂ →ₗ[ℂ] X)
    (hpoly : ∀ (p : Polynomial ℂ), ∀ z ∈ Metric.ball (0 : ℂ) r, eval (polyEmb p) z = p.eval z)
    (hX2 : DenseRange polyEmb)
    (F : X →ₗ[ℂ] ℂ) (hF_cont : Continuous F) (hF1 : F (polyEmb 1) = 1)
    (hFY : ∀ (n : ℕ) (lam : ℂ), r ≤ ‖lam‖ →
      F (polyEmb ((Polynomial.X - Polynomial.C lam) ^ n)) ≠ 0) :
    ∃ w ∈ Metric.ball (0 : ℂ) r, ∀ f : X, F f = eval f w := by
  let w : ℂ := F (polyEmb Polynomial.X)
  -- Step 1: Show w ∈ D(0, r) from the n = 1 case of hFY.
  have hw_ball : w ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! hge
    have hne := hFY 1 w hge
    have hzero : F (polyEmb ((Polynomial.X - Polynomial.C w) ^ 1)) = 0 := by
      rw [pow_one, map_sub, map_sub, Polynomial.C_eq_algebraMap,
        Algebra.algebraMap_eq_smul_one, map_smul, map_smul, smul_eq_mul, hF1, mul_one]
      exact sub_self w
    exact hne hzero
  -- Step 2: Show F(polyEmb (X^k)) = w^k for every k : ℕ via Vieta & asymptotic comparison.
  have hF_pow : ∀ k : ℕ, F (polyEmb (Polynomial.X ^ k)) = w ^ k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simpa using hF1
    have hbound_n : ∀ n : ℕ, k ≤ n →
        ‖w ^ k - ((n.descFactorial k : ℝ) / (n : ℝ) ^ k : ℂ) * F (polyEmb (Polynomial.X ^ k))‖ ≤
          (1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k) * r ^ k := by
      intro n hkn
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) hkn
      let Q : Polynomial ℂ :=
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℂ) ^ j * (n.choose j : ℂ) * F (polyEmb (Polynomial.X ^ j))) *
            Polynomial.X ^ (n - j)
      have hQ_coeff : ∀ m : ℕ, m ≤ n →
          Q.coeff (n - m) = (-1 : ℂ) ^ m * (n.choose m : ℂ) * F (polyEmb (Polynomial.X ^ m)) := by
        intro m hm
        have hsumc : Q.coeff (n - m) = ∑ j ∈ Finset.range (n + 1),
            (Polynomial.C ((-1 : ℂ) ^ j * (n.choose j : ℂ) * F (polyEmb (Polynomial.X ^ j))) *
              Polynomial.X ^ (n - j)).coeff (n - m) := by
          change Polynomial.lcoeff ℂ (n - m) Q = _
          rw [map_sum]
          rfl
        rw [hsumc, Finset.sum_eq_single m]
        · rw [Polynomial.coeff_C_mul_X_pow]
          simp
        · intro j hj hjm
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne : n - m ≠ n - j := by omega
          rw [Polynomial.coeff_C_mul_X_pow]
          simp [hne]
        · intro hm'
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm'
      have hQ_coeff_gt : ∀ d : ℕ, n < d → Q.coeff d = 0 := by
        intro d hd
        have hsumc : Q.coeff d = ∑ j ∈ Finset.range (n + 1),
            (Polynomial.C ((-1 : ℂ) ^ j * (n.choose j : ℂ) * F (polyEmb (Polynomial.X ^ j))) *
              Polynomial.X ^ (n - j)).coeff d := by
          change Polynomial.lcoeff ℂ d Q = _
          rw [map_sum]
          rfl
        rw [hsumc]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : d ≠ n - j := by omega
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [hne]
      have hQ_coeff_n : Q.coeff n = 1 := by
        have h0 := hQ_coeff 0 (Nat.zero_le n)
        simpa [hF1] using h0
      have hQ_deg : Q.natDegree = n := by
        apply le_antisymm
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ hQ_coeff_gt d hd
        · exact Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff_n]; exact one_ne_zero)
      have hQ_monic : Q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_coeff_n]
      have hQ_eval : ∀ lam : ℂ,
          Q.eval lam = (-1 : ℂ) ^ n * F (polyEmb ((Polynomial.X - Polynomial.C lam) ^ n)) := by
        intro lam
        have hbinom : (Polynomial.C lam - Polynomial.X) ^ n =
            ∑ j ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ j * (n.choose j : ℂ) * lam ^ (n - j)) •
                (Polynomial.X ^ j : Polynomial ℂ) := by
          rw [sub_eq_add_neg, add_pow]
          have hswap := Finset.sum_range_reflect
            (fun j ↦ Polynomial.C lam ^ j * (-Polynomial.X) ^ (n - j) * (n.choose j : Polynomial ℂ))
            (n + 1)
          rw [← hswap]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : n + 1 - 1 - j = n - j := by omega
          rw [hsub, Nat.choose_symm hjn, Nat.sub_sub_self hjn, neg_eq_neg_one_mul, mul_pow,
            Polynomial.smul_eq_C_mul]
          simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
          ring
        have hneg : (Polynomial.C lam - Polynomial.X) ^ n =
            (-1 : ℂ) ^ n • ((Polynomial.X - Polynomial.C lam) ^ n) := by
          rw [show Polynomial.C lam - Polynomial.X = -(Polynomial.X - Polynomial.C lam) by ring,
            neg_eq_neg_one_mul, mul_pow, Polynomial.smul_eq_C_mul, map_pow, map_neg, map_one]
        have h1 : F (polyEmb ((Polynomial.C lam - Polynomial.X) ^ n)) = Q.eval lam := by
          rw [hbinom, map_sum, map_sum]
          have hQe : Q.eval lam = ∑ j ∈ Finset.range (n + 1),
              Polynomial.eval lam
                (Polynomial.C ((-1 : ℂ) ^ j * (n.choose j : ℂ) *
                  F (polyEmb (Polynomial.X ^ j))) * Polynomial.X ^ (n - j)) := by
            change Polynomial.evalRingHom lam Q = _
            rw [map_sum]
            rfl
          rw [hQe]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, map_smul, smul_eq_mul]
          ring
        rw [← h1, hneg, map_smul, map_smul, smul_eq_mul]
      have hQ_splits : Q.Splits := IsAlgClosed.splits Q
      have hQ_roots_card : Q.roots.card = n := by
        rw [← hQ_deg]
        exact Polynomial.splits_iff_card_roots.mp hQ_splits
      have hQ_root_lt : ∀ α ∈ Q.roots, ‖α‖ < r := by
        intro α hα
        have hroot : Q.eval α = 0 := (Polynomial.mem_roots hQ_monic.ne_zero).mp hα
        rw [hQ_eval α] at hroot
        have hzero : F (polyEmb ((Polynomial.X - Polynomial.C α) ^ n)) = 0 :=
          (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
        by_contra! hge
        exact hFY n α hge hzero
      have hvieta : ∀ m : ℕ, m ≤ n →
          Q.roots.esymm m = (n.choose m : ℂ) * F (polyEmb (Polynomial.X ^ m)) := by
        intro m hm
        have hvc := Polynomial.coeff_eq_esymm_roots_of_splits hQ_splits (k := n - m)
          (by rw [hQ_deg]; exact Nat.sub_le n m)
        rw [hQ_deg, hQ_monic.leadingCoeff, one_mul, Nat.sub_sub_self hm, hQ_coeff m hm] at hvc
        have hsign : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
        exact mul_left_cancel₀ hsign (by linear_combination -hvc)
      -- Enumerate Q.roots as a : Fin n → ℂ.
      let L : List ℂ := Q.roots.toList
      have hL_len : L.length = n := by
        simp [L, hQ_roots_card]
      let a : Fin n → ℂ := fun i ↦ L.get (i.cast hL_len.symm)
      have ha_map : Finset.univ.val.map a = Q.roots := by
        have hofFn : List.ofFn a = L := by
          refine List.ext_get (by simp [hL_len]) fun i hi1 hi2 ↦ ?_
          simp [a]
        calc Finset.univ.val.map a
            = (List.finRange n : Multiset (Fin n)).map a := rfl
          _ = ((List.finRange n).map a : Multiset ℂ) := rfl
          _ = (List.ofFn a : Multiset ℂ) := by rw [List.ofFn_eq_map]
          _ = (L : Multiset ℂ) := by rw [hofFn]
          _ = Q.roots := Multiset.coe_toList Q.roots
      have ha_norm : ∀ i : Fin n, ‖a i‖ ≤ r := fun i ↦ by
        have hmem : a i ∈ Q.roots := by
          rw [← ha_map]
          exact Multiset.mem_map_of_mem a (Finset.mem_univ i)
        exact (hQ_root_lt (a i) hmem).le
      have hsum_a : ∑ i : Fin n, a i = (n : ℂ) * w := by
        have h1 := hvieta 1 hn_pos
        rw [Nat.choose_one_right, pow_one] at h1
        have he1 : Q.roots.esymm 1 = ∑ i : Fin n, a i := by
          rw [← ha_map, multiset_map_univ_esymm_eq_sum_powersetCard hn_pos]
          rw [Finset.powersetCard_one, Finset.sum_map]
          simp
        rw [← he1, h1]
      have hcomb := norm_sum_pow_sub_factorial_mul_esymm_le hkn a ha_norm
      rw [hsum_a, ha_map, hvieta k hkn, mul_pow, ← mul_assoc, ← Nat.cast_mul,
        ← Nat.descFactorial_eq_factorial_mul_choose] at hcomb
      have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
      have hle_desc : n.descFactorial k ≤ n ^ k := by
        calc n.descFactorial k
            = (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).card := by
              have hcard : Fintype.card (Fin k ↪ Fin n) = n.descFactorial k := by
                simp [Fintype.card_embedding_eq]
              have hbij : (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).card =
                  Fintype.card (Fin k ↪ Fin n) := by
                let eEmb : (Fin k ↪ Fin n) ≃ {f : Fin k → Fin n // Function.Injective f} :=
                  { toFun := fun f ↦ ⟨f, f.injective⟩
                    invFun := fun f ↦ ⟨f.1, f.2⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
                rw [Fintype.card_congr eEmb, Fintype.card_subtype]
              omega
          _ ≤ (Finset.univ : Finset (Fin k → Fin n)).card := Finset.card_filter_le _ _
          _ = n ^ k := by simp
      have hdiv_lhs :
          ‖w ^ k - ((n.descFactorial k : ℝ) / (n : ℝ) ^ k : ℂ) * F (polyEmb (Polynomial.X ^ k))‖ =
          ‖(n : ℂ) ^ k * w ^ k - (n.descFactorial k : ℂ) * F (polyEmb (Polynomial.X ^ k))‖ /
            (n : ℝ) ^ k := by
        have hnk_ne : (n : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hn_pos.ne')
        have hfactor :
            (n : ℂ) ^ k * w ^ k - (n.descFactorial k : ℂ) * F (polyEmb (Polynomial.X ^ k)) =
            (n : ℂ) ^ k *
              (w ^ k - ((n.descFactorial k : ℝ) / (n : ℝ) ^ k : ℂ) *
                F (polyEmb (Polynomial.X ^ k))) := by
          push_cast
          field_simp [hnk_ne]
        rw [hfactor, norm_mul, norm_pow, Complex.norm_natCast, mul_div_cancel_left₀ _ hnk_pos.ne']
      rw [hdiv_lhs]
      calc ‖(n : ℂ) ^ k * w ^ k - (n.descFactorial k : ℂ) * F (polyEmb (Polynomial.X ^ k))‖ /
            (n : ℝ) ^ k
          ≤ (((n ^ k - n.descFactorial k : ℕ) : ℝ) * r ^ k) / (n : ℝ) ^ k :=
            div_le_div_of_nonneg_right hcomb hnk_pos.le
        _ = (1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k) * r ^ k := by
            rw [Nat.cast_sub hle_desc, Nat.cast_pow]
            field_simp [hnk_pos.ne']
    -- Step 3: Let n → ∞; (n.descFactorial k) / n^k → 1 so ‖w^k - F(X^k)‖ ≤ 0.
    have htend_ratio : Tendsto (fun n : ℕ ↦ (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
      have hev : ∀ᶠ n : ℕ in atTop,
          (n.descFactorial k : ℝ) / (n : ℝ) ^ k =
            ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
        have hkn : k ≤ n := le_of_max_le_left hn
        have hn1 : 1 ≤ n := le_of_max_le_right hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        have hpow : (n : ℝ) ^ k = ∏ _j ∈ Finset.range k, (n : ℝ) := by simp
        rw [hpow, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := le_trans (Finset.mem_range.mp hj).le hkn
        rw [Nat.cast_sub hjn]
        field_simp [hn_ne]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hprod : ∀ s : Finset ℕ,
          Tendsto (fun n : ℕ ↦ ∏ j ∈ s, (1 - (j : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          have hdiv : Tendsto (fun n : ℕ ↦ (j : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have hj1 : Tendsto (fun n : ℕ ↦ 1 - (j : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
          have hmul := hj1.mul ih
          simpa [Finset.prod_insert hj] using hmul
      exact hprod (Finset.range k)
    have htend_lhs : Tendsto
        (fun n : ℕ ↦
          ‖w ^ k - ((n.descFactorial k : ℝ) / (n : ℝ) ^ k : ℂ) * F (polyEmb (Polynomial.X ^ k))‖)
        atTop (𝓝 ‖w ^ k - F (polyEmb (Polynomial.X ^ k))‖) := by
      have hc : Tendsto
          (fun n : ℕ ↦ ((n.descFactorial k : ℝ) / (n : ℝ) ^ k : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_natCast, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp htend_ratio
      simpa using (tendsto_const_nhds.sub (hc.mul tendsto_const_nhds)).norm
    have htend_rhs : Tendsto (fun n : ℕ ↦ (1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k) * r ^ k)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_ratio).mul_const (r ^ k)
    have hnorm_le : ‖w ^ k - F (polyEmb (Polynomial.X ^ k))‖ ≤ 0 :=
      le_of_tendsto_of_tendsto htend_lhs htend_rhs
        (Filter.eventually_atTop.mpr ⟨k, hbound_n⟩)
    have hzero : w ^ k - F (polyEmb (Polynomial.X ^ k)) = 0 :=
      norm_le_zero_iff.mp hnorm_le
    exact (sub_eq_zero.mp hzero).symm
  -- Step 4: Match F(polyEmb p) = p.eval w on all polynomials and extend by density.
  have hF_poly : ∀ p : Polynomial ℂ, F (polyEmb p) = p.eval w := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.eval_add, ihp, ihq]
    | monomial m a =>
      have hmono : Polynomial.monomial m a = a • (Polynomial.X ^ m : Polynomial ℂ) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
      rw [hmono, map_smul, map_smul, smul_eq_mul, hF_pow m,
        Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X]
  refine ⟨w, hw_ball, fun f ↦ ?_⟩
  have hEqFun : (F : X → ℂ) = fun x ↦ eval x w :=
    hX2.equalizer hF_cont (hX1 w hw_ball) (funext fun p ↦ by
      simp only [Function.comp_apply, hF_poly p, hpoly p w hw_ball])
  exact congrFun hEqFun f

/-! ### 3. Theorem 1.6: Sampat (2021, Theorem 1.4) -/

/-- For every multi-index $\beta \in \mathbb{N}^n$ with total degree $k = \sum_i \beta_i$, there
exists a tuple $f : \mathrm{Fin}\, k \to \mathrm{Fin}\, n$ whose coordinate-frequency vector is
$\beta$. -/
private theorem exists_tuple_sum_single_eq {n : ℕ} (β : Fin n →₀ ℕ) :
    ∃ f : Fin (∑ i : Fin n, β i) → Fin n,
      (∑ j : Fin (∑ i : Fin n, β i), Finsupp.single (f j) 1) = β := by
  let L : List (Fin n) := (List.finRange n).flatMap fun i ↦ List.replicate (β i) i
  have hL_len : L.length = ∑ i : Fin n, β i := by
    simp only [L, List.length_flatMap, List.length_replicate]
    change ((List.finRange n).map fun i ↦ β i).sum = _
    change ((List.finRange n).map fun i ↦ β i).sum =
      (Multiset.map (fun i ↦ β i) (List.finRange n : Multiset (Fin n))).sum
    simp
  refine ⟨fun j ↦ L.get (j.cast hL_len.symm), ?_⟩
  ext i
  have hsum_apply : ∀ s : Finset (Fin (∑ m : Fin n, β m)),
      (∑ j ∈ s, Finsupp.single (L.get (j.cast hL_len.symm)) (1 : ℕ)) i =
        ∑ j ∈ s, (Finsupp.single (L.get (j.cast hL_len.symm)) (1 : ℕ)) i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hsum_apply]
  have hcount : (∑ j : Fin (∑ m : Fin n, β m), (Finsupp.single (L.get (j.cast hL_len.symm)) 1) i) =
      L.count i := by
    have h1 : (∑ j : Fin (∑ m : Fin n, β m), (Finsupp.single (L.get (j.cast hL_len.symm)) 1) i) =
        ∑ j : Fin L.length, if L.get j = i then 1 else 0 := by
      refine Fintype.sum_equiv (Fin.castOrderIso hL_len.symm).toEquiv _ _ fun j ↦ ?_
      simp [Finsupp.single_apply, eq_comm]
    rw [h1]
    have hcount_list : ∀ (M : List (Fin n)),
        (∑ j : Fin M.length, if M.get j = i then 1 else 0) = M.count i := by
      intro M
      induction M with
      | nil => simp
      | cons a t ih =>
        have hlen : (a :: t).length = t.length + 1 := rfl
        have hcast : (∑ j : Fin (a :: t).length, if (a :: t).get j = i then 1 else 0) =
            ∑ j : Fin (t.length + 1), if (a :: t).get (j.cast hlen.symm) = i then 1 else 0 :=
          Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun j ↦ by simp
        rw [hcast, Fin.sum_univ_succ]
        have htail : (∑ j : Fin t.length,
            if (a :: t).get (j.succ.cast hlen.symm) = i then 1 else 0) =
            ∑ j : Fin t.length, if t.get j = i then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rfl
        rw [htail, ih, List.count_cons]
        by_cases h : a = i <;> simp [h, add_comm]
    exact hcount_list L
  rw [hcount]
  simp only [L, List.count_flatMap, Function.comp_def, List.count_replicate, beq_iff_eq]
  rw [← Fin.sum_univ_def, Finset.sum_ite_eq' Finset.univ i]
  simp

/-- If two $\mathbb{C}$-linear functionals on $\mathbb{C}[z_1, \dots, z_n]$ agree on all powers
$(\sum_i v_i z_i)^k$ ($v \in \mathbb{C}^n$, $k \in \mathbb{N}$), then they are equal. -/
private theorem linearMap_eq_of_eq_on_linear_pow {n : ℕ}
    (Φ Ψ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ)
    (h : ∀ (v : Fin n → ℂ) (k : ℕ),
      Φ ((∑ i : Fin n, v i • MvPolynomial.X i) ^ k) =
      Ψ ((∑ i : Fin n, v i • MvPolynomial.X i) ^ k)) :
    Φ = Ψ := by
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial β c =>
    have hsmul : MvPolynomial.monomial β c = c • MvPolynomial.monomial β (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul]
    congr 1
    let k : ℕ := ∑ i : Fin n, β i
    let P : MvPolynomial (Fin n) ℂ :=
      ∑ f : Fin k → Fin n,
        MvPolynomial.C
          (Φ (∏ j : Fin k, MvPolynomial.X (f j)) - Ψ (∏ j : Fin k, MvPolynomial.X (f j))) *
          ∏ j : Fin k, MvPolynomial.X (f j)
    have hP_eval : ∀ v : Fin n → ℂ, MvPolynomial.eval v P = 0 := by
      intro v
      have hexp : (∑ i : Fin n, v i • MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ k =
          ∑ f : Fin k → Fin n,
            (∏ j : Fin k, v (f j)) • ∏ j : Fin k, MvPolynomial.X (f j) := by
        rw [Fintype.sum_pow]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.prod_smul]
      have hvk := h v k
      rw [hexp, map_sum, map_sum] at hvk
      simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
        sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      simp only [map_smul, smul_eq_mul] at hvk
      convert hvk using 2 <;> exact mul_comm _ _
    have hP_zero : P = 0 := MvPolynomial.funext fun v ↦ by rw [hP_eval v, map_zero]
    have hprod_mono_s : ∀ (f : Fin k → Fin n) (s : Finset (Fin k)),
        (∏ j ∈ s, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℂ)) =
          MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (f j) 1) 1 := by
      intro f s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.monomial_zero', map_one]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        change MvPolynomial.monomial (Finsupp.single (f a) 1) 1 * _ = _
        rw [MvPolynomial.monomial_mul_monomial, one_mul]
    have hprod_mono : ∀ f : Fin k → Fin n,
        (∏ j : Fin k, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℂ)) =
          MvPolynomial.monomial (∑ j : Fin k, Finsupp.single (f j) 1) 1 := fun f ↦
      hprod_mono_s f Finset.univ
    have hcoeff : P.coeff β = 0 := by rw [hP_zero]; simp
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hcoeff
    let S : Finset (Fin k → Fin n) :=
      Finset.univ.filter fun f ↦ (∑ j : Fin k, Finsupp.single (f j) 1) = β
    have hsum_S :
        (∑ f : Fin k → Fin n,
          (Φ (∏ j : Fin k, MvPolynomial.X (f j)) - Ψ (∏ j : Fin k, MvPolynomial.X (f j))) *
            (∏ j : Fin k, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℂ)).coeff β) =
        (S.card : ℂ) * (Φ (MvPolynomial.monomial β 1) - Ψ (MvPolynomial.monomial β 1)) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have hconst : ∀ f ∈ S,
            (Φ (∏ j : Fin k, MvPolynomial.X (f j)) - Ψ (∏ j : Fin k, MvPolynomial.X (f j))) *
              (∏ j : Fin k, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℂ)).coeff β =
            Φ (MvPolynomial.monomial β 1) - Ψ (MvPolynomial.monomial β 1) := by
          intro f hf
          have hfeq : (∑ j : Fin k, Finsupp.single (f j) 1) = β := (Finset.mem_filter.mp hf).2
          rw [hprod_mono f, hfeq, MvPolynomial.coeff_monomial]
          simp
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      · intro f _ hfS
        have hfne : (∑ j : Fin k, Finsupp.single (f j) 1) ≠ β := by
          simpa [S] using hfS
        rw [hprod_mono f, MvPolynomial.coeff_monomial]
        simp [hfne]
    rw [hsum_S] at hcoeff
    obtain ⟨f₀, hf₀⟩ := exists_tuple_sum_single_eq β
    have hS_pos : 0 < S.card :=
      Finset.card_pos.mpr ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
    have hS_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left hS_ne)

/-- Sampat several-variables Gleason–Kahane–Żelazko theorem: let $U \subseteq \mathbb{C}^n$ and
let $\mathcal{X}$ be a complex Banach space realized as a vector subspace of functions on $U$
satisfying $(\mathrm{JS}1)$–$(\mathrm{JS}3)$. If $\Lambda : \mathcal{X} \to \mathbb{C}$ is a
continuous linear functional such that $\Lambda(e^{v \cdot z}) \ne 0$ for every
$v \in \mathbb{C}^n$, then there exist $\alpha \in \mathbb{C} \setminus \{0\}$ and $w \in U$ such
that $\Lambda(f) = \alpha f(w)$ for all $f \in \mathcal{X}$. -/
theorem sampat_several_variables_gkz {n : ℕ} {U : Set (Fin n → ℂ)} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (eval : X →ₗ[ℂ] ((Fin n → ℂ) → ℂ))
    (heval_inj : ∀ f g : X, (∀ z ∈ U, eval f z = eval g z) → f = g)
    (polyEmb : MvPolynomial (Fin n) ℂ →ₗ[ℂ] X)
    (hpoly : ∀ (p : MvPolynomial (Fin n) ℂ), ∀ z ∈ U, eval (polyEmb p) z = MvPolynomial.eval z p)
    (hJS1 : DenseRange polyEmb)
    (hJS2_cont : ∀ z ∈ U, Continuous (fun f : X ↦ eval f z))
    (hJS2_max : ∀ z : Fin n → ℂ,
      (∃ L : X →L[ℂ] ℂ, ∀ p : MvPolynomial (Fin n) ℂ, L (polyEmb p) = MvPolynomial.eval z p) →
      z ∈ U)
    (S : Fin n → (X →L[ℂ] X))
    (hJS3 : ∀ (i : Fin n) (f : X), ∀ z ∈ U, eval (S i f) z = z i * eval f z)
    (Λ : X →L[ℂ] ℂ)
    (hΛ : ∀ (v : Fin n → ℂ) (g : X),
      (∀ z ∈ U, eval g z = Complex.exp (∑ i : Fin n, v i * z i)) → Λ g ≠ 0) :
    ∃ (α : ℂ) (w : Fin n → ℂ), α ≠ 0 ∧ w ∈ U ∧ ∀ f : X, Λ f = α * eval f w := by
  -- Step 1: Normalize Λ by α = Λ(1) ≠ 0.
  let α : ℂ := Λ (polyEmb 1)
  have hα_ne : α ≠ 0 :=
    hΛ 0 (polyEmb 1) fun z hz ↦ by simp [hpoly 1 z hz]
  let Λ' : X →L[ℂ] ℂ := α⁻¹ • Λ
  have hΛ'1 : Λ' (polyEmb 1) = 1 := by
    simp only [Λ', smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hα_ne
  -- Step 2: Action of shift operators S i on polynomials and exp(∑ v_i S_i)(1).
  have hS_poly : ∀ (i : Fin n) (p : MvPolynomial (Fin n) ℂ),
      S i (polyEmb p) = polyEmb (MvPolynomial.X i * p) := fun i p ↦
    heval_inj _ _ fun z hz ↦ by
      rw [hJS3 i _ z hz, hpoly p z hz, hpoly _ z hz, map_mul, MvPolynomial.eval_X]
  let Tv : (Fin n → ℂ) → (X →L[ℂ] X) := fun v ↦ ∑ i : Fin n, v i • S i
  have hTv_pow : ∀ (v : Fin n → ℂ) (k : ℕ),
      (Tv v ^ k) (polyEmb 1) = polyEmb ((∑ i : Fin n, v i • MvPolynomial.X i) ^ k) := by
    intro v k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      simp only [Tv, FunLike.coe_sum, Finset.sum_apply, smul_apply, hS_poly, ← map_smul, ← map_sum]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc]
  have hexp_eval : ∀ (v : Fin n → ℂ), ∀ z ∈ U,
      eval (NormedSpace.exp (Tv v) (polyEmb 1)) z = Complex.exp (∑ i : Fin n, v i * z i) := by
    intro v z hz
    let evz : X →L[ℂ] ℂ :=
      ⟨{ toFun := fun f ↦ eval f z
         map_add' := fun f g ↦ by simp
         map_smul' := fun c f ↦ by simp }, hJS2_cont z hz⟩
    have hpow : ∀ k : ℕ, evz ((Tv v ^ k) (polyEmb 1)) = (∑ i : Fin n, v i * z i) ^ k := fun k ↦ by
      simp only [evz, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        hTv_pow v k, hpoly _ z hz, map_pow, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact apply_exp_eq_complex_exp_of_apply_pow (Tv v) (polyEmb 1) evz (∑ i : Fin n, v i * z i) hpow
  -- Step 3: For each v ∈ ℂ^n, apply exponential-type theorem to lam ↦ Λ'(exp(lam • Tv v)(1)).
  let w : Fin n → ℂ := fun i ↦ Λ' (polyEmb (MvPolynomial.X i))
  have hΛ'_linpow : ∀ (v : Fin n → ℂ) (k : ℕ),
      Λ' (polyEmb ((∑ i : Fin n, v i • MvPolynomial.X i) ^ k)) =
        (∑ i : Fin n, v i * w i) ^ k := by
    intro v
    let φ : ℂ → ℂ := fun lam ↦ Λ' (NormedSpace.exp (lam • Tv v) (polyEmb 1))
    have hφ_diff : Differentiable ℂ φ := by
      let L : (X →L[ℂ] X) →L[ℂ] ℂ := Λ'.comp (ContinuousLinearMap.apply ℂ X (polyEmb 1))
      have h1 : Differentiable ℂ (fun lam : ℂ ↦ lam • Tv v) :=
        differentiable_id.smul_const (Tv v)
      have h2 : Differentiable ℂ (NormedSpace.exp : (X →L[ℂ] X) → (X →L[ℂ] X)) :=
        (NormedSpace.contDiff_exp (𝕂 := ℂ) (k := 1)).differentiable one_ne_zero
      exact L.differentiable.comp (h2.comp h1)
    have hφ0 : φ 0 = 1 := by simp [φ, NormedSpace.exp_zero, hΛ'1]
    have hφ_ne : ∀ lam : ℂ, φ lam ≠ 0 := by
      intro lam
      have hsmul : lam • Tv v = Tv (fun i ↦ lam * v i) := by
        simp only [Tv, Finset.smul_sum, smul_smul]
      have hneΛ : Λ (NormedSpace.exp (lam • Tv v) (polyEmb 1)) ≠ 0 := by
        rw [hsmul]
        exact hΛ (fun i ↦ lam * v i) _ (hexp_eval (fun i ↦ lam * v i))
      simp only [φ, Λ', smul_apply, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hα_ne) hneΛ
    let C₀ : ℝ := max 1 (‖Λ'‖ * ‖polyEmb 1‖)
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hφ_bound : ∀ lam : ℂ, ‖φ lam‖ ≤ C₀ * Real.exp (‖Tv v‖ * ‖lam‖) := by
      intro lam
      have h1 : ‖φ lam‖ ≤ ‖Λ'‖ * ‖NormedSpace.exp (lam • Tv v) (polyEmb 1)‖ := Λ'.le_opNorm _
      have h2 : ‖NormedSpace.exp (lam • Tv v) (polyEmb 1)‖ ≤
          ‖NormedSpace.exp (lam • Tv v)‖ * ‖polyEmb 1‖ :=
        (NormedSpace.exp (lam • Tv v)).le_opNorm _
      have h3 : ‖NormedSpace.exp (lam • Tv v)‖ ≤ Real.exp (‖Tv v‖ * ‖lam‖) :=
        TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le (Tv v) lam
      have h4 : ‖Λ'‖ * ‖polyEmb 1‖ ≤ C₀ := le_max_right _ _
      calc ‖φ lam‖
          ≤ ‖Λ'‖ * (‖NormedSpace.exp (lam • Tv v)‖ * ‖polyEmb 1‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg Λ'))
        _ = (‖Λ'‖ * ‖polyEmb 1‖) * ‖NormedSpace.exp (lam • Tv v)‖ := by ring
        _ ≤ C₀ * Real.exp (‖Tv v‖ * ‖lam‖) :=
            mul_le_mul h4 h3 (norm_nonneg _) hC₀_pos.le
    obtain ⟨c, hc⟩ := exp_eq_of_zero_free_exponential_type hφ_diff hφ0 hφ_ne hC₀_pos
      (norm_nonneg (Tv v)) hφ_bound
    have hpow := apply_pow_eq_of_apply_exp_eq (Tv v) (polyEmb 1) Λ' c hc
    have hc_eq : c = ∑ i : Fin n, v i * w i := by
      have h1 := hpow 1
      rw [hTv_pow v 1, pow_one, pow_one, map_sum, map_sum] at h1
      simpa [w, map_smul, smul_eq_mul] using h1.symm
    intro k
    rw [← hTv_pow v k, hpow k, hc_eq]
  -- Step 4: Deduce Λ'(polyEmb p) = MvPolynomial.eval w p on all polynomials.
  have hΛ'_poly : ∀ p : MvPolynomial (Fin n) ℂ, Λ' (polyEmb p) = MvPolynomial.eval w p := by
    let Φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ := Λ'.toLinearMap.comp polyEmb
    let Ψ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ := (MvPolynomial.aeval w).toLinearMap
    have hEq : Φ = Ψ := linearMap_eq_of_eq_on_linear_pow Φ Ψ fun v k ↦ by
      simp only [Φ, Ψ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        AlgHom.toLinearMap_apply, hΛ'_linpow v k, map_pow, map_sum, map_smul,
        smul_eq_mul, MvPolynomial.aeval_X]
    intro p
    have hp := LinearMap.congr_fun hEq p
    have haeval : MvPolynomial.aeval w p = MvPolynomial.eval w p := by simp
    simpa only [Φ, Ψ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      AlgHom.toLinearMap_apply, haeval] using hp
  -- Step 5: Conclude w ∈ U from (JS2) and Λ(f) = α * eval f w from (JS1) + continuity.
  have hwU : w ∈ U := hJS2_max w ⟨Λ', hΛ'_poly⟩
  have hΛ'_eq : ∀ f : X, Λ' f = eval f w := by
    have hEqFun : (Λ' : X → ℂ) = fun x ↦ eval x w :=
      hJS1.equalizer Λ'.continuous (hJS2_cont w hwU) (funext fun p ↦ by
        simp only [Function.comp_apply, hΛ'_poly p, hpoly p w hwU])
    exact congrFun hEqFun
  refine ⟨α, w, hα_ne, hwU, fun f ↦ ?_⟩
  have hf := hΛ'_eq f
  simp only [Λ', smul_apply, smul_eq_mul] at hf
  calc Λ f = α * (α⁻¹ * Λ f) := (mul_inv_cancel_left₀ hα_ne _).symm
    _ = α * eval f w := by rw [hf]

end Papers.arxiv_2410_04131
