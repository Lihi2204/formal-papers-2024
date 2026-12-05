module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.GeneralRiccatiSolutions
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Spectral Operators and Semigroups for the Coupled Parabolic–Elliptic PDAE (Section 5)

This module constructs the spectral operator building blocks on `SeqL2 = ℓ²(ℕ; ℝ)` and
`ProdSeqL2 = ℓ²(ℕ; ℝ) ⊕₂ ℓ²(ℕ; ℝ)` for the coupled parabolic–elliptic PDAE of Section 5
(`\label{section5}`, equations (5.1)–(5.4)) of Ala' Alalabi and Kirsten Morris,
*Finite-time Linear-Quadratic optimal control of partial differential-algebraic equations*
(`arXiv:2404.03766v1`):

* `SeqL2`, `ProdSeqL2`, `diagL2`, `block2`: bounded diagonal multipliers and `2 × 2` block
  operators on `ProdSeqL2`.
* `neumannLaplacian`, `resolventOp`: closed densely defined Neumann Laplacian
  `A_d : SeqL2 →ₗ.[ℝ] SeqL2` with eigenvalues `-(n π)²` and bounded resolvent
  `K = (γ I - A_d)⁻¹ : SeqL2 →L[ℝ] SeqL2`.
* `coupledBaseSemigroup`, `coupledPX1`, `coupledPZ1`, `coupledX1Equiv`,
  `coupledConjugatedSemigroup`: oblique Weierstrass projections and the generated `C₀`-semigroup
  on `range P^{X₁}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

namespace ParabolicEllipticExample

/-- Real sequence Hilbert space `ℓ²(ℕ; ℝ)` representing Neumann cosine Fourier coefficients. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Hilbert direct sum `ℓ²(ℕ; ℝ) ⊕₂ ℓ²(ℕ; ℝ)` representing `Z × Z`. -/
abbrev ProdSeqL2 : Type := WithLp 2 (SeqL2 × SeqL2)

/-! ### 1. Diagonal Bounded Multipliers and Block `2 × 2` Operators on `ProdSeqL2` -/

theorem memℓp_mul_of_bounded (d : ℕ → ℝ) (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |d n| ≤ C)
    (w : SeqL2) : Memℓp (fun n ↦ d n * w n) 2 := by
  rcases hd with ⟨C, hC0, hC⟩
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (((lp.memℓp w).summable (by norm_num)).mul_left (C ^ 2)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  simp only [ENNReal.toReal_ofNat]
  norm_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hC0]; exact hC n)

/-- Bounded diagonal multiplier `(diagL2 d hd w)_n = d_n w_n` on `SeqL2` for bounded `d : ℕ → ℝ`. -/
def diagL2 (d : ℕ → ℝ) (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |d n| ≤ C) :
    SeqL2 →L[ℝ] SeqL2 :=
  let C := Classical.choose hd
  have hC0 : 0 ≤ C := (Classical.choose_spec hd).1
  have hC : ∀ n : ℕ, |d n| ≤ C := (Classical.choose_spec hd).2
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun n ↦ d n * w n, memℓp_mul_of_bounded d hd w⟩
      map_add' := fun u v ↦ by
        ext n
        change d n * (u + v) n = d n * u n + d n * v n
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        ext n
        change d n * (c • u) n = c * (d n * u n)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    C
    (fun w ↦ by
      let fw : SeqL2 := ⟨fun n ↦ d n * w n, memℓp_mul_of_bounded d hd w⟩
      have hsq : ‖fw‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖C • w‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [lp.norm_rpow_eq_tsum (by simp), lp.norm_rpow_eq_tsum (by simp)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hsfw := (lp.memℓp fw).summable (by norm_num)
        have hscw := (lp.memℓp (C • w)).summable (by norm_num)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsfw hscw
        refine hsfw.tsum_le_tsum (fun n ↦ ?_) hscw
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_nonneg hC0, mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
          rw [abs_abs, abs_of_nonneg hC0]; exact hC n)) (sq_nonneg _)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
      have hle : ‖fw‖ ≤ ‖C • w‖ := by
        nlinarith [norm_nonneg fw, norm_nonneg (C • w)]
      calc ‖fw‖ ≤ ‖C • w‖ := hle
        _ = C * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hC0])

@[simp]
theorem diagL2_apply (d : ℕ → ℝ) (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |d n| ≤ C)
    (w : SeqL2) (n : ℕ) :
    diagL2 d hd w n = d n * w n := by
  simp [diagL2]

theorem diagL2_comp (d₁ d₂ : ℕ → ℝ)
    (hd₁ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |d₁ n| ≤ C)
    (hd₂ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |d₂ n| ≤ C)
    (hd₁₂ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |d₁ n * d₂ n| ≤ C) :
    (diagL2 d₁ hd₁).comp (diagL2 d₂ hd₂) = diagL2 (fun n ↦ d₁ n * d₂ n) hd₁₂ := by
  ext w n
  simp [mul_assoc]

theorem isSelfAdjoint_diagL2 (d : ℕ → ℝ) (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |d n| ≤ C) :
    IsSelfAdjoint (diagL2 d hd) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change (∑' n : ℕ, ⟪diagL2 d hd u n, v n⟫) = ∑' n : ℕ, ⟪u n, diagL2 d hd v n⟫
  congr 1 with n
  simp only [RCLike.inner_apply, conj_trivial, diagL2_apply]
  ring

/-- Construct an element of `ProdSeqL2 = WithLp 2 (SeqL2 × SeqL2)` from two `SeqL2` components. -/
def mkProdSeqL2 (w v : SeqL2) : ProdSeqL2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm (w, v)

@[simp]
theorem fst_mkProdSeqL2 (w v : SeqL2) : WithLp.fst (mkProdSeqL2 w v) = w := rfl

@[simp]
theorem snd_mkProdSeqL2 (w v : SeqL2) : WithLp.snd (mkProdSeqL2 w v) = v := rfl

@[simp]
theorem fst_smul_prodSeqL2 (c : ℝ) (x : ProdSeqL2) :
    WithLp.fst (c • x) = c • WithLp.fst x := rfl

@[simp]
theorem snd_smul_prodSeqL2 (c : ℝ) (x : ProdSeqL2) :
    WithLp.snd (c • x) = c • WithLp.snd x := rfl

theorem smul_mkProdSeqL2 (c : ℝ) (w v : SeqL2) :
    c • mkProdSeqL2 w v = mkProdSeqL2 (c • w) (c • v) :=
  (map_smul (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm c (w, v)).symm

theorem prodSeqL2_ext {x y : ProdSeqL2}
    (h1 : WithLp.fst x = WithLp.fst y)
    (h2 : WithLp.snd x = WithLp.snd y) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Block `2 × 2` continuous linear operator on `ProdSeqL2 = WithLp 2 (SeqL2 × SeqL2)`. -/
def block2 (M11 M12 M21 M22 : SeqL2 →L[ℝ] SeqL2) : ProdSeqL2 →L[ℝ] ProdSeqL2 :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2
  e.symm.toContinuousLinearMap.comp
    (((M11.comp (ContinuousLinearMap.fst ℝ SeqL2 SeqL2) +
        M12.comp (ContinuousLinearMap.snd ℝ SeqL2 SeqL2)).prod
      (M21.comp (ContinuousLinearMap.fst ℝ SeqL2 SeqL2) +
        M22.comp (ContinuousLinearMap.snd ℝ SeqL2 SeqL2))).comp
      e.toContinuousLinearMap)

@[simp]
theorem block2_fst (M11 M12 M21 M22 : SeqL2 →L[ℝ] SeqL2) (x : ProdSeqL2) :
    WithLp.fst (block2 M11 M12 M21 M22 x) =
      M11 (WithLp.fst x) + M12 (WithLp.snd x) := by
  simp [block2]

@[simp]
theorem block2_snd (M11 M12 M21 M22 : SeqL2 →L[ℝ] SeqL2) (x : ProdSeqL2) :
    WithLp.snd (block2 M11 M12 M21 M22 x) =
      M21 (WithLp.fst x) + M22 (WithLp.snd x) := by
  simp [block2]

/-! ### 2. Unbounded Neumann Laplacian `A_d` and Bounded Resolvent `K = (γ I - A_d)⁻¹` -/

/-- Eigenvalue `λ_n = -(n π)²` of the Neumann Laplacian `∂_{xx}` on `(0, 1)`. -/
def laplacianEigenvalue (n : ℕ) : ℝ :=
  -(((n : ℝ) * Real.pi) ^ 2)

theorem laplacianEigenvalue_def (n : ℕ) :
    laplacianEigenvalue n = -(((n : ℝ) * Real.pi) ^ 2) := rfl

/-- Domain `D(A_d) = {w ∈ ℓ²(ℕ; ℝ) : (-(n π)² w_n) ∈ ℓ²(ℕ; ℝ)}` of the Neumann Laplacian. -/
def laplacianDomain : Submodule ℝ SeqL2 where
  carrier := { w : SeqL2 | Memℓp (fun n ↦ laplacianEigenvalue n * w n) 2 }
  add_mem' {u v} hu hv := by
    change Memℓp (fun n ↦ laplacianEigenvalue n * u n) 2 at hu
    change Memℓp (fun n ↦ laplacianEigenvalue n * v n) 2 at hv
    change Memℓp (fun n ↦ laplacianEigenvalue n * (u + v) n) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hu hv ⊢
    refine ((hu.add hv).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat]
    norm_cast
    rw [lp.coeFn_add, Pi.add_apply, mul_add, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (laplacianEigenvalue n * u n - laplacianEigenvalue n * v n)]
  zero_mem' := by
    refine (lp.memℓp (0 : SeqL2)).mono fun n ↦ ?_
    simp
  smul_mem' c {w} hw := by
    change Memℓp (fun n ↦ laplacianEigenvalue n * w n) 2 at hw
    change Memℓp (fun n ↦ laplacianEigenvalue n * (c • w) n) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hw ⊢
    refine (hw.mul_left (c ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat]
    norm_cast
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmul : laplacianEigenvalue n * (c * w n) = c * (laplacianEigenvalue n * w n) := by ring
    rw [hmul, abs_mul, mul_pow, sq_abs]

/-- Closed densely defined Neumann Laplacian `A_d : D(A_d) ⊂ ℓ²(ℕ; ℝ) → ℓ²(ℕ; ℝ)`. -/
def neumannLaplacian : SeqL2 →ₗ.[ℝ] SeqL2 where
  domain := laplacianDomain
  toFun :=
    { toFun := fun w ↦
        ⟨fun n ↦ laplacianEigenvalue n * (w : SeqL2) n, w.2⟩
      map_add' := fun u v ↦ by
        ext n
        change laplacianEigenvalue n * ((u + v : laplacianDomain) : SeqL2) n =
          laplacianEigenvalue n * (u : SeqL2) n + laplacianEigenvalue n * (v : SeqL2) n
        rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        ext n
        change laplacianEigenvalue n * ((c • u : laplacianDomain) : SeqL2) n =
          c * (laplacianEigenvalue n * (u : SeqL2) n)
        rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }

@[simp]
theorem neumannLaplacian_apply (w : laplacianDomain) (n : ℕ) :
    neumannLaplacian w n = laplacianEigenvalue n * (w : SeqL2) n := rfl

theorem isClosed_neumannLaplacian : neumannLaplacian.IsClosed := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  have := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hp_coord : ∀ n : ℕ, p.2 n = laplacianEigenvalue n * p.1 n := by
    intro n
    have ht1 : Tendsto (fun q : SeqL2 × SeqL2 ↦ q.1 n) (𝓝 p) (𝓝 (p.1 n)) :=
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp continuous_fst).continuousAt
    have ht2 : Tendsto (fun q : SeqL2 × SeqL2 ↦ q.2 n) (𝓝 p) (𝓝 (p.2 n)) :=
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp continuous_snd).continuousAt
    have ht1' : Tendsto (fun q : SeqL2 × SeqL2 ↦ laplacianEigenvalue n * q.1 n)
        (𝓝 p) (𝓝 (laplacianEigenvalue n * p.1 n)) :=
      tendsto_const_nhds.mul ht1
    have hev : ∀ᶠ q in 𝓝[(neumannLaplacian.graph : Set (SeqL2 × SeqL2))] p,
        q.2 n = laplacianEigenvalue n * q.1 n := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff neumannLaplacian).mp hq
      have h1 : q.1 n = (w : SeqL2) n :=
        (congrFun (congrArg (fun z : SeqL2 ↦ (z : ℕ → ℝ)) hw1) n).symm
      have h2 : q.2 n = neumannLaplacian w n :=
        (congrFun (congrArg (fun z : SeqL2 ↦ (z : ℕ → ℝ)) hw2) n).symm
      rw [h2, h1]
      rfl
    exact tendsto_nhds_unique (ht2.mono_left nhdsWithin_le_nhds)
      ((ht1'.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm))
  have hdom : p.1 ∈ laplacianDomain := by
    have hfun : (fun n ↦ laplacianEigenvalue n * p.1 n) = fun n ↦ p.2 n :=
      funext fun n ↦ (hp_coord n).symm
    change Memℓp (fun n ↦ laplacianEigenvalue n * p.1 n) 2
    rw [hfun]
    exact lp.memℓp p.2
  refine (LinearPMap.mem_graph_iff neumannLaplacian).mpr ⟨⟨p.1, hdom⟩, rfl, ?_⟩
  ext n
  exact (hp_coord n).symm

theorem memℓp_laplacianEigenvalue_single (n : ℕ) (c : ℝ) :
    Memℓp (fun m ↦ laplacianEigenvalue m * (lp.single 2 n c : SeqL2) m) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
  have hmn : m ≠ n := by simpa using hm
  simp [lp.single_apply, hmn]

theorem dense_laplacianDomain : Dense (laplacianDomain : Set SeqL2) := by
  rw [Metric.dense_iff]
  intro w r hr
  have hsum := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) w).tendsto_sum_nat
  rw [Metric.tendsto_nhds] at hsum
  obtain ⟨N, hN⟩ := (hsum r hr).exists
  refine ⟨∑ n ∈ Finset.range N, lp.single 2 n (w n), ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_comm] using hN
  · exact Submodule.sum_mem laplacianDomain fun n _ ↦
      memℓp_laplacianEigenvalue_single n (w n)

/-- Resolvent eigenvalue `(γ + (n π)²)⁻¹` for `0 < γ`. -/
def resolventCoeff (γ : ℝ) (n : ℕ) : ℝ :=
  (γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹

theorem resolventCoeff_def (γ : ℝ) (n : ℕ) :
    resolventCoeff γ n = (γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹ := rfl

theorem resolventCoeff_bound {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    |resolventCoeff γ n| ≤ γ⁻¹ := by
  have hpos : 0 < γ + ((n : ℝ) * Real.pi) ^ 2 := by positivity
  rw [resolventCoeff, abs_of_pos (inv_pos.mpr hpos)]
  exact inv_anti₀ hγ (by linarith [sq_nonneg ((n : ℝ) * Real.pi)])

/-- Bounded resolvent operator `K = (γ I - A_d)⁻¹ : SeqL2 →L[ℝ] SeqL2` for `0 < γ`. -/
def resolventOp (γ : ℝ) (hγ : 0 < γ) : SeqL2 →L[ℝ] SeqL2 :=
  diagL2 (resolventCoeff γ) ⟨γ⁻¹, inv_nonneg.mpr hγ.le, resolventCoeff_bound hγ⟩

@[simp]
theorem resolventOp_apply {γ : ℝ} (hγ : 0 < γ) (w : SeqL2) (n : ℕ) :
    resolventOp γ hγ w n = resolventCoeff γ n * w n := by
  simp [resolventOp]

theorem resolventOp_mem_laplacianDomain {γ : ℝ} (hγ : 0 < γ) (z : SeqL2) :
    resolventOp γ hγ z ∈ laplacianDomain := by
  change Memℓp (fun n ↦ laplacianEigenvalue n * resolventOp γ hγ z n) 2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine ((lp.memℓp z).summable (by norm_num)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  simp only [ENNReal.toReal_ofNat]
  norm_cast
  have hpos : 0 < γ + ((n : ℝ) * Real.pi) ^ 2 := by positivity
  have hle : |laplacianEigenvalue n * resolventCoeff γ n| ≤ 1 := by
    rw [laplacianEigenvalue, resolventCoeff, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (inv_pos.mpr hpos),
      ← div_eq_mul_inv, div_le_one hpos]
    linarith
  rw [resolventOp_apply, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc, abs_mul, mul_pow]
  have hsq : |laplacianEigenvalue n * resolventCoeff γ n| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (laplacianEigenvalue n * resolventCoeff γ n)]
  nlinarith [sq_nonneg (|z n|)]

theorem gamma_sub_laplacian_resolventOp {γ : ℝ} (hγ : 0 < γ) (z : SeqL2) :
    γ • resolventOp γ hγ z -
      neumannLaplacian ⟨resolventOp γ hγ z, resolventOp_mem_laplacianDomain hγ z⟩ = z := by
  ext n
  have hlap : (neumannLaplacian ⟨resolventOp γ hγ z, resolventOp_mem_laplacianDomain hγ z⟩) n =
      laplacianEigenvalue n * resolventOp γ hγ z n :=
    neumannLaplacian_apply ⟨resolventOp γ hγ z, resolventOp_mem_laplacianDomain hγ z⟩ n
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    hlap, resolventOp_apply, laplacianEigenvalue, resolventCoeff]
  have hne : γ + ((n : ℝ) * Real.pi) ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

theorem resolventOp_gamma_sub_laplacian {γ : ℝ} (hγ : 0 < γ) (w : laplacianDomain) :
    resolventOp γ hγ (γ • (w : SeqL2) - neumannLaplacian w) = (w : SeqL2) := by
  ext n
  have hlap : (neumannLaplacian w) n = laplacianEigenvalue n * (w : SeqL2) n :=
    neumannLaplacian_apply w n
  rw [resolventOp_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, hlap, laplacianEigenvalue, resolventCoeff]
  have hne : γ + ((n : ℝ) * Real.pi) ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-! ### 3. Generated `C₀`-Semigroup on `SeqL2` and the Coupled Parabolic–Elliptic PDAE -/

/-- Characteristic eigenvalue `ν_n = -(n π)² - ρ + α β / (γ + (n π)²)` of `E₁⁻¹ A₁`. -/
def coupledEigenvalue (ρ γ α β : ℝ) (n : ℕ) : ℝ :=
  laplacianEigenvalue n - ρ + α * β * resolventCoeff γ n

theorem coupledEigenvalue_def (ρ γ α β : ℝ) (n : ℕ) :
    coupledEigenvalue ρ γ α β n = laplacianEigenvalue n - ρ + α * β * resolventCoeff γ n := rfl

theorem coupledEigenvalue_le {ρ γ α β : ℝ} (hγ : 0 < γ) (n : ℕ) :
    coupledEigenvalue ρ γ α β n ≤ |ρ| + |α * β| * γ⁻¹ := by
  have h1 : laplacianEigenvalue n ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  have h2 : -ρ ≤ |ρ| := neg_le_abs ρ
  have h3 : α * β * resolventCoeff γ n ≤ |α * β| * γ⁻¹ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (resolventCoeff_bound hγ n) (abs_nonneg _)
  dsimp only [coupledEigenvalue]
  linarith

/-- Diagonal `C₀`-semigroup `S(t) = exp(t (A_d - ρ I + α β K))` on `SeqL2`. -/
def coupledBaseSemigroup (ρ γ α β : ℝ) (hγ : 0 < γ) :
    StronglyContinuousSemigroup SeqL2 where
  toFun t := diagL2 (fun n ↦ Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n))
    ⟨Real.exp ((t : ℝ) * (|ρ| + |α * β| * γ⁻¹)), Real.exp_nonneg _, fun n ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (coupledEigenvalue_le hγ n) t.2)⟩
  map_zero' := by
    ext w n; simp
  map_add' s t := by
    ext w n
    simp [NNReal.coe_add, add_mul, Real.exp_add, mul_assoc]
  continuousAt_zero' w := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let ω : ℝ := |ρ| + |α * β| * γ⁻¹
    have hω0 : 0 ≤ ω := by
      dsimp only [ω]
      have : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ.le
      positivity
    let B : ℝ := Real.exp ω + 1
    have hB_pos : 0 < B := by positivity
    have hsum := (lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) w).tendsto_sum_nat
    rw [Metric.tendsto_nhds] at hsum
    have heps2 : 0 < (ε / (2 * B)) ^ 2 := by positivity
    obtain ⟨N, hN⟩ := (hsum ((ε / (2 * B)) ^ 2) heps2).exists
    simp only [ENNReal.toReal_ofNat] at hN
    have htail_bound : ∀ t : ℝ≥0, (t : ℝ) ≤ 1 →
        ∑' n : ℕ, ‖(if n < N then (0 : ℝ) else
          (Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n)‖ ^ (2 : ℝ) ≤
          (ε / 2) ^ 2 := by
      intro t ht1
      have hterm_le : ∀ n : ℕ,
          ‖(if n < N then (0 : ℝ) else
            (Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n)‖ ^ (2 : ℝ) ≤
          B ^ 2 * (if n < N then (0 : ℝ) else ‖w n‖ ^ (2 : ℝ)) := by
        intro n
        split_ifs with hn
        · simp
        · norm_cast
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hexp_le : Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) ≤ Real.exp ω := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : (t : ℝ) * coupledEigenvalue ρ γ α β n ≤ (t : ℝ) * ω :=
              mul_le_mul_of_nonneg_left (coupledEigenvalue_le hγ n) t.2
            exact h1.trans (mul_le_of_le_one_left hω0 ht1)
          have habs : |Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1| ≤ B := by
            rw [abs_le]
            constructor
            · linarith [Real.exp_pos ((t : ℝ) * coupledEigenvalue ρ γ α β n)]
            · dsimp only [B]; linarith
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hB_pos]; exact habs)
      have hsum_tail :
          Summable fun n : ℕ ↦ if n < N then (0 : ℝ) else ‖w n‖ ^ (2 : ℝ) := by
        have hw2 : Summable fun n : ℕ ↦ ‖w n‖ ^ (2 : ℝ) := by
          simpa only [ENNReal.toReal_ofNat] using (lp.memℓp w).summable (by norm_num)
        refine hw2.of_nonneg_of_le
          (fun n ↦ by split_ifs <;> positivity)
          fun n ↦ ?_
        split_ifs
        · exact Real.rpow_nonneg (norm_nonneg (w n)) 2
        · exact le_rfl
      have htsum_eq :
          (∑' n : ℕ, if n < N then (0 : ℝ) else ‖w n‖ ^ (2 : ℝ)) =
            ‖w‖ ^ (2 : ℝ) - ∑ n ∈ Finset.range N, ‖w n‖ ^ (2 : ℝ) := by
        have hsplit := Summable.sum_add_tsum_nat_add N
          ((lp.memℓp w).summable (by norm_num))
        rw [← lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal)] at hsplit
        simp only [ENNReal.toReal_ofNat] at hsplit
        have hshift :
            (∑' n : ℕ, if n < N then (0 : ℝ) else ‖w n‖ ^ (2 : ℝ)) =
              ∑' k : ℕ, ‖w (k + N)‖ ^ (2 : ℝ) := by
          rw [← Summable.sum_add_tsum_nat_add N hsum_tail]
          have h0 : ∑ i ∈ Finset.range N, (if i < N then (0 : ℝ) else ‖w i‖ ^ (2 : ℝ)) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)
          rw [h0, zero_add]
          congr 1 with k
          rw [ite_eq_right (by omega)]
        rw [hshift]
        linarith
      have hsmall : ‖w‖ ^ (2 : ℝ) - ∑ n ∈ Finset.range N, ‖w n‖ ^ (2 : ℝ) ≤
          (ε / (2 * B)) ^ 2 := by
        rw [Real.dist_eq, abs_sub_lt_iff] at hN
        linarith
      have hsum_lhs :
          Summable fun n : ℕ ↦
            ‖(if n < N then (0 : ℝ) else
              (Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n)‖ ^ (2 : ℝ) :=
        (hsum_tail.mul_left (B ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
      calc (∑' n : ℕ, ‖(if n < N then (0 : ℝ) else
              (Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n)‖ ^ (2 : ℝ))
          ≤ ∑' n : ℕ, B ^ 2 * (if n < N then (0 : ℝ) else ‖w n‖ ^ (2 : ℝ)) :=
              hsum_lhs.tsum_le_tsum hterm_le (hsum_tail.mul_left _)
        _ = B ^ 2 * ∑' n : ℕ, if n < N then (0 : ℝ) else ‖w n‖ ^ (2 : ℝ) :=
              tsum_mul_left
        _ ≤ B ^ 2 * (ε / (2 * B)) ^ 2 :=
              mul_le_mul_of_nonneg_left (htsum_eq ▸ hsmall) (sq_nonneg B)
        _ = (ε / 2) ^ 2 := by field_simp
    have hhead_cont : Continuous (fun t : ℝ≥0 ↦
        ∑ n ∈ Finset.range N,
          ‖(Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n‖ ^ (2 : ℝ)) := by
      refine continuous_finsetSum _ fun n _ ↦ ?_
      have hc : Continuous (fun t : ℝ≥0 ↦
          (Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n) :=
        ((Real.continuous_exp.comp
          (NNReal.continuous_coe.mul continuous_const)).sub continuous_const).mul continuous_const
      exact hc.norm.rpow_const fun _ ↦ Or.inr (by norm_num)
    have hhead_zero : (∑ n ∈ Finset.range N,
        ‖(Real.exp (((0 : ℝ≥0) : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n‖ ^ (2 : ℝ)) = 0 := by
      simp
    have hhead_ev : ∀ᶠ t : ℝ≥0 in 𝓝 0,
        (∑ n ∈ Finset.range N,
          ‖(Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n‖ ^ (2 : ℝ)) <
          (ε / 2) ^ 2 := by
      have h0 : Tendsto (fun t : ℝ≥0 ↦ ∑ n ∈ Finset.range N,
          ‖(Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n‖ ^ (2 : ℝ))
          (𝓝 0)
          (𝓝 (∑ n ∈ Finset.range N,
            ‖(Real.exp (((0 : ℝ≥0) : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n‖ ^ (2 : ℝ))) :=
        hhead_cont.continuousAt
      rw [hhead_zero, Metric.tendsto_nhds] at h0
      refine (h0 ((ε / 2) ^ 2) (by positivity)).mono fun t ht ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at ht
      exact ht
    have ht1_ev : ∀ᶠ t : ℝ≥0 in 𝓝 0, dist t 0 < 1 :=
      Metric.ball_mem_nhds 0 zero_lt_one
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hhead_ev.and ht1_ev)
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
    obtain ⟨hh, ht1⟩ := hball ht
    have ht1' : (t : ℝ) ≤ 1 := by
      simp only [NNReal.dist_eq, NNReal.coe_zero, sub_zero] at ht1
      exact (le_abs_self (t : ℝ)).trans ht1.le
    have h0w : diagL2 (fun n ↦ Real.exp (((0 : ℝ≥0) : ℝ) * coupledEigenvalue ρ γ α β n))
        ⟨Real.exp (((0 : ℝ≥0) : ℝ) * (|ρ| + |α * β| * γ⁻¹)), Real.exp_nonneg _, fun n ↦ by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (coupledEigenvalue_le hγ n) (0 : ℝ≥0).2)⟩ w = w := by
      ext n; simp
    rw [h0w, dist_eq_norm]
    let hd_t : ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, |Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n)| ≤ C :=
      ⟨Real.exp ((t : ℝ) * (|ρ| + |α * β| * γ⁻¹)), Real.exp_nonneg _, fun n ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (coupledEigenvalue_le hγ n) t.2)⟩
    have hsq : ‖diagL2 (fun n ↦ Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n)) hd_t w - w‖ ^
        (2 : ℝ≥0∞).toReal < ε ^ 2 := by
      have hnorm :
          ‖diagL2 (fun n ↦ Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n)) hd_t w - w‖ ^
            (2 : ℝ≥0∞).toReal =
          ∑' n : ℕ, ‖(Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n‖ ^ (2 : ℝ) := by
        rw [lp.norm_rpow_eq_tsum (by simp)]
        simp only [ENNReal.toReal_ofNat]
        congr 1 with n
        rw [lp.coeFn_sub, Pi.sub_apply, diagL2_apply, ← sub_one_mul]
      rw [hnorm]
      have hsum_all : Summable fun n : ℕ ↦
          ‖(Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n‖ ^ (2 : ℝ) := by
        have hmem := (lp.memℓp (diagL2 (fun m ↦ Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β m))
          hd_t w - w)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        simp only [ENNReal.toReal_ofNat] at hmem
        refine hmem.congr fun n ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply, diagL2_apply, ← sub_one_mul]
      have hsplit_sum :
          (∑' n : ℕ, ‖(Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n‖ ^ (2 : ℝ)) =
          (∑ n ∈ Finset.range N,
            ‖(Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n‖ ^ (2 : ℝ)) +
          ∑' n : ℕ, ‖(if n < N then (0 : ℝ) else
            (Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n)‖ ^ (2 : ℝ) := by
        rw [← Summable.sum_add_tsum_nat_add N hsum_all]
        congr 1
        have hsum_tail : Summable fun n : ℕ ↦
            ‖(if n < N then (0 : ℝ) else
              (Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n) - 1) * w n)‖ ^ (2 : ℝ) := by
          refine hsum_all.of_nonneg_of_le
            (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun n ↦ ?_
          split_ifs
          · simp only [norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
            exact Real.rpow_nonneg (norm_nonneg _) _
          · exact le_rfl
        rw [← Summable.sum_add_tsum_nat_add N hsum_tail]
        have h0 : ∑ i ∈ Finset.range N,
            ‖(if i < N then (0 : ℝ) else
              (Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β i) - 1) * w i)‖ ^ (2 : ℝ) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp [Finset.mem_range.mp hi, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
        rw [h0, zero_add]
        congr 1 with k
        rw [ite_eq_right (by omega)]
      rw [hsplit_sum]
      have ht_b := htail_bound t ht1'
      nlinarith
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
    nlinarith [norm_nonneg
      (diagL2 (fun n ↦ Real.exp ((t : ℝ) * coupledEigenvalue ρ γ α β n)) hd_t w - w), hε]

theorem coupledBaseSemigroup_domain_iff {ρ γ α β : ℝ} (hγ : 0 < γ) (w : SeqL2) :
    w ∈ (coupledBaseSemigroup ρ γ α β hγ).domain ↔ w ∈ laplacianDomain := by
  rw [StronglyContinuousSemigroup.mem_domain_iff_tendsto]
  constructor
  · rintro ⟨Aw, hAw⟩
    have hcoord : ∀ n : ℕ, Aw n = coupledEigenvalue ρ γ α β n * w n := by
      intro n
      have hev : Tendsto (fun t : ℝ ↦
          ((1 / t) • ((coupledBaseSemigroup ρ γ α β hγ).realOperator t w - w)) n)
          (nhdsWithin 0 (Ioi 0)) (nhds (Aw n)) :=
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.continuousAt.tendsto.comp hAw
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * coupledEigenvalue ρ γ α β n) * w n)
          (coupledEigenvalue ρ γ α β n * w n) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * coupledEigenvalue ρ γ α β n)
            (coupledEigenvalue ρ γ α β n) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
        simpa [Function.comp_def, mul_comm, mul_left_comm] using
          ((Real.hasDerivAt_exp (0 * coupledEigenvalue ρ γ α β n)).comp (0 : ℝ) h1).mul_const (w n)
      have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
        hd.hasDerivWithinAt
      have heq_f : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
          (1 / t) • ((coupledBaseSemigroup ρ γ α β hγ).realOperator t w - w) n =
            slope (fun s : ℝ ↦ Real.exp (s * coupledEigenvalue ρ γ α β n) * w n) 0 t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [StronglyContinuousSemigroup.realOperator_def, slope_def_field]
        have hro : ((coupledBaseSemigroup ρ γ α β hγ (Real.toNNReal t)) w) n =
            Real.exp (t * coupledEigenvalue ρ γ α β n) * w n := by
          rw [Real.toNNReal_of_nonneg ht.le]
          rfl
        simp only [smul_eq_mul, lp.coeFn_sub, Pi.sub_apply, hro, zero_mul, Real.exp_zero, sub_zero,
          one_div]
        ring
      exact tendsto_nhds_unique (hev.congr' heq_f) hslope
    have hmem_c : Memℓp (fun n ↦ coupledEigenvalue ρ γ α β n * w n) 2 := by
      have : (fun n ↦ coupledEigenvalue ρ γ α β n * w n) = fun n ↦ Aw n :=
        funext fun n ↦ (hcoord n).symm
      rw [this]
      exact lp.memℓp Aw
    change Memℓp (fun n ↦ laplacianEigenvalue n * w n) 2
    have hdiff : (fun n ↦ laplacianEigenvalue n * w n) =
        fun n ↦ coupledEigenvalue ρ γ α β n * w n + (ρ - α * β * resolventCoeff γ n) * w n := by
      ext n; dsimp only [coupledEigenvalue]; ring
    rw [hdiff]
    have hbd : Memℓp (fun n ↦ (ρ - α * β * resolventCoeff γ n) * w n) 2 :=
      lp.memℓp (diagL2 (fun n ↦ ρ - α * β * resolventCoeff γ n)
        ⟨|ρ| + |α * β| * γ⁻¹, by have : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ.le; positivity, fun n ↦ by
          refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (resolventCoeff_bound hγ n) (abs_nonneg _)⟩ w)
    exact hmem_c.add hbd
  · intro hw
    let Aw : SeqL2 := ⟨fun n ↦ coupledEigenvalue ρ γ α β n * w n, by
      have hdiff : (fun n ↦ coupledEigenvalue ρ γ α β n * w n) =
          fun n ↦ laplacianEigenvalue n * w n + (-ρ + α * β * resolventCoeff γ n) * w n := by
        ext n; dsimp only [coupledEigenvalue]; ring
      rw [hdiff]
      have hbd : Memℓp (fun n ↦ (-ρ + α * β * resolventCoeff γ n) * w n) 2 :=
        lp.memℓp (diagL2 (fun n ↦ -ρ + α * β * resolventCoeff γ n)
          ⟨|ρ| + |α * β| * γ⁻¹, by have : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ.le; positivity, fun n ↦ by
            refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]) ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (resolventCoeff_bound hγ n) (abs_nonneg _)⟩ w)
      exact hw.add hbd⟩
    refine ⟨Aw, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let ω : ℝ := |ρ| + |α * β| * γ⁻¹
    have hω0 : 0 ≤ ω := by
      dsimp only [ω]; have : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ.le; positivity
    let C1 : ℝ := Real.exp ω + 1
    have hC1 : 0 < C1 := by positivity
    have hsum := (lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) Aw).tendsto_sum_nat
    rw [Metric.tendsto_nhds] at hsum
    obtain ⟨N, hN⟩ := (hsum ((ε / (2 * C1)) ^ 2) (by positivity)).exists
    simp only [ENNReal.toReal_ofNat] at hN
    have hhead_cont : Continuous (fun t : ℝ ↦
        ∑ n ∈ Finset.range N,
          ((if t = 0 then coupledEigenvalue ρ γ α β n
            else (Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t) * w n -
            coupledEigenvalue ρ γ α β n * w n) ^ 2) := by
      refine continuous_finsetSum _ fun n _ ↦ ?_
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * coupledEigenvalue ρ γ α β n))
          (coupledEigenvalue ρ γ α β n) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * coupledEigenvalue ρ γ α β n)
            (coupledEigenvalue ρ γ α β n) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (0 * coupledEigenvalue ρ γ α β n)).comp (0 : ℝ) h1
      have hq0 : Continuous (fun t : ℝ ↦
          if t = 0 then coupledEigenvalue ρ γ α β n
          else (Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t) := by
        rw [continuous_iff_continuousAt]
        intro t
        by_cases ht : t = 0
        · subst ht
          rw [ContinuousAt, Metric.tendsto_nhds]
          intro r hr
          have hsl := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd) r hr
          obtain ⟨d0, hd0, hball0⟩ := hsl
          refine Metric.eventually_nhds_iff.mpr ⟨d0, hd0, fun {s} hs ↦ ?_⟩
          by_cases hs0 : s = 0
          · simp [hs0, hr]
          · rw [ite_eq_right hs0]
            have h1 := hball0 hs0 hs
            simpa [slope_def_field] using h1
        · have hne : ∀ᶠ s in 𝓝 t, s ≠ 0 := eventually_ne_nhds ht
          refine ContinuousAt.congr ?_ (hne.mono fun s hs ↦ (ite_eq_right hs).symm)
          exact (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
            continuous_const).continuousAt.div continuousAt_id ht)
      exact ((hq0.mul continuous_const).sub continuous_const).pow 2
    have hhead0 : (∑ n ∈ Finset.range N,
        ((if (0 : ℝ) = 0 then coupledEigenvalue ρ γ α β n
          else (Real.exp ((0 : ℝ) * coupledEigenvalue ρ γ α β n) - 1) / 0) * w n -
          coupledEigenvalue ρ γ α β n * w n) ^ 2) = 0 := by simp
    have hhead_ev : ∀ᶠ t : ℝ in 𝓝 0,
        (∑ n ∈ Finset.range N,
          ((if t = 0 then coupledEigenvalue ρ γ α β n
            else (Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t) * w n -
            coupledEigenvalue ρ γ α β n * w n) ^ 2) < (ε / 2) ^ 2 := by
      have hc0 : Tendsto (fun t : ℝ ↦
          ∑ n ∈ Finset.range N,
            ((if t = 0 then coupledEigenvalue ρ γ α β n
              else (Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t) * w n -
              coupledEigenvalue ρ γ α β n * w n) ^ 2)
          (𝓝 0)
          (𝓝 (∑ n ∈ Finset.range N,
            ((if (0 : ℝ) = 0 then coupledEigenvalue ρ γ α β n
              else (Real.exp ((0 : ℝ) * coupledEigenvalue ρ γ α β n) - 1) / 0) * w n -
              coupledEigenvalue ρ γ α β n * w n) ^ 2)) :=
        hhead_cont.continuousAt
      rw [hhead0, Metric.tendsto_nhds] at hc0
      refine (hc0 ((ε / 2) ^ 2) (by positivity)).mono fun t ht ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at ht
      exact ht
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hhead_ev.and (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
    refine ⟨δ, hδ, fun {t} ht_ioi ht_d ↦ ?_⟩
    have ht_pos : 0 < t := mem_Ioi.mp ht_ioi
    obtain ⟨hh, ht1⟩ := hball ht_d
    have ht1' : t ≤ 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht1
      exact ht1.le
    rw [dist_eq_norm]
    have hsq : ‖(1 / t) • ((coupledBaseSemigroup ρ γ α β hγ).realOperator t w - w) - Aw‖ ^ 2 <
        ε ^ 2 := by
      have hnorm : ‖(1 / t) • ((coupledBaseSemigroup ρ γ α β hγ).realOperator t w - w) - Aw‖ ^ 2 =
          ∑' n : ℕ, ‖((Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t -
            coupledEigenvalue ρ γ α β n) * w n‖ ^ 2 := by
        have hr := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal)
          ((1 / t) • ((coupledBaseSemigroup ρ γ α β hγ).realOperator t w - w) - Aw)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
        rw [hr]
        congr 1 with n
        rw [StronglyContinuousSemigroup.realOperator_def]
        have hro : ((coupledBaseSemigroup ρ γ α β hγ (Real.toNNReal t)) w) n =
            Real.exp (t * coupledEigenvalue ρ γ α β n) * w n := by
          rw [Real.toNNReal_of_nonneg ht_pos.le]
          rfl
        simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          one_div, hro]
        dsimp only [Aw]
        congr 1
        field_simp
      rw [hnorm]
      have hterm_le : ∀ n : ℕ,
          ‖((Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t -
            coupledEigenvalue ρ γ α β n) * w n‖ ^ 2 ≤
          C1 ^ 2 * ‖Aw n‖ ^ 2 := by
        intro n
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, mul_pow, mul_pow,
          ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hmv : |(Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t -
            coupledEigenvalue ρ γ α β n| ≤ C1 * |coupledEigenvalue ρ γ α β n| := by
          let μ := coupledEigenvalue ρ γ α β n
          have hexp_le : Real.exp (t * μ) ≤ Real.exp ω :=
            Real.exp_le_exp.mpr
              ((mul_le_mul_of_nonneg_left (coupledEigenvalue_le hγ n) ht_pos.le).trans
                (mul_le_of_le_one_left hω0 ht1'))
          have hexp_ge : μ * t + 1 ≤ Real.exp (t * μ) := by
            rw [mul_comm μ t]
            exact Real.add_one_le_exp (t * μ)
          by_cases hμ0 : 0 ≤ μ
          · have h1 : 0 ≤ (Real.exp (t * μ) - 1) / t - μ := by
              rw [sub_nonneg, le_div_iff₀ ht_pos]
              linarith
            have h2 : (Real.exp (t * μ) - 1) / t - μ ≤ C1 * μ := by
              obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ Real.exp (s * μ))
                (fun s ↦ Real.exp (s * μ) * μ) ht_pos
                (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
                fun s _ ↦ by
                  have h1' : HasDerivAt (fun r : ℝ ↦ r * μ) μ s := by
                    simpa using (hasDerivAt_id s).mul_const μ
                  simpa [Function.comp_def] using (Real.hasDerivAt_exp (s * μ)).comp s h1'
              simp only [zero_mul, Real.exp_zero, sub_zero] at hceq
              rw [← hceq]
              have hc_le : Real.exp (c * μ) ≤ C1 := by
                have : c * μ ≤ ω :=
                  (mul_le_mul_of_nonneg_left (coupledEigenvalue_le hγ n) hc.1.le).trans
                    (mul_le_of_le_one_left hω0 (hc.2.le.trans ht1'))
                dsimp only [C1]; linarith [Real.exp_le_exp.mpr this]
              nlinarith
            rw [abs_of_nonneg h1, abs_of_nonneg hμ0]
            exact h2
          · have hμ0' : μ < 0 := lt_of_not_ge hμ0
            have hexp1 : Real.exp (t * μ) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hμ0'.le)
            have h1 : 0 ≤ (Real.exp (t * μ) - 1) / t - μ := by
              rw [sub_nonneg, le_div_iff₀ ht_pos]
              linarith [hexp_ge]
            have h2 : (Real.exp (t * μ) - 1) / t ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hexp1) ht_pos.le
            rw [abs_of_nonneg h1, abs_of_neg hμ0']
            dsimp only [C1]
            nlinarith [Real.exp_pos ω]
        have hsq' : |(Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t -
            coupledEigenvalue ρ γ α β n| ^ 2 ≤
            (C1 * |coupledEigenvalue ρ γ α β n|) ^ 2 :=
          sq_le_sq.mpr
            (by rw [abs_abs, abs_of_nonneg (mul_nonneg hC1.le (abs_nonneg _))]; exact hmv)
        nlinarith
      have hsum_aw : Summable fun n : ℕ ↦ ‖Aw n‖ ^ 2 := by
        simpa using (lp.memℓp Aw).summable (by norm_num)
      have hsum_lhs : Summable fun n : ℕ ↦
          ‖((Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t -
            coupledEigenvalue ρ γ α β n) * w n‖ ^ 2 :=
        (hsum_aw.mul_left (C1 ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le
      have hsplit : (∑' n : ℕ, ‖((Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t -
            coupledEigenvalue ρ γ α β n) * w n‖ ^ 2) =
          (∑ n ∈ Finset.range N, ‖((Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t -
            coupledEigenvalue ρ γ α β n) * w n‖ ^ 2) +
          ∑' k : ℕ, ‖((Real.exp (t * coupledEigenvalue ρ γ α β (k + N)) - 1) / t -
            coupledEigenvalue ρ γ α β (k + N)) * w (k + N)‖ ^ 2 :=
        (hsum_lhs.sum_add_tsum_nat_add N).symm
      rw [hsplit]
      have hhead_lt :
          (∑ n ∈ Finset.range N,
            ‖((Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t -
              coupledEigenvalue ρ γ α β n) * w n‖ ^ 2) < (ε / 2) ^ 2 := by
        have heq_f : ∀ n ∈ Finset.range N,
            ‖((Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t -
              coupledEigenvalue ρ γ α β n) * w n‖ ^ 2 =
            ((if t = 0 then coupledEigenvalue ρ γ α β n
              else (Real.exp (t * coupledEigenvalue ρ γ α β n) - 1) / t) * w n -
              coupledEigenvalue ρ γ α β n * w n) ^ 2 := fun n _ ↦ by
          rw [ite_eq_right ht_pos.ne', Real.norm_eq_abs, sq_abs]
          ring
        rw [Finset.sum_congr rfl heq_f]
        exact hh
      have htail_le :
          (∑' k : ℕ, ‖((Real.exp (t * coupledEigenvalue ρ γ α β (k + N)) - 1) / t -
            coupledEigenvalue ρ γ α β (k + N)) * w (k + N)‖ ^ 2) ≤ (ε / 2) ^ 2 := by
        have hsum_aw_shift : Summable fun k : ℕ ↦ ‖Aw (k + N)‖ ^ 2 :=
          (summable_nat_add_iff N).mpr hsum_aw
        have hsmall : ∑' k : ℕ, ‖Aw (k + N)‖ ^ 2 ≤ (ε / (2 * C1)) ^ 2 := by
          have hsp := hsum_aw.sum_add_tsum_nat_add N
          have hr := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) Aw
          simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
          rw [← hr] at hsp
          rw [Real.dist_eq, abs_sub_lt_iff] at hN
          have hdiff : ∑' k : ℕ, ‖Aw (k + N)‖ ^ 2 =
              ‖Aw‖ ^ 2 - ∑ i ∈ Finset.range N, ‖Aw i‖ ^ 2 :=
            eq_sub_of_add_eq' hsp
          rw [hdiff]
          have hN2 := hN.2.le
          norm_cast at hN2
        calc (∑' k : ℕ, ‖((Real.exp (t * coupledEigenvalue ρ γ α β (k + N)) - 1) / t -
                coupledEigenvalue ρ γ α β (k + N)) * w (k + N)‖ ^ 2)
            ≤ ∑' k : ℕ, C1 ^ 2 * ‖Aw (k + N)‖ ^ 2 :=
                ((summable_nat_add_iff N).mpr hsum_lhs).tsum_le_tsum
                  (fun k ↦ hterm_le (k + N)) (hsum_aw_shift.mul_left _)
          _ = C1 ^ 2 * ∑' k : ℕ, ‖Aw (k + N)‖ ^ 2 := tsum_mul_left
          _ ≤ C1 ^ 2 * (ε / (2 * C1)) ^ 2 :=
                mul_le_mul_of_nonneg_left hsmall (sq_nonneg C1)
          _ = (ε / 2) ^ 2 := by field_simp
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

theorem coupledBaseSemigroup_generator_apply {ρ γ α β : ℝ} (hγ : 0 < γ)
    (w : (coupledBaseSemigroup ρ γ α β hγ).domain) (n : ℕ) :
    ((coupledBaseSemigroup ρ γ α β hγ).generator
      ⟨(w : SeqL2), (coupledBaseSemigroup ρ γ α β hγ).generator_domain.symm ▸ w.2⟩ : SeqL2) n =
      coupledEigenvalue ρ γ α β n * (w : SeqL2) n := by
  have hAw := (coupledBaseSemigroup ρ γ α β hγ).generator_tendsto w
  have hev : Tendsto (fun t : ℝ ↦
      ((1 / t) • ((coupledBaseSemigroup ρ γ α β hγ).realOperator t (w : SeqL2) - (w : SeqL2))) n)
      (nhdsWithin 0 (Ioi 0))
      (nhds (((coupledBaseSemigroup ρ γ α β hγ).generator
        ⟨(w : SeqL2), (coupledBaseSemigroup ρ γ α β hγ).generator_domain.symm ▸ w.2⟩ : SeqL2) n)) :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.continuousAt.tendsto.comp hAw
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * coupledEigenvalue ρ γ α β n) * (w : SeqL2) n)
      (coupledEigenvalue ρ γ α β n * (w : SeqL2) n) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * coupledEigenvalue ρ γ α β n)
        (coupledEigenvalue ρ γ α β n) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
    simpa [Function.comp_def, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_exp (0 * coupledEigenvalue ρ γ α β n)).comp (0 : ℝ) h1).mul_const
        ((w : SeqL2) n)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
    hd.hasDerivWithinAt
  have heq_f : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      (1 / t) • ((coupledBaseSemigroup ρ γ α β hγ).realOperator t (w : SeqL2) - (w : SeqL2)) n =
        slope (fun s : ℝ ↦ Real.exp (s * coupledEigenvalue ρ γ α β n) * (w : SeqL2) n) 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [StronglyContinuousSemigroup.realOperator_def, slope_def_field]
    have hro : ((coupledBaseSemigroup ρ γ α β hγ (Real.toNNReal t)) (w : SeqL2)) n =
        Real.exp (t * coupledEigenvalue ρ γ α β n) * (w : SeqL2) n := by
      rw [Real.toNNReal_of_nonneg ht.le]
      rfl
    simp only [smul_eq_mul, lp.coeFn_sub, Pi.sub_apply, hro, zero_mul, Real.exp_zero, sub_zero,
      one_div]
    ring
  exact tendsto_nhds_unique hev (hslope.congr' (heq_f.mono fun _ h ↦ h.symm))

/-- Oblique state projection `P^{X₁} = [[I, 0], [β K, 0]]` on `ProdSeqL2`. -/
def coupledPX1 (γ β : ℝ) (hγ : 0 < γ) : ProdSeqL2 →L[ℝ] ProdSeqL2 :=
  block2 (ContinuousLinearMap.id ℝ SeqL2) 0 (β • resolventOp γ hγ) 0

@[simp]
theorem coupledPX1_fst (γ β : ℝ) (hγ : 0 < γ) (x : ProdSeqL2) :
    WithLp.fst (coupledPX1 γ β hγ x) = WithLp.fst x := by
  simp [coupledPX1]

@[simp]
theorem coupledPX1_snd (γ β : ℝ) (hγ : 0 < γ) (x : ProdSeqL2) :
    WithLp.snd (coupledPX1 γ β hγ x) = (β • resolventOp γ hγ) (WithLp.fst x) := by
  simp [coupledPX1]

/-- Oblique codomain projection `P^{Z₁} = [[I, α K], [0, 0]]` on `ProdSeqL2`. -/
def coupledPZ1 (γ α : ℝ) (hγ : 0 < γ) : ProdSeqL2 →L[ℝ] ProdSeqL2 :=
  block2 (ContinuousLinearMap.id ℝ SeqL2) (α • resolventOp γ hγ) 0 0

@[simp]
theorem coupledPZ1_fst (γ α : ℝ) (hγ : 0 < γ) (z : ProdSeqL2) :
    WithLp.fst (coupledPZ1 γ α hγ z) = WithLp.fst z + (α • resolventOp γ hγ) (WithLp.snd z) := by
  simp [coupledPZ1]

@[simp]
theorem coupledPZ1_snd (γ α : ℝ) (hγ : 0 < γ) (z : ProdSeqL2) :
    WithLp.snd (coupledPZ1 γ α hγ z) = 0 := by
  simp [coupledPZ1]

/-- Topological linear equivalence `SeqL2 ≃L[ℝ] range (coupledPX1 γ β hγ)`,
mapping `w ↦ (w, β K w)` with inverse `(w, v) ↦ w`. -/
def coupledX1Equiv (γ β : ℝ) (hγ : 0 < γ) :
    SeqL2 ≃L[ℝ] LinearMap.range (coupledPX1 γ β hγ).toLinearMap where
  toLinearEquiv :=
    { toFun := fun w ↦ ⟨mkProdSeqL2 w ((β • resolventOp γ hγ) w),
        ⟨mkProdSeqL2 w 0, prodSeqL2_ext
          (by simp [coupledPX1]) (by simp [coupledPX1])⟩⟩
      invFun := fun x1 ↦ WithLp.fst (x1 : ProdSeqL2)
      map_add' := fun u v ↦ by
        apply Subtype.ext
        exact prodSeqL2_ext rfl (map_add _ _ _)
      map_smul' := fun c u ↦ by
        apply Subtype.ext
        exact prodSeqL2_ext rfl (map_smul _ _ _)
      left_inv := fun _ ↦ rfl
      right_inv := fun x1 ↦ by
        obtain ⟨y, hy⟩ := x1.2
        apply Subtype.ext
        have hy1 : WithLp.fst (x1 : ProdSeqL2) = WithLp.fst y := by
          have := congrArg WithLp.fst hy
          simpa [coupledPX1] using this.symm
        have hy2 : WithLp.snd (x1 : ProdSeqL2) = (β • resolventOp γ hγ) (WithLp.fst y) := by
          have := congrArg WithLp.snd hy
          simpa [coupledPX1] using this.symm
        exact prodSeqL2_ext rfl (hy2.trans (congrArg (β • resolventOp γ hγ) hy1.symm)).symm }
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm.continuous.comp ?_
    exact continuous_id.prodMk (β • resolventOp γ hγ).continuous
  continuous_invFun :=
    continuous_fst.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).continuous.comp continuous_subtype_val)

/-- Conjugated `C₀`-semigroup `T(t) = e ∘ S(t) ∘ e⁻¹` generated by `E₁⁻¹ A₁` on `range P^{X₁}`. -/
def coupledConjugatedSemigroup (ρ γ α β : ℝ) (hγ : 0 < γ) :
    StronglyContinuousSemigroup (LinearMap.range (coupledPX1 γ β hγ).toLinearMap) where
  toFun t :=
    ((coupledX1Equiv γ β hγ).toContinuousLinearMap.comp
      (coupledBaseSemigroup ρ γ α β hγ t)).comp
      (coupledX1Equiv γ β hγ).symm.toContinuousLinearMap
  map_zero' := by ext x1; simp
  map_add' s t := by ext x1; simp
  continuousAt_zero' x1 :=
    (coupledX1Equiv γ β hγ).continuous.continuousAt.comp
      ((coupledBaseSemigroup ρ γ α β hγ).continuousAt_zero ((coupledX1Equiv γ β hγ).symm x1))

theorem coupledConjugatedSemigroup_realOperator (ρ γ α β : ℝ) (hγ : 0 < γ)
    (t : ℝ) (y1 : LinearMap.range (coupledPX1 γ β hγ).toLinearMap) :
    (coupledConjugatedSemigroup ρ γ α β hγ).realOperator t y1 =
      (coupledX1Equiv γ β hγ) ((coupledBaseSemigroup ρ γ α β hγ).realOperator t
        ((coupledX1Equiv γ β hγ).symm y1)) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def]
  simp [coupledConjugatedSemigroup]
  rfl


end ParabolicEllipticExample

end Papers.arxiv_2404_03766
