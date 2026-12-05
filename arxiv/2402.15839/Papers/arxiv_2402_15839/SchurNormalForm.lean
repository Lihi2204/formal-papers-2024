module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Serino, Allen Alvarez Loya,
   Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang, "Fast-Slow Neural Networks for Learning
   Singularly Perturbed Dynamical Systems", arXiv:2402.15839, https://arxiv.org/abs/2402.15839.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PositiveLyapunov.Basic
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2402_15839.FenichelNormalForm

/-!
# Real Schur Normal Form, Rectified Slow Manifold, and Exponential Attraction

This module completes the formalization of Section 2 of *Fast-Slow Neural Networks for Learning
Singularly Perturbed Dynamical Systems* (`arXiv:2402.15839`, May 2025 version):

1. **Modified Fenichel–Schur normal form and smooth-factor discrepancy**:
   - `SchurNormalFormData`, `SchurNormalFormData.fastRHS`,
     `SchurNormalFormData.IsFastTrajectory`.
   - `exists_schurNormalForm_of_smoothSchurFactor`: $C^r$ equivalence between Fenichel normal form
     and the modified Schur normal form under a $C^{r+1}$ orthogonal real Schur factor
     $Q(\tilde{x}) \in O(N_y)$.
   - `exists_schurNormalForm_of_le_two`: unconditional specialization for $N_y \le 2$.
   - `exists_schurNormalForm_of_const_fastLinearization`: unconditional specialization when
     $A(\tilde{x}, 0, 0)$ is independent of $\tilde{x}$.
   - `nonsmoothSchurCounterexampleMatrix`, `erratum_thm_fsnn_nonsmooth_schur_fin3`: smooth
     $3 \times 3$ Hurwitz matrix family admitting no $C^1$ real Schur diagonalization under any
     $C^1$ slow-coordinate diffeomorphism.
2. **Rectified slow manifold $M = \{y = 0\}$ and exponential attraction**:
   - `zeroFastManifold`, `zeroFastManifoldL2`, `infDist_zeroFastManifoldL2_eq_norm`,
     `SchurNormalFormData.zeroFastManifold_locallyInvariant`,
     `SchurNormalFormData.lift_slowManifold_trajectory`,
     `SchurNormalFormData.project_slowManifold_trajectory`.
   - `SchurNormalFormData.exponential_attraction_to_slowManifold`: proved under standard Lean
     axioms via the smooth inverse continuous-time Lyapunov operator
     `-Ring.inverse (Matrix.lyapunovLeftRightCLM (T x)ᵀ) 1` and Grönwall comparison.
   - `erratum_thm_attraction_large_delta_equilibrium`: 1D quadratic witness showing that the
     fast-neighborhood radius $\Delta > 0$ cannot be chosen arbitrarily large.

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`).
* Definition of matrix real Schur form (`main.tex:514–523`): `Matrix.IsRealSchurForm`,
  `Matrix.exists_realSchurForm`, `Matrix.exists_canonicalRealSchurForm`
  (`PaperLib.Analysis.Matrix.RealSchurForm`).
* `\label{thm:fsnn}`, `\label{eq:transformation}`, `\label{eq:fastslowthm}`, `\label{eq:dydt}`:
  `SchurNormalFormData`, `exists_schurNormalForm_of_smoothSchurFactor`,
  `exists_schurNormalForm_of_le_two`, `exists_schurNormalForm_of_const_fastLinearization`,
  `erratum_thm_fsnn_nonsmooth_schur_fin3`.
* Rectified slow manifold theorem and `\label{eq:slowmanifoldinteg}` (`main.tex:594–614`):
  `zeroFastManifold`, `zeroFastManifoldL2`,
  `SchurNormalFormData.zeroFastManifold_locallyInvariant`,
  `SchurNormalFormData.lift_slowManifold_trajectory`,
  `SchurNormalFormData.project_slowManifold_trajectory`.
* Exponential attraction theorem (`main.tex:620–628`):
  `SchurNormalFormData.exponential_attraction_to_slowManifold`,
  `erratum_thm_attraction_large_delta_equilibrium`.

## Formalization notes

1. Differentiating $\hat{y} = Q(\tilde{x})^{\mathsf{T}} \tilde{y}$ in `\label{thm:fsnn}`
   (`main.tex:548–584`, cf. source comment `% \das{Comment on smoothness of Schur decomposition.}`
   at `main.tex:555`) requires a $C^{r+1}$ orthogonal real Schur factor $Q(\tilde{x})$ of
   $A(\tilde{x}, 0, 0)$. For $N_y = 3$, `erratum_thm_fsnn_nonsmooth_schur_fin3` exhibits a
   $C^\infty$ Hurwitz family with no $C^1$ real Schur diagonalization under any $C^1$ slow
   reparameterization. The theorem holds cleanly given a $C^{r+1}$ Schur factor, and holds
   unconditionally for $N_y \le 2$ and for $x$-independent $A(\tilde{x}, 0, 0)$.
2. Exponential attraction to $M = \{y = 0\}$ (`main.tex:620–628`) holds on compact slow domains
   $K_x$ for sufficiently small $\Delta > 0$ and $\epsilon > 0$; for arbitrary large $\Delta > 0$,
   quadratic terms $B(x, y, \epsilon)(y, y)$ can create nonzero equilibria at $|y| = \Delta$
   (`erratum_thm_attraction_large_delta_equilibrium`).
-/

@[expose] public section

namespace Papers.arxiv_2402_15839

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Modified Fenichel–Schur Normal Form and $N_y = 3$ Counterexample -/

section SchurNormalFormTransformation

private lemma hasDerivAt_fin_sum {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin n → ℝ → E} {f' : Fin n → E} {t : ℝ}
    (hf : ∀ i : Fin n, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ ∑ i : Fin n, f i s) (∑ i : Fin n, f' i) t :=
  (HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hf i).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (Finset.sum_apply s Finset.univ f).symm)

private lemma hasDerivAt_euclideanSpace_iff {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ (f s).ofLp i) (v.ofLp i) t := by
  constructor
  · intro hf i
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hf
  · intro hi
    have hf_eq : f = fun s ↦ ∑ i : Fin n, (f s).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext s k; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    have hv_eq : v = ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    rw [hf_eq, hv_eq]
    exact hasDerivAt_fin_sum fun i ↦ (hi i).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma continuousOn_finset_sum_real {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} {U : Set X}
    (hf : ∀ a ∈ s, ContinuousOn (f a) U) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ by simp
  | insert a s ha ih =>
    have hhead := hf a (Finset.mem_insert_self a s)
    have htail := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact (hhead.add htail).congr fun x _ ↦ Finset.sum_insert ha

/-- Modified Fenichel–Schur normal form data on $(x, y) \in \mathbb{R}^{N_x} \times
\mathbb{R}^{N_y}$ governing $\frac{dy}{dt} = T(x) y + B(x, y, \epsilon)(y, y) +
\epsilon C(x, y, \epsilon) y$ and $\frac{dx}{dt} = \epsilon g(x, y, \epsilon)$. -/
structure SchurNormalFormData (Nx Ny : ℕ) where
  /-- State-dependent Hurwitz real Schur matrix $T(x) \in \mathbb{R}^{N_y \times N_y}$. -/
  T : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ
  /-- State- and parameter-dependent continuous bilinear map $B(x, y, \epsilon)$. -/
  B : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
    (EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
      EuclideanSpace ℝ (Fin Ny))
  /-- State- and parameter-dependent linear remainder matrix $C(x, y, \epsilon)$. -/
  C : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ → Matrix (Fin Ny) (Fin Ny) ℝ
  /-- Slow drift field $g(x, y, \epsilon) \in \mathbb{R}^{N_x}$. -/
  g : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ → EuclideanSpace ℝ (Fin Nx)

/-- Fast right-hand side $T(x) y + B(x, y, \epsilon)(y, y) + \epsilon C(x, y, \epsilon) y$ of
`SchurNormalFormData`. -/
def SchurNormalFormData.fastRHS {Nx Ny : ℕ} (snf : SchurNormalFormData Nx Ny)
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin Ny) :=
  WithLp.toLp 2 (snf.T x *ᵥ y.ofLp) + snf.B x y ε y y +
    ε • WithLp.toLp 2 (snf.C x y ε *ᵥ y.ofLp)

/-- Fast-timescale trajectory predicate for `SchurNormalFormData`. -/
def SchurNormalFormData.IsFastTrajectory {Nx Ny : ℕ} (snf : SchurNormalFormData Nx Ny) (ε : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (y : ℝ → EuclideanSpace ℝ (Fin Ny))
    (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivAt x (ε • snf.g (x t) (y t) ε) t ∧
    HasDerivAt y (snf.fastRHS (x t) (y t) ε) t

/-- **Modified Fenichel–Schur Normal Form Transformation (Sharp Smooth-Factor Form)**: given
$C^{r+1}$ Fenichel normal form data $(A, \tilde{g})$ on $V_x \times B(0, \Delta) \times B(0,
\epsilon_0)$ whose linearization $A(\tilde{x}, 0, 0)$ is Hurwitz stable and admits a $C^{r+1}$
orthogonal real Schur factor $Q : V_x \to O(N_y)$, the orthogonal fast-coordinate rotation
$\hat{y} = Q(\tilde{x})^{\mathsf{T}} \tilde{y}$ yields $C^r$ `SchurNormalFormData` $(T, \tilde{B},
\tilde{C}, \hat{g})$ with $T(x)$ Hurwitz stable and in `Matrix.IsRealSchurForm` for all $x \in V_x$
that conjugates `fnf.IsFastTrajectory` to `snf.IsFastTrajectory`. -/
theorem exists_schurNormalForm_of_smoothSchurFactor {Nx Ny r : ℕ}
    {Vx : Set (EuclideanSpace ℝ (Fin Nx))} (hVx : IsOpen Vx)
    {Δ ε₀ : ℝ} (hΔ : 0 < Δ) (hε₀ : 0 < ε₀)
    (fnf : FenichelNormalFormData Nx Ny)
    (hA_cd : ∀ i j : Fin Ny, ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        fnf.A q.1 q.2.1 q.2.2 i j)
      (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀))
    (hg_cd : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        fnf.gTilde q.1 q.2.1 q.2.2)
      (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀))
    (hA_hurw : ∀ x ∈ Vx, (fnf.A x 0 0).IsHurwitzStable)
    {Q : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ}
    (hQ_orth : ∀ x ∈ Vx, Q x ∈ Matrix.orthogonalGroup (Fin Ny) ℝ)
    (hQ_cd : ∀ i j : Fin Ny, ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ Q x i j) Vx)
    (hT_schur : ∀ x ∈ Vx, ((Q x)ᵀ * fnf.A x 0 0 * Q x).IsRealSchurForm) :
    ∃ snf : SchurNormalFormData Nx Ny,
      (∀ x ∈ Vx, (snf.T x).IsRealSchurForm ∧ (snf.T x).IsHurwitzStable) ∧
      (∀ i j : Fin Ny, ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) (fun x ↦ snf.T x i j) Vx) ∧
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          snf.B q.1 q.2.1 q.2.2)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀) ∧
      (∀ i j : Fin Ny, ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          snf.C q.1 q.2.1 q.2.2 i j)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀)) ∧
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          snf.g q.1 q.2.1 q.2.2)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀) ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (yT : ℝ → EuclideanSpace ℝ (Fin Ny)) (S : Set ℝ),
          (∀ t ∈ S, x t ∈ Vx ∧ yT t ∈ Metric.ball 0 Δ) →
          (fnf.IsFastTrajectory ε x yT S ↔
            snf.IsFastTrajectory ε x (fun t ↦ WithLp.toLp 2 ((Q (x t))ᵀ *ᵥ (yT t).ofLp)) S) := by
  obtain ⟨B₀, C₀, hB₀_cd, hC₀_cd, htaylor⟩ :=
    taylorExpansion_fenichel_matrix hVx hΔ hε₀ hA_cd
  let Udom := Vx ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ ×ˢ Metric.ball (0 : ℝ) ε₀
  have hQ_norm_pres : ∀ x ∈ Vx, ∀ y : EuclideanSpace ℝ (Fin Ny),
      ‖(WithLp.toLp 2 (Q x *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny))‖ = ‖y‖ := by
    intro x hx y
    have hQtQ : (Q x)ᵀ * Q x = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hQ_orth x hx)
    have hsq : ‖(WithLp.toLp 2 (Q x *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny))‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change dotProduct (Q x *ᵥ y.ofLp) (Q x *ᵥ y.ofLp) = dotProduct y.ofLp y.ofLp
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQtQ, one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let matToCLM : Matrix (Fin Ny) (Fin Ny) ℝ →
      (EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Ny)) :=
    fun M ↦ ∑ i : Fin Ny, ∑ j : Fin Ny,
      M i j • (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hmatToCLM_apply : ∀ (M : Matrix (Fin Ny) (Fin Ny) ℝ) (v : EuclideanSpace ℝ (Fin Ny)),
      matToCLM M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by
    intro M v
    ext i
    simp only [matToCLM, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.proj, mul_comm]
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun j _ ↦ by
        have h0 : (EuclideanSpace.single i' (1 : ℝ)).ofLp i = 0 := by simp [hi'.symm]
        rw [h0, mul_zero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hQclm_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ matToCLM (Q x)) Vx :=
    ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
      (hQ_cd i j).smul contDiffOn_const
  have hQtclm_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ matToCLM (Q x)ᵀ) Vx :=
    ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
      (hQ_cd j i).smul contDiffOn_const
  let rotMap : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ →
      EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ :=
    fun q ↦ (q.1, matToCLM (Q q.1) q.2.1, q.2.2)
  have hrot_cd : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) rotMap Udom := by
    have hQ_q : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ matToCLM (Q q.1))
        Udom :=
      (hQclm_cd.of_le (by norm_cast; omega)).comp contDiffOn_fst (fun _ hq ↦ And.left hq)
    exact contDiffOn_fst.prodMk
      ((hQ_q.clm_apply (contDiff_fst.comp contDiff_snd |>.of_le le_top).contDiffOn).prodMk
        (contDiff_snd.comp contDiff_snd |>.of_le le_top).contDiffOn)
  have hrot_maps : MapsTo rotMap Udom Udom := by
    rintro ⟨x, yH, ε⟩ ⟨hx, hyH, hε⟩
    refine ⟨hx, ?_, hε⟩
    rw [Metric.mem_ball, dist_zero_right] at hyH ⊢
    dsimp only [rotMap]
    rw [hmatToCLM_apply, hQ_norm_pres x hx yH]
    exact hyH
  let Tmat : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ :=
    fun x ↦ (Q x)ᵀ * fnf.A x 0 0 * Q x
  let gHat : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
      EuclideanSpace ℝ (Fin Nx) :=
    fun x yH ε ↦ fnf.gTilde x (matToCLM (Q x) yH) ε
  let BHat : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
      (EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
        EuclideanSpace ℝ (Fin Ny)) :=
    fun x yH ε ↦
      ∑ a : Fin Ny, ∑ b : Fin Ny, ∑ c : Fin Ny,
        (EuclideanSpace.proj a (B₀ x (matToCLM (Q x) yH) ε
          (matToCLM (Q x) (EuclideanSpace.single b 1))
          (matToCLM (Q x) (EuclideanSpace.single c 1)))) •
        ContinuousLinearMap.smulRight (EuclideanSpace.proj b)
          (ContinuousLinearMap.smulRight (EuclideanSpace.proj c)
            (matToCLM (Q x)ᵀ (EuclideanSpace.single a 1)))
  let dQtEntry (i j : Fin Ny) (x : EuclideanSpace ℝ (Fin Nx)) :
      EuclideanSpace ℝ (Fin Nx) →L[ℝ] ℝ :=
    fderiv ℝ (fun x' ↦ Q x' j i) x
  have hdQt_cd : ∀ i j : Fin Ny,
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) (dQtEntry i j) Vx := by
    intro i j
    exact ((hQ_cd j i).fderivWithin hVx.uniqueDiffOn (m := (r : ℕ∞)) (by norm_cast)).congr
      fun x hx ↦ (fderivWithin_of_isOpen hVx hx).symm
  let CHat : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
      Matrix (Fin Ny) (Fin Ny) ℝ :=
    fun x yH ε ↦
      (Q x)ᵀ * C₀ x (matToCLM (Q x) yH) ε * Q x +
        (Matrix.of fun i k ↦ dQtEntry i k x (gHat x yH ε)) * Q x
  let snf : SchurNormalFormData Nx Ny := ⟨Tmat, BHat, CHat, gHat⟩
  refine ⟨snf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hT_schur x hx, ?_⟩
    have hQ_mul : Q x * (Q x)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp (hQ_orth x hx)
    have hchar : (Tmat x).charpoly = (fnf.A x 0 0).charpoly := by
      dsimp [Tmat]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_mul, Matrix.one_mul]
    rw [Matrix.isHurwitzStable_iff, hchar, ← Matrix.isHurwitzStable_iff]
    exact hA_hurw x hx
  · intro i j
    have hA0_cd : ∀ a b : Fin Ny,
        ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) (fun x ↦ fnf.A x 0 0 a b) Vx := by
      intro a b
      have hinj : ContDiff ℝ ⊤
          (fun x : EuclideanSpace ℝ (Fin Nx) ↦
            (x, (0 : EuclideanSpace ℝ (Fin Ny)), (0 : ℝ))) :=
        contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
      exact ((hA_cd a b).of_le (by norm_cast; omega)).comp (hinj.of_le le_top).contDiffOn
        (fun x hx ↦ ⟨hx, Metric.mem_ball_self hΔ, Metric.mem_ball_self hε₀⟩)
    have hQr : ∀ a b : Fin Ny, ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) (fun x ↦ Q x a b) Vx :=
      fun a b ↦ (hQ_cd a b).of_le (by norm_cast; omega)
    dsimp [snf, Tmat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _ ↦
      (ContDiffOn.sum fun l _ ↦ (hQr l i).mul (hA0_cd l k)).mul (hQr k j)
  · dsimp [snf, BHat]
    have hB₀_rot : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          B₀ q.1 (matToCLM (Q q.1) q.2.1) q.2.2) Udom :=
      hB₀_cd.comp hrot_cd hrot_maps
    have hQ_q : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ matToCLM (Q q.1))
        Udom :=
      (hQclm_cd.of_le (by norm_cast; omega)).comp contDiffOn_fst (fun _ hq ↦ And.left hq)
    have hQt_q : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ matToCLM (Q q.1)ᵀ)
        Udom :=
      (hQtclm_cd.of_le (by norm_cast; omega)).comp contDiffOn_fst (fun _ hq ↦ And.left hq)
    refine ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ContDiffOn.sum fun c _ ↦ ?_
    have hcoef : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          EuclideanSpace.proj a (B₀ q.1 (matToCLM (Q q.1) q.2.1) q.2.2
            (matToCLM (Q q.1) (EuclideanSpace.single b 1))
            (matToCLM (Q q.1) (EuclideanSpace.single c 1)))) Udom := by
      have h1 := hB₀_rot.clm_apply
        (hQ_q.clm_apply (contDiffOn_const (c := EuclideanSpace.single b (1 : ℝ))))
      have h2 := h1.clm_apply
        (hQ_q.clm_apply (contDiffOn_const (c := EuclideanSpace.single c (1 : ℝ))))
      exact (EuclideanSpace.proj a).contDiff.contDiffOn.comp h2 (mapsTo_univ _ _)
    let mkBilLM : EuclideanSpace ℝ (Fin Ny) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
          EuclideanSpace ℝ (Fin Ny)) :=
      { toFun := fun w ↦
          ContinuousLinearMap.smulRight (EuclideanSpace.proj b)
            (ContinuousLinearMap.smulRight (EuclideanSpace.proj c) w)
        map_add' := fun w₁ w₂ ↦ by
          ext u v k
          simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
            WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        map_smul' := fun s w ↦ by
          ext u v k
          simp only [smul_apply, ContinuousLinearMap.smulRight_apply, RingHom.id_apply,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          ring }
    let mkBil := mkBilLM.toContinuousLinearMap
    have hvec : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          mkBil (matToCLM (Q q.1)ᵀ (EuclideanSpace.single a 1))) Udom :=
      mkBil.contDiff.contDiffOn.comp
        (hQt_q.clm_apply (contDiffOn_const (c := EuclideanSpace.single a (1 : ℝ))))
        (mapsTo_univ _ _)
    exact hcoef.smul hvec
  · intro i j
    have hQr : ∀ a b : Fin Ny,
        ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
          (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ Q q.1 a b) Udom :=
      fun a b ↦ ((hQ_cd a b).of_le (by norm_cast; omega)).comp contDiffOn_fst
        (fun _ hq ↦ And.left hq)
    have hC_rot : ∀ a b : Fin Ny,
        ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
          (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
            C₀ q.1 (matToCLM (Q q.1) q.2.1) q.2.2 a b) Udom :=
      fun a b ↦ (hC₀_cd a b).comp hrot_cd hrot_maps
    have hgHat_cd : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          gHat q.1 q.2.1 q.2.2) Udom :=
      hg_cd.comp hrot_cd hrot_maps
    dsimp [snf, CHat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    refine (ContDiffOn.sum fun k _ ↦
      (ContDiffOn.sum fun l _ ↦ (hQr l i).mul (hC_rot l k)).mul (hQr k j)).add ?_
    refine ContDiffOn.sum fun k _ ↦ ?_
    have hd_q : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          dQtEntry i k q.1 (gHat q.1 q.2.1 q.2.2)) Udom :=
      ((hdQt_cd i k).comp contDiffOn_fst (fun _ hq ↦ And.left hq)).clm_apply hgHat_cd
    exact hd_q.mul (hQr k j)
  · exact hg_cd.comp hrot_cd hrot_maps
  · intro ε hε x yT S hmem
    let yH : ℝ → EuclideanSpace ℝ (Fin Ny) := fun t ↦ WithLp.toLp 2 ((Q (x t))ᵀ *ᵥ (yT t).ofLp)
    have hrec : ∀ t ∈ S, matToCLM (Q (x t)) (yH t) = yT t := by
      intro t ht
      have hQQt : Q (x t) * (Q (x t))ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff _ _).mp (hQ_orth (x t) (hmem t ht).1)
      rw [hmatToCLM_apply]
      ext i
      simp [yH, mulVec_mulVec, hQQt]
    have hRHS_eq : ∀ t ∈ S,
        snf.fastRHS (x t) (yH t) ε =
          WithLp.toLp 2 ((Q (x t))ᵀ *ᵥ (fnf.A (x t) (yT t) ε *ᵥ (yT t).ofLp)) +
            ε • WithLp.toLp 2 (fun i ↦ ∑ k : Fin Ny,
              dQtEntry i k (x t) (fnf.gTilde (x t) (yT t) ε) * (yT t).ofLp k) := by
      intro t ht
      obtain ⟨hx_t, hy_t⟩ := hmem t ht
      have hQQt : Q (x t) * (Q (x t))ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff _ _).mp (hQ_orth (x t) hx_t)
      have hQyH : Q (x t) *ᵥ (yH t).ofLp = (yT t).ofLp := by
        simp [yH, mulVec_mulVec, hQQt]
      have htay := htaylor (x t) hx_t (yT t) hy_t ε hε
      have hQt_tay : WithLp.toLp 2 ((Q (x t))ᵀ *ᵥ (fnf.A (x t) (yT t) ε *ᵥ (yT t).ofLp)) =
          WithLp.toLp 2 ((Q (x t))ᵀ *ᵥ (fnf.A (x t) 0 0 *ᵥ (yT t).ofLp)) +
            matToCLM (Q (x t))ᵀ (B₀ (x t) (yT t) ε (yT t) (yT t)) +
            ε • WithLp.toLp 2 ((Q (x t))ᵀ *ᵥ (C₀ (x t) (yT t) ε *ᵥ (yT t).ofLp)) := by
        have h := congrArg (matToCLM (Q (x t))ᵀ) htay
        rw [map_add, map_add, map_smul] at h
        conv at h => lhs; rw [hmatToCLM_apply]
        conv at h => rhs; arg 1; arg 1; rw [hmatToCLM_apply]
        conv at h => rhs; arg 2; arg 2; rw [hmatToCLM_apply]
        exact h
      have hT_term : WithLp.toLp 2 ((Q (x t))ᵀ *ᵥ (fnf.A (x t) 0 0 *ᵥ (yT t).ofLp)) =
          WithLp.toLp 2 (Tmat (x t) *ᵥ (yH t).ofLp) := by
        congr 1
        dsimp only [Tmat, yH]
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQQt, Matrix.mul_one]
      have hB_term : matToCLM (Q (x t))ᵀ (B₀ (x t) (yT t) ε (yT t) (yT t)) =
          BHat (x t) (yH t) ε (yH t) (yH t) := by
        have hyH_sum : yH t = ∑ b : Fin Ny,
            (EuclideanSpace.proj b (yH t)) • EuclideanSpace.single b (1 : ℝ) := by
          ext l; simp [EuclideanSpace.proj, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
        have hw_sum : ∀ w : EuclideanSpace ℝ (Fin Ny),
            w = ∑ a : Fin Ny, (EuclideanSpace.proj a w) • EuclideanSpace.single a (1 : ℝ) := by
          intro w; ext l
          simp [EuclideanSpace.proj, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
        let Bcur := B₀ (x t) (matToCLM (Q (x t)) (yH t)) ε
        rw [← hrec t ht]
        change matToCLM (Q (x t))ᵀ (Bcur (matToCLM (Q (x t)) (yH t))
          (matToCLM (Q (x t)) (yH t))) = _
        have hQu : matToCLM (Q (x t)) (yH t) =
            ∑ b : Fin Ny, EuclideanSpace.proj b (yH t) •
              matToCLM (Q (x t)) (EuclideanSpace.single b 1) := by
          conv_lhs => rw [hyH_sum]
          rw [map_sum]
          exact Finset.sum_congr rfl fun b _ ↦ map_smul _ _ _
        have h1 : Bcur (matToCLM (Q (x t)) (yH t)) (matToCLM (Q (x t)) (yH t)) =
            ∑ b : Fin Ny, ∑ c : Fin Ny,
              (EuclideanSpace.proj b (yH t) * EuclideanSpace.proj c (yH t)) •
                Bcur (matToCLM (Q (x t)) (EuclideanSpace.single b 1))
                  (matToCLM (Q (x t)) (EuclideanSpace.single c 1)) := by
          rw [hQu]
          conv_lhs => arg 1; rw [map_sum]
          rw [sum_apply]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_smul, smul_smul]
        rw [h1, map_sum]
        have hcel : ∀ b c : Fin Ny,
            matToCLM (Q (x t))ᵀ
              ((EuclideanSpace.proj b (yH t) * EuclideanSpace.proj c (yH t)) •
                Bcur (matToCLM (Q (x t)) (EuclideanSpace.single b 1))
                  (matToCLM (Q (x t)) (EuclideanSpace.single c 1))) =
            ∑ a : Fin Ny,
              (EuclideanSpace.proj a
                (Bcur (matToCLM (Q (x t)) (EuclideanSpace.single b 1))
                  (matToCLM (Q (x t)) (EuclideanSpace.single c 1)))) •
                (EuclideanSpace.proj b (yH t) •
                  (EuclideanSpace.proj c (yH t) •
                    matToCLM (Q (x t))ᵀ (EuclideanSpace.single a 1))) := by
          intro b c
          rw [map_smul]
          conv_lhs =>
            rw [hw_sum (Bcur (matToCLM (Q (x t)) (EuclideanSpace.single b 1))
              (matToCLM (Q (x t)) (EuclideanSpace.single c 1))), map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_smul, smul_smul, smul_smul, smul_smul]
          congr 1; ring
        have h2 : (∑ b : Fin Ny, matToCLM (Q (x t))ᵀ (∑ c : Fin Ny,
              (EuclideanSpace.proj b (yH t) * EuclideanSpace.proj c (yH t)) •
                Bcur (matToCLM (Q (x t)) (EuclideanSpace.single b 1))
                  (matToCLM (Q (x t)) (EuclideanSpace.single c 1)))) =
            ∑ b : Fin Ny, ∑ c : Fin Ny, ∑ a : Fin Ny,
              (EuclideanSpace.proj a
                (Bcur (matToCLM (Q (x t)) (EuclideanSpace.single b 1))
                  (matToCLM (Q (x t)) (EuclideanSpace.single c 1)))) •
                (EuclideanSpace.proj b (yH t) •
                  (EuclideanSpace.proj c (yH t) •
                    matToCLM (Q (x t))ᵀ (EuclideanSpace.single a 1))) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_sum]
          exact Finset.sum_congr rfl fun c _ ↦ hcel b c
        rw [h2]
        dsimp only [BHat]
        simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      have hC_term : WithLp.toLp 2 (CHat (x t) (yH t) ε *ᵥ (yH t).ofLp) =
          WithLp.toLp 2 ((Q (x t))ᵀ *ᵥ (C₀ (x t) (yT t) ε *ᵥ (yT t).ofLp)) +
            WithLp.toLp 2 (fun i ↦ ∑ k : Fin Ny,
              dQtEntry i k (x t) (fnf.gTilde (x t) (yT t) ε) * (yT t).ofLp k) := by
        have hg_eq : gHat (x t) (yH t) ε = fnf.gTilde (x t) (yT t) ε := by
          dsimp only [gHat]; rw [hrec t ht]
        dsimp only [CHat]
        rw [hrec t ht, hg_eq, add_mulVec, WithLp.toLp_add]
        congr 2
        · rw [← mulVec_mulVec, hQyH, ← mulVec_mulVec]
        · rw [← mulVec_mulVec, hQyH]
          ext i; simp [mulVec, dotProduct]
      dsimp only [SchurNormalFormData.fastRHS, snf]
      rw [← hT_term, ← hB_term, hC_term, smul_add, ← add_assoc, ← hQt_tay]
    constructor
    · intro hfnf t ht
      obtain ⟨hx_t, _⟩ := hmem t ht
      obtain ⟨hx_d, hyT_d⟩ := hfnf t ht
      refine ⟨?_, ?_⟩
      · change HasDerivAt x (ε • gHat (x t) (yH t) ε) t
        dsimp only [gHat]; rw [hrec t ht]; exact hx_d
      · change HasDerivAt yH (snf.fastRHS (x t) (yH t) ε) t
        rw [hRHS_eq t ht, hasDerivAt_euclideanSpace_iff]; intro i
        have hcoord_eq : (fun s ↦ (yH s).ofLp i) =
            fun s ↦ ∑ k : Fin Ny, Q (x s) k i * (yT s).ofLp k := by
          ext s; simp [yH, mulVec, dotProduct]
        rw [hcoord_eq]
        have hsum_d : HasDerivAt (fun s ↦ ∑ k : Fin Ny, Q (x s) k i * (yT s).ofLp k)
            (∑ k : Fin Ny, (dQtEntry i k (x t) (ε • fnf.gTilde (x t) (yT t) ε) * (yT t).ofLp k +
              Q (x t) k i * (fnf.A (x t) (yT t) ε *ᵥ (yT t).ofLp) k)) t :=
          hasDerivAt_fin_sum fun k ↦
            ((((hQ_cd k i).contDiffAt (hVx.mem_nhds hx_t)).differentiableAt
              (by positivity)).hasFDerivAt.comp_hasDerivAt t hx_d).mul
              ((hasDerivAt_euclideanSpace_iff.mp hyT_d) k)
        refine hsum_d.congr_deriv ?_
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply, map_smul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    · intro hsnf t ht
      obtain ⟨hx_t, _⟩ := hmem t ht
      obtain ⟨hx_d, hyH_d⟩ := hsnf t ht
      have hQQt : Q (x t) * (Q (x t))ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff _ _).mp (hQ_orth (x t) hx_t)
      have hg_eq : gHat (x t) (yH t) ε = fnf.gTilde (x t) (yT t) ε := by
        dsimp only [gHat]; rw [hrec t ht]
      change HasDerivAt x (ε • gHat (x t) (yH t) ε) t at hx_d; rw [hg_eq] at hx_d
      refine ⟨hx_d, ?_⟩
      change HasDerivAt yH (snf.fastRHS (x t) (yH t) ε) t at hyH_d; rw [hRHS_eq t ht] at hyH_d
      have hev_Vx : ∀ᶠ s in 𝓝 t, x s ∈ Vx :=
        hx_d.continuousAt.preimage_mem_nhds (hVx.mem_nhds hx_t)
      have hev_rec : (fun s ↦ WithLp.toLp 2 (Q (x s) *ᵥ (yH s).ofLp)) =ᶠ[𝓝 t] yT := by
        filter_upwards [hev_Vx] with s hs
        have hQQt_s := (Matrix.mem_orthogonalGroup_iff _ _).mp (hQ_orth (x s) hs)
        ext i; simp [yH, mulVec_mulVec, hQQt_s]
      have hdQ : ∀ a b : Fin Ny, HasDerivAt (fun s ↦ Q (x s) a b)
          (dQtEntry b a (x t) (ε • fnf.gTilde (x t) (yT t) ε)) t := fun a b ↦
        (((hQ_cd a b).contDiffAt (hVx.mem_nhds hx_t)).differentiableAt
          (by positivity)).hasFDerivAt.comp_hasDerivAt t hx_d
      have horth_deriv : ∀ i k : Fin Ny, ∑ j : Fin Ny,
          (dQtEntry j i (x t) (ε • fnf.gTilde (x t) (yT t) ε) * Q (x t) k j +
            Q (x t) i j * dQtEntry j k (x t) (ε • fnf.gTilde (x t) (yT t) ε)) = 0 := by
        intro i k
        have hprod_d := hasDerivAt_fin_sum fun j ↦ (hdQ i j).mul (hdQ k j)
        have hev_const : (fun s ↦ ∑ j : Fin Ny, Q (x s) i j * Q (x s) k j) =ᶠ[𝓝 t]
            fun _ ↦ ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) i k) := by
          filter_upwards [hev_Vx] with s hs
          simpa [Matrix.mul_apply] using congrFun (congrFun
            ((Matrix.mem_orthogonalGroup_iff _ _).mp (hQ_orth (x s) hs)) i) k
        exact hprod_d.unique ((hasDerivAt_const t _).congr_of_eventuallyEq hev_const)
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev_rec.symm
      rw [hasDerivAt_euclideanSpace_iff]; intro i
      have hcoord : (fun s ↦ (WithLp.toLp 2 (Q (x s) *ᵥ (yH s).ofLp) :
          EuclideanSpace ℝ (Fin Ny)).ofLp i) =
          fun s ↦ ∑ j : Fin Ny, Q (x s) i j * (yH s).ofLp j := by
        ext s; simp [mulVec, dotProduct]
      rw [hcoord]
      refine (hasDerivAt_fin_sum fun j ↦
        (hdQ i j).mul ((hasDerivAt_euclideanSpace_iff.mp hyH_d) j)).congr_deriv ?_
      have hlin_part : (∑ j : Fin Ny,
          Q (x t) i j * ((Q (x t))ᵀ *ᵥ (fnf.A (x t) (yT t) ε *ᵥ (yT t).ofLp)) j) =
          (fnf.A (x t) (yT t) ε *ᵥ (yT t).ofLp) i := by
        have h := congrFun (show Q (x t) *ᵥ ((Q (x t))ᵀ *ᵥ
          (fnf.A (x t) (yT t) ε *ᵥ (yT t).ofLp)) = fnf.A (x t) (yT t) ε *ᵥ (yT t).ofLp by
            rw [mulVec_mulVec, hQQt, one_mulVec]) i
        simpa [mulVec, dotProduct] using h
      have hcancel : (∑ j : Fin Ny,
          (dQtEntry j i (x t) (ε • fnf.gTilde (x t) (yT t) ε) * (yH t).ofLp j +
            Q (x t) i j * (ε * ∑ k : Fin Ny,
              dQtEntry j k (x t) (fnf.gTilde (x t) (yT t) ε) * (yT t).ofLp k))) = 0 := by
        have hyH_j : ∀ j : Fin Ny, (yH t).ofLp j = ∑ k : Fin Ny, Q (x t) k j * (yT t).ofLp k :=
          fun j ↦ by simp [yH, mulVec, dotProduct]
        simp_rw [hyH_j, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hterm_k : (∑ j : Fin Ny,
            (ε * dQtEntry j i (x t) (fnf.gTilde (x t) (yT t) ε) * (Q (x t) k j * (yT t).ofLp k) +
              Q (x t) i j * (ε * (dQtEntry j k (x t) (fnf.gTilde (x t) (yT t) ε) *
                (yT t).ofLp k)))) =
            (yT t).ofLp k * ∑ j : Fin Ny,
              (dQtEntry j i (x t) (ε • fnf.gTilde (x t) (yT t) ε) * Q (x t) k j +
                Q (x t) i j * dQtEntry j k (x t) (ε • fnf.gTilde (x t) (yT t) ε)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_smul, smul_eq_mul]; ring
        rw [hterm_k, horth_deriv i k, mul_zero]
      have hsplit : (∑ j : Fin Ny,
          (dQtEntry j i (x t) (ε • fnf.gTilde (x t) (yT t) ε) * (yH t).ofLp j +
            Q (x t) i j * ((Q (x t))ᵀ *ᵥ (fnf.A (x t) (yT t) ε *ᵥ (yT t).ofLp) +
              ε • fun r ↦ ∑ k : Fin Ny,
                dQtEntry r k (x t) (fnf.gTilde (x t) (yT t) ε) * (yT t).ofLp k) j)) =
          (∑ j : Fin Ny, Q (x t) i j * ((Q (x t))ᵀ *ᵥ (fnf.A (x t) (yT t) ε *ᵥ (yT t).ofLp)) j) +
          (∑ j : Fin Ny, (dQtEntry j i (x t) (ε • fnf.gTilde (x t) (yT t) ε) * (yH t).ofLp j +
            Q (x t) i j * (ε * ∑ k : Fin Ny,
              dQtEntry j k (x t) (fnf.gTilde (x t) (yT t) ε) * (yT t).ofLp k))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      dsimp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp]
      rw [hsplit, hlin_part, hcancel, add_zero]

/-- **Unconditional Low-Dimensional Specialization ($N_y \le 2$)**: when the fast dimension
satisfies $N_y \le 2$, every matrix is already in `Matrix.IsRealSchurForm` (`Q(x) = 1`), so
`exists_schurNormalForm_of_smoothSchurFactor` holds unconditionally without any extra smooth-factor
assumption. -/
theorem exists_schurNormalForm_of_le_two {Nx Ny r : ℕ} (hNy : Ny ≤ 2)
    {Vx : Set (EuclideanSpace ℝ (Fin Nx))} (hVx : IsOpen Vx)
    {Δ ε₀ : ℝ} (hΔ : 0 < Δ) (hε₀ : 0 < ε₀)
    (fnf : FenichelNormalFormData Nx Ny)
    (hA_cd : ∀ i j : Fin Ny, ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        fnf.A q.1 q.2.1 q.2.2 i j)
      (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀))
    (hg_cd : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        fnf.gTilde q.1 q.2.1 q.2.2)
      (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀))
    (hA_hurw : ∀ x ∈ Vx, (fnf.A x 0 0).IsHurwitzStable) :
    ∃ snf : SchurNormalFormData Nx Ny,
      (∀ x ∈ Vx, (snf.T x).IsRealSchurForm ∧ (snf.T x).IsHurwitzStable) ∧
      (∀ i j : Fin Ny, ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) (fun x ↦ snf.T x i j) Vx) ∧
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          snf.B q.1 q.2.1 q.2.2)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀) ∧
      (∀ i j : Fin Ny, ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          snf.C q.1 q.2.1 q.2.2 i j)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀)) ∧
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          snf.g q.1 q.2.1 q.2.2)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀) ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (yT : ℝ → EuclideanSpace ℝ (Fin Ny)) (S : Set ℝ),
          (∀ t ∈ S, x t ∈ Vx ∧ yT t ∈ Metric.ball 0 Δ) →
          (fnf.IsFastTrajectory ε x yT S ↔ snf.IsFastTrajectory ε x yT S) := by
  have hcan : ∀ M : Matrix (Fin Ny) (Fin Ny) ℝ, M.IsRealSchurForm := by
    intro M
    refine (Matrix.isCanonicalRealSchurForm_iff.mpr fun i j hlt ↦ ?_).isRealSchurForm
    rw [Fin.lt_def, Matrix.schurPairBlock_val, Matrix.schurPairBlock_val] at hlt
    omega
  obtain ⟨snf, h1, h2, h3, h4, h5, h6⟩ :=
    exists_schurNormalForm_of_smoothSchurFactor hVx hΔ hε₀ fnf hA_cd hg_cd hA_hurw
      (Q := fun _ ↦ 1) (fun _ _ ↦ Submonoid.one_mem _) (fun _ _ ↦ contDiffOn_const)
      (fun x _ ↦ by simpa using hcan (fnf.A x 0 0))
  refine ⟨snf, h1, h2, h3, h4, h5, fun ε hε x yT S hmem ↦ ?_⟩
  simpa using h6 ε hε x yT S hmem

/-- **Unconditional Constant-Linearization Specialization**: whenever $A(\tilde{x}, 0, 0) = A_0$ is
independent of $\tilde{x}$ on $V_x$, `Matrix.exists_canonicalRealSchurForm A₀` supplies a constant
orthogonal Schur factor $Q_0 \in O(N_y)$, so `exists_schurNormalForm_of_smoothSchurFactor` holds
unconditionally. -/
theorem exists_schurNormalForm_of_const_fastLinearization {Nx Ny r : ℕ}
    {Vx : Set (EuclideanSpace ℝ (Fin Nx))} (hVx : IsOpen Vx)
    {Δ ε₀ : ℝ} (hΔ : 0 < Δ) (hε₀ : 0 < ε₀)
    (fnf : FenichelNormalFormData Nx Ny)
    (A₀ : Matrix (Fin Ny) (Fin Ny) ℝ) (hA₀_hurw : A₀.IsHurwitzStable)
    (hA₀_eq : ∀ x ∈ Vx, fnf.A x 0 0 = A₀)
    (hA_cd : ∀ i j : Fin Ny, ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        fnf.A q.1 q.2.1 q.2.2 i j)
      (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀))
    (hg_cd : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        fnf.gTilde q.1 q.2.1 q.2.2)
      (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀)) :
    ∃ (Q₀ : Matrix (Fin Ny) (Fin Ny) ℝ) (snf : SchurNormalFormData Nx Ny),
      Q₀ ∈ Matrix.orthogonalGroup (Fin Ny) ℝ ∧
      (∀ x ∈ Vx, (snf.T x).IsRealSchurForm ∧ (snf.T x).IsHurwitzStable) ∧
      (∀ i j : Fin Ny, ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) (fun x ↦ snf.T x i j) Vx) ∧
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          snf.B q.1 q.2.1 q.2.2)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀) ∧
      (∀ i j : Fin Ny, ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          snf.C q.1 q.2.1 q.2.2 i j)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀)) ∧
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          snf.g q.1 q.2.1 q.2.2)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀) ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (yT : ℝ → EuclideanSpace ℝ (Fin Ny)) (S : Set ℝ),
          (∀ t ∈ S, x t ∈ Vx ∧ yT t ∈ Metric.ball 0 Δ) →
          (fnf.IsFastTrajectory ε x yT S ↔
            snf.IsFastTrajectory ε x (fun t ↦ WithLp.toLp 2 (Q₀ᵀ *ᵥ (yT t).ofLp)) S) := by
  obtain ⟨Q₀, hQ₀, _, hT₀_can, -, -⟩ := Matrix.exists_canonicalRealSchurForm A₀
  obtain ⟨snf, h1, h2, h3, h4, h5, h6⟩ :=
    exists_schurNormalForm_of_smoothSchurFactor hVx hΔ hε₀ fnf hA_cd hg_cd
      (fun x hx ↦ hA₀_eq x hx ▸ hA₀_hurw) (Q := fun _ ↦ Q₀)
      (fun _ _ ↦ hQ₀) (fun _ _ ↦ contDiffOn_const)
      (fun x hx ↦ by rw [hA₀_eq x hx]; exact hT₀_can.isRealSchurForm)
  exact ⟨Q₀, snf, hQ₀, h1, h2, h3, h4, h5, h6⟩

/-- $C^\infty$ Hurwitz $3 \times 3$ matrix family $A_0(x) =
\begin{psmallmatrix} -2 & 1 & 0 \\ 0 & -2 & 1 \\ x/(1+x^2) & 0 & -2 \end{psmallmatrix}$ whose
unique real eigenvalue $-2 + (x/(1+x^2))^{1/3}$ has infinite slope at $x = 0$. -/
noncomputable def nonsmoothSchurCounterexampleMatrix (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-2, 1, 0], ![0, -2, 1], ![x / (1 + x ^ 2), 0, -2]]

/-- **Counterexample to Unconditional Smooth Real Schur Diagonalization ($N_y = 3$)**:
`nonsmoothSchurCounterexampleMatrix` is $C^\infty$ and Hurwitz stable for every $x \in \mathbb{R}$,
yet for any $C^1$ slow-coordinate map $\phi_{\mathrm{inv}} : \mathbb{R} \to \mathbb{R}$ with
$\phi_{\mathrm{inv}}(z_0) = 0$ and $\phi_{\mathrm{inv}}'(z_0) \neq 0$, there is NO family
$T : \mathbb{R} \to \mathrm{Matrix}\,(\mathrm{Fin}\,3)\,(\mathrm{Fin}\,3)\,\mathbb{R}$ in
`Matrix.IsRealSchurForm` conjugate to $A_0(\phi_{\mathrm{inv}}(z))$ whose diagonal entries
$T_{0,0}$ and $T_{2,2}$ are differentiable at $z_0$. -/
theorem erratum_thm_fsnn_nonsmooth_schur_fin3 :
    (∀ i j : Fin 3, ContDiff ℝ ⊤ (fun x ↦ nonsmoothSchurCounterexampleMatrix x i j)) ∧
    (∀ x : ℝ, (nonsmoothSchurCounterexampleMatrix x).IsHurwitzStable) ∧
    ∀ (φ_inv : ℝ → ℝ) (z₀ c : ℝ),
      φ_inv z₀ = 0 → c ≠ 0 → HasDerivAt φ_inv c z₀ →
      ¬ ∃ T : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
          (∀ z : ℝ, (T z).IsRealSchurForm) ∧
          (∀ z : ℝ, (T z).charpoly = (nonsmoothSchurCounterexampleMatrix (φ_inv z)).charpoly) ∧
          DifferentiableAt ℝ (fun z ↦ T z 0 0) z₀ ∧
          DifferentiableAt ℝ (fun z ↦ T z 2 2) z₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [nonsmoothSchurCounterexampleMatrix, of_apply, cons_val_zero, cons_val_one,
        cons_val] <;>
      first
      | exact contDiff_const
      | exact contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun _ ↦ by positivity
  · intro x
    rw [Matrix.isHurwitzStable_fin_three_iff_entries]
    simp only [nonsmoothSchurCounterexampleMatrix, Matrix.trace_fin_three, Matrix.det_fin_three,
      of_apply, cons_val_zero, cons_val_one, cons_val]
    have h1 : 0 < 1 + x ^ 2 := by positivity
    have hq_le : x / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one h1]; nlinarith [sq_nonneg (x - 1)]
    have hq_ge : -1 ≤ x / (1 + x ^ 2) := by
      rw [le_div_iff₀ h1]; nlinarith [sq_nonneg (x + 1)]
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  · intro φ_inv z₀ c hφ0 hc hφ_deriv ⟨T, hT_schur, hT_char, hd0, hd2⟩
    let q : ℝ → ℝ := fun z ↦ φ_inv z / (1 + φ_inv z ^ 2)
    have hq0 : q z₀ = 0 := by simp [q, hφ0]
    have hq_deriv : HasDerivAt q c z₀ := by
      have hsq_d : HasDerivAt (fun z ↦ φ_inv z * φ_inv z) 0 z₀ :=
        (hφ_deriv.mul hφ_deriv).congr_deriv (by simp [hφ0])
      have hden : HasDerivAt (fun z ↦ 1 + φ_inv z ^ 2) 0 z₀ :=
        (((hasDerivAt_const z₀ (1 : ℝ)).add hsq_d).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [sq])).congr_deriv (by ring)
      exact (hφ_deriv.div hden (by positivity)).congr_deriv (by simp [hφ0])
    have heval_A : ∀ x lam : ℝ,
        (nonsmoothSchurCounterexampleMatrix x).charpoly.eval lam =
          (lam + 2) ^ 3 - x / (1 + x ^ 2) := by
      intro x lam
      rw [Matrix.eval_charpoly_fin_three]
      simp only [nonsmoothSchurCounterexampleMatrix, Matrix.trace_fin_three,
        Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three, of_apply,
        cons_val_zero, cons_val_one, cons_val]
      ring
    let z_seq : ℕ → ℝ := fun k ↦ z₀ + ((k : ℝ) + 1)⁻¹
    have hz_ne : ∀ k : ℕ, z_seq k ≠ z₀ := fun k h ↦ by
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith [show ((k : ℝ) + 1)⁻¹ = 0 by linarith [h]]
    have hz_tend : Tendsto z_seq atTop (𝓝 z₀) := by
      rw [show 𝓝 z₀ = 𝓝 (z₀ + 0) by rw [add_zero]]
      exact tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    let u₀ : ℝ → ℝ := fun z ↦ T z 0 0 + 2
    let u₂ : ℝ → ℝ := fun z ↦ T z 2 2 + 2
    have hor : ∀ k : ℕ, u₀ (z_seq k) ^ 3 = q (z_seq k) ∨ u₂ (z_seq k) ^ 3 = q (z_seq k) := by
      intro k
      rcases (hT_schur (z_seq k)).eval_charpoly_diag_zero_fin_three with h0 | h2
      · left
        rw [hT_char, heval_A, sub_eq_zero] at h0
        exact h0
      · right
        rw [hT_char, heval_A, sub_eq_zero] at h2
        exact h2
    have hfreq_or :
        (∃ᶠ k in atTop, u₀ (z_seq k) ^ 3 = q (z_seq k)) ∨
          (∃ᶠ k in atTop, u₂ (z_seq k) ^ 3 = q (z_seq k)) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hf0, hf2⟩
      obtain ⟨k, hk0, hk2⟩ := (hf0.and hf2).exists
      exact (hor k).elim hk0 hk2
    have hkill : ∀ (u : ℝ → ℝ), DifferentiableAt ℝ u z₀ →
        (∃ᶠ k in atTop, u (z_seq k) ^ 3 = q (z_seq k)) → False := by
      intro u hdu hfreq
      have hd := hdu.hasDerivAt
      have hu_cont : Tendsto (fun k ↦ u (z_seq k)) atTop (𝓝 (u z₀)) :=
        hd.continuousAt.tendsto.comp hz_tend
      have hq_cont : Tendsto (fun k ↦ q (z_seq k)) atTop (𝓝 0) := by
        rw [← hq0]
        exact hq_deriv.continuousAt.tendsto.comp hz_tend
      have hdiff_tend : Tendsto (fun k ↦ u (z_seq k) ^ 3 - q (z_seq k)) atTop
          (𝓝 (u z₀ ^ 3 - 0)) := (hu_cont.pow 3).sub hq_cont
      have hu0_cube : u z₀ ^ 3 = 0 := by
        by_contra hne
        have hne' : u z₀ ^ 3 - 0 ≠ 0 := by rwa [sub_zero]
        have hev := hdiff_tend.eventually_ne hne'
        obtain ⟨k, hk_eq, hk_ne⟩ := (hfreq.and_eventually hev).exists
        exact hk_ne (sub_eq_zero.mpr hk_eq)
      have hu0 : u z₀ = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hu0_cube
      have hz_nhdsWithin : Tendsto z_seq atTop (𝓝[≠] z₀) :=
        tendsto_nhdsWithin_iff.mpr ⟨hz_tend, Eventually.of_forall hz_ne⟩
      have hu_slope : Tendsto (fun k ↦ (u (z_seq k) - u z₀) / (z_seq k - z₀)) atTop
          (𝓝 (deriv u z₀)) :=
        ((hasDerivAt_iff_tendsto_slope.mp hd).comp hz_nhdsWithin).congr fun k ↦ by
          simp [slope, vsub_eq_sub, div_eq_inv_mul, mul_comm]
      have hq_slope : Tendsto (fun k ↦ (q (z_seq k) - q z₀) / (z_seq k - z₀)) atTop (𝓝 c) :=
        ((hasDerivAt_iff_tendsto_slope.mp hq_deriv).comp hz_nhdsWithin).congr fun k ↦ by
          simp [slope, vsub_eq_sub, div_eq_inv_mul, mul_comm]
      have hlhs : Tendsto
          (fun k ↦ ((u (z_seq k) - u z₀) / (z_seq k - z₀)) * u (z_seq k) ^ 2) atTop (𝓝 0) := by
        rw [show 𝓝 (0 : ℝ) = 𝓝 (deriv u z₀ * u z₀ ^ 2) by rw [hu0]; simp]
        exact hu_slope.mul (hu_cont.pow 2)
      have hgap := hlhs.sub hq_slope
      have hev_ne := hgap.eventually_ne (show (0 : ℝ) - c ≠ 0 by simp [hc])
      obtain ⟨k, hk_eq, hk_ne⟩ := (hfreq.and_eventually hev_ne).exists
      apply hk_ne
      rw [hu0, hq0, sub_zero, sub_zero]
      have hmul_eq : (u (z_seq k) / (z_seq k - z₀)) * u (z_seq k) ^ 2 =
          q (z_seq k) / (z_seq k - z₀) := by
        rw [div_mul_eq_mul_div, ← pow_succ', hk_eq]
      linarith
    rcases hfreq_or with hf0 | hf2
    · exact hkill u₀ (hd0.add_const 2) hf0
    · exact hkill u₂ (hd2.add_const 2) hf2

end SchurNormalFormTransformation

/-! ### 2. Rectified Slow Manifold $M = \{y = 0\}$ and Exponential Attraction -/

section SlowManifoldReductionAndAttraction

/-- The rectified slow manifold $M = \{(x, y) \in \mathbb{R}^{N_x} \times \mathbb{R}^{N_y} \mid y
= 0\}$. -/
def zeroFastManifold (Nx Ny : ℕ) :
    Set (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :=
  {p | p.2 = 0}

/-- The rectified slow manifold $M = \{(x, 0)\}$ in the Euclidean $L^2$ product space
`WithLp 2 (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny))`. -/
def zeroFastManifoldL2 (Nx Ny : ℕ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny))) :=
  {p | (WithLp.ofLp p).2 = 0}

/-- Exact Euclidean distance to `zeroFastManifoldL2`: for every $(x, y) \in \mathbb{R}^{N_x}
\times \mathbb{R}^{N_y}$, `Metric.infDist (WithLp.toLp 2 (x, y)) (zeroFastManifoldL2 Nx Ny) =
‖y‖`. -/
theorem infDist_zeroFastManifoldL2_eq_norm {Nx Ny : ℕ}
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) :
    Metric.infDist (WithLp.toLp 2 (x, y)) (zeroFastManifoldL2 Nx Ny) = ‖y‖ := by
  let p₀ : WithLp 2 (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :=
    WithLp.toLp 2 (x, 0)
  have hp₀ : p₀ ∈ zeroFastManifoldL2 Nx Ny := rfl
  have hdist₀ : dist (WithLp.toLp 2 (x, y)) p₀ = ‖y‖ := by
    rw [dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 (x, y) - p₀‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x - x‖ ^ 2 + ‖y - 0‖ ^ 2 = ‖y‖ ^ 2
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  apply le_antisymm
  · exact hdist₀ ▸ Metric.infDist_le_dist_of_mem hp₀
  · refine (Metric.le_infDist ⟨p₀, hp₀⟩).mpr fun q hq ↦ ?_
    change (WithLp.ofLp q).2 = 0 at hq
    rw [dist_eq_norm]
    have hsq : ‖y‖ ^ 2 ≤ ‖WithLp.toLp 2 (x, y) - q‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖y‖ ^ 2 ≤ ‖x - (WithLp.ofLp q).1‖ ^ 2 + ‖y - (WithLp.ofLp q).2‖ ^ 2
      rw [hq, sub_zero]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Local Invariance of $M = \{(x, y) : y = 0\}$ under Modified Fenichel–Schur Coordinates**:
at every $(x, 0) \in \mathrm{zeroFastManifold}\,N_x\,N_y$, the fast vector field `snf.fastRHS x 0 ε`
vanishes identically. -/
@[simp]
theorem SchurNormalFormData.zeroFastManifold_locallyInvariant {Nx Ny : ℕ}
    (snf : SchurNormalFormData Nx Ny) (x : EuclideanSpace ℝ (Fin Nx)) (ε : ℝ) :
    snf.fastRHS x 0 ε = 0 := by
  simp [SchurNormalFormData.fastRHS]

/-- Any slow-timescale solution $\frac{dx}{d\tau} = g(x(\tau), 0, \epsilon)$ lifts via $(x(\epsilon
t), 0)$ to an exact fast-time trajectory of `snf` remaining on `zeroFastManifold`. -/
theorem SchurNormalFormData.lift_slowManifold_trajectory {Nx Ny : ℕ}
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {T : Set ℝ}
    (hx : ∀ t ∈ T, HasDerivAt x (snf.g (x (ε * t)) 0 ε) (ε * t)) :
    snf.IsFastTrajectory ε (fun t ↦ x (ε * t)) (fun _ ↦ 0) T ∧
      ∀ t ∈ T, (x (ε * t), (0 : EuclideanSpace ℝ (Fin Ny))) ∈ zeroFastManifold Nx Ny := by
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, fun _ _ ↦ rfl⟩
  · have hm : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
      simpa using (hasDerivAt_id t).const_mul ε
    simpa [Function.comp_def] using (hx t ht).scomp t hm
  · rw [snf.zeroFastManifold_locallyInvariant]
    exact hasDerivAt_const t 0

/-- Any fast-time trajectory $(x(t), y(t))$ of `snf` lying on `zeroFastManifold` evolves by the
reduced slow equation $\frac{dx}{dt} = \epsilon g(x(t), 0, \epsilon)$. -/
theorem SchurNormalFormData.project_slowManifold_trajectory {Nx Ny : ℕ}
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {y : ℝ → EuclideanSpace ℝ (Fin Ny)} {T : Set ℝ}
    (htraj : snf.IsFastTrajectory ε x y T)
    (hmem : ∀ t ∈ T, (x t, y t) ∈ zeroFastManifold Nx Ny) :
    ∀ t ∈ T, y t = 0 ∧ HasDerivAt x (ε • snf.g (x t) 0 ε) t := by
  intro t ht
  have hy0 : y t = 0 := hmem t ht
  exact ⟨hy0, hy0 ▸ (htraj t ht).1⟩

section SmoothLyapunovFamily

open scoped Matrix.Norms.L2Operator

private lemma smooth_hurwitz_lyapunov_family {Nx Ny : ℕ}
    {Vx : Set (EuclideanSpace ℝ (Fin Nx))} (hVx : IsOpen Vx)
    {T : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ}
    (hT_hurw : ∀ x ∈ Vx, (T x).IsHurwitzStable)
    (hT_cd : ∀ i j : Fin Ny, ContDiffOn ℝ 1 (fun x ↦ T x i j) Vx) :
    ∃ P : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ,
      (∀ i j : Fin Ny, ContDiffOn ℝ 1 (fun x ↦ P x i j) Vx) ∧
      (∀ x ∈ Vx, (P x).IsSymm ∧ (P x).PosDef ∧ (T x)ᵀ * P x + P x * T x = -1) := by
  let lyapMap : Matrix (Fin Ny) (Fin Ny) ℝ →ₗ[ℝ]
      (Matrix (Fin Ny) (Fin Ny) ℝ →L[ℝ] Matrix (Fin Ny) (Fin Ny) ℝ) :=
    { toFun := fun M ↦ Matrix.lyapunovLeftRightCLM Mᵀ
      map_add' := fun M₁ M₂ ↦ by
        ext X i j; simp [Matrix.add_mul, Matrix.mul_add, add_add_add_comm]
      map_smul' := fun c M ↦ by
        ext X i j; simp [Matrix.transpose_smul]; ring }
  let lyapCLM := lyapMap.toContinuousLinearMap
  let P : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ :=
    fun x ↦ (lyapCLM (T x)).inverse (-1)
  have hT_mat_cd : ContDiffOn ℝ 1 T Vx := by
    rw [show T = fun x ↦ ∑ i : Fin Ny, ∑ j : Fin Ny, T x i j • Matrix.single i j (1 : ℝ) by
      ext x a b; simp [Matrix.sum_apply, Matrix.single, ite_and]]
    exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hT_cd i j).smul contDiffOn_const
  have hP_mat_cd : ContDiffOn ℝ 1 P Vx := by
    refine hVx.contDiffOn_iff.mpr fun x hx ↦ ?_
    have hu : IsUnit (lyapCLM (T x)) :=
      Matrix.isUnit_lyapunovLeftRightCLM_of_isHurwitzStable (hT_hurw x hx).transpose
    have hinv : (lyapCLM (T x)).IsInvertible :=
      .of_inverse (Ring.mul_inverse_cancel _ hu) (Ring.inverse_mul_cancel _ hu)
    have hL_cd : ContDiffAt ℝ 1 (fun x' ↦ lyapCLM (T x')) x :=
      lyapCLM.contDiff.contDiffAt.comp x (hT_mat_cd.contDiffAt (hVx.mem_nhds hx))
    have hinvL_cd : ContDiffAt ℝ 1 (fun x' ↦ (lyapCLM (T x')).inverse) x :=
      ContDiffAt.comp (g := ContinuousLinearMap.inverse) x
        (hinv.contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)) hL_cd
    exact hinvL_cd.clm_apply (contDiffAt_const (c := (-1 : Matrix (Fin Ny) (Fin Ny) ℝ)))
  refine ⟨P, fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · let entryLM : Matrix (Fin Ny) (Fin Ny) ℝ →ₗ[ℝ] ℝ :=
      ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact entryLM.toContinuousLinearMap.contDiff.contDiffOn.comp hP_mat_cd (mapsTo_univ _ _)
  · have hTt : (T x)ᵀ.IsHurwitzStable := (hT_hurw x hx).transpose
    have hu : IsUnit (Matrix.lyapunovLeftRightCLM (T x)ᵀ) :=
      Matrix.isUnit_lyapunovLeftRightCLM_of_isHurwitzStable hTt
    have hinv_eq : (lyapCLM (T x)).inverse = Ring.inverse (Matrix.lyapunovLeftRightCLM (T x)ᵀ) :=
      ContinuousLinearMap.inverse_eq (Ring.mul_inverse_cancel _ hu) (Ring.inverse_mul_cancel _ hu)
    let I_Ny : Matrix (Fin Ny) (Fin Ny) ℝ := 1
    have hgram : P x = Matrix.infiniteControllabilityGramian (T x)ᵀ I_Ny := by
      dsimp [P, I_Ny]
      rw [hinv_eq, map_neg, Matrix.ringInverse_lyapunovLeftRightCLM_eq_neg_integral hTt 1,
        neg_neg, Matrix.infiniteControllabilityGramian_def]
      simp [Matrix.transpose_one]
    have hctrl : (T x)ᵀ.IsControllable I_Ny :=
      Matrix.isControllable_iff_forall_exists_control_zero.mpr fun v ↦
        ⟨1, fun _ ↦ v, by simp [I_Ny]⟩
    refine ⟨hgram ▸ Matrix.isSymm_infiniteControllabilityGramian (T x)ᵀ I_Ny,
      hgram ▸ hTt.posDef_infiniteControllabilityGramian hctrl, ?_⟩
    have hcancel := congrArg
      (fun g : Matrix (Fin Ny) (Fin Ny) ℝ →L[ℝ] Matrix (Fin Ny) (Fin Ny) ℝ ↦
        g (-1 : Matrix (Fin Ny) (Fin Ny) ℝ))
      (Ring.mul_inverse_cancel (Matrix.lyapunovLeftRightCLM (T x)ᵀ) hu)
    dsimp [P]
    rw [hinv_eq]
    simpa [ContinuousLinearMap.mul_def] using hcancel

end SmoothLyapunovFamily

private lemma compact_posDef_quadForm_bounds {Nx Ny : ℕ} (hNy_pos : 0 < Ny)
    {Vx Kx : Set (EuclideanSpace ℝ (Fin Nx))} (hKx_comp : IsCompact Kx)
    (hKne : Kx.Nonempty) (hKx_sub : Kx ⊆ Vx)
    {P : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ}
    (hP_cd : ∀ i j : Fin Ny, ContDiffOn ℝ 1 (fun x ↦ P x i j) Vx)
    (hP_pd : ∀ x ∈ Vx, (P x).PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x ∈ Kx, ∀ v : EuclideanSpace ℝ (Fin Ny),
        c₁ * ‖v‖ ^ 2 ≤ dotProduct v.ofLp (P x *ᵥ v.ofLp) ∧
          dotProduct v.ofLp (P x *ᵥ v.ofLp) ≤ c₂ * ‖v‖ ^ 2 := by
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin Ny)) 1
  have hSph_ne : Sph.Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hNy_pos⟩ 1, ?_⟩
    simp [Sph, EuclideanSpace.single, PiLp.norm_single]
  let KS := Kx ×ˢ Sph
  have hKS_comp : IsCompact KS := hKx_comp.prod (isCompact_sphere 0 1)
  have hKS_ne : KS.Nonempty := hKne.prod hSph_ne
  let qForm (x : EuclideanSpace ℝ (Fin Nx)) (v : EuclideanSpace ℝ (Fin Ny)) : ℝ :=
    dotProduct v.ofLp (P x *ᵥ v.ofLp)
  have hq_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      qForm p.1 p.2) KS := by
    have heq : (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ qForm p.1 p.2) =
        fun p ↦ ∑ i : Fin Ny, ∑ j : Fin Ny, p.2.ofLp i * P p.1 i j * p.2.ofLp j := by
      ext p; simp [qForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    refine continuousOn_finset_sum_real Finset.univ fun i _ ↦
      continuousOn_finset_sum_real Finset.univ fun j _ ↦ ?_
    have hvi : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ p.2.ofLp i) KS :=
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).continuousOn
    have hvj : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ p.2.ofLp j) KS :=
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).continuousOn
    have hPij : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ P p.1 i j) KS :=
      ((hP_cd i j).continuousOn.mono hKx_sub).comp continuousOn_fst
        (fun (p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) hp ↦ hp.1)
    exact (hvi.mul hPij).mul hvj
  obtain ⟨pmin, hpmin_mem, hpmin_le⟩ := hKS_comp.exists_isMinOn hKS_ne hq_cont
  obtain ⟨pmax, hpmax_mem, hpmax_ge⟩ := hKS_comp.exists_isMaxOn hKS_ne hq_cont
  have hc₁_pos : 0 < qForm pmin.1 pmin.2 := by
    have hp_ne : pmin.2.ofLp ≠ 0 := fun h0 ↦ by
      have hnorm : ‖pmin.2‖ = 1 := by simpa [Sph] using hpmin_mem.2
      simp [WithLp.ofLp_injective 2 h0] at hnorm
    simpa [qForm, star_trivial] using
      (hP_pd pmin.1 (hKx_sub hpmin_mem.1)).dotProduct_mulVec_pos hp_ne
  let c₁ : ℝ := qForm pmin.1 pmin.2
  let c₂ : ℝ := qForm pmax.1 pmax.2
  refine ⟨c₁, c₂, hc₁_pos, hc₁_pos.trans_le ((isMaxOn_iff.mp hpmax_ge) pmin hpmin_mem),
    fun x hx v ↦ ?_⟩
  by_cases hv : v = 0
  · simp only [hv, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, le_refl, and_self]
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin Ny) := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Sph := by simp [Sph, u, norm_smul, inv_mul_cancel₀ hnv]
    have hhom : dotProduct v.ofLp (P x *ᵥ v.ofLp) = ‖v‖ ^ 2 * qForm x u := by
      conv_lhs => rw [show v = ‖v‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hnv]]
      simp only [qForm, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]; ring
    rw [hhom, mul_comm (‖v‖ ^ 2)]
    exact ⟨mul_le_mul_of_nonneg_right ((isMinOn_iff.mp hpmin_le) (x, u) ⟨hx, hu_mem⟩)
        (sq_nonneg _),
      mul_le_mul_of_nonneg_right ((isMaxOn_iff.mp hpmax_ge) (x, u) ⟨hx, hu_mem⟩) (sq_nonneg _)⟩

private lemma hasDerivAt_lyapunov_quadForm {Nx Ny : ℕ}
    (snf : SchurNormalFormData Nx Ny)
    {Vx : Set (EuclideanSpace ℝ (Fin Nx))} (hVx : IsOpen Vx)
    {P : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ}
    (hP_cd : ∀ i j : Fin Ny, ContDiffOn ℝ 1 (fun x ↦ P x i j) Vx)
    (hP_sym : ∀ x ∈ Vx, (P x).IsSymm)
    {ε s : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {y : ℝ → EuclideanSpace ℝ (Fin Ny)}
    (hx_Vx : x s ∈ Vx) (hx_d : HasDerivAt x (ε • snf.g (x s) (y s) ε) s)
    (hy_d : HasDerivAt y (snf.fastRHS (x s) (y s) ε) s) :
    HasDerivAt (fun u ↦ dotProduct (y u).ofLp (P (x u) *ᵥ (y u).ofLp))
      (2 * dotProduct (y s).ofLp (P (x s) *ᵥ (snf.fastRHS (x s) (y s) ε).ofLp) +
        ε * ∑ i : Fin Ny, ∑ j : Fin Ny,
          (y s).ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) (x s) (snf.g (x s) (y s) ε)) *
            (y s).ofLp j) s := by
  have hPsym : (P (x s)).IsSymm := hP_sym (x s) hx_Vx
  rw [show (fun u ↦ dotProduct (y u).ofLp (P (x u) *ᵥ (y u).ofLp)) =
      fun u ↦ ∑ i : Fin Ny, ∑ j : Fin Ny, (y u).ofLp i * P (x u) i j * (y u).ofLp j by
    ext u; simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]]
  refine (hasDerivAt_fin_sum fun i ↦
    hasDerivAt_fin_sum fun j ↦
      (((hasDerivAt_euclideanSpace_iff.mp hy_d) i).mul
        ((((hP_cd i j).contDiffAt (hVx.mem_nhds hx_Vx)).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt s hx_d)).mul
        ((hasDerivAt_euclideanSpace_iff.mp hy_d) j)).congr_deriv ?_
  have hsym_sum : (∑ i : Fin Ny, ∑ j : Fin Ny,
      (snf.fastRHS (x s) (y s) ε).ofLp i * P (x s) i j * (y s).ofLp j) =
      ∑ i : Fin Ny, ∑ j : Fin Ny,
        (y s).ofLp i * P (x s) i j * (snf.fastRHS (x s) (y s) ε).ofLp j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hpji : P (x s) i j = P (x s) j i := by
      simpa [Matrix.transpose_apply] using (congrFun (congrFun hPsym i) j).symm
    rw [hpji]; ring
  dsimp only [Pi.mul_apply, Function.comp_apply]
  simp only [dotProduct, mulVec, Finset.mul_sum, map_smul, smul_eq_mul]
  have h1 : (∑ i : Fin Ny, ∑ j : Fin Ny,
      (((snf.fastRHS (x s) (y s) ε).ofLp i * P (x s) i j +
          (y s).ofLp i * (ε * (fderiv ℝ (fun x' ↦ P x' i j) (x s)) (snf.g (x s) (y s) ε))) *
          (y s).ofLp j +
        (y s).ofLp i * P (x s) i j * (snf.fastRHS (x s) (y s) ε).ofLp j)) =
      (∑ i : Fin Ny, ∑ j : Fin Ny,
        (snf.fastRHS (x s) (y s) ε).ofLp i * P (x s) i j * (y s).ofLp j) +
      (∑ i : Fin Ny, ∑ j : Fin Ny,
        (y s).ofLp i * P (x s) i j * (snf.fastRHS (x s) (y s) ε).ofLp j) +
      (∑ i : Fin Ny, ∑ j : Fin Ny,
        ε * ((y s).ofLp i *
          (fderiv ℝ (fun x' ↦ P x' i j) (x s)) (snf.g (x s) (y s) ε) * (y s).ofLp j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hsym_sum, ← two_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma lyapunov_deriv_le_neg_mul {Nx Ny : ℕ} (hNy_pos : 0 < Ny)
    (snf : SchurNormalFormData Nx Ny)
    {P : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin Nx)} {y₀ : EuclideanSpace ℝ (Fin Ny)}
    {ε c₂ M Δ ε₁ : ℝ} (hc₂_pos : 0 < c₂) (hM_pos : 0 < M)
    (hε_pos : 0 < ε) (hε_lt : ε < ε₁) (hy_le : ‖y₀‖ ≤ Δ)
    (hΔ_le : (2 * (Ny : ℝ) ^ 2 * M ^ 2) * Δ ≤ 1 / 4)
    (hε₁_le : (3 * (Ny : ℝ) ^ 3 * M ^ 2) * ε₁ ≤ 1 / 4)
    (hPsym : (P x₀).IsSymm)
    (hPlyap : (snf.T x₀)ᵀ * P x₀ + P x₀ * snf.T x₀ = -1)
    (hV_up : dotProduct y₀.ofLp (P x₀ *ᵥ y₀.ofLp) ≤ c₂ * ‖y₀‖ ^ 2)
    (hB_bd : ‖snf.B x₀ y₀ ε‖ ≤ M) (hg_bd : ‖snf.g x₀ y₀ ε‖ ≤ M)
    (hPC_bd : ∀ i j : Fin Ny, |P x₀ i j| ≤ M ∧
      ‖fderiv ℝ (fun x' ↦ P x' i j) x₀‖ ≤ M ∧ |snf.C x₀ y₀ ε i j| ≤ M) :
    2 * dotProduct y₀.ofLp (P x₀ *ᵥ (snf.fastRHS x₀ y₀ ε).ofLp) +
      ε * ∑ i : Fin Ny, ∑ j : Fin Ny,
        y₀.ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)) * y₀.ofLp j ≤
      -(1 / (2 * c₂)) * dotProduct y₀.ofLp (P x₀ *ᵥ y₀.ofLp) := by
  have hcoord_le : ∀ (v : EuclideanSpace ℝ (Fin Ny)) (i : Fin Ny), |v.ofLp i| ≤ ‖v‖ := by
    intro v i; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hlin_eq : 2 * dotProduct y₀.ofLp (P x₀ *ᵥ (snf.T x₀ *ᵥ y₀.ofLp)) = -‖y₀‖ ^ 2 := by
    have htr_eq : dotProduct y₀.ofLp (((snf.T x₀)ᵀ * P x₀) *ᵥ y₀.ofLp) =
        dotProduct y₀.ofLp ((P x₀ * snf.T x₀) *ᵥ y₀.ofLp) := by
      have ht : (P x₀ * snf.T x₀)ᵀ = (snf.T x₀)ᵀ * P x₀ := by rw [transpose_mul, hPsym.eq]
      rw [← ht, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    have h2 : 2 * dotProduct y₀.ofLp (P x₀ *ᵥ (snf.T x₀ *ᵥ y₀.ofLp)) =
        dotProduct y₀.ofLp (((snf.T x₀)ᵀ * P x₀ + P x₀ * snf.T x₀) *ᵥ y₀.ofLp) := by
      rw [mulVec_mulVec, add_mulVec, dotProduct_add, htr_eq, two_mul]
    rw [h2, hPlyap, neg_mulVec, one_mulVec, dotProduct_neg]
    have hnorm_sq : dotProduct y₀.ofLp y₀.ofLp = ‖y₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
    rw [hnorm_sq]
  let bvec := snf.B x₀ y₀ ε y₀ y₀
  have hbvec_norm : ‖bvec‖ ≤ M * ‖y₀‖ ^ 2 := by
    calc ‖bvec‖ ≤ ‖snf.B x₀ y₀ ε y₀‖ * ‖y₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖snf.B x₀ y₀ ε‖ * ‖y₀‖) * ‖y₀‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (M * ‖y₀‖) * ‖y₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hB_bd (norm_nonneg _)) (norm_nonneg _)
      _ = M * ‖y₀‖ ^ 2 := by ring
  have hbil_le : 2 * dotProduct y₀.ofLp (P x₀ *ᵥ bvec.ofLp) ≤ (1 / 4 : ℝ) * ‖y₀‖ ^ 2 := by
    have hsum_b : dotProduct y₀.ofLp (P x₀ *ᵥ bvec.ofLp) ≤
        (Ny : ℝ) ^ 2 * M ^ 2 * ‖y₀‖ ^ 3 := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      calc (∑ i : Fin Ny, ∑ j : Fin Ny, y₀.ofLp i * (P x₀ i j * bvec.ofLp j))
          ≤ ∑ _i : Fin Ny, ∑ _j : Fin Ny, M ^ 2 * ‖y₀‖ ^ 3 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have h3 := (hcoord_le bvec j).trans hbvec_norm
            have habs : |y₀.ofLp i * (P x₀ i j * bvec.ofLp j)| ≤ M ^ 2 * ‖y₀‖ ^ 3 := by
              rw [abs_mul, abs_mul]
              calc |y₀.ofLp i| * (|P x₀ i j| * |bvec.ofLp j|)
                  ≤ ‖y₀‖ * (M * (M * ‖y₀‖ ^ 2)) :=
                    mul_le_mul (hcoord_le y₀ i)
                      (mul_le_mul (hPC_bd i j).1 h3 (abs_nonneg _) (by positivity))
                      (by positivity) (norm_nonneg _)
                _ = M ^ 2 * ‖y₀‖ ^ 3 := by ring
            exact (le_abs_self _).trans habs
        _ = (Ny : ℝ) ^ 2 * M ^ 2 * ‖y₀‖ ^ 3 := by simp [sq]; ring
    calc 2 * dotProduct y₀.ofLp (P x₀ *ᵥ bvec.ofLp)
        ≤ (2 * (Ny : ℝ) ^ 2 * M ^ 2) * ‖y₀‖ * ‖y₀‖ ^ 2 := by nlinarith [hsum_b]
      _ ≤ ((2 * (Ny : ℝ) ^ 2 * M ^ 2) * Δ) * ‖y₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy_le (by positivity)) (sq_nonneg _)
      _ ≤ (1 / 4 : ℝ) * ‖y₀‖ ^ 2 := mul_le_mul_of_nonneg_right hΔ_le (sq_nonneg _)
  have heps_le :
      2 * ε * dotProduct y₀.ofLp (P x₀ *ᵥ (snf.C x₀ y₀ ε *ᵥ y₀.ofLp)) +
        ε * ∑ i : Fin Ny, ∑ j : Fin Ny,
          y₀.ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)) * y₀.ofLp j ≤
      (1 / 4 : ℝ) * ‖y₀‖ ^ 2 := by
    have hC_quad : dotProduct y₀.ofLp (P x₀ *ᵥ (snf.C x₀ y₀ ε *ᵥ y₀.ofLp)) ≤
        (Ny : ℝ) ^ 3 * M ^ 2 * ‖y₀‖ ^ 2 := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      calc (∑ i : Fin Ny, ∑ j : Fin Ny, ∑ k : Fin Ny,
            y₀.ofLp i * (P x₀ i j * (snf.C x₀ y₀ ε j k * y₀.ofLp k)))
          ≤ ∑ _i : Fin Ny, ∑ _j : Fin Ny, ∑ _k : Fin Ny, M ^ 2 * ‖y₀‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun k _ ↦ ?_
            have habs : |y₀.ofLp i * (P x₀ i j *
                (snf.C x₀ y₀ ε j k * y₀.ofLp k))| ≤ M ^ 2 * ‖y₀‖ ^ 2 := by
              rw [abs_mul, abs_mul, abs_mul]
              calc |y₀.ofLp i| * (|P x₀ i j| * (|snf.C x₀ y₀ ε j k| * |y₀.ofLp k|))
                  ≤ ‖y₀‖ * (M * (M * ‖y₀‖)) :=
                    mul_le_mul (hcoord_le y₀ i)
                      (mul_le_mul (hPC_bd i j).1
                        (mul_le_mul (hPC_bd j k).2.2 (hcoord_le y₀ k)
                          (abs_nonneg _) (by positivity))
                        (by positivity) (by positivity))
                      (by positivity) (norm_nonneg _)
                _ = M ^ 2 * ‖y₀‖ ^ 2 := by ring
            exact (le_abs_self _).trans habs
        _ = (Ny : ℝ) ^ 3 * M ^ 2 * ‖y₀‖ ^ 2 := by simp; ring
    have hdP_quad : (∑ i : Fin Ny, ∑ j : Fin Ny,
          y₀.ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)) * y₀.ofLp j) ≤
        (Ny : ℝ) ^ 2 * M ^ 2 * ‖y₀‖ ^ 2 := by
      calc (∑ i : Fin Ny, ∑ j : Fin Ny,
            y₀.ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)) * y₀.ofLp j)
          ≤ ∑ _i : Fin Ny, ∑ _j : Fin Ny, M ^ 2 * ‖y₀‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hclm : |fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)| ≤ M ^ 2 := by
              rw [← Real.norm_eq_abs]
              calc ‖fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)‖
                  ≤ ‖fderiv ℝ (fun x' ↦ P x' i j) x₀‖ * ‖snf.g x₀ y₀ ε‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ M * M := mul_le_mul (hPC_bd i j).2.1 hg_bd (norm_nonneg _) hM_pos.le
                _ = M ^ 2 := (sq M).symm
            have habs : |y₀.ofLp i *
                (fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)) * y₀.ofLp j| ≤
                M ^ 2 * ‖y₀‖ ^ 2 := by
              rw [abs_mul, abs_mul]
              calc |y₀.ofLp i| * |fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)| * |y₀.ofLp j|
                  ≤ (‖y₀‖ * M ^ 2) * ‖y₀‖ :=
                    mul_le_mul (mul_le_mul (hcoord_le y₀ i) hclm (abs_nonneg _)
                      (norm_nonneg _)) (hcoord_le y₀ j) (abs_nonneg _) (by positivity)
                _ = M ^ 2 * ‖y₀‖ ^ 2 := by ring
            exact (le_abs_self _).trans habs
        _ = (Ny : ℝ) ^ 2 * M ^ 2 * ‖y₀‖ ^ 2 := by simp [sq]; ring
    have hNy23 : (Ny : ℝ) ^ 2 ≤ (Ny : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (Ny : ℝ) := by exact_mod_cast hNy_pos
      nlinarith [sq_nonneg (Ny : ℝ)]
    have hsum_ep :
        2 * ε * dotProduct y₀.ofLp (P x₀ *ᵥ (snf.C x₀ y₀ ε *ᵥ y₀.ofLp)) +
          ε * ∑ i : Fin Ny, ∑ j : Fin Ny,
            y₀.ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)) * y₀.ofLp j ≤
        ((3 * (Ny : ℝ) ^ 3 * M ^ 2) * ε) * ‖y₀‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hC_quad (show 0 ≤ 2 * ε by positivity)
      have h2 := mul_le_mul_of_nonneg_left
        (hdP_quad.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hNy23 (sq_nonneg M)) (sq_nonneg ‖y₀‖))) hε_pos.le
      linarith
    have hε_bd : (3 * (Ny : ℝ) ^ 3 * M ^ 2) * ε ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hε_lt.le (by positivity)).trans hε₁_le
    exact hsum_ep.trans (mul_le_mul_of_nonneg_right hε_bd (sq_nonneg _))
  have hsplit :
      2 * dotProduct y₀.ofLp (P x₀ *ᵥ (snf.fastRHS x₀ y₀ ε).ofLp) +
        ε * ∑ i : Fin Ny, ∑ j : Fin Ny,
          y₀.ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)) * y₀.ofLp j =
      2 * dotProduct y₀.ofLp (P x₀ *ᵥ (snf.T x₀ *ᵥ y₀.ofLp)) +
      2 * dotProduct y₀.ofLp (P x₀ *ᵥ bvec.ofLp) +
      (2 * ε * dotProduct y₀.ofLp (P x₀ *ᵥ (snf.C x₀ y₀ ε *ᵥ y₀.ofLp)) +
        ε * ∑ i : Fin Ny, ∑ j : Fin Ny,
          y₀.ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)) * y₀.ofLp j) := by
    dsimp [SchurNormalFormData.fastRHS, bvec]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hdiv : dotProduct y₀.ofLp (P x₀ *ᵥ y₀.ofLp) / c₂ ≤ ‖y₀‖ ^ 2 :=
    (div_le_iff₀ hc₂_pos).mpr (by linarith)
  calc 2 * dotProduct y₀.ofLp (P x₀ *ᵥ (snf.fastRHS x₀ y₀ ε).ofLp) +
        ε * ∑ i : Fin Ny, ∑ j : Fin Ny,
          y₀.ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) x₀ (snf.g x₀ y₀ ε)) * y₀.ofLp j
      ≤ -(1 / 2 : ℝ) * ‖y₀‖ ^ 2 := by rw [hsplit, hlin_eq]; linarith [hbil_le, heps_le]
    _ ≤ -(1 / 2 : ℝ) * (dotProduct y₀.ofLp (P x₀ *ᵥ y₀.ofLp) / c₂) :=
        mul_le_mul_of_nonpos_left hdiv (by norm_num)
    _ = -(1 / (2 * c₂)) * dotProduct y₀.ofLp (P x₀ *ᵥ y₀.ofLp) := by ring

/-- **Exponential Attraction Toward $M = \{(x, y) : y = 0\}$**: given a compact slow set
$K_x \subseteq V_x$ ($V_x$ open) and $C^1$ modified Fenichel–Schur data `snf` on
$V_x \times B(0, \Delta_0) \times B(0, \epsilon_0)$ whose fast linear matrix $T(x)$ is Hurwitz
stable for every $x \in V_x$, there exist radii $\Delta \in (0, \Delta_0)$ and
$\epsilon_1 \in (0, \epsilon_0)$ and constants $\kappa > 0$ and $\alpha < 0$ such that every
fast-time trajectory $(x(t), y(t))$ on $[0, t_{\max}]$ ($t_{\max} \ge 0$) with $\epsilon \in (0,
\epsilon_1)$ remaining in $K_x \times \overline{B}(0, \Delta)$ satisfies
`Metric.infDist (WithLp.toLp 2 (x t, y t)) (zeroFastManifoldL2 Nx Ny) ≤ κ * Real.exp (α * t)`. -/
theorem SchurNormalFormData.exponential_attraction_to_slowManifold {Nx Ny : ℕ}
    (snf : SchurNormalFormData Nx Ny)
    {Vx Kx : Set (EuclideanSpace ℝ (Fin Nx))} (hVx : IsOpen Vx)
    (hKx_comp : IsCompact Kx) (hKx_sub : Kx ⊆ Vx)
    {Δ₀ ε₀ : ℝ} (hΔ₀ : 0 < Δ₀) (hε₀ : 0 < ε₀)
    (hT_hurw : ∀ x ∈ Vx, (snf.T x).IsHurwitzStable)
    (hT_cd : ∀ i j : Fin Ny, ContDiffOn ℝ 1 (fun x ↦ snf.T x i j) Vx)
    (hB_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        snf.B q.1 q.2.1 q.2.2)
      (Vx ×ˢ Metric.ball 0 Δ₀ ×ˢ Metric.ball 0 ε₀))
    (hC_cont : ∀ i j : Fin Ny, ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        snf.C q.1 q.2.1 q.2.2 i j)
      (Vx ×ˢ Metric.ball 0 Δ₀ ×ˢ Metric.ball 0 ε₀))
    (hg_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        snf.g q.1 q.2.1 q.2.2)
      (Vx ×ˢ Metric.ball 0 Δ₀ ×ˢ Metric.ball 0 ε₀)) :
    ∃ (Δ ε₁ κ α : ℝ),
      0 < Δ ∧ Δ < Δ₀ ∧ 0 < ε₁ ∧ ε₁ < ε₀ ∧ 0 < κ ∧ α < 0 ∧
      ∀ ε ∈ Set.Ioo 0 ε₁,
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (y : ℝ → EuclideanSpace ℝ (Fin Ny)) (tmax : ℝ),
          snf.IsFastTrajectory ε x y (Set.Icc 0 tmax) →
          (∀ t ∈ Set.Icc 0 tmax, x t ∈ Kx ∧ ‖y t‖ ≤ Δ) →
          ∀ t ∈ Set.Icc 0 tmax,
            Metric.infDist (WithLp.toLp 2 (x t, y t)) (zeroFastManifoldL2 Nx Ny) ≤
              κ * Real.exp (α * t) := by
  by_cases hKne : Kx.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨Δ₀ / 2, ε₀ / 2, 1, -1, by linarith, by linarith, by linarith, by linarith,
      by norm_num, by norm_num, fun _ _ _ _ _ _ hmem t ht ↦ ?_⟩
    have hfalse := (hmem t ht).1
    rw [hKne] at hfalse; exact False.elim hfalse
  rcases Nat.eq_zero_or_pos Ny with rfl | hNy_pos
  · refine ⟨Δ₀ / 2, ε₀ / 2, 1, -1, by linarith, by linarith, by linarith, by linarith,
      by norm_num, by norm_num, fun _ _ _ y _ _ _ t _ ↦ ?_⟩
    rw [infDist_zeroFastManifoldL2_eq_norm, Subsingleton.elim (y t) 0, norm_zero]
    positivity
  obtain ⟨P, hP_cd, hP_props⟩ := smooth_hurwitz_lyapunov_family hVx hT_hurw hT_cd
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hq_bounds⟩ :=
    compact_posDef_quadForm_bounds hNy_pos hKx_comp hKne hKx_sub hP_cd
      (fun x hx ↦ (hP_props x hx).2.1)
  let Kbox := Kx ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) (Δ₀ / 2) ×ˢ
    Metric.closedBall (0 : ℝ) (ε₀ / 2)
  have hKbox_comp : IsCompact Kbox :=
    hKx_comp.prod ((ProperSpace.isCompact_closedBall 0 _).prod
      (ProperSpace.isCompact_closedBall 0 _))
  have hKbox_ne : Kbox.Nonempty :=
    hKne.prod (Set.Nonempty.prod ⟨0, Metric.mem_closedBall_self (by positivity)⟩
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩)
  have hKbox_sub : Kbox ⊆ Vx ×ˢ Metric.ball 0 Δ₀ ×ˢ Metric.ball 0 ε₀ := by
    rintro ⟨x, y, ε⟩ ⟨hx, hy, hε⟩
    exact ⟨hKx_sub hx, Metric.closedBall_subset_ball (by linarith) hy,
      Metric.closedBall_subset_ball (by linarith) hε⟩
  have hdP_cont : ∀ i j : Fin Ny,
      ContinuousOn (fun x ↦ fderiv ℝ (fun x' ↦ P x' i j) x) Vx := fun i j ↦ by
    have hfw := (hP_cd i j).fderivWithin hVx.uniqueDiffOn (m := (0 : ℕ∞)) le_rfl
    exact (hfw.congr fun x hx ↦ (fderivWithin_of_isOpen hVx hx).symm).continuousOn
  let Maj (q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ) : ℝ :=
    1 + (∑ i : Fin Ny, ∑ j : Fin Ny,
          (|P q.1 i j| + ‖fderiv ℝ (fun x' ↦ P x' i j) q.1‖ + |snf.C q.1 q.2.1 q.2.2 i j|)) +
      ‖snf.B q.1 q.2.1 q.2.2‖ + ‖snf.g q.1 q.2.1 q.2.2‖
  have hMaj_cont : ContinuousOn Maj Kbox := by
    have hfst_Kbox : MapsTo Prod.fst Kbox Kx := fun _ hq ↦ hq.1
    refine ((continuousOn_const.add (continuousOn_finset_sum_real Finset.univ fun i _ ↦
      continuousOn_finset_sum_real Finset.univ fun j _ ↦ ?_)).add
      (hB_cont.mono hKbox_sub).norm).add (hg_cont.mono hKbox_sub).norm
    have h1 := (((hP_cd i j).continuousOn.mono hKx_sub).comp continuousOn_fst hfst_Kbox).abs
    have h2 := ((hdP_cont i j |>.mono hKx_sub).comp continuousOn_fst hfst_Kbox).norm
    exact (h1.add h2).add ((hC_cont i j).mono hKbox_sub).abs
  obtain ⟨qM, _, hqM_max⟩ := hKbox_comp.exists_isMaxOn hKbox_ne hMaj_cont
  let M : ℝ := Maj qM
  have hM_ge1 : 1 ≤ M := by
    dsimp [M, Maj]
    have hsum_nn : 0 ≤ ∑ i : Fin Ny, ∑ j : Fin Ny,
        (|P qM.1 i j| + ‖fderiv ℝ (fun x' ↦ P x' i j) qM.1‖ + |snf.C qM.1 qM.2.1 qM.2.2 i j|) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith [norm_nonneg (snf.B qM.1 qM.2.1 qM.2.2), norm_nonneg (snf.g qM.1 qM.2.1 qM.2.2)]
  have hM_bounds : ∀ q ∈ Kbox,
      ‖snf.B q.1 q.2.1 q.2.2‖ ≤ M ∧ ‖snf.g q.1 q.2.1 q.2.2‖ ≤ M ∧
      ∀ i j : Fin Ny, |P q.1 i j| ≤ M ∧ ‖fderiv ℝ (fun x' ↦ P x' i j) q.1‖ ≤ M ∧
        |snf.C q.1 q.2.1 q.2.2 i j| ≤ M := by
    intro q hq
    have hle : Maj q ≤ M := (isMaxOn_iff.mp hqM_max) q hq
    have hsum_nn : 0 ≤ ∑ i : Fin Ny, ∑ j : Fin Ny,
        (|P q.1 i j| + ‖fderiv ℝ (fun x' ↦ P x' i j) q.1‖ + |snf.C q.1 q.2.1 q.2.2 i j|) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    refine ⟨by dsimp [Maj] at hle; linarith [norm_nonneg (snf.g q.1 q.2.1 q.2.2)],
      by dsimp [Maj] at hle; linarith [norm_nonneg (snf.B q.1 q.2.1 q.2.2)], fun i j ↦ ?_⟩
    let term (r c : Fin Ny) : ℝ :=
      |P q.1 r c| + ‖fderiv ℝ (fun x' ↦ P x' r c) q.1‖ + |snf.C q.1 q.2.1 q.2.2 r c|
    have h1 : term i j ≤ ∑ r : Fin Ny, ∑ c : Fin Ny, term r c :=
      (Finset.single_le_sum (f := fun c ↦ term i c) (fun _ _ ↦ by dsimp [term]; positivity)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun r ↦ ∑ c : Fin Ny, term r c)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [term]; positivity)
          (Finset.mem_univ i))
    dsimp [term] at h1; dsimp [Maj] at hle
    exact ⟨by linarith [norm_nonneg (snf.B q.1 q.2.1 q.2.2), norm_nonneg (snf.g q.1 q.2.1 q.2.2),
        norm_nonneg (fderiv ℝ (fun x' ↦ P x' i j) q.1), abs_nonneg (snf.C q.1 q.2.1 q.2.2 i j)],
      by linarith [norm_nonneg (snf.B q.1 q.2.1 q.2.2), norm_nonneg (snf.g q.1 q.2.1 q.2.2),
        abs_nonneg (P q.1 i j), abs_nonneg (snf.C q.1 q.2.1 q.2.2 i j)],
      by linarith [norm_nonneg (snf.B q.1 q.2.1 q.2.2), norm_nonneg (snf.g q.1 q.2.1 q.2.2),
        abs_nonneg (P q.1 i j), norm_nonneg (fderiv ℝ (fun x' ↦ P x' i j) q.1)]⟩
  let C_nl : ℝ := 2 * (Ny : ℝ) ^ 2 * M ^ 2
  let C_ep : ℝ := 3 * (Ny : ℝ) ^ 3 * M ^ 2
  have hC_nl_pos : 0 < C_nl := by dsimp [C_nl]; positivity
  have hC_ep_pos : 0 < C_ep := by dsimp [C_ep]; positivity
  let Δ : ℝ := min (Δ₀ / 2) ((1 / 4 : ℝ) / C_nl)
  let ε₁ : ℝ := min (ε₀ / 2) ((1 / 4 : ℝ) / C_ep)
  have hΔ_pos : 0 < Δ := lt_min (by linarith) (div_pos (by norm_num) hC_nl_pos)
  let κ : ℝ := Real.sqrt (c₂ / c₁) * Δ
  let α : ℝ := -(1 / (4 * c₂))
  refine ⟨Δ, ε₁, κ, α, hΔ_pos, (min_le_left _ _).trans_lt (by linarith),
    lt_min (by linarith) (div_pos (by norm_num) hC_ep_pos),
    (min_le_left _ _).trans_lt (by linarith),
    mul_pos (Real.sqrt_pos.mpr (div_pos hc₂_pos hc₁_pos)) hΔ_pos,
    neg_lt_zero.mpr (div_pos one_pos (by positivity)),
    fun ε hε x y tmax htraj hmem t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ dotProduct (y s).ofLp (P (x s) *ᵥ (y s).ofLp)
  let V' : ℝ → ℝ := fun s ↦
    2 * dotProduct (y s).ofLp (P (x s) *ᵥ (snf.fastRHS (x s) (y s) ε).ofLp) +
      ε * ∑ i : Fin Ny, ∑ j : Fin Ny,
        (y s).ofLp i * (fderiv ℝ (fun x' ↦ P x' i j) (x s) (snf.g (x s) (y s) ε)) * (y s).ofLp j
  have hVd : ∀ s ∈ Set.Icc 0 tmax, HasDerivAt V (V' s) s := fun s hs ↦
    hasDerivAt_lyapunov_quadForm snf hVx hP_cd (fun x' hx' ↦ (hP_props x' hx').1)
      (hKx_sub (hmem s hs).1) (htraj s hs).1 (htraj s hs).2
  have hΔ_le : C_nl * Δ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nl_pos.le).trans_eq
      (mul_div_cancel₀ _ hC_nl_pos.ne')
  have hε₁_le : C_ep * ε₁ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_ep_pos.le).trans_eq
      (mul_div_cancel₀ _ hC_ep_pos.ne')
  have hV_decay : ∀ s ∈ Set.Icc 0 tmax, V' s ≤ -(1 / (2 * c₂)) * V s := by
    intro s hs
    obtain ⟨hx_s, hy_s⟩ := hmem s hs
    have hq_mem : (x s, y s, ε) ∈ Kbox :=
      ⟨hx_s,
        by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_s.trans (min_le_left _ _),
        by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε.1]
           exact hε.2.le.trans (min_le_left _ _)⟩
    obtain ⟨hB_bd, hg_bd, hPC_bd⟩ := hM_bounds (x s, y s, ε) hq_mem
    obtain ⟨hPsym, _, hPlyap⟩ := hP_props (x s) (hKx_sub hx_s)
    exact lyapunov_deriv_le_neg_mul hNy_pos snf hc₂_pos (by linarith) hε.1 hε.2 hy_s
      hΔ_le hε₁_le hPsym hPlyap (hq_bounds (x s) hx_s (y s)).2 hB_bd hg_bd hPC_bd
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 tmax := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hV_cont : ContinuousOn V (Set.Icc 0 t) :=
    fun s hs ↦ ((hVd s (hsub_t hs)).continuousAt).continuousWithinAt
  have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont
    (fun s hs ↦ (hVd s (hsub_t (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    (fun s hs ↦ hV_decay s (hsub_t (Ico_subset_Icc_self hs))) ⟨ht.1, le_rfl⟩
  rw [sub_zero] at hVt
  rw [infDist_zeroFastManifoldL2_eq_norm]
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 tmax := ⟨le_rfl, ht.1.trans ht.2⟩
  have hV0_le : V 0 ≤ c₂ * Δ ^ 2 :=
    (hq_bounds (x 0) (hmem 0 h0_mem).1 (y 0)).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmem 0 h0_mem).2 2) hc₂_pos.le)
  have hsq_le : ‖y t‖ ^ 2 ≤ (κ * Real.exp (α * t)) ^ 2 := by
    have h1 : c₁ * ‖y t‖ ^ 2 ≤ c₂ * Δ ^ 2 * Real.exp (-(1 / (2 * c₂) * t)) :=
      (hq_bounds (x t) (hmem t ht).1 (y t)).1.trans
        (hVt.trans (mul_le_mul_of_nonneg_right hV0_le (Real.exp_nonneg _)))
    have h2 : ‖y t‖ ^ 2 ≤ (c₂ / c₁) * Δ ^ 2 * Real.exp (-(1 / (2 * c₂) * t)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁_pos]; linarith
    have hexp_sq : (Real.exp (α * t)) ^ 2 = Real.exp (-(1 / (2 * c₂) * t)) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [α]; field_simp [hc₂_pos.ne']; ring
    calc ‖y t‖ ^ 2 ≤ (c₂ / c₁) * Δ ^ 2 * Real.exp (-(1 / (2 * c₂) * t)) := h2
      _ = (κ * Real.exp (α * t)) ^ 2 := by
          dsimp [κ]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hc₂_pos hc₁_pos).le, hexp_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- **Large-Basin Counterexample for Quadratic Fast Terms**: for the 1D system $\dot{y} = -y + y^2$,
$\dot{x} = 0$ ($T(x) = -1$ Hurwitz, $B(y, y) = y^2$, $C = 0$, $g = 0$), at radius $\Delta = 1$ the
constant trajectory $y(t) = 1$ satisfies $\|y(t)\| \le \Delta$ for all $t \ge 0$, yet there do NOT
exist $\kappa > 0$ and $\alpha < 0$ with $d((x(t), y(t)), M) \le \kappa e^{\alpha t}$ for all $t
\ge 0$. -/
theorem erratum_thm_attraction_large_delta_equilibrium :
    ∃ (snf : SchurNormalFormData 1 1) (x : ℝ → EuclideanSpace ℝ (Fin 1))
      (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ x₀, (snf.T x₀).IsRealSchurForm ∧ (snf.T x₀).IsHurwitzStable) ∧
      (∀ ε : ℝ, snf.IsFastTrajectory ε x y Set.univ) ∧
      (∀ t : ℝ, ‖y t‖ ≤ (1 : ℝ)) ∧
      ¬ ∃ (κ α : ℝ), 0 < κ ∧ α < 0 ∧
          ∀ t ≥ (0 : ℝ),
            Metric.infDist (WithLp.toLp 2 (x t, y t)) (zeroFastManifoldL2 1 1) ≤
              κ * Real.exp (α * t) := by
  let bil : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj 0)
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj 0) (EuclideanSpace.single 0 1))
  let snf : SchurNormalFormData 1 1 := ⟨fun _ ↦ -1, fun _ _ _ ↦ bil, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0⟩
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  have hy_norm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  refine ⟨snf, x, y, ?_, ?_, fun _ ↦ hy_norm.le, ?_⟩
  · exact fun x₀ ↦ ⟨(Matrix.isCanonicalRealSchurForm_iff.mpr fun i j hlt ↦ by
      fin_cases i; fin_cases j; simp at hlt).isRealSchurForm, Matrix.isHurwitzStable_neg_one⟩
  · intro ε t _
    refine ⟨by simpa [snf, x] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1)), ?_⟩
    rw [show snf.fastRHS (x t) (y t) ε = 0 by
      ext i; fin_cases i; simp [SchurNormalFormData.fastRHS, snf, bil, y, EuclideanSpace.proj]]
    exact hasDerivAt_const t _
  · rintro ⟨κ, α, _, hα, hdecay⟩
    have htend : Tendsto (fun t : ℝ ↦ κ * Real.exp (α * t)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hα))
    obtain ⟨t, ht_ge0, ht_lt1⟩ := (Filter.eventually_ge_atTop (0 : ℝ) |>.and
      (htend.eventually (gt_mem_nhds one_pos))).exists
    have hbd := hdecay t ht_ge0
    rw [infDist_zeroFastManifoldL2_eq_norm, hy_norm] at hbd; linarith

end SlowManifoldReductionAndAttraction

end Papers.arxiv_2402_15839
