module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
   A. Sommariva, M. Vianello, "Nonsingularity of unsymmetric Kansa matrices: random collocation
   by MultiQuadrics and Inverse MultiQuadrics", arXiv:2403.18017 (v1),
   https://arxiv.org/abs/2403.18017. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18017.CollocationMeasure
public import Papers.arxiv_2403_18017.ComplexSingularity

/-!
# Almost-Sure Nonsingularity of Random MQ and IMQ Kansa Collocation Matrices

This module completes the formalization of R. Cavoretto, F. Dell'Accio, A. De Rossi,
A. Sommariva, and M. Vianello, *Nonsingularity of unsymmetric Kansa matrices: random collocation
by MultiQuadrics and Inverse MultiQuadrics* (`arXiv:2403.18017v1`), under standard Lean axioms.

Combining deterministic boundary interpolation unisolvence ($n = 0$), real analyticity of the
augmented Kansa determinant $\delta(P) = \det(\tilde{K}(P))$, complex branch-point non-vanishing
for $n = 0 \to 1$ and $n \to n + 2$, Mityagin's zero-set theorem for probability densities
$\sigma \in L^1_+(\Omega)$, and Tonelli/Fubini disintegration on finite product tuples, we prove
that unsymmetric MultiQuadric (MQ) and Inverse MultiQuadric (IMQ) Kansa collocation matrices for
the Dirichlet Poisson problem on any open connected domain $\Omega \subseteq \mathbb{R}^d$ are
almost surely invertible for every $m \ge 1$ and every $n \ge 0$.

## Main declarations

* **Continuity and openness of nonsingular collocation configurations**:
  `continuous_kansaMatrix_det_powerQuadricProfile`, `continuous_mqKansaMatrix_det`,
  `continuous_imqKansaMatrix_det`, `isOpen_setOf_mqKansaMatrix_det_ne_zero`,
  `isOpen_setOf_imqKansaMatrix_det_ne_zero`.
* **Product-measure almost-sure nonsingularity**:
  `ae_pi_det_mqKansaMatrix_ne_zero`, `ae_pi_isUnit_mqKansaMatrix`,
  `ae_pi_det_imqKansaMatrix_ne_zero`, `ae_pi_isUnit_imqKansaMatrix`.
* **Main i.i.d. random collocation theorems and discrete Poisson unique solvability**:
  `mqKansaMatrix_det_ne_zero_ae`, `mqKansaMatrix_isUnit_ae`,
  `imqKansaMatrix_det_ne_zero_ae`, `imqKansaMatrix_isUnit_ae`,
  `ae_forall_mqKansaMatrix_det_ne_zero`, `ae_forall_mqKansaMatrix_isUnit`,
  `ae_forall_imqKansaMatrix_det_ne_zero`, `ae_forall_imqKansaMatrix_isUnit`,
  `ae_existsUnique_solvesDiscreteDirichletPoisson_mq`,
  `ae_existsUnique_solvesDiscreteDirichletPoisson_imq`.
* **Three-dimensional unit-ball non-vacuity and deterministic collocation sequence existence**:
  `ae_forall_unitBall3D_mq_and_imq_isUnit`, `exists_seq_mem_and_forall_mq_imq_isUnit`.

## Source correspondence

* Section 2, Theorem 1 (lines 188--193): `mqKansaMatrix_det_ne_zero_ae`, `mqKansaMatrix_isUnit_ae`,
  `imqKansaMatrix_det_ne_zero_ae`, `imqKansaMatrix_isUnit_ae`, and simultaneous all-$n$ forms
  `ae_forall_mqKansaMatrix_isUnit`, `ae_forall_imqKansaMatrix_isUnit`, together with discrete
  Dirichlet Poisson unique solvability (`\eqref{poisson_disc}`, `\eqref{Kansa-system}`) in
  `ae_existsUnique_solvesDiscreteDirichletPoisson_mq` and
  `ae_existsUnique_solvesDiscreteDirichletPoisson_imq`.
* Section 2, Proof of Theorem 1 (lines 198--315): strong induction over finite product measures in
  `ae_pi_det_mqKansaMatrix_ne_zero` and `ae_pi_det_imqKansaMatrix_ne_zero`, together with the
  uniform three-dimensional ball benchmark (lines 195--196) in
  `ae_forall_unitBall3D_mq_and_imq_isUnit` and deterministic sequence extraction in
  `exists_seq_mem_and_forall_mq_imq_isUnit`.

## Formalization Notes

None.
-/

public section

open Filter Function Laplacian MeasureTheory Metric Set
open scoped Matrix Topology

namespace Papers.arxiv_2403_18017

/-! ### 1. Continuity and Openness of Nonsingular Kansa Collocation Configurations -/

private theorem continuous_matrix_det {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {M : X → Matrix ι ι ℝ} (hM : ∀ r c : ι, Continuous fun x ↦ M x r c) :
    Continuous fun x ↦ (M x).det := by
  have hdet : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : ι, M x (σ r) r :=
    funext fun x ↦ Matrix.det_apply' (M x)
  rw [hdet]; fun_prop

private theorem continuous_kansaMatrix_entry_powerQuadricProfile {d n m : ℕ} (s ε : ℝ)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (r c : Fin n ⊕ Fin m) :
    Continuous fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦
      kansaMatrix (powerQuadricProfile s ε) P Q r c := by
  rcases r with i | h <;> rcases c with j | k
  · have heq : (fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦
        kansaMatrix (powerQuadricProfile s ε) P Q (Sum.inl i) (Sum.inl j)) =
        fun P ↦ 2 * ε ^ 2 * s * (1 + (ε * ‖P i - P j‖) ^ 2) ^ (s - 2) *
          ((d : ℝ) + ((d : ℝ) + 2 * s - 2) * (ε * ‖P i - P j‖) ^ 2) :=
      funext fun P ↦ by rw [kansaMatrix_inl_inl, ← funext (powerQuadricBasis_def s ε (P j)),
        laplacian_powerQuadricBasis]
    rw [heq]
    have hnorm : Continuous fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖P i - P j‖ :=
      ((continuous_apply i).sub (continuous_apply j)).norm
    have hquad : Continuous fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦
        1 + (ε * ‖P i - P j‖) ^ 2 :=
      continuous_const.add ((continuous_const.mul hnorm).pow 2)
    have hrpow : Continuous fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (1 + (ε * ‖P i - P j‖) ^ 2) ^ (s - 2) :=
      hquad.rpow_const fun _ ↦ Or.inl (by positivity)
    exact (continuous_const.mul hrpow).mul
      (continuous_const.add (continuous_const.mul ((continuous_const.mul hnorm).pow 2)))
  · have heq : (fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦
        kansaMatrix (powerQuadricProfile s ε) P Q (Sum.inl i) (Sum.inr k)) =
        fun P ↦ Δ (powerQuadricBasis s ε (Q k)) (P i) :=
      funext fun P ↦ by rw [kansaMatrix_inl_inr, ← funext (powerQuadricBasis_def s ε (Q k))]
    rw [heq]
    exact (analyticOnNhd_laplacian_powerQuadricBasis s ε (Q k)).continuous.comp (continuous_apply i)
  · have heq : (fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦
        kansaMatrix (powerQuadricProfile s ε) P Q (Sum.inr h) (Sum.inl j)) =
        fun P ↦ powerQuadricBasis s ε (Q h) (P j) :=
      funext fun P ↦ by rw [kansaMatrix_inr_inl, radialBasis_symm, powerQuadricBasis_def]
    rw [heq]
    exact (analyticOnNhd_powerQuadricBasis s ε (Q h)).continuous.comp (continuous_apply j)
  · have heq : (fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦
        kansaMatrix (powerQuadricProfile s ε) P Q (Sum.inr h) (Sum.inr k)) =
        fun _ ↦ radialBasis (powerQuadricProfile s ε) (Q k) (Q h) :=
      funext fun P ↦ kansaMatrix_inr_inr (powerQuadricProfile s ε) P Q h k
    rw [heq]; exact continuous_const

/-- Joint continuity of the Kansa collocation determinant associated with `powerQuadricProfile s ε`
as a function of the interior collocation tuple $P : \mathrm{Fin}\,n \to \mathbb{R}^d$. -/
theorem continuous_kansaMatrix_det_powerQuadricProfile {d n m : ℕ} (s ε : ℝ)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (kansaMatrix (powerQuadricProfile s ε) P Q).det) :=
  continuous_matrix_det (continuous_kansaMatrix_entry_powerQuadricProfile s ε Q)

/-- Continuity of the MultiQuadric Kansa determinant $(P_1, \dots, P_n) \mapsto \det(K_n)$ on
$(\mathbb{R}^d)^n$. -/
theorem continuous_mqKansaMatrix_det {d n m : ℕ} (ε : ℝ)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦ (mqKansaMatrix ε P Q).det) := by
  have heq : (fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦ (mqKansaMatrix ε P Q).det) =
      fun P ↦ (kansaMatrix (powerQuadricProfile (1 / 2) ε) P Q).det :=
    funext fun P ↦ by rw [mqKansaMatrix_def, funext (mqProfile_eq_powerQuadricProfile ε)]
  rw [heq]; exact continuous_kansaMatrix_det_powerQuadricProfile (1 / 2) ε Q

/-- Continuity of the Inverse MultiQuadric Kansa determinant $(P_1, \dots, P_n) \mapsto \det(K_n)$
on $(\mathbb{R}^d)^n$. -/
theorem continuous_imqKansaMatrix_det {d n m : ℕ} (ε : ℝ)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦ (imqKansaMatrix ε P Q).det) := by
  have heq : (fun P : Fin n → EuclideanSpace ℝ (Fin d) ↦ (imqKansaMatrix ε P Q).det) =
      fun P ↦ (kansaMatrix (powerQuadricProfile (-1 / 2) ε) P Q).det :=
    funext fun P ↦ by rw [imqKansaMatrix_def, funext (imqProfile_eq_powerQuadricProfile ε)]
  rw [heq]; exact continuous_kansaMatrix_det_powerQuadricProfile (-1 / 2) ε Q

/-- Openness of the nonsingular MultiQuadric interior collocation configuration locus in
$(\mathbb{R}^d)^n$. -/
theorem isOpen_setOf_mqKansaMatrix_det_ne_zero {d n m : ℕ} (ε : ℝ)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsOpen {P : Fin n → EuclideanSpace ℝ (Fin d) | (mqKansaMatrix ε P Q).det ≠ 0} :=
  isOpen_ne_fun (continuous_mqKansaMatrix_det ε Q) continuous_const

/-- Openness of the nonsingular Inverse MultiQuadric interior collocation configuration locus in
$(\mathbb{R}^d)^n$. -/
theorem isOpen_setOf_imqKansaMatrix_det_ne_zero {d n m : ℕ} (ε : ℝ)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsOpen {P : Fin n → EuclideanSpace ℝ (Fin d) | (imqKansaMatrix ε P Q).det ≠ 0} :=
  isOpen_ne_fun (continuous_imqKansaMatrix_det ε Q) continuous_const

/-! ### 2. Product-Measure Almost-Sure Nonsingularity -/

private theorem ae_pi_det_kansaMatrix_ne_zero_of_steps {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {Q : Fin m → EuclideanSpace ℝ (Fin d)} (hQ_mem : ∀ h, Q h ∈ frontier Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) (φ : ℝ → ℝ)
    (hopen : ∀ k, IsOpen {P : Fin k → EuclideanSpace ℝ (Fin d) | (kansaMatrix φ P Q).det ≠ 0})
    (han : ∀ {k} (P_int : Fin k → EuclideanSpace ℝ (Fin d)),
      AnalyticOnNhd ℝ (fun P ↦ (augmentedKansaMatrix φ P_int Q P).det) Set.univ)
    (hzero : (kansaBoundaryEvalBlock φ Q).det ≠ 0)
    (hone : ∀ P_int : Fin 0 → EuclideanSpace ℝ (Fin d),
      ∃ P ∈ Ω, (augmentedKansaMatrix φ P_int Q P).det ≠ 0)
    (hstep : ∀ {k} {P_prev : Fin k → EuclideanSpace ℝ (Fin d)}
      {P_last : EuclideanSpace ℝ (Fin d)},
      (kansaMatrix φ P_prev Q).det ≠ 0 → (∀ j, P_prev j ≠ P_last) → (∀ h, Q h ≠ P_last) →
        ∃ P ∈ Ω, (augmentedKansaMatrix φ (Fin.snoc P_prev P_last) Q P).det ≠ 0)
    (n : ℕ) :
    ∀ᵐ P ∂Measure.pi (fun _ : Fin n ↦ densityMeasure Ω σ), (kansaMatrix φ P Q).det ≠ 0 := by
  have hd : 0 < d := pos_dim_of_frontier_nodes hm hQ_mem
  let ν := densityMeasure Ω σ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_densityMeasure hσ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ae_of_all _ fun P ↦ by rw [det_kansaMatrix_zero]; exact hzero
    | 1 =>
      refine ae_pi_fin_succ_of_snoc_pred ν (hopen 1).measurableSet (ae_of_all _ fun P_int ↦ ?_)
      filter_upwards [ae_ne_zero_of_densityMeasure_of_analyticOnNhd (σ := σ) hΩ_open hΩ_conn
        ((han P_int).mono (Set.subset_univ Ω)) (hone P_int)] with x hx
      rwa [kansaMatrix_snoc_eq_augmentedKansaMatrix]
    | k + 2 =>
      refine ae_pi_fin_succ_of_snoc_pred ν (hopen (k + 2)).measurableSet ?_
      filter_upwards [ae_pi_fin_init ν (ih k (by omega)),
        ae_pi_last_mem_and_ne_nodes hΩ_open hσ hd Q] with P_int hdet_prev ⟨_, hne_P, hne_Q⟩
      have hne_aug : ∃ P ∈ Ω, (augmentedKansaMatrix φ P_int Q P).det ≠ 0 := by
        rw [← Fin.snoc_init_self P_int]
        exact hstep hdet_prev (fun j ↦ (hne_P j).symm) (fun h ↦ (hne_Q h).symm)
      filter_upwards [ae_ne_zero_of_densityMeasure_of_analyticOnNhd (σ := σ) hΩ_open hΩ_conn
        ((han P_int).mono (Set.subset_univ Ω)) hne_aug] with x hx
      rwa [kansaMatrix_snoc_eq_augmentedKansaMatrix]

/-- Under the $n$-fold product measure of any probability density $\sigma \in L^1_+(\Omega)$ on an
open connected domain $\Omega \subseteq \mathbb{R}^d$, with $m \ge 1$ pairwise distinct boundary
nodes $Q_h \in \partial\Omega$ and $\varepsilon > 0$, $\det(K_n^{\mathrm{MQ}}) \ne 0$ almost surely.
-/
theorem ae_pi_det_mqKansaMatrix_ne_zero {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) (n : ℕ) :
    ∀ᵐ P ∂Measure.pi (fun _ : Fin n ↦ densityMeasure Ω σ), (mqKansaMatrix ε P Q).det ≠ 0 := by
  have hd : 0 < d := pos_dim_of_frontier_nodes hm hQ_mem
  have hbdry : kansaBoundaryEvalBlock (mqProfile ε) Q = mqBoundaryMatrix ε Q := by
    ext h k; rw [kansaBoundaryEvalBlock_apply, mqBoundaryMatrix_apply, radialBasis_apply,
      mqProfile_def]
  have hae := ae_pi_det_kansaMatrix_ne_zero_of_steps hm hΩ_open hΩ_conn hQ_mem hσ (mqProfile ε)
    (fun k ↦ by
      simpa only [← mqKansaMatrix_def] using isOpen_setOf_mqKansaMatrix_det_ne_zero (n := k) ε Q)
    (fun P_int ↦ analyticOnNhd_det_augmentedKansaMatrix_mqProfile ε P_int Q)
    (hbdry ▸ det_mqBoundaryMatrix_ne_zero hε hQ_inj)
    (fun P_int ↦ exists_mem_det_augmentedKansaMatrix_zero_mq_ne_zero hd hm hΩ_open
      hΩ_conn.nonempty hε P_int hQ_inj)
    (fun hdet hP hQ ↦ exists_mem_det_augmentedKansaMatrix_snoc_mq_ne_zero hd hΩ_open
      hΩ_conn.nonempty hε (by rwa [mqKansaMatrix_def]) hP hQ) n
  filter_upwards [hae] with P hP; rwa [mqKansaMatrix_def]

/-- Product-measure almost-sure invertibility of the MultiQuadric Kansa collocation matrix. -/
theorem ae_pi_isUnit_mqKansaMatrix {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) (n : ℕ) :
    ∀ᵐ P ∂Measure.pi (fun _ : Fin n ↦ densityMeasure Ω σ), IsUnit (mqKansaMatrix ε P Q) := by
  filter_upwards [ae_pi_det_mqKansaMatrix_ne_zero hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ n]
    with P hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit

/-- Under the $n$-fold product measure of any probability density $\sigma \in L^1_+(\Omega)$ on an
open connected domain $\Omega \subseteq \mathbb{R}^d$, with $m \ge 1$ pairwise distinct boundary
nodes $Q_h \in \partial\Omega$ and $\varepsilon > 0$, $\det(K_n^{\mathrm{IMQ}}) \ne 0$ almost
surely. -/
theorem ae_pi_det_imqKansaMatrix_ne_zero {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) (n : ℕ) :
    ∀ᵐ P ∂Measure.pi (fun _ : Fin n ↦ densityMeasure Ω σ), (imqKansaMatrix ε P Q).det ≠ 0 := by
  have hd : 0 < d := pos_dim_of_frontier_nodes hm hQ_mem
  have hbdry : kansaBoundaryEvalBlock (imqProfile ε) Q = imqBoundaryMatrix ε Q := by
    ext h k; rw [kansaBoundaryEvalBlock_apply, imqBoundaryMatrix_apply, radialBasis_apply,
      imqProfile_def]
  have hae := ae_pi_det_kansaMatrix_ne_zero_of_steps hm hΩ_open hΩ_conn hQ_mem hσ (imqProfile ε)
    (fun k ↦ by
      simpa only [← imqKansaMatrix_def] using
        isOpen_setOf_imqKansaMatrix_det_ne_zero (n := k) ε Q)
    (fun P_int ↦ analyticOnNhd_det_augmentedKansaMatrix_imqProfile ε P_int Q)
    (hbdry ▸ det_imqBoundaryMatrix_ne_zero hε hQ_inj)
    (fun P_int ↦ exists_mem_det_augmentedKansaMatrix_zero_imq_ne_zero hd hm hΩ_open
      hΩ_conn.nonempty hε P_int hQ_inj)
    (fun hdet hP hQ ↦ exists_mem_det_augmentedKansaMatrix_snoc_imq_ne_zero hd hΩ_open
      hΩ_conn.nonempty hε (by rwa [imqKansaMatrix_def]) hP hQ) n
  filter_upwards [hae] with P hP; rwa [imqKansaMatrix_def]

/-- Product-measure almost-sure invertibility of the Inverse MultiQuadric Kansa collocation
matrix. -/
theorem ae_pi_isUnit_imqKansaMatrix {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) (n : ℕ) :
    ∀ᵐ P ∂Measure.pi (fun _ : Fin n ↦ densityMeasure Ω σ), IsUnit (imqKansaMatrix ε P Q) := by
  filter_upwards [ae_pi_det_imqKansaMatrix_ne_zero hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ n]
    with P hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit

/-! ### 3. Almost-Sure Nonsingularity and Solvability for i.i.d. Collocation Sequences -/

/-- **Almost-sure nonsingularity of random MultiQuadric Kansa collocation (determinant form)**:
for any $m \ge 1$ pairwise distinct boundary nodes $Q_h \in \partial\Omega$ on an open connected
domain $\Omega \subseteq \mathbb{R}^d$, any $\varepsilon > 0$, any probability density
$\sigma \in L^1_+(\Omega)$, any i.i.d. interior collocation sequence $P$ with marginal law
`densityMeasure Ω σ`, and any $n \ge 0$, $\det(K_n^{\mathrm{MQ}}) \ne 0$ almost surely. -/
theorem mqKansaMatrix_det_ne_zero_ae {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) (n : ℕ) :
    ∀ᵐ ω ∂ℙ, (mqKansaMatrix ε (fun i : Fin n ↦ P i ω) Q).det ≠ 0 :=
  IsIIDSample.ae_fin_prefix hP
    (ae_pi_det_mqKansaMatrix_ne_zero hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ n)

/-- **Almost-sure invertibility of random MultiQuadric Kansa collocation** for any fixed interior
collocation size $n \in \mathbb{N}$ along an i.i.d. interior collocation sequence. -/
theorem mqKansaMatrix_isUnit_ae {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) (n : ℕ) :
    ∀ᵐ ω ∂ℙ, IsUnit (mqKansaMatrix ε (fun i : Fin n ↦ P i ω) Q) :=
  IsIIDSample.ae_fin_prefix hP
    (ae_pi_isUnit_mqKansaMatrix hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ n)

/-- **Almost-sure nonsingularity of random Inverse MultiQuadric Kansa collocation (determinant
form)** for any fixed interior collocation size $n \in \mathbb{N}$ along an i.i.d. sequence. -/
theorem imqKansaMatrix_det_ne_zero_ae {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) (n : ℕ) :
    ∀ᵐ ω ∂ℙ, (imqKansaMatrix ε (fun i : Fin n ↦ P i ω) Q).det ≠ 0 :=
  IsIIDSample.ae_fin_prefix hP
    (ae_pi_det_imqKansaMatrix_ne_zero hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ n)

/-- **Almost-sure invertibility of random Inverse MultiQuadric Kansa collocation** for any fixed
interior collocation size $n \in \mathbb{N}$ along an i.i.d. interior collocation sequence. -/
theorem imqKansaMatrix_isUnit_ae {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) (n : ℕ) :
    ∀ᵐ ω ∂ℙ, IsUnit (imqKansaMatrix ε (fun i : Fin n ↦ P i ω) Q) :=
  IsIIDSample.ae_fin_prefix hP
    (ae_pi_isUnit_imqKansaMatrix hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ n)

/-- Simultaneous almost-sure non-vanishing of $\det(K_n^{\mathrm{MQ}})$ across all
$n \in \mathbb{N}$ along an i.i.d. collocation sequence. -/
theorem ae_forall_mqKansaMatrix_det_ne_zero {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ n : ℕ, (mqKansaMatrix ε (fun i : Fin n ↦ P i ω) Q).det ≠ 0 :=
  ae_all_iff.mpr (mqKansaMatrix_det_ne_zero_ae hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ hP)

/-- Simultaneous almost-sure invertibility of $K_n^{\mathrm{MQ}}$ across all $n \in \mathbb{N}$
along an i.i.d. collocation sequence. -/
theorem ae_forall_mqKansaMatrix_isUnit {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ n : ℕ, IsUnit (mqKansaMatrix ε (fun i : Fin n ↦ P i ω) Q) :=
  ae_all_iff.mpr (mqKansaMatrix_isUnit_ae hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ hP)

/-- Simultaneous almost-sure non-vanishing of $\det(K_n^{\mathrm{IMQ}})$ across all
$n \in \mathbb{N}$ along an i.i.d. collocation sequence. -/
theorem ae_forall_imqKansaMatrix_det_ne_zero {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ n : ℕ, (imqKansaMatrix ε (fun i : Fin n ↦ P i ω) Q).det ≠ 0 :=
  ae_all_iff.mpr (imqKansaMatrix_det_ne_zero_ae hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ hP)

/-- Simultaneous almost-sure invertibility of $K_n^{\mathrm{IMQ}}$ across all $n \in \mathbb{N}$
along an i.i.d. collocation sequence. -/
theorem ae_forall_imqKansaMatrix_isUnit {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ n : ℕ, IsUnit (imqKansaMatrix ε (fun i : Fin n ↦ P i ω) Q) :=
  ae_all_iff.mpr (imqKansaMatrix_isUnit_ae hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ hP)

/-- **Almost-sure unique solvability of MultiQuadric discrete Dirichlet Poisson collocation** across
all interior collocation sizes $n \in \mathbb{N}$ and right-hand sides $f, g$. -/
theorem ae_existsUnique_solvesDiscreteDirichletPoisson_mq {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ),
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        SolvesDiscreteDirichletPoisson (mqProfile ε) (fun i : Fin n ↦ P i ω) Q f g cd.1 cd.2 := by
  have hcd : ∀ A : EuclideanSpace ℝ (Fin d), ContDiff ℝ 2 (radialBasis (mqProfile ε) A) := fun A ↦
    funext (mqBasis_def ε A) ▸ contDiff_mqBasis ε A
  filter_upwards [ae_forall_mqKansaMatrix_isUnit hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ hP]
    with ω hω n f g
  have hK : IsUnit (kansaMatrix (mqProfile ε) (fun i : Fin n ↦ P i ω) Q) := by
    rw [← mqKansaMatrix_def]; exact hω n
  exact existsUnique_solvesDiscreteDirichletPoisson_of_isUnit hcd hK f g

/-- **Almost-sure unique solvability of Inverse MultiQuadric discrete Dirichlet Poisson
collocation** across all interior collocation sizes $n \in \mathbb{N}$ and right-hand sides $f, g$.
-/
theorem ae_existsUnique_solvesDiscreteDirichletPoisson_imq {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ)
    {Θ : Type*} [MeasurableSpace Θ] {ℙ : Measure Θ} {P : ℕ → Θ → EuclideanSpace ℝ (Fin d)}
    (hP : ProbabilityTheory.IsIIDSample P (densityMeasure Ω σ) ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ),
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        SolvesDiscreteDirichletPoisson (imqProfile ε) (fun i : Fin n ↦ P i ω) Q f g cd.1 cd.2 := by
  have hcd : ∀ A : EuclideanSpace ℝ (Fin d), ContDiff ℝ 2 (radialBasis (imqProfile ε) A) := fun A ↦
    funext (imqBasis_def ε A) ▸ contDiff_imqBasis ε A
  filter_upwards [ae_forall_imqKansaMatrix_isUnit hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ hP]
    with ω hω n f g
  have hK : IsUnit (kansaMatrix (imqProfile ε) (fun i : Fin n ↦ P i ω) Q) := by
    rw [← imqKansaMatrix_def]; exact hω n
  exact existsUnique_solvesDiscreteDirichletPoisson_of_isUnit hcd hK f g

/-! ### 4. 3D Unit-Ball Non-Vacuity and Deterministic Collocation Sequence Existence -/

/-- Concrete three-dimensional benchmark on the open unit ball $B(0, 1) \subset \mathbb{R}^3$ with
uniform interior density and antipodal boundary nodes $\pm e_1$: for every $\varepsilon > 0$,
almost every uniform random trajectory $\omega \in (\mathbb{R}^3)^{\mathbb{N}}$ yields
simultaneously invertible MultiQuadric and Inverse MultiQuadric Kansa matrices at all $n \ge 0$. -/
theorem ae_forall_unitBall3D_mq_and_imq_isUnit {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂uniformBall3DSampleMeasure, ∀ n : ℕ,
      IsUnit (mqKansaMatrix ε (fun i : Fin n ↦ ω i) antipodalBall3DBoundary) ∧
        IsUnit (imqKansaMatrix ε (fun i : Fin n ↦ ω i) antipodalBall3DBoundary) := by
  have hm : 1 ≤ 2 := by decide
  filter_upwards [ae_forall_mqKansaMatrix_isUnit hm isOpen_unitBall3D isConnected_unitBall3D hε
      antipodalBall3DBoundary_mem_frontier injective_antipodalBall3DBoundary
      isProbabilityDensityOn_uniformBall3DDensity isIIDSample_uniformBall3DSampleMeasure,
    ae_forall_imqKansaMatrix_isUnit hm isOpen_unitBall3D isConnected_unitBall3D hε
      antipodalBall3DBoundary_mem_frontier injective_antipodalBall3DBoundary
      isProbabilityDensityOn_uniformBall3DDensity isIIDSample_uniformBall3DSampleMeasure]
    with ω hmq himq n
  exact ⟨hmq n, himq n⟩

/-- **Deterministic unisolvent collocation sequence existence**: on any open connected domain
$\Omega \subseteq \mathbb{R}^d$ admitting a probability density $\sigma \in L^1_+(\Omega)$, for any
$m \ge 1$ pairwise distinct boundary nodes $Q_h \in \partial\Omega$ and any shape parameter
$\varepsilon > 0$, there exists an injective sequence of interior points $P : \mathbb{N} \to \Omega$
such that both the MultiQuadric and Inverse MultiQuadric Kansa matrices on $(P_0, \dots, P_{n-1})$
and $Q$ are simultaneously invertible for every $n \in \mathbb{N}$. -/
theorem exists_seq_mem_and_forall_mq_imq_isUnit {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ_mem : ∀ h, Q h ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) :
    ∃ P : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ i, P i ∈ Ω) ∧ Function.Injective P ∧
        ∀ n : ℕ, IsUnit (mqKansaMatrix ε (fun i : Fin n ↦ P i) Q) ∧
          IsUnit (imqKansaMatrix ε (fun i : Fin n ↦ P i) Q) := by
  have hd : 0 < d := pos_dim_of_frontier_nodes hm hQ_mem
  let ν := densityMeasure Ω σ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_densityMeasure hσ
  let ℙ := Measure.infinitePi (Function.const ℕ ν)
  have hP : ProbabilityTheory.IsIIDSample
      (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω i) ν ℙ :=
    ProbabilityTheory.isIIDSample_eval_infinitePi ν
  have : IsProbabilityMeasure ℙ := hP.isProbabilityMeasure_left
  have hnodes : ∀ᵐ ω ∂ℙ, ∀ j : ℕ, ω j ∈ Ω ∧ ∀ r : Fin j, ω j ≠ ω r := by
    refine ae_all_iff.mpr fun j ↦ ?_
    filter_upwards [IsIIDSample.ae_fin_prefix hP
      (ae_pi_last_mem_and_ne_nodes (n := j) hΩ_open hσ hd Q)] with ω ⟨hmem, hne, _⟩
    exact ⟨hmem, hne⟩
  have hae : ∀ᵐ ω ∂ℙ, (∀ i, ω i ∈ Ω) ∧ Function.Injective ω ∧
      ∀ n : ℕ, IsUnit (mqKansaMatrix ε (fun i : Fin n ↦ ω i) Q) ∧
        IsUnit (imqKansaMatrix ε (fun i : Fin n ↦ ω i) Q) := by
    filter_upwards [hnodes,
      ae_forall_mqKansaMatrix_isUnit hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ hP,
      ae_forall_imqKansaMatrix_isUnit hm hΩ_open hΩ_conn hε hQ_mem hQ_inj hσ hP]
      with ω hω hmq himq
    refine ⟨fun i ↦ (hω i).1, fun i j hij ↦ ?_, fun n ↦ ⟨hmq n, himq n⟩⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ((hω j).2 ⟨i, hlt⟩ hij.symm).elim
    · rfl
    · exact ((hω i).2 ⟨j, hgt⟩ hij).elim
  exact hae.exists

end Papers.arxiv_2403_18017
