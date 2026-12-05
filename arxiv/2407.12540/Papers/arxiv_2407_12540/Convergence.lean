module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Izzo, Eleonora Messina, Mario
   Pezzella, Antonia Vecchio, "Modified Patankar Linear Multistep methods for
   production-destruction systems", arXiv:2407.12540 (v1), https://arxiv.org/abs/2407.12540,
   DOI: https://doi.org/10.1007/s10915-025-02804-5. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12540.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2407_12540.Consistency
import Papers.arxiv_2407_12540.SchemeProperties
import Papers.arxiv_2407_12540.TransferAndRegularity

/-!
# Global Order-$p$ Convergence of MPLM Methods (`thm:Convergence`)

Formalization of global order-$p$ convergence (`thm:Convergence`) for $h$-dependent and
$h$-independent Patankar weight denominator (PWD) families together with the Erratum 4
oscillating-PWD unbounded-derivative counterexample from Section 3 of Izzo, Messina, Pezzella,
and Vecchio (`arXiv:2407.12540`).

## Main declarations

* `Papers.arxiv_2407_12540.mplmIterate_convergence_of_pwd_family`
* `Papers.arxiv_2407_12540.mplmIterate_convergence_of_sigma`
* `Papers.arxiv_2407_12540.exists_oscillating_pwd_unbounded_fderiv`

## Source correspondence

* `Izzo_Messina_Pezzella_Vecchio.tex`:
  - Section 3:
    `mplmIterate_convergence_of_pwd_family`, `mplmIterate_convergence_of_sigma`.

## Formalization Notes

* **Erratum 4 (`\label{thm:Convergence}` applied to `h`-dependent PWDs)**:
  When `\label{thm:Convergence}` is applied to an $h$-dependent family of PWDs $\sigma^n_h$ (as in
  `\label{thm:sigma_embedding}`), $C^1$ regularity for each fixed $h > 0$ does not rule out
  derivatives blowing up as $h \to 0^+$. `exists_oscillating_pwd_unbounded_fderiv` constructs a
  family $\sigma_h(x) = x_0 (1 + \frac{1}{2} h^p \sin(x_0 / h^{2p}))$ that is positive, $C^\infty$,
  and satisfies `\eqref{eq:cond_sigma}` of order $p$, while $\|D\sigma_h(1)\| \ge (2 h^p)^{-1}$
  grows without bound as $h \to 0^+$. `mplmIterate_convergence_of_pwd_family` supplies the uniform
  positive lower bound $\sigma_{\min} > 0$ and uniform $C^1$ derivative bound $L_\sigma \ge 0$ on
  $\Omega^k$.
-/

public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2407_12540

/-! ### 1. Auxiliary Compactness and Derivative Helpers -/

section AuxRegularity

private lemma compactOmega_eq_pi {N : ℕ} (μ η : ℝ) :
    compactOmega N μ η = Set.univ.pi (fun _ : Fin N ↦ Set.Icc μ η) := by
  ext z; rw [mem_compactOmega_iff, Set.mem_univ_pi]; exact ⟨fun h i ↦ h i, fun h i ↦ h i⟩

private lemma isCompact_compactOmega {N : ℕ} (μ η : ℝ) : IsCompact (compactOmega N μ η) :=
  (compactOmega_eq_pi μ η) ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_compactOmega_pi {l N : ℕ} (μ η : ℝ) :
    IsCompact (Set.univ.pi (fun _ : Fin l ↦ compactOmega N μ η)) :=
  isCompact_univ_pi fun _ ↦ isCompact_compactOmega μ η

private lemma prod_compactOmega_pi_props {k N : ℕ} {μ η : ℝ} (hμη : μ < η) :
    let SΩ : Set (Fin k → Fin N → ℝ) := Set.univ.pi (fun _ ↦ compactOmega N μ η)
    let Ω : Set (Fin N → ℝ) := compactOmega N μ η
    Convex ℝ (SΩ ×ˢ Ω) ∧ UniqueDiffOn ℝ (SΩ ×ˢ Ω) ∧ SΩ ×ˢ Ω ⊆ closure (interior (SΩ ×ˢ Ω)) := by
  intro SΩ Ω
  obtain ⟨hS_conv, hS_ud, hS_cl⟩ := closure_interior_compactOmega_pi (l := k) (N := N) hμη
  have hΩ_eq := compactOmega_eq_pi (N := N) μ η
  have hΩ_conv : Convex ℝ Ω := by
    dsimp [Ω]; rw [hΩ_eq]; exact convex_pi fun _ _ ↦ convex_Icc μ η
  have hΩ_ud : UniqueDiffOn ℝ Ω := by
    dsimp [Ω]; rw [hΩ_eq]; exact UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc hμη
  have hΩ_cl : Ω ⊆ closure (interior Ω) := by
    let p₀ : Fin N → ℝ := fun _ ↦ (μ + η) / 2
    have hp₀ : p₀ ∈ interior Ω := by
      dsimp [Ω]; rw [hΩ_eq, interior_pi_set Set.finite_univ]; intro i _; rw [interior_Icc]
      exact ⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩
    rw [hΩ_conv.closure_interior_eq_closure_of_nonempty_interior ⟨p₀, hp₀⟩]; exact subset_closure
  refine ⟨Convex.prod hS_conv hΩ_conv, UniqueDiffOn.prod hS_ud hΩ_ud, ?_⟩
  rw [interior_prod_eq, closure_prod_eq]; exact Set.prod_mono hS_cl hΩ_cl

private lemma norm_proj_le {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [Fintype ι] (i : ι) :
    ‖(ContinuousLinearMap.proj (R := ℝ) i : (∀ j, E j) →L[ℝ] E i)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
    (norm_le_pi_norm v i).trans_eq (one_mul _).symm

private lemma fderiv_proj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {F : Fin N → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] {g : E → ∀ i, F i} {x u : E}
    (hg : DifferentiableAt ℝ g x) (i : Fin N) :
    fderiv ℝ (fun z ↦ g z i) x u = fderiv ℝ g x u i := by
  have hp := (ContinuousLinearMap.proj (R := ℝ) i : (∀ j, F j) →L[ℝ] F i).hasFDerivAt (x := g x)
  change fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) i : (∀ j, F j) →L[ℝ] F i) ∘ g) x u = _
  rw [(hp.comp x hg.hasFDerivAt).fderiv]; rfl

private lemma fderiv_matrix_proj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {A : E → Matrix (Fin N) (Fin N) ℝ} {x u : E}
    (hA : DifferentiableAt ℝ A x) (i j : Fin N) :
    fderiv ℝ (fun z ↦ A z i j) x u = fderiv ℝ A x u i j := by
  have hApi : DifferentiableAt ℝ (fun z l m ↦ A z l m) x := hA
  exact (fderiv_proj_apply (differentiableAt_pi.mp hApi i) j).trans
    (congrFun (fderiv_proj_apply hApi i) j)

private lemma contDiffOn_prod_minus_diag_destVec {N : ℕ} {pds : ProdDestruction N}
    {Ω : Set (Fin N → ℝ)} (hprod : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.prod z i j) Ω)
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.dest z i j) Ω) (i j : Fin N) :
    ContDiffOn ℝ 1 (fun z ↦ pds.prod z i j - if i = j then pds.destVec z i else 0) Ω := by
  refine (hprod i j).sub ?_; by_cases hij : i = j
  · simp only [hij, ↓reduceIte, ProdDestruction.destVec_apply];
    exact ContDiffOn.sum fun l _ ↦ hdest j l
  · simp only [hij, ↓reduceIte]; exact contDiffOn_const

private lemma uniform_coeff_kernel_bounds {k N : ℕ} (pds : ProdDestruction N) {μ η : ℝ}
    (hμη : μ < η)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.prod z i j) (compactOmega N μ η))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.dest z i j) (compactOmega N μ η)) :
    let SΩ : Set (Fin k → Fin N → ℝ) := Set.univ.pi (fun _ : Fin k ↦ compactOmega N μ η)
    let K : (Fin k → Fin N → ℝ) → Fin k → Fin N → Fin N → ℝ :=
      fun x r i j ↦ pds.prod (x r) i j - if i = j then pds.destVec (x r) i else 0
    (∀ r i j, ContDiffOn ℝ 1 (fun x ↦ K x r i j) SΩ) ∧
      ∃ M_K ≥ 0, ∀ (r : Fin k) (i j : Fin N), ∀ x ∈ SΩ,
        |K x r i j| ≤ M_K ∧ ‖fderivWithin ℝ (fun z ↦ K z r i j) SΩ x‖ ≤ M_K := by
  intro SΩ K
  obtain ⟨hS_conv, hS_ud, _⟩ := closure_interior_compactOmega_pi (l := k) (N := N) hμη
  have hS_comp : IsCompact SΩ := isCompact_compactOmega_pi μ η
  have hS_ne : SΩ.Nonempty := ⟨fun _ _ ↦ μ, Set.mem_univ_pi.mpr fun _ ↦
    (mem_compactOmega_iff N μ η _).mpr fun _ ↦ ⟨le_rfl, hμη.le⟩⟩
  have hK_cd : ∀ r i j, ContDiffOn ℝ 1 (fun x ↦ K x r i j) SΩ := fun r i j ↦
    (contDiffOn_prod_minus_diag_destVec hprod hdest i j).comp
      (contDiff_apply ℝ (fun _ : Fin k ↦ Fin N → ℝ) r).contDiffOn (fun x hx ↦
        Set.mem_univ_pi.mp hx r)
  have hper : ∀ r i j, ∃ M_rij ≥ 0, ∀ x ∈ SΩ,
      |K x r i j| ≤ M_rij ∧ ‖fderivWithin ℝ (fun z ↦ K z r i j) SΩ x‖ ≤ M_rij := by
    intro r i j
    obtain ⟨L_rij, hL_rij, hfd_rij, _⟩ :=
      bounded_norm_fderivWithin_of_contDiffOn hS_comp hS_conv hS_ud (hK_cd r i j)
    obtain ⟨x_max, _, hx_max⟩ :=
      hS_comp.exists_isMaxOn hS_ne ((hK_cd r i j).of_le zero_le).continuousOn.abs
    exact ⟨max L_rij |K x_max r i j|, le_max_of_le_left hL_rij, fun x hx ↦
      ⟨(hx_max hx).trans (le_max_right _ _), (hfd_rij x hx).trans (le_max_left _ _)⟩⟩
  choose M_rij hM_nonneg hM_spec using hper
  let M_K : ℝ := ∑ r : Fin k, ∑ i : Fin N, ∑ j : Fin N, M_rij r i j
  refine ⟨hK_cd, M_K, Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hM_nonneg r i j, fun r i j x hx ↦ ?_⟩
  have hle_M : M_rij r i j ≤ M_K :=
    (Finset.single_le_sum (fun j' _ ↦ hM_nonneg r i j') (Finset.mem_univ j)).trans <|
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hM_nonneg r i' j')
        (Finset.mem_univ i)).trans <| Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hM_nonneg r' i' j') (Finset.mem_univ r)
  exact ⟨(hM_spec r i j x hx).1.trans hle_M, (hM_spec r i j x hx).2.trans hle_M⟩

private lemma fderiv_inv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {c L : ℝ} (hc : 0 < c) (hf_diff : DifferentiableAt ℝ f x)
    (hfx : c ≤ f x) (hfd : ‖fderiv ℝ f x‖ ≤ L) : ‖fderiv ℝ (fun z ↦ (f z)⁻¹) x‖ ≤ L / c ^ 2 := by
  have hhas := (hasDerivAt_inv (lt_of_lt_of_le hc hfx).ne').comp_hasFDerivAt x hf_diff.hasFDerivAt
  change ‖fderiv ℝ ((fun y ↦ y⁻¹) ∘ f) x‖ ≤ L / c ^ 2
  rw [hhas.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_nonneg (sq_nonneg _),
    inv_mul_eq_div]
  exact div_le_div₀ (le_trans (norm_nonneg _) hfd) hfd (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le
    hfx 2)

private lemma matrix_mulVec_norm_le_of_entry_bound {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j : Fin N, |A i j| ≤ C) (v : Fin N → ℝ) :
    ‖A *ᵥ v‖ ≤ (N : ℝ) * C * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ j : Fin N, A i j * v j| ≤ ∑ j : Fin N, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, C * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, ← Real.norm_eq_abs (v j)]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hC
    _ = (N : ℝ) * C * ‖v‖ := by simp [mul_assoc]

private lemma norm_le_of_abs_le_sum {N : ℕ} {v : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i : Fin N, |v i| ≤ C) : ‖v‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ (Real.norm_eq_abs _).trans_le (hv i)

private lemma sin_nat_mul_two_pi (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add_two_pi, ih]

private lemma cos_nat_mul_two_pi (n : ℕ) : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.cos_add_two_pi, ih]

private lemma omega_half_data {N p : ℕ} [NeZero N] {pds : ProdDestruction N}
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T))
    (hy₀ : ∀ i, 0 < y₀ i) (hp : 1 ≤ p)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.dest z i j) (omegaZero y₀))
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_le : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N, μ ≤ y t i) :
    let η : ℝ := ∑ i : Fin N, y₀ i
    μ / 2 < η ∧ compactOmega N (μ / 2) η ⊆ omegaZero y₀ ∧
      (∀ t ∈ Set.Icc 0 T, y t ∈ compactOmega N (μ / 2) η) ∧
      (∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.prod z i j) (compactOmega N (μ / 2) η)) ∧
      (∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.dest z i j) (compactOmega N (μ / 2) η)) := by
  intro η
  have hμ_le_η : μ ≤ η := by
    have h0 := hμ_le 0 ⟨le_rfl, hT.le⟩ 0; rw [(isODETrajectory_iff.mp hy).1] at h0
    exact h0.trans (Finset.single_le_sum (fun j _ ↦ (hy₀ j).le) (Finset.mem_univ (0 : Fin N)))
  have hΩ_sub : compactOmega N (μ / 2) η ⊆ omegaZero y₀ := fun z hz ↦
    (mem_omegaZero_iff y₀ z).mpr fun i ↦
      ⟨by linarith [((mem_compactOmega_iff N (μ / 2) η z).mp hz i).1],
        ((mem_compactOmega_iff N (μ / 2) η z).mp hz i).2⟩
  refine ⟨by linarith, hΩ_sub, fun t ht ↦ (mem_compactOmega_iff N (μ / 2) η (y t)).mpr fun i ↦
    ⟨by linarith [hμ_le t ht i], (odeTrajectory_mem_omegaZero pds hT.le hy hy₀ t ht i).2⟩,
    fun i j ↦ ((hprod i j).of_le (by exact_mod_cast hp)).mono hΩ_sub,
    fun i j ↦ ((hdest i j).of_le (by exact_mod_cast hp)).mono hΩ_sub⟩

end AuxRegularity

/-! ### 2. Theorem 3.5: Global Order-$p$ Convergence and Erratum 4 Witness -/

section Theorem35Convergence

private lemma global_error_step_eq {k N : ℕ} (M : MPLMMethod k) (pds : ProdDestruction N)
    (σ : (Fin k → Fin N → ℝ) → Fin N → ℝ) (y : ℝ → Fin N → ℝ)
    (y_num : ℕ → Fin N → ℝ) (h : ℝ) (n : ℕ)
    (hunit_y : IsUnit (M.stepMatrix pds h
      (σ (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)))
      (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h))))
    (hunit_num : IsUnit (M.stepMatrix pds h
      (σ (fun r ↦ y_num (n - 1 - (r : ℕ)))) (fun r ↦ y_num (n - 1 - (r : ℕ)))))
    (hy_step : y_num n = M.mplmStep pds h
      (σ (fun r ↦ y_num (n - 1 - (r : ℕ)))) (fun r ↦ y_num (n - 1 - (r : ℕ)))) :
    let y_past : Fin k → Fin N → ℝ := fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)
    let num_past : Fin k → Fin N → ℝ := fun r ↦ y_num (n - 1 - (r : ℕ))
    y ((n : ℝ) * h) - y_num n =
      (∑ r : Fin k, M.alpha r • (y_past r - num_past r)) +
        h • (∑ r : Fin k, M.beta r •
          (stepCoeffMatrix pds (σ y_past) (y_past r) *ᵥ y ((n : ℝ) * h) -
            stepCoeffMatrix pds (σ num_past) (num_past r) *ᵥ y_num n)) +
        M.localTruncationError pds σ y h n := by
  intro y_past num_past
  have hlte := stepMatrix_mulVec_sub_mplmStep_eq_localTruncationError M pds σ y h n hunit_y
  have hcomp := (mplmStep_eq_componentwise_iff M pds h (σ num_past) num_past (y_num n)
    hunit_num).mp hy_step
  ext i
  have hlte_i : (M.stepMatrix pds h (σ y_past) y_past *ᵥ
      (y ((n : ℝ) * h) - M.mplmStep pds h (σ y_past) y_past)) i =
      M.localTruncationError pds σ y h n i := congrFun hlte i
  rw [Matrix.mulVec_sub, stepMatrix_mulVec_mplmStep M pds h (σ y_past) y_past hunit_y,
    Pi.sub_apply, stepMatrix_mulVec_apply] at hlte_i
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hlte_i ⊢
  have hcomp_i := hcomp i
  have hG_eq : ∀ (x_p : Fin k → Fin N → ℝ) (w : Fin N → ℝ) (r : Fin k),
      (stepCoeffMatrix pds (σ x_p) (x_p r) *ᵥ w) i =
        ∑ j : Fin N, (pds.prod (x_p r) i j * (w j / σ x_p j) -
          pds.dest (x_p r) i j * (w i / σ x_p i)) := by
    intro x_p w r
    simp only [Matrix.mulVec, dotProduct, stepCoeffMatrix_apply, sub_mul, ite_mul, zero_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ i)), Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [div_eq_mul_inv]; ring
  simp_rw [hG_eq]
  have hsum_α : ∑ r : Fin k, M.alpha r * (y_past r i - num_past r i) =
      (∑ r : Fin k, M.alpha r * y_past r i) - ∑ r : Fin k, M.alpha r * num_past r i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  have hsum_β : ∀ f g : Fin k → ℝ, ∑ r : Fin k, M.beta r * (f r - g r) =
      (∑ r : Fin k, M.beta r * f r) - ∑ r : Fin k, M.beta r * g r := fun f g ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  rw [hsum_α, hsum_β]; linarith

private lemma stepCoeffMatrix_lip_on_prod {k N : ℕ} (pds : ProdDestruction N) {μ η : ℝ}
    (hμη : μ < η) {M_K : ℝ} (hM_K : 0 ≤ M_K)
    (hK_cd : ∀ r i j, ContDiffOn ℝ 1
      (fun x : Fin k → Fin N → ℝ ↦ pds.prod (x r) i j - if i = j then pds.destVec (x r) i else 0)
      (Set.univ.pi fun _ : Fin k ↦ compactOmega N μ η))
    (hK_spec : ∀ (r : Fin k) (i j : Fin N), ∀ x ∈ Set.univ.pi (fun _ : Fin k ↦ compactOmega N μ η),
      |pds.prod (x r) i j - if i = j then pds.destVec (x r) i else 0| ≤ M_K ∧
      ‖fderivWithin ℝ
        (fun z : Fin k → Fin N → ℝ ↦ pds.prod (z r) i j - if i = j then pds.destVec (z r) i else 0)
        (Set.univ.pi fun _ : Fin k ↦ compactOmega N μ η) x‖ ≤ M_K)
    (σ_step : (Fin k → Fin N → ℝ) → Fin N → ℝ) {σ_min L_σ : ℝ}
    (hσ_min : 0 < σ_min) (hL_σ : 0 ≤ L_σ)
    (hσ_lb : ∀ x ∈ Set.univ.pi (fun _ : Fin k ↦ compactOmega N μ η), ∀ i : Fin N,
      σ_min ≤ σ_step x i)
    (hσ_cd : ContDiffOn ℝ 1 σ_step (Set.univ.pi fun _ : Fin k ↦ compactOmega N μ η))
    (hσ_fd : ∀ x ∈ Set.univ.pi (fun _ : Fin k ↦ compactOmega N μ η),
      ‖fderivWithin ℝ σ_step (Set.univ.pi fun _ : Fin k ↦ compactOmega N μ η) x‖ ≤ L_σ) :
    let SΩ := Set.univ.pi (fun _ : Fin k ↦ compactOmega N μ η)
    let J := (N : ℝ) * (M_K * σ_min⁻¹ * 1 + M_K * (L_σ / σ_min ^ 2) * max |μ| |η| +
      M_K * σ_min⁻¹ * max |μ| |η|)
    ∀ r : Fin k, ∀ z₁ ∈ SΩ ×ˢ compactOmega N μ η, ∀ z₂ ∈ SΩ ×ˢ compactOmega N μ η,
      ‖stepCoeffMatrix pds (σ_step z₁.1) (z₁.1 r) *ᵥ z₁.2 -
        stepCoeffMatrix pds (σ_step z₂.1) (z₂.1 r) *ᵥ z₂.2‖ ≤ J * ‖z₁ - z₂‖ := by
  intro SΩ J r
  let Ω := compactOmega N μ η; let S_prod := SΩ ×ˢ Ω
  let K_mat : (Fin k → Fin N → ℝ) → Fin k → Fin N → Fin N → ℝ :=
    fun x r i j ↦ pds.prod (x r) i j - if i = j then pds.destVec (x r) i else 0
  let W_max : ℝ := max |μ| |η|; have hW_max : 0 ≤ W_max := le_max_of_le_left (abs_nonneg _)
  let J_entry : ℝ := M_K * σ_min⁻¹ * 1 + M_K * (L_σ / σ_min ^ 2) * W_max + M_K * σ_min⁻¹ * W_max
  have hJ_nonneg : 0 ≤ J := by dsimp [J, W_max]; positivity
  have hfst_le : ‖ContinuousLinearMap.fst ℝ (Fin k → Fin N → ℝ) (Fin N → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      (norm_fst_le v).trans_eq (one_mul _).symm
  have hsnd_le : ‖ContinuousLinearMap.snd ℝ (Fin k → Fin N → ℝ) (Fin N → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      (norm_snd_le v).trans_eq (one_mul _).symm
  obtain ⟨hP_conv, hP_ud, hP_cl⟩ := prod_compactOmega_pi_props (k := k) (N := N) hμη
  let G : (Fin k → Fin N → ℝ) × (Fin N → ℝ) → Fin N → ℝ :=
    fun xw ↦ stepCoeffMatrix pds (σ_step xw.1) (xw.1 r) *ᵥ xw.2
  have hG_cd : ContDiffOn ℝ 1 G S_prod := by
    rw [contDiffOn_pi]; intro i; simp only [G, Matrix.mulVec, dotProduct, stepCoeffMatrix_apply]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hK_p : ContDiffOn ℝ 1 (fun z : (Fin k → Fin N → ℝ) × (Fin N → ℝ) ↦ K_mat z.1 r i j)
        S_prod := (hK_cd r i j).comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
    have hσj_p : ContDiffOn ℝ 1 (fun z : (Fin k → Fin N → ℝ) × (Fin N → ℝ) ↦ σ_step z.1 j)
        S_prod :=
      ((contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).contDiffOn.comp hσ_cd (Set.mapsTo_univ _ _)).comp
        contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
    exact (hK_p.mul (hσj_p.inv fun z hz ↦ (lt_of_lt_of_le hσ_min (hσ_lb z.1 hz.1 j)).ne')).mul
      (((contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).comp contDiff_snd).contDiffOn)
  refine (norm_fderivWithin_le_of_lipschitzOn hP_conv hP_ud hP_cl hG_cd fun z hz ↦ ?_).2
  have hz_nhds : S_prod ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
  have hz_mem : z ∈ S_prod := interior_subset hz
  have hz1_nhds : SΩ ∈ 𝓝 z.1 := by
    rw [interior_prod_eq] at hz
    exact mem_interior_iff_mem_nhds.mp hz.1
  rw [fderivWithin_of_mem_nhds hz_nhds]
  refine ContinuousLinearMap.opNorm_le_bound _ hJ_nonneg fun u ↦ ?_
  have hG_diff : DifferentiableAt ℝ G z :=
    (hG_cd.differentiableOn one_ne_zero z hz_mem).differentiableAt hz_nhds
  have hσ_d : DifferentiableAt ℝ σ_step z.1 :=
    (hσ_cd.differentiableOn one_ne_zero z.1 hz_mem.1).differentiableAt hz1_nhds
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hJ_nonneg (norm_nonneg u))]
  intro i; rw [Real.norm_eq_abs, ← fderiv_proj_apply hG_diff i]
  have hterm : ∀ j : Fin N, DifferentiableAt ℝ (fun x ↦ K_mat x r i j) z.1 ∧
      DifferentiableAt ℝ (fun x ↦ (σ_step x j)⁻¹) z.1 := fun j ↦
    ⟨((hK_cd r i j).differentiableOn one_ne_zero z.1 hz_mem.1).differentiableAt hz1_nhds,
     (differentiableAt_pi.mp hσ_d j).inv (lt_of_lt_of_le hσ_min (hσ_lb z.1 hz_mem.1 j)).ne'⟩
  have hterm_has : ∀ j ∈ Finset.univ, HasFDerivAt
      (fun w : (Fin k → Fin N → ℝ) × (Fin N → ℝ) ↦ K_mat w.1 r i j * (σ_step w.1 j)⁻¹ * w.2 j)
      (fderiv ℝ (fun w : (Fin k → Fin N → ℝ) × (Fin N → ℝ) ↦
        K_mat w.1 r i j * (σ_step w.1 j)⁻¹ * w.2 j) z) z := fun j _ ↦
    ((((hterm j).1.comp z differentiableAt_fst).mul ((hterm j).2.comp z differentiableAt_fst)).mul
      ((differentiableAt_pi.mp differentiableAt_snd j))).hasFDerivAt
  have heq_fn : (fun w ↦ G w i) = ∑ j : Fin N, fun w : (Fin k → Fin N → ℝ) × (Fin N → ℝ) ↦
      K_mat w.1 r i j * (σ_step w.1 j)⁻¹ * w.2 j := by
    ext w; simp [G, Matrix.mulVec, dotProduct, stepCoeffMatrix_apply, K_mat,
      ProdDestruction.destVec_apply]
  rw [heq_fn, (HasFDerivAt.sum hterm_has).fderiv, sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ : Fin N ↦ J_entry * ‖u‖) fun j _ ↦ ?_).trans_eq
      (by simp only [J, J_entry, W_max, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, div_eq_mul_inv]; ring)
  let pj := (ContinuousLinearMap.proj (R := ℝ) j : (Fin N → ℝ) →L[ℝ] ℝ)
  have hmul3 := (((hterm j).1.comp z differentiableAt_fst).hasFDerivAt.mul
    ((hterm j).2.comp z differentiableAt_fst).hasFDerivAt).mul
    (pj.differentiableAt.comp z differentiableAt_snd).hasFDerivAt
  change |(fderiv ℝ ((fun x ↦ K_mat x r i j) ∘ Prod.fst *
      (fun x ↦ (σ_step x j)⁻¹) ∘ Prod.fst * (⇑pj ∘ Prod.snd)) z) u| ≤ J_entry * ‖u‖
  rw [hmul3.fderiv];
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply]
  have hK_fd_norm : ‖fderiv ℝ ((fun x ↦ K_mat x r i j) ∘ Prod.fst) z‖ ≤ M_K := by
    rw [((hterm j).1.hasFDerivAt.comp z hasFDerivAt_fst).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left hfst_le (norm_nonneg _)).trans <| by
        rw [mul_one, ← fderivWithin_of_mem_nhds hz1_nhds]; exact (hK_spec r i j z.1 hz_mem.1).2
  have hσj_fd_norm : ‖fderiv ℝ (fun x ↦ σ_step x j) z.1‖ ≤ L_σ := by
    change ‖fderiv ℝ (⇑pj ∘ σ_step) z.1‖ ≤ L_σ
    rw [(pj.hasFDerivAt.comp z.1 hσ_d.hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_right (norm_proj_le j) (norm_nonneg _)).trans
        (by rw [one_mul, ← fderivWithin_of_mem_nhds hz1_nhds]; exact hσ_fd z.1 hz_mem.1)
  have hinv_val : |(σ_step z.1 j)⁻¹| ≤ σ_min⁻¹ :=
    (abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hσ_min (hσ_lb z.1 hz_mem.1 j)))).trans_le
      (inv_anti₀ hσ_min (hσ_lb z.1 hz_mem.1 j))
  have hinv_fd_norm : ‖fderiv ℝ ((fun x ↦ (σ_step x j)⁻¹) ∘ Prod.fst) z‖ ≤ L_σ / σ_min ^ 2 := by
    rw [((hterm j).2.hasFDerivAt.comp z hasFDerivAt_fst).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left hfst_le (norm_nonneg _)).trans (by
        rw [mul_one]; exact fderiv_inv_norm_le hσ_min (differentiableAt_pi.mp hσ_d j)
          (hσ_lb z.1 hz_mem.1 j) hσj_fd_norm)
  have hw_val : |pj z.2| ≤ W_max := by
    simp only [pj, ContinuousLinearMap.proj_apply]
    exact abs_le.mpr
      ⟨by linarith [(hz_mem.2 j).1, neg_abs_le μ, le_max_left |μ| |η|],
       by linarith [(hz_mem.2 j).2, le_abs_self η, le_max_right |μ| |η|]⟩
  have hw_fd_norm : ‖fderiv ℝ (⇑pj ∘ Prod.snd) z‖ ≤ 1 := by
    rw [(pj.hasFDerivAt.comp z hasFDerivAt_snd).fderiv];
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (norm_proj_le j) hsnd_le (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  have ht1 := (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right hK_fd_norm (norm_nonneg u))
  have ht2 := (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right hinv_fd_norm (norm_nonneg u))
  have ht3 := (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right hw_fd_norm (norm_nonneg u))
  have hub1 : |K_mat z.1 r i j * fderiv ℝ ((fun x ↦ (σ_step x j)⁻¹) ∘ Prod.fst) z u +
      (σ_step z.1 j)⁻¹ * fderiv ℝ ((fun x ↦ K_mat x r i j) ∘ Prod.fst) z u| ≤
      (M_K * (L_σ / σ_min ^ 2) + σ_min⁻¹ * M_K) * ‖u‖ :=
    ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans <|
      (add_le_add (mul_le_mul (hK_spec r i j z.1 hz_mem.1).1 ht2 (abs_nonneg _) hM_K)
        (mul_le_mul hinv_val ht1 (abs_nonneg _) (by positivity))).trans_eq (by ring)
  calc _ ≤ |K_mat z.1 r i j| * |(σ_step z.1 j)⁻¹| * |fderiv ℝ (⇑pj ∘ Prod.snd) z u| +
          |pj z.2| * |K_mat z.1 r i j * fderiv ℝ ((fun x ↦ (σ_step x j)⁻¹) ∘ Prod.fst) z u +
            (σ_step z.1 j)⁻¹ * fderiv ℝ ((fun x ↦ K_mat x r i j) ∘ Prod.fst) z u| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_mul])
    _ ≤ M_K * σ_min⁻¹ * (1 * ‖u‖) + W_max * ((M_K * (L_σ / σ_min ^ 2) + σ_min⁻¹ * M_K) * ‖u‖) := by
        have := (hK_spec r i j z.1 hz_mem.1).1; gcongr
    _ = J_entry * ‖u‖ := by dsimp [J_entry]; ring

/-- Global order-$p$ convergence of an MPLM scheme for an
$h$-dependent family of Patankar weight denominators `σ h n` satisfying uniform positivity,
uniform $C^1$ bounds on $\Omega^k$, and the $O(h^p)$ approximation
condition `\eqref{eq:cond_sigma}`. -/
theorem mplmIterate_convergence_of_pwd_family {k N p : ℕ} (hk : 1 ≤ k) (M : MPLMMethod k)
    [NonnegCoeffs M] (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    [IsPositivePDS pds] {T : ℝ} (hT : 0 < T) {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i, 0 < y₀ i)
    (hp : 1 ≤ p)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (hcons : M.LMPreConsistent p)
    (y_init : ℝ → Fin k → Fin N → ℝ) {C_init h_init : ℝ} (hC_init : 0 ≤ C_init)
    (hh_init : 0 < h_init)
    (hy_init_pos : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ (m : Fin k) (i : Fin N), 0 < y_init h m i)
    (hy_init_sum : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin k,
      ∑ i : Fin N, y_init h m i = ∑ i : Fin N, y₀ i)
    (hy_init_err : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin k,
      ‖y ((m : ℝ) * h) - y_init h m‖ ≤ C_init * h ^ p)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_le : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N, μ ≤ y t i)
    (σ : ℝ → ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ)
    (hσ_pos_all : ∀ h : ℝ, 0 < h → ∀ n x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ h n x i)
    {σ_min L_σ h_σ : ℝ} (hσ_min : 0 < σ_min) (hL_σ : 0 ≤ L_σ) (hh_σ : 0 < h_σ)
    (hσ_lb : ∀ h : ℝ, 0 < h → h ≤ h_σ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
      ∀ x ∈ Set.univ.pi (fun _ : Fin k ↦ compactOmega N (μ / 2) (∑ i, y₀ i)),
        ∀ i : Fin N, σ_min ≤ σ h n x i)
    (hσ_cd : ∀ h : ℝ, 0 < h → h ≤ h_σ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
      ContDiffOn ℝ 1 (σ h n)
        (Set.univ.pi (fun _ : Fin k ↦ compactOmega N (μ / 2) (∑ i, y₀ i))))
    (hσ_fderiv : ∀ h : ℝ, 0 < h → h ≤ h_σ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
      ∀ x ∈ Set.univ.pi (fun _ : Fin k ↦ compactOmega N (μ / 2) (∑ i, y₀ i)),
        ‖fderivWithin ℝ (σ h n)
          (Set.univ.pi (fun _ : Fin k ↦ compactOmega N (μ / 2) (∑ i, y₀ i))) x‖ ≤ L_σ)
    {Cσ hσ₀ : ℝ} (hCσ : 0 ≤ Cσ) (hhσ₀ : 0 < hσ₀)
    (hσ_approx : ∀ h : ℝ, 0 < h → h ≤ hσ₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T → ∀ i : Fin N,
      |σ h n (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i - y ((n : ℝ) * h) i| ≤
        Cσ * h ^ p) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖y ((n : ℝ) * h) - M.mplmIterate pds h (σ h) (y_init h) n‖ ≤ C * h ^ p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun _ _ _ _ _ ↦ by
      rw [zero_mul, norm_le_zero_iff]; ext i; exact Fin.elim0 i⟩
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  let η : ℝ := ∑ i : Fin N, y₀ i
  obtain ⟨hμη, _, hy_mem_half, hprod_1, hdest_1⟩ :=
    omega_half_data hT hy hy₀ hp hprod hdest hμ_pos hμ_le
  let Ω_half : Set (Fin N → ℝ) := compactOmega N (μ / 2) η
  let S_Ω : Set (Fin k → Fin N → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Ω_half)
  obtain ⟨hK_cd, M_K, hM_K, hK_spec⟩ := uniform_coeff_kernel_bounds (k := k) pds hμη hprod_1 hdest_1
  let J : ℝ := (N : ℝ) * (M_K * σ_min⁻¹ * 1 + M_K * (L_σ / σ_min ^ 2) * max |μ / 2| |η| +
    M_K * σ_min⁻¹ * max |μ / 2| |η|)
  have hJ_nonneg : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨C_lte, hC_lte, h_lte, hh_lte, h_lte_bd⟩ :=
    localTruncationError_bound_of_pwd_family M pds hT hy hy₀ hp hprod hdest hcons σ hCσ hhσ₀
      hσ_approx
  let L_mat : ℝ := max J ((N : ℝ) * (M_K * σ_min⁻¹))
  have hL_mat : 0 ≤ L_mat := le_max_of_le_left hJ_nonneg
  let βsum : ℝ := ∑ r : Fin k, M.beta r
  have hβ_ge : 1 ≤ βsum := M.sum_beta_ge_one_of_lmPreConsistent hp hcons
  let B : ℝ := (L_mat + 1) * βsum
  have hB_ge : 1 ≤ B := by nlinarith [hL_mat, hβ_ge]
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  let C_gronwall : ℝ :=
    (C_init + C_lte / (((k : ℝ) + 1) * B)) * Real.exp (2 * ((k : ℝ) + 1) * T * B)
  have hCg_nonneg : 0 ≤ C_gronwall := by positivity
  let h₀ : ℝ := min (min h_init (min h_σ h_lte))
    (min 1 (min (1 / (2 * B)) (μ / (2 * (C_gronwall + 1)))))
  refine ⟨C_gronwall, hCg_nonneg, h₀, lt_min (lt_min hh_init (lt_min hh_σ hh_lte))
    (lt_min zero_lt_one (lt_min (by positivity) (by positivity))), fun h hh_pos hh_le ↦ ?_⟩
  have hh_l := hh_le.trans (min_le_left _ _); have hh_r := hh_le.trans (min_le_right _ _)
  have hh_init' : h ≤ h_init := hh_l.trans (min_le_left _ _)
  have hh_σ' : h ≤ h_σ := (hh_l.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hh_lte' : h ≤ h_lte := (hh_l.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hh_B : h ≤ 1 / (2 * B) := (hh_r.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hα_sum : ∑ r : Fin k, M.alpha r = 1 := ((M.lmPreConsistent_iff p).mp hcons).1
  let y_num : ℕ → Fin N → ℝ := M.mplmIterate pds h (σ h) (y_init h)
  have hnum_pos : ∀ m l, 0 < y_num m l :=
    mplmIterate_pos_of_sum_alpha_eq_one pds hα_sum (hσ_pos_all h hh_pos)
      (hy_init_pos h hh_pos hh_init') hh_pos.le
  have hnum_sum : ∀ m, ∑ l : Fin N, y_num m l = η :=
    mplmIterate_sum_eq pds hα_sum (hσ_pos_all h hh_pos) (hy_init_pos h hh_pos hh_init')
      (hy_init_sum h hh_pos hh_init') hh_pos.le
  let a : ℕ → ℝ := fun m ↦ ‖y ((m : ℝ) * h) - y_num m‖
  have ha_nonneg : ∀ m, 0 ≤ a m := fun _ ↦ norm_nonneg _
  have h_half_B : 1 / 2 ≤ 1 - h * B := by
    have h1 : h * B ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hh_B hB_pos.le).trans_eq
        (by rw [one_div, mul_comm, mul_inv, mul_left_comm, mul_inv_cancel₀ hB_pos.ne', mul_one,
          ← one_div])
    linarith
  have h1mB_pos : 0 < 1 - h * B := by linarith
  let c_vec : Fin k → ℝ := fun r ↦ (M.alpha r + h * B) / (1 - h * B)
  let b : ℝ := (C_lte * h ^ (p + 1)) / (1 - h * B)
  have hc_nonneg : ∀ r : Fin k, 0 ≤ c_vec r := fun r ↦
    div_nonneg (add_nonneg (NonnegCoeffs.alpha_nonneg r) (mul_nonneg hh_pos.le hB_pos.le))
      h1mB_pos.le
  have hc_sum : ∑ r : Fin k, c_vec r = (1 + (k : ℝ) * h * B) / (1 - h * B) := by
    simp only [c_vec, ← Finset.sum_div, Finset.sum_add_distrib, hα_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hc_sub_one : (∑ r : Fin k, c_vec r) - 1 = ((k : ℝ) + 1) * h * B / (1 - h * B) := by
    rw [hc_sum, div_sub_one h1mB_pos.ne']; ring
  have hc_gt : 1 < ∑ r : Fin k, c_vec r := by rw [← sub_pos, hc_sub_one]; positivity
  have hb_nonneg : 0 ≤ b := div_nonneg (mul_nonneg hC_lte (pow_nonneg hh_pos.le _)) h1mB_pos.le
  have ha_star_le : ((Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun j ↦ a j)) ≤ C_init * h ^ p :=
    Finset.sup'_le _ _ fun (m : Fin k) _ ↦ by
      simpa [a, y_num, MPLMMethod.mplmIterate_lt M pds h (σ h) (y_init h) m.isLt] using
        hy_init_err h hh_pos hh_init' m
  have hb_div_le : b / ((∑ r : Fin k, c_vec r) - 1) ≤ (C_lte / (((k : ℝ) + 1) * B)) * h ^ p := by
    rw [hc_sub_one]; dsimp [b]; rw [div_div_div_cancel_right₀ h1mB_pos.ne', pow_succ']
    have hkB : ((k : ℝ) + 1) * B ≠ 0 := by positivity
    have hhne : h ≠ 0 := hh_pos.ne'; exact le_of_eq (by field_simp [hkB, hhne])
  intro n hnT
  have hjoint : ∀ m ≤ n, a m ≤ C_gronwall * h ^ p ∧ y_num m ∈ Ω_half := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have ha_m : a m ≤ C_gronwall * h ^ p := by
        refine (discrete_gronwall_multistep_prefix hk (fun j _ ↦ ha_nonneg j) hb_nonneg hc_nonneg
          hc_gt (M_step := m) ?_ m le_rfl).trans ?_
        · intro s hs_k hs_m
          have hsT : (s : ℝ) * h ≤ T :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs_m.trans hm)) hh_pos.le).trans hnT
          have hprev_Ω : ∀ r : Fin k, y_num (s - 1 - (r : ℕ)) ∈ Ω_half := fun r ↦
            (ih (s - 1 - (r : ℕ)) (by have := r.isLt; omega)
              (((by have := r.isLt; omega : s - 1 - (r : ℕ) ≤ s).trans hs_m).trans hm)).2
          let y_past : Fin k → Fin N → ℝ := fun r ↦ y (((s - 1 - (r : ℕ) : ℕ) : ℝ) * h)
          let num_past : Fin k → Fin N → ℝ := fun r ↦ y_num (s - 1 - (r : ℕ))
          have hypast_Ω : y_past ∈ S_Ω := Set.mem_univ_pi.mpr fun r ↦
            hy_mem_half _ ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le,
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh_pos.le).trans hsT⟩
          have hnumpast_Ω : num_past ∈ S_Ω := Set.mem_univ_pi.mpr hprev_Ω
          have hy_s_Ω : y ((s : ℝ) * h) ∈ Ω_half :=
            hy_mem_half _ ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le, hsT⟩
          have hunit_y := stepMatrix_isUnit M pds hh_pos.le
            (fun r l ↦ lt_of_lt_of_le (half_pos hμ_pos) ((Set.mem_univ_pi.mp hypast_Ω r l).1))
            (hσ_pos_all h hh_pos s y_past fun r l ↦
              lt_of_lt_of_le (half_pos hμ_pos) ((Set.mem_univ_pi.mp hypast_Ω r l).1))
          have hunit_num := stepMatrix_isUnit M pds hh_pos.le
            (fun r l ↦ hnum_pos (s - 1 - (r : ℕ)) l)
            (hσ_pos_all h hh_pos s num_past fun r l ↦ hnum_pos (s - 1 - (r : ℕ)) l)
          have herr_eq := global_error_step_eq M pds (σ h s) y y_num h s hunit_y hunit_num
            (MPLMMethod.mplmIterate_ge M pds h (σ h) (y_init h) hs_k)
          have hG_diff : ∀ r : Fin k,
              ‖stepCoeffMatrix pds (σ h s y_past) (y_past r) *ᵥ y ((s : ℝ) * h) -
                stepCoeffMatrix pds (σ h s num_past) (num_past r) *ᵥ y_num s‖ ≤
                L_mat * (∑ r' : Fin k, a (s - 1 - (r' : ℕ))) + L_mat * a s := by
            intro r
            have hsplit : stepCoeffMatrix pds (σ h s y_past) (y_past r) *ᵥ y ((s : ℝ) * h) -
                stepCoeffMatrix pds (σ h s num_past) (num_past r) *ᵥ y_num s =
                (stepCoeffMatrix pds (σ h s y_past) (y_past r) *ᵥ y ((s : ℝ) * h) -
                  stepCoeffMatrix pds (σ h s num_past) (num_past r) *ᵥ y ((s : ℝ) * h)) +
                  stepCoeffMatrix pds (σ h s num_past) (num_past r) *ᵥ
                    (y ((s : ℝ) * h) - y_num s) := by rw [Matrix.mulVec_sub]; abel
            have hnorm_prod : ‖(y_past, y ((s : ℝ) * h)) - (num_past, y ((s : ℝ) * h))‖ ≤
                ∑ r' : Fin k, a (s - 1 - (r' : ℕ)) := by
              rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
              dsimp only; rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ha_nonneg _)]
              exact fun r' ↦ Finset.single_le_sum (f := fun j : Fin k ↦ a (s - 1 - (j : ℕ)))
                (fun _ _ ↦ ha_nonneg _) (Finset.mem_univ r')
            have h1 := (stepCoeffMatrix_lip_on_prod pds hμη hM_K hK_cd hK_spec (σ h s) hσ_min hL_σ
              (hσ_lb h hh_pos hh_σ' s hs_k hsT) (hσ_cd h hh_pos hh_σ' s hs_k hsT)
              (hσ_fderiv h hh_pos hh_σ' s hs_k hsT) r (y_past, y ((s : ℝ) * h)) ⟨hypast_Ω, hy_s_Ω⟩
              (num_past, y ((s : ℝ) * h)) ⟨hnumpast_Ω, hy_s_Ω⟩).trans
              (mul_le_mul (le_max_left _ _) hnorm_prod (norm_nonneg _) hL_mat)
            have hentry : ∀ i j : Fin N,
                |stepCoeffMatrix pds (σ h s num_past) (num_past r) i j| ≤ M_K * σ_min⁻¹ := by
              intro i j; rw [stepCoeffMatrix_apply, abs_mul, abs_of_pos (inv_pos.mpr
                (hσ_pos_all h hh_pos s num_past (fun r' l' ↦ hnum_pos (s - 1 - (r' : ℕ)) l') j))]
              have hσ_inv_nn : 0 ≤ (σ h s num_past j)⁻¹ := inv_nonneg.mpr
                (hσ_pos_all h hh_pos s num_past (fun r' l' ↦ hnum_pos (s - 1 - (r' : ℕ)) l') j).le
              exact mul_le_mul (hK_spec r i j num_past hnumpast_Ω).1
                (inv_anti₀ hσ_min (hσ_lb h hh_pos hh_σ' s hs_k hsT num_past hnumpast_Ω j))
                hσ_inv_nn hM_K
            have h2 : ‖stepCoeffMatrix pds (σ h s num_past) (num_past r) *ᵥ
                (y ((s : ℝ) * h) - y_num s)‖ ≤ L_mat * a s :=
              (matrix_mulVec_norm_le_of_entry_bound _ (by positivity) hentry
                (y ((s : ℝ) * h) - y_num s)).trans
                (mul_le_mul_of_nonneg_right (le_max_right J _) (norm_nonneg _))
            rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
          have hδ_norm : ‖M.localTruncationError pds (σ h s) y h s‖ ≤ C_lte * h ^ (p + 1) :=
            norm_le_of_abs_le_sum (by positivity) fun i ↦ h_lte_bd h hh_pos hh_lte' s hs_k hsT i
          have h1 : ‖∑ r : Fin k, M.alpha r • (y_past r - num_past r)‖ ≤
              ∑ r : Fin k, M.alpha r * a (s - 1 - (r : ℕ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NonnegCoeffs.alpha_nonneg r)])
          have hsum_β : ‖∑ r : Fin k, M.beta r •
              (stepCoeffMatrix pds (σ h s y_past) (y_past r) *ᵥ y ((s : ℝ) * h) -
                stepCoeffMatrix pds (σ h s num_past) (num_past r) *ᵥ y_num s)‖ ≤
              βsum * (L_mat * (∑ r' : Fin k, a (s - 1 - (r' : ℕ))) + L_mat * a s) :=
            (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun r _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NonnegCoeffs.beta_nonneg r)]
              exact mul_le_mul_of_nonneg_left (hG_diff r)
                (NonnegCoeffs.beta_nonneg r)).trans_eq (Finset.sum_mul _ _ _).symm
          have h2 : ‖h • ∑ r : Fin k, M.beta r •
              (stepCoeffMatrix pds (σ h s y_past) (y_past r) *ᵥ y ((s : ℝ) * h) -
                stepCoeffMatrix pds (σ h s num_past) (num_past r) *ᵥ y_num s)‖ ≤
              h * B * (∑ r' : Fin k, a (s - 1 - (r' : ℕ))) + h * B * a s := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
            have hsum_nonneg : 0 ≤ ∑ r' : Fin k, a (s - 1 - (r' : ℕ)) :=
              Finset.sum_nonneg fun _ _ ↦ ha_nonneg _
            calc h * _ ≤ h * (βsum * (L_mat * (∑ r' : Fin k, a (s - 1 - (r' : ℕ))) +
              L_mat * a s)) :=
                  mul_le_mul_of_nonneg_left hsum_β hh_pos.le
              _ ≤ h * (βsum * ((L_mat + 1) * (∑ r' : Fin k, a (s - 1 - (r' : ℕ))) +
                    (L_mat + 1) * a s)) := by gcongr <;> linarith [ha_nonneg s]
              _ = h * B * (∑ r' : Fin k, a (s - 1 - (r' : ℕ))) + h * B * a s := by dsimp [B]; ring
          have ha_ineq : a s ≤ (∑ r : Fin k, M.alpha r * a (s - 1 - (r : ℕ))) +
              h * B * (∑ r' : Fin k, a (s - 1 - (r' : ℕ))) + h * B * a s +
              C_lte * h ^ (p + 1) := by
            change ‖y ((s : ℝ) * h) - y_num s‖ ≤ _; rw [herr_eq]; dsimp only at h1 ⊢
            exact (norm_add_le _ _).trans
              ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hδ_norm).trans_eq (by ring))
          have hsub_le : (1 - h * B) * a s ≤
              (∑ r : Fin k, (M.alpha r + h * B) * a (s - 1 - (r : ℕ))) + C_lte * h ^ (p + 1) := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
          calc a s = ((1 - h * B) * a s) / (1 - h * B) := by field_simp [h1mB_pos.ne']
            _ ≤ ((∑ r : Fin k, (M.alpha r + h * B) * a (s - 1 - (r : ℕ))) +
                  C_lte * h ^ (p + 1)) / (1 - h * B) :=
                    div_le_div_of_nonneg_right hsub_le h1mB_pos.le
            _ = b + ∑ r : Fin k, c_vec r * a (s - 1 - (r : ℕ)) := by
                simp only [b, c_vec, add_div, Finset.sum_div]; rw [add_comm]
                exact congrArg (b + ·) (Finset.sum_congr rfl fun r _ ↦ by ring)
        · have hmT : (m : ℝ) * h ≤ T :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh_pos.le).trans hnT
          have hexp_le : (m : ℝ) * ((∑ r : Fin k, c_vec r) - 1) ≤ 2 * ((k : ℝ) + 1) * T * B := by
            rw [hc_sub_one]
            calc (m : ℝ) * (((k : ℝ) + 1) * h * B / (1 - h * B))
                = (((m : ℝ) * h) * ((k : ℝ) + 1) * B) / (1 - h * B) := by ring
              _ ≤ (T * ((k : ℝ) + 1) * B) / (1 / 2) :=
                  div_le_div₀ (by positivity) (by gcongr) (by norm_num) h_half_B
              _ = 2 * ((k : ℝ) + 1) * T * B := by ring
          calc _ ≤ (C_init * h ^ p + (C_lte / (((k : ℝ) + 1) * B)) * h ^ p) *
                  Real.exp (2 * ((k : ℝ) + 1) * T * B) := by gcongr
            _ = C_gronwall * h ^ p := by dsimp [C_gronwall]; ring
      have hmT : (m : ℝ) * h ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh_pos.le).trans hnT
      refine ⟨ha_m, (mem_compactOmega_iff N (μ / 2) η (y_num m)).mpr fun i ↦ ⟨?_, ?_⟩⟩
      · have hy_lb := hμ_le ((m : ℝ) * h) ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le, hmT⟩ i
        have herr_ub := (abs_le.mp ((norm_le_pi_norm (y ((m : ℝ) * h) - y_num m) i).trans ha_m)).2
        rw [Pi.sub_apply] at herr_ub
        have hhp_le : h ^ p ≤ h := (pow_le_pow_of_le_one hh_pos.le
          (hh_r.trans (min_le_left _ _)) (by omega)).trans_eq (pow_one h)
        have hcg_le : C_gronwall * h ^ p ≤ μ / 2 := by
          calc C_gronwall * h ^ p ≤ (C_gronwall + 1) * h := by nlinarith [hCg_nonneg]
            _ ≤ (C_gronwall + 1) * (μ / (2 * (C_gronwall + 1))) :=
                mul_le_mul_of_nonneg_left ((hh_r.trans (min_le_right _ _)).trans (min_le_right _ _))
                  (by positivity)
            _ = μ / 2 := by field_simp [show C_gronwall + 1 ≠ 0 by positivity]
        linarith
      · rw [← hnum_sum m]
        exact Finset.single_le_sum (fun j _ ↦ (hnum_pos m j).le) (Finset.mem_univ i)
  exact (hjoint n le_rfl).1

/-- Global order-$p$ convergence of an MPLM scheme for an
$h$-independent PWD map `σ : (Fin k → Fin N → ℝ) → Fin N → ℝ` that is strictly positive and
$C^1$ on $\Omega^k$ and satisfies `\eqref{eq:cond_sigma}`. -/
theorem mplmIterate_convergence_of_sigma {k N p : ℕ} (hk : 1 ≤ k) (M : MPLMMethod k)
    [NonnegCoeffs M] (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    [IsPositivePDS pds] {T : ℝ} (hT : 0 < T) {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i, 0 < y₀ i) (hp : 1 ≤ p)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (hcons : M.LMPreConsistent p)
    (y_init : ℝ → Fin k → Fin N → ℝ) {C_init h_init : ℝ} (hC_init : 0 ≤ C_init)
    (hh_init : 0 < h_init)
    (hy_init_pos : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ (m : Fin k) (i : Fin N), 0 < y_init h m i)
    (hy_init_sum : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin k,
      ∑ i : Fin N, y_init h m i = ∑ i : Fin N, y₀ i)
    (hy_init_err : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin k,
      ‖y ((m : ℝ) * h) - y_init h m‖ ≤ C_init * h ^ p)
    (σ : (Fin k → Fin N → ℝ) → Fin N → ℝ)
    (hσ_pos_all : ∀ x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ x i)
    (hσ_cd : ∀ {μ : ℝ}, 0 < μ →
      ContDiffOn ℝ 1 σ (Set.univ.pi (fun _ : Fin k ↦ compactOmega N (μ / 2) (∑ i, y₀ i))))
    {Cσ hσ₀ : ℝ} (hCσ : 0 ≤ Cσ) (hhσ₀ : 0 < hσ₀)
    (hσ_approx : ∀ h : ℝ, 0 < h → h ≤ hσ₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T → ∀ i : Fin N,
      |σ (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i - y ((n : ℝ) * h) i| ≤ Cσ * h ^ p) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖y ((n : ℝ) * h) - M.mplmIterate pds h (fun _ ↦ σ) (y_init h) n‖ ≤ C * h ^ p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun _ _ _ _ _ ↦ by
      rw [zero_mul, norm_le_zero_iff]; ext i; exact Fin.elim0 i⟩
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  obtain ⟨μ, hμ_pos, hμ_le⟩ := odeTrajectory_pos_lower_bound pds hT.le hy hy₀
  let η : ℝ := ∑ i : Fin N, y₀ i
  obtain ⟨hμη, _, hy_mem_half, _, _⟩ := omega_half_data hT hy hy₀ hp hprod hdest hμ_pos hμ_le
  let S_Ω : Set (Fin k → Fin N → ℝ) := Set.univ.pi (fun _ : Fin k ↦ compactOmega N (μ / 2) η)
  obtain ⟨hS_conv, hS_ud, _⟩ := closure_interior_compactOmega_pi (l := k) (N := N) hμη
  have hS_comp : IsCompact S_Ω := isCompact_compactOmega_pi (μ / 2) η
  have hcd : ContDiffOn ℝ 1 σ S_Ω := hσ_cd hμ_pos
  obtain ⟨L_σ, hL_σ, hfd_le, _⟩ := bounded_norm_fderivWithin_of_contDiffOn hS_comp hS_conv hS_ud hcd
  obtain ⟨x_min, hx_min, hmin_le⟩ := hS_comp.exists_isMinOn
    (⟨fun _ ↦ y 0, Set.mem_univ_pi.mpr fun _ ↦ hy_mem_half 0 ⟨le_rfl, hT.le⟩⟩ : S_Ω.Nonempty)
    (ContinuousOn.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      (continuous_apply i).continuousOn.comp (hcd.of_le zero_le).continuousOn (Set.mapsTo_univ _ _))
  have hσ_min_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ σ x_min i) :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ_pos_all x_min
      (fun r l ↦ lt_of_lt_of_le (half_pos hμ_pos) ((Set.mem_univ_pi.mp hx_min r l).1)) i
  exact mplmIterate_convergence_of_pwd_family hk M pds hT hy hy₀ hp hprod hdest hcons y_init
    hC_init hh_init hy_init_pos hy_init_sum hy_init_err hμ_pos hμ_le (fun _ _ ↦ σ)
    (fun _ _ _ x hx i ↦ hσ_pos_all x hx i) hσ_min_pos hL_σ zero_lt_one
    (fun _ _ _ _ _ _ x hx i ↦ (hmin_le hx).trans (Finset.inf'_le (fun j ↦
      σ x j) (Finset.mem_univ i)))
    (fun _ _ _ _ _ _ ↦ hcd) (fun _ _ _ _ _ _ x hx ↦ hfd_le x hx) hCσ hhσ₀ hσ_approx

/-- Erratum 4 witness: for every order `p ≥ 1`, the $h$-dependent PWD family
$\sigma_h(x) = x_0 \bigl(1 + \frac{1}{2} h^p \sin(x_0 / h^{2p})\bigr)$ is strictly positive for
$0 < h \le 1$ and $x > 0$, $C^\infty$, and satisfies the $O(h^p)$ approximation bound
`\eqref{eq:cond_sigma}` on $[0, 1]$, yet its derivative norm at $x = 1$ grows unboundedly
($\ge (2 h^p)^{-1}$) along a sequence $h_m \to 0^+$. -/
theorem exists_oscillating_pwd_unbounded_fderiv {p : ℕ} (hp : 1 ≤ p) :
    ∃ (σ : ℝ → (Fin 1 → Fin 1 → ℝ) → Fin 1 → ℝ),
      (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ h x i) ∧
      (∀ h : ℝ, 0 < h → ContDiff ℝ ∞ (σ h)) ∧
      (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) * h ≤ 1 → ∀ i : Fin 1,
        |σ h (fun _ _ ↦ 1) i - (1 : ℝ)| ≤ (1 / 2) * h ^ p) ∧
      (∀ B : ℝ, ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
        B ≤ ‖fderivWithin ℝ (σ h)
          (Set.univ.pi (fun _ : Fin 1 ↦ compactOmega 1 (1 / 2) 2)) (fun _ _ ↦ 1)‖) := by
  let σ : ℝ → (Fin 1 → Fin 1 → ℝ) → Fin 1 → ℝ := fun h x _ ↦
    x 0 0 * (1 + (1 / 2) * h ^ p * Real.sin (x 0 0 / h ^ (2 * p)))
  have hσ_cd : ∀ h : ℝ, ContDiff ℝ ∞ (σ h) := by
    intro h; rw [contDiff_pi]; intro i; fin_cases i; dsimp [σ]
    have hx0 : ContDiff ℝ ∞ (fun x : Fin 1 → Fin 1 → ℝ ↦ x 0 0) :=
      contDiff_apply_apply ℝ (E := ℝ) 0 0
    exact hx0.mul (contDiff_const.add
      (contDiff_const.mul (Real.contDiff_sin.comp (hx0.div_const (h ^ (2 * p))))))
  refine ⟨σ, ?_, fun h _ ↦ hσ_cd h, ?_, ?_⟩
  · intro h hh0 hh1 x hx i; fin_cases i; dsimp [σ]
    have hhp : h ^ p ≤ 1 := pow_le_one₀ hh0.le hh1
    have hsin : -1 ≤ Real.sin (x 0 0 / h ^ (2 * p)) := Real.neg_one_le_sin _
    exact mul_pos (hx 0 0) (by nlinarith [pow_nonneg hh0.le p])
  · intro h hh0 _ _ _ _ i; fin_cases i; dsimp [σ]
    rw [show 1 * (1 + (1 / 2) * h ^ p * Real.sin (1 / h ^ (2 * p))) - 1 =
      (1 / 2) * h ^ p * Real.sin (1 / h ^ (2 * p)) by ring, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · intro B
    let S_Ω : Set (Fin 1 → Fin 1 → ℝ) := Set.univ.pi (fun _ : Fin 1 ↦ compactOmega 1 (1 / 2) 2)
    let x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let v : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    have hx₀_int : x₀ ∈ interior S_Ω := by
      rw [show S_Ω = Set.univ.pi (fun _ : Fin 1 ↦ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (1 / 2) 2))
        by simp only [S_Ω, compactOmega_eq_pi], interior_pi_set Set.finite_univ]
      intro _ _; rw [interior_pi_set Set.finite_univ]; intro _ _; rw [interior_Icc]
      exact ⟨by norm_num [x₀], by norm_num [x₀]⟩
    have hv_norm : ‖v‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [v]) ?_
      have h0 := norm_le_pi_norm (v 0) 0; have h1 := norm_le_pi_norm v 0
      simp only [v, Real.norm_eq_abs, abs_one] at h0; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (max 8 ((2 * B) ^ 2))
    let N_val : ℝ := 2 * Real.pi * ((m : ℝ) + 1)
    have hN_gt_one : 1 < N_val := by
      have hpi := Real.two_le_pi
      have hm1 : 1 ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      dsimp [N_val]; nlinarith
    have hN_pos : 0 < N_val := zero_lt_one.trans hN_gt_one
    let exp_val : ℝ := 1 / (2 * (p : ℝ))
    have hexp_pos : 0 < exp_val := by positivity
    let h : ℝ := (N_val ^ exp_val)⁻¹
    have hh_pos : 0 < h := inv_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
    have hh_le_one : h ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hN_gt_one.le hexp_pos.le)
    have hh_2p : h ^ (2 * p) = N_val⁻¹ := by
      dsimp [h]; rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      have hexp_mul : exp_val * ((2 * p : ℕ) : ℝ) = 1 := by
        dsimp [exp_val]; push_cast; field_simp [show (p : ℝ) ≠ 0 by positivity]
      rw [hexp_mul, Real.rpow_one]
    have hinv_2p : (1 : ℝ) / h ^ (2 * p) = N_val := by rw [hh_2p, one_div, inv_inv]
    refine ⟨h, hh_pos, hh_le_one, ?_⟩
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx₀_int)]
    have hderiv_1d : HasDerivAt
        (fun s : ℝ ↦ s * (1 + (1 / 2) * h ^ p * Real.sin (s / h ^ (2 * p))))
        (1 * (1 + (1 / 2) * h ^ p * Real.sin (1 / h ^ (2 * p))) +
          1 * ((1 / 2) * h ^ p * (Real.cos (1 / h ^ (2 * p)) * (1 / h ^ (2 * p)))))
        (1 + (0 : ℝ)) := by
      rw [add_zero]; have hid := hasDerivAt_id (1 : ℝ)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s / h ^ (2 * p)))
          (Real.cos (1 / h ^ (2 * p)) * (1 / h ^ (2 * p))) 1 := by
        change HasDerivAt (Real.sin ∘ fun s : ℝ ↦ s / h ^ (2 * p)) _ 1
        exact (Real.hasDerivAt_sin (1 / h ^ (2 * p))).comp (1 : ℝ)
          (by simpa using hid.div_const (h ^ (2 * p)))
      exact hid.mul (HasDerivAt.const_add (1 : ℝ) (hsin.const_mul ((1 / 2) * h ^ p)))
    have hline : HasDerivAt (fun s : ℝ ↦ σ h (x₀ + s • v) 0)
        (1 * (1 + (1 / 2) * h ^ p * Real.sin (1 / h ^ (2 * p))) +
          1 * ((1 / 2) * h ^ p * (Real.cos (1 / h ^ (2 * p)) * (1 / h ^ (2 * p))))) 0 := by
      rw [show (fun s : ℝ ↦ σ h (x₀ + s • v) 0) =
        (fun u : ℝ ↦ u * (1 + (1 / 2) * h ^ p * Real.sin (u / h ^ (2 * p)))) ∘ (fun s : ℝ ↦ 1 + s)
        by ext s; simp [σ, x₀, v]]
      convert hderiv_1d.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ))
        using 1; ring
    have hfderiv_v : fderiv ℝ (σ h) x₀ v 0 =
        1 * (1 + (1 / 2) * h ^ p * Real.sin (1 / h ^ (2 * p))) +
          1 * ((1 / 2) * h ^ p * (Real.cos (1 / h ^ (2 * p)) * (1 / h ^ (2 * p)))) := by
      have hcurve : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
      have hσ_at : HasFDerivAt (σ h) (fderiv ℝ (σ h) x₀) (x₀ + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact ((hσ_cd h).differentiable (by decide) x₀).hasFDerivAt
      have hcomp1 : HasDerivAt (fun s : ℝ ↦ σ h (x₀ + s • v)) (fderiv ℝ (σ h) x₀ v) 0 := by
        change HasDerivAt (σ h ∘ fun s : ℝ ↦ x₀ + s • v) (fderiv ℝ (σ h) x₀ v) 0
        exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hσ_at hcurve
      have hcomp2 : HasDerivAt (fun s : ℝ ↦ (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) :
          (Fin 1 → ℝ) →L[ℝ] ℝ) (σ h (x₀ + s • v))) (fderiv ℝ (σ h) x₀ v 0) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) :
          (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp1
      exact hcomp2.unique hline
    have harg : N_val = ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp [N_val]; push_cast; ring
    have hval_ge : 1 / (2 * h ^ p) ≤ |fderiv ℝ (σ h) x₀ v 0| := by
      rw [hfderiv_v, hinv_2p, harg, cos_nat_mul_two_pi, sin_nat_mul_two_pi, ← harg, ← hinv_2p]
      have hsimp : 1 * (1 + (1 / 2) * h ^ p * 0) +
          1 * ((1 / 2) * h ^ p * (1 * (1 / h ^ (2 * p)))) = 1 + 1 / (2 * h ^ p) := by
        rw [show h ^ (2 * p) = h ^ p * h ^ p by rw [two_mul, pow_add]]
        have hhp_ne : h ^ p ≠ 0 := pow_ne_zero p hh_pos.ne'; field_simp [hhp_ne]; ring
      rw [hsimp, abs_of_pos (by positivity)]; linarith
    have hB_le : B ≤ 1 / (2 * h ^ p) := by
      have hsq : (2 * B) ^ 2 ≤ (1 / h ^ p) ^ 2 := by
        have h1 : (1 / h ^ p) ^ 2 = N_val := by
          rw [div_pow, one_pow, show (h ^ p) ^ 2 = h ^ (2 * p) by rw [← pow_mul]; ring_nf,
            hh_2p, one_div, inv_inv]
        have hpi := Real.two_le_pi
        have hmB : (2 * B) ^ 2 < (m : ℝ) := lt_of_le_of_lt (le_max_right 8 ((2 * B) ^ 2)) hm
        have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
        rw [h1]; dsimp [N_val]; nlinarith
      have h2B_le : 2 * B ≤ 1 / h ^ p := by nlinarith [show (0 : ℝ) ≤ 1 / h ^ p by positivity]
      rw [show 1 / (2 * h ^ p) = (1 / 2) * (1 / h ^ p) by ring]; linarith
    calc B ≤ 1 / (2 * h ^ p) := hB_le
      _ ≤ |fderiv ℝ (σ h) x₀ v 0| := hval_ge
      _ ≤ ‖fderiv ℝ (σ h) x₀ v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 0
      _ ≤ ‖fderiv ℝ (σ h) x₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ = ‖fderiv ℝ (σ h) x₀‖ := by rw [hv_norm, mul_one]

end Theorem35Convergence

end Papers.arxiv_2407_12540
