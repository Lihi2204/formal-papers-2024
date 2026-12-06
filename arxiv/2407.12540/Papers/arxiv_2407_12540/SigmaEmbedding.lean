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
import Papers.arxiv_2407_12540.Convergence
import Papers.arxiv_2407_12540.SchemeProperties
import Papers.arxiv_2407_12540.TransferAndRegularity

/-!
# Recursive $\sigma$-Embedding and Arbitrary High-Order Convergence (`thm:sigma_embedding`)

Formalization of the recursive Patankar weight denominator $\sigma$-embedding technique
(`subsec:sigma_embedding`, `thm:sigma_embedding`) and concrete Table 1 MPLM-$k(p)$ convergence
hierarchies up to sixth order from Section 3 of Izzo, Messina, Pezzella, and Vecchio
(`arXiv:2407.12540`).

## Main declarations

* **Recursive $\sigma$-embedding theorem**:
  `Papers.arxiv_2407_12540.sigmaEmbedding_pos`,
  `Papers.arxiv_2407_12540.sigmaEmbedding_uniform_bounds`,
  `Papers.arxiv_2407_12540.sigmaEmbedding_approx`,
  `Papers.arxiv_2407_12540.mplmIterate_convergence_of_pwdTree`.
* **Concrete Table 1 $\sigma$-embedding hierarchies and convergence corollaries**:
  `Papers.arxiv_2407_12540.mpeTree`, `Papers.arxiv_2407_12540.mplm22Tree`,
  `Papers.arxiv_2407_12540.mplm43Tree`, `Papers.arxiv_2407_12540.mplm54Tree`,
  `Papers.arxiv_2407_12540.mplm75Tree`, `Papers.arxiv_2407_12540.mplm106Tree`,
  `Papers.arxiv_2407_12540.hasOrder_mpeTree`,
  `Papers.arxiv_2407_12540.hasOrder_mplm22Tree`,
  `Papers.arxiv_2407_12540.hasOrder_mplm43Tree`,
  `Papers.arxiv_2407_12540.hasOrder_mplm54Tree`,
  `Papers.arxiv_2407_12540.hasOrder_mplm75Tree`,
  `Papers.arxiv_2407_12540.hasOrder_mplm106Tree`,
  `Papers.arxiv_2407_12540.mplmIterate_convergence_mpe`,
  `Papers.arxiv_2407_12540.mplmIterate_convergence_mplm22`,
  `Papers.arxiv_2407_12540.mplmIterate_convergence_mplm43`,
  `Papers.arxiv_2407_12540.mplmIterate_convergence_mplm54`,
  `Papers.arxiv_2407_12540.mplmIterate_convergence_mplm75`,
  `Papers.arxiv_2407_12540.mplmIterate_convergence_mplm106`.

## Source correspondence

* `Izzo_Messina_Pezzella_Vecchio.tex`:
  - Section 3, Subsection 3.1:
    `sigmaEmbedding_pos`, `sigmaEmbedding_uniform_bounds`, `sigmaEmbedding_approx`,
    `mplmIterate_convergence_of_pwdTree`, `mpeTree`–`mplm106Tree`, and convergence corollaries.
-/

public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2407_12540

private lemma compactOmega_eq_pi {N : ℕ} (μ η : ℝ) :
    compactOmega N μ η = Set.univ.pi (fun _ : Fin N ↦ Set.Icc μ η) := by
  ext z; rw [mem_compactOmega_iff, Set.mem_univ_pi]; exact ⟨fun h i ↦ h i, fun h i ↦ h i⟩

private lemma isCompact_compactOmega {N : ℕ} (μ η : ℝ) : IsCompact (compactOmega N μ η) :=
  (compactOmega_eq_pi μ η) ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_compactOmega_pi {l N : ℕ} (μ η : ℝ) :
    IsCompact (Set.univ.pi (fun _ : Fin l ↦ compactOmega N μ η)) :=
  isCompact_univ_pi fun _ ↦ isCompact_compactOmega μ η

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

/-! ### 3. Subsection 3.1 & Theorem 3.6: Recursive $\sigma$-Embedding Convergence -/

section Theorem36SigmaEmbedding

/-- Positivity preservation for `sigmaEmbedding`: if `tree.HasOrder p` (`1 ≤ p`), `0 ≤ h`, and every
entry of `x` is strictly positive, then `0 < sigmaEmbedding pds tree h x i` for every `i`. -/
theorem sigmaEmbedding_pos {N p : ℕ} (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] (hp : 1 ≤ p) :
    ∀ {k : ℕ} (tree : PWDTree k), tree.HasOrder p →
      ∀ {h : ℝ}, 0 ≤ h → ∀ {x : Fin k → Fin N → ℝ}, (∀ r l, 0 < x r l) →
        ∀ i : Fin N, 0 < sigmaEmbedding pds tree h x i := by
  intro k tree
  induction tree generalizing p with
  | mpe => intro _ _ _ x hx i; rw [sigmaEmbedding_mpe]; exact hx 0 i
  | @step k method kSub sub ih =>
    intro htree h hh x hx i
    rcases p with _ | _ | q
    · exact False.elim ((hasOrder_step_zero method sub).mp htree)
    · exact False.elim ((hasOrder_step_one method sub).mp htree)
    · obtain ⟨_, hkSub, hnn, hcons, hsub_ord⟩ := (hasOrder_step_iff method sub q).mp htree
      let _ : NonnegCoeffs method := hnn
      have hslice_pos : ∀ (r : Fin kSub) (l : Fin N), 0 < sliceHistory x r l := fun r l ↦ by
        have hr : (r : ℕ) < k := lt_of_lt_of_le r.isLt hkSub
        simp only [sliceHistory_apply, hr, ↓reduceDIte]; exact hx ⟨r.1, hr⟩ l
      have hα_pos :=
        exists_alpha_pos_of_sum_alpha_eq_one ((method.lmPreConsistent_iff _).mp hcons).1
      rw [sigmaEmbedding_step]
      exact mplmStep_pos pds hα_pos hh hx (ih (by omega) hsub_ord hh hslice_pos) i

/-- Uniform positivity lower bound and uniform $C^1$ derivative bound on $\Omega^k$ for
`sigmaEmbedding pds tree h` across all $0 \le h \le 1$. -/
theorem sigmaEmbedding_uniform_bounds {N p : ℕ} (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] (hp : 1 ≤ p) {μ η : ℝ} (hμ : 0 < μ) (hμη : μ < η)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.prod z i j) (compactOmega N μ η))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.dest z i j) (compactOmega N μ η)) :
    ∀ {k : ℕ} (tree : PWDTree k), tree.HasOrder p →
      ∃ σ_min > 0, ∃ L_σ ≥ 0, ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
        (∀ x ∈ Set.univ.pi (fun _ : Fin k ↦ compactOmega N μ η),
          ∀ i : Fin N, σ_min ≤ sigmaEmbedding pds tree h x i) ∧
        ContDiffOn ℝ 1 (sigmaEmbedding pds tree h)
          (Set.univ.pi (fun _ : Fin k ↦ compactOmega N μ η)) ∧
        (∀ x ∈ Set.univ.pi (fun _ : Fin k ↦ compactOmega N μ η),
          ‖fderivWithin ℝ (sigmaEmbedding pds tree h)
            (Set.univ.pi (fun _ : Fin k ↦ compactOmega N μ η)) x‖ ≤ L_σ) := by
  intro k tree
  induction tree generalizing p with
  | mpe =>
    intro _
    obtain ⟨hS_conv, hS_ud, hS_cl⟩ := closure_interior_compactOmega_pi (l := 1) (N := N) hμη
    refine ⟨μ, hμ, 1, zero_le_one, fun h _ _ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro x hx i; rw [sigmaEmbedding_mpe]; exact ((Set.mem_univ_pi.mp hx 0) i).1
    · exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ Fin N → ℝ) 0).contDiffOn
    · refine (norm_fderivWithin_le_of_lipschitzOn hS_conv hS_ud hS_cl
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ Fin N → ℝ) 0).contDiffOn fun x hx ↦ ?_).1
      rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
      change ‖fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) :
        (Fin 1 → Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) x‖ ≤ 1
      rw [ContinuousLinearMap.fderiv]; exact norm_proj_le (0 : Fin 1)
  | @step k method kSub sub ih =>
    intro htree
    rcases p with _ | _ | q
    · exact False.elim ((hasOrder_step_zero method sub).mp htree)
    · exact False.elim ((hasOrder_step_one method sub).mp htree)
    · obtain ⟨_, hkSub, hnn, hcons, hsub_ord⟩ := (hasOrder_step_iff method sub q).mp htree
      let _ : NonnegCoeffs method := hnn
      obtain ⟨σ_sub, hσ_sub, L_sub, hL_sub, hsub_bd⟩ := ih (by omega) hsub_ord
      let Ω : Set (Fin N → ℝ) := compactOmega N μ η
      let S_k : Set (Fin k → Fin N → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Ω)
      let S_sub : Set (Fin kSub → Fin N → ℝ) := Set.univ.pi (fun _ : Fin kSub ↦ Ω)
      obtain ⟨hSk_conv, hSk_ud, hSk_cl⟩ := closure_interior_compactOmega_pi (l := k) (N := N) hμη
      have hΩ_comp : IsCompact Ω := isCompact_compactOmega μ η
      have hη_pos : 0 < η := lt_trans hμ hμη
      have hslice_maps : Set.MapsTo (sliceHistory (k := k) (kSub := kSub) (N := N)) S_k S_sub := by
        intro x hx; rw [Set.mem_univ_pi] at hx ⊢; intro r
        have hr : (r : ℕ) < k := lt_of_lt_of_le r.isLt hkSub
        simp only [sliceHistory_apply, hr, ↓reduceDIte]; exact hx ⟨r.1, hr⟩
      let sliceCLM : (Fin k → Fin N → ℝ) →L[ℝ] (Fin kSub → Fin N → ℝ) :=
        ContinuousLinearMap.pi fun r : Fin kSub ↦
          if hr : (r : ℕ) < k then ContinuousLinearMap.proj (R := ℝ) (⟨r.1, hr⟩ : Fin k) else 0
      have hslice_eq : (sliceHistory (k := k) (kSub := kSub) (N := N)) = sliceCLM := by
        ext x r i; simp only [sliceHistory_apply, sliceCLM, ContinuousLinearMap.pi_apply]
        split_ifs with hr <;> rfl
      have hslice_norm : ‖sliceCLM‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]; intro r
        simp only [sliceCLM, ContinuousLinearMap.pi_apply]; split_ifs with hr
        · exact norm_le_pi_norm x ⟨r.1, hr⟩
        · simp [norm_nonneg]
      have hdest_bd : ∃ B_dest ≥ 0, ∀ z ∈ Ω, ∀ i : Fin N, ∑ l : Fin N, pds.dest z i l ≤ B_dest := by
        rcases Nat.eq_zero_or_pos N with rfl | hN_pos
        · exact ⟨0, le_rfl, fun _ _ i ↦ Fin.elim0 i⟩
        obtain ⟨z₀, hz₀, hz_max⟩ := hΩ_comp.exists_isMaxOn
          ⟨fun _ ↦ μ, (mem_compactOmega_iff N μ η _).mpr fun _ ↦ ⟨le_rfl, hμη.le⟩⟩
          (continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun l _ ↦
            ((hdest i l).of_le zero_le).continuousOn)
        refine ⟨∑ i : Fin N, ∑ l : Fin N, pds.dest z₀ i l,
          Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦
            (IsNonnegPDS.nonneg z₀ (fun m ↦ le_trans hμ.le (hz₀ m).1) i l).2, fun z hz i ↦ ?_⟩
        exact (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun l _ ↦
          (IsNonnegPDS.nonneg z (fun m ↦ le_trans hμ.le (hz m).1) i' l).2)
          (Finset.mem_univ i)).trans (hz_max hz)
      obtain ⟨B_dest, hB_dest, hdest_le⟩ := hdest_bd
      obtain ⟨hK_cd, M_K, hM_K, hK_spec⟩ := uniform_coeff_kernel_bounds (k := k) pds hμη hprod hdest
      let K_mat : (Fin k → Fin N → ℝ) → Fin k → Fin N → Fin N → ℝ :=
        fun x r i j ↦ pds.prod (x r) i j - if i = j then pds.destVec (x r) i else 0
      let βsum : ℝ := ∑ r : Fin k, method.beta r
      have hβsum : 0 ≤ βsum := Finset.sum_nonneg fun r _ ↦ NonnegCoeffs.beta_nonneg r
      let D_max : ℝ := 1 + βsum * B_dest * σ_sub⁻¹
      have hD_pos : 0 < D_max := by
        dsimp [D_max]; linarith [mul_nonneg hβsum (mul_nonneg hB_dest (inv_nonneg.mpr hσ_sub.le))]
      let C_A_entry : ℝ := βsum * (M_K * σ_sub⁻¹ + M_K * (L_sub / σ_sub ^ 2))
      let C_A : ℝ := (N : ℝ) * C_A_entry
      let L_σ : ℝ := (N : ℝ) * (1 + C_A * ((N : ℝ) * η))
      have hC_A : 0 ≤ C_A := by dsimp [C_A, C_A_entry]; positivity
      have hL_σ : 0 ≤ L_σ := by dsimp [L_σ]; positivity
      have hα_sum : ∑ r : Fin k, method.alpha r = 1 := ((method.lmPreConsistent_iff _).mp hcons).1
      have hα_pos := exists_alpha_pos_of_sum_alpha_eq_one hα_sum
      refine ⟨μ / D_max, div_pos hμ hD_pos, L_σ, hL_σ, fun h hh0 hh1 ↦ ?_⟩
      obtain ⟨hsub_lb, hsub_cd, hsub_fd⟩ := hsub_bd h hh0 hh1
      let σ_prev : (Fin k → Fin N → ℝ) → Fin N → ℝ :=
        fun x ↦ sigmaEmbedding pds sub h (sliceHistory x)
      have hσp_lb : ∀ x ∈ S_k, ∀ i : Fin N, σ_sub ≤ σ_prev x i :=
        fun x hx i ↦ hsub_lb (sliceHistory x) (hslice_maps hx) i
      have hσp_cd : ContDiffOn ℝ 1 σ_prev S_k :=
        hsub_cd.comp (by rw [hslice_eq]; exact sliceCLM.contDiff.contDiffOn) hslice_maps
      have hint_slice : ∀ x ∈ interior S_k, sliceHistory x ∈ interior S_sub := by
        intro x hx; rw [hslice_eq]; have hint_k : x ∈ interior S_k := hx
        rw [show S_k = Set.univ.pi (fun _ : Fin k ↦ Set.univ.pi (fun _ : Fin N ↦ Set.Icc μ η)) by
          simp only [S_k, Ω, compactOmega_eq_pi], interior_pi_set Set.finite_univ] at hint_k
        rw [show S_sub = Set.univ.pi (fun _ : Fin kSub ↦ Set.univ.pi (fun _ : Fin N ↦ Set.Icc μ η))
          by simp only [S_sub, Ω, compactOmega_eq_pi], interior_pi_set Set.finite_univ]
        intro r _; have hr : (r : ℕ) < k := lt_of_lt_of_le r.isLt hkSub
        rw [show sliceCLM x r = x ⟨r.1, hr⟩ by simp [sliceCLM, hr]]
        exact hint_k ⟨r.1, hr⟩ (Set.mem_univ _)
      have hσp_fd : ∀ x ∈ interior S_k, ‖fderiv ℝ σ_prev x‖ ≤ L_sub := by
        intro x hx; have hx_mem : x ∈ S_k := interior_subset hx
        have hsub_diff : DifferentiableAt ℝ (sigmaEmbedding pds sub h) (sliceCLM x) := by
          rw [← hslice_eq]
          exact (hsub_cd.differentiableOn one_ne_zero (sliceHistory x)
            (hslice_maps hx_mem)).differentiableAt (mem_interior_iff_mem_nhds.mp (hint_slice x hx))
        have hσp_eq : σ_prev = (sigmaEmbedding pds sub h) ∘ sliceCLM := by
          ext z; dsimp [σ_prev]; rw [hslice_eq]
        rw [hσp_eq, (hsub_diff.hasFDerivAt.comp x (sliceCLM.hasFDerivAt (x := x))).fderiv]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans
            ((mul_le_mul_of_nonneg_left hslice_norm (by positivity)).trans_eq (mul_one _))
        rw [← hslice_eq,
          ← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint_slice x hx))]
        exact hsub_fd _ (hslice_maps hx_mem)
      let y_step : (Fin k → Fin N → ℝ) → Fin N → ℝ := fun x ↦ method.mplmStep pds h (σ_prev x) x
      have hy_cd : ContDiffOn ℝ 1 y_step S_k :=
        contDiffOn_mplmStep method pds hh0 (fun x hx r ↦ Set.mem_univ_pi.mp hx r)
          (fun x hx r l ↦ lt_of_lt_of_le hμ ((Set.mem_univ_pi.mp hx r l).1)) hprod hdest
          (fun i ↦ (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).contDiffOn.comp hσp_cd
            (Set.mapsTo_univ _ _))
          (fun x hx i ↦ lt_of_lt_of_le hσ_sub (hσp_lb x hx i))
      refine ⟨?_, hy_cd, ?_⟩
      · intro x hx i
        have hx_pos : ∀ r l, 0 < x r l :=
          fun r l ↦ lt_of_lt_of_le hμ ((Set.mem_univ_pi.mp hx r l).1)
        have hσ_pos : ∀ j, 0 < σ_prev x j := fun j ↦ lt_of_lt_of_le hσ_sub (hσp_lb x hx j)
        let A := method.stepMatrix pds h (σ_prev x) x
        have hmul := congrFun (stepMatrix_mulVec_mplmStep method pds h (σ_prev x) x
          (stepMatrix_isUnit method pds hh0 hx_pos hσ_pos)) i
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hmul
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * y_step x j) (Finset.mem_univ i)]
          at hmul
        have hoff_nonpos : ∑ j ∈ Finset.univ.erase i, A i j * y_step x j ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
            (stepMatrix_offDiag_nonpos method pds hh0 hx_pos hσ_pos (Finset.ne_of_mem_erase
              hj).symm)
            (mplmStep_pos pds hα_pos hh0 hx_pos hσ_pos j).le
        have hv_ge : μ ≤ ∑ r : Fin k, method.alpha r * x r i :=
          (by rw [← Finset.sum_mul, hα_sum, one_mul] : μ = ∑ r : Fin k, method.alpha r * μ).trans_le
            (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
              ((Set.mem_univ_pi.mp hx r i).1) (NonnegCoeffs.alpha_nonneg r))
        have hdiag_pos : 0 < A i i := stepMatrix_diag_pos method pds hh0 hx_pos hσ_pos i
        have hdiag_le : A i i ≤ D_max := by
          dsimp [A]; rw [stepMatrix_diag_eq method pds h (σ_prev x) hx_pos i]
          have hsum_le : ∑ r : Fin k, method.beta r *
              ((∑ l : Fin N, pds.dest (x r) i l) * (σ_prev x i)⁻¹) ≤ βsum * B_dest * σ_sub⁻¹ :=
            (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul (hdest_le (x r) (Set.mem_univ_pi.mp hx r) i)
                (inv_anti₀ hσ_sub (hσp_lb x hx i)) (inv_nonneg.mpr (hσ_pos i).le) hB_dest)
              (NonnegCoeffs.beta_nonneg r)).trans_eq (by rw [← Finset.sum_mul]; ring)
          dsimp [D_max]; nlinarith [mul_nonneg hβsum (mul_nonneg hB_dest (inv_nonneg.mpr
            hσ_sub.le))]
        have hmul_lb : μ ≤ A i i * y_step x i := by linarith
        exact ((div_le_div₀ (le_trans hμ.le hmul_lb) hmul_lb hdiag_pos hdiag_le).trans_eq
          (by dsimp [y_step, σ_prev]; field_simp [hdiag_pos.ne'])).trans_eq
          (congrFun (sigmaEmbedding_step pds method sub h x).symm i)
      · refine (norm_fderivWithin_le_of_lipschitzOn hSk_conv hSk_ud hSk_cl hy_cd fun x hx ↦ ?_).1
        have hx_nhds : S_k ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
        have hx_mem : x ∈ S_k := interior_subset hx
        have hx_pos : ∀ r l, 0 < x r l :=
          fun r l ↦ lt_of_lt_of_le hμ ((Set.mem_univ_pi.mp hx_mem r l).1)
        have hσ_pos : ∀ j, 0 < σ_prev x j := fun j ↦ lt_of_lt_of_le hσ_sub (hσp_lb x hx_mem j)
        rw [fderivWithin_of_mem_nhds hx_nhds]
        refine ContinuousLinearMap.opNorm_le_bound _ hL_σ fun u ↦ ?_
        let A_fn : (Fin k → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
          fun z ↦ method.stepMatrix pds h (σ_prev z) z
        let v_fn : (Fin k → Fin N → ℝ) → Fin N → ℝ := fun z ↦ ∑ r : Fin k, method.alpha r • z r
        have hA_cd : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ A_fn z i j) S_k := by
          intro i j; simp only [A_fn, MPLMMethod.stepMatrix_apply]
          refine contDiffOn_const.sub (contDiffOn_const.mul (ContDiffOn.sum fun r _ ↦ ?_))
          exact contDiffOn_const.mul ((hK_cd r i j).mul
            (((contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).contDiffOn.comp hσp_cd
              (Set.mapsTo_univ _ _)).inv fun z hz ↦ (lt_of_lt_of_le hσ_sub (hσp_lb z hz j)).ne'))
        have hy_diff : DifferentiableAt ℝ y_step x :=
          (hy_cd.differentiableOn one_ne_zero x hx_mem).differentiableAt hx_nhds
        let vCLM : (Fin k → Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
          ∑ r : Fin k, method.alpha r • ContinuousLinearMap.proj (R := ℝ) r
        have hv_eq : v_fn = vCLM := by ext z i; simp [v_fn, vCLM]
        have hv_norm : ‖vCLM‖ ≤ 1 := (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun r _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NonnegCoeffs.alpha_nonneg r)]
          exact (mul_le_mul_of_nonneg_left (norm_proj_le r) (NonnegCoeffs.alpha_nonneg r)).trans_eq
            (mul_one _)).trans_eq hα_sum
        have hA_diff : DifferentiableAt ℝ A_fn x := differentiableAt_pi.mpr fun i ↦
          differentiableAt_pi.mpr fun j ↦
            ((hA_cd i j).differentiableOn one_ne_zero x hx_mem).differentiableAt hx_nhds
        have hmul_ev : (fun z ↦ A_fn z *ᵥ y_step z) =ᶠ[𝓝 x] v_fn := by
          filter_upwards [hx_nhds] with z hz
          exact stepMatrix_mulVec_mplmStep method pds h (σ_prev z) z
            (stepMatrix_isUnit method pds hh0
              (fun r l ↦ lt_of_lt_of_le hμ ((Set.mem_univ_pi.mp hz r l).1))
              (fun j ↦ lt_of_lt_of_le hσ_sub (hσp_lb z hz j)))
        have hprod_fd : fderiv ℝ (fun z ↦ A_fn z *ᵥ y_step z) x u =
            (fderiv ℝ A_fn x u) *ᵥ y_step x + A_fn x *ᵥ (fderiv ℝ y_step x u) := by
          ext i
          have hd_mul : DifferentiableAt ℝ (fun z ↦ A_fn z *ᵥ y_step z) x := by
            rw [differentiableAt_pi]; intro l
            have hrow : (fun z ↦ (A_fn z *ᵥ y_step z) l) =
                ∑ m : Fin N, (fun z ↦ A_fn z l m) * (fun z ↦ y_step z m) := by
              ext z; simp [Matrix.mulVec, dotProduct]
            rw [hrow]; exact DifferentiableAt.sum fun m _ ↦
              (((hA_cd l m).differentiableOn one_ne_zero x hx_mem).differentiableAt hx_nhds).mul
                (differentiableAt_pi.mp hy_diff m)
          rw [← fderiv_proj_apply hd_mul i]
          have hterm : ∀ j ∈ Finset.univ, HasFDerivAt (fun z ↦ A_fn z i j * y_step z j)
              (A_fn x i j • fderiv ℝ (fun z ↦ y_step z j) x +
                y_step x j • fderiv ℝ (fun z ↦ A_fn z i j) x) x := fun j _ ↦
            (((hA_cd i j).differentiableOn one_ne_zero x hx_mem).differentiableAt
              hx_nhds).hasFDerivAt.mul (differentiableAt_pi.mp hy_diff j).hasFDerivAt
          have heq_row : (fun z ↦ (A_fn z *ᵥ y_step z) i) =
              ∑ j : Fin N, fun z ↦ A_fn z i j * y_step z j := by
            ext z
            simp [Matrix.mulVec, dotProduct]
          rw [heq_row, (HasFDerivAt.sum hterm).fderiv, sum_apply]
          simp only [Matrix.mulVec, dotProduct, Pi.add_apply, add_apply,
            smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [fderiv_matrix_proj_apply hA_diff i j, fderiv_proj_apply hy_diff j]; ring
        have hfd_solve : fderiv ℝ y_step x u =
            (A_fn x)⁻¹ *ᵥ (fderiv ℝ v_fn x u - (fderiv ℝ A_fn x u) *ᵥ y_step x) := by
          have h1 : (fderiv ℝ A_fn x u) *ᵥ y_step x + A_fn x *ᵥ (fderiv ℝ y_step x u) =
              fderiv ℝ v_fn x u := by rw [← hprod_fd, hmul_ev.fderiv_eq]
          have hdet : IsUnit (A_fn x).det := (Matrix.isUnit_iff_isUnit_det _).mp
            (stepMatrix_isUnit method pds hh0 hx_pos hσ_pos)
          rw [← Matrix.one_mulVec (fderiv ℝ y_step x u), ← Matrix.nonsing_inv_mul _ hdet,
            ← Matrix.mulVec_mulVec, eq_sub_of_add_eq' h1]
        have hσ_diff : DifferentiableAt ℝ σ_prev x :=
          (hσp_cd.differentiableOn one_ne_zero x hx_mem).differentiableAt hx_nhds
        have hA_fd_entry : ∀ i j : Fin N, |fderiv ℝ A_fn x u i j| ≤ C_A_entry * ‖u‖ := by
          intro i j; let pj := (ContinuousLinearMap.proj (R := ℝ) j : (Fin N → ℝ) →L[ℝ] ℝ)
          rw [← fderiv_matrix_proj_apply hA_diff i j]
          have hσj_diff := differentiableAt_pi.mp hσ_diff j
          have hσj_fd : ‖fderiv ℝ (fun z ↦ σ_prev z j) x‖ ≤ L_sub := by
            change ‖fderiv ℝ (⇑pj ∘ σ_prev) x‖ ≤ L_sub
            rw [(pj.hasFDerivAt.comp x hσ_diff.hasFDerivAt).fderiv]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
              (mul_le_mul_of_nonneg_right (norm_proj_le j) (norm_nonneg _)).trans
                (by rw [one_mul]; exact hσp_fd x hx)
          have hinv_diff := hσj_diff.inv (hσ_pos j).ne'
          have hinv_fd := fderiv_inv_norm_le hσ_sub hσj_diff (hσp_lb x hx_mem j) hσj_fd
          have hterm_has : ∀ r ∈ Finset.univ, HasFDerivAt
              (fun z ↦ method.beta r * (K_mat z r i j * (σ_prev z j)⁻¹))
              (method.beta r • (K_mat x r i j • fderiv ℝ (fun z ↦ (σ_prev z j)⁻¹) x +
                (σ_prev x j)⁻¹ • fderiv ℝ (fun z ↦ K_mat z r i j) x)) x := fun r _ ↦
            (((hK_cd r i j).differentiableOn one_ne_zero x hx_mem).differentiableAt hx_nhds
              |>.hasFDerivAt.mul hinv_diff.hasFDerivAt).const_mul (method.beta r)
          have heq_A : (fun z ↦ A_fn z i j) =
              (fun _ ↦ if i = j then (1 : ℝ) else 0) -
                h • ∑ r : Fin k, fun z ↦ method.beta r * (K_mat z r i j * (σ_prev z j)⁻¹) := by
            ext z; simp [A_fn, MPLMMethod.stepMatrix_apply, K_mat, ProdDestruction.destVec_apply]
          rw [heq_A, ((hasFDerivAt_const (if i = j then (1 : ℝ) else 0) x).sub
            ((HasFDerivAt.sum hterm_has).const_smul h)).fderiv]
          simp only [smul_add, zero_sub, neg_apply, smul_apply, sum_apply, add_apply,
            smul_eq_mul, abs_neg, abs_mul, abs_of_nonneg hh0]
          simp only [← mul_add]
          calc h * |∑ r : Fin k, method.beta r *
                  (K_mat x r i j * fderiv ℝ (fun z ↦ (σ_prev z j)⁻¹) x u +
                    (σ_prev x j)⁻¹ * fderiv ℝ (fun z ↦ K_mat z r i j) x u)|
              ≤ 1 * ∑ r : Fin k, method.beta r *
                  (|K_mat x r i j| * |fderiv ℝ (fun z ↦ (σ_prev z j)⁻¹) x u| +
                    |(σ_prev x j)⁻¹| * |fderiv ℝ (fun z ↦ K_mat z r i j) x u|) := by
                refine mul_le_mul hh1 ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun r _ ↦ ?_)) (abs_nonneg _) zero_le_one
                rw [abs_mul, abs_of_nonneg (NonnegCoeffs.beta_nonneg r)]
                exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_mul,
                  abs_mul]))
                  (NonnegCoeffs.beta_nonneg r)
            _ ≤ ∑ r : Fin k, method.beta r *
                  (M_K * ((L_sub / σ_sub ^ 2) * ‖u‖) + σ_sub⁻¹ * (M_K * ‖u‖)) := by
                rw [one_mul]; refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_
                  (NonnegCoeffs.beta_nonneg r)
                have hK_x := hK_spec r i j x hx_mem; have hK1 := hK_x.1
                have hK_fd_norm : ‖fderiv ℝ (fun z ↦ K_mat z r i j) x‖ ≤ M_K := by
                  rw [← fderivWithin_of_mem_nhds hx_nhds]; exact hK_x.2
                have hK_fd_u : |fderiv ℝ (fun z ↦ K_mat z r i j) x u| ≤ M_K * ‖u‖ :=
                  (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ u).trans
                    (mul_le_mul_of_nonneg_right hK_fd_norm (norm_nonneg u))
                have hinv_fd_u : |fderiv ℝ (fun z ↦ (σ_prev z j)⁻¹) x u| ≤
                    (L_sub / σ_sub ^ 2) * ‖u‖ :=
                  (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ u).trans
                    (mul_le_mul_of_nonneg_right hinv_fd (norm_nonneg u))
                have hinv_x : |(σ_prev x j)⁻¹| ≤ σ_sub⁻¹ :=
                  (abs_of_pos (inv_pos.mpr (hσ_pos j))).trans_le (inv_anti₀ hσ_sub (hσp_lb x
                    hx_mem j))
                gcongr
            _ = C_A_entry * ‖u‖ := by rw [← Finset.sum_mul]; dsimp [C_A_entry, βsum]; ring
        have hy_norm : ‖y_step x‖ ≤ (N : ℝ) * η := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
          rw [Real.norm_eq_abs, abs_of_pos (mplmStep_pos pds hα_pos hh0 hx_pos hσ_pos j)]
          have hsum_y : ∑ l : Fin N, y_step x l =
              ∑ r : Fin k, method.alpha r * ∑ l : Fin N, x r l := by
            calc ∑ l : Fin N, y_step x l = ∑ l : Fin N, ∑ m : Fin N, (A_fn x)⁻¹ l m * v_fn x m :=
              rfl
              _ = ∑ m : Fin N, (∑ l : Fin N, (A_fn x)⁻¹ l m) * v_fn x m := by
                  rw [Finset.sum_comm];
                    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
              _ = ∑ m : Fin N, v_fn x m := Finset.sum_congr rfl fun m _ ↦ by
                  rw [stepMatrix_inv_sum_col method pds hh0 hx_pos hσ_pos m, one_mul]
              _ = ∑ r : Fin k, method.alpha r * ∑ l : Fin N, x r l := by
                  simp only [v_fn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                  rw [Finset.sum_comm];
                    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          have hsum_le : ∑ r : Fin k, method.alpha r * ∑ l : Fin N, x r l ≤ (N : ℝ) * η :=
            (Finset.sum_le_sum (g := fun r ↦ method.alpha r * ((N : ℝ) * η)) fun r _ ↦
              mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum fun l _ ↦ (Set.mem_univ_pi.mp hx_mem r l).2).trans_eq
                  (by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]))
                (NonnegCoeffs.alpha_nonneg r)).trans_eq (by rw [← Finset.sum_mul, hα_sum, one_mul])
          linarith [Finset.single_le_sum
            (fun l _ ↦ (mplmStep_pos pds hα_pos hh0 hx_pos hσ_pos l).le) (Finset.mem_univ j)]
        have hAu_norm : ‖(fderiv ℝ A_fn x u) *ᵥ y_step x‖ ≤ C_A * ((N : ℝ) * η) * ‖u‖ :=
          (matrix_mulVec_norm_le_of_entry_bound _ (by positivity) hA_fd_entry _).trans <|
            (mul_le_mul_of_nonneg_left hy_norm (by positivity)).trans_eq (by dsimp [C_A]; ring)
        have hvu_norm : ‖fderiv ℝ v_fn x u‖ ≤ ‖u‖ := by
          rw [hv_eq, vCLM.hasFDerivAt.fderiv]; exact (ContinuousLinearMap.le_opNorm _ u).trans
            ((mul_le_mul_of_nonneg_right hv_norm (norm_nonneg u)).trans_eq (one_mul _))
        have hAinv_entry : ∀ i j : Fin N, |(A_fn x)⁻¹ i j| ≤ 1 := fun i j ↦
          (abs_of_nonneg (stepMatrix_inv_nonneg method pds hh0 hx_pos hσ_pos i j)).trans_le
            (stepMatrix_inv_apply_le_one method pds hh0 hx_pos hσ_pos i j)
        rw [hfd_solve]
        calc ‖(A_fn x)⁻¹ *ᵥ (fderiv ℝ v_fn x u - (fderiv ℝ A_fn x u) *ᵥ y_step x)‖
            ≤ (N : ℝ) * 1 * ‖fderiv ℝ v_fn x u - (fderiv ℝ A_fn x u) *ᵥ y_step x‖ :=
              matrix_mulVec_norm_le_of_entry_bound _ zero_le_one hAinv_entry _
          _ ≤ (N : ℝ) * 1 * (‖fderiv ℝ v_fn x u‖ + ‖(fderiv ℝ A_fn x u) *ᵥ y_step x‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
          _ ≤ (N : ℝ) * 1 * (‖u‖ + C_A * ((N : ℝ) * η) * ‖u‖) := by gcongr
          _ = L_σ * ‖u‖ := by dsimp [L_σ]; ring

/-- Order-$p$ PWD approximation condition for `sigmaEmbedding pds tree h`
along any positive trajectory of a $C^p$ conservative PDS. -/
theorem sigmaEmbedding_approx {N p : ℕ} (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i, 0 < y₀ i) (hp : 1 ≤ p)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.dest z i j) (omegaZero y₀)) :
    ∀ {k : ℕ} (tree : PWDTree k), tree.HasOrder p →
      ∃ Cσ ≥ 0, ∃ hσ₀ > 0, ∀ h : ℝ, 0 < h → h ≤ hσ₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
        ∀ i : Fin N,
          |sigmaEmbedding pds tree h (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i -
            y ((n : ℝ) * h) i| ≤ Cσ * h ^ p := by
  have hyΩ := odeTrajectory_mem_omegaZero pds hT.le hy hy₀
  have hrhs_1 : ContDiffOn ℝ 1 pds.rhsVec (omegaZero y₀) := by
    rw [contDiffOn_pi]; intro i; simp only [ProdDestruction.rhsVec_apply]
    exact (ContDiffOn.sum fun j _ ↦ (hprod i j).of_le (by exact_mod_cast hp)).sub
      (ContDiffOn.sum fun j _ ↦ (hdest i j).of_le (by exact_mod_cast hp))
  obtain ⟨L_y, hL_y, _, hy_lip⟩ := bounded_norm_fderivWithin_of_contDiffOn isCompact_Icc
    (convex_Icc 0 T) (uniqueDiffOn_Icc hT)
    ((contDiffOn_odeTrajectory hT hy hyΩ hrhs_1).of_le (by norm_num))
  intro k tree
  induction tree generalizing p with
  | mpe =>
    intro htree; have hp1 : p = 1 := (hasOrder_mpe_iff p).mp htree; subst hp1
    refine ⟨L_y, hL_y, 1, zero_lt_one, fun h hh0 _ n hn hnT i ↦ ?_⟩
    rw [sigmaEmbedding_mpe, pow_one, ← Real.norm_eq_abs]
    have ht1 : (((n - 1 : ℕ) : ℝ) * h) ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hh0.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh0.le).trans hnT⟩
    have hsub_t : (((n - 1 : ℕ) : ℝ) * h) - (n : ℝ) * h = -h := by
      rw [Nat.cast_sub hn]; push_cast; ring
    calc ‖y (((n - 1 : ℕ) : ℝ) * h) i - y ((n : ℝ) * h) i‖
        ≤ ‖y (((n - 1 : ℕ) : ℝ) * h) - y ((n : ℝ) * h)‖ :=
          norm_le_pi_norm (y (((n - 1 : ℕ) : ℝ) * h) - y ((n : ℝ) * h)) i
      _ ≤ L_y * ‖(((n - 1 : ℕ) : ℝ) * h) - (n : ℝ) * h‖ :=
          hy_lip _ ht1 _ ⟨mul_nonneg (Nat.cast_nonneg _) hh0.le, hnT⟩
      _ = L_y * h := by rw [hsub_t, Real.norm_eq_abs, abs_neg, abs_of_pos hh0]
  | @step k method kSub sub ih =>
    intro htree
    rcases p with _ | _ | q
    · exact False.elim ((hasOrder_step_zero method sub).mp htree)
    · exact False.elim ((hasOrder_step_one method sub).mp htree)
    · obtain ⟨_, hkSub, hnn, hcons, hsub_ord⟩ := (hasOrder_step_iff method sub q).mp htree
      let _ : NonnegCoeffs method := hnn
      have hprod_sub : ∀ i j : Fin N, ContDiffOn ℝ (q + 1 : ℕ) (fun z ↦ pds.prod z i j)
          (omegaZero y₀) := fun i j ↦ (hprod i j).of_le (by exact_mod_cast Nat.le_succ (q + 1))
      have hdest_sub : ∀ i j : Fin N, ContDiffOn ℝ (q + 1 : ℕ) (fun z ↦ pds.dest z i j)
          (omegaZero y₀) := fun i j ↦ (hdest i j).of_le (by exact_mod_cast Nat.le_succ (q + 1))
      obtain ⟨C_sub, hC_sub, h_sub, hh_sub, hsub_app⟩ :=
        ih (by omega) hprod_sub hdest_sub hsub_ord
      let σ_fam : ℝ → ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ :=
        fun h _ x ↦ sigmaEmbedding pds sub h (sliceHistory x)
      have hfam_app : ∀ h : ℝ, 0 < h → h ≤ h_sub → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T → ∀ i : Fin N,
          |σ_fam h n (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i - y ((n : ℝ) * h) i| ≤
            C_sub * h ^ (q + 1) := by
        intro h hh0 hhle n hn hnT i
        have hslice_eq : sliceHistory (k := k) (kSub := kSub)
            (fun r : Fin k ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) =
            fun r : Fin kSub ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) := by
          ext r j; have hr : (r : ℕ) < k := lt_of_lt_of_le r.isLt hkSub
          simp [sliceHistory_apply, hr]
        dsimp [σ_fam]; rw [hslice_eq]; exact hsub_app h hh0 hhle n (hkSub.trans hn) hnT i
      obtain ⟨C_lte, hC_lte, h_lte, hh_lte, h_lte_bd⟩ :=
        localTruncationError_bound_of_pwd_family method pds hT hy hy₀ (by omega)
          hprod_sub hdest_sub hcons σ_fam hC_sub hh_sub hfam_app
      refine ⟨(N : ℝ) * C_lte, by positivity, h_lte, hh_lte, fun h hh0 hhle n hn hnT i ↦ ?_⟩
      let past : Fin k → Fin N → ℝ := fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)
      have hpast_pos : ∀ r l, 0 < past r l := fun r l ↦
        IsPositivePDS.pos_of_pos hT.le hy hy₀ _ ⟨mul_nonneg (Nat.cast_nonneg _) hh0.le,
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh0.le).trans hnT⟩ l
      have hσ_pos : ∀ j, 0 < σ_fam h n past j := fun j ↦ by
        dsimp [σ_fam]; refine sigmaEmbedding_pos pds (by omega) sub hsub_ord hh0.le (fun r l ↦ ?_) j
        have hr : (r : ℕ) < k := lt_of_lt_of_le r.isLt hkSub
        simp only [sliceHistory_apply, hr, ↓reduceDIte]; exact hpast_pos ⟨r.1, hr⟩ l
      let A := method.stepMatrix pds h (σ_fam h n past) past
      have hunit := stepMatrix_isUnit method pds hh0.le hpast_pos hσ_pos
      have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
      have hdiff_eq : y ((n : ℝ) * h) - method.mplmStep pds h (σ_fam h n past) past =
          A⁻¹ *ᵥ (method.localTruncationError pds (σ_fam h n) y h n) := by
        rw [← Matrix.one_mulVec (y ((n : ℝ) * h) - _), ← Matrix.nonsing_inv_mul _ hdet,
          ← Matrix.mulVec_mulVec]
        congr 1; exact stepMatrix_mulVec_sub_mplmStep_eq_localTruncationError method pds
          (σ_fam h n) y h n hunit
      rw [sigmaEmbedding_step, ← abs_neg, neg_sub]
      change |(y ((n : ℝ) * h) - method.mplmStep pds h (σ_fam h n past) past) i| ≤ _
      rw [congrFun hdiff_eq i]; simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ 1 * (C_lte * h ^ (q + 1 + 1))) fun j _ ↦ ?_).trans_eq
          (by simp [mul_assoc])
      rw [abs_mul, abs_of_nonneg (stepMatrix_inv_nonneg method pds hh0.le hpast_pos hσ_pos i j)]
      exact mul_le_mul (stepMatrix_inv_apply_le_one method pds hh0.le hpast_pos hσ_pos i j)
        (h_lte_bd h hh0 hhle n hn hnT j) (abs_nonneg _) zero_le_one

/-- Theorem 3.6: any `k`-step MPLM method `M` of pre-consistency order `p ≥ 1` whose PWDs are
computed by a recursive `PWDTree` of `kSub ≤ k` steps and order `p` (via `sliceHistory`) is
globally convergent of order `p`. -/
theorem mplmIterate_convergence_of_pwdTree {k kSub N p : ℕ} (hk : 1 ≤ k) (hkSub : kSub ≤ k)
    (M : MPLMMethod k) [NonnegCoeffs M] (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i, 0 < y₀ i) (hp : 1 ≤ p)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (hcons : M.LMPreConsistent p)
    (y_init : ℝ → Fin k → Fin N → ℝ) {C_init h_init : ℝ} (hC_init : 0 ≤ C_init)
    (hh_init : 0 < h_init)
    (hy_init_pos : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ (m : Fin k) (i : Fin N), 0 < y_init h m i)
    (hy_init_sum : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin k, ∑ i : Fin N,
      y_init h m i = ∑ i : Fin N, y₀ i)
    (hy_init_err : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin k,
      ‖y ((m : ℝ) * h) - y_init h m‖ ≤ C_init * h ^ p)
    (tree : PWDTree kSub) (htree : tree.HasOrder p) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖y ((n : ℝ) * h) - M.mplmIterate pds h
        (fun _ x ↦ sigmaEmbedding pds tree h (sliceHistory x)) (y_init h) n‖ ≤
        C * h ^ p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun _ _ _ _ _ ↦ by
      rw [zero_mul, norm_le_zero_iff]; ext i; exact Fin.elim0 i⟩
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  obtain ⟨μ, hμ_pos, hμ_le⟩ := odeTrajectory_pos_lower_bound pds hT.le hy hy₀
  obtain ⟨hμη, _, _, hprod_1, hdest_1⟩ := omega_half_data hT hy hy₀ hp hprod hdest hμ_pos hμ_le
  obtain ⟨σ_min, hσ_min, L_σ, hL_σ, h_unif⟩ :=
    sigmaEmbedding_uniform_bounds pds hp (half_pos hμ_pos) hμη hprod_1 hdest_1 tree htree
  obtain ⟨Cσ, hCσ, hσ₀, hhσ₀, h_app⟩ :=
    sigmaEmbedding_approx pds hT hy hy₀ hp hprod hdest tree htree
  let η : ℝ := ∑ i : Fin N, y₀ i
  let Ω : Set (Fin N → ℝ) := compactOmega N (μ / 2) η
  let S_k : Set (Fin k → Fin N → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Ω)
  let S_sub : Set (Fin kSub → Fin N → ℝ) := Set.univ.pi (fun _ : Fin kSub ↦ Ω)
  obtain ⟨hSk_conv, hSk_ud, hSk_cl⟩ := closure_interior_compactOmega_pi (l := k) (N := N) hμη
  have hslice_maps : Set.MapsTo (sliceHistory (k := k) (kSub := kSub) (N := N)) S_k S_sub := by
    intro x hx; rw [Set.mem_univ_pi] at hx ⊢; intro r
    have hr : (r : ℕ) < k := lt_of_lt_of_le r.isLt hkSub
    simp only [sliceHistory_apply, hr, ↓reduceDIte]; exact hx ⟨r.1, hr⟩
  let sliceCLM : (Fin k → Fin N → ℝ) →L[ℝ] (Fin kSub → Fin N → ℝ) :=
    ContinuousLinearMap.pi fun r : Fin kSub ↦
      if hr : (r : ℕ) < k then ContinuousLinearMap.proj (R := ℝ) (⟨r.1, hr⟩ : Fin k) else 0
  have hslice_eq : (sliceHistory (k := k) (kSub := kSub) (N := N)) = sliceCLM := by
    ext x r i; simp only [sliceHistory_apply, sliceCLM, ContinuousLinearMap.pi_apply]
    split_ifs with hr <;> rfl
  have hslice_norm : ‖sliceCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]; intro r
    simp only [sliceCLM, ContinuousLinearMap.pi_apply]; split_ifs with hr
    · exact norm_le_pi_norm x ⟨r.1, hr⟩
    · simp [norm_nonneg]
  have hint_slice : ∀ x ∈ interior S_k, sliceHistory (kSub := kSub) x ∈ interior S_sub := by
    intro x hx; rw [hslice_eq]; have hint_k : x ∈ interior S_k := hx
    rw [show S_k = Set.univ.pi (fun _ : Fin k ↦ Set.univ.pi (fun _ : Fin N ↦ Set.Icc (μ / 2) η))
      by simp only [S_k, Ω, compactOmega_eq_pi], interior_pi_set Set.finite_univ] at hint_k
    rw [show S_sub =
      Set.univ.pi (fun _ : Fin kSub ↦ Set.univ.pi (fun _ : Fin N ↦ Set.Icc (μ / 2) η))
      by simp only [S_sub, Ω, compactOmega_eq_pi], interior_pi_set Set.finite_univ]
    intro r _; have hr : (r : ℕ) < k := lt_of_lt_of_le r.isLt hkSub
    rw [show sliceCLM x r = x ⟨r.1, hr⟩ by simp [sliceCLM, hr]]
    exact hint_k ⟨r.1, hr⟩ (Set.mem_univ _)
  let σ_fam : ℝ → ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ :=
    fun h _ x ↦ sigmaEmbedding pds tree h (sliceHistory x)
  refine mplmIterate_convergence_of_pwd_family hk M pds hT hy hy₀ hp hprod hdest hcons y_init
    hC_init hh_init hy_init_pos hy_init_sum hy_init_err hμ_pos hμ_le σ_fam ?_
    hσ_min hL_σ zero_lt_one ?_ ?_ ?_ hCσ hhσ₀ ?_
  · intro h hh0 _ x hx i
    refine sigmaEmbedding_pos pds hp tree htree hh0.le (fun r l ↦ ?_) i
    have hr : (r : ℕ) < k := lt_of_lt_of_le r.isLt hkSub
    simp only [sliceHistory_apply, hr, ↓reduceDIte]; exact hx ⟨r.1, hr⟩ l
  · intro h hh0 hh1 _ _ _ x hx i
    exact (h_unif h hh0.le hh1).1 (sliceHistory x) (hslice_maps hx) i
  · intro h hh0 hh1 _ _ _
    exact (h_unif h hh0.le hh1).2.1.comp (by rw [hslice_eq]; exact sliceCLM.contDiff.contDiffOn)
      hslice_maps
  · intro h hh0 hh1 _ _ _
    have hcd : ContDiffOn ℝ 1 (σ_fam h 0) S_k :=
      (h_unif h hh0.le hh1).2.1.comp (by rw [hslice_eq]; exact sliceCLM.contDiff.contDiffOn)
        hslice_maps
    refine (norm_fderivWithin_le_of_lipschitzOn hSk_conv hSk_ud hSk_cl hcd fun x hx ↦ ?_).1
    have hx_mem : x ∈ S_k := interior_subset hx
    have hsub_diff : DifferentiableAt ℝ (sigmaEmbedding pds tree h) (sliceCLM x) := by
      rw [← hslice_eq]
      exact ((h_unif h hh0.le hh1).2.1.differentiableOn one_ne_zero (sliceHistory x)
        (hslice_maps hx_mem)).differentiableAt (mem_interior_iff_mem_nhds.mp (hint_slice x hx))
    have hσ_eq : σ_fam h 0 = (sigmaEmbedding pds tree h) ∘ sliceCLM := by
      ext z; dsimp [σ_fam]; rw [hslice_eq]
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx), hσ_eq,
      (hsub_diff.hasFDerivAt.comp x (sliceCLM.hasFDerivAt (x := x))).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hslice_norm hL_σ).trans_eq (mul_one _))
    rw [← hslice_eq,
      ← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint_slice x hx))]
    exact (h_unif h hh0.le hh1).2.2 _ (hslice_maps hx_mem)
  · intro h hh0 hhle n hn hnT i
    have hslice_traj : sliceHistory (k := k) (kSub := kSub)
        (fun r : Fin k ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) =
        fun r : Fin kSub ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) := by
      ext r j; have hr : (r : ℕ) < k := lt_of_lt_of_le r.isLt hkSub
      simp [sliceHistory_apply, hr]
    dsimp [σ_fam]; rw [hslice_traj]; exact h_app h hh0 hhle n (hkSub.trans hn) hnT i

end Theorem36SigmaEmbedding

/-! ### 4. Concrete Table 1 $\sigma$-Embedding Trees and Convergence Corollaries -/

section ConcreteTable1Trees

private lemma sliceHistory_self {k N : ℕ} (x : Fin k → Fin N → ℝ) :
    sliceHistory (kSub := k) x = x := by
  ext r i; simp [sliceHistory_apply, r.isLt]

/-- Order-1 $\sigma$-embedding PWD tree for `mpeMethod` ($\sigma_i(\bm{x}^1) = x^1_i$). -/
@[expose, nolint defsWithUnderscore] def mpeTree : PWDTree 1 := .mpe
/-- Definitional unfolding of `mpeTree`. -/
lemma mpeTree_def : mpeTree = .mpe := rfl
/-- Order-2 $\sigma$-embedding PWD tree for `mplm22`, computing $\bm{\sigma}^{(1)}$ via 1-step
`mpeMethod` backed by `mpeTree`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mplm22Tree : PWDTree 1 := .step mpeMethod mpeTree
/-- Definitional unfolding of `mplm22Tree`. -/
lemma mplm22Tree_def : mplm22Tree = .step mpeMethod mpeTree := rfl
/-- Order-3 $\sigma$-embedding PWD tree for `mplm43`, computing $\bm{\sigma}^{(2)}$ via 2-step
`mplm22` backed by `mplm22Tree`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mplm43Tree : PWDTree 2 := .step mplm22 mplm22Tree
/-- Definitional unfolding of `mplm43Tree`. -/
lemma mplm43Tree_def : mplm43Tree = .step mplm22 mplm22Tree := rfl
/-- Order-4 $\sigma$-embedding PWD tree for `mplm54`, computing $\bm{\sigma}^{(3)}$ via 4-step
`mplm43` backed by `mplm43Tree`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mplm54Tree : PWDTree 4 := .step mplm43 mplm43Tree
/-- Definitional unfolding of `mplm54Tree`. -/
lemma mplm54Tree_def : mplm54Tree = .step mplm43 mplm43Tree := rfl
/-- Order-5 $\sigma$-embedding PWD tree for `mplm75`, computing $\bm{\sigma}^{(4)}$ via 5-step
`mplm54` backed by `mplm54Tree`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mplm75Tree : PWDTree 5 := .step mplm54 mplm54Tree
/-- Definitional unfolding of `mplm75Tree`. -/
lemma mplm75Tree_def : mplm75Tree = .step mplm54 mplm54Tree := rfl
/-- Order-6 $\sigma$-embedding PWD tree for `mplm106`, computing $\bm{\sigma}^{(5)}$ via 7-step
`mplm75` backed by `mplm75Tree`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mplm106Tree : PWDTree 7 := .step mplm75 mplm75Tree
/-- Definitional unfolding of `mplm106Tree`. -/
lemma mplm106Tree_def : mplm106Tree = .step mplm75 mplm75Tree := rfl

/-- `mpeTree` has accuracy order 1. -/
theorem hasOrder_mpeTree : mpeTree.HasOrder 1 := trivial
/-- `mplm22Tree` has accuracy order 2. -/
theorem hasOrder_mplm22Tree : mplm22Tree.HasOrder 2 :=
  ⟨by decide, by decide, instNonnegCoeffsMpeMethod, lmPreConsistent_mpeMethod, hasOrder_mpeTree⟩
/-- `mplm43Tree` has accuracy order 3. -/
theorem hasOrder_mplm43Tree : mplm43Tree.HasOrder 3 :=
  ⟨by decide, by decide, instNonnegCoeffsMplm22, lmPreConsistent_mplm22, hasOrder_mplm22Tree⟩
/-- `mplm54Tree` has accuracy order 4. -/
theorem hasOrder_mplm54Tree : mplm54Tree.HasOrder 4 :=
  ⟨by decide, by decide, instNonnegCoeffsMplm43, lmPreConsistent_mplm43, hasOrder_mplm43Tree⟩
/-- `mplm75Tree` has accuracy order 5. -/
theorem hasOrder_mplm75Tree : mplm75Tree.HasOrder 5 :=
  ⟨by decide, by decide, instNonnegCoeffsMplm54, lmPreConsistent_mplm54, hasOrder_mplm54Tree⟩
/-- `mplm106Tree` has accuracy order 6. -/
theorem hasOrder_mplm106Tree : mplm106Tree.HasOrder 6 :=
  ⟨by decide, by decide, instNonnegCoeffsMplm75, lmPreConsistent_mplm75, hasOrder_mplm75Tree⟩

/-- First-order global convergence of Modified Patankar Euler (`mpeMethod` with `mpeTree`). -/
theorem mplmIterate_convergence_mpe {N : ℕ} (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i,
      0 < y₀ i)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (y_init : ℝ → Fin 1 → Fin N → ℝ) {C_init h_init : ℝ} (hC_init : 0 ≤ C_init) (hh_init : 0 <
      h_init)
    (hy_init_pos : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ (m : Fin 1) (i : Fin N), 0 < y_init h m i)
    (hy_init_sum : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 1, ∑ i : Fin N,
      y_init h m i = ∑ i : Fin N, y₀ i)
    (hy_init_err : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 1,
      ‖y ((m : ℝ) * h) - y_init h m‖ ≤ C_init * h ^ 1) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖y ((n : ℝ) * h) - mpeMethod.mplmIterate pds h
        (fun _ ↦ sigmaEmbedding pds mpeTree h) (y_init h) n‖ ≤ C * h ^ 1 := by
  simpa only [sliceHistory_self] using
    mplmIterate_convergence_of_pwdTree le_rfl le_rfl mpeMethod pds hT hy hy₀ le_rfl hprod hdest
      lmPreConsistent_mpeMethod y_init hC_init hh_init hy_init_pos hy_init_sum hy_init_err mpeTree
      hasOrder_mpeTree

/-- Second-order global convergence of Table 1 $\mathrm{MPLM}\text{-}2(2)$ (`mplm22` with MPE
predictor `mplm22Tree`). -/
theorem mplmIterate_convergence_mplm22 {N : ℕ} (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i,
      0 < y₀ i)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (y_init : ℝ → Fin 2 → Fin N → ℝ) {C_init h_init : ℝ} (hC_init : 0 ≤ C_init) (hh_init : 0 <
      h_init)
    (hy_init_pos : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ (m : Fin 2) (i : Fin N), 0 < y_init h m i)
    (hy_init_sum : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 2, ∑ i : Fin N,
      y_init h m i = ∑ i : Fin N, y₀ i)
    (hy_init_err : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 2,
      ‖y ((m : ℝ) * h) - y_init h m‖ ≤ C_init * h ^ 2) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖y ((n : ℝ) * h) - mplm22.mplmIterate pds h
        (fun _ x ↦ sigmaEmbedding pds mplm22Tree h (sliceHistory x)) (y_init h) n‖ ≤ C * h ^ 2 :=
  mplmIterate_convergence_of_pwdTree (by decide) (by decide) mplm22 pds hT hy hy₀ (by decide)
    hprod hdest lmPreConsistent_mplm22 y_init hC_init hh_init hy_init_pos hy_init_sum hy_init_err
    mplm22Tree hasOrder_mplm22Tree

/-- Third-order global convergence of Table 1 $\mathrm{MPLM}\text{-}4(3)$ (`mplm43` with
`mplm43Tree`). -/
theorem mplmIterate_convergence_mplm43 {N : ℕ} (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i,
      0 < y₀ i)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ 3 (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 3 (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (y_init : ℝ → Fin 4 → Fin N → ℝ) {C_init h_init : ℝ} (hC_init : 0 ≤ C_init) (hh_init : 0 <
      h_init)
    (hy_init_pos : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ (m : Fin 4) (i : Fin N), 0 < y_init h m i)
    (hy_init_sum : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 4, ∑ i : Fin N,
      y_init h m i = ∑ i : Fin N, y₀ i)
    (hy_init_err : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 4,
      ‖y ((m : ℝ) * h) - y_init h m‖ ≤ C_init * h ^ 3) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖y ((n : ℝ) * h) - mplm43.mplmIterate pds h
        (fun _ x ↦ sigmaEmbedding pds mplm43Tree h (sliceHistory x)) (y_init h) n‖ ≤ C * h ^ 3 :=
  mplmIterate_convergence_of_pwdTree (by decide) (by decide) mplm43 pds hT hy hy₀ (by decide)
    hprod hdest lmPreConsistent_mplm43 y_init hC_init hh_init hy_init_pos hy_init_sum hy_init_err
    mplm43Tree hasOrder_mplm43Tree

/-- Fourth-order global convergence of Table 1 $\mathrm{MPLM}\text{-}5(4)$ (`mplm54` with
`mplm54Tree`). -/
theorem mplmIterate_convergence_mplm54 {N : ℕ} (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i,
      0 < y₀ i)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ 4 (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 4 (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (y_init : ℝ → Fin 5 → Fin N → ℝ) {C_init h_init : ℝ} (hC_init : 0 ≤ C_init) (hh_init : 0 <
      h_init)
    (hy_init_pos : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ (m : Fin 5) (i : Fin N), 0 < y_init h m i)
    (hy_init_sum : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 5, ∑ i : Fin N,
      y_init h m i = ∑ i : Fin N, y₀ i)
    (hy_init_err : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 5,
      ‖y ((m : ℝ) * h) - y_init h m‖ ≤ C_init * h ^ 4) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖y ((n : ℝ) * h) - mplm54.mplmIterate pds h
        (fun _ x ↦ sigmaEmbedding pds mplm54Tree h (sliceHistory x)) (y_init h) n‖ ≤ C * h ^ 4 :=
  mplmIterate_convergence_of_pwdTree (by decide) (by decide) mplm54 pds hT hy hy₀ (by decide)
    hprod hdest lmPreConsistent_mplm54 y_init hC_init hh_init hy_init_pos hy_init_sum hy_init_err
    mplm54Tree hasOrder_mplm54Tree

/-- Fifth-order global convergence of Table 1 $\mathrm{MPLM}\text{-}7(5)$ (`mplm75` with
`mplm75Tree`). -/
theorem mplmIterate_convergence_mplm75 {N : ℕ} (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i,
      0 < y₀ i)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ 5 (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 5 (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (y_init : ℝ → Fin 7 → Fin N → ℝ) {C_init h_init : ℝ} (hC_init : 0 ≤ C_init) (hh_init : 0 <
      h_init)
    (hy_init_pos : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ (m : Fin 7) (i : Fin N), 0 < y_init h m i)
    (hy_init_sum : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 7, ∑ i : Fin N,
      y_init h m i = ∑ i : Fin N, y₀ i)
    (hy_init_err : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 7,
      ‖y ((m : ℝ) * h) - y_init h m‖ ≤ C_init * h ^ 5) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖y ((n : ℝ) * h) - mplm75.mplmIterate pds h
        (fun _ x ↦ sigmaEmbedding pds mplm75Tree h (sliceHistory x)) (y_init h) n‖ ≤ C * h ^ 5 :=
  mplmIterate_convergence_of_pwdTree (by decide) (by decide) mplm75 pds hT hy hy₀ (by decide)
    hprod hdest lmPreConsistent_mplm75 y_init hC_init hh_init hy_init_pos hy_init_sum hy_init_err
    mplm75Tree hasOrder_mplm75Tree

/-- Sixth-order global convergence of Table 1 $\mathrm{MPLM}\text{-}10(6)$ (`mplm106` with
`mplm106Tree`). -/
theorem mplmIterate_convergence_mplm106 {N : ℕ} (pds : ProdDestruction N) [IsNonnegPDS pds]
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i,
      0 < y₀ i)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ 6 (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 6 (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (y_init : ℝ → Fin 10 → Fin N → ℝ) {C_init h_init : ℝ} (hC_init : 0 ≤ C_init) (hh_init : 0 <
      h_init)
    (hy_init_pos : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ (m : Fin 10) (i : Fin N), 0 < y_init h m i)
    (hy_init_sum : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 10, ∑ i : Fin N,
      y_init h m i = ∑ i : Fin N, y₀ i)
    (hy_init_err : ∀ h : ℝ, 0 < h → h ≤ h_init → ∀ m : Fin 10,
      ‖y ((m : ℝ) * h) - y_init h m‖ ≤ C_init * h ^ 6) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖y ((n : ℝ) * h) - mplm106.mplmIterate pds h
        (fun _ x ↦ sigmaEmbedding pds mplm106Tree h (sliceHistory x)) (y_init h) n‖ ≤ C * h ^ 6 :=
  mplmIterate_convergence_of_pwdTree (by decide) (by decide) mplm106 pds hT hy hy₀ (by decide)
    hprod hdest lmPreConsistent_mplm106 y_init hC_init hh_init hy_init_pos hy_init_sum hy_init_err
    mplm106Tree hasOrder_mplm106Tree

end ConcreteTable1Trees

end Papers.arxiv_2407_12540
