module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Dmitry Zheltkov,
   Alexander Osinsky, "Accelerated alternating minimization algorithm for low-rank
   approximations in the Chebyshev norm", arXiv:2410.05247 (v2),
   https://arxiv.org/abs/2410.05247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05247.AlternatingMin

/-!
# Main Theorems and Non-Degenerate Witnesses for `arXiv:2410.05247`

Formalization of the main theorems of Section 6.2 (`alternance.tex`)
and their proofs (`appendix_theorems.tex`) from
Morozov–Zheltkov–Osinsky, *Accelerated alternating minimization algorithm for low-rank
approximations in the Chebyshev norm*, together with concrete non-degenerate joint-satisfiability
witnesses verifying non-vacuity of the main theorems:

* `necessary_cond` (`theorem:necessary_cond`, `alternance.tex:161-165`): if `r < A.rank`,
  `(Uhat, Vhat)` minimizes `‖A - U * Vᵀ‖` over all rank-`r` factorizations, and
  `IsAMCorrect A Vhat`, then `(A, Uhat, Vhat)` possesses a `2`-way alternance of rank `r`.
* `two_way_alternance_of_limit_point` (`theorem:2d_alternance`, `alternance.tex:167-170`, repaired
  with `IsAMCorrect A Ξ`; see `ErrataWitnesses.counterexample_unrepaired_2d_alternance`): if
  `r < A.rank`, `IsAMCorrect A V0`, `IsAMCorrect A Ξ`, and a subsequence of normalized iterates
  `‖V^{(t)}‖⁻¹ • V^{(t)}` converges to `Ξ`, then `(A, φ(A, Ξ), Ξ)` possesses a `2`-way alternance
  of rank `r`.
* `witness_necessary_cond_and_2d_alternance`: concrete non-degenerate `3 × 3`, rank-`1` witness
  (`A = I₃`, `rank A = 3 > 1`) jointly satisfying all hypotheses of `necessary_cond` and
  `two_way_alternance_of_limit_point` (and exhibiting an explicit `2`-way alternance of rank `1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_05247

open scoped Matrix Matrix.Norms.Elementwise

/-! ### Main theorems (`theorem:necessary_cond` and `theorem:2d_alternance`) -/

/-- **Theorem (`theorem:necessary_cond`, `alternance.tex:161-165`)**: Let `A ∈ ℝ^{m × n}` with
`r < A.rank`, and let `(Uhat, Vhat)` minimize `‖A - U * Vᵀ‖` over all `U ∈ ℝ^{m × r}` and
`V ∈ ℝ^{n × r}`. If alternating minimization starting from `Vhat` is correct (`IsAMCorrect A Vhat`,
which in particular requires `Vhat` to be Chebyshev), then `(A, Uhat, Vhat)` possesses a `2`-way
alternance of rank `r`. -/
theorem necessary_cond {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : r < A.rank)
    {Uhat : Matrix (Fin m) (Fin r) ℝ} {Vhat : Matrix (Fin n) (Fin r) ℝ}
    (hopt : ∀ (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ),
      ‖A - Uhat * Vhatᵀ‖ ≤ ‖A - U * Vᵀ‖)
    (hcorr : IsAMCorrect A Vhat) :
    HasTwoWayAlternance A Uhat Vhat := by
  have hcorr' := (isAMCorrect_def A Vhat).mp hcorr
  have hVhat : Vhat.IsChebyshev := by simpa only [amV_zero] using (hcorr' 0).1
  set Utilde : Matrix (Fin m) (Fin r) ℝ := phi A Vhat
  have hle1 : ‖A - Utilde * Vhatᵀ‖ ≤ ‖A - Uhat * Vhatᵀ‖ :=
    norm_sub_phi_mul_transpose_le A Uhat Vhat
  have hle2 : amLimitError A Vhat ≤ ‖A - Utilde * Vhatᵀ‖ := amLimitError_le_init A Vhat
  have hle3 : ‖A - Uhat * Vhatᵀ‖ ≤ amLimitError A Vhat := by
    rw [amLimitError_def]
    exact le_ciInf fun t ↦ hopt (amU A Vhat t) (amV A Vhat (t + 1))
  have hnorm_eq : ‖A - Utilde * Vhatᵀ‖ = ‖A - Uhat * Vhatᵀ‖ := le_antisymm hle1 (hle3.trans hle2)
  have hE_eq : ‖A - Utilde * Vhatᵀ‖ = amLimitError A Vhat :=
    le_antisymm (hle1.trans hle3) hle2
  have halt_tilde : HasTwoWayAlternance A Utilde Vhat :=
    existence_alternance2 hr hcorr hE_eq
  have hrow_eq : ∀ i ∈ activeRows A Utilde Vhat, Uhat i = Utilde i := by
    intro i hi
    obtain ⟨j, hj⟩ := mem_activeRows_iff.mp hi
    have hj_abs : |(A - Utilde * Vhatᵀ) i j| = ‖A - Utilde * Vhatᵀ‖ := mem_activeSet_iff.mp hj
    have hnorm_tilde : ‖A i - Vhat *ᵥ Utilde i‖ = ‖A - Utilde * Vhatᵀ‖ := by
      refine le_antisymm ?_ ?_
      · rw [← sub_mul_transpose_row]
        exact norm_row_le_matrixNorm (A - Utilde * Vhatᵀ) i
      · calc ‖A - Utilde * Vhatᵀ‖ = |(A - Utilde * Vhatᵀ) i j| := hj_abs.symm
          _ = ‖(A - Utilde * Vhatᵀ) i j‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(A - Utilde * Vhatᵀ) i‖ := norm_le_pi_norm _ j
          _ = ‖A i - Vhat *ᵥ Utilde i‖ := by rw [sub_mul_transpose_row]
    have hbest_tilde : Vhat.IsBestUniformApprox (A i) (Utilde i) := by
      simpa only [Utilde, phi_row] using Matrix.isBestUniformApprox_bestUniformApprox Vhat (A i)
    have hnorm_hat_le : ‖A i - Vhat *ᵥ Uhat i‖ ≤ ‖A - Uhat * Vhatᵀ‖ := by
      rw [← sub_mul_transpose_row]
      exact norm_row_le_matrixNorm (A - Uhat * Vhatᵀ) i
    have hbest_hat : Vhat.IsBestUniformApprox (A i) (Uhat i) := by
      rw [Matrix.isBestUniformApprox_iff]
      intro u
      have hu := Matrix.isBestUniformApprox_iff.mp hbest_tilde u
      linarith [hnorm_hat_le, hnorm_tilde, hnorm_eq]
    exact (hVhat.existsUnique_isBestUniformApprox (A i)).unique hbest_hat hbest_tilde
  have hS_sub : activeSet A Utilde Vhat ⊆ activeSet A Uhat Vhat := by
    intro p hp
    have hi : p.1 ∈ activeRows A Utilde Vhat := mem_activeRows_iff.mpr ⟨p.2, hp⟩
    have hUi : Uhat p.1 = Utilde p.1 := hrow_eq p.1 hi
    rw [mem_activeSet_iff]
    have hcomp : (A - Uhat * Vhatᵀ) p.1 p.2 = (A - Utilde * Vhatᵀ) p.1 p.2 := by
      rw [congr_fun (sub_mul_transpose_row A Uhat Vhat p.1) p.2,
        congr_fun (sub_mul_transpose_row A Utilde Vhat p.1) p.2, hUi]
    rw [hcomp, mem_activeSet_iff.mp hp, hnorm_eq]
  rw [hasTwoWayAlternance_def] at halt_tilde ⊢
  obtain ⟨𝒜, hAne, hAsub, hprop⟩ := halt_tilde
  refine ⟨𝒜, hAne, hAsub.trans hS_sub, fun p hp ↦ ?_⟩
  obtain ⟨⟨I, hI_mono, hpI, hI_mem, hI_alt⟩, ⟨J, hJ_mono, hpJ, hJ_mem, hJ_alt⟩⟩ := hprop p hp
  have hUI : Uhat.submatrix I id = Utilde.submatrix I id := by
    ext k c
    have hik : I k ∈ activeRows A Utilde Vhat := mem_activeRows_iff.mpr ⟨p.2, hAsub (hI_mem k)⟩
    exact congr_fun (hrow_eq (I k) hik) c
  have hp1_eq : Uhat p.1 = Utilde p.1 :=
    hrow_eq p.1 (mem_activeRows_iff.mpr ⟨p.2, hAsub hp⟩)
  refine ⟨⟨I, hI_mono, hpI, hI_mem, ?_⟩, ⟨J, hJ_mono, hpJ, hJ_mem, ?_⟩⟩
  · have hfun :
        (fun k : Fin (r + 1) ↦ (A - Uhat * Vhatᵀ) (I k) p.2 * (Uhat.submatrix I id).omitRowDet k) =
          fun k : Fin (r + 1) ↦
            (A - Utilde * Vhatᵀ) (I k) p.2 * (Utilde.submatrix I id).omitRowDet k := by
      funext k
      have hik : I k ∈ activeRows A Utilde Vhat := mem_activeRows_iff.mpr ⟨p.2, hAsub (hI_mem k)⟩
      have hUik : Uhat (I k) = Utilde (I k) := hrow_eq (I k) hik
      have hres : (A - Uhat * Vhatᵀ) (I k) p.2 = (A - Utilde * Vhatᵀ) (I k) p.2 := by
        rw [congr_fun (sub_mul_transpose_row A Uhat Vhat (I k)) p.2,
          congr_fun (sub_mul_transpose_row A Utilde Vhat (I k)) p.2, hUik]
      rw [hres, hUI]
    rw [hfun]
    exact hI_alt
  · have hfun :
        (fun k : Fin (r + 1) ↦ (A - Uhat * Vhatᵀ) p.1 (J k) * (Vhat.submatrix J id).omitRowDet k) =
          fun k : Fin (r + 1) ↦
            (A - Utilde * Vhatᵀ) p.1 (J k) * (Vhat.submatrix J id).omitRowDet k := by
      funext k
      have hres : (A - Uhat * Vhatᵀ) p.1 (J k) = (A - Utilde * Vhatᵀ) p.1 (J k) := by
        rw [congr_fun (sub_mul_transpose_row A Uhat Vhat p.1) (J k),
          congr_fun (sub_mul_transpose_row A Utilde Vhat p.1) (J k), hp1_eq]
      rw [hres]
    rw [hfun]
    exact hJ_alt

/-- **Theorem (`theorem:2d_alternance`, `alternance.tex:167-170`, repaired with
`IsAMCorrect A Ξ`)**: Let `A ∈ ℝ^{m × n}` with `r < A.rank` and let alternating minimization
starting from `V0` be correct (`IsAMCorrect A V0`). If a limit point `Ξ` of the normalized sequence
`Ξ_t = ‖V^{(t)}‖⁻¹ • V^{(t)}` satisfies `IsAMCorrect A Ξ`, then `(A, φ(A, Ξ), Ξ)` possesses a
`2`-way alternance of rank `r`.

See `ErrataWitnesses.counterexample_unrepaired_2d_alternance` for an explicit `6 × 6`, `r = 2`
counterexample showing that the hypothesis `IsAMCorrect A Ξ` cannot be weakened to `Ξ.IsChebyshev`
alone. -/
theorem two_way_alternance_of_limit_point {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : r < A.rank) {V0 Ξ : Matrix (Fin n) (Fin r) ℝ}
    (hcorr : IsAMCorrect A V0) (hcorrΞ : IsAMCorrect A Ξ)
    {l : ℕ → ℕ} (hl : StrictMono l)
    (hlim : Filter.Tendsto (fun t ↦ (‖amV A V0 (l t)‖)⁻¹ • amV A V0 (l t))
      Filter.atTop (nhds Ξ)) :
    HasTwoWayAlternance A (phi A Ξ) Ξ := by
  have h1 := existence_alternance1 hcorr hcorrΞ hl hlim
  exact existence_alternance2 hr hcorrΞ h1.1.symm

/-! ### Non-degenerate joint-satisfiability witness (`3 × 3` identity matrix, `r = 1`) -/

private def witnessI3 : Matrix (Fin 3) (Fin 3) ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ)

private def witnessV1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)

private noncomputable def witnessU1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

private lemma witnessI3_rank : (1 : ℕ) < witnessI3.rank := by
  have hrank : witnessI3.rank = 3 := by
    simp [witnessI3, Matrix.rank_one]
  omega

private lemma witnessV1_isChebyshev : witnessV1.IsChebyshev := by
  rw [Matrix.isChebyshev_iff]
  refine ⟨⟨Fin.castLEEmb (by decide)⟩, fun s ↦ ?_⟩
  have hdet : (witnessV1.submatrix s id).det = 1 := by
    rw [Matrix.det_unique]
    simp [witnessV1]
  rw [hdet]
  norm_num

private lemma witnessU1_isChebyshev : witnessU1.IsChebyshev := by
  rw [Matrix.isChebyshev_iff]
  refine ⟨⟨Fin.castLEEmb (by decide)⟩, fun s ↦ ?_⟩
  have hdet : (witnessU1.submatrix s id).det = 1 / 2 := by
    rw [Matrix.det_unique]
    simp [witnessU1]
  rw [hdet]
  norm_num

private lemma phi_witnessI3_witnessV1 : phi witnessI3 witnessV1 = witnessU1 := by
  ext i c
  rw [phi_row]
  have hc0 : c = 0 := Subsingleton.elim c 0
  subst hc0
  have hbest : witnessV1.IsBestUniformApprox (witnessI3 i) (witnessU1 i) := by
    rw [Matrix.isBestUniformApprox_iff]
    intro u
    have hnorm_half : ‖witnessI3 i - witnessV1 *ᵥ witnessU1 i‖ = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        intro j
        rw [Real.norm_eq_abs]
        by_cases hij : i = j
        · subst hij
          simp [witnessI3, witnessV1, witnessU1, Matrix.mulVec, dotProduct]
          norm_num
        · simp [witnessI3, witnessV1, witnessU1, Matrix.mulVec, dotProduct, hij]
      · calc (1 / 2 : ℝ) = |(witnessI3 i - witnessV1 *ᵥ witnessU1 i) i| := by
              simp [witnessI3, witnessV1, witnessU1, Matrix.mulVec, dotProduct]
              norm_num
          _ = ‖(witnessI3 i - witnessV1 *ᵥ witnessU1 i) i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖witnessI3 i - witnessV1 *ᵥ witnessU1 i‖ := norm_le_pi_norm _ i
    rw [hnorm_half]
    let j : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hij : j ≠ i := by
      fin_cases i <;> decide
    have h1 : |1 - u 0| ≤ ‖witnessI3 i - witnessV1 *ᵥ u‖ := by
      have hle := norm_le_pi_norm (witnessI3 i - witnessV1 *ᵥ u) i
      simpa [Real.norm_eq_abs, witnessI3, witnessV1, Matrix.mulVec, dotProduct] using hle
    have h2 : |-(u 0)| ≤ ‖witnessI3 i - witnessV1 *ᵥ u‖ := by
      have hle := norm_le_pi_norm (witnessI3 i - witnessV1 *ᵥ u) j
      have hij' : i ≠ j := hij.symm
      simpa [Real.norm_eq_abs, witnessI3, witnessV1, Matrix.mulVec, dotProduct, hij'] using hle
    have htri : (1 : ℝ) ≤ |1 - u 0| + |-(u 0)| := by
      have h := abs_add_le (1 - u 0) (u 0)
      rw [sub_add_cancel, abs_one] at h
      simpa [abs_neg] using h
    linarith
  have heq : witnessV1.bestUniformApprox (witnessI3 i) = witnessU1 i :=
    witnessV1_isChebyshev.bestUniformApprox_eq hbest
  exact congr_fun heq 0

private lemma psi_witnessI3_witnessU1 : psi witnessI3 witnessU1 = witnessV1 := by
  have hU_eq : witnessU1 = (1 / 2 : ℝ) • witnessV1 := by
    ext i c
    simp [witnessU1, witnessV1]
  have hT : witnessI3ᵀ = witnessI3 := by
    simp [witnessI3]
  rw [psi_def, hT, hU_eq, phi_smul witnessI3 witnessV1_isChebyshev (by norm_num),
    phi_witnessI3_witnessV1]
  ext i c
  simp only [Matrix.smul_apply, smul_eq_mul, witnessU1, witnessV1, Matrix.of_apply]
  norm_num

private lemma amV_witnessI3_witnessV1 (t : ℕ) :
    amV witnessI3 witnessV1 t = witnessV1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hU : amU witnessI3 witnessV1 t = witnessU1 := by
      rw [amU_eq, ih, phi_witnessI3_witnessV1]
    rw [amV_succ, hU, psi_witnessI3_witnessU1]

private lemma isAMCorrect_witnessI3_witnessV1 : IsAMCorrect witnessI3 witnessV1 := by
  rw [isAMCorrect_def]
  intro t
  have hV : amV witnessI3 witnessV1 t = witnessV1 := amV_witnessI3_witnessV1 t
  have hU : amU witnessI3 witnessV1 t = witnessU1 := by
    rw [amU_eq, hV, phi_witnessI3_witnessV1]
  rw [hV, hU]
  exact ⟨witnessV1_isChebyshev, witnessU1_isChebyshev⟩

private lemma witnessI3_rank1_opt (U V : Matrix (Fin 3) (Fin 1) ℝ) :
    ‖witnessI3 - witnessU1 * witnessV1ᵀ‖ ≤ ‖witnessI3 - U * Vᵀ‖ := by
  have hnorm_half : ‖witnessI3 - witnessU1 * witnessV1ᵀ‖ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      intro i j
      rw [Real.norm_eq_abs]
      fin_cases i <;> fin_cases j <;>
        simp [witnessI3, witnessU1, witnessV1, Matrix.mul_apply] <;> norm_num
    · calc (1 / 2 : ℝ) = |(witnessI3 - witnessU1 * witnessV1ᵀ) 0 0| := by
            simp [witnessI3, witnessU1, witnessV1, Matrix.mul_apply]; norm_num
        _ = ‖(witnessI3 - witnessU1 * witnessV1ᵀ) 0 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖witnessI3 - witnessU1 * witnessV1ᵀ‖ := Matrix.norm_apply_le_norm _
  rw [hnorm_half]
  set E : ℝ := ‖witnessI3 - U * Vᵀ‖
  have hbd : ∀ i j : Fin 3, |(witnessI3 - U * Vᵀ) i j| ≤ E := fun i j ↦ by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (witnessI3 - U * Vᵀ) (i := i) (j := j)
  by_contra hlt
  push Not at hlt
  have hdiag : ∀ i : Fin 3, 1 / 2 < U i 0 * V i 0 := by
    intro i
    have hi := hbd i i
    simp only [witnessI3, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_one] at hi
    have h1 := (abs_le.mp hi).2
    linarith
  have hoff : ∀ i j : Fin 3, i ≠ j → |U i 0 * V j 0| < 1 / 2 := by
    intro i j hij
    have hij_bd := hbd i j
    simp only [witnessI3, Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, abs_neg,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one] at hij_bd
    linarith
  have hprod01 : (1 / 2 : ℝ) * (1 / 2) < (U 0 0 * V 0 0) * (U 1 0 * V 1 0) :=
    mul_lt_mul'' (hdiag 0) (hdiag 1) (by norm_num) (by norm_num)
  have hprod_off : |U 0 0 * V 1 0| * |U 1 0 * V 0 0| < (1 / 2 : ℝ) * (1 / 2) :=
    mul_lt_mul'' (hoff 0 1 (by decide)) (hoff 1 0 (by decide)) (abs_nonneg _) (abs_nonneg _)
  have heq_abs : |(U 0 0 * V 0 0) * (U 1 0 * V 1 0)| = |U 0 0 * V 1 0| * |U 1 0 * V 0 0| := by
    rw [← abs_mul]
    congr 1
    ring
  have hpos : 0 < (U 0 0 * V 0 0) * (U 1 0 * V 1 0) := by linarith
  rw [abs_of_pos hpos] at heq_abs
  linarith

/-- Non-degenerate joint-satisfiability witness (`3 × 3` identity matrix, rank `r = 1 < 3`)
confirming that the hypotheses of both `necessary_cond` (`theorem:necessary_cond`) and
`two_way_alternance_of_limit_point` (`theorem:2d_alternance`) are jointly satisfiable on a
genuine higher-rank matrix. -/
theorem witness_necessary_cond_and_2d_alternance :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Uhat Vhat : Matrix (Fin 3) (Fin 1) ℝ),
      1 < A.rank ∧
      (∀ (U V : Matrix (Fin 3) (Fin 1) ℝ), ‖A - Uhat * Vhatᵀ‖ ≤ ‖A - U * Vᵀ‖) ∧
      IsAMCorrect A Vhat ∧
      Filter.Tendsto (fun t ↦ (‖amV A Vhat t‖)⁻¹ • amV A Vhat t) Filter.atTop (nhds Vhat) ∧
      HasTwoWayAlternance A Uhat Vhat ∧
      HasTwoWayAlternance A (phi A Vhat) Vhat := by
  have hnorm_V1 : ‖witnessV1‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.norm_le_iff zero_le_one]
      intro i j
      simp [witnessV1]
    · calc (1 : ℝ) = ‖witnessV1 0 0‖ := by simp [witnessV1]
        _ ≤ ‖witnessV1‖ := Matrix.norm_apply_le_norm _
  have hnorm_const : ∀ t : ℕ,
      (‖amV witnessI3 witnessV1 t‖)⁻¹ • amV witnessI3 witnessV1 t = witnessV1 := by
    intro t
    rw [amV_witnessI3_witnessV1 t, hnorm_V1, inv_one, one_smul]
  have hlim : Filter.Tendsto
      (fun t ↦ (‖amV witnessI3 witnessV1 t‖)⁻¹ • amV witnessI3 witnessV1 t)
      Filter.atTop (nhds witnessV1) := by
    simp_rw [hnorm_const]
    exact tendsto_const_nhds
  refine ⟨witnessI3, witnessU1, witnessV1, witnessI3_rank, witnessI3_rank1_opt,
    isAMCorrect_witnessI3_witnessV1, hlim,
    necessary_cond witnessI3_rank witnessI3_rank1_opt isAMCorrect_witnessI3_witnessV1,
    two_way_alternance_of_limit_point witnessI3_rank isAMCorrect_witnessI3_witnessV1
      isAMCorrect_witnessI3_witnessV1 strictMono_id hlim⟩

end Papers.arxiv_2410_05247
