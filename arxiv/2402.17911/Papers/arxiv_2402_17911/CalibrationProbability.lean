module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17911.LocallyScrambledShadows

/-!
# Direct Calibration Probability Space and Hoeffding Concentration

Formalizes the $I/Z$ calibration reduction, snapshot expectations, product calibration probability
space (`calibEventProb`), empirical Pauli weights (`empiricalPauliWeight`), calibrated shadow
state (`calibratedShadowState`), Pauli-basis error expansion
(`trace_calibratedShadowState_sub_mul`), and two-sided Hoeffding concentration bound
(`calibEventProb_abs_diff_ge_le`, `main.tex:521-523`) under standard Lean axioms for
`arXiv:2402.17911v2`.

## Main declarations

- `pauliToIZ`, `pauliToIZ_def`, `pauliToIZ_apply`, `pauliToIZ_id`, `pauliSupport_pauliToIZ`,
  `pauliWeightCount_pauliToIZ`, `pauliToIZ_mem_IZ`, `pauliToIZ_eq_of_support_eq`,
  `pauliWeight_pauliToIZ`: $I/Z$ projection of Pauli strings and support/weight invariance.
- `snapshot_pauli_trace_im_and_norm_le_one`, `snapshot_pauliToIZ_re_mem_Icc`,
  `norm_trace_isDensityMatrix_mul_pauli_le_one`, `re_pauliWeight_id_eq_one`: snapshot bounds,
  density-matrix Pauli trace bound, and identity Pauli-weight normalization.
- `calibEventProb`, `calibEventProb_def`, `calibEventProb_nonneg`, `calibEventProb_mono`,
  `calibEventProb_univ`, `calibEventProb_compl`, `calibEventProb_biUnion_le`: finite-product
  calibration probability space over `R` i.i.d. $|0\rangle\langle 0|^{\otimes N}$ shots.
- `empiricalPauliWeight`, `empiricalPauliWeight_def`, `empiricalPauliWeight_id`,
  `empiricalPauliWeight_eq_of_support_eq`, `calibratedShadowState`, `calibratedShadowState_def`,
  `trace_calibratedShadowState_sub_mul`: empirical calibration estimator, mitigated state, and
  exact Pauli-basis error expansion.
- `calibEventProb_abs_diff_ge_le`: two-sided Hoeffding concentration bound for empirical Pauli
  weights.

## Source correspondence

- Section 3.2 (`\label{sec:noise}`, `main.tex:248`) and Appendix B.1 (`main.tex:520`):
  `pauliToIZ`, `pauliWeight_pauliToIZ`, `empiricalPauliWeight`,
  `snapshot_pauliToIZ_re_mem_Icc`.
- Appendix B.1 (`main.tex:521-523`, Eq. `\label{eq:b5}`): `calibEventProb`,
  `calibEventProb_abs_diff_ge_le`.
- Appendix B.1 (`main.tex:527`): `calibratedShadowState`, `trace_calibratedShadowState_sub_mul`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator NNReal

private abbrev QMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

private lemma trace_mul_conj {m : Type*} [Fintype m] (A U B V : Matrix m m ℂ) :
    (A * (U * B * V)).trace = ((V * A * U) * B).trace := by
  rw [← Matrix.mul_assoc A (U * B) V, Matrix.trace_mul_comm (A * (U * B)) V]
  simp only [Matrix.mul_assoc]

/-! ### 1. $I/Z$ Calibration Reduction, Snapshot Bounds, and Density Pauli Bound -/

/-- Projection of an $N$-qubit Pauli string onto $\{I, Z\}^N$ by replacing every non-identity
site operator with $Z$. -/
def pauliToIZ {N : ℕ} (P : PauliString N) : PauliString N :=
  fun j ↦ if P j = .I then .I else .Z

lemma pauliToIZ_def {N : ℕ} (P : PauliString N) :
    pauliToIZ P = fun j ↦ if P j = .I then .I else .Z := by rfl

@[simp, grind =]
lemma pauliToIZ_apply {N : ℕ} (P : PauliString N) (j : Fin N) :
    pauliToIZ P j = if P j = .I then .I else .Z := by rfl

@[simp]
lemma pauliToIZ_id (N : ℕ) : pauliToIZ (fun _ : Fin N ↦ .I) = fun _ ↦ .I := by
  ext j; simp

/-- `pauliToIZ P` has the exact same qubit support as `P`. -/
theorem pauliSupport_pauliToIZ {N : ℕ} (P : PauliString N) :
    pauliSupport (pauliToIZ P) = pauliSupport P := by
  ext j; simp only [mem_pauliSupport, pauliToIZ_apply]
  cases P j <;> simp

/-- `pauliToIZ P` has the same Pauli weight count as `P`. -/
theorem pauliWeightCount_pauliToIZ {N : ℕ} (P : PauliString N) :
    pauliWeightCount (pauliToIZ P) = pauliWeightCount P := by
  simp only [pauliWeightCount_def, pauliSupport_pauliToIZ]

/-- Every site of `pauliToIZ P` is either `I` or `Z`. -/
theorem pauliToIZ_mem_IZ {N : ℕ} (P : PauliString N) (j : Fin N) :
    pauliToIZ P j = .I ∨ pauliToIZ P j = .Z := by
  by_cases h : P j = .I <;> simp [h]

/-- `pauliToIZ` depends only on `pauliSupport`. -/
theorem pauliToIZ_eq_of_support_eq {N : ℕ} {P Q : PauliString N}
    (hsupp : pauliSupport P = pauliSupport Q) : pauliToIZ P = pauliToIZ Q := by
  funext j
  have hj : P j = .I ↔ Q j = .I :=
    not_iff_not.mp (by simpa [mem_pauliSupport] using Finset.ext_iff.mp hsupp j)
  simp only [pauliToIZ_apply, hj]

/-- Under local Clifford scrambling, `pauliToIZ P` and `P` have identical Pauli weights. -/
theorem pauliWeight_pauliToIZ {N : ℕ} {ι : Type*} (E : ClassicalShadowEnsemble N ι)
    (hscr : E.IsLocallyCliffordScrambled) (P : PauliString N) :
    E.pauliWeight (pauliToIZ P) = E.pauliWeight P :=
  E.pauliWeight_eq_of_support_eq hscr (pauliSupport_pauliToIZ P)

/-- Under unitary postprocessing, every classical snapshot Pauli expectation
$\mathrm{Tr}(\hat{\sigma}_{u,b} P)$ is real and bounded by $1$ in magnitude. -/
theorem snapshot_pauli_trace_im_and_norm_le_one {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    {u : ι} (hu : u ∈ E.circuits) (b : Fin N → Fin 2) (P : PauliString N) :
    ((E.snapshot u b * pauliStringOp P).trace).im = 0 ∧
      ‖(E.snapshot u b * pauliStringOp P).trace‖ ≤ 1 := by
  obtain ⟨U, hU, hUpost⟩ := hpost u hu
  have htr : (E.snapshot u b * pauliStringOp P).trace =
      ((Uᴴ * basisProj b * U) * pauliStringOp P).trace := by
    rw [E.snapshot_def, ← E.post_adj_spec u hu, hUpost, trace_mul_conj]
  rw [htr]
  exact norm_trace_unitary_snapshot_pauli_le_one hU b P

/-- Real-valuedness and $[-1, 1]$ bound for the $I/Z$ calibration snapshot expectation. -/
theorem snapshot_pauliToIZ_re_mem_Icc {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    {u : ι} (hu : u ∈ E.circuits) (b : Fin N → Fin 2) (P : PauliString N) :
    ((E.snapshot u b * pauliStringOp (pauliToIZ P)).trace).im = 0 ∧
      ((E.snapshot u b * pauliStringOp (pauliToIZ P)).trace).re ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨him, hle⟩ := snapshot_pauli_trace_im_and_norm_le_one E hpost hu b (pauliToIZ P)
  refine ⟨him, ?_⟩
  set z := (E.snapshot u b * pauliStringOp (pauliToIZ P)).trace
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  have hre : ‖(z.re : ℂ)‖ ≤ 1 := by rwa [← hz]
  have habs : |z.re| ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hre
  exact abs_le.mp habs

/-- For every density matrix $\rho$ and Pauli string $P$, $|\mathrm{Tr}(\rho P)| \le 1$. -/
theorem norm_trace_isDensityMatrix_mul_pauli_le_one {N : ℕ}
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : Matrix.IsDensityMatrix ρ)
    (P : PauliString N) :
    ‖(ρ * pauliStringOp P).trace‖ ≤ 1 := by
  let U : QMat N := hρ.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ :=
    (hρ.isHermitian.eigenvectorUnitary).2
  have hUH : Uᴴ ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  let M : QMat N := Uᴴ * pauliStringOp P * U
  have hM : M ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hUH (pauliStringOp_mem_unitaryGroup P)) hU
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ.isHermitian.spectral_theorem
  have htr : (ρ * pauliStringOp P).trace =
      ∑ x : Fin N → Fin 2, (hρ.isHermitian.eigenvalues x : ℂ) * M x x := by
    have h1 := congrArg (fun X ↦ (X * pauliStringOp P).trace) hspec
    have h2 : (U * Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ *
        pauliStringOp P).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * M).trace := by
      simp only [M, Matrix.mul_assoc]; rw [Matrix.trace_mul_comm U]; simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.trace]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]; rfl
  have hsum_eig : ∑ x : Fin N → Fin 2, hρ.isHermitian.eigenvalues x = 1 := by
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have h1 : ρ.trace = (Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues)).trace := by
      have h0 := congrArg Matrix.trace hspec
      rw [h0, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have h2 : (∑ x : Fin N → Fin 2, (hρ.isHermitian.eigenvalues x : ℂ)) = 1 := by
      have h1' := h1.symm
      rw [hρ.trace, Matrix.trace_diagonal] at h1'
      simpa [RCLike.ofReal_eq_complex_ofReal] using h1'
    exact_mod_cast h2
  rw [htr]
  calc ‖∑ x : Fin N → Fin 2, (hρ.isHermitian.eigenvalues x : ℂ) * M x x‖
      ≤ ∑ x : Fin N → Fin 2, ‖(hρ.isHermitian.eigenvalues x : ℂ) * M x x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x : Fin N → Fin 2, hρ.isHermitian.eigenvalues x * 1 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have heig := hρ.posSemidef.eigenvalues_nonneg x
        have hm := entry_norm_bound_of_unitary hM x x
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg heig]
        exact mul_le_mul_of_nonneg_left hm heig
    _ = 1 := by simp [hsum_eig]

/-- Under local Clifford scrambling, unitary postprocessing, and real normalized calibration
outcomes on $|0\rangle\langle 0|^{\otimes N}$, `(E.pauliWeight (fun _ ↦ .I)).re = 1`. -/
theorem re_pauliWeight_id_eq_one {N : ℕ} {ι : Type*} (E : ClassicalShadowEnsemble N ι)
    (hscr : E.IsLocallyCliffordScrambled)
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1) :
    (E.pauliWeight (fun _ ↦ .I)).re = 1 := by
  have hub := E.calibration_estimator_unbiased hscr.isPauliScrambled
    (P := fun _ ↦ .I) (fun _ ↦ Or.inl rfl)
  rw [← hub.2, hub.1, div_one, E.shadowChannel_def, pauliStringOp_id, Matrix.mul_one,
    Matrix.trace_sum, Complex.re_sum]
  have hsnap (u : ι) (hu : u ∈ E.circuits) (b : Fin N → Fin 2) :
      (E.snapshot u b).trace = 1 := by
    obtain ⟨U, hU, hUpost⟩ := hpost u hu
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    rw [E.snapshot_def, ← Matrix.mul_one (E.postChannelAdj u (basisProj b)),
      ← E.post_adj_spec u hu, hUpost 1, Matrix.mul_one, hUU, Matrix.mul_one, trace_basisProj]
  have hterm (u : ι) (hu : u ∈ E.circuits) :
      (((E.weight u : ℂ) • ∑ b : Fin N → Fin 2,
          E.outcomeProb u b (basisProj (fun _ ↦ 0)) • E.snapshot u b).trace).re =
        E.weight u := by
    simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Complex.re_sum,
      Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl fun b _ ↦ by rw [hsnap u hu b, mul_one]]
    rw [← Complex.re_sum]
    have hsumc : (∑ b : Fin N → Fin 2, E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1 := by
      simpa [Complex.re_sum] using hprob_sum u hu
    rw [hsumc, mul_one]
  rw [Finset.sum_congr rfl hterm, E.weight_sum]

/-! ### 2. Calibration Probability Space, Empirical Weights, and Calibrated State -/

/-- Exact product probability of an event `S` over `R` i.i.d. calibration shots prepared in
$|0\rangle\langle 0|^{\otimes N}$. -/
noncomputable def calibEventProb {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι) (R : ℕ)
    (S : Set (Fin R → ι × (Fin N → Fin 2))) : ℝ :=
  ∑ shots ∈ Fintype.piFinset
      (fun _ : Fin R ↦ E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2))),
    @ite ℝ (shots ∈ S) (Classical.propDecidable _)
      (∏ r : Fin R, E.weight (shots r).1 *
        (E.outcomeProb (shots r).1 (shots r).2 (basisProj (fun _ ↦ 0))).re)
      0

lemma calibEventProb_def {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι) (R : ℕ)
    (S : Set (Fin R → ι × (Fin N → Fin 2))) :
    calibEventProb E R S =
      ∑ shots ∈ Fintype.piFinset
          (fun _ : Fin R ↦ E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2))),
        @ite ℝ (shots ∈ S) (Classical.propDecidable _)
          (∏ r : Fin R, E.weight (shots r).1 *
            (E.outcomeProb (shots r).1 (shots r).2 (basisProj (fun _ ↦ 0))).re)
          0 := by rfl

private lemma calibShot_weight_nonneg {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    {R : ℕ} {shots : Fin R → ι × (Fin N → Fin 2)}
    (hshots : shots ∈ Fintype.piFinset
      (fun _ : Fin R ↦ E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2)))) :
    0 ≤ ∏ r : Fin R, E.weight (shots r).1 *
      (E.outcomeProb (shots r).1 (shots r).2 (basisProj (fun _ ↦ 0))).re := by
  refine Finset.prod_nonneg fun r _ ↦ ?_
  have hr : (shots r).1 ∈ E.circuits :=
    (Finset.mem_product.mp (Fintype.mem_piFinset.mp hshots r)).1
  exact mul_nonneg (E.weight_nonneg _ hr) (hprob_nonneg _ hr _)

/-- Non-negativity of `calibEventProb`. -/
theorem calibEventProb_nonneg {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    (R : ℕ) (S : Set (Fin R → ι × (Fin N → Fin 2))) :
    0 ≤ calibEventProb E R S := by
  classical
  rw [calibEventProb_def]
  refine Finset.sum_nonneg fun shots hshots ↦ ?_
  split_ifs
  · exact calibShot_weight_nonneg E hprob_nonneg hshots
  · exact le_rfl

/-- Monotonicity of `calibEventProb`. -/
theorem calibEventProb_mono {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    (R : ℕ) {S T : Set (Fin R → ι × (Fin N → Fin 2))} (hST : S ⊆ T) :
    calibEventProb E R S ≤ calibEventProb E R T := by
  classical
  rw [calibEventProb_def, calibEventProb_def]
  refine Finset.sum_le_sum fun shots hshots ↦ ?_
  split_ifs with hS hT
  · exact le_rfl
  · exact absurd (hST hS) hT
  · exact calibShot_weight_nonneg E hprob_nonneg hshots
  · exact le_rfl

/-- Total probability `calibEventProb E R Set.univ = 1`. -/
theorem calibEventProb_univ {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1)
    (R : ℕ) :
    calibEventProb E R Set.univ = 1 := by
  classical
  rw [calibEventProb_def]
  simp only [Set.mem_univ, ↓reduceIte]
  let A : Finset (ι × (Fin N → Fin 2)) := E.circuits ×ˢ Finset.univ
  have hA : ∑ x ∈ A, E.weight x.1 * (E.outcomeProb x.1 x.2 (basisProj (fun _ ↦ 0))).re = 1 := by
    dsimp [A]
    rw [Finset.sum_product]
    have hinner : ∀ u ∈ E.circuits,
        ∑ b : Fin N → Fin 2, E.weight u * (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re =
          E.weight u := fun u hu ↦ by
      rw [← Finset.mul_sum, hprob_sum u hu, mul_one]
    rw [Finset.sum_congr rfl hinner, E.weight_sum]
  change ∑ shots ∈ Fintype.piFinset (fun _ : Fin R ↦ A), ∏ r : Fin R, _ = 1
  rw [← Finset.prod_univ_sum (t := fun _ : Fin R ↦ A)
    (f := fun _ x ↦ E.weight x.1 * (E.outcomeProb x.1 x.2 (basisProj (fun _ ↦ 0))).re)]
  exact Finset.prod_eq_one fun _ _ ↦ hA

/-- Complement rule `calibEventProb E R Sᶜ = 1 - calibEventProb E R S`. -/
theorem calibEventProb_compl {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1)
    (R : ℕ) (S : Set (Fin R → ι × (Fin N → Fin 2))) :
    calibEventProb E R Sᶜ = 1 - calibEventProb E R S := by
  classical
  have hadd : calibEventProb E R S + calibEventProb E R Sᶜ = 1 := by
    rw [← calibEventProb_univ E hprob_sum R, calibEventProb_def, calibEventProb_def,
      calibEventProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun shots _ ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  linarith

/-- Finite union bound for `calibEventProb`. -/
theorem calibEventProb_biUnion_le {N : ℕ} {ι α : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    (R : ℕ) (s : Finset α) (S : α → Set (Fin R → ι × (Fin N → Fin 2))) :
    calibEventProb E R (⋃ a ∈ s, S a) ≤ ∑ a ∈ s, calibEventProb E R (S a) := by
  classical
  simp only [calibEventProb_def]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun shots hshots ↦ ?_
  have hterm_nonneg (a : α) :
      0 ≤ @ite ℝ (shots ∈ S a) (Classical.propDecidable _)
        (∏ r : Fin R, E.weight (shots r).1 *
          (E.outcomeProb (shots r).1 (shots r).2 (basisProj (fun _ ↦ 0))).re) 0 := by
    split_ifs
    · exact calibShot_weight_nonneg E hprob_nonneg hshots
    · exact le_rfl
  by_cases hmem : shots ∈ ⋃ a ∈ s, S a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨a₀, ha₀, hSa₀⟩ := hmem
    have heq : (∏ r : Fin R, E.weight (shots r).1 *
          (E.outcomeProb (shots r).1 (shots r).2 (basisProj (fun _ ↦ 0))).re) =
        @ite ℝ (shots ∈ S a₀) (Classical.propDecidable _)
          (∏ r : Fin R, E.weight (shots r).1 *
            (E.outcomeProb (shots r).1 (shots r).2 (basisProj (fun _ ↦ 0))).re) 0 := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hSa₀ h]
    calc (∏ r : Fin R, E.weight (shots r).1 *
          (E.outcomeProb (shots r).1 (shots r).2 (basisProj (fun _ ↦ 0))).re)
        = @ite ℝ (shots ∈ S a₀) (Classical.propDecidable _)
            (∏ r : Fin R, E.weight (shots r).1 *
              (E.outcomeProb (shots r).1 (shots r).2 (basisProj (fun _ ↦ 0))).re) 0 := heq
      _ ≤ ∑ a ∈ s, @ite ℝ (shots ∈ S a) (Classical.propDecidable _)
            (∏ r : Fin R, E.weight (shots r).1 *
              (E.outcomeProb (shots r).1 (shots r).2 (basisProj (fun _ ↦ 0))).re) 0 :=
          Finset.single_le_sum (fun a _ ↦ hterm_nonneg a) ha₀
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    exact Finset.sum_nonneg fun a _ ↦ hterm_nonneg a

/-- Empirical direct-calibration estimate of $\omega_\lambda(P)$ from `R` shots prepared in
$|0\rangle\langle 0|^{\otimes N}$. -/
noncomputable def empiricalPauliWeight {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι) {R : ℕ}
    (shots : Fin R → ι × (Fin N → Fin 2)) (P : PauliString N) : ℝ :=
  if P = fun _ ↦ .I then 1
  else (R : ℝ)⁻¹ * ∑ r : Fin R,
    ((E.snapshot (shots r).1 (shots r).2 * pauliStringOp (pauliToIZ P)).trace).re

lemma empiricalPauliWeight_def {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι) {R : ℕ}
    (shots : Fin R → ι × (Fin N → Fin 2)) (P : PauliString N) :
    empiricalPauliWeight E shots P =
      if P = fun _ ↦ .I then 1
      else (R : ℝ)⁻¹ * ∑ r : Fin R,
        ((E.snapshot (shots r).1 (shots r).2 * pauliStringOp (pauliToIZ P)).trace).re := by rfl

@[simp]
lemma empiricalPauliWeight_id {N : ℕ} {ι : Type*} (E : ClassicalShadowEnsemble N ι) {R : ℕ}
    (shots : Fin R → ι × (Fin N → Fin 2)) :
    empiricalPauliWeight E shots (fun _ ↦ .I) = 1 := by
  simp [empiricalPauliWeight_def]

/-- `empiricalPauliWeight` depends only on `pauliSupport P`. -/
theorem empiricalPauliWeight_eq_of_support_eq {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι) {R : ℕ}
    (shots : Fin R → ι × (Fin N → Fin 2)) {P Q : PauliString N}
    (hsupp : pauliSupport P = pauliSupport Q) :
    empiricalPauliWeight E shots P = empiricalPauliWeight E shots Q := by
  have hid : (P = fun _ ↦ .I) ↔ (Q = fun _ ↦ .I) := by
    have hpq : ∀ j : Fin N, P j = .I ↔ Q j = .I := fun j ↦
      not_iff_not.mp (by simpa [mem_pauliSupport] using Finset.ext_iff.mp hsupp j)
    constructor <;> intro h <;> funext j <;> [exact (hpq j).mp (congr_fun h j);
      exact (hpq j).mpr (congr_fun h j)]
  simp only [empiricalPauliWeight_def, hid, pauliToIZ_eq_of_support_eq hsupp]

/-- Error-mitigated reconstructed state
$\widetilde{\rho} = \widetilde{\mathcal{M}}^{-1}[\mathcal{M}[\rho]]$ obtained using calibrated
Pauli weights `ωHat`. -/
noncomputable def calibratedShadowState {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι) (ωHat : PauliString N → ℂ)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
    ((ωHat P)⁻¹ * (E.shadowChannel ρ * pauliStringOp P).trace) • pauliStringOp P

lemma calibratedShadowState_def {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι) (ωHat : PauliString N → ℂ)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    calibratedShadowState E ωHat ρ =
      ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
        ((ωHat P)⁻¹ * (E.shadowChannel ρ * pauliStringOp P).trace) • pauliStringOp P := by rfl

/-- Exact Pauli-basis error expansion of $\mathrm{Tr}((\widetilde{\rho} - \rho) O)$ under a
Pauli-scrambled ensemble (`main.tex:527`). -/
theorem trace_calibratedShadowState_sub_mul {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι) (hscr : E.IsPauliScrambled) (ωHat : PauliString N → ℂ)
    (ρ O : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    ((calibratedShadowState E ωHat ρ - ρ) * O).trace =
      ((2 : ℂ) ^ N)⁻¹ * ∑ P : PauliString N,
        ((ωHat P)⁻¹ * E.pauliWeight P - 1) *
          (ρ * pauliStringOp P).trace * (pauliStringOp P * O).trace := by
  have hexp : calibratedShadowState E ωHat ρ - ρ =
      ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
        (((ωHat P)⁻¹ * E.pauliWeight P - 1) * (ρ * pauliStringOp P).trace) •
          pauliStringOp P := by
    rw [calibratedShadowState_def]
    conv_lhs => arg 2; rw [pauli_basis_expansion ρ]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [E.trace_shadowChannel_mul_pauli hscr ρ P, ← sub_smul]
    congr 1; ring
  rw [hexp, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]

/-! ### 3. Elementary Finite-Sum Hoeffding Concentration Bound -/

private noncomputable def calibShotProb {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι) (x : ι × (Fin N → Fin 2)) : ℝ :=
  E.weight x.1 * (E.outcomeProb x.1 x.2 (basisProj (fun _ ↦ 0))).re

private lemma calibShotProb_sum_one {N : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1) :
    ∑ x ∈ E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2)), calibShotProb E x = 1 := by
  rw [Finset.sum_product]
  have hu (u : ι) (hu : u ∈ E.circuits) :
      ∑ b : Fin N → Fin 2, calibShotProb E (u, b) = E.weight u := by
    simp only [calibShotProb]
    rw [← Finset.mul_sum, hprob_sum u hu, mul_one]
  rw [Finset.sum_congr rfl hu, E.weight_sum]

private lemma one_sub_add_mul_exp_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : ℝ) :
    0 < 1 - θ + θ * Real.exp h := by
  by_cases h1 : θ = 1
  · subst h1; simpa using Real.exp_pos h
  · have hlt : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne hθ1 h1)
    linarith [mul_nonneg hθ0 (Real.exp_pos h).le]

private lemma hoeffding_log_mgf_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {h : ℝ} (hh : 0 ≤ h) :
    -θ * h + Real.log (1 - θ + θ * Real.exp h) ≤ h ^ 2 / 8 := by
  let D : ℝ → ℝ := fun x ↦ 1 - θ + θ * Real.exp x
  let φ : ℝ → ℝ := fun x ↦ -θ * x + Real.log (D x)
  let φ' : ℝ → ℝ := fun x ↦ (1 - θ) - (1 - θ) * (D x)⁻¹
  have hDpos (x : ℝ) : 0 < D x := one_sub_add_mul_exp_pos hθ0 hθ1 x
  have hD_deriv (x : ℝ) : HasDerivAt D (θ * Real.exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul θ).const_add (1 - θ)
  have hφ_deriv (x : ℝ) : HasDerivAt φ (φ' x) x := by
    refine (((hasDerivAt_id x).const_mul (-θ)).add
      ((Real.hasDerivAt_log (hDpos x).ne').comp x (hD_deriv x))).congr_deriv ?_
    have hDne : 1 - θ + θ * Real.exp x ≠ 0 := (hDpos x).ne'
    dsimp [φ', D]
    field_simp [hDne]
    ring
  have hφ'_deriv (x : ℝ) : HasDerivAt φ' ((1 - θ) * (θ * Real.exp x) / D x ^ 2) x :=
    ((((hD_deriv x).inv (hDpos x).ne').const_mul (1 - θ)).const_sub (1 - θ)).congr_deriv
      (by ring)
  let ψ : ℝ → ℝ := fun x ↦ φ' x - x / 4
  let ψ' : ℝ → ℝ := fun x ↦ (1 - θ) * (θ * Real.exp x) / D x ^ 2 - 1 / 4
  have hψ_deriv (x : ℝ) : HasDerivAt ψ (ψ' x) x :=
    (hφ'_deriv x).sub ((hasDerivAt_id x).div_const 4)
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦ (hψ_deriv x).continuousAt
  have hψ'_nonpos (x : ℝ) : ψ' x ≤ 0 := by
    let u : ℝ := θ * Real.exp x / D x
    have hDne : 1 - θ + θ * Real.exp x ≠ 0 := (hDpos x).ne'
    have hu : ψ' x = u * (1 - u) - 1 / 4 := by
      dsimp [ψ', u, D]
      field_simp [hDne]
      ring
    rw [hu]
    nlinarith [sq_nonneg (2 * u - 1)]
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hψ_cont.continuousOn
      (fun x _ ↦ (hψ_deriv x).hasDerivWithinAt) (fun x _ ↦ hψ'_nonpos x)
  have hψ_le {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ 0 := by
    have h0 : ψ 0 = 0 := by dsimp [ψ, φ', D]; simp
    exact (hψ_anti (Set.mem_Ici.mpr le_rfl) hx hx).trans_eq h0
  let η : ℝ → ℝ := fun x ↦ φ x - x ^ 2 / 8
  have hη_deriv (x : ℝ) : HasDerivAt η (ψ x) x := by
    refine ((hφ_deriv x).sub ((hasDerivAt_pow 2 x).div_const 8)).congr_deriv ?_
    dsimp [ψ]
    simp
    ring
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun x ↦ (hη_deriv x).continuousAt
  have hη_anti : AntitoneOn η (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hη_cont.continuousOn
      (fun x _ ↦ (hη_deriv x).hasDerivWithinAt) (fun x hx ↦ hψ_le (interior_subset hx))
  have hη0 : η 0 = 0 := by dsimp [η, φ, D]; simp
  have hle := (hη_anti (Set.mem_Ici.mpr le_rfl) hh hh).trans_eq hη0
  dsimp [η, φ, D] at hle
  linarith

private lemma hoeffding_mgf_le_exp {α : Type*} (s : Finset α) (p X : α → ℝ) {a b t : ℝ}
    (hp_nonneg : ∀ x ∈ s, 0 ≤ p x) (hp_sum : ∑ x ∈ s, p x = 1)
    (hmean : ∑ x ∈ s, p x * X x = 0)
    (hbound : ∀ x ∈ s, a ≤ X x ∧ X x ≤ b) (hwidth : b - a = 2) (ht : 0 ≤ t) :
    ∑ x ∈ s, p x * Real.exp (t * X x) ≤ Real.exp (t ^ 2 / 2) := by
  have hb_eq : b = a + 2 := by linarith
  have ha0 : a ≤ 0 := by
    calc a = ∑ x ∈ s, p x * a := by rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ ∑ x ∈ s, p x * X x :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hbound x hx).1 (hp_nonneg x hx)
      _ = 0 := hmean
  have hb0 : 0 ≤ b := by
    calc (0 : ℝ) = ∑ x ∈ s, p x * X x := hmean.symm
      _ ≤ ∑ x ∈ s, p x * b :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hbound x hx).2 (hp_nonneg x hx)
      _ = b := by rw [← Finset.sum_mul, hp_sum, one_mul]
  let θ : ℝ := -a / 2
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hpt (x : α) (hx : x ∈ s) :
      p x * Real.exp (t * X x) ≤
        p x * ((b - X x) / 2 * Real.exp (t * a) + (X x - a) / 2 * Real.exp (t * b)) := by
    have hw0 : 0 ≤ (b - X x) / 2 := by linarith [(hbound x hx).2]
    have hw1 : 0 ≤ (X x - a) / 2 := by linarith [(hbound x hx).1]
    have hw_sum : (b - X x) / 2 + (X x - a) / 2 = 1 := by linarith
    have hconv := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) hw0 hw1 hw_sum
    have hlin : ((b - X x) / 2) • (t * a) + ((X x - a) / 2) • (t * b) = t * X x := by
      simp only [smul_eq_mul, hb_eq]; ring
    rw [hlin] at hconv
    exact mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hconv) (hp_nonneg x hx)
  have hsum_le : ∑ x ∈ s, p x * Real.exp (t * X x) ≤
      (b / 2) * Real.exp (t * a) + (-a / 2) * Real.exp (t * b) := by
    calc ∑ x ∈ s, p x * Real.exp (t * X x)
        ≤ ∑ x ∈ s, ((p x * b - p x * X x) * (Real.exp (t * a) / 2) +
            (p x * X x - p x * a) * (Real.exp (t * b) / 2)) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          exact (hpt x hx).trans_eq (by ring)
      _ = (∑ x ∈ s, (p x * b - p x * X x)) * (Real.exp (t * a) / 2) +
            (∑ x ∈ s, (p x * X x - p x * a)) * (Real.exp (t * b) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = (b / 2) * Real.exp (t * a) + (-a / 2) * Real.exp (t * b) := by
          simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, hmean,
            sub_zero, zero_sub]
          ring
  have hrewrite : (b / 2) * Real.exp (t * a) + (-a / 2) * Real.exp (t * b) =
      Real.exp (-θ * (2 * t) + Real.log (1 - θ + θ * Real.exp (2 * t))) := by
    have ha_eq : t * a = -θ * (2 * t) := by dsimp [θ]; ring
    have hb_eq' : t * b = -θ * (2 * t) + 2 * t := by dsimp [θ]; rw [hb_eq]; ring
    have hb2 : b / 2 = 1 - θ := by dsimp [θ]; linarith
    have ha2 : -a / 2 = θ := rfl
    rw [hb2, ha2, ha_eq, hb_eq', Real.exp_add, Real.exp_add]
    rw [Real.exp_log (one_sub_add_mul_exp_pos hθ0 hθ1 (2 * t))]
    ring
  calc ∑ x ∈ s, p x * Real.exp (t * X x)
      ≤ Real.exp (-θ * (2 * t) + Real.log (1 - θ + θ * Real.exp (2 * t))) :=
        hsum_le.trans_eq hrewrite
    _ ≤ Real.exp ((2 * t) ^ 2 / 8) :=
        Real.exp_le_exp.mpr (hoeffding_log_mgf_le hθ0 hθ1 (by linarith))
    _ = Real.exp (t ^ 2 / 2) := by congr 1; ring

private lemma calibEventProb_tail_le {N R : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1)
    (g : ι × (Fin N → Fin 2) → ℝ) {a b γ : ℝ} (hγ : 0 ≤ γ)
    (hg_mean : ∑ x ∈ E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2)),
      calibShotProb E x * g x = 0)
    (hg_bound : ∀ x ∈ E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2)), a ≤ g x ∧ g x ≤ b)
    (hbma : b - a = 2)
    {S : Set (Fin R → ι × (Fin N → Fin 2))}
    (hS : ∀ shots, shots ∈ S → (R : ℝ) * γ ≤ ∑ r : Fin R, g (shots r)) :
    calibEventProb E R S ≤ Real.exp (-(R : ℝ) * γ ^ 2 / 2) := by
  classical
  let A : Finset (ι × (Fin N → Fin 2)) := E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2))
  have hp_nonneg : ∀ x ∈ A, 0 ≤ calibShotProb E x := fun x hx ↦
    mul_nonneg (E.weight_nonneg _ (Finset.mem_product.mp hx).1)
      (hprob_nonneg _ (Finset.mem_product.mp hx).1 _)
  have hp_sum : ∑ x ∈ A, calibShotProb E x = 1 := calibShotProb_sum_one E hprob_sum
  have hmgf : ∑ x ∈ A, calibShotProb E x * Real.exp (γ * g x) ≤ Real.exp (γ ^ 2 / 2) :=
    hoeffding_mgf_le_exp A (calibShotProb E) g hp_nonneg hp_sum hg_mean hg_bound hbma hγ
  have hmgf_nonneg : 0 ≤ ∑ x ∈ A, calibShotProb E x * Real.exp (γ * g x) :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (hp_nonneg x hx) (Real.exp_pos _).le
  rw [calibEventProb_def]
  have hterm (shots : Fin R → ι × (Fin N → Fin 2))
      (hshots : shots ∈ Fintype.piFinset (fun _ : Fin R ↦ A)) :
      @ite ℝ (shots ∈ S) (Classical.propDecidable _) (∏ r : Fin R, calibShotProb E (shots r)) 0 ≤
        Real.exp (-((R : ℝ) * γ ^ 2)) *
          ∏ r : Fin R, (calibShotProb E (shots r) * Real.exp (γ * g (shots r))) := by
    have hprod_nonneg : 0 ≤ ∏ r : Fin R, calibShotProb E (shots r) :=
      Finset.prod_nonneg fun r _ ↦ hp_nonneg _ (Fintype.mem_piFinset.mp hshots r)
    have hexp_eq : Real.exp (γ * (∑ r : Fin R, g (shots r) - (R : ℝ) * γ)) =
        Real.exp (-((R : ℝ) * γ ^ 2)) * ∏ r : Fin R, Real.exp (γ * g (shots r)) := by
      rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, add_comm, Real.exp_add, Real.exp_sum]
      congr 2
      ring
    split_ifs with hs
    · have harg : 0 ≤ γ * (∑ r : Fin R, g (shots r) - (R : ℝ) * γ) :=
        mul_nonneg hγ (sub_nonneg.mpr (hS shots hs))
      have h1 : (∏ r : Fin R, calibShotProb E (shots r)) * 1 ≤
          (∏ r : Fin R, calibShotProb E (shots r)) *
            Real.exp (γ * (∑ r : Fin R, g (shots r) - (R : ℝ) * γ)) :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp harg) hprod_nonneg
      rw [mul_one, hexp_eq] at h1
      refine h1.trans_eq ?_
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
    · refine mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun r _ ↦ ?_)
      exact mul_nonneg (hp_nonneg _ (Fintype.mem_piFinset.mp hshots r)) (Real.exp_pos _).le
  calc ∑ shots ∈ Fintype.piFinset (fun _ : Fin R ↦ A),
        @ite ℝ (shots ∈ S) (Classical.propDecidable _) (∏ r : Fin R, calibShotProb E (shots r)) 0
      ≤ ∑ shots ∈ Fintype.piFinset (fun _ : Fin R ↦ A), Real.exp (-((R : ℝ) * γ ^ 2)) *
          ∏ r : Fin R, (calibShotProb E (shots r) * Real.exp (γ * g (shots r))) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-((R : ℝ) * γ ^ 2)) *
          (∑ x ∈ A, calibShotProb E x * Real.exp (γ * g x)) ^ R := by
        rw [← Finset.mul_sum, ← Finset.prod_univ_sum (t := fun _ : Fin R ↦ A)
          (f := fun _ x ↦ calibShotProb E x * Real.exp (γ * g x)),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ Real.exp (-((R : ℝ) * γ ^ 2)) * (Real.exp (γ ^ 2 / 2)) ^ R :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmgf_nonneg hmgf R) (Real.exp_pos _).le
    _ = Real.exp (-(R : ℝ) * γ ^ 2 / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring

private lemma calibEventProb_hoeffding_bounds {N R : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1)
    (P : PauliString N) (hP : P ≠ fun _ ↦ .I) {γ : ℝ} (hγ : 0 ≤ γ) (hR : 1 ≤ R)
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    (hscr : E.IsLocallyCliffordScrambled) :
    calibEventProb E R {shots | γ ≤ empiricalPauliWeight E shots P - (E.pauliWeight P).re} ≤
        Real.exp (-(R : ℝ) * γ ^ 2 / 2) ∧
      calibEventProb E R {shots | γ ≤ (E.pauliWeight P).re - empiricalPauliWeight E shots P} ≤
        Real.exp (-(R : ℝ) * γ ^ 2 / 2) := by
  let A : Finset (ι × (Fin N → Fin 2)) := E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2))
  let f : ι × (Fin N → Fin 2) → ℝ := fun x ↦
    ((E.snapshot x.1 x.2 * pauliStringOp (pauliToIZ P)).trace).re
  let μ : ℝ := (E.pauliWeight P).re
  have hmean_f : ∑ x ∈ A, calibShotProb E x * f x = μ := by
    have hub := (E.calibration_estimator_unbiased hscr.isPauliScrambled (pauliToIZ_mem_IZ P)).2
    rw [pauliWeight_pauliToIZ E hscr P] at hub
    have hre : μ = ((E.shadowChannel (basisProj (fun _ ↦ 0)) *
        pauliStringOp (pauliToIZ P)).trace).re := by
      rw [show μ = (E.pauliWeight P).re from rfl, ← hub,
        (E.calibration_estimator_unbiased hscr.isPauliScrambled (pauliToIZ_mem_IZ P)).1, div_one]
    rw [hre, E.shadowChannel_def, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, calibShotProb]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have him := (snapshot_pauliToIZ_re_mem_Icc E hpost hu b P).1
    rw [Complex.mul_re, him, mul_zero, sub_zero]
  have hp_sum : ∑ x ∈ A, calibShotProb E x = 1 := calibShotProb_sum_one E hprob_sum
  have hf_bound : ∀ x ∈ A, -1 ≤ f x ∧ f x ≤ 1 := fun x hx ↦
    (snapshot_pauliToIZ_re_mem_Icc E hpost (Finset.mem_product.mp hx).1 x.2 P).2
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hemp_eq (shots : Fin R → ι × (Fin N → Fin 2)) :
      empiricalPauliWeight E shots P = (R : ℝ)⁻¹ * ∑ r : Fin R, f (shots r) := by
    rw [empiricalPauliWeight_def]; split_ifs with h
    · exact absurd h hP
    · rfl
  refine ⟨?_, ?_⟩
  · refine calibEventProb_tail_le E hprob_nonneg hprob_sum (fun x ↦ f x - μ) (a := -1 - μ)
      (b := 1 - μ) hγ ?_ ?_ (by ring) ?_
    · change ∑ x ∈ A, calibShotProb E x * (f x - μ) = 0
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, hmean_f, sub_self]
    · intro x hx; have hx' := hf_bound x hx; constructor <;> linarith
    · intro shots hs
      simp only [Set.mem_ofPred_eq, hemp_eq] at hs
      have hmul := mul_le_mul_of_nonneg_left hs hR_pos.le
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      calc (R : ℝ) * γ ≤ (R : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, f (shots r) - μ) := hmul
        _ = ∑ r : Fin R, f (shots r) - (R : ℝ) * μ := by
            rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
  · refine calibEventProb_tail_le E hprob_nonneg hprob_sum (fun x ↦ μ - f x) (a := μ - 1)
      (b := μ + 1) hγ ?_ ?_ (by ring) ?_
    · change ∑ x ∈ A, calibShotProb E x * (μ - f x) = 0
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, hmean_f, sub_self]
    · intro x hx; have hx' := hf_bound x hx; constructor <;> linarith
    · intro shots hs
      simp only [Set.mem_ofPred_eq, hemp_eq] at hs
      have hmul := mul_le_mul_of_nonneg_left hs hR_pos.le
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      calc (R : ℝ) * γ ≤ (R : ℝ) * (μ - (R : ℝ)⁻¹ * ∑ r : Fin R, f (shots r)) := hmul
        _ = (R : ℝ) * μ - ∑ r : Fin R, f (shots r) := by
            rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]

/-- Two-sided Hoeffding concentration bound for direct calibration of any Pauli weight
(`main.tex:521-523`). -/
theorem calibEventProb_abs_diff_ge_le {N R : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hscr : E.IsLocallyCliffordScrambled)
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1)
    (hR : 1 ≤ R) (P : PauliString N) {γ : ℝ} (hγ : 0 ≤ γ) :
    calibEventProb E R {shots | γ ≤ |empiricalPauliWeight E shots P - (E.pauliWeight P).re|} ≤
      2 * Real.exp (-(R : ℝ) * γ ^ 2 / 2) := by
  by_cases hP : P = fun _ ↦ .I
  · subst hP
    have hre1 : (E.pauliWeight (fun _ ↦ .I)).re = 1 :=
      re_pauliWeight_id_eq_one E hscr hpost hprob_sum
    by_cases hγ0 : γ = 0
    · subst hγ0
      let S0 : Set (Fin R → ι × (Fin N → Fin 2)) :=
        {shots | 0 ≤ |empiricalPauliWeight E shots (fun _ ↦ .I) -
          (E.pauliWeight (fun _ ↦ .I)).re|}
      have hle1 : calibEventProb E R S0 ≤ 1 := by
        simpa [calibEventProb_univ E hprob_sum R] using
          calibEventProb_mono E hprob_nonneg R (Set.subset_univ S0)
      have hexp0 : Real.exp (-(R : ℝ) * (0 : ℝ) ^ 2 / 2) = 1 := by simp
      calc calibEventProb E R S0 ≤ 1 := hle1
        _ ≤ 2 * Real.exp (-(R : ℝ) * 0 ^ 2 / 2) := by rw [hexp0]; norm_num
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
      have hemp : {shots : Fin R → ι × (Fin N → Fin 2) |
          γ ≤ |empiricalPauliWeight E shots (fun _ ↦ .I) -
            (E.pauliWeight (fun _ ↦ .I)).re|} = ∅ := by
        ext shots; simp [hre1, hγpos]
      rw [hemp, calibEventProb_def]
      simp only [Set.mem_empty_iff_false, ↓reduceIte, Finset.sum_const_zero]
      positivity
  · obtain ⟨hup, hlo⟩ :=
      calibEventProb_hoeffding_bounds E hprob_nonneg hprob_sum P hP hγ hR hpost hscr
    have hunion :
        {shots : Fin R → ι × (Fin N → Fin 2) |
          γ ≤ |empiricalPauliWeight E shots P - (E.pauliWeight P).re|} =
        {shots | γ ≤ empiricalPauliWeight E shots P - (E.pauliWeight P).re} ∪
          {shots | γ ≤ (E.pauliWeight P).re - empiricalPauliWeight E shots P} := by
      ext shots
      simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs, neg_sub]
    have hsplit := calibEventProb_biUnion_le E hprob_nonneg R ({true, false} : Finset Bool)
      (fun b ↦ if b then {shots | γ ≤ empiricalPauliWeight E shots P - (E.pauliWeight P).re}
        else {shots | γ ≤ (E.pauliWeight P).re - empiricalPauliWeight E shots P})
    have hset : (⋃ b ∈ ({true, false} : Finset Bool),
        if b then {shots : Fin R → ι × (Fin N → Fin 2) |
          γ ≤ empiricalPauliWeight E shots P - (E.pauliWeight P).re}
        else {shots : Fin R → ι × (Fin N → Fin 2) |
          γ ≤ (E.pauliWeight P).re - empiricalPauliWeight E shots P}) =
        {shots : Fin R → ι × (Fin N → Fin 2) |
          γ ≤ |empiricalPauliWeight E shots P - (E.pauliWeight P).re|} := by
      rw [hunion]; ext shots; simp [or_comm]
    rw [hset] at hsplit
    rw [Finset.sum_pair (by decide : (true : Bool) ≠ false)] at hsplit
    simp only [↓reduceIte, Bool.false_eq_true] at hsplit
    exact hsplit.trans ((add_le_add hup hlo).trans_eq (two_mul _).symm)

end Papers.arxiv_2402_17911
