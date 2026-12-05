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
public import Papers.arxiv_2402_17911.TransferMatrix
public import Papers.arxiv_2402_17911.OptimalDepth

/-!
# Shallow Noisy Twirled Circuit Ensembles

Formalizes positivity and density-matrix preservation of sparse Pauli-Lindblad noise
(Section 3.2 `main.tex:268-272`, Appendix C.2 `main.tex:716-719`), the discrete `Clifford1`
two-replica Pauli twirl identity (Appendix C.1 `main.tex:654-656`, Eq. (32); Appendix C.2
`main.tex:702-708`, Eq. (38)), and general depth-$L$ noisy shallow twirled circuit ensembles
(`shallowTwirledNoisyEnsemble`) with `IsLocallyCliffordScrambled`, unbiasedness, two-copy
U-statistic, and second-moment bounds (Section 2 `main.tex:185-207`, Section 3.1
`main.tex:221-225`, Appendix A `main.tex:390-436`, Appendix D `main.tex:767`) under standard Lean
axioms for `arXiv:2402.17911v2`.

## Main declarations
- `posSemidef_exp_pauliLindblad`, `isDensityMatrix_exp_pauliLindblad`.
- `sum_clifford1Act_single`, `clifford1_twoReplica_pauli_twirl`.
- `shallowTwirledPostUnitary`, `shallowTwirledPostUnitary_mem_unitaryGroup`,
  `shallowTwirledPhysMap`, `shallowTwirledPhysMapAdj`, `shallowTwirledNoisyEnsemble`.
- `isDensityMatrix_shallowTwirled_physChannel`,
  `isLocallyCliffordScrambled_shallowTwirledNoisyEnsemble`,
  `isPauliScrambled_shallowTwirledNoisyEnsemble`,
  `isBasisFlipInvariant_shallowTwirledNoisyEnsemble`,
  `pauliWeight_shallowTwirledNoisyEnsemble_eq_of_support_eq`,
  `shallowTwirled_outcomeProb_nonneg_and_sum`, `shallowTwirled_observable_estimator_unbiased`,
  `shallowTwirled_twoCopyUStatistic_expectation`, `shallowTwirled_pauliEstimatorSecondMoment_le`.

## Source correspondence
- Section 2 (`main.tex:185-207`) and Appendix A (`main.tex:390-436`):
  `shallowTwirledNoisyEnsemble`, `isLocallyCliffordScrambled_shallowTwirledNoisyEnsemble`,
  `isPauliScrambled_shallowTwirledNoisyEnsemble`,
  `isBasisFlipInvariant_shallowTwirledNoisyEnsemble`,
  `pauliWeight_shallowTwirledNoisyEnsemble_eq_of_support_eq`,
  `shallowTwirled_observable_estimator_unbiased`, `shallowTwirled_twoCopyUStatistic_expectation`.
- Section 3.1 (`main.tex:221-225`) and Appendix D (`main.tex:767`):
  `shallowTwirled_pauliEstimatorSecondMoment_le`.
- Section 3.2 (`main.tex:268-272`) and Appendix C.2 (`main.tex:716-719`):
  `posSemidef_exp_pauliLindblad`, `isDensityMatrix_exp_pauliLindblad`,
  `shallowTwirled_outcomeProb_nonneg_and_sum`.
- Appendix C.1 (`main.tex:654-656`, Eq. (32)) and Appendix C.2 (`main.tex:702-708`, Eq. (38)):
  `sum_clifford1Act_single`, `clifford1_twoReplica_pauli_twirl`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

private abbrev QMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-! ### 1. Positivity & Density-Matrix Preservation of `NormedSpace.exp (pauliLindblad terms)` -/

private noncomputable def pauliPosMap {N : ℕ} (terms : List (ℝ × PauliString N)) :
    QMat N →L[ℂ] QMat N :=
  LinearMap.toContinuousLinearMap
    { toFun ρ := ∑ i : Fin terms.length,
        ((terms[i].1 : ℂ)) • (pauliStringOp terms[i].2 * ρ * pauliStringOp terms[i].2)
      map_add' ρ σ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add]; congr 1; noncomm_ring
      map_smul' c ρ := by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_comm]; congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul] }

private lemma pauliLindblad_eq_pauliPosMap_sub {N : ℕ} (terms : List (ℝ × PauliString N)) :
    pauliLindblad terms = pauliPosMap terms +
      (-((∑ i : Fin terms.length, terms[i].1 : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ (QMat N) := by
  ext ρ x y; dsimp [pauliPosMap]
  simp only [pauliLindblad_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, smul_sub,
    Finset.sum_sub_distrib, Complex.ofReal_sum, Matrix.sum_apply, Matrix.sub_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Fin.getElem_fin]
  rw [← Finset.sum_mul]; ring

private lemma exp_smul_id_apply {N : ℕ} (a : ℂ) (ρ : QMat N) :
    NormedSpace.exp (a • ContinuousLinearMap.id ℂ (QMat N)) ρ = Complex.exp a • ρ := by
  let evalCLM : (QMat N →L[ℂ] QMat N) →L[ℂ] QMat N := ContinuousLinearMap.apply ℂ (QMat N) ρ
  let smulCLM : ℂ →L[ℂ] QMat N := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) ρ
  have hs := NormedSpace.expSeries_summable (𝕂 := ℂ) (a • ContinuousLinearMap.id ℂ (QMat N))
  rw [NormedSpace.expSeries_apply_eq'] at hs
  have hterm (m : ℕ) : ((Nat.factorial m : ℂ)⁻¹ • (a • ContinuousLinearMap.id ℂ (QMat N)) ^ m) ρ =
      ((Nat.factorial m : ℂ)⁻¹ • a ^ m) • ρ := by
    change (Nat.factorial m : ℂ)⁻¹ • (((a • ContinuousLinearMap.id ℂ (QMat N)) ^ m) ρ) = _
    rw [smul_pow, show (ContinuousLinearMap.id ℂ (QMat N)) ^ m = 1 from one_pow m]
    change (Nat.factorial m : ℂ)⁻¹ • ((a ^ m • (1 : QMat N →L[ℂ] QMat N)) ρ) = _
    rw [smul_apply, one_apply_eq_self, smul_smul]; rfl
  have hsum := NormedSpace.expSeries_summable (𝕂 := ℂ) a
  rw [NormedSpace.expSeries_apply_eq'] at hsum
  have hmap := smulCLM.map_tsum hsum
  simp only [smulCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hmap
  rw [congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) _]; change evalCLM _ = _
  rw [evalCLM.map_tsum hs]; dsimp [evalCLM]; simp_rw [hterm]
  rw [← hmap, ← congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) a, ← Complex.exp_eq_exp_ℂ]

private lemma posSemidef_pauliPosMap {N : ℕ} (terms : List (ℝ × PauliString N))
    (hterms : ∀ t ∈ terms, 0 ≤ t.1) {M : QMat N} (hM : M.PosSemidef) :
    (pauliPosMap terms M).PosSemidef := by
  refine Finset.sum_induction _ (fun (X : QMat N) ↦ X.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
  rw [show pauliStringOp terms[i].2 * M * pauliStringOp terms[i].2 =
    pauliStringOp terms[i].2 * M * (pauliStringOp terms[i].2)ᴴ by rw [pauliStringOp_conjTranspose]]
  exact (hM.mul_mul_conjTranspose_same _).smul
    (Complex.nonneg_iff.mpr ⟨hterms _ (List.getElem_mem i.2), rfl⟩)

private lemma posSemidef_exp_pauliPosMap {N : ℕ} (terms : List (ℝ × PauliString N))
    (hterms : ∀ t ∈ terms, 0 ≤ t.1) {ρ : QMat N} (hρ : ρ.PosSemidef) :
    (NormedSpace.exp (pauliPosMap terms) ρ).PosSemidef := by
  let evalCLM : (QMat N →L[ℂ] QMat N) →L[ℂ] QMat N := ContinuousLinearMap.apply ℂ (QMat N) ρ
  have hs := NormedSpace.expSeries_summable (𝕂 := ℂ) (pauliPosMap terms)
  rw [NormedSpace.expSeries_apply_eq'] at hs
  have h_tend : Filter.Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.range n, ((Nat.factorial m : ℂ)⁻¹ • (pauliPosMap terms) ^ m) ρ)
      Filter.atTop (nhds (NormedSpace.exp (pauliPosMap terms) ρ)) := by
    rw [congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) _]
    change Filter.Tendsto _ _ (nhds (evalCLM _)); rw [evalCLM.map_tsum hs]
    exact (hs.map evalCLM evalCLM.continuous).hasSum.tendsto_sum_nat
  have hpow : ∀ m : ℕ, (((pauliPosMap terms) ^ m) ρ).PosSemidef := fun m ↦ by
    induction m with
    | zero => simpa using hρ
    | succ m ih => rw [pow_succ']; exact posSemidef_pauliPosMap terms hterms ih
  have hpart (n : ℕ) : (∑ m ∈ Finset.range n,
      ((Nat.factorial m : ℂ)⁻¹ • (pauliPosMap terms) ^ m) ρ).PosSemidef :=
    Finset.sum_induction _ (fun (X : QMat N) ↦ X.PosSemidef) (fun _ _ a b ↦ a.add b)
      Matrix.PosSemidef.zero fun m _ ↦ by
        rw [smul_apply]; exact (hpow m).smul (by rw [Complex.nonneg_iff]; simp)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isClosed_eq (Continuous.matrix_conjTranspose continuous_id)
      continuous_id).mem_of_tendsto h_tend
      (Filter.Eventually.of_forall fun n ↦ (hpart n).isHermitian), fun x ↦ ?_⟩
  have hf : Continuous fun M : QMat N ↦ star x ⬝ᵥ M *ᵥ x :=
    Continuous.dotProduct continuous_const (Continuous.matrix_mulVec continuous_id continuous_const)
  rw [Complex.nonneg_iff]
  exact ⟨(isClosed_le continuous_const (Complex.continuous_re.comp hf)).mem_of_tendsto h_tend
      (Filter.Eventually.of_forall fun n ↦
        (Complex.nonneg_iff.mp ((hpart n).dotProduct_mulVec_nonneg x)).1),
    (isClosed_eq continuous_const (Complex.continuous_im.comp hf)).mem_of_tendsto h_tend
      (Filter.Eventually.of_forall fun n ↦
        (Complex.nonneg_iff.mp ((hpart n).dotProduct_mulVec_nonneg x)).2)⟩

/-- Positivity preservation of the sparse Pauli-Lindblad exponential channel under nonnegative
rates $\lambda_k \ge 0$. -/
theorem posSemidef_exp_pauliLindblad {N : ℕ} (terms : List (ℝ × PauliString N))
    (hterms : ∀ t ∈ terms, 0 ≤ t.1)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (NormedSpace.exp (pauliLindblad terms) ρ).PosSemidef := by
  rw [pauliLindblad_eq_pauliPosMap_sub]
  set r : ℝ := ∑ i : Fin terms.length, terms[i].1
  have hcomm : Commute (pauliPosMap terms) ((-(r : ℂ)) • ContinuousLinearMap.id ℂ (QMat N)) := by
    change _ * _ = _ * _; ext ρ' x y; simp [ContinuousLinearMap.id_apply]
  let inst : NormedAlgebra ℚ (QMat N →L[ℂ] QMat N) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [add_comm, @NormedSpace.exp_add_of_commute _ _ inst _ _ _ hcomm.symm, mul_apply_eq_comp,
    exp_smul_id_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  exact (posSemidef_exp_pauliPosMap terms hterms hρ).smul
    (by rw [Complex.nonneg_iff]; exact ⟨(Real.exp_pos _).le, rfl⟩)

/-- Density-matrix preservation of the sparse Pauli-Lindblad exponential channel under
nonnegative rates $\lambda_k \ge 0$. -/
theorem isDensityMatrix_exp_pauliLindblad {N : ℕ} (terms : List (ℝ × PauliString N))
    (hterms : ∀ t ∈ terms, 0 ≤ t.1)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : Matrix.IsDensityMatrix ρ) :
    Matrix.IsDensityMatrix (NormedSpace.exp (pauliLindblad terms) ρ) :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_exp_pauliLindblad terms hterms hρ.posSemidef,
      (trace_exp_pauliLindblad terms ρ).trans hρ.trace⟩

/-! ### 2. Discrete `Clifford1` Two-Replica Pauli Twirl (`main.tex:654-656, 702-708`) -/

private lemma sum_clifford1Act_single_smul {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : PauliOp → M) (p : PauliOp) :
    (24 : ℂ)⁻¹ • ∑ c : Clifford1, f (clifford1Act c p) =
      ∑ q : PauliOp, (singleQubitTwirlTransfer q p : ℂ) • f q := by
  classical
  have hsplit : ∑ c : Clifford1, f (clifford1Act c p) =
      ∑ q : PauliOp, ((Finset.univ.filter fun c : Clifford1 ↦ clifford1Act c p = q).card : ℂ) •
        f q := by
    have heach (c : Clifford1) : f (clifford1Act c p) =
        ∑ q : PauliOp, if clifford1Act c p = q then f q else 0 := by
      rw [Finset.sum_eq_single (clifford1Act c p)]; · simp
      · intro q _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [heach]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [Finset.sum_ite, Nat.cast_smul_eq_nsmul]
  rw [hsplit, Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [smul_smul]; congr 1
  by_cases hp : p = .I
  · subst hp
    rw [show (Finset.univ.filter fun c : Clifford1 ↦ clifford1Act c .I = q) =
      if q = .I then Finset.univ else ∅ by ext c; simp [clifford1Act_I, eq_comm]]
    split_ifs with hq
    · subst hq; rw [Finset.card_univ, card_clifford1]; norm_num
    · simp [hq]
  · have htrsq (c : Clifford1) (r : PauliOp) :
        ((clifford1Mat c * pauliMat p * (clifford1Mat c)ᴴ) * pauliMat r).trace ^ 2 =
          if clifford1Act c p = r then (4 : ℂ) else 0 := by
      obtain ⟨ε, hε, hconj⟩ := clifford1Mat_conj_pauliMat c p
      rw [hconj, Matrix.smul_mul, Matrix.trace_smul, trace_pauliMat_mul, smul_eq_mul]
      have hε2 : (ε : ℂ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      by_cases hr : clifford1Act c p = r <;> simp [hr, mul_pow, hε2]; norm_num
    have heq_cnt {q₁ q₂ : PauliOp} (hq1 : q₁ ≠ .I) (hq2 : q₂ ≠ .I) :
        ((Finset.univ.filter fun c : Clifford1 ↦ clifford1Act c p = q₁).card : ℂ) =
          ((Finset.univ.filter fun c : Clifford1 ↦ clifford1Act c p = q₂).card : ℂ) := by
      obtain ⟨c₀, hc₀⟩ := exists_clifford1Act_eq hq1 hq2
      obtain ⟨e, he⟩ := clifford1_conj_left_perm c₀
      obtain ⟨ε₀, hε₀, hconj₀⟩ := clifford1Mat_conj_pauliMat c₀ q₁; rw [hc₀] at hconj₀
      have hU0 : (clifford1Mat c₀)ᴴ * clifford1Mat c₀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (clifford1Mat_mem_unitaryGroup c₀)
      have hε2 : (ε₀ : ℂ) ^ 2 = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
      have hinv₀ : (clifford1Mat c₀)ᴴ * pauliMat q₂ * clifford1Mat c₀ = (ε₀ : ℂ) • pauliMat q₁ := by
        have h1 := congrArg (fun M ↦ (ε₀ : ℂ) • ((clifford1Mat c₀)ᴴ * M * clifford1Mat c₀)) hconj₀
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, show (ε₀ : ℂ) * (ε₀ : ℂ) = 1 by
          simpa [sq] using hε2, one_smul] at h1
        rw [← h1]; simp only [Matrix.mul_assoc]
        rw [hU0, Matrix.mul_one, ← Matrix.mul_assoc (clifford1Mat c₀)ᴴ, hU0, Matrix.one_mul]
      have hstep (c : Clifford1) :
          ((clifford1Mat (e c) * pauliMat p * (clifford1Mat (e c))ᴴ) * pauliMat q₂).trace ^ 2 =
            ((clifford1Mat c * pauliMat p * (clifford1Mat c)ᴴ) * pauliMat q₁).trace ^ 2 := by
        rw [he c (pauliMat p), show ((clifford1Mat c₀ * (clifford1Mat c * pauliMat p *
            (clifford1Mat c)ᴴ) * (clifford1Mat c₀)ᴴ) * pauliMat q₂).trace =
          ((clifford1Mat c * pauliMat p * (clifford1Mat c)ᴴ) *
            ((clifford1Mat c₀)ᴴ * pauliMat q₂ * clifford1Mat c₀)).trace by
          rw [Matrix.mul_assoc (clifford1Mat c₀) _ _, Matrix.mul_assoc (clifford1Mat c₀) _ _,
            Matrix.trace_mul_comm (clifford1Mat c₀)]; simp only [Matrix.mul_assoc],
          hinv₀, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_pow, hε2, one_mul]
      have hsum_eq := Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) ↦ hstep c
      rw [Equiv.sum_comp e (fun c ↦
        ((clifford1Mat c * pauliMat p * (clifford1Mat c)ᴴ) * pauliMat q₂).trace ^ 2)] at hsum_eq
      simp_rw [htrsq] at hsum_eq
      exact (mul_left_cancel₀ (by norm_num) (show (4 : ℂ) * ((Finset.univ.filter fun c ↦
        clifford1Act c p = q₂).card : ℂ) = (4 : ℂ) * ((Finset.univ.filter fun c ↦
        clifford1Act c p = q₁).card : ℂ) by simpa [Finset.sum_ite, mul_comm] using hsum_eq)).symm
    have hparts : ∑ r : PauliOp,
        (Finset.univ.filter fun c : Clifford1 ↦ clifford1Act c p = r).card =
        (Finset.univ : Finset Clifford1).card := by
      rw [← Finset.card_biUnion]; · congr 1; ext c; simp
      · intro a _ b _ hab; exact Finset.disjoint_left.mpr fun c ha hb ↦ hab (by simp_all)
    have hsum_total : ∑ r : PauliOp,
        ((Finset.univ.filter fun c : Clifford1 ↦ clifford1Act c p = r).card : ℂ) = 24 := by
      have hcast : ((∑ r : PauliOp,
          (Finset.univ.filter fun c : Clifford1 ↦ clifford1Act c p = r).card : ℕ) : ℂ) = 24 := by
        rw [hparts, Finset.card_univ, card_clifford1]; norm_num
      simpa [Nat.cast_sum] using hcast
    have hI0 : (Finset.univ.filter fun c : Clifford1 ↦ clifford1Act c p = .I).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ ↦ clifford1Act_ne_I c hp)
    have hX_eq_Y := heq_cnt (by decide : PauliOp.X ≠ .I) (by decide : PauliOp.Y ≠ .I)
    have hX_eq_Z := heq_cnt (by decide : PauliOp.X ≠ .I) (by decide : PauliOp.Z ≠ .I)
    rw [show (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} by
      ext r; cases r <;> simp] at hsum_total
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hI0, Nat.cast_zero, zero_add] at hsum_total
    have h8 : ((Finset.univ.filter fun c : Clifford1 ↦ clifford1Act c p = .X).card : ℂ) = 8 := by
      linear_combination (hsum_total + hX_eq_Y + hX_eq_Z) / 3
    by_cases hq : q = .I
    · subst hq; simp [hp, hI0]
    · have hq8 : ((Finset.univ.filter fun c : Clifford1 ↦
          clifford1Act c p = q).card : ℂ) = 8 := (heq_cnt hq (by decide : PauliOp.X ≠ .I)).trans h8
      rw [hq8, singleQubitTwirlTransfer_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hp),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hq, hp⟩ h)]; norm_num

/-- Scaled single-qubit Clifford twirl sum for complex-valued functions. -/
theorem sum_clifford1Act_single (f : PauliOp → ℂ) (p : PauliOp) :
    (24 : ℂ)⁻¹ * ∑ c : Clifford1, f (clifford1Act c p) =
      ∑ q : PauliOp, (singleQubitTwirlTransfer q p : ℂ) * f q :=
  sum_clifford1Act_single_smul f p

/-- Discrete `Clifford1` 2-design Pauli twirling identity (Appendix C.1 `main.tex:654-656`,
Eq. (32); Appendix C.2 `main.tex:702-708`, Eq. (38)): averaging
`U_c^{\otimes 2} (P_p \otimes P_p) (U_c^\dagger)^{\otimes 2}` over all 24 single-qubit Cliffords
produces `singleQubitTwirlTransfer` in the Pauli square basis. -/
theorem clifford1_twoReplica_pauli_twirl (p : PauliOp) :
    (24 : ℂ)⁻¹ • ∑ c : Clifford1,
      (clifford1Mat c ⊗ₖ clifford1Mat c) * (pauliMat p ⊗ₖ pauliMat p) *
        (clifford1Mat c ⊗ₖ clifford1Mat c)ᴴ =
      ∑ q : PauliOp, (singleQubitTwirlTransfer q p : ℂ) • (pauliMat q ⊗ₖ pauliMat q) := by
  have hterm (c : Clifford1) : (clifford1Mat c ⊗ₖ clifford1Mat c) * (pauliMat p ⊗ₖ pauliMat p) *
      (clifford1Mat c ⊗ₖ clifford1Mat c)ᴴ =
      pauliMat (clifford1Act c p) ⊗ₖ pauliMat (clifford1Act c p) := by
    obtain ⟨ε, hε, hconj⟩ := clifford1Mat_conj_pauliMat c p
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hconj, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      show (ε : ℂ) * (ε : ℂ) = 1 by rcases hε with rfl | rfl <;> norm_num, one_smul]
  simp_rw [hterm]; exact sum_clifford1Act_single_smul (fun q ↦ pauliMat q ⊗ₖ pauliMat q) p

/-! ### 3. General Depth-$L$ Noisy Shallow Twirled Circuits -/

private lemma trace_mul_conj' {m : Type*} [Fintype m] (A U B V : Matrix m m ℂ) :
    (A * (U * B * V)).trace = ((V * A * U) * B).trace := by
  rw [← Matrix.mul_assoc A (U * B) V, Matrix.trace_mul_comm (A * (U * B)) V]
  simp only [Matrix.mul_assoc]
private lemma piKronecker_conj_eq_of_site' {N : ℕ} {U W : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hsite : ∀ (j : Fin N) (M : Matrix (Fin 2) (Fin 2) ℂ), U j * M * (U j)ᴴ = W j * M * (W j)ᴴ)
    (A : QMat N) :
    Matrix.piKronecker U * A * (Matrix.piKronecker U)ᴴ =
      Matrix.piKronecker W * A * (Matrix.piKronecker W)ᴴ := by
  conv_lhs => rw [pauli_basis_expansion A]
  conv_rhs => rw [pauli_basis_expansion A]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_; congr 1
  rw [pauliStringOp_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; funext j; exact hsite j (pauliMat (P j))
private lemma cliffordStringOp_piCongr_conj' {N : ℕ} (e : Fin N → Equiv.Perm Clifford1)
    {U₁ U₂ : (Fin N → Clifford1) → Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (he : ∀ j c M, clifford1Mat (e j c) * M * (clifford1Mat (e j c))ᴴ =
      (U₁ (fun _ ↦ c) j * U₂ (fun _ ↦ c) j) * M * (U₁ (fun _ ↦ c) j * U₂ (fun _ ↦ c) j)ᴴ)
    (hU : ∀ c j, U₁ (fun _ ↦ c j) j * U₂ (fun _ ↦ c j) j = U₁ c j * U₂ c j)
    (c : Fin N → Clifford1) (X : QMat N) :
    cliffordStringOp (Equiv.piCongrRight e c) * X * (cliffordStringOp (Equiv.piCongrRight e c))ᴴ =
      Matrix.piKronecker (U₁ c) * (Matrix.piKronecker (U₂ c) * X * (Matrix.piKronecker (U₂ c))ᴴ) *
        (Matrix.piKronecker (U₁ c))ᴴ := by
  have h1 := piKronecker_conj_eq_of_site' (U := fun j ↦ clifford1Mat (Equiv.piCongrRight e c j))
    (W := fun j ↦ U₁ c j * U₂ c j) (fun j M ↦ by
      simp only [Equiv.piCongrRight_apply, Pi.map_apply]; rw [he j (c j) M, hU c j]) X
  simp_rw [cliffordStringOp_def]
  rw [h1, ← Matrix.piKronecker_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
private lemma exp_pauliLindblad_pauliStringOp_conj' {N : ℕ} (terms : List (ℝ × PauliString N))
    (R : PauliString N) (A : QMat N) :
    NormedSpace.exp (pauliLindblad terms) (pauliStringOp R * A * pauliStringOp R) =
      pauliStringOp R * NormedSpace.exp (pauliLindblad terms) A * pauliStringOp R := by
  conv_lhs => rw [pauli_basis_expansion A]
  conv_rhs => rw [pauli_basis_expansion A]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_; congr 1
  rcases pauliStringOp_comm_or_anticomm R P with hcomm | hanti
  · have hRPR : pauliStringOp R * pauliStringOp P * pauliStringOp R = pauliStringOp P := by
      rw [hcomm.eq, Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.mul_one]
    rw [hRPR, exp_pauliLindblad_apply_pauliStringOp, Matrix.mul_smul, Matrix.smul_mul, hRPR]
  · have hRPR : pauliStringOp R * pauliStringOp P * pauliStringOp R = -pauliStringOp P := by
      rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.mul_one]
    rw [hRPR, map_neg, exp_pauliLindblad_apply_pauliStringOp, Matrix.mul_smul, Matrix.smul_mul,
      hRPR, smul_neg]
private lemma isDensityMatrix_unitary_conj {N : ℕ} {U : QMat N}
    (hU : U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ) {ρ : QMat N}
    (hρ : Matrix.IsDensityMatrix ρ) : Matrix.IsDensityMatrix (U * ρ * Uᴴ) := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨by simpa [Matrix.mul_assoc] using
      hρ.posSemidef.mul_mul_conjTranspose_same U, ?_⟩
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hρ.trace]
private def permAtCoord {α : Type*} {n : ℕ} (k : Fin n) (ep : Equiv.Perm α) :
    Equiv.Perm (Fin n → α) where
  toFun c i := if i = k then ep (c k) else c i
  invFun c i := if i = k then ep.symm (c k) else c i
  left_inv c := funext fun i ↦ by dsimp; by_cases h : i = k <;> simp [h]
  right_inv c := funext fun i ↦ by dsimp; by_cases h : i = k <;> simp [h]

/-- Total postprocessing unitary of a depth-$L$ shallow twirled circuit alternating
`cliffordStringOp (c l)` and fixed entangling unitaries `gate l`, ending with
`cliffordStringOp (c (Fin.last L))`. -/
noncomputable def shallowTwirledPostUnitary {N : ℕ} :
    ∀ {L : ℕ}, (Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ) →
      (Fin (L + 1) → Fin N → Clifford1) → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
  | 0, _, c => cliffordStringOp (c 0)
  | _ + 1, gate, c =>
      shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ) *
        (gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) * cliffordStringOp (c 0)
@[simp] lemma shallowTwirledPostUnitary_zero {N : ℕ}
    (gate : Fin 0 → Matrix.unitaryGroup (Fin N → Fin 2) ℂ) (c : Fin 1 → Fin N → Clifford1) :
    shallowTwirledPostUnitary gate c = cliffordStringOp (c 0) := by rfl
@[simp] lemma shallowTwirledPostUnitary_succ {N L : ℕ}
    (gate : Fin (L + 1) → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (c : Fin (L + 2) → Fin N → Clifford1) :
    shallowTwirledPostUnitary gate c =
      shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ) *
        (gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) * cliffordStringOp (c 0) := by rfl

/-- Every `shallowTwirledPostUnitary gate c` is unitary. -/
theorem shallowTwirledPostUnitary_mem_unitaryGroup {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (c : Fin (L + 1) → Fin N → Clifford1) :
    shallowTwirledPostUnitary gate c ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ := by
  induction L with
  | zero => exact cliffordStringOp_mem_unitaryGroup (c 0)
  | succ L ih =>
    rw [shallowTwirledPostUnitary_succ]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (ih _ _) (gate 0).2)
      (cliffordStringOp_mem_unitaryGroup (c 0))

/-- Physical noisy channel of a depth-$L$ shallow twirled circuit applying
`NormedSpace.exp (pauliLindblad (noise l))` after each local Clifford layer, including readout
noise `noise (Fin.last L)` before measurement. -/
noncomputable def shallowTwirledPhysMap {N : ℕ} :
    ∀ {L : ℕ}, (Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ) →
      (Fin (L + 1) → Fin N → Clifford1) → (Fin (L + 1) → List (ℝ × PauliString N)) →
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
        Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
  | 0, _, c, noise =>
      { toFun ρ := NormedSpace.exp (pauliLindblad (noise 0))
          (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ)
        map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul], map_smul' _ _ := by simp }
  | _ + 1, gate, c, noise =>
      let step : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
          Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
        { toFun ρ := (gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) *
            NormedSpace.exp (pauliLindblad (noise 0))
              (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) *
            ((gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))ᴴ
          map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul], map_smul' _ _ := by simp }
      (shallowTwirledPhysMap (fun l ↦ gate l.succ) (fun l ↦ c l.succ)
        (fun l ↦ noise l.succ)).comp step
@[simp] lemma shallowTwirledPhysMap_zero {N : ℕ}
    (gate : Fin 0 → Matrix.unitaryGroup (Fin N → Fin 2) ℂ) (c : Fin 1 → Fin N → Clifford1)
    (noise : Fin 1 → List (ℝ × PauliString N)) (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    shallowTwirledPhysMap gate c noise ρ = NormedSpace.exp (pauliLindblad (noise 0))
      (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) := by rfl
@[simp] lemma shallowTwirledPhysMap_succ {N L : ℕ}
    (gate : Fin (L + 1) → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (c : Fin (L + 2) → Fin N → Clifford1) (noise : Fin (L + 2) → List (ℝ × PauliString N))
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    shallowTwirledPhysMap gate c noise ρ =
      shallowTwirledPhysMap (fun l ↦ gate l.succ) (fun l ↦ c l.succ) (fun l ↦ noise l.succ)
        ((gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) *
          NormedSpace.exp (pauliLindblad (noise 0))
            (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) *
          ((gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))ᴴ) := by rfl

/-- Hilbert-Schmidt adjoint of `shallowTwirledPhysMap`. -/
noncomputable def shallowTwirledPhysMapAdj {N : ℕ} :
    ∀ {L : ℕ}, (Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ) →
      (Fin (L + 1) → Fin N → Clifford1) → (Fin (L + 1) → List (ℝ × PauliString N)) →
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
        Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
  | 0, _, c, noise =>
      { toFun A := (cliffordStringOp (c 0))ᴴ *
          NormedSpace.exp (pauliLindblad (noise 0)) A * cliffordStringOp (c 0)
        map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul], map_smul' _ _ := by simp }
  | _ + 1, gate, c, noise =>
      { toFun A := (cliffordStringOp (c 0))ᴴ * NormedSpace.exp (pauliLindblad (noise 0))
            (((gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))ᴴ *
              shallowTwirledPhysMapAdj (fun l ↦ gate l.succ) (fun l ↦ c l.succ)
                (fun l ↦ noise l.succ) A *
              (gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) * cliffordStringOp (c 0)
        map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul], map_smul' _ _ := by simp }
@[simp] lemma shallowTwirledPhysMapAdj_zero {N : ℕ}
    (gate : Fin 0 → Matrix.unitaryGroup (Fin N → Fin 2) ℂ) (c : Fin 1 → Fin N → Clifford1)
    (noise : Fin 1 → List (ℝ × PauliString N)) (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    shallowTwirledPhysMapAdj gate c noise A = (cliffordStringOp (c 0))ᴴ *
      NormedSpace.exp (pauliLindblad (noise 0)) A * cliffordStringOp (c 0) := by rfl
@[simp] lemma shallowTwirledPhysMapAdj_succ {N L : ℕ}
    (gate : Fin (L + 1) → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (c : Fin (L + 2) → Fin N → Clifford1) (noise : Fin (L + 2) → List (ℝ × PauliString N))
    (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    shallowTwirledPhysMapAdj gate c noise A = (cliffordStringOp (c 0))ᴴ *
      NormedSpace.exp (pauliLindblad (noise 0))
        (((gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))ᴴ *
          shallowTwirledPhysMapAdj (fun l ↦ gate l.succ) (fun l ↦ c l.succ)
            (fun l ↦ noise l.succ) A * (gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) *
      cliffordStringOp (c 0) := by rfl
private lemma shallowTwirledPhysMap_adj_spec {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (c : Fin (L + 1) → Fin N → Clifford1) (noise : Fin (L + 1) → List (ℝ × PauliString N))
    (A B : QMat N) :
    (A * shallowTwirledPhysMap gate c noise B).trace =
      (shallowTwirledPhysMapAdj gate c noise A * B).trace := by
  induction L generalizing A B with
  | zero =>
    rw [shallowTwirledPhysMap_zero, shallowTwirledPhysMapAdj_zero, exp_pauliLindblad_selfAdjoint]
    exact trace_mul_conj' _ _ _ _
  | succ L ih =>
    rw [shallowTwirledPhysMap_succ, shallowTwirledPhysMapAdj_succ, ih, trace_mul_conj',
      exp_pauliLindblad_selfAdjoint, trace_mul_conj']

/-- General depth-$L$ noisy shallow twirled `ClassicalShadowEnsemble` on $N$ qubits. -/
noncomputable def shallowTwirledNoisyEnsemble (N L : ℕ)
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (noise : Fin (L + 1) → List (ℝ × PauliString N)) :
    ClassicalShadowEnsemble N (Fin (L + 1) → Fin N → Clifford1) where
  circuits := Finset.univ
  weight _ := (24 : ℝ)⁻¹ ^ ((L + 1) * N)
  weight_nonneg _ _ := by positivity
  weight_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, card_clifford1, nsmul_eq_mul, ← pow_mul,
      mul_comm (L + 1) N, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  postChannel c :=
    { toFun X := shallowTwirledPostUnitary gate c * X * (shallowTwirledPostUnitary gate c)ᴴ
      map_add' _ _ := by noncomm_ring, map_smul' _ _ := by simp }
  postChannelAdj c :=
    { toFun A := (shallowTwirledPostUnitary gate c)ᴴ * A * shallowTwirledPostUnitary gate c
      map_add' _ _ := by noncomm_ring, map_smul' _ _ := by simp }
  post_adj_spec c _ A B := trace_mul_conj' A _ B _
  physChannel c := shallowTwirledPhysMap gate c noise
  physChannelAdj c := shallowTwirledPhysMapAdj gate c noise
  phys_adj_spec c _ A B := shallowTwirledPhysMap_adj_spec gate c noise A B

section ShallowSimp
variable (N L : ℕ) (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
  (noise : Fin (L + 1) → List (ℝ × PauliString N))
@[simp] lemma shallowTwirledNoisyEnsemble_circuits :
    (shallowTwirledNoisyEnsemble N L gate noise).circuits = Finset.univ := by rfl
@[simp] lemma shallowTwirledNoisyEnsemble_weight (c : Fin (L + 1) → Fin N → Clifford1) :
    (shallowTwirledNoisyEnsemble N L gate noise).weight c = (24 : ℝ)⁻¹ ^ ((L + 1) * N) := by rfl
@[simp] lemma shallowTwirledNoisyEnsemble_postChannel (c : Fin (L + 1) → Fin N → Clifford1)
    (X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (shallowTwirledNoisyEnsemble N L gate noise).postChannel c X =
      shallowTwirledPostUnitary gate c * X * (shallowTwirledPostUnitary gate c)ᴴ := by rfl
@[simp] lemma shallowTwirledNoisyEnsemble_postChannelAdj (c : Fin (L + 1) → Fin N → Clifford1)
    (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (shallowTwirledNoisyEnsemble N L gate noise).postChannelAdj c A =
      (shallowTwirledPostUnitary gate c)ᴴ * A * shallowTwirledPostUnitary gate c := by rfl
@[simp] lemma shallowTwirledNoisyEnsemble_physChannel (c : Fin (L + 1) → Fin N → Clifford1)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (shallowTwirledNoisyEnsemble N L gate noise).physChannel c ρ =
      shallowTwirledPhysMap gate c noise ρ := by rfl
@[simp] lemma shallowTwirledNoisyEnsemble_physChannelAdj (c : Fin (L + 1) → Fin N → Clifford1)
    (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (shallowTwirledNoisyEnsemble N L gate noise).physChannelAdj c A =
      shallowTwirledPhysMapAdj gate c noise A := by rfl
end ShallowSimp

/-- Density-matrix preservation of `shallowTwirledNoisyEnsemble` whenever every Pauli-Lindblad
noise rate in every layer is non-negative. -/
theorem isDensityMatrix_shallowTwirled_physChannel {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (noise : Fin (L + 1) → List (ℝ × PauliString N))
    (hnoise : ∀ l : Fin (L + 1), ∀ t ∈ noise l, 0 ≤ t.1) (c : Fin (L + 1) → Fin N → Clifford1)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : Matrix.IsDensityMatrix ρ) :
    Matrix.IsDensityMatrix ((shallowTwirledNoisyEnsemble N L gate noise).physChannel c ρ) := by
  rw [shallowTwirledNoisyEnsemble_physChannel]
  induction L generalizing ρ with
  | zero =>
    rw [shallowTwirledPhysMap_zero]
    exact isDensityMatrix_exp_pauliLindblad (noise 0) (hnoise 0)
      (isDensityMatrix_unitary_conj (cliffordStringOp_mem_unitaryGroup (c 0)) hρ)
  | succ L ih =>
    rw [shallowTwirledPhysMap_succ]
    exact ih (fun l ↦ gate l.succ) (fun l ↦ noise l.succ) (fun l ↦ hnoise l.succ)
      (fun l ↦ c l.succ) (isDensityMatrix_unitary_conj (gate 0).2
        (isDensityMatrix_exp_pauliLindblad (noise 0) (hnoise 0)
          (isDensityMatrix_unitary_conj (cliffordStringOp_mem_unitaryGroup (c 0)) hρ)))

private lemma exists_cliffordStringOp_conj_right {N : ℕ} (c₀ : Fin N → Clifford1) :
    ∃ ep : Equiv.Perm (Fin N → Clifford1), ∀ (c : Fin N → Clifford1) (X : QMat N),
      cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ =
        cliffordStringOp c * (cliffordStringOp c₀ * X * (cliffordStringOp c₀)ᴴ) *
          (cliffordStringOp c)ᴴ := by
  choose e he using fun j : Fin N ↦ clifford1_conj_right_perm (c₀ j)
  refine ⟨Equiv.piCongrRight e, fun c X ↦ ?_⟩
  simpa [cliffordStringOp_def] using cliffordStringOp_piCongr_conj' e
    (U₁ := fun d j ↦ clifford1Mat (d j)) (U₂ := fun _ j ↦ clifford1Mat (c₀ j))
    (fun j d M ↦ by rw [he j d M, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc])
    (fun _ _ ↦ rfl) c X
private lemma exists_cliffordStringOp_conj_left {N : ℕ} (c₀ : Fin N → Clifford1) :
    ∃ ep : Equiv.Perm (Fin N → Clifford1), ∀ (c : Fin N → Clifford1) (X : QMat N),
      cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ =
        cliffordStringOp c₀ * (cliffordStringOp c * X * (cliffordStringOp c)ᴴ) *
          (cliffordStringOp c₀)ᴴ := by
  choose e he using fun j : Fin N ↦ clifford1_conj_left_perm (c₀ j)
  refine ⟨Equiv.piCongrRight e, fun c X ↦ ?_⟩
  simpa [cliffordStringOp_def] using cliffordStringOp_piCongr_conj' e
    (U₁ := fun _ j ↦ clifford1Mat (c₀ j)) (U₂ := fun d j ↦ clifford1Mat (d j))
    (fun j d M ↦ by rw [he j d M, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc])
    (fun _ _ ↦ rfl) c X

/-- Every depth-$L$ noisy shallow twirled ensemble is genuinely locally Clifford-scrambled for
all $N$, $L$, `gate`, and `noise`. -/
theorem isLocallyCliffordScrambled_shallowTwirledNoisyEnsemble (N L : ℕ)
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (noise : Fin (L + 1) → List (ℝ × PauliString N)) :
    (shallowTwirledNoisyEnsemble N L gate noise).IsLocallyCliffordScrambled := by
  let E := shallowTwirledNoisyEnsemble N L gate noise
  rw [ClassicalShadowEnsemble.isLocallyCliffordScrambled_iff]; constructor
  · intro b c₀ A B; obtain ⟨ep₀, hep₀⟩ := exists_cliffordStringOp_conj_right c₀
    let ep := permAtCoord (n := L + 1) 0 ep₀
    have hstep (c : Fin (L + 1) → Fin N → Clifford1) (X : QMat N) :
        (shallowTwirledPostUnitary gate (ep c) * X * (shallowTwirledPostUnitary gate (ep c))ᴴ =
          shallowTwirledPostUnitary gate c * (cliffordStringOp c₀ * X * (cliffordStringOp c₀)ᴴ) *
            (shallowTwirledPostUnitary gate c)ᴴ) ∧
        (shallowTwirledPhysMap gate (ep c) noise X =
          shallowTwirledPhysMap gate c noise
            (cliffordStringOp c₀ * X * (cliffordStringOp c₀)ᴴ)) := by
      have h0 : ep c 0 = ep₀ (c 0) := by simp [ep, permAtCoord]
      cases L with
      | zero => exact ⟨by simpa [h0] using hep₀ (c 0) X, by simp [h0, hep₀]⟩
      | succ L =>
        have htail : (fun l : Fin (L + 1) ↦ ep c l.succ) = fun l ↦ c l.succ :=
          funext fun l ↦ by simp [ep, permAtCoord, Fin.succ_ne_zero]
        refine ⟨?_, by simp [htail, h0, hep₀]⟩
        simp only [shallowTwirledPostUnitary_succ, htail, h0, Matrix.conjTranspose_mul]
        have hsub (U G C : QMat N) :
            (U * G * C) * X * (Cᴴ * (Gᴴ * Uᴴ)) = (U * G) * (C * X * Cᴴ) * (Gᴴ * Uᴴ) := by
          simp only [Matrix.mul_assoc]
        have hsub' (U G C M : QMat N) :
            (U * G) * (C * M * Cᴴ) * (Gᴴ * Uᴴ) = (U * G * C) * M * (Cᴴ * (Gᴴ * Uᴴ)) := by
          simp only [Matrix.mul_assoc]
        rw [hsub, hep₀, hsub']
    change ∑ c : Fin (L + 1) → Fin N → Clifford1, _ = ∑ c, _
    conv_rhs => rw [← Equiv.sum_comp ep]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← E.post_adj_spec c (Finset.mem_univ _), ← E.post_adj_spec (ep c) (Finset.mem_univ _),
      ← E.phys_adj_spec c (Finset.mem_univ _), ← E.phys_adj_spec (ep c) (Finset.mem_univ _)]
    dsimp [E, shallowTwirledNoisyEnsemble]; rw [(hstep c A).1, (hstep c B).2]
  · intro b A B; let c₀ : Fin N → Clifford1 := fun j ↦ (.id, bitFlipPauli b j)
    have hc₀ : cliffordStringOp c₀ = pauliStringOp (bitFlipPauli b) := by
      rw [cliffordStringOp_def, pauliStringOp_def]; congr 1; funext j
      simp [c₀, clifford1Mat_def, cosetMat_id]
    obtain ⟨ep₀, hep₀⟩ := exists_cliffordStringOp_conj_left c₀
    set Xb := pauliStringOp (bitFlipPauli b)
    have hleft (c : Fin N → Clifford1) (X : QMat N) :
        cliffordStringOp (ep₀ c) * X * (cliffordStringOp (ep₀ c))ᴴ =
          Xb * (cliffordStringOp c * X * (cliffordStringOp c)ᴴ) * Xb := by
      simpa [Xb, hc₀, pauliStringOp_conjTranspose] using hep₀ c X
    have hstep : ∀ {M : ℕ} (gM : Fin M → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
        (nM : Fin (M + 1) → List (ℝ × PauliString N)) (c : Fin (M + 1) → Fin N → Clifford1)
        (X : QMat N),
        (shallowTwirledPostUnitary gM (permAtCoord (Fin.last M) ep₀ c) * X *
            (shallowTwirledPostUnitary gM (permAtCoord (Fin.last M) ep₀ c))ᴴ =
          Xb * (shallowTwirledPostUnitary gM c * X * (shallowTwirledPostUnitary gM c)ᴴ) * Xb) ∧
        (shallowTwirledPhysMap gM (permAtCoord (Fin.last M) ep₀ c) nM X =
          Xb * shallowTwirledPhysMap gM c nM X * Xb) := by
      intro M; induction M with
      | zero =>
        intro gM nM c X; have h0 : permAtCoord (Fin.last 0) ep₀ c 0 = ep₀ (c 0) := by
          simp [permAtCoord, Fin.last_zero]
        exact ⟨by simp only [shallowTwirledPostUnitary_zero]; rw [h0]; exact hleft (c 0) X, by
          simp only [shallowTwirledPhysMap_zero, h0, hleft]
          exact exp_pauliLindblad_pauliStringOp_conj' (nM 0) (bitFlipPauli b) _⟩
      | succ M ih =>
        intro gM nM c X
        have h0 : permAtCoord (Fin.last (M + 1)) ep₀ c 0 = c 0 := by simp [permAtCoord, Fin.ext_iff]
        have htail : (fun l : Fin (M + 1) ↦ permAtCoord (Fin.last (M + 1)) ep₀ c l.succ) =
            permAtCoord (Fin.last M) ep₀ (fun l ↦ c l.succ) :=
          funext fun l ↦ by simp [permAtCoord, Fin.ext_iff]
        have ih' := ih (fun l ↦ gM l.succ) (fun l ↦ nM l.succ) (fun l ↦ c l.succ)
        refine ⟨?_, by simp only [shallowTwirledPhysMap_succ, h0, htail]; exact (ih' _).2⟩
        simp only [shallowTwirledPostUnitary_succ, h0, htail, Matrix.conjTranspose_mul]
        set U₀ := (gM 0 : QMat N) * cliffordStringOp (c 0)
        simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, U₀] using (ih' (U₀ * X * U₀ᴴ)).1
    let ep := permAtCoord (Fin.last L) ep₀
    change ∑ c : Fin (L + 1) → Fin N → Clifford1, _ = ∑ c, _
    conv_rhs => rw [← Equiv.sum_comp ep]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← E.post_adj_spec c (Finset.mem_univ _), ← E.post_adj_spec (ep c) (Finset.mem_univ _),
      ← E.phys_adj_spec c (Finset.mem_univ _), ← E.phys_adj_spec (ep c) (Finset.mem_univ _)]
    dsimp [E, shallowTwirledNoisyEnsemble]
    rw [(hstep gate noise c A).1, (hstep gate noise c B).2,
      ← trace_mul_conj' _ Xb _ Xb, ← trace_mul_conj' _ Xb _ Xb]

/-- Consequences of `IsLocallyCliffordScrambled`: Pauli scrambling for
`shallowTwirledNoisyEnsemble`. -/
theorem isPauliScrambled_shallowTwirledNoisyEnsemble (N L : ℕ)
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (noise : Fin (L + 1) → List (ℝ × PauliString N)) :
    (shallowTwirledNoisyEnsemble N L gate noise).IsPauliScrambled :=
  (isLocallyCliffordScrambled_shallowTwirledNoisyEnsemble N L gate noise).isPauliScrambled
/-- Computational-basis bit-flip invariance of `shallowTwirledNoisyEnsemble`. -/
theorem isBasisFlipInvariant_shallowTwirledNoisyEnsemble (N L : ℕ)
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (noise : Fin (L + 1) → List (ℝ × PauliString N)) :
    (shallowTwirledNoisyEnsemble N L gate noise).IsBasisFlipInvariant :=
  (isLocallyCliffordScrambled_shallowTwirledNoisyEnsemble N L gate noise).isBasisFlipInvariant

section ShallowConsequences
variable {N L : ℕ} (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
  (noise : Fin (L + 1) → List (ℝ × PauliString N))
/-- Support-only dependence of Pauli weights for `shallowTwirledNoisyEnsemble`. -/
theorem pauliWeight_shallowTwirledNoisyEnsemble_eq_of_support_eq
    {P Q : PauliString N} (hsupp : pauliSupport P = pauliSupport Q) :
    (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P =
      (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight Q :=
  (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight_eq_of_support_eq
    (isLocallyCliffordScrambled_shallowTwirledNoisyEnsemble N L gate noise) hsupp

/-- Outcome probabilities of `shallowTwirledNoisyEnsemble` on any density matrix are real
non-negative and sum to $1$ whenever all Pauli-Lindblad noise rates are non-negative. -/
theorem shallowTwirled_outcomeProb_nonneg_and_sum
    (hnoise : ∀ l : Fin (L + 1), ∀ t ∈ noise l, 0 ≤ t.1)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : Matrix.IsDensityMatrix ρ)
    (c : Fin (L + 1) → Fin N → Clifford1) :
    (∀ b : Fin N → Fin 2, 0 ≤ ((shallowTwirledNoisyEnsemble N L gate noise).outcomeProb c b ρ).re) ∧
      ∑ b : Fin N → Fin 2,
        ((shallowTwirledNoisyEnsemble N L gate noise).outcomeProb c b ρ).re = 1 := by
  have hdm := isDensityMatrix_shallowTwirled_physChannel gate noise hnoise c hρ
  have hprob (b : Fin N → Fin 2) : (shallowTwirledNoisyEnsemble N L gate noise).outcomeProb c b ρ =
      (shallowTwirledNoisyEnsemble N L gate noise).physChannel c ρ b b := by
    rw [ClassicalShadowEnsemble.outcomeProb_def, trace_basisProj_mul]
  refine ⟨fun b ↦ ?_, ?_⟩
  · rw [hprob b]
    have hdot := hdm.posSemidef.dotProduct_mulVec_nonneg (Pi.single b (1 : ℂ))
    have heq : (star (Pi.single b (1 : ℂ)) ⬝ᵥ
        (shallowTwirledNoisyEnsemble N L gate noise).physChannel c ρ *ᵥ Pi.single b 1) =
        (shallowTwirledNoisyEnsemble N L gate noise).physChannel c ρ b b := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq, Complex.nonneg_iff] at hdot; exact hdot.1
  · simp_rw [hprob]
    rw [← Complex.re_sum, show (∑ b : Fin N → Fin 2,
      (shallowTwirledNoisyEnsemble N L gate noise).physChannel c ρ b b) =
      ((shallowTwirledNoisyEnsemble N L gate noise).physChannel c ρ).trace from rfl,
      hdm.trace, Complex.one_re]

/-- Unbiasedness of linear observable estimation for `shallowTwirledNoisyEnsemble`. -/
theorem shallowTwirled_observable_estimator_unbiased
    (hω : ∀ P : PauliString N, (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P ≠ 0)
    (ρ O : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    ((2 : ℂ) ^ N)⁻¹ * ∑ P : PauliString N,
      ((shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P)⁻¹ *
        ((shallowTwirledNoisyEnsemble N L gate noise).shadowChannel ρ * pauliStringOp P).trace *
        (O * pauliStringOp P).trace = (ρ * O).trace :=
  (shallowTwirledNoisyEnsemble N L gate noise).observable_estimator_unbiased
    (isPauliScrambled_shallowTwirledNoisyEnsemble N L gate noise) hω ρ O

/-- Unbiasedness of the $K$-shot two-copy U-statistic for `shallowTwirledNoisyEnsemble`. -/
theorem shallowTwirled_twoCopyUStatistic_expectation {K : ℕ} (hK : 2 ≤ K)
    (hnoise : ∀ l : Fin (L + 1), ∀ t ∈ noise l, 0 ≤ t.1)
    (hω : ∀ P : PauliString N, (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P ≠ 0)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : Matrix.IsDensityMatrix ρ) :
    let E := shallowTwirledNoisyEnsemble N L gate noise
    ∑ shots ∈ Fintype.piFinset
        (fun _ : Fin K ↦ E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2))),
      (∏ k : Fin K, ((E.weight (shots k).1 : ℂ) * E.outcomeProb (shots k).1 (shots k).2 ρ)) •
        E.twoCopyUStatistic K shots = ρ ⊗ₖ ρ := by
  intro E; exact E.twoCopyUStatistic_expectation hK
    (isPauliScrambled_shallowTwirledNoisyEnsemble N L gate noise) hω fun c _ ↦
      (isDensityMatrix_shallowTwirled_physChannel gate noise hnoise c hρ).trace

/-- Pauli shadow second-moment bound $|\omega(P)|^{-2}$ for `shallowTwirledNoisyEnsemble`
(Section 3.1 / Appendix D, `main.tex:225, 767`). -/
theorem shallowTwirled_pauliEstimatorSecondMoment_le
    (hnoise : ∀ l : Fin (L + 1), ∀ t ∈ noise l, 0 ≤ t.1)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : Matrix.IsDensityMatrix ρ)
    {P : PauliString N} (hω : (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P ≠ 0) :
    let E := shallowTwirledNoisyEnsemble N L gate noise
    0 < ‖E.pauliWeight P‖⁻¹ ^ 2 ∧ E.pauliEstimatorSecondMoment P ρ ≤ ‖E.pauliWeight P‖⁻¹ ^ 2 := by
  intro E; exact E.pauliEstimatorSecondMoment_le
    (fun c _ ↦ ⟨shallowTwirledPostUnitary gate c,
      shallowTwirledPostUnitary_mem_unitaryGroup gate c, fun _ ↦ rfl⟩)
    (fun c _ ↦ (shallowTwirled_outcomeProb_nonneg_and_sum gate noise hnoise hρ c).1)
    (fun c _ ↦ (shallowTwirled_outcomeProb_nonneg_and_sum gate noise hnoise hρ c).2) hω
end ShallowConsequences

end Papers.arxiv_2402_17911
