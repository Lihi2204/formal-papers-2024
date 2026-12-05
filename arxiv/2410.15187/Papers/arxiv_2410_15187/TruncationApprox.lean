module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.TruncationSetup
public import Papers.arxiv_2410_15187.TruncationFilter
public import Papers.arxiv_2410_15187.MeanConvergence

/-!
# Innovation-Truncation Variance Difference Bound (`arXiv:2410.15187v1`)

Proves the uniform-in-`T` `L²` difference bound for the innovation-truncation argument in Section 4
(`\label{thm:lin-test}`) of `arXiv:2410.15187v1` under standard Lean axioms:
* `exists_var_sub_truncProc_le`:
  `T * Var(M̂_g(X) - M̂_g(X_N)) ≤ C * ‖truncRem N 0‖_{L^{2(k+1)}}^2` uniformly in `N, T ≥ 1`.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section TruncationDifferenceApprox

private lemma exists_angularFourierFreq_zeroSumAugment {k T : ℕ} (hT : 1 ≤ T)
    {θ : Fin k → ℝ} (hθ : θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T)
    (j : Fin (k + 1)) :
    ∃ ℓ : ℤ, zeroSumAugment θ j = angularFourierFreq T ℓ := by
  have h1 (i : Fin k) : ∃ ℓ : ℤ, θ i = angularFourierFreq T ℓ := by
    obtain ⟨_, ℓ, hℓ⟩ := (mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ i)
    exact ⟨ℓ, hℓ⟩
  choose ℓ hℓ using h1
  cases j using Fin.lastCases with
  | last =>
    refine ⟨-∑ i, ℓ i, ?_⟩
    rw [zeroSumAugment_last, sum_congr rfl fun i _ ↦ hℓ i]
    simp_rw [angularFourierFreq_def, ← sum_div, ← mul_sum]; push_cast; ring
  | cast i =>
    exact ⟨ℓ i, by rw [zeroSumAugment_castSucc, hℓ i]⟩

private def truncSgn : Fin 2 → Bool := fun a ↦ decide (a = 1)

private noncomputable def truncMixture {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    (ψ : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (P : Measure Ω) (m : Fin (k + 1) → Bool)
    (j : Fin (k + 1)) : ℤ → Ω → ℝ :=
  if m j then remProc N ψ ε P else truncProc N ψ ε P

private noncomputable def truncIndecGE2 (k : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1)))) := by
  classical
  exact (Finset.univ.filter (IsIndecomposablePartition (twoRowFinpartition
    (Nat.succ_pos k) (Nat.succ_pos k)))).filter fun ν ↦ ∀ B ∈ ν.parts, 2 ≤ B.card

private lemma mem_truncIndecGE2 {k : ℕ}
    {ν : Finpartition (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1)))} :
    ν ∈ truncIndecGE2 k ↔
      IsIndecomposablePartition (twoRowFinpartition (Nat.succ_pos k) (Nat.succ_pos k)) ν ∧
        ∀ B ∈ ν.parts, 2 ≤ B.card := by
  classical
  simp only [truncIndecGE2, mem_filter, Finset.mem_univ, true_and]

private noncomputable def truncBlockConst {k : ℕ} (ψ : ℤ → ℝ)
    (ν : Finpartition (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1)))) : ℝ := by
  classical
  exact ∏ B ∈ ν.parts,
    (((∑ P' : Finpartition B, |cumulantMobiusWeight P'.parts.card| : ℤ) : ℝ) *
      filterBlockNorm ψ (B.card - 1))

private lemma truncBlockConst_nonneg {k : ℕ} (ψ : ℤ → ℝ)
    (ν : Finpartition (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1)))) :
    0 ≤ truncBlockConst ψ ν := by
  classical
  exact prod_nonneg fun B _ ↦ mul_nonneg (by positivity) (filterBlockNorm_nonneg ψ _)

private lemma polyspectralMeanEst_sub_truncProc_ae {k N T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ : Summable fun j : ℤ ↦ |ψ j|) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hεLp1 : MemLp (ε 0) 1 P) (g : (Fin k → ℝ) → ℂ) :
    (fun ω ↦ polyspectralMeanEst T (twoSidedLinearProcess ψ ε) g ω -
        polyspectralMeanEst T (truncProc N ψ ε P) g ω) =ᵐ[P]
      fun ω ↦ ∑ m ∈ (Finset.univ : Finset (Fin (k + 1) → Bool)).erase (fun _ ↦ false),
        prodMeanEst (T := T) (truncMixture N ψ ε P m) g ω := by
  let X := twoSidedLinearProcess ψ ε
  let XN := truncProc N ψ ε P
  let RN := remProc N ψ ε P
  let M (m : Fin (k + 1) → Bool) := prodMeanEst (T := T) (truncMixture N ψ ε P m) g
  have hae_Icc : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc (1 : ℕ) T,
      X (t : ℤ) ω = XN (t : ℤ) ω + RN (t : ℤ) ω :=
    (ae_all_iff.mpr fun t : ℕ ↦
      twoSidedLinearProcess_ae_eq_add_remProc hψ hε hεLp1 N (t : ℤ)).mono fun ω h t _ ↦ h t
  filter_upwards [hae_Icc] with ω hω
  have hs_add (θ : ℝ) : sampleDFT T X θ ω = sampleDFT T XN θ ω + sampleDFT T RN θ ω := by
    simp only [sampleDFT_def, ← sum_add_distrib]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [hω t ht, Complex.ofReal_add, add_mul]
  have hprod_exp (θ : Fin (k + 1) → ℝ) :
      (∏ j : Fin (k + 1), sampleDFT T X (θ j) ω) =
        ∑ m : Fin (k + 1) → Bool,
          ∏ j : Fin (k + 1), sampleDFT T (truncMixture N ψ ε P m j) (θ j) ω := by
    have hterm (j : Fin (k + 1)) : sampleDFT T X (θ j) ω =
        ∑ b : Bool, sampleDFT T (if b then RN else XN) (θ j) ω := by
      rw [Fintype.sum_bool]; simp [hs_add, add_comm]
    simp_rw [hterm, Fintype.prod_sum]
    exact sum_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ rfl
  have hX_eq : polyspectralMeanEst T X g ω = ∑ m : Fin (k + 1) → Bool, M m ω := by
    rw [polyspectralMeanEst_eq_sum_sampleDFT]
    simp_rw [hprod_exp, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [M, prodMeanEst_def, mul_sum]
  have hXN_eq : polyspectralMeanEst T XN g ω = M (fun _ ↦ false) ω := by
    rw [polyspectralMeanEst_eq_sum_sampleDFT]; rfl
  rw [hX_eq, hXN_eq,
    ← Finset.add_sum_erase Finset.univ (fun m ↦ M m ω) (Finset.mem_univ (fun _ ↦ false)),
    add_sub_cancel_left]

private lemma variance_eq_norm_complexJointCumulant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℂ} (hM : MemLp M 2 P) :
    ∫ ω, ‖M ω - ∫ ω', M ω' ∂P‖ ^ 2 ∂P =
      ‖complexJointCumulant Finset.univ ![M, fun ω ↦ conj (M ω)] P‖ := by
  let μ := ∫ ω', M ω' ∂P
  have hMm_sq : Integrable (fun ω ↦ ‖M ω‖ ^ 2) P := hM.integrable_norm_pow (p := 2) (by norm_num)
  have hMm_1 : Integrable M P := hM.integrable one_le_two
  have hMm_conj : Integrable (fun ω ↦ conj (M ω)) P :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hM).integrable one_le_two
  have hc_eq : ((∫ ω, ‖M ω - μ‖ ^ 2 ∂P : ℝ) : ℂ) =
      complexJointCumulant Finset.univ ![M, fun ω ↦ conj (M ω)] P := by
    rw [← integral_complex_ofReal]
    let f1 : Ω → ℂ := fun ω ↦ ((‖M ω‖ ^ 2 : ℝ) : ℂ)
    let f2 : Ω → ℂ := fun ω ↦ M ω * conj μ
    let f3 : Ω → ℂ := fun ω ↦ μ * conj (M ω)
    let f4 : Ω → ℂ := fun _ ↦ μ * conj μ
    have h1 : Integrable f1 P := hMm_sq.ofReal
    have h2 : Integrable f2 P := hMm_1.mul_const _
    have h3 : Integrable f3 P := hMm_conj.const_mul _
    have h4 : Integrable f4 P := integrable_const _
    have hpt (ω : Ω) : ((‖M ω - μ‖ ^ 2 : ℝ) : ℂ) = f1 ω - f2 ω - f3 ω + f4 ω := by
      dsimp only [f1, f2, f3, f4]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, map_sub]
      ring
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ f1 ω - f2 ω - f3 ω) (g := f4) ((h1.sub h2).sub h3) h4,
      integral_sub (f := fun ω ↦ f1 ω - f2 ω) (g := f3) (h1.sub h2) h3,
      integral_sub (f := f1) (g := f2) h1 h2]
    dsimp only [f1, f2, f3, f4]
    rw [integral_mul_const, integral_const_mul, integral_conj, integral_const, Complex.real_smul,
      probReal_univ, Complex.ofReal_one, one_mul,
      show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      complexJointCumulant_pair (by decide : (0 : Fin 2) ≠ 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, integral_conj]
    change _ - μ * conj μ - μ * conj μ + ((‖μ‖ ^ 2 : ℝ) : ℂ) = _ - ((‖μ‖ ^ 2 : ℝ) : ℂ)
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    ring
  rw [← hc_eq, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma truncBlockConst_def {k : ℕ} (ψ : ℤ → ℝ)
    (ν : Finpartition (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1)))) :
    truncBlockConst ψ ν = by
      classical
      exact ∏ B ∈ ν.parts,
        (((∑ P' : Finpartition B, |cumulantMobiusWeight P'.parts.card| : ℤ) : ℝ) *
          filterBlockNorm ψ (B.card - 1)) := by
  classical
  rfl

private lemma mask_block_prod_norm_le {k N T : ℕ} (hT : 1 ≤ T) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hεLp : MemLp (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)
    {m : Fin (k + 1) → Bool} {j₀ : Fin (k + 1)} (hj₀ : m j₀ = true)
    (ν : Finpartition (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))))
    {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : p ∈ (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T) ×ˢ
      (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T)) : by
      classical
      exact (
        ‖∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦
            sampleDFT T (Sum.elim (truncMixture N ψ ε P m) (truncMixture N ψ ε P m) e)
              (crossSignedFreq truncSgn p.1 p.2 e)) P‖ ≤
          truncBlockConst ψ ν *
            (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
              (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 *
                ∏ B ∈ ν.parts, if ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq truncSgn p.1 p.2 e =
                  2 * Real.pi * (q : ℝ) then (T : ℝ) else 1) := by
  classical
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  let Ym := truncMixture N ψ ε P m
  let η : Fin (k + 1) ⊕ Fin (k + 1) → ℝ → ℝ := fun e x ↦
    if Sum.elim m m e then x - (truncCut (N : ℝ) x - truncMean N ε P)
    else truncCut (N : ℝ) x - truncMean N ε P
  have hη_meas : ∀ e, Measurable (η e) := fun e ↦ by
    dsimp only [η]; split_ifs
    · exact (continuous_id.sub ((continuous_truncCut _).sub continuous_const)).measurable
    · exact ((continuous_truncCut _).sub continuous_const).measurable
  have hη_lp : ∀ e, MemLp (fun ω ↦ η e (ε 0 ω)) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P := fun e ↦ by
    dsimp only [η]; split_ifs
    · exact memLp_truncRem hεLp N
    · exact memLp_truncInnov hεLp.aestronglyMeasurable N _
  have hfac (B : ν.parts) :
      ∃ e : Fin (B.1.card - 1 + 1) ≃ B.1,
        complexJointCumulant B.1 (fun e ↦ sampleDFT T (Sum.elim Ym Ym e)
          (crossSignedFreq truncSgn p.1 p.2 e)) P =
          complexJointCumulant B.1 (fun a ω ↦ (η a (ε 0 ω) : ℂ)) P *
            filterDFTBlockSumFin ψ T (fun j ↦ crossSignedFreq truncSgn p.1 p.2 (e j).1) := by
    have hBne := ν.nonempty_of_mem_parts B.2
    have hBle : B.1.card ≤ 2 * (k + 1) := (card_le_univ B.1).trans_eq (by simp; ring)
    refine ⟨(Fin.castOrderIso (Nat.sub_add_cancel (one_le_card.mpr hBne))).toEquiv.trans
      B.1.equivFin.symm, ?_⟩
    have hproc_eq (a : Fin (k + 1) ⊕ Fin (k + 1)) :
        Sum.elim Ym Ym a = twoSidedLinearProcess ψ (fun s ω ↦ η a (ε s ω)) := by
      rcases a with c | d
      · by_cases hc : m c = true
        · simp only [Ym, truncMixture, Sum.elim_inl, ite_eq_left hc, remProc_def]
          congr 1; ext s ω; simp [η, hc, truncRem_def, truncInnov_def]
        · simp only [Ym, truncMixture, Sum.elim_inl, ite_eq_right hc, truncProc_def]
          congr 1; ext s ω; simp [η, hc, truncInnov_def]
      · by_cases hd : m d = true
        · simp only [Ym, truncMixture, Sum.elim_inr, ite_eq_left hd, remProc_def]
          congr 1; ext s ω; simp [η, hd, truncRem_def, truncInnov_def]
        · simp only [Ym, truncMixture, Sum.elim_inr, ite_eq_right hd, truncProc_def]
          congr 1; ext s ω; simp [η, hd, truncInnov_def]
    rw [complexJointCumulant_congr fun a _ ω ↦ by rw [hproc_eq a]]
    exact complexJointCumulant_finset_sampleDFT_twoSidedLinearProcess_comp hψ hε hBne
      (fun a _ ↦ hη_meas a)
      (fun a _ ↦ (hη_lp a).mono_exponent (Nat.cast_le.mpr hBle)) T
      (crossSignedFreq truncSgn p.1 p.2)
  choose e_B hfac_eq using hfac
  have hprod_fac :
      (∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦ sampleDFT T (Sum.elim Ym Ym e)
        (crossSignedFreq truncSgn p.1 p.2 e)) P) =
      (∏ B ∈ ν.parts, complexJointCumulant B (fun a ω ↦ (η a (ε 0 ω) : ℂ)) P) *
        ∏ B : ν.parts,
          filterDFTBlockSumFin ψ T (fun j ↦ crossSignedFreq truncSgn p.1 p.2 (e_B B j).1) := by
    rw [← prod_coe_sort ν.parts, ← prod_coe_sort ν.parts, ← prod_mul_distrib]
    exact prod_congr rfl fun B _ ↦ hfac_eq B
  let ub (e : Fin (k + 1) ⊕ Fin (k + 1)) : ℝ :=
    if e = Sum.inl j₀ ∨ e = Sum.inr j₀ then
      (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal
    else 3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal
  have hκ_bd (B : Finset (Fin (k + 1) ⊕ Fin (k + 1))) (_hB : B ∈ ν.parts) :
      ‖complexJointCumulant B (fun a ω ↦ (η a (ε 0 ω) : ℂ)) P‖ ≤
        ((∑ P' : Finpartition B, |cumulantMobiusWeight P'.parts.card| : ℤ) : ℝ) *
          ∏ e ∈ B, ub e := by
    have hBle : B.card ≤ 2 * (k + 1) := (card_le_univ B).trans_eq (by simp; ring)
    have hZ : ∀ a ∈ B, MemLp (fun ω ↦ (η a (ε 0 ω) : ℂ)) (B.card : ℝ≥0∞) P := fun a _ ↦
      ((hη_lp a).mono_exponent (Nat.cast_le.mpr hBle)).ofReal
    refine (norm_complexJointCumulant_le hZ).trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun e he ↦ ?_) (by positivity))
    have he_eq : eLpNorm (fun ω ↦ (η e (ε 0 ω) : ℂ)) (B.card : ℝ≥0∞) P ≤
        eLpNorm (fun ω ↦ η e (ε 0 ω)) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P :=
      (eLpNorm_congr_norm_ae (hZ e he).aestronglyMeasurable
        ((hη_lp e).mono_exponent (Nat.cast_le.mpr hBle)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simp)).le.trans (eLpNorm_le_eLpNorm_of_exponent_le
          (Nat.cast_le.mpr hBle))
    have he_toReal : (eLpNorm (fun ω ↦ (η e (ε 0 ω) : ℂ)) (B.card : ℝ≥0∞) P).toReal ≤
        (eLpNorm (fun ω ↦ η e (ε 0 ω)) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal :=
      ENNReal.toReal_mono (hη_lp e).eLpNorm_lt_top.ne he_eq
    refine he_toReal.trans ?_
    have h26 : (1 : ℝ≥0∞) ≤ ((2 * (k + 1) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
    dsimp only [ub]
    split_ifs with he0
    · have hm_true : Sum.elim m m e = true := by
        rcases he0 with rfl | rfl <;> simpa using hj₀
      simp only [η, hm_true, ↓reduceIte]; rfl
    · dsimp only [η]
      split_ifs
      · exact (ENNReal.toReal_mono
          (ENNReal.mul_ne_top (by norm_num) hεLp.eLpNorm_lt_top.ne)
          (eLpNorm_truncRem_le h26 hεLp N)).trans_eq (by simp)
      · have h2le := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (by norm_num) hεLp.eLpNorm_lt_top.ne)
          (eLpNorm_truncInnov_le h26 hεLp N)
        rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by simp] at h2le
        change (eLpNorm (truncInnov N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ≤ _
        linarith [ENNReal.toReal_nonneg
          (a := eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)]
  have hκ_prod : ‖∏ B ∈ ν.parts, complexJointCumulant B (fun a ω ↦ (η a (ε 0 ω) : ℂ)) P‖ ≤
      (∏ B ∈ ν.parts,
          ((∑ P' : Finpartition B, |cumulantMobiusWeight P'.parts.card| : ℤ) : ℝ)) *
        ((3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
          (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2) := by
    rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun B hB ↦ hκ_bd B hB).trans_eq ?_
    have hbi : (∏ x ∈ ν.parts, ∏ e ∈ x, ub e) =
        ∏ e ∈ (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))), ub e := by
      have hbi' := Finset.prod_biUnion (s := ν.parts) (t := id) (f := ub) ν.disjoint
      simp only [id_eq, Finpartition.biUnion_parts] at hbi'
      exact hbi'.symm
    rw [prod_mul_distrib, hbi]
    congr 1
    have hsplit : (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))) =
        ({Sum.inl j₀, Sum.inr j₀} : Finset _) ∪
          ((Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))) \
            ({Sum.inl j₀, Sum.inr j₀} : Finset _)) :=
      (union_sdiff_of_subset (subset_univ _)).symm
    rw [hsplit, prod_union (disjoint_sdiff_self_right), prod_pair Sum.inl_ne_inr]
    have hcard_sdiff : ((Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))) \
          ({Sum.inl j₀, Sum.inr j₀} : Finset _)).card = 2 * k := by
      rw [card_sdiff, Finset.inter_univ, card_pair Sum.inl_ne_inr,
        card_univ, Fintype.card_sum, Fintype.card_fin]
      omega
    have hconst : ∏ e ∈ (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))) \
          ({Sum.inl j₀, Sum.inr j₀} : Finset _), ub e =
        ∏ _e ∈ (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))) \
          ({Sum.inl j₀, Sum.inr j₀} : Finset _),
          (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) :=
      prod_congr rfl fun e he ↦ by
        have hnot : ¬ (e = Sum.inl j₀ ∨ e = Sum.inr j₀) := fun h ↦
          (mem_sdiff.mp he).2 (by rcases h with rfl | rfl <;> simp)
        simp [ub, hnot]
    rw [hconst, prod_const, hcard_sdiff,
      show ub (Sum.inl j₀) = (eLpNorm (truncRem N ε P 0)
        ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal by simp [ub],
      show ub (Sum.inr j₀) = (eLpNorm (truncRem N ε P 0)
        ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal by simp [ub],
      ← sq, mul_comm]
  have hfilt_prod : ‖∏ B : ν.parts,
        filterDFTBlockSumFin ψ T (fun j ↦ crossSignedFreq truncSgn p.1 p.2 (e_B B j).1)‖ ≤
      (∏ B ∈ ν.parts, filterBlockNorm ψ (B.card - 1)) *
        ∏ B ∈ ν.parts, if ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq truncSgn p.1 p.2 e =
          2 * Real.pi * (q : ℝ) then (T : ℝ) else 1 := by
    rw [norm_prod, ← prod_coe_sort ν.parts, ← prod_coe_sort ν.parts, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun B _ ↦ ?_
    have hgrid_B : ∀ j : Fin (B.1.card - 1 + 1),
        ∃ ℓ : ℤ, crossSignedFreq truncSgn p.1 p.2 (e_B B j).1 = angularFourierFreq T ℓ := by
      intro j
      have hp1 := (mem_product.mp hp).1; have hp2 := (mem_product.mp hp).2
      rcases (e_B B j).1 with c | d
      · obtain ⟨q, hq⟩ := exists_angularFourierFreq_zeroSumAugment hT hp1 c
        rw [crossSignedFreq_inl, hq]
        by_cases hs : truncSgn 0
        · exact ⟨-q, by simp [hs, angularFourierFreq_neg]⟩
        · exact ⟨q, by simp [hs]⟩
      · obtain ⟨q, hq⟩ := exists_angularFourierFreq_zeroSumAugment hT hp2 d
        rw [crossSignedFreq_inr, hq]
        by_cases hs : truncSgn 1
        · exact ⟨-q, by simp [hs, angularFourierFreq_neg]⟩
        · exact ⟨q, by simp [hs]⟩
    have hsum_B : (∑ j, crossSignedFreq truncSgn p.1 p.2 (e_B B j).1) =
        ∑ e ∈ B.1, crossSignedFreq truncSgn p.1 p.2 e := by
      have hB_eq : (Finset.univ : Finset (Fin (B.1.card - 1 + 1))).map
          ((e_B B).toEmbedding.trans (Function.Embedding.subtype _)) = B.1 := by
        ext u; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e_B B j).2, fun hu ↦ ⟨(e_B B).symm ⟨u, hu⟩, by simp⟩⟩
      conv_rhs => rw [← hB_eq, sum_map]
      rfl
    have hbnd := norm_filterDFTBlockSumFin_le hT hψ1 hgrid_B
    rw [hsum_B] at hbnd
    exact hbnd.trans_eq (mul_comm _ _)
  have hmul_prod :
      (∏ B ∈ ν.parts,
          ((∑ P' : Finpartition B, |cumulantMobiusWeight P'.parts.card| : ℤ) : ℝ)) *
        (∏ B ∈ ν.parts, filterBlockNorm ψ (B.card - 1)) = truncBlockConst ψ ν := by
    rw [truncBlockConst_def, Finset.prod_mul_distrib]
  calc ‖∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦
          sampleDFT T (Sum.elim Ym Ym e) (crossSignedFreq truncSgn p.1 p.2 e)) P‖
      = ‖∏ B ∈ ν.parts, complexJointCumulant B (fun a ω ↦ (η a (ε 0 ω) : ℂ)) P‖ *
          ‖∏ B : ν.parts, filterDFTBlockSumFin ψ T
            (fun j ↦ crossSignedFreq truncSgn p.1 p.2 (e_B B j).1)‖ := by
        rw [hprod_fac, norm_mul]
    _ ≤ ((∏ B ∈ ν.parts,
            ((∑ P' : Finpartition B, |cumulantMobiusWeight P'.parts.card| : ℤ) : ℝ)) *
          ((3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
            (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2)) *
        ((∏ B ∈ ν.parts, filterBlockNorm ψ (B.card - 1)) *
          ∏ B ∈ ν.parts, if ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq truncSgn p.1 p.2 e =
            2 * Real.pi * (q : ℝ) then (T : ℝ) else 1) :=
        mul_le_mul hκ_prod hfilt_prod (norm_nonneg _) (by positivity)
    _ = truncBlockConst ψ ν *
          (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
            (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 *
              ∏ B ∈ ν.parts, if ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq truncSgn p.1 p.2 e =
                2 * Real.pi * (q : ℝ) then (T : ℝ) else 1 := by
        rw [← hmul_prod]; ring

private lemma mask_fiber_norm_le {k N T : ℕ} (hT : 1 ≤ T) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hεLp : MemLp (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g)
    {m : Fin (k + 1) → Bool} {j₀ : Fin (k + 1)} (hj₀ : m j₀ = true)
    (ν : Finpartition (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))))
    (hind : IsIndecomposablePartition (twoRowFinpartition
      (Nat.succ_pos k) (Nat.succ_pos k)) ν)
    (S : Finset ν.parts) : by
      classical
      exact (
        let G_nr := ((Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T) ×ˢ
          (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T)).filter
          (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)
        let resSet (p : (Fin k → ℝ) × (Fin k → ℝ)) : Finset ν.parts :=
          Finset.univ.filter fun B : ν.parts ↦
            ∃ q : ℤ, ∑ e ∈ B.1, crossSignedFreq truncSgn p.1 p.2 e = 2 * Real.pi * (q : ℝ)
        ‖∑ p ∈ G_nr.filter (fun p ↦ resSet p = S),
          (g p.1 * conj (g p.2) * ((nonResonantIndicator p.1 *
              nonResonantIndicator p.2 : ℝ) : ℂ)) *
            ∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦
              sampleDFT T (Sum.elim (truncMixture N ψ ε P m) (truncMixture N ψ ε P m) e)
                (crossSignedFreq truncSgn p.1 p.2 e)) P‖ ≤
          (T : ℝ) ^ (k + k + 1) * torusNormSup g ^ 2 *
            (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
              (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 *
                truncBlockConst ψ ν) := by
  classical
  intro G_nr resSet
  let Sol := G_nr.filter (fun p ↦ resSet p = S)
  have hSol_sub : Sol ⊆ (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T) ×ˢ
      (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T) :=
    (filter_subset _ G_nr).trans (filter_subset _ _)
  have hSol_nr : ∀ p ∈ Sol, isNonResonantFreq p.1 ∧ isNonResonantFreq p.2 := fun p hp ↦
    (mem_filter.mp (mem_filter.mp hp).1).2
  have hSol_res : ∀ p ∈ Sol, ∀ B ∈ S,
      ∃ q : ℤ, ∑ e ∈ B.1, crossSignedFreq truncSgn p.1 p.2 e = 2 * Real.pi * (q : ℝ) := by
    intro p hp B hB
    have hS_eq : resSet p = S := (mem_filter.mp hp).2
    rw [← hS_eq] at hB
    exact (mem_filter.mp hB).2
  have hterm (p : (Fin k → ℝ) × (Fin k → ℝ)) (hp : p ∈ Sol) :
      ‖(g p.1 * conj (g p.2) * ((nonResonantIndicator p.1 *
          nonResonantIndicator p.2 : ℝ) : ℂ)) *
        ∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦
          sampleDFT T (Sum.elim (truncMixture N ψ ε P m) (truncMixture N ψ ε P m) e)
            (crossSignedFreq truncSgn p.1 p.2 e)) P‖ ≤
      torusNormSup g ^ 2 * truncBlockConst ψ ν *
        (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
          (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 *
            (T : ℝ) ^ S.card := by
    have hpG := hSol_sub hp
    have hg1 := norm_le_torusNormSup hb
      (mem_torusBox_of_mem_prodGrid hT (mem_product.mp hpG).1)
    have hg2 := norm_le_torusNormSup hb
      (mem_torusBox_of_mem_prodGrid hT (mem_product.mp hpG).2)
    have hw : ‖g p.1 * conj (g p.2) * ((nonResonantIndicator p.1 *
        nonResonantIndicator p.2 : ℝ) : ℂ)‖ ≤ torusNormSup g ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        nonResonantIndicator_of_pos (hSol_nr p hp).1,
        nonResonantIndicator_of_pos (hSol_nr p hp).2, mul_one, abs_one, mul_one, sq]
      exact mul_le_mul hg1 hg2 (norm_nonneg _) (torusNormSup_nonneg g)
    have hTprod : (∏ B ∈ ν.parts, if ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq truncSgn p.1 p.2 e =
          2 * Real.pi * (q : ℝ) then (T : ℝ) else 1) = (T : ℝ) ^ S.card := by
      have hS_eq : resSet p = S := (mem_filter.mp hp).2
      rw [← hS_eq, ← prod_coe_sort ν.parts, prod_ite, prod_const_one, mul_one, prod_const]
    have hb_p := mask_block_prod_norm_le (N := N) hT hψ1 hε hεLp hj₀ ν hpG
    rw [hTprod] at hb_p
    rw [norm_mul]
    exact (mul_le_mul hw hb_p (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hcard_le : (Sol.card : ℝ) * (T : ℝ) ^ S.card ≤ (T : ℝ) ^ (k + k + 1) := by
    by_cases hSu : S = Finset.univ
    · subst hSu
      have hres' : ∀ p ∈ Sol, ∀ B ∈ ν.parts,
          ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq truncSgn p.1 p.2 e = 2 * Real.pi * (q : ℝ) :=
        fun p hp B hB ↦ hSol_res p hp ⟨B, hB⟩ (Finset.mem_univ _)
      have hdich := crossResonantGrid_univ_dichotomy hT truncSgn hind Sol hSol_sub hSol_nr hres'
      by_cases hmix : IsMixedTwoRowPartition ν
      · rw [Finset.card_univ, Fintype.card_coe]
        exact_mod_cast hdich.2 hmix
      · rw [hdich.1 hmix]; simp
    · have hne := card_crossResonantGrid_mul_pow_le_of_ne_univ hT truncSgn hind hSu Sol hSol_sub
        hSol_res
      have hT_pow : (T : ℕ) ^ (k + k) ≤ T ^ (k + k + 1) :=
        Nat.pow_le_pow_right hT (by omega)
      exact_mod_cast hne.trans hT_pow
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  let rest : ℝ := torusNormSup g ^ 2 * truncBlockConst ψ ν *
    (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
      (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2
  have hrest_nn : 0 ≤ rest := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
    (truncBlockConst_nonneg ψ ν)) (by positivity)) (sq_nonneg _)
  have h1 : (Sol.card : ℝ) * (rest * (T : ℝ) ^ S.card) =
      ((Sol.card : ℝ) * (T : ℝ) ^ S.card) * rest := by ring
  have h2 : (T : ℝ) ^ (k + k + 1) * rest = (T : ℝ) ^ (k + k + 1) * torusNormSup g ^ 2 *
      (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
        (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 *
          truncBlockConst ψ ν := by dsimp only [rest]; ring
  change (Sol.card : ℝ) * (rest * (T : ℝ) ^ S.card) ≤ _
  rw [h1, ← h2]
  exact mul_le_mul_of_nonneg_right hcard_le hrest_nn

private lemma mask_cumulant_mul_T_eq {k N T : ℕ} (hT : 1 ≤ T) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)
    (g : (Fin k → ℝ) → ℂ) (m : Fin (k + 1) → Bool) : by
      classical
      exact (
        let Mm := prodMeanEst (T := T) (truncMixture N ψ ε P m) g
        let Ym := truncMixture N ψ ε P m
        let G_nr := ((Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T) ×ˢ
          (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T)).filter
          (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)
        (T : ℝ) * ‖complexJointCumulant Finset.univ ![Mm, fun ω ↦ conj (Mm ω)] P‖ =
          ((2 * Real.pi) ^ (k + k) / (T : ℝ) ^ (k + k + 1)) *
            ‖∑ ν ∈ truncIndecGE2 k, ∑ p ∈ G_nr,
              (g p.1 * conj (g p.2) *
                  ((nonResonantIndicator p.1 * nonResonantIndicator p.2 : ℝ) : ℂ)) *
                ∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦ sampleDFT T (Sum.elim Ym Ym e)
                  (crossSignedFreq truncSgn p.1 p.2 e)) P‖) := by
  classical
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  have hεLp1 : MemLp (ε 0) 1 P :=
    hεLp.mono_exponent (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))
  intro Mm Ym G_nr
  have hYm_zm : ∀ j, IsZeroMean (Ym j) P := fun j t ↦ by
    dsimp only [Ym, truncMixture]; split_ifs
    · rw [remProc_def, integral_twoSidedLinearProcess (isTwoSidedIID_truncRem hε N)
        (memLp_truncRem hεLp1 N) hψ t, integral_truncRem_zero hmean hεLp1 N, zero_mul]
    · rw [truncProc_def, integral_twoSidedLinearProcess (isTwoSidedIID_truncInnov hε N)
        (memLp_truncInnov hεLp.aestronglyMeasurable N 1) hψ t,
        integral_truncInnov_zero hεLp.aestronglyMeasurable N, zero_mul]
  have hYm_stat : ∀ j, IsMomentStationaryUpTo (2 * (k + 1)) (Ym j) P := fun j ↦ by
    dsimp only [Ym, truncMixture]; split_ifs
    · exact isMomentStationaryUpTo_twoSidedLinearProcess (by omega)
        (isTwoSidedIID_truncRem hε N) (memLp_truncRem hεLp N) hψ
    · exact isMomentStationaryUpTo_twoSidedLinearProcess (by omega)
        (isTwoSidedIID_truncInnov hε N) (memLp_truncInnov hεLp.aestronglyMeasurable N _) hψ
  have hexp := mul_complexJointCumulant_prodMeanEst_eq_sum hT hYm_zm hYm_stat g
  dsimp only at hexp
  have hexp' : (T : ℂ) * complexJointCumulant Finset.univ ![Mm, fun ω ↦ conj (Mm ω)] P =
      ((2 * Real.pi : ℂ) ^ (k + k) / (T : ℂ) ^ (k + k + 1)) *
        ∑ ν ∈ truncIndecGE2 k, ∑ p ∈ G_nr,
          (g p.1 * conj (g p.2) *
              ((nonResonantIndicator p.1 * nonResonantIndicator p.2 : ℝ) : ℂ)) *
            ∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦ sampleDFT T (Sum.elim Ym Ym e)
              (crossSignedFreq truncSgn p.1 p.2 e)) P := by
    rw [hexp]
    refine congrArg (((2 * Real.pi : ℂ) ^ (k + k) / (T : ℂ) ^ (k + k + 1)) * ·) ?_
    refine Finset.sum_congr ?_ fun ν _ ↦ Finset.sum_congr ?_ fun p _ ↦ rfl
    · ext ν; simp only [mem_truncIndecGE2, mem_filter, Finset.mem_univ, true_and]
    · ext p; simp only [G_nr, mem_filter]
  rw [← Complex.norm_natCast T, ← norm_mul, hexp', norm_mul, norm_div, norm_pow, norm_pow,
    Complex.norm_natCast, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]

private lemma mask_sum_norm_le {k N T : ℕ} (hT : 1 ≤ T) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hεLp : MemLp (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g)
    {m : Fin (k + 1) → Bool} {j₀ : Fin (k + 1)} (hj₀ : m j₀ = true) : by
      classical
      exact (
        let Ym := truncMixture N ψ ε P m
        let G_nr := ((Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T) ×ˢ
          (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T)).filter
          (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)
        ‖∑ ν ∈ truncIndecGE2 k, ∑ p ∈ G_nr,
            (g p.1 * conj (g p.2) *
                ((nonResonantIndicator p.1 * nonResonantIndicator p.2 : ℝ) : ℂ)) *
              ∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦ sampleDFT T (Sum.elim Ym Ym e)
                (crossSignedFreq truncSgn p.1 p.2 e)) P‖ ≤
          (T : ℝ) ^ (k + k + 1) * torusNormSup g ^ 2 *
            (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
              (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 *
                (∑ ν ∈ truncIndecGE2 k,
                  ((Finset.univ : Finset (Finset ν.parts)).card : ℝ) * truncBlockConst ψ ν)) := by
  classical
  intro Ym G_nr
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun ν hν ↦ ?_
  have hind : IsIndecomposablePartition (twoRowFinpartition
      (Nat.succ_pos k) (Nat.succ_pos k)) ν := (mem_truncIndecGE2.mp hν).1
  let resSet (p : (Fin k → ℝ) × (Fin k → ℝ)) : Finset ν.parts :=
    Finset.univ.filter fun B : ν.parts ↦
      ∃ q : ℤ, ∑ e ∈ B.1, crossSignedFreq truncSgn p.1 p.2 e = 2 * Real.pi * (q : ℝ)
  rw [← sum_fiberwise_of_maps_to (g := resSet) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine (norm_sum_le _ _).trans ?_
  have hfib (S : Finset ν.parts) :
      ‖∑ p ∈ G_nr.filter (fun p ↦ resSet p = S),
        (g p.1 * conj (g p.2) * ((nonResonantIndicator p.1 *
            nonResonantIndicator p.2 : ℝ) : ℂ)) *
          ∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦ sampleDFT T (Sum.elim Ym Ym e)
            (crossSignedFreq truncSgn p.1 p.2 e)) P‖ ≤
      (T : ℝ) ^ (k + k + 1) * torusNormSup g ^ 2 *
        (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
          (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 *
            truncBlockConst ψ ν :=
    mask_fiber_norm_le hT hψ1 hε hεLp hb hj₀ ν hind S
  refine (sum_le_sum fun S _ ↦ hfib S).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]; ring

private lemma mask_cumulant_mul_T_le {k N T : ℕ} (hT : 1 ≤ T) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g)
    {m : Fin (k + 1) → Bool} {j₀ : Fin (k + 1)} (hj₀ : m j₀ = true) : by
      classical
      exact (
        let Mm := prodMeanEst (T := T) (truncMixture N ψ ε P m) g
        (T : ℝ) * ‖complexJointCumulant Finset.univ ![Mm, fun ω ↦ conj (Mm ω)] P‖ ≤
          (2 * Real.pi) ^ (2 * k) * torusNormSup g ^ 2 *
            (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
              (∑ ν ∈ truncIndecGE2 k,
                ((Finset.univ : Finset (Finset ν.parts)).card : ℝ) * truncBlockConst ψ ν) *
                (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2) := by
  classical
  intro Mm
  have hT_eq := mask_cumulant_mul_T_eq (N := N) hT hψ1 hε hmean hεLp g m
  have hsum_bd := mask_sum_norm_le (N := N) hT hψ1 hε hεLp hb hj₀
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT_pow_ne : (T : ℝ) ^ (k + k + 1) ≠ 0 := pow_ne_zero _ hT_pos.ne'
  dsimp only at hT_eq hsum_bd
  rw [hT_eq]
  refine (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq ?_
  set a₁ : ℝ := torusNormSup g ^ 2
  set a₂ : ℝ := (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k)
  set B : ℝ := (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2
  set C : ℝ := ∑ ν ∈ truncIndecGE2 k,
    ((Finset.univ : Finset (Finset ν.parts)).card : ℝ) * truncBlockConst ψ ν
  rw [show ((2 * Real.pi) ^ (k + k) / (T : ℝ) ^ (k + k + 1)) *
      ((T : ℝ) ^ (k + k + 1) * a₁ * a₂ * B * C) =
      ((2 * Real.pi) ^ (k + k) * (a₁ * a₂ * C * B)) *
        ((T : ℝ) ^ (k + k + 1) / (T : ℝ) ^ (k + k + 1)) by ring,
    div_self hT_pow_ne, mul_one, show k + k = 2 * k by ring]; ring

/-- Uniform-in-`T` `L²` difference bound for
`polyspectralMeanEst T X g - polyspectralMeanEst T X_N g`. -/
theorem exists_var_sub_truncProc_le {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T : ℕ, 1 ≤ T →
      (T : ℝ) * ∫ ω, ‖(polyspectralMeanEst T (twoSidedLinearProcess ψ ε) g ω -
          polyspectralMeanEst T (truncProc N ψ ε P) g ω) -
        ∫ ω', (polyspectralMeanEst T (twoSidedLinearProcess ψ ε) g ω' -
          polyspectralMeanEst T (truncProc N ψ ε P) g ω') ∂P‖ ^ 2 ∂P ≤
        C * (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 := by
  classical
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  let masks : Finset (Fin (k + 1) → Bool) := univ.erase (fun _ ↦ false)
  let C₀ : ℝ :=
    (masks.card : ℝ) * (masks.card : ℝ) *
      (2 * Real.pi) ^ (2 * k) * torusNormSup g ^ 2 *
        (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
          ∑ ν ∈ truncIndecGE2 k,
            ((Finset.univ : Finset (Finset ν.parts)).card : ℝ) * truncBlockConst ψ ν
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity))
    (sq_nonneg _)) (by positivity))
    (sum_nonneg fun ν _ ↦ mul_nonneg (Nat.cast_nonneg _) (truncBlockConst_nonneg ψ ν))
  refine ⟨C₀, hC₀_nn, fun N T hT ↦ ?_⟩
  let X := twoSidedLinearProcess ψ ε
  let XN := truncProc N ψ ε P
  let RN := remProc N ψ ε P
  let M (m : Fin (k + 1) → Bool) := prodMeanEst (T := T) (truncMixture N ψ ε P m) g
  have hεLp1 : MemLp (ε 0) 1 P :=
    hεLp.mono_exponent (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))
  have hXN_lp : ∀ t, MemLp (XN t) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P := fun t ↦
    memLp_twoSidedLinearProcess (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))
      (isTwoSidedIID_truncInnov hε N) (memLp_truncInnov hεLp.aestronglyMeasurable N _) hψ t
  have hRN_lp : ∀ t, MemLp (RN t) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P := fun t ↦
    memLp_twoSidedLinearProcess (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))
      (isTwoSidedIID_truncRem hε N) (memLp_truncRem hεLp N) hψ t
  have hX_lp : ∀ t, MemLp (X t) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P := fun t ↦
    memLp_twoSidedLinearProcess (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))) hε hεLp hψ t
  have hM_lp (m : Fin (k + 1) → Bool) : MemLp (M m) 2 P :=
    memLp_prodMeanEst (r := 2) (by omega)
      (fun j t ↦ by dsimp only [truncMixture]; split_ifs; exacts [hRN_lp t, hXN_lp t]) g
  have hD_ae := polyspectralMeanEst_sub_truncProc_ae (T := T) hψ hε hεLp1 g (N := N)
  let D := fun ω ↦ polyspectralMeanEst T X g ω - polyspectralMeanEst T XN g ω
  have hD_lp : MemLp D 2 P :=
    (memLp_polyspectralMeanEst (r := 2) (by omega) hX_lp T g).sub
      (memLp_polyspectralMeanEst (r := 2) (by omega) hXN_lp T g)
  have hD_int_eq : ∫ ω, D ω ∂P = ∑ m ∈ masks, ∫ ω, M m ω ∂P :=
    (integral_congr_ae hD_ae).trans
      (integral_finsetSum _ fun m _ ↦ (hM_lp m).integrable one_le_two)
  have hD_sub_ae : (fun ω ↦ D ω - ∫ ω', D ω' ∂P) =ᵐ[P]
      fun ω ↦ ∑ m ∈ masks, (M m ω - ∫ ω', M m ω' ∂P) := by
    filter_upwards [hD_ae] with ω hω
    change polyspectralMeanEst T X g ω - polyspectralMeanEst T XN g ω - ∫ ω', D ω' ∂P = _
    rw [hω, hD_int_eq, sum_sub_distrib]
  have hvar_sum : ∫ ω, ‖D ω - ∫ ω', D ω' ∂P‖ ^ 2 ∂P ≤
      (masks.card : ℝ) * ∑ m ∈ masks, ∫ ω, ‖M m ω - ∫ ω', M m ω' ∂P‖ ^ 2 ∂P := by
    have hintL : Integrable (fun ω ↦ ‖D ω - ∫ ω', D ω' ∂P‖ ^ 2) P :=
      (hD_lp.sub (memLp_const _)).integrable_norm_pow (p := 2) (by norm_num)
    have hintM (m : Fin (k + 1) → Bool) :
        Integrable (fun ω ↦ ‖M m ω - ∫ ω', M m ω' ∂P‖ ^ 2) P :=
      ((hM_lp m).sub (memLp_const _)).integrable_norm_pow (p := 2) (by norm_num)
    have hintR : Integrable (fun ω ↦ (masks.card : ℝ) * ∑ m ∈ masks,
        ‖M m ω - ∫ ω', M m ω' ∂P‖ ^ 2) P :=
      (integrable_finsetSum _ fun m _ ↦ hintM m).const_mul _
    refine (integral_mono_ae hintL hintR (hD_sub_ae.mono fun ω hω ↦ ?_)).trans_eq ?_
    · change ‖D ω - ∫ ω', D ω' ∂P‖ ^ 2 ≤
        (masks.card : ℝ) * ∑ m ∈ masks, ‖M m ω - ∫ ω', M m ω' ∂P‖ ^ 2
      dsimp only at hω; rw [hω]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq masks (fun _ ↦ (1 : ℝ))
        (fun m ↦ ‖M m ω - ∫ ω', M m ω' ∂P‖)
      simp only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs
    · rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hintM m]
  have hvar_cjc (m : Fin (k + 1) → Bool) :
      ∫ ω, ‖M m ω - ∫ ω', M m ω' ∂P‖ ^ 2 ∂P =
        ‖complexJointCumulant Finset.univ ![M m, fun ω ↦ conj (M m ω)] P‖ :=
    variance_eq_norm_complexJointCumulant (hM_lp m)
  have hmask_bd (m : Fin (k + 1) → Bool) (hm : m ∈ masks) :
      (T : ℝ) * ‖complexJointCumulant Finset.univ ![M m, fun ω ↦ conj (M m ω)] P‖ ≤
        (2 * Real.pi) ^ (2 * k) * torusNormSup g ^ 2 *
          (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
            (∑ ν ∈ truncIndecGE2 k,
              ((Finset.univ : Finset (Finset ν.parts)).card : ℝ) * truncBlockConst ψ ν) *
              (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 := by
    have hj0 : ∃ j₀ : Fin (k + 1), m j₀ = true := by
      by_contra hall; push Not at hall
      exact (mem_erase.mp hm).1 (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
    obtain ⟨j₀, hj0⟩ := hj0
    exact mask_cumulant_mul_T_le hT hψ1 hε hmean hεLp hb hj0
  let B₀ : ℝ := (2 * Real.pi) ^ (2 * k) * torusNormSup g ^ 2 *
    (3 * (eLpNorm (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal) ^ (2 * k) *
      (∑ ν ∈ truncIndecGE2 k,
        ((Finset.univ : Finset (Finset ν.parts)).card : ℝ) * truncBlockConst ψ ν) *
        (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2
  calc (T : ℝ) * ∫ ω, ‖D ω - ∫ ω', D ω' ∂P‖ ^ 2 ∂P
      ≤ (T : ℝ) * ((masks.card : ℝ) * ∑ m ∈ masks, ∫ ω, ‖M m ω - ∫ ω', M m ω' ∂P‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hvar_sum (Nat.cast_nonneg T)
    _ = (masks.card : ℝ) * ∑ m ∈ masks,
          (T : ℝ) * ‖complexJointCumulant Finset.univ ![M m, fun ω ↦ conj (M m ω)] P‖ := by
        rw [mul_left_comm, Finset.mul_sum]
        refine congrArg ((masks.card : ℝ) * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [hvar_cjc]
    _ ≤ (masks.card : ℝ) * ∑ _m ∈ masks, B₀ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun m hm ↦ hmask_bd m hm) (Nat.cast_nonneg _)
    _ = C₀ * (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 := by
        rw [sum_const, nsmul_eq_mul]; dsimp only [C₀, B₀]; ring

end TruncationDifferenceApprox

end Papers.arxiv_2410_15187
