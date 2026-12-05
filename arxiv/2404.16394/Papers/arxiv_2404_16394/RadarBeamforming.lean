module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, "STAR-RIS-Assisted Communication Radar Coexistence: Analysis
   and Optimization", arXiv:2404.16394 (v1), https://arxiv.org/abs/2404.16394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16394.RadarCombiner

/-!
# Optimal Radar Transmit Beamforming, Power-Budget Asymptotics, and Algorithm 2

Formalization of `(\mathcal{P}4)`–`(\mathcal{P}5)` optimal radar transmit beamforming
(Proposition 2 Part B, Remark 2, Appendix E), power-budget monotonicity and zero-interference
asymptotics (Proposition 3), and the joint alternating-optimization step (Algorithm 2) of
Papazafeiropoulos, Kourtessis, and Chatzinotas (`arXiv:2404.16394v1`).

## Main declarations

- `optRadarBeamformerPSD`, `dotProduct_optRadarBeamformerPSD`, `radarInterfTerm_min_of_kkt`,
  `radarInterfTerm_optRadarBeamformerPSD_le`: general Hermitian PSD KKT global optimality.
- `gramSchmidtOrthVec`, `dotProduct_gramSchmidtOrthVec_eq_zero`, `vecNormSq_gramSchmidtOrthVec`,
  `twoSubspace_decomp_vecMulVec`, `optRadarEta1`, `optRadarEta2`, `optRadarBeamformerRankOne`,
  `radarInterfTerm_optRadarBeamformerRankOne_le`, `quadForm_optRadarBeamformerRankOne`,
  `vecNormSq_optRadarBeamformerRankOne`, `quadForm_optRadarBeamformerRankOne_mono_lam`,
  `power_optRadarBeamformerRankOne_anti_lam`: rank-one two-subspace solution (Appendix E).
- `sInf_radarInterfTerm_anti_pMax`, `sSup_sumSE_mono_pMax`,
  `exists_zero_radarInterfTerm_of_nullspace`, `forall_nullspace_of_zero_radarInterfTerm`,
  `exists_zero_radarInterfTerm_rankOne`, `radarInterfTerm_pos_of_posDef`: Proposition 3
  power-budget monotonicity and zero-interference regime.
- `jointAlternatingStep_sumSE_ge`, `jointAlternatingStep_optRadarPSD_sumSE_ge`: Algorithm 2
  joint alternating-optimization feasibility and monotonicity.

## Source correspondence

- Section IV.B (`\label{ProblemFormulation3}`): Proposition 2 (`\label{Proposition1}`),
  Remark 2, Proposition 3 (`\label{Proposition2}`, `\label{maxsinr1}`), and Algorithm 2
  (`\label{Algoa3}`).
- Appendix D (`\label{Prop1}`), Appendix E (`\label{Prop2}`): `\label{uvector}`,
  `\label{Maximization6}`, `\label{Maximization7}`.
-/

public section

namespace Papers.arxiv_2404_16394

open scoped Matrix ComplexOrder MatrixOrder BigOperators

noncomputable section

/-! ### Section IV.B & Appendix D: Proposition 2 Part B — General PSD Optimal Beamformer -/

/-- General Hermitian PSD optimal radar transmit beamformer solving `(\mathcal{P}4)` for
`0 < λ`, normalized so `\mathbf{a}_z^{\mathsf{T}}\bar{\mathbf{u}}_z^\star =
\sqrt{\bar{\gamma}_z}`. -/
def optRadarBeamformerPSD {Q : ℕ} (R : Matrix (Fin Q) (Fin Q) ℂ) (lamStar : ℝ)
    (az : Fin Q → ℂ) (γBarz : ℝ) : Fin Q → ℂ :=
  ((Real.sqrt γBarz /
      (star (star az) ⬝ᵥ ((R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ))⁻¹ *ᵥ
        star az)).re : ℝ) : ℂ) •
    ((R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ))⁻¹ *ᵥ star az)
theorem optRadarBeamformerPSD_def {Q : ℕ} (R : Matrix (Fin Q) (Fin Q) ℂ) (lamStar : ℝ)
    (az : Fin Q → ℂ) (γBarz : ℝ) :
    optRadarBeamformerPSD R lamStar az γBarz =
      ((Real.sqrt γBarz /
        (star (star az) ⬝ᵥ ((R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ))⁻¹ *ᵥ
          star az)).re : ℝ) : ℂ) •
      ((R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ))⁻¹ *ᵥ star az) := by rfl

/-- Target-direction array gain of `optRadarBeamformerPSD` equals `\sqrt{\bar{\gamma}_z}`. -/
theorem dotProduct_optRadarBeamformerPSD {Q : ℕ} {R : Matrix (Fin Q) (Fin Q) ℂ}
    (hR : R.PosSemidef) {lamStar : ℝ} (hlam : 0 < lamStar) {az : Fin Q → ℂ} (ha : az ≠ 0)
    (γBarz : ℝ) :
    az ⬝ᵥ optRadarBeamformerPSD R lamStar az γBarz = (Real.sqrt γBarz : ℂ) := by
  let M : Matrix (Fin Q) (Fin Q) ℂ := R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ)
  have hM : M.PosDef := by
    change (R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ)).PosDef
    rw [add_comm]
    exact ((Matrix.PosDef.one (n := Fin Q) (R := ℂ)).smul
      (Complex.pos_iff.mpr ⟨hlam, rfl⟩)).add_posSemidef hR
  set q : ℝ := (star (star az) ⬝ᵥ (M⁻¹ *ᵥ star az)).re
  have hq : 0 < q := quadForm_pos_of_posDef hM.inv (star_ne_zero.mpr ha)
  have hqa := quadForm_eq_ofReal_re_of_posSemidef hM.inv.posSemidef (star az)
  conv_lhs at hqa => rw [star_star]
  change az ⬝ᵥ (M⁻¹ *ᵥ star az) = (q : ℂ) at hqa
  rw [optRadarBeamformerPSD_def, dotProduct_smul, smul_eq_mul]
  change (((Real.sqrt γBarz / q : ℝ) : ℂ)) * (az ⬝ᵥ (M⁻¹ *ᵥ star az)) = _
  rw [hqa]; push_cast; field_simp [(Complex.ofReal_ne_zero.mpr hq.ne')]

/-- **General KKT global optimality for `(\mathcal{P}4)`**: any `(uStar, lamStar)` satisfying
`0 ≤ lamStar`, tight gain `a z ⬝ᵥ uStar z = √(γBar z)`, stationarity `(R + lamStar • 1) *ᵥ
uStar z = cz z • star (a z)` (`0 ≤ cz z`), and complementary slackness globally minimizes
`radarInterfTerm · R` over all `(\mathcal{P}4)`-feasible beamformers. -/
theorem radarInterfTerm_min_of_kkt {Z Q : ℕ} {R : Matrix (Fin Q) (Fin Q) ℂ} (hR : R.PosSemidef)
    {γBar : Fin Z → ℝ} {pMax lamStar : ℝ} (hlam : 0 ≤ lamStar)
    {a uStar : Fin Z → Fin Q → ℂ} {cz : Fin Z → ℝ} (hc : ∀ z, 0 ≤ cz z)
    (hgain : ∀ z, a z ⬝ᵥ uStar z = (Real.sqrt (γBar z) : ℂ))
    (hstat : ∀ z, (R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ)) *ᵥ uStar z =
      (cz z : ℂ) • star (a z))
    (hslack : lamStar * ((∑ z : Fin Z, vecNormSq (uStar z)) - pMax) = 0)
    {uBar : Fin Z → Fin Q → ℂ} (hFeas : IsFeasibleP4 γBar pMax a uBar) :
    radarInterfTerm uStar R ≤ radarInterfTerm uBar R := by
  have hFeas' := isFeasibleP4_iff.mp hFeas
  set M : Matrix (Fin Q) (Fin Q) ℂ := R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ)
  have hM : M.PosSemidef := hR.add ((Matrix.PosSemidef.one (n := Fin Q) (R := ℂ)).smul
    (Complex.nonneg_iff.mpr ⟨hlam, rfl⟩))
  have hMquad : ∀ x : Fin Q → ℂ,
      (star x ⬝ᵥ (M *ᵥ x)).re = (star x ⬝ᵥ (R *ᵥ x)).re + lamStar * vecNormSq x := fun x ↦ by
    rw [show M = R + (lamStar : ℂ) • 1 from rfl, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← ofReal_vecNormSq x,
      ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have hz_le : ∀ z : Fin Z, (star (uStar z) ⬝ᵥ (M *ᵥ uStar z)).re ≤
      (star (uBar z) ⬝ᵥ (M *ᵥ uBar z)).re := fun z ↦ by
    set w : ℂ := a z ⬝ᵥ uBar z
    set φ : ℂ := if w = 0 then 1 else star w / (‖w‖ : ℂ)
    have hφ_norm : ‖φ‖ = 1 := by by_cases hw : w = 0 <;> simp [φ, hw]
    have hφ_mul : φ * w = (‖w‖ : ℂ) := by
      by_cases hw : w = 0
      · simp [φ, hw]
      · have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
        have hww : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [φ, hw, ↓reduceIte]
        rw [div_mul_eq_mul_div, hww, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hnw]
    have hφ_quad : (star (φ • uBar z) ⬝ᵥ (M *ᵥ (φ • uBar z))).re =
        (star (uBar z) ⬝ᵥ (M *ᵥ uBar z)).re := by
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc]
      have hφ2 : star φ * φ = 1 := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ_norm]
        norm_num
      rw [hφ2, one_mul]
    have h0 := quadForm_re_nonneg_of_posSemidef hM (φ • uBar z - uStar z)
    have hstar_dp : ∀ x : Fin Q → ℂ, star x ⬝ᵥ star (a z) = star (a z ⬝ᵥ x) := fun x ↦ by
      simp [dotProduct, mul_comm]
    have hu0M : star (uStar z) ⬝ᵥ (M *ᵥ uStar z) = ((cz z * Real.sqrt (γBar z) : ℝ) : ℂ) := by
      rw [hstat z, dotProduct_smul, smul_eq_mul, hstar_dp, hgain z, RCLike.star_def,
        Complex.conj_ofReal, Complex.ofReal_mul]
    have hcross1 : star (φ • uBar z) ⬝ᵥ (M *ᵥ uStar z) = ((cz z * ‖w‖ : ℝ) : ℂ) := by
      rw [hstat z, dotProduct_smul, smul_eq_mul, hstar_dp, dotProduct_smul, smul_eq_mul,
        hφ_mul, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    have hcross2 : star (uStar z) ⬝ᵥ (M *ᵥ (φ • uBar z)) = ((cz z * ‖w‖ : ℝ) : ℂ) := by
      rw [hermitian_dotProduct_mulVec_symm hM.isHermitian, hcross1, RCLike.star_def,
        Complex.conj_ofReal]
    have hexp : (star (φ • uBar z - uStar z) ⬝ᵥ (M *ᵥ (φ • uBar z - uStar z))).re =
        (star (uBar z) ⬝ᵥ (M *ᵥ uBar z)).re - cz z * Real.sqrt (γBar z) -
          2 * cz z * (‖w‖ - Real.sqrt (γBar z)) := by
      rw [Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hcross1, hcross2, hu0M]
      simp only [Complex.sub_re, Complex.ofReal_re, hφ_quad]; ring
    have hsqrt_le : Real.sqrt (γBar z) ≤ ‖w‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg w, hFeas'.1 z⟩
    have hu0_re : (star (uStar z) ⬝ᵥ (M *ᵥ uStar z)).re = cz z * Real.sqrt (γBar z) := by
      rw [hu0M, Complex.ofReal_re]
    rw [hexp] at h0; nlinarith [hc z, hsqrt_le, h0, hu0_re]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ hz_le z
  simp only [hMquad, Finset.sum_add_distrib, ← Finset.mul_sum, ← radarInterfTerm_def] at hsum
  have hp : lamStar * ((∑ z : Fin Z, vecNormSq (uBar z)) - pMax) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hFeas'.2)
  linarith

/-- Specialization of `radarInterfTerm_min_of_kkt` to `optRadarBeamformerPSD` (`0 < lamStar`). -/
theorem radarInterfTerm_optRadarBeamformerPSD_le {Z Q : ℕ} {R : Matrix (Fin Q) (Fin Q) ℂ}
    (hR : R.PosSemidef) {γBar : Fin Z → ℝ} {pMax lamStar : ℝ} (hlam : 0 < lamStar)
    {a : Fin Z → Fin Q → ℂ} (ha : ∀ z, a z ≠ 0)
    (hslack : lamStar *
      ((∑ z : Fin Z, vecNormSq (optRadarBeamformerPSD R lamStar (a z) (γBar z))) - pMax) = 0)
    {uBar : Fin Z → Fin Q → ℂ} (hFeas : IsFeasibleP4 γBar pMax a uBar) :
    radarInterfTerm (fun z ↦ optRadarBeamformerPSD R lamStar (a z) (γBar z)) R ≤
      radarInterfTerm uBar R := by
  let M : Matrix (Fin Q) (Fin Q) ℂ := R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ)
  have hM : M.PosDef := by
    change (R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ)).PosDef; rw [add_comm]
    exact ((Matrix.PosDef.one (n := Fin Q) (R := ℂ)).smul
      (Complex.pos_iff.mpr ⟨hlam, rfl⟩)).add_posSemidef hR
  let q : Fin Z → ℝ := fun z ↦ (star (star (a z)) ⬝ᵥ (M⁻¹ *ᵥ star (a z))).re
  have hq : ∀ z, 0 < q z := fun z ↦ quadForm_pos_of_posDef hM.inv (star_ne_zero.mpr (ha z))
  refine radarInterfTerm_min_of_kkt hR hlam.le (cz := fun z ↦ Real.sqrt (γBar z) / q z)
    (fun z ↦ div_nonneg (Real.sqrt_nonneg _) (hq z).le)
    (fun z ↦ dotProduct_optRadarBeamformerPSD hR hlam (ha z) (γBar z)) (fun z ↦ ?_) hslack hFeas
  rw [optRadarBeamformerPSD_def]
  exact (Matrix.mulVec_smul M _ (M⁻¹ *ᵥ star (a z))).trans
    (congr_arg _ (mul_inv_mulVec_of_posDef hM (star (a z))))

/-! ### Two-Subspace Gram–Schmidt Decomposition and Rank-One Closed Form (Remark 2, Appendix E) -/

/-- Gram–Schmidt unit vector `\mathbf{e}_z` orthogonal to `\mathbf{a}_z^*` spanning the
two-ray subspace with `\mathbf{g}` (returning `0` in the collinear boundary case). -/
def gramSchmidtOrthVec {Q : ℕ} (az g : Fin Q → ℂ) : Fin Q → ℂ :=
  let v := g - (az ⬝ᵥ g) • star az
  if vecNormSq v = 0 then 0 else ((1 / Real.sqrt (vecNormSq v) : ℝ) : ℂ) • v
theorem gramSchmidtOrthVec_def {Q : ℕ} (az g : Fin Q → ℂ) :
    gramSchmidtOrthVec az g =
      let v := g - (az ⬝ᵥ g) • star az
      if vecNormSq v = 0 then 0 else ((1 / Real.sqrt (vecNormSq v) : ℝ) : ℂ) • v := by rfl

/-- For `vecNormSq az = 1`, `gramSchmidtOrthVec az g` is orthogonal to `star az`. -/
theorem dotProduct_gramSchmidtOrthVec_eq_zero {Q : ℕ} {az : Fin Q → ℂ} (haz : vecNormSq az = 1)
    (g : Fin Q → ℂ) : az ⬝ᵥ gramSchmidtOrthVec az g = 0 := by
  rw [gramSchmidtOrthVec_def]; dsimp only
  split_ifs
  · simp
  · have haa : az ⬝ᵥ star az = 1 := by
      simpa [star_star, vecNormSq_star, haz] using (ofReal_vecNormSq (star az)).symm
    simp [dotProduct_sub, dotProduct_smul, smul_eq_mul, haa]

/-- When `g - (az ⬝ᵥ g) • star az ≠ 0`, `gramSchmidtOrthVec az g` has unit norm. -/
theorem vecNormSq_gramSchmidtOrthVec {Q : ℕ} (az g : Fin Q → ℂ)
    (hv : g - (az ⬝ᵥ g) • star az ≠ 0) : vecNormSq (gramSchmidtOrthVec az g) = 1 := by
  have hvn : vecNormSq (g - (az ⬝ᵥ g) • star az) ≠ 0 := mt vecNormSq_eq_zero_iff.mp hv
  have hvpos : 0 < vecNormSq (g - (az ⬝ᵥ g) • star az) :=
    lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm hvn)
  rw [gramSchmidtOrthVec_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hvn), vecNormSq_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt hvpos.le,
    one_div_mul_cancel hvn]

private theorem decomp_gramSchmidtOrthVec {Q : ℕ} (az g : Fin Q → ℂ) :
    g = (az ⬝ᵥ g) • star az + ((Real.sqrt (vecNormSq (g - (az ⬝ᵥ g) • star az)) : ℝ) : ℂ) •
      gramSchmidtOrthVec az g := by
  set v := g - (az ⬝ᵥ g) • star az
  rw [gramSchmidtOrthVec_def]; dsimp only; split_ifs with h0
  · simp only [smul_zero, add_zero]; exact eq_of_sub_eq_zero (vecNormSq_eq_zero_iff.mp h0)
  · have hvpos : 0 < vecNormSq v := lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm h0)
    rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel (Real.sqrt_pos.mpr hvpos).ne',
      Complex.ofReal_one, one_smul, add_sub_cancel]

/-- **Two-subspace orthogonal decomposition (`\mathcal{P}5` reduction)**: for `uBarz =
η₁ • star az + η₂ • ez + rz` with `rz` orthogonal to `star az` and `ez = gramSchmidtOrthVec
az g`, `rz` adds `vecNormSq rz` to transmit power while leaving radar gain `az ⬝ᵥ uBarz = η₁`
and rank-one UE interference unchanged. -/
theorem twoSubspace_decomp_vecMulVec {Q : ℕ} {az : Fin Q → ℂ} (haz : vecNormSq az = 1)
    (g rz : Fin Q → ℂ) (η₁ η₂ : ℂ)
    (hr₁ : star (star az) ⬝ᵥ rz = 0) (hr₂ : star (gramSchmidtOrthVec az g) ⬝ᵥ rz = 0) :
    let ez := gramSchmidtOrthVec az g
    let u₀ := η₁ • star az + η₂ • ez
    az ⬝ᵥ (u₀ + rz) = η₁ ∧
      vecNormSq (u₀ + rz) = ‖η₁‖ ^ 2 + ‖η₂‖ ^ 2 * vecNormSq ez + vecNormSq rz ∧
      (star (u₀ + rz) ⬝ᵥ (Matrix.vecMulVec g (star g) *ᵥ (u₀ + rz))).re =
        (star u₀ ⬝ᵥ (Matrix.vecMulVec g (star g) *ᵥ u₀)).re := by
  dsimp only; set ez := gramSchmidtOrthVec az g; set u₀ := η₁ • star az + η₂ • ez
  have hae : az ⬝ᵥ ez = 0 := dotProduct_gramSchmidtOrthVec_eq_zero haz g
  have hraz : az ⬝ᵥ rz = 0 := by simpa only [star_star] using hr₁
  have haa : az ⬝ᵥ star az = 1 := by
    simpa [star_star, vecNormSq_star, haz] using (ofReal_vecNormSq (star az)).symm
  have hgain : az ⬝ᵥ (u₀ + rz) = η₁ := by
    simp [u₀, dotProduct_add, dotProduct_smul, haa, hae, hraz]
  have hu₀r : star u₀ ⬝ᵥ rz = 0 := by
    rw [show u₀ = η₁ • star az + η₂ • ez from rfl, star_add, star_smul, star_smul,
      add_dotProduct, smul_dotProduct, smul_dotProduct, hr₁, hr₂]; simp
  have hru₀ : star rz ⬝ᵥ u₀ = 0 := by rw [← star_dotProduct_swap u₀ rz, hu₀r, star_zero]
  have he_az : star ez ⬝ᵥ star az = 0 := by
    rw [← star_dotProduct_swap (star az) ez]; simpa [star_star] using congr_arg star hae
  have hnorm : vecNormSq (u₀ + rz) = ‖η₁‖ ^ 2 + ‖η₂‖ ^ 2 * vecNormSq ez + vecNormSq rz := by
    apply Complex.ofReal_injective; rw [ofReal_vecNormSq]
    simp only [star_add, add_dotProduct, dotProduct_add, hu₀r, hru₀, add_zero, zero_add,
      ← ofReal_vecNormSq rz]
    simp only [u₀, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, star_star, haa, hae, he_az, mul_zero, add_zero, zero_add,
      mul_one, ← ofReal_vecNormSq ez]
    have h1 : η₁ * star η₁ = ((‖η₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : η₂ * star η₂ = ((‖η₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, ← mul_assoc η₂ (star η₂), h2]; push_cast; ring
  have hgr : star g ⬝ᵥ rz = 0 := by
    conv_lhs => rw [decomp_gramSchmidtOrthVec az g]
    rw [star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
      hr₁, hr₂]; simp
  have hquad : (star (u₀ + rz) ⬝ᵥ (Matrix.vecMulVec g (star g) *ᵥ (u₀ + rz))).re =
      (star u₀ ⬝ᵥ (Matrix.vecMulVec g (star g) *ᵥ u₀)).re := by
    have hrg : star rz ⬝ᵥ g = 0 := by rw [← star_dotProduct_swap g rz, hgr, star_zero]
    simp [vecMulVec_mulVec_eq, dotProduct_add, star_add, add_dotProduct, dotProduct_smul,
      hgr, hrg]
  exact ⟨hgain, hnorm, hquad⟩

/-- Optimal `(\mathcal{P}5)` first coordinate `\eta_{z,1}^\star = \sqrt{\bar{\gamma}_z^r}`. -/
def optRadarEta1 (γBarz : ℝ) : ℂ := (Real.sqrt γBarz : ℂ)
theorem optRadarEta1_def (γBarz : ℝ) : optRadarEta1 γBarz = (Real.sqrt γBarz : ℂ) := by rfl

/-- Optimal `(\mathcal{P}5)` second coordinate
`\eta_{z,2}^\star = - (\mathbf{e}_z^{\mathsf{H}}\mathbf{R}\mathbf{a}_z^*) /
(\mathbf{e}_z^{\mathsf{H}}\mathbf{R}\mathbf{e}_z + \bar{\lambda}^\star) \sqrt{\bar{\gamma}_z^r}`
(repairing the cross-term numerator from `-\mathbf{a}_z^{\mathsf{T}}\mathbf{R}\mathbf{a}_z^*`). -/
def optRadarEta2 {Q : ℕ} (R : Matrix (Fin Q) (Fin Q) ℂ) (az ez : Fin Q → ℂ)
    (γBarz lamStar : ℝ) : ℂ :=
  if (star ez ⬝ᵥ (R *ᵥ ez)).re = 0 then 0
  else -(star ez ⬝ᵥ (R *ᵥ star az)) /
    (((star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar : ℝ) : ℂ) * (Real.sqrt γBarz : ℂ)
theorem optRadarEta2_def {Q : ℕ} (R : Matrix (Fin Q) (Fin Q) ℂ) (az ez : Fin Q → ℂ)
    (γBarz lamStar : ℝ) :
    optRadarEta2 R az ez γBarz lamStar =
      if (star ez ⬝ᵥ (R *ᵥ ez)).re = 0 then 0
      else -(star ez ⬝ᵥ (R *ᵥ star az)) /
        (((star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar : ℝ) : ℂ) * (Real.sqrt γBarz : ℂ) := by rfl

/-- Closed-form two-subspace beamformer
`\bar{\mathbf{u}}_z^\star = \eta_{z,1}^\star \mathbf{a}_z^* + \eta_{z,2}^\star \mathbf{e}_z`. -/
def optRadarBeamformerRankOne {Q : ℕ} (R : Matrix (Fin Q) (Fin Q) ℂ) (az ez : Fin Q → ℂ)
    (γBarz lamStar : ℝ) : Fin Q → ℂ :=
  optRadarEta1 γBarz • star az + optRadarEta2 R az ez γBarz lamStar • ez
theorem optRadarBeamformerRankOne_def {Q : ℕ} (R : Matrix (Fin Q) (Fin Q) ℂ) (az ez : Fin Q → ℂ)
    (γBarz lamStar : ℝ) :
    optRadarBeamformerRankOne R az ez γBarz lamStar =
      optRadarEta1 γBarz • star az + optRadarEta2 R az ez γBarz lamStar • ez := by rfl

private theorem rankOne_gramSchmidt_identities {Q : ℕ} {az : Fin Q → ℂ} (haz : vecNormSq az = 1)
    (g : Fin Q → ℂ) :
    let R := Matrix.vecMulVec g (star g); let ez := gramSchmidtOrthVec az g
    let v := g - (az ⬝ᵥ g) • star az; let β := Real.sqrt (vecNormSq v)
    (az ⬝ᵥ (R *ᵥ star az)).re = ‖az ⬝ᵥ g‖ ^ 2 ∧ (star ez ⬝ᵥ (R *ᵥ ez)).re = vecNormSq v ∧
      star ez ⬝ᵥ (R *ᵥ star az) = (β : ℂ) * star (az ⬝ᵥ g) ∧
      star g ⬝ᵥ star az = star (az ⬝ᵥ g) ∧ star g ⬝ᵥ ez = (β : ℂ) := by
  dsimp only; set ez := gramSchmidtOrthVec az g; set v := g - (az ⬝ᵥ g) • star az
  set β := Real.sqrt (vecNormSq v)
  have hae : star (star az) ⬝ᵥ ez = 0 := by
    simpa [star_star] using dotProduct_gramSchmidtOrthVec_eq_zero haz g
  have hga : star g ⬝ᵥ star az = star (az ⬝ᵥ g) := by simp [dotProduct, mul_comm]
  have hge : star g ⬝ᵥ ez = (β : ℂ) := by
    conv_lhs => rw [decomp_gramSchmidtOrthVec az g]
    by_cases hv0 : vecNormSq v = 0
    · simp [β, hv0, ez, gramSchmidtOrthVec_def, v]
    · have he1 : vecNormSq ez = 1 :=
        vecNormSq_gramSchmidtOrthVec az g (mt vecNormSq_eq_zero_iff.mpr hv0)
      have hee : star ez ⬝ᵥ ez = 1 := by simpa [he1] using (ofReal_vecNormSq ez).symm
      rw [star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct, hae,
        hee, RCLike.star_def, Complex.conj_ofReal]
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one]; rfl
  have hRaa : (az ⬝ᵥ (Matrix.vecMulVec g (star g) *ᵥ star az)).re = ‖az ⬝ᵥ g‖ ^ 2 := by
    rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, hga, mul_comm, RCLike.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have heg : star ez ⬝ᵥ g = (β : ℂ) := by
    rw [← star_dotProduct_swap g ez, hge, RCLike.star_def, Complex.conj_ofReal]
  have hRee : (star ez ⬝ᵥ (Matrix.vecMulVec g (star g) *ᵥ ez)).re = vecNormSq v := by
    rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, hge, heg, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← sq, Real.sq_sqrt (vecNormSq_nonneg v)]
  have hRea : star ez ⬝ᵥ (Matrix.vecMulVec g (star g) *ᵥ star az) = (β : ℂ) * star (az ⬝ᵥ g) := by
    rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, hga, heg, mul_comm]
  exact ⟨hRaa, hRee, hRea, hga, hge⟩

/-- **Global `(\mathcal{P}4)` optimality of `optRadarBeamformerRankOne`**: for rank-one
`R = vecMulVec g (star g)` (`vecNormSq (a z) = 1`), `0 ≤ lamStar`, and complementary slackness,
`optRadarBeamformerRankOne` globally minimizes `radarInterfTerm · R` over all
`(\mathcal{P}4)`-feasible beamformers `uBar : Fin Z → Fin Q → ℂ`. -/
theorem radarInterfTerm_optRadarBeamformerRankOne_le {Z Q : ℕ} (g : Fin Q → ℂ)
    {pMax lamStar : ℝ} (hlam : 0 ≤ lamStar) {γBar : Fin Z → ℝ}
    {a : Fin Z → Fin Q → ℂ} (ha : ∀ z, vecNormSq (a z) = 1)
    (hslack : lamStar * ((∑ z : Fin Z, vecNormSq (optRadarBeamformerRankOne
      (Matrix.vecMulVec g (star g)) (a z) (gramSchmidtOrthVec (a z) g) (γBar z) lamStar)) -
      pMax) = 0)
    {uBar : Fin Z → Fin Q → ℂ} (hFeas : IsFeasibleP4 γBar pMax a uBar) :
    radarInterfTerm (fun z ↦ optRadarBeamformerRankOne (Matrix.vecMulVec g (star g))
      (a z) (gramSchmidtOrthVec (a z) g) (γBar z) lamStar) (Matrix.vecMulVec g (star g)) ≤
      radarInterfTerm uBar (Matrix.vecMulVec g (star g)) := by
  let R := Matrix.vecMulVec g (star g)
  let ez : Fin Z → Fin Q → ℂ := fun z ↦ gramSchmidtOrthVec (a z) g
  let cz : Fin Z → ℝ := fun z ↦
    if (star (ez z) ⬝ᵥ (R *ᵥ ez z)).re = 0 then Real.sqrt (γBar z) * (‖a z ⬝ᵥ g‖ ^ 2 + lamStar)
    else Real.sqrt (γBar z) * (lamStar +
      ‖a z ⬝ᵥ g‖ ^ 2 * lamStar / ((star (ez z) ⬝ᵥ (R *ᵥ ez z)).re + lamStar))
  have hc : ∀ z, 0 ≤ cz z := fun z ↦ by
    dsimp only [cz]; split_ifs with h0
    · positivity
    · have hpos : 0 < (star (ez z) ⬝ᵥ (R *ᵥ ez z)).re := lt_of_le_of_ne
        (quadForm_re_nonneg_of_posSemidef (Matrix.posSemidef_vecMulVec_self_star g) (ez z))
        (Ne.symm h0)
      positivity
  refine radarInterfTerm_min_of_kkt (Matrix.posSemidef_vecMulVec_self_star g) hlam hc
    (fun z ↦ ?_) (fun z ↦ ?_) hslack hFeas
  · rw [optRadarBeamformerRankOne_def, optRadarEta1_def, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_gramSchmidtOrthVec_eq_zero (ha z) g]
    have haa : a z ⬝ᵥ star (a z) = 1 := by
      simpa [star_star, vecNormSq_star, ha z] using (ofReal_vecNormSq (star (a z))).symm
    simp [haa]
  · obtain ⟨_, hRee, hRea, hga, hge⟩ := rankOne_gramSchmidt_identities (ha z) g
    let α : ℂ := a z ⬝ᵥ g
    let d : ℝ := (star (ez z) ⬝ᵥ (R *ᵥ ez z)).re
    let v := g - α • star (a z)
    let β := Real.sqrt (vecNormSq v)
    have hg_dec : g = α • star (a z) + (β : ℂ) • ez z := decomp_gramSchmidtOrthVec (a z) g
    have hnorm2 : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [cz]
    split_ifs with h0
    · have hv0 : vecNormSq v = 0 := by rw [← hRee]; exact h0
      have hg0 : g = α • star (a z) := by simpa [β, hv0] using hg_dec
      rw [optRadarBeamformerRankOne_def, optRadarEta1_def, optRadarEta2_def,
        ite_eq_left_iff.mpr (fun hne ↦ absurd h0 hne), zero_smul, add_zero, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_eq, dotProduct_smul, hga]
      conv_lhs => enter [1, 2]; rw [hg0]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (Real.sqrt (γBar z) : ℂ) * star (a z ⬝ᵥ g) * (α * star (a z) i) =
          (Real.sqrt (γBar z) : ℂ) * (star α * α) * star (a z) i by dsimp [α]; ring, hnorm2]
      push_cast; dsimp [α]; ring
    · have hd_pos : 0 < d := lt_of_le_of_ne
        (by dsimp only [d, R, ez]; rw [hRee]; exact vecNormSq_nonneg v) (Ne.symm h0)
      have hdenC : ((d + lamStar : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hd_pos hlam).ne'
      have hβ2 : (β : ℂ) * (β : ℂ) = (d : ℂ) := by
        rw [show d = vecNormSq v from hRee, ← Complex.ofReal_mul, ← sq,
          Real.sq_sqrt (vecNormSq_nonneg v)]
      let uStar := optRadarBeamformerRankOne R (a z) (ez z) (γBar z) lamStar
      have huStar : uStar = (Real.sqrt (γBar z) : ℂ) • star (a z) +
          (-((β : ℂ) * star α) / ((d + lamStar : ℝ) : ℂ) * (Real.sqrt (γBar z) : ℂ)) • ez z := by
        rw [show uStar = _ from optRadarBeamformerRankOne_def R (a z) (ez z) (γBar z) lamStar,
          optRadarEta1_def, optRadarEta2_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h0), hRea]
      have hgu : star g ⬝ᵥ uStar =
          star α * (Real.sqrt (γBar z) : ℂ) * (lamStar : ℂ) / ((d + lamStar : ℝ) : ℂ) := by
        rw [huStar, dotProduct_add, dotProduct_smul, dotProduct_smul, hga, hge,
          smul_eq_mul, smul_eq_mul]
        calc (Real.sqrt (γBar z) : ℂ) * star α +
              (-((β : ℂ) * star α) / ((d + lamStar : ℝ) : ℂ) *
                (Real.sqrt (γBar z) : ℂ)) * (β : ℂ)
            = (star α * (Real.sqrt (γBar z) : ℂ) *
                (((d + lamStar : ℝ) : ℂ) - (β : ℂ) * (β : ℂ))) /
                  ((d + lamStar : ℝ) : ℂ) := by field_simp [hdenC]; ring
          _ = _ := by rw [hβ2]; push_cast; ring
      change (R + (lamStar : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ)) *ᵥ uStar =
        ((Real.sqrt (γBar z) * (lamStar + ‖α‖ ^ 2 * lamStar / (d + lamStar)) : ℝ) : ℂ) •
          star (a z)
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_eq, hgu]
      conv_lhs => enter [1, 2]; rw [hg_dec]
      rw [huStar]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hdenR : (d : ℂ) + (lamStar : ℂ) ≠ 0 := by exact_mod_cast hdenC
      have hnorm2' : (‖α‖ : ℂ) ^ 2 = star α * α := by simpa using hnorm2.symm
      push_cast; field_simp [hdenR]; rw [hnorm2']; ring

/-- **Appendix E exact interference identity**: for rank-one `R = vecMulVec g (star g)`,
`vecNormSq az = 1`, `0 ≤ γBarz`, `0 ≤ lamStar`, and `0 < Re(ezᴴ R ez)`, the quadratic
interference of `optRadarBeamformerRankOne` equals
`γBarz * Re(azᵀ R az*) * (1 - Re(ezᴴ R ez) / (Re(ezᴴ R ez) + lamStar))^2`. -/
theorem quadForm_optRadarBeamformerRankOne {Q : ℕ} (g : Fin Q → ℂ) {az : Fin Q → ℂ}
    (haz : vecNormSq az = 1) {γBarz lamStar : ℝ} (hγ : 0 ≤ γBarz) (hlam : 0 ≤ lamStar)
    (hez : 0 < (star (gramSchmidtOrthVec az g) ⬝ᵥ
      (Matrix.vecMulVec g (star g) *ᵥ gramSchmidtOrthVec az g)).re) :
    let R := Matrix.vecMulVec g (star g)
    let ez := gramSchmidtOrthVec az g
    let uStar := optRadarBeamformerRankOne R az ez γBarz lamStar
    (star uStar ⬝ᵥ (R *ᵥ uStar)).re =
      γBarz * (az ⬝ᵥ (R *ᵥ star az)).re *
        (1 - (star ez ⬝ᵥ (R *ᵥ ez)).re / ((star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar)) ^ 2 := by
  dsimp only; set R := Matrix.vecMulVec g (star g); set ez := gramSchmidtOrthVec az g
  set uStar := optRadarBeamformerRankOne R az ez γBarz lamStar
  obtain ⟨hRaa, hRee, hRea, hga, hge⟩ := rankOne_gramSchmidt_identities haz g
  set β := Real.sqrt (vecNormSq (g - (az ⬝ᵥ g) • star az))
  have hβ2 : (β : ℂ) * (β : ℂ) = (((star ez ⬝ᵥ (R *ᵥ ez)).re : ℝ) : ℂ) := by
    rw [hRee, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (vecNormSq_nonneg _)]
  have hden : 0 < (star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar := add_pos_of_pos_of_nonneg hez hlam
  have hgu : star g ⬝ᵥ uStar = star (az ⬝ᵥ g) * (Real.sqrt γBarz : ℂ) *
      (((1 - (star ez ⬝ᵥ (R *ᵥ ez)).re / ((star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar) : ℝ) : ℂ)) := by
    rw [show uStar = _ from optRadarBeamformerRankOne_def R az ez γBarz lamStar,
      optRadarEta1_def, optRadarEta2_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hez.ne'),
      hRea, dotProduct_add, dotProduct_smul, dotProduct_smul, hga, hge, smul_eq_mul, smul_eq_mul]
    have hdenC : (((star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden.ne'
    calc (Real.sqrt γBarz : ℂ) * star (az ⬝ᵥ g) +
          (-((β : ℂ) * star (az ⬝ᵥ g)) / (((star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar : ℝ) : ℂ) *
            (Real.sqrt γBarz : ℂ)) * (β : ℂ)
        = star (az ⬝ᵥ g) * (Real.sqrt γBarz : ℂ) *
            (1 - ((β : ℂ) * (β : ℂ)) / (((star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar : ℝ) : ℂ)) := by
          field_simp [hdenC]; ring
      _ = _ := by rw [hβ2]; push_cast; rfl
  have hquad : (star uStar ⬝ᵥ (R *ᵥ uStar)).re = ‖star g ⬝ᵥ uStar‖ ^ 2 := by
    rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, ← star_dotProduct_swap g uStar,
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hquad, hgu, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real, mul_pow,
    mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hγ, Real.norm_eq_abs, sq_abs,
    hRaa]
  ring

/-- Closed-form transmit power norm of `optRadarBeamformerRankOne` (repairing the slackness
numerator in Appendix E to `Re(azᵀ R az*) Re(ezᴴ R ez) / (Re(ezᴴ R ez) + lamStar)^2`). -/
theorem vecNormSq_optRadarBeamformerRankOne {Q : ℕ} (g : Fin Q → ℂ) {az : Fin Q → ℂ}
    (haz : vecNormSq az = 1) {γBarz lamStar : ℝ} (hγ : 0 ≤ γBarz) (hlam : 0 ≤ lamStar)
    (hez : 0 < (star (gramSchmidtOrthVec az g) ⬝ᵥ
      (Matrix.vecMulVec g (star g) *ᵥ gramSchmidtOrthVec az g)).re) :
    let R := Matrix.vecMulVec g (star g)
    let ez := gramSchmidtOrthVec az g
    vecNormSq (optRadarBeamformerRankOne R az ez γBarz lamStar) =
      γBarz * (1 + (az ⬝ᵥ (R *ᵥ star az)).re * (star ez ⬝ᵥ (R *ᵥ ez)).re /
        ((star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar) ^ 2) := by
  dsimp only; set R := Matrix.vecMulVec g (star g); set ez := gramSchmidtOrthVec az g
  obtain ⟨hRaa, hRee, hRea, _, _⟩ := rankOne_gramSchmidt_identities haz g
  have hv_ne : g - (az ⬝ᵥ g) • star az ≠ 0 :=
    mt (fun h ↦ by rw [hRee, h, vecNormSq_eq_zero_iff.mpr rfl]) hez.ne'
  have hez_norm : vecNormSq ez = 1 := vecNormSq_gramSchmidtOrthVec az g hv_ne
  have hpyth := (twoSubspace_decomp_vecMulVec haz g 0 (optRadarEta1 γBarz)
    (optRadarEta2 R az ez γBarz lamStar) (by simp) (by simp)).2.1
  rw [add_zero, vecNormSq_eq_zero_iff.mpr rfl, add_zero, hez_norm, mul_one] at hpyth
  rw [show optRadarBeamformerRankOne R az ez γBarz lamStar = _ from
    optRadarBeamformerRankOne_def R az ez γBarz lamStar, hpyth, optRadarEta1_def,
    optRadarEta2_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hez.ne'), hRea]
  have hden : 0 < (star ez ⬝ᵥ (R *ᵥ ez)).re + lamStar := add_pos_of_pos_of_nonneg hez hlam
  simp only [norm_mul, norm_div, norm_neg, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hden.le, mul_pow, div_pow]
  rw [Real.sq_sqrt hγ, Real.sq_sqrt (vecNormSq_nonneg _), ← hRee, ← hRaa]
  ring

/-- The optimal UE interference in Appendix E is monotonically nondecreasing in `lamStar ≥ 0`. -/
theorem quadForm_optRadarBeamformerRankOne_mono_lam {Q : ℕ} (g : Fin Q → ℂ) {az : Fin Q → ℂ}
    (haz : vecNormSq az = 1) {γBarz lam₁ lam₂ : ℝ} (hγ : 0 ≤ γBarz)
    (hlam₁ : 0 ≤ lam₁) (hle : lam₁ ≤ lam₂)
    (hez : 0 < (star (gramSchmidtOrthVec az g) ⬝ᵥ
      (Matrix.vecMulVec g (star g) *ᵥ gramSchmidtOrthVec az g)).re) :
    let R := Matrix.vecMulVec g (star g)
    let ez := gramSchmidtOrthVec az g
    (star (optRadarBeamformerRankOne R az ez γBarz lam₁) ⬝ᵥ
      (R *ᵥ optRadarBeamformerRankOne R az ez γBarz lam₁)).re ≤
      (star (optRadarBeamformerRankOne R az ez γBarz lam₂) ⬝ᵥ
        (R *ᵥ optRadarBeamformerRankOne R az ez γBarz lam₂)).re := by
  dsimp only; set R := Matrix.vecMulVec g (star g); set ez := gramSchmidtOrthVec az g
  rw [quadForm_optRadarBeamformerRankOne g haz hγ hlam₁ hez,
    quadForm_optRadarBeamformerRankOne g haz hγ (hlam₁.trans hle) hez]
  have hRaa : 0 ≤ (az ⬝ᵥ (R *ᵥ star az)).re := by
    rw [(rankOne_gramSchmidt_identities haz g).1]; positivity
  set d := (star ez ⬝ᵥ (R *ᵥ ez)).re
  have hd1 : 0 < d + lam₁ := add_pos_of_pos_of_nonneg hez hlam₁
  have hdiv : d / (d + lam₂) ≤ d / (d + lam₁) :=
    div_le_div_of_nonneg_left hez.le hd1 (by linarith)
  have hnonneg : 0 ≤ 1 - d / (d + lam₁) := by rw [sub_nonneg, div_le_one hd1]; linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg (by linarith) 2) (mul_nonneg hγ hRaa)

/-- The total transmit power of `optRadarBeamformerRankOne` is monotonically nonincreasing
(antitone) in `lamStar ≥ 0`. -/
theorem power_optRadarBeamformerRankOne_anti_lam {Z Q : ℕ} (g : Fin Q → ℂ)
    {a : Fin Z → Fin Q → ℂ} (ha : ∀ z, vecNormSq (a z) = 1)
    {γBar : Fin Z → ℝ} (hγ : ∀ z, 0 ≤ γBar z) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hle : lam₁ ≤ lam₂)
    (hez : ∀ z, 0 < (star (gramSchmidtOrthVec (a z) g) ⬝ᵥ
      (Matrix.vecMulVec g (star g) *ᵥ gramSchmidtOrthVec (a z) g)).re) :
    let R := Matrix.vecMulVec g (star g)
    (∑ z : Fin Z, vecNormSq
      (optRadarBeamformerRankOne R (a z) (gramSchmidtOrthVec (a z) g) (γBar z) lam₂)) ≤
    (∑ z : Fin Z, vecNormSq
      (optRadarBeamformerRankOne R (a z) (gramSchmidtOrthVec (a z) g) (γBar z) lam₁)) := by
  dsimp only; refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [vecNormSq_optRadarBeamformerRankOne g (ha z) (hγ z) (hlam₁.trans hle) (hez z),
    vecNormSq_optRadarBeamformerRankOne g (ha z) (hγ z) hlam₁ (hez z)]
  set R := Matrix.vecMulVec g (star g)
  set d := (star (gramSchmidtOrthVec (a z) g) ⬝ᵥ (R *ᵥ gramSchmidtOrthVec (a z) g)).re
  have hRaa : 0 ≤ (a z ⬝ᵥ (R *ᵥ star (a z))).re := by
    rw [(rankOne_gramSchmidt_identities (ha z) g).1]; positivity
  have hd1 : 0 < d + lam₁ := add_pos_of_pos_of_nonneg (hez z) hlam₁
  have hdiv : (a z ⬝ᵥ (R *ᵥ star (a z))).re * d / (d + lam₂) ^ 2 ≤
      (a z ⬝ᵥ (R *ᵥ star (a z))).re * d / (d + lam₁) ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg hRaa (hez z).le) (sq_pos_of_pos hd1)
      (pow_le_pow_left₀ hd1.le (by linarith) 2)
  exact mul_le_mul_of_nonneg_left (by linarith) (hγ z)

/-! ### Section IV.B & Appendix E: Proposition 3 — Power-Budget Asymptotics -/

/-- **Proposition 3 (`(\mathcal{P}4)` infimum monotonicity)**: enlarging the radar power budget
`pMax₁ ≤ pMax₂` decreases the infimal UE radar interference whenever `R` is PSD and the tighter
budget is feasible. -/
theorem sInf_radarInterfTerm_anti_pMax {Z Q : ℕ} {R : Matrix (Fin Q) (Fin Q) ℂ}
    (hR : R.PosSemidef) {γBar : Fin Z → ℝ} {pMax₁ pMax₂ : ℝ} (hp : pMax₁ ≤ pMax₂)
    {a : Fin Z → Fin Q → ℂ} (hne : ∃ uBar, IsFeasibleP4 γBar pMax₁ a uBar) :
    sInf { t : ℝ | ∃ uBar, IsFeasibleP4 γBar pMax₂ a uBar ∧ t = radarInterfTerm uBar R } ≤
      sInf { t : ℝ | ∃ uBar, IsFeasibleP4 γBar pMax₁ a uBar ∧ t = radarInterfTerm uBar R } := by
  refine csInf_le_csInf ⟨0, ?_⟩ ?_ ?_
  · rintro t ⟨uBar, _, rfl⟩; exact radarInterfTerm_nonneg hR uBar
  · rcases hne with ⟨u₀, hu₀⟩; exact ⟨radarInterfTerm u₀ R, u₀, hu₀, rfl⟩
  · rintro t ⟨uBar, huBar, rfl⟩
    exact ⟨uBar, isFeasibleP4_iff.mpr
      ⟨(isFeasibleP4_iff.mp huBar).1, (isFeasibleP4_iff.mp huBar).2.trans hp⟩, rfl⟩

/-- **Proposition 3 (`(\mathcal{P}3)` supremum monotonicity)**: widening the radar power budget
`pMax₁ ≤ pMax₂` cannot decrease the supremum of downlink sum SE over `(\mathcal{P}3)`. -/
theorem sSup_sumSE_mono_pMax {K M N Q Z L : ℕ} {τc : ℝ} (hτ : 0 ≤ τc)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) {βRk βRSk : Fin K → ℝ}
    (hRk : ∀ k, 0 ≤ βRk k) (hRSk : ∀ k, 0 ≤ βRSk k) {Rr : Matrix (Fin Q) (Fin Q) ℂ}
    (hRr : Rr.PosSemidef) {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (wRegion : Fin K → RisRegion)
    {lamBar ρ : ℝ} (hlam : 0 ≤ lamBar) (hρ : 0 ≤ ρ) (σcSq : ℝ)
    (hbase : ∀ k, 0 < ((Rbsi k * Rbsi k).trace).re +
      (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) + σcSq * (K : ℝ) / (lamBar * ρ))
    {γr pMax₁ pMax₂ σrSq : ℝ} (hp : pMax₁ ≤ pMax₂)
    {a : Fin Z → Fin Q → ℂ} {α : Fin Z → ℂ} {Arad : Matrix (Fin Q) (Fin Q) ℂ}
    (hne : ∃ w uBar, IsFeasibleP3 γr pMax₁ σrSq a α Arad w uBar) :
    sSup { t : ℝ | ∃ w uBar, IsFeasibleP3 γr pMax₁ σrSq a α Arad w uBar ∧
      t = sumSE τc (fun k ↦ commSINRGauss Rbsi
        (covRSk (βRk k) (βRSk k) Rr Rris (Φ (wRegion k))) uBar lamBar ρ σcSq L k) } ≤
    sSup { t : ℝ | ∃ w uBar, IsFeasibleP3 γr pMax₂ σrSq a α Arad w uBar ∧
      t = sumSE τc (fun k ↦ commSINRGauss Rbsi
        (covRSk (βRk k) (βRSk k) Rr Rris (Φ (wRegion k))) uBar lamBar ρ σcSq L k) } := by
  refine csSup_le_csSup ⟨sumSE τc (fun k ↦ commSINRNoRadarGauss Rbsi lamBar ρ σcSq k), ?_⟩ ?_ ?_
  · rintro t ⟨_, uBar, _, rfl⟩
    exact sumSE_commSINRGauss_le_noRadar hτ Rbsi
      (fun k ↦ posSemidef_covRSk (hRk k) (hRSk k) hRr hRris (Φ (wRegion k)))
      uBar hlam hρ σcSq L hbase
  · rcases hne with ⟨w₀, u₀, h₀⟩; exact ⟨_, w₀, u₀, h₀, rfl⟩
  · rintro t ⟨w, uBar, hw, rfl⟩
    exact ⟨w, uBar, isFeasibleP3_iff.mpr
      ⟨(isFeasibleP3_iff.mp hw).1, (isFeasibleP3_iff.mp hw).2.trans hp⟩, rfl⟩

/-- **Proposition 3 (Zero-interference sufficiency on `\ker(\mathbf{R})`)**: if every target
steering vector `a z` is nonzero on `\ker(R)`, then for all sufficiently large budgets `pMax ≥ P₀`
there exists a `(\mathcal{P}4)`-feasible beamformer achieving zero interference. -/
theorem exists_zero_radarInterfTerm_of_nullspace {Z Q : ℕ} (R : Matrix (Fin Q) (Fin Q) ℂ)
    (γBar : Fin Z → ℝ) (a : Fin Z → Fin Q → ℂ)
    (hnull : ∀ z : Fin Z, ∃ v : Fin Q → ℂ, R *ᵥ v = 0 ∧ a z ⬝ᵥ v ≠ 0) :
    ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∀ pMax : ℝ, P₀ ≤ pMax →
      ∃ uBar : Fin Z → Fin Q → ℂ, IsFeasibleP4 γBar pMax a uBar ∧
        radarInterfTerm uBar R = 0 := by
  choose v hvR hva using hnull
  let u₀ : Fin Z → Fin Q → ℂ := fun z ↦ ((Real.sqrt (γBar z) : ℂ) / (a z ⬝ᵥ v z)) • v z
  refine ⟨∑ z : Fin Z, vecNormSq (u₀ z), Finset.sum_nonneg fun z _ ↦ vecNormSq_nonneg _,
    fun pMax hp ↦ ⟨u₀, isFeasibleP4_iff.mpr ⟨fun z ↦ ?_, hp⟩, ?_⟩⟩
  · have hgain : a z ⬝ᵥ u₀ z = (Real.sqrt (γBar z) : ℂ) := by
      simp only [u₀, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (hva z)]
    rw [hgain, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases le_total 0 (γBar z) with h0 | h0
    · rw [Real.sq_sqrt h0]
    · rw [Real.sqrt_eq_zero_of_nonpos h0]; nlinarith
  · rw [radarInterfTerm_def]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hRu : R *ᵥ u₀ z = 0 := by
      rw [show u₀ z = _ from rfl, Matrix.mulVec_smul, hvR z, smul_zero]
    rw [hRu, dotProduct_zero, Complex.zero_re]

/-- **Proposition 3 (Zero-interference necessity on `\ker(\mathbf{R})`)**: when `R` is PSD and
`∀ z, 0 < γBar z`, any `(\mathcal{P}4)`-feasible beamformer with `radarInterfTerm uBar R = 0` must
lie in `\ker(R)` and pair non-trivially with each `a z`. -/
theorem forall_nullspace_of_zero_radarInterfTerm {Z Q : ℕ} {R : Matrix (Fin Q) (Fin Q) ℂ}
    (hR : R.PosSemidef) {γBar : Fin Z → ℝ} (hγ : ∀ z, 0 < γBar z) {pMax : ℝ}
    {a uBar : Fin Z → Fin Q → ℂ} (hFeas : IsFeasibleP4 γBar pMax a uBar)
    (hzero : radarInterfTerm uBar R = 0) :
    ∀ z : Fin Z, R *ᵥ uBar z = 0 ∧ a z ⬝ᵥ uBar z ≠ 0 := by
  rw [radarInterfTerm_def] at hzero
  have hz0 : ∀ z : Fin Z, (star (uBar z) ⬝ᵥ (R *ᵥ uBar z)).re = 0 := fun z ↦
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ quadForm_re_nonneg_of_posSemidef hR (uBar i))).mp hzero z (Finset.mem_univ z)
  intro z
  refine ⟨?_, ?_⟩
  · by_contra hne; set y : Fin Q → ℂ := R *ᵥ uBar z
    have hB : 0 < vecNormSq y :=
      lt_of_le_of_ne (vecNormSq_nonneg y) (Ne.symm (mt vecNormSq_eq_zero_iff.mp hne))
    set A : ℝ := (star y ⬝ᵥ (R *ᵥ y)).re
    have hA : 0 ≤ A := quadForm_re_nonneg_of_posSemidef hR y
    set t : ℝ := vecNormSq y / (A + 1); have ht : 0 < t := div_pos hB (by linarith)
    have hnonneg := quadForm_re_nonneg_of_posSemidef hR (uBar z - (t : ℂ) • y)
    have hcross2 : star y ⬝ᵥ (R *ᵥ uBar z) = (vecNormSq y : ℂ) := (ofReal_vecNormSq y).symm
    have hcross1 : star (uBar z) ⬝ᵥ (R *ᵥ y) = (vecNormSq y : ℂ) := by
      rw [hermitian_dotProduct_mulVec_symm hR.isHermitian, hcross2, RCLike.star_def,
        Complex.conj_ofReal]
    have hcalc : (star (uBar z - (t : ℂ) • y) ⬝ᵥ (R *ᵥ (uBar z - (t : ℂ) • y))).re =
        t * (t * A - 2 * vecNormSq y) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul, sub_dotProduct,
        dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        RCLike.star_def, Complex.conj_ofReal, hcross1, hcross2]
      have huu : star (uBar z) ⬝ᵥ (R *ᵥ uBar z) = 0 := by
        rw [quadForm_eq_ofReal_re_of_posSemidef hR (uBar z), hz0 z, Complex.ofReal_zero]
      have hyy : star y ⬝ᵥ (R *ᵥ y) = (A : ℂ) := quadForm_eq_ofReal_re_of_posSemidef hR y
      rw [huu, hyy]
      simp only [Complex.sub_re, Complex.zero_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [hcalc] at hnonneg
    have hlt : t * A < vecNormSq y := by
      rw [show t = vecNormSq y / (A + 1) from rfl, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  · intro h0; have hlt := (hγ z).trans_le ((isFeasibleP4_iff.mp hFeas).1 z); simp [h0] at hlt

/-- **Proposition 3 (Rank-one zero-interference regime)**: for rank-one
`R = Matrix.vecMulVec g (star g)` with `∀ z, vecNormSq (a z) = 1` and non-collinear `g`, setting
`lamStar = 0` in `optRadarBeamformerRankOne` yields zero interference for every budget
`pMax ≥ ∑ z, vecNormSq (optRadarBeamformerRankOne R (a z) (gramSchmidtOrthVec (a z) g)
(γBar z) 0)`. -/
theorem exists_zero_radarInterfTerm_rankOne {Z Q : ℕ} (g : Fin Q → ℂ)
    {a : Fin Z → Fin Q → ℂ} (ha : ∀ z, vecNormSq (a z) = 1)
    {γBar : Fin Z → ℝ} (hγ : ∀ z, 0 ≤ γBar z)
    (hez : ∀ z, 0 < (star (gramSchmidtOrthVec (a z) g) ⬝ᵥ
      (Matrix.vecMulVec g (star g) *ᵥ gramSchmidtOrthVec (a z) g)).re) :
    let R := Matrix.vecMulVec g (star g)
    let uStar : Fin Z → Fin Q → ℂ := fun z ↦
      optRadarBeamformerRankOne R (a z) (gramSchmidtOrthVec (a z) g) (γBar z) 0
    0 ≤ (∑ z : Fin Z, vecNormSq (uStar z)) ∧
      ∀ pMax : ℝ, (∑ z : Fin Z, vecNormSq (uStar z)) ≤ pMax →
        IsFeasibleP4 γBar pMax a uStar ∧ radarInterfTerm uStar R = 0 := by
  dsimp only; set R := Matrix.vecMulVec g (star g)
  set uStar : Fin Z → Fin Q → ℂ := fun z ↦
    optRadarBeamformerRankOne R (a z) (gramSchmidtOrthVec (a z) g) (γBar z) 0
  refine ⟨Finset.sum_nonneg fun z _ ↦ vecNormSq_nonneg _,
    fun pMax hp ↦ ⟨isFeasibleP4_iff.mpr ⟨fun z ↦ ?_, hp⟩, ?_⟩⟩
  · have hgain : a z ⬝ᵥ uStar z = (Real.sqrt (γBar z) : ℂ) := by
      dsimp only [uStar]
      rw [optRadarBeamformerRankOne_def, optRadarEta1_def, dotProduct_add, dotProduct_smul,
        dotProduct_smul, dotProduct_gramSchmidtOrthVec_eq_zero (ha z) g]
      have haa : a z ⬝ᵥ star (a z) = 1 := by
        simpa [star_star, vecNormSq_star, ha z] using (ofReal_vecNormSq (star (a z))).symm
      simp [haa]
    rw [hgain, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hγ z)]
  · rw [radarInterfTerm_def]; refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [quadForm_optRadarBeamformerRankOne g (ha z) (hγ z) le_rfl (hez z), add_zero,
      div_self (hez z).ne', sub_self]
    ring

/-- **Proposition 3 (Strict positive-interference floor for positive-definite `R`)**: if `R` is
positive definite, `∀ z, 0 ≤ γBar z`, `∃ z, 0 < γBar z`, and `∀ z, a z ≠ 0`, then every
`(\mathcal{P}4)`-feasible beamformer incurs strictly positive interference bounded below by
`∑ z, γBar z / Re(a_z^{\mathsf{T}} R^{-1} a_z^*) > 0` regardless of `pMax`. -/
theorem radarInterfTerm_pos_of_posDef {Z Q : ℕ} {R : Matrix (Fin Q) (Fin Q) ℂ} (hR : R.PosDef)
    {γBar : Fin Z → ℝ} (hγ : ∀ z, 0 ≤ γBar z) (hz₀ : ∃ z, 0 < γBar z)
    {a uBar : Fin Z → Fin Q → ℂ} (ha : ∀ z, a z ≠ 0) (hu : ∀ z, γBar z ≤ ‖a z ⬝ᵥ uBar z‖ ^ 2) :
    0 < ∑ z : Fin Z, γBar z / (star (star (a z)) ⬝ᵥ (R⁻¹ *ᵥ star (a z))).re ∧
      ∑ z : Fin Z, γBar z / (star (star (a z)) ⬝ᵥ (R⁻¹ *ᵥ star (a z))).re ≤
        radarInterfTerm uBar R := by
  let q : Fin Z → ℝ := fun z ↦ (star (star (a z)) ⬝ᵥ (R⁻¹ *ᵥ star (a z))).re
  have hq : ∀ z, 0 < q z := fun z ↦ quadForm_pos_of_posDef hR.inv (star_ne_zero.mpr (ha z))
  have hterm : ∀ z : Fin Z, γBar z / q z ≤ (star (uBar z) ⬝ᵥ (R *ᵥ uBar z)).re := fun z ↦ by
    have hcs := posDef_cauchy_schwarz hR (uBar z) (star (a z))
    have hnorm : ‖star (uBar z) ⬝ᵥ star (a z)‖ = ‖a z ⬝ᵥ uBar z‖ := by
      have hsw := star_dotProduct_swap (uBar z) (star (a z)); rw [star_star] at hsw
      rw [← norm_star (star (uBar z) ⬝ᵥ star (a z)), hsw]
    rw [hnorm] at hcs; exact (div_le_iff₀ (hq z)).mpr ((hu z).trans hcs)
  rcases hz₀ with ⟨z₀, hz₀_pos⟩
  refine ⟨Finset.sum_pos' (fun z _ ↦ div_nonneg (hγ z) (hq z).le)
    ⟨z₀, Finset.mem_univ z₀, div_pos hz₀_pos (hq z₀)⟩, ?_⟩
  rw [radarInterfTerm_def]; exact Finset.sum_le_sum fun z _ ↦ hterm z

/-! ### Section IV.B: Algorithm 2 — Joint STAR-RIS and Radar Alternating Step -/

/-- **Algorithm 2 (`\label{Algoa3}`)**: one alternating optimization cycle updating STAR-RIS
passive beamforming (`(\mathcal{P}2)`) followed by radar beamforming (`(\mathcal{P}3)`) yields a
`(\mathcal{P}1)`-feasible iterate for `Arad₁` with nondecreasing downlink sum SE. -/
theorem jointAlternatingStep_sumSE_ge {K M N Q Z L : ℕ} {τc : ℝ} (hτ : 0 < τc)
    (βBk βBSk βRk βRSk : Fin K → ℝ) (hRk : ∀ k, 0 ≤ βRk k) (hRSk : ∀ k, 0 ≤ βRSk k)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef) (wRegion : Fin K → RisRegion)
    {ρ : ℝ} (hρ : 0 < ρ) (σcSq : ℝ) (hZ : 0 < Z) (hL : 0 < L)
    {γr pMax σrSq : ℝ} {a : Fin Z → Fin Q → ℂ} {α : Fin Z → ℂ} {Arad₁ : Matrix (Fin Q) (Fin Q) ℂ}
    (θt₀ θr₀ θt₁ θr₁ : Fin N → ℂ) (βt₀ βr₀ βt₁ βr₁ : Fin N → ℝ)
    (uBar₀ w₁ uBar₁ : Fin Z → Fin Q → ℂ)
    (hP3₁ : IsFeasibleP3 γr pMax σrSq a α Arad₁ w₁ uBar₁)
    (hphase₁ : IsStarRisPhase θt₁ θr₁) (hamp₁ : IsEnergySplittingAmplitude βt₁ βr₁)
    (hlam₁ : 0 < normFactor (fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris
      (passiveBeamforming (modeSelect βt₁ βr₁ (wRegion i)) (modeSelect θt₁ θr₁ (wRegion i)))))
    (hbase₁ : ∀ k,
      let Rbsi₁ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris
        (passiveBeamforming (modeSelect βt₁ βr₁ (wRegion i)) (modeSelect θt₁ θr₁ (wRegion i)))
      0 < ((Rbsi₁ k * Rbsi₁ k).trace).re +
        (∑ i ∈ Finset.univ.erase k, ((Rbsi₁ k * Rbsi₁ i).trace).re) +
        σcSq * (K : ℝ) / (normFactor Rbsi₁ * ρ))
    (hris :
      let Φ₀ := fun u ↦ passiveBeamforming (modeSelect βt₀ βr₀ u) (modeSelect θt₀ θr₀ u)
      let Φ₁ := fun u ↦ passiveBeamforming (modeSelect βt₁ βr₁ u) (modeSelect θt₁ θr₁ u)
      let Rbsi₀ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris (Φ₀ (wRegion i))
      let Rbsi₁ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris (Φ₁ (wRegion i))
      sumSE τc (fun k ↦ commSINRGauss Rbsi₀
        (covRSk (βRk k) (βRSk k) Rr Rris (Φ₀ (wRegion k))) uBar₀ (normFactor Rbsi₀) ρ σcSq L k) ≤
      sumSE τc (fun k ↦ commSINRGauss Rbsi₁
        (covRSk (βRk k) (βRSk k) Rr Rris (Φ₁ (wRegion k))) uBar₀ (normFactor Rbsi₁) ρ σcSq L k))
    (hrad : radarInterfTerm uBar₁ Rr ≤ radarInterfTerm uBar₀ Rr) :
    let Φ₀ := fun u ↦ passiveBeamforming (modeSelect βt₀ βr₀ u) (modeSelect θt₀ θr₀ u)
    let Φ₁ := fun u ↦ passiveBeamforming (modeSelect βt₁ βr₁ u) (modeSelect θt₁ θr₁ u)
    let Rbsi₀ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris (Φ₀ (wRegion i))
    let Rbsi₁ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris (Φ₁ (wRegion i))
    IsFeasibleP1 γr pMax σrSq a α Arad₁ w₁ uBar₁ θt₁ θr₁ βt₁ βr₁ ∧
      sumSE τc (fun k ↦ commSINRGauss Rbsi₀
        (covRSk (βRk k) (βRSk k) Rr Rris (Φ₀ (wRegion k))) uBar₀ (normFactor Rbsi₀) ρ σcSq L k) ≤
      sumSE τc (fun k ↦ commSINRGauss Rbsi₁ (covRSk (βRk k) (βRSk k) Rr Rris (Φ₁ (wRegion k)))
        uBar₁ (normFactor Rbsi₁) ρ σcSq L k) := by
  let Φ₁ := fun u ↦ passiveBeamforming (modeSelect βt₁ βr₁ u) (modeSelect θt₁ θr₁ u)
  exact ⟨isFeasibleP1_iff.mpr ⟨hP3₁, hphase₁, hamp₁⟩, hris.trans <|
    sumSE_commSINRGauss_anti_of_radarInterfTerm_le hτ hlam₁ hρ hZ hL
      (fun k ↦ add_nonneg (hRk k)
        (mul_nonneg (hRSk k) (risQuadTrace_nonneg hRris (Φ₁ (wRegion k)))))
      hbase₁ (radarInterfTerm_nonneg hRr uBar₁) hrad⟩

/-- **Algorithm 2 (Proposition 2 specialization)**: when `uBar₀` satisfies the updated
`(\mathcal{P}4)` threshold under `Arad₁`, updating `(w₁, uBar₁)` via `optRadarCombiner` and
`optRadarBeamformerPSD` yields a `(\mathcal{P}1)`-feasible iterate with nondecreasing sum SE. -/
theorem jointAlternatingStep_optRadarPSD_sumSE_ge {K M N Q Z L : ℕ} {τc : ℝ} (hτ : 0 < τc)
    (βBk βBSk βRk βRSk : Fin K → ℝ) (hRk : ∀ k, 0 ≤ βRk k) (hRSk : ∀ k, 0 ≤ βRSk k)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef) (wRegion : Fin K → RisRegion)
    {ρ : ℝ} (hρ : 0 < ρ) (σcSq : ℝ) (hZ : 0 < Z) (hL : 0 < L)
    {γr pMax σrSq lamStar : ℝ} (hγr : 0 < γr) (hσ : 0 < σrSq) (hlamStar : 0 < lamStar)
    {a : Fin Z → Fin Q → ℂ} (ha : ∀ z, a z ≠ 0) {α : Fin Z → ℂ} (hα : ∀ z, α z ≠ 0)
    {Arad₁ : Matrix (Fin Q) (Fin Q) ℂ} (hA₁ : Arad₁.PosSemidef)
    (θt₀ θr₀ θt₁ θr₁ : Fin N → ℂ) (βt₀ βr₀ βt₁ βr₁ : Fin N → ℝ) (uBar₀ : Fin Z → Fin Q → ℂ)
    (hphase₁ : IsStarRisPhase θt₁ θr₁) (hamp₁ : IsEnergySplittingAmplitude βt₁ βr₁)
    (hlam₁ : 0 < normFactor (fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris
      (passiveBeamforming (modeSelect βt₁ βr₁ (wRegion i)) (modeSelect θt₁ θr₁ (wRegion i)))))
    (hbase₁ : ∀ k,
      let Rbsi₁ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris
        (passiveBeamforming (modeSelect βt₁ βr₁ (wRegion i)) (modeSelect θt₁ θr₁ (wRegion i)))
      0 < ((Rbsi₁ k * Rbsi₁ k).trace).re +
        (∑ i ∈ Finset.univ.erase k, ((Rbsi₁ k * Rbsi₁ i).trace).re) +
        σcSq * (K : ℝ) / (normFactor Rbsi₁ * ρ))
    (hris :
      let Φ₀ := fun u ↦ passiveBeamforming (modeSelect βt₀ βr₀ u) (modeSelect θt₀ θr₀ u)
      let Φ₁ := fun u ↦ passiveBeamforming (modeSelect βt₁ βr₁ u) (modeSelect θt₁ θr₁ u)
      let Rbsi₀ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris (Φ₀ (wRegion i))
      let Rbsi₁ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris (Φ₁ (wRegion i))
      sumSE τc (fun k ↦ commSINRGauss Rbsi₀
        (covRSk (βRk k) (βRSk k) Rr Rris (Φ₀ (wRegion k))) uBar₀ (normFactor Rbsi₀) ρ σcSq L k) ≤
      sumSE τc (fun k ↦ commSINRGauss Rbsi₁
        (covRSk (βRk k) (βRSk k) Rr Rris (Φ₁ (wRegion k))) uBar₀ (normFactor Rbsi₁) ρ σcSq L k))
    (hP4₀ : IsFeasibleP4 (fun z ↦ radarGainThreshold γr (α z) σrSq Arad₁ (a z)) pMax a uBar₀)
    (hslack : lamStar * ((∑ z : Fin Z, vecNormSq (optRadarBeamformerPSD Rr lamStar (a z)
      (radarGainThreshold γr (α z) σrSq Arad₁ (a z)))) - pMax) = 0) :
    let γBar₁ := fun z ↦ radarGainThreshold γr (α z) σrSq Arad₁ (a z)
    let uBar₁ := fun z ↦ optRadarBeamformerPSD Rr lamStar (a z) (γBar₁ z)
    let w₁ := fun z ↦ optRadarCombiner σrSq Arad₁ (α z) (a z) (uBar₁ z)
    let Φ₀ := fun u ↦ passiveBeamforming (modeSelect βt₀ βr₀ u) (modeSelect θt₀ θr₀ u)
    let Φ₁ := fun u ↦ passiveBeamforming (modeSelect βt₁ βr₁ u) (modeSelect θt₁ θr₁ u)
    let Rbsi₀ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris (Φ₀ (wRegion i))
    let Rbsi₁ := fun i ↦ covBSk (βBk i) (βBSk i) Rbs Rris (Φ₁ (wRegion i))
    IsFeasibleP1 γr pMax σrSq a α Arad₁ w₁ uBar₁ θt₁ θr₁ βt₁ βr₁ ∧
      sumSE τc (fun k ↦ commSINRGauss Rbsi₀
        (covRSk (βRk k) (βRSk k) Rr Rris (Φ₀ (wRegion k))) uBar₀ (normFactor Rbsi₀) ρ σcSq L k) ≤
      sumSE τc (fun k ↦ commSINRGauss Rbsi₁ (covRSk (βRk k) (βRSk k) Rr Rris (Φ₁ (wRegion k)))
        uBar₁ (normFactor Rbsi₁) ρ σcSq L k) := by
  let γBar₁ := fun z ↦ radarGainThreshold γr (α z) σrSq Arad₁ (a z)
  let uBar₁ := fun z ↦ optRadarBeamformerPSD Rr lamStar (a z) (γBar₁ z)
  have hsum_eq : (∑ z : Fin Z, vecNormSq (uBar₁ z)) = pMax := by
    linarith [(mul_eq_zero.mp hslack).resolve_left hlamStar.ne']
  have hP4₁ : IsFeasibleP4 γBar₁ pMax a uBar₁ := by
    refine isFeasibleP4_iff.mpr ⟨fun z ↦ ?_, hsum_eq.le⟩
    rw [dotProduct_optRadarBeamformerPSD hRr hlamStar (ha z) (γBar₁ z), Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hq := quadForm_pos_of_posDef (posDef_radarTotalCov hσ hA₁).inv (ha z)
    rw [Real.sq_sqrt (by dsimp only [γBar₁]; rw [radarGainThreshold_def]; positivity)]
  exact jointAlternatingStep_sumSE_ge hτ βBk βBSk βRk βRSk hRk hRSk Rbs hRris hRr wRegion hρ
    σcSq hZ hL θt₀ θr₀ θt₁ θr₁ βt₀ βr₀ βt₁ βr₁ uBar₀ _ uBar₁
    (isFeasibleP3_optRadarCombiner_of_isFeasibleP4 hγr hσ ha hα hA₁ hP4₁) hphase₁ hamp₁ hlam₁
    hbase₁ hris (radarInterfTerm_optRadarBeamformerPSD_le hRr hlamStar ha hslack hP4₀)

end

end Papers.arxiv_2404_16394
