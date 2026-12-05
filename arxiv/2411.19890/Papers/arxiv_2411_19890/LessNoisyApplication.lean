module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19890.AmplitudeDamping
public import Papers.arxiv_2411_19890.MutualInfoIdentities

import PaperLib.InformationTheory.QuantumEntropy.Bipartite

/-!
# Application: Less Noisy but Non-Degradable Channels (Section 6 & Theorem 1.3)

Formalizes Section 6 and Theorem 1.3 of `arXiv:2411.19890`:
- **Proposition 6.1** (`Final.tex:1529-1565`): `isLessNoisy_flaggedSum` and
  `isLessNoisy_flaggedMixture`.
- **Non-degradability of $\Psi_{p, \gamma_1, \gamma_2}$** (`Final.tex:1574-1586, 1665`):
  `not_isDegradable_flaggedAmpDamp`.
- **Proposition 6.4 / Theorem 1.3** (`Final.tex:217-230, 1649-1664`):
  `isLessNoisy_flaggedAmpDamp_case1` and `isLessNoisy_flaggedAmpDamp_case2`.
- **Corollary 6.5** (`Final.tex:1667-1669`): `corollary_six_five` and the concrete witness
  `flaggedAmpDamp_concrete_lessNoisy_not_degradable` at $(p, \gamma_1, \gamma_2) =
  (3/4, 1/5, 81/100)$ (`Final.tex:231, 1670`).
- **Case-1 Erratum counterexample for the literal $p_{\min}$ formula** (`Final.tex:1670`):
  `pmin_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2411_19890

open scoped ENNReal Matrix Kronecker ComplexOrder
open InformationTheory

/-! ### Proposition 6.1: Less-Noisy Condition for Flagged Mixtures -/

section Prop61

/-- Core mutual-information inequality shared by `isLessNoisy_flaggedSum` and
`isLessNoisy_flaggedMixture`. -/
private theorem flagged_cq_mutualInfo_le {m n₁ n₂ e₁ e₂ χ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype e₁] [DecidableEq e₁]
    [Fintype e₂] [DecidableEq e₂] [Fintype χ] [DecidableEq χ]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    (Nc : QuantumChannel m e₁) (Mc : QuantumChannel m e₂)
    {D₁ : QuantumChannel n₁ e₁} (hD₁ : D₁.comp N = Nc)
    (hη_pos : 0 < relExpansionCoeff N M) (hD₁_lt : contractionCoeff D₁ < 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp_lb : (1 : ℝ≥0∞) / (1 + relExpansionCoeff N M * (1 - contractionCoeff D₁)) ≤
      ENNReal.ofReal p)
    {q : χ → ℝ} {σ : χ → Matrix m m ℂ} (hq : ∀ x, 0 ≤ q x) (hqsum : ∑ x, q x = 1)
    (hσ : ∀ x, (σ x).IsDensityMatrix) :
    p * (Nc.tensorId χ (cqState q σ)).quantumMutualInfo +
        (1 - p) * (M.tensorId χ (cqState q σ)).quantumMutualInfo ≤
      p * (N.tensorId χ (cqState q σ)).quantumMutualInfo +
        (1 - p) * (Mc.tensorId χ (cqState q σ)).quantumMutualInfo := by
  have hcq_dm : (cqState q σ).IsDensityMatrix := isDensityMatrix_cqState hq hqsum hσ
  set IB₁ := (N.tensorId χ (cqState q σ)).quantumMutualInfo
  set IE₁ := (Nc.tensorId χ (cqState q σ)).quantumMutualInfo
  set IB₂ := (M.tensorId χ (cqState q σ)).quantumMutualInfo
  set IE₂ := (Mc.tensorId χ (cqState q σ)).quantumMutualInfo
  have hIB₁_nn : 0 ≤ IB₁ := ((N.tensorId χ).map_isDensityMatrix hcq_dm).quantumMutualInfo_nonneg
  have hIB₂_nn : 0 ≤ IB₂ := ((M.tensorId χ).map_isDensityMatrix hcq_dm).quantumMutualInfo_nonneg
  have hIE₂_nn : 0 ≤ IE₂ := ((Mc.tensorId χ).map_isDensityMatrix hcq_dm).quantumMutualInfo_nonneg
  have hη_D₁_ntop : contractionCoeff D₁ ≠ ⊤ := ne_top_of_lt (hD₁_lt.trans ENNReal.one_lt_top)
  set d : ℝ := (contractionCoeff D₁).toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hd_lt1 : d < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hD₁_lt; simpa [d] using this
  have hd_eq : ENNReal.ofReal d = contractionCoeff D₁ := ENNReal.ofReal_toReal hη_D₁_ntop
  have hIE₁_le : IE₁ ≤ d * IB₁ := by
    have hcomp_eq : Nc.tensorId χ (cqState q σ) =
        D₁.tensorId χ (cqState q (fun x ↦ N (σ x))) := by
      rw [tensorId_cqState, tensorId_cqState, ← hD₁]
      simp only [QuantumChannel.comp_apply]
    rcases hd_nn.eq_or_lt with hd0 | hd_pos
    · have hle_eps : ∀ ε : ℝ, 0 < ε → IE₁ ≤ ε * IB₁ := fun ε hε ↦ by
        have h := quantumMutualInfo_cqState_le_of_contraction D₁ hε
          (by rw [← hd_eq, ← hd0, ENNReal.ofReal_zero]; exact zero_le)
          hq hqsum (fun x ↦ N.map_isDensityMatrix (hσ x))
        change (Nc.tensorId χ (cqState q σ)).quantumMutualInfo ≤
          ε * (N.tensorId χ (cqState q σ)).quantumMutualInfo
        rw [hcomp_eq]
        conv_rhs => rw [tensorId_cqState]
        exact h
      by_contra hlt; push Not at hlt; rw [← hd0, zero_mul] at hlt
      by_cases hB0 : IB₁ = 0
      · linarith [hle_eps 1 one_pos]
      · have hBpos : 0 < IB₁ := lt_of_le_of_ne hIB₁_nn (Ne.symm hB0)
        have := hle_eps (IE₁ / (2 * IB₁)) (by positivity)
        have : IE₁ / (2 * IB₁) * IB₁ = IE₁ / 2 := by field_simp [hBpos.ne']
        linarith
    · have h := quantumMutualInfo_cqState_le_of_contraction D₁ hd_pos (le_of_eq hd_eq.symm)
        hq hqsum (fun x ↦ N.map_isDensityMatrix (hσ x))
      change (Nc.tensorId χ (cqState q σ)).quantumMutualInfo ≤
        d * (N.tensorId χ (cqState q σ)).quantumMutualInfo
      rw [hcomp_eq]
      conv_rhs => rw [tensorId_cqState]
      exact h
  by_cases hη_top : relExpansionCoeff N M = ⊤
  · have hIB₂_zero : IB₂ = 0 := by
      by_contra hne
      have hpos : 0 < IB₂ := lt_of_le_of_ne hIB₂_nn (Ne.symm hne)
      have hbig := quantumMutualInfo_cqState_le_of_relExpansion N M
        (by positivity : 0 ≤ (IB₁ + 1) / IB₂) (by rw [hη_top]; exact le_top) hq hqsum hσ
      have heq : (IB₁ + 1) / IB₂ * IB₂ = IB₁ + 1 := div_mul_cancel₀ _ hpos.ne'
      change (IB₁ + 1) / IB₂ * IB₂ ≤ IB₁ at hbig; linarith
    have hIE₁_le_IB₁ : IE₁ ≤ IB₁ := hIE₁_le.trans (by nlinarith [hd_lt1, hIB₁_nn])
    rw [hIB₂_zero]; nlinarith [hp.1, hp.2, hIE₁_le_IB₁, hIE₂_nn]
  · set c : ℝ := (relExpansionCoeff N M).toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hη_pos.ne' hη_top
    have hc_eq : ENNReal.ofReal c = relExpansionCoeff N M := ENNReal.ofReal_toReal hη_top
    have hIB₁_ge : c * IB₂ ≤ IB₁ :=
      quantumMutualInfo_cqState_le_of_relExpansion N M hc_pos.le (le_of_eq hc_eq) hq hqsum hσ
    have hden_pos : 0 < 1 + c * (1 - d) := by nlinarith
    have hlb_eq : (1 : ℝ≥0∞) / (1 + relExpansionCoeff N M * (1 - contractionCoeff D₁)) =
        ENNReal.ofReal (1 / (1 + c * (1 - d))) := by
      rw [← hc_eq, ← hd_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hd_nn,
        ← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_add zero_le_one (by nlinarith),
        ENNReal.ofReal_div_of_pos hden_pos]
    rw [hlb_eq, ENNReal.ofReal_le_ofReal_iff hp.1] at hp_lb
    have hmul : 1 ≤ p * (1 + c * (1 - d)) := by
      have := (div_le_iff₀ hden_pos).mp hp_lb; linarith
    have hp_ineq : 1 - p ≤ p * c * (1 - d) := by linarith
    have h1 : (1 - p) * IB₂ ≤ p * (1 - d) * (c * IB₂) := by
      have := mul_le_mul_of_nonneg_right hp_ineq hIB₂_nn; linarith
    have h2 : p * (1 - d) * (c * IB₂) ≤ p * (1 - d) * IB₁ :=
      mul_le_mul_of_nonneg_left hIB₁_ge (mul_nonneg hp.1 (sub_pos.mpr hd_lt1).le)
    nlinarith [hp.1, hp.2, hIE₁_le, hIE₂_nn]

/-- **Proposition 6.1** (`Final.tex:1529-1565`):
general flagged direct-sum version on $\mathcal{H}_{B_1} \oplus \mathcal{H}_{E_2}$. -/
theorem isLessNoisy_flaggedSum {m n₁ n₂ e₁ e₂ : Type}
    [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype e₁] [DecidableEq e₁] [Fintype e₂] [DecidableEq e₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {VN : Matrix (n₁ × e₁) m ℂ} {VM : Matrix (n₂ × e₂) m ℂ}
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1)
    (hN_iso : IsStinespringIsometry N VN) (hM_iso : IsStinespringIsometry M VM)
    {D₁ : QuantumChannel n₁ e₁} (hD₁ : D₁.comp N = complementaryOfIsometry VN hVN)
    {D₂ : QuantumChannel n₂ e₂} (_hD₂ : D₂.comp M = complementaryOfIsometry VM hVM)
    (hη_pos : 0 < relExpansionCoeff N M) (hD₁_lt : contractionCoeff D₁ < 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp_lb : (1 : ℝ≥0∞) / (1 + relExpansionCoeff N M * (1 - contractionCoeff D₁)) ≤
      ENNReal.ofReal p) :
    IsLessNoisy (flaggedSumChannel p hp N (complementaryOfIsometry VM hVM)) := by
  let VM' := swapStinespring VM
  have hVM' := swapStinespring_conjTranspose_mul hVM
  let VΨ := flaggedSumIsometry p VN VM'
  have hVΨ := flaggedSumIsometry_conjTranspose_mul hp hVN hVM'
  rw [isLessNoisy_iff]
  refine ⟨e₁ ⊕ n₂, inferInstance, inferInstance, VΨ, hVΨ,
    flaggedSumIsometry_isStinespring hp hN_iso (swapStinespring_isStinespring hVM), ?_⟩
  rw [complementary_flaggedSumIsometry hp hVN hVM', complementary_swapStinespring hVM hM_iso]
  rw [isLessNoisyFor_def]
  intro χ _ _ q σ hq hqsum hσ
  have hcq_dm : (cqState q σ).IsDensityMatrix := isDensityMatrix_cqState hq hqsum hσ
  rw [quantumMutualInfo_flaggedSum_tensorId hp N (complementaryOfIsometry VM hVM) hcq_dm,
    quantumMutualInfo_flaggedSum_tensorId hp (complementaryOfIsometry VN hVN) M hcq_dm]
  exact flagged_cq_mutualInfo_le N M (complementaryOfIsometry VN hVN)
    (complementaryOfIsometry VM hVM) hD₁ hη_pos hD₁_lt hp hp_lb hq hqsum hσ

/-- **Proposition 6.1** specialized to `QuantumChannel.flaggedMixture` (`Fin 2 × n`). -/
theorem isLessNoisy_flaggedMixture {m n e : Type}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (N : QuantumChannel m n) (M : QuantumChannel m e)
    {VN : Matrix (n × e) m ℂ} {VM : Matrix (e × n) m ℂ}
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1)
    (hN_iso : IsStinespringIsometry N VN) (hM_iso : IsStinespringIsometry M VM)
    {D₁ : QuantumChannel n e} (hD₁ : D₁.comp N = complementaryOfIsometry VN hVN)
    {D₂ : QuantumChannel e n} (_hD₂ : D₂.comp M = complementaryOfIsometry VM hVM)
    (hη_pos : 0 < relExpansionCoeff N M) (hD₁_lt : contractionCoeff D₁ < 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp_lb : (1 : ℝ≥0∞) / (1 + relExpansionCoeff N M * (1 - contractionCoeff D₁)) ≤
      ENNReal.ofReal p) :
    IsLessNoisy (QuantumChannel.flaggedMixture p hp N (complementaryOfIsometry VM hVM)) := by
  let VM' := swapStinespring VM
  have hVM' := swapStinespring_conjTranspose_mul hVM
  let VΨ := flaggedMixtureIsometry p VN VM'
  have hVΨ := flaggedMixtureIsometry_conjTranspose_mul hp hVN hVM'
  rw [isLessNoisy_iff]
  refine ⟨Fin 2 × e, inferInstance, inferInstance, VΨ, hVΨ,
    flaggedMixtureIsometry_isStinespring hp hN_iso (swapStinespring_isStinespring hVM), ?_⟩
  rw [complementary_flaggedMixtureIsometry hp hVN hVM', complementary_swapStinespring hVM hM_iso]
  rw [isLessNoisyFor_def]
  intro χ _ _ q σ hq hqsum hσ
  have hcq_dm : (cqState q σ).IsDensityMatrix := isDensityMatrix_cqState hq hqsum hσ
  rw [quantumMutualInfo_flaggedMixture_tensorId hp N (complementaryOfIsometry VM hVM) hcq_dm,
    quantumMutualInfo_flaggedMixture_tensorId hp (complementaryOfIsometry VN hVN) M hcq_dm]
  exact flagged_cq_mutualInfo_le N M (complementaryOfIsometry VN hVN)
    (complementaryOfIsometry VM hVM) hD₁ hη_pos hD₁_lt hp hp_lb hq hqsum hσ

end Prop61

/-! ### Non-Degradability, Proposition 6.4 (Theorem 1.3), and Corollary 6.5 -/

section AmpDampApplication

private lemma ampDamp_single_00 {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ampDampChannel γ hγ (Matrix.single (0 : Fin 2) 0 1) = Matrix.single (0 : Fin 2) 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ampDampChannel_apply]

private lemma ampDamp_single_11 {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ampDampChannel γ hγ (Matrix.single (1 : Fin 2) 1 1) =
      γ • Matrix.single (0 : Fin 2) 0 1 + (1 - γ) • Matrix.single (1 : Fin 2) 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ampDampChannel_apply, Complex.real_smul]

private lemma ampDamp_single_01 {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ampDampChannel γ hγ (Matrix.single (0 : Fin 2) 1 1) =
      (Real.sqrt (1 - γ) : ℂ) • Matrix.single (0 : Fin 2) 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ampDampChannel_apply]

private lemma choi_offdiag_re_le_sqrt
    (D : QuantumChannel (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (k l : Fin 2) :
    let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i j 1
    (D (E l l ⊗ₖ E 0 1) (k, 0) (k, 1)).re ≤
      Real.sqrt ((D (E l l ⊗ₖ E 0 0) (k, 0) (k, 0)).re *
        (D (E l l ⊗ₖ E 1 1) (k, 1) (k, 1)).re) := by
  intro E
  set a := (D (E l l ⊗ₖ E 0 0) (k, 0) (k, 0)).re
  set d := (D (E l l ⊗ₖ E 1 1) (k, 1) (k, 1)).re
  set c := D (E l l ⊗ₖ E 0 1) (k, 0) (k, 1)
  have hchoi : (choiMatrix D.toLinearMap).PosSemidef :=
    (isCompletelyPositive_iff D.toLinearMap).mp D.isCompletelyPositive
  have hch_eq (x₁ x₂ y₁ y₂ : Fin 2) :
      choiMatrix D.toLinearMap ((l, x₁), (k, y₁)) ((l, x₂), (k, y₂)) =
        D (E l l ⊗ₖ E x₁ x₂) (k, y₁) (k, y₂) := by
    rw [choiMatrix_apply]
    refine congrFun (congrFun (congrArg D ?_) (k, y₁)) (k, y₂)
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    simp only [E, Matrix.single_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
    by_cases hr1 : l = r₁ <;> by_cases hr2 : l = r₂ <;>
      by_cases hs1 : x₁ = s₁ <;> by_cases hs2 : x₂ = s₂ <;> simp [hr1, hr2, hs1, hs2]
  have hherm : choiMatrix D.toLinearMap ((l, 1), (k, 1)) ((l, 0), (k, 0)) = star c := by
    have h := congrFun (congrFun hchoi.isHermitian.eq ((l, 1), (k, 1))) ((l, 0), (k, 0))
    rw [Matrix.conjTranspose_apply, hch_eq] at h; exact h.symm
  have ha_nn : 0 ≤ a := by
    let v : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ := fun q ↦ if q = ((l, 0), (k, 0)) then 1 else 0
    have hv := (Complex.nonneg_iff.mp (hchoi.dotProduct_mulVec_nonneg v)).1
    have hval : star v ⬝ᵥ choiMatrix D.toLinearMap *ᵥ v = D (E l l ⊗ₖ E 0 0) (k, 0) (k, 0) := by
      simp only [dotProduct, Matrix.mulVec, v, Pi.star_apply]
      rw [Finset.sum_eq_single ((l, 0), (k, 0)) (fun q _ hq ↦ by simp [hq]) (by simp)]
      rw [Finset.sum_eq_single ((l, 0), (k, 0)) (fun r _ hr ↦ by simp [hr]) (by simp)]
      simp only [↓reduceIte, star_one, one_mul, mul_one]
      exact hch_eq 0 0 0 0
    rwa [hval] at hv
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * a + 2 * t * c.re + d := by
    let v : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ := fun q ↦
      if q = ((l, 0), (k, 0)) then (t : ℂ) else if q = ((l, 1), (k, 1)) then 1 else 0
    have hv := (Complex.nonneg_iff.mp (hchoi.dotProduct_mulVec_nonneg v)).1
    have hne : (((l, (0 : Fin 2)), (k, (0 : Fin 2))) : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ≠
        ((l, 1), (k, 1)) := by simp
    have hrow (q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
        ∑ r, choiMatrix D.toLinearMap q r * v r =
          choiMatrix D.toLinearMap q ((l, 0), (k, 0)) * (t : ℂ) +
            choiMatrix D.toLinearMap q ((l, 1), (k, 1)) := by
      rw [Finset.sum_eq_add ((l, 0), (k, 0)) ((l, 1), (k, 1)) hne
        (fun r _ hr ↦ by simp [v, hr.1, hr.2]) (by simp) (by simp)]
      simp [v, hne.symm]
    have hval : star v ⬝ᵥ choiMatrix D.toLinearMap *ᵥ v =
        ((t : ℂ) * (t : ℂ)) * D (E l l ⊗ₖ E 0 0) (k, 0) (k, 0) +
        (t : ℂ) * c + (t : ℂ) * star c + D (E l l ⊗ₖ E 1 1) (k, 1) (k, 1) := by
      simp only [dotProduct, Matrix.mulVec, hrow, Pi.star_apply]
      rw [Finset.sum_eq_add ((l, 0), (k, 0)) ((l, 1), (k, 1)) hne
        (fun q _ hq ↦ by simp [v, hq.1, hq.2]) (by simp) (by simp)]
      simp only [v, ↓reduceIte, hne.symm, star_one, one_mul, Complex.star_def,
        Complex.conj_ofReal]
      rw [hherm, hch_eq, hch_eq, hch_eq]
      change (t : ℂ) * (D (E l l ⊗ₖ E 0 0) (k, 0) (k, 0) * (t : ℂ) + c) +
        (star c * (t : ℂ) + D (E l l ⊗ₖ E 1 1) (k, 1) (k, 1)) = _
      rw [Complex.star_def]; ring
    rw [hval] at hv
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero, Complex.star_def,
      Complex.conj_re] at hv
    dsimp [a, d]; nlinarith
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · have hr0 : c.re = 0 := by
      by_contra hne
      have := hquad (-(d + 1) / (2 * c.re))
      rw [← ha0, mul_zero, zero_add] at this
      have hcalc : 2 * (-(d + 1) / (2 * c.re)) * c.re = -(d + 1) := by field_simp [hne]
      linarith
    rw [hr0]; exact Real.sqrt_nonneg _
  · have hdisc := hquad (-c.re / a)
    have hsimp : (-c.re / a) ^ 2 * a + 2 * (-c.re / a) * c.re + d = d - c.re ^ 2 / a := by
      field_simp [ha_pos.ne']; ring
    rw [hsimp] at hdisc
    have hsq : c.re ^ 2 ≤ a * d := by
      have := (div_le_iff₀ ha_pos).mp (by linarith : c.re ^ 2 / a ≤ d); linarith
    exact Real.le_sqrt_of_sq_le hsq

private lemma cauchy_schwarz_saturation {p q γ γ₁ γ₂ a₀ a₁ d₀ d₁ c₀ c₁ : ℝ}
    (hp : 0 < p) (h1p : 0 < 1 - p) (hγ : 0 < γ) (h1γ₁ : 0 < 1 - γ₁) (h1γ₂ : 0 < 1 - γ₂)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (hc₀ : c₀ ≤ Real.sqrt (a₀ * d₀)) (hc₁ : c₁ ≤ Real.sqrt (a₁ * d₁))
    (haq : p * a₀ + (1 - p) * a₁ = q)
    (hdq : p * (1 - γ₁) * d₀ + (1 - p) * (1 - γ₂) * d₁ = q * γ)
    (hcq : p * Real.sqrt (1 - γ₁) * c₀ + (1 - p) * Real.sqrt (1 - γ₂) * c₁ = q * Real.sqrt γ) :
    (1 - γ₁) * d₀ = γ * a₀ ∧ (1 - γ₂) * d₁ = γ * a₁ := by
  set x₁ := Real.sqrt (p * a₀)
  set x₂ := Real.sqrt ((1 - p) * a₁)
  set y₁ := Real.sqrt (p * (1 - γ₁) * d₀)
  set y₂ := Real.sqrt ((1 - p) * (1 - γ₂) * d₁)
  have hxy1 : p * Real.sqrt (1 - γ₁) * Real.sqrt (a₀ * d₀) = x₁ * y₁ := by
    dsimp [x₁, y₁]
    rw [← Real.sqrt_mul (mul_nonneg hp.le ha₀),
      mul_assoc, ← Real.sqrt_mul h1γ₁.le,
      show p * Real.sqrt ((1 - γ₁) * (a₀ * d₀)) =
        Real.sqrt (p ^ 2) * Real.sqrt ((1 - γ₁) * (a₀ * d₀)) by rw [Real.sqrt_sq hp.le],
      ← Real.sqrt_mul (sq_nonneg p)]
    congr 1; ring
  have hxy2 : (1 - p) * Real.sqrt (1 - γ₂) * Real.sqrt (a₁ * d₁) = x₂ * y₂ := by
    dsimp [x₂, y₂]
    rw [← Real.sqrt_mul (mul_nonneg h1p.le ha₁),
      mul_assoc, ← Real.sqrt_mul h1γ₂.le,
      show (1 - p) * Real.sqrt ((1 - γ₂) * (a₁ * d₁)) =
        Real.sqrt ((1 - p) ^ 2) * Real.sqrt ((1 - γ₂) * (a₁ * d₁)) by rw [Real.sqrt_sq h1p.le],
      ← Real.sqrt_mul (sq_nonneg (1 - p))]
    congr 1; ring
  have hxy_ge : q * Real.sqrt γ ≤ x₁ * y₁ + x₂ * y₂ := by
    have h1 := mul_le_mul_of_nonneg_left hc₀ (by positivity : 0 ≤ p * Real.sqrt (1 - γ₁))
    have h2 := mul_le_mul_of_nonneg_left hc₁ (by positivity : 0 ≤ (1 - p) * Real.sqrt (1 - γ₂))
    linarith
  have hx_sq : x₁ ^ 2 + x₂ ^ 2 = q := by
    rw [Real.sq_sqrt (mul_nonneg hp.le ha₀), Real.sq_sqrt (mul_nonneg h1p.le ha₁)]; exact haq
  have hy_sq : y₁ ^ 2 + y₂ ^ 2 = q * γ := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; exact hdq
  have hsq_le : (Real.sqrt γ * x₁ - y₁) ^ 2 + (Real.sqrt γ * x₂ - y₂) ^ 2 ≤ 0 := by
    have hrt := Real.sq_sqrt hγ.le
    nlinarith [hx_sq, hy_sq, hxy_ge, hrt, Real.sqrt_nonneg γ]
  have heq1 : Real.sqrt γ * x₁ = y₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (Real.sqrt γ * x₁ - y₁), sq_nonneg (Real.sqrt γ * x₂ - y₂)]))
  have heq2 : Real.sqrt γ * x₂ = y₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (Real.sqrt γ * x₁ - y₁), sq_nonneg (Real.sqrt γ * x₂ - y₂)]))
  have hsq1 : γ * (p * a₀) = p * (1 - γ₁) * d₀ := by
    have := congrArg (· ^ 2) heq1
    rw [mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt (mul_nonneg hp.le ha₀),
      Real.sq_sqrt (by positivity)] at this
    exact this
  have hsq2 : γ * ((1 - p) * a₁) = (1 - p) * (1 - γ₂) * d₁ := by
    have := congrArg (· ^ 2) heq2
    rw [mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt (mul_nonneg h1p.le ha₁),
      Real.sq_sqrt (by positivity)] at this
    exact this
  exact ⟨mul_left_cancel₀ hp.ne' (by linarith), mul_left_cancel₀ h1p.ne' (by linarith)⟩

/-- Elementary Cauchy-Schwarz non-degradability theorem (`Final.tex:1574-1586, 1665`):
for all $p \in (0, 1)$ and $\gamma_1, \gamma_2 \in (0, 1)$ with $\gamma_1 + \gamma_2 > 1$,
the flagged amplitude-damping mixture $\Psi_{p, \gamma_1, \gamma_2}$ is **not degradable**. -/
theorem not_isDegradable_flaggedAmpDamp {p γ₁ γ₂ : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) (hsum : 1 < γ₁ + γ₂) :
    ¬ IsDegradable (flaggedAmpDamp p ⟨hp.1.le, hp.2.le⟩
      γ₁ ⟨hγ₁.1.le, hγ₁.2.le⟩ γ₂ ⟨hγ₂.1.le, hγ₂.2.le⟩) := by
  have hp_cc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have h1_cc : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.1.le, hγ₁.2.le⟩
  have h2_cc : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, hγ₂.2.le⟩
  have hV₁ := ampDampIsometry_isStinespring h1_cc
  have hV₂ := ampDampIsometry_isStinespring h2_cc
  let VΨ := flaggedMixtureIsometry p (ampDampIsometry γ₁) (ampDampIsometry γ₂)
  have hVΨ := flaggedMixtureIsometry_conjTranspose_mul hp_cc hV₁.1 hV₂.1
  have hΨ_iso : IsStinespringIsometry (flaggedAmpDamp p hp_cc γ₁ h1_cc γ₂ h2_cc) VΨ := by
    rw [flaggedAmpDamp_def]; exact flaggedMixtureIsometry_isStinespring hp_cc hV₁.2 hV₂.2
  rw [isDegradable_iff_isDegradableFor _ hVΨ hΨ_iso, isDegradableFor_iff,
    complementary_flaggedMixtureIsometry hp_cc hV₁.1 hV₂.1,
    complementary_ampDampIsometry h1_cc, complementary_ampDampIsometry h2_cc]
  rintro ⟨D, hD⟩
  let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i j 1
  let a (k l : Fin 2) : ℝ := (D (E l l ⊗ₖ E 0 0) (k, 0) (k, 0)).re
  let b (k l : Fin 2) : ℝ := (D (E l l ⊗ₖ E 0 0) (k, 1) (k, 1)).re
  let d (k l : Fin 2) : ℝ := (D (E l l ⊗ₖ E 1 1) (k, 1) (k, 1)).re
  let c (k l : Fin 2) : ℂ := D (E l l ⊗ₖ E 0 1) (k, 0) (k, 1)
  have hE_psd (i : Fin 2) : (E i i).PosSemidef := by
    let e : Fin 2 → ℂ := fun x ↦ if x = i then 1 else 0
    have he : E i i = Matrix.vecMulVec e (star e) := by
      ext x y; fin_cases i <;> fin_cases x <;> fin_cases y <;>
        simp [E, e, Matrix.vecMulVec_apply]
    exact he ▸ Matrix.posSemidef_vecMulVec_self_star e
  have hdiag_nn {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hM : M.PosSemidef)
      (q : Fin 2 × Fin 2) : 0 ≤ (M q q).re := by
    let v : Fin 2 × Fin 2 → ℂ := fun r ↦ if r = q then 1 else 0
    simpa [v, dotProduct, Matrix.mulVec] using
      (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
  have ha_nn (k l : Fin 2) : 0 ≤ a k l :=
    hdiag_nn (D.map_posSemidef ((hE_psd l).kronecker (hE_psd 0))) (k, 0)
  have hb_nn (k l : Fin 2) : 0 ≤ b k l :=
    hdiag_nn (D.map_posSemidef ((hE_psd l).kronecker (hE_psd 0))) (k, 1)
  have hd_nn (k l : Fin 2) : 0 ≤ d k l :=
    hdiag_nn (D.map_posSemidef ((hE_psd l).kronecker (hE_psd 1))) (k, 1)
  have hD_add (X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : D (X + Y) = D X + D Y :=
    D.toLinearMap.map_add X Y
  have hD_rsmul (r : ℝ) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : D (r • X) = r • D X := by
    change D.toLinearMap ((r : ℂ) • X) = (r : ℂ) • D.toLinearMap X; exact map_smul _ _ _
  have hD_csmul (z : ℂ) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : D (z • X) = z • D X :=
    D.toLinearMap.map_smul z X
  have hDE00 (k i j : Fin 2) :
      p * (D (E 0 0 ⊗ₖ E 0 0) (k, i) (k, j)).re +
        (1 - p) * (D (E 1 1 ⊗ₖ E 0 0) (k, i) (k, j)).re =
      (QuantumChannel.flaggedMixture p hp_cc (ampDampChannel (1 - γ₁) (mem_Icc_one_sub h1_cc))
        (ampDampChannel (1 - γ₂) (mem_Icc_one_sub h2_cc)) (E 0 0) (k, i) (k, j)).re := by
    have h := congrFun (congrArg DFunLike.coe hD) (E 0 0)
    rw [QuantumChannel.comp_apply, flaggedAmpDamp_apply, ampDamp_single_00, ampDamp_single_00,
      hD_add, hD_rsmul, hD_rsmul] at h
    have he := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ (M (k, i) (k, j)).re) h
    simpa [Complex.real_smul] using he
  have hb_zero (k l : Fin 2) : b k l = 0 := by
    have h0 := hDE00 k 1 1
    have hrhs : (QuantumChannel.flaggedMixture p hp_cc
        (ampDampChannel (1 - γ₁) (mem_Icc_one_sub h1_cc))
        (ampDampChannel (1 - γ₂) (mem_Icc_one_sub h2_cc)) (E 0 0) (k, 1) (k, 1)).re = 0 := by
      rw [QuantumChannel.flaggedMixture_apply, ampDamp_single_00, ampDamp_single_00]
      fin_cases k <;> simp
    rw [hrhs] at h0
    change p * b k 0 + (1 - p) * b k 1 = 0 at h0
    fin_cases l <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
       nlinarith [hp.1, sub_pos.mpr hp.2, hb_nn k 0, hb_nn k 1])
  have ha_eq0 : p * a 0 0 + (1 - p) * a 0 1 = p := by
    have h0 := hDE00 0 0 0
    have hrhs : (QuantumChannel.flaggedMixture p hp_cc
        (ampDampChannel (1 - γ₁) (mem_Icc_one_sub h1_cc))
        (ampDampChannel (1 - γ₂) (mem_Icc_one_sub h2_cc)) (E 0 0) (0, 0) (0, 0)).re = p := by
      rw [QuantumChannel.flaggedMixture_apply, ampDamp_single_00, ampDamp_single_00]; simp
    rwa [hrhs] at h0
  have ha_eq1 : p * a 1 0 + (1 - p) * a 1 1 = 1 - p := by
    have h0 := hDE00 1 0 0
    have hrhs : (QuantumChannel.flaggedMixture p hp_cc
        (ampDampChannel (1 - γ₁) (mem_Icc_one_sub h1_cc))
        (ampDampChannel (1 - γ₂) (mem_Icc_one_sub h2_cc)) (E 0 0) (1, 0) (1, 0)).re = 1 - p := by
      rw [QuantumChannel.flaggedMixture_apply, ampDamp_single_00, ampDamp_single_00]; simp
    rwa [hrhs] at h0
  have ha_sum (l : Fin 2) : a 0 l + a 1 l = 1 := by
    have htr := congrArg Complex.re (D.map_trace (E l l ⊗ₖ E 0 0))
    have htr_in : ((E l l ⊗ₖ E 0 0).trace).re = 1 := by
      rw [Matrix.trace_kronecker]; fin_cases l <;> simp [E]
    rw [htr_in] at htr
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_re] at htr
    change a 0 l + b 0 l + (a 1 l + b 1 l) = 1 at htr
    rw [hb_zero 0 l, hb_zero 1 l] at htr; linarith
  have hd_sum_le (l : Fin 2) : d 0 l + d 1 l ≤ 1 := by
    have htr := congrArg Complex.re (D.map_trace (E l l ⊗ₖ E 1 1))
    have htr_in : ((E l l ⊗ₖ E 1 1).trace).re = 1 := by
      rw [Matrix.trace_kronecker]; fin_cases l <;> simp [E]
    rw [htr_in] at htr
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_re] at htr
    have h00 := hdiag_nn (D.map_posSemidef ((hE_psd l).kronecker (hE_psd 1))) (0, 0)
    have h10 := hdiag_nn (D.map_posSemidef ((hE_psd l).kronecker (hE_psd 1))) (1, 0)
    change (D (E l l ⊗ₖ E 1 1) (0, 0) (0, 0)).re + d 0 l +
      ((D (E l l ⊗ₖ E 1 1) (1, 0) (1, 0)).re + d 1 l) = 1 at htr
    linarith
  have hd_eq (k : Fin 2) :
      p * (1 - γ₁) * d k 0 + (1 - p) * (1 - γ₂) * d k 1 =
        if k = 0 then p * γ₁ else (1 - p) * γ₂ := by
    have h := congrFun (congrArg DFunLike.coe hD) (E 1 1)
    rw [QuantumChannel.comp_apply, flaggedAmpDamp_apply, QuantumChannel.flaggedMixture_apply,
      ampDamp_single_11, ampDamp_single_11, ampDamp_single_11, ampDamp_single_11,
      Matrix.kronecker_add, Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul,
      Matrix.kronecker_smul, Matrix.kronecker_smul, hD_add, hD_rsmul, hD_rsmul,
      hD_add, hD_add, hD_rsmul, hD_rsmul, hD_rsmul, hD_rsmul] at h
    have he := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ (M (k, 1) (k, 1)).re) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      sub_sub_cancel] at he
    change p * (γ₁ * b k 0 + (1 - γ₁) * d k 0) + (1 - p) * (γ₂ * b k 1 + (1 - γ₂) * d k 1) = _ at he
    rw [hb_zero k 0, hb_zero k 1] at he
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply] at he; norm_num at he; linarith
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply] at he; norm_num at he; linarith
  have hc_eq (k : Fin 2) :
      p * Real.sqrt (1 - γ₁) * (c k 0).re + (1 - p) * Real.sqrt (1 - γ₂) * (c k 1).re =
        if k = 0 then p * Real.sqrt γ₁ else (1 - p) * Real.sqrt γ₂ := by
    have h := congrFun (congrArg DFunLike.coe hD) (E 0 1)
    rw [QuantumChannel.comp_apply, flaggedAmpDamp_apply, QuantumChannel.flaggedMixture_apply,
      ampDamp_single_01, ampDamp_single_01, ampDamp_single_01, ampDamp_single_01,
      Matrix.kronecker_smul, Matrix.kronecker_smul, hD_add, hD_rsmul, hD_rsmul,
      hD_csmul, hD_csmul] at h
    have he := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ (M (k, 0) (k, 1)).re) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Complex.real_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      sub_sub_cancel] at he
    change p * (Real.sqrt (1 - γ₁) * (c k 0).re) +
        (1 - p) * (Real.sqrt (1 - γ₂) * (c k 1).re) = _ at he
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at he
      norm_num at he; linarith
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at he
      norm_num at he; linarith
  obtain ⟨hd00, hd01⟩ := cauchy_schwarz_saturation hp.1 (sub_pos.mpr hp.2) hγ₁.1
    (sub_pos.mpr hγ₁.2) (sub_pos.mpr hγ₂.2) (ha_nn 0 0) (ha_nn 0 1) (hd_nn 0 0) (hd_nn 0 1)
    (choi_offdiag_re_le_sqrt D 0 0) (choi_offdiag_re_le_sqrt D 0 1) ha_eq0
    (by simpa using hd_eq 0) (by simpa using hc_eq 0)
  obtain ⟨hd10, hd11⟩ := cauchy_schwarz_saturation hp.1 (sub_pos.mpr hp.2) hγ₂.1
    (sub_pos.mpr hγ₁.2) (sub_pos.mpr hγ₂.2) (ha_nn 1 0) (ha_nn 1 1) (hd_nn 1 0) (hd_nn 1 1)
    (choi_offdiag_re_le_sqrt D 1 0) (choi_offdiag_re_le_sqrt D 1 1) ha_eq1
    (by simpa using hd_eq 1) (by simpa using hc_eq 1)
  have hineq0 : γ₁ * a 0 0 + γ₂ * (1 - a 0 0) ≤ 1 - γ₁ := by
    have hmul := mul_le_mul_of_nonneg_left (hd_sum_le 0) (sub_pos.mpr hγ₁.2).le
    rw [mul_add, mul_one, hd00, hd10] at hmul
    rw [show 1 - a 0 0 = a 1 0 by linarith [ha_sum 0]]
    exact hmul
  have hineq1 : γ₁ * a 0 1 + γ₂ * (1 - a 0 1) ≤ 1 - γ₂ := by
    have hmul := mul_le_mul_of_nonneg_left (hd_sum_le 1) (sub_pos.mpr hγ₂.2).le
    rw [mul_add, mul_one, hd01, hd11] at hmul
    rw [show 1 - a 0 1 = a 1 1 by linarith [ha_sum 1]]
    exact hmul
  have ha01_le1 : a 0 1 ≤ 1 := by linarith [ha_sum 1, ha_nn 1 1]
  rcases le_or_gt γ₂ γ₁ with hle | hlt
  · nlinarith [ha_nn 0 0]
  · nlinarith [ha01_le1]

/-- **Proposition 6.4 (Case 1) / Theorem 1.3 (Item 1)** (`Final.tex:221-224, 1652-1658`). -/
theorem isLessNoisy_flaggedAmpDamp_case1 {p γ₁ γ₂ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) (hsum : 1 < γ₁ + γ₂)
    (hp_lb :
      let h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.1.le, by linarith [hγ₁.2]⟩
      let h12 : 1 - γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hγ₂.2], by linarith [hγ₂.1]⟩
      let tg₁ := (1 - 2 * γ₁) / (1 - γ₁)
      let htg₁ : tg₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hγ₁.2]) (by linarith [hγ₁.2]),
          (div_le_one (by linarith [hγ₁.2])).mpr (by linarith [hγ₁.1])⟩
      (1 : ℝ≥0∞) / (1 + relExpansionCoeff (ampDampChannel γ₁ h1) (ampDampChannel (1 - γ₂) h12) *
          (1 - contractionCoeff (ampDampChannel tg₁ htg₁))) ≤ ENNReal.ofReal p) :
    IsLessNoisy (flaggedAmpDamp p hp γ₁ ⟨hγ₁.1.le, by linarith [hγ₁.2]⟩
      γ₂ ⟨hγ₂.1.le, hγ₂.2.le⟩) := by
  have h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.1.le, by linarith [hγ₁.2]⟩
  have h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, hγ₂.2.le⟩
  have h12_o : 1 - γ₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hγ₂.2], by linarith [hγ₂.1]⟩
  have h12 : 1 - γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨h12_o.1.le, h12_o.2.le⟩
  let tg₁ := (1 - 2 * γ₁) / (1 - γ₁)
  have htg₁_pos : 0 < tg₁ := div_pos (by linarith [hγ₁.2]) (by linarith [hγ₁.2])
  have htg₁_lt1 : tg₁ < 1 := (div_lt_one (by linarith [hγ₁.2])).mpr (by linarith [hγ₁.1])
  have htg₁ : tg₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨htg₁_pos.le, htg₁_lt1.le⟩
  let tg₂ := (1 - 2 * (1 - γ₂)) / (1 - (1 - γ₂))
  have h12_lt_half : 1 - γ₂ < 1 / 2 := by linarith [hγ₁.2, hsum]
  have htg₂ : tg₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by linarith [hγ₂.1]),
      (div_le_one (by linarith [hγ₂.1])).mpr (by linarith [hγ₂.2])⟩
  have hV₁ := ampDampIsometry_isStinespring h1
  have hV₂ := ampDampIsometry_isStinespring h12
  have hD₁ : (ampDampChannel tg₁ htg₁).comp (ampDampChannel γ₁ h1) =
      complementaryOfIsometry (ampDampIsometry γ₁) hV₁.1 := by
    rw [complementary_ampDampIsometry h1]
    exact ampDampChannel_comp_of_le_half hγ₁.1.le hγ₁.2.le
  have hD₂ : (ampDampChannel tg₂ htg₂).comp (ampDampChannel (1 - γ₂) h12) =
      complementaryOfIsometry (ampDampIsometry (1 - γ₂)) hV₂.1 := by
    rw [complementary_ampDampIsometry h12]
    exact ampDampChannel_comp_of_le_half h12_o.1.le h12_lt_half.le
  have hη_pos : 0 < relExpansionCoeff (ampDampChannel γ₁ h1) (ampDampChannel (1 - γ₂) h12) :=
    relExpansionCoeff_ampDamp_pos ⟨hγ₁.1, by linarith [hγ₁.2]⟩ h12_o
  have hD₁_lt : contractionCoeff (ampDampChannel tg₁ htg₁) < 1 := by
    have hle := (contractionCoeff_ampDampChannel_bounds htg₁).2
    have hrt : Real.sqrt (1 - tg₁) < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [htg₁_pos])
    exact lt_of_le_of_lt hle (by simpa using (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hrt)
  have hcomp2 : complementaryOfIsometry (ampDampIsometry (1 - γ₂)) hV₂.1 =
      ampDampChannel γ₂ h2 := by
    rw [complementary_ampDampIsometry h12]; ext X i j; simp [ampDampChannel_apply]
  have hmain := isLessNoisy_flaggedMixture (ampDampChannel γ₁ h1) (ampDampChannel (1 - γ₂) h12)
    hV₁.1 hV₂.1 hV₁.2 hV₂.2 hD₁ hD₂ hη_pos hD₁_lt hp hp_lb
  rwa [hcomp2, ← flaggedAmpDamp_def] at hmain

/-- Swapping the flag bit preserves `IsLessNoisy` for `QuantumChannel.flaggedMixture`. -/
private theorem isLessNoisy_flaggedMixture_swap {m n : Type}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (N₁ N₂ : QuantumChannel m n)
    (h : IsLessNoisy (QuantumChannel.flaggedMixture (1 - p) (mem_Icc_one_sub hp) N₂ N₁)) :
    IsLessNoisy (QuantumChannel.flaggedMixture p hp N₁ N₂) := by
  let S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
    Matrix.of fun a b ↦ if a.1 = 1 - b.1 ∧ a.2 = b.2 then 1 else 0
  have hS : Sᴴ * S = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [S, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [eq_comm]
  have hS_conj (X : Matrix m m ℂ) :
      QuantumChannel.flaggedMixture p hp N₁ N₂ X =
        S * QuantumChannel.flaggedMixture (1 - p) (mem_Icc_one_sub hp) N₂ N₁ X * Sᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [QuantumChannel.flaggedMixture_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      S, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Complex.real_smul,
      sub_sub_cancel]
    fin_cases a <;> fin_cases b <;> simp
  rw [isLessNoisy_iff] at h ⊢
  rcases h with ⟨e, _, _, V, hV, hV_iso, hln⟩
  let W : Matrix ((Fin 2 × n) × e) m ℂ := (S ⊗ₖ (1 : Matrix e e ℂ)) * V
  have hSW : (S ⊗ₖ (1 : Matrix e e ℂ))ᴴ * (S ⊗ₖ (1 : Matrix e e ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      one_mul, hS, Matrix.one_kronecker_one]
  have hW : Wᴴ * W = 1 := by
    dsimp [W]; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ V, hSW,
      Matrix.one_mul, hV]
  have hconj_entry (M : Matrix ((Fin 2 × n) × e) ((Fin 2 × n) × e) ℂ) (a b : Fin 2 × n)
      (f₁ f₂ : e) :
      ((S ⊗ₖ (1 : Matrix e e ℂ)) * M * (S ⊗ₖ (1 : Matrix e e ℂ))ᴴ) (a, f₁) (b, f₂) =
        ∑ c : Fin 2 × n, ∑ d : Fin 2 × n, S a c * M (c, f₁) (d, f₂) * star (S b d) := by
    have hmul1 (q : (Fin 2 × n) × e) :
        ((S ⊗ₖ (1 : Matrix e e ℂ)) * M) (a, f₁) q =
          ∑ c : Fin 2 × n, S a c * M (c, f₁) q := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single f₁ (fun g _ hg ↦ by
        simp [Matrix.kroneckerMap_apply, Ne.symm hg]) (by simp)]
      simp [Matrix.kroneckerMap_apply]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum2 :
        ∑ d : Fin 2 × n, ∑ g : e,
            ((S ⊗ₖ (1 : Matrix e e ℂ)) * M) (a, f₁) (d, g) *
              (S ⊗ₖ (1 : Matrix e e ℂ))ᴴ (d, g) (b, f₂) =
          ∑ d : Fin 2 × n, ((S ⊗ₖ (1 : Matrix e e ℂ)) * M) (a, f₁) (d, f₂) * star (S b d) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_eq_single f₂ (fun g _ hg ↦ by
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Ne.symm hg])
        (by simp)]
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [hsum2]
    simp_rw [hmul1, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hW_conj (X : Matrix m m ℂ) :
      W * X * Wᴴ = (S ⊗ₖ (1 : Matrix e e ℂ)) * (V * X * Vᴴ) * (S ⊗ₖ (1 : Matrix e e ℂ))ᴴ := by
    dsimp [W]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hW_iso : IsStinespringIsometry (QuantumChannel.flaggedMixture p hp N₁ N₂) W := by
    rw [isStinespringIsometry_iff]
    refine ⟨hW, fun X ↦ ?_⟩
    rw [hS_conj X, ((isStinespringIsometry_iff _ V).mp hV_iso).2 X, hW_conj X]
    ext a b
    rw [Matrix.partialTraceRight_apply]
    simp_rw [hconj_entry]
    conv_lhs =>
      rw [Matrix.mul_apply]
      arg 2; ext d
      rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
      arg 1; arg 2; ext c
      rw [Matrix.partialTraceRight_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext c
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
  have hcomp_eq : complementaryOfIsometry W hW = complementaryOfIsometry V hV := by
    ext X f₁ f₂
    rw [complementaryOfIsometry_apply, complementaryOfIsometry_apply,
      Matrix.partialTraceLeft_apply, Matrix.partialTraceLeft_apply, hW_conj X]
    simp_rw [hconj_entry]
    have hS1 (c d : Fin 2 × n) :
        ∑ a : Fin 2 × n, star (S a d) * S a c = if d = c then 1 else 0 := by
      have := congrFun (congrFun hS d) c
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner (d : Fin 2 × n) :
        ∑ a : Fin 2 × n, S a c * (V * X * Vᴴ) (c, f₁) (d, f₂) * star (S a d) =
          (if d = c then (1 : ℂ) else 0) * (V * X * Vᴴ) (c, f₁) (d, f₂) := by
      have : ∑ a : Fin 2 × n, S a c * (V * X * Vᴴ) (c, f₁) (d, f₂) * star (S a d) =
          ∑ a : Fin 2 × n, (star (S a d) * S a c) * (V * X * Vᴴ) (c, f₁) (d, f₂) :=
        Finset.sum_congr rfl fun a _ ↦ by ring
      rw [this, ← Finset.sum_mul, hS1 c d]
    simp_rw [hinner]
    rw [Finset.sum_eq_single c (fun d _ hd ↦ by simp [hd]) (by simp)]; simp
  refine ⟨e, inferInstance, inferInstance, W, hW, hW_iso, ?_⟩
  rw [hcomp_eq, isLessNoisyFor_def]
  intro χ _ _ q σ hq hqsum hσ
  have hcq_dm : (cqState q σ).IsDensityMatrix := isDensityMatrix_cqState hq hqsum hσ
  have hmi :
      ((QuantumChannel.flaggedMixture p hp N₁ N₂).tensorId χ (cqState q σ)).quantumMutualInfo =
      ((QuantumChannel.flaggedMixture (1 - p) (mem_Icc_one_sub hp) N₂ N₁).tensorId χ
        (cqState q σ)).quantumMutualInfo := by
    rw [quantumMutualInfo_flaggedMixture_tensorId hp N₁ N₂ hcq_dm,
      quantumMutualInfo_flaggedMixture_tensorId (mem_Icc_one_sub hp) N₂ N₁ hcq_dm, sub_sub_cancel]
    ring
  rw [hmi]
  rw [isLessNoisyFor_def] at hln
  exact hln χ q σ hq hqsum hσ

/-- **Proposition 6.4 (Case 2) / Theorem 1.3 (Item 2)** (`Final.tex:225-228, 1659-1662`). -/
theorem isLessNoisy_flaggedAmpDamp_case2 {p γ₁ γ₂ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hsum : 1 < γ₁ + γ₂)
    (hp_ub :
      let h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, by linarith [hγ₂.2]⟩
      let h11 : 1 - γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hγ₁.2], by linarith [hγ₁.1]⟩
      let tg₂ := (1 - 2 * γ₂) / (1 - γ₂)
      let htg₂ : tg₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hγ₂.2]) (by linarith [hγ₂.2]),
          (div_le_one (by linarith [hγ₂.2])).mpr (by linarith [hγ₂.1])⟩
      let A := relExpansionCoeff (ampDampChannel γ₂ h2) (ampDampChannel (1 - γ₁) h11) *
        (1 - contractionCoeff (ampDampChannel tg₂ htg₂))
      ENNReal.ofReal p ≤ A / (1 + A)) :
    IsLessNoisy (flaggedAmpDamp p hp γ₁ ⟨hγ₁.1.le, hγ₁.2.le⟩
      γ₂ ⟨hγ₂.1.le, by linarith [hγ₂.2]⟩) := by
  have h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, by linarith [hγ₂.2]⟩
  have h11 : 1 - γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hγ₁.2], by linarith [hγ₁.1]⟩
  let tg₂ := (1 - 2 * γ₂) / (1 - γ₂)
  have htg₂ : tg₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hγ₂.2]) (by linarith [hγ₂.2]),
      (div_le_one (by linarith [hγ₂.2])).mpr (by linarith [hγ₂.1])⟩
  set A := relExpansionCoeff (ampDampChannel γ₂ h2) (ampDampChannel (1 - γ₁) h11) *
    (1 - contractionCoeff (ampDampChannel tg₂ htg₂))
  have hlb : (1 : ℝ≥0∞) / (1 + A) ≤ ENNReal.ofReal (1 - p) := by
    by_cases hA : A = ⊤
    · simp [hA]
    · have h1A : 1 + A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hA⟩
      have h1A_pos : 0 < 1 + A := lt_of_lt_of_le zero_lt_one le_self_add
      have hsum_eq : (1 : ℝ≥0∞) / (1 + A) + A / (1 + A) = 1 := by
        rw [← ENNReal.add_div, ENNReal.div_self h1A_pos.ne' h1A]
      have hle_sum : (1 : ℝ≥0∞) / (1 + A) + ENNReal.ofReal p ≤ 1 :=
        (add_le_add le_rfl hp_ub).trans_eq hsum_eq
      have h1p : ENNReal.ofReal (1 - p) = 1 - ENNReal.ofReal p := by
        rw [ENNReal.ofReal_sub 1 hp.1, ENNReal.ofReal_one]
      rw [h1p]
      exact ENNReal.le_sub_of_add_le_right (by simp) hle_sum
  have hcase1 := isLessNoisy_flaggedAmpDamp_case1 (mem_Icc_one_sub hp) hγ₂ hγ₁ (by linarith) hlb
  have heq1 := flaggedAmpDamp_def (1 - p) (mem_Icc_one_sub hp) γ₂ h2 γ₁ ⟨hγ₁.1.le, hγ₁.2.le⟩
  have heq2 := flaggedAmpDamp_def p hp γ₁ ⟨hγ₁.1.le, hγ₁.2.le⟩ γ₂ h2
  rw [heq1] at hcase1
  rw [heq2]
  exact isLessNoisy_flaggedMixture_swap hp _ _ hcase1

/-- **Concrete witness (`Final.tex:231, 1670`)**: at $p = 3/4 = 0.75$, $\gamma_1 = 1/5 = 0.2$,
$\gamma_2 = 81/100 = 0.81$, the flagged amplitude-damping channel $\Psi_{p,\gamma_1,\gamma_2}$
is **(level-1) less noisy** and **not degradable**. -/
theorem flaggedAmpDamp_concrete_lessNoisy_not_degradable :
    let hp : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    let hγ₁ : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    let hγ₂ : (81 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    IsLessNoisy (flaggedAmpDamp (3 / 4) hp (1 / 5) hγ₁ (81 / 100) hγ₂) ∧
      ¬ IsDegradable (flaggedAmpDamp (3 / 4) hp (1 / 5) hγ₁ (81 / 100) hγ₂) := by
  intro hp hγ₁ hγ₂
  refine ⟨isLessNoisy_flaggedAmpDamp_case1 hp (by norm_num) (by norm_num) (by norm_num) ?_,
    not_isDegradable_flaggedAmpDamp (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  dsimp only
  have h19 : (1 - (81 / 100 : ℝ)) = 19 / 100 := by norm_num
  have hη_lb : ENNReal.ofReal (2 / 3) ≤
      relExpansionCoeff (ampDampChannel (1 / 5) hγ₁)
        (ampDampChannel (1 - 81 / 100) (by norm_num)) := by
    have hch : ampDampChannel (1 - 81 / 100) (by norm_num) =
        ampDampChannel (19 / 100) (by norm_num) := by
      ext X i j; simp [ampDampChannel_apply, h19]
    rw [hch]; exact two_thirds_le_relExpansionCoeff_ampDamp_point
  have hD_ub : contractionCoeff (ampDampChannel ((1 - 2 * (1 / 5 : ℝ)) / (1 - 1 / 5))
      (by norm_num)) ≤ ENNReal.ofReal (1 / 2) := by
    have hch : ampDampChannel ((1 - 2 * (1 / 5 : ℝ)) / (1 - 1 / 5)) (by norm_num) =
        ampDampChannel (3 / 4) (by norm_num) := by
      ext X i j; simp only [ampDampChannel_apply]; norm_num
    rw [hch]
    have hb := (contractionCoeff_ampDampChannel_bounds (γ := 3 / 4) (by norm_num)).2
    have hrt : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
      rw [show (1 - (3 / 4 : ℝ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hrt] at hb
  have h1sub : ENNReal.ofReal (1 / 2) ≤
      1 - contractionCoeff
        (ampDampChannel ((1 - 2 * (1 / 5 : ℝ)) / (1 - 1 / 5)) (by norm_num)) := by
    have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]; norm_num
    rw [← h1]; exact tsub_le_tsub_left hD_ub 1
  have hprod : ENNReal.ofReal (1 / 3) ≤
      relExpansionCoeff (ampDampChannel (1 / 5) hγ₁)
        (ampDampChannel (1 - 81 / 100) (by norm_num)) *
      (1 - contractionCoeff (ampDampChannel ((1 - 2 * (1 / 5 : ℝ)) / (1 - 1 / 5))
        (by norm_num))) := by
    calc ENNReal.ofReal (1 / 3) = ENNReal.ofReal (2 / 3) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul' hη_lb h1sub
  have hden : ENNReal.ofReal (4 / 3) ≤
      1 + relExpansionCoeff (ampDampChannel (1 / 5) hγ₁)
        (ampDampChannel (1 - 81 / 100) (by norm_num)) *
      (1 - contractionCoeff (ampDampChannel ((1 - 2 * (1 / 5 : ℝ)) / (1 - 1 / 5))
        (by norm_num))) := by
    calc ENNReal.ofReal (4 / 3) = 1 + ENNReal.ofReal (1 / 3) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ ≤ _ := add_le_add le_rfl hprod
  have hdiv : (1 : ℝ≥0∞) / ENNReal.ofReal (4 / 3) = ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [← hdiv]; exact ENNReal.div_le_div_left hden 1

/-- **Corollary 6.5** (`Final.tex:1667-1669`): for every pair $(\gamma_1, \gamma_2)$ in the
non-trivial open triangular region $\gamma_1 \in (0, 1/2)$, $\gamma_2 \in (0, 1)$,
$\gamma_1 + \gamma_2 > 1$, there exists $p_0 \in (0, 1)$ such that for every $p \in [p_0, 1)$,
$\Psi_{p, \gamma_1, \gamma_2}$ is less noisy and not degradable. -/
theorem corollary_six_five {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) (hsum : 1 < γ₁ + γ₂) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧
      ∀ (p : ℝ), p ∈ Set.Ico p₀ 1 → ∀ (hp_cc : p ∈ Set.Icc (0 : ℝ) 1),
        IsLessNoisy (flaggedAmpDamp p hp_cc
          γ₁ ⟨hγ₁.1.le, by linarith [hγ₁.2]⟩ γ₂ ⟨hγ₂.1.le, hγ₂.2.le⟩) ∧
        ¬ IsDegradable (flaggedAmpDamp p hp_cc
          γ₁ ⟨hγ₁.1.le, by linarith [hγ₁.2]⟩ γ₂ ⟨hγ₂.1.le, hγ₂.2.le⟩) := by
  have h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.1.le, by linarith [hγ₁.2]⟩
  have h12_o : 1 - γ₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hγ₂.2], by linarith [hγ₂.1]⟩
  have h12 : 1 - γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨h12_o.1.le, h12_o.2.le⟩
  let tg₁ := (1 - 2 * γ₁) / (1 - γ₁)
  have htg₁_pos : 0 < tg₁ := div_pos (by linarith [hγ₁.2]) (by linarith [hγ₁.2])
  have htg₁_lt1 : tg₁ < 1 := (div_lt_one (by linarith [hγ₁.2])).mpr (by linarith [hγ₁.1])
  have htg₁ : tg₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨htg₁_pos.le, htg₁_lt1.le⟩
  have hη_pos : 0 < relExpansionCoeff (ampDampChannel γ₁ h1) (ampDampChannel (1 - γ₂) h12) :=
    relExpansionCoeff_ampDamp_pos ⟨hγ₁.1, by linarith [hγ₁.2]⟩ h12_o
  have hD_lt : contractionCoeff (ampDampChannel tg₁ htg₁) < 1 := by
    have hle := (contractionCoeff_ampDampChannel_bounds htg₁).2
    have hrt : Real.sqrt (1 - tg₁) < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [htg₁_pos])
    exact lt_of_le_of_lt hle (by simpa using (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hrt)
  set A := relExpansionCoeff (ampDampChannel γ₁ h1) (ampDampChannel (1 - γ₂) h12) *
    (1 - contractionCoeff (ampDampChannel tg₁ htg₁))
  have hA_pos : 0 < A := ENNReal.mul_pos hη_pos.ne' (tsub_pos_of_lt hD_lt).ne'
  set c := (1 : ℝ≥0∞) / (1 + A)
  have hc_lt1 : c < 1 := by
    by_cases hA_top : A = ⊤
    · simp [c, hA_top]
    · have h1A_gt1 : (1 : ℝ≥0∞) < 1 + A := ENNReal.lt_add_right ENNReal.one_ne_top hA_pos.ne'
      have h1A_ntop : 1 + A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hA_top⟩
      exact (ENNReal.div_lt_iff (Or.inl (lt_trans zero_lt_one h1A_gt1).ne')
        (Or.inl h1A_ntop)).mpr (by simpa using h1A_gt1)
  have hc_ntop : c ≠ ⊤ := ne_top_of_lt (hc_lt1.trans ENNReal.one_lt_top)
  let p₀ : ℝ := max (1 / 2) c.toReal
  have hc_real_lt1 : c.toReal < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hc_lt1; simpa using this
  refine ⟨p₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) hc_real_lt1, fun p hp hp_cc ↦ ?_⟩
  have hp0 : 0 < p := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hp.1
  have hp_lb : c ≤ ENNReal.ofReal p := by
    calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_ntop).symm
      _ ≤ ENNReal.ofReal p₀ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
      _ ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp.1
  exact ⟨isLessNoisy_flaggedAmpDamp_case1 hp_cc hγ₁ hγ₂ hsum hp_lb,
    not_isDegradable_flaggedAmpDamp ⟨hp0, hp.2⟩ ⟨hγ₁.1, by linarith [hγ₁.2]⟩ hγ₂ hsum⟩

/-- **Case-1 Erratum counterexample for the literal $p_{\min}$ formula** (`Final.tex:1670`):
the printed expression has a minus sign in the denominator and evaluates to $81/43 > 1$ at
$(\gamma_1, \gamma_2) = (1/5, 81/100)$. -/
theorem pmin_literal_counterexample :
    let γ₁ : ℝ := 1 / 5
    let γ₂ : ℝ := 81 / 100
    let pmin_lit : ℝ :=
      1 / (1 - (1 - Real.sqrt (1 - (1 - 2 * γ₁) / (1 - γ₁))) *
        ((1 - γ₁) * (1 - γ₂) / (γ₁ * γ₂)))
    pmin_lit = 81 / 43 ∧ 1 < pmin_lit := by
  intro γ₁ γ₂ pmin_lit
  have hrt : Real.sqrt (1 - (1 - 2 * γ₁) / (1 - γ₁)) = 1 / 2 := by
    rw [show 1 - (1 - 2 * γ₁) / (1 - γ₁) = (1 / 2) ^ 2 by norm_num [γ₁],
      Real.sqrt_sq (by norm_num)]
  have hval : pmin_lit = 81 / 43 := by dsimp [pmin_lit]; rw [hrt]; norm_num [γ₁, γ₂]
  exact ⟨hval, by rw [hval]; norm_num⟩

end AmpDampApplication

end Papers.arxiv_2411_19890

end
