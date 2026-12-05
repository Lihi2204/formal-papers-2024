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

public import Papers.arxiv_2411_19890.Defs
public import Papers.arxiv_2411_19890.Channels
public import Papers.arxiv_2411_19890.ComparisonCriteria
public import Papers.arxiv_2411_19890.QubitBkm
public import Papers.arxiv_2411_19890.QubitChannelBkm

import PaperLib.InformationTheory.QuantumChannel.BkmMetric
import PaperLib.InformationTheory.QuantumChannel.DataProcessing
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Relative Expansion and Contraction for Dephasing Channels (`arXiv:2411.19890`)

Formalization of Section 5.2 and Table 1 rows 3–4 for generalized dephasing channels
$\Phi_\Gamma$ and qubit dephasing channels $\Phi_p$:
- Contraction coefficients and relative contraction bounds (`contractionCoeff_dephasing`,
  `contractionCoeff_qubitDephasing`, `one_le_relContractionCoeff_dephasing`,
  `relContractionCoeff_dephasing_eq_one_of_comp`,
  `relContractionCoeff_dephasing_eq_one_of_hadamard`, `relContractionCoeff_qubitDephasing_eq_one`,
  `relContractionCoeff_qubitDephasing_gt_one`, `relContractionCoeff_dephasing_counterexample`).
- Proposition 5.4 and Example 5.5 (`dephasingHatMatrix`, `prop_five_four_counterexample`,
  `example_five_five_counterexample_zero`, `example_five_five_counterexample_not_psd`,
  `prop_five_four_repaired`, `example_five_five_repaired`).
- Proposition 5.6 (`qubitDephasingChannel_blochState`, `relExpansionCoeff_qubitDephasing_pos`).

## Source correspondence

- `Final.tex:206-209` (`Table 1`, rows 3–4): `contractionCoeff_dephasing`,
  `contractionCoeff_qubitDephasing`, `relContractionCoeff_dephasing_eq_one_of_comp`,
  `relContractionCoeff_qubitDephasing_eq_one`, `relContractionCoeff_dephasing_counterexample`,
  `prop_five_four_repaired`, `relExpansionCoeff_qubitDephasing_pos`.
- `Final.tex:987-990`: `contractionCoeff_dephasing`, `contractionCoeff_qubitDephasing`,
  `one_le_relContractionCoeff_dephasing`, `relContractionCoeff_dephasing_eq_one_of_comp`,
  `relContractionCoeff_dephasing_counterexample`.
- `Final.tex:992-1009`:
  `dephasingHatMatrix`, `prop_five_four_counterexample`, `prop_five_four_repaired`.
- `Final.tex:1045-1056`:
  `example_five_five_counterexample_zero`, `example_five_five_counterexample_not_psd`,
  `example_five_five_repaired`.
- `Final.tex:1062-1160`: `qubitDephasingChannel_blochState`,
  `le_relExpansionCoeff_qubitDephasing_of_le`, `le_relExpansionCoeff_qubitDephasing_of_gt`,
  `relExpansionCoeff_qubitDephasing_pos`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set
open scoped ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Diagonal Witnesses and Contraction Coefficients -/

section ContractionCoeffs

private lemma exists_lt_of_lt_ofReal {x : ℝ≥0∞} {a : ℝ} (ha : 0 < a) (h : x < ENNReal.ofReal a) :
    ∃ c : ℝ, 0 < c ∧ c < a ∧ x ≤ ENNReal.ofReal c := by
  have hntop : x ≠ ⊤ := ne_top_of_lt h
  have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal ha.le] at h1
  refine ⟨max (a / 2) ((x.toReal + a) / 2), lt_of_lt_of_le (half_pos ha) (le_max_left _ _),
    max_lt (by linarith) (by linarith), ?_⟩
  conv_lhs => rw [← ENNReal.ofReal_toReal hntop]
  exact ENNReal.ofReal_le_ofReal
    (le_trans (by linarith [@ENNReal.toReal_nonneg x]) (le_max_right _ _))

private lemma dephasingChannel_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (Γ : Matrix m m ℂ) (hΓ : Γ.PosSemidef) (hd : ∀ i, Γ i i = 1) (f : m → ℂ) :
    dephasingChannel Γ hΓ hd (Matrix.diagonal f) = Matrix.diagonal f := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.hadamard_apply, hd, hij]

private lemma exists_distinct_diagonal_pair_ker_le (m : Type*) [Fintype m] [DecidableEq m]
    [Nontrivial m] :
    ∃ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      (∃ f g : m → ℂ, ρ = Matrix.diagonal f ∧ σ = Matrix.diagonal g) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne m
  let f : m → ℂ := fun k ↦ if k = i then 1 else 0
  let g : m → ℂ := fun _ ↦ ((Fintype.card m : ℝ)⁻¹ : ℂ)
  let ρ : Matrix m m ℂ := Matrix.diagonal f; let σ : Matrix m m ℂ := Matrix.diagonal g
  have hρ : ρ.IsDensityMatrix := by
    have hψ : star f ⬝ᵥ f = 1 := by simp [f, dotProduct]
    have heq : ρ = Matrix.vecMulVec f (star f) := by
      ext a b; by_cases hab : a = b
      · rw [hab]; by_cases hb : b = i <;> simp [ρ, f, Matrix.vecMulVec_apply, hb]
      · by_cases ha : a = i
        · have hb : b ≠ i := fun h ↦ hab (ha.trans h.symm)
          simp [ρ, f, Matrix.vecMulVec_apply, ha, hb, Ne.symm hb]
        · simp [ρ, f, Matrix.vecMulVec_apply, hab, ha]
    exact heq ▸ (Matrix.isPureState_vecMulVec hψ).isDensityMatrix
  have hσ_eq : σ = (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) := by
    ext a b; by_cases hab : a = b <;> simp [σ, g, hab, Complex.real_smul]
  have hne : ρ ≠ σ := fun h ↦ by
    have hjj := congrFun (congrFun h j) j
    simp only [ρ, f, hij.symm, ↓reduceIte, Matrix.diagonal_apply_eq, σ, g] at hjj
    exact (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne' (by exact_mod_cast hjj.symm)
  have hσpd : σ.PosDef := by
    rw [hσ_eq]; exact Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  exact ⟨ρ, σ, hρ, hσ_eq ▸ Matrix.isDensityMatrix_inv_card_smul_one, hne,
    by rw [LinearMap.ker_eq_bot.mpr hσpd.mulVec_injective]; exact bot_le, ⟨f, g, rfl, rfl⟩⟩

private lemma one_mem_relRatioSet_of_fix_diagonal {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    (hrel : ∃ ρ σ : Matrix m m ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      Matrix.relativeEntropy (N ρ) (N σ) = Matrix.relativeEntropy ρ σ ∧
      Matrix.relativeEntropy (M ρ) (M σ) = Matrix.relativeEntropy ρ σ) :
    (1 : ℝ≥0∞) ≤ relContractionCoeff N M := by
  obtain ⟨ρ, σ, hρ, hσ, hne, hker, hNeq, hMeq⟩ := hrel
  have hpos : 0 < Matrix.relativeEntropy ρ σ := hρ.relativeEntropy_pos_of_ne hσ hne
  have hntop : Matrix.relativeEntropy ρ σ ≠ ⊤ := by
    simpa [Matrix.relativeEntropy_eq_top_iff] using hker
  have h0 : (Matrix.relativeEntropy ρ σ).toENNReal ≠ 0 := fun h ↦
    (lt_irrefl (0 : EReal)) (lt_of_lt_of_le hpos (EReal.toENNReal_eq_zero_iff.mp h))
  have htop_enn : (Matrix.relativeEntropy ρ σ).toENNReal ≠ ⊤ := fun ht ↦ hntop (by
    cases h : Matrix.relativeEntropy ρ σ with
    | bot => simp [h] at ht | top => rfl | coe _ => simp [h] at ht)
  have hdisj : M ρ ≠ M σ ∨ N ρ ≠ N σ := Or.inl fun heq ↦
    hpos.ne' (by rw [← hMeq, heq, Matrix.relativeEntropy_self])
  have hmem : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
      (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ∈ relRatioSet N M := by
    rw [relRatioSet_def]
    exact ⟨ρ, σ, hρ, hσ, hne, hker, hdisj, fun ⟨h1, _⟩ ↦ hntop (hNeq ▸ h1), rfl⟩
  rw [relContractionCoeff_def, ← show (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
      (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal = 1 by
    rw [hNeq, hMeq, ENNReal.div_self h0 htop_enn]]
  exact le_csSup (OrderTop.bddAbove _) hmem

/-- **Contraction coefficient of any generalized dephasing channel** (`Final.tex:987-990`,
Table 1 row 3): for `[Nontrivial m]`, $\eta_{\Phi_\Gamma} = 1$. -/
theorem contractionCoeff_dephasing {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial m]
    (Γ : Matrix m m ℂ) (hΓ : Γ.PosSemidef) (hd : ∀ i, Γ i i = 1) :
    contractionCoeff (dephasingChannel Γ hΓ hd) = 1 := by
  refine le_antisymm (contractionCoeff_le_one _) ?_
  rw [contractionCoeff_def]; refine one_mem_relRatioSet_of_fix_diagonal _ _ ?_
  obtain ⟨ρ, σ, hρ, hσ, hne, hker, f, g, rfl, rfl⟩ := exists_distinct_diagonal_pair_ker_le m
  exact ⟨_, _, hρ, hσ, hne, hker,
    by rw [dephasingChannel_diagonal Γ hΓ hd f, dephasingChannel_diagonal Γ hΓ hd g], by simp⟩

/-- Contraction coefficient of any qubit dephasing channel (`Final.tex:987-990`, Table 1 row 4):
$\eta_{\Phi_p} = 1$. -/
theorem contractionCoeff_qubitDephasing {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 2) :
    contractionCoeff (qubitDephasingChannel p hp) = 1 := by
  rw [qubitDephasingChannel_def]
  exact contractionCoeff_dephasing _ (qubitDephasingMatrix_posSemidef hp)
    (qubitDephasingMatrix_diag p)

/-- Lower bound $\eta_{\Phi_{\Gamma_1}, \Phi_{\Gamma_2}} \ge 1$ for any pair of generalized
dephasing channels on `Nontrivial m` (`Final.tex:987-990`). -/
theorem one_le_relContractionCoeff_dephasing {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial m]
    (Γ₁ Γ₂ : Matrix m m ℂ) (h₁ : Γ₁.PosSemidef) (hd₁ : ∀ i, Γ₁ i i = 1)
    (h₂ : Γ₂.PosSemidef) (hd₂ : ∀ i, Γ₂ i i = 1) :
    1 ≤ relContractionCoeff (dephasingChannel Γ₁ h₁ hd₁) (dephasingChannel Γ₂ h₂ hd₂) := by
  refine one_mem_relRatioSet_of_fix_diagonal _ _ ?_
  obtain ⟨ρ, σ, hρ, hσ, hne, hker, f, g, rfl, rfl⟩ := exists_distinct_diagonal_pair_ker_le m
  exact ⟨_, _, hρ, hσ, hne, hker,
    by rw [dephasingChannel_diagonal Γ₁ h₁ hd₁ f, dephasingChannel_diagonal Γ₁ h₁ hd₁ g],
    by rw [dephasingChannel_diagonal Γ₂ h₂ hd₂ f, dephasingChannel_diagonal Γ₂ h₂ hd₂ g]⟩

/-- Repaired Table 1 row 3 (`Final.tex:206, 987-990`): when $\Phi_{\Gamma_1} = \mathcal{D} \circ
\Phi_{\Gamma_2}$ for a quantum channel $\mathcal{D}$,
$\eta_{\Phi_{\Gamma_1}, \Phi_{\Gamma_2}} = 1$. -/
theorem relContractionCoeff_dephasing_eq_one_of_comp {m : Type*} [Fintype m] [DecidableEq m]
    [Nontrivial m] (Γ₁ Γ₂ : Matrix m m ℂ) (h₁ : Γ₁.PosSemidef) (hd₁ : ∀ i, Γ₁ i i = 1)
    (h₂ : Γ₂.PosSemidef) (hd₂ : ∀ i, Γ₂ i i = 1)
    (hdeg : ∃ D : QuantumChannel m m,
      D.comp (dephasingChannel Γ₂ h₂ hd₂) = dephasingChannel Γ₁ h₁ hd₁) :
    relContractionCoeff (dephasingChannel Γ₁ h₁ hd₁) (dephasingChannel Γ₂ h₂ hd₂) = 1 := by
  refine le_antisymm ?_ (one_le_relContractionCoeff_dephasing Γ₁ Γ₂ h₁ hd₁ h₂ hd₂)
  obtain ⟨D, hD⟩ := hdeg; rw [← hD]
  simpa using relContractionCoeff_le_of_forall (D.comp (dephasingChannel Γ₂ h₂ hd₂))
    (dephasingChannel Γ₂ h₂ hd₂) zero_le_one fun ρ σ hρ hσ _ ↦ by
      simpa using D.relativeEntropy_map_le_of_isDensityMatrix
        ((dephasingChannel Γ₂ h₂ hd₂).map_isDensityMatrix hρ)
        ((dephasingChannel Γ₂ h₂ hd₂).map_isDensityMatrix hσ)

/-- Hadamard-factorization form of the repaired Table 1 row 3: if $\Gamma_1 = \Delta \odot
\Gamma_2$ for a PSD matrix $\Delta$ with diagonal `1`, then
$\eta_{\Phi_{\Gamma_1}, \Phi_{\Gamma_2}} = 1$. -/
theorem relContractionCoeff_dephasing_eq_one_of_hadamard {m : Type*} [Fintype m] [DecidableEq m]
    [Nontrivial m] (Γ₁ Γ₂ : Matrix m m ℂ) (h₁ : Γ₁.PosSemidef) (hd₁ : ∀ i, Γ₁ i i = 1)
    (h₂ : Γ₂.PosSemidef) (hd₂ : ∀ i, Γ₂ i i = 1)
    (hfac : ∃ Δ : Matrix m m ℂ, Δ.PosSemidef ∧ (∀ i, Δ i i = 1) ∧ Γ₁ = Δ.hadamard Γ₂) :
    relContractionCoeff (dephasingChannel Γ₁ h₁ hd₁) (dephasingChannel Γ₂ h₂ hd₂) = 1 := by
  obtain ⟨Δ, hΔ, hdΔ, rfl⟩ := hfac
  exact relContractionCoeff_dephasing_eq_one_of_comp _ Γ₂ h₁ hd₁ h₂ hd₂
    ⟨dephasingChannel Δ hΔ hdΔ, dephasingChannel_comp hΔ hdΔ h₂ hd₂⟩

/-- Composition law for qubit dephasing channels: $\Phi_q \circ \Phi_{p_2} = \Phi_{p_1}$
whenever $1 - p_1 = (1 - q)(1 - p_2)$. -/
theorem qubitDephasingChannel_comp {p₁ p₂ q : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 2) (hq : q ∈ Set.Icc (0 : ℝ) 2)
    (heq : 1 - p₁ = (1 - q) * (1 - p₂)) :
    (qubitDephasingChannel q hq).comp (qubitDephasingChannel p₂ hp₂) =
      qubitDephasingChannel p₁ hp₁ := by
  have hC : 1 - (p₁ : ℂ) = (1 - (q : ℂ)) * (1 - (p₂ : ℂ)) := by exact_mod_cast heq
  ext X i j
  rw [QuantumChannel.comp_apply, qubitDephasingChannel_apply, qubitDephasingChannel_apply,
    qubitDephasingChannel_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.isValue, ← mul_assoc, ← hC]

/-- Repaired Table 1 row 4 (`Final.tex:208, 987-990`): when $|1 - p_1| \le |1 - p_2|$ (for
instance $0 \le p_2 \le p_1 \le 1$), $\eta_{\Phi_{p_1}, \Phi_{p_2}} = 1$. -/
theorem relContractionCoeff_qubitDephasing_eq_one {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 2) (hdeg : |1 - p₁| ≤ |1 - p₂|) :
    relContractionCoeff (qubitDephasingChannel p₁ hp₁) (qubitDephasingChannel p₂ hp₂) = 1 := by
  rw [qubitDephasingChannel_def, qubitDephasingChannel_def]
  refine relContractionCoeff_dephasing_eq_one_of_comp _ _ _ _ _ _ ?_
  by_cases hp₂1 : p₂ = 1
  · have hp₁1 : p₁ = 1 := by linarith [show 1 - p₁ = 0 by simpa [hp₂1] using hdeg]
    refine ⟨qubitDephasingChannel 0 (by norm_num), ?_⟩
    rw [← qubitDephasingChannel_def, ← qubitDephasingChannel_def]
    exact qubitDephasingChannel_comp hp₁ hp₂ (by norm_num) (by simp [hp₁1, hp₂1])
  · let r : ℝ := (1 - p₁) / (1 - p₂)
    have hden : 1 - p₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hp₂1)
    have hr_abs : |r| ≤ 1 := by dsimp [r]; rw [abs_div, div_le_one (abs_pos.mpr hden)]; exact hdeg
    have hq_mem : 1 - r ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨by linarith [(abs_le.mp hr_abs).2], by linarith [(abs_le.mp hr_abs).1]⟩
    refine ⟨qubitDephasingChannel (1 - r) hq_mem, ?_⟩
    rw [← qubitDephasingChannel_def, ← qubitDephasingChannel_def]
    exact qubitDephasingChannel_comp hp₁ hp₂ hq_mem (by dsimp [r]; field_simp [hden]; ring)

/-- Strict lower bound on $\eta_{\Phi_{p_1}, \Phi_{p_2}}$ when $|1 - p_2| < |1 - p_1|$
($p_2 \ne 1$): $\left(\frac{1 - p_1}{1 - p_2}\right)^2 \le \eta_{\Phi_{p_1}, \Phi_{p_2}}$,
showing $\eta_{\Phi_{p_1}, \Phi_{p_2}} > 1$ whenever $0 \le p_1 < p_2 < 1$. -/
theorem relContractionCoeff_qubitDephasing_gt_one {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 2) (hp₂1 : p₂ ≠ 1) (hlt : |1 - p₂| < |1 - p₁|) :
    ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2) ≤
      relContractionCoeff (qubitDephasingChannel p₁ hp₁) (qubitDephasingChannel p₂ hp₂) ∧
    1 < relContractionCoeff (qubitDephasingChannel p₁ hp₁) (qubitDephasingChannel p₂ hp₂) := by
  let U : ℝ := ((1 - p₁) / (1 - p₂)) ^ 2
  have h1p₂ : 1 - p₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hp₂1)
  have hU_gt : 1 < U := by
    have hratio : 1 < |(1 - p₁) / (1 - p₂)| := by
      rw [abs_div, one_lt_div (abs_pos.mpr h1p₂)]; exact hlt
    simpa [U, sq_abs] using (by nlinarith [abs_nonneg ((1 - p₁) / (1 - p₂))] :
      1 < |(1 - p₁) / (1 - p₂)| ^ 2)
  have hU_pos : 0 < U := zero_lt_one.trans hU_gt
  have hle : ENNReal.ofReal U ≤
      relContractionCoeff (qubitDephasingChannel p₁ hp₁) (qubitDephasingChannel p₂ hp₂) := by
    by_contra hcon; push Not at hcon
    obtain ⟨C, hC_pos, hCU, hleC⟩ := exists_lt_of_lt_ofReal hU_pos hcon
    have hbkm := (relContractionCoeff_le_iff_bkmMetric
      (qubitDephasingChannel p₁ hp₁) (qubitDephasingChannel p₂ hp₂) hC_pos).mp hleC
    let σ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let X : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
    have hσ_pd : σ.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
    have hpt := hbkm σ X Matrix.isDensityMatrix_maxMixed_fin_two
      (TauCeti.isHermitian_pauli _) (TauCeti.trace_pauli _)
      (by rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]; exact bot_le)
    have hbkm_eval (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 2) :
        Matrix.bkmMetric (qubitDephasingChannel p hp σ) (qubitDephasingChannel p hp X) =
          ENNReal.ofReal (4 * (1 - p) ^ 2) := by
      have hσ_fix : qubitDephasingChannel p hp σ = σ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Complex.real_smul]
      have hX_map : qubitDephasingChannel p hp X = ((1 - p : ℝ) : ℂ) • X := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X, TauCeti.pauli_apply]
      have htr : RCLike.re (Xᴴ * X).trace = 2 := by
        rw [(TauCeti.isHermitian_pauli _).eq, TauCeti.trace_pauli_mul_pauli]
        simp [dotProduct, Fin.sum_univ_three]
      rw [hσ_fix, hX_map, Matrix.bkmMetric_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Matrix.PosSemidef.bkmMetric_smul_one (by norm_num : (0 : ℝ) < 1 / 2), htr,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    rw [hbkm_eval p₁ hp₁, hbkm_eval p₂ hp₂, ← ENNReal.ofReal_mul hC_pos.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hpt
    have hpos₂ : 0 < 4 * (1 - p₂) ^ 2 := mul_pos (by norm_num) (sq_pos_iff.mpr h1p₂)
    have hle_U : U ≤ C := ((div_le_iff₀ hpos₂).mpr hpt).trans_eq' (by dsimp [U]; field_simp [h1p₂])
    linarith
  exact ⟨hle, lt_of_lt_of_le (by simpa using (ENNReal.ofReal_lt_ofReal_iff hU_pos).mpr hU_gt) hle⟩

/-- Explicit counterexample to the unqualified Table 1 rows 3–4 claim (`Final.tex:206, 208,
987-990`) that $\eta_{\Phi, \Phi'} = 1$ for every pair of dephasing channels: for
$\Gamma_1 = \Gamma_{1/4}$ and $\Gamma_2 = \Gamma_{1/2}$,
$1 < \eta_{\Phi_{\Gamma_1}, \Phi_{\Gamma_2}}$. -/
theorem relContractionCoeff_dephasing_counterexample :
    let Γ₁ := qubitDephasingMatrix (1 / 4)
    let Γ₂ := qubitDephasingMatrix (1 / 2)
    Γ₁.PosSemidef ∧ Γ₂.PosSemidef ∧
      (∀ i, Γ₁ i i = 1) ∧ (∀ i, Γ₂ i i = 1) ∧
      (1 : ℝ≥0∞) < relContractionCoeff
        (dephasingChannel Γ₁ (qubitDephasingMatrix_posSemidef (by norm_num))
          (qubitDephasingMatrix_diag (1 / 4)))
        (dephasingChannel Γ₂ (qubitDephasingMatrix_posSemidef (by norm_num))
          (qubitDephasingMatrix_diag (1 / 2))) := by
  intro Γ₁ Γ₂
  refine ⟨qubitDephasingMatrix_posSemidef (by norm_num),
    qubitDephasingMatrix_posSemidef (by norm_num),
    qubitDephasingMatrix_diag _, qubitDephasingMatrix_diag _, ?_⟩
  dsimp only [Γ₁, Γ₂]; rw [← qubitDephasingChannel_def, ← qubitDephasingChannel_def]
  exact (relContractionCoeff_qubitDephasing_gt_one (p₁ := 1 / 4) (p₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

end ContractionCoeffs

/-! ### Proposition 5.4 and Example 5.5: Counterexamples and Sharp Repairs -/

section Prop54AndExample55

private lemma qubitDephasingMatrix_eq_of_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 2) :
    qubitDephasingMatrix p = !![(1 : ℂ), ((1 - p : ℝ) : ℂ); ((1 - p : ℝ) : ℂ), (1 : ℂ)] := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  have h : qubitDephasingChannel p hp J =
      !![(1 : ℂ), ((1 - p : ℝ) : ℂ); ((1 - p : ℝ) : ℂ), (1 : ℂ)] := by
    rw [qubitDephasingChannel_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  rw [qubitDephasingChannel_def] at h
  ext i j; simpa [dephasingChannel_apply, Matrix.hadamard_apply, J] using congrFun (congrFun h i) j

private lemma posSemidef_fin_two_symm_real {M : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (h00 : M 0 0 = (a : ℂ)) (h11 : M 1 1 = (a : ℂ)) (h01 : M 0 1 = (b : ℂ))
    (h10 : M 1 0 = (b : ℂ)) (ha : 0 ≤ a) (hab : |b| ≤ a) : M.PosSemidef := by
  have hH : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, h00, h11, h01, h10]
  rw [posSemidef_fin_two_iff hH, h00, h11, h01]
  refine ⟨by simp [ha], by simp [ha], ?_⟩
  simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa [sq] using sq_le_sq.mpr (by rwa [abs_of_nonneg ha])

private lemma hadamard_le_hadamard {m : Type*} {A B σ : Matrix m m ℂ}
    (hAB : A ≤ B) (hσ : σ.PosSemidef) : A.hadamard σ ≤ B.hadamard σ := by
  rw [Matrix.le_iff, show B.hadamard σ - A.hadamard σ = (B - A).hadamard σ by
    ext i j; simp [Matrix.hadamard_apply]; ring]
  exact (Matrix.le_iff.mp hAB).hadamard hσ

/-- The auxiliary matrix $\widehat{\Gamma}$ from Eq. `(eq:def)` (`Final.tex:998-1002`):
$\widehat{\Gamma}_{ij} = 0$ if $\Gamma'_{ij} = 0$, and
$\frac{\Gamma'_{ij} - (1 - \varepsilon)\Gamma_{ij}}{\varepsilon \Gamma'_{ij}}$ otherwise. -/
@[expose] def dephasingHatMatrix {m : Type*} (Γ Γ' : Matrix m m ℂ) (ε : ℝ) : Matrix m m ℂ :=
  Matrix.of fun i j ↦
    if Γ' i j = 0 then 0
    else (Γ' i j - ((1 - ε : ℝ) : ℂ) * Γ i j) / ((ε : ℂ) * Γ' i j)

/-- Definitional equation for `dephasingHatMatrix`. -/
theorem dephasingHatMatrix_def {m : Type*} (Γ Γ' : Matrix m m ℂ) (ε : ℝ) :
    dephasingHatMatrix Γ Γ' ε = Matrix.of fun i j ↦
      if Γ' i j = 0 then 0
      else (Γ' i j - ((1 - ε : ℝ) : ℂ) * Γ i j) / ((ε : ℂ) * Γ' i j) := rfl

/-- Entrywise evaluation of `dephasingHatMatrix`. -/
@[simp, grind =]
theorem dephasingHatMatrix_apply {m : Type*} (Γ Γ' : Matrix m m ℂ) (ε : ℝ) (i j : m) :
    dephasingHatMatrix Γ Γ' ε i j =
      if Γ' i j = 0 then 0
      else (Γ' i j - ((1 - ε : ℝ) : ℂ) * Γ i j) / ((ε : ℂ) * Γ' i j) := rfl

private lemma relExpansionCoeff_dephasing_eq_zero_of_one_zero_one
    (Γ : Matrix (Fin 2) (Fin 2) ℂ) (hΓ : Γ.PosSemidef) (hd : ∀ i, Γ i i = 1)
    (h01 : Γ 0 1 ≠ 0) :
    relExpansionCoeff
      (dephasingChannel (1 : Matrix (Fin 2) (Fin 2) ℂ) Matrix.PosSemidef.one (fun i ↦ by simp))
      (dephasingChannel Γ hΓ hd) = 0 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := blochState ![1, 0, 0]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ : ρ.IsDensityMatrix := by
    rw [blochState_isDensityMatrix_iff]; simp [dotProduct, Fin.sum_univ_three]
  have hσpd : σ.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσpd.mulVec_injective]; exact bot_le
  have hne : ρ ≠ σ := fun h ↦ by
    have h01' := congrFun (congrFun h 0) 1; simp [ρ, σ, blochState_apply] at h01'
  let N := dephasingChannel (1 : Matrix (Fin 2) (Fin 2) ℂ) Matrix.PosSemidef.one (fun i ↦ by simp)
  let M := dephasingChannel Γ hΓ hd
  have hNρ : N ρ = σ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, ρ, σ, Matrix.hadamard_apply, blochState_apply, Complex.real_smul]
  have hNσ : N σ = σ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, σ, Matrix.hadamard_apply, Complex.real_smul]
  have hMσ : M σ = σ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, σ, Matrix.hadamard_apply, hd, Complex.real_smul]
  have hMne : M ρ ≠ M σ := fun h ↦ by
    have h01' := congrFun (congrFun h 0) 1
    simp only [M, dephasingChannel_apply, Matrix.hadamard_apply, ρ, σ, blochState_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Matrix.smul_apply, Matrix.one_apply,
      zero_ne_one, ↓reduceIte, smul_zero] at h01'
    exact h01 ((mul_eq_zero.mp (by simpa using h01' : Γ 0 1 * (1 / 2 : ℂ) = 0)).resolve_right
      (by norm_num))
  have hMntop : Matrix.relativeEntropy (M ρ) (M σ) ≠ ⊤ := by
    rw [hMσ, ne_eq, Matrix.relativeEntropy_eq_top_iff, not_not,
      LinearMap.ker_eq_bot.mpr hσpd.mulVec_injective]
    exact bot_le
  have hmem : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
      (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ∈ relRatioSet N M := by
    rw [relRatioSet_def]
    exact ⟨ρ, σ, hρ, Matrix.isDensityMatrix_maxMixed_fin_two, hne, hker, Or.inl hMne,
      fun ⟨_, h2⟩ ↦ hMntop h2, rfl⟩
  have h0_eq : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
      (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal = 0 := by
    rw [hNρ, hNσ, Matrix.relativeEntropy_self]; simp
  rw [relExpansionCoeff_def]; exact le_antisymm (h0_eq ▸ sInf_le hmem) zero_le

/-- **Counterexample to literal Proposition 5.4** (`Final.tex:992-1009`): taking
$\Gamma = \begin{pmatrix} 1 & 1/5 \\ 1/5 & 1 \end{pmatrix}$, $\Gamma' = I_2$, and
$\varepsilon = 1/4$ satisfies every literal hypothesis of Proposition 5.4 (both PSD, entries in
$[0, 1]$, diagonal `1`, $(1 - \varepsilon)\Gamma \le \Gamma' \le (1 + \varepsilon)\Gamma$, and
$\widehat{\Gamma} = I_2$ PSD), yet $\widecheck{\eta}_{\Phi_{\Gamma'}, \Phi_\Gamma} = 0$. -/
theorem prop_five_four_counterexample :
    let Γ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1 / 5; 1 / 5, 1]
    let Γ' : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let ε : ℝ := 1 / 4
    ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (∀ hΓ : Γ.PosSemidef, ∀ hd : ∀ i, Γ i i = 1,
        ∀ hΓ' : Γ'.PosSemidef, ∀ hd' : ∀ i, Γ' i i = 1,
          relExpansionCoeff (dephasingChannel Γ' hΓ' hd') (dephasingChannel Γ hΓ hd) = 0) ∧
      Γ.PosSemidef ∧ Γ'.PosSemidef ∧
      (∀ i, Γ i i = 1) ∧ (∀ i, Γ' i i = 1) ∧
      (∀ i j, ∃ r ∈ Set.Icc (0 : ℝ) 1, Γ i j = (r : ℂ)) ∧
      (∀ i j, ∃ r ∈ Set.Icc (0 : ℝ) 1, Γ' i j = (r : ℂ)) ∧
      (1 - ε) • Γ ≤ Γ' ∧ Γ' ≤ (1 + ε) • Γ ∧
      dephasingHatMatrix Γ Γ' ε = 1 ∧ (dephasingHatMatrix Γ Γ' ε).PosSemidef ∧
      (0 : ℝ≥0∞) < ENNReal.ofReal ((1 - 2 * ε) * (1 - ε) / ((1 + 2 * ε) * (1 + ε))) := by
  intro Γ Γ' ε
  have hΓ_psd : Γ.PosSemidef := posSemidef_fin_two_symm_real (a := 1) (b := 1 / 5)
    (by simp [Γ]) (by simp [Γ]) (by simp [Γ]) (by simp [Γ]) (by norm_num) (by norm_num)
  have hlo : (1 - ε) • Γ ≤ Γ' := Matrix.le_iff.mpr <|
    posSemidef_fin_two_symm_real (a := 1 / 4) (b := -3 / 20)
      (by simp [Γ, Γ', ε, Complex.real_smul]) (by simp [Γ, Γ', ε, Complex.real_smul])
      (by simp [Γ, Γ', ε, Complex.real_smul]; norm_num)
      (by simp [Γ, Γ', ε, Complex.real_smul]; norm_num) (by norm_num) (by norm_num)
  have hhi : Γ' ≤ (1 + ε) • Γ := Matrix.le_iff.mpr <|
    posSemidef_fin_two_symm_real (a := 1 / 4) (b := 1 / 4)
      (by simp [Γ, Γ', ε, Complex.real_smul]) (by simp [Γ, Γ', ε, Complex.real_smul])
      (by simp [Γ, Γ', ε, Complex.real_smul]; norm_num)
      (by simp [Γ, Γ', ε, Complex.real_smul]; norm_num) (by norm_num) (by norm_num)
  have hhat : dephasingHatMatrix Γ Γ' ε = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dephasingHatMatrix_apply, Γ, Γ', ε]
  refine ⟨by dsimp [ε]; norm_num,
    (fun hΓ hd _ _ ↦ relExpansionCoeff_dephasing_eq_zero_of_one_zero_one Γ hΓ hd (by simp [Γ])),
    hΓ_psd, Matrix.PosSemidef.one, (fun i ↦ by fin_cases i <;> simp [Γ]), (fun i ↦ by simp [Γ']),
    ?_, ?_, hlo, hhi, hhat, hhat ▸ Matrix.PosSemidef.one,
    by rw [ENNReal.ofReal_pos]; dsimp [ε]; norm_num⟩
  · intro i j; fin_cases i <;> fin_cases j <;>
    [exact ⟨1, by simp, by simp [Γ]⟩; exact ⟨1 / 5, ⟨by norm_num, by norm_num⟩, by simp [Γ]⟩;
     exact ⟨1 / 5, ⟨by norm_num, by norm_num⟩, by simp [Γ]⟩; exact ⟨1, by simp, by simp [Γ]⟩]
  · intro i j; fin_cases i <;> fin_cases j <;>
    [exact ⟨1, by simp, by simp [Γ']⟩; exact ⟨0, by simp, by simp [Γ']⟩;
     exact ⟨0, by simp, by simp [Γ']⟩; exact ⟨1, by simp, by simp [Γ']⟩]

/-- **First counterexample to Example 5.5** (`Final.tex:1045-1056`): for $p = 4/5$, $p' = 1$,
$\varepsilon = 1/4$, we have $0 < p < p' \le (1 + \varepsilon)p$ and $p' \le 1$, yet
$\widecheck{\eta}_{\Phi_{p'}, \Phi_p} = 0$. -/
theorem example_five_five_counterexample_zero :
    let p : ℝ := 4 / 5
    let p' : ℝ := 1
    let ε : ℝ := 1 / 4
    0 < p ∧ p < p' ∧ p' ≤ (1 + ε) * p ∧ p' ≤ 1 ∧ ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      relExpansionCoeff (qubitDephasingChannel p' (by norm_num))
        (qubitDephasingChannel p (by norm_num)) = 0 := by
  intro p p' ε
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by dsimp [ε]; norm_num, ?_⟩
  have hΓ : qubitDephasingMatrix p = !![(1 : ℂ), (1 / 5 : ℂ); (1 / 5 : ℂ), (1 : ℂ)] := by
    rw [qubitDephasingMatrix_eq_of_mem (by norm_num)]; norm_num
  have hΓ' : qubitDephasingMatrix p' = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [qubitDephasingMatrix_eq_of_mem (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p']
  rw [qubitDephasingChannel_def, qubitDephasingChannel_def]
  have hch : dephasingChannel (qubitDephasingMatrix p')
      (qubitDephasingMatrix_posSemidef (by norm_num)) (qubitDephasingMatrix_diag p') =
      dephasingChannel (1 : Matrix (Fin 2) (Fin 2) ℂ) Matrix.PosSemidef.one (fun i ↦ by simp) := by
    ext X i j; simp [hΓ']
  rw [hch]
  exact relExpansionCoeff_dephasing_eq_zero_of_one_zero_one (qubitDephasingMatrix p)
    (qubitDephasingMatrix_posSemidef (by norm_num)) (qubitDephasingMatrix_diag p) (by simp [hΓ])

/-- **Second counterexample to Example 5.5** (`Final.tex:1045-1056`): even with $p' < 1$
($p = 3/4$, $p' = 15/16$, $\varepsilon = 1/4$), $\widehat{\Gamma}$ need not be positive
semidefinite ($\widehat{\Gamma}_{01} = -8$). -/
theorem example_five_five_counterexample_not_psd :
    let p : ℝ := 3 / 4
    let p' : ℝ := 15 / 16
    let ε : ℝ := 1 / 4
    0 < p ∧ p < p' ∧ p' ≤ (1 + ε) * p ∧ p' < 1 ∧ ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      ¬ (dephasingHatMatrix (qubitDephasingMatrix p) (qubitDephasingMatrix p') ε).PosSemidef := by
  intro p p' ε
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by dsimp [ε]; norm_num, fun hpsd ↦ ?_⟩
  have hΓ : qubitDephasingMatrix p = !![(1 : ℂ), (1 / 4 : ℂ); (1 / 4 : ℂ), (1 : ℂ)] := by
    rw [qubitDephasingMatrix_eq_of_mem (by norm_num)]; norm_num
  have hΓ' : qubitDephasingMatrix p' = !![(1 : ℂ), (1 / 16 : ℂ); (1 / 16 : ℂ), (1 : ℂ)] := by
    rw [qubitDephasingMatrix_eq_of_mem (by norm_num)]; norm_num
  let v : Fin 2 → ℂ := ![1, 1]
  have hv := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
  have hval : (star v ⬝ᵥ dephasingHatMatrix (qubitDephasingMatrix p)
      (qubitDephasingMatrix p') ε *ᵥ v).re = -14 := by
    simp only [dephasingHatMatrix_def, hΓ, hΓ', ε, v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  linarith

/-- **Repaired Proposition 5.4** (`Final.tex:992-1009`): adding the entrywise support hypothesis
$\Gamma'_{ij} = 0 \implies \Gamma_{ij} = 0$ ensures $\Phi_{\widehat{\Gamma}} \circ \Phi_{\Gamma'}
= \Phi_{\widetilde{\Gamma}}$ and yields
$\widecheck{\eta}_{\Phi_{\Gamma'}, \Phi_\Gamma} \ge
\frac{(1 - 2\varepsilon)(1 - \varepsilon)}{(1 + 2\varepsilon)(1 + \varepsilon)}$. -/
theorem prop_five_four_repaired {m : Type*} [Fintype m] [DecidableEq m]
    {Γ Γ' : Matrix m m ℂ} (hΓ : Γ.PosSemidef) (hd : ∀ i, Γ i i = 1)
    (hΓ' : Γ'.PosSemidef) (hd' : ∀ i, Γ' i i = 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hlo : (1 - ε) • Γ ≤ Γ') (hhi : Γ' ≤ (1 + ε) • Γ)
    (hhat : (dephasingHatMatrix Γ Γ' ε).PosSemidef)
    (hsupp : ∀ i j, Γ' i j = 0 → Γ i j = 0) :
    ENNReal.ofReal ((1 - 2 * ε) * (1 - ε) / ((1 + 2 * ε) * (1 + ε))) ≤
      relExpansionCoeff (dephasingChannel Γ' hΓ' hd') (dephasingChannel Γ hΓ hd) := by
  have hε0 : 0 < ε := hε.1
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have h12ε : 0 < 1 - 2 * ε := by linarith [hε.2]
  have h1pε : 0 < 1 + ε := by linarith
  have h1p2ε : 0 < 1 + 2 * ε := by linarith
  let wtΓ : Matrix m m ℂ := (ε⁻¹ : ℝ) • (Γ' - (1 - ε) • Γ)
  have hwt_psd : wtΓ.PosSemidef := (Matrix.le_iff.mp hlo).smul (inv_pos.mpr hε0).le
  have hwt_diag : ∀ i, wtΓ i i = 1 := fun i ↦ by
    simp only [wtΓ, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, hd i, hd' i, mul_one]
    push_cast; field_simp [hε0.ne']; ring
  let Φ : QuantumChannel m m := dephasingChannel wtΓ hwt_psd hwt_diag
  let D : QuantumChannel m m := dephasingChannel (dephasingHatMatrix Γ Γ' ε) hhat fun i ↦ by
    simp only [dephasingHatMatrix_apply, hd' i, one_ne_zero, ↓reduceIte, hd i, mul_one]
    push_cast; field_simp [hε0.ne']; ring
  have hN_mix : ∀ X : Matrix m m ℂ,
      dephasingChannel Γ' hΓ' hd' X = (1 - ε) • dephasingChannel Γ hΓ hd X + ε • Φ X := fun X ↦ by
    ext i j
    simp only [dephasingChannel_apply, Φ, Matrix.add_apply, Matrix.smul_apply,
      Matrix.hadamard_apply, wtΓ, Matrix.sub_apply, Complex.real_smul]
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
    push_cast; field_simp [hεC]; ring
  have hD_comp : D.comp (dephasingChannel Γ' hΓ' hd') = Φ := by
    ext X i j
    rw [QuantumChannel.comp_apply, dephasingChannel_apply, dephasingChannel_apply,
      dephasingChannel_apply]
    simp only [Matrix.hadamard_apply, dephasingHatMatrix_apply, wtΓ, Matrix.smul_apply,
      Matrix.sub_apply, Complex.real_smul]
    by_cases h0 : Γ' i j = 0
    · simp [h0, hsupp i j h0]
    · have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
      simp only [h0, ↓reduceIte]; push_cast; field_simp [hεC, h0]
  have hwt_le : wtΓ ≤ (2 : ℝ) • Γ := by
    rw [Matrix.le_iff, show (2 : ℝ) • Γ - wtΓ = (ε⁻¹ : ℝ) • ((1 + ε) • Γ - Γ') by
      ext i j; simp only [wtΓ, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
      push_cast; field_simp [hεC]; ring]
    exact (Matrix.le_iff.mp hhi).smul (inv_pos.mpr hε0).le
  have h2Γ_le_M : (2 : ℝ) • Γ ≤ (2 / (1 - ε)) • Γ' := by
    have h := (Matrix.le_iff.mp hlo).smul (div_pos two_pos h1ε).le
    rw [Matrix.le_iff]; convert h using 1
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    have h1εC : (1 - (ε : ℂ)) ≠ 0 := by exact_mod_cast h1ε.ne'
    push_cast; field_simp [h1εC]
  refine le_relExpansionCoeff_of_bkmMetric _ _ (by positivity) fun σ X hσ _ _ _ ↦ ?_
  have hD_bound : D (dephasingChannel Γ' hΓ' hd' σ) ≤
      (2 / (1 - ε)) • dephasingChannel Γ' hΓ' hd' σ := by
    rw [← QuantumChannel.comp_apply D _ σ, hD_comp]
    simpa [Φ, Matrix.smul_hadamard] using hadamard_le_hadamard (hwt_le.trans h2Γ_le_M) hσ.posSemidef
  have hM_le : dephasingChannel Γ' hΓ' hd' σ ≤ (1 + ε) • dephasingChannel Γ hΓ hd σ := by
    simpa [Matrix.smul_hadamard] using hadamard_le_hadamard hhi hσ.posSemidef
  have h1 := bkmMetric_comparison_dephasing (M := dephasingChannel Γ hΓ hd)
    (N := dephasingChannel Γ' hΓ' hd') (Φ := Φ) ⟨hε0, by linarith [hε.2]⟩ hN_mix hD_comp
    ((dephasingChannel Γ' hΓ' hd').map_isDensityMatrix hσ) (div_pos two_pos h1ε) hD_bound X
  have h2 := inv_mul_bkmMetric_le_of_le_smul ((dephasingChannel Γ' hΓ' hd').map_isDensityMatrix hσ)
    ((dephasingChannel Γ hΓ hd).map_isDensityMatrix hσ) h1pε hM_le (dephasingChannel Γ hΓ hd X)
  rw [show (1 - 2 * ε) * (1 - ε) / (1 + 2 / (1 - ε) * ε * (1 - ε)) =
      (1 - 2 * ε) * (1 - ε) / (1 + 2 * ε) by field_simp [h1ε.ne']] at h1
  calc ENNReal.ofReal ((1 - 2 * ε) * (1 - ε) / ((1 + 2 * ε) * (1 + ε))) *
        Matrix.bkmMetric (dephasingChannel Γ hΓ hd σ) (dephasingChannel Γ hΓ hd X)
      = ENNReal.ofReal ((1 - 2 * ε) * (1 - ε) / (1 + 2 * ε)) * (ENNReal.ofReal (1 + ε)⁻¹ *
          Matrix.bkmMetric (dephasingChannel Γ hΓ hd σ) (dephasingChannel Γ hΓ hd X)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [h1p2ε.ne', h1pε.ne']
    _ ≤ ENNReal.ofReal ((1 - 2 * ε) * (1 - ε) / (1 + 2 * ε)) *
          Matrix.bkmMetric (dephasingChannel Γ' hΓ' hd' σ) (dephasingChannel Γ hΓ hd X) :=
        mul_le_mul_of_nonneg_left h2 zero_le
    _ ≤ _ := h1

/-- **Repaired Example 5.5** (`Final.tex:1045-1056`): adding $p' - p \le
\frac{2\varepsilon}{1 + \varepsilon}(1 - p)$ to $0 < p < p' \le (1 + \varepsilon)p$ and
$\varepsilon \in (0, 1/2)$ guarantees $p' < 1$ and $\widehat{\Gamma} \ge 0$, yielding
$\widecheck{\eta}_{\Phi_{p'}, \Phi_p} \ge
\frac{(1 - 2\varepsilon)(1 - \varepsilon)}{(1 + 2\varepsilon)(1 + \varepsilon)}$. -/
theorem example_five_five_repaired {p p' ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 2)
    (hp' : p' ∈ Set.Icc (0 : ℝ) 2) (hp0 : 0 < p) (hpp' : p < p')
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hp'_up : p' ≤ (1 + ε) * p)
    (hp'_hat : p' - p ≤ (2 * ε / (1 + ε)) * (1 - p)) :
    p' < 1 ∧
      ENNReal.ofReal ((1 - 2 * ε) * (1 - ε) / ((1 + 2 * ε) * (1 + ε))) ≤
        relExpansionCoeff (qubitDephasingChannel p' hp') (qubitDephasingChannel p hp) := by
  have hε0 : 0 < ε := hε.1; have hε_half : ε < 1 / 2 := hε.2; have h1pε : 0 < 1 + ε := by linarith
  have hfrac_lt : 2 * ε / (1 + ε) < 1 := (div_lt_one h1pε).mpr (by linarith)
  have h1mp : 0 < 1 - p := (mul_pos_iff_of_pos_left (div_pos (by linarith) h1pε)).mp
    (lt_of_lt_of_le (sub_pos.mpr hpp') hp'_hat)
  have hp'_lt1 : p' < 1 := by
    have : p' - p < 1 * (1 - p) := lt_of_le_of_lt hp'_hat (mul_lt_mul_of_pos_right hfrac_lt h1mp)
    linarith
  refine ⟨hp'_lt1, ?_⟩
  have hΓ := qubitDephasingMatrix_eq_of_mem hp; have hΓ' := qubitDephasingMatrix_eq_of_mem hp'
  have hlo : (1 - ε) • qubitDephasingMatrix p ≤ qubitDephasingMatrix p' := Matrix.le_iff.mpr <|
    posSemidef_fin_two_symm_real (a := ε) (b := (1 - p') - (1 - ε) * (1 - p))
      (by simp [hΓ, hΓ', Complex.real_smul]) (by simp [hΓ, hΓ', Complex.real_smul])
      (by simp [hΓ, hΓ', Complex.real_smul]) (by simp [hΓ, hΓ', Complex.real_smul])
      hε0.le (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have hhi : qubitDephasingMatrix p' ≤ (1 + ε) • qubitDephasingMatrix p := Matrix.le_iff.mpr <|
    posSemidef_fin_two_symm_real (a := ε) (b := (1 + ε) * (1 - p) - (1 - p'))
      (by simp [hΓ, hΓ', Complex.real_smul]) (by simp [hΓ, hΓ', Complex.real_smul])
      (by simp [hΓ, hΓ', Complex.real_smul]) (by simp [hΓ, hΓ', Complex.real_smul])
      hε0.le (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have h1p' : 0 < 1 - p' := sub_pos.mpr hp'_lt1
  have hhat :
      (dephasingHatMatrix (qubitDephasingMatrix p) (qubitDephasingMatrix p') ε).PosSemidef := by
    have h1p'C : (1 - (p' : ℂ)) ≠ 0 := by exact_mod_cast h1p'.ne'
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
    refine posSemidef_fin_two_symm_real
      (a := 1) (b := ((1 - p') - (1 - ε) * (1 - p)) / (ε * (1 - p')))
      (by simp [dephasingHatMatrix_apply, hΓ, hΓ', hεC])
      (by simp [dephasingHatMatrix_apply, hΓ, hΓ', hεC])
      (by simp [dephasingHatMatrix_apply, hΓ, hΓ', h1p'C])
      (by simp [dephasingHatMatrix_apply, hΓ, hΓ', h1p'C]) zero_le_one ?_
    rw [abs_div, div_le_one (abs_pos.mpr (mul_pos hε0 h1p').ne'), abs_of_pos (mul_pos hε0 h1p')]
    have hmul : (1 + ε) * (p' - p) ≤ 2 * ε * (1 - p) := by
      have h := mul_le_mul_of_nonneg_left hp'_hat h1pε.le
      rwa [← mul_assoc, mul_div_cancel₀ _ h1pε.ne'] at h
    exact abs_le.mpr ⟨by linarith, by nlinarith⟩
  have hsupp : ∀ i j, qubitDephasingMatrix p' i j = 0 → qubitDephasingMatrix p i j = 0 := by
    intro i j hij; have h1p'C : (1 - (p' : ℂ)) ≠ 0 := by exact_mod_cast h1p'.ne'
    fin_cases i <;> fin_cases j <;> simp [hΓ', h1p'C] at hij
  rw [qubitDephasingChannel_def, qubitDephasingChannel_def]
  exact prop_five_four_repaired (qubitDephasingMatrix_posSemidef hp) (qubitDephasingMatrix_diag p)
    (qubitDephasingMatrix_posSemidef hp') (qubitDephasingMatrix_diag p') hε hlo hhi hhat hsupp

end Prop54AndExample55

/-! ### Proposition 5.6: Positivity of Qubit Dephasing Relative Expansion -/

section Prop56

private lemma fin3_dotProduct_self_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  refine lt_of_le_of_ne (by simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity)
    fun h0 ↦ hv ?_
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using h0.symm
  ext i; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma diag_vec_dot (a : ℝ) (v : Fin 3 → ℝ) :
    (Matrix.diagonal ![a, a, 1] *ᵥ v) ⬝ᵥ (Matrix.diagonal ![a, a, 1] *ᵥ v) =
      a ^ 2 * (v 0 ^ 2 + v 1 ^ 2) + v 2 ^ 2 := by
  simp [Fin.isValue, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]; ring

private lemma add_sq_le_two_mul (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma cauchy_two (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

/-- Action of the qubit dephasing channel $\Phi_p$ on Bloch states (`Final.tex:1074-1076`):
$\Phi_p(\rho(\vec{w})) = \rho(\mathrm{diag}(1 - p, 1 - p, 1)\vec{w})$. -/
theorem qubitDephasingChannel_blochState (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 2) (w : Fin 3 → ℝ) :
    qubitDephasingChannel p hp (blochState w) =
      blochState (Matrix.diagonal ![1 - p, 1 - p, 1] *ᵥ w) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.isValue, qubitDephasingChannel_apply, blochState_apply,
      Matrix.mulVec_diagonal] <;> ring

/-- Affine-map form of `qubitDephasingChannel_blochState` for `QubitChannelBkm`. -/
theorem qubitDephasingChannel_blochState_affine (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 2)
    (w : Fin 3 → ℝ) :
    qubitDephasingChannel p hp (blochState w) =
      blochState (Matrix.diagonal ![1 - p, 1 - p, 1] *ᵥ w + 0) := by
  rw [add_zero, qubitDephasingChannel_blochState]

/-- Case $p_1 \le p_2$ of Proposition 5.6: $\Phi_{p_2} = \Phi_q \circ \Phi_{p_1}$ with
$1 - q = \frac{1 - p_2}{1 - p_1} \in (0, 1]$, so $\widecheck{\eta}_{\Phi_{p_1}, \Phi_{p_2}} \ge 1$.
-/
theorem le_relExpansionCoeff_qubitDephasing_of_le {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) (hle : p₁ ≤ p₂) :
    (1 : ℝ≥0∞) ≤
      relExpansionCoeff (qubitDephasingChannel p₁ ⟨hp₁.1.le, by linarith [hp₁.2]⟩)
        (qubitDephasingChannel p₂ ⟨hp₂.1.le, by linarith [hp₂.2]⟩) := by
  let hp₁' : p₁ ∈ Set.Icc (0 : ℝ) 2 := ⟨hp₁.1.le, by linarith [hp₁.2]⟩
  let hp₂' : p₂ ∈ Set.Icc (0 : ℝ) 2 := ⟨hp₂.1.le, by linarith [hp₂.2]⟩
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁.2; have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂.2
  let q : ℝ := 1 - (1 - p₂) / (1 - p₁)
  have hdiv : (1 - p₂) / (1 - p₁) ≤ 1 := (div_le_one h1p₁).mpr (by linarith)
  have hq : q ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨by dsimp [q]; linarith, by dsimp [q]; linarith [div_nonneg h1p₂.le h1p₁.le]⟩
  have hcomp : (qubitDephasingChannel q hq).comp (qubitDephasingChannel p₁ hp₁') =
      qubitDephasingChannel p₂ hp₂' :=
    qubitDephasingChannel_comp hp₂' hp₁' hq (by dsimp [q]; field_simp [h1p₁.ne']; ring)
  simpa using le_relExpansionCoeff_of_forall _ _ zero_le_one fun ρ σ hρ hσ _ ↦ by
    rw [← hcomp, QuantumChannel.comp_apply, QuantumChannel.comp_apply, ENNReal.ofReal_one,
      EReal.coe_ennreal_one, one_mul]
    exact (qubitDephasingChannel q hq).relativeEntropy_map_le_of_isDensityMatrix
      ((qubitDephasingChannel p₁ hp₁').map_isDensityMatrix hρ)
      ((qubitDephasingChannel p₁ hp₁').map_isDensityMatrix hσ)

private lemma qubitDephasing_angle_bound {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) (hlt : p₂ < p₁) :
    let a₁ := 1 - p₁; let a₂ := 1 - p₂; let r₀ := a₁ / (2 * a₂)
    let K := 8 * (a₂ ^ 2 - a₁ ^ 2) ^ 2 / (a₂ ^ 2 * (p₂ * (2 - p₂)))
    let c₅ := max (4 / 3) (2 / (1 - qubitAuxF r₀) + K + 1)
    0 < c₅ ∧ ∀ w y : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 →
      Matrix.diagonal ![a₂, a₂, 1] *ᵥ y ≠ 0 →
      qubitAngleFactor (Matrix.diagonal ![a₂, a₂, 1] *ᵥ w) (Matrix.diagonal ![a₂, a₂, 1] *ᵥ y) ≤
        c₅ * qubitAngleFactor (Matrix.diagonal ![a₁, a₁, 1] *ᵥ w)
          (Matrix.diagonal ![a₁, a₁, 1] *ᵥ y) := by
  intro a₁ a₂ r₀ K c₅
  have ha₁ : 0 < a₁ := sub_pos.mpr hp₁.2; have ha₂ : 0 < a₂ := sub_pos.mpr hp₂.2
  have ha₁₂ : a₁ < a₂ := by dsimp [a₁, a₂]; linarith
  have hr₀_pos : 0 < r₀ := div_pos ha₁ (mul_pos two_pos ha₂)
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; rw [div_lt_one (mul_pos two_pos ha₂)]; linarith
  have h1fr₀ : 0 < 1 - qubitAuxF r₀ := sub_pos.mpr <| by
    simpa using strictAntiOn_qubitAuxF ⟨le_rfl, zero_le_one⟩ ⟨hr₀_pos.le, hr₀_lt.le⟩ hr₀_pos
  refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun w y hw hy₂ ↦ ?_⟩
  let w₁ := Matrix.diagonal ![a₁, a₁, 1] *ᵥ w; let w₂ := Matrix.diagonal ![a₂, a₂, 1] *ᵥ w
  let y₁ := Matrix.diagonal ![a₁, a₁, 1] *ᵥ y; let y₂ := Matrix.diagonal ![a₂, a₂, 1] *ᵥ y
  have hw₁_eq := diag_vec_dot a₁ w; have hw₂_eq := diag_vec_dot a₂ w
  have hy₁_eq := diag_vec_dot a₁ y; have hy₂_eq := diag_vec_dot a₂ y
  have hw₁₂ : w₁ ⬝ᵥ w₁ ≤ w₂ ⬝ᵥ w₂ := by rw [hw₁_eq, hw₂_eq]; gcongr
  have hw₂_le : w₂ ⬝ᵥ w₂ ≤ 1 := by
    rw [hw₂_eq]; have : a₂ ^ 2 ≤ 1 := by nlinarith [hp₂.1, hp₂.2]
    nlinarith [show w ⬝ᵥ w = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 by
      simp [dotProduct, Fin.sum_univ_three, sq], sq_nonneg (w 0), sq_nonneg (w 1)]
  have hw₁_le : w₁ ⬝ᵥ w₁ ≤ 1 := hw₁₂.trans hw₂_le
  have hw₁_nn : 0 ≤ w₁ ⬝ᵥ w₁ := by rw [hw₁_eq]; positivity
  have hQ₁_nn : 0 ≤ qubitAngleFactor w₁ y₁ :=
    le_trans (qubitAuxF_nonneg _) (qubitAuxF_le_qubitAngleFactor hw₁_le)
  by_cases hquarter : w₂ ⬝ᵥ w₂ ≤ 1 / 4
  · have haux_ge : 3 / 4 ≤ qubitAuxF (Real.sqrt (w₁ ⬝ᵥ w₁)) := by
      have h1 := one_sub_sq_le_qubitAuxF ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).mpr hw₁_le⟩
      rw [Real.sq_sqrt hw₁_nn] at h1; linarith [hw₁₂.trans hquarter]
    calc qubitAngleFactor w₂ y₂ ≤ 1 := qubitAngleFactor_le_one w₂ y₂
      _ ≤ (4 / 3) * qubitAngleFactor w₁ y₁ := by
          linarith [haux_ge.trans (qubitAuxF_le_qubitAngleFactor (v := y₁) hw₁_le)]
      _ ≤ c₅ * qubitAngleFactor w₁ y₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) hQ₁_nn
  · push Not at hquarter
    have hratio_sq : (a₁ / a₂) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos ha₂)]; exact sq_le_sq' (by linarith) ha₁₂.le
    have hscaled : (a₁ / a₂) ^ 2 * (w₂ ⬝ᵥ w₂) ≤ w₁ ⬝ᵥ w₁ := by
      rw [hw₁_eq, hw₂_eq, show (a₁ / a₂) ^ 2 * (a₂ ^ 2 * (w 0 ^ 2 + w 1 ^ 2) + w 2 ^ 2) =
          a₁ ^ 2 * (w 0 ^ 2 + w 1 ^ 2) + (a₁ / a₂) ^ 2 * w 2 ^ 2 by field_simp [ha₂.ne']]
      linarith [mul_le_of_le_one_left (sq_nonneg (w 2)) hratio_sq]
    have hr₀_eq : r₀ ^ 2 = (a₁ / a₂) ^ 2 * (1 / 4) := by dsimp [r₀]; ring
    have hw₁_pos : r₀ ^ 2 ≤ w₁ ⬝ᵥ w₁ :=
      le_trans (hr₀_eq ▸ mul_le_mul_of_nonneg_left hquarter.le (sq_nonneg _)) hscaled
    have hr₁_ge : r₀ ≤ Real.sqrt (w₁ ⬝ᵥ w₁) :=
      (Real.sqrt_sq hr₀_pos.le).symm.trans_le (Real.sqrt_le_sqrt hw₁_pos)
    have hr₁_le : Real.sqrt (w₁ ⬝ᵥ w₁) ≤ 1 := (Real.sqrt_le_one).mpr hw₁_le
    have hr₂_le : Real.sqrt (w₂ ⬝ᵥ w₂) ≤ 1 := (Real.sqrt_le_one).mpr hw₂_le
    have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by
      rw [h0, dotProduct_zero] at hw₁_pos; linarith [sq_pos_of_pos hr₀_pos]
    have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hquarter; linarith
    have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ hy₂ <| by
      ext i; have hi := congrFun h0 i
      fin_cases i <;> simp [y₁, Matrix.mulVec_diagonal, ha₁.ne'] at hi ⊢ <;> simp [hi]
    have hy₁_pos : 0 < y₁ ⬝ᵥ y₁ := fin3_dotProduct_self_pos hy₁_ne
    have hw₁_p : 0 < w₁ ⬝ᵥ w₁ := lt_of_lt_of_le (sq_pos_of_pos hr₀_pos) hw₁_pos
    have hw₂_p : 0 < w₂ ⬝ᵥ w₂ := by linarith
    have hy₁₂ : y₁ ⬝ᵥ y₁ ≤ y₂ ⬝ᵥ y₂ := by rw [hy₁_eq, hy₂_eq]; gcongr
    have hy₂_pos : 0 < y₂ ⬝ᵥ y₂ := lt_of_lt_of_le hy₁_pos hy₁₂
    have hwy_eq : w₂ ⬝ᵥ y₂ = w₁ ⬝ᵥ y₁ + (a₂ ^ 2 - a₁ ^ 2) * (w 0 * y 0 + w 1 * y 1) := by
      simp [w₁, w₂, y₁, y₂, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]; ring
    have hwy_sq : (w₂ ⬝ᵥ y₂) ^ 2 ≤
        2 * (w₁ ⬝ᵥ y₁) ^ 2 + 2 * (a₂ ^ 2 - a₁ ^ 2) ^ 2 * (w 0 * y 0 + w 1 * y 1) ^ 2 := by
      rw [hwy_eq]; exact (add_sq_le_two_mul _ _).trans_eq (by ring)
    have hp₂_fac : 0 < p₂ * (2 - p₂) := mul_pos hp₂.1 (by linarith [hp₂.2])
    have hf₂_nn : 0 ≤ qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) := qubitAuxF_nonneg _
    have hw01_bound : w 0 ^ 2 + w 1 ^ 2 ≤
        (1 / (p₂ * (2 - p₂))) * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) := by
      have h1w₂ : 1 - w₂ ⬝ᵥ w₂ = (1 - w ⬝ᵥ w) + p₂ * (2 - p₂) * (w 0 ^ 2 + w 1 ^ 2) := by
        rw [hw₂_eq]; simp [dotProduct, Fin.sum_univ_three, sq, a₂]; ring
      have h1w₂_le := one_sub_sq_le_qubitAuxF ⟨Real.sqrt_nonneg _, hr₂_le⟩
      rw [Real.sq_sqrt (by linarith)] at h1w₂_le
      calc w 0 ^ 2 + w 1 ^ 2
          = (1 / (p₂ * (2 - p₂))) * (p₂ * (2 - p₂) * (w 0 ^ 2 + w 1 ^ 2)) := by
            rw [one_div, ← mul_assoc, inv_mul_cancel₀ hp₂_fac.ne', one_mul]
        _ ≤ (1 / (p₂ * (2 - p₂))) * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) :=
            mul_le_mul_of_nonneg_left (le_trans (by linarith [sub_nonneg.mpr hw]) h1w₂_le)
              (by positivity)
    have hy01_bound : (y 0 ^ 2 + y 1 ^ 2) / (y₂ ⬝ᵥ y₂) ≤ 1 / a₂ ^ 2 := by
      rw [div_le_div_iff₀ hy₂_pos (sq_pos_of_pos ha₂), one_mul, hy₂_eq]
      linarith [sq_nonneg (y 2)]
    have hcos_bound : (w₂ ⬝ᵥ y₂) ^ 2 / ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂)) ≤
        2 * ((w₁ ⬝ᵥ y₁) ^ 2 / ((w₁ ⬝ᵥ w₁) * (y₁ ⬝ᵥ y₁))) +
          K * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) := by
      have hterm1 : 2 * (w₁ ⬝ᵥ y₁) ^ 2 / ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂)) ≤
          2 * ((w₁ ⬝ᵥ y₁) ^ 2 / ((w₁ ⬝ᵥ w₁) * (y₁ ⬝ᵥ y₁))) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
          (mul_pos hw₁_p hy₁_pos) (mul_le_mul hw₁₂ hy₁₂ hy₁_pos.le hw₂_p.le)) zero_le_two
      have hcs2 := cauchy_two (w 0) (w 1) (y 0) (y 1)
      have hw₂_inv : (w₂ ⬝ᵥ w₂)⁻¹ ≤ 4 := by rw [inv_eq_one_div, div_le_iff₀ hw₂_p]; linarith
      have hprod_le : (w 0 * y 0 + w 1 * y 1) ^ 2 / ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂)) ≤
          4 * ((1 / (p₂ * (2 - p₂))) * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂))) * (1 / a₂ ^ 2) := by
        calc (w 0 * y 0 + w 1 * y 1) ^ 2 / ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂))
            = (w₂ ⬝ᵥ w₂)⁻¹ * ((w 0 * y 0 + w 1 * y 1) ^ 2 / (y₂ ⬝ᵥ y₂)) := by ring
          _ ≤ (w₂ ⬝ᵥ w₂)⁻¹ * ((w 0 ^ 2 + w 1 ^ 2) * ((y 0 ^ 2 + y 1 ^ 2) / (y₂ ⬝ᵥ y₂))) :=
              mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hcs2 hy₂_pos.le).trans_eq
                (mul_div_assoc _ _ _)) (inv_nonneg.mpr hw₂_p.le)
          _ ≤ 4 * (((1 / (p₂ * (2 - p₂))) * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂))) * (1 / a₂ ^ 2)) :=
              mul_le_mul hw₂_inv (mul_le_mul hw01_bound hy01_bound (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring
      have hterm2 : 2 * (a₂ ^ 2 - a₁ ^ 2) ^ 2 * (w 0 * y 0 + w 1 * y 1) ^ 2 /
            ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂)) ≤ K * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) := by
        calc 2 * (a₂ ^ 2 - a₁ ^ 2) ^ 2 * (w 0 * y 0 + w 1 * y 1) ^ 2 / ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂))
            = 2 * (a₂ ^ 2 - a₁ ^ 2) ^ 2 *
                ((w 0 * y 0 + w 1 * y 1) ^ 2 / ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂))) := by ring
          _ ≤ 2 * (a₂ ^ 2 - a₁ ^ 2) ^ 2 *
                (4 * ((1 / (p₂ * (2 - p₂))) * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂))) * (1 / a₂ ^ 2)) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = K * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) := by
              dsimp [K]; field_simp [hp₂_fac.ne', ha₂.ne']; ring
      calc (w₂ ⬝ᵥ y₂) ^ 2 / ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂))
          ≤ (2 * (w₁ ⬝ᵥ y₁) ^ 2 + 2 * (a₂ ^ 2 - a₁ ^ 2) ^ 2 * (w 0 * y 0 + w 1 * y 1) ^ 2) /
              ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂)) :=
            div_le_div_of_nonneg_right hwy_sq (mul_pos hw₂_p hy₂_pos).le
        _ = 2 * (w₁ ⬝ᵥ y₁) ^ 2 / ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂)) +
              2 * (a₂ ^ 2 - a₁ ^ 2) ^ 2 * (w 0 * y 0 + w 1 * y 1) ^ 2 /
                ((w₂ ⬝ᵥ w₂) * (y₂ ⬝ᵥ y₂)) := by ring
        _ ≤ _ := add_le_add hterm1 hterm2
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    have hQ₂_le : qubitAngleFactor w₂ y₂ ≤
        2 * ((w₁ ⬝ᵥ y₁) ^ 2 / ((w₁ ⬝ᵥ w₁) * (y₁ ⬝ᵥ y₁))) +
          (K + 1) * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) := by
      rw [qubitAngleFactor_of_ne_zero hw₂_ne hy₂]
      have h1 := mul_le_mul hcos_bound (by linarith : 1 - qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) ≤ 1)
        (sub_nonneg.mpr (qubitAuxF_le_one _)) (by positivity)
      linarith
    have hf_r₀_anti :=
      antitoneOn_qubitAuxF ⟨hr₀_pos.le, hr₀_lt.le⟩ ⟨hr₀_pos.le.trans hr₁_ge, hr₁_le⟩ hr₁_ge
    have hcos₁_bound : (w₁ ⬝ᵥ y₁) ^ 2 / ((w₁ ⬝ᵥ w₁) * (y₁ ⬝ᵥ y₁)) ≤
        (1 - qubitAuxF r₀)⁻¹ * qubitAngleFactor w₁ y₁ := by
      rw [qubitAngleFactor_of_ne_zero hw₁_ne hy₁_ne, inv_mul_eq_div, le_div_iff₀ h1fr₀]
      have hsub : 1 - qubitAuxF r₀ ≤ 1 - qubitAuxF (Real.sqrt (w₁ ⬝ᵥ w₁)) := by linarith
      have hcos₁_nn : 0 ≤ (w₁ ⬝ᵥ y₁) ^ 2 / ((w₁ ⬝ᵥ w₁) * (y₁ ⬝ᵥ y₁)) := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left hsub hcos₁_nn)
        (le_add_of_nonneg_right (qubitAuxF_nonneg _))
    have hf₂_le_Q₁ : qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) ≤ qubitAngleFactor w₁ y₁ :=
      (antitoneOn_qubitAuxF ⟨Real.sqrt_nonneg _, hr₁_le⟩ ⟨Real.sqrt_nonneg _, hr₂_le⟩
        (Real.sqrt_le_sqrt hw₁₂)).trans (qubitAuxF_le_qubitAngleFactor hw₁_le)
    have h1 : 2 * ((w₁ ⬝ᵥ y₁) ^ 2 / ((w₁ ⬝ᵥ w₁) * (y₁ ⬝ᵥ y₁))) ≤
        (2 / (1 - qubitAuxF r₀)) * qubitAngleFactor w₁ y₁ := by
      calc 2 * ((w₁ ⬝ᵥ y₁) ^ 2 / ((w₁ ⬝ᵥ w₁) * (y₁ ⬝ᵥ y₁)))
          ≤ 2 * ((1 - qubitAuxF r₀)⁻¹ * qubitAngleFactor w₁ y₁) :=
            mul_le_mul_of_nonneg_left hcos₁_bound zero_le_two
        _ = (2 / (1 - qubitAuxF r₀)) * qubitAngleFactor w₁ y₁ := by ring
    have h2 : (K + 1) * qubitAuxF (Real.sqrt (w₂ ⬝ᵥ w₂)) ≤ (K + 1) * qubitAngleFactor w₁ y₁ :=
      mul_le_mul_of_nonneg_left hf₂_le_Q₁ (by linarith)
    exact (by linarith : qubitAngleFactor w₂ y₂ ≤
      (2 / (1 - qubitAuxF r₀) + K + 1) * qubitAngleFactor w₁ y₁).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ₁_nn)

/-- Case $p_2 < p_1$ of Proposition 5.6 (`Final.tex:1062-1160`): constructive positive lower
bound on $\widecheck{\eta}_{\Phi_{p_1}, \Phi_{p_2}}$ via Lemma 4.5. -/
theorem le_relExpansionCoeff_qubitDephasing_of_gt {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) (hlt : p₂ < p₁) :
    ∃ c : ℝ, 0 < c ∧
      ENNReal.ofReal c ≤
        relExpansionCoeff (qubitDephasingChannel p₁ ⟨hp₁.1.le, by linarith [hp₁.2]⟩)
          (qubitDephasingChannel p₂ ⟨hp₂.1.le, by linarith [hp₂.2]⟩) := by
  let hp₁' : p₁ ∈ Set.Icc (0 : ℝ) 2 := ⟨hp₁.1.le, by linarith [hp₁.2]⟩
  let hp₂' : p₂ ∈ Set.Icc (0 : ℝ) 2 := ⟨hp₂.1.le, by linarith [hp₂.2]⟩
  let a₁ := 1 - p₁; let a₂ := 1 - p₂
  have ha₁ : 0 < a₁ := sub_pos.mpr hp₁.2; have ha₂ : 0 < a₂ := sub_pos.mpr hp₂.2
  have ha₁₂ : a₁ < a₂ := by dsimp [a₁, a₂]; linarith
  let c₁ := a₂ / a₁; let c₄ := p₂ * (2 - p₂) / (p₁ * (2 - p₁))
  have hc₁ : 0 < c₁ := div_pos ha₂ ha₁
  have hc₄ : 0 < c₄ :=
    div_pos (mul_pos hp₂.1 (by linarith [hp₂.2])) (mul_pos hp₁.1 (by linarith [hp₁.2]))
  obtain ⟨hc₅, h3⟩ := qubitDephasing_angle_bound hp₁ hp₂ hlt
  let c₅ := max (4 / 3) (2 / (1 - qubitAuxF (a₁ / (2 * a₂))) +
    8 * (a₂ ^ 2 - a₁ ^ 2) ^ 2 / (a₂ ^ 2 * (p₂ * (2 - p₂))) + 1)
  refine ⟨c₄ / (c₁ ^ 2 * c₅), by positivity, ?_⟩
  refine qubit_le_relExpansionCoeff (qubitDephasingChannel p₁ hp₁') (qubitDephasingChannel p₂ hp₂')
    (Matrix.diagonal ![a₁, a₁, 1]) (Matrix.diagonal ![a₂, a₂, 1]) 0 0
    (fun w _ ↦ qubitDephasingChannel_blochState_affine p₁ hp₁' w)
    (fun w _ ↦ qubitDephasingChannel_blochState_affine p₂ hp₂' w)
    hc₁ hc₄ hc₅ ?_ ?_ (fun w y hw hy₂ ↦ by simpa using h3 w y hw hy₂)
  · intro y
    have hsq : (Matrix.diagonal ![a₂, a₂, 1] *ᵥ y) ⬝ᵥ (Matrix.diagonal ![a₂, a₂, 1] *ᵥ y) ≤
        c₁ ^ 2 * ((Matrix.diagonal ![a₁, a₁, 1] *ᵥ y) ⬝ᵥ
          (Matrix.diagonal ![a₁, a₁, 1] *ᵥ y)) := by
      rw [diag_vec_dot, diag_vec_dot, mul_add (c₁ ^ 2)]
      have hc₁_ge : 1 ≤ c₁ ^ 2 := by have : 1 ≤ c₁ := (one_le_div ha₁).mpr ha₁₂.le; nlinarith
      have h1 : c₁ ^ 2 * (a₁ ^ 2 * (y 0 ^ 2 + y 1 ^ 2)) = a₂ ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
        dsimp [c₁]; field_simp [ha₁.ne']
      rw [h1]; gcongr; exact le_mul_of_one_le_left (sq_nonneg _) hc₁_ge
    calc Real.sqrt ((Matrix.diagonal ![a₂, a₂, 1] *ᵥ y) ⬝ᵥ (Matrix.diagonal ![a₂, a₂, 1] *ᵥ y))
        ≤ Real.sqrt (c₁ ^ 2 * ((Matrix.diagonal ![a₁, a₁, 1] *ᵥ y) ⬝ᵥ
            (Matrix.diagonal ![a₁, a₁, 1] *ᵥ y))) := Real.sqrt_le_sqrt hsq
      _ = c₁ * Real.sqrt ((Matrix.diagonal ![a₁, a₁, 1] *ᵥ y) ⬝ᵥ
            (Matrix.diagonal ![a₁, a₁, 1] *ᵥ y)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc₁.le]
  · intro w hw
    have h1w (p : ℝ) : 1 - (Matrix.diagonal ![1 - p, 1 - p, 1] *ᵥ w + 0) ⬝ᵥ
          (Matrix.diagonal ![1 - p, 1 - p, 1] *ᵥ w + 0) =
        (1 - w ⬝ᵥ w) + p * (2 - p) * (w 0 ^ 2 + w 1 ^ 2) := by
      rw [add_zero, diag_vec_dot]
      simp only [dotProduct, Fin.sum_univ_three, ← sq]; ring
    rw [h1w p₁, h1w p₂]
    have hc₄_le : c₄ ≤ 1 := (div_le_one (mul_pos hp₁.1 (by linarith [hp₁.2]))).mpr
      (by nlinarith [hlt, hp₁.1, hp₁.2, hp₂.1, hp₂.2])
    have hc₄_mul : c₄ * (p₁ * (2 - p₁)) = p₂ * (2 - p₂) := by
      dsimp [c₄]; field_simp [hp₁.1.ne', (show 2 - p₁ ≠ 0 by linarith [hp₁.2])]
    have h1 : c₄ * (1 - w ⬝ᵥ w) ≤ 1 - w ⬝ᵥ w :=
      mul_le_of_le_one_left (sub_nonneg.mpr hw) hc₄_le
    linarith [show c₄ * (p₁ * (2 - p₁) * (w 0 ^ 2 + w 1 ^ 2)) =
      p₂ * (2 - p₂) * (w 0 ^ 2 + w 1 ^ 2) by rw [← mul_assoc, hc₄_mul]]

/-- **Proposition 5.6** (`Final.tex:1062-1160`, Table 1 row 4): for
any $p_1, p_2 \in (0, 1)$, $\widecheck{\eta}_{\Phi_{p_1}, \Phi_{p_2}} > 0$. -/
theorem relExpansionCoeff_qubitDephasing_pos {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < relExpansionCoeff (qubitDephasingChannel p₁ ⟨hp₁.1.le, by linarith [hp₁.2]⟩)
      (qubitDephasingChannel p₂ ⟨hp₂.1.le, by linarith [hp₂.2]⟩) := by
  rcases le_or_gt p₁ p₂ with hle | hlt
  · exact lt_of_lt_of_le zero_lt_one (le_relExpansionCoeff_qubitDephasing_of_le hp₁ hp₂ hle)
  · obtain ⟨c, hc, hle⟩ := le_relExpansionCoeff_qubitDephasing_of_gt hp₁ hp₂ hlt
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) hle

end Prop56

end Papers.arxiv_2411_19890

end
