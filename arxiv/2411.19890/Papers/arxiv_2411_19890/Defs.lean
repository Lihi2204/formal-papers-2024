module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890v3,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.MatrixChannel
public import PaperLib.InformationTheory.QuantumChannel.DataProcessing

import TauCeti.Analysis.Matrix.Entropy

/-!
# Core Definitions for "Reverse-Type Data Processing Inequality" (`arXiv:2411.19890v3`)

Core definitions and API lemmas for:
- Contraction, expansion, relative contraction, and relative expansion coefficients
  (`relRatioSet`, `relExpansionCoeff`, `relContractionCoeff`, `expansionCoeff`, `contractionCoeff`)
  and their complete mutual-information counterparts (`completeRelRatioSet`,
  `completeRelExpansionCoeff`, `completeRelContractionCoeff`).
- Degradable, anti-degradable, less-noisy, and informationally degradable quantum channels,
  classical-quantum states `cqState`, and coherent information `coherentInfo`.

## Source correspondence

- `Final.tex:157,164,185-186`: `relExpansionCoeff`,
  `relContractionCoeff`, `expansionCoeff`, `contractionCoeff`,
  `relExpansionCoeff_eq_inv_relContractionCoeff`.
- `Final.tex:290-316`: `IsDegradableFor`,
  `IsAntiDegradableFor`, `IsLessNoisyFor`, `IsInfoDegradableFor`, `IsDegradable`,
  `IsAntiDegradable`, `IsLessNoisy`, `IsInfoDegradable`, `cqState`, `coherentInfo`.
- `Final.tex:1706-1713`: `completeRelExpansionCoeff`,
  `completeRelContractionCoeff`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Relative Contraction and Expansion Coefficients -/

section Coefficients

variable {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂]

/-- The set of relative entropy ratios $D(\mathcal{N}(\rho) \| \mathcal{N}(\sigma)) /
D(\mathcal{M}(\rho) \| \mathcal{M}(\sigma))$ over distinct density matrices $\rho \ne \sigma$
with $\ker \sigma \subseteq \ker \rho$, excluding indeterminate $0/0$ and $\infty/\infty$ pairs. -/
def relRatioSet (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) : Set ℝ≥0∞ :=
  { r : ℝ≥0∞ | ∃ ρ σ : Matrix m m ℂ,
    ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
    (M ρ ≠ M σ ∨ N ρ ≠ N σ) ∧
    ¬ (Matrix.relativeEntropy (N ρ) (N σ) = ⊤ ∧
       Matrix.relativeEntropy (M ρ) (M σ) = ⊤) ∧
    r = (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
        (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal }

/-- Definitional expansion of `relRatioSet`. -/
theorem relRatioSet_def (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) :
    relRatioSet N M = { r : ℝ≥0∞ | ∃ ρ σ : Matrix m m ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      (M ρ ≠ M σ ∨ N ρ ≠ N σ) ∧
      ¬ (Matrix.relativeEntropy (N ρ) (N σ) = ⊤ ∧
         Matrix.relativeEntropy (M ρ) (M σ) = ⊤) ∧
      r = (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
          (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal } := by rfl

/-- The **relative expansion coefficient**
$\widecheck{\eta}_{\mathcal{N}, \mathcal{M}} = \inf_{\rho \ne \sigma, \mathrm{supp}(\rho) \subseteq
\mathrm{supp}(\sigma)} \frac{D(\mathcal{N}(\rho) \| \mathcal{N}(\sigma))}
{D(\mathcal{M}(\rho) \| \mathcal{M}(\sigma))}$ in `[0, ∞]`. -/
def relExpansionCoeff (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) : ℝ≥0∞ :=
  sInf (relRatioSet N M)

/-- Definitional expansion of `relExpansionCoeff`. -/
theorem relExpansionCoeff_def (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) :
    relExpansionCoeff N M = sInf (relRatioSet N M) := by rfl

/-- The **relative contraction coefficient** (less-noisy domination factor)
$\eta_{\mathcal{N}, \mathcal{M}} = \sup_{\rho \ne \sigma, \mathrm{supp}(\rho) \subseteq
\mathrm{supp}(\sigma)} \frac{D(\mathcal{N}(\rho) \| \mathcal{N}(\sigma))}
{D(\mathcal{M}(\rho) \| \mathcal{M}(\sigma))}$ in `[0, ∞]`. -/
def relContractionCoeff (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) : ℝ≥0∞ :=
  sSup (relRatioSet N M)

/-- Definitional expansion of `relContractionCoeff`. -/
theorem relContractionCoeff_def (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) :
    relContractionCoeff N M = sSup (relRatioSet N M) := by rfl

/-- The **expansion coefficient** $\widecheck{\eta}_{\mathcal{N}} =
\widecheck{\eta}_{\mathcal{N}, \mathrm{id}}$. -/
def expansionCoeff (N : QuantumChannel m n₁) : ℝ≥0∞ :=
  relExpansionCoeff N (QuantumChannel.id m)

/-- Definitional expansion of `expansionCoeff`. -/
theorem expansionCoeff_def (N : QuantumChannel m n₁) :
    expansionCoeff N = relExpansionCoeff N (QuantumChannel.id m) := by rfl

/-- The **contraction coefficient** (SDPI constant)
$\eta_{\mathcal{N}} = \eta_{\mathcal{N}, \mathrm{id}}$. -/
def contractionCoeff (N : QuantumChannel m n₁) : ℝ≥0∞ :=
  relContractionCoeff N (QuantumChannel.id m)

/-- Definitional expansion of `contractionCoeff`. -/
theorem contractionCoeff_def (N : QuantumChannel m n₁) :
    contractionCoeff N = relContractionCoeff N (QuantumChannel.id m) := by rfl

private lemma relEntropy_toENNReal_eq_zero_iff {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) :
    (Matrix.relativeEntropy A B).toENNReal = 0 ↔ A = B := by
  have hnn : 0 ≤ Matrix.relativeEntropy A B :=
    hA.posSemidef.relativeEntropy_nonneg hB.posSemidef (hA.trace.trans hB.trace.symm)
  rw [EReal.toENNReal_eq_zero_iff]
  exact ⟨fun h ↦ (hA.relativeEntropy_eq_zero_iff hB).mp (le_antisymm h hnn),
    fun h ↦ by subst h; simp [Matrix.relativeEntropy_self]⟩

private lemma relEntropy_toENNReal_eq_top_iff {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} :
    (Matrix.relativeEntropy A B).toENNReal = ⊤ ↔ Matrix.relativeEntropy A B = ⊤ := by
  constructor
  · intro h
    cases hrel : Matrix.relativeEntropy A B with
    | bot => simp [hrel] at h
    | top => rfl
    | coe x => simp [hrel] at h
  · intro h; simp [h]

private lemma coe_mul_ereal_toENNReal {c : ℝ≥0∞} {x : EReal} (hx : 0 ≤ x) :
    (c : EReal) * x = ((c * x.toENNReal : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_mul, EReal.coe_toENNReal hx]

/-- Reciprocity between relative expansion and relative contraction coefficients:
$\widecheck{\eta}_{\mathcal{N}, \mathcal{M}} = \eta_{\mathcal{M}, \mathcal{N}}^{-1}$. -/
theorem relExpansionCoeff_eq_inv_relContractionCoeff
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) :
    relExpansionCoeff N M = (relContractionCoeff M N)⁻¹ := by
  rw [relExpansionCoeff_def, relContractionCoeff_def, ENNReal.inv_sSup]
  refine le_antisymm (le_iInf₂ fun r hr ↦ ?_) (le_sInf fun r hr ↦ ?_)
  · obtain ⟨ρ, σ, hρ, hσ, hne, hker, hdisj, htop, rfl⟩ := hr
    have hN : (N ρ).IsDensityMatrix := N.map_isDensityMatrix hρ
    have hN' : (N σ).IsDensityMatrix := N.map_isDensityMatrix hσ
    have hM : (M ρ).IsDensityMatrix := M.map_isDensityMatrix hρ
    have hM' : (M σ).IsDensityMatrix := M.map_isDensityMatrix hσ
    have htop' : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal ≠ ⊤ ∨
        (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ≠ ⊤ :=
      not_and_or.mp (fun ⟨h1, h2⟩ ↦ htop ⟨relEntropy_toENNReal_eq_top_iff.mp h2,
        relEntropy_toENNReal_eq_top_iff.mp h1⟩)
    have hzero' : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal ≠ 0 ∨
        (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ≠ 0 := by
      rcases hdisj with hNne | hMne
      · left; exact mt (relEntropy_toENNReal_eq_zero_iff hN hN').mp hNne
      · right; exact mt (relEntropy_toENNReal_eq_zero_iff hM hM').mp hMne
    rw [ENNReal.inv_div htop' hzero']
    exact sInf_le ⟨ρ, σ, hρ, hσ, hne, hker, hdisj.symm, by tauto, rfl⟩
  · obtain ⟨ρ, σ, hρ, hσ, hne, hker, hdisj, htop, rfl⟩ := hr
    have hN : (N ρ).IsDensityMatrix := N.map_isDensityMatrix hρ
    have hN' : (N σ).IsDensityMatrix := N.map_isDensityMatrix hσ
    have hM : (M ρ).IsDensityMatrix := M.map_isDensityMatrix hρ
    have hM' : (M σ).IsDensityMatrix := M.map_isDensityMatrix hσ
    have htop' : (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ≠ ⊤ ∨
        (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal ≠ ⊤ :=
      not_and_or.mp (fun ⟨h1, h2⟩ ↦ htop ⟨relEntropy_toENNReal_eq_top_iff.mp h2,
        relEntropy_toENNReal_eq_top_iff.mp h1⟩)
    have hzero' : (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ≠ 0 ∨
        (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal ≠ 0 := by
      rcases hdisj with hMne | hNne
      · left; exact mt (relEntropy_toENNReal_eq_zero_iff hM hM').mp hMne
      · right; exact mt (relEntropy_toENNReal_eq_zero_iff hN hN').mp hNne
    have hinv_mem : ((Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
        (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal)⁻¹ ∈ relRatioSet M N := by
      rw [ENNReal.inv_div htop' hzero']
      exact ⟨ρ, σ, hρ, hσ, hne, hker, hdisj.symm, by tauto, rfl⟩
    exact (biInf_le (f := fun x : ℝ≥0∞ ↦ x⁻¹) hinv_mem).trans (by rw [inv_inv])

/-- Data processing inequality bound for the contraction coefficient: $\eta_{\mathcal{N}} \le 1$. -/
theorem contractionCoeff_le_one (N : QuantumChannel m n₁) : contractionCoeff N ≤ 1 := by
  rw [contractionCoeff_def, relContractionCoeff_def]
  refine sSup_le ?_
  rintro r ⟨ρ, σ, hρ, hσ, hne, hker, -, -, rfl⟩
  have hle : Matrix.relativeEntropy (N ρ) (N σ) ≤ Matrix.relativeEntropy ρ σ :=
    N.relativeEntropy_map_le_of_isDensityMatrix hρ hσ
  have hle' := EReal.toENNReal_le_toENNReal hle
  have hM : (Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ)).toENNReal ≠
      0 := by
    simp [relEntropy_toENNReal_eq_zero_iff hρ hσ, hne]
  have hMtop :
      (Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ)).toENNReal ≠ ⊤ := by
    simp [Matrix.relativeEntropy_eq_top_iff, hker]
  exact ENNReal.div_le_of_le_mul (by simpa [one_mul] using hle')

/-- Every channel has $\widecheck{\eta}_{\mathcal{N}} \le 1$ when `Nontrivial m`. -/
theorem expansionCoeff_le_one [Nontrivial m] (N : QuantumChannel m n₁) :
    expansionCoeff N ≤ 1 := by
  rw [expansionCoeff_def, relExpansionCoeff_def]
  obtain ⟨i, j, hij⟩ := exists_pair_ne m
  let ρ : Matrix m m ℂ := Matrix.single i i 1
  let σ : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • 1
  have hρ : ρ.IsDensityMatrix := by
    let ψ : m → ℂ := fun k ↦ if k = i then 1 else 0
    have hψ : star ψ ⬝ᵥ ψ = 1 := by simp [ψ, dotProduct]
    have heq : ρ = Matrix.vecMulVec ψ (star ψ) := by
      ext a b; simp [ρ, ψ, Matrix.vecMulVec_apply]; split_ifs <;>
        simp_all [Matrix.single_apply] <;> grind
    exact heq ▸ (Matrix.isPureState_vecMulVec hψ).isDensityMatrix
  have hσ : σ.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hne : ρ ≠ σ := fun h ↦ by
    have hjj := congrFun (congrFun h j) j
    have h0 : ρ j j = 0 := by simp [ρ, hij]
    have h1 : σ j j = ((Fintype.card m : ℝ)⁻¹ : ℂ) := by simp [σ, Complex.real_smul]
    rw [h0, h1] at hjj
    have hcard : (Fintype.card m : ℝ)⁻¹ = 0 := by exact_mod_cast hjj.symm
    have hcard_pos : 0 < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact (inv_pos.mpr hcard_pos).ne' hcard
  have hσpd : σ.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσpd.mulVec_injective]; exact bot_le
  have htop : ¬ (Matrix.relativeEntropy (N ρ) (N σ) = ⊤ ∧
      Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ) = ⊤) := by
    intro ⟨_, h2⟩
    rw [QuantumChannel.id_apply, QuantumChannel.id_apply, Matrix.relativeEntropy_eq_top_iff] at h2
    exact h2 hker
  have hmem : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
      (Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ)).toENNReal ∈
        relRatioSet N (QuantumChannel.id m) :=
    ⟨ρ, σ, hρ, hσ, hne, hker, Or.inl (by simpa using hne), htop, rfl⟩
  refine (sInf_le hmem).trans ?_
  have hle := EReal.toENNReal_le_toENNReal (N.relativeEntropy_map_le_of_isDensityMatrix hρ hσ)
  exact ENNReal.div_le_of_le_mul (by simpa [one_mul] using hle)

/-- Universal multiplicative lower bound implies `ENNReal.ofReal c ≤ relExpansionCoeff N M`. -/
theorem le_relExpansionCoeff_of_forall (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
      ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (M ρ) (M σ) ≤
        Matrix.relativeEntropy (N ρ) (N σ)) :
    ENNReal.ofReal c ≤ relExpansionCoeff N M := by
  rw [relExpansionCoeff_def]
  refine le_sInf ?_
  rintro r ⟨ρ, σ, hρ, hσ, -, hker, hdisj, htop, rfl⟩
  have hMnn := (M.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
    (M.map_isDensityMatrix hσ).posSemidef (by simp [M.map_trace, hρ.trace, hσ.trace])
  have hmul : ENNReal.ofReal c * (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ≤
      (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal := by
    have h' := h ρ σ hρ hσ hker
    rw [coe_mul_ereal_toENNReal hMnn] at h'
    have h'' := EReal.toENNReal_le_toENNReal h'
    rwa [EReal.toENNReal_coe] at h''
  rcases eq_or_ne (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal 0 with hM0 | hMne0
  · have hM_eq : M ρ = M σ := (relEntropy_toENNReal_eq_zero_iff
      (M.map_isDensityMatrix hρ) (M.map_isDensityMatrix hσ)).mp hM0
    have hN_ne : N ρ ≠ N σ := hdisj.resolve_left (not_not.mpr hM_eq)
    have hN_ne0 : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal ≠ 0 :=
      mt (relEntropy_toENNReal_eq_zero_iff
        (N.map_isDensityMatrix hρ) (N.map_isDensityMatrix hσ)).mp hN_ne
    rw [hM0, ENNReal.div_zero hN_ne0]; exact le_top
  · rcases eq_or_ne (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ⊤ with hMtop | hMntop
    · have hNntop : Matrix.relativeEntropy (N ρ) (N σ) ≠ ⊤ := fun hNt ↦
        htop ⟨hNt, (relEntropy_toENNReal_eq_top_iff).mp hMtop⟩
      rcases hc.eq_or_lt with rfl | hcpos
      · simp
      · have hle := h ρ σ hρ hσ hker
        rw [coe_mul_ereal_toENNReal hMnn, hMtop,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne', EReal.coe_ennreal_top,
          top_le_iff] at hle
        exact absurd hle hNntop
    · exact (ENNReal.le_div_iff_mul_le (Or.inl hMne0) (Or.inl hMntop)).mpr hmul

/-- Characterization of `ENNReal.ofReal c ≤ relExpansionCoeff N M` for `c > 0`. -/
theorem le_relExpansionCoeff_iff (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c ≤ relExpansionCoeff N M ↔
      ∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
        ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (M ρ) (M σ) ≤
          Matrix.relativeEntropy (N ρ) (N σ) := by
  refine ⟨fun hlec ρ σ hρ hσ hker ↦ ?_, le_relExpansionCoeff_of_forall N M hc.le⟩
  have hMnn := (M.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
    (M.map_isDensityMatrix hσ).posSemidef (by simp [M.map_trace, hρ.trace, hσ.trace])
  have hNnn := (N.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
    (N.map_isDensityMatrix hσ).posSemidef (by simp [N.map_trace, hρ.trace, hσ.trace])
  by_cases hρσ : ρ = σ
  · subst hρσ; simp [Matrix.relativeEntropy_self]
  by_cases hboth0 : M ρ = M σ ∧ N ρ = N σ
  · rw [hboth0.1, hboth0.2, Matrix.relativeEntropy_self, Matrix.relativeEntropy_self, mul_zero]
  have hdisj : M ρ ≠ M σ ∨ N ρ ≠ N σ := not_and_or.mp hboth0
  by_cases hNtop : Matrix.relativeEntropy (N ρ) (N σ) = ⊤
  · rw [hNtop]; exact le_top
  by_cases hMtop : Matrix.relativeEntropy (M ρ) (M σ) = ⊤
  · have hmem : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
        (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ∈ relRatioSet N M :=
      ⟨ρ, σ, hρ, hσ, hρσ, hker, hdisj, fun ⟨h1, _⟩ ↦ hNtop h1, rfl⟩
    have h0 : relExpansionCoeff N M = 0 := le_antisymm
      ((sInf_le hmem).trans (by simp [hMtop])) zero_le
    rw [h0] at hlec
    have hcpos : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    exact absurd (lt_of_lt_of_le hcpos hlec) (lt_irrefl 0)
  have hmem : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
      (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ∈ relRatioSet N M :=
    ⟨ρ, σ, hρ, hσ, hρσ, hker, hdisj, fun ⟨h1, _⟩ ↦ hNtop h1, rfl⟩
  have hle_ratio : ENNReal.ofReal c ≤ (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
      (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal := hlec.trans (sInf_le hmem)
  have hMntop : (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ≠ ⊤ :=
    mt relEntropy_toENNReal_eq_top_iff.mp hMtop
  have hmul : ENNReal.ofReal c * (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ≤
      (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal := by
    by_cases hM0 : (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal = 0
    · simp [hM0]
    · exact (ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hMntop)).mp hle_ratio
  calc ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (M ρ) (M σ)
      = ((ENNReal.ofReal c * (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal : ℝ≥0∞) : EReal) := by
          rw [EReal.coe_ennreal_mul, EReal.coe_toENNReal hMnn]
    _ ≤ ((Matrix.relativeEntropy (N ρ) (N σ)).toENNReal : EReal) := by exact_mod_cast hmul
    _ = Matrix.relativeEntropy (N ρ) (N σ) := EReal.coe_toENNReal hNnn

/-- Universal multiplicative upper bound implies `relContractionCoeff N M ≤ ENNReal.ofReal C`. -/
theorem relContractionCoeff_le_of_forall (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
      Matrix.relativeEntropy (N ρ) (N σ) ≤
        ((ENNReal.ofReal C : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (M ρ) (M σ)) :
    relContractionCoeff N M ≤ ENNReal.ofReal C := by
  rw [relContractionCoeff_def]
  refine sSup_le ?_
  rintro r ⟨ρ, σ, hρ, hσ, -, hker, hdisj, htop, rfl⟩
  have hMnn := (M.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
    (M.map_isDensityMatrix hσ).posSemidef (by simp [M.map_trace, hρ.trace, hσ.trace])
  have h' := h ρ σ hρ hσ hker
  rw [coe_mul_ereal_toENNReal hMnn] at h'
  have h'' : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal ≤
      ENNReal.ofReal C * (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal := by
    have h''' := EReal.toENNReal_le_toENNReal h'
    rwa [EReal.toENNReal_coe] at h'''
  by_cases hMtop : (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal = ⊤
  · rw [hMtop, ENNReal.div_top]; exact zero_le
  · by_cases hM0 : (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal = 0
    · rw [hM0, mul_zero, le_zero_iff] at h''
      have hMeq : M ρ = M σ := (relEntropy_toENNReal_eq_zero_iff
        (M.map_isDensityMatrix hρ) (M.map_isDensityMatrix hσ)).mp hM0
      have hNeq : N ρ = N σ := (relEntropy_toENNReal_eq_zero_iff
        (N.map_isDensityMatrix hρ) (N.map_isDensityMatrix hσ)).mp h''
      exact absurd hdisj (not_or.mpr ⟨not_not.mpr hMeq, not_not.mpr hNeq⟩)
    · exact ENNReal.div_le_of_le_mul h''

/-- Characterization of `relContractionCoeff N M ≤ ENNReal.ofReal C` for `C > 0`. -/
theorem relContractionCoeff_le_iff (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {C : ℝ} (hC : 0 < C) :
    relContractionCoeff N M ≤ ENNReal.ofReal C ↔
      ∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
        Matrix.relativeEntropy (N ρ) (N σ) ≤
          ((ENNReal.ofReal C : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (M ρ) (M σ) := by
  refine ⟨fun hlec ρ σ hρ hσ hker ↦ ?_, relContractionCoeff_le_of_forall N M hC.le⟩
  have hMnn := (M.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
    (M.map_isDensityMatrix hσ).posSemidef (by simp [M.map_trace, hρ.trace, hσ.trace])
  have hNnn := (N.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
    (N.map_isDensityMatrix hσ).posSemidef (by simp [N.map_trace, hρ.trace, hσ.trace])
  by_cases hρσ : ρ = σ
  · subst hρσ; simp [Matrix.relativeEntropy_self]
  by_cases hboth0 : M ρ = M σ ∧ N ρ = N σ
  · rw [hboth0.1, hboth0.2, Matrix.relativeEntropy_self, Matrix.relativeEntropy_self, mul_zero]
  have hdisj : M ρ ≠ M σ ∨ N ρ ≠ N σ := not_and_or.mp hboth0
  by_cases hMtop : Matrix.relativeEntropy (M ρ) (M σ) = ⊤
  · rw [coe_mul_ereal_toENNReal hMnn, relEntropy_toENNReal_eq_top_iff.mpr hMtop,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne', EReal.coe_ennreal_top]
    exact le_top
  have hmem : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
      (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ∈ relRatioSet N M :=
    ⟨ρ, σ, hρ, hσ, hρσ, hker, hdisj, fun ⟨_, h2⟩ ↦ hMtop h2, rfl⟩
  have hle_ratio : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
      (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal ≤ ENNReal.ofReal C :=
    (le_csSup (OrderTop.bddAbove _) hmem).trans hlec
  have hmul : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal ≤
      ENNReal.ofReal C * (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal := by
    by_cases hM0 : (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal = 0
    · have hMeq : M ρ = M σ := (relEntropy_toENNReal_eq_zero_iff
        (M.map_isDensityMatrix hρ) (M.map_isDensityMatrix hσ)).mp hM0
      have hNne : N ρ ≠ N σ := hdisj.resolve_left (not_not.mpr hMeq)
      have hNne0 : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal ≠ 0 :=
        mt (relEntropy_toENNReal_eq_zero_iff
          (N.map_isDensityMatrix hρ) (N.map_isDensityMatrix hσ)).mp hNne
      rw [hM0, ENNReal.div_zero hNne0] at hle_ratio
      exact absurd hle_ratio (not_le_of_gt ENNReal.ofReal_lt_top)
    · exact (ENNReal.div_le_iff_le_mul (Or.inl hM0)
        (Or.inl (mt relEntropy_toENNReal_eq_top_iff.mp hMtop))).mp hle_ratio
  calc Matrix.relativeEntropy (N ρ) (N σ)
      = ((Matrix.relativeEntropy (N ρ) (N σ)).toENNReal : EReal) := (EReal.coe_toENNReal hNnn).symm
    _ ≤ ((ENNReal.ofReal C * (Matrix.relativeEntropy (M ρ) (M σ)).toENNReal : ℝ≥0∞) : EReal) := by
          exact_mod_cast hmul
    _ = ((ENNReal.ofReal C : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (M ρ) (M σ) := by
          rw [EReal.coe_ennreal_mul, EReal.coe_toENNReal hMnn]

end Coefficients

/-! ### Degradability, Less-Noisy Channels, and Complete Coefficients -/

section DegradableLessNoisy

/-- Classical-quantum state $\rho_{\mathcal{X} A} = \sum_{x \in \mathcal{X}} p_x
|x\rangle\langle x| \otimes \rho_A^x$ on `χ × m`. -/
def cqState {χ m : Type*} [Fintype χ] [DecidableEq χ] (p : χ → ℝ)
    (ρ : χ → Matrix m m ℂ) : Matrix (χ × m) (χ × m) ℂ :=
  ∑ x : χ, p x • Matrix.single x x (1 : ℂ) ⊗ₖ ρ x

/-- Definitional expansion of `cqState`. -/
theorem cqState_def {χ m : Type*} [Fintype χ] [DecidableEq χ] (p : χ → ℝ)
    (ρ : χ → Matrix m m ℂ) :
    cqState p ρ = ∑ x : χ, p x • Matrix.single x x (1 : ℂ) ⊗ₖ ρ x := by rfl

@[simp, grind =]
theorem cqState_apply {χ m : Type*} [Fintype χ] [DecidableEq χ] (p : χ → ℝ)
    (ρ : χ → Matrix m m ℂ) (a b : χ × m) :
    cqState p ρ a b = if a.1 = b.1 then (p a.1 : ℂ) * ρ a.1 a.2 b.2 else 0 := by
  simp only [cqState, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, Complex.real_smul]
  by_cases hab : a.1 = b.1
  · simp only [hab, ↓reduceIte]
    rw [Finset.sum_eq_single b.1
      (fun x _ hxb ↦ by simp [hxb]) (by simp)]
    simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hax : a.1 = x
    · subst hax; simp [hab]
    · simp [Ne.symm hax]

/-- A classical-quantum state built from nonnegative probabilities summing to `1` and density
matrices is a density matrix. -/
theorem isDensityMatrix_cqState {χ m : Type*} [Fintype χ] [DecidableEq χ] [Fintype m]
    {p : χ → ℝ} {ρ : χ → Matrix m m ℂ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).IsDensityMatrix) : (cqState p ρ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · refine Matrix.posSemidef_sum Finset.univ fun x _ ↦ ?_
    have hE : (Matrix.single x x (1 : ℂ)).PosSemidef := by
      let e : χ → ℂ := fun y ↦ if y = x then 1 else 0
      have heq : Matrix.single x x (1 : ℂ) = Matrix.vecMulVec e (star e) := by
        ext a b; simp [e, Matrix.vecMulVec_apply]; split_ifs <;> simp_all [Matrix.single_apply] <;>
          grind
      rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star e
    exact (hE.kronecker (hρ x).posSemidef).smul (hp x)
  · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, cqState_apply, ↓reduceIte]
    have htr (x : χ) : ∑ i : m, (p x : ℂ) * ρ x i i = (p x : ℂ) := by
      rw [← Finset.mul_sum]; simpa [Matrix.trace] using congrArg ((p x : ℂ) * ·) (hρ x).trace
    simp_rw [htr]; exact_mod_cast hsum

theorem tensorId_cqState {χ m n : Type*} [Fintype χ] [DecidableEq χ] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : QuantumChannel m n) (p : χ → ℝ) (ρ : χ → Matrix m m ℂ) :
    N.tensorId χ (cqState p ρ) = cqState p (fun x ↦ N (ρ x)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [QuantumChannel.tensorId_apply, cqState_apply]
  simp only [Matrix.of_apply]
  have hsub : (Matrix.of fun u v ↦ cqState p ρ (a, u) (b, v)) =
      if a = b then (p a : ℂ) • ρ a else 0 := by
    ext u v; by_cases hab : a = b <;> simp [hab]
  rw [hsub]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, N.map_zero]

/-- `N` is **degradable** relative to a complementary channel `Nc` if `D ∘ N = Nc` for some
quantum channel `D`. -/
def IsDegradableFor {m n e : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype e] [DecidableEq e] (N : QuantumChannel m n) (Nc : QuantumChannel m e) : Prop :=
  ∃ D : QuantumChannel n e, D.comp N = Nc

@[simp, grind =]
theorem isDegradableFor_iff {m n e : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype e] [DecidableEq e] (N : QuantumChannel m n) (Nc : QuantumChannel m e) :
    IsDegradableFor N Nc ↔ ∃ D : QuantumChannel n e, D.comp N = Nc := by rfl

/-- `N` is **anti-degradable** relative to `Nc` if `D ∘ Nc = N` for some quantum channel `D`. -/
def IsAntiDegradableFor {m n e : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype e] [DecidableEq e] (N : QuantumChannel m n) (Nc : QuantumChannel m e) : Prop :=
  ∃ D : QuantumChannel e n, D.comp Nc = N

@[simp, grind =]
theorem isAntiDegradableFor_iff {m n e : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (N : QuantumChannel m n) (Nc : QuantumChannel m e) :
    IsAntiDegradableFor N Nc ↔ ∃ D : QuantumChannel e n, D.comp Nc = N := by rfl

/-- `N` is **(level-1) less noisy** relative to `Nc` if `I(χ; B) ≥ I(χ; E)` for every
classical-quantum state `cqState p ρ`. -/
def IsLessNoisyFor {m n e : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype e] [DecidableEq e] (N : QuantumChannel m n) (Nc : QuantumChannel m e) : Prop :=
  ∀ (χ : Type) [Fintype χ] [DecidableEq χ] (p : χ → ℝ) (ρ : χ → Matrix m m ℂ),
    (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → (∀ x, (ρ x).IsDensityMatrix) →
    Matrix.quantumMutualInfo (Nc.tensorId χ (cqState p ρ)) ≤
      Matrix.quantumMutualInfo (N.tensorId χ (cqState p ρ))

/-- Definitional expansion of `IsLessNoisyFor`. -/
theorem isLessNoisyFor_def {m n e : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (N : QuantumChannel m n) (Nc : QuantumChannel m e) :
    IsLessNoisyFor N Nc =
      ∀ (χ : Type) [Fintype χ] [DecidableEq χ] (p : χ → ℝ) (ρ : χ → Matrix m m ℂ),
        (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → (∀ x, (ρ x).IsDensityMatrix) →
        Matrix.quantumMutualInfo (Nc.tensorId χ (cqState p ρ)) ≤
          Matrix.quantumMutualInfo (N.tensorId χ (cqState p ρ)) := by rfl

/-- `N` is **informationally degradable** relative to `Nc` if `I(V; B) ≥ I(V; E)` for every
bipartite density matrix `ρ_{VA}`. -/
def IsInfoDegradableFor {m n e : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype e] [DecidableEq e] (N : QuantumChannel m n) (Nc : QuantumChannel m e) : Prop :=
  ∀ (v : Type) [Fintype v] [DecidableEq v] (ρ : Matrix (v × m) (v × m) ℂ),
    ρ.IsDensityMatrix →
    Matrix.quantumMutualInfo (Nc.tensorId v ρ) ≤ Matrix.quantumMutualInfo (N.tensorId v ρ)

/-- Definitional expansion of `IsInfoDegradableFor`. -/
theorem isInfoDegradableFor_def {m n e : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (N : QuantumChannel m n) (Nc : QuantumChannel m e) :
    IsInfoDegradableFor N Nc =
      ∀ (v : Type) [Fintype v] [DecidableEq v] (ρ : Matrix (v × m) (v × m) ℂ),
        ρ.IsDensityMatrix →
        Matrix.quantumMutualInfo (Nc.tensorId v ρ) ≤
          Matrix.quantumMutualInfo (N.tensorId v ρ) := by rfl

/-- A quantum channel `N` is **degradable** if there exists a Stinespring isometry `V` for `N`
whose complementary channel is a degradation of `N`. -/
def IsDegradable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) : Prop :=
  ∃ (e : Type) (_ : Fintype e) (_ : DecidableEq e) (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1),
    IsStinespringIsometry N V ∧ IsDegradableFor N (complementaryOfIsometry V hV)

@[simp, grind =]
theorem isDegradable_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) :
    IsDegradable N ↔
      ∃ (e : Type) (_ : Fintype e) (_ : DecidableEq e) (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1),
        IsStinespringIsometry N V ∧ IsDegradableFor N (complementaryOfIsometry V hV) := Iff.rfl

/-- A quantum channel `N` is **anti-degradable** if there exists a Stinespring isometry `V` for
`N` such that `N` is a degradation of its complementary channel. -/
def IsAntiDegradable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) : Prop :=
  ∃ (e : Type) (_ : Fintype e) (_ : DecidableEq e) (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1),
    IsStinespringIsometry N V ∧ IsAntiDegradableFor N (complementaryOfIsometry V hV)

@[simp, grind =]
theorem isAntiDegradable_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) :
    IsAntiDegradable N ↔
      ∃ (e : Type) (_ : Fintype e) (_ : DecidableEq e) (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1),
        IsStinespringIsometry N V ∧ IsAntiDegradableFor N (complementaryOfIsometry V hV) := Iff.rfl

/-- A quantum channel `N` is **(level-1) less noisy** if there exists a Stinespring isometry `V`
for `N` such that `IsLessNoisyFor N (complementaryOfIsometry V hV)`. -/
def IsLessNoisy {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) : Prop :=
  ∃ (e : Type) (_ : Fintype e) (_ : DecidableEq e) (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1),
    IsStinespringIsometry N V ∧ IsLessNoisyFor N (complementaryOfIsometry V hV)

@[simp, grind =]
theorem isLessNoisy_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) :
    IsLessNoisy N ↔
      ∃ (e : Type) (_ : Fintype e) (_ : DecidableEq e) (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1),
        IsStinespringIsometry N V ∧ IsLessNoisyFor N (complementaryOfIsometry V hV) := Iff.rfl

/-- A quantum channel `N` is **informationally degradable** if there exists a Stinespring isometry
`V` for `N` such that `IsInfoDegradableFor N (complementaryOfIsometry V hV)`. -/
def IsInfoDegradable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) : Prop :=
  ∃ (e : Type) (_ : Fintype e) (_ : DecidableEq e) (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1),
    IsStinespringIsometry N V ∧ IsInfoDegradableFor N (complementaryOfIsometry V hV)

@[simp, grind =]
theorem isInfoDegradable_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) :
    IsInfoDegradable N ↔
      ∃ (e : Type) (_ : Fintype e) (_ : DecidableEq e) (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1),
        IsStinespringIsometry N V ∧ IsInfoDegradableFor N (complementaryOfIsometry V hV) := Iff.rfl

/-- The **coherent information** $I_c(\mathcal{N}, \rho_A) = S(\mathcal{N}(\rho_A)) -
S((\mathrm{id}_{A'} \otimes \mathcal{N})(|\psi\rangle\langle\psi|_{A'A}))$ computed using a
purification $\psi$ of $\rho_A$ on `m × m`. -/
def coherentInfo {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) (ρ : Matrix m m ℂ) (ψ : m × m → ℂ) : ℝ :=
  (N ρ).vonNeumannEntropy - (N.tensorId m (Matrix.pureVecDensity ψ)).vonNeumannEntropy

/-- Definitional expansion of `coherentInfo`. -/
theorem coherentInfo_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) (ρ : Matrix m m ℂ) (ψ : m × m → ℂ) :
    coherentInfo N ρ ψ =
      (N ρ).vonNeumannEntropy -
        (N.tensorId m (Matrix.pureVecDensity ψ)).vonNeumannEntropy := by rfl

/-- Set of mutual-information ratios $I(V; B_1) / I(V; B_2)$ across all bipartite states
$\rho_{VA}$ with $(I(V; B_1) \ne 0 \vee I(V; B_2) \ne 0)$. -/
def completeRelRatioSet {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) : Set ℝ≥0∞ :=
  { r : ℝ≥0∞ | ∃ (v : Type) (_ : Fintype v) (_ : DecidableEq v)
      (ρ : Matrix (v × m) (v × m) ℂ),
    ρ.IsDensityMatrix ∧
    (Matrix.quantumMutualInfo (M.tensorId v ρ) ≠ 0 ∨
      Matrix.quantumMutualInfo (N.tensorId v ρ) ≠ 0) ∧
    r = ENNReal.ofReal (Matrix.quantumMutualInfo (N.tensorId v ρ)) /
        ENNReal.ofReal (Matrix.quantumMutualInfo (M.tensorId v ρ)) }

/-- Definitional expansion of `completeRelRatioSet`. -/
theorem completeRelRatioSet_def {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) :
    completeRelRatioSet N M =
      { r : ℝ≥0∞ | ∃ (v : Type) (_ : Fintype v) (_ : DecidableEq v)
          (ρ : Matrix (v × m) (v × m) ℂ),
        ρ.IsDensityMatrix ∧
        (Matrix.quantumMutualInfo (M.tensorId v ρ) ≠ 0 ∨
          Matrix.quantumMutualInfo (N.tensorId v ρ) ≠ 0) ∧
        r = ENNReal.ofReal (Matrix.quantumMutualInfo (N.tensorId v ρ)) /
            ENNReal.ofReal (Matrix.quantumMutualInfo (M.tensorId v ρ)) } := by rfl

/-- The **complete relative contraction coefficient** $\eta_{\mathcal{N}, \mathcal{M}}^{cb}
= \sup_{\rho_{VA}} I(V; B_1) / I(V; B_2)$. -/
def completeRelContractionCoeff {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) : ℝ≥0∞ :=
  sSup (completeRelRatioSet N M)

/-- The **complete relative expansion coefficient**
$\widecheck{\eta}_{\mathcal{N}, \mathcal{M}}^{cb} = \inf_{\rho_{VA}} I(V; B_1) / I(V; B_2)$. -/
def completeRelExpansionCoeff {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) : ℝ≥0∞ :=
  sInf (completeRelRatioSet N M)

/-- Definitional expansion of `completeRelContractionCoeff`. -/
theorem completeRelContractionCoeff_def {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) :
    completeRelContractionCoeff N M = sSup (completeRelRatioSet N M) := by rfl

/-- Definitional expansion of `completeRelExpansionCoeff`. -/
theorem completeRelExpansionCoeff_def {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) :
    completeRelExpansionCoeff N M = sInf (completeRelRatioSet N M) := by rfl

end DegradableLessNoisy

end Papers.arxiv_2411_19890

end
