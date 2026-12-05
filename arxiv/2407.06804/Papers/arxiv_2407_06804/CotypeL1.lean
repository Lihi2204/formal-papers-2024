module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Caro-Montoya,
   Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, "The sharp constants in the real
   anisotropic Littlewood’s 4/3 inequality and applications", arXiv:2407.06804,
   https://arxiv.org/abs/2407.06804, DOI: https://doi.org/10.1090/proc/17367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06804.RealAnisotropic
public import PaperLib.Analysis.BanachLocalTheory.SteinhausKhintchine
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# `(q, s)`-Cotype Constants of `ℓ₁`

This module formalizes Section 4 of Caro-Montoya, Núñez-Alarcón, and Serrano-Rodríguez
(`arXiv:2407.06804`):

1. **`[0, 1]` Rademacher-sine characterization of `(q, s)`-cotype (`\eqref{eq-cotype-(q,s)}`)**:
   `hasQSCotype_iff_intervalIntegral_rademacherSin`, identifying `BanachLocalTheory.HasQSCotype`
   with the `[0, 1]` integral inequality against `rademacherSin (k + 1)`.
2. **General `(q, s)`-cotype properties**:
   - Proposition `\ref{max-xj<=rademacher}` (`norm_toLp_top_le_intervalIntegral_rademacherSin`,
     `qsCotypeConst_top_one_eq_one` under `[Nontrivial X]` on the `[0, ∞]` infimum
     `BanachLocalTheory.qsCotypeConst`, and `iInf_ge_one_hasQSCotype_top_one` on the paper's
     `[1, ∞)`-constrained infimum for arbitrary `X`),
   - Proposition `\ref{Kahane}` (`intervalIntegral_rademacherSin_le_kahaneConst_mul`,
     `hasQSCotype_iff_of_pos`, and `qsCotypeConst_le_mul_kahaneConst`),
   - Exponent monotonicity (`qsCotypeConst_mono_exponent_paper`), `K_{s,s'} = 1` for `s' ≤ s`
     (`kahaneConst_eq_one_of_le_paper`), and `C_{∞,s}(X) = 1` for `s ≥ 1`
     (`qsCotypeConst_top_eq_one_paper`),
   - Proposition `\ref{Kahane-specific}` (`kahaneConst_eq_two_rpow_of_le_one_le_two` for
     `0 < s ≤ 1`, `s ≤ s' ≤ 2` and `kahaneConst_one_eq_two_rpow_max_paper` for `0 < s`).
3. **Section 4 Main Theorem (`2^{1/q} ≤ C_{q,s}(ℓ₁) ≤ 2^{1/q + max{1/s - 1, 0}}`)**:
   - Auxiliary mixed-norm inequality `\eqref{auxiliary1}` (`norm_toLp_lp_one_le_tsum_norm_toLp`),
   - Upper bound `C_{q,1}(ℓ₁) ≤ 2^{1/q}` (`qsCotypeConst_lp_one_one_le`) and
     `C_{q,s}(ℓ₁) ≤ 2^{1/q + max{1/s - 1, 0}}` (`qsCotypeConst_lp_one_le`),
   - Lower bound `2^{1/q} ≤ C_{q,s}(ℓ₁)` (`two_rpow_inv_le_qsCotypeConst_lp_one`) via truncated
     row-evaluation operators `A_{N,e} : C₀(ℕ, ℝ) →L[ℝ] ℓ₁(ℝ)` and the canonical `ℝ`-linear
     isometry `ℓ₁(ℝ) →ₗᵢ[ℝ] ℓ₁(𝕜)`,
   - Complete two-sided estimate (`qsCotypeConst_lp_one_bounds`) and exact evaluation
     `C_{q,s}(ℓ₁) = 2^{1/q}` for all `q ∈ [2, ∞]` and `s ∈ [1, ∞)`
     (`qsCotypeConst_lp_one_eq_of_one_le`).

## Main declarations

- `Papers.arxiv_2407_06804.hasQSCotype_iff_intervalIntegral_rademacherSin`: Equation
  `\eqref{eq-cotype-(q,s)}`.
- `norm_toLp_top_le_intervalIntegral_rademacherSin`, `qsCotypeConst_top_one_eq_one`,
  `iInf_ge_one_hasQSCotype_top_one`: Proposition `\ref{max-xj<=rademacher}`.
- `intervalIntegral_rademacherSin_le_kahaneConst_mul`, `hasQSCotype_iff_of_pos`,
  `qsCotypeConst_le_mul_kahaneConst`, `qsCotypeConst_mono_exponent_paper`,
  `kahaneConst_eq_one_of_le_paper`, `qsCotypeConst_top_eq_one_paper`,
  `kahaneConst_eq_two_rpow_of_le_one_le_two`, `kahaneConst_one_eq_two_rpow_max_paper`:
  Propositions `\ref{Kahane}` and `\ref{Kahane-specific}`.
- `norm_toLp_lp_one_le_tsum_norm_toLp`, `qsCotypeConst_lp_one_one_le`,
  `qsCotypeConst_lp_one_le`, `two_rpow_inv_le_qsCotypeConst_lp_one`,
  `qsCotypeConst_lp_one_bounds`, `qsCotypeConst_lp_one_eq_of_one_le`:
  Section 4 Main Theorem on `(q, s)`-cotype constants of `ℓ₁`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real ZeroAtInfty

namespace Papers.arxiv_2407_06804

/-! ### 1. `[0, 1]` `rademacherSin` Integral Characterization (`\eqref{eq-cotype-(q,s)}`) -/

section RademacherSinCotype

/-- **Equation `\eqref{eq-cotype-(q,s)}`**: `BanachLocalTheory.HasQSCotype E q s C` (`0 < s`) is
equivalent to the `[0, 1]` Rademacher-sine integral inequality
`‖WithLp.toLp q x‖ ≤ C * (∫ t in 0..1, ‖∑ k, rademacherSin (k + 1) t • x k‖ ^ s) ^ s⁻¹`. -/
theorem hasQSCotype_iff_intervalIntegral_rademacherSin {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ≥0∞) {s : ℝ} (_hs : 0 < s) (C : ℝ≥0) :
    BanachLocalTheory.HasQSCotype E q s C ↔
      ∀ (N : ℕ) (x : Fin N → E),
        ‖WithLp.toLp q x‖ ≤
          (C : ℝ) *
            (∫ t in (0 : ℝ)..1, ‖∑ k : Fin N, rademacherSin (k + 1) t • x k‖ ^ s) ^ s⁻¹ := by
  have hint_eq (N : ℕ) (x : Fin N → E) :
      TauCeti.rademacherMomentKhintchine s x =
        (∫ t in (0 : ℝ)..1, ‖∑ k : Fin N, rademacherSin (k + 1) t • x k‖ ^ s) ^ s⁻¹ := by
    rw [BanachLocalTheory.rademacherMoment_eq_intervalIntegral_rademacherFun]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ t ∂volume, ∀ k : Fin N,
        rademacherSin (k + 1) t = MeasureTheory.rademacherFun (k + 1) t :=
      ae_all_iff.2 fun k ↦ rademacherSin_ae_eq_rademacherFun (Nat.succ_pos k)
    refine hae.mono fun t ht _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ht k]
  simp only [BanachLocalTheory.hasQSCotype_iff, hint_eq]

end RademacherSinCotype

/-! ### 2. Propositions `\ref{max-xj<=rademacher}`, `\ref{Kahane}`, and `\ref{Kahane-specific}` -/

section GeneralCotypeTheory

/-- **Proposition `\ref{max-xj<=rademacher}` (first part, `\cite{pelsansan}*{Lemma 1}`)**:
for every real seminormed space `X` and `x : Fin N → X`,
`‖WithLp.toLp ∞ x‖ ≤ ∫ t in 0..1, ‖∑ j, rademacherSin (j + 1) t • x j‖`. -/
theorem norm_toLp_top_le_intervalIntegral_rademacherSin {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {N : ℕ} (x : Fin N → X) :
    ‖WithLp.toLp ∞ x‖ ≤
      ∫ t in (0 : ℝ)..1, ‖∑ j : Fin N, rademacherSin (j + 1) t • x j‖ := by
  have h := (hasQSCotype_iff_intervalIntegral_rademacherSin (E := X) ∞ zero_lt_one 1).1
    BanachLocalTheory.hasQSCotype_top_one N x
  simpa using h

/-- **Proposition `\ref{max-xj<=rademacher}` (second part)**: `C_{∞, 1}(X) = 1` for every
nontrivial real normed space `X`. -/
theorem qsCotypeConst_top_one_eq_one (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    BanachLocalTheory.qsCotypeConst X ∞ 1 = 1 :=
  BanachLocalTheory.qsCotypeConst_top_eq_one le_rfl

/-- Under the `[1, ∞)`-constrained constant convention of Section 4 (`arXiv:2407.06804`,
line 1004), the infimum of `C ≥ 1` witnessing `HasQSCotype X ∞ 1 C` equals `1` for every
real seminormed space `X` (including `X = {0}`). -/
theorem iInf_ge_one_hasQSCotype_top_one (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    (⨅ (C : ℝ≥0) (_ : 1 ≤ C ∧ BanachLocalTheory.HasQSCotype X ∞ 1 C), (C : ℝ≥0∞)) = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun C hC ↦ by exact_mod_cast hC.1)
  exact iInf₂_le 1 ⟨le_rfl, BanachLocalTheory.hasQSCotype_top_one⟩

/-- **Proposition `\ref{Kahane}` (Kahane--Khinchin inequality on `[0, 1]`,
`\cite{diestel}*{p. 211}`)**: for all `s, s' ∈ (0, ∞)`, every real seminormed space `X`, and
every finite family `x : Fin N → X`,
`(∫ t in 0..1, ‖∑ j, rademacherSin (j + 1) t • x j‖ ^ s') ^ s'⁻¹ ≤ K_{s,s'} *
(∫ t in 0..1, ‖∑ j, rademacherSin (j + 1) t • x j‖ ^ s) ^ s⁻¹`. -/
theorem intervalIntegral_rademacherSin_le_kahaneConst_mul {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {N : ℕ} (x : Fin N → X) :
    (∫ t in (0 : ℝ)..1, ‖∑ j : Fin N, rademacherSin (j + 1) t • x j‖ ^ s') ^ s'⁻¹ ≤
      BanachLocalTheory.kahaneConst s s' *
        (∫ t in (0 : ℝ)..1, ‖∑ j : Fin N, rademacherSin (j + 1) t • x j‖ ^ s) ^ s⁻¹ := by
  have hint_eq (r : ℝ) :
      TauCeti.rademacherMomentKhintchine r x =
        (∫ t in (0 : ℝ)..1, ‖∑ k : Fin N, rademacherSin (k + 1) t • x k‖ ^ r) ^ r⁻¹ := by
    rw [BanachLocalTheory.rademacherMoment_eq_intervalIntegral_rademacherFun]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ t ∂volume, ∀ k : Fin N,
        rademacherSin (k + 1) t = MeasureTheory.rademacherFun (k + 1) t :=
      ae_all_iff.2 fun k ↦ rademacherSin_ae_eq_rademacherFun (Nat.succ_pos k)
    refine hae.mono fun t ht _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ht k]
  rw [← hint_eq s', ← hint_eq s]
  exact BanachLocalTheory.rademacherMoment_le_kahaneConst_mul hs hs' x

/-- **Proposition `\ref{Kahane}` (second part)**: for any `q : ℝ≥0∞` and `s, s₀ ∈ (0, ∞)`, a
real seminormed space `X` has `(q, s₀)`-cotype if and only if it has `(q, s)`-cotype, and
`C_{q, s}(X) ≤ C_{q, s₀}(X) * K_{s, s₀}`. -/
theorem hasQSCotype_iff_of_pos (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (q : ℝ≥0∞) {s s₀ : ℝ} (hs : 0 < s) (hs₀ : 0 < s₀) :
    (∃ C : ℝ≥0, BanachLocalTheory.HasQSCotype X q s₀ C) ↔
      (∃ C : ℝ≥0, BanachLocalTheory.HasQSCotype X q s C) := by
  have himpl : ∀ {r r' : ℝ}, 0 < r → 0 < r' →
      (∃ C : ℝ≥0, BanachLocalTheory.HasQSCotype X q r' C) →
      ∃ C : ℝ≥0, BanachLocalTheory.HasQSCotype X q r C := by
    intro r r' hr hr' ⟨C, hC⟩
    have hK_nn : 0 ≤ BanachLocalTheory.kahaneConst r r' :=
      zero_le_one.trans (BanachLocalTheory.one_le_kahaneConst hr hr')
    let K : ℝ≥0 := ⟨BanachLocalTheory.kahaneConst r r', hK_nn⟩
    refine ⟨C * K, (BanachLocalTheory.hasQSCotype_iff q r (C * K)).2 fun n y ↦ ?_⟩
    calc ‖WithLp.toLp q y‖
        ≤ (C : ℝ) * TauCeti.rademacherMomentKhintchine r' y := hC.norm_toLp_le y
      _ ≤ (C : ℝ) * ((K : ℝ) * TauCeti.rademacherMomentKhintchine r y) :=
          mul_le_mul_of_nonneg_left
            (BanachLocalTheory.rademacherMoment_le_kahaneConst_mul hr hr' y) C.2
      _ = ((C * K : ℝ≥0) : ℝ) * TauCeti.rademacherMomentKhintchine r y := by
          push_cast; ring
  exact ⟨himpl hs hs₀, himpl hs₀ hs⟩

/-- **Proposition `\ref{Kahane}` (constant inequality)**:
`C_{q, s}(X) ≤ C_{q, s₀}(X) * K_{s, s₀}` for all `s, s₀ ∈ (0, ∞)`. -/
theorem qsCotypeConst_le_mul_kahaneConst (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (q : ℝ≥0∞) {s s₀ : ℝ} (hs : 0 < s) (hs₀ : 0 < s₀) :
    BanachLocalTheory.qsCotypeConst X q s ≤
      BanachLocalTheory.qsCotypeConst X q s₀ *
        ENNReal.ofReal (BanachLocalTheory.kahaneConst s s₀) := by
  have hK_ge1 : 1 ≤ BanachLocalTheory.kahaneConst s s₀ :=
    BanachLocalTheory.one_le_kahaneConst hs hs₀
  let K : ℝ≥0 := ⟨BanachLocalTheory.kahaneConst s s₀, zero_le_one.trans hK_ge1⟩
  have hK_ne0 : (K : ℝ≥0∞) ≠ 0 := by
    have hK_pos : (0 : ℝ≥0) < K := zero_lt_one.trans_le (by exact_mod_cast hK_ge1)
    exact ENNReal.coe_ne_zero.2 hK_pos.ne'
  have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal (BanachLocalTheory.kahaneConst s s₀) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [← hK_eq]
  by_cases htop : BanachLocalTheory.qsCotypeConst X q s₀ = ∞
  · rw [htop, ENNReal.top_mul hK_ne0]
    exact le_top
  · set C₀ : ℝ≥0 := (BanachLocalTheory.qsCotypeConst X q s₀).toNNReal
    have hC₀ : (C₀ : ℝ≥0∞) = BanachLocalTheory.qsCotypeConst X q s₀ := ENNReal.coe_toNNReal htop
    rw [← hC₀]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ≥0 := ε / (K + 1)
    have hδ_pos : 0 < δ := div_pos hε (add_pos_of_nonneg_of_pos K.2 zero_lt_one)
    have hlt : BanachLocalTheory.qsCotypeConst X q s₀ < ((C₀ + δ : ℝ≥0) : ℝ≥0∞) := by
      rw [← hC₀, ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right C₀ hδ_pos
    have hC₀δ := BanachLocalTheory.hasQSCotype_of_qsCotypeConst_lt hlt
    have hCK : BanachLocalTheory.HasQSCotype X q s ((C₀ + δ) * K) :=
      (BanachLocalTheory.hasQSCotype_iff q s ((C₀ + δ) * K)).2 fun n y ↦ by
        calc ‖WithLp.toLp q y‖
            ≤ ((C₀ + δ : ℝ≥0) : ℝ) * TauCeti.rademacherMomentKhintchine s₀ y := hC₀δ.norm_toLp_le y
          _ ≤ ((C₀ + δ : ℝ≥0) : ℝ) * ((K : ℝ) * TauCeti.rademacherMomentKhintchine s y) :=
              mul_le_mul_of_nonneg_left
                (BanachLocalTheory.rademacherMoment_le_kahaneConst_mul hs hs₀ y) (C₀ + δ).2
          _ = (((C₀ + δ) * K : ℝ≥0) : ℝ) * TauCeti.rademacherMomentKhintchine s y := by
              push_cast; ring
    have hδK : ((δ * K : ℝ≥0) : ℝ≥0∞) ≤ ε := by
      rw [ENNReal.coe_le_coe]
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ε.2
    calc BanachLocalTheory.qsCotypeConst X q s
        ≤ (((C₀ + δ) * K : ℝ≥0) : ℝ≥0∞) := BanachLocalTheory.qsCotypeConst_le_of_hasQSCotype hCK
      _ = (C₀ : ℝ≥0∞) * (K : ℝ≥0∞) + ((δ * K : ℝ≥0) : ℝ≥0∞) := by
          rw [add_mul, ENNReal.coe_add, ENNReal.coe_mul]
      _ ≤ (C₀ : ℝ≥0∞) * (K : ℝ≥0∞) + (ε : ℝ≥0∞) := add_le_add_right hδK _

/-- Monotonicity of `(q, s)`-cotype constants in `q`: `0 < q ≤ q'` implies
`C_{q', s}(X) ≤ C_{q, s}(X)`. -/
theorem qsCotypeConst_mono_exponent_paper (X : Type*) [SeminormedAddCommGroup X]
    {q q' : ℝ≥0∞} {s : ℝ} (hq : 0 < q) (hqq' : q ≤ q') :
    BanachLocalTheory.qsCotypeConst X q' s ≤ BanachLocalTheory.qsCotypeConst X q s :=
  BanachLocalTheory.qsCotypeConst_mono_exponent hqq' hq

/-- `K_{s, s'} = 1` whenever `0 < s' ≤ s`. -/
theorem kahaneConst_eq_one_of_le_paper {s s' : ℝ} (hs' : 0 < s') (hs's : s' ≤ s) :
    BanachLocalTheory.kahaneConst s s' = 1 :=
  BanachLocalTheory.kahaneConst_eq_one_of_le hs' hs's

/-- `C_{∞, s}(X) = 1` for every nontrivial real normed space `X` and all `s ≥ 1`. -/
theorem qsCotypeConst_top_eq_one_paper (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] {s : ℝ} (hs : 1 ≤ s) :
    BanachLocalTheory.qsCotypeConst X ∞ s = 1 :=
  BanachLocalTheory.qsCotypeConst_top_eq_one hs

/-- **Proposition `\ref{Kahane-specific}` (first part, `\cite{latole}*{Remark 2}`)**:
for all `s ∈ (0, 1]` and `s' ∈ [s, 2]`, `K_{s, s'} = 2^{1/s - 1/s'}`. -/
theorem kahaneConst_eq_two_rpow_of_le_one_le_two {s s' : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hss' : s ≤ s') (hs'2 : s' ≤ 2) :
    BanachLocalTheory.kahaneConst s s' = (2 : ℝ) ^ (1 / s - 1 / s') :=
  BanachLocalTheory.kahaneConst_of_le_one_le_two hs0 hs1 hss' hs'2

/-- **Proposition `\ref{Kahane-specific}` (second part)**: for all `s ∈ (0, ∞)`,
`K_{s, 1} = 2^{max{1/s - 1, 0}}`. -/
theorem kahaneConst_one_eq_two_rpow_max_paper {s : ℝ} (hs0 : 0 < s) :
    BanachLocalTheory.kahaneConst s 1 = (2 : ℝ) ^ max (1 / s - 1) 0 :=
  BanachLocalTheory.kahaneConst_one_eq_two_rpow_max hs0

end GeneralCotypeTheory

/-! ### 3. Section 4 Main Theorem: `(q, s)`-Cotype Constants of `ℓ₁(𝕜)` -/

section CotypeOfL1

private lemma ennreal_norm_lp_one_eq_tsum {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ENNReal.ofReal ‖x‖ = ∑' j : ℕ, ‖(x : ℕ → 𝕜) j‖ₑ := by
  have h1 : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal) x, h1, one_div_one]
  simp only [Real.rpow_one]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
    (by simpa [h1] using (lp.memℓp x).summable)]
  exact tsum_congr fun j ↦ ofReal_norm ((x : ℕ → 𝕜) j)

/-- **Equation `\eqref{auxiliary1}`**: for `q ∈ [1, ∞]` and any finite family
`x : Fin N → lp (fun _ : ℕ ↦ 𝕜) 1`,
`(∑_{k=1}^N ‖x^{(k)}‖_{ℓ₁}^q)^{1/q} ≤ ∑_{j=0}^∞ (∑_{k=1}^N |x_j^{(k)}|^q)^{1/q}`. -/
theorem norm_toLp_lp_one_le_tsum_norm_toLp {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {N : ℕ} (x : Fin N → lp (fun _ : ℕ ↦ 𝕜) 1) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤
      ∑' j : ℕ, ENNReal.ofReal ‖WithLp.toLp q (fun k : Fin N ↦ (x k : ℕ → 𝕜) j)‖ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [PiLp.norm_eq_ciSup]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
    have hsum_ne_top :
        (∑' j : ℕ, ENNReal.ofReal ‖WithLp.toLp ∞ (fun m : Fin N ↦ (x m : ℕ → 𝕜) j)‖) ≠ ∞ := by
      refine ne_of_lt (lt_of_le_of_lt ?_
        ((ENNReal.sum_lt_top (s := Finset.univ)).2 fun k _ ↦
          lt_top_iff_ne_top.2 (eNorm_ne_top (x := x k))))
      have hterm (k : Fin N) : ‖x k‖ₑ = ∑' j : ℕ, ‖(x k : ℕ → 𝕜) j‖ₑ :=
        (ofReal_norm (x k)).symm.trans (ennreal_norm_lp_one_eq_tsum (x k))
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
        ← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
      refine tsum_le_tsum fun j ↦ ?_
      rw [PiLp.norm_eq_ciSup]
      have hsup_le : (⨆ m : Fin N, ‖(x m : ℕ → 𝕜) j‖) ≤ ∑ m : Fin N, ‖(x m : ℕ → 𝕜) j‖ :=
        ciSup_le fun m ↦ Finset.single_le_sum (f := fun i : Fin N ↦ ‖(x i : ℕ → 𝕜) j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ m)
      calc ENNReal.ofReal (⨆ m : Fin N, ‖(x m : ℕ → 𝕜) j‖)
          ≤ ENNReal.ofReal (∑ m : Fin N, ‖(x m : ℕ → 𝕜) j‖) := ENNReal.ofReal_le_ofReal hsup_le
        _ = ∑ m : Fin N, ‖(x m : ℕ → 𝕜) j‖ₑ := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
            exact Finset.sum_congr rfl fun m _ ↦ ofReal_norm _
    rw [ENNReal.ofReal_le_iff_le_toReal hsum_ne_top]
    refine ciSup_le fun k ↦ ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal hsum_ne_top, ennreal_norm_lp_one_eq_tsum (x k)]
    refine tsum_le_tsum fun j ↦ ?_
    rw [← ofReal_norm, PiLp.norm_eq_ciSup]
    exact ENNReal.ofReal_le_ofReal
      (le_ciSup (f := fun m : Fin N ↦ ‖(x m : ℕ → 𝕜) j‖) (Finite.bddAbove_range _) k)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq_top
    let u : ℕ → ℕ → 𝕜 := fun k j ↦ if hk : k < N then (x ⟨k, hk⟩ : ℕ → 𝕜) j else 0
    have hlhs :
        ENNReal.ofReal ‖WithLp.toLp q x‖ =
          (∑' k : ℕ, (∑' j : ℕ, ‖u k j‖ₑ ^ (1 : ℝ≥0∞).toReal) ^
            (q.toReal / (1 : ℝ≥0∞).toReal)) ^ (1 / q.toReal) := by
      rw [PiLp.norm_eq_sum hq_pos,
        ← ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      congr 1
      rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        have hzero : (∑' j : ℕ, ‖u k j‖ₑ ^ (1 : ℝ≥0∞).toReal) = 0 :=
          tsum_eq_zero_iff.2 fun j ↦ by simp [u, hk, ENNReal.toReal_one]
        rw [hzero, ENNReal.toReal_one, div_one, ENNReal.zero_rpow_of_pos hq_pos]]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrow : (∑' j : ℕ, ‖u k.1 j‖ₑ ^ (1 : ℝ≥0∞).toReal) = ENNReal.ofReal ‖x k‖ := by
        simp only [ENNReal.toReal_one, ENNReal.rpow_one, u, k.2, ↓reduceDIte]
        exact (ennreal_norm_lp_one_eq_tsum (x k)).symm
      rw [hrow, ENNReal.toReal_one, div_one,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
    have hrhs :
        (∑' j : ℕ, ENNReal.ofReal ‖WithLp.toLp q (fun k : Fin N ↦ (x k : ℕ → 𝕜) j)‖) =
          (∑' j : ℕ, (∑' k : ℕ, ‖u k j‖ₑ ^ q.toReal) ^
            ((1 : ℝ≥0∞).toReal / q.toReal)) ^ (1 / (1 : ℝ≥0∞).toReal) := by
      simp only [ENNReal.toReal_one, one_div_one, ENNReal.rpow_one]
      refine tsum_congr fun j ↦ ?_
      rw [PiLp.norm_eq_sum hq_pos,
        ← ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      congr 1
      rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
        rw [Finset.mem_range] at hk
        simp only [u, hk, ↓reduceDIte, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [u, k.2, ↓reduceDIte]
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
    rw [hlhs, hrhs]
    exact tsum_rpow_tsum_rpow_le_mixed zero_lt_one hq (lt_top_iff_ne_top.2 hq_top) u

private lemma tsum_rademacherMoment_one_lp_one_eq {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (x : Fin N → lp (fun _ : ℕ ↦ 𝕜) 1) :
    (∑' j : ℕ, ENNReal.ofReal
      (TauCeti.rademacherMomentKhintchine 1 (fun k : Fin N ↦ (x k : ℕ → 𝕜) j))) =
      ENNReal.ofReal (TauCeti.rademacherMomentKhintchine 1 x) := by
  have h1 : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
  have hterm_eq (j : ℕ) :
      TauCeti.rademacherMomentKhintchine 1 (fun k : Fin N ↦ (x k : ℕ → 𝕜) j) =
        𝔼 ε : Fin N → ℤˣ, ‖((∑ k : Fin N, ε k • x k : lp (fun _ : ℕ ↦ 𝕜) 1) : ℕ → 𝕜) j‖ := by
    rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    rw [Real.rpow_one]
    congr 1
    have hsum_apply :
        ((∑ k : Fin N, ε k • x k : lp (fun _ : ℕ ↦ 𝕜) 1) : ℕ → 𝕜) j =
          ∑ k : Fin N, ε k • (x k : ℕ → 𝕜) j := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Units.smul_def, Units.smul_def]
      rfl
    rw [hsum_apply]
  have hsum_eps (ε : Fin N → ℤˣ) :
      Summable fun j : ℕ ↦ ‖((∑ k : Fin N, ε k • x k : lp (fun _ : ℕ ↦ 𝕜) 1) : ℕ → 𝕜) j‖ := by
    simpa [h1] using (lp.memℓp (∑ k : Fin N, ε k • x k)).summable
  have htsum_eps (ε : Fin N → ℤˣ) :
      (∑' j : ℕ, ‖((∑ k : Fin N, ε k • x k : lp (fun _ : ℕ ↦ 𝕜) 1) : ℕ → 𝕜) j‖) =
        ‖∑ k : Fin N, ε k • x k‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simp [h1]
  have hsummable_j :
      Summable fun j : ℕ ↦
        TauCeti.rademacherMomentKhintchine 1 (fun k : Fin N ↦ (x k : ℕ → 𝕜) j) := by
    simp_rw [hterm_eq, Fintype.expect_eq_sum_div_card]
    exact (summable_sum fun ε _ ↦ hsum_eps ε).div_const _
  have htsum_real :
      (∑' j : ℕ, TauCeti.rademacherMomentKhintchine 1 (fun k : Fin N ↦ (x k : ℕ → 𝕜) j)) =
        TauCeti.rademacherMomentKhintchine 1 x := by
    simp_rw [hterm_eq, Fintype.expect_eq_sum_div_card]
    rw [tsum_div_const, Summable.tsum_finsetSum fun ε _ ↦ hsum_eps ε]
    simp_rw [htsum_eps]
    rw [← Fintype.expect_eq_sum_div_card, TauCeti.rademacherMoment_def_khintchine, inv_one,
      Real.rpow_one]
    exact Finset.expect_congr rfl fun _ _ ↦ (Real.rpow_one _).symm
  rw [← htsum_real, ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ TauCeti.rademacherMoment_nonneg_khintchine 1 _) hsummable_j]

/-- **Upper bound at `s = 1`**: for all `q ∈ [2, ∞]` and `𝕜 ∈ {ℝ, ℂ}`,
`C_{q, 1}(ℓ₁(𝕜)) ≤ 2^{1/q}`. -/
theorem qsCotypeConst_lp_one_one_le (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} (hq : 2 ≤ q) :
    BanachLocalTheory.qsCotypeConst (lp (fun _ : ℕ ↦ 𝕜) 1) q 1 ≤ (2 : ℝ≥0∞) ^ q⁻¹.toReal := by
  let C : ℝ≥0 := ⟨(2 : ℝ) ^ q⁻¹.toReal, by positivity⟩
  have hC : (C : ℝ≥0∞) = (2 : ℝ≥0∞) ^ q⁻¹.toReal := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((2 : ℝ) ^ q⁻¹.toReal) = _
    rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [← hC]
  refine BanachLocalTheory.qsCotypeConst_le_of_hasQSCotype
    ((BanachLocalTheory.hasQSCotype_iff q 1 C).2 fun N x ↦ ?_)
  have hbound :
      ENNReal.ofReal ‖WithLp.toLp q x‖ ≤
        ENNReal.ofReal ((C : ℝ) * TauCeti.rademacherMomentKhintchine 1 x) := by
    calc ENNReal.ofReal ‖WithLp.toLp q x‖
        ≤ ∑' j : ℕ, ENNReal.ofReal ‖WithLp.toLp q (fun k : Fin N ↦ (x k : ℕ → 𝕜) j)‖ :=
          norm_toLp_lp_one_le_tsum_norm_toLp (one_le_two.trans hq) x
      _ ≤ ∑' j : ℕ, (C : ℝ≥0∞) *
            ENNReal.ofReal
              (TauCeti.rademacherMomentKhintchine 1 (fun k : Fin N ↦ (x k : ℕ → 𝕜) j)) := by
          refine tsum_le_tsum fun j ↦ ?_
          rw [← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
          exact ENNReal.ofReal_le_ofReal
            (BanachLocalTheory.norm_toLp_le_two_rpow_mul_rademacherMoment_one hq _)
      _ = (C : ℝ≥0∞) *
            ∑' j : ℕ, ENNReal.ofReal
              (TauCeti.rademacherMomentKhintchine 1 (fun k : Fin N ↦ (x k : ℕ → 𝕜) j)) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((C : ℝ) * TauCeti.rademacherMomentKhintchine 1 x) := by
          rw [tsum_rademacherMoment_one_lp_one_eq x,
            ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (NNReal.coe_nonneg C) (TauCeti.rademacherMoment_nonneg_khintchine 1 x))).1 hbound

/-- **Section 4 Main Theorem (upper bound)**: for all `q ∈ [2, ∞]` and `s ∈ (0, ∞)`,
`C_{q, s}(ℓ₁(𝕜)) ≤ 2^{1/q + max{1/s - 1, 0}}`. -/
theorem qsCotypeConst_lp_one_le (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} (hq : 2 ≤ q)
    {s : ℝ} (hs : 0 < s) :
    BanachLocalTheory.qsCotypeConst (lp (fun _ : ℕ ↦ 𝕜) 1) q s ≤
      (2 : ℝ≥0∞) ^ (q⁻¹.toReal + max (1 / s - 1) 0) := by
  calc BanachLocalTheory.qsCotypeConst (lp (fun _ : ℕ ↦ 𝕜) 1) q s
      ≤ BanachLocalTheory.qsCotypeConst (lp (fun _ : ℕ ↦ 𝕜) 1) q 1 *
          ENNReal.ofReal (BanachLocalTheory.kahaneConst s 1) :=
        qsCotypeConst_le_mul_kahaneConst _ q hs zero_lt_one
    _ ≤ (2 : ℝ≥0∞) ^ q⁻¹.toReal *
          ENNReal.ofReal ((2 : ℝ) ^ max (1 / s - 1) 0) := by
        rw [kahaneConst_one_eq_two_rpow_max_paper hs]
        exact mul_le_mul_of_nonneg_right (qsCotypeConst_lp_one_one_le 𝕜 hq) bot_le
    _ = (2 : ℝ≥0∞) ^ (q⁻¹.toReal + max (1 / s - 1) 0) := by
        rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
          ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]

private noncomputable def bilinRowEvalMap
    (A : C₀(ℕ, ℝ) →L[ℝ] StrongDual ℝ C₀(ℕ, ℝ)) (N : ℕ) :
    C₀(ℕ, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  let L : C₀(ℕ, ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    { toFun := fun x ↦
        ⟨fun j ↦ if j < N then A x (basisVec ℝ j) else 0,
          memℓp_gen (by
            have h1 : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
            simp only [h1, Real.rpow_one]
            refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
            rw [Finset.mem_range, not_lt] at hj
            simp [hj])⟩
      map_add' := fun x y ↦ by
        ext j
        simp only [lp.coeFn_add, Pi.add_apply]
        by_cases hj : j < N <;> simp [hj, map_add]
      map_smul' := fun c x ↦ by
        ext j
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases hj : j < N <;> simp [hj, map_smul] }
  L.mkContinuous ‖A‖ (fun x ↦ by
    have h1 : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simp only [h1, one_div_one, Real.rpow_one]
    have hval (j : ℕ) : ((L x : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) j =
        if j < N then A x (basisVec ℝ j) else 0 := rfl
    simp_rw [hval]
    have hsum_eq :
        (∑' j : ℕ, ‖if j < N then A x (basisVec ℝ j) else 0‖) =
          ∑ j ∈ Finset.range N, ‖A x (basisVec ℝ j)‖ := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Finset.mem_range.1 hj]
      · intro j hj
        rw [Finset.mem_range, not_lt] at hj
        simp [hj]
    rw [hsum_eq]
    have hAx : ∑ j ∈ Finset.range N, ‖A x (basisVec ℝ j)‖ ≤ ‖A x‖ := by
      simpa only [basisVec_eq_single_one] using
        ZeroAtInftyContinuousMap.sum_norm_apply_single_one_le (A x) (Finset.range N)
    exact hAx.trans (A.le_opNorm x))

private lemma bilinRowEvalMap_norm_apply (A : C₀(ℕ, ℝ) →L[ℝ] StrongDual ℝ C₀(ℕ, ℝ))
    (N : ℕ) (x : C₀(ℕ, ℝ)) :
    ‖bilinRowEvalMap A N x‖ = ∑ j ∈ Finset.range N, ‖A x (basisVec ℝ j)‖ := by
  have h1 : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [h1, one_div_one, Real.rpow_one]
  rw [tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [bilinRowEvalMap, Finset.mem_range.1 hj]
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    simp [bilinRowEvalMap, hj]

private lemma norm_bilinRowEvalMap_le (A : C₀(ℕ, ℝ) →L[ℝ] StrongDual ℝ C₀(ℕ, ℝ)) (N : ℕ) :
    ‖bilinRowEvalMap A N‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  rw [bilinRowEvalMap_norm_apply]
  have hAx : ∑ j ∈ Finset.range N, ‖A x (basisVec ℝ j)‖ ≤ ‖A x‖ := by
    simpa only [basisVec_eq_single_one] using
      ZeroAtInftyContinuousMap.sum_norm_apply_single_one_le (A x) (Finset.range N)
  exact hAx.trans (A.le_opNorm x)

private lemma norm_sum_rademacher_basisVec_real_le_one (N : ℕ) (ε : Fin N → ℤˣ) :
    ‖∑ k : Fin N, ε k • basisVec ℝ k‖ ≤ 1 := by
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun m ↦ ?_
  rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  by_cases hm : m < N
  · let k₀ : Fin N := ⟨m, hm⟩
    have hsum : (∑ k : Fin N, (ε k • basisVec ℝ k) m) = ((ε k₀ : ℤ) : ℝ) := by
      rw [Fintype.sum_eq_single k₀]
      · simp [k₀, Units.smul_def]
      · intro k hk
        have hne : m ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
        simp [basisVec_apply, hne]
    rw [hsum]
    rcases Int.units_eq_one_or (ε k₀) with h1 | h1 <;> simp [h1]
  · have hsum : (∑ k : Fin N, (ε k • basisVec ℝ k) m) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : m ≠ (k : ℕ) := by omega
      simp [basisVec_apply, hne]
    rw [hsum, norm_zero]
    exact zero_le_one

private noncomputable def lpOneRealToRCLike (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ ℝ) 1 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ 𝕜) 1 where
  toFun x :=
    ⟨fun j ↦ ((x : ℕ → ℝ) j : 𝕜),
      memℓp_gen (by
        have h1 : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
        simpa [h1] using (lp.memℓp x).summable)⟩
  map_add' x y := by
    ext j
    simp only [lp.coeFn_add, Pi.add_apply, map_add]
  map_smul' c x := by
    ext j
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
  norm_map' x := by
    have h1 : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simp [h1]

/-- **Section 4 Main Theorem (lower bound)**: for all `q ∈ [2, ∞]`, `s ∈ (0, ∞)`, and
`𝕜 ∈ {ℝ, ℂ}`, `2^{1/q} ≤ C_{q, s}(ℓ₁(𝕜))`. -/
theorem two_rpow_inv_le_qsCotypeConst_lp_one (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} (hq : 2 ≤ q)
    {s : ℝ} (hs : 0 < s) :
    (2 : ℝ≥0∞) ^ q⁻¹.toReal ≤ BanachLocalTheory.qsCotypeConst (lp (fun _ : ℕ ↦ 𝕜) 1) q s := by
  have hq0 : 0 < q := zero_lt_two.trans_le hq
  have hreal_bound :
      (2 : ℝ≥0∞) ^ q⁻¹.toReal ≤ BanachLocalTheory.qsCotypeConst (lp (fun _ : ℕ ↦ ℝ) 1) q s := by
    have hL_eq : anisoLittlewoodConst ℝ 1 q = (2 : ℝ≥0∞) ^ q⁻¹.toReal := by
      have h := anisoLittlewoodConst_real_eq_two_rpow_max (le_rfl : (1 : ℝ≥0∞) ≤ 1)
        (one_le_two.trans hq)
        (by
          rw [inv_one, ENNReal.toReal_one]
          have hq_inv : q⁻¹.toReal ≤ 1 / 2 := by
            have h1 : q⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 hq
            have h2 := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 two_ne_zero) h1
            simp [ENNReal.toReal_inv] at h2
            rw [ENNReal.toReal_inv]
            linarith
          linarith)
      have hmax : max (0 : ℝ) ((1 : ℝ≥0∞)⁻¹.toReal + q⁻¹.toReal - 1) = q⁻¹.toReal := by
        rw [inv_one, ENNReal.toReal_one, add_comm, add_sub_cancel_right]
        exact max_eq_right ENNReal.toReal_nonneg
      rwa [hmax] at h
    rw [← hL_eq, BanachLocalTheory.qsCotypeConst_def]
    refine le_iInf₂ fun C hC ↦ ?_
    refine anisoLittlewoodConst_le_of_isAdmissible
      ((isAdmissibleAniso_iff (𝕜 := ℝ) 1 q C).2 fun A ↦ ?_)
    rw [bilinAnisoENorm_eq_iSup_range zero_lt_one hq0 A]
    refine iSup_le fun N ↦ ?_
    let AN := bilinRowEvalMap A N
    let v : Fin N → lp (fun _ : ℕ ↦ ℝ) 1 := fun k ↦ AN (basisVec ℝ k)
    have hlhs_eq :
        seqFinsetENorm q (Finset.range N)
            (fun k ↦ seqFinsetENorm 1 (Finset.range N)
              (fun j ↦ ‖A (basisVec ℝ k) (basisVec ℝ j)‖ₑ)) =
          ENNReal.ofReal ‖WithLp.toLp q v‖ := by
      have hrow_eq (k : ℕ) :
          seqFinsetENorm 1 (Finset.range N)
              (fun j ↦ ‖A (basisVec ℝ k) (basisVec ℝ j)‖ₑ) =
            ‖AN (basisVec ℝ k)‖ₑ := by
        rw [seqFinsetENorm_of_ne_top ENNReal.one_ne_top]
        simp only [ENNReal.toReal_one, div_self one_ne_zero, ENNReal.rpow_one, ← ofReal_norm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _,
          ← bilinRowEvalMap_norm_apply A N]
      simp_rw [hrow_eq]
      rcases eq_or_ne q ∞ with rfl | hq_top
      · rw [seqFinsetENorm_top, PiLp.norm_eq_ciSup]
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
        have hsup_ne_top :
            ((Finset.range N).sup fun i : ℕ ↦ ‖AN (basisVec ℝ i)‖ₑ) ≠ ∞ :=
          ((Finset.range N).sup_lt_iff ENNReal.zero_lt_top).2
            (fun i _ ↦ lt_top_iff_ne_top.2 eNorm_ne_top) |>.ne
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun k hk ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal
            (le_ciSup (f := fun i : Fin N ↦ ‖AN (basisVec ℝ i.1)‖) (Finite.bddAbove_range _)
              ⟨k, Finset.mem_range.1 hk⟩)
        · rw [ENNReal.ofReal_le_iff_le_toReal hsup_ne_top]
          refine ciSup_le fun k ↦ ?_
          rw [← ENNReal.ofReal_le_iff_le_toReal hsup_ne_top]
          change ENNReal.ofReal ‖AN (basisVec ℝ k.1)‖ ≤ _
          rw [ofReal_norm]
          exact Finset.le_sup (f := fun i : ℕ ↦ ‖AN (basisVec ℝ i)‖ₑ) (Finset.mem_range.2 k.2)
      · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq_top
        rw [seqFinsetENorm_of_ne_top hq_top, PiLp.norm_eq_sum hq_pos,
          ← ENNReal.ofReal_rpow_of_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
    have hrhs_le : TauCeti.rademacherMomentKhintchine s v ≤ ‖A‖ := by
      rw [TauCeti.rademacherMoment_def_khintchine]
      have hpt (ε : Fin N → ℤˣ) : ‖∑ k : Fin N, ε k • v k‖ ^ s ≤ ‖A‖ ^ s := by
        have hsum_eq : ∑ k : Fin N, ε k • v k = AN (∑ k : Fin N, ε k • basisVec ℝ k) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Units.smul_def, Units.smul_def, map_zsmul]
        have hnorm_le : ‖∑ k : Fin N, ε k • v k‖ ≤ ‖A‖ := by
          rw [hsum_eq]
          calc ‖AN (∑ k : Fin N, ε k • basisVec ℝ k)‖
              ≤ ‖AN‖ * ‖∑ k : Fin N, ε k • basisVec ℝ k‖ := AN.le_opNorm _
            _ ≤ ‖A‖ * 1 :=
                mul_le_mul (norm_bilinRowEvalMap_le A N)
                  (norm_sum_rademacher_basisVec_real_le_one N ε)
                  (norm_nonneg _) (norm_nonneg A)
            _ = ‖A‖ := mul_one _
        exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le hs.le
      calc (𝔼 ε : Fin N → ℤˣ, ‖∑ k : Fin N, ε k • v k‖ ^ s) ^ s⁻¹
          ≤ (𝔼 _ε : Fin N → ℤˣ, ‖A‖ ^ s) ^ s⁻¹ :=
            Real.rpow_le_rpow
              (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.expect_le_expect fun ε _ ↦ hpt ε) (inv_nonneg.2 hs.le)
        _ = (‖A‖ ^ s) ^ s⁻¹ := by
            rw [Finset.expect_const (Finset.univ_nonempty (α := Fin N → ℤˣ))]
        _ = ‖A‖ := by
            rw [← Real.rpow_mul (norm_nonneg A), mul_inv_cancel₀ hs.ne', Real.rpow_one]
    rw [hlhs_eq, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (hC.norm_toLp_le v).trans (mul_le_mul_of_nonneg_left hrhs_le C.2)
  exact hreal_bound.trans
    (BanachLocalTheory.qsCotypeConst_le_of_linearIsometry (lpOneRealToRCLike 𝕜))

/-- **Section 4 Main Theorem (complete two-sided estimate)**: for all `q ∈ [2, ∞]`,
`s ∈ (0, ∞)`, and `𝕜 ∈ {ℝ, ℂ}`,
`2^{1/q} ≤ C_{q, s}(ℓ₁(𝕜)) ≤ 2^{1/q + max{1/s - 1, 0}}`. -/
theorem qsCotypeConst_lp_one_bounds (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} (hq : 2 ≤ q)
    {s : ℝ} (hs : 0 < s) :
    (2 : ℝ≥0∞) ^ q⁻¹.toReal ≤ BanachLocalTheory.qsCotypeConst (lp (fun _ : ℕ ↦ 𝕜) 1) q s ∧
      BanachLocalTheory.qsCotypeConst (lp (fun _ : ℕ ↦ 𝕜) 1) q s ≤
        (2 : ℝ≥0∞) ^ (q⁻¹.toReal + max (1 / s - 1) 0) :=
  ⟨two_rpow_inv_le_qsCotypeConst_lp_one 𝕜 hq hs, qsCotypeConst_lp_one_le 𝕜 hq hs⟩

/-- **Section 4 Main Theorem (exact evaluation for `s ≥ 1`)**: for all `q ∈ [2, ∞]`,
`s ∈ [1, ∞)`, and `𝕜 ∈ {ℝ, ℂ}`, `C_{q, s}(ℓ₁(𝕜)) = 2^{1/q}`. -/
theorem qsCotypeConst_lp_one_eq_of_one_le (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} (hq : 2 ≤ q)
    {s : ℝ} (hs : 1 ≤ s) :
    BanachLocalTheory.qsCotypeConst (lp (fun _ : ℕ ↦ 𝕜) 1) q s = (2 : ℝ≥0∞) ^ q⁻¹.toReal := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hmax : max (1 / s - 1) 0 = 0 := max_eq_right (sub_nonpos.2 ((div_le_one hs0).2 hs))
  have ⟨hlow, hup⟩ := qsCotypeConst_lp_one_bounds 𝕜 hq hs0
  rw [hmax, add_zero] at hup
  exact le_antisymm hup hlow

end CotypeOfL1

end Papers.arxiv_2407_06804

end
