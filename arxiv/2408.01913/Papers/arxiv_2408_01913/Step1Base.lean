module

public import Papers.arxiv_2408_01913.Step1Helpers

import Mathlib.Analysis.Analytic.Constructions

/-!
# Base-Step Spectral Root Selection and `0`-Sobolev Green's Function Bounds

Completes Step 1 (`s = 0 → 1`) of the multiscale base step in `arXiv:2408.01913v1`, constructing
`θ₁` and proving `ScalePropD` and `ScalePropF` at scale `1` (plus the `δ₀⁻²` Green's function
estimate on `Ω̃_k¹`) uniformly for `0 < ε₀ ≤ ε_bound`, `‖ε‖ ≤ ε₀`, `θ₀ ∈ complexStrip (R / 2)`,
and `E = v θ₀` (`ShiWen-manuscript.tex`, Section 4.2 Step 1, `\eqref{-+1}`–`\eqref{to1-1}`, lines
868–1195). Main declaration: `exists_step1_base`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

section Step1BaseLocal

variable {d : ℕ}
private lemma base_h0_props {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ} {l₀ : Fin d → ℤ}
    {B₁ Bt₁ A₁ : Finset (Fin d → ℝ)} {P₁ : ℝ → Set (Fin d → ℝ)}
    (hABC : ∀ θ₁ : ℂ, let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁;
      ScalePropA H' ω τ γ ε₀ 1 ∧ ScalePropB H' ω γ ε₀ 1 ∧ ScalePropC H' ω γ ε₀ 1) :
    let H0 := H.updateAt 0 0 l₀ B₁ Bt₁ A₁ P₁
    IsCaseC1At H0 ω τ γ ε₀ 0 0 = IsCaseC1At H ω τ γ ε₀ 0 0 ∧
    IsCaseC2At H0 ω τ γ ε₀ 0 0 = IsCaseC2At H ω τ γ ε₀ 0 0 ∧
    (Bt₁ : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H0.l_seq 1) ∧
    (∀ x, x ∈ Bt₁ ↔ -x ∈ Bt₁) ∧ A₁ ⊆ Bt₁ := by
  intro H0; have hABC0 := hABC 0; have hag0 := H.agreesUpTo_updateAt 0 0 l₀ B₁ Bt₁ A₁ P₁
  have hb0 := blocks_and_q_eq_of_agreesUpTo le_rfl hag0 ω γ ε₀ 0
  have hBt0 := H.updateAt_Btilde_tpl_self 0 0 l₀ B₁ Bt₁ A₁ P₁
  have hA0 := H.updateAt_A_tpl_self 0 0 l₀ B₁ Bt₁ A₁ P₁
  refine ⟨by rw [isCaseC1At_def, isCaseC1At_def, hb0.2.2.2.2.2.1, hb0.2.2.2.2.2.2.2.2.2],
    by rw [isCaseC2At_def, isCaseC2At_def, hb0.2.2.2.2.2.1, hb0.2.2.2.2.2.2.2.2.2],
    by have h := hABC0.1.Btilde_sub; rwa [hBt0] at h,
    fun x ↦ by have h := hABC0.1.Btilde_symm x; rwa [hBt0] at h,
    by have h := hABC0.2.2.A_sub_B.trans hABC0.1.B_sub_Btilde; rwa [hA0, hBt0] at h⟩

private lemma base_h0_caseC1 {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    (hc1 : IsCaseC1At H ω τ γ ε₀ 0 0) {l₀ : Fin d → ℤ} {B₁ Bt₁ A₁ : Finset (Fin d → ℝ)}
    {P₁ : ℝ → Set (Fin d → ℝ)} (hABC : ∀ θ₁ : ℂ, let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁;
      ScalePropA H' ω τ γ ε₀ 1 ∧ ScalePropB H' ω γ ε₀ 1 ∧ ScalePropC H' ω γ ε₀ 1) :
    l₀ = 0 ∧ (Bt₁ : Set (Fin d → ℝ)) ⊆ shiftedLattice 0 ∧ (∀ x, x ∈ Bt₁ ↔ -x ∈ Bt₁) ∧ A₁ ⊆ Bt₁ ∧
    (∀ y ∈ Bt₁, ‖y‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) ^ 3 + 50) := by
  obtain ⟨h0_c1, _, hBt1_sub0, hBt1_symm, hA1_sub_Bt1⟩ := base_h0_props hABC
  obtain ⟨hl0_eq, _, _, _, _, hBt1_rad0⟩ := (hABC 0).1.caseC1 (h0_c1.symm ▸ hc1)
  have hl0 : l₀ = 0 := by rwa [Nat.sub_self, H.updateAt_l_seq_self] at hl0_eq
  exact ⟨hl0, by rwa [cumShift_one, H.updateAt_l_seq_self, hl0] at hBt1_sub0, hBt1_symm,
    hA1_sub_Bt1, fun y hy ↦ by
      have h := hBt1_rad0 y (H.updateAt_Btilde_tpl_self 0 0 l₀ B₁ Bt₁ A₁ P₁ ▸ hy)
      simpa only [Nat.sub_self, scaleN_zero, Nat.cast_one, one_pow, mul_one] using h⟩

private lemma base_h0_caseC2 {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ} {θ₀ : ℂ}
    (hH0 : H.θ_seq 0 = θ₀) (hc2 : IsCaseC2At H ω τ γ ε₀ 0 0) {l₀ : Fin d → ℤ}
    {B₁ Bt₁ A₁ : Finset (Fin d → ℝ)} {P₁ : ℝ → Set (Fin d → ℝ)}
    (hABC : ∀ θ₁ : ℂ, let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁;
      ScalePropA H' ω τ γ ε₀ 1 ∧ ScalePropB H' ω γ ε₀ 1 ∧ ScalePropC H' ω γ ε₀ 1) :
    ‖l₀‖ ≤ 100 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3 ∧ (∃ c₀ : ℝ, (c₀ = 0 ∨ c₀ = 1 / 2) ∧ torusComplexNorm
      ((realDotOmega (halfVec l₀) ω : ℂ) + θ₀ - (c₀ : ℂ)) < (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3) ∧
      ∀ θ : ℝ, ∀ k : Fin d → ℝ, (k - halfVec l₀ ∈ QMinus H ω γ ε₀ θ 0 ∨ k + halfVec l₀ ∈ QPlus H ω γ
        ε₀ θ 0) → torusRealNorm (θ + realDotOmega k ω - c₀) < 3 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3))
    ∧ (Bt₁ : Set (Fin d → ℝ)) ⊆ shiftedLattice l₀ ∧ (∀ x, x ∈ Bt₁ ↔ -x ∈ Bt₁) ∧ A₁ ⊆ Bt₁ ∧
    (∀ y ∈ Bt₁, ‖y‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) ^ 5 + 50) := by
  obtain ⟨_, h0_c2, hBt1_sub0, hBt1_symm, hA1_sub_Bt1⟩ := base_h0_props hABC
  obtain ⟨hl0_rad0, _, hP0, ⟨c₀, hc0_val, hc0_close0, hc0_P0⟩, _, _, _, hBt1_rad0⟩ :=
    (hABC 0).1.caseC2 (h0_c2.symm ▸ hc2)
  have hl0_self := H.updateAt_l_seq_self 0 0 l₀ B₁ Bt₁ A₁ P₁
  have hag0 := H.agreesUpTo_updateAt 0 0 l₀ B₁ Bt₁ A₁ P₁
  have hb0 (θ : ℝ) := blocks_and_q_eq_of_agreesUpTo le_rfl hag0 ω γ ε₀ θ
  refine ⟨by rwa [Nat.sub_self, hl0_self] at hl0_rad0, ⟨c₀, hc0_val,
    by rwa [Nat.sub_self, hl0_self, (hag0.θ_eq 0 le_rfl).symm.trans hH0] at hc0_close0,
    fun θ k hk ↦ hc0_P0 θ k (by
      simp only [Nat.sub_self, hP0 θ, Set.mem_ofPred_eq, hl0_self, ← (hb0 θ).2.2.2.2.2.2.1,
        ← (hb0 θ).2.2.2.2.2.1]; exact hk)⟩, by rwa [cumShift_one, hl0_self] at hBt1_sub0, hBt1_symm,
    hA1_sub_Bt1, fun y hy ↦ by
      have h := hBt1_rad0 y (H.updateAt_Btilde_tpl_self 0 0 l₀ B₁ Bt₁ A₁ P₁ ▸ hy)
      simpa only [Nat.sub_self, scaleN_zero, Nat.cast_one, one_pow, mul_one] using h⟩
private def bC1 (γ τ : ℝ) : ℝ := γ ^ ((9 : ℝ) / 10) / (2 * 51 ^ τ)
private def bY2 (γ τ : ℝ) : ℝ := γ ^ ((5 : ℝ) / 6) / (2 * 101 ^ τ)
private def bFar (γ τ : ℝ) : ℝ := γ ^ ((9 : ℝ) / 10) / (2 * 100 ^ τ)
private def bKap (κ₁ γ τ : ℝ) : ℝ := min κ₁ (κ₁ ^ 2 * bFar γ τ ^ 2)
private abbrev BaseEpsPack (τ γ ε₀ R κ₁ W : ℝ) (v : ℂ → ℂ) : Prop :=
  let δ₀ := deltaSeq γ ε₀ 0; let δ₁ := deltaSeq γ ε₀ 1; let N₁ := (scaleN τ γ ε₀ 1 : ℝ)
  δ₀ < min γ (1 / 64) ∧ 2 * δ₀ ^ ((18 : ℝ) / 19) ≤ R / 2 ∧ 2 * δ₀ ^ ((5 : ℝ) / 8) ≤ R / 2 ∧
  (3 / 2) * δ₀ ^ ((5 : ℝ) / 8) ≤ 1 / 2 ∧ ((1 / 2) * (γ / (51 * N₁ ^ 3) ^ τ) < γ / (51 * N₁ ^ 3) ^ τ
  - δ₀ ^ ((18 : ℝ) / 19) ∧ bC1 γ τ * δ₀ ^ ((1 : ℝ) / 10) ≤ (1 / 2) * (γ / (51 * N₁ ^ 3) ^ τ)) ∧ ((1
  / 2) * (γ / (101 * N₁ ^ 5) ^ τ) < γ / (101 * N₁ ^ 5) ^ τ - (3 / 2) * δ₀ ^ ((5 : ℝ) / 8) ∧ bY2 γ τ
  * δ₀ ^ ((1 : ℝ) / 6) ≤ (1 / 2) * (γ / (101 * N₁ ^ 5) ^ τ)) ∧ ((1 / 2) * (γ / (100 * N₁ ^ 3) ^ τ) <
  γ / (100 * N₁ ^ 3) ^ τ - (3 / 2) * δ₀ ^ ((5 : ℝ) / 8) ∧ bFar γ τ * δ₀ ^ ((1 : ℝ) / 10) ≤ (1 / 2) *
  (γ / (100 * N₁ ^ 3) ^ τ)) ∧ δ₀ ^ ((18 : ℝ) / 19) + δ₀ ≤ (1 / 2) * δ₀ ^ ((2 : ℝ) / 3) ∧ δ₀ ^ ((2 :
  ℝ) / 3) ≤ (1 / 2) * δ₀ ^ ((5 : ℝ) / 8) ∧ δ₀ ^ (30 : ℕ) * W ≤ (1 / 2) * ((κ₁ * bC1 γ τ / 2) * δ₀ ^
  ((23 : ℝ) / 30)) ∧ δ₀ ^ (30 : ℕ) * W ≤ (1 / 2) * (κ₁ * bY2 γ τ ^ 2 * δ₀ ^ ((1 : ℝ) / 3)) ∧ (4 * W
  / κ₁) * δ₀ ^ ((88 : ℝ) / 3) ≤ δ₀ ^ (28 : ℝ) ∧ (8 * W * (2 * stripSupNorm R v + 1) / bKap κ₁ γ τ) *
  δ₀ ^ ((149 : ℝ) / 5) ≤ δ₀ ^ (28 : ℝ) ∧ 10 * δ₀ ^ (28 : ℝ) < δ₀ ^ ((18 : ℝ) / 19) ∧ δ₀ ^ (28 : ℝ) ≤
  (1 / 6) * δ₀ ^ ((2 : ℝ) / 3) ∧ 16 * δ₀ ^ (28 : ℝ) < (δ₀ ^ ((5 : ℝ) / 8)) ^ 2 ∧ (4 * (2 * W * δ₀ ^
  (30 : ℕ)) < δ₀ ∧ δ₀ < 2 * stripSupNorm R v) ∧ δ₁ ^ ((1 : ℝ) / 2) + δ₀ ^ (28 : ℝ) < δ₀ ^ ((18 : ℝ)
  / 19) ∧ δ₁ ^ ((1 : ℝ) / 2) + δ₀ ^ ((2 : ℝ) / 3) + δ₀ ^ (14 : ℝ) < δ₀ ^ ((5 : ℝ) / 8) ∧ 3 * δ₀ ^
  ((2 : ℝ) / 3) < δ₀ ^ ((5 : ℝ) / 8) ∧ δ₁ ^ ((2 : ℝ) / 75) ≤ 9 * κ₁ / 16 ∧ δ₁ ^ ((2 : ℝ) / 75) ≤ (3
  / 4) * bKap κ₁ γ τ * δ₀ ^ ((1 : ℝ) / 5) ∧ 4 * (1 + 2 / ((κ₁ * bC1 γ τ / 2) * δ₀ ^ ((23 : ℝ) /
  30))) ^ 2 * (1 + (4 * stripSupNorm R v + 1) / (9 * κ₁ / 16)) ≤ δ₁ ^ (-(1 : ℝ) / 15) ∧ 4 * (1 + 2 /
  (κ₁ * bY2 γ τ ^ 2 * δ₀ ^ ((1 : ℝ) / 3))) ^ 2 * (1 + 4 * (4 * stripSupNorm R v + 1) ^ 2 / ((3 / 4)
  * bKap κ₁ γ τ * δ₀ ^ ((1 : ℝ) / 5))) ≤ δ₁ ^ (-(1 : ℝ) / 15) ∧ 10 * δ₁ ^ ((2 : ℝ) / 3) + δ₀ ^ (28 :
  ℝ) ≤ δ₀ ∧ 10 * δ₁ ^ ((2 : ℝ) / 3) + δ₀ ^ (14 : ℝ) ≤ δ₀
private lemma base_schur_props {L : Fin d → ℤ} {Y A : Finset (Fin d → ℝ)} (hdisj : Disjoint Y A)
    (hY_sub : (Y : Set (Fin d → ℝ)) ⊆ shiftedLattice L) (hA_sub : (A : Set (Fin d → ℝ)) ⊆
    shiftedLattice L) {k : Fin d → ℝ} (hk : k ∈ shiftedLattice L) {R κ₁ κ₂ W m_d γ ε₀ ρ : ℝ} {v : ℂ
    → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m
    : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) (hW0 : 0 < W) (hm : 0 < m_d) (hW : sobolevNorm 0 (hoppingOp
    φ) ≤ ENNReal.ofReal W) {ε θ₀ c : ℂ} (hε_W : ‖ε‖ * W ≤ (deltaSeq γ ε₀ 0) ^ (30 : ℕ) * W) (hsmall
    : (deltaSeq γ ε₀ 0) ^ (30 : ℕ) * W ≤ (1 / 2) * m_d) (hD_strip : closedBall c ρ ⊆ complexStrip
    R) (hY_inv : ∀ z ∈ closedBall c ρ, IsUnit (blockOpMat Y v ω (v θ₀) ε (liftHopping φ) z).det ∧
      matZeroNorm (blockOpMat Y v ω (v θ₀) ε (liftHopping φ) z)⁻¹ ≤ 2 / m_d)
    {f g P : ℂ → ℂ} (hf_anal : AnalyticOnNhd ℂ f (closedBall c ρ)) (hg_anal : AnalyticOnNhd ℂ g
    (closedBall c ρ)) (hfg : ∀ z, f z = P z * g z) (hg_ne : ∀ z ∈ closedBall c ρ, g z ≠ 0) :
    let S_raw : ℂ → Matrix A A ℂ := fun z ↦ schurComplement (blockOpMat (Y ∪ A) v ω (v θ₀) ε
      (liftHopping φ) z)
    let r : ℂ → ℂ := fun z ↦ ((S_raw z).det - f z) / g z
    AnalyticOnNhd ℂ r (closedBall c ρ) ∧ (∀ z ∈ closedBall c ρ, (S_raw z).det = (P z + r z) * g z)
    ∧ (∀ z ∈ closedBall c ρ, matZeroNorm (S_raw z - diagBlockMat A v ω (v θ₀) z) ≤ 2 * W *
        (deltaSeq γ ε₀ 0) ^ (30 : ℕ)) := by
  dsimp only; refine ⟨AnalyticOnNhd.div (fun z hz ↦ AnalyticAt.sub
      (analyticOnNhd_schurComplement_det (fun i j ↦ analyticOnNhd_blockOpMat_entry _ hv ω (v θ₀) ε
        (liftHopping φ) hD_strip i j) (fun w hw ↦
        by rw [block11_blockOpMat_union]; exact (hY_inv w hw).1) z hz)
      (hf_anal z hz)) hg_anal hg_ne,
    fun z hz ↦ by rw [add_mul, div_mul_cancel₀ _ (hg_ne z hz), ← hfg z]; ring, fun z hz ↦ ?_⟩
  have hYi : matZeroNorm (block11 (blockOpMat (Y ∪ A) v ω (v θ₀) ε (liftHopping φ) z))⁻¹ ≤ 2 / m_d
      := by rw [block11_blockOpMat_union]; exact (hY_inv z hz).2
  exact (matZeroNorm_schur_sub_diagBlockMat_le hdisj hY_sub hA_sub hk v ω (v θ₀) ε hφ hW0.le hm hW
    (hε_W.trans hsmall) hYi).trans (by nlinarith)
private lemma base_dom_u {A : Finset (Fin d → ℝ)} {R κ₁ κ₂ γ ε₀ W ρ : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {θ₀ c : ℂ} (hθ0_strip : θ₀
    ∈ complexStrip R) (hD_strip : closedBall c ρ ⊆ complexStrip R) (hW0 : 0 < W) {S_raw : ℂ →
    Matrix A A ℂ} (hsub : ∀ w ∈ closedBall c ρ, matZeroNorm (S_raw w - diagBlockMat A v ω (v θ₀) w)
      ≤ 2 * W * (deltaSeq γ ε₀ 0) ^ (30 : ℕ))
    (hcard : (A.card : ℝ) ^ 2 * (2 * W * (deltaSeq γ ε₀ 0) ^ (30 : ℕ)) < deltaSeq γ ε₀ 0) (hd0_lt :
    deltaSeq γ ε₀ 0 < 2 * stripSupNorm R v) : ∃ dBound : (Fin d → ℝ) → ℝ, (∀ u, 0 ≤ dBound u) ∧ ∑ u
    ∈ diffFinset A A, dBound u < 2 * stripSupNorm R v + ∑ l ∈ Finset.range 1, deltaSeq γ ε₀ l ∧ 2 *
      stripSupNorm R v + ∑ l ∈ Finset.range 1, deltaSeq γ ε₀ l < 4 * stripSupNorm R v ∧ ∀ w ∈
      closedBall c ρ, ∀ u, (rectMatDiagSup (S_raw w) u : ℝ) ≤ dBound u := by
  rw [Finset.sum_range_one]
  exact dBound_from_diagBlockMat hv ω hθ0_strip hD_strip (by positivity) hsub hcard hd0_lt
private lemma base_common_setup (hd : 1 ≤ d) {τ γ ε₀ W : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hε₀ : 0 < ε₀) {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (hW0 : 0 < W) {ε : ℂ} (hε : ‖ε‖ ≤ ε₀)
    (hδ0_lt : deltaSeq γ ε₀ 0 < min γ (1 / 64)) (hdom1 : 4 * (2 * W * (deltaSeq γ ε₀ 0) ^ (30 : ℕ))
    < deltaSeq γ ε₀ 0) : let δ₀ := deltaSeq γ ε₀ 0; 0 < δ₀ ∧ δ₀ < γ ∧ γ ≤ 1 ∧ δ₀ < 1 ∧
    (1 : ℝ) ≤ (scaleN τ γ ε₀ 1 : ℝ) ∧ ‖ε‖ * W ≤ δ₀ ^ (30 : ℕ) * W ∧ ‖ε‖ * W ≤ 1 := by
  have hδ0_pos := deltaSeq_pos hγ hε₀ 0; have hδ0_γ := hδ0_lt.trans_le (min_le_left _ _)
  have hγ_le1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hδ0_lt1 := deltaSeq_lt_one hγ hγ_le1 hε₀ hδ0_γ 0
  have hN1_ge1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ 1 : ℝ) := by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0_γ 1
  obtain ⟨h1, h2⟩ := eps_mul_W_bounds hε₀ hW0 hε hδ0_lt1 (by linarith)
  exact ⟨hδ0_pos, hδ0_γ, hγ_le1, hδ0_lt1, hN1_ge1, h1, h2⟩
private lemma base_dio_ball_lb {τ γ K_rad B_mid C_lb R_ball : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {m : Fin d → ℤ} (hm_ne : m ≠ 0) (hm_r : ‖m‖ ≤ K_rad)
    (hdio1 : B_mid < γ / K_rad ^ τ - R_ball) (hdio2 : C_lb ≤ B_mid) {w_s : ℂ} (hw_s :
    torusComplexNorm w_s ≤ R_ball) : C_lb ≤ torusComplexNorm ((dotOmega m ω : ℂ) + w_s) := by
  have hm_pos : (0 : ℝ) < ‖m‖ := norm_pos_iff.mpr hm_ne
  have hdio_m : γ / K_rad ^ τ ≤ torusRealNorm (dotOmega m ω) := (div_le_div_of_nonneg_left hγ.le
    (Real.rpow_pos_of_pos hm_pos τ) (Real.rpow_le_rpow hm_pos.le hm_r hτ.le)).trans
      ((isDiophantine_def τ γ ω).mp hω |>.2 m hm_ne)
  have htri := torusComplexNorm_sub_le ((dotOmega m ω : ℂ) + w_s) w_s
  rw [add_sub_cancel_right, torusComplexNorm_ofReal] at htri; linarith
private lemma base_propF_shift {z₀ z₁ Δ : ℂ} {η δ₀ δ₁ : ℝ} (hΔ : torusComplexNorm Δ ≤ η)
    (h1 : torusComplexNorm z₁ < 10 * δ₁ ^ ((2 : ℝ) / 3)) (h2 : 10 * δ₁ ^ ((2 : ℝ) / 3) + η ≤ δ₀)
    (heq : z₀ = z₁ + Δ) : torusComplexNorm z₀ < δ₀ := by
  rw [heq]; linarith [torusComplexNorm_add_le z₁ Δ]
private lemma step1_base_caseC1_root (hd : 1 ≤ d) {τ γ ε₀ R κ₁ κ₂ W : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω)
    {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) (hW0 : 0 < W) (hW :
    sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W) {ε θ₀ : ℂ} (hθ₀ : θ₀ ∈ complexStrip (R / 2)) {H
    : ScaleHierarchy d} (hH0 : H.θ_seq 0 = θ₀) (hAct : |θ₀.im| < deltaSeq γ ε₀ 0) (hc1 :
    IsCaseC1At H ω τ γ ε₀ 0 0) {Bt₁ A₁ : Finset (Fin d → ℝ)} (hA0_eq : A₁ = {0}) (hBt1_sub : (Bt₁ :
    Set (Fin d → ℝ)) ⊆ shiftedLattice 0) (hA1_sub_Bt1 : A₁ ⊆ Bt₁) (hBt1_rad : ∀ y ∈ Bt₁, ‖y‖ ≤
    (scaleN τ γ ε₀ 1 : ℝ) ^ 3 + 50) (hδ0_pos : 0 < deltaSeq γ ε₀ 0) (hδ0_lt1 : deltaSeq γ ε₀ 0 < 1)
    (hN1_ge1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ 1 : ℝ)) (hε_W : ‖ε‖ * W ≤ (deltaSeq γ ε₀ 0) ^ (30 : ℕ) * W)
    (hB : BaseEpsPack τ γ ε₀ R κ₁ W v) :
    let δ₀ := deltaSeq γ ε₀ 0; let ρ₁ := δ₀ ^ ((18 : ℝ) / 19); let Y₁ := Bt₁ \ A₁
    let m_d1 := (κ₁ * bC1 γ τ / 2) * δ₀ ^ ((23 : ℝ) / 30)
    ∃ θ₁ : ℂ, ‖θ₁ - θ₀‖ ≤ δ₀ ^ (28 : ℝ) ∧ closedBall θ₀ ρ₁ ⊆ complexStrip R ∧
      (∀ z ∈ closedBall θ₀ ρ₁, IsUnit (blockOpMat Y₁ v ω (v θ₀) ε (liftHopping φ) z).det ∧
        matZeroNorm (blockOpMat Y₁ v ω (v θ₀) ε (liftHopping φ) z)⁻¹ ≤ 2 / m_d1) ∧
      (∀ z ∈ closedBall θ₀ ρ₁, matZeroNorm (schurComplement (blockOpMat (Y₁ ∪ A₁) v ω (v θ₀) ε
        (liftHopping φ) z) - diagBlockMat A₁ v ω (v θ₀) z) ≤ 2 * W * δ₀ ^ (30 : ℕ)) ∧
      (schurComplement (blockOpMat (Y₁ ∪ A₁) v ω (v θ₀) ε (liftHopping φ) θ₁)).det = 0 ∧
      (∀ w ∈ closedBall θ₀ ρ₁, (9 * κ₁ / 16) * torusComplexNorm (w - θ₁) * torusComplexNorm (w + θ₁)
        ≤ ‖(schurComplement (blockOpMat (Y₁ ∪ A₁) v ω (v θ₀) ε (liftHopping φ) w)).det‖) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, _, _, hv_anal, hv_bd⟩
  rcases hB with ⟨_, hρ1_strip, _, _, hdio_c1, _, _, hsum_18, _, hsmall_md1, _, hη1_le, _,
    hη1_rouche, hη1_shift, _, _, _, _, _, _, _, _, _, _, _⟩
  let δ₀ := deltaSeq γ ε₀ 0; let Y₁ := Bt₁ \ A₁; have hcap0 := hasResonantCapture_zero H ω γ ε₀
  have h0_L0 : (0 : Fin d → ℝ) ∈ shiftedLattice 0 := by
    simpa using halfVec_mem_shiftedLattice (0 : Fin d → ℤ)
  have h0_QMinus : (0 : Fin d → ℝ) ∈ QMinus H ω γ ε₀ θ₀.re 0 :=
    ⟨(H.P_set_zero_eq θ₀.re).symm ▸ h0_L0,
    by rw [show (((θ₀.re + realDotOmega 0 ω : ℝ) : ℂ) - H.θ_seq 0) = -(θ₀.im : ℂ) * I by
         rw [hH0, show realDotOmega 0 ω = 0 by simp [realDotOmega_def]]; apply Complex.ext <;> simp,
         torusComplexNorm_def]; simpa [Real.sqrt_sq_eq_abs] using hAct⟩
  let ρ₁ : ℝ := δ₀ ^ ((18 : ℝ) / 19); have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos hδ0_pos _
  have hD1_strip : closedBall θ₀ ρ₁ ⊆ complexStrip R := fun z hz ↦ by
    rw [mem_complexStrip]; have hzim := (Complex.abs_im_le_norm (z - θ₀)).trans
      (by simpa [mem_closedBall, dist_eq_norm] using hz)
    have hsub := abs_sub_abs_le_abs_sub z.im θ₀.im
    rw [← Complex.sub_im] at hsub
    dsimp only [δ₀, ρ₁] at hzim ⊢; linarith [mem_complexStrip.mp hθ₀, hρ1_strip]
  have hθ0_strip : θ₀ ∈ complexStrip R := complexStrip_mono (by linarith) hθ₀
  have hplus_lb (z : ℂ) (hz : z ∈ closedBall θ₀ ρ₁) (y : Fin d → ℝ) (hyL : y ∈ shiftedLattice 0)
      (hy_norm : ‖y‖ ≤ 100 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3) : (1 / 2) * δ₀ ^ ((2 : ℝ) / 3) ≤
      torusComplexNorm (z + (realDotOmega y ω : ℂ) + θ₀) := by
    have hbase : δ₀ ^ ((2 : ℝ) / 3) ≤
        torusComplexNorm (((θ₀.re + realDotOmega y ω : ℝ) : ℂ) + θ₀) := by
      by_contra hlt; push Not at hlt
      have hgt := dist_gt_QtildePlus_QMinus_of_isCaseC1At hd hγ hω hcap0 hδ0_pos hδ0_lt1
        ((isCaseC1At_iff_zero hd hγ hω hcap0 hδ0_pos hδ0_lt1 θ₀.re).mpr hc1) h0_QMinus
        ⟨(H.P_set_zero_eq θ₀.re).symm ▸ hyL, by rwa [hH0]⟩
      rw [zero_sub, norm_neg] at hgt; linarith
    have hzn : ‖z - θ₀‖ ≤ ρ₁ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have htri := torusComplexNorm_sub_le (z + (realDotOmega y ω : ℂ) + θ₀) ((z + (realDotOmega y ω
      : ℂ) + θ₀) - (((θ₀.re + realDotOmega y ω : ℝ) : ℂ) + θ₀))
    rw [sub_sub_cancel, show (z + (realDotOmega y ω : ℂ) + θ₀) - (((θ₀.re + realDotOmega y ω : ℝ) :
      ℂ) + θ₀) = (z - θ₀) + (θ₀.im : ℂ) * I by push_cast; apply Complex.ext <;> simp] at htri
    have hI : ‖(θ₀.im : ℂ) * I‖ = |θ₀.im| := by simp
    have hna := (torusComplexNorm_le_norm _).trans (norm_add_le (z - θ₀) ((θ₀.im : ℂ) * I))
    linarith
  let m_d1 : ℝ := (κ₁ * bC1 γ τ / 2) * δ₀ ^ ((23 : ℝ) / 30)
  have hc_c1_pos : 0 < bC1 γ τ := by dsimp only [bC1]; positivity
  have hmd1_pos : 0 < m_d1 := by positivity
  have hY1_inv_on_D1 (z : ℂ) (hz : z ∈ closedBall θ₀ ρ₁) : IsUnit (blockOpMat Y₁ v ω (v θ₀) ε
      (liftHopping φ) z).det ∧ matZeroNorm (blockOpMat Y₁ v ω (v θ₀) ε (liftHopping φ) z)⁻¹ ≤ 2 /
      m_d1 := by
    refine blockOpMat_inv_of_diag_lb (fun _ hx ↦ hBt1_sub (Finset.sdiff_subset hx)) h0_L0 hv ω hφ ε
      (v θ₀) z (hD1_strip hz) hmd1_pos hW (hε_W.trans hsmall_md1) fun y hy ↦ ?_
    obtain ⟨m, hm⟩ := mem_shiftedLattice_iff_halfVec.mp (hBt1_sub (Finset.sdiff_subset hy))
    have hmy : y = intToReal m := by ext i; simp [hm]
    have hm_ne0 : m ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hy).2 <| by
      rw [hA0_eq, Finset.mem_singleton, hmy, h]; ext i; simp [intToReal_apply]
    have hy_rad : ‖y‖ ≤ 51 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3 := by
      linarith [hBt1_rad y (Finset.mem_sdiff.mp hy).1, one_le_pow₀ hN1_ge1 (n := 3)]
    have hm_rad : ‖m‖ ≤ 51 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3 := by rwa [← norm_intToReal, ← hmy]
    have hzn : ‖z - θ₀‖ ≤ ρ₁ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hminus_lb : bC1 γ τ * δ₀ ^ ((1 : ℝ) / 10) ≤ torusComplexNorm (z + (realDotOmega y ω : ℂ) -
        θ₀) := by
      rw [show z + (realDotOmega y ω : ℂ) - θ₀ = (dotOmega m ω : ℂ) + (z - θ₀) by
        rw [hmy, intToReal_def, realDotOmega_intCast]; ring]
      exact base_dio_ball_lb hτ hγ hω hm_ne0 hm_rad hdio_c1.1 hdio_c1.2
        ((torusComplexNorm_le_norm _).trans hzn)
    have hpl := hplus_lb z hz y (hBt1_sub (Finset.sdiff_subset hy))
      (hy_rad.trans (by linarith [one_le_pow₀ hN1_ge1 (n := 3)]))
    have hz_y : z + (realDotOmega y ω : ℂ) ∈ complexStrip R := by
      simpa [mem_complexStrip] using mem_complexStrip.mp (hD1_strip hz)
    have hprod := mul_le_mul hminus_lb hpl (by positivity) (torusComplexNorm_nonneg _)
    rw [show m_d1 = κ₁ * ((bC1 γ τ * δ₀ ^ ((1 : ℝ) / 10)) * ((1 / 2) * δ₀ ^ ((2 : ℝ) / 3))) by
      dsimp only [m_d1]; rw [show (23 : ℝ) / 30 = 1 / 10 + 2 / 3 by norm_num, Real.rpow_add hδ0_pos]
      ring]
    exact (mul_le_mul_of_nonneg_left hprod hκ₁.le).trans
      (by rw [← mul_assoc]; exact (hv_bd _ hz_y _ hθ0_strip).1)
  let f₁ : ℂ → ℂ := fun z ↦ v z - v θ₀; have hf1_anal : AnalyticOnNhd ℂ f₁ (closedBall θ₀ ρ₁) :=
    fun z hz ↦ AnalyticAt.sub (hv_anal z (hD1_strip hz)) analyticAt_const
  have hf1_lb_sharp (z : ℂ) (hz : z ∈ closedBall θ₀ ρ₁) : κ₁ * torusComplexNorm (z + θ₀) * ‖z - θ₀‖
      ≤ ‖f₁ z‖ := by
    have h := (hv_bd z (hD1_strip hz) θ₀ hθ0_strip).1
    have hzn : ‖z - θ₀‖ ≤ ρ₁ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hre := (Complex.abs_re_le_norm _).trans (hzn.trans
      (by linarith [hsum_18, Real.rpow_pos_of_pos hδ0_pos ((2 : ℝ) / 3)] : ρ₁ ≤ 1 / 2))
    rw [torusComplexNorm_eq_norm_of_abs_re_le_half hre] at h; dsimp only [f₁]; linarith
  have hf1_lb_unif (z : ℂ) (hz : z ∈ closedBall θ₀ ρ₁) : ((κ₁ / 2) * δ₀ ^ ((2 : ℝ) / 3)) * ‖z - θ₀‖
      ≤ ‖f₁ z‖ := by
    have hp := hplus_lb z hz 0 h0_L0 (by rw [norm_zero]; positivity)
    rw [show realDotOmega 0 ω = 0 by simp [realDotOmega_def], Complex.ofReal_zero, add_zero] at hp
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hp hκ₁.le).trans_eq' (by ring))
      (norm_nonneg _)).trans (hf1_lb_sharp z hz)
  obtain ⟨g, hg_anal, hfg, hg_unif⟩ := analyticOnNhd_eq_sub_mul_of_norm_ge hρ₁_pos hf1_anal
    (sub_self _) hf1_lb_unif
  have hg_sharp := norm_factor_ge_of_sub_mul_ge hρ₁_pos hg_anal hfg hf1_lb_sharp
  obtain ⟨hr1_anal, hS_det_eq, hS_sub_diag⟩ := base_schur_props Finset.sdiff_disjoint (fun _ hx ↦
    hBt1_sub (Finset.sdiff_subset hx)) (fun _ hx ↦ hBt1_sub (hA1_sub_Bt1 hx)) h0_L0 hv ω hφ hW0
    hmd1_pos hW hε_W hsmall_md1 hD1_strip hY1_inv_on_D1 hf1_anal hg_anal hfg (fun z hz ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hg_unif z hz)))
  let S_raw : ℂ → Matrix A₁ A₁ ℂ := fun z ↦ schurComplement (blockOpMat (Y₁ ∪ A₁) v ω (v θ₀) ε
    (liftHopping φ) z)
  let r₁ : ℂ → ℂ := fun z ↦ ((S_raw z).det - f₁ z) / g z; let η₁ : ℝ := δ₀ ^ (28 : ℝ)
  have hr1_bd (z : ℂ) (hz : z ∈ closedBall θ₀ ρ₁) : ‖r₁ z‖ ≤ η₁ := by
    let p₀ : A₁ := ⟨0, hA0_eq ▸ Finset.mem_singleton_self 0⟩
    have hnum : ‖(S_raw z).det - f₁ z‖ ≤ 2 * W * δ₀ ^ (30 : ℕ) := by
      rw [det_singleton_eq hA0_eq (S_raw z), show f₁ z = diagBlockMat A₁ v ω (v θ₀) z p₀ p₀ by
          dsimp only [f₁]; rw [diagBlockMat_apply_self]; simp [p₀], ← Matrix.sub_apply]
      exact (norm_entry_le_rectMatZeroNorm _ p₀ p₀).trans (hS_sub_diag z hz)
    have hdiv_eq : (2 * W * δ₀ ^ (30 : ℕ)) / ((κ₁ / 2) * δ₀ ^ ((2 : ℝ) / 3)) = (4 * W / κ₁) *
        δ₀ ^ ((88 : ℝ) / 3) := by
      dsimp only [δ₀]; rw [← Real.rpow_natCast, mul_div_mul_comm, mul_rpow_div_rpow_eq hδ0_pos,
        show (2 * W) / (κ₁ / 2) = 4 * W / κ₁ by ring, show ((30 : ℕ) : ℝ) - (2 : ℝ) / 3 = 88 / 3 by
        norm_num]
    rw [show ‖r₁ z‖ = ‖(S_raw z).det - f₁ z‖ / ‖g z‖ from norm_div _ _]
    exact (div_le_div₀ (by positivity) hnum (by positivity) (hg_unif z hz)).trans
      (hdiv_eq.trans_le hη1_le)
  obtain ⟨θ₁, hθ₁_ball, hθ₁_zero, _, hθ₁_close, hrouche_cmp⟩ := rouche_linear_perturbation hρ₁_pos
    (by linarith [hη1_rouche] : 4 * η₁ < ρ₁) hr1_anal hr1_bd
  have hS_zero_θ₁ : (S_raw θ₁).det = 0 := by
    rw [hS_det_eq θ₁ (ball_subset_closedBall hθ₁_ball), hθ₁_zero, zero_mul]
  refine ⟨θ₁, hθ₁_close, hD1_strip, hY1_inv_on_D1, hS_sub_diag, hS_zero_θ₁, fun w hw ↦ ?_⟩
  have herr : 2 * η₁ / (ρ₁ - η₁) ≤ 1 / 4 :=
    (div_le_iff₀ (by linarith [hη1_rouche])).mpr (by linarith [hη1_rouche])
  have h1' : (3 / 4 : ℝ) * torusComplexNorm (w - θ₁) ≤ ‖(w - θ₀) + r₁ w‖ :=
    (mul_le_mul_of_nonneg_left (torusComplexNorm_le_norm _) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hrouche_cmp w hw).1)
  have hpl0 := hplus_lb w hw 0 h0_L0 (by rw [norm_zero]; positivity)
  rw [show realDotOmega 0 ω = 0 by simp [realDotOmega_def], Complex.ofReal_zero, add_zero] at hpl0
  have htri : torusComplexNorm (w + θ₁) ≤ torusComplexNorm (w + θ₀) + η₁ := by
    rw [show w + θ₁ = (w + θ₀) + (θ₁ - θ₀) by ring]; exact (torusComplexNorm_add_le _ _).trans
      (add_le_add le_rfl ((torusComplexNorm_le_norm _).trans hθ₁_close))
  have htw : (3 / 4 : ℝ) * torusComplexNorm (w + θ₁) ≤ torusComplexNorm (w + θ₀) := by
    dsimp only [δ₀, η₁] at hpl0 htri; linarith [hη1_shift]
  have h2 : (3 * κ₁ / 4) * torusComplexNorm (w + θ₁) ≤ ‖g w‖ :=
    ((mul_le_mul_of_nonneg_left htw hκ₁.le).trans_eq' (by ring)).trans (hg_sharp w hw)
  rw [hS_det_eq w hw, norm_mul]
  exact (mul_le_mul h1' h2 (mul_nonneg (by positivity) (torusComplexNorm_nonneg _))
    (norm_nonneg _)).trans_eq' (by ring)
private lemma step1_base_caseC1 (hd : 1 ≤ d) {τ γ ε₀ R κ₁ κ₂ W : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hε₀ : 0 < ε₀) {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) {ω : Fin d → ℝ}
    (hω : IsDiophantine τ γ ω) {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤)
    (hW0 : 0 < W) (hW : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W) {ε θ₀ : ℂ} (hε : ‖ε‖ ≤ ε₀)
    (hθ₀ : θ₀ ∈ complexStrip (R / 2)) {H : ScaleHierarchy d} (hH0 : H.θ_seq 0 = θ₀)
    (hAct : |θ₀.im| < deltaSeq γ ε₀ 0) (hc1 : IsCaseC1At H ω τ γ ε₀ 0 0) {l₀ : Fin d → ℤ}
    {B₁ Bt₁ A₁ : Finset (Fin d → ℝ)} {P₁ : ℝ → Set (Fin d → ℝ)} (hA_c1 : A₁ = H.A_tpl 0) (hABC :
    ∀ θ₁ : ℂ, let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁; ScalePropA H' ω τ γ ε₀ 1 ∧
      ScalePropB H' ω γ ε₀ 1 ∧ ScalePropC H' ω γ ε₀ 1) (hB : BaseEpsPack τ γ ε₀ R κ₁ W v) :
    ∃ θ₁ : ℂ, let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁;
      ScalePropD H' R v ω φ ε (v θ₀) γ ε₀ 1 ∧ ScalePropF H' ω γ ε₀ 1 := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, _, hper, _, _⟩
  have hB' := hB; rcases hB with ⟨hδ0_lt, hρ1_strip, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hdom_eta, hcov_c1, _, _, hmdet_c1, _, hgreen_c1, _, hpropF_c1, _⟩
  have heven : ∀ z ∈ complexStrip R, v (-z) = v z := fun _ hz ↦ hv.even hz
  let δ₀ := deltaSeq γ ε₀ 0; let δ₁ := deltaSeq γ ε₀ 1
  obtain ⟨hδ0_pos, _, _, hδ0_lt1, hN1_ge1, hε_W, hW_le1⟩ := base_common_setup hd hτ hγ hε₀ hω hW0
    hε hδ0_lt hdom_eta.1
  have hA0_eq : A₁ = {0} := hA_c1.trans H.A_tpl_zero_eq
  obtain ⟨hl0, hBt1_sub, hBt1_symm, hA1_sub_Bt1, hBt1_rad⟩ := base_h0_caseC1 hc1 hABC
  let Y₁ := Bt₁ \ A₁; have hA1_symm : ∀ x, x ∈ A₁ ↔ -x ∈ A₁ := fun x ↦ by
    rw [hA0_eq, Finset.mem_singleton, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_zero]
  have hY1_symm : ∀ x, x ∈ Y₁ ↔ -x ∈ Y₁ := fun x ↦ by
    dsimp only [Y₁]; rw [Finset.mem_sdiff, Finset.mem_sdiff, hBt1_symm, hA1_symm]
  let ρ₁ : ℝ := δ₀ ^ ((18 : ℝ) / 19); let η₁ : ℝ := δ₀ ^ (28 : ℝ)
  let m_d1 : ℝ := (κ₁ * bC1 γ τ / 2) * δ₀ ^ ((23 : ℝ) / 30)
  have hc_c1_pos : 0 < bC1 γ τ := by dsimp only [bC1]; positivity
  have hθ0_strip : θ₀ ∈ complexStrip R := complexStrip_mono (by linarith) hθ₀
  obtain ⟨θ₁, hθ₁_close, hD1_strip, hY1_inv_on_D1, hS_sub_diag, hS_zero_θ₁, hS_det_D1⟩ :=
    step1_base_caseC1_root hd hτ hγ hv hω hφ hW0 hW hθ₀ hH0 hAct hc1 hA0_eq hBt1_sub hA1_sub_Bt1
      hBt1_rad hδ0_pos hδ0_lt1 hN1_ge1 hε_W hB'
  have hθ1_im : |θ₁.im| < 2 * δ₀ := by
    have him := (Complex.abs_im_le_norm (θ₁ - θ₀)).trans hθ₁_close
    have hη_lt : η₁ < δ₀ := (Real.rpow_lt_rpow_of_exponent_gt hδ0_pos hδ0_lt1
      (by norm_num : (1 : ℝ) < 28)).trans_eq (Real.rpow_one δ₀)
    have hsub := abs_sub_abs_le_abs_sub θ₁.im θ₀.im
    rw [← Complex.sub_im] at hsub
    dsimp only [δ₀, η₁] at him hAct hη_lt ⊢; linarith
  have hθ1_im_le : |θ₁.im| ≤ 1 / 2 := by
    dsimp only [δ₀] at hθ1_im; linarith [hδ0_lt.trans_le (min_le_right _ _)]
  have hθ1_strip : θ₁ ∈ complexStrip (R / 2) := by
    rw [mem_complexStrip]; dsimp only [δ₀] at hθ1_im
    linarith [hρ1_strip, (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hδ0_pos hδ0_lt1.le (by norm_num : (18 : ℝ) / 19 ≤ 1))]
  refine ⟨θ₁, step1_apply_update_at hABC fun H'' hθ'_1 hBt'_1 hA'_1 hl'_0 hag' hABC' ↦ ?_⟩
  have hP'_1 (θ : ℝ) : H''.P_set θ 1 = QSet H ω γ ε₀ θ 0 := by
    have hb := blocks_and_q_eq_of_agreesUpTo le_rfl hag' ω γ ε₀ 0
    have hc1' : IsCaseC1At H'' ω τ γ ε₀ 0 0 := by
      rw [isCaseC1At_def, ← hb.2.2.2.2.2.1, ← hb.2.2.2.2.2.2.2.2.2]; exact hc1
    exact ((hABC'.1.caseC1 hc1').2.1 θ).trans
      (blocks_and_q_eq_of_agreesUpTo le_rfl hag' ω γ ε₀ θ).2.2.2.2.2.2.2.1.symm
  have hcov_θ0 {z : ℂ} (hz : min (torusComplexNorm (z + θ₁)) (torusComplexNorm (z - θ₁)) < δ₁ ^ ((1
      : ℝ) / 2)) : min (torusComplexNorm (z + θ₀)) (torusComplexNorm (z - θ₀)) < ρ₁ := by
    rcases min_lt_iff.mp hz with hpl | hmn
    · refine min_lt_of_left_lt ?_; rw [show z + θ₀ = (z + θ₁) - (θ₁ - θ₀) by ring]
      have h1 := (torusComplexNorm_sub_le (z + θ₁) (θ₁ - θ₀)).trans (add_le_add le_rfl
        ((torusComplexNorm_le_norm _).trans hθ₁_close))
      dsimp only [δ₀, δ₁, ρ₁, η₁] at hpl h1 ⊢; linarith [hcov_c1]
    · refine min_lt_of_right_lt ?_; rw [show z - θ₀ = (z - θ₁) + (θ₁ - θ₀) by ring]
      have h1 := (torusComplexNorm_add_le (z - θ₁) (θ₁ - θ₀)).trans (add_le_add le_rfl
        ((torusComplexNorm_le_norm _).trans hθ₁_close))
      dsimp only [δ₀, δ₁, ρ₁, η₁] at hmn h1 ⊢; linarith [hcov_c1]
  have hcard1 : A₁.card ≤ 1 := by rw [hA0_eq, Finset.card_singleton]
  have hdom_c1 : (A₁.card : ℝ) ^ 2 * (2 * W * (deltaSeq γ ε₀ 0) ^ (30 : ℕ)) < deltaSeq γ ε₀ 0 := by
    rw [hA0_eq, Finset.card_singleton, Nat.cast_one, one_pow, one_mul]
    linarith [hdom_eta.1, (by positivity : 0 < 2 * W * (deltaSeq γ ε₀ 0) ^ (30 : ℕ))]
  have hgr_c1 : 4 * (1 + 2 / m_d1) ^ 2 * (1 + ((1 : ℕ) : ℝ) ^ 2 * (4 * stripSupNorm R v + 1) ^
      (1 : ℕ) / (9 * κ₁ / 16)) ≤ (deltaSeq γ ε₀ (0 + 1)) ^ (-(1 : ℝ) / 15) := by
    dsimp only [m_d1, δ₀]; simpa using hgreen_c1
  refine ⟨scalePropD_of_ball_ext_succ hv hφ hW0.le hW_le1 hW (by positivity) (by positivity)
    (hθ'_1 ▸ hθ1_strip) (hθ'_1 ▸ hθ1_im_le) hBt'_1 hA'_1
    hABC'.1.P_sub hABC'.1.Btilde_sub (hABC'.2.2.A_sub_B.trans hABC'.1.B_sub_Btilde) hcard1
    hY1_inv_on_D1 (base_dom_u hv ω hθ0_strip hD1_strip hW0 hS_sub_diag hdom_c1 hdom_eta.2)
    (fun w hw ↦ hθ'_1 ▸ hS_det_D1 w hw) (hθ'_1 ▸ hS_zero_θ₁)
    (fun z hz ↦ hθ'_1 ▸ extend_from_ball_even_periodic hY1_symm
    hA1_symm hper heven ω (v θ₀) ε (liftHopping φ) hD1_strip (hcov_θ0 (hθ'_1 ▸ hz))) (fun θ k hk ↦
    ?_) hmdet_c1 hgr_c1, ?_⟩
  · have h1 : δ₀ < ρ₁ := (Real.rpow_one _).symm.trans_lt
      (Real.rpow_lt_rpow_of_exponent_gt hδ0_pos hδ0_lt1 (by norm_num : (18 : ℝ) / 19 < 1))
    rcases (hP'_1 θ ▸ hk : k ∈ QSet H ω γ ε₀ θ 0) with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;>
      refine hθ'_1 ▸ extend_from_ball_even_periodic hY1_symm hA1_symm hper heven ω (v θ₀) ε
        (liftHopping φ) hD1_strip ?_ <;>
      [exact min_lt_of_left_lt ((hH0 ▸ hlt).trans h1);
       exact min_lt_of_right_lt ((hH0 ▸ hlt).trans h1)]
  · rw [scalePropF_def]; intro θ k hk hmin
    have hkP0 : k ∈ H.P_set θ 0 := by rw [cumShift_one, hl'_0, hl0] at hk; rwa [H.P_set_zero_eq]
    rw [hP'_1 θ]; rw [hθ'_1] at hmin
    have hcl := (torusComplexNorm_le_norm _).trans hθ₁_close
    rcases min_lt_iff.mp hmin with hpl | hmn
    · exact Or.inl ⟨hkP0, base_propF_shift (Δ := -(θ₁ - θ₀))
        (by rwa [torusComplexNorm_neg]) hpl hpropF_c1 (by rw [hH0]; ring)⟩
    · exact Or.inr ⟨hkP0, base_propF_shift hcl hmn hpropF_c1 (by rw [hH0]; ring)⟩
private lemma c2_base_f_diag {τ γ ε₀ R κ₁ κ₂ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω)
    {θ₀ c₀_c z₁ : ℂ} {n_c m_z : ℤ} {ρ₂ : ℝ} {l₀ : Fin d → ℤ} {A₁ : Finset (Fin d → ℝ)} (hA1_eq : A₁
    = {-halfVec l₀, halfVec l₀}) (hδ0_pos : 0 < deltaSeq γ ε₀ 0) (hδ0_lt1 : deltaSeq γ ε₀ 0 < 1)
    (hl0_rad : ‖l₀‖ ≤ 100 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3) (hn_c : 2 * c₀_c = (n_c : ℂ)) (hθ0_strip :
    θ₀ ∈ complexStrip R) (hD2_strip : closedBall c₀_c ρ₂ ⊆ complexStrip R) (hz1_id : (realDotOmega
    (halfVec l₀) ω : ℂ) + θ₀ = c₀_c + z₁ + (m_z : ℂ)) (hz1_half : ‖z₁‖ ≤ ρ₂ / 2) (hρ2_half : (3 /
    2) * ρ₂ ≤ 1 / 2) (hdio_l0 : (1 / 2) * (γ / (100 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3) ^ τ) < γ / (100 *
      (scaleN τ γ ε₀ 1 : ℝ) ^ 3) ^ τ - (3 / 2) * ρ₂ ∧ bFar γ τ * (deltaSeq γ ε₀ 0) ^ ((1 : ℝ) / 10)
      ≤ (1 / 2) * (γ / (100 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3) ^ τ)) :
    let m₀ := bKap κ₁ γ τ * (deltaSeq γ ε₀ 0) ^ ((1 : ℝ) / 5)
    let f_diag : ℂ → ℂ := fun z ↦ (diagBlockMat A₁ v ω (v θ₀) z).det
    AnalyticOnNhd ℂ f_diag (closedBall c₀_c ρ₂) ∧ f_diag (c₀_c + z₁) = 0 ∧ f_diag (c₀_c - z₁) = 0 ∧
    (∀ z ∈ closedBall c₀_c ρ₂, f_diag (2 * c₀_c - z) = f_diag z) ∧ (∀ z ∈ closedBall c₀_c ρ₂, m₀ *
    ‖(z - c₀_c - z₁) * (z - c₀_c + z₁)‖ ≤ ‖f_diag z‖) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨_, hκ₁, _, hper, _, hv_bd⟩
  have heven : ∀ z ∈ complexStrip R, v (-z) = v z := fun _ hz ↦ hv.even hz
  let δ₀ := deltaSeq γ ε₀ 0; let m₀ := bKap κ₁ γ τ * δ₀ ^ ((1 : ℝ) / 5)
  let f_diag : ℂ → ℂ := fun z ↦ (diagBlockMat A₁ v ω (v θ₀) z).det
  let p_minus : A₁ := ⟨-halfVec l₀, by rw [hA1_eq]; simp⟩
  let p_plus : A₁ := ⟨halfVec l₀, by rw [hA1_eq]; simp⟩
  let g_minus : ℂ → ℂ := fun z ↦ v (z + (realDotOmega (-halfVec l₀) ω : ℂ)) - v θ₀
  let g_plus : ℂ → ℂ := fun z ↦ v (z + (realDotOmega (halfVec l₀) ω : ℂ)) - v θ₀
  have hg_minus_anal : AnalyticOnNhd ℂ g_minus (closedBall c₀_c ρ₂) := by
    simpa only [blockOpMat_apply_self, zero_mul, add_zero, ← realDotOmega_def] using
      analyticOnNhd_blockOpMat_entry A₁ hv ω (v θ₀) 0 0 hD2_strip p_minus p_minus
  have hg_plus_anal : AnalyticOnNhd ℂ g_plus (closedBall c₀_c ρ₂) := by
    simpa only [blockOpMat_apply_self, zero_mul, add_zero, ← realDotOmega_def] using
      analyticOnNhd_blockOpMat_entry A₁ hv ω (v θ₀) 0 0 hD2_strip p_plus p_plus
  have hg_minus_root : g_minus (c₀_c + z₁) = 0 := by
    dsimp only [g_minus]; rw [show (c₀_c + z₁) + (realDotOmega (-halfVec l₀) ω : ℂ) = θ₀ +
      ((-m_z : ℤ) : ℂ) by rw [realDotOmega_neg_local, Complex.ofReal_neg, Int.cast_neg];
                          linear_combination -hz1_id, v_add_int hper, sub_self]
  have hg_plus_root : g_plus (c₀_c - z₁) = 0 := by
    dsimp only [g_plus]; rw [show (c₀_c - z₁) + (realDotOmega (halfVec l₀) ω : ℂ) = -θ₀ +
      ((n_c + m_z : ℤ) : ℂ) by rw [Int.cast_add, ← hn_c]; linear_combination hz1_id,
      v_add_int hper, heven θ₀ hθ0_strip, sub_self]
  have hz_s {z : ℂ} (hz : z ∈ closedBall c₀_c ρ₂) (u : Fin d → ℝ) : z + (realDotOmega u ω : ℂ) ∈
      complexStrip R := by simpa [mem_complexStrip] using mem_complexStrip.mp (hD2_strip hz)
  have hg_swap (z : ℂ) (hz : z ∈ closedBall c₀_c ρ₂) : g_minus (2 * c₀_c - z) = g_plus z ∧ g_plus
      (2 * c₀_c - z) = g_minus z := by
    refine ⟨?_, ?_⟩ <;> dsimp only [g_minus, g_plus] <;>
      [rw [show (2 * c₀_c - z) + (realDotOmega (-halfVec l₀) ω : ℂ) = -(z + (realDotOmega (halfVec
          l₀) ω : ℂ)) + (n_c : ℂ) by rw [realDotOmega_neg_local, Complex.ofReal_neg, ← hn_c]; ring,
        v_add_int hper, heven _ (hz_s hz _)];
       rw [show (2 * c₀_c - z) + (realDotOmega (halfVec l₀) ω : ℂ) = -(z + (realDotOmega (-halfVec
          l₀) ω : ℂ)) + (n_c : ℂ) by rw [realDotOmega_neg_local, Complex.ofReal_neg, ← hn_c]; ring,
        v_add_int hper, heven _ (hz_s hz _)]]
  have ht_minus_eq (z : ℂ) (hz : z ∈ closedBall c₀_c ρ₂) : torusComplexNorm (z + (realDotOmega
      (-halfVec l₀) ω : ℂ) - θ₀) = ‖z - c₀_c - z₁‖ := by
    have hzn : ‖z - c₀_c‖ ≤ ρ₂ := by simpa [mem_closedBall, dist_eq_norm] using hz
    rw [show z + (realDotOmega (-halfVec l₀) ω : ℂ) - θ₀ = (z - c₀_c - z₁) - (m_z : ℂ) by
      rw [realDotOmega_neg_local, Complex.ofReal_neg]; linear_combination -hz1_id,
      torusComplexNorm_sub_int]
    exact torusComplexNorm_eq_norm_of_abs_re_le_half ((Complex.abs_re_le_norm _).trans
      ((norm_sub_le _ _).trans (by linarith)))
  have ht_plus_eq (z : ℂ) (hz : z ∈ closedBall c₀_c ρ₂) : torusComplexNorm (z + (realDotOmega
      (halfVec l₀) ω : ℂ) + θ₀) = ‖z - c₀_c + z₁‖ := by
    have hzn : ‖z - c₀_c‖ ≤ ρ₂ := by simpa [mem_closedBall, dist_eq_norm] using hz
    rw [show z + (realDotOmega (halfVec l₀) ω : ℂ) + θ₀ = (z - c₀_c + z₁) + ((n_c + m_z : ℤ) : ℂ) by
      rw [Int.cast_add, ← hn_c]; linear_combination hz1_id, torusComplexNorm_add_int]
    exact torusComplexNorm_eq_norm_of_abs_re_le_half ((Complex.abs_re_le_norm _).trans
      ((norm_add_le _ _).trans (by linarith)))
  by_cases hl0_zero : l₀ = 0
  · have hhalf0 : halfVec l₀ = 0 := by ext i; simp [hl0_zero]
    have hA_s : A₁ = {0} := by rw [hA1_eq, hhalf0, neg_zero, Finset.pair_eq_singleton]
    have hf_eq (z : ℂ) : f_diag z = g_plus z := by
      dsimp only [f_diag, g_plus]; rw [det_singleton_eq hA_s, diagBlockMat_apply_self]
      simp [hhalf0, show realDotOmega 0 ω = 0 by simp [realDotOmega_def]]
    have hgm_eq_gp : g_minus = g_plus := by funext z; simp [g_minus, g_plus, hhalf0]
    refine ⟨fun z hz ↦ by change AnalyticAt ℂ f_diag z; rw [funext hf_eq]; exact hg_plus_anal z hz,
      by change f_diag _ = 0; rw [hf_eq, ← hgm_eq_gp]; exact hg_minus_root,
      by change f_diag _ = 0; rw [hf_eq]; exact hg_plus_root, fun z hz ↦ by
        change f_diag _ = f_diag _; rw [hf_eq, hf_eq]; conv_lhs => rw [← hgm_eq_gp]
        exact (hg_swap z hz).1, fun z hz ↦ ?_⟩
    change m₀ * _ ≤ ‖f_diag z‖; rw [hf_eq]
    have hv_lb := (hv_bd (z + (realDotOmega 0 ω : ℂ)) (hz_s hz 0) θ₀ hθ0_strip).1
    have htm := ht_minus_eq z hz; rw [hhalf0, neg_zero] at htm; have htp := ht_plus_eq z hz
    rw [hhalf0] at htp; rw [htm, htp, mul_assoc, ← norm_mul] at hv_lb
    have hrd0 : realDotOmega 0 ω = 0 := by simp [realDotOmega_def]
    refine (mul_le_mul_of_nonneg_right ((mul_le_mul (min_le_left _ _) (Real.rpow_le_one hδ0_pos.le
      hδ0_lt1.le (by positivity)) (by positivity) hκ₁.le).trans_eq (mul_one _))
      (norm_nonneg _)).trans
      (by simpa only [g_plus, hhalf0, hrd0, Complex.ofReal_zero, add_zero] using hv_lb)
  · have hp_ne : p_minus ≠ p_plus := fun h ↦ hl0_zero <| by
      ext i; have hi := congrFun (congrArg Subtype.val h) i
      change -halfVec l₀ i = halfVec l₀ i at hi; simp only [halfVec_apply] at hi
      exact_mod_cast (by linarith : (l₀ i : ℝ) = 0)
    have huniv : (Finset.univ : Finset A₁) = {p_minus, p_plus} := by
      ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (by simpa [hA1_eq] using q.2 : q.1 = -halfVec l₀ ∨ q.1 = halfVec l₀) with h1 | h2 <;>
        [exact Or.inl (Subtype.ext h1); exact Or.inr (Subtype.ext h2)]
    have hf_eq (z : ℂ) : f_diag z = g_minus z * g_plus z := by
      dsimp only [f_diag, g_minus, g_plus]; rw [diagBlockMat_def]; dsimp only
      have hdiag : (let _ : DecidableEq (Fin d → ℝ) := Classical.decEq _;
          Matrix.diagonal fun m : A₁ ↦ v (z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) - v θ₀) =
          Matrix.diagonal fun m : A₁ ↦ v (z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) - v θ₀ := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hdiag, Matrix.det_diagonal, huniv, Finset.prod_pair hp_ne, ← realDotOmega_def,
        ← realDotOmega_def]
    refine ⟨fun z hz ↦ by change AnalyticAt ℂ f_diag z; rw [funext hf_eq]
                          exact AnalyticAt.mul (hg_minus_anal z hz) (hg_plus_anal z hz),
      by change f_diag _ = 0; rw [hf_eq, hg_minus_root, zero_mul],
      by change f_diag _ = 0; rw [hf_eq, hg_plus_root, mul_zero], fun z hz ↦ by
        change f_diag _ = f_diag _; rw [hf_eq, hf_eq, (hg_swap z hz).1, (hg_swap z hz).2, mul_comm],
      fun z hz ↦ ?_⟩
    change m₀ * _ ≤ ‖f_diag z‖
    have hz_rad : ‖z - c₀_c‖ ≤ ρ₂ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hdot_2half : (dotOmega l₀ ω : ℂ) = 2 * (realDotOmega (halfVec l₀) ω : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]; congr 1
      simp only [dotOmega_def, realDotOmega_def, halfVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hc_far_pos : 0 < bFar γ τ := by dsimp only [bFar]; positivity
    have hfar_minus : bFar γ τ * δ₀ ^ ((1 : ℝ) / 10) ≤ torusComplexNorm (z + (realDotOmega
        (-halfVec l₀) ω : ℂ) + θ₀) := by
      rw [show z + (realDotOmega (-halfVec l₀) ω : ℂ) + θ₀ = ((dotOmega (-l₀) ω : ℂ) + (z - c₀_c +
          z₁)) + ((n_c + m_z : ℤ) : ℂ) by
        rw [dotOmega_neg, realDotOmega_neg_local, Complex.ofReal_neg, Complex.ofReal_neg,
          hdot_2half, Int.cast_add, ← hn_c]; linear_combination hz1_id, torusComplexNorm_add_int]
      exact base_dio_ball_lb hτ hγ hω (neg_ne_zero.mpr hl0_zero) (by rwa [norm_neg]) hdio_l0.1
        hdio_l0.2 ((torusComplexNorm_le_norm _).trans ((norm_add_le _ _).trans (by linarith)))
    have hfar_plus : bFar γ τ * δ₀ ^ ((1 : ℝ) / 10) ≤ torusComplexNorm (z + (realDotOmega (halfVec
        l₀) ω : ℂ) - θ₀) := by
      rw [show z + (realDotOmega (halfVec l₀) ω : ℂ) - θ₀ = ((dotOmega l₀ ω : ℂ) + (z - c₀_c - z₁))
          - (m_z : ℂ) by rw [hdot_2half]; linear_combination -hz1_id, torusComplexNorm_sub_int]
      exact base_dio_ball_lb hτ hγ hω hl0_zero hl0_rad hdio_l0.1 hdio_l0.2
        ((torusComplexNorm_le_norm _).trans ((norm_sub_le _ _).trans (by linarith)))
    have hlb_m : κ₁ * ‖z - c₀_c - z₁‖ * (bFar γ τ * δ₀ ^ ((1 : ℝ) / 10)) ≤ ‖g_minus z‖ := by
      have hv1 := (hv_bd _ (hz_s hz (-halfVec l₀)) θ₀ hθ0_strip).1; rw [ht_minus_eq z hz] at hv1
      exact (mul_le_mul_of_nonneg_left hfar_minus (by positivity)).trans hv1
    have hlb_p : κ₁ * (bFar γ τ * δ₀ ^ ((1 : ℝ) / 10)) * ‖z - c₀_c + z₁‖ ≤ ‖g_plus z‖ := by
      have hv2 := (hv_bd _ (hz_s hz (halfVec l₀)) θ₀ hθ0_strip).1; rw [ht_plus_eq z hz] at hv2
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfar_plus hκ₁.le)
        (norm_nonneg _)).trans hv2
    rw [hf_eq, norm_mul (g_minus z) (g_plus z)]; dsimp only [m₀, bKap]
    have hprod := mul_le_mul hlb_m hlb_p (by positivity) (norm_nonneg _)
    rw [show (κ₁ * ‖z - c₀_c - z₁‖ * (bFar γ τ * δ₀ ^ ((1 : ℝ) / 10))) * (κ₁ * (bFar γ τ * δ₀ ^ ((1
        : ℝ) / 10)) * ‖z - c₀_c + z₁‖) = (κ₁ ^ 2 * bFar γ τ ^ 2 * δ₀ ^ ((1 : ℝ) / 5)) * ‖(z - c₀_c
        - z₁) * (z - c₀_c + z₁)‖ by
      rw [norm_mul, show (1 : ℝ) / 5 = 1 / 10 + 1 / 10 by norm_num, Real.rpow_add hδ0_pos]; ring]
      at hprod
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right κ₁ (κ₁ ^ 2 * bFar γ τ ^ 2)) (by positivity)) (norm_nonneg _)).trans hprod
private lemma step1_base_caseC2_root {τ γ ε₀ R κ₁ κ₂ W : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {φ : (Fin d
    → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) (hW0 : 0 < W) (hW : sobolevNorm 0
    (hoppingOp φ) ≤ ENNReal.ofReal W) {ε θ₀ c₀_c z₁ : ℂ} {n_c m_z : ℤ} {l₀ : Fin d → ℤ} {Bt₁ A₁ :
    Finset (Fin d → ℝ)} (hθ0_strip : θ₀ ∈ complexStrip R) (hA1_eq : A₁ = {-halfVec l₀, halfVec l₀})
    (hA1_card : A₁.card ≤ 2) (hA1_symm : ∀ x, x ∈ A₁ ↔ -x ∈ A₁) (hl0_rad : ‖l₀‖ ≤ 100 * (scaleN τ γ
    ε₀ 1 : ℝ) ^ 3) (hBt1_sub : (Bt₁ : Set (Fin d → ℝ)) ⊆ shiftedLattice l₀) (hBt1_symm : ∀ x, x ∈
    Bt₁ ↔ -x ∈ Bt₁) (hA1_sub_Bt1 : A₁ ⊆ Bt₁) (hBt1_rad : ∀ y ∈ Bt₁, ‖y‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) ^ 5
    + 50) (hc0_c_val : c₀_c = 0 ∨ c₀_c = 1 / 2) (hn_c : 2 * c₀_c = (n_c : ℂ)) (hz1_id :
    (realDotOmega (halfVec l₀) ω : ℂ) + θ₀ = c₀_c + z₁ + (m_z : ℂ)) (hz1_half : ‖z₁‖ ≤
    (deltaSeq γ ε₀ 0) ^ ((5 : ℝ) / 8) / 2) (hδ0_pos : 0 < deltaSeq γ ε₀ 0) (hδ0_lt1 : deltaSeq γ ε₀
    0 < 1) (hN1_ge1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ 1 : ℝ)) (hε_W : ‖ε‖ * W ≤ (deltaSeq γ ε₀ 0) ^ (30 :
    ℕ) * W) (hD2_strip : closedBall c₀_c ((deltaSeq γ ε₀ 0) ^ ((5 : ℝ) / 8)) ⊆ complexStrip R)
    (hB : BaseEpsPack τ γ ε₀ R κ₁ W v) :
    let δ₀ := deltaSeq γ ε₀ 0; let ρ₂ := δ₀ ^ ((5 : ℝ) / 8); let Y₂ := Bt₁ \ A₁
    let m_d2 := κ₁ * bY2 γ τ ^ 2 * δ₀ ^ ((1 : ℝ) / 3); let m₀_c2 := bKap κ₁ γ τ * δ₀ ^ ((1 : ℝ) / 5)
    ∃ w_sel : ℂ, ‖w_sel‖ < ρ₂ ∧ ‖w_sel - z₁‖ ≤ δ₀ ^ (14 : ℝ) ∧
      (∀ z ∈ closedBall c₀_c ρ₂, IsUnit (blockOpMat Y₂ v ω (v θ₀) ε (liftHopping φ) z).det ∧
        matZeroNorm (blockOpMat Y₂ v ω (v θ₀) ε (liftHopping φ) z)⁻¹ ≤ 2 / m_d2) ∧
      (∀ z ∈ closedBall c₀_c ρ₂, matZeroNorm (schurComplement (blockOpMat (Y₂ ∪ A₁) v ω (v θ₀) ε
        (liftHopping φ) z) - diagBlockMat A₁ v ω (v θ₀) z) ≤ 2 * W * δ₀ ^ (30 : ℕ)) ∧
      (schurComplement (blockOpMat (Y₂ ∪ A₁) v ω (v θ₀) ε (liftHopping φ) (c₀_c + w_sel))).det = 0 ∧
      (∀ w ∈ closedBall c₀_c ρ₂, ((3 / 4) * m₀_c2) * torusComplexNorm (w - (c₀_c + w_sel)) *
        torusComplexNorm (w + (c₀_c + w_sel)) ≤
        ‖(schurComplement (blockOpMat (Y₂ ∪ A₁) v ω (v θ₀) ε (liftHopping φ) w)).det‖) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨_, hκ₁, _, hper, _, hv_bd⟩
  rcases hB with ⟨_, _, _, hρ2_half, _, hdio_y2, hdio_l0, _, _, _, hsmall_md2, _, hη2_le, _, _,
    hη2_rouche, hdom_eta, _, _, _, _, _, _, _, _, _⟩
  have heven : ∀ z ∈ complexStrip R, v (-z) = v z := fun _ hz ↦ hv.even hz
  let δ₀ := deltaSeq γ ε₀ 0; let Y₂ := Bt₁ \ A₁
  have hY2_symm : ∀ x, x ∈ Y₂ ↔ -x ∈ Y₂ := fun x ↦ by
    dsimp only [Y₂]; rw [Finset.mem_sdiff, Finset.mem_sdiff, hBt1_symm, hA1_symm]
  let ρ₂ : ℝ := δ₀ ^ ((5 : ℝ) / 8); have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos hδ0_pos _
  let m_d2 : ℝ := κ₁ * bY2 γ τ ^ 2 * δ₀ ^ ((1 : ℝ) / 3)
  have hc_y2_pos : 0 < bY2 γ τ := by dsimp only [bY2]; positivity
  have hmd2_pos : 0 < m_d2 := by positivity
  have hY2_inv_on_D2 (z : ℂ) (hz : z ∈ closedBall c₀_c ρ₂) : IsUnit (blockOpMat Y₂ v ω (v θ₀) ε
      (liftHopping φ) z).det ∧ matZeroNorm (blockOpMat Y₂ v ω (v θ₀) ε (liftHopping φ) z)⁻¹ ≤ 2 /
      m_d2 := by
    refine blockOpMat_inv_of_diag_lb (fun _ hx ↦ hBt1_sub (Finset.sdiff_subset hx))
      (halfVec_mem_shiftedLattice l₀) hv ω hφ ε (v θ₀) z (hD2_strip hz) hmd2_pos hW
      (hε_W.trans hsmall_md2) fun y hy ↦ ?_
    obtain ⟨m₁, hm₁⟩ := mem_shiftedLattice_iff_halfVec.mp (hBt1_sub (Finset.sdiff_subset hy))
    let m₂ : Fin d → ℤ := m₁ + l₀
    have hm1_eq : intToReal m₁ = y - halfVec l₀ := by ext i; simp [hm₁]
    have hm2_eq : intToReal m₂ = y + halfVec l₀ := by
      ext i; simp only [m₂, hm₁, Pi.add_apply, intToReal_apply, halfVec_apply]; push_cast; ring
    have hm1_ne0 : m₁ ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hy).2 <| by
      rw [hA1_eq, show y = halfVec l₀ by rw [hm₁, h]; ext i; simp [intToReal_apply]]; simp
    have hm2_ne0 : m₂ ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hy).2 <| by
      rw [hA1_eq, show y = -halfVec l₀ from eq_neg_of_add_eq_zero_left <| by
        rw [← hm2_eq, h]; ext i; simp [intToReal_apply]]; simp
    have hN3_le_N5 : (scaleN τ γ ε₀ 1 : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ 1 : ℝ) ^ 5 := pow_le_pow_right₀
      hN1_ge1 (by omega)
    have h1_le_N5 : (1 : ℝ) ≤ (scaleN τ γ ε₀ 1 : ℝ) ^ 5 := one_le_pow₀ hN1_ge1
    have hhalf_rad : ‖halfVec l₀‖ ≤ 50 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3 := by rw [norm_halfVec]; linarith
    have hy_rad := hBt1_rad y (Finset.mem_sdiff.mp hy).1
    have hm1_rad : ‖m₁‖ ≤ 101 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 := by
      rw [← norm_intToReal, hm1_eq]; linarith [norm_sub_le y (halfVec l₀)]
    have hm2_rad : ‖m₂‖ ≤ 101 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 := by
      rw [← norm_intToReal, hm2_eq]; linarith [norm_add_le y (halfVec l₀)]
    have hz_rad : ‖z - c₀_c‖ ≤ ρ₂ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hbd_m (m : Fin d → ℤ) (hm_ne : m ≠ 0) (hm_r : ‖m‖ ≤ 101 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5) (w_s
        : ℂ) (hw_s : ‖w_s‖ ≤ (3 / 2) * ρ₂) : bY2 γ τ * δ₀ ^ ((1 : ℝ) / 6) ≤ torusComplexNorm
        ((dotOmega m ω : ℂ) + w_s) :=
      base_dio_ball_lb hτ hγ hω hm_ne hm_r hdio_y2.1 hdio_y2.2 ((torusComplexNorm_le_norm _).trans
        hw_s)
    have hplus_y : bY2 γ τ * δ₀ ^ ((1 : ℝ) / 6) ≤ torusComplexNorm (z + (realDotOmega y ω : ℂ) +
        θ₀) := by
      rw [show z + (realDotOmega y ω : ℂ) + θ₀ = ((dotOmega m₁ ω : ℂ) + (z - c₀_c + z₁)) + ((n_c +
          m_z : ℤ) : ℂ) by
        rw [show realDotOmega y ω = dotOmega m₁ ω + realDotOmega (halfVec l₀) ω by
          simp only [hm₁, realDotOmega_def, intToReal_apply, dotOmega_def, Pi.add_apply, add_mul,
            Finset.sum_add_distrib], Complex.ofReal_add, Int.cast_add, ← hn_c]
        linear_combination hz1_id, torusComplexNorm_add_int]
      exact hbd_m m₁ hm1_ne0 hm1_rad _ ((norm_add_le _ _).trans (by linarith))
    have hminus_y : bY2 γ τ * δ₀ ^ ((1 : ℝ) / 6) ≤ torusComplexNorm (z + (realDotOmega y ω : ℂ) -
        θ₀) := by
      have hydot : realDotOmega y ω = dotOmega m₂ ω - realDotOmega (halfVec l₀) ω := by
        have h2 := congrArg (fun u ↦ realDotOmega u ω) hm2_eq
        rw [intToReal_def, realDotOmega_intCast, realDotOmega_add_local] at h2; linarith
      rw [show z + (realDotOmega y ω : ℂ) - θ₀ = ((dotOmega m₂ ω : ℂ) + (z - c₀_c - z₁)) - (m_z :
          ℂ) by rw [hydot, Complex.ofReal_sub]; linear_combination -hz1_id,
        torusComplexNorm_sub_int]
      exact hbd_m m₂ hm2_ne0 hm2_rad _ ((norm_sub_le _ _).trans (by linarith))
    have hz_y : z + (realDotOmega y ω : ℂ) ∈ complexStrip R := by
      simpa [mem_complexStrip] using mem_complexStrip.mp (hD2_strip hz)
    have hprod := mul_le_mul hminus_y hplus_y (by positivity) (torusComplexNorm_nonneg _)
    rw [show m_d2 = κ₁ * ((bY2 γ τ * δ₀ ^ ((1 : ℝ) / 6)) * (bY2 γ τ * δ₀ ^ ((1 : ℝ) / 6))) by
      dsimp only [m_d2]; rw [show (1 : ℝ) / 3 = 1 / 6 + 1 / 6 by norm_num, Real.rpow_add hδ0_pos]
      ring]
    exact (mul_le_mul_of_nonneg_left hprod hκ₁.le).trans (by rw [← mul_assoc]; exact (hv_bd _ hz_y
      _ hθ0_strip).1)
  let m₀_c2 : ℝ := bKap κ₁ γ τ * δ₀ ^ ((1 : ℝ) / 5)
  have hκ_c2_pos : 0 < bKap κ₁ γ τ := by dsimp only [bKap, bFar]; exact lt_min hκ₁ (by positivity)
  have hm0_c2_pos : 0 < m₀_c2 := by positivity
  let f_diag : ℂ → ℂ := fun z ↦ (diagBlockMat A₁ v ω (v θ₀) z).det
  obtain ⟨hf_anal, hf_z1_plus, hf_z1_minus, hf_sym, hf_lb⟩ := c2_base_f_diag hτ hγ hv hω hA1_eq
    hδ0_pos hδ0_lt1 hl0_rad hn_c hθ0_strip hD2_strip hz1_id hz1_half hρ2_half hdio_l0
  obtain ⟨g, hg_anal, hfg, hg_unif⟩ := analyticOnNhd_eq_quad_mul_of_norm_ge hρ₂_pos hz1_half
    hf_anal hf_z1_plus hf_z1_minus (fun _ z hz ↦ hf_sym z (ball_subset_closedBall hz)) hf_lb
  obtain ⟨hr2_anal, hS_det_eq, hS_sub_diag⟩ := base_schur_props Finset.sdiff_disjoint (fun _ hx ↦
    hBt1_sub (Finset.sdiff_subset hx)) (fun _ hx ↦ hBt1_sub (hA1_sub_Bt1 hx))
    (halfVec_mem_shiftedLattice l₀) hv ω hφ hW0 hmd2_pos hW hε_W hsmall_md2 hD2_strip hY2_inv_on_D2
    hf_anal hg_anal hfg (fun z hz ↦ norm_pos_iff.mp (lt_of_lt_of_le hm0_c2_pos (hg_unif z hz)))
  let S_raw : ℂ → Matrix A₁ A₁ ℂ := fun z ↦ schurComplement (blockOpMat (Y₂ ∪ A₁) v ω (v θ₀) ε
    (liftHopping φ) z)
  let r₂ : ℂ → ℂ := fun z ↦ ((S_raw z).det - f_diag z) / g z; let η₂ : ℝ := δ₀ ^ (28 : ℝ)
  have hcard_sq : (A₁.card : ℝ) ^ 2 ≤ 4 := by exact_mod_cast (by nlinarith : A₁.card ^ 2 ≤ 4)
  have hr2_bd (z : ℂ) (hz : z ∈ closedBall c₀_c ρ₂) : ‖r₂ z‖ ≤ η₂ := by
    have hdet_diff := norm_det_add_sub_det_le (diagBlockMat A₁ v ω (v θ₀) z) (S_raw z -
      diagBlockMat A₁ v ω (v θ₀) z) (matZeroNorm_diagBlockMat_le A₁ hv ω hθ0_strip (hD2_strip hz))
      (hS_sub_diag z hz)
    rw [add_sub_cancel] at hdet_diff; have h2w_nn : 0 ≤ 2 * W * δ₀ ^ (30 : ℕ) := by positivity
    have h2w_le1 : 2 * W * δ₀ ^ (30 : ℕ) ≤ 1 := by linarith only [hdom_eta.1, h2w_nn, hδ0_lt1]
    have hpow_le : (2 * stripSupNorm R v + 2 * W * δ₀ ^ (30 : ℕ)) ^ (A₁.card - 1) ≤ 2 * stripSupNorm
        R v + 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : A₁.card - 1 ≤ 1) with hk | hk <;>
        [rw [hk, pow_zero]; rw [hk, pow_one]] <;> linarith [stripSupNorm_pos hv]
    have hnum : ‖(S_raw z).det - f_diag z‖ ≤ 8 * W * (2 * stripSupNorm R v + 1) * δ₀ ^ (30 : ℕ) :=
      hdet_diff.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hcard_sq h2w_nn) hpow_le
        (pow_nonneg (by linarith [stripSupNorm_pos hv, h2w_nn]) _) (by positivity)).trans_eq
        (by ring))
    have hv_pos := stripSupNorm_pos hv
    have hdiv_eq : (8 * W * (2 * stripSupNorm R v + 1) * δ₀ ^ (30 : ℕ)) / m₀_c2 = (8 * W * (2 *
        stripSupNorm R v + 1) / bKap κ₁ γ τ) * δ₀ ^ ((149 : ℝ) / 5) := by
      dsimp only [m₀_c2, δ₀]; rw [← Real.rpow_natCast, mul_div_mul_comm, mul_rpow_div_rpow_eq
        hδ0_pos, show ((30 : ℕ) : ℝ) - (1 : ℝ) / 5 = (149 : ℝ) / 5 by norm_num]
    rw [show ‖r₂ z‖ = ‖(S_raw z).det - f_diag z‖ / ‖g z‖ from norm_div _ _]
    exact (div_le_div₀ (by positivity) hnum hm0_c2_pos (hg_unif z hz)).trans
      (hdiv_eq.trans_le hη2_le)
  have hr2_even : ∀ z ∈ ball c₀_c ρ₂, ((2 * c₀_c - z - c₀_c - z₁) * (2 * c₀_c - z - c₀_c + z₁) + r₂
      (2 * c₀_c - z) = 0 ↔ (z - c₀_c - z₁) * (z - c₀_c + z₁) + r₂ z = 0) := fun z hz ↦ by
    have hz_cl := ball_subset_closedBall hz
    have h2z_cl : 2 * c₀_c - z ∈ closedBall c₀_c ρ₂ := by
      rw [mem_closedBall, dist_eq_norm, show 2 * c₀_c - z - c₀_c = -(z - c₀_c) by ring, norm_neg]
      simpa [mem_closedBall, dist_eq_norm] using hz_cl
    have hgz := norm_pos_iff.mp (lt_of_lt_of_le hm0_c2_pos (hg_unif z hz_cl))
    have hg2z := norm_pos_iff.mp (lt_of_lt_of_le hm0_c2_pos (hg_unif _ h2z_cl))
    have hsym := (blockOpMat_two_mul_center_sub_props hY2_symm hA1_symm hper heven ω (v θ₀) ε
      (liftHopping φ) hc0_c_val (hD2_strip hz_cl)).2.2.1
    change (S_raw (2 * c₀_c - z)).det = (S_raw z).det at hsym
    rw [← mul_eq_zero_iff_right hg2z, ← hS_det_eq _ h2z_cl, hsym, hS_det_eq _ hz_cl,
      mul_eq_zero_iff_right hgz]
  obtain ⟨w₁, hw₁_rad, hw₁_plus, hw₁_minus, _, hw₁_min, hrouche2⟩ :=
    rouche_quadratic_even_perturbation hρ₂_pos hz1_half hη2_rouche hr2_anal hr2_bd hr2_even
  let w_sel : ℂ := if ‖w₁ - z₁‖ ≤ ‖w₁ + z₁‖ then w₁ else -w₁; let θ₁ : ℂ := c₀_c + w_sel
  have hw_sel_rad : ‖w_sel‖ < ρ₂ := by
    dsimp only [w_sel]; split_ifs <;> [exact hw₁_rad; simpa only [norm_neg] using hw₁_rad]
  have hS_zero_θ₁ : (S_raw (c₀_c + w_sel)).det = 0 := by
    have hball : c₀_c + w_sel ∈ closedBall c₀_c ρ₂ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hw_sel_rad.le
    rw [hS_det_eq _ hball]
    have hzero : (c₀_c + w_sel - c₀_c - z₁) * (c₀_c + w_sel - c₀_c + z₁) + r₂ (c₀_c + w_sel) =
        0 := by
      dsimp only [w_sel]; split_ifs
      · exact hw₁_plus
      · rw [← sub_eq_add_neg]; exact hw₁_minus
    rw [hzero, zero_mul]
  have hw_sel_close : ‖w_sel - z₁‖ ≤ δ₀ ^ (14 : ℝ) := by
    have hmin_eq : ‖w_sel - z₁‖ = min ‖w₁ - z₁‖ ‖w₁ + z₁‖ := by
      dsimp only [w_sel]; split_ifs with hle <;> [exact (min_eq_left hle).symm;
        (rw [show -w₁ - z₁ = -(w₁ + z₁) by ring, norm_neg];
         exact (min_eq_right (le_of_not_ge hle)).symm)]
    have hsqrt : Real.sqrt η₂ = δ₀ ^ (14 : ℝ) := by
      dsimp only [η₂]; rw [show (28 : ℝ) = (14 : ℝ) * 2 by norm_num, Real.rpow_mul hδ0_pos.le,
        Real.rpow_two, Real.sqrt_sq (Real.rpow_nonneg hδ0_pos.le _)]
    exact (hmin_eq ▸ hw₁_min).trans_eq hsqrt
  refine ⟨w_sel, hw_sel_rad, hw_sel_close, hY2_inv_on_D2, hS_sub_diag, hS_zero_θ₁, fun w hw ↦ ?_⟩
  have herr : 4 * η₂ / ρ₂ ^ 2 ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos hρ₂_pos)).mpr
    (by linarith only [hη2_rouche])
  have h1 : (3 / 4 : ℝ) * ‖(w - c₀_c - w_sel) * (w - c₀_c + w_sel)‖ ≤ ‖(w - c₀_c - z₁) * (w -
      c₀_c + z₁) + r₂ w‖ := by
    rw [show ‖(w - c₀_c - w_sel) * (w - c₀_c + w_sel)‖ = ‖(w - c₀_c - w₁) * (w - c₀_c + w₁)‖ by
      dsimp only [w_sel]; split_ifs <;> [rfl; (congr 1; ring)]]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hrouche2 w hw).1
  have ht_prod : torusComplexNorm (w - θ₁) * torusComplexNorm (w + θ₁) ≤ ‖(w - c₀_c - w_sel) * (w
      - c₀_c + w_sel)‖ := by
    rw [norm_mul]; refine mul_le_mul ?_ ?_ (torusComplexNorm_nonneg _) (norm_nonneg _)
    · rw [show w - θ₁ = w - c₀_c - w_sel by dsimp only [θ₁]; ring]; exact torusComplexNorm_le_norm _
    · rw [show w + θ₁ = (w - c₀_c + w_sel) + (n_c : ℂ) by dsimp only [θ₁]; rw [← hn_c]; ring,
        torusComplexNorm_add_int]; exact torusComplexNorm_le_norm _
  rw [hS_det_eq w hw, norm_mul]
  exact ((by ring : ((3 / 4) * m₀_c2) * torusComplexNorm (w - θ₁) * torusComplexNorm (w + θ₁) =
      ((3 / 4 : ℝ) * (torusComplexNorm (w - θ₁) * torusComplexNorm (w + θ₁))) * m₀_c2).trans_le
    (mul_le_mul ((mul_le_mul_of_nonneg_left ht_prod (by norm_num)).trans h1) (hg_unif w hw)
      hm0_c2_pos.le (norm_nonneg _)))
private lemma step1_base_caseC2 (hd : 1 ≤ d) {τ γ ε₀ R κ₁ κ₂ W : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ
    m‖₊ : ℝ≥0∞)) < ⊤) (hW0 : 0 < W) (hW : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W) {ε θ₀ :
    ℂ} (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2)) {H : ScaleHierarchy d} (hH0 : H.θ_seq 0 =
    θ₀) (hc2 : IsCaseC2At H ω τ γ ε₀ 0 0) {l₀ : Fin d → ℤ} {B₁ Bt₁ A₁ : Finset (Fin d → ℝ)} {P₁ : ℝ
    → Set (Fin d → ℝ)} (hA_c2 : A₁ = (H.A_tpl 0).image (· - halfVec l₀) ∪ (H.A_tpl 0).image (· +
    halfVec l₀)) (hABC : ∀ θ₁ : ℂ, let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁; ScalePropA H' ω τ γ
    ε₀ 1 ∧ ScalePropB H' ω γ ε₀ 1 ∧ ScalePropC H' ω γ ε₀ 1) (hB : BaseEpsPack τ γ ε₀ R κ₁ W v) : ∃
    θ₁ : ℂ, let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁;
      ScalePropD H' R v ω φ ε (v θ₀) γ ε₀ 1 ∧ ScalePropF H' ω γ ε₀ 1 := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, _, hper, _, _⟩
  have hB' := hB; rcases hB with ⟨hδ0_lt, _, hρ2_strip, hρ2_half, _, _, _, _, hz1_half_ρ2, _, _, _,
    _, _, _, _, hdom_eta, _, hcov_c2, hP_rad_c2, _, hmdet_c2, _, hgreen_c2, _, hpropF_c2⟩
  let δ₀ := deltaSeq γ ε₀ 0; let δ₁ := deltaSeq γ ε₀ 1
  obtain ⟨hδ0_pos, _, _, hδ0_lt1, hN1_ge1, hε_W, hW_le1⟩ := base_common_setup hd hτ hγ hε₀ hω hW0
    hε hδ0_lt hdom_eta.1
  have hA1_eq : A₁ = {-halfVec l₀, halfVec l₀} := by
    rw [hA_c2, H.A_tpl_zero_eq, Finset.image_singleton, Finset.image_singleton, zero_sub, zero_add]
    ext x; simp
  have hA1_card : A₁.card ≤ 2 := by rw [hA1_eq]; exact (Finset.card_insert_le _ _).trans (by simp)
  have hA1_symm : ∀ x, x ∈ A₁ ↔ -x ∈ A₁ := by
    have himp : ∀ x, x ∈ A₁ → -x ∈ A₁ := fun x hx ↦ by
      rw [hA1_eq, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> [exact Or.inr (neg_neg _); exact Or.inl rfl]
    exact fun x ↦ ⟨himp x, fun h ↦ by simpa using himp (-x) h⟩
  obtain ⟨hl0_rad, ⟨c₀, hc0_val, hc0_close, hc0_P⟩, hBt1_sub, hBt1_symm, hA1_sub_Bt1, hBt1_rad⟩ :=
    base_h0_caseC2 hH0 hc2 hABC
  let Y₂ := Bt₁ \ A₁; let c₀_c : ℂ := (c₀ : ℂ); let n_c : ℤ := if c₀ = 0 then 0 else 1
  have hc0_c_val : c₀_c = 0 ∨ c₀_c = 1 / 2 := by
    rcases hc0_val with rfl | rfl <;> [exact Or.inl (by simp [c₀_c]); exact Or.inr (by simp [c₀_c])]
  have hn_c : 2 * c₀_c = (n_c : ℂ) := by
    rcases hc0_val with rfl | rfl <;> simp [c₀_c, n_c]
  let u₀ : ℂ := (realDotOmega (halfVec l₀) ω : ℂ) + θ₀ - c₀_c
  obtain ⟨m_z, _, hz1_norm_eq⟩ := exists_int_shift_mem_ball_of_torusComplexNorm_lt (z := u₀) (w :=
    0) (by simpa only [sub_zero] using hc0_close)
  let z₁ : ℂ := u₀ - (m_z : ℂ); have hz1_norm : ‖z₁‖ < δ₀ ^ ((2 : ℝ) / 3) := (by simpa only [z₁,
    sub_zero] using hz1_norm_eq : ‖z₁‖ = torusComplexNorm u₀).trans_lt hc0_close
  have hz1_id : (realDotOmega (halfVec l₀) ω : ℂ) + θ₀ = c₀_c + z₁ + (m_z : ℂ) := by
    dsimp only [z₁, u₀]; ring
  let ρ₂ : ℝ := δ₀ ^ ((5 : ℝ) / 8); have hz1_half : ‖z₁‖ ≤ ρ₂ / 2 := by
    linarith [hz1_norm.le, hz1_half_ρ2]
  have hD2_strip : closedBall c₀_c ρ₂ ⊆ complexStrip R := fun z hz ↦ by
    rw [mem_complexStrip]
    have hzim : |z.im| ≤ ρ₂ := by
      simpa [c₀_c, mem_closedBall, dist_eq_norm] using (Complex.abs_im_le_norm (z - c₀_c)).trans
        (by simpa [mem_closedBall, dist_eq_norm] using hz)
    dsimp only [δ₀, ρ₂] at hzim; linarith [hρ2_strip]
  have hθ0_strip : θ₀ ∈ complexStrip R := complexStrip_mono (by linarith) hθ₀
  let m_d2 : ℝ := κ₁ * bY2 γ τ ^ 2 * δ₀ ^ ((1 : ℝ) / 3); let m₀_c2 : ℝ := bKap κ₁ γ τ * δ₀ ^ ((1 :
    ℝ) / 5); have hc_y2_pos : 0 < bY2 γ τ := by dsimp only [bY2]; positivity
  have hκ_c2_pos : 0 < bKap κ₁ γ τ := by dsimp only [bKap, bFar]; exact lt_min hκ₁ (by positivity)
  obtain ⟨w_sel, hw_sel_rad, hw_sel_close, hY2_inv_on_D2, hS_sub_diag, hS_zero_θ₁, hS_det_D2⟩ :=
    step1_base_caseC2_root hτ hγ hv hω hφ hW0 hW hθ0_strip hA1_eq hA1_card hA1_symm hl0_rad hBt1_sub
      hBt1_symm hA1_sub_Bt1 hBt1_rad hc0_c_val hn_c hz1_id hz1_half hδ0_pos hδ0_lt1 hN1_ge1 hε_W
      hD2_strip hB'
  let θ₁ : ℂ := c₀_c + w_sel; have hθ1_im : |θ₁.im| < ρ₂ :=
    (show θ₁.im = w_sel.im by dsimp only [θ₁, c₀_c]; simp) ▸
      (Complex.abs_im_le_norm w_sel).trans_lt hw_sel_rad
  have hθ1_strip : θ₁ ∈ complexStrip (R / 2) := by rw [mem_complexStrip]; linarith [hρ2_strip]
  have hcard_sq : (A₁.card : ℝ) ^ 2 ≤ 4 := by exact_mod_cast (by nlinarith : A₁.card ^ 2 ≤ 4)
  refine ⟨θ₁, step1_apply_update_at hABC fun H'' hθ'_1 hBt'_1 hA'_1 hl'_0 hag' hABC' ↦ ?_⟩
  have hP'_1 (θ : ℝ) : H''.P_set θ 1 = {k | k - halfVec l₀ ∈ QMinus H ω γ ε₀ θ 0 ∨ k + halfVec l₀ ∈
      QPlus H ω γ ε₀ θ 0} := by
    have hb (t : ℝ) := blocks_and_q_eq_of_agreesUpTo le_rfl hag' ω γ ε₀ t
    have hc2' : IsCaseC2At H'' ω τ γ ε₀ 0 0 := by
      rw [isCaseC2At_def, ← (hb 0).2.2.2.2.2.1, ← (hb 0).2.2.2.2.2.2.2.2.2]; exact hc2
    have hP := (hABC'.1.caseC2 hc2').2.2.1 θ
    rwa [Nat.sub_self, hl'_0, ← (hb θ).2.2.2.2.2.2.1, ← (hb θ).2.2.2.2.2.1] at hP
  have hcov_c0 {z : ℂ} (hz : min (torusComplexNorm (z + θ₁)) (torusComplexNorm (z - θ₁)) < δ₁ ^ ((1
      : ℝ) / 2)) : torusComplexNorm (z - c₀_c) < ρ₂ := by
    have hws_lt : torusComplexNorm w_sel < δ₀ ^ ((2 : ℝ) / 3) + δ₀ ^ (14 : ℝ) := by
      have hna : ‖w_sel‖ ≤ ‖z₁‖ + ‖w_sel - z₁‖ :=
        (congrArg norm (by ring : w_sel = z₁ + (w_sel - z₁))).trans_le (norm_add_le z₁ (w_sel - z₁))
      linarith [torusComplexNorm_le_norm w_sel, hna, hz1_norm, hw_sel_close]
    rcases min_lt_iff.mp hz with hpl | hmn
    · rw [show z - c₀_c = ((z + θ₁) - w_sel) - (n_c : ℂ) by dsimp only [θ₁]; rw [← hn_c]; ring,
        torusComplexNorm_sub_int]; have h1 := torusComplexNorm_sub_le (z + θ₁) w_sel
      dsimp only [δ₀, δ₁, ρ₂] at hws_lt hpl ⊢; linarith [hcov_c2]
    · rw [show z - c₀_c = (z - θ₁) + w_sel by dsimp only [θ₁]; ring]
      have h1 := torusComplexNorm_add_le (z - θ₁) w_sel
      dsimp only [δ₀, δ₁, ρ₂] at hws_lt hmn ⊢; linarith [hcov_c2]
  have hdom_c2 := (mul_le_mul_of_nonneg_right hcard_sq (by positivity)).trans_lt hdom_eta.1
  have hgr_c2 : 4 * (1 + 2 / m_d2) ^ 2 * (1 + ((2 : ℕ) : ℝ) ^ 2 * (4 * stripSupNorm R v + 1) ^
      (2 : ℕ) / ((3 / 4) * m₀_c2)) ≤ (deltaSeq γ ε₀ (0 + 1)) ^ (-(1 : ℝ) / 15) := by
    dsimp only [m_d2, m₀_c2, δ₀]; rw [show (3 / 4 : ℝ) * (bKap κ₁ γ τ * deltaSeq γ ε₀ 0 ^ ((1 : ℝ) /
      5)) = (3 / 4) * bKap κ₁ γ τ * deltaSeq γ ε₀ 0 ^ ((1 : ℝ) / 5) by ring,
      show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num]; exact hgreen_c2
  refine ⟨scalePropD_of_ball_ext_succ (m_det := (3 / 4) * m₀_c2) hv hφ hW0.le hW_le1 hW
    (by positivity) (by positivity) (hθ'_1 ▸ hθ1_strip) (by rw [hθ'_1]; linarith [hρ2_half])
    hBt'_1 hA'_1 hABC'.1.P_sub hABC'.1.Btilde_sub (hABC'.2.2.A_sub_B.trans hABC'.1.B_sub_Btilde)
    hA1_card hY2_inv_on_D2 (base_dom_u hv ω hθ0_strip hD2_strip hW0 hS_sub_diag hdom_c2 hdom_eta.2)
    (fun w hw ↦ hθ'_1 ▸ hS_det_D2 w hw) (hθ'_1 ▸ hS_zero_θ₁)
    (fun z hz ↦ hθ'_1 ▸ extend_from_ball_center_periodic Y₂ A₁
    hper ω (v θ₀) ε (liftHopping φ) hD2_strip (hcov_c0 (hθ'_1 ▸ hz))) (fun θ k hk ↦ ?_)
    (by dsimp only [m₀_c2, δ₀]; linarith [hmdet_c2]) hgr_c2, ?_⟩
  · have hk_or : k - halfVec l₀ ∈ QMinus H ω γ ε₀ θ 0 ∨ k + halfVec l₀ ∈ QPlus H ω γ ε₀ θ 0 := by
      rwa [hP'_1 θ, Set.mem_ofPred_eq] at hk
    refine hθ'_1 ▸ extend_from_ball_center_periodic Y₂ A₁ hper ω (v θ₀) ε (liftHopping φ) hD2_strip
      ?_
    rw [show ((θ + realDotOmega k ω : ℝ) : ℂ) - c₀_c = ((θ + realDotOmega k ω - c₀ : ℝ) : ℂ) by
      dsimp only [c₀_c]; push_cast; ring, torusComplexNorm_ofReal]
    exact (hc0_P θ k hk_or).trans hP_rad_c2
  · rw [scalePropF_def]; intro θ k hk hmin; rw [cumShift_one, hl'_0] at hk; rw [hθ'_1] at hmin
    obtain ⟨m_k, hmk⟩ := mem_shiftedLattice_iff_halfVec.mp hk
    have hcl : torusComplexNorm (z₁ - w_sel) ≤ δ₀ ^ (14 : ℝ) := by
      rw [← torusComplexNorm_neg, neg_sub]; exact (torusComplexNorm_le_norm _).trans hw_sel_close
    have hk_p : k + halfVec l₀ ∈ H.P_set θ 0 := by
      rw [H.P_set_zero_eq, show k + halfVec l₀ = intToReal (m_k + l₀) by
        ext i; simp only [hmk, Pi.add_apply, intToReal_apply, halfVec_apply]; push_cast; ring]
      exact intToReal_mem_shiftedLattice_zero _
    have hk_m : k - halfVec l₀ ∈ H.P_set θ 0 := by
      rw [H.P_set_zero_eq, show k - halfVec l₀ = intToReal m_k by ext i; simp [hmk]]
      exact intToReal_mem_shiftedLattice_zero _
    rw [hP'_1 θ, Set.mem_ofPred_eq]; rcases min_lt_iff.mp hmin with hpl | hmn
    · refine Or.inr ⟨hk_p, ?_⟩
      rw [show (((θ + realDotOmega (k + halfVec l₀) ω : ℝ) : ℂ) + H.θ_seq 0) =
          (((θ + realDotOmega k ω : ℝ) : ℂ) + θ₁ + (z₁ - w_sel)) + (m_z : ℂ) by
        rw [hH0, realDotOmega_add_local]; push_cast; dsimp only [θ₁]; linear_combination hz1_id,
        torusComplexNorm_add_int]; exact base_propF_shift hcl hpl hpropF_c2 rfl
    · refine Or.inl ⟨hk_m, ?_⟩
      rw [show (((θ + realDotOmega (k - halfVec l₀) ω : ℝ) : ℂ) - H.θ_seq 0) =
          (((θ + realDotOmega k ω : ℝ) : ℂ) - θ₁ - (z₁ - w_sel)) - (m_z : ℂ) by
        rw [hH0, show k - halfVec l₀ = k + -halfVec l₀ by abel, realDotOmega_add_local,
          realDotOmega_neg_local]; push_cast; dsimp only [θ₁]; linear_combination -hz1_id,
        torusComplexNorm_sub_int]
      exact base_propF_shift (by rwa [torusComplexNorm_neg]) hmn hpropF_c2 (sub_eq_add_neg _ _)
private lemma exists_base_eps_pack (hd : 1 ≤ d) {τ γ α₀ R κ₁ κ₂ W_norm : ℝ}
    (hd_α₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hγ : 0 < γ) {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R
    κ₁ κ₂ v) (hW0 : 0 ≤ W_norm) : ∃ ε_bound > 0, ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ {ω : Fin d →
    ℝ}, IsDiophantine τ γ ω → BaseEpsPack τ γ ε₀ R κ₁ (W_norm + 1) v := by
  have hτ : 0 < τ := ((by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < d).trans hd_α₀).trans hα₀
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, _, _, _, _⟩
  have hv_pos := stripSupNorm_pos hv; let W : ℝ := W_norm + 1; have hW_pos : 0 < W := by linarith
  have hc_c1_pos : 0 < bC1 γ τ := by dsimp only [bC1]; positivity
  have hc_y2_pos : 0 < bY2 γ τ := by dsimp only [bY2]; positivity
  have hκ_c2_pos : 0 < bKap κ₁ γ τ := by dsimp only [bKap, bFar]; exact lt_min hκ₁ (by positivity)
  let K_v := 1 + (4 * stripSupNorm R v + 1) / (9 * κ₁ / 16)
  let K_v2 := 1 + 4 * (4 * stripSupNorm R v + 1) ^ 2 / ((3 / 4) * bKap κ₁ γ τ)
  let C_g1 := 4 * (1 + 2 / (κ₁ * bC1 γ τ / 2)) ^ 2 * K_v
  let C_g2 := 4 * (1 + 2 / (κ₁ * bY2 γ τ ^ 2)) ^ 2 * K_v2
  have hKv_pos : 0 < K_v := by positivity
  have hCg1_pos : 0 < C_g1 := by positivity
  have hCg2_pos : 0 < C_g2 := by positivity
  let d0 (A B p : ℝ) (hA : 0 < A := by positivity) (hB : 0 < B := by positivity)
      (hp : 0 < p := by norm_num) := exists_eps_d0_lt hτ hγ hA hB hp
  let d00 (A B p q : ℝ) (hA : 0 < A := by positivity) (hB : 0 < B := by positivity)
      (hqp : q < p := by norm_num) := exists_eps_d0_lt_d0 hτ hγ hA hB hqp
  let d10 (A B p q : ℝ) (hA : 0 < A := by positivity) (hB : 0 < B := by positivity)
      (hexp : 0 < 30 * p - q := by norm_num) := exists_eps_d1_lt_d0 hτ hγ hA hB hexp
  let c2 {P Q : ℝ → Prop} := combine_eps_bounds (P := P) (Q := Q)
  obtain ⟨ε_bound, hε_bound_pos, hSpec⟩ := c2 (exists_eps_geom_bounds hτ hγ) <|
    c2 (diophantine_lower_bound_cube (K := 51) (A := 1) (r := 18 / 19) hτ hγ (by norm_num)
      (by norm_num) (by norm_num)) <| c2 (diophantine_lower_bound_fifth (K := 101) (A := 3 / 2)
      (r := 5 / 8) hτ hγ (by norm_num) (by norm_num) (by norm_num)) <|
    c2 (diophantine_lower_bound_cube (K := 100) (A := 3 / 2) (r := 5 / 8) hτ hγ (by norm_num)
      (by norm_num) (by norm_num)) <| c2 (d0 2 (R / 2) (18 / 19)) <| c2 (d0 2 (R / 2) (5 / 8)) <|
    c2 (d0 (3 / 2) (1 / 2) (5 / 8)) <| c2 (d00 2 (1 / 2) (18 / 19) (2 / 3)) <|
    c2 (d00 3 (1 / 2) (2 / 3) (5 / 8)) <| c2 (d00 W ((1 / 2) * (κ₁ * bC1 γ τ / 2)) 30 (23 / 30)) <|
    c2 (d00 W ((1 / 2) * (κ₁ * bY2 γ τ ^ 2)) 30 (1 / 3)) <| c2 (d00 (4 * W / κ₁) 1 (88 / 3) 28) <|
    c2 (d00 (8 * W * (2 * stripSupNorm R v + 1) / bKap κ₁ γ τ) 1 (149 / 5) 28) <|
    c2 (d00 16 1 28 (5 / 4)) <| c2 (d00 10 (1 / 6) 28 (18 / 19)) <| c2 (d00 (8 * W) 1 30 1) <|
    c2 (d0 1 (2 * stripSupNorm R v) 1) <| c2 (d10 1 (1 / 2) (1 / 2) (18 / 19)) <|
    c2 (d00 8 (1 / 8) 14 1) <| c2 (d10 1 (min (9 * κ₁ / 16) ((3 / 4) * bKap κ₁ γ τ)) (2 / 75)
      (1 / 5)) <| c2 (exists_eps_delta_rpow_lt (A := C_g1) (B := 1) (p := -23 / 15) (q := 0)
      (r := -1 / 15) hτ hγ hCg1_pos (by norm_num) (by norm_num)) <|
    c2 (exists_eps_delta_rpow_lt (A := C_g2) (B := 1) (p := -13 / 15) (q := 0) (r := -1 / 15)
      hτ hγ hCg2_pos (by norm_num) (by norm_num)) (d10 10 (1 / 2) (2 / 3) 1)
  refine ⟨ε_bound, hε_bound_pos, fun {ε₀} hε₀ hle {ω} hω ↦ ?_⟩
  rcases hSpec ε₀ hε₀ hle with ⟨⟨hδ0, _, _⟩, hdio_c1, hdio_y2, hdio_l0, hb_s1, hb_s2, hb_half,
    hb_sum18, hb_23_58, hb_md1, hb_md2, hb_η1, hb_η2, hb_r2, hb_r1, hb_dom1, hb_dom2, hb_cov1,
    hb_d14, hb_mdet, hb_g1, hb_g2, hb_F⟩
  have hδ0_pos := deltaSeq_pos hγ hε₀ 0
  have hδ0_lt1 := deltaSeq_lt_one hγ ((gamma_le_half_of_isDiophantine hd hω).trans (by norm_num))
    hε₀ (hδ0.trans_le (min_le_left _ _)) 0
  rw [Real.rpow_one] at hb_dom1 hb_dom2 hb_d14 hb_F
  have hd28_14 := Real.rpow_le_rpow_of_exponent_ge hδ0_pos hδ0_lt1.le (by norm_num : (14 : ℝ) ≤ 28)
  have hd30 : deltaSeq γ ε₀ 0 ^ ((30 : ℕ) : ℝ) = deltaSeq γ ε₀ 0 ^ (30 : ℕ) := Real.rpow_natCast _ _
  have hd1_18 := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hδ0_pos hδ0_lt1.le (by norm_num : (18 : ℝ) / 19 ≤ 1))
  have hd1_58 := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hδ0_pos hδ0_lt1.le (by norm_num : (5 : ℝ) / 8 ≤ 1))
  have hg1_step : 4 * (1 + 2 / ((κ₁ * bC1 γ τ / 2) * deltaSeq γ ε₀ 0 ^ ((23 : ℝ) / 30))) ^ 2 * K_v <
      (deltaSeq γ ε₀ 1) ^ (-(1 : ℝ) / 15) := by
    have hsq := sq_one_add_div_mul_rpow_le (A := 2) (B := κ₁ * bC1 γ τ / 2) (p := 23 / 30)
      (by norm_num) (by positivity) hδ0_pos hδ0_lt1 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤
      4)) hKv_pos.le; have hg10 := hb_g1 0; rw [Real.rpow_zero, one_mul, one_mul] at hg10
    exact (h1.trans_eq (by dsimp only [C_g1]; norm_num; ring)).trans_lt hg10
  have hg2_step : 4 * (1 + 2 / (κ₁ * bY2 γ τ ^ 2 * deltaSeq γ ε₀ 0 ^ ((1 : ℝ) / 3))) ^ 2 * (1 + 4 *
      (4 * stripSupNorm R v + 1) ^ 2 / (((3 / 4) * bKap κ₁ γ τ) * deltaSeq γ ε₀ 0 ^ ((1 : ℝ) / 5)))
      < (deltaSeq γ ε₀ 1) ^ (-(1 : ℝ) / 15) := by
    have hsq := sq_one_add_div_mul_rpow_le (A := 2) (B := κ₁ * bY2 γ τ ^ 2) (p := 1 / 3)
      (by norm_num) (by positivity) hδ0_pos hδ0_lt1 (by norm_num)
    have hone := one_add_div_mul_rpow_le (A := 4 * (4 * stripSupNorm R v + 1) ^ 2)
      (B := (3 / 4) * bKap κ₁ γ τ) (p := 1 / 5) (by positivity) hδ0_pos hδ0_lt1 (by norm_num)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)) hone
      (by positivity) (by positivity); have hg20 := hb_g2 0
    rw [Real.rpow_zero, one_mul, one_mul] at hg20
    exact (h1.trans_eq (by dsimp only [K_v2, C_g2]; rw [show (-13 / 15 : ℝ) = -(2 * ((1 : ℝ) / 3)) +
      (-((1 : ℝ) / 5)) by norm_num, Real.rpow_add hδ0_pos]; ring)).trans_lt hg20
  change BaseEpsPack τ γ ε₀ R κ₁ W v
  have hr2_sq : 16 * deltaSeq γ ε₀ 0 ^ (28 : ℝ) < (deltaSeq γ ε₀ 0 ^ ((5 : ℝ) / 8)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ0_pos.le,
      show (5 : ℝ) / 8 * ((2 : ℕ) : ℝ) = 5 / 4 by norm_num]; linarith [hb_r2]
  have hlt23 :=
    Real.rpow_lt_rpow_of_exponent_gt hδ0_pos hδ0_lt1 (by norm_num : (2 : ℝ) / 3 < 18 / 19)
  have hlt58 :=
    Real.rpow_lt_rpow_of_exponent_gt hδ0_pos hδ0_lt1 (by norm_num : (5 : ℝ) / 8 < 18 / 19)
  have hp23 := Real.rpow_pos_of_pos hδ0_pos ((2 : ℝ) / 3)
  have hp58 := Real.rpow_pos_of_pos hδ0_pos ((5 : ℝ) / 8)
  have hp18 := Real.rpow_pos_of_pos hδ0_pos ((18 : ℝ) / 19)
  have hp28 := Real.rpow_pos_of_pos hδ0_pos (28 : ℝ)
  refine ⟨hδ0, hb_s1.le, hb_s2.le, hb_half.le, ⟨by linarith [(hdio_c1 0).1], (hdio_c1 0).2⟩, hdio_y2
    0, hdio_l0 0, by linarith, by linarith, by rw [← hd30]; norm_num at hb_md1 ⊢; linarith,
    by rw [← hd30]; norm_num at hb_md2 ⊢; linarith, by linarith [hb_η1], by linarith [hb_η2],
    by linarith, by linarith, hr2_sq, ⟨by rw [← hd30]; norm_num at hb_dom1 ⊢; linarith,
      by linarith [hb_dom2]⟩, by linarith, by linarith [hb_d14.trans_le (mul_le_mul_of_nonneg_left
      hd1_58 (by norm_num : (0 : ℝ) ≤ 1 / 8))], by linarith, (one_mul _).symm.trans_le
    (hb_mdet.le.trans ((mul_le_mul (min_le_left _ _) (Real.rpow_le_one hδ0_pos.le hδ0_lt1.le
      (by positivity)) (by positivity) (by positivity)).trans_eq (mul_one _))),
    (one_mul _).symm.trans_le (hb_mdet.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (by positivity))), hg1_step.le, hg2_step.le, by linarith, by linarith⟩
end Step1BaseLocal
/-- **Base-step spectral root construction (`s = 0 → 1`)**: there exists a uniform smallness
threshold `ε_bound > 0` depending only on `(d, τ, γ, α₀, α₁, R, κ₁, κ₂, stripSupNorm R v, W_norm)`
such that for `0 < ε₀ ≤ ε_bound`, `‖ε‖ ≤ ε₀`, `θ₀ ∈ complexStrip (R / 2)` with `E = v θ₀`, and
`(l₀, B₁, Bt₁, A₁, P₁)` from `exists_next_scale_blocks`, there exists `θ₁ ∈ complexStrip (R / 2)` so
`H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁` satisfies `ScalePropD`, `ScalePropF`, and the `δ₀⁻²`
Green's function bound. -/
theorem exists_step1_base {d : ℕ} (hd : 1 ≤ d) {τ γ α₀ α₁ R κ₁ κ₂ W_norm : ℝ}
    (hd_α₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (_hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) {v : ℂ → ℂ} (hv :
    IsCosineTypePotentialOn R κ₁ κ₂ v) (hW0 : 0 ≤ W_norm) : ∃ ε_bound > 0, ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤
    ε_bound → ∀ {ω : Fin d → ℝ}, IsDiophantine τ γ ω → ∀ {φ : (Fin d → ℤ) → ℂ}, (∑' m : Fin d → ℤ,
      (‖φ m‖₊ : ℝ≥0∞)) < ⊤ → sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm → ∀ {ε θ₀
      E : ℂ}, ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ → ∀ {H : ScaleHierarchy d}, H.θ_seq 0
      = θ₀ → ∀ {l₀ : Fin d → ℤ} {B₁ Bt₁ A₁ : Finset (Fin d → ℝ)} {P₁ : ℝ → Set (Fin d → ℝ)},
      (IsCaseC1At H ω τ γ ε₀ 0 0 → A₁ = H.A_tpl 0) → (IsCaseC2At H ω τ γ ε₀ 0 0 → A₁ =
        (H.A_tpl 0).image (· - halfVec l₀) ∪ (H.A_tpl 0).image (· + halfVec l₀)) → (deltaSeq γ ε₀ 0
        ≤ |(H.θ_seq 0).im| → l₀ = 0 ∧ ∀ θ : ℝ, P₁ θ = ∅) → (∀ θ₁ : ℂ,
          let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁;
          ScalePropA H' ω τ γ ε₀ 1 ∧ ScalePropB H' ω γ ε₀ 1 ∧ ScalePropC H' ω γ ε₀ 1) →
        ∃ θ₁ : ℂ, let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁; ScalePropD H' R v ω φ ε E γ ε₀ 1 ∧
          ScalePropF H' ω γ ε₀ 1 ∧ ∀ θ : ℝ, ∀ k ∈ H'.P_set θ 1, torusComplexNorm (((θ + realDotOmega
            k ω : ℝ) : ℂ) - H'.θ_seq 1) ≠ 0 → torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) +
            H'.θ_seq 1) ≠ 0 → IsInvertibleOn (omegaTildeBlock H' 1 k : Set (Fin d → ℤ)) (shiftedOp v
            ω φ ε (θ : ℂ) E) ∧ sobolevNorm 0 (greenOp (omegaTildeBlock H' 1 k : Set (Fin d → ℤ))
            (shiftedOp v ω φ ε (θ : ℂ) E)) < ENNReal.ofReal ((deltaSeq γ ε₀ 0) ^ (-2 : ℝ) *
              (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H'.θ_seq 1))⁻¹ *
                (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H'.θ_seq 1))⁻¹) := by
  have hτ : 0 < τ := ((by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < d).trans hd_α₀).trans hα₀
  let W := W_norm + 1; have hW_pos : 0 < W := by linarith
  obtain ⟨ε_bound, hε_bound_pos, hBSpec⟩ := exists_base_eps_pack hd hd_α₀ hα₀ hγ hv hW0 (v := v)
  refine ⟨ε_bound, hε_bound_pos, fun {ε₀} hε₀ hle {ω} hω {φ} hφ hφ_sob {ε θ₀ E} hε hθ₀ hE {H} hH0
    {l₀ B₁ Bt₁ A₁ P₁} hA_c1 hA_c2 hInact hABC ↦ ?_⟩
  subst hE; have hB := hBSpec hε₀ hle hω; have hγ_le1 : γ ≤ 1 :=
    (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hW_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W := (sobolevNorm_mono
    (by linarith : (0 : ℝ) ≤ α₁ + α₀) _).trans (hφ_sob.trans (ENNReal.ofReal_le_ofReal
      (by dsimp only [W]; linarith)))
  suffices hEx : ∃ θ₁ : ℂ, let H' := H.updateAt 0 θ₁ l₀ B₁ Bt₁ A₁ P₁;
      ScalePropD H' R v ω φ ε (v θ₀) γ ε₀ 1 ∧ ScalePropF H' ω γ ε₀ 1 by
    obtain ⟨θ₁, hD, hF⟩ := hEx; refine ⟨θ₁, hD, hF, fun θ k hk ht1 ht2 ↦ ?_⟩
    obtain ⟨hinv, hlt⟩ := hD.green_zero θ k hk ht1 ht2
    exact ⟨hinv, hlt.trans_le (ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (deltaSeq_one_neg_fifteenth_le_inv_sq hγ hγ_le1 hε₀)
        (inv_nonneg.mpr (torusComplexNorm_nonneg _))) (inv_nonneg.mpr (torusComplexNorm_nonneg _)))⟩
  by_cases hAct : |(H.θ_seq 0).im| < deltaSeq γ ε₀ 0
  · rw [hH0] at hAct; by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 0
    · exact step1_base_caseC2 hd hτ hγ hε₀ hv hω hφ hW_pos hW_sob hε hθ₀ hH0 hc2 (hA_c2 hc2) hABC hB
    · exact step1_base_caseC1 hd hτ hγ hε₀ hv hω hφ hW_pos hW_sob hε hθ₀ hH0 hAct
        ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 0).mp hc2)
        (hA_c1 ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 0).mp hc2)) hABC hB
  · have hIn := le_of_not_gt hAct
    have hF_inact : 10 * (deltaSeq γ ε₀ 1) ^ ((2 : ℝ) / 3) ≤ deltaSeq γ ε₀ 0 := by
      linarith [hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Real.rpow_pos_of_pos (deltaSeq_pos hγ hε₀ 0) (28 : ℝ)]
    exact ⟨H.θ_seq 0, step1_inactive_subcase (v := v) (φ := φ) (ε := ε) (E := v θ₀)
      (hH0.symm ▸ hθ₀) hIn (hInact hIn).2 hF_inact⟩
end Papers.arxiv_2408_01913
