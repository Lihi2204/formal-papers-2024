module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09356.CutoffStep
import Papers.arxiv_2403_09356.ConvexIntegrationProp

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Section 4 Cut-off Gluing, Amplitude Bounds, and Deficit Expansion

Constructs and estimates the globally smooth patched amplitudes `cAmp`, the glued base pair
`(cV0 Ω ψ Vq δ₁ Mψ l, cW0 Ω ψ Wq δ₁ Mψ l)`, and the algebraic/analytic estimate for the updated
cut-off stage deficit `D_{q+1}` used in Proposition `\ref{prop2}`.

## Main declarations

* `Papers.«arxiv-2403.09356».cAmp`: globally smooth patched amplitude functions satisfying
  `cTildeD = ∑ k, (cAmp k)^2 • rankOneMat (ξ k)` and uniform `C^3` derivative bounds with a pure
  dimension-only constant.
* `Papers.«arxiv-2403.09356».cVW0_reg_and_bounds`: `closure Ω` continuity, `C^\infty(\Omega)`
  regularity, boundary preservation, and interior `C^0`–`C^3` bounds for `(cV0, cW0)`.
* `Papers.«arxiv-2403.09356».cutoffStep_next_deficit_bound`: algebraic deficit identity and `C^0`
  error estimate `‖D_{q+1}‖_{C^0(\Omega)} ≤ σ δ_2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`), Section 4, Step 3
(`lines 1100–1428`, `\label{tildeD}`–`\label{ww1}`).

## Formalization notes

In `main.tex` lines 1330–1332, the term
`\frac{1}{2}\eta^2(1-\eta^2)\nabla(\tilde v - V_q) \otimes \nabla(\tilde v - V_q)` is asserted
to vanish identically because `V_q = 0` on `\Omega \setminus \tilde\Omega_{q+1}`, whereas
`\eqref{prop2.a4}` sets `V_q = v^b` there. On `0 < \eta < 1` we bound it directly by
`M_b^2 l ≤ M_b^2 \sigma \delta_2 / C_{\mathrm{err}}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2403_09356

open InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Matrix NNReal Topology

section PatchedAmplitude

private lemma contDiff_of_open_union {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U₁ U₂ : Set E} {f f₁ f₂ : E → F} {m : ℕ∞ω}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = Set.univ)
    (h1 : ∀ x ∈ U₁, f x = f₁ x) (h2 : ∀ x ∈ U₂, f x = f₂ x)
    (hf₁ : ContDiff ℝ m f₁) (hf₂ : ContDiff ℝ m f₂) : ContDiff ℝ m f :=
  contDiff_iff_contDiffAt.mpr fun x ↦ by
    have hx : x ∈ U₁ ∪ U₂ := hcov ▸ Set.mem_univ x
    exact hx.elim
      (fun h ↦ hf₁.contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem (hU₁.mem_nhds h) h1))
      (fun h ↦ hf₂.contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem (hU₂.mem_nhds h) h2))

/-- Patched smooth amplitude function `a_k` for cut-off stage `q + 1`, glued across
`U₁ = {x ∈ Ω | δ₁ < ψ x}` and `U₂ = {x ∈ Ω | (17/16) δ₁ ≤ ψ x}ᶜ`. -/
def cAmp {n N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ δ₂ Mψ l : ℝ)
    (d : Fin N → (Fin n → Fin n → ℝ) → ℝ) (k : Fin N) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let tildeψ₁ := mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ))
  let s₁ := fun y ↦ tildeψ₁ y - δ₂
  let M₁ := fun y ↦ (s₁ y)⁻¹ • cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l y
  @ite _ (x ∈ Ω ∧ δ₁ < ψ x) (Classical.propDecidable _)
    (Real.sqrt (s₁ x) * d k (toEntryFun (M₁ x)))
    (cEta2 Ω ψ δ₂ Mψ x * Real.sqrt (max 0 (s₁ x)) * d k (toEntryFun 1))

theorem cAmp_apply {n N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ δ₂ Mψ l : ℝ)
    (d : Fin N → (Fin n → Fin n → ℝ) → ℝ) (k : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k x =
      let tildeψ₁ := mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ))
      let s₁ := fun y ↦ tildeψ₁ y - δ₂
      let M₁ := fun y ↦ (s₁ y)⁻¹ • cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l y
      @ite _ (x ∈ Ω ∧ δ₁ < ψ x) (Classical.propDecidable _)
        (Real.sqrt (s₁ x) * d k (toEntryFun (M₁ x)))
        (cEta2 Ω ψ δ₂ Mψ x * Real.sqrt (max 0 (s₁ x)) * d k (toEntryFun 1)) := by
  rw [cAmp]

/-- Helper bundling the dimension-only rank-1 decomposition data and `C^3` composition constant. -/
lemma exists_amp_dim_const {n : ℕ} (hn : 0 < n) :
    ∃ (σstar Cstar C_a : ℝ) (ξ : Fin (symDim n) → EuclideanSpace ℝ (Fin n))
      (d : Fin (symDim n) → (Fin n → Fin n → ℝ) → ℝ),
      0 < σstar ∧ σstar < 1 / 2 ∧ 0 < Cstar ∧ 0 < C_a ∧ (∀ k, ‖ξ k‖ = 1) ∧
      (∀ k, ContDiff ℝ ∞ (d k)) ∧
      (∀ D : Matrix (Fin n) (Fin n) ℝ, D.IsSymm →
        (∀ i j, |D i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ σstar) →
        (∀ k, 0 < d k (toEntryFun D) ∧ d k (toEntryFun D) ≤ Cstar) ∧
        D = ∑ k : Fin (symDim n), (d k (toEntryFun D)) ^ 2 • rankOneMat (ξ k)) ∧
      (∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
        {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {σ C_l δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ},
        DomainAssm Ω ψ vb Mψ Mb → StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut →
        σ ≤ σstar / 3 → mu0 * l = σ / C_l → 1 + bumpComm n 0 ≤ C_l →
        ∀ k : Fin (symDim n), ContDiff ℝ ∞ (cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k) ∧
        (∀ x, (x ∉ Ω ∨ ψ x ≤ (3 / 2 : ℝ) * δ₂) → cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k x = 0) ∧
        (∀ x, (x ∈ Ω ∧ ψ x ≤ (3 / 2 : ℝ) * δ₂) →
          cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k x = 0 ∧
          fderiv ℝ (cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k) x = 0) ∧
        (∀ x, cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l x =
          ∑ k' : Fin (symDim n),
            (cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k' x) ^ 2 • rankOneMat (ξ k')) ∧
        (∀ x, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k) x‖ ≤
          C_a * δ₁ ^ (1 / 2 : ℝ) * l⁻¹ ^ m)) := by
  classical
  obtain ⟨σstar, cstar, Cstar, ξ, d, hσstar0, hσstar_half, hcstar0, hcstar_lt, hξ_norm,
    hd_smooth, hdecomp⟩ := exists_local_rankOne_decomp hn
  choose C_d hC_d_ge hC_d_bd using fun k : Fin (symDim n) ↦
    exists_comp_iteratedFDeriv_bounds_on_closedBall
      (E₀ := toEntryFun (1 : Matrix (Fin n) (Fin n) ℝ)) ((hd_smooth k).of_le (by simp))
      hσstar0.le
  have hN_pos := symDim_pos hn
  let C_comp : ℝ := Finset.univ.sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ C_d
  have hC_d_le : ∀ k, C_d k ≤ C_comp := fun k ↦ Finset.le_sup' C_d (Finset.mem_univ k)
  let B_F : ℝ := 768 * cInv n * bumpCm n ^ 2 * (bumpCm n + bumpCcomm n)
  let B_d : ℝ := max Cstar (C_comp * (B_F + B_F ^ 2 + B_F ^ 3))
  let C_a : ℝ := 16 * cSqrt n * bumpCm n * B_d
  have hBF_nn : 0 ≤ B_F := by
    have := zero_le_one.trans (cInv_spec n).1; have := one_le_bumpCm n
    have := bumpCcomm_nonneg n; positivity
  have hCstar_pos : 0 < Cstar := hcstar0.trans hcstar_lt
  have hBd_ge_C : Cstar ≤ B_d := le_max_left _ _
  have hCa_pos : 0 < C_a := by
    have := one_le_bumpCm n; have := (cSqrt_spec n).1; positivity
  refine ⟨σstar, Cstar, C_a, ξ, d, hσstar0, hσstar_half, hCstar_pos, hCa_pos, hξ_norm, hd_smooth,
    fun D hD hball ↦ ⟨fun k ↦ ⟨hcstar0.trans_le ((hdecomp D hD hball).1 k).1,
      ((hdecomp D hD hball).1 k).2⟩, (hdecomp D hD hball).2⟩, ?_⟩
  intro Ω ψ vb Vq Wq σ C_l δ₁ δ₂ mu0 l Mψ Mb K C_cut hd hs hσ_le hmu0_l hC_l
  obtain ⟨htψ₁_cd, hs₁_lo, hs₁_s⟩ := cutoffStep_s1_props hd hs
  have htD_cd := contDiff_cTildeD hd hs
  rcases hs.hpar with ⟨hσ0, hσ6, hδ₁, _, hδ₂, hδ₂_le, _, hl, _, _, _, _⟩
  have hMψ0 : 0 < Mψ := by linarith only [hd.hMψ]
  have h1_lt : (9 / 8 : ℝ) * δ₁ < (5 / 4 : ℝ) * δ₁ := by linarith only [hδ₁]
  have h1_ba : (5 / 4 : ℝ) * δ₁ - (9 / 8 : ℝ) * δ₁ ≤ 2 * ((9 / 8 : ℝ) * δ₁) := by
    linarith only [hδ₁]
  have h2_lt : (3 / 2 : ℝ) * δ₂ < 2 * δ₂ := by linarith only [hδ₂]
  have h2_ba : 2 * δ₂ - (3 / 2 : ℝ) * δ₂ ≤ 2 * ((3 / 2 : ℝ) * δ₂) := by linarith only [hδ₂]
  have hδ2_le1 : δ₂ ≤ δ₁ / 6 :=
    hδ₂_le.trans (mul_le_mul_of_nonneg_right hσ6 hδ₁.le |>.trans_eq (by ring))
  have hs₁_cd : ContDiff ℝ ∞ (fun y ↦ mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ)) y - δ₂) :=
    htψ₁_cd.sub contDiff_const
  let tildeψ₁ := mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ))
  let s₁ := fun y ↦ tildeψ₁ y - δ₂
  let M₁ := fun y ↦ (s₁ y)⁻¹ • cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l y
  let η := cEta Ω ψ δ₁ Mψ; let η₂ := cEta2 Ω ψ δ₂ Mψ
  let U₁ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | δ₁ < ψ x}
  let U₂ : Set (EuclideanSpace ℝ (Fin n)) := ({x ∈ Ω | (17 / 16 : ℝ) * δ₁ ≤ ψ x})ᶜ
  have hU₁_open : IsOpen U₁ := hd.hψd.continuousOn.isOpen_inter_preimage hd.hΩ isOpen_Ioi
  have hU₂_open : IsOpen U₂ := (isClosed_inter_preimage_Ici hd.hΩ hd.hψc hd.hbdry
    (by positivity)).isOpen_compl
  have hcov : U₁ ∪ U₂ = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ Ω ∧ δ₁ < ψ x
    · exact Or.inl hx
    · exact Or.inr fun hmem ↦ hx ⟨hmem.1, by linarith only [hmem.2, hδ₁]⟩
  let a₁ : Fin (symDim n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k y ↦ Real.sqrt (s₁ y) * d k (toEntryFun (M₁ y))
  let a₂ : Fin (symDim n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k y ↦ η₂ y * Real.sqrt (max 0 (s₁ y)) * d k (toEntryFun 1)
  have ha₁_cd : ∀ k x, x ∈ U₁ → ContDiffAt ℝ ∞ (a₁ k) x := fun k x hx ↦ by
    have hs1_pos : 0 < s₁ x := lt_of_lt_of_le (by positivity) (hs₁_lo hx.1 hx.2)
    have hM1_cd : ContDiffAt ℝ ∞ (fun y ↦ toEntryFun (M₁ y)) x :=
      contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
        (hs₁_cd.contDiffAt.inv hs1_pos.ne').mul (htD_cd i j).contDiffAt
    exact (hs₁_cd.contDiffAt.sqrt hs1_pos.ne').mul ((hd_smooth k).contDiffAt.comp x hM1_cd)
  have hη₂_cd := contDiff_levelSetCutoff hd.hΩ hd.hψd hMψ0 (by positivity) h2_lt
  have ha₂_cd : ∀ k, ContDiff ℝ ∞ (a₂ k) := fun k ↦ contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ Ω ∧ (5 / 4 : ℝ) * δ₂ < ψ x
    · have hU_op : IsOpen {y ∈ Ω | (5 / 4 : ℝ) * δ₂ < ψ y} :=
        hd.hψd.continuousOn.isOpen_inter_preimage hd.hΩ isOpen_Ioi
      have hs1_pos : 0 < s₁ x := lt_of_lt_of_le (by positivity) (hs₁_s hx.1 hx.2).1
      have hev : a₂ k =ᶠ[𝓝 x] fun y ↦ η₂ y * Real.sqrt (s₁ y) * d k (toEntryFun 1) :=
        Filter.eventually_of_mem (hU_op.mem_nhds hx) fun y hy ↦ by
          have hy_nn : 0 ≤ s₁ y := le_trans (by positivity) (hs₁_s hy.1 hy.2).1
          simp only [a₂, max_eq_right hy_nn]
      exact ((hη₂_cd.contDiffAt.mul (hs₁_cd.contDiffAt.sqrt hs1_pos.ne')).mul
        contDiffAt_const).congr_of_eventuallyEq hev
    · have hx_lt : x ∉ Ω ∨ ψ x < (3 / 2 : ℝ) * δ₂ :=
        if hxΩ : x ∈ Ω then Or.inr (by push Not at hx; linarith only [hx hxΩ, hδ₂]) else Or.inl hxΩ
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((levelSetCutoff_eq_zero_eventually_of_lt (a := (3 / 2 : ℝ) * δ₂) (b := 2 * δ₂)
          hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
          (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h2_lt hx_lt).mono
          fun y hy ↦ by
            dsimp only [a₂, η₂]; rw [cEta2_apply, hy, Pi.zero_apply, zero_mul, zero_mul])
  have hagree : ∀ k x, x ∈ U₁ → x ∈ U₂ → a₁ k x = a₂ k x := fun k x hx1 hx2 ↦ by
    have hxlt : ψ x < (17 / 16 : ℝ) * δ₁ := by by_contra! hle; exact hx2 ⟨hx1.1, hle⟩
    have hs1_pos : 0 < s₁ x := lt_of_lt_of_le (by positivity) (hs₁_lo hx1.1 hx1.2)
    have hη0 : η x = 0 := levelSetCutoff_eq_zero_of_le (a := (9 / 8 : ℝ) * δ₁)
      (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
      (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt (Or.inr (by linarith only [hxlt, hδ₁]))
    have hη2_1 : η₂ x = 1 := levelSetCutoff_eq_one_of_ge (a := (3 / 2 : ℝ) * δ₂)
      (b := 2 * δ₂) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
      (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h2_lt hx1.1
      (by linarith only [hx1.2, hδ2_le1, hδ₁])
    have hM1_eq : M₁ x = 1 := by
      dsimp only [M₁]
      rw [cTildeD_apply, show cEta Ω ψ δ₁ Mψ x = η x from rfl,
        show cEta2 Ω ψ δ₂ Mψ x = η₂ x from rfl, hη0, hη2_1]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero,
        one_pow, mul_one, one_mul, zero_add]
      change (s₁ x)⁻¹ • (s₁ x • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1
      rw [smul_smul, inv_mul_cancel₀ hs1_pos.ne', one_smul]
    dsimp only [a₁, a₂]; rw [hη2_1, one_mul, max_eq_right hs1_pos.le, hM1_eq]
  have hcAmp_U1 : ∀ k y, y ∈ U₁ → cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k y = a₁ k y := fun k y hy ↦ by
    dsimp only [cAmp]; split_ifs with h
    · rfl
    · exact False.elim (h hy)
  have hcAmp_nU1 : ∀ k y, y ∉ U₁ → cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k y = a₂ k y := fun k y hy ↦ by
    dsimp only [cAmp]; split_ifs with h
    · exact False.elim (hy h)
    · rfl
  have hcAmp_U2 : ∀ k y, y ∈ U₂ → cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k y = a₂ k y := fun k y hy ↦
    if h1 : y ∈ U₁ then (hcAmp_U1 k y h1).trans (hagree k y h1 hy) else hcAmp_nU1 k y h1
  have ha_cd : ∀ k, ContDiff ℝ ∞ (cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k) := fun k ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ by
      rcases (hcov ▸ Set.mem_univ x : x ∈ U₁ ∪ U₂) with hx1 | hx2
      · exact (ha₁_cd k x hx1).congr_of_eventuallyEq (Filter.eventually_of_mem
          (hU₁_open.mem_nhds hx1) fun y hy ↦ hcAmp_U1 k y hy)
      · exact (ha₂_cd k).contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem
          (hU₂_open.mem_nhds hx2) fun y hy ↦ hcAmp_U2 k y hy)
  have h1_symm := hdecomp 1 Matrix.isSymm_one fun i j ↦ by
    simp only [Matrix.one_apply]; split_ifs <;> simp [hσstar0.le]
  have hzero_on : ∀ k x, (x ∉ Ω ∨ ψ x ≤ (3 / 2 : ℝ) * δ₂) →
      cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k x = 0 := fun k x hx ↦ by
    have hnot : x ∉ U₁ := fun ⟨hxΩ, hx1⟩ ↦
      hx.elim (fun h ↦ h hxΩ) (fun h ↦ by linarith only [h, hx1, hδ2_le1, hδ₁])
    have hη2_0 : η₂ x = 0 := levelSetCutoff_eq_zero_of_le (a := (3 / 2 : ℝ) * δ₂)
      (b := 2 * δ₂) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
      (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h2_lt hx
    rw [hcAmp_nU1 k x hnot]; dsimp only [a₂]; rw [hη2_0, zero_mul, zero_mul]
  have hzero_fderiv : ∀ k x, (x ∈ Ω ∧ ψ x ≤ (3 / 2 : ℝ) * δ₂) →
      cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k x = 0 ∧
      fderiv ℝ (cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k) x = 0 := fun k x hx ↦ by
    refine ⟨hzero_on k x (Or.inr hx.2), ?_⟩
    have hxU2 : x ∈ U₂ := fun hm ↦ by linarith only [hm.2, hx.2, hδ2_le1, hδ₁]
    have hev : cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k =ᶠ[𝓝 x] a₂ k :=
      Filter.eventually_of_mem (hU₂_open.mem_nhds hxU2) fun y hy ↦ hcAmp_U2 k y hy
    rw [hev.fderiv_eq]
    by_cases h54 : ψ x ≤ (5 / 4 : ℝ) * δ₂
    · have hev0 : a₂ k =ᶠ[𝓝 x] 0 :=
        (levelSetCutoff_eq_zero_eventually_of_lt (a := (3 / 2 : ℝ) * δ₂) (b := 2 * δ₂)
          hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
          (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h2_lt
          (Or.inr (by linarith only [h54, hδ₂]))).mono
          fun y hy ↦ by
            dsimp only [a₂, η₂]; rw [cEta2_apply, hy, Pi.zero_apply, zero_mul, zero_mul]
      rw [hev0.fderiv_eq, show (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ 0 from rfl,
        fderiv_const_apply]
    · push Not at h54
      have hU_op : IsOpen {y ∈ Ω | (5 / 4 : ℝ) * δ₂ < ψ y} :=
        hd.hψd.continuousOn.isOpen_inter_preimage hd.hΩ isOpen_Ioi
      have hs1_pos : 0 < s₁ x := lt_of_lt_of_le (by positivity) (hs₁_s hx.1 h54).1
      have hev2 : a₂ k =ᶠ[𝓝 x] fun y ↦ η₂ y * (Real.sqrt (s₁ y) * d k (toEntryFun 1)) :=
        Filter.eventually_of_mem (hU_op.mem_nhds ⟨hx.1, h54⟩) fun y hy ↦ by
          dsimp only [a₂]; rw [max_eq_right (le_trans (by positivity) (hs₁_s hy.1 hy.2).1)]; ring
      have hη2_0 : η₂ x = 0 := levelSetCutoff_eq_zero_of_le (a := (3 / 2 : ℝ) * δ₂)
        (b := 2 * δ₂) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h2_lt (Or.inr hx.2)
      have hdη0 : fderiv ℝ η₂ x = 0 := fderiv_eq_zero_of_nonneg_eq_zero
        (levelSetCutoff_nonneg (a := (3 / 2 : ℝ) * δ₂) (b := 2 * δ₂) Ω ψ hMψ0
          (by positivity) h2_lt) hη2_0
      have hη₂_d : DifferentiableAt ℝ η₂ x := (hη₂_cd.differentiable (by simp) x)
      have hsq_d : DifferentiableAt ℝ (fun y ↦ Real.sqrt (s₁ y) * d k (toEntryFun 1)) x :=
        ((hs₁_cd.contDiffAt.sqrt hs1_pos.ne').differentiableAt (by simp)).mul_const _
      rw [hev2.fderiv_eq, fderiv_fun_mul hη₂_d hsq_d, hη2_0, hdη0, zero_smul, smul_zero, add_zero]
  have htildeD_eq : ∀ x, cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l x = ∑ k' : Fin (symDim n),
      (cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k' x) ^ 2 • rankOneMat (ξ k') := fun x ↦ by
    by_cases hx1 : x ∈ U₁
    · obtain ⟨hs1_l, hSymm, hM1_b, _⟩ := cutoffStep_U1_F_bounds hd hs hσ_le hmu0_l hC_l hx1.1 hx1.2
      have hdec := (hdecomp (M₁ x) hSymm hM1_b).2
      have hs1_pos : 0 < s₁ x := by linarith only [hs1_l, hδ₁]
      calc cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l x
          = s₁ x • M₁ x := by dsimp [M₁]; rw [smul_smul, mul_inv_cancel₀ hs1_pos.ne', one_smul]
        _ = ∑ k', (s₁ x * (d k' (toEntryFun (M₁ x))) ^ 2) • rankOneMat (ξ k') := by
            conv_lhs => rw [hdec, Finset.smul_sum]
            exact Finset.sum_congr rfl fun k' _ ↦ by rw [smul_smul]
        _ = _ := Finset.sum_congr rfl fun k' _ ↦ by
            congr 1; rw [hcAmp_U1 k' x hx1]; dsimp [a₁]
            rw [mul_pow, Real.sq_sqrt hs1_pos.le]
    · have hη0 : η x = 0 := levelSetCutoff_eq_zero_of_le (a := (9 / 8 : ℝ) * δ₁)
        (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt
        (if hΩ : x ∈ Ω then Or.inr (by
          have hle := not_lt.mp fun hgt ↦ hx1 ⟨hΩ, hgt⟩; linarith only [hle, hδ₁]) else Or.inl hΩ)
      have hLHS : cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l x = (η₂ x ^ 2 * s₁ x) • 1 := by
        rw [cTildeD_apply, show cEta Ω ψ δ₁ Mψ x = η x from rfl,
          show cEta2 Ω ψ δ₂ Mψ x = η₂ x from rfl, hη0]; simp [s₁, tildeψ₁]
      by_cases hη2_z : x ∈ Ω ∧ (3 / 2 : ℝ) * δ₂ < ψ x
      · obtain ⟨hxΩ, hxgt⟩ := hη2_z
        have hx54 : (5 / 4 : ℝ) * δ₂ < ψ x := by linarith only [hxgt, hδ₂]
        have hs1_pos : 0 < s₁ x := lt_of_lt_of_le (by positivity) (hs₁_s hxΩ hx54).1
        rw [hLHS]; conv_lhs => rw [h1_symm.2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [smul_smul]; congr 1; rw [hcAmp_nU1 k' x hx1]; dsimp [a₂]
        rw [max_eq_right hs1_pos.le, mul_pow, mul_pow, Real.sq_sqrt hs1_pos.le]
      · have hη2_0 : η₂ x = 0 := levelSetCutoff_eq_zero_of_le (a := (3 / 2 : ℝ) * δ₂)
          (b := 2 * δ₂) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
          (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h2_lt
          (if hΩ : x ∈ Ω then Or.inr (not_lt.mp fun hgt ↦ hη2_z ⟨hΩ, hgt⟩) else Or.inl hΩ)
        rw [hLHS, hη2_0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, zero_smul]
        symm; exact Finset.sum_eq_zero fun k' _ ↦ by
          rw [hcAmp_nU1 k' x hx1]; dsimp [a₂]; rw [hη2_0]; simp
  refine fun k ↦ ⟨ha_cd k, hzero_on k, hzero_fderiv k, htildeD_eq, fun x m hm3 ↦ ?_⟩
  have hCa_nn := hCa_pos.le
  by_cases hx1 : x ∈ U₁
  · obtain ⟨hs1_low, hSymm, hM1_b, hM1_d⟩ :=
      cutoffStep_U1_F_bounds hd hs hσ_le hmu0_l hC_l hx1.1 hx1.2
    have hsqrt_b : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y ↦ Real.sqrt (s₁ y)) x‖ ≤
        2 * cSqrt n * δ₁ ^ (1 / 2 : ℝ) * l⁻¹ ^ j :=
      (hs₁_s hx1.1 (by linarith only [hx1.2, hδ2_le1, hδ₁])).2.2.2
    have hd_comp_b : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y ↦ d k (toEntryFun (M₁ y))) x‖ ≤
        B_d * l⁻¹ ^ j := fun j hj3 ↦ by
      have hF_mem : toEntryFun (M₁ x) ∈ Metric.closedBall (toEntryFun 1) σstar := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hσstar0.le]; intro i
        rw [pi_norm_le_iff_of_nonneg hσstar0.le]; intro j'
        simpa only [Pi.sub_apply, toEntryFun_apply, Real.norm_eq_abs] using hM1_b i j'
      have hs1_pos : 0 < s₁ x := by linarith only [hs1_low, hδ₁]
      have hM1_cd : ContDiffAt ℝ 3 (fun y ↦ toEntryFun (M₁ y)) x :=
        contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j' ↦
          ((hs₁_cd.contDiffAt.inv hs1_pos.ne').mul (htD_cd i j').contDiffAt).of_le (by simp)
      have hbd := hC_d_bd k (fun y ↦ toEntryFun (M₁ y)) x hM1_cd hF_mem
        (B_F * l⁻¹) (B_F * l⁻¹ ^ 2) (B_F * l⁻¹ ^ 3) (by positivity) (by positivity) (by positivity)
        (by simpa only [norm_iteratedFDeriv_one, pow_one] using hM1_d 1 le_rfl (by decide))
        (hM1_d 2 (by decide) (by decide)) (hM1_d 3 (by decide) le_rfl)
      have hstep : ∀ T : ℝ, 0 ≤ T → T ≤ B_F + B_F ^ 2 + B_F ^ 3 →
          C_d k * T * l⁻¹ ^ j ≤ B_d * l⁻¹ ^ j := fun T hT0 hT ↦
        mul_le_mul_of_nonneg_right ((mul_le_mul (hC_d_le k) hT hT0
          (zero_le_one.trans ((hC_d_ge k).trans (hC_d_le k)))).trans (le_max_right _ _))
          (by positivity)
      interval_cases j
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one]
        have hk := (hdecomp (M₁ x) hSymm hM1_b).1 k
        rw [abs_of_pos (hcstar0.trans_le hk.1)]
        exact hk.2.trans hBd_ge_C
      · rw [norm_iteratedFDeriv_one, pow_one]
        have h1 : B_F ≤ B_F + B_F ^ 2 + B_F ^ 3 := by
          have := sq_nonneg B_F; have := pow_nonneg hBF_nn 3; linarith only [this, ‹0 ≤ B_F ^ 2›]
        have hstep1 := hstep B_F hBF_nn h1
        rw [pow_one] at hstep1
        exact (hbd.1.trans_eq (by ring)).trans hstep1
      · have h2 : B_F + B_F ^ 2 ≤ B_F + B_F ^ 2 + B_F ^ 3 := by
          have := pow_nonneg hBF_nn 3; linarith only [this]
        exact (hbd.2.1.trans_eq (by ring :
          C_d k * (B_F * l⁻¹ ^ 2 + (B_F * l⁻¹) ^ 2) = C_d k * (B_F + B_F ^ 2) * l⁻¹ ^ 2)).trans
          (hstep (B_F + B_F ^ 2) (by positivity) h2)
      · exact (hbd.2.2.trans_eq (by ring :
          C_d k * (B_F * l⁻¹ ^ 3 + B_F * l⁻¹ ^ 2 * (B_F * l⁻¹) + (B_F * l⁻¹) ^ 3) =
            C_d k * (B_F + B_F ^ 2 + B_F ^ 3) * l⁻¹ ^ 3)).trans
          (hstep (B_F + B_F ^ 2 + B_F ^ 3) (by positivity) le_rfl)
    have hs1_pos : 0 < s₁ x := by linarith only [hs1_low, hδ₁]
    have hM1_cd3 : ContDiffAt ℝ 3 (fun y ↦ toEntryFun (M₁ y)) x :=
      contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j' ↦
        ((hs₁_cd.contDiffAt.inv hs1_pos.ne').mul (htD_cd i j').contDiffAt).of_le (by simp)
    have hprod := norm_iteratedFDeriv_mul_rpow_all_le (C₁ := 2 * cSqrt n * δ₁ ^ (1 / 2 : ℝ))
      (C₂ := B_d) (by have := (cSqrt_spec n).1; positivity) (hCstar_pos.le.trans hBd_ge_C)
      (inv_nonneg.mpr hl.le) ((hs₁_cd.contDiffAt.sqrt hs1_pos.ne').of_le (by simp))
      ((hd_smooth k).contDiffAt.of_le (by simp) |>.comp x hM1_cd3) hsqrt_b hd_comp_b m hm3
    have hev_a1 : cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k =ᶠ[𝓝 x] a₁ k :=
      Filter.eventually_of_mem (hU₁_open.mem_nhds hx1) fun y hy ↦ hcAmp_U1 k y hy
    rw [(hev_a1.iteratedFDeriv ℝ m).eq_of_nhds]
    exact hprod.trans (mul_le_mul_of_nonneg_right (by
      have hcm := one_le_bumpCm n; have := (cSqrt_spec n).1
      have hbd0 := hCstar_pos.le.trans hBd_ge_C
      calc 8 * (2 * cSqrt n * δ₁ ^ (1 / 2 : ℝ)) * B_d = 16 * cSqrt n * 1 * B_d * δ₁ ^ (1 / 2 : ℝ) :=
            by ring
        _ ≤ 16 * cSqrt n * bumpCm n * B_d * δ₁ ^ (1 / 2 : ℝ) := by gcongr) (by positivity))
  · by_cases h54 : x ∈ Ω ∧ (5 / 4 : ℝ) * δ₂ < ψ x
    · have hxU2 : x ∈ U₂ := fun hm ↦ hx1 ⟨hm.1, by linarith only [hm.2, hδ₁]⟩
      have hev1 : cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k =ᶠ[𝓝 x] a₂ k :=
        Filter.eventually_of_mem (hU₂_open.mem_nhds hxU2) fun y hy ↦ hcAmp_U2 k y hy
      have hU_op : IsOpen {y ∈ Ω | (5 / 4 : ℝ) * δ₂ < ψ y} :=
        hd.hψd.continuousOn.isOpen_inter_preimage hd.hΩ isOpen_Ioi
      have hs1_pos : 0 < s₁ x := lt_of_lt_of_le (by positivity) (hs₁_s h54.1 h54.2).1
      have hev2 : a₂ k =ᶠ[𝓝 x] fun y ↦ (η₂ y * d k (toEntryFun 1)) * Real.sqrt (s₁ y) :=
        Filter.eventually_of_mem (hU_op.mem_nhds h54) fun y hy ↦ by
          dsimp only [a₂]; rw [max_eq_right (le_trans (by positivity) (hs₁_s hy.1 hy.2).1)]; ring
      rw [((hev1.trans hev2).iteratedFDeriv ℝ m).eq_of_nhds]
      have hinv_le : 4 * Mψ / (2 * δ₂ - (3 / 2 : ℝ) * δ₂) ≤ l⁻¹ := by
        rw [show 4 * Mψ / (2 * δ₂ - (3 / 2 : ℝ) * δ₂) = 8 * Mψ / δ₂ by ring]
        exact (div_le_div_of_nonneg_right
          (by linarith only [(hcut_32 hd hs).1, hd.hMψ]) hδ₂.le).trans
          ((inv_div δ₂ C_cut) ▸ inv_anti₀ hl hs.hcut.1)
      have hη₂_b : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y ↦ η₂ y * d k (toEntryFun 1)) x‖ ≤
          bumpCm n * Cstar * l⁻¹ ^ j := fun j hj3 ↦ by
        have hη₂_cd' : ContDiff ℝ ∞ η₂ := hη₂_cd
        rw [show (fun y ↦ η₂ y * d k (toEntryFun 1)) = fun y ↦ d k (toEntryFun 1) • η₂ y from
            funext fun _ ↦ mul_comm _ _,
          iteratedFDeriv_const_smul_apply' (hη₂_cd'.contDiffAt.of_le (by simp)),
          norm_smul, Real.norm_eq_abs, abs_of_pos (hcstar0.trans_le (h1_symm.1 k).1)]
        have h2 := (levelSetCutoff_rpow_sq_le hd.hΩ hd.hψd hMψ0 (by positivity)
          h2_lt h2_ba hinv_le (by positivity) x j hj3).1
        exact (mul_le_mul ((h1_symm.1 k).2) h2 (norm_nonneg _) hCstar_pos.le).trans_eq (by ring)
      have hprod := norm_iteratedFDeriv_mul_rpow_all_le (C₁ := bumpCm n * Cstar)
        (C₂ := 2 * cSqrt n * δ₁ ^ (1 / 2 : ℝ)) (by have := one_le_bumpCm n; positivity)
        (by have := (cSqrt_spec n).1; positivity) (inv_nonneg.mpr hl.le)
        ((hη₂_cd.mul contDiff_const).contDiffAt.of_le (by simp))
        ((hs₁_cd.contDiffAt.sqrt hs1_pos.ne').of_le (by simp)) hη₂_b
        (hs₁_s h54.1 h54.2).2.2.2 m hm3
      exact hprod.trans (mul_le_mul_of_nonneg_right (by
        have := one_le_bumpCm n; have := (cSqrt_spec n).1
        have hAlg : 8 * (bumpCm n * Cstar) * (2 * cSqrt n * δ₁ ^ (1 / 2 : ℝ)) =
            16 * cSqrt n * bumpCm n * Cstar * δ₁ ^ (1 / 2 : ℝ) := by ring
        rw [hAlg]; dsimp only [C_a]; gcongr) (by positivity))
    · have hx_lt : x ∉ Ω ∨ ψ x < (3 / 2 : ℝ) * δ₂ :=
        if hxΩ : x ∈ Ω then Or.inr (by push Not at h54; linarith only [h54 hxΩ, hδ₂])
        else Or.inl hxΩ
      have hxU2 : x ∈ U₂ := fun hm ↦ hx1 ⟨hm.1, by linarith only [hm.2, hδ₁]⟩
      have hev1 : cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d k =ᶠ[𝓝 x] a₂ k :=
        Filter.eventually_of_mem (hU₂_open.mem_nhds hxU2) fun y hy ↦ hcAmp_U2 k y hy
      have hev2 : a₂ k =ᶠ[𝓝 x] 0 :=
        (levelSetCutoff_eq_zero_eventually_of_lt (a := (3 / 2 : ℝ) * δ₂) (b := 2 * δ₂)
          hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
          (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h2_lt hx_lt).mono
          fun y hy ↦ by
            dsimp only [a₂, η₂]; rw [cEta2_apply, hy, Pi.zero_apply, zero_mul, zero_mul]
      rw [((hev1.trans hev2).iteratedFDeriv ℝ m).eq_of_nhds,
        show (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ 0 from rfl]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_zero, pow_zero, mul_one]; positivity
      · rw [iteratedFDeriv_const_of_ne hm0.ne', Pi.zero_apply, norm_zero]; positivity

end PatchedAmplitude

section BasePairAndDeficit

/-- Regularity, `closure Ω` continuity, boundary preservation, and interior `C^0`–`C^3` bounds for
`(cV0, cW0)`. -/
lemma cVW0_reg_and_bounds {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut) :
    let v₀ := cV0 Ω ψ Vq δ₁ Mψ l
    let w₀ := cW0 Ω ψ Wq δ₁ Mψ l
    let C_v0 := 2 + bumpCm n + 80 * bumpCm n ^ 2
    ContinuousOn v₀ (closure Ω) ∧ ContDiffOn ℝ ∞ v₀ Ω ∧
    ContinuousOn w₀ (closure Ω) ∧ ContDiffOn ℝ ∞ w₀ Ω ∧
    (∀ z ∈ frontier Ω, v₀ z = vb z ∧ w₀ z = 0) ∧
    (∀ x ∈ Ω, ψ x ≤ (5 / 4 : ℝ) * δ₂ → v₀ =ᶠ[𝓝 x] Vq ∧ w₀ =ᶠ[𝓝 x] Wq) ∧
    (∀ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₂ → v₀ =ᶠ[𝓝 x] vb ∧ w₀ =ᶠ[𝓝 x] 0) ∧
    (∀ x ∈ Ω, (5 / 4 : ℝ) * δ₂ < ψ x →
      |v₀ x - Vq x| ≤ δ₁ ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ v₀ y - Vq y) x‖ ≤ 2 * δ₁ ^ (1 / 2 : ℝ) ∧
      ‖w₀ x - Wq x‖ ≤ δ₁ ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ w₀ y - Wq y) x‖ ≤ δ₁ ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ v₀ x‖ ≤ Real.sqrt K + 2 ∧
      ‖iteratedFDeriv ℝ 2 v₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * mu0 ∧
      ‖iteratedFDeriv ℝ 3 v₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * (mu0 * l⁻¹ + mu0 ^ 2) ∧
      ‖iteratedFDeriv ℝ 2 w₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * mu0) := by
  intro v₀ w₀ C_v0
  classical
  have lf := locInt_cutoff_fields hd hs
  rcases hs.hpar with ⟨hσ0, hσ6, hδ₁, hδ₁_σ, hδ₂, hδ₂_le, hmu0, hl, hl_1, hmu0_l, h1_dmu, hK0⟩
  have hMψ0 : 0 < Mψ := by linarith only [hd.hMψ]
  have hMb0 : 0 < Mb := by linarith only [hd.hMb]
  have hCm1 := one_le_bumpCm n
  have h1_lt : (9 / 8 : ℝ) * δ₁ < (5 / 4 : ℝ) * δ₁ := by linarith only [hδ₁]
  have h1_ba : (5 / 4 : ℝ) * δ₁ - (9 / 8 : ℝ) * δ₁ ≤ 2 * ((9 / 8 : ℝ) * δ₁) := by
    linarith only [hδ₁]
  have hδ₂_le1 : δ₂ ≤ δ₁ / 6 :=
    hδ₂_le.trans (mul_le_mul_of_nonneg_right hσ6 hδ₁.le |>.trans_eq (by ring))
  have hCv0_ge1 : 1 ≤ C_v0 := by dsimp only [C_v0]; nlinarith only [hCm1]
  have hCv0_nn : 0 ≤ C_v0 := zero_le_one.trans hCv0_ge1
  have htv_cd := contDiff_mollifyScalar hl lf.tv
  have htw_cd := contDiff_mollifyVec hl lf.tw
  have hη_cd := contDiff_levelSetCutoff hd.hΩ hd.hψd hMψ0 (by positivity) h1_lt
  have hvb_cd : ContDiffOn ℝ ∞ vb Ω := hd.hvbh.analyticOnNhd.contDiffOn_of_completeSpace
  have hW1 : IsOpen {x ∈ Ω | (5 / 4 : ℝ) * δ₁ < ψ x} :=
    hd.hψd.continuousOn.isOpen_inter_preimage hd.hΩ isOpen_Ioi
  have hW2 : IsOpen {x ∈ Ω | ψ x < (3 / 2 : ℝ) * δ₁} :=
    hd.hψd.continuousOn.isOpen_inter_preimage hd.hΩ isOpen_Iio
  have hv₀_cd : ContDiffOn ℝ ∞ v₀ Ω := contDiffOn_of_open_union hW1 hW2
    (f₁ := mollifyScalar l (Ω.indicator Vq))
    (f₂ := fun y ↦ cEta Ω ψ δ₁ Mψ y ^ 2 * mollifyScalar l (Ω.indicator Vq) y +
      (1 - cEta Ω ψ δ₁ Mψ y ^ 2) * vb y)
    (fun x hx ↦ (lt_or_ge ((5 / 4 : ℝ) * δ₁) (ψ x)).elim (fun h ↦ Or.inl ⟨hx, h⟩)
      (fun h ↦ Or.inr ⟨hx, by linarith only [h, hδ₁]⟩))
    (fun x hx ↦ by
      have h1 := levelSetCutoff_eq_one_of_ge (a := (9 / 8 : ℝ) * δ₁) (b := (5 / 4 : ℝ) * δ₁)
        hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0 (fun z hz ↦ (hd.hψb z hz).2)
        (by positivity) h1_lt hx.1 hx.2.le
      dsimp only [v₀]; rw [cV0_apply, show cEta Ω ψ δ₁ Mψ x = 1 from h1]; ring)
    (fun x hx ↦ by dsimp only [v₀]; rw [cV0_apply, (hs.hlo x hx.1 hx.2.le).1])
    (htv_cd.contDiffOn.mono (subset_univ _))
    ((((hη_cd.pow 2).contDiffOn.mono (subset_univ _)).mul
        (htv_cd.contDiffOn.mono (subset_univ _))).add
      ((contDiffOn_const.sub ((hη_cd.pow 2).contDiffOn.mono (subset_univ _))).mul
        (hvb_cd.mono fun _ h ↦ h.1)))
  have hw₀_cd : ContDiffOn ℝ ∞ w₀ Ω := contDiffOn_of_open_union hW1 hW2
    (f₁ := mollifyVec l (Ω.indicator Wq))
    (f₂ := fun y ↦ cEta Ω ψ δ₁ Mψ y ^ 2 • mollifyVec l (Ω.indicator Wq) y)
    (fun x hx ↦ (lt_or_ge ((5 / 4 : ℝ) * δ₁) (ψ x)).elim (fun h ↦ Or.inl ⟨hx, h⟩)
      (fun h ↦ Or.inr ⟨hx, by linarith only [h, hδ₁]⟩))
    (fun x hx ↦ by
      have h1 := levelSetCutoff_eq_one_of_ge (a := (9 / 8 : ℝ) * δ₁) (b := (5 / 4 : ℝ) * δ₁)
        hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0 (fun z hz ↦ (hd.hψb z hz).2)
        (by positivity) h1_lt hx.1 hx.2.le
      dsimp only [w₀]; rw [cW0_apply, show cEta Ω ψ δ₁ Mψ x = 1 from h1]
      simp only [one_pow, one_smul, sub_self, zero_smul, add_zero])
    (fun x hx ↦ by
      dsimp only [w₀]; rw [cW0_apply, (hs.hlo x hx.1 hx.2.le).2.1, smul_zero, add_zero])
    (htw_cd.contDiffOn.mono (subset_univ _))
    (((hη_cd.pow 2).contDiffOn.mono (subset_univ _)).smul
      (htw_cd.contDiffOn.mono (subset_univ _)))
  have hnot_eq : ∀ z, z ∉ Ω → v₀ =ᶠ[𝓝 z] Vq ∧ w₀ =ᶠ[𝓝 z] Wq := fun z hz ↦ by
    have hη0 := levelSetCutoff_eq_zero_eventually_of_lt (a := (9 / 8 : ℝ) * δ₁)
      (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
      (fun w hw ↦ (hd.hψb w hw).2) (by positivity) h1_lt (x := z) (Or.inl hz)
    refine ⟨hη0.mono fun y hy ↦ ?_, hη0.mono fun y hy ↦ ?_⟩
    · dsimp only [v₀]; rw [cV0_apply, show cEta Ω ψ δ₁ Mψ y = 0 from hy]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
        one_mul, zero_add]
    · dsimp only [w₀]; rw [cW0_apply, show cEta Ω ψ δ₁ Mψ y = 0 from hy]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero,
        one_smul, zero_add]
  have hv₀_c : ContinuousOn v₀ (closure Ω) := fun z hz ↦
    if hzΩ : z ∈ Ω then (hv₀_cd.continuousOn.continuousAt (hd.hΩ.mem_nhds hzΩ)).continuousWithinAt
    else (hs.hVq_c z hz).congr_of_eventuallyEq ((hnot_eq z hzΩ).1.filter_mono inf_le_left)
      (hnot_eq z hzΩ).1.self_of_nhds
  have hw₀_c : ContinuousOn w₀ (closure Ω) := fun z hz ↦
    if hzΩ : z ∈ Ω then (hw₀_cd.continuousOn.continuousAt (hd.hΩ.mem_nhds hzΩ)).continuousWithinAt
    else (hs.hWq_c z hz).congr_of_eventuallyEq ((hnot_eq z hzΩ).2.filter_mono inf_le_left)
      (hnot_eq z hzΩ).2.self_of_nhds
  have hbdry : ∀ z ∈ frontier Ω, v₀ z = vb z ∧ w₀ z = 0 := fun z hz ↦ by
    have hzΩ : z ∉ Ω := by simpa [hd.hΩ.interior_eq] using hz.2
    have heq := hnot_eq z hzΩ
    exact ⟨heq.1.self_of_nhds.trans (hs.hbd z hz).1, heq.2.self_of_nhds.trans (hs.hbd z hz).2⟩
  have hle_54 : ∀ x ∈ Ω, ψ x ≤ (5 / 4 : ℝ) * δ₂ → v₀ =ᶠ[𝓝 x] Vq ∧ w₀ =ᶠ[𝓝 x] Wq :=
    fun x _ hxle ↦ by
      have hx_lt : ψ x < (9 / 8 : ℝ) * δ₁ := by linarith only [hxle, hδ₂_le1, hδ₁]
      have hη0 := levelSetCutoff_eq_zero_eventually_of_lt (a := (9 / 8 : ℝ) * δ₁)
        (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt (x := x) (Or.inr hx_lt)
      refine ⟨hη0.mono fun y hy ↦ ?_, hη0.mono fun y hy ↦ ?_⟩
      · dsimp only [v₀]; rw [cV0_apply, show cEta Ω ψ δ₁ Mψ y = 0 from hy]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
          one_mul, zero_add]
      · dsimp only [w₀]; rw [cW0_apply, show cEta Ω ψ δ₁ Mψ y = 0 from hy]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero,
          one_smul, zero_add]
  have hle_32 : ∀ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₂ → v₀ =ᶠ[𝓝 x] vb ∧ w₀ =ᶠ[𝓝 x] 0 :=
    fun x hxΩ hxle ↦ by
      have hx_lt : ψ x < (9 / 8 : ℝ) * δ₁ := by linarith only [hxle, hδ₂_le1, hδ₁]
      have hη0 := levelSetCutoff_eq_zero_eventually_of_lt (a := (9 / 8 : ℝ) * δ₁)
        (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt (x := x) (Or.inr hx_lt)
      have hlo := Filter.eventually_of_mem (hW2.mem_nhds ⟨hxΩ, by linarith only [hx_lt, hδ₁]⟩)
        fun y hy ↦ hs.hlo y hy.1 hy.2.le
      refine ⟨(hη0.and hlo).mono fun y ⟨hy, hyl⟩ ↦ ?_,
        (hη0.and hlo).mono fun y ⟨hy, hyl⟩ ↦ ?_⟩
      · dsimp only [v₀]; rw [cV0_apply, show cEta Ω ψ δ₁ Mψ y = 0 from hy, hyl.1]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
          one_mul, zero_add]
      · dsimp only [w₀]; rw [cW0_apply, show cEta Ω ψ δ₁ Mψ y = 0 from hy, hyl.2.1]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero,
          one_smul, zero_add, Pi.zero_apply]
  refine ⟨hv₀_c, hv₀_cd, hw₀_c, hw₀_cd, hbdry, hle_54, hle_32, fun x hxΩ hx54 ↦ ?_⟩
  have hsq_nn : 0 ≤ δ₁ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hδ₁.le _
  have hdm_nn : 0 ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 := mul_nonneg hsq_nn hmu0.le
  have hml1 : δ₁ ^ (1 / 2 : ℝ) * mu0 * l ≤ δ₁ ^ (1 / 2 : ℝ) :=
    (mul_assoc _ _ _).trans_le (mul_le_of_le_one_right hsq_nn hmu0_l)
  have hml2 : δ₁ ^ (1 / 2 : ℝ) * mu0 * l ^ 2 ≤ δ₁ ^ (1 / 2 : ℝ) :=
    (by ring : δ₁ ^ (1 / 2 : ℝ) * mu0 * l ^ 2 = (δ₁ ^ (1 / 2 : ℝ) * mu0 * l) * l) ▸
      (mul_le_of_le_one_right (by positivity) hl_1).trans hml1
  by_cases hxhi : (5 / 4 : ℝ) * δ₁ < ψ x
  · have hl_δ1 : l < ((5 / 4 : ℝ) * δ₁) / Mψ := by
      have h32 : Mψ * l ≤ δ₂ / 32 := (mul_le_mul_of_nonneg_left (hs.hcut.1.trans
        (div_le_div_of_nonneg_left hδ₂.le (by positivity) (hcut_32 hd hs).1)) hMψ0.le).trans_eq
        (by field_simp)
      rw [lt_div_iff₀ hMψ0, mul_comm]; exact h32.trans_lt (by linarith only [hδ₁, hδ₂, hδ₂_le1])
    have hball := (ball_subset_psi_of_gt l hd hxΩ (by positivity) hxhi hl_δ1).1
    have hη_ev := levelSetCutoff_eq_one_eventually_of_gt (a := (9 / 8 : ℝ) * δ₁)
      (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
      (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt hxΩ hxhi
    have hv₀_ev : v₀ =ᶠ[𝓝 x] mollifyScalar l Vq :=
      (hη_ev.and (closedBall_eventually_subset_of_subset hd.hΩ hball)).mono fun y ⟨hy1, hyb⟩ ↦ by
        dsimp only [v₀]; rw [cV0_apply, show cEta Ω ψ δ₁ Mψ y = 1 from hy1]
        simpa using (mollifyScalar_indicator_eventuallyEq Vq hl hd.hΩ hyb).self_of_nhds
    have hw₀_ev : w₀ =ᶠ[𝓝 x] mollifyVec l Wq :=
      (hη_ev.and (closedBall_eventually_subset_of_subset hd.hΩ hball)).mono fun y ⟨hy1, hyb⟩ ↦ by
        dsimp only [w₀]; rw [cW0_apply, show cEta Ω ψ δ₁ Mψ y = 1 from hy1]
        simpa using (mollifyVec_indicator_eventuallyEq Wq hl hd.hΩ hyb).self_of_nhds
    have hv_d1 : ‖fderiv ℝ v₀ x‖ ≤ Real.sqrt K := by
      rw [hv₀_ev.fderiv_eq, ← norm_iteratedFDeriv_one]
      have h1 := norm_iteratedFDeriv_mollifyScalar_add_le 1 0 hl hd.hΩ hball
        (hs.hVq_d.of_le one_le_two) (fun z hz ↦ by
          rw [norm_iteratedFDeriv_one]; exact (hs.hVW1 z (hball hz)).2.1) (x := x)
      rw [Nat.add_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
        MeasureTheory.mollifierDerivConst_zero_of_nonneg MeasureTheory.normalizedRadialBump_nonneg
          MeasureTheory.integral_normalizedRadialBump, one_mul] at h1
      exact h1
    have hv_d2 : ‖iteratedFDeriv ℝ 2 v₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * mu0 := by
      rw [(hv₀_ev.iteratedFDeriv ℝ 2).eq_of_nhds]
      have h1 := norm_iteratedFDeriv_mollifyScalar_add_le 2 0 hl hd.hΩ hball hs.hVq_d
        (fun z hz ↦ (hs.hVW2 z (hball hz)).1) (x := x)
      rw [Nat.add_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
        MeasureTheory.mollifierDerivConst_zero_of_nonneg MeasureTheory.normalizedRadialBump_nonneg
          MeasureTheory.integral_normalizedRadialBump, one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hsq_nn hCv0_ge1) hmu0.le)
    have hv_d3 : ‖iteratedFDeriv ℝ 3 v₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * (mu0 * l⁻¹ + mu0 ^ 2) := by
      rw [(hv₀_ev.iteratedFDeriv ℝ 3).eq_of_nhds]
      have h1 := norm_iteratedFDeriv_mollifyScalar_add_le 2 1 hl hd.hΩ hball hs.hVq_d
        (fun z hz ↦ (hs.hVW2 z (hball hz)).1) (x := x)
      rw [Nat.cast_one, Real.rpow_neg hl.le, Real.rpow_one] at h1
      exact h1.trans (by
        have hb := bumpPhi_le_bumpCm (n := n) (k := 1) (by decide)
        have hcm : bumpPhi n 1 ≤ C_v0 := hb.trans (by dsimp only [C_v0]; nlinarith only [hCm1])
        calc bumpPhi n 1 * (δ₁ ^ (1 / 2 : ℝ) * mu0) * l⁻¹
            ≤ C_v0 * (δ₁ ^ (1 / 2 : ℝ) * mu0) * l⁻¹ := by gcongr
          _ = C_v0 * δ₁ ^ (1 / 2 : ℝ) * (mu0 * l⁻¹) := by ring
          _ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * (mu0 * l⁻¹ + mu0 ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
              (mul_nonneg hCv0_nn hsq_nn))
    have hw_d2 : ‖iteratedFDeriv ℝ 2 w₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * mu0 := by
      rw [(hw₀_ev.iteratedFDeriv ℝ 2).eq_of_nhds]
      have h1 := norm_iteratedFDeriv_mollifyVec_add_le 2 0 hl hd.hΩ hball hs.hWq_d
        (fun z hz ↦ (hs.hVW2 z (hball hz)).2) (x := x)
      rw [Nat.add_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
        MeasureTheory.mollifierDerivConst_zero_of_nonneg MeasureTheory.normalizedRadialBump_nonneg
          MeasureTheory.integral_normalizedRadialBump, one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hsq_nn hCv0_ge1) hmu0.le)
    have hdv_sub1 : ‖fderiv ℝ (fun y ↦ v₀ y - Vq y) x‖ ≤ 2 * δ₁ ^ (1 / 2 : ℝ) := by
      have hd_m := (htv_cd.contDiffAt.congr_of_eventuallyEq
        (mollifyScalar_indicator_eventuallyEq Vq hl hd.hΩ hball).symm).differentiableAt (by simp)
      have hd_v := (hs.hVq_d.differentiableOn two_ne_zero).differentiableAt (hd.hΩ.mem_nhds hxΩ)
      have hev : (fun y ↦ v₀ y - Vq y) =ᶠ[𝓝 x] mollifyScalar l Vq - Vq :=
        hv₀_ev.sub Filter.EventuallyEq.rfl
      rw [hev.fderiv_eq, fderiv_sub hd_m hd_v]
      exact (norm_fderiv_mollifyScalar_sub_le_of_d2 hl hd.hΩ hball hs.hVq_d
        fun z hz ↦ (hs.hVW2 z (hball hz)).1).trans (by linarith only [hml1, hsq_nn])
    have hdw_sub1 : ‖fderiv ℝ (fun y ↦ w₀ y - Wq y) x‖ ≤ δ₁ ^ (1 / 2 : ℝ) := by
      have hd_m := (htw_cd.contDiffAt.congr_of_eventuallyEq
        (mollifyVec_indicator_eventuallyEq Wq hl hd.hΩ hball).symm).differentiableAt (by simp)
      have hd_w := (hs.hWq_d.differentiableOn two_ne_zero).differentiableAt (hd.hΩ.mem_nhds hxΩ)
      have hev : (fun y ↦ w₀ y - Wq y) =ᶠ[𝓝 x] mollifyVec l Wq - Wq :=
        hw₀_ev.sub Filter.EventuallyEq.rfl
      rw [hev.fderiv_eq, fderiv_sub hd_m hd_w]
      exact (norm_fderiv_mollifyVec_sub_le_of_d2 hl hd.hΩ hball hs.hWq_d
        fun z hz ↦ (hs.hVW2 z (hball hz)).2).trans hml1
    refine ⟨(hv₀_ev.self_of_nhds ▸ abs_mollifyScalar_sub_le_of_d2 hl hd.hΩ hball hs.hVq_d
        fun z hz ↦ (hs.hVW2 z (hball hz)).1).trans hml2,
      hdv_sub1,
      (hw₀_ev.self_of_nhds ▸ norm_mollifyVec_sub_le_of_d2 hl hd.hΩ hball hs.hWq_d
        fun z hz ↦ (hs.hVW2 z (hball hz)).2).trans hml2,
      hdw_sub1,
      hv_d1.trans (le_add_of_nonneg_right zero_le_two), hv_d2, hv_d3, hw_d2⟩
  · push Not at hxhi
    let η := cEta Ω ψ δ₁ Mψ
    obtain ⟨hbl1, _, _⟩ := ball_subset_of_gt_54d2 hd hs hxΩ hx54
    obtain ⟨hball_lo, hVq_ev, hWq_ev, htv_ev, htw_ev, _, hvb_d2⟩ :=
      cutoffStep_lo_nhds hd hs hxΩ hx54 hxhi
    have hv₀_ev : v₀ =ᶠ[𝓝 x] fun y ↦ vb y + (η y ^ 2) * (mollifyScalar l vb y - vb y) :=
      (hVq_ev.and htv_ev).mono fun y ⟨hyv, hyt⟩ ↦ by
        dsimp only [v₀, η]; rw [cV0_apply, hyv, hyt]; ring
    have hw₀_ev : w₀ =ᶠ[𝓝 x] 0 := (hWq_ev.and htw_ev).mono fun y ⟨hyw, hyt⟩ ↦ by
      dsimp only [w₀]; rw [cW0_apply, hyw, hyt]; simp only [Pi.zero_apply, smul_zero, add_zero]
    have hdv_ev : (fun y ↦ v₀ y - Vq y) =ᶠ[𝓝 x]
        fun y ↦ (η y ^ 2) * (mollifyScalar l vb y - vb y) :=
      (hv₀_ev.and hVq_ev).mono fun y ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2, add_sub_cancel_left]
    let g := fun y ↦ mollifyScalar l vb y - vb y
    have hvb_cdx : ContDiffAt ℝ 3 vb x := (hvb_cd.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp)
    have hmvb_cd : ContDiffAt ℝ 3 (mollifyScalar l vb) x :=
      ((htv_cd.contDiffAt.congr_of_eventuallyEq htv_ev.symm)).of_le (by simp)
    have hg_cd : ContDiffAt ℝ 3 g x := hmvb_cd.sub hvb_cdx
    have hg0 : |g x| ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 * l ^ 2 :=
      abs_mollifyScalar_sub_le_of_d2 hl hd.hΩ hbl1 (hvb_cd.of_le (by simp)) hvb_d2
    have hg1 : ‖fderiv ℝ g x‖ ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 * l := by
      have hm_d := hmvb_cd.differentiableAt (by simp)
      have hv_d := hvb_cdx.differentiableAt (by simp)
      rw [show g = mollifyScalar l vb - vb from rfl, fderiv_sub hm_d hv_d]
      exact norm_fderiv_mollifyScalar_sub_le_of_d2 hl hd.hΩ hbl1 (hvb_cd.of_le (by simp)) hvb_d2
    have hg2 : ‖iteratedFDeriv ℝ 2 g x‖ ≤ 2 * (δ₁ ^ (1 / 2 : ℝ) * mu0) := by
      rw [show g = mollifyScalar l vb - vb from rfl, iteratedFDeriv_sub_apply
        (hmvb_cd.of_le (by decide)) (hvb_cdx.of_le (by decide))]
      have h1 := norm_iteratedFDeriv_mollifyScalar_add_le 2 0 hl hd.hΩ hbl1
        (hvb_cd.of_le (by decide)) hvb_d2 (x := x)
      rw [Nat.add_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
        MeasureTheory.mollifierDerivConst_zero_of_nonneg MeasureTheory.normalizedRadialBump_nonneg
          MeasureTheory.integral_normalizedRadialBump, one_mul] at h1
      exact (norm_sub_le _ _).trans
        (by linarith only [h1, hvb_d2 x (Metric.mem_closedBall_self hl.le)])
    have hvb3 : ‖iteratedFDeriv ℝ 3 vb x‖ ≤ l⁻¹ := by
      have hball_r := (ball_subset_of_pos_on_and_zero_frontier hd.hΩ hd.hψc hd.hψd hd.hbdry
        hMψ0 (fun z hz ↦ (hd.hψb z hz).2) hxΩ (by positivity : 0 < (5 / 4 : ℝ) * δ₂) hx54.le).1
      have hd3 := (cHarm_spec n).2 hd.hΩ hd.hvbh hMb0.le (fun y hy ↦ (hd.hvbb y hy).2.2)
        (by positivity : 0 < (5 / 8 : ℝ) * δ₂ / Mψ)
        (by simpa [show 2 * ((5 / 8 : ℝ) * δ₂ / Mψ) = (5 / 4 : ℝ) * δ₂ / Mψ by ring] using hball_r)
      have hC_inv : 2 * cHarm n * Mb * Mψ / δ₂ ≤ l⁻¹ :=
        (div_le_div_of_nonneg_right hs.hcut.2.2.2 hδ₂.le).trans
          ((inv_div δ₂ C_cut) ▸ inv_anti₀ hl hs.hcut.1)
      have hc0 := zero_le_one.trans (cHarm_spec n).1
      calc ‖iteratedFDeriv ℝ 3 vb x‖ ≤ cHarm n * Mb / ((5 / 8 : ℝ) * δ₂ / Mψ) := hd3
        _ = ((8 / 5 : ℝ) * cHarm n * Mb * Mψ) / δ₂ := by field_simp [hδ₂.ne', hMψ0.ne']
        _ ≤ (2 * cHarm n * Mb * Mψ) / δ₂ := by
            refine div_le_div_of_nonneg_right ?_ hδ₂.le
            have h0 : 0 ≤ cHarm n * Mb * Mψ := by positivity
            linarith only [h0]
        _ ≤ l⁻¹ := hC_inv
    have hg3 : ‖iteratedFDeriv ℝ 3 g x‖ ≤ (bumpCm n + 1) * (δ₁ ^ (1 / 2 : ℝ) * mu0) * l⁻¹ := by
      rw [show g = mollifyScalar l vb - vb from rfl, iteratedFDeriv_sub_apply hmvb_cd hvb_cdx]
      have h1 := norm_iteratedFDeriv_mollifyScalar_add_le 2 1 hl hd.hΩ hbl1
        (hvb_cd.of_le (by decide)) hvb_d2 (x := x)
      rw [Nat.cast_one, Real.rpow_neg hl.le, Real.rpow_one] at h1
      have h3 : ‖iteratedFDeriv ℝ 3 vb x‖ ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 * l⁻¹ :=
        hvb3.trans (le_mul_of_one_le_left (inv_nonneg.mpr hl.le) h1_dmu)
      have hcm := bumpPhi_le_bumpCm (n := n) (k := 1) (by decide)
      have h1' := h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcm hdm_nn)
        (inv_nonneg.mpr hl.le))
      have hsum := norm_sub_le (iteratedFDeriv ℝ 3 (mollifyScalar l vb) x) (iteratedFDeriv ℝ 3 vb x)
      have halg : (bumpCm n + 1) * (δ₁ ^ (1 / 2 : ℝ) * mu0) * l⁻¹ =
          bumpCm n * (δ₁ ^ (1 / 2 : ℝ) * mu0) * l⁻¹ + δ₁ ^ (1 / 2 : ℝ) * mu0 * l⁻¹ := by ring
      rw [halg]; exact hsum.trans (add_le_add h1' h3)
    have hR32 : 4 * Mψ / ((5 / 4 : ℝ) * δ₁ - (9 / 8 : ℝ) * δ₁) ≤ l⁻¹ := by
      rw [show 4 * Mψ / ((5 / 4 : ℝ) * δ₁ - (9 / 8 : ℝ) * δ₁) = 32 * Mψ / δ₁ by ring]
      exact ((div_le_div_of_nonneg_right (hcut_32 hd hs).1 hδ₁.le).trans
        (div_le_div_of_nonneg_left (by linarith only [(hcut_32 hd hs).1, hd.hMψ]) hδ₂
          (by linarith only [hδ₁, hδ₂, hδ₂_le1]))).trans
        ((inv_div δ₂ C_cut) ▸ inv_anti₀ hl hs.hcut.1)
    have hη_sq_b : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y ↦ η y ^ 2) x‖ ≤
        8 * bumpCm n ^ 2 * l⁻¹ ^ k := fun k hk3 ↦
      (levelSetCutoff_rpow_sq_le (Ω := Ω) (ψ := ψ) (a := (9 / 8 : ℝ) * δ₁)
        (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψd hMψ0 (by positivity) h1_lt h1_ba hR32
        (inv_nonneg.mpr hl.le) x k hk3).2
    have hη_sq_0 : |(η x) ^ 2| ≤ 1 := by
      have h := lsc_sq_Icc Ω ψ ((9 / 8 : ℝ) * δ₁) ((5 / 4 : ℝ) * δ₁) Mψ hMψ0 (by positivity)
        h1_lt x
      rw [abs_of_nonneg (sq_nonneg _)]; exact h.2.2.1
    have hη_sq_1 : ‖fderiv ℝ (fun y ↦ η y ^ 2) x‖ ≤ 8 * bumpCm n ^ 2 * l⁻¹ := by
      rw [← norm_iteratedFDeriv_one]
      have h1 := hη_sq_b 1 (by decide)
      rw [pow_one] at h1; exact h1
    have hη_sq_cd3 : ContDiffAt ℝ 3 (fun y ↦ η y ^ 2) x :=
      (hη_cd.pow 2).contDiffAt.of_le (by simp)
    have hprod3 := norm_iteratedFDeriv_mul_three_bounds zero_le_one (by positivity) (by positivity)
      hη_sq_cd3 hg_cd hη_sq_0 hη_sq_1
      (hη_sq_b 2 (by decide)) (hη_sq_b 3 le_rfl) hg0 hg1 hg2 hg3
    have hdv_0 : |v₀ x - Vq x| ≤ δ₁ ^ (1 / 2 : ℝ) := by
      have hx : v₀ x - Vq x = η x ^ 2 * g x := hdv_ev.self_of_nhds
      rw [hx, abs_mul]
      exact (mul_le_mul hη_sq_0 hg0 (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact hml2)
    have hdv_1 : ‖fderiv ℝ (fun y ↦ v₀ y - Vq y) x‖ ≤ 2 * δ₁ ^ (1 / 2 : ℝ) := by
      have hdv_ev' : (fun y ↦ v₀ y - Vq y) =ᶠ[𝓝 x] fun y ↦ η y ^ 2 * g y := hdv_ev
      rw [hdv_ev'.fderiv_eq, fderiv_fun_mul (hη_sq_cd3.differentiableAt (by decide))
        (hg_cd.differentiableAt (by decide))]
      have ht1 : ‖η x ^ 2 • fderiv ℝ g x‖ ≤ δ₁ ^ (1 / 2 : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact ((mul_le_mul hη_sq_0 hg1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)).trans hml1
      have ht2 : ‖g x • fderiv ℝ (fun y ↦ η y ^ 2) x‖ ≤ δ₁ ^ (1 / 2 : ℝ) := by
        have hR32' : 4 * Mψ / ((5 / 4 : ℝ) * δ₁ - (9 / 8 : ℝ) * δ₁) ≤ 32 * Mψ / δ₁ :=
          le_of_eq (by ring)
        have h2 := (levelSetCutoff_rpow_sq_le (Ω := Ω) (ψ := ψ) (a := (9 / 8 : ℝ) * δ₁)
          (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψd hMψ0 (by positivity) h1_lt h1_ba
          hR32' (by positivity) x 1 (by decide)).2
        rw [pow_one, norm_iteratedFDeriv_one] at h2
        have hη1_32 : ‖fderiv ℝ (fun y ↦ η y ^ 2) x‖ ≤ 8 * bumpCm n ^ 2 * (32 * Mψ / δ₁) := by
          exact h2
        have h1 := mul_le_mul_of_nonneg_left (hs.hcut.1.trans (div_le_div_of_nonneg_left hδ₂.le
          (by positivity) hs.hcut.2.2.1)) (by positivity : 0 ≤ 256 * bumpCm n ^ 2 * Mψ)
        have h2' : 256 * bumpCm n ^ 2 * Mψ * (δ₂ / (512 * bumpCm n ^ 2 * Mψ)) = δ₂ / 2 := by
          field_simp [hMψ0.ne']; ring
        have h3' : 8 * bumpCm n ^ 2 * (32 * Mψ * l) = 256 * bumpCm n ^ 2 * Mψ * l := by ring
        have hδ2_le1 : δ₂ ≤ δ₁ :=
          hδ₂_le.trans (mul_le_of_le_one_left hδ₁.le (by linarith only [hσ6]))
        have hC_512 : 8 * bumpCm n ^ 2 * (32 * Mψ * l) ≤ δ₁ := by
          linarith only [h1, h2', h3', hδ2_le1, hδ₁]
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        calc ‖fderiv ℝ (fun y ↦ η y ^ 2) x‖ * |g x|
            ≤ (8 * bumpCm n ^ 2 * (32 * Mψ / δ₁)) * (δ₁ ^ (1 / 2 : ℝ) * mu0 * l ^ 2) :=
              mul_le_mul hη1_32 hg0 (abs_nonneg _) (by positivity)
          _ = (8 * bumpCm n ^ 2 * (32 * Mψ * l) / δ₁) * (δ₁ ^ (1 / 2 : ℝ) * mu0 * l) := by ring
          _ ≤ 1 * δ₁ ^ (1 / 2 : ℝ) := mul_le_mul ((div_le_one hδ₁).mpr hC_512) hml1
              (by positivity) zero_le_one
          _ = δ₁ ^ (1 / 2 : ℝ) := one_mul _
      exact (norm_add_le _ _).trans (by linarith only [ht1, ht2])
    have hv_d1 : ‖fderiv ℝ v₀ x‖ ≤ Real.sqrt K + 2 := by
      have hv_d : DifferentiableAt ℝ Vq x :=
        (hs.hVq_d.differentiableOn two_ne_zero).differentiableAt (hd.hΩ.mem_nhds hxΩ)
      have hv0_d : DifferentiableAt ℝ v₀ x :=
        (hv₀_cd.differentiableOn (by simp)).differentiableAt (hd.hΩ.mem_nhds hxΩ)
      rw [show v₀ = Vq + (v₀ - Vq) from funext fun y ↦ (add_sub_cancel (Vq y) (v₀ y)).symm,
        fderiv_add hv_d (hv0_d.sub hv_d)]
      have hdv_1' : ‖fderiv ℝ (v₀ - Vq) x‖ ≤ 2 * δ₁ ^ (1 / 2 : ℝ) := hdv_1
      have hsq1 : δ₁ ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one hδ₁.le (by linarith only [hδ₁_σ, hσ6]) (by norm_num)
      exact (norm_add_le _ _).trans (by linarith only [(hs.hVW1 x hxΩ).2.1, hdv_1', hsq1])
    have hv_d2 : ‖iteratedFDeriv ℝ 2 v₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * mu0 := by
      have hv₀_ev' : v₀ =ᶠ[𝓝 x] vb + fun y ↦ η y ^ 2 * g y := hv₀_ev
      rw [(hv₀_ev'.iteratedFDeriv ℝ 2).eq_of_nhds,
        iteratedFDeriv_add_apply (hvb_cdx.of_le (by decide))
          ((hη_sq_cd3.mul hg_cd).of_le (by decide))]
      have hll : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
      have hll2 : l⁻¹ ^ 2 * l ^ 2 = 1 := by rw [← mul_pow, hll, one_pow]
      have halg : 1 * (2 * (δ₁ ^ (1 / 2 : ℝ) * mu0)) + 2 * (8 * bumpCm n ^ 2 * l⁻¹) *
          (δ₁ ^ (1 / 2 : ℝ) * mu0 * l) + 8 * bumpCm n ^ 2 * l⁻¹ ^ 2 *
          (δ₁ ^ (1 / 2 : ℝ) * mu0 * l ^ 2) =
          (2 + 24 * bumpCm n ^ 2) * δ₁ ^ (1 / 2 : ℝ) * mu0 := by
        calc _ = (2 + 16 * bumpCm n ^ 2 * (l⁻¹ * l) + 8 * bumpCm n ^ 2 * (l⁻¹ ^ 2 * l ^ 2)) *
              δ₁ ^ (1 / 2 : ℝ) * mu0 := by ring
          _ = _ := by rw [hll, hll2]; ring
      have h2 := hprod3.2.1.trans_eq halg
      have h1 := hvb_d2 x (Metric.mem_closedBall_self hl.le)
      have hCv : 1 + (2 + 24 * bumpCm n ^ 2) ≤ C_v0 := by dsimp [C_v0]; nlinarith only [hCm1]
      have hCv_mul : (1 + (2 + 24 * bumpCm n ^ 2)) * (δ₁ ^ (1 / 2 : ℝ) * mu0) ≤
          C_v0 * δ₁ ^ (1 / 2 : ℝ) * mu0 :=
        (mul_le_mul_of_nonneg_right hCv hdm_nn).trans_eq (by ring)
      have hsum := norm_add_le (iteratedFDeriv ℝ 2 vb x)
        (iteratedFDeriv ℝ 2 (fun y ↦ η y ^ 2 * g y) x)
      have halg2 : δ₁ ^ (1 / 2 : ℝ) * mu0 + (2 + 24 * bumpCm n ^ 2) * δ₁ ^ (1 / 2 : ℝ) * mu0 =
          (1 + (2 + 24 * bumpCm n ^ 2)) * (δ₁ ^ (1 / 2 : ℝ) * mu0) := by ring
      exact hsum.trans (by linarith only [h1, h2, hCv_mul, halg2])
    have hv_d3 : ‖iteratedFDeriv ℝ 3 v₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * (mu0 * l⁻¹ + mu0 ^ 2) := by
      have hv₀_ev' : v₀ =ᶠ[𝓝 x] vb + fun y ↦ η y ^ 2 * g y := hv₀_ev
      rw [(hv₀_ev'.iteratedFDeriv ℝ 3).eq_of_nhds,
        iteratedFDeriv_add_apply hvb_cdx (hη_sq_cd3.mul hg_cd)]
      have hll : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
      have hll2 : l⁻¹ ^ 2 * l = l⁻¹ := by rw [sq, mul_assoc, hll, mul_one]
      have hll3 : l⁻¹ ^ 3 * l ^ 2 = l⁻¹ := by
        rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, mul_assoc, ← mul_pow, hll,
          one_pow, mul_one]
      have halg : 1 * ((bumpCm n + 1) * (δ₁ ^ (1 / 2 : ℝ) * mu0) * l⁻¹) +
          3 * (8 * bumpCm n ^ 2 * l⁻¹) * (2 * (δ₁ ^ (1 / 2 : ℝ) * mu0)) +
          3 * (8 * bumpCm n ^ 2 * l⁻¹ ^ 2) * (δ₁ ^ (1 / 2 : ℝ) * mu0 * l) +
          8 * bumpCm n ^ 2 * l⁻¹ ^ 3 * (δ₁ ^ (1 / 2 : ℝ) * mu0 * l ^ 2) =
          (1 + bumpCm n + 80 * bumpCm n ^ 2) * δ₁ ^ (1 / 2 : ℝ) * mu0 * l⁻¹ := by
        calc _ = (1 + bumpCm n + 48 * bumpCm n ^ 2) * δ₁ ^ (1 / 2 : ℝ) * mu0 * l⁻¹ +
              24 * bumpCm n ^ 2 * δ₁ ^ (1 / 2 : ℝ) * mu0 * (l⁻¹ ^ 2 * l) +
              8 * bumpCm n ^ 2 * δ₁ ^ (1 / 2 : ℝ) * mu0 * (l⁻¹ ^ 3 * l ^ 2) := by ring
          _ = _ := by rw [hll2, hll3]; ring
      have h3_v : ‖iteratedFDeriv ℝ 3 vb x‖ ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 * l⁻¹ :=
        hvb3.trans (le_mul_of_one_le_left (inv_nonneg.mpr hl.le) h1_dmu)
      have h3_p := hprod3.2.2.trans_eq halg
      have hCv : 1 + (1 + bumpCm n + 80 * bumpCm n ^ 2) = C_v0 := by dsimp [C_v0]; ring
      have heq : (1 + (1 + bumpCm n + 80 * bumpCm n ^ 2)) * δ₁ ^ (1 / 2 : ℝ) * (mu0 * l⁻¹) =
          δ₁ ^ (1 / 2 : ℝ) * mu0 * l⁻¹ +
            (1 + bumpCm n + 80 * bumpCm n ^ 2) * δ₁ ^ (1 / 2 : ℝ) * mu0 * l⁻¹ := by ring
      have hsum : ‖iteratedFDeriv ℝ 3 vb x‖ +
          ‖iteratedFDeriv ℝ 3 (fun y ↦ η y ^ 2 * g y) x‖ ≤
          C_v0 * δ₁ ^ (1 / 2 : ℝ) * (mu0 * l⁻¹) := by
        rw [← hCv, heq]; exact add_le_add h3_v h3_p
      refine (norm_add_le _ _).trans (hsum.trans ?_)
      have hCv_nn : 0 ≤ C_v0 := by dsimp [C_v0]; positivity
      gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
    refine ⟨hdv_0, hdv_1, ?_, ?_, hv_d1, hv_d2, hv_d3, ?_⟩
    · rw [hw₀_ev.self_of_nhds, Pi.zero_apply, hWq_ev.self_of_nhds, Pi.zero_apply, sub_self,
        norm_zero]
      positivity
    · have hdw_ev : (fun y ↦ w₀ y - Wq y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        (hw₀_ev.and hWq_ev).mono fun y ⟨h1, h2⟩ ↦ by
          dsimp only; rw [h1, h2, Pi.zero_apply, sub_self]
      rw [hdw_ev.fderiv_eq, fderiv_const_apply, norm_zero]
      positivity
    · rw [(hw₀_ev.iteratedFDeriv ℝ 2).eq_of_nhds,
        show (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun _ ↦ 0 from rfl,
        iteratedFDeriv_const_of_ne (by decide), Pi.zero_apply, norm_zero]
      positivity

/-- Algebraic expansion and `C^0` error bound `‖D_{q+1}(x)‖ ≤ σ * δ₂` on
`{x ∈ Ω | (5 / 4) * δ₂ < ψ x}`. -/
lemma cutoffStep_next_deficit_bound {n N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin n)} {μ : Fin N → ℝ}
    {σ δ₁ δ₂ mu0 l lam1 Mψ Mb K C_cut C_a C_v0 C_l C_err : ℝ}
    (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut)
    (hK1 : 1 ≤ K) (hCa : 0 ≤ C_a) (hCv0 : 0 ≤ C_v0) (hCl : 1 ≤ C_l)
    (hmu0_lam1 : mu0 ≤ lam1) (hN : 0 < N)
    (hCerr_ge : 1 + (N : ℝ) * (C_a * (C_v0 + (N : ℝ) * 48 * C_a) + 2 * C_a ^ 2 * C_l / σ) +
      2 * Mψ + 2 * Mb ^ 2 + 512 * bumpCm n ^ 2 * Mψ ≤ C_err)
    (hl_err : l ≤ σ * δ₂ / C_err)
    (hKl_err : Real.sqrt K * δ₁ ^ (-(1 / 2 : ℝ)) * l ≤ σ * δ₂ / C_err)
    (hmu0_l : mu0 * l = σ / C_l)
    (hlinv_le : ∀ i : Fin N, l⁻¹ ≤ μ i)
    (hμ_ge : ∀ i : Fin N, 1 ≤ μ i)
    (hratio : ∀ i : Fin N, stepFreq mu0 lam1 N i.1 / μ i ≤ σ * δ₂ / (C_err * δ₁))
    (hξ_norm : ∀ i : Fin N, ‖ξ i‖ ≤ 1)
    (ha_cd : ∀ i : Fin N, ContDiff ℝ ∞ (a i))
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx54 : (5 / 4 : ℝ) * δ₂ < ψ x)
    (htD_eq : cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l x =
      ∑ k : Fin N, (a k x) ^ 2 • rankOneMat (ξ k))
    (ha0 : ∀ i : Fin N, |a i x| ≤ C_a * δ₁ ^ (1 / 2 : ℝ))
    (ha1 : ∀ i : Fin N, ‖fderiv ℝ (a i) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l⁻¹)
    (hstep_d2 : ∀ i : Fin N,
      ‖iteratedFDeriv ℝ 2
        (corrugationStepPair a ξ μ (cV0 Ω ψ Vq δ₁ Mψ l)
          (cW0 Ω ψ Wq δ₁ Mψ l) i.castSucc).1 x‖ ≤
        (C_v0 + (N : ℝ) * 48 * C_a) * δ₁ ^ (1 / 2 : ℝ) * stepFreq mu0 lam1 N i.1) :
    let step := corrugationStepPair a ξ μ (cV0 Ω ψ Vq δ₁ Mψ l) (cW0 Ω ψ Wq δ₁ Mψ l)
    let Vq' := (step (Fin.last N)).1
    let Wq' := (step (Fin.last N)).2
    ∀ r s : Fin n,
      |(cA ψ vb x - (1 / 2 : ℝ) • gradOuter Vq' x - symGrad Wq' x -
        cPsi2 Ω ψ δ₂ Mψ x • (1 : Matrix (Fin n) (Fin n) ℝ)) r s| ≤ σ * δ₂ := by
  intro step Vq' Wq' r s
  have lf := locInt_cutoff_fields hd hs
  rcases hs.hpar with ⟨hσ0, hσ6, hδ₁, hδ₁_σ, hδ₂, hδ₂_le, hmu0, hl, hl_1, hmu0_l1, _, _⟩
  have hMψ0 : 0 < Mψ := by linarith only [hd.hMψ]
  have hMb0 : 0 < Mb := by linarith only [hd.hMb]
  have hCm1 := one_le_bumpCm n
  have hCl_pos : 0 < C_l := by positivity
  have h1_lt : (9 / 8 : ℝ) * δ₁ < (5 / 4 : ℝ) * δ₁ := by linarith only [hδ₁]
  have h1_ba : (5 / 4 : ℝ) * δ₁ - (9 / 8 : ℝ) * δ₁ ≤ 2 * ((9 / 8 : ℝ) * δ₁) := by
    linarith only [hδ₁]
  have h2_lt : (3 / 2 : ℝ) * δ₂ < 2 * δ₂ := by linarith only [hδ₂]
  have h1'_lt : (3 / 2 : ℝ) * δ₁ < 2 * δ₁ := by linarith only [hδ₁]
  have hCerr_pos : 0 < C_err := by
    have hnn1 : 0 ≤ (N : ℝ) * (C_a * (C_v0 + (N : ℝ) * 48 * C_a) + 2 * C_a ^ 2 * C_l / σ) := by
      positivity
    have hnn2 : 0 ≤ 2 * Mψ + 2 * Mb ^ 2 + 512 * bumpCm n ^ 2 * Mψ := by positivity
    linarith only [hCerr_ge, hnn1, hnn2]
  have hσ_le1 : σ ≤ 1 := by linarith only [hσ6]
  have hδ₂6 : δ₂ ≤ δ₁ / 6 :=
    hδ₂_le.trans (mul_le_mul_of_nonneg_right hσ6 hδ₁.le |>.trans_eq (by ring))
  have hv₀_reg := cVW0_reg_and_bounds hd hs
  let v₀ := cV0 Ω ψ Vq δ₁ Mψ l; let w₀ := cW0 Ω ψ Wq δ₁ Mψ l
  let η := cEta Ω ψ δ₁ Mψ; let η₂ := cEta2 Ω ψ δ₂ Mψ
  let η₁ := levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ
  let e := η x ^ 2; let e₂ := η₂ x ^ 2
  let tildev := mollifyScalar l (Ω.indicator Vq)
  let tildew := mollifyVec l (Ω.indicator Wq)
  let tildeψ₁ := mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ))
  let tildeA : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ mollifyScalar l (Ω.indicator fun z ↦ cA ψ vb z i j) x
  have htv_cd := contDiff_mollifyScalar hl lf.tv
  have htw_cd := contDiff_mollifyVec hl lf.tw
  have hη_cd := contDiff_levelSetCutoff hd.hΩ hd.hψd hMψ0 (by positivity) h1_lt
  have hv₀_cd : ContDiffAt ℝ 2 v₀ x := (hv₀_reg.2.1.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp)
  have hw₀_cd : ContDiffAt ℝ 1 w₀ x :=
    (hv₀_reg.2.2.2.1.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp)
  have htel := corrugationStepPair_telescoping_identity (v₀ := v₀) (w₀ := w₀) ξ
    (fun i ↦ (ha_cd i).contDiffAt.of_le (by simp)) hv₀_cd hw₀_cd
    (fun i ↦ (zero_lt_one.trans_le (hμ_ge i)).ne') (x := x)
  rw [← htD_eq] at htel
  have hη_I := lsc_sq_Icc Ω ψ ((9 / 8 : ℝ) * δ₁) ((5 / 4 : ℝ) * δ₁) Mψ hMψ0 (by positivity)
    h1_lt x
  have hη2_I := lsc_sq_Icc Ω ψ ((3 / 2 : ℝ) * δ₂) (2 * δ₂) Mψ hMψ0 (by positivity) h2_lt x
  have he_e2 : e * (1 - e₂) = 0 := by
    by_cases hgt : (9 / 8 : ℝ) * δ₁ < ψ x
    · have h1 : η₂ x = 1 := levelSetCutoff_eq_one_of_ge (a := (3 / 2 : ℝ) * δ₂) (b := 2 * δ₂)
        hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0 (fun z hz ↦ (hd.hψb z hz).2)
        (by positivity) h2_lt hxΩ (by linarith only [hgt, hδ₂6, hδ₁])
      simp only [e₂, h1, one_pow, sub_self, mul_zero]
    · have h0 : η x = 0 := levelSetCutoff_eq_zero_of_le (a := (9 / 8 : ℝ) * δ₁)
        (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt (Or.inr (not_lt.mp hgt))
      simp only [e, h0, zero_pow two_ne_zero, zero_mul]
  have h1e_psi1 : (1 - e) * cPsi1 Ω ψ δ₁ Mψ x = (1 - e) * ψ x := by
    by_cases hlt : ψ x < (5 / 4 : ℝ) * δ₁
    · have h0 : η₁ x = 0 := levelSetCutoff_eq_zero_of_le (a := (3 / 2 : ℝ) * δ₁) (b := 2 * δ₁)
        hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0 (fun z hz ↦ (hd.hψb z hz).2)
        (by positivity) h1'_lt (Or.inr (by linarith only [hlt, hδ₁]))
      rw [cPsi1_apply, smoothTrunc_eq_psi_of_zero h0]
    · have h1 : η x = 1 := levelSetCutoff_eq_one_of_ge (a := (9 / 8 : ℝ) * δ₁)
        (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt hxΩ (not_lt.mp hlt)
      simp only [e, h1, one_pow, sub_self, zero_mul]
  have h1e_Dq : (1 - e) • cDq Ω ψ vb Vq Wq δ₁ Mψ x = 0 := by
    by_cases hlt : ψ x < (5 / 4 : ℝ) * δ₁
    · rw [(hs.hlo x hxΩ (by linarith only [hlt, hδ₁])).2.2, smul_zero]
    · have h1 : η x = 1 := levelSetCutoff_eq_one_of_ge (a := (9 / 8 : ℝ) * δ₁)
        (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt hxΩ (not_lt.mp hlt)
      simp only [e, h1, one_pow, sub_self, zero_smul]
  have he_coeff : e * δ₂ - (1 - e) * e₂ * (tildeψ₁ x - δ₂) + (1 - e) * cPsi1 Ω ψ δ₁ Mψ x -
      cPsi2 Ω ψ δ₂ Mψ x = (1 - e) * e₂ * (ψ x - tildeψ₁ x) := by
    have hpsi2 : cPsi2 Ω ψ δ₂ Mψ x = e₂ * δ₂ + (1 - e₂) * ψ x := by
      rw [cPsi2_apply, smoothTrunc_apply]; rfl
    rw [h1e_psi1, hpsi2]
    linear_combination (δ₂ - ψ x) * he_e2
  have hD_next : cA ψ vb x - (1 / 2 : ℝ) • gradOuter Vq' x - symGrad Wq' x -
      cPsi2 Ω ψ δ₂ Mψ x • (1 : Matrix (Fin n) (Fin n) ℝ) =
      e • (cA ψ vb x - tildeA) + ((1 - e) * e₂ * (ψ x - tildeψ₁ x)) •
        (1 : Matrix (Fin n) (Fin n) ℝ) +
      (e • ((1 / 2 : ℝ) • gradOuter tildev x) + (1 - e) • ((1 / 2 : ℝ) • gradOuter Vq x) -
        (1 / 2 : ℝ) • gradOuter v₀ x) +
      (e • symGrad tildew x + (1 - e) • symGrad Wq x - symGrad w₀ x) +
      ∑ i : Fin N, Matrix.of (corrugationError (a i) (ξ i) (μ i) (step i.castSucc).1 x) := by
    have htel' := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      cA ψ vb x - cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l x -
        ((1 / 2 : ℝ) • gradOuter v₀ x + symGrad w₀ x) -
        cPsi2 Ω ψ δ₂ Mψ x • (1 : Matrix (Fin n) (Fin n) ℝ) + M) htel
    have hL : cA ψ vb x - cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l x -
        ((1 / 2 : ℝ) • gradOuter v₀ x + symGrad w₀ x) -
        cPsi2 Ω ψ δ₂ Mψ x • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l x + ((1 / 2 : ℝ) • gradOuter v₀ x + symGrad w₀ x) -
          ((1 / 2 : ℝ) • gradOuter Vq' x + symGrad Wq' x)) =
        cA ψ vb x - (1 / 2 : ℝ) • gradOuter Vq' x - symGrad Wq' x -
          cPsi2 Ω ψ δ₂ Mψ x • (1 : Matrix (Fin n) (Fin n) ℝ) := by abel
    rw [hL] at htel'; rw [htel']
    ext i j
    have hc1 := congrFun (congrFun h1e_Dq i) j
    have hcA : cA ψ vb x i j = cDq Ω ψ vb Vq Wq δ₁ Mψ x i j +
        (1 / 2 : ℝ) * gradOuter Vq x i j + symGrad Wq x i j +
        cPsi1 Ω ψ δ₁ Mψ x * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      rw [cDq_apply]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at hc1 ⊢
    rw [cTildeD_apply]; dsimp only [tildeA, tildev, tildew, tildeψ₁, η, η₂, e, e₂]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linear_combination hc1 + (1 - η x ^ 2) * hcA +
      (1 : Matrix (Fin n) (Fin n) ℝ) i j * he_coeff
  have hη2_fd : ∀ z ∈ Ω, (z ∈ {y ∈ Ω | ψ y ≤ (9 / 8 : ℝ) * δ₁} ∨
      z ∈ {y ∈ Ω | (5 / 4 : ℝ) * δ₁ ≤ ψ y}) → fderiv ℝ (fun y ↦ η y ^ 2) z = 0 := fun z hz hmem ↦ by
    have hη_d : DifferentiableAt ℝ η z := hη_cd.differentiable (by simp) z
    have hd0 : fderiv ℝ η z = 0 := hmem.elim
      (fun h ↦ fderiv_eq_zero_of_nonneg_eq_zero
        (levelSetCutoff_nonneg (a := (9 / 8 : ℝ) * δ₁) (b := (5 / 4 : ℝ) * δ₁)
          Ω ψ hMψ0 (by positivity) h1_lt)
        (levelSetCutoff_eq_zero_of_le (a := (9 / 8 : ℝ) * δ₁) (b := (5 / 4 : ℝ) * δ₁)
          hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0 (fun w hw ↦ (hd.hψb w hw).2)
          (by positivity) h1_lt (Or.inr h.2)))
      (fun h ↦ fderiv_eq_zero_of_le_one_eq_one
        (levelSetCutoff_le_one (a := (9 / 8 : ℝ) * δ₁) (b := (5 / 4 : ℝ) * δ₁)
          Ω ψ hMψ0 (by positivity) h1_lt)
        (levelSetCutoff_eq_one_of_ge (a := (9 / 8 : ℝ) * δ₁) (b := (5 / 4 : ℝ) * δ₁)
          hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0 (fun w hw ↦ (hd.hψb w hw).2)
          (by positivity) h1_lt hz h.2))
    have hsq := ((hη_d.hasFDerivAt).pow 2).fderiv
    rw [hsq, hd0, smul_zero]
  have hv₀_pd : ∀ k : Fin n, partialDeriv k v₀ x =
      e * partialDeriv k tildev x + (1 - e) * partialDeriv k Vq x +
        (tildev x - Vq x) * partialDeriv k (fun y ↦ η y ^ 2) x := fun k ↦ by
    have hdη2 : DifferentiableAt ℝ (fun y ↦ η y ^ 2) x :=
      ((hη_cd.pow 2).differentiable (by simp)) x
    have hdtv : DifferentiableAt ℝ tildev x := (htv_cd.differentiable (by simp)) x
    have hdVq : DifferentiableAt ℝ Vq x :=
      (hs.hVq_d.differentiableOn two_ne_zero).differentiableAt (hd.hΩ.mem_nhds hxΩ)
    have hd1m : DifferentiableAt ℝ (fun y ↦ 1 - η y ^ 2) x :=
      (differentiableAt_const (1 : ℝ)).sub hdη2
    rw [partialDeriv_apply, show v₀ = fun y ↦ η y ^ 2 * tildev y + (1 - η y ^ 2) * Vq y from rfl,
      fderiv_fun_add (hdη2.fun_mul hdtv) (hd1m.fun_mul hdVq),
      fderiv_fun_mul hdη2 hdtv, fderiv_fun_mul hd1m hdVq,
      fderiv_fun_sub (differentiableAt_const (1 : ℝ)) hdη2, fderiv_const_apply, zero_sub]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, ← partialDeriv_apply]
    dsimp only [e]; ring
  have hw₀_pd : ∀ k j : Fin n, partialDeriv k (fun y ↦ w₀ y j) x =
      e * partialDeriv k (fun y ↦ tildew y j) x +
        (1 - e) * partialDeriv k (fun y ↦ Wq y j) x := fun k j ↦ by
    have hdη2 : DifferentiableAt ℝ (fun y ↦ η y ^ 2) x :=
      ((hη_cd.pow 2).differentiable (by simp)) x
    have hdtw : DifferentiableAt ℝ (fun y ↦ tildew y j) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp htw_cd).differentiable (by simp)) x
    have hdWq : DifferentiableAt ℝ (fun y ↦ Wq y j) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hs.hWq_d).differentiableOn
        two_ne_zero).differentiableAt (hd.hΩ.mem_nhds hxΩ)
    have hd1m : DifferentiableAt ℝ (fun y ↦ 1 - η y ^ 2) x :=
      (differentiableAt_const (1 : ℝ)).sub hdη2
    have hcross : (tildew x j - Wq x j) * partialDeriv k (fun y ↦ η y ^ 2) x = 0 := by
      by_cases hlo : ψ x ≤ (9 / 8 : ℝ) * δ₁
      · simp [partialDeriv_apply, hη2_fd x hxΩ (Or.inl ⟨hxΩ, hlo⟩)]
      · by_cases hhi : (5 / 4 : ℝ) * δ₁ ≤ ψ x
        · simp [partialDeriv_apply, hη2_fd x hxΩ (Or.inr ⟨hxΩ, hhi⟩)]
        · push Not at hlo hhi
          obtain ⟨_, _, hWq0, _, htw0, _, _⟩ := cutoffStep_lo_nhds hd hs hxΩ hx54 hhi.le
          dsimp only [tildew]; simp [htw0.self_of_nhds, hWq0.self_of_nhds]
    have hw_comp : (fun y ↦ w₀ y j) = fun y ↦ η y ^ 2 * tildew y j + (1 - η y ^ 2) * Wq y j :=
      funext fun y ↦ by
        dsimp only [w₀, tildew]; rw [cW0_apply]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rfl
    rw [partialDeriv_apply, hw_comp,
      fderiv_fun_add (hdη2.fun_mul hdtw) (hd1m.fun_mul hdWq),
      fderiv_fun_mul hdη2 hdtw, fderiv_fun_mul hd1m hdWq,
      fderiv_fun_sub (differentiableAt_const (1 : ℝ)) hdη2, fderiv_const_apply, zero_sub]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, ← partialDeriv_apply]
    dsimp only [e]; linear_combination hcross
  have hsym_zero : (e • symGrad tildew x + (1 - e) • symGrad Wq x - symGrad w₀ x) r s = 0 := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, symGrad_apply,
      ← partialDeriv_apply, hw₀_pd r s, hw₀_pd s r]
    ring
  obtain ⟨hbl1, _, _⟩ := ball_subset_of_gt_54d2 hd hs hxΩ hx54
  have hl_err_nn : 0 ≤ σ * δ₂ / C_err := by positivity
  have ht1_bnd : |(e • (cA ψ vb x - tildeA)) r s| ≤ (Mψ + Mb ^ 2) * (σ * δ₂ / C_err) := by
    have hA_cd : ContDiffOn ℝ 1 (fun z ↦ cA ψ vb z r s) Ω := by
      have hvb_cd : ContDiffOn ℝ 2 vb Ω :=
        (hd.hvbh.analyticOnNhd.contDiffOn_of_completeSpace).of_le le_top
      have hdb : ∀ i : Fin n, ContDiffOn ℝ 1 (partialDeriv i vb) Ω := fun i ↦ by
        rw [partialDeriv_def]; exact ((hvb_cd.fderiv_of_isOpen hd.hΩ (m := 1) le_rfl).clm_apply
          contDiffOn_const).of_le le_rfl
      simp_rw [show (fun z ↦ cA ψ vb z r s) = fun z ↦
          ψ z * (1 : Matrix (Fin n) (Fin n) ℝ) r s +
            (1 / 2 : ℝ) * (partialDeriv r vb z * partialDeriv s vb z) from funext fun z ↦ by
        simp only [cA_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gradOuter_apply]]
      exact (hd.hψd.mul contDiffOn_const).add (contDiffOn_const.mul ((hdb r).mul (hdb s)))
    have hA_fd : ∀ z ∈ Metric.closedBall x l, ‖fderiv ℝ (fun y ↦ cA ψ vb y r s) z‖ ≤ Mψ + Mb ^ 2 :=
      fun z hz ↦ by
        have hzΩ := hbl1 hz
        have hvb_cd : ContDiffOn ℝ 2 vb Ω :=
          (hd.hvbh.analyticOnNhd.contDiffOn_of_completeSpace).of_le le_top
        have hψz : DifferentiableAt ℝ ψ z :=
          (hd.hψd.differentiableOn one_ne_zero).differentiableAt (hd.hΩ.mem_nhds hzΩ)
        have hdr : DifferentiableAt ℝ (partialDeriv r vb) z :=
          ((contDiffOn_partialDeriv hd.hΩ hvb_cd r).differentiableOn one_ne_zero).differentiableAt
            (hd.hΩ.mem_nhds hzΩ)
        have hds : DifferentiableAt ℝ (partialDeriv s vb) z :=
          ((contDiffOn_partialDeriv hd.hΩ hvb_cd s).differentiableOn one_ne_zero).differentiableAt
            (hd.hΩ.mem_nhds hzΩ)
        have h1rs : |(1 : Matrix (Fin n) (Fin n) ℝ) r s| ≤ 1 := by
          by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
        have hfun : (fun y ↦ cA ψ vb y r s) = fun y ↦
            ((1 : Matrix (Fin n) (Fin n) ℝ) r s) * ψ y +
              (1 / 2 : ℝ) * (partialDeriv r vb y * partialDeriv s vb y) := funext fun y ↦ by
          simp only [cA_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gradOuter_apply,
            mul_comm]
        have hsum : HasFDerivAt (fun y ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) r s) * ψ y +
              (1 / 2 : ℝ) * (partialDeriv r vb y * partialDeriv s vb y))
            (((1 : Matrix (Fin n) (Fin n) ℝ) r s) • fderiv ℝ ψ z +
              (1 / 2 : ℝ) • (partialDeriv r vb z • fderiv ℝ (partialDeriv s vb) z +
                partialDeriv s vb z • fderiv ℝ (partialDeriv r vb) z)) z := by
          change HasFDerivAt ((fun y ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) r s) * ψ y) +
              (1 / 2 : ℝ) • (partialDeriv r vb * partialDeriv s vb)) _ z
          exact (hψz.hasFDerivAt.const_mul ((1 : Matrix (Fin n) (Fin n) ℝ) r s)).add
            ((hdr.hasFDerivAt.mul hds.hasFDerivAt).const_smul (1 / 2 : ℝ))
        rw [hfun, hsum.fderiv]
        have htψ : ‖(1 : Matrix (Fin n) (Fin n) ℝ) r s • fderiv ℝ ψ z‖ ≤ Mψ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul h1rs (hd.hψb z hzΩ).2 (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        have hpr := (abs_partialDeriv_le vb z r).trans (hd.hvbb z hzΩ).2.1
        have hps := (abs_partialDeriv_le vb z s).trans (hd.hvbb z hzΩ).2.1
        have hdpr := norm_fderiv_partialDeriv_le hd.hΩ hvb_cd hzΩ (hd.hvbb z hzΩ).2.2 r
        have hdps := norm_fderiv_partialDeriv_le hd.hΩ hvb_cd hzΩ (hd.hvbb z hzΩ).2.2 s
        have hprod : ‖partialDeriv r vb z • fderiv ℝ (partialDeriv s vb) z +
            partialDeriv s vb z • fderiv ℝ (partialDeriv r vb) z‖ ≤ 2 * Mb ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |partialDeriv r vb z| * ‖fderiv ℝ (partialDeriv s vb) z‖ ≤ Mb ^ 2 := by
            simpa [sq] using mul_le_mul hpr hdps (norm_nonneg _) hMb0.le
          have h2 : |partialDeriv s vb z| * ‖fderiv ℝ (partialDeriv r vb) z‖ ≤ Mb ^ 2 := by
            simpa [sq] using mul_le_mul hps hdpr (norm_nonneg _) hMb0.le
          linarith only [h1, h2]
        have hhalf : ‖(1 / 2 : ℝ) • (partialDeriv r vb z • fderiv ℝ (partialDeriv s vb) z +
            partialDeriv s vb z • fderiv ℝ (partialDeriv r vb) z)‖ ≤ Mb ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
          linarith only [hprod]
        exact (norm_add_le _ _).trans (add_le_add htψ hhalf)
    have htA_eq : tildeA r s = mollifyScalar l (fun z ↦ cA ψ vb z r s) x := by
      dsimp only [tildeA]; rw [Matrix.of_apply]
      exact (mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hbl1).self_of_nhds
    have herrA : |cA ψ vb x r s - tildeA r s| ≤ (Mψ + Mb ^ 2) * l := by
      rw [htA_eq, abs_sub_comm]
      exact abs_mollifyScalar_sub_le_of_fderiv hl hd.hΩ hbl1 hA_cd hA_fd
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul hη_I.2.2.1 herrA (abs_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hl_err (by positivity))
  have ht2_bnd : |(((1 - e) * e₂ * (ψ x - tildeψ₁ x)) •
      (1 : Matrix (Fin n) (Fin n) ℝ)) r s| ≤ Mψ * (σ * δ₂ / C_err) := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    have h1rs : |(1 : Matrix (Fin n) (Fin n) ℝ) r s| ≤ 1 := by
      by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
    by_cases hlt : ψ x < (5 / 4 : ℝ) * δ₁
    · obtain ⟨_, _, _, _, _, htψ₁, _⟩ := cutoffStep_lo_nhds hd hs hxΩ hx54 hlt.le
      have herrψ : |ψ x - tildeψ₁ x| ≤ Mψ * l := by
        dsimp only [tildeψ₁]; rw [htψ₁.self_of_nhds, abs_sub_comm]
        exact abs_mollifyScalar_sub_le_of_fderiv hl hd.hΩ hbl1 hd.hψd
          fun z hz ↦ (hd.hψb z (hbl1 hz)).2
      have hcoef : |(1 - e) * e₂| ≤ 1 := by
        have he1 : e ≤ 1 := hη_I.2.2.1
        have h1me : 0 ≤ 1 - e := hη_I.2.2.2
        have he2_0 : 0 ≤ e₂ := sq_nonneg _
        have he2_1 : e₂ ≤ 1 := hη2_I.2.2.1
        rw [abs_mul, abs_of_nonneg h1me, abs_of_nonneg he2_0]
        exact (mul_le_mul (sub_le_self 1 (sq_nonneg _)) he2_1 he2_0 zero_le_one).trans_eq
          (mul_one _)
      have hsub : |(1 - e) * e₂ * (ψ x - tildeψ₁ x)| ≤ Mψ * l := by
        rw [abs_mul]
        exact (mul_le_mul hcoef herrψ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul hsub h1rs (abs_nonneg _) (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hl_err hMψ0.le)
    · have h1 : η x = 1 := levelSetCutoff_eq_one_of_ge (a := (9 / 8 : ℝ) * δ₁)
        (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt hxΩ (not_lt.mp hlt)
      simp only [e, h1, one_pow, sub_self, zero_mul, abs_zero]
      exact mul_nonneg hMψ0.le hl_err_nn
  have ht3_bnd : |(e • ((1 / 2 : ℝ) • gradOuter tildev x) +
      (1 - e) • ((1 / 2 : ℝ) • gradOuter Vq x) - (1 / 2 : ℝ) • gradOuter v₀ x) r s| ≤
      (Mb ^ 2 + 512 * bumpCm n ^ 2 * Mψ) * (σ * δ₂ / C_err) := by
    let u_r := partialDeriv r tildev x; let u_s := partialDeriv s tildev x
    let q_r := partialDeriv r Vq x; let q_s := partialDeriv s Vq x
    let g_r := (tildev x - Vq x) * partialDeriv r (fun y ↦ η y ^ 2) x
    let g_s := (tildev x - Vq x) * partialDeriv s (fun y ↦ η y ^ 2) x
    let p_r := e * u_r + (1 - e) * q_r; let p_s := e * u_s + (1 - e) * q_s
    have halg : (e • ((1 / 2 : ℝ) • gradOuter tildev x) +
        (1 - e) • ((1 / 2 : ℝ) • gradOuter Vq x) - (1 / 2 : ℝ) • gradOuter v₀ x) r s =
        (1 / 2 : ℝ) * (e * (1 - e) * (u_r - q_r) * (u_s - q_s)) -
          (1 / 2 : ℝ) * (p_r * g_s + g_r * p_s + g_r * g_s) := by
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        gradOuter_apply, hv₀_pd r, hv₀_pd s]
      dsimp only [u_r, u_s, q_r, q_s, g_r, g_s, p_r, p_s]; ring
    rw [halg]
    by_cases hlo : ψ x ≤ (9 / 8 : ℝ) * δ₁
    · have h0 : η x = 0 := levelSetCutoff_eq_zero_of_le (a := (9 / 8 : ℝ) * δ₁)
        (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt (Or.inr hlo)
      have hfd := hη2_fd x hxΩ (Or.inl ⟨hxΩ, hlo⟩)
      have he0 : e = 0 := by simp [e, h0]
      have hgr0 : g_r = 0 := by simp [g_r, partialDeriv_apply, hfd]
      have hgs0 : g_s = 0 := by simp [g_s, partialDeriv_apply, hfd]
      have hz : (1 / 2 : ℝ) * (e * (1 - e) * (u_r - q_r) * (u_s - q_s)) -
          (1 / 2 : ℝ) * (p_r * g_s + g_r * p_s + g_r * g_s) = 0 := by
        rw [he0, hgr0, hgs0]; ring
      rw [hz, abs_zero]; exact mul_nonneg (by positivity) hl_err_nn
    · by_cases hhi : (5 / 4 : ℝ) * δ₁ ≤ ψ x
      · have h1 : η x = 1 := levelSetCutoff_eq_one_of_ge (a := (9 / 8 : ℝ) * δ₁)
          (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
          (fun z hz ↦ (hd.hψb z hz).2) (by positivity) h1_lt hxΩ hhi
        have hfd := hη2_fd x hxΩ (Or.inr ⟨hxΩ, hhi⟩)
        have he1 : e = 1 := by simp [e, h1]
        have hgr0 : g_r = 0 := by simp [g_r, partialDeriv_apply, hfd]
        have hgs0 : g_s = 0 := by simp [g_s, partialDeriv_apply, hfd]
        have hz : (1 / 2 : ℝ) * (e * (1 - e) * (u_r - q_r) * (u_s - q_s)) -
            (1 / 2 : ℝ) * (p_r * g_s + g_r * p_s + g_r * g_s) = 0 := by
          rw [he1, hgr0, hgs0]; ring
        rw [hz, abs_zero]; exact mul_nonneg (by positivity) hl_err_nn
      · push Not at hlo hhi
        obtain ⟨hball_lo, hVq_ev, _, htv_ev, _, _, hvb_d2⟩ :=
          cutoffStep_lo_nhds hd hs hxΩ hx54 hhi.le
        have hvb_cd : ContDiffOn ℝ 2 vb Ω :=
          (hd.hvbh.analyticOnNhd.contDiffOn_of_completeSpace).of_le le_top
        have hmvb_li : LocallyIntegrable (Ω.indicator vb) volume :=
          locallyIntegrable_indicator_open_of_bounded hd.hΩ (hd.hvbc.mono subset_closure)
            ⟨Mb, fun z hz ↦ by simpa only [Real.norm_eq_abs] using (hd.hvbb z hz).1⟩
        have hmvb_d : DifferentiableAt ℝ (mollifyScalar l vb) x :=
          ((contDiff_mollifyScalar hl hmvb_li).contDiffAt.congr_of_eventuallyEq
            (mollifyScalar_indicator_eventuallyEq vb hl hd.hΩ hbl1).symm).differentiableAt
            (by simp)
        have hduq : ∀ i : Fin n, |partialDeriv i tildev x - partialDeriv i Vq x| ≤ Mb * l :=
          fun i ↦ by
            have hvb_d :=
              (hvb_cd.differentiableOn two_ne_zero).differentiableAt (hd.hΩ.mem_nhds hxΩ)
            rw [partialDeriv_congr_nhds i htv_ev, partialDeriv_congr_nhds i hVq_ev,
              ← partialDeriv_sub i hmvb_d hvb_d]
            refine (abs_partialDeriv_le (mollifyScalar l vb - vb) x i).trans ?_
            rw [fderiv_sub hmvb_d hvb_d]
            exact norm_fderiv_mollifyScalar_sub_le_of_d2 hl hd.hΩ hbl1 hvb_cd
              fun z hz ↦ (hd.hvbb z (hbl1 hz)).2.2
        have hpart1 : |(1 / 2 : ℝ) * (e * (1 - e) * (u_r - q_r) * (u_s - q_s))| ≤
            Mb ^ 2 * (σ * δ₂ / C_err) := by
          have he_nn : 0 ≤ e := sq_nonneg _
          have he_le1 : e ≤ 1 := hη_I.2.2.1
          have h1me_nn : 0 ≤ 1 - e := hη_I.2.2.2
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg he_nn, abs_of_nonneg h1me_nn]
          have hee : e * (1 - e) ≤ 1 :=
            (mul_le_mul he_le1 (sub_le_self 1 he_nn) h1me_nn zero_le_one).trans_eq (mul_one _)
          have hll : l * l ≤ l := mul_le_of_le_one_right hl.le hl_1
          calc (1 / 2 : ℝ) * (e * (1 - e) * |u_r - q_r| * |u_s - q_s|)
              ≤ 1 * (1 * (Mb * l) * (Mb * l)) := by
                gcongr; exacts [by norm_num, hduq r, hduq s]
            _ = Mb ^ 2 * (l * l) := by ring
            _ ≤ Mb ^ 2 * l := mul_le_mul_of_nonneg_left hll (sq_nonneg Mb)
            _ ≤ Mb ^ 2 * (σ * δ₂ / C_err) := mul_le_mul_of_nonneg_left hl_err (sq_nonneg Mb)
        have hR32 : 4 * Mψ / ((5 / 4 : ℝ) * δ₁ - (9 / 8 : ℝ) * δ₁) ≤ 32 * Mψ / δ₁ :=
          le_of_eq (by ring)
        have hη_sq_1 : ‖fderiv ℝ (fun y ↦ η y ^ 2) x‖ ≤ 8 * bumpCm n ^ 2 * (32 * Mψ / δ₁) := by
          rw [← norm_iteratedFDeriv_one]
          have h2 := (levelSetCutoff_rpow_sq_le (Ω := Ω) (ψ := ψ) (a := (9 / 8 : ℝ) * δ₁)
            (b := (5 / 4 : ℝ) * δ₁) hd.hΩ hd.hψd hMψ0 (by positivity) h1_lt h1_ba
            hR32 (by positivity) x 1 (by decide)).2
          rw [pow_one] at h2; exact h2
        have htv_vq : |tildev x - Vq x| ≤ δ₁ ^ (1 / 2 : ℝ) * l := by
          dsimp only [tildev]
          rw [htv_ev.self_of_nhds, hVq_ev.self_of_nhds]
          have h1 := abs_mollifyScalar_sub_le_of_d2 hl hd.hΩ hbl1 hvb_cd hvb_d2
          calc |mollifyScalar l vb x - vb x| ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 * l ^ 2 := h1
            _ = δ₁ ^ (1 / 2 : ℝ) * l * (mu0 * l) := by ring
            _ ≤ δ₁ ^ (1 / 2 : ℝ) * l * 1 := by gcongr
            _ = δ₁ ^ (1 / 2 : ℝ) * l := mul_one _
        let B_g := 256 * bumpCm n ^ 2 * Mψ
        have hBg_nn : 0 ≤ B_g := by positivity
        have hδ₁_inv_sq : δ₁⁻¹ * δ₁ ^ (1 / 2 : ℝ) = δ₁ ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one δ₁, ← Real.rpow_add hδ₁]; norm_num
        have hg_le : ∀ i : Fin n,
            |(tildev x - Vq x) * partialDeriv i (fun y ↦ η y ^ 2) x| ≤
              B_g * (δ₁ ^ (-(1 / 2 : ℝ)) * l) := fun i ↦ by
          rw [abs_mul]
          have hd1 := (abs_partialDeriv_le (fun y ↦ η y ^ 2) x i).trans hη_sq_1
          calc |tildev x - Vq x| * |partialDeriv i (fun y ↦ η y ^ 2) x|
              ≤ (δ₁ ^ (1 / 2 : ℝ) * l) * (8 * bumpCm n ^ 2 * (32 * Mψ / δ₁)) :=
                mul_le_mul htv_vq hd1 (abs_nonneg _) (by positivity)
            _ = B_g * ((δ₁⁻¹ * δ₁ ^ (1 / 2 : ℝ)) * l) := by dsimp [B_g]; ring
            _ = B_g * (δ₁ ^ (-(1 / 2 : ℝ)) * l) := by rw [hδ₁_inv_sq]
        have hK1_rt : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hK1
        have hBg_Cerr : B_g ≤ C_err := by
          have hnn : 0 ≤ (N : ℝ) * (C_a * (C_v0 + (N : ℝ) * 48 * C_a) + 2 * C_a ^ 2 * C_l / σ) :=
            by positivity
          have hbm : 0 ≤ bumpCm n ^ 2 * Mψ := by positivity
          dsimp [B_g]; linarith only [hCerr_ge, hMψ0, sq_nonneg Mb, hnn, hbm]
        have hdl_err : δ₁ ^ (-(1 / 2 : ℝ)) * l ≤ σ * δ₂ / C_err := by
          calc δ₁ ^ (-(1 / 2 : ℝ)) * l = 1 * (δ₁ ^ (-(1 / 2 : ℝ)) * l) := (one_mul _).symm
            _ ≤ Real.sqrt K * (δ₁ ^ (-(1 / 2 : ℝ)) * l) := by gcongr
            _ = Real.sqrt K * δ₁ ^ (-(1 / 2 : ℝ)) * l := by ring
            _ ≤ σ * δ₂ / C_err := hKl_err
        have hg_one : ∀ i : Fin n,
            |(tildev x - Vq x) * partialDeriv i (fun y ↦ η y ^ 2) x| ≤ 1 := fun i ↦ by
          have h1 := (hg_le i).trans (mul_le_mul_of_nonneg_left hdl_err hBg_nn)
          have h2 : B_g * (σ * δ₂ / C_err) ≤ σ * δ₂ := by
            rw [mul_div_assoc', mul_comm B_g, div_le_iff₀ hCerr_pos]
            exact mul_le_mul_of_nonneg_left hBg_Cerr (by positivity)
          have hδ₂_1 : δ₂ ≤ 1 := hδ₂_le.trans
            ((mul_le_of_le_one_left hδ₁.le hσ_le1).trans (hδ₁_σ.trans hσ_le1))
          have hsd1 : σ * δ₂ ≤ 1 :=
            (mul_le_mul hσ_le1 hδ₂_1 hδ₂.le zero_le_one).trans_eq (mul_one _)
          exact h1.trans (h2.trans hsd1)
        have hp_le : ∀ i : Fin n, |e * partialDeriv i tildev x + (1 - e) * partialDeriv i Vq x| ≤
            Real.sqrt K := fun i ↦ by
          have hqi : |partialDeriv i Vq x| ≤ Real.sqrt K :=
            (abs_partialDeriv_le Vq x i).trans (hs.hVW1 x hxΩ).2.1
          have hui : |partialDeriv i tildev x| ≤ Real.sqrt K := by
            dsimp only [tildev]
            have hpd := (mollify_indicator_derivs hd hs hbl1).1 Vq hs.hVq_d i
            rw [hpd, (mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hbl1).self_of_nhds]
            exact abs_mollifyScalar_le hl fun z hz ↦
              (abs_partialDeriv_le Vq z i).trans (hs.hVW1 z (hbl1 hz)).2.1
          have he_nn : 0 ≤ e := sq_nonneg _
          have h1me_nn : 0 ≤ 1 - e := hη_I.2.2.2
          calc |e * partialDeriv i tildev x + (1 - e) * partialDeriv i Vq x|
              ≤ |e * partialDeriv i tildev x| + |(1 - e) * partialDeriv i Vq x| :=
                abs_add_le _ _
            _ = e * |partialDeriv i tildev x| + (1 - e) * |partialDeriv i Vq x| := by
                rw [abs_mul, abs_mul, abs_of_nonneg he_nn, abs_of_nonneg h1me_nn]
            _ ≤ e * Real.sqrt K + (1 - e) * Real.sqrt K := by gcongr
            _ = Real.sqrt K := by ring
        have hpart2 : |(1 / 2 : ℝ) * (p_r * g_s + g_r * p_s + g_r * g_s)| ≤
            (512 * bumpCm n ^ 2 * Mψ) * (σ * δ₂ / C_err) := by
          have hpr_g : |p_r * g_s| ≤ Real.sqrt K * (B_g * (δ₁ ^ (-(1 / 2 : ℝ)) * l)) := by
            rw [abs_mul]; exact mul_le_mul (hp_le r) (hg_le s) (abs_nonneg _) (Real.sqrt_nonneg _)
          have hgp_s : |g_r * p_s| ≤ Real.sqrt K * (B_g * (δ₁ ^ (-(1 / 2 : ℝ)) * l)) := by
            rw [abs_mul, mul_comm (Real.sqrt K)]
            exact mul_le_mul (hg_le r) (hp_le s) (abs_nonneg _) (by positivity)
          have hgg : |g_r * g_s| ≤ B_g * (δ₁ ^ (-(1 / 2 : ℝ)) * l) := by
            rw [abs_mul]
            exact (mul_le_mul (hg_le r) (hg_one s) (abs_nonneg _) (by positivity)).trans_eq
              (mul_one _)
          have hsum2 : |p_r * g_s + g_r * p_s| ≤
              2 * B_g * (Real.sqrt K * δ₁ ^ (-(1 / 2 : ℝ)) * l) :=
            (abs_add_le _ _).trans ((add_le_add hpr_g hgp_s).trans_eq (by ring))
          have htri : |p_r * g_s + g_r * p_s + g_r * g_s| ≤
              2 * B_g * (Real.sqrt K * δ₁ ^ (-(1 / 2 : ℝ)) * l) +
                B_g * (δ₁ ^ (-(1 / 2 : ℝ)) * l) :=
            (abs_add_le _ _).trans (add_le_add hsum2 hgg)
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          calc (1 / 2 : ℝ) * |p_r * g_s + g_r * p_s + g_r * g_s|
              ≤ (1 / 2 : ℝ) * (2 * B_g * (Real.sqrt K * δ₁ ^ (-(1 / 2 : ℝ)) * l) +
                  B_g * (δ₁ ^ (-(1 / 2 : ℝ)) * l)) := by gcongr
            _ ≤ (1 / 2 : ℝ) * (2 * B_g * (σ * δ₂ / C_err) + B_g * (σ * δ₂ / C_err)) := by
                gcongr
            _ ≤ (2 * B_g) * (σ * δ₂ / C_err) := by linarith only [mul_nonneg hBg_nn hl_err_nn]
            _ = (512 * bumpCm n ^ 2 * Mψ) * (σ * δ₂ / C_err) := by dsimp [B_g]; ring
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans
          (by rw [abs_neg]; exact (add_le_add hpart1 hpart2).trans_eq (by ring))
  have hδ₁_sq : δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ) = δ₁ :=
    (Real.rpow_add hδ₁ _ _).symm.trans (by norm_num)
  have hC_v2_nn : 0 ≤ C_v0 + (N : ℝ) * 48 * C_a := by positivity
  have herr_sum : |(∑ i : Fin N, Matrix.of (corrugationError (a i) (ξ i) (μ i)
      (step i.castSucc).1 x)) r s| ≤
      ((N : ℝ) * (C_a * (C_v0 + (N : ℝ) * 48 * C_a) + 2 * C_a ^ 2 * C_l / σ)) *
        (σ * δ₂ / C_err) := by
    have herr_i : ∀ i : Fin N,
        |corrugationError (a i) (ξ i) (μ i) (step i.castSucc).1 x r s| ≤
          (C_a * (C_v0 + (N : ℝ) * 48 * C_a) + 2 * C_a ^ 2 * C_l / σ) * (σ * δ₂ / C_err) :=
      fun i ↦ by
        have hμi_pos := zero_lt_one.trans_le (hμ_ge i)
        have hlinv_eq : l⁻¹ = C_l / σ * mu0 := calc
          l⁻¹ = (mu0 * l)⁻¹ * mu0 := by field_simp [hl.ne', hmu0.ne']
          _ = (σ / C_l)⁻¹ * mu0 := by rw [hmu0_l]
          _ = C_l / σ * mu0 := by rw [inv_div]
        have hmu0_le : mu0 ≤ stepFreq mu0 lam1 N i.1 := by
          conv_lhs => rw [← stepFreq_zero mu0 lam1 N]
          exact stepFreq_mono hmu0 hmu0_lam1 N (Nat.zero_le i.1)
        have hmu_div : mu0 / μ i ≤ σ * δ₂ / (C_err * δ₁) :=
          (div_le_div_of_nonneg_right hmu0_le hμi_pos.le).trans (hratio i)
        have ha1_mu : ‖fderiv ℝ (a i) x‖ ≤ (C_a * C_l / σ) * δ₁ ^ (1 / 2 : ℝ) * mu0 :=
          (ha1 i).trans_eq (by rw [hlinv_eq]; ring)
        have hp1_i : (μ i)⁻¹ * ‖fderiv ℝ (a i) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left (ha1 i) (inv_nonneg.mpr hμi_pos.le)
          calc (μ i)⁻¹ * ‖fderiv ℝ (a i) x‖
              ≤ (μ i)⁻¹ * (C_a * δ₁ ^ (1 / 2 : ℝ) * l⁻¹) := h1
            _ = C_a * δ₁ ^ (1 / 2 : ℝ) * (l⁻¹ / μ i) := by ring
            _ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one hμi_pos).mpr (hlinv_le i)) (by positivity)
            _ = C_a * δ₁ ^ (1 / 2 : ℝ) := mul_one _
        have hprod : ∀ {C₂ M p q : ℝ}, 0 ≤ C₂ → 0 ≤ q → p ≤ C_a * δ₁ ^ (1 / 2 : ℝ) →
            q ≤ C₂ * δ₁ ^ (1 / 2 : ℝ) * M → M / μ i ≤ σ * δ₂ / (C_err * δ₁) →
            (μ i)⁻¹ * p * q ≤ C_a * C₂ * (σ * δ₂ / C_err) := fun {C₂ M p q} _ hq0 hp hq hM ↦ by
          rw [mul_assoc (μ i)⁻¹, inv_mul_eq_div]
          calc p * q / μ i
              ≤ (C_a * δ₁ ^ (1 / 2 : ℝ)) * (C₂ * δ₁ ^ (1 / 2 : ℝ) * M) / μ i :=
                div_le_div_of_nonneg_right (mul_le_mul hp hq hq0 (by positivity)) hμi_pos.le
            _ = C_a * C₂ * (δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ)) * (M / μ i) := by ring
            _ = C_a * C₂ * δ₁ * (M / μ i) := by rw [hδ₁_sq]
            _ ≤ C_a * C₂ * δ₁ * (σ * δ₂ / (C_err * δ₁)) :=
                mul_le_mul_of_nonneg_left hM (by positivity)
            _ = C_a * C₂ * (σ * δ₂ / C_err) := by field_simp
        have ht1 := hprod hC_v2_nn (norm_nonneg _) (ha0 i) (hstep_d2 i) (hratio i)
        have ht2 := hprod (by positivity : 0 ≤ C_a * C_l / σ) (norm_nonneg _) (ha0 i) ha1_mu
          hmu_div
        have ht3 := (by ring : (μ i)⁻¹ ^ 2 * ‖fderiv ℝ (a i) x‖ ^ 2 =
            (μ i)⁻¹ * ((μ i)⁻¹ * ‖fderiv ℝ (a i) x‖) * ‖fderiv ℝ (a i) x‖) ▸
          hprod (by positivity : 0 ≤ C_a * C_l / σ) (norm_nonneg _) hp1_i ha1_mu hmu_div
        exact (abs_corrugationError_le (a i) (step i.castSucc).1 x r s (hξ_norm i) hμi_pos).trans
          ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
    rw [Matrix.sum_apply]
    simp only [Matrix.of_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ herr_i i).trans ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hD_next]
  simp only [Matrix.add_apply, hsym_zero, add_zero]
  set t1 := (e • (cA ψ vb x - tildeA)) r s
  set t2 := (((1 - e) * e₂ * (ψ x - tildeψ₁ x)) • (1 : Matrix (Fin n) (Fin n) ℝ)) r s
  set t3 := (e • ((1 / 2 : ℝ) • gradOuter tildev x) + (1 - e) • ((1 / 2 : ℝ) • gradOuter Vq x) -
    (1 / 2 : ℝ) • gradOuter v₀ x) r s
  set t4 := (∑ i : Fin N, Matrix.of (corrugationError (a i) (ξ i) (μ i) (step i.castSucc).1 x)) r s
  have htri : |t1 + t2 + t3 + t4| ≤
      (Mψ + Mb ^ 2 + Mψ + (Mb ^ 2 + 512 * bumpCm n ^ 2 * Mψ) +
        (N : ℝ) * (C_a * (C_v0 + (N : ℝ) * 48 * C_a) + 2 * C_a ^ 2 * C_l / σ)) *
          (σ * δ₂ / C_err) := by
    calc |t1 + t2 + t3 + t4| ≤ |t1 + t2 + t3| + |t4| := abs_add_le _ _
      _ ≤ |t1 + t2| + |t3| + |t4| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|t1| + |t2|) + |t3| + |t4| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ ((Mψ + Mb ^ 2) * (σ * δ₂ / C_err) + Mψ * (σ * δ₂ / C_err)) +
            (Mb ^ 2 + 512 * bumpCm n ^ 2 * Mψ) * (σ * δ₂ / C_err) +
            ((N : ℝ) * (C_a * (C_v0 + (N : ℝ) * 48 * C_a) + 2 * C_a ^ 2 * C_l / σ)) *
              (σ * δ₂ / C_err) :=
          add_le_add (add_le_add (add_le_add ht1_bnd ht2_bnd) ht3_bnd) herr_sum
      _ = _ := by ring
  refine htri.trans ?_
  calc (Mψ + Mb ^ 2 + Mψ + (Mb ^ 2 + 512 * bumpCm n ^ 2 * Mψ) +
          (N : ℝ) * (C_a * (C_v0 + (N : ℝ) * 48 * C_a) + 2 * C_a ^ 2 * C_l / σ)) *
          (σ * δ₂ / C_err)
      ≤ C_err * (σ * δ₂ / C_err) := by gcongr; linarith only [hCerr_ge]
    _ = σ * δ₂ := by field_simp

end BasePairAndDeficit

end Papers.arxiv_2403_09356
end
end
