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

public import Papers.arxiv_2403_09356.CutoffStepTwo

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.arxiv_2403_09356.ConvexIntegrationProp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Section 4 Cut-off Convex Integration Stage Induction

Formalizes Proposition `\ref{prop2}` (`main.tex`, Section 4, Step 3,
lines 1039–1428), updating admissible stage-`q` pairs `(V_q, W_q)` preserving the boundary datum
`v^b` near `\partial\Omega` to admissible stage-`(q+1)` pairs `(V_{q+1}, W_{q+1})`.

## Main declarations

* `Papers.«arxiv-2403.09356».prop2`: one-stage cut-off convex integration proposition producing
  universal constants `(\sigma, K_0, C_l, C_{\mathrm{cut}}, C_{\mathrm{err}})` that advance any
  admissible stage-`q` pair `(V_q, W_q)` satisfying `StageAssm` to `(V_{q+1}, W_{q+1})`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`), Section 4, Step 3
(`lines 1039–1428`, `\label{ccc}`, `\label{prop2}`).

## Formalization notes

In `main.tex` lines 1330–1332, the term
`\frac{1}{2}\eta^2(1-\eta^2)\nabla(\tilde v - V_q) \otimes \nabla(\tilde v - V_q)` is asserted
to vanish identically because `V_q = 0` on `\Omega \setminus \tilde\Omega_{q+1}`, whereas
`\eqref{prop2.a4}` sets `V_q = v^b` there. On `0 < \eta < 1` `cutoffStep_next_deficit_bound` bounds
this term directly by `M_b^2 l \le M_b^2 \sigma \delta_2 / C_{\mathrm{err}}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356

open InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Matrix NNReal Topology

section CutOffStageProposition

private def prop2_BK (N : ℕ) (C_a C_v0 : ℝ) : ℝ :=
  let C_v2 := C_v0 + (N : ℝ) * 48 * C_a
  let C_v3 := C_v0 + (N : ℝ) * 512 * C_a
  ((N : ℝ) * C_a + 1) + ((N : ℝ) * (4 * C_a) + 2) +
  ((N : ℝ) * C_a * (2 + (N : ℝ) * (4 * C_a) + C_a) + 1) +
  (2 * (N : ℝ) * (2 * C_a * (2 + (N : ℝ) * (4 * C_a)) + C_a * C_v2 + 2 * C_a ^ 2) + 1) +
  C_v2 +
  (C_v0 + 16 * (N : ℝ) * (3 * C_a * (2 + (N : ℝ) * (4 * C_a)) + 2 * C_a * C_v2 +
    2 * C_a * C_v3 + 4 * C_a ^ 2))

private lemma prop2_K_bounds {N : ℕ} {C_a C_v0 K : ℝ} (hCa : 0 ≤ C_a) (hCv0 : 0 ≤ C_v0)
    (hK : (2 + 48 * (N : ℝ) * C_a + prop2_BK N C_a C_v0) ^ 2 ≤ K) :
    let C_v2 := C_v0 + (N : ℝ) * 48 * C_a
    let C_v3 := C_v0 + (N : ℝ) * 512 * C_a
    (N : ℝ) * C_a + 1 ≤ K ∧ (N : ℝ) * (4 * C_a) + 2 ≤ K ∧
    (N : ℝ) * C_a * (Real.sqrt K + 2 + (N : ℝ) * (4 * C_a) + C_a) + 1 ≤ K ∧
    (N : ℝ) * (2 * (2 * C_a * (Real.sqrt K + 2 + (N : ℝ) * (4 * C_a)) +
      C_a * C_v2 + 2 * C_a ^ 2)) + 1 ≤ K ∧
    C_v2 ≤ K ∧
    C_v0 + (N : ℝ) * (16 * (3 * C_a * (Real.sqrt K + 2 + (N : ℝ) * (4 * C_a)) +
      2 * C_a * C_v2 + 2 * C_a * C_v3 + 4 * C_a ^ 2)) ≤ K := by
  intro C_v2 C_v3
  set B_K := prop2_BK N C_a C_v0
  have hBK_nn : 0 ≤ B_K := by dsimp only [B_K, prop2_BK]; positivity
  have h48_nn : 0 ≤ 48 * (N : ℝ) * C_a := by positivity
  have hK_pos : 0 < K := lt_of_lt_of_le (sq_pos_of_pos (by linarith only [h48_nn, hBK_nn])) hK
  have hsqrt_ge : 2 + 48 * (N : ℝ) * C_a + B_K ≤ Real.sqrt K := Real.le_sqrt_of_sq_le hK
  have hsqrt_1 : 1 ≤ Real.sqrt K := by linarith only [hsqrt_ge, h48_nn, hBK_nn]
  have hMK_sq : 48 * (N : ℝ) * C_a * Real.sqrt K + B_K ≤ K := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith only [hsqrt_ge] : 48 * (N : ℝ) * C_a + B_K ≤ Real.sqrt K) (Real.sqrt_nonneg K)
    linarith only [h1, le_mul_of_one_le_right hBK_nn hsqrt_1, Real.mul_self_sqrt hK_pos.le]
  have hp1 : 0 ≤ (N : ℝ) * C_a + 1 := by positivity
  have hp2 : 0 ≤ (N : ℝ) * (4 * C_a) + 2 := by positivity
  have hp3 : 0 ≤ (N : ℝ) * C_a * (2 + (N : ℝ) * (4 * C_a) + C_a) + 1 := by positivity
  have hp4 : 0 ≤ 2 * (N : ℝ) * (2 * C_a * (2 + (N : ℝ) * (4 * C_a)) +
      C_a * C_v2 + 2 * C_a ^ 2) + 1 := by dsimp only [C_v2]; positivity
  have hp5 : 0 ≤ C_v2 := by dsimp only [C_v2]; positivity
  have hp6 : 0 ≤ C_v0 + 16 * (N : ℝ) * (3 * C_a * (2 + (N : ℝ) * (4 * C_a)) +
      2 * C_a * C_v2 + 2 * C_a * C_v3 + 4 * C_a ^ 2) := by
    dsimp only [C_v2, C_v3]; positivity
  have hNC_nn := mul_nonneg (by positivity : 0 ≤ (N : ℝ) * C_a) (Real.sqrt_nonneg K)
  dsimp only [B_K, prop2_BK, C_v2] at hMK_sq hp5 ⊢
  exact ⟨by linarith, by linarith, by nlinarith, by nlinarith, by linarith, by nlinarith⟩

/-- One-stage cut-off convex integration proposition from Section 4 of `arXiv:2403.09356`
(Proposition `\ref{prop2}`, lines 1045–1428): given `n > 0` and domain bounds `1 ≤ Mψ, Mb`,
there exist universal constants `σ ∈ (0, 1/6]`, `K₀ > 1`, `C_l ≥ 1`, `C_cut ≥ 1`, and `C_err ≥ 1`
such that any admissible stage-`q` pair `(Vq, Wq)` satisfying `StageAssm` updates to a stage-`(q+1)`
pair `(Vq', Wq')` preserving `v^b` near `\partial\Omega`, shrinking `cDq` to `σ * δ₂`, and
satisfying all `C^0`, `C^1`, and `C^2` inductive estimates. -/
theorem prop2 {n : ℕ} (hn : 0 < n) {Mψ Mb : ℝ} (hMψ : 1 ≤ Mψ) (hMb : 1 ≤ Mb) :
    ∃ σ K₀ C_l C_cut C_err : ℝ,
      0 < σ ∧ σ ≤ 1 / 6 ∧ 1 < K₀ ∧ 1 ≤ C_l ∧ 1 ≤ C_cut ∧ 1 ≤ C_err ∧
      8 * bumpCm n * (1 + 16 * bumpCm n) * Mψ / σ ^ 3 ≤ C_cut ∧
      512 * bumpCm n ^ 2 * Mψ ≤ C_cut ∧
      2 * cHarm n * Mb * Mψ ≤ C_cut ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ vb : EuclideanSpace ℝ (Fin n) → ℝ},
        DomainAssm Ω ψ vb Mψ Mb →
      ∀ {K : ℝ}, K₀ ≤ K →
      ∀ {δ₀ δ₁ δ₂ lam0 lam1 : ℝ},
        0 < δ₀ → 0 < δ₁ → δ₁ ≤ σ → 0 < δ₂ → δ₂ ≤ σ * δ₁ → 0 < lam0 → 0 < lam1 →
        let mu0 := K * δ₁ ^ (-(1 / 2 : ℝ)) * δ₀ ^ (1 / 2 : ℝ) * lam0
        let l := σ / (C_l * mu0)
        l ≤ σ * δ₂ / C_err →
        l ≤ δ₂ / C_cut →
        Real.sqrt K * δ₁ ^ (-(1 / 2 : ℝ)) * l ≤ σ * δ₂ / C_err →
        mu0 / lam1 ≤ (σ * δ₂ / (C_err * δ₁)) ^ symDim n →
        C_l * mu0 / σ ≤ stepFreq mu0 lam1 (symDim n) 1 →
        mu0 ≤ lam1 → 1 ≤ mu0 → l ≤ 1 → 1 ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 →
      ∀ {Vq : EuclideanSpace ℝ (Fin n) → ℝ}
        {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut →
      ∃ (Vq' : EuclideanSpace ℝ (Fin n) → ℝ)
        (Wq' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        ContinuousOn Vq' (closure Ω) ∧ ContDiffOn ℝ 2 Vq' Ω ∧
        ContinuousOn Wq' (closure Ω) ∧ ContDiffOn ℝ 2 Wq' Ω ∧
        (∀ z ∈ frontier Ω, Vq' z = vb z ∧ Wq' z = 0) ∧
        (∀ x ∈ Ω, |Vq' x - Vq x| ≤ K * δ₁ ^ (1 / 2 : ℝ) ∧
          ‖fderiv ℝ (fun y ↦ Vq' y - Vq y) x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) ∧
          ‖Wq' x - Wq x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) ∧
          ‖fderiv ℝ (fun y ↦ Wq' y - Wq y) x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ)) ∧
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 Vq' x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) * lam1 ∧
          ‖iteratedFDeriv ℝ 2 Wq' x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) * lam1) ∧
        (∀ x ∈ Ω, ∀ i j, |cDq Ω ψ vb Vq' Wq' δ₂ Mψ x i j| ≤ σ * δ₂) ∧
        (∀ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₂ →
          Vq' x = vb x ∧ Wq' x = 0 ∧ cDq Ω ψ vb Vq' Wq' δ₂ Mψ x = 0) := by
  classical
  obtain ⟨σstar, _, C_a, ξ, d, hσstar0, hσstar_half, _, hCa_pos, hξ_norm, _, _, hamp_spec⟩ :=
    exists_amp_dim_const hn
  let N : ℕ := symDim n
  have hN_pos : 0 < N := symDim_pos hn
  let σ : ℝ := σstar / 3
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith only [hσstar0]
  have hσ6 : σ ≤ 1 / 6 := by dsimp only [σ]; linarith only [hσstar_half]
  have hσ_le : σ ≤ σstar / 3 := le_rfl
  let C_l : ℝ := 1 + bumpComm n 0
  have hComm0 : 0 ≤ bumpComm n 0 := MeasureTheory.mollifierCommutatorConst_nonneg _ 0
  have hCl_ge : 1 ≤ C_l := le_add_of_nonneg_right hComm0
  have hCl_le : 1 + bumpComm n 0 ≤ C_l := le_rfl
  let C_v0 : ℝ := 2 + bumpCm n + 80 * bumpCm n ^ 2
  have hCm1 := one_le_bumpCm n
  have hCv0_ge : 1 ≤ C_v0 := by dsimp only [C_v0]; nlinarith only [hCm1]
  have hCv0_nn : 0 ≤ C_v0 := zero_le_one.trans hCv0_ge
  let K₀ : ℝ := (2 + 48 * (N : ℝ) * C_a + prop2_BK N C_a C_v0) ^ 2
  have hK₀_gt : 1 < K₀ := by
    have h1 : 0 ≤ 48 * (N : ℝ) * C_a := by positivity
    have h2 : 0 ≤ prop2_BK N C_a C_v0 := by dsimp only [prop2_BK]; positivity
    dsimp only [K₀]; nlinarith only [h1, h2]
  let C_cut : ℝ := max 1 (max (8 * bumpCm n * (1 + 16 * bumpCm n) * Mψ / σ ^ 3)
    (max (512 * bumpCm n ^ 2 * Mψ) (2 * cHarm n * Mb * Mψ)))
  let C_err : ℝ := 1 + (N : ℝ) * (C_a * (C_v0 + (N : ℝ) * 48 * C_a) +
    2 * C_a ^ 2 * C_l / σ) + 2 * Mψ + 2 * Mb ^ 2 + 512 * bumpCm n ^ 2 * Mψ
  have hCcut1 : 1 ≤ C_cut := le_max_left _ _
  have hCerr1 : 1 ≤ C_err := by
    dsimp only [C_err]; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨σ, K₀, C_l, C_cut, C_err, hσ0, hσ6, hK₀_gt, hCl_ge, hCcut1, hCerr1,
    (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _), ?_⟩
  intro Ω ψ vb hd K hK δ₀ δ₁ δ₂ lam0 lam1 hδ₀ hδ₁ hδ₁_σ hδ₂ hδ₂_le hlam0 hlam1
    mu0 l hl_err hl_cut hKl_err hratio_top hstep1 hmu0_lam1 hmu0_1 hl_1 h1_dmu Vq Wq hs
  have hK1 : 1 ≤ K := hK₀_gt.le.trans hK
  have hσ_le1 : σ ≤ 1 := hσ6.trans (by norm_num)
  have hδ₁_le1 : δ₁ ≤ 1 := hδ₁_σ.trans hσ_le1
  have hmu0_pos : 0 < mu0 := zero_lt_one.trans_le hmu0_1
  have hl_pos : 0 < l := by dsimp only [l]; positivity
  have hmu0_l : mu0 * l = σ / C_l := by dsimp only [l]; field_simp
  have hMψ0 : 0 < Mψ := by linarith only [hd.hMψ]
  let v₀ := cV0 Ω ψ Vq δ₁ Mψ l
  let w₀ := cW0 Ω ψ Wq δ₁ Mψ l
  let a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ := cAmp Ω ψ vb Vq Wq δ₁ δ₂ Mψ l d
  let μ : Fin N → ℝ := fun i ↦ stepFreq mu0 lam1 N (i.1 + 1)
  let μ_step : Fin (N + 1) → ℝ := fun k ↦ stepFreq mu0 lam1 N k.1
  let step := corrugationStepPair a ξ μ v₀ w₀
  let Vq' := (step (Fin.last N)).1
  let Wq' := (step (Fin.last N)).2
  have hamp := hamp_spec hd hs hσ_le hmu0_l hCl_le
  have ha_cd : ∀ k, ContDiff ℝ ∞ (a k) := fun k ↦ (hamp k).1
  have ha_zero_out : ∀ k x, (x ∉ Ω ∨ ψ x ≤ (3 / 2 : ℝ) * δ₂) → a k x = 0 := fun k ↦ (hamp k).2.1
  have ha_zero_fd : ∀ k x, (x ∈ Ω ∧ ψ x ≤ (3 / 2 : ℝ) * δ₂) →
      a k x = 0 ∧ fderiv ℝ (a k) x = 0 := fun k ↦ (hamp k).2.2.1
  have htD_eq : ∀ x, cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l x =
      ∑ k' : Fin N, (a k' x) ^ 2 • rankOneMat (ξ k') := (hamp ⟨0, hN_pos⟩).2.2.2.1
  have ha_der : ∀ k x m, m ≤ 3 → ‖iteratedFDeriv ℝ m (a k) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l⁻¹ ^ m :=
    fun k x m hm ↦ (hamp k).2.2.2.2 x m hm
  obtain ⟨hv₀_c, hv₀_d, hw₀_c, hw₀_d, hvw₀_bdry, hvw₀_54, hvw₀_32, hvw₀_gt54⟩ :=
    cVW0_reg_and_bounds hd hs
  have hreg_on := contDiffOn_corrugationStepPair_three_two hd.hΩ ξ μ
    (fun k ↦ (ha_cd k).contDiffOn.of_le (by simp))
    (hv₀_d.of_le (by simp)) (hw₀_d.of_le (by simp)) (Fin.last N)
  have hsupp : ∀ i : Fin N, ∃ K_s ⊆ Ω, IsClosed K_s ∧ ∀ x ∈ closure Ω \ K_s, a i x = 0 :=
    fun i ↦ ⟨{x ∈ Ω | (3 / 2 : ℝ) * δ₂ ≤ ψ x}, fun _ hx ↦ hx.1,
      isClosed_inter_preimage_Ici hd.hΩ hd.hψc hd.hbdry (by positivity), fun x hx ↦
      ha_zero_out i x (if hxΩ : x ∈ Ω then Or.inr (by
        have hlt : ψ x < (3 / 2 : ℝ) * δ₂ := by
          by_contra! hle; exact hx.2 ⟨hxΩ, hle⟩
        exact hlt.le) else Or.inl hxΩ)⟩
  have hcont_on := continuousOn_corrugationStepPair_of_support_subset hd.hΩ ξ μ
    (fun i ↦ (ha_cd i).continuous.continuousOn)
    (fun i ↦ (ha_cd i).contDiffOn.of_le (by simp))
    hv₀_c (hv₀_d.of_le (by simp)) hw₀_c hsupp (Fin.last N)
  have hbdry_fr : ∀ z ∈ frontier Ω, Vq' z = vb z ∧ Wq' z = 0 := fun z hz ↦ by
    have hzΩ : z ∉ Ω := by simpa [hd.hΩ.interior_eq] using hz.2
    have hstep_z := corrugationStepPair_eq_of_amp_zero ξ μ v₀ w₀
      (fun i ↦ ha_zero_out i z (Or.inl hzΩ)) (Fin.last N)
    exact ⟨(congrArg Prod.fst hstep_z).trans (hvw₀_bdry z hz).1,
      (congrArg Prod.snd hstep_z).trans (hvw₀_bdry z hz).2⟩
  have hlo_32 : ∀ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₂ →
      Vq' x = vb x ∧ Wq' x = 0 ∧ cDq Ω ψ vb Vq' Wq' δ₂ Mψ x = 0 := fun x hxΩ hxle ↦ by
    have hpres := corrugationStepPair_eq_and_fderiv_of_amp_zero ξ μ v₀ w₀
      (fun i ↦ (ha_cd i).contDiffAt.of_le (by simp))
      ((hv₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by decide))
      ((hw₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by decide))
      (fun i ↦ (ha_zero_fd i x ⟨hxΩ, hxle⟩).1)
      (fun i ↦ (ha_zero_fd i x ⟨hxΩ, hxle⟩).2) (Fin.last N)
    obtain ⟨hv₀_vb, hw₀_0⟩ := hvw₀_32 x hxΩ hxle
    have hfd_v : fderiv ℝ Vq' x = fderiv ℝ vb x := hpres.2.2.1.trans hv₀_vb.fderiv_eq
    have hfd_w : fderiv ℝ Wq' x = 0 :=
      hpres.2.2.2.trans (hw₀_0.fderiv_eq.trans (fderiv_const_apply 0))
    have hgrad_eq : gradOuter Vq' x = gradOuter vb x := by
      ext i j; simp only [gradOuter_apply, partialDeriv_apply, hfd_v]
    have hsym_eq : symGrad Wq' x = 0 := by
      ext i j; simp only [symGrad_apply, Matrix.zero_apply]
      have hW_d : DifferentiableAt ℝ Wq' x :=
        (hreg_on.2.contDiffAt (hd.hΩ.mem_nhds hxΩ)).differentiableAt (by decide)
      have hcomp : ∀ r : Fin n, fderiv ℝ (fun y ↦ Wq' y r) x = 0 := fun r ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp x hW_d.hasFDerivAt).fderiv).trans
          (by rw [hfd_w, ContinuousLinearMap.comp_zero])
      simp [hcomp i, hcomp j]
    have hψ2_eq : cPsi1 Ω ψ δ₂ Mψ x = ψ x := by
      rw [cPsi1_apply]
      exact smoothTrunc_eq_psi_of_zero (levelSetCutoff_eq_zero_of_le hd.hΩ hd.hψc hd.hψd hd.hbdry
        hMψ0 (fun z hz ↦ (hd.hψb z hz).2) (by positivity) (by linarith only [hδ₂]) (Or.inr hxle))
    refine ⟨hpres.1.trans hv₀_vb.self_of_nhds, hpres.2.1.trans hw₀_0.self_of_nhds, ?_⟩
    rw [cDq_apply, cA_apply, hgrad_eq, hsym_eq, hψ2_eq]; ext i j; simp
  have hμ_mono := stepFreq_mono hmu0_pos hmu0_lam1 N
  have hμ_step0_eq : μ_step 0 = mu0 := stepFreq_zero mu0 lam1 N
  have hμ_stepN_eq : μ_step (Fin.last N) = lam1 := stepFreq_end mu0 lam1 hN_pos
  have hμ_ge : ∀ i : Fin N, 1 ≤ μ i := fun i ↦
    hmu0_1.trans (hμ_step0_eq.symm.trans_le (hμ_mono (Nat.zero_le _)))
  have hμ_linv : ∀ i : Fin N, l⁻¹ ≤ μ i := fun i ↦
    ((by dsimp only [l]; field_simp : l⁻¹ = C_l * mu0 / σ)).trans_le
      (hstep1.trans (hμ_mono (Nat.succ_le_succ (Nat.zero_le i.1))))
  have hμ_top : ∀ i : Fin N, μ i ≤ lam1 := fun i ↦
    (hμ_mono (Nat.succ_le_of_lt i.isLt)).trans_eq hμ_stepN_eq
  obtain ⟨hKb1, hKb2, hKb3, hKb4, hKb5, hKb6⟩ := prop2_K_bounds hCa_pos.le hCv0_nn hK
  have hsq_nn : 0 ≤ δ₁ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hδ₁.le _
  refine ⟨Vq', Wq', hcont_on.1, hreg_on.1.of_le (by norm_num), hcont_on.2, hreg_on.2, hbdry_fr,
    fun x hxΩ ↦ ?_, fun x hxΩ ↦ ?_, fun x hxΩ r s ↦ ?_, hlo_32⟩
  · by_cases hx54 : (5 / 4 : ℝ) * δ₂ < ψ x
    · obtain ⟨hv₀_0, hv₀_1, hw₀_0, hw₀_1, hv₀_d1, hv₀_d2, hv₀_d3, hw₀_d2⟩ :=
        hvw₀_gt54 x hxΩ hx54
      have hstage_x := convexIntegration_stage_step (μ_step := μ_step) hδ₁ hδ₁_le1
        (inv_nonneg.mpr hl_pos.le) hCv0_nn hCa_pos.le (by positivity : 0 ≤ Real.sqrt K + 2)
        (fun k ↦ (hξ_norm k).le) hμ_ge hμ_linv (fun _ ↦ rfl) (fun i ↦ hμ_mono (Nat.le_succ i.1))
        (by rw [hμ_step0_eq]; exact hmu0_pos.le) hμ_top (by rw [hμ_step0_eq]; exact hmu0_lam1)
        (fun k ↦ ((ha_cd k).contDiffAt.of_le (by simp)))
        ((hv₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp))
        ((hw₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp))
        (fun k ↦ by simpa [norm_iteratedFDeriv_zero] using ha_der k x 0 (by decide))
        (fun k ↦ by simpa [norm_iteratedFDeriv_one, pow_one] using ha_der k x 1 (by decide))
        (fun k ↦ ha_der k x 2 (by decide)) (fun k ↦ ha_der k x 3 le_rfl)
        hv₀_d1 (by rw [hμ_step0_eq]; exact hv₀_d2) (by rw [hμ_step0_eq]; exact hv₀_d3)
        (by rw [hμ_step0_eq]; exact hw₀_d2) (Fin.last N)
      rcases hstage_x with ⟨hVq'_cd, hWq'_cd, hv_d0, hv_d1, _, _, hw_d0, hw_d1, _⟩
      simp only [Fin.val_last] at hv_d0 hv_d1 hw_d0 hw_d1
      have hVq_at := (hs.hVq_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le one_le_two
      have hWq_at := (hs.hWq_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le one_le_two
      have hv₀_at : ContDiffAt ℝ 1 v₀ x := (hv₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp)
      have hw₀_at : ContDiffAt ℝ 1 w₀ x := (hw₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp)
      refine ⟨((by ring_nf : |Vq' x - Vq x| = |(Vq' x - v₀ x) + (v₀ x - Vq x)|) ▸
          (abs_add_le _ _).trans ((add_le_add hv_d0 hv₀_0).trans_eq (by ring))).trans
          (mul_le_mul_of_nonneg_right hKb1 hsq_nn),
        (fderiv_sub_tri ((hVq'_cd.of_le (by norm_num)).sub hv₀_at) (hv₀_at.sub hVq_at)).trans
          (((add_le_add hv_d1 hv₀_1).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right hKb2 hsq_nn)),
        (by rw [show Wq' x - Wq x = (Wq' x - w₀ x) + (w₀ x - Wq x) by abel]
            exact (norm_add_le _ _).trans (((add_le_add hw_d0 hw₀_0).trans_eq (by ring)).trans
              (mul_le_mul_of_nonneg_right hKb3 hsq_nn))),
        (fderiv_sub_tri ((hWq'_cd.of_le (by norm_num)).sub hw₀_at) (hw₀_at.sub hWq_at)).trans
          (((add_le_add hw_d1 hw₀_1).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right hKb4 hsq_nn))⟩
    · have hxle : ψ x ≤ (5 / 4 : ℝ) * δ₂ := not_lt.mp hx54
      have hU32 : IsOpen {y ∈ Ω | ψ y < (3 / 2 : ℝ) * δ₂} :=
        hd.hψd.continuousOn.isOpen_inter_preimage hd.hΩ isOpen_Iio
      have ha_ev : ∀ i : Fin N, a i =ᶠ[𝓝 x] 0 := fun i ↦
        Filter.eventually_of_mem (hU32.mem_nhds ⟨hxΩ, by linarith only [hxle, hδ₂]⟩)
          fun y hy ↦ ha_zero_out i y (Or.inr hy.2.le)
      have hstep_ev := corrugationStepPair_congr_nhds_of_amp_zero ξ μ v₀ w₀ ha_ev (Fin.last N)
      obtain ⟨hv₀_eq, hw₀_eq⟩ := hvw₀_54 x hxΩ hxle
      have hv_eq : (fun y ↦ Vq' y - Vq y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        (hstep_ev.1.trans hv₀_eq).mono fun y hy ↦ by
          change Vq' y - Vq y = 0; rw [show Vq' y = Vq y from hy, sub_self]
      have hw_eq : (fun y ↦ Wq' y - Wq y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        (hstep_ev.2.trans hw₀_eq).mono fun y hy ↦ by
          change Wq' y - Wq y = 0; rw [show Wq' y = Wq y from hy, sub_self]
      have hv_x : Vq' x - Vq x = 0 := hv_eq.self_of_nhds
      have hw_x : Wq' x - Wq x = 0 := hw_eq.self_of_nhds
      simp_rw [hv_x, hv_eq.fderiv_eq, hw_x, hw_eq.fderiv_eq, fderiv_const_apply, abs_zero,
        norm_zero]
      exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  · by_cases hx54 : (5 / 4 : ℝ) * δ₂ < ψ x
    · obtain ⟨_, _, _, _, hv₀_d1, hv₀_d2, hv₀_d3, hw₀_d2⟩ := hvw₀_gt54 x hxΩ hx54
      have hstage_x := convexIntegration_stage_step (μ_step := μ_step) hδ₁ hδ₁_le1
        (inv_nonneg.mpr hl_pos.le) hCv0_nn hCa_pos.le (by positivity : 0 ≤ Real.sqrt K + 2)
        (fun k ↦ (hξ_norm k).le) hμ_ge hμ_linv (fun _ ↦ rfl) (fun i ↦ hμ_mono (Nat.le_succ i.1))
        (by rw [hμ_step0_eq]; exact hmu0_pos.le) hμ_top (by rw [hμ_step0_eq]; exact hmu0_lam1)
        (fun k ↦ ((ha_cd k).contDiffAt.of_le (by simp)))
        ((hv₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp))
        ((hw₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp))
        (fun k ↦ by simpa [norm_iteratedFDeriv_zero] using ha_der k x 0 (by decide))
        (fun k ↦ by simpa [norm_iteratedFDeriv_one, pow_one] using ha_der k x 1 (by decide))
        (fun k ↦ ha_der k x 2 (by decide)) (fun k ↦ ha_der k x 3 le_rfl)
        hv₀_d1 (by rw [hμ_step0_eq]; exact hv₀_d2) (by rw [hμ_step0_eq]; exact hv₀_d3)
        (by rw [hμ_step0_eq]; exact hw₀_d2) (Fin.last N)
      rcases hstage_x with ⟨_, _, _, _, hv_d2, _, _, _, hw_d2⟩
      simp only [Fin.val_last] at hv_d2 hw_d2
      rw [hμ_stepN_eq] at hv_d2
      exact ⟨hv_d2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKb5 hsq_nn)
          hlam1.le),
        hw_d2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKb6 hsq_nn) hlam1.le)⟩
    · have hxle : ψ x ≤ (5 / 4 : ℝ) * δ₂ := not_lt.mp hx54
      have hU32 : IsOpen {y ∈ Ω | ψ y < (3 / 2 : ℝ) * δ₂} :=
        hd.hψd.continuousOn.isOpen_inter_preimage hd.hΩ isOpen_Iio
      have ha_ev : ∀ i : Fin N, a i =ᶠ[𝓝 x] 0 := fun i ↦
        Filter.eventually_of_mem (hU32.mem_nhds ⟨hxΩ, by linarith only [hxle, hδ₂]⟩)
          fun y hy ↦ ha_zero_out i y (Or.inr hy.2.le)
      have hstep_ev := corrugationStepPair_congr_nhds_of_amp_zero ξ μ v₀ w₀ ha_ev (Fin.last N)
      obtain ⟨hv₀_eq, hw₀_eq⟩ := hvw₀_54 x hxΩ hxle
      rw [((hstep_ev.1.trans hv₀_eq).iteratedFDeriv ℝ 2).eq_of_nhds,
        ((hstep_ev.2.trans hw₀_eq).iteratedFDeriv ℝ 2).eq_of_nhds]
      have h12 : δ₁ ^ (1 / 2 : ℝ) * mu0 ≤ K * δ₁ ^ (1 / 2 : ℝ) * lam1 := by
        calc δ₁ ^ (1 / 2 : ℝ) * mu0 = 1 * δ₁ ^ (1 / 2 : ℝ) * mu0 := by ring
          _ ≤ K * δ₁ ^ (1 / 2 : ℝ) * lam1 := by gcongr
      exact ⟨(hs.hVW2 x hxΩ).1.trans h12, (hs.hVW2 x hxΩ).2.trans h12⟩
  · by_cases hx54 : (5 / 4 : ℝ) * δ₂ < ψ x
    · obtain ⟨_, _, _, _, hv₀_d1, hv₀_d2, hv₀_d3, hw₀_d2⟩ := hvw₀_gt54 x hxΩ hx54
      have hstage_i : ∀ i : Fin N,
          ‖iteratedFDeriv ℝ 2 (step i.castSucc).1 x‖ ≤
            (C_v0 + (N : ℝ) * 48 * C_a) * δ₁ ^ (1 / 2 : ℝ) * μ_step i.castSucc := fun i ↦ by
        have hst := convexIntegration_stage_step (μ_step := μ_step) hδ₁ hδ₁_le1
          (inv_nonneg.mpr hl_pos.le) hCv0_nn hCa_pos.le (by positivity : 0 ≤ Real.sqrt K + 2)
          (fun k ↦ (hξ_norm k).le) hμ_ge hμ_linv (fun _ ↦ rfl) (fun j ↦ hμ_mono (Nat.le_succ j.1))
          (by rw [hμ_step0_eq]; exact hmu0_pos.le) hμ_top (by rw [hμ_step0_eq]; exact hmu0_lam1)
          (fun k ↦ ((ha_cd k).contDiffAt.of_le (by simp)))
          ((hv₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp))
          ((hw₀_d.contDiffAt (hd.hΩ.mem_nhds hxΩ)).of_le (by simp))
          (fun k ↦ by simpa [norm_iteratedFDeriv_zero] using ha_der k x 0 (by decide))
          (fun k ↦ by simpa [norm_iteratedFDeriv_one, pow_one] using ha_der k x 1 (by decide))
          (fun k ↦ ha_der k x 2 (by decide)) (fun k ↦ ha_der k x 3 le_rfl)
          hv₀_d1 (by rw [hμ_step0_eq]; exact hv₀_d2) (by rw [hμ_step0_eq]; exact hv₀_d3)
          (by rw [hμ_step0_eq]; exact hw₀_d2) i.castSucc
        have hi_le : ((i.castSucc : Fin (N + 1)).1 : ℝ) ≤ (N : ℝ) := by
          simp only [Fin.val_castSucc]; exact_mod_cast i.isLt.le
        refine hst.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ hsq_nn) (stepFreq_pos hmu0_pos hlam1 N _).le)
        have h48 : 0 ≤ 48 * C_a := by positivity
        nlinarith only [hi_le, h48]
      have hratio : ∀ i : Fin N, stepFreq mu0 lam1 N i.1 / μ i ≤ σ * δ₂ / (C_err * δ₁) :=
        fun i ↦ by
          dsimp only [μ]
          rw [stepFreq_div_succ hN_pos hmu0_pos hlam1 i.1]
          exact (Real.rpow_le_rpow (by positivity) hratio_top (by positivity)).trans_eq (by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel (Nat.cast_ne_zero.mpr hN_pos.ne'), Real.rpow_one])
      have hdef := cutoffStep_next_deficit_bound hd hs hK1 hCa_pos.le hCv0_nn hCl_ge hmu0_lam1
        hN_pos le_rfl hl_err hKl_err hmu0_l hμ_linv hμ_ge hratio (fun k ↦ (hξ_norm k).le) ha_cd
        hxΩ hx54 (htD_eq x)
        (fun k ↦ by simpa [norm_iteratedFDeriv_zero] using ha_der k x 0 (by decide))
        (fun k ↦ by simpa [norm_iteratedFDeriv_one, pow_one] using ha_der k x 1 (by decide))
        hstage_i r s
      rw [cDq_apply, cPsi1_apply, ← cPsi2_apply]
      exact hdef
    · have h0 := (hlo_32 x hxΩ (by linarith only [not_lt.mp hx54, hδ₂])).2.2
      rw [h0, Matrix.zero_apply, abs_zero]
      positivity

end CutOffStageProposition

end Papers.arxiv_2403_09356

end
end
