module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_18141.CasimirHirota
public import Papers.arxiv_2403_18141.ErrataWitnesses
public import Papers.arxiv_2403_18141.FiniteTempDPP
public import Papers.arxiv_2403_18141.MultiplicativeFock
public import TauCeti.Analysis.Complex.Laurent.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Papers.arxiv_2403_18141.ErrataTodaWitnesses
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# 2D Toda Lattice Hierarchy for Multiplicative Statistics of Schur Measures

This module completes the formalization of Pierre Lazag's *The 2D Toda lattice hierarchy for
multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`), proving:

* Casimir tensor commutation `commutesTensorCasimir_diagMultCLM` for $A_\sigma =
  \mathrm{diagMultCLM}\ \sigma$ (Section 5, Lemma 5.1 `lem:commutation`,
  `2D_Toda_mult._schur._main_1_.tex:603--605`);
* Proposition 1.2 (`prop:prop2`, `2D_Toda_mult._schur._main_1_.tex:161--166, 344--385`): the
  Fredholm $\tau$-function $\tau_n(t, t'; \sigma)$ equals $Z_{t,t'}$ times the Schur-measure
  expectation of the multiplicative functional $\prod_{x \in \mathfrak{S}_0(\lambda)}
  (1 - \sigma(x - n))$ (`tauFn_eq_zPartFn_mul_tsum_schurWeight`,
  `tauFn_eq_zPartFn_mul_integral_schurMeasure`);
* Lemma 5.2 (`lem:expansion`, `2D_Toda_mult._schur._main_1_.tex:629--650`): the Fock-space matrix
  element identity $\tilde{\tau}_{-n}(t, t'; A_\sigma) = \tau_n(t, t'; \sigma)$
  (`tildeTauFn_neg_diagMultCLM_eq_tauFn`, `tildeTauFn_diagMultCLM_eq_tauFn_neg`);
* Theorem 1.3 (`thm:thm1`, `eq:hirota`, `2D_Toda_mult._schur._main_1_.tex:168--178, 651`): the
  functions $\tau_n(t, t'; \sigma)$ satisfy the 2D Toda lattice bilinear Hirota equations
  (`tauFn_hirota_bilinear`, `tauFn_hirota_bilinear_neg`, together with the finite-temperature
  specialization `tauFn_fermiDirac_hirota_bilinear`);
* Explicit counterexamples `erratum_hirota_literal_printed`
  (`2D_Toda_mult._schur._main_1_.tex:168--178, 651`) and `erratum_finiteTempZ_formula_pos_u`
  (Definition 2.2, `2D_Toda_mult._schur._main_1_.tex:259`), and unconditional non-degenerate
  joint-hypothesis witness theorems `nonvacuity_schurMeasure_okounkov`,
  `nonvacuity_finiteTemp_borodin`, and `nonvacuity_toda_hirota_bilinear`.
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Matrix lp Papers.arxiv_2403_18141

/-! ### 0. Internal helpers -/

private lemma eSymm (p : ℤ × YoungDiagram) :
    mayaStateEquivIntProdYoung.symm p = mayaOfShiftedYoung p.1 p.2 :=
  mayaStateEquivIntProdYoung_symm_apply p

private lemma eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm (h.trans (Complex.ofReal_im _).symm)

private lemma tsum_fst {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (c : ℤ)
    (g : YoungDiagram → α) :
    (∑' p : ℤ × YoungDiagram, if c = p.1 then g p.2 else 0) = ∑' lam : YoungDiagram, g lam := by
  rw [← (Prod.mk_right_injective c).tsum_eq (f := fun p : ℤ × YoungDiagram ↦ if c = p.1 then
    g p.2 else 0) fun p hp ↦ ⟨p.2, Prod.ext (by simp_all) rfl⟩]
  exact tsum_congr fun _ ↦ ite_eq_left rfl

private lemma finset_equivFin_range_eq (X : Finset HalfInt) :
    Set.range (fun i : Fin X.card ↦ (X.equivFin.symm i).1) = (X : Set HalfInt) := by
  ext y
  simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (X.equivFin.symm i).2, fun hy ↦ ⟨X.equivFin ⟨y, hy⟩, by simp⟩⟩

private lemma finset_equivFin_inj (X : Finset HalfInt) :
    Function.Injective fun i : Fin X.card ↦ (X.equivFin.symm i).1 :=
  fun _ _ hij ↦ X.equivFin.symm.injective (Subtype.ext hij)

private lemma det_reindex_finset (X : Finset HalfInt) (K : HalfInt → HalfInt → ℂ) :
    (Matrix.of fun i j : Fin X.card ↦ K (X.equivFin.symm i).1 (X.equivFin.symm j).1).det =
      (Matrix.of fun a b : X ↦ K a.1 b.1).det :=
  Matrix.det_reindex_self X.equivFin (Matrix.of fun a b : X ↦ K a.1 b.1)

private lemma prod_le_one_of_Icc {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    calc f a * ∏ x ∈ s, f x
        ≤ 1 * 1 := mul_le_mul (h1 a (Finset.mem_cons_self a s))
          (ih (fun x hx ↦ h0 x (Finset.mem_cons_of_mem hx))
            (fun x hx ↦ h1 x (Finset.mem_cons_of_mem hx)))
          (Finset.prod_nonneg fun x hx ↦ h0 x (Finset.mem_cons_of_mem hx)) zero_le_one
      _ = 1 := one_mul 1

private lemma tendsto_tsum_of_norm_le {ι : Type*} {g : ℕ → ι → ℂ} {g₀ : ι → ℂ} {b : ι → ℝ}
    (hb : Summable b) (hg : ∀ N i, ‖g N i‖ ≤ b i)
    (hlim : ∀ i, Tendsto (fun N ↦ g N i) atTop (𝓝 (g₀ i))) :
    Tendsto (fun N ↦ ∑' i, g N i) atTop (𝓝 (∑' i, g₀ i)) := by
  have hg₀ : ∀ i, ‖g₀ i‖ ≤ b i := fun i ↦
    le_of_tendsto (hlim i).norm (Eventually.of_forall fun N ↦ hg N i)
  have hsum_g (N : ℕ) : Summable (g N) := .of_norm (hb.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (hg N))
  have hsum_g₀ : Summable g₀ := .of_norm (hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg₀)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
    ((Metric.nhds_basis_ball.tendsto_right_iff).mp hb.hasSum (ε / 4) (by positivity))
  have htail : ∑' i : ↑(Fᶜ : Set ι), b i.1 ≤ ε / 4 := by
    have h1 := Metric.mem_ball.mp (hF F le_rfl)
    rw [Real.dist_eq, abs_lt] at h1
    have hsplit : (∑ i ∈ F, b i) + ∑' i : ↑(Fᶜ : Set ι), b i.1 = ∑' i, b i :=
      hb.sum_add_tsum_compl
    linarith
  have hfin : Tendsto (fun N ↦ ∑ i ∈ F, ‖g N i - g₀ i‖) atTop (𝓝 0) := by
    clear hF htail
    induction F using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      simpa using ((hlim a).sub_const (g₀ a)).norm.add ih
  rw [Metric.tendsto_atTop] at hfin
  obtain ⟨N₀, hN₀⟩ := hfin (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Complex.dist_eq]
  have htsub : (∑' i : ↑(Fᶜ : Set ι), g N i.1) - ∑' i : ↑(Fᶜ : Set ι), g₀ i.1 =
      ∑' i : ↑(Fᶜ : Set ι), (g N i.1 - g₀ i.1) :=
    (((hsum_g N).subtype _).tsum_sub (hsum_g₀.subtype _)).symm
  have hsub_eq : (∑' i, g N i) - ∑' i, g₀ i =
      (∑ i ∈ F, (g N i - g₀ i)) + ∑' i : ↑(Fᶜ : Set ι), (g N i.1 - g₀ i.1) := by
    rw [← (hsum_g N).sum_add_tsum_compl (s := F), ← hsum_g₀.sum_add_tsum_compl (s := F),
      Finset.sum_sub_distrib, ← htsub]
    ring
  have hF_bd : ‖∑ i ∈ F, (g N i - g₀ i)‖ < ε / 2 := by
    refine (norm_sum_le _ _).trans_lt ?_
    have hw := hN₀ N hN
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hw
  have htc_sum : Summable fun i : ↑(Fᶜ : Set ι) ↦ 2 * b i.1 := (hb.subtype _).mul_left 2
  have htc_norm : Summable fun i : ↑(Fᶜ : Set ι) ↦ ‖g N i.1 - g₀ i.1‖ :=
    (((hsum_g N).subtype _).sub (hsum_g₀.subtype _)).norm
  have htc_bd : ‖∑' i : ↑(Fᶜ : Set ι), (g N i.1 - g₀ i.1)‖ ≤ ε / 2 := by
    refine (norm_tsum_le_tsum_norm htc_norm).trans ?_
    refine (htc_norm.tsum_le_tsum (fun i ↦ ?_) htc_sum).trans ?_
    · exact (norm_sub_le _ _).trans (by linarith [hg N i.1, hg₀ i.1])
    · rw [tsum_mul_left]; linarith
  rw [hsub_eq]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### 1. Casimir commutation (`lem:commutation`) and Fock expectation (`lem:expansion`) -/

/-- Casimir tensor commutation for the multiplicative operator `diagMultCLM σ`:
$(A_\sigma \otimes A_\sigma) \Psi = \Psi (A_\sigma \otimes A_\sigma)$ tested against all
semi-infinite wedge basis states (`2D_Toda_mult._schur._main_1_.tex:603--605`, Lemma 5.1
`lem:commutation`). -/
theorem commutesTensorCasimir_diagMultCLM {σ : HalfInt → ℝ}
    (hσ : IsSummableNegWeight σ) :
    CommutesTensorCasimir (diagMultCLM σ) := by
  rw [commutesTensorCasimir_iff]
  intro S₁ S₂ T₁ T₂
  exact tsum_congr fun k ↦ fockPairing_diagMultCLM_tensor_comm_psi hσ k _ _ _ _

/-- Fock-space expansion of $\tilde{\tau}_{-n}(t, t'; \mathrm{diagMultCLM}\ \sigma)$ as
$Z_{t,t'} \sum_{\mu \in \mathbb{Y}} w_{t,t'}(\mu) \prod_{x \in \mathfrak{S}_0(\mu)}
(1 - \sigma(x - n))$ (`2D_Toda_mult._schur._main_1_.tex:629--650`, Lemma 5.2
`lem:expansion`). -/
theorem tildeTauFn_neg_diagMultCLM_eq_tsum {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    tildeTauFn (-n) t t' (diagMultCLM σ) =
      zPartFn t t' * ∑' μ : YoungDiagram, schurWeight t t' μ * (schurMultStat σ n μ : ℂ) := by
  rw [tildeTauFn_def, fockPairing_def, ← mayaStateEquivIntProdYoung.symm.tsum_eq]
  have hL : (∑' p : ℤ × YoungDiagram,
      diagMultCLM σ (gammaMinusVac t' (-n)) (mayaStateEquivIntProdYoung.symm p) *
        gammaMinusVac t (-n) (mayaStateEquivIntProdYoung.symm p)) =
      ∑' μ : YoungDiagram, (schurMultStat σ n μ : ℂ) * schurSpec μ t' * schurSpec μ t := by
    refine (tsum_congr fun p ↦ ?_).trans (tsum_fst (-n) _)
    rw [eSymm, diagMultCLM_apply_eval hσ, gammaMinusVac_apply ht', gammaMinusVac_apply ht]
    by_cases hc : p.1 = -n
    · rw [hc, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, mayaOfShiftedYoung_def,
        mayaMultWeight_shiftMaya_mayaOfYoungDiagram]
    · rw [ite_eq_right hc, ite_eq_right (Ne.symm hc), mul_zero, zero_mul]
  rw [hL, ← tsum_mul_left]
  refine tsum_congr fun μ ↦ ?_
  rw [schurWeight_def]
  calc
    (schurMultStat σ n μ : ℂ) * schurSpec μ t' * schurSpec μ t
      = (zPartFn t t' * (zPartFn t t')⁻¹) *
          ((schurMultStat σ n μ : ℂ) * schurSpec μ t' * schurSpec μ t) := by
        rw [mul_inv_cancel₀ (zPartFn_ne_zero t t'), one_mul]
    _ = zPartFn t t' *
          ((zPartFn t t')⁻¹ * schurSpec μ t * schurSpec μ t' * (schurMultStat σ n μ : ℂ)) := by
        ring

/-- Positive-index variant of `tildeTauFn_neg_diagMultCLM_eq_tsum`:
$\tilde{\tau}_n(t, t'; \mathrm{diagMultCLM}\ \sigma) = Z_{t,t'} \sum_{\mu \in \mathbb{Y}}
w_{t,t'}(\mu) \prod_{x \in \mathfrak{S}_0(\mu)} (1 - \sigma(x + n))$. -/
theorem tildeTauFn_pos_diagMultCLM_eq_tsum {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    tildeTauFn n t t' (diagMultCLM σ) =
      zPartFn t t' * ∑' μ : YoungDiagram, schurWeight t t' μ * (schurMultStat σ (-n) μ : ℂ) := by
  simpa using tildeTauFn_neg_diagMultCLM_eq_tsum ht ht' hσ (-n)

/-! ### 2. Proposition 1.2 (`prop:prop2`) and Lemma 5.2 (`lem:expansion`) -/

/-- Analytic series form of **Proposition 1.2 (`prop:prop2`)**
(`2D_Toda_mult._schur._main_1_.tex:161--166, 344--385`): for analytic parameter sequences
`t, t'` and `IsSummableNegWeight σ`,
$\tau_n(t, t'; \sigma) = Z_{t,t'} \sum_{\mu \in \mathbb{Y}} w_{t,t'}(\mu)
\prod_{x \in \mathfrak{S}_0(\mu)} (1 - \sigma(x - n))$. -/
theorem tauFn_eq_zPartFn_mul_tsum_schurWeight {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    tauFn n t t' σ =
      zPartFn t t' * ∑' μ : YoungDiagram, schurWeight t t' μ * (schurMultStat σ n μ : ℂ) := by
  have htend := (tendsto_minor_sum_tauFn ht ht' hσ n).comp tendsto_halfIntWindow_atTop
  let P : ℕ → YoungDiagram → ℝ := fun N μ ↦
    ∑ X ∈ (halfIntWindow N).powerset,
      (-1 : ℝ) ^ X.card * (∏ x ∈ X, σ (x.addInt (-n))) *
        (if ∀ x ∈ X, x ∈ shiftedSchurConfig 0 μ then 1 else 0)
  have hP_eq (N : ℕ) (μ : YoungDiagram) :
      P N μ = ∏ x ∈ (halfIntWindow N).filter (fun x ↦ x ∈ shiftedSchurConfig 0 μ),
        (1 - σ (x.addInt (-n))) :=
    sum_powerset_subset_eq_prod_filter (halfIntWindow N) (fun x ↦ σ (x.addInt (-n)))
      (fun x ↦ x ∈ shiftedSchurConfig 0 μ)
  have hP_norm (N : ℕ) (μ : YoungDiagram) : ‖(P N μ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hP_eq N μ]
    have h0 : 0 ≤ ∏ x ∈ (halfIntWindow N).filter (fun x ↦ x ∈ shiftedSchurConfig 0 μ),
        (1 - σ (x.addInt (-n))) :=
      Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (hσ.le_one _)
    have h1 : (∏ x ∈ (halfIntWindow N).filter (fun x ↦ x ∈ shiftedSchurConfig 0 μ),
        (1 - σ (x.addInt (-n)))) ≤ 1 :=
      prod_le_one_of_Icc _ _ (fun x _ ↦ sub_nonneg.mpr (hσ.le_one _))
        (fun x _ ↦ sub_le_self 1 (hσ.nonneg _))
    rwa [abs_of_nonneg h0]
  have hN_eq (N : ℕ) :
      (∑ X ∈ (halfIntWindow N).powerset,
        (-1 : ℂ) ^ X.card * (∏ x ∈ X, (σ (x.addInt (-n)) : ℂ)) *
          (Matrix.of fun x y : X ↦
            kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x.1 y.1).det) =
        ∑' μ : YoungDiagram, schurWeight t t' μ * (P N μ : ℂ) := by
    have hterm : ∀ X ∈ (halfIntWindow N).powerset,
        HasSum (fun μ : YoungDiagram ↦
          ((-1 : ℂ) ^ X.card * (∏ x ∈ X, (σ (x.addInt (-n)) : ℂ))) *
            (if ∀ x ∈ X, x ∈ shiftedSchurConfig 0 μ then schurWeight t t' μ else 0))
          ((-1 : ℂ) ^ X.card * (∏ x ∈ X, (σ (x.addInt (-n)) : ℂ)) *
            (Matrix.of fun x y : X ↦
              kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x.1 y.1).det) := by
      intro X _
      have hok := hasSum_schurWeight_subset_shiftedSchurConfig ht ht' (finset_equivFin_inj X)
      have hiff (μ : YoungDiagram) :
          Set.range (fun i : Fin X.card ↦ (X.equivFin.symm i).1) ⊆ shiftedSchurConfig 0 μ ↔
            ∀ x ∈ X, x ∈ shiftedSchurConfig 0 μ := by
        rw [finset_equivFin_range_eq X, Set.subset_def]
        simp only [Finset.mem_coe]
      have hok' : HasSum (fun μ : YoungDiagram ↦
          if ∀ x ∈ X, x ∈ shiftedSchurConfig 0 μ then schurWeight t t' μ else 0)
          (Matrix.of fun x y : X ↦
            kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x.1 y.1).det := by
        rw [← det_reindex_finset]
        refine hok.congr_fun fun μ ↦ ?_
        by_cases hc : ∀ x ∈ X, x ∈ shiftedSchurConfig 0 μ
        · rw [ite_eq_left ((hiff μ).mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt (hiff μ).mp hc), ite_eq_right hc]
      exact hok'.mul_left ((-1 : ℂ) ^ X.card * ∏ x ∈ X, (σ (x.addInt (-n)) : ℂ))
    rw [← (hasSum_sum hterm).tsum_eq]
    refine tsum_congr fun μ ↦ ?_
    dsimp only [P]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hc : ∀ x ∈ X, x ∈ shiftedSchurConfig 0 μ
    · rw [ite_eq_left hc, ite_eq_left hc]
      push_cast
      ring
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp
  have hb : Summable fun μ : YoungDiagram ↦ ‖schurWeight t t' μ‖ := by
    refine ((summable_norm_schurSpec_mul ht ht').mul_left
      ‖(zPartFn t t')⁻¹‖).congr fun μ ↦ ?_
    rw [schurWeight_def, norm_mul, norm_mul, mul_assoc]
  have hg_lim (μ : YoungDiagram) :
      Tendsto (fun N : ℕ ↦ schurWeight t t' μ * (P N μ : ℂ)) atTop
        (𝓝 (schurWeight t t' μ * (schurMultStat σ n μ : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_subset_sum_schurMultStat hσ n μ)).const_mul (schurWeight t t' μ)
  have htsum := tendsto_tsum_of_norm_le hb
    (fun N μ ↦ by
      calc ‖schurWeight t t' μ * (P N μ : ℂ)‖
          = ‖schurWeight t t' μ‖ * ‖(P N μ : ℂ)‖ := norm_mul _ _
        _ ≤ ‖schurWeight t t' μ‖ * 1 := mul_le_mul_of_nonneg_left (hP_norm N μ) (norm_nonneg _)
        _ = ‖schurWeight t t' μ‖ := mul_one _)
    hg_lim
  have htend' : Tendsto (fun N : ℕ ↦
      zPartFn t t' * ∑ X ∈ (halfIntWindow N).powerset,
        (-1 : ℂ) ^ X.card * (∏ x ∈ X, (σ (x.addInt (-n)) : ℂ)) *
          (Matrix.of fun x y : X ↦
            kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x.1 y.1).det)
      atTop (𝓝 (zPartFn t t' * ∑' μ : YoungDiagram,
        schurWeight t t' μ * (schurMultStat σ n μ : ℂ))) := by
    simpa only [hN_eq] using htsum.const_mul (zPartFn t t')
  exact tendsto_nhds_unique htend htend'

/-- Real-valued Bochner expectation of `schurMultStat σ n` under `schurMeasure h`:
$\mathbb{E}_{\mathbb{P}_{t,t'}}\left[\prod_{x \in \mathfrak{S}_0(\lambda)}
(1 - \sigma(x - n))\right] = \sum_{\mu \in \mathbb{Y}} \mathbb{P}_{t,t'}(\mu)
\prod_{x \in \mathfrak{S}_0(\mu)} (1 - \sigma(x - n))$. -/
theorem integral_schurMultStat_eq_tsum {t t' : ParamSeq} (h : IsNonnegSchurParams t t')
    {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    (∫ μ : YoungDiagram, schurMultStat σ n μ ∂(schurMeasure h)) =
      ∑' μ : YoungDiagram, (schurWeight t t' μ).re * schurMultStat σ n μ := by
  obtain ⟨⟨R₁, R₂, ht, ht'⟩, hnn⟩ := (isNonnegSchurParams_def t t').mp h
  have h0 : 0 ≤ᵐ[schurMeasure h] fun μ : YoungDiagram ↦ schurMultStat σ n μ :=
    Eventually.of_forall fun μ ↦ (schurMultStat_mem_Icc hσ n μ).1
  have hmeas : AEStronglyMeasurable (fun μ : YoungDiagram ↦ schurMultStat σ n μ)
      (schurMeasure h) :=
    (Measurable.of_discrete).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae h0 hmeas, lintegral_countable']
  have hterm : (fun μ : YoungDiagram ↦
      ENNReal.ofReal (schurMultStat σ n μ) * schurMeasure h {μ}) =
      fun μ : YoungDiagram ↦
        ENNReal.ofReal ((schurWeight t t' μ).re * schurMultStat σ n μ) := by
    ext μ
    rw [schurMeasure_singleton, mul_comm, ← ENNReal.ofReal_mul (hnn μ).1]
  have hsum_re : Summable fun μ : YoungDiagram ↦
      (schurWeight t t' μ).re * schurMultStat σ n μ := by
    refine (Complex.reCLM.summable (hasSum_schurWeight ht ht').summable).of_nonneg_of_le
      (fun μ ↦ mul_nonneg (hnn μ).1 (schurMultStat_mem_Icc hσ n μ).1) fun μ ↦ ?_
    exact mul_le_of_le_one_right (hnn μ).1 (schurMultStat_mem_Icc hσ n μ).2
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun μ ↦ mul_nonneg (hnn μ).1 (schurMultStat_mem_Icc hσ n μ).1) hsum_re,
    ENNReal.toReal_ofReal (tsum_nonneg fun μ ↦
      mul_nonneg (hnn μ).1 (schurMultStat_mem_Icc hσ n μ).1)]

/-- **Proposition 1.2 (`prop:prop2`)** (`2D_Toda_mult._schur._main_1_.tex:161--166, 344--385`):
for any Schur measure `schurMeasure h` and summable negative weight `σ`,
$$\tau_n(t, t'; \sigma) = Z_{t,t'} \mathbb{E}_{\mathbb{P}_{t,t'}}\left[
\prod_{x \in \mathfrak{S}_0(\lambda)} (1 - \sigma(x - n))\right].$$ -/
theorem tauFn_eq_zPartFn_mul_integral_schurMeasure {t t' : ParamSeq}
    (h : IsNonnegSchurParams t t') {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    tauFn n t t' σ =
      zPartFn t t' * ∫ μ : YoungDiagram, (schurMultStat σ n μ : ℂ) ∂(schurMeasure h) := by
  obtain ⟨⟨R₁, R₂, ht, ht'⟩, hnn⟩ := (isNonnegSchurParams_def t t').mp h
  rw [tauFn_eq_zPartFn_mul_tsum_schurWeight ht ht' hσ n]
  congr 1
  have hint : Integrable (fun μ : YoungDiagram ↦ schurMultStat σ n μ) (schurMeasure h) :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Eventually.of_forall fun μ ↦ by
        rw [Real.norm_of_nonneg (schurMultStat_mem_Icc hσ n μ).1]
        exact (schurMultStat_mem_Icc hσ n μ).2)
  have hofReal : (∫ μ : YoungDiagram, (schurMultStat σ n μ : ℂ) ∂(schurMeasure h)) =
      ((∫ μ : YoungDiagram, schurMultStat σ n μ ∂(schurMeasure h) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint
  rw [hofReal, integral_schurMultStat_eq_tsum h hσ n, Complex.ofReal_tsum]
  refine tsum_congr fun μ ↦ ?_
  rw [Complex.ofReal_mul, ← eq_ofReal_re (hnn μ).2]

/-- Real-valued expectation variant of Proposition 1.2 (`prop:prop2`,
`2D_Toda_mult._schur._main_1_.tex:161--166, 344--385`):
$\tau_n(t, t'; \sigma) = Z_{t,t'} \cdot \left(\mathbb{E}_{\mathbb{P}_{t,t'}}[\prod_x
(1 - \sigma(x-n))]\right)_{\mathbb{C}}$. -/
theorem tauFn_eq_zPartFn_mul_real_integral_schurMeasure {t t' : ParamSeq}
    (h : IsNonnegSchurParams t t') {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    tauFn n t t' σ =
      zPartFn t t' *
        ((∫ μ : YoungDiagram, schurMultStat σ n μ ∂(schurMeasure h) : ℝ) : ℂ) := by
  obtain ⟨⟨R₁, R₂, ht, ht'⟩, hnn⟩ := (isNonnegSchurParams_def t t').mp h
  rw [tauFn_eq_zPartFn_mul_tsum_schurWeight ht ht' hσ n, integral_schurMultStat_eq_tsum h hσ n,
    Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun μ ↦ ?_
  rw [Complex.ofReal_mul, ← eq_ofReal_re (hnn μ).2]

/-- **Lemma 5.2 (`lem:expansion`)** (`2D_Toda_mult._schur._main_1_.tex:629--650`, repaired charge
sign $v_{-n}$): for analytic `t, t'` and `IsSummableNegWeight σ`,
$$\tilde{\tau}_{-n}(t, t'; \mathrm{diagMultCLM}\ \sigma) =
\langle\!\langle \Gamma_+(t) A_\sigma \Gamma_-(t') v_{-n}, v_{-n} \rangle\!\rangle =
\tau_n(t, t'; \sigma).$$ -/
theorem tildeTauFn_neg_diagMultCLM_eq_tauFn {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    tildeTauFn (-n) t t' (diagMultCLM σ) = tauFn n t t' σ :=
  (tildeTauFn_neg_diagMultCLM_eq_tsum ht ht' hσ n).trans
    (tauFn_eq_zPartFn_mul_tsum_schurWeight ht ht' hσ n).symm

/-- Equivalent form of Lemma 5.2 (`lem:expansion`, `2D_Toda_mult._schur._main_1_.tex:629--650`)
indexed at $+n$ on the Fock side:
$\tilde{\tau}_n(t, t'; \mathrm{diagMultCLM}\ \sigma) = \tau_{-n}(t, t'; \sigma)$. -/
theorem tildeTauFn_diagMultCLM_eq_tauFn_neg {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    tildeTauFn n t t' (diagMultCLM σ) = tauFn (-n) t t' σ := by
  simpa using tildeTauFn_neg_diagMultCLM_eq_tauFn ht ht' hσ (-n)

/-! ### 3. Theorem 1.3 (`thm:thm1`, `eq:hirota`): 2D Toda Lattice Bilinear Hirota Equations -/

/-- Left-hand generating symbol in the 2D Toda bilinear Hirota equation for `tauFn`
(repaired indices $m - 1, l$ from `tildeTauFn (-m + 1) = tauFn (m - 1)`):
$\gamma(z^{-1}, -2s') \tau_{m-1}(t + s, t' + s' + \{z\}; \sigma)
\tau_l(t - s, t' - s' - \{z\}; \sigma)$. -/
noncomputable def tauHirotaLHS (t t' s s' : ParamSeq) (m l : ℤ)
    (σ : HalfInt → ℝ) (z : ℂ) : ℂ :=
  gammaFn z⁻¹ (-((2 : ℂ) • s')) *
    tauFn (m - 1) (t + s) (t' + s' + shiftUnit z) σ *
    tauFn l (t - s) (t' - s' - shiftUnit z) σ

/-- Definitional expansion of `tauHirotaLHS`. -/
lemma tauHirotaLHS_def (t t' s s' : ParamSeq) (m l : ℤ) (σ : HalfInt → ℝ) (z : ℂ) :
    tauHirotaLHS t t' s s' m l σ z =
      gammaFn z⁻¹ (-((2 : ℂ) • s')) *
        tauFn (m - 1) (t + s) (t' + s' + shiftUnit z) σ *
        tauFn l (t - s) (t' - s' - shiftUnit z) σ := by rfl

/-- Right-hand generating symbol in the 2D Toda bilinear Hirota equation for `tauFn`
(repaired indices $m, l - 1$ and $t' \pm s'$):
$\gamma(z^{-1}, 2s) \tau_m(t + s - \{z\}, t' + s'; \sigma)
\tau_{l-1}(t - s + \{z\}, t' - s'; \sigma)$. -/
noncomputable def tauHirotaRHS (t t' s s' : ParamSeq) (m l : ℤ)
    (σ : HalfInt → ℝ) (z : ℂ) : ℂ :=
  gammaFn z⁻¹ ((2 : ℂ) • s) *
    tauFn m (t + s - shiftUnit z) (t' + s') σ *
    tauFn (l - 1) (t - s + shiftUnit z) (t' - s') σ

/-- Definitional expansion of `tauHirotaRHS`. -/
lemma tauHirotaRHS_def (t t' s s' : ParamSeq) (m l : ℤ) (σ : HalfInt → ℝ) (z : ℂ) :
    tauHirotaRHS t t' s s' m l σ z =
      gammaFn z⁻¹ ((2 : ℂ) • s) *
        tauFn m (t + s - shiftUnit z) (t' + s') σ *
        tauFn (l - 1) (t - s + shiftUnit z) (t' - s') σ := by rfl

/-- **Theorem 1.3 (`thm:thm1`, `eq:hirota`)** (`2D_Toda_mult._schur._main_1_.tex:168--178, 651`):
for any weight `σ : HalfInt → [0, 1]` with $\sum_{k < 0} \sigma(k) < +\infty$
(`IsSummableNegWeight σ`) and any analytic parameter sequences $t, t', s, s'$ of radius $R > 1$,
the Fredholm $\tau$-functions $\tau_n(t, t'; \sigma)$ satisfy the 2D Toda lattice bilinear Hirota
equations on every circle $|z| = r$ with $R^{-1} < r < 1$:
$$[z^{m-l}] \gamma(z^{-1}, -2s') \tau_{m-1}(t + s, t' + s' + \{z\}; \sigma)
\tau_l(t - s, t' - s' - \{z\}; \sigma) =
[z^{l-m}] \gamma(z^{-1}, 2s) \tau_m(t + s - \{z\}, t' + s'; \sigma)
\tau_{l-1}(t - s + \{z\}, t' - s'; \sigma).$$ -/
theorem tauFn_hirota_bilinear {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    {t t' s s' : ParamSeq} {R r : ℝ}
    (ht : HasAnalyticRadius t R) (ht' : HasAnalyticRadius t' R)
    (hs : HasAnalyticRadius s R) (hs' : HasAnalyticRadius s' R)
    (hr_lo : R⁻¹ < r) (hr_hi : r < 1) (m l : ℤ) :
    TauCeti.circleLaurentCoeff (tauHirotaLHS t t' s s' m l σ) 0 r (m - l) =
      TauCeti.circleLaurentCoeff (tauHirotaRHS t t' s s' m l σ) 0 r (l - m) := by
  have hR1 : 1 < R := ht.1
  have hr0 : 0 < r := lt_trans (inv_pos.mpr (by linarith)) hr_lo
  have h_prop := tildeTauFn_prop_schurtau (diagMultCLM σ)
    (commutesTensorCasimir_diagMultCLM hσ) ht ht' hs hs' hr_lo hr_hi (-m) (-l)
  let R₁ : ℝ := min R ((1 + r⁻¹) / 2)
  have h1_lt_rinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr_hi
  have hR₁1 : 1 < R₁ := lt_min hR1 (by linarith)
  have hR₁R : R₁ ≤ R := min_le_left _ _
  have htps : HasAnalyticRadius (t + s) R₁ :=
    hasAnalyticRadius_mono (hasAnalyticRadius_add ht hs) hR₁1 hR₁R
  have htms : HasAnalyticRadius (t - s) R₁ :=
    hasAnalyticRadius_mono (hasAnalyticRadius_sub ht hs) hR₁1 hR₁R
  have htps' : HasAnalyticRadius (t' + s') R₁ :=
    hasAnalyticRadius_mono (hasAnalyticRadius_add ht' hs') hR₁1 hR₁R
  have htms' : HasAnalyticRadius (t' - s') R₁ :=
    hasAnalyticRadius_mono (hasAnalyticRadius_sub ht' hs') hR₁1 hR₁R
  have hsu_rad : ∀ z ∈ Metric.sphere (0 : ℂ) r, HasAnalyticRadius (shiftUnit z) R₁ := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hzR₁ : ‖z‖ * R₁ < 1 := by
      have hle : ‖z‖ * R₁ ≤ r * ((1 + r⁻¹) / 2) := by
        rw [hz]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hr0.le
      have hlt : r * ((1 + r⁻¹) / 2) < 1 := by
        have hmul : r * ((1 + r⁻¹) / 2) = (r + 1) / 2 := by
          field_simp [hr0.ne']
        linarith
      exact hle.trans_lt hlt
    exact hasAnalyticRadius_shiftUnit hR₁1 hzR₁
  have hL_eq : Set.EqOn (hirotaGenLHS t t' s s' (-m) (-l) (diagMultCLM σ))
      (tauHirotaLHS t t' s s' m l σ) (Metric.sphere (0 : ℂ) r) := by
    intro z hz
    have hsu := hsu_rad z hz
    rw [hirotaGenLHS_def, tauHirotaLHS_def,
      tildeTauFn_diagMultCLM_eq_tauFn_neg htps (hasAnalyticRadius_add htps' hsu) hσ (-m + 1),
      tildeTauFn_diagMultCLM_eq_tauFn_neg htms (hasAnalyticRadius_sub htms' hsu) hσ (-l),
      show -(-m + 1 : ℤ) = m - 1 by ring, neg_neg]
  have hR_eq : Set.EqOn (hirotaGenRHS t t' s s' (-m) (-l) (diagMultCLM σ))
      (tauHirotaRHS t t' s s' m l σ) (Metric.sphere (0 : ℂ) r) := by
    intro z hz
    have hsu := hsu_rad z hz
    rw [hirotaGenRHS_def, tauHirotaRHS_def,
      tildeTauFn_diagMultCLM_eq_tauFn_neg (hasAnalyticRadius_sub htps hsu) htps' hσ (-m),
      tildeTauFn_diagMultCLM_eq_tauFn_neg (hasAnalyticRadius_add htms hsu) htms' hσ (-l + 1),
      neg_neg, show -(-l + 1 : ℤ) = l - 1 by ring]
  rw [TauCeti.circleLaurentCoeff_congr hr0.le hL_eq,
    TauCeti.circleLaurentCoeff_congr hr0.le hR_eq,
    show (-l : ℤ) - -m = m - l by ring, show (-m : ℤ) - -l = l - m by ring] at h_prop
  exact h_prop

/-- Equivalent `(-m, -l)` indexing of Theorem 1.3 (`thm:thm1`, `eq:hirota`,
`2D_Toda_mult._schur._main_1_.tex:168--178, 651`):
$[z^{l-m}] \gamma(z^{-1}, -2s') \tau_{-m-1}(t + s, t' + s' + \{z\}; \sigma)
\tau_{-l}(t - s, t' - s' - \{z\}; \sigma) =
[z^{m-l}] \gamma(z^{-1}, 2s) \tau_{-m}(t + s - \{z\}, t' + s'; \sigma)
\tau_{-l-1}(t - s + \{z\}, t' - s'; \sigma)$. -/
theorem tauFn_hirota_bilinear_neg {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    {t t' s s' : ParamSeq} {R r : ℝ}
    (ht : HasAnalyticRadius t R) (ht' : HasAnalyticRadius t' R)
    (hs : HasAnalyticRadius s R) (hs' : HasAnalyticRadius s' R)
    (hr_lo : R⁻¹ < r) (hr_hi : r < 1) (m l : ℤ) :
    TauCeti.circleLaurentCoeff (fun z ↦
      gammaFn z⁻¹ (-((2 : ℂ) • s')) *
        tauFn (-m - 1) (t + s) (t' + s' + shiftUnit z) σ *
        tauFn (-l) (t - s) (t' - s' - shiftUnit z) σ) 0 r (l - m) =
      TauCeti.circleLaurentCoeff (fun z ↦
        gammaFn z⁻¹ ((2 : ℂ) • s) *
          tauFn (-m) (t + s - shiftUnit z) (t' + s') σ *
          tauFn (-l - 1) (t - s + shiftUnit z) (t' - s') σ) 0 r (m - l) := by
  have h := tauFn_hirota_bilinear hσ ht ht' hs hs' hr_lo hr_hi (-m) (-l)
  have hL : (fun z ↦ gammaFn z⁻¹ (-((2 : ℂ) • s')) *
      tauFn (-m - 1) (t + s) (t' + s' + shiftUnit z) σ *
      tauFn (-l) (t - s) (t' - s' - shiftUnit z) σ) = tauHirotaLHS t t' s s' (-m) (-l) σ := by
    ext z; rw [tauHirotaLHS_def]
  have hR : (fun z ↦ gammaFn z⁻¹ ((2 : ℂ) • s) *
      tauFn (-m) (t + s - shiftUnit z) (t' + s') σ *
      tauFn (-l - 1) (t - s + shiftUnit z) (t' - s') σ) = tauHirotaRHS t t' s s' (-m) (-l) σ := by
    ext z; rw [tauHirotaRHS_def]
  rw [hL, hR, show (l : ℤ) - m = -m - -l by ring, show (m : ℤ) - l = -l - -m by ring]
  exact h

/-- Specialization of Theorem 1.3 (`thm:thm1`, `eq:hirota`,
`2D_Toda_mult._schur._main_1_.tex:168--178, 651`) to the finite-temperature Fermi--Dirac weight
$\sigma_u(k) = (1 + u^k)^{-1}$ for $u \in [0, 1)$, proving that the finite-temperature Schur
Fredholm determinants $\tau_n(t, t'; \sigma_u)$ are $\tau$-functions of the 2D Toda lattice
hierarchy. -/
theorem tauFn_fermiDirac_hirota_bilinear {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t t' s s' : ParamSeq} {R r : ℝ}
    (ht : HasAnalyticRadius t R) (ht' : HasAnalyticRadius t' R)
    (hs : HasAnalyticRadius s R) (hs' : HasAnalyticRadius s' R)
    (hr_lo : R⁻¹ < r) (hr_hi : r < 1) (m l : ℤ) :
    TauCeti.circleLaurentCoeff (tauHirotaLHS t t' s s' m l (fermiDiracWeight u)) 0 r (m - l) =
      TauCeti.circleLaurentCoeff (tauHirotaRHS t t' s s' m l (fermiDiracWeight u)) 0 r (l - m) :=
  tauFn_hirota_bilinear (isSummableNegWeight_fermiDiracWeight hu) ht ht' hs hs' hr_lo hr_hi m l

/-! ### 4. Literal printed `2D_Toda_mult._schur._main_1_.tex` counterexamples -/

/-- Counterexample refuting the exact literal printed Hirota equation (Theorem 1.3 `thm:thm1`,
`eq:hirota`, `2D_Toda_mult._schur._main_1_.tex:168--178, 651`, lines `170--171`, which combines
unshifted `τ` indices with `t ± s'` instead of `t' ± s'` on the right-hand side) at `σ = 0`,
`t = e1Seq`, `t' = 0`, `s = 0`, `s' = e1Seq`, `m = 0`, `l = 0`, `r = 3 / 4`. -/
theorem erratum_hirota_literal_printed :
    let t : ParamSeq := e1Seq
    let t' : ParamSeq := 0
    let s : ParamSeq := 0
    let s' : ParamSeq := e1Seq
    let σ : HalfInt → ℝ := 0
    let literalLHS : ℂ → ℂ := fun z ↦
      gammaFn z⁻¹ (-((2 : ℂ) • s')) *
        tauFn (0 + 1) (t + s) (t' + s' + shiftUnit z) σ *
        tauFn 0 (t - s) (t' - s' - shiftUnit z) σ
    let literalRHS : ℂ → ℂ := fun z ↦
      gammaFn z⁻¹ ((2 : ℂ) • s) *
        tauFn 0 (t + s - shiftUnit z) (t + s') σ *
        tauFn (0 + 1) (t - s + shiftUnit z) (t - s') σ
    HasAnalyticRadius t 2 ∧ HasAnalyticRadius t' 2 ∧
      HasAnalyticRadius s 2 ∧ HasAnalyticRadius s' 2 ∧
      IsSummableNegWeight σ ∧
      TauCeti.circleLaurentCoeff literalLHS 0 (3 / 4) (0 - 0) = 1 ∧
      TauCeti.circleLaurentCoeff literalRHS 0 (3 / 4) (0 - 0) = Complex.exp 2 ∧
      Complex.exp 2 ≠ (1 : ℂ) := by
  dsimp only
  let t : ParamSeq := e1Seq
  let t' : ParamSeq := 0
  let s : ParamSeq := 0
  let s' : ParamSeq := e1Seq
  let σ : HalfInt → ℝ := 0
  let literalLHS : ℂ → ℂ := fun z ↦
    gammaFn z⁻¹ (-((2 : ℂ) • s')) *
      tauFn (0 + 1) (t + s) (t' + s' + shiftUnit z) σ *
      tauFn 0 (t - s) (t' - s' - shiftUnit z) σ
  let literalRHS : ℂ → ℂ := fun z ↦
    gammaFn z⁻¹ ((2 : ℂ) • s) *
      tauFn 0 (t + s - shiftUnit z) (t + s') σ *
      tauFn (0 + 1) (t - s + shiftUnit z) (t - s') σ
  have hσ0 : IsSummableNegWeight (0 : HalfInt → ℝ) := by
    rw [isSummableNegWeight_iff]
    exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, summable_zero⟩
  obtain ⟨ht, ht', hs, hs', hL, hR, hne⟩ := erratum_hirotagene_rhs_params_typo
  have hR11 : (1 : ℝ) < 11 / 10 := by norm_num
  have ht_11 : HasAnalyticRadius t (11 / 10) := hasAnalyticRadius_mono ht hR11 (by norm_num)
  have hs'_11 : HasAnalyticRadius s' (11 / 10) := hasAnalyticRadius_mono hs' hR11 (by norm_num)
  have hL_on : Set.EqOn literalLHS (hirotaGenLHS e1Seq 0 0 e1Seq 0 0 1)
      (Metric.sphere (0 : ℂ) (3 / 4)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hsu : HasAnalyticRadius (shiftUnit z) (11 / 10) :=
      hasAnalyticRadius_shiftUnit hR11 (by rw [hz]; norm_num)
    dsimp only [literalLHS, σ, t, t', s, s']
    rw [hirotaGenLHS_def, zero_add, add_zero, sub_zero, zero_add, zero_sub, tauFn_zero_weight,
      tauFn_zero_weight, tildeTauFn_one ht_11 (hasAnalyticRadius_add hs'_11 hsu) 1,
      tildeTauFn_one ht_11 (hasAnalyticRadius_sub (hasAnalyticRadius_neg hs'_11) hsu) 0]
  have hR_on : Set.EqOn (fun z ↦
      gammaFn z⁻¹ ((2 : ℂ) • (0 : ParamSeq)) *
        tauFn 0 (e1Seq + 0 - shiftUnit z) (e1Seq + e1Seq) 0 *
        tauFn (0 + 1) (e1Seq - 0 + shiftUnit z) 0 0)
      (fun z ↦
        gammaFn z⁻¹ ((2 : ℂ) • (0 : ParamSeq)) *
          tildeTauFn 0 (e1Seq + 0 - shiftUnit z) (e1Seq + e1Seq) 1 *
          tildeTauFn 1 (e1Seq - 0 + shiftUnit z) 0 1)
      (Metric.sphere (0 : ℂ) (3 / 4)) := by
    intro z hz
    dsimp only
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hsu : HasAnalyticRadius (shiftUnit z) (11 / 10) :=
      hasAnalyticRadius_shiftUnit hR11 (by rw [hz]; norm_num)
    rw [zero_add, add_zero, sub_zero, tauFn_zero_weight, tauFn_zero_weight,
      tildeTauFn_one (hasAnalyticRadius_sub ht_11 hsu) (hasAnalyticRadius_add ht_11 hs'_11) 0,
      tildeTauFn_one (hasAnalyticRadius_add ht_11 hsu) (hasAnalyticRadius_zero one_lt_two) 1]
  simp_rw [sub_self (e1Seq : ParamSeq)] at hR
  refine ⟨ht, ht', hs, hs', hσ0, ?_, ?_, hne⟩
  · rw [sub_self]
    exact (TauCeti.circleLaurentCoeff_congr (by norm_num) hL_on 0).trans hL
  · rw [sub_self]
    exact (TauCeti.circleLaurentCoeff_congr (by norm_num) hR_on 0).trans hR

/-- Counterexample refuting the v3 Definition 2.2 formula `Z_{t,t',u}`
(`2D_Toda_mult._schur._main_1_.tex:259`) at positive temperature `u = 1 / 4`, `t = e1Seq`,
`t' = e1Seq`: `finiteTempZ (1 / 4) e1Seq e1Seq` equals the Euler partition product times
`Complex.exp (4 / 3)`, whereas the printed formula evaluates to the Euler partition product times
`Complex.exp (1 / 3)`, and these two values are unequal since the Euler product equals
`∑' μ : YoungDiagram, ((1 / 4 : ℝ) : ℂ) ^ μ.card ≠ 0`. -/
theorem erratum_finiteTempZ_formula_pos_u :
    finiteTempZ (1 / 4) e1Seq e1Seq =
        (∏' k : ℕ+, (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))⁻¹) * Complex.exp (4 / 3) ∧
      (∏' k : ℕ+, (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))⁻¹) *
          zPartFn
            (fun k ↦ (((1 / 4 : ℝ) : ℂ) ^ (k : ℕ) /
              (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))) * e1Seq k)
            e1Seq =
        (∏' k : ℕ+, (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))⁻¹) * Complex.exp (1 / 3) ∧
      finiteTempZ (1 / 4) e1Seq e1Seq ≠
        (∏' k : ℕ+, (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))⁻¹) *
          zPartFn
            (fun k ↦ (((1 / 4 : ℝ) : ℂ) ^ (k : ℕ) /
              (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))) * e1Seq k)
            e1Seq := by
  have hu : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have he1 : HasAnalyticRadius e1Seq 2 := hasAnalyticRadius_e1Seq one_lt_two
  have hZ1 : zPartFn e1Seq (borodinScaledParam (1 / 4) e1Seq) = Complex.exp (4 / 3) := by
    rw [zPartFn_def, tsum_eq_single (1 : ℕ+)]
    · simp [e1Seq_apply, borodinScaledParam_apply]
      norm_num
    · intro n hn
      simp [e1Seq_apply, hn]
  have h_lhs : finiteTempZ (1 / 4) e1Seq e1Seq =
      (∏' k : ℕ+, (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))⁻¹) * Complex.exp (4 / 3) := by
    rw [finiteTempZ_eq_tprod_mul_zPartFn hu he1 he1, hZ1]
  have hZ2 : zPartFn
      (fun k ↦ (((1 / 4 : ℝ) : ℂ) ^ (k : ℕ) /
        (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))) * e1Seq k)
      e1Seq = Complex.exp (1 / 3) := by
    rw [zPartFn_def, tsum_eq_single (1 : ℕ+)]
    · simp [e1Seq_apply]
      norm_num
    · intro n hn
      simp [e1Seq_apply, hn]
  have h_rhs : (∏' k : ℕ+, (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))⁻¹) *
      zPartFn
        (fun k ↦ (((1 / 4 : ℝ) : ℂ) ^ (k : ℕ) /
          (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))) * e1Seq k)
        e1Seq =
      (∏' k : ℕ+, (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))⁻¹) * Complex.exp (1 / 3) := by
    rw [hZ2]
  have hr : Summable fun μ : YoungDiagram ↦ (1 / 4 : ℝ) ^ μ.card :=
    summable_pow_card_youngDiagram hu.1 hu.2
  have h_ge_one : 1 ≤ ∑' μ : YoungDiagram, (1 / 4 : ℝ) ^ μ.card := by
    rw [show (1 : ℝ) = (1 / 4 : ℝ) ^ (⊥ : YoungDiagram).card by
      simp [show (⊥ : YoungDiagram).card = 0 from rfl]]
    exact hr.le_tsum ⊥ fun _ _ ↦ pow_nonneg hu.1 _
  have h_euler_eq : ∑' μ : YoungDiagram, ((1 / 4 : ℝ) : ℂ) ^ μ.card =
      ((∑' μ : YoungDiagram, (1 / 4 : ℝ) ^ μ.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun μ ↦ (Complex.ofReal_pow (1 / 4 : ℝ) μ.card).symm
  have h_prod_ne : (∏' k : ℕ+, (1 - ((1 / 4 : ℝ) : ℂ) ^ (k : ℕ))⁻¹) ≠ 0 := by
    rw [(hasProd_eulerPartition hu).tprod_eq, h_euler_eq, ne_eq, Complex.ofReal_eq_zero]
    linarith
  have h_exp_ne : Complex.exp (4 / 3 : ℂ) ≠ Complex.exp (1 / 3 : ℂ) := by
    intro h
    have hr_exp : Complex.exp ((4 / 3 : ℝ) : ℂ) = Complex.exp ((1 / 3 : ℝ) : ℂ) := by
      simpa using h
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at hr_exp
    have hlt : Real.exp (1 / 3 : ℝ) < Real.exp (4 / 3 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    linarith [Complex.ofReal_injective hr_exp]
  refine ⟨h_lhs, h_rhs, fun heq ↦ ?_⟩
  rw [h_lhs, h_rhs] at heq
  exact h_exp_ne (mul_left_cancel₀ h_prod_ne heq)

/-! ### 5. Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Unconditional non-degenerate joint witness for Schur measures (`schurMeasure`),
Proposition 1.2 (`prop:prop2`, `tauFn_eq_zPartFn_mul_integral_schurMeasure`), Proposition 4.1
(`prop:schurpsi`, `schurMeasure_subset_shiftedSchurConfig_eq_fock`), and Okounkov's Theorem 2.1
(`schurMeasure_subset_shiftedSchurConfig_eq_det`) on the Poissonized Plancherel parameter
`t = e1Seq`, 2-site configuration `![⟨-1⟩, ⟨0⟩]`, and finite-temperature weight
`fermiDiracWeight (1 / 4)`. -/
theorem nonvacuity_schurMeasure_okounkov :
    ∃ (t t' : ParamSeq) (h : IsNonnegSchurParams t t') (σ : HalfInt → ℝ),
      IsSummableNegWeight σ ∧ t ≠ 0 ∧ σ ⟨0⟩ ≠ 0 ∧
        (let x : Fin 2 → HalfInt := ![⟨-1⟩, ⟨0⟩]
         Function.Injective x ∧
           tauFn 0 t t' σ =
             zPartFn t t' * ∫ μ : YoungDiagram, (schurMultStat σ 0 μ : ℂ) ∂(schurMeasure h) ∧
           ((schurMeasure h {μ : YoungDiagram | Set.range x ⊆ shiftedSchurConfig 0 μ}).toReal : ℂ) =
             (Matrix.of fun i j : Fin 2 ↦
               kernelCoeff t t' (fun k ↦ (HalfInt.posIndicator k : ℂ)) (x i) (x j)).det) := by
  have hstar : (fun k : ℕ+ ↦ star (e1Seq k)) = e1Seq := by
    ext k
    rw [e1Seq_apply]
    split_ifs <;> simp
  have h : IsNonnegSchurParams e1Seq e1Seq :=
    (congrArg (IsNonnegSchurParams e1Seq) hstar).mp
      (isNonnegSchurParams_star_self (hasAnalyticRadius_e1Seq one_lt_two))
  have hu : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hσ := isSummableNegWeight_fermiDiracWeight hu
  have ht0 : e1Seq ≠ 0 := fun heq ↦ by
    have h1 := congrFun heq 1
    simp [e1Seq_apply] at h1
  have hσ0 : fermiDiracWeight (1 / 4) ⟨0⟩ ≠ 0 :=
    (fermiDiracWeight_pos (by norm_num) ⟨0⟩).ne'
  let x : Fin 2 → HalfInt := ![⟨-1⟩, ⟨0⟩]
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x, HalfInt.ext_iff] at hij ⊢
  exact ⟨e1Seq, e1Seq, h, fermiDiracWeight (1 / 4), hσ, ht0, hσ0, hx,
    tauFn_eq_zPartFn_mul_integral_schurMeasure h hσ 0,
    schurMeasure_subset_shiftedSchurConfig_eq_det h hx⟩

/-- Unconditional non-degenerate joint witness for finite-temperature Schur measures
(`finiteTempMeasure`) and Borodin's Theorem 2.2
(`finiteTempMeasure_prod_subset_shiftedSchurConfig_eq_det`) at temperature `u = 1 / 4`,
non-zero parameter sequence `t_tilde = e1Seq`, and 2-site configuration `![⟨-1⟩, ⟨0⟩]`. -/
theorem nonvacuity_finiteTemp_borodin :
    ∃ (u : ℝ) (t_tilde t_tilde' : ParamSeq) (h : IsNonnegFiniteTempParams u t_tilde t_tilde'),
      u ≠ 0 ∧ u ∈ Set.Ico (0 : ℝ) 1 ∧ t_tilde ≠ 0 ∧
        (let x : Fin 2 → HalfInt := ![⟨-1⟩, ⟨0⟩]
         Function.Injective x ∧
           (((Measure.prod (finiteTempMeasure h)
               (gaussianShiftMeasure ((isNonnegFiniteTempParams_def u t_tilde t_tilde').mp h).1))
               {p : YoungDiagram × ℤ | Set.range x ⊆ shiftedSchurConfig p.2 p.1}).toReal : ℂ) =
             (Matrix.of fun i j : Fin 2 ↦
               kernelCoeff (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde')
                 (fun k ↦ (fermiDiracWeight u k : ℂ)) (x i) (x j)).det) := by
  have hu : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hstar : (fun k : ℕ+ ↦ star (e1Seq k)) = e1Seq := by
    ext k
    rw [e1Seq_apply]
    split_ifs <;> simp
  have h : IsNonnegFiniteTempParams (1 / 4) e1Seq e1Seq :=
    (congrArg (IsNonnegFiniteTempParams (1 / 4) e1Seq) hstar).mp
      (isNonnegFiniteTempParams_star_self hu (hasAnalyticRadius_e1Seq one_lt_two))
  have ht0 : e1Seq ≠ 0 := fun heq ↦ by
    have h1 := congrFun heq 1
    simp [e1Seq_apply] at h1
  let x : Fin 2 → HalfInt := ![⟨-1⟩, ⟨0⟩]
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x, HalfInt.ext_iff] at hij ⊢
  exact ⟨1 / 4, e1Seq, e1Seq, h, by norm_num, hu, ht0, hx,
    finiteTempMeasure_prod_subset_shiftedSchurConfig_eq_det h hx⟩

/-- Unconditional non-degenerate joint witness for Casimir tensor commutation
(`CommutesTensorCasimir (diagMultCLM σ)`), Proposition 4.2 (`prop:schurtau`,
`tildeTauFn_prop_schurtau`), and Theorem 1.3 (`thm:thm1`, `eq:hirota`,
`2D_Toda_mult._schur._main_1_.tex:168--178, 651`, `tauFn_hirota_bilinear`) on four distinct
non-zero analytic parameter sequences `t = e1Seq`, `t' = e2Seq (1 / 2)`, `s = e1Seq`,
`s' = e2Seq (1 / 4)`, finite-temperature weight `σ = fermiDiracWeight (1 / 4)`, radius `R = 2`,
circle radius `r = 3 / 4`, and indices `m = 1, l = -1`. -/
theorem nonvacuity_toda_hirota_bilinear :
    ∃ (σ : HalfInt → ℝ) (t t' s s' : ParamSeq) (R r : ℝ) (m l : ℤ),
      IsSummableNegWeight σ ∧ CommutesTensorCasimir (diagMultCLM σ) ∧
        σ ⟨0⟩ ≠ 0 ∧ t ≠ 0 ∧ t' ≠ 0 ∧ s ≠ 0 ∧ s' ≠ 0 ∧ m ≠ l ∧
        HasAnalyticRadius t R ∧ HasAnalyticRadius t' R ∧
        HasAnalyticRadius s R ∧ HasAnalyticRadius s' R ∧
        R⁻¹ < r ∧ r < 1 ∧
        TauCeti.circleLaurentCoeff (tauHirotaLHS t t' s s' m l σ) 0 r (m - l) =
          TauCeti.circleLaurentCoeff (tauHirotaRHS t t' s s' m l σ) 0 r (l - m) := by
  have hu : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  let σ : HalfInt → ℝ := fermiDiracWeight (1 / 4)
  let t : ParamSeq := e1Seq
  let t' : ParamSeq := e2Seq (1 / 2 : ℂ)
  let s : ParamSeq := e1Seq
  let s' : ParamSeq := e2Seq (1 / 4 : ℂ)
  have hσ := isSummableNegWeight_fermiDiracWeight hu
  have hcas := commutesTensorCasimir_diagMultCLM hσ
  have hσ0 : σ ⟨0⟩ ≠ 0 := (fermiDiracWeight_pos (by norm_num) ⟨0⟩).ne'
  have ht0 : t ≠ 0 := fun heq ↦ by have h1 := congrFun heq 1; simp [t, e1Seq_apply] at h1
  have ht'0 : t' ≠ 0 := fun heq ↦ by have h2 := congrFun heq 2; simp [t', e2Seq_apply] at h2
  have hs'0 : s' ≠ 0 := fun heq ↦ by have h2 := congrFun heq 2; simp [s', e2Seq_apply] at h2
  have ht : HasAnalyticRadius t 2 := hasAnalyticRadius_e1Seq one_lt_two
  have ht' : HasAnalyticRadius t' 2 := hasAnalyticRadius_e2Seq (1 / 2 : ℂ) one_lt_two
  have hs : HasAnalyticRadius s 2 := hasAnalyticRadius_e1Seq one_lt_two
  have hs' : HasAnalyticRadius s' 2 := hasAnalyticRadius_e2Seq (1 / 4 : ℂ) one_lt_two
  exact ⟨σ, t, t', s, s', 2, 3 / 4, 1, -1, hσ, hcas, hσ0, ht0, ht'0, ht0, hs'0,
    by decide, ht, ht', hs, hs', by norm_num, by norm_num,
    tauFn_hirota_bilinear hσ ht ht' hs hs' (by norm_num) (by norm_num) 1 (-1)⟩

end Papers.arxiv_2403_18141
