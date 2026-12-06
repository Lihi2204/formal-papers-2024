module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasmi Ayoub, Azroul El Houssine, Shimi
   Mohammed, "On a novel fractional Caputo-derivative Orlicz space", arXiv:2408.01842v1,
   https://arxiv.org/abs/2408.01842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01842.CaputoOrliczSpace
public import Papers.arxiv_2408_01842.HolderCompactness

/-!
# Embeddings of the Homogeneous Caputo-Derivative Orlicz Space $\mathcal{O}_0^{\alpha,G}$

This module formalizes Propositions 3.3, 3.4, and 3.5 of Kasmi, Azroul, and Shimi
(`arXiv:2408.01842v1`) on the homogeneous zero-trace subspace
`CaputoOrliczZeroSpace α T hT G` ($\mathcal{O}_0^{\alpha,G}(\Lambda, \mathbb{R})$):
1. **Proposition 3.3 (`\label{P34}`)**: fractional integral representation
   `v = \mathbf{I}_{0^+}^\alpha ({}^C\mathfrak{D}_{0^+}^\alpha v)` a.e. on `(0, T]`, existence of a
   Hölder-continuous representative in `C([0, T], ℝ)` vanishing at `0` and `T`, and the continuous
   embedding $\mathcal{O}_0^{\alpha,G} \hookrightarrow C([0, T], \mathbb{R})$.
2. **Proposition 3.4 (`\label{P35}`, eqs. `(3.15)`–`(3.17)`)**: Poincaré-type $L^G$ estimate on
   `CaputoOrliczZeroSpace`, pointwise and $L^\infty$ bounds, and equivalence of the seminorm
   `[v]_O = ‖{}^C D_{0^+}^α v‖_G` with the ambient norm on $\mathcal{O}_0^{\alpha,G}$.
3. **Proposition 3.5**: compact embedding
   $\mathcal{O}_0^{\alpha,G} \hookrightarrow C([0, T], \mathbb{R})$.

## Main declarations
- `Papers.«arxiv-2408.01842».caputoZero_val_eq_rlIntegralLeftOrlicz`: representation
  `CaputoOrliczSpace.val v.1 = rlIntegralLeftOrlicz hα0 hT G (CaputoOrliczSpace.caputoDeriv v.1)`
  for all `v : CaputoOrliczZeroSpace α T hT G` (Proposition 3.3, `\label{P34}`).
- `Papers.«arxiv-2408.01842».caputoZeroContRep`, `caputoZeroContRep_zero`, and
  `caputoZeroContRep_T`: continuous representative on `[0, T]` with zero boundary values.
- `Papers.«arxiv-2408.01842».norm_caputoZero_val_le`, `abs_caputoZeroContRep_le`, and
  `caputoSemiNorm_equiv_norm`: Poincaré, $L^\infty$, and equivalent-norm bounds (Proposition
  3.4, `\label{P35}`).
- `Papers.«arxiv-2408.01842».caputoZeroToContinuous` and
  `Papers.«arxiv-2408.01842».isCompact_closure_image_ball_caputoZeroToContinuous`: compact linear
  embedding $\mathcal{O}_0^{\alpha,G} \hookrightarrow C([0, T], \mathbb{R})$ (Proposition 3.5).

## Source correspondence
- `main.tex` (`sec3`, lines 438–520): Propositions 3.3 (`\label{P34}`),
  3.4 (`\label{P35}`), and 3.5, and equations `(3.15)`–`(3.17)`.

## Formalization notes
- See `HolderCompactness.lean` and `README.md#formalization-notes` for equation `(3.13)` (`main.tex`
  line 409) and the
  condition `1 < α * gMin` used for the continuous embedding into $C([0, T])$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01842

section ContinuousProjections

/-- Continuous linear projection `v ↦ v.val` from `CaputoOrliczSpace α T G` to
`OrliczSpace ℝ G (intervalMeasure T)`. -/
noncomputable def caputoValCLM (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    CaputoOrliczSpace α T G →L[ℝ] OrliczSpace ℝ G (intervalMeasure T) :=
  LinearMap.mkContinuous
    { toFun := CaputoOrliczSpace.val
      map_add' := CaputoOrliczSpace.val_add
      map_smul' := fun c v ↦ by simp }
    1
    (fun v ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖CaputoOrliczSpace.val v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [CaputoOrliczSpace.norm_sq_eq]
        nlinarith [sq_nonneg ‖CaputoOrliczSpace.caputoDeriv v‖]
      nlinarith [norm_nonneg (CaputoOrliczSpace.val v), norm_nonneg v])

/-- Continuous linear projection `v ↦ v.caputoDeriv` from `CaputoOrliczSpace α T G` to
`OrliczSpace ℝ G (intervalMeasure T)`. -/
noncomputable def caputoDerivCLM (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    CaputoOrliczSpace α T G →L[ℝ] OrliczSpace ℝ G (intervalMeasure T) :=
  LinearMap.mkContinuous
    { toFun := CaputoOrliczSpace.caputoDeriv
      map_add' := CaputoOrliczSpace.caputoDeriv_add
      map_smul' := fun c v ↦ by simp }
    1
    (fun v ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖CaputoOrliczSpace.caputoDeriv v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [CaputoOrliczSpace.norm_sq_eq]
        nlinarith [sq_nonneg ‖CaputoOrliczSpace.val v‖]
      nlinarith [norm_nonneg (CaputoOrliczSpace.caputoDeriv v), norm_nonneg v])

@[simp] theorem caputoValCLM_apply (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoValCLM α T G v = CaputoOrliczSpace.val v := by
  simp [caputoValCLM]

@[simp] theorem caputoDerivCLM_apply (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoDerivCLM α T G v = CaputoOrliczSpace.caputoDeriv v := by
  simp [caputoDerivCLM]

end ContinuousProjections

section HomogeneousRepresentation

private lemma rlIntegralLeft_congr_ae {α T x : ℝ} (hxT : x ≤ T)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[intervalMeasure T] g) :
    rlIntegralLeft α 0 f x = rlIntegralLeft α 0 g x := by
  rw [rlIntegralLeft_def, rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def,
    MeasureTheory.riemannLiouvilleIntegral_def]
  refine integral_congr_ae ?_
  have hsub : f =ᵐ[volume.restrict (Ioo 0 x)] g := by
    rw [intervalMeasure_def] at hfg
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hxT)) hfg
  filter_upwards [hsub] with t ht
  rw [ht]

/-- **Proposition 3.3 (`\label{P34}`) of `main.tex` — fractional integral representation on
$\mathcal{O}_0^{\alpha,G}$**: every `v ∈ CaputoOrliczZeroSpace α T hT G` satisfies
`v.val = rlIntegralLeftOrlicz hα0 hT G v.caputoDeriv`. -/
theorem caputoZero_val_eq_rlIntegralLeftOrlicz {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    CaputoOrliczSpace.val v.1 =
      rlIntegralLeftOrlicz hα0 hT G (CaputoOrliczSpace.caputoDeriv v.1) := by
  let diffMap : CaputoOrliczSpace α T G →L[ℝ] OrliczSpace ℝ G (intervalMeasure T) :=
    caputoValCLM α T G - (rlIntegralLeftOrlicz hα0 hT G).comp (caputoDerivCLM α T G)
  have hker_closed : IsClosed (LinearMap.ker diffMap.toLinearMap : Set (CaputoOrliczSpace α T G)) :=
    isClosed_singleton.preimage diffMap.continuous
  have hsub : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G ≤
      LinearMap.ker diffMap.toLinearMap := by
    refine caputoOrliczZeroSpace_le_of_test_subset hker_closed ?_
    intro φ hφ_cd hφ_supp hφ_sub
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    dsimp [diffMap]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, caputoValCLM_apply,
      caputoDerivCLM_apply, rlIntegralLeftOrlicz_apply, sub_eq_zero]
    apply OrliczSpace.ext
    have hφ0 : φ 0 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl (0 : ℝ) (hφ_sub hm).1)
    have hval_ae := caputoTestElement_val_ae_eq hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub
    have hder_ae := caputoTestElement_caputoDeriv_ae_eq hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub
    have hrl_toOrlicz := OrliczSpace.coeFn_toOrliczSpace
      (memOrlicz_rlIntegralLeft hα0 hT
        (CaputoOrliczSpace.caputoDeriv (caputoTestElement hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub))).1
    refine hval_ae.trans (EventuallyEq.trans ?_ hrl_toOrlicz.symm)
    change φ =ᵐ[volume.restrict (Ioc 0 T)] _
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hinv := rlIntegralLeft_caputoDerivLeft hα0 hα1 (hφ_cd.of_le (by simp)).contDiffOn
      (Ioc_subset_Icc_self hx)
    rw [hφ0, sub_zero] at hinv
    rw [← hinv]
    exact rlIntegralLeft_congr_ae hx.2 hder_ae.symm
  have hv_ker := hsub v.2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv_ker
  dsimp [diffMap] at hv_ker
  exact sub_eq_zero.mp hv_ker

/-- Almost-everywhere evaluation of `v.val` as the left-sided Riemann–Liouville fractional
integral of `v.caputoDeriv` for `v ∈ CaputoOrliczZeroSpace` (`main.tex` Proposition 3.3,
`\label{P34}`). -/
theorem caputoZero_val_ae_eq_rlIntegralLeft {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    (CaputoOrliczSpace.val v.1 : ℝ → ℝ) =ᵐ[intervalMeasure T]
      rlIntegralLeft α 0 (CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) := by
  rw [caputoZero_val_eq_rlIntegralLeftOrlicz hα0 hα1 hT G v]
  exact coeFn_rlIntegralLeftOrlicz hα0 hT G (CaputoOrliczSpace.caputoDeriv v.1)

/-- The canonical continuous representative on `[0, T]` of an element
`v ∈ CaputoOrliczZeroSpace α T hT G` under `1 < α * gMin` (`main.tex` Proposition 3.3,
`\label{P34}`). -/
noncomputable def caputoZeroContRep {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    C(Icc (0 : ℝ) T, ℝ) :=
  rlIntegralLeftCont hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg
    (CaputoOrliczSpace.caputoDeriv v.1)

/-- Left endpoint boundary condition `v(0) = 0` for `caputoZeroContRep` (`main.tex` line 298). -/
@[simp] theorem caputoZeroContRep_zero {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    caputoZeroContRep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg v
      ⟨0, ⟨le_rfl, hT.le⟩⟩ = 0 := by
  simp [caputoZeroContRep]

/-- Right endpoint boundary condition `v(T) = 0` for `caputoZeroContRep`
(`main.tex` line 298). -/
@[simp] theorem caputoZeroContRep_T {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    caputoZeroContRep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg v
      ⟨T, ⟨hT.le, le_rfl⟩⟩ = 0 := by
  let xT : Icc (0 : ℝ) T := ⟨T, ⟨hT.le, le_rfl⟩⟩
  let evalT : CaputoOrliczSpace α T G →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ xT).comp
      ((rlIntegralLeftCont hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg).comp
        (caputoDerivCLM α T G))
  have hker_closed : IsClosed (LinearMap.ker evalT.toLinearMap : Set (CaputoOrliczSpace α T G)) :=
    isClosed_singleton.preimage evalT.continuous
  have hsub : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G ≤
      LinearMap.ker evalT.toLinearMap := by
    refine caputoOrliczZeroSpace_le_of_test_subset hker_closed ?_
    intro φ hφ_cd hφ_supp hφ_sub
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    dsimp [evalT, xT]
    simp only [ContinuousMap.evalCLM_apply, caputoDerivCLM_apply, rlIntegralLeftCont_apply]
    have hφ0 : φ 0 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl (0 : ℝ) (hφ_sub hm).1)
    have hφT : φ T = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl T (hφ_sub hm).2)
    have hder_ae := caputoTestElement_caputoDeriv_ae_eq hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub
    have hinv := rlIntegralLeft_caputoDerivLeft hα0 hα1 (hφ_cd.of_le (by simp)).contDiffOn
      (show T ∈ Icc (0 : ℝ) T from ⟨hT.le, le_rfl⟩)
    rw [hφT, hφ0, sub_self] at hinv
    conv_rhs => rw [← hinv]
    exact rlIntegralLeft_congr_ae le_rfl hder_ae
  have hv_ker := hsub v.2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv_ker
  exact hv_ker

/-- Almost-everywhere agreement of `v.val` with its continuous representative
`caputoZeroContRep` on `(0, T]` (`main.tex` Proposition 3.3, `\label{P34}`). -/
theorem caputoZeroContRep_ae_eq {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    ∀ᵐ x ∂(intervalMeasure T), ∃ hx : x ∈ Icc (0 : ℝ) T,
      (CaputoOrliczSpace.val v.1 : ℝ → ℝ) x =
        caputoZeroContRep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg v ⟨x, hx⟩ := by
  have hmem : ∀ᵐ x ∂(intervalMeasure T), x ∈ Ioc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hmem, caputoZero_val_ae_eq_rlIntegralLeft hα0 hα1 hT G v] with x hx hval
  refine ⟨Ioc_subset_Icc_self hx, ?_⟩
  rw [hval, caputoZeroContRep, rlIntegralLeftCont_apply]

end HomogeneousRepresentation

section HomogeneousBoundsAndCompactness

/-- **Proposition 3.4 (`\label{P35}`, eq. `(3.15)`) of `main.tex` — Poincaré-type Orlicz norm
bound**:
for every `v ∈ CaputoOrliczZeroSpace α T hT G`,
`‖CaputoOrliczSpace.val v.1‖ ≤ (T ^ α / Real.Gamma (α + 1)) * caputoSemiNorm v.1`. -/
theorem norm_caputoZero_val_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    ‖CaputoOrliczSpace.val v.1‖ ≤ T ^ α / Real.Gamma (α + 1) * caputoSemiNorm v.1 := by
  rw [caputoZero_val_eq_rlIntegralLeftOrlicz hα0 hα1 hT G v, caputoSemiNorm_def]
  exact norm_rlIntegralLeftOrlicz_le hα0 hT G (CaputoOrliczSpace.caputoDeriv v.1)

/-- **Proposition 3.4 (`\label{P35}`, eq. `(3.16)`) of `main.tex` — pointwise bound on
$\mathcal{O}_0^{\alpha,G}$**:
`|caputoZeroContRep ... v x| ≤`
`supBoundConst α T ϕ gMin * x.1 ^ (α - 1 / gMin) * caputoSemiNorm v.1`. -/
theorem abs_caputoZeroContRep_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G)
    (x : Icc (0 : ℝ) T) :
    |caputoZeroContRep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg v x| ≤
      supBoundConst α T ϕ gMin * x.1 ^ (α - 1 / gMin) * caputoSemiNorm v.1 := by
  rw [caputoZeroContRep, rlIntegralLeftCont_apply, caputoSemiNorm_def]
  exact abs_rlIntegralLeft_le hα0 hα1 hT hϕ hG_eq hsim hgMin1 hgMinMax hαg
    (CaputoOrliczSpace.caputoDeriv v.1) x.2

/-- **Proposition 3.4 (`\label{P35}`, eq. `(3.16)`) of `main.tex` — $L^\infty$ bound on
$\mathcal{O}_0^{\alpha,G}$**:
`‖caputoZeroContRep ... v‖ ≤`
`supBoundConst α T ϕ gMin * T ^ (α - 1 / gMin) * caputoSemiNorm v.1`. -/
theorem norm_caputoZeroContRep_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    ‖caputoZeroContRep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg v‖ ≤
      supBoundConst α T ϕ gMin * T ^ (α - 1 / gMin) * caputoSemiNorm v.1 := by
  rw [caputoZeroContRep, caputoSemiNorm_def]
  exact norm_rlIntegralLeftCont_le hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg
    (CaputoOrliczSpace.caputoDeriv v.1)

/-- **Proposition 3.4 (`\label{P35}`, eq. `(3.17)`) of `main.tex` — norm equivalence on
$\mathcal{O}_0^{\alpha,G}$**: `[v]_O = ‖{}^C D_{0^+}^α v‖_G` is bi-Lipschitz equivalent to both
the ambient $\ell^2$ norm `‖v.1‖` and the paper's sum norm `caputoAddNorm v.1`. -/
theorem caputoSemiNorm_equiv_norm {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    caputoSemiNorm v.1 ≤ ‖v.1‖ ∧
      ‖v.1‖ ≤ Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1) * caputoSemiNorm v.1 ∧
      caputoAddNorm v.1 ≤ (T ^ α / Real.Gamma (α + 1) + 1) * caputoSemiNorm v.1 := by
  have hpoinc := norm_caputoZero_val_le hα0 hα1 hT G v
  have hsemi0 := caputoSemiNorm_nonneg v.1
  have hlo : caputoSemiNorm v.1 ≤ ‖v.1‖ := by
    have hsq : (caputoSemiNorm v.1) ^ 2 ≤ ‖v.1‖ ^ 2 := by
      rw [caputoSemiNorm_def, CaputoOrliczSpace.norm_sq_eq]
      nlinarith [sq_nonneg ‖CaputoOrliczSpace.val v.1‖]
    nlinarith [norm_nonneg v.1]
  have hC_pos : 0 < T ^ α / Real.Gamma (α + 1) :=
    div_pos (Real.rpow_pos_of_pos hT α) (Real.Gamma_pos_of_pos (by linarith))
  have hrad_pos : 0 < (T ^ α / Real.Gamma (α + 1)) ^ 2 + 1 := by positivity
  have hhi : ‖v.1‖ ≤ Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1) * caputoSemiNorm v.1 := by
    have hsq : ‖v.1‖ ^ 2 ≤
        (Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1) * caputoSemiNorm v.1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_pos.le, CaputoOrliczSpace.norm_sq_eq, ← caputoSemiNorm_def]
      have hval_sq : ‖CaputoOrliczSpace.val v.1‖ ^ 2 ≤
          ((T ^ α / Real.Gamma (α + 1)) * caputoSemiNorm v.1) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_pos.le hsemi0)).2 hpoinc
      nlinarith
    have hrhs0 : 0 ≤ Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1) * caputoSemiNorm v.1 :=
      mul_nonneg (Real.sqrt_nonneg _) hsemi0
    nlinarith [norm_nonneg v.1]
  have hadd : caputoAddNorm v.1 ≤ (T ^ α / Real.Gamma (α + 1) + 1) * caputoSemiNorm v.1 := by
    rw [caputoAddNorm_def, ← caputoSemiNorm_def]
    linarith
  exact ⟨hlo, hhi, hadd⟩

/-- Vanishing of `caputoSemiNorm v.1` characterizes the zero element of
`CaputoOrliczZeroSpace α T hT G`. -/
theorem caputoZero_eq_zero_of_caputoSemiNorm_eq_zero {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    {v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G}
    (hv : caputoSemiNorm v.1 = 0) : v = 0 := by
  have hnorm_le := (caputoSemiNorm_equiv_norm hα0 hα1 hT G v).2.1
  rw [hv, mul_zero] at hnorm_le
  exact Subtype.ext (norm_le_zero_iff.1 hnorm_le)

/-- The continuous linear embedding $\mathcal{O}_0^{\alpha,G} \hookrightarrow C([0, T], \mathbb{R})$
(`main.tex` Propositions 3.3–3.5, `\label{P34}`–`\label{P35}`). -/
noncomputable def caputoZeroToContinuous {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) :
    CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G →L[ℝ] C(Icc (0 : ℝ) T, ℝ) :=
  (rlIntegralLeftCont hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg).comp
    ((caputoDerivCLM α T G).comp
      (CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G).subtypeL)

@[simp] theorem caputoZeroToContinuous_apply {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    caputoZeroToContinuous hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg v =
      caputoZeroContRep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg v := by
  simp [caputoZeroToContinuous, caputoZeroContRep]

/-- **Proposition 3.5 of `main.tex` — compact embedding $\mathcal{O}_0^{\alpha,G} \hookrightarrow
C([0, T], \mathbb{R})$**: for every `R : ℝ`, the image of `Metric.closedBall 0 R` in
`CaputoOrliczZeroSpace` has compact closure in `C(Icc (0 : ℝ) T, ℝ)`. -/
theorem isCompact_closure_image_ball_caputoZeroToContinuous {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (hϕ : IsNFunctionDensity ϕ) (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (R : ℝ) :
    IsCompact (closure
      (caputoZeroToContinuous hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ''
        Metric.closedBall 0 R)) := by
  have hsub : caputoZeroToContinuous hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ''
      Metric.closedBall 0 R ⊆
      rlIntegralLeftCont hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ''
        Metric.closedBall 0 R := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨CaputoOrliczSpace.caputoDeriv v.1, ?_, by simp [caputoZeroToContinuous]⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    rw [← caputoSemiNorm_def]
    exact (caputoSemiNorm_equiv_norm hα0 hα1 hT G v).1.trans hv
  exact (isCompact_closure_image_ball_rlIntegralLeftCont hα0 hα1 hT G hϕ hG_eq
    hsim hgMin1 hgMinMax hαg R).of_isClosed_subset isClosed_closure
    (closure_mono hsub)

end HomogeneousBoundsAndCompactness

end Papers.arxiv_2408_01842
