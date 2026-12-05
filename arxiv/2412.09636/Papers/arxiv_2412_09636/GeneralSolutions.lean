module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Yehorchenko, "Eikonal 2.0: General
   Solutions for Modified Eikonal Equations", arXiv:2412.09636 (v1),
   https://arxiv.org/abs/2412.09636v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09636.GeneralFamilies
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# IFT Existence, Hessian Rank Bounds, and Local Completeness for General Solutions

Proves local Implicit Function Theorem existence and Hessian rank bounds `rank U ≤ k` for
`k`-parameter (`0 ≤ k ≤ n`) and `n`-parameter implicit general solutions of `u_a u_a = F(u_t)`,
together with the local completeness converse when `spatialHessianRank u p₀ = n`, verified under
standard Lean axioms.

## Main declarations

- `exists_isModifiedEikonalSolOn_kParam_of_nondegenerate`, `spacetimeHessianRank_le_k_of_kParam`,
  `spatialHessianRank_le_k_of_kParam`, `exists_modifiedEikonalSolOn_hessianRank_eq`.
- `exists_isModifiedEikonalSolOn_nParam_of_nondegenerate`,
  `exists_nParam_representation_of_spatialHessianRank_eq_n`.

## Source correspondence

- `main.tex` (`arXiv:2412.09636v1`):
  - Section 2, `\label{gseik1-nn}` (lines 153–160) and `k`-parameter solutions (lines 168–178).

## Formalization Notes

- Section 2 (line 177): `Ψ(τ_d)` and `w_m(τ_d)` depend on `k` parameters `τ ∈ SpaceCoord k`
  rather than `n` parameters.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_09636

open Filter Function Manifold Matrix Set Topology
open scoped ContDiff Matrix

private abbrev tProj (n : ℕ) : Spacetime n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n)
private abbrev xProj {n : ℕ} (a : Fin n) : Spacetime n →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n))
private abbrev τProj {k : ℕ} (b : Fin k) : SpaceCoord k →L[ℝ] ℝ := EuclideanSpace.proj b

private lemma eucSymm_apply {k : ℕ} (f : Fin k → ℝ) (b : Fin k) :
    ((EuclideanSpace.equiv (Fin k) ℝ).symm f) b = f b := rfl

private lemma contDiffAt_open_nbhd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {m : ℕ}
    (hf : ContDiffAt ℝ m f x) : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ m f U := by
  obtain ⟨U, hU, hx, h⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at h; exact ⟨U, hU, hx, h⟩

/-! ### 1. Local IFT existence and Hessian rank bounds -/

section ExistenceAndRank

private lemma contDiffOn_kParamStationaryMap {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {UΦ : Set ℝ}
    {V : Set (SpaceCoord k)} (hUΦ : IsOpen UΦ) (hV : IsOpen V) (hΦ : ContDiffOn ℝ 2 Φ UΦ)
    (hw : ∀ m, ContDiffOn ℝ 2 (w m) V) (hΨ : ContDiffOn ℝ 2 Ψ V)
    (hmaps : MapsTo (kParamNormSq w) V UΦ) :
    ContDiffOn ℝ 1 (kParamStationaryMap hkn Φ w Ψ) (Set.univ ×ˢ V) := by
  have hkn_c : ContDiffOn ℝ 1 (kParamNormSq w) V := by
    rw [kParamNormSq_def]
    exact (ContDiffOn.sum fun d _ ↦ ((τProj d).contDiff.contDiffOn (s := V)).pow 2).add
      (ContDiffOn.sum fun m _ ↦ ((hw m).of_le (by norm_num)).pow 2)
  have hderivΦ : ContDiffOn ℝ 1 (fun q : Spacetime n × SpaceCoord k ↦
      deriv Φ (kParamNormSq w q.2)) (Set.univ ×ˢ V) :=
    ((hΦ.deriv_of_isOpen hUΦ (by norm_num)).comp hkn_c hmaps).comp contDiffOn_snd (fun _ h ↦ h.2)
  refine ((EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun b ↦ ?_)
  have hx : ContDiffOn ℝ 1 (fun q : Spacetime n × SpaceCoord k ↦ q.1.2 (Fin.castLE hkn b))
      (Set.univ ×ˢ V) := ((xProj (Fin.castLE hkn b)).contDiff.comp contDiff_fst).contDiffOn
  have ht : ContDiffOn ℝ 1 (fun q : Spacetime n × SpaceCoord k ↦ q.1.1) (Set.univ ×ˢ V) :=
    ((tProj n).contDiff.comp contDiff_fst).contDiffOn
  have hτb : ContDiffOn ℝ 1 (fun q : Spacetime n × SpaceCoord k ↦ q.2 b) (Set.univ ×ˢ V) :=
    ((τProj b).contDiff.comp contDiff_snd).contDiffOn
  have hwd : ∀ m, ContDiffOn ℝ 1 (fun q : Spacetime n × SpaceCoord k ↦
      TauCeti.coordinateDeriv [b] (w m) q.2) (Set.univ ×ˢ V) := fun m ↦
    (contDiffOn_coordinateDeriv_of_isOpen hV (hw m) b).comp contDiffOn_snd
      (fun _ (h : _ ∈ Set.univ ×ˢ V) ↦ h.2)
  have hsum1 : ContDiffOn ℝ 1 (fun q : Spacetime n × SpaceCoord k ↦
      ∑ m : Fin (n - k), w m q.2 * TauCeti.coordinateDeriv [b] (w m) q.2) (Set.univ ×ˢ V) :=
    ContDiffOn.sum fun m _ ↦ (((hw m).of_le (by norm_num)).comp contDiffOn_snd
      (fun _ (h : _ ∈ Set.univ ×ˢ V) ↦ h.2)).mul (hwd m)
  have hsum2 : ContDiffOn ℝ 1 (fun q : Spacetime n × SpaceCoord k ↦
      ∑ m : Fin (n - k), TauCeti.coordinateDeriv [b] (w m) q.2 * q.1.2 ⟨k + m.1, by omega⟩)
      (Set.univ ×ˢ V) := ContDiffOn.sum fun m _ ↦ (hwd m).mul
    ((xProj (n := n) ⟨k + m.1, by omega⟩).contDiff.comp contDiff_fst).contDiffOn
  have hΨd : ContDiffOn ℝ 1 (fun q : Spacetime n × SpaceCoord k ↦
      TauCeti.coordinateDeriv [b] Ψ q.2) (Set.univ ×ˢ V) :=
    (contDiffOn_coordinateDeriv_of_isOpen hV hΨ b).comp contDiffOn_snd
      (fun _ (h : _ ∈ Set.univ ×ˢ V) ↦ h.2)
  simpa [kParamStationaryEq_apply] using
    ((hx.sub (ht.mul ((contDiffOn_const.mul (hτb.add hsum1)).mul hderivΦ))).sub hsum2).sub hΨd

private lemma exists_kParam_ift_aux {k n : ℕ} (hkn : k ≤ n) {F Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {p₀ : Spacetime n}
    {τ₀ : SpaceCoord k} (hstat₀ : ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p₀ τ₀ b = 0)
    (hΦ : ContDiffAt ℝ 2 Φ (kParamNormSq w τ₀)) (hw : ∀ m, ContDiffAt ℝ 2 (w m) τ₀)
    (hΨ : ContDiffAt ℝ 2 Ψ τ₀) (hF : ∀ᶠ s in 𝓝 (kParamNormSq w τ₀), F (Φ s) = s)
    (hi : (fderiv ℝ (fun τ ↦ kParamStationaryMap hkn Φ w Ψ (p₀, τ)) τ₀).IsInvertible) :
    ∃ (Ω : Set (Spacetime n)) (τMap : Spacetime n → SpaceCoord k),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ ContDiffOn ℝ 1 τMap Ω ∧ τMap p₀ = τ₀ ∧
        (∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p))) ∧
        (∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p)) ∧
        (∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p)) ∧
        (∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ kParamFormula hkn Φ w Ψ p (τMap p)) Ω ∧
        IsModifiedEikonalSolOn F Ω (fun p ↦ kParamFormula hkn Φ w Ψ p (τMap p)) := by
  obtain ⟨UΦ, hUΦ_open, hUΦ_mem, hΦ_on⟩ := contDiffAt_open_nbhd hΦ
  choose Vm hVm_open hVm_mem hw_on using fun m ↦ contDiffAt_open_nbhd (hw m)
  obtain ⟨VΨ, hVΨ_open, hVΨ_mem, hΨ_on⟩ := contDiffAt_open_nbhd hΨ
  have hkn_c : ContinuousAt (kParamNormSq w) τ₀ := by
    rw [kParamNormSq_def]
    exact ((ContDiffAt.sum fun d _ ↦ ((τProj d).contDiff.contDiffAt).pow 2).add
      (ContDiffAt.sum fun m _ ↦ (hw m).pow 2)).continuousAt
  let V₀ : Set (SpaceCoord k) := VΨ ∩ (⋂ m : Fin (n - k), Vm m) ∩
    interior ((kParamNormSq w) ⁻¹' UΦ) ∩ interior ((kParamNormSq w) ⁻¹' {s | F (Φ s) = s})
  have hV₀_open : IsOpen V₀ :=
    ((hVΨ_open.inter (isOpen_iInter_of_finite hVm_open)).inter isOpen_interior).inter
      isOpen_interior
  have hτ₀_V₀ : τ₀ ∈ V₀ := ⟨⟨⟨hVΨ_mem, mem_iInter.mpr hVm_mem⟩,
    mem_interior_iff_mem_nhds.mpr (hkn_c (hUΦ_open.mem_nhds hUΦ_mem))⟩,
    mem_interior_iff_mem_nhds.mpr (hkn_c hF)⟩
  have hf_on : ContDiffOn ℝ 1 (kParamStationaryMap hkn Φ w Ψ) (Set.univ ×ˢ V₀) :=
    contDiffOn_kParamStationaryMap hkn hUΦ_open hV₀_open hΦ_on
      (fun m ↦ (hw_on m).mono fun _ h ↦ mem_iInter.mp h.1.1.2 m) (hΨ_on.mono fun _ h ↦ h.1.1.1)
      (fun _ h ↦ interior_subset (s := (kParamNormSq w) ⁻¹' UΦ) h.1.2)
  have hs_open : IsOpen (Set.univ ×ˢ V₀ : Set (Spacetime n × SpaceCoord k)) :=
    isOpen_univ.prod hV₀_open
  have hpt : (p₀, τ₀) ∈ (Set.univ ×ˢ V₀ : Set (Spacetime n × SpaceCoord k)) := ⟨trivial, hτ₀_V₀⟩
  have hinr : fderiv ℝ (kParamStationaryMap hkn Φ w Ψ) (p₀, τ₀) ∘L
      ContinuousLinearMap.inr ℝ (Spacetime n) (SpaceCoord k) =
      fderiv ℝ (fun τ ↦ kParamStationaryMap hkn Φ w Ψ (p₀, τ)) τ₀ :=
    ((((hf_on.contDiffAt (hs_open.mem_nhds hpt)).differentiableAt one_ne_zero).hasFDerivAt.comp
      τ₀ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id τ₀))).fderiv).symm
  have hi' : (fderiv ℝ (kParamStationaryMap hkn Φ w Ψ) (p₀, τ₀) ∘L
      ContinuousLinearMap.inr ℝ (Spacetime n) (SpaceCoord k)).IsInvertible := hinr ▸ hi
  obtain ⟨U, hU_open, hp₀_U, hτ_on⟩ :=
    hf_on.exists_isOpen_contDiffOn_implicitFunction hs_open hpt one_ne_zero hi'
  let τMap := (hf_on.contDiffAt (hs_open.mem_nhds hpt)).implicitFunction one_ne_zero hi'
  have hτ_val : τMap p₀ = τ₀ := ContDiffAt.implicitFunction_apply_self _ one_ne_zero hi'
  have hτ_eq : ∀ᶠ p in 𝓝 p₀, kParamStationaryMap hkn Φ w Ψ (p, τMap p) = 0 := by
    have h0 : kParamStationaryMap hkn Φ w Ψ (p₀, τ₀) = 0 := by
      ext b; rw [kParamStationaryMap_apply]; exact hstat₀ b
    simpa [h0] using ContDiffAt.eventually_apply_implicitFunction
      (hf_on.contDiffAt (hs_open.mem_nhds hpt)) one_ne_zero hi'
  have hτ_in : ∀ᶠ p in 𝓝 p₀, τMap p ∈ V₀ := by
    have hmem : V₀ ∈ 𝓝 (τMap p₀) := by rw [hτ_val]; exact hV₀_open.mem_nhds hτ₀_V₀
    exact (hτ_on.continuousOn.continuousAt (hU_open.mem_nhds hp₀_U)).tendsto hmem
  obtain ⟨W, hW_sub, hW_open, hp₀_W⟩ := mem_nhds_iff.mp (hτ_eq.and hτ_in)
  let Ω := U ∩ W
  have hΩ_open : IsOpen Ω := hU_open.inter hW_open
  have hτ_Ω : ContDiffOn ℝ 1 τMap Ω := hτ_on.mono inter_subset_left
  have hΦ_Ω : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)) := fun p hp ↦
    (hΦ_on.of_le (by norm_num)).contDiffAt
      (hUΦ_open.mem_nhds (interior_subset (s := (kParamNormSq w) ⁻¹' UΦ) (hW_sub hp.2).2.1.2))
  have hw_Ω : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p) := fun p hp m ↦
    ((hw_on m).of_le (by norm_num)).contDiffAt
      ((hVm_open m).mem_nhds (mem_iInter.mp (hW_sub hp.2).2.1.1.2 m))
  have hΨ_Ω : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p) := fun p hp ↦
    (hΨ_on.of_le (by norm_num)).contDiffAt (hVΨ_open.mem_nhds (hW_sub hp.2).2.1.1.1)
  have hstat_Ω : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0 :=
    fun p hp b ↦ by simpa using congrArg (fun v : SpaceCoord k ↦ v b) (hW_sub hp.2).1
  refine ⟨Ω, τMap, hΩ_open, ⟨hp₀_U, hp₀_W⟩, hτ_Ω, hτ_val, hΦ_Ω, hw_Ω, hΨ_Ω, hstat_Ω,
    kParam_u_contDiffOn_two hkn hΩ_open hτ_Ω hΦ_Ω hw_Ω hΨ_Ω hstat_Ω,
    isModifiedEikonalSolOn_of_kParam hkn hΩ_open hτ_Ω hΦ_Ω hw_Ω hΨ_Ω
      (fun p hp ↦ interior_subset (s := (kParamNormSq w) ⁻¹' {s | F (Φ s) = s})
        (hW_sub hp.2).2.2) hstat_Ω⟩

/-- **Local IFT existence for the `k`-parameter general solution.** -/
theorem exists_isModifiedEikonalSolOn_kParam_of_nondegenerate {k n : ℕ} (hkn : k ≤ n)
    {F Φ : ℝ → ℝ} {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {p₀ : Spacetime n}
    {τ₀ : SpaceCoord k} (hstat₀ : ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p₀ τ₀ b = 0)
    (hΦ : ContDiffAt ℝ 2 Φ (kParamNormSq w τ₀)) (hw : ∀ m, ContDiffAt ℝ 2 (w m) τ₀)
    (hΨ : ContDiffAt ℝ 2 Ψ τ₀) (hF : ∀ᶠ s in 𝓝 (kParamNormSq w τ₀), F (Φ s) = s)
    (hi : (fderiv ℝ (fun τ ↦ kParamStationaryMap hkn Φ w Ψ (p₀, τ)) τ₀).IsInvertible) :
    ∃ (Ω : Set (Spacetime n)) (τMap : Spacetime n → SpaceCoord k),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ ContDiffOn ℝ 1 τMap Ω ∧ τMap p₀ = τ₀ ∧
        (∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ kParamFormula hkn Φ w Ψ p (τMap p)) Ω ∧
        IsModifiedEikonalSolOn F Ω (fun p ↦ kParamFormula hkn Φ w Ψ p (τMap p)) := by
  obtain ⟨Ω, τMap, hΩ, hp₀, hτ, hτ₀, _, _, _, hstat, hu2, hsol⟩ :=
    exists_kParam_ift_aux hkn hstat₀ hΦ hw hΨ hF hi
  exact ⟨Ω, τMap, hΩ, hp₀, hτ, hτ₀, hstat, hu2, hsol⟩

/-- Rank bound `spacetimeHessianRank u p ≤ k` for any stationary `k`-parameter solution. -/
theorem spacetimeHessianRank_le_k_of_kParam {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {τMap : Spacetime n → SpaceCoord k}
    {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0)
    {p : Spacetime n} (hp : p ∈ Ω) :
    spacetimeHessianRank (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p ≤ k := by
  let u := fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)
  let G : SpaceCoord k → (Spacetime n →L[ℝ] ℝ) := fun τ ↦ Φ (kParamNormSq w τ) • tProj n +
    ∑ a : Fin n, (if h : a.1 < k then -τ ⟨a.1, h⟩ else w ⟨a.1 - k, by omega⟩ τ) • xProj a
  have hG_diff : DifferentiableAt ℝ G (τMap p) := by
    have hwd : ∀ m, DifferentiableAt ℝ (w m) (τMap p) :=
      fun m ↦ (hw p hp m).differentiableAt one_ne_zero
    have hΦn : DifferentiableAt ℝ (fun τ ↦ Φ (kParamNormSq w τ)) (τMap p) :=
      (((hΦ p hp).differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt (τMap p)
        (hasFDerivAt_kParamNormSq_tau hwd)).differentiableAt
    refine (hΦn.smul_const (tProj n)).add (DifferentiableAt.fun_sum fun a _ ↦ ?_)
    by_cases h : a.1 < k
    · exact (((τProj ⟨a.1, h⟩).differentiableAt.fun_neg).smul_const (xProj a)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp only [h, ↓reduceDIte, τProj, PiLp.proj_apply])
    · exact ((hwd ⟨a.1 - k, by omega⟩).smul_const (xProj a)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp [h])
  have hf_ev : fderiv ℝ u =ᶠ[𝓝 p] fun q ↦ G (τMap q) :=
    Eventually.mono (hΩ.mem_nhds hp) fun q hq ↦
      kParam_fderiv_comp_eq hkn hΩ hτ hΦ hw hΨ hstat q hq
  have hchain : fderiv ℝ (fderiv ℝ u) p = (fderiv ℝ G (τMap p)).comp (fderiv ℝ τMap p) := by
    rw [hf_ev.fderiv_eq]
    exact (hG_diff.hasFDerivAt.comp p
      ((hτ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  let A : Matrix (Fin (n + 1)) (Fin k) ℝ := Matrix.of fun μ b ↦ fderiv ℝ τMap p (spacetimeBasis μ) b
  let B : Matrix (Fin k) (Fin (n + 1)) ℝ :=
    Matrix.of fun b ν ↦ fderiv ℝ G (τMap p) (EuclideanSpace.single b (1 : ℝ)) (spacetimeBasis ν)
  have hM : spacetimeHessianMatrix u p = A * B := by
    ext μ ν; rw [spacetimeHessianMatrix_apply, hchain, Matrix.mul_apply]
    have hexp : fderiv ℝ τMap p (spacetimeBasis μ) =
        ∑ b : Fin k, (fderiv ℝ τMap p (spacetimeBasis μ) b) • EuclideanSpace.single b (1 : ℝ) := by
      ext d; simp [← spaceBasis_def, spaceBasis_apply]
    conv_lhs => rw [ContinuousLinearMap.comp_apply, hexp, map_sum]
    simp [A, B, sum_apply, smul_apply, smul_eq_mul]
  rw [spacetimeHessianRank_def, hM]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

/-- Spatial Hessian rank bound `spatialHessianRank u p ≤ k` for any stationary `k`-parameter
solution. -/
theorem spatialHessianRank_le_k_of_kParam {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {τMap : Spacetime n → SpaceCoord k}
    {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0)
    {p : Spacetime n} (hp : p ∈ Ω) :
    spatialHessianRank (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p ≤ k :=
  (spatialHessianRank_le_spacetimeHessianRank _ p).trans
    (spacetimeHessianRank_le_k_of_kParam hkn hΩ hτ hΦ hw hΨ hstat hp)

/-- **Exact realization of all Hessian ranks `0 ≤ k ≤ n` (`main.tex` line 127):** for every
`0 ≤ k ≤ n` and any smooth `Φ` locally inverting `F` near `0`, there exists an open neighborhood
`Ω` of `(0, 0)` and a stationary `k`-parameter `C^2` solution `u` of `u_a u_a = F(u_t)` on `Ω` whose
spatial and full spacetime Hessian ranks at `(0, 0)` both equal `k`. -/
theorem exists_modifiedEikonalSolOn_hessianRank_eq {k n : ℕ} (hkn : k ≤ n) {F Φ : ℝ → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hF : ∀ᶠ s in 𝓝 0, F (Φ s) = s) :
    ∃ (Ω : Set (Spacetime n)) (u : Spacetime n → ℝ),
      IsOpen Ω ∧ ((0 : ℝ), (0 : SpaceCoord n)) ∈ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
        IsModifiedEikonalSolOn F Ω u ∧ spatialHessianRank u (0, 0) = k ∧
        spacetimeHessianRank u (0, 0) = k := by
  let w0 : Fin (n - k) → SpaceCoord k → ℝ := fun _ _ ↦ 0
  let Ψ0 : SpaceCoord k → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∑ d : Fin k, (τ d) ^ 2
  have hΨ0_c : ContDiff ℝ ∞ Ψ0 :=
    contDiff_const.mul (ContDiff.sum fun d _ ↦ (τProj d).contDiff.pow 2)
  have hΨ0_d : ∀ τ : SpaceCoord k, ∀ b : Fin k,
      TauCeti.coordinateDeriv [b] Ψ0 τ = τ b := fun τ b ↦ by
    have hfd : HasFDerivAt Ψ0 (∑ d : Fin k, τ d • τProj d) τ :=
      ((HasFDerivAt.fun_sum fun d _ ↦ ((τProj d).hasFDerivAt (x := τ)).pow 2).const_mul
        (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, sum_apply, smul_eq_mul, τProj, PiLp.proj_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by ring)
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfd.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul, τProj, PiLp.proj_apply]
    change ∑ d : Fin k, τ d * EuclideanSpace.single b (1 : ℝ) d = τ b
    simp_rw [← spaceBasis_def, spaceBasis_apply, mul_ite, mul_one, mul_zero]
    simp
  have hi : (fderiv ℝ (fun τ ↦ kParamStationaryMap hkn Φ w0 Ψ0 ((0, 0), τ)) 0).IsInvertible := by
    have heq : (fun τ ↦ kParamStationaryMap hkn Φ w0 Ψ0 ((0, 0), τ)) = fun τ ↦ -τ := by
      ext τ b; simp [w0, hΨ0_d]
    rw [heq, show fderiv ℝ (fun τ : SpaceCoord k ↦ -τ) 0 = -ContinuousLinearMap.id ℝ (SpaceCoord k)
      from (hasFDerivAt_id (0 : SpaceCoord k)).neg.fderiv]
    exact ⟨ContinuousLinearEquiv.ofBijective (-ContinuousLinearMap.id ℝ (SpaceCoord k))
      (LinearMap.ker_eq_bot.mpr neg_injective) (LinearMap.range_eq_top.mpr neg_surjective), rfl⟩
  obtain ⟨Ω, τMap, hΩ, h0, hτ, hτ0, hPhiΩ, hwΩ, hΨΩ, hstat, hu2, hsol⟩ :=
    exists_kParam_ift_aux hkn (fun b ↦ by simp [hΨ0_d])
      (by simpa [w0] using hΦ) (fun _ ↦ contDiffAt_const)
      ((hΨ0_c.of_le (by norm_num)).contDiffAt) (by simpa [w0] using hF) hi
  let u := fun q ↦ kParamFormula hkn Φ w0 Ψ0 q (τMap q)
  have hτ_diff : DifferentiableAt ℝ τMap (0, 0) :=
    (hτ.contDiffAt (hΩ.mem_nhds h0)).differentiableAt one_ne_zero
  have hu2_diff : DifferentiableAt ℝ (fderiv ℝ u) (0, 0) :=
    ((hu2.fderiv_of_isOpen hΩ (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hΩ.mem_nhds h0)
  have hτ_deriv : ∀ b d : Fin k,
      fderiv ℝ τMap (0, 0) (0, spaceBasis (Fin.castLE hkn b)) d =
        if d = b then 1 else 0 := fun b d ↦ by
    have hstat_ev : (fun q : Spacetime n ↦ q.2 (Fin.castLE hkn d) -
        q.1 * (2 * τMap q d * deriv Φ (∑ i : Fin k, (τMap q i) ^ 2)) - τMap q d) =ᶠ[𝓝 (0, 0)] 0 :=
      Eventually.mono (hΩ.mem_nhds h0) fun q hq ↦ by
        have hcd : ∀ τ, TauCeti.coordinateDeriv [d] (fun _ : SpaceCoord k ↦ (0 : ℝ)) τ = 0 :=
          fun τ ↦ by
            rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, fderiv_const_apply]
            simp
        simpa [kParamStationaryEq_apply, w0, kParamNormSq_apply, hΨ0_d, hcd] using hstat q hq d
    have hsq_d : DifferentiableAt ℝ (fun q : Spacetime n ↦
        2 * τMap q d * deriv Φ (∑ i : Fin k, (τMap q i) ^ 2)) (0, 0) := by
      have hΦ1 : DifferentiableAt ℝ (deriv Φ)
          (∑ i : Fin k, (τMap ((0 : ℝ), (0 : SpaceCoord n)) i) ^ 2) := by
        obtain ⟨UΦ, hUΦ, h0U, hΦon⟩ := contDiffAt_open_nbhd hΦ
        have hd : ContDiffOn ℝ 1 (deriv Φ) UΦ := hΦon.deriv_of_isOpen hUΦ (by norm_num)
        simpa [hτ0] using (hd.differentiableOn one_ne_zero).differentiableAt (hUΦ.mem_nhds h0U)
      have hsum_d : DifferentiableAt ℝ (fun q : Spacetime n ↦ ∑ i : Fin k, (τMap q i) ^ 2)
          ((0 : ℝ), (0 : SpaceCoord n)) :=
        DifferentiableAt.fun_sum fun i _ ↦ ((τProj i).differentiableAt.comp _ hτ_diff).pow 2
      have hΦq : DifferentiableAt ℝ (fun q : Spacetime n ↦
          deriv Φ (∑ i : Fin k, (τMap q i) ^ 2)) ((0 : ℝ), (0 : SpaceCoord n)) :=
        DifferentiableAt.comp (g := deriv Φ) ((0 : ℝ), (0 : SpaceCoord n)) hΦ1 hsum_d
      exact ((differentiableAt_const 2).mul ((τProj d).differentiableAt.comp _ hτ_diff)).mul hΦq
    have hf_sub := ((xProj (Fin.castLE hkn d)).hasFDerivAt (x := (0, 0))).sub
      ((tProj n).hasFDerivAt (x := (0, 0)) |>.mul hsq_d.hasFDerivAt) |>.sub
      ((τProj d).hasFDerivAt.comp _ hτ_diff.hasFDerivAt)
    have hzero := (hf_sub.congr_of_eventuallyEq hstat_ev.symm).unique (hasFDerivAt_const 0 (0, 0))
    have happ :=
      congrArg (fun T : Spacetime n →L[ℝ] ℝ ↦ T (0, spaceBasis (Fin.castLE hkn b))) hzero
    simp only [sub_apply, add_apply, zero_apply, xProj, tProj, τProj,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      PiLp.proj_apply, spaceBasis_apply, Fin.castLE_inj, zero_mul, smul_apply, smul_eq_mul,
      mul_zero] at happ
    linarith
  have hM_entry : ∀ b c : Fin k,
      spatialHessianMatrix u (0, 0) (Fin.castLE hkn b) (Fin.castLE hkn c) =
        -(if c = b then 1 else 0) := fun b c ↦ by
    have hgrad_ev : (fun q ↦ fderiv ℝ u q (0, spaceBasis (Fin.castLE hkn c))) =ᶠ[𝓝 (0, 0)]
        fun q ↦ -τMap q c :=
      Eventually.mono (hΩ.mem_nhds h0) fun q hq ↦ by
        dsimp only [u]
        have hq' := kParam_fderiv_comp_eq hkn hΩ hτ hPhiΩ hwΩ hΨΩ hstat q hq
        rw [hq']
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', mul_zero, smul_eq_mul,
          sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply,
          spaceBasis_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          zero_add]
        simp [c.2]
    have h1 : HasFDerivAt (fun q ↦ fderiv ℝ u q (0, spaceBasis (Fin.castLE hkn c)))
        ((ContinuousLinearMap.apply ℝ ℝ (0, spaceBasis (Fin.castLE hkn c))).comp
          (fderiv ℝ (fderiv ℝ u) (0, 0))) (0, 0) :=
      (hu2_diff.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have h2 : HasFDerivAt (fun q ↦ -τMap q c) (-(τProj c).comp (fderiv ℝ τMap (0, 0))) (0, 0) :=
      ((τProj c).hasFDerivAt.comp _ hτ_diff.hasFDerivAt).neg
    have heq := (h1.congr_of_eventuallyEq hgrad_ev.symm).unique h2
    have happ := congrArg (fun T : Spacetime n →L[ℝ] ℝ ↦ T (0, spaceBasis (Fin.castLE hkn b))) heq
    rw [spatialHessianMatrix_apply]
    simpa [τProj, hτ_deriv b c] using happ
  have hge : k ≤ spatialHessianRank u (0, 0) := by
    let S : Matrix (Fin k) (Fin k) ℝ :=
      (spatialHessianMatrix u (0, 0)).submatrix (Fin.castLE hkn) (Fin.castLE hkn)
    have hS : S = -(1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext b c; simp only [S, Matrix.submatrix_apply, Matrix.neg_apply, Matrix.one_apply,
        hM_entry b c, eq_comm]
    have hrkS : S.rank = k := by
      rw [hS]
      have hinj : Function.Injective (-(1 : Matrix (Fin k) (Fin k) ℝ)).mulVecLin := fun v w h ↦ by
        simpa using h
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have hleS : S.rank ≤ (spatialHessianMatrix u (0, 0)).rank := by
      rw [← Matrix.eRank_toNat_eq_rank, ← Matrix.eRank_toNat_eq_rank]
      exact ENat.toNat_le_toNat (Matrix.eRank_submatrix_le _ _ _)
        (lt_of_le_of_lt (Matrix.eRank_le_card_height _) (by simp)).ne
    rw [spatialHessianRank_def, ← hrkS]; exact hleS
  have hst_le : spacetimeHessianRank u (0, 0) ≤ k :=
    spacetimeHessianRank_le_k_of_kParam hkn hΩ hτ hPhiΩ hwΩ hΨΩ hstat h0
  have hsp_le : spatialHessianRank u (0, 0) ≤ k :=
    spatialHessianRank_le_k_of_kParam hkn hΩ hτ hPhiΩ hwΩ hΨΩ hstat h0
  have hle_both : k ≤ spacetimeHessianRank u (0, 0) :=
    hge.trans (spatialHessianRank_le_spacetimeHessianRank u (0, 0))
  exact ⟨Ω, u, hΩ, h0, hu2, hsol, le_antisymm hsp_le hge, le_antisymm hst_le hle_both⟩

private lemma spatialHessianRank_eq_n_of_nParam {n : ℕ} {Φ : ℝ → ℝ} {Ψ : SpaceCoord n → ℝ}
    {τMap : Spacetime n → SpaceCoord n} {Ω : Set (Spacetime n)} {p₀ : Spacetime n}
    (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ContDiffAt ℝ 2 Φ (∑ b : Fin n, (τMap p₀ b) ^ 2))
    (hΦ_all : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (∑ b : Fin n, (τMap p b) ^ 2))
    (hΨ : ContDiffAt ℝ 2 Ψ (τMap p₀)) (hΨ_all : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hu2 : ContDiffOn ℝ 2 (fun q ↦ nParamFormula Φ Ψ q (τMap q)) Ω)
    (hstat : ∀ p ∈ Ω, ∀ a : Fin n, nParamStationaryEq Φ Ψ p (τMap p) a = 0) (hp₀ : p₀ ∈ Ω) :
    spatialHessianRank (fun q ↦ nParamFormula Φ Ψ q (τMap q)) p₀ = n := by
  let u := fun q ↦ nParamFormula Φ Ψ q (τMap q)
  let τ₀ := τMap p₀
  let g₁ : SpaceCoord n → SpaceCoord n := fun τ ↦
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a ↦ 2 * τ a * deriv Φ (∑ b : Fin n, (τ b) ^ 2))
  let g₂ : SpaceCoord n → SpaceCoord n := fun τ ↦
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a ↦ TauCeti.coordinateDeriv [a] Ψ τ)
  obtain ⟨UΦ, hUΦ_open, hUΦ_mem, hΦ_on⟩ := contDiffAt_open_nbhd hΦ
  obtain ⟨VΨ, hVΨ_open, hVΨ_mem, hΨ_on⟩ := contDiffAt_open_nbhd hΨ
  have hg₁_diff : DifferentiableAt ℝ g₁ τ₀ := by
    have hdΦ : DifferentiableAt ℝ (deriv Φ) (∑ b : Fin n, (τ₀ b) ^ 2) :=
      ((hΦ_on.deriv_of_isOpen hUΦ_open (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (hUΦ_open.mem_nhds hUΦ_mem)
    have hsqd : DifferentiableAt ℝ (fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2) τ₀ :=
      DifferentiableAt.fun_sum fun b _ ↦ ((τProj b).differentiableAt (x := τ₀)).fun_pow 2
    have hcomp0 : DifferentiableAt ℝ
        ((deriv Φ) ∘ fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2) τ₀ := hdΦ.comp τ₀ hsqd
    have hcomp : DifferentiableAt ℝ (fun τ : SpaceCoord n ↦ deriv Φ (∑ b : Fin n, (τ b) ^ 2)) τ₀ :=
      hcomp0
    refine ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).differentiableAt.comp τ₀
      (differentiableAt_pi.mpr fun a ↦
        ((differentiableAt_const 2).fun_mul (τProj a).differentiableAt).fun_mul hcomp)
  have hg₂_diff : DifferentiableAt ℝ g₂ τ₀ :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).differentiableAt.comp τ₀
      (differentiableAt_pi.mpr fun a ↦ ((contDiffOn_coordinateDeriv_of_isOpen hVΨ_open hΨ_on
        a).differentiableOn one_ne_zero).differentiableAt (hVΨ_open.mem_nhds hVΨ_mem))
  have hτ_diff : DifferentiableAt ℝ τMap p₀ :=
    (hτ.contDiffAt (hΩ.mem_nhds hp₀)).differentiableAt one_ne_zero
  let L : SpaceCoord n →L[ℝ] SpaceCoord n := -(p₀.1 • fderiv ℝ g₁ τ₀ + fderiv ℝ g₂ τ₀)
  have hstat_eq : (fun q : Spacetime n ↦ q.2 - q.1 • g₁ (τMap q) - g₂ (τMap q)) =ᶠ[𝓝 p₀] 0 :=
    Eventually.mono (hΩ.mem_nhds hp₀) fun q hq ↦ by
      ext a; simp only [Pi.zero_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        eucSymm_apply, g₁, g₂]
      simpa [nParamStationaryEq_apply] using hstat q hq a
  have hfd_stat : HasFDerivAt (fun q : Spacetime n ↦ q.2 - q.1 • g₁ (τMap q) - g₂ (τMap q))
      ((ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n)) -
        ((ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n)).smulRight (g₁ τ₀) +
          p₀.1 • ((fderiv ℝ g₁ τ₀).comp (fderiv ℝ τMap p₀))) -
        (fderiv ℝ g₂ τ₀).comp (fderiv ℝ τMap p₀)) p₀ :=
    (((ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n)).hasFDerivAt.sub
      ((ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n)).hasFDerivAt.smul
        (hg₁_diff.hasFDerivAt.comp p₀ hτ_diff.hasFDerivAt))).sub
      (hg₂_diff.hasFDerivAt.comp p₀ hτ_diff.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; abel)
  have hfd_zero := (hfd_stat.congr_of_eventuallyEq hstat_eq.symm).unique (hasFDerivAt_const _ _)
  have hL_basis : ∀ a : Fin n, L (-(fderiv ℝ τMap p₀ (0, spaceBasis a))) = spaceBasis a :=
    fun a ↦ by
      have h0 := congrArg (fun T : Spacetime n →L[ℝ] SpaceCoord n ↦ T (0, spaceBasis a)) hfd_zero
      simp only [sub_apply, add_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', zero_smul, smul_apply,
        ContinuousLinearMap.comp_apply, zero_add, zero_apply] at h0
      rw [sub_sub] at h0; simpa [L, map_neg] using (eq_of_sub_eq_zero h0).symm
  have hu_f : DifferentiableAt ℝ (fderiv ℝ u) p₀ :=
    ((hu2.fderiv_of_isOpen hΩ (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hΩ.mem_nhds hp₀)
  have hgrad_ev : ∀ a : Fin n,
      (fun q ↦ fderiv ℝ u q (0, spaceBasis a)) =ᶠ[𝓝 p₀] (fun q ↦ -τMap q a) := fun a ↦
    Eventually.mono (hΩ.mem_nhds hp₀) fun q hq ↦ by
      dsimp only
      rw [← spaceDeriv_eq_fderiv ((hu2.differentiableOn (by norm_num)).differentiableAt
        (hΩ.mem_nhds hq)) a]
      exact spaceDeriv_nParam_eq hΩ hτ hΦ_all hΨ_all hstat q hq a
  have hM_entry : ∀ a b : Fin n,
      spatialHessianMatrix u p₀ b a = -(fderiv ℝ τMap p₀ (0, spaceBasis b) a) := fun a b ↦ by
    have h1 : HasFDerivAt (fun q ↦ fderiv ℝ u q (0, spaceBasis a))
        ((ContinuousLinearMap.apply ℝ ℝ (0, spaceBasis a)).comp (fderiv ℝ (fderiv ℝ u) p₀)) p₀ :=
      (hu_f.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have h2 : HasFDerivAt (fun q ↦ -τMap q a) (-(τProj a).comp (fderiv ℝ τMap p₀)) p₀ :=
      ((τProj a).hasFDerivAt.comp p₀ hτ_diff.hasFDerivAt).neg
    have heq := (h1.congr_of_eventuallyEq (hgrad_ev a).symm).unique h2
    rw [spatialHessianMatrix_apply]
    simpa [τProj] using congrArg (fun T : Spacetime n →L[ℝ] ℝ ↦ T (0, spaceBasis b)) heq
  have hinjT : Function.Injective (spatialHessianMatrix u p₀)ᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]; refine eq_bot_iff.mpr fun v hv ↦ ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hv_sum : ∑ b : Fin n, v b • (-(fderiv ℝ τMap p₀ (0, spaceBasis b))) = 0 := by
      ext a; have hva := congrFun hv a
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, hM_entry, Pi.zero_apply] at hva
      simpa [mul_comm] using hva
    have hvL := congrArg L hv_sum
    rw [map_sum, map_zero] at hvL; simp_rw [map_smul, hL_basis] at hvL
    ext b; simpa [spaceBasis_apply] using congrArg (fun w : SpaceCoord n ↦ w b) hvL
  rw [spatialHessianRank_def, ← Matrix.rank_transpose, Matrix.rank,
    LinearMap.finrank_range_of_inj hinjT, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- **Local IFT existence and full Hessian rank for the `n`-parameter general solution.** -/
theorem exists_isModifiedEikonalSolOn_nParam_of_nondegenerate {n : ℕ} {F Φ : ℝ → ℝ}
    {Ψ : SpaceCoord n → ℝ} {p₀ : Spacetime n} {τ₀ : SpaceCoord n}
    (hstat₀ : ∀ a : Fin n, nParamStationaryEq Φ Ψ p₀ τ₀ a = 0)
    (hΦ : ContDiffAt ℝ 2 Φ (∑ b : Fin n, (τ₀ b) ^ 2)) (hΨ : ContDiffAt ℝ 2 Ψ τ₀)
    (hF : ∀ᶠ s in 𝓝 (∑ b : Fin n, (τ₀ b) ^ 2), F (Φ s) = s)
    (hi : (fderiv ℝ (fun τ ↦ nParamStationaryMap Φ Ψ (p₀, τ)) τ₀).IsInvertible) :
    ∃ (Ω : Set (Spacetime n)) (τMap : Spacetime n → SpaceCoord n),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ ContDiffOn ℝ 1 τMap Ω ∧ τMap p₀ = τ₀ ∧
        (∀ p ∈ Ω, ∀ a : Fin n, nParamStationaryEq Φ Ψ p (τMap p) a = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ nParamFormula Φ Ψ p (τMap p)) Ω ∧
        IsModifiedEikonalSolOn F Ω (fun p ↦ nParamFormula Φ Ψ p (τMap p)) ∧
        spatialHessianRank (fun p ↦ nParamFormula Φ Ψ p (τMap p)) p₀ = n ∧
        spacetimeHessianRank (fun p ↦ nParamFormula Φ Ψ p (τMap p)) p₀ = n := by
  let w0 : Fin (n - n) → SpaceCoord n → ℝ := fun _ _ ↦ 0
  have hk_map : (fun τ ↦ kParamStationaryMap (le_refl n) Φ w0 Ψ (p₀, τ)) =
      fun τ ↦ nParamStationaryMap Φ Ψ (p₀, τ) := by ext τ a; simp
  obtain ⟨Ω, τMap, hΩ, hp₀, hτ, hτ₀, hΦ_Ω, hw_Ω, hΨ_Ω, hstat_k, hu2_k, hsol_k⟩ :=
    exists_kParam_ift_aux (le_refl n)
      (fun b ↦ by rw [kParamStationaryEq_self_eq_nParamStationaryEq]; exact hstat₀ b)
      (by simpa [w0] using hΦ) (fun m ↦ Fin.elim0 (Fin.cast (Nat.sub_self n) m)) hΨ
      (by simpa [w0] using hF) (by rw [hk_map]; exact hi)
  have hstat_n : ∀ p ∈ Ω, ∀ a : Fin n, nParamStationaryEq Φ Ψ p (τMap p) a = 0 :=
    fun p hp a ↦ by rw [← kParamStationaryEq_self_eq_nParamStationaryEq Φ w0]; exact hstat_k p hp a
  have huf : (fun p ↦ kParamFormula (le_refl n) Φ w0 Ψ p (τMap p)) =
      fun p ↦ nParamFormula Φ Ψ p (τMap p) :=
    funext fun p ↦ kParamFormula_self_eq_nParamFormula Φ w0 Ψ p (τMap p)
  rw [huf] at hu2_k hsol_k
  have hspatial := spatialHessianRank_eq_n_of_nParam hΩ hτ (by simpa [hτ₀] using hΦ)
    (fun p hp ↦ by simpa [w0] using hΦ_Ω p hp) (by simpa [hτ₀] using hΨ) hΨ_Ω hu2_k hstat_n hp₀
  have hle := spacetimeHessianRank_le_k_of_kParam (le_refl n) hΩ hτ hΦ_Ω hw_Ω hΨ_Ω hstat_k hp₀
  rw [huf] at hle
  exact ⟨Ω, τMap, hΩ, hp₀, hτ, hτ₀, hstat_n, hu2_k, hsol_k, hspatial,
    le_antisymm hle (hspatial.symm.trans_le (spatialHessianRank_le_spacetimeHessianRank _ p₀))⟩

end ExistenceAndRank

/-! ### 2. Local completeness / converse for full spatial Hessian rank -/

section Converse

/-- **Local completeness for full-rank modified eikonal solutions.** -/
theorem exists_nParam_representation_of_spatialHessianRank_eq_n {n : ℕ} {F Φ : ℝ → ℝ}
    {Ω : Set (Spacetime n)} {u : Spacetime n → ℝ} {p₀ : Spacetime n} (hΩ : IsOpen Ω)
    (hu2 : ContDiffOn ℝ 2 u Ω) (hsol : IsModifiedEikonalSolOn F Ω u) (hp₀ : p₀ ∈ Ω)
    (hrank : spatialHessianRank u p₀ = n) (hΦ_c1 : ContDiffAt ℝ 1 Φ (spaceGradNormSq u p₀))
    (hΦ_inv : ∀ᶠ q in 𝓝 (timeDeriv u p₀), Φ (F q) = q) :
    ∃ (U : Set (Spacetime n)) (V : Set (SpaceCoord n)) (Ψ : SpaceCoord n → ℝ),
      IsOpen U ∧ p₀ ∈ U ∧ U ⊆ Ω ∧ IsOpen V ∧ MapsTo (fun p ↦ -spaceGradVec u p) U V ∧
        ContDiffOn ℝ 1 Ψ V ∧ (∀ p ∈ U, u p = nParamFormula Φ Ψ p (-spaceGradVec u p)) ∧
        (∀ p ∈ U, ∀ a : Fin n, nParamStationaryEq Φ Ψ p (-spaceGradVec u p) a = 0) := by
  let L : Spacetime n → Spacetime n := fun p ↦ (p.1, -spaceGradVec u p)
  have hu_f : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu2.fderiv_of_isOpen hΩ (by norm_num)
  have hL_ev : ∀ p ∈ Ω, L p = (p.1, -((EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun a ↦ fderiv ℝ u p (0, spaceBasis a)))) := fun p hp ↦ by
    ext
    · rfl
    · simp [L, spaceDeriv_eq_fderiv
        ((hu2.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hp))]
  have hL_c1 : ContDiffOn ℝ 1 L Ω := (ContDiffOn.prodMk contDiffOn_fst
    (((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun a ↦ hu_f.clm_apply
        (contDiffOn_const (c := ((0 : ℝ), spaceBasis a))))).neg).congr hL_ev
  have hL_inj : Function.Injective (fderiv ℝ L p₀) := by
    have hL_nhds : L =ᶠ[𝓝 p₀] fun p ↦ (p.1, -((EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun a ↦ fderiv ℝ u p (0, spaceBasis a)))) := Eventually.mono (hΩ.mem_nhds hp₀) hL_ev
    have hu_fd : DifferentiableAt ℝ (fderiv ℝ u) p₀ :=
      (hu_f.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hp₀)
    have hDf : fderiv ℝ L p₀ = (tProj n).prod
        (-(((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.pi fun a : Fin n ↦ (ContinuousLinearMap.apply ℝ ℝ
            (0, spaceBasis a)).comp (fderiv ℝ (fderiv ℝ u) p₀)))) := by
      rw [hL_nhds.fderiv_eq]; refine ((tProj n).hasFDerivAt.prodMk ?_).fderiv
      refine (((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp p₀
        (hasFDerivAt_pi.mpr fun a ↦ (hu_fd.hasFDerivAt.clm_apply
          (hasFDerivAt_const _ _)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp))).neg
    have hinjM : Function.Injective (spatialHessianMatrix u p₀).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      have hrk := (spatialHessianMatrix u p₀).mulVecLin.finrank_range_add_finrank_ker
      change (spatialHessianMatrix u p₀).rank + _ = _ at hrk
      rw [← spatialHessianRank_def, hrank, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at hrk; omega
    intro v₁ v₂ hv12; rw [← sub_eq_zero]; set v := v₁ - v₂
    have hv : fderiv ℝ L p₀ v = 0 := by rw [map_sub, hv12, sub_self]
    have hv1 : v.1 = 0 := by simpa [hDf, tProj] using congrArg Prod.fst hv
    have hv2 : (spatialHessianMatrix u p₀).mulVecLin v.2 = 0 := by
      ext b
      have hvb : fderiv ℝ (fderiv ℝ u) p₀ (0, v.2) (0, spaceBasis b) = 0 := by
        have h' := congrArg (fun q : Spacetime n ↦ q.2 b) hv
        rw [hDf, show v = (0, v.2) from Prod.ext hv1 rfl] at h'; simpa using h'
      have hexp : (0, v.2) = ∑ a : Fin n, v.2 a • ((0 : ℝ), spaceBasis a) := by
        ext
        · simp [Prod.fst_sum]
        · conv_lhs => rw [show v.2 = ∑ a : Fin n, v.2 a • spaceBasis a from by
            ext c; simp [spaceBasis_apply]]
          simp [Prod.snd_sum]
      have hsymm : ∀ a, spatialHessianMatrix u p₀ b a = spatialHessianMatrix u p₀ a b := fun a ↦ by
        simpa [Matrix.IsSymm, Matrix.transpose_apply] using
          congr_fun (congr_fun (isSymm_spatialHessianMatrix (hu2.contDiffAt (hΩ.mem_nhds hp₀))) a) b
      rw [hexp, map_sum, sum_apply] at hvb; simp_rw [map_smul, smul_apply, smul_eq_mul] at hvb
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      conv_lhs => arg 2; ext a; rw [hsymm a, spatialHessianMatrix_apply, mul_comm]
      exact hvb
    exact Prod.ext hv1
      (by have := hinjM (hv2.trans (map_zero _).symm); ext a; exact congrFun this a)
  let e : Spacetime n ≃L[ℝ] Spacetime n := ContinuousLinearEquiv.ofBijective (fderiv ℝ L p₀)
    (LinearMap.ker_eq_bot.mpr hL_inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hL_inj))
  obtain ⟨Θ, hΘ_eq, hp₀_src, hΘ_sub, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hL_c1 hΩ hp₀ (le_refl 1) (e := e) rfl
  let τ₀ : SpaceCoord n := -spaceGradVec u p₀
  have hΘp₀ : Θ p₀ = (p₀.1, τ₀) := by rw [hΘ_eq]
  have htgt : (p₀.1, τ₀) ∈ Θ.target := hΘp₀ ▸ Θ.map_source hp₀_src
  have hsymm0 : Θ.symm (p₀.1, τ₀) = p₀ := by rw [← hΘp₀, Θ.left_inv hp₀_src]
  obtain ⟨UΦ, hUΦ_open, hUΦ_mem, hΦ_on⟩ := contDiffAt_open_nbhd hΦ_c1
  have hUΦ_mem' : ∑ b : Fin n, (τ₀ b) ^ 2 ∈ UΦ := by simpa [τ₀, spaceGradNormSq_def] using hUΦ_mem
  have ht_cont : ContinuousAt (fun q ↦ timeDeriv u (Θ.symm q)) (p₀.1, τ₀) := by
    have ht_Ω : ContinuousOn (timeDeriv u) Ω :=
      ((hu_f.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : SpaceCoord n))))).continuousOn).congr
        fun p hp ↦ timeDeriv_eq_fderiv ((hu2.differentiableOn (by norm_num)).differentiableAt
          (hΩ.mem_nhds hp))
    exact (ht_Ω.continuousAt (hΩ.mem_nhds hp₀)).comp_of_eq (Θ.continuousAt_symm htgt) hsymm0
  have hsq_c : ContinuousAt (fun q : Spacetime n ↦ ∑ b : Fin n, (q.2 b) ^ 2) (p₀.1, τ₀) :=
    (ContDiff.sum fun b _ ↦ (xProj b).contDiff.pow 2 :
      ContDiff ℝ 1 (fun q : Spacetime n ↦ ∑ b : Fin n, (q.2 b) ^ 2)).continuous.continuousAt
  have hnhds1 : ∀ᶠ q : Spacetime n in 𝓝 (p₀.1, τ₀), q ∈ Θ.target := Θ.open_target.mem_nhds htgt
  have hnhds2 : ∀ᶠ q : Spacetime n in 𝓝 (p₀.1, τ₀), (∑ b : Fin n, (q.2 b) ^ 2) ∈ UΦ :=
    hsq_c.tendsto (hUΦ_open.mem_nhds hUΦ_mem')
  have hnhds3 : ∀ᶠ q : Spacetime n in 𝓝 (p₀.1, τ₀),
      Φ (F (timeDeriv u (Θ.symm q))) = timeDeriv u (Θ.symm q) :=
    ht_cont.tendsto (by rw [hsymm0]; exact hΦ_inv)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hnhds1.and (hnhds2.and hnhds3))
  let I : Set ℝ := Metric.ball p₀.1 r
  let V : Set (SpaceCoord n) := Metric.ball τ₀ r
  have hIV : ∀ t ∈ I, ∀ τ ∈ V, (t, τ) ∈ Θ.target ∧ (∑ b : Fin n, (τ b) ^ 2) ∈ UΦ ∧
      Φ (F (timeDeriv u (Θ.symm (t, τ)))) = timeDeriv u (Θ.symm (t, τ)) := fun t ht τ hτ ↦
    hr_sub (by simpa [Metric.mem_ball, Prod.dist_eq] using max_lt ht hτ)
  let U : Set (Spacetime n) := Θ.source ∩ (Θ ⁻¹' (I ×ˢ V))
  have hU_open : IsOpen U := Θ.continuousOn.isOpen_inter_preimage Θ.open_source
    (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hp₀_U : p₀ ∈ U := ⟨hp₀_src, by
    change Θ p₀ ∈ I ×ˢ V; rw [hΘp₀]
    exact ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩⟩
  let G : Spacetime n → ℝ := fun q ↦
    u (Θ.symm q) + (∑ a : Fin n, (Θ.symm q).2 a * q.2 a) - q.1 * Φ (∑ b : Fin n, (q.2 b) ^ 2)
  let Ψ : SpaceCoord n → ℝ := fun τ ↦ G (p₀.1, τ)
  have hG_c1 : ContDiffOn ℝ 1 G (I ×ˢ V) := by
    have hIV_tgt : I ×ˢ V ⊆ Θ.target := fun q hq ↦ (hIV q.1 hq.1 q.2 hq.2).1
    have hsymm_c1 := hΘ_symm.mono hIV_tgt
    have hu_symm := (hu2.of_le (by norm_num)).comp hsymm_c1 fun q hq ↦
      hΘ_sub (Θ.map_target (hIV_tgt hq))
    have hprod_sum := ContDiffOn.sum fun a (_ : a ∈ Finset.univ) ↦
      ((τProj a).contDiff.comp_contDiffOn hsymm_c1.snd).mul (xProj a).contDiff.contDiffOn
    have hΦ_comp := hΦ_on.comp (ContDiffOn.sum fun b (_ : b ∈ Finset.univ) ↦
      (xProj b).contDiff.contDiffOn.pow 2) fun (q : Spacetime n) (hq : q ∈ I ×ˢ V) ↦
        (hIV q.1 hq.1 q.2 hq.2).2.1
    exact (hu_symm.add hprod_sum).sub (contDiffOn_fst.mul hΦ_comp)
  have hG_fderiv : ∀ q ∈ I ×ˢ V, HasFDerivAt G
      (∑ a : Fin n, ((Θ.symm q).2 a - q.1 * (2 * q.2 a * deriv Φ (∑ b : Fin n, (q.2 b) ^ 2))) •
        xProj a) q := by
    intro q hq
    have hgood := hIV q.1 hq.1 q.2 hq.2
    let p := Θ.symm q
    have hp_Ω : p ∈ Ω := hΘ_sub (Θ.map_target hgood.1)
    have hpa : ∀ a : Fin n, spaceDeriv a u p = -q.2 a := fun a ↦ by
      have hLp : L p = q := by simpa [← hΘ_eq] using Θ.right_inv hgood.1
      simpa [L, spaceGradVec_apply] using congrArg (fun v : Spacetime n ↦ -v.2 a) hLp
    have hpt : timeDeriv u p = Φ (∑ b : Fin n, (q.2 b) ^ 2) := by
      have heq := ((isModifiedEikonalSolOn_iff _ _ _).mp hsol).2 p hp_Ω
      have hsq : spaceGradNormSq u p = ∑ b : Fin n, (q.2 b) ^ 2 := by
        simp [spaceGradNormSq_def, hpa]
      rw [← hgood.2.2, ← heq, hsq]
    have hsymm_d : DifferentiableAt ℝ Θ.symm q :=
      (hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hgood.1)).differentiableAt one_ne_zero
    have hf_fst : Prod.fst =ᶠ[𝓝 q] ⇑(tProj n) ∘ Θ.symm :=
      Eventually.mono (Θ.open_target.mem_nhds hgood.1) fun q' hq' ↦ by
        simpa [hΘ_eq, L, tProj] using (congrArg Prod.fst (Θ.right_inv hq')).symm
    have hD_fst : ∀ v : Spacetime n, (fderiv ℝ Θ.symm q v).1 = v.1 := fun v ↦ by
      have h1 := ((tProj n).hasFDerivAt.comp q hsymm_d.hasFDerivAt).congr_of_eventuallyEq hf_fst
      exact congrArg (fun T : Spacetime n →L[ℝ] ℝ ↦ T v) (h1.unique (tProj n).hasFDerivAt)
    have hu_d : DifferentiableAt ℝ u p :=
      (hu2.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hp_Ω)
    have hΦd : DifferentiableAt ℝ Φ (∑ b : Fin n, (q.2 b) ^ 2) :=
      ((hΦ_on.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (hUΦ_open.mem_nhds hgood.2.1)
    have h1 := hu_d.hasFDerivAt.comp q hsymm_d.hasFDerivAt
    have h2 := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
      ((xProj a).hasFDerivAt.comp q hsymm_d.hasFDerivAt).mul ((xProj a).hasFDerivAt (x := q))
    have h3 := (tProj n).hasFDerivAt.mul
      (hΦd.hasDerivAt.comp_hasFDerivAt q (HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦
        HasFDerivAt.pow (xProj b).hasFDerivAt 2))
    refine ((h1.add h2).sub h3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hu_apply : fderiv ℝ u p (fderiv ℝ Θ.symm q v) =
        Φ (∑ b : Fin n, (q.2 b) ^ 2) * v.1 - ∑ a : Fin n, q.2 a * (fderiv ℝ Θ.symm q v).2 a := by
      rw [fderiv_spacetime_apply hu_d, hpt, hD_fst v]
      simp [hpa, Finset.sum_neg_distrib, sub_eq_add_neg]
    simp only [Function.comp_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply, hu_apply,
      sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, show (2 - 1 : ℕ) = 1 by rfl, pow_one,
      nsmul_eq_mul, Nat.cast_ofNat, p, tProj, xProj, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', PiLp.proj_apply]
    rw [Finset.sum_add_distrib,
      show ∀ a s₁ s₂ s₃ : ℝ, a - s₁ + (s₂ + s₁) - (s₃ + a) = s₂ - s₃ from fun _ _ _ _ ↦ by ring,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hG_const_t : ∀ t ∈ I, ∀ τ ∈ V, G (t, τ) = Ψ τ := fun t ht τ hτ ↦ by
    have hder : ∀ s ∈ I, HasFDerivAt (fun s' ↦ G (s', τ)) (0 : ℝ →L[ℝ] ℝ) s := fun s hs ↦ by
      have hline : HasFDerivAt (fun s' : ℝ ↦ (s', τ)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) s :=
        (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) τ s)
      have hzero : (∑ a : Fin n, ((Θ.symm (s, τ)).2 a -
          s * (2 * τ a * deriv Φ (∑ b : Fin n, (τ b) ^ 2))) • xProj a) ∘L
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) = (0 : ℝ →L[ℝ] ℝ) :=
        ContinuousLinearMap.ext fun _ ↦ by simp [xProj]
      exact ((hG_fderiv (s, τ) ⟨hs, hτ⟩).comp s hline).congr_fderiv hzero
    exact (convex_ball p₀.1 r).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hder s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hder s hs).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hs)])
      ht (Metric.mem_ball_self hr_pos)
  refine ⟨U, V, Ψ, hU_open, hp₀_U, fun _ hp ↦ hΘ_sub hp.1, Metric.isOpen_ball,
    fun _ hp ↦ (hΘ_eq ▸ hp.2).2, hG_c1.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun τ hτ ↦ ⟨Metric.mem_ball_self hr_pos, hτ⟩), ?_, ?_⟩
  · intro p hp
    have hΘp : Θ p = (p.1, -spaceGradVec u p) := by rw [hΘ_eq]
    have hp' : (p.1, -spaceGradVec u p) ∈ I ×ˢ V := by rw [← hΘp]; exact hp.2
    have hG_eval : G (Θ p) = Ψ (-spaceGradVec u p) := by
      have h := hG_const_t p.1 hp'.1 (-spaceGradVec u p) hp'.2; rwa [← hΘp] at h
    simp only [G, Θ.left_inv hp.1] at hG_eval
    simp only [hΘp] at hG_eval; simp only [nParamFormula_apply]; linarith
  · intro p hp a
    let τp := -spaceGradVec u p
    have hp' : (p.1, τp) ∈ I ×ˢ V := by
      have hΘp : Θ p = (p.1, τp) := by rw [hΘ_eq]
      rw [← hΘp]; exact hp.2
    have hΨ_ev : Ψ =ᶠ[𝓝 τp] fun τ ↦ G (p.1, τ) :=
      Eventually.mono (Metric.isOpen_ball.mem_nhds hp'.2) fun τ hτ ↦
        (hG_const_t p.1 hp'.1 τ hτ).symm
    have hfd := (hG_fderiv (p.1, τp) hp').comp τp
      ((hasFDerivAt_const p.1 τp).prodMk (hasFDerivAt_id τp))
    have hsymm_p : Θ.symm (p.1, τp) = p := by
      rw [show (p.1, τp) = Θ p by simp [hΘ_eq, L, τp]]; exact Θ.left_inv hp.1
    rw [nParamStationaryEq_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      hΨ_ev.fderiv_eq, show (fun τ ↦ G (p.1, τ)) = G ∘ Prod.mk p.1 from rfl, hfd.fderiv]
    simp [τp, xProj, hsymm_p]

end Converse

end Papers.arxiv_2412_09636
