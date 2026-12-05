module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.TopSpacesInvariance
public import Papers.arxiv_2407_08435.BargmannIsometry
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.Bornological

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Distribution.ComplexPairing

/-!
# Distributional Extensions and the $\mathscr{D}'(\mathbf{R}^d)$ Branch (`arXiv:2407.08435`)

Formalization of `[ToGuMaRa, Proposition 1.5]` (`main.tex:315–327, 1680–1689`) and the
$\mathscr{D}'(\mathbf{R}^d)$ branch of **Theorem 3.1** (`\label{Thm:InvHilbertSpaces3}`,
`main.tex:1410–1420, 1680–1689`) from P. K. Ratnakumar, J. Toft, and J. Vindas,
*Non-isometric translation and modulation invariant Hilbert spaces* (`arXiv:2407.08435v1`),
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `completeSpace_contDiffMapSupportedIn`, `isFrechetSpace_contDiffMapSupportedIn`,
  `barrelledSpace_contDiffMapSupportedIn`: completeness, Fréchet structure, and barrelledness of
  the test function spaces `𝓓_{K}(E, F)`.
* `distrib_eval_supportedIn_bound`: uniform finite-order seminorm bound on unit balls via the
  Banach–Steinhaus theorem on `𝓓_{K}(E, ℝ)`.
* `toDistributionLM_tfShiftTempered`: compatibility of time-frequency shifts with the canonical
  embedding `TemperedDistribution.toDistributionLM : 𝓢'(ℝᵈ, ℂ) →ₗ[ℂ] 𝓓'(⊤, ℂ)`.
* `continuous_tempered_of_translationInvariant_distribution`: `[ToGuMaRa, Proposition 1.5]`,
  extending any translation-invariant continuous `ℂ`-linear embedding `H →L[ℂ] 𝓓'(⊤, ℂ)` with
  uniformly bounded translations to a continuous `ℂ`-linear embedding `H →L[ℂ] 𝓢'(ℝᵈ, ℂ)`.
* `nonIsometric_tfShift_hilbert_iso_lpTwo_of_distribution`: the $\mathscr{D}'(\mathbf{R}^d)$
  branch of **Theorem 3.1**.

## Source correspondence

* Section 0 and Proof of Theorem 3.1 (`[ToGuMaRa, Proposition 1.5]`):
  `continuous_tempered_of_translationInvariant_distribution`.
* Theorem 3.1 (`\label{Thm:InvHilbertSpaces3}`, $\mathscr{D}'(\mathbf{R}^d)$ branch):
  `nonIsometric_tfShift_hilbert_iso_lpTwo_of_distribution`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2407_08435

open Complex Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ContDiff Distributions ENNReal InnerProductSpace NNReal Real
open scoped RealInnerProductSpace SchwartzMap

section FrechetAndBarrelled

/-- Completeness of `𝓓_{K}(E, F)` when `F` is a complete normed space. -/
theorem completeSpace_contDiffMapSupportedIn (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : Compacts E) : CompleteSpace 𝓓_{K}(E, F) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM
    (𝕜 := ℝ) (E := E) (F := F) (n := ⊤) (K := K)
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (i : ℕ) : TendstoUniformly
      (fun f : 𝓓_{K}(E, F) ↦
        ⇑(ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) i f))
      (g i) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg i)
  have hderiv (i : ℕ) :
      TendstoUniformly (fun f : 𝓓_{K}(E, F) ↦ iteratedFDeriv ℝ i (f : E → F)) (g i) l :=
    (tendstoUniformly_congr (Eventually.of_forall fun f ↦ funext fun x ↦ by simp)).1 (hunif i)
  let h : E → F := fun x ↦ (g 0 x).curry0
  have hlim (x : E) : Tendsto (fun f : 𝓓_{K}(E, F) ↦ f x) l (𝓝 (h x)) := by
    simpa [Function.comp_def, h] using
      ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp
        ((hderiv 0).tendsto_at x)
  have hp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) h fun x i ↦ g i x :=
    .of_tendstoLocallyUniformly (fun f ↦ f.contDiff.ftaylorSeries)
      (fun m _ ↦ (hderiv m).tendstoLocallyUniformly) hlim
  have hzero : EqOn h 0 (K : Set E)ᶜ := fun x hx ↦ by
    have hconst : Tendsto (fun f : 𝓓_{K}(E, F) ↦ f x) l (𝓝 (0 : F)) :=
      tendsto_const_nhds.congr fun f ↦ (f.zero_on_compl hx).symm
    exact tendsto_nhds_unique (hlim x) hconst
  let f₀ : 𝓓_{K}(E, F) := ⟨h, hp.contDiff, hzero⟩
  have hf₀ :
      ContinuousLinearMap.pi
        (ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) (E := E) (F := F) (K := K))
        f₀ = g := by
    ext i x v
    change iteratedFDeriv ℝ i (f₀ : E → F) x v = g i x v
    rw [show (f₀ : E → F) = h from rfl, hp.eq_iteratedFDeriv (mod_cast le_top) x]
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 (hf₀ ▸ hg)⟩

/-- `𝓓_{K}(E, F)` is a real Fréchet space when `F` is complete. -/
theorem isFrechetSpace_contDiffMapSupportedIn (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : Compacts E) : IsFrechetSpace ℝ 𝓓_{K}(E, F) := by
  have : CompleteSpace 𝓓_{K}(E, F) := completeSpace_contDiffMapSupportedIn E F K
  exact IsFrechetSpace.of_withSeminorms (ContDiffMapSupportedIn.withSeminorms ℝ E F ⊤ K)

/-- `𝓓_{K}(E, F)` is a real barrelled space when `F` is complete. -/
theorem barrelledSpace_contDiffMapSupportedIn (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : Compacts E) : BarrelledSpace ℝ 𝓓_{K}(E, F) := by
  have : IsFrechetSpace ℝ 𝓓_{K}(E, F) := isFrechetSpace_contDiffMapSupportedIn E F K
  exact IsFrechetSpace.barrelledSpace

/-- Uniform finite-order seminorm bound on unit balls of `H` for `ι : H →L[ℂ] 𝓓'(⊤, ℂ)`
restricted to `𝓓_{K}(E, ℝ)` via the Banach–Steinhaus theorem. -/
theorem distrib_eval_supportedIn_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ι : H →L[ℂ] 𝓓'((⊤ : Opens E), ℂ)) (K : Compacts E) :
    ∃ (m : ℕ) (C₁ : ℝ), 0 ≤ C₁ ∧ ∀ (f : H) (ψ : 𝓓_{K}(E, ℝ)),
      ‖ι f (TestFunction.ofSupportedInCLM ℝ (Set.subset_univ (K : Set E)) ψ)‖ ≤
        C₁ * ((Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) ψ * ‖f‖ := by
  have : BarrelledSpace ℝ 𝓓_{K}(E, ℝ) := barrelledSpace_contDiffMapSupportedIn E ℝ K
  let hK : (K : Set E) ⊆ (⊤ : Opens E) := Set.subset_univ _
  let ιK : {f : H // ‖f‖ ≤ 1} → 𝓓_{K}(E, ℝ) →L[ℝ] ℂ := fun f ↦
    { toLinearMap := (ι f.1).toLinearMap.comp (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
      cont := (ι f.1).continuous.comp (TestFunction.ofSupportedInCLM ℝ hK).continuous }
  have hpt : ∀ (k : Unit) (ψ : 𝓓_{K}(E, ℝ)),
      BddAbove (Set.range fun f : {f : H // ‖f‖ ≤ 1} ↦ normSeminorm ℝ ℂ (ιK f ψ)) := by
    intro _ ψ
    let φ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.ofSupportedInCLM ℝ hK ψ
    let ev : H →L[ℂ] ℂ :=
      { toFun := fun f ↦ ι f φ
        map_add' := fun f g ↦ by simp
        map_smul' := fun c f ↦ by simp
        cont := (continuous_eval_const φ).comp ι.continuous }
    refine ⟨‖ev‖, ?_⟩
    rintro _ ⟨f, rfl⟩
    change ‖ι f.1 φ‖ ≤ ‖ev‖
    calc ‖ev f.1‖ ≤ ‖ev‖ * ‖f.1‖ := ev.le_opNorm f.1
      _ ≤ ‖ev‖ * 1 := mul_le_mul_of_nonneg_left f.2 (norm_nonneg ev)
      _ = ‖ev‖ := mul_one _
  have hequi : UniformEquicontinuous ((↑) ∘ ιK) :=
    WithSeminorms.banach_steinhaus (norm_withSeminorms ℝ ℂ) hpt
  obtain ⟨p, hp, hple⟩ :=
    ((norm_withSeminorms ℝ ℂ).uniformEquicontinuous_iff_exists_continuous_seminorm
      (fun f ↦ (ιK f).toLinearMap)).1 hequi ()
  obtain ⟨s, C, _, hC⟩ :=
    Seminorm.bound_of_continuous (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K) p hp
  let m : ℕ := s.sup id
  refine ⟨m, (C : ℝ), C.coe_nonneg, fun f ψ ↦ ?_⟩
  have hsup : s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) ≤
      (Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) :=
    Finset.sup_le fun j hj ↦
      Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)
        (Finset.mem_Iic.2 (Finset.le_sup (f := id) hj))
  by_cases hf : f = 0
  · subst hf
    simp only [map_zero, zero_apply, norm_zero, mul_zero, le_refl]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let u : {g : H // ‖g‖ ≤ 1} :=
      ⟨(‖f‖⁻¹ : ℂ) • f, by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f),
          inv_mul_cancel₀ hfn.ne']⟩
    have hf_eq : f = (‖f‖ : ℂ) • u.1 := by
      dsimp only [u]
      rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hfn.ne', Complex.ofReal_one, one_smul]
    have hu : ‖ι u.1 (TestFunction.ofSupportedInCLM ℝ hK ψ)‖ ≤
        (C : ℝ) * ((Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) ψ := by
      have h1 : normSeminorm ℝ ℂ ((ιK u).toLinearMap ψ) ≤ p ψ := hple u ψ
      have h2 : p ψ ≤ ((C • s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) ψ) := hC ψ
      have h3 : (C : ℝ) * s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) ψ ≤
          (C : ℝ) * (Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) ψ :=
        mul_le_mul_of_nonneg_left (hsup ψ) C.coe_nonneg
      exact (h1.trans h2).trans h3
    calc ‖ι f (TestFunction.ofSupportedInCLM ℝ hK ψ)‖
        = ‖(‖f‖ : ℂ) • ι u.1 (TestFunction.ofSupportedInCLM ℝ hK ψ)‖ := by
            conv_lhs => rw [hf_eq, map_smul]
            rfl
      _ = ‖f‖ * ‖ι u.1 (TestFunction.ofSupportedInCLM ℝ hK ψ)‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]
      _ ≤ ‖f‖ * ((C : ℝ) *
            ((Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) ψ) :=
            mul_le_mul_of_nonneg_left hu (norm_nonneg f)
      _ = (C : ℝ) * ((Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) ψ * ‖f‖ := by
            ring

end FrechetAndBarrelled

section PeriodicPartitionOfUnity

private def unitBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def sumBump1D (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (⌊t⌋ - 2) (⌈t⌉ + 2), (unitBump1D : ℝ → ℝ) (t - (m : ℝ))

private lemma unitBump1D_sub_eq_zero {t : ℝ} {m : ℤ}
    (hm : m ∉ Finset.Icc (⌊t⌋ - 2) (⌈t⌉ + 2)) :
    (unitBump1D : ℝ → ℝ) (t - (m : ℝ)) = 0 := by
  refine unitBump1D.zero_of_le_dist ?_
  rw [dist_zero_right, Real.norm_eq_abs]
  simp only [Finset.mem_Icc, not_and, not_le] at hm
  by_cases h1 : ⌊t⌋ - 2 ≤ m
  · have hlt : ⌈t⌉ + 2 < m := hm h1
    have hle : (⌈t⌉ + 3 : ℤ) ≤ m := by omega
    have hceil : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
    have hmr : (⌈t⌉ : ℝ) + 3 ≤ (m : ℝ) := by exact_mod_cast hle
    have hneg : t - (m : ℝ) ≤ -3 := by linarith
    calc (unitBump1D.rOut : ℝ) = 1 := rfl
      _ ≤ -(t - (m : ℝ)) := by linarith
      _ ≤ |t - (m : ℝ)| := neg_le_abs _
  · have hlt : m < ⌊t⌋ - 2 := not_le.mp h1
    have hle : m ≤ ⌊t⌋ - 3 := by omega
    have hfloor : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hmr : (m : ℝ) ≤ (⌊t⌋ : ℝ) - 3 := by exact_mod_cast hle
    have hpos : 3 ≤ t - (m : ℝ) := by linarith
    calc (unitBump1D.rOut : ℝ) = 1 := rfl
      _ ≤ t - (m : ℝ) := by linarith
      _ ≤ |t - (m : ℝ)| := le_abs_self _

private lemma sumBump1D_eq_sum_of_subset {t : ℝ} {M N : ℤ}
    (hM : M ≤ ⌊t⌋ - 2) (hN : ⌈t⌉ + 2 ≤ N) :
    sumBump1D t = ∑ m ∈ Finset.Icc M N, (unitBump1D : ℝ → ℝ) (t - (m : ℝ)) := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc hM hN) ?_
  intro m _ hm
  exact unitBump1D_sub_eq_zero hm

private lemma sumBump1D_contDiff : ContDiff ℝ ∞ sumBump1D := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  let M : ℤ := ⌊t₀ - 1⌋ - 2
  let N : ℤ := ⌈t₀ + 1⌉ + 2
  let g : ℝ → ℝ := fun t ↦ ∑ m ∈ Finset.Icc M N, (unitBump1D : ℝ → ℝ) (t - (m : ℝ))
  have hg : ContDiffAt ℝ ∞ g t₀ := by
    refine ContDiff.contDiffAt ?_
    refine ContDiff.sum fun m _ ↦ ?_
    exact unitBump1D.contDiff.comp (contDiff_id.sub contDiff_const)
  have hev : sumBump1D =ᶠ[𝓝 t₀] g := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    refine sumBump1D_eq_sum_of_subset ?_ ?_
    · have := Int.floor_mono ht.1.le; omega
    · have := Int.ceil_mono ht.2.le; omega
  exact hg.congr_of_eventuallyEq hev

private lemma one_le_sumBump1D (t : ℝ) : 1 ≤ sumBump1D t := by
  have hfloor : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hceil_lt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  have hfc : ⌊t⌋ ≤ ⌈t⌉ := Int.floor_le_ceil t
  by_cases hhalf : t - (⌊t⌋ : ℝ) ≤ 1 / 2
  · have hmem : ⌊t⌋ ∈ Finset.Icc (⌊t⌋ - 2) (⌈t⌉ + 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have h1 : (unitBump1D : ℝ → ℝ) (t - (⌊t⌋ : ℝ)) = 1 := by
      refine unitBump1D.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hfloor)]
      exact hhalf
    rw [← h1]
    exact Finset.single_le_sum (f := fun m : ℤ ↦ (unitBump1D : ℝ → ℝ) (t - (m : ℝ)))
      (fun _ _ ↦ unitBump1D.nonneg) hmem
  · have hmem : ⌊t⌋ + 1 ∈ Finset.Icc (⌊t⌋ - 2) (⌈t⌉ + 2) :=
      Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have h1 : (unitBump1D : ℝ → ℝ) (t - ((⌊t⌋ + 1 : ℤ) : ℝ)) = 1 := by
      refine unitBump1D.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      push_cast
      have hgt : 1 / 2 < t - (⌊t⌋ : ℝ) := not_le.1 hhalf
      rw [abs_of_nonpos (by linarith)]
      change -(t - ((⌊t⌋ : ℝ) + 1)) ≤ 1 / 2
      linarith
    rw [← h1]
    exact Finset.single_le_sum (f := fun m : ℤ ↦ (unitBump1D : ℝ → ℝ) (t - (m : ℝ)))
      (fun _ _ ↦ unitBump1D.nonneg) hmem

private lemma sumBump1D_sub_int (t : ℝ) (k : ℤ) : sumBump1D (t - (k : ℝ)) = sumBump1D t := by
  unfold sumBump1D
  rw [Int.floor_sub_intCast, Int.ceil_sub_intCast]
  have hmap : Finset.Icc (⌊t⌋ - k - 2) (⌈t⌉ - k + 2) =
      (Finset.Icc (⌊t⌋ - 2) (⌈t⌉ + 2)).map ⟨fun m : ℤ ↦ m - k, sub_left_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨m + k, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Int.cast_sub]
  ring_nf

private def bumpPartition1D (t : ℝ) : ℝ :=
  (unitBump1D : ℝ → ℝ) t / sumBump1D t

private lemma bumpPartition1D_contDiff : ContDiff ℝ ∞ bumpPartition1D :=
  unitBump1D.contDiff.div sumBump1D_contDiff fun t ↦
    (zero_lt_one.trans_le (one_le_sumBump1D t)).ne'

private lemma bumpPartition1D_nonneg (t : ℝ) : 0 ≤ bumpPartition1D t :=
  div_nonneg unitBump1D.nonneg (zero_le_one.trans (one_le_sumBump1D t))

private lemma bumpPartition1D_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    bumpPartition1D t = 0 := by
  have hb : (unitBump1D : ℝ → ℝ) t = 0 := by
    refine unitBump1D.zero_of_le_dist ?_
    rw [show (unitBump1D.rOut : ℝ) = 1 from rfl]
    simpa [dist_zero_right, Real.norm_eq_abs] using ht
  simp [bumpPartition1D, hb]

private lemma sum_bumpPartition1D_Icc (t : ℝ) :
    ∑ k ∈ Finset.Icc (⌊t⌋ - 2) (⌈t⌉ + 2), bumpPartition1D (t - (k : ℝ)) = 1 := by
  have hne : sumBump1D t ≠ 0 := (zero_lt_one.trans_le (one_le_sumBump1D t)).ne'
  calc ∑ k ∈ Finset.Icc (⌊t⌋ - 2) (⌈t⌉ + 2), bumpPartition1D (t - (k : ℝ))
      = ∑ k ∈ Finset.Icc (⌊t⌋ - 2) (⌈t⌉ + 2),
          (unitBump1D : ℝ → ℝ) (t - (k : ℝ)) / sumBump1D t := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [bumpPartition1D, sumBump1D_sub_int]
    _ = (∑ k ∈ Finset.Icc (⌊t⌋ - 2) (⌈t⌉ + 2), (unitBump1D : ℝ → ℝ) (t - (k : ℝ))) /
          sumBump1D t := (Finset.sum_div _ _ _).symm
    _ = sumBump1D t / sumBump1D t := rfl
    _ = 1 := div_self hne

private def toEuclideanInt {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (k j : ℝ))

private lemma toEuclideanInt_apply {d : ℕ} (k : Fin d → ℤ) (j : Fin d) :
    toEuclideanInt k j = (k j : ℝ) := rfl

private def periodicBump (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, bumpPartition1D (y j)

private lemma periodicBump_contDiff (d : ℕ) : ContDiff ℝ ∞ (periodicBump d) := by
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ j ∈ s, bumpPartition1D (y j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)))
    | insert j s hj ih =>
      have hcoord : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ bumpPartition1D (y j)) :=
        bumpPartition1D_contDiff.comp
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
      simpa [Finset.prod_insert hj] using hcoord.mul ih
  exact hprod Finset.univ

private lemma periodicBump_nonneg (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ periodicBump d y :=
  Finset.prod_nonneg fun j _ ↦ bumpPartition1D_nonneg (y j)

private def unitCubeCompact (d : ℕ) : Compacts (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.closedBall 0 (Real.sqrt d + 1), isCompact_closedBall 0 (Real.sqrt d + 1)⟩

private lemma periodicBump_eq_zero_of_notMem {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ (unitCubeCompact d : Set (EuclideanSpace ℝ (Fin d)))) :
    periodicBump d y = 0 := by
  change y ∉ Metric.closedBall 0 (Real.sqrt d + 1) at hy
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  have hex : ∃ j : Fin d, 1 ≤ |y j| := by
    by_contra h
    push Not at h
    have hsq : ‖y‖ ^ 2 ≤ (d : ℝ) := by
      calc ‖y‖ ^ 2 = ∑ j : Fin d, ‖y j‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
        _ ≤ ∑ _j : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            have hj : |y j| ≤ 1 := (h j).le
            nlinarith [abs_nonneg (y j), sq_abs (y j)]
        _ = (d : ℝ) := by simp
    have hle : ‖y‖ ≤ Real.sqrt d := Real.le_sqrt_of_sq_le hsq
    linarith
  obtain ⟨j, hj⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ j) (bumpPartition1D_eq_zero_of_one_le hj)

private lemma periodicBump_sub_eq_zero_of_notMem {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {k : Fin d → ℤ}
    (hk : k ∉ Fintype.piFinset fun j : Fin d ↦ Finset.Icc (⌊y j⌋ - 2) (⌈y j⌉ + 2)) :
    periodicBump d (y - toEuclideanInt k) = 0 := by
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
  obtain ⟨j, hj⟩ := hk
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  change bumpPartition1D (y j - (k j : ℝ)) = 0
  refine bumpPartition1D_eq_zero_of_one_le ?_
  by_contra hlt
  have hlt' : |y j - (k j : ℝ)| < 1 := not_le.1 hlt
  have hbounds := abs_lt.1 hlt'
  have hfloor : (⌊y j⌋ : ℝ) ≤ y j := Int.floor_le (y j)
  have hceil : y j ≤ (⌈y j⌉ : ℝ) := Int.le_ceil (y j)
  have hk_low : ((⌊y j⌋ - 2 : ℤ) : ℝ) < (k j : ℝ) := by push_cast; linarith
  have hk_high : (k j : ℝ) < ((⌈y j⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have hk1 : ⌊y j⌋ - 2 ≤ k j := (Int.cast_lt.1 hk_low).le
  have hk2 : k j ≤ ⌈y j⌉ + 2 := (Int.cast_lt.1 hk_high).le
  exact hj ⟨hk1, hk2⟩

private lemma sum_periodicBump_sub_eq_one {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {F : Finset (Fin d → ℤ)}
    (hF : (Fintype.piFinset fun j : Fin d ↦ Finset.Icc (⌊y j⌋ - 2) (⌈y j⌉ + 2)) ⊆ F) :
    ∑ k ∈ F, periodicBump d (y - toEuclideanInt k) = 1 := by
  let S : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j : Fin d ↦ Finset.Icc (⌊y j⌋ - 2) (⌈y j⌉ + 2)
  have hsub : ∑ k ∈ F, periodicBump d (y - toEuclideanInt k) =
      ∑ k ∈ S, periodicBump d (y - toEuclideanInt k) :=
    (Finset.sum_subset hF fun k _ hk ↦ periodicBump_sub_eq_zero_of_notMem y hk).symm
  rw [hsub]
  calc ∑ k ∈ S, periodicBump d (y - toEuclideanInt k)
      = ∑ k ∈ S, ∏ j : Fin d, bumpPartition1D (y j - (k j : ℝ)) := rfl
    _ = ∏ j : Fin d, ∑ m ∈ Finset.Icc (⌊y j⌋ - 2) (⌈y j⌉ + 2),
          bumpPartition1D (y j - (m : ℝ)) :=
        (Finset.prod_univ_sum (fun j ↦ Finset.Icc (⌊y j⌋ - 2) (⌈y j⌉ + 2))
          (fun j m ↦ bumpPartition1D (y j - (m : ℝ)))).symm
    _ = ∏ _j : Fin d, (1 : ℝ) := Finset.prod_congr rfl fun j _ ↦ sum_bumpPartition1D_Icc (y j)
    _ = 1 := Finset.prod_const_one

private lemma summable_inv_one_add_sum_abs_int_pow (d : ℕ) :
    Summable fun k : Fin d → ℤ ↦ ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹ := by
  have hnat : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
    refine summable_of_sum_range_le (c := 2) (fun _ ↦ by positivity) fun N ↦ ?_
    have hle_succ : ∑ n ∈ Finset.range N, (((n : ℝ) + 1) ^ 2)⁻¹ ≤
        ∑ n ∈ Finset.range (N + 1), (((n : ℝ) + 1) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun _ _ _ ↦ by positivity
    refine hle_succ.trans ?_
    rw [Finset.sum_range_succ']
    have h0 : (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
    rw [h0, inv_one]
    have htail : ∑ m ∈ Finset.range N, ((((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤ 1 := by
      calc ∑ m ∈ Finset.range N, ((((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹
          ≤ ∑ m ∈ Finset.range N, (((m : ℝ) + 1)⁻¹ - ((m : ℝ) + 2)⁻¹) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
            have hsub : ((m : ℝ) + 1)⁻¹ - ((m : ℝ) + 2)⁻¹ =
                (((m : ℝ) + 1) * ((m : ℝ) + 2))⁻¹ := by
              field_simp; ring
            rw [hsub]
            have hle_prod : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤
                (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
              push_cast
              rw [add_assoc, one_add_one_eq_two, sq]
              exact mul_le_mul_of_nonneg_right
                (add_le_add_right (by norm_num : (1 : ℝ) ≤ 2) (m : ℝ)) hm2.le
            exact (inv_le_inv₀ (by positivity) (by positivity)).2 hle_prod
        _ = 1 - ((N : ℝ) + 1)⁻¹ := by
            have htel := Finset.sum_range_sub' (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) N
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using htel
        _ ≤ 1 := sub_le_self 1 (by positivity)
    linarith
  let eZ : ℤ ↪ ℕ ⊕ ℕ :=
    { toFun := fun k ↦ if 0 ≤ k then Sum.inl k.toNat else Sum.inr (-k).toNat
      inj' := fun a b hab ↦ by
        dsimp only at hab
        by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
        · rw [ite_eq_left_iff.2 fun h ↦ absurd ha h,
            ite_eq_left_iff.2 fun h ↦ absurd hb h] at hab
          have h1 := Sum.inl.inj hab
          omega
        · rw [ite_eq_left_iff.2 fun h ↦ absurd ha h,
            ite_eq_right_iff.2 fun h ↦ absurd h hb] at hab
          cases hab
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h ha,
            ite_eq_left_iff.2 fun h ↦ absurd hb h] at hab
          cases hab
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h ha,
            ite_eq_right_iff.2 fun h ↦ absurd h hb] at hab
          have h1 := Sum.inr.inj hab
          omega }
  have heZ_apply : ∀ m : ℤ, eZ m = if 0 ≤ m then Sum.inl m.toNat else Sum.inr (-m).toNat :=
    fun _ ↦ rfl
  have hsum_pair : Summable (Sum.elim (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹)
      (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹)) :=
    Summable.sum _ hnat hnat
  have hZ : Summable fun m : ℤ ↦ ((|(m : ℝ)| + 1) ^ 2)⁻¹ := by
    refine (hsum_pair.comp_injective eZ.injective).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [heZ_apply]
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hm h, Sum.elim_inl]
      have hm_nat : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm
      have hm_r : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [hm_nat, abs_of_nonneg hm_r]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hm, Sum.elim_inr]
      have hm_lt : m < 0 := not_le.1 hm
      have hm_nat : ((-m).toNat : ℝ) = -(m : ℝ) := by
        have h1 : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        have h2 : (((-m).toNat : ℤ) : ℝ) = ((-m : ℤ) : ℝ) := by rw [h1]
        push_cast at h2 ⊢
        exact h2
      have hm_r : (m : ℝ) ≤ 0 := by exact_mod_cast hm_lt.le
      rw [hm_nat, abs_of_nonpos hm_r]
  have hprod : ∀ n : ℕ,
      Summable fun k : Fin n → ℤ ↦ ∏ i : Fin n, ((|(k i : ℝ)| + 1) ^ 2)⁻¹ := by
    intro n
    induction n with
    | zero => exact (hasSum_fintype _).summable
    | succ n ih =>
      let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
        { toFun := fun k ↦ (k 0, fun i ↦ k i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun k ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
      exact ((hZ.mul_of_nonneg ih (fun _ ↦ by positivity)
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)).comp_injective e.injective).congr
        fun k ↦ by simp [e, Fin.prod_univ_succ, mul_comm]
  refine (hprod d).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) ?_
  have hle : ∏ i : Fin d, (|(k i : ℝ)| + 1) ≤ (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ d := by
    calc ∏ i : Fin d, (|(k i : ℝ)| + 1)
        ≤ ∏ _i : Fin d, ((∑ j : Fin d, |(k j : ℝ)|) + 1) := by
          gcongr with i _
          exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (k j : ℝ)) (Finset.mem_univ i)
      _ = (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ d := by simp [add_comm]
  calc ∏ i : Fin d, (|(k i : ℝ)| + 1) ^ 2
      = (∏ i : Fin d, (|(k i : ℝ)| + 1)) ^ 2 := by rw [Finset.prod_pow]
    _ ≤ ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ d) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ by positivity) hle 2
    _ = (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d) := by rw [← pow_mul, mul_comm]

end PeriodicPartitionOfUnity

section TemperedExtension

private def shiftedCutoffC {d : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : Fin d → ℤ) : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) where
  toFun y := (periodicBump d y : ℂ) * φ (y + toEuclideanInt k)
  contDiff' :=
    (Complex.ofRealCLM.contDiff.comp (periodicBump_contDiff d)).mul
      ((φ.smooth ⊤).comp (contDiff_id.add contDiff_const))
  hasCompactSupport' := HasCompactSupport.intro (unitCubeCompact d).isCompact fun y hy ↦ by
    simp [periodicBump_eq_zero_of_notMem hy]
  tsupport_subset' _ _ := trivial

private lemma shiftedCutoffC_apply {d : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    shiftedCutoffC φ k y = (periodicBump d y : ℂ) * φ (y + toEuclideanInt k) := rfl

private lemma shiftedCutoffC_add {d : ℕ} (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : Fin d → ℤ) :
    shiftedCutoffC (φ₁ + φ₂) k = shiftedCutoffC φ₁ k + shiftedCutoffC φ₂ k := by
  ext y
  simp [shiftedCutoffC_apply, mul_add]

private lemma shiftedCutoffC_smul {d : ℕ} (c : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : Fin d → ℤ) :
    shiftedCutoffC (c • φ) k = c • shiftedCutoffC φ k := by
  ext y
  simp [shiftedCutoffC_apply]
  ring

private def shiftedCutoffPart {d : ℕ} (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : Fin d → ℤ) :
    𝓓_{unitCubeCompact d}(EuclideanSpace ℝ (Fin d), ℝ) where
  toFun y := periodicBump d y * L (φ (y + toEuclideanInt k))
  contDiff' :=
    ((periodicBump_contDiff d).of_le (mod_cast le_top)).mul
      (L.contDiff.comp ((φ.smooth ⊤).comp (contDiff_id.add contDiff_const)))
  zero_on_compl' y hy := by
    simp [periodicBump_eq_zero_of_notMem hy]

private lemma postcomp_shiftedCutoffC_eq {d : ℕ} (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : Fin d → ℤ) :
    TestFunction.postcompCLM L (shiftedCutoffC φ k) =
      TestFunction.ofSupportedInCLM ℝ
        (Set.subset_univ (unitCubeCompact d : Set (EuclideanSpace ℝ (Fin d))))
        (shiftedCutoffPart L φ k) := by
  ext y
  rw [TestFunction.postcompCLM_apply]
  change L ((periodicBump d y : ℂ) * φ (y + toEuclideanInt k)) =
    periodicBump d y * L (φ (y + toEuclideanInt k))
  rw [← Complex.real_smul, L.map_smul, smul_eq_mul]

private lemma one_add_sum_abs_int_le {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ (unitCubeCompact d : Set (EuclideanSpace ℝ (Fin d)))) (k : Fin d → ℤ) :
    1 + ∑ j : Fin d, |(k j : ℝ)| ≤
      (1 + (d : ℝ) + (d : ℝ) * (Real.sqrt d + 1)) * (1 + ‖y + toEuclideanInt k‖) := by
  have hy_norm : ‖y‖ ≤ Real.sqrt d + 1 := by
    simpa [unitCubeCompact, Metric.mem_closedBall, dist_zero_right] using hy
  have hsum_k : ∑ j : Fin d, |(k j : ℝ)| ≤ (d : ℝ) * ‖toEuclideanInt k‖ := by
    calc ∑ j : Fin d, |(k j : ℝ)|
        ≤ ∑ _j : Fin d, ‖toEuclideanInt k‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simpa [toEuclideanInt_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (toEuclideanInt k) j
      _ = (d : ℝ) * ‖toEuclideanInt k‖ := by simp
  have htri : ‖toEuclideanInt k‖ ≤ ‖y + toEuclideanInt k‖ + (Real.sqrt d + 1) := by
    calc ‖toEuclideanInt k‖ = ‖(y + toEuclideanInt k) - y‖ := by
          congr 1; abel
      _ ≤ ‖y + toEuclideanInt k‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ ‖y + toEuclideanInt k‖ + (Real.sqrt d + 1) := add_le_add_right hy_norm _
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hR_nn : 0 ≤ Real.sqrt d + 1 := by positivity
  have hyn_nn : 0 ≤ ‖y + toEuclideanInt k‖ := norm_nonneg _
  have h1 : (d : ℝ) * ‖toEuclideanInt k‖ ≤
      (d : ℝ) * ‖y + toEuclideanInt k‖ + (d : ℝ) * (Real.sqrt d + 1) := by
    calc (d : ℝ) * ‖toEuclideanInt k‖
        ≤ (d : ℝ) * (‖y + toEuclideanInt k‖ + (Real.sqrt d + 1)) :=
          mul_le_mul_of_nonneg_left htri hd_nn
      _ = (d : ℝ) * ‖y + toEuclideanInt k‖ + (d : ℝ) * (Real.sqrt d + 1) := mul_add _ _ _
  have h2 : (d : ℝ) * ‖y + toEuclideanInt k‖ ≤
      (1 + (d : ℝ) + (d : ℝ) * (Real.sqrt d + 1)) * ‖y + toEuclideanInt k‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hyn_nn
  calc 1 + ∑ j : Fin d, |(k j : ℝ)|
      ≤ 1 + (d : ℝ) * ‖toEuclideanInt k‖ := add_le_add_right hsum_k 1
    _ ≤ 1 + ((d : ℝ) * ‖y + toEuclideanInt k‖ + (d : ℝ) * (Real.sqrt d + 1)) :=
        add_le_add_right h1 1
    _ ≤ (1 + (d : ℝ) + (d : ℝ) * (Real.sqrt d + 1)) * (1 + ‖y + toEuclideanInt k‖) := by
        nlinarith

private lemma shiftedCutoffPart_seminorm_bound (d m : ℕ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (L : ℂ →L[ℝ] ℝ) (_hL : ‖L‖ ≤ 1)
      (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : Fin d → ℤ),
      ((Finset.Iic m).sup
        (ContDiffMapSupportedIn.seminorm ℝ (EuclideanSpace ℝ (Fin d)) ℝ ⊤
          (unitCubeCompact d))) (shiftedCutoffPart L φ k) ≤
        C₂ * ((Finset.Iic (2 * d, m)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ *
          ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹ := by
  let E := EuclideanSpace ℝ (Fin d)
  let K₀ := unitCubeCompact d
  have hχ_bound : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ (K₀ : Set E),
      ‖iteratedFDeriv ℝ j (periodicBump d) y‖ ≤ B := fun j ↦ by
    have hcont : Continuous fun y : E ↦ ‖iteratedFDeriv ℝ j (periodicBump d) y‖ :=
      ((periodicBump_contDiff d).continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨B, hB⟩ := K₀.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun y hy ↦
      ((Real.le_norm_self _).trans (hB y hy)).trans (le_max_right _ _)⟩
  choose B hB_nn hB using hχ_bound
  let Bmax : ℝ := ∑ j ∈ Finset.range (m + 1), B j
  have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun j _ ↦ hB_nn j
  have hBmax : ∀ j ≤ m, ∀ y ∈ (K₀ : Set E),
      ‖iteratedFDeriv ℝ j (periodicBump d) y‖ ≤ Bmax := fun j hj y hy ↦
    (hB j y hy).trans (Finset.single_le_sum (fun i _ ↦ hB_nn i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  let Kfac : ℝ := 1 + (d : ℝ) + (d : ℝ) * (Real.sqrt d + 1)
  let C₂ : ℝ := (2 : ℝ) ^ m * Bmax * (Kfac * 2) ^ (2 * d)
  refine ⟨C₂, by positivity, fun L hL φ k ↦ ?_⟩
  refine Seminorm.finset_sup_apply_le (by positivity) fun i hi ↦ ?_
  have him : i ≤ m := Finset.mem_Iic.1 hi
  rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (by positivity)]
  intro y hy
  have hmul : ‖iteratedFDeriv ℝ i (shiftedCutoffPart L φ k : E → ℝ) y‖ ≤
      ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (periodicBump d) y‖ *
        ‖iteratedFDeriv ℝ (i - j) (fun z ↦ L (φ (z + toEuclideanInt k))) y‖ :=
    norm_iteratedFDeriv_mul_le ((periodicBump_contDiff d).of_le (mod_cast le_top))
      (L.contDiff.comp ((φ.smooth ⊤).comp (contDiff_id.add contDiff_const))) y (mod_cast le_top)
  have hWpos : 0 < (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d) := by
    have h1 : (1 : ℝ) ≤ 1 + ∑ j : Fin d, |(k j : ℝ)| :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    positivity
  have hKfac : (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d) ≤
      Kfac ^ (2 * d) * (1 + ‖y + toEuclideanInt k‖) ^ (2 * d) := by
    have h1 := one_add_sum_abs_int_le hy k
    calc (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d)
        ≤ (Kfac * (1 + ‖y + toEuclideanInt k‖)) ^ (2 * d) :=
          pow_le_pow_left₀ (by positivity) h1 (2 * d)
      _ = Kfac ^ (2 * d) * (1 + ‖y + toEuclideanInt k‖) ^ (2 * d) := mul_pow _ _ _
  have hφ_deriv : ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun z ↦ L (φ (z + toEuclideanInt k))) y‖ ≤
      (Kfac * 2) ^ (2 * d) *
        ((Finset.Iic (2 * d, m)).sup (schwartzSeminormFamily ℂ E ℂ)) φ *
        ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹ := by
    intro r hr
    have hcomp_L : iteratedFDeriv ℝ r (fun z ↦ L (φ (z + toEuclideanInt k))) y =
        L.compContinuousMultilinearMap
          (iteratedFDeriv ℝ r (fun z ↦ φ (z + toEuclideanInt k)) y) :=
      L.iteratedFDeriv_comp_left
        (((φ.smooth ⊤).comp (contDiff_id.add contDiff_const)).contDiffAt) (mod_cast le_top)
    have hshift : iteratedFDeriv ℝ r (fun z ↦ φ (z + toEuclideanInt k)) y =
        iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k) :=
      iteratedFDeriv_comp_add_right r (toEuclideanInt k) y (f := (φ : E → ℂ))
    have hL_le : ‖iteratedFDeriv ℝ r (fun z ↦ L (φ (z + toEuclideanInt k))) y‖ ≤
        ‖iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k)‖ := by
      rw [hcomp_L, hshift]
      calc ‖L.compContinuousMultilinearMap _‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k)‖ :=
            L.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * ‖iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k)‖ :=
            mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k)‖ := one_mul _
    have hsch := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2 * d, m))
      (k := 2 * d) (n := r) le_rfl hr φ (y + toEuclideanInt k)
    have hsch' : (1 + ‖y + toEuclideanInt k‖) ^ (2 * d) *
        ‖iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k)‖ ≤
        (2 : ℝ) ^ (2 * d) * ((Finset.Iic (2 * d, m)).sup (schwartzSeminormFamily ℂ E ℂ)) φ :=
      hsch
    have hprod_le : (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d) *
        ‖iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k)‖ ≤
        (Kfac * 2) ^ (2 * d) *
          ((Finset.Iic (2 * d, m)).sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
      calc (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d) *
            ‖iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k)‖
          ≤ (Kfac ^ (2 * d) * (1 + ‖y + toEuclideanInt k‖) ^ (2 * d)) *
              ‖iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k)‖ :=
            mul_le_mul_of_nonneg_right hKfac (norm_nonneg _)
        _ = Kfac ^ (2 * d) * ((1 + ‖y + toEuclideanInt k‖) ^ (2 * d) *
              ‖iteratedFDeriv ℝ r (φ : E → ℂ) (y + toEuclideanInt k)‖) := by ring
        _ ≤ Kfac ^ (2 * d) * ((2 : ℝ) ^ (2 * d) *
              ((Finset.Iic (2 * d, m)).sup (schwartzSeminormFamily ℂ E ℂ)) φ) :=
            mul_le_mul_of_nonneg_left hsch' (by positivity)
        _ = (Kfac * 2) ^ (2 * d) *
              ((Finset.Iic (2 * d, m)).sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
            rw [mul_pow]; ring
    exact hL_le.trans ((le_mul_inv_iff₀ hWpos).2 (by rw [mul_comm]; exact hprod_le))
  let Q : ℝ := (Kfac * 2) ^ (2 * d) *
    ((Finset.Iic (2 * d, m)).sup (schwartzSeminormFamily ℂ E ℂ)) φ *
    ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹
  have hQ_nn : 0 ≤ Q := by positivity
  calc ‖iteratedFDeriv ℝ i (shiftedCutoffPart L φ k : E → ℝ) y‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (periodicBump d) y‖ *
          ‖iteratedFDeriv ℝ (i - j) (fun z ↦ L (φ (z + toEuclideanInt k))) y‖ := hmul
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Bmax * Q := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hji : j ≤ i := Finset.mem_range_succ_iff.1 hj
        have h1 := hBmax j (hji.trans him) y hy
        have h2 := hφ_deriv (i - j) ((Nat.sub_le i j).trans him)
        gcongr
    _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * (Bmax * Q) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (2 : ℝ) ^ i * (Bmax * Q) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ m * (Bmax * Q) := by
        gcongr
        exact one_le_two
    _ = C₂ * ((Finset.Iic (2 * d, m)).sup (schwartzSeminormFamily ℂ E ℂ)) φ *
          ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹ := by
        dsimp only [C₂, Q]; ring

/-- Compatibility of time-frequency shifts with `TemperedDistribution.toDistributionLM`. -/
theorem toDistributionLM_tfShiftTempered {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d))
    (S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    TemperedDistribution.toDistributionLM (tfShiftTempered x ξ S) =
      tfShiftDistrib x ξ (TemperedDistribution.toDistributionLM S) := by
  ext φ
  rw [TemperedDistribution.toDistributionLM_apply, tfShiftTempered_apply, tfShiftDistrib_apply,
    translateDistrib_apply, translateDistrib_apply, TemperedDistribution.toDistributionLM_apply,
    TemperedDistribution.toDistributionLM_apply]
  let cosφ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := TestFunction.toSchwartzCLM
    (translateTestFunctionCLM (-x)
      (TestFunction.smulLeftCLM (F := ℝ) (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ).contDiff) φ))
  let sinφ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := TestFunction.toSchwartzCLM
    (translateTestFunctionCLM (-x)
      (TestFunction.smulLeftCLM (F := ℝ) (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ).contDiff) φ))
  have harg : translateSchwartz (-x) (modulateSchwartz ξ (TestFunction.toSchwartzCLM φ)) =
      cosφ + Complex.I • sinφ := by
    ext y
    simp only [cosφ, sinφ, translateSchwartz_apply, modulateSchwartz_apply,
      TestFunction.toSchwartzCLM_apply, add_apply, smul_apply,
      translateTestFunctionCLM_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul,
      sub_neg_eq_add]
    have h1 : Complex.I * (⟪y + x, ξ⟫ : ℂ) = (⟪y + x, ξ⟫ : ℂ) * Complex.I := mul_comm _ _
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Function.comp_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
      real_inner_comm]
    push_cast
    ring
  rw [harg, map_add, map_smul, smul_eq_mul]

/-- **Toft–Gumber–Manna–Ratnakumar `[ToGuMaRa, Proposition 1.5]`**:
any normed complex space `H` continuously and injectively embedded into `𝓓'(⊤, ℂ)` that is
translation-invariant with uniformly bounded translation operators `‖T_tr x f‖ ≤ C₀ * ‖f‖`
embeds continuously and injectively into `𝓢'(ℝᵈ, ℂ)` via a continuous `ℂ`-linear map extending
`ι`. -/
theorem continuous_tempered_of_translationInvariant_distribution {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ι : H →L[ℂ] 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T_tr : EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x : EuclideanSpace ℝ (Fin d)) (f : H),
      ι (T_tr x f) = translateDistrib x (ι f))
    (hbound : ∀ (x : EuclideanSpace ℝ (Fin d)) (f : H), ‖T_tr x f‖ ≤ C₀ * ‖f‖) :
    ∃ ι_temp : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      Function.Injective ι_temp ∧
      ∀ f : H, TemperedDistribution.toDistributionLM (ι_temp f) = ι f := by
  let E := EuclideanSpace ℝ (Fin d)
  let K₀ := unitCubeCompact d
  let hK₀ : (K₀ : Set E) ⊆ (⊤ : Opens E) := Set.subset_univ _
  obtain ⟨m, C₁, hC₁, hBS⟩ := distrib_eval_supportedIn_bound ι K₀
  obtain ⟨C₂, hC₂, hcut⟩ := shiftedCutoffPart_seminorm_bound d m
  let s : Finset (ℕ × ℕ) := Finset.Iic (2 * d, m)
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_im_le_norm z
  have hC₀_nn : 0 ≤ C₀ := zero_le_one.trans hC₀
  let C_term : ℝ := 2 * C₁ * C₂ * C₀
  have hC_term_nn : 0 ≤ C_term := by positivity
  let term : H → 𝓢(E, ℂ) → (Fin d → ℤ) → ℂ := fun f φ k ↦
    (ι (T_tr (-toEuclideanInt k) f)).complexPairing (shiftedCutoffC φ k)
  have hterm_bound : ∀ (f : H) (φ : 𝓢(E, ℂ)) (k : Fin d → ℤ),
      ‖term f φ k‖ ≤ C_term * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) * ‖f‖ *
        ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹ := fun f φ k ↦ by
    dsimp only [term]
    rw [Distribution.complexPairing_apply, postcomp_shiftedCutoffC_eq, postcomp_shiftedCutoffC_eq]
    have hre_part : ‖ι (T_tr (-toEuclideanInt k) f)
        (TestFunction.ofSupportedInCLM ℝ hK₀ (shiftedCutoffPart Complex.reCLM φ k))‖ ≤
        C₁ * (C₂ * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) *
          ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹) * (C₀ * ‖f‖) := by
      have h1 := hBS (T_tr (-toEuclideanInt k) f) (shiftedCutoffPart Complex.reCLM φ k)
      have h2 := hcut Complex.reCLM hre_norm φ k
      have h3 := hbound (-toEuclideanInt k) f
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hC₁) h3
        (norm_nonneg _) (by positivity))
    have him_part : ‖ι (T_tr (-toEuclideanInt k) f)
        (TestFunction.ofSupportedInCLM ℝ hK₀ (shiftedCutoffPart Complex.imCLM φ k))‖ ≤
        C₁ * (C₂ * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) *
          ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹) * (C₀ * ‖f‖) := by
      have h1 := hBS (T_tr (-toEuclideanInt k) f) (shiftedCutoffPart Complex.imCLM φ k)
      have h2 := hcut Complex.imCLM him_norm φ k
      have h3 := hbound (-toEuclideanInt k) f
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hC₁) h3
        (norm_nonneg _) (by positivity))
    calc ‖ι (T_tr (-toEuclideanInt k) f)
            (TestFunction.ofSupportedInCLM ℝ hK₀ (shiftedCutoffPart Complex.reCLM φ k)) +
            Complex.I * ι (T_tr (-toEuclideanInt k) f)
              (TestFunction.ofSupportedInCLM ℝ hK₀ (shiftedCutoffPart Complex.imCLM φ k))‖
        ≤ ‖ι (T_tr (-toEuclideanInt k) f)
            (TestFunction.ofSupportedInCLM ℝ hK₀ (shiftedCutoffPart Complex.reCLM φ k))‖ +
            ‖Complex.I * ι (T_tr (-toEuclideanInt k) f)
              (TestFunction.ofSupportedInCLM ℝ hK₀ (shiftedCutoffPart Complex.imCLM φ k))‖ :=
          norm_add_le _ _
      _ = ‖ι (T_tr (-toEuclideanInt k) f)
            (TestFunction.ofSupportedInCLM ℝ hK₀ (shiftedCutoffPart Complex.reCLM φ k))‖ +
            ‖ι (T_tr (-toEuclideanInt k) f)
              (TestFunction.ofSupportedInCLM ℝ hK₀ (shiftedCutoffPart Complex.imCLM φ k))‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ C₁ * (C₂ * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) *
            ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹) * (C₀ * ‖f‖) +
            C₁ * (C₂ * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) *
              ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹) * (C₀ * ‖f‖) :=
          add_le_add hre_part him_part
      _ = C_term * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) * ‖f‖ *
            ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹ := by
          dsimp only [C_term]; ring
  have hsum_term : ∀ (f : H) (φ : 𝓢(E, ℂ)), Summable (term f φ) := fun f φ ↦
    ((summable_inv_one_add_sum_abs_int_pow d).mul_left
      (C_term * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) * ‖f‖)).of_norm_bounded fun k ↦
      (hterm_bound f φ k).trans_eq (by ring)
  let S_Z : ℝ := ∑' k : Fin d → ℤ, ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹
  have hS_Z_nn : 0 ≤ S_Z := tsum_nonneg fun _ ↦ by positivity
  let C_final : ℝ := C_term * S_Z
  have hC_final_nn : 0 ≤ C_final := mul_nonneg hC_term_nn hS_Z_nn
  let evalFun : H → 𝓢(E, ℂ) → ℂ := fun f φ ↦ ∑' k : Fin d → ℤ, term f φ k
  have heval_bound : ∀ (f : H) (φ : 𝓢(E, ℂ)),
      ‖evalFun f φ‖ ≤ C_final * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) * ‖f‖ := fun f φ ↦ by
    have hnorm : Summable fun k ↦ ‖term f φ k‖ := (hsum_term f φ).norm
    have hmaj : Summable fun k : Fin d → ℤ ↦
        (C_term * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) * ‖f‖) *
          ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹ :=
      (summable_inv_one_add_sum_abs_int_pow d).mul_left _
    calc ‖evalFun f φ‖
        ≤ ∑' k, ‖term f φ k‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' k : Fin d → ℤ, (C_term * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) * ‖f‖) *
            ((1 + ∑ j : Fin d, |(k j : ℝ)|) ^ (2 * d))⁻¹ :=
          hnorm.tsum_le_tsum (fun k ↦ (hterm_bound f φ k).trans_eq (by ring)) hmaj
      _ = (C_term * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) * ‖f‖) * S_Z := tsum_mul_left
      _ = C_final * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) * ‖f‖ := by
          dsimp only [C_final]; ring
  let toStrongDualFun : H → StrongDual ℂ 𝓢(E, ℂ) := fun f ↦
    SchwartzMap.mkCLMtoNormedSpace (evalFun f)
      (fun φ₁ φ₂ ↦ by
        dsimp only [evalFun]
        rw [← (hsum_term f φ₁).tsum_add (hsum_term f φ₂)]
        refine tsum_congr fun k ↦ ?_
        dsimp only [term]
        rw [shiftedCutoffC_add, map_add])
      (fun c φ ↦ by
        dsimp only [evalFun]
        rw [smul_eq_mul, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        dsimp only [term]
        rw [shiftedCutoffC_smul, map_smul, smul_eq_mul, RingHom.id_apply])
      ⟨s, C_final * ‖f‖, by positivity, fun φ ↦ by
        exact (heval_bound f φ).trans_eq (by ring)⟩
  let toStrongDualLM : H →ₗ[ℂ] StrongDual ℂ 𝓢(E, ℂ) :=
    { toFun := toStrongDualFun
      map_add' := fun f₁ f₂ ↦ by
        ext φ
        change evalFun (f₁ + f₂) φ = evalFun f₁ φ + evalFun f₂ φ
        dsimp only [evalFun]
        rw [← (hsum_term f₁ φ).tsum_add (hsum_term f₂ φ)]
        refine tsum_congr fun k ↦ ?_
        dsimp only [term]
        rw [map_add, map_add, Distribution.complexPairing_add]
      map_smul' := fun c f ↦ by
        ext φ
        change evalFun (c • f) φ = c * evalFun f φ
        dsimp only [evalFun]
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        dsimp only [term]
        rw [map_smul, map_smul, Distribution.complexPairing_smul] }
  let toStrongDualCLM : H →L[ℂ] StrongDual ℂ 𝓢(E, ℂ) :=
    { toLinearMap := toStrongDualLM
      cont := by
        refine continuous_of_continuousAt_zero toStrongDualLM ?_
        rw [ContinuousAt, map_zero, ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
        rintro ⟨B, V⟩ ⟨hB, hV⟩
        obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 hV
        obtain ⟨R, _, hBR⟩ := ((WithSeminorms.isVonNBounded_iff_finset_seminorm_bounded
          (schwartz_withSeminorms ℂ E ℂ)).1 hB) s
        let M : ℝ := C_final * max 0 R + 1
        have hM_pos : 0 < M := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : H) (div_pos hε hM_pos)] with f hf φ hφB
        apply hball
        rw [Metric.mem_ball, dist_zero_right]
        have hf_lt : ‖f‖ < ε / M := by simpa [Metric.mem_ball, dist_zero_right] using hf
        have hφ_lt : s.sup (schwartzSeminormFamily ℂ E ℂ) φ < max 0 R :=
          (hBR φ hφB).trans_le (le_max_right 0 R)
        have h1 : ‖toStrongDualLM f φ‖ ≤ C_final * max 0 R * ‖f‖ :=
          (heval_bound f φ).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hφ_lt.le hC_final_nn) (norm_nonneg f))
        have h2 : C_final * max 0 R * ‖f‖ ≤ M * ‖f‖ := by
          dsimp only [M]; nlinarith [norm_nonneg f]
        exact (h1.trans h2).trans_lt
          ((mul_lt_mul_of_pos_left hf_lt hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne')) }
  let ι_temp : H →L[ℂ] 𝓢'(E, ℂ) := (strongDualToTempered d).comp toStrongDualCLM
  have hext : ∀ f : H, TemperedDistribution.toDistributionLM (ι_temp f) = ι f := fun f ↦ by
    ext η
    change evalFun f (TestFunction.toSchwartzCLM η) = ι f η
    obtain ⟨Rη, hRη⟩ := η.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
    let R_bound : ℝ := max 0 Rη + (Real.sqrt d + 1) + 3
    let N_int : ℤ := ⌈R_bound⌉
    let Fη : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-N_int) N_int
    have hη_bound : ∀ z : E, η z ≠ 0 → ‖z‖ ≤ max 0 Rη := fun z hz ↦ by
      have hz_supp : z ∈ tsupport (η : E → ℝ) := subset_closure (Function.mem_support.2 hz)
      have hz_ball : ‖z‖ ≤ Rη := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hRη hz_supp
      exact hz_ball.trans (le_max_right _ _)
    let piece : (Fin d → ℤ) → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
      ⟨fun y ↦ periodicBump d (y - toEuclideanInt k) * η y,
        ((periodicBump_contDiff d).comp (contDiff_id.sub contDiff_const)).mul η.contDiff,
        η.hasCompactSupport.mul_left, fun _ _ ↦ trivial⟩
    have hpiece_eq : ∀ k : Fin d → ℤ,
        term f (TestFunction.toSchwartzCLM η) k = ι f (piece k) := fun k ↦ by
      let τη : 𝓓((⊤ : Opens E), ℝ) :=
        ⟨fun y ↦ periodicBump d y * η (y + toEuclideanInt k),
          (periodicBump_contDiff d).mul (η.contDiff.comp (contDiff_id.add contDiff_const)),
          HasCompactSupport.intro K₀.isCompact fun y hy ↦ by
            simp [periodicBump_eq_zero_of_notMem hy],
          fun _ _ ↦ trivial⟩
      have hsc_eq : shiftedCutoffC (TestFunction.toSchwartzCLM η) k =
          TestFunction.postcompCLM Complex.ofRealCLM τη := by
        ext y
        change (periodicBump d y : ℂ) * (η (y + toEuclideanInt k) : ℂ) =
          ((periodicBump d y * η (y + toEuclideanInt k) : ℝ) : ℂ)
        rw [Complex.ofReal_mul]
      have htrans_eq : translateTestFunctionCLM (toEuclideanInt k) τη = piece k := by
        ext y
        rw [translateTestFunctionCLM_apply]
        change periodicBump d (y - toEuclideanInt k) *
            η ((y - toEuclideanInt k) + toEuclideanInt k) =
          periodicBump d (y - toEuclideanInt k) * η y
        rw [sub_add_cancel]
      dsimp only [term]
      rw [hsc_eq, Distribution.complexPairing_postcompCLM_ofRealCLM, hcompat,
        translateDistrib_apply, neg_neg, htrans_eq]
    have hvanish : ∀ k ∉ Fη, term f (TestFunction.toSchwartzCLM η) k = 0 := fun k hk ↦ by
      rw [hpiece_eq k]
      have hzero_piece : piece k = 0 := by
        ext y
        change periodicBump d (y - toEuclideanInt k) * η y = 0
        by_contra hne
        have hnz := mul_ne_zero_iff.1 hne
        have h1 : y - toEuclideanInt k ∈ (K₀ : Set E) := by
          by_contra hnot
          exact hnz.1 (periodicBump_eq_zero_of_notMem hnot)
        have hy_norm : ‖y‖ ≤ max 0 Rη := hη_bound y hnz.2
        have hdiff_norm : ‖y - toEuclideanInt k‖ ≤ Real.sqrt d + 1 := by
          simpa [K₀, unitCubeCompact, Metric.mem_closedBall, dist_zero_right] using h1
        have hk_norm : ‖toEuclideanInt k‖ ≤ R_bound := by
          calc ‖toEuclideanInt k‖ = ‖y - (y - toEuclideanInt k)‖ := by congr 1; abel
            _ ≤ ‖y‖ + ‖y - toEuclideanInt k‖ := norm_sub_le _ _
            _ ≤ max 0 Rη + (Real.sqrt d + 1) := add_le_add hy_norm hdiff_norm
            _ ≤ R_bound := by dsimp only [R_bound]; linarith
        have hk_mem : k ∈ Fη := by
          refine Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 ?_
          have hj_abs : |(k j : ℝ)| ≤ R_bound := by
            have hcoord : |(k j : ℝ)| ≤ ‖toEuclideanInt k‖ := by
              simpa [toEuclideanInt_apply, Real.norm_eq_abs] using
                PiLp.norm_apply_le (toEuclideanInt k) j
            exact hcoord.trans hk_norm
          have hj_le : (k j : ℝ) ≤ (N_int : ℝ) :=
            (le_abs_self _).trans (hj_abs.trans (Int.le_ceil _))
          have hj_ge : ((-N_int : ℤ) : ℝ) ≤ (k j : ℝ) := by
            dsimp only [N_int]
            push_cast
            linarith [neg_le_abs (k j : ℝ), Int.le_ceil R_bound]
          exact ⟨Int.cast_le.1 hj_ge, Int.cast_le.1 hj_le⟩
        exact hk hk_mem
      rw [hzero_piece, map_zero]
    have hsum_piece : ∑ k ∈ Fη, piece k = η := by
      ext y
      have hsum_eval : ∀ s : Finset (Fin d → ℤ),
          (∑ k ∈ s, piece k) y = ∑ k ∈ s, periodicBump d (y - toEuclideanInt k) * η y := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
          rfl
      rw [hsum_eval, ← Finset.sum_mul]
      by_cases hy : η y = 0
      · simp [hy]
      · have hy_norm : ‖y‖ ≤ max 0 Rη := hη_bound y hy
        have hsub : (Fintype.piFinset fun j : Fin d ↦ Finset.Icc (⌊y j⌋ - 2) (⌈y j⌉ + 2)) ⊆ Fη := by
          intro k hk
          simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hk
          refine Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 ?_
          have hyj_abs : |y j| ≤ max 0 Rη := by
            have hcoord : |y j| ≤ ‖y‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
            exact hcoord.trans hy_norm
          have hyj_bounds := abs_le.1 hyj_abs
          have hfloor_gt : y j - 1 < (⌊y j⌋ : ℝ) := Int.sub_one_lt_floor (y j)
          have hceil_lt : (⌈y j⌉ : ℝ) < y j + 1 := Int.ceil_lt_add_one (y j)
          have hk1 : ((⌊y j⌋ - 2 : ℤ) : ℝ) ≤ (k j : ℝ) := Int.cast_le.2 (hk j).1
          have hk2 : (k j : ℝ) ≤ ((⌈y j⌉ + 2 : ℤ) : ℝ) := Int.cast_le.2 (hk j).2
          push_cast at hk1 hk2
          have hj_le : (k j : ℝ) ≤ (N_int : ℝ) := by
            have hleR : (k j : ℝ) ≤ R_bound := by
              dsimp only [R_bound]; linarith [Real.sqrt_nonneg d]
            exact hleR.trans (Int.le_ceil R_bound)
          have hj_ge : ((-N_int : ℤ) : ℝ) ≤ (k j : ℝ) := by
            dsimp only [N_int]
            push_cast
            have hgeR : -R_bound ≤ (k j : ℝ) := by
              dsimp only [R_bound]; linarith [Real.sqrt_nonneg d]
            linarith [Int.le_ceil R_bound]
          exact ⟨Int.cast_le.1 hj_ge, Int.cast_le.1 hj_le⟩
        rw [sum_periodicBump_sub_eq_one y hsub, one_mul]
    dsimp only [evalFun]
    rw [tsum_eq_sum hvanish]
    calc ∑ k ∈ Fη, term f (TestFunction.toSchwartzCLM η) k
        = ∑ k ∈ Fη, ι f (piece k) := Finset.sum_congr rfl fun k _ ↦ hpiece_eq k
      _ = ι f (∑ k ∈ Fη, piece k) := (map_sum (ι f) piece Fη).symm
      _ = ι f η := by rw [hsum_piece]
  refine ⟨ι_temp, ?_, hext⟩
  intro f g hfg
  apply hinj
  rw [← hext f, ← hext g, hfg]

end TemperedExtension

section MainTheoremDistribution

/-- **Theorem 3.1 (`\label{Thm:InvHilbertSpaces3}`, $\mathscr{D}'(\mathbf{R}^d)$ branch)**:
let $\mathcal{H}$ be a nontrivial complex Hilbert space continuously and injectively embedded into
$\mathscr{D}'(\mathbf{R}^d)$ such that
$\|e^{i\langle\cdot,\xi\rangle} f(\cdot - x)\|_{\mathcal{H}} \le C_0 \|f\|_{\mathcal{H}}$
for some constant $C_0 \ge 1$ independent of $f \in \mathcal{H}$ and $x, \xi \in \mathbf{R}^d$.
Then $\mathcal{H}$ is linearly isomorphic to $L^2(\mathbf{R}^d)$ with the two-sided norm
equivalence $C_0^{-1} C \|f\|_{L^2(\mathbf{R}^d)} \le \|f\|_{\mathcal{H}} \le
C_0 C \|f\|_{L^2(\mathbf{R}^d)}$ for some constant $C > 0$. -/
theorem nonIsometric_tfShift_hilbert_iso_lpTwo_of_distribution {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (ι : H →L[ℂ] 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H),
      ι (T x ξ f) = tfShiftDistrib x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) :
    ∃ (Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℂ] H) (C : ℝ),
      0 < C ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ι (Φ f) = TemperedDistribution.toDistributionLM
          (MeasureTheory.Lp.toTemperedDistributionCLM ℂ
            (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 f)) ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        C₀⁻¹ * C * ‖f‖ ≤ ‖Φ f‖ ∧ ‖Φ f‖ ≤ C₀ * C * ‖f‖) := by
  let T_tr : EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H := fun x ↦ T x 0
  have hcompat_tr : ∀ (x : EuclideanSpace ℝ (Fin d)) (f : H),
      ι (T_tr x f) = translateDistrib x (ι f) := fun x f ↦ by
    ext η
    change ι (T x 0 f) η = translateDistrib x (ι f) η
    rw [hcompat, tfShiftDistrib_apply]
    have hcos : TestFunction.smulLeftCLM (F := ℝ)
        (Real.contDiff_cos.comp ((innerSL ℝ).flip (0 : EuclideanSpace ℝ (Fin d))).contDiff) η =
        η := by
      ext y; simp
    have hsin : TestFunction.smulLeftCLM (F := ℝ)
        (Real.contDiff_sin.comp ((innerSL ℝ).flip (0 : EuclideanSpace ℝ (Fin d))).contDiff) η =
        0 := by
      ext y; simp
    rw [hcos, hsin, map_zero, mul_zero, add_zero]
  have hbound_tr : ∀ (x : EuclideanSpace ℝ (Fin d)) (f : H), ‖T_tr x f‖ ≤ C₀ * ‖f‖ :=
    fun x f ↦ hbound x 0 f
  obtain ⟨ι_temp, hinj_temp, hres⟩ :=
    continuous_tempered_of_translationInvariant_distribution ι hinj C₀ hC₀ T_tr hcompat_tr hbound_tr
  have hcompat_temp : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H),
      ι_temp (T x ξ f) = tfShiftTempered x ξ (ι_temp f) := fun x ξ f ↦ by
    apply TemperedDistribution.toDistributionLM_injective
    rw [hres, hcompat, ← hres f, toDistributionLM_tfShiftTempered]
  obtain ⟨Φ, C, hC, hΦ_compat, hΦ_norm⟩ :=
    nonIsometric_tfShift_hilbert_iso_lpTwo ι_temp hinj_temp C₀ hC₀ T hcompat_temp hbound
  refine ⟨Φ, C, hC, fun f ↦ ?_, hΦ_norm⟩
  rw [← hres (Φ f), hΦ_compat f]

end MainTheoremDistribution

end Papers.arxiv_2407_08435
