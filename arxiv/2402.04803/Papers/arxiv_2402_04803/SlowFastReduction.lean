module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Sanz, Rafael Bravo de la Parra, Marcos
   Marvá, Eva Sánchez, "Non-linear population discrete models with two time scales: re-scaling
   of part of the slow process", arXiv:2402.04803, https://arxiv.org/abs/2402.04803, DOI:
   https://doi.org/10.1186/s13662-019-2303-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.SpectralInstabilityExt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Slow-Fast Discrete System Reduction Without Differential Convergence

Formalization of Section 2 (`\label{sec2}`, lines 300–606) and Appendix Lemma 1 (`\label{lema1}`,
lines 1805–1846) of Sanz, Bravo de la Parra, Marvá, and Sánchez, *Non-linear population discrete
models with two time scales: re-scaling of part of the slow process* (`arXiv:2402.04803v1`, DOI
`10.1186/s13662-019-2303-1`).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_04803.SatisfiesH1`, `Papers.arxiv_2402_04803.SatisfiesH2`,
  `Papers.arxiv_2402_04803.SatisfiesH3`, `Papers.arxiv_2402_04803.IsTrappingRegion`:
  standing `C^1` reduction hypotheses H1–H3 and trapping-region Definition 1.
- `Papers.arxiv_2402_04803.tendstoUniformlyOn_iterate_of_tendstoUniformlyOn`,
  `tendstoUniformlyOn_iterate_of_H1_H3`: Appendix Lemma 1, uniform convergence of iterates on
  compact subsets.
- `Papers.arxiv_2402_04803.iterate_comp_eq_comp_iterate_pred`,
  `Papers.arxiv_2402_04803.isDiscreteHyperbolicPt_iterate_iff_reduced`,
  `Papers.arxiv_2402_04803.isDiscreteAttractingPt_iterate_iff_reduced`,
  `Papers.arxiv_2402_04803.exists_one_lt_norm_iterate_iff_reduced`: `[Sanz08]` periodic-point
  and spectral transfer between `H^[m]` and `(G ∘ T)^[m]`.
- `Papers.arxiv_2402_04803.steinEllipsoid`,
  `Papers.arxiv_2402_04803.theorem1_1a_stein_trapping`,
  `Papers.arxiv_2402_04803.theorem1_1a_nhds`,
  `Papers.arxiv_2402_04803.theorem1_1a_euclidean_ball_counterexample`,
  `Papers.arxiv_2402_04803.theorem1_1b_orbit_capture`,
  `Papers.arxiv_2402_04803.theorem1_2_exists_escape_and_not_stable`,
  `Papers.arxiv_2402_04803.theorem1_2_universal_sphere_counterexample`: Theorem 1
  with sharp Case-1 repairs (Stein-ellipsoid trapping regions and existential sphere escape) and
  explicit counterexamples to the unrepaired Euclidean-ball and universal-sphere statements.
- `Papers.arxiv_2402_04803.nonlinearWitnessG`, `Papers.arxiv_2402_04803.nonlinearWitnessT`,
  `Papers.arxiv_2402_04803.nonlinearWitnessH`, `Papers.arxiv_2402_04803.nonlinearWitnessHk`:
  nonlinear `Fin 2` / `Fin 1` slow-fast system satisfying H1–H3 and Theorem 1(1.a).

## Source correspondence

Corresponds to `ADE2019.tex`, Section 2 (`\label{sec2}`, lines
300–606) and Appendix Lemma 1 (`\label{lema1}`, lines 1805–1846).

## Formalization Notes

1. Theorem 1(1.a) (`ADE2019.tex:429-433`) states that Euclidean closed balls `\bar{B}(X^*, \delta)`
   are trapping regions for `H_k^m`; `theorem1_1a_euclidean_ball_counterexample` refutes this even
   for a nilpotent linear system. `theorem1_1a_stein_trapping` and `theorem1_1a_nhds` prove the
   sharp repair using Stein ellipsoids `steinEllipsoid P X^* \delta` and an arbitrary neighborhood
   basis.
2. Theorem 1(2) (`ADE2019.tex:440-446`) claims instability at *every* point `X` on the sphere
   `\|X - X^*\| = \delta`; `theorem1_2_universal_sphere_counterexample` refutes this whenever
   `q < N`. `theorem1_2_exists_escape_and_not_stable` proves the sharp existential sphere escape
   and instability.
-/

namespace Papers.arxiv_2402_04803

public section
noncomputable section

open Filter
open scoped Topology Matrix

/-! ### 1. Ambient domains, Hypotheses H1–H3, and trapping regions -/

section Hypotheses

/-- Standing complete-model hypotheses (`ADE2019.tex:305-312`) together with Hypothesis H1
(`\label{H1}`, `ADE2019.tex:317-324`): `0 < N`, `ΩN ⊆ ℝ^N` has nonempty interior, `H_k` and `H`
are `C^1` maps `ΩN → ΩN`, and `H_k X → H X` pointwise on `ΩN`. -/
@[expose] def SatisfiesH1 {N : ℕ} (ΩN : Set (EuclideanSpace ℝ (Fin N)))
    (H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  0 < N ∧
    (interior ΩN).Nonempty ∧
    (∀ k, ∀ X ∈ ΩN, H_k k X ∈ ΩN) ∧
    (∀ k, ContDiffOn ℝ 1 (H_k k) ΩN) ∧
    (∀ X ∈ ΩN, H X ∈ ΩN) ∧
    ContDiffOn ℝ 1 H ΩN ∧
    ∀ X ∈ ΩN, Tendsto (fun k ↦ H_k k X) atTop (𝓝 (H X))

/-- Definitional equality for `SatisfiesH1`. -/
theorem satisfiesH1_def {N : ℕ} (ΩN : Set (EuclideanSpace ℝ (Fin N)))
    (H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    SatisfiesH1 ΩN H_k H =
      (0 < N ∧ (interior ΩN).Nonempty ∧ (∀ k, ∀ X ∈ ΩN, H_k k X ∈ ΩN) ∧
        (∀ k, ContDiffOn ℝ 1 (H_k k) ΩN) ∧ (∀ X ∈ ΩN, H X ∈ ΩN) ∧ ContDiffOn ℝ 1 H ΩN ∧
        ∀ X ∈ ΩN, Tendsto (fun k ↦ H_k k X) atTop (𝓝 (H X))) := rfl

/-- Characterization of `SatisfiesH1`. -/
@[simp, grind =]
theorem satisfiesH1_iff {N : ℕ} {ΩN : Set (EuclideanSpace ℝ (Fin N))}
    {H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    SatisfiesH1 ΩN H_k H ↔
      0 < N ∧ (interior ΩN).Nonempty ∧ (∀ k, ∀ X ∈ ΩN, H_k k X ∈ ΩN) ∧
        (∀ k, ContDiffOn ℝ 1 (H_k k) ΩN) ∧ (∀ X ∈ ΩN, H X ∈ ΩN) ∧ ContDiffOn ℝ 1 H ΩN ∧
        ∀ X ∈ ΩN, Tendsto (fun k ↦ H_k k X) atTop (𝓝 (H X)) := Iff.rfl

/-- Hypothesis H2 (`\label{H2}`, `ADE2019.tex:326-335`): there exist `Ωq ⊆ ℝ^q` with `q < N` and
`C^1` maps `G : ΩN → Ωq` and `T : Ωq → ΩN` such that `H = T ∘ G` on `ΩN` (inducing the reduced map
`Hbar := G ∘ T` on `Ωq`). -/
@[expose] def SatisfiesH2 {N q : ℕ} (ΩN : Set (EuclideanSpace ℝ (Fin N)))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ωq : Set (EuclideanSpace ℝ (Fin q)))
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q))
    (T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)) : Prop :=
  q < N ∧ (∀ X ∈ ΩN, G X ∈ Ωq) ∧ (∀ Y ∈ Ωq, T Y ∈ ΩN) ∧
    ContDiffOn ℝ 1 G ΩN ∧ ContDiffOn ℝ 1 T Ωq ∧ ∀ X ∈ ΩN, H X = T (G X)

/-- Definitional equality for `SatisfiesH2`. -/
theorem satisfiesH2_def {N q : ℕ} (ΩN : Set (EuclideanSpace ℝ (Fin N)))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ωq : Set (EuclideanSpace ℝ (Fin q)))
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q))
    (T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)) :
    SatisfiesH2 ΩN H Ωq G T =
      (q < N ∧ (∀ X ∈ ΩN, G X ∈ Ωq) ∧ (∀ Y ∈ Ωq, T Y ∈ ΩN) ∧
        ContDiffOn ℝ 1 G ΩN ∧ ContDiffOn ℝ 1 T Ωq ∧ ∀ X ∈ ΩN, H X = T (G X)) := rfl

/-- Characterization of `SatisfiesH2`. -/
@[simp, grind =]
theorem satisfiesH2_iff {N q : ℕ} {ΩN : Set (EuclideanSpace ℝ (Fin N))}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)} :
    SatisfiesH2 ΩN H Ωq G T ↔
      q < N ∧ (∀ X ∈ ΩN, G X ∈ Ωq) ∧ (∀ Y ∈ Ωq, T Y ∈ ΩN) ∧
        ContDiffOn ℝ 1 G ΩN ∧ ContDiffOn ℝ 1 T Ωq ∧ ∀ X ∈ ΩN, H X = T (G X) := Iff.rfl

/-- Hypothesis H3 (`\label{H3}`, `ADE2019.tex:375-378`): `H_k` converges uniformly to `H` on every
compact subset `K ⊆ ΩN`. -/
@[expose] def SatisfiesH3 {N : ℕ} (ΩN : Set (EuclideanSpace ℝ (Fin N)))
    (H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ K ⊆ ΩN, IsCompact K → TendstoUniformlyOn H_k H atTop K

/-- Definitional equality for `SatisfiesH3`. -/
theorem satisfiesH3_def {N : ℕ} (ΩN : Set (EuclideanSpace ℝ (Fin N)))
    (H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    SatisfiesH3 ΩN H_k H =
      (∀ K ⊆ ΩN, IsCompact K → TendstoUniformlyOn H_k H atTop K) := rfl

/-- Characterization of `SatisfiesH3`. -/
@[simp, grind =]
theorem satisfiesH3_iff {N : ℕ} {ΩN : Set (EuclideanSpace ℝ (Fin N))}
    {H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    SatisfiesH3 ΩN H_k H ↔
      ∀ K ⊆ ΩN, IsCompact K → TendstoUniformlyOn H_k H atTop K := Iff.rfl

/-- Definition 1 (`ADE2019.tex:407-411`): a compact subset `C ⊆ Ω` is a **trapping region** for
`f` if `f '' C ⊆ interior C`. -/
@[expose] def IsTrappingRegion {E : Type*} [TopologicalSpace E] (Ω : Set E) (f : E → E)
    (C : Set E) : Prop :=
  IsCompact C ∧ C ⊆ Ω ∧ f '' C ⊆ interior C

/-- Definitional equality for `IsTrappingRegion`. -/
theorem isTrappingRegion_def {E : Type*} [TopologicalSpace E] (Ω : Set E) (f : E → E)
    (C : Set E) :
    IsTrappingRegion Ω f C = (IsCompact C ∧ C ⊆ Ω ∧ f '' C ⊆ interior C) := rfl

/-- Characterization of `IsTrappingRegion`. -/
@[simp, grind =]
theorem isTrappingRegion_iff {E : Type*} [TopologicalSpace E] {Ω : Set E} {f : E → E}
    {C : Set E} :
    IsTrappingRegion Ω f C ↔ IsCompact C ∧ C ⊆ Ω ∧ f '' C ⊆ interior C := Iff.rfl

private lemma mapsTo_iterate_of_mapsTo {E : Type*} {Ω : Set E} {f : E → E}
    (hf : Set.MapsTo f Ω Ω) (m : ℕ) : Set.MapsTo (f^[m]) Ω Ω := by
  induction m with
  | zero => exact Set.mapsTo_id Ω
  | succ m ih => rw [Function.iterate_succ']; exact hf.comp ih

private lemma continuousOn_iterate_of_continuousOn {E : Type*} [TopologicalSpace E]
    {Ω : Set E} {f : E → E} (hcont : ContinuousOn f Ω) (hmap : Set.MapsTo f Ω Ω) (m : ℕ) :
    ContinuousOn (f^[m]) Ω := by
  induction m with
  | zero => exact continuousOn_id
  | succ m ih => rw [Function.iterate_succ']; exact hcont.comp ih (mapsTo_iterate_of_mapsTo hmap m)

private lemma contDiffOn_iterate_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {f : E → E} (hcd : ContDiffOn ℝ 1 f Ω)
    (hmap : Set.MapsTo f Ω Ω) (m : ℕ) : ContDiffOn ℝ 1 (f^[m]) Ω := by
  induction m with
  | zero => exact contDiffOn_id
  | succ m ih => rw [Function.iterate_succ']; exact hcd.comp ih (mapsTo_iterate_of_mapsTo hmap m)

end Hypotheses

/-! ### 2. Appendix Lemma 1: Uniform convergence of iterates on compact sets -/

section AppendixLemma1

private lemma isCompact_image_union_range_of_tendstoUniformlyOn {E : Type*} [MetricSpace E]
    {Ω : Set E} {F : ℕ → E → E} {f : E → E}
    (hF_cont : ∀ k, ContinuousOn (F k) Ω) (hf_cont : ContinuousOn f Ω)
    {K : Set E} (hK_sub : K ⊆ Ω) (hK : IsCompact K) (hunif : TendstoUniformlyOn F f atTop K) :
    IsCompact (f '' K ∪ ⋃ k : ℕ, F k '' K) := by
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  let C : Set E := f '' K ∪ ⋃ k : ℕ, F k '' K
  let S : ℕ → Set E := fun N ↦ f '' K ∪ ⋃ k ∈ Finset.range N, F k '' K
  have hS_sub : ∀ N, S N ⊆ C := fun N x hx ↦ by
    rcases hx with hx | hx
    · exact Or.inl hx
    · simp only [Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨k, _, hk⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩)
  have hS_compact : ∀ N, IsCompact (S N) := fun N ↦
    (hK.image_of_continuousOn (hf_cont.mono hK_sub)).union
      (Finset.isCompact_biUnion (Finset.range N) fun k _ ↦
        hK.image_of_continuousOn ((hF_cont k).mono hK_sub))
  by_cases hfreq : ∃ N : ℕ, ∃ᶠ n in atTop, u n ∈ S N
  · obtain ⟨N, hN⟩ := hfreq
    obtain ⟨ψ, hψ_mono, huψ⟩ := extraction_of_frequently_atTop hN
    obtain ⟨a, ha, φ, hφ_mono, hlim⟩ := (hS_compact N).isSeqCompact huψ
    exact ⟨a, hS_sub N ha, ψ ∘ φ, hψ_mono.comp hφ_mono, hlim⟩
  · push Not at hfreq
    have hev_not : ∀ N : ℕ, ∀ᶠ n in atTop, u n ∉ S N := hfreq
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hev_not 0)
    have hu_in_union : ∀ m : ℕ, u (n₀ + m) ∈ ⋃ k : ℕ, F k '' K := fun m ↦ by
      have hmem : u (n₀ + m) ∈ C := hu (n₀ + m)
      have hnot : u (n₀ + m) ∉ S 0 := hn₀ (n₀ + m) (Nat.le_add_right n₀ m)
      rcases hmem with hfk | hfk
      · exact False.elim (hnot (Or.inl hfk))
      · exact hfk
    let k : ℕ → ℕ := fun m ↦ (Set.mem_iUnion.mp (hu_in_union m)).choose
    have hk_mem : ∀ m : ℕ, u (n₀ + m) ∈ F (k m) '' K :=
      fun m ↦ (Set.mem_iUnion.mp (hu_in_union m)).choose_spec
    let x : ℕ → E := fun m ↦ (hk_mem m).choose
    have hx_mem : ∀ m : ℕ, x m ∈ K := fun m ↦ (hk_mem m).choose_spec.1
    have hux_eq : ∀ m : ℕ, u (n₀ + m) = F (k m) (x m) :=
      fun m ↦ (hk_mem m).choose_spec.2.symm
    have hk_tendsto : Tendsto k atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hev_not N)
      refine ⟨M, fun m hm ↦ ?_⟩
      by_contra hlt
      have hnot : u (n₀ + m) ∉ S N := hM (n₀ + m) (hm.trans (Nat.le_add_left m n₀))
      have hin : u (n₀ + m) ∈ S N := by
        refine Or.inr ?_
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨k m, not_le.mp hlt, x m, hx_mem m, (hux_eq m).symm⟩
      exact hnot hin
    obtain ⟨xstar, hxstar_mem, φ, hφ_mono, hx_lim⟩ := hK.isSeqCompact hx_mem
    refine ⟨f xstar, Or.inl ⟨xstar, hxstar_mem, rfl⟩, fun m ↦ n₀ + φ m, ?_, ?_⟩
    · exact fun a b hab ↦ Nat.add_lt_add_left (hφ_mono hab) n₀
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M₁, hM₁⟩ :=
        eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε))
      obtain ⟨M₂, hM₂⟩ := tendsto_atTop_atTop.mp (hk_tendsto.comp hφ_mono.tendsto_atTop) M₁
      have hf_cont_at : ContinuousWithinAt f K xstar :=
        (hf_cont xstar (hK_sub hxstar_mem)).mono hK_sub
      obtain ⟨M₃, hM₃⟩ := Metric.tendsto_atTop.mp
        (hf_cont_at.tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hx_lim, Eventually.of_forall fun m ↦ hx_mem (φ m)⟩))
        (ε / 2) (half_pos hε)
      refine ⟨max M₂ M₃, fun m hm ↦ ?_⟩
      have h1 : dist (F (k (φ m)) (x (φ m))) (f (x (φ m))) < ε / 2 := by
        rw [dist_comm]
        exact hM₁ (k (φ m)) (hM₂ m ((le_max_left M₂ M₃).trans hm)) (x (φ m)) (hx_mem (φ m))
      have h2 : dist (f (x (φ m))) (f xstar) < ε / 2 :=
        hM₃ m ((le_max_right M₂ M₃).trans hm)
      calc dist (u (n₀ + φ m)) (f xstar)
          = dist (F (k (φ m)) (x (φ m))) (f xstar) := by rw [hux_eq (φ m)]
        _ ≤ dist (F (k (φ m)) (x (φ m))) (f (x (φ m))) + dist (f (x (φ m))) (f xstar) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε

/-- **Appendix Lemma 1 (`\label{lema1}`, `ADE2019.tex:1805-1846`)**: if `H_k` and `H` are
continuous on `Ω` mapping `Ω → Ω` and `H_k → H` uniformly on every compact `K ⊆ Ω`, then for
every `m : ℕ` and every compact `K ⊆ Ω`, `(H_k ·)^[m] → H^[m]` uniformly on `K`. -/
theorem tendstoUniformlyOn_iterate_of_tendstoUniformlyOn {E : Type*} [MetricSpace E]
    {Ω : Set E} {H_k : ℕ → E → E} {H : E → E}
    (hHk_map : ∀ k, Set.MapsTo (H_k k) Ω Ω) (hHk_cont : ∀ k, ContinuousOn (H_k k) Ω)
    (hH_map : Set.MapsTo H Ω Ω) (hH_cont : ContinuousOn H Ω)
    (hunif : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn H_k H atTop K)
    (m : ℕ) {K : Set E} (hK_sub : K ⊆ Ω) (hK : IsCompact K) :
    TendstoUniformlyOn (fun k x ↦ (H_k k)^[m] x) (H^[m]) atTop K := by
  induction m generalizing K with
  | zero =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  | succ m ih =>
    let C : Set E := H '' K ∪ ⋃ k : ℕ, H_k k '' K
    have hC_sub : C ⊆ Ω := by
      rintro z (⟨x, hx, rfl⟩ | hz)
      · exact hH_map (hK_sub hx)
      · obtain ⟨k, x, hx, rfl⟩ := Set.mem_iUnion.mp hz
        exact hHk_map k (hK_sub hx)
    have hC_compact : IsCompact C :=
      isCompact_image_union_range_of_tendstoUniformlyOn hHk_cont hH_cont hK_sub hK
        (hunif K hK_sub hK)
    have hunif_C : TendstoUniformlyOn (fun k z ↦ (H_k k)^[m] z) (H^[m]) atTop C :=
      ih hC_sub hC_compact
    have hHm_unif : UniformContinuousOn (H^[m]) C :=
      hC_compact.uniformContinuousOn_of_continuous
        ((continuousOn_iterate_of_continuousOn hH_cont hH_map m).mono hC_sub)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hHm_unif (ε / 2) (half_pos hε)
    have hev1 := (Metric.tendstoUniformlyOn_iff.mp (hunif K hK_sub hK)) δ hδ
    have hev2 := (Metric.tendstoUniformlyOn_iff.mp hunif_C) (ε / 2) (half_pos hε)
    filter_upwards [hev1, hev2] with k hk1 hk2 x hx
    have hHx_mem : H x ∈ C := Or.inl ⟨x, hx, rfl⟩
    have hHkx_mem : H_k k x ∈ C := Or.inr (Set.mem_iUnion.mpr ⟨k, x, hx, rfl⟩)
    have hdist_x : dist (H_k k x) (H x) < δ := by rw [dist_comm]; exact hk1 x hx
    have h1 : dist (H^[m] (H x)) (H^[m] (H_k k x)) < ε / 2 :=
      hδ_bound (H x) hHx_mem (H_k k x) hHkx_mem (by rw [dist_comm]; exact hdist_x)
    have h2 : dist (H^[m] (H_k k x)) ((H_k k)^[m] (H_k k x)) < ε / 2 := hk2 (H_k k x) hHkx_mem
    calc dist (H^[m + 1] x) ((H_k k)^[m + 1] x)
        = dist (H^[m] (H x)) ((H_k k)^[m] (H_k k x)) := by
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      _ ≤ dist (H^[m] (H x)) (H^[m] (H_k k x)) +
            dist (H^[m] (H_k k x)) ((H_k k)^[m] (H_k k x)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- Appendix Lemma 1 specialized to Hypotheses H1 and H3. -/
theorem tendstoUniformlyOn_iterate_of_H1_H3 {N : ℕ} {ΩN : Set (EuclideanSpace ℝ (Fin N))}
    {H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hH1 : SatisfiesH1 ΩN H_k H) (hH3 : SatisfiesH3 ΩN H_k H)
    (m : ℕ) {K : Set (EuclideanSpace ℝ (Fin N))} (hK_sub : K ⊆ ΩN) (hK : IsCompact K) :
    TendstoUniformlyOn (fun k x ↦ (H_k k)^[m] x) (H^[m]) atTop K :=
  tendstoUniformlyOn_iterate_of_tendstoUniformlyOn
    (fun k _ hx ↦ hH1.2.2.1 k _ hx) (fun k ↦ (hH1.2.2.2.1 k).continuousOn)
    (fun _ hx ↦ hH1.2.2.2.2.1 _ hx) hH1.2.2.2.2.2.1.continuousOn hH3 m hK_sub hK

end AppendixLemma1

/-! ### 3. Periodic and spectral transfer (`[Sanz08]`, `ADE2019.tex:450-458, 511`) -/

section Sanz08Transfer

/-- Proposition 3.3 of `[Sanz08]` (`ADE2019.tex:511`): for `1 ≤ m` and `x ∈ ΩN`,
`H^[m] x = T ((G ∘ T)^[m - 1] (G x))`. -/
theorem iterate_comp_eq_comp_iterate_pred {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    (hG_map : ∀ X ∈ ΩN, G X ∈ Ωq) (hT_map : ∀ Y ∈ Ωq, T Y ∈ ΩN)
    (hH_eq : ∀ X ∈ ΩN, H X = T (G X)) (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ΩN) :
    H^[m] x = T ((G ∘ T)^[m - 1] (G x)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n generalizing x with
  | zero => simpa using hH_eq x hx
  | succ n ih =>
    rw [Nat.add_assoc, Function.iterate_succ_apply, hH_eq x hx]
    have hx' : T (G x) ∈ ΩN := hT_map (G x) (hG_map x hx)
    rw [ih hx']
    simp [Function.iterate_succ_apply]

/-- Periodic-orbit correspondence (`ADE2019.tex:450-453`): if `Ystar ∈ Ωq` is `m`-periodic for
`G ∘ T` (`1 ≤ m`), then `Xstar := T Ystar ∈ ΩN` is `m`-periodic for `H`. -/
theorem isFixedPt_iterate_of_reduced {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    (hH2 : SatisfiesH2 ΩN H Ωq G T) (hm : 1 ≤ m)
    {Ystar : EuclideanSpace ℝ (Fin q)} (hY : Ystar ∈ Ωq)
    (hfix : Function.IsFixedPt ((G ∘ T)^[m]) Ystar) :
    Function.IsFixedPt (H^[m]) (T Ystar) := by
  have hX : T Ystar ∈ ΩN := hH2.2.2.1 Ystar hY
  rw [Function.IsFixedPt,
    iterate_comp_eq_comp_iterate_pred hH2.2.1 hH2.2.2.1 hH2.2.2.2.2.2 hm hX]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hfix' : (G ∘ T)^[n] (G (T Ystar)) = Ystar := by
    simpa [Function.iterate_succ_apply] using hfix.eq
  simpa [Nat.add_sub_cancel] using congrArg T hfix'

private lemma hasFDerivAt_iterate_and_reduced_factor {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    (hH2 : SatisfiesH2 ΩN H Ωq G T) (hm : 1 ≤ m)
    {Ystar : EuclideanSpace ℝ (Fin q)} (hY_int : Ystar ∈ interior Ωq)
    (hfix : Function.IsFixedPt ((G ∘ T)^[m]) Ystar) (hX_int : T Ystar ∈ interior ΩN) :
    let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q) := fun x ↦ (G ∘ T)^[m - 1] (G x)
    DifferentiableAt ℝ (H^[m]) (T Ystar) ∧
      DifferentiableAt ℝ ((G ∘ T)^[m]) Ystar ∧
      fderiv ℝ (H^[m]) (T Ystar) = (fderiv ℝ T Ystar).comp (fderiv ℝ V (T Ystar)) ∧
      fderiv ℝ ((G ∘ T)^[m]) Ystar = (fderiv ℝ V (T Ystar)).comp (fderiv ℝ T Ystar) := by
  intro V
  have hG_map : Set.MapsTo G ΩN Ωq := hH2.2.1
  have hT_map : Set.MapsTo T Ωq ΩN := hH2.2.2.1
  have hHbar_map : Set.MapsTo (G ∘ T) Ωq Ωq := hG_map.comp hT_map
  have hHbar_cd : ContDiffOn ℝ 1 (G ∘ T) Ωq := hH2.2.2.2.1.comp hH2.2.2.2.2.1 hT_map
  have hV_cd : ContDiffOn ℝ 1 V ΩN :=
    (contDiffOn_iterate_of_contDiffOn hHbar_cd hHbar_map (m - 1)).comp hH2.2.2.2.1 hG_map
  have hV_at : ContDiffAt ℝ 1 V (T Ystar) := hV_cd.contDiffAt (mem_interior_iff_mem_nhds.mp hX_int)
  have hT_at : ContDiffAt ℝ 1 T Ystar :=
    hH2.2.2.2.2.1.contDiffAt (mem_interior_iff_mem_nhds.mp hY_int)
  have hV_diff : DifferentiableAt ℝ V (T Ystar) := hV_at.differentiableAt one_ne_zero
  have hT_diff : DifferentiableAt ℝ T Ystar := hT_at.differentiableAt one_ne_zero
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hV_val : V (T Ystar) = Ystar := by
    have heq := hfix.eq
    rw [Function.iterate_succ_apply] at heq
    simpa [V, Nat.add_sub_cancel] using heq
  have hTV_fderiv :
      HasFDerivAt (T ∘ V) ((fderiv ℝ T Ystar).comp (fderiv ℝ V (T Ystar))) (T Ystar) := by
    have hT' : HasFDerivAt T (fderiv ℝ T Ystar) (V (T Ystar)) := by
      rw [hV_val]; exact hT_diff.hasFDerivAt
    exact hT'.comp (T Ystar) hV_diff.hasFDerivAt
  have hVT_fderiv :
      HasFDerivAt (V ∘ T) ((fderiv ℝ V (T Ystar)).comp (fderiv ℝ T Ystar)) Ystar :=
    hV_diff.hasFDerivAt.comp Ystar hT_diff.hasFDerivAt
  have hHm_ev : H^[n + 1] =ᶠ[𝓝 (T Ystar)] T ∘ V := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hX_int] with x hx
    exact iterate_comp_eq_comp_iterate_pred hH2.2.1 hH2.2.2.1 hH2.2.2.2.2.2 hm hx
  have hHm_fderiv :
      HasFDerivAt (H^[n + 1]) ((fderiv ℝ T Ystar).comp (fderiv ℝ V (T Ystar))) (T Ystar) :=
    hTV_fderiv.congr_of_eventuallyEq hHm_ev
  have hHbar_eq : (G ∘ T)^[n + 1] = V ∘ T := by
    ext y
    simp [V, Function.iterate_succ_apply]
  have hHbar_fderiv :
      HasFDerivAt ((G ∘ T)^[n + 1]) ((fderiv ℝ V (T Ystar)).comp (fderiv ℝ T Ystar)) Ystar := by
    rw [hHbar_eq]; exact hVT_fderiv
  exact ⟨hHm_fderiv.differentiableAt, hHbar_fderiv.differentiableAt,
    hHm_fderiv.fderiv, hHbar_fderiv.fderiv⟩

/-- `[Sanz08]` hyperbolicity transfer (`ADE2019.tex:454-457`): `T Ystar` is a discrete-time
hyperbolic fixed point of `H^[m]` if and only if `Ystar` is for `(G ∘ T)^[m]`. -/
theorem isDiscreteHyperbolicPt_iterate_iff_reduced {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    (hH2 : SatisfiesH2 ΩN H Ωq G T) (hm : 1 ≤ m)
    {Ystar : EuclideanSpace ℝ (Fin q)} (hY_int : Ystar ∈ interior Ωq)
    (hfix : Function.IsFixedPt ((G ∘ T)^[m]) Ystar) (hX_int : T Ystar ∈ interior ΩN) :
    Dynamics.IsDiscreteHyperbolicPt (H^[m]) (T Ystar) ↔
      Dynamics.IsDiscreteHyperbolicPt ((G ∘ T)^[m]) Ystar := by
  obtain ⟨hHm_diff, hHbar_diff, hf_Hm, hf_Hbar⟩ :=
    hasFDerivAt_iterate_and_reduced_factor hH2 hm hY_int hfix hX_int
  have hfix_X : Function.IsFixedPt (H^[m]) (T Ystar) :=
    isFixedPt_iterate_of_reduced hH2 hm (interior_subset hY_int) hfix
  simp only [Dynamics.isDiscreteHyperbolicPt_iff, hfix_X, hfix, hHm_diff, hHbar_diff, true_and,
    hf_Hm, hf_Hbar]
  exact Dynamics.isDiscreteHyperbolic_comp_iff
    (fderiv ℝ T Ystar).toLinearMap (fderiv ℝ (fun x ↦ (G ∘ T)^[m - 1] (G x)) (T Ystar)).toLinearMap

/-- `[Sanz08]` spectral attraction transfer (`ADE2019.tex:454-457`): `T Ystar` is a discrete-time
attracting fixed point of `H^[m]` if and only if `Ystar` is for `(G ∘ T)^[m]`. -/
theorem isDiscreteAttractingPt_iterate_iff_reduced {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    (hH2 : SatisfiesH2 ΩN H Ωq G T) (hm : 1 ≤ m)
    {Ystar : EuclideanSpace ℝ (Fin q)} (hY_int : Ystar ∈ interior Ωq)
    (hfix : Function.IsFixedPt ((G ∘ T)^[m]) Ystar) (hX_int : T Ystar ∈ interior ΩN) :
    Dynamics.IsDiscreteAttractingPt (H^[m]) (T Ystar) ↔
      Dynamics.IsDiscreteAttractingPt ((G ∘ T)^[m]) Ystar := by
  obtain ⟨hHm_diff, hHbar_diff, hf_Hm, hf_Hbar⟩ :=
    hasFDerivAt_iterate_and_reduced_factor hH2 hm hY_int hfix hX_int
  have hfix_X : Function.IsFixedPt (H^[m]) (T Ystar) :=
    isFixedPt_iterate_of_reduced hH2 hm (interior_subset hY_int) hfix
  simp only [Dynamics.isDiscreteAttractingPt_iff, hfix_X, hfix, hHm_diff, hHbar_diff, true_and,
    hf_Hm, hf_Hbar]
  exact Dynamics.isDiscreteAttracting_comp_iff
    (fderiv ℝ T Ystar).toLinearMap (fderiv ℝ (fun x ↦ (G ∘ T)^[m - 1] (G x)) (T Ystar)).toLinearMap

/-- `[Sanz08]` unstable-eigenvalue transfer (`ADE2019.tex:453-457`): `DH^[m](T Ystar)` has a
complexified eigenvalue of modulus `> 1` if and only if `D(G ∘ T)^[m](Ystar)` does. -/
theorem exists_one_lt_norm_iterate_iff_reduced {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    (hH2 : SatisfiesH2 ΩN H Ωq G T) (hm : 1 ≤ m)
    {Ystar : EuclideanSpace ℝ (Fin q)} (hY_int : Ystar ∈ interior Ωq)
    (hfix : Function.IsFixedPt ((G ∘ T)^[m]) Ystar) (hX_int : T Ystar ∈ interior ΩN) :
    (∃ z ∈ Dynamics.complexifiedSpectrum (fderiv ℝ (H^[m]) (T Ystar)).toLinearMap, 1 < ‖z‖) ↔
      ∃ z ∈ Dynamics.complexifiedSpectrum (fderiv ℝ ((G ∘ T)^[m]) Ystar).toLinearMap,
        1 < ‖z‖ := by
  obtain ⟨_, _, hf_Hm, hf_Hbar⟩ :=
    hasFDerivAt_iterate_and_reduced_factor hH2 hm hY_int hfix hX_int
  rw [hf_Hm, hf_Hbar]
  exact Dynamics.exists_one_lt_norm_complexifiedSpectrum_comp_iff
    (fderiv ℝ T Ystar).toLinearMap (fderiv ℝ (fun x ↦ (G ∘ T)^[m - 1] (G x)) (T Ystar)).toLinearMap

end Sanz08Transfer

/-! ### 4. Stein ellipsoids, Theorem 1, repairs, and counterexamples -/

section Theorem1

/-- Closed Stein ellipsoid `{x | Matrix.steinInnerNorm P (e (x - x₀)) ≤ δ}` in
`EuclideanSpace ℝ (Fin N)`, where `e := EuclideanSpace.equiv (Fin N) ℝ`. -/
@[expose] def steinEllipsoid {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | Matrix.steinInnerNorm P (EuclideanSpace.equiv (Fin N) ℝ (x - x₀)) ≤ δ}

/-- Definitional equality for `steinEllipsoid`. -/
theorem steinEllipsoid_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (δ : ℝ) :
    steinEllipsoid P x₀ δ =
      {x | Matrix.steinInnerNorm P (EuclideanSpace.equiv (Fin N) ℝ (x - x₀)) ≤ δ} := rfl

/-- Membership characterization for `steinEllipsoid`. -/
@[simp, grind =]
theorem mem_steinEllipsoid {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin N)} {δ : ℝ} :
    x ∈ steinEllipsoid P x₀ δ ↔
      Matrix.steinInnerNorm P (EuclideanSpace.equiv (Fin N) ℝ (x - x₀)) ≤ δ := Iff.rfl

private lemma steinEllipsoid_eq_image_steinInnerClosedBall {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) (δ : ℝ) :
    steinEllipsoid P x₀ δ =
      (EuclideanSpace.equiv (Fin N) ℝ).symm ''
        Matrix.steinInnerClosedBall P (EuclideanSpace.equiv (Fin N) ℝ x₀) δ := by
  let e := EuclideanSpace.equiv (Fin N) ℝ
  ext x
  constructor
  · intro hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    rw [Matrix.mem_steinInnerClosedBall, ← map_sub]
    exact hx
  · rintro ⟨v, hv, rfl⟩
    rw [mem_steinEllipsoid, map_sub, e.apply_symm_apply]
    exact Matrix.mem_steinInnerClosedBall.mp hv

/-- Compactness of `steinEllipsoid P x₀ δ` for positive-definite `P`. -/
theorem isCompact_steinEllipsoid {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin N)) (δ : ℝ) : IsCompact (steinEllipsoid P x₀ δ) := by
  rw [steinEllipsoid_eq_image_steinInnerClosedBall]
  exact (Matrix.isCompact_steinInnerClosedBall hP _ δ).image
    (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous

/-- Convexity of `steinEllipsoid P x₀ δ` for positive-definite `P`. -/
theorem convex_steinEllipsoid {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin N)) (δ : ℝ) : Convex ℝ (steinEllipsoid P x₀ δ) := by
  rw [steinEllipsoid_eq_image_steinInnerClosedBall]
  exact (Matrix.convex_steinInnerClosedBall hP.posSemidef _ δ).linear_image
    ((EuclideanSpace.equiv (Fin N) ℝ).symm.toLinearEquiv.toLinearMap)

/-- Nonemptiness of `steinEllipsoid P x₀ δ` when `0 ≤ δ`. -/
theorem nonempty_steinEllipsoid {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (steinEllipsoid P x₀ δ).Nonempty :=
  ⟨x₀, by simpa [mem_steinEllipsoid] using hδ⟩

/-- Interior characterization of `steinEllipsoid P x₀ δ` for `0 < δ`. -/
theorem interior_steinEllipsoid {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) {δ : ℝ} (hδ : 0 < δ) :
    interior (steinEllipsoid P x₀ δ) =
      {x | Matrix.steinInnerNorm P (EuclideanSpace.equiv (Fin N) ℝ (x - x₀)) < δ} := by
  let e := EuclideanSpace.equiv (Fin N) ℝ
  have himg : e.symm '' Matrix.steinInnerClosedBall P (e x₀) δ =
      e.symm.toHomeomorph '' Matrix.steinInnerClosedBall P (e x₀) δ := rfl
  rw [steinEllipsoid_eq_image_steinInnerClosedBall, himg,
    ← e.symm.toHomeomorph.image_interior, Matrix.interior_steinInnerClosedBall P (e x₀) hδ]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    change Matrix.steinInnerNorm P (e (e.symm v - x₀)) < δ
    rw [map_sub, e.apply_symm_apply]
    exact Matrix.mem_steinInnerBall.mp hv
  · intro hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    rw [Matrix.mem_steinInnerBall, ← map_sub]
    exact hx

private lemma exists_steinInnerNorm_equiv_euclideanSpace {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ z : EuclideanSpace ℝ (Fin N),
      c₁ * ‖z‖ ≤ Matrix.steinInnerNorm P (EuclideanSpace.equiv (Fin N) ℝ z) ∧
        Matrix.steinInnerNorm P (EuclideanSpace.equiv (Fin N) ℝ z) ≤ c₂ * ‖z‖ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := Matrix.exists_steinInnerNorm_equiv_euclidean hP
  refine ⟨c₁, hc₁, c₂, hc₂, fun z ↦ ?_⟩
  have hz : WithLp.toLp 2 (EuclideanSpace.equiv (Fin N) ℝ z) = z :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm_apply_apply z
  simpa [hz] using h (EuclideanSpace.equiv (Fin N) ℝ z)

private lemma satisfiesH1_H2_H3_of_const_clm {N q : ℕ} (hN : 0 < N) (hq : q < N)
    (G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (T : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    SatisfiesH1 Set.univ (fun _ ↦ T ∘ G) (T ∘ G) ∧
      SatisfiesH2 Set.univ (T ∘ G) Set.univ G T ∧
      SatisfiesH3 Set.univ (fun _ ↦ T ∘ G) (T ∘ G) := by
  have hG_cd : ContDiffOn ℝ 1 G Set.univ := G.contDiff.contDiffOn
  have hT_cd : ContDiffOn ℝ 1 T Set.univ := T.contDiff.contDiffOn
  have hH_cd : ContDiffOn ℝ 1 (T ∘ G) Set.univ := (T.comp G).contDiff.contDiffOn
  refine ⟨⟨hN, ⟨0, by simp⟩, fun _ _ _ ↦ trivial, fun _ ↦ hH_cd, fun _ _ ↦ trivial,
      hH_cd, fun _ _ ↦ tendsto_const_nhds⟩,
    ⟨hq, fun _ _ ↦ trivial, fun _ _ ↦ trivial, hG_cd, hT_cd, fun _ _ ↦ rfl⟩,
    fun K _ _ ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private lemma complexifiedSpectrum_smul_id_fin1 (c : ℝ) :
    Dynamics.complexifiedSpectrum
        ((c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).toLinearMap) =
      {(c : ℂ)} := by
  let e₁ := EuclideanSpace.equiv (Fin 1) ℝ
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ : Fin 1 ↦ c)
  have hconj : Matrix.toLin' A = e₁.toLinearEquiv.conj L.toLinearMap := by
    ext v i
    simp [A, L, e₁, Matrix.mulVec_diagonal, LinearEquiv.conj_apply]
  have hspec :
      Dynamics.complexifiedSpectrum L.toLinearMap =
        Dynamics.complexifiedSpectrum (Matrix.toLin' A) := by
    ext z
    rw [hconj]
    simp only [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, LinearEquiv.charpoly_conj]
  ext z
  rw [hspec, Dynamics.mem_complexifiedSpectrum_toLin'_diagonal_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by subst h; rfl, fun h ↦ ⟨0, by subst h; rfl⟩⟩

private lemma norm_basis1_fin2 {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else δ)‖ = δ := by
  have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else δ)‖ ^ 2 = δ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else δ))]

/-- **Theorem 1(1.a) — sharp Case-1 repair via Stein ellipsoids** (`\label{th1}`,
`ADE2019.tex:429-433`): under H1–H3, if `1 ≤ m` and `Ystar ∈ interior Ωq` is hyperbolic and
locally asymptotically stable for `(G ∘ T)^[m]` with `Xstar := T Ystar ∈ interior ΩN`, then there
exist a positive-definite Stein matrix `P` and `δ₀ > 0` such that every Stein ellipsoid
`steinEllipsoid P Xstar δ` (`0 < δ < δ₀`) lies in `ΩN` and, for `k ≥ k_δ`, is a trapping region
for `(H_k k)^[m]` containing a fixed point `X_k` in its interior. -/
theorem theorem1_1a_stein_trapping {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    {Ystar : EuclideanSpace ℝ (Fin q)}
    (hH1 : SatisfiesH1 ΩN H_k H) (hH2 : SatisfiesH2 ΩN H Ωq G T) (hH3 : SatisfiesH3 ΩN H_k H)
    (hm : 1 ≤ m) (hY_int : Ystar ∈ interior Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((G ∘ T)^[m]) Ystar)
    (hY_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable ((G ∘ T)^[m]) Ystar)
    (hX_int : T Ystar ∈ interior ΩN) :
    ∃ P : Matrix (Fin N) (Fin N) ℝ, P.PosDef ∧
      ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        steinEllipsoid P (T Ystar) δ ⊆ ΩN ∧
        ∃ k_δ : ℕ, ∀ k ≥ k_δ,
          IsTrappingRegion ΩN ((H_k k)^[m]) (steinEllipsoid P (T Ystar) δ) ∧
          ∃ X_k ∈ interior (steinEllipsoid P (T Ystar) δ),
            Function.IsFixedPt ((H_k k)^[m]) X_k := by
  let Xstar := T Ystar
  have hY_attr : Dynamics.IsDiscreteAttractingPt ((G ∘ T)^[m]) Ystar :=
    ⟨hY_hyp.isFixedPt, hY_hyp.differentiableAt,
      (Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_isDiscreteAttracting_of_hyperbolic
        hY_hyp).mp hY_las⟩
  have hX_attr : Dynamics.IsDiscreteAttractingPt (H^[m]) Xstar :=
    (isDiscreteAttractingPt_iterate_iff_reduced hH2 hm hY_int hY_hyp.isFixedPt hX_int).mpr hY_attr
  let e := EuclideanSpace.equiv (Fin N) ℝ
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := fderiv ℝ (H^[m]) Xstar
  let Lfin : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap)
  let A : Matrix (Fin N) (Fin N) ℝ := LinearMap.toMatrix' Lfin.toLinearMap
  have hA_conj : Matrix.toLin' A = e.toLinearEquiv.conj L.toLinearMap := by
    dsimp only [A]
    rw [Matrix.toLin'_toMatrix']
    ext v i
    simp [Lfin, LinearEquiv.conj_apply]
  have hA_spec :
      Dynamics.complexifiedSpectrum (Matrix.toLin' A) =
        Dynamics.complexifiedSpectrum L.toLinearMap := by
    ext z
    rw [hA_conj]
    simp only [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, LinearEquiv.charpoly_conj]
  have hA_attr : Dynamics.IsDiscreteAttracting (Matrix.toLin' A) := by
    rw [Dynamics.isDiscreteAttracting_iff, hA_spec]
    exact hX_attr.isDiscreteAttracting
  have hA_schur : A.IsSchurStable :=
    (Dynamics.isDiscreteAttracting_toLin'_iff_isSchurStable A).mp hA_attr
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.steinSeries A 1
  have hP_posDef : P.PosDef := hA_schur.posDef_steinSeries Matrix.PosDef.one
  obtain ⟨θ, hθ_mem, hθ_contr⟩ := hA_schur.exists_steinInnerNorm_contraction
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hequiv_E⟩ :=
    exists_steinInnerNorm_equiv_euclideanSpace hP_posDef
  have hL_contr : ∀ z : EuclideanSpace ℝ (Fin N),
      Matrix.steinInnerNorm P (e (L z)) ≤ θ * Matrix.steinInnerNorm P (e z) := fun z ↦ by
    have hAe : A *ᵥ (e z) = e (L z) := by
      change Matrix.toLin' A (e z) = e (L z)
      rw [hA_conj]
      simp [LinearEquiv.conj_apply]
    rw [← hAe]
    exact hθ_contr (e z)
  let γ : ℝ := (1 + θ) / 2
  have hγ_gt_θ : θ < γ := by dsimp only [γ]; linarith [hθ_mem.2]
  have hγ_lt_one : γ < 1 := by dsimp only [γ]; linarith [hθ_mem.2]
  let η : ℝ := (γ - θ) * c₁ / c₂
  have hη_pos : 0 < η := div_pos (mul_pos (by linarith) hc₁_pos) hc₂_pos
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.eventually_nhds_iff.mp (hX_attr.differentiableAt.hasFDerivAt.isLittleO.bound hη_pos)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX_int)
  let δ₀ : ℝ := c₁ * min r₁ r₂
  refine ⟨P, hP_posDef, δ₀, mul_pos hc₁_pos (lt_min hr₁_pos hr₂_pos), fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  let C : Set (EuclideanSpace ℝ (Fin N)) := steinEllipsoid P Xstar δ
  have hC_sub_r12 : ∀ X ∈ C, ‖X - Xstar‖ < min r₁ r₂ := fun X hX ↦ by
    have h3 : c₁ * ‖X - Xstar‖ < c₁ * min r₁ r₂ :=
      ((hequiv_E (X - Xstar)).1.trans (mem_steinEllipsoid.mp hX)).trans_lt hδ.2
    exact (mul_lt_mul_iff_right₀ hc₁_pos).mp h3
  have hC_sub_ΩN : C ⊆ ΩN := fun X hX ↦ hr₂ (by
    rw [Metric.mem_ball, dist_eq_norm]; exact (hC_sub_r12 X hX).trans_le (min_le_right r₁ r₂))
  have hHm_bound : ∀ X ∈ C, Matrix.steinInnerNorm P (e (H^[m] X - Xstar)) ≤ γ * δ := fun X hX ↦ by
    have hdist : dist X Xstar < r₁ := by
      rw [dist_eq_norm]; exact (hC_sub_r12 X hX).trans_le (min_le_left r₁ r₂)
    have hrem' : ‖H^[m] X - Xstar - L (X - Xstar)‖ ≤ η * ‖X - Xstar‖ := by
      simpa only [hX_attr.isFixedPt.eq] using hr₁ hdist
    have hdecomp : e (H^[m] X - Xstar) =
        e (L (X - Xstar)) + e (H^[m] X - Xstar - L (X - Xstar)) := by
      rw [← map_add]; congr 1; abel
    have htri : Matrix.steinInnerNorm P (e (H^[m] X - Xstar)) ≤
        Matrix.steinInnerNorm P (e (L (X - Xstar))) +
          Matrix.steinInnerNorm P (e (H^[m] X - Xstar - L (X - Xstar))) := by
      rw [hdecomp]; exact Matrix.steinInnerNorm_add_le hP_posDef.posSemidef _ _
    have h1 := hL_contr (X - Xstar)
    have h2 : Matrix.steinInnerNorm P (e (H^[m] X - Xstar - L (X - Xstar))) ≤
        (γ - θ) * Matrix.steinInnerNorm P (e (X - Xstar)) := by
      calc Matrix.steinInnerNorm P (e (H^[m] X - Xstar - L (X - Xstar)))
          ≤ c₂ * ‖H^[m] X - Xstar - L (X - Xstar)‖ := (hequiv_E _).2
        _ ≤ c₂ * (η * ‖X - Xstar‖) := mul_le_mul_of_nonneg_left hrem' hc₂_pos.le
        _ = (γ - θ) * (c₁ * ‖X - Xstar‖) := by dsimp only [η]; field_simp [hc₂_pos.ne']
        _ ≤ (γ - θ) * Matrix.steinInnerNorm P (e (X - Xstar)) :=
            mul_le_mul_of_nonneg_left (hequiv_E (X - Xstar)).1 (by linarith)
    have hsum : Matrix.steinInnerNorm P (e (H^[m] X - Xstar)) ≤
        γ * Matrix.steinInnerNorm P (e (X - Xstar)) := by linarith
    exact hsum.trans (mul_le_mul_of_nonneg_left (mem_steinEllipsoid.mp hX)
      (by linarith [hθ_mem.1]))
  have hC_compact : IsCompact C := isCompact_steinEllipsoid hP_posDef Xstar δ
  have hunif_C := tendstoUniformlyOn_iterate_of_H1_H3 hH1 hH3 m hC_sub_ΩN hC_compact
  let ε : ℝ := (1 - γ) * δ / c₂
  obtain ⟨k_δ, hk_δ⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif_C) ε
    (div_pos (mul_pos (by linarith) hδ_pos) hc₂_pos))
  refine ⟨hC_sub_ΩN, k_δ, fun k hk ↦ ?_⟩
  have himg_sub : (H_k k)^[m] '' C ⊆ interior C := by
    rintro _ ⟨X, hX, rfl⟩
    rw [interior_steinEllipsoid P Xstar hδ_pos, Set.mem_ofPred_eq]
    have hdecomp : e ((H_k k)^[m] X - Xstar) =
        e (H^[m] X - Xstar) + e ((H_k k)^[m] X - H^[m] X) := by
      rw [← map_add]; congr 1; abel
    have htri : Matrix.steinInnerNorm P (e ((H_k k)^[m] X - Xstar)) ≤
        Matrix.steinInnerNorm P (e (H^[m] X - Xstar)) +
          Matrix.steinInnerNorm P (e ((H_k k)^[m] X - H^[m] X)) := by
      rw [hdecomp]; exact Matrix.steinInnerNorm_add_le hP_posDef.posSemidef _ _
    have hdiff_lt : Matrix.steinInnerNorm P (e ((H_k k)^[m] X - H^[m] X)) < (1 - γ) * δ := by
      have hdist : ‖(H_k k)^[m] X - H^[m] X‖ < ε := by
        simpa only [dist_eq_norm, norm_sub_rev] using hk_δ k hk X hX
      calc Matrix.steinInnerNorm P (e ((H_k k)^[m] X - H^[m] X))
          ≤ c₂ * ‖(H_k k)^[m] X - H^[m] X‖ := (hequiv_E _).2
        _ < c₂ * ε := mul_lt_mul_of_pos_left hdist hc₂_pos
        _ = (1 - γ) * δ := by dsimp only [ε]; field_simp [hc₂_pos.ne']
    linarith [hHm_bound X hX]
  have hcont_C : ContinuousOn ((H_k k)^[m]) C :=
    (continuousOn_iterate_of_continuousOn (hH1.2.2.2.1 k).continuousOn
      (fun _ hx ↦ hH1.2.2.1 k _ hx) m).mono hC_sub_ΩN
  have hmaps_C : Set.MapsTo ((H_k k)^[m]) C C :=
    fun X hX ↦ interior_subset (himg_sub ⟨X, hX, rfl⟩)
  obtain ⟨X_k, hXk_mem, hXk_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    hC_compact (convex_steinEllipsoid hP_posDef Xstar δ)
    (nonempty_steinEllipsoid P Xstar hδ_pos.le) hcont_C hmaps_C
  have hXk_int : X_k ∈ interior C := by
    rw [← hXk_fix.eq]
    exact himg_sub ⟨X_k, hXk_mem, rfl⟩
  exact ⟨⟨hC_compact, hC_sub_ΩN, himg_sub⟩, X_k, hXk_int, hXk_fix⟩

/-- **Neighborhood corollary to Theorem 1(1.a)** (`ADE2019.tex:397-401`): for every neighborhood
`U ∈ 𝓝 (T Ystar)`, there exist a compact convex trapping region `C ⊆ U` containing `T Ystar` in
its interior and `k_U : ℕ` such that for all `k ≥ k_U`, `C` is a trapping region for `(H_k k)^[m]`
and contains a fixed point in `interior C`. -/
theorem theorem1_1a_nhds {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    {Ystar : EuclideanSpace ℝ (Fin q)}
    (hH1 : SatisfiesH1 ΩN H_k H) (hH2 : SatisfiesH2 ΩN H Ωq G T) (hH3 : SatisfiesH3 ΩN H_k H)
    (hm : 1 ≤ m) (hY_int : Ystar ∈ interior Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((G ∘ T)^[m]) Ystar)
    (hY_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable ((G ∘ T)^[m]) Ystar)
    (hX_int : T Ystar ∈ interior ΩN)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_nhds : U ∈ 𝓝 (T Ystar)) :
    ∃ C : Set (EuclideanSpace ℝ (Fin N)),
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ U ∧ T Ystar ∈ interior C ∧
      ∃ k_U : ℕ, ∀ k ≥ k_U,
        IsTrappingRegion ΩN ((H_k k)^[m]) C ∧
        ∃ X_k ∈ interior C, Function.IsFixedPt ((H_k k)^[m]) X_k := by
  obtain ⟨P, hP_posDef, δ₀, hδ₀_pos, hstein⟩ :=
    theorem1_1a_stein_trapping hH1 hH2 hH3 hm hY_int hY_hyp hY_las hX_int
  obtain ⟨c₁, hc₁_pos, _, _, hequiv_E⟩ := exists_steinInnerNorm_equiv_euclideanSpace hP_posDef
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let δ : ℝ := min (δ₀ / 2) (c₁ * r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos (mul_pos hc₁_pos hr_pos))
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  obtain ⟨_, k_δ, hk_δ⟩ := hstein δ ⟨hδ_pos, hδ_lt⟩
  let C : Set (EuclideanSpace ℝ (Fin N)) := steinEllipsoid P (T Ystar) δ
  have hC_sub_U : C ⊆ U := fun X hX ↦ by
    have h2 : c₁ * ‖X - T Ystar‖ ≤ c₁ * r / 2 :=
      ((hequiv_E (X - T Ystar)).1.trans (mem_steinEllipsoid.mp hX)).trans (min_le_right _ _)
    have hdist : dist X (T Ystar) < r := by
      rw [dist_eq_norm]
      exact (mul_lt_mul_iff_right₀ hc₁_pos).mp (h2.trans_lt (half_lt_self (mul_pos hc₁_pos hr_pos)))
    exact hr_ball hdist
  have hX_mem_int : T Ystar ∈ interior C := by
    rw [interior_steinEllipsoid P (T Ystar) hδ_pos, Set.mem_ofPred_eq, sub_self, map_zero,
      Matrix.steinInnerNorm_zero]
    exact hδ_pos
  exact ⟨C, isCompact_steinEllipsoid hP_posDef (T Ystar) δ,
    convex_steinEllipsoid hP_posDef (T Ystar) δ, hC_sub_U, hX_mem_int, k_δ, hk_δ⟩

/-- **Explicit counterexample to the Euclidean-ball trapping claim in Theorem 1(1.a)**
(`ADE2019.tex:429-433`): with `N = 2`, `q = 1`, `G(x₁, x₂) = (2 x₂)`, `T(y) = (y, 0)`, and
`H_k ≡ T ∘ G`, `Ystar = 0` is hyperbolic and locally asymptotically stable for `(G ∘ T)^[1] ≡ 0`,
yet for every `δ > 0` and `k : ℕ`, `(0, δ) ∈ closedBall 0 δ` maps to `(2 δ, 0) ∉ closedBall 0 δ`,
so no Euclidean closed ball is a trapping region for `(H_k k)^[1]`. -/
theorem theorem1_1a_euclidean_ball_counterexample :
    ∃ (ΩN : Set (EuclideanSpace ℝ (Fin 2))) (Ωq : Set (EuclideanSpace ℝ (Fin 1)))
      (H_k : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (Ystar : EuclideanSpace ℝ (Fin 1)),
      SatisfiesH1 ΩN H_k H ∧ SatisfiesH2 ΩN H Ωq G T ∧ SatisfiesH3 ΩN H_k H ∧
      Ystar ∈ interior Ωq ∧
      Dynamics.IsDiscreteHyperbolicPt ((G ∘ T)^[1]) Ystar ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable ((G ∘ T)^[1]) Ystar ∧
      T Ystar ∈ interior ΩN ∧
      ∀ δ > 0, ∀ k : ℕ, ¬ IsTrappingRegion ΩN ((H_k k)^[1]) (Metric.closedBall (T Ystar) δ) := by
  let G_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * x 1)
        map_add' := fun x y ↦ by ext i; simp [mul_add]
        map_smul' := fun c x ↦ by ext i; simp; ring }
  let T_clm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y 0 else 0)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  obtain ⟨hH1, hH2, hH3⟩ :=
    satisfiesH1_H2_H3_of_const_clm (by norm_num) (by norm_num) G_clm T_clm
  let Hbar0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
  have hHbar_zero : (⇑G_clm ∘ ⇑T_clm)^[1] = ⇑Hbar0 := by
    ext y i; simp [G_clm, T_clm, Hbar0]
  have hY_attr : Dynamics.IsDiscreteAttractingPt ((⇑G_clm ∘ ⇑T_clm)^[1]) 0 := by
    rw [hHbar_zero]
    refine ⟨rfl, Hbar0.differentiableAt, ?_⟩
    rw [Hbar0.fderiv]
    exact Dynamics.isDiscreteAttracting_zero
  refine ⟨Set.univ, Set.univ, fun _ ↦ ⇑T_clm ∘ ⇑G_clm, ⇑T_clm ∘ ⇑G_clm, ⇑G_clm, ⇑T_clm, 0,
    hH1, hH2, hH3, by simp, hY_attr.isDiscreteHyperbolicPt,
    hY_attr.isDiscreteLocallyAsymptoticallyStable, by simp, fun δ hδ _ htrap ↦ ?_⟩
  let X : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else δ)
  have hT0 : T_clm 0 = 0 := map_zero T_clm
  have hX_mem : X ∈ Metric.closedBall (T_clm 0) δ := by
    rw [hT0, Metric.mem_closedBall, dist_zero_right, norm_basis1_fin2 hδ.le]
  have hHX_ball : (⇑T_clm ∘ ⇑G_clm)^[1] X ∈ Metric.closedBall (T_clm 0) δ :=
    interior_subset (htrap.2.2 ⟨X, hX_mem, rfl⟩)
  have hHX_eq : (⇑T_clm ∘ ⇑G_clm)^[1] X =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 * δ else 0) := by
    ext i; fin_cases i <;> simp [G_clm, T_clm, X]
  have hHX_norm : ‖(⇑T_clm ∘ ⇑G_clm)^[1] X‖ = 2 * δ := by
    have hsq : ‖(⇑T_clm ∘ ⇑G_clm)^[1] X‖ ^ 2 = (2 * δ) ^ 2 := by
      rw [hHX_eq, EuclideanSpace.real_norm_sq_eq]; simp
    nlinarith [norm_nonneg ((⇑T_clm ∘ ⇑G_clm)^[1] X)]
  rw [hT0, Metric.mem_closedBall, dist_zero_right, hHX_norm] at hHX_ball
  linarith

/-- **Theorem 1(1.b) — asymptotic orbit capture** (`\label{th1}`, `ADE2019.tex:435-438`): under
the hypotheses of Theorem 1(1.a) and `X₀ ∈ ΩN` with `(G ∘ T)^[m * n] (G X₀) → Ystar`, there
exists `δ₀ > 0` such that for every `δ ∈ (0, δ₀)`, there exist `n_δ, k_δ` with
`(H_k k)^[m * n + 1] X₀ ∈ Metric.ball (T Ystar) δ` for all `k ≥ k_δ` and `n ≥ n_δ`. -/
theorem theorem1_1b_orbit_capture {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    {Ystar : EuclideanSpace ℝ (Fin q)} {X₀ : EuclideanSpace ℝ (Fin N)}
    (hH1 : SatisfiesH1 ΩN H_k H) (hH2 : SatisfiesH2 ΩN H Ωq G T) (hH3 : SatisfiesH3 ΩN H_k H)
    (hm : 1 ≤ m) (hY_int : Ystar ∈ interior Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((G ∘ T)^[m]) Ystar)
    (hY_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable ((G ∘ T)^[m]) Ystar)
    (hX_int : T Ystar ∈ interior ΩN) (hX₀ : X₀ ∈ ΩN)
    (hlim : Tendsto (fun n : ℕ ↦ (G ∘ T)^[m * n] (G X₀)) atTop (𝓝 Ystar)) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∃ n_δ k_δ : ℕ, ∀ k ≥ k_δ, ∀ n ≥ n_δ,
        (H_k k)^[m * n + 1] X₀ ∈ Metric.ball (T Ystar) δ := by
  refine ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
  obtain ⟨C, _, _, hC_sub, hX_mem_int, k₁, hk₁⟩ :=
    theorem1_1a_nhds hH1 hH2 hH3 hm hY_int hY_hyp hY_las hX_int
      (Metric.ball_mem_nhds (T Ystar) hδ.1)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX_mem_int)
  have hT_cont : ContinuousAt T Ystar :=
    (hH2.2.2.2.2.1.continuousOn).continuousAt (mem_interior_iff_mem_nhds.mp hY_int)
  have hH_orbit : Tendsto (fun n : ℕ ↦ H^[m * n + 1] X₀) atTop (𝓝 (T Ystar)) := by
    refine (hT_cont.tendsto.comp hlim).congr fun n ↦ ?_
    have hpred := iterate_comp_eq_comp_iterate_pred hH2.2.1 hH2.2.2.1 hH2.2.2.2.2.2
      (by omega : 1 ≤ m * n + 1) hX₀
    simpa only [Function.comp_apply, Nat.add_sub_cancel] using hpred.symm
  obtain ⟨n_δ, hn_δ⟩ := Metric.tendsto_atTop.mp hH_orbit (r / 2) (half_pos hr_pos)
  have hunif_pt :
      TendstoUniformlyOn (fun k x ↦ (H_k k)^[m * n_δ + 1] x) (H^[m * n_δ + 1]) atTop {X₀} :=
    tendstoUniformlyOn_iterate_of_H1_H3 hH1 hH3 (m * n_δ + 1)
      (Set.singleton_subset_iff.mpr hX₀) isCompact_singleton
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp
    (tendstoUniformlyOn_singleton_iff_tendsto.mp hunif_pt) (r / 2) (half_pos hr_pos)
  refine ⟨n_δ, max k₁ k₂, fun k hk n hn ↦ ?_⟩
  have hinit_in_C : (H_k k)^[m * n_δ + 1] X₀ ∈ C := by
    have hdist : dist ((H_k k)^[m * n_δ + 1] X₀) (T Ystar) < r :=
      calc dist ((H_k k)^[m * n_δ + 1] X₀) (T Ystar)
          ≤ dist ((H_k k)^[m * n_δ + 1] X₀) (H^[m * n_δ + 1] X₀) +
              dist (H^[m * n_δ + 1] X₀) (T Ystar) := dist_triangle _ _ _
        _ < r / 2 + r / 2 :=
            add_lt_add (hk₂ k ((le_max_right k₁ k₂).trans hk)) (hn_δ n_δ le_rfl)
        _ = r := add_halves r
    exact hr_ball hdist
  have hmaps_C : Set.MapsTo ((H_k k)^[m]) C C := fun X hX ↦
    interior_subset ((hk₁ k ((le_max_left k₁ k₂).trans hk)).1.2.2 ⟨X, hX, rfl⟩)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hiter_eq : (H_k k)^[m * (n_δ + d) + 1] X₀ =
      ((H_k k)^[m])^[d] ((H_k k)^[m * n_δ + 1] X₀) := by
    rw [mul_add, Nat.add_right_comm, Nat.add_comm (m * n_δ + 1) (m * d),
      Function.iterate_add_apply, Function.iterate_mul]
  rw [hiter_eq]
  exact hC_sub (mapsTo_iterate_of_mapsTo hmaps_C d hinit_in_C)

/-- **Theorem 1(2) — sharp Case-1 repair via existential sphere escape and instability**
(`\label{th1}`, `ADE2019.tex:440-446`): under H1–H3, if `1 ≤ m` and `Ystar ∈ interior Ωq` is
hyperbolic and not Lyapunov stable for `(G ∘ T)^[m]` with `Xstar := T Ystar ∈ interior ΩN`,
then `Xstar` is not Lyapunov stable for `H^[m]` and there exists `δ₀ > 0` such that for every
`δ ∈ (0, δ₀)` there exists a sphere point `X ∈ ΩN` (`‖X - Xstar‖ = δ`) escaping
`Metric.closedBall Xstar δ` under `(H_k k)^[m]` for all sufficiently large `k` (so
`Metric.closedBall Xstar δ` is not positively invariant for `(H_k k)^[m]`). -/
theorem theorem1_2_exists_escape_and_not_stable {N q m : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin N))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {H_k : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin q)}
    {T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin N)}
    {Ystar : EuclideanSpace ℝ (Fin q)}
    (hH1 : SatisfiesH1 ΩN H_k H) (hH2 : SatisfiesH2 ΩN H Ωq G T) (hH3 : SatisfiesH3 ΩN H_k H)
    (hm : 1 ≤ m) (hY_int : Ystar ∈ interior Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((G ∘ T)^[m]) Ystar)
    (hY_unstab : ¬ Dynamics.IsDiscreteLyapunovStable ((G ∘ T)^[m]) Ystar)
    (hX_int : T Ystar ∈ interior ΩN) :
    (¬ Dynamics.IsDiscreteLyapunovStable (H^[m]) (T Ystar)) ∧
      ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        ∃ X ∈ ΩN, ‖X - T Ystar‖ = δ ∧
          ∃ k_δ : ℕ, ∀ k ≥ k_δ,
            (H_k k)^[m] X ∉ Metric.closedBall (T Ystar) δ ∧
            ¬ Set.MapsTo ((H_k k)^[m]) (Metric.closedBall (T Ystar) δ)
              (Metric.closedBall (T Ystar) δ) := by
  let Xstar := T Ystar
  have hY_eig :
      ∃ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ ((G ∘ T)^[m]) Ystar).toLinearMap, 1 < ‖μ‖ :=
    (Dynamics.not_isDiscreteLyapunovStable_iff_exists_one_lt_norm_of_hyperbolic hY_hyp).mp
      hY_unstab
  have hX_eig :
      ∃ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ (H^[m]) Xstar).toLinearMap, 1 < ‖μ‖ :=
    (exists_one_lt_norm_iterate_iff_reduced hH2 hm hY_int hY_hyp.isFixedPt hX_int).mpr hY_eig
  obtain ⟨hHm_diff, _, _, _⟩ :=
    hasFDerivAt_iterate_and_reduced_factor hH2 hm hY_int hY_hyp.isFixedPt hX_int
  have hX_fix : H^[m] Xstar = Xstar :=
    (isFixedPt_iterate_of_reduced hH2 hm (interior_subset hY_int) hY_hyp.isFixedPt).eq
  have hX_unstab : ¬ Dynamics.IsDiscreteLyapunovStable (H^[m]) Xstar :=
    Dynamics.not_isDiscreteLyapunovStable_of_exists_one_lt_norm
      hX_fix hHm_diff.hasFDerivAt hX_eig
  refine ⟨hX_unstab, ?_⟩
  let L := fderiv ℝ (H^[m]) Xstar
  obtain ⟨u, hu_norm, hu_gt⟩ := Dynamics.exists_unit_norm_gt_one_of_exists_one_lt_norm hX_eig
  let γ : ℝ := (1 + ‖L u‖) / 2
  have hγ_gt_one : 1 < γ := by dsimp only [γ]; linarith
  let μ : ℝ := ‖L u‖ - γ
  have hμ_pos : 0 < μ := by dsimp only [μ, γ]; linarith
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.eventually_nhds_iff.mp (hHm_diff.hasFDerivAt.isLittleO.bound hμ_pos)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX_int)
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  let X : EuclideanSpace ℝ (Fin N) := Xstar + δ • u
  have hX_sub : X - Xstar = δ • u := by simp [X]
  have hX_norm : ‖X - Xstar‖ = δ := by
    rw [hX_sub, norm_smul, Real.norm_of_nonneg hδ_pos.le, hu_norm, mul_one]
  have hX_mem : X ∈ ΩN :=
    hr₂ (by rw [Metric.mem_ball, dist_eq_norm, hX_norm]; exact hδ.2.trans_le (min_le_right _ _))
  have hHm_gt : γ * δ ≤ ‖H^[m] X - Xstar‖ := by
    have hrem : ‖H^[m] X - H^[m] Xstar - L (X - Xstar)‖ ≤ μ * ‖X - Xstar‖ :=
      hr₁ (by rw [dist_eq_norm, hX_norm]; exact hδ.2.trans_le (min_le_left _ _))
    rw [hX_fix, hX_norm, hX_sub, map_smul] at hrem
    have hrev : ‖δ • L u‖ - ‖H^[m] X - Xstar‖ ≤ ‖H^[m] X - Xstar - δ • L u‖ := by
      simpa only [norm_sub_rev] using norm_sub_norm_le (δ • L u) (H^[m] X - Xstar)
    have hL_norm : ‖δ • L u‖ = δ * ‖L u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
    dsimp only [μ] at hrem
    linarith
  have hunif_pt : TendstoUniformlyOn (fun k x ↦ (H_k k)^[m] x) (H^[m]) atTop {X} :=
    tendstoUniformlyOn_iterate_of_H1_H3 hH1 hH3 m (Set.singleton_subset_iff.mpr hX_mem)
      isCompact_singleton
  obtain ⟨k_δ, hk_δ⟩ := Metric.tendsto_atTop.mp
    (tendstoUniformlyOn_singleton_iff_tendsto.mp hunif_pt) ((γ - 1) * δ)
    (mul_pos (by linarith) hδ_pos)
  refine ⟨X, hX_mem, hX_norm, k_δ, fun k hk ↦ ?_⟩
  have hdiff_lt : ‖(H_k k)^[m] X - H^[m] X‖ < (γ - 1) * δ := by
    simpa only [dist_eq_norm] using hk_δ k hk
  have hHk_gt : δ < ‖(H_k k)^[m] X - Xstar‖ := by
    have htri : ‖H^[m] X - Xstar‖ ≤ ‖(H_k k)^[m] X - Xstar‖ + ‖(H_k k)^[m] X - H^[m] X‖ := by
      calc ‖H^[m] X - Xstar‖
          = ‖((H_k k)^[m] X - Xstar) + (H^[m] X - (H_k k)^[m] X)‖ := by congr 1; abel
        _ ≤ ‖(H_k k)^[m] X - Xstar‖ + ‖H^[m] X - (H_k k)^[m] X‖ := norm_add_le _ _
        _ = ‖(H_k k)^[m] X - Xstar‖ + ‖(H_k k)^[m] X - H^[m] X‖ := by
            rw [norm_sub_rev (H^[m] X) ((H_k k)^[m] X)]
    linarith
  have hnot_ball : (H_k k)^[m] X ∉ Metric.closedBall Xstar δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hHk_gt.not_ge
  refine ⟨hnot_ball, fun hmaps ↦ hnot_ball (hmaps ?_)⟩
  rw [Metric.mem_closedBall, dist_eq_norm, hX_norm]

/-- **Explicit counterexample to the universal sphere claim in Theorem 1(2)**
(`ADE2019.tex:441-443`): with `N = 2`, `q = 1`, `G(x₁, x₂) = (x₁)`, `T(y) = (2 y, 0)`, and
`H_k ≡ T ∘ G`, `Ystar = 0` is hyperbolic and Lyapunov unstable for `(G ∘ T)^[1]`, yet for every
`δ > 0`, `X := (0, δ)` satisfies `‖X - T 0‖ = δ` and `(H_k k)^[1] X = T 0 ∈ closedBall (T 0) δ`
for all `k : ℕ`. -/
theorem theorem1_2_universal_sphere_counterexample :
    ∃ (ΩN : Set (EuclideanSpace ℝ (Fin 2))) (Ωq : Set (EuclideanSpace ℝ (Fin 1)))
      (H_k : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (Ystar : EuclideanSpace ℝ (Fin 1)),
      SatisfiesH1 ΩN H_k H ∧ SatisfiesH2 ΩN H Ωq G T ∧ SatisfiesH3 ΩN H_k H ∧
      Ystar ∈ interior Ωq ∧
      Dynamics.IsDiscreteHyperbolicPt ((G ∘ T)^[1]) Ystar ∧
      ¬ Dynamics.IsDiscreteLyapunovStable ((G ∘ T)^[1]) Ystar ∧
      T Ystar ∈ interior ΩN ∧
      ∀ δ > 0, ∃ X ∈ ΩN, ‖X - T Ystar‖ = δ ∧
        ∀ k : ℕ, (H_k k)^[1] X ∈ Metric.closedBall (T Ystar) δ := by
  let G_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0)
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
  let T_clm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 * y 0 else 0)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
  obtain ⟨hH1, hH2, hH3⟩ :=
    satisfiesH1_H2_H3_of_const_clm (by norm_num) (by norm_num) G_clm T_clm
  let HbarL : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hHbar_eq : (⇑G_clm ∘ ⇑T_clm)^[1] = ⇑HbarL := by
    ext y i; fin_cases i; simp [G_clm, T_clm, HbarL]
  have hspec_eq :
      Dynamics.complexifiedSpectrum (fderiv ℝ ((⇑G_clm ∘ ⇑T_clm)^[1]) 0).toLinearMap =
        {(2 : ℂ)} := by
    rw [hHbar_eq, HbarL.fderiv]
    exact complexifiedSpectrum_smul_id_fin1 2
  have h2_spec : (2 : ℂ) ∈
      Dynamics.complexifiedSpectrum (fderiv ℝ ((⇑G_clm ∘ ⇑T_clm)^[1]) 0).toLinearMap := by
    rw [hspec_eq]; exact Set.mem_singleton _
  have hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((⇑G_clm ∘ ⇑T_clm)^[1]) 0 := by
    refine ⟨?_, ?_, fun z hz ↦ ?_⟩
    · change (⇑G_clm ∘ ⇑T_clm)^[1] 0 = 0; rw [hHbar_eq]; exact HbarL.map_zero
    · rw [hHbar_eq]; exact HbarL.differentiableAt
    · rw [hspec_eq, Set.mem_singleton_iff] at hz; subst hz; norm_num
  have hY_unstab : ¬ Dynamics.IsDiscreteLyapunovStable ((⇑G_clm ∘ ⇑T_clm)^[1]) 0 := by
    refine Dynamics.not_isDiscreteLyapunovStable_of_exists_one_lt_norm ?_ ?_
      ⟨2, h2_spec, by norm_num⟩
    · rw [hHbar_eq]; exact HbarL.map_zero
    · rw [hHbar_eq]; exact HbarL.differentiableAt.hasFDerivAt
  refine ⟨Set.univ, Set.univ, fun _ ↦ ⇑T_clm ∘ ⇑G_clm, ⇑T_clm ∘ ⇑G_clm, ⇑G_clm, ⇑T_clm, 0,
    hH1, hH2, hH3, by simp, hY_hyp, hY_unstab, by simp, fun δ hδ ↦ ?_⟩
  let X : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else δ)
  have hT0 : T_clm 0 = 0 := map_zero T_clm
  have hX_norm : ‖X - T_clm 0‖ = δ := by
    rw [hT0, sub_zero, norm_basis1_fin2 hδ.le]
  refine ⟨X, trivial, hX_norm, fun k ↦ ?_⟩
  have hHkX : (⇑T_clm ∘ ⇑G_clm)^[1] X = T_clm 0 := by
    ext i; fin_cases i <;> simp [G_clm, T_clm, X, hT0]
  rw [hHkX, Metric.mem_closedBall, dist_self]
  exact hδ.le

end Theorem1

/-! ### 5. Concrete nonlinear H1–H3 witness on `Fin 2` / `Fin 1` -/

section NonlinearWitness

/-- Nonlinear aggregation map `G(x₁, x₂) = (x₁ + x₂ / (1 + x₂²))` on `ℝ² → ℝ¹`. -/
def nonlinearWitnessG (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + x 1 / (1 + x 1 ^ 2))

/-- Definitional equality for `nonlinearWitnessG`. -/
theorem nonlinearWitnessG_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearWitnessG x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + x 1 / (1 + x 1 ^ 2)) := by rfl

/-- Coordinate evaluation of `nonlinearWitnessG`. -/
@[simp, grind =]
theorem nonlinearWitnessG_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    nonlinearWitnessG x i = x 0 + x 1 / (1 + x 1 ^ 2) := by rfl

/-- Nonlinear disaggregation map `T(y) = (y / (2 (1 + y²)), y / (4 (1 + y²)))` on `ℝ¹ → ℝ²`. -/
def nonlinearWitnessT (y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then y 0 / (2 * (1 + y 0 ^ 2)) else y 0 / (4 * (1 + y 0 ^ 2)))

/-- Definitional equality for `nonlinearWitnessT`. -/
theorem nonlinearWitnessT_def (y : EuclideanSpace ℝ (Fin 1)) :
    nonlinearWitnessT y = WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then y 0 / (2 * (1 + y 0 ^ 2)) else y 0 / (4 * (1 + y 0 ^ 2))) := by rfl

/-- Coordinate evaluation of `nonlinearWitnessT`. -/
@[simp, grind =]
theorem nonlinearWitnessT_apply (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    nonlinearWitnessT y i =
      if i = 0 then y 0 / (2 * (1 + y 0 ^ 2)) else y 0 / (4 * (1 + y 0 ^ 2)) := by rfl

/-- Limit map `H = T ∘ G` for the nonlinear witness. -/
def nonlinearWitnessH (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  nonlinearWitnessT (nonlinearWitnessG x)

/-- Definitional equality for `nonlinearWitnessH`. -/
theorem nonlinearWitnessH_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearWitnessH x = nonlinearWitnessT (nonlinearWitnessG x) := by rfl

/-- Evaluation of `nonlinearWitnessH`. -/
@[simp, grind =]
theorem nonlinearWitnessH_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearWitnessH x = nonlinearWitnessT (nonlinearWitnessG x) := by rfl

/-- Complete `k`-dependent nonlinear map `H_k(x) = H(x) + ((k + 1)⁻¹ / (1 + ‖x‖²)) • x`. -/
def nonlinearWitnessHk (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  nonlinearWitnessH x + ((k + 1 : ℝ)⁻¹ / (1 + ∑ i : Fin 2, x i ^ 2)) • x

/-- Definitional equality for `nonlinearWitnessHk`. -/
theorem nonlinearWitnessHk_def (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearWitnessHk k x =
      nonlinearWitnessH x + ((k + 1 : ℝ)⁻¹ / (1 + ∑ i : Fin 2, x i ^ 2)) • x := by rfl

/-- Evaluation of `nonlinearWitnessHk`. -/
@[simp, grind =]
theorem nonlinearWitnessHk_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearWitnessHk k x =
      nonlinearWitnessH x + ((k + 1 : ℝ)⁻¹ / (1 + ∑ i : Fin 2, x i ^ 2)) • x := by rfl

private lemma contDiff_nonlinearWitnessG : ContDiff ℝ 1 nonlinearWitnessG := by
  let e₁ := EuclideanSpace.equiv (Fin 1) ℝ
  let e₂ := EuclideanSpace.equiv (Fin 2) ℝ
  have hcoord : ∀ j : Fin 2, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x j) :=
    fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
      e₂.toContinuousLinearMap).contDiff
  have hfun : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ fun _ : Fin 1 ↦ x 0 + x 1 / (1 + x 1 ^ 2)) := by
    rw [contDiff_pi]
    intro _
    refine (hcoord 0).add ((hcoord 1).div (contDiff_const.add ((hcoord 1).pow 2)) fun x ↦ ?_)
    nlinarith [sq_nonneg (x 1)]
  exact e₁.symm.toContinuousLinearMap.contDiff.comp hfun

private lemma contDiff_nonlinearWitnessT : ContDiff ℝ 1 nonlinearWitnessT := by
  let e₁ := EuclideanSpace.equiv (Fin 1) ℝ
  let e₂ := EuclideanSpace.equiv (Fin 2) ℝ
  have hcoord : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      e₁.toContinuousLinearMap).contDiff
  have hfun : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun i : Fin 2 ↦
      if i = 0 then y 0 / (2 * (1 + y 0 ^ 2)) else y 0 / (4 * (1 + y 0 ^ 2))) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]
      refine hcoord.div (contDiff_const.mul (contDiff_const.add (hcoord.pow 2))) fun y ↦ ?_
      nlinarith [sq_nonneg (y 0)]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      refine hcoord.div (contDiff_const.mul (contDiff_const.add (hcoord.pow 2))) fun y ↦ ?_
      nlinarith [sq_nonneg (y 0)]
  exact e₂.symm.toContinuousLinearMap.contDiff.comp hfun

/-- The nonlinear witness satisfies Hypothesis H1 on `Set.univ`. -/
theorem nonlinearWitness_satisfiesH1 :
    SatisfiesH1 Set.univ nonlinearWitnessHk nonlinearWitnessH := by
  let e₂ := EuclideanSpace.equiv (Fin 2) ℝ
  have hH_cd : ContDiff ℝ 1 nonlinearWitnessH :=
    contDiff_nonlinearWitnessT.comp contDiff_nonlinearWitnessG
  have hcoord : ∀ j : Fin 2, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x j) :=
    fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
      e₂.toContinuousLinearMap).contDiff
  have hHk_cd : ∀ k : ℕ, ContDiff ℝ 1 (nonlinearWitnessHk k) := fun k ↦ by
    have hdenom : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + ∑ i : Fin 2, x i ^ 2) :=
      contDiff_const.add (ContDiff.sum fun i _ ↦ (hcoord i).pow 2)
    have hscalar : ContDiff ℝ 1
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (k + 1 : ℝ)⁻¹ / (1 + ∑ i : Fin 2, x i ^ 2)) :=
      contDiff_const.div hdenom fun x ↦ by
        have hsum_nn : 0 ≤ ∑ i : Fin 2, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
        linarith
    exact hH_cd.add (hscalar.smul contDiff_id)
  refine ⟨by norm_num, ⟨0, by simp⟩, fun _ _ _ ↦ trivial, fun k ↦ (hHk_cd k).contDiffOn,
    fun _ _ ↦ trivial, hH_cd.contDiffOn, fun X _ ↦ ?_⟩
  have hinv : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hterm : Tendsto (fun k : ℕ ↦
      ((k + 1 : ℝ)⁻¹ / (1 + ∑ i : Fin 2, X i ^ 2)) • X) atTop (𝓝 0) := by
    have hsc : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹ / (1 + ∑ i : Fin 2, X i ^ 2)) atTop (𝓝 0) := by
      simpa using hinv.div_const (1 + ∑ i : Fin 2, X i ^ 2)
    simpa using hsc.smul_const X
  simpa [nonlinearWitnessHk] using tendsto_const_nhds.add hterm

/-- The nonlinear witness satisfies Hypothesis H2 on `Set.univ`. -/
theorem nonlinearWitness_satisfiesH2 :
    SatisfiesH2 Set.univ nonlinearWitnessH Set.univ nonlinearWitnessG nonlinearWitnessT :=
  ⟨by norm_num, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    contDiff_nonlinearWitnessG.contDiffOn, contDiff_nonlinearWitnessT.contDiffOn, fun _ _ ↦ rfl⟩

/-- The nonlinear witness satisfies Hypothesis H3 on `Set.univ` (uniformly on all of `ℝ²`). -/
theorem nonlinearWitness_satisfiesH3 :
    SatisfiesH3 Set.univ nonlinearWitnessHk nonlinearWitnessH := by
  intro K _ _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.mpr ⟨N₀, fun k hk X _ ↦ ?_⟩
  have hsum_eq : ∑ i : Fin 2, X i ^ 2 = ‖X‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq X).symm
  have hden_pos : 0 < 1 + ‖X‖ ^ 2 := by positivity
  have hle_den : ‖X‖ ≤ 1 + ‖X‖ ^ 2 := by nlinarith [sq_nonneg (‖X‖ - 1)]
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_bound : (k + 1 : ℝ)⁻¹ ≤ 1 / ((N₀ : ℝ) + 1) := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
  calc dist (nonlinearWitnessH X) (nonlinearWitnessHk k X)
      = ‖((k + 1 : ℝ)⁻¹ / (1 + ∑ i : Fin 2, X i ^ 2)) • X‖ := by
        rw [dist_eq_norm, nonlinearWitnessHk_apply, sub_add_cancel_left, norm_neg]
    _ = ((k + 1 : ℝ)⁻¹ / (1 + ‖X‖ ^ 2)) * ‖X‖ := by
        rw [norm_smul, hsum_eq, Real.norm_of_nonneg (div_nonneg (inv_nonneg.mpr hkp1_pos.le)
          hden_pos.le)]
    _ = (k + 1 : ℝ)⁻¹ * (‖X‖ / (1 + ‖X‖ ^ 2)) := by ring
    _ ≤ (k + 1 : ℝ)⁻¹ * 1 := by
        gcongr
        exact (div_le_one hden_pos).mpr hle_den
    _ = (k + 1 : ℝ)⁻¹ := mul_one _
    _ ≤ 1 / ((N₀ : ℝ) + 1) := hk_bound
    _ < ε := hN₀

private lemma hasDerivAt_div_const_one_add_sq {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t / (a * (1 + t ^ 2))) (1 / a) 0 := by
  have hden : HasDerivAt (fun t : ℝ ↦ a * (1 + t ^ 2)) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).fun_pow 2)
    simpa using h1.const_mul a
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / (a * (1 + t ^ 2)))
      ((1 * (a * (1 + (0 : ℝ) ^ 2)) - 0 * 0) / (a * (1 + 0 ^ 2)) ^ 2) 0 :=
    (hasDerivAt_id (0 : ℝ)).fun_div hden (by simp [ha])
  convert hdiv using 1
  field_simp [ha]; ring

/-- At `Ystar = 0` (`m = 1`), the nonlinear witness has a hyperbolic locally asymptotically stable
fixed point (`(G ∘ T)'(0) = 3/4`), so `theorem1_1a_stein_trapping` produces a Stein-ellipsoid
trapping region and Brouwer fixed point for every large `k`. -/
theorem nonlinearWitness_zero_attracting_and_trapping :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
      ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        ∃ k_δ : ℕ, ∀ k ≥ k_δ,
          IsTrappingRegion Set.univ ((nonlinearWitnessHk k)^[1])
            (steinEllipsoid P (nonlinearWitnessT 0) δ) ∧
          ∃ X_k ∈ interior (steinEllipsoid P (nonlinearWitnessT 0) δ),
            Function.IsFixedPt ((nonlinearWitnessHk k)^[1]) X_k := by
  let Hbar := nonlinearWitnessG ∘ nonlinearWitnessT
  have hfix : Hbar 0 = 0 := by ext i; simp [Hbar, nonlinearWitnessG, nonlinearWitnessT]
  let e₁ := EuclideanSpace.equiv (Fin 1) ℝ
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hHbar_fderiv : HasFDerivAt Hbar L₁ 0 := by
    let g₁ : ℝ → ℝ := fun t ↦ t / (2 * (1 + t ^ 2))
    let g₂ : ℝ → ℝ := fun t ↦ t / (4 * (1 + t ^ 2))
    let φ : ℝ → ℝ := fun t ↦ g₁ t + g₂ t / (1 + g₂ t ^ 2)
    have hg₁ : HasDerivAt g₁ (1 / 2 : ℝ) 0 := by
      simpa [g₁] using hasDerivAt_div_const_one_add_sq (a := 2) (by norm_num)
    have hg₂ : HasDerivAt g₂ (1 / 4 : ℝ) 0 := by
      simpa [g₂] using hasDerivAt_div_const_one_add_sq (a := 4) (by norm_num)
    have hg₂_sq : HasDerivAt (fun t ↦ 1 + g₂ t ^ 2) 0 0 := by
      have h0 : g₂ 0 = 0 := by simp [g₂]
      simpa [h0] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hg₂.fun_pow 2)
    have hφ : HasDerivAt φ (3 / 4 : ℝ) 0 := by
      have h0 : g₂ 0 = 0 := by simp [g₂]
      convert hg₁.fun_add (hg₂.fun_div hg₂_sq (by simp [h0])) using 1
      norm_num [h0]
    have hy0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          e₁.toContinuousLinearMap) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        e₁.toContinuousLinearMap).hasFDerivAt
    have hsmul := (hφ.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1)) hy0).smul_const
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    have heq_fn : Hbar = fun y ↦ φ (y 0) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext y i; simp [Hbar, nonlinearWitnessG, nonlinearWitnessT, φ, g₁, g₂]
    have heq_clm :
        ((3 / 4 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          e₁.toContinuousLinearMap)).smulRight (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) = L₁ := by
      ext v i; fin_cases i; simp [L₁, e₁]
    rw [heq_fn, ← heq_clm]
    exact hsmul
  have hspec :
      Dynamics.complexifiedSpectrum (fderiv ℝ (Hbar^[1]) 0).toLinearMap = {(3 / 4 : ℂ)} := by
    rw [Function.iterate_one, hHbar_fderiv.fderiv]
    simpa [L₁] using complexifiedSpectrum_smul_id_fin1 (3 / 4 : ℝ)
  have hY_attr :
      Dynamics.IsDiscreteAttractingPt ((nonlinearWitnessG ∘ nonlinearWitnessT)^[1]) 0 := by
    refine ⟨hfix, hHbar_fderiv.differentiableAt, ?_⟩
    intro z hz
    change z ∈ Dynamics.complexifiedSpectrum (fderiv ℝ (Hbar^[1]) 0).toLinearMap at hz
    rw [hspec, Set.mem_singleton_iff] at hz
    subst hz
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  obtain ⟨P, hP, δ₀, hδ₀, hres⟩ := theorem1_1a_stein_trapping
    nonlinearWitness_satisfiesH1 nonlinearWitness_satisfiesH2 nonlinearWitness_satisfiesH3
    le_rfl (by simp) hY_attr.isDiscreteHyperbolicPt hY_attr.isDiscreteLocallyAsymptoticallyStable
    (by simp)
  exact ⟨P, hP, δ₀, hδ₀, fun δ hδ ↦ (hres δ hδ).2⟩

end NonlinearWitness

end
end

end Papers.arxiv_2402_04803
