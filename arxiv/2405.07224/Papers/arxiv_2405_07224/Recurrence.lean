module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2405_07224.ShahshahaniVolume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null


/-!
# Poincaré Recurrence of Exponential Weights and Replicator Dynamics

This module formalizes Theorem `thm:recurrent` (`Body/Results.tex:157-162`,
`Appendix/App-Incompressible.tex:310-325`): in every harmonic (equivalently, incompressible) finite
game, exponential weights `(EW)` and the replicator dynamics `(RD)` / `(RD₀)` are Poincaré
recurrent for almost every interior initialization:

- `thm_recurrent_effRepFlow` and `thm_recurrent_effRepFlow_of_isIncompressible`: for
  `TauCeti.riemannianVolume`-almost every `z : TauCeti.WithMetric (effProdShahMetric a₀)`, there
  is a strictly increasing sequence of times $t_k \uparrow \infty$ such that
  `effRepFlow u a₀ (t k) z → z`.
- `thm_recurrent_effEwStrategy` and `thm_recurrent_of_hasDerivAt_effRepField`: Lebesgue-almost
  every initial condition `xe ∈ openCornerOfCube a₀` generates a Poincaré-recurrent `(RD₀)`
  trajectory.
- `thm_recurrent_ewStrategy_iotaZero`, `thm_recurrent_of_hasDerivAt_repField`, and
  `thm_recurrent_interiorSimplexWeights`: full mixed-strategy `(EW)` / `(RD)` Poincaré recurrence on
  `interiorSimplexWeights` ($\mathcal{X}^\circ$).
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open Filter MeasureTheory Set
open scoped Manifold Topology

section RecurrenceHelpers

private theorem effRepFlow_iterate {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) (n : ℕ)
    (z : TauCeti.WithMetric (effProdShahMetric a₀)) :
    (effRepFlow u a₀ 1)^[n] z = effRepFlow u a₀ (n : ℝ) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← Flow.map_add, Nat.cast_succ, add_comm]

private theorem exists_strictMono_tendsto_of_frequently_nhds {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {z : α} {f : ℕ → α}
    (hf : ∀ s ∈ 𝓝 z, ∃ᶠ n : ℕ in atTop, f n ∈ s) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k ↦ f (n k)) atTop (𝓝 z) := by
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 z)
  let P : ℕ → ℕ → Prop := fun k m ↦ f m ∈ U k
  have h0 : ∃ m, P 0 m := (hf (U 0) (hU.mem 0)).exists
  have hsucc : ∀ k m, ∃ m' > m, P (k + 1) m' := fun k m ↦ by
    obtain ⟨m', hm1, hm2⟩ :=
      ((hf (U (k + 1)) (hU.mem (k + 1))).and_eventually (eventually_gt_atTop m)).exists
    exact ⟨m', hm2, hm1⟩
  let seq : ∀ k : ℕ, {m : ℕ // P k m} :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩
      (fun k prev ↦ ⟨(hsucc k prev.1).choose, (hsucc k prev.1).choose_spec.2⟩)
  let n : ℕ → ℕ := fun k ↦ (seq k).1
  refine ⟨n, strictMono_nat_of_lt_succ fun k ↦ ?_, ?_⟩
  · exact (hsucc k (seq k).1).choose_spec.1
  · refine (hU.toHasBasis.tendsto_right_iff).mpr fun k₀ _ ↦ ?_
    refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ hU.antitone hk (seq k).2⟩

private theorem volume_effWeights_eq_addHaar {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) :
    (volume : Measure (EffWeights A a₀)) = (effWeightsBasis a₀).addHaar := by
  classical
  let e := effWeightsBasis a₀
  have _ : FiniteDimensional ℝ (EffWeights A a₀) := e.finiteDimensional_of_finite
  have hmap_add : Measure.map e.equivFunL e.addHaar =
      (volume : Measure ((Σ i, EffAction A a₀ i) → ℝ)) := by
    have hmap : e.map e.equivFunL.toLinearEquiv = Pi.basisFun ℝ (Σ i, EffAction A a₀ i) := by
      ext k j
      by_cases hkj : k = j <;> simp [Pi.basisFun_apply, hkj]
    rw [Module.Basis.map_addHaar, hmap, Module.Basis.addHaar_def,
      Module.Basis.parallelepiped_basisFun, MeasureTheory.addHaarMeasure_eq_volume_pi]
  let ψ := (MeasurableEquiv.piCurry (fun i (_ : EffAction A a₀ i) ↦ ℝ)).symm
  have hcoe : (e.equivFunL : EffWeights A a₀ → (Σ i, EffAction A a₀ i) → ℝ) = ψ := by
    ext xe ⟨i, μ⟩
    change e.repr xe ⟨i, μ⟩ = xe i μ
    exact effWeightsBasis_repr a₀ xe ⟨i, μ⟩
  have hmap_vol : Measure.map ψ (volume : Measure (EffWeights A a₀)) =
      (volume : Measure ((Σ i, EffAction A a₀ i) → ℝ)) := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    have hpre : ψ ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : ι ↦ Set.univ.pi fun μ : EffAction A a₀ i ↦ s ⟨i, μ⟩ := by
      ext xe
      simp only [ψ, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        MeasurableEquiv.coe_piCurry_symm]
      exact ⟨fun h i μ ↦ h ⟨i, μ⟩, fun h ⟨i, μ⟩ ↦ h i μ⟩
    rw [MeasurableEquiv.map_apply, hpre]
    change (Measure.pi fun i ↦ (volume : Measure (EffAction A a₀ i → ℝ)))
        (Set.univ.pi fun i : ι ↦ Set.univ.pi fun μ : EffAction A a₀ i ↦ s ⟨i, μ⟩) = _
    rw [Measure.pi_pi]
    change (∏ i : ι, (Measure.pi fun _ : EffAction A a₀ i ↦ (volume : Measure ℝ))
        (Set.univ.pi fun μ ↦ s ⟨i, μ⟩)) = _
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p ↦ (volume : Measure ℝ) (s p))).symm
  have hmap_eq : Measure.map ψ (volume : Measure (EffWeights A a₀)) = Measure.map ψ e.addHaar := by
    rw [hmap_vol, ← hcoe, hmap_add]
  have hsymm := congrArg (Measure.map ψ.symm) hmap_eq
  rw [Measure.map_map ψ.symm.measurable ψ.measurable,
    Measure.map_map ψ.symm.measurable ψ.measurable] at hsymm
  simp only [MeasurableEquiv.symm_comp_self, Measure.map_id] at hsymm
  exact hsymm

private theorem extChartAt_effProdShah_source {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (α : TauCeti.WithMetric (effProdShahMetric a₀)) :
    (extChartAt 𝓘(ℝ, EffWeights A a₀) α).source = Set.univ := by
  ext z
  rw [extChartAt_source, TauCeti.WithMetric.mem_chartAt_source_iff,
    TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_source]
  simp

private theorem extChartAt_effProdShah_apply {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (α z : TauCeti.WithMetric (effProdShahMetric a₀)) :
    extChartAt 𝓘(ℝ, EffWeights A a₀) α z = z.ofWithMetric.1 := by
  rw [TauCeti.WithMetric.extChartAt_apply]
  change (chartAt (EffWeights A a₀) α.ofWithMetric) z.ofWithMetric = z.ofWithMetric.1
  rw [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  rfl

end RecurrenceHelpers

section PoincareRecurrence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]

/-- **Theorem `thm:recurrent` on the Shahshahani manifold (incompressible case)**:
for `TauCeti.riemannianVolume`-almost every initialization $z$ in
`TauCeti.WithMetric (effProdShahMetric a₀)`, the effective replicator trajectory returns arbitrarily
close to $z$ along a strictly increasing divergent sequence of times $t_k \uparrow \infty$. -/
theorem thm_recurrent_effRepFlow_of_isIncompressible (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsIncompressibleGame u a₀) :
    ∀ᵐ z ∂TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀)),
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ effRepFlow u a₀ (t k) z) atTop (𝓝 z) := by
  let _ : IsFiniteMeasure
      (TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀))) :=
    isFiniteMeasure_riemannianVolume_effProdShah a₀
  let _ : SecondCountableTopology (TauCeti.WithMetric (effProdShahMetric a₀)) :=
    (TauCeti.WithMetric.homeomorph (effProdShahMetric a₀)).secondCountableTopology
  have hcons :
      Conservative (effRepFlow u a₀ 1)
        (TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
          (TauCeti.WithMetric (effProdShahMetric a₀))) :=
    (measurePreserving_effRepFlow u a₀ hu 1).conservative
  filter_upwards [hcons.ae_frequently_mem_of_mem_nhds] with z hz
  have hz' : ∀ s ∈ 𝓝 z, ∃ᶠ n : ℕ in atTop, effRepFlow u a₀ (n : ℝ) z ∈ s := by
    intro s hs
    simpa only [effRepFlow_iterate] using hz s hs
  obtain ⟨n, hn_mono, hn_tend⟩ := exists_strictMono_tendsto_of_frequently_nhds hz'
  refine ⟨fun k ↦ (n k : ℝ), Nat.strictMono_cast.comp hn_mono, ?_, hn_tend⟩
  exact tendsto_natCast_atTop_atTop.comp hn_mono.tendsto_atTop

/-- **Theorem `thm:recurrent` (`Body/Results.tex:157-162`, `App-Incompressible.tex:310-325`)
on `TauCeti.WithMetric (effProdShahMetric a₀)`**:
if `u` is harmonic (`IsHarmonicGame u`), then for Shahshahani-almost every initialization $z$,
the effective replicator flow returns arbitrarily close to $z$ along times $t_k \uparrow \infty$. -/
theorem thm_recurrent_effRepFlow (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsHarmonicGame u) :
    ∀ᵐ z ∂TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀)),
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ effRepFlow u a₀ (t k) z) atTop (𝓝 z) :=
  thm_recurrent_effRepFlow_of_isIncompressible u a₀
    ((isHarmonicGame_iff_isIncompressibleGame u a₀).mp hu)

/-- **Lebesgue-null equivalence for `effEwStrategy` (`(RD₀)`)**:
for `volume.restrict (openCornerOfCube a₀)`-almost every `xe ∈ openCornerOfCube a₀`,
the `(RD₀)` trajectory `effEwStrategy a₀ u (logitInverse a₀ xe)` returns arbitrarily close to `xe`
along a strictly increasing sequence $t_k \uparrow \infty$. -/
theorem thm_recurrent_effEwStrategy (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsHarmonicGame u) :
    ∀ᵐ xe ∂(volume.restrict (openCornerOfCube a₀)),
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ effEwStrategy a₀ u (logitInverse a₀ xe) (t k)) atTop (𝓝 xe) := by
  let S : Set (TauCeti.WithMetric (effProdShahMetric a₀)) :=
    {z | ¬ ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ effRepFlow u a₀ (t k) z) atTop (𝓝 z)}
  have hS_vol :
      TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀) (TauCeti.WithMetric (effProdShahMetric a₀)) S =
        0 :=
    ae_iff.mp (thm_recurrent_effRepFlow u a₀ hu)
  let α : TauCeti.WithMetric (effProdShahMetric a₀) :=
    TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)
      ⟨piZero a₀ (profileWeights (barycenterProfile (ι := ι) (A := A))),
        piZero_mem_openCornerOfCube_of_mem a₀ profileWeights_barycenter_mem_interior⟩
  have hsub : S ⊆ (extChartAt 𝓘(ℝ, EffWeights A a₀) α).source := by
    rw [extChartAt_effProdShah_source]; exact Set.subset_univ S
  have h_addHaar : (effWeightsBasis a₀).addHaar
      ((extChartAt 𝓘(ℝ, EffWeights A a₀) α) '' S) = 0 :=
    (TauCeti.riemannianVolume_eq_zero_iff_image_of_subset hsub
      (effWeightsBasis a₀).addHaar).mp hS_vol
  rw [← volume_effWeights_eq_addHaar a₀] at h_addHaar
  have hnull_im :
      ∀ᵐ xe ∂(volume : Measure (EffWeights A a₀)),
        xe ∉ (extChartAt 𝓘(ℝ, EffWeights A a₀) α) '' S := by
    have hcomp :
        {xe : EffWeights A a₀ | ¬xe ∉ (extChartAt 𝓘(ℝ, EffWeights A a₀) α) '' S} =
          (extChartAt 𝓘(ℝ, EffWeights A a₀) α) '' S := by
      ext xe; simp
    rw [ae_iff, hcomp]
    exact h_addHaar
  have hrest_im :
      ∀ᵐ xe ∂(volume.restrict (openCornerOfCube a₀)),
        xe ∉ (extChartAt 𝓘(ℝ, EffWeights A a₀) α) '' S :=
    ae_restrict_of_ae hnull_im
  filter_upwards [ae_restrict_mem (isOpen_openCornerOfCube a₀).measurableSet, hrest_im] with
    xe hxe hnot
  let z : TauCeti.WithMetric (effProdShahMetric a₀) :=
    TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨xe, hxe⟩
  have hz_not : z ∉ S := by
    intro hzS
    apply hnot
    refine ⟨z, hzS, ?_⟩
    exact extChartAt_effProdShah_apply a₀ α z
  obtain ⟨t, ht_mono, ht_top, ht_tend⟩ :
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ effRepFlow u a₀ (t k) z) atTop (𝓝 z) := by
    simpa [S] using hz_not
  refine ⟨t, ht_mono, ht_top, ?_⟩
  have hcont : Continuous
      (fun w : TauCeti.WithMetric (effProdShahMetric a₀) ↦ w.ofWithMetric.1) :=
    continuous_subtype_val.comp TauCeti.WithMetric.continuous_ofWithMetric
  have hlim :
      Tendsto (fun k ↦ (effRepFlow u a₀ (t k) z).ofWithMetric.1) atTop (𝓝 xe) :=
    hcont.continuousAt.tendsto.comp ht_tend
  have htraj : ∀ k : ℕ,
      (effRepFlow u a₀ (t k) z).ofWithMetric.1 = effEwStrategy a₀ u (logitInverse a₀ xe) (t k) := by
    intro k
    have hz_eq : z = TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)
        ⟨effEwStrategy a₀ u (logitInverse a₀ xe) 0,
          effEwStrategy_mem_openCornerOfCube a₀ u (logitInverse a₀ xe) 0⟩ := by
      apply TauCeti.WithMetric.ofWithMetric_injective
      apply Subtype.ext
      change xe = effEwStrategy a₀ u (logitInverse a₀ xe) 0
      rw [effEwStrategy_def, ewStrategy_zero, piZero_logitChoiceProfile_logitInverse a₀ hxe]
    conv_lhs => rw [hz_eq, effRepFlow_eq_effEwStrategy]
  simpa [htraj] using hlim

/-- **Poincaré recurrence for general `(RD₀)` trajectories**:
for `volume.restrict (openCornerOfCube a₀)`-almost every `xe`, every curve `γ : ℝ → EffWeights A a₀`
staying in `openCornerOfCube a₀` and solving `(RD₀)` (`HasDerivAt γ (effRepField u a₀ (γ t)) t`)
from `γ 0 = xe` returns arbitrarily close to `γ 0` along a strictly increasing sequence
$t_k \uparrow \infty$. -/
theorem thm_recurrent_of_hasDerivAt_effRepField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsHarmonicGame u) :
    ∀ᵐ xe ∂(volume.restrict (openCornerOfCube a₀)),
      ∀ γ : ℝ → EffWeights A a₀, (∀ t, γ t ∈ openCornerOfCube a₀) →
        (∀ t, HasDerivAt γ (effRepField u a₀ (γ t)) t) → γ 0 = xe →
          ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
            Tendsto (fun k ↦ γ (t k)) atTop (𝓝 (γ 0)) := by
  filter_upwards [thm_recurrent_effEwStrategy u a₀ hu] with xe hrec γ hγ_mem hγ_deriv h0
  have heq : ∀ s, γ s = effEwStrategy a₀ u (logitInverse a₀ xe) s :=
    eq_effEwStrategy_of_hasDerivAt u a₀ hγ_mem hγ_deriv h0
  rcases hrec with ⟨t, ht_mono, ht_top, ht_tend⟩
  refine ⟨t, ht_mono, ht_top, ?_⟩
  rw [h0]
  simp_rw [heq]
  exact ht_tend

/-- **Poincaré recurrence for `(EW)` in mixed strategy space**:
for `volume.restrict (openCornerOfCube a₀)`-almost every `xe`, the `(EW)` strategy trajectory
`ewStrategy u (logitInverse a₀ xe)` starting at `iotaZero a₀ xe ∈ interiorSimplexWeights` returns
arbitrarily close to `iotaZero a₀ xe` along a strictly increasing sequence $t_k \uparrow \infty$. -/
theorem thm_recurrent_ewStrategy_iotaZero (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsHarmonicGame u) :
    ∀ᵐ xe ∂(volume.restrict (openCornerOfCube a₀)),
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ ewStrategy u (logitInverse a₀ xe) (t k)) atTop
          (𝓝 (iotaZero a₀ xe)) := by
  filter_upwards [thm_recurrent_effEwStrategy u a₀ hu] with xe hrec
  rcases hrec with ⟨t, ht_mono, ht_top, ht_tend⟩
  refine ⟨t, ht_mono, ht_top, ?_⟩
  have hcont : Continuous (iotaZero a₀ : EffWeights A a₀ → Weights ι A) :=
    (contDiff_iotaZero a₀ (n := 0)).continuous
  have him : Tendsto (fun k ↦ iotaZero a₀ (effEwStrategy a₀ u (logitInverse a₀ xe) (t k)))
      atTop (𝓝 (iotaZero a₀ xe)) :=
    hcont.continuousAt.tendsto.comp ht_tend
  simpa only [iotaZero_effEwStrategy] using him

/-- **Theorem `thm:recurrent` (`Body/Results.tex:157-162`) for arbitrary `(RD)` solutions**:
for `volume.restrict (openCornerOfCube a₀)`-almost every effective point `xe` (identifying
$\mathcal{X}^\circ$ via `iotaZero a₀`), every trajectory `x : ℝ → Weights ι A` in
`interiorSimplexWeights` solving `(RD)` (`HasDerivAt x (repField u (x t)) t`) from
`x 0 = iotaZero a₀ xe` returns arbitrarily close to `x 0` along $t_k \uparrow \infty$. -/
theorem thm_recurrent_of_hasDerivAt_repField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsHarmonicGame u) :
    ∀ᵐ xe ∂(volume.restrict (openCornerOfCube a₀)),
      ∀ x : ℝ → Weights ι A, (∀ t, x t ∈ interiorSimplexWeights) →
        (∀ t, HasDerivAt x (repField u (x t)) t) → x 0 = iotaZero a₀ xe →
          ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
            Tendsto (fun k ↦ x (t k)) atTop (𝓝 (x 0)) := by
  filter_upwards [thm_recurrent_ewStrategy_iotaZero u a₀ hu] with xe hrec x hx_mem hx_deriv h0
  let γ : ℝ → EffWeights A a₀ := fun s ↦ piZero a₀ (x s)
  have hγ_mem : ∀ s, γ s ∈ openCornerOfCube a₀ := fun s ↦
    piZero_mem_openCornerOfCube_of_mem a₀ (hx_mem s)
  have hγ_deriv : ∀ s, HasDerivAt γ (effRepField u a₀ (γ s)) s := by
    intro s
    have hd := (piZeroCLM a₀).hasFDerivAt.comp_hasDerivAt s (hx_deriv s)
    refine hd.congr_deriv ?_
    change piZero a₀ (repField u (x s)) = effRepField u a₀ (piZero a₀ (x s))
    exact piZero_repField_eq_effRepField u a₀ fun i ↦ (hx_mem s i).2
  have hγ0 : γ 0 = xe := by
    dsimp only [γ]
    rw [h0, piZero_iotaZero]
  have hγ_eq : ∀ s, γ s = effEwStrategy a₀ u (logitInverse a₀ xe) s :=
    eq_effEwStrategy_of_hasDerivAt u a₀ hγ_mem hγ_deriv hγ0
  have hx_eq : ∀ s, x s = ewStrategy u (logitInverse a₀ xe) s := fun s ↦ by
    have h1 := iotaZero_piZero_eq_self a₀ (fun i ↦ (hx_mem s i).2)
    have h2 : iotaZero a₀ (γ s) = ewStrategy u (logitInverse a₀ xe) s := by
      rw [hγ_eq s, iotaZero_effEwStrategy]
    exact h1.symm.trans h2
  rcases hrec with ⟨t, ht_mono, ht_top, ht_tend⟩
  refine ⟨t, ht_mono, ht_top, ?_⟩
  rw [h0]
  simp_rw [hx_eq]
  exact ht_tend

/-- **Pushforward relative-interior version of `thm:recurrent` directly on $\mathcal{X}^\circ$**:
relative to the pushforward Lebesgue measure
`Measure.map (iotaZero a₀) (volume.restrict (openCornerOfCube a₀))` on `Weights ι A`,
for almost every $x_0 \in \mathcal{X}^\circ$, every `(RD)` trajectory starting at $x(0) = x_0$
returns arbitrarily close to $x_0$ along a strictly increasing sequence $t_k \uparrow \infty$. -/
theorem thm_recurrent_interiorSimplexWeights (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsHarmonicGame u) :
    ∀ᵐ x₀ ∂Measure.map (iotaZero a₀) (volume.restrict (openCornerOfCube a₀)),
      x₀ ∈ interiorSimplexWeights ∧
        ∀ x : ℝ → Weights ι A, (∀ t, x t ∈ interiorSimplexWeights) →
          (∀ t, HasDerivAt x (repField u (x t)) t) → x 0 = x₀ →
            ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
              Tendsto (fun k ↦ x (t k)) atTop (𝓝 x₀) := by
  let S : Set (TauCeti.WithMetric (effProdShahMetric a₀)) :=
    {z | ¬ ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ effRepFlow u a₀ (t k) z) atTop (𝓝 z)}
  have hS_vol :
      TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀) (TauCeti.WithMetric (effProdShahMetric a₀)) S =
        0 :=
    ae_iff.mp (thm_recurrent_effRepFlow u a₀ hu)
  let α : TauCeti.WithMetric (effProdShahMetric a₀) :=
    TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)
      ⟨piZero a₀ (profileWeights (barycenterProfile (ι := ι) (A := A))),
        piZero_mem_openCornerOfCube_of_mem a₀ profileWeights_barycenter_mem_interior⟩
  have hsub : S ⊆ (extChartAt 𝓘(ℝ, EffWeights A a₀) α).source := by
    rw [extChartAt_effProdShah_source]; exact Set.subset_univ S
  have hvol_N : (volume : Measure (EffWeights A a₀))
      ((extChartAt 𝓘(ℝ, EffWeights A a₀) α) '' S) = 0 := by
    rw [volume_effWeights_eq_addHaar a₀]
    exact (TauCeti.riemannianVolume_eq_zero_iff_image_of_subset hsub
      (effWeightsBasis a₀).addHaar).mp hS_vol
  obtain ⟨M, hNM, hM_meas, hM_vol⟩ := exists_measurable_superset_of_null hvol_N
  let G : Set (EffWeights A a₀) := openCornerOfCube a₀ \ M
  have hG_meas : MeasurableSet G := (isOpen_openCornerOfCube a₀).measurableSet.diff hM_meas
  let H : Set (Weights ι A) :=
    {x : Weights ι A | ∀ i, ∑ a : A i, x i a = 1} ∩ ((piZero a₀) ⁻¹' G)
  have hsum_closed : IsClosed {x : Weights ι A | ∀ i, ∑ a : A i, x i a = 1} := by
    have heq : {x : Weights ι A | ∀ i, ∑ a : A i, x i a = 1} =
        ⋂ i : ι, {x : Weights ι A | ∑ a : A i, x i a = 1} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const
  have hH_meas : MeasurableSet H :=
    hsum_closed.measurableSet.inter (hG_meas.preimage (piZeroCLM a₀).continuous.measurable)
  have hH_eq : H = iotaZero a₀ '' G := by
    ext x
    constructor
    · rintro ⟨hx_sum, hx_pi⟩
      exact ⟨piZero a₀ x, hx_pi, iotaZero_piZero_eq_self a₀ hx_sum⟩
    · rintro ⟨xe, hxe, rfl⟩
      exact ⟨sum_iotaZero_eq_one a₀ xe, by simpa [piZero_iotaZero] using hxe⟩
  have hcont : Continuous (iotaZero a₀ : EffWeights A a₀ → Weights ι A) :=
    (contDiff_iotaZero a₀ (n := 0)).continuous
  have hH_ae : ∀ᵐ x₀ ∂Measure.map (iotaZero a₀) (volume.restrict (openCornerOfCube a₀)),
      x₀ ∈ H := by
    rw [ae_iff]
    change (Measure.map (iotaZero a₀) (volume.restrict (openCornerOfCube a₀))) Hᶜ = 0
    rw [Measure.map_apply hcont.measurable hH_meas.compl]
    have hpre : iotaZero a₀ ⁻¹' Hᶜ ∩ openCornerOfCube a₀ ⊆ M := by
      intro xe ⟨hnot, hxe⟩
      by_contra hxeM
      apply hnot
      rw [hH_eq]
      exact ⟨xe, ⟨hxe, hxeM⟩, rfl⟩
    have hrest :
        (volume.restrict (openCornerOfCube a₀)) (iotaZero a₀ ⁻¹' Hᶜ) =
          (volume : Measure (EffWeights A a₀)) (iotaZero a₀ ⁻¹' Hᶜ ∩ openCornerOfCube a₀) :=
      Measure.restrict_apply' (isOpen_openCornerOfCube a₀).measurableSet
    rw [hrest]
    exact measure_mono_null hpre hM_vol
  filter_upwards [hH_ae] with x₀ hx₀
  rw [hH_eq] at hx₀
  rcases hx₀ with ⟨xe, ⟨hxe, hxeM⟩, rfl⟩
  refine ⟨(iotaZero_mem_interiorSimplexWeights_iff a₀ xe).mpr hxe,
    fun x hx_mem hx_deriv h0 ↦ ?_⟩
  let z : TauCeti.WithMetric (effProdShahMetric a₀) :=
    TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨xe, hxe⟩
  have hz_not : z ∉ S := by
    intro hzS
    apply hxeM
    refine hNM ⟨z, hzS, extChartAt_effProdShah_apply a₀ α z⟩
  obtain ⟨t, ht_mono, ht_top, ht_tend⟩ :
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ effRepFlow u a₀ (t k) z) atTop (𝓝 z) := by
    simpa [S] using hz_not
  have hcont_w : Continuous
      (fun w : TauCeti.WithMetric (effProdShahMetric a₀) ↦ w.ofWithMetric.1) :=
    continuous_subtype_val.comp TauCeti.WithMetric.continuous_ofWithMetric
  have hlim_eff :
      Tendsto (fun k ↦ effEwStrategy a₀ u (logitInverse a₀ xe) (t k)) atTop (𝓝 xe) := by
    have hlim :
        Tendsto (fun k ↦ (effRepFlow u a₀ (t k) z).ofWithMetric.1) atTop (𝓝 xe) :=
      hcont_w.continuousAt.tendsto.comp ht_tend
    have htraj : ∀ k : ℕ,
        (effRepFlow u a₀ (t k) z).ofWithMetric.1 =
          effEwStrategy a₀ u (logitInverse a₀ xe) (t k) := by
      intro k
      have hz_eq : z = TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)
          ⟨effEwStrategy a₀ u (logitInverse a₀ xe) 0,
            effEwStrategy_mem_openCornerOfCube a₀ u (logitInverse a₀ xe) 0⟩ := by
        apply TauCeti.WithMetric.ofWithMetric_injective
        apply Subtype.ext
        change xe = effEwStrategy a₀ u (logitInverse a₀ xe) 0
        rw [effEwStrategy_def, ewStrategy_zero, piZero_logitChoiceProfile_logitInverse a₀ hxe]
      conv_lhs => rw [hz_eq, effRepFlow_eq_effEwStrategy]
    simpa [htraj] using hlim
  have hlim_full :
      Tendsto (fun k ↦ ewStrategy u (logitInverse a₀ xe) (t k)) atTop (𝓝 (iotaZero a₀ xe)) := by
    have him : Tendsto (fun k ↦ iotaZero a₀ (effEwStrategy a₀ u (logitInverse a₀ xe) (t k)))
        atTop (𝓝 (iotaZero a₀ xe)) :=
      hcont.continuousAt.tendsto.comp hlim_eff
    simpa only [iotaZero_effEwStrategy] using him
  let γ : ℝ → EffWeights A a₀ := fun s ↦ piZero a₀ (x s)
  have hγ_mem : ∀ s, γ s ∈ openCornerOfCube a₀ := fun s ↦
    piZero_mem_openCornerOfCube_of_mem a₀ (hx_mem s)
  have hγ_deriv : ∀ s, HasDerivAt γ (effRepField u a₀ (γ s)) s := by
    intro s
    have hd := (piZeroCLM a₀).hasFDerivAt.comp_hasDerivAt s (hx_deriv s)
    refine hd.congr_deriv ?_
    change piZero a₀ (repField u (x s)) = effRepField u a₀ (piZero a₀ (x s))
    exact piZero_repField_eq_effRepField u a₀ fun i ↦ (hx_mem s i).2
  have hγ0 : γ 0 = xe := by
    dsimp only [γ]
    rw [h0, piZero_iotaZero]
  have hγ_eq : ∀ s, γ s = effEwStrategy a₀ u (logitInverse a₀ xe) s :=
    eq_effEwStrategy_of_hasDerivAt u a₀ hγ_mem hγ_deriv hγ0
  have hx_eq : ∀ s, x s = ewStrategy u (logitInverse a₀ xe) s := fun s ↦ by
    have h1 := iotaZero_piZero_eq_self a₀ (fun i ↦ (hx_mem s i).2)
    have h2 : iotaZero a₀ (γ s) = ewStrategy u (logitInverse a₀ xe) s := by
      rw [hγ_eq s, iotaZero_effEwStrategy]
    exact h1.symm.trans h2
  refine ⟨t, ht_mono, ht_top, ?_⟩
  simp_rw [hx_eq]
  exact hlim_full

end PoincareRecurrence

end Papers.arxiv_2405_07224

