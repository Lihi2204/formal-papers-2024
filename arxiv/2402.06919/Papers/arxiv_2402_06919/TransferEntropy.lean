module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Dor Tsur, Haim Permuter,
   "TREET: TRansfer Entropy Estimation via Transformers", arXiv:2402.06919 (v1),
   https://arxiv.org/abs/2402.06919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06919.Defs
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Transfer Entropy Stationarity, KL Decomposition, and Markov Directed Information Rate

Formalizes Sections II-B, II-C, III-A, Appendix A, and Appendix C of Omer Luxembourg, Dor Tsur,
and Haim Permuter, *TREET: TRansfer Entropy Estimation via Transformers* (`arXiv:2402.06919v1`),
proved under standard Lean axioms.

## Main declarations

* **Section II-B (Stationarity)**: `IsJointlyStationaryZ.jointLawZXY_processBlock_eq`,
  `IsJointlyStationaryZ.transferEntropy_eq_stationaryTransferEntropy`,
  `IsJointlyStationaryZ.transferEntropyReal_eq_stationaryTransferEntropyReal`,
  `IsJointlyStationaryZ.transferEntropy_self_eq_transferEntropyOrder`,
  `IsJointlyStationaryZ.transferEntropyReal_self_eq_transferEntropyOrderReal`.
* **Section III-A & Appendix C (Lemma 2 — Disintegration KL Decomposition)**:
  `treetKLTermY_eq_condKLDiv`, `treetKLTermYX_eq_condKLDiv`,
  `klDiv_fst_prod_eq_klDiv_map_projZY_add_condMutualInfoMeasure`,
  `mutualInfo_eq_mutualInfo_map_projZY_add_condMutualInfoMeasure`,
  `klDiv_jointLawZXY_prod_eq_klDiv_projZY_add_condMutualInfoRV`,
  `treetKLTermYX_eq_treetKLTermY_add_transferEntropyOrder`, `treetKLTermY_le_treetKLTermYX`,
  `transferEntropyOrderReal_eq_treetKLTermYXReal_sub_treetKLTermYReal`,
  `treetKLTermYReal_le_treetKLTermYXReal`.
* **Section II-C & Appendix A (Stolz–Cesàro Rate & Lemma 1 — Markov Order)**:
  `tendstoDirectedInfoRate_of_tendsto_transferEntropyOrderReal`,
  `directedInfoRate_eq_of_tendsto_transferEntropyOrderReal`,
  `condMutualInfoRV_congr_equiv`, `condMutualInfoRV_prod_left`, `IsJointMarkovOrder`,
  `IsJointMarkovOrder.cmi_eq_of_le`, `tendsto_cesaro_of_eventually_const`,
  `IsJointMarkovOrder.transferEntropyOrder_eq_of_le`,
  `IsJointMarkovOrder.transferEntropyOrderReal_eq_of_le`,
  `IsJointMarkovOrder.tendstoDirectedInfoRate`, `IsJointMarkovOrder.directedInfoRate_eq`,
  `IsJointMarkovOrder.transferEntropyOrderReal_eq_directedInfoRate`.

## Source correspondence

* Section II-B:
  `IsJointlyStationaryZ.transferEntropy_eq_stationaryTransferEntropy`,
  `IsJointlyStationaryZ.transferEntropyReal_eq_stationaryTransferEntropyReal`.
* Section II-C, Lemma 1 & Appendix A:
  `tendstoDirectedInfoRate_of_tendsto_transferEntropyOrderReal`,
  `condMutualInfoRV_prod_left`, `IsJointMarkovOrder`, `IsJointMarkovOrder.cmi_eq_of_le`,
  `IsJointMarkovOrder.transferEntropyOrderReal_eq_directedInfoRate`.
* Section III-A, Lemma 2 & Appendix C: `treetKLTermY_eq_condKLDiv`,
  `treetKLTermYX_eq_condKLDiv`, `treetKLTermYX_eq_treetKLTermY_add_transferEntropyOrder`,
  `transferEntropyOrderReal_eq_treetKLTermYXReal_sub_treetKLTermYReal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_06919

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section II-B: Time-Shift Invariance under Joint Stationarity -/

section Stationarity

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

private def trajectoryWindowMap (k l : ℕ) (traj : ℤ → α × β) :
    ((Fin k → β) × (Fin (l + 1) → α)) × β :=
  ((fun i : Fin k ↦ (traj ((l : ℤ) - (k : ℤ) + (i.1 : ℤ))).2,
    fun j : Fin (l + 1) ↦ (traj (j.1 : ℤ)).1), (traj (l : ℤ)).2)

private theorem measurable_trajectoryWindowMap (k l : ℕ) :
    Measurable (trajectoryWindowMap (α := α) (β := β) k l) :=
  ((measurable_pi_iff.2 fun i ↦
      measurable_snd.comp (measurable_pi_apply ((l : ℤ) - (k : ℤ) + (i.1 : ℤ)))).prodMk
    (measurable_pi_iff.2 fun j ↦ measurable_fst.comp (measurable_pi_apply (j.1 : ℤ)))).prodMk
    (measurable_snd.comp (measurable_pi_apply (l : ℤ)))

/-- Under `IsJointlyStationaryZ X Y P`, the joint law of `((Y_{t-k}^{t-1}, X_{t-l}^t), Y_t)` at
any time `t : ℤ` coincides with its law at `t = l`. -/
theorem IsJointlyStationaryZ.jointLawZXY_processBlock_eq {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {P : Measure Ω} (h : IsJointlyStationaryZ X Y P) (t : ℤ) (k l : ℕ) :
    jointLawZXY (processBlock X t l) (Y t) (processPastWindow Y t k) P =
      jointLawZXY (processBlock X (l : ℤ) l) (Y (l : ℤ)) (processPastWindow Y (l : ℤ) k) P := by
  let s : ℤ := t - (l : ℤ)
  have hms : Measurable (fun ω (r : ℤ) ↦ (X (r + s) ω, Y (r + s) ω)) :=
    measurable_pi_iff.2 fun r ↦ (h.measurable_left (r + s)).prodMk (h.measurable_right (r + s))
  have hmb : Measurable (fun ω (r : ℤ) ↦ (X r ω, Y r ω)) :=
    measurable_pi_iff.2 fun r ↦ (h.measurable_left r).prodMk (h.measurable_right r)
  have hcs : (trajectoryWindowMap k l ∘ fun ω (r : ℤ) ↦ (X (r + s) ω, Y (r + s) ω)) =
      fun ω ↦ ((processPastWindow Y t k ω, processBlock X t l ω), Y t ω) := by
    funext ω; simp only [Function.comp_apply, trajectoryWindowMap, Prod.mk.injEq]
    exact ⟨⟨funext fun _ ↦ congrArg (Y · ω) (by dsimp [s]; ring),
      funext fun _ ↦ congrArg (X · ω) (by dsimp [s]; ring)⟩, congrArg (Y · ω) (by dsimp [s]; ring)⟩
  have hcb : (trajectoryWindowMap k l ∘ fun ω (r : ℤ) ↦ (X r ω, Y r ω)) =
      fun ω ↦ ((processPastWindow Y (l : ℤ) k ω, processBlock X (l : ℤ) l ω), Y (l : ℤ) ω) := by
    funext ω; simp only [Function.comp_apply, trajectoryWindowMap, Prod.mk.injEq]
    exact ⟨⟨funext fun _ ↦ rfl, funext fun _ ↦ congrArg (X · ω) (by ring)⟩, trivial⟩
  rw [jointLawZXY_def, jointLawZXY_def, ← hcs, ← hcb,
    ← Measure.map_map (measurable_trajectoryWindowMap k l) hms, h.map_shift s,
    Measure.map_map (measurable_trajectoryWindowMap k l) hmb]

variable [StandardBorelSpace α] [StandardBorelSpace β]

/-- Under joint stationarity, `transferEntropy` is independent of `t : ℤ`. -/
theorem IsJointlyStationaryZ.transferEntropy_eq_stationaryTransferEntropy {X : ℤ → Ω → α}
    {Y : ℤ → Ω → β} {P : Measure Ω} (h : IsJointlyStationaryZ X Y P) (t : ℤ) (k l : ℕ) :
    transferEntropy X Y P t k l = stationaryTransferEntropy X Y P k l := by
  rw [stationaryTransferEntropy_def, transferEntropy_def, transferEntropy_def,
    condMutualInfoRV_def, condMutualInfoRV_def, h.jointLawZXY_processBlock_eq t k l]

/-- Under joint stationarity, `transferEntropyReal` equals `stationaryTransferEntropyReal`. -/
theorem IsJointlyStationaryZ.transferEntropyReal_eq_stationaryTransferEntropyReal {X : ℤ → Ω → α}
    {Y : ℤ → Ω → β} {P : Measure Ω} (h : IsJointlyStationaryZ X Y P) (t : ℤ) (k l : ℕ) :
    transferEntropyReal X Y P t k l = stationaryTransferEntropyReal X Y P k l := by
  rw [transferEntropyReal_def, stationaryTransferEntropyReal_def,
    h.transferEntropy_eq_stationaryTransferEntropy t k l]

/-- Under joint stationarity, `transferEntropy X Y P t l l = transferEntropyOrder X Y P l`. -/
theorem IsJointlyStationaryZ.transferEntropy_self_eq_transferEntropyOrder {X : ℤ → Ω → α}
    {Y : ℤ → Ω → β} {P : Measure Ω} (h : IsJointlyStationaryZ X Y P) (t : ℤ) (l : ℕ) :
    transferEntropy X Y P t l l = transferEntropyOrder X Y P l :=
  h.transferEntropy_eq_stationaryTransferEntropy t l l

/-- Under joint stationarity, `transferEntropyReal` at `(l, l)` equals `transferEntropyOrderReal`.
-/
theorem IsJointlyStationaryZ.transferEntropyReal_self_eq_transferEntropyOrderReal {X : ℤ → Ω → α}
    {Y : ℤ → Ω → β} {P : Measure Ω} (h : IsJointlyStationaryZ X Y P) (t : ℤ) (l : ℕ) :
    transferEntropyReal X Y P t l l = transferEntropyOrderReal X Y P l :=
  h.transferEntropyReal_eq_stationaryTransferEntropyReal t l l

end Stationarity

/-! ### Section III-A & Appendix C: Disintegration KL Decomposition and Lemma 2 -/

section KLDecomposition

private lemma nonempty_of_prob {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] : Nonempty E := by
  by_contra! h
  have h1 : μ univ = 1 := measure_univ
  rw [univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

private lemma klDiv_map_measurableEquiv {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : E ≃ᵐ F) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hmap : ∀ σ : Measure E, (σ.map e).map e.symm = σ := fun σ ↦ by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  simpa only [hmap μ, hmap ν] using klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private lemma measurable_mutualInfo_kernel {γ α β : Type*} [MeasurableSpace γ] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β] (κ : Kernel γ (α × β))
    [IsMarkovKernel κ] : Measurable fun z ↦ mutualInfo (κ z) := by
  have heq : (fun z ↦ mutualInfo (κ z)) = fun z ↦ klDiv (κ z) ((κ.fst ×ₖ κ.snd) z) := by
    ext z; rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]; rfl
  exact heq ▸ Kernel.measurable_klDiv κ (κ.fst ×ₖ κ.snd)

private lemma kernelCMI_condKernel_congr {γ α β : Type*} [MeasurableSpace γ] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty (α × β)]
    {ρ₁ ρ₂ : Measure (γ × (α × β))} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    kernelCondMutualInfo ρ₁.fst ρ₁.condKernel = kernelCondMutualInfo ρ₂.fst ρ₂.condKernel := by
  subst h; rfl

private lemma condMutualInfoMeasure_of_reassocZXY_eq_compProd {γ α β : Type*} [MeasurableSpace γ]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β]
    {ρ : Measure ((γ × α) × β)} [IsProbabilityMeasure ρ] {μZ : Measure γ} [IsFiniteMeasure μZ]
    {κ : Kernel γ (α × β)} [IsMarkovKernel κ] (hreassoc : reassocZXY ρ = μZ ⊗ₘ κ) :
    condMutualInfoMeasure ρ = ∫⁻ z, mutualInfo (κ z) ∂μZ := by
  obtain ⟨⟨⟨_, a₀⟩, b₀⟩⟩ := nonempty_of_prob ρ
  have : Nonempty α := ⟨a₀⟩; have : Nonempty β := ⟨b₀⟩
  rw [condMutualInfoMeasure_eq_kernelCondMutualInfo, kernelCMI_condKernel_congr hreassoc,
    kernelCondMutualInfo_def, Measure.fst_compProd]
  exact lintegral_congr_ae ((condKernel_compProd μZ κ).mono fun _ hz ↦ congrArg mutualInfo hz)

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [StandardBorelSpace β]

/-- **Conditional KL divergence representation of $\mathsf{D}_Y$**: `treetKLTermY Y P refY l`
equals `condKLDiv` of the regular conditional kernel of `(Y^{l-1}, Y_l)` against
`Kernel.const (Fin l → β) refY` integrated over `P.map (processPastWindow Y (l : ℤ) l)`. -/
theorem treetKLTermY_eq_condKLDiv [Nonempty β] {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : ∀ t : ℤ, Measurable (Y t)) (refY : Measure β)
    [IsProbabilityMeasure refY] (l : ℕ) :
    treetKLTermY Y P refY l =
      condKLDiv (P.map (processPastWindow Y (l : ℤ) l))
        (P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, Y (l : ℤ) ω)).condKernel
        (Kernel.const (Fin l → β) refY) := by
  have hZ := measurable_processPastWindow hY (l : ℤ) l
  let μZY : Measure ((Fin l → β) × β) :=
    P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, Y (l : ℤ) ω)
  let μZ : Measure (Fin l → β) := P.map (processPastWindow Y (l : ℤ) l)
  have _ : IsProbabilityMeasure μZY :=
    (Measure.isProbabilityMeasure_map_iff (hZ.prodMk (hY (l : ℤ))).aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hfst : μZY.fst = μZ := by
    rw [Measure.fst, Measure.map_map measurable_fst (hZ.prodMk (hY (l : ℤ)))]; rfl
  have hdis : μZ ⊗ₘ μZY.condKernel = μZY := hfst ▸ μZY.disintegrate μZY.condKernel
  rw [treetKLTermY_def, condKLDiv_eq_klDiv_compProd, hdis, Measure.compProd_const]

/-- **Conditional KL divergence representation of $\mathsf{D}_{YX}$**: `treetKLTermYX X Y P refY l`
equals `condKLDiv` of the regular conditional kernel of `((Y^{l-1}, X^l), Y_l)` against
`Kernel.const _ refY` integrated over `P.map (Y^{l-1}, X^l)`. -/
theorem treetKLTermYX_eq_condKLDiv [Nonempty β] {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t : ℤ, Measurable (X t)) (hY : ∀ t : ℤ, Measurable (Y t))
    (refY : Measure β) [IsProbabilityMeasure refY] (l : ℕ) :
    treetKLTermYX X Y P refY l =
      condKLDiv (P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, processBlock X (l : ℤ) l ω))
        (jointLawZXY (processBlock X (l : ℤ) l) (Y (l : ℤ))
          (processPastWindow Y (l : ℤ) l) P).condKernel
        (Kernel.const ((Fin l → β) × (Fin (l + 1) → α)) refY) := by
  have hB := measurable_processBlock hX (l : ℤ) l
  have hZ := measurable_processPastWindow hY (l : ℤ) l
  let ρ := jointLawZXY (processBlock X (l : ℤ) l) (Y (l : ℤ)) (processPastWindow Y (l : ℤ) l) P
  let μZX := P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, processBlock X (l : ℤ) l ω)
  have _ : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_jointLawZXY (P := P) hB.aemeasurable (hY (l : ℤ)).aemeasurable
      hZ.aemeasurable
  have _ : IsProbabilityMeasure μZX :=
    (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hB).aemeasurable).2 inferInstance
  have hfst : ρ.fst = μZX := by
    rw [Measure.fst, show ρ = _ from jointLawZXY_def _ _ _ _,
      Measure.map_map measurable_fst ((hZ.prodMk hB).prodMk (hY (l : ℤ)))]; rfl
  have hdis : μZX ⊗ₘ ρ.condKernel = ρ := hfst ▸ ρ.disintegrate ρ.condKernel
  rw [treetKLTermYX_def, condKLDiv_eq_klDiv_compProd, hdis, Measure.compProd_const]

variable [StandardBorelSpace α]

/-- **Unconditional disintegration KL decomposition against a product reference**. -/
theorem klDiv_fst_prod_eq_klDiv_map_projZY_add_condMutualInfoMeasure (ρ : Measure ((γ × α) × β))
    (ν : Measure β) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    klDiv ρ (ρ.fst.prod ν) =
      klDiv (ρ.map projZY) (ρ.fst.fst.prod ν) + condMutualInfoMeasure ρ := by
  let μ : Measure (γ × (α × β)) := reassocZXY ρ
  obtain ⟨⟨_, a₀, b₀⟩⟩ := nonempty_of_prob μ
  have : Nonempty α := ⟨a₀⟩; have : Nonempty β := ⟨b₀⟩
  let κ : Kernel γ (α × β) := μ.condKernel
  have hμ : μ.fst ⊗ₘ κ = μ := μ.disintegrate κ
  have hρ_symm : μ.map MeasurableEquiv.prodAssoc.symm = ρ := by
    rw [show μ = ρ.map MeasurableEquiv.prodAssoc from rfl,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id]
  have hfst : ρ.fst = μ.fst ⊗ₘ κ.fst := by
    rw [Kernel.fst_eq, Measure.compProd_map measurable_fst, hμ, ← hρ_symm, Measure.fst,
      Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.symm.measurable]; rfl
  have hproj : ρ.map projZY = μ.fst ⊗ₘ κ.snd := by
    rw [Kernel.snd_eq, Measure.compProd_map measurable_snd, hμ, ← hρ_symm,
      Measure.map_map measurable_projZY MeasurableEquiv.prodAssoc.symm.measurable]; rfl
  have href : reassocZXY (ρ.fst.prod ν) = μ.fst ⊗ₘ (κ.fst ⊗ₖ Kernel.const (γ × α) ν) := by
    rw [hfst, ← Measure.compProd_const, reassocZXY_def, Measure.compProd_assoc']
  rw [← klDiv_map_measurableEquiv ρ (ρ.fst.prod ν) MeasurableEquiv.prodAssoc,
    ← reassocZXY_def, ← reassocZXY_def, show reassocZXY ρ = μ from rfl, ← hμ, href,
    TauCeti.klDiv_compProd_right]
  have hpoint : (fun z ↦ klDiv (κ z) ((κ.fst ⊗ₖ Kernel.const (γ × α) ν) z)) =
      fun z ↦ klDiv (κ.snd z) (Kernel.const γ ν z) + mutualInfo (κ z) := by
    ext z
    have hp : (κ.fst ⊗ₖ Kernel.const (γ × α) ν) z = (κ z).fst.prod ν := by
      ext s hs; rw [Kernel.compProd_apply hs, Measure.prod_apply hs, Kernel.fst_apply]; rfl
    rw [hp, klDiv_fst_prod_eq_mutualInfo_add (κ z) ν, add_comm, Kernel.snd_apply,
      Kernel.const_apply, Measure.snd]
  rw [hpoint, lintegral_add_left (Kernel.measurable_klDiv κ.snd (Kernel.const γ ν)),
    ← TauCeti.klDiv_compProd_right, Measure.compProd_const, ← hproj, ← fst_reassocZXY ρ,
    condMutualInfoMeasure_of_reassocZXY_eq_compProd hμ.symm]

/-- **Chain rule for mutual information along `projZY`**. -/
theorem mutualInfo_eq_mutualInfo_map_projZY_add_condMutualInfoMeasure (ρ : Measure ((γ × α) × β))
    [IsProbabilityMeasure ρ] :
    mutualInfo ρ = mutualInfo (ρ.map projZY) + condMutualInfoMeasure ρ := by
  have h := klDiv_fst_prod_eq_klDiv_map_projZY_add_condMutualInfoMeasure ρ ρ.snd
  have hfst : (ρ.map projZY).fst = ρ.fst.fst := by
    rw [Measure.fst, Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_projZY,
      Measure.map_map measurable_fst measurable_fst]; rfl
  have hsnd : (ρ.map projZY).snd = ρ.snd := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_projZY]; rfl
  rwa [← mutualInfo_def, ← hfst, ← hsnd, ← mutualInfo_def] at h

/-- **Random-variable KL decomposition of conditional mutual information against `ν`**. -/
theorem klDiv_jointLawZXY_prod_eq_klDiv_projZY_add_condMutualInfoRV {X : Ω → α} {Y : Ω → β}
    {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (ν : Measure β) [IsProbabilityMeasure ν] :
    klDiv (jointLawZXY X Y Z P) ((P.map fun ω ↦ (Z ω, X ω)).prod ν) =
      klDiv (P.map fun ω ↦ (Z ω, Y ω)) ((P.map Z).prod ν) + condMutualInfoRV X Y Z P := by
  have _ := isProbabilityMeasure_jointLawZXY (P := P) hX.aemeasurable hY.aemeasurable
    hZ.aemeasurable
  have hZX := hZ.prodMk hX; have hZXY := hZX.prodMk hY
  have hfst : (jointLawZXY X Y Z P).fst = P.map (fun ω ↦ (Z ω, X ω)) := by
    rw [Measure.fst, jointLawZXY_def, Measure.map_map measurable_fst hZXY]; rfl
  have hfst_fst : (P.map fun ω ↦ (Z ω, X ω)).fst = P.map Z := by
    rw [Measure.fst, Measure.map_map measurable_fst hZX]; rfl
  have hmap : (jointLawZXY X Y Z P).map projZY = P.map (fun ω ↦ (Z ω, Y ω)) := by
    rw [jointLawZXY_def, Measure.map_map measurable_projZY hZXY]; rfl
  have hkey := klDiv_fst_prod_eq_klDiv_map_projZY_add_condMutualInfoMeasure (jointLawZXY X Y Z P) ν
  rwa [hfst, hfst_fst, hmap, ← condMutualInfoRV_def] at hkey

/-- **Additive TREET KL decomposition**: $\mathsf{D}_{YX} = \mathsf{D}_Y + \mathsf{TE}(l)$. -/
theorem treetKLTermYX_eq_treetKLTermY_add_transferEntropyOrder {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ t : ℤ, Measurable (X t))
    (hY : ∀ t : ℤ, Measurable (Y t)) (refY : Measure β) [IsProbabilityMeasure refY] (l : ℕ) :
    treetKLTermYX X Y P refY l = treetKLTermY Y P refY l + transferEntropyOrder X Y P l :=
  klDiv_jointLawZXY_prod_eq_klDiv_projZY_add_condMutualInfoRV
    (measurable_processBlock hX (l : ℤ) l) (hY (l : ℤ))
    (measurable_processPastWindow hY (l : ℤ) l) refY

/-- The first TREET KL term $\mathsf{D}_Y$ never exceeds $\mathsf{D}_{YX}$ in `ℝ≥0∞`. -/
theorem treetKLTermY_le_treetKLTermYX {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t : ℤ, Measurable (X t)) (hY : ∀ t : ℤ, Measurable (Y t))
    (refY : Measure β) [IsProbabilityMeasure refY] (l : ℕ) :
    treetKLTermY Y P refY l ≤ treetKLTermYX X Y P refY l := by
  rw [treetKLTermYX_eq_treetKLTermY_add_transferEntropyOrder hX hY refY l]; exact le_self_add

/-- **Transfer entropy as difference of TREET KL divergences**. -/
theorem transferEntropyOrderReal_eq_treetKLTermYXReal_sub_treetKLTermYReal {X : ℤ → Ω → α}
    {Y : ℤ → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ t : ℤ, Measurable (X t))
    (hY : ∀ t : ℤ, Measurable (Y t)) (refY : Measure β) [IsProbabilityMeasure refY] (l : ℕ)
    (hfin : treetKLTermYX X Y P refY l ≠ ⊤) :
    transferEntropyOrderReal X Y P l =
      treetKLTermYXReal X Y P refY l - treetKLTermYReal Y P refY l := by
  have hd := treetKLTermYX_eq_treetKLTermY_add_transferEntropyOrder (P := P) hX hY refY l
  rw [transferEntropyOrderReal_def, treetKLTermYXReal_def, treetKLTermYReal_def, hd,
    ENNReal.toReal_add (ne_top_of_le_ne_top hfin (hd ▸ le_self_add))
      (ne_top_of_le_ne_top hfin (hd ▸ le_add_self)), add_sub_cancel_left]

/-- Real-valued $\mathsf{D}_Y \le \mathsf{D}_{YX}$ when `treetKLTermYX X Y P refY l ≠ ⊤`. -/
theorem treetKLTermYReal_le_treetKLTermYXReal {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t : ℤ, Measurable (X t)) (hY : ∀ t : ℤ, Measurable (Y t))
    (refY : Measure β) [IsProbabilityMeasure refY] (l : ℕ)
    (hfin : treetKLTermYX X Y P refY l ≠ ⊤) :
    treetKLTermYReal Y P refY l ≤ treetKLTermYXReal X Y P refY l := by
  linarith [transferEntropyOrderReal_eq_treetKLTermYXReal_sub_treetKLTermYReal
    (P := P) hX hY refY l hfin, transferEntropyOrderReal_nonneg X Y P l]

end KLDecomposition

/-! ### Section II-C & Appendix A: Kolmogorov CMI Chain Rule and Lemma 1 -/

section ChainRuleAndMarkovOrder

/-- **Stolz–Cesàro convergence of the directed information rate**: if order-$m$ transfer entropy
converges to `r` as `m → ∞`, then $\frac{1}{n}\mathsf{I}(X^n \to Y^n) \to r$. -/
theorem tendstoDirectedInfoRate_of_tendsto_transferEntropyOrderReal
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β]
    {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω} {r : ℝ}
    (h : Tendsto (transferEntropyOrderReal X Y P) atTop (𝓝 r)) :
    TendstoDirectedInfoRate X Y P r := by
  rw [tendstoDirectedInfoRate_def]
  simpa only [directedInfoReal_def, div_eq_inv_mul] using h.cesaro

/-- If `transferEntropyOrderReal X Y P` converges to `r`, then `directedInfoRate X Y P = r`. -/
theorem directedInfoRate_eq_of_tendsto_transferEntropyOrderReal
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β]
    {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω} {r : ℝ}
    (h : Tendsto (transferEntropyOrderReal X Y P) atTop (𝓝 r)) :
    directedInfoRate X Y P = r :=
  (tendstoDirectedInfoRate_of_tendsto_transferEntropyOrderReal h).directedInfoRate_eq

/-- `condMutualInfoRV` is invariant under measurable equivalences on `X`, `Y`, and `Z`. -/
theorem condMutualInfoRV_congr_equiv {Ω γ γ' α α' β β' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSpace γ'] [MeasurableSpace α] [MeasurableSpace α']
    [StandardBorelSpace α] [StandardBorelSpace α'] [MeasurableSpace β] [MeasurableSpace β']
    [StandardBorelSpace β] [StandardBorelSpace β'] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (eX : α ≃ᵐ α') (eY : β ≃ᵐ β') (eZ : γ ≃ᵐ γ') :
    condMutualInfoRV (fun ω ↦ eX (X ω)) (fun ω ↦ eY (Y ω)) (fun ω ↦ eZ (Z ω)) P =
      condMutualInfoRV X Y Z P := by
  have _ : IsProbabilityMeasure (jointLawZXY X Y Z P) :=
    isProbabilityMeasure_jointLawZXY (P := P) hX.aemeasurable hY.aemeasurable hZ.aemeasurable
  have heXm : Measurable (fun ω ↦ eX (X ω)) := eX.measurable.comp hX
  have heYm : Measurable (fun ω ↦ eY (Y ω)) := eY.measurable.comp hY
  have heZm : Measurable (fun ω ↦ eZ (Z ω)) := eZ.measurable.comp hZ
  have _ : IsProbabilityMeasure
      (jointLawZXY (fun ω ↦ eX (X ω)) (fun ω ↦ eY (Y ω)) (fun ω ↦ eZ (Z ω)) P) :=
    isProbabilityMeasure_jointLawZXY (X := fun ω ↦ eX (X ω)) (Y := fun ω ↦ eY (Y ω))
      (Z := fun ω ↦ eZ (Z ω)) (P := P) heXm.aemeasurable heYm.aemeasurable heZm.aemeasurable
  let μ : Measure (γ × (α × β)) := reassocZXY (jointLawZXY X Y Z P)
  obtain ⟨⟨_, a₀, b₀⟩⟩ := nonempty_of_prob μ
  have : Nonempty α := ⟨a₀⟩; have : Nonempty β := ⟨b₀⟩
  let κ : Kernel γ (α × β) := μ.condKernel
  have hμ : μ.fst ⊗ₘ κ = μ := μ.disintegrate κ
  have heXY : Measurable (Prod.map eX eY) := eX.measurable.prodMap eY.measurable
  have _ : IsMarkovKernel (κ.map (Prod.map eX eY)) := Kernel.IsMarkovKernel.map κ heXY
  let κ' : Kernel γ' (α' × β') := (κ.map (Prod.map eX eY)).comap eZ.symm eZ.symm.measurable
  have hreassoc' : reassocZXY (jointLawZXY (fun ω ↦ eX (X ω)) (fun ω ↦ eY (Y ω))
      (fun ω ↦ eZ (Z ω)) P) = (μ.fst.map eZ) ⊗ₘ κ' := by
    have h1 : reassocZXY (jointLawZXY (fun ω ↦ eX (X ω)) (fun ω ↦ eY (Y ω)) (fun ω ↦ eZ (Z ω)) P) =
        (μ.fst ⊗ₘ κ).map (Prod.map eZ (Prod.map eX eY)) := by
      rw [hμ, show μ = reassocZXY (jointLawZXY X Y Z P) from rfl,
        reassocZXY_jointLawZXY hX.aemeasurable hY.aemeasurable hZ.aemeasurable,
        reassocZXY_jointLawZXY (X := fun ω ↦ eX (X ω)) (Y := fun ω ↦ eY (Y ω))
          (Z := fun ω ↦ eZ (Z ω)) heXm.aemeasurable heYm.aemeasurable heZm.aemeasurable,
        Measure.map_map (eZ.measurable.prodMap heXY) (hZ.prodMk (hX.prodMk hY))]; rfl
    rw [h1]; refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply (eZ.measurable.prodMap heXY) (hs.prod ht),
      show Prod.map eZ (Prod.map eX eY) ⁻¹' (s ×ˢ t) =
        (eZ ⁻¹' s) ×ˢ (Prod.map eX eY ⁻¹' t) from rfl,
      Measure.compProd_apply_prod (eZ.measurable hs) (heXY ht), Measure.compProd_apply_prod hs ht,
      setLIntegral_map hs (Kernel.measurable_coe κ' ht) eZ.measurable]
    exact setLIntegral_congr_fun (eZ.measurable hs) fun z _ ↦ by
      simp only [κ', Kernel.comap_apply, MeasurableEquiv.symm_apply_apply,
        Kernel.map_apply' _ heXY _ ht]
  have hmi_eq : ∀ z : γ, mutualInfo ((κ z).map (Prod.map eX eY)) = mutualInfo (κ z) := fun z ↦ by
    refine le_antisymm (mutualInfo_map_prodMap_le (κ z) eX.measurable eY.measurable) ?_
    have hback : ((κ z).map (Prod.map eX eY)).map (Prod.map eX.symm eY.symm) = κ z := by
      rw [Measure.map_map (eX.symm.measurable.prodMap eY.symm.measurable) heXY]
      have hid : Prod.map (⇑eX.symm) (⇑eY.symm) ∘ Prod.map (⇑eX) (⇑eY) = id := by ext <;> simp
      rw [hid, Measure.map_id]
    calc mutualInfo (κ z)
        = mutualInfo (((κ z).map (Prod.map eX eY)).map (Prod.map eX.symm eY.symm)) := by rw [hback]
      _ ≤ mutualInfo ((κ z).map (Prod.map eX eY)) :=
            mutualInfo_map_prodMap_le _ eX.symm.measurable eY.symm.measurable
  rw [condMutualInfoRV_def, condMutualInfoRV_def,
    condMutualInfoMeasure_of_reassocZXY_eq_compProd hreassoc',
    condMutualInfoMeasure_of_reassocZXY_eq_compProd hμ.symm,
    lintegral_map (measurable_mutualInfo_kernel κ') eZ.measurable]
  exact lintegral_congr fun z ↦ by
    simp only [κ', Kernel.comap_apply, MeasurableEquiv.symm_apply_apply,
      Kernel.map_apply _ heXY, hmi_eq]

/-- **Kolmogorov chain rule for disintegration conditional mutual information**:
$\mathsf{I}_P((U, V); Y \mid W) = \mathsf{I}_P(U; Y \mid W) + \mathsf{I}_P(V; Y \mid (W, U))$. -/
theorem condMutualInfoRV_prod_left {Ω γ α₁ α₂ β : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β] [StandardBorelSpace α₁]
    [StandardBorelSpace α₂] [StandardBorelSpace β] {U : Ω → α₁} {V : Ω → α₂} {Y : Ω → β}
    {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P] (hU : Measurable U) (hV : Measurable V)
    (hY : Measurable Y) (hW : Measurable W) :
    condMutualInfoRV (fun ω ↦ (U ω, V ω)) Y W P =
      condMutualInfoRV U Y W P + condMutualInfoRV V Y (fun ω ↦ (W ω, U ω)) P := by
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have : Nonempty α₁ := ⟨U ω₀⟩; have : Nonempty α₂ := ⟨V ω₀⟩; have : Nonempty β := ⟨Y ω₀⟩
  have _ : IsProbabilityMeasure (jointLawZXY (fun ω ↦ (U ω, V ω)) Y W P) :=
    isProbabilityMeasure_jointLawZXY (X := fun ω ↦ (U ω, V ω)) (Y := Y) (Z := W) (P := P)
      (hU.prodMk hV).aemeasurable hY.aemeasurable hW.aemeasurable
  have _ : IsProbabilityMeasure (jointLawZXY U Y W P) :=
    isProbabilityMeasure_jointLawZXY (P := P) hU.aemeasurable hY.aemeasurable hW.aemeasurable
  have _ : IsProbabilityMeasure (jointLawZXY V Y (fun ω ↦ (W ω, U ω)) P) :=
    isProbabilityMeasure_jointLawZXY (X := V) (Y := Y) (Z := fun ω ↦ (W ω, U ω)) (P := P)
      hV.aemeasurable hY.aemeasurable (hW.prodMk hU).aemeasurable
  let μWU : Measure (γ × α₁) := P.map fun ω ↦ (W ω, U ω)
  have _ : IsProbabilityMeasure μWU :=
    (Measure.isProbabilityMeasure_map_iff (hW.prodMk hU).aemeasurable).2 inferInstance
  let μW : Measure γ := μWU.fst; let κU : Kernel γ α₁ := μWU.condKernel
  have hμWU : μW ⊗ₘ κU = μWU := μWU.disintegrate κU
  let μWUVY : Measure ((γ × α₁) × (α₂ × β)) := P.map fun ω ↦ ((W ω, U ω), (V ω, Y ω))
  have _ : IsProbabilityMeasure μWUVY :=
    (Measure.isProbabilityMeasure_map_iff
      ((hW.prodMk hU).prodMk (hV.prodMk hY)).aemeasurable).2 inferInstance
  have hfst_WUVY : μWUVY.fst = μW ⊗ₘ κU := by
    rw [hμWU, Measure.fst, Measure.map_map measurable_fst ((hW.prodMk hU).prodMk (hV.prodMk hY))]
    rfl
  let κVY : Kernel (γ × α₁) (α₂ × β) := μWUVY.condKernel
  have hμWUVY : (μW ⊗ₘ κU) ⊗ₘ κVY = μWUVY := hfst_WUVY ▸ μWUVY.disintegrate κVY
  have hbase : μW ⊗ₘ (κU ⊗ₖ κVY) = P.map fun ω ↦ (W ω, (U ω, (V ω, Y ω))) := by
    rw [← Measure.compProd_assoc', hμWUVY,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hW.prodMk hU).prodMk (hV.prodMk hY))]
    rfl
  let κUVY : Kernel γ ((α₁ × α₂) × β) := (κU ⊗ₖ κVY).map MeasurableEquiv.prodAssoc.symm
  let κUY : Kernel γ (α₁ × β) := (κU ⊗ₖ κVY).map (Prod.map id Prod.snd)
  have _ := Kernel.IsMarkovKernel.map (κU ⊗ₖ κVY) MeasurableEquiv.prodAssoc.symm.measurable
  have _ := Kernel.IsMarkovKernel.map (κU ⊗ₖ κVY) (measurable_id.prodMap measurable_snd)
  have hrUV : reassocZXY (jointLawZXY (fun ω ↦ (U ω, V ω)) Y W P) = μW ⊗ₘ κUVY := by
    rw [reassocZXY_jointLawZXY (X := fun ω ↦ (U ω, V ω)) (Y := Y) (Z := W)
        (hU.prodMk hV).aemeasurable hY.aemeasurable hW.aemeasurable,
      Measure.compProd_map MeasurableEquiv.prodAssoc.symm.measurable, hbase,
      Measure.map_map (measurable_id.prodMap MeasurableEquiv.prodAssoc.symm.measurable)
        (hW.prodMk (hU.prodMk (hV.prodMk hY)))]; rfl
  have hrU : reassocZXY (jointLawZXY U Y W P) = μW ⊗ₘ κUY := by
    rw [reassocZXY_jointLawZXY hU.aemeasurable hY.aemeasurable hW.aemeasurable,
      Measure.compProd_map (measurable_id.prodMap measurable_snd), hbase,
      Measure.map_map (measurable_id.prodMap (measurable_id.prodMap measurable_snd))
        (hW.prodMk (hU.prodMk (hV.prodMk hY)))]; rfl
  have hrV : reassocZXY (jointLawZXY V Y (fun ω ↦ (W ω, U ω)) P) = (μW ⊗ₘ κU) ⊗ₘ κVY := by
    rw [reassocZXY_jointLawZXY (X := V) (Y := Y) (Z := fun ω ↦ (W ω, U ω))
        hV.aemeasurable hY.aemeasurable (hW.prodMk hU).aemeasurable, hμWUVY]
  rw [condMutualInfoRV_def, condMutualInfoRV_def, condMutualInfoRV_def,
    condMutualInfoMeasure_of_reassocZXY_eq_compProd hrUV,
    condMutualInfoMeasure_of_reassocZXY_eq_compProd hrU,
    condMutualInfoMeasure_of_reassocZXY_eq_compProd hrV,
    Measure.lintegral_compProd (measurable_mutualInfo_kernel κVY),
    ← lintegral_add_left (measurable_mutualInfo_kernel κUY)]
  refine lintegral_congr fun w ↦ ?_
  rw [mutualInfo_eq_mutualInfo_map_projZY_add_condMutualInfoMeasure (κUVY w)]
  have hproj_w : (κUVY w).map projZY = κUY w := by
    rw [Kernel.map_apply _ MeasurableEquiv.prodAssoc.symm.measurable,
      Kernel.map_apply _ (measurable_id.prodMap measurable_snd),
      Measure.map_map measurable_projZY MeasurableEquiv.prodAssoc.symm.measurable]; rfl
  have hreassoc_w : reassocZXY (κUVY w) = (κU w) ⊗ₘ Kernel.sectR κVY w := by
    rw [reassocZXY_def, Kernel.map_apply _ MeasurableEquiv.prodAssoc.symm.measurable,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable
        MeasurableEquiv.prodAssoc.symm.measurable,
      MeasurableEquiv.self_comp_symm, Measure.map_id]
    ext s hs; rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]; rfl
  rw [hproj_w, condMutualInfoMeasure_of_reassocZXY_eq_compProd hreassoc_w]; rfl

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [StandardBorelSpace α] [StandardBorelSpace β]

private def finSplitMeasurableEquiv (E : Type*) [MeasurableSpace E] {a b c : ℕ}
    (hab : a + b = c) : (Fin a → E) × (Fin b → E) ≃ᵐ (Fin c → E) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b ↦ E).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ E) (finSumFinEquiv.trans (finCongr hab)))

/-- Joint Markov order-$l$ property of discrete-time processes `(X, Y)` under `P`. -/
def IsJointMarkovOrder (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (l : ℕ) : Prop :=
  IsJointlyStationaryZ X Y P ∧
    (∀ m : ℕ, l ≤ m →
      condMutualInfoRV (processPastWindow Y 0 (m - l)) (Y (l : ℤ))
        (processPastWindow Y (l : ℤ) l) P = 0) ∧
    (∀ m : ℕ, l ≤ m →
      condMutualInfoRV
        (fun ω ↦ (processPastWindow X 0 (m - l) ω, processPastWindow Y 0 (m - l) ω)) (Y (l : ℤ))
        (fun ω ↦ (processBlock X (l : ℤ) l ω, processPastWindow Y (l : ℤ) l ω)) P = 0)

/-- Definitional characterization of `IsJointMarkovOrder`. -/
theorem isJointMarkovOrder_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (l : ℕ) :
    IsJointMarkovOrder X Y P l ↔
      IsJointlyStationaryZ X Y P ∧
        (∀ m : ℕ, l ≤ m →
          condMutualInfoRV (processPastWindow Y 0 (m - l)) (Y (l : ℤ))
            (processPastWindow Y (l : ℤ) l) P = 0) ∧
        (∀ m : ℕ, l ≤ m →
          condMutualInfoRV
            (fun ω ↦ (processPastWindow X 0 (m - l) ω, processPastWindow Y 0 (m - l) ω))
            (Y (l : ℤ))
            (fun ω ↦ (processBlock X (l : ℤ) l ω, processPastWindow Y (l : ℤ) l ω)) P = 0) :=
  Iff.rfl

/-- Extract joint $\mathbb{Z}$-stationarity from `IsJointMarkovOrder X Y P l`. -/
theorem IsJointMarkovOrder.isJointlyStationaryZ {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    {l : ℕ} (h : IsJointMarkovOrder X Y P l) : IsJointlyStationaryZ X Y P := h.1

/-- Extract $\mathsf{I}_P(Y_{l-m}^{-1}; Y_l \mid Y_0^{l-1}) = 0$ from `IsJointMarkovOrder`. -/
theorem IsJointMarkovOrder.cmi_pastY_eq_zero {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    {l : ℕ} (h : IsJointMarkovOrder X Y P l) {m : ℕ} (hm : l ≤ m) :
    condMutualInfoRV (processPastWindow Y 0 (m - l)) (Y (l : ℤ))
      (processPastWindow Y (l : ℤ) l) P = 0 := h.2.1 m hm

/-- Extract $\mathsf{I}_P((X_{l-m}^{-1}, Y_{l-m}^{-1}); Y_l \mid (X_0^l, Y_0^{l-1})) = 0$. -/
theorem IsJointMarkovOrder.cmi_pastXY_eq_zero {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    {l : ℕ} (h : IsJointMarkovOrder X Y P l) {m : ℕ} (hm : l ≤ m) :
    condMutualInfoRV
      (fun ω ↦ (processPastWindow X 0 (m - l) ω, processPastWindow Y 0 (m - l) ω)) (Y (l : ℤ))
      (fun ω ↦ (processBlock X (l : ℤ) l ω, processPastWindow Y (l : ℤ) l ω)) P = 0 := h.2.2 m hm

/-- **Order-$l$ Markov invariance of conditional mutual information**: under `IsJointMarkovOrder`,
$\mathsf{I}_P(X_{l-m}^l; Y_l \mid Y_{l-m}^{l-1}) = \mathsf{I}_P(X_0^l; Y_l \mid Y_0^{l-1})$ for
every $m \ge l$. -/
theorem IsJointMarkovOrder.cmi_eq_of_le {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℕ} (h : IsJointMarkovOrder X Y P l) {m : ℕ} (hm : l ≤ m) :
    condMutualInfoRV (processBlock X (l : ℤ) m) (Y (l : ℤ)) (processPastWindow Y (l : ℤ) m) P =
      condMutualInfoRV (processBlock X (l : ℤ) l) (Y (l : ℤ))
        (processPastWindow Y (l : ℤ) l) P := by
  have hX := h.isJointlyStationaryZ.measurable_left
  have hY := h.isJointlyStationaryZ.measurable_right
  let X' := processPastWindow X 0 (m - l); let X₀ := processBlock X (l : ℤ) l
  let Z' := processPastWindow Y 0 (m - l); let Z₀ := processPastWindow Y (l : ℤ) l
  let Y₀ := Y (l : ℤ)
  have hX' := measurable_processPastWindow hX 0 (m - l)
  have hX₀ := measurable_processBlock hX (l : ℤ) l
  have hZ' := measurable_processPastWindow hY 0 (m - l)
  have hZ₀ := measurable_processPastWindow hY (l : ℤ) l
  have hml1 : (m - l) + (l + 1) = m + 1 := by omega
  have hml : (m - l) + l = m := by omega
  let eX := MeasurableEquiv.prodComm.trans (finSplitMeasurableEquiv α hml1)
  let eZ := MeasurableEquiv.prodComm.trans (finSplitMeasurableEquiv β hml)
  have heX_symm : (fun ω ↦ eX.symm (processBlock X (l : ℤ) m ω)) = fun ω ↦ (X₀ ω, X' ω) := by
    funext ω; refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · change processBlock X (l : ℤ) m ω (finCongr hml1 (finSumFinEquiv (.inr j))) = X₀ ω j
      simp only [finCongr_apply, finSumFinEquiv_apply_right, X₀, processBlock_apply,
        Fin.val_cast, Fin.val_natAdd]; exact congrArg (X · ω) (by omega)
    · change processBlock X (l : ℤ) m ω (finCongr hml1 (finSumFinEquiv (.inl i))) = X' ω i
      simp only [finCongr_apply, finSumFinEquiv_apply_left, X', processBlock_apply,
        processPastWindow_apply, Fin.val_cast, Fin.val_castAdd]; exact congrArg (X · ω) (by omega)
  have heZ_symm : (fun ω ↦ eZ.symm (processPastWindow Y (l : ℤ) m ω)) = fun ω ↦ (Z₀ ω, Z' ω) := by
    funext ω; refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · change processPastWindow Y (l : ℤ) m ω (finCongr hml (finSumFinEquiv (.inr j))) = Z₀ ω j
      simp only [finCongr_apply, finSumFinEquiv_apply_right, Z₀, processPastWindow_apply,
        Fin.val_cast, Fin.val_natAdd]; exact congrArg (Y · ω) (by omega)
    · change processPastWindow Y (l : ℤ) m ω (finCongr hml (finSumFinEquiv (.inl i))) = Z' ω i
      simp only [finCongr_apply, finSumFinEquiv_apply_left, Z', processPastWindow_apply,
        Fin.val_cast, Fin.val_castAdd]; exact congrArg (Y · ω) (by omega)
  have hway1 : condMutualInfoRV (fun ω ↦ (Z' ω, (X₀ ω, X' ω))) Y₀ Z₀ P =
      condMutualInfoRV (processBlock X (l : ℤ) m) Y₀ (processPastWindow Y (l : ℤ) m) P := by
    rw [condMutualInfoRV_prod_left hZ' (hX₀.prodMk hX') (hY _) hZ₀,
      h.cmi_pastY_eq_zero hm, zero_add, ← heX_symm, ← heZ_symm]
    exact condMutualInfoRV_congr_equiv (measurable_processBlock hX (l : ℤ) m) (hY _)
      (measurable_processPastWindow hY (l : ℤ) m) eX.symm (MeasurableEquiv.refl β) eZ.symm
  have hway2 : condMutualInfoRV (fun ω ↦ (Z' ω, (X₀ ω, X' ω))) Y₀ Z₀ P =
      condMutualInfoRV X₀ Y₀ Z₀ P := by
    have hperm : condMutualInfoRV (fun ω ↦ (Z' ω, (X₀ ω, X' ω))) Y₀ Z₀ P =
        condMutualInfoRV (fun ω ↦ (X₀ ω, (X' ω, Z' ω))) Y₀ Z₀ P :=
      (condMutualInfoRV_congr_equiv (hZ'.prodMk (hX₀.prodMk hX')) (hY _) hZ₀
        (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc)
        (MeasurableEquiv.refl β) (MeasurableEquiv.refl _)).symm
    have hswap : condMutualInfoRV (fun ω ↦ (X' ω, Z' ω)) Y₀ (fun ω ↦ (Z₀ ω, X₀ ω)) P =
        condMutualInfoRV (fun ω ↦ (X' ω, Z' ω)) Y₀ (fun ω ↦ (X₀ ω, Z₀ ω)) P :=
      (condMutualInfoRV_congr_equiv (hX'.prodMk hZ') (hY _) (hZ₀.prodMk hX₀)
        (MeasurableEquiv.refl _) (MeasurableEquiv.refl β) MeasurableEquiv.prodComm).symm
    rw [hperm, condMutualInfoRV_prod_left hX₀ (hX'.prodMk hZ') (hY _) hZ₀, hswap,
      h.cmi_pastXY_eq_zero hm, add_zero]
  exact hway1.symm.trans hway2

/-- **Cesàro convergence for eventually constant sequences**. -/
theorem tendsto_cesaro_of_eventually_const {a : ℕ → ℝ} {l : ℕ} {c : ℝ}
    (ha : ∀ m : ℕ, l ≤ m → a m = c) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, a i) / (n : ℝ)) atTop (𝓝 c) := by
  have htend : Tendsto a atTop (𝓝 c) := tendsto_const_nhds.congr'
    (by filter_upwards [eventually_ge_atTop l] with m hm; exact (ha m hm).symm)
  simpa only [div_eq_inv_mul] using htend.cesaro

/-- Under `IsJointMarkovOrder X Y P l`, `transferEntropyOrder` is constant for all `m ≥ l`. -/
theorem IsJointMarkovOrder.transferEntropyOrder_eq_of_le {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] {l : ℕ} (h : IsJointMarkovOrder X Y P l) {m : ℕ}
    (hm : l ≤ m) : transferEntropyOrder X Y P m = transferEntropyOrder X Y P l :=
  (h.isJointlyStationaryZ.transferEntropy_eq_stationaryTransferEntropy (l : ℤ) m m).symm.trans
    (h.cmi_eq_of_le hm)

/-- Under `IsJointMarkovOrder X Y P l`, `transferEntropyOrderReal` is constant for `m ≥ l`. -/
theorem IsJointMarkovOrder.transferEntropyOrderReal_eq_of_le {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] {l : ℕ} (h : IsJointMarkovOrder X Y P l) {m : ℕ}
    (hm : l ≤ m) : transferEntropyOrderReal X Y P m = transferEntropyOrderReal X Y P l := by
  rw [transferEntropyOrderReal_def, transferEntropyOrderReal_def,
    h.transferEntropyOrder_eq_of_le hm]

/-- Under `IsJointMarkovOrder X Y P l`, $\frac{1}{n}\mathsf{I}(X^n \to Y^n)$ converges to
`transferEntropyOrderReal X Y P l`. -/
theorem IsJointMarkovOrder.tendstoDirectedInfoRate {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℕ} (h : IsJointMarkovOrder X Y P l) :
    TendstoDirectedInfoRate X Y P (transferEntropyOrderReal X Y P l) := by
  rw [tendstoDirectedInfoRate_def]; simp_rw [directedInfoReal_def]
  exact tendsto_cesaro_of_eventually_const fun _ hm ↦ h.transferEntropyOrderReal_eq_of_le hm

/-- Under `IsJointMarkovOrder X Y P l`, `directedInfoRate` equals `transferEntropyOrderReal`. -/
theorem IsJointMarkovOrder.directedInfoRate_eq {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℕ} (h : IsJointMarkovOrder X Y P l) :
    directedInfoRate X Y P = transferEntropyOrderReal X Y P l :=
  h.tendstoDirectedInfoRate.directedInfoRate_eq

/-- Under `IsJointMarkovOrder X Y P l`, `transferEntropyOrderReal X Y P m = directedInfoRate X Y P`
for all `m ≥ l`. -/
theorem IsJointMarkovOrder.transferEntropyOrderReal_eq_directedInfoRate {X : ℤ → Ω → α}
    {Y : ℤ → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] {l : ℕ}
    (h : IsJointMarkovOrder X Y P l) {m : ℕ} (hm : l ≤ m) :
    transferEntropyOrderReal X Y P m = directedInfoRate X Y P := by
  rw [h.transferEntropyOrderReal_eq_of_le hm, h.directedInfoRate_eq]

end ChainRuleAndMarkovOrder

end Papers.arxiv_2402_06919
