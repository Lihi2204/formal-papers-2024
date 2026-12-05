module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12199.GameBridge
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Ergodicity Equivalence and Zero-Draw Characterization

Equivalence of ergodicity between the elementary percolation-game PCAs $G_{p,q,r}, E_{r',s'}$
and their envelope counterparts $\widehat{G}_{p,q,r}, \widehat{E}_{r',s'}$ (Lemma 7.1), and
equivalence between zero draw probability in the corresponding $2$-dimensional percolation games
and ergodicity of the associated $1$-dimensional PCAs (Theorem 6) (`arXiv:2405.12199`).
-/

public section

open Function MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2405_12199

/-! ### 1. Elementary `GameState` Clamping and Local Rules -/

/-- Lower clamping map $\hat{\mathcal{A}} \to \mathcal{A}$ sending `D` to `L`. -/
def clampL : EnvelopeState → GameState | .L => .L | .D => .L | .W => .W

/-- Upper clamping map $\hat{\mathcal{A}} \to \mathcal{A}$ sending `D` to `W`. -/
def clampW : EnvelopeState → GameState | .L => .L | .D => .W | .W => .W

@[simp, grind =] lemma clampL_L : clampL .L = .L := by rfl
@[simp, grind =] lemma clampL_D : clampL .D = .L := by rfl
@[simp, grind =] lemma clampL_W : clampL .W = .W := by rfl
@[simp, grind =] lemma clampW_L : clampW .L = .L := by rfl
@[simp, grind =] lemma clampW_D : clampW .D = .W := by rfl
@[simp, grind =] lemma clampW_W : clampW .W = .W := by rfl

lemma clampL_def : clampL = fun a ↦ match a with | .L => .L | .D => .L | .W => .W := by rfl
lemma clampW_def : clampW = fun a ↦ match a with | .L => .L | .D => .W | .W => .W := by rfl
lemma clampL_le_clampW (a : EnvelopeState) : clampL a ≤ clampW a := by cases a <;> decide

@[simp] lemma envelopeEncode_clampL_clampW (a : EnvelopeState) :
    envelopeEncode (clampL a) (clampW a) = a := by cases a <;> rfl
@[simp] lemma clampL_toEnvelope (a : GameState) : clampL a.toEnvelope = a := by cases a <;> rfl
@[simp] lemma clampW_toEnvelope (a : GameState) : clampW a.toEnvelope = a := by cases a <;> rfl

lemma toEnvelope_clampL_of_ne_D {a : EnvelopeState} (ha : a ≠ .D) :
    (clampL a).toEnvelope = a := by cases a <;> simp_all

lemma envelopeEncode_comm (a b : GameState) : envelopeEncode a b = envelopeEncode b a := by
  cases a <;> cases b <;> rfl

/-- Local deterministic update rule for `genBasePCA` driven by a `GenLocalLabel`. -/
def baseGenRule (lbl : GenLocalLabel) (a₀ a₁ : GameState) : GameState :=
  match lbl.1 with
  | .trap => .W | .target => .L
  | .openSite => if (lbl.2.1 = .openEdge ∧ a₀ = .L) ∨ (lbl.2.2 = .openEdge ∧ a₁ = .L)
      then .W else .L

lemma baseGenRule_def (lbl : GenLocalLabel) (a₀ a₁ : GameState) :
    baseGenRule lbl a₀ a₁ = match lbl.1 with
      | .trap => .W | .target => .L
      | .openSite => if (lbl.2.1 = .openEdge ∧ a₀ = .L) ∨ (lbl.2.2 = .openEdge ∧ a₁ = .L)
          then .W else .L := by rfl

/-- Local deterministic update rule for `bondBasePCA` driven by a `BondLocalLabel`. -/
def baseBondRule (lbl : BondLocalLabel) (a₀ a₁ : GameState) : GameState :=
  if (lbl.1 = .target ∨ (lbl.1 = .openSite ∧ a₀ = .L)) ∨
      (lbl.2 = .target ∨ (lbl.2 = .openSite ∧ a₁ = .L)) then .W else .L

lemma baseBondRule_def (lbl : BondLocalLabel) (a₀ a₁ : GameState) : baseBondRule lbl a₀ a₁ =
    if (lbl.1 = .target ∨ (lbl.1 = .openSite ∧ a₀ = .L)) ∨
        (lbl.2 = .target ∨ (lbl.2 = .openSite ∧ a₁ = .L)) then .W else .L := by rfl

lemma baseGenRule_toEnvelope (lbl : GenLocalLabel) (a₀ a₁ : GameState) :
    (baseGenRule lbl a₀ a₁).toEnvelope = localGenRule lbl a₀.toEnvelope a₁.toEnvelope := by
  rcases lbl with ⟨s, e₀, e₁⟩
  cases s <;> cases e₀ <;> cases e₁ <;> cases a₀ <;> cases a₁ <;>
    simp [baseGenRule_def, localGenRule_def]

lemma baseGenRule_anti (lbl : GenLocalLabel) {a₀ a₁ b₀ b₁ : GameState}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) : baseGenRule lbl b₀ b₁ ≤ baseGenRule lbl a₀ a₁ := by
  rcases lbl with ⟨s, e₀, e₁⟩
  cases s <;> cases e₀ <;> cases e₁ <;> cases a₀ <;> cases b₀ <;> cases a₁ <;> cases b₁ <;>
    revert h₀ h₁ <;> simp [baseGenRule_def]

lemma localGenRule_envelopeEncode (lbl : GenLocalLabel) {a₀ a₁ b₀ b₁ : GameState}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    localGenRule lbl (envelopeEncode a₀ b₀) (envelopeEncode a₁ b₁) =
      envelopeEncode (baseGenRule lbl a₀ a₁) (baseGenRule lbl b₀ b₁) := by
  rcases lbl with ⟨s, e₀, e₁⟩
  cases s <;> cases e₀ <;> cases e₁ <;> cases a₀ <;> cases b₀ <;> cases a₁ <;> cases b₁ <;>
    revert h₀ h₁ <;> simp [baseGenRule_def, localGenRule_def]

lemma localGenRule_envelopeEncode_ge (lbl : GenLocalLabel) {a₀ a₁ b₀ b₁ : GameState}
    (h₀ : b₀ ≤ a₀) (h₁ : b₁ ≤ a₁) :
    localGenRule lbl (envelopeEncode a₀ b₀) (envelopeEncode a₁ b₁) =
      envelopeEncode (baseGenRule lbl a₀ a₁) (baseGenRule lbl b₀ b₁) := by
  rw [envelopeEncode_comm a₀ b₀, envelopeEncode_comm a₁ b₁,
    localGenRule_envelopeEncode lbl h₀ h₁, envelopeEncode_comm]

lemma baseBondRule_toEnvelope (lbl : BondLocalLabel) (a₀ a₁ : GameState) :
    (baseBondRule lbl a₀ a₁).toEnvelope = localBondRule lbl a₀.toEnvelope a₁.toEnvelope := by
  rcases lbl with ⟨e₀, e₁⟩
  cases e₀ <;> cases e₁ <;> cases a₀ <;> cases a₁ <;> simp [baseBondRule_def, localBondRule_def]

lemma baseBondRule_anti (lbl : BondLocalLabel) {a₀ a₁ b₀ b₁ : GameState}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) : baseBondRule lbl b₀ b₁ ≤ baseBondRule lbl a₀ a₁ := by
  rcases lbl with ⟨e₀, e₁⟩
  cases e₀ <;> cases e₁ <;> cases a₀ <;> cases b₀ <;> cases a₁ <;> cases b₁ <;>
    revert h₀ h₁ <;> simp [baseBondRule_def]

lemma localBondRule_envelopeEncode (lbl : BondLocalLabel) {a₀ a₁ b₀ b₁ : GameState}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    localBondRule lbl (envelopeEncode a₀ b₀) (envelopeEncode a₁ b₁) =
      envelopeEncode (baseBondRule lbl a₀ a₁) (baseBondRule lbl b₀ b₁) := by
  rcases lbl with ⟨e₀, e₁⟩
  cases e₀ <;> cases e₁ <;> cases a₀ <;> cases b₀ <;> cases a₁ <;> cases b₁ <;>
    revert h₀ h₁ <;> simp [baseBondRule_def, localBondRule_def]

lemma localBondRule_envelopeEncode_ge (lbl : BondLocalLabel) {a₀ a₁ b₀ b₁ : GameState}
    (h₀ : b₀ ≤ a₀) (h₁ : b₁ ≤ a₁) :
    localBondRule lbl (envelopeEncode a₀ b₀) (envelopeEncode a₁ b₁) =
      envelopeEncode (baseBondRule lbl a₀ a₁) (baseBondRule lbl b₀ b₁) := by
  rw [envelopeEncode_comm a₀ b₀, envelopeEncode_comm a₁ b₁,
    localBondRule_envelopeEncode lbl h₀ h₁, envelopeEncode_comm]

lemma genLocalPMF_baseGenRule (p q r : ℝ) (hpqr : GenProbBounds p q r) (a₀ a₁ b : GameState) :
    (genLocalPMF p q r hpqr).toMeasure {l | baseGenRule l a₀ a₁ = b} =
      ENNReal.ofReal ((genBasePCA p q r hpqr).φ a₁ a₀ b) := by
  rw [show {l : GenLocalLabel | baseGenRule l a₀ a₁ = b} =
      {l | localGenRule l a₀.toEnvelope a₁.toEnvelope = b.toEnvelope} by
    ext l; simp [← baseGenRule_toEnvelope, GameState.toEnvelope_injective.eq_iff],
    genLocalPMF_localGenRule p q r hpqr]; rfl

lemma bondLocalPMF_baseBondRule (r' s' : ℝ) (hrs : BondProbBounds r' s') (a₀ a₁ b : GameState) :
    (bondLocalPMF r' s' hrs).toMeasure {l | baseBondRule l a₀ a₁ = b} =
      ENNReal.ofReal ((bondBasePCA r' s' hrs).φ a₁ a₀ b) := by
  rw [show {l : BondLocalLabel | baseBondRule l a₀ a₁ = b} =
      {l | localBondRule l a₀.toEnvelope a₁.toEnvelope = b.toEnvelope} by
    ext l; simp [← baseBondRule_toEnvelope, GameState.toEnvelope_injective.eq_iff],
    bondLocalPMF_localBondRule r' s' hrs]; rfl

/-! ### 2. Monotone Common-Random-Label Coupling Engine -/

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma pm_map_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : ProbabilityMeasure α) {f : α → β} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext <| by
    change ((μ.map f).map g : Measure γ) = (μ.map (g ∘ f) : Measure γ)
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

private lemma pm_map_id {α : Type*} [MeasurableSpace α] (μ : ProbabilityMeasure α) :
    μ.map id = μ :=
  Subtype.ext <| by change (μ.map id : Measure α) = μ; simp [ProbabilityMeasure.toMeasure_map]

private lemma pm_real_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) {f : α → β} (hf : Measurable f) {s : Set β}
    (hs : MeasurableSet s) :
    (μ.map f : Measure β).real s = (μ : Measure α).real (f ⁻¹' s) := by
  rw [ProbabilityMeasure.toMeasure_map, measureReal_def, measureReal_def, Measure.map_apply hf hs]

private lemma measureReal_iUnion_fintype_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [IsFiniteMeasure μ] (f : ι → Set α) :
    μ.real (⋃ i, f i) ≤ ∑ i, μ.real (f i) := by
  simp_rw [measureReal_def]; rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ _)
    (measure_iUnion_fintype_le _ _)

private lemma measure_eq_of_finset_pi {A : Type*} [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {μ₁ μ₂ : Measure (ℤ → A)} [IsFiniteMeasure μ₁]
    (h : ∀ (I : Finset ℤ) (t : ℤ → Set A), μ₁ ((I : Set ℤ).pi t) = μ₂ ((I : Set ℤ).pi t)) :
    μ₁ = μ₂ := by
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders _) (fun _ ↦ Set.univ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (Set.iUnion_const _)
    (fun _ ↦ (mem_measurableCylinders _).2 ⟨∅, Set.univ, .univ, rfl⟩)
    (fun _ ↦ measure_ne_top _ _) fun s hs ↦ ?_
  obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders s).mp hs
  have hmI : Measurable (I.restrict (π := fun _ : ℤ ↦ A)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
  change μ₁ (I.restrict ⁻¹' S) = μ₂ (I.restrict ⁻¹' S)
  rw [← Measure.map_apply hmI (MeasurableSet.of_discrete (s := S)),
    ← Measure.map_apply hmI (MeasurableSet.of_discrete (s := S))]
  congr 1; refine measure_eq_of_singleton_finite fun b ↦ ?_
  rw [Measure.map_apply hmI (measurableSet_singleton b),
    Measure.map_apply hmI (measurableSet_singleton b),
    show (I.restrict (π := fun _ : ℤ ↦ A)) ⁻¹' {b} =
        (I : Set ℤ).pi (fun x ↦ if hx : x ∈ I then {b ⟨x, hx⟩} else Set.univ) by
      ext ξ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
        funext_iff, Finset.restrict, Subtype.forall]
      exact ⟨fun h i hi ↦ by simp [hi, h i hi], fun h i hi ↦ by simpa [hi] using h i hi⟩]
  exact h I _

private noncomputable def diracCfg {A : Type*} [MeasurableSpace A] (a : A) :
    ProbabilityMeasure (ℤ → A) := ⟨Measure.dirac (fun _ ↦ a), inferInstance⟩

private lemma pm_map_const_diracCfg {α A : Type*} [MeasurableSpace α] [MeasurableSpace A]
    (μ : ProbabilityMeasure α) (a : A) : μ.map (fun _ ↦ fun _ : ℤ ↦ a) = diracCfg a :=
  Subtype.ext <| by
    change (μ.map (fun _ ↦ fun _ : ℤ ↦ a) : Measure (ℤ → A)) = diracCfg a
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_const, measure_univ, one_smul]; rfl

private lemma isTransInvariant_diracCfg {A : Type*} [MeasurableSpace A] (a : A) :
    IsTransInvariant (diracCfg a) := fun y ↦ Subtype.ext <| by
  change ((diracCfg a).map (shift1D y) : Measure (ℤ → A)) = diracCfg a
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (shift1D y) (Measure.dirac fun _ ↦ a) = Measure.dirac fun _ ↦ a
  rw [Measure.map_dirac' (measurable_shift1D y)]; rfl

private lemma measurable_infinitePi_of_measurable {Ω ι A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] (μ : Ω → ι → Measure A)
    [∀ η x, IsProbabilityMeasure (μ η x)]
    (hm : ∀ (x : ι) (t : Set A), MeasurableSet t → Measurable (fun η ↦ μ η x t)) :
    Measurable (fun η ↦ Measure.infinitePi (μ η)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_measurableCylinders (α := fun _ : ι ↦ A)).symm isPiSystem_measurableCylinders ?_
  intro s hs; obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  have hmeas_pi : Measurable (fun η : Ω ↦ Measure.pi (fun i : I ↦ μ η i.1)) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_pi (α := fun _ : I ↦ A)).symm isPiSystem_pi ?_
    rintro B ⟨t, ht_meas, rfl⟩
    rw [show (fun η : Ω ↦ Measure.pi (fun i : I ↦ μ η i.1) (Set.univ.pi t)) =
        fun η ↦ ∏ i : I, μ η i.1 (t i) from funext fun η ↦ Measure.pi_pi _ t]
    exact Finset.measurable_prod Finset.univ (fun i _ ↦ hm i.1 (t i) (ht_meas i (Set.mem_univ i)))
  rw [show (fun η : Ω ↦ Measure.infinitePi (μ η) (cylinder I S)) =
      fun η ↦ Measure.pi (fun i : I ↦ μ η i.1) S from
    funext fun η ↦ Measure.infinitePi_cylinder (μ η) hS]
  exact (Measure.measurable_coe hS).comp hmeas_pi

private def flipCfgEquiv (k : ℕ) : (Fin k → (ℤ → GameState)) ≃ᵐ (ℤ → (Fin k → GameState)) where
  toFun η x i := η i x; invFun ξ i x := ξ x i; left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.2 fun x ↦ measurable_pi_iff.2 fun i ↦
    (measurable_pi_apply x).comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun x ↦
    (measurable_pi_apply i).comp (measurable_pi_apply x)

/-- Coupled update of `k` configurations on $\mathcal{A}^{\mathbb{Z}}$ driven by a shared
i.i.d. label field `l : ℤ → L`. -/
def coupledUpdate {L : Type*} (baseRule : L → GameState → GameState → GameState)
    (k : ℕ) (η : Fin k → (ℤ → GameState)) (l : ℤ → L) (i : Fin k) (x : ℤ) : GameState :=
  baseRule (l x) (η i x) (η i (x + 1))

@[simp, grind =] lemma coupledUpdate_apply {L : Type*}
    (baseRule : L → GameState → GameState → GameState)
    (k : ℕ) (η : Fin k → (ℤ → GameState)) (l : ℤ → L) (i : Fin k) (x : ℤ) :
    coupledUpdate baseRule k η l i x = baseRule (l x) (η i x) (η i (x + 1)) := by rfl

lemma coupledUpdate_def {L : Type*} (baseRule : L → GameState → GameState → GameState)
    (k : ℕ) (η : Fin k → (ℤ → GameState)) (l : ℤ → L) :
    coupledUpdate baseRule k η l = fun i x ↦ baseRule (l x) (η i x) (η i (x + 1)) := by rfl

/-- Coupled one-step transition measure on `(Fin k → (ℤ → GameState))` from configuration `η`. -/
noncomputable def coupledNextMeasure {L : Type*} [MeasurableSpace L] (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) (k : ℕ)
    (η : Fin k → (ℤ → GameState)) : Measure (Fin k → (ℤ → GameState)) :=
  (Measure.infinitePi (fun _ : ℤ ↦ lPMF.toMeasure)).map (coupledUpdate baseRule k η)

lemma coupledNextMeasure_def {L : Type*} [MeasurableSpace L] (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) (k : ℕ)
    (η : Fin k → (ℤ → GameState)) :
    coupledNextMeasure lPMF baseRule k η =
      (Measure.infinitePi (fun _ : ℤ ↦ lPMF.toMeasure)).map (coupledUpdate baseRule k η) := by rfl

section CouplingOps

variable {L : Type*} [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]

private lemma measurable_coupledUpdate (baseRule : L → GameState → GameState → GameState)
    (k : ℕ) (η : Fin k → (ℤ → GameState)) : Measurable (coupledUpdate baseRule k η) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun x ↦
    (measurable_of_finite fun a : L ↦ baseRule a (η i x) (η i (x + 1))).comp
      (measurable_pi_apply x)

private lemma instIsProbabilityMeasureCoupledNextMeasure (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) (k : ℕ)
    (η : Fin k → (ℤ → GameState)) : IsProbabilityMeasure (coupledNextMeasure lPMF baseRule k η) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_coupledUpdate baseRule k η).aemeasurable).2 inferInstance

private lemma measurable_coupledNextMeasure (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) (k : ℕ) :
    Measurable (coupledNextMeasure lPMF baseRule k) := by
  let loc (η : Fin k → (ℤ → GameState)) (x : ℤ) (a : L) (i : Fin k) : GameState :=
    baseRule a (η i x) (η i (x + 1))
  have hpi (η : Fin k → (ℤ → GameState)) : coupledNextMeasure lPMF baseRule k η =
      (Measure.infinitePi (fun x ↦ lPMF.toMeasure.map (loc η x))).map (flipCfgEquiv k).symm := by
    have hm_loc : Measurable (fun (l : ℤ → L) (x : ℤ) ↦ loc η x (l x)) :=
      measurable_pi_iff.2 fun x ↦ (measurable_of_finite (loc η x)).comp (measurable_pi_apply x)
    rw [coupledNextMeasure_def,
      show coupledUpdate baseRule k η = (flipCfgEquiv k).symm ∘ (fun l x ↦ loc η x (l x)) from rfl,
      ← Measure.map_map (flipCfgEquiv k).symm.measurable hm_loc,
      Measure.infinitePi_map_pi (μ := fun _ : ℤ ↦ lPMF.toMeasure)
        (fun x ↦ measurable_of_finite (loc η x))]
  have hm_inf : Measurable (fun η ↦ Measure.infinitePi (fun x ↦ lPMF.toMeasure.map (loc η x))) := by
    refine @measurable_infinitePi_of_measurable (Fin k → (ℤ → GameState)) ℤ (Fin k → GameState) _ _
      (fun η x ↦ lPMF.toMeasure.map (loc η x))
      (fun η x ↦ (Measure.isProbabilityMeasure_map_iff
        (measurable_of_finite (loc η x)).aemeasurable).2 inferInstance) (fun x t _ ↦ ?_)
    have hpair : Measurable (fun η : Fin k → (ℤ → GameState) ↦
        (fun i : Fin k ↦ η i x, fun i : Fin k ↦ η i (x + 1))) :=
      (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply x).comp (measurable_pi_apply i)).prodMk
        (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply (x + 1)).comp (measurable_pi_apply i))
    exact (measurable_of_finite fun p : (Fin k → GameState) × (Fin k → GameState) ↦
      lPMF.toMeasure.map (fun a i ↦ baseRule a (p.1 i) (p.2 i)) t).comp hpair
  refine Measure.measurable_measure.2 fun s hs ↦ ?_
  rw [show (fun η ↦ coupledNextMeasure lPMF baseRule k η s) = fun η ↦
      Measure.infinitePi (fun x ↦ lPMF.toMeasure.map (loc η x)) ((flipCfgEquiv k).symm ⁻¹' s) from
    funext fun η ↦ by rw [hpi η, Measure.map_apply (flipCfgEquiv k).symm.measurable hs]]
  exact (Measure.measurable_coe ((flipCfgEquiv k).symm.measurable hs)).comp hm_inf

/-- Coupled one-step Markov operator on `ProbabilityMeasure (Fin k → (ℤ → GameState))`. -/
noncomputable def coupledStep (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) (k : ℕ)
    (μ : ProbabilityMeasure (Fin k → (ℤ → GameState))) :
    ProbabilityMeasure (Fin k → (ℤ → GameState)) :=
  ⟨(μ : Measure _).bind (coupledNextMeasure lPMF baseRule k),
    isProbabilityMeasure_bind (measurable_coupledNextMeasure lPMF baseRule k).aemeasurable
      (Eventually.of_forall fun η ↦ instIsProbabilityMeasureCoupledNextMeasure lPMF baseRule k η)⟩

lemma coe_coupledStep (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) (k : ℕ)
    (μ : ProbabilityMeasure (Fin k → (ℤ → GameState))) :
    ((coupledStep lPMF baseRule k μ : ProbabilityMeasure _) :
        Measure (Fin k → (ℤ → GameState))) =
      (μ : Measure _).bind (coupledNextMeasure lPMF baseRule k) := by rfl

private lemma coupledStep_map_siteFun {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (lPMF : PMF L) (baseRule : L → GameState → GameState → GameState)
    (rule : L → A → A → A) (F : OneDimPCA A)
    (hpmf : ∀ a₀ a₁ b, lPMF.toMeasure {l | rule l a₀ a₁ = b} = ENNReal.ofReal (F.φ a₀ a₁ b))
    (k : ℕ) (g : (Fin k → GameState) → A) (μ : ProbabilityMeasure (Fin k → (ℤ → GameState)))
    (P : (Fin k → (ℤ → GameState)) → Prop)
    (hP : ∀ᵐ η ∂(μ : Measure (Fin k → (ℤ → GameState))), P η)
    (hcompat : ∀ η, P η → ∀ l x, g (fun i ↦ baseRule l (η i x) (η i (x + 1))) =
      rule l (g (fun i ↦ η i x)) (g (fun i ↦ η i (x + 1)))) :
    (coupledStep lPMF baseRule k μ).map (fun η x ↦ g (fun i ↦ η i x)) =
      F.step (μ.map (fun η x ↦ g (fun i ↦ η i x))) := by
  let φ : (Fin k → (ℤ → GameState)) → (ℤ → A) := fun η x ↦ g (fun i ↦ η i x)
  have hmφ : Measurable φ := measurable_pi_iff.2 fun x ↦
    (measurable_of_finite g).comp (measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply x).comp (measurable_pi_apply i))
  refine Subtype.ext ?_
  change ((coupledStep lPMF baseRule k μ).map φ : Measure (ℤ → A)) = F.step (μ.map φ)
  rw [ProbabilityMeasure.toMeasure_map, coe_coupledStep,
    Measure.map_bind (measurable_coupledNextMeasure lPMF baseRule k).aemeasurable hmφ.aemeasurable,
    F.coe_step, ProbabilityMeasure.toMeasure_map,
    Measure.bind_map hmφ.aemeasurable F.kernel.aemeasurable]
  refine Measure.bind_congr_right ?_
  filter_upwards [hP] with η hη
  have hcomp : φ ∘ coupledUpdate baseRule k η = fun l x ↦ rule (l x) (φ η x) (φ η (x + 1)) := by
    ext l x; exact hcompat η hη (l x) x
  dsimp only [Function.comp_apply, OneDimPCA.kernel_apply]
  rw [coupledNextMeasure_def, Measure.map_map hmφ (measurable_coupledUpdate baseRule k η), hcomp,
    Measure.infinitePi_map_pi (μ := fun _ : ℤ ↦ lPMF.toMeasure)
      (fun x ↦ measurable_of_finite (fun a : L ↦ rule a (φ η x) (φ η (x + 1))))]
  change Measure.infinitePi _ = F.nextMeasure (φ η); congr 1; funext x
  refine measure_eq_of_singleton_finite fun b ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b),
    (F.localPMF _ _).toMeasure_apply_singleton b (measurableSet_singleton b)]
  exact hpmf (φ η x) (φ η (x + 1)) b

lemma coupledStep_map_proj (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) (F_base : OneDimPCA GameState)
    (hpmf : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | baseRule l a₀ a₁ = b} = ENNReal.ofReal (F_base.φ a₀ a₁ b))
    (k : ℕ) (i : Fin k) (μ : ProbabilityMeasure (Fin k → (ℤ → GameState))) :
    (coupledStep lPMF baseRule k μ).map (fun η ↦ η i) = F_base.step (μ.map (fun η ↦ η i)) :=
  coupledStep_map_siteFun lPMF baseRule baseRule F_base hpmf k (fun a ↦ a i) μ
    (fun _ ↦ True) (ae_of_all _ fun _ ↦ trivial) (fun _ _ _ _ ↦ rfl)

lemma coupledStep_iterate_map_proj (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) (F_base : OneDimPCA GameState)
    (hpmf : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | baseRule l a₀ a₁ = b} = ENNReal.ofReal (F_base.φ a₀ a₁ b))
    (k : ℕ) (i : Fin k) (t : ℕ) (μ : ProbabilityMeasure (Fin k → (ℤ → GameState))) :
    ((coupledStep lPMF baseRule k)^[t] μ).map (fun η ↦ η i) =
      F_base.step^[t] (μ.map (fun η ↦ η i)) := by
  induction t generalizing μ with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      coupledStep_map_proj lPMF baseRule F_base hpmf]

lemma coupledStep_ae_of_forall (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) (k : ℕ)
    {μ : ProbabilityMeasure (Fin k → (ℤ → GameState))}
    {P Q : (Fin k → (ℤ → GameState)) → Prop} (hQm : MeasurableSet {η | Q η})
    (hstep : ∀ l η, P η → Q (coupledUpdate baseRule k η l))
    (hP : ∀ᵐ η ∂(μ : Measure (Fin k → (ℤ → GameState))), P η) :
    ∀ᵐ ξ ∂((coupledStep lPMF baseRule k μ : ProbabilityMeasure _) :
      Measure (Fin k → (ℤ → GameState))), Q ξ := by
  rw [ae_iff, show {ξ | ¬ Q ξ} = {ξ | Q ξ}ᶜ from rfl, coe_coupledStep,
    Measure.bind_apply hQm.compl (measurable_coupledNextMeasure lPMF baseRule k).aemeasurable]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hP] with η hPη
  have hemp : coupledUpdate baseRule k η ⁻¹' {η | Q η}ᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun l hl ↦ hl (hstep l η hPη)
  rw [coupledNextMeasure_def, Measure.map_apply (measurable_coupledUpdate baseRule k η) hQm.compl,
    hemp, measure_empty]

private lemma coupledStep_iterate_ae_inv (lPMF : PMF L)
    (baseRule : L → GameState → GameState → GameState) {k : ℕ}
    {P : (Fin k → (ℤ → GameState)) → Prop} (hPm : MeasurableSet {η | P η})
    (hstep : ∀ l η, P η → P (coupledUpdate baseRule k η l))
    {μ : ProbabilityMeasure (Fin k → (ℤ → GameState))}
    (h0 : ∀ᵐ η ∂(μ : Measure (Fin k → (ℤ → GameState))), P η) (t : ℕ) :
    ∀ᵐ η ∂(((coupledStep lPMF baseRule k)^[t] μ : ProbabilityMeasure _) :
      Measure (Fin k → (ℤ → GameState))), P η := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact coupledStep_ae_of_forall lPMF baseRule k hPm hstep ih

end CouplingOps

/-- Pointwise comparability of two configurations in $\mathcal{A}^{\mathbb{Z}}$. -/
def SameOrder (η₀ η₁ : ℤ → GameState) : Prop :=
  (∀ x, η₀ x ≤ η₁ x) ∨ (∀ x, η₁ x ≤ η₀ x)

lemma sameOrder_def (η₀ η₁ : ℤ → GameState) :
    SameOrder η₀ η₁ ↔ (∀ x, η₀ x ≤ η₁ x) ∨ (∀ x, η₁ x ≤ η₀ x) := Iff.rfl

/-- Pointwise sandwiching of `η₁` between `η₀` and `η₂` in $\mathcal{A}^{\mathbb{Z}}$. -/
def Sandwich (η₀ η₁ η₂ : ℤ → GameState) : Prop :=
  (∀ x, η₀ x ≤ η₁ x ∧ η₁ x ≤ η₂ x) ∨ (∀ x, η₂ x ≤ η₁ x ∧ η₁ x ≤ η₀ x)

lemma sandwich_def (η₀ η₁ η₂ : ℤ → GameState) :
    Sandwich η₀ η₁ η₂ ↔
      (∀ x, η₀ x ≤ η₁ x ∧ η₁ x ≤ η₂ x) ∨ (∀ x, η₂ x ≤ η₁ x ∧ η₁ x ≤ η₀ x) := Iff.rfl

private lemma measurableSet_forall_le {k : ℕ} (i j : Fin k) :
    MeasurableSet {η : Fin k → (ℤ → GameState) | ∀ x, η i x ≤ η j x} := by
  rw [show {η : Fin k → (ℤ → GameState) | ∀ x, η i x ≤ η j x} =
      ⋂ x : ℤ, (fun η ↦ (η i x, η j x)) ⁻¹' {p : GameState × GameState | p.1 ≤ p.2} by
    ext η; simp]
  exact MeasurableSet.iInter fun x ↦ (((measurable_pi_apply x).comp (measurable_pi_apply i)).prodMk
    ((measurable_pi_apply x).comp (measurable_pi_apply j))) MeasurableSet.of_discrete

private lemma measurableSet_sameOrder {k : ℕ} (i j : Fin k) :
    MeasurableSet {η : Fin k → (ℤ → GameState) | SameOrder (η i) (η j)} := by
  rw [show {η : Fin k → (ℤ → GameState) | SameOrder (η i) (η j)} =
      {η | ∀ x, η i x ≤ η j x} ∪ {η | ∀ x, η j x ≤ η i x} by ext η; simp [sameOrder_def]]
  exact (measurableSet_forall_le i j).union (measurableSet_forall_le j i)

private lemma measurableSet_sandwich {k : ℕ} (i₀ i₁ i₂ : Fin k) :
    MeasurableSet {η : Fin k → (ℤ → GameState) | Sandwich (η i₀) (η i₁) (η i₂)} := by
  rw [show {η : Fin k → (ℤ → GameState) | Sandwich (η i₀) (η i₁) (η i₂)} =
      ({η | ∀ x, η i₀ x ≤ η i₁ x} ∩ {η | ∀ x, η i₁ x ≤ η i₂ x}) ∪
      ({η | ∀ x, η i₂ x ≤ η i₁ x} ∩ {η | ∀ x, η i₁ x ≤ η i₀ x}) by
    ext η; simp [sandwich_def, forall_and]]
  exact ((measurableSet_forall_le i₀ i₁).inter (measurableSet_forall_le i₁ i₂)).union
    ((measurableSet_forall_le i₂ i₁).inter (measurableSet_forall_le i₁ i₀))

private lemma ae_map_forall_le {α : Type*} [MeasurableSpace α] {k : ℕ}
    (μ : ProbabilityMeasure α) {f : α → Fin k → (ℤ → GameState)} (hf : Measurable f)
    (i j : Fin k) (h : ∀ ξ x, f ξ i x ≤ f ξ j x) :
    ∀ᵐ η ∂((μ.map f : ProbabilityMeasure (Fin k → (ℤ → GameState))) :
        Measure (Fin k → (ℤ → GameState))), ∀ x, η i x ≤ η j x := by
  have hemp : f ⁻¹' {η : Fin k → (ℤ → GameState) | ∀ x, η i x ≤ η j x}ᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun ξ hξ ↦ hξ (h ξ)
  rw [ae_iff, show {a : Fin k → (ℤ → GameState) | ¬ ∀ x, a i x ≤ a j x} =
      {a | ∀ x, a i x ≤ a j x}ᶜ from rfl, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hf (measurableSet_forall_le i j).compl, hemp, measure_empty]

private def toEnvCfg (η : ℤ → GameState) : ℤ → EnvelopeState := fun x ↦ (η x).toEnvelope
private def clampLCfg (η : ℤ → EnvelopeState) : ℤ → GameState := fun x ↦ clampL (η x)
private def clampWCfg (η : ℤ → EnvelopeState) : ℤ → GameState := fun x ↦ clampW (η x)

private lemma measurable_toEnvCfg : Measurable toEnvCfg :=
  measurable_pi_iff.2 fun x ↦ GameState.measurable_toEnvelope.comp (measurable_pi_apply x)
private lemma continuous_clampLCfg : Continuous clampLCfg :=
  continuous_pi fun x ↦ continuous_of_discreteTopology.comp (continuous_apply x)
private lemma measurable_clampLCfg : Measurable clampLCfg := continuous_clampLCfg.measurable
private lemma measurable_clampWCfg : Measurable clampWCfg :=
  measurable_pi_iff.2 fun x ↦ (measurable_of_finite clampW).comp (measurable_pi_apply x)

private noncomputable def liftEnv2 (ν : ProbabilityMeasure (ℤ → EnvelopeState)) :
    ProbabilityMeasure (Fin 2 → (ℤ → GameState)) :=
  ν.map (fun η ↦ ![clampLCfg η, clampWCfg η])

private lemma measurable_liftEnv2Fun :
    Measurable (fun η : ℤ → EnvelopeState ↦ ![clampLCfg η, clampWCfg η]) :=
  measurable_pi_iff.2 fun i ↦ by
    fin_cases i <;> [exact measurable_clampLCfg; exact measurable_clampWCfg]

private lemma measurable_enc {k : ℕ} (i j : Fin k) :
    Measurable (fun (η : Fin k → (ℤ → GameState)) x ↦ envelopeEncode (η i x) (η j x)) :=
  measurable_pi_iff.2 fun x ↦ (measurable_of_finite fun p : GameState × GameState ↦
    envelopeEncode p.1 p.2).comp (f := fun η : Fin k → (ℤ → GameState) ↦ (η i x, η j x))
      (((measurable_pi_apply x).comp (measurable_pi_apply i)).prodMk
        ((measurable_pi_apply x).comp (measurable_pi_apply j)))

private lemma measurable_enc2 :
    Measurable (fun (η : Fin 2 → (ℤ → GameState)) x ↦ envelopeEncode (η 0 x) (η 1 x)) :=
  measurable_enc 0 1

private lemma liftEnv2_map_envelopeEncode (ν : ProbabilityMeasure (ℤ → EnvelopeState)) :
    (liftEnv2 ν).map (fun η x ↦ envelopeEncode (η 0 x) (η 1 x)) = ν := by
  rw [liftEnv2, pm_map_comp ν measurable_liftEnv2Fun measurable_enc2,
    show (fun (η : Fin 2 → (ℤ → GameState)) x ↦ envelopeEncode (η 0 x) (η 1 x)) ∘
        (fun η ↦ ![clampLCfg η, clampWCfg η]) = id by ext η x; simp [clampLCfg, clampWCfg],
    pm_map_id]

section CouplingParams

variable {L : Type*} [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
  (lPMF : PMF L) (baseRule : L → GameState → GameState → GameState)
  (envRule : L → EnvelopeState → EnvelopeState → EnvelopeState)
  (F_base : OneDimPCA GameState) (F_env : OneDimPCA EnvelopeState)

private lemma coupledStep_iterate_map_envelopeEncode
    (hanti : ∀ l a₀ a₁ b₀ b₁, a₀ ≤ b₀ → a₁ ≤ b₁ → baseRule l b₀ b₁ ≤ baseRule l a₀ a₁)
    (henv_enc : ∀ l a₀ a₁ b₀ b₁, a₀ ≤ b₀ → a₁ ≤ b₁ →
      envRule l (envelopeEncode a₀ b₀) (envelopeEncode a₁ b₁) =
        envelopeEncode (baseRule l a₀ a₁) (baseRule l b₀ b₁))
    (hpmf_env : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | envRule l a₀ a₁ = b} = ENNReal.ofReal (F_env.φ a₀ a₁ b))
    {k : ℕ} (i j : Fin k) (μ : ProbabilityMeasure (Fin k → (ℤ → GameState)))
    (hSame : ∀ᵐ η ∂(μ : Measure (Fin k → (ℤ → GameState))), SameOrder (η i) (η j)) (t : ℕ) :
    ((coupledStep lPMF baseRule k)^[t] μ).map (fun η x ↦ envelopeEncode (η i x) (η j x)) =
      F_env.step^[t] (μ.map (fun η x ↦ envelopeEncode (η i x) (η j x))) := by
  have hae : ∀ s, ∀ᵐ (η : Fin k → (ℤ → GameState)) ∂(((coupledStep lPMF baseRule k)^[s] μ :
      ProbabilityMeasure (Fin k → (ℤ → GameState))) : Measure (Fin k → (ℤ → GameState))),
      SameOrder (η i) (η j) :=
    coupledStep_iterate_ae_inv lPMF baseRule (measurableSet_sameOrder i j)
      (fun l _ h ↦ h.elim (fun hle ↦ Or.inr fun x ↦ hanti (l x) _ _ _ _ (hle x) (hle (x + 1)))
        (fun hge ↦ Or.inl fun x ↦ hanti (l x) _ _ _ _ (hge x) (hge (x + 1)))) hSame
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    refine coupledStep_map_siteFun lPMF baseRule envRule F_env hpmf_env k
      (fun a ↦ envelopeEncode (a i) (a j)) _ (fun η ↦ SameOrder (η i) (η j)) (hae t)
      fun η hη l x ↦ by
        rcases hη with hle | hge
        · exact (henv_enc l (η i x) (η i (x + 1)) (η j x) (η j (x + 1))
            (hle x) (hle (x + 1))).symm
        · rw [envelopeEncode_comm (baseRule l (η i x) _),
            ← henv_enc l (η j x) (η j (x + 1)) (η i x) (η i (x + 1)) (hge x) (hge (x + 1)),
            envelopeEncode_comm (η j x), envelopeEncode_comm (η j (x + 1))]

private lemma liftEnv2_ae_order (ν : ProbabilityMeasure (ℤ → EnvelopeState)) (t : ℕ)
    (hanti : ∀ l a₀ a₁ b₀ b₁, a₀ ≤ b₀ → a₁ ≤ b₁ → baseRule l b₀ b₁ ≤ baseRule l a₀ a₁) :
    ∀ᵐ η ∂(((coupledStep lPMF baseRule 2)^[t] (liftEnv2 ν) :
        ProbabilityMeasure (Fin 2 → (ℤ → GameState))) :
      Measure (Fin 2 → (ℤ → GameState))),
      if Even t then ∀ x, η 0 x ≤ η 1 x else ∀ x, η 1 x ≤ η 0 x := by
  induction t with
  | zero =>
    dsimp only [liftEnv2]
    simpa using ae_map_forall_le ν measurable_liftEnv2Fun 0 1 fun ξ x ↦ clampL_le_clampW (ξ x)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases ht : Even t
    · simp only [ht, ↓reduceIte] at ih
      simpa [Nat.even_add_one, ht] using coupledStep_ae_of_forall lPMF baseRule 2
        (measurableSet_forall_le 1 0) (fun l _ h x ↦ hanti (l x) _ _ _ _ (h x) (h (x + 1))) ih
    · simp only [ht, ↓reduceIte] at ih
      simpa [Nat.even_add_one, ht] using coupledStep_ae_of_forall lPMF baseRule 2
        (measurableSet_forall_le 0 1) (fun l _ h x ↦ hanti (l x) _ _ _ _ (h x) (h (x + 1))) ih

omit [Finite L] [MeasurableSingletonClass L] in
private lemma iterate_step_map_toEnvCfg_general
    (hbase_env : ∀ l a₀ a₁, (baseRule l a₀ a₁).toEnvelope = envRule l a₀.toEnvelope a₁.toEnvelope)
    (hpmf_base : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | baseRule l a₀ a₁ = b} = ENNReal.ofReal (F_base.φ a₀ a₁ b))
    (hpmf_env : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | envRule l a₀ a₁ = b} = ENNReal.ofReal (F_env.φ a₀ a₁ b))
    (t : ℕ) (ν : ProbabilityMeasure (ℤ → GameState)) :
    F_env.step^[t] (ν.map toEnvCfg) = (F_base.step^[t] ν).map toEnvCfg := by
  have hstep1 (μ : ProbabilityMeasure (ℤ → GameState)) :
      F_env.step (μ.map toEnvCfg) = (F_base.step μ).map toEnvCfg := by
    refine Subtype.ext ?_
    change (F_env.step (μ.map toEnvCfg) : Measure (ℤ → EnvelopeState)) =
      (F_base.step μ).map toEnvCfg
    rw [F_env.coe_step, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.bind_map measurable_toEnvCfg.aemeasurable F_env.kernel.aemeasurable,
      F_base.coe_step, Measure.map_bind F_base.kernel.aemeasurable measurable_toEnvCfg.aemeasurable]
    refine Measure.bind_congr_right (Eventually.of_forall fun η ↦ ?_)
    change F_env.nextMeasure (toEnvCfg η) = (F_base.nextMeasure η).map toEnvCfg
    refine measure_eq_of_finset_pi fun I t ↦ ?_
    rw [F_env.nextMeasure_pi, Measure.map_apply measurable_toEnvCfg
        (MeasurableSet.pi I.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete),
      show toEnvCfg ⁻¹' ((I : Set ℤ).pi t) = (I : Set ℤ).pi (fun x ↦ GameState.toEnvelope ⁻¹' t x)
        by ext ξ; simp [toEnvCfg],
      F_base.nextMeasure_pi]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hb_case (c : GameState) :
        (F_env.localPMF (toEnvCfg η x) (toEnvCfg η (x + 1))) c.toEnvelope =
          (F_base.localPMF (η x) (η (x + 1))).toMeasure
            (GameState.toEnvelope ⁻¹' {c.toEnvelope}) := by
      have h1 : GameState.toEnvelope ⁻¹' {c.toEnvelope} = {c} := by
        ext a; simp [GameState.toEnvelope_injective.eq_iff]
      have h2 : {l : L | envRule l (toEnvCfg η x) (toEnvCfg η (x + 1)) = c.toEnvelope} =
          {l : L | baseRule l (η x) (η (x + 1)) = c} := by
        ext l; simp only [Set.mem_ofPred_eq]
        change envRule l (η x).toEnvelope (η (x + 1)).toEnvelope = c.toEnvelope ↔ _
        rw [← hbase_env, GameState.toEnvelope_injective.eq_iff]
      change ENNReal.ofReal (F_env.φ (toEnvCfg η x) (toEnvCfg η (x + 1)) c.toEnvelope) = _
      rw [← hpmf_env, h2, hpmf_base, h1,
        (F_base.localPMF _ _).toMeasure_apply_singleton c (measurableSet_singleton c)]; rfl
    have hloc : (F_env.localPMF (toEnvCfg η x) (toEnvCfg η (x + 1))).toMeasure =
        (F_base.localPMF (η x) (η (x + 1))).toMeasure.map GameState.toEnvelope := by
      refine measure_eq_of_singleton_finite fun b ↦ ?_
      rw [(F_env.localPMF _ _).toMeasure_apply_singleton b (measurableSet_singleton b),
        Measure.map_apply GameState.measurable_toEnvelope (measurableSet_singleton b)]
      cases b with
      | D =>
        have h1 : GameState.toEnvelope ⁻¹' {EnvelopeState.D} = ∅ :=
          Set.eq_empty_of_forall_notMem fun c hc ↦ GameState.toEnvelope_ne_D c hc
        have h2 : {l : L | envRule l (toEnvCfg η x) (toEnvCfg η (x + 1)) = .D} = ∅ :=
          Set.eq_empty_of_forall_notMem fun l hl ↦ by
            change envRule l (η x).toEnvelope (η (x + 1)).toEnvelope = .D at hl
            rw [← hbase_env] at hl; exact GameState.toEnvelope_ne_D _ hl
        change ENNReal.ofReal (F_env.φ (toEnvCfg η x) (toEnvCfg η (x + 1)) .D) = _
        rw [← hpmf_env, h1, h2, measure_empty, measure_empty]
      | L => exact hb_case .L
      | W => exact hb_case .W
    rw [hloc,
      Measure.map_apply GameState.measurable_toEnvelope (MeasurableSet.of_discrete (s := t x))]
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, hstep1, Function.iterate_succ_apply']

end CouplingParams

/-! ### 3. Weak Convergence Characterization and Continuity of `OneDimPCA.step` -/

theorem tendsto_iff_forall_wordCyl {A : Type*} [Nonempty A] [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [BorelSpace A]
    {ι : Type*} {l : Filter ι} (μs : ι → ProbabilityMeasure (ℤ → A))
    (μ : ProbabilityMeasure (ℤ → A)) :
    Tendsto μs l (𝓝 μ) ↔
      ∀ (x₀ : ℤ) (w : List A),
        Tendsto (fun t ↦ (μs t : Measure (ℤ → A)).real (wordCyl x₀ w)) l
          (𝓝 ((μ : Measure (ℤ → A)).real (wordCyl x₀ w))) := by
  let : Fintype A := Fintype.ofFinite A
  constructor
  · intro h x₀ w
    let f : (ℤ → A) →ᵇ ℝ :=
      { toFun := (wordCyl x₀ w).indicator (fun _ ↦ 1)
        continuous_toFun := (isClopen_wordCyl x₀ w).continuous_indicator continuous_const
        map_bounded' := ⟨1, fun ξ₁ ξ₂ ↦ by
          by_cases h1 : ξ₁ ∈ wordCyl x₀ w <;> by_cases h2 : ξ₂ ∈ wordCyl x₀ w <;>
            simp [Set.indicator, h1, h2]⟩ }
    have hind (ν : ProbabilityMeasure (ℤ → A)) :
        ∫ ξ, f ξ ∂(ν : Measure (ℤ → A)) = (ν : Measure (ℤ → A)).real (wordCyl x₀ w) :=
      integral_indicator_one (measurableSet_wordCyl x₀ w)
    simpa only [hind] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) f
  · intro h
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f; rw [Metric.tendsto_nhds]; intro ε hε
    have hε4 : 0 < ε / 4 := by positivity
    let U (η : ℤ → A) (s : Finset ℤ) : Set (ℤ → A) := ⋂ x ∈ s, (fun ξ : ℤ → A ↦ ξ x) ⁻¹' {η x}
    have hcov (η : ℤ → A) : ∃ s : Finset ℤ, U η s ⊆ f ⁻¹' Metric.ball (f η) (ε / 4) := by
      obtain ⟨s, u, hηu, hsu⟩ := isOpen_pi_iff.mp (Metric.isOpen_ball.preimage f.continuous) η
        (Metric.mem_ball_self hε4)
      exact ⟨s, fun ξ hξ ↦ hsu fun x hx ↦ by
        simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hξ
        rw [hξ x hx]; exact (hηu x hx).2⟩
    choose sOf hSub using hcov
    obtain ⟨F, hFcover⟩ := isCompact_univ.elim_finite_subcover (fun η ↦ U η (sOf η))
      (fun η ↦ isOpen_biInter_finset fun x _ ↦ (isOpen_discrete _).preimage (continuous_apply x))
      fun η _ ↦ Set.mem_iUnion.mpr ⟨η, by simp [U]⟩
    let S : Finset ℤ := insert 0 (F.biUnion sOf)
    let X : ℤ := S.min' (Finset.insert_nonempty _ _)
    let Y : ℤ := S.max' (Finset.insert_nonempty _ _)
    let N : ℕ := (Y + 1 - X).toNat
    let P (u : Fin N → A) : Set (ℤ → A) := wordCyl X (List.ofFn u)
    have hP_sub (u : Fin N → A) : ∃ η ∈ F, P u ⊆ f ⁻¹' Metric.ball (f η) (ε / 4) := by
      let ξ₀ : ℤ → A := fun z ↦
        if h : 0 ≤ z - X ∧ z - X < N then u ⟨(z - X).toNat, by omega⟩ else Classical.arbitrary A
      have hξ₀_P : ξ₀ ∈ P u := fun ⟨i, hi⟩ ↦ by
        have hi' : i < N := by simpa using hi
        simp [ξ₀, hi', show X + (i : ℤ) - X = (i : ℤ) from by ring, List.getElem_ofFn]
      obtain ⟨η, hηF, hξ₀U⟩ := Set.mem_iUnion₂.mp (hFcover (Set.mem_univ ξ₀))
      refine ⟨η, hηF, fun ξ hξ ↦ hSub η ?_⟩
      simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hξ₀U ⊢
      intro x hx
      have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨η, hηF, hx⟩)
      have hx_min : X ≤ x := Finset.min'_le S x hxS
      have hx_max : x ≤ Y := Finset.le_max' S x hxS
      have hj : (x - X).toNat < N := by omega
      have hξx := hξ ⟨(x - X).toNat, by simpa using hj⟩
      simp only [Fin.getElem_fin, List.getElem_ofFn, show X + ((x - X).toNat : ℤ) = x by omega]
        at hξx
      have hξ₀_val : ξ₀ x = u ⟨(x - X).toNat, hj⟩ := dite_eq_left ⟨by omega, by omega⟩
      rw [hξx, ← hξ₀_val, hξ₀U x hx]
    choose ηOf _ hηOfSub using hP_sub
    let c : (Fin N → A) → ℝ := fun u ↦ f (ηOf u)
    let g : (ℤ → A) → ℝ := fun ξ ↦ ∑ u : Fin N → A, (P u).indicator (fun _ ↦ c u) ξ
    have hP_part (ξ : ℤ → A) : ∃! u : Fin N → A, ξ ∈ P u :=
      ⟨fun i ↦ ξ (X + (i : ℤ)), fun ⟨i, _⟩ ↦ by simp [List.getElem_ofFn], fun v hv ↦ by
        ext i; have hvi := hv ⟨i.1, by simp⟩
        simp only [Fin.getElem_fin, List.getElem_ofFn] at hvi; exact hvi.symm⟩
    have hf_close (ξ : ℤ → A) : |f ξ - g ξ| ≤ ε / 4 := by
      obtain ⟨u, hξu, _⟩ := hP_part ξ
      rw [show g ξ = c u from by
        dsimp only [g]; rw [Finset.sum_eq_single u]
        · simp [Set.indicator_of_mem hξu]
        · exact fun v _ hvu ↦ Set.indicator_of_notMem (fun hξv ↦ hvu ((hP_part ξ).unique hξv hξu)) _
        · exact fun hu ↦ absurd (Finset.mem_univ u) hu]
      exact (Metric.mem_ball.mp (hηOfSub u hξu)).le
    have hint_g (ν : ProbabilityMeasure (ℤ → A)) :
        ∫ ξ, g ξ ∂(ν : Measure (ℤ → A)) = ∑ u : Fin N → A, c u * (ν : Measure _).real (P u) := by
      dsimp only [g]
      rw [integral_finsetSum Finset.univ fun u _ ↦
        (integrable_const _).indicator (measurableSet_wordCyl X (List.ofFn u))]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [integral_indicator_const (c u) (measurableSet_wordCyl X (List.ofFn u)),
          smul_eq_mul, mul_comm]
    have hdiff_int (ν : ProbabilityMeasure (ℤ → A)) :
        |∫ ξ, f ξ ∂(ν : Measure _) - ∫ ξ, g ξ ∂(ν : Measure _)| ≤ ε / 4 := by
      have hg_int : Integrable g (ν : Measure (ℤ → A)) := integrable_finsetSum Finset.univ
        fun u _ ↦ (integrable_const (c u)).indicator (measurableSet_wordCyl X (List.ofFn u))
      rw [← integral_sub (f.integrable (μ := (ν : Measure (ℤ → A)))) hg_int]
      exact (norm_integral_le_of_norm_le_const (f := fun ξ ↦ f ξ - g ξ)
        (μ := (ν : Measure (ℤ → A))) (C := ε / 4)
        (Eventually.of_forall fun ξ ↦ by simpa only [Real.norm_eq_abs] using hf_close ξ)).trans_eq
        (by simp [measureReal_def])
    have hsum_lim : Tendsto (fun t ↦ ∫ ξ, g ξ ∂(μs t : Measure (ℤ → A))) l
        (𝓝 (∫ ξ, g ξ ∂(μ : Measure (ℤ → A)))) := by
      simp_rw [hint_g]
      exact tendsto_finsetSum _ fun u _ ↦ tendsto_const_nhds.mul (h X (List.ofFn u))
    filter_upwards [(Metric.tendsto_nhds.mp hsum_lim) (ε / 4) hε4] with t ht
    rw [Real.dist_eq] at ht ⊢
    linarith [abs_sub_le (∫ ξ, f ξ ∂(μs t : Measure _)) (∫ ξ, g ξ ∂(μs t : Measure _))
        (∫ ξ, f ξ ∂(μ : Measure _)),
      abs_sub_le (∫ ξ, g ξ ∂(μs t : Measure _)) (∫ ξ, g ξ ∂(μ : Measure _))
        (∫ ξ, f ξ ∂(μ : Measure _)),
      abs_sub_comm (∫ ξ, g ξ ∂(μ : Measure _)) (∫ ξ, f ξ ∂(μ : Measure _)),
      hdiff_int (μs t), ht, hdiff_int μ]

lemma step_map_shift1D {A : Type*} [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A)) (y : ℤ) :
    (F.step μ).map (shift1D y) = F.step (μ.map (shift1D y)) := by
  refine Subtype.ext ?_
  change ((F.step μ).map (shift1D y) : Measure (ℤ → A)) = F.step (μ.map (shift1D y))
  rw [ProbabilityMeasure.toMeasure_map, F.coe_step,
    Measure.map_bind F.kernel.aemeasurable (measurable_shift1D y).aemeasurable,
    F.coe_step, ProbabilityMeasure.toMeasure_map,
    Measure.bind_map (measurable_shift1D y).aemeasurable F.kernel.aemeasurable]
  refine Measure.bind_congr_right (Eventually.of_forall fun η ↦ ?_)
  change (F.nextMeasure η).map (shift1D y) = F.nextMeasure (shift1D y η)
  refine (measure_eq_of_finset_pi (μ₁ := F.nextMeasure (shift1D y η)) fun I t ↦ ?_).symm
  have hpre : shift1D y ⁻¹' ((I : Set ℤ).pi t) =
      ((I.image (· + y) : Finset ℤ) : Set ℤ).pi fun z ↦ t (z - y) := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    exact ⟨fun h z ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [shift1D_apply] using h x hx,
      fun h x hx ↦ by simpa [shift1D_apply] using h (x + y) ⟨x, hx, rfl⟩⟩
  rw [Measure.map_apply (measurable_shift1D y)
      (MeasurableSet.pi I.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete),
    hpre, F.nextMeasure_pi, F.nextMeasure_pi, Finset.prod_image fun a _ b _ h ↦ add_right_cancel h]
  exact Finset.prod_congr rfl fun x _ ↦ by
    simp only [add_sub_cancel_right, shift1D_apply, add_right_comm x 1 y]

lemma iterate_step_map_shift1D {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A))
    (y : ℤ) (t : ℕ) :
    (F.step^[t] μ).map (shift1D y) = F.step^[t] (μ.map (shift1D y)) := by
  induction t generalizing μ with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, step_map_shift1D]

lemma isTransInvariant_iterate_step {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (F : OneDimPCA A) {μ : ProbabilityMeasure (ℤ → A)}
    (hT : IsTransInvariant μ) (t : ℕ) : IsTransInvariant (F.step^[t] μ) := fun y ↦ by
  rw [iterate_step_map_shift1D, hT y]

theorem tendsto_step_of_tendsto {A : Type*} [Nonempty A] [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [BorelSpace A]
    (F : OneDimPCA A) {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure (ℤ → A)}
    {μ : ProbabilityMeasure (ℤ → A)} (h : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun t ↦ F.step (μs t)) l (𝓝 (F.step μ)) := by
  rw [tendsto_iff_forall_wordCyl] at h ⊢; intro x₀ w
  let a : Fin w.length → A := fun i ↦ w[i]
  have hw : w = List.ofFn a := List.ofFn_getElem.symm
  have hformula (ν : ProbabilityMeasure (ℤ → A)) :
      ((F.step ν : ProbabilityMeasure (ℤ → A)) : Measure (ℤ → A)).real (wordCyl x₀ w) =
        ∑ b : Fin (w.length + 1) → A,
          (∏ j : Fin w.length, F.φ (b j.castSucc) (b j.succ) (a j)) *
            (ν : Measure (ℤ → A)).real (wordCyl x₀ (List.ofFn b)) := by
    have hshift (ξ : ProbabilityMeasure (ℤ → A)) (u : List A) :
        cylProb (ξ.map (shift1D x₀)) u = (ξ : Measure (ℤ → A)).real (wordCyl x₀ u) := by
      rw [cylProb_def, pm_real_map _ (measurable_shift1D x₀) (measurableSet_wordCyl 0 u),
        preimage_shift1D_wordCyl, zero_add]
    rw [← hshift (F.step ν) w]; nth_rw 1 [hw]; rw [step_map_shift1D, cylProb_step_ofFn]
    simp_rw [hshift ν]
  simp_rw [hformula]
  exact tendsto_finsetSum _ fun b _ ↦ tendsto_const_nhds.mul (h x₀ (List.ofFn b))

/-! ### 4. Equivalence of Ergodicity Between Base and Envelope PCAs (Lemma 7.1) -/

private lemma measureReal_ne_eq_abs_sub (μ : ProbabilityMeasure (Fin 2 → (ℤ → GameState)))
    (x : ℤ)
    (hord : (∀ᵐ η ∂(μ : Measure (Fin 2 → (ℤ → GameState))), η 0 x ≤ η 1 x) ∨
      (∀ᵐ η ∂(μ : Measure (Fin 2 → (ℤ → GameState))), η 1 x ≤ η 0 x)) :
    (μ : Measure (Fin 2 → (ℤ → GameState))).real {η | η 0 x ≠ η 1 x} =
      |(μ : Measure (Fin 2 → (ℤ → GameState))).real {η | η 1 x = .W} -
        (μ : Measure (Fin 2 → (ℤ → GameState))).real {η | η 0 x = .W}| := by
  let M : Measure (Fin 2 → (ℤ → GameState)) := (μ : Measure _)
  let D : Set (Fin 2 → (ℤ → GameState)) := {η | η 0 x ≠ η 1 x}
  have hmD : MeasurableSet D :=
    (show Measurable (fun η : Fin 2 → (ℤ → GameState) ↦ (η 0 x, η 1 x)) from
      ((measurable_pi_apply x).comp (measurable_pi_apply 0)).prodMk
        ((measurable_pi_apply x).comp (measurable_pi_apply 1)))
      (MeasurableSet.of_discrete (s := {p : GameState × GameState | p.1 ≠ p.2}))
  have hsub (i j : Fin 2) (hne : i ≠ j) (hij : ∀ᵐ η ∂M, η i x ≤ η j x) :
      M.real D = M.real {η | η j x = .W} - M.real {η | η i x = .W} := by
    let Si : Set (Fin 2 → (ℤ → GameState)) := {η | η i x = .W}
    have hu : (Si ∪ D : Set _) =ᵐ[M] {η | η j x = .W} := hij.mono fun η hη ↦ by
      simp only [Si, D, Set.mem_union, Set.mem_ofPred_eq]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne |
        (dsimp at hη ⊢; cases h0 : η 0 x <;> cases h1 : η 1 x <;> simp_all)
    have hi : M (Si ∩ D) = 0 := measure_mono_null (fun η ⟨h1, h2⟩ ↦ by
      simp only [Si, D, Set.mem_ofPred_eq] at h1 h2 ⊢
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne |
        (dsimp at h1 h2 ⊢; cases h0 : η 0 x <;> cases h3 : η 1 x <;> simp_all)) (ae_iff.1 hij)
    have hadd := congrArg ENNReal.toReal (measure_union_add_inter Si hmD (μ := M))
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_congr hu, hi, ENNReal.toReal_zero, add_zero] at hadd
    change M.real {η | η j x = .W} = M.real Si + M.real D at hadd; linarith
  rcases hord with h01 | h10
  · have hD := hsub 0 1 (by decide) h01; rw [hD, abs_of_nonneg (hD ▸ measureReal_nonneg)]
  · have hD := hsub 1 0 (by decide) h10
    rw [abs_sub_comm, hD, abs_of_nonneg (hD ▸ measureReal_nonneg)]

private lemma wordCyl_map_toEnvelope (x₀ : ℤ) (w : List GameState) :
    toEnvCfg ⁻¹' wordCyl x₀ (w.map GameState.toEnvelope) = wordCyl x₀ w := by
  ext ξ; simp only [Set.mem_preimage, mem_wordCyl_iff, toEnvCfg]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h ⟨i.1, by simp⟩; simp only [Fin.getElem_fin, List.getElem_map] at hi
    exact GameState.toEnvelope_injective hi
  · have hi := h ⟨i.1, by simpa using i.2⟩
    simp only [Fin.getElem_fin, List.getElem_map]; exact congrArg GameState.toEnvelope hi

private lemma two_cfg_wordCyl_diff_le (μ₂ : ProbabilityMeasure (Fin 2 → (ℤ → GameState)))
    (x₀ : ℤ) (w' : List GameState) :
    |(μ₂.map (fun η x ↦ envelopeEncode (η 0 x) (η 1 x)) : Measure (ℤ → EnvelopeState)).real
        (wordCyl x₀ (w'.map GameState.toEnvelope)) -
      (μ₂.map (fun η ↦ η 0) : Measure (ℤ → GameState)).real (wordCyl x₀ w')| ≤
    ∑ i : Fin w'.length, (μ₂ : Measure (Fin 2 → (ℤ → GameState))).real
      {η | η 0 (x₀ + i) ≠ η 1 (x₀ + i)} := by
  let A₀ : Set (Fin 2 → (ℤ → GameState)) := {η | η 0 ∈ wordCyl x₀ w'}
  let A₁ : Set (Fin 2 → (ℤ → GameState)) := {η | η 1 ∈ wordCyl x₀ w'}
  have hm01 : MeasurableSet (A₀ ∩ A₁) :=
    ((measurableSet_wordCyl x₀ w').preimage (measurable_pi_apply 0)).inter
      ((measurableSet_wordCyl x₀ w').preimage (measurable_pi_apply 1))
  have hA₀ : (μ₂.map (fun η ↦ η 0) : Measure (ℤ → GameState)).real (wordCyl x₀ w') =
      (μ₂ : Measure (Fin 2 → (ℤ → GameState))).real A₀ := by
    rw [pm_real_map μ₂ (measurable_pi_apply 0) (measurableSet_wordCyl x₀ w')]; rfl
  have hA₀₁ : (μ₂.map (fun η x ↦ envelopeEncode (η 0 x) (η 1 x)) :
      Measure (ℤ → EnvelopeState)).real (wordCyl x₀ (w'.map GameState.toEnvelope)) =
      (μ₂ : Measure (Fin 2 → (ℤ → GameState))).real (A₀ ∩ A₁) := by
    rw [pm_real_map μ₂ measurable_enc2 (measurableSet_wordCyl x₀ _)]
    congr 2; ext η
    simp only [Set.mem_preimage, mem_wordCyl_iff, Set.mem_inter_iff, A₀, A₁, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ i ↦ ?_⟩
    · have hboth (i : Fin w'.length) : η 0 (x₀ + i) = w'[i.1] ∧ η 1 (x₀ + i) = w'[i.1] := by
        have hi := h ⟨i.1, by simp⟩; simp only [Fin.getElem_fin, List.getElem_map] at hi
        cases h0x : η 0 (x₀ + i) <;> cases h1x : η 1 (x₀ + i) <;> cases hwx : w'[i.1] <;> simp_all
      exact ⟨fun i ↦ (hboth i).1, fun i ↦ (hboth i).2⟩
    · have h0i := h0 ⟨i.1, by simpa using i.2⟩; have h1i := h1 ⟨i.1, by simpa using i.2⟩
      simp only [Fin.getElem_fin, List.getElem_map] at h0i h1i ⊢
      rw [h0i, h1i, envelopeEncode_self]
  rw [hA₀₁, hA₀, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (measureReal_mono Set.inter_subset_left)), ← measureReal_sdiff Set.inter_subset_left hm01]
  have hinc : A₀ \ (A₀ ∩ A₁) ⊆ ⋃ i : Fin w'.length, {η | η 0 (x₀ + i) ≠ η 1 (x₀ + i)} :=
    fun η ⟨h0, h01⟩ ↦ by
      have hnot1 : η 1 ∉ wordCyl x₀ w' := fun h1 ↦ h01 ⟨h0, h1⟩
      simp only [mem_wordCyl_iff, not_forall] at hnot1
      obtain ⟨i, hi⟩ := hnot1; exact Set.mem_iUnion.mpr ⟨i, fun heq ↦ hi (heq ▸ h0 i)⟩
  exact (measureReal_mono hinc).trans
    (measureReal_iUnion_fintype_le (μ₂ : Measure (Fin 2 → (ℤ → GameState))) _)

private lemma isErgodic_of_tendsto {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [BorelSpace A]
    (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A)) (hstat : F.IsStationary μ)
    (hconv : ∀ ν, Tendsto (fun t ↦ F.step^[t] ν) atTop (𝓝 μ)) : F.IsErgodic :=
  ⟨μ, hstat, fun μ' hμ' ↦ by
    have hiter : ∀ t, F.step^[t] μ' = μ' := fun t ↦ by
      induction t with | zero => rfl | succ t ih => rw [Function.iterate_succ_apply', ih, hμ']
    exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [hiter] using hconv μ'), hconv⟩

section Lemma71

variable {L : Type*} [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
  (lPMF : PMF L) (baseRule : L → GameState → GameState → GameState)
  (envRule : L → EnvelopeState → EnvelopeState → EnvelopeState)
  (F_base : OneDimPCA GameState) (F_env : OneDimPCA EnvelopeState)

omit [Finite L] [MeasurableSingletonClass L] in
private lemma isErgodic_env_zero_D
    (hbase_env : ∀ l a₀ a₁, (baseRule l a₀ a₁).toEnvelope = envRule l a₀.toEnvelope a₁.toEnvelope)
    (hpmf_base : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | baseRule l a₀ a₁ = b} = ENNReal.ofReal (F_base.φ a₀ a₁ b))
    (hpmf_env : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | envRule l a₀ a₁ = b} = ENNReal.ofReal (F_env.φ a₀ a₁ b))
    {μ_env : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hμ_tendsto : ∀ ν, Tendsto (fun t ↦ F_env.step^[t] ν) atTop (𝓝 μ_env)) (x : ℤ) :
    (μ_env : Measure (ℤ → EnvelopeState)).real (wordCyl x [.D]) = 0 := by
  have hlim := (tendsto_iff_forall_wordCyl
    (fun t ↦ F_env.step^[t] ((diracCfg GameState.L).map toEnvCfg)) μ_env).mp
    (hμ_tendsto ((diracCfg GameState.L).map toEnvCfg)) x [.D]
  have hzero (t : ℕ) : ((F_env.step^[t] ((diracCfg GameState.L).map toEnvCfg) :
      ProbabilityMeasure (ℤ → EnvelopeState)) : Measure (ℤ → EnvelopeState)).real
      (wordCyl x [.D]) = 0 := by
    have hemp : toEnvCfg ⁻¹' wordCyl x [.D] = ∅ := Set.eq_empty_of_forall_notMem fun ξ hξ ↦
      GameState.toEnvelope_ne_D (ξ x) (by simp [toEnvCfg, wordCyl_singleton] at hξ)
    rw [iterate_step_map_toEnvCfg_general lPMF baseRule envRule F_base F_env hbase_env hpmf_base
        hpmf_env, pm_real_map _ measurable_toEnvCfg (measurableSet_wordCyl x [.D]),
      hemp, measureReal_empty]
  simp_rw [hzero] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma env_isErgodic_iff_base
    (hbase_env : ∀ l a₀ a₁, (baseRule l a₀ a₁).toEnvelope = envRule l a₀.toEnvelope a₁.toEnvelope)
    (hanti : ∀ l a₀ a₁ b₀ b₁, a₀ ≤ b₀ → a₁ ≤ b₁ → baseRule l b₀ b₁ ≤ baseRule l a₀ a₁)
    (henv_enc : ∀ l a₀ a₁ b₀ b₁, a₀ ≤ b₀ → a₁ ≤ b₁ →
      envRule l (envelopeEncode a₀ b₀) (envelopeEncode a₁ b₁) =
        envelopeEncode (baseRule l a₀ a₁) (baseRule l b₀ b₁))
    (hpmf_base : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | baseRule l a₀ a₁ = b} = ENNReal.ofReal (F_base.φ a₀ a₁ b))
    (hpmf_env : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | envRule l a₀ a₁ = b} = ENNReal.ofReal (F_env.φ a₀ a₁ b)) :
    F_env.IsErgodic ↔ F_base.IsErgodic := by
  have hleft (ξ : ProbabilityMeasure (ℤ → GameState)) : (ξ.map toEnvCfg).map clampLCfg = ξ := by
    rw [pm_map_comp ξ measurable_toEnvCfg measurable_clampLCfg,
      show clampLCfg ∘ toEnvCfg = id by ext η x; simp [clampLCfg, toEnvCfg], pm_map_id]
  constructor
  · rintro ⟨μ_env, hμ_stat, hμ_uniq, hμ_tendsto⟩
    have hae_ne_D : ∀ᵐ η ∂(μ_env : Measure (ℤ → EnvelopeState)), ∀ x : ℤ, η x ≠ .D := by
      rw [ae_iff, show {η : ℤ → EnvelopeState | ¬ ∀ x, η x ≠ .D} =
          ⋃ x : ℤ, wordCyl x [.D] by ext η; simp [wordCyl_singleton]]
      refine measure_iUnion_null fun x ↦ ?_
      have h0 := isErgodic_env_zero_D lPMF baseRule envRule F_base F_env hbase_env hpmf_base
        hpmf_env hμ_tendsto x
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h0
    let μ_base : ProbabilityMeasure (ℤ → GameState) := μ_env.map clampLCfg
    have hμ_env_eq : μ_base.map toEnvCfg = μ_env := by
      rw [pm_map_comp μ_env measurable_clampLCfg measurable_toEnvCfg]; refine Subtype.ext ?_
      change (μ_env.map (toEnvCfg ∘ clampLCfg) : Measure (ℤ → EnvelopeState)) = μ_env
      have hcomp : (toEnvCfg ∘ clampLCfg) =ᵐ[(μ_env : Measure (ℤ → EnvelopeState))] id :=
        hae_ne_D.mono fun η hη ↦ funext fun x ↦ toEnvelope_clampL_of_ne_D (hη x)
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_congr hcomp, Measure.map_id]
    refine ⟨μ_base, ?_, fun μ' hμ' ↦ ?_, fun ν ↦ ?_⟩
    · rw [OneDimPCA.isStationary_iff, ← hleft (F_base.step μ_base),
        ← Function.iterate_one F_base.step, ← iterate_step_map_toEnvCfg_general lPMF baseRule
          envRule F_base F_env hbase_env hpmf_base hpmf_env 1 μ_base,
        Function.iterate_one, hμ_env_eq, hμ_stat]
    · have hstat' : F_env.IsStationary (μ'.map toEnvCfg) := by
        rw [OneDimPCA.isStationary_iff, ← Function.iterate_one F_env.step,
          iterate_step_map_toEnvCfg_general lPMF baseRule envRule F_base F_env hbase_env hpmf_base
            hpmf_env 1 μ', Function.iterate_one, hμ']
      have heq := hμ_uniq (μ'.map toEnvCfg) hstat'; rw [← hμ_env_eq] at heq
      simpa only [hleft] using congrArg (fun m ↦ m.map clampLCfg) heq
    · have hlim := ((ProbabilityMeasure.continuous_map continuous_clampLCfg).tendsto μ_env).comp
        (hμ_tendsto (ν.map toEnvCfg))
      have hseq : (fun t ↦ (F_env.step^[t] (ν.map toEnvCfg)).map clampLCfg) =
          fun t ↦ F_base.step^[t] ν := funext fun t ↦ by
        rw [iterate_step_map_toEnvCfg_general lPMF baseRule envRule F_base F_env hbase_env hpmf_base
          hpmf_env, hleft]
      simpa only [Function.comp_def, hseq] using hlim
  · rintro ⟨μ_base, hμ_stat, _, hμ_tendsto⟩
    let μ_env : ProbabilityMeasure (ℤ → EnvelopeState) := μ_base.map toEnvCfg
    have hμ_stat_env : F_env.IsStationary μ_env := by
      rw [OneDimPCA.isStationary_iff, ← Function.iterate_one F_env.step,
        iterate_step_map_toEnvCfg_general lPMF baseRule envRule F_base F_env hbase_env hpmf_base
          hpmf_env 1 μ_base, Function.iterate_one, hμ_stat]
    refine isErgodic_of_tendsto F_env μ_env hμ_stat_env fun ν ↦
      (tendsto_iff_forall_wordCyl _ _).2 ?_
    let μ₂ (t : ℕ) := (coupledStep lPMF baseRule 2)^[t] (liftEnv2 ν)
    have hm_p0 : (liftEnv2 ν).map (fun η ↦ η 0) = ν.map clampLCfg :=
      pm_map_comp ν measurable_liftEnv2Fun (measurable_pi_apply 0)
    have hm_p1 : (liftEnv2 ν).map (fun η ↦ η 1) = ν.map clampWCfg :=
      pm_map_comp ν measurable_liftEnv2Fun (measurable_pi_apply 1)
    have hSame₀ : ∀ᵐ η ∂(liftEnv2 ν : Measure (Fin 2 → (ℤ → GameState))),
        SameOrder (η 0) (η 1) :=
      (liftEnv2_ae_order lPMF baseRule ν 0 hanti).mono fun η h ↦ Or.inl (by simpa using h)
    have henc_step (t : ℕ) : (μ₂ t).map (fun η x ↦ envelopeEncode (η 0 x) (η 1 x)) =
        F_env.step^[t] ν := by
      dsimp only [μ₂]; rw [coupledStep_iterate_map_envelopeEncode lPMF baseRule envRule F_env hanti
        henv_enc hpmf_env 0 1 (liftEnv2 ν) hSame₀ t, liftEnv2_map_envelopeEncode]
    have hd_tendsto (x : ℤ) :
        Tendsto (fun t ↦ (μ₂ t : Measure (Fin 2 → (ℤ → GameState))).real {η | η 0 x ≠ η 1 x})
          atTop (𝓝 0) := by
      have heq_abs (t : ℕ) :
          (μ₂ t : Measure (Fin 2 → (ℤ → GameState))).real {η | η 0 x ≠ η 1 x} =
          |(F_base.step^[t] (ν.map clampWCfg) : Measure (ℤ → GameState)).real (wordCyl x [.W]) -
            (F_base.step^[t] (ν.map clampLCfg) : Measure (ℤ → GameState)).real
              (wordCyl x [.W])| := by
        have hord : (∀ᵐ (η : Fin 2 → (ℤ → GameState)) ∂(μ₂ t : Measure _), η 0 x ≤ η 1 x) ∨
            (∀ᵐ (η : Fin 2 → (ℤ → GameState)) ∂(μ₂ t : Measure _), η 1 x ≤ η 0 x) := by
          by_cases ht : Even t
          · exact Or.inl ((liftEnv2_ae_order lPMF baseRule ν t hanti).mono fun η h ↦ by
              simp only [ht, ↓reduceIte] at h; exact h x)
          · exact Or.inr ((liftEnv2_ae_order lPMF baseRule ν t hanti).mono fun η h ↦ by
              simp only [ht, ↓reduceIte] at h; exact h x)
        rw [measureReal_ne_eq_abs_sub (μ₂ t) x hord]
        have hm_proj (i : Fin 2) : (μ₂ t : Measure (Fin 2 → (ℤ → GameState))).real
            {η | η i x = .W} = ((μ₂ t).map (fun η ↦ η i) : Measure (ℤ → GameState)).real
              (wordCyl x [.W]) := by
          rw [pm_real_map (μ₂ t) (measurable_pi_apply i) (measurableSet_wordCyl x [.W])]
          congr 2; ext η; simp [wordCyl_singleton]
        rw [hm_proj 1, hm_proj 0, coupledStep_iterate_map_proj lPMF baseRule F_base hpmf_base 2 1,
          coupledStep_iterate_map_proj lPMF baseRule F_base hpmf_base 2 0, hm_p1, hm_p0]
      simp_rw [heq_abs]
      have hL := (tendsto_iff_forall_wordCyl _ μ_base).mp (hμ_tendsto (ν.map clampLCfg)) x [.W]
      have hW := (tendsto_iff_forall_wordCyl _ μ_base).mp (hμ_tendsto (ν.map clampWCfg)) x [.W]
      simpa [sub_self, abs_zero] using (hW.sub hL).abs
    intro x₀ w
    by_cases hD : EnvelopeState.D ∈ w
    · obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hD
      have hemp : toEnvCfg ⁻¹' wordCyl x₀ w = ∅ := Set.eq_empty_of_forall_notMem fun ξ hξ ↦
        GameState.toEnvelope_ne_D (ξ (x₀ + i)) (by
          have := hξ ⟨i, hi⟩; simp only [toEnvCfg] at this; dsimp at this; rw [this, hwi])
      rw [pm_real_map _ measurable_toEnvCfg (measurableSet_wordCyl x₀ w), hemp, measureReal_empty]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hd_tendsto (x₀ + i)) (fun _ ↦ measureReal_nonneg) fun t ↦ ?_
      rw [← henc_step t, pm_real_map (μ₂ t) measurable_enc2 (measurableSet_wordCyl x₀ w)]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun η hη heq ↦ ?_)
      have hηi := hη ⟨i, hi⟩
      simp only [heq, envelopeEncode_self] at hηi
      dsimp at hηi; rw [hwi] at hηi; exact GameState.toEnvelope_ne_D _ hηi
    · let w' : List GameState := w.map clampL
      have hw : w = w'.map GameState.toEnvelope :=
        List.ext_getElem (by simp [w']) fun i hi₁ _ ↦ by
          simpa [w'] using (toEnvelope_clampL_of_ne_D (fun h ↦ hD (h ▸ List.getElem_mem hi₁))).symm
      rw [pm_real_map μ_base measurable_toEnvCfg (measurableSet_wordCyl x₀ w), hw,
        wordCyl_map_toEnvelope]
      have hbase_lim :=
        (tendsto_iff_forall_wordCyl _ μ_base).mp (hμ_tendsto (ν.map clampLCfg)) x₀ w'
      have hdiff_lim : Tendsto (fun t ↦
          (F_env.step^[t] ν : Measure (ℤ → EnvelopeState)).real (wordCyl x₀ w) -
          (F_base.step^[t] (ν.map clampLCfg) : Measure (ℤ → GameState)).real (wordCyl x₀ w'))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun t ↦ (Real.norm_eq_abs _).trans_le ?_) (by
          simpa using tendsto_finsetSum (Finset.univ : Finset (Fin w'.length)) fun i _ ↦
            hd_tendsto (x₀ + i))
        rw [← henc_step t, hw, ← hm_p0,
          ← coupledStep_iterate_map_proj lPMF baseRule F_base hpmf_base 2 0 t (liftEnv2 ν)]
        exact two_cfg_wordCyl_diff_le (μ₂ t) x₀ w'
      simpa [← hw] using hdiff_lim.add hbase_lim

end Lemma71

/-- Lemma 7.1 (generalized game): $\widehat{G}_{p,q,r}$ is ergodic iff $G_{p,q,r}$ is ergodic. -/
theorem genEnvPCA_isErgodic_iff (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    (genEnvPCA p q r hpqr).IsErgodic ↔ (genBasePCA p q r hpqr).IsErgodic :=
  env_isErgodic_iff_base (genLocalPMF p q r hpqr) baseGenRule localGenRule
    (genBasePCA p q r hpqr) (genEnvPCA p q r hpqr) baseGenRule_toEnvelope
    baseGenRule_anti localGenRule_envelopeEncode
    (fun a₀ a₁ b ↦ by rw [genLocalPMF_baseGenRule, genBasePCA_φ, genBaseTrans_apply,
      genEnvTrans_comm, genBaseTrans_apply])
    (fun a₀ a₁ b ↦ by rw [genLocalPMF_localGenRule, genEnvPCA_φ, genEnvTrans_comm])

/-- Lemma 7.1 (bond game): $\widehat{E}_{r',s'}$ is ergodic iff $E_{r',s'}$ is ergodic. -/
theorem bondEnvPCA_isErgodic_iff (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    (bondEnvPCA r' s' hrs).IsErgodic ↔ (bondBasePCA r' s' hrs).IsErgodic :=
  env_isErgodic_iff_base (bondLocalPMF r' s' hrs) baseBondRule localBondRule
    (bondBasePCA r' s' hrs) (bondEnvPCA r' s' hrs) baseBondRule_toEnvelope
    baseBondRule_anti localBondRule_envelopeEncode
    (fun a₀ a₁ b ↦ by rw [bondLocalPMF_baseBondRule, bondBasePCA_φ, bondBaseTrans_apply,
      bondEnvTrans_comm, bondBaseTrans_apply])
    (fun a₀ a₁ b ↦ by rw [bondLocalPMF_localBondRule, bondEnvPCA_φ, bondEnvTrans_comm])

/-! ### 5. Finite-Horizon Truncation and Zero-Draw Ergodicity Equivalence (Theorem 6) -/

private def trunc {L : Type*} (envRule : L → EnvelopeState → EnvelopeState → EnvelopeState) :
    ℕ → ((ℤ × ℤ) → L) → ℤ × ℤ → EnvelopeState
  | 0, _, _ => .D
  | t + 1, ω, v =>
      envRule (ω v) (trunc envRule t ω (v.1 + 1, v.2)) (trunc envRule t ω (v.1, v.2 + 1))

/-- `t`-step truncated outcome at vertex `v` on generalized percolation board `ω`. -/
def genTrunc : ℕ → GenBoard → ℤ × ℤ → EnvelopeState := trunc localGenRule

/-- `t`-step truncated outcome at vertex `v` on bond percolation board `ω`. -/
def bondTrunc : ℕ → BondBoard → ℤ × ℤ → EnvelopeState := trunc localBondRule

@[simp, grind =] lemma genTrunc_zero (ω : GenBoard) (v : ℤ × ℤ) : genTrunc 0 ω v = .D := by rfl
@[simp, grind =] lemma genTrunc_succ (t : ℕ) (ω : GenBoard) (v : ℤ × ℤ) : genTrunc (t + 1) ω v =
    localGenRule (ω v) (genTrunc t ω (v.1 + 1, v.2)) (genTrunc t ω (v.1, v.2 + 1)) := by rfl
@[simp, grind =] lemma bondTrunc_zero (ω : BondBoard) (v : ℤ × ℤ) :
    bondTrunc 0 ω v = .D := by rfl
@[simp, grind =] lemma bondTrunc_succ (t : ℕ) (ω : BondBoard) (v : ℤ × ℤ) : bondTrunc (t + 1) ω v =
    localBondRule (ω v) (bondTrunc t ω (v.1 + 1, v.2)) (bondTrunc t ω (v.1, v.2 + 1)) := by rfl

private lemma localGenRule_refines (lbl : GenLocalLabel) {a₀ a₀' a₁ a₁' : EnvelopeState}
    (h₀ : a₀'.Refines a₀) (h₁ : a₁'.Refines a₁) :
    (localGenRule lbl a₀' a₁').Refines (localGenRule lbl a₀ a₁) := by
  rcases lbl with ⟨s, e₀, e₁⟩
  cases s <;> cases e₀ <;> cases e₁ <;> cases a₀ <;> cases a₀' <;> cases a₁ <;> cases a₁' <;>
    simp [EnvelopeState.refines_def, localGenRule_def] at h₀ h₁ ⊢

private lemma localBondRule_refines (lbl : BondLocalLabel) {a₀ a₀' a₁ a₁' : EnvelopeState}
    (h₀ : a₀'.Refines a₀) (h₁ : a₁'.Refines a₁) :
    (localBondRule lbl a₀' a₁').Refines (localBondRule lbl a₀ a₁) := by
  rcases lbl with ⟨e₀, e₁⟩
  cases e₀ <;> cases e₁ <;> cases a₀ <;> cases a₀' <;> cases a₁ <;> cases a₁' <;>
    simp [EnvelopeState.refines_def, localBondRule_def] at h₀ h₁ ⊢

private lemma genWinLose_imp_genTrunc (ω : GenBoard) (t : ℕ) :
    (∀ v, genWinBy ω v t → genTrunc (t + 1) ω v = .W) ∧
      (∀ v, genLoseBy ω v t → genTrunc (t + 1) ω v = .L) := by
  induction t with
  | zero =>
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [genWinBy_zero] at hv; rw [genTrunc_succ, localGenRule_eq_W_iff]; exact Or.inl hv
    · rw [genLoseBy_zero] at hv; rw [genTrunc_succ, localGenRule_eq_L_iff]; exact Or.inl hv
  | succ t ih =>
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [genWinBy_succ] at hv; rw [genTrunc_succ, localGenRule_eq_W_iff]
      exact hv.imp id fun ⟨ho, h⟩ ↦ ⟨ho, h.elim (fun ⟨hr, hw⟩ ↦ Or.inl ⟨hr, ih.2 _ hw⟩)
        (fun ⟨hu, hw⟩ ↦ Or.inr ⟨hu, ih.2 _ hw⟩)⟩
    · rw [genLoseBy_succ] at hv; rw [genTrunc_succ, localGenRule_eq_L_iff]
      exact hv.imp id fun ⟨ho, hr, hu⟩ ↦ ⟨ho, hr.imp id (ih.1 _), hu.imp id (ih.1 _)⟩

lemma genWinBy_imp_genTrunc {ω : GenBoard} {v : ℤ × ℤ} {t : ℕ} (h : genWinBy ω v t) :
    genTrunc (t + 1) ω v = .W := (genWinLose_imp_genTrunc ω t).1 v h
lemma genLoseBy_imp_genTrunc {ω : GenBoard} {v : ℤ × ℤ} {t : ℕ} (h : genLoseBy ω v t) :
    genTrunc (t + 1) ω v = .L := (genWinLose_imp_genTrunc ω t).2 v h

private lemma genTrunc_imp_genWinLose (ω : GenBoard) (t : ℕ) :
    (∀ v, genTrunc (t + 1) ω v = .W → genWinBy ω v (t + 1)) ∧
      (∀ v, genTrunc (t + 1) ω v = .L → genLoseBy ω v (t + 1)) := by
  induction t with
  | zero =>
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [genTrunc_succ, localGenRule_eq_W_iff] at hv
      rcases hv with ht | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;>
        [exact (genWinBy_succ ..).2 (Or.inl ht); cases h; cases h]
    · rw [genTrunc_succ, localGenRule_eq_L_iff] at hv
      rcases hv with ht | ⟨_, ⟨hr | h, _⟩⟩ <;> [exact (genLoseBy_succ ..).2 (Or.inl ht);
        exact (genLoseBy_succ ..).2 (Or.inr ⟨‹_›, Or.inl hr, by cases ‹_ ∨ _› with
          | inl hu => exact Or.inl hu | inr h => cases h⟩); cases h]
  | succ t ih =>
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [genTrunc_succ, localGenRule_eq_W_iff] at hv; rw [genWinBy_succ]
      exact hv.imp id fun ⟨ho, h⟩ ↦ ⟨ho, h.elim (fun ⟨hr, hw⟩ ↦ Or.inl ⟨hr, ih.2 _ hw⟩)
        (fun ⟨hu, hw⟩ ↦ Or.inr ⟨hu, ih.2 _ hw⟩)⟩
    · rw [genTrunc_succ, localGenRule_eq_L_iff] at hv; rw [genLoseBy_succ]
      exact hv.imp id fun ⟨ho, hr, hu⟩ ↦ ⟨ho, hr.imp id (ih.1 _), hu.imp id (ih.1 _)⟩

lemma genTrunc_eq_W_imp_genWinBy {ω : GenBoard} {v : ℤ × ℤ} {t : ℕ}
    (h : genTrunc (t + 1) ω v = .W) : genWinBy ω v (t + 1) := (genTrunc_imp_genWinLose ω t).1 v h
lemma genTrunc_eq_L_imp_genLoseBy {ω : GenBoard} {v : ℤ × ℤ} {t : ℕ}
    (h : genTrunc (t + 1) ω v = .L) : genLoseBy ω v (t + 1) := (genTrunc_imp_genWinLose ω t).2 v h

private lemma bondTrunc_iff_bondWinLose (ω : BondBoard) (t : ℕ) :
    (∀ v, bondTrunc t ω v = .W ↔ bondWinBy ω v t) ∧
      (∀ v, bondTrunc t ω v = .L ↔ bondLoseBy ω v t) := by
  induction t with
  | zero => exact ⟨fun v ↦ by simp, fun v ↦ by simp⟩
  | succ t ih => exact ⟨fun v ↦ by rw [bondTrunc_succ, localBondRule_eq_W_iff, bondWinBy_succ,
      ih.2, ih.2], fun v ↦ by rw [bondTrunc_succ, localBondRule_eq_L_iff, bondLoseBy_succ,
      ih.1, ih.1]⟩

lemma bondTrunc_eq_W_iff (t : ℕ) (ω : BondBoard) (v : ℤ × ℤ) :
    bondTrunc t ω v = .W ↔ bondWinBy ω v t := (bondTrunc_iff_bondWinLose ω t).1 v
lemma bondTrunc_eq_L_iff (t : ℕ) (ω : BondBoard) (v : ℤ × ℤ) :
    bondTrunc t ω v = .L ↔ bondLoseBy ω v t := (bondTrunc_iff_bondWinLose ω t).2 v

private noncomputable def boardPM {L : Type*} [MeasurableSpace L] (lPMF : PMF L) :
    ProbabilityMeasure ((ℤ × ℤ) → L) :=
  ⟨Measure.infinitePi (fun _ : ℤ × ℤ ↦ lPMF.toMeasure), inferInstance⟩

private lemma measurable_trunc {L : Type*} [Finite L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (envRule : L → EnvelopeState → EnvelopeState → EnvelopeState)
    (t : ℕ) (v : ℤ × ℤ) : Measurable (fun ω : (ℤ × ℤ) → L ↦ trunc envRule t ω v) := by
  induction t generalizing v with
  | zero => exact measurable_const
  | succ t ih => exact (measurable_of_finite fun q : L × EnvelopeState × EnvelopeState ↦
      envRule q.1 q.2.1 q.2.2).comp ((measurable_pi_apply v).prodMk ((ih _).prodMk (ih _)))

private lemma trunc_dependsOn_upper {L : Type*}
    (envRule : L → EnvelopeState → EnvelopeState → EnvelopeState) (t : ℕ) (v : ℤ × ℤ)
    (ω₁ ω₂ : (ℤ × ℤ) → L) (h : ∀ u : ℤ × ℤ, v.1 + v.2 ≤ u.1 + u.2 → ω₁ u = ω₂ u) :
    trunc envRule t ω₁ v = trunc envRule t ω₂ v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    dsimp only [trunc]
    rw [h v le_rfl, ih _ (fun u hu ↦ h u (by omega)), ih _ (fun u hu ↦ h u (by omega))]

private lemma trunc_refines {L : Type*}
    (envRule : L → EnvelopeState → EnvelopeState → EnvelopeState)
    (href : ∀ lbl a₀ a₀' a₁ a₁', a₀'.Refines a₀ → a₁'.Refines a₁ →
      (envRule lbl a₀' a₁').Refines (envRule lbl a₀ a₁)) (ω : (ℤ × ℤ) → L) (t : ℕ) (v : ℤ × ℤ) :
    (trunc envRule (t + 1) ω v).Refines (trunc envRule t ω v) := by
  induction t generalizing v with
  | zero => exact EnvelopeState.refines_D _
  | succ t ih => exact href (ω v) _ _ _ _ (ih _) (ih _)

private lemma sandwich_wordCyl_diff_core (μ₃ : ProbabilityMeasure (Fin 3 → (ℤ → GameState)))
    (hSand : ∀ᵐ η ∂(μ₃ : Measure (Fin 3 → (ℤ → GameState))), Sandwich (η 0) (η 1) (η 2))
    (hm_enc : Measurable (fun (η : Fin 3 → (ℤ → GameState)) x ↦
      envelopeEncode (η 0 x) (η 2 x)))
    (x₀ : ℤ) (w : List GameState) :
    |(μ₃.map (fun η ↦ η 1) : Measure (ℤ → GameState)).real (wordCyl x₀ w) -
        (μ₃.map (fun η ↦ η 0) : Measure (ℤ → GameState)).real (wordCyl x₀ w)| ≤
      ∑ i : Fin w.length, (μ₃.map (fun η x ↦ envelopeEncode (η 0 x) (η 2 x)) :
        Measure (ℤ → EnvelopeState)).real (wordCyl (x₀ + i) [.D]) := by
  let A₀ : Set (Fin 3 → (ℤ → GameState)) := {η | η 0 ∈ wordCyl x₀ w}
  let A₁ : Set (Fin 3 → (ℤ → GameState)) := {η | η 1 ∈ wordCyl x₀ w}
  let Bad : Set (Fin 3 → (ℤ → GameState)) :=
    ⋃ i : Fin w.length, {η : Fin 3 → (ℤ → GameState) | η 0 (x₀ + i) ≠ η 2 (x₀ + i)}
  have hae : ∀ᵐ (η : Fin 3 → (ℤ → GameState)) ∂(μ₃ : Measure _),
      ∀ x, η 0 x = η 2 x → η 1 x = η 0 x :=
    hSand.mono fun η h x h02 ↦ h.elim (fun ha ↦ le_antisymm (h02 ▸ (ha x).2) (ha x).1)
      (fun hb ↦ le_antisymm (hb x).2 (h02 ▸ (hb x).1))
  have hle : ∀ {S T : Set (Fin 3 → (ℤ → GameState))},
      (∀ᵐ η ∂(μ₃ : Measure _), η ∈ S → η ∉ Bad → η ∈ T) →
      (μ₃ : Measure _).real S ≤ (μ₃ : Measure _).real T + (μ₃ : Measure _).real Bad := fun hST ↦
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hST.mono fun η h hS ↦ by
      by_cases hB : η ∈ Bad <;> [exact Or.inr hB; exact Or.inl (h hS hB)]))).trans
      (measureReal_union_le _ Bad)
  have hneq (η : Fin 3 → (ℤ → GameState)) (hB : η ∉ Bad) (i : Fin w.length) :
      η 0 (x₀ + i) = η 2 (x₀ + i) := by_contra fun hc ↦ hB (Set.mem_iUnion.mpr ⟨i, hc⟩)
  have h01 := hle (S := A₀) (T := A₁) (hae.mono fun η hη hA₀ hB i ↦ by
    rw [hη (x₀ + i) (hneq η hB i)]; exact hA₀ i)
  have h10 := hle (S := A₁) (T := A₀) (hae.mono fun η hη hA₁ hB i ↦ by
    rw [← hη (x₀ + i) (hneq η hB i)]; exact hA₁ i)
  have hm_A (j : Fin 3) : (μ₃.map (fun η ↦ η j) : Measure (ℤ → GameState)).real (wordCyl x₀ w) =
      (μ₃ : Measure (Fin 3 → (ℤ → GameState))).real
        {η : Fin 3 → (ℤ → GameState) | η j ∈ wordCyl x₀ w} := by
    rw [pm_real_map μ₃ (measurable_pi_apply j) (measurableSet_wordCyl x₀ w)]; rfl
  have hm_term (i : Fin w.length) :
      (μ₃ : Measure (Fin 3 → (ℤ → GameState))).real {η | η 0 (x₀ + i) ≠ η 2 (x₀ + i)} =
      (μ₃.map (fun η x ↦ envelopeEncode (η 0 x) (η 2 x)) :
        Measure (ℤ → EnvelopeState)).real (wordCyl (x₀ + i) [.D]) := by
    rw [pm_real_map μ₃ hm_enc (measurableSet_wordCyl (x₀ + i) [.D])]
    congr 2; ext η; simp only [wordCyl_singleton]
    cases h0 : η 0 (x₀ + i) <;> cases h2 : η 2 (x₀ + i) <;> simp_all
  have hm_Bad : (μ₃ : Measure (Fin 3 → (ℤ → GameState))).real Bad ≤ ∑ i : Fin w.length,
      (μ₃.map (fun η x ↦ envelopeEncode (η 0 x) (η 2 x)) :
        Measure (ℤ → EnvelopeState)).real (wordCyl (x₀ + i) [.D]) :=
    (measureReal_iUnion_fintype_le (μ₃ : Measure (Fin 3 → (ℤ → GameState))) _).trans
      (by simp_rw [hm_term]; exact le_rfl)
  rw [hm_A 1, hm_A 0]; exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

section Theorem6

variable {L : Type*} [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
  (lPMF : PMF L) (baseRule : L → GameState → GameState → GameState)
  (envRule : L → EnvelopeState → EnvelopeState → EnvelopeState)
  (F_base : OneDimPCA GameState) (F_env : OneDimPCA EnvelopeState)

private lemma iterate_step_diracD_eq_trunc [Nonempty L]
    (hpmf_env : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | envRule l a₀ a₁ = b} = ENNReal.ofReal (F_env.φ a₀ a₁ b))
    (hcomm_env : ∀ a₀ a₁ b, F_env.φ a₀ a₁ b = F_env.φ a₁ a₀ b) (t : ℕ) (k : ℤ) :
    F_env.step^[t] (diracCfg EnvelopeState.D) =
      (boardPM lPMF).map (fun ω x ↦ trunc envRule t ω (x, k - x)) := by
  induction t generalizing k with
  | zero => exact (pm_map_const_diracCfg (boardPM lPMF) EnvelopeState.D).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (k + 1)]
    exact step_diagonal_law_general lPMF (fun ω x ↦ trunc envRule (t + 1) ω (x, k - x))
      (fun ω x ↦ trunc envRule t ω (x, (k + 1) - x)) envRule F_env k
      (fun x ↦ measurable_trunc envRule (t + 1) _) (fun x ↦ measurable_trunc envRule t _)
      (fun ω x ↦ by dsimp only [trunc]; congr 2 <;> [ext <;> omega; ext <;> omega])
      (fun x ω₁ ω₂ h ↦ trunc_dependsOn_upper envRule t _ ω₁ ω₂ fun u hu ↦ h u (by omega))
      (fun a₀ a₁ b ↦ by rw [hpmf_env, hcomm_env]) hcomm_env

private lemma sandwich_wordCyl_diff_le
    (hanti : ∀ l a₀ a₁ b₀ b₁, a₀ ≤ b₀ → a₁ ≤ b₁ → baseRule l b₀ b₁ ≤ baseRule l a₀ a₁)
    (henv_enc : ∀ l a₀ a₁ b₀ b₁, a₀ ≤ b₀ → a₁ ≤ b₁ →
      envRule l (envelopeEncode a₀ b₀) (envelopeEncode a₁ b₁) =
        envelopeEncode (baseRule l a₀ a₁) (baseRule l b₀ b₁))
    (hpmf_base : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | baseRule l a₀ a₁ = b} = ENNReal.ofReal (F_base.φ a₀ a₁ b))
    (hpmf_env : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | envRule l a₀ a₁ = b} = ENNReal.ofReal (F_env.φ a₀ a₁ b))
    (ν : ProbabilityMeasure (ℤ → GameState)) (t : ℕ) (x₀ : ℤ) (w : List GameState) :
    |(F_base.step^[t] ν : Measure (ℤ → GameState)).real (wordCyl x₀ w) -
        (F_base.step^[t] (diracCfg GameState.L) : Measure (ℤ → GameState)).real (wordCyl x₀ w)| ≤
      (w.length : ℝ) * cylProb (F_env.step^[t] (diracCfg EnvelopeState.D)) [.D] := by
  let f3 : (ℤ → GameState) → Fin 3 → (ℤ → GameState) := fun ξ ↦ ![fun _ ↦ .L, ξ, fun _ ↦ .W]
  let lift3 : ProbabilityMeasure (Fin 3 → (ℤ → GameState)) := ν.map f3
  have hm_lift3 : Measurable f3 := measurable_pi_iff.2 fun i ↦ by
    fin_cases i <;> [exact measurable_const; exact measurable_id; exact measurable_const]
  let μ₃ := (coupledStep lPMF baseRule 3)^[t] lift3
  have hm0 : lift3.map (fun η ↦ η 0) = diracCfg .L := by
    rw [pm_map_comp ν hm_lift3 (measurable_pi_apply 0)]
    exact pm_map_const_diracCfg ν GameState.L
  have hm1 : lift3.map (fun η ↦ η 1) = ν := by
    rw [pm_map_comp ν hm_lift3 (measurable_pi_apply 1)]; exact pm_map_id ν
  have hm02 : lift3.map (fun η x ↦ envelopeEncode (η 0 x) (η 2 x)) = diracCfg .D := by
    rw [pm_map_comp ν hm_lift3 (measurable_enc 0 2)]; exact pm_map_const_diracCfg ν EnvelopeState.D
  have hSand₀ : ∀ᵐ η ∂(lift3 : Measure (Fin 3 → (ℤ → GameState))), Sandwich (η 0) (η 1) (η 2) :=
    ((ae_map_forall_le ν hm_lift3 0 1 fun ξ x ↦ GameState.L_le (ξ x)).and
      (ae_map_forall_le ν hm_lift3 1 2 fun ξ x ↦ GameState.le_W (ξ x))).mono
      fun η ⟨h01, h12⟩ ↦ Or.inl fun x ↦ ⟨h01 x, h12 x⟩
  have hSand : ∀ᵐ η ∂(μ₃ : Measure (Fin 3 → (ℤ → GameState))), Sandwich (η 0) (η 1) (η 2) :=
    coupledStep_iterate_ae_inv lPMF baseRule (measurableSet_sandwich 0 1 2)
      (fun l _ h ↦ h.elim
        (fun hle ↦ Or.inr fun x ↦ ⟨hanti (l x) _ _ _ _ (hle x).2 (hle (x + 1)).2,
          hanti (l x) _ _ _ _ (hle x).1 (hle (x + 1)).1⟩)
        (fun hge ↦ Or.inl fun x ↦ ⟨hanti (l x) _ _ _ _ (hge x).2 (hge (x + 1)).2,
          hanti (l x) _ _ _ _ (hge x).1 (hge (x + 1)).1⟩)) hSand₀ t
  have h02 : ∀ᵐ η ∂(lift3 : Measure (Fin 3 → (ℤ → GameState))), SameOrder (η 0) (η 2) :=
    (ae_map_forall_le ν hm_lift3 0 2 fun _ _ ↦ GameState.L_le .W).mono fun _ h ↦ Or.inl h
  have hcore := sandwich_wordCyl_diff_core μ₃ hSand (measurable_enc 0 2) x₀ w
  rw [show μ₃.map (fun η ↦ η 1) = F_base.step^[t] ν from by
        rw [← hm1]; exact coupledStep_iterate_map_proj lPMF baseRule F_base hpmf_base 3 1 t lift3,
      show μ₃.map (fun η ↦ η 0) = F_base.step^[t] (diracCfg .L) from by
        rw [← hm0]; exact coupledStep_iterate_map_proj lPMF baseRule F_base hpmf_base 3 0 t lift3,
      show μ₃.map (fun η x ↦ envelopeEncode (η 0 x) (η 2 x)) = F_env.step^[t] (diracCfg .D) from by
        rw [← hm02]; exact coupledStep_iterate_map_envelopeEncode lPMF baseRule envRule F_env
          hanti henv_enc hpmf_env 0 2 lift3 h02 t] at hcore
  refine hcore.trans_eq ?_
  have hterm (i : Fin w.length) : (F_env.step^[t] (diracCfg EnvelopeState.D) :
      Measure (ℤ → EnvelopeState)).real (wordCyl (x₀ + i) [.D]) =
      cylProb (F_env.step^[t] (diracCfg EnvelopeState.D)) [.D] :=
    measureReal_wordCyl_eq_cylProb
      (isTransInvariant_iterate_step F_env (isTransInvariant_diracCfg .D) t) (x₀ + i) [.D]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma noDraw_iff_isErgodic_general [Nonempty L]
    (isDraw : ((ℤ × ℤ) → L) → ℤ × ℤ → Prop)
    (hbase_env : ∀ l a₀ a₁, (baseRule l a₀ a₁).toEnvelope = envRule l a₀.toEnvelope a₁.toEnvelope)
    (hanti : ∀ l a₀ a₁ b₀ b₁, a₀ ≤ b₀ → a₁ ≤ b₁ → baseRule l b₀ b₁ ≤ baseRule l a₀ a₁)
    (henv_enc : ∀ l a₀ a₁ b₀ b₁, a₀ ≤ b₀ → a₁ ≤ b₁ →
      envRule l (envelopeEncode a₀ b₀) (envelopeEncode a₁ b₁) =
        envelopeEncode (baseRule l a₀ a₁) (baseRule l b₀ b₁))
    (hpmf_base : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | baseRule l a₀ a₁ = b} = ENNReal.ofReal (F_base.φ a₀ a₁ b))
    (hpmf_env : ∀ a₀ a₁ b,
      lPMF.toMeasure {l | envRule l a₀ a₁ = b} = ENNReal.ofReal (F_env.φ a₀ a₁ b))
    (hcomm_env : ∀ a₀ a₁ b, F_env.φ a₀ a₁ b = F_env.φ a₁ a₀ b)
    (hrefines : ∀ lbl a₀ a₀' a₁ a₁', a₀'.Refines a₀ → a₁'.Refines a₁ →
      (envRule lbl a₀' a₁').Refines (envRule lbl a₀ a₁))
    (hinter : (⋂ t : ℕ, {ω : (ℤ × ℤ) → L | trunc envRule t ω (0, 0) = .D}) =
      {ω | isDraw ω (0, 0)}) :
    (boardPM lPMF : Measure ((ℤ × ℤ) → L)).real {ω | isDraw ω (0, 0)} = 0 ↔ F_base.IsErgodic := by
  have htendsto_D : Tendsto (fun t ↦ (F_env.step^[t] (diracCfg EnvelopeState.D) :
      Measure (ℤ → EnvelopeState)).real (wordCyl 0 [.D]))
      atTop (𝓝 ((boardPM lPMF : Measure ((ℤ × ℤ) → L)).real {ω | isDraw ω (0, 0)})) := by
    let s : ℕ → Set ((ℤ × ℤ) → L) := fun t ↦ {ω | trunc envRule t ω (0, 0) = .D}
    have hs_eq (t : ℕ) : (F_env.step^[t] (diracCfg EnvelopeState.D) :
        Measure (ℤ → EnvelopeState)).real (wordCyl 0 [.D]) =
        (boardPM lPMF : Measure _).real (s t) := by
      rw [iterate_step_diracD_eq_trunc lPMF envRule F_env hpmf_env hcomm_env t 0,
        pm_real_map _ (measurable_pi_iff.2 fun _ ↦ measurable_trunc envRule t _)
          (measurableSet_wordCyl 0 [.D])]
      congr 2; ext ω; simp [s, wordCyl_singleton]
    have hs_anti : Antitone s := antitone_nat_of_succ_le fun t ω hω ↦ by
      have href := trunc_refines envRule hrefines ω t (0, 0)
      change (trunc envRule (t + 1) ω (0, 0)).Refines (trunc envRule t ω (0, 0)) at href
      rw [show trunc envRule (t + 1) ω (0, 0) = .D from hω] at href
      cases h : trunc envRule t ω (0, 0) <;> simp_all [s]
    have hs_m (t : ℕ) : NullMeasurableSet (s t) (boardPM lPMF : Measure ((ℤ × ℤ) → L)) :=
      ((measurable_trunc envRule t (0, 0))
        (MeasurableSet.of_discrete (s := {EnvelopeState.D}))).nullMeasurableSet
    have hs_lim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop hs_m hs_anti ⟨0, measure_ne_top _ _⟩)
    rw [hinter] at hs_lim; simpa only [hs_eq, Function.comp_def, measureReal_def] using hs_lim
  constructor
  · intro hzero; rw [hzero] at htendsto_D
    have hD_lim : Tendsto (fun t ↦ cylProb (F_env.step^[t] (diracCfg .D)) [.D]) atTop (𝓝 0) :=
      htendsto_D
    have hbound := sandwich_wordCyl_diff_le lPMF baseRule envRule F_base F_env hanti henv_enc
      hpmf_base hpmf_env
    have hcauchy (x₀ : ℤ) (w : List GameState) :
        CauchySeq (fun t ↦ (F_base.step^[t] (diracCfg .L) :
          Measure (ℤ → GameState)).real (wordCyl x₀ w)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp (by
        simpa using tendsto_const_nhds.mul hD_lim :
          Tendsto (fun t ↦ (w.length : ℝ) *
            cylProb (F_env.step^[t] (diracCfg .D)) [.D]) atTop (𝓝 0))) ε hε)
      have hdist {a b : ℕ} (ha : N ≤ a) (hab : a ≤ b) :
          dist ((F_base.step^[b] (diracCfg .L) : Measure (ℤ → GameState)).real (wordCyl x₀ w))
            ((F_base.step^[a] (diracCfg .L) :
              Measure (ℤ → GameState)).real (wordCyl x₀ w)) < ε := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        rw [Function.iterate_add_apply, Real.dist_eq]
        refine (hbound _ _ x₀ w).trans_lt ?_
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (cylProb_nonneg _ _))] using hN a ha
      exact ⟨N, fun m hm n hn ↦ (le_total n m).elim (hdist hn) fun hmn ↦
        (dist_comm _ _).trans_lt (hdist hm hmn)⟩
    obtain ⟨μ_base, _, φ, hφ_mono, hφ_lim⟩ :=
      isSeqCompact_univ (fun t ↦ Set.mem_univ (F_base.step^[t] (diracCfg GameState.L)))
    have hdiracL_lim : Tendsto (fun t ↦ F_base.step^[t] (diracCfg .L)) atTop (𝓝 μ_base) :=
      (tendsto_iff_forall_wordCyl _ μ_base).mpr fun x₀ w ↦ tendsto_nhds_of_cauchySeq_of_subseq
        (hcauchy x₀ w) hφ_mono.tendsto_atTop ((tendsto_iff_forall_wordCyl _ μ_base).mp hφ_lim x₀ w)
    have hconv_base (ν : ProbabilityMeasure (ℤ → GameState)) :
        Tendsto (fun t ↦ F_base.step^[t] ν) atTop (𝓝 μ_base) :=
      (tendsto_iff_forall_wordCyl _ μ_base).mpr fun x₀ w ↦ by
        have hdiff : Tendsto (fun t ↦
            (F_base.step^[t] ν : Measure (ℤ → GameState)).real (wordCyl x₀ w) -
              (F_base.step^[t] (diracCfg .L) : Measure (ℤ → GameState)).real
                (wordCyl x₀ w)) atTop (𝓝 0) :=
          squeeze_zero_norm (fun t ↦ (Real.norm_eq_abs _).trans_le (hbound ν t x₀ w))
            (by simpa using tendsto_const_nhds.mul hD_lim)
        simpa using hdiff.add ((tendsto_iff_forall_wordCyl _ μ_base).mp hdiracL_lim x₀ w)
    have hstat_base : F_base.IsStationary μ_base := by
      rw [OneDimPCA.isStationary_iff]
      exact tendsto_nhds_unique (tendsto_step_of_tendsto F_base hdiracL_lim) (by
        simpa only [← Function.iterate_succ_apply'] using
          (tendsto_add_atTop_iff_nat 1).mpr hdiracL_lim)
    exact isErgodic_of_tendsto F_base μ_base hstat_base hconv_base
  · intro h_base
    obtain ⟨μ_env, _, _, hμ_tendsto⟩ := (env_isErgodic_iff_base lPMF baseRule envRule F_base F_env
      hbase_env hanti henv_enc hpmf_base hpmf_env).2 h_base
    have hμ_D := isErgodic_env_zero_D lPMF baseRule envRule F_base F_env hbase_env hpmf_base
      hpmf_env hμ_tendsto 0
    have hD_conv := (tendsto_iff_forall_wordCyl _ μ_env).mp (hμ_tendsto (diracCfg .D)) 0 [.D]
    rw [hμ_D] at hD_conv; exact tendsto_nhds_unique htendsto_D hD_conv

end Theorem6

/-- Theorem 6 (generalized percolation game): the draw probability from `(0, 0)` vanishes iff
$G_{p,q,r}$ is ergodic. -/
theorem genNoDraw_iff_isErgodic (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    (genBoardMeasure p q r hpqr : Measure GenBoard).real {ω | GenIsDraw ω (0, 0)} = 0 ↔
      (genBasePCA p q r hpqr).IsErgodic := by
  refine noDraw_iff_isErgodic_general (genLocalPMF p q r hpqr) baseGenRule localGenRule
    (genBasePCA p q r hpqr) (genEnvPCA p q r hpqr) GenIsDraw baseGenRule_toEnvelope
    baseGenRule_anti localGenRule_envelopeEncode
    (fun a₀ a₁ b ↦ by rw [genLocalPMF_baseGenRule, genBasePCA_φ, genBaseTrans_apply,
      genEnvTrans_comm, genBaseTrans_apply])
    (fun a₀ a₁ b ↦ by rw [genLocalPMF_localGenRule, genEnvPCA_φ, genEnvTrans_comm])
    (genEnvTrans_comm p q r) localGenRule_refines ?_
  ext ω
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, GenIsDraw_iff, GenPlayer1Wins_iff_exists_genWinBy,
    GenPlayer2Wins_iff_exists_genLoseBy, not_exists]
  refine ⟨fun h ↦ ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩, fun ⟨h1, h2⟩ t ↦ ?_⟩
  · have hw : trunc localGenRule (n + 1) ω (0, 0) = .W := genWinBy_imp_genTrunc hn
    rw [h (n + 1)] at hw; cases hw
  · have hl : trunc localGenRule (n + 1) ω (0, 0) = .L := genLoseBy_imp_genTrunc hn
    rw [h (n + 1)] at hl; cases hl
  · cases t with
    | zero => exact genTrunc_zero ω (0, 0)
    | succ t =>
      change genTrunc (t + 1) ω (0, 0) = .D
      cases h : genTrunc (t + 1) ω (0, 0) with
      | D => rfl
      | W => exact absurd (genTrunc_eq_W_imp_genWinBy h) (h1 (t + 1))
      | L => exact absurd (genTrunc_eq_L_imp_genLoseBy h) (h2 (t + 1))

/-- Theorem 6 (bond percolation game): the draw probability from `(0, 0)` vanishes iff
$E_{r',s'}$ is ergodic. -/
theorem bondNoDraw_iff_isErgodic (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    (bondBoardMeasure r' s' hrs : Measure BondBoard).real {ω | BondIsDraw ω (0, 0)} = 0 ↔
      (bondBasePCA r' s' hrs).IsErgodic := by
  refine noDraw_iff_isErgodic_general (bondLocalPMF r' s' hrs) baseBondRule localBondRule
    (bondBasePCA r' s' hrs) (bondEnvPCA r' s' hrs) BondIsDraw baseBondRule_toEnvelope
    baseBondRule_anti localBondRule_envelopeEncode
    (fun a₀ a₁ b ↦ by rw [bondLocalPMF_baseBondRule, bondBasePCA_φ, bondBaseTrans_apply,
      bondEnvTrans_comm, bondBaseTrans_apply])
    (fun a₀ a₁ b ↦ by rw [bondLocalPMF_localBondRule, bondEnvPCA_φ, bondEnvTrans_comm])
    (bondEnvTrans_comm r' s') localBondRule_refines ?_
  ext ω
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, BondIsDraw_iff,
    BondPlayer1Wins_iff_exists_bondWinBy, BondPlayer2Wins_iff_exists_bondLoseBy, not_exists]
  refine ⟨fun h ↦ ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩, fun ⟨h1, h2⟩ t ↦ ?_⟩
  · have hw : trunc localBondRule n ω (0, 0) = .W := (bondTrunc_eq_W_iff n ω (0, 0)).2 hn
    rw [h n] at hw; cases hw
  · have hl : trunc localBondRule n ω (0, 0) = .L := (bondTrunc_eq_L_iff n ω (0, 0)).2 hn
    rw [h n] at hl; cases hl
  · change bondTrunc t ω (0, 0) = .D
    cases h : bondTrunc t ω (0, 0) with
    | D => rfl
    | W => exact absurd ((bondTrunc_eq_W_iff t ω (0, 0)).1 h) (h1 t)
    | L => exact absurd ((bondTrunc_eq_L_iff t ω (0, 0)).1 h) (h2 t)

end Papers.arxiv_2405_12199
