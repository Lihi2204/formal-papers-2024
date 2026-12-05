module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Configuration, Observable, and State Spaces for Open Active Soft Matter Systems

This module formalizes the foundational configuration, observable, and state spaces together with
the duality pairing and mean-value functional for an open many-entity system composed of a tracer
stochastic process (`◇`) and a non-fixed number of identical environment entities (`1, ..., n`)
with single-entity state space `Ω = 𝓙 × 𝓤`.

## Main declarations

- `Papers.arxiv_2412_09137.EntityState`, `Papers.arxiv_2412_09137.entityMeasure`: product
  phase space `𝓙 × 𝓤` of species and microscopic state, with counting-times-reference measure.
- `Papers.arxiv_2412_09137.Config`, `Papers.arxiv_2412_09137.configMeasure`: `(1 + n)`-entity
  configuration space `Ω × (Fin n → Ω)` and its product measure `μ ⊗ μ^{⊗ n}`.
- `Papers.arxiv_2412_09137.IsEnvSymmetric`: invariance of functions on `Config Ω n` under all
  permutations `Equiv.Perm (Fin n)` of environment entities.
- `Papers.arxiv_2412_09137.ObservableSector`, `Papers.arxiv_2412_09137.ObservableSeq`:
  environment-symmetric bounded Borel observables `C_{1+n}` and weighted sequence space `C_γ`
  equipped with `‖b‖_{C_γ} = ⨆ n, (γ ^ n / n!) * ‖b_{1+n}‖`.
- `Papers.arxiv_2412_09137.StateSector`, `Papers.arxiv_2412_09137.StateSeq`:
  environment-symmetric integrable states `L^1_{1+n}` (as a closed Banach subspace of `L^1`) and
  weighted sequence space `L^1_α` equipped with `‖f‖_{L^1_α} = ∑' n, α ^ n * ‖f_{1+n}‖`.
- `Papers.arxiv_2412_09137.sectorPairing`, `Papers.arxiv_2412_09137.seqPairing`,
  `Papers.arxiv_2412_09137.grandNormFactor`, `Papers.arxiv_2412_09137.meanValue`:
  duality pairing `(O, D)` and normalized expectation functional `(I, D(0))⁻¹ (O(t), D(0))`
  with convergence and boundedness under `0 < γ` and `γ⁻¹ ≤ α`.

## Source correspondence

Corresponds to Section 2 of V. I. Gerasimenko, *Towards kinetic equations of open systems of
active soft matter*, `arXiv:2412.09137` (`main.tex`, lines
213–228 and 332–358):
- Phase space `𝐮 = (j, u) ∈ 𝓙 × 𝓤` (`main.tex:215-219`): `EntityState`, `entityMeasure`.
- Observable space `C_γ` (`main.tex:221-228`): `ObservableSector`, `ObservableSeq`,
  `ObservableSeq.norm`.
- State space `L^1_α` (`main.tex:346-358`): `StateSector`, `StateSeq`, `StateSeq.norm`.
- Mean value functional `\label{averageD}` (`main.tex:334-344`, `356-358`, `392-394`):
  `grandNormFactor`, `meanValue`, `summable_seqPairing_terms`, `norm_seqPairing_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2412_09137

/-- Single-entity state space `𝓙 × 𝓤` combining species index `j ∈ 𝓙` and microscopic state
`u ∈ 𝓤`. -/
abbrev EntityState (𝓙 𝓤 : Type*) : Type _ := 𝓙 × 𝓤

/-- Reference measure on `EntityState 𝓙 𝓤` given by counting measure on species `𝓙` paired with a
reference measure `ν` on microscopic states `𝓤`. -/
noncomputable def entityMeasure {𝓙 𝓤 : Type*} [MeasurableSpace 𝓙] [MeasurableSpace 𝓤]
    (ν : Measure 𝓤) : Measure (EntityState 𝓙 𝓤) :=
  Measure.count.prod ν

/-- Unfolding identity for `entityMeasure`. -/
theorem entityMeasure_def {𝓙 𝓤 : Type*} [MeasurableSpace 𝓙] [MeasurableSpace 𝓤]
    (ν : Measure 𝓤) :
    entityMeasure (𝓙 := 𝓙) ν = Measure.count.prod ν := by
  unfold entityMeasure
  rfl

/-- Configuration space `Ω × (Fin n → Ω)` of one tracer entity `◇` and `n` environment
entities `1, ..., n`. -/
abbrev Config (Ω : Type*) (n : ℕ) : Type _ := Ω × (Fin n → Ω)

/-- Product measure `μ ⊗ μ^{⊗ n}` on `(1 + n)`-entity configurations `Config Ω n`. -/
noncomputable def configMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) :
    Measure (Config Ω n) :=
  μ.prod (Measure.pi fun _ : Fin n ↦ μ)

/-- Unfolding identity for `configMeasure`. -/
theorem configMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) :
    configMeasure μ n = μ.prod (Measure.pi fun _ : Fin n ↦ μ) := by
  unfold configMeasure
  rfl

instance instSigmaFiniteConfigMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] (n : ℕ) : SigmaFinite (configMeasure μ n) := by
  unfold configMeasure
  infer_instance

instance instIsFiniteMeasureConfigMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (n : ℕ) : IsFiniteMeasure (configMeasure μ n) := by
  unfold configMeasure
  infer_instance

/-- Permutation action of `σ : Equiv.Perm (Fin n)` on environment coordinates of `Config Ω n`,
leaving the tracer coordinate invariant. -/
def permuteEnv {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config Ω n) : Config Ω n :=
  (x.1, fun i ↦ x.2 (σ i))

@[simp] theorem permuteEnv_apply {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Config Ω n) : permuteEnv σ x = (x.1, fun i ↦ x.2 (σ i)) := by
  unfold permuteEnv
  rfl

/-- Identity permutation acts trivially on `Config Ω n`. -/
theorem permuteEnv_refl {Ω : Type*} {n : ℕ} (x : Config Ω n) :
    permuteEnv (Equiv.refl (Fin n)) x = x := by
  ext <;> rfl

/-- Composition law for `permuteEnv` on `Config Ω n`. -/
theorem permuteEnv_mul {Ω : Type*} {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : Config Ω n) :
    permuteEnv (σ * τ) x = permuteEnv τ (permuteEnv σ x) := by
  ext <;> rfl

/-- Inverse permutation cancels `permuteEnv σ` on `Config Ω n`. -/
theorem permuteEnv_symm_apply {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Config Ω n) : permuteEnv σ.symm (permuteEnv σ x) = x := by
  ext <;> simp [permuteEnv]

/-- Environment coordinate permutation is measurable. -/
@[fun_prop] theorem measurable_permuteEnv {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : Measurable (permuteEnv (Ω := Ω) σ) :=
  measurable_fst.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp measurable_snd)

/-- Environment coordinate permutation preserves the product measure `configMeasure μ n`. -/
theorem measurePreserving_permuteEnv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permuteEnv (Ω := Ω) σ) (configMeasure μ n) (configMeasure μ n) := by
  have hpi : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm
  have heq : (fun y : Fin n → Ω ↦ fun i : Fin n ↦ y (σ i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm) := by
    ext y i
    change y (σ i) = Equiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm y i
    rw [Equiv.piCongrLeft_apply]
    simp
  unfold configMeasure
  exact (MeasurePreserving.id μ).prod (heq ▸ hpi)

/-- Symmetry predicate requiring a function on `Config Ω n` to be invariant under all permutations
of the `n` environment variables. -/
def IsEnvSymmetric {Ω E : Type*} {n : ℕ} (f : Config Ω n → E) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ x : Config Ω n, f (permuteEnv σ x) = f x

@[simp] theorem isEnvSymmetric_iff {Ω E : Type*} {n : ℕ} (f : Config Ω n → E) :
    IsEnvSymmetric f ↔ ∀ σ : Equiv.Perm (Fin n), ∀ x : Config Ω n, f (permuteEnv σ x) = f x := by
  unfold IsEnvSymmetric
  rfl

/-- Constant functions on `Config Ω n` are environment-symmetric. -/
theorem isEnvSymmetric_const {Ω E : Type*} {n : ℕ} (c : E) :
    IsEnvSymmetric (fun _ : Config Ω n ↦ c) :=
  fun _ _ ↦ rfl

/-- Pointwise sum of environment-symmetric functions is environment-symmetric. -/
theorem IsEnvSymmetric.add {Ω E : Type*} [Add E] {n : ℕ} {f g : Config Ω n → E}
    (hf : IsEnvSymmetric f) (hg : IsEnvSymmetric g) :
    IsEnvSymmetric (fun x ↦ f x + g x) :=
  fun σ x ↦ congrArg₂ (· + ·) (hf σ x) (hg σ x)

/-- Pointwise difference of environment-symmetric functions is environment-symmetric. -/
theorem IsEnvSymmetric.sub {Ω E : Type*} [Sub E] {n : ℕ} {f g : Config Ω n → E}
    (hf : IsEnvSymmetric f) (hg : IsEnvSymmetric g) :
    IsEnvSymmetric (fun x ↦ f x - g x) :=
  fun σ x ↦ congrArg₂ (· - ·) (hf σ x) (hg σ x)

/-- Pointwise negation of an environment-symmetric function is environment-symmetric. -/
theorem IsEnvSymmetric.neg {Ω E : Type*} [Neg E] {n : ℕ} {f : Config Ω n → E}
    (hf : IsEnvSymmetric f) :
    IsEnvSymmetric (fun x ↦ -f x) :=
  fun σ x ↦ congrArg Neg.neg (hf σ x)

/-- Scalar multiple of an environment-symmetric function is environment-symmetric. -/
theorem IsEnvSymmetric.smul {Ω R E : Type*} [SMul R E] {n : ℕ} (c : R)
    {f : Config Ω n → E} (hf : IsEnvSymmetric f) :
    IsEnvSymmetric (fun x ↦ c • f x) :=
  fun σ x ↦ congrArg (c • ·) (hf σ x)

/-- Every function on the zero-environment sector `Config Ω 0` is environment-symmetric. -/
theorem isEnvSymmetric_zero_sector {Ω E : Type*} (f : Config Ω 0 → E) :
    IsEnvSymmetric f := by
  intro σ x
  have hσ : σ = Equiv.refl (Fin 0) := Subsingleton.elim σ _
  subst hσ
  rw [permuteEnv_refl]

noncomputable section

section FunctionSpaces

variable (Ω : Type*) [MeasurableSpace Ω]

/-- Real submodule `C_{1+n}` of `BoundedBorelMap (Config Ω n) ℝ` consisting of bounded measurable
functions symmetric under permutations of the `n` environment arguments. -/
def observableSectorSubmodule (n : ℕ) :
    Submodule ℝ (BoundedBorelMap (Config Ω n) ℝ) where
  carrier := {b | IsEnvSymmetric b}
  zero_mem' := isEnvSymmetric_const 0
  add_mem' hb hc := hb.add hc
  smul_mem' c _ hb := hb.smul c

@[simp] theorem mem_observableSectorSubmodule {n : ℕ}
    (b : BoundedBorelMap (Config Ω n) ℝ) :
    b ∈ observableSectorSubmodule Ω n ↔ IsEnvSymmetric b := by
  unfold observableSectorSubmodule
  rfl

/-- `C_{1+n}` is closed in `BoundedBorelMap (Config Ω n) ℝ` under uniform convergence. -/
theorem isClosed_observableSectorSubmodule (n : ℕ) :
    IsClosed (observableSectorSubmodule Ω n : Set (BoundedBorelMap (Config Ω n) ℝ)) := by
  have heq : (observableSectorSubmodule Ω n : Set (BoundedBorelMap (Config Ω n) ℝ)) =
      ⋂ (σ : Equiv.Perm (Fin n)) (x : Config Ω n),
        {b | BoundedBorelMap.evalCLM (permuteEnv σ x) b = BoundedBorelMap.evalCLM x b} := by
    ext b
    simp [Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun σ ↦ isClosed_iInter fun x ↦
    isClosed_eq (BoundedBorelMap.evalCLM _).continuous (BoundedBorelMap.evalCLM _).continuous

/-- Sector Banach space `C_{1+n}` of environment-symmetric bounded Borel observables on
`Config Ω n`. -/
abbrev ObservableSector (n : ℕ) : Type _ :=
  ↥(observableSectorSubmodule Ω n)

/-- `ObservableSector Ω n` is a complete Banach space. -/
instance instCompleteSpaceObservableSector (n : ℕ) :
    CompleteSpace (ObservableSector Ω n) :=
  (isClosed_observableSectorSubmodule Ω n).completeSpace_coe

variable {Ω} in
/-- Constructor for an element of `ObservableSector Ω n` from a bounded measurable
environment-symmetric function. -/
def ObservableSector.ofFunction {n : ℕ}
    (f : Config Ω n → ℝ) (hf : Measurable f)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M) (hsym : IsEnvSymmetric f) :
    ObservableSector Ω n :=
  ⟨BoundedBorelMap.ofFunction f hf hbound, fun σ x ↦ by
    simpa [BoundedBorelMap.ofFunction_apply] using hsym σ x⟩

variable {Ω} in
@[simp] theorem ObservableSector.ofFunction_apply {n : ℕ}
    (f : Config Ω n → ℝ) (hf : Measurable f)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M) (hsym : IsEnvSymmetric f) (x : Config Ω n) :
    (ObservableSector.ofFunction f hf hbound hsym).1 x = f x := by
  unfold ObservableSector.ofFunction
  simp

/-- Sequence `b = (b_{1+n})_{n ≥ 0}` in the observable space `C_γ` (`γ > 0`) with finite weighted
supremum norm `⨆ n, (γ ^ n / n!) * ‖b_{1+n}‖_{C_{1+n}}`. -/
structure ObservableSeq (γ : ℝ) (hγ : 0 < γ) where
  /-- Component `b_{1+n} ∈ C_{1+n}` for `n` environment entities. -/
  term : ∀ n : ℕ, ObservableSector Ω n
  /-- Uniform weighted boundedness `BddAbove` of `{(γ ^ n / n!) * ‖term n‖ | n : ℕ}`. -/
  bddAbove : BddAbove (Set.range fun n : ℕ ↦ (γ ^ n / (n ! : ℝ)) * ‖term n‖)

namespace ObservableSeq

variable {Ω} {γ : ℝ} {hγ : 0 < γ}

/-- Extensionality for observable sequences in `C_γ`. -/
@[ext] theorem ext {b c : ObservableSeq Ω γ hγ} (h : ∀ n, b.term n = c.term n) : b = c := by
  cases b
  cases c
  simp only [mk.injEq]
  exact funext h

/-- Norm `‖b‖_{C_γ} = ⨆ n ≥ 0, (γ ^ n / n!) * ‖b_{1+n}‖_{C_{1+n}}`. -/
def norm (b : ObservableSeq Ω γ hγ) : ℝ :=
  ⨆ n : ℕ, (γ ^ n / (n ! : ℝ)) * ‖b.term n‖

/-- Unfolding identity for `ObservableSeq.norm`. -/
theorem norm_def (b : ObservableSeq Ω γ hγ) :
    b.norm = ⨆ n : ℕ, (γ ^ n / (n ! : ℝ)) * ‖b.term n‖ := by
  unfold norm
  rfl

/-- Sectorwise bound `(γ ^ n / n!) * ‖b_{1+n}‖ ≤ ‖b‖_{C_γ}` for every `n : ℕ`. -/
theorem weight_mul_term_norm_le (b : ObservableSeq Ω γ hγ) (n : ℕ) :
    (γ ^ n / (n ! : ℝ)) * ‖b.term n‖ ≤ b.norm :=
  le_ciSup b.bddAbove n

/-- Non-negativity of `‖b‖_{C_γ}`. -/
theorem norm_nonneg (b : ObservableSeq Ω γ hγ) : 0 ≤ b.norm := by
  have h0 : 0 ≤ (γ ^ 0 / ((0 : ℕ)! : ℝ)) * ‖b.term 0‖ := by positivity
  exact h0.trans (b.weight_mul_term_norm_le 0)

/-- Upper bound criterion for `‖b‖_{C_γ}`. -/
theorem norm_le_iff {b : ObservableSeq Ω γ hγ} {M : ℝ} :
    b.norm ≤ M ↔ ∀ n : ℕ, (γ ^ n / (n ! : ℝ)) * ‖b.term n‖ ≤ M := by
  rw [norm_def]
  exact ciSup_le_iff b.bddAbove

/-- Zero observable sequence in `C_γ`. -/
instance instZero : Zero (ObservableSeq Ω γ hγ) where
  zero :=
    { term := fun _ ↦ 0
      bddAbove := ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩ }

@[simp] theorem zero_term (n : ℕ) : (0 : ObservableSeq Ω γ hγ).term n = 0 := rfl

@[simp] theorem norm_zero : (0 : ObservableSeq Ω γ hγ).norm = 0 := by
  simp [norm_def]

/-- Definiteness of `ObservableSeq.norm`: `‖b‖_{C_γ} = 0` iff `b = 0`. -/
theorem norm_eq_zero_iff (b : ObservableSeq Ω γ hγ) : b.norm = 0 ↔ b = 0 := by
  refine ⟨fun h0 ↦ ext fun n ↦ ?_, fun h ↦ by subst h; exact norm_zero⟩
  have hle : (γ ^ n / (n ! : ℝ)) * ‖b.term n‖ ≤ 0 := by
    rw [← h0]; exact b.weight_mul_term_norm_le n
  have hw : 0 < γ ^ n / (n ! : ℝ) := by positivity
  have hn : ‖b.term n‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hw
  exact norm_eq_zero.1 (le_antisymm hn (_root_.norm_nonneg _))

/-- Pointwise addition of observable sequences in `C_γ`. -/
instance instAdd : Add (ObservableSeq Ω γ hγ) where
  add b c :=
    { term := fun n ↦ b.term n + c.term n
      bddAbove := by
        obtain ⟨Mb, hMb⟩ := b.bddAbove
        obtain ⟨Mc, hMc⟩ := c.bddAbove
        refine ⟨Mb + Mc, ?_⟩
        rintro _ ⟨n, rfl⟩
        have hw : 0 ≤ γ ^ n / (n ! : ℝ) := by positivity
        calc (γ ^ n / (n ! : ℝ)) * ‖b.term n + c.term n‖
            ≤ (γ ^ n / (n ! : ℝ)) * (‖b.term n‖ + ‖c.term n‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
          _ = (γ ^ n / (n ! : ℝ)) * ‖b.term n‖ + (γ ^ n / (n ! : ℝ)) * ‖c.term n‖ := by ring
          _ ≤ Mb + Mc := add_le_add (hMb ⟨n, rfl⟩) (hMc ⟨n, rfl⟩) }

@[simp] theorem add_term (b c : ObservableSeq Ω γ hγ) (n : ℕ) :
    (b + c).term n = b.term n + c.term n := rfl

/-- Real scalar multiplication on `ObservableSeq Ω γ`. -/
instance instSMul : SMul ℝ (ObservableSeq Ω γ hγ) where
  smul r b :=
    { term := fun n ↦ r • b.term n
      bddAbove := by
        obtain ⟨Mb, hMb⟩ := b.bddAbove
        refine ⟨|r| * Mb, ?_⟩
        rintro _ ⟨n, rfl⟩
        calc (γ ^ n / (n ! : ℝ)) * ‖r • b.term n‖
            = |r| * ((γ ^ n / (n ! : ℝ)) * ‖b.term n‖) := by
              rw [norm_smul, Real.norm_eq_abs]; ring
          _ ≤ |r| * Mb := mul_le_mul_of_nonneg_left (hMb ⟨n, rfl⟩) (abs_nonneg r) }

@[simp] theorem smul_term (r : ℝ) (b : ObservableSeq Ω γ hγ) (n : ℕ) :
    (r • b).term n = r • b.term n := rfl

/-- Pointwise negation on `ObservableSeq Ω γ`. -/
instance instNeg : Neg (ObservableSeq Ω γ hγ) where
  neg b := (-1 : ℝ) • b

@[simp] theorem neg_term (b : ObservableSeq Ω γ hγ) (n : ℕ) :
    (-b).term n = -b.term n := by
  change ((-1 : ℝ) • b).term n = -b.term n
  simp

/-- Pointwise subtraction on `ObservableSeq Ω γ`. -/
instance instSub : Sub (ObservableSeq Ω γ hγ) where
  sub b c := b + (-c)

@[simp] theorem sub_term (b c : ObservableSeq Ω γ hγ) (n : ℕ) :
    (b - c).term n = b.term n - c.term n := by
  change (b + (-c)).term n = b.term n - c.term n
  simp [sub_eq_add_neg]

/-- Additive commutative group structure on `ObservableSeq Ω γ`. -/
instance instAddCommGroup : AddCommGroup (ObservableSeq Ω γ hγ) where
  add_assoc a b c := by ext n; exact add_assoc _ _ _
  zero_add a := by ext n; exact zero_add _
  add_zero a := by ext n; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext n; rw [add_term, neg_term, zero_term, neg_add_cancel]
  add_comm a b := by ext n; exact add_comm _ _
  sub_eq_add_neg a b := rfl

/-- Real module structure on `ObservableSeq Ω γ`. -/
instance instModule : Module ℝ (ObservableSeq Ω γ hγ) where
  one_smul a := by ext n; exact one_smul ℝ _
  mul_smul r s a := by ext n; exact mul_smul r s _
  smul_zero r := by ext n; exact smul_zero r
  smul_add r a b := by ext n; exact smul_add r _ _
  add_smul r s a := by ext n; exact add_smul r s _
  zero_smul a := by ext n; exact zero_smul ℝ _

end ObservableSeq

/-- Real submodule `L^1_{1+n}` of `Lp ℝ 1 (configMeasure μ n)` consisting of integrable functions
invariant almost everywhere under all environment permutations `Equiv.Perm (Fin n)`. -/
def stateSectorSubmodule (μ : Measure Ω) [SigmaFinite μ] (n : ℕ) :
    Submodule ℝ (Lp ℝ 1 (configMeasure μ n)) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin n),
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ) (measurePreserving_permuteEnv μ σ) f = f}
  zero_mem' σ := map_zero _
  add_mem' hf hg σ := by rw [map_add, hf σ, hg σ]
  smul_mem' c _ hf σ := by rw [map_smul, hf σ]

@[simp] theorem mem_stateSectorSubmodule {μ : Measure Ω} [SigmaFinite μ] {n : ℕ}
    (f : Lp ℝ 1 (configMeasure μ n)) :
    f ∈ stateSectorSubmodule Ω μ n ↔
      ∀ σ : Equiv.Perm (Fin n),
        Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
          (measurePreserving_permuteEnv μ σ) f = f := by
  unfold stateSectorSubmodule
  rfl

/-- `L^1_{1+n}` is a closed subspace of `Lp ℝ 1 (configMeasure μ n)`. -/
theorem isClosed_stateSectorSubmodule (μ : Measure Ω) [SigmaFinite μ] (n : ℕ) :
    IsClosed (stateSectorSubmodule Ω μ n : Set (Lp ℝ 1 (configMeasure μ n))) := by
  have heq : (stateSectorSubmodule Ω μ n : Set (Lp ℝ 1 (configMeasure μ n))) =
      ⋂ σ : Equiv.Perm (Fin n),
        {f | Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
          (measurePreserving_permuteEnv μ σ) f = f} := by
    ext f
    simp [Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun σ ↦
    isClosed_eq (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
      (measurePreserving_permuteEnv μ σ)).continuous continuous_id

/-- Sector Banach space `L^1_{1+n}` of environment-symmetric integrable states on
`Config Ω n`. -/
abbrev StateSector (μ : Measure Ω) [SigmaFinite μ] (n : ℕ) : Type _ :=
  ↥(stateSectorSubmodule Ω μ n)

/-- `StateSector Ω μ n` is a complete Banach space. -/
instance instCompleteSpaceStateSector (μ : Measure Ω) [SigmaFinite μ] (n : ℕ) :
    CompleteSpace (StateSector Ω μ n) :=
  (isClosed_stateSectorSubmodule Ω μ n).completeSpace_coe

variable {Ω} in
/-- Almost-everywhere permutation invariance of a state `f ∈ L^1_{1+n}`. -/
theorem StateSector.coeFn_permuteEnv_ae {μ : Measure Ω}
    [SigmaFinite μ] {n : ℕ} (f : StateSector Ω μ n) (σ : Equiv.Perm (Fin n)) :
    (fun x ↦ f.1 (permuteEnv σ x)) =ᵐ[configMeasure μ n] f.1 := by
  have h1 := Lp.coeFn_compMeasurePreserving f.1 (measurePreserving_permuteEnv μ σ)
  have h2 : Lp.compMeasurePreserving (permuteEnv σ) (measurePreserving_permuteEnv μ σ) f.1 = f.1 :=
    f.2 σ
  simpa [h2, Function.comp_def] using h1.symm

variable {Ω} in
/-- Constructor for `StateSector Ω μ n` from an integrable environment-symmetric function. -/
def StateSector.ofIntegrable {μ : Measure Ω} [SigmaFinite μ]
    {n : ℕ} (f : Config Ω n → ℝ) (hf : Integrable f (configMeasure μ n))
    (hsym : IsEnvSymmetric f) : StateSector Ω μ n :=
  ⟨hf.toL1 f, fun σ ↦ by
    apply Lp.ext_iff.2
    have h1 : (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
        (measurePreserving_permuteEnv μ σ) (hf.toL1 f) :
        Lp ℝ 1 (configMeasure μ n)) =ᵐ[configMeasure μ n]
        (fun x ↦ (hf.toL1 f) (permuteEnv σ x)) :=
      Lp.coeFn_compMeasurePreserving (hf.toL1 f) (measurePreserving_permuteEnv μ σ)
    have h2 : (fun x ↦ (hf.toL1 f) (permuteEnv σ x)) =ᵐ[configMeasure μ n]
        fun x ↦ f (permuteEnv σ x) :=
      (measurePreserving_permuteEnv μ σ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1
    have h3 : (fun x ↦ f (permuteEnv σ x)) =ᵐ[configMeasure μ n] f :=
      EventuallyEq.of_eq (funext (hsym σ))
    exact h1.trans (h2.trans (h3.trans hf.coeFn_toL1.symm))⟩

variable {Ω} in
/-- Almost-everywhere evaluation of `StateSector.ofIntegrable`. -/
theorem StateSector.coeFn_ofIntegrable {μ : Measure Ω}
    [SigmaFinite μ] {n : ℕ} (f : Config Ω n → ℝ) (hf : Integrable f (configMeasure μ n))
    (hsym : IsEnvSymmetric f) :
    (StateSector.ofIntegrable f hf hsym).1 =ᵐ[configMeasure μ n] f := by
  unfold StateSector.ofIntegrable
  exact hf.coeFn_toL1

/-- Sequence `f = (f_{1+n})_{n ≥ 0}` in the state space `L^1_α = ⨁_{n=0}^∞ α^n L^1_{1+n}`
(`α > 1`, `main.tex:346-356`) with summable weighted `L^1` norms
`∑' n, α ^ n * ‖f_{1+n}‖_{L^1_{1+n}}`. -/
structure StateSeq (μ : Measure Ω) [SigmaFinite μ] (α : ℝ) (hα : 1 < α) where
  /-- Component `f_{1+n} ∈ L^1_{1+n}` for `n` environment entities. -/
  term : ∀ n : ℕ, StateSector Ω μ n
  /-- Summability of `n ↦ α ^ n * ‖f_{1+n}‖_{L^1_{1+n}}`. -/
  summable : Summable fun n : ℕ ↦ α ^ n * ‖term n‖

namespace StateSeq

variable {Ω} {μ : Measure Ω} [SigmaFinite μ] {α : ℝ} {hα : 1 < α}

/-- Extensionality for state sequences in `L^1_α`. -/
@[ext] theorem ext {f g : StateSeq Ω μ α hα} (h : ∀ n, f.term n = g.term n) : f = g := by
  cases f
  cases g
  simp only [mk.injEq]
  exact funext h

/-- Absolute summability of `n ↦ |α| ^ n * ‖f_{1+n}‖_{L^1_{1+n}}` for `f ∈ L^1_α`. -/
theorem summable_abs (f : StateSeq Ω μ α hα) : Summable fun n : ℕ ↦ |α| ^ n * ‖f.term n‖ := by
  simpa [abs_of_pos (zero_lt_one.trans hα)] using f.summable

/-- Norm `‖f‖_{L^1_α} = ∑' n, α ^ n * ‖f_{1+n}‖_{L^1_{1+n}}`. -/
def norm (f : StateSeq Ω μ α hα) : ℝ :=
  ∑' n : ℕ, α ^ n * ‖f.term n‖

/-- Unfolding identity for `StateSeq.norm`. -/
theorem norm_def (f : StateSeq Ω μ α hα) :
    f.norm = ∑' n : ℕ, α ^ n * ‖f.term n‖ := by
  unfold norm
  rfl

/-- Non-negativity of `StateSeq.norm`. -/
theorem norm_nonneg (f : StateSeq Ω μ α hα) : 0 ≤ f.norm :=
  tsum_nonneg fun n ↦
    mul_nonneg (pow_nonneg (zero_lt_one.trans hα).le n) (_root_.norm_nonneg (f.term n))

/-- Zero state sequence in `L^1_α`. -/
instance instZero : Zero (StateSeq Ω μ α hα) where
  zero :=
    { term := fun _ ↦ 0
      summable := by simp }

@[simp] theorem zero_term (n : ℕ) : (0 : StateSeq Ω μ α hα).term n = 0 := rfl

@[simp] theorem norm_zero : (0 : StateSeq Ω μ α hα).norm = 0 := by
  simp [norm_def]

/-- Definiteness of `StateSeq.norm`: `‖f‖_{L^1_α} = 0` iff `f = 0`. -/
theorem norm_eq_zero_iff (f : StateSeq Ω μ α hα) : f.norm = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ext fun n ↦ ?_, fun h ↦ by subst h; exact norm_zero⟩
  have hnonneg : ∀ k, 0 ≤ α ^ k * ‖f.term k‖ := fun k ↦
    mul_nonneg (pow_nonneg (zero_lt_one.trans hα).le k) (_root_.norm_nonneg _)
  have hterm : α ^ n * ‖f.term n‖ = 0 :=
    le_antisymm ((f.summable.le_tsum n fun k _ ↦ hnonneg k).trans_eq (by rwa [← norm_def]))
      (hnonneg n)
  have hpos : 0 < α ^ n := pow_pos (zero_lt_one.trans hα) n
  exact norm_eq_zero.1 ((mul_eq_zero.1 hterm).resolve_left hpos.ne')

/-- Pointwise addition on `StateSeq Ω μ α`. -/
instance instAdd : Add (StateSeq Ω μ α hα) where
  add f g :=
    { term := fun n ↦ f.term n + g.term n
      summable := by
        have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
        refine Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (pow_nonneg hα0 n) (_root_.norm_nonneg _))
          (fun n ↦ ?_) (f.summable.add g.summable)
        calc α ^ n * ‖f.term n + g.term n‖
            ≤ α ^ n * (‖f.term n‖ + ‖g.term n‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hα0 n)
          _ = α ^ n * ‖f.term n‖ + α ^ n * ‖g.term n‖ := by ring }

@[simp] theorem add_term (f g : StateSeq Ω μ α hα) (n : ℕ) :
    (f + g).term n = f.term n + g.term n := rfl

/-- Real scalar multiplication on `StateSeq Ω μ α`. -/
instance instSMul : SMul ℝ (StateSeq Ω μ α hα) where
  smul r f :=
    { term := fun n ↦ r • f.term n
      summable := by
        have h : (fun n : ℕ ↦ α ^ n * ‖r • f.term n‖) =
            fun n : ℕ ↦ |r| * (α ^ n * ‖f.term n‖) := by
          ext n
          rw [norm_smul, Real.norm_eq_abs]
          ring
        rw [h]
        exact f.summable.mul_left |r| }

@[simp] theorem smul_term (r : ℝ) (f : StateSeq Ω μ α hα) (n : ℕ) :
    (r • f).term n = r • f.term n := rfl

/-- Pointwise negation on `StateSeq Ω μ α`. -/
instance instNeg : Neg (StateSeq Ω μ α hα) where
  neg f := (-1 : ℝ) • f

@[simp] theorem neg_term (f : StateSeq Ω μ α hα) (n : ℕ) :
    (-f).term n = -f.term n := by
  change ((-1 : ℝ) • f).term n = -f.term n
  simp

/-- Pointwise subtraction on `StateSeq Ω μ α`. -/
instance instSub : Sub (StateSeq Ω μ α hα) where
  sub f g := f + (-g)

@[simp] theorem sub_term (f g : StateSeq Ω μ α hα) (n : ℕ) :
    (f - g).term n = f.term n - g.term n := by
  change (f + (-g)).term n = f.term n - g.term n
  simp [sub_eq_add_neg]

/-- Additive commutative group structure on `StateSeq Ω μ α`. -/
instance instAddCommGroup : AddCommGroup (StateSeq Ω μ α hα) where
  add_assoc a b c := StateSeq.ext fun n ↦ add_assoc (a.term n) (b.term n) (c.term n)
  zero_add a := StateSeq.ext fun n ↦ zero_add (a.term n)
  add_zero a := StateSeq.ext fun n ↦ add_zero (a.term n)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := StateSeq.ext fun n ↦ by
    rw [add_term, neg_term, zero_term, neg_add_cancel]
  add_comm a b := StateSeq.ext fun n ↦ add_comm (a.term n) (b.term n)
  sub_eq_add_neg a b := rfl

/-- Real module structure on `StateSeq Ω μ α`. -/
instance instModule : Module ℝ (StateSeq Ω μ α hα) where
  one_smul a := StateSeq.ext fun n ↦ one_smul ℝ (a.term n)
  mul_smul r s a := StateSeq.ext fun n ↦ mul_smul r s (a.term n)
  smul_zero r := StateSeq.ext fun _ ↦ smul_zero r
  smul_add r a b := StateSeq.ext fun n ↦ smul_add r (a.term n) (b.term n)
  add_smul r s a := StateSeq.ext fun n ↦ add_smul r s (a.term n)
  zero_smul a := StateSeq.ext fun n ↦ zero_smul ℝ (a.term n)

end StateSeq

end FunctionSpaces

section PairingAndMeanValue

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]

/-- Sector duality pairing `∫_{(𝓙 × 𝓤)^{1+n}} b_{1+n} f_{1+n} d𝐮 d𝐮_1 … d𝐮_n`. -/
def sectorPairing {n : ℕ} (b : ObservableSector Ω n) (f : StateSector Ω μ n) : ℝ :=
  ∫ x : Config Ω n, b.1 x * f.1 x ∂(configMeasure μ n)

/-- Unfolding identity for `sectorPairing`. -/
theorem sectorPairing_def {n : ℕ} (b : ObservableSector Ω n) (f : StateSector Ω μ n) :
    sectorPairing μ b f = ∫ x : Config Ω n, b.1 x * f.1 x ∂(configMeasure μ n) := by
  unfold sectorPairing
  rfl

/-- Integrability of `x ↦ b(x) * f(x)` for `b ∈ C_{1+n}` and `f ∈ L^1_{1+n}`. -/
theorem integrable_sectorPairing {n : ℕ} (b : ObservableSector Ω n) (f : StateSector Ω μ n) :
    Integrable (fun x : Config Ω n ↦ b.1 x * f.1 x) (configMeasure μ n) := by
  have hf : Integrable (f.1 : Config Ω n → ℝ) (configMeasure μ n) :=
    L1.integrable_coeFn f.1
  refine (hf.norm.const_mul ‖b.1‖).mono' (b.1.measurable.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f.1)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm b.1 x) (abs_nonneg _)

/-- Additivity of `sectorPairing` in the observable argument. -/
theorem sectorPairing_add_left {n : ℕ} (b₁ b₂ : ObservableSector Ω n) (f : StateSector Ω μ n) :
    sectorPairing μ (b₁ + b₂) f = sectorPairing μ b₁ f + sectorPairing μ b₂ f := by
  simp only [sectorPairing_def, Submodule.coe_add, BoundedBorelMap.add_apply, add_mul]
  exact integral_add (integrable_sectorPairing μ b₁ f) (integrable_sectorPairing μ b₂ f)

/-- Scalar linearity of `sectorPairing` in the observable argument. -/
theorem sectorPairing_smul_left {n : ℕ} (r : ℝ) (b : ObservableSector Ω n)
    (f : StateSector Ω μ n) :
    sectorPairing μ (r • b) f = r * sectorPairing μ b f := by
  simp only [sectorPairing_def, Submodule.coe_smul, BoundedBorelMap.smul_apply, smul_eq_mul,
    mul_assoc]
  exact integral_const_mul r _

/-- Additivity of `sectorPairing` in the state argument. -/
theorem sectorPairing_add_right {n : ℕ} (b : ObservableSector Ω n) (f₁ f₂ : StateSector Ω μ n) :
    sectorPairing μ b (f₁ + f₂) = sectorPairing μ b f₁ + sectorPairing μ b f₂ := by
  rw [sectorPairing_def]
  have hae : (fun x : Config Ω n ↦ b.1 x * (f₁ + f₂).1 x) =ᵐ[configMeasure μ n]
      fun x ↦ b.1 x * f₁.1 x + b.1 x * f₂.1 x := by
    filter_upwards [Lp.coeFn_add f₁.1 f₂.1] with x hx
    rw [Submodule.coe_add, hx, Pi.add_apply, mul_add]
  rw [integral_congr_ae hae,
    integral_add (integrable_sectorPairing μ b f₁) (integrable_sectorPairing μ b f₂),
    ← sectorPairing_def, ← sectorPairing_def]

/-- Scalar linearity of `sectorPairing` in the state argument. -/
theorem sectorPairing_smul_right {n : ℕ} (r : ℝ) (b : ObservableSector Ω n)
    (f : StateSector Ω μ n) :
    sectorPairing μ b (r • f) = r * sectorPairing μ b f := by
  rw [sectorPairing_def]
  have hae : (fun x : Config Ω n ↦ b.1 x * (r • f).1 x) =ᵐ[configMeasure μ n]
      fun x ↦ r * (b.1 x * f.1 x) := by
    filter_upwards [Lp.coeFn_smul r f.1] with x hx
    rw [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_const_mul, ← sectorPairing_def]

/-- Sector Hölder bound `|∫ b_{1+n} f_{1+n}| ≤ ‖b_{1+n}‖_{C_{1+n}} * ‖f_{1+n}‖_{L^1_{1+n}}`. -/
theorem abs_sectorPairing_le {n : ℕ} (b : ObservableSector Ω n) (f : StateSector Ω μ n) :
    |sectorPairing μ b f| ≤ ‖b‖ * ‖f‖ := by
  have h1 : |sectorPairing μ b f| ≤ ∫ x, |b.1 x * f.1 x| ∂(configMeasure μ n) := by
    simpa [sectorPairing_def, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x : Config Ω n ↦ b.1 x * f.1 x)
  have h2 : ∫ x, |b.1 x * f.1 x| ∂(configMeasure μ n) ≤
      ∫ x, ‖b‖ * ‖f.1 x‖ ∂(configMeasure μ n) := by
    refine integral_mono_of_nonneg ?_ ((L1.integrable_coeFn f.1).norm.const_mul ‖b‖) ?_
    · exact Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
    · filter_upwards with x
      rw [abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm b.1 x) (abs_nonneg _)
  have h3 : ∫ x, ‖b‖ * ‖f.1 x‖ ∂(configMeasure μ n) = ‖b‖ * ‖f‖ := by
    rw [integral_const_mul, ← L1.norm_eq_integral_norm f.1]
    rfl
  exact h1.trans (h2.trans_eq h3)

/-- Sequence duality pairing `(b, f) = ∑_{n=0}^∞ (1 / n!) ∫ b_{1+n} f_{1+n}` under the
convergence condition `γ⁻¹ ≤ α` (`main.tex:356-357, 392-394`). -/
def seqPairing {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (_hγα : γ⁻¹ ≤ α)
    (b : ObservableSeq Ω γ hγ) (f : StateSeq Ω μ α hα) : ℝ :=
  ∑' n : ℕ, (1 / (n ! : ℝ)) * sectorPairing μ (b.term n) (f.term n)

/-- Unfolding identity for `seqPairing`. -/
theorem seqPairing_def {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (b : ObservableSeq Ω γ hγ) (f : StateSeq Ω μ α hα) :
    seqPairing μ hγα b f = ∑' n : ℕ, (1 / (n ! : ℝ)) * sectorPairing μ (b.term n) (f.term n) := by
  unfold seqPairing
  rfl

/-- Normalizing grand-canonical partition factor
`(I, D) = ∑_{n=0}^∞ (1 / n!) ∫ D_{1+n} d𝐮 d𝐮_1 … d𝐮_n`. -/
def grandNormFactor {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα) : ℝ :=
  ∑' n : ℕ, (1 / (n ! : ℝ)) * ∫ x : Config Ω n, (D.term n).1 x ∂(configMeasure μ n)

/-- Unfolding identity for `grandNormFactor`. -/
theorem grandNormFactor_def {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα) :
    grandNormFactor μ D =
      ∑' n : ℕ, (1 / (n ! : ℝ)) * ∫ x : Config Ω n, (D.term n).1 x ∂(configMeasure μ n) := by
  unfold grandNormFactor
  rfl

/-- Absolute summability of the grand-canonical partition factor `(I, D)` for `D ∈ L^1_α`
(`α > 1`). -/
theorem summable_grandNormFactor_terms {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα) :
    Summable fun n : ℕ ↦
      (1 / (n ! : ℝ)) * ∫ x : Config Ω n, (D.term n).1 x ∂(configMeasure μ n) := by
  refine Summable.of_norm_bounded D.summable fun n ↦ ?_
  have hfact : (1 : ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfact_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have hpow : (1 : ℝ) ≤ α ^ n := one_le_pow₀ hα.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.2 hfact_pos)]
  calc (1 / (n ! : ℝ)) * |∫ x : Config Ω n, (D.term n).1 x ∂(configMeasure μ n)|
      ≤ 1 * ‖D.term n‖ := by
        refine mul_le_mul (by rw [one_div]; exact inv_le_one_of_one_le₀ hfact) ?_
          (abs_nonneg _) zero_le_one
        have h1 : |∫ x : Config Ω n, (D.term n).1 x ∂(configMeasure μ n)| ≤
            ∫ x : Config Ω n, ‖(D.term n).1 x‖ ∂(configMeasure μ n) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun x : Config Ω n ↦ (D.term n).1 x
        exact h1.trans_eq (L1.norm_eq_integral_norm (D.term n).1).symm
    _ ≤ α ^ n * ‖D.term n‖ := by gcongr

/-- Mean value functional `⟨O⟩(t) = (I, D(0))⁻¹ (O(t), D(0))` for
`O ∈ C_γ`, `D ∈ L^1_α` with `γ⁻¹ ≤ α` and nonzero partition factor `(I, D) ≠ 0`. -/
def meanValue {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (O : ObservableSeq Ω γ hγ) (D : StateSeq Ω μ α hα)
    (_hD : grandNormFactor μ D ≠ 0) : ℝ :=
  (grandNormFactor μ D)⁻¹ * seqPairing μ hγα O D

/-- Unfolding identity for `meanValue`. -/
theorem meanValue_def {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (O : ObservableSeq Ω γ hγ) (D : StateSeq Ω μ α hα) (hD : grandNormFactor μ D ≠ 0) :
    meanValue μ hγα O D hD = (grandNormFactor μ D)⁻¹ * seqPairing μ hγα O D := by
  unfold meanValue
  rfl

/-- Termwise bound for `(b, f)` when `γ⁻¹ ≤ α` (in particular `γ > α⁻¹`):
`|(1 / n!) ∫ b_{1+n} f_{1+n}| ≤ ‖b‖_{C_γ} * (α ^ n * ‖f_{1+n}‖_{L^1_{1+n}})`. -/
theorem abs_seqPairing_term_le {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (b : ObservableSeq Ω γ hγ) (f : StateSeq Ω μ α hα) (n : ℕ) :
    |(1 / (n ! : ℝ)) * sectorPairing μ (b.term n) (f.term n)| ≤
      b.norm * (α ^ n * ‖f.term n‖) := by
  have hγn : 0 < γ ^ n := pow_pos hγ n
  have hfact : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hpow : (γ⁻¹) ^ n ≤ α ^ n := pow_le_pow_left₀ (inv_nonneg.2 hγ.le) hγα n
  rw [abs_mul, abs_of_pos (one_div_pos.2 hfact)]
  calc (1 / (n ! : ℝ)) * |sectorPairing μ (b.term n) (f.term n)|
      ≤ (1 / (n ! : ℝ)) * (‖b.term n‖ * ‖f.term n‖) :=
        mul_le_mul_of_nonneg_left (abs_sectorPairing_le μ (b.term n) (f.term n))
          (one_div_nonneg.2 hfact.le)
    _ = ((γ ^ n / (n ! : ℝ)) * ‖b.term n‖) * ((γ⁻¹) ^ n * ‖f.term n‖) := by
        rw [inv_pow]
        field_simp [hγn.ne', hfact.ne']
    _ ≤ b.norm * (α ^ n * ‖f.term n‖) := by
        refine mul_le_mul (b.weight_mul_term_norm_le n)
          (mul_le_mul_of_nonneg_right hpow (_root_.norm_nonneg (f.term n)))
          (mul_nonneg (pow_nonneg (inv_nonneg.2 hγ.le) n) (_root_.norm_nonneg (f.term n)))
          b.norm_nonneg

/-- Existence (absolute summability) of the mean value pairing `(b, f)` for `b ∈ C_γ` and
`f ∈ L^1_α` under `γ⁻¹ ≤ α` (`main.tex:356-357`, `392-394`). -/
theorem summable_seqPairing_terms {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (b : ObservableSeq Ω γ hγ) (f : StateSeq Ω μ α hα) :
    Summable fun n : ℕ ↦ (1 / (n ! : ℝ)) * sectorPairing μ (b.term n) (f.term n) := by
  refine Summable.of_norm_bounded (f.summable.mul_left b.norm) fun n ↦ ?_
  simpa [Real.norm_eq_abs] using abs_seqPairing_term_le μ hγα b f n

/-- Duality norm bound `|(b, f)| ≤ ‖b‖_{C_γ} * ‖f‖_{L^1_α}` under `γ⁻¹ ≤ α`. -/
theorem norm_seqPairing_le {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (b : ObservableSeq Ω γ hγ) (f : StateSeq Ω μ α hα) :
    |seqPairing μ hγα b f| ≤ b.norm * f.norm := by
  calc |seqPairing μ hγα b f|
      ≤ ∑' n : ℕ, ‖(1 / (n ! : ℝ)) * sectorPairing μ (b.term n) (f.term n)‖ := by
        simpa [seqPairing_def, Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (summable_seqPairing_terms μ hγα b f).norm
    _ ≤ ∑' n : ℕ, b.norm * (α ^ n * ‖f.term n‖) := by
        refine (summable_seqPairing_terms μ hγα b f).norm.tsum_le_tsum
          (fun n ↦ ?_) (f.summable.mul_left b.norm)
        simpa [Real.norm_eq_abs] using abs_seqPairing_term_le μ hγα b f n
    _ = b.norm * f.norm := by
        rw [tsum_mul_left, StateSeq.norm_def]

end PairingAndMeanValue

/-! ### Shared Cluster Index Set and Declustering Map -/

section ClusterDeclustering

/-- Index set `({◇, K}, Z)` of size `1 + #Z` for cluster expansions on `Config Ω m`: `none`
represents the clustered block `{◇, K}` and `some z` (`z : ↥Z`) represents singleton `z.1 ∈ Z`. -/
abbrev ClusterElem {m : ℕ} (Z : Finset (Fin m)) : Type := Option ↥Z

/-- Declustering map `θ` (`main.tex:446`) sending a block `B` of `ClusterElem Z` to its tracer
presence flag `decide (none ∈ B)` and merged environment index set. -/
def decluster {m : ℕ} (K : Finset (Fin m)) {Z : Finset (Fin m)}
    (B : Finset (ClusterElem Z)) : Bool × Finset (Fin m) :=
  (decide (none ∈ B), (if none ∈ B then K else ∅) ∪
    B.biUnion fun o ↦ match o with | none => ∅ | some z => {z.1})

/-- Unfolding identity for `decluster`. -/
theorem decluster_def {m : ℕ} (K : Finset (Fin m)) {Z : Finset (Fin m)}
    (B : Finset (ClusterElem Z)) :
    decluster K B = (decide (none ∈ B), (if none ∈ B then K else ∅) ∪
      B.biUnion fun o ↦ match o with | none => ∅ | some z => {z.1}) := by
  unfold decluster; rfl

@[simp] theorem fst_decluster {m : ℕ} (K : Finset (Fin m)) {Z : Finset (Fin m)}
    (B : Finset (ClusterElem Z)) : (decluster K B).1 = decide (none ∈ B) := by
  unfold decluster; rfl

@[simp] theorem mem_snd_decluster {m : ℕ} (K : Finset (Fin m)) {Z : Finset (Fin m)}
    (B : Finset (ClusterElem Z)) {i : Fin m} :
    i ∈ (decluster K B).2 ↔
      (none ∈ B ∧ i ∈ K) ∨ ∃ hi : i ∈ Z, (some ⟨i, hi⟩ : ClusterElem Z) ∈ B := by
  unfold decluster; simp only [Finset.mem_union, Finset.mem_biUnion]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hK | ⟨o, hoB, hi⟩
    · split_ifs at hK with hn
      · exact Or.inl ⟨hn, hK⟩
      · exact (Finset.notMem_empty i hK).elim
    · cases o with
      | none => exact (Finset.notMem_empty i hi).elim
      | some z => rw [Finset.mem_singleton] at hi; subst hi; exact Or.inr ⟨z.2, hoB⟩
  · rcases h with ⟨hn, hiK⟩ | ⟨hi, hoB⟩
    · left; simp [hn, hiK]
    · exact Or.inr ⟨some ⟨i, hi⟩, hoB, Finset.mem_singleton_self i⟩

/-- Declustering the full cluster set `Finset.univ` yields `(true, K ∪ Z)` (`main.tex:446`). -/
theorem decluster_univ {m : ℕ} (K Z : Finset (Fin m)) :
    decluster K (Finset.univ : Finset (ClusterElem Z)) = (true, K ∪ Z) := by
  ext1; · simp
  · ext i; simp [Finset.mem_union]

@[simp] theorem decluster_univ_sdiff {m : ℕ} (K : Finset (Fin m)) :
    decluster K (Finset.univ : Finset (ClusterElem (Finset.univ \ K))) = (true, Finset.univ) := by
  rw [decluster_univ, Finset.union_sdiff_self_eq_union,
    Finset.union_eq_right.2 (Finset.subset_univ K)]

/-- Disjoint blocks of `ClusterElem Z` decluster to disjoint particle subsets when
`Disjoint K Z`. -/
theorem decluster_disjoint {m : ℕ} {K Z : Finset (Fin m)} (hKZ : Disjoint K Z)
    {B₁ B₂ : Finset (ClusterElem Z)} (hB : Disjoint B₁ B₂) :
    ((decluster K B₁).1 && (decluster K B₂).1) = false ∧
      Disjoint (decluster K B₁).2 (decluster K B₂).2 := by
  refine ⟨by simp only [fst_decluster, Bool.and_eq_false_iff, decide_eq_false_iff_not]; by_contra h
             push Not at h; exact Finset.disjoint_left.1 hB h.1 h.2, Finset.disjoint_left.2 ?_⟩
  intro i hi₁ hi₂
  rcases (mem_snd_decluster K B₁).1 hi₁ with ⟨hn₁, hiK₁⟩ | ⟨hiZ₁, hs₁⟩ <;>
    rcases (mem_snd_decluster K B₂).1 hi₂ with ⟨hn₂, hiK₂⟩ | ⟨hiZ₂, hs₂⟩
  · exact Finset.disjoint_left.1 hB hn₁ hn₂
  · exact Finset.disjoint_left.1 hKZ hiK₁ hiZ₂
  · exact Finset.disjoint_left.1 hKZ hiK₂ hiZ₁
  · exact Finset.disjoint_left.1 hB hs₁ hs₂

end ClusterDeclustering

end

end Papers.arxiv_2412_09137
