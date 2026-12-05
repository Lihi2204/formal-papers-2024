module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Mikael Møller Høgsgaard,
Kasper Green Larsen, Nikita Zhivotovskiy, "Majority-of-Three: The Simplest Optimal Learner?",
arXiv:2403.08831 (v1), https://arxiv.org/abs/2403.08831v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.EmpiricalProcess.RealizableVC
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.ConditionalProbability

/-!
# Realizable PAC Learning, Empirical Risk Minimization, and Uniform Convergence

Foundational definitions, measure-preserving sample operations, conditional error identities,
and realizable Vapnik–Chervonenkis uniform convergence bounds for binary function classes
$\mathcal{F} \subseteq \{0, 1\}^{\mathcal{X}}$ under standard Lean axioms:

1. **Binary function classes, restriction, shattering, and VC dimension**: conversion between
   Boolean function classes $\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ and set
   families $\mathcal{C}_{\mathcal{F}} \subseteq \mathcal{P}(\mathcal{X})$, sample restriction
   $\mathcal{F}|_u$, function-class shattering, bounded/exact VC dimension, and invariance of VC
   dimension under symmetric-difference mistake families.
2. **Training samples, product and conditional measures, and PAC error**: i.i.d. product sample
   measures $P^n$, measure-preserving sample concatenation $(S_1, S_2)$ and $(S_1, S_2, S_3)$,
   labelled training samples $(S, f^\star(S))$, single-hypothesis and joint PAC error under $P$
   and under conditional measures `ProbabilityTheory.cond P R`, and the conditional joint-error
   factorization $\Pr_{P_R}[B_1 \wedge B_2] = P_R(B_1) P_{R \cap B_1}(B_2)$.
3. **Learners, version spaces, ERM, and realizable VC uniform convergence**: learning algorithms
   $\widehat{f} : \mathcal{Z}^* \to \mathcal{X} \to \mathrm{Bool}$, consistent subclasses
   $\mathcal{F}_S$, Empirical Risk Minimizers (`IsERM`), measurability of single and joint PAC
   errors, and the Blumer–Ehrenfeucht–Haussler–Warmuth realizable uniform convergence bounds in
   both `Real.logb 2` and `ProbabilityTheory.truncLog` forms.

## Main declarations

- `Papers.arxiv_2403_08831.toTrueSet`, `Papers.arxiv_2403_08831.toSetFamily`,
  `Papers.arxiv_2403_08831.funRestriction`, `Papers.arxiv_2403_08831.ShattersFun`,
  `Papers.arxiv_2403_08831.HasVCDimFunLe`, `Papers.arxiv_2403_08831.HasVCDimFun`,
  `Papers.arxiv_2403_08831.vcDimFun`: Boolean function classes, restrictions, shattering, and
  VC dimension bridges to `ProbabilityTheory.ShattersSet` and `ProbabilityTheory.HasVCDimLe`.
- `Papers.arxiv_2403_08831.appendSample`, `Papers.arxiv_2403_08831.appendSample3`,
  `Papers.arxiv_2403_08831.labelledSample`, `Papers.arxiv_2403_08831.iidSampleMeasure`,
  `Papers.arxiv_2403_08831.measurePreserving_appendSample`,
  `Papers.arxiv_2403_08831.pacError`, `Papers.arxiv_2403_08831.jointPacError`,
  `Papers.arxiv_2403_08831.jointPacError_cond_eq_mul`: sample concatenation, product sample
  measures, PAC error, joint PAC error, and conditional probability identities.
- `Papers.arxiv_2403_08831.Learner`, `Papers.arxiv_2403_08831.learnedFun`,
  `Papers.arxiv_2403_08831.consistentSubclass`, `Papers.arxiv_2403_08831.IsERM`,
  `Papers.arxiv_2403_08831.IsERM.measureReal_pacError_le_blumer`,
  `Papers.arxiv_2403_08831.IsERM.measureReal_pacError_le_truncLog`,
  `Papers.arxiv_2403_08831.uniform_convergence_consistentSubclass_blumer`,
  `Papers.arxiv_2403_08831.uniform_convergence_consistentSubclass_truncLog`: ERM learners and
  realizable VC uniform convergence.

## Source correspondence

- `\label{notationsection}` (`intro.tex:114-135`): `toTrueSet`, `toSetFamily`, `funRestriction`,
  `ShattersFun`, `HasVCDimFunLe`, `HasVCDimFun`, `vcDimFun`, `appendSample`, `appendSample3`,
  `labelledSample`, `iidSampleMeasure`, `pacError`, `jointPacError`, `Learner`, `learnedFun`,
  `consistentSubclass`, `IsERM`.
- `\label{sec:highprobability}` (`highprobbound5.tex:145-156`) and `\label{eq8}`:
  `cond_real_apply`, `pacError_cond`, `jointPacError_cond`, `mul_pacError_cond`,
  `mul_jointPacError_cond`, `jointPacError_cond_eq_mul`.
- `\label{lem:uniform}` and `\label{uniformconvergenceweakbound}` (`appendixA3.tex:7-19`):
  `IsERM.measureReal_pacError_gt_le_sum_choose`, `IsERM.measureReal_pacError_le_blumer`,
  `IsERM.measureReal_pacError_le_truncLog`, `uniform_convergence_consistentSubclass_blumer`,
  `uniform_convergence_consistentSubclass_truncLog`.

## Formalization Notes

- In `\label{lem:uniform}` (`appendixA3.tex:7-15`, `arXiv:2403.08831v1`), the raw logarithm bound
  $2 (d \log_2(2 e n / d) + \log_2(2 / \delta)) / n$ requires $1 \le d \le 2 n$: at $d = 0$ the
  quotient $2 e n / d$ divides by zero, and when $d > 2 e n$ the negative term
  $d \log_2(2 e n / d)$ can make the right-hand side negative even when the generalization error
  is positive (`IsERM.measureReal_pacError_le_blumer` and
  `uniform_convergence_consistentSubclass_blumer` include `1 ≤ d` and `d ≤ 2 * n`). By contrast,
  the truncated-logarithm bound `\label{uniformconvergenceweakbound}` (`appendixA3.tex:18`,
  formalized in `IsERM.measureReal_pacError_le_truncLog` and
  `uniform_convergence_consistentSubclass_truncLog`) holds unconditionally for all $d \in
  \mathbb{N}$ and $n \ge 1$.
- In `\label{lem:uniform}` (`appendixA3.tex:13`, `arXiv:2403.08831v1`), controlling the
  uncountable supremum $\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f)$ requires measurability and
  separability of $\mathcal{F}$ (`uniform_convergence_consistentSubclass_blumer` and
  `uniform_convergence_consistentSubclass_truncLog` take `ℱ.Countable` and hypothesis
  measurability `∀ f ∈ ℱ, Measurable f`), whereas for any fixed jointly measurable ERM algorithm
  (`IsERM ℱ f_hat`), `IsERM.measureReal_pacError_le_blumer` and
  `IsERM.measureReal_pacError_le_truncLog` hold without any countability restriction on
  $\mathcal{F}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_08831

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Binary Function Classes, Restriction, Shattering, and VC Dimension -/

section FunctionClassesAndVCDim
variable {X : Type*}

/-- Support set $\{x \in \mathcal{X} \mid f(x) = \mathrm{true}\}$ of a Boolean function
$f : \mathcal{X} \to \mathrm{Bool}$. -/
def toTrueSet (f : X → Bool) : Set X := {x | f x = true}

theorem toTrueSet_def (f : X → Bool) : toTrueSet f = {x | f x = true} := by rfl

@[simp, grind =] theorem mem_toTrueSet_iff {f : X → Bool} {x : X} :
    x ∈ toTrueSet f ↔ f x = true := Iff.rfl

theorem toTrueSet_injective : Function.Injective (@toTrueSet X) := fun _ _ h ↦
  funext fun x ↦ Bool.eq_iff_iff.mpr (Set.ext_iff.mp h x)

theorem measurableSet_toTrueSet [MeasurableSpace X] {f : X → Bool} (hf : Measurable f) :
    MeasurableSet (toTrueSet f) :=
  hf (measurableSet_singleton true)

theorem symmDiff_toTrueSet_eq (f g : X → Bool) :
    symmDiff (toTrueSet f) (toTrueSet g) = {x | f x ≠ g x} := by
  ext x
  simp only [Set.mem_symmDiff, mem_toTrueSet_iff, Set.mem_ofPred_eq]
  cases f x <;> cases g x <;> simp

/-- Set family $\mathcal{C}_{\mathcal{F}} := \{\{x \mid f(x) = \mathrm{true}\} : f \in
\mathcal{F}\}$ associated with a Boolean function class
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$. -/
def toSetFamily (ℱ : Set (X → Bool)) : Set (Set X) := toTrueSet '' ℱ

theorem toSetFamily_def (ℱ : Set (X → Bool)) : toSetFamily ℱ = toTrueSet '' ℱ := by rfl

@[simp, grind =] theorem mem_toSetFamily_iff {ℱ : Set (X → Bool)} {C : Set X} :
    C ∈ toSetFamily ℱ ↔ ∃ f ∈ ℱ, toTrueSet f = C := Iff.rfl

theorem toTrueSet_mem_toSetFamily_iff {ℱ : Set (X → Bool)} {f : X → Bool} :
    toTrueSet f ∈ toSetFamily ℱ ↔ f ∈ ℱ := toTrueSet_injective.mem_set_image

@[simp] theorem toSetFamily_nonempty_iff {ℱ : Set (X → Bool)} :
    (toSetFamily ℱ).Nonempty ↔ ℱ.Nonempty := Set.image_nonempty

theorem toSetFamily_mono {ℱ 𝒢 : Set (X → Bool)} (hsub : ℱ ⊆ 𝒢) :
    toSetFamily ℱ ⊆ toSetFamily 𝒢 := Set.image_mono hsub

/-- Restriction $\mathcal{F}|_u := \{y \in \{0, 1\}^d \mid \exists f \in \mathcal{F},\;
\forall i \in [d],\; f(u_i) = y_i\}$ of a Boolean function class $\mathcal{F}$ to a $d$-tuple
$u : \mathrm{Fin}\,d \to \mathcal{X}$. -/
def funRestriction (ℱ : Set (X → Bool)) {d : ℕ} (u : Fin d → X) : Set (Fin d → Bool) :=
  {y | ∃ f ∈ ℱ, ∀ i : Fin d, f (u i) = y i}

theorem funRestriction_def (ℱ : Set (X → Bool)) {d : ℕ} (u : Fin d → X) :
    funRestriction ℱ u = {y | ∃ f ∈ ℱ, ∀ i : Fin d, f (u i) = y i} := by rfl

@[simp, grind =] theorem mem_funRestriction_iff {ℱ : Set (X → Bool)} {d : ℕ} {u : Fin d → X}
    {y : Fin d → Bool} :
    y ∈ funRestriction ℱ u ↔ ∃ f ∈ ℱ, ∀ i : Fin d, f (u i) = y i := Iff.rfl

/-- Function-class shattering: $\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ shatters
$U \subseteq \mathcal{X}$ if every labelling $g : \mathcal{X} \to \mathrm{Bool}$ on $U$ is
realized by some $f \in \mathcal{F}$. -/
def ShattersFun (ℱ : Set (X → Bool)) (U : Set X) : Prop :=
  ∀ g : X → Bool, ∃ f ∈ ℱ, ∀ x ∈ U, f x = g x

theorem shattersFun_def (ℱ : Set (X → Bool)) (U : Set X) :
    ShattersFun ℱ U = (∀ g : X → Bool, ∃ f ∈ ℱ, ∀ x ∈ U, f x = g x) := by rfl

@[simp, grind =] theorem shattersFun_iff {ℱ : Set (X → Bool)} {U : Set X} :
    ShattersFun ℱ U ↔ ∀ g : X → Bool, ∃ f ∈ ℱ, ∀ x ∈ U, f x = g x := Iff.rfl

theorem ShattersFun.mono_left {ℱ 𝒢 : Set (X → Bool)} (hsub : ℱ ⊆ 𝒢) {U : Set X}
    (h : ShattersFun ℱ U) : ShattersFun 𝒢 U :=
  fun g ↦ let ⟨f, hf, hEq⟩ := h g; ⟨f, hsub hf, hEq⟩

theorem ShattersFun.mono_right {ℱ : Set (X → Bool)} {U' U : Set X} (hsub : U' ⊆ U)
    (h : ShattersFun ℱ U) : ShattersFun ℱ U' :=
  fun g ↦ let ⟨f, hf, hEq⟩ := h g; ⟨f, hf, fun x hx ↦ hEq x (hsub hx)⟩

/-- Function-class shattering `ShattersFun ℱ U` is equivalent to set-family shattering
`ShattersSet (toSetFamily ℱ) U`. -/
theorem shattersFun_iff_shattersSet {ℱ : Set (X → Bool)} {U : Set X} :
    ShattersFun ℱ U ↔ ShattersSet (toSetFamily ℱ) U := by
  classical
  refine ⟨fun h T hT ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨f, hf, hfg⟩ := h (fun x ↦ decide (x ∈ T))
    refine ⟨toTrueSet f, ⟨f, hf, rfl⟩, Set.ext fun x ↦ ?_⟩
    simp only [mem_inter_iff, mem_toTrueSet_iff]
    refine ⟨fun ⟨hxU, hfx⟩ ↦ ?_, fun hxT ↦ ⟨hT hxT, ?_⟩⟩
    · rw [hfg x hxU, decide_eq_true_eq] at hfx; exact hfx
    · rw [hfg x (hT hxT), decide_eq_true_eq]; exact hxT
  · obtain ⟨_, ⟨f, hf, rfl⟩, hEq⟩ := h (inter_subset_left : U ∩ toTrueSet g ⊆ U)
    refine ⟨f, hf, fun x hxU ↦ Bool.eq_iff_iff.mpr ?_⟩
    simpa [hxU] using Set.ext_iff.mp hEq x

/-- For an injective tuple $u : \mathrm{Fin}\,d \to \mathcal{X}$, $\mathcal{F}$ shatters
$\mathrm{range}(u)$ if and only if $\mathcal{F}|_u = \{0, 1\}^d$. -/
theorem shattersFun_range_iff_funRestriction_eq_univ {ℱ : Set (X → Bool)} {d : ℕ}
    {u : Fin d → X} (hu : Function.Injective u) :
    ShattersFun ℱ (Set.range u) ↔ funRestriction ℱ u = Set.univ := by
  classical
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun y ↦ ?_, fun h g ↦ ?_⟩
  · let g : X → Bool := fun x ↦ if hx : ∃ i : Fin d, u i = x then y hx.choose else false
    obtain ⟨f, hf, hfg⟩ := h g
    refine ⟨f, hf, fun i ↦ ?_⟩
    have hi : ∃ j : Fin d, u j = u i := ⟨i, rfl⟩
    rw [hfg (u i) ⟨i, rfl⟩]; dsimp [g]
    simp only [hi, ↓reduceDIte, hu hi.choose_spec]
  · have hy : (fun i : Fin d ↦ g (u i)) ∈ funRestriction ℱ u := by rw [h]; exact mem_univ _
    obtain ⟨f, hf, hfi⟩ := hy
    refine ⟨f, hf, ?_⟩
    rintro _ ⟨i, rfl⟩; exact hfi i

/-- Bounded Vapnik–Chervonenkis dimension for a Boolean function class:
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ has VC dimension at most $d \in
\mathbb{N}$ if it shatters no finite subset $S \subseteq \mathcal{X}$ of cardinality $d + 1$. -/
def HasVCDimFunLe (ℱ : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ S : Finset X, S.card = d + 1 → ¬ ShattersFun ℱ (S : Set X)
theorem hasVCDimFunLe_def (ℱ : Set (X → Bool)) (d : ℕ) :
    HasVCDimFunLe ℱ d = (∀ S : Finset X, S.card = d + 1 → ¬ ShattersFun ℱ (S : Set X)) := by rfl
@[simp, grind =] theorem hasVCDimFunLe_iff {ℱ : Set (X → Bool)} {d : ℕ} :
    HasVCDimFunLe ℱ d ↔ ∀ S : Finset X, S.card = d + 1 → ¬ ShattersFun ℱ (S : Set X) := Iff.rfl
theorem hasVCDimFunLe_iff_hasVCDimLe {ℱ : Set (X → Bool)} {d : ℕ} :
    HasVCDimFunLe ℱ d ↔ HasVCDimLe (toSetFamily ℱ) d := by
  simp only [hasVCDimFunLe_iff, hasVCDimLe_iff, shattersFun_iff_shattersSet]
theorem HasVCDimFunLe.hasVCDimLe {ℱ : Set (X → Bool)} {d : ℕ} (h : HasVCDimFunLe ℱ d) :
    HasVCDimLe (toSetFamily ℱ) d := hasVCDimFunLe_iff_hasVCDimLe.mp h
theorem HasVCDimFunLe.mono_left {ℱ 𝒢 : Set (X → Bool)} (hsub : ℱ ⊆ 𝒢) {d : ℕ}
    (h : HasVCDimFunLe 𝒢 d) : HasVCDimFunLe ℱ d :=
  hasVCDimFunLe_iff_hasVCDimLe.mpr (h.hasVCDimLe.mono_left (toSetFamily_mono hsub))
theorem HasVCDimFunLe.mono_dim {ℱ : Set (X → Bool)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasVCDimFunLe ℱ d₁) : HasVCDimFunLe ℱ d₂ :=
  hasVCDimFunLe_iff_hasVCDimLe.mpr (h.hasVCDimLe.mono_dim hd)

/-- A Boolean function class of VC dimension at most $0$ contains at most one function. -/
theorem HasVCDimFunLe.eq_of_zero {ℱ : Set (X → Bool)} (h : HasVCDimFunLe ℱ 0)
    {f₁ f₂ : X → Bool} (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) : f₁ = f₂ := by
  by_contra hne
  have hex : ∃ x : X, f₁ x ≠ f₂ x := by by_contra! hall; exact hne (funext hall)
  obtain ⟨x, hx⟩ := hex
  refine h {x} (Finset.card_singleton x) fun g ↦ ?_
  by_cases hg : g x = f₁ x
  · refine ⟨f₁, hf₁, fun y hy ↦ ?_⟩
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy; rw [hy, hg]
  · refine ⟨f₂, hf₂, fun y hy ↦ ?_⟩
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy; rw [hy]
    cases h1 : f₁ x <;> cases h2 : f₂ x <;> cases h3 : g x <;> simp_all

/-- If $\mathcal{F}$ has VC dimension at most $d$, then for any reference function $f^\star$, the
symmetric-difference mistake family $\{C \triangle \mathrm{toTrueSet}(f^\star) : C \in
\mathrm{toSetFamily}(\mathcal{F})\}$ also has VC dimension at most $d$. -/
theorem HasVCDimFunLe.hasVCDimLe_mistakeFamily {ℱ : Set (X → Bool)} {d : ℕ}
    (h : HasVCDimFunLe ℱ d) (f_star : X → Bool) :
    HasVCDimLe ((fun C ↦ symmDiff C (toTrueSet f_star)) '' toSetFamily ℱ) d :=
  hasVCDimLe_symmDiff h.hasVCDimLe

/-- Exact Vapnik–Chervonenkis dimension $d \in \mathbb{N}$ of a Boolean function class
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$: $\mathcal{F}$ shatters some finite subset
of cardinality $d$ and no finite subset of cardinality $d + 1$. -/
def HasVCDimFun (ℱ : Set (X → Bool)) (d : ℕ) : Prop :=
  (∃ S : Finset X, S.card = d ∧ ShattersFun ℱ (S : Set X)) ∧ HasVCDimFunLe ℱ d
theorem hasVCDimFun_def (ℱ : Set (X → Bool)) (d : ℕ) :
    HasVCDimFun ℱ d =
      ((∃ S : Finset X, S.card = d ∧ ShattersFun ℱ (S : Set X)) ∧ HasVCDimFunLe ℱ d) := by rfl
@[simp, grind =] theorem hasVCDimFun_iff {ℱ : Set (X → Bool)} {d : ℕ} :
    HasVCDimFun ℱ d ↔
      (∃ S : Finset X, S.card = d ∧ ShattersFun ℱ (S : Set X)) ∧ HasVCDimFunLe ℱ d := Iff.rfl
theorem HasVCDimFun.hasVCDimFunLe {ℱ : Set (X → Bool)} {d : ℕ} (h : HasVCDimFun ℱ d) :
    HasVCDimFunLe ℱ d := h.2

/-- Vapnik–Chervonenkis dimension $\mathrm{VC}(\mathcal{F})$ of a Boolean function class
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$, defined as the supremum of cardinalities
of finite subsets shattered by $\mathcal{F}$. -/
def vcDimFun (ℱ : Set (X → Bool)) : ℕ :=
  sSup {d : ℕ | ∃ S : Finset X, S.card = d ∧ ShattersFun ℱ (S : Set X)}
theorem vcDimFun_def (ℱ : Set (X → Bool)) :
    vcDimFun ℱ = sSup {d : ℕ | ∃ S : Finset X, S.card = d ∧ ShattersFun ℱ (S : Set X)} := by rfl

theorem HasVCDimFun.vcDimFun_eq {ℱ : Set (X → Bool)} {d : ℕ} (h : HasVCDimFun ℱ d) :
    vcDimFun ℱ = d := by
  rw [vcDimFun_def]
  have hmem : d ∈ {k : ℕ | ∃ S : Finset X, S.card = k ∧ ShattersFun ℱ (S : Set X)} := h.1
  have hub : ∀ k ∈ {k : ℕ | ∃ S : Finset X, S.card = k ∧ ShattersFun ℱ (S : Set X)}, k ≤ d := by
    rintro k ⟨S, rfl, hshat⟩
    by_contra! hgt
    exact hasVCDimLe_iff_forall_card_gt.mp h.2.hasVCDimLe S hgt
      (shattersFun_iff_shattersSet.mp hshat)
  exact le_antisymm (csSup_le ⟨d, hmem⟩ hub) (le_csSup ⟨d, hub⟩ hmem)

end FunctionClassesAndVCDim

/-! ### 2. Training Samples, Product & Conditional Measures, and PAC Error -/

section SamplesAndError
variable {X : Type*}

/-- Concatenation $(S_1, S_2) : \mathrm{Fin}(n + m) \to \mathcal{X}$ of two training samples
$S_1 : \mathrm{Fin}\,n \to \mathcal{X}$ and $S_2 : \mathrm{Fin}\,m \to \mathcal{X}$. -/
def appendSample {n m : ℕ} (S₁ : Fin n → X) (S₂ : Fin m → X) : Fin (n + m) → X :=
  Fin.append S₁ S₂
theorem appendSample_def {n m : ℕ} (S₁ : Fin n → X) (S₂ : Fin m → X) :
    appendSample S₁ S₂ = Fin.append S₁ S₂ := by rfl
@[simp, grind =] theorem appendSample_castAdd {n m : ℕ} (S₁ : Fin n → X) (S₂ : Fin m → X)
    (i : Fin n) : appendSample S₁ S₂ (Fin.castAdd m i) = S₁ i := Fin.append_left S₁ S₂ i
@[simp, grind =] theorem appendSample_natAdd {n m : ℕ} (S₁ : Fin n → X) (S₂ : Fin m → X)
    (j : Fin m) : appendSample S₁ S₂ (Fin.natAdd n j) = S₂ j := Fin.append_right S₁ S₂ j

theorem appendSample_apply_lt {n m : ℕ} (S₁ : Fin n → X) (S₂ : Fin m → X) (k : Fin (n + m))
    (hk : (k : ℕ) < n) : appendSample S₁ S₂ k = S₁ ⟨k, hk⟩ := by
  have hk_eq : k = Fin.castAdd m ⟨k, hk⟩ := Fin.ext rfl
  conv_lhs => rw [hk_eq]
  exact appendSample_castAdd S₁ S₂ ⟨k, hk⟩

theorem appendSample_apply_ge {n m : ℕ} (S₁ : Fin n → X) (S₂ : Fin m → X) (k : Fin (n + m))
    (hk : n ≤ (k : ℕ)) : appendSample S₁ S₂ k = S₂ ⟨k - n, by omega⟩ := by
  have hk_eq : k = Fin.natAdd n ⟨k - n, by omega⟩ := Fin.ext (by dsimp; omega)
  conv_lhs => rw [hk_eq]
  exact appendSample_natAdd S₁ S₂ ⟨k - n, by omega⟩

/-- Three-fold sample concatenation $(S_1, S_2, S_3) := ((S_1, S_2), S_3)$. -/
def appendSample3 {n m k : ℕ} (S₁ : Fin n → X) (S₂ : Fin m → X) (S₃ : Fin k → X) :
    Fin (n + m + k) → X := appendSample (appendSample S₁ S₂) S₃
theorem appendSample3_def {n m k : ℕ} (S₁ : Fin n → X) (S₂ : Fin m → X) (S₃ : Fin k → X) :
    appendSample3 S₁ S₂ S₃ = appendSample (appendSample S₁ S₂) S₃ := by rfl

/-- Labelled training sample $(S, f^\star(S)) = ((X_1, f^\star(X_1)), \dots, (X_n, f^\star(X_n)))$
of length $n$ produced by a target function $f^\star : \mathcal{X} \to \mathrm{Bool}$. -/
def labelledSample (f_star : X → Bool) {n : ℕ} (S : Fin n → X) : List (X × Bool) :=
  List.ofFn fun i : Fin n ↦ (S i, f_star (S i))
theorem labelledSample_def (f_star : X → Bool) {n : ℕ} (S : Fin n → X) :
    labelledSample f_star S = List.ofFn fun i : Fin n ↦ (S i, f_star (S i)) := by rfl
@[simp, grind =] theorem length_labelledSample (f_star : X → Bool) {n : ℕ} (S : Fin n → X) :
    (labelledSample f_star S).length = n := by simp [labelledSample_def]
@[simp] theorem mem_labelledSample_iff {f_star : X → Bool} {n : ℕ} {S : Fin n → X}
    {p : X × Bool} :
    p ∈ labelledSample f_star S ↔ ∃ i : Fin n, (S i, f_star (S i)) = p := by
  simp [labelledSample_def]
@[simp] theorem getElem_labelledSample (f_star : X → Bool) {n : ℕ} (S : Fin n → X) (i : ℕ)
    (hi : i < (labelledSample f_star S).length) :
    (labelledSample f_star S)[i] =
      (S ⟨i, by simpa using hi⟩, f_star (S ⟨i, by simpa using hi⟩)) := by
  simp [labelledSample_def]

variable [MeasurableSpace X]

theorem measurable_appendSample (n m : ℕ) :
    Measurable (fun p : (Fin n → X) × (Fin m → X) ↦ appendSample p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : (k : ℕ) < n
  · have heq : (fun p : (Fin n → X) × (Fin m → X) ↦ appendSample p.1 p.2 k) =
        fun p ↦ p.1 ⟨k, hk⟩ := funext fun p ↦ appendSample_apply_lt p.1 p.2 k hk
    rw [heq]; exact (measurable_pi_apply _).comp measurable_fst
  · have hge : n ≤ (k : ℕ) := Nat.le_of_not_lt hk
    have heq : (fun p : (Fin n → X) × (Fin m → X) ↦ appendSample p.1 p.2 k) =
        fun p ↦ p.2 ⟨k - n, by omega⟩ := funext fun p ↦ appendSample_apply_ge p.1 p.2 k hge
    rw [heq]; exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_appendSample3 (n m k : ℕ) :
    Measurable
      (fun S : (Fin n → X) × (Fin m → X) × (Fin k → X) ↦ appendSample3 S.1 S.2.1 S.2.2) := by
  have heq : (fun S : (Fin n → X) × (Fin m → X) × (Fin k → X) ↦ appendSample3 S.1 S.2.1 S.2.2) =
      (fun q : (Fin (n + m) → X) × (Fin k → X) ↦ appendSample q.1 q.2) ∘
        fun S : (Fin n → X) × (Fin m → X) × (Fin k → X) ↦
          (appendSample S.1 S.2.1, S.2.2) := rfl
  rw [heq]
  exact (measurable_appendSample (n + m) k).comp
    (((measurable_appendSample n m).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))

/-- Product distribution $P^n$ of $n$ i.i.d. draws from a measure $P$ on $\mathcal{X}$. -/
def iidSampleMeasure (P : Measure X) (n : ℕ) : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ P
theorem iidSampleMeasure_def (P : Measure X) (n : ℕ) :
    iidSampleMeasure P n = Measure.pi fun _ : Fin n ↦ P := by rfl

/-- When $P$ is $\sigma$-finite, the product sample measure $P^n$ is $\sigma$-finite. -/
instance instSigmaFiniteIidSampleMeasure (P : Measure X) [SigmaFinite P] (n : ℕ) :
    SigmaFinite (iidSampleMeasure P n) := by
  rw [iidSampleMeasure_def]; infer_instance

/-- When $P$ is a probability measure, the product sample distribution $P^n$ is a probability
measure. -/
instance instIsProbabilityMeasureIidSampleMeasure (P : Measure X) [IsProbabilityMeasure P]
    (n : ℕ) : IsProbabilityMeasure (iidSampleMeasure P n) := by
  rw [iidSampleMeasure_def]; infer_instance

/-- Sample concatenation $(S_1, S_2) \mapsto \mathrm{appendSample}\;S_1 S_2$ is measure-preserving
from $P^n \times P^m$ to $P^{n + m}$. -/
theorem measurePreserving_appendSample (P : Measure X) [IsProbabilityMeasure P] (n m : ℕ) :
    MeasurePreserving (fun p : (Fin n → X) × (Fin m → X) ↦ appendSample p.1 p.2)
      ((iidSampleMeasure P n).prod (iidSampleMeasure P m)) (iidSampleMeasure P (n + m)) := by
  rw [iidSampleMeasure_def, iidSampleMeasure_def, iidSampleMeasure_def]
  have h1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ X)).symm
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ P))
      (Measure.pi fun _ : Fin n ⊕ Fin m ↦ P) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m ↦ P)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) ↦ X) finSumFinEquiv)
      (Measure.pi fun _ : Fin n ⊕ Fin m ↦ P)
      (Measure.pi fun _ : Fin (n + m) ↦ P) :=
    measurePreserving_piCongrLeft (μ := fun _ : Fin (n + m) ↦ P) finSumFinEquiv
  have heq : (fun p : (Fin n → X) × (Fin m → X) ↦ appendSample p.1 p.2) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) ↦ X) finSumFinEquiv) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ X)).symm := by
    ext p k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s with
    | inl i =>
      simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
        Equiv.piCongrLeft, Equiv.sumPiEquivProdPi]
    | inr j =>
      simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
        Equiv.piCongrLeft, Equiv.sumPiEquivProdPi]
  rw [heq]
  exact h2.comp h1

/-- Three-fold sample concatenation $(S_1, (S_2, S_3)) \mapsto \mathrm{appendSample3}\;S_1 S_2
S_3$ is measure-preserving from $P^n \times (P^m \times P^k)$ to $P^{n + m + k}$. -/
theorem measurePreserving_appendSample3 (P : Measure X) [IsProbabilityMeasure P] (n m k : ℕ) :
    MeasurePreserving
      (fun S : (Fin n → X) × (Fin m → X) × (Fin k → X) ↦ appendSample3 S.1 S.2.1 S.2.2)
      ((iidSampleMeasure P n).prod ((iidSampleMeasure P m).prod (iidSampleMeasure P k)))
      (iidSampleMeasure P (n + m + k)) := by
  have heq : (fun S : (Fin n → X) × (Fin m → X) × (Fin k → X) ↦ appendSample3 S.1 S.2.1 S.2.2) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m + k) ↦ X)
        (finCongr (Nat.add_assoc n m k).symm)) ∘
        (fun p : (Fin n → X) × (Fin (m + k) → X) ↦ appendSample p.1 p.2) ∘
        Prod.map id (fun q : (Fin m → X) × (Fin k → X) ↦ appendSample q.1 q.2) := by
    ext S i
    simp [appendSample3, appendSample, Fin.append_assoc, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, finCongr]
  have hcast : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m + k) ↦ X)
        (finCongr (Nat.add_assoc n m k).symm))
      (iidSampleMeasure P (n + (m + k))) (iidSampleMeasure P (n + m + k)) := by
    rw [iidSampleMeasure_def, iidSampleMeasure_def]
    exact measurePreserving_piCongrLeft (μ := fun _ : Fin (n + m + k) ↦ P)
      (finCongr (Nat.add_assoc n m k).symm)
  rw [heq]
  exact hcast.comp ((measurePreserving_appendSample P n (m + k)).comp
    ((MeasurePreserving.id _).prod (measurePreserving_appendSample P m k)))

/-- PAC classification error $\mathrm{err}_P(f) := \Pr_{X \sim P}[f(X) \ne f^\star(X)]$ of a
binary hypothesis $f$ with respect to target $f^\star$ under measure $P$. -/
def pacError (P : Measure X) (f_star f : X → Bool) : ℝ := P.real {x | f x ≠ f_star x}
theorem pacError_def (P : Measure X) (f_star f : X → Bool) :
    pacError P f_star f = P.real {x | f x ≠ f_star x} := by rfl
@[simp, grind =] theorem pacError_self (P : Measure X) (f_star : X → Bool) :
    pacError P f_star f_star = 0 := by simp [pacError_def]
theorem pacError_nonneg (P : Measure X) (f_star f : X → Bool) : 0 ≤ pacError P f_star f :=
  measureReal_nonneg
theorem pacError_le_one (P : Measure X) [IsProbabilityMeasure P] (f_star f : X → Bool) :
    pacError P f_star f ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
theorem pacError_comm (P : Measure X) (f₁ f₂ : X → Bool) :
    pacError P f₁ f₂ = pacError P f₂ f₁ := by simp only [pacError_def, ne_comm]
theorem pacError_eq_measureReal_symmDiff (P : Measure X) (f_star f : X → Bool) :
    pacError P f_star f = P.real (symmDiff (toTrueSet f) (toTrueSet f_star)) := by
  rw [pacError_def, symmDiff_toTrueSet_eq]

/-- Joint mistake probability $\Pr_{X \sim P}[f_1(X) \ne f^\star(X) \wedge f_2(X) \ne f^\star(X)]$
of two hypotheses $f_1, f_2$ with respect to target $f^\star$ under $P$. -/
def jointPacError (P : Measure X) (f_star f₁ f₂ : X → Bool) : ℝ :=
  P.real {x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x}
theorem jointPacError_def (P : Measure X) (f_star f₁ f₂ : X → Bool) :
    jointPacError P f_star f₁ f₂ = P.real {x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x} := by rfl
theorem jointPacError_nonneg (P : Measure X) (f_star f₁ f₂ : X → Bool) :
    0 ≤ jointPacError P f_star f₁ f₂ := measureReal_nonneg
theorem jointPacError_le_one (P : Measure X) [IsProbabilityMeasure P]
    (f_star f₁ f₂ : X → Bool) : jointPacError P f_star f₁ f₂ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
theorem jointPacError_comm (P : Measure X) (f_star f₁ f₂ : X → Bool) :
    jointPacError P f_star f₁ f₂ = jointPacError P f_star f₂ f₁ := by
  simp only [jointPacError_def, and_comm]
@[simp, grind =] theorem jointPacError_self (P : Measure X) (f_star f : X → Bool) :
    jointPacError P f_star f f = pacError P f_star f := by simp [jointPacError_def, pacError_def]
theorem jointPacError_le_pacError_left (P : Measure X) [IsFiniteMeasure P]
    (f_star f₁ f₂ : X → Bool) : jointPacError P f_star f₁ f₂ ≤ pacError P f_star f₁ :=
  measureReal_mono fun _ h ↦ h.1
theorem jointPacError_le_pacError_right (P : Measure X) [IsFiniteMeasure P]
    (f_star f₁ f₂ : X → Bool) : jointPacError P f_star f₁ f₂ ≤ pacError P f_star f₂ :=
  measureReal_mono fun _ h ↦ h.2

theorem isProbabilityMeasure_cond_of_real_ne_zero (P : Measure X) {R : Set X}
    (hR : P.real R ≠ 0) : IsProbabilityMeasure (cond P R) :=
  cond_isProbabilityMeasure_of_finite
    (fun h0 ↦ hR (by simp [Measure.real, h0]))
    (fun htop ↦ hR (by simp [Measure.real, htop]))

/-- Real measure evaluation under `ProbabilityTheory.cond P R` on a measurable conditioning set
$R$: $P_R(A) = P(R \cap A) / P(R)$. -/
theorem cond_real_apply (P : Measure X) {R : Set X} (hR : MeasurableSet R) (A : Set X) :
    (cond P R).real A = P.real (R ∩ A) / P.real R := by
  rw [Measure.real, Measure.real, Measure.real, cond_apply hR,
    ← ENNReal.div_eq_inv_mul, ENNReal.toReal_div]
theorem pacError_cond (P : Measure X) {R : Set X} (hR : MeasurableSet R)
    (f_star f : X → Bool) :
    pacError (cond P R) f_star f = P.real (R ∩ {x | f x ≠ f_star x}) / P.real R :=
  cond_real_apply P hR {x | f x ≠ f_star x}
theorem jointPacError_cond (P : Measure X) {R : Set X} (hR : MeasurableSet R)
    (f_star f₁ f₂ : X → Bool) :
    jointPacError (cond P R) f_star f₁ f₂ =
      P.real (R ∩ {x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x}) / P.real R :=
  cond_real_apply P hR {x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x}
theorem mul_pacError_cond (P : Measure X) [IsFiniteMeasure P] {R : Set X}
    (hR : MeasurableSet R) (f_star f : X → Bool) :
    P.real R * pacError (cond P R) f_star f = P.real (R ∩ {x | f x ≠ f_star x}) := by
  have h := congrArg ENNReal.toReal (cond_mul_eq_inter hR {x | f x ≠ f_star x} P)
  rw [ENNReal.toReal_mul, mul_comm] at h; exact h
theorem mul_jointPacError_cond (P : Measure X) [IsFiniteMeasure P] {R : Set X}
    (hR : MeasurableSet R) (f_star f₁ f₂ : X → Bool) :
    P.real R * jointPacError (cond P R) f_star f₁ f₂ =
      P.real (R ∩ {x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x}) := by
  have h := congrArg ENNReal.toReal
    (cond_mul_eq_inter hR {x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x} P)
  rw [ENNReal.toReal_mul, mul_comm] at h; exact h

/-- Conditional joint-error factorization: on the event $P(R \cap B_1) \ne 0$ where
$B_1 = \{x \mid f_1(x) \ne f^\star(x)\}$,
$\Pr_{X \sim P_R}[f_1(X) \ne f^\star(X) \wedge f_2(X) \ne f^\star(X)] =
\mathrm{err}_{P_R}(f_1)\,\mathrm{err}_{P_{R \cap B_1}}(f_2)$. -/
theorem jointPacError_cond_eq_mul (P : Measure X) {R : Set X} (hR : MeasurableSet R)
    {f_star f₁ f₂ : X → Bool} (hB₁ : MeasurableSet {x | f₁ x ≠ f_star x})
    (hne : P.real (R ∩ {x | f₁ x ≠ f_star x}) ≠ 0) :
    jointPacError (cond P R) f_star f₁ f₂ =
      pacError (cond P R) f_star f₁ *
        pacError (cond P (R ∩ {x | f₁ x ≠ f_star x})) f_star f₂ := by
  rw [jointPacError_cond P hR, pacError_cond P hR, pacError_cond P (hR.inter hB₁)]
  have hinter : R ∩ {x | f₁ x ≠ f_star x} ∩ {x | f₂ x ≠ f_star x} =
      R ∩ {x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x} := by ext x; simp [and_assoc]
  rw [hinter]; field_simp [hne]

end SamplesAndError

/-! ### 3. Learners, Version Space, ERM, and Realizable VC Uniform Convergence -/

section LearnersAndUniformConvergence
variable {X : Type*}

/-- A binary PAC learning algorithm $\widehat{f} : \mathcal{Z}^* \to \mathcal{X} \to
\mathrm{Bool}$ maps a labelled training sample of arbitrary length to a binary hypothesis on
$\mathcal{X}$. -/
abbrev Learner (X : Type*) : Type _ := List (X × Bool) → X → Bool

/-- The hypothesis $\widehat{f}_S := \widehat{f}(\cdot\,; (S, f^\star(S)))$ produced by a learning
algorithm $\widehat{f}$ on an unlabelled sample $S : \mathrm{Fin}\,n \to \mathcal{X}$ labelled by
the target function $f^\star$. -/
def learnedFun (f_hat : Learner X) (f_star : X → Bool) {n : ℕ} (S : Fin n → X) : X → Bool :=
  f_hat (labelledSample f_star S)
theorem learnedFun_def (f_hat : Learner X) (f_star : X → Bool) {n : ℕ} (S : Fin n → X) :
    learnedFun f_hat f_star S = f_hat (labelledSample f_star S) := by rfl

/-- Version space (consistent subclass)
$\mathcal{F}_S := \{f \in \mathcal{F} \mid \forall i \in [n],\; f(S_i) = f^\star(S_i)\}$ of
hypotheses in $\mathcal{F}$ agreeing with $f^\star$ on the sample $S$. -/
def consistentSubclass (ℱ : Set (X → Bool)) (f_star : X → Bool) {n : ℕ} (S : Fin n → X) :
    Set (X → Bool) :=
  {f ∈ ℱ | ∀ i : Fin n, f (S i) = f_star (S i)}
theorem consistentSubclass_def (ℱ : Set (X → Bool)) (f_star : X → Bool) {n : ℕ} (S : Fin n → X) :
    consistentSubclass ℱ f_star S = {f ∈ ℱ | ∀ i : Fin n, f (S i) = f_star (S i)} := by rfl
@[simp, grind =] theorem mem_consistentSubclass_iff {ℱ : Set (X → Bool)} {f_star : X → Bool}
    {n : ℕ} {S : Fin n → X} {f : X → Bool} :
    f ∈ consistentSubclass ℱ f_star S ↔ f ∈ ℱ ∧ ∀ i : Fin n, f (S i) = f_star (S i) := Iff.rfl
theorem consistentSubclass_subset (ℱ : Set (X → Bool)) (f_star : X → Bool) {n : ℕ}
    (S : Fin n → X) : consistentSubclass ℱ f_star S ⊆ ℱ := fun _ h ↦ h.1
theorem target_mem_consistentSubclass {ℱ : Set (X → Bool)} {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {n : ℕ} (S : Fin n → X) : f_star ∈ consistentSubclass ℱ f_star S := ⟨hf, fun _ ↦ rfl⟩

variable [MeasurableSpace X]

/-- An Empirical Risk Minimizer (`IsERM ℱ f_hat`) for a hypothesis class
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ is a learning algorithm $\widehat{f}$
that, for every realizable target $f^\star \in \mathcal{F}$ and sample $S \in \mathcal{X}^n$,
outputs a hypothesis $\widehat{f}_S \in \mathcal{F}$ consistent with $f^\star$ on $S$ such that
the joint evaluation map $(S, x) \mapsto \widehat{f}_S(x)$ is measurable. -/
def IsERM (ℱ : Set (X → Bool)) (f_hat : Learner X) : Prop :=
  (∀ ⦃f_star : X → Bool⦄, f_star ∈ ℱ → ∀ ⦃n : ℕ⦄ (S : Fin n → X),
    learnedFun f_hat f_star S ∈ consistentSubclass ℱ f_star S) ∧
  (∀ ⦃f_star : X → Bool⦄, f_star ∈ ℱ → ∀ (n : ℕ),
    Measurable (fun p : (Fin n → X) × X ↦ learnedFun f_hat f_star p.1 p.2))
theorem isERM_def (ℱ : Set (X → Bool)) (f_hat : Learner X) :
    IsERM ℱ f_hat =
      ((∀ ⦃f_star : X → Bool⦄, f_star ∈ ℱ → ∀ ⦃n : ℕ⦄ (S : Fin n → X),
        learnedFun f_hat f_star S ∈ consistentSubclass ℱ f_star S) ∧
      (∀ ⦃f_star : X → Bool⦄, f_star ∈ ℱ → ∀ (n : ℕ),
        Measurable (fun p : (Fin n → X) × X ↦ learnedFun f_hat f_star p.1 p.2))) := by rfl
@[simp, grind =] theorem isERM_iff {ℱ : Set (X → Bool)} {f_hat : Learner X} :
    IsERM ℱ f_hat ↔
      (∀ ⦃f_star : X → Bool⦄, f_star ∈ ℱ → ∀ ⦃n : ℕ⦄ (S : Fin n → X),
        learnedFun f_hat f_star S ∈ consistentSubclass ℱ f_star S) ∧
      (∀ ⦃f_star : X → Bool⦄, f_star ∈ ℱ → ∀ (n : ℕ),
        Measurable (fun p : (Fin n → X) × X ↦ learnedFun f_hat f_star p.1 p.2)) := Iff.rfl
theorem IsERM.learned_mem_consistentSubclass {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) {f_star : X → Bool} (hf : f_star ∈ ℱ) {n : ℕ} (S : Fin n → X) :
    learnedFun f_hat f_star S ∈ consistentSubclass ℱ f_star S := h.1 hf S
theorem IsERM.learned_mem {ℱ : Set (X → Bool)} {f_hat : Learner X} (h : IsERM ℱ f_hat)
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {n : ℕ} (S : Fin n → X) :
    learnedFun f_hat f_star S ∈ ℱ := (h.1 hf S).1
theorem IsERM.learned_consistent {ℱ : Set (X → Bool)} {f_hat : Learner X} (h : IsERM ℱ f_hat)
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {n : ℕ} (S : Fin n → X) (i : Fin n) :
    learnedFun f_hat f_star S (S i) = f_star (S i) := (h.1 hf S).2 i

theorem IsERM.measurable_learned {ℱ : Set (X → Bool)} {f_hat : Learner X} (h : IsERM ℱ f_hat)
    {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) :
    Measurable (fun p : (Fin n → X) × X ↦ learnedFun f_hat f_star p.1 p.2) := h.2 hf n

theorem IsERM.measurable_learned_sample {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) (x : X) :
    Measurable (fun S : Fin n → X ↦ learnedFun f_hat f_star S x) :=
  (h.2 hf n).comp (measurable_id.prodMk measurable_const)

theorem IsERM.measurable_learned_point {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) {f_star : X → Bool} (hf : f_star ∈ ℱ) {n : ℕ} (S : Fin n → X) :
    Measurable (learnedFun f_hat f_star S) :=
  (h.2 hf n).comp (measurable_const.prodMk measurable_id)

/-- Under `IsERM ℱ f_hat`, every function $f^\star \in \mathcal{F}$ is measurable (by consistency
on $1$-element samples $S = (x)$). -/
theorem IsERM.measurable_of_mem {ℱ : Set (X → Bool)} {f_hat : Learner X} (h : IsERM ℱ f_hat)
    {f_star : X → Bool} (hf : f_star ∈ ℱ) : Measurable f_star := by
  have heq : f_star = fun x : X ↦ learnedFun f_hat f_star (fun _ : Fin 1 ↦ x) x :=
    funext fun x ↦ (h.learned_consistent hf (fun _ : Fin 1 ↦ x) 0).symm
  rw [heq]
  exact (h.measurable_learned hf 1).comp
    ((measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk measurable_id)

theorem IsERM.measurableSet_mistake_prod {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) :
    MeasurableSet {p : (Fin n → X) × X | learnedFun f_hat f_star p.1 p.2 ≠ f_star p.2} := by
  change MeasurableSet ((fun p : (Fin n → X) × X ↦
    (learnedFun f_hat f_star p.1 p.2, (f_star ∘ Prod.snd) p)) ⁻¹' {q : Bool × Bool | q.1 ≠ q.2})
  exact ((h.measurable_learned hf n).prodMk ((h.measurable_of_mem hf).comp measurable_snd))
    MeasurableSet.of_discrete

theorem IsERM.measurableSet_mistake_sample {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) (x : X) :
    MeasurableSet {S : Fin n → X | learnedFun f_hat f_star S x ≠ f_star x} := by
  change MeasurableSet ((fun S : Fin n → X ↦
    (learnedFun f_hat f_star S x, f_star x)) ⁻¹' {q : Bool × Bool | q.1 ≠ q.2})
  exact ((h.measurable_learned_sample hf n x).prodMk measurable_const) MeasurableSet.of_discrete

theorem IsERM.measurableSet_mistake_point {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) {f_star : X → Bool} (hf : f_star ∈ ℱ) {n : ℕ} (S : Fin n → X) :
    MeasurableSet {x : X | learnedFun f_hat f_star S x ≠ f_star x} := by
  change MeasurableSet ((fun x : X ↦
    (learnedFun f_hat f_star S x, f_star x)) ⁻¹' {q : Bool × Bool | q.1 ≠ q.2})
  exact ((h.measurable_learned_point hf S).prodMk (h.measurable_of_mem hf))
    MeasurableSet.of_discrete

/-- Measurability of $S \mapsto \mathrm{err}_Q(\widehat{f}_S)$ under any finite measure $Q$ (in
particular any probability measure $P$ or conditional measure `cond P R`). -/
theorem IsERM.measurable_pacError {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (Q : Measure X) [IsFiniteMeasure Q] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) (n : ℕ) :
    Measurable fun S : Fin n → X ↦ pacError Q f_star (learnedFun f_hat f_star S) :=
  (measurable_measure_prodMk_left (h.measurableSet_mistake_prod hf n)).ennreal_toReal

/-- Joint measurability of $(S_1, S_2) \mapsto \Pr_{X \sim Q}[\widehat{f}_{S_1}(X) \ne f^\star(X)
\wedge \widehat{f}_{S_2}(X) \ne f^\star(X)]$ under any finite measure $Q$. -/
theorem IsERM.measurable_jointPacError {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (Q : Measure X) [IsFiniteMeasure Q] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) (n m : ℕ) :
    Measurable fun p : (Fin n → X) × (Fin m → X) ↦
      jointPacError Q f_star (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2) := by
  have hset : MeasurableSet
      {q : ((Fin n → X) × (Fin m → X)) × X |
        learnedFun f_hat f_star q.1.1 q.2 ≠ f_star q.2 ∧
          learnedFun f_hat f_star q.1.2 q.2 ≠ f_star q.2} :=
    ((h.measurableSet_mistake_prod hf n).preimage
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
    ((h.measurableSet_mistake_prod hf m).preimage
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (measurable_measure_prodMk_left hset).ennreal_toReal

/-- **Blumer et al. Master Tail Bound for ERM Learners**: if `HasVCDimFunLe ℱ d`, $n \ge 1$,
$f^\star \in \mathcal{F}$, `IsERM ℱ f_hat`, and $n \varepsilon \ge 4$, then
$$P^n(\{S : \mathrm{err}_P(\widehat{f}_S) > \varepsilon\}) \le
  2 \left(\sum_{k=0}^d \binom{2 n}{k}\right) 2^{-n \varepsilon / 2}.$$ -/
theorem IsERM.measureReal_pacError_gt_le_sum_choose {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimFunLe ℱ d) {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {ε : ℝ} (hε : 4 ≤ (n : ℝ) * ε) :
    (iidSampleMeasure P n).real
        {S : Fin n → X | ε < pacError P f_star (learnedFun f_hat f_star S)} ≤
      2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
  rw [iidSampleMeasure_def]
  exact (hvc.hasVCDimLe_mistakeFamily f_star).measureReal_consistentSet_error_gt_le_sum_choose
    P hn (G := fun S ↦ {x | learnedFun f_hat f_star S x ≠ f_star x})
    (fun S ↦ ⟨toTrueSet (learnedFun f_hat f_star S), ⟨_, h.learned_mem hf S, rfl⟩,
      symmDiff_toTrueSet_eq _ _⟩)
    (fun S i hmem ↦ hmem (h.learned_consistent hf S i))
    (h.measurableSet_mistake_prod hf n) hε

/-- **Blumer et al. Realizable Uniform Convergence Tail Bound for ERM (`logb 2` form)**:
for $1 \le d \le 2 n$ and $\delta \in (0, 1/2]$,
$$P^n\!\left(\left\{S : \mathrm{err}_P(\widehat{f}_S) >
  \frac{2}{n}\left(d \log_2\frac{2 e n}{d} + \log_2\frac{2}{\delta}\right)\right\}\right) \le
  \delta.$$ -/
theorem IsERM.measureReal_pacError_gt_blumer {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {d n : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ 2 * n) (hvc : HasVCDimFunLe ℱ d) {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (iidSampleMeasure P n).real {S : Fin n → X |
      2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n <
        pacError P f_star (learnedFun f_hat f_star S)} ≤ δ := by
  rw [iidSampleMeasure_def]
  simpa [pacError_eq_measureReal_symmDiff] using
    hvc.hasVCDimLe.measureReal_consistentConcept_error_gt_blumer P hd hdn
      (measurableSet_toTrueSet (h.measurable_of_mem hf))
      (H := fun S ↦ toTrueSet (learnedFun f_hat f_star S))
      (fun S ↦ ⟨_, h.learned_mem hf S, rfl⟩)
      (fun S i ↦ by simp [h.learned_consistent hf S i])
      (measurableSet_toTrueSet (h.measurable_learned hf n)) hδ0 hδ1

/-- **Blumer et al. Realizable Uniform Convergence High-Probability Bound for ERM (`logb 2`
form)**: for $1 \le d \le 2 n$ and $\delta \in (0, 1/2]$, with probability at least $1 - \delta$
over $S \sim P^n$,
$$\mathrm{err}_P(\widehat{f}_S) \le
  \frac{2}{n}\left(d \log_2\frac{2 e n}{d} + \log_2\frac{2}{\delta}\right).$$ -/
theorem IsERM.measureReal_pacError_le_blumer {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {d n : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ 2 * n) (hvc : HasVCDimFunLe ℱ d) {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ (iidSampleMeasure P n).real {S : Fin n → X |
      pacError P f_star (learnedFun f_hat f_star S) ≤
        2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n} := by
  let B := 2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n
  have hmeas : MeasurableSet
      {S : Fin n → X | pacError P f_star (learnedFun f_hat f_star S) ≤ B} :=
    measurableSet_le (h.measurable_pacError P hf n) measurable_const
  have hcompl : {S : Fin n → X | pacError P f_star (learnedFun f_hat f_star S) ≤ B}ᶜ =
      {S : Fin n → X | B < pacError P f_star (learnedFun f_hat f_star S)} := by
    ext S; simp [not_le]
  have hgt := h.measureReal_pacError_gt_blumer P hd hdn hvc hf hδ0 hδ1
  rw [← hcompl, probReal_compl_eq_one_sub hmeas] at hgt
  linarith

/-- **Blumer et al. Realizable Uniform Convergence Tail Bound for ERM (`truncLog` form)**:
valid for all $d \in \mathbb{N}$ and $n \ge 1$,
$$P^n\!\left(\left\{S : \mathrm{err}_P(\widehat{f}_S) >
  4 \max\!\left(\frac{d\,\mathrm{truncLog}(2 e n / d)}{n},\,
  \frac{\mathrm{truncLog}(2 / \delta)}{n}\right)\right\}\right) \le \delta.$$ -/
theorem IsERM.measureReal_pacError_gt_truncLog {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimFunLe ℱ d) {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (iidSampleMeasure P n).real {S : Fin n → X |
      4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n) <
        pacError P f_star (learnedFun f_hat f_star S)} ≤ δ := by
  rw [iidSampleMeasure_def]
  simpa [pacError_eq_measureReal_symmDiff] using
    hvc.hasVCDimLe.measureReal_consistentConcept_error_gt_truncLog P hn
      (measurableSet_toTrueSet (h.measurable_of_mem hf))
      (H := fun S ↦ toTrueSet (learnedFun f_hat f_star S))
      (fun S ↦ ⟨_, h.learned_mem hf S, rfl⟩)
      (fun S i ↦ by simp [h.learned_consistent hf S i])
      (measurableSet_toTrueSet (h.measurable_learned hf n)) hδ0 hδ1

/-- **Blumer et al. Realizable Uniform Convergence High-Probability Bound for ERM (`truncLog`
form)**: valid for all $d \in \mathbb{N}$ and $n \ge 1$, with probability at least $1 - \delta$
over $S \sim P^n$,
$$\mathrm{err}_P(\widehat{f}_S) \le
  4 \max\!\left(\frac{d\,\mathrm{truncLog}(2 e n / d)}{n},\,
  \frac{\mathrm{truncLog}(2 / \delta)}{n}\right).$$ -/
theorem IsERM.measureReal_pacError_le_truncLog {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimFunLe ℱ d) {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ (iidSampleMeasure P n).real {S : Fin n → X |
      pacError P f_star (learnedFun f_hat f_star S) ≤
        4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n)} := by
  let B := 4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n)
  have hmeas : MeasurableSet
      {S : Fin n → X | pacError P f_star (learnedFun f_hat f_star S) ≤ B} :=
    measurableSet_le (h.measurable_pacError P hf n) measurable_const
  have hcompl : {S : Fin n → X | pacError P f_star (learnedFun f_hat f_star S) ≤ B}ᶜ =
      {S : Fin n → X | B < pacError P f_star (learnedFun f_hat f_star S)} := by
    ext S; simp [not_le]
  have hgt := h.measureReal_pacError_gt_truncLog P hn hvc hf hδ0 hδ1
  rw [← hcompl, probReal_compl_eq_one_sub hmeas] at hgt
  linarith

private lemma measurableSet_sSup_consistentSubclass_le (P : Measure X) [IsProbabilityMeasure P]
    {ℱ : Set (X → Bool)} (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) (B : ℝ) :
    MeasurableSet {S : Fin n → X |
      sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤ B} ∧
    {S : Fin n → X | sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤ B}ᶜ =
      {S : Fin n → X | ∃ D ∈ (fun C ↦ symmDiff C (toTrueSet f_star)) '' toSetFamily ℱ,
        (∀ i : Fin n, S i ∉ D) ∧ B < P.real D} := by
  have hbdd : ∀ S : Fin n → X, BddAbove (pacError P f_star '' consistentSubclass ℱ f_star S) :=
    fun S ↦ ⟨1, by rintro _ ⟨f, _, rfl⟩; exact pacError_le_one P f_star f⟩
  have hne : ∀ S : Fin n → X, (pacError P f_star '' consistentSubclass ℱ f_star S).Nonempty :=
    fun S ↦ ⟨pacError P f_star f_star, f_star, target_mem_consistentSubclass hf S, rfl⟩
  have hgood_eq : {S : Fin n → X |
      sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤ B} =
      ⋂ f ∈ ℱ, {S : Fin n → X | (∀ i : Fin n, f (S i) = f_star (S i)) →
        pacError P f_star f ≤ B} := by
    ext S
    rw [Set.mem_ofPred_eq, csSup_le_iff (hbdd S) (hne S)]
    simp only [Set.mem_image, mem_consistentSubclass_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h f hf' hcons
      exact h (pacError P f_star f) ⟨f, ⟨hf', hcons⟩, rfl⟩
    · rintro h _ ⟨f, ⟨hf', hcons⟩, rfl⟩
      exact h f hf' hcons
  have hgood_meas : MeasurableSet {S : Fin n → X |
      sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤ B} := by
    rw [hgood_eq]
    refine MeasurableSet.biInter hcount fun f hf' ↦ ?_
    by_cases hle : pacError P f_star f ≤ B
    · convert MeasurableSet.univ using 1; ext S; simp [hle]
    · have heq : {S : Fin n → X | (∀ i : Fin n, f (S i) = f_star (S i)) →
          pacError P f_star f ≤ B} =
          (⋂ i : Fin n, (fun S : Fin n → X ↦ S i) ⁻¹' {x : X | f x = f_star x})ᶜ := by
        ext S; simp [hle]
      rw [heq]
      refine (MeasurableSet.iInter fun i ↦ ?_).compl
      have hset : MeasurableSet {x : X | f x = f_star x} := by
        change MeasurableSet ((fun x : X ↦ (f x, f_star x)) ⁻¹' {q : Bool × Bool | q.1 = q.2})
        exact ((hmeas f hf').prodMk (hmeas f_star hf)) MeasurableSet.of_discrete
      exact hset.preimage (measurable_pi_apply i)
  refine ⟨hgood_meas, ?_⟩
  ext S
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, csSup_le_iff (hbdd S) (hne S)]
  push Not
  simp only [Set.mem_image, mem_consistentSubclass_iff, mem_toSetFamily_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨f, ⟨hf', hcons⟩, rfl⟩, hgt⟩
    refine ⟨symmDiff (toTrueSet f) (toTrueSet f_star), ⟨toTrueSet f, ⟨f, hf', rfl⟩, rfl⟩,
      fun i hmem ↦ ?_, ?_⟩
    · rw [symmDiff_toTrueSet_eq, Set.mem_ofPred_eq] at hmem
      exact hmem (hcons i)
    · rwa [← pacError_eq_measureReal_symmDiff]
  · rintro ⟨_, ⟨_, ⟨f, hf', rfl⟩, rfl⟩, hdisj, hgt⟩
    refine ⟨pacError P f_star f, ⟨f, ⟨hf', fun i ↦ ?_⟩, rfl⟩, ?_⟩
    · by_contra hne_i
      exact hdisj i (by rwa [symmDiff_toTrueSet_eq])
    · rwa [pacError_eq_measureReal_symmDiff]

/-- **Countable-Class Realizable Uniform Convergence (`logb 2` form)**:
for a countable measurable binary function class $\mathcal{F}$ with `HasVCDimFunLe ℱ d`,
$1 \le d \le 2 n$, $f^\star \in \mathcal{F}$, and $\delta \in (0, 1/2]$, with probability at least
$1 - \delta$ over $S \sim P^n$,
$$\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f) \le
  \frac{2}{n}\left(d \log_2\frac{2 e n}{d} + \log_2\frac{2}{\delta}\right).$$ -/
theorem uniform_convergence_consistentSubclass_blumer (P : Measure X) [IsProbabilityMeasure P]
    {ℱ : Set (X → Bool)} (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 * n) (hvc : HasVCDimFunLe ℱ d)
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ (iidSampleMeasure P n).real {S : Fin n → X |
      sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤
        2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n} := by
  obtain ⟨hgood_meas, hcompl⟩ := measurableSet_sSup_consistentSubclass_le P hcount hmeas hf n
    (2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n)
  have hgt : (iidSampleMeasure P n).real
      {S : Fin n → X | ∃ D ∈ (fun C ↦ symmDiff C (toTrueSet f_star)) '' toSetFamily ℱ,
        (∀ i : Fin n, S i ∉ D) ∧
          2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n <
            P.real D} ≤ δ := by
    rw [iidSampleMeasure_def]
    refine (hvc.hasVCDimLe_mistakeFamily f_star).measureReal_exists_consistent_error_gt_blumer
      P hd hdn ((hcount.image toTrueSet).image _) ?_ hδ0 hδ1
    rintro _ ⟨_, ⟨f, hf', rfl⟩, rfl⟩
    exact (measurableSet_toTrueSet (hmeas f hf')).symmDiff
      (measurableSet_toTrueSet (hmeas f_star hf))
  rw [← hcompl, probReal_compl_eq_one_sub hgood_meas] at hgt
  linarith

/-- **Countable-Class Realizable Uniform Convergence (`truncLog` form)**:
for a countable measurable binary function class $\mathcal{F}$ with `HasVCDimFunLe ℱ d`, all
$d \in \mathbb{N}$, $n \ge 1$, $f^\star \in \mathcal{F}$, and $\delta \in (0, 1/2]$, with
probability at least $1 - \delta$ over $S \sim P^n$,
$$\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f) \le
  4 \max\!\left(\frac{d\,\mathrm{truncLog}(2 e n / d)}{n},\,
  \frac{\mathrm{truncLog}(2 / \delta)}{n}\right).$$ -/
theorem uniform_convergence_consistentSubclass_truncLog (P : Measure X) [IsProbabilityMeasure P]
    {ℱ : Set (X → Bool)} (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {d n : ℕ} (hn : 1 ≤ n) (hvc : HasVCDimFunLe ℱ d)
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ (iidSampleMeasure P n).real {S : Fin n → X |
      sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤
        4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n)} := by
  obtain ⟨hgood_meas, hcompl⟩ := measurableSet_sSup_consistentSubclass_le P hcount hmeas hf n
    (4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n))
  have hgt : (iidSampleMeasure P n).real
      {S : Fin n → X | ∃ D ∈ (fun C ↦ symmDiff C (toTrueSet f_star)) '' toSetFamily ℱ,
        (∀ i : Fin n, S i ∉ D) ∧
          4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n) <
            P.real D} ≤ δ := by
    rw [iidSampleMeasure_def]
    refine (hvc.hasVCDimLe_mistakeFamily f_star).measureReal_exists_consistent_error_gt_truncLog
      P hn ((hcount.image toTrueSet).image _) ?_ hδ0 hδ1
    rintro _ ⟨_, ⟨f, hf', rfl⟩, rfl⟩
    exact (measurableSet_toTrueSet (hmeas f hf')).symmDiff
      (measurableSet_toTrueSet (hmeas f_star hf))
  rw [← hcompl, probReal_compl_eq_one_sub hgood_meas] at hgt
  linarith

end LearnersAndUniformConvergence

end Papers.arxiv_2403_08831
