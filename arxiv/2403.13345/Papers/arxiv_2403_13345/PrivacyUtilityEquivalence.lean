module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Approximation of Secrecy Capacity",
   arXiv:2403.13345 (v1), https://arxiv.org/abs/2403.13345v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13345.ProblemFormulation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markov Time-Reversal and Privacy-Utility Tradeoff Equivalence

Markov chain time-reversal symmetry $U \to X \to (Y, Z) \iff (Y, Z) \to X \to U$, joint
distributions for the wiretap and privacy-utility tradeoff (PUT) models, Bayes' inversion bijection,
and exact optimal-value equivalence between rate-and-leakage constrained wiretap encoding and PUT
for `arXiv:2403.13345v1` (*Local Approximation of Secrecy Capacity*).

## Main declarations

- `Papers.arxiv_2403_13345.IsMarkovChainPMF`,
  `Papers.arxiv_2403_13345.isMarkovChainPMF_reverse_iff`.
- `Papers.arxiv_2403_13345.wiretapJointPMF`,
  `Papers.arxiv_2403_13345.isMarkovChainPMF_wiretapJointPMF`,
  `Papers.arxiv_2403_13345.putJointPMF`,
  `Papers.arxiv_2403_13345.isMarkovChainPMF_putJointPMF`,
  `Papers.arxiv_2403_13345.putJointPMF_eq_map_wiretapJointPMF`.
- `Papers.arxiv_2403_13345.pmfJointMutualInfo`, `Papers.arxiv_2403_13345.putPairJointPMF`,
  `Papers.arxiv_2403_13345.IsPUTFeasible`, `Papers.arxiv_2403_13345.putObjective`,
  `Papers.arxiv_2403_13345.putCapacity`.
- `Papers.arxiv_2403_13345.isWiretapEncodingFeasible_iff_isPUTFeasible`,
  `Papers.arxiv_2403_13345.wiretapPUTEquiv`,
  `Papers.arxiv_2403_13345.wiretapEncodingCapacity_eq_putCapacity`.

## Source correspondence

In `manath_LIC.tex` (`arXiv:2403.13345v1`, Section III, line 566):
- Markov property reversal $(Y, S) \to X \to U$ with $S = Z$ and PUT equivalence to
  .

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_13345

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Markov chain time-reversal and privacy-utility tradeoff equivalence -/
section MarkovPUT

private lemma pmf_map_equiv_apply {α β : Type*} (ρ : PMF α) (e : α ≃ β) (b : β) :
    (ρ.map e) b = ρ (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)] <;>
    [simp; (intro a hne; simp [show b ≠ e a from fun h ↦ hne (e.eq_symm_apply.mpr h.symm)])]

private lemma map_bind_bind_const {α β γ δ η : Type*} (p : PMF α) (W₁ : α → PMF β)
    (W₂ : α → β → PMF γ) (f : α → β → γ → δ) (g : δ → η) (k : α → β → η)
    (hk : ∀ a b c, g (f a b c) = k a b) :
    (p.bind fun a ↦ (W₁ a).bind fun b ↦ (W₂ a b).map (f a b)).map g =
      p.bind fun a ↦ (W₁ a).map (k a) := by
  simp_rw [PMF.map_bind, PMF.map_comp,
    show ∀ a b, g ∘ f a b = Function.const γ (k a b) from fun a b ↦ funext (hk a b),
    PMF.map_const]
  rfl

private lemma map_bind_bind_eq {α β γ δ η : Type*} (p : PMF α) (W₁ : α → PMF β)
    (W₂ : α → β → PMF γ) (f : α → β → γ → δ) (g : δ → η) (k : α → β → γ → η)
    (hk : ∀ a b c, g (f a b c) = k a b c) :
    (p.bind fun a ↦ (W₁ a).bind fun b ↦ (W₂ a b).map (f a b)).map g =
      p.bind fun a ↦ (W₁ a).bind fun b ↦ (W₂ a b).map (k a b) := by
  simp_rw [PMF.map_bind, PMF.map_comp,
    show ∀ a b, g ∘ f a b = k a b from fun a b ↦ funext (hk a b)]

private lemma bind_bind_map_apply {α β γ δ : Type*} (p : PMF α) (W₁ : α → PMF β)
    (W₂ : α → β → PMF γ) (f : α → β → γ → δ)
    (hinj : ∀ {x x' y y' z z'}, f x y z = f x' y' z' → x = x' ∧ y = y' ∧ z = z')
    (a : α) (b : β) (c : γ) :
    (p.bind fun x ↦ (W₁ x).bind fun y ↦ (W₂ x y).map (f x y)) (f a b c) =
      p a * W₁ a b * W₂ a b c := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.bind_apply, tsum_eq_single b]
    · rw [PMF.map_apply, tsum_eq_single c] <;> [simp [mul_assoc];
        (intro c' hc'; simp [show f a b c ≠ f a b c' from fun e ↦ hc' (hinj e).2.2.symm])]
    · intro b' hb'; simp [PMF.map_apply, show ∀ c', f a b c ≠ f a b' c' from
        fun _ e ↦ hb' (hinj e).2.1.symm]
  · intro a' ha'; simp [PMF.bind_apply, PMF.map_apply, show ∀ b' c', f a b c ≠ f a' b' c' from
      fun _ _ e ↦ ha' (hinj e).1.symm]

/-- Three-variable Markov chain condition `A → B → C` on `ρ : PMF (A × B × C)`. -/
def IsMarkovChainPMF {A B C : Type*} (ρ : PMF (A × B × C)) : Prop :=
  ∀ a b c, ρ (a, b, c) * (ρ.map fun t ↦ t.2.1) b =
    (ρ.map fun t ↦ (t.1, t.2.1)) (a, b) * (ρ.map fun t ↦ (t.2.1, t.2.2)) (b, c)
/-- Definitional characterization of `IsMarkovChainPMF`. -/
theorem isMarkovChainPMF_def {A B C : Type*} (ρ : PMF (A × B × C)) :
    IsMarkovChainPMF ρ ↔ ∀ a b c, ρ (a, b, c) * (ρ.map fun t ↦ t.2.1) b =
      (ρ.map fun t ↦ (t.1, t.2.1)) (a, b) * (ρ.map fun t ↦ (t.2.1, t.2.2)) (b, c) := by rfl

/-- **Markov time-reversal symmetry**: `A → B → C` is Markov iff `C → B → A` is Markov. -/
theorem isMarkovChainPMF_reverse_iff {A B C : Type*} (ρ : PMF (A × B × C)) :
    IsMarkovChainPMF (ρ.map fun ⟨a, b, c⟩ ↦ (c, b, a)) ↔ IsMarkovChainPMF ρ := by
  let rev : A × B × C ≃ C × B × A :=
    ⟨fun ⟨a, b, c⟩ ↦ (c, b, a), fun ⟨c, b, a⟩ ↦ (a, b, c), fun _ ↦ rfl, fun _ ↦ rfl⟩
  change IsMarkovChainPMF (ρ.map rev) ↔ IsMarkovChainPMF ρ
  have hm (b) : ((ρ.map rev).map fun t ↦ t.2.1) b = (ρ.map fun t ↦ t.2.1) b := by
    rw [PMF.map_comp]; rfl
  have hl (c b) : ((ρ.map rev).map fun t ↦ (t.1, t.2.1)) (c, b) =
      (ρ.map fun t ↦ (t.2.1, t.2.2)) (b, c) := by
    rw [PMF.map_comp, show ((fun t : C × B × A ↦ (t.1, t.2.1)) ∘ rev) = ⇑(Equiv.prodComm B C) ∘
      (fun t : A × B × C ↦ (t.2.1, t.2.2)) from rfl, ← PMF.map_comp, pmf_map_equiv_apply]; rfl
  have hr (b a) : ((ρ.map rev).map fun t ↦ (t.2.1, t.2.2)) (b, a) =
      (ρ.map fun t ↦ (t.1, t.2.1)) (a, b) := by
    rw [PMF.map_comp, show ((fun t : C × B × A ↦ (t.2.1, t.2.2)) ∘ rev) = ⇑(Equiv.prodComm A B) ∘
      (fun t : A × B × C ↦ (t.1, t.2.1)) from rfl, ← PMF.map_comp, pmf_map_equiv_apply]; rfl
  refine ⟨fun h a b c ↦ ?_, fun h c b a ↦ ?_⟩
  · have h' := h c b a; rw [pmf_map_equiv_apply, hm, hl, hr] at h'; exact h'.trans (mul_comm _ _)
  · rw [pmf_map_equiv_apply, hm, hl, hr]; exact (h a b c).trans (mul_comm _ _)

/-- Joint wiretap distribution `U → X → (Y, Z)`. -/
def wiretapJointPMF {U X Y Z : Type*} (pU : PMF U) (W_UX : DiscreteChannel U X)
    (W_YZ : DiscreteChannel X (Y × Z)) : PMF (U × X × (Y × Z)) :=
  pU.bind fun u ↦ (W_UX u).bind fun x ↦ (W_YZ x).map fun yz ↦ (u, x, yz)
/-- Pointwise evaluation of `wiretapJointPMF`. -/
@[simp, grind =] theorem wiretapJointPMF_apply {U X Y Z : Type*} (pU : PMF U)
    (W_UX : DiscreteChannel U X) (W_YZ : DiscreteChannel X (Y × Z)) (u : U) (x : X) (yz : Y × Z) :
    wiretapJointPMF pU W_UX W_YZ (u, x, yz) = pU u * W_UX u x * W_YZ x yz :=
  bind_bind_map_apply pU W_UX (fun _ x ↦ W_YZ x) (fun u x yz ↦ (u, x, yz))
    (fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩) u x yz
/-- The joint wiretap distribution `wiretapJointPMF pU W_UX W_YZ` satisfies `IsMarkovChainPMF`. -/
theorem isMarkovChainPMF_wiretapJointPMF {U X Y Z : Type*} (pU : PMF U)
    (W_UX : DiscreteChannel U X) (W_YZ : DiscreteChannel X (Y × Z)) :
    IsMarkovChainPMF (wiretapJointPMF pU W_UX W_YZ) := by
  have hm : (wiretapJointPMF pU W_UX W_YZ).map (fun t ↦ t.2.1) = channelOutputPMF pU W_UX := by
    rw [wiretapJointPMF, map_bind_bind_const _ _ _ _ _ (fun _ x ↦ x) fun _ _ _ ↦ rfl,
      channelOutputPMF_def]
    congr 1; funext a; exact PMF.map_id (W_UX a)
  have hl : (wiretapJointPMF pU W_UX W_YZ).map (fun t ↦ (t.1, t.2.1)) =
      channelJointPMF pU W_UX := by
    rw [wiretapJointPMF, map_bind_bind_const _ _ _ _ _ Prod.mk fun _ _ _ ↦ rfl, channelJointPMF_def]
  have hr : (wiretapJointPMF pU W_UX W_YZ).map (fun t ↦ (t.2.1, t.2.2)) =
      channelJointPMF (channelOutputPMF pU W_UX) W_YZ := by
    rw [wiretapJointPMF, map_bind_bind_eq _ _ _ _ _ (fun _ x yz ↦ (x, yz)) fun _ _ _ ↦ rfl,
      channelJointPMF_def, channelOutputPMF_def, PMF.bind_bind]
  intro u x yz; rw [wiretapJointPMF_apply, hm, hl, hr, channelJointPMF_apply, channelJointPMF_apply]
  ring

/-- Joint PUT distribution `(Y, S) → X → U` (with `S = Z`). -/
def putJointPMF {U X Y Z : Type*} (pX : PMF X) (W_YS : DiscreteChannel X (Y × Z))
    (W_XU : DiscreteChannel X U) : PMF ((Y × Z) × X × U) :=
  pX.bind fun x ↦ (W_YS x).bind fun yz ↦ (W_XU x).map fun u ↦ (yz, x, u)
/-- Pointwise evaluation of `putJointPMF`. -/
@[simp, grind =] theorem putJointPMF_apply {U X Y Z : Type*} (pX : PMF X)
    (W_YS : DiscreteChannel X (Y × Z)) (W_XU : DiscreteChannel X U) (yz : Y × Z) (x : X) (u : U) :
    putJointPMF pX W_YS W_XU (yz, x, u) = pX x * W_YS x yz * W_XU x u :=
  bind_bind_map_apply pX (fun x ↦ W_YS x) (fun x _ ↦ W_XU x) (fun x yz u ↦ (yz, x, u))
    (fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩) x yz u
/-- The joint PUT distribution `putJointPMF pX W_YS W_XU` satisfies `IsMarkovChainPMF`. -/
theorem isMarkovChainPMF_putJointPMF {U X Y Z : Type*} (pX : PMF X)
    (W_YS : DiscreteChannel X (Y × Z)) (W_XU : DiscreteChannel X U) :
    IsMarkovChainPMF (putJointPMF pX W_YS W_XU) := by
  have hm : (putJointPMF pX W_YS W_XU).map (fun t ↦ t.2.1) = pX := by
    rw [putJointPMF, map_bind_bind_const _ _ _ _ _ (fun x _ ↦ x) fun _ _ _ ↦ rfl]
    have hmap : ∀ a : X, (W_YS a).map (fun _ : Y × Z ↦ a) = PMF.pure a :=
      fun a ↦ PMF.map_const (W_YS a) a
    simp_rw [hmap]
    exact PMF.bind_pure pX
  have hl : (putJointPMF pX W_YS W_XU).map (fun t ↦ (t.1, t.2.1)) =
      (channelJointPMF pX W_YS).map (Equiv.prodComm X (Y × Z)) := by
    rw [putJointPMF, map_bind_bind_const _ _ _ _ _ (fun x yz ↦ (yz, x)) fun _ _ _ ↦ rfl,
      channelJointPMF_def, PMF.map_bind]; simp_rw [PMF.map_comp]; rfl
  have hr : (putJointPMF pX W_YS W_XU).map (fun t ↦ (t.2.1, t.2.2)) = channelJointPMF pX W_XU := by
    rw [putJointPMF, map_bind_bind_eq _ _ _ _ _ (fun x _ u ↦ (x, u)) fun _ _ _ ↦ rfl]
    simp_rw [PMF.bind_const, channelJointPMF_def]
  intro yz x u; rw [putJointPMF_apply, hm, hl, hr, pmf_map_equiv_apply,
    show (Equiv.prodComm X (Y × Z)).symm (yz, x) = (x, yz) from rfl,
    channelJointPMF_apply, channelJointPMF_apply]; ring

/-- Time-reversal identity between `putJointPMF` and `wiretapJointPMF` under Bayes' rule. -/
theorem putJointPMF_eq_map_wiretapJointPMF {U X Y Z : Type*} {pU : PMF U}
    {W_UX : DiscreteChannel U X} {pX : PMF X} {W_XU : DiscreteChannel X U}
    (hbayes : ∀ u x, pU u * W_UX u x = pX x * W_XU x u) (W_YZ : DiscreteChannel X (Y × Z)) :
    putJointPMF pX W_YZ W_XU =
      (wiretapJointPMF pU W_UX W_YZ).map fun ⟨u, x, yz⟩ ↦ (yz, x, u) := by
  let rev : U × X × (Y × Z) ≃ (Y × Z) × X × U :=
    ⟨fun ⟨u, x, yz⟩ ↦ (yz, x, u), fun ⟨yz, x, u⟩ ↦ (u, x, yz), fun _ ↦ rfl, fun _ ↦ rfl⟩
  ext ⟨yz, x, u⟩
  change putJointPMF pX W_YZ W_XU (yz, x, u) = ((wiretapJointPMF pU W_UX W_YZ).map rev) (yz, x, u)
  rw [pmf_map_equiv_apply, show rev.symm (yz, x, u) = (u, x, yz) from rfl, putJointPMF_apply,
    wiretapJointPMF_apply, hbayes u x]; ring

/-- Natural-logarithm mutual information $I(A; B) = H(A) + H(B) - H(A, B)$ on finite alphabets. -/
def pmfJointMutualInfo {A B : Type*} [Fintype A] [Fintype B] (ρ : PMF (A × B)) : ℝ :=
  pmfShannonEntropyReal (ρ.map Prod.fst) + pmfShannonEntropyReal (ρ.map Prod.snd) -
    pmfShannonEntropyReal ρ
/-- Definitional unfolding of `pmfJointMutualInfo`. -/
lemma pmfJointMutualInfo_def {A B : Type*} [Fintype A] [Fintype B] (ρ : PMF (A × B)) :
    pmfJointMutualInfo ρ = pmfShannonEntropyReal (ρ.map Prod.fst) +
      pmfShannonEntropyReal (ρ.map Prod.snd) - pmfShannonEntropyReal ρ := by rfl

/-- Bridge from `pmfJointMutualInfo ρ` to `(mutualInfo ρ.toMeasure).toReal`. -/
theorem pmfJointMutualInfo_eq_toReal_mutualInfo {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    [MeasurableSingletonClass B] (ρ : PMF (A × B)) :
    pmfJointMutualInfo ρ = (mutualInfo ρ.toMeasure).toReal := by
  rw [pmfJointMutualInfo_def, toReal_mutualInfo_eq, Measure.fst,
    PMF.toMeasure_map _ _ measurable_fst, Measure.snd, PMF.toMeasure_map _ _ measurable_snd,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]

/-- Nonnegativity of `pmfJointMutualInfo`. -/
theorem pmfJointMutualInfo_nonneg {A B : Type*} [Fintype A] [Fintype B] (ρ : PMF (A × B)) :
    0 ≤ pmfJointMutualInfo ρ := by
  let _ : MeasurableSpace A := ⊤; let _ : MeasurableSpace B := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass B := ⟨fun _ ↦ trivial⟩
  rw [pmfJointMutualInfo_eq_toReal_mutualInfo]; exact ENNReal.toReal_nonneg

/-- Coordinate-swap symmetry of `pmfJointMutualInfo`, deduced from `mutualInfo_swap`. -/
theorem pmfJointMutualInfo_swap {A B : Type*} [Fintype A] [Fintype B] (ρ : PMF (A × B)) :
    pmfJointMutualInfo (ρ.map Prod.swap) = pmfJointMutualInfo ρ := by
  let _ : MeasurableSpace A := ⊤; let _ : MeasurableSpace B := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass B := ⟨fun _ ↦ trivial⟩
  rw [pmfJointMutualInfo_eq_toReal_mutualInfo, pmfJointMutualInfo_eq_toReal_mutualInfo,
    ← PMF.toMeasure_map _ _ measurable_swap, mutualInfo_swap]

/-- `pmfJointMutualInfo` of `channelJointPMF p W` equals `channelMutualInfoNat p W`. -/
@[simp, grind =] theorem pmfJointMutualInfo_channelJointPMF {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    pmfJointMutualInfo (channelJointPMF p W) = channelMutualInfoNat p W := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfJointMutualInfo_eq_toReal_mutualInfo,
    toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat]

/-- Induced marginal joint PMF on `A × U` in the privacy-utility tradeoff model. -/
def putPairJointPMF {U X A : Type*} (pX : PMF X) (W : DiscreteChannel X A)
    (W_XU : DiscreteChannel X U) : PMF (A × U) :=
  pX.bind fun x ↦ (W x).bind fun a ↦ (W_XU x).map fun u ↦ (a, u)
/-- Marginal projections of `putJointPMF` onto `Y × U` and `Z × U` recover `putPairJointPMF`. -/
theorem map_putJointPMF_pair {U X Y Z : Type*} (pX : PMF X) {W_YS : DiscreteChannel X (Y × Z)}
    {Wm : DiscreteChannel X Y} {We : DiscreteChannel X Z} (hWm : ∀ x, (W_YS x).map Prod.fst = Wm x)
    (hWe : ∀ x, (W_YS x).map Prod.snd = We x) (W_XU : DiscreteChannel X U) :
    (putJointPMF pX W_YS W_XU).map (fun t ↦ (t.1.1, t.2.2)) = putPairJointPMF pX Wm W_XU ∧
      (putJointPMF pX W_YS W_XU).map (fun t ↦ (t.1.2, t.2.2)) = putPairJointPMF pX We W_XU := by
  refine ⟨?_, ?_⟩ <;> (
    rw [putJointPMF, putPairJointPMF]
    first
    | (rw [map_bind_bind_eq _ _ _ _ _ (fun _ yz u ↦ (yz.1, u)) fun _ _ _ ↦ rfl]
       congr 1; funext x; rw [← hWm x, PMF.bind_map]; rfl)
    | (rw [map_bind_bind_eq _ _ _ _ _ (fun _ yz u ↦ (yz.2, u)) fun _ _ _ ↦ rfl]
       congr 1; funext x; rw [← hWe x, PMF.bind_map]; rfl))

/-- Feasible privacy mechanisms `W_XU` for PUT: `I(X; U) ≤ R` and `I(Z; U) ≤ Θ`. -/
def IsPUTFeasible {U X Z : Type*} [Fintype U] [Fintype X] [Fintype Z] (pX : PMF X)
    (We : DiscreteChannel X Z) (R Θ : ℝ) (W_XU : DiscreteChannel X U) : Prop :=
  channelMutualInfoNat pX W_XU ≤ R ∧ pmfJointMutualInfo (putPairJointPMF pX We W_XU) ≤ Θ
/-- Definitional characterization of `IsPUTFeasible`. -/
theorem isPUTFeasible_def {U X Z : Type*} [Fintype U] [Fintype X] [Fintype Z] (pX : PMF X)
    (We : DiscreteChannel X Z) (R Θ : ℝ) (W_XU : DiscreteChannel X U) :
    IsPUTFeasible pX We R Θ W_XU ↔
      channelMutualInfoNat pX W_XU ≤ R ∧ pmfJointMutualInfo (putPairJointPMF pX We W_XU) ≤ Θ := by
  rfl
/-- Objective $I(Y; U)$ of the privacy-utility tradeoff maximization problem. -/
def putObjective {U X Y : Type*} [Fintype U] [Fintype Y] (pX : PMF X)
    (Wm : DiscreteChannel X Y) (W_XU : DiscreteChannel X U) : ℝ :=
  pmfJointMutualInfo (putPairJointPMF pX Wm W_XU)
/-- Definitional unfolding of `putObjective`. -/
lemma putObjective_def {U X Y : Type*} [Fintype U] [Fintype Y] (pX : PMF X)
    (Wm : DiscreteChannel X Y) (W_XU : DiscreteChannel X U) :
    putObjective pX Wm W_XU = pmfJointMutualInfo (putPairJointPMF pX Wm W_XU) := by rfl
/-- Optimal value of the privacy-utility tradeoff problem over `DiscreteChannel X U`. -/
def putCapacity (U : Type*) {X Y Z : Type*} [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) (R Θ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ W_XU : DiscreteChannel X U,
    IsPUTFeasible pX We R Θ W_XU ∧ r = putObjective pX Wm W_XU}
/-- Definitional unfolding of `putCapacity`. -/
lemma putCapacity_def (U : Type*) {X Y Z : Type*} [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) (R Θ : ℝ) :
    putCapacity U pX Wm We R Θ = sSup {r : ℝ | ∃ W_XU : DiscreteChannel X U,
      IsPUTFeasible pX We R Θ W_XU ∧ r = putObjective pX Wm W_XU} := by rfl

private lemma channelOutputPMF_eq_of_bayes {A B : Type*} {p : PMF A} {q : PMF B}
    {W₁ : DiscreteChannel A B} {W₂ : DiscreteChannel B A}
    (hb : ∀ a b, p a * W₁ a b = q b * W₂ b a) : channelOutputPMF p W₁ = q := by
  ext b; rw [channelOutputPMF_def, PMF.bind_apply]
  simp_rw [hb, ENNReal.tsum_mul_left, (W₂ b).tsum_coe, mul_one]

private def bayesRev {U X : Type*} [Fintype U] {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (pU : PMF U) (W_UX : DiscreteChannel U X) (hmarg : channelOutputPMF pU W_UX = pX) :
    DiscreteChannel X U := fun x ↦ PMF.ofFintype (fun u ↦ pU u * W_UX u x / pX x) (by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← channelOutputPMF_apply_fintype, hmarg]
  exact ENNReal.mul_inv_cancel (isStrictlyPositivePMF_iff.mp hpX x) (pX.apply_ne_top x))
private lemma mul_bayesRev {U X : Type*} [Fintype U] {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (pU : PMF U) (W_UX : DiscreteChannel U X) (hmarg : channelOutputPMF pU W_UX = pX) (x : X)
    (u : U) : pX x * bayesRev hpX pU W_UX hmarg x u = pU u * W_UX u x :=
  ENNReal.mul_div_cancel (isStrictlyPositivePMF_iff.mp hpX x) (pX.apply_ne_top x)

private def putFwd {U X : Type*} [Fintype X] (pX : PMF X) (W_XU : DiscreteChannel X U) :
    DiscreteChannel U X := fun u ↦ by
  classical
  exact if h : channelOutputPMF pX W_XU u = 0 then pX
    else PMF.ofFintype (fun x ↦ pX x * W_XU x u / channelOutputPMF pX W_XU u) (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← channelOutputPMF_apply_fintype]
      exact ENNReal.mul_inv_cancel h ((channelOutputPMF pX W_XU).apply_ne_top u))
private lemma mul_putFwd {U X : Type*} [Fintype X] (pX : PMF X) (W_XU : DiscreteChannel X U)
    (u : U) (x : X) : channelOutputPMF pX W_XU u * putFwd pX W_XU u x = pX x * W_XU x u := by
  classical
  by_cases h : channelOutputPMF pX W_XU u = 0
  · have hsum := h; rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at hsum
    rw [h, zero_mul, (hsum x (Finset.mem_univ x)).symm]
  · rw [show putFwd pX W_XU u = _ from dite_eq_right h, PMF.ofFintype_apply]
    exact ENNReal.mul_div_cancel h ((channelOutputPMF pX W_XU).apply_ne_top u)

private lemma pmfJointMutualInfo_putPairJointPMF_eq {U X A : Type*} [Fintype U]
    [Fintype A] {pX : PMF X} {pU : PMF U} {W_UX : DiscreteChannel U X}
    {W_XU : DiscreteChannel X U} (hbayes : ∀ u x, pU u * W_UX u x = pX x * W_XU x u)
    (W : DiscreteChannel X A) :
    pmfJointMutualInfo (putPairJointPMF pX W W_XU) =
      channelMutualInfoNat pU (channelComp W_UX W) := by
  classical
  have hsw : putPairJointPMF pX W W_XU =
      (channelJointPMF pU (channelComp W_UX W)).map Prod.swap := by
    ext ⟨a, u⟩; change putPairJointPMF pX W W_XU (a, u) =
      ((channelJointPMF pU (channelComp W_UX W)).map (Equiv.prodComm U A)) (a, u)
    rw [pmf_map_equiv_apply, show (Equiv.prodComm U A).symm (a, u) = (u, a) from rfl,
      putPairJointPMF, PMF.bind_apply, channelJointPMF_apply, channelComp_apply, PMF.bind_apply,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_; rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single u] <;> [simp [← mul_assoc, hbayes u x];
        (intro u' hu'; simp [hu'.symm])]
      ring
    · intro a' ha'; simp [PMF.map_apply, ha'.symm]
  rw [hsw, pmfJointMutualInfo_swap, pmfJointMutualInfo_channelJointPMF]

/-- Pointwise equivalence of wiretap and PUT feasibility and objectives under Bayes' rule. -/
theorem isWiretapEncodingFeasible_iff_isPUTFeasible {U X Y Z : Type*} [Fintype U] [Fintype X]
    [Fintype Y] [Fintype Z] {pX : PMF X} (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z)
    (R Θ : ℝ) {pU : PMF U} {W_UX : DiscreteChannel U X} {W_XU : DiscreteChannel X U}
    (hmarg : channelOutputPMF pU W_UX = pX) (hbayes : ∀ u x, pU u * W_UX u x = pX x * W_XU x u) :
    (IsWiretapEncodingFeasible pX We R Θ pU W_UX ↔ IsPUTFeasible pX We R Θ W_XU) ∧
      wiretapEncodingObjective Wm pU W_UX = putObjective pX Wm W_XU := by
  have hux : channelMutualInfoNat pX W_XU = channelMutualInfoNat pU W_UX := by
    have hsw : channelJointPMF pX W_XU = (channelJointPMF pU W_UX).map Prod.swap := by
      ext ⟨x, u⟩; change channelJointPMF pX W_XU (x, u) =
        ((channelJointPMF pU W_UX).map (Equiv.prodComm U X)) (x, u)
      rw [pmf_map_equiv_apply, show (Equiv.prodComm U X).symm (x, u) = (u, x) from rfl,
        channelJointPMF_apply, channelJointPMF_apply, hbayes u x]
    rw [← pmfJointMutualInfo_channelJointPMF, ← pmfJointMutualInfo_channelJointPMF, hsw,
      pmfJointMutualInfo_swap]
  exact ⟨by rw [isWiretapEncodingFeasible_def, isPUTFeasible_def, hux,
      pmfJointMutualInfo_putPairJointPMF_eq hbayes We]; simp [hmarg],
    by rw [wiretapEncodingObjective_def, putObjective_def,
      pmfJointMutualInfo_putPairJointPMF_eq hbayes Wm]⟩

/-- Exact bijection between canonical wiretap encodings `(pU, W_UX)` with marginal `pX` and
privacy mechanisms `W_XU : DiscreteChannel X U` when `IsStrictlyPositivePMF pX`. -/
def wiretapPUTEquiv {U X : Type*} [Fintype U] [Fintype X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) :
    {pair : PMF U × DiscreteChannel U X //
      channelOutputPMF pair.1 pair.2 = pX ∧ (∀ u, pair.1 u = 0 → pair.2 u = pX)} ≃
      DiscreteChannel X U where
  toFun pair := bayesRev hpX pair.1.1 pair.1.2 pair.2.1
  invFun W_XU := ⟨(channelOutputPMF pX W_XU, putFwd pX W_XU),
    channelOutputPMF_eq_of_bayes (mul_putFwd pX W_XU),
    fun _ hu ↦ by classical exact dite_eq_left hu⟩
  left_inv pair := by
    classical
    rcases pair with ⟨⟨pU, W_UX⟩, hmarg, hzero⟩
    have hout : channelOutputPMF pX (bayesRev hpX pU W_UX hmarg) = pU :=
      channelOutputPMF_eq_of_bayes (mul_bayesRev hpX pU W_UX hmarg)
    refine Subtype.ext (Prod.ext hout ?_)
    ext u x; change putFwd pX (bayesRev hpX pU W_UX hmarg) u x = W_UX u x
    by_cases hu : pU u = 0
    · have hu' : channelOutputPMF pX (bayesRev hpX pU W_UX hmarg) u = 0 := by rwa [hout]
      have hz : W_UX u = pX := hzero u hu
      rw [show putFwd pX _ u = pX from dite_eq_left hu', hz]
    · have h := mul_putFwd pX (bayesRev hpX pU W_UX hmarg) u x; rw [mul_bayesRev, hout] at h
      exact (ENNReal.mul_right_inj hu (pU.apply_ne_top u)).mp h
  right_inv W_XU := by
    ext x u
    exact (ENNReal.mul_right_inj (isStrictlyPositivePMF_iff.mp hpX x) (pX.apply_ne_top x)).mp
      ((mul_bayesRev hpX _ _ (channelOutputPMF_eq_of_bayes (mul_putFwd pX W_XU)) x u).trans
        (mul_putFwd pX W_XU u x))

/-- **Optimal-value equivalence between wiretap encoding and PUT** under
`IsStrictlyPositivePMF pX`. -/
theorem wiretapEncodingCapacity_eq_putCapacity (U : Type*) {X Y Z : Type*} [Fintype U] [Fintype X]
    [Fintype Y] [Fintype Z] {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) (R Θ : ℝ) :
    wiretapEncodingCapacity U pX Wm We R Θ = putCapacity U pX Wm We R Θ := by
  rw [wiretapEncodingCapacity_def, putCapacity_def]; congr 1; ext r; constructor
  · rintro ⟨pU, W_UX, hfeas, rfl⟩
    have hmarg := ((isWiretapEncodingFeasible_def pX We R Θ pU W_UX).mp hfeas).1
    have heq := isWiretapEncodingFeasible_iff_isPUTFeasible Wm We R Θ hmarg
      (fun u x ↦ (mul_bayesRev hpX pU W_UX hmarg x u).symm)
    exact ⟨bayesRev hpX pU W_UX hmarg, heq.1.mp hfeas, heq.2⟩
  · rintro ⟨W_XU, hfeas, rfl⟩
    have heq := isWiretapEncodingFeasible_iff_isPUTFeasible Wm We R Θ
      (channelOutputPMF_eq_of_bayes (mul_putFwd pX W_XU)) (fun u x ↦ mul_putFwd pX W_XU u x)
    exact ⟨channelOutputPMF pX W_XU, putFwd pX W_XU, heq.1.mpr hfeas, heq.2.symm⟩

end MarkovPUT
end Papers.arxiv_2403_13345
end
