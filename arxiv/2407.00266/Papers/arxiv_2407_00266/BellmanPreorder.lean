module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Cialenco, Gabriela Kováčová,
   "Vector-valued robust stochastic control", arXiv:2407.00266 (v1),
   https://arxiv.org/abs/2407.00266, DOI: https://doi.org/10.1137/24m1673930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00266.Setup

/-!
# Dynamic Programming Under a Preorder for `arXiv:2407.00266`

Formalization of Section 3 of Cialenco and Kováčová,
*Vector-valued robust stochastic control* (`arXiv:2407.00266v1`): `AssumVSup` and
`canonicalVsupSel`; `IsPreorderRectangular`; `valueSet`, `oneStepRecSet`, `backwardValueSet`,
and selector
invariance; Weak Bellman; and Strong Bellman.

## Formalization Notes

Conditional-expectation monotonicity `condExpQ_mono_pointedCone` requires `BoundedDensityRatio`
and Borel measurability `MeasurableSet (C : Set E)` on the ordering cone `C`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2407_00266

private lemma nat_backward_ind {α : Type*} (T : ℕ) (P : ℕ → α → Prop)
    (hge : ∀ t, T ≤ t → ∀ s, P t s)
    (hstep : ∀ t, t < T → (∀ s, P (t + 1) s) → ∀ s, P t s) (t : ℕ) (s : α) : P t s := by
  suffices h : ∀ k t s, T - t = k → P t s from h (T - t) t s rfl
  intro k; induction k with
  | zero => intro t s hk; exact hge t (Nat.sub_eq_zero_iff_le.mp hk) s
  | succ k ih => intro t s hk; exact hstep t (by omega) (fun s' ↦ ih (t + 1) s' (by omega)) s

private lemma backward_setRel {Ω State E : Type*} {m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (𝔽 : Filtration ℕ m_amb) (P : Measure[m_amb] Ω)
    (R : ∀ t, Set (lpMeas E ℝ (𝔽 t) 1 P) → Set (lpMeas E ℝ (𝔽 t) 1 P) → Prop)
    (hrefl : ∀ t A, R t A A) (T : ℕ) (A B : ∀ t, (Ω → State) → Set (lpMeas E ℝ (𝔽 t) 1 P))
    (hge : ∀ t, T ≤ t → ∀ S, A t S = B t S)
    (hstep : ∀ t, t < T → (∀ S', R (t + 1) (A (t + 1) S') (B (t + 1) S')) →
      ∀ S, R t (A t S) (B t S)) (t : ℕ) (S : Ω → State) : R t (A t S) (B t S) :=
  nat_backward_ind T (fun s S' ↦ R s (A s S') (B s S'))
    (fun s hs S' ↦ (hge s hs S') ▸ hrefl s _) hstep t S

private lemma stronglyMeasurable_cast {α β : Type*} {m₁ m₂ : MeasurableSpace α}
    [TopologicalSpace β] (hm : m₁ = m₂) {f g : α → β} (hfg : f = g)
    (hf : StronglyMeasurable[m₁] f) : StronglyMeasurable[m₂] g := hm ▸ hfg ▸ hf

private lemma condExpQ_le_condExpQ_vsup
    {Ω E Θ : Type*} {m_amb : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {𝔽 : Filtration ℕ m_amb}
    {P : Measure[m_amb] Ω} [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω}
    (hQ : BoundedDensityRatio P Q) {C : PointedCone ℝ E} (hCm : MeasurableSet (C : Set E))
    {T t : ℕ} (L : lpMeas E ℝ (𝔽 T) 1 P) {V₁ : lpMeas E ℝ (𝔽 (t + 1)) 1 P}
    (hV₁ : V₁ ∈ lpVsupSet (𝔽 (t + 1)) P C (fun θ ↦ condExpQ 𝔽 hQ θ (t + 1) (L : Lp E 1 P)))
    (θ : Θ) : lpConeLe (𝔽 t) P C
      (condExpQ 𝔽 hQ θ t (L : Lp E 1 P)) (condExpQ 𝔽 hQ θ t (V₁ : Lp E 1 P)) := by
  simpa only [condExpQ_tower hQ θ (Nat.le_succ t)] using
    condExpQ_mono_pointedCone hQ C hCm ((mem_lpVsupSet_iff.mp hV₁).1 θ) θ (s := t)

/-! ### Standing Supremum Assumption and Canonical Selector -/

section StandingAssumption
variable {Ω E : Type*} {m_amb : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Standing assumption**: for every `t ≤ T`, every `Θ`-indexed family
in `lpMeas E ℝ (𝔽 t) 1 P` admits at least one ideal-point supremum in `lpVsupSet`. -/
@[expose] def AssumVSup (T : ℕ) (𝔽 : Filtration ℕ m_amb) (P : Measure[m_amb] Ω)
    (C : PointedCone ℝ E) (Θ : Type*) : Prop :=
  ∀ t ≤ T, ∀ X : Θ → lpMeas E ℝ (𝔽 t) 1 P, (lpVsupSet (𝔽 t) P C X).Nonempty

/-- Definitional equality for `AssumVSup`. -/
lemma assumVSup_def (T : ℕ) (𝔽 : Filtration ℕ m_amb) (P : Measure[m_amb] Ω) (C : PointedCone ℝ E)
    (Θ : Type*) : AssumVSup T 𝔽 P C Θ =
      (∀ t ≤ T, ∀ X : Θ → lpMeas E ℝ (𝔽 t) 1 P, (lpVsupSet (𝔽 t) P C X).Nonempty) := by rfl

/-- Characterization of `AssumVSup`. -/
@[simp, grind =]
lemma assumVSup_iff {T : ℕ} {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} {C : PointedCone ℝ E}
    {Θ : Type*} : AssumVSup T 𝔽 P C Θ ↔
      ∀ t ≤ T, ∀ X : Θ → lpMeas E ℝ (𝔽 t) 1 P, (lpVsupSet (𝔽 t) P C X).Nonempty := by rfl

/-- Canonical ideal-point supremum selector extracted from `AssumVSup`, returning `0` past `T`. -/
def canonicalVsupSel {T : ℕ} {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω}
    {C : PointedCone ℝ E} {Θ : Type*} (hAssum : AssumVSup T 𝔽 P C Θ)
    (t : ℕ) (X : Θ → lpMeas E ℝ (𝔽 t) 1 P) : lpMeas E ℝ (𝔽 t) 1 P :=
  if ht : t ≤ T then lpVsup (𝔽 t) P C X (hAssum t ht X) else 0

/-- Definitional formula for `canonicalVsupSel`. -/
lemma canonicalVsupSel_def {T : ℕ} {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω}
    {C : PointedCone ℝ E} {Θ : Type*} (hAssum : AssumVSup T 𝔽 P C Θ) (t : ℕ)
    (X : Θ → lpMeas E ℝ (𝔽 t) 1 P) : canonicalVsupSel hAssum t X =
      if ht : t ≤ T then lpVsup (𝔽 t) P C X (hAssum t ht X) else 0 := by rfl

/-- For every `t ≤ T`, `canonicalVsupSel` yields an ideal-point supremum in `lpVsupSet`. -/
theorem canonicalVsupSel_mem {T : ℕ} {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω}
    {C : PointedCone ℝ E} {Θ : Type*} (hAssum : AssumVSup T 𝔽 P C Θ) : ∀ t ≤ T,
    ∀ X : Θ → lpMeas E ℝ (𝔽 t) 1 P, canonicalVsupSel hAssum t X ∈ lpVsupSet (𝔽 t) P C X :=
  fun t ht X ↦ by simp only [canonicalVsupSel, ht, dite_true]; exact lpVsup_mem _ _ _ _ _
end StandingAssumption

/-! ### Preorder Rectangularity -/

section PreorderRectangularity
variable {Ω E Θ : Type*} {m_amb : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

section RectDef
variable [CompleteSpace E]

/-- **Definition**: Selector-independent `C`-preorder rectangularity of
the model family `Q` along filtration `𝔽`: for every `t < T`, `X ∈ L¹(𝔽 T)`, and any ideal-point
suprema `V₁` at `t + 1`, `V₀` of `𝔼_t^θ[V₁]`, and `W₀` of `𝔼_t^θ[X]`, we have `V₀ ⪯^t W₀`. -/
def IsPreorderRectangular (T : ℕ) (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (C : PointedCone ℝ E) : Prop :=
  ∀ t < T, ∀ X : lpMeas E ℝ (𝔽 T) 1 P,
    ∀ V₁ ∈ lpVsupSet (𝔽 (t + 1)) P C (fun θ ↦ condExpQ 𝔽 hQ θ (t + 1) (X : Lp E 1 P)),
    ∀ V₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (V₁ : Lp E 1 P)),
    ∀ W₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P)),
      lpConeLe (𝔽 t) P C V₀ W₀

/-- Definitional equality for `IsPreorderRectangular`. -/
lemma isPreorderRectangular_def (T : ℕ) (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (C : PointedCone ℝ E) : IsPreorderRectangular T 𝔽 hQ C = (∀ t < T, ∀ X : lpMeas E ℝ (𝔽 T) 1 P,
      ∀ V₁ ∈ lpVsupSet (𝔽 (t + 1)) P C (fun θ ↦ condExpQ 𝔽 hQ θ (t + 1) (X : Lp E 1 P)),
      ∀ V₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (V₁ : Lp E 1 P)),
      ∀ W₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P)),
        lpConeLe (𝔽 t) P C V₀ W₀) := by rfl

/-- Characterization of `IsPreorderRectangular`. -/
@[simp, grind =]
lemma isPreorderRectangular_iff {T : ℕ} {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    {C : PointedCone ℝ E} : IsPreorderRectangular T 𝔽 hQ C ↔ (∀ t < T, ∀ X : lpMeas E ℝ (𝔽 T) 1 P,
      ∀ V₁ ∈ lpVsupSet (𝔽 (t + 1)) P C (fun θ ↦ condExpQ 𝔽 hQ θ (t + 1) (X : Lp E 1 P)),
      ∀ V₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (V₁ : Lp E 1 P)),
      ∀ W₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P)),
        lpConeLe (𝔽 t) P C V₀ W₀) := by rfl

/-- Iterated nested supremum `vsup^t 𝔼_t[vsup^{t+1} 𝔼_{t+1}[... vsup^{T-1} 𝔼_{T-1}[X] ...]]`
for `t < T`, returning `X` at `t = T` and `0` past `T`. -/
def nestedVsupCondExp (T : ℕ) (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (t : ℕ) (X : lpMeas E ℝ (𝔽 T) 1 P) : lpMeas E ℝ (𝔽 t) 1 P :=
  if _ht : t < T then sel t (fun θ ↦ condExpQ 𝔽 hQ θ t
      ((nestedVsupCondExp T 𝔽 hQ sel (t + 1) X : lpMeas E ℝ (𝔽 (t + 1)) 1 P) : Lp E 1 P))
  else if hT : t = T then hT ▸ X else 0
termination_by T - t

/-- Unfolding `nestedVsupCondExp` for `t < T`. -/
theorem nestedVsupCondExp_lt (T : ℕ) (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) {t : ℕ} (ht : t < T)
    (X : lpMeas E ℝ (𝔽 T) 1 P) : nestedVsupCondExp T 𝔽 hQ sel t X = sel t (fun θ ↦
      condExpQ 𝔽 hQ θ t ((nestedVsupCondExp T 𝔽 hQ sel (t + 1) X :
        lpMeas E ℝ (𝔽 (t + 1)) 1 P) : Lp E 1 P)) := by
  rw [nestedVsupCondExp, dite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Base value of `nestedVsupCondExp` at horizon `T`. -/
theorem nestedVsupCondExp_self (T : ℕ) (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (X : lpMeas E ℝ (𝔽 T) 1 P) : nestedVsupCondExp T 𝔽 hQ sel T X = X := by
  rw [nestedVsupCondExp, dite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl T)),
    dite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
end RectDef

section RectProps
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Remark (`\label{rem:vsup-vsup}`(i))**: Preorder rectangularity is well-posed and equivalent
to the inequality evaluated under any valid supremum selector `sel`. -/
theorem isPreorderRectangular_iff_selector {T : ℕ} {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    {C : PointedCone ℝ E} (hCm : MeasurableSet (C : Set E))
    {sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hsel : ∀ s ≤ T, ∀ Y, sel s Y ∈ lpVsupSet (𝔽 s) P C Y) :
    IsPreorderRectangular T 𝔽 hQ C ↔ ∀ t < T, ∀ X : lpMeas E ℝ (𝔽 T) 1 P, lpConeLe (𝔽 t) P C
      (sel t (fun θ ↦ condExpQ 𝔽 hQ θ t ((sel (t + 1) (fun θ' ↦
        condExpQ 𝔽 hQ θ' (t + 1) (X : Lp E 1 P)) : lpMeas E ℝ (𝔽 (t + 1)) 1 P) : Lp E 1 P)))
      (sel t (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P))) := by
  refine ⟨fun hrect t ht X ↦ hrect t ht X _ (hsel (t + 1) ht _) _ (hsel t ht.le _) _
    (hsel t ht.le _), fun hsel_rect t ht X V₁ hV₁ V₀ hV₀ W₀ hW₀ ↦ ?_⟩
  have hV₁S := (invariantSup_a (𝔽 (t + 1)) P C hV₁ (hsel (t + 1) ht _)).1
  exact lpConeLe_trans (vsup_mono (𝔽 t) P C (fun θ ↦ condExpQ_mono_pointedCone hQ C hCm hV₁S θ)
    hV₀ (hsel t ht.le _)) (lpConeLe_trans (hsel_rect t ht X)
      (invariantSup_a (𝔽 t) P C (hsel t ht.le _) hW₀).1)

/-- **Remark (`\label{rem:vsup-vsup}`(ii))**: Under `IsPreorderRectangular`, the nested
iterated supremum satisfies `nestedVsupCondExp T 𝔽 hQ sel t X ⪯^t sel t (𝔼_t[X])`. -/
theorem isPreorderRectangular_nested {T : ℕ} {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    {C : PointedCone ℝ E} (hCm : MeasurableSet (C : Set E))
    (hrect : IsPreorderRectangular T 𝔽 hQ C)
    {sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hsel : ∀ s ≤ T, ∀ Y, sel s Y ∈ lpVsupSet (𝔽 s) P C Y) {t : ℕ} (ht : t < T)
    (X : lpMeas E ℝ (𝔽 T) 1 P) : lpConeLe (𝔽 t) P C (nestedVsupCondExp T 𝔽 hQ sel t X)
      (sel t (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P))) := by
  refine nat_backward_ind T (fun s (X : lpMeas E ℝ (𝔽 T) 1 P) ↦ s < T → lpConeLe (𝔽 s) P C
      (nestedVsupCondExp T 𝔽 hQ sel s X) (sel s (fun θ ↦ condExpQ 𝔽 hQ θ s (X : Lp E 1 P))))
    (fun _ hge _ ht' ↦ absurd ht' (Nat.not_lt.mpr hge)) (fun s hs ih X _ ↦ ?_) t X ht
  rw [nestedVsupCondExp_lt T 𝔽 hQ sel hs X]
  by_cases ht1 : s + 1 < T
  · exact lpConeLe_trans (vsup_mono (𝔽 s) P C (fun θ ↦
        condExpQ_mono_pointedCone hQ C hCm (ih X ht1) θ) (hsel s hs.le _) (hsel s hs.le _))
      ((isPreorderRectangular_iff_selector hQ hCm hsel).mp hrect s hs X)
  · have ht_eq : T = s + 1 := by omega
    subst ht_eq; rw [nestedVsupCondExp_self (s + 1) 𝔽 hQ sel X]; exact lpConeLe_refl (𝔽 s) P C _

/-- **Remark (`\label{rem:vsup-vsup}`(iv), reverse inequality)**:
Without rectangularity, `vsup^t 𝔼_t[X] ⪯^t vsup^t 𝔼_t[vsup^{t+1} 𝔼_{t+1}[X]]`. -/
theorem vsup_condExp_le_vsup_condExp_succ {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    {C : PointedCone ℝ E} (hCm : MeasurableSet (C : Set E)) {T t : ℕ} (X : lpMeas E ℝ (𝔽 T) 1 P)
    {V₁ : lpMeas E ℝ (𝔽 (t + 1)) 1 P}
    (hV₁ : V₁ ∈ lpVsupSet (𝔽 (t + 1)) P C (fun θ ↦ condExpQ 𝔽 hQ θ (t + 1) (X : Lp E 1 P)))
    {V₀ W₀ : lpMeas E ℝ (𝔽 t) 1 P}
    (hV₀ : V₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (V₁ : Lp E 1 P)))
    (hW₀ : W₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P))) :
    lpConeLe (𝔽 t) P C W₀ V₀ :=
  vsup_mono (𝔽 t) P C (condExpQ_le_condExpQ_vsup hQ hCm X hV₁) hW₀ hV₀

/-- **Remark (`\label{rem:vsup-vsup}`(iv), `\eqref{eq:rect-strong}`)**:
Under salience of `C` and `IsPreorderRectangular`, the two-level supremum identity
`vsup^t 𝔼_t[X] = vsup^t 𝔼_t[vsup^{t+1} 𝔼_{t+1}[X]]` holds. -/
theorem isPreorderRectangular_eq_of_salient {T : ℕ} {𝔽 : Filtration ℕ m_amb}
    {P : Measure[m_amb] Ω} [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω}
    (hQ : BoundedDensityRatio P Q) {C : PointedCone ℝ E} (hCm : MeasurableSet (C : Set E))
    (hC : (C : ConvexCone ℝ E).Salient) (hrect : IsPreorderRectangular T 𝔽 hQ C) {t : ℕ}
    (ht : t < T) (X : lpMeas E ℝ (𝔽 T) 1 P) {V₁ : lpMeas E ℝ (𝔽 (t + 1)) 1 P}
    (hV₁ : V₁ ∈ lpVsupSet (𝔽 (t + 1)) P C (fun θ ↦ condExpQ 𝔽 hQ θ (t + 1) (X : Lp E 1 P)))
    {V₀ W₀ : lpMeas E ℝ (𝔽 t) 1 P}
    (hV₀ : V₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (V₁ : Lp E 1 P)))
    (hW₀ : W₀ ∈ lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P))) : W₀ = V₀ :=
  lpConeLe_antisymm hC
    (vsup_condExp_le_vsup_condExp_succ hQ hCm X hV₁ hV₀ hW₀) (hrect t ht X V₁ hV₁ V₀ hV₀ W₀ hW₀)
end RectProps
end PreorderRectangularity

/-! ### Value Function, One-Step Recursion, and Dynamic Programming Principles -/

section MDPContext
variable {Ω State Act Noise E Θ : Type*} {m_amb : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
  {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
  (admStep : ℕ → (Ω → State) → Set (Ω → Act)) (F : ℕ → State → Act → Noise → State)
  (Z : ℕ → Ω → Noise)

section CompleteMDP
variable [CompleteSpace E]

/-- Value function `\cV_t(S)`: for `t < T`, the set of ideal-point suprema of conditional
expected terminal losses over admissible policies from `(t, S)`; for `T ≤ t`, `{ℓ(S)}` when
`ℓ ∘ S` is `𝔽 t`-strongly measurable and `P`-integrable. -/
def valueSet (ℓ : State → E) (T : ℕ)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (t : ℕ) (S : Ω → State) : Set (lpMeas E ℝ (𝔽 t) 1 P) :=
  if t < T then
    {V | ∃ φ, IsAdmissibleFrom admStep F Z T t S φ ∧
      ∃ (hsm : StronglyMeasurable[𝔽 T] (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)))
        (hint : Integrable (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)) P),
        V = sel t (fun θ ↦ condExpQ 𝔽 hQ θ t
          ((toLpMeas (𝔽 T) P hsm hint : lpMeas E ℝ (𝔽 T) 1 P) : Lp E 1 P))}
  else
    {V | ∃ (hsm : StronglyMeasurable[𝔽 t] (fun ω ↦ ℓ (S ω)))
      (hint : Integrable (fun ω ↦ ℓ (S ω)) P), V = toLpMeas (𝔽 t) P hsm hint}

/-- Unfolding `valueSet` for `t < T`. -/
theorem valueSet_lt (ℓ : State → E) {T t : ℕ} (ht : t < T)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) (S : Ω → State) :
    valueSet 𝔽 hQ admStep F Z ℓ T sel t S =
      {V | ∃ φ, IsAdmissibleFrom admStep F Z T t S φ ∧
        ∃ (hsm : StronglyMeasurable[𝔽 T] (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)))
          (hint : Integrable (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)) P),
          V = sel t (fun θ ↦ condExpQ 𝔽 hQ θ t
            ((toLpMeas (𝔽 T) P hsm hint : lpMeas E ℝ (𝔽 T) 1 P) : Lp E 1 P))} := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Unfolding `valueSet` at or past horizon `T ≤ t`. -/
theorem valueSet_ge (ℓ : State → E) {T t : ℕ} (ht : T ≤ t)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) (S : Ω → State) :
    valueSet 𝔽 hQ admStep F Z ℓ T sel t S =
      {V | ∃ (hsm : StronglyMeasurable[𝔽 t] (fun ω ↦ ℓ (S ω)))
        (hint : Integrable (fun ω ↦ ℓ (S ω)) P), V = toLpMeas (𝔽 t) P hsm hint} := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr ht)

/-- Membership in `valueSet` for adapted measurable dynamics and integrable terminal costs. -/
theorem mem_valueSet_iff_of_adapted [MeasurableSpace State] [MeasurableSpace Act]
    [MeasurableSpace Noise] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {ℓ : State → E} {T t : ℕ} (ht : t < T)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) {S : Ω → State}
    (hF : ∀ s, Measurable (fun p : State × Act × Noise ↦ F s p.1 p.2.1 p.2.2))
    (hZ : ∀ s, Measurable[𝔽 s] (Z s)) (hadm : ∀ s S' u, u ∈ admStep s S' → Measurable[𝔽 s] u)
    (hℓ : Measurable ℓ) (hS : Measurable[𝔽 t] S)
    (hint : ∀ φ, IsAdmissibleFrom admStep F Z T t S φ →
      Integrable (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)) P) {V : lpMeas E ℝ (𝔽 t) 1 P} :
    V ∈ valueSet 𝔽 hQ admStep F Z ℓ T sel t S ↔
      ∃ (φ : ℕ → Ω → Act) (hφ : IsAdmissibleFrom admStep F Z T t S φ),
        V = sel t (fun θ ↦ condExpQ 𝔽 hQ θ t
          ((hint φ hφ).toL1 (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)))) := by
  rw [valueSet_lt 𝔽 hQ admStep F Z ℓ ht sel S]
  refine ⟨fun ⟨φ, hφ, _, _, hV⟩ ↦ ⟨φ, hφ, hV⟩, fun ⟨φ, hφ, hV⟩ ↦ ?_⟩
  have hroll := measurable_rollout hF hZ hadm hS hφ (T - t) (by omega)
  rw [Nat.add_sub_of_le ht.le] at hroll
  exact ⟨φ, hφ, (hℓ.comp hroll).stronglyMeasurable, hint φ hφ, hV⟩

/-- One-step recursive set `\cR_t(S, W)` combining a one-step admissible control `u ∈ admStep t S`
with continuation selections `X ∈ W (nextState F Z t S u)`. -/
def oneStepRecSet (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (t : ℕ) (S : Ω → State) (W : (Ω → State) → Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P)) :
    Set (lpMeas E ℝ (𝔽 t) 1 P) :=
  {R | ∃ u ∈ admStep t S, ∃ X ∈ W (nextState F Z t S u),
    R = sel t (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P))}

/-- Definitional equality for `oneStepRecSet`. -/
lemma oneStepRecSet_def (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (t : ℕ) (S : Ω → State) (W : (Ω → State) → Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P)) :
    oneStepRecSet 𝔽 hQ admStep F Z sel t S W = {R | ∃ u ∈ admStep t S,
      ∃ X ∈ W (nextState F Z t S u),
      R = sel t (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P))} := by rfl

/-- Membership characterization for `oneStepRecSet`. -/
@[simp, grind =]
lemma mem_oneStepRecSet_iff {sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    {t : ℕ} {S : Ω → State} {W : (Ω → State) → Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P)}
    {R : lpMeas E ℝ (𝔽 t) 1 P} :
    R ∈ oneStepRecSet 𝔽 hQ admStep F Z sel t S W ↔ ∃ u ∈ admStep t S,
      ∃ X ∈ W (nextState F Z t S u), R = sel t (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P)) := by
  rfl

/-- Backward recursive dynamic programming set `\cB_t(S)`: equal to `{ℓ(S)}` for `T ≤ t` and
generated by `oneStepRecSet` from `\cB_{t+1}` for `t < T`. -/
def backwardValueSet (ℓ : State → E) (T : ℕ)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (t : ℕ) (S : Ω → State) : Set (lpMeas E ℝ (𝔽 t) 1 P) :=
  if _ht : t < T then oneStepRecSet 𝔽 hQ admStep F Z sel t S (backwardValueSet ℓ T sel (t + 1))
  else {V | ∃ (hsm : StronglyMeasurable[𝔽 t] (fun ω ↦ ℓ (S ω)))
    (hint : Integrable (fun ω ↦ ℓ (S ω)) P), V = toLpMeas (𝔽 t) P hsm hint}
termination_by T - t

/-- Unfolding `backwardValueSet` for `t < T`. -/
theorem backwardValueSet_lt (ℓ : State → E) {T t : ℕ} (ht : t < T)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) (S : Ω → State) :
    backwardValueSet 𝔽 hQ admStep F Z ℓ T sel t S = oneStepRecSet 𝔽 hQ admStep F Z sel t S
      (backwardValueSet 𝔽 hQ admStep F Z ℓ T sel (t + 1)) := by
  rw [backwardValueSet, dite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Unfolding `backwardValueSet` at or past horizon `T ≤ t`. -/
theorem backwardValueSet_ge (ℓ : State → E) {T t : ℕ} (ht : T ≤ t)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) (S : Ω → State) :
    backwardValueSet 𝔽 hQ admStep F Z ℓ T sel t S =
      {V | ∃ (hsm : StronglyMeasurable[𝔽 t] (fun ω ↦ ℓ (S ω)))
        (hint : Integrable (fun ω ↦ ℓ (S ω)) P), V = toLpMeas (𝔽 t) P hsm hint} := by
  rw [backwardValueSet, dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr ht)]

/-- At or past horizon `T ≤ t`, `backwardValueSet` and `valueSet` coincide. -/
theorem backwardValueSet_eq_valueSet_of_ge (ℓ : State → E) {T t : ℕ} (ht : T ≤ t)
    (sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) (S : Ω → State) :
    backwardValueSet 𝔽 hQ admStep F Z ℓ T sel₁ t S = valueSet 𝔽 hQ admStep F Z ℓ T sel₂ t S := by
  rw [backwardValueSet_ge 𝔽 hQ admStep F Z ℓ ht sel₁ S,
    valueSet_ge 𝔽 hQ admStep F Z ℓ ht sel₂ S]

private lemma valueSet_split_step {ℓ : State → E} {T t : ℕ} (ht : t < T)
    (selV : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) {S : Ω → State}
    {V : lpMeas E ℝ (𝔽 t) 1 P} (hV : V ∈ valueSet 𝔽 hQ admStep F Z ℓ T selV t S) :
    ∃ u ∈ admStep t S, ∃ X ∈ valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1) (nextState F Z t S u),
      ∃ L : lpMeas E ℝ (𝔽 T) 1 P, V = selV t (fun θ ↦ condExpQ 𝔽 hQ θ t (L : Lp E 1 P)) ∧
        ((t + 1 < T ∧ X = selV (t + 1) (fun θ ↦ condExpQ 𝔽 hQ θ (t + 1) (L : Lp E 1 P))) ∨
          (t + 1 = T ∧ (X : Lp E 1 P) = (L : Lp E 1 P))) := by
  rw [valueSet_lt 𝔽 hQ admStep F Z ℓ ht selV S] at hV; obtain ⟨φ, hφ, hsm, hint, rfl⟩ := hV
  have hu := head_mem_admStep_of_isAdmissibleFrom ht hφ; let L := toLpMeas (𝔽 T) P hsm hint
  by_cases ht1 : t + 1 < T
  · have hroll : rollout F Z (t + 1) (nextState F Z t S (φ t)) φ (T - (t + 1)) =
        rollout F Z t S φ (T - t) := by rw [show T - t = T - (t + 1) + 1 by omega, rollout_add_one]
    refine ⟨φ t, hu, _, ?_, L, rfl, Or.inl ⟨ht1, rfl⟩⟩
    rw [valueSet_lt 𝔽 hQ admStep F Z ℓ ht1 selV _]
    exact ⟨φ, tail_isAdmissibleFrom hφ, stronglyMeasurable_cast rfl (congrArg (fun g ω ↦
      ℓ (g ω)) hroll.symm) hsm, by simpa only [hroll] using hint, by simp only [L, coe_toLpMeas,
        hroll]⟩
  · have ht_eq : t + 1 = T := by omega
    have hroll : nextState F Z t S (φ t) = rollout F Z t S φ (T - t) := by
      rw [show T - t = 0 + 1 by omega]; exact (rollout_add_one F Z t S φ 0).symm
    have hsm' := stronglyMeasurable_cast (congrArg 𝔽 ht_eq.symm)
      (congrArg (fun g ω ↦ ℓ (g ω)) hroll.symm) hsm
    refine ⟨φ t, hu, toLpMeas (𝔽 (t + 1)) P hsm' (by simpa only [hroll] using hint), ?_, L, rfl,
      Or.inr ⟨ht_eq, by simp only [L, coe_toLpMeas, hroll]⟩⟩
    rw [valueSet_ge 𝔽 hQ admStep F Z ℓ (by omega) selV _]; exact ⟨hsm', _, rfl⟩

private lemma valueSet_glue_step {ℓ : State → E} {T t : ℕ} (ht : t < T)
    (selV : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) {S : Ω → State}
    {u : Ω → Act} (hu : u ∈ admStep t S) {X : lpMeas E ℝ (𝔽 (t + 1)) 1 P}
    (hX : X ∈ valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1) (nextState F Z t S u)) :
    ∃ L : lpMeas E ℝ (𝔽 T) 1 P, selV t (fun θ ↦ condExpQ 𝔽 hQ θ t (L : Lp E 1 P)) ∈
        valueSet 𝔽 hQ admStep F Z ℓ T selV t S ∧
        ((t + 1 < T ∧ X = selV (t + 1) (fun θ ↦ condExpQ 𝔽 hQ θ (t + 1) (L : Lp E 1 P))) ∨
          (t + 1 = T ∧ (X : Lp E 1 P) = (L : Lp E 1 P))) := by
  by_cases ht1 : t + 1 < T
  · rw [valueSet_lt 𝔽 hQ admStep F Z ℓ ht1 selV (nextState F Z t S u)] at hX
    obtain ⟨ψ, hψ, hsm, hint, rfl⟩ := hX
    have hroll : rollout F Z t S (consControl t u ψ) (T - t) =
        rollout F Z (t + 1) (nextState F Z t S u) ψ (T - (t + 1)) := by
      rw [show T - t = T - (t + 1) + 1 by omega, rollout_consControl_succ]
    have hsm' := stronglyMeasurable_cast rfl (congrArg (fun g ω ↦ ℓ (g ω)) hroll.symm) hsm
    refine ⟨toLpMeas (𝔽 T) P hsm' (by simpa only [hroll] using hint), ?_,
      Or.inl ⟨ht1, by simp only [coe_toLpMeas, hroll]⟩⟩
    rw [valueSet_lt 𝔽 hQ admStep F Z ℓ ht selV S]
    exact ⟨consControl t u ψ, isAdmissibleFrom_consControl hu hψ, hsm', _, rfl⟩
  · have ht_eq : t + 1 = T := by omega
    rw [valueSet_ge 𝔽 hQ admStep F Z ℓ (by omega) selV (nextState F Z t S u)] at hX
    obtain ⟨hsm, hint, rfl⟩ := hX; let φ := consControl t u (fun _ ↦ u)
    have hroll : rollout F Z t S φ (T - t) = nextState F Z t S u := by
      rw [show T - t = 0 + 1 by omega]; exact rollout_consControl_succ F Z t S u (fun _ ↦ u) 0
    have hsm' :=
      stronglyMeasurable_cast (congrArg 𝔽 ht_eq) (congrArg (fun g ω ↦ ℓ (g ω)) hroll.symm) hsm
    refine ⟨toLpMeas (𝔽 T) P hsm' (by simpa only [hroll] using hint), ?_,
      Or.inr ⟨ht_eq, by simp only [coe_toLpMeas, hroll]⟩⟩
    rw [valueSet_lt 𝔽 hQ admStep F Z ℓ ht selV S]
    exact ⟨φ, isAdmissibleFrom_consControl hu (isAdmissibleFrom_of_ge admStep F Z
      (by omega) (nextState F Z t S u) (fun _ ↦ u)), hsm', _, rfl⟩

omit [IsFiniteMeasure P] [CompleteSpace E] in
private lemma supSet_image_cone_eq (s : ℕ) (C : PointedCone ℝ E)
    {sel₁ sel₂ : (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (h₁ : ∀ X, sel₁ X ∈ lpVsupSet (𝔽 s) P C X) (h₂ : ∀ X, sel₂ X ∈ lpVsupSet (𝔽 s) P C X)
    (A : Set (Θ → lpMeas E ℝ (𝔽 s) 1 P)) :
    {V | ∃ X ∈ A, V = sel₁ X} + (lpMeasCone (𝔽 s) P C : Set (lpMeas E ℝ (𝔽 s) 1 P)) =
        {V | ∃ X ∈ A, V = sel₂ X} + (lpMeasCone (𝔽 s) P C : Set (lpMeas E ℝ (𝔽 s) 1 P)) ∧
      {V | ∃ X ∈ A, V = sel₁ X} - (lpMeasCone (𝔽 s) P C : Set (lpMeas E ℝ (𝔽 s) 1 P)) =
        {V | ∃ X ∈ A, V = sel₂ X} - (lpMeasCone (𝔽 s) P C : Set (lpMeas E ℝ (𝔽 s) 1 P)) := by
  refine ⟨Set.ext fun Z₀ ↦ ?_, Set.ext fun Z₀ ↦ ?_⟩
  · simp only [PointedCone.mem_add_coe_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨X, hX, rfl⟩, hle⟩ ↦ ⟨_, ⟨X, hX, rfl⟩,
        lpConeLe_trans (invariantSup_a (𝔽 s) P C (h₂ X) (h₁ X)).1 hle⟩,
      fun ⟨_, ⟨X, hX, rfl⟩, hle⟩ ↦ ⟨_, ⟨X, hX, rfl⟩,
        lpConeLe_trans (invariantSup_a (𝔽 s) P C (h₁ X) (h₂ X)).1 hle⟩⟩
  · simp only [PointedCone.mem_sub_coe_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨X, hX, rfl⟩, hle⟩ ↦ ⟨_, ⟨X, hX, rfl⟩,
        lpConeLe_trans hle (invariantSup_a (𝔽 s) P C (h₁ X) (h₂ X)).1⟩,
      fun ⟨_, ⟨X, hX, rfl⟩, hle⟩ ↦ ⟨_, ⟨X, hX, rfl⟩,
        lpConeLe_trans hle (invariantSup_a (𝔽 s) P C (h₂ X) (h₁ X)).1⟩⟩

private lemma valueSet_lt_eq_image (ℓ : State → E) {T t : ℕ} (ht : t < T)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P) (S : Ω → State) :
    valueSet 𝔽 hQ admStep F Z ℓ T sel t S = {V | ∃ X ∈ {Y : Θ → lpMeas E ℝ (𝔽 t) 1 P |
      ∃ φ, IsAdmissibleFrom admStep F Z T t S φ ∧
        ∃ (hsm : StronglyMeasurable[𝔽 T] (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)))
          (hint : Integrable (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)) P),
          Y = fun θ ↦ condExpQ 𝔽 hQ θ t ((toLpMeas (𝔽 T) P hsm hint : lpMeas E ℝ (𝔽 T) 1 P) :
            Lp E 1 P)}, V = sel t X} := by
  rw [valueSet_lt 𝔽 hQ admStep F Z ℓ ht sel S]; ext V
  exact ⟨fun ⟨φ, hφ, hsm, hint, hV⟩ ↦ ⟨_, ⟨φ, hφ, hsm, hint, rfl⟩, hV⟩,
    fun ⟨_, ⟨φ, hφ, hsm, hint, rfl⟩, hV⟩ ↦ ⟨φ, hφ, hsm, hint, hV⟩⟩

/-- Upper cone translates of `valueSet` are independent of the chosen valid supremum selector. -/
theorem valueSet_add_cone_eq (C : PointedCone ℝ E) (ℓ : State → E) (T : ℕ)
    {sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hsel₁ : ∀ s ≤ T, ∀ X, sel₁ s X ∈ lpVsupSet (𝔽 s) P C X)
    (hsel₂ : ∀ s ≤ T, ∀ X, sel₂ s X ∈ lpVsupSet (𝔽 s) P C X) (t : ℕ) (S : Ω → State) :
    valueSet 𝔽 hQ admStep F Z ℓ T sel₁ t S + (lpMeasCone (𝔽 t) P C : Set _) =
      valueSet 𝔽 hQ admStep F Z ℓ T sel₂ t S + (lpMeasCone (𝔽 t) P C : Set _) := by
  by_cases ht : t < T
  · rw [valueSet_lt_eq_image 𝔽 hQ admStep F Z ℓ ht sel₁ S,
      valueSet_lt_eq_image 𝔽 hQ admStep F Z ℓ ht sel₂ S]
    exact (supSet_image_cone_eq 𝔽 t C (hsel₁ t ht.le) (hsel₂ t ht.le) _).1
  · rw [valueSet_ge 𝔽 hQ admStep F Z ℓ (Nat.not_lt.mp ht) sel₁ S,
      valueSet_ge 𝔽 hQ admStep F Z ℓ (Nat.not_lt.mp ht) sel₂ S]

/-- Lower cone translates of `valueSet` are independent of the chosen valid supremum selector. -/
theorem valueSet_sub_cone_eq (C : PointedCone ℝ E) (ℓ : State → E) (T : ℕ)
    {sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hsel₁ : ∀ s ≤ T, ∀ X, sel₁ s X ∈ lpVsupSet (𝔽 s) P C X)
    (hsel₂ : ∀ s ≤ T, ∀ X, sel₂ s X ∈ lpVsupSet (𝔽 s) P C X) (t : ℕ) (S : Ω → State) :
    valueSet 𝔽 hQ admStep F Z ℓ T sel₁ t S - (lpMeasCone (𝔽 t) P C : Set _) =
      valueSet 𝔽 hQ admStep F Z ℓ T sel₂ t S - (lpMeasCone (𝔽 t) P C : Set _) := by
  by_cases ht : t < T
  · rw [valueSet_lt_eq_image 𝔽 hQ admStep F Z ℓ ht sel₁ S,
      valueSet_lt_eq_image 𝔽 hQ admStep F Z ℓ ht sel₂ S]
    exact (supSet_image_cone_eq 𝔽 t C (hsel₁ t ht.le) (hsel₂ t ht.le) _).2
  · rw [valueSet_ge 𝔽 hQ admStep F Z ℓ (Nat.not_lt.mp ht) sel₁ S,
      valueSet_ge 𝔽 hQ admStep F Z ℓ (Nat.not_lt.mp ht) sel₂ S]

private lemma oneStepRecSet_eq_image
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (t : ℕ) (S : Ω → State) (W : (Ω → State) → Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P)) :
    oneStepRecSet 𝔽 hQ admStep F Z sel t S W = {V | ∃ X ∈ {Y : Θ → lpMeas E ℝ (𝔽 t) 1 P |
      ∃ u ∈ admStep t S, ∃ X₀ ∈ W (nextState F Z t S u),
        Y = fun θ ↦ condExpQ 𝔽 hQ θ t (X₀ : Lp E 1 P)}, V = sel t X} := by
  ext V; exact ⟨fun ⟨u, hu, X₀, hX₀, hV⟩ ↦ ⟨_, ⟨u, hu, X₀, hX₀, rfl⟩, hV⟩,
    fun ⟨_, ⟨u, hu, X₀, hX₀, rfl⟩, hV⟩ ↦ ⟨u, hu, X₀, hX₀, hV⟩⟩

/-- Upper cone translates of `oneStepRecSet` are invariant under changing valid selectors at
time `t`. -/
theorem oneStepRecSet_add_cone_eq (C : PointedCone ℝ E)
    {sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P} {t : ℕ}
    (hsel₁ : ∀ X, sel₁ t X ∈ lpVsupSet (𝔽 t) P C X)
    (hsel₂ : ∀ X, sel₂ t X ∈ lpVsupSet (𝔽 t) P C X) (S : Ω → State)
    (W : (Ω → State) → Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P)) :
    oneStepRecSet 𝔽 hQ admStep F Z sel₁ t S W + (lpMeasCone (𝔽 t) P C : Set _) =
      oneStepRecSet 𝔽 hQ admStep F Z sel₂ t S W + (lpMeasCone (𝔽 t) P C : Set _) := by
  rw [oneStepRecSet_eq_image 𝔽 hQ admStep F Z sel₁ t S W,
    oneStepRecSet_eq_image 𝔽 hQ admStep F Z sel₂ t S W]
  exact (supSet_image_cone_eq 𝔽 t C hsel₁ hsel₂ _).1

/-- Lower cone translates of `oneStepRecSet` are invariant under changing valid selectors at
time `t`. -/
theorem oneStepRecSet_sub_cone_eq (C : PointedCone ℝ E)
    {sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P} {t : ℕ}
    (hsel₁ : ∀ X, sel₁ t X ∈ lpVsupSet (𝔽 t) P C X)
    (hsel₂ : ∀ X, sel₂ t X ∈ lpVsupSet (𝔽 t) P C X) (S : Ω → State)
    (W : (Ω → State) → Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P)) :
    oneStepRecSet 𝔽 hQ admStep F Z sel₁ t S W - (lpMeasCone (𝔽 t) P C : Set _) =
      oneStepRecSet 𝔽 hQ admStep F Z sel₂ t S W - (lpMeasCone (𝔽 t) P C : Set _) := by
  rw [oneStepRecSet_eq_image 𝔽 hQ admStep F Z sel₁ t S W,
    oneStepRecSet_eq_image 𝔽 hQ admStep F Z sel₂ t S W]
  exact (supSet_image_cone_eq 𝔽 t C hsel₁ hsel₂ _).2

/-- **Theorem (`\label{th:Bellman2}`, lower-inclusive)**: `\cR_t(S, \cV_{t+1}) ≼^t \cV_t(S)`
for every `t < T` under `IsPreorderRectangular`. -/
theorem bellman2_preLe (C : PointedCone ℝ E) (ℓ : State → E) (T : ℕ)
    (hrect : IsPreorderRectangular T 𝔽 hQ C)
    (selV selR : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselR : ∀ s ≤ T, ∀ X, selR s X ∈ lpVsupSet (𝔽 s) P C X) {t : ℕ} (ht : t < T)
    (S : Ω → State) : (lpMeasCone (𝔽 t) P C).SetPreLe
      (oneStepRecSet 𝔽 hQ admStep F Z selR t S (valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1)))
      (valueSet 𝔽 hQ admStep F Z ℓ T selV t S) := by
  rw [PointedCone.setPreLe_iff_forall_exists]; intro V hV
  obtain ⟨u, hu, X, hX, L, rfl, ⟨ht1, rfl⟩ | ⟨_, hXL⟩⟩ :=
    valueSet_split_step 𝔽 hQ admStep F Z ht selV hV
  · exact ⟨_, ⟨u, hu, _, hX, rfl⟩,
      hrect t ht L _ (hselV (t + 1) ht1.le _) _ (hselR t ht.le _) _ (hselV t ht.le _)⟩
  · exact ⟨_, ⟨u, hu, X, hX, rfl⟩, by simpa only [← lpConeLe_def, hXL] using
      (invariantSup_a (𝔽 t) P C (hselR t ht.le _) (hselV t ht.le _)).1⟩

/-- **Theorem (`\label{th:Bellman2}`, upper-inclusive)**: `\cR_t(S, \cV_{t+1}) ≼*_t \cV_t(S)`
for every `t < T` under `IsPreorderRectangular`. -/
theorem bellman2_curlyLe (C : PointedCone ℝ E) (ℓ : State → E) (T : ℕ)
    (hrect : IsPreorderRectangular T 𝔽 hQ C)
    (selV selR : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselR : ∀ s ≤ T, ∀ X, selR s X ∈ lpVsupSet (𝔽 s) P C X) {t : ℕ} (ht : t < T)
    (S : Ω → State) : (lpMeasCone (𝔽 t) P C).SetCurlyLe
      (oneStepRecSet 𝔽 hQ admStep F Z selR t S (valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1)))
      (valueSet 𝔽 hQ admStep F Z ℓ T selV t S) := by
  rw [PointedCone.setCurlyLe_iff_forall_exists]; rintro R ⟨u, hu, X, hX, rfl⟩
  obtain ⟨L, hV, ⟨ht1, rfl⟩ | ⟨_, hXL⟩⟩ := valueSet_glue_step 𝔽 hQ admStep F Z ht selV hu hX
  · exact ⟨_, hV, hrect t ht L _ (hselV (t + 1) ht1.le _) _ (hselR t ht.le _) _ (hselV t ht.le _)⟩
  · exact ⟨_, hV, by simpa only [← lpConeLe_def, hXL] using
      (invariantSup_a (𝔽 t) P C (hselR t ht.le _) (hselV t ht.le _)).1⟩

private lemma backwardValueSet_rel_sel {C : PointedCone ℝ E} (ℓ : State → E) (T : ℕ)
    (R : ∀ s, Set (lpMeas E ℝ (𝔽 s) 1 P) → Set (lpMeas E ℝ (𝔽 s) 1 P) → Prop)
    (hrefl : ∀ s A, R s A A)
    (hstep : ∀ s, s < T → ∀ (s₁ s₂ : ∀ k, (Θ → lpMeas E ℝ (𝔽 k) 1 P) → lpMeas E ℝ (𝔽 k) 1 P)
      (W₁ W₂ : (Ω → State) → Set (lpMeas E ℝ (𝔽 (s + 1)) 1 P)),
      (∀ X, s₁ s X ∈ lpVsupSet (𝔽 s) P C X) → (∀ X, s₂ s X ∈ lpVsupSet (𝔽 s) P C X) →
      (∀ S', R (s + 1) (W₁ S') (W₂ S')) → ∀ S',
        R s (oneStepRecSet 𝔽 hQ admStep F Z s₁ s S' W₁)
          (oneStepRecSet 𝔽 hQ admStep F Z s₂ s S' W₂))
    {s₁ s₂} (hs₁ : ∀ s ≤ T, ∀ X, s₁ s X ∈ lpVsupSet (𝔽 s) P C X)
    (hs₂ : ∀ s ≤ T, ∀ X, s₂ s X ∈ lpVsupSet (𝔽 s) P C X) (t : ℕ) (S : Ω → State) :
    R t (backwardValueSet 𝔽 hQ admStep F Z ℓ T s₁ t S)
      (backwardValueSet 𝔽 hQ admStep F Z ℓ T s₂ t S) :=
  backward_setRel 𝔽 P R hrefl T _ _ (fun s hs S' ↦ (backwardValueSet_ge 𝔽 hQ admStep F Z ℓ hs
    s₁ S').trans (backwardValueSet_ge 𝔽 hQ admStep F Z ℓ hs s₂ S').symm) (fun s hs ih S' ↦ by
      rw [backwardValueSet_lt 𝔽 hQ admStep F Z ℓ hs s₁ S',
        backwardValueSet_lt 𝔽 hQ admStep F Z ℓ hs s₂ S']
      exact hstep s hs s₁ s₂ _ _ (hs₁ s hs.le) (hs₂ s hs.le) ih S') t S

private lemma valueSet_rel_backward (ℓ : State → E) (T : ℕ)
    (R : ∀ s, Set (lpMeas E ℝ (𝔽 s) 1 P) → Set (lpMeas E ℝ (𝔽 s) 1 P) → Prop)
    (hrefl : ∀ s A, R s A A)
    (selV selB : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hstep : ∀ s, s < T → (∀ S', R (s + 1) (valueSet 𝔽 hQ admStep F Z ℓ T selV (s + 1) S')
        (backwardValueSet 𝔽 hQ admStep F Z ℓ T selB (s + 1) S')) →
      ∀ S', R s (valueSet 𝔽 hQ admStep F Z ℓ T selV s S') (oneStepRecSet 𝔽 hQ admStep F Z selB
        s S' (backwardValueSet 𝔽 hQ admStep F Z ℓ T selB (s + 1))))
    (t : ℕ) (S : Ω → State) :
    R t (valueSet 𝔽 hQ admStep F Z ℓ T selV t S)
      (backwardValueSet 𝔽 hQ admStep F Z ℓ T selB t S) :=
  backward_setRel 𝔽 P R hrefl T _ _
    (fun s hs S' ↦ (backwardValueSet_eq_valueSet_of_ge 𝔽 hQ admStep F Z ℓ hs selB selV S').symm)
    (fun s hs ih S' ↦ by
      rw [backwardValueSet_lt 𝔽 hQ admStep F Z ℓ hs selB S']; exact hstep s hs ih S') t S
end CompleteMDP

section FiniteDimMDP
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Monotonicity of `oneStepRecSet` under `SetPreLe` across arbitrary valid selectors. -/
theorem oneStepRecSet_mono_setPreLe (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P} {t : ℕ}
    (hsel₁ : ∀ X, sel₁ t X ∈ lpVsupSet (𝔽 t) P C X)
    (hsel₂ : ∀ X, sel₂ t X ∈ lpVsupSet (𝔽 t) P C X) (S : Ω → State)
    {W₁ W₂ : (Ω → State) → Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P)}
    (hW : ∀ S', (lpMeasCone (𝔽 (t + 1)) P C).SetPreLe (W₁ S') (W₂ S')) :
    (lpMeasCone (𝔽 t) P C).SetPreLe (oneStepRecSet 𝔽 hQ admStep F Z sel₁ t S W₁)
      (oneStepRecSet 𝔽 hQ admStep F Z sel₂ t S W₂) := by
  rw [PointedCone.setPreLe_iff_forall_exists]; rintro R₂ ⟨u, hu, X₂, hX₂, rfl⟩
  obtain ⟨X₁, hX₁, hX₁₂⟩ :=
    PointedCone.setPreLe_iff_forall_exists.mp (hW (nextState F Z t S u)) X₂ hX₂
  exact ⟨_, ⟨u, hu, X₁, hX₁, rfl⟩, vsup_mono (𝔽 t) P C
    (fun θ ↦ condExpQ_mono_pointedCone hQ C hCm hX₁₂ θ) (hsel₁ _) (hsel₂ _)⟩

/-- Monotonicity of `oneStepRecSet` under `SetCurlyLe` across arbitrary valid selectors. -/
theorem oneStepRecSet_mono_setCurlyLe (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P} {t : ℕ}
    (hsel₁ : ∀ X, sel₁ t X ∈ lpVsupSet (𝔽 t) P C X)
    (hsel₂ : ∀ X, sel₂ t X ∈ lpVsupSet (𝔽 t) P C X) (S : Ω → State)
    {W₁ W₂ : (Ω → State) → Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P)}
    (hW : ∀ S', (lpMeasCone (𝔽 (t + 1)) P C).SetCurlyLe (W₁ S') (W₂ S')) :
    (lpMeasCone (𝔽 t) P C).SetCurlyLe (oneStepRecSet 𝔽 hQ admStep F Z sel₁ t S W₁)
      (oneStepRecSet 𝔽 hQ admStep F Z sel₂ t S W₂) := by
  rw [PointedCone.setCurlyLe_iff_forall_exists]; rintro R₁ ⟨u, hu, X₁, hX₁, rfl⟩
  obtain ⟨X₂, hX₂, hX₁₂⟩ :=
    PointedCone.setCurlyLe_iff_forall_exists.mp (hW (nextState F Z t S u)) X₁ hX₁
  exact ⟨_, ⟨u, hu, X₂, hX₂, rfl⟩, vsup_mono (𝔽 t) P C
    (fun θ ↦ condExpQ_mono_pointedCone hQ C hCm hX₁₂ θ) (hsel₁ _) (hsel₂ _)⟩

/-- Upper cone translates of `backwardValueSet` are independent of the chosen valid selector. -/
theorem backwardValueSet_add_cone_eq (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    (ℓ : State → E) (T : ℕ) {sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hsel₁ : ∀ s ≤ T, ∀ X, sel₁ s X ∈ lpVsupSet (𝔽 s) P C X)
    (hsel₂ : ∀ s ≤ T, ∀ X, sel₂ s X ∈ lpVsupSet (𝔽 s) P C X) (t : ℕ) (S : Ω → State) :
    backwardValueSet 𝔽 hQ admStep F Z ℓ T sel₁ t S + (lpMeasCone (𝔽 t) P C : Set _) =
      backwardValueSet 𝔽 hQ admStep F Z ℓ T sel₂ t S + (lpMeasCone (𝔽 t) P C : Set _) := by
  have h {s₁ s₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
      (hs₁ : ∀ s ≤ T, ∀ X, s₁ s X ∈ lpVsupSet (𝔽 s) P C X)
      (hs₂ : ∀ s ≤ T, ∀ X, s₂ s X ∈ lpVsupSet (𝔽 s) P C X) :=
    backwardValueSet_rel_sel (C := C) 𝔽 hQ admStep F Z ℓ T
      (fun s ↦ (lpMeasCone (𝔽 s) P C).SetPreLe) (fun _ _ ↦ PointedCone.setPreLe_refl _ _)
      (fun s _ _ _ _ _ hs₁s hs₂s ih S' ↦
        oneStepRecSet_mono_setPreLe 𝔽 hQ admStep F Z C hCm hs₁s hs₂s S' ih)
      hs₁ hs₂ t S
  exact Set.Subset.antisymm (PointedCone.setPreLe_iff_add_subset.mp (h hsel₂ hsel₁))
    (PointedCone.setPreLe_iff_add_subset.mp (h hsel₁ hsel₂))

/-- Lower cone translates of `backwardValueSet` are independent of the chosen valid selector. -/
theorem backwardValueSet_sub_cone_eq (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    (ℓ : State → E) (T : ℕ) {sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hsel₁ : ∀ s ≤ T, ∀ X, sel₁ s X ∈ lpVsupSet (𝔽 s) P C X)
    (hsel₂ : ∀ s ≤ T, ∀ X, sel₂ s X ∈ lpVsupSet (𝔽 s) P C X) (t : ℕ) (S : Ω → State) :
    backwardValueSet 𝔽 hQ admStep F Z ℓ T sel₁ t S - (lpMeasCone (𝔽 t) P C : Set _) =
      backwardValueSet 𝔽 hQ admStep F Z ℓ T sel₂ t S - (lpMeasCone (𝔽 t) P C : Set _) := by
  have h {s₁ s₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
      (hs₁ : ∀ s ≤ T, ∀ X, s₁ s X ∈ lpVsupSet (𝔽 s) P C X)
      (hs₂ : ∀ s ≤ T, ∀ X, s₂ s X ∈ lpVsupSet (𝔽 s) P C X) :=
    backwardValueSet_rel_sel (C := C) 𝔽 hQ admStep F Z ℓ T
      (fun s ↦ (lpMeasCone (𝔽 s) P C).SetCurlyLe) (fun _ _ ↦ PointedCone.setCurlyLe_refl _ _)
      (fun s _ _ _ _ _ hs₁s hs₂s ih S' ↦
        oneStepRecSet_mono_setCurlyLe 𝔽 hQ admStep F Z C hCm hs₁s hs₂s S' ih)
      hs₁ hs₂ t S
  exact Set.Subset.antisymm (PointedCone.setCurlyLe_iff_sub_subset.mp (h hsel₁ hsel₂))
    (PointedCone.setCurlyLe_iff_sub_subset.mp (h hsel₂ hsel₁))

/-- **Theorem (`\label{th:Bellman1}`, `\eqref{eq:valueF1}`)**: `\cV_t(S) ≼^t \cR_t(S, \cV_{t+1})`
for every `t < T` and arbitrary valid supremum selectors `selV, selR`. -/
theorem bellman1_preLe (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E)) (ℓ : State → E)
    (T : ℕ) (selV selR : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselR : ∀ s ≤ T, ∀ X, selR s X ∈ lpVsupSet (𝔽 s) P C X) {t : ℕ} (ht : t < T)
    (S : Ω → State) : (lpMeasCone (𝔽 t) P C).SetPreLe (valueSet 𝔽 hQ admStep F Z ℓ T selV t S)
      (oneStepRecSet 𝔽 hQ admStep F Z selR t S (valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1))) := by
  rw [PointedCone.setPreLe_iff_forall_exists]; rintro R ⟨u, hu, X, hX, rfl⟩
  obtain ⟨L, hV, ⟨ht1, rfl⟩ | ⟨_, hXL⟩⟩ := valueSet_glue_step 𝔽 hQ admStep F Z ht selV hu hX
  · exact ⟨_, hV, vsup_mono (𝔽 t) P C
      (condExpQ_le_condExpQ_vsup hQ hCm L (hselV (t + 1) ht1.le _))
      (hselV t ht.le _) (hselR t ht.le _)⟩
  · exact ⟨_, hV, by simpa only [← lpConeLe_def, hXL] using
      (invariantSup_a (𝔽 t) P C (hselV t ht.le _) (hselR t ht.le _)).1⟩

/-- **Theorem (`\label{th:Bellman1}`, `\eqref{eq:valueF2}`)**: `\cV_t(S) ≼*_t \cR_t(S, \cV_{t+1})`
for every `t < T` and arbitrary valid supremum selectors `selV, selR`. -/
theorem bellman1_curlyLe (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E)) (ℓ : State → E)
    (T : ℕ) (selV selR : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselR : ∀ s ≤ T, ∀ X, selR s X ∈ lpVsupSet (𝔽 s) P C X) {t : ℕ} (ht : t < T)
    (S : Ω → State) : (lpMeasCone (𝔽 t) P C).SetCurlyLe (valueSet 𝔽 hQ admStep F Z ℓ T selV t S)
      (oneStepRecSet 𝔽 hQ admStep F Z selR t S (valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1))) := by
  rw [PointedCone.setCurlyLe_iff_forall_exists]; intro V hV
  obtain ⟨u, hu, X, hX, L, rfl, ⟨ht1, rfl⟩ | ⟨_, hXL⟩⟩ :=
    valueSet_split_step 𝔽 hQ admStep F Z ht selV hV
  · exact ⟨_, ⟨u, hu, _, hX, rfl⟩, vsup_mono (𝔽 t) P C
      (condExpQ_le_condExpQ_vsup hQ hCm L (hselV (t + 1) ht1.le _))
      (hselV t ht.le _) (hselR t ht.le _)⟩
  · exact ⟨_, ⟨u, hu, X, hX, rfl⟩, by simpa only [← lpConeLe_def, hXL] using
      (invariantSup_a (𝔽 t) P C (hselV t ht.le _) (hselR t ht.le _)).1⟩

/-- **Theorem (`\label{th:Bellman0-1}`, `\eqref{eq:proofVB1}`)**: `\cV_t(S) ≼^t \cB_t(S)` for
every `t` (in particular `t = 0, ..., T - 1`) and arbitrary valid selectors `selV, selB`. -/
theorem bellman0_1_preLe (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E)) (ℓ : State → E)
    (T : ℕ) (selV selB : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselB : ∀ s ≤ T, ∀ X, selB s X ∈ lpVsupSet (𝔽 s) P C X) (t : ℕ) (S : Ω → State) :
    (lpMeasCone (𝔽 t) P C).SetPreLe
      (valueSet 𝔽 hQ admStep F Z ℓ T selV t S) (backwardValueSet 𝔽 hQ admStep F Z ℓ T selB t S) :=
  valueSet_rel_backward 𝔽 hQ admStep F Z ℓ T (fun s ↦ (lpMeasCone (𝔽 s) P C).SetPreLe)
    (fun _ _ ↦ PointedCone.setPreLe_refl _ _) selV selB (fun s hs ih S' ↦
      PointedCone.setPreLe_trans
        (bellman1_preLe 𝔽 hQ admStep F Z C hCm ℓ T selV selB hselV hselB hs S')
        (oneStepRecSet_mono_setPreLe 𝔽 hQ admStep F Z C hCm
          (hselB s hs.le) (hselB s hs.le) S' ih)) t S

/-- **Theorem (`\label{th:Bellman0-1}`, `\eqref{eq:proofVB2}`)**: `\cV_t(S) ≼*_t \cB_t(S)` for
every `t` (in particular `t = 0, ..., T - 1`) and arbitrary valid selectors `selV, selB`. -/
theorem bellman0_1_curlyLe (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E)) (ℓ : State → E)
    (T : ℕ) (selV selB : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselB : ∀ s ≤ T, ∀ X, selB s X ∈ lpVsupSet (𝔽 s) P C X) (t : ℕ) (S : Ω → State) :
    (lpMeasCone (𝔽 t) P C).SetCurlyLe
      (valueSet 𝔽 hQ admStep F Z ℓ T selV t S) (backwardValueSet 𝔽 hQ admStep F Z ℓ T selB t S) :=
  valueSet_rel_backward 𝔽 hQ admStep F Z ℓ T (fun s ↦ (lpMeasCone (𝔽 s) P C).SetCurlyLe)
    (fun _ _ ↦ PointedCone.setCurlyLe_refl _ _) selV selB (fun s hs ih S' ↦
      PointedCone.setCurlyLe_trans
        (bellman1_curlyLe 𝔽 hQ admStep F Z C hCm ℓ T selV selB hselV hselB hs S')
        (oneStepRecSet_mono_setCurlyLe 𝔽 hQ admStep F Z C hCm
          (hselB s hs.le) (hselB s hs.le) S' ih)) t S

/-- **Theorem (`\label{th:Bellman3}`, lower-inclusive)**: `\cB_t(S) ≼^t \cV_t(S)` for all `t`
under `IsPreorderRectangular`. -/
theorem bellman3_preLe (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E)) (ℓ : State → E)
    (T : ℕ) (hrect : IsPreorderRectangular T 𝔽 hQ C)
    (selV selB : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselB : ∀ s ≤ T, ∀ X, selB s X ∈ lpVsupSet (𝔽 s) P C X) (t : ℕ) (S : Ω → State) :
    (lpMeasCone (𝔽 t) P C).SetPreLe
      (backwardValueSet 𝔽 hQ admStep F Z ℓ T selB t S) (valueSet 𝔽 hQ admStep F Z ℓ T selV t S) :=
  valueSet_rel_backward 𝔽 hQ admStep F Z ℓ T (fun s A B ↦ (lpMeasCone (𝔽 s) P C).SetPreLe B A)
    (fun _ _ ↦ PointedCone.setPreLe_refl _ _) selV selB (fun s hs ih S' ↦
      PointedCone.setPreLe_trans
        (oneStepRecSet_mono_setPreLe 𝔽 hQ admStep F Z C hCm
          (hselB s hs.le) (hselB s hs.le) S' ih)
        (bellman2_preLe 𝔽 hQ admStep F Z C ℓ T hrect selV selB hselV hselB hs S')) t S

/-- **Theorem (`\label{th:Bellman3}`, upper-inclusive)**: `\cB_t(S) ≼*_t \cV_t(S)` for all `t`
under `IsPreorderRectangular`. -/
theorem bellman3_curlyLe (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E)) (ℓ : State → E)
    (T : ℕ) (hrect : IsPreorderRectangular T 𝔽 hQ C)
    (selV selB : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselB : ∀ s ≤ T, ∀ X, selB s X ∈ lpVsupSet (𝔽 s) P C X) (t : ℕ) (S : Ω → State) :
    (lpMeasCone (𝔽 t) P C).SetCurlyLe
      (backwardValueSet 𝔽 hQ admStep F Z ℓ T selB t S) (valueSet 𝔽 hQ admStep F Z ℓ T selV t S) :=
  valueSet_rel_backward 𝔽 hQ admStep F Z ℓ T (fun s A B ↦ (lpMeasCone (𝔽 s) P C).SetCurlyLe B A)
    (fun _ _ ↦ PointedCone.setCurlyLe_refl _ _) selV selB (fun s hs ih S' ↦
      PointedCone.setCurlyLe_trans
        (oneStepRecSet_mono_setCurlyLe 𝔽 hQ admStep F Z C hCm
          (hselB s hs.le) (hselB s hs.le) S' ih)
        (bellman2_curlyLe 𝔽 hQ admStep F Z C ℓ T hrect selV selB hselV hselB hs S')) t S

private lemma valueSet_eq_oneStepRecSet_of_salient {C : PointedCone ℝ E}
    (hCm : MeasurableSet (C : Set E)) (hC : (C : ConvexCone ℝ E).Salient) (ℓ : State → E) (T : ℕ)
    (hrect : IsPreorderRectangular T 𝔽 hQ C)
    (selV selR : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselR : ∀ s ≤ T, ∀ X, selR s X ∈ lpVsupSet (𝔽 s) P C X) {t : ℕ} (ht : t < T)
    (S : Ω → State) : valueSet 𝔽 hQ admStep F Z ℓ T selV t S =
      oneStepRecSet 𝔽 hQ admStep F Z selR t S (valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1)) := by
  refine Set.Subset.antisymm (fun V hV ↦ ?_) (fun R hR ↦ ?_)
  · obtain ⟨u, hu, X, hX, L, rfl, ⟨ht1, rfl⟩ | ⟨_, hXL⟩⟩ :=
      valueSet_split_step 𝔽 hQ admStep F Z ht selV hV
    · exact ⟨u, hu, _, hX, isPreorderRectangular_eq_of_salient hQ hCm hC hrect ht L
        (hselV (t + 1) ht1.le _) (hselR t ht.le _) (hselV t ht.le _)⟩
    · have heq : selV t (fun θ ↦ condExpQ 𝔽 hQ θ t (L : Lp E 1 P)) =
          selR t (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P)) := by
        simpa only [hXL] using invariantSup_c (𝔽 t) P hC (hselV t ht.le _) (hselR t ht.le _)
      exact ⟨u, hu, X, hX, heq⟩
  · obtain ⟨u, hu, X, hX, rfl⟩ := hR
    obtain ⟨L, hV, ⟨ht1, rfl⟩ | ⟨_, hXL⟩⟩ := valueSet_glue_step 𝔽 hQ admStep F Z ht selV hu hX
    · exact (isPreorderRectangular_eq_of_salient hQ hCm hC hrect ht L
        (hselV (t + 1) ht1.le _) (hselR t ht.le _) (hselV t ht.le _)).symm ▸ hV
    · have heq : selR t (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P)) =
          selV t (fun θ ↦ condExpQ 𝔽 hQ θ t (L : Lp E 1 P)) := by
        simpa only [hXL] using invariantSup_c (𝔽 t) P hC (hselR t ht.le _) (hselV t ht.le _)
      exact heq ▸ hV

/-- **Theorem**: When `C` is salient and `Q` satisfies
`IsPreorderRectangular`, `\cV_t(S) = \cR_t(S, \cV_{t+1}) = \cB_t(S)` for every `t < T`. -/
theorem bellman4 {C : PointedCone ℝ E} (hCm : MeasurableSet (C : Set E))
    (hC : (C : ConvexCone ℝ E).Salient) (ℓ : State → E) (T : ℕ)
    (hrect : IsPreorderRectangular T 𝔽 hQ C)
    (selV selR selB : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselR : ∀ s ≤ T, ∀ X, selR s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselB : ∀ s ≤ T, ∀ X, selB s X ∈ lpVsupSet (𝔽 s) P C X) {t : ℕ} (ht : t < T)
    (S : Ω → State) :
    valueSet 𝔽 hQ admStep F Z ℓ T selV t S =
        oneStepRecSet 𝔽 hQ admStep F Z selR t S (valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1)) ∧
      oneStepRecSet 𝔽 hQ admStep F Z selR t S (valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1)) =
        backwardValueSet 𝔽 hQ admStep F Z ℓ T selB t S := by
  have hVR := valueSet_eq_oneStepRecSet_of_salient 𝔽 hQ admStep F Z hCm hC ℓ T hrect
    selV selR hselV hselR ht S
  refine ⟨hVR, hVR.symm.trans (valueSet_rel_backward 𝔽 hQ admStep F Z ℓ T (fun _ A B ↦ A = B)
    (fun _ _ ↦ rfl) selV selB (fun s hs ih S' ↦ ?_) t S)⟩
  rw [show backwardValueSet 𝔽 hQ admStep F Z ℓ T selB (s + 1) =
      valueSet 𝔽 hQ admStep F Z ℓ T selV (s + 1) from funext fun S'' ↦ (ih S'').symm]
  exact valueSet_eq_oneStepRecSet_of_salient 𝔽 hQ admStep F Z hCm hC ℓ T hrect
    selV selB hselV hselB hs S'
end FiniteDimMDP
end MDPContext

end Papers.arxiv_2407_00266
