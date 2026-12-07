module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.SubspaceInjectivity
public import Papers.arxiv_2412_19677.RandomDuality2Layer
public import Papers.arxiv_2412_19677.RandomDuality3Layer
public import Papers.arxiv_2412_19677.MultiLayerRandomDuality
public import Papers.arxiv_2412_19677.MultiLayerLiftedDuality
public import Papers.arxiv_2412_19677.SaddlePointBridge2Layer
public import Papers.arxiv_2412_19677.SaddlePointBridge3Layer
public import Papers.arxiv_2412_19677.MultiLayerPlainBridge
public import Papers.arxiv_2412_19677.MultiLayerLiftedBridge
public import Papers.arxiv_2412_19677.LayerOneInjectivity
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# End-to-End Injectivity Capacity Upper Bounds and Constructive Non-Vacuity

Assembles the main results of Mihailo Stojnic, *"Deep ReLU networks -- injectivity capacity upper
bounds"*, `arXiv:2412.19677v1` (Sections 2–4):
1. Direct upper bounds on `injectivityCapacity` and admissible-prefix extension theorems for
   1-layer, 2-layer, 3-layer, and general `(d + 2)`-layer Gaussian ReLU networks across plain RDT
   (`rdtObjective2`, `rdtObjective3`, `rdtObjectiveMulti`, `phi0TwoBall`, `phi0ThreeBall`,
   `phi0MultiBall`) and partially lifted RDT (`plRdtObjective2`, `plRdtObjectiveMulti`,
   `phiBar0TwoScaledBall`, `phiBar0MultiScaledBall`), all unconditionally without convergence or
   inner-supremum boundedness assumptions on the saddle-point formulations.
2. Constructive analytic non-vacuity proved entirely under standard Lean axioms: a global
   lower bound on `gbar + α * fq1 gbar γ` via `fq1Bar`, strict positivity of
   `rdtObjectiveMulti .strong` and `rdtObjective2 .strong` for sufficiently large layerwise
   expansion ratios, existence of `IsInjectivelyAdmissible` architectures at every depth `L`, and
   explicit non-vacuous capacity upper-bound theorems `exists_capacity_upper_bound_two` and
   `exists_capacity_upper_bound_multi`.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_19677

/-! ### Part 1: Prefix-Extension and Injectivity Capacity Upper-Bound Theorems -/

private lemma prefixProfile_snoc_castSucc {d : ℕ} (αHid : Fin (d + 1) → ℝ) (αLast : ℝ)
    (j : Fin (d + 1)) :
    prefixProfile (Fin.snoc αHid αLast) j.castSucc = prefixProfile αHid j := by
  ext i
  induction i using Fin.cases with
  | zero => simp
  | succ k =>
    simp only [prefixProfile_succ, Fin.val_castSucc]
    let m : Fin (d + 1) := ⟨k.val, Nat.lt_of_lt_of_le k.isLt j.isLt⟩
    change Fin.snoc (α := fun _ ↦ ℝ) αHid αLast m.castSucc = αHid m
    exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) αLast αHid m

private lemma prefixProfile_snoc_last {d : ℕ} (αHid : Fin (d + 1) → ℝ) (αLast : ℝ) :
    prefixProfile (Fin.snoc αHid αLast) (Fin.last (d + 1)) =
      Fin.snoc (Fin.cons 1 αHid) αLast := by
  ext i
  induction i using Fin.cases with
  | zero =>
    have h0 : (0 : Fin (d + 3)) = (0 : Fin (d + 2)).castSucc := rfl
    rw [prefixProfile_zero, h0, Fin.snoc_castSucc, Fin.cons_zero]
  | succ k =>
    rw [prefixProfile_succ]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ k.isLt) with hk | hk
    · have hk' : k.val = d + 1 := by simpa using hk
      have hs : k.succ = Fin.last (d + 2) := Fin.ext (by simp [hk'])
      have hidx : (⟨k.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt)
          (Fin.last (d + 1)).isLt⟩ : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext hk'
      rw [hidx, Fin.snoc_last (α := fun _ ↦ ℝ), hs]
      exact (Fin.snoc_last (α := fun _ ↦ ℝ) αLast (Fin.cons 1 αHid)).symm
    · have hk' : k.val < d + 1 := by simpa using hk
      let m : Fin (d + 1) := ⟨k.val, hk'⟩
      have hs : k.succ = m.succ.castSucc := Fin.ext rfl
      change Fin.snoc (α := fun _ ↦ ℝ) αHid αLast m.castSucc =
        Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons 1 αHid) αLast k.succ
      rw [hs, Fin.snoc_castSucc (α := fun _ ↦ ℝ), Fin.snoc_castSucc (α := fun _ ↦ ℝ),
        Fin.cons_succ]

private lemma prefixProfile_elim0_singleton (α₁ : ℝ) :
    Fin.snoc (Fin.cons 1 (Fin.elim0 : Fin 0 → ℝ)) α₁ = ![1, α₁] := by
  ext i; fin_cases i <;> rfl

public section

/-- Any `α₁ > 6 / (1 + fq2 1)` bounds `injectivityCapacity (Fin.elim0 : Fin 0 → ℝ)` above. -/
theorem injectivityCapacity_singleton_le_of_gt {α₁ : ℝ} (hα₁ : 6 / (1 + fq2 1) < α₁) :
    injectivityCapacity (Fin.elim0 : Fin 0 → ℝ) ≤ α₁ := by
  have h1fq2 : 0 < 1 + fq2 1 := one_add_fq2_one_pos
  have hα₁_pos : 0 < α₁ := lt_trans (div_pos (by norm_num) h1fq2) hα₁
  have h0 : IsInjectivelyAdmissible (Fin.elim0 : Fin 0 → ℝ) :=
    (isInjectivelyAdmissible_iff _).mpr fun k ↦ k.elim0
  obtain ⟨m, hm_prop, _⟩ :=
    exists_proportionalRegime_snoc_of_isInjectivelyAdmissible h0 hα₁_pos.le
  rw [prefixProfile_elim0_singleton] at hm_prop
  exact injectivityCapacity_le_of_isTypicallyInjective hα₁_pos
    (by simpa [prefixProfile_elim0_singleton] using hm_prop)
    (tendsto_isInjective_oneLayer α₁ hα₁ hm_prop)

/-- Explicit 1-layer injectivity capacity upper bound `6 / (1 + fq2 1)` on
`injectivityCapacity ![]`. -/
theorem injectivityCapacity_singleton_le :
    injectivityCapacity (Fin.elim0 : Fin 0 → ℝ) ≤ 6 / (1 + fq2 1) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have h1 : injectivityCapacity (Fin.elim0 : Fin 0 → ℝ) ≤ 6 / (1 + fq2 1) + ε / 2 :=
    injectivityCapacity_singleton_le_of_gt (by linarith)
  linarith

/-- Extending an injectively admissible `(d + 1)`-layer profile `αHid` by `αLast > 0` preserves
`IsInjectivelyAdmissible` whenever `0 < rdtObjectiveMulti .strong αHid αLast`. -/
theorem isInjectivelyAdmissible_snoc_of_rdtObjectiveMulti_pos {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} (hAdm : IsInjectivelyAdmissible αHid)
    (hαHid : ∀ i, 0 < αHid i) {αLast : ℝ} (hαLast : 0 < αLast)
    (hpos : 0 < rdtObjectiveMulti .strong αHid αLast) :
    IsInjectivelyAdmissible (Fin.snoc αHid αLast) := by
  rw [isInjectivelyAdmissible_iff]
  intro k
  induction k using Fin.lastCases with
  | last =>
    obtain ⟨m, hm_prop, hm_prev⟩ :=
      exists_proportionalRegime_snoc_of_isInjectivelyAdmissible hAdm hαLast.le
    have hinj : IsTypicallyInjective m := by
      rw [← isTypicallyInjectiveByMode_strong]
      exact isTypicallyInjectiveByMode_multi_of_rdtObjectiveMulti_pos .strong hαHid hαLast hm_prop
        (hm_prev.isTypicallyInjectiveByMode .strong) hpos
    refine ⟨m, ?_, hinj⟩
    simpa only [Fin.val_last, prefixProfile_snoc_last] using hm_prop
  | cast j =>
    obtain ⟨m, hm_prop, hm_inj⟩ := (isInjectivelyAdmissible_iff αHid).mp hAdm j
    refine ⟨m, ?_, hm_inj⟩
    simpa only [Fin.val_castSucc, prefixProfile_snoc_castSucc] using hm_prop

/-- Extending an injectively admissible `(d + 1)`-layer profile `αHid` by `αLast > 0` preserves
`IsInjectivelyAdmissible` whenever `0 < plRdtObjectiveMulti .strong αHid αLast`. -/
theorem isInjectivelyAdmissible_snoc_of_plRdtObjectiveMulti_pos {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} (hAdm : IsInjectivelyAdmissible αHid)
    (hαHid : ∀ i, 0 < αHid i) {αLast : ℝ} (hαLast : 0 < αLast)
    (hpos : 0 < plRdtObjectiveMulti .strong αHid αLast) :
    IsInjectivelyAdmissible (Fin.snoc αHid αLast) := by
  rw [isInjectivelyAdmissible_iff]
  intro k
  induction k using Fin.lastCases with
  | last =>
    obtain ⟨m, hm_prop, hm_prev⟩ :=
      exists_proportionalRegime_snoc_of_isInjectivelyAdmissible hAdm hαLast.le
    have hinj : IsTypicallyInjective m := by
      rw [← isTypicallyInjectiveByMode_strong]
      exact isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMulti_pos .strong hαHid hαLast
        hm_prop (hm_prev.isTypicallyInjectiveByMode .strong) hpos
    refine ⟨m, ?_, hinj⟩
    simpa only [Fin.val_last, prefixProfile_snoc_last] using hm_prop
  | cast j =>
    obtain ⟨m, hm_prop, hm_inj⟩ := (isInjectivelyAdmissible_iff αHid).mp hAdm j
    refine ⟨m, ?_, hm_inj⟩
    simpa only [Fin.val_castSucc, prefixProfile_snoc_castSucc] using hm_prop

/-- **Theorem 1 (`thm:thm1`, `(eq:ta17)`) capacity bound:** if `![α₁]` is injectively admissible,
`0 < α₂`, and a proportional `(1, α₁, α₂)` regime with typically injective first-layer prefix has
convergent `𝔼[fRd2Ball]` and `0 < phi0TwoBall`, then `injectivityCapacity ![α₁] ≤ α₂`. -/
theorem injectivityCapacity_two_le_of_phi0_2Ball_pos {α₁ α₂ R₁ R₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hR₁ : 2 * (√α₁ + 1) < R₁) (hR₂ : 2 * R₁ * (√α₂ + √α₁) < R₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hPrev : IsTypicallyInjective (fun n j ↦ m n j.castSucc))
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, fRd2Ball .strong R₁ R₂ G
      ∂gaussianDual2Measure (m n 0) (m n 1) (m n 2)) atTop (nhds L))
    (hphi : 0 < phi0TwoBall .strong R₁ R₂ m) :
    injectivityCapacity ![α₁] ≤ α₂ := by
  have hm_snoc : IsProportionalRegime m (Fin.snoc (Fin.cons 1 ![α₁]) α₂) := by
    rwa [show Fin.snoc (Fin.cons (1 : ℝ) ![α₁]) α₂ = ![1, α₁, α₂] by ext i; fin_cases i <;> rfl]
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_two_of_phi0_2Ball_pos .strong hα₁ hα₂ hR₁ hR₂ hprop
      (hPrev.isTypicallyInjectiveByMode .strong) hconv hphi
  exact injectivityCapacity_le_of_isTypicallyInjective hα₂ hm_snoc hinj

/-- **2-layer plain RDT capacity bound (`(eq:hrd16)`–`(eq:hrd17)`):** if `![α₁]` is injectively
admissible and `0 < rdtObjective2 .strong α₁ α₂`, then `injectivityCapacity ![α₁] ≤ α₂`. -/
theorem injectivityCapacity_two_le_of_rdtObjective2_pos {α₁ α₂ : ℝ}
    (hAdm : IsInjectivelyAdmissible ![α₁]) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hpos : 0 < rdtObjective2 .strong α₁ α₂) :
    injectivityCapacity ![α₁] ≤ α₂ := by
  obtain ⟨m, hm_prop, hm_prev⟩ :=
    exists_proportionalRegime_snoc_of_isInjectivelyAdmissible hAdm hα₂.le
  have hm3 : IsProportionalRegime m ![1, α₁, α₂] := by
    rwa [show Fin.snoc (Fin.cons (1 : ℝ) ![α₁]) α₂ = ![1, α₁, α₂] by
      ext i; fin_cases i <;> rfl] at hm_prop
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_two_of_rdtObjective2_pos .strong hα₁ hα₂ hm3
      (hm_prev.isTypicallyInjectiveByMode .strong) hpos
  exact injectivityCapacity_le_of_isTypicallyInjective hα₂ hm_prop hinj

/-- **2-layer partially lifted RDT capacity bound (`(eq:plhrd16a0)`–`(eq:plhrd17)`):** if `![α₁]`
is injectively admissible and `0 < plRdtObjective2 .strong α₁ α₂`, then
`injectivityCapacity ![α₁] ≤ α₂`. -/
theorem injectivityCapacity_two_le_of_plRdtObjective2_pos {α₁ α₂ : ℝ}
    (hAdm : IsInjectivelyAdmissible ![α₁]) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hpos : 0 < plRdtObjective2 .strong α₁ α₂) :
    injectivityCapacity ![α₁] ≤ α₂ := by
  obtain ⟨m, hm_prop, hm_prev⟩ :=
    exists_proportionalRegime_snoc_of_isInjectivelyAdmissible hAdm hα₂.le
  have hm3 : IsProportionalRegime m ![1, α₁, α₂] := by
    rwa [show Fin.snoc (Fin.cons (1 : ℝ) ![α₁]) α₂ = ![1, α₁, α₂] by
      ext i; fin_cases i <;> rfl] at hm_prop
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_two_of_plRdtObjective2_pos .strong hα₁ hα₂ hm3
      (hm_prev.isTypicallyInjectiveByMode .strong) hpos
  exact injectivityCapacity_le_of_isTypicallyInjective hα₂ hm_prop hinj

/-- **Theorem 2 (`thm:3laythm1`, `(eq:3layta17)`) capacity bound:** if a proportional `(1, α₁, α₂,
α₃)` regime with typically injective 2-layer prefix has convergent `𝔼[fRd3Ball]` and
`0 < phi0ThreeBall`, then `injectivityCapacity ![α₁, α₂] ≤ α₃`. -/
theorem injectivityCapacity_three_le_of_phi0_3Ball_pos {α₁ α₂ α₃ R₁ R₂ R₃ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hR₁ : 2 * (√α₁ + 1) < R₁) (hR₂ : 2 * R₁ * (√α₂ + √α₁) < R₂)
    (hR₃ : 2 * R₂ * (√α₃ + √α₂) < R₃)
    {m : ℕ → Fin 4 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃])
    (hPrev : IsTypicallyInjective (fun n j ↦ m n j.castSucc))
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, fRd3Ball .strong R₁ R₂ R₃ G
      ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)) atTop (nhds L))
    (hphi : 0 < phi0ThreeBall .strong R₁ R₂ R₃ m) :
    injectivityCapacity ![α₁, α₂] ≤ α₃ := by
  have hm_snoc : IsProportionalRegime m (Fin.snoc (Fin.cons 1 ![α₁, α₂]) α₃) := by
    rwa [show Fin.snoc (Fin.cons (1 : ℝ) ![α₁, α₂]) α₃ = ![1, α₁, α₂, α₃] by
      ext i; fin_cases i <;> rfl]
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_three_of_phi0_3Ball_pos .strong hα₁ hα₂ hα₃ hR₁ hR₂ hR₃
      hprop (hPrev.isTypicallyInjectiveByMode .strong) hconv hphi
  exact injectivityCapacity_le_of_isTypicallyInjective hα₃ hm_snoc hinj

/-- **3-layer plain RDT capacity bound (`(eq:3layhrd16)`–`(eq:3layhrd17)`):** if `![α₁, α₂]` is
injectively admissible and `0 < rdtObjective3 .strong α₁ α₂ α₃`, then
`injectivityCapacity ![α₁, α₂] ≤ α₃`. -/
theorem injectivityCapacity_three_le_of_rdtObjective3_pos {α₁ α₂ α₃ : ℝ}
    (hAdm : IsInjectivelyAdmissible ![α₁, α₂]) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hpos : 0 < rdtObjective3 .strong α₁ α₂ α₃) :
    injectivityCapacity ![α₁, α₂] ≤ α₃ := by
  obtain ⟨m, hm_prop, hm_prev⟩ :=
    exists_proportionalRegime_snoc_of_isInjectivelyAdmissible hAdm hα₃.le
  have hm4 : IsProportionalRegime m ![1, α₁, α₂, α₃] := by
    rwa [show Fin.snoc (Fin.cons (1 : ℝ) ![α₁, α₂]) α₃ = ![1, α₁, α₂, α₃] by
      ext i; fin_cases i <;> rfl] at hm_prop
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_three_of_rdtObjective3_pos .strong hα₁ hα₂ hα₃ hm4
      (hm_prev.isTypicallyInjectiveByMode .strong) hpos
  exact injectivityCapacity_le_of_isTypicallyInjective hα₃ hm_prop hinj

/-- **Multi-layer random duality capacity bound (Section 3.2):** if a proportional regime with
typically injective `(d + 1)`-layer prefix has convergent `𝔼[fRdMultiBall]` and
`0 < phi0MultiBall`, then `injectivityCapacity αHid ≤ αLast`. -/
theorem injectivityCapacity_multi_le_of_phi0_MultiBall_pos {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} {αLast : ℝ} {R : Fin (d + 2) → ℝ}
    (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast) (hR0 : 2 * (√(αHid 0) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1), 2 * R i.castSucc *
      (√((Fin.snoc (Fin.cons (1 : ℝ) αHid : Fin (d + 2) → ℝ) αLast : Fin (d + 3) → ℝ)
          i.succ.succ) +
        √((Fin.snoc (Fin.cons (1 : ℝ) αHid : Fin (d + 2) → ℝ) αLast : Fin (d + 3) → ℝ)
          i.succ.castSucc)) < R i.succ)
    {m : ℕ → Fin (d + 3) → ℕ}
    (hprop : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αHid) αLast))
    (hPrev : IsTypicallyInjective (fun n j ↦ m n j.castSucc))
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, fRdMultiBall .strong R (m n) G
      ∂gaussianDualMultiMeasure (m n)) atTop (nhds L))
    (hphi : 0 < phi0MultiBall .strong R m) :
    injectivityCapacity αHid ≤ αLast := by
  let α : Fin (d + 3) → ℝ := Fin.snoc (Fin.cons 1 αHid) αLast
  have hα : ∀ j : Fin (d + 3), 0 < α j := fun j ↦
    Fin.lastCases (by simpa [α] using hαLast)
      (fun k ↦ by simpa [α] using Fin.cases zero_lt_one hαHid k) j
  have hα1 : α 1 = αHid 0 := by
    have h1 : (1 : Fin (d + 3)) = (0 : Fin (d + 1)).succ.castSucc := rfl
    dsimp [α]; rw [h1, Fin.snoc_castSucc, Fin.cons_succ]
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_multi_of_phi0_MultiBall_pos .strong hα (hα1 ▸ hR0) hRsucc
      hprop (hPrev.isTypicallyInjectiveByMode .strong) hconv hphi
  exact injectivityCapacity_le_of_isTypicallyInjective hαLast hprop hinj

/-- **Multi-layer plain RDT capacity bound (`(eq:3layhrd18)`–`(eq:3layhrd20)`):** if `αHid` is
injectively admissible and `0 < rdtObjectiveMulti .strong αHid αLast`, then
`injectivityCapacity αHid ≤ αLast`. -/
theorem injectivityCapacity_multi_le_of_rdtObjectiveMulti_pos {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} (hAdm : IsInjectivelyAdmissible αHid)
    (hαHid : ∀ i, 0 < αHid i) {αLast : ℝ} (hαLast : 0 < αLast)
    (hpos : 0 < rdtObjectiveMulti .strong αHid αLast) :
    injectivityCapacity αHid ≤ αLast := by
  obtain ⟨m, hm_prop, hm_prev⟩ :=
    exists_proportionalRegime_snoc_of_isInjectivelyAdmissible hAdm hαLast.le
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_multi_of_rdtObjectiveMulti_pos .strong hαHid hαLast hm_prop
      (hm_prev.isTypicallyInjectiveByMode .strong) hpos
  exact injectivityCapacity_le_of_isTypicallyInjective hαLast hm_prop hinj

/-- **Multi-layer Theorem 3 capacity bound (Section 4.2):** if `liftedDualPotMulti` converges for
all normalized radii in `(0, R]` with `0 < phiBar0MultiScaledBall`, then
`injectivityCapacity αHid ≤ αLast`. -/
theorem injectivityCapacity_multi_le_of_phiBar0_MultiScaledBall_pos {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} {αLast c₃ : ℝ} {R : Fin (d + 2) → ℝ}
    (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast) (hc₃ : 0 < c₃)
    (hR0 : 2 * (√(αHid 0) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1), 2 * R i.castSucc *
      (√((Fin.snoc (Fin.cons (1 : ℝ) αHid : Fin (d + 2) → ℝ) αLast : Fin (d + 3) → ℝ)
          i.succ.succ) +
        √((Fin.snoc (Fin.cons (1 : ℝ) αHid : Fin (d + 2) → ℝ) αLast : Fin (d + 3) → ℝ)
          i.succ.castSucc)) < R i.succ)
    {m : ℕ → Fin (d + 3) → ℕ}
    (hprop : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αHid) αLast))
    (hPrev : IsTypicallyInjective (fun n j ↦ m n j.castSucc))
    (hconv : ∀ rHid : Fin (d + 1) → ℝ, (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) →
      ∃ L : ℝ, Tendsto (liftedDualPotMulti .strong R c₃ rHid m) atTop (𝓝 L))
    (hphi : 0 < phiBar0MultiScaledBall .strong R m c₃) :
    injectivityCapacity αHid ≤ αLast := by
  let α : Fin (d + 3) → ℝ := Fin.snoc (Fin.cons 1 αHid) αLast
  have hα : ∀ j : Fin (d + 3), 0 < α j := fun j ↦
    Fin.lastCases (by simpa [α] using hαLast)
      (fun k ↦ by simpa [α] using Fin.cases zero_lt_one hαHid k) j
  have hα1 : α 1 = αHid 0 := by
    have h1 : (1 : Fin (d + 3)) = (0 : Fin (d + 1)).succ.castSucc := rfl
    dsimp [α]; rw [h1, Fin.snoc_castSucc, Fin.cons_succ]
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_multi_of_phiBar0_MultiScaledBall_pos .strong hα (hα1 ▸ hR0)
      hRsucc hc₃ hprop (hPrev.isTypicallyInjectiveByMode .strong) hconv hphi
  exact injectivityCapacity_le_of_isTypicallyInjective hαLast hprop hinj

/-- **Multi-layer partially lifted RDT capacity bound (`(eq:pl3layhrd18)`–`(eq:pl3layhrd20)`):**
if `αHid` is injectively admissible and `0 < plRdtObjectiveMulti .strong αHid αLast`, then
`injectivityCapacity αHid ≤ αLast`. -/
theorem injectivityCapacity_multi_le_of_plRdtObjectiveMulti_pos {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} (hAdm : IsInjectivelyAdmissible αHid)
    (hαHid : ∀ i, 0 < αHid i) {αLast : ℝ} (hαLast : 0 < αLast)
    (hpos : 0 < plRdtObjectiveMulti .strong αHid αLast) :
    injectivityCapacity αHid ≤ αLast := by
  obtain ⟨m, hm_prop, hm_prev⟩ :=
    exists_proportionalRegime_snoc_of_isInjectivelyAdmissible hAdm hαLast.le
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMulti_pos .strong hαHid hαLast hm_prop
      (hm_prev.isTypicallyInjectiveByMode .strong) hpos
  exact injectivityCapacity_le_of_isTypicallyInjective hαLast hm_prop hinj

end

/-! ### Part 2: Analytic Lower Bound on `fq1`, `rdtObjectiveMulti` Positivity, and Non-Vacuity -/

private lemma fq1Bar_ge_neg_sq_div_four {g₁ h₂ gbar γ : ℝ} (hgbar : 0 < gbar)
    (hden : 0 < 1 + 4 * γ * gbar) (hγ : 0 < γ) :
    -(h₂ ^ 2 / (4 * γ)) ≤ fq1Bar g₁ h₂ gbar γ := by
  rw [← sInf_fq1InnerObj_eq_fq1Bar g₁ h₂ hgbar hden]
  refine le_csInf ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨z, rfl⟩
  rw [fq1InnerObj_def]
  rcases le_or_gt z 0 with hz | hz
  · rw [relu_of_nonpos hz, zero_mul, zero_pow two_ne_zero, mul_zero, add_zero, add_zero]
    exact le_trans (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
      (div_nonneg (sq_nonneg _) (by positivity))
  · rw [relu_of_nonneg hz.le]
    have hq1 : 0 ≤ (g₁ - z) ^ 2 / (4 * gbar) := div_nonneg (sq_nonneg _) (by positivity)
    have hq2 : 0 ≤ γ * (z + h₂ / (2 * γ)) ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
    have hexp : γ * (z + h₂ / (2 * γ)) ^ 2 = z * h₂ + γ * z ^ 2 + h₂ ^ 2 / (4 * γ) := by
      field_simp [hγ.ne']; ring
    linarith

private lemma setIntegral_Ioi_zero_gaussianReal_one :
    ∫ _ in Set.Ioi (0 : ℝ), (1 : ℝ) ∂(gaussianReal 0 1) = 1 / 2 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
  have hneg : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) := by
    simpa [Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, hpre] using
      congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ioi (0 : ℝ))) hmap
  have hzero : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
    have hac := gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    simp [Measure.real, hac Real.volume_singleton]
  have hunion : Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi (0 : ℝ) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
      iff_true]
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h
  have hd1 : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := Set.disjoint_singleton_right.mpr (by simp)
  have hd2 : Disjoint (Set.Iio (0 : ℝ) ∪ {0}) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h2 h1,
      Set.disjoint_singleton_left.mpr (by simp)⟩
  have htot : (gaussianReal 0 1).real (Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi (0 : ℝ)) = 1 := by
    rw [hunion]; simp [Measure.real]
  rw [measureReal_union hd2 measurableSet_Ioi,
    measureReal_union hd1 (measurableSet_singleton 0), hneg, hzero, add_zero] at htot
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  change (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) = 1 / 2
  linarith

private lemma setIntegral_Ioi_zero_sq_gaussianReal :
    ∫ g in Set.Ioi (0 : ℝ), g ^ 2 ∂(gaussianReal 0 1) = 1 / 2 := by
  let μ := gaussianReal 0 1
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) μ μ :=
    ⟨measurable_neg, by simpa [μ] using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))⟩
  have hind_neg : ∫ g, (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ 2) (-g) ∂μ =
      ∫ g, (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ 2) g ∂μ := by
    have hae : AEStronglyMeasurable
        (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y ^ 2) x) μ :=
      ((measurable_id.pow_const 2).indicator measurableSet_Ioi).aestronglyMeasurable
    have heq := integral_map measurable_neg.aemeasurable (hmp.map_eq.symm ▸ hae)
    change ∫ g, (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y ^ 2) g
        ∂(Measure.map (fun x : ℝ ↦ -x) μ) =
      ∫ g, (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ 2) (-g) ∂μ at heq
    rw [hmp.map_eq] at heq
    exact heq.symm
  have hIio_eq : ∫ g in Set.Iio (0 : ℝ), g ^ 2 ∂μ = ∫ g in Set.Ioi (0 : ℝ), g ^ 2 ∂μ := by
    have heq : (fun g : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ 2) (-g)) =
        (Set.Iio (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ 2) := by
      ext g; by_cases hg : g < 0 <;> simp [hg]
    rwa [heq, integral_indicator measurableSet_Iio,
      integral_indicator measurableSet_Ioi] at hind_neg
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hsq_val : ∫ x : ℝ, x ^ 2 ∂μ = 1 := by
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
    simpa [μ] using hvar
  have hIic : ∫ x in Set.Iic (0 : ℝ), x ^ 2 ∂μ = ∫ x in Set.Iio (0 : ℝ), x ^ 2 ∂μ := by
    have hs : (Set.Iic (0 : ℝ)) =ᵐ[μ] (Set.Iio (0 : ℝ) : Set ℝ) := by
      have hac : μ {0} = 0 :=
        gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) Real.volume_singleton
      rw [Filter.eventuallyEqSet_iff, ae_iff]
      have hsub : {x : ℝ | ¬ (x ∈ Set.Iic (0 : ℝ) ↔ x ∈ Set.Iio (0 : ℝ))} ⊆ {0} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff] at hx ⊢
        by_contra hx0
        exact hx ⟨fun h ↦ lt_of_le_of_ne h hx0, le_of_lt⟩
      exact measure_mono_null hsub hac
    exact setIntegral_congr_set hs
  have hsplit := setIntegral_union (Set.Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
    hsq_int.integrableOn hsq_int.integrableOn (μ := μ)
  rw [Set.Iic_union_Ioi, setIntegral_univ, hsq_val, hIic, hIio_eq] at hsplit
  change ∫ g in Set.Ioi (0 : ℝ), g ^ 2 ∂μ = 1 / 2
  linarith

private lemma fq1_analytic_lower_bound {α gbar γ : ℝ}
    (hα : 0 < α) (hgbar : 0 < gbar) (hγ : 0 < γ) :
    √(α / 2) - (α + 1) / (4 * γ) ≤ gbar + α * fq1 gbar γ := by
  let μ := gaussianReal 0 1
  let D : ℝ := 1 + 4 * γ * gbar
  have hD : 0 < D := by dsimp [D]; positivity
  let M : ℝ × ℝ → ℝ := fun p ↦
    if 0 < p.1 then (γ * p.1 ^ 2 - gbar * p.2 ^ 2 + p.1 * p.2) / D
    else -(p.2 ^ 2 / (4 * γ))
  have hpt : ∀ p : ℝ × ℝ, M p ≤ fq1Bar p.1 p.2 gbar γ := by
    intro ⟨g₁, h₂⟩
    by_cases hg₁ : 0 < g₁
    · simp only [M, hg₁, ↓reduceIte]
      rw [fq1Bar_def, ite_eq_right (not_le_of_gt hg₁)]
      have hrl : relu (g₁ - 2 * h₂ * gbar) ^ 2 ≤ (g₁ - 2 * h₂ * gbar) ^ 2 := by
        rcases le_total (g₁ - 2 * h₂ * gbar) 0 with h | h <;> simp [relu_def, h, sq_nonneg]
      have hdiv : relu (g₁ - 2 * h₂ * gbar) ^ 2 / (4 * gbar * D) ≤
          (g₁ - 2 * h₂ * gbar) ^ 2 / (4 * gbar * D) :=
        div_le_div_of_nonneg_right hrl (by positivity)
      have hid : g₁ ^ 2 / (4 * gbar) - (g₁ - 2 * h₂ * gbar) ^ 2 / (4 * gbar * D) =
          (γ * g₁ ^ 2 - gbar * h₂ ^ 2 + g₁ * h₂) / D := by
        dsimp [D]; field_simp [hgbar.ne', hD.ne']; ring
      change _ ≤ g₁ ^ 2 / (4 * gbar) - relu (g₁ - 2 * h₂ * gbar) ^ 2 / (4 * gbar * D)
      linarith
    · simp only [M, hg₁, ↓reduceIte]
      exact fq1Bar_ge_neg_sq_div_four hgbar hD hγ
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hM_meas : Measurable M := by
    dsimp [M]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ ?_
    · exact (((measurable_const.mul (measurable_fst.pow_const 2)).sub
        (measurable_const.mul (measurable_snd.pow_const 2))).add
        (measurable_fst.mul measurable_snd)).div_const D
    · exact ((measurable_snd.pow_const 2).div_const (4 * γ)).neg
  have hM_int : Integrable M (μ.prod μ) := by
    let c₁ : ℝ := (γ + 1 / 2) / D
    let c₂ : ℝ := (gbar + 1 / 2) / D + 1 / (4 * γ)
    have hdom : Integrable (fun p : ℝ × ℝ ↦ c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2) (μ.prod μ) :=
      ((hsq_int.const_mul c₁).comp_fst μ).add ((hsq_int.const_mul c₂).comp_snd μ)
    refine Integrable.mono' hdom hM_meas.aestronglyMeasurable
      (Eventually.of_forall fun ⟨g₁, h₂⟩ ↦ ?_)
    rw [Real.norm_eq_abs]
    have hc1_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
    have hcross : |g₁ * h₂| ≤ (g₁ ^ 2 + h₂ ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (g₁ + h₂), sq_nonneg (g₁ - h₂)]
    by_cases hg₁ : 0 < g₁
    · simp only [M, hg₁, ↓reduceIte, abs_div, abs_of_pos hD]
      have hnum : |γ * g₁ ^ 2 - gbar * h₂ ^ 2 + g₁ * h₂| ≤
          γ * g₁ ^ 2 + gbar * h₂ ^ 2 + (g₁ ^ 2 + h₂ ^ 2) / 2 := by
        have h1 : |γ * g₁ ^ 2 - gbar * h₂ ^ 2| ≤ γ * g₁ ^ 2 + gbar * h₂ ^ 2 := by
          rw [sub_eq_add_neg]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_neg, abs_of_nonneg (mul_nonneg hγ.le (sq_nonneg g₁)),
            abs_of_nonneg (mul_nonneg hgbar.le (sq_nonneg h₂))]
        exact (abs_add_le _ _).trans (add_le_add h1 hcross)
      have hdiv := div_le_div_of_nonneg_right hnum hD.le
      have h1 : (γ * g₁ ^ 2 + gbar * h₂ ^ 2 + (g₁ ^ 2 + h₂ ^ 2) / 2) / D ≤
          c₁ * g₁ ^ 2 + c₂ * h₂ ^ 2 := by
        have hle2 : (gbar + 1 / 2) / D ≤ c₂ := by
          dsimp [c₂]; linarith [div_nonneg one_pos.le (by positivity : 0 ≤ 4 * γ)]
        calc (γ * g₁ ^ 2 + gbar * h₂ ^ 2 + (g₁ ^ 2 + h₂ ^ 2) / 2) / D
            = c₁ * g₁ ^ 2 + ((gbar + 1 / 2) / D) * h₂ ^ 2 := by dsimp [c₁]; ring
          _ ≤ c₁ * g₁ ^ 2 + c₂ * h₂ ^ 2 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hle2 (sq_nonneg _))
      exact hdiv.trans h1
    · simp only [M, hg₁, ↓reduceIte, abs_neg]
      rw [abs_of_nonneg (div_nonneg (sq_nonneg h₂) (by positivity))]
      have hle2 : 1 / (4 * γ) ≤ c₂ := by
        dsimp [c₂]; linarith [div_nonneg (by positivity : 0 ≤ gbar + 1 / 2) hD.le]
      calc h₂ ^ 2 / (4 * γ) = (1 / (4 * γ)) * h₂ ^ 2 := by ring
        _ ≤ c₂ * h₂ ^ 2 := mul_le_mul_of_nonneg_right hle2 (sq_nonneg _)
        _ ≤ c₁ * g₁ ^ 2 + c₂ * h₂ ^ 2 := le_add_of_nonneg_left (mul_nonneg hc1_nn (sq_nonneg _))
  have hid_int : Integrable (fun x : ℝ ↦ x) μ :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have hid_val : ∫ x : ℝ, x ∂μ = 0 := integral_id_gaussianReal (μ := 0) (v := 1)
  have hsq_val : ∫ x : ℝ, x ^ 2 ∂μ = 1 := by
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
    simpa [μ] using hvar
  have hinner : ∀ g₁ : ℝ, ∫ h₂ : ℝ, M (g₁, h₂) ∂μ =
      if 0 < g₁ then (γ * g₁ ^ 2 - gbar) / D else -(1 / (4 * γ)) := by
    intro g₁
    by_cases hg₁ : 0 < g₁
    · simp only [M, hg₁, ↓reduceIte]
      have h1 : Integrable (fun _ : ℝ ↦ γ * g₁ ^ 2) μ := integrable_const _
      have h2 : Integrable (fun h₂ : ℝ ↦ gbar * h₂ ^ 2) μ := hsq_int.const_mul gbar
      have h3 : Integrable (fun h₂ : ℝ ↦ g₁ * h₂) μ := hid_int.const_mul g₁
      have h12 : Integrable (fun h₂ : ℝ ↦ γ * g₁ ^ 2 - gbar * h₂ ^ 2) μ := h1.sub h2
      rw [integral_div]
      change (∫ h₂ : ℝ, (γ * g₁ ^ 2 - gbar * h₂ ^ 2) + g₁ * h₂ ∂μ) / D = _
      rw [integral_add h12 h3]
      have hs12 : ∫ h₂ : ℝ, γ * g₁ ^ 2 - gbar * h₂ ^ 2 ∂μ = γ * g₁ ^ 2 - gbar := by
        change ∫ h₂ : ℝ, (fun _ ↦ γ * g₁ ^ 2) h₂ - (fun h₂ ↦ gbar * h₂ ^ 2) h₂ ∂μ = _
        rw [integral_sub h1 h2, integral_const, probReal_univ, one_smul, integral_const_mul,
          hsq_val, mul_one]
      rw [hs12, integral_const_mul, hid_val, mul_zero, add_zero]
    · simp only [M, hg₁, ↓reduceIte]
      rw [integral_neg, integral_div, hsq_val]
  have hM_val : ∫ p : ℝ × ℝ, M p ∂(μ.prod μ) = (γ - gbar) / (2 * D) - 1 / (8 * γ) := by
    rw [integral_prod _ hM_int]
    simp_rw [hinner]
    have houter_meas : Measurable
        (fun g₁ : ℝ ↦ if 0 < g₁ then (γ * g₁ ^ 2 - gbar) / D else -(1 / (4 * γ))) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        ((((measurable_id.pow_const 2).const_mul γ).sub_const gbar).div_const D)
        measurable_const
    have houter_int : Integrable
        (fun g₁ : ℝ ↦ if 0 < g₁ then (γ * g₁ ^ 2 - gbar) / D else -(1 / (4 * γ))) μ := by
      have hdom : Integrable (fun g₁ : ℝ ↦ (γ / D) * g₁ ^ 2 + (gbar / D + 1 / (4 * γ))) μ :=
        (hsq_int.const_mul (γ / D)).add (integrable_const _)
      refine Integrable.mono' hdom houter_meas.aestronglyMeasurable
        (Eventually.of_forall fun g₁ ↦ ?_)
      rw [Real.norm_eq_abs]
      split_ifs with hg₁
      · rw [abs_div, abs_of_pos hD]
        have h1 : |γ * g₁ ^ 2 - gbar| ≤ γ * g₁ ^ 2 + gbar := by
          rw [sub_eq_add_neg]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_neg, abs_of_nonneg (mul_nonneg hγ.le (sq_nonneg g₁)), abs_of_pos hgbar]
        calc |γ * g₁ ^ 2 - gbar| / D ≤ (γ * g₁ ^ 2 + gbar) / D :=
              div_le_div_of_nonneg_right h1 hD.le
          _ ≤ (γ / D) * g₁ ^ 2 + (gbar / D + 1 / (4 * γ)) := by
              have h4 : 0 ≤ 1 / (4 * γ) := by positivity
              linarith [show (γ * g₁ ^ 2 + gbar) / D = (γ / D) * g₁ ^ 2 + gbar / D by ring]
      · rw [abs_neg, abs_of_nonneg (by positivity)]
        have h1 : 0 ≤ (γ / D) * g₁ ^ 2 + gbar / D := by positivity
        linarith
    have hsplit := setIntegral_union (Set.Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
      houter_int.integrableOn houter_int.integrableOn (μ := μ)
    rw [Set.Iic_union_Ioi, setIntegral_univ] at hsplit
    have hIoi : ∫ g₁ in Set.Ioi (0 : ℝ),
        (if 0 < g₁ then (γ * g₁ ^ 2 - gbar) / D else -(1 / (4 * γ))) ∂μ =
        (γ - gbar) / (2 * D) := by
      have hcongr : Set.EqOn
          (fun g₁ : ℝ ↦ if 0 < g₁ then (γ * g₁ ^ 2 - gbar) / D else -(1 / (4 * γ)))
          (fun g₁ : ℝ ↦ (γ / D) * g₁ ^ 2 - (gbar / D) * 1) (Set.Ioi 0) := fun g₁ hg₁ ↦ by
        simp only [Set.mem_Ioi.mp hg₁, ↓reduceIte]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      have h1 : Integrable (fun x : ℝ ↦ (γ / D) * x ^ 2) μ := hsq_int.const_mul (γ / D)
      have h2 : Integrable (fun _ : ℝ ↦ (gbar / D) * (1 : ℝ)) μ := integrable_const _
      rw [integral_sub h1.integrableOn h2.integrableOn]
      have ha : ∫ g₁ in Set.Ioi (0 : ℝ), (γ / D) * g₁ ^ 2 ∂μ = (γ / D) * (1 / 2) := by
        rw [integral_const_mul, setIntegral_Ioi_zero_sq_gaussianReal]
      have hb : ∫ _ in Set.Ioi (0 : ℝ), (gbar / D) * (1 : ℝ) ∂μ = (gbar / D) * (1 / 2) := by
        rw [integral_const_mul, setIntegral_Ioi_zero_gaussianReal_one]
      rw [ha, hb]
      field_simp [hD.ne']
    have hIic : ∫ g₁ in Set.Iic (0 : ℝ),
        (if 0 < g₁ then (γ * g₁ ^ 2 - gbar) / D else -(1 / (4 * γ))) ∂μ = -(1 / (8 * γ)) := by
      have hcongr : Set.EqOn
          (fun g₁ : ℝ ↦ if 0 < g₁ then (γ * g₁ ^ 2 - gbar) / D else -(1 / (4 * γ)))
          (fun _ : ℝ ↦ -(1 / (4 * γ))) (Set.Iic 0) := fun g₁ hg₁ ↦ by
        simp only [not_lt_of_ge (Set.mem_Iic.mp hg₁), ↓reduceIte]
      rw [setIntegral_congr_fun measurableSet_Iic hcongr, setIntegral_const, smul_eq_mul]
      have hcompl : μ.real (Set.Iic (0 : ℝ)) = 1 / 2 := by
        rw [show Set.Iic (0 : ℝ) = (Set.Ioi (0 : ℝ))ᶜ by ext x; simp,
          probReal_compl_eq_one_sub measurableSet_Ioi]
        have h12 : μ.real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
          have hs := setIntegral_Ioi_zero_gaussianReal_one
          simpa [μ, setIntegral_const, smul_eq_mul, mul_one] using hs
        linarith
      change μ.real (Set.Iic (0 : ℝ)) * (-(1 / (4 * γ))) = -(1 / (8 * γ))
      rw [hcompl]; ring
    rw [hsplit, hIic, hIoi]; ring
  have hfq1_ge : (γ - gbar) / (2 * D) - 1 / (8 * γ) ≤ fq1 gbar γ := by
    rw [fq1_def, ← hM_val]
    exact integral_mono hM_int (integrable_fq1Bar_prod hgbar hD) hpt
  have hg_le : gbar / (2 * D) ≤ 1 / (8 * γ) := by
    have h1 : 4 * γ * gbar ≤ D := by dsimp [D]; linarith
    have h2 : 8 * γ * gbar ≤ 2 * D := by linarith
    calc gbar / (2 * D) ≤ gbar / (8 * γ * gbar) :=
          div_le_div_of_nonneg_left hgbar.le (by positivity) h2
      _ = 1 / (8 * γ) := by field_simp [hγ.ne', hgbar.ne']
  have hfq1_ge2 : γ / (2 * D) - 1 / (4 * γ) ≤ fq1 gbar γ := by
    have hhalf : 1 / (8 * γ) + 1 / (8 * γ) = 1 / (4 * γ) := by field_simp [hγ.ne']; ring
    have hsub : (γ - gbar) / (2 * D) - 1 / (8 * γ) =
        γ / (2 * D) - gbar / (2 * D) - 1 / (8 * γ) := by ring
    linarith
  let u : ℝ := gbar + 1 / (4 * γ)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_eq : 1 / (8 * u) = γ / (2 * D) := by
    dsimp [u, D]; field_simp [hγ.ne', hD.ne']; ring
  have ham : √(α / 2) ≤ u + (α / 2) / (4 * u) :=
    sqrt_le_add_div_four (div_nonneg hα.le two_pos.le) hu_pos
  have ham' : √(α / 2) ≤ u + α / (8 * u) := by
    have heq : (α / 2) / (4 * u) = α / (8 * u) := by field_simp [hu_pos.ne']; ring
    linarith
  have hmul : α * (1 / (8 * u)) - α * (1 / (4 * γ)) ≤ α * fq1 gbar γ := by
    have h1 := mul_le_mul_of_nonneg_left hfq1_ge2 hα.le
    rw [mul_sub, ← hu_eq] at h1
    exact h1
  have harith : gbar + α * (1 / (8 * u) - 1 / (4 * γ)) =
      (u + α / (8 * u)) - (α + 1) / (4 * γ) := by
    dsimp [u]; ring
  linarith

private lemma fq1_upper_bound {gbar γ : ℝ} (hgbar : 0 < gbar) (hden : 0 < 1 + 4 * γ * gbar) :
    fq1 gbar γ ≤ 1 / (4 * gbar) := by
  let μ := gaussianReal 0 1
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hdom : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 / (4 * gbar)) (μ.prod μ) :=
    (hsq_int.div_const (4 * gbar)).comp_fst μ
  have hpt : ∀ p : ℝ × ℝ, fq1Bar p.1 p.2 gbar γ ≤ p.1 ^ 2 / (4 * gbar) := fun ⟨g₁, h₂⟩ ↦ by
    rw [fq1Bar_def]
    split_ifs with hg₁
    · exact le_trans (min_le_left _ _) (div_nonneg (sq_nonneg _) (by positivity))
    · have hsub : 0 ≤ relu (g₁ - 2 * h₂ * gbar) ^ 2 / (4 * gbar * (1 + 4 * γ * gbar)) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith
  have hval : ∫ p : ℝ × ℝ, p.1 ^ 2 / (4 * gbar) ∂(μ.prod μ) = 1 / (4 * gbar) := by
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
    have hsq1 : ∫ x : ℝ, x ^ 2 ∂μ = 1 := by simpa [μ] using hvar
    rw [integral_prod _ hdom]
    simp_rw [integral_const, probReal_univ, one_smul]
    rw [integral_div, hsq1]
  rw [fq1_def, ← hval]
  exact integral_mono (integrable_fq1Bar_prod hgbar hden) hdom hpt

private lemma fq2_le_two_sub {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) : fq2 ν₁ ≤ 2 - ν₁ := by
  let μ := gaussianReal 0 1
  have hid_int : Integrable (fun g : ℝ ↦ g) μ :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have hsq_int : Integrable (fun g : ℝ ↦ g ^ 2) μ :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hid_val : ∫ g : ℝ, g ∂μ = 0 := integral_id_gaussianReal (μ := 0) (v := 1)
  have hsq_val : ∫ g : ℝ, g ^ 2 ∂μ = 1 := by
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
    simpa [μ] using hvar
  have hdom : Integrable (fun g : ℝ ↦ (g + 1) ^ 2 - ν₁) μ := by
    have heq : (fun g : ℝ ↦ (g + 1) ^ 2 - ν₁) = fun g ↦ g ^ 2 + 2 * g + (1 - ν₁) := by
      ext g; ring
    rw [heq]
    exact (hsq_int.add (hid_int.const_mul 2)).add (integrable_const _)
  have hpt : ∀ g : ℝ, g ^ 2 + fq2Bar g ν₁ ≤ (g + 1) ^ 2 - ν₁ := fun g ↦ by
    have h := add_fq2Bar_le_sq_add_mul_posSignInd g hν₁ (-1)
    rw [posSignInd_def, ite_eq_right (by norm_num : ¬ (0 : ℝ) < -1)] at h
    linarith
  have hval : ∫ g : ℝ, ((g + 1) ^ 2 - ν₁) ∂μ = 2 - ν₁ := by
    have heq : (fun g : ℝ ↦ (g + 1) ^ 2 - ν₁) = fun g ↦ g ^ 2 + 2 * g + (1 - ν₁) := by
      ext g; ring
    have h12 : Integrable (fun g : ℝ ↦ g ^ 2 + 2 * g) μ := hsq_int.add (hid_int.const_mul 2)
    rw [heq]
    change ∫ g : ℝ, (g ^ 2 + 2 * g) + (1 - ν₁) ∂μ = 2 - ν₁
    rw [integral_add h12 (integrable_const _)]
    have hs12 : ∫ g : ℝ, g ^ 2 + 2 * g ∂μ = 1 := by
      change ∫ g : ℝ, (fun x : ℝ ↦ x ^ 2) g + (fun x : ℝ ↦ 2 * x) g ∂μ = 1
      rw [integral_add hsq_int (hid_int.const_mul 2), hsq_val, integral_const_mul, hid_val,
        mul_zero, add_zero]
    rw [hs12, integral_const, probReal_univ, one_smul]
    ring
  rw [← integral_sq_add_fq2Bar_gaussianReal hν₁, ← hval]
  exact integral_mono (integrable_sq_add_fq2Bar hν₁) hdom hpt

private lemma bddAbove_rdtKernelMulti (mode : InjectivityMode) {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} {αLast : ℝ} (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast)
    {rHid gbarHid : Fin (d + 1) → ℝ} {gbarLast : ℝ}
    (hr : ∀ i, 0 < rHid i) (hg : ∀ i, 0 < gbarHid i) (hgL : 0 < gbarLast) :
    BddAbove {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
      0 ≤ ν ∧ (∀ i, 0 < 1 + 4 * γHid i * gbarHid i) ∧
      w = rdtKernelMulti mode αHid αLast rHid gbarHid gbarLast ν γHid} := by
  have hp_pos (i : Fin (d + 1)) : 0 < prevRadius rHid i := by
    cases d with
    | zero => rw [Fin.eq_zero i, prevRadius_zero]; exact one_pos
    | succ _ => refine Fin.cases (by rw [prevRadius_zero]; exact one_pos)
                  (fun k ↦ by rw [prevRadius_succ]; exact hr k.castSucc) i
  refine ⟨(∑ i : Fin (d + 1), (prevRadius rHid i * (gbarHid i + αHid i / (4 * gbarHid i)) +
      rHid i ^ 2 / (4 * gbarHid i * prevRadius rHid i))) +
      gbarLast + αLast * rHid (Fin.last d) ^ 2 / (2 * gbarLast) - 1, ?_⟩
  rintro w ⟨ν, γHid, hν, hden, rfl⟩
  rw [rdtKernelMulti_def]
  have hhid (i : Fin (d + 1)) :
      prevRadius rHid i * (gbarHid i + αHid i * fq1 (gbarHid i) (γHid i) -
        γHid i * rHid i ^ 2 / prevRadius rHid i ^ 2) ≤
      prevRadius rHid i * (gbarHid i + αHid i / (4 * gbarHid i)) +
        rHid i ^ 2 / (4 * gbarHid i * prevRadius rHid i) := by
    have hfq := fq1_upper_bound (hg i) (hden i)
    have hγ_ge : -(1 / (4 * gbarHid i)) < γHid i := by
      have h1 : 0 < 1 + 4 * γHid i * gbarHid i := hden i
      have h4 : 0 < 4 * gbarHid i := by have := hg i; positivity
      rw [← neg_div, div_lt_iff₀ h4]
      linarith
    have hneg_γ : -γHid i * rHid i ^ 2 / prevRadius rHid i ≤
        rHid i ^ 2 / (4 * gbarHid i * prevRadius rHid i) := by
      have h1 : -γHid i < 1 / (4 * gbarHid i) := by linarith
      calc -γHid i * rHid i ^ 2 / prevRadius rHid i
          ≤ (1 / (4 * gbarHid i)) * rHid i ^ 2 / prevRadius rHid i :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1.le (sq_nonneg _)) (hp_pos i).le
        _ = rHid i ^ 2 / (4 * gbarHid i * prevRadius rHid i) := by ring
    have heq : prevRadius rHid i * (gbarHid i + αHid i * fq1 (gbarHid i) (γHid i) -
        γHid i * rHid i ^ 2 / prevRadius rHid i ^ 2) =
        prevRadius rHid i * (gbarHid i + αHid i * fq1 (gbarHid i) (γHid i)) +
          (-γHid i * rHid i ^ 2 / prevRadius rHid i) := by
      field_simp [(hp_pos i).ne']; ring
    have hmul : αHid i * fq1 (gbarHid i) (γHid i) ≤ αHid i / (4 * gbarHid i) :=
      (mul_le_mul_of_nonneg_left hfq (hαHid i).le).trans_eq (by ring)
    rw [heq]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmul) (hp_pos i).le) hneg_γ
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hhid i
  have hν₁ : 0 ≤ 4 * gbarLast * ν / rHid (Fin.last d) ^ 2 := by
    have := hr (Fin.last d); positivity
  have hfq2 := fq2_le_two_sub hν₁
  have hlast : αLast * (rHid (Fin.last d) ^ 2 *
      fq2 (4 * gbarLast * ν / rHid (Fin.last d) ^ 2)) / (4 * gbarLast) -
      ν * (2 * (mode.threshold 1 : ℝ) - αLast) ≤
      αLast * rHid (Fin.last d) ^ 2 / (2 * gbarLast) := by
    have hrL := hr (Fin.last d)
    have hcoef : 0 ≤ αLast * rHid (Fin.last d) ^ 2 / (4 * gbarLast) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hfq2 hcoef
    have hrew1 : αLast * rHid (Fin.last d) ^ 2 / (4 * gbarLast) *
        fq2 (4 * gbarLast * ν / rHid (Fin.last d) ^ 2) =
        αLast * (rHid (Fin.last d) ^ 2 *
          fq2 (4 * gbarLast * ν / rHid (Fin.last d) ^ 2)) / (4 * gbarLast) := by ring
    have hrew2 : αLast * rHid (Fin.last d) ^ 2 / (4 * gbarLast) *
        (2 - 4 * gbarLast * ν / rHid (Fin.last d) ^ 2) =
        αLast * rHid (Fin.last d) ^ 2 / (2 * gbarLast) - αLast * ν := by
      field_simp [hgL.ne', hrL.ne']; ring
    rw [hrew1, hrew2] at h1
    have ht_nn : 0 ≤ 2 * (mode.threshold 1 : ℝ) * ν := by
      have ht1 : (0 : ℝ) ≤ mode.threshold 1 := by cases mode <;> norm_num
      positivity
    linarith
  linarith

private def HasExpMargin {d : ℕ} (αHid : Fin (d + 1) → ℝ) : Prop :=
  2 < αHid 0 ∧ ∀ k : Fin d, 2 * (αHid k.castSucc + 1) ≤ αHid k.succ

private lemma rdtObjectiveMulti_pos_of_hasExpMargin (mode : InjectivityMode) {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} (hmarg : HasExpMargin αHid) (hαHid : ∀ i, 0 < αHid i)
    {αLast : ℝ} (hαLast : (2 * (mode.threshold 1 : ℝ) + αHid (Fin.last d) + 1) / (1 + fq2 1) ≤
      αLast) :
    0 < rdtObjectiveMulti mode αHid αLast := by
  have h1fq2 : 0 < 1 + fq2 1 := one_add_fq2_one_pos
  have ht_pos : (0 : ℝ) < mode.threshold 1 := by cases mode <;> norm_num
  have hαLast_pos : 0 < αLast := by
    have : 0 < 2 * (mode.threshold 1 : ℝ) + αHid (Fin.last d) + 1 := by
      have := hαHid (Fin.last d); positivity
    exact lt_of_lt_of_le (div_pos this h1fq2) hαLast
  let δ : ℝ := √(αHid 0 / 2) - 1
  have hδ : 0 < δ := by
    have hgt1 : 1 < √(αHid 0 / 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [hmarg.1])
    dsimp [δ]; linarith
  let S : Set ℝ := {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
    (∀ i, 0 < rHid i) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
    val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
      0 ≤ ν ∧ (∀ i, 0 < 1 + 4 * γHid i * gbarHid i) ∧
      w = rdtKernelMulti mode αHid αLast rHid gbarHid gbarLast ν γHid}}
  have hSne : S.Nonempty := ⟨_, fun _ ↦ 1, fun _ ↦ 1, 1, fun _ ↦ one_pos, fun _ ↦ one_pos,
    one_pos, rfl⟩
  rw [rdtObjectiveMulti_def]
  refine hδ.trans_le (le_csInf hSne ?_)
  rintro _ ⟨rHid, gbarHid, gbarLast, hr, hg, hgL, rfl⟩
  have hp_pos (i : Fin (d + 1)) : 0 < prevRadius rHid i := by
    cases d with
    | zero => rw [Fin.eq_zero i, prevRadius_zero]; exact one_pos
    | succ _ => refine Fin.cases (by rw [prevRadius_zero]; exact one_pos)
                  (fun k ↦ by rw [prevRadius_succ]; exact hr k.castSucc) i
  let ν₀ : ℝ := rHid (Fin.last d) ^ 2 / (4 * gbarLast)
  let γHid₀ : Fin (d + 1) → ℝ := fun i ↦ √(αHid i + 1) * prevRadius rHid i / (2 * rHid i)
  have hν₀ : 0 ≤ ν₀ := by dsimp [ν₀]; positivity
  have hγ₀ : ∀ i, 0 < γHid₀ i := fun i ↦ by
    have := hαHid i; have := hp_pos i; have := hr i; dsimp [γHid₀]; positivity
  have hden₀ : ∀ i, 0 < 1 + 4 * γHid₀ i * gbarHid i := fun i ↦ by
    have := hγ₀ i; have := hg i; positivity
  have hbdd := bddAbove_rdtKernelMulti mode hαHid hαLast_pos hr hg hgL
  refine le_trans ?_ (le_csSup hbdd ⟨ν₀, γHid₀, hν₀, hden₀, rfl⟩)
  rw [rdtKernelMulti_def]
  have hhid (i : Fin (d + 1)) :
      prevRadius rHid i * √(αHid i / 2) - rHid i * √(αHid i + 1) ≤
      prevRadius rHid i * (gbarHid i + αHid i * fq1 (gbarHid i) (γHid₀ i) -
        γHid₀ i * rHid i ^ 2 / prevRadius rHid i ^ 2) := by
    have hfq := fq1_analytic_lower_bound (hαHid i) (hg i) (hγ₀ i)
    have hmul := mul_le_mul_of_nonneg_left hfq (hp_pos i).le
    have hterm1 : prevRadius rHid i * ((αHid i + 1) / (4 * γHid₀ i)) =
        rHid i * √(αHid i + 1) / 2 := by
      have ha1 : 0 < αHid i + 1 := by have := hαHid i; positivity
      have hsq : √(αHid i + 1) ^ 2 = αHid i + 1 := Real.sq_sqrt ha1.le
      dsimp [γHid₀]
      field_simp [(hr i).ne', (hp_pos i).ne', (Real.sqrt_pos.mpr ha1).ne']
      rw [hsq]; ring
    have hterm2 : prevRadius rHid i * (γHid₀ i * rHid i ^ 2 / prevRadius rHid i ^ 2) =
        rHid i * √(αHid i + 1) / 2 := by
      dsimp [γHid₀]; field_simp [(hr i).ne', (hp_pos i).ne']
    have hexp : prevRadius rHid i * (gbarHid i + αHid i * fq1 (gbarHid i) (γHid₀ i) -
        γHid₀ i * rHid i ^ 2 / prevRadius rHid i ^ 2) =
        prevRadius rHid i * (gbarHid i + αHid i * fq1 (gbarHid i) (γHid₀ i)) -
        prevRadius rHid i * (γHid₀ i * rHid i ^ 2 / prevRadius rHid i ^ 2) := by ring
    rw [hexp]
    rw [mul_sub] at hmul
    linarith
  have hlast : rHid (Fin.last d) * √(αHid (Fin.last d) + 1) ≤
      gbarLast + αLast * (rHid (Fin.last d) ^ 2 *
        fq2 (4 * gbarLast * ν₀ / rHid (Fin.last d) ^ 2)) / (4 * gbarLast) -
      ν₀ * (2 * (mode.threshold 1 : ℝ) - αLast) := by
    have hrL := hr (Fin.last d)
    have hν1 : 4 * gbarLast * ν₀ / rHid (Fin.last d) ^ 2 = 1 := by
      dsimp [ν₀]; field_simp [hgL.ne', hrL.ne']
    let B : ℝ := αLast * (1 + fq2 1) - 2 * (mode.threshold 1 : ℝ)
    have hB_ge : αHid (Fin.last d) + 1 ≤ B := by
      have hmul := mul_le_mul_of_nonneg_right hαLast h1fq2.le
      rw [div_mul_cancel₀ _ h1fq2.ne'] at hmul
      dsimp [B]; linarith
    have hB_nn : 0 ≤ B := le_trans (by have := hαHid (Fin.last d); positivity) hB_ge
    have ham := sqrt_le_add_div_four (mul_nonneg (sq_nonneg (rHid (Fin.last d))) hB_nn) hgL
    have hsq_r : √(rHid (Fin.last d) ^ 2 * B) = rHid (Fin.last d) * √B := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrL.le]
    have hsqrt_le : √(αHid (Fin.last d) + 1) ≤ √B := Real.sqrt_le_sqrt hB_ge
    have hrew : gbarLast + αLast * (rHid (Fin.last d) ^ 2 * fq2 1) / (4 * gbarLast) -
        ν₀ * (2 * (mode.threshold 1 : ℝ) - αLast) =
        gbarLast + rHid (Fin.last d) ^ 2 * B / (4 * gbarLast) := by
      dsimp [ν₀, B]; ring
    rw [hν1, hrew]
    exact (mul_le_mul_of_nonneg_left hsqrt_le hrL.le).trans (hsq_r ▸ ham)
  have hsum_ge : ∑ i : Fin (d + 1), (prevRadius rHid i * √(αHid i / 2) -
      rHid i * √(αHid i + 1)) =
      √(αHid 0 / 2) + (∑ k : Fin d, (√(αHid k.succ / 2) - √(αHid k.castSucc + 1)) *
        rHid k.castSucc) - rHid (Fin.last d) * √(αHid (Fin.last d) + 1) := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ (f := fun i : Fin (d + 1) ↦
        prevRadius rHid i * √(αHid i / 2)),
      Fin.sum_univ_castSucc (f := fun i : Fin (d + 1) ↦ rHid i * √(αHid i + 1)),
      prevRadius_zero, one_mul]
    have hmid : ∑ k : Fin d, prevRadius rHid k.succ * √(αHid k.succ / 2) =
        ∑ k : Fin d, rHid k.castSucc * √(αHid k.succ / 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases d with
      | zero => exact k.elim0
      | succ _ => rw [prevRadius_succ]
    rw [hmid]
    have hsub_sum : ∑ k : Fin d, (√(αHid k.succ / 2) - √(αHid k.castSucc + 1)) *
          rHid k.castSucc =
        (∑ k : Fin d, rHid k.castSucc * √(αHid k.succ / 2)) -
        ∑ k : Fin d, rHid k.castSucc * √(αHid k.castSucc + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub_sum]
    ring
  have hmid_nn : 0 ≤ ∑ k : Fin d, (√(αHid k.succ / 2) - √(αHid k.castSucc + 1)) *
      rHid k.castSucc :=
    Finset.sum_nonneg fun k _ ↦ by
      have hk := hmarg.2 k
      have hsq : αHid k.castSucc + 1 ≤ αHid k.succ / 2 := by linarith
      have hsqrt : √(αHid k.castSucc + 1) ≤ √(αHid k.succ / 2) := Real.sqrt_le_sqrt hsq
      exact mul_nonneg (sub_nonneg.mpr hsqrt) (hr k.castSucc).le
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hhid i
  dsimp [δ]
  linarith

public section

/-- Explicit admissible final expansion ratio making both `rdtObjective2 .strong α₁ α₂` and
`rdtObjective2 .weak α₁ α₂` strictly positive for any `α₁ > 2`. -/
theorem exists_alphaLast_rdtObjective2_pos {α₁ : ℝ} (hα₁ : 2 < α₁) :
    ∃ α₂ : ℝ, 0 < α₂ ∧
      0 < rdtObjective2 .strong α₁ α₂ ∧ 0 < rdtObjective2 .weak α₁ α₂ := by
  have h1fq2 : 0 < 1 + fq2 1 := one_add_fq2_one_pos
  let α₂ : ℝ := (2 * (InjectivityMode.strong.threshold 1 : ℝ) + α₁ + 1) / (1 + fq2 1) + 1
  have hα₂ : 0 < α₂ := by dsimp [α₂]; positivity
  have hm : HasExpMargin ![α₁] := ⟨by simpa using hα₁, fun k ↦ k.elim0⟩
  have hstr : 0 < rdtObjective2 .strong α₁ α₂ := by
    rw [← rdtObjectiveMulti_zero_eq_rdtObjective2]
    exact rdtObjectiveMulti_pos_of_hasExpMargin .strong hm
      (fun i ↦ by fin_cases i; exact lt_trans two_pos hα₁)
      (by simp [α₂, Fin.last_zero])
  have hwk : 0 < rdtObjective2 .weak α₁ α₂ := by
    rw [← rdtObjectiveMulti_zero_eq_rdtObjective2]
    exact rdtObjectiveMulti_pos_of_hasExpMargin .weak hm
      (fun i ↦ by fin_cases i; exact lt_trans two_pos hα₁)
      (by
        dsimp [α₂]
        simp only [InjectivityMode.threshold_weak, InjectivityMode.threshold_strong, Nat.cast_one]
        have hle : (2 * (1 : ℝ) + α₁ + 1) / (1 + fq2 1) ≤
            (2 * ((2 : ℕ) : ℝ) + α₁ + 1) / (1 + fq2 1) :=
          div_le_div_of_nonneg_right (by norm_num) h1fq2.le
        linarith)
  exact ⟨α₂, hα₂, hstr, hwk⟩

/-- Explicit admissible final expansion ratio making `rdtObjectiveMulti .strong αHid αLast > 0`
whenever `2 < αHid 0` and `∀ k, 2 * (αHid k.castSucc + 1) ≤ αHid k.succ`. -/
theorem exists_alphaLast_rdtObjectiveMulti_pos (mode : InjectivityMode) {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} (h0 : 2 < αHid 0)
    (hstep : ∀ k : Fin d, 2 * (αHid k.castSucc + 1) ≤ αHid k.succ)
    (hαHid : ∀ i, 0 < αHid i) :
    ∃ αLast : ℝ, 0 < αLast ∧ 2 * (αHid (Fin.last d) + 1) ≤ αLast ∧
      0 < rdtObjectiveMulti mode αHid αLast := by
  have h1fq2 : 0 < 1 + fq2 1 := one_add_fq2_one_pos
  let αLast : ℝ := max (2 * (αHid (Fin.last d) + 1))
    ((2 * (mode.threshold 1 : ℝ) + αHid (Fin.last d) + 1) / (1 + fq2 1) + 1)
  have hpos1 : 0 < 2 * (αHid (Fin.last d) + 1) := by have := hαHid (Fin.last d); positivity
  have hαLast : 0 < αLast := lt_of_lt_of_le hpos1 (le_max_left _ _)
  exact ⟨αLast, hαLast, le_max_left _ _, rdtObjectiveMulti_pos_of_hasExpMargin mode ⟨h0, hstep⟩
    hαHid (le_trans (by linarith) (le_max_right _ _))⟩

private theorem exists_adm_with_margin :
    ∀ d : ℕ, ∃ α : Fin (d + 1) → ℝ, (∀ i, 0 < α i) ∧ HasExpMargin α ∧ IsInjectivelyAdmissible α
  | 0 => by
    obtain ⟨α₁, h3, hpos, hAdm⟩ := exists_isInjectivelyAdmissible_singleton_ge 3
    refine ⟨![α₁], fun i ↦ by fin_cases i; exact hpos,
      ⟨by simpa using (by linarith : 2 < α₁), fun k ↦ k.elim0⟩, hAdm⟩
  | d + 1 => by
    obtain ⟨αPrev, hαPrev, hmarg, hAdm⟩ := exists_adm_with_margin d
    obtain ⟨αLast, hαLast, hstepLast, hrdt⟩ :=
      exists_alphaLast_rdtObjectiveMulti_pos .strong hmarg.1 hmarg.2 hαPrev
    refine ⟨Fin.snoc αPrev αLast, ?_, ⟨?_, ?_⟩,
      isInjectivelyAdmissible_snoc_of_rdtObjectiveMulti_pos hAdm hαPrev hαLast hrdt⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hαLast
      | cast j => simpa using hαPrev j
    · simpa [Fin.snoc_castSucc] using hmarg.1
    · intro k
      induction k using Fin.lastCases with
      | last =>
        have h2 : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d).succ := rfl
        rw [Fin.snoc_castSucc, ← h2, Fin.snoc_last]
        exact hstepLast
      | cast m =>
        have hs : m.castSucc.succ = m.succ.castSucc := rfl
        rw [Fin.snoc_castSucc, hs, Fin.snoc_castSucc]
        exact hmarg.2 m

/-- **Constructive Non-Vacuity at Arbitrary Depth:** for every depth `L : ℕ`, there exists a
strictly positive expansion-ratio vector `α : Fin L → ℝ` that is `IsInjectivelyAdmissible`. -/
theorem exists_isInjectivelyAdmissible (L : ℕ) :
    ∃ α : Fin L → ℝ, (∀ i, 0 < α i) ∧ IsInjectivelyAdmissible α := by
  cases L with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, (isInjectivelyAdmissible_iff _).mpr fun k ↦ k.elim0⟩
  | succ d =>
    obtain ⟨α, hα, _, hAdm⟩ := exists_adm_with_margin d
    exact ⟨α, hα, hAdm⟩

/-- **Non-Vacuous 2-Layer Capacity Upper-Bound Theorem:** there exist positive expansion ratios
`α₁, α₂ > 0` such that `![α₁]` is injectively admissible, `0 < rdtObjective2 .strong α₁ α₂`,
`![α₁, α₂]` is injectively admissible, and `injectivityCapacity ![α₁] ≤ α₂`. -/
theorem exists_capacity_upper_bound_two :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
      IsInjectivelyAdmissible ![α₁] ∧ 0 < rdtObjective2 .strong α₁ α₂ ∧
      IsInjectivelyAdmissible ![α₁, α₂] ∧ injectivityCapacity ![α₁] ≤ α₂ := by
  obtain ⟨α₁, h3, hα₁, hAdm1⟩ := exists_isInjectivelyAdmissible_singleton_ge 3
  obtain ⟨α₂, hα₂, hrdt, _⟩ := exists_alphaLast_rdtObjective2_pos (by linarith : 2 < α₁)
  have hrdtM : 0 < rdtObjectiveMulti .strong ![α₁] α₂ := by
    simpa [rdtObjectiveMulti_zero_eq_rdtObjective2] using hrdt
  have hAdm2 : IsInjectivelyAdmissible ![α₁, α₂] := by
    rw [show (![α₁, α₂] : Fin 2 → ℝ) = Fin.snoc ![α₁] α₂ by ext i; fin_cases i <;> rfl]
    exact isInjectivelyAdmissible_snoc_of_rdtObjectiveMulti_pos hAdm1
      (fun i ↦ by fin_cases i; exact hα₁) hα₂ hrdtM
  exact ⟨α₁, α₂, hα₁, hα₂, hAdm1, hrdt, hAdm2,
    injectivityCapacity_two_le_of_rdtObjective2_pos hAdm1 hα₁ hα₂ hrdt⟩

/-- **Non-Vacuous Multi-Layer Capacity Upper-Bound Theorem:** for every `d : ℕ`, there exist a
positive `IsInjectivelyAdmissible` prefix `αHid : Fin (d + 1) → ℝ` and `αLast > 0` with
`0 < rdtObjectiveMulti .strong αHid αLast`, `IsInjectivelyAdmissible (Fin.snoc αHid αLast)`, and
`injectivityCapacity αHid ≤ αLast`. -/
theorem exists_capacity_upper_bound_multi (d : ℕ) :
    ∃ (αHid : Fin (d + 1) → ℝ) (αLast : ℝ),
      (∀ i, 0 < αHid i) ∧ 0 < αLast ∧
      IsInjectivelyAdmissible αHid ∧ 0 < rdtObjectiveMulti .strong αHid αLast ∧
      IsInjectivelyAdmissible (Fin.snoc αHid αLast) ∧ injectivityCapacity αHid ≤ αLast := by
  obtain ⟨αHid, hαHid, hmarg, hAdm⟩ := exists_adm_with_margin d
  obtain ⟨αLast, hαLast, _, hrdt⟩ :=
    exists_alphaLast_rdtObjectiveMulti_pos .strong hmarg.1 hmarg.2 hαHid
  exact ⟨αHid, αLast, hαHid, hαLast, hAdm, hrdt,
    isInjectivelyAdmissible_snoc_of_rdtObjectiveMulti_pos hAdm hαHid hαLast hrdt,
    injectivityCapacity_multi_le_of_rdtObjectiveMulti_pos hAdm hαHid hαLast hrdt⟩

end

end Papers.arxiv_2412_19677
