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

public import Papers.arxiv_2412_19677.MultiLayerLiftedDuality
public import Papers.arxiv_2412_19677.LagrangianDuality
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2412_19677.LiftedRandomDuality
import Papers.arxiv_2412_19677.SaddlePointBridge2Layer

/-!
# Unconditional Multi-Layer Partially Lifted RDT Saddle-Point Injectivity Bridge

Formalizes the `(d + 2)`-layer partially lifted dual feasibility domain, fixed-`c₃` and
ball-bounded saddle-point objectives, exact finite-`n` factored Gaussian MGF identities, the
unconditional asymptotic lower-bound bridge for `liftedDualPotMulti`, and the unconditional
multi-layer partially lifted saddle-point injectivity theorems from Mihailo Stojnic,
*"Deep ReLU networks -- injectivity capacity upper bounds"*, `arXiv:2412.19677v1` (Section 4.2).
Everything in this module is proved under standard Lean axioms.

## Source Correspondence

- `IsValidPlDualMulti`, `plRdtObjectiveMultiAtC3`, `plRdtObjectiveMultiBallAtC3`,
  `plRdtObjectiveMulti_eq_sSup_atC3`: `(eq:pl3layhrd18)`–`(eq:pl3layhrd20)`.
- `liftedCellLowerBoundMulti`, `liftedOverflowLowerBoundMulti`,
  `integral_exp_liftedCellLowerBoundMulti_eq`, `integral_exp_liftedOverflowLowerBoundMulti_eq`:
  finite-`n` factored Gaussian MGF identities for `(d + 2)`-layer partially lifted RDT.
- `eventually_ge_sub_liftedDualPotMulti`, `lower_bound_plRdtKernelMulti_zero_half`,
  `plRdtObjectiveMultiAtC3_le_plRdtObjectiveMultiBallAtC3`,
  `isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMultiBallAtC3_pos`,
  `isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMultiAtC3_pos`,
  `isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMulti_pos`: unconditional multi-layer
  partially lifted saddle-point injectivity bridge.
-/

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_19677

/-! ### Part 1: Multi-Layer Partially Lifted Dual Feasibility and Objectives -/

private lemma prevRadius_pos_of_pos {d : ℕ} {a : Fin (d + 1) → ℝ} (ha : ∀ j, 0 < a j)
    (i : Fin (d + 1)) : 0 < prevRadius a i := by
  cases d with
  | zero => rw [Fin.eq_zero i, prevRadius_zero]; exact one_pos
  | succ _ => refine Fin.cases ?_ ?_ i
              · rw [prevRadius_zero]; exact one_pos
              · intro k; rw [prevRadius_succ]; exact ha k.castSucc

public section

/-- Integrability domain condition on `(ν, γHid)` for the `(d + 2)`-layer partially lifted
Gaussian MGFs `fq1Lift` and `fq2Lift` across `(eq:pl3layhrd18)`–`(eq:pl3layhrd20)`. -/
def IsValidPlDualMulti {d : ℕ} (c₃ : ℝ) (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast ν : ℝ)
    (γHid : Fin (d + 1) → ℝ) : Prop :=
  0 ≤ ν ∧
    (∀ i : Fin (d + 1),
      0 < 1 + 4 * γHid i * gbarHid i ∧
      2 * ((c₃ * prevRadius rHid i) * gbarHid i / (1 + 4 * γHid i * gbarHid i)) < 1 ∧
      0 < 1 + 4 * γHid i * gbarHid i - 2 * (c₃ * prevRadius rHid i) * gbarHid i +
        2 * (c₃ * prevRadius rHid i) * γHid i - (c₃ * prevRadius rHid i) ^ 2) ∧
    0 < 1 + 2 * c₃ * rHid (Fin.last d) ^ 2 / (4 * gbarLast)

theorem isValidPlDualMulti_iff {d : ℕ} (c₃ : ℝ) (rHid gbarHid : Fin (d + 1) → ℝ)
    (gbarLast ν : ℝ) (γHid : Fin (d + 1) → ℝ) :
    IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ↔
      0 ≤ ν ∧
        (∀ i : Fin (d + 1),
          0 < 1 + 4 * γHid i * gbarHid i ∧
          2 * ((c₃ * prevRadius rHid i) * gbarHid i / (1 + 4 * γHid i * gbarHid i)) < 1 ∧
          0 < 1 + 4 * γHid i * gbarHid i - 2 * (c₃ * prevRadius rHid i) * gbarHid i +
            2 * (c₃ * prevRadius rHid i) * γHid i - (c₃ * prevRadius rHid i) ^ 2) ∧
        0 < 1 + 2 * c₃ * rHid (Fin.last d) ^ 2 / (4 * gbarLast) := by
  unfold IsValidPlDualMulti; rfl

/-- Nonemptiness witness for `IsValidPlDualMulti`: `(ν, γHid i) = (0, (c₃ * r_{i-1}) / 2)` is
valid for all positive `c₃, rHid, gbarHid, gbarLast`. -/
theorem isValidPlDualMulti_zero_half {d : ℕ} {c₃ : ℝ} {rHid gbarHid : Fin (d + 1) → ℝ}
    {gbarLast : ℝ} (hc₃ : 0 < c₃) (hr : ∀ i, 0 < rHid i) (hgbar : ∀ i, 0 < gbarHid i)
    (hgbarLast : 0 < gbarLast) :
    IsValidPlDualMulti c₃ rHid gbarHid gbarLast 0 (fun i ↦ (c₃ * prevRadius rHid i) / 2) := by
  rw [isValidPlDualMulti_iff]
  refine ⟨le_rfl, fun i ↦ ?_, by have := hr (Fin.last d); positivity⟩
  have hc' : 0 < c₃ * prevRadius rHid i := mul_pos hc₃ (prevRadius_pos_of_pos hr i)
  have h2 := (isValidPlDual2_iff _ _ _ _ _ _).mp
    (isValidPlDual2_zero_half hc' one_pos (hgbar i) hgbarLast)
  exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2.1⟩

/-- Fixed-`c₃` `(d + 2)`-layer partially lifted RDT saddle-point objective. -/
noncomputable def plRdtObjectiveMultiAtC3 (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast c₃ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
    (∀ i, 0 < rHid i) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
    val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
      IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
      w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}}

theorem plRdtObjectiveMultiAtC3_def (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast c₃ : ℝ) :
    plRdtObjectiveMultiAtC3 mode αHid αLast c₃ =
      sInf {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
        (∀ i, 0 < rHid i) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
        val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
          IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
          w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}} := by
  unfold plRdtObjectiveMultiAtC3; rfl

/-- Ball-bounded (`0 < rHid i ≤ R i.castSucc`) fixed-`c₃` `(d + 2)`-layer partially lifted RDT
saddle-point objective matching `phiBar0MultiScaledBall`. -/
noncomputable def plRdtObjectiveMultiBallAtC3 (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast c₃ : ℝ) (R : Fin (d + 2) → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
    (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
    val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
      IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
      w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}}

theorem plRdtObjectiveMultiBallAtC3_def (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast c₃ : ℝ) (R : Fin (d + 2) → ℝ) :
    plRdtObjectiveMultiBallAtC3 mode αHid αLast c₃ R =
      sInf {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
        (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
        val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
          IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
          w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}} := by
  unfold plRdtObjectiveMultiBallAtC3; rfl

/-- Reduction of `plRdtObjectiveMulti` to the supremum over `c₃ > 0` of
`plRdtObjectiveMultiAtC3`. -/
theorem plRdtObjectiveMulti_eq_sSup_atC3 (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast : ℝ) :
    plRdtObjectiveMulti mode αHid αLast =
      sSup {u : ℝ | ∃ c₃ : ℝ, 0 < c₃ ∧ u = plRdtObjectiveMultiAtC3 mode αHid αLast c₃} := by
  simp only [plRdtObjectiveMulti_def, plRdtObjectiveMultiAtC3_def, isValidPlDualMulti_iff,
    and_assoc]

/-- At `d = 0` (depth 2), `plRdtObjectiveMultiAtC3` reduces identically to
`plRdtObjective2AtC3`. -/
theorem plRdtObjectiveMultiAtC3_zero_eq (mode : InjectivityMode) (α₁ α₂ c₃ : ℝ) :
    plRdtObjectiveMultiAtC3 mode ![α₁] α₂ c₃ = plRdtObjective2AtC3 mode α₁ α₂ c₃ := by
  have h1 : ∀ f : Fin 1 → ℝ, f = ![f 0] := fun f ↦ by ext i; fin_cases i; rfl
  have hval_iff : ∀ r g1 g2 ν γ,
      IsValidPlDualMulti c₃ ![r] ![g1] g2 ν ![γ] ↔ IsValidPlDual2 c₃ r g1 g2 ν γ := by
    intro r g1 g2 ν γ
    rw [isValidPlDualMulti_iff, isValidPlDual2_iff, Fin.forall_fin_one]
    simp only [Matrix.cons_val_zero, prevRadius_zero, mul_one, Fin.last_zero]
    exact ⟨fun ⟨a, ⟨b, c, d⟩, e⟩ ↦ ⟨a, b, c, by linarith, e⟩,
      fun ⟨a, b, c, d, e⟩ ↦ ⟨a, ⟨b, c, by linarith⟩, e⟩⟩
  have hsup : ∀ r g1 g2,
      sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin 1 → ℝ),
        IsValidPlDualMulti c₃ ![r] ![g1] g2 ν γHid ∧
        w = plRdtKernelMulti mode ![α₁] α₂ c₃ ![r] ![g1] g2 ν γHid} =
      sSup {w : ℝ | ∃ ν γ, IsValidPlDual2 c₃ r g1 g2 ν γ ∧
        w = plRdtKernel2 mode α₁ α₂ c₃ r g1 g2 ν γ} := fun r g1 g2 ↦ by
    congr 1; ext w; constructor
    · rintro ⟨ν, γHid, hval, rfl⟩; rw [h1 γHid] at hval ⊢
      exact ⟨ν, γHid 0, (hval_iff _ _ _ _ _).mp hval,
        plRdtKernelMulti_zero_eq_plRdtKernel2 mode α₁ α₂ c₃ r g1 g2 ν (γHid 0)⟩
    · rintro ⟨ν, γ, hval, rfl⟩
      exact ⟨ν, ![γ], (hval_iff _ _ _ _ _).mpr hval,
        (plRdtKernelMulti_zero_eq_plRdtKernel2 mode α₁ α₂ c₃ r g1 g2 ν γ).symm⟩
  rw [plRdtObjectiveMultiAtC3_def, plRdtObjective2AtC3_def]
  congr 1; ext val; constructor
  · rintro ⟨rHid, gHid, gL, hr, hg, hgL, rfl⟩
    refine ⟨rHid 0, gHid 0, gL, hr 0, hg 0, hgL, ?_⟩
    rw [h1 rHid, h1 gHid]; exact hsup (rHid 0) (gHid 0) gL
  · rintro ⟨r, g1, g2, hr, hg1, hg2, rfl⟩
    exact ⟨![r], ![g1], g2, fun i ↦ by fin_cases i; exact hr,
      fun i ↦ by fin_cases i; exact hg1, hg2, (hsup r g1 g2).symm⟩

end

/-! ### Part 2: `GaussianDualMulti` 4-Way Split and Exact MGF Factorizations -/

private abbrev DualSplitType {d : ℕ} (dims : Fin (d + 3) → ℕ) : Type :=
  (Fin (dims 0) → ℝ) × (Fin (dims (Fin.last (d + 2))) → ℝ) ×
    ((i : Fin (d + 1)) → (Fin (dims i.castSucc.succ) → ℝ) × (Fin (dims i.castSucc.succ) → ℝ))

private noncomputable def dualSplitMeasure {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    Measure (DualSplitType dims) :=
  (Measure.pi fun _ : Fin (dims 0) ↦ gaussianReal 0 1).prod
    ((Measure.pi fun _ : Fin (dims (Fin.last (d + 2))) ↦ gaussianReal 0 1).prod
      (Measure.pi fun i : Fin (d + 1) ↦
        (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1)))

private lemma measurable_snoc {d : ℕ} {X : Fin (d + 2) → Type*} [∀ l, MeasurableSpace (X l)] :
    Measurable (fun p : ((i : Fin (d + 1)) → X i.castSucc) × X (Fin.last (d + 1)) ↦
      Fin.snoc p.1 p.2) := by
  refine measurable_pi_iff.mpr fun l ↦ ?_
  induction l using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast i => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst

private lemma measurable_cons {d : ℕ} {X : Fin (d + 2) → Type*} [∀ l, MeasurableSpace (X l)] :
    Measurable (fun p : X 0 × ((i : Fin (d + 1)) → X i.succ) ↦ Fin.cons p.1 p.2) := by
  refine measurable_pi_iff.mpr fun l ↦ ?_
  induction l using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_fst
  | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd

private def dualSplitEquiv {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    GaussianDualMulti dims ≃ᵐ DualSplitType dims where
  toFun G := (G.2 0, G.1 (Fin.last (d + 1)), fun i ↦ (G.1 i.castSucc, G.2 i.succ))
  invFun q := (Fin.snoc (fun i ↦ (q.2.2 i).1) q.2.1, Fin.cons q.1 (fun i ↦ (q.2.2 i).2))
  left_inv G := by
    refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
    · induction l using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · induction l using Fin.cases with
      | zero =>
        exact Fin.cons_zero (α := fun l : Fin (d + 2) ↦ Fin (dims l.castSucc) → ℝ)
          (G.2 0) (fun i ↦ G.2 i.succ)
      | succ i =>
        exact Fin.cons_succ (α := fun l : Fin (d + 2) ↦ Fin (dims l.castSucc) → ℝ)
          (G.2 0) (fun i ↦ G.2 i.succ) i
  right_inv q := by
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun i ↦ Prod.ext ?_ ?_))
    · exact Fin.cons_zero (α := fun l : Fin (d + 2) ↦ Fin (dims l.castSucc) → ℝ)
        (show Fin (dims (0 : Fin (d + 2)).castSucc) → ℝ from q.1)
        (fun i ↦ show Fin (dims i.succ.castSucc) → ℝ from (q.2.2 i).2)
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
    · exact Fin.cons_succ (α := fun l : Fin (d + 2) ↦ Fin (dims l.castSucc) → ℝ)
        (show Fin (dims (0 : Fin (d + 2)).castSucc) → ℝ from q.1)
        (fun i ↦ show Fin (dims i.succ.castSucc) → ℝ from (q.2.2 i).2) i
  measurable_toFun := Measurable.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    (Measurable.prodMk ((measurable_pi_apply (Fin.last (d + 1))).comp measurable_fst)
      (measurable_pi_iff.mpr fun i ↦ Measurable.prodMk
        ((measurable_pi_apply i.castSucc).comp measurable_fst)
        ((measurable_pi_apply i.succ).comp measurable_snd)))
  measurable_invFun := by
    have h1 : Measurable (fun q : DualSplitType dims ↦ ((fun i ↦ (q.2.2 i).1), q.2.1)) :=
      Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun q : DualSplitType dims ↦ (q.1, fun i ↦ (q.2.2 i).2)) :=
      Measurable.prodMk measurable_fst (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
    exact (measurable_snoc (X := fun l ↦ Fin (dims l.succ) → ℝ).comp h1).prodMk
      (measurable_cons (X := fun l ↦ Fin (dims l.castSucc) → ℝ).comp h2)

private lemma measurePreserving_snoc {d : ℕ} {X : Fin (d + 2) → Type*}
    [∀ l, MeasurableSpace (X l)] (μ : ∀ l, Measure (X l)) [∀ l, IsProbabilityMeasure (μ l)] :
    MeasurePreserving (fun p : ((i : Fin (d + 1)) → X i.castSucc) × X (Fin.last (d + 1)) ↦
        Fin.snoc p.1 p.2)
      ((Measure.pi fun i ↦ μ i.castSucc).prod (μ (Fin.last (d + 1)))) (Measure.pi μ) := by
  have hm : Measurable (fun p : ((i : Fin (d + 1)) → X i.castSucc) × X (Fin.last (d + 1)) ↦
      Fin.snoc p.1 p.2) := measurable_snoc
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (fun p : ((i : Fin (d + 1)) → X i.castSucc) × X (Fin.last (d + 1)) ↦
      Fin.snoc p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun i : Fin (d + 1) ↦ s i.castSucc) ×ˢ s (Fin.last (d + 1)) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun i ↦ by simpa only [Fin.snoc_castSucc] using h i.castSucc,
        by simpa only [Fin.snoc_last] using h (Fin.last (d + 1))⟩, fun ⟨hu, hv⟩ l ↦ ?_⟩
    induction l using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hv
    | cast i => simpa only [Fin.snoc_castSucc] using hu i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  exact (Fin.prod_univ_castSucc fun i ↦ μ i (s i)).symm

private lemma measurePreserving_cons {d : ℕ} {X : Fin (d + 2) → Type*}
    [∀ l, MeasurableSpace (X l)] (μ : ∀ l, Measure (X l)) [∀ l, IsProbabilityMeasure (μ l)] :
    MeasurePreserving (fun p : X 0 × ((i : Fin (d + 1)) → X i.succ) ↦ Fin.cons p.1 p.2)
      ((μ 0).prod (Measure.pi fun i ↦ μ i.succ)) (Measure.pi μ) := by
  have hm : Measurable (fun p : X 0 × ((i : Fin (d + 1)) → X i.succ) ↦ Fin.cons p.1 p.2) :=
    measurable_cons
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (fun p : X 0 × ((i : Fin (d + 1)) → X i.succ) ↦ Fin.cons p.1 p.2) ⁻¹'
      (Set.univ.pi s) = s 0 ×ˢ (Set.univ.pi fun i : Fin (d + 1) ↦ s i.succ) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod]
    refine ⟨fun h ↦ ⟨by rw [← Fin.cons_zero u v]; exact h 0,
        fun i ↦ by rw [← Fin.cons_succ u v i]; exact h i.succ⟩, fun ⟨hu, hv⟩ l ↦ ?_⟩
    induction l using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact hu
    | succ i => rw [Fin.cons_succ]; exact hv i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  exact (Fin.prod_univ_succ fun i ↦ μ i (s i)).symm

private def piProdEquivProdPi {ι : Type*} (X Y : ι → Type*) [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] :
    ((i : ι) → X i × Y i) ≃ᵐ ((i : ι) → X i) × ((i : ι) → Y i) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)

private lemma measurePreserving_piProdEquivProdPi {ι : Type*} [Fintype ι] (X Y : ι → Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (piProdEquivProdPi X Y)
      (Measure.pi fun i ↦ (μ i).prod (ν i)) ((Measure.pi μ).prod (Measure.pi ν)) := by
  refine ⟨(piProdEquivProdPi X Y).measurable, ?_⟩
  refine (Measure.prod_eq_generateFrom
    (generateFrom_eq_pi (fun _ ↦ MeasurableSpace.generateFrom_measurableSet)
      (fun i ↦ (μ i).toFiniteSpanningSetsIn.isCountablySpanning))
    (generateFrom_eq_pi (fun _ ↦ MeasurableSpace.generateFrom_measurableSet)
      (fun i ↦ (ν i).toFiniteSpanningSetsIn.isCountablySpanning))
    (IsPiSystem.pi fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
    (IsPiSystem.pi fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
    (Measure.FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun i ↦ (ν i).toFiniteSpanningSetsIn) ?_).symm
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [Set.mem_univ_pi] at hs ht; rw [MeasurableEquiv.map_apply]
  rw [show piProdEquivProdPi X Y ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) =
      Set.univ.pi fun i ↦ s i ×ˢ t i by ext f; simp [piProdEquivProdPi, Set.mem_pi, forall_and]]
  simp_rw [Measure.pi_pi, Measure.prod_prod, Finset.prod_mul_distrib]

private lemma measurePreserving_dualSplit {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    MeasurePreserving (dualSplitEquiv dims) (gaussianDualMultiMeasure dims)
      (dualSplitMeasure dims) := by
  let μG : (l : Fin (d + 2)) → Measure (Fin (dims l.succ) → ℝ) :=
    fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1
  let μH : (l : Fin (d + 2)) → Measure (Fin (dims l.castSucc) → ℝ) :=
    fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1
  let μ₀ : Measure (Fin (dims 0) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μLast : Measure (Fin (dims (Fin.last (d + 2))) → ℝ) :=
    Measure.pi fun _ ↦ gaussianReal 0 1
  let μHid : (i : Fin (d + 1)) → Measure (Fin (dims i.castSucc.succ) → ℝ) :=
    fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1
  let mHid : Measure ((i : Fin (d + 1)) → Fin (dims i.castSucc.succ) → ℝ) := Measure.pi μHid
  have : ∀ l, IsProbabilityMeasure (μG l) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure _)
  have : ∀ l, IsProbabilityMeasure (μH l) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure _)
  have : IsProbabilityMeasure μ₀ := inferInstanceAs (IsProbabilityMeasure _)
  have : IsProbabilityMeasure μLast := inferInstanceAs (IsProbabilityMeasure _)
  have : ∀ i, IsProbabilityMeasure (μHid i) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure _)
  have : IsProbabilityMeasure mHid := inferInstanceAs (IsProbabilityMeasure _)
  let mp_assoc : ∀ {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
      (μA : Measure A) (μB : Measure B) (μC : Measure C) [SFinite μA] [SFinite μB] [SFinite μC],
      MeasurePreserving (MeasurableEquiv.prodAssoc : (A × B) × C ≃ᵐ A × B × C)
        ((μA.prod μB).prod μC) (μA.prod (μB.prod μC)) := fun μA μB μC ↦
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hcomp := ((measurePreserving_snoc μG).prod (measurePreserving_cons μH)).comp
    ((mp_assoc (mHid.prod μLast) μ₀ mHid).comp
      (((Measure.measurePreserving_swap (μ := μ₀) (ν := mHid.prod μLast)).prod
          (MeasurePreserving.id mHid)).comp
        (((mp_assoc μ₀ (mHid.prod μLast) mHid).symm MeasurableEquiv.prodAssoc).comp
          (((MeasurePreserving.id μ₀).prod
            ((Measure.measurePreserving_swap (μ := μLast) (ν := mHid)).prod
              (MeasurePreserving.id mHid))).comp
          (((MeasurePreserving.id μ₀).prod
            ((mp_assoc μLast mHid mHid).symm MeasurableEquiv.prodAssoc)).comp
          ((MeasurePreserving.id μ₀).prod ((MeasurePreserving.id μLast).prod
            (measurePreserving_piProdEquivProdPi _ _ μHid μHid))))))))
  have hinv : MeasurePreserving (dualSplitEquiv dims).symm (dualSplitMeasure dims)
      (gaussianDualMultiMeasure dims) := by rw [gaussianDualMultiMeasure_def]; exact hcomp
  exact hinv.symm (dualSplitEquiv dims).symm

private lemma integrable_and_integral_prod_gaussianDualMulti {d : ℕ} (dims : Fin (d + 3) → ℕ)
    {FA : (Fin (dims 0) → ℝ) → ℝ}
    {FB : (i : Fin (d + 1)) → (Fin (dims i.castSucc.succ) → ℝ) ×
      (Fin (dims i.castSucc.succ) → ℝ) → ℝ}
    {FC : (Fin (dims (Fin.last (d + 2))) → ℝ) → ℝ}
    (hFA : Integrable FA (Measure.pi fun _ : Fin (dims 0) ↦ gaussianReal 0 1))
    (hFB : ∀ i : Fin (d + 1), Integrable (FB i)
      ((Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1)))
    (hFC : Integrable FC (Measure.pi fun _ : Fin (dims (Fin.last (d + 2))) ↦ gaussianReal 0 1)) :
    Integrable (fun G : GaussianDualMulti dims ↦
        FA (G.2 0) * (∏ i : Fin (d + 1), FB i (G.1 i.castSucc, G.2 i.succ)) *
          FC (G.1 (Fin.last (d + 1))))
        (gaussianDualMultiMeasure dims) ∧
      (∫ G : GaussianDualMulti dims,
          FA (G.2 0) * (∏ i : Fin (d + 1), FB i (G.1 i.castSucc, G.2 i.succ)) *
            FC (G.1 (Fin.last (d + 1))) ∂(gaussianDualMultiMeasure dims) =
        (∫ h₀, FA h₀ ∂(Measure.pi fun _ : Fin (dims 0) ↦ gaussianReal 0 1)) *
          (∏ i : Fin (d + 1), ∫ p, FB i p
            ∂((Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1))) *
          (∫ gL, FC gL ∂(Measure.pi fun _ : Fin (dims (Fin.last (d + 2))) ↦
            gaussianReal 0 1))) := by
  let μ₀ := Measure.pi fun _ : Fin (dims 0) ↦ gaussianReal 0 1
  let μLast := Measure.pi fun _ : Fin (dims (Fin.last (d + 2))) ↦ gaussianReal 0 1
  let μHid (i : Fin (d + 1)) :=
    (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1)
  let PB : ((i : Fin (d + 1)) →
      (Fin (dims i.castSucc.succ) → ℝ) × (Fin (dims i.castSucc.succ) → ℝ)) → ℝ :=
    fun f ↦ ∏ i : Fin (d + 1), FB i (f i)
  have hPB_int : Integrable PB (Measure.pi μHid) := MeasureTheory.Integrable.fintype_prod_dep hFB
  have hmp := measurePreserving_dualSplit dims
  have hint_comp := (hmp.integrable_comp_emb (dualSplitEquiv dims).measurableEmbedding).mpr
    (hFA.mul_prod (hFC.mul_prod hPB_int))
  have hrew : (fun G : GaussianDualMulti dims ↦
      FA (G.2 0) * (∏ i : Fin (d + 1), FB i (G.1 i.castSucc, G.2 i.succ)) *
        FC (G.1 (Fin.last (d + 1)))) =
      fun G ↦ (fun q : DualSplitType dims ↦ FA q.1 * (FC q.2.1 * PB q.2.2))
        (dualSplitEquiv dims G) := by ext G; dsimp [dualSplitEquiv, PB]; ring
  refine ⟨hrew ▸ hint_comp, ?_⟩
  rw [hrew, hmp.integral_comp' (fun q : DualSplitType dims ↦ FA q.1 * (FC q.2.1 * PB q.2.2))]
  change ∫ q, FA q.1 * (FC q.2.1 * PB q.2.2) ∂(μ₀.prod (μLast.prod (Measure.pi μHid))) = _
  rw [MeasureTheory.integral_prod_mul (μ := μ₀) (ν := μLast.prod (Measure.pi μHid)) FA
      (fun r ↦ FC r.1 * PB r.2),
    MeasureTheory.integral_prod_mul (μ := μLast) (ν := Measure.pi μHid) FC PB,
    MeasureTheory.integral_fintype_prod_eq_prod FB]
  ring

public section

/-- Single-cell coordinatewise lower-bound surrogate for `fRdLiftedMultiAtRBall` at parameters
`(rHid, gHid, gLast, γ_sph, ν, γHid)` and midpoint-discretization slack `δ ≥ 0`. -/
noncomputable def liftedCellLowerBoundMulti (mode : InjectivityMode) {d : ℕ}
    (rHid gHid : Fin (d + 1) → ℝ) (gLast γ_sph ν : ℝ) (γHid : Fin (d + 1) → ℝ) (δ : ℝ)
    {dims : Fin (d + 3) → ℕ} (G : GaussianDualMulti dims) : ℝ :=
  let s := √(dims 0 : ℝ);
  (-γ_sph * s - (∑ a : Fin (dims 0), G.2 0 a ^ 2) / (4 * γ_sph * s)) +
    (∑ i : Fin (d + 1),
      ((gHid i * prevRadius rHid i - prevRadius rHid i * (δ / 4) -
          γHid i * rHid i ^ 2 / prevRadius rHid i) * s +
        s⁻¹ * prevRadius rHid i *
          ∑ a : Fin (dims i.castSucc.succ),
            fq1Bar (G.1 i.castSucc a) (G.2 i.succ a) (gHid i) (γHid i))) +
    ((gLast - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) -
        (dims (Fin.last (d + 2)) : ℝ) / (dims 0 : ℝ))) * s +
      s⁻¹ * (rHid (Fin.last d) ^ 2 / (4 * gLast)) *
        ∑ j : Fin (dims (Fin.last (d + 2))),
          (G.1 (Fin.last (d + 1)) j ^ 2 +
            fq2Bar (G.1 (Fin.last (d + 1)) j) (4 * gLast * ν / rHid (Fin.last d) ^ 2)))

theorem liftedCellLowerBoundMulti_def (mode : InjectivityMode) {d : ℕ}
    (rHid gHid : Fin (d + 1) → ℝ) (gLast γ_sph ν : ℝ) (γHid : Fin (d + 1) → ℝ) (δ : ℝ)
    {dims : Fin (d + 3) → ℕ} (G : GaussianDualMulti dims) :
    liftedCellLowerBoundMulti mode rHid gHid gLast γ_sph ν γHid δ G =
      (-γ_sph * √(dims 0 : ℝ) -
          (∑ a : Fin (dims 0), G.2 0 a ^ 2) / (4 * γ_sph * √(dims 0 : ℝ))) +
        (∑ i : Fin (d + 1),
          ((gHid i * prevRadius rHid i - prevRadius rHid i * (δ / 4) -
              γHid i * rHid i ^ 2 / prevRadius rHid i) * √(dims 0 : ℝ) +
            (√(dims 0 : ℝ))⁻¹ * prevRadius rHid i *
              ∑ a : Fin (dims i.castSucc.succ),
                fq1Bar (G.1 i.castSucc a) (G.2 i.succ a) (gHid i) (γHid i))) +
        ((gLast - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) -
            (dims (Fin.last (d + 2)) : ℝ) / (dims 0 : ℝ))) * √(dims 0 : ℝ) +
          (√(dims 0 : ℝ))⁻¹ * (rHid (Fin.last d) ^ 2 / (4 * gLast)) *
            ∑ j : Fin (dims (Fin.last (d + 2))),
              (G.1 (Fin.last (d + 1)) j ^ 2 +
                fq2Bar (G.1 (Fin.last (d + 1)) j) (4 * gLast * ν / rHid (Fin.last d) ^ 2))) := by
  unfold liftedCellLowerBoundMulti; rfl

/-- Overflow coordinatewise lower-bound surrogate used outside the bounded norm box in the lifted
`(d + 2)`-layer finite-`n` partition bound. -/
noncomputable def liftedOverflowLowerBoundMulti {d : ℕ} (c₃ : ℝ) (rHid : Fin (d + 1) → ℝ)
    (γ_sph M : ℝ) {dims : Fin (d + 3) → ℕ} (G : GaussianDualMulti dims) : ℝ :=
  let s := √(dims 0 : ℝ);
  (-γ_sph * s - (∑ a : Fin (dims 0), G.2 0 a ^ 2) / (4 * γ_sph * s)) +
    ((M - c₃ * ∑ i : Fin (d + 1), rHid i ^ 2) * s -
      ∑ i : Fin (d + 1),
        (∑ a : Fin (dims i.castSucc.succ), G.2 i.succ a ^ 2) / (4 * c₃ * s))

theorem liftedOverflowLowerBoundMulti_def {d : ℕ} (c₃ : ℝ) (rHid : Fin (d + 1) → ℝ)
    (γ_sph M : ℝ) {dims : Fin (d + 3) → ℕ} (G : GaussianDualMulti dims) :
    liftedOverflowLowerBoundMulti c₃ rHid γ_sph M G =
      (-γ_sph * √(dims 0 : ℝ) -
          (∑ a : Fin (dims 0), G.2 0 a ^ 2) / (4 * γ_sph * √(dims 0 : ℝ))) +
        ((M - c₃ * ∑ i : Fin (d + 1), rHid i ^ 2) * √(dims 0 : ℝ) -
          ∑ i : Fin (d + 1),
            (∑ a : Fin (dims i.castSucc.succ), G.2 i.succ a ^ 2) / (4 * c₃ * √(dims 0 : ℝ))) := by
  unfold liftedOverflowLowerBoundMulti; rfl

/-- Exact finite-`n` factored Gaussian moment-generating integral for
`liftedCellLowerBoundMulti`. -/
theorem integral_exp_liftedCellLowerBoundMulti_eq (mode : InjectivityMode) {d : ℕ}
    {c₃ : ℝ} {rHid gHid : Fin (d + 1) → ℝ} {gLast γ_sph ν : ℝ} {γHid : Fin (d + 1) → ℝ}
    {δ : ℝ} {dims : Fin (d + 3) → ℕ} [NeZero (dims 0)]
    (hc₃ : 0 < c₃) (hr : ∀ i, 0 < rHid i) (hgHid : ∀ i, 0 < gHid i) (hgLast : 0 < gLast)
    (hγ_sph : c₃ / 2 < γ_sph) (hval : IsValidPlDualMulti c₃ rHid gHid gLast ν γHid) :
    Integrable
        (fun G : GaussianDualMulti dims ↦
          Real.exp (-c₃ * √(dims 0 : ℝ) *
            liftedCellLowerBoundMulti mode rHid gHid gLast γ_sph ν γHid δ G))
        (gaussianDualMultiMeasure dims) ∧
      (∫ G : GaussianDualMulti dims,
          Real.exp (-c₃ * √(dims 0 : ℝ) *
            liftedCellLowerBoundMulti mode rHid gHid gLast γ_sph ν γHid δ G)
          ∂(gaussianDualMultiMeasure dims) =
        Real.exp (-c₃ * (dims 0 : ℝ) *
          (-γ_sph +
            (∑ i : Fin (d + 1), (gHid i * prevRadius rHid i - prevRadius rHid i * (δ / 4) -
              γHid i * rHid i ^ 2 / prevRadius rHid i)) +
            (gLast - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) -
              (dims (Fin.last (d + 2)) : ℝ) / (dims 0 : ℝ))))) *
          ((1 - c₃ / (2 * γ_sph)) ^ (-(1 / 2 : ℝ))) ^ (dims 0) *
          (∏ i : Fin (d + 1),
            (fq1Lift (c₃ * prevRadius rHid i) (gHid i) (γHid i)) ^ (dims i.castSucc.succ)) *
          (fq2Lift c₃ (rHid (Fin.last d)) gLast
            (4 * gLast * ν / rHid (Fin.last d) ^ 2)) ^ (dims (Fin.last (d + 2)))) := by
  obtain ⟨hν, hHid, hs2⟩ := (isValidPlDualMulti_iff _ _ _ _ _ _).mp hval
  let s := √(dims 0 : ℝ)
  have hm₀_pos : 0 < (dims 0 : ℝ) := Nat.cast_pos.mpr (NeZero.pos (dims 0))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hm₀_pos
  let ν₁ := 4 * gLast * ν / rHid (Fin.last d) ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let ai : Fin (d + 1) → ℝ := fun i ↦
    gHid i * prevRadius rHid i - prevRadius rHid i * (δ / 4) -
      γHid i * rHid i ^ 2 / prevRadius rHid i
  let aL : ℝ := gLast - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) -
    (dims (Fin.last (d + 2)) : ℝ) / (dims 0 : ℝ))
  let cConst := -c₃ * (dims 0 : ℝ) * (-γ_sph + (∑ i : Fin (d + 1), ai i) + aL)
  let fA : ℝ → ℝ := fun h ↦ Real.exp (c₃ * h ^ 2 / (4 * γ_sph))
  let fB : Fin (d + 1) → ℝ × ℝ → ℝ := fun i p ↦
    Real.exp (-(c₃ * prevRadius rHid i) * fq1Bar p.1 p.2 (gHid i) (γHid i))
  let fC : ℝ → ℝ := fun g ↦
    Real.exp (-(c₃ * (rHid (Fin.last d) ^ 2 / (4 * gLast))) * (g ^ 2 + fq2Bar g ν₁))
  let FA : (Fin (dims 0) → ℝ) → ℝ := fun h₀ ↦ Real.exp cConst * ∏ a : Fin (dims 0), fA (h₀ a)
  let FB : (i : Fin (d + 1)) →
      (Fin (dims i.castSucc.succ) → ℝ) × (Fin (dims i.castSucc.succ) → ℝ) → ℝ :=
    fun i p ↦ ∏ a : Fin (dims i.castSucc.succ), fB i (p.1 a, p.2 a)
  let FC : (Fin (dims (Fin.last (d + 2))) → ℝ) → ℝ :=
    fun gL ↦ ∏ j : Fin (dims (Fin.last (d + 2))), fC (gL j)
  have hrew : ∀ G : GaussianDualMulti dims,
      Real.exp (-c₃ * s * liftedCellLowerBoundMulti mode rHid gHid gLast γ_sph ν γHid δ G) =
        FA (G.2 0) * (∏ i : Fin (d + 1), FB i (G.1 i.castSucc, G.2 i.succ)) *
          FC (G.1 (Fin.last (d + 1))) := by
    intro G; rw [liftedCellLowerBoundMulti_def]
    have hγs : 0 < γ_sph := by linarith
    have hs_sq : s * s = (dims 0 : ℝ) := Real.mul_self_sqrt hm₀_pos.le
    have hA_eq : -c₃ * s * (-γ_sph * s - (∑ a : Fin (dims 0), G.2 0 a ^ 2) / (4 * γ_sph * s)) =
        -c₃ * (dims 0 : ℝ) * (-γ_sph) + ∑ a : Fin (dims 0), c₃ * G.2 0 a ^ 2 / (4 * γ_sph) := by
      rw [mul_sub, show -c₃ * s * (-γ_sph * s) = -c₃ * (s * s) * (-γ_sph) by ring, hs_sq,
        sub_eq_add_neg, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by field_simp [hs_pos.ne', hγs.ne'])
    have hB_eq : -c₃ * s * (∑ i : Fin (d + 1), (ai i * s + s⁻¹ * prevRadius rHid i *
          ∑ a : Fin (dims i.castSucc.succ),
            fq1Bar (G.1 i.castSucc a) (G.2 i.succ a) (gHid i) (γHid i))) =
        -c₃ * (dims 0 : ℝ) * ∑ i : Fin (d + 1), ai i +
          ∑ i : Fin (d + 1), ∑ a : Fin (dims i.castSucc.succ), -(c₃ * prevRadius rHid i) *
            fq1Bar (G.1 i.castSucc a) (G.2 i.succ a) (gHid i) (γHid i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_add, show -c₃ * s * (ai i * s) = -c₃ * (s * s) * ai i by ring, hs_sq,
        show -c₃ * s * (s⁻¹ * prevRadius rHid i * ∑ a, fq1Bar (G.1 i.castSucc a)
          (G.2 i.succ a) (gHid i) (γHid i)) = -(c₃ * prevRadius rHid i) * ∑ a,
            fq1Bar (G.1 i.castSucc a) (G.2 i.succ a) (gHid i) (γHid i) by field_simp [hs_pos.ne'],
        Finset.mul_sum]
    have hC_eq : -c₃ * s * (aL * s + s⁻¹ * (rHid (Fin.last d) ^ 2 / (4 * gLast)) *
          ∑ j : Fin (dims (Fin.last (d + 2))),
            (G.1 (Fin.last (d + 1)) j ^ 2 + fq2Bar (G.1 (Fin.last (d + 1)) j) ν₁)) =
        -c₃ * (dims 0 : ℝ) * aL + ∑ j : Fin (dims (Fin.last (d + 2))),
          -(c₃ * (rHid (Fin.last d) ^ 2 / (4 * gLast))) *
            (G.1 (Fin.last (d + 1)) j ^ 2 + fq2Bar (G.1 (Fin.last (d + 1)) j) ν₁) := by
      rw [mul_add, show -c₃ * s * (aL * s) = -c₃ * (s * s) * aL by ring, hs_sq, ← mul_assoc,
        show -c₃ * s * (s⁻¹ * (rHid (Fin.last d) ^ 2 / (4 * gLast))) =
          -(c₃ * (rHid (Fin.last d) ^ 2 / (4 * gLast))) by field_simp [hs_pos.ne'],
        Finset.mul_sum]
    have hsum_c : -c₃ * (dims 0 : ℝ) * (-γ_sph) + -c₃ * (dims 0 : ℝ) * ∑ i : Fin (d + 1), ai i +
        -c₃ * (dims 0 : ℝ) * aL = cConst := by dsimp [cConst]; ring
    change Real.exp (-c₃ * s * _) = _
    rw [mul_add, mul_add, hA_eq, hB_eq, hC_eq, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum, Real.exp_sum]
    simp_rw [Real.exp_sum]; dsimp [FA, FB, FC, fA, fB, fC]
    rw [← hsum_c, Real.exp_add, Real.exp_add]; ring
  have hfA_int := integrable_exp_mul_sq_div_four_gaussianReal hc₃ hγ_sph
  have hFB_pair : ∀ i : Fin (d + 1),
      Integrable (FB i)
        ((Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1)) ∧
      (∫ p, FB i p ∂((Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1)) =
        (fq1Lift (c₃ * prevRadius rHid i) (gHid i) (γHid i)) ^
          (dims i.castSucc.succ)) := fun i ↦ by
    obtain ⟨hden_i, hb_i, hquad_i⟩ := hHid i
    have hc_i : 0 < c₃ * prevRadius rHid i := mul_pos hc₃ (prevRadius_pos_of_pos hr i)
    obtain ⟨h1, h2⟩ := integrable_and_integral_prod_pi_2d (dims i.castSucc.succ)
      (fun _ ↦ (Real.exp_pos _).le)
      (Real.continuous_exp.comp (continuous_const.mul (continuous_fq1Bar (hgHid i) hden_i)))
      (integrable_exp_fq1Bar_prod hc_i (hgHid i) hden_i hb_i hquad_i)
      (fun x ↦ integrable_exp_fq1Bar_snd (c₃ * prevRadius rHid i) x (hgHid i) hden_i hb_i)
    exact ⟨h1, h2.trans (by simp only [Pi.mul_apply]; rw [← fq1Lift_def])⟩
  have hfC_int := integrable_exp_fq2Bar_gaussianReal c₃ (rHid (Fin.last d)) gLast hν₁
  obtain ⟨hint_all, hval_all⟩ := integrable_and_integral_prod_gaussianDualMulti dims
    ((MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ fA) fun _ ↦ hfA_int).const_mul _)
    (fun i ↦ (hFB_pair i).1)
    (MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ fC) fun _ ↦ hfC_int)
  refine ⟨hint_all.congr (Eventually.of_forall fun G ↦ (hrew G).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hrew), hval_all]
  rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_pow fA,
    MeasureTheory.integral_fintype_prod_eq_pow fC, Fintype.card_fin, Fintype.card_fin,
    integral_exp_mul_sq_div_four_gaussianReal hc₃ hγ_sph,
    integral_exp_fq2Bar_gaussianReal hν₁ hs2, Finset.prod_congr rfl fun i _ ↦ (hFB_pair i).2]

/-- Exact factored Gaussian MGF of `liftedOverflowLowerBoundMulti` under
`gaussianDualMultiMeasure`. -/
theorem integral_exp_liftedOverflowLowerBoundMulti_eq {d : ℕ} {c₃ : ℝ}
    {rHid : Fin (d + 1) → ℝ} {γ_sph M : ℝ} {dims : Fin (d + 3) → ℕ} [NeZero (dims 0)]
    (hc₃ : 0 < c₃) (hγ_sph : c₃ / 2 < γ_sph) :
    Integrable
        (fun G : GaussianDualMulti dims ↦
          Real.exp (-c₃ * √(dims 0 : ℝ) * liftedOverflowLowerBoundMulti c₃ rHid γ_sph M G))
        (gaussianDualMultiMeasure dims) ∧
      (∫ G : GaussianDualMulti dims,
          Real.exp (-c₃ * √(dims 0 : ℝ) * liftedOverflowLowerBoundMulti c₃ rHid γ_sph M G)
          ∂(gaussianDualMultiMeasure dims) =
        Real.exp (-c₃ * (dims 0 : ℝ) * (-γ_sph + (M - c₃ * ∑ i : Fin (d + 1), rHid i ^ 2))) *
          ((1 - c₃ / (2 * γ_sph)) ^ (-(1 / 2 : ℝ))) ^ (dims 0) *
          ∏ i : Fin (d + 1), ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (dims i.castSucc.succ)) := by
  let s := √(dims 0 : ℝ)
  have hm₀_pos : 0 < (dims 0 : ℝ) := Nat.cast_pos.mpr (NeZero.pos (dims 0))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hm₀_pos
  let aM := M - c₃ * ∑ i : Fin (d + 1), rHid i ^ 2
  let cConst := -c₃ * (dims 0 : ℝ) * (-γ_sph + aM)
  let fA : ℝ → ℝ := fun h ↦ Real.exp (c₃ * h ^ 2 / (4 * γ_sph))
  let fB : ℝ × ℝ → ℝ := fun p ↦ Real.exp (1 * p.2 ^ 2 / (4 * 1))
  let FA : (Fin (dims 0) → ℝ) → ℝ := fun h₀ ↦ Real.exp cConst * ∏ a : Fin (dims 0), fA (h₀ a)
  let FB : (i : Fin (d + 1)) →
      (Fin (dims i.castSucc.succ) → ℝ) × (Fin (dims i.castSucc.succ) → ℝ) → ℝ :=
    fun i p ↦ ∏ a : Fin (dims i.castSucc.succ), fB (p.1 a, p.2 a)
  let FC : (Fin (dims (Fin.last (d + 2))) → ℝ) → ℝ := fun _ ↦ 1
  have hrew : ∀ G : GaussianDualMulti dims,
      Real.exp (-c₃ * s * liftedOverflowLowerBoundMulti c₃ rHid γ_sph M G) =
        FA (G.2 0) * (∏ i : Fin (d + 1), FB i (G.1 i.castSucc, G.2 i.succ)) *
          FC (G.1 (Fin.last (d + 1))) := by
    intro G; rw [liftedOverflowLowerBoundMulti_def]
    have hγs : 0 < γ_sph := by linarith
    have hsc : -c₃ * s * ((-γ_sph * s - (∑ a : Fin (dims 0), G.2 0 a ^ 2) / (4 * γ_sph * s)) +
          (aM * s - ∑ i : Fin (d + 1),
            (∑ a : Fin (dims i.castSucc.succ), G.2 i.succ a ^ 2) / (4 * c₃ * s))) =
        (cConst + ∑ a : Fin (dims 0), c₃ * G.2 0 a ^ 2 / (4 * γ_sph)) +
          ∑ i : Fin (d + 1), ∑ a : Fin (dims i.castSucc.succ),
            1 * G.2 i.succ a ^ 2 / (4 * 1) := by
      have h1 : -c₃ * s * ((-γ_sph * s - (∑ a : Fin (dims 0), G.2 0 a ^ 2) / (4 * γ_sph * s)) +
            (aM * s - ∑ i : Fin (d + 1),
              (∑ a : Fin (dims i.castSucc.succ), G.2 i.succ a ^ 2) / (4 * c₃ * s))) =
          (cConst + (c₃ / (4 * γ_sph)) * ∑ a : Fin (dims 0), G.2 0 a ^ 2) +
            (1 / 4) * ∑ i : Fin (d + 1), ∑ a : Fin (dims i.castSucc.succ), G.2 i.succ a ^ 2 := by
        rw [← Finset.sum_div]; dsimp [cConst, s]
        field_simp [hs_pos.ne', hc₃.ne', hγs.ne']; ring_nf
        rw [Real.sq_sqrt hm₀_pos.le]; ring
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg (cConst + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))
        (Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    change Real.exp (-c₃ * s * _) = _
    rw [hsc, Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum]
    simp_rw [Real.exp_sum]; dsimp [FA, FB, FC, fA, fB]; ring
  have hfA_int := integrable_exp_mul_sq_div_four_gaussianReal hc₃ hγ_sph
  have hfB_1d := integrable_exp_mul_sq_div_four_gaussianReal one_pos
    (by norm_num : (1 : ℝ) / 2 < 1)
  have hfB_int : Integrable fB ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hfB_1d.comp_snd (gaussianReal 0 1)
  have hFB_pair : ∀ i : Fin (d + 1),
      Integrable (FB i)
        ((Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1)) ∧
      (∫ p, FB i p ∂((Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1)) =
        ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (dims i.castSucc.succ)) := fun i ↦ by
    obtain ⟨h1, h2⟩ := integrable_and_integral_prod_pi_2d (dims i.castSucc.succ)
      (fun _ ↦ (Real.exp_pos _).le) (by fun_prop) hfB_int (fun _ ↦ hfB_1d)
    refine ⟨h1, h2.trans (congrArg (· ^ (dims i.castSucc.succ)) ?_)⟩
    rw [MeasureTheory.integral_prod fB hfB_int]
    simp only [fB, integral_exp_mul_sq_div_four_gaussianReal one_pos
      (by norm_num : (1 : ℝ) / 2 < 1), integral_const, probReal_univ, one_smul]
    rw [show (1 : ℝ) - 1 / (2 * 1) = 2⁻¹ by norm_num, Real.inv_rpow two_pos.le,
      Real.rpow_neg two_pos.le, inv_inv]
  obtain ⟨hint_all, hval_all⟩ := integrable_and_integral_prod_gaussianDualMulti dims
    ((MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ fA) fun _ ↦ hfA_int).const_mul _)
    (fun i ↦ (hFB_pair i).1) (integrable_const 1)
  refine ⟨hint_all.congr (Eventually.of_forall fun G ↦ (hrew G).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hrew), hval_all]
  rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_pow fA, Fintype.card_fin,
    integral_exp_mul_sq_div_four_gaussianReal hc₃ hγ_sph, integral_const, probReal_univ, one_smul,
    mul_one, Finset.prod_congr rfl fun i _ ↦ (hFB_pair i).2]

end

/-! ### Part 3: Unconditional Multi-Layer Lifted Bridge and Injectivity Theorems -/

private lemma sum_relu_idx_eq {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (xvec : (j : Fin (d + 3)) → Fin (dims j) → ℝ) (G : GaussianDualMulti dims)
    (i : Fin (d + 1)) :
    (∑ a : Fin (dims i.succ.castSucc), relu (xvec i.succ.castSucc a) * G.2 i.succ a) =
      ∑ a : Fin (dims i.castSucc.succ), relu (xvec i.castSucc.succ a) * G.2 i.succ a :=
  rfl

private lemma layerInputNorm_eq_prevRadius {d : ℕ} {dims : Fin (d + 3) → ℕ}
    {xvec : (j : Fin (d + 3)) → Fin (dims j) → ℝ} {rHid : Fin (d + 1) → ℝ} {s : ℝ}
    (hs_rv : ∀ k : Fin (d + 1),
      euclNorm (reluVec (xvec k.castSucc.succ)) = rHid k * s ^ (k.val + 1))
    (i : Fin (d + 1)) :
    (if i.val = 0 then 1 else euclNorm (reluVec (xvec i.castSucc.castSucc))) =
      prevRadius rHid i * s ^ i.val := by
  cases d with
  | zero => have hi : i = 0 := Fin.eq_zero i; subst hi; simp [prevRadius_zero]
  | succ _ =>
    refine Fin.cases (by simp [prevRadius_zero]) (fun k ↦ ?_) i
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      prevRadius_succ]
    exact hs_rv k.castSucc

private lemma secant_mul_le_lifted {g N D δ : ℝ} (hg : 0 < g) (hD : 0 < D)
    (hk : g + (N / D) ^ 2 / (4 * g) - δ / 4 ≤ N / D) :
    (g - δ / 4) * D + N ^ 2 / (4 * g * D) ≤ N := by
  have h1 : (N / D) ^ 2 / (4 * g) * D = N ^ 2 / (4 * g * D) := by field_simp [hD.ne', hg.ne']
  nlinarith only [mul_le_mul_of_nonneg_right hk hD.le, h1, div_mul_cancel₀ N hD.ne']

private lemma log_exp_mul_pow_prod {ι : Type*} [Fintype ι] {A p₁ : ℝ} {f : ι → ℝ}
    {n : ℕ} {m : ι → ℕ} (hp₁ : 0 < p₁) (hf : ∀ i, 0 < f i) :
    Real.log (Real.exp A * p₁ ^ n * ∏ i : ι, f i ^ m i) =
      A + (n : ℝ) * Real.log p₁ + ∑ i : ι, (m i : ℝ) * Real.log (f i) := by
  have hprod : 0 < ∏ i : ι, f i ^ m i := Finset.prod_pos fun i _ ↦ pow_pos (hf i) _
  rw [Real.log_mul (mul_pos (Real.exp_pos A) (pow_pos hp₁ n)).ne' hprod.ne',
    Real.log_mul (Real.exp_pos A).ne' (pow_pos hp₁ n).ne', Real.log_exp, Real.log_pow,
    Real.log_prod fun i _ ↦ (pow_pos (hf i) _).ne']
  simp_rw [Real.log_pow]

private lemma hidden_cell_lifted {d : ℕ} {dims : Fin (d + 3) → ℕ} [NeZero (dims 0)]
    (G : GaussianDualMulti dims) (xvec : (j : Fin (d + 3)) → Fin (dims j) → ℝ)
    {rHid : Fin (d + 1) → ℝ} {gHid γHid δ : ℝ} (i : Fin (d + 1))
    (hr : ∀ k, 0 < rHid k) (hg : 0 < gHid) (hden : 0 < 1 + 4 * γHid * gHid)
    (hrz : euclNorm (reluVec (xvec i.castSucc.succ)) = rHid i * √(dims 0 : ℝ) ^ (i.val + 1))
    (hk : gHid + (((√(dims 0 : ℝ))⁻¹ ^ i.val * euclNorm (fun a ↦
        (prevRadius rHid i * √(dims 0 : ℝ) ^ i.val) * G.1 i.castSucc a -
          xvec i.castSucc.succ a)) / (prevRadius rHid i * √(dims 0 : ℝ))) ^ 2 /
        (4 * gHid) - δ / 4 ≤
      ((√(dims 0 : ℝ))⁻¹ ^ i.val * euclNorm (fun a ↦
        (prevRadius rHid i * √(dims 0 : ℝ) ^ i.val) * G.1 i.castSucc a -
          xvec i.castSucc.succ a)) / (prevRadius rHid i * √(dims 0 : ℝ))) :
    (gHid * prevRadius rHid i - prevRadius rHid i * (δ / 4) -
        γHid * rHid i ^ 2 / prevRadius rHid i) * √(dims 0 : ℝ) +
      (√(dims 0 : ℝ))⁻¹ * prevRadius rHid i *
        ∑ a : Fin (dims i.castSucc.succ), fq1Bar (G.1 i.castSucc a) (G.2 i.succ a) gHid γHid ≤
      (√(dims 0 : ℝ))⁻¹ ^ i.val * euclNorm (fun a ↦
        (prevRadius rHid i * √(dims 0 : ℝ) ^ i.val) * G.1 i.castSucc a -
          xvec i.castSucc.succ a) +
        (√(dims 0 : ℝ))⁻¹ ^ (i.val + 1) *
          ∑ a : Fin (dims i.castSucc.succ), relu (xvec i.castSucc.succ a) * G.2 i.succ a := by
  have hm₀_pos : 0 < (dims 0 : ℝ) := Nat.cast_pos.mpr (NeZero.pos (dims 0))
  have hsn : 0 < √(dims 0 : ℝ) := Real.sqrt_pos.mpr hm₀_pos
  have hp : 0 < prevRadius rHid i := prevRadius_pos_of_pos hr i
  let N_i := (√(dims 0 : ℝ))⁻¹ ^ i.val * euclNorm (fun a ↦
    (prevRadius rHid i * √(dims 0 : ℝ) ^ i.val) * G.1 i.castSucc a - xvec i.castSucc.succ a)
  let w : Fin (dims i.castSucc.succ) → ℝ :=
    fun a ↦ xvec i.castSucc.succ a / (prevRadius rHid i * √(dims 0 : ℝ) ^ i.val)
  have hnorm_sc : (gHid * prevRadius rHid i - prevRadius rHid i * (δ / 4)) * √(dims 0 : ℝ) +
      N_i ^ 2 / (4 * gHid * prevRadius rHid i * √(dims 0 : ℝ)) ≤ N_i := by
    have h1 := secant_mul_le_lifted hg (mul_pos hp hsn) hk
    dsimp only [N_i]; rw [mul_assoc (4 * gHid) (prevRadius rHid i) √(dims 0 : ℝ)]
    linarith only [h1, show (gHid * prevRadius rHid i - prevRadius rHid i * (δ / 4)) *
      √(dims 0 : ℝ) = (gHid - δ / 4) * (prevRadius rHid i * √(dims 0 : ℝ)) by ring]
  have hN_sq : N_i ^ 2 = prevRadius rHid i ^ 2 * ∑ a, (G.1 i.castSucc a - w a) ^ 2 := by
    dsimp [N_i, w]; rw [mul_pow, euclNorm_sq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_pow, show (√(dims 0 : ℝ))⁻¹ ^ i.val * (prevRadius rHid i * √(dims 0 : ℝ) ^ i.val *
        G.1 i.castSucc a - xvec i.castSucc.succ a) =
        prevRadius rHid i * (G.1 i.castSucc a - w a) by
      dsimp [w]; rw [inv_pow]; field_simp [hp.ne', hsn.ne'], mul_pow]
  have hrelu_w (a : Fin (dims i.castSucc.succ)) : relu (w a) =
      relu (xvec i.castSucc.succ a) / (prevRadius rHid i * √(dims 0 : ℝ) ^ i.val) := by
    simp only [w, relu_def, div_eq_mul_inv]
    rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr (mul_pos hp (pow_pos hsn _)).le), zero_mul]
  have hrz_w : ∑ a, relu (w a) ^ 2 = (rHid i ^ 2 / prevRadius rHid i ^ 2) * (dims 0 : ℝ) := by
    have hz : ∑ a, relu (xvec i.castSucc.succ a) ^ 2 =
        rHid i ^ 2 * √(dims 0 : ℝ) ^ (2 * (i.val + 1)) := by
      have heq : ∑ a, relu (xvec i.castSucc.succ a) ^ 2 =
          euclNorm (reluVec (xvec i.castSucc.succ)) ^ 2 := by
        rw [euclNorm_sq]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [TauCeti.Probability.reluVec_apply]
      rw [heq, hrz, mul_pow, ← pow_mul, mul_comm (i.val + 1) 2]
    simp_rw [hrelu_w, div_pow, ← Finset.sum_div, hz, mul_pow]
    rw [show 2 * (i.val + 1) = 2 * i.val + 2 by ring, pow_add, pow_two, ← pow_mul,
      mul_comm i.val 2, Real.sq_sqrt hm₀_pos.le]; field_simp [hp.ne', hsn.ne']
  have hsum_fq1 := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
    fq1Bar_le_fq1InnerObj (g₁ := G.1 i.castSucc a) (h₂ := G.2 i.succ a) hg hden (w a)
  have hsum_eq : (√(dims 0 : ℝ))⁻¹ * prevRadius rHid i * ∑ a : Fin (dims i.castSucc.succ),
      fq1InnerObj (G.1 i.castSucc a) (G.2 i.succ a) gHid γHid (w a) =
      N_i ^ 2 / (4 * gHid * prevRadius rHid i * √(dims 0 : ℝ)) +
        (√(dims 0 : ℝ))⁻¹ ^ (i.val + 1) *
          ∑ a : Fin (dims i.castSucc.succ), relu (xvec i.castSucc.succ a) * G.2 i.succ a +
        (γHid * rHid i ^ 2 / prevRadius rHid i) * √(dims 0 : ℝ) := by
    simp_rw [fq1InnerObj_def, Finset.sum_add_distrib, mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [hN_sq, ← Finset.sum_div]; field_simp [hp.ne', hsn.ne', hg.ne']
    · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hrelu_w, pow_succ, inv_pow]; field_simp [hp.ne', hsn.ne']
    · rw [← Finset.mul_sum, hrz_w]; field_simp [hp.ne', hsn.ne']
      rw [Real.sq_sqrt hm₀_pos.le]; ring
  have hm := mul_le_mul_of_nonneg_left hsum_fq1 (mul_nonneg (inv_nonneg.mpr hsn.le) hp.le)
  change _ ≤ N_i + _; linarith only [hnorm_sc, hm, hsum_eq]

private lemma last_cell_lifted (mode : InjectivityMode) {d : ℕ} {dims : Fin (d + 3) → ℕ}
    [NeZero (dims 0)] (G : GaussianDualMulti dims) (t : Fin (dims (Fin.last (d + 2))) → ℝ)
    {rLast gLast ν δ : ℝ} (hr : 0 < rLast) (hg : 0 < gLast) (hν : 0 ≤ ν)
    (ht_inj : fInj mode (dims 0) t < 0)
    (hk : gLast + (((√(dims 0 : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦
        (rLast * √(dims 0 : ℝ) ^ (d + 1)) * G.1 (Fin.last (d + 1)) j - t j)) /
        √(dims 0 : ℝ)) ^ 2 / (4 * gLast) - δ / 4 ≤
      ((√(dims 0 : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦
        (rLast * √(dims 0 : ℝ) ^ (d + 1)) * G.1 (Fin.last (d + 1)) j - t j)) /
        √(dims 0 : ℝ)) :
    (gLast - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) -
        (dims (Fin.last (d + 2)) : ℝ) / (dims 0 : ℝ))) * √(dims 0 : ℝ) +
      (√(dims 0 : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
        ∑ j : Fin (dims (Fin.last (d + 2))),
          (G.1 (Fin.last (d + 1)) j ^ 2 +
            fq2Bar (G.1 (Fin.last (d + 1)) j) (4 * gLast * ν / rLast ^ 2)) ≤
      (√(dims 0 : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦
        (rLast * √(dims 0 : ℝ) ^ (d + 1)) * G.1 (Fin.last (d + 1)) j - t j) := by
  have hm₀_pos : 0 < (dims 0 : ℝ) := Nat.cast_pos.mpr (NeZero.pos (dims 0))
  have hsn : 0 < √(dims 0 : ℝ) := Real.sqrt_pos.mpr hm₀_pos
  let N_L := (√(dims 0 : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦
    (rLast * √(dims 0 : ℝ) ^ (d + 1)) * G.1 (Fin.last (d + 1)) j - t j)
  let ν₁ := 4 * gLast * ν / rLast ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let v : Fin (dims (Fin.last (d + 2))) → ℝ := fun j ↦ t j / (rLast * √(dims 0 : ℝ) ^ (d + 1))
  have hN_sq : N_L ^ 2 = rLast ^ 2 * ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2 := by
    dsimp [N_L, v]; rw [mul_pow, euclNorm_sq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_pow, show (√(dims 0 : ℝ))⁻¹ ^ (d + 1) * (rLast * √(dims 0 : ℝ) ^ (d + 1) *
        G.1 (Fin.last (d + 1)) j - t j) = rLast * (G.1 (Fin.last (d + 1)) j - v j) by
      dsimp [v]; rw [inv_pow]; field_simp [hr.ne', hsn.ne'], mul_pow]
  have hnorm_sc : (gLast - δ / 4) * √(dims 0 : ℝ) +
      (√(dims 0 : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
        ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2 ≤ N_L := by
    have h1 := secant_mul_le_lifted hg hsn hk
    have h2 : N_L ^ 2 / (4 * gLast * √(dims 0 : ℝ)) = (√(dims 0 : ℝ))⁻¹ *
        (rLast ^ 2 / (4 * gLast)) * ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2 := by
      rw [hN_sq]; field_simp [hsn.ne', hg.ne']
    dsimp only [N_L] at h1 h2 ⊢; linarith only [h1, h2]
  have hinj_le : (activeSupportCard t : ℝ) ≤ (mode.threshold 1 : ℝ) * (dims 0 : ℝ) := by
    have hfi' : (activeSupportCard t : ℝ) ≤ (mode.threshold (dims 0) : ℝ) := by
      exact_mod_cast ((fInj_lt_zero_iff mode (dims 0) t).mp ht_inj).le
    rwa [mode_threshold_cast_eq_bridge mode (dims 0)] at hfi'
  have hcard :=
    activeSupportCard_eq_half_sum_one_add_posSignInd t (mul_pos hr (pow_pos hsn (d + 1)))
  have hν_nonpos : (2 * ν / √(dims 0 : ℝ)) * ((1 / 2) * (∑ j : Fin (dims (Fin.last (d + 2))),
      (1 + posSignInd (v j))) - (mode.threshold 1 : ℝ) * (dims 0 : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith only [hν]) hsn.le)
      (by linarith only [hinj_le, hcard])
  have hsum_fq2 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    add_fq2Bar_le_sq_add_mul_posSignInd (G.1 (Fin.last (d + 1)) j) hν₁ (v j)
  have hcoef : (√(dims 0 : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) * ν₁ = ν / √(dims 0 : ℝ) := by
    dsimp [ν₁]; field_simp [hsn.ne', hg.ne', hr.ne']
  have hsum_eq : (√(dims 0 : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) * ∑ j,
      ((G.1 (Fin.last (d + 1)) j - v j) ^ 2 + ν₁ * posSignInd (v j)) =
      (√(dims 0 : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
          ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2 +
        (ν / √(dims 0 : ℝ)) * ∑ j, posSignInd (v j) := by
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc, hcoef]; rfl
  have hconst_eq : (2 * ν / √(dims 0 : ℝ)) * ((1 / 2) * (∑ j : Fin (dims (Fin.last (d + 2))),
      (1 + posSignInd (v j))) - (mode.threshold 1 : ℝ) * (dims 0 : ℝ)) =
      -(ν * (2 * (mode.threshold 1 : ℝ) -
          (dims (Fin.last (d + 2)) : ℝ) / (dims 0 : ℝ)) * √(dims 0 : ℝ)) +
        (ν / √(dims 0 : ℝ)) * ∑ j : Fin (dims (Fin.last (d + 2))), posSignInd (v j) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; field_simp [hsn.ne', hm₀_pos.ne']; ring_nf
    rw [Real.sq_sqrt hm₀_pos.le]; ring_nf
  have hm := mul_le_mul_of_nonneg_left hsum_fq2
    (by positivity : 0 ≤ (√(dims 0 : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)))
  dsimp only [ν₁] at hm hsum_eq
  calc (gLast - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) -
          (dims (Fin.last (d + 2)) : ℝ) / (dims 0 : ℝ))) * √(dims 0 : ℝ) +
        (√(dims 0 : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
          ∑ j, (G.1 (Fin.last (d + 1)) j ^ 2 +
            fq2Bar (G.1 (Fin.last (d + 1)) j) (4 * gLast * ν / rLast ^ 2))
      ≤ (gLast - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) -
            (dims (Fin.last (d + 2)) : ℝ) / (dims 0 : ℝ))) * √(dims 0 : ℝ) +
          ((√(dims 0 : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
              ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2 +
            (ν / √(dims 0 : ℝ)) * ∑ j, posSignInd (v j)) :=
        add_le_add_right (hm.trans_eq hsum_eq) _
    _ = ((gLast - δ / 4) * √(dims 0 : ℝ) + (√(dims 0 : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
          ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2) +
        (-(ν * (2 * (mode.threshold 1 : ℝ) -
            (dims (Fin.last (d + 2)) : ℝ) / (dims 0 : ℝ)) * √(dims 0 : ℝ)) +
          (ν / √(dims 0 : ℝ)) * ∑ j, posSignInd (v j)) := by rw [sub_mul]; ring
    _ ≤ N_L + 0 := add_le_add hnorm_sc (hconst_eq ▸ hν_nonpos)
    _ = N_L := add_zero N_L

private lemma exp_neg_fRdLiftedMultiAtRBall_le_sum (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} {c₃ : ℝ} {rHid : Fin (d + 1) → ℝ} {γ_sph δ M : ℝ}
    {N : ℕ} [NeZero N] {dims : Fin (d + 3) → ℕ} [∀ j, NeZero (dims j)]
    (hc₃ : 0 < c₃) (hr : ∀ i, 0 < rHid i) (hrR : ∀ i, rHid i ≤ R i.castSucc)
    (hR_last : 0 ≤ R (Fin.last (d + 1))) (hγ_sph : 0 < γ_sph) (hδ : 0 < δ)
    (hM0 : M ≤ (N : ℝ) * δ) (hMi : ∀ i, M ≤ prevRadius rHid i * ((N : ℝ) * δ))
    (νMap : (((i : Fin (d + 1)) → Fin N) × Fin N) → ℝ)
    (γMap : (((i : Fin (d + 1)) → Fin N) × Fin N) → Fin (d + 1) → ℝ)
    (hν : ∀ p, 0 ≤ νMap p) (hden : ∀ p i, 0 < 1 + 4 * γMap p i * gridGamma δ (p.1 i))
    (G : GaussianDualMulti dims) :
    Real.exp (-c₃ * √(dims 0 : ℝ) *
        fRdLiftedMultiAtRBall mode R dims G (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1))) ≤
      Real.exp (-c₃ * √(dims 0 : ℝ) * liftedOverflowLowerBoundMulti c₃ rHid γ_sph M G) +
        ∑ p : ((i : Fin (d + 1)) → Fin N) × Fin N,
          Real.exp (-c₃ * √(dims 0 : ℝ) *
            liftedCellLowerBoundMulti mode rHid (fun i ↦ gridGamma δ (p.1 i))
              (gridGamma δ p.2) γ_sph (νMap p) (γMap p) δ G) := by
  classical
  let s := √(dims 0 : ℝ)
  have hm₀_pos : 0 < (dims 0 : ℝ) := Nat.cast_pos.mpr (NeZero.pos (dims 0))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hm₀_pos
  let menu : Option (((i : Fin (d + 1)) → Fin N) × Fin N) → ℝ := fun q ↦ match q with
    | none => liftedOverflowLowerBoundMulti c₃ rHid γ_sph M G
    | some p => liftedCellLowerBoundMulti mode rHid (fun i ↦ gridGamma δ (p.1 i))
        (gridGamma δ p.2) γ_sph (νMap p) (γMap p) δ G
  have hlow_menu : Finset.univ.inf' Finset.univ_nonempty menu ≤
      fRdLiftedMultiAtRBall mode R dims G (fun i ↦ rHid i * s ^ (i.val + 1)) := by
    rw [fRdLiftedMultiAtRBall_def]
    obtain ⟨_, ⟨⟨x₀, hx₀⟩⟩⟩ := sliceMulti_compact_nonempty mode hR_last dims
      (fun i ↦ mul_nonneg (hr i).le (pow_nonneg hs_pos.le _))
      (fun i ↦ mul_le_mul_of_nonneg_right (hrR i) (pow_nonneg hs_pos.le _))
    rw [mem_sliceSetMulti_iff] at hx₀
    refine le_csInf ⟨_, x₀, hx₀.1, hx₀.2.1, hx₀.2.2.1, hx₀.2.2.2, rfl⟩ ?_
    rintro v ⟨xvec, hx0, _, hrv, hinj, rfl⟩
    simp only [mem_innerSetMulti_iff, sSup_phiRdMulti_eq]
    have hpartA : -γ_sph * s - (∑ a : Fin (dims 0), G.2 0 a ^ 2) / (4 * γ_sph * s) ≤
        ∑ a : Fin (dims 0), xvec 0 a * G.2 0 a := by
      have hcs := neg_le_of_abs_le (abs_sum_mul_le_euclNorm (xvec 0) (G.2 0))
      rw [hx0, one_mul] at hcs
      have hsq := sqrt_le_add_div_four
        (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ sq_nonneg (G.2 0 a))
        (mul_pos hγ_sph hs_pos)
      rw [← euclNorm_def, ← mul_assoc] at hsq
      have h1 := neg_le_neg hsq; rw [neg_add, ← neg_mul, ← sub_eq_add_neg] at h1
      exact h1.trans hcs
    have hrelu_split : (∑ l : Fin (d + 2), if l.val = 0 then 0 else (s⁻¹) ^ l.val *
        ∑ a : Fin (dims l.castSucc), relu (xvec l.castSucc a) * G.2 l a) =
        ∑ i : Fin (d + 1), (s⁻¹) ^ (i.val + 1) *
          ∑ a : Fin (dims i.castSucc.succ), relu (xvec i.castSucc.succ a) * G.2 i.succ a := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg ((s⁻¹) ^ (i.val + 1) * ·)
        (sum_relu_idx_eq xvec G i)
    let N_i : Fin (d + 1) → ℝ := fun i ↦ (s⁻¹) ^ i.val * euclNorm (fun a ↦
      (prevRadius rHid i * s ^ i.val) * G.1 i.castSucc a - xvec i.castSucc.succ a)
    let N_L : ℝ := (s⁻¹) ^ (d + 1) * euclNorm (fun j ↦
      (rHid (Fin.last d) * s ^ (d + 1)) * G.1 (Fin.last (d + 1)) j - xvec (Fin.last (d + 2)) j)
    have hnorm_split : (∑ l : Fin (d + 2), (s⁻¹) ^ l.val * euclNorm (fun a ↦
        (if l.val = 0 then 1 else euclNorm (reluVec (xvec l.castSucc))) * G.1 l a -
          xvec l.succ a)) = (∑ i : Fin (d + 1), N_i i) + N_L := by
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
      · rw [Fin.val_castSucc, layerInputNorm_eq_prevRadius hrv i]
      · simp only [Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [show euclNorm (reluVec (xvec (Fin.last (d + 1)).castSucc)) =
          rHid (Fin.last d) * s ^ (d + 1) from hrv (Fin.last d)]; rfl
    let uHid : Fin (d + 1) → ℝ := fun i ↦ N_i i / (prevRadius rHid i * s)
    let uLast : ℝ := N_L / s
    by_cases hu_box : (∀ i : Fin (d + 1), uHid i ≤ (N : ℝ) * δ) ∧ uLast ≤ (N : ℝ) * δ
    · choose kHid hkHid using fun i : Fin (d + 1) ↦ exists_gridGamma_secant_le hδ
        (div_nonneg (mul_nonneg (by positivity) (euclNorm_nonneg _))
          (mul_pos (prevRadius_pos_of_pos hr i) hs_pos).le) (hu_box.1 i)
      obtain ⟨kLast, hkLast⟩ := exists_gridGamma_secant_le hδ
        (div_nonneg (mul_nonneg (by positivity) (euclNorm_nonneg _)) hs_pos.le) hu_box.2
      let p := (kHid, kLast)
      refine (Finset.inf'_le menu (Finset.mem_univ (some p))).trans ?_
      dsimp [menu]; rw [liftedCellLowerBoundMulti_def]
      have hhid := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        hidden_cell_lifted G xvec i hr (gridGamma_pos hδ (p.1 i)) (hden p i) (hrv i) (hkHid i)
      have hlast := last_cell_lifted mode G (xvec (Fin.last (d + 2))) (hr (Fin.last d))
        (gridGamma_pos hδ p.2) (hν p) hinj hkLast
      dsimp only [N_i, N_L, s] at hnorm_split hhid hlast hpartA hrelu_split
      rw [hrelu_split, hnorm_split]; simp_rw [Finset.sum_add_distrib] at hhid hlast ⊢; linarith
    · have hu_gt : M * s < (∑ i : Fin (d + 1), N_i i) + N_L := by
        have hhid_nn : ∀ i, 0 ≤ N_i i := fun i ↦ mul_nonneg (by positivity) (euclNorm_nonneg _)
        have hlast_nn : 0 ≤ N_L := mul_nonneg (by positivity) (euclNorm_nonneg _)
        by_cases hu1 : ∀ i : Fin (d + 1), uHid i ≤ (N : ℝ) * δ
        · linarith only [(lt_div_iff₀ hs_pos).mp (not_le.mp fun h2 ↦ hu_box ⟨hu1, h2⟩),
            mul_le_mul_of_nonneg_right hM0 hs_pos.le,
            Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hhid_nn i]
        · push Not at hu1; obtain ⟨i₀, hi₀⟩ := hu1
          have hMs := mul_le_mul_of_nonneg_right (hMi i₀) hs_pos.le
          rw [mul_comm (prevRadius rHid i₀) ((N : ℝ) * δ), mul_assoc] at hMs
          linarith only [(lt_div_iff₀ (mul_pos (prevRadius_pos_of_pos hr i₀) hs_pos)).mp hi₀,
            hMs, Finset.single_le_sum (fun i _ ↦ hhid_nn i) (Finset.mem_univ i₀), hlast_nn]
      refine (Finset.inf'_le menu (Finset.mem_univ none)).trans ?_
      dsimp [menu]; rw [liftedOverflowLowerBoundMulti_def]
      have hrelu_i (i : Fin (d + 1)) :
          -(c₃ * rHid i ^ 2 * s + (∑ a : Fin (dims i.castSucc.succ), G.2 i.succ a ^ 2) /
              (4 * c₃ * s)) ≤
            (s⁻¹) ^ (i.val + 1) *
              ∑ a : Fin (dims i.castSucc.succ), relu (xvec i.castSucc.succ a) * G.2 i.succ a := by
        have heq : (∑ a : Fin (dims i.castSucc.succ), relu (xvec i.castSucc.succ a) *
            G.2 i.succ a) = ∑ a, reluVec (xvec i.castSucc.succ) a * G.2 i.succ a :=
          Finset.sum_congr rfl fun a _ ↦ by rw [TauCeti.Probability.reluVec_apply]
        have hcs := neg_le_of_abs_le
          (abs_sum_mul_le_euclNorm (reluVec (xvec i.castSucc.succ)) (G.2 i.succ))
        rw [hrv i] at hcs
        have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (s⁻¹) ^ (i.val + 1))
        have hcan : (s⁻¹) ^ (i.val + 1) * -(rHid i * s ^ (i.val + 1) * euclNorm (G.2 i.succ)) =
            -(rHid i * euclNorm (G.2 i.succ)) := by rw [inv_pow]; field_simp [hs_pos.ne']
        have hsq := sqrt_le_add_div_four
          (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ sq_nonneg (G.2 i.succ a))
          (mul_pos (mul_pos hc₃ (hr i)) hs_pos)
        rw [← euclNorm_def] at hsq
        have hmul_r : rHid i * euclNorm (G.2 i.succ) ≤ c₃ * rHid i ^ 2 * s +
            (∑ a : Fin (dims i.castSucc.succ), G.2 i.succ a ^ 2) / (4 * c₃ * s) :=
          (mul_le_mul_of_nonneg_left hsq (hr i).le).trans_eq
            (by field_simp [hc₃.ne', (hr i).ne', hs_pos.ne']; rfl)
        rw [heq]; linarith only [hcan ▸ hm, hmul_r]
      have hrelu_sum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hrelu_i i
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum] at hrelu_sum
      dsimp only [s] at hpartA hu_gt hrelu_sum; rw [hrelu_split, hnorm_split]; linarith
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty menu
  have hexp_le : Real.exp (-c₃ * s *
      fRdLiftedMultiAtRBall mode R dims G (fun i ↦ rHid i * s ^ (i.val + 1))) ≤
      Real.exp (-c₃ * s * menu q₀) := by
    rw [Real.exp_le_exp, ← hq₀]
    exact mul_le_mul_of_nonpos_left hlow_menu (by linarith [mul_pos hc₃ hs_pos])
  exact (hexp_le.trans (Finset.single_le_sum (f := fun q ↦ Real.exp (-c₃ * s * menu q))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ q₀))).trans_eq
    (Fintype.sum_option fun q ↦ Real.exp (-c₃ * s * menu q))

public section

/-- Unconditional finite-`n`-to-asymptotic lower-bound bridge for `liftedDualPotMulti`: if `V`
minorizes `sup_{(ν, γHid)} plRdtKernelMulti` for all positive `(gbarHid, gbarLast)`, then
`V - ε ≤ liftedDualPotMulti mode R c₃ rHid m n` holds eventually along `n → ∞`. -/
theorem eventually_ge_sub_liftedDualPotMulti (mode : InjectivityMode) {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} {αLast : ℝ} {R : Fin (d + 2) → ℝ} {c₃ : ℝ}
    {rHid : Fin (d + 1) → ℝ} {V : ℝ} {m : ℕ → Fin (d + 3) → ℕ}
    (hprop : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αHid) αLast))
    (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast) (hc₃ : 0 < c₃)
    (hr : ∀ i, 0 < rHid i) (hrR : ∀ i, rHid i ≤ R i.castSucc) (hR_last : 0 ≤ R (Fin.last (d + 1)))
    (hV : ∀ (gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
      (∀ i, 0 < gbarHid i) → 0 < gbarLast →
      ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
        IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
        V ≤ plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, V - ε ≤ liftedDualPotMulti mode R c₃ rHid m n := by
  classical
  let α : Fin (d + 3) → ℝ := Fin.snoc (Fin.cons 1 αHid) αLast
  have hα : ∀ j : Fin (d + 3), 0 < α j := fun j ↦ Fin.lastCases (by simpa [α] using hαLast)
    (fun k ↦ by simpa [α] using Fin.cases zero_lt_one hαHid k) j
  obtain ⟨hm₀, _, hlim⟩ := (isProportionalRegime_iff m α).mp hprop
  have hlim_hid : ∀ i : Fin (d + 1),
      Tendsto (fun n : ℕ ↦ (m n i.castSucc.succ : ℝ) / (n : ℝ)) atTop (𝓝 (αHid i)) := fun i ↦ by
    have hα_eq : α i.castSucc.succ = αHid i := by
      dsimp [α]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ]
    simpa only [hα_eq] using hlim i.castSucc.succ
  have hlim_last : Tendsto (fun n : ℕ ↦ (m n (Fin.last (d + 2)) : ℝ) / (n : ℝ)) atTop
      (𝓝 αLast) := by
    simpa only [show α (Fin.last (d + 2)) = αLast from Fin.snoc_last _ _] using
      hlim (Fin.last (d + 2))
  let γ_sph := gammaSphHat c₃
  have hγ_sph : c₃ / 2 < γ_sph := half_lt_gammaSphHat c₃
  have hγ_pos : 0 < γ_sph := by linarith [hc₃]
  let Cprev : ℝ := 1 + ∑ i : Fin (d + 1), prevRadius rHid i
  have hCprev : 0 < Cprev := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (prevRadius_pos_of_pos hr i).le
    dsimp [Cprev]; linarith
  let δ := ε / Cprev
  have hδ : 0 < δ := div_pos hε hCprev
  let rMin : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty (prevRadius rHid))
  have hrMin : 0 < rMin := lt_min one_pos
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ prevRadius_pos_of_pos hr i)
  let M := max 1 (V - (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) - sphSaddleObj c₃ γ_sph +
    c₃ * ∑ i : Fin (d + 1), rHid i ^ 2 +
    (∑ i : Fin (d + 1), (αHid i / (2 * c₃)) * Real.log 2) + 1)
  let N : ℕ := max 1 ⌈(M / rMin) / δ⌉₊
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le one_pos (le_max_left _ _))⟩
  have hMr : M ≤ rMin * ((N : ℝ) * δ) := ((div_le_iff₀ hrMin).mp ((div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))))).trans_eq (mul_comm _ _)
  have hM0 : M ≤ (N : ℝ) * δ := hMr.trans
    (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg N) hδ.le) (min_le_left _ _))
  have hMi : ∀ i : Fin (d + 1), M ≤ prevRadius rHid i * ((N : ℝ) * δ) := fun i ↦ hMr.trans
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
      (mul_nonneg (Nat.cast_nonneg N) hδ.le))
  let GridP := ((i : Fin (d + 1)) → Fin N) × Fin N
  have hchoice : ∀ p : GridP, ∃ q : ℝ × (Fin (d + 1) → ℝ),
      IsValidPlDualMulti c₃ rHid (fun i ↦ gridGamma δ (p.1 i)) (gridGamma δ p.2) q.1 q.2 ∧
      V ≤ plRdtKernelMulti mode αHid αLast c₃ rHid (fun i ↦ gridGamma δ (p.1 i))
        (gridGamma δ p.2) q.1 q.2 := fun p ↦ by
    obtain ⟨ν, γHid, h1, h2⟩ := hV _ _ (fun i ↦ gridGamma_pos hδ (p.1 i)) (gridGamma_pos hδ p.2)
    exact ⟨(ν, γHid), h1, h2⟩
  choose dualPair hdualValid hdualLe using hchoice
  let νMap : GridP → ℝ := fun p ↦ (dualPair p).1
  let γMap : GridP → Fin (d + 1) → ℝ := fun p ↦ (dualPair p).2
  let R_tar := (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) - V + ε / 2
  let overRate (rHidRatio : Fin (d + 1) → ℝ) : ℝ :=
    γ_sph - (M - c₃ * ∑ i : Fin (d + 1), rHid i ^ 2) -
      (1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph)) +
      ∑ i : Fin (d + 1), (rHidRatio i / (2 * c₃)) * Real.log 2
  let cellRate (rHidRatio : Fin (d + 1) → ℝ) (rLastRatio : ℝ) (p : GridP) : ℝ :=
    -(-γ_sph + (∑ i : Fin (d + 1), (gridGamma δ (p.1 i) * prevRadius rHid i -
          prevRadius rHid i * (δ / 4) - γMap p i * rHid i ^ 2 / prevRadius rHid i)) +
        (gridGamma δ p.2 - δ / 4 - νMap p * (2 * (mode.threshold 1 : ℝ) - rLastRatio))) -
      (1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph)) +
      (∑ i : Fin (d + 1), (rHidRatio i / c₃) *
        Real.log (fq1Lift (c₃ * prevRadius rHid i) (gridGamma δ (p.1 i)) (γMap p i))) +
      (rLastRatio / c₃) * Real.log (fq2Lift c₃ (rHid (Fin.last d)) (gridGamma δ p.2)
        (4 * gridGamma δ p.2 * νMap p / rHid (Fin.last d) ^ 2))
  have hover_lt : overRate αHid < R_tar + ε / 4 := by
    have hsph : γ_sph - (1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph)) =
        -sphSaddleObj c₃ γ_sph := by rw [sphSaddleObj_def]; ring
    dsimp [overRate, R_tar]; linarith [le_max_right (1 : ℝ) (V - (c₃ / 2) *
      (1 + ∑ i : Fin (d + 1), rHid i ^ 2) - sphSaddleObj c₃ γ_sph +
      c₃ * ∑ i : Fin (d + 1), rHid i ^ 2 +
      (∑ i : Fin (d + 1), (αHid i / (2 * c₃)) * Real.log 2) + 1)]
  have hover_ev : ∀ᶠ n : ℕ in atTop,
      overRate (fun i ↦ (m n i.castSucc.succ : ℝ) / (n : ℝ)) < R_tar + ε / 4 :=
    (((continuous_const.add (continuous_finsetSum _ fun i _ ↦ by fun_prop : Continuous fun r :
        Fin (d + 1) → ℝ ↦ ∑ i : Fin (d + 1), (r i / (2 * c₃)) * Real.log 2)).tendsto αHid).comp
      (tendsto_pi_nhds.mpr hlim_hid)).eventually (gt_mem_nhds hover_lt)
  have hcell_ev : ∀ p : GridP, ∀ᶠ n : ℕ in atTop,
      cellRate (fun i ↦ (m n i.castSucc.succ : ℝ) / (n : ℝ))
        ((m n (Fin.last (d + 2)) : ℝ) / (n : ℝ)) p < R_tar + ε / 4 := fun p ↦ by
    have hlt_p : cellRate αHid αLast p < R_tar + ε / 4 := by
      have hcell_eq : cellRate αHid αLast p = (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) +
          (1 + ∑ i : Fin (d + 1), prevRadius rHid i) * (δ / 4) -
          plRdtKernelMulti mode αHid αLast c₃ rHid (fun i ↦ gridGamma δ (p.1 i)) (gridGamma δ p.2)
            (νMap p) (γMap p) := by
        dsimp [cellRate, γ_sph]; rw [plRdtKernelMulti_def, sphSaddleObj_def]
        simp_rw [sub_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [← Finset.sum_mul]; ring
      have hCδ : (1 + ∑ i : Fin (d + 1), prevRadius rHid i) * (δ / 4) = ε / 4 := by
        change Cprev * ((ε / Cprev) / 4) = ε / 4; field_simp [hCprev.ne']
      rw [hcell_eq, hCδ]; dsimp [R_tar, νMap, γMap] at *; linarith [hdualLe p]
    have hlin : Continuous (fun q : (Fin (d + 1) → ℝ) × ℝ ↦
        -(-γ_sph + (∑ i : Fin (d + 1), (gridGamma δ (p.1 i) * prevRadius rHid i -
            prevRadius rHid i * (δ / 4) - γMap p i * rHid i ^ 2 / prevRadius rHid i)) +
          (gridGamma δ p.2 - δ / 4 - νMap p * (2 * (mode.threshold 1 : ℝ) - q.2))) -
        (1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph))) := by fun_prop
    have hsum : Continuous (fun q : (Fin (d + 1) → ℝ) × ℝ ↦ ∑ i : Fin (d + 1), (q.1 i / c₃) *
        Real.log (fq1Lift (c₃ * prevRadius rHid i) (gridGamma δ (p.1 i)) (γMap p i))) :=
      continuous_finsetSum _ fun i _ ↦ by fun_prop
    have hcont : Continuous (fun q : (Fin (d + 1) → ℝ) × ℝ ↦ cellRate q.1 q.2 p) :=
      (hlin.add hsum).add (by fun_prop)
    exact ((hcont.tendsto (αHid, αLast)).comp
      ((tendsto_pi_nhds.mpr hlim_hid).prodMk_nhds hlim_last)).eventually (gt_mem_nhds hlt_p)
  have hcard_ev : ∀ᶠ n : ℕ in atTop,
      Real.log ((1 + Fintype.card GridP : ℕ) : ℝ) / (c₃ * (n : ℝ)) ≤ ε / 4 :=
    ((tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop hc₃ tendsto_natCast_atTop_atTop)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).mono fun _ h ↦ h.le
  filter_upwards [Ici_mem_atTop 1, eventually_dimsMulti_pos hα hprop, hover_ev,
    (Filter.eventually_all.mpr hcell_ev), hcard_ev] with n hn1 hdims hover hcells hcard
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have : ∀ j : Fin (d + 3), NeZero (m n j) := fun j ↦ ⟨(hdims j).ne'⟩
  have h1mp : 0 < 1 - c₃ / (2 * γ_sph) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  let μn := gaussianDualMultiMeasure (m n)
  obtain ⟨hint_over, hval_over⟩ := integral_exp_liftedOverflowLowerBoundMulti_eq (dims := m n)
    (rHid := rHid) (M := M) hc₃ hγ_sph
  have hcell_pair := fun p : GridP ↦ integral_exp_liftedCellLowerBoundMulti_eq mode (dims := m n)
    (δ := δ) hc₃ hr (fun i ↦ gridGamma_pos hδ (p.1 i)) (gridGamma_pos hδ p.2) hγ_sph
    (hdualValid p)
  let cellFn (p : GridP) (G : GaussianDualMulti (m n)) : ℝ :=
    Real.exp (-c₃ * √(m n 0 : ℝ) * liftedCellLowerBoundMulti mode rHid
      (fun i ↦ gridGamma δ (p.1 i)) (gridGamma δ p.2) γ_sph (νMap p) (γMap p) δ G)
  let overFn (G : GaussianDualMulti (m n)) : ℝ :=
    Real.exp (-c₃ * √(m n 0 : ℝ) * liftedOverflowLowerBoundMulti c₃ rHid γ_sph M G)
  let targetFn (G : GaussianDualMulti (m n)) : ℝ :=
    Real.exp (-c₃ * √(m n 0 : ℝ) * fRdLiftedMultiAtRBall mode R (m n) G
      (fun i ↦ rHid i * √(m n 0 : ℝ) ^ (i.val + 1)))
  have hdom_int : Integrable (fun G ↦ overFn G + ∑ p : GridP, cellFn p G) μn :=
    hint_over.add (integrable_finsetSum _ fun p _ ↦ (hcell_pair p).1)
  have hp_le : ∀ G, targetFn G ≤ overFn G + ∑ p : GridP, cellFn p G := fun G ↦
    exp_neg_fRdLiftedMultiAtRBall_le_sum mode hc₃ hr hrR hR_last hγ_pos hδ hM0 hMi νMap γMap
      (fun p ↦ ((isValidPlDualMulti_iff _ _ _ _ _ _).mp (hdualValid p)).1)
      (fun p i ↦ (((isValidPlDualMulti_iff _ _ _ _ _ _).mp (hdualValid p)).2.1 i).1) G
  obtain ⟨htarget_int, htarget_pos⟩ := integrable_exp_neg_fRdLiftedMultiAtRBall mode hR_last
    (c₃ := c₃) (fun i ↦ (hr i).le) hrR (m n)
  have hint_le : ∫ G, targetFn G ∂μn ≤
      (∫ G, overFn G ∂μn) + ∑ p : GridP, ∫ G, cellFn p G ∂μn :=
    (integral_mono htarget_int hdom_int hp_le).trans_eq (by
      rw [integral_add (f := overFn) hint_over
          (integrable_finsetSum _ fun p _ ↦ (hcell_pair p).1),
        integral_finsetSum _ fun p _ ↦ (hcell_pair p).1])
  let B_exp := Real.exp (c₃ * (n : ℝ) * (R_tar + ε / 4))
  have hp1 : 0 < (1 - c₃ / (2 * γ_sph)) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1mp _
  have hover_bound : ∫ G, overFn G ∂μn ≤ B_exp := by
    change ∫ G, _ ∂(gaussianDualMultiMeasure (m n)) ≤ _; rw [hval_over, hm₀ n]
    have hp2 : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos two_pos _
    refine (Real.log_le_iff_le_exp (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hp1 n))
      (Finset.prod_pos fun i _ ↦ pow_pos hp2 _))).mp ?_
    rw [log_exp_mul_pow_prod hp1 (fun _ ↦ hp2), Real.log_rpow h1mp, Real.log_rpow two_pos]
    have hlog_eq : -c₃ * (n : ℝ) * (-γ_sph + (M - c₃ * ∑ i : Fin (d + 1), rHid i ^ 2)) +
        (n : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - c₃ / (2 * γ_sph))) +
        ∑ i : Fin (d + 1), (m n i.castSucc.succ : ℝ) * ((1 / 2 : ℝ) * Real.log 2) =
        c₃ * (n : ℝ) * overRate (fun i ↦ (m n i.castSucc.succ : ℝ) / (n : ℝ)) := by
      dsimp [overRate]
      rw [show (n : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - c₃ / (2 * γ_sph))) =
          c₃ * (n : ℝ) * (-(1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph))) by
        field_simp [hc₃.ne'],
        show (∑ i : Fin (d + 1), (m n i.castSucc.succ : ℝ) * ((1 / 2 : ℝ) * Real.log 2)) =
          c₃ * (n : ℝ) * ∑ i : Fin (d + 1),
            (((m n i.castSucc.succ : ℝ) / (n : ℝ)) / (2 * c₃)) * Real.log 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            field_simp [hc₃.ne', hn_pos.ne']]
      ring
    rw [hlog_eq]; exact mul_le_mul_of_nonneg_left hover.le (by positivity)
  have hcell_bound : ∀ p : GridP, ∫ G, cellFn p G ∂μn ≤ B_exp := fun p ↦ by
    change ∫ G, _ ∂(gaussianDualMultiMeasure (m n)) ≤ _; rw [(hcell_pair p).2, hm₀ n]
    obtain ⟨_, hHid_p, hs2_p⟩ := (isValidPlDualMulti_iff _ _ _ _ _ _).mp (hdualValid p)
    have hfq1_pos : ∀ i : Fin (d + 1),
        0 < fq1Lift (c₃ * prevRadius rHid i) (gridGamma δ (p.1 i)) ((dualPair p).2 i) := fun i ↦
      fq1Lift_pos (mul_pos hc₃ (prevRadius_pos_of_pos hr i)) (gridGamma_pos hδ (p.1 i))
        (hHid_p i).1 (hHid_p i).2.1 (hHid_p i).2.2
    have hfq2_pos := fq2Lift_pos (c₃ := c₃) (r := rHid (Fin.last d)) (gbar2 := gridGamma δ p.2)
      (ν₁ := 4 * gridGamma δ p.2 * (dualPair p).1 / rHid (Fin.last d) ^ 2)
      (by have := gridGamma_pos hδ p.2; positivity) hs2_p
    refine (Real.log_le_iff_le_exp (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hp1 n))
      (Finset.prod_pos fun i _ ↦ pow_pos (hfq1_pos i) _)) (pow_pos hfq2_pos _))).mp ?_
    rw [Real.log_mul (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hp1 n))
        (Finset.prod_pos fun i _ ↦ pow_pos (hfq1_pos i) _)).ne' (pow_pos hfq2_pos _).ne',
      log_exp_mul_pow_prod hp1 hfq1_pos, Real.log_pow, Real.log_rpow h1mp]
    have hlog_eq : -c₃ * (n : ℝ) * (-γ_sph +
          (∑ i : Fin (d + 1), (gridGamma δ (p.1 i) * prevRadius rHid i -
            prevRadius rHid i * (δ / 4) - (dualPair p).2 i * rHid i ^ 2 / prevRadius rHid i)) +
          (gridGamma δ p.2 - δ / 4 - (dualPair p).1 * (2 * (mode.threshold 1 : ℝ) -
            (m n (Fin.last (d + 2)) : ℝ) / (n : ℝ)))) +
        (n : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - c₃ / (2 * γ_sph))) +
        (∑ i : Fin (d + 1), (m n i.castSucc.succ : ℝ) *
          Real.log (fq1Lift (c₃ * prevRadius rHid i) (gridGamma δ (p.1 i)) ((dualPair p).2 i))) +
        (m n (Fin.last (d + 2)) : ℝ) * Real.log (fq2Lift c₃ (rHid (Fin.last d)) (gridGamma δ p.2)
          (4 * gridGamma δ p.2 * (dualPair p).1 / rHid (Fin.last d) ^ 2)) =
        c₃ * (n : ℝ) * cellRate (fun i ↦ (m n i.castSucc.succ : ℝ) / (n : ℝ))
          ((m n (Fin.last (d + 2)) : ℝ) / (n : ℝ)) p := by
      have h1 : (n : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - c₃ / (2 * γ_sph))) =
          c₃ * (n : ℝ) * (-(1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph))) := by
        field_simp [hc₃.ne']
      have h2 : (m n (Fin.last (d + 2)) : ℝ) * Real.log (fq2Lift c₃ (rHid (Fin.last d))
          (gridGamma δ p.2) (4 * gridGamma δ p.2 * (dualPair p).1 / rHid (Fin.last d) ^ 2)) =
          c₃ * (n : ℝ) * (((m n (Fin.last (d + 2)) : ℝ) / (n : ℝ) / c₃) * Real.log (fq2Lift c₃
            (rHid (Fin.last d)) (gridGamma δ p.2)
            (4 * gridGamma δ p.2 * (dualPair p).1 / rHid (Fin.last d) ^ 2))) := by
        field_simp [hc₃.ne', hn_pos.ne']
      have h3 : (∑ i : Fin (d + 1), (m n i.castSucc.succ : ℝ) * Real.log (fq1Lift
          (c₃ * prevRadius rHid i) (gridGamma δ (p.1 i)) ((dualPair p).2 i))) =
          c₃ * (n : ℝ) * ∑ i : Fin (d + 1), (((m n i.castSucc.succ : ℝ) / (n : ℝ)) / c₃) *
            Real.log (fq1Lift (c₃ * prevRadius rHid i) (gridGamma δ (p.1 i))
              ((dualPair p).2 i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hc₃.ne', hn_pos.ne']
      rw [h1, h2, h3]; dsimp [cellRate, νMap, γMap]; ring
    rw [hlog_eq]; exact mul_le_mul_of_nonneg_left (hcells p).le (by positivity)
  have hsum_le : ∫ G, targetFn G ∂μn ≤ ((1 + Fintype.card GridP : ℕ) : ℝ) * B_exp := by
    linarith [(Finset.sum_le_sum fun p _ ↦ hcell_bound p).trans_eq (by simp :
        (∑ _ : GridP, B_exp) = (Fintype.card GridP : ℕ) * B_exp),
      show ((1 + Fintype.card GridP : ℕ) : ℝ) * B_exp =
        B_exp + (Fintype.card GridP : ℕ) * B_exp by push_cast; ring]
  have hlog_le : (c₃ * (n : ℝ))⁻¹ * Real.log (∫ G, targetFn G ∂μn) ≤ R_tar + ε / 2 := by
    have h1 := Real.log_le_log htarget_pos hsum_le
    rw [Real.log_mul (by positivity : ((1 + Fintype.card GridP : ℕ) : ℝ) ≠ 0)
      (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_pos hc₃ hn_pos).le),
      show (c₃ * (n : ℝ))⁻¹ *
          (Real.log ((1 + Fintype.card GridP : ℕ) : ℝ) + c₃ * (n : ℝ) * (R_tar + ε / 4)) =
        Real.log ((1 + Fintype.card GridP : ℕ) : ℝ) / (c₃ * (n : ℝ)) + (R_tar + ε / 4) by
          field_simp [hc₃.ne', hn_pos.ne']]
  rw [liftedDualPotMulti_def, show (∫ G, Real.exp (-c₃ * √(n : ℝ) * fRdLiftedMultiAtRBall mode R
      (m n) G (fun i ↦ rHid i * √(n : ℝ) ^ (i.val + 1))) ∂(gaussianDualMultiMeasure (m n))) =
      ∫ G, targetFn G ∂μn by dsimp [targetFn, μn]; rw [hm₀ n]]
  dsimp [R_tar] at hlog_le; linarith

/-- Unconditional uniform lower bound on `plRdtKernelMulti` along
`(ν, γHid i) = (0, (c₃ * prevRadius rHid i) / 2)`, independent of `rHid`, `gbarHid`, and
`gbarLast`. -/
theorem lower_bound_plRdtKernelMulti_zero_half (mode : InjectivityMode) {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} {αLast c₃ : ℝ} {rHid gbarHid : Fin (d + 1) → ℝ} {gbarLast : ℝ}
    (hαHid : ∀ i, 0 < αHid i) (hc₃ : 0 < c₃) (hr : ∀ i, 0 < rHid i) (hgbar : ∀ i, 0 < gbarHid i)
    (hgbarLast : 0 < gbarLast) :
    c₃ / 2 - ∑ i : Fin (d + 1), ((αHid i / c₃) * Real.log 2 +
        (αHid i / (2 * c₃)) * (Real.log (max 1 (αHid i)) + (max 1 (αHid i))⁻¹ - 1)) +
        sphSaddleObj c₃ (gammaSphHat c₃) ≤
      plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast 0
        (fun i ↦ (c₃ * prevRadius rHid i) / 2) := by
  have hval := isValidPlDualMulti_zero_half hc₃ hr hgbar hgbarLast
  obtain ⟨_, _, hs2⟩ := (isValidPlDualMulti_iff _ _ _ _ _ _).mp hval
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    neg_mul_log_fq1Lift_half_ge (hαHid i) hc₃ (hgbar i) (prevRadius_pos_of_pos hr i)
  rw [plRdtKernelMulti_def, show 4 * gbarLast * 0 / rHid (Fin.last d) ^ 2 = 0 by ring,
    fq2Lift_zero_eq_one hs2, Real.log_one, mul_zero, sub_zero, zero_mul, sub_zero]
  have hcancel : (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) -
      ∑ i : Fin (d + 1), ((c₃ * prevRadius rHid i) / 2) * rHid i ^ 2 / prevRadius rHid i =
      c₃ / 2 := by
    rw [show (∑ i : Fin (d + 1), ((c₃ * prevRadius rHid i) / 2) * rHid i ^ 2 /
        prevRadius rHid i) = (c₃ / 2) * ∑ i : Fin (d + 1), rHid i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        field_simp [(prevRadius_pos_of_pos hr i).ne']]; ring
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib] at hsum_le
  simp_rw [sub_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_le ⊢
  linarith [hgbarLast]

private lemma bddBelow_of_zero_lt_sInf {S : Set ℝ} (hpos : 0 < sInf S) : BddBelow S := by
  by_contra hnb
  have h0 : sInf S = 0 := Real.sInf_of_not_bddBelow hnb
  linarith

private lemma bddAbove_plRdtKernelMulti_set (mode : InjectivityMode) {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} {αLast c₃ : ℝ} {rHid gbarHid : Fin (d + 1) → ℝ} {gbarLast : ℝ}
    (hαHid : ∀ i, 0 < αHid i) (hc₃ : 0 < c₃) (hr : ∀ i, 0 < rHid i)
    (hgbar : ∀ i, 0 < gbarHid i) (hgbarLast : 0 < gbarLast) :
    BddAbove {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
      IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
      w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid} := by
  let C₁ : ℝ := (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) +
    (∑ i : Fin (d + 1), (gbarHid i * prevRadius rHid i -
      (αHid i / c₃) *
        Real.log ((1 + c₃ * prevRadius rHid i / (2 * gbarHid i)) ^ (-(1 / 2 : ℝ))) +
      rHid i ^ 2 / (4 * gbarHid i * prevRadius rHid i))) +
    gbarLast + max ((αLast / c₃) * Real.log 2) 0 + sphSaddleObj c₃ (gammaSphHat c₃)
  refine ⟨C₁, ?_⟩
  rintro w ⟨ν, γHid, hvalid, rfl⟩
  obtain ⟨hν, hHid, _⟩ := (isValidPlDualMulti_iff _ _ _ _ _ _).mp hvalid
  have hsum : ∑ i : Fin (d + 1), (gbarHid i * prevRadius rHid i -
      (αHid i / c₃) * Real.log (fq1Lift (c₃ * prevRadius rHid i) (gbarHid i) (γHid i)) -
      γHid i * rHid i ^ 2 / prevRadius rHid i) ≤
      ∑ i : Fin (d + 1), (gbarHid i * prevRadius rHid i -
        (αHid i / c₃) *
          Real.log ((1 + c₃ * prevRadius rHid i / (2 * gbarHid i)) ^ (-(1 / 2 : ℝ))) +
        rHid i ^ 2 / (4 * gbarHid i * prevRadius rHid i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hden_i, hb_i, hquad_i⟩ := hHid i
    have hpr_pos : 0 < prevRadius rHid i := prevRadius_pos_of_pos hr i
    have hg_i : 0 < gbarHid i := hgbar i
    have hlog_i :
        -((αHid i / c₃) * Real.log (fq1Lift (c₃ * prevRadius rHid i) (gbarHid i) (γHid i))) ≤
        -((αHid i / c₃) *
          Real.log ((1 + c₃ * prevRadius rHid i / (2 * gbarHid i)) ^ (-(1 / 2 : ℝ)))) := by
      have hm := mul_le_mul_of_nonneg_left
        (Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _)
          (fq1Lift_ge_inv_sqrt (mul_pos hc₃ hpr_pos) hg_i hden_i hb_i hquad_i))
        (div_nonneg (hαHid i).le hc₃.le)
      linarith
    have hgam_i : -(γHid i * rHid i ^ 2 / prevRadius rHid i) ≤
        rHid i ^ 2 / (4 * gbarHid i * prevRadius rHid i) := by
      have hpos : 0 < (1 + 4 * γHid i * gbarHid i) / (4 * gbarHid i) :=
        div_pos hden_i (by positivity)
      have heq : (1 + 4 * γHid i * gbarHid i) / (4 * gbarHid i) =
          1 / (4 * gbarHid i) + γHid i := by field_simp [hg_i.ne']
      have h1 : -γHid i ≤ 1 / (4 * gbarHid i) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg (rHid i)) hpr_pos.le)
      linarith [show -(γHid i * rHid i ^ 2 / prevRadius rHid i) =
          -γHid i * (rHid i ^ 2 / prevRadius rHid i) by ring,
        show rHid i ^ 2 / (4 * gbarHid i * prevRadius rHid i) =
          (1 / (4 * gbarHid i)) * (rHid i ^ 2 / prevRadius rHid i) by ring]
    linarith
  have hν_term := plRdtNuTerm_le mode (α₂ := αLast) hc₃ (hr (Fin.last d)) hgbarLast hν
  rw [plRdtKernelMulti_def]; dsimp [C₁]; linarith

/-- Monotonicity `plRdtObjectiveMultiAtC3 ≤ plRdtObjectiveMultiBallAtC3` for all positive `αHid`,
`c₃`, and `R` (no boundedness assumption on the inner supremum). -/
theorem plRdtObjectiveMultiAtC3_le_plRdtObjectiveMultiBallAtC3 (mode : InjectivityMode) {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} {αLast c₃ : ℝ} {R : Fin (d + 2) → ℝ}
    (hαHid : ∀ i, 0 < αHid i) (hc₃ : 0 < c₃) (hR : ∀ i : Fin (d + 1), 0 < R i.castSucc) :
    plRdtObjectiveMultiAtC3 mode αHid αLast c₃ ≤
      plRdtObjectiveMultiBallAtC3 mode αHid αLast c₃ R := by
  let S_full : Set ℝ := {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
    (∀ i, 0 < rHid i) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
    val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
      IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
      w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}}
  let L₀ : ℝ := c₃ / 2 - ∑ i : Fin (d + 1), ((αHid i / c₃) * Real.log 2 +
    (αHid i / (2 * c₃)) * (Real.log (max 1 (αHid i)) + (max 1 (αHid i))⁻¹ - 1)) +
    sphSaddleObj c₃ (gammaSphHat c₃)
  have hS_bdd : BddBelow S_full := by
    refine ⟨L₀, ?_⟩
    rintro val ⟨rHid, gbarHid, gbarLast, hr, hg, hgL, rfl⟩
    exact (lower_bound_plRdtKernelMulti_zero_half mode hαHid hc₃ hr hg hgL).trans
      (le_csSup (bddAbove_plRdtKernelMulti_set mode hαHid hc₃ hr hg hgL)
        ⟨0, _, isValidPlDualMulti_zero_half hc₃ hr hg hgL, rfl⟩)
  have hne : {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
      (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
      val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
        IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
        w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}}.Nonempty :=
    ⟨_, fun i ↦ R i.castSucc, fun _ ↦ 1, 1, fun i ↦ ⟨hR i, le_rfl⟩, fun _ ↦ one_pos, one_pos, rfl⟩
  rw [plRdtObjectiveMultiAtC3_def, plRdtObjectiveMultiBallAtC3_def]
  exact csInf_le_csInf hS_bdd hne fun val ⟨rHid, gHid, gL, hr, hg, hgL, hv⟩ ↦
    ⟨rHid, gHid, gL, fun i ↦ (hr i).1, hg, hgL, hv⟩

/-- **Unconditional Multi-Layer Lifted Saddle-Point Injectivity Theorem (Ball-Bounded `c₃`):** if
`0 < plRdtObjectiveMultiBallAtC3 mode αHid αLast c₃ R` (with zero convergence or inner-supremum
boundedness assumptions) and the `(d + 1)`-layer prefix is typically injective in `mode`, then the
`(d + 2)`-layer Gaussian ReLU network is typically injective in `mode`. -/
theorem isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMultiBallAtC3_pos
    (mode : InjectivityMode) {d : ℕ} {αHid : Fin (d + 1) → ℝ} {αLast c₃ : ℝ} {R : Fin (d + 2) → ℝ}
    (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast) (hc₃ : 0 < c₃)
    (hR0 : 2 * (√(αHid 0) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1), 2 * R i.castSucc *
      (√((Fin.snoc (Fin.cons (1 : ℝ) αHid : Fin (d + 2) → ℝ) αLast : Fin (d + 3) → ℝ)
          i.succ.succ) +
        √((Fin.snoc (Fin.cons (1 : ℝ) αHid : Fin (d + 2) → ℝ) αLast : Fin (d + 3) → ℝ)
          i.succ.castSucc)) < R i.succ)
    {m : ℕ → Fin (d + 3) → ℕ}
    (hprop : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αHid) αLast))
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hpos : 0 < plRdtObjectiveMultiBallAtC3 mode αHid αLast c₃ R) :
    IsTypicallyInjectiveByMode mode m := by
  let α : Fin (d + 3) → ℝ := Fin.snoc (Fin.cons 1 αHid) αLast
  have hα : ∀ j : Fin (d + 3), 0 < α j := fun j ↦ Fin.lastCases (by simpa [α] using hαLast)
    (fun k ↦ by simpa [α] using Fin.cases zero_lt_one hαHid k) j
  have hα1 : α 1 = αHid 0 := by
    have h1 : (1 : Fin (d + 3)) = (0 : Fin (d + 1)).succ.castSucc := rfl
    dsimp [α]; rw [h1, Fin.snoc_castSucc, Fin.cons_succ]
  have hR0' : 2 * (√(α 1) + 1) < R 0 := by rwa [hα1]
  have hR_pos : ∀ j : Fin (d + 2), 0 < R j := fun j ↦ Fin.induction
    (by nlinarith [Real.sqrt_nonneg (α 1)])
    (fun i _ ↦ by
      have := add_nonneg (Real.sqrt_nonneg (α i.succ.succ)) (Real.sqrt_nonneg (α i.succ.castSucc))
      nlinarith [hRsucc i]) j
  let φ := plRdtObjectiveMultiBallAtC3 mode αHid αLast c₃ R
  let S : Set ℝ := {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
    (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
    val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
      IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
      w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}}
  have hS_bdd : BddBelow S :=
    bddBelow_of_zero_lt_sInf (show (0 : ℝ) < sInf S by rwa [← plRdtObjectiveMultiBallAtC3_def])
  refine isTypicallyInjectiveByMode_multi_of_liftedDualPotMulti_pos mode hα hR0' hRsucc hc₃ hpos
    hprop hPrev fun rHid hr ↦ ?_
  have hV_ev := eventually_ge_sub_liftedDualPotMulti mode hprop hαHid hαLast hc₃
    (fun i ↦ (hr i).1) (fun i ↦ (hr i).2) (hR_pos (Fin.last (d + 1))).le
    (V := 7 * φ / 8) (ε := φ / 8) (fun gbarHid gbarLast hgbar hgbarLast ↦ by
      let W : Set ℝ := {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
        IsValidPlDualMulti c₃ rHid gbarHid gbarLast ν γHid ∧
        w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}
      have hinf_le : φ ≤ sSup W := by
        dsimp [φ]; rw [plRdtObjectiveMultiBallAtC3_def]
        exact csInf_le hS_bdd ⟨rHid, gbarHid, gbarLast, hr, hgbar, hgbarLast, rfl⟩
      have hW_ne : W.Nonempty :=
        ⟨_, 0, _, isValidPlDualMulti_zero_half hc₃ (fun i ↦ (hr i).1) hgbar hgbarLast, rfl⟩
      obtain ⟨w, ⟨ν, γHid, hvalid, rfl⟩, hw⟩ :=
        exists_lt_of_lt_csSup hW_ne (by linarith : 7 * φ / 8 < sSup W)
      exact ⟨ν, γHid, hvalid, hw.le⟩) (by positivity)
  exact hV_ev.mono fun n h ↦ by linarith

/-- **Unconditional Multi-Layer Lifted Saddle-Point Injectivity Theorem (Fixed `c₃ > 0`):** if
`0 < plRdtObjectiveMultiAtC3 mode αHid αLast c₃` and the `(d + 1)`-layer prefix is typically
injective in `mode`, then the `(d + 2)`-layer Gaussian ReLU network is typically injective in
`mode`. -/
theorem isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMultiAtC3_pos (mode : InjectivityMode)
    {d : ℕ} {αHid : Fin (d + 1) → ℝ} {αLast c₃ : ℝ}
    (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast) (hc₃ : 0 < c₃)
    {m : ℕ → Fin (d + 3) → ℕ}
    (hprop : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αHid) αLast))
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hpos : 0 < plRdtObjectiveMultiAtC3 mode αHid αLast c₃) :
    IsTypicallyInjectiveByMode mode m := by
  let α : Fin (d + 3) → ℝ := Fin.snoc (Fin.cons 1 αHid) αLast
  let R := defaultBallRadii α
  have hα0 : α 0 = 1 := ((isProportionalRegime_iff m α).mp hprop).2.1
  have hα1 : α 1 = αHid 0 := by
    have h1 : (1 : Fin (d + 3)) = (0 : Fin (d + 1)).succ.castSucc := rfl
    dsimp [α]; rw [h1, Fin.snoc_castSucc, Fin.cons_succ]
  have hR0 : 2 * (√(αHid 0) + 1) < R 0 := by
    dsimp only [R]; rw [defaultBallRadii_zero, hα0, Real.sqrt_one, ← hα1]; linarith
  have hRsucc : ∀ i : Fin (d + 1), 2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) <
      R i.succ := fun i ↦ by dsimp only [R]; rw [defaultBallRadii_succ]; linarith
  exact isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMultiBallAtC3_pos mode hαHid hαLast hc₃
    hR0 hRsucc hprop hPrev (lt_of_lt_of_le hpos
      (plRdtObjectiveMultiAtC3_le_plRdtObjectiveMultiBallAtC3 mode hαHid hc₃ fun i ↦
        defaultBallRadii_pos α i.castSucc))

/-- **Unconditional Multi-Layer Lifted Saddle-Point Injectivity Theorem
(`(eq:pl3layhrd18)`–`(eq:pl3layhrd20)`):** if `0 < plRdtObjectiveMulti mode αHid αLast` (with zero
external convergence or inner-supremum boundedness assumptions) and the `(d + 1)`-layer prefix is
typically injective in `mode`, then the `(d + 2)`-layer Gaussian ReLU network is typically
injective in `mode`. -/
theorem isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMulti_pos (mode : InjectivityMode)
    {d : ℕ} {αHid : Fin (d + 1) → ℝ} {αLast : ℝ}
    (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast)
    {m : ℕ → Fin (d + 3) → ℕ}
    (hprop : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αHid) αLast))
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hpos : 0 < plRdtObjectiveMulti mode αHid αLast) :
    IsTypicallyInjectiveByMode mode m := by
  let V : Set ℝ := {v : ℝ | ∃ c₃ : ℝ, 0 < c₃ ∧ v = plRdtObjectiveMultiAtC3 mode αHid αLast c₃}
  have hV_ne : V.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : plRdtObjectiveMulti mode αHid αLast = 0 := by
      rw [plRdtObjectiveMulti_eq_sSup_atC3]; change sSup V = 0; rw [hemp]; exact Real.sSup_empty
    linarith
  obtain ⟨v, ⟨c₃, hc₃, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hV_ne
    (show (0 : ℝ) < sSup V by rwa [← plRdtObjectiveMulti_eq_sSup_atC3])
  exact isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMultiAtC3_pos mode hαHid hαLast hc₃
    hprop hPrev hv

end

end Papers.arxiv_2412_19677
