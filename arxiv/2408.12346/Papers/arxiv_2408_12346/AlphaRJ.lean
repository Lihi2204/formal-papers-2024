module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Baldi, Esther Anna Corsi, Hykel
   Hosni, "A logical framework for data-driven reasoning", arXiv:2408.12346,
   https://arxiv.org/abs/2408.12346. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12346.LikelihoodRJ

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Alpha-RJ Consequence and Structural Comparison (`arXiv:2408.12346v1`, Section 3.3 & Section 5)

Propositional closure operators `IsFormulaClosureOp` and `IsTCompatibleClosureOp`, p-value
rejection degrees `alphaSingleReject` and `alphaReject`, $\alpha\mathrm{RJ}$-consequence
`arjConseq`, errata witnesses and repaired degree-of-rejection theorems for Lemma `genincl`,
the NHST significance-testing asymmetry, structural rules for `prjConseq` and `arjConseq` from
Table `tab:summary`, and the counterexample showing that neither $(\mathrm{AND})_l$ nor
$(\mathrm{AND})_l^{\mathrm{con}}$ holds for `arjConseq`, formalized under standard Lean axioms
from Section 3.3 and Section 5 of Paolo Baldi, Esther Anna Corsi, and Hykel Hosni, *A logical
framework for data-driven reasoning* (`arXiv:2408.12346v1`, <https://arxiv.org/abs/2408.12346>).

## Main declarations

* `Papers.«arxiv-2408.12346».IsFormulaClosureOp`,
  `Papers.«arxiv-2408.12346».id_isFormulaClosureOp`,
  `Papers.«arxiv-2408.12346».IsTCompatibleClosureOp`,
  `Papers.«arxiv-2408.12346».id_isTCompatibleClosureOp`.
* `Papers.«arxiv-2408.12346».alphaSingleReject`, `Papers.«arxiv-2408.12346».alphaReject`,
  `Papers.«arxiv-2408.12346».arjConseq`.
* `Papers.«arxiv-2408.12346».exists_alphaReject_closureOp_not_antitone`,
  `Papers.«arxiv-2408.12346».exists_alphaReject_closureOp_not_pos_of_entails_neg`,
  `Papers.«arxiv-2408.12346».exists_alphaReject_zero_prob_not_zero_of_entails`,
  `Papers.«arxiv-2408.12346».alphaReject_isAdditiveDegreeOfRejection`,
  `Papers.«arxiv-2408.12346».alphaReject_isDegreeOfRejection`,
  `Papers.«arxiv-2408.12346».alphaReject_id_isAdditiveDegreeOfRejection`.
* `Papers.«arxiv-2408.12346».nhst_arj_neg_iff_pvalue_le`,
  `Papers.«arxiv-2408.12346».nhst_retain_asymmetry`.
* `Papers.«arxiv-2408.12346».arj_rwe`, `Papers.«arxiv-2408.12346».arj_and`,
  `Papers.«arxiv-2408.12346».arj_lle`, `Papers.«arxiv-2408.12346».arj_lle_of_compatible`,
  `Papers.«arxiv-2408.12346».arj_lle_id`, `Papers.«arxiv-2408.12346».arj_rmo`,
  `Papers.«arxiv-2408.12346».arj_cut`, `Papers.«arxiv-2408.12346».arj_cmo`,
  `Papers.«arxiv-2408.12346».arj_ref`, `Papers.«arxiv-2408.12346».prj_rmo`,
  `Papers.«arxiv-2408.12346».prj_cut`, `Papers.«arxiv-2408.12346».prj_cmo`,
  `Papers.«arxiv-2408.12346».prj_ref`.
* `Papers.«arxiv-2408.12346».arj_not_and_left_and_and_left_con`.

## Source correspondence

* `main.tex` (`\label{sec:p-value}`, `\eqref{eq:t}`,
  `\label{def:degarj}`, `\label{def:arj}`): `IsFormulaClosureOp`, `alphaSingleReject`,
  `alphaReject`, `arjConseq`.
* `main.tex` (`\label{genincl}`):
  `exists_alphaReject_closureOp_not_antitone`,
  `exists_alphaReject_closureOp_not_pos_of_entails_neg`,
  `exists_alphaReject_zero_prob_not_zero_of_entails`,
  `alphaReject_isAdditiveDegreeOfRejection`, `alphaReject_isDegreeOfRejection`.
* `main.tex` (Section 3.3 NHST example, `\label{tab:summary}`):
  `nhst_arj_neg_iff_pvalue_le`, `nhst_retain_asymmetry`, `arj_rwe`, `arj_and`, `arj_lle`,
  `arj_lle_of_compatible`, `arj_lle_id`, `arj_rmo`, `arj_cut`, `arj_cmo`, `arj_ref`, `prj_rmo`,
  `prj_cut`, `prj_cmo`, `prj_ref`.
* `main.tex` (`\Fourthprop` / Appendix):
  `arj_not_and_left_and_and_left_con`.
-/

public section

namespace Papers.arxiv_2408_12346

open scoped ENNReal

universe u

section ClosureOperators

variable {α : Type u}

/-- Propositional closure operator $t : \mathrm{Fm} \to \mathrm{Fm}$ satisfying extensiveness,
monotonicity, and idempotence under classical semantic entailment. -/
class IsFormulaClosureOp (t : PropForm α → PropForm α) : Prop where
  /-- Extensiveness: $\delta \models t(\delta)$. -/
  extensive : ∀ δ, PropForm.SemanticEntails {δ} (t δ)
  /-- Monotonicity: if $\gamma \models \delta$ then $t(\gamma) \models t(\delta)$. -/
  mono : ∀ {γ δ}, PropForm.SemanticEntails {γ} δ → PropForm.SemanticEntails {t γ} (t δ)
  /-- Idempotence: $t(t(\delta)) \models t(\delta)$. -/
  idem : ∀ δ, PropForm.SemanticEntails {t (t δ)} (t δ)

/-- The identity map is a formula closure operator. -/
scoped instance id_isFormulaClosureOp : IsFormulaClosureOp (id : PropForm α → PropForm α) where
  extensive _ := PropForm.semanticEntails_iff.mpr fun _ hv ↦
    (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_singleton _)
  mono h := h
  idem _ := PropForm.semanticEntails_iff.mpr fun _ hv ↦
    (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_singleton _)

/-- Closure-operator laws modulo the hypothesis partition theory $T(\mathcal{H})$ on data
formulas in `InLang ↑𝒟`. -/
class IsTCompatibleClosureOp (ℋ 𝒟 : Finset α) (t : PropForm α → PropForm α) : Prop where
  /-- Extensiveness modulo $T(\mathcal{H})$: $T(\mathcal{H}), \delta \models t(\delta)$. -/
  extensive_mod : ∀ δ, PropForm.SemanticEntails {partitionTheory ℋ, δ} (t δ)
  /-- Monotonicity modulo $T(\mathcal{H})$ on `InLang ↑𝒟`. -/
  mono_mod : ∀ {γ δ}, InLang ↑𝒟 γ → InLang ↑𝒟 δ →
    PropForm.SemanticEntails {partitionTheory ℋ, γ} δ →
    PropForm.SemanticEntails {partitionTheory ℋ, t γ} (t δ)
  /-- Idempotence modulo $T(\mathcal{H})$: $T(\mathcal{H}), t(t(\delta)) \models t(\delta)$. -/
  idem_mod : ∀ δ, PropForm.SemanticEntails {partitionTheory ℋ, t (t δ)} (t δ)

/-- The identity map is a $T(\mathcal{H})$-compatible closure operator for any `ℋ` and `𝒟`. -/
scoped instance id_isTCompatibleClosureOp (ℋ 𝒟 : Finset α) :
    IsTCompatibleClosureOp ℋ 𝒟 (id : PropForm α → PropForm α) where
  extensive_mod δ := entails_mono_singleton (id_isFormulaClosureOp.extensive δ)
  mono_mod _ _ h := h
  idem_mod δ := entails_mono_singleton (id_isFormulaClosureOp.idem δ)

/-- Under a $T(\mathcal{H})$-compatible closure operator, conditioning on
$T(\mathcal{H}) \wedge H$ assigns equal probability to $t(t(\delta))$ and $t(\delta)$. -/
theorem condProb_closure_idem (P : PropForm α → ℝ) [IsProbFunc P] (ℋ 𝒟 : Finset α)
    (t : PropForm α → PropForm α) [ht : IsTCompatibleClosureOp ℋ 𝒟 t] {H : α}
    (hpos : 0 < P ((partitionTheory ℋ).and (.var H))) (δ : PropForm α) :
    condProb P (t (t δ)) ((partitionTheory ℋ).and (.var H)) =
      condProb P (t δ) ((partitionTheory ℋ).and (.var H)) := by
  refine condProb_eq_of_equiv P hpos ?_ ?_ <;>
    · rw [PropForm.semanticEntails_iff]; intro v hv
      have hvT := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert _ _)
      have hvt := (PropForm.satisfiesTheory_iff.mp hv) _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      simp only [PropForm.eval_and, Bool.and_eq_true] at hvT
      first
        | exact (PropForm.semanticEntails_iff.mp (ht.idem_mod δ)) v (satisfies_pair hvT.1 hvt)
        | exact (PropForm.semanticEntails_iff.mp (ht.extensive_mod (t δ))) v
            (satisfies_pair hvT.1 hvt)

end ClosureOperators

section AlphaRejectionDefs

variable {α : Type u}

/-- Single-datum p-value rejection degree $r^\alpha_\delta(H)$: `1 - p` if `p ≤ thresh H`, else
`0`, where `p = condProb P (t H δ) ((partitionTheory ℋ).and (.var H))`. -/
noncomputable def alphaSingleReject (P : PropForm α → ℝ)
    (t : α → PropForm α → PropForm α) (thresh : α → ℝ) (ℋ : Finset α)
    (δ : PropForm α) (H : α) : ℝ≥0∞ :=
  let p := condProb P (t H δ) ((partitionTheory ℋ).and (.var H))
  ENNReal.ofReal (if p ≤ thresh H then 1 - p else 0)

lemma alphaSingleReject_def (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (δ : PropForm α) (H : α) :
    alphaSingleReject P t thresh ℋ δ H =
      ENNReal.ofReal (if condProb P (t H δ) ((partitionTheory ℋ).and (.var H)) ≤ thresh H then
        1 - condProb P (t H δ) ((partitionTheory ℋ).and (.var H)) else 0) := by rfl

theorem alphaSingleReject_ne_top (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (δ : PropForm α) (H : α) :
    alphaSingleReject P t thresh ℋ δ H ≠ ⊤ := by
  rw [alphaSingleReject_def]; exact ENNReal.ofReal_ne_top

theorem alphaSingleReject_eq_of_le (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (δ : PropForm α) (H : α)
    (hle : condProb P (t H δ) ((partitionTheory ℋ).and (.var H)) ≤ thresh H) :
    alphaSingleReject P t thresh ℋ δ H =
      ENNReal.ofReal (1 - condProb P (t H δ) ((partitionTheory ℋ).and (.var H))) := by
  rw [alphaSingleReject_def]; simp only [hle, ↓reduceIte]

theorem alphaSingleReject_eq_zero_of_gt (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (δ : PropForm α) (H : α)
    (hgt : thresh H < condProb P (t H δ) ((partitionTheory ℋ).and (.var H))) :
    alphaSingleReject P t thresh ℋ δ H = 0 := by
  rw [alphaSingleReject_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt),
    ENNReal.ofReal_zero]

/-- Additive multiset p-value rejection degree
$r^\alpha_\Delta(H) = \sum_{\delta \in \Delta} r^\alpha_\delta(H)$. -/
noncomputable def alphaReject (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (Δ : Multiset (PropForm α)) (H : α) : ℝ≥0∞ :=
  (Δ.map fun δ ↦ alphaSingleReject P t thresh ℋ δ H).sum

lemma alphaReject_def (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (Δ : Multiset (PropForm α)) (H : α) :
    alphaReject P t thresh ℋ Δ H =
      (Δ.map fun δ ↦ alphaSingleReject P t thresh ℋ δ H).sum := by rfl

@[simp, grind =] theorem alphaReject_zero (P : PropForm α → ℝ)
    (t : α → PropForm α → PropForm α) (thresh : α → ℝ) (ℋ : Finset α) (H : α) :
    alphaReject P t thresh ℋ 0 H = 0 := by rw [alphaReject_def]; simp

@[simp, grind =] theorem alphaReject_singleton (P : PropForm α → ℝ)
    (t : α → PropForm α → PropForm α) (thresh : α → ℝ) (ℋ : Finset α)
    (δ : PropForm α) (H : α) :
    alphaReject P t thresh ℋ {δ} H = alphaSingleReject P t thresh ℋ δ H := by
  rw [alphaReject_def]; simp

@[simp, grind =] theorem alphaReject_cons (P : PropForm α → ℝ)
    (t : α → PropForm α → PropForm α) (thresh : α → ℝ) (ℋ : Finset α)
    (δ : PropForm α) (Δ : Multiset (PropForm α)) (H : α) :
    alphaReject P t thresh ℋ (δ ::ₘ Δ) H =
      alphaSingleReject P t thresh ℋ δ H + alphaReject P t thresh ℋ Δ H := by
  rw [alphaReject_def, alphaReject_def]; simp

theorem alphaReject_add (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (Δ₁ Δ₂ : Multiset (PropForm α)) (H : α) :
    alphaReject P t thresh ℋ (Δ₁ + Δ₂) H =
      alphaReject P t thresh ℋ Δ₁ H + alphaReject P t thresh ℋ Δ₂ H := by
  rw [alphaReject_def, alphaReject_def, alphaReject_def]; simp

/-- Every multiset p-value rejection degree is finite. -/
theorem alphaReject_ne_top (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (Δ : Multiset (PropForm α)) (H : α) :
    alphaReject P t thresh ℋ Δ H ≠ ⊤ := by
  induction Δ using Multiset.induction_on with
  | empty => simp
  | cons δ Δ ih =>
    rw [alphaReject_cons, ← lt_top_iff_ne_top]
    exact WithTop.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (alphaSingleReject_ne_top _ _ _ _ _ _),
      lt_top_iff_ne_top.mpr ih⟩

/-- Significance-threshold RJ-consequence relation $\Delta \mid\hspace{-2.4pt}\sim_{\alpha RJ}
\varphi$: blueprint RJ-consequence instantiated with `alphaReject P t thresh ℋ`. -/
def arjConseq (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (Δ : Multiset (PropForm α)) (φ : PropForm α) : Prop :=
  rjConseq ℋ (alphaReject P t thresh ℋ) Δ φ

lemma arjConseq_def (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α)
    (thresh : α → ℝ) (ℋ : Finset α) (Δ : Multiset (PropForm α)) (φ : PropForm α) :
    arjConseq P t thresh ℋ Δ φ = rjConseq ℋ (alphaReject P t thresh ℋ) Δ φ := by rfl

@[simp, grind =] theorem arjConseq_iff {P : PropForm α → ℝ}
    {t : α → PropForm α → PropForm α} {thresh : α → ℝ} {ℋ : Finset α}
    {Δ : Multiset (PropForm α)} {φ : PropForm α} :
    arjConseq P t thresh ℋ Δ φ ↔ rjConseq ℋ (alphaReject P t thresh ℋ) Δ φ := Iff.rfl

end AlphaRejectionDefs

section GenInclErrataAndRepaired

variable {α : Type u}

private lemma entails_empty_of_forall {φ : PropForm α} (h : ∀ v : α → Bool, φ.eval v = true) :
    PropForm.SemanticEntails ∅ φ :=
  PropForm.semanticEntails_iff.mpr fun v _ ↦ h v

private lemma entails_singleton_of_imp {φ ψ : PropForm α}
    (h : ∀ v : α → Bool, φ.eval v = true → ψ.eval v = true) :
    PropForm.SemanticEntails {φ} ψ :=
  PropForm.semanticEntails_iff.mpr fun v hv ↦
    h v ((PropForm.satisfiesTheory_iff.mp hv) φ (Set.mem_singleton _))

private lemma cond_and_entails_of_t_entails {ℋ : Finset α} {H : α} {φ ψ : PropForm α}
    (h : PropForm.SemanticEntails {partitionTheory ℋ, φ} ψ) :
    PropForm.SemanticEntails {(partitionTheory ℋ).and (.var H), φ} ψ := by
  rw [PropForm.semanticEntails_iff] at h ⊢; intro v hv
  have hvT := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert _ _)
  have hvφ := (PropForm.satisfiesTheory_iff.mp hv) _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [PropForm.eval_and, Bool.and_eq_true] at hvT
  exact h v (satisfies_pair hvT.1 hvφ)

private lemma cond_and_entails_of_hyp_entails {ℋ : Finset α} {H : α} {ψ : PropForm α}
    (h : PropForm.SemanticEntails {partitionTheory ℋ, .var H} ψ) :
    PropForm.SemanticEntails {(partitionTheory ℋ).and (.var H)} ψ := by
  rw [PropForm.semanticEntails_iff] at h ⊢; intro v hv
  have hvTH := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_singleton _)
  simp only [PropForm.eval_and, Bool.and_eq_true] at hvTH
  exact h v (satisfies_pair hvTH.1 hvTH.2)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma fin2_mem_01 {i : Fin 2} (hi : i ∈ ({0, 1} : Finset (Fin 2))) : i = 0 ∨ i = 1 := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

private lemma fin3_mem_01 {i : Fin 3} (hi : i ∈ ({0, 1} : Finset (Fin 3))) : i = 0 ∨ i = 1 := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

private lemma eval_partitionTheory_hypValuation {ℋ : Finset α} {H : α} (hH : H ∈ ℋ) :
    (partitionTheory ℋ).eval (hypValuation H) = true :=
  (PropForm.satisfiesTheory_iff.mp (satisfiesTheory_hypValuation hH)) _ (Set.mem_insert _ _)

private lemma valuationProb_two_isProbFunc (v₁ v₂ : α → Bool) :
    IsProbFunc (valuationProb [(v₁, (1 / 2 : ℝ)), (v₂, 1 / 2)]) :=
  valuationProb_isProbFunc
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num)
    (by simp; norm_num)

/-- Source erratum witness 1 for Lemma `genincl`: assuming only `IsFormulaClosureOp (t H)`
(without $T(\mathcal{H})$-monotonicity) allows Condition (1) (`antitone_mod`) of
`IsDegreeOfRejection` to fail, even when $P(T(\mathcal{H})) = 1$, hypotheses have positive
probability, and $\alpha_H \in [0, 1)$. -/
theorem exists_alphaReject_closureOp_not_antitone :
    ∃ (ℋ 𝒟 : Finset (Fin 3)) (P : PropForm (Fin 3) → ℝ)
      (t : Fin 3 → PropForm (Fin 3) → PropForm (Fin 3)) (thresh : Fin 3 → ℝ)
      (γ δ : PropForm (Fin 3)),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1, 2} ∧ IsProbFunc P ∧ P (partitionTheory ℋ) = 1 ∧
      (∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H))) ∧
      (∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1) ∧ (∀ H, IsFormulaClosureOp (t H)) ∧
      InLang ↑𝒟 γ ∧ InLang ↑𝒟 δ ∧ PropForm.SemanticEntails {partitionTheory ℋ, γ} δ ∧
      alphaReject P t thresh ℋ {γ} 1 < alphaReject P t thresh ℋ {δ} 1 ∧
      ¬ IsDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ) := by
  let ℋ : Finset (Fin 3) := {0, 1}
  let 𝒟 : Finset (Fin 3) := {0, 1, 2}
  let vBad : Fin 3 → Bool := fun i ↦ i == 0 || i == 1
  let t1 : PropForm (Fin 3) → PropForm (Fin 3) := fun φ ↦ if φ.eval vBad then .top else φ
  let t : Fin 3 → PropForm (Fin 3) → PropForm (Fin 3) := fun H ↦ if H = 1 then t1 else id
  let v0 : Fin 3 → Bool := fun i ↦ i == 0
  let v1 : Fin 3 → Bool := fun i ↦ i == 1
  let P : PropForm (Fin 3) → ℝ := valuationProb [(v0, 1 / 2), (v1, 1 / 2)]
  let thresh : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let γ : PropForm (Fin 3) := (PropForm.var 0).or (.var 2)
  let δ : PropForm (Fin 3) := (PropForm.var 1).neg.or (.var 2)
  have ht1 : IsFormulaClosureOp t1 := by
    refine ⟨fun φ ↦ entails_singleton_of_imp fun v hv ↦ ?_,
      fun {φ ψ} hφψ ↦ entails_singleton_of_imp fun v hv ↦ ?_,
      fun φ ↦ entails_singleton_of_imp fun v hv ↦ ?_⟩
    · dsimp only [t1]; split_ifs <;> simp [hv]
    · dsimp only [t1] at hv ⊢
      by_cases hψb : ψ.eval vBad = true
      · simp [hψb]
      · have hφb : φ.eval vBad = false := by
          cases h : φ.eval vBad
          · rfl
          · exact absurd ((PropForm.semanticEntails_iff.mp hφψ) vBad
              (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦ (Set.mem_singleton_iff.mp hω) ▸ h))
              hψb
        simp only [hψb, hφb, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        exact (PropForm.semanticEntails_iff.mp hφψ) v
          (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hv)
    · dsimp only [t1] at hv ⊢; split_ifs with hφb <;> simp_all
  have ht : ∀ H, IsFormulaClosureOp (t H) := fun H ↦ by
    by_cases hH : H = 1
    · subst hH; simpa [t] using ht1
    · simpa [t, hH] using (id_isFormulaClosureOp (α := Fin 3))
  have hP : IsProbFunc P := valuationProb_two_isProbFunc v0 v1
  have hv0T : (partitionTheory ℋ).eval v0 = true := by
    rw [eval_partitionTheory_iff]
    refine ⟨0, ⟨by simp [ℋ], rfl⟩, fun H ⟨hH, hvH⟩ ↦ ?_⟩
    rcases fin3_mem_01 hH with rfl | rfl <;> simp [v0] at hvH ⊢
  have hv1T : (partitionTheory ℋ).eval v1 = true := by
    rw [eval_partitionTheory_iff]
    refine ⟨1, ⟨by simp [ℋ], rfl⟩, fun H ⟨hH, hvH⟩ ↦ ?_⟩
    rcases fin3_mem_01 hH with rfl | rfl <;> simp [v1] at hvH ⊢
  have hPT : P (partitionTheory ℋ) = 1 := by simp [P, hv0T, hv1T]; norm_num
  have hP0 : P ((partitionTheory ℋ).and (.var 0)) = 1 / 2 := by
    simp [P, hv0T, hv1T, v0, v1]
  have hP1 : P ((partitionTheory ℋ).and (.var 1)) = 1 / 2 := by
    simp [P, hv0T, hv1T, v0, v1]
  have hpos : ∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H)) := fun H hH ↦ by
    rcases fin3_mem_01 hH with rfl | rfl <;> simp [hP0, hP1]
  have hγ : InLang ↑𝒟 γ := inLang_or (inLang_var (by simp [𝒟])) (inLang_var (by simp [𝒟]))
  have hδ : InLang ↑𝒟 δ :=
    inLang_or (inLang_neg (inLang_var (by simp [𝒟]))) (inLang_var (by simp [𝒟]))
  have hγδ : PropForm.SemanticEntails {partitionTheory ℋ, γ} δ := by
    rw [PropForm.semanticEntails_iff]; intro v hv
    have hvT := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert _ _)
    have hvγ := (PropForm.satisfiesTheory_iff.mp hv) _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    obtain ⟨H, ⟨hH, hvH⟩, huniq⟩ := (eval_partitionTheory_iff ℋ v).mp hvT
    simp only [δ, PropForm.eval_or, PropForm.eval_neg, PropForm.eval_var, Bool.or_eq_true,
      Bool.not_eq_true']
    rcases fin3_mem_01 hH with rfl | rfl
    · left; by_contra hv1f; simp only [Bool.not_eq_false] at hv1f
      exact absurd ((huniq 0 ⟨by simp [ℋ], hvH⟩).trans (huniq 1 ⟨by simp [ℋ], hv1f⟩).symm)
        (by decide)
    · have hv0f : v 0 = false := by
        cases hv0 : v 0
        · rfl
        · exact absurd ((huniq 0 ⟨by simp [ℋ], hv0⟩).trans (huniq 1 ⟨by simp [ℋ], hvH⟩).symm)
            (by decide)
      simp only [γ, PropForm.eval_or, PropForm.eval_var, hv0f, Bool.false_or] at hvγ
      exact Or.inr hvγ
  have ht1γ : t 1 γ = .top := by simp [t, t1, γ, vBad]
  have ht1δ : t 1 δ = δ := by simp [t, t1, δ, vBad]
  have hrγ1 : alphaReject P t thresh ℋ {γ} 1 = 0 := by
    rw [alphaReject_singleton]
    refine alphaSingleReject_eq_zero_of_gt _ _ _ _ _ _ ?_
    rw [ht1γ, condProb_def, show P ((PropForm.top).and ((partitionTheory ℋ).and (.var 1))) =
      1 / 2 by simp [P, hv0T, hv1T, v0, v1], hP1, div_self (by norm_num)]
    dsimp only [thresh]; norm_num
  have hrδ1 : alphaReject P t thresh ℋ {δ} 1 = 1 := by
    have hp0 : condProb P (t 1 δ) ((partitionTheory ℋ).and (.var 1)) = 0 := by
      rw [ht1δ, condProb_def, show P (δ.and ((partitionTheory ℋ).and (.var 1))) = 0 by
        simp [P, hv0T, hv1T, δ, v0, v1], zero_div]
    rw [alphaReject_singleton, alphaSingleReject_eq_of_le _ _ _ _ _ _
      (by rw [hp0]; dsimp only [thresh]; norm_num), hp0, sub_zero, ENNReal.ofReal_one]
  refine ⟨ℋ, 𝒟, P, t, thresh, γ, δ, rfl, rfl, hP, hPT, hpos,
    fun _ _ ↦ ⟨by dsimp [thresh]; norm_num, by dsimp [thresh]; norm_num⟩,
    ht, hγ, hδ, hγδ, by rw [hrγ1, hrδ1]; exact zero_lt_one, fun hdeg ↦ ?_⟩
  have hle := hdeg.antitone_mod hγ hδ hγδ 1 (by simp [ℋ])
  rw [hrγ1, hrδ1] at hle; exact not_le_of_gt zero_lt_one hle

/-- Source erratum witness 2 for Lemma `genincl`: even for a $T(\mathcal{H})$-monotone
closure operator (`t H _ := .top`), Condition (3) (`pos_of_entails_neg`) fails without a tail
refutation bound on $t_H$. -/
theorem exists_alphaReject_closureOp_not_pos_of_entails_neg :
    ∃ (ℋ 𝒟 : Finset (Fin 2)) (P : PropForm (Fin 2) → ℝ)
      (t : Fin 2 → PropForm (Fin 2) → PropForm (Fin 2)) (thresh : Fin 2 → ℝ)
      (δ : PropForm (Fin 2)),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1} ∧ IsProbFunc P ∧ P (partitionTheory ℋ) = 1 ∧
      (∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H))) ∧
      (∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1) ∧
      (∀ H, IsFormulaClosureOp (t H)) ∧ (∀ H, IsTCompatibleClosureOp ℋ 𝒟 (t H)) ∧
      InLang ↑𝒟 δ ∧ PropForm.SemanticEntails {partitionTheory ℋ, δ} (PropForm.var 0).neg ∧
      alphaReject P t thresh ℋ {δ} 0 = 0 ∧
      ¬ IsDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ) := by
  let ℋ : Finset (Fin 2) := {0, 1}
  let 𝒟 : Finset (Fin 2) := {0, 1}
  let t : Fin 2 → PropForm (Fin 2) → PropForm (Fin 2) := fun _ _ ↦ .top
  let P : PropForm (Fin 2) → ℝ := valuationProb [(hypValuation 0, 1 / 2), (hypValuation 1, 1 / 2)]
  let thresh : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let δ : PropForm (Fin 2) := (PropForm.var 0).neg
  have hP : IsProbFunc P := valuationProb_two_isProbFunc (hypValuation 0) (hypValuation 1)
  have hv0T := eval_partitionTheory_hypValuation (by simp [ℋ] : (0 : Fin 2) ∈ ℋ)
  have hv1T := eval_partitionTheory_hypValuation (by simp [ℋ] : (1 : Fin 2) ∈ ℋ)
  have h01 : hypValuation (0 : Fin 2) 1 = false := hypValuation_eq_false_of_ne (by decide)
  have h10 : hypValuation (1 : Fin 2) 0 = false := hypValuation_eq_false_of_ne (by decide)
  have hPT : P (partitionTheory ℋ) = 1 := by simp [P, hv0T, hv1T]; norm_num
  have hpos : ∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H)) := fun H hH ↦ by
    rcases fin2_mem_01 hH with rfl | rfl <;> simp [P, hv0T, hv1T, h01, h10]
  have hδ : InLang ↑𝒟 δ := inLang_neg (inLang_var (by simp [𝒟]))
  have hent : PropForm.SemanticEntails {partitionTheory ℋ, δ} (PropForm.var 0).neg :=
    PropForm.semanticEntails_iff.mpr fun v hv ↦
      (PropForm.satisfiesTheory_iff.mp hv) δ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hr0 : alphaReject P t thresh ℋ {δ} 0 = 0 := by
    rw [alphaReject_singleton, alphaSingleReject_eq_zero_of_gt]
    rw [condProb_eq_one_of_entails P (hpos 0 (by simp [ℋ]))
      (PropForm.semanticEntails_iff.mpr fun _ _ ↦ by simp [t])]
    dsimp only [thresh]; norm_num
  refine ⟨ℋ, 𝒟, P, t, thresh, δ, rfl, rfl, hP, hPT, hpos,
    fun _ _ ↦ ⟨by dsimp [thresh]; norm_num, by dsimp [thresh]; norm_num⟩,
    fun _ ↦ ⟨fun _ ↦ PropForm.semanticEntails_iff.mpr fun _ _ ↦ by simp [t],
      fun _ ↦ PropForm.semanticEntails_iff.mpr fun _ _ ↦ by simp [t],
      fun _ ↦ PropForm.semanticEntails_iff.mpr fun _ _ ↦ by simp [t]⟩,
    fun _ ↦ ⟨fun _ ↦ PropForm.semanticEntails_iff.mpr fun _ _ ↦ by simp [t],
      fun _ _ _ ↦ PropForm.semanticEntails_iff.mpr fun _ _ ↦ by simp [t],
      fun _ ↦ PropForm.semanticEntails_iff.mpr fun _ _ ↦ by simp [t]⟩,
    hδ, hent, hr0, fun hdeg ↦ ?_⟩
  have hlt := hdeg.pos_of_entails_neg hδ 0 (by simp [ℋ]) hent
  rw [hr0] at hlt; exact (lt_self_iff_false 0).mp hlt

/-- Domain-guard check for Lemma `genincl`: if the conditioning event leaves $\mathrm{Fm}^+$
(`P(T(\mathcal{H}) \wedge H) = 0`), Lean's zero-division totalization causes `condProb` to
evaluate to `0` and `alphaReject` to violate Condition (2) (`zero_of_entails`) even for
$t_H = \mathrm{id}$. -/
theorem exists_alphaReject_zero_prob_not_zero_of_entails :
    ∃ (ℋ 𝒟 : Finset (Fin 2)) (P : PropForm (Fin 2) → ℝ) (thresh : Fin 2 → ℝ)
      (δ : PropForm (Fin 2)),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1} ∧ IsProbFunc P ∧ P (partitionTheory ℋ) = 1 ∧
      P ((partitionTheory ℋ).and (.var 1)) = 0 ∧
      (∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1) ∧ InLang ↑𝒟 δ ∧
      PropForm.SemanticEntails {partitionTheory ℋ, .var 1} δ ∧
      0 < alphaReject P (fun _ ↦ id) thresh ℋ {δ} 1 ∧
      ¬ IsDegreeOfRejection ℋ 𝒟 (alphaReject P (fun _ ↦ id) thresh ℋ) := by
  let ℋ : Finset (Fin 2) := {0, 1}
  let 𝒟 : Finset (Fin 2) := {0, 1}
  let P : PropForm (Fin 2) → ℝ := valuationProb [(hypValuation 0, 1)]
  let thresh : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let δ : PropForm (Fin 2) := PropForm.var 1
  have hP : IsProbFunc P := valuationProb_isProbFunc
    (fun p hp ↦ by simp only [List.mem_singleton] at hp; rw [hp]; norm_num) (by simp)
  have hv0T := eval_partitionTheory_hypValuation (by simp [ℋ] : (0 : Fin 2) ∈ ℋ)
  have h01 : hypValuation (0 : Fin 2) 1 = false := hypValuation_eq_false_of_ne (by decide)
  have hPT : P (partitionTheory ℋ) = 1 := by simp [P, hv0T]
  have hP1 : P ((partitionTheory ℋ).and (.var 1)) = 0 := by simp [P, hv0T, h01]
  have hδ : InLang ↑𝒟 δ := inLang_var (by simp [𝒟])
  have hent : PropForm.SemanticEntails {partitionTheory ℋ, .var 1} δ :=
    PropForm.semanticEntails_iff.mpr fun v hv ↦
      (PropForm.satisfiesTheory_iff.mp hv) δ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hr1 : alphaReject P (fun _ ↦ id) thresh ℋ {δ} 1 = 1 := by
    rw [alphaReject_singleton, alphaSingleReject_eq_of_le]
    · simp [condProb_def, hP1]
    · simp only [id_eq, condProb_def, hP1, div_zero]; dsimp only [thresh]; norm_num
  refine ⟨ℋ, 𝒟, P, thresh, δ, rfl, rfl, hP, hPT, hP1,
    fun _ _ ↦ ⟨by dsimp [thresh]; norm_num, by dsimp [thresh]; norm_num⟩,
    hδ, hent, by rw [hr1]; exact zero_lt_one, fun hdeg ↦ ?_⟩
  have hz := hdeg.zero_of_entails hδ 1 (by simp [ℋ]) hent
  rw [hr1] at hz; exact one_ne_zero hz

/-- Repaired Lemma `genincl`: `alphaReject P t thresh ℋ` is an `IsAdditiveDegreeOfRejection`
whenever $0 < P(T(\mathcal{H}) \wedge H)$, $\alpha_H \in [0, 1)$, and each $t_H$ is
$T(\mathcal{H})$-extensive, $T(\mathcal{H})$-monotone on `InLang ↑𝒟`, and satisfies the
refutation tail bound $P(t_H(\delta) \mid T(\mathcal{H}) \wedge H) \le \alpha_H$ whenever
$T(\mathcal{H}), \delta \models \neg H$. -/
theorem alphaReject_isAdditiveDegreeOfRejection (ℋ 𝒟 : Finset α) (P : PropForm α → ℝ)
    [IsProbFunc P] (t : α → PropForm α → PropForm α) (thresh : α → ℝ)
    (hpos : ∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H)))
    (hα : ∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1)
    (hext : ∀ H ∈ ℋ, ∀ δ, PropForm.SemanticEntails {partitionTheory ℋ, δ} (t H δ))
    (hmono : ∀ H ∈ ℋ, ∀ {γ δ}, InLang ↑𝒟 γ → InLang ↑𝒟 δ →
      PropForm.SemanticEntails {partitionTheory ℋ, γ} δ →
      PropForm.SemanticEntails {partitionTheory ℋ, t H γ} (t H δ))
    (htail : ∀ H ∈ ℋ, ∀ {δ}, InLang ↑𝒟 δ →
      PropForm.SemanticEntails {partitionTheory ℋ, δ} (PropForm.var H).neg →
      condProb P (t H δ) ((partitionTheory ℋ).and (.var H)) ≤ thresh H) :
    IsAdditiveDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ) where
  antitone_mod := fun {γ δ} hγ hδ hγδ H hH ↦ by
    rw [alphaReject_singleton, alphaReject_singleton, alphaSingleReject_def,
      alphaSingleReject_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hψ := hpos H hH
    have hp := condProb_mono P hψ (cond_and_entails_of_t_entails (hmono H hH hγ hδ hγδ))
    have hγle := condProb_le_one P (δ := t H γ) hψ
    split_ifs with hδa hγa hγa
    · linarith
    · exact False.elim (hγa (hp.trans hδa))
    · linarith
    · exact le_rfl
  zero_of_entails := fun {δ} _ H hH hδ ↦ by
    rw [alphaReject_singleton]
    refine alphaSingleReject_eq_zero_of_gt _ _ _ _ _ _ ?_
    rw [condProb_eq_one_of_entails P (hpos H hH)
      (cond_and_entails_of_hyp_entails (entails_trans_theory hδ (hext H hH δ)))]
    exact (hα H hH).2
  pos_of_entails_neg := fun {δ} hδ H hH hδneg ↦ by
    rw [alphaReject_singleton, alphaSingleReject_eq_of_le _ _ _ _ _ _ (htail H hH hδ hδneg)]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ((htail H hH hδ hδneg).trans_lt (hα H hH).2))
  sum_eq := fun Δ _ H _ ↦ by
    rw [alphaReject_def]
    congr 1; exact Multiset.map_congr rfl fun δ _ ↦ (alphaReject_singleton P t thresh ℋ δ H).symm

/-- Repaired Lemma `genincl` (blueprint `IsDegreeOfRejection` form). -/
theorem alphaReject_isDegreeOfRejection (ℋ 𝒟 : Finset α) (P : PropForm α → ℝ)
    [IsProbFunc P] (t : α → PropForm α → PropForm α) (thresh : α → ℝ)
    (hpos : ∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H)))
    (hα : ∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1)
    (hext : ∀ H ∈ ℋ, ∀ δ, PropForm.SemanticEntails {partitionTheory ℋ, δ} (t H δ))
    (hmono : ∀ H ∈ ℋ, ∀ {γ δ}, InLang ↑𝒟 γ → InLang ↑𝒟 δ →
      PropForm.SemanticEntails {partitionTheory ℋ, γ} δ →
      PropForm.SemanticEntails {partitionTheory ℋ, t H γ} (t H δ))
    (htail : ∀ H ∈ ℋ, ∀ {δ}, InLang ↑𝒟 δ →
      PropForm.SemanticEntails {partitionTheory ℋ, δ} (PropForm.var H).neg →
      condProb P (t H δ) ((partitionTheory ℋ).and (.var H)) ≤ thresh H) :
    IsDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ) :=
  let _ := alphaReject_isAdditiveDegreeOfRejection ℋ 𝒟 P t thresh hpos hα hext hmono htail
  IsAdditiveDegreeOfRejection.toIsDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ)

/-- Sufficient logical criterion for `alphaReject_isAdditiveDegreeOfRejection` when each `t H` is
`IsTCompatibleClosureOp` and preserves refutation $T(\mathcal{H}), t_H(\delta) \models \neg H$.
-/
theorem alphaReject_isAdditiveDegreeOfRejection_of_compatible (ℋ 𝒟 : Finset α)
    (P : PropForm α → ℝ) [IsProbFunc P] (t : α → PropForm α → PropForm α) (thresh : α → ℝ)
    [ht : ∀ H, IsTCompatibleClosureOp ℋ 𝒟 (t H)]
    (hpos : ∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H)))
    (hα : ∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1)
    (href : ∀ H ∈ ℋ, ∀ {δ}, InLang ↑𝒟 δ →
      PropForm.SemanticEntails {partitionTheory ℋ, δ} (PropForm.var H).neg →
      PropForm.SemanticEntails {partitionTheory ℋ, t H δ} (PropForm.var H).neg) :
    IsAdditiveDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ) :=
  alphaReject_isAdditiveDegreeOfRejection ℋ 𝒟 P t thresh hpos hα
    (fun H _ δ ↦ (ht H).extensive_mod δ) (fun H _ _ _ hγ hδ hγδ ↦ (ht H).mono_mod hγ hδ hγδ)
    fun H hH δ hδ hneg ↦ by
      rw [condProb_eq_zero_of_entails_neg P (hpos H hH)
        (cond_and_entails_of_hyp_entails (entails_neg_swap.mpr (href H hH hδ hneg)))]
      exact (hα H hH).1

/-- For $t_H = \mathrm{id}$, `alphaReject P (fun _ ↦ id) thresh ℋ` satisfies both logical
refutation preservation and `IsAdditiveDegreeOfRejection`. -/
theorem alphaReject_id_isAdditiveDegreeOfRejection (ℋ 𝒟 : Finset α) (P : PropForm α → ℝ)
    [IsProbFunc P] (thresh : α → ℝ)
    (hpos : ∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H)))
    (hα : ∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1) :
    IsAdditiveDegreeOfRejection ℋ 𝒟 (alphaReject P (fun _ ↦ id) thresh ℋ) :=
  alphaReject_isAdditiveDegreeOfRejection_of_compatible ℋ 𝒟 P (fun _ ↦ id) thresh
    (ht := fun _ ↦ id_isTCompatibleClosureOp ℋ 𝒟) hpos hα fun _ _ _ _ hneg ↦ hneg

end GenInclErrataAndRepaired

section NHSTExample

variable {α : Type u}

/-- NHST p-value rejection equivalence: for $\mathcal{H} = \{H_0, H_1\}$ with
$\alpha_0 \in (0, 1)$, catchall threshold $\alpha_1 = 0$, $0 < P(T(\mathcal{H}) \wedge H_i)$
for $i \in \{0, 1\}$, and $P(t_{H_1}(\delta) \mid T(\mathcal{H}) \wedge H_1) \neq 0$, the null
hypothesis $H_0$ is rejected under `arjConseq` iff its p-value is at most $\alpha_0$. -/
theorem nhst_arj_neg_iff_pvalue_le [DecidableEq α] (P : PropForm α → ℝ) [IsProbFunc P]
    {t : α → PropForm α → PropForm α} {thresh : α → ℝ} {H₀ H₁ : α} {δ : PropForm α}
    (hne : H₀ ≠ H₁) (hα₀_pos : 0 < thresh H₀) (hα₀_lt : thresh H₀ < 1) (hα₁ : thresh H₁ = 0)
    (hpos₀ : 0 < P ((partitionTheory {H₀, H₁}).and (.var H₀)))
    (hpos₁ : 0 < P ((partitionTheory {H₀, H₁}).and (.var H₁)))
    (hp₁ : condProb P (t H₁ δ) ((partitionTheory {H₀, H₁}).and (.var H₁)) ≠ 0) :
    arjConseq P t thresh {H₀, H₁} {δ} (PropForm.var H₀).neg ↔
      condProb P (t H₀ δ) ((partitionTheory {H₀, H₁}).and (.var H₀)) ≤ thresh H₀ := by
  let ℋ : Finset α := {H₀, H₁}
  have hr₁ : alphaReject P t thresh ℋ {δ} H₁ = 0 := by
    rw [alphaReject_singleton, alphaSingleReject_eq_zero_of_gt]
    simpa [hα₁] using lt_of_le_of_ne (condProb_nonneg P hpos₁) hp₁.symm
  constructor
  · intro harj; by_contra hgt; push Not at hgt
    have hr₀ : alphaReject P t thresh ℋ {δ} H₀ = 0 :=
      (alphaReject_singleton P t thresh ℋ δ H₀).trans
        (alphaSingleReject_eq_zero_of_gt P t thresh ℋ δ H₀ hgt)
    have h0max : H₀ ∈ maxh ℋ (alphaReject P t thresh ℋ) {δ} := by
      rw [mem_maxh_iff]; refine ⟨by simp [ℋ], by simp [hr₀], fun H' hH' _ ↦ ?_⟩
      rcases (by simpa [ℋ] using hH' : H' = H₀ ∨ H' = H₁) with rfl | rfl <;> simp [hr₀, hr₁]
    have hneg₀ := (PropForm.semanticEntails_iff.mp (rjConseq_iff.mp (arjConseq_iff.mp harj) H₀
      h0max)) (hypValuation H₀) (satisfiesTheory_hypValuation (by simp))
    simp at hneg₀
  · intro hle
    have hr₀_pos : 0 < alphaReject P t thresh ℋ {δ} H₀ := by
      rw [alphaReject_singleton, alphaSingleReject_eq_of_le _ _ _ _ _ _ hle]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hle.trans_lt hα₀_lt))
    rw [arjConseq_iff, rjConseq_iff]; intro H hH
    obtain ⟨hHℋ, _, hmin⟩ := mem_maxh_iff.mp hH
    rcases (by simpa [ℋ] using hHℋ : H = H₀ ∨ H = H₁) with rfl | rfl
    · have hle0 := hmin H₁ (by simp) (alphaReject_ne_top _ _ _ _ _ _)
      dsimp only [ℋ] at hr₁; rw [hr₁] at hle0
      exact False.elim ((not_le_of_gt hr₀_pos) hle0)
    · exact t_entails_neg_of_ne (by simp) (by simp) hne.symm

/-- NHST retention asymmetry: when the p-value strictly exceeds $\alpha_0$ (with
$\alpha_0 \in (0, 1)$, $\alpha_1 = 0$, $0 < P(T(\mathcal{H}) \wedge H_i)$ for
$i \in \{0, 1\}$, and $P(t_{H_1}(\delta) \mid T(\mathcal{H}) \wedge H_1) \neq 0$), both
hypotheses remain minimally rejected and neither $H_0$ nor $\neg H_0$ is an
`arjConseq`-consequence. -/
theorem nhst_retain_asymmetry [DecidableEq α] (P : PropForm α → ℝ) [IsProbFunc P]
    {t : α → PropForm α → PropForm α} {thresh : α → ℝ} {H₀ H₁ : α} {δ : PropForm α}
    (hne : H₀ ≠ H₁) (hα₀_pos : 0 < thresh H₀) (hα₀_lt : thresh H₀ < 1) (hα₁ : thresh H₁ = 0)
    (hpos₀ : 0 < P ((partitionTheory {H₀, H₁}).and (.var H₀)))
    (hpos₁ : 0 < P ((partitionTheory {H₀, H₁}).and (.var H₁)))
    (hp₁ : condProb P (t H₁ δ) ((partitionTheory {H₀, H₁}).and (.var H₁)) ≠ 0)
    (hlt : thresh H₀ < condProb P (t H₀ δ) ((partitionTheory {H₀, H₁}).and (.var H₀))) :
    maxh {H₀, H₁} (alphaReject P t thresh {H₀, H₁}) {δ} = {H₀, H₁} ∧
      ¬ arjConseq P t thresh {H₀, H₁} {δ} (PropForm.var H₀) ∧
      ¬ arjConseq P t thresh {H₀, H₁} {δ} (PropForm.var H₀).neg := by
  let ℋ : Finset α := {H₀, H₁}
  have hr₀ : alphaReject P t thresh ℋ {δ} H₀ = 0 :=
    (alphaReject_singleton P t thresh ℋ δ H₀).trans
      (alphaSingleReject_eq_zero_of_gt P t thresh ℋ δ H₀ hlt)
  have hr₁ : alphaReject P t thresh ℋ {δ} H₁ = 0 := by
    rw [alphaReject_singleton, alphaSingleReject_eq_zero_of_gt]
    simpa [hα₁] using lt_of_le_of_ne (condProb_nonneg P hpos₁) hp₁.symm
  have hmax : maxh ℋ (alphaReject P t thresh ℋ) {δ} = {H₀, H₁} := by
    ext H; rw [mem_maxh_iff]; simp only [ℋ, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hH, _, _⟩ ↦ hH, fun hH ↦ ?_⟩
    have hrH : alphaReject P t thresh ℋ {δ} H = 0 := by rcases hH with rfl | rfl <;> assumption
    refine ⟨hH, by rw [hrH]; exact ENNReal.zero_ne_top, fun H' hH' _ ↦ ?_⟩
    have hrH' : alphaReject P t thresh ℋ {δ} H' = 0 := by
      rcases hH' with rfl | rfl <;> assumption
    dsimp only [ℋ] at hrH hrH'; rw [hrH, hrH']
  refine ⟨hmax, fun hcon ↦ ?_, fun hcon ↦ ?_⟩
  · have hH₁max : H₁ ∈ maxh ℋ (alphaReject P t thresh ℋ) {δ} := by rw [hmax]; simp
    have hv := (PropForm.semanticEntails_iff.mp (rjConseq_iff.mp (arjConseq_iff.mp hcon) H₁
      hH₁max)) (hypValuation H₁) (satisfiesTheory_hypValuation (by simp))
    rw [PropForm.eval_var, hypValuation_apply_eq_true_iff] at hv; exact hne hv
  · have hH₀max : H₀ ∈ maxh ℋ (alphaReject P t thresh ℋ) {δ} := by rw [hmax]; simp
    have hv := (PropForm.semanticEntails_iff.mp (rjConseq_iff.mp (arjConseq_iff.mp hcon) H₀
      hH₀max)) (hypValuation H₀) (satisfiesTheory_hypValuation (by simp))
    simp at hv

end NHSTExample

section SystemRulesPRJAndARJ

variable {α : Type u}

private lemma rj_rmo_of_rules {ℋ : Finset α} {r : Multiset (PropForm α) → α → ℝ≥0∞}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α} (hφℋ : InLang ↑ℋ φ)
    (hzero : ∀ H ∈ ℋ, PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ → r {φ} H = 0)
    (hsum : ∀ H ∈ ℋ, r (φ ::ₘ Δ) H = r {φ} H + r Δ H)
    (h₁ : rjConseq ℋ r Δ ψ) (h₂ : ¬ rjConseq ℋ r Δ φ.neg) :
    rjConseq ℋ r (φ ::ₘ Δ) ψ := by
  have ⟨H', hH'max, hnotneg⟩ : ∃ H' ∈ maxh ℋ r Δ,
      ¬ PropForm.SemanticEntails {partitionTheory ℋ, .var H'} φ.neg := by
    by_contra hnot; push Not at hnot; exact h₂ (rjConseq_iff.mpr hnot)
  obtain ⟨hH'mem, hH'ne, hH'min⟩ := mem_maxh_iff.mp hH'max
  have hH'φ := (t_entails_or_neg_of_varSet_subset hH'mem (inLang_iff.mp hφℋ).1).resolve_right
    hnotneg
  have haddH' : r (φ ::ₘ Δ) H' = r Δ H' := by
    rw [hsum H' hH'mem, hzero H' hH'mem hH'φ, zero_add]
  refine rjConseq_iff.mpr fun H hH ↦ ?_
  obtain ⟨hHmem, hHne, hHmin⟩ := mem_maxh_iff.mp hH
  have haddH := hsum H hHmem
  have hΔHne : r Δ H ≠ ⊤ := fun htop ↦ hHne (by simp [haddH, htop])
  have hΔle : r Δ H ≤ r Δ H' :=
    le_add_self.trans (haddH.symm ▸ (hHmin H' hH'mem (haddH' ▸ hH'ne)).trans haddH'.le)
  exact rjConseq_iff.mp h₁ H
    (mem_maxh_iff.mpr ⟨hHmem, hΔHne, fun H'' hH'' hne'' ↦ hΔle.trans (hH'min H'' hH'' hne'')⟩)

private lemma rj_cut_of_rules {ℋ : Finset α} {r : Multiset (PropForm α) → α → ℝ≥0∞}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hzero : ∀ H ∈ ℋ, PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ → r {φ} H = 0)
    (hsum : ∀ H ∈ ℋ, r (φ ::ₘ Δ) H = r {φ} H + r Δ H)
    (h₁ : rjConseq ℋ r (φ ::ₘ Δ) ψ) (h₂ : rjConseq ℋ r Δ φ) :
    rjConseq ℋ r Δ ψ := by
  refine rjConseq_iff.mpr fun H hH ↦ ?_
  obtain ⟨hHmem, hHne, hHmin⟩ := mem_maxh_iff.mp hH
  have haddH : r (φ ::ₘ Δ) H = r Δ H := by
    rw [hsum H hHmem, hzero H hHmem (rjConseq_iff.mp h₂ H hH), zero_add]
  refine rjConseq_iff.mp h₁ H (mem_maxh_iff.mpr ⟨hHmem, haddH ▸ hHne, fun H' hH' hne' ↦ ?_⟩)
  have haddH' := hsum H' hH'
  exact haddH.le.trans ((hHmin H' hH' fun htop ↦ hne' (by simp [haddH', htop])).trans
    (le_add_self.trans haddH'.symm.le))

private lemma rj_cmo_of_rules {ℋ : Finset α} {r : Multiset (PropForm α) → α → ℝ≥0∞}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hzero : ∀ H ∈ ℋ, PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ → r {φ} H = 0)
    (hsum : ∀ H ∈ ℋ, r (φ ::ₘ Δ) H = r {φ} H + r Δ H)
    (h₁ : rjConseq ℋ r Δ ψ) (h₂ : rjConseq ℋ r Δ φ) :
    rjConseq ℋ r (φ ::ₘ Δ) ψ := by
  refine rjConseq_iff.mpr fun H hH ↦ ?_
  obtain ⟨hHmem, hHne, hHmin⟩ := mem_maxh_iff.mp hH
  have hΔHne : r Δ H ≠ ⊤ := fun htop ↦ hHne (by simp [hsum H hHmem, htop])
  obtain ⟨H', hH'max⟩ :=
    exists_mem_maxh_of_finHyp_nonempty ⟨H, mem_finHyp_iff.mpr ⟨hHmem, hΔHne⟩⟩
  obtain ⟨hH'mem, hH'ne, hH'min⟩ := mem_maxh_iff.mp hH'max
  have haddH' : r (φ ::ₘ Δ) H' = r Δ H' := by
    rw [hsum H' hH'mem, hzero H' hH'mem (rjConseq_iff.mp h₂ H' hH'max), zero_add]
  have hΔle : r Δ H ≤ r Δ H' := le_add_self.trans
    ((hsum H hHmem).symm ▸ (hHmin H' hH'mem (haddH' ▸ hH'ne)).trans haddH'.le)
  exact rjConseq_iff.mp h₁ H
    (mem_maxh_iff.mpr ⟨hHmem, hΔHne, fun H'' hH'' hne'' ↦ hΔle.trans (hH'min H'' hH'' hne'')⟩)

private lemma rj_ref_of_not_entails_neg {ℋ : Finset α} {r : Multiset (PropForm α) → α → ℝ≥0∞}
    {φ : PropForm α} (hφℋ : InLang ↑ℋ φ)
    (hnotbot : ¬ PropForm.SemanticEntails {partitionTheory ℋ} φ.neg)
    (hzero : ∀ H ∈ ℋ, PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ → r {φ} H = 0)
    (hpos : ∀ H ∈ ℋ, PropForm.SemanticEntails {partitionTheory ℋ, φ} (PropForm.var H).neg →
      0 < r {φ} H) :
    rjConseq ℋ r {φ} φ := by
  have hvar : φ.varSet ⊆ ↑ℋ := (inLang_iff.mp hφℋ).1
  have hex : ∃ H₀ ∈ ℋ, PropForm.SemanticEntails {partitionTheory ℋ, .var H₀} φ := by
    by_contra hnot; push Not at hnot
    exact hnotbot (t_entails_iff_forall_hyp.mpr fun H hH ↦
      (t_entails_or_neg_of_varSet_subset hH hvar).resolve_left (hnot H hH))
  rcases hex with ⟨H₀, hH₀, hent₀⟩
  have hr₀ : r {φ} H₀ = 0 := hzero H₀ hH₀ hent₀
  refine rjConseq_iff.mpr fun H hH ↦ ?_
  obtain ⟨hHmem, _, hmin⟩ := mem_maxh_iff.mp hH
  have hrH : r {φ} H = 0 := le_antisymm (hr₀ ▸ hmin H₀ hH₀ (by simp [hr₀])) zero_le
  rcases t_entails_or_neg_of_varSet_subset hHmem hvar with hpos_ent | hneg_ent
  · exact hpos_ent
  · have hlt := hpos H hHmem (entails_neg_swap.mp hneg_ent)
    rw [hrH] at hlt; exact False.elim ((lt_self_iff_false 0).mp hlt)

/-- Right weakening `(RWE)` for $\alpha\mathrm{RJ}$-consequence. -/
theorem arj_rwe {P : PropForm α → ℝ} {t : α → PropForm α → PropForm α} {thresh : α → ℝ}
    {ℋ : Finset α} {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (h₁ : arjConseq P t thresh ℋ Δ φ) (h₂ : PropForm.SemanticEntails {φ} ψ) :
    arjConseq P t thresh ℋ Δ ψ := by
  rw [arjConseq_iff, rjConseq_iff] at h₁ ⊢
  exact fun H hH ↦ entails_trans_theory (h₁ H hH) (entails_mono_singleton h₂)

/-- Right conjunction introduction `(AND)` for $\alpha\mathrm{RJ}$-consequence. -/
theorem arj_and {P : PropForm α → ℝ} {t : α → PropForm α → PropForm α} {thresh : α → ℝ}
    {ℋ : Finset α} {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (h₁ : arjConseq P t thresh ℋ Δ φ) (h₂ : arjConseq P t thresh ℋ Δ ψ) :
    arjConseq P t thresh ℋ Δ (φ.and ψ) := by
  rw [arjConseq_iff, rjConseq_iff] at h₁ h₂ ⊢
  intro H hH; rw [PropForm.semanticEntails_iff]; intro v hv
  rw [PropForm.eval_and, Bool.and_eq_true]
  exact ⟨(PropForm.semanticEntails_iff.mp (h₁ H hH)) v hv,
    (PropForm.semanticEntails_iff.mp (h₂ H hH)) v hv⟩

private lemma arj_lle_of_t_equiv {P : PropForm α → ℝ} [IsProbFunc P]
    {t : α → PropForm α → PropForm α} {thresh : α → ℝ} {ℋ : Finset α}
    {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α}
    (ht_eq : ∀ H ∈ ℋ,
      PropForm.SemanticEntails {partitionTheory ℋ, t H γ} (t H δ) ∧
        PropForm.SemanticEntails {partitionTheory ℋ, t H δ} (t H γ))
    (h : arjConseq P t thresh ℋ (γ ::ₘ Δ) φ) :
    arjConseq P t thresh ℋ (δ ::ₘ Δ) φ := by
  have heq : ∀ H ∈ ℋ, alphaReject P t thresh ℋ (γ ::ₘ Δ) H =
      alphaReject P t thresh ℋ (δ ::ₘ Δ) H := fun H hH ↦ by
    have ⟨ht₁, ht₂⟩ := ht_eq H hH
    have hcp : condProb P (t H γ) ((partitionTheory ℋ).and (.var H)) =
        condProb P (t H δ) ((partitionTheory ℋ).and (.var H)) := by
      rw [condProb_def, condProb_def]; congr 1
      refine prob_eq_of_equiv P (entails_singleton_of_imp fun v hv ↦ ?_)
          (entails_singleton_of_imp fun v hv ↦ ?_) <;>
        simp only [PropForm.eval_and, Bool.and_eq_true] at hv ⊢
      · exact ⟨(PropForm.semanticEntails_iff.mp ht₁) v (satisfies_pair hv.2.1 hv.1), hv.2⟩
      · exact ⟨(PropForm.semanticEntails_iff.mp ht₂) v (satisfies_pair hv.2.1 hv.1), hv.2⟩
    rw [alphaReject_cons, alphaReject_cons, alphaSingleReject_def, alphaSingleReject_def, hcp]
  exact (rjConseq_iff_of_maxh_eq (maxh_eq_of_eq heq) φ).mpr (arjConseq_iff.mp h)

/-- Left logical equivalence `(LLE)` for $\alpha\mathrm{RJ}$-consequence under
`IsFormulaClosureOp` and classical equivalence $\models \gamma \leftrightarrow \delta$. -/
theorem arj_lle (P : PropForm α → ℝ) [IsProbFunc P] (t : α → PropForm α → PropForm α)
    [ht : ∀ H, IsFormulaClosureOp (t H)] {thresh : α → ℝ} {ℋ : Finset α}
    {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α}
    (hγδ : PropForm.SemanticEntails {γ} δ) (hδγ : PropForm.SemanticEntails {δ} γ)
    (h : arjConseq P t thresh ℋ (γ ::ₘ Δ) φ) :
    arjConseq P t thresh ℋ (δ ::ₘ Δ) φ :=
  arj_lle_of_t_equiv
    (fun H _ ↦ ⟨entails_mono_singleton ((ht H).mono hγδ),
      entails_mono_singleton ((ht H).mono hδγ)⟩)
    h

/-- Left logical equivalence `(LLE)` modulo $T(\mathcal{H})$ for $\alpha\mathrm{RJ}$-consequence
under `IsTCompatibleClosureOp` on formulas in `InLang ↑𝒟`. -/
theorem arj_lle_of_compatible (P : PropForm α → ℝ) [IsProbFunc P]
    (t : α → PropForm α → PropForm α) (ℋ 𝒟 : Finset α)
    [ht : ∀ H, IsTCompatibleClosureOp ℋ 𝒟 (t H)] {thresh : α → ℝ}
    {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α}
    (hγ : InLang ↑𝒟 γ) (hδ : InLang ↑𝒟 δ)
    (hγδ : PropForm.SemanticEntails {partitionTheory ℋ, γ} δ)
    (hδγ : PropForm.SemanticEntails {partitionTheory ℋ, δ} γ)
    (h : arjConseq P t thresh ℋ (γ ::ₘ Δ) φ) :
    arjConseq P t thresh ℋ (δ ::ₘ Δ) φ :=
  arj_lle_of_t_equiv (fun H _ ↦ ⟨(ht H).mono_mod hγ hδ hγδ, (ht H).mono_mod hδ hγ hδγ⟩) h

/-- Left logical equivalence `(LLE)` modulo $T(\mathcal{H})$ for $\alpha\mathrm{RJ}$-consequence
when $t_H = \mathrm{id}$. -/
theorem arj_lle_id (P : PropForm α → ℝ) [IsProbFunc P] {thresh : α → ℝ}
    {ℋ : Finset α} {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α}
    (hγδ : PropForm.SemanticEntails {partitionTheory ℋ, γ} δ)
    (hδγ : PropForm.SemanticEntails {partitionTheory ℋ, δ} γ)
    (h : arjConseq P (fun _ ↦ id) thresh ℋ (γ ::ₘ Δ) φ) :
    arjConseq P (fun _ ↦ id) thresh ℋ (δ ::ₘ Δ) φ :=
  arj_lle_of_t_equiv (fun _ _ ↦ ⟨hγδ, hδγ⟩) h

private lemma alphaReject_sum_cons {P : PropForm α → ℝ} {t : α → PropForm α → PropForm α}
    {thresh : α → ℝ} {ℋ 𝒟 : Finset α} [hr : IsAdditiveDegreeOfRejection ℋ 𝒟
      (alphaReject P t thresh ℋ)]
    {Δ : Multiset (PropForm α)} {φ : PropForm α}
    (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ) {H : α} (hH : H ∈ ℋ) :
    alphaReject P t thresh ℋ (φ ::ₘ Δ) H =
      alphaReject P t thresh ℋ {φ} H + alphaReject P t thresh ℋ Δ H := by
  rw [hr.sum_eq (φ ::ₘ Δ) (multisetIn_cons.mpr ⟨hφ𝒟, hΔ⟩) H hH, Multiset.map_cons,
    Multiset.sum_cons, hr.sum_eq Δ hΔ H hH]

/-- Rational monotonicity `(RMO)` for $\alpha\mathrm{RJ}$-consequence under
`IsAdditiveDegreeOfRejection`. -/
theorem arj_rmo (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α) (thresh : α → ℝ)
    (ℋ 𝒟 : Finset α) [hr : IsAdditiveDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ)]
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ) (hφℋ : InLang ↑ℋ φ)
    (h₁ : arjConseq P t thresh ℋ Δ ψ) (h₂ : ¬ arjConseq P t thresh ℋ Δ φ.neg) :
    arjConseq P t thresh ℋ (φ ::ₘ Δ) ψ :=
  rj_rmo_of_rules hφℋ (fun H hH hent ↦ hr.zero_of_entails hφ𝒟 H hH hent)
    (fun _ hH ↦ alphaReject_sum_cons hΔ hφ𝒟 hH) h₁ h₂

/-- Cut rule `(CUT)` for $\alpha\mathrm{RJ}$-consequence under `IsAdditiveDegreeOfRejection`. -/
theorem arj_cut (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α) (thresh : α → ℝ)
    (ℋ 𝒟 : Finset α) [hr : IsAdditiveDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ)]
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ)
    (h₁ : arjConseq P t thresh ℋ (φ ::ₘ Δ) ψ) (h₂ : arjConseq P t thresh ℋ Δ φ) :
    arjConseq P t thresh ℋ Δ ψ :=
  rj_cut_of_rules (fun H hH hent ↦ hr.zero_of_entails hφ𝒟 H hH hent)
    (fun _ hH ↦ alphaReject_sum_cons hΔ hφ𝒟 hH) h₁ h₂

/-- Cautious monotonicity `(CMO)` for $\alpha\mathrm{RJ}$-consequence under
`IsAdditiveDegreeOfRejection`. -/
theorem arj_cmo (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α) (thresh : α → ℝ)
    (ℋ 𝒟 : Finset α) [hr : IsAdditiveDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ)]
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ)
    (h₁ : arjConseq P t thresh ℋ Δ ψ) (h₂ : arjConseq P t thresh ℋ Δ φ) :
    arjConseq P t thresh ℋ (φ ::ₘ Δ) ψ :=
  rj_cmo_of_rules (fun H hH hent ↦ hr.zero_of_entails hφ𝒟 H hH hent)
    (fun _ hH ↦ alphaReject_sum_cons hΔ hφ𝒟 hH) h₁ h₂

/-- Reflexivity `(REF)` for $\alpha\mathrm{RJ}$-consequence when `¬ T(ℋ) ⊨ ¬φ` under
`IsAdditiveDegreeOfRejection`. -/
theorem arj_ref (P : PropForm α → ℝ) (t : α → PropForm α → PropForm α) (thresh : α → ℝ)
    (ℋ 𝒟 : Finset α) [hr : IsAdditiveDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ)]
    {φ : PropForm α} (hφ𝒟 : InLang ↑𝒟 φ) (hφℋ : InLang ↑ℋ φ)
    (hnotbot : ¬ PropForm.SemanticEntails {partitionTheory ℋ} φ.neg) :
    arjConseq P t thresh ℋ {φ} φ :=
  rj_ref_of_not_entails_neg hφℋ hnotbot (fun H hH hent ↦ hr.zero_of_entails hφ𝒟 H hH hent)
    fun H hH hent ↦ hr.pos_of_entails_neg hφ𝒟 H hH hent

private lemma lReject_zero_of_entails {P : PropForm α → ℝ} [IsProbFunc P] {ℋ : Finset α}
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) (hT : P (partitionTheory ℋ) = 1)
    {δ : PropForm α} {H : α} (hH : H ∈ ℋ)
    (hent : PropForm.SemanticEntails {partitionTheory ℋ, .var H} δ) :
    lReject P {δ} H = 0 := by
  have hposTH : 0 < P ((partitionTheory ℋ).and (.var H)) := by
    have heq : P ((partitionTheory ℋ).and (.var H)) = P (.var H) := by
      rw [← prob_and_eq_of_prob_eq_one P hT (.var H)]
      refine prob_eq_of_equiv P (entails_singleton_of_imp fun v hv ↦ ?_)
          (entails_singleton_of_imp fun v hv ↦ ?_) <;>
        · simp only [PropForm.eval_and, Bool.and_eq_true] at hv ⊢
          exact ⟨hv.2, hv.1⟩
    rw [heq]; exact hpos H hH
  rw [lReject_singleton, lSingleReject_def, condProb_neg P (hpos H hH),
    ← condProb_and_of_prob_eq_one P hT δ (.var H),
    condProb_eq_one_of_entails P hposTH (cond_and_entails_of_hyp_entails hent),
    sub_self, ENNReal.ofReal_zero]

private lemma lReject_pos_of_entails_neg {P : PropForm α → ℝ} [IsProbFunc P] {ℋ : Finset α}
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) (hT : P (partitionTheory ℋ) = 1)
    {δ : PropForm α} {H : α} (hH : H ∈ ℋ)
    (hneg : PropForm.SemanticEntails {partitionTheory ℋ, δ} (PropForm.var H).neg) :
    0 < lReject P {δ} H := by
  rw [lReject_singleton, lSingleReject_def, condProb_def]
  have hnum : P (δ.neg.and (.var H)) = P (.var H) := by
    rw [← prob_and_eq_of_prob_eq_one P hT (δ.neg.and (.var H)),
      ← prob_and_eq_of_prob_eq_one P hT (.var H)]
    refine prob_eq_of_equiv P (entails_singleton_of_imp fun v hv ↦ ?_)
        (entails_singleton_of_imp fun v hv ↦ ?_) <;>
      simp only [PropForm.eval_and, PropForm.eval_neg, Bool.and_eq_true,
        Bool.not_eq_true'] at hv ⊢
    · exact ⟨hv.1.2, hv.2⟩
    · refine ⟨⟨?_, hv.1⟩, hv.2⟩
      cases hvδ : δ.eval v
      · rfl
      · have hHn := (PropForm.semanticEntails_iff.mp hneg) v (satisfies_pair hv.2 hvδ)
        simp only [PropForm.eval_neg, hv.1] at hHn; exact Bool.noConfusion hHn
  rw [hnum, div_self (hpos H hH).ne', ENNReal.ofReal_one]
  exact zero_lt_one

/-- Rational monotonicity `(RMO)` for likelihood RJ-consequence. -/
theorem prj_rmo {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) (hT : P (partitionTheory ℋ) = 1)
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α} (hφℋ : InLang ↑ℋ φ)
    (h₁ : prjConseq ℋ P Δ ψ) (h₂ : ¬ prjConseq ℋ P Δ φ.neg) :
    prjConseq ℋ P (φ ::ₘ Δ) ψ := by
  rw [prjConseq_iff] at h₁ h₂ ⊢
  exact rj_rmo_of_rules hφℋ (fun _ hH hent ↦ lReject_zero_of_entails hpos hT hH hent)
    (fun H _ ↦ by rw [lReject_cons, lReject_singleton]) h₁ h₂

/-- Cut rule `(CUT)` for likelihood RJ-consequence. -/
theorem prj_cut {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) (hT : P (partitionTheory ℋ) = 1)
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (h₁ : prjConseq ℋ P (φ ::ₘ Δ) ψ) (h₂ : prjConseq ℋ P Δ φ) :
    prjConseq ℋ P Δ ψ := by
  rw [prjConseq_iff] at h₁ h₂ ⊢
  exact rj_cut_of_rules (fun _ hH hent ↦ lReject_zero_of_entails hpos hT hH hent)
    (fun H _ ↦ by rw [lReject_cons, lReject_singleton]) h₁ h₂

/-- Cautious monotonicity `(CMO)` for likelihood RJ-consequence. -/
theorem prj_cmo {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) (hT : P (partitionTheory ℋ) = 1)
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (h₁ : prjConseq ℋ P Δ ψ) (h₂ : prjConseq ℋ P Δ φ) :
    prjConseq ℋ P (φ ::ₘ Δ) ψ := by
  rw [prjConseq_iff] at h₁ h₂ ⊢
  exact rj_cmo_of_rules (fun _ hH hent ↦ lReject_zero_of_entails hpos hT hH hent)
    (fun H _ ↦ by rw [lReject_cons, lReject_singleton]) h₁ h₂

/-- Reflexivity `(REF)` for likelihood RJ-consequence when `¬ T(ℋ) ⊨ ¬φ`. -/
theorem prj_ref {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) (hT : P (partitionTheory ℋ) = 1)
    {φ : PropForm α} (hφℋ : InLang ↑ℋ φ)
    (hnotbot : ¬ PropForm.SemanticEntails {partitionTheory ℋ} φ.neg) :
    prjConseq ℋ P {φ} φ := by
  rw [prjConseq_iff]
  exact rj_ref_of_not_entails_neg hφℋ hnotbot
    (fun _ hH hent ↦ lReject_zero_of_entails hpos hT hH hent)
    fun _ hH hent ↦ lReject_pos_of_entails_neg hpos hT hH hent

/-- Source erratum witness for Table `tab:summary`: when $T(\mathcal{H}) \models \neg\varphi$
and $\mathcal{H} \neq \emptyset$, `(REF)` fails for both `prjConseq` and `arjConseq` because
their rejection degrees are always finite. -/
theorem exists_contradictory_not_prj_ref_and_not_arj_ref :
    ∃ (ℋ 𝒟 : Finset (Fin 2)) (P : PropForm (Fin 2) → ℝ) (thresh : Fin 2 → ℝ)
      (φ : PropForm (Fin 2)),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1} ∧ IsProbFunc P ∧ P (partitionTheory ℋ) = 1 ∧
      (∀ H ∈ ℋ, 0 < P (.var H)) ∧ (∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H))) ∧
      (∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1) ∧
      IsAdditiveDegreeOfRejection ℋ 𝒟 (lReject P) ∧
      IsAdditiveDegreeOfRejection ℋ 𝒟 (alphaReject P (fun _ ↦ id) thresh ℋ) ∧
      InLang ↑𝒟 φ ∧ InLang ↑ℋ φ ∧ PropForm.SemanticEntails {partitionTheory ℋ} φ.neg ∧
      ¬ prjConseq ℋ P {φ} φ ∧ ¬ arjConseq P (fun _ ↦ id) thresh ℋ {φ} φ := by
  let ℋ : Finset (Fin 2) := {0, 1}
  let 𝒟 : Finset (Fin 2) := {0, 1}
  let P : PropForm (Fin 2) → ℝ := valuationProb [(hypValuation 0, 1 / 2), (hypValuation 1, 1 / 2)]
  let thresh : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let φ : PropForm (Fin 2) := (PropForm.var 0).and (.var 1)
  have hP : IsProbFunc P := valuationProb_two_isProbFunc (hypValuation 0) (hypValuation 1)
  have hv0T := eval_partitionTheory_hypValuation (by simp [ℋ] : (0 : Fin 2) ∈ ℋ)
  have hv1T := eval_partitionTheory_hypValuation (by simp [ℋ] : (1 : Fin 2) ∈ ℋ)
  have hPT : P (partitionTheory ℋ) = 1 := by simp [P, hv0T, hv1T]; norm_num
  have h01 : hypValuation (0 : Fin 2) 1 = false := hypValuation_eq_false_of_ne (by decide)
  have h10 : hypValuation (1 : Fin 2) 0 = false := hypValuation_eq_false_of_ne (by decide)
  have hPv : ∀ H ∈ ℋ, 0 < P (.var H) := fun H hH ↦ by
    rcases fin2_mem_01 hH with rfl | rfl <;> simp [P, h01, h10]
  have hPth : ∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H)) := fun H hH ↦ by
    rcases fin2_mem_01 hH with rfl | rfl <;> simp [P, hv0T, hv1T, h01, h10]
  have hα : ∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1 := fun _ _ ↦ by
    dsimp only [thresh]; constructor <;> norm_num
  have hφin : InLang ↑ℋ φ := inLang_and (inLang_var (by simp [ℋ])) (inLang_var (by simp [ℋ]))
  have hbot : PropForm.SemanticEntails {partitionTheory ℋ} φ.neg := by
    rw [PropForm.semanticEntails_iff]; intro v hv
    have hvT := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_singleton _)
    obtain ⟨_, _, huniq⟩ := (eval_partitionTheory_iff ℋ v).mp hvT
    simp only [φ, PropForm.eval_neg, PropForm.eval_and, Bool.not_eq_true', Bool.and_eq_false_iff,
      PropForm.eval_var]
    by_cases hv0 : v 0 = true
    · right; cases hv1 : v 1
      · rfl
      · exact absurd ((huniq 0 ⟨by simp [ℋ], hv0⟩).trans (huniq 1 ⟨by simp [ℋ], hv1⟩).symm)
          (by decide)
    · exact Or.inl (Bool.eq_false_iff.mpr hv0)
  have hnot0 : ¬ PropForm.SemanticEntails {partitionTheory ℋ, .var 0} φ := fun h ↦ by
    have hv := (PropForm.semanticEntails_iff.mp h) (hypValuation 0)
      (satisfiesTheory_hypValuation (by simp [ℋ]))
    simp [φ, h01] at hv
  have h0max_l : (0 : Fin 2) ∈ maxh ℋ (lReject P) {φ} := by
    have h1 : ∀ H ∈ ℋ, lReject P {φ} H = 1 := fun H hH ↦ by
      have : ∀ H' ∈ ℋ, P (φ.neg.and (.var H')) = P (.var H') := fun H' _ ↦ by
        rw [← prob_and_eq_of_prob_eq_one P hPT (φ.neg.and (.var H')),
          ← prob_and_eq_of_prob_eq_one P hPT (.var H')]
        refine prob_eq_of_equiv P (entails_singleton_of_imp fun v hv ↦ ?_)
            (entails_singleton_of_imp fun v hv ↦ ?_) <;>
          simp only [PropForm.eval_and, Bool.and_eq_true] at hv ⊢
        · exact ⟨hv.1.2, hv.2⟩
        · exact ⟨⟨(PropForm.semanticEntails_iff.mp hbot) v
            (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦
              (Set.mem_singleton_iff.mp hω) ▸ hv.2), hv.1⟩, hv.2⟩
      rw [lReject_singleton, lSingleReject_def, condProb_def, this H hH,
        div_self (hPv H hH).ne', ENNReal.ofReal_one]
    rw [mem_maxh_iff]; refine ⟨by simp [ℋ], by simp [h1 0 (by simp [ℋ])], fun H' hH' _ ↦ ?_⟩
    rw [h1 0 (by simp [ℋ]), h1 H' hH']
  have h0max_a : (0 : Fin 2) ∈ maxh ℋ (alphaReject P (fun _ ↦ id) thresh ℋ) {φ} := by
    have hnum0 : ∀ H : Fin 2, P (φ.and ((partitionTheory ℋ).and (.var H))) = 0 := fun H ↦ by
      refine prob_zero_of_entails_neg P <| entails_empty_of_forall fun v ↦ ?_
      simp only [PropForm.eval_neg, PropForm.eval_and, Bool.not_eq_true', Bool.and_eq_false_iff]
      by_cases hvT : (partitionTheory ℋ).eval v = true
      · have hb := (PropForm.semanticEntails_iff.mp hbot) v
          (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hvT)
        simp only [PropForm.eval_neg, Bool.not_eq_true'] at hb
        exact Or.inl hb
      · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr hvT))
    have h1 : ∀ H ∈ ℋ, alphaReject P (fun _ ↦ id) thresh ℋ {φ} H = 1 := fun H hH ↦ by
      rw [alphaReject_singleton, alphaSingleReject_eq_of_le]
      · simp [condProb_def, hnum0 H]
      · simp only [id_eq, condProb_def, hnum0 H, zero_div]; exact (hα H hH).1
    rw [mem_maxh_iff]; refine ⟨by simp [ℋ], by simp [h1 0 (by simp [ℋ])], fun H' hH' _ ↦ ?_⟩
    rw [h1 0 (by simp [ℋ]), h1 H' hH']
  exact ⟨ℋ, 𝒟, P, thresh, φ, rfl, rfl, hP, hPT, hPv, hPth, hα,
    lReject_isAdditiveDegreeOfRejection ℋ 𝒟 P hPv hPT,
    alphaReject_id_isAdditiveDegreeOfRejection ℋ 𝒟 P thresh hPth hα,
    hφin, hφin, hbot,
    fun h ↦ hnot0 (rjConseq_iff.mp (prjConseq_iff.mp h) 0 h0max_l),
    fun h ↦ hnot0 (rjConseq_iff.mp (arjConseq_iff.mp h) 0 h0max_a)⟩

end SystemRulesPRJAndARJ

section InvalidRulesForARJ

private def arjVal (h : Fin 2) (b2 b3 : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => h == 0
  | ⟨1, _⟩ => h == 1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3

private noncomputable def arjWeights : List ((Fin 4 → Bool) × ℝ) :=
  [ (arjVal 0 true  true,  2 / 20), (arjVal 0 false true,  8 / 20),
    (arjVal 1 true  true,  1 / 20), (arjVal 1 true  false, 4 / 20),
    (arjVal 1 false true,  5 / 20) ]

private lemma fin4_mem_01 {H : Fin 4} (hH : H ∈ ({0, 1} : Finset (Fin 4))) : H = 0 ∨ H = 1 := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hH

private lemma arjVal_partitionTheory (h : Fin 2) (b2 b3 : Bool) :
    (partitionTheory ({0, 1} : Finset (Fin 4))).eval (arjVal h b2 b3) = true := by
  rw [eval_partitionTheory_iff]
  rcases fin2_cases h with rfl | rfl
  · refine ⟨0, ⟨by simp, rfl⟩, fun H ⟨hH, hvH⟩ ↦ ?_⟩
    rcases fin4_mem_01 hH with rfl | rfl <;> simp [arjVal] at hvH ⊢
  · refine ⟨1, ⟨by simp, rfl⟩, fun H ⟨hH, hvH⟩ ↦ ?_⟩
    rcases fin4_mem_01 hH with rfl | rfl <;> simp [arjVal] at hvH ⊢

private lemma maxh_fin4_singleton (r : Multiset (PropForm (Fin 4)) → Fin 4 → ℝ≥0∞)
    (Δ : Multiset (PropForm (Fin 4))) {k : Fin 4} (hk : k ∈ ({0, 1} : Finset (Fin 4)))
    (hfin : r Δ k ≠ ⊤) (hlt : ∀ H ∈ ({0, 1} : Finset (Fin 4)), H ≠ k → r Δ k < r Δ H) :
    maxh ({0, 1} : Finset (Fin 4)) r Δ = {k} := by
  ext H; rw [mem_maxh_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hH, _, hmin⟩; by_contra hne
    exact not_le_of_gt (hlt H hH hne) (hmin k hk hfin)
  · rintro rfl; refine ⟨hk, hfin, fun H' hH' _ ↦ ?_⟩
    by_cases heq : H' = H
    · exact heq ▸ le_rfl
    · exact (hlt H' hH' heq).le

/-- Proposition `\Fourthprop`: neither $(\mathrm{AND})_l$ nor $(\mathrm{AND})_l^{\mathrm{con}}$
holds for `arjConseq`, witnessed on `Fin 4` with `ℋ = {0, 1}`, `𝒟 = {2, 3}`, `γ = .var 2`,
`δ = (.var 2).neg.or (.var 3)`, `thresh = 3 / 10`, and `t = fun _ ↦ id`. -/
theorem arj_not_and_left_and_and_left_con :
    ∃ (ℋ 𝒟 : Finset (Fin 4)) (P : PropForm (Fin 4) → ℝ)
      (t : Fin 4 → PropForm (Fin 4) → PropForm (Fin 4)) (thresh : Fin 4 → ℝ)
      (γ δ : PropForm (Fin 4)),
      ℋ = {0, 1} ∧ 𝒟 = {2, 3} ∧ IsProbFunc P ∧ P (partitionTheory ℋ) = 1 ∧
      (∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H))) ∧
      (∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1) ∧
      (∀ H, IsFormulaClosureOp (t H)) ∧ (∀ H, IsTCompatibleClosureOp ℋ 𝒟 (t H)) ∧
      IsAdditiveDegreeOfRejection ℋ 𝒟 (alphaReject P t thresh ℋ) ∧
      InLang ↑𝒟 γ ∧ InLang ↑𝒟 δ ∧ PropForm.SemanticEntails {γ.neg, δ.neg} .bot ∧
      (arjConseq P t thresh ℋ {γ, δ} (.var 1) ∧
        ¬ arjConseq P t thresh ℋ {γ.and δ} (.var 1)) ∧
      (arjConseq P t thresh ℋ {γ.and δ} (.var 0) ∧
        ¬ arjConseq P t thresh ℋ {γ, δ} (.var 0)) := by
  let ℋ : Finset (Fin 4) := {0, 1}
  let 𝒟 : Finset (Fin 4) := {2, 3}
  let P : PropForm (Fin 4) → ℝ := valuationProb arjWeights
  let t : Fin 4 → PropForm (Fin 4) → PropForm (Fin 4) := fun _ ↦ id
  let thresh : Fin 4 → ℝ := fun _ ↦ 3 / 10
  let γ : PropForm (Fin 4) := PropForm.var 2
  let δ : PropForm (Fin 4) := (PropForm.var 2).neg.or (.var 3)
  have hP : IsProbFunc P := valuationProb_isProbFunc
    (fun p hp ↦ by
      simp only [arjWeights, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by simp [arjWeights]; norm_num)
  have hPT : P (partitionTheory ℋ) = 1 := by
    simp only [P, ℋ, arjWeights, valuationProb_cons, valuationProb_nil, arjVal_partitionTheory,
      ↓reduceIte]; norm_num
  have hP0 : P ((partitionTheory ℋ).and (.var 0)) = 1 / 2 := by
    simp [P, ℋ, arjWeights, arjVal_partitionTheory, arjVal]; norm_num
  have hP1 : P ((partitionTheory ℋ).and (.var 1)) = 1 / 2 := by
    simp [P, ℋ, arjWeights, arjVal_partitionTheory, arjVal]; norm_num
  have hpos : ∀ H ∈ ℋ, 0 < P ((partitionTheory ℋ).and (.var H)) := fun H hH ↦ by
    rcases fin4_mem_01 hH with rfl | rfl <;> simp [hP0, hP1]
  have hα : ∀ H ∈ ℋ, 0 ≤ thresh H ∧ thresh H < 1 := fun _ _ ↦
    ⟨by dsimp [thresh]; norm_num, by dsimp [thresh]; norm_num⟩
  have hadd := alphaReject_id_isAdditiveDegreeOfRejection ℋ 𝒟 P thresh hpos hα
  have hγ : InLang ↑𝒟 γ := inLang_var (by simp [𝒟])
  have hδ : InLang ↑𝒟 δ :=
    inLang_or (inLang_neg (inLang_var (by simp [𝒟]))) (inLang_var (by simp [𝒟]))
  have hinc : PropForm.SemanticEntails {γ.neg, δ.neg} .bot := by
    rw [PropForm.semanticEntails_iff]; intro v hv
    have hvγ := (PropForm.satisfiesTheory_iff.mp hv) γ.neg (Set.mem_insert _ _)
    have hvδ := (PropForm.satisfiesTheory_iff.mp hv) δ.neg
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [γ, δ, PropForm.eval_neg, PropForm.eval_or, PropForm.eval_var, Bool.not_eq_true',
      Bool.or_eq_false_iff, Bool.not_eq_false'] at hvγ hvδ
    rw [hvγ] at hvδ; exact Bool.noConfusion hvδ.1
  have hrγ0 : alphaReject P t thresh ℋ {γ} 0 = ENNReal.ofReal (8 / 10) := by
    have hp : condProb P (t 0 γ) ((partitionTheory ℋ).and (.var 0)) = 2 / 10 := by
      rw [condProb_def, hP0, show P ((t 0 γ).and ((partitionTheory ℋ).and (.var 0))) = 2 / 20 by
        simp [P, ℋ, t, γ, arjWeights, arjVal_partitionTheory, arjVal]]
      norm_num
    rw [alphaReject_singleton, alphaSingleReject_eq_of_le _ _ _ _ _ _
      (by rw [hp]; dsimp [thresh]; norm_num), hp]; congr 1; norm_num
  have hrγ1 : alphaReject P t thresh ℋ {γ} 1 = 0 := by
    rw [alphaReject_singleton]
    refine alphaSingleReject_eq_zero_of_gt _ _ _ _ _ _ ?_
    rw [condProb_def, hP1, show P ((t 1 γ).and ((partitionTheory ℋ).and (.var 1))) = 5 / 20 by
      simp [P, ℋ, t, γ, arjWeights, arjVal_partitionTheory, arjVal]; norm_num]
    dsimp [thresh]; norm_num
  have hrδ0 : alphaReject P t thresh ℋ {δ} 0 = 0 := by
    rw [alphaReject_singleton]
    refine alphaSingleReject_eq_zero_of_gt _ _ _ _ _ _ ?_
    rw [condProb_def, hP0, show P ((t 0 δ).and ((partitionTheory ℋ).and (.var 0))) = 10 / 20 by
      simp [P, ℋ, t, δ, arjWeights, arjVal_partitionTheory, arjVal]; norm_num]
    dsimp [thresh]; norm_num
  have hrδ1 : alphaReject P t thresh ℋ {δ} 1 = 0 := by
    rw [alphaReject_singleton]
    refine alphaSingleReject_eq_zero_of_gt _ _ _ _ _ _ ?_
    rw [condProb_def, hP1, show P ((t 1 δ).and ((partitionTheory ℋ).and (.var 1))) = 6 / 20 by
      simp [P, ℋ, t, δ, arjWeights, arjVal_partitionTheory, arjVal]; norm_num]
    dsimp [thresh]; norm_num
  have hpair0 : alphaReject P t thresh ℋ {γ, δ} 0 = ENNReal.ofReal (8 / 10) := by
    rw [Multiset.insert_eq_cons, alphaReject_cons, ← alphaReject_singleton, hrγ0, hrδ0, add_zero]
  have hpair1 : alphaReject P t thresh ℋ {γ, δ} 1 = 0 := by
    rw [Multiset.insert_eq_cons, alphaReject_cons, ← alphaReject_singleton, hrγ1, hrδ1, add_zero]
  have hmax_pair : maxh ℋ (alphaReject P t thresh ℋ) {γ, δ} = {1} := by
    refine maxh_fin4_singleton (alphaReject P t thresh ℋ) {γ, δ} (by simp)
      (alphaReject_ne_top _ _ _ _ _ _) fun H hH hne ↦ ?_
    rcases fin4_mem_01 hH with rfl | rfl
    · rw [hpair1, hpair0]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    · exact absurd rfl hne
  have hand0 : alphaReject P t thresh ℋ {γ.and δ} 0 = ENNReal.ofReal (8 / 10) := by
    have hp : condProb P (t 0 (γ.and δ)) ((partitionTheory ℋ).and (.var 0)) = 2 / 10 := by
      rw [condProb_def, hP0, show P ((t 0 (γ.and δ)).and ((partitionTheory ℋ).and (.var 0))) =
        2 / 20 by simp [P, ℋ, t, γ, δ, arjWeights, arjVal_partitionTheory, arjVal]]
      norm_num
    rw [alphaReject_singleton, alphaSingleReject_eq_of_le _ _ _ _ _ _
      (by rw [hp]; dsimp [thresh]; norm_num), hp]; congr 1; norm_num
  have hand1 : alphaReject P t thresh ℋ {γ.and δ} 1 = ENNReal.ofReal (9 / 10) := by
    have hp : condProb P (t 1 (γ.and δ)) ((partitionTheory ℋ).and (.var 1)) = 1 / 10 := by
      rw [condProb_def, hP1, show P ((t 1 (γ.and δ)).and ((partitionTheory ℋ).and (.var 1))) =
        1 / 20 by simp [P, ℋ, t, γ, δ, arjWeights, arjVal_partitionTheory, arjVal]]
      norm_num
    rw [alphaReject_singleton, alphaSingleReject_eq_of_le _ _ _ _ _ _
      (by rw [hp]; dsimp [thresh]; norm_num), hp]; congr 1; norm_num
  have hmax_and : maxh ℋ (alphaReject P t thresh ℋ) {γ.and δ} = {0} := by
    refine maxh_fin4_singleton (alphaReject P t thresh ℋ) {γ.and δ} (by simp)
      (alphaReject_ne_top _ _ _ _ _ _) fun H hH hne ↦ ?_
    rcases fin4_mem_01 hH with rfl | rfl
    · exact absurd rfl hne
    · rw [hand0, hand1]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hcon_pair_1 : arjConseq P t thresh ℋ {γ, δ} (.var 1) := by
    rw [arjConseq_iff, rjConseq_iff, hmax_pair]; intro H hH; rw [Finset.mem_singleton.mp hH]
    exact PropForm.semanticEntails_iff.mpr fun v hv ↦
      (PropForm.satisfiesTheory_iff.mp hv) (.var 1)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hnot_and_1 : ¬ arjConseq P t thresh ℋ {γ.and δ} (.var 1) := by
    rw [arjConseq_iff, rjConseq_iff, hmax_and]; intro h
    have hv := (PropForm.semanticEntails_iff.mp (h 0 (Finset.mem_singleton_self 0)))
      (hypValuation 0) (satisfiesTheory_hypValuation (by simp [ℋ]))
    rw [PropForm.eval_var, hypValuation_apply_eq_true_iff] at hv; exact absurd hv (by decide)
  have hcon_and_0 : arjConseq P t thresh ℋ {γ.and δ} (.var 0) := by
    rw [arjConseq_iff, rjConseq_iff, hmax_and]; intro H hH; rw [Finset.mem_singleton.mp hH]
    exact PropForm.semanticEntails_iff.mpr fun v hv ↦
      (PropForm.satisfiesTheory_iff.mp hv) (.var 0)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hnot_pair_0 : ¬ arjConseq P t thresh ℋ {γ, δ} (.var 0) := by
    rw [arjConseq_iff, rjConseq_iff, hmax_pair]; intro h
    have hv := (PropForm.semanticEntails_iff.mp (h 1 (Finset.mem_singleton_self 1)))
      (hypValuation 1) (satisfiesTheory_hypValuation (by simp [ℋ]))
    rw [PropForm.eval_var, hypValuation_apply_eq_true_iff] at hv; exact absurd hv (by decide)
  exact ⟨ℋ, 𝒟, P, t, thresh, γ, δ, rfl, rfl, hP, hPT, hpos, hα,
    fun _ ↦ id_isFormulaClosureOp, fun _ ↦ id_isTCompatibleClosureOp ℋ 𝒟,
    hadd, hγ, hδ, hinc, ⟨hcon_pair_1, hnot_and_1⟩, ⟨hcon_and_0, hnot_pair_0⟩⟩

end InvalidRulesForARJ

end Papers.arxiv_2408_12346
