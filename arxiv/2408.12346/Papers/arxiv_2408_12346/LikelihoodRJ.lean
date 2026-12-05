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

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_12346.Defs

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Probability Functions and Likelihood RJ-Consequence (`arXiv:2408.12346v1`, Section 3.1–3.2)

Finitely additive probability functions on `PropForm α`, conditional probabilities on strictly
positive-probability conditions, maximal-likelihood rejection degrees `lReject`, the resulting
consequence relation `prjConseq`, its inference rules `(AND)_l` and `(AND)_l^{con}`, and the
failure of `(XOR)` and `(OR)`, formalized under standard Lean axioms from Sections 3.1–3.2 of
Paolo Baldi, Esther Anna Corsi, and Hykel Hosni, *A logical framework for data-driven reasoning*
(`arXiv:2408.12346v1`, <https://arxiv.org/abs/2408.12346>).

## Main declarations

* `Papers.«arxiv-2408.12346».IsProbFunc`, `Papers.«arxiv-2408.12346».valuationProb`,
  `Papers.«arxiv-2408.12346».valuationProb_isProbFunc`, `Papers.«arxiv-2408.12346».condProb`,
  `Papers.«arxiv-2408.12346».condProb_neg`, `Papers.«arxiv-2408.12346».condProb_mono`,
  `Papers.«arxiv-2408.12346».condProb_or_of_disjoint`.
* `Papers.«arxiv-2408.12346».lSingleReject`, `Papers.«arxiv-2408.12346».lReject`,
  `Papers.«arxiv-2408.12346».prjConseq`,
  `Papers.«arxiv-2408.12346».mem_maxh_lReject_singleton_iff`.
* `Papers.«arxiv-2408.12346».exists_probFunc_lReject_not_isDegreeOfRejection`,
  `Papers.«arxiv-2408.12346».lReject_isAdditiveDegreeOfRejection`,
  `Papers.«arxiv-2408.12346».lReject_isDegreeOfRejection`.
* `Papers.«arxiv-2408.12346».prj_rwe`, `Papers.«arxiv-2408.12346».prj_lle`,
  `Papers.«arxiv-2408.12346».prj_and`, `Papers.«arxiv-2408.12346».prj_and_left_iff`,
  `Papers.«arxiv-2408.12346».prj_and_left`, `Papers.«arxiv-2408.12346».prj_and_left_con`,
  `Papers.«arxiv-2408.12346».prj_satisfies_systemLRJ`.
* `Papers.«arxiv-2408.12346».prj_not_xor`, `Papers.«arxiv-2408.12346».prj_not_or`.

## Source correspondence

* `main.tex` (`\label{sec:prj}`, `\eqref{eq:conditional}`–
  `\eqref{eq:conditional-negation}`): `IsProbFunc`, `valuationProb`, `condProb`, `condProb_neg`,
  `condProb_mono`, `condProb_or_of_disjoint`.
* `main.tex` (`\label{sec:likelihood}`, `\eqref{eq:s}`,
  `\label{def:prj}`): `lSingleReject`, `lReject`, `prjConseq`, `mem_maxh_lReject_singleton_iff`.
* `main.tex` (`\label{prop:rl}`):
  `exists_probFunc_lReject_not_isDegreeOfRejection`, `lReject_isAdditiveDegreeOfRejection`,
  `lReject_isDegreeOfRejection`.
* `main.tex` (`\label{lemma:prj-soundness}`):
  `prj_rwe`, `prj_lle`, `prj_and`, `prj_and_left`, `prj_and_left_con`, `prj_satisfies_systemLRJ`.
* `main.tex` (`\label{sec:invalid-rules-for-prj}`,
  `\label{failsxor}`): `prj_not_xor`, `prj_not_or`.
-/

public section

namespace Papers.arxiv_2408_12346

open scoped ENNReal

universe u

section ProbabilityFunctions

variable {α : Type u}

/-- A finitely additive probability function $P : \mathrm{Fm} \to [0, 1]$ on propositional
formulas, normalized on tautologies and additive on classically incompatible formulas. -/
class IsProbFunc (P : PropForm α → ℝ) : Prop where
  /-- Every formula has nonnegative probability. -/
  nonneg : ∀ φ, 0 ≤ P φ
  /-- Every formula has probability at most `1`. -/
  le_one : ∀ φ, P φ ≤ 1
  /-- Every classical tautology has probability `1`. -/
  tautology : ∀ φ, PropForm.SemanticEntails ∅ φ → P φ = 1
  /-- Finite additivity on classically incompatible formulas. -/
  additive : ∀ φ θ, PropForm.SemanticEntails ∅ (φ.and θ).neg → P (φ.or θ) = P φ + P θ

private lemma entails_empty_of_forall {φ : PropForm α} (h : ∀ v : α → Bool, φ.eval v = true) :
    PropForm.SemanticEntails ∅ φ :=
  PropForm.semanticEntails_iff.mpr fun v _ ↦ h v

private lemma entails_singleton_of_imp {φ ψ : PropForm α}
    (h : ∀ v : α → Bool, φ.eval v = true → ψ.eval v = true) :
    PropForm.SemanticEntails {φ} ψ :=
  PropForm.semanticEntails_iff.mpr fun v hv ↦
    h v ((PropForm.satisfiesTheory_iff.mp hv) φ (Set.mem_singleton _))

/-- Complement law $P(\neg\varphi) = 1 - P(\varphi)$ for any probability function. -/
theorem prob_neg (P : PropForm α → ℝ) [IsProbFunc P] (φ : PropForm α) :
    P φ.neg = 1 - P φ := by
  have h1 : P (φ.or φ.neg) = 1 := IsProbFunc.tautology _ <|
    entails_empty_of_forall fun v ↦ by
      simp only [PropForm.eval_or, PropForm.eval_neg]; cases φ.eval v <;> rfl
  have h2 : P (φ.or φ.neg) = P φ + P φ.neg := IsProbFunc.additive φ φ.neg <|
    entails_empty_of_forall fun v ↦ by
      simp only [PropForm.eval_neg, PropForm.eval_and]; cases φ.eval v <;> rfl
  linarith

/-- Any formula whose negation is a classical tautology has probability `0`. -/
theorem prob_zero_of_entails_neg (P : PropForm α → ℝ) [IsProbFunc P] {φ : PropForm α}
    (h : PropForm.SemanticEntails ∅ φ.neg) : P φ = 0 := by
  linarith [IsProbFunc.tautology (P := P) _ h, prob_neg P φ]

/-- Contradiction `PropForm.bot` has probability `0`. -/
theorem prob_bot (P : PropForm α → ℝ) [IsProbFunc P] : P .bot = 0 :=
  prob_zero_of_entails_neg P (entails_empty_of_forall fun _ ↦ by simp)

/-- Truth `PropForm.top` has probability `1`. -/
theorem prob_top (P : PropForm α → ℝ) [IsProbFunc P] : P .top = 1 :=
  IsProbFunc.tautology .top (entails_empty_of_forall fun _ ↦ by simp)

/-- Monotonicity of probability functions under classical semantic entailment. -/
theorem prob_mono (P : PropForm α → ℝ) [IsProbFunc P] {φ ψ : PropForm α}
    (h : PropForm.SemanticEntails {φ} ψ) : P φ ≤ P ψ := by
  have hdisj : PropForm.SemanticEntails ∅ (φ.and ψ.neg).neg := entails_empty_of_forall fun v ↦ by
    simp only [PropForm.eval_neg, PropForm.eval_and]
    cases hφ : φ.eval v
    · rfl
    · have hψ := (PropForm.semanticEntails_iff.mp h) v
        (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hφ)
      simp [hψ]
  linarith [IsProbFunc.additive (P := P) φ ψ.neg hdisj, IsProbFunc.le_one (P := P) (φ.or ψ.neg),
    prob_neg P ψ]

/-- Classically equivalent formulas receive identical probability. -/
theorem prob_eq_of_equiv (P : PropForm α → ℝ) [IsProbFunc P] {φ ψ : PropForm α}
    (h₁ : PropForm.SemanticEntails {φ} ψ) (h₂ : PropForm.SemanticEntails {ψ} φ) :
    P φ = P ψ :=
  le_antisymm (prob_mono P h₁) (prob_mono P h₂)

private lemma prob_eq_of_eval_iff {P : PropForm α → ℝ} [IsProbFunc P] {φ ψ : PropForm α}
    (h : ∀ v : α → Bool, φ.eval v = true ↔ ψ.eval v = true) : P φ = P ψ :=
  prob_eq_of_equiv P (entails_singleton_of_imp fun v hv ↦ (h v).mp hv)
    (entails_singleton_of_imp fun v hv ↦ (h v).mpr hv)

/-- Conjoining a formula of probability `1` leaves probabilities unchanged. -/
theorem prob_and_eq_of_prob_eq_one (P : PropForm α → ℝ) [IsProbFunc P] {T : PropForm α}
    (hT : P T = 1) (φ : PropForm α) : P (φ.and T) = P φ := by
  have hsplit : P φ = P (φ.and T) + P (φ.and T.neg) := by
    calc P φ = P ((φ.and T).or (φ.and T.neg)) := prob_eq_of_eval_iff fun v ↦ by
          simp only [PropForm.eval_or, PropForm.eval_and, PropForm.eval_neg]
          cases φ.eval v <;> cases T.eval v <;> simp
      _ = P (φ.and T) + P (φ.and T.neg) := IsProbFunc.additive _ _ <|
          entails_empty_of_forall fun v ↦ by
            simp only [PropForm.eval_neg, PropForm.eval_and]
            cases φ.eval v <;> cases T.eval v <;> rfl
  have hle : P (φ.and T.neg) ≤ P T.neg := prob_mono P <| entails_singleton_of_imp fun v hv ↦ by
    simp only [PropForm.eval_and, Bool.and_eq_true] at hv; exact hv.2
  linarith [IsProbFunc.nonneg (P := P) (φ.and T.neg), prob_neg P T]

/-- Finitely supported valuation-weighted probability function on `PropForm α`, summing the
weights of all listed valuations satisfying a given formula. -/
def valuationProb (L : List ((α → Bool) × ℝ)) (φ : PropForm α) : ℝ :=
  (L.map fun p ↦ if φ.eval p.1 = true then p.2 else 0).sum

lemma valuationProb_def (L : List ((α → Bool) × ℝ)) (φ : PropForm α) :
    valuationProb L φ = (L.map fun p ↦ if φ.eval p.1 = true then p.2 else 0).sum := by rfl

@[simp, grind =] theorem valuationProb_nil (φ : PropForm α) :
    valuationProb ([] : List ((α → Bool) × ℝ)) φ = 0 := by rfl

@[simp, grind =] theorem valuationProb_cons (p : (α → Bool) × ℝ) (L : List ((α → Bool) × ℝ))
    (φ : PropForm α) :
    valuationProb (p :: L) φ = (if φ.eval p.1 = true then p.2 else 0) + valuationProb L φ := by rfl

private lemma valuationProb_nonneg {L : List ((α → Bool) × ℝ)}
    (hnn : ∀ p ∈ L, 0 ≤ p.2) (φ : PropForm α) : 0 ≤ valuationProb L φ := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [valuationProb_cons]
    have hp := hnn p List.mem_cons_self
    have hL := ih fun q hq ↦ hnn q (List.mem_cons_of_mem p hq)
    split_ifs <;> linarith

private lemma valuationProb_le_sum {L : List ((α → Bool) × ℝ)}
    (hnn : ∀ p ∈ L, 0 ≤ p.2) (φ : PropForm α) :
    valuationProb L φ ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [valuationProb_cons, List.map_cons, List.sum_cons]
    have hp := hnn p List.mem_cons_self
    have hL := ih fun q hq ↦ hnn q (List.mem_cons_of_mem p hq)
    split_ifs <;> linarith

private lemma valuationProb_eq_sum_of_forall {L : List ((α → Bool) × ℝ)} {φ : PropForm α}
    (h : ∀ p ∈ L, φ.eval p.1 = true) :
    valuationProb L φ = (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [valuationProb_cons, List.map_cons, List.sum_cons, h p List.mem_cons_self,
      ih fun q hq ↦ h q (List.mem_cons_of_mem p hq)]
    simp

private lemma valuationProb_additive_aux {L : List ((α → Bool) × ℝ)} {φ θ : PropForm α}
    (hdisj : ∀ v : α → Bool, (φ.and θ).neg.eval v = true) :
    valuationProb L (φ.or θ) = valuationProb L φ + valuationProb L θ := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [valuationProb_cons, valuationProb_cons, valuationProb_cons, ih]
    have hd := hdisj p.1
    simp only [PropForm.eval_neg, PropForm.eval_and] at hd
    simp only [PropForm.eval_or]
    cases hφ : φ.eval p.1 <;> cases hθ : θ.eval p.1 <;> simp [hφ, hθ] at hd ⊢ <;> linarith

/-- Any finite list of nonnegative valuation weights summing to `1` induces a valid
`IsProbFunc`. -/
theorem valuationProb_isProbFunc {L : List ((α → Bool) × ℝ)}
    (hnn : ∀ p ∈ L, 0 ≤ p.2) (hsum : (L.map Prod.snd).sum = 1) :
    IsProbFunc (valuationProb L) where
  nonneg := valuationProb_nonneg hnn
  le_one φ := hsum ▸ valuationProb_le_sum hnn φ
  tautology φ hφ := by
    rw [valuationProb_eq_sum_of_forall fun p _ ↦
      (PropForm.semanticEntails_iff.mp hφ) p.1 (PropForm.satisfiesTheory_iff.mpr fun _ h ↦ h.elim),
      hsum]
  additive φ θ hdisj := valuationProb_additive_aux fun v ↦
    (PropForm.semanticEntails_iff.mp hdisj) v (PropForm.satisfiesTheory_iff.mpr fun _ h ↦ h.elim)

/-- Conditional probability $P(\delta \mid \psi) = P(\delta \wedge \psi) / P(\psi)$, intended
for conditions $\psi$ with strictly positive probability $0 < P(\psi)$. -/
noncomputable def condProb (P : PropForm α → ℝ) (δ ψ : PropForm α) : ℝ :=
  P (δ.and ψ) / P ψ

lemma condProb_def (P : PropForm α → ℝ) (δ ψ : PropForm α) :
    condProb P δ ψ = P (δ.and ψ) / P ψ := by rfl

/-- Conditional probabilities under a positive-probability condition are nonnegative. -/
theorem condProb_nonneg (P : PropForm α → ℝ) [IsProbFunc P] {δ ψ : PropForm α}
    (hψ : 0 < P ψ) : 0 ≤ condProb P δ ψ :=
  div_nonneg (IsProbFunc.nonneg _) hψ.le

/-- Conditional probabilities under a positive-probability condition are at most `1`. -/
theorem condProb_le_one (P : PropForm α → ℝ) [IsProbFunc P] {δ ψ : PropForm α}
    (hψ : 0 < P ψ) : condProb P δ ψ ≤ 1 := by
  rw [condProb_def, div_le_one hψ]
  exact prob_mono P <| entails_singleton_of_imp fun v hv ↦ by
    simp only [PropForm.eval_and, Bool.and_eq_true] at hv; exact hv.2

/-- Conditional complement law $P(\neg\delta \mid \psi) = 1 - P(\delta \mid \psi)$ when
$0 < P(\psi)$. -/
theorem condProb_neg (P : PropForm α → ℝ) [IsProbFunc P] {δ ψ : PropForm α}
    (hψ : 0 < P ψ) : condProb P δ.neg ψ = 1 - condProb P δ ψ := by
  have hsum : P ψ = P (δ.and ψ) + P (δ.neg.and ψ) := by
    calc P ψ = P ((δ.and ψ).or (δ.neg.and ψ)) := prob_eq_of_eval_iff fun v ↦ by
          simp only [PropForm.eval_or, PropForm.eval_and, PropForm.eval_neg]
          cases δ.eval v <;> cases ψ.eval v <;> simp
      _ = P (δ.and ψ) + P (δ.neg.and ψ) := IsProbFunc.additive _ _ <|
          entails_empty_of_forall fun v ↦ by
            simp only [PropForm.eval_neg, PropForm.eval_and]
            cases δ.eval v <;> cases ψ.eval v <;> rfl
  rw [condProb_def, condProb_def, eq_sub_iff_add_eq, ← add_div, add_comm, ← hsum, div_self hψ.ne']

/-- Monotonicity of conditional probability modulo the conditioning formula $\psi$. -/
theorem condProb_mono (P : PropForm α → ℝ) [IsProbFunc P] {ψ γ δ : PropForm α}
    (hψ : 0 < P ψ) (h : PropForm.SemanticEntails {ψ, γ} δ) :
    condProb P γ ψ ≤ condProb P δ ψ := by
  rw [condProb_def, condProb_def]
  refine div_le_div_of_nonneg_right (prob_mono P <| entails_singleton_of_imp fun v hv ↦ ?_) hψ.le
  simp only [PropForm.eval_and, Bool.and_eq_true] at hv ⊢
  exact ⟨(PropForm.semanticEntails_iff.mp h) v (satisfies_pair hv.2 hv.1), hv.2⟩

/-- Formulas equivalent modulo $\psi$ receive equal conditional probability given $\psi$. -/
theorem condProb_eq_of_equiv (P : PropForm α → ℝ) [IsProbFunc P] {ψ γ δ : PropForm α}
    (hψ : 0 < P ψ) (h₁ : PropForm.SemanticEntails {ψ, γ} δ)
    (h₂ : PropForm.SemanticEntails {ψ, δ} γ) : condProb P γ ψ = condProb P δ ψ :=
  le_antisymm (condProb_mono P hψ h₁) (condProb_mono P hψ h₂)

/-- If $\{\psi\} \models \delta$ and $0 < P(\psi)$, then $P(\delta \mid \psi) = 1$. -/
theorem condProb_eq_one_of_entails (P : PropForm α → ℝ) [IsProbFunc P] {ψ δ : PropForm α}
    (hψ : 0 < P ψ) (h : PropForm.SemanticEntails {ψ} δ) : condProb P δ ψ = 1 := by
  have heq : P (δ.and ψ) = P ψ := prob_eq_of_eval_iff fun v ↦ by
    simp only [PropForm.eval_and, Bool.and_eq_true]
    exact ⟨And.right, fun hvψ ↦ ⟨(PropForm.semanticEntails_iff.mp h) v
      (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hvψ), hvψ⟩⟩
  rw [condProb_def, heq, div_self hψ.ne']

/-- If $\{\psi\} \models \neg\delta$ and $0 < P(\psi)$, then $P(\delta \mid \psi) = 0$. -/
theorem condProb_eq_zero_of_entails_neg (P : PropForm α → ℝ) [IsProbFunc P] {ψ δ : PropForm α}
    (hψ : 0 < P ψ) (h : PropForm.SemanticEntails {ψ} δ.neg) : condProb P δ ψ = 0 := by
  linarith [condProb_eq_one_of_entails P hψ h, condProb_neg P (δ := δ) hψ]

/-- Conditional finite additivity: if $\{\psi\} \models \neg(\delta \wedge \gamma)$ and
$0 < P(\psi)$, then $P(\delta \vee \gamma \mid \psi) = P(\delta \mid \psi) + P(\gamma \mid \psi)$.
-/
theorem condProb_or_of_disjoint (P : PropForm α → ℝ) [IsProbFunc P] {ψ δ γ : PropForm α}
    (hψ : 0 < P ψ) (hdisj : PropForm.SemanticEntails {ψ} (δ.and γ).neg) :
    condProb P (δ.or γ) ψ = condProb P δ ψ + condProb P γ ψ := by
  have hdist : P ((δ.or γ).and ψ) = P ((δ.and ψ).or (γ.and ψ)) := prob_eq_of_eval_iff fun v ↦ by
    simp only [PropForm.eval_or, PropForm.eval_and]
    cases δ.eval v <;> cases γ.eval v <;> cases ψ.eval v <;> simp
  have hinc : PropForm.SemanticEntails ∅ ((δ.and ψ).and (γ.and ψ)).neg :=
    entails_empty_of_forall fun v ↦ by
      simp only [PropForm.eval_neg, PropForm.eval_and]
      cases hvψ : ψ.eval v
      · simp
      · have hd := (PropForm.semanticEntails_iff.mp hdisj) v
          (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hvψ)
        simp only [PropForm.eval_neg, PropForm.eval_and] at hd
        cases hδ : δ.eval v <;> cases hγ : γ.eval v <;> simp [hδ, hγ] at hd ⊢
  have hnum : P ((δ.or γ).and ψ) = P (δ.and ψ) + P (γ.and ψ) :=
    hdist.trans (IsProbFunc.additive _ _ hinc)
  rw [condProb_def, condProb_def, condProb_def, div_eq_iff hψ.ne', add_mul,
    div_mul_cancel₀ _ hψ.ne', div_mul_cancel₀ _ hψ.ne', hnum]

/-- Conditioning on $T \wedge \psi$ agrees with conditioning on $\psi$ whenever $P(T) = 1$. -/
theorem condProb_and_of_prob_eq_one (P : PropForm α → ℝ) [IsProbFunc P] {T : PropForm α}
    (hT : P T = 1) (δ ψ : PropForm α) :
    condProb P δ (T.and ψ) = condProb P δ ψ := by
  have hnum : P (δ.and (T.and ψ)) = P (δ.and ψ) := by
    rw [← prob_and_eq_of_prob_eq_one P hT (δ.and ψ)]
    exact prob_eq_of_eval_iff fun v ↦ by
      simp only [PropForm.eval_and]; cases δ.eval v <;> cases T.eval v <;> cases ψ.eval v <;> simp
  have hden : P (T.and ψ) = P ψ := by
    rw [← prob_and_eq_of_prob_eq_one P hT ψ]
    exact prob_eq_of_eval_iff fun v ↦ by
      simp only [PropForm.eval_and]; cases T.eval v <;> cases ψ.eval v <;> simp
  rw [condProb_def, condProb_def, hnum, hden]

end ProbabilityFunctions

section LikelihoodRejection

variable {α : Type u}

/-- Single-datum maximal-likelihood rejection degree $r^l_\delta(H) = P(\neg\delta \mid H)$
embedded into `ℝ≥0∞`. -/
noncomputable def lSingleReject (P : PropForm α → ℝ) (δ : PropForm α) (H : α) : ℝ≥0∞ :=
  ENNReal.ofReal (condProb P δ.neg (.var H))

lemma lSingleReject_def (P : PropForm α → ℝ) (δ : PropForm α) (H : α) :
    lSingleReject P δ H = ENNReal.ofReal (condProb P δ.neg (.var H)) := by rfl

theorem lSingleReject_ne_top (P : PropForm α → ℝ) (δ : PropForm α) (H : α) :
    lSingleReject P δ H ≠ ⊤ := by
  rw [lSingleReject_def]; exact ENNReal.ofReal_ne_top

/-- Additive multiset maximal-likelihood rejection degree
$r^l_\Delta(H) = \sum_{\delta \in \Delta} r^l_\delta(H)$. -/
noncomputable def lReject (P : PropForm α → ℝ) (Δ : Multiset (PropForm α)) (H : α) : ℝ≥0∞ :=
  (Δ.map fun δ ↦ lSingleReject P δ H).sum

lemma lReject_def (P : PropForm α → ℝ) (Δ : Multiset (PropForm α)) (H : α) :
    lReject P Δ H = (Δ.map fun δ ↦ lSingleReject P δ H).sum := by rfl

@[simp, grind =] theorem lReject_zero (P : PropForm α → ℝ) (H : α) :
    lReject P 0 H = 0 := by rw [lReject_def]; simp

@[simp, grind =] theorem lReject_singleton (P : PropForm α → ℝ) (δ : PropForm α) (H : α) :
    lReject P {δ} H = lSingleReject P δ H := by rw [lReject_def]; simp

@[simp, grind =] theorem lReject_cons (P : PropForm α → ℝ) (δ : PropForm α)
    (Δ : Multiset (PropForm α)) (H : α) :
    lReject P (δ ::ₘ Δ) H = lSingleReject P δ H + lReject P Δ H := by
  rw [lReject_def, lReject_def]; simp

theorem lReject_add (P : PropForm α → ℝ) (Δ₁ Δ₂ : Multiset (PropForm α)) (H : α) :
    lReject P (Δ₁ + Δ₂) H = lReject P Δ₁ H + lReject P Δ₂ H := by
  rw [lReject_def, lReject_def, lReject_def]; simp

/-- Every multiset maximal-likelihood rejection degree is finite. -/
theorem lReject_ne_top (P : PropForm α → ℝ) (Δ : Multiset (PropForm α)) (H : α) :
    lReject P Δ H ≠ ⊤ := by
  induction Δ using Multiset.induction_on with
  | empty => simp
  | cons δ Δ ih =>
    rw [lReject_cons, ENNReal.add_ne_top]; exact ⟨lSingleReject_ne_top P δ H, ih⟩

/-- Likelihood RJ-consequence relation $\Delta \mid\hspace{-2.4pt}\sim_{lRJ} \varphi$:
blueprint RJ-consequence instantiated with `lReject P`. -/
def prjConseq (ℋ : Finset α) (P : PropForm α → ℝ) (Δ : Multiset (PropForm α))
    (φ : PropForm α) : Prop :=
  rjConseq ℋ (lReject P) Δ φ

lemma prjConseq_def (ℋ : Finset α) (P : PropForm α → ℝ) (Δ : Multiset (PropForm α))
    (φ : PropForm α) :
    prjConseq ℋ P Δ φ = rjConseq ℋ (lReject P) Δ φ := by rfl

@[simp, grind =] theorem prjConseq_iff {ℋ : Finset α} {P : PropForm α → ℝ}
    {Δ : Multiset (PropForm α)} {φ : PropForm α} :
    prjConseq ℋ P Δ φ ↔ rjConseq ℋ (lReject P) Δ φ := Iff.rfl

/-- Maximum-likelihood characterization: for a single datum $\delta$, least-rejected hypotheses
under `lReject P` are precisely the hypotheses maximizing $P(\delta \mid H)$. -/
theorem mem_maxh_lReject_singleton_iff {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) (δ : PropForm α) (H₁ : α) :
    H₁ ∈ maxh ℋ (lReject P) {δ} ↔
      H₁ ∈ ℋ ∧ ∀ H₂ ∈ ℋ, condProb P δ (.var H₂) ≤ condProb P δ (.var H₁) := by
  rw [mem_maxh_iff]
  constructor
  · rintro ⟨h₁, _, hmin⟩
    refine ⟨h₁, fun H₂ h₂ ↦ ?_⟩
    have hle := hmin H₂ h₂ (lReject_ne_top P {δ} H₂)
    rw [lReject_singleton, lReject_singleton, lSingleReject_def, lSingleReject_def,
      ENNReal.ofReal_le_ofReal_iff (condProb_nonneg P (hpos H₂ h₂)),
      condProb_neg P (hpos H₁ h₁), condProb_neg P (hpos H₂ h₂)] at hle
    linarith
  · rintro ⟨h₁, hmax⟩
    refine ⟨h₁, lReject_ne_top P {δ} H₁, fun H₂ h₂ _ ↦ ?_⟩
    rw [lReject_singleton, lReject_singleton, lSingleReject_def, lSingleReject_def,
      ENNReal.ofReal_le_ofReal_iff (condProb_nonneg P (hpos H₂ h₂)),
      condProb_neg P (hpos H₁ h₁), condProb_neg P (hpos H₂ h₂)]
    linarith [hmax H₂ h₂]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

/-- Source erratum counterexample: without requiring $P(T(\mathcal{H})) = 1$, a finitely additive
probability function $P$ with strictly positive hypothesis probabilities can fail to make
`lReject P` a blueprint degree of rejection on $\mathcal{H} = \mathcal{D} = \{0, 1\}$. -/
theorem exists_probFunc_lReject_not_isDegreeOfRejection :
    ∃ (ℋ 𝒟 : Finset (Fin 2)) (P : PropForm (Fin 2) → ℝ),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1} ∧ IsProbFunc P ∧ (∀ H ∈ ℋ, 0 < P (.var H)) ∧
      0 < P (partitionTheory ℋ) ∧ P (partitionTheory ℋ) < 1 ∧
      ¬ IsDegreeOfRejection ℋ 𝒟 (lReject P) := by
  let ℋ : Finset (Fin 2) := {0, 1}
  let vBoth : Fin 2 → Bool := fun _ ↦ true
  let v0 : Fin 2 → Bool := fun i ↦ i == 0
  let v1 : Fin 2 → Bool := fun i ↦ i == 1
  let L : List ((Fin 2 → Bool) × ℝ) := [(vBoth, 1 / 2), (v0, 1 / 4), (v1, 1 / 4)]
  let P : PropForm (Fin 2) → ℝ := valuationProb L
  have hP : IsProbFunc P := valuationProb_isProbFunc
    (fun p hp ↦ by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num)
    (by simp [L]; norm_num)
  have hP0 : P (.var 0) = 3 / 4 := by simp [P, L, vBoth, v0, v1]; norm_num
  have hP1 : P (.var 1) = 3 / 4 := by simp [P, L, vBoth, v0, v1]; norm_num
  have hpos : ∀ H ∈ ℋ, 0 < P (.var H) := fun H _ ↦ by
    rcases fin2_cases H with rfl | rfl <;> simp [hP0, hP1]
  have hvBothT : (partitionTheory ℋ).eval vBoth = false := by
    cases h : (partitionTheory ℋ).eval vBoth
    · rfl
    · obtain ⟨_, _, huniq⟩ := (eval_partitionTheory_iff ℋ vBoth).mp h
      exact absurd ((huniq 0 ⟨by simp [ℋ], rfl⟩).trans (huniq 1 ⟨by simp [ℋ], rfl⟩).symm)
        (by decide)
  have hv0T : (partitionTheory ℋ).eval v0 = true := by
    rw [eval_partitionTheory_iff]
    refine ⟨0, ⟨by simp [ℋ], rfl⟩, fun H ⟨_, hH⟩ ↦ ?_⟩
    rcases fin2_cases H with rfl | rfl <;> simp [v0] at hH ⊢
  have hv1T : (partitionTheory ℋ).eval v1 = true := by
    rw [eval_partitionTheory_iff]
    refine ⟨1, ⟨by simp [ℋ], rfl⟩, fun H ⟨_, hH⟩ ↦ ?_⟩
    rcases fin2_cases H with rfl | rfl <;> simp [v1] at hH ⊢
  have hPT : P (partitionTheory ℋ) = 1 / 2 := by simp [P, L, hvBothT, hv0T, hv1T]; norm_num
  refine ⟨ℋ, ℋ, P, rfl, rfl, hP, hpos, by rw [hPT]; norm_num, by rw [hPT]; norm_num, ?_⟩
  intro hdeg
  have hzero := hdeg.zero_of_entails
    (inLang_neg (inLang_var (by simp [ℋ] : (1 : Fin 2) ∈ (↑ℋ : Set (Fin 2))))) 0
    (by simp [ℋ]) (t_entails_neg_of_ne (by simp [ℋ]) (by simp [ℋ]) (by decide))
  rw [lReject_singleton, lSingleReject_def, condProb_def] at hzero
  have hnum : P ((PropForm.var 1).neg.neg.and (PropForm.var 0)) = 1 / 2 := by
    simp [P, L, vBoth, v0, v1]
  rw [hnum, hP0] at hzero
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) / (3 / 4 : ℝ))).ne' hzero

/-- Repaired characterization of likelihood rejection: whenever $P$ is a probability function
satisfying $P(T(\mathcal{H})) = 1$ and $0 < P(H)$ for all $H \in \mathcal{H}$, `lReject P` is an
additive degree of rejection. -/
theorem lReject_isAdditiveDegreeOfRejection (ℋ 𝒟 : Finset α) (P : PropForm α → ℝ)
    [IsProbFunc P] (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) (hT : P (partitionTheory ℋ) = 1) :
    IsAdditiveDegreeOfRejection ℋ 𝒟 (lReject P) where
  antitone_mod := by
    intro γ δ _ _ hγδ H hH
    rw [lReject_singleton, lReject_singleton, lSingleReject_def, lSingleReject_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [condProb_def, condProb_def]
    refine div_le_div_of_nonneg_right ?_ (hpos H hH).le
    rw [← prob_and_eq_of_prob_eq_one P hT (δ.neg.and (.var H)),
      ← prob_and_eq_of_prob_eq_one P hT (γ.neg.and (.var H))]
    refine prob_mono P <| entails_singleton_of_imp fun v h ↦ ?_
    simp only [PropForm.eval_and, PropForm.eval_neg, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨⟨?_, h.1.2⟩, h.2⟩
    cases hγ : γ.eval v
    · rfl
    · have hδ := (PropForm.semanticEntails_iff.mp hγδ) v (satisfies_pair h.2 hγ)
      rw [hδ] at h; exact Bool.noConfusion h.1.1
  zero_of_entails := by
    intro δ _ H _ hδ
    rw [lReject_singleton, lSingleReject_def, condProb_def]
    have hnum : P (δ.neg.and (.var H)) = 0 := by
      rw [← prob_and_eq_of_prob_eq_one P hT (δ.neg.and (.var H))]
      refine prob_zero_of_entails_neg P <| entails_empty_of_forall fun v ↦ ?_
      simp only [PropForm.eval_neg, PropForm.eval_and, Bool.not_eq_true', Bool.and_eq_false_iff,
        Bool.not_eq_false']
      by_cases hvT : (partitionTheory ℋ).eval v = true
      · by_cases hvH : v H = true
        · exact Or.inl (Or.inl ((PropForm.semanticEntails_iff.mp hδ) v (satisfies_pair hvT hvH)))
        · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hvH))
      · exact Or.inr (Bool.eq_false_iff.mpr hvT)
    rw [hnum, zero_div, ENNReal.ofReal_zero]
  pos_of_entails_neg := by
    intro δ _ H hH hδ
    rw [lReject_singleton, lSingleReject_def, condProb_def]
    have hnum : P (δ.neg.and (.var H)) = P (.var H) := by
      rw [← prob_and_eq_of_prob_eq_one P hT (δ.neg.and (.var H)),
        ← prob_and_eq_of_prob_eq_one P hT (.var H)]
      refine prob_eq_of_eval_iff fun v ↦ ?_
      simp only [PropForm.eval_and, PropForm.eval_neg, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨?_, h.1⟩, h.2⟩⟩
      cases hvδ : δ.eval v
      · rfl
      · have hHn := (PropForm.semanticEntails_iff.mp hδ) v (satisfies_pair h.2 hvδ)
        simp only [PropForm.eval_neg, h.1] at hHn; exact Bool.noConfusion hHn
    rw [hnum, div_self (hpos H hH).ne', ENNReal.ofReal_one]
    exact zero_lt_one
  sum_eq := by
    intro Δ _ H _
    rw [lReject_def]
    congr 1; exact Multiset.map_congr rfl fun δ _ ↦ (lReject_singleton P δ H).symm

/-- Under $P(T(\mathcal{H})) = 1$ and $0 < P(H)$ for all $H \in \mathcal{H}$, `lReject P` is a
blueprint degree of rejection. -/
theorem lReject_isDegreeOfRejection (ℋ 𝒟 : Finset α) (P : PropForm α → ℝ)
    [IsProbFunc P] (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) (hT : P (partitionTheory ℋ) = 1) :
    IsDegreeOfRejection ℋ 𝒟 (lReject P) :=
  let _ := lReject_isAdditiveDegreeOfRejection ℋ 𝒟 P hpos hT
  IsAdditiveDegreeOfRejection.toIsDegreeOfRejection ℋ 𝒟 (lReject P)

/-- Right weakening `(RWE)` for likelihood RJ-consequence. -/
theorem prj_rwe {ℋ : Finset α} {P : PropForm α → ℝ} {Δ : Multiset (PropForm α)}
    {φ ψ : PropForm α} (h₁ : prjConseq ℋ P Δ φ) (h₂ : PropForm.SemanticEntails {φ} ψ) :
    prjConseq ℋ P Δ ψ := by
  rw [prjConseq_iff, rjConseq_iff] at h₁ ⊢
  exact fun H hH ↦ entails_trans_theory (h₁ H hH) (entails_mono_singleton h₂)

/-- Conjunction introduction on the right `(AND)` for likelihood RJ-consequence. -/
theorem prj_and {ℋ : Finset α} {P : PropForm α → ℝ} {Δ : Multiset (PropForm α)}
    {φ ψ : PropForm α} (h₁ : prjConseq ℋ P Δ φ) (h₂ : prjConseq ℋ P Δ ψ) :
    prjConseq ℋ P Δ (φ.and ψ) := by
  rw [prjConseq_iff, rjConseq_iff] at h₁ h₂ ⊢
  intro H hH; rw [PropForm.semanticEntails_iff]; intro v hv
  rw [PropForm.eval_and, Bool.and_eq_true]
  exact ⟨(PropForm.semanticEntails_iff.mp (h₁ H hH)) v hv,
    (PropForm.semanticEntails_iff.mp (h₂ H hH)) v hv⟩

/-- Left logical equivalence `(LLE)` for likelihood RJ-consequence. -/
theorem prj_lle {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α}
    (hγδ : PropForm.SemanticEntails {γ} δ) (hδγ : PropForm.SemanticEntails {δ} γ)
    (h : prjConseq ℋ P (γ ::ₘ Δ) φ) : prjConseq ℋ P (δ ::ₘ Δ) φ := by
  have heq : ∀ H ∈ ℋ, lReject P (γ ::ₘ Δ) H = lReject P (δ ::ₘ Δ) H := by
    intro H _
    rw [lReject_cons, lReject_cons, lSingleReject_def, lSingleReject_def]
    congr 2; rw [condProb_def, condProb_def]; congr 1
    refine prob_eq_of_eval_iff fun v ↦ ?_
    simp only [PropForm.eval_and, PropForm.eval_neg, Bool.and_eq_true, Bool.not_eq_true']
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
    · cases hδ : δ.eval v
      · rfl
      · have hγ := (PropForm.semanticEntails_iff.mp hδγ) v
          (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hδ)
        rw [hγ] at h1; cases h1
    · cases hγ : γ.eval v
      · rfl
      · have hδ := (PropForm.semanticEntails_iff.mp hγδ) v
          (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hγ)
        rw [hδ] at h1; cases h1
  exact (rjConseq_iff_of_maxh_eq (maxh_eq_of_eq heq) φ).mpr h

/-- Equivalence of `(δ ∧ γ, Δ)` and `(δ, γ, Δ)` under `prjConseq` whenever `¬γ, ¬δ ⊨ ⊥`,
delivering both `(AND)_l` and `(AND)_l^{con}`. -/
theorem prj_and_left_iff {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) {Δ : Multiset (PropForm α)} {δ γ φ : PropForm α}
    (hinc : PropForm.SemanticEntails {γ.neg, δ.neg} .bot) :
    prjConseq ℋ P ((δ.and γ) ::ₘ Δ) φ ↔ prjConseq ℋ P (δ ::ₘ γ ::ₘ Δ) φ := by
  have hsingle : ∀ H ∈ ℋ,
      lSingleReject P (δ.and γ) H = lSingleReject P δ H + lSingleReject P γ H := by
    intro H hH
    rw [lSingleReject_def, lSingleReject_def, lSingleReject_def]
    have hdem : condProb P (δ.and γ).neg (.var H) = condProb P (δ.neg.or γ.neg) (.var H) := by
      rw [condProb_def, condProb_def]; congr 1
      exact prob_eq_of_eval_iff fun v ↦ by
        simp only [PropForm.eval_and, PropForm.eval_neg, PropForm.eval_or]
        cases δ.eval v <;> cases γ.eval v <;> cases v H <;> simp
    have hdisj : PropForm.SemanticEntails {.var H} (δ.neg.and γ.neg).neg :=
      entails_singleton_of_imp fun v _ ↦ by
        simp only [PropForm.eval_neg, PropForm.eval_and]
        cases hδ : δ.eval v <;> cases hγ : γ.eval v
        · have hbot := (PropForm.semanticEntails_iff.mp hinc) v
            (satisfies_pair (by simp [hγ]) (by simp [hδ]))
          simp at hbot
        · rfl
        · rfl
        · rfl
    rw [hdem, condProb_or_of_disjoint P (hpos H hH) hdisj,
      ENNReal.ofReal_add (condProb_nonneg P (hpos H hH)) (condProb_nonneg P (hpos H hH))]
  have heq : ∀ H ∈ ℋ, lReject P ((δ.and γ) ::ₘ Δ) H = lReject P (δ ::ₘ γ ::ₘ Δ) H := by
    intro H hH; rw [lReject_cons, lReject_cons, lReject_cons, hsingle H hH, add_assoc]
  exact (rjConseq_iff_of_maxh_eq (maxh_eq_of_eq heq) φ).symm

/-- Conjunction on the left `(AND)_l` for likelihood RJ-consequence. -/
theorem prj_and_left {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) {Δ : Multiset (PropForm α)} {δ γ φ : PropForm α}
    (hinc : PropForm.SemanticEntails {γ.neg, δ.neg} .bot)
    (h : prjConseq ℋ P (δ ::ₘ γ ::ₘ Δ) φ) : prjConseq ℋ P ((δ.and γ) ::ₘ Δ) φ :=
  (prj_and_left_iff P hpos hinc).mpr h

/-- Converse conjunction on the left `(AND)_l^{con}` for likelihood RJ-consequence. -/
theorem prj_and_left_con {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) {Δ : Multiset (PropForm α)} {δ γ φ : PropForm α}
    (hinc : PropForm.SemanticEntails {γ.neg, δ.neg} .bot)
    (h : prjConseq ℋ P ((δ.and γ) ::ₘ Δ) φ) : prjConseq ℋ P (δ ::ₘ γ ::ₘ Δ) φ :=
  (prj_and_left_iff P hpos hinc).mp h

/-- Soundness bundle for likelihood RJ-consequence: `(RWE)`, `(LLE)`, `(AND)`, `(AND)_l`, and
`(AND)_l^{con}` all hold whenever hypotheses have strictly positive probability. -/
theorem prj_satisfies_systemLRJ {ℋ : Finset α} (P : PropForm α → ℝ) [IsProbFunc P]
    (hpos : ∀ H ∈ ℋ, 0 < P (.var H)) :
    (∀ Δ φ ψ, prjConseq ℋ P Δ φ → PropForm.SemanticEntails {φ} ψ → prjConseq ℋ P Δ ψ) ∧
    (∀ Δ γ δ φ, PropForm.SemanticEntails {γ} δ → PropForm.SemanticEntails {δ} γ →
      prjConseq ℋ P (γ ::ₘ Δ) φ → prjConseq ℋ P (δ ::ₘ Δ) φ) ∧
    (∀ Δ φ ψ, prjConseq ℋ P Δ φ → prjConseq ℋ P Δ ψ → prjConseq ℋ P Δ (φ.and ψ)) ∧
    (∀ Δ δ γ φ, PropForm.SemanticEntails {γ.neg, δ.neg} .bot →
      prjConseq ℋ P (δ ::ₘ γ ::ₘ Δ) φ → prjConseq ℋ P ((δ.and γ) ::ₘ Δ) φ) ∧
    (∀ Δ δ γ φ, PropForm.SemanticEntails {γ.neg, δ.neg} .bot →
      prjConseq ℋ P ((δ.and γ) ::ₘ Δ) φ → prjConseq ℋ P (δ ::ₘ γ ::ₘ Δ) φ) :=
  ⟨fun _ _ _ h₁ h₂ ↦ prj_rwe h₁ h₂, fun _ _ _ _ h₁ h₂ h ↦ prj_lle P h₁ h₂ h,
   fun _ _ _ h₁ h₂ ↦ prj_and h₁ h₂, fun _ _ _ _ hinc h ↦ prj_and_left P hpos hinc h,
   fun _ _ _ _ hinc h ↦ prj_and_left_con P hpos hinc h⟩

end LikelihoodRejection

section InvalidRulesForPRJ

private def xorVal (h : Fin 3) (b3 b4 : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => h == 0
  | ⟨1, _⟩ => h == 1
  | ⟨2, _⟩ => h == 2
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4

private noncomputable def xorWeights : List ((Fin 5 → Bool) × ℝ) :=
  [ (xorVal 0 false true,  5 / 30), (xorVal 0 true  false, 4 / 30),
    (xorVal 0 false false, 1 / 30), (xorVal 1 false true,  3 / 30),
    (xorVal 1 true  false, 5 / 30), (xorVal 1 false false, 2 / 30),
    (xorVal 2 false true,  7 / 30), (xorVal 2 true  false, 1 / 30),
    (xorVal 2 false false, 2 / 30) ]

private lemma fin5_mem_012 {H : Fin 5} (hH : H ∈ ({0, 1, 2} : Finset (Fin 5))) :
    H = 0 ∨ H = 1 ∨ H = 2 := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hH

private lemma xorVal_partitionTheory (h : Fin 3) (b3 b4 : Bool) :
    (partitionTheory ({0, 1, 2} : Finset (Fin 5))).eval (xorVal h b3 b4) = true := by
  rw [eval_partitionTheory_iff]
  match h with
  | ⟨0, _⟩ =>
    refine ⟨0, ⟨by simp, rfl⟩, fun H ⟨hH, hvH⟩ ↦ ?_⟩
    rcases fin5_mem_012 hH with rfl | rfl | rfl <;> simp [xorVal] at hvH ⊢
  | ⟨1, _⟩ =>
    refine ⟨1, ⟨by simp, rfl⟩, fun H ⟨hH, hvH⟩ ↦ ?_⟩
    rcases fin5_mem_012 hH with rfl | rfl | rfl <;> simp [xorVal] at hvH ⊢
  | ⟨2, _⟩ =>
    refine ⟨2, ⟨by simp, rfl⟩, fun H ⟨hH, hvH⟩ ↦ ?_⟩
    rcases fin5_mem_012 hH with rfl | rfl | rfl <;> simp [xorVal] at hvH ⊢

private lemma maxh_fin5_singleton (r : Multiset (PropForm (Fin 5)) → Fin 5 → ℝ≥0∞)
    (Δ : Multiset (PropForm (Fin 5))) {k : Fin 5} (hk : k ∈ ({0, 1, 2} : Finset (Fin 5)))
    (hfin : r Δ k ≠ ⊤)
    (hlt : ∀ H ∈ ({0, 1, 2} : Finset (Fin 5)), H ≠ k → r Δ k < r Δ H) :
    maxh ({0, 1, 2} : Finset (Fin 5)) r Δ = {k} := by
  ext H; rw [mem_maxh_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hH, _, hmin⟩; by_contra hne
    exact not_le_of_gt (hlt H hH hne) (hmin k hk hfin)
  · rintro rfl; refine ⟨hk, hfin, fun H' hH' _ ↦ ?_⟩
    by_cases heq : H' = H
    · exact heq ▸ le_rfl
    · exact (hlt H' hH' heq).le

/-- Invalidity of `(XOR)` for likelihood RJ-consequence on `ℋ = {0, 1, 2}` and `𝒟 = {3, 4}`
with incompatible data `δ` and `γ` and probability distribution satisfying `P(T(ℋ)) = 1`. -/
theorem prj_not_xor :
    ∃ (ℋ 𝒟 : Finset (Fin 5)) (P : PropForm (Fin 5) → ℝ) (δ γ φ : PropForm (Fin 5)),
      ℋ = {0, 1, 2} ∧ 𝒟 = {3, 4} ∧ IsProbFunc P ∧ P (partitionTheory ℋ) = 1 ∧
      (∀ H ∈ ℋ, P (.var H) = 1 / 3) ∧
      IsAdditiveDegreeOfRejection ℋ 𝒟 (lReject P) ∧
      InLang ↑𝒟 δ ∧ InLang ↑𝒟 γ ∧ InLang ↑ℋ φ ∧
      PropForm.SemanticEntails {γ, δ} .bot ∧
      prjConseq ℋ P {δ} φ ∧ prjConseq ℋ P {γ} φ ∧ ¬ prjConseq ℋ P {δ.or γ} φ := by
  let ℋ : Finset (Fin 5) := {0, 1, 2}
  let 𝒟 : Finset (Fin 5) := {3, 4}
  let P : PropForm (Fin 5) → ℝ := valuationProb xorWeights
  let δ : PropForm (Fin 5) := (PropForm.var 3).and (PropForm.var 4).neg
  let γ : PropForm (Fin 5) := (PropForm.var 3).neg.and (PropForm.var 4)
  let φ : PropForm (Fin 5) := (PropForm.var 1).or (PropForm.var 2)
  have hP : IsProbFunc P := valuationProb_isProbFunc
    (fun p hp ↦ by
      simp only [xorWeights, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by simp [xorWeights]; norm_num)
  have hPT : P (partitionTheory ℋ) = 1 := by
    simp only [P, xorWeights, valuationProb_cons, valuationProb_nil, ℋ, xorVal_partitionTheory,
      ↓reduceIte]
    norm_num
  have hP0 : P (.var 0) = 1 / 3 := by simp [P, xorWeights, xorVal]; norm_num
  have hP1 : P (.var 1) = 1 / 3 := by simp [P, xorWeights, xorVal]; norm_num
  have hP2 : P (.var 2) = 1 / 3 := by simp [P, xorWeights, xorVal]; norm_num
  have hP_unif : ∀ H ∈ ℋ, P (.var H) = 1 / 3 := fun H hH ↦ by
    rcases fin5_mem_012 hH with rfl | rfl | rfl <;> assumption
  have hpos : ∀ H ∈ ℋ, 0 < P (.var H) := fun H hH ↦ by rw [hP_unif H hH]; norm_num
  have hadd := lReject_isAdditiveDegreeOfRejection ℋ 𝒟 P hpos hPT
  have hδ : InLang ↑𝒟 δ :=
    inLang_and (inLang_var (by simp [𝒟])) (inLang_neg (inLang_var (by simp [𝒟])))
  have hγ : InLang ↑𝒟 γ :=
    inLang_and (inLang_neg (inLang_var (by simp [𝒟]))) (inLang_var (by simp [𝒟]))
  have hφ : InLang ↑ℋ φ := inLang_or (inLang_var (by simp [ℋ])) (inLang_var (by simp [ℋ]))
  have hinc : PropForm.SemanticEntails {γ, δ} .bot := by
    rw [PropForm.semanticEntails_iff]; intro v hv
    have hvγ := (PropForm.satisfiesTheory_iff.mp hv) γ (Set.mem_insert _ _)
    have hvδ := (PropForm.satisfiesTheory_iff.mp hv) δ
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [γ, δ, PropForm.eval_and, PropForm.eval_neg, PropForm.eval_var,
      Bool.and_eq_true, Bool.not_eq_true'] at hvγ hvδ
    rw [hvδ.1] at hvγ; exact Bool.noConfusion hvγ.1
  have hrδ0 : lReject P {δ} 0 = ENNReal.ofReal (6 / 10) := by
    rw [lReject_singleton, lSingleReject_def, condProb_def, hP0]
    congr 1; simp [P, xorWeights, xorVal, δ]; norm_num
  have hrδ1 : lReject P {δ} 1 = ENNReal.ofReal (5 / 10) := by
    rw [lReject_singleton, lSingleReject_def, condProb_def, hP1]
    congr 1; simp [P, xorWeights, xorVal, δ]; norm_num
  have hrδ2 : lReject P {δ} 2 = ENNReal.ofReal (9 / 10) := by
    rw [lReject_singleton, lSingleReject_def, condProb_def, hP2]
    congr 1; simp [P, xorWeights, xorVal, δ]; norm_num
  have hmaxδ : maxh ℋ (lReject P) {δ} = {1} := by
    refine maxh_fin5_singleton (lReject P) {δ} (by simp) (lReject_ne_top P {δ} 1) ?_
    intro H hH hne; rcases fin5_mem_012 hH with rfl | rfl | rfl
    · rw [hrδ1, hrδ0]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · exact absurd rfl hne
    · rw [hrδ1, hrδ2]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hrγ0 : lReject P {γ} 0 = ENNReal.ofReal (5 / 10) := by
    rw [lReject_singleton, lSingleReject_def, condProb_def, hP0]
    congr 1; simp [P, xorWeights, xorVal, γ]; norm_num
  have hrγ1 : lReject P {γ} 1 = ENNReal.ofReal (7 / 10) := by
    rw [lReject_singleton, lSingleReject_def, condProb_def, hP1]
    congr 1; simp [P, xorWeights, xorVal, γ]; norm_num
  have hrγ2 : lReject P {γ} 2 = ENNReal.ofReal (3 / 10) := by
    rw [lReject_singleton, lSingleReject_def, condProb_def, hP2]
    congr 1; simp [P, xorWeights, xorVal, γ]; norm_num
  have hmaxγ : maxh ℋ (lReject P) {γ} = {2} := by
    refine maxh_fin5_singleton (lReject P) {γ} (by simp) (lReject_ne_top P {γ} 2) ?_
    intro H hH hne; rcases fin5_mem_012 hH with rfl | rfl | rfl
    · rw [hrγ2, hrγ0]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · rw [hrγ2, hrγ1]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · exact absurd rfl hne
  have hror0 : lReject P {δ.or γ} 0 = ENNReal.ofReal (1 / 10) := by
    rw [lReject_singleton, lSingleReject_def, condProb_def, hP0]
    congr 1; simp [P, xorWeights, xorVal, δ, γ]; norm_num
  have hror1 : lReject P {δ.or γ} 1 = ENNReal.ofReal (2 / 10) := by
    rw [lReject_singleton, lSingleReject_def, condProb_def, hP1]
    congr 1; simp [P, xorWeights, xorVal, δ, γ]; norm_num
  have hror2 : lReject P {δ.or γ} 2 = ENNReal.ofReal (2 / 10) := by
    rw [lReject_singleton, lSingleReject_def, condProb_def, hP2]
    congr 1; simp [P, xorWeights, xorVal, δ, γ]; norm_num
  have hmaxor : maxh ℋ (lReject P) {δ.or γ} = {0} := by
    refine maxh_fin5_singleton (lReject P) {δ.or γ} (by simp) (lReject_ne_top P {δ.or γ} 0) ?_
    intro H hH hne; rcases fin5_mem_012 hH with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [hror0, hror1]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · rw [hror0, hror2]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hφ_sub : φ.varSet ⊆ (↑ℋ : Set (Fin 5)) := (inLang_iff.mp hφ).1
  have hconδ : prjConseq ℋ P {δ} φ := by
    rw [prjConseq_iff, rjConseq_iff, hmaxδ]
    intro H hH
    rw [Finset.mem_singleton.mp hH, t_entails_iff_eval_hypValuation (by simp [ℋ]) hφ_sub]
    simp [φ]
  have hconγ : prjConseq ℋ P {γ} φ := by
    rw [prjConseq_iff, rjConseq_iff, hmaxγ]
    intro H hH
    rw [Finset.mem_singleton.mp hH, t_entails_iff_eval_hypValuation (by simp [ℋ]) hφ_sub]
    simp [φ]
  have hnotor : ¬ prjConseq ℋ P {δ.or γ} φ := by
    rw [prjConseq_iff, rjConseq_iff, hmaxor]
    intro h
    have h0 := h 0 (Finset.mem_singleton_self 0)
    rw [t_entails_iff_eval_hypValuation (by simp [ℋ]) hφ_sub] at h0
    simp [φ] at h0
  exact ⟨ℋ, 𝒟, P, δ, γ, φ, rfl, rfl, hP, hPT, hP_unif, hadd, hδ, hγ, hφ, hinc,
    hconδ, hconγ, hnotor⟩

/-- Invalidity of disjunction in the premises `(OR)` for likelihood RJ-consequence, immediate
from the failure of the weaker rule `(XOR)`. -/
theorem prj_not_or :
    ∃ (ℋ 𝒟 : Finset (Fin 5)) (P : PropForm (Fin 5) → ℝ) (δ γ φ : PropForm (Fin 5)),
      ℋ = {0, 1, 2} ∧ 𝒟 = {3, 4} ∧ IsProbFunc P ∧ P (partitionTheory ℋ) = 1 ∧
      IsAdditiveDegreeOfRejection ℋ 𝒟 (lReject P) ∧
      InLang ↑𝒟 δ ∧ InLang ↑𝒟 γ ∧ InLang ↑ℋ φ ∧
      prjConseq ℋ P {δ} φ ∧ prjConseq ℋ P {γ} φ ∧ ¬ prjConseq ℋ P {δ.or γ} φ := by
  obtain ⟨ℋ, 𝒟, P, δ, γ, φ, hℋ, h𝒟, hP, hPT, _, hadd, hδ, hγ, hφ, _, h1, h2, h3⟩ := prj_not_xor
  exact ⟨ℋ, 𝒟, P, δ, γ, φ, hℋ, h𝒟, hP, hPT, hadd, hδ, hγ, hφ, h1, h2, h3⟩

end InvalidRulesForPRJ

end Papers.arxiv_2408_12346
