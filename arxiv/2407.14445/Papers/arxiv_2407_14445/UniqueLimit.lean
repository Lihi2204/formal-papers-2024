module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Computability.AlgorithmicRandomness.RealRandomness
public import Papers.arxiv_2407_14445.Defs

import Mathlib.Computability.PartrecCode
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the Difference-Quotient Left Limit via a Greedy Disjoint Solovay Test

This module formalizes Section 2.3 of Ivan Titov, "Extending the Limit Theorem of Barmpalias and
Lewis-Pye to all reals" (`arXiv:2407.14445`), proving under standard Lean axioms that for every
real $\alpha$ and every Martin-Löf random real $\beta$, the difference-quotient left limit
$\lim_{q \nearrow \beta} \frac{\alpha - g(q)}{\beta - q}$ does not depend on the choice of
nondecreasing translation function $g$ from $\beta$ to $\alpha$.

## Main declarations

- `le_get_of_le_of_isMonotoneTranslationFn`, `le_partRatVal_of_le_of_isMonotoneTranslationFn`.
- `uniqueDiffDom`, `uniqueIntervalI`, `uniqueIntervalU`, `volume_uniqueIntervalU_eq`,
  `two_policemen_bounds`, `mem_uniqueIntervalU_of_quotient_bounds`.
- `greedySelectedUpTo`, `greedyDisjointSel`, `greedySolovayEndpoints`,
  `computable_greedyDisjointSel`, `computable_greedySolovayEndpoints`,
  `disjoint_Icc_of_greedyDisjointSel`, `tsum_volume_greedySolovayEndpoints_le_one`.
- `not_lt_of_tendsto_quotient`, `tendsto_quotient_unique_of_isMonotoneTranslationFn`,
  `tendsto_quotient_unique_of_isRealMartinLofRandom`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`), Section 2.3:
  - `\label{eq:uniqueness-c-and-d}`,
    `\label{eq:two-policemen}`: `two_policemen_bounds`, `mem_uniqueIntervalU_of_quotient_bounds`.
  - Difference set $D$, intervals $I_q, U_q$, and greedy selection $S, S_n$: `uniqueDiffDom`,
    `uniqueIntervalI`, `uniqueIntervalU`, `greedySelectedUpTo`, `greedyDisjointSel`,
    `greedySolovayEndpoints`, `tsum_volume_greedySolovayEndpoints_le_one`.
  - `\label{eq:uniqueness-varepsilon-lt-q}` and uniqueness:
    `le_get_of_le_of_isMonotoneTranslationFn`, `not_lt_of_tendsto_quotient`,
    `tendsto_quotient_unique_of_isMonotoneTranslationFn`,
    `tendsto_quotient_unique_of_isRealMartinLofRandom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

open scoped Topology ENNReal
open Computability MeasureTheory

/-! ### Monotone translation bounds and Section 2.3 intervals -/

/-- For a monotone translation function $f$ from $\beta$ to $\alpha$, every rational $q$ in the
domain of $f$ with $\beta \le q$ satisfies $\alpha \le f(q)$. -/
theorem le_get_of_le_of_isMonotoneTranslationFn {f : ℚ →. ℚ} {β α : ℝ}
    (hf : IsMonotoneTranslationFn f β α) {q : ℚ} (hq : (f q).Dom) (hβq : β ≤ (q : ℝ)) :
    α ≤ ((f q).get hq : ℝ) := by
  obtain ⟨hf_tr, hf_mono⟩ := isMonotoneTranslationFn_iff.mp hf
  obtain ⟨hβ, _, _, hf_lt, hf_tend⟩ := isTranslationFn_iff.mp hf_tr
  by_contra! hlt
  obtain ⟨δ, hδ, hδ_lt⟩ := eventually_ratLeftFilter_iff.mp (hf_tend.eventually (lt_mem_nhds hlt))
  obtain ⟨q', hq'_lo, hq'_hi⟩ := exists_rat_btwn (max_lt hδ hβ)
  obtain ⟨hq'_dom, _⟩ := hf_lt q' (Rat.cast_nonneg.mp ((le_max_right δ 0).trans hq'_lo.le)) hq'_hi
  have hgt : ((f q).get hq : ℝ) < ((f q').get hq'_dom : ℝ) := by
    simpa only [partRatVal_eq_get hq'_dom] using
      hδ_lt q' ((le_max_left δ 0).trans_lt hq'_lo) hq'_hi
  have hle : ((f q').get hq'_dom : ℝ) ≤ ((f q).get hq : ℝ) :=
    Rat.cast_le.mpr (hf_mono hq'_dom hq (Rat.cast_le.mp (hq'_hi.le.trans hβq)))
  linarith

/-- Totalized form of `le_get_of_le_of_isMonotoneTranslationFn`: if $q \in \mathrm{dom}(f)$ and
$\beta \le q$, then $\alpha \le \mathrm{partRatVal}(f, q)$. -/
theorem le_partRatVal_of_le_of_isMonotoneTranslationFn {f : ℚ →. ℚ} {β α : ℝ}
    (hf : IsMonotoneTranslationFn f β α) {q : ℚ} (hq : (f q).Dom) (hβq : β ≤ (q : ℝ)) :
    α ≤ (partRatVal f q : ℝ) := by
  rw [partRatVal_eq_get hq]; exact le_get_of_le_of_isMonotoneTranslationFn hf hq hβq

/-- The rational difference domain $D$ of two partial rational functions $f$ and $g$, consisting
of all $q \in [0, 1] \cap \mathbb{Q}$ on which both $f$ and $g$ halt with $f(q) < g(q)$. -/
def uniqueDiffDom (f g : ℚ →. ℚ) : Set ℚ :=
  {q : ℚ | 0 ≤ q ∧ q ≤ 1 ∧ ∃ (hf : (f q).Dom) (hg : (g q).Dom), (f q).get hf < (g q).get hg}

/-- Unfolding identity for `uniqueDiffDom`. -/
theorem uniqueDiffDom_def (f g : ℚ →. ℚ) :
    uniqueDiffDom f g = {q : ℚ | 0 ≤ q ∧ q ≤ 1 ∧
      ∃ (hf : (f q).Dom) (hg : (g q).Dom), (f q).get hf < (g q).get hg} := by rfl

@[simp, grind =]
theorem mem_uniqueDiffDom_iff {f g : ℚ →. ℚ} {q : ℚ} :
    q ∈ uniqueDiffDom f g ↔
      0 ≤ q ∧ q ≤ 1 ∧ ∃ (hf : (f q).Dom) (hg : (g q).Dom), (f q).get hf < (g q).get hg := Iff.rfl

/-- Closed interval $I_q = [f(q), g(q)]$ associated with $f, g : \mathbb{Q} \rightharpoonup
\mathbb{Q}$ at $q \in \mathbb{Q}$. -/
noncomputable def uniqueIntervalI (f g : ℚ →. ℚ) (q : ℚ) : Set ℝ :=
  Set.Icc (partRatVal f q : ℝ) (partRatVal g q : ℝ)

/-- Unfolding identity for `uniqueIntervalI`. -/
theorem uniqueIntervalI_def (f g : ℚ →. ℚ) (q : ℚ) :
    uniqueIntervalI f g q = Set.Icc (partRatVal f q : ℝ) (partRatVal g q : ℝ) := by rfl

/-- Shifted closed interval $U_q = [e q, e q + g(q) - f(q)]$ associated with scale $e \in
\mathbb{Q}$ and $f, g : \mathbb{Q} \rightharpoonup \mathbb{Q}$ at $q \in \mathbb{Q}$. -/
noncomputable def uniqueIntervalU (e : ℚ) (f g : ℚ →. ℚ) (q : ℚ) : Set ℝ :=
  Set.Icc ((e * q : ℚ) : ℝ) ((e * q + (partRatVal g q - partRatVal f q) : ℚ) : ℝ)

/-- Unfolding identity for `uniqueIntervalU`. -/
theorem uniqueIntervalU_def (e : ℚ) (f g : ℚ →. ℚ) (q : ℚ) :
    uniqueIntervalU e f g q =
      Set.Icc ((e * q : ℚ) : ℝ) ((e * q + (partRatVal g q - partRatVal f q) : ℚ) : ℝ) := by rfl

/-- For every rational scale $e$ and point $q$, $U_q$ and $I_q$ have equal Lebesgue measure. -/
theorem volume_uniqueIntervalU_eq (e : ℚ) (f g : ℚ →. ℚ) (q : ℚ) :
    volume (uniqueIntervalU e f g q) = volume (uniqueIntervalI f g q) := by
  rw [uniqueIntervalU_def, uniqueIntervalI_def, Real.volume_Icc, Real.volume_Icc]
  congr 1; push_cast; ring

/-- Two-policemen squeeze: if $q < \beta$, $(\alpha - g(q)) / (\beta - q) < c < d <
(\alpha - f(q)) / (\beta - q)$, and $e = d - c$, then $f(q) < g(q)$ and
$e q < e \beta < e q + g(q) - f(q)$. -/
theorem two_policemen_bounds {α β : ℝ} {f g : ℚ →. ℚ} {c d q : ℚ}
    (hqβ : (q : ℝ) < β) (hcd : c < d)
    (hgq : (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)) < (c : ℝ))
    (hfq : (d : ℝ) < (α - (partRatVal f q : ℝ)) / (β - (q : ℝ))) :
    partRatVal f q < partRatVal g q ∧ (((d - c) * q : ℚ) : ℝ) < ((d - c : ℚ) : ℝ) * β ∧
      ((d - c : ℚ) : ℝ) * β < (((d - c) * q + (partRatVal g q - partRatVal f q) : ℚ) : ℝ) :=
  by
  have hpos : 0 < β - (q : ℝ) := sub_pos.mpr hqβ
  have hg_mul := (div_lt_iff₀ hpos).mp hgq; have hf_mul := (lt_div_iff₀ hpos).mp hfq
  have he_pos : (0 : ℝ) < (d : ℝ) - (c : ℝ) := sub_pos.mpr (Rat.cast_lt.mpr hcd)
  have hdiff : ((d : ℝ) - (c : ℝ)) * (β - (q : ℝ)) <
      (partRatVal g q : ℝ) - (partRatVal f q : ℝ) := by linarith
  have hfg_real : (partRatVal f q : ℝ) < (partRatVal g q : ℝ) := by linarith [mul_pos he_pos hpos]
  refine ⟨Rat.cast_lt.mp hfg_real, by push_cast; exact mul_lt_mul_of_pos_left hqβ he_pos,
    by push_cast; linarith⟩

/-- Under `two_policemen_bounds`, the scaled real $(d - c)\beta$ lies in $U_q$. -/
theorem mem_uniqueIntervalU_of_quotient_bounds {α β : ℝ} {f g : ℚ →. ℚ} {c d q : ℚ}
    (hqβ : (q : ℝ) < β) (hcd : c < d)
    (hgq : (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)) < (c : ℝ))
    (hfq : (d : ℝ) < (α - (partRatVal f q : ℝ)) / (β - (q : ℝ))) :
    ((d - c : ℚ) : ℝ) * β ∈ uniqueIntervalU (d - c) f g q := by
  obtain ⟨_, hlo, hhi⟩ := two_policemen_bounds hqβ hcd hgq hfq
  rw [uniqueIntervalU_def]; exact ⟨hlo.le, hhi.le⟩

/-! ### Greedy disjoint interval selection and Solovay test bound -/

/-- Finite prefix list $S_n \subseteq \{0, \dots, n\}$ of indices greedily selected from `seq` up
to stage $n$, starting with $S_0 = [0]$ and adjoining $n + 1$ whenever its $[f, g]$-interval is
strictly separated from that of every $i \in S_n$. -/
def greedySelectedUpTo (seq : ℕ → ℚ × ℚ × ℚ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    if (greedySelectedUpTo seq n).all (fun i ↦
        decide ((seq i).2.2 < (seq (n + 1)).2.1) || decide ((seq (n + 1)).2.2 < (seq i).2.1))
    then (n + 1) :: greedySelectedUpTo seq n else greedySelectedUpTo seq n

/-- Boolean indicator of the greedy disjoint index set $S \subseteq \mathbb{N}$ associated with a
rational triple sequence `seq`. -/
def greedyDisjointSel (seq : ℕ → ℚ × ℚ × ℚ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (greedySelectedUpTo seq n).all (fun i ↦
      decide ((seq i).2.2 < (seq (n + 1)).2.1) || decide ((seq (n + 1)).2.2 < (seq i).2.1))

@[simp]
theorem greedySelectedUpTo_zero (seq : ℕ → ℚ × ℚ × ℚ) : greedySelectedUpTo seq 0 = [0] := by rfl

/-- Step equation relating `greedySelectedUpTo` at $n + 1$ to `greedyDisjointSel`. -/
theorem greedySelectedUpTo_succ (seq : ℕ → ℚ × ℚ × ℚ) (n : ℕ) :
    greedySelectedUpTo seq (n + 1) =
      if greedyDisjointSel seq (n + 1)
      then (n + 1) :: greedySelectedUpTo seq n else greedySelectedUpTo seq n := by rfl

@[simp]
theorem greedyDisjointSel_zero (seq : ℕ → ℚ × ℚ × ℚ) : greedyDisjointSel seq 0 = true := by rfl

/-- Unfolding equation for `greedyDisjointSel` at $n + 1$. -/
theorem greedyDisjointSel_succ_def (seq : ℕ → ℚ × ℚ × ℚ) (n : ℕ) :
    greedyDisjointSel seq (n + 1) = (greedySelectedUpTo seq n).all (fun i ↦
      decide ((seq i).2.2 < (seq (n + 1)).2.1) || decide ((seq (n + 1)).2.2 < (seq i).2.1)) :=
  by rfl

/-- Exact membership characterization $i \in S_n \iff i \le n \wedge i \in S$. -/
theorem mem_greedySelectedUpTo_iff {seq : ℕ → ℚ × ℚ × ℚ} {n i : ℕ} :
    i ∈ greedySelectedUpTo seq n ↔ i ≤ n ∧ greedyDisjointSel seq i = true := by
  induction n with
  | zero =>
    simp only [greedySelectedUpTo_zero, List.mem_singleton, Nat.le_zero_eq]
    exact ⟨fun h ↦ ⟨h, h ▸ rfl⟩, fun h ↦ h.1⟩
  | succ n ih =>
    rw [greedySelectedUpTo_succ]; cases hsel : greedyDisjointSel seq (n + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      refine ⟨fun ⟨hle, hi⟩ ↦ ⟨Nat.le_succ_of_le hle, hi⟩, fun ⟨hle, hi⟩ ↦ ⟨?_, hi⟩⟩
      rcases Nat.of_le_succ hle with hle' | rfl
      · exact hle'
      · rw [hsel] at hi; cases hi
    · simp only [↓reduceIte, List.mem_cons, ih]
      refine ⟨fun h ↦ ?_, fun ⟨hle, hi⟩ ↦ ?_⟩
      · rcases h with rfl | ⟨hle, hi⟩
        · exact ⟨le_rfl, hsel⟩
        · exact ⟨Nat.le_succ_of_le hle, hi⟩
      · rcases Nat.of_le_succ hle with hle' | rfl
        · exact Or.inr ⟨hle', hi⟩
        · exact Or.inl rfl

/-- Characterization of $n + 1 \in S$ in terms of strict interval separation against all $i \le n$
in $S$. -/
theorem greedyDisjointSel_succ_iff {seq : ℕ → ℚ × ℚ × ℚ} {n : ℕ} :
    greedyDisjointSel seq (n + 1) = true ↔
      ∀ i ≤ n, greedyDisjointSel seq i = true →
        (seq i).2.2 < (seq (n + 1)).2.1 ∨ (seq (n + 1)).2.2 < (seq i).2.1 := by
  rw [greedyDisjointSel_succ_def, List.all_eq_true]
  simp only [mem_greedySelectedUpTo_iff, Bool.or_eq_true, decide_eq_true_eq, and_imp]

private lemma foldr_and_map_eq_all {β : Type*} (xs : List β) (p : β → Bool) :
    (xs.map p).foldr (· && ·) true = xs.all p := by
  induction xs with | nil => rfl | cons x xs ih => exact congrArg (p x && ·) ih

private lemma computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {P : α → β → Bool} (hL : Computable L) (hP : Computable₂ P) :
    Computable fun a ↦ (L a).all (P a) := by
  have hand : Primrec₂ fun (_ : List Bool) (sb : Bool × Bool) ↦ sb.1 && sb.2 :=
    Primrec₂.mk <| (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (Primrec.const false)).of_eq fun x ↦ by cases x.2.1 <;> rfl
  exact ((Primrec.list_foldr Primrec.id (Primrec.const true) hand).to_comp.comp
    (Computable.list_map hL hP)).of_eq fun a ↦ foldr_and_map_eq_all (L a) (P a)

private lemma computable_bool_or {α : Type*} [Primcodable α] {p q : α → Bool}
    (hp : Computable p) (hq : Computable q) : Computable fun x ↦ p x || q x :=
  (Computable.cond hp (Computable.const true) hq).of_eq fun x ↦ by cases p x <;> rfl

private def greedyUpToAux (sep : ℕ → ℕ → Bool) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => if (greedyUpToAux sep n).all (sep (n + 1)) then (n + 1) :: greedyUpToAux sep n
      else greedyUpToAux sep n

private lemma greedySelectedUpTo_eq_aux (seq : ℕ → ℚ × ℚ × ℚ) :
    ∀ n : ℕ, greedySelectedUpTo seq n = greedyUpToAux
      (fun m i ↦ decide ((seq i).2.2 < (seq m).2.1) || decide ((seq m).2.2 < (seq i).2.1))
      n
  | 0 => rfl
  | n + 1 => by
    rw [greedySelectedUpTo_succ, greedyDisjointSel_succ_def, greedySelectedUpTo_eq_aux seq n]; rfl

private lemma computable_greedySel_of_sep {sep : ℕ → ℕ → Bool} (hsep : Computable₂ sep) :
    Computable fun n : ℕ ↦
      match n with | 0 => true | m + 1 => (greedyUpToAux sep m).all (sep (m + 1)) := by
  have hstep_cond : Computable fun p : ℕ × List ℕ ↦ p.2.all (sep (p.1 + 1)) :=
    computable_list_all Computable.snd <| Computable₂.mk <|
      hsep.comp (Computable.succ.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have hstep : Computable₂ fun (_ : ℕ) (p : ℕ × List ℕ) ↦
      cond (p.2.all (sep (p.1 + 1))) ((p.1 + 1) :: p.2) p.2 :=
    Computable₂.mk <| Computable.cond (hstep_cond.comp Computable.snd)
      (Computable.list_cons.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)) (Computable.snd.comp Computable.snd)
  have hlist : Computable (greedyUpToAux sep) := by
    refine (Computable.nat_rec Computable.id (Computable.const [0]) hstep).of_eq fun n ↦ ?_
    dsimp only [id]; induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [greedyUpToAux]; rw [ih]; cases (greedyUpToAux sep n).all (sep (n + 1)) <;> rfl
  have hzero := (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.to_comp
  have hpos := computable_list_all (hlist.comp Computable.pred) hsep
  exact (Computable.cond hzero (Computable.const true) hpos).of_eq fun n ↦ by cases n <;> rfl

/-- The greedy selection indicator `greedyDisjointSel seq` is computable whenever `seq` is
computable. -/
theorem computable_greedyDisjointSel {seq : ℕ → ℚ × ℚ × ℚ} (hseq : Computable seq) :
    Computable (greedyDisjointSel seq) := by
  have hfq := Computable.fst.comp (Computable.snd.comp hseq)
  have hgq := Computable.snd.comp (Computable.snd.comp hseq)
  have hsep : Computable₂ fun (m i : ℕ) ↦
      decide ((seq i).2.2 < (seq m).2.1) || decide ((seq m).2.2 < (seq i).2.1) :=
    Computable₂.mk <| computable_bool_or
      (computable_decide_rat_lt (hgq.comp Computable.snd) (hfq.comp Computable.fst))
      (computable_decide_rat_lt (hgq.comp Computable.fst) (hfq.comp Computable.snd))
  refine (computable_greedySel_of_sep hsep).of_eq fun n ↦ ?_
  cases n with
  | zero => rfl
  | succ m => rw [greedyDisjointSel_succ_def, greedySelectedUpTo_eq_aux]

/-- Any two distinct indices selected by `greedyDisjointSel` have disjoint closed $[f, g]$
intervals on $\mathbb{R}$. -/
theorem disjoint_Icc_of_greedyDisjointSel {seq : ℕ → ℚ × ℚ × ℚ} {i j : ℕ}
    (hij : i ≠ j) (hi : greedyDisjointSel seq i = true) (hj : greedyDisjointSel seq j = true) :
    Disjoint (Set.Icc ((seq i).2.1 : ℝ) ((seq i).2.2 : ℝ))
      (Set.Icc ((seq j).2.1 : ℝ) ((seq j).2.2 : ℝ)) := by
  have hsep : ∀ {a b : ℕ}, a < b → greedyDisjointSel seq a = true →
      greedyDisjointSel seq b = true →
      Disjoint (Set.Icc ((seq a).2.1 : ℝ) ((seq a).2.2 : ℝ))
        (Set.Icc ((seq b).2.1 : ℝ) ((seq b).2.2 : ℝ)) := by
    intro a b hab ha hb; cases b with
    | zero => omega
    | succ m =>
      have hlt := (greedyDisjointSel_succ_iff.mp hb) a (Nat.lt_succ_iff.mp hab) ha
      refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
      rcases hlt with h1 | h2
      · have h1' : ((seq a).2.2 : ℝ) < ((seq (m + 1)).2.1 : ℝ) := Rat.cast_lt.mpr h1
        linarith [hxa.2, hxb.1]
      · have h2' : ((seq (m + 1)).2.2 : ℝ) < ((seq a).2.1 : ℝ) := Rat.cast_lt.mpr h2
        linarith [hxa.1, hxb.2]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hsep hlt hi hj
  · exact absurd rfl hij
  · exact (hsep hgt hj hi).symm

/-- Rational endpoint sequence of the greedy Solovay test: returns $(e q_n, e q_n + g(q_n) -
f(q_n))$ when $n \in S$, and the empty interval representation $(1, 0)$ when $n \notin S$. -/
def greedySolovayEndpoints (e : ℚ) (seq : ℕ → ℚ × ℚ × ℚ) (n : ℕ) : ℚ × ℚ :=
  if greedyDisjointSel seq n = true
  then (e * (seq n).1, e * (seq n).1 + ((seq n).2.2 - (seq n).2.1)) else (1, 0)

/-- Unfolding identity for `greedySolovayEndpoints`. -/
theorem greedySolovayEndpoints_def (e : ℚ) (seq : ℕ → ℚ × ℚ × ℚ) (n : ℕ) :
    greedySolovayEndpoints e seq n =
      if greedyDisjointSel seq n = true
      then (e * (seq n).1, e * (seq n).1 + ((seq n).2.2 - (seq n).2.1)) else (1, 0) := by rfl

/-- `greedySolovayEndpoints e seq` is computable whenever `seq` is computable. -/
theorem computable_greedySolovayEndpoints (e : ℚ) {seq : ℕ → ℚ × ℚ × ℚ}
    (hseq : Computable seq) : Computable (greedySolovayEndpoints e seq) := by
  have hleft := computable_rat_mul.comp (Computable.const e) (Computable.fst.comp hseq)
  have hright := computable_rat_add.comp hleft
    (computable_rat_sub.comp (Computable.snd.comp (Computable.snd.comp hseq))
      (Computable.fst.comp (Computable.snd.comp hseq)))
  refine (Computable.cond (computable_greedyDisjointSel hseq)
    (hleft.pair hright) (Computable.const ((1 : ℚ), (0 : ℚ)))).of_eq fun n ↦ ?_
  rw [greedySolovayEndpoints_def]; cases greedyDisjointSel seq n <;> rfl

/-- Whenever every triple in `seq` satisfies $0 \le f(q_n) \le g(q_n) \le 1$, the closed intervals
generated by `greedySolovayEndpoints e seq` have total Lebesgue measure at most $1$. -/
theorem tsum_volume_greedySolovayEndpoints_le_one (e : ℚ) {seq : ℕ → ℚ × ℚ × ℚ}
    (hbnds : ∀ n : ℕ, 0 ≤ (seq n).2.1 ∧ (seq n).2.1 ≤ (seq n).2.2 ∧ (seq n).2.2 ≤ 1) :
    (∑' n : ℕ, volume (Set.Icc ((greedySolovayEndpoints e seq n).1 : ℝ)
      ((greedySolovayEndpoints e seq n).2 : ℝ))) ≤ 1 := by
  let J : ℕ → Set ℝ := fun n ↦
    if greedyDisjointSel seq n = true
    then Set.Icc ((seq n).2.1 : ℝ) ((seq n).2.2 : ℝ) else ∅
  have hJ_meas : ∀ n : ℕ, MeasurableSet (J n) := fun n ↦ by
    dsimp only [J]; split_ifs <;> simp [measurableSet_Icc]
  have hJ_disj : Pairwise fun m n ↦ Disjoint (J m) (J n) := fun m n hmn ↦ by
    dsimp only [J]; split_ifs with hm hn
    · exact disjoint_Icc_of_greedyDisjointSel hmn hm hn
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  have hJ_sub : (⋃ n : ℕ, J n) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx; rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
    dsimp only [J] at hxn; split_ifs at hxn with hn
    · obtain ⟨h0, _, h1⟩ := hbnds n
      have h0' : (0 : ℝ) ≤ ((seq n).2.1 : ℝ) := Rat.cast_nonneg.mpr h0
      have h1' : ((seq n).2.2 : ℝ) ≤ 1 := by exact_mod_cast h1
      exact ⟨h0'.trans hxn.1, hxn.2.trans h1'⟩
    · cases hxn
  have hvol_eq : ∀ n : ℕ, volume (Set.Icc ((greedySolovayEndpoints e seq n).1 : ℝ)
      ((greedySolovayEndpoints e seq n).2 : ℝ)) = volume (J n) := fun n ↦ by
    rw [greedySolovayEndpoints_def]; dsimp only [J]; split_ifs with hn
    · rw [Real.volume_Icc, Real.volume_Icc]; congr 1; push_cast; ring
    · dsimp only; rw [Rat.cast_one, Rat.cast_zero, Set.Icc_eq_empty_of_lt zero_lt_one]
  calc (∑' n : ℕ, volume (Set.Icc ((greedySolovayEndpoints e seq n).1 : ℝ)
        ((greedySolovayEndpoints e seq n).2 : ℝ)))
      = ∑' n : ℕ, volume (J n) := tsum_congr hvol_eq
    _ = volume (⋃ n : ℕ, J n) := (measure_iUnion hJ_disj hJ_meas).symm
    _ ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono hJ_sub
    _ = 1 := by simp [Real.volume_Icc]

/-! ### Effective enumeration of the difference domain $D$ -/

private def encodeRatPrim (r : ℚ) : ℕ := @Encodable.encode ℚ Denumerable.toEncodable r
private lemma ofNat_encodeRatPrim (r : ℚ) : Denumerable.ofNat ℚ (encodeRatPrim r) = r :=
  @Denumerable.ofNat_encode ℚ _ r
private lemma computable_encodeRatPrim : Computable encodeRatPrim := Computable.encode

private def diffNatPart (f g : ℚ →. ℚ) (k : ℕ) : Part ℕ :=
  let q := Denumerable.ofNat ℚ k
  (f q).bind fun fq ↦ (g q).bind fun gq ↦
    cond (decide (0 ≤ q) && decide (q ≤ 1) && decide (fq < gq))
      (Part.some (Nat.pair (encodeRatPrim fq) (encodeRatPrim gq))) Part.none

private lemma partrec_diffNatPart {f g : ℚ →. ℚ} (hf : Partrec f) (hg : Partrec g) :
    Partrec (diffNatPart f g) := by
  have hq : Computable fun k : ℕ ↦ Denumerable.ofNat ℚ k := Computable.ofNat ℚ
  have hq1 : Computable fun p : (ℕ × ℚ) × ℚ ↦ Denumerable.ofNat ℚ p.1.1 :=
    hq.comp (Computable.fst.comp Computable.fst)
  have hcond : Computable fun p : (ℕ × ℚ) × ℚ ↦
      decide (0 ≤ Denumerable.ofNat ℚ p.1.1) &&
        decide (Denumerable.ofNat ℚ p.1.1 ≤ 1) && decide (p.1.2 < p.2) :=
    computable_bool_and (computable_bool_and
      (computable_decide_rat_le (Computable.const 0) hq1)
      (computable_decide_rat_le hq1 (Computable.const 1)))
      (computable_decide_rat_lt (Computable.snd.comp Computable.fst) Computable.snd)
  have hout : Computable fun p : (ℕ × ℚ) × ℚ ↦
      Nat.pair (encodeRatPrim p.1.2) (encodeRatPrim p.2) :=
    Primrec₂.natPair.to_comp.comp
      (computable_encodeRatPrim.comp (Computable.snd.comp Computable.fst))
      (computable_encodeRatPrim.comp Computable.snd)
  have hinner := Partrec.cond hcond hout.partrec Partrec.none
  exact Partrec.bind (hf.comp hq) (Partrec.bind (hg.comp (hq.comp Computable.fst)) hinner.to₂).to₂

private lemma exists_computable_enum_uniqueDiffDom {f g : ℚ →. ℚ} {p : ℚ}
    (hf : Partrec f) (hg : Partrec g) (hp : p ∈ uniqueDiffDom f g) :
    ∃ seq : ℕ → ℚ × ℚ × ℚ, Computable seq ∧
      (∀ n : ℕ, (seq n).1 ∈ uniqueDiffDom f g ∧
        (seq n).2 = (partRatVal f (seq n).1, partRatVal g (seq n).1)) ∧
      (∀ q ∈ uniqueDiffDom f g, ∀ N : ℕ,
        ∃ i > N, seq i = (q, partRatVal f q, partRatVal g q)) := by
  obtain ⟨code, hcode⟩ :=
    Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (partrec_diffNatPart hf hg))
  let dflt : ℚ × ℚ × ℚ := (p, partRatVal f p, partRatVal g p)
  let seq : ℕ → ℚ × ℚ × ℚ := fun n ↦
    Option.casesOn (Nat.Partrec.Code.evaln n.unpair.2 code n.unpair.1) dflt fun m ↦
      (Denumerable.ofNat ℚ n.unpair.1, Denumerable.ofNat ℚ m.unpair.1,
        Denumerable.ofNat ℚ m.unpair.2)
  have hevaln := Nat.Partrec.Code.primrec_evaln.to_comp.comp
    (((Computable.snd.comp Computable.unpair).pair (Computable.const code)).pair
      (Computable.fst.comp Computable.unpair))
  have hqOf := Computable.ofNat ℚ
  have hbranch : Computable₂ fun (n m : ℕ) ↦
      (Denumerable.ofNat ℚ n.unpair.1, Denumerable.ofNat ℚ m.unpair.1,
        Denumerable.ofNat ℚ m.unpair.2) :=
    Computable₂.mk <|
      (hqOf.comp (Computable.fst.comp (Computable.unpair.comp Computable.fst))).pair
        ((hqOf.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd))).pair
          (hqOf.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))))
  refine ⟨seq, Computable.option_casesOn hevaln (Computable.const dflt) hbranch, ?_, ?_⟩
  · intro n; dsimp only [seq]
    cases hev : Nat.Partrec.Code.evaln n.unpair.2 code n.unpair.1 with
    | none => exact ⟨hp, rfl⟩
    | some m =>
      have hm_eval := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hev)
      rw [hcode] at hm_eval; dsimp only [diffNatPart] at hm_eval
      rcases Part.mem_bind_iff.mp hm_eval with ⟨fq, hfq_mem, ht_mem₂⟩
      rcases Part.mem_bind_iff.mp ht_mem₂ with ⟨gq, hgq_mem, ht_mem₃⟩
      cases hbool : decide (0 ≤ Denumerable.ofNat ℚ n.unpair.1) &&
          decide (Denumerable.ofNat ℚ n.unpair.1 ≤ 1) && decide (fq < gq)
      · rw [hbool] at ht_mem₃; dsimp only [Bool.cond_false] at ht_mem₃; exact False.elim ht_mem₃.1
      · rw [hbool] at ht_mem₃; rcases Part.mem_some_iff.mp ht_mem₃ with rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbool
        obtain ⟨hfq_dom, rfl⟩ := hfq_mem; obtain ⟨hgq_dom, rfl⟩ := hgq_mem
        dsimp only; rw [Nat.unpair_pair, ofNat_encodeRatPrim, ofNat_encodeRatPrim]
        exact ⟨⟨hbool.1.1, hbool.1.2, hfq_dom, hgq_dom, hbool.2⟩,
          by rw [partRatVal_eq_get hfq_dom, partRatVal_eq_get hgq_dom]⟩
  · intro q hq N
    obtain ⟨hq0, hq1, hfq_dom, hgq_dom, hfg_lt⟩ := mem_uniqueDiffDom_iff.mp hq
    let out : ℕ := Nat.pair (encodeRatPrim (partRatVal f q)) (encodeRatPrim (partRatVal g q))
    have hout_mem : out ∈ code.eval (encodeRatPrim q) := by
      rw [hcode]; dsimp only [diffNatPart]; rw [ofNat_encodeRatPrim q]
      refine Part.mem_bind_iff.mpr ⟨partRatVal f q, partRatVal_mem hfq_dom,
        Part.mem_bind_iff.mpr ⟨partRatVal g q, partRatVal_mem hgq_dom, ?_⟩⟩
      have hfg' : partRatVal f q < partRatVal g q := by
        rwa [partRatVal_eq_get hfq_dom, partRatVal_eq_get hgq_dom]
      have htrue : (decide (0 ≤ q) && decide (q ≤ 1) &&
          decide (partRatVal f q < partRatVal g q)) = true := by simp [hq0, hq1, hfg']
      rw [htrue]; exact Part.mem_some _
    obtain ⟨fuel₀, hfuel₀⟩ := Nat.Partrec.Code.evaln_complete.mp hout_mem
    let fuel : ℕ := max fuel₀ (N + 1)
    have hfuel := Nat.Partrec.Code.evaln_mono (le_max_left fuel₀ (N + 1)) hfuel₀
    refine ⟨Nat.pair (encodeRatPrim q) fuel, lt_of_lt_of_le (Nat.lt_succ_self N)
      ((le_max_right fuel₀ (N + 1)).trans (Nat.right_le_pair _ fuel)), ?_⟩
    dsimp only [seq, out]; rw [Nat.unpair_pair, Option.mem_def.mp hfuel]
    dsimp only; rw [Nat.unpair_pair, ofNat_encodeRatPrim, ofNat_encodeRatPrim, ofNat_encodeRatPrim]

/-! ### Main uniqueness theorems for difference-quotient left limits -/

/-- No pair of monotone translation functions $f, g$ from a positive Martin-Löf random real
$\beta > 0$ to $\alpha$ can have left difference-quotient limits $L_1, L_2$ with $L_2 < L_1$. -/
theorem not_lt_of_tendsto_quotient {α β L₁ L₂ : ℝ} {f g : ℚ →. ℚ}
    (hβ : 0 < β) (hrand : IsRealMartinLofRandom β)
    (hf : IsMonotoneTranslationFn f β α) (hg : IsMonotoneTranslationFn g β α)
    (hLf : Filter.Tendsto (fun q : ℚ ↦ (α - (partRatVal f q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) (nhds L₁))
    (hLg : Filter.Tendsto (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) (nhds L₂)) :
    ¬ L₂ < L₁ := by
  intro hlt
  obtain ⟨hf_tr, _⟩ := isMonotoneTranslationFn_iff.mp hf
  obtain ⟨hg_tr, hg_mono⟩ := isMonotoneTranslationFn_iff.mp hg
  obtain ⟨_, hf_part, hf_unit, hf_lt, hf_tend⟩ := isTranslationFn_iff.mp hf_tr
  obtain ⟨_, hg_part, hg_unit, hg_lt, _⟩ := isTranslationFn_iff.mp hg_tr
  obtain ⟨c, hL₂c, hcL₁⟩ := exists_rat_btwn hlt
  obtain ⟨d, hcd_real, hdL₁⟩ := exists_rat_btwn hcL₁
  have hcd : c < d := Rat.cast_lt.mp hcd_real
  let e : ℚ := d - c
  obtain ⟨δf, hδf, hδf_spec⟩ := eventually_ratLeftFilter_iff.mp (hLf.eventually (lt_mem_nhds hdL₁))
  obtain ⟨δg, hδg, hδg_spec⟩ := eventually_ratLeftFilter_iff.mp (hLg.eventually (gt_mem_nhds hL₂c))
  obtain ⟨p, hp_lo, hpβ⟩ := exists_rat_btwn (max_lt (max_lt hδf hδg) hβ)
  have hp0 : 0 ≤ p := Rat.cast_nonneg.mp ((le_max_right (max δf δg) 0).trans hp_lo.le)
  have hp_δf : δf < (p : ℝ) :=
    ((le_max_left δf δg).trans (le_max_left (max δf δg) 0)).trans_lt hp_lo
  have hp_δg : δg < (p : ℝ) :=
    ((le_max_right δf δg).trans (le_max_left (max δf δg) 0)).trans_lt hp_lo
  have hp_in_D : ∀ q : ℚ, p ≤ q → (q : ℝ) < β →
      q ∈ uniqueDiffDom f g ∧ (e : ℝ) * β ∈ uniqueIntervalU e f g q := by
    intro q hpq hqβ
    have hq0 : 0 ≤ q := hp0.trans hpq; have hq_real : (p : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hpq
    obtain ⟨hfq_dom, _⟩ := hf_lt q hq0 hqβ; obtain ⟨hgq_dom, _⟩ := hg_lt q hq0 hqβ
    have hg_q := hδg_spec q (hp_δg.trans_le hq_real) hqβ
    have hf_q := hδf_spec q (hp_δf.trans_le hq_real) hqβ
    obtain ⟨hfg_lt, _⟩ := two_policemen_bounds hqβ hcd hg_q hf_q
    have hget_lt : (f q).get hfq_dom < (g q).get hgq_dom := by
      rwa [← partRatVal_eq_get hfq_dom, ← partRatVal_eq_get hgq_dom]
    exact ⟨⟨hq0, (hf_unit q hfq_dom).2.1.le, hfq_dom, hgq_dom, hget_lt⟩,
      mem_uniqueIntervalU_of_quotient_bounds hqβ hcd hg_q hf_q⟩
  obtain ⟨seq, hseq_comp, hseq_sound, hseq_cofinal⟩ :=
    exists_computable_enum_uniqueDiffDom hf_part hg_part (hp_in_D p le_rfl hpβ).1
  have hbnds : ∀ k : ℕ, 0 ≤ (seq k).2.1 ∧ (seq k).2.1 ≤ (seq k).2.2 ∧ (seq k).2.2 ≤ 1 := by
    intro k; obtain ⟨hkD, hk2⟩ := hseq_sound k
    obtain ⟨_, _, hfk, hgk, hfgk⟩ := mem_uniqueDiffDom_iff.mp hkD
    rw [(congrArg Prod.fst hk2).trans (partRatVal_eq_get hfk),
      (congrArg Prod.snd hk2).trans (partRatVal_eq_get hgk)]
    exact ⟨(hf_unit (seq k).1 hfk).2.2.1, hfgk.le, (hg_unit (seq k).1 hgk).2.2.2.le⟩
  have hsum_ne_top := ne_top_of_le_ne_top ENNReal.one_ne_top
    (tsum_volume_greedySolovayEndpoints_le_one e hbnds)
  refine not_frequently_mem_Icc_of_isRealMartinLofRandom
    (computable_greedySolovayEndpoints e hseq_comp) hsum_ne_top
    ((isRealMartinLofRandom_mul_rat_pos_iff (sub_pos.mpr hcd)).mpr hrand) ?_
  rw [Filter.frequently_atTop']; intro n; classical
  let vals : Finset ℚ := insert (partRatVal g p)
    (((Finset.range (n + 1)).filter fun i ↦
      greedyDisjointSel seq i = true ∧ ((seq i).1 : ℝ) < β).image fun i ↦ (seq i).2.2)
  let M : ℚ := vals.max' (Finset.insert_nonempty _ _)
  have hgp_le_M : partRatVal g p ≤ M := Finset.le_max' vals _ (Finset.mem_insert_self _ _)
  have hM_mem : M ∈ vals := vals.max'_mem (Finset.insert_nonempty _ _)
  have hM_lt_α : (M : ℝ) < α := by
    rcases Finset.mem_insert.mp hM_mem with hMeq | hmem_img
    · obtain ⟨hgp_dom, hgp_α⟩ := hg_lt p hp0 hpβ
      rw [hMeq, partRatVal_eq_get hgp_dom]; exact hgp_α
    · rcases Finset.mem_image.mp hmem_img with ⟨i, hi_flt, hMeq⟩
      obtain ⟨_, _, hi_lt_β⟩ := Finset.mem_filter.mp hi_flt
      obtain ⟨hiD, hi2⟩ := hseq_sound i
      obtain ⟨hgi_dom, hgi_α⟩ := hg_lt (seq i).1 (mem_uniqueDiffDom_iff.mp hiD).1 hi_lt_β
      rw [← hMeq, (congrArg Prod.snd hi2).trans (partRatVal_eq_get hgi_dom)]; exact hgi_α
  obtain ⟨δM, hδM, hδM_spec⟩ :=
    eventually_ratLeftFilter_iff.mp (hf_tend.eventually (lt_mem_nhds hM_lt_α))
  obtain ⟨q₀, hq₀_lo, hq₀β⟩ := exists_rat_btwn (max_lt hδM hpβ)
  have hpq₀ : p ≤ q₀ := Rat.cast_le.mp ((le_max_right δM (p : ℝ)).trans hq₀_lo.le)
  have hM_lt_fq₀ : M < partRatVal f q₀ :=
    Rat.cast_lt.mp (hδM_spec q₀ ((le_max_left δM (p : ℝ)).trans_lt hq₀_lo) hq₀β)
  obtain ⟨hq₀D, hq₀U⟩ := hp_in_D q₀ hpq₀ hq₀β
  obtain ⟨i₀, hi₀_gt, hi₀_eq⟩ := hseq_cofinal q₀ hq₀D n
  cases hsel₀ : greedyDisjointSel seq i₀
  · cases i₀ with
    | zero => omega
    | succ m =>
      have hnot_all : ¬ ∀ i ≤ m, greedyDisjointSel seq i = true →
          (seq i).2.2 < (seq (m + 1)).2.1 ∨ (seq (m + 1)).2.2 < (seq i).2.1 :=
        fun hall ↦ Bool.false_ne_true (hsel₀.symm.trans (greedyDisjointSel_succ_iff.mpr hall))
      push Not at hnot_all; obtain ⟨i₁, hi₁_le, hi₁_sel, hle₁, hle₂⟩ := hnot_all
      obtain ⟨hi₁D, hi₁2⟩ := hseq_sound i₁
      obtain ⟨_, _, hfi₁_dom, hgi₁_dom, _⟩ := mem_uniqueDiffDom_iff.mp hi₁D
      have hi₁_21 : (seq i₁).2.1 = partRatVal f (seq i₁).1 := congrArg Prod.fst hi₁2
      have hi₁_22 : (seq i₁).2.2 = partRatVal g (seq i₁).1 := congrArg Prod.snd hi₁2
      rw [congrArg (fun t ↦ t.2.1) hi₀_eq, hi₁_22] at hle₁
      rw [hi₁_21, congrArg (fun t ↦ t.2.2) hi₀_eq] at hle₂
      have hp_le_qi₁ : p ≤ (seq i₁).1 := by
        by_contra! hlt_p; obtain ⟨hgp_dom, _⟩ := hg_lt p hp0 hpβ
        have hmono_le : partRatVal g (seq i₁).1 ≤ partRatVal g p := by
          rw [partRatVal_eq_get hgi₁_dom, partRatVal_eq_get hgp_dom]
          exact hg_mono hgi₁_dom hgp_dom hlt_p.le
        linarith
      have hqi₁_lt_β : ((seq i₁).1 : ℝ) < β := by
        by_contra! hβ_le
        have hα_le := le_partRatVal_of_le_of_isMonotoneTranslationFn hf hfi₁_dom hβ_le
        obtain ⟨hgq₀_dom, hgq₀_lt_α⟩ := hg_lt q₀ (hp0.trans hpq₀) hq₀β
        rw [← partRatVal_eq_get hgq₀_dom] at hgq₀_lt_α
        have hle₂' : (partRatVal f (seq i₁).1 : ℝ) ≤ (partRatVal g q₀ : ℝ) := Rat.cast_le.mpr hle₂
        linarith
      have hn_lt_i₁ : n < i₁ := by
        by_contra! hi₁_le_n
        have hi₁_in_vals : (seq i₁).2.2 ∈ vals := Finset.mem_insert_of_mem <|
          Finset.mem_image.mpr ⟨i₁, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hi₁_sel, hqi₁_lt_β⟩, rfl⟩
        have hi₁_le_M : partRatVal g (seq i₁).1 ≤ M := by
          rw [← hi₁_22]; exact Finset.le_max' vals _ hi₁_in_vals
        linarith
      refine ⟨i₁, hn_lt_i₁, ?_⟩
      rw [greedySolovayEndpoints_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi₁_sel h),
        hi₁_21, hi₁_22]
      exact (hp_in_D (seq i₁).1 hp_le_qi₁ hqi₁_lt_β).2
  · refine ⟨i₀, hi₀_gt, ?_⟩
    rw [greedySolovayEndpoints_def, ite_eq_left_iff.mpr (fun h ↦ absurd hsel₀ h),
      congrArg Prod.fst hi₀_eq, congrArg (fun t ↦ t.2.1) hi₀_eq, congrArg (fun t ↦ t.2.2) hi₀_eq]
    exact hq₀U

/-- For any real $\alpha$ and any positive Martin-Löf random real $\beta > 0$, two monotone
translation functions $f, g$ from $\beta$ to $\alpha$ with convergent difference quotients along
`ratLeftFilter β` have equal limits. -/
theorem tendsto_quotient_unique_of_isMonotoneTranslationFn {α β L₁ L₂ : ℝ} {f g : ℚ →. ℚ}
    (hβ : 0 < β) (hrand : IsRealMartinLofRandom β)
    (hf : IsMonotoneTranslationFn f β α) (hg : IsMonotoneTranslationFn g β α)
    (hLf : Filter.Tendsto (fun q : ℚ ↦ (α - (partRatVal f q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) (nhds L₁))
    (hLg : Filter.Tendsto (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) (nhds L₂)) : L₁ = L₂ :=
  le_antisymm (not_lt.mp (not_lt_of_tendsto_quotient hβ hrand hf hg hLf hLg))
    (not_lt.mp (not_lt_of_tendsto_quotient hβ hrand hg hf hLg hLf))

/-- Unrestricted-$\beta$ uniqueness: for every real $\alpha$ and Martin-Löf random real $\beta$,
any two monotone translation functions $f, g$ from $\beta$ to $\alpha$ with convergent left
difference quotients have equal left limits. -/
theorem tendsto_quotient_unique_of_isRealMartinLofRandom {α β L₁ L₂ : ℝ} {f g : ℚ →. ℚ}
    (hrand : IsRealMartinLofRandom β)
    (hf : IsMonotoneTranslationFn f β α) (hg : IsMonotoneTranslationFn g β α)
    (hLf : Filter.Tendsto (fun q : ℚ ↦ (α - (partRatVal f q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) (nhds L₁))
    (hLg : Filter.Tendsto (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) (nhds L₂)) : L₁ = L₂ :=
  tendsto_quotient_unique_of_isMonotoneTranslationFn
    (isMonotoneTranslationFn_iff.mp hf).1.pos_left hrand hf hg hLf hLg

end Papers.arxiv_2407_14445
