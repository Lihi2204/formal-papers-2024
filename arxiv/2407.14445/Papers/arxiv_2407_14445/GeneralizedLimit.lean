module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Computability.AlgorithmicRandomness.RealRandomness
public import Papers.arxiv_2407_14445.BoundedTest
public import Papers.arxiv_2407_14445.Defs
public import Papers.arxiv_2407_14445.MillerCover
public import Papers.arxiv_2407_14445.MillerInterval

import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2407_14445.MillerCoverBound
import Papers.arxiv_2407_14445.UniqueLimit

/-!
# Existence of the Difference-Quotient Left Limit and the Generalized Limit Theorem

This module formalizes the remainder of Section 2.2 and the headline theorem from Section 2 of
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals"
(`arXiv:2407.14445`), proved under standard Lean axioms:

- Divergence of `millerCoverall` when $\liminf < c < d < \limsup$
  along `ratLeftFilter β`: `tendsto_millerCoverall_atTop`.
- Uniformly computable rational partition `millerGrid` of $[0, d - c]$, step-function constancy of
  `millerCover`, `millerCoverall`, and `millerCoverallRat` on open grid intervals, restricted
  designated-interval Martin-Löf test `millerDesignatedList` and `millerDesignatedUnion` ($X_i^n$),
  computability (`computable_millerDesignatedList`), stage monotonicity
  (`millerDesignatedUnion_mono_of_isGraphApproxSeq`), and dyadic Lebesgue measure bounds
  (`volume_millerDesignatedUnion_le`, `volume_iUnion_millerDesignatedUnion_le`).
- Existence of the left limit $\lim_{q \nearrow \beta} \frac{\alpha - g(q)}{\beta - q}$ for every
  Martin-Löf random $\beta \in (0, 1)$ and monotone translation function $g$ from $\beta$ to
  $\alpha$ (`exists_tendsto_quotient_of_isMonotoneTranslationFn`).
- Unit-interval generalized Barmpalias–Lewis-Pye Limit Theorem for all (not necessarily left-c.e.)
  reals (`blp_generalized`) and concrete non-vacuity witness (`exists_blp_generalized_nontrivial`).

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - `\label{infinite-covering}` (`main.tex` lines 724–729, 943–957): `tendsto_millerCoverall_atTop`.
  - Section 2.2 step-function designated intervals $X_i^n$, $X_i$ (`main.tex` lines 747–760):
    `millerGrid`, `millerDesignatedList`, `computable_millerDesignatedList`,
    `millerDesignatedUnion`, `volume_millerDesignatedUnion_le`,
    `millerDesignatedUnion_mono_of_isGraphApproxSeq`, `volume_iUnion_millerDesignatedUnion_le`.
  - `\label{proof:exists}` (`main.tex` lines 699–713, 760):
    `exists_tendsto_quotient_of_isMonotoneTranslationFn`.
  - `\label{theorem:BLP-generalized}` (`main.tex` lines 351–356): `blp_generalized`,
    `exists_blp_generalized_nontrivial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

open scoped Topology ENNReal
open Computability MeasureTheory

/-! ### Alternating slope sequences and divergence of `millerCoverall` -/

section InfiniteCovering

private lemma frequently_ratLeftFilter_iff {β : ℝ} {P : ℚ → Prop} :
    (∃ᶠ q : ℚ in ratLeftFilter β, P q) ↔
      ∀ δ : ℝ, δ < β → ∃ q : ℚ, δ < (q : ℝ) ∧ (q : ℝ) < β ∧ P q := by
  rw [Filter.Frequently, eventually_ratLeftFilter_iff]
  push Not
  rfl

private lemma tendsto_rat_cast_ratLeftFilter (β : ℝ) :
    Filter.Tendsto (Rat.cast : ℚ → ℝ) (ratLeftFilter β) (nhds β) := by
  rw [ratLeftFilter_def]
  exact (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).mono_left Filter.tendsto_comap

private lemma tendsto_millerGamma_ratLeftFilter {g : ℚ →. ℚ} {β α : ℝ} (c : ℚ)
    (hg : IsTranslationFn g β α) :
    Filter.Tendsto (fun q : ℚ ↦ (millerGamma c (q, partRatVal g q) : ℝ))
      (ratLeftFilter β) (nhds (α - (c : ℝ) * β)) := by
  obtain ⟨_, _, _, _, hg_tend⟩ := isTranslationFn_iff.mp hg
  have heq : (fun q : ℚ ↦ (millerGamma c (q, partRatVal g q) : ℝ)) =
      fun q : ℚ ↦ (partRatVal g q : ℝ) - (c : ℝ) * (q : ℝ) := by
    ext q; simp only [millerGamma_eq]; push_cast; ring
  rw [heq]
  exact hg_tend.sub ((tendsto_rat_cast_ratLeftFilter β).const_mul (c : ℝ))

private lemma exists_mem_millerSetT_gt {g : ℚ →. ℚ} {β α : ℝ} {c : ℚ}
    (hβ : 0 < β) (hg : IsTranslationFn g β α)
    (hbdd_up : Filter.IsBoundedUnder (· ≤ ·) (ratLeftFilter β)
      (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ))))
    (hliminf : Filter.liminf (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) < (c : ℝ))
    (δ : ℝ) (hδ : δ < β) :
    ∃ q : ℚ, q ∈ millerSetT c (partRatVal g) {q : ℚ | (g q).Dom} β α ∧
      δ < (q : ℝ) ∧ (q : ℝ) < β := by
  obtain ⟨_, _, _, hg_lt, _⟩ := isTranslationFn_iff.mp hg
  have _ : Filter.NeBot (ratLeftFilter β) := ratLeftFilter_neBot β
  have hfreq := Filter.frequently_lt_of_liminf_lt hbdd_up.isCoboundedUnder_ge hliminf
  rw [frequently_ratLeftFilter_iff] at hfreq
  obtain ⟨q, hq_lo, hq_hi, hslope⟩ := hfreq (max δ 0) (max_lt hδ hβ)
  have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_right δ 0).trans hq_lo.le)
  obtain ⟨hq_dom, _⟩ := hg_lt q hq0 hq_hi
  refine ⟨q, mem_millerSetT_iff_slope.mpr ⟨hq_dom, hq_hi, hslope⟩,
    (le_max_left δ 0).trans_lt hq_lo, hq_hi⟩

private lemma exists_mem_millerSetS_gt {g : ℚ →. ℚ} {β α : ℝ} {d : ℚ}
    (hβ : 0 < β) (hg : IsTranslationFn g β α)
    (hbdd_lo : Filter.IsBoundedUnder (· ≥ ·) (ratLeftFilter β)
      (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ))))
    (hlimsup : (d : ℝ) < Filter.limsup (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β))
    (δ : ℝ) (hδ : δ < β) :
    ∃ q : ℚ, q ∈ millerSetS d (partRatVal g) {q : ℚ | (g q).Dom} β α ∧
      δ < (q : ℝ) ∧ (q : ℝ) < β := by
  obtain ⟨_, _, _, hg_lt, _⟩ := isTranslationFn_iff.mp hg
  have _ : Filter.NeBot (ratLeftFilter β) := ratLeftFilter_neBot β
  have hfreq := Filter.frequently_lt_of_lt_limsup hbdd_lo.isCoboundedUnder_le hlimsup
  rw [frequently_ratLeftFilter_iff] at hfreq
  obtain ⟨q, hq_lo, hq_hi, hslope⟩ := hfreq (max δ 0) (max_lt hδ hβ)
  have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_right δ 0).trans hq_lo.le)
  obtain ⟨hq_dom, _⟩ := hg_lt q hq0 hq_hi
  refine ⟨q, mem_millerSetS_iff_slope.mpr ⟨hq_dom, hq_hi, hslope⟩,
    (le_max_left δ 0).trans_lt hq_lo, hq_hi⟩

private lemma exists_alternating_miller_seq {g : ℚ →. ℚ} {β α : ℝ} {c d : ℚ}
    (hβ : 0 < β) (hg : IsTranslationFn g β α)
    (hT_acc : ∀ δ : ℝ, δ < β →
      ∃ q : ℚ, q ∈ millerSetT c (partRatVal g) {q : ℚ | (g q).Dom} β α ∧
        δ < (q : ℝ) ∧ (q : ℝ) < β)
    (hS_acc : ∀ δ : ℝ, δ < β →
      ∃ q : ℚ, q ∈ millerSetS d (partRatVal g) {q : ℚ | (g q).Dom} β α ∧
        δ < (q : ℝ) ∧ (q : ℝ) < β) :
    ∃ r : ℕ → ℚ, StrictMono r ∧
      (∀ i : ℕ, r (2 * i) ∈ millerSetT c (partRatVal g) {q : ℚ | (g q).Dom} β α) ∧
      (∀ i : ℕ, r (2 * i + 1) ∈ millerSetS d (partRatVal g) {q : ℚ | (g q).Dom} β α) ∧
      (∀ i : ℕ, millerGamma c (r (2 * i + 2), partRatVal g (r (2 * i + 2))) <
        millerGamma c (r (2 * i), partRatVal g (r (2 * i)))) := by
  classical
  let dom : Set ℚ := {q : ℚ | (g q).Dom}
  let T : Set ℚ := millerSetT c (partRatVal g) dom β α
  let S : Set ℚ := millerSetS d (partRatVal g) dom β α
  let Pair := { p : ℚ × ℚ // p.1 < p.2 ∧ p.1 ∈ T ∧ p.2 ∈ S }
  have hgam_tend := tendsto_millerGamma_ratLeftFilter c hg
  have hbase_a := hT_acc 0 hβ
  let a₀ : ℚ := hbase_a.choose
  have ha₀ : a₀ ∈ T ∧ (0 : ℝ) < (a₀ : ℝ) ∧ (a₀ : ℝ) < β := hbase_a.choose_spec
  have hbase_b := hS_acc (a₀ : ℝ) ha₀.2.2
  let b₀ : ℚ := hbase_b.choose
  have hb₀ : b₀ ∈ S ∧ (a₀ : ℝ) < (b₀ : ℝ) ∧ (b₀ : ℝ) < β := hbase_b.choose_spec
  let p₀ : Pair := ⟨(a₀, b₀), Rat.cast_lt.mp hb₀.2.1, ha₀.1, hb₀.1⟩
  let step : Pair → Pair := fun p ↦
    let hgam_lt : α - (c : ℝ) * β < (millerGamma c (p.1.1, partRatVal g p.1.1) : ℝ) :=
      (mem_millerSetT_iff.mp p.2.2.1).2.2
    have hδ₁ := eventually_ratLeftFilter_iff.mp (hgam_tend.eventually (gt_mem_nhds hgam_lt))
    let δ₁ : ℝ := hδ₁.choose
    have hδ₁_spec := hδ₁.choose_spec
    have hb_lt : (p.1.2 : ℝ) < β := (mem_millerSetS_iff.mp p.2.2.2).2.1
    have ha_next := hT_acc (max (p.1.2 : ℝ) δ₁) (max_lt hb_lt hδ₁_spec.1)
    let a' : ℚ := ha_next.choose
    have ha' : a' ∈ T ∧ max (p.1.2 : ℝ) δ₁ < (a' : ℝ) ∧ (a' : ℝ) < β := ha_next.choose_spec
    have hb_next := hS_acc (a' : ℝ) ha'.2.2
    let b' : ℚ := hb_next.choose
    have hb' : b' ∈ S ∧ (a' : ℝ) < (b' : ℝ) ∧ (b' : ℝ) < β := hb_next.choose_spec
    ⟨(a', b'), Rat.cast_lt.mp hb'.2.1, ha'.1, hb'.1⟩
  let seq : ℕ → Pair := Nat.rec p₀ (fun _ p ↦ step p)
  have hseq_link : ∀ i : ℕ, (seq i).1.2 < (seq (i + 1)).1.1 ∧
      millerGamma c ((seq (i + 1)).1.1, partRatVal g (seq (i + 1)).1.1) <
        millerGamma c ((seq i).1.1, partRatVal g (seq i).1.1) := by
    intro i
    change (seq i).1.2 < (step (seq i)).1.1 ∧ _
    dsimp only [step]
    set p := seq i
    have hgam_lt : α - (c : ℝ) * β < (millerGamma c (p.1.1, partRatVal g p.1.1) : ℝ) :=
      (mem_millerSetT_iff.mp p.2.2.1).2.2
    have hδ₁ := eventually_ratLeftFilter_iff.mp (hgam_tend.eventually (gt_mem_nhds hgam_lt))
    have hb_lt : (p.1.2 : ℝ) < β := (mem_millerSetS_iff.mp p.2.2.2).2.1
    have ha_next := hT_acc (max (p.1.2 : ℝ) hδ₁.choose) (max_lt hb_lt hδ₁.choose_spec.1)
    have ha' := ha_next.choose_spec
    refine ⟨Rat.cast_lt.mp ((le_max_left (p.1.2 : ℝ) _).trans_lt ha'.2.1),
      (Rat.cast_lt (K := ℝ)).mp ?_⟩
    exact hδ₁.choose_spec.2 ha_next.choose
      ((le_max_right (p.1.2 : ℝ) _).trans_lt ha'.2.1) ha'.2.2
  let r : ℕ → ℚ := fun n ↦ if n % 2 = 0 then (seq (n / 2)).1.1 else (seq (n / 2)).1.2
  have hr_even : ∀ i : ℕ, r (2 * i) = (seq i).1.1 := fun i ↦ by
    simp only [r, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hr_odd : ∀ i : ℕ, r (2 * i + 1) = (seq i).1.2 := fun i ↦ by
    simp only [r, show (2 * i + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      show (2 * i + 1) / 2 = i by omega]
  refine ⟨r, strictMono_nat_of_lt_succ fun n ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases Nat.even_or_odd n with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [show i + i = 2 * i by ring, hr_even i, hr_odd i]
      exact (seq i).2.1
    · rw [hr_odd i, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hr_even (i + 1)]
      exact (hseq_link i).1
  · rw [hr_even i]; exact (seq i).2.2.1
  · rw [hr_odd i]; exact (seq i).2.2.2
  · rw [show 2 * i + 2 = 2 * (i + 1) by ring, hr_even (i + 1), hr_even i]
    exact (hseq_link i).2

/-- Claim (`infinite-covering`): if $\beta > 0$, $g$ is a translation function from $\beta$ to
$\alpha$, $c < d$ are rationals strictly separating the bounded $\liminf$ and $\limsup$ of
$(\alpha - g(q)) / (\beta - q)$ along `ratLeftFilter β`, and $Q_0 \subseteq Q_1 \subseteq \cdots$
is a monotone sequence of finite sets exhausting $\mathrm{dom}(g)$, then
$\mathrm{coverall}_{Q_n}((d - c)\beta) \to \infty$ as $n \to \infty$. -/
theorem tendsto_millerCoverall_atTop {g : ℚ →. ℚ} {β α : ℝ} {c d : ℚ}
    (hβ : 0 < β) (hg : IsTranslationFn g β α) (hcd : c < d)
    (hbdd_up : Filter.IsBoundedUnder (· ≤ ·) (ratLeftFilter β)
      (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ))))
    (hbdd_lo : Filter.IsBoundedUnder (· ≥ ·) (ratLeftFilter β)
      (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ))))
    (hliminf : Filter.liminf (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) < (c : ℝ))
    (hlimsup : (d : ℝ) < Filter.limsup (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β))
    {Q : ℕ → Finset ℚ} (hQ_mono : Monotone Q)
    (hQ_cov : ∀ q : ℚ, (g q).Dom → ∃ n : ℕ, q ∈ Q n) :
    Filter.Tendsto
      (fun n ↦ millerCoverall c d (partRatVal g) (Q n) (((d - c : ℚ) : ℝ) * β))
      Filter.atTop Filter.atTop := by
  obtain ⟨r, hr_mono, hT, hS, hgam⟩ := exists_alternating_miller_seq hβ hg
    (exists_mem_millerSetT_gt hβ hg hbdd_up hliminf)
    (exists_mem_millerSetS_gt hβ hg hbdd_lo hlimsup)
  rw [Filter.tendsto_atTop_atTop]
  intro k
  let H : Finset ℚ := (Finset.range (2 * k + 1)).image r
  have hH_cov : millerCoverset c d (partRatVal g) H (((d - c : ℚ) : ℝ) * β) ≥ k :=
    le_millerCoverset_of_alternating hcd hr_mono
      (fun i _ ↦ hT i) (fun i _ ↦ hS i) (fun i _ ↦ hgam i)
  have hH_dom : ∀ q ∈ H, ∃ n : ℕ, q ∈ Q n := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨m, _, rfl⟩
    rcases Nat.even_or_odd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [show i + i = 2 * i by ring]
      exact hQ_cov _ (mem_millerSetT_iff.mp (hT i)).1
    · exact hQ_cov _ (mem_millerSetS_iff.mp (hS i)).1
  have hex_N : ∀ F : Finset ℚ, (∀ q ∈ F, ∃ n : ℕ, q ∈ Q n) → ∃ N : ℕ, F ⊆ Q N := by
    intro F; classical
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨0, Finset.empty_subset _⟩
    | @insert a F ha ih =>
      intro hall
      obtain ⟨n₁, hn₁⟩ := hall a (Finset.mem_insert_self a F)
      obtain ⟨n₂, hn₂⟩ := ih fun q hq ↦ hall q (Finset.mem_insert_of_mem hq)
      refine ⟨max n₁ n₂, Finset.insert_subset_iff.mpr
        ⟨hQ_mono (le_max_left n₁ n₂) hn₁, hn₂.trans (hQ_mono (le_max_right n₁ n₂))⟩⟩
  obtain ⟨N, hN⟩ := hex_N H hH_dom
  refine ⟨N, fun n hn ↦ hH_cov.trans ?_⟩
  exact le_millerCoverall_of_subset c d (partRatVal g) (hN.trans (hQ_mono hn)) _

end InfiniteCovering

/-! ### Rational step-function grid and restricted designated-interval Martin-Löf test -/

section DesignatedIntervalTest

private def insertRatSorted (q : ℚ) (l : List ℚ) : List ℚ :=
  (l.filter fun r ↦ decide (r < q)) ++ q :: (l.filter fun r ↦ decide (q < r))

private lemma mem_insertRatSorted_iff {q r : ℚ} {l : List ℚ} :
    r ∈ insertRatSorted q l ↔ r = q ∨ r ∈ l := by
  simp only [insertRatSorted, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨hr, _⟩ | rfl | ⟨hr, _⟩)
    · exact Or.inr hr
    · exact Or.inl rfl
    · exact Or.inr hr
  · rintro (rfl | hr)
    · exact Or.inr (Or.inl rfl)
    · rcases lt_trichotomy r q with hlt | rfl | hgt
      · exact Or.inl ⟨hr, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hr, hgt⟩)

private lemma pairwise_insertRatSorted (q : ℚ) {l : List ℚ} (hl : l.Pairwise (· < ·)) :
    (insertRatSorted q l).Pairwise (· < ·) := by
  have hlt : (l.filter fun r ↦ decide (r < q)).Pairwise (· < ·) :=
    hl.sublist List.filter_sublist
  have hgt : (l.filter fun r ↦ decide (q < r)).Pairwise (· < ·) :=
    hl.sublist List.filter_sublist
  rw [insertRatSorted, List.pairwise_append]
  refine ⟨hlt, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hgt⟩, fun x hx y hy ↦ ?_⟩
  · exact of_decide_eq_true (List.mem_filter.mp hr).2
  · have hxq : x < q := of_decide_eq_true (List.mem_filter.mp hx).2
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxq
    · exact hxq.trans (of_decide_eq_true (List.mem_filter.mp hy').2)

private lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {P : α → β → Bool} (hL : Computable L) (hP : Computable₂ P) :
    Computable fun a ↦ (L a).filter (P a) := by
  have hstep : Computable₂ fun (a : α) (b : β) ↦ cond (P a b) [b] ([] : List β) :=
    Computable₂.mk <| Computable.cond hP
      (Computable.list_cons.comp Computable.snd (Computable.const []))
      (Computable.const [])
  have haux := Primrec.list_flatten.to_comp.comp (Computable.list_map hL hstep)
  refine haux.of_eq fun a ↦ ?_
  suffices ∀ xs : List β, (xs.map fun b ↦ cond (P a b) [b] []).flatten = xs.filter (P a) from
    this (L a)
  intro xs; induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, List.filter_cons, ih]
    cases P a b <;> rfl

private lemma computable_insertRatSorted : Computable₂ insertRatSorted := by
  have hlt1 : Computable₂ fun (p : ℚ × List ℚ) (r : ℚ) ↦ decide (r < p.1) :=
    Computable₂.mk <| computable_decide_rat_lt Computable.snd (Computable.fst.comp Computable.fst)
  have hlt2 : Computable₂ fun (p : ℚ × List ℚ) (r : ℚ) ↦ decide (p.1 < r) :=
    Computable₂.mk <| computable_decide_rat_lt (Computable.fst.comp Computable.fst) Computable.snd
  exact Computable₂.mk <| Computable.list_append.comp
    (computable_list_filter Computable.snd hlt1)
    (Computable.list_cons.comp Computable.fst (computable_list_filter Computable.snd hlt2))

private lemma computable_list_foldr {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} (hf : Computable f) (init : σ)
    {g : β → σ → σ} (hg : Computable₂ g) :
    Computable fun a ↦ (f a).foldr g init := by
  have hrev : Computable fun a ↦ (f a).reverse := Primrec.list_reverse.to_comp.comp hf
  have hstep := Computable.option_casesOn (α := α × (ℕ × σ))
    (Computable.list_getElem?.comp (hrev.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (hg.comp Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (Computable.const init)
    (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair (Computable.list_length.comp hf))).of_eq fun a ↦ ?_
  suffices ∀ k : ℕ, k ≤ (f a).length →
      Nat.rec init (fun j ih ↦ Option.casesOn (f a).reverse[j]? ih fun b ↦ g b ih) k =
        ((f a).reverse.take k).reverse.foldr g init by
    have h := this (f a).length le_rfl
    rw [List.take_of_length_le (show (f a).reverse.length ≤ (f a).length by simp),
      List.reverse_reverse] at h
    exact h
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < (f a).reverse.length := by simpa using hk
    dsimp only
    rw [ih (Nat.le_of_lt hk), List.getElem?_eq_getElem hlt,
      List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.foldr_cons]

private lemma primrec_sublists' {α : Type*} [Primcodable α] :
    Primrec (@List.sublists' α) := by
  have hstep : Primrec₂ fun (_ : List α) (p : α × List α × List (List α)) ↦
      p.2.2 ++ p.2.2.map (List.cons p.1) := by
    refine Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) ?_
    refine Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) ?_
    exact Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  refine (Primrec.list_rec Primrec.id (Primrec.const [[]]) hstep).of_eq fun L ↦ ?_
  dsimp only [id]
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.sublists'_cons, ← ih]

private lemma primrec_sublists {α : Type*} [Primcodable α] :
    Primrec (@List.sublists α) := by
  have hcomp : Primrec fun L : List α ↦ (List.sublists' L.reverse).map List.reverse :=
    Primrec.list_map (primrec_sublists'.comp Primrec.list_reverse)
      (Primrec.list_reverse.comp Primrec.snd).to₂
  refine hcomp.of_eq fun L ↦ ?_
  rw [List.sublists'_reverse, List.map_map]
  have hid : (List.reverse ∘ @List.reverse α) = id := funext List.reverse_reverse
  rw [hid, List.map_id]

private lemma primrec_two_pow : Primrec fun n : ℕ ↦ (2 : ℕ) ^ n := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.pow_succ, ih]

private def millerRawEndpoints (c d : ℚ) (pts : List (ℚ × ℚ)) : List ℚ :=
  let allPts := ((pts.sublists.map (millerTest c d)).flatten.map fun I ↦ [I.1, I.2]).flatten
  [0, d - c] ++ allPts.filter fun r ↦ decide (0 ≤ r) && decide (r ≤ d - c)

private lemma mem_millerRawEndpoints_iff {c d : ℚ} {pts : List (ℚ × ℚ)} {r : ℚ} :
    r ∈ millerRawEndpoints c d pts ↔
      r = 0 ∨ r = d - c ∨
        (0 ≤ r ∧ r ≤ d - c ∧
          ∃ H ∈ pts.sublists, ∃ I ∈ millerTest c d H, r = I.1 ∨ r = I.2) := by
  simp only [millerRawEndpoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_filter, List.mem_flatten, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((rfl | rfl) | ⟨⟨_, ⟨I, ⟨_, ⟨H, hH, rfl⟩, hI⟩, rfl⟩, hr⟩, h0, hdc⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨h0, hdc, H, hH, I, hI,
        by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr⟩)
  · rintro (rfl | rfl | ⟨h0, hdc, H, hH, I, hI, hr⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨⟨[I.1, I.2], ⟨I, ⟨millerTest c d H, ⟨H, hH, rfl⟩, hI⟩, rfl⟩,
        by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr⟩, h0, hdc⟩

/-- Strictly increasing sorted rational partition `millerGrid c d pts` of `[0, d - c]`,
containing `0`, `d - c`, and all test interval endpoints in `[0, d - c]` over sublists of `pts`. -/
def millerGrid (c d : ℚ) (pts : List (ℚ × ℚ)) : List ℚ :=
  (millerRawEndpoints c d pts).foldr insertRatSorted []

/-- Unfolding identity for `millerGrid`. -/
theorem millerGrid_def (c d : ℚ) (pts : List (ℚ × ℚ)) :
    millerGrid c d pts =
      ([0, d - c] ++
        (((pts.sublists.map (millerTest c d)).flatten.map fun I ↦ [I.1, I.2]).flatten.filter
          fun r ↦ decide (0 ≤ r) && decide (r ≤ d - c))).foldr
        (fun q l ↦ (l.filter fun r ↦ decide (r < q)) ++ q :: (l.filter fun r ↦ decide (q < r)))
        [] := by rfl

private lemma mem_foldr_insertRatSorted_iff {L : List ℚ} {r : ℚ} :
    r ∈ L.foldr insertRatSorted [] ↔ r ∈ L := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, mem_insertRatSorted_iff, List.mem_cons, ih]

private lemma pairwise_foldr_insertRatSorted (L : List ℚ) :
    (L.foldr insertRatSorted []).Pairwise (· < ·) := by
  induction L with
  | nil => simp
  | cons a t ih => exact pairwise_insertRatSorted a ih

/-- Exact membership characterization for `millerGrid c d pts`. -/
theorem mem_millerGrid_iff {c d : ℚ} {pts : List (ℚ × ℚ)} {r : ℚ} :
    r ∈ millerGrid c d pts ↔
      r = 0 ∨ r = d - c ∨
        (0 ≤ r ∧ r ≤ d - c ∧
          ∃ H ∈ pts.sublists, ∃ I ∈ millerTest c d H, r = I.1 ∨ r = I.2) := by
  rw [millerGrid, mem_foldr_insertRatSorted_iff, mem_millerRawEndpoints_iff]

/-- The rational grid `millerGrid c d pts` is strictly increasing. -/
theorem pairwise_millerGrid (c d : ℚ) (pts : List (ℚ × ℚ)) :
    (millerGrid c d pts).Pairwise (· < ·) :=
  pairwise_foldr_insertRatSorted (millerRawEndpoints c d pts)

/-- Every point in `millerGrid c d pts` lies in `[0, d - c]` when `c < d`. -/
theorem millerGrid_bounds {c d : ℚ} (hc : c < d) (pts : List (ℚ × ℚ)) {r : ℚ}
    (hr : r ∈ millerGrid c d pts) : 0 ≤ r ∧ r ≤ d - c := by
  rcases mem_millerGrid_iff.mp hr with rfl | rfl | ⟨h0, hdc, _⟩
  · exact ⟨le_rfl, (sub_pos.mpr hc).le⟩
  · exact ⟨(sub_pos.mpr hc).le, le_rfl⟩
  · exact ⟨h0, hdc⟩

/-- Uniform computability of `millerGrid c d`. -/
theorem computable_millerGrid (c d : ℚ) : Computable (millerGrid c d) := by
  have htests : Computable fun pts : List (ℚ × ℚ) ↦
      (pts.sublists.map (millerTest c d)).flatten :=
    Primrec.list_flatten.to_comp.comp
      (Computable.list_map (primrec_sublists.to_comp.comp Computable.id)
        ((computable_millerTest c d).comp Computable.snd).to₂)
  have hallPts : Computable fun pts : List (ℚ × ℚ) ↦
      ((pts.sublists.map (millerTest c d)).flatten.map fun I : ℚ × ℚ ↦ [I.1, I.2]).flatten :=
    Primrec.list_flatten.to_comp.comp
      (Computable.list_map htests
        (Computable.list_cons.comp (Computable.fst.comp Computable.snd)
          (Computable.list_cons.comp (Computable.snd.comp Computable.snd)
            (Computable.const []))).to₂)
  have hpred : Computable₂ fun (_ : List (ℚ × ℚ)) (r : ℚ) ↦
      decide (0 ≤ r) && decide (r ≤ d - c) :=
    Computable₂.mk <| computable_bool_and
      (computable_decide_rat_le (Computable.const 0) Computable.snd)
      (computable_decide_rat_le Computable.snd (Computable.const (d - c)))
  have hraw : Computable (millerRawEndpoints c d) :=
    (Computable.list_append.comp (Computable.const [0, d - c])
      (computable_list_filter hallPts hpred)).of_eq fun _ ↦ rfl
  exact (computable_list_foldr hraw [] computable_insertRatSorted).of_eq fun _ ↦ rfl

private lemma grid_start_end {c d : ℚ} (hc : c < d) (pts : List (ℚ × ℚ)) :
    2 ≤ (millerGrid c d pts).length ∧
      (millerGrid c d pts).getD 0 0 = 0 ∧
      (millerGrid c d pts).getD ((millerGrid c d pts).length - 1) 0 = d - c := by
  have hpw := pairwise_millerGrid c d pts
  have h0_mem : (0 : ℚ) ∈ millerGrid c d pts := mem_millerGrid_iff.mpr (Or.inl rfl)
  have hdc_mem : d - c ∈ millerGrid c d pts := mem_millerGrid_iff.mpr (Or.inr (Or.inl rfl))
  obtain ⟨k₀, hk₀, hk₀_eq⟩ := List.getElem_of_mem h0_mem
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := List.getElem_of_mem hdc_mem
  have hk₀_len : k₀ < (millerGrid c d pts).length := hk₀
  have hk₁_len : k₁ < (millerGrid c d pts).length := hk₁
  have h0_lt_dc : (0 : ℚ) < d - c := sub_pos.mpr hc
  have hk₀_lt_k₁ : k₀ < k₁ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := (List.pairwise_iff_getElem.mp hpw) k₁ k₀ hk₁_len hk₀_len hlt
      linarith
  have hlen : 2 ≤ (millerGrid c d pts).length := by omega
  have hzero_idx : k₀ = 0 := by
    by_contra! hpos
    have hlt := (List.pairwise_iff_getElem.mp hpw) 0 k₀ (by omega) hk₀_len
      (Nat.pos_of_ne_zero hpos)
    have h0_pos : 0 < (millerGrid c d pts).length := by omega
    have hb := (millerGrid_bounds hc pts (List.getElem_mem h0_pos)).1
    linarith
  have hlast_idx : k₁ = (millerGrid c d pts).length - 1 := by
    by_contra! hne
    have hlast_lt : (millerGrid c d pts).length - 1 < (millerGrid c d pts).length := by omega
    have hlt := (List.pairwise_iff_getElem.mp hpw) k₁ ((millerGrid c d pts).length - 1)
      hk₁_len hlast_lt (by omega)
    have hb := (millerGrid_bounds hc pts (List.getElem_mem hlast_lt)).2
    linarith
  refine ⟨hlen, ?_, ?_⟩
  · refine (List.getD_eq_getElem _ _ (by omega : 0 < (millerGrid c d pts).length)).trans ?_
    subst hzero_idx
    exact hk₀_eq
  · have hlast_lt : (millerGrid c d pts).length - 1 < (millerGrid c d pts).length := by omega
    refine (List.getD_eq_getElem _ _ hlast_lt).trans ?_
    subst hlast_idx
    exact hk₁_eq

private lemma not_between_consecutive_pairwise_lt {L : List ℚ} (hL : L.Pairwise (· < ·))
    {k : ℕ} (hk : k + 1 < L.length) {r : ℚ} (hr : r ∈ L) :
    r ≤ L[k]'(by omega) ∨ L[k + 1] ≤ r := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
  rcases le_or_gt m k with hmk | hkm
  · rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact Or.inl le_rfl
    · exact Or.inl ((List.pairwise_iff_getElem.mp hL) m k hm (by omega) hlt).le
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkm) with hmk1 | hlt
    · subst hmk1; exact Or.inr le_rfl
    · exact Or.inr ((List.pairwise_iff_getElem.mp hL) (k + 1) m hk hm hlt).le

private lemma interval_mem_iff_midpoint_of_grid {c d : ℚ} (hc : c < d) {pts : List (ℚ × ℚ)}
    {k : ℕ} (hk : k + 1 < (millerGrid c d pts).length)
    {H : List (ℚ × ℚ)} (hH : H ∈ pts.sublists) {I : ℚ × ℚ} (hI : I ∈ millerTest c d H) :
    let u := (millerGrid c d pts)[k]'(by omega)
    let v := (millerGrid c d pts)[k + 1]
    let m := (u + v) / 2
    (I.1 ≤ u ∧ v ≤ I.2) ↔ (I.1 ≤ m ∧ m ≤ I.2) := by
  intro u v m
  have hpw := pairwise_millerGrid c d pts
  have huv : u < v :=
    (List.pairwise_iff_getElem.mp hpw) k (k + 1) (by omega) hk (Nat.lt_succ_self k)
  have hum : u < m := by dsimp only [m]; linarith
  have hmv : m < v := by dsimp only [m]; linarith
  have hu0 : 0 ≤ u := (millerGrid_bounds hc pts (List.getElem_mem (by omega))).1
  have hvdc : v ≤ d - c := (millerGrid_bounds hc pts (List.getElem_mem hk)).2
  have hno1 : I.1 ≤ u ∨ v ≤ I.1 := by
    by_cases hb : 0 ≤ I.1 ∧ I.1 ≤ d - c
    · exact not_between_consecutive_pairwise_lt hpw hk
        (mem_millerGrid_iff.mpr (Or.inr (Or.inr ⟨hb.1, hb.2, H, hH, I, hI, Or.inl rfl⟩)))
    · rw [not_and_or, not_le, not_le] at hb
      rcases hb with hlt0 | hgt
      · exact Or.inl (hlt0.le.trans hu0)
      · exact Or.inr (hvdc.trans hgt.le)
  have hno2 : I.2 ≤ u ∨ v ≤ I.2 := by
    by_cases hb : 0 ≤ I.2 ∧ I.2 ≤ d - c
    · exact not_between_consecutive_pairwise_lt hpw hk
        (mem_millerGrid_iff.mpr (Or.inr (Or.inr ⟨hb.1, hb.2, H, hH, I, hI, Or.inr rfl⟩)))
    · rw [not_and_or, not_le, not_le] at hb
      rcases hb with hlt0 | hgt
      · exact Or.inl (hlt0.le.trans hu0)
      · exact Or.inr (hvdc.trans hgt.le)
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans hum.le, hmv.le.trans h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases hno1 with hle | hge
      · exact hle
      · exfalso; linarith
    · rcases hno2 with hle | hge
      · exfalso; linarith
      · exact hge

private lemma interval_mem_real_iff_midpoint_of_grid {c d : ℚ} (hc : c < d) {pts : List (ℚ × ℚ)}
    {k : ℕ} (hk : k + 1 < (millerGrid c d pts).length)
    {H : List (ℚ × ℚ)} (hH : H ∈ pts.sublists) {I : ℚ × ℚ} (hI : I ∈ millerTest c d H)
    {x : ℝ} (hx_lo : (((millerGrid c d pts)[k]'(by omega) : ℚ) : ℝ) < x)
    (hx_hi : x < (((millerGrid c d pts)[k + 1] : ℚ) : ℝ)) :
    ((I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)) ↔
      (I.1 ≤ ((millerGrid c d pts)[k]'(by omega) + (millerGrid c d pts)[k + 1]) / 2 ∧
        ((millerGrid c d pts)[k]'(by omega) + (millerGrid c d pts)[k + 1]) / 2 ≤ I.2) := by
  have hmid := interval_mem_iff_midpoint_of_grid hc hk hH hI
  dsimp only at hmid
  rw [← hmid]
  set u := (millerGrid c d pts)[k]'(by omega)
  set v := (millerGrid c d pts)[k + 1]
  have hpw := pairwise_millerGrid c d pts
  have hu0 : 0 ≤ u := (millerGrid_bounds hc pts (List.getElem_mem (by omega))).1
  have hvdc : v ≤ d - c := (millerGrid_bounds hc pts (List.getElem_mem hk)).2
  have hno1 : I.1 ≤ u ∨ v ≤ I.1 := by
    by_cases hb : 0 ≤ I.1 ∧ I.1 ≤ d - c
    · exact not_between_consecutive_pairwise_lt hpw hk
        (mem_millerGrid_iff.mpr (Or.inr (Or.inr ⟨hb.1, hb.2, H, hH, I, hI, Or.inl rfl⟩)))
    · rw [not_and_or, not_le, not_le] at hb
      rcases hb with hlt0 | hgt
      · exact Or.inl (hlt0.le.trans hu0)
      · exact Or.inr (hvdc.trans hgt.le)
  have hno2 : I.2 ≤ u ∨ v ≤ I.2 := by
    by_cases hb : 0 ≤ I.2 ∧ I.2 ≤ d - c
    · exact not_between_consecutive_pairwise_lt hpw hk
        (mem_millerGrid_iff.mpr (Or.inr (Or.inr ⟨hb.1, hb.2, H, hH, I, hI, Or.inr rfl⟩)))
    · rw [not_and_or, not_le, not_le] at hb
      rcases hb with hlt0 | hgt
      · exact Or.inl (hlt0.le.trans hu0)
      · exact Or.inr (hvdc.trans hgt.le)
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · rcases hno1 with hle | hge
      · exact hle
      · exfalso; have : (v : ℝ) ≤ (I.1 : ℝ) := Rat.cast_le.mpr hge; linarith
    · rcases hno2 with hle | hge
      · exfalso; have : (I.2 : ℝ) ≤ (u : ℝ) := Rat.cast_le.mpr hle; linarith
      · exact hge
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_le.mpr h1).trans hx_lo.le, hx_hi.le.trans (Rat.cast_le.mpr h2)⟩

/-- On each open grid interval `(G[k], G[k+1])`, `millerCover c d H x` is constant and equal to
the rational midpoint cover count `millerCoverRat c d H ((G[k] + G[k+1]) / 2)` for every
`H ∈ pts.sublists`. -/
theorem millerCover_eq_millerCoverRat_of_mem_Ioo_grid {c d : ℚ} (hc : c < d)
    {pts : List (ℚ × ℚ)} {k : ℕ} (hk : k + 1 < (millerGrid c d pts).length)
    {H : List (ℚ × ℚ)} (hH : H ∈ pts.sublists) {x : ℝ}
    (hx_lo : (((millerGrid c d pts)[k]'(by omega) : ℚ) : ℝ) < x)
    (hx_hi : x < (((millerGrid c d pts)[k + 1] : ℚ) : ℝ)) :
    millerCover c d H x =
      millerCoverRat c d H
        (((millerGrid c d pts)[k]'(by omega) + (millerGrid c d pts)[k + 1]) / 2) := by
  rw [millerCover_def, millerCoverRat_def]
  congr 1
  refine List.map_congr_left fun I hI ↦ ?_
  have heqv := interval_mem_real_iff_midpoint_of_grid hc hk hH hI hx_lo hx_hi
  by_cases h : (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)
  · simp [Set.mem_Icc, h, heqv.mp h]
  · simp [Set.mem_Icc, h, mt heqv.mpr h]

/-- On each open grid interval `(G[k], G[k+1])`, whenever `sampleOfFinset (partRatVal g) Q = pts`,
`millerCoverall c d (partRatVal g) Q x` equals `millerCoverallRat c d pts ((G[k] + G[k+1]) / 2)`. -/
theorem millerCoverall_eq_millerCoverallRat_of_mem_Ioo_grid {c d : ℚ} (hc : c < d)
    {g : ℚ → ℚ} {Q : Finset ℚ} {pts : List (ℚ × ℚ)} (hsample : sampleOfFinset g Q = pts)
    {k : ℕ} (hk : k + 1 < (millerGrid c d pts).length) {x : ℝ}
    (hx_lo : (((millerGrid c d pts)[k]'(by omega) : ℚ) : ℝ) < x)
    (hx_hi : x < (((millerGrid c d pts)[k + 1] : ℚ) : ℝ)) :
    millerCoverall c d g Q x =
      millerCoverallRat c d pts
        (((millerGrid c d pts)[k]'(by omega) + (millerGrid c d pts)[k + 1]) / 2) := by
  rw [millerCoverall_eq_foldr_sublists, hsample, millerCoverallRat_def]
  congr 1
  refine List.map_congr_left fun H hH ↦ ?_
  exact millerCover_eq_millerCoverRat_of_mem_Ioo_grid hc hk hH hx_lo hx_hi

private lemma foldr_max_le_iff' {L : List ℕ} {B : ℕ} :
    L.foldr max 0 ≤ B ↔ ∀ a ∈ L, a ≤ B := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

/-- On each grid subinterval midpoint, `millerCoverallRat c d pts m ≤ millerCoverRat c d pts m + 1`
whenever `pts` has strictly increasing first coordinates. -/
theorem millerCoverallRat_le_millerCoverRat_add_one {c d : ℚ} (hc : c < d)
    {pts : List (ℚ × ℚ)} (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {k : ℕ} (hk : k + 1 < (millerGrid c d pts).length) :
    let m := ((millerGrid c d pts)[k]'(by omega) + (millerGrid c d pts)[k + 1]) / 2
    millerCoverallRat c d pts m ≤ millerCoverRat c d pts m + 1 := by
  intro m
  have hpw := pairwise_millerGrid c d pts
  have huv_q : (millerGrid c d pts)[k]'(by omega) < (millerGrid c d pts)[k + 1] :=
    (List.pairwise_iff_getElem.mp hpw) k (k + 1) (by omega) hk (Nat.lt_succ_self k)
  obtain ⟨x, hx_irr, hx_lo, hx_hi⟩ := exists_irrational_btwn (Rat.cast_lt.mpr huv_q)
  have hdc_ne : (d - c : ℚ) ≠ 0 := sub_ne_zero.mpr hc.ne'
  have hdc_pos : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hc
  set p : ℝ := x / ((d - c : ℚ) : ℝ)
  have hp_irr : Irrational p := irrational_div_ratCast_iff.mpr ⟨hdc_ne, hx_irr⟩
  have hpx : ((d - c : ℚ) : ℝ) * p = x := mul_div_cancel₀ x hdc_pos.ne'
  have hpts_sub : pts ∈ pts.sublists := List.mem_sublists.mpr (List.Sublist.refl pts)
  have hcov_pts : millerCover c d pts x = millerCoverRat c d pts m :=
    millerCover_eq_millerCoverRat_of_mem_Ioo_grid hc hk hpts_sub hx_lo hx_hi
  rw [millerCoverallRat_def, foldr_max_le_iff']
  intro v hv
  rcases List.mem_map.mp hv with ⟨H, hH, rfl⟩
  rw [← millerCover_eq_millerCoverRat_of_mem_Ioo_grid hc hk hH hx_lo hx_hi, ← hcov_pts, ← hpx]
  exact millerCover_sublist_le_of_lt_add_one hc hsort (List.mem_sublists.mp hH) hp_irr

/-- Designated intervals at level `i` for the rational step function `millerCoverallRat c d pts`:
consecutive grid intervals `(u_k, u_{k+1})` whose midpoint coverall strictly exceeds `2 ^ (i + 2)`.
-/
def millerDesignatedList (c d : ℚ) (pts : List (ℚ × ℚ)) (i : ℕ) : List (ℚ × ℚ) :=
  let g := millerGrid c d pts
  ((List.range (g.length - 1)).map fun k ↦ (g.getD k 0, g.getD (k + 1) 0)).filter
    fun p ↦ decide (2 ^ (i + 2) < millerCoverallRat c d pts ((p.1 + p.2) / 2))

/-- Unfolding identity for `millerDesignatedList`. -/
theorem millerDesignatedList_def (c d : ℚ) (pts : List (ℚ × ℚ)) (i : ℕ) :
    millerDesignatedList c d pts i =
      let g := millerGrid c d pts
      ((List.range (g.length - 1)).map fun k ↦ (g.getD k 0, g.getD (k + 1) 0)).filter
        fun p ↦ decide (2 ^ (i + 2) < millerCoverallRat c d pts ((p.1 + p.2) / 2)) := by rfl

/-- Uniform computability of `millerDesignatedList c d`. -/
theorem computable_millerDesignatedList (c d : ℚ) :
    Computable₂ (millerDesignatedList c d) := by
  have hg : Computable fun p : List (ℚ × ℚ) × ℕ ↦ millerGrid c d p.1 :=
    (computable_millerGrid c d).comp Computable.fst
  have hlen1 : Computable fun p : List (ℚ × ℚ) × ℕ ↦ (millerGrid c d p.1).length - 1 :=
    Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hg) (Computable.const 1)
  have hrange : Computable fun p : List (ℚ × ℚ) × ℕ ↦
      List.range ((millerGrid c d p.1).length - 1) :=
    Primrec.list_range.to_comp.comp hlen1
  have hgetD : Computable₂ fun (l : List ℚ) (k : ℕ) ↦ l.getD k 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp
  have hpairs : Computable fun p : List (ℚ × ℚ) × ℕ ↦
      (List.range ((millerGrid c d p.1).length - 1)).map fun k ↦
        ((millerGrid c d p.1).getD k 0, (millerGrid c d p.1).getD (k + 1) 0) :=
    Computable.list_map hrange
      ((hgetD.comp (hg.comp Computable.fst) Computable.snd).pair
        (hgetD.comp (hg.comp Computable.fst) (Computable.succ.comp Computable.snd))).to₂
  have hmid : Computable fun q : (List (ℚ × ℚ) × ℕ) × (ℚ × ℚ) ↦ (q.2.1 + q.2.2) / 2 :=
    computable_rat_div.comp
      (computable_rat_add.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.const (2 : ℚ))
  have hcov : Computable fun q : (List (ℚ × ℚ) × ℕ) × (ℚ × ℚ) ↦
      millerCoverallRat c d q.1.1 ((q.2.1 + q.2.2) / 2) :=
    (computable_millerCoverallRat c d).comp
      (Computable.fst.comp Computable.fst) hmid
  have hpow : Computable fun q : (List (ℚ × ℚ) × ℕ) × (ℚ × ℚ) ↦
      (2 : ℕ) ^ (q.1.2 + 2) :=
    primrec_two_pow.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 2))
  have hpred : Computable₂ fun (p : List (ℚ × ℚ) × ℕ) (ab : ℚ × ℚ) ↦
      decide (2 ^ (p.2 + 2) < millerCoverallRat c d p.1 ((ab.1 + ab.2) / 2)) :=
    Computable₂.mk <| Primrec.nat_lt.decide.to_comp.comp hpow hcov
  exact Computable₂.mk <| (computable_list_filter hpairs hpred).of_eq fun p ↦
    (millerDesignatedList_def c d p.1 p.2).symm

/-- The restricted designated-interval stage union $X_i^n$ at level `i` for sample list `pts`. -/
def millerDesignatedUnion (c d : ℚ) (pts : List (ℚ × ℚ)) (i : ℕ) : Set ℝ :=
  ⋃ p ∈ millerDesignatedList c d pts i, Set.Icc (p.1 : ℝ) (p.2 : ℝ)

/-- Unfolding identity for `millerDesignatedUnion`. -/
theorem millerDesignatedUnion_def (c d : ℚ) (pts : List (ℚ × ℚ)) (i : ℕ) :
    millerDesignatedUnion c d pts i =
      ⋃ p ∈ millerDesignatedList c d pts i, Set.Icc (p.1 : ℝ) (p.2 : ℝ) := by rfl

@[simp, grind =]
theorem mem_millerDesignatedUnion_iff {c d : ℚ} {pts : List (ℚ × ℚ)} {i : ℕ} {x : ℝ} :
    x ∈ millerDesignatedUnion c d pts i ↔
      ∃ p ∈ millerDesignatedList c d pts i, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ) := by
  simp only [millerDesignatedUnion_def, Set.mem_iUnion, Set.mem_Icc, exists_prop]

private lemma list_map_range_sum_rat (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma sum_subinterval_le_max_sub (u : ℕ → ℚ) (hu : ∀ k : ℕ, u k ≤ u (k + 1))
    (N : ℕ) (a b : ℚ) :
    ∑ k ∈ Finset.range N, (if a ≤ u k ∧ u (k + 1) ≤ b then u (k + 1) - u k else 0) ≤
      max (b - a) 0 := by
  by_cases hab : a ≤ b
  · let cl : ℚ → ℚ := fun x ↦ min (max x a) b
    have hcl_mono : ∀ {x y : ℚ}, x ≤ y → cl x ≤ cl y := fun hxy ↦
      min_le_min (max_le_max hxy le_rfl) le_rfl
    have hcl_lo : ∀ x : ℚ, a ≤ cl x := fun x ↦ le_min (le_max_right x a) hab
    have hcl_hi : ∀ x : ℚ, cl x ≤ b := fun x ↦ min_le_right _ _
    have hterm : ∀ k : ℕ,
        (if a ≤ u k ∧ u (k + 1) ≤ b then u (k + 1) - u k else 0) ≤
          cl (u (k + 1)) - cl (u k) := by
      intro k
      split_ifs with h
      · have huk_le : cl (u k) = u k := by
          dsimp only [cl]
          rw [max_eq_left h.1, min_eq_left ((hu k).trans h.2)]
        have huk1_le : cl (u (k + 1)) = u (k + 1) := by
          dsimp only [cl]
          rw [max_eq_left (h.1.trans (hu k)), min_eq_left h.2]
        rw [huk_le, huk1_le]
      · exact sub_nonneg.mpr (hcl_mono (hu k))
    calc ∑ k ∈ Finset.range N, (if a ≤ u k ∧ u (k + 1) ≤ b then u (k + 1) - u k else 0)
        ≤ ∑ k ∈ Finset.range N, (cl (u (k + 1)) - cl (u k)) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = cl (u N) - cl (u 0) := Finset.sum_range_sub (fun k ↦ cl (u k)) N
      _ ≤ b - a := sub_le_sub (hcl_hi _) (hcl_lo _)
      _ ≤ max (b - a) 0 := le_max_left _ _
  · have hzero : ∀ k : ℕ,
        (if a ≤ u k ∧ u (k + 1) ≤ b then u (k + 1) - u k else 0) = 0 := fun k ↦ by
      rw [ite_eq_right_iff]
      intro ⟨h1, h2⟩
      exact absurd (h1.trans ((hu k).trans h2)) hab
    simp [hzero]

private lemma sum_coverRat_mul_width_le {c d : ℚ} (hc : c < d) (pts : List (ℚ × ℚ)) :
    let G := millerGrid c d pts
    ∑ k ∈ Finset.range (G.length - 1),
        (millerCoverRat c d pts ((G.getD k 0 + G.getD (k + 1) 0) / 2) : ℚ) *
          (G.getD (k + 1) 0 - G.getD k 0) ≤
      millerTestMeasure c d pts := by
  intro G
  have hpw := pairwise_millerGrid c d pts
  have hpts_sub : pts ∈ pts.sublists := List.mem_sublists.mpr (List.Sublist.refl pts)
  have hterm : ∀ k ∈ Finset.range (G.length - 1),
      (millerCoverRat c d pts ((G.getD k 0 + G.getD (k + 1) 0) / 2) : ℚ) *
          (G.getD (k + 1) 0 - G.getD k 0) =
        ((millerTest c d pts).map fun I ↦
          if I.1 ≤ G.getD k 0 ∧ G.getD (k + 1) 0 ≤ I.2
          then G.getD (k + 1) 0 - G.getD k 0 else 0).sum := by
    intro k hk
    have hk_lt : k + 1 < G.length := by rw [Finset.mem_range] at hk; omega
    have hu_eq : G.getD k 0 = G[k]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hv_eq : G.getD (k + 1) 0 = G[k + 1] := List.getD_eq_getElem _ _ hk_lt
    rw [millerCoverRat_def, Nat.cast_list_sum, List.map_map]
    simp only [Function.comp_def]
    rw [← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun I hI ↦ ?_
    have heqv := interval_mem_iff_midpoint_of_grid hc hk_lt hpts_sub hI
    rw [← hu_eq, ← hv_eq] at heqv
    split_ifs with h1 h2 h2
    · norm_num
    · exact absurd (heqv.mpr h1) h2
    · exact absurd (heqv.mp h2) h1
    · norm_num
  rw [Finset.sum_congr rfl hterm]
  have hswap : ∀ L : List (ℚ × ℚ),
      ∑ k ∈ Finset.range (G.length - 1),
        (L.map fun I ↦ if I.1 ≤ G.getD k 0 ∧ G.getD (k + 1) 0 ≤ I.2
          then G.getD (k + 1) 0 - G.getD k 0 else 0).sum =
      (L.map fun I ↦ ∑ k ∈ Finset.range (G.length - 1),
        if I.1 ≤ G.getD k 0 ∧ G.getD (k + 1) 0 ≤ I.2
        then G.getD (k + 1) 0 - G.getD k 0 else 0).sum := by
    intro L; induction L with
    | nil => simp
    | cons I rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [hswap, millerTestMeasure_def]
  let u : ℕ → ℚ := fun k ↦ if k < G.length then G.getD k 0 else d - c
  have hu_mono : ∀ k : ℕ, u k ≤ u (k + 1) := by
    intro k; dsimp only [u]
    split_ifs with h1 h2 h2
    · rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
      exact ((List.pairwise_iff_getElem.mp hpw) k (k + 1) h1 h2 (Nat.lt_succ_self k)).le
    · rw [List.getD_eq_getElem _ _ h1]
      exact (millerGrid_bounds hc pts (List.getElem_mem h1)).2
    · omega
    · exact le_rfl
  have hlist_le : ∀ L : List (ℚ × ℚ),
      (L.map fun I ↦ ∑ k ∈ Finset.range (G.length - 1),
        if I.1 ≤ G.getD k 0 ∧ G.getD (k + 1) 0 ≤ I.2
        then G.getD (k + 1) 0 - G.getD k 0 else 0).sum ≤
      (L.map fun I ↦ max (I.2 - I.1) 0).sum := by
    intro L; induction L with
    | nil => simp
    | cons I rest ih =>
      simp only [List.map_cons, List.sum_cons]
      refine add_le_add ?_ ih
      have heq_sum :
          ∑ k ∈ Finset.range (G.length - 1),
            (if I.1 ≤ G.getD k 0 ∧ G.getD (k + 1) 0 ≤ I.2
              then G.getD (k + 1) 0 - G.getD k 0 else 0) =
          ∑ k ∈ Finset.range (G.length - 1),
            (if I.1 ≤ u k ∧ u (k + 1) ≤ I.2 then u (k + 1) - u k else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k + 1 < G.length := by rw [Finset.mem_range] at hk; omega
        simp only [u, show k < G.length by omega, hk_lt, ↓reduceIte]
      rw [heq_sum]
      exact sum_subinterval_le_max_sub u hu_mono (G.length - 1) I.1 I.2
  exact hlist_le (millerTest c d pts)

private lemma volume_iUnion_list_Icc_le (L : List (ℚ × ℚ)) (hL : ∀ p ∈ L, p.1 ≤ p.2) :
    volume (⋃ p ∈ L, Set.Icc (p.1 : ℝ) (p.2 : ℝ)) ≤
      ENNReal.ofReal (((L.map fun p ↦ p.2 - p.1).sum : ℚ) : ℝ) := by
  induction L with
  | nil => simp
  | cons p rest ih =>
    have hp := hL p List.mem_cons_self
    have hrest := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    have hsum_nonneg : 0 ≤ (rest.map fun q ↦ q.2 - q.1).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        exact sub_nonneg.mpr (hL q (List.mem_cons_of_mem _ hq))
    have hset : (⋃ q ∈ (p :: rest), Set.Icc (q.1 : ℝ) (q.2 : ℝ)) =
        Set.Icc (p.1 : ℝ) (p.2 : ℝ) ∪ ⋃ q ∈ rest, Set.Icc (q.1 : ℝ) (q.2 : ℝ) := by
      ext x; simp
    rw [hset]
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    calc volume (Set.Icc (p.1 : ℝ) (p.2 : ℝ)) +
          volume (⋃ q ∈ rest, Set.Icc (q.1 : ℝ) (q.2 : ℝ))
        ≤ ENNReal.ofReal ((p.2 : ℝ) - (p.1 : ℝ)) +
            ENNReal.ofReal (((rest.map fun q ↦ q.2 - q.1).sum : ℚ) : ℝ) := by
          rw [Real.volume_Icc]; exact add_le_add le_rfl hrest
      _ = ENNReal.ofReal ((((p :: rest).map fun q ↦ q.2 - q.1).sum : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr (Rat.cast_le.mpr hp))
            (Rat.cast_nonneg.mpr hsum_nonneg)]
          simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_sub]

private lemma list_filter_map_sum_rat {α : Type*} (L : List α) (P : α → Bool) (f : α → ℚ) :
    ((L.filter P).map f).sum = (L.map fun x ↦ if P x then f x else 0).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : P a <;> simp [ih]

/-- Lebesgue measure bound for each stage `millerDesignatedUnion c d pts i`: when `0 ≤ c < d`,
`d - c ≤ 1`, and `pts` is a sorted monotone graph sample in `[0, 1)`, the union of restricted
designated intervals at level `i` has Lebesgue measure at most `2⁻¹ ^ (i + 1)`. -/
theorem volume_millerDesignatedUnion_le {c d : ℚ} (hc0 : 0 ≤ c) (hc : c < d) (hdc : d - c ≤ 1)
    {pts : List (ℚ × ℚ)} (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hmono : (pts.map Prod.snd).Pairwise (· ≤ ·))
    (hrng : ∀ p ∈ pts, 0 ≤ p.2 ∧ p.2 ≤ 1) (i : ℕ) :
    volume (millerDesignatedUnion c d pts i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
  have hpw := pairwise_millerGrid c d pts
  obtain ⟨hlen, hG0, hGlast⟩ := grid_start_end hc pts
  have hle_pairs : ∀ p ∈ millerDesignatedList c d pts i, p.1 ≤ p.2 := by
    intro p hp
    rw [millerDesignatedList_def, List.mem_filter, List.mem_map] at hp
    rcases hp.1 with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    have hk0 : k < (millerGrid c d pts).length := by omega
    have hk1 : k + 1 < (millerGrid c d pts).length := by omega
    rw [List.getD_eq_getElem _ _ hk0, List.getD_eq_getElem _ _ hk1]
    exact ((List.pairwise_iff_getElem.mp hpw) k (k + 1) hk0 hk1 (Nat.lt_succ_self k)).le
  have hmeas_sum :
      (2 : ℚ) ^ (i + 2) * ((millerDesignatedList c d pts i).map fun p ↦ p.2 - p.1).sum ≤ 2 := by
    rw [millerDesignatedList_def, list_filter_map_sum_rat, List.map_map, list_map_range_sum_rat]
    have hsum_step :
        (2 : ℚ) ^ (i + 2) * ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
            (if decide (2 ^ (i + 2) <
                millerCoverallRat c d pts
                  (((millerGrid c d pts).getD k 0 + (millerGrid c d pts).getD (k + 1) 0) / 2))
              then (millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0 else 0) ≤
          ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
            (millerCoverallRat c d pts
                (((millerGrid c d pts).getD k 0 +
                  (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) *
              ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k + 1 < (millerGrid c d pts).length := by rw [Finset.mem_range] at hk; omega
      have hk0 : k < (millerGrid c d pts).length := by omega
      have hw_nonneg :
          0 ≤ (millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0 := by
        rw [List.getD_eq_getElem _ _ hk0, List.getD_eq_getElem _ _ hk_lt]
        exact sub_nonneg.mpr
          ((List.pairwise_iff_getElem.mp hpw) k (k + 1) hk0 hk_lt (Nat.lt_succ_self k)).le
      split_ifs with hgt
      · rw [decide_eq_true_eq] at hgt
        have hnat : ((2 ^ (i + 2) : ℕ) : ℚ) ≤
            (millerCoverallRat c d pts
              (((millerGrid c d pts).getD k 0 +
                (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) := by
          exact_mod_cast hgt.le
        push_cast at hnat
        exact mul_le_mul_of_nonneg_right hnat hw_nonneg
      · rw [mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hw_nonneg
    have hcov_all_le :
        ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
            (millerCoverallRat c d pts
                (((millerGrid c d pts).getD k 0 +
                  (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) *
              ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0) ≤
          millerTestMeasure c d pts + (d - c) := by
      have hpoint :
          ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
              (millerCoverallRat c d pts
                  (((millerGrid c d pts).getD k 0 +
                    (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) *
                ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0) ≤
            ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
              ((millerCoverRat c d pts
                  (((millerGrid c d pts).getD k 0 +
                    (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) + 1) *
                ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k + 1 < (millerGrid c d pts).length := by rw [Finset.mem_range] at hk; omega
        have hk0 : k < (millerGrid c d pts).length := by omega
        have hw_nonneg :
            0 ≤ (millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0 := by
          rw [List.getD_eq_getElem _ _ hk0, List.getD_eq_getElem _ _ hk_lt]
          exact sub_nonneg.mpr
            ((List.pairwise_iff_getElem.mp hpw) k (k + 1) hk0 hk_lt (Nat.lt_succ_self k)).le
        have h1 := millerCoverallRat_le_millerCoverRat_add_one hc hsort hk_lt
        rw [← List.getD_eq_getElem _ _ hk0, ← List.getD_eq_getElem _ _ hk_lt] at h1
        have h1q :
            (millerCoverallRat c d pts
              (((millerGrid c d pts).getD k 0 +
                (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) ≤
            (millerCoverRat c d pts
              (((millerGrid c d pts).getD k 0 +
                (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) + 1 := by
          exact_mod_cast h1
        exact mul_le_mul_of_nonneg_right h1q hw_nonneg
      have htel :
          ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
            ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0) = d - c := by
        rw [Finset.sum_range_sub (fun k ↦ (millerGrid c d pts).getD k 0), hGlast, hG0, sub_zero]
      calc ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
              (millerCoverallRat c d pts
                  (((millerGrid c d pts).getD k 0 +
                    (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) *
                ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0)
          ≤ ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
              ((millerCoverRat c d pts
                  (((millerGrid c d pts).getD k 0 +
                    (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) *
                ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0) +
                ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0)) := by
            refine hpoint.trans_eq (Finset.sum_congr rfl fun k _ ↦ by ring)
        _ = ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
                (millerCoverRat c d pts
                    (((millerGrid c d pts).getD k 0 +
                      (millerGrid c d pts).getD (k + 1) 0) / 2) : ℚ) *
                  ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0) +
              ∑ k ∈ Finset.range ((millerGrid c d pts).length - 1),
                ((millerGrid c d pts).getD (k + 1) 0 - (millerGrid c d pts).getD k 0) :=
            Finset.sum_add_distrib
        _ ≤ millerTestMeasure c d pts + (d - c) :=
            add_le_add (sum_coverRat_mul_width_le hc pts) htel.le
    have htm_le : millerTestMeasure c d pts ≤ 1 := by
      by_cases hne : pts = []
      · subst hne; simp [millerTestMeasure_def, millerTest_def]
      · have hm := millerTestMeasure_le hc0 hc hsort hmono hne
        have hlast1 := (hrng _ (List.getLast_mem hne)).2
        have hhead0 := (hrng _ (List.head_mem hne)).1
        linarith
    exact hsum_step.trans (hcov_all_le.trans (by linarith))
  have hsum_le : ((millerDesignatedList c d pts i).map fun p ↦ p.2 - p.1).sum ≤
      (2⁻¹ : ℚ) ^ (i + 1) := by
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (i + 2) := by positivity
    have hdiv := (le_div_iff₀' hpow_pos).mpr hmeas_sum
    refine hdiv.trans_eq ?_
    rw [show i + 2 = (i + 1) + 1 by omega, pow_succ, inv_pow]
    field_simp
  rw [millerDesignatedUnion_def]
  refine (volume_iUnion_list_Icc_le _ hle_pairs).trans ?_
  calc ENNReal.ofReal ((((millerDesignatedList c d pts i).map fun p ↦ p.2 - p.1).sum : ℚ) : ℝ)
      ≤ ENNReal.ofReal (((2⁻¹ : ℚ) ^ (i + 1) : ℚ) : ℝ) :=
        ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hsum_le)
    _ = (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
        push_cast
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]

private lemma sublist_of_pairwise_fst_lt_subset {L₁ L₂ : List (ℚ × ℚ)}
    (h1 : (L₁.map Prod.fst).Pairwise (· < ·)) (h2 : (L₂.map Prod.fst).Pairwise (· < ·))
    (hsub : ∀ p ∈ L₁, p ∈ L₂) : List.Sublist L₁ L₂ := by
  induction L₂ generalizing L₁ with
  | nil =>
    cases L₁ with
    | nil => exact List.Sublist.slnil
    | cons a s => exact absurd (hsub a List.mem_cons_self) List.not_mem_nil
  | cons b t ih =>
    have h2' := List.pairwise_cons.mp (by simpa only [List.map_cons] using h2)
    cases L₁ with
    | nil => exact List.nil_sublist _
    | cons a s =>
      have h1' := List.pairwise_cons.mp (by simpa only [List.map_cons] using h1)
      obtain hat | hat := List.mem_cons.mp (hsub a List.mem_cons_self)
      · subst hat
        refine List.Sublist.cons_cons a (ih h1'.2 h2'.2 fun x hx ↦ ?_)
        rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem _ hx)) with rfl | hxt
        · exact absurd (h1'.1 x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)) (lt_irrefl _)
        · exact hxt
      · refine List.Sublist.cons b (ih h1 h2'.2 fun x hx ↦ ?_)
        obtain hxb | hxt := List.mem_cons.mp (hsub x hx)
        · obtain hxa | hxs := List.mem_cons.mp hx
          · subst hxa; subst hxb
            exact absurd (h2'.1 _ (List.mem_map.mpr ⟨_, hat, rfl⟩)) (lt_irrefl _)
          · have hb_lt := h2'.1 a.1 (List.mem_map.mpr ⟨a, hat, rfl⟩)
            have ha_lt := h1'.1 x.1 (List.mem_map.mpr ⟨x, hxs, rfl⟩)
            rw [hxb] at ha_lt
            exact absurd (hb_lt.trans ha_lt) (lt_irrefl _)
        · exact hxt

private lemma millerGrid_subset_of_sublist {c d : ℚ} {pts₁ pts₂ : List (ℚ × ℚ)}
    (hsub : List.Sublist pts₁ pts₂) :
    ∀ r ∈ millerGrid c d pts₁, r ∈ millerGrid c d pts₂ := by
  intro r hr
  rcases mem_millerGrid_iff.mp hr with rfl | rfl | ⟨h0, hdc, H, hH, I, hI, hrI⟩
  · exact mem_millerGrid_iff.mpr (Or.inl rfl)
  · exact mem_millerGrid_iff.mpr (Or.inr (Or.inl rfl))
  · exact mem_millerGrid_iff.mpr (Or.inr (Or.inr ⟨h0, hdc, H,
      List.mem_sublists.mpr ((List.mem_sublists.mp hH).trans hsub), I, hI, hrI⟩))

private lemma millerCoverallRat_mono_of_sublist (c d : ℚ) {pts₁ pts₂ : List (ℚ × ℚ)}
    (hsub : List.Sublist pts₁ pts₂) (x : ℚ) :
    millerCoverallRat c d pts₁ x ≤ millerCoverallRat c d pts₂ x := by
  rw [millerCoverallRat_def, millerCoverallRat_def, foldr_max_le_iff']
  intro v hv
  rcases List.mem_map.mp hv with ⟨H, hH, rfl⟩
  have hH₂ : H ∈ pts₂.sublists := List.mem_sublists.mpr ((List.mem_sublists.mp hH).trans hsub)
  exact foldr_max_le_iff'.mp le_rfl _ (List.mem_map.mpr ⟨H, hH₂, rfl⟩)

private lemma exists_subinterval_mem_Icc_of_getD {L : List ℚ}
    {a b : ℕ} (hab : a < b) {x : ℝ}
    (hx_lo : (L.getD a 0 : ℝ) ≤ x) (hx_hi : x ≤ (L.getD b 0 : ℝ)) :
    ∃ j : ℕ, a ≤ j ∧ j < b ∧ (L.getD j 0 : ℝ) ≤ x ∧ x ≤ (L.getD (j + 1) 0 : ℝ) := by
  have hle : a + 1 ≤ b := hab
  clear hab
  induction b, hle using Nat.le_induction with
  | base => exact ⟨a, le_rfl, Nat.lt_succ_self a, hx_lo, hx_hi⟩
  | succ m hm ih =>
    by_cases hxm : x ≤ (L.getD m 0 : ℝ)
    · obtain ⟨j, hj1, hj2, hlo, hhi⟩ := ih hxm
      exact ⟨j, hj1, Nat.lt_succ_of_lt hj2, hlo, hhi⟩
    · push Not at hxm
      exact ⟨m, Nat.le_of_lt hm, Nat.lt_succ_self m, hxm.le, hx_hi⟩

/-- Sublist monotonicity for `millerDesignatedUnion`: if `pts₁` is a sublist of `pts₂`, then
`millerDesignatedUnion c d pts₁ i ⊆ millerDesignatedUnion c d pts₂ i`. -/
theorem millerDesignatedUnion_mono_of_sublist {c d : ℚ} (hc : c < d) {pts₁ pts₂ : List (ℚ × ℚ)}
    (hsub : List.Sublist pts₁ pts₂) (i : ℕ) :
    millerDesignatedUnion c d pts₁ i ⊆ millerDesignatedUnion c d pts₂ i := by
  intro x hx
  rcases mem_millerDesignatedUnion_iff.mp hx with ⟨p, hp, hx_lo, hx_hi⟩
  rw [millerDesignatedList_def, List.mem_filter, List.mem_map] at hp
  rcases hp with ⟨⟨k, hk, rfl⟩, hcov⟩
  rw [List.mem_range] at hk
  rw [decide_eq_true_eq] at hcov
  have hk₁ : k < (millerGrid c d pts₁).length := by omega
  have hk₂ : k + 1 < (millerGrid c d pts₁).length := by omega
  have hpw₁ := pairwise_millerGrid c d pts₁
  have hpw₂ := pairwise_millerGrid c d pts₂
  have hu_mem : (millerGrid c d pts₁).getD k 0 ∈ millerGrid c d pts₂ := by
    rw [List.getD_eq_getElem _ _ hk₁]
    exact millerGrid_subset_of_sublist hsub _ (List.getElem_mem hk₁)
  have hv_mem : (millerGrid c d pts₁).getD (k + 1) 0 ∈ millerGrid c d pts₂ := by
    rw [List.getD_eq_getElem _ _ hk₂]
    exact millerGrid_subset_of_sublist hsub _ (List.getElem_mem hk₂)
  obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hu_mem
  obtain ⟨b, hb, hb_eq⟩ := List.getElem_of_mem hv_mem
  have ha_len : a < (millerGrid c d pts₂).length := ha
  have hb_len : b < (millerGrid c d pts₂).length := hb
  have huv : (millerGrid c d pts₁).getD k 0 < (millerGrid c d pts₁).getD (k + 1) 0 := by
    rw [List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂]
    exact (List.pairwise_iff_getElem.mp hpw₁) k (k + 1) hk₁ hk₂ (Nat.lt_succ_self k)
  have hab : a < b := by
    by_contra! hba
    rcases eq_or_lt_of_le hba with rfl | hlt
    · rw [ha_eq] at hb_eq; linarith
    · have := (List.pairwise_iff_getElem.mp hpw₂) b a hb_len ha_len hlt
      linarith
  have hx_lo' : ((millerGrid c d pts₂).getD a 0 : ℝ) ≤ x := by
    rwa [List.getD_eq_getElem _ _ ha_len, ha_eq]
  have hx_hi' : x ≤ ((millerGrid c d pts₂).getD b 0 : ℝ) := by
    rwa [List.getD_eq_getElem _ _ hb_len, hb_eq]
  obtain ⟨j, hj1, hj2, hj_lo, hj_hi⟩ := exists_subinterval_mem_Icc_of_getD hab hx_lo' hx_hi'
  have hj_lt : j < (millerGrid c d pts₂).length := by omega
  have hj1_lt : j + 1 < (millerGrid c d pts₂).length := by omega
  refine mem_millerDesignatedUnion_iff.mpr
    ⟨((millerGrid c d pts₂).getD j 0, (millerGrid c d pts₂).getD (j + 1) 0), ?_, hj_lo, hj_hi⟩
  rw [millerDesignatedList_def, List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine ⟨⟨j, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
  set m' := ((millerGrid c d pts₂).getD j 0 + (millerGrid c d pts₂).getD (j + 1) 0) / 2
  have hGj_le : (millerGrid c d pts₁).getD k 0 ≤ (millerGrid c d pts₂).getD j 0 := by
    rcases eq_or_lt_of_le hj1 with rfl | hlt
    · rw [List.getD_eq_getElem _ _ ha_len, ha_eq]
    · rw [← ha_eq, List.getD_eq_getElem _ _ hj_lt]
      exact ((List.pairwise_iff_getElem.mp hpw₂) a j ha_len hj_lt hlt).le
  have hGj1_le :
      (millerGrid c d pts₂).getD (j + 1) 0 ≤ (millerGrid c d pts₁).getD (k + 1) 0 := by
    rcases eq_or_lt_of_le (show j + 1 ≤ b by omega) with hjb | hlt
    · rw [hjb, List.getD_eq_getElem _ _ hb_len, hb_eq]
    · rw [← hb_eq, List.getD_eq_getElem _ _ hj1_lt]
      exact ((List.pairwise_iff_getElem.mp hpw₂) (j + 1) b hj1_lt hb_len hlt).le
  have hGjj1 : (millerGrid c d pts₂).getD j 0 < (millerGrid c d pts₂).getD (j + 1) 0 := by
    rw [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ hj1_lt]
    exact (List.pairwise_iff_getElem.mp hpw₂) j (j + 1) hj_lt hj1_lt (Nat.lt_succ_self j)
  have hm'_lo : (((millerGrid c d pts₁)[k] : ℚ) : ℝ) < (m' : ℝ) := by
    rw [← List.getD_eq_getElem _ _ hk₁]
    exact_mod_cast (by dsimp only [m']; linarith : (millerGrid c d pts₁).getD k 0 < m')
  have hm'_hi : (m' : ℝ) < (((millerGrid c d pts₁)[k + 1] : ℚ) : ℝ) := by
    rw [← List.getD_eq_getElem _ _ hk₂]
    exact_mod_cast (by dsimp only [m']; linarith : m' < (millerGrid c d pts₁).getD (k + 1) 0)
  have hcov_eq : millerCoverallRat c d pts₁ m' =
      millerCoverallRat c d pts₁
        (((millerGrid c d pts₁).getD k 0 + (millerGrid c d pts₁).getD (k + 1) 0) / 2) := by
    rw [millerCoverallRat_def, millerCoverallRat_def]
    congr 1
    refine List.map_congr_left fun H hH ↦ ?_
    rw [← millerCover_ratCast c d H m', List.getD_eq_getElem _ _ hk₁,
      List.getD_eq_getElem _ _ hk₂]
    exact millerCover_eq_millerCoverRat_of_mem_Ioo_grid hc hk₂ hH hm'_lo hm'_hi
  exact hcov.trans_le (hcov_eq.symm.trans_le (millerCoverallRat_mono_of_sublist c d hsub m'))

/-- Stage monotonicity of `millerDesignatedUnion` along any `IsGraphApproxSeq g pts`. -/
theorem millerDesignatedUnion_mono_of_isGraphApproxSeq {c d : ℚ} (hc : c < d) {g : ℚ →. ℚ}
    {pts : ℕ → List (ℚ × ℚ)} (hpts : IsGraphApproxSeq g pts) (i : ℕ) :
    Monotone fun n ↦ millerDesignatedUnion c d (pts n) i := by
  obtain ⟨_, hpw, hmono, _, _⟩ := isGraphApproxSeq_iff.mp hpts
  exact monotone_nat_of_le_succ fun n ↦
    millerDesignatedUnion_mono_of_sublist hc
      (sublist_of_pairwise_fst_lt_subset (hpw n) (hpw (n + 1)) (hmono n)) i

/-- Full level-union Lebesgue measure bound `volume (⋃ n, X_i^n) ≤ 2⁻¹ ^ (i + 1)` along any
graph approximation sequence `pts` of a monotone translation function `g`. -/
theorem volume_iUnion_millerDesignatedUnion_le {c d : ℚ} (hc0 : 0 ≤ c) (hc : c < d)
    (hdc : d - c ≤ 1) {g : ℚ →. ℚ} {β α : ℝ} (hg : IsMonotoneTranslationFn g β α)
    {pts : ℕ → List (ℚ × ℚ)} (hpts : IsGraphApproxSeq g pts) (i : ℕ) :
    volume (⋃ n : ℕ, millerDesignatedUnion c d (pts n) i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
  obtain ⟨htrans, hg_mono⟩ := isMonotoneTranslationFn_iff.mp hg
  obtain ⟨_, _, hunit, _, _⟩ := isTranslationFn_iff.mp htrans
  obtain ⟨_, hpw, _, hsound, _⟩ := isGraphApproxSeq_iff.mp hpts
  have hmono_set := millerDesignatedUnion_mono_of_isGraphApproxSeq hc hpts i
  refine le_of_tendsto (MeasureTheory.tendsto_measure_iUnion_atTop hmono_set) ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hsnd_pw : ((pts n).map Prod.snd).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < (pts n).length := by simpa using ha
    have hb' : b < (pts n).length := by simpa using hb
    have hlt := pairwise_fst_lt (hpw n) hab hb'
    rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at hlt
    obtain ⟨hda, hva⟩ := hsound n (pts n)[a] (List.getElem_mem ha')
    obtain ⟨hdb, hvb⟩ := hsound n (pts n)[b] (List.getElem_mem hb')
    simpa only [List.getElem_map, hva, hvb] using hg_mono hda hdb hlt.le
  have hrng : ∀ p ∈ pts n, 0 ≤ p.2 ∧ p.2 ≤ 1 := by
    intro p hp
    obtain ⟨hd, hv⟩ := hsound n p hp
    obtain ⟨_, _, h0, h1⟩ := hunit p.1 hd
    exact ⟨hv ▸ h0, (hv ▸ h1).le⟩
  exact volume_millerDesignatedUnion_le hc0 hc hdc (hpw n) hsnd_pw hrng i

end DesignatedIntervalTest

/-! ### Existence of the difference-quotient left limit and generalized BLP theorem -/

section GeneralizedLimitTheorem

/-- Existence of the left limit for Martin-Löf random $\beta \in (0, 1)$: for every nondecreasing
translation function $g$ from $\beta$ to $\alpha$, there exists $d \ge 0$ such that
$(\alpha - g(q)) / (\beta - q) \to d$ along `ratLeftFilter β`. -/
theorem exists_tendsto_quotient_of_isMonotoneTranslationFn {g : ℚ →. ℚ} {β α : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hrand : IsRealMartinLofRandom β)
    (hg : IsMonotoneTranslationFn g β α) :
    ∃ d : ℝ, 0 ≤ d ∧ Filter.Tendsto
      (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ))) (ratLeftFilter β) (nhds d) :=
  by
  let f : ℚ → ℝ := fun q ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ))
  obtain ⟨hbdd_up, hbdd_lo⟩ := isBoundedUnder_quotient_of_isMonotoneTranslationFn hβ hrand hg
  have _ : Filter.NeBot (ratLeftFilter β) := ratLeftFilter_neBot β
  let L₁ : ℝ := Filter.liminf f (ratLeftFilter β)
  let L₂ : ℝ := Filter.limsup f (ratLeftFilter β)
  have hL₁_le_L₂ : L₁ ≤ L₂ := Filter.liminf_le_limsup hbdd_up hbdd_lo
  have hL₁_nonneg : 0 ≤ L₁ := by
    obtain ⟨_, _, hq_bnds⟩ := exists_quotient_bounds_of_isMonotoneTranslationFn hβ hrand hg
    refine Filter.le_liminf_of_le hbdd_up.isCoboundedUnder_ge ?_
    rw [eventually_ratLeftFilter_iff]
    exact ⟨0, hβ.1, fun q hq0 hqβ ↦ (hq_bnds q (Rat.cast_nonneg.mp hq0.le) hqβ).1.le⟩
  rcases lt_or_eq_of_le hL₁_le_L₂ with hlt | heq
  · exfalso
    obtain ⟨c, hL₁c, hc_lt⟩ := exists_rat_btwn (lt_min hlt (by linarith : L₁ < L₁ + 1))
    have hc_lt_L₂ : (c : ℝ) < L₂ := hc_lt.trans_le (min_le_left _ _)
    obtain ⟨d, hcd_r, hd_lt⟩ :=
      exists_rat_btwn (lt_min hc_lt_L₂ (by linarith : (c : ℝ) < (c : ℝ) + 1))
    have hcd : c < d := Rat.cast_lt.mp hcd_r
    have hc0 : 0 ≤ c := Rat.cast_nonneg.mp (hL₁_nonneg.trans hL₁c.le)
    have hdc : d - c ≤ 1 := (Rat.cast_le (K := ℝ)).mp <| by
      have hd_c : (d : ℝ) < (c : ℝ) + 1 := hd_lt.trans_le (min_le_right _ _)
      push_cast; linarith
    have hd_lt_L₂ : (d : ℝ) < L₂ := hd_lt.trans_le (min_le_left _ _)
    obtain ⟨hg_trans, _⟩ := isMonotoneTranslationFn_iff.mp hg
    obtain ⟨_, hg_part, _, _, _⟩ := isTranslationFn_iff.mp hg_trans
    obtain ⟨pts, hpts⟩ := exists_isGraphApproxSeq hg_part
    let L : ℕ → ℕ → List (ℚ × ℚ) := fun i n ↦ millerDesignatedList c d (pts n) i
    have hL_comp : Computable₂ L := Computable₂.mk <|
      (computable_millerDesignatedList c d).comp
        ((isGraphApproxSeq_iff.mp hpts).1.comp Computable.snd) Computable.fst
    have hL_meas : ∀ i : ℕ,
        volume (⋃ n : ℕ, ⋃ p ∈ L i n, Set.Icc (p.1 : ℝ) (p.2 : ℝ)) ≤
          (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := fun i ↦ by
      simpa only [L, ← millerDesignatedUnion_def] using
        volume_iUnion_millerDesignatedUnion_le hc0 hcd hdc hg hpts i
    have hep_rand : IsRealMartinLofRandom (((d - c : ℚ) : ℝ) * β) :=
      (isRealMartinLofRandom_mul_rat_pos_iff (sub_pos.mpr hcd)).mpr hrand
    obtain ⟨i, hi_not⟩ :=
      exists_not_mem_iUnion_Icc_of_isRealMartinLofRandom hL_comp hL_meas hep_rand
    have hQ_cov : ∀ q : ℚ, (g q).Dom → ∃ n : ℕ, q ∈ domFinsetSeq pts n := by
      intro q hq
      obtain ⟨n, hn⟩ := (isGraphApproxSeq_iff.mp hpts).2.2.2.2 q hq
      exact ⟨n, mem_domFinsetSeq_iff.mpr ⟨_, hn⟩⟩
    have htend_top := tendsto_millerCoverall_atTop hβ.1 hg_trans hcd hbdd_up hbdd_lo hL₁c hd_lt_L₂
      (domFinsetSeq_mono (isGraphApproxSeq_iff.mp hpts).2.2.1) hQ_cov
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp htend_top (2 ^ (i + 2) + 1)).exists
    set ep : ℝ := ((d - c : ℚ) : ℝ) * β
    obtain ⟨hlen, hG0, hGlast⟩ := grid_start_end hcd (pts n)
    have hdc_pos : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hcd
    have hep_lo : ((millerGrid c d (pts n)).getD 0 0 : ℝ) ≤ ep := by
      rw [hG0, Rat.cast_zero]
      exact mul_nonneg hdc_pos.le hβ.1.le
    have hep_hi :
        ep ≤ ((millerGrid c d (pts n)).getD ((millerGrid c d (pts n)).length - 1) 0 : ℝ) := by
      rw [hGlast]
      exact mul_le_of_le_one_right hdc_pos.le hβ.2.le
    obtain ⟨k, _, hk2, hk_lo, hk_hi⟩ :=
      exists_subinterval_mem_Icc_of_getD (by omega : 0 < (millerGrid c d (pts n)).length - 1)
        hep_lo hep_hi
    have hep_irr : Irrational ep := hep_rand.irrational
    have hk_lt : k < (millerGrid c d (pts n)).length := by omega
    have hk_lt_len : k + 1 < (millerGrid c d (pts n)).length := by omega
    have hk_lo_strict : (((millerGrid c d (pts n))[k] : ℚ) : ℝ) < ep := by
      rw [List.getD_eq_getElem _ _ hk_lt] at hk_lo
      exact lt_of_le_of_ne hk_lo fun h ↦ hep_irr ⟨(millerGrid c d (pts n))[k], h⟩
    have hk_hi_strict : ep < (((millerGrid c d (pts n))[k + 1] : ℚ) : ℝ) := by
      rw [List.getD_eq_getElem _ _ hk_lt_len] at hk_hi
      exact lt_of_le_of_ne hk_hi fun h ↦ hep_irr ⟨(millerGrid c d (pts n))[k + 1], h.symm⟩
    have hsample : sampleOfFinset (partRatVal g) (domFinsetSeq pts n) = pts n := by
      rw [sampleOfFinset_def]
      exact hpts.map_partRatVal_sort_domFinsetSeq n
    have hcov_eq : millerCoverall c d (partRatVal g) (domFinsetSeq pts n) ep =
        millerCoverallRat c d (pts n)
          (((millerGrid c d (pts n))[k] + (millerGrid c d (pts n))[k + 1]) / 2) :=
      millerCoverall_eq_millerCoverallRat_of_mem_Ioo_grid hcd hsample hk_lt_len
        hk_lo_strict hk_hi_strict
    have hmem_union : ep ∈ millerDesignatedUnion c d (pts n) i := by
      refine mem_millerDesignatedUnion_iff.mpr
        ⟨((millerGrid c d (pts n)).getD k 0, (millerGrid c d (pts n)).getD (k + 1) 0),
          ?_, hk_lo, hk_hi⟩
      rw [millerDesignatedList_def, List.mem_filter, List.mem_map, decide_eq_true_eq]
      refine ⟨⟨k, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hk_lt_len, ← hcov_eq]
      omega
    exact hi_not
      (Set.mem_iUnion.mpr ⟨n, by simpa only [L, ← millerDesignatedUnion_def] using hmem_union⟩)
  · refine ⟨L₁, hL₁_nonneg, tendsto_of_liminf_eq_limsup rfl heq.symm hbdd_up hbdd_lo⟩

/-- **Generalized Barmpalias–Lewis-Pye Limit Theorem**: for every real $\alpha \in [0, 1)$ and
every Martin-Löf random real $\beta \in [0, 1)$, there exists a constant $d \ge 0$ such that for
every nondecreasing translation function $g$ from $\beta$ to $\alpha$,
$\lim_{q \nearrow \beta} \frac{\alpha - g(q)}{\beta - q} = d$. -/
theorem blp_generalized {α β : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hβ_rand : IsRealMartinLofRandom β) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ g : ℚ →. ℚ, IsMonotoneTranslationFn g β α →
      Filter.Tendsto (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
        (ratLeftFilter β) (nhds d) := by
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ by
    have h0 : ¬ IsRealMartinLofRandom (0 : ℝ) := by simpa using not_isRealMartinLofRandom_rat 0
    exact h0 (h ▸ hβ_rand)
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ_pos, hβ.2⟩
  rcases eq_or_lt_of_le hα.1 with rfl | _
  · exact ⟨0, le_rfl, fun g hg ↦
      False.elim (lt_irrefl 0 (isMonotoneTranslationFn_iff.mp hg).1.pos_right)⟩
  · by_cases hex : ∃ g₀ : ℚ →. ℚ, IsMonotoneTranslationFn g₀ β α
    · obtain ⟨g₀, hg₀⟩ := hex
      obtain ⟨d, hd0, hd_tend⟩ :=
        exists_tendsto_quotient_of_isMonotoneTranslationFn hβ_Ioo hβ_rand hg₀
      refine ⟨d, hd0, fun g hg ↦ ?_⟩
      obtain ⟨d', _, hd'_tend⟩ :=
        exists_tendsto_quotient_of_isMonotoneTranslationFn hβ_Ioo hβ_rand hg
      have hdeq : d = d' :=
        tendsto_quotient_unique_of_isRealMartinLofRandom hβ_rand hg₀ hg hd_tend hd'_tend
      exact hdeq ▸ hd'_tend
    · exact ⟨0, le_rfl, fun g hg ↦ False.elim (hex ⟨g, hg⟩)⟩

/-- Intended-domain non-vacuity check for `blp_generalized`: there exist a Martin-Löf random
real $\beta \in (0, 1)$, $\alpha = \beta$, and the monotone identity translation function
$g(q) = q$ on $[0, 1) \cap \mathbb{Q}$ witnessing `IsMonotoneTranslationFn g β β` whose unique
left difference-quotient limit from `blp_generalized` is $d = 1 > 0$. -/
theorem exists_blp_generalized_nontrivial :
    ∃ (β : ℝ) (g : ℚ →. ℚ) (d : ℝ),
      β ∈ Set.Ioo (0 : ℝ) 1 ∧ IsRealMartinLofRandom β ∧
      IsMonotoneTranslationFn g β β ∧
      (∀ f : ℚ →. ℚ, IsMonotoneTranslationFn f β β →
        Filter.Tendsto (fun q : ℚ ↦ (β - (partRatVal f q : ℝ)) / (β - (q : ℝ)))
          (ratLeftFilter β) (nhds d)) ∧
      d = 1 ∧ 0 < d := by
  obtain ⟨β, hβ_Ioo, hβ_rand⟩ := exists_isRealMartinLofRandom_Ioo
  let gOpt : ℚ → Option ℚ := fun q ↦ cond (decide (0 ≤ q) && decide (q < 1)) (some q) none
  let g : ℚ →. ℚ := fun q ↦ (gOpt q : Part ℚ)
  have hg_comp : Computable gOpt :=
    Computable.cond
      (computable_bool_and
        (computable_decide_rat_le (Computable.const 0) Computable.id)
        (computable_decide_rat_lt Computable.id (Computable.const 1)))
      (Computable.option_some.comp Computable.id)
      (Computable.const none)
  have hg_part : Partrec g := hg_comp.ofOption
  have hg_spec : ∀ q : ℚ, (∀ h : (g q).Dom, 0 ≤ q ∧ q < 1 ∧ (g q).get h = q) ∧
      (0 ≤ q → q < 1 → (g q).Dom) := fun q ↦ ⟨fun h ↦ by
        dsimp only [g, gOpt] at h ⊢
        by_cases h0 : 0 ≤ q <;> by_cases h1 : q < 1 <;> simp [h0, h1] at h ⊢,
      fun h0 h1 ↦ by dsimp only [g, gOpt]; simp [h0, h1]⟩
  have hcast : Filter.Tendsto (Rat.cast : ℚ → ℝ) (ratLeftFilter β) (nhds β) :=
    tendsto_rat_cast_ratLeftFilter β
  have hg_eq_id : (fun q : ℚ ↦ (partRatVal g q : ℝ)) =ᶠ[ratLeftFilter β] fun q : ℚ ↦ (q : ℝ) := by
    refine eventually_ratLeftFilter_iff.mpr ⟨0, hβ_Ioo.1, fun q hq0 hqβ ↦ ?_⟩
    have hdom : (g q).Dom := (hg_spec q).2 (Rat.cast_nonneg.mp hq0.le)
      (Rat.cast_lt.mp (hqβ.trans (by simpa using hβ_Ioo.2 : β < ((1 : ℚ) : ℝ))))
    dsimp only
    rw [partRatVal_eq_get hdom, ((hg_spec q).1 hdom).2.2]
  have hg_trans : IsTranslationFn g β β := by
    refine isTranslationFn_iff.mpr ⟨hβ_Ioo.1, hg_part, fun q h ↦ ?_, fun q hq0 hqβ ↦ ?_, ?_⟩
    · obtain ⟨h0, h1, hval⟩ := (hg_spec q).1 h
      exact ⟨h0, h1, hval.symm ▸ h0, hval.symm ▸ h1⟩
    · have hdom :=
        (hg_spec q).2 hq0 (Rat.cast_lt.mp (hqβ.trans (by simpa using hβ_Ioo.2 : β < ((1 : ℚ) : ℝ))))
      exact ⟨hdom, by rwa [((hg_spec q).1 hdom).2.2]⟩
    · exact hcast.congr' hg_eq_id.symm
  have hg_mono : IsMonotoneTranslationFn g β β := by
    refine isMonotoneTranslationFn_iff.mpr ⟨hg_trans, fun p q hp hq hpq ↦ ?_⟩
    rwa [((hg_spec p).1 hp).2.2, ((hg_spec q).1 hq).2.2]
  have hβ_Ico : β ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ_Ioo.1.le, hβ_Ioo.2⟩
  obtain ⟨d, _, hd_all⟩ := blp_generalized hβ_Ico hβ_Ico hβ_rand
  have hquot_one : Filter.Tendsto (fun q : ℚ ↦ (β - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) (nhds 1) := by
    have heq1 : (fun q : ℚ ↦ (β - (partRatVal g q : ℝ)) / (β - (q : ℝ))) =ᶠ[ratLeftFilter β]
        fun _ ↦ (1 : ℝ) := by
      refine eventually_ratLeftFilter_iff.mpr ⟨0, hβ_Ioo.1, fun q hq0 hqβ ↦ ?_⟩
      have hdom : (g q).Dom := (hg_spec q).2 (Rat.cast_nonneg.mp hq0.le)
        (Rat.cast_lt.mp (hqβ.trans (by simpa using hβ_Ioo.2 : β < ((1 : ℚ) : ℝ))))
      dsimp only
      rw [partRatVal_eq_get hdom, ((hg_spec q).1 hdom).2.2]
      exact div_self (sub_ne_zero.mpr hqβ.ne')
    exact tendsto_const_nhds.congr' heq1.symm
  have _ : Filter.NeBot (ratLeftFilter β) := ratLeftFilter_neBot β
  have hd_eq : d = 1 := tendsto_nhds_unique (hd_all g hg_mono) hquot_one
  exact ⟨β, g, d, hβ_Ioo, hβ_rand, hg_mono, hd_all, hd_eq, by linarith⟩

end GeneralizedLimitTheorem

end Papers.arxiv_2407_14445
