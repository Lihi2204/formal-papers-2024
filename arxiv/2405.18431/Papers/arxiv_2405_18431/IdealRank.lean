module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Inamdar, "A Ramsey theorem for the
   reals", arXiv:2405.18431, https://arxiv.org/abs/2405.18431. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.IteratedProperForcing.CountableIdeal
public import Mathlib.SetTheory.Ordinal.Rank

import Mathlib.Order.Disjointed

/-!
# Ideal-Ordering Relations, Ordinal Ranks, and Shelah's Operator $\mathbf{I}[f, \mathcal{I}]$

This module develops the ideal-modulo orderings on ordinal-valued functions on
$[H]^{\le\omega}$, well-foundedness and the Galvin–Hajnal rank $\mathrm{rk}_{\mathcal{I}}$, and
Shelah's ideal jump operator $\mathbf{I}[f, \mathcal{I}]$ preserving fineness and normality, all
under standard Lean axioms.

## Main declarations

- `idealLt`, `idealLe`, `idealEq`: the ideal relations $<_{\mathcal{I}}$, $\le_{\mathcal{I}}$,
  and $=_{\mathcal{I}}$ on functions `Set.CountableSubset H → Ordinal.{v}`.
- `wellFounded_idealLt`, `idealRank`: well-foundedness of $<_{\mathcal{I}}$ for proper countably
  complete ideals and the induced rank `idealRank I hcc hproper f`.
- `exists_idealLt_idealRank_eq`: rank realization below `idealRank I hcc hproper f`.
- `jdfSet`, `jdfIdeal`: Shelah's operator $\mathbf{I}[f, \mathcal{I}]$.
- `jdf_countable_rank_le_of_le`, `jdf_countable_iInf_rank_le`: countable disjoint union rank
  lower bound.
- `jdfIdeal_isFineIdeal`: $\mathbf{I}[f, \mathcal{I}]$ is a fine ideal extending $\mathcal{I}$.
- `diagUnionOn`, `jdf_diagUnion_rank_le_of_le`, `jdf_diagUnion_iInf_rank_le`: disjointified
  diagonal union rank lower bound.
- `jdfIdeal_isNormalIdeal`, `jdfIdeal_isFineNormalIdeal`: normality and fine normality of
  $\mathbf{I}[f, \mathcal{I}]$.
- `idealRank_restrict_eq_of_notMem_jdfIdeal`: invariance of `idealRank` upon restricting to a
  $\mathbf{I}[f, \mathcal{I}]$-positive set.

## Source correspondence

- `main.tex` (`arXiv:2405.18431`):
  - Ideal relations and rank (`main.tex:403-417`): `idealLt`, `idealLe`, `idealEq`,
    `wellFounded_idealLt`, `idealRank`.
  - `\label{lemma31}` (`main.tex:419-422`): `exists_idealLt_idealRank_eq`.
  - `\label{defnJdf}` (`main.tex:424-428`): `jdfSet`, `jdfIdeal`.
  - `\label{JDFfacts}` (`main.tex:429-500`, including Claims 1 and 2):
    `jdf_countable_rank_le_of_le`, `jdf_countable_iInf_rank_le`, `jdfIdeal_isFineIdeal`,
    `jdf_diagUnion_rank_le_of_le`, `jdf_diagUnion_iInf_rank_le`, `jdfIdeal_isNormalIdeal`,
    `jdfIdeal_isFineNormalIdeal`, `idealRank_restrict_eq_of_notMem_jdfIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18431

open Order Set
open scoped Function

universe u v

section IdealOrderings

variable {H : Type u}

/-- Ideal strict ordering $f <_{\mathcal{I}} g$ on `Set.CountableSubset H → Ordinal.{v}`, meaning
$\{M \in [H]^{\le\omega} \mid \neg(f(M) < g(M))\} \in \mathcal{I}$. -/
def idealLt (I : Order.Ideal (Set (Set.CountableSubset H)))
    (f g : Set.CountableSubset H → Ordinal.{v}) : Prop :=
  {M : Set.CountableSubset H | ¬ f M < g M} ∈ I

/-- Unfolding equation for `idealLt`. -/
theorem idealLt_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (f g : Set.CountableSubset H → Ordinal.{v}) :
    idealLt I f g = ({M : Set.CountableSubset H | ¬ f M < g M} ∈ I) := by rfl

/-- Membership characterization of `idealLt` in `simp`-normal form. -/
@[simp, grind =]
theorem idealLt_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} :
    idealLt I f g ↔ {M : Set.CountableSubset H | g M ≤ f M} ∈ I := by
  simp only [idealLt, not_lt]

/-- Ideal weak ordering $f \le_{\mathcal{I}} g$ on `Set.CountableSubset H → Ordinal.{v}`, meaning
$\{M \in [H]^{\le\omega} \mid \neg(f(M) \le g(M))\} \in \mathcal{I}$. -/
def idealLe (I : Order.Ideal (Set (Set.CountableSubset H)))
    (f g : Set.CountableSubset H → Ordinal.{v}) : Prop :=
  {M : Set.CountableSubset H | ¬ f M ≤ g M} ∈ I

/-- Unfolding equation for `idealLe`. -/
theorem idealLe_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (f g : Set.CountableSubset H → Ordinal.{v}) :
    idealLe I f g = ({M : Set.CountableSubset H | ¬ f M ≤ g M} ∈ I) := by rfl

/-- Membership characterization of `idealLe` in `simp`-normal form. -/
@[simp, grind =]
theorem idealLe_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} :
    idealLe I f g ↔ {M : Set.CountableSubset H | g M < f M} ∈ I := by
  simp only [idealLe, not_le]

/-- Ideal equality $f =_{\mathcal{I}} g$ on `Set.CountableSubset H → Ordinal.{v}`, meaning
$\{M \in [H]^{\le\omega} \mid f(M) \neq g(M)\} \in \mathcal{I}$. -/
def idealEq (I : Order.Ideal (Set (Set.CountableSubset H)))
    (f g : Set.CountableSubset H → Ordinal.{v}) : Prop :=
  {M : Set.CountableSubset H | f M ≠ g M} ∈ I

/-- Unfolding equation for `idealEq`. -/
theorem idealEq_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (f g : Set.CountableSubset H → Ordinal.{v}) :
    idealEq I f g = ({M : Set.CountableSubset H | f M ≠ g M} ∈ I) := by rfl

/-- Membership characterization of `idealEq` in `simp`-normal form. -/
@[simp, grind =]
theorem idealEq_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} :
    idealEq I f g ↔ {M : Set.CountableSubset H | ¬ f M = g M} ∈ I := by
  exact Iff.rfl

/-- `idealLt I f g` holds iff `f M < g M` eventually along `I.dualFilter`. -/
theorem idealLt_iff_eventually {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} :
    idealLt I f g ↔ ∀ᶠ M in I.dualFilter, f M < g M := by
  rw [Order.Ideal.eventually_dualFilter]
  rfl

/-- `idealLe I f g` holds iff `f M ≤ g M` eventually along `I.dualFilter`. -/
theorem idealLe_iff_eventually {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} :
    idealLe I f g ↔ ∀ᶠ M in I.dualFilter, f M ≤ g M := by
  rw [Order.Ideal.eventually_dualFilter]
  rfl

/-- `idealEq I f g` holds iff `f M = g M` eventually along `I.dualFilter`. -/
theorem idealEq_iff_eventually {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} :
    idealEq I f g ↔ ∀ᶠ M in I.dualFilter, f M = g M := by
  rw [Order.Ideal.eventually_dualFilter]
  rfl

/-- Reflexivity of `idealLe`. -/
theorem idealLe.refl (I : Order.Ideal (Set (Set.CountableSubset H)))
    (f : Set.CountableSubset H → Ordinal.{v}) : idealLe I f f :=
  idealLe_iff_eventually.mpr (Filter.Eventually.of_forall fun _ ↦ le_rfl)

/-- Reflexivity of `idealEq`. -/
theorem idealEq.refl (I : Order.Ideal (Set (Set.CountableSubset H)))
    (f : Set.CountableSubset H → Ordinal.{v}) : idealEq I f f :=
  idealEq_iff_eventually.mpr (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Symmetry of `idealEq`. -/
theorem idealEq.symm {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} (h : idealEq I f g) : idealEq I g f :=
  idealEq_iff_eventually.mpr ((idealEq_iff_eventually.mp h).mono fun _ hM ↦ hM.symm)

/-- Transitivity of `idealEq`. -/
theorem idealEq.trans {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g k : Set.CountableSubset H → Ordinal.{v}}
    (hfg : idealEq I f g) (hgk : idealEq I g k) : idealEq I f k :=
  idealEq_iff_eventually.mpr
    ((idealEq_iff_eventually.mp hfg).and (idealEq_iff_eventually.mp hgk) |>.mono fun _ hm ↦
      hm.1.trans hm.2)

/-- Transitivity of `idealLe`. -/
theorem idealLe.trans {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g k : Set.CountableSubset H → Ordinal.{v}}
    (hfg : idealLe I f g) (hgk : idealLe I g k) : idealLe I f k :=
  idealLe_iff_eventually.mpr
    ((idealLe_iff_eventually.mp hfg).and (idealLe_iff_eventually.mp hgk) |>.mono fun _ hm ↦
      hm.1.trans hm.2)

/-- Transitivity of `idealLt`. -/
theorem idealLt.trans {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g k : Set.CountableSubset H → Ordinal.{v}}
    (hfg : idealLt I f g) (hgk : idealLt I g k) : idealLt I f k :=
  idealLt_iff_eventually.mpr
    ((idealLt_iff_eventually.mp hfg).and (idealLt_iff_eventually.mp hgk) |>.mono fun _ hm ↦
      hm.1.trans hm.2)

/-- Mixed transitivity: `idealEq I f g` and `idealLt I g k` imply `idealLt I f k`. -/
theorem idealEq.trans_idealLt {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g k : Set.CountableSubset H → Ordinal.{v}}
    (hfg : idealEq I f g) (hgk : idealLt I g k) : idealLt I f k :=
  idealLt_iff_eventually.mpr
    ((idealEq_iff_eventually.mp hfg).and (idealLt_iff_eventually.mp hgk) |>.mono fun _ hm ↦
      hm.1 ▸ hm.2)

/-- Mixed transitivity: `idealLt I f g` and `idealEq I g k` imply `idealLt I f k`. -/
theorem idealLt.trans_idealEq {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g k : Set.CountableSubset H → Ordinal.{v}}
    (hfg : idealLt I f g) (hgk : idealEq I g k) : idealLt I f k :=
  idealLt_iff_eventually.mpr
    ((idealLt_iff_eventually.mp hfg).and (idealEq_iff_eventually.mp hgk) |>.mono fun _ hm ↦
      hm.2 ▸ hm.1)

/-- Mixed transitivity: `idealLt I f g` and `idealLe I g k` imply `idealLt I f k`. -/
theorem idealLt.trans_idealLe {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g k : Set.CountableSubset H → Ordinal.{v}}
    (hfg : idealLt I f g) (hgk : idealLe I g k) : idealLt I f k :=
  idealLt_iff_eventually.mpr
    ((idealLt_iff_eventually.mp hfg).and (idealLe_iff_eventually.mp hgk) |>.mono fun _ hm ↦
      lt_of_lt_of_le hm.1 hm.2)

/-- Mixed transitivity: `idealLe I f g` and `idealLt I g k` imply `idealLt I f k`. -/
theorem idealLe.trans_idealLt {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g k : Set.CountableSubset H → Ordinal.{v}}
    (hfg : idealLe I f g) (hgk : idealLt I g k) : idealLt I f k :=
  idealLt_iff_eventually.mpr
    ((idealLe_iff_eventually.mp hfg).and (idealLt_iff_eventually.mp hgk) |>.mono fun _ hm ↦
      lt_of_le_of_lt hm.1 hm.2)

/-- Mixed transitivity: `idealEq I f g` and `idealLe I g k` imply `idealLe I f k`. -/
theorem idealEq.trans_idealLe {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g k : Set.CountableSubset H → Ordinal.{v}}
    (hfg : idealEq I f g) (hgk : idealLe I g k) : idealLe I f k :=
  idealLe_iff_eventually.mpr
    ((idealEq_iff_eventually.mp hfg).and (idealLe_iff_eventually.mp hgk) |>.mono fun _ hm ↦
      hm.1 ▸ hm.2)

/-- Mixed transitivity: `idealLe I f g` and `idealEq I g k` imply `idealLe I f k`. -/
theorem idealLe.trans_idealEq {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g k : Set.CountableSubset H → Ordinal.{v}}
    (hfg : idealLe I f g) (hgk : idealEq I g k) : idealLe I f k :=
  idealLe_iff_eventually.mpr
    ((idealLe_iff_eventually.mp hfg).and (idealEq_iff_eventually.mp hgk) |>.mono fun _ hm ↦
      hm.2 ▸ hm.1)

/-- `idealLt` implies `idealLe`. -/
theorem idealLt.idealLe {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} (h : idealLt I f g) :
    Papers.arxiv_2405_18431.idealLe I f g :=
  idealLe_iff_eventually.mpr ((idealLt_iff_eventually.mp h).mono fun _ hm ↦ hm.le)

/-- `idealEq` implies `idealLe`. -/
theorem idealEq.idealLe {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} (h : idealEq I f g) :
    Papers.arxiv_2405_18431.idealLe I f g :=
  idealLe_iff_eventually.mpr ((idealEq_iff_eventually.mp h).mono fun _ hm ↦ hm.le)

/-- Functions agreeing on a set in `I.dualFilter` satisfy `idealEq I f g`. -/
theorem idealEq_of_eqOn_dualFilter {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} {Z : Set (Set.CountableSubset H)}
    (hZ : Z ∈ I.dualFilter) (heq : Set.EqOn f g Z) : idealEq I f g :=
  idealEq_iff_eventually.mpr (Filter.mem_of_superset hZ heq)

/-- Functions agreeing on `A` satisfy `idealEq (I.restrict A) f g`. -/
theorem idealEq_of_eqOn_restrict {I : Order.Ideal (Set (Set.CountableSubset H))}
    {f g : Set.CountableSubset H → Ordinal.{v}} {A : Set (Set.CountableSubset H)}
    (heq : Set.EqOn f g A) : idealEq (I.restrict A) f g :=
  idealEq_of_eqOn_dualFilter (I.self_mem_dualFilter_restrict A) heq

/-- Monotonicity of `idealLt` under ideal inclusion `I ≤ J`. -/
theorem idealLt.mono {I J : Order.Ideal (Set (Set.CountableSubset H))} (hIJ : I ≤ J)
    {f g : Set.CountableSubset H → Ordinal.{v}} (h : idealLt I f g) : idealLt J f g :=
  hIJ h

/-- Monotonicity of `idealLe` under ideal inclusion `I ≤ J`. -/
theorem idealLe.mono {I J : Order.Ideal (Set (Set.CountableSubset H))} (hIJ : I ≤ J)
    {f g : Set.CountableSubset H → Ordinal.{v}} (h : idealLe I f g) : idealLe J f g :=
  hIJ h

/-- Monotonicity of `idealEq` under ideal inclusion `I ≤ J`. -/
theorem idealEq.mono {I J : Order.Ideal (Set (Set.CountableSubset H))} (hIJ : I ≤ J)
    {f g : Set.CountableSubset H → Ordinal.{v}} (h : idealEq I f g) : idealEq J f g :=
  hIJ h

/-- Characterization of `idealLt` on an ideal restriction `I.restrict A`. -/
theorem idealLt_restrict_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {f g : Set.CountableSubset H → Ordinal.{v}} :
    idealLt (I.restrict A) f g ↔ A ∩ {M : Set.CountableSubset H | g M ≤ f M} ∈ I := by
  rw [idealLt_iff, Order.Ideal.mem_restrict_iff]

/-- Characterization of `idealLe` on an ideal restriction `I.restrict A`. -/
theorem idealLe_restrict_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {f g : Set.CountableSubset H → Ordinal.{v}} :
    idealLe (I.restrict A) f g ↔ A ∩ {M : Set.CountableSubset H | g M < f M} ∈ I := by
  rw [idealLe_iff, Order.Ideal.mem_restrict_iff]

/-- Characterization of `idealEq` on an ideal restriction `I.restrict A`. -/
theorem idealEq_restrict_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {f g : Set.CountableSubset H → Ordinal.{v}} :
    idealEq (I.restrict A) f g ↔ A ∩ {M : Set.CountableSubset H | ¬ f M = g M} ∈ I := by
  rw [idealEq_iff, Order.Ideal.mem_restrict_iff]

/-- Pointwise strict inequality on `A` implies `idealLt (I.restrict A) f g`. -/
theorem idealLt_of_forall_mem_restrict {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {f g : Set.CountableSubset H → Ordinal.{v}}
    (h : ∀ M ∈ A, f M < g M) : idealLt (I.restrict A) f g := by
  rw [idealLt_restrict_iff]
  have hemp : A ∩ {M : Set.CountableSubset H | g M ≤ f M} = ∅ := by
    ext M
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    exact h M
  rw [hemp]
  exact I.bot_mem

/-- Pointwise weak inequality on `A` implies `idealLe (I.restrict A) f g`. -/
theorem idealLe_of_forall_mem_restrict {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {f g : Set.CountableSubset H → Ordinal.{v}}
    (h : ∀ M ∈ A, f M ≤ g M) : idealLe (I.restrict A) f g := by
  rw [idealLe_restrict_iff]
  have hemp : A ∩ {M : Set.CountableSubset H | g M < f M} = ∅ := by
    ext M
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact h M
  rw [hemp]
  exact I.bot_mem

/-- Monotonicity of `idealLt` under shrinking the restricting set `B ⊆ A`. -/
theorem idealLt_restrict_of_subset {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A B : Set (Set.CountableSubset H)} (hBA : B ⊆ A)
    {f g : Set.CountableSubset H → Ordinal.{v}}
    (h : idealLt (I.restrict A) f g) : idealLt (I.restrict B) f g :=
  h.mono (Order.Ideal.restrict_anti hBA)

/-- Monotonicity of `idealLe` under shrinking the restricting set `B ⊆ A`. -/
theorem idealLe_restrict_of_subset {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A B : Set (Set.CountableSubset H)} (hBA : B ⊆ A)
    {f g : Set.CountableSubset H → Ordinal.{v}}
    (h : idealLe (I.restrict A) f g) : idealLe (I.restrict B) f g :=
  h.mono (Order.Ideal.restrict_anti hBA)

/-- Monotonicity of `idealEq` under shrinking the restricting set `B ⊆ A`. -/
theorem idealEq_restrict_of_subset {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A B : Set (Set.CountableSubset H)} (hBA : B ⊆ A)
    {f g : Set.CountableSubset H → Ordinal.{v}}
    (h : idealEq (I.restrict A) f g) : idealEq (I.restrict B) f g :=
  h.mono (Order.Ideal.restrict_anti hBA)

end IdealOrderings

section WellFoundedAndRank

variable {H : Type u}

/-- If `I` is a proper countably complete ideal on `Set (Set.CountableSubset H)`, then the
strict ideal ordering `idealLt I` on `Set.CountableSubset H → Ordinal.{v}` is well-founded. -/
theorem wellFounded_idealLt {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤) :
    WellFounded (idealLt.{u, v} I) := by
  refine WellFounded.intro fun f₀ ↦ by_contra fun hnot ↦ ?_
  have hstep : ∀ f : Set.CountableSubset H → Ordinal.{v}, ¬ Acc (idealLt.{u, v} I) f →
      ∃ g, idealLt.{u, v} I g f ∧ ¬ Acc (idealLt.{u, v} I) g := fun f hf ↦ by
    by_contra! hall
    exact hf (Acc.intro f hall)
  classical
  let step : {f : Set.CountableSubset H → Ordinal.{v} // ¬ Acc (idealLt.{u, v} I) f} →
      {f : Set.CountableSubset H → Ordinal.{v} // ¬ Acc (idealLt.{u, v} I) f} := fun s ↦
    let h := hstep s.1 s.2
    ⟨h.choose, h.choose_spec.2⟩
  let seq : ℕ → {f : Set.CountableSubset H → Ordinal.{v} // ¬ Acc (idealLt.{u, v} I) f} :=
    fun n ↦ step^[n] ⟨f₀, hnot⟩
  have hlt_seq : ∀ n : ℕ, idealLt.{u, v} I (seq (n + 1)).1 (seq n).1 := fun n ↦ by
    rw [show seq (n + 1) = step (seq n) from Function.iterate_succ_apply' step n ⟨f₀, hnot⟩]
    exact (hstep (seq n).1 (seq n).2).choose_spec.1
  have hU_mem : (⋃ n : ℕ, {M : Set.CountableSubset H | ¬ (seq (n + 1)).1 M < (seq n).1 M}) ∈ I :=
    hcc _ fun n ↦ hlt_seq n
  have huniv : (Set.univ : Set (Set.CountableSubset H)) ∉ I :=
    Order.Ideal.top_notMem_iff_ne_top.mpr hproper
  have hex : ∃ M : Set.CountableSubset H,
      M ∉ ⋃ n : ℕ, {M : Set.CountableSubset H | ¬ (seq (n + 1)).1 M < (seq n).1 M} := by
    by_contra hnot_ex
    have hall : ∀ M : Set.CountableSubset H,
        M ∈ ⋃ n : ℕ, {M : Set.CountableSubset H | ¬ (seq (n + 1)).1 M < (seq n).1 M} :=
      fun M ↦ not_not.mp fun hM ↦ hnot_ex ⟨M, hM⟩
    exact huniv (I.lower (fun M _ ↦ hall M) hU_mem)
  obtain ⟨M, hM⟩ := hex
  have hdec : ∀ n : ℕ, (seq (n + 1)).1 M < (seq n).1 M := fun n ↦ by
    by_contra hnot_lt
    exact hM (Set.mem_iUnion.mpr ⟨n, hnot_lt⟩)
  obtain ⟨α, ⟨k, hk⟩, hmin⟩ :=
    wellFounded_lt.has_min (Set.range fun n : ℕ ↦ (seq n).1 M) ⟨(seq 0).1 M, 0, rfl⟩
  exact hmin ((seq (k + 1)).1 M) ⟨k + 1, rfl⟩ (hk ▸ hdec k)

/-- The ordinal rank $\mathrm{rk}_{\mathcal{I}}(f)$ of a function
`f : Set.CountableSubset H → Ordinal.{v}` with respect to a proper countably complete ideal `I`. -/
noncomputable def idealRank (I : Order.Ideal (Set (Set.CountableSubset H)))
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤)
    (f : Set.CountableSubset H → Ordinal.{v}) : Ordinal.{max u (v + 1)} :=
  @WellFounded.rank _ (idealLt.{u, v} I) (wellFounded_idealLt hcc hproper) f

/-- Unfolding equation for `idealRank`. -/
theorem idealRank_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤)
    (f : Set.CountableSubset H → Ordinal.{v}) :
    idealRank I hcc hproper f =
      @WellFounded.rank _ (idealLt.{u, v} I) (wellFounded_idealLt hcc hproper) f := by rfl

/-- Recursive supremum characterization of `idealRank`. -/
theorem idealRank_eq_iSup (I : Order.Ideal (Set (Set.CountableSubset H)))
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤)
    (f : Set.CountableSubset H → Ordinal.{v}) :
    idealRank I hcc hproper f =
      ⨆ g : {g : Set.CountableSubset H → Ordinal.{v} // idealLt I g f},
        Order.succ (idealRank I hcc hproper g) :=
  @WellFounded.rank_eq _ (idealLt.{u, v} I) (wellFounded_idealLt hcc hproper) f

/-- Strict monotonicity of `idealRank` with respect to `idealLt`. -/
theorem idealRank_lt_of_idealLt {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤)
    {f g : Set.CountableSubset H → Ordinal.{v}} (h : idealLt I g f) :
    idealRank I hcc hproper g < idealRank I hcc hproper f :=
  @WellFounded.rank_lt_of_rel _ _ _ (idealLt.{u, v} I) (wellFounded_idealLt hcc hproper) h

/-- Weak monotonicity of `idealRank` with respect to `idealLe`. -/
theorem idealRank_le_of_idealLe {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤)
    {f g : Set.CountableSubset H → Ordinal.{v}} (h : idealLe I g f) :
    idealRank I hcc hproper g ≤ idealRank I hcc hproper f := by
  rw [idealRank_eq_iSup]
  refine Ordinal.iSup_le fun ⟨k, hk⟩ ↦ Order.succ_le_of_lt ?_
  exact idealRank_lt_of_idealLt hcc hproper (hk.trans_idealLe h)

/-- Congruence of `idealRank` with respect to `idealEq`. -/
theorem idealRank_congr_of_idealEq {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤)
    {f g : Set.CountableSubset H → Ordinal.{v}} (h : idealEq I f g) :
    idealRank I hcc hproper f = idealRank I hcc hproper g :=
  le_antisymm (idealRank_le_of_idealLe hcc hproper h.idealLe)
    (idealRank_le_of_idealLe hcc hproper h.symm.idealLe)

/-- Congruence of `idealRank` for functions agreeing on a set in `I.dualFilter`. -/
theorem idealRank_congr_dualFilter {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤)
    {f g : Set.CountableSubset H → Ordinal.{v}} {Z : Set (Set.CountableSubset H)}
    (hZ : Z ∈ I.dualFilter) (heq : Set.EqOn f g Z) :
    idealRank I hcc hproper f = idealRank I hcc hproper g :=
  idealRank_congr_of_idealEq hcc hproper (idealEq_of_eqOn_dualFilter hZ heq)

/-- Monotonicity of `idealRank` under ideal inclusion `I ≤ J`. -/
theorem idealRank_le_of_le {I J : Order.Ideal (Set (Set.CountableSubset H))}
    (hIJ : I ≤ J) (hccI : I.IsCountablyComplete) (hpropI : I ≠ ⊤)
    (hccJ : J.IsCountablyComplete) (hpropJ : J ≠ ⊤)
    (f : Set.CountableSubset H → Ordinal.{v}) :
    idealRank I hccI hpropI f ≤ idealRank J hccJ hpropJ f := by
  refine (wellFounded_idealLt hccI hpropI).induction
    (C := fun f ↦ idealRank I hccI hpropI f ≤ idealRank J hccJ hpropJ f) f fun f IH ↦ ?_
  rw [idealRank_eq_iSup]
  refine Ordinal.iSup_le fun ⟨g, hg⟩ ↦ Order.succ_le_of_lt ?_
  exact (IH g hg).trans_lt (idealRank_lt_of_idealLt hccJ hpropJ (hg.mono hIJ))

/-- Congruence of `idealRank` under ideal equality `I = J` (also ensuring proof irrelevance in
`hcc` and `hproper`). -/
theorem idealRank_congr_ideal {I J : Order.Ideal (Set (Set.CountableSubset H))}
    (hIJ : I = J) (hccI : I.IsCountablyComplete) (hpropI : I ≠ ⊤)
    (hccJ : J.IsCountablyComplete) (hpropJ : J ≠ ⊤)
    (f : Set.CountableSubset H → Ordinal.{v}) :
    idealRank I hccI hpropI f = idealRank J hccJ hpropJ f :=
  le_antisymm (idealRank_le_of_le hIJ.le hccI hpropI hccJ hpropJ f)
    (idealRank_le_of_le hIJ.ge hccJ hpropJ hccI hpropI f)

/-- Anti-monotonicity of `idealRank` under restricting to smaller positive sets `B ⊆ A`. -/
theorem idealRank_restrict_le_of_subset {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) {A B : Set (Set.CountableSubset H)}
    (hBA : B ⊆ A) (hA : A ∉ I) (hB : B ∉ I)
    (f : Set.CountableSubset H → Ordinal.{v}) :
    idealRank (I.restrict A) (hcc.restrict A) (Order.Ideal.restrict_ne_top_iff.mpr hA) f ≤
      idealRank (I.restrict B) (hcc.restrict B) (Order.Ideal.restrict_ne_top_iff.mpr hB) f :=
  idealRank_le_of_le (Order.Ideal.restrict_anti hBA) _ _ _ _ f

/-- Congruence of `idealRank` on `I.restrict A` for functions agreeing on `A`. -/
theorem idealRank_restrict_eq_of_eqOn {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) {A : Set (Set.CountableSubset H)} (hA : A ∉ I)
    {f g : Set.CountableSubset H → Ordinal.{v}} (heq : Set.EqOn f g A) :
    idealRank (I.restrict A) (hcc.restrict A) (Order.Ideal.restrict_ne_top_iff.mpr hA) f =
      idealRank (I.restrict A) (hcc.restrict A) (Order.Ideal.restrict_ne_top_iff.mpr hA) g :=
  idealRank_congr_dualFilter _ _ (I.self_mem_dualFilter_restrict A) heq

/-- Congruence of `idealRank` under double restriction `(I.restrict A).restrict B` when `B ⊆ A`. -/
theorem idealRank_restrict_restrict_of_subset {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) {A B : Set (Set.CountableSubset H)}
    (hBA : B ⊆ A) (hB : B ∉ I)
    (hBA_pos : B ∉ I.restrict A := fun h ↦ hB (inter_eq_right.mpr hBA ▸ h))
    (f : Set.CountableSubset H → Ordinal.{v}) :
    idealRank ((I.restrict A).restrict B) ((hcc.restrict A).restrict B)
        (Order.Ideal.restrict_ne_top_iff.mpr hBA_pos) f =
      idealRank (I.restrict B) (hcc.restrict B) (Order.Ideal.restrict_ne_top_iff.mpr hB) f := by
  refine idealRank_congr_ideal ?_ _ _ _ _ f
  rw [Order.Ideal.restrict_restrict, inter_eq_right.mpr hBA]

private lemma exists_idealLt_idealRank_eq_of_le {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤)
    {f : Set.CountableSubset H → Ordinal.{v}} {β : Ordinal.{max u (v + 1)}}
    (g₀ : Set.CountableSubset H → Ordinal.{v}) :
    idealLt I g₀ f → β ≤ idealRank I hcc hproper g₀ →
      ∃ g : Set.CountableSubset H → Ordinal.{v}, idealLt I g f ∧ idealRank I hcc hproper g = β := by
  refine (wellFounded_idealLt hcc hproper).induction (C := fun g₀ ↦ idealLt I g₀ f →
    β ≤ idealRank I hcc hproper g₀ →
      ∃ g : Set.CountableSubset H → Ordinal.{v}, idealLt I g f ∧ idealRank I hcc hproper g = β)
    g₀ ?_
  intro g₀ IH hg₀f hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨g₀, hg₀f, rfl⟩
  · rw [idealRank_eq_iSup, Ordinal.lt_iSup_iff] at hlt
    obtain ⟨⟨g₁, hg₁g₀⟩, hlt'⟩ := hlt
    exact IH g₁ hg₁g₀ (hg₁g₀.trans hg₀f) (Order.lt_succ_iff.mp hlt')

/-- Every ordinal `β < idealRank I hcc hproper f` is realized as `idealRank I hcc hproper g` for
some `g` satisfying `idealLt I g f`. -/
theorem exists_idealLt_idealRank_eq {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) (hproper : I ≠ ⊤)
    {f : Set.CountableSubset H → Ordinal.{v}} {β : Ordinal.{max u (v + 1)}}
    (hβ : β < idealRank I hcc hproper f) :
    ∃ g : Set.CountableSubset H → Ordinal.{v},
      idealLt I g f ∧ idealRank I hcc hproper g = β := by
  rw [idealRank_eq_iSup, Ordinal.lt_iSup_iff] at hβ
  obtain ⟨⟨g₀, hg₀f⟩, hlt⟩ := hβ
  exact exists_idealLt_idealRank_eq_of_le hcc hproper g₀ hg₀f (Order.lt_succ_iff.mp hlt)

end WellFoundedAndRank

section ShelahJdfOperator

variable {H : Type u}

/-- Underlying set of Shelah's ideal jump operator $\mathbf{I}[f, \mathcal{I}]$:
$\mathcal{I} \cup \{A \in \mathcal{I}^+ \mid \mathrm{rk}_{\mathcal{I}+A}(f) >
\mathrm{rk}_{\mathcal{I}}(f)\}$. -/
def jdfSet (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hI : Set.CountableSubset.IsFineIdeal I) :
    Set (Set (Set.CountableSubset H)) :=
  {A | A ∈ I ∨ ∃ hA : A ∉ I,
    idealRank I hI.isCountablyComplete hI.ne_top f <
      idealRank (I.restrict A) (hI.isCountablyComplete.restrict A)
        (Order.Ideal.restrict_ne_top_iff.mpr hA) f}

/-- Unfolding equation for `jdfSet`. -/
theorem jdfSet_def (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hI : Set.CountableSubset.IsFineIdeal I) :
    jdfSet f I hI = {A | A ∈ I ∨ ∃ hA : A ∉ I,
      idealRank I hI.isCountablyComplete hI.ne_top f <
        idealRank (I.restrict A) (hI.isCountablyComplete.restrict A)
          (Order.Ideal.restrict_ne_top_iff.mpr hA) f} := by rfl

/-- Membership characterization of `jdfSet`. -/
@[simp, grind =]
theorem mem_jdfSet_iff {f : Set.CountableSubset H → Ordinal.{v}}
    {I : Order.Ideal (Set (Set.CountableSubset H))} {hI : Set.CountableSubset.IsFineIdeal I}
    {A : Set (Set.CountableSubset H)} :
    A ∈ jdfSet f I hI ↔ A ∈ I ∨ ∃ hA : A ∉ I,
      idealRank I hI.isCountablyComplete hI.ne_top f <
        idealRank (I.restrict A) (hI.isCountablyComplete.restrict A)
          (Order.Ideal.restrict_ne_top_iff.mpr hA) f := by exact Iff.rfl

private lemma jdfSet_lower {f : Set.CountableSubset H → Ordinal.{v}}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (hI : Set.CountableSubset.IsFineIdeal I)
    {A B : Set (Set.CountableSubset H)} (hBA : B ⊆ A) (hA : A ∈ jdfSet f I hI) :
    B ∈ jdfSet f I hI := by
  rcases hA with hAI | ⟨hAnI, hlt⟩
  · exact Or.inl (I.lower hBA hAI)
  · by_cases hBI : B ∈ I
    · exact Or.inl hBI
    · refine Or.inr ⟨hBI, hlt.trans_le ?_⟩
      exact idealRank_restrict_le_of_subset hI.isCountablyComplete hBA hAnI hBI f

private lemma restrict_union_of_mem_right {α : Type*} (I : Order.Ideal (Set α))
    {A B : Set α} (hB : B ∈ I) : I.restrict (A ∪ B) = I.restrict A := by
  ext C
  simp only [SetLike.mem_coe, Order.Ideal.mem_restrict_iff, union_inter_distrib_right]
  refine ⟨fun h ↦ I.lower subset_union_left h, fun h ↦ ?_⟩
  exact I.sup_mem h (I.lower inter_subset_left hB)

private lemma jdf_claim1_aux {ι : Type*} [Countable ι] [Nonempty ι]
    {I : Order.Ideal (Set (Set.CountableSubset H))} (hcc : I.IsCountablyComplete)
    {B : ι → Set (Set.CountableSubset H)}
    (hdisj : Pairwise (Disjoint on B)) (hB : ∀ i, B i ∉ I)
    (ζ : Ordinal.{max u (v + 1)}) :
    ∀ (f : Set.CountableSubset H → Ordinal.{v})
      (f_fam : ι → Set.CountableSubset H → Ordinal.{v}),
      (∀ i, idealLe (I.restrict (B i)) (f_fam i) f) →
      (∀ i, ζ ≤ idealRank (I.restrict (B i)) (hcc.restrict (B i))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB i)) (f_fam i)) →
      ζ ≤ idealRank (I.restrict (⋃ i, B i)) (hcc.restrict (⋃ i, B i))
        (Order.Ideal.restrict_ne_top_iff.mpr fun hmem ↦
          let i₀ := Classical.arbitrary ι
          hB i₀ (I.lower (Set.subset_iUnion B i₀) hmem)) f := by
  have hBU : (⋃ i, B i) ∉ I := fun hmem ↦
    let i₀ := Classical.arbitrary ι
    hB i₀ (I.lower (Set.subset_iUnion B i₀) hmem)
  refine wellFounded_lt.induction (C := fun ζ ↦
    ∀ (f : Set.CountableSubset H → Ordinal.{v})
      (f_fam : ι → Set.CountableSubset H → Ordinal.{v}),
      (∀ i, idealLe (I.restrict (B i)) (f_fam i) f) →
      (∀ i, ζ ≤ idealRank (I.restrict (B i)) (hcc.restrict (B i))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB i)) (f_fam i)) →
      ζ ≤ idealRank (I.restrict (⋃ i, B i)) (hcc.restrict (⋃ i, B i))
        (Order.Ideal.restrict_ne_top_iff.mpr hBU) f) ζ ?_
  intro ζ IH f f_fam hle hζ
  by_contra! hlt
  set α : Ordinal.{max u (v + 1)} :=
    idealRank (I.restrict (⋃ i, B i)) (hcc.restrict (⋃ i, B i))
      (Order.Ideal.restrict_ne_top_iff.mpr hBU) f
  by_cases hsucc : Order.succ α < ζ
  · have hle_succ : Order.succ α ≤ α :=
      IH (Order.succ α) hsucc f f_fam hle fun i ↦ hsucc.le.trans (hζ i)
    exact (Order.lt_succ α).not_ge hle_succ
  · have hα_lt_f : ∀ i, α < idealRank (I.restrict (B i)) (hcc.restrict (B i))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB i)) (f_fam i) := fun i ↦
      hlt.trans_le (hζ i)
    have hex : ∀ i : ι, ∃ g : Set.CountableSubset H → Ordinal.{v},
        idealLt (I.restrict (B i)) g (f_fam i) ∧
          idealRank (I.restrict (B i)) (hcc.restrict (B i))
            (Order.Ideal.restrict_ne_top_iff.mpr (hB i)) g = α := fun i ↦
      exists_idealLt_idealRank_eq (hcc.restrict (B i))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB i)) (hα_lt_f i)
    classical
    choose g_fam hg_lt hg_rk using hex
    let g : Set.CountableSubset H → Ordinal.{v} := fun M ↦
      if hM : ∃ i, M ∈ B i then g_fam hM.choose M else 0
    have hg_eqOn : ∀ i : ι, Set.EqOn g (g_fam i) (B i) := fun i M hMi ↦ by
      have hM : ∃ j, M ∈ B j := ⟨i, hMi⟩
      have hid : hM.choose = i := by
        by_contra hne
        exact (hdisj hne).le_bot ⟨hM.choose_spec, hMi⟩
      simp only [g, hM, ↓reduceDIte, hid]
    have hg_idealLe : ∀ i : ι, idealLe (I.restrict (B i)) (g_fam i) g := fun i ↦
      (idealEq_of_eqOn_restrict (hg_eqOn i)).symm.idealLe
    have hα_le_g : α ≤ idealRank (I.restrict (⋃ i, B i)) (hcc.restrict (⋃ i, B i))
        (Order.Ideal.restrict_ne_top_iff.mpr hBU) g :=
      IH α hlt g g_fam hg_idealLe fun i ↦ (hg_rk i).ge
    have hgf_lt : idealLt (I.restrict (⋃ i, B i)) g f := by
      rw [idealLt_restrict_iff, Set.iUnion_inter]
      refine hcc.iUnion_mem fun i ↦ ?_
      rw [← idealLt_restrict_iff]
      exact ((idealEq_of_eqOn_restrict (hg_eqOn i)).trans_idealLt (hg_lt i)).trans_idealLe (hle i)
    have hlt_α : idealRank (I.restrict (⋃ i, B i)) (hcc.restrict (⋃ i, B i))
        (Order.Ideal.restrict_ne_top_iff.mpr hBU) g < α :=
      idealRank_lt_of_idealLt (hcc.restrict (⋃ i, B i))
        (Order.Ideal.restrict_ne_top_iff.mpr hBU) hgf_lt
    exact hlt_α.not_ge hα_le_g

/-- Given pairwise disjoint `I`-positive sets `B n` and functions `f_fam n ≤_{I + B n} f`, any
ordinal `ζ` bounded below by all `rk_{I + B n}(f_fam n)` is bounded above by
`rk_{I + ⋃ n, B n}(f)`. -/
theorem jdf_countable_rank_le_of_le {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete)
    {B : ℕ → Set (Set.CountableSubset H)} (hdisj : Pairwise (Disjoint on B))
    (hB : ∀ n : ℕ, B n ∉ I) {f : Set.CountableSubset H → Ordinal.{v}}
    {f_fam : ℕ → Set.CountableSubset H → Ordinal.{v}}
    (hle : ∀ n : ℕ, idealLe (I.restrict (B n)) (f_fam n) f)
    {ζ : Ordinal.{max u (v + 1)}}
    (hζ : ∀ n : ℕ, ζ ≤ idealRank (I.restrict (B n)) (hcc.restrict (B n))
      (Order.Ideal.restrict_ne_top_iff.mpr (hB n)) (f_fam n))
    (hBU : (⋃ n : ℕ, B n) ∉ I :=
      fun hmem ↦ hB 0 (I.lower (Set.subset_iUnion B 0) hmem)) :
    ζ ≤ idealRank (I.restrict (⋃ n : ℕ, B n)) (hcc.restrict (⋃ n : ℕ, B n))
      (Order.Ideal.restrict_ne_top_iff.mpr hBU) f :=
  jdf_claim1_aux hcc hdisj hB ζ f f_fam hle hζ

/-- For pairwise disjoint `I`-positive sets `B n` and functions `f_fam n ≤_{I + B n} f`,
`⨅ n, rk_{I + B n}(f_fam n) ≤ rk_{I + ⋃ n, B n}(f)`. -/
theorem jdf_countable_iInf_rank_le {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete)
    {B : ℕ → Set (Set.CountableSubset H)} (hdisj : Pairwise (Disjoint on B))
    (hB : ∀ n : ℕ, B n ∉ I) {f : Set.CountableSubset H → Ordinal.{v}}
    {f_fam : ℕ → Set.CountableSubset H → Ordinal.{v}}
    (hle : ∀ n : ℕ, idealLe (I.restrict (B n)) (f_fam n) f)
    (hBU : (⋃ n : ℕ, B n) ∉ I :=
      fun hmem ↦ hB 0 (I.lower (Set.subset_iUnion B 0) hmem)) :
    (⨅ n : ℕ, idealRank (I.restrict (B n)) (hcc.restrict (B n))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB n)) (f_fam n)) ≤
      idealRank (I.restrict (⋃ n : ℕ, B n)) (hcc.restrict (⋃ n : ℕ, B n))
        (Order.Ideal.restrict_ne_top_iff.mpr hBU) f :=
  jdf_countable_rank_le_of_le hcc hdisj hB hle
    (fun n ↦ ciInf_le (OrderBot.bddBelow _) n) hBU

private lemma jdfSet_iUnion_mem {f : Set.CountableSubset H → Ordinal.{v}}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (hI : Set.CountableSubset.IsFineIdeal I)
    (A : ℕ → Set (Set.CountableSubset H)) (hA : ∀ n, A n ∈ jdfSet f I hI) :
    (⋃ n, A n) ∈ jdfSet f I hI := by
  let B : ℕ → Set (Set.CountableSubset H) := disjointed A
  have hB_sub : ∀ n, B n ⊆ A n := disjointed_subset A
  have hB_disj : Pairwise (Disjoint on B) := disjoint_disjointed A
  have hB_mem : ∀ n, B n ∈ jdfSet f I hI := fun n ↦ jdfSet_lower hI (hB_sub n) (hA n)
  have hU_eq : (⋃ n, A n) = ⋃ n, B n := iUnion_disjointed.symm
  rw [hU_eq]
  by_cases hUI : (⋃ n, B n) ∈ I
  · exact Or.inl hUI
  · refine Or.inr ⟨hUI, ?_⟩
    let S := {n : ℕ // B n ∉ I}
    have hSne : Nonempty S := by
      obtain ⟨n₀, hn₀⟩ := hI.isCountablyComplete.exists_notMem_of_iUnion_notMem hUI
      exact ⟨⟨n₀, hn₀⟩⟩
    let U₁ : Set (Set.CountableSubset H) := ⋃ s : S, B s.1
    let U₀ : Set (Set.CountableSubset H) := ⋃ s : {n : ℕ // B n ∈ I}, B s.1
    have hU_split : (⋃ n, B n) = U₁ ∪ U₀ := by
      ext M
      rw [mem_union, mem_iUnion, mem_iUnion, mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        by_cases hnI : B n ∈ I
        · exact Or.inr ⟨⟨n, hnI⟩, hn⟩
        · exact Or.inl ⟨⟨n, hnI⟩, hn⟩
      · rintro (⟨⟨n, _⟩, hn⟩ | ⟨⟨n, _⟩, hn⟩)
        · exact ⟨n, hn⟩
        · exact ⟨n, hn⟩
    have hU₀_mem : U₀ ∈ I := hI.isCountablyComplete.iUnion_mem fun s ↦ s.2
    have hU₁_notMem : U₁ ∉ I := fun hmem ↦
      hUI (hU_split ▸ I.sup_mem hmem hU₀_mem)
    have hdisj_S : Pairwise (Disjoint on fun s : S ↦ B s.1) := fun s t hst ↦
      hB_disj (fun heq ↦ hst (Subtype.ext heq))
    have hrk_le : Order.succ (idealRank I hI.isCountablyComplete hI.ne_top f) ≤
        idealRank (I.restrict U₁) (hI.isCountablyComplete.restrict U₁)
          (Order.Ideal.restrict_ne_top_iff.mpr hU₁_notMem) f := by
      refine jdf_claim1_aux hI.isCountablyComplete hdisj_S (fun s ↦ s.2)
        (Order.succ (idealRank I hI.isCountablyComplete hI.ne_top f)) f (fun _ ↦ f)
        (fun s ↦ idealLe.refl _ _) fun s ↦ ?_
      rcases hB_mem s.1 with hsI | ⟨hs_not, hlt⟩
      · exact (s.2 hsI).elim
      · exact Order.succ_le_of_lt hlt
    have hcongr : idealRank (I.restrict U₁) (hI.isCountablyComplete.restrict U₁)
          (Order.Ideal.restrict_ne_top_iff.mpr hU₁_notMem) f =
        idealRank (I.restrict (⋃ n, B n)) (hI.isCountablyComplete.restrict (⋃ n, B n))
          (Order.Ideal.restrict_ne_top_iff.mpr hUI) f := by
      refine idealRank_congr_ideal ?_ _ _ _ _ f
      rw [hU_split, restrict_union_of_mem_right I hU₀_mem]
    rw [hcongr] at hrk_le
    exact Order.succ_le_iff.mp hrk_le

/-- Shelah's ideal jump operator $\mathbf{I}[f, \mathcal{I}]$ for a fine ideal `I` on
`Set (Set.CountableSubset H)`. -/
def jdfIdeal (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hI : Set.CountableSubset.IsFineIdeal I) :
    Order.Ideal (Set (Set.CountableSubset H)) where
  carrier := jdfSet f I hI
  lower' _ _ hBA hA := jdfSet_lower hI hBA hA
  nonempty' := ⟨∅, Or.inl I.bot_mem⟩
  directed' A hA B hB := by
    let seq : ℕ → Set (Set.CountableSubset H) := fun n ↦ if n = 0 then A else B
    have hU : A ∪ B = ⋃ n, seq n := by
      ext M
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (hMA | hMB)
        · exact ⟨0, by simpa only [seq, ↓reduceIte] using hMA⟩
        · exact ⟨1, by simpa only [seq, Nat.one_ne_zero, ↓reduceIte] using hMB⟩
      · rintro ⟨n, hn⟩
        by_cases hn0 : n = 0
        · exact Or.inl (by simpa only [seq, hn0, ↓reduceIte] using hn)
        · exact Or.inr (by simpa only [seq, hn0, ↓reduceIte] using hn)
    refine ⟨A ∪ B, ?_, Set.subset_union_left, Set.subset_union_right⟩
    rw [hU]
    exact jdfSet_iUnion_mem hI seq fun n ↦ by
      by_cases hn0 : n = 0 <;> simp only [seq, hn0, ↓reduceIte] <;> assumption

/-- Underlying carrier of `jdfIdeal f I hI`. -/
theorem coe_jdfIdeal (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hI : Set.CountableSubset.IsFineIdeal I) :
    (jdfIdeal f I hI : Set (Set (Set.CountableSubset H))) = jdfSet f I hI := by rfl

/-- Membership characterization of `jdfIdeal f I hI`. -/
@[simp, grind =]
theorem mem_jdfIdeal_iff {f : Set.CountableSubset H → Ordinal.{v}}
    {I : Order.Ideal (Set (Set.CountableSubset H))} {hI : Set.CountableSubset.IsFineIdeal I}
    {A : Set (Set.CountableSubset H)} :
    A ∈ jdfIdeal f I hI ↔ A ∈ I ∨ ∃ hA : A ∉ I,
      idealRank I hI.isCountablyComplete hI.ne_top f <
        idealRank (I.restrict A) (hI.isCountablyComplete.restrict A)
          (Order.Ideal.restrict_ne_top_iff.mpr hA) f := by exact Iff.rfl

/-- Membership in `jdfIdeal f I hI` for an `I`-positive set `A ∉ I`. -/
theorem mem_jdfIdeal_iff_of_notMem {f : Set.CountableSubset H → Ordinal.{v}}
    {I : Order.Ideal (Set (Set.CountableSubset H))} {hI : Set.CountableSubset.IsFineIdeal I}
    {A : Set (Set.CountableSubset H)} (hA : A ∉ I) :
    A ∈ jdfIdeal f I hI ↔
      idealRank I hI.isCountablyComplete hI.ne_top f <
        idealRank (I.restrict A) (hI.isCountablyComplete.restrict A)
          (Order.Ideal.restrict_ne_top_iff.mpr hA) f := by
  rw [mem_jdfIdeal_iff]
  exact ⟨fun h ↦ h.elim (fun hAI ↦ (hA hAI).elim) fun ⟨_, hlt⟩ ↦ hlt,
    fun hlt ↦ Or.inr ⟨hA, hlt⟩⟩

/-- `I` is contained in `jdfIdeal f I hI`. -/
theorem le_jdfIdeal (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hI : Set.CountableSubset.IsFineIdeal I) :
    I ≤ jdfIdeal f I hI :=
  fun _ hA ↦ Or.inl hA

/-- `jdfIdeal f I hI` is countably complete. -/
theorem jdfIdeal_isCountablyComplete (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hI : Set.CountableSubset.IsFineIdeal I) :
    (jdfIdeal f I hI).IsCountablyComplete :=
  jdfSet_iUnion_mem hI

/-- `jdfIdeal f I hI` is proper (`≠ ⊤`). -/
theorem jdfIdeal_ne_top (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hI : Set.CountableSubset.IsFineIdeal I) :
    jdfIdeal f I hI ≠ ⊤ := by
  refine Order.Ideal.top_notMem_iff_ne_top.mp fun hmem ↦ ?_
  change (Set.univ : Set (Set.CountableSubset H)) ∈ jdfIdeal f I hI at hmem
  rcases mem_jdfIdeal_iff.mp hmem with huniv | ⟨_, hlt⟩
  · exact hI.univ_notMem huniv
  · have hcongr : idealRank (I.restrict Set.univ) (hI.isCountablyComplete.restrict Set.univ)
        (Order.Ideal.restrict_ne_top_iff.mpr hI.univ_notMem) f =
        idealRank I hI.isCountablyComplete hI.ne_top f :=
      idealRank_congr_ideal (Order.Ideal.restrict_univ I) _ _ _ _ f
    exact lt_irrefl _ (hcongr ▸ hlt)

/-- For any fine ideal `I`, `jdfIdeal f I hI` is a fine ideal extending `I`. -/
theorem jdfIdeal_isFineIdeal (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hI : Set.CountableSubset.IsFineIdeal I) :
    Set.CountableSubset.IsFineIdeal (jdfIdeal f I hI) :=
  Set.CountableSubset.isFineIdeal_iff.mpr
    ⟨jdfIdeal_ne_top f I hI, jdfIdeal_isCountablyComplete f I hI,
      fun x ↦ le_jdfIdeal f I hI (hI.notMem_setOf_mem_ideal x)⟩

/-- If `A ∉ jdfIdeal f I hI`, then restricting `I` to `A` preserves `idealRank` at `f`. -/
theorem idealRank_restrict_eq_of_notMem_jdfIdeal
    {f : Set.CountableSubset H → Ordinal.{v}}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (hI : Set.CountableSubset.IsFineIdeal I)
    {A : Set (Set.CountableSubset H)} (hA : A ∉ jdfIdeal f I hI) :
    idealRank (I.restrict A) (hI.isCountablyComplete.restrict A)
        (Order.Ideal.restrict_ne_top_iff.mpr (fun h ↦ hA (le_jdfIdeal f I hI h))) f =
      idealRank I hI.isCountablyComplete hI.ne_top f := by
  have hAnI : A ∉ I := fun h ↦ hA (le_jdfIdeal f I hI h)
  refine le_antisymm ?_ (idealRank_le_of_le (I.le_restrict A) _ _ _ _ f)
  by_contra! hlt
  exact hA ((mem_jdfIdeal_iff_of_notMem hAnI).mpr hlt)

/-- Restricted invariance of `idealRank`: if `S ⊆ Z` and `S ∉ jdfIdeal f (I.restrict Z) hIZ`,
then `rk_{I + Z}(f) = rk_{I + S}(f)`. -/
theorem idealRank_restrict_eq_of_subset_of_notMem_jdfIdeal
    {f : Set.CountableSubset H → Ordinal.{v}}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (hcc : I.IsCountablyComplete)
    {Z S : Set (Set.CountableSubset H)} (hZ : Z ∉ I)
    (hIZ : Set.CountableSubset.IsFineIdeal (I.restrict Z)) (hSZ : S ⊆ Z)
    (hS_not : S ∉ jdfIdeal f (I.restrict Z) hIZ)
    (hS : S ∉ I := fun h ↦ hS_not (le_jdfIdeal f (I.restrict Z) hIZ (I.le_restrict Z h))) :
    idealRank (I.restrict Z) (hcc.restrict Z) (Order.Ideal.restrict_ne_top_iff.mpr hZ) f =
      idealRank (I.restrict S) (hcc.restrict S) (Order.Ideal.restrict_ne_top_iff.mpr hS) f := by
  have heq₁ := idealRank_restrict_eq_of_notMem_jdfIdeal hIZ hS_not
  have heq₂ := idealRank_restrict_restrict_of_subset hcc hSZ hS
    (fun h ↦ hS_not (le_jdfIdeal f (I.restrict Z) hIZ h)) f
  have heq₃ : idealRank (I.restrict Z) (hcc.restrict Z) (Order.Ideal.restrict_ne_top_iff.mpr hZ) f =
      idealRank (I.restrict Z) hIZ.isCountablyComplete hIZ.ne_top f :=
    idealRank_congr_ideal rfl _ _ _ _ f
  exact heq₃.trans (heq₁.symm.trans heq₂)

/-- Diagonal union $\nabla_{x \in H'} B_x$ of a family indexed by a subset `H' : Set H`, defined
as $\nabla_{x \in H} \tilde{B}_x$ with $\tilde{B}_x = B_x$ on `H'` and $\emptyset$ off `H'`. -/
def diagUnionOn (H' : Set H) (B : H' → Set (Set.CountableSubset H)) :
    Set (Set.CountableSubset H) :=
  Set.CountableSubset.diagUnion fun x : H ↦ ⋃ (hx : x ∈ H'), B ⟨x, hx⟩

/-- Unfolding equation for `diagUnionOn`. -/
theorem diagUnionOn_def (H' : Set H) (B : H' → Set (Set.CountableSubset H)) :
    diagUnionOn H' B =
      Set.CountableSubset.diagUnion (fun x : H ↦ ⋃ (hx : x ∈ H'), B ⟨x, hx⟩) := by rfl

/-- Membership characterization of `diagUnionOn`. -/
@[grind =]
theorem mem_diagUnionOn_iff {H' : Set H} {B : H' → Set (Set.CountableSubset H)}
    {M : Set.CountableSubset H} :
    M ∈ diagUnionOn H' B ↔ ∃ x : H', x.1 ∈ M ∧ M ∈ B x := by
  rw [diagUnionOn_def, Set.CountableSubset.mem_diagUnion_iff]
  constructor
  · rintro ⟨x, hxM, hxB⟩
    rw [mem_iUnion] at hxB
    exact ⟨⟨x, hxB.1⟩, hxM, hxB.2⟩
  · rintro ⟨⟨x, hxH'⟩, hxM, hxB⟩
    exact ⟨x, hxM, mem_iUnion.mpr ⟨hxH', hxB⟩⟩

/-- Positivity of a diagonal union `diagUnionOn H' B` of `I`-positive sets under a fine ideal. -/
theorem jdf_diagUnion_notMem {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hI : Set.CountableSubset.IsFineIdeal I) {H' : Set H} (hH' : H'.Nonempty)
    {B : H' → Set (Set.CountableSubset H)} (hB : ∀ x : H', B x ∉ I) :
    diagUnionOn H' B ∉ I := by
  obtain ⟨x₀, hx₀⟩ := hH'
  let x' : H' := ⟨x₀, hx₀⟩
  intro hmem
  have hsub₁ : B x' ∩ {M : Set.CountableSubset H | x₀ ∈ M} ⊆ diagUnionOn H' B :=
    fun M ⟨hMB, hMx⟩ ↦ mem_diagUnionOn_iff.mpr ⟨x', hMx, hMB⟩
  have hsub₂ : B x' ∩ {M : Set.CountableSubset H | x₀ ∉ M} ⊆
      {M : Set.CountableSubset H | x₀ ∉ M} := inter_subset_right
  have hsplit : (B x' ∩ {M : Set.CountableSubset H | x₀ ∈ M}) ∪
      (B x' ∩ {M : Set.CountableSubset H | x₀ ∉ M}) = B x' := by
    ext M
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    tauto
  exact hB x' (hsplit ▸ I.sup_mem (I.lower hsub₁ hmem)
    (I.lower hsub₂ (hI.notMem_setOf_mem_ideal x₀)))

private lemma jdf_claim2_aux {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hI : Set.CountableSubset.IsFineIdeal I) (hnorm : Set.CountableSubset.IsNormalIdeal I)
    {H' : Set H} (hH' : H'.Nonempty)
    {B : H' → Set (Set.CountableSubset H)} (hB : ∀ x : H', B x ∉ I)
    (hB_sub : ∀ M : Set.CountableSubset H, {x : H' | x.1 ∈ M ∧ M ∈ B x}.Subsingleton)
    (hBdiag : diagUnionOn H' B ∉ I) (ζ : Ordinal.{max u (v + 1)}) :
    ∀ (f : Set.CountableSubset H → Ordinal.{v})
      (f_fam : H' → Set.CountableSubset H → Ordinal.{v}),
      (∀ x : H', idealLe (I.restrict (B x)) (f_fam x) f) →
      (∀ x : H', ζ ≤ idealRank (I.restrict (B x)) (hI.isCountablyComplete.restrict (B x))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB x)) (f_fam x)) →
      ζ ≤ idealRank (I.restrict (diagUnionOn H' B))
        (hI.isCountablyComplete.restrict (diagUnionOn H' B))
        (Order.Ideal.restrict_ne_top_iff.mpr hBdiag) f := by
  refine wellFounded_lt.induction (C := fun ζ ↦
    ∀ (f : Set.CountableSubset H → Ordinal.{v})
      (f_fam : H' → Set.CountableSubset H → Ordinal.{v}),
      (∀ x : H', idealLe (I.restrict (B x)) (f_fam x) f) →
      (∀ x : H', ζ ≤ idealRank (I.restrict (B x)) (hI.isCountablyComplete.restrict (B x))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB x)) (f_fam x)) →
      ζ ≤ idealRank (I.restrict (diagUnionOn H' B))
        (hI.isCountablyComplete.restrict (diagUnionOn H' B))
        (Order.Ideal.restrict_ne_top_iff.mpr hBdiag) f) ζ ?_
  intro ζ IH f f_fam hle hζ
  by_contra! hlt
  set α : Ordinal.{max u (v + 1)} :=
    idealRank (I.restrict (diagUnionOn H' B))
      (hI.isCountablyComplete.restrict (diagUnionOn H' B))
      (Order.Ideal.restrict_ne_top_iff.mpr hBdiag) f
  by_cases hsucc : Order.succ α < ζ
  · have hle_succ : Order.succ α ≤ α :=
      IH (Order.succ α) hsucc f f_fam hle fun x ↦ hsucc.le.trans (hζ x)
    exact (Order.lt_succ α).not_ge hle_succ
  · have hα_lt_f : ∀ x : H', α < idealRank (I.restrict (B x))
        (hI.isCountablyComplete.restrict (B x))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB x)) (f_fam x) := fun x ↦
      hlt.trans_le (hζ x)
    have hex : ∀ x : H', ∃ g : Set.CountableSubset H → Ordinal.{v},
        idealLt (I.restrict (B x)) g (f_fam x) ∧
          idealRank (I.restrict (B x)) (hI.isCountablyComplete.restrict (B x))
            (Order.Ideal.restrict_ne_top_iff.mpr (hB x)) g = α := fun x ↦
      exists_idealLt_idealRank_eq (hI.isCountablyComplete.restrict (B x))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB x)) (hα_lt_f x)
    classical
    choose g_fam hg_lt hg_rk using hex
    let g : Set.CountableSubset H → Ordinal.{v} := fun M ↦
      if hM : ∃ x : H', x.1 ∈ M ∧ M ∈ B x then g_fam hM.choose M else 0
    have hg_eqOn : ∀ x : H', Set.EqOn g (g_fam x) (B x ∩ {M | x.1 ∈ M}) := fun x M ⟨hMB, hxM⟩ ↦ by
      have hM : ∃ y : H', y.1 ∈ M ∧ M ∈ B y := ⟨x, hxM, hMB⟩
      have heq_x : hM.choose = x :=
        hB_sub M hM.choose_spec ⟨hxM, hMB⟩
      simp only [g, hM, ↓reduceDIte, heq_x]
    have hg_idealEq : ∀ x : H', idealEq (I.restrict (B x)) g (g_fam x) := fun x ↦ by
      rw [idealEq_restrict_iff]
      refine I.lower ?_ (hI.notMem_setOf_mem_ideal x.1)
      intro M ⟨hMB, hne⟩ hxM
      exact hne (hg_eqOn x ⟨hMB, hxM⟩)
    have hg_idealLe : ∀ x : H', idealLe (I.restrict (B x)) (g_fam x) g := fun x ↦
      (hg_idealEq x).symm.idealLe
    have hα_le_g : α ≤ idealRank (I.restrict (diagUnionOn H' B))
        (hI.isCountablyComplete.restrict (diagUnionOn H' B))
        (Order.Ideal.restrict_ne_top_iff.mpr hBdiag) g :=
      IH α hlt g g_fam hg_idealLe fun x ↦ (hg_rk x).ge
    have hgf_lt : idealLt (I.restrict (diagUnionOn H' B)) g f := by
      by_contra hnot
      rw [idealLt_restrict_iff] at hnot
      let B' : Set (Set.CountableSubset H) :=
        diagUnionOn H' B ∩ {M : Set.CountableSubset H | f M ≤ g M}
      have hB'_not : B' ∉ I := hnot
      let Φ : Set.CountableSubset H → H := fun M ↦
        if hM : ∃ x : H', x.1 ∈ M ∧ M ∈ B x then hM.choose.1 else hH'.some
      have hΦ : Set.CountableSubset.IsChoiceRegressiveOn Φ B' := fun M hMB' ↦ by
        have hM : ∃ x : H', x.1 ∈ M ∧ M ∈ B x := mem_diagUnionOn_iff.mp hMB'.1
        simpa only [Φ, hM, ↓reduceDIte] using hM.choose_spec.1
      obtain ⟨x₀, hfib_not⟩ := hnorm.exists_notMem_fiber_of_isChoiceRegressiveOn hB'_not hΦ
      have hfib_ne : {M ∈ B' | Φ M = x₀}.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hfib_not (hemp ▸ I.bot_mem)
      obtain ⟨M₀, hM₀B', hM₀Φ⟩ := hfib_ne
      have hM₀_ex : ∃ x : H', x.1 ∈ M₀ ∧ M₀ ∈ B x := mem_diagUnionOn_iff.mp hM₀B'.1
      have hx₀_mem : x₀ ∈ H' := by
        have : hM₀_ex.choose.1 = x₀ := by simpa only [Φ, hM₀_ex, ↓reduceDIte] using hM₀Φ
        exact this ▸ hM₀_ex.choose.2
      let x' : H' := ⟨x₀, hx₀_mem⟩
      have hfib_sub : {M ∈ B' | Φ M = x₀} ⊆ B x' ∩ {M : Set.CountableSubset H | f M ≤ g M} := by
        rintro M ⟨⟨hMBdiag, hMle⟩, hMΦ⟩
        have hM_ex : ∃ y : H', y.1 ∈ M ∧ M ∈ B y := mem_diagUnionOn_iff.mp hMBdiag
        have heq_x' : hM_ex.choose = x' := Subtype.ext (by
          simpa only [Φ, hM_ex, ↓reduceDIte] using hMΦ)
        exact ⟨heq_x' ▸ hM_ex.choose_spec.2, hMle⟩
      have hnot_lt : ¬ idealLt (I.restrict (B x')) g f := by
        rw [idealLt_restrict_iff]
        exact fun hmem ↦ hfib_not (I.lower hfib_sub hmem)
      exact hnot_lt (((hg_idealEq x').trans_idealLt (hg_lt x')).trans_idealLe (hle x'))
    have hlt_α : idealRank (I.restrict (diagUnionOn H' B))
        (hI.isCountablyComplete.restrict (diagUnionOn H' B))
        (Order.Ideal.restrict_ne_top_iff.mpr hBdiag) g < α :=
      idealRank_lt_of_idealLt (hI.isCountablyComplete.restrict (diagUnionOn H' B))
        (Order.Ideal.restrict_ne_top_iff.mpr hBdiag) hgf_lt
    exact hlt_α.not_ge hα_le_g

/-- For a fine normal ideal `I`, a family `B : H' → Set (CountableSubset H)` of `I`-positive sets
with subsingleton fibers `{x : H' | x.1 ∈ M ∧ M ∈ B x}`, and functions `f_fam x ≤_{I + B x} f`,
any ordinal `ζ` bounded below by all `rk_{I + B x}(f_fam x)` is bounded above by
`rk_{I + diagUnionOn H' B}(f)`. -/
theorem jdf_diagUnion_rank_le_of_le {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hI : Set.CountableSubset.IsFineIdeal I) (hnorm : Set.CountableSubset.IsNormalIdeal I)
    {H' : Set H} (hH' : H'.Nonempty)
    {B : H' → Set (Set.CountableSubset H)} (hB : ∀ x : H', B x ∉ I)
    (hB_sub : ∀ M : Set.CountableSubset H, {x : H' | x.1 ∈ M ∧ M ∈ B x}.Subsingleton)
    {f : Set.CountableSubset H → Ordinal.{v}}
    {f_fam : H' → Set.CountableSubset H → Ordinal.{v}}
    (hle : ∀ x : H', idealLe (I.restrict (B x)) (f_fam x) f)
    {ζ : Ordinal.{max u (v + 1)}}
    (hζ : ∀ x : H', ζ ≤ idealRank (I.restrict (B x)) (hI.isCountablyComplete.restrict (B x))
      (Order.Ideal.restrict_ne_top_iff.mpr (hB x)) (f_fam x))
    (hBdiag : diagUnionOn H' B ∉ I := jdf_diagUnion_notMem hI hH' hB) :
    ζ ≤ idealRank (I.restrict (diagUnionOn H' B))
      (hI.isCountablyComplete.restrict (diagUnionOn H' B))
      (Order.Ideal.restrict_ne_top_iff.mpr hBdiag) f :=
  jdf_claim2_aux hI hnorm hH' hB hB_sub hBdiag ζ f f_fam hle hζ

/-- Infimum rank lower bound for disjointified diagonal unions:
`⨅ x : H', rk_{I + B x}(f_fam x) ≤ rk_{I + diagUnionOn H' B}(f)`. -/
theorem jdf_diagUnion_iInf_rank_le {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hI : Set.CountableSubset.IsFineIdeal I) (hnorm : Set.CountableSubset.IsNormalIdeal I)
    {H' : Set H} (hH' : H'.Nonempty)
    {B : H' → Set (Set.CountableSubset H)} (hB : ∀ x : H', B x ∉ I)
    (hB_sub : ∀ M : Set.CountableSubset H, {x : H' | x.1 ∈ M ∧ M ∈ B x}.Subsingleton)
    {f : Set.CountableSubset H → Ordinal.{v}}
    {f_fam : H' → Set.CountableSubset H → Ordinal.{v}}
    (hle : ∀ x : H', idealLe (I.restrict (B x)) (f_fam x) f)
    (hBdiag : diagUnionOn H' B ∉ I := jdf_diagUnion_notMem hI hH' hB) :
    (⨅ x : H', idealRank (I.restrict (B x)) (hI.isCountablyComplete.restrict (B x))
        (Order.Ideal.restrict_ne_top_iff.mpr (hB x)) (f_fam x)) ≤
      idealRank (I.restrict (diagUnionOn H' B))
        (hI.isCountablyComplete.restrict (diagUnionOn H' B))
        (Order.Ideal.restrict_ne_top_iff.mpr hBdiag) f :=
  let : Nonempty H' := hH'.to_subtype
  jdf_diagUnion_rank_le_of_le hI hnorm hH' hB hB_sub hle
    (fun x ↦ ciInf_le (OrderBot.bddBelow _) x) hBdiag

/-- If `I` is a fine normal ideal, then `jdfIdeal f I hI` is normal. -/
theorem jdfIdeal_isNormalIdeal (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H)))
    (hI : Set.CountableSubset.IsFineIdeal I) (hnorm : Set.CountableSubset.IsNormalIdeal I) :
    Set.CountableSubset.IsNormalIdeal (jdfIdeal f I hI) := by
  refine Set.CountableSubset.isNormalIdeal_iff.mpr ⟨jdfIdeal_ne_top f I hI, fun A hA ↦ ?_⟩
  let B : H → Set (Set.CountableSubset H) := fun x ↦
    {M : Set.CountableSubset H | M ∈ A x ∧ x ∈ M ∧ ∀ y : H, y ∈ M → M ∈ A y → ¬ WellOrderingRel y x}
  have hB_sub_A : ∀ x : H, B x ⊆ A x := fun _ _ hM ↦ hM.1
  have hB_mem : ∀ x : H, B x ∈ jdfIdeal f I hI := fun x ↦
    (jdfIdeal f I hI).lower (hB_sub_A x) (hA x)
  have hdiag_eq : Set.CountableSubset.diagUnion B = Set.CountableSubset.diagUnion A := by
    refine subset_antisymm (Set.CountableSubset.diagUnion_mono hB_sub_A) fun M hMA ↦ ?_
    rw [Set.CountableSubset.mem_diagUnion_iff] at hMA ⊢
    let S : Set H := {y : H | y ∈ M ∧ M ∈ A y}
    have hSne : S.Nonempty := hMA
    let x := WellOrderingRel.isWellOrder.wf.min S hSne
    have hxS : x ∈ S := WellOrderingRel.isWellOrder.wf.min_mem S hSne
    have hx_min : ∀ y ∈ S, ¬ WellOrderingRel y x := fun y hy ↦
      WellOrderingRel.isWellOrder.wf.not_lt_min S hy
    exact ⟨x, hxS.1, hxS.2, hxS.1, fun y hyM hyA ↦ hx_min y ⟨hyM, hyA⟩⟩
  by_cases hdiag_mem : Set.CountableSubset.diagUnion A ∈ I
  · exact le_jdfIdeal f I hI hdiag_mem
  · have hdiagB_not : Set.CountableSubset.diagUnion B ∉ I := hdiag_eq ▸ hdiag_mem
    let H' : Set H := {x : H | B x ∉ I}
    have hH'_ne : H'.Nonempty := by
      by_contra! hemp
      have hall : ∀ x : H, B x ∈ I := fun x ↦ by
        by_contra hx
        have : x ∈ H' := hx
        rw [hemp] at this
        exact this
      exact hdiagB_not (hnorm.diagUnion_mem hall)
    let Bpos : H' → Set (Set.CountableSubset H) := fun x ↦ B x.1
    have hBpos_not : ∀ x : H', Bpos x ∉ I := fun x ↦ x.2
    have hBpos_sub : ∀ M : Set.CountableSubset H, {x : H' | x.1 ∈ M ∧ M ∈ Bpos x}.Subsingleton :=
      fun M x₁ hx₁ x₂ hx₂ ↦ by
        rcases trichotomous_of WellOrderingRel x₁.1 x₂.1 with h12 | h12 | h21
        · exact (hx₂.2.2.2 x₁.1 hx₁.1 hx₁.2.1 h12).elim
        · exact Subtype.ext h12
        · exact (hx₁.2.2.2 x₂.1 hx₂.1 hx₂.2.1 h21).elim
    classical
    let Bdiag := diagUnionOn H' Bpos
    let Bnull := Set.CountableSubset.diagUnion (fun x : H ↦ if x ∈ H' then ∅ else B x)
    have hB_split : Set.CountableSubset.diagUnion B = Bdiag ∪ Bnull := by
      dsimp only [Bdiag, Bnull]
      rw [diagUnionOn_def, ← Set.CountableSubset.diagUnion_union]
      congr 1
      funext x
      by_cases hx : x ∈ H'
      · simp only [Bpos, hx, ↓reduceIte, union_empty, Set.iUnion_true]
      · simp only [hx, ↓reduceIte, empty_union, Set.iUnion_of_empty]
    have hBnull_mem : Bnull ∈ I := hnorm.diagUnion_mem fun x ↦ by
      by_cases hx : x ∈ H'
      · simp only [hx, ↓reduceIte]
        exact I.bot_mem
      · simp only [hx, ↓reduceIte]
        by_contra hnot
        exact hx hnot
    have hBdiag_not : Bdiag ∉ I := fun hmem ↦
      hdiagB_not (hB_split ▸ I.sup_mem hmem hBnull_mem)
    have hrk_le : Order.succ (idealRank I hI.isCountablyComplete hI.ne_top f) ≤
        idealRank (I.restrict Bdiag) (hI.isCountablyComplete.restrict Bdiag)
          (Order.Ideal.restrict_ne_top_iff.mpr hBdiag_not) f := by
      refine jdf_diagUnion_rank_le_of_le hI hnorm hH'_ne hBpos_not hBpos_sub
        (fun _ ↦ idealLe.refl _ _) (fun x ↦ ?_) hBdiag_not
      exact Order.succ_le_of_lt ((mem_jdfIdeal_iff_of_notMem x.2).mp (hB_mem x.1))
    have hcongr : idealRank (I.restrict Bdiag) (hI.isCountablyComplete.restrict Bdiag)
          (Order.Ideal.restrict_ne_top_iff.mpr hBdiag_not) f =
        idealRank (I.restrict (Set.CountableSubset.diagUnion A))
          (hI.isCountablyComplete.restrict _)
          (Order.Ideal.restrict_ne_top_iff.mpr hdiag_mem) f := by
      refine idealRank_congr_ideal ?_ _ _ _ _ f
      rw [← hdiag_eq, hB_split, restrict_union_of_mem_right I hBnull_mem]
    rw [hcongr] at hrk_le
    exact (mem_jdfIdeal_iff_of_notMem hdiag_mem).mpr (Order.succ_le_iff.mp hrk_le)

/-- For any fine normal ideal `I`, `jdfIdeal f I hI.isFineIdeal` is a fine normal ideal
extending `I`. -/
theorem jdfIdeal_isFineNormalIdeal (f : Set.CountableSubset H → Ordinal.{v})
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hI : Set.CountableSubset.IsFineNormalIdeal I) :
    Set.CountableSubset.IsFineNormalIdeal (jdfIdeal f I hI.isFineIdeal) :=
  Set.CountableSubset.isFineNormalIdeal_iff.mpr
    ⟨jdfIdeal_isFineIdeal f I hI.isFineIdeal,
      jdfIdeal_isNormalIdeal f I hI.isFineIdeal hI.isNormalIdeal⟩

end ShelahJdfOperator

end Papers.arxiv_2405_18431
