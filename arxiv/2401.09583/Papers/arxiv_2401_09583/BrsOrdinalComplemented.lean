module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09583.BrsTreeProj
public import Papers.arxiv_2401_09583.RomegaSpace

import Mathlib.Data.Nat.Pairing
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Orthogonal Complementation of the Bourgain–Rosenthal–Schechtman Spaces `R_α^p`

This module embeds each Bourgain–Rosenthal–Schechtman space `R_α^p` (`α < ω₁`) distributionally
as a prefix-closed tree subspace `brsTreeSubspace p (brsTreeOfOrdinal α)` in
`Lp ℝ p brsTreeMeasure`, and deduces:
- Theorem 4.4: `R_α^p` is `brsConst p`-orthogonally
  complemented in `Lp ℝ p (brsMeasure α)` for every `1 < p < ∞` and `α < ω₁`
  (`isOrthogComplemented_brsSubmodule`),
- Unconditional Remark 4.11: `R_ω^{p,0}` is `romegaConst p`-
  orthogonally complemented in `L_p[0, 1]` (`isOrthogComplemented_romegaZeroSubspace`),
- Unconditional Remark 4.12: unconditional and
  level-wise projection series for `R_ω^{p,0}` and every distributional copy thereof.

## Source correspondence

Formalizes Theorem 4.4 (`\label{Orth Compl spaces the BRS}`, `R_omega_p.tex:667`) and
unconditional Remarks 4.11–4.12 (`R_omega_p.tex:745-756`) of `arXiv:2401.09583`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.unitInterval
open scoped BigOperators ENNReal NNReal Ordinal Cardinal

namespace Papers.arxiv_2401_09583.BRS

/-! ### Part 1: Prefix-closed tree representation `brsTreeOfOrdinal` -/

private def brsRoot0 : BrsNode := ⟨[0], List.cons_ne_nil 0 []⟩

private def brsShiftSucc (σ : BrsNode) : BrsNode :=
  ⟨0 :: σ.1, List.cons_ne_nil 0 σ.1⟩

private def brsPairShift (n : ℕ) : BrsNode → BrsNode
  | ⟨[], h⟩ => False.elim (h rfl)
  | ⟨a :: t, _⟩ => ⟨Nat.pair n a :: t, List.cons_ne_nil _ t⟩

/-- Prefix-closed tree `T_α ⊆ BrsNode` associated with each countable ordinal `α < ω₁`
(defaulting to `∅` for `α ≥ ω₁` at limit stages). -/
def brsTreeOfOrdinal (α : Ordinal.{0}) : Set BrsNode :=
  Ordinal.limitRecOn α
    ∅
    (fun _ ih ↦ insert ⟨[0], List.cons_ne_nil 0 []⟩
      ((fun σ : BrsNode ↦ (⟨0 :: σ.1, List.cons_ne_nil 0 σ.1⟩ : BrsNode)) '' ih))
    (fun o ho ih ↦ if h : o < ω₁ then
      ⋃ n : ℕ, (fun σ : BrsNode ↦ match σ with
        | ⟨a :: t, _⟩ => ⟨Nat.pair n a :: t, List.cons_ne_nil _ t⟩) ''
          (ih (brsLimitIdx o n) (brsLimitIdx_lt ho h n))
      else ∅)

/-- Unfolding equation for `brsTreeOfOrdinal` at `0`. -/
theorem brsTreeOfOrdinal_zero : brsTreeOfOrdinal 0 = ∅ :=
  Ordinal.limitRecOn_zero _ _ _

/-- Unfolding equation for `brsTreeOfOrdinal` at `β + 1`. -/
theorem brsTreeOfOrdinal_succ (β : Ordinal.{0}) :
    brsTreeOfOrdinal (β + 1) =
      insert ⟨[0], List.cons_ne_nil 0 []⟩
        ((fun σ : BrsNode ↦ (⟨0 :: σ.1, List.cons_ne_nil 0 σ.1⟩ : BrsNode)) ''
          brsTreeOfOrdinal β) :=
  Ordinal.limitRecOn_add_one β _ _ _

private lemma brsTreeOfOrdinal_succ_eq (β : Ordinal.{0}) :
    brsTreeOfOrdinal (β + 1) = insert brsRoot0 (brsShiftSucc '' brsTreeOfOrdinal β) :=
  brsTreeOfOrdinal_succ β

/-- Unfolding equation for `brsTreeOfOrdinal` at a countable limit ordinal `o < ω₁`. -/
theorem brsTreeOfOrdinal_limit {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) (h : o < ω₁) :
    brsTreeOfOrdinal o =
      ⋃ n : ℕ, (fun σ : BrsNode ↦ match σ with
        | ⟨a :: t, _⟩ => ⟨Nat.pair n a :: t, List.cons_ne_nil _ t⟩) ''
          brsTreeOfOrdinal (brsLimitIdx o n) :=
  (Ordinal.limitRecOn_limit _ _ _ _ ho).trans (dite_eq_left_of_eq_true (eq_true h))

private lemma brsTreeOfOrdinal_limit_eq {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (h : o < ω₁) :
    brsTreeOfOrdinal o = ⋃ n : ℕ, brsPairShift n '' brsTreeOfOrdinal (brsLimitIdx o n) := by
  rw [brsTreeOfOrdinal_limit ho h]; refine Set.iUnion_congr fun n ↦ ?_
  congr 1; funext ⟨l, hl⟩; cases l with | nil => exact absurd rfl hl | cons _ _ => rfl

private lemma brsTreeOfOrdinal_limit_ge {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (h : ¬ o < ω₁) : brsTreeOfOrdinal o = ∅ :=
  (Ordinal.limitRecOn_limit _ _ _ _ ho).trans (dite_eq_right_of_eq_false (eq_false h))

private lemma brsShiftSucc_injective : Function.Injective brsShiftSucc := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2

private lemma brsShiftSucc_ne_root0 (σ : BrsNode) : brsShiftSucc σ ≠ brsRoot0 := fun h ↦
  σ.2 (List.cons.inj (congrArg Subtype.val h)).2

private lemma brsPairShift_injective (n : ℕ) : Function.Injective (brsPairShift n) := by
  rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ heq
  cases l₁ with
  | nil => exact absurd rfl h₁
  | cons a₁ t₁ =>
    cases l₂ with
    | nil => exact absurd rfl h₂
    | cons a₂ t₂ =>
      have hval := congrArg Subtype.val heq
      simp only [brsPairShift, List.cons.injEq] at hval
      have ha : a₁ = a₂ := by simpa using congrArg (fun k ↦ (Nat.unpair k).2) hval.1
      exact Subtype.ext (show a₁ :: t₁ = a₂ :: t₂ by rw [ha, hval.2])

private lemma brsAnc_root0 : brsAnc brsRoot0 = ∅ := by
  ext τ
  simp only [mem_brsAnc_iff, Finset.notMem_empty, iff_false, not_and, not_not]
  intro ⟨r, hr⟩
  cases hτ : τ.1 with
  | nil => exact absurd hτ τ.2
  | cons x xs =>
    rw [hτ] at hr; change (x :: xs) ++ r = [0] at hr
    simp only [List.cons_append, List.cons.injEq] at hr
    obtain ⟨rfl, hxs⟩ := hr
    cases xs with | nil => rfl | cons _ _ => simp at hxs

private lemma mem_brsAnc_shiftSucc_iff {τ σ : BrsNode} :
    τ ∈ brsAnc (brsShiftSucc σ) ↔ τ = brsRoot0 ∨ ∃ ρ ∈ brsAnc σ, τ = brsShiftSucc ρ := by
  rw [mem_brsAnc_iff]; constructor
  · rintro ⟨⟨r, hr⟩, hne⟩
    cases hτ : τ.1 with
    | nil => exact absurd hτ τ.2
    | cons x xs =>
      rw [hτ] at hr hne; change (x :: xs) ++ r = 0 :: σ.1 at hr
      simp only [List.cons_append, List.cons.injEq] at hr; obtain ⟨rfl, hxs⟩ := hr
      cases xs with
      | nil => left; exact Subtype.ext hτ
      | cons y ys =>
        exact Or.inr ⟨⟨y :: ys, List.cons_ne_nil y ys⟩,
          mem_brsAnc_iff.mpr ⟨⟨r, hxs⟩, fun heq ↦ hne (congrArg (0 :: ·) heq)⟩, Subtype.ext hτ⟩
  · rintro (rfl | ⟨ρ, hρ, rfl⟩)
    · exact ⟨⟨σ.1, rfl⟩, fun h ↦ σ.2 (List.cons.inj h).2.symm⟩
    · obtain ⟨⟨r, hr⟩, hne⟩ := mem_brsAnc_iff.mp hρ
      exact ⟨⟨r, by change 0 :: (ρ.1 ++ r) = 0 :: σ.1; rw [hr]⟩, fun h ↦ hne (List.cons.inj h).2⟩

private lemma mem_brsAnc_pairShift_iff {n : ℕ} {τ σ : BrsNode} :
    τ ∈ brsAnc (brsPairShift n σ) ↔ ∃ ρ ∈ brsAnc σ, τ = brsPairShift n ρ := by
  cases hσ : σ with
  | mk l hl => cases l with
    | nil => exact absurd rfl hl
    | cons a t =>
      rw [mem_brsAnc_iff]; constructor
      · rintro ⟨⟨r, hr⟩, hne⟩
        cases hτ : τ.1 with
        | nil => exact absurd hτ τ.2
        | cons c s =>
          rw [hτ] at hr hne; change (c :: s) ++ r = Nat.pair n a :: t at hr
          simp only [List.cons_append, List.cons.injEq] at hr; obtain ⟨rfl, hs⟩ := hr
          refine ⟨⟨a :: s, List.cons_ne_nil a s⟩, mem_brsAnc_iff.mpr ⟨⟨r, ?_⟩, ?_⟩, Subtype.ext hτ⟩
          · change (a :: s) ++ r = a :: t; simp [hs]
          · intro heq
            exact hne (by change Nat.pair n a :: s = Nat.pair n a :: t; rw [(List.cons.inj heq).2])
      · rintro ⟨ρ, hρ, rfl⟩
        cases hρ' : ρ with
        | mk lρ hlρ => cases lρ with
          | nil => exact absurd rfl hlρ
          | cons b s =>
            obtain ⟨⟨r, hr⟩, hne⟩ := mem_brsAnc_iff.mp hρ
            rw [hρ'] at hr hne; change (b :: s) ++ r = a :: t at hr
            simp only [List.cons_append, List.cons.injEq] at hr; obtain ⟨rfl, hs⟩ := hr
            refine ⟨⟨r, ?_⟩, ?_⟩
            · change (Nat.pair n b :: s) ++ r = Nat.pair n b :: t; simp [hs]
            · intro heq; exact hne (by change b :: s = b :: t; rw [(List.cons.inj heq).2])

/-- Every `brsTreeOfOrdinal α` is prefix-closed. -/
theorem isPrefixClosed_brsTreeOfOrdinal (α : Ordinal.{0}) :
    IsPrefixClosed (brsTreeOfOrdinal α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [brsTreeOfOrdinal_zero]; intro σ hσ; exact False.elim hσ
  | add_one β ih =>
    rw [brsTreeOfOrdinal_succ_eq]; intro σ hσ τ hτ
    rcases hσ with rfl | ⟨σ', hσ', rfl⟩
    · rw [brsAnc_root0] at hτ; simp at hτ
    · rcases mem_brsAnc_shiftSucc_iff.mp hτ with rfl | ⟨ρ, hρ, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨ρ, ih σ' hσ' ρ hρ, rfl⟩
  | limit o ho ih =>
    by_cases h : o < ω₁
    · rw [brsTreeOfOrdinal_limit_eq ho h]; intro σ hσ τ hτ
      rcases Set.mem_iUnion.mp hσ with ⟨n, σ', hσ', rfl⟩
      rcases mem_brsAnc_pairShift_iff.mp hτ with ⟨ρ, hρ, rfl⟩
      exact Set.mem_iUnion.mpr ⟨n, ρ, ih (brsLimitIdx o n) (brsLimitIdx_lt ho h n) σ' hσ' ρ hρ, rfl⟩
    · rw [brsTreeOfOrdinal_limit_ge ho h]; intro σ hσ; exact False.elim hσ

/-! ### Part 2: General tree-subspace and coordinate-lift lemmas -/

private lemma eq_of_finset_eq_of_stronglyMeasurable {S : Finset BrsNode}
    {f : (BrsNode → Bool) → ℝ} (hf : StronglyMeasurable[brsFinsetMeas S] f)
    {x y : BrsNode → Bool} (hagree : ∀ τ ∈ S, x τ = y τ) : f x = f y := by
  let m : MeasurableSpace (BrsNode → Bool) :=
    { MeasurableSet' := fun A ↦ ∀ u v : BrsNode → Bool, (∀ τ ∈ S, u τ = v τ) → (u ∈ A ↔ v ∈ A)
      measurableSet_empty := fun _ _ _ ↦ Iff.rfl
      measurableSet_compl := fun _ hA u v huv ↦ not_congr (hA u v huv)
      measurableSet_iUnion := fun _ hA u v huv ↦ by
        simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ hA i u v huv }
  have hle : brsFinsetMeas S ≤ m := by
    rw [brsFinsetMeas_def]
    refine iSup₂_le fun τ hτ A hA u v huv ↦ ?_
    rw [brsCoordMeas_def] at hA; rcases hA with ⟨U, _, hU⟩
    rw [← hU]; change u τ ∈ U ↔ v τ ∈ U; rw [huv τ hτ]
  exact ((hf.measurable.mono hle le_rfl (measurableSet_singleton (f x)) x y hagree).mp rfl).symm

private lemma brsTreeSubspace_empty (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    brsTreeSubspace p ∅ = brsConstSubspace p := by
  rw [brsTreeSubspace_def]
  have hsup : (⨆ σ ∈ (∅ : Set BrsNode), brsNodeSubspace p σ) = ⊥ := by simp
  rw [hsup, sup_bot_eq, brsConstSubspace_def]
  exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq

private lemma brsTreeSubspace_iUnion (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Nonempty ι]
    (T : ι → Set BrsNode) :
    brsTreeSubspace p (⋃ i, T i) = Submodule.topologicalClosure (⨆ i, brsTreeSubspace p (T i)) := by
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _
    (iSup_le fun i ↦ brsTreeSubspace_mono (Set.subset_iUnion T i))
    (isClosed_brsTreeSubspace p (⋃ i, T i)))
  rw [brsTreeSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (sup_le ?_ (iSup₂_le fun σ hσ ↦ ?_))
    (Submodule.isClosed_topologicalClosure _)
  · refine le_trans ?_ (Submodule.le_topologicalClosure _)
    refine le_trans ?_ (le_iSup (fun i ↦ brsTreeSubspace p (T i)) (Classical.arbitrary ι))
    rw [brsTreeSubspace_def]; exact le_trans le_sup_left (Submodule.le_topologicalClosure _)
  · rcases Set.mem_iUnion.mp hσ with ⟨i, hi⟩
    exact (brsNodeSubspace_le_brsTreeSubspace p hi).trans
      ((le_iSup (fun j ↦ brsTreeSubspace p (T j)) i).trans (Submodule.le_topologicalClosure _))

private lemma lpMeas_bot_eq_span_const (p : ℝ≥0∞) {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] :
    lpMeas ℝ ℝ (⊥ : MeasurableSpace Ω) p μ =
      Submodule.span ℝ {(memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · intro f hf
    obtain ⟨g, hg_sm, hfg⟩ := (mem_lpMeas_iff_aestronglyMeasurable (m := ⊥)).mp hf
    have hne : Nonempty Ω := by
      by_contra h
      have h0 : μ Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty]
      exact one_ne_zero (measure_univ.symm.trans h0)
    let x₀ : Ω := Classical.arbitrary Ω
    have hconst : ∀ x : Ω, g x = g x₀ := fun x ↦ by
      rcases MeasurableSpace.measurableSet_bot_iff.mp
          (hg_sm.measurable (measurableSet_singleton (g x₀))) with h0 | h1
      · exfalso; have : x₀ ∈ g ⁻¹' {g x₀} := rfl; rw [h0] at this; exact this
      · have : x ∈ g ⁻¹' {g x₀} := by rw [h1]; trivial
        exact this
    have hfeq : f = g x₀ • (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ)) := Lp.ext (by
      filter_upwards [hfg, Lp.coeFn_smul (g x₀) ((memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))),
        (memLp_const (1 : ℝ) (μ := μ) (p := p)).coeFn_toLp] with x h1 h2 h3
      rw [h1, hconst x, h2, Pi.smul_apply, smul_eq_mul, h3, mul_one])
    rw [hfeq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · exact (mem_lpMeas_iff_aestronglyMeasurable (m := ⊥)).mpr
      ⟨fun _ ↦ 1, @stronglyMeasurable_const _ _ ⊥ _ _, (memLp_const (1 : ℝ)).coeFn_toLp⟩

private lemma measurePreserving_projCoord {f : BrsNode → BrsNode} (hf : Function.Injective f) :
    MeasurePreserving (fun (x : BrsNode → Bool) (σ : BrsNode) ↦ x (f σ))
      brsTreeMeasure brsTreeMeasure := by
  refine ⟨measurable_pi_iff.mpr fun σ ↦ measurable_pi_apply (f σ), ?_⟩
  change Measure.map (fun (x : BrsNode → Bool) (σ : BrsNode) ↦ x (f σ)) brsTreeMeasure =
    Measure.infinitePi fun _ : BrsNode ↦ fairBoolMeasure
  refine Measure.eq_infinitePi (fun _ ↦ fairBoolMeasure) fun s t ht ↦ ?_
  classical
  have hm : Measurable (fun (x : BrsNode → Bool) (σ : BrsNode) ↦ x (f σ)) :=
    measurable_pi_iff.mpr fun σ ↦ measurable_pi_apply (f σ)
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ ↦ ht _)]
  let t' : BrsNode → Set Bool := fun τ ↦ if h : ∃ σ, f σ = τ then t h.choose else Set.univ
  have hpre : (fun (x : BrsNode → Bool) (σ : BrsNode) ↦ x (f σ)) ⁻¹' (Set.pi s t) =
      Set.pi (s.image f) t' := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    refine ⟨?_, fun h σ hσ ↦ ?_⟩
    · rintro h τ ⟨σ, hσ, rfl⟩
      have hex : ∃ σ', f σ' = f σ := ⟨σ, rfl⟩
      dsimp only [t']; rw [dite_eq_left_of_eq_true (eq_true hex), hf hex.choose_spec]; exact h σ hσ
    · have hex : ∃ σ', f σ' = f σ := ⟨σ, rfl⟩
      have hτ := h (f σ) ⟨σ, hσ, rfl⟩
      dsimp only [t'] at hτ; rwa [dite_eq_left_of_eq_true (eq_true hex), hf hex.choose_spec] at hτ
  have hmt' : ∀ τ ∈ s.image f, MeasurableSet (t' τ) := fun τ _ ↦ by
    dsimp only [t']; split_ifs <;> [exact ht _; exact MeasurableSet.univ]
  rw [hpre]
  change (Measure.infinitePi fun _ : BrsNode ↦ fairBoolMeasure) (Set.pi (s.image f) t') = _
  rw [Measure.infinitePi_pi _ hmt', Finset.prod_image (fun a _ b _ hab ↦ hf hab)]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  have hex : ∃ σ', f σ' = f σ := ⟨σ, rfl⟩
  dsimp only [t']; rw [dite_eq_left_of_eq_true (eq_true hex), hf hex.choose_spec]

private lemma identDistrib_compMeasurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : Ω' → Ω} (hmp : MeasurePreserving φ ν μ) (f : Lp ℝ p μ) :
    IdentDistrib (f : Ω → ℝ) ((Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ φ hmp f : Lp ℝ p ν) : Ω' → ℝ)
      μ ν := by
  have h1 : IdentDistrib (f : Ω → ℝ) (fun x' ↦ (f : Ω → ℝ) (φ x')) μ ν := by
    refine ⟨(Lp.aestronglyMeasurable f).aemeasurable,
      (Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving, ?_⟩
    have ham : AEMeasurable (f : Ω → ℝ) (ν.map φ) := by
      rw [hmp.map_eq]; exact (Lp.aestronglyMeasurable f).aemeasurable
    calc μ.map (f : Ω → ℝ) = (ν.map φ).map (f : Ω → ℝ) := by rw [hmp.map_eq]
      _ = ν.map (fun x' ↦ (f : Ω → ℝ) (φ x')) :=
          AEMeasurable.map_map_of_aemeasurable ham hmp.measurable.aemeasurable
  exact h1.trans (IdentDistrib.of_ae_eq
    ((Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving) (Lp.coeFn_compMeasurePreserving f hmp).symm)

private lemma isClosed_map_linearIsometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : E →ₗᵢ[ℝ] F) {K : Submodule ℝ E} (hK : IsClosed (K : Set E)) :
    IsClosed (Submodule.map U.toLinearMap K : Set F) := by
  let _ : CompleteSpace K := hK.completeSpace_coe
  let V : K →ₗᵢ[ℝ] F := U.comp K.subtypeₗᵢ
  have heq : (Submodule.map U.toLinearMap K : Set F) = Set.range V := by ext y; simp [V]
  rw [heq]; exact V.isometry.antilipschitzWith.isClosed_range V.isometry.uniformContinuous

private def distributionalIsoOfMap {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : Ω' → Ω} (hmp : MeasurePreserving φ ν μ)
    {B : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p ν)}
    (hmap : Submodule.map (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ φ hmp).toLinearMap B = Y) :
    DistributionalIso p B Y := by
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ φ hmp (p := p)
  let fLin : B →ₗ[ℝ] Y :=
    { toFun := fun b ↦ ⟨U b.1, hmap ▸ ⟨b.1, b.2, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (U.map_add a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (U.map_smul c a.1) }
  exact ⟨LinearEquiv.ofBijective fLin
    ⟨fun a b hab ↦ Subtype.ext (U.injective (congrArg Subtype.val hab)),
     fun ⟨y, hy⟩ ↦ by
       rw [← hmap, Submodule.mem_map] at hy; rcases hy with ⟨b, hb, rfl⟩; exact ⟨⟨b, hb⟩, rfl⟩⟩,
    fun b ↦ identDistrib_compMeasurePreserving hmp b.1⟩

/-! ### Part 3: Base (`0`) and Successor (`β + 1`) distributional embeddings -/

private lemma constSpan_integral (p : ℝ≥0∞) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    ∫ x, ((c • (memLp_const (1 : ℝ) (μ := μ)).toLp (fun _ : Ω ↦ (1 : ℝ)) :
      Lp ℝ p μ) : Ω → ℝ) x ∂μ = c := by
  have hae : (fun x ↦ ((c • (memLp_const (1 : ℝ) (μ := μ)).toLp (fun _ : Ω ↦ (1 : ℝ)) :
      Lp ℝ p μ) : Ω → ℝ) x) =ᵐ[μ] fun _ ↦ c :=
    (Lp.coeFn_smul c _).trans ((memLp_const (1 : ℝ) (μ := μ) (p := p)).coeFn_toLp.mono
      fun x hx ↦ by simp only [Pi.smul_apply, smul_eq_mul, hx, mul_one])
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

private def constSpanLin (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    Submodule.span ℝ {(memLp_const (1 : ℝ) (μ := μ₁) (p := p)).toLp (fun _ : Ω₁ ↦ (1 : ℝ))} →ₗ[ℝ]
    Submodule.span ℝ {(memLp_const (1 : ℝ) (μ := μ₂) (p := p)).toLp (fun _ : Ω₂ ↦ (1 : ℝ))} where
  toFun f :=
    ⟨(∫ x, (f.1 : Ω₁ → ℝ) x ∂μ₁) • (memLp_const (1 : ℝ) (μ := μ₂) (p := p)).toLp
        (fun _ : Ω₂ ↦ (1 : ℝ)),
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
  map_add' f g := Subtype.ext (by
    have h1 := integral_congr_ae (Lp.coeFn_add f.1 g.1); simp only [Pi.add_apply] at h1
    change (∫ x, ((f.1 + g.1 : Lp ℝ p μ₁) : Ω₁ → ℝ) x ∂μ₁) • _ =
      (∫ x, (f.1 : Ω₁ → ℝ) x ∂μ₁) • _ + (∫ x, (g.1 : Ω₁ → ℝ) x ∂μ₁) • _
    rw [h1, integral_add ((Lp.memLp f.1).integrable Fact.out)
      ((Lp.memLp g.1).integrable Fact.out), add_smul])
  map_smul' c f := Subtype.ext (by
    have h1 := integral_congr_ae (Lp.coeFn_smul c f.1); simp only [Pi.smul_apply, smul_eq_mul] at h1
    change (∫ x, ((c • f.1 : Lp ℝ p μ₁) : Ω₁ → ℝ) x ∂μ₁) • _ = c • ((∫ x, (f.1 : Ω₁ → ℝ) x ∂μ₁) • _)
    rw [h1, integral_const_mul, smul_smul])

private def constSpanDistributionalIso (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    DistributionalIso p
      (Submodule.span ℝ {(memLp_const (1 : ℝ) (μ := μ₁) (p := p)).toLp (fun _ : Ω₁ ↦ (1 : ℝ))})
      (Submodule.span ℝ {(memLp_const (1 : ℝ) (μ := μ₂) (p := p)).toLp (fun _ : Ω₂ ↦ (1 : ℝ))}) :=
  let u₁ : Lp ℝ p μ₁ := (memLp_const (1 : ℝ) (μ := μ₁) (p := p)).toLp (fun _ : Ω₁ ↦ (1 : ℝ))
  let u₂ : Lp ℝ p μ₂ := (memLp_const (1 : ℝ) (μ := μ₂) (p := p)).toLp (fun _ : Ω₂ ↦ (1 : ℝ))
  { toLinearEquiv :=
      { toLinearMap := constSpanLin p μ₁ μ₂, invFun := constSpanLin p μ₂ μ₁
        left_inv := fun f ↦ Subtype.ext (by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp f.2
          change (∫ x, ((∫ y, (f.1 : Ω₁ → ℝ) y ∂μ₁) • u₂ : Lp ℝ p μ₂) x ∂μ₂) • u₁ = f.1
          rw [← hc, constSpan_integral p μ₁ c, constSpan_integral p μ₂ c])
        right_inv := fun g ↦ Subtype.ext (by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp g.2
          change (∫ x, ((∫ y, (g.1 : Ω₂ → ℝ) y ∂μ₂) • u₁ : Lp ℝ p μ₁) x ∂μ₁) • u₂ = g.1
          rw [← hc, constSpan_integral p μ₂ c, constSpan_integral p μ₁ c]) }
    identDistrib' := fun f ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp f.2
      have h1ae : (f.1 : Ω₁ → ℝ) =ᵐ[μ₁] fun _ ↦ c := by
        rw [← hc]
        exact (Lp.coeFn_smul c u₁).trans ((memLp_const (1 : ℝ) (μ := μ₁) (p := p)).coeFn_toLp.mono
          fun x hx ↦ by change c * (u₁ : Ω₁ → ℝ) x = c; rw [show (u₁ : Ω₁ →
            ℝ) x = 1 from hx, mul_one])
      have h2ae : ((constSpanLin p μ₁ μ₂ f).1 : Ω₂ → ℝ) =ᵐ[μ₂] fun _ ↦ c := by
        change ((∫ x, (f.1 : Ω₁ → ℝ) x ∂μ₁) • u₂ : Lp ℝ p μ₂) =ᵐ[μ₂] _
        rw [← hc, constSpan_integral p μ₁ c]
        exact (Lp.coeFn_smul c u₂).trans ((memLp_const (1 : ℝ) (μ := μ₂) (p := p)).coeFn_toLp.mono
          fun x hx ↦ by change c * (u₂ : Ω₂ → ℝ) x = c; rw [show (u₂ : Ω₂ →
            ℝ) x = 1 from hx, mul_one])
      exact ((IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable f.1).aemeasurable h1ae).trans
        ⟨measurable_const.aemeasurable, measurable_const.aemeasurable, by simp⟩).trans
          (IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable _).aemeasurable h2ae).symm }

private def piSucc (x : BrsNode → Bool) : (BrsNode → Bool) × Bool :=
  (fun σ ↦ x (brsShiftSucc σ), x brsRoot0)

private lemma measurable_piSucc : Measurable piSucc :=
  (measurable_pi_iff.mpr fun σ ↦ measurable_pi_apply (brsShiftSucc σ)).prodMk
    (measurable_pi_apply brsRoot0)

private lemma measurePreserving_piSucc :
    MeasurePreserving piSucc brsTreeMeasure (brsTreeMeasure.prod fairBoolMeasure) := by
  refine ⟨measurable_piSucc, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_piSucc (hA.prod hB)]
  let φ : (BrsNode → Bool) → (BrsNode → Bool) := fun x σ ↦ x (brsShiftSucc σ)
  let ψ : (BrsNode → Bool) → Bool := fun x ↦ x brsRoot0
  have hmpφ := measurePreserving_projCoord brsShiftSucc_injective
  have hmpψ := measurePreserving_eval_infinitePi (fun _ : BrsNode ↦ fairBoolMeasure) brsRoot0
  have hind : IndepFun φ ψ brsTreeMeasure := by
    rw [IndepFun_iff_Indep]
    have hdisj : Disjoint (Set.range brsShiftSucc) ({brsRoot0} : Set BrsNode) :=
      Set.disjoint_singleton_right.mpr fun ⟨σ, hσ⟩ ↦ brsShiftSucc_ne_root0 σ hσ
    have hφ_le : MeasurableSpace.comap φ MeasurableSpace.pi ≤
        ⨆ σ ∈ Set.range brsShiftSucc, brsCoordMeas σ := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; refine iSup_le fun σ ↦ ?_
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap (fun x : BrsNode → Bool ↦ x (brsShiftSucc σ)) inferInstance ≤ _
      rw [← brsCoordMeas_def (brsShiftSucc σ)]
      exact le_iSup₂_of_le (brsShiftSucc σ) ⟨σ, rfl⟩ le_rfl
    have hψ_le : MeasurableSpace.comap ψ inferInstance ≤
        ⨆ σ ∈ ({brsRoot0} : Set BrsNode), brsCoordMeas σ := by
      rw [← brsCoordMeas_def brsRoot0]
      exact le_iSup₂_of_le brsRoot0 (Set.mem_singleton brsRoot0) le_rfl
    exact indep_of_indep_of_le (indep_iSup_brsCoordMeas_of_disjoint hdisj) hφ_le hψ_le
  have hpre : piSucc ⁻¹' (A ×ˢ B) = φ ⁻¹' A ∩ ψ ⁻¹' B := rfl
  have hR : brsTreeMeasure (ψ ⁻¹' B) = fairBoolMeasure B :=
    hmpψ.measure_preimage hB.nullMeasurableSet
  rw [hpre, hind.measure_inter_preimage_eq_mul A B hA hB,
    hmpφ.measure_preimage hA.nullMeasurableSet, hR]

private def unshiftSucc (x' : BrsNode → Bool) (e : Bool) : BrsNode → Bool
  | ⟨[], h⟩ => False.elim (h rfl)
  | ⟨[0], _⟩ => e
  | ⟨0 :: a :: t, _⟩ => x' ⟨a :: t, List.cons_ne_nil a t⟩
  | ⟨_ :: _, _⟩ => false

private lemma unshiftSucc_shiftSucc (x' : BrsNode → Bool) (e : Bool) (σ : BrsNode) :
    unshiftSucc x' e (brsShiftSucc σ) = x' σ := by
  cases hσ : σ with | mk l hl => cases l with | nil => exact absurd rfl hl | cons _ _ => rfl

private lemma measurable_unshiftSucc (σ : BrsNode) (e : Bool) :
    Measurable[brsAncMeas σ, brsAncMeas (brsShiftSucc σ)] (fun x' ↦ unshiftSucc x' e) := by
  rw [measurable_iff_comap_le, brsAncMeas_def, brsFinsetMeas_def]
  simp only [MeasurableSpace.comap_iSup, iSup₂_le_iff]; intro τ hτ
  rw [brsCoordMeas_def, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  rcases mem_brsAnc_shiftSucc_iff.mp (Finset.mem_coe.mp hτ) with rfl | ⟨ρ, hρ, rfl⟩
  · exact measurable_const
  · change Measurable[brsAncMeas σ] (fun x' ↦ unshiftSucc x' e (brsShiftSucc ρ))
    simp_rw [unshiftSucc_shiftSucc]
    have hle := brsCoordMeas_le_brsFinsetMeas hρ
    rw [brsCoordMeas_def, ← brsAncMeas_def] at hle; exact Measurable.of_comap_le hle

private lemma measurable_proj_shiftSucc (σ : BrsNode) :
    Measurable[brsAncMeas (brsShiftSucc σ), brsAncMeas σ]
      (fun (x : BrsNode → Bool) (τ : BrsNode) ↦ x (brsShiftSucc τ)) := by
  rw [measurable_iff_comap_le, brsAncMeas_def, brsFinsetMeas_def]
  simp only [MeasurableSpace.comap_iSup, iSup₂_le_iff]; intro τ hτ
  rw [brsCoordMeas_def, MeasurableSpace.comap_comp]
  have hle := brsCoordMeas_le_brsFinsetMeas
    (mem_brsAnc_shiftSucc_iff.mpr (Or.inr ⟨τ, Finset.mem_coe.mp hτ, rfl⟩))
  rwa [brsCoordMeas_def, ← brsAncMeas_def] at hle

private lemma piSucc_ae_eq {f g : (BrsNode → Bool) × Bool → ℝ}
    (h : f =ᵐ[brsTreeMeasure.prod fairBoolMeasure] g) :
    (fun x ↦ f (piSucc x)) =ᵐ[brsTreeMeasure] fun x ↦ g (piSucc x) :=
  measurePreserving_piSucc.quasiMeasurePreserving.ae_eq_comp h

private lemma projSucc_ae_eq {f g : (BrsNode → Bool) → ℝ} (h : f =ᵐ[brsTreeMeasure] g) :
    (fun x : BrsNode → Bool ↦ f (fun τ ↦ x (brsShiftSucc τ))) =ᵐ[brsTreeMeasure]
      fun x ↦ g (fun τ ↦ x (brsShiftSucc τ)) :=
  (measurePreserving_projCoord brsShiftSucc_injective).quasiMeasurePreserving.ae_eq_comp h

private lemma coeFn_comp_piSucc {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (brsTreeMeasure.prod fairBoolMeasure)) :
    ∀ᵐ x ∂brsTreeMeasure,
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc measurePreserving_piSucc f :
        (BrsNode → Bool) → ℝ) x = (f : (BrsNode → Bool) × Bool → ℝ) (piSucc x) :=
  (Lp.coeFn_compMeasurePreserving f measurePreserving_piSucc).mono fun _ h ↦ h

private lemma comp_piSucc_disjointSumMap_mem_lpMeas (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : BrsNode)
    {h₀ h₁ : Lp ℝ p brsTreeMeasure}
    (hh₀ : h₀ ∈ lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure)
    (hh₁ : h₁ ∈ lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc measurePreserving_piSucc
      (disjointSumMap p brsTreeMeasure (h₀, h₁)) ∈
      lpMeas ℝ ℝ (brsAncMeas (brsShiftSucc σ)) p brsTreeMeasure := by
  obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := (mem_lpMeas_iff_aestronglyMeasurable (m := brsAncMeas σ)).mp hh₀
  obtain ⟨g₁, hg₁_sm, hg₁_ae⟩ := (mem_lpMeas_iff_aestronglyMeasurable (m := brsAncMeas σ)).mp hh₁
  have hroot_m : Measurable[brsAncMeas (brsShiftSucc σ)] (fun x : BrsNode → Bool ↦ x brsRoot0) := by
    have hle := brsCoordMeas_le_brsFinsetMeas (mem_brsAnc_shiftSucc_iff.mpr (Or.inl rfl) :
      brsRoot0 ∈ brsAnc (brsShiftSucc σ))
    rw [brsCoordMeas_def, ← brsAncMeas_def] at hle; exact Measurable.of_comap_le hle
  let g : (BrsNode → Bool) → ℝ := fun x ↦
    if x brsRoot0 then g₁ (fun τ ↦ x (brsShiftSucc τ)) else g₀ (fun τ ↦ x (brsShiftSucc τ))
  have hg_sm : StronglyMeasurable[brsAncMeas (brsShiftSucc σ)] g :=
    (hg₁_sm.comp_measurable (measurable_proj_shiftSucc σ)).ite
      (hroot_m (measurableSet_singleton true))
        (hg₀_sm.comp_measurable (measurable_proj_shiftSucc σ))
  refine (mem_lpMeas_iff_aestronglyMeasurable (m := brsAncMeas (brsShiftSucc σ))).mpr ⟨g, hg_sm, ?_⟩
  filter_upwards [coeFn_comp_piSucc (disjointSumMap p brsTreeMeasure (h₀, h₁)),
    piSucc_ae_eq (coeFn_disjointSumMap p brsTreeMeasure (h₀, h₁)),
    projSucc_ae_eq hg₀_ae, projSucc_ae_eq hg₁_ae] with x ha hb h0' h1'
  rw [ha, hb]
  cases hx : x brsRoot0 <;> simp only [g, piSucc, hx, ↓reduceIte,
    Bool.false_eq_true] <;> [exact h0'; exact h1']

private lemma comp_piSucc_brsRadMulLI (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : BrsNode)
    (h₀ h₁ : Lp ℝ p brsTreeMeasure) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc measurePreserving_piSucc
      (disjointSumMap p brsTreeMeasure (brsRadMulLI p σ h₀, brsRadMulLI p σ h₁)) =
      brsRadMulLI p (brsShiftSucc σ)
        (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc measurePreserving_piSucc
          (disjointSumMap p brsTreeMeasure (h₀, h₁))) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_comp_piSucc (disjointSumMap p brsTreeMeasure
      (brsRadMulLI p σ h₀, brsRadMulLI p σ h₁)),
    piSucc_ae_eq (coeFn_disjointSumMap p brsTreeMeasure (brsRadMulLI p σ h₀, brsRadMulLI p σ h₁)),
    projSucc_ae_eq (coeFn_brsRadMulLI p σ h₀), projSucc_ae_eq (coeFn_brsRadMulLI p σ h₁),
    coeFn_brsRadMulLI p (brsShiftSucc σ) (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc
      measurePreserving_piSucc (disjointSumMap p brsTreeMeasure (h₀, h₁))),
    coeFn_comp_piSucc (disjointSumMap p brsTreeMeasure (h₀, h₁)),
    piSucc_ae_eq (coeFn_disjointSumMap p brsTreeMeasure (h₀, h₁))]
    with x ha hb hc hd he hf hg
  rw [ha, hb, he, hf, hg]
  have hrad : brsRad σ (fun τ ↦ x (brsShiftSucc τ)) = brsRad (brsShiftSucc σ) x := by
    simp only [brsRad_apply]
  cases hx : x brsRoot0 <;> simp only [piSucc, hx, ↓reduceIte, Bool.false_eq_true]
  · exact hc.trans (by rw [hrad])
  · exact hd.trans (by rw [hrad])

private lemma decompose_lpMeas_shiftSucc (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : BrsNode)
    {H : Lp ℝ p brsTreeMeasure}
    (hH : H ∈ lpMeas ℝ ℝ (brsAncMeas (brsShiftSucc σ)) p brsTreeMeasure) :
    ∃ h₀ ∈ lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure,
      ∃ h₁ ∈ lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure,
        H = Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc measurePreserving_piSucc
          (disjointSumMap p brsTreeMeasure (h₀, h₁)) := by
  obtain ⟨H_mk, hH_sm, hH_ae⟩ :=
    (mem_lpMeas_iff_aestronglyMeasurable (m := brsAncMeas (brsShiftSucc σ))).mp hH
  let F : ((BrsNode → Bool) × Bool) → ℝ := fun z ↦ H_mk (unshiftSucc z.1 z.2)
  have hH_sm' : StronglyMeasurable[brsFinsetMeas (brsAnc (brsShiftSucc σ))] H_mk := by
    rwa [← brsAncMeas_def]
  have hF_comp : F ∘ piSucc = H_mk := funext fun x ↦
    eq_of_finset_eq_of_stronglyMeasurable hH_sm' fun τ hτ ↦ by
      rcases mem_brsAnc_shiftSucc_iff.mp hτ with rfl | ⟨ρ, _, rfl⟩
      · rfl
      · exact unshiftSucc_shiftSucc _ _ ρ
  have hF_meas : Measurable F := (hH_sm.measurable.mono (brsAncMeas_le _) le_rfl).comp
    (measurable_pi_iff.mpr fun ⟨l, hl⟩ ↦ by
      cases l with
      | nil => exact absurd rfl hl
      | cons a t => cases a with
        | succ _ => exact measurable_const
        | zero =>
          cases t with
          | nil => exact measurable_snd
          | cons _ _ => exact (measurable_pi_apply _).comp measurable_fst)
  have hF_mem : MemLp F p (brsTreeMeasure.prod fairBoolMeasure) := memLp_iff.mpr (by
    rw [← measurePreserving_piSucc.map_eq,
      eLpNorm_map_measure hF_meas.aestronglyMeasurable measurable_piSucc.aemeasurable, hF_comp]
    exact ((Lp.memLp H).ae_eq hH_ae).eLpNorm_lt_top)
  let FLp := hF_mem.toLp F
  let h₀ := disjointSumSlice p brsTreeMeasure false FLp
  let h₁ := disjointSumSlice p brsTreeMeasure true FLp
  have hh_mem : ∀ e : Bool, disjointSumSlice p brsTreeMeasure e FLp ∈
      lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure := fun e ↦ by
    refine (mem_lpMeas_iff_aestronglyMeasurable (m := brsAncMeas σ)).mpr
      ⟨fun x' ↦ H_mk (unshiftSucc x' e), hH_sm.comp_measurable (measurable_unshiftSucc σ e), ?_⟩
    have h2 : ∀ᵐ x' ∂brsTreeMeasure, (FLp : (BrsNode → Bool) × Bool → ℝ) (x', e) =
        F (x', e) := (Measure.ae_ae_of_ae_prod hF_mem.coeFn_toLp).mono fun x' hx' ↦ by
      by_contra hne
      have h0 : fairBoolMeasure {e} = 0 := le_antisymm ((measure_mono
        (Set.singleton_subset_iff.mpr hne :
          {e} ⊆ {b : Bool | ¬ (FLp : (BrsNode → Bool) × Bool → ℝ) (x', b) = F (x', b)})).trans
        (le_of_eq (ae_iff.mp hx'))) zero_le
      rw [fairBoolMeasure_singleton] at h0; exact absurd h0 (by norm_num)
    exact (coeFn_disjointSumSlice p brsTreeMeasure e FLp).trans h2
  refine ⟨h₀, hh_mem false, h₁, hh_mem true, Lp.ext ?_⟩
  have hslice_ae := piSucc_ae_eq (EventuallyEq.of_eq (congrArg
    (fun u : Lp ℝ p (brsTreeMeasure.prod fairBoolMeasure) ↦ (u : (BrsNode → Bool) × Bool → ℝ))
    (disjointSumMap_slices p brsTreeMeasure FLp)))
  filter_upwards [hH_ae, coeFn_comp_piSucc (disjointSumMap p brsTreeMeasure (h₀, h₁)),
    hslice_ae, piSucc_ae_eq hF_mem.coeFn_toLp] with x ha hb hc hd
  rw [ha, hb, hc, hd]; exact (congrFun hF_comp x).symm

private lemma comp_piSucc_const_slice (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Bool) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc measurePreserving_piSucc
      (disjointSumMap p brsTreeMeasure (if e then 0 else brsConstOneLp p,
        if e then brsConstOneLp p else 0)) =
      (1 / 2 : ℝ) • (brsConstOneLp p + (if e then (1 : ℝ) else -1) •
        brsRadMulLI p brsRoot0 (brsConstOneLp p)) := by
  refine Lp.ext ?_
  let bPair := (if e then (0 : Lp ℝ p brsTreeMeasure) else brsConstOneLp p,
    if e then brsConstOneLp p else (0 : Lp ℝ p brsTreeMeasure))
  filter_upwards [coeFn_comp_piSucc (disjointSumMap p brsTreeMeasure bPair),
    piSucc_ae_eq (coeFn_disjointSumMap p brsTreeMeasure bPair),
    projSucc_ae_eq (coeFn_brsConstOneLp p), projSucc_ae_eq (Lp.coeFn_zero ℝ p brsTreeMeasure),
    Lp.coeFn_smul (1 / 2 : ℝ) (brsConstOneLp p + (if e then (1 : ℝ) else -1) •
      brsRadMulLI p brsRoot0 (brsConstOneLp p)), Lp.coeFn_add (brsConstOneLp p)
      ((if e then (1 : ℝ) else -1) • brsRadMulLI p brsRoot0 (brsConstOneLp p)),
    Lp.coeFn_smul (if e then (1 : ℝ) else -1) (brsRadMulLI p brsRoot0 (brsConstOneLp p)),
    coeFn_brsRadMulLI p brsRoot0 (brsConstOneLp p), coeFn_brsConstOneLp p]
    with x ha hb hc hd he hf hg hh hi
  rw [ha, hb, he, Pi.smul_apply, smul_eq_mul, hf, Pi.add_apply, hg, Pi.smul_apply, smul_eq_mul, hh,
    hi, one_mul]
  cases e <;> simp only [bPair, piSucc, ↓reduceIte, Bool.false_eq_true] <;>
    cases hx : x brsRoot0 <;> simp only [hx, ↓reduceIte, Bool.false_eq_true, brsRad_apply] <;>
    first | exact hc.trans (by norm_num) | exact hd.trans (by norm_num)

private lemma succTree_fwd_slice (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Set BrsNode) (e : Bool) :
    brsTreeSubspace p T ≤
      (brsTreeSubspace p (insert brsRoot0 (brsShiftSucc '' T))).comap
        ((Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc
          measurePreserving_piSucc (p := p)).toContinuousLinearMap.comp
          ((disjointSumMap p brsTreeMeasure).comp
            (if e then ContinuousLinearMap.inr ℝ (Lp ℝ p brsTreeMeasure) (Lp ℝ p brsTreeMeasure)
              else ContinuousLinearMap.inl ℝ (Lp ℝ p brsTreeMeasure)
                (Lp ℝ p brsTreeMeasure)))).toLinearMap := by
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc measurePreserving_piSucc (p := p)
  let Y := brsTreeSubspace p (insert brsRoot0 (brsShiftSucc '' T))
  let injE : Lp ℝ p brsTreeMeasure →L[ℝ] Lp ℝ p brsTreeMeasure × Lp ℝ p brsTreeMeasure :=
    if e then ContinuousLinearMap.inr ℝ _ _ else ContinuousLinearMap.inl ℝ _ _
  let Le : Lp ℝ p brsTreeMeasure →L[ℝ] Lp ℝ p brsTreeMeasure :=
    U.toContinuousLinearMap.comp ((disjointSumMap p brsTreeMeasure).comp injE)
  change brsTreeSubspace p T ≤ Y.comap Le.toLinearMap
  have hrad0_mem : brsRadMulLI p brsRoot0 (brsConstOneLp p) ∈ Y := by
    refine brsNodeSubspace_le_brsTreeSubspace p (Set.mem_insert _ _)
      ((mem_brsNodeSubspace_iff p).mpr ⟨brsConstOneLp p, ?_, rfl⟩)
    rw [brsAncMeas_def, brsAnc_root0, brsFinsetMeas_def]
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, lpMeas_bot_eq_span_const,
      ← brsConstOneLp_def]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [brsTreeSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (sup_le ?_ (iSup₂_le fun σ hσ ↦ ?_))
    ((isClosed_brsTreeSubspace p _).preimage Le.continuous)
  · rw [brsConstSubspace_def, Submodule.span_singleton_le_iff_mem]
    have hLe : Le (brsConstOneLp p) = U (disjointSumMap p brsTreeMeasure
        (if e then 0 else brsConstOneLp p, if e then brsConstOneLp p else 0)) := by cases e <;> rfl
    change Le (brsConstOneLp p) ∈ Y; rw [hLe, comp_piSucc_const_slice p e]
    exact Y.smul_mem _ (Y.add_mem (brsConstOneLp_mem_brsTreeSubspace p _) (Y.smul_mem _ hrad0_mem))
  · rw [brsNodeSubspace_def]; rintro _ ⟨h, hh, rfl⟩
    have h0_mem : (0 : Lp ℝ p brsTreeMeasure) ∈ lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure :=
      Submodule.zero_mem _
    have hLe : Le (brsRadMulLI p σ h) = U (disjointSumMap p brsTreeMeasure
        (brsRadMulLI p σ (if e then 0 else h), brsRadMulLI p σ (if e then h else 0))) := by
      cases e <;> simp [Le, injE]
    have hmem : (if e then (0 : Lp ℝ p brsTreeMeasure) else h) ∈
        lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure := by cases e <;> assumption
    have hmem' : (if e then h else (0 : Lp ℝ p brsTreeMeasure)) ∈
        lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure := by cases e <;> assumption
    change Le (brsRadMulLI p σ h) ∈ Y; rw [hLe, comp_piSucc_brsRadMulLI]
    exact brsNodeSubspace_le_brsTreeSubspace p (T := insert brsRoot0 (brsShiftSucc '' T))
      (Set.mem_insert_of_mem _ ⟨σ, hσ, rfl⟩)
      ((mem_brsNodeSubspace_iff p).mpr
        ⟨_, comp_piSucc_disjointSumMap_mem_lpMeas p σ hmem hmem', rfl⟩)

private lemma succTree_fwd (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Set BrsNode) :
    Submodule.map (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc
      measurePreserving_piSucc (p := p)).toLinearMap
      (disjointSum p brsTreeMeasure (brsTreeSubspace p T)) ≤
      brsTreeSubspace p (insert brsRoot0 (brsShiftSucc '' T)) := by
  let Y := brsTreeSubspace p (insert brsRoot0 (brsShiftSucc '' T))
  rintro _ ⟨x, hx, rfl⟩
  rcases (mem_disjointSum_iff p brsTreeMeasure _).mp hx with ⟨b₀, hb₀, b₁, hb₁, rfl⟩
  have hsplit : disjointSumMap p brsTreeMeasure (b₀, b₁) =
      disjointSumMap p brsTreeMeasure (b₀, 0) + disjointSumMap p brsTreeMeasure (0, b₁) := by
    rw [← map_add]; congr 1; ext <;> simp
  rw [hsplit, map_add]
  exact Y.add_mem (by simpa using succTree_fwd_slice p T false hb₀)
    (by simpa using succTree_fwd_slice p T true hb₁)

private lemma succTree_bwd (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Set BrsNode) :
    brsTreeSubspace p (insert brsRoot0 (brsShiftSucc '' T)) ≤
      Submodule.map (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc
        measurePreserving_piSucc (p := p)).toLinearMap
        (disjointSum p brsTreeMeasure (brsTreeSubspace p T)) := by
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ piSucc measurePreserving_piSucc (p := p)
  let B := brsTreeSubspace p T
  have hM_cl : IsClosed (Submodule.map U.toLinearMap (disjointSum p brsTreeMeasure B) :
      Set (Lp ℝ p brsTreeMeasure)) := isClosed_map_linearIsometry U
    (isClosed_disjointSum p brsTreeMeasure (isClosed_brsTreeSubspace p T))
  rw [brsTreeSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (sup_le ?_ (iSup₂_le fun σ hσ ↦ ?_)) hM_cl
  · rw [brsConstSubspace_def, Submodule.span_singleton_le_iff_mem]
    refine ⟨disjointSumMap p brsTreeMeasure (brsConstOneLp p, brsConstOneLp p),
      disjointSumMap_mem_disjointSum p brsTreeMeasure
        (brsConstOneLp_mem_brsTreeSubspace p T) (brsConstOneLp_mem_brsTreeSubspace p T), ?_⟩
    rw [brsConstOneLp_def, disjointSumMap_const_one]; refine Lp.ext ?_
    filter_upwards [coeFn_comp_piSucc ((memLp_const (1 : ℝ)
        (μ := brsTreeMeasure.prod fairBoolMeasure) (p := p)).toLp
        (fun _ : (BrsNode → Bool) × Bool ↦ (1 : ℝ))),
      piSucc_ae_eq
        ((memLp_const (1 : ℝ) (μ := brsTreeMeasure.prod fairBoolMeasure) (p := p)).coeFn_toLp),
      (memLp_const (1 : ℝ) (μ := brsTreeMeasure) (p := p)).coeFn_toLp] with x ha hb hc
    exact ha.trans (hb.trans hc.symm)
  · rcases hσ with rfl | ⟨σ', hσ', rfl⟩
    · rw [brsNodeSubspace_def]; rintro _ ⟨h, hh, rfl⟩
      rw [brsAncMeas_def, brsAnc_root0, brsFinsetMeas_def] at hh
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, lpMeas_bot_eq_span_const] at hh
      change h ∈ Submodule.span ℝ
        {(memLp_const (1 : ℝ)).toLp (fun _ : BrsNode → Bool ↦ (1 : ℝ))} at hh
      rw [Submodule.mem_span_singleton, ← brsConstOneLp_def] at hh; rcases hh with ⟨c, rfl⟩
      have h1mem := brsConstOneLp_mem_brsTreeSubspace p T
      refine ⟨disjointSumMap p brsTreeMeasure ((-c) • brsConstOneLp p, c • brsConstOneLp p),
        disjointSumMap_mem_disjointSum p brsTreeMeasure (B.smul_mem (-c) h1mem)
          (B.smul_mem c h1mem), Lp.ext ?_⟩
      filter_upwards [coeFn_comp_piSucc (disjointSumMap p brsTreeMeasure
          ((-c) • brsConstOneLp p, c • brsConstOneLp p)),
        piSucc_ae_eq
          (coeFn_disjointSumMap p brsTreeMeasure ((-c) • brsConstOneLp p, c • brsConstOneLp p)),
        projSucc_ae_eq (Lp.coeFn_smul (-c) (brsConstOneLp p)),
        projSucc_ae_eq (Lp.coeFn_smul c (brsConstOneLp p)),
        projSucc_ae_eq (coeFn_brsConstOneLp p), coeFn_brsRadMulLI p brsRoot0 (c • brsConstOneLp p),
        Lp.coeFn_smul c (brsConstOneLp p), coeFn_brsConstOneLp p] with x ha hb hc' hd h1 he hf hg
      change U (disjointSumMap p brsTreeMeasure ((-c) • brsConstOneLp p, c • brsConstOneLp p)) x =
        (brsRadMulLI p brsRoot0 (c • brsConstOneLp p) : (BrsNode → Bool) → ℝ) x
      rw [ha, hb, he, hf, Pi.smul_apply, smul_eq_mul, hg, mul_one]
      dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hc' hd h1
      simp only [piSucc]; rw [hc', hd, h1, mul_one, mul_one, brsRad_apply]
      by_cases hx : x brsRoot0 = true <;> simp [hx]
    · rw [brsNodeSubspace_def]; rintro _ ⟨H, hH, rfl⟩
      obtain ⟨h₀, hh₀, h₁, hh₁, hH_eq⟩ := decompose_lpMeas_shiftSucc p σ' hH
      have hb₀ := brsNodeSubspace_le_brsTreeSubspace p hσ' ((mem_brsNodeSubspace_iff p).mpr
        ⟨h₀, hh₀, rfl⟩)
      have hb₁ := brsNodeSubspace_le_brsTreeSubspace p hσ' ((mem_brsNodeSubspace_iff p).mpr
        ⟨h₁, hh₁, rfl⟩)
      refine ⟨disjointSumMap p brsTreeMeasure (brsRadMulLI p σ' h₀, brsRadMulLI p σ' h₁),
        disjointSumMap_mem_disjointSum p brsTreeMeasure hb₀ hb₁, ?_⟩
      change U (disjointSumMap p brsTreeMeasure (brsRadMulLI p σ' h₀, brsRadMulLI p σ' h₁)) =
        brsRadMulLI p (brsShiftSucc σ') H
      rw [comp_piSucc_brsRadMulLI, ← hH_eq]

private def succTreeDistributionalIso (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Set BrsNode) :
    DistributionalIso p (disjointSum p brsTreeMeasure (brsTreeSubspace p T))
      (brsTreeSubspace p (insert brsRoot0 (brsShiftSucc '' T))) :=
  distributionalIsoOfMap measurePreserving_piSucc
    (le_antisymm (succTree_fwd p T) (succTree_bwd p T))

/-! ### Part 4: Limit (`o < ω₁`) distributional embedding and transfinite induction -/

private def brsPairEquiv : ℕ × BrsNode ≃ BrsNode where
  toFun p := brsPairShift p.1 p.2
  invFun
    | ⟨[], h⟩ => False.elim (h rfl)
    | ⟨c :: t, _⟩ => ((Nat.unpair c).1, ⟨(Nat.unpair c).2 :: t, List.cons_ne_nil _ t⟩)
  left_inv := by
    rintro ⟨n, ⟨l, hl⟩⟩; cases l with | nil => exact absurd rfl hl | cons _ _ => simp [brsPairShift]
  right_inv := by
    rintro ⟨l, hl⟩; cases l with
    | nil => exact absurd rfl hl
    | cons _ _ => exact Subtype.ext (by simp [brsPairShift])

private def piBlock (n : ℕ) (x : BrsNode → Bool) : BrsNode → Bool :=
  fun σ ↦ x (brsPairShift n σ)

private lemma measurePreserving_piBlock (n : ℕ) :
    MeasurePreserving (piBlock n) brsTreeMeasure brsTreeMeasure :=
  measurePreserving_projCoord (brsPairShift_injective n)

private lemma iIndep_piBlock :
    ProbabilityTheory.iIndep (fun n ↦ MeasurableSpace.comap (piBlock n) MeasurableSpace.pi)
      brsTreeMeasure := by
  let e1 : (ℕ × BrsNode → Bool) ≃ᵐ (BrsNode → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) brsPairEquiv
  let e2 : (ℕ × BrsNode → Bool) ≃ᵐ (ℕ → BrsNode → Bool) := MeasurableEquiv.curry ℕ BrsNode Bool
  let Φ : (BrsNode → Bool) ≃ᵐ (ℕ → BrsNode → Bool) := e1.symm.trans e2
  have h1 : MeasurePreserving e1
      (Measure.infinitePi (fun _ : ℕ × BrsNode ↦ fairBoolMeasure)) brsTreeMeasure :=
    ⟨e1.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : BrsNode ↦ fairBoolMeasure)
      brsPairEquiv⟩
  have h2 : MeasurePreserving e2
      (Measure.infinitePi (fun _ : ℕ × BrsNode ↦ fairBoolMeasure))
      (Measure.infinitePi (fun _ : ℕ ↦ brsTreeMeasure)) :=
    ⟨e2.measurable, Measure.infinitePi_map_curry (fun _ _ ↦ fairBoolMeasure)⟩
  have hΦ : MeasurePreserving Φ brsTreeMeasure
      (Measure.infinitePi (fun _ : ℕ ↦ brsTreeMeasure)) := h2.comp (h1.symm e1)
  have hind := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ brsTreeMeasure)
    (X := fun _ (v : BrsNode → Bool) ↦ v) (fun _ ↦ measurable_id)).iIndep
  rw [ProbabilityTheory.iIndep_iff] at hind ⊢
  intro s A hA
  choose B hBm hBeq using fun n (hn : n ∈ s) ↦ hA n hn
  let B' : ℕ → Set (BrsNode → Bool) := fun n ↦ if h : n ∈ s then B n h else Set.univ
  have hB'_eq : ∀ (n : ℕ) (hn : n ∈ s), B' n = B n hn := fun n hn ↦ by dsimp [B']; split_ifs; rfl
  have hB'_m : ∀ n ∈ s, MeasurableSet (B' n) := fun n hn ↦ hB'_eq n hn ▸ hBm n hn
  have hpre_n : ∀ n ∈ s, A n = Φ ⁻¹' ((fun v : ℕ → BrsNode → Bool ↦ v n) ⁻¹' B' n) :=
    fun n hn ↦ by
      ext x; change x ∈ A n ↔ piBlock n x ∈ B' n
      rw [hB'_eq n hn, ← Set.mem_preimage, hBeq n hn]
  have hpre1 : (⋂ n ∈ s, A n) =
      Φ ⁻¹' (⋂ n ∈ s, (fun v : ℕ → BrsNode → Bool ↦ v n) ⁻¹' B' n) := by
    ext x; simp only [Set.mem_iInter, Set.mem_preimage]
    exact forall₂_congr fun n hn ↦ by
      change x ∈ A n ↔ piBlock n x ∈ B' n; rw [hB'_eq n hn, ← Set.mem_preimage, hBeq n hn]
  have hm_fun : ∀ n ∈ s, MeasurableSet[MeasurableSpace.comap (fun v : ℕ → BrsNode → Bool ↦ v n)
      MeasurableSpace.pi] ((fun v : ℕ → BrsNode → Bool ↦ v n) ⁻¹' B' n) :=
    fun n hn ↦ ⟨B' n, hB'_m n hn, rfl⟩
  have hm_inter : MeasurableSet (⋂ n ∈ s, (fun v : ℕ → BrsNode → Bool ↦ v n) ⁻¹' B' n) :=
    MeasurableSet.biInter s.countable_toSet fun n hn ↦ (measurable_pi_apply n) (hB'_m n hn)
  rw [hpre1, hΦ.measure_preimage hm_inter.nullMeasurableSet, hind s hm_fun]
  refine Finset.prod_congr rfl fun n hn ↦ ?_
  rw [hpre_n n hn, hΦ.measure_preimage ((measurable_pi_apply n) (hB'_m n hn)).nullMeasurableSet]

private def unshiftPair (n : ℕ) (x' : BrsNode → Bool) : BrsNode → Bool
  | ⟨[], h⟩ => False.elim (h rfl)
  | ⟨c :: t, _⟩ =>
    if (Nat.unpair c).1 = n then x' ⟨(Nat.unpair c).2 :: t, List.cons_ne_nil _ t⟩ else false

private lemma unshiftPair_pairShift (n : ℕ) (x' : BrsNode → Bool) (σ : BrsNode) :
    unshiftPair n x' (brsPairShift n σ) = x' σ := by
  cases hσ : σ with
  | mk l hl =>
    cases l with | nil => exact absurd rfl hl | cons _ _ => simp [unshiftPair, brsPairShift]

private lemma measurable_unshiftPair (n : ℕ) (σ : BrsNode) :
    Measurable[brsAncMeas σ, brsAncMeas (brsPairShift n σ)] (unshiftPair n) := by
  rw [measurable_iff_comap_le, brsAncMeas_def, brsFinsetMeas_def]
  simp only [MeasurableSpace.comap_iSup, iSup₂_le_iff]; intro τ hτ
  rw [brsCoordMeas_def, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  rcases mem_brsAnc_pairShift_iff.mp (Finset.mem_coe.mp hτ) with ⟨ρ, hρ, rfl⟩
  change Measurable[brsAncMeas σ] (fun x' ↦ unshiftPair n x' (brsPairShift n ρ))
  simp_rw [unshiftPair_pairShift]
  have hle := brsCoordMeas_le_brsFinsetMeas hρ
  rw [brsCoordMeas_def, ← brsAncMeas_def] at hle; exact Measurable.of_comap_le hle

private lemma measurable_piBlock_anc (n : ℕ) (σ : BrsNode) :
    Measurable[brsAncMeas (brsPairShift n σ), brsAncMeas σ] (piBlock n) := by
  rw [measurable_iff_comap_le, brsAncMeas_def, brsFinsetMeas_def]
  simp only [MeasurableSpace.comap_iSup, iSup₂_le_iff]; intro τ hτ
  rw [brsCoordMeas_def, MeasurableSpace.comap_comp]
  have hle := brsCoordMeas_le_brsFinsetMeas (S := brsAnc (brsPairShift n σ))
    (mem_brsAnc_pairShift_iff.mpr ⟨τ, Finset.mem_coe.mp hτ, rfl⟩)
  rwa [brsCoordMeas_def, ← brsAncMeas_def] at hle

private lemma piBlock_ae_eq (n : ℕ) {f g : (BrsNode → Bool) → ℝ} (h : f =ᵐ[brsTreeMeasure] g) :
    (fun x ↦ f (piBlock n x)) =ᵐ[brsTreeMeasure] fun x ↦ g (piBlock n x) :=
  (measurePreserving_piBlock n).quasiMeasurePreserving.ae_eq_comp h

private lemma coeFn_comp_piBlock {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (f : Lp ℝ p brsTreeMeasure) :
    ∀ᵐ x ∂brsTreeMeasure,
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (piBlock n) (measurePreserving_piBlock n) f :
        (BrsNode → Bool) → ℝ) x = (f : (BrsNode → Bool) → ℝ) (piBlock n x) :=
  (Lp.coeFn_compMeasurePreserving f (measurePreserving_piBlock n)).mono fun _ h ↦ h

private lemma comp_piBlock_brsRadMulLI (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (σ : BrsNode)
    (h : Lp ℝ p brsTreeMeasure) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (piBlock n) (measurePreserving_piBlock n)
      (brsRadMulLI p σ h) =
      brsRadMulLI p (brsPairShift n σ)
        (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (piBlock n) (measurePreserving_piBlock n) h) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_comp_piBlock n (brsRadMulLI p σ h),
    piBlock_ae_eq n (coeFn_brsRadMulLI p σ h),
    coeFn_brsRadMulLI p (brsPairShift n σ) (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (piBlock n)
      (measurePreserving_piBlock n) h), coeFn_comp_piBlock n h] with x ha hb hc hd
  rw [ha, hb, hc, hd]
  simp only [brsRad_apply, piBlock]; by_cases hx : x (brsPairShift n σ) = true <;> simp [hx]

private lemma decompose_lpMeas_pairShift (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (σ : BrsNode)
    {H : Lp ℝ p brsTreeMeasure}
    (hH : H ∈ lpMeas ℝ ℝ (brsAncMeas (brsPairShift n σ)) p brsTreeMeasure) :
    ∃ h ∈ lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure,
      H = Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (piBlock n) (measurePreserving_piBlock n) h := by
  obtain ⟨H_mk, hH_sm, hH_ae⟩ :=
    (mem_lpMeas_iff_aestronglyMeasurable (m := brsAncMeas (brsPairShift n σ))).mp hH
  let F : (BrsNode → Bool) → ℝ := fun x' ↦ H_mk (unshiftPair n x')
  have hH_sm' : StronglyMeasurable[brsFinsetMeas (brsAnc (brsPairShift n σ))] H_mk := by
    rwa [← brsAncMeas_def]
  have hF_comp : F ∘ piBlock n = H_mk := funext fun x ↦
    eq_of_finset_eq_of_stronglyMeasurable hH_sm' fun τ hτ ↦ by
      rcases mem_brsAnc_pairShift_iff.mp hτ with ⟨ρ, _, rfl⟩; exact unshiftPair_pairShift n _ ρ
  have hF_meas : Measurable F := (hH_sm.measurable.mono (brsAncMeas_le _) le_rfl).comp
    (measurable_pi_iff.mpr fun ⟨l, hl⟩ ↦ by
      cases l with
      | nil => exact absurd rfl hl
      | cons c _ =>
        by_cases hc : (Nat.unpair c).1 = n <;> simp only [unshiftPair, hc, ↓reduceIte]
        · exact measurable_pi_apply _
        · exact measurable_const)
  have hF_mem : MemLp F p brsTreeMeasure := memLp_iff.mpr (by
    rw [← (measurePreserving_piBlock n).map_eq,
      eLpNorm_map_measure hF_meas.aestronglyMeasurable
        (measurePreserving_piBlock n).measurable.aemeasurable, hF_comp]
    exact ((Lp.memLp H).ae_eq hH_ae).eLpNorm_lt_top)
  let h := hF_mem.toLp F
  refine ⟨h, (mem_lpMeas_iff_aestronglyMeasurable (m := brsAncMeas σ)).mpr
      ⟨F, hH_sm.comp_measurable (measurable_unshiftPair n σ), hF_mem.coeFn_toLp⟩, Lp.ext ?_⟩
  filter_upwards [hH_ae, coeFn_comp_piBlock n h, piBlock_ae_eq n hF_mem.coeFn_toLp] with x ha hb hc
  rw [ha, hb, hc]; exact (congrFun hF_comp x).symm

private def pairShiftTreeDistributionalIso (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (T : Set BrsNode) :
    DistributionalIso p (brsTreeSubspace p T) (brsTreeSubspace p (brsPairShift n '' T)) := by
  let V := Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (piBlock n) (measurePreserving_piBlock n) (p := p)
  have hV1 : V (brsConstOneLp p) = brsConstOneLp p := Lp.ext (by
    filter_upwards [Lp.coeFn_compMeasurePreserving (brsConstOneLp p) (measurePreserving_piBlock n),
      piBlock_ae_eq n (coeFn_brsConstOneLp p), coeFn_brsConstOneLp p] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm))
  have hmap : Submodule.map V.toLinearMap (brsTreeSubspace p T) =
      brsTreeSubspace p (brsPairShift n '' T) := by
    refine le_antisymm ?_ ?_
    · have hle : brsTreeSubspace p T ≤
          (brsTreeSubspace p (brsPairShift n '' T)).comap V.toLinearMap := by
        rw [brsTreeSubspace_def]
        refine Submodule.topologicalClosure_minimal _ (sup_le ?_ (iSup₂_le fun σ hσ ↦ ?_))
          ((isClosed_brsTreeSubspace p _).preimage V.continuous)
        · rw [brsConstSubspace_def, Submodule.span_singleton_le_iff_mem]
          change V (brsConstOneLp p) ∈ brsTreeSubspace p (brsPairShift n '' T)
          rw [hV1]; exact brsConstOneLp_mem_brsTreeSubspace p _
        · rw [brsNodeSubspace_def]; rintro _ ⟨h, hh, rfl⟩
          change V (brsRadMulLI p σ h) ∈ brsTreeSubspace p (brsPairShift n '' T)
          rw [comp_piBlock_brsRadMulLI]
          obtain ⟨g, hg_sm, hfg⟩ := (mem_lpMeas_iff_aestronglyMeasurable (m := brsAncMeas σ)).mp hh
          have hVh : V h ∈ lpMeas ℝ ℝ (brsAncMeas (brsPairShift n σ)) p brsTreeMeasure :=
            (mem_lpMeas_iff_aestronglyMeasurable (m := brsAncMeas (brsPairShift n σ))).mpr
              ⟨g ∘ piBlock n, hg_sm.comp_measurable (measurable_piBlock_anc n σ),
                (Lp.coeFn_compMeasurePreserving h (measurePreserving_piBlock n)).trans
                  (piBlock_ae_eq n hfg)⟩
          exact brsNodeSubspace_le_brsTreeSubspace p (T := brsPairShift n '' T) ⟨σ, hσ, rfl⟩
            ((mem_brsNodeSubspace_iff p).mpr ⟨V h, hVh, rfl⟩)
      rintro _ ⟨x, hx, rfl⟩; exact hle hx
    · have hM_cl : IsClosed (Submodule.map V.toLinearMap (brsTreeSubspace p T) :
          Set (Lp ℝ p brsTreeMeasure)) :=
            isClosed_map_linearIsometry V (isClosed_brsTreeSubspace p T)
      rw [brsTreeSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (sup_le ?_ (iSup₂_le fun τ hτ ↦ ?_)) hM_cl
      · rw [brsConstSubspace_def, Submodule.span_singleton_le_iff_mem]
        exact ⟨brsConstOneLp p, brsConstOneLp_mem_brsTreeSubspace p T, hV1⟩
      · rcases hτ with ⟨σ, hσ, rfl⟩; rw [brsNodeSubspace_def]; rintro _ ⟨H, hH, rfl⟩
        obtain ⟨h, hh, hEq⟩ := decompose_lpMeas_pairShift p n σ hH
        refine ⟨brsRadMulLI p σ h,
          brsNodeSubspace_le_brsTreeSubspace p hσ ((mem_brsNodeSubspace_iff p).mpr ⟨h, hh, rfl⟩),
            ?_⟩
        change V (brsRadMulLI p σ h) = brsRadMulLI p (brsPairShift n σ) H
        rw [comp_piBlock_brsRadMulLI, ← hEq]
  exact distributionalIsoOfMap (measurePreserving_piBlock n) hmap

/-- Every Bourgain–Rosenthal–Schechtman space `R_α^p` (`α < ω₁`) is distributionally isomorphic
to the tree subspace `brsTreeSubspace p (brsTreeOfOrdinal α)` in `Lp ℝ p brsTreeMeasure`. -/
theorem nonempty_distributionalIso_brsTreeSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α : Ordinal.{0}) (hα : α < ω₁) :
    Nonempty (DistributionalIso p (brsSubmodule p α) (brsTreeSubspace p (brsTreeOfOrdinal α))) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [brsTreeOfOrdinal_zero, brsTreeSubspace_empty, brsConstSubspace_def, brsConstOneLp_def]
    exact ⟨(brsSubmoduleZeroIso p).trans
      (constSpanDistributionalIso p fairBoolMeasure brsTreeMeasure)⟩
  | add_one β ih =>
    have hβ : β < ω₁ := (Order.lt_succ_of_le (le_refl β)).trans
      (by rwa [Order.succ_eq_add_one])
    obtain ⟨eβ⟩ := ih hβ
    rw [brsTreeOfOrdinal_succ_eq]
    exact ⟨(brsSubmoduleSuccIso p β).trans
      ((disjointSumDistributionalIso p eβ).trans
        (succTreeDistributionalIso p (brsTreeOfOrdinal β)))⟩
  | limit o ho ih =>
    have eSub : ∀ n : ℕ, DistributionalIso p (brsSubmodule p (brsLimitIdx o n))
        (brsTreeSubspace p (brsTreeOfOrdinal (brsLimitIdx o n))) := fun n ↦
      Classical.choice (ih (brsLimitIdx o n) (brsLimitIdx_lt ho hα n)
        ((brsLimitIdx_lt ho hα n).trans hα))
    let S : ℕ → MeasurableSpace (BrsNode → Bool) := fun n ↦
      MeasurableSpace.comap (piBlock n) MeasurableSpace.pi
    have hSle : ∀ n, S n ≤ (inferInstance : MeasurableSpace (BrsNode → Bool)) := fun n ↦
      (measurePreserving_piBlock n).measurable.comap_le
    let X : ℕ → Submodule ℝ (Lp ℝ p brsTreeMeasure) := fun n ↦
      brsTreeSubspace p (brsPairShift n '' brsTreeOfOrdinal (brsLimitIdx o n))
    have eX : ∀ n, DistributionalIso p (brsSubmodule p (brsLimitIdx o n)) (X n) := fun n ↦
      (eSub n).trans (pairShiftTreeDistributionalIso p n _)
    have hX : ∀ n, X n ≤ lpMeas ℝ ℝ (S n) p brsTreeMeasure := fun n x hx ↦ by
      let iso := pairShiftTreeDistributionalIso p n (brsTreeOfOrdinal (brsLimitIdx o n))
      let y := iso.symm ⟨x, hx⟩
      have hxy : (iso y).1 = x := congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)
      have hval : (iso y).1 =
          Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (piBlock n) (measurePreserving_piBlock n) y.1 := rfl
      rw [← hxy, hval]
      exact (mem_lpMeas_iff_aestronglyMeasurable (m := S n)).mpr
        ⟨((Lp.aestronglyMeasurable y.1).mk y.1) ∘ piBlock n,
         ((Lp.aestronglyMeasurable y.1).stronglyMeasurable_mk).comp_measurable
           (Measurable.of_comap_le le_rfl),
         (Lp.coeFn_compMeasurePreserving y.1 (measurePreserving_piBlock n)).trans
           (piBlock_ae_eq n (Lp.aestronglyMeasurable y.1).ae_eq_mk)⟩
    have hEq : Submodule.topologicalClosure (⨆ n, X n) =
        brsTreeSubspace p (brsTreeOfOrdinal o) := by
      rw [brsTreeOfOrdinal_limit_eq ho hα, brsTreeSubspace_iUnion]
    exact ⟨(brsSubmoduleLimitIso p ho hα).trans
      (hEq ▸ indepSumDistributionalIso p (fun n ↦ brsMeasure (brsLimitIdx o n))
        (fun n ↦ brsSubmodule p (brsLimitIdx o n)) hSle iIndep_piBlock eX hX)⟩

/-- Explicit distributional isomorphism `brsSubmodule p α ≃ brsTreeSubspace p (brsTreeOfOrdinal α)`
for every countable ordinal `α < ω₁`. -/
def brsSubmodule_distributionalIso_brsTreeSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α : Ordinal.{0}) (hα : α < ω₁) :
    DistributionalIso p (brsSubmodule p α) (brsTreeSubspace p (brsTreeOfOrdinal α)) :=
  Classical.choice (nonempty_distributionalIso_brsTreeSubspace p α hα)

/-! ### Part 5: Theorem 4.4 and Unconditional Remarks 4.11–4.12 -/

/-- **Theorem 4.4**: for every `1 < p < ∞` and every
countable ordinal `α < ω₁`, `R_α^p` is `brsConst p`-orthogonally complemented in
`Lp ℝ (ENNReal.ofReal p) (brsMeasure α)`. -/
theorem isOrthogComplemented_brsSubmodule {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {α : Ordinal.{0}} (hα : α < ω₁) :
    IsOrthogComplemented (ENNReal.ofReal p) (brsConst p) (brsSubmodule (ENNReal.ofReal p) α) :=
  (isOrthogComplemented_brsTreeSubspace hp (isPrefixClosed_brsTreeOfOrdinal α)).of_distributionalIso
    (brsSubmodule_distributionalIso_brsTreeSubspace (ENNReal.ofReal p) α hα).symm

/-- **Unconditional Remark 4.11**: for every `1 < p < ∞`, the
space `R_ω^{p,0}` is `romegaConst p`-orthogonally complemented in `L_p[0, 1]`. -/
theorem isOrthogComplemented_romegaZeroSubspace {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)) :=
  isOrthogComplemented_romegaZeroSubspace_of_brs hp
    (isOrthogComplemented_brsSubmodule hp
      (Ordinal.omega_zero ▸ Ordinal.omega_strictMono zero_lt_one))

/-- **Unconditional Remark 4.12 (`\label{important for boundedness of E}`, `HasSum` form)**:
for any distributional copy `j : R_ω^{p,0} → Z ≤ L_p[0, 1]`, the canonical orthogonal projection
onto `j(R_ω^{p,0})` is unconditionally `∑_{(n,I) ∈ 𝒟_ω} |I|⁻¹ ⟨b_I^n, f⟩ b_I^n`. -/
theorem hasSum_orthogProjLp_distributionalEmbedding' {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p) (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (f : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    HasSum
      (fun x : DOmegaIdx ↦
        (x.interval.measure⁻¹ * lpDualPairing (romegaCopyLq p j x) f) •
          (j (romegaHaarZero (ENNReal.ofReal p) x)).1)
      (((isOrthogComplemented_romegaZeroSubspace hp).of_distributionalIso j.isoRange).orthogProjLp
        f)
      (SummationFilter.unconditional DOmegaIdx) :=
  hasSum_orthogProjLp_distributionalEmbedding hp (isOrthogComplemented_romegaZeroSubspace hp) j f

/-- **Unconditional Remark 4.12 (`\label{important for boundedness of E}`, `tsum` form)**:
`P_{j(R_ω^{p,0})}(f) = ∑' x : 𝒟_ω, |I|⁻¹ ⟨b_I^n, f⟩ b_I^n`. -/
theorem orthogProjLp_distributionalEmbedding_eq_tsum' {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p) (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (f : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    (((isOrthogComplemented_romegaZeroSubspace hp).of_distributionalIso j.isoRange).orthogProjLp
        f) =
      ∑' x : DOmegaIdx,
        (x.interval.measure⁻¹ * lpDualPairing (romegaCopyLq p j x) f) •
          (j (romegaHaarZero (ENNReal.ofReal p) x)).1 :=
  orthogProjLp_distributionalEmbedding_eq_tsum hp (isOrthogComplemented_romegaZeroSubspace hp) j f

/-- **Unconditional Remark 4.12 (`\label{important for boundedness of E}`, level-sum form)**:
`P_{j(R_ω^{p,0})}(f) = ∑_{n=1}^∞ ∑_{I ∈ 𝒟_{n-1}} |I|⁻¹ ⟨b_I^n, f⟩ b_I^n`. -/
theorem orthogProjLp_distributionalEmbedding_eq_tsum_level' {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p) (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (f : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    (((isOrthogComplemented_romegaZeroSubspace hp).of_distributionalIso j.isoRange).orthogProjLp
        f) =
      ∑' n : ℕ, ∑ x ∈ DOmegaIdx.levelFinset n,
        (x.interval.measure⁻¹ * lpDualPairing (romegaCopyLq p j x) f) •
          (j (romegaHaarZero (ENNReal.ofReal p) x)).1 :=
  orthogProjLp_distributionalEmbedding_eq_tsum_level hp
    (isOrthogComplemented_romegaZeroSubspace hp) j f

/-- **Unconditional Remark 4.12 (`\label{important for boundedness of E}`, canonical `R_ω^{p,0}`
form)**: `P_{R_ω^{p,0}}(f) = ∑_{n=1}^∞ ∑_{I ∈ 𝒟_{n-1}} |I|⁻¹ ⟨h_I^n, f⟩ h_I^n`. -/
theorem orthogProjLp_romegaZeroSubspace_eq_tsum_level' {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    (isOrthogComplemented_romegaZeroSubspace hp).orthogProjLp f =
      ∑' n : ℕ, ∑ x ∈ DOmegaIdx.levelFinset n,
        (x.interval.measure⁻¹ *
          lpDualPairing (romegaHaarLp (ENNReal.ofReal (p / (p - 1))) x.level x.interval) f) •
          romegaHaarLp (ENNReal.ofReal p) x.level x.interval :=
  orthogProjLp_romegaZeroSubspace_eq_tsum_level hp (isOrthogComplemented_romegaZeroSubspace hp) f

end Papers.arxiv_2401_09583.BRS
