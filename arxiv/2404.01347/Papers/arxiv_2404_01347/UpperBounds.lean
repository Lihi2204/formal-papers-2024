module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashob Kumar Roy, Md Hasibul Haque Moon, Md
   Mahmudur Rahman, Chowdhury Farhan Ahmed, Carson K. Leung, "Mining Sequential Patterns in
   Uncertain Databases Using Hierarchical Index Structure", arXiv:2404.01347,
   https://arxiv.org/abs/2404.01347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Papers.arxiv_2404_01347.Database
public import Papers.arxiv_2404_01347.Defs
public import Papers.arxiv_2404_01347.Projection

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tightened Pruning Upper Bounds: Lemmas 1–4 and Sharpness Analyses

Complete proofs of Lemmas 1–4 from Section 3 of Roy et al. (`arXiv:2404.01347`), together with
formal counterexamples and sharp prefix-extension repairs for the literal supersequence statements
of Lemmas 3 and 4, as well as the threshold-filtered pruning bound and unweighted specialization.

## Main results

- `expSup_antitone`, `expSup_le_expSupCap`, `lemma_es01` (Lemma 1,
  `main.tex:240-245`): `expSup^{cap}(α) ≥ expSup(α) ≥ expSup(α')` for all `α ⊆ α'`.
- `expSupCap_le_expSupportTopProj`, `expSupportTopProj_le_expSupportTopGlobal`,
  `lemma_capLessTop` (Lemma 2, `main.tex:246-249`):
  `expSup^{cap}(α) ≤ expSupport^{top}(α)` under both projected-database and global-database forms,
  plus `expSupCap_strictly_tighter_exists`.
- `wes_not_antitone` (`main.tex:266`), `wgtCap_le_maxDBWeight` (`main.tex:275`).
- `lemma_mw` (repaired Lemma 3, `main.tex:282-287`) for prefix extensions
  occurring in `DB`, alongside counterexamples `lemma_mw_literal_false_superseq` and
  `lemma_mw_literal_false_nonoccurring_prefix`.
- `lemma_pruning` (repaired Lemma 4, `main.tex:307-314`) for
  all prefix extensions, counterexample `lemma_pruning_literal_false_superseq`, threshold-filtered
  `lemma_pruning_freqFiltered`, `wExpSupCap_false_positive_exists`, and
  `unweighted_specialization`.
-/

public section

namespace Papers.arxiv_2404_01347

universe u

/-! ### Private Helpers -/

section Helpers

private theorem list_sum_le_sum {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem list_sum_le_bound_mul_filter_length {α : Type*} (l : List α) (f : α → ℝ)
    {B : ℝ} (hf0 : ∀ x ∈ l, 0 ≤ f x) (hfB : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ B * ((l.filter (fun x ↦ by classical exact decide (0 < f x))).length : ℝ) := by
  classical
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    have hx0 := hf0 x List.mem_cons_self
    have hxB := hfB x List.mem_cons_self
    have hrest := ih (fun y hy ↦ hf0 y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ hfB y (List.mem_cons_of_mem x hy))
    by_cases hpos : 0 < f x
    · simp only [decide_eq_true hpos, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · have hx_eq : f x = 0 := le_antisymm (not_lt.mp hpos) hx0
      simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
      linarith

private theorem finset_prod_le_prod_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a u)
    have hag := hfg a (Finset.mem_insert_self a u)
    have hu0 : 0 ≤ ∏ x ∈ u, f x :=
      Finset.prod_nonneg fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx)
    have hug : ∏ x ∈ u, f x ≤ ∏ x ∈ u, g x :=
      ih (fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hag hug hu0 (le_trans ha0 hag)

private theorem finset_prod_le_prod_sub {α : Type*} {s t : Finset α} (hst : s ⊆ t) (f : α → ℝ)
    (h0 : ∀ x ∈ t, 0 ≤ f x) (h1 : ∀ x ∈ t, f x ≤ 1) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hdiff_le : ∏ x ∈ t \ s, f x ≤ 1 := by
    suffices h : ∀ u : Finset α, u ⊆ t → ∏ x ∈ u, f x ≤ 1 from h (t \ s) Finset.sdiff_subset
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | insert a u ha ih =>
      intro hsub
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (hsub (Finset.mem_insert_self a u))
      have ha1 := h1 a (hsub (Finset.mem_insert_self a u))
      have hu0 : 0 ≤ ∏ x ∈ u, f x :=
        Finset.prod_nonneg fun x hx ↦ h0 x (hsub (Finset.mem_insert_of_mem hx))
      have hu1 : ∏ x ∈ u, f x ≤ 1 :=
        ih (Finset.Subset.trans (Finset.subset_insert a u) hsub)
      nlinarith
  have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx ↦ h0 x (hst hx)
  nlinarith

private theorem mem_drop_of_ge' {α : Type*} {l : List α} {k i : ℕ} (hki : k ≤ i)
    (hi : i < l.length) : l[i]'hi ∈ l.drop k := by
  have hklt : i - k < (l.drop k).length := by simp; omega
  have hget : (l.drop k)[i - k]'hklt = l[i]'hi := by
    simp only [List.getElem_drop]
    congr 1
    omega
  rw [← hget]
  exact List.getElem_mem hklt

end Helpers

/-! ### Anti-Monotonicity of `maxPrSeq` and `expSup`, and Lemma 1 -/

section Lemma1

variable {ι : Type u}

/-- Single-sequence anti-monotonicity: if `α ⊆ α'`, then `maxPr_S(α') ≤ maxPr_S(α)`. -/
public theorem maxPrSeq_antitone (S : UncertainSeq ι) {α α' : Pattern ι}
    (hsub : α.IsSubsequence α') : S.maxPrSeq α' ≤ S.maxPrSeq α := by
  classical
  obtain ⟨g, hg, hgsub⟩ := (Pattern.isSubsequence_iff_exists_strictMono α α').mp hsub
  apply S.maxPrSeq_le α' (S.maxPrSeq_nonneg α)
  intro f hf
  have hfg : StrictMono (f ∘ g) := hf.comp hg
  calc
    S.embProb α' f
        = ∏ j : Fin α'.events.length, (S.events[f j]).eventProb (α'.events[j]) :=
          S.embProb_eq α' f
    _ ≤ ∏ j ∈ Finset.univ.image g, (S.events[f j]).eventProb (α'.events[j]) := by
          exact finset_prod_le_prod_sub (Finset.subset_univ _) _
            (fun j _ ↦ (S.events[f j]).eventProb_nonneg _)
            (fun j _ ↦ (S.events[f j]).eventProb_le_one _)
    _ = ∏ k : Fin α.events.length, (S.events[f (g k)]).eventProb (α'.events[g k]) := by
          rw [Finset.prod_image (fun a _ b _ hab ↦ hg.injective hab)]
    _ ≤ ∏ k : Fin α.events.length, (S.events[f (g k)]).eventProb (α.events[k]) :=
          finset_prod_le_prod_nonneg Finset.univ _ _
            (fun k _ ↦ (S.events[f (g k)]).eventProb_nonneg _)
            (fun k _ ↦ (S.events[f (g k)]).eventProb_anti (hgsub k))
    _ = S.embProb α (f ∘ g) := (S.embProb_eq α (f ∘ g)).symm
    _ ≤ S.maxPrSeq α := S.embProb_le_maxPrSeq α hfg

/-- Expected support is anti-monotone: `α ⊆ α' → expSup(α') ≤ expSup(α)` (Lemma 1,
`main.tex:241`). -/
public theorem expSup_antitone (DB : UncertainDB ι) {α α' : Pattern ι}
    (hsub : α.IsSubsequence α') : expSup DB α' ≤ expSup DB α := by
  rw [expSup_eq, expSup_eq]
  exact list_sum_le_sum DB (fun S ↦ S.maxPrSeq α') (fun S ↦ S.maxPrSeq α)
    fun S _ ↦ maxPrSeq_antitone S hsub

section LinearOrder

variable [LinearOrder ι]

/-- Single-sequence inductive upper bound: for nonempty `α` with final extension step `s`,
`maxPr_S(α) ≤ maxPr_S(α.init) * maxPr_{S | α.init}(s)`. -/
public theorem maxPrSeq_le_init_mul_proj (S : UncertainSeq ι) {α : Pattern ι} {s : ExtStep ι}
    (hs : α.lastStep? = some s) :
    S.maxPrSeq α ≤ S.maxPrSeq α.init * maxProbInProjOpt S α.init s := by
  by_cases hpos : 0 < S.maxPrSeq α
  · obtain ⟨f, hf, hfeq, hsubf⟩ := UncertainSeq.exists_strictMono_eq_maxPrSeq hpos
    rw [← hfeq]
    have hα_ext : α.init.extend s = α := Pattern.init_extend_lastStep hs
    cases hkind : s.kind with
    | sExt =>
      have hs_eq : s = ⟨.sExt, s.item⟩ := by cases s; cases hkind; rfl
      rw [hs_eq] at hα_ext ⊢
      have hev : α.events = α.init.events ++ [{s.item}] := by
        have h1 := congrArg Pattern.events hα_ext
        rw [Pattern.events_extend_sExt] at h1
        exact h1.symm
      have hlen : α.events.length = α.init.events.length + 1 := by
        rw [hev, List.length_append, List.length_singleton]
      let fInit : Fin α.init.events.length → Fin S.events.length :=
        fun k ↦ f ⟨k.val, by omega⟩
      have hfInit : StrictMono fInit := fun a b hab ↦ hf hab
      have hsubInit : ∀ k, α.init.events[k] ⊆ (S.events[fInit k]).items := fun k ↦ by
        have hk : α.events[k.val]'(by omega) = α.init.events[k] := by
          simp [hev, List.getElem_append_left k.isLt]
        have h1 := hsubf ⟨k.val, by omega⟩
        change α.events[k.val]'(by omega) ⊆ (S.events[fInit k]).items at h1
        rwa [hk] at h1
      let lastIdx : Fin α.events.length := ⟨α.init.events.length, by omega⟩
      have hlast_ev : α.events[lastIdx] = {s.item} := by
        change α.events[α.init.events.length]'(by omega) = {s.item}
        simp [hev]
      have hprod_split :
          S.embProb α f = S.embProb α.init fInit * (S.events[f lastIdx]).prob s.item := by
        rw [S.embProb_eq, S.embProb_eq]
        let e : Fin α.events.length ≃ Fin (α.init.events.length + 1) := finCongr hlen
        rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
        congr 1
        · apply Finset.prod_congr rfl
          intro k _
          have hk_ev : α.events[e.symm k.castSucc] = α.init.events[k] := by
            change α.events[k.val]'(by omega) = α.init.events[k]
            simp [hev, List.getElem_append_left k.isLt]
          rw [hk_ev]
          rfl
        · have hl_eq : e.symm (Fin.last α.init.events.length) = lastIdx := by
            ext; rfl
          rw [hl_eq, hlast_ev, UncertainEvent.eventProb_singleton]
      rw [hprod_split]
      have hoccInit : S.OccursIn α.init :=
        (S.occursIn_iff_exists_strictMono α.init).mpr ⟨fInit, hfInit, hsubInit⟩
      obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp ((projSeq_isSome_iff S α.init).mpr hoccInit)
      rw [maxProbInProjOpt_of_some hps]
      have hprob_le : (S.events[f lastIdx]).prob s.item ≤
          maxProbInProj ps α.init.lastEvent ⟨.sExt, s.item⟩ := by
        apply le_maxProbInProj_sExt
        by_cases hnil : α.init.events = []
        · have h0 : α.init = Pattern.empty := (Pattern.eq_empty_iff α.init).mpr hnil
          rw [h0, projSeq_empty] at hps
          rw [← Option.some.inj hps]
          exact List.getElem_mem _
        · have hne : α.init.Nonempty := (Pattern.nonempty_iff α.init).mpr hnil
          obtain ⟨tInit, _, _, hsuf, hmin⟩ := projSeq_spec_nonempty hne hps
          have hlen_pos : 0 < α.init.events.length := List.length_pos_iff.mpr hnil
          have htInit_le :
              tInit ≤ (fInit ⟨α.init.events.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩).val :=
            hmin fInit hfInit hsubInit
          have hlt_last :
              (fInit ⟨α.init.events.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩).val <
                (f lastIdx).val :=
            hf (show (⟨α.init.events.length - 1, by omega⟩ : Fin α.events.length) < lastIdx from by
              change α.init.events.length - 1 < α.init.events.length; omega)
          rw [hsuf]
          exact mem_drop_of_ge' (by omega) (f lastIdx).isLt
      exact mul_le_mul (S.embProb_le_maxPrSeq α.init hfInit) hprob_le
        ((S.events[f lastIdx]).prob_nonneg s.item) (S.maxPrSeq_nonneg α.init)
    | iExt =>
      have hs_eq : s = ⟨.iExt, s.item⟩ := by cases s; cases hkind; rfl
      rw [hs_eq] at hs hα_ext ⊢
      obtain ⟨hne_init, hlt_all⟩ := Pattern.lt_of_lastStep_iExt hs
      have hne_init' : α.init.events ≠ [] := (Pattern.nonempty_iff α.init).mp hne_init
      cases hrev : α.init.events.reverse with
      | nil => exact (hne_init' (List.reverse_eq_nil_iff.mp hrev)).elim
      | cons lastEv revInit =>
        have hinit_ev : α.init.events = revInit.reverse ++ [lastEv] := by
          have := congrArg List.reverse hrev; simpa using this
        have hα_ev : α.events = revInit.reverse ++ [insert s.item lastEv] := by
          rw [← hα_ext]
          exact Pattern.events_extend_iExt α.init s.item revInit.reverse lastEv hinit_ev
        have hlen : α.events.length = α.init.events.length := by
          rw [hα_ev, hinit_ev]; simp
        have hlast_opt : α.init.lastEvent = some lastEv := by
          rw [Pattern.lastEvent_eq, hinit_ev, List.getLast?_append_of_ne_nil _ (by simp)]
          simp
        have hlt_last : ∀ x ∈ lastEv, x < s.item := hlt_all lastEv hlast_opt
        have hnotMem : s.item ∉ lastEv := fun hm ↦ lt_irrefl s.item (hlt_last s.item hm)
        let fInit : Fin α.init.events.length → Fin S.events.length :=
          fun k ↦ f (finCongr hlen.symm k)
        have hfInit : StrictMono fInit := fun a b hab ↦ hf hab
        have hsubInit : ∀ k, α.init.events[k] ⊆ (S.events[fInit k]).items := fun k ↦ by
          have hk_sub : α.init.events[k] ⊆ α.events[finCongr hlen.symm k] := by
            by_cases hlt : k.val < revInit.reverse.length
            · have h1 : α.init.events[k.val]'k.isLt = revInit.reverse[k.val]'hlt := by
                simp [hinit_ev, List.getElem_append_left hlt]
              have h2 : α.events[k.val]'(by omega) = revInit.reverse[k.val]'hlt := by
                simp [hα_ev, List.getElem_append_left hlt]
              change α.init.events[k.val]'k.isLt ⊆ α.events[k.val]'(by omega)
              rw [h1, h2]
            · have hkeq : k.val = revInit.reverse.length := by
                have hklt := k.isLt
                have hlen1 : α.init.events.length = revInit.reverse.length + 1 := by
                  rw [hinit_ev, List.length_append, List.length_singleton]
                omega
              have h1 : α.init.events[k.val]'k.isLt = lastEv := by simp [hinit_ev, hkeq]
              have h2 : α.events[k.val]'(by omega) = insert s.item lastEv := by
                simp [hα_ev, hkeq]
              change α.init.events[k.val]'k.isLt ⊆ α.events[k.val]'(by omega)
              rw [h1, h2]
              exact Finset.subset_insert _ _
          exact Finset.Subset.trans hk_sub (hsubf (finCongr hlen.symm k))
        let lastIdxInit : Fin α.init.events.length :=
          ⟨revInit.reverse.length, by rw [hinit_ev]; simp⟩
        have hlast_idx_eq : revInit.reverse.length = α.init.events.length - 1 := by
          rw [hinit_ev, List.length_append, List.length_singleton]; omega
        have hprod_split :
            S.embProb α f = S.embProb α.init fInit * (S.events[fInit lastIdxInit]).prob s.item := by
          rw [S.embProb_eq, S.embProb_eq]
          rw [← Equiv.prod_comp (finCongr hlen.symm)]
          have hlast_mem : lastIdxInit ∈ (Finset.univ : Finset (Fin α.init.events.length)) :=
            Finset.mem_univ _
          rw [← Finset.mul_prod_erase _ _ hlast_mem, ← Finset.mul_prod_erase _ _ hlast_mem]
          have h1 : (S.events[f (finCongr hlen.symm lastIdxInit)]).eventProb
              (α.events[finCongr hlen.symm lastIdxInit]) =
              (S.events[fInit lastIdxInit]).eventProb (α.init.events[lastIdxInit]) *
                (S.events[fInit lastIdxInit]).prob s.item := by
            have he1 : α.init.events[lastIdxInit] = lastEv := by
              change α.init.events[revInit.reverse.length]'(by rw [hinit_ev]; simp) = lastEv
              simp [hinit_ev]
            have he2 : α.events[finCongr hlen.symm lastIdxInit] = insert s.item lastEv := by
              change α.events[revInit.reverse.length]'(by rw [hα_ev]; simp) = insert s.item lastEv
              simp [hα_ev]
            rw [he1, he2]
            exact (S.events[fInit lastIdxInit]).eventProb_insert hnotMem
          have hrest : ∏ k ∈ Finset.univ.erase lastIdxInit,
              (S.events[f (finCongr hlen.symm k)]).eventProb (α.events[finCongr hlen.symm k]) =
              ∏ k ∈ Finset.univ.erase lastIdxInit,
                (S.events[fInit k]).eventProb (α.init.events[k]) := by
            apply Finset.prod_congr rfl
            intro k hk
            have hkne : k ≠ lastIdxInit := (Finset.mem_erase.mp hk).1
            have hklt : k.val < revInit.reverse.length := by
              have h1' := k.isLt
              have hlen1 : α.init.events.length = revInit.reverse.length + 1 := by
                rw [hinit_ev, List.length_append, List.length_singleton]
              have hne_val : k.val ≠ revInit.reverse.length := fun h ↦ hkne (Fin.ext h)
              omega
            have he1 : α.init.events[k] = revInit.reverse[k.val]'hklt := by
              change α.init.events[k.val]'k.isLt = revInit.reverse[k.val]'hklt
              simp [hinit_ev, List.getElem_append_left hklt]
            have he2 : α.events[finCongr hlen.symm k] = revInit.reverse[k.val]'hklt := by
              change α.events[k.val]'(by omega) = revInit.reverse[k.val]'hklt
              simp [hα_ev, List.getElem_append_left hklt]
            rw [he1, he2]
          rw [h1, hrest]
          ring
        rw [hprod_split]
        have hoccInit : S.OccursIn α.init :=
          (S.occursIn_iff_exists_strictMono α.init).mpr ⟨fInit, hfInit, hsubInit⟩
        obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp ((projSeq_isSome_iff S α.init).mpr hoccInit)
        rw [maxProbInProjOpt_of_some hps]
        obtain ⟨tInit, htInit, hpart, hsuf, hmin⟩ := projSeq_spec_nonempty hne_init hps
        have hlen_pos : 0 < α.init.events.length := List.length_pos_iff.mpr hne_init'
        have htInit_le : tInit ≤ (fInit lastIdxInit).val := by
          have heq_idx :
              lastIdxInit = ⟨α.init.events.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩ :=
            Fin.ext hlast_idx_eq
          rw [heq_idx]
          exact hmin fInit hfInit hsubInit
        have hprob_le : (S.events[fInit lastIdxInit]).prob s.item ≤
            maxProbInProj ps α.init.lastEvent ⟨.iExt, s.item⟩ := by
          rcases lt_or_eq_of_le htInit_le with hlt_t | heq_t
          · rw [hlast_opt]
            apply suffixEvent_le_maxProbInProj_iExt
            · rw [hsuf]
              exact mem_drop_of_ge' (by omega) (fInit lastIdxInit).isLt
            · have hsub_last := hsubInit lastIdxInit
              have he1 : α.init.events[lastIdxInit] = lastEv := by
                change α.init.events[revInit.reverse.length]'(by rw [hinit_ev]; simp) = lastEv
                simp [hinit_ev]
              rwa [he1] at hsub_last
          · apply le_trans _ (partialEvent_le_maxProbInProj_iExt ps α.init.lastEvent s.item)
            have hlast_ne : lastEv.Nonempty :=
              α.init.nonempty_events lastEv (by rw [hinit_ev]; simp)
            rw [hpart lastEv hlast_opt hlast_ne, UncertainEvent.restrictAbove_prob]
            have hgt_max : lastEv.max' hlast_ne < s.item :=
              hlt_last _ (Finset.max'_mem lastEv hlast_ne)
            simp only [hgt_max, ↓reduceIte]
            have heq_ev : S.events[fInit lastIdxInit] = S.events[tInit]'htInit := by
              change S.events[(fInit lastIdxInit).val] = S.events[tInit]'htInit
              simp only [← heq_t]
            rw [heq_ev]
        exact mul_le_mul (S.embProb_le_maxPrSeq α.init hfInit) hprob_le
          ((S.events[fInit lastIdxInit]).prob_nonneg s.item) (S.maxPrSeq_nonneg α.init)
  · have h0 : S.maxPrSeq α = 0 := le_antisymm (not_lt.mp hpos) (S.maxPrSeq_nonneg α)
    rw [h0]
    exact mul_nonneg (S.maxPrSeq_nonneg α.init) (maxProbInProjOpt_nonneg S α.init s)

/-- For every sequence `S ∈ DB` and every pattern `α`, `maxPr_S(α) ≤ maxPr(α)`. -/
public theorem maxPrSeq_le_maxPr {DB : UncertainDB ι} {S : UncertainSeq ι} (hS : S ∈ DB)
    (α : Pattern ι) : S.maxPrSeq α ≤ maxPr DB α := by
  suffices h : ∀ n (β : Pattern ι), β.itemLength = n → S.maxPrSeq β ≤ maxPr DB β from
    h α.itemLength α rfl
  intro n
  induction n with
  | zero =>
    intro β hlen
    have hnil : β = Pattern.empty := by
      rw [Pattern.eq_empty_iff]
      by_contra hne
      have hpos := (Pattern.itemLength_pos_iff β).mpr ((Pattern.nonempty_iff β).mpr hne)
      omega
    subst hnil
    simp
  | succ k ih =>
    intro β hlen
    have hne : β.Nonempty := (Pattern.itemLength_pos_iff β).mp (by omega)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((Pattern.lastStep?_isSome_iff β).mpr hne)
    have hlen_init : β.init.itemLength = k := by
      have := Pattern.itemLength_init_add_one hne
      omega
    calc
      S.maxPrSeq β
          ≤ S.maxPrSeq β.init * maxProbInProjOpt S β.init s :=
            maxPrSeq_le_init_mul_proj S hs
      _ ≤ maxPr DB β.init * pHat DB β.init s :=
            mul_le_mul (ih β.init hlen_init) (maxProbInProjOpt_le_pHat hS β.init s)
              (maxProbInProjOpt_nonneg S β.init s) (maxPr_nonneg DB β.init)
      _ = maxPr DB β := (maxPr_eq_init_mul_pHat hs).symm

/-- `expSup(α) ≤ expSup^{cap}(α)` for every pattern `α` (Lemma 1, `main.tex:241`). -/
public theorem expSup_le_expSupCap (DB : UncertainDB ι) (α : Pattern ι) :
    expSup DB α ≤ expSupCap DB α := by
  cases hs : α.lastStep? with
  | none =>
    have hnil : α = Pattern.empty := by
      by_contra hne
      have hne' : α.Nonempty := (Pattern.nonempty_iff α).mpr
        (fun h ↦ hne ((Pattern.eq_empty_iff α).mpr h))
      have := (Pattern.lastStep?_isSome_iff α).mpr hne'
      simp [hs] at this
    subst hnil
    rw [expSup_eq, expSupCap_of_lastStep_none hs]
    simp only [UncertainSeq.maxPrSeq_empty]
    induction DB with
    | nil => simp
    | cons S rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  | some s =>
    rw [expSup_eq, expSupCap_eq_of_lastStep hs]
    have hmul :
        maxPr DB α.init * (DB.map (fun S ↦ maxProbInProjOpt S α.init s)).sum =
          (DB.map (fun S ↦ maxPr DB α.init * maxProbInProjOpt S α.init s)).sum := by
      suffices ∀ (c : ℝ) (l : UncertainDB ι),
          c * (l.map (fun S ↦ maxProbInProjOpt S α.init s)).sum =
            (l.map (fun S ↦ c * maxProbInProjOpt S α.init s)).sum from this _ DB
      intro c l
      induction l with
      | nil => simp
      | cons S rest ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [hmul]
    apply list_sum_le_sum
    intro S hS
    calc
      S.maxPrSeq α
          ≤ S.maxPrSeq α.init * maxProbInProjOpt S α.init s := maxPrSeq_le_init_mul_proj S hs
      _ ≤ maxPr DB α.init * maxProbInProjOpt S α.init s :=
            mul_le_mul_of_nonneg_right (maxPrSeq_le_maxPr hS α.init)
              (maxProbInProjOpt_nonneg S α.init s)

/-- `expSup^{cap}(α) ≥ expSup(α')` for every supersequence `α' ⊇ α` (Lemma 1, `main.tex:241`). -/
public theorem expSup_le_expSupCap_of_subseq (DB : UncertainDB ι) {α α' : Pattern ι}
    (hsub : α.IsSubsequence α') : expSup DB α' ≤ expSupCap DB α :=
  le_trans (expSup_antitone DB hsub) (expSup_le_expSupCap DB α)

/-- **Lemma 1** (`\label{lem:es01}`, `main.tex:240-245`): `expSup^{cap}(α) ≥ expSup(α)`,
`expSup(α) ≥ expSup(α')` for every `α ⊆ α'`, hence `expSup^{cap}(α) ≥ expSup(α')`, and
whenever `expSup^{cap}(α) < γ`, both `expSup(α) < γ` and `expSup(α') < γ` for all `α' ⊇ α`. -/
public theorem lemma_es01 (DB : UncertainDB ι) (α : Pattern ι) (γ : ℝ) :
    (expSup DB α ≤ expSupCap DB α ∧
      ∀ α', α.IsSubsequence α' → expSup DB α' ≤ expSup DB α ∧ expSup DB α' ≤ expSupCap DB α) ∧
    (expSupCap DB α < γ →
      expSup DB α < γ ∧ ∀ α', α.IsSubsequence α' → expSup DB α' < γ) := by
  refine ⟨⟨expSup_le_expSupCap DB α, fun α' hsub ↦
    ⟨expSup_antitone DB hsub, expSup_le_expSupCap_of_subseq DB hsub⟩⟩, ?_⟩
  intro hlt
  exact ⟨lt_of_le_of_lt (expSup_le_expSupCap DB α) hlt,
    fun α' hsub ↦ lt_of_le_of_lt (expSup_le_expSupCap_of_subseq DB hsub) hlt⟩

/-! ### Lemma 2 (`\label{lem:03_capLessTop}`, `main.tex:246-249`) -/

/-- `expSup^{cap}(α) ≤ expSupport^{top}_{proj}(α)` (projected-database form of Lemma 2). -/
public theorem expSupCap_le_expSupportTopProj (DB : UncertainDB ι) (α : Pattern ι) :
    expSupCap DB α ≤ expSupportTopProj DB α := by
  cases hs : α.lastStep? with
  | none =>
    rw [expSupCap_of_lastStep_none hs, expSupportTopProj_of_lastStep_none hs]
  | some s =>
    rw [expSupCap_eq_of_lastStep hs, expSupportTopProj_eq_of_lastStep hs, mul_assoc,
      projItemSupport_eq]
    apply mul_le_mul_of_nonneg_left _ (maxPr_nonneg DB α.init)
    exact list_sum_le_bound_mul_filter_length DB (fun S ↦ maxProbInProjOpt S α.init s)
      (fun S _ ↦ maxProbInProjOpt_nonneg S α.init s)
      (fun S hS ↦ maxProbInProjOpt_le_pHat hS α.init s)

/-- `expSupport^{top}_{proj}(α) ≤ expSupport^{top}_{global}(α)` (connecting projected and global
forms of `uWSequence`'s upper bound). -/
public theorem expSupportTopProj_le_expSupportTopGlobal (DB : UncertainDB ι) (α : Pattern ι) :
    expSupportTopProj DB α ≤ expSupportTopGlobal DB α := by
  cases hs : α.lastStep? with
  | none =>
    rw [expSupportTopProj_of_lastStep_none hs, expSupportTopGlobal_of_lastStep_none hs]
  | some s =>
    rw [expSupportTopProj_eq_of_lastStep hs, expSupportTopGlobal_eq_of_lastStep hs,
      mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (maxPr_nonneg DB α.init)
    exact mul_le_mul (pHat_le_maxItemProb DB α.init s)
      (Nat.cast_le.mpr (projItemSupport_le_itemSupport DB α.init s))
      (Nat.cast_nonneg _) (maxItemProb_nonneg DB s.item)

/-- **Lemma 2** (`\label{lem:03_capLessTop}`, `main.tex:246-249`):
`expSup^{cap}(α) ≤ expSupport^{top}(α)` always holds (both under the projected-database
`uWSequence` upper bound and under the global-database upper bound). -/
public theorem lemma_capLessTop (DB : UncertainDB ι) (α : Pattern ι) :
    expSupCap DB α ≤ expSupportTopProj DB α ∧
      expSupCap DB α ≤ expSupportTopGlobal DB α :=
  ⟨expSupCap_le_expSupportTopProj DB α,
    le_trans (expSupCap_le_expSupportTopProj DB α) (expSupportTopProj_le_expSupportTopGlobal DB α)⟩

/-! ### Lemma 3 (`\label{lem:mw}`, `main.tex:282-287`) and Lemma 4 -/

/-- `sWeight(α) ≤ mxW_s(α)` for every pattern `α`. -/
public theorem sWeight_le_mxWSeq (w : ι → ℝ) (α : Pattern ι) :
    sWeight w α ≤ mxWSeq w α := by
  by_cases hnil : α.events = []
  · rw [sWeight_eq]
    simp [hnil, mxWSeq_nonneg]
  · have hne : α.Nonempty := (Pattern.nonempty_iff α).mpr hnil
    have hlen_pos : (0 : ℝ) < (α.itemLength : ℝ) :=
      Nat.cast_pos.mpr ((Pattern.itemLength_pos_iff α).mpr hne)
    rw [sWeight_eq, div_le_iff₀ hlen_pos]
    have hsum_le :
        (α.events.map (fun e ↦ ∑ i ∈ e, w i)).sum ≤
          (α.events.map (fun e ↦ (e.card : ℝ) * mxWSeq w α)).sum := by
      apply list_sum_le_sum
      intro e he
      calc
        ∑ i ∈ e, w i ≤ ∑ _i ∈ e, mxWSeq w α := by
          apply Finset.sum_le_sum
          intro i hi
          exact weight_le_mxWSeq ((Pattern.mem_itemsFinset_iff α i).mpr ⟨e, he, hi⟩)
        _ = (e.card : ℝ) * mxWSeq w α := by simp
    have hfac :
        (α.events.map (fun e ↦ (e.card : ℝ) * mxWSeq w α)).sum =
          mxWSeq w α * (α.itemLength : ℝ) := by
      rw [Pattern.itemLength_eq]
      induction α.events with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        linarith
    linarith

/-- `sWeight(α) ≤ wgt^{cap}(α)` for every pattern `α`. -/
public theorem sWeight_le_wgtCap (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) :
    sWeight w α ≤ wgtCap DB w α := by
  rw [wgtCap_eq]
  exact le_trans (sWeight_le_mxWSeq w α) (le_max_right _ _)

/-- `wgt^{cap}(α)` is at most the maximal weight of all items in `DB` whenever every item of `α`
appears in `DB` (Section 3, `main.tex:275`). -/
public theorem wgtCap_le_maxDBWeight (DB : UncertainDB ι) (w : ι → ℝ) {α : Pattern ι}
    (hα : α.itemsFinset ⊆ dbItems DB) :
    wgtCap DB w α ≤ listMaxReal (((dbItems DB).sort (· ≤ ·)).map w) := by
  rw [wgtCap_eq]
  apply max_le
  · apply mxWDB_le (listMaxReal_nonneg _)
    intro i hi
    rw [mem_projDBItems_iff] at hi
    obtain ⟨S, hS, ps, hproj, hips⟩ := hi
    have hp0 : Pattern.empty.IsPrefixExt α := by
      rw [Pattern.isPrefixExt_iff, Pattern.toSteps_empty]; exact List.nil_prefix
    obtain ⟨ps0, h0, hsub0⟩ := projSeq_items_subset_of_prefixExt hp0 hproj
    rw [projSeq_empty] at h0
    rw [← Option.some.inj h0] at hsub0
    have hmem0 := hsub0 hips
    rw [ProjectedSeq.mem_itemsFinset_iff] at hmem0
    rcases hmem0 with hbot | ⟨e, he, hie⟩
    · simp at hbot
    · have hidb : i ∈ dbItems DB := (mem_dbItems_iff DB i).mpr ⟨S, hS, e, he, hie⟩
      exact le_listMaxReal (List.mem_map.mpr ⟨i, (Finset.mem_sort _).mpr hidb, rfl⟩)
  · apply mxWSeq_le (listMaxReal_nonneg _)
    intro i hi
    exact le_listMaxReal (List.mem_map.mpr ⟨i, (Finset.mem_sort _).mpr (hα hi), rfl⟩)

/-- Anti-monotonicity of `wgt^{cap}` for prefix extensions occurring in `DB` (repaired Lemma 3). -/
public theorem wgtCap_antitone_prefixExt (DB : UncertainDB ι) (w : ι → ℝ) {α α' : Pattern ι}
    (hpref : α.IsPrefixExt α') (hocc : ∃ S ∈ DB, S.OccursIn α') :
    wgtCap DB w α' ≤ wgtCap DB w α := by
  rw [wgtCap_eq]
  apply max_le
  · rw [wgtCap_eq]
    apply le_trans _ (le_max_left _ _)
    apply mxWDB_le (mxWDB_nonneg DB w α)
    intro i hi
    rw [mem_projDBItems_iff] at hi
    obtain ⟨S, hS, ps', hproj', hips'⟩ := hi
    obtain ⟨ps, hproj, hsub⟩ := projSeq_items_subset_of_prefixExt hpref hproj'
    exact weight_le_mxWDB ((mem_projDBItems_iff DB α i).mpr ⟨S, hS, ps, hproj, hsub hips'⟩)
  · apply mxWSeq_le (wgtCap_nonneg DB w α)
    intro i hi
    rcases hocc with ⟨S, hS, hSocc⟩
    obtain ⟨ps, hproj, hsub⟩ := items_prefixExt_subset_union_projSeq hpref hSocc
    have hmem := hsub hi
    rw [Finset.mem_union] at hmem
    rw [wgtCap_eq]
    rcases hmem with hiα | hips
    · exact le_trans (weight_le_mxWSeq hiα) (le_max_right _ _)
    · exact le_trans (weight_le_mxWDB ((mem_projDBItems_iff DB α i).mpr ⟨S, hS, ps, hproj, hips⟩))
        (le_max_left _ _)

/-- **Repaired Lemma 3** (`\label{lem:mw}`, `main.tex:282-287`): for any sequence `α` and any
prefix extension `α'` of `α` occurring in `DB`:
`sWeight(α) ≤ wgt^{cap}(α)`, `wgt^{cap}(α') ≤ wgt^{cap}(α)`, and `sWeight(α') ≤ wgt^{cap}(α)`.
(See `lemma_mw_literal_false_superseq` and `lemma_mw_literal_false_nonoccurring_prefix` below for
counterexamples to the unsharpened literal supersequence statement.) -/
public theorem lemma_mw (DB : UncertainDB ι) (w : ι → ℝ) (α : Pattern ι) :
    sWeight w α ≤ wgtCap DB w α ∧
      ∀ α', α.IsPrefixExt α' → (∃ S ∈ DB, S.OccursIn α') →
        wgtCap DB w α' ≤ wgtCap DB w α ∧ sWeight w α' ≤ wgtCap DB w α := by
  refine ⟨sWeight_le_wgtCap DB w α, fun α' hpref hocc ↦ ?_⟩
  have hle := wgtCap_antitone_prefixExt DB w hpref hocc
  exact ⟨hle, le_trans (sWeight_le_wgtCap DB w α') hle⟩

/-- `WES(α) ≤ wExpSup^{cap}(α)` for every pattern `α` under nonnegative item weights. -/
public theorem wes_le_wExpSupCap (DB : UncertainDB ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (α : Pattern ι) : WES DB w α ≤ wExpSupCap DB w α := by
  rw [wes_eq, wExpSupCap_eq]
  exact mul_le_mul (expSup_le_expSupCap DB α) (sWeight_le_wgtCap DB w α)
    (sWeight_nonneg hw α) (expSupCap_nonneg DB α)

/-- `WES(α') ≤ wExpSup^{cap}(α)` for every prefix extension `α'` of `α` (no occurrence
assumption on `α'` needed, since non-occurring patterns have `WES = 0`). -/
public theorem wes_le_wExpSupCap_of_prefixExt (DB : UncertainDB ι) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {α α' : Pattern ι} (hpref : α.IsPrefixExt α') :
    WES DB w α' ≤ wExpSupCap DB w α := by
  by_cases hocc : ∃ S ∈ DB, S.OccursIn α'
  · rw [wes_eq, wExpSupCap_eq]
    have hsw : sWeight w α' ≤ wgtCap DB w α := ((lemma_mw DB w α).2 α' hpref hocc).2
    exact mul_le_mul (expSup_le_expSupCap_of_subseq DB hpref.isSubsequence) hsw
      (sWeight_nonneg hw α') (expSupCap_nonneg DB α)
  · push Not at hocc
    have h0 : expSup DB α' = 0 := expSup_eq_zero_of_not_occurs hocc
    rw [wes_eq, h0, zero_mul]
    exact wExpSupCap_nonneg DB w α

/-- **Repaired Lemma 4** (`\label{lem:wescap,lemma_pruning}`, `main.tex:307-314`): for any
sequence `α` under nonnegative item weights, `WES(α) ≤ wExpSup^{cap}(α)` and
`WES(α') ≤ wExpSup^{cap}(α)` for every prefix extension `α'` of `α`. Consequently, if
`wExpSup^{cap}(α) < minWES`, then neither `α` nor any prefix extension `α'` of `α` can be
weighted frequent (`WES < minWES`).
(See `lemma_pruning_literal_false_superseq` below for a counterexample to the literal
arbitrary-supersequence wording.) -/
public theorem lemma_pruning (DB : UncertainDB ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (α : Pattern ι) (threshold : ℝ) :
    (WES DB w α ≤ wExpSupCap DB w α ∧
      ∀ α', α.IsPrefixExt α' → WES DB w α' ≤ wExpSupCap DB w α) ∧
    (wExpSupCap DB w α < threshold →
      WES DB w α < threshold ∧ ∀ α', α.IsPrefixExt α' → WES DB w α' < threshold) := by
  refine ⟨⟨wes_le_wExpSupCap DB hw α, fun α' hpref ↦
    wes_le_wExpSupCap_of_prefixExt DB hw hpref⟩, ?_⟩
  intro hlt
  exact ⟨lt_of_le_of_lt (wes_le_wExpSupCap DB hw α) hlt,
    fun α' hpref ↦ lt_of_le_of_lt (wes_le_wExpSupCap_of_prefixExt DB hw hpref) hlt⟩

/-- **Threshold-filtered Lemma 4 pruning soundness** (under the "frequent items in `DB | α`"
reading of Section 3, line 271): even when `mxW_{DB}(DB | α)` restricts to items `x` in `DB | α`
with `projItemWES DB w α x ≥ threshold`, pruning when `wExpSupCapFreq DB w threshold α < threshold`
still guarantees zero false negatives across all prefix extensions `α'` of `α`. -/
public theorem lemma_pruning_freqFiltered (DB : UncertainDB ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (α : Pattern ι) (threshold : ℝ) (hlt : wExpSupCapFreq DB w threshold α < threshold) :
    WES DB w α < threshold ∧ ∀ α', α.IsPrefixExt α' → WES DB w α' < threshold := by
  have hwes_α : WES DB w α < threshold := by
    have hle : WES DB w α ≤ wExpSupCapFreq DB w threshold α := by
      rw [wes_eq, wExpSupCapFreq_eq, wgtCapFreq_eq]
      exact mul_le_mul (expSup_le_expSupCap DB α)
        (le_trans (sWeight_le_mxWSeq w α) (le_max_right _ _))
        (sWeight_nonneg hw α) (expSupCap_nonneg DB α)
    exact lt_of_le_of_lt hle hlt
  refine ⟨hwes_α, fun α' hpref ↦ ?_⟩
  by_contra hge
  push Not at hge
  by_cases hnil : α'.events = []
  · have hα'_eq : α' = Pattern.empty := (Pattern.eq_empty_iff α').mpr hnil
    subst hα'_eq
    have hα_nil : α = Pattern.empty := by
      rw [Pattern.isPrefixExt_iff, Pattern.toSteps_empty] at hpref
      exact (Pattern.toSteps_eq_nil_iff α).mp (List.prefix_nil.mp hpref)
    subst hα_nil
    linarith
  · have hitems_ne : α'.itemsFinset.Nonempty := by
      cases hev : α'.events with
      | nil => exact (hnil hev).elim
      | cons e es =>
        obtain ⟨x, hx⟩ := α'.nonempty_events e (by simp [hev])
        exact ⟨x, (Pattern.mem_itemsFinset_iff α' x).mpr ⟨e, by simp [hev], hx⟩⟩
    obtain ⟨xMax, hxMax_mem, hxMax_ge⟩ :=
      Finset.exists_max_image α'.itemsFinset w hitems_ne
    have hsw_le : sWeight w α' ≤ w xMax := by
      have hmx_le : mxWSeq w α' ≤ w xMax :=
        mxWSeq_le (hw xMax) fun y hy ↦ hxMax_ge y hy
      exact le_trans (sWeight_le_mxWSeq w α') hmx_le
    by_cases hxα : xMax ∈ α.itemsFinset
    · have hle : WES DB w α' ≤ wExpSupCapFreq DB w threshold α := by
        rw [wes_eq, wExpSupCapFreq_eq, wgtCapFreq_eq]
        exact mul_le_mul (expSup_le_expSupCap_of_subseq DB hpref.isSubsequence)
          (le_trans hsw_le (le_trans (weight_le_mxWSeq hxα) (le_max_right _ _)))
          (sWeight_nonneg hw α') (expSupCap_nonneg DB α)
      linarith
    · -- `xMax` appears in `α'` strictly after `α`, so every occurrence of `α'` in `S ∈ DB`
      -- gives `maxPr_S(α') ≤ maxItemProbInProj (S | α) xMax`.
      have hexp_le : expSup DB α' ≤ projItemExpSup DB α xMax := by
        rw [expSup_eq, projItemExpSup_eq]
        apply list_sum_le_sum
        intro S _
        by_cases hposS : 0 < S.maxPrSeq α'
        · have hoccS : S.OccursIn α' := (S.maxPrSeq_pos_iff α').mp hposS
          obtain ⟨ps, hproj, _⟩ := items_prefixExt_subset_union_projSeq hpref hoccS
          rw [hproj]
          obtain ⟨f, hf, hfeq, hsubf⟩ := UncertainSeq.exists_strictMono_eq_maxPrSeq hposS
          rw [← hfeq]
          -- Find an event `B` of `α'` containing `xMax` that lies in `ps`.
          obtain ⟨B, hBmem, hxB⟩ := (Pattern.mem_itemsFinset_iff α' xMax).mp hxMax_mem
          obtain ⟨idx, hidx, hBeq⟩ := List.getElem_of_mem hBmem
          -- `S.embProb α' f ≤ (S.events[f ⟨idx, hidx⟩]).prob xMax`.
          let k₀ : Fin α'.events.length := ⟨idx, hidx⟩
          have hemb_le_x : S.embProb α' f ≤ (S.events[f k₀]).prob xMax := by
            rw [S.embProb_eq]
            have h1 : ∏ k : Fin α'.events.length, (S.events[f k]).eventProb (α'.events[k]) ≤
                (S.events[f k₀]).eventProb (α'.events[k₀]) := by
              have hsub1 : ({k₀} : Finset (Fin α'.events.length)) ⊆ Finset.univ :=
                Finset.subset_univ _
              simpa using finset_prod_le_prod_sub hsub1
                (fun k ↦ (S.events[f k]).eventProb (α'.events[k]))
                (fun k _ ↦ (S.events[f k]).eventProb_nonneg _)
                (fun k _ ↦ (S.events[f k]).eventProb_le_one _)
            have h2 : (S.events[f k₀]).eventProb (α'.events[k₀]) ≤
                (S.events[f k₀]).prob xMax := by
              have hBeq' : α'.events[k₀] = B := hBeq
              rw [hBeq']
              simpa using (S.events[f k₀]).eventProb_anti (Finset.singleton_subset_iff.mpr hxB)
            exact le_trans h1 h2
          -- Show `(S.events[f k₀]).prob xMax ≤ maxItemProbInProj ps xMax`.
          have hprob_le_ps :
              (S.events[f k₀]).prob xMax ≤ maxItemProbInProj ps xMax := by
            by_cases hαnil : α.events = []
            · have hα_eq : α = Pattern.empty := (Pattern.eq_empty_iff α).mpr hαnil
              rw [hα_eq, projSeq_empty] at hproj
              have hps_eq := Option.some.inj hproj
              rw [← hps_eq]
              exact suffixEvent_le_maxItemProbInProj (ps := ⟨UncertainEvent.empty, S.events⟩)
                (List.getElem_mem _) xMax
            · have hαne : α.Nonempty := (Pattern.nonempty_iff α).mpr hαnil
              obtain ⟨tα, htα, hpartα, hsufα, hminα⟩ := projSeq_spec_nonempty hαne hproj
              obtain ⟨init, tail, last, last', hαev, hα'ev, hsub_l, hgt⟩ :=
                events_split_of_prefixExt hαne hpref
              have hlen_le : α.events.length ≤ α'.events.length := by
                rw [hαev, hα'ev]; simp
              have hlen_pos : 0 < α.events.length := List.length_pos_iff.mpr hαnil
              let fα : Fin α.events.length → Fin S.events.length :=
                fun k ↦ f ⟨k.val, lt_of_lt_of_le k.isLt hlen_le⟩
              have hfα : StrictMono fα := fun i j hij ↦ hf hij
              have hsubα : ∀ k, α.events[k] ⊆ (S.events[fα k]).items := fun k ↦ by
                have hk : α.events[k] ⊆ α'.events[k.val]'(lt_of_lt_of_le k.isLt hlen_le) := by
                  by_cases hlt_k : k.val < init.length
                  · have h1 : α.events[k.val]'k.isLt = init[k.val]'hlt_k := by
                      simp [hαev, List.getElem_append_left hlt_k]
                    have h2 : α'.events[k.val]'(lt_of_lt_of_le k.isLt hlen_le) =
                        init[k.val]'hlt_k := by
                      simp [hα'ev, List.append_assoc, List.getElem_append_left hlt_k]
                    change α.events[k.val]'k.isLt ⊆ _
                    rw [h1, h2]
                  · have hkeq : k.val = init.length := by
                      have hlen1 : α.events.length = init.length + 1 := by
                        rw [hαev, List.length_append, List.length_singleton]
                      have hklt := k.isLt
                      omega
                    have h1 : α.events[k.val]'k.isLt = last := by simp [hαev, hkeq]
                    have h2 : α'.events[k.val]'(lt_of_lt_of_le k.isLt hlen_le) = last' := by
                      simp [hα'ev, List.append_assoc, hkeq]
                    change α.events[k.val]'k.isLt ⊆ _
                    rw [h1, h2]; exact hsub_l
                exact Finset.Subset.trans hk (hsubf ⟨k.val, lt_of_lt_of_le k.isLt hlen_le⟩)
              have htα_le :
                  tα ≤ (fα ⟨α.events.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩).val :=
                hminα fα hfα hsubα
              have hidx_last : α.events.length - 1 = init.length := by
                rw [hαev, List.length_append, List.length_singleton]; omega
              have hnot_init : ¬ idx < init.length := by
                intro hlt_i
                have hBinit : B ∈ α.events := by
                  rw [← hBeq]
                  simp only [hα'ev, List.append_assoc, List.getElem_append_left hlt_i]
                  rw [hαev]
                  exact List.mem_append_left _ (List.getElem_mem hlt_i)
                exact hxα ((Pattern.mem_itemsFinset_iff α xMax).mpr ⟨B, hBinit, hxB⟩)
              by_cases hidx_eq : idx = init.length
              · have hBlast' : B = last' := by
                  rw [← hBeq]; simp [hα'ev, List.append_assoc, hidx_eq]
                have hxnot_last : xMax ∉ last := by
                  intro hxl
                  exact hxα ((Pattern.mem_itemsFinset_iff α xMax).mpr
                    ⟨last, by rw [hαev]; simp, hxl⟩)
                have hfi_ge : tα ≤ (f ⟨idx, hidx⟩).val := by
                  have : f ⟨idx, hidx⟩ =
                      fα ⟨α.events.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩ := by
                    simp [fα, hidx_last, hidx_eq]
                  rw [this]; exact htα_le
                rcases lt_or_eq_of_le hfi_ge with hlt_f | heq_f
                · apply suffixEvent_le_maxItemProbInProj
                  rw [hsufα]
                  exact mem_drop_of_ge' (by omega) (f ⟨idx, hidx⟩).isLt
                · apply le_trans _ (partialEvent_le_maxItemProbInProj ps xMax)
                  have hlastα_eq : α.lastEvent = some last := by
                    rw [Pattern.lastEvent_eq, hαev, List.getLast?_append_of_ne_nil _ (by simp)]
                    simp
                  have hlast_ne : last.Nonempty := α.nonempty_events last (by rw [hαev]; simp)
                  rw [hpartα last hlastα_eq hlast_ne, UncertainEvent.restrictAbove_prob]
                  have hgt_m : last.max' hlast_ne < xMax :=
                    hgt xMax (hBlast' ▸ hxB) (last.max' hlast_ne) (Finset.max'_mem last hlast_ne)
                      hxnot_last
                  simp only [hgt_m, ↓reduceIte]
                  have heq_ev : S.events[f ⟨idx, hidx⟩] = S.events[tα]'htα := by
                    change S.events[(f ⟨idx, hidx⟩).val] = S.events[tα]'htα
                    simp only [← heq_f]
                  rw [heq_ev]
              · have hidx_gt : init.length < idx := by omega
                have hinit_lt : init.length < α'.events.length := by rw [hα'ev]; simp
                have hfi_gt : tα < (f ⟨idx, hidx⟩).val := by
                  have hlt_f : (f ⟨init.length, hinit_lt⟩).val < (f ⟨idx, hidx⟩).val :=
                    hf (show (⟨init.length, hinit_lt⟩ : Fin α'.events.length) < ⟨idx, hidx⟩ from
                      hidx_gt)
                  have hfeq : f ⟨init.length, hinit_lt⟩ =
                      fα ⟨α.events.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩ := by
                    simp [fα, hidx_last]
                  rw [hfeq] at hlt_f
                  omega
                apply suffixEvent_le_maxItemProbInProj
                rw [hsufα]
                exact mem_drop_of_ge' (by omega) (f ⟨idx, hidx⟩).isLt
          exact le_trans hemb_le_x hprob_le_ps
        · have h0 : S.maxPrSeq α' = 0 := le_antisymm (not_lt.mp hposS) (S.maxPrSeq_nonneg α')
          rw [h0]
          cases projSeq S α with
          | none => exact le_refl 0
          | some ps => exact maxItemProbInProj_nonneg ps xMax
      have hfreq_xMax : threshold ≤ projItemWES DB w α xMax := by
        rw [projItemWES_eq]
        calc
          threshold ≤ WES DB w α' := hge
          _ = expSup DB α' * sWeight w α' := wes_eq DB w α'
          _ ≤ projItemExpSup DB α xMax * w xMax :=
                mul_le_mul hexp_le hsw_le (sWeight_nonneg hw α')
                  (le_trans (expSup_nonneg DB α') hexp_le)
      -- Also `xMax ∈ projDBItems DB α` whenever `0 < expSup DB α'`.
      by_cases hexp_pos : 0 < expSup DB α'
      · obtain ⟨S, hS, hSocc⟩ := exists_occursIn_of_expSup_pos hexp_pos
        obtain ⟨ps, hproj, hsub⟩ := items_prefixExt_subset_union_projSeq hpref hSocc
        have hx_ps : xMax ∈ ps.itemsFinset := by
          have := hsub hxMax_mem
          rw [Finset.mem_union] at this
          exact this.resolve_left hxα
        have hx_db : xMax ∈ projDBItems DB α :=
          (mem_projDBItems_iff DB α xMax).mpr ⟨S, hS, ps, hproj, hx_ps⟩
        have hle : WES DB w α' ≤ wExpSupCapFreq DB w threshold α := by
          rw [wes_eq, wExpSupCapFreq_eq, wgtCapFreq_eq]
          exact mul_le_mul (expSup_le_expSupCap_of_subseq DB hpref.isSubsequence)
            (le_trans hsw_le (le_trans (weight_le_mxWDBFreq hx_db hfreq_xMax) (le_max_left _ _)))
            (sWeight_nonneg hw α') (expSupCap_nonneg DB α)
        linarith
      · have h0 : expSup DB α' = 0 := le_antisymm (not_lt.mp hexp_pos) (expSup_nonneg DB α')
        have hwes0 : WES DB w α' = 0 := by rw [wes_eq, h0, zero_mul]
        have hcap_nonneg : 0 ≤ wExpSupCapFreq DB w threshold α := by
          rw [wExpSupCapFreq_eq, wgtCapFreq_eq]
          exact mul_nonneg (expSupCap_nonneg DB α)
            (le_trans (mxWDBFreq_nonneg DB w threshold α) (le_max_left _ _))
        linarith

/-! ### Unweighted Specialization (Section 3, `main.tex:253`, Section 4, `main.tex:532`) -/

/-- Setting all item weights to `1` specializes weighted expected support and its upper bound
`wExpSup^{cap}` back to unweighted `expSup` and `expSup^{cap}` for every nonempty pattern. -/
public theorem unweighted_specialization (DB : UncertainDB ι) {α : Pattern ι} (hα : α.Nonempty) :
    sWeight (fun _ : ι ↦ (1 : ℝ)) α = 1 ∧
      WES DB (fun _ : ι ↦ (1 : ℝ)) α = expSup DB α ∧
      wgtCap DB (fun _ : ι ↦ (1 : ℝ)) α = 1 ∧
      wExpSupCap DB (fun _ : ι ↦ (1 : ℝ)) α = expSupCap DB α := by
  have hsw : sWeight (fun _ : ι ↦ (1 : ℝ)) α = 1 := by
    rw [sWeight_eq]
    have hlen_pos : (0 : ℝ) < (α.itemLength : ℝ) :=
      Nat.cast_pos.mpr ((Pattern.itemLength_pos_iff α).mpr hα)
    have hnum : (α.events.map (fun e ↦ ∑ _i ∈ e, (1 : ℝ))).sum = (α.itemLength : ℝ) := by
      rw [Pattern.itemLength_eq]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      induction α.events with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    rw [hnum, div_self (ne_of_gt hlen_pos)]
  have hwes : WES DB (fun _ : ι ↦ (1 : ℝ)) α = expSup DB α := by
    rw [wes_eq, hsw, mul_one]
  have hmxS : mxWSeq (fun _ : ι ↦ (1 : ℝ)) α = 1 := by
    apply le_antisymm
    · exact mxWSeq_le zero_le_one fun _ _ ↦ le_refl 1
    · cases hev : α.events with
      | nil => exact ((Pattern.nonempty_iff α).mp hα hev).elim
      | cons e es =>
        obtain ⟨x, hx⟩ := α.nonempty_events e (by simp [hev])
        exact weight_le_mxWSeq (w := fun _ : ι ↦ (1 : ℝ))
          ((Pattern.mem_itemsFinset_iff α x).mpr ⟨e, by simp [hev], hx⟩)
  have hmxD : mxWDB DB (fun _ : ι ↦ (1 : ℝ)) α ≤ 1 :=
    mxWDB_le zero_le_one fun _ _ ↦ le_refl 1
  have hwgt : wgtCap DB (fun _ : ι ↦ (1 : ℝ)) α = 1 := by
    rw [wgtCap_eq, hmxS, max_eq_right hmxD]
  have hwcap : wExpSupCap DB (fun _ : ι ↦ (1 : ℝ)) α = expSupCap DB α := by
    rw [wExpSupCap_eq, hwgt, mul_one]
  exact ⟨hsw, hwes, hwgt, hwcap⟩

end LinearOrder

end Lemma1

/-! ### Counterexamples and Sharpness Witnesses (`## Formalization Notes`) -/

section Counterexamples

/-- Helper building a single-item uncertain event `(i : p)` with `0 ≤ p ≤ 1`. -/
private noncomputable def mkSingleEvent (i : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    UncertainEvent ℕ where
  prob := Finsupp.single i p
  prob_nonneg j := by
    by_cases h : i = j
    · subst h; simpa using hp0
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
  prob_le_one j := by
    by_cases h : i = j
    · subst h; simpa using hp1
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; exact zero_le_one

private theorem mkSingleEvent_prob_self (i : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (mkSingleEvent i p hp0 hp1).prob i = p := by
  simp [mkSingleEvent]

private theorem mkSingleEvent_items_of_pos (i : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (mkSingleEvent i p (le_of_lt hp0) hp1).items = {i} := by
  ext j
  rw [← UncertainEvent.prob_pos_iff, Finset.mem_singleton]
  by_cases h : i = j
  · subst h; simp [mkSingleEvent, hp0]
  · simp [mkSingleEvent, Finsupp.single_eq_of_ne (Ne.symm h), Ne.symm h]

private theorem mxWSeq_singleton_le {w : ℕ → ℝ} {a : ℕ} {B : ℝ} (hB : 0 ≤ B) (hw : w a ≤ B) :
    mxWSeq w (Pattern.singleton a) ≤ B := by
  apply mxWSeq_le hB
  intro j hj
  rw [Pattern.mem_itemsFinset_iff] at hj
  rcases hj with ⟨e, he, hje⟩
  simp only [Pattern.events_singleton, List.mem_singleton] at he
  subst he
  rw [Finset.mem_singleton] at hje
  subst hje
  exact hw

private theorem mxWDB_singleton_le_of_all_le {S : UncertainSeq ℕ} {w : ℕ → ℝ} {a : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (hpart_le : ∀ t (ht : t < S.events.length) i, i ∈ (S.events[t]'ht).items → a < i → w i ≤ B)
    (hsuf_le : ∀ t, t < S.events.length → ∀ e ∈ S.events.drop (t + 1), ∀ i ∈ e.items, w i ≤ B) :
    mxWDB [S] w (Pattern.singleton a) ≤ B := by
  apply mxWDB_le hB
  intro i hi
  rw [mem_projDBItems_iff] at hi
  obtain ⟨S', hS', ps, hps, hips⟩ := hi
  simp only [List.mem_singleton] at hS'
  subst hS'
  have hαne : (Pattern.singleton a).Nonempty := by rw [Pattern.nonempty_iff]; simp
  obtain ⟨t, ht, hpart, hsuf, _⟩ := projSeq_spec_nonempty hαne hps
  have hlast : (Pattern.singleton a).lastEvent = some {a} := by simp [Pattern.lastEvent_eq]
  have hpart_eq := hpart {a} hlast (Finset.singleton_nonempty a)
  rw [ProjectedSeq.mem_itemsFinset_iff] at hips
  rcases hips with hp | ⟨e, he, hie⟩
  · rw [hpart_eq, UncertainEvent.mem_items_restrictAbove] at hp
    have hmax : ({a} : Finset ℕ).max' (Finset.singleton_nonempty a) = a := by simp
    rw [hmax] at hp
    exact hpart_le t ht i hp.1 hp.2
  · rw [hsuf] at he
    exact hsuf_le t ht e he i hie

private theorem counterexample_wgtCap_one_le :
    let e0 : UncertainEvent ℕ := mkSingleEvent 0 1 (by norm_num) (by norm_num)
    let e1 : UncertainEvent ℕ := mkSingleEvent 1 1 (by norm_num) (by norm_num)
    let w : ℕ → ℝ := fun i ↦ if i = 0 then 1 else (1 / 5 : ℝ)
    wgtCap [⟨[e0, e1]⟩] w (Pattern.singleton 1) ≤ 1 / 5 := by
  let e0 : UncertainEvent ℕ := mkSingleEvent 0 1 (by norm_num) (by norm_num)
  let e1 : UncertainEvent ℕ := mkSingleEvent 1 1 (by norm_num) (by norm_num)
  let S : UncertainSeq ℕ := ⟨[e0, e1]⟩
  let w : ℕ → ℝ := fun i ↦ if i = 0 then 1 else (1 / 5 : ℝ)
  have he0_items : e0.items = {0} := mkSingleEvent_items_of_pos 0 (by norm_num) (by norm_num)
  have he1_items : e1.items = {1} := mkSingleEvent_items_of_pos 1 (by norm_num) (by norm_num)
  have hmxDB_le : mxWDB [S] w (Pattern.singleton 1) ≤ 1 / 5 := by
    apply mxWDB_singleton_le_of_all_le (by norm_num)
    · intro t ht i hi hgt
      have ht01 : t = 0 ∨ t = 1 := by have : t < 2 := ht; omega
      rcases ht01 with rfl | rfl
      · have h0 : i ∈ ({0} : Finset ℕ) := by simpa [S, he0_items] using hi
        simp at h0; omega
      · have h1 : i ∈ ({1} : Finset ℕ) := by simpa [S, he1_items] using hi
        simp at h1; omega
    · intro t ht e he i hie
      have ht01 : t = 0 ∨ t = 1 := by have : t < 2 := ht; omega
      rcases ht01 with rfl | rfl
      · simp only [S, List.drop_succ_cons, List.drop_zero, List.mem_singleton] at he
        subst he
        rw [he1_items, Finset.mem_singleton] at hie
        subst hie
        simp [w]
      · simp [S] at he
  have hmxSeq_le : mxWSeq w (Pattern.singleton 1) ≤ 1 / 5 :=
    mxWSeq_singleton_le (by norm_num) (by simp [w])
  dsimp only
  rw [wgtCap_eq]
  exact max_le hmxDB_le hmxSeq_le

/-- **Case-1 counterexample to literal Lemma 3 (`\label{lem:mw}`, `main.tex:282-287`) for general
supersequences**: on a 1-sequence database `DB = [⟨(0 : 1), (1 : 1)⟩]` with weights in `(0, 1]`
(`w(0) = 1`, `w(1) = 1/5`), for `α = ⟨(1)⟩` and supersequence `α' = ⟨(0), (1)⟩`, `α ⊆ α'` and
`α'` occurs in `DB` with probability `1`, yet `wgt^{cap}(α) = 1/5 < 3/5 = sWeight(α')` and
`wgt^{cap}(α) = 1/5 < 1 = wgt^{cap}(α')`. -/
public theorem lemma_mw_literal_false_superseq :
    ∃ (DB : UncertainDB ℕ) (w : ℕ → ℝ) (α α' : Pattern ℕ),
      (∀ i, 0 < w i ∧ w i ≤ 1) ∧
      α.Nonempty ∧ α'.Nonempty ∧
      α.IsSubsequence α' ∧
      (∃ S ∈ DB, S.OccursIn α') ∧
      wgtCap DB w α < sWeight w α' ∧
      wgtCap DB w α < wgtCap DB w α' := by
  let e0 : UncertainEvent ℕ := mkSingleEvent 0 1 (by norm_num) (by norm_num)
  let e1 : UncertainEvent ℕ := mkSingleEvent 1 1 (by norm_num) (by norm_num)
  let S : UncertainSeq ℕ := ⟨[e0, e1]⟩
  let DB : UncertainDB ℕ := [S]
  let w : ℕ → ℝ := fun i ↦ if i = 0 then 1 else (1 / 5 : ℝ)
  let α : Pattern ℕ := Pattern.singleton 1
  let α' : Pattern ℕ := ⟨[{0}, {1}], by simp⟩
  have hw : ∀ i, 0 < w i ∧ w i ≤ 1 := fun i ↦ by
    by_cases h : i = 0 <;> simp only [w, h, ↓reduceIte] <;> constructor <;> norm_num
  have hsub : α.IsSubsequence α' := by
    rw [Pattern.isSubsequence_iff]
    simp only [α, α', Pattern.events_singleton]
    exact List.SublistForall₂.cons_right
      (List.SublistForall₂.cons Finset.Subset.rfl List.SublistForall₂.nil)
  have he0_items : e0.items = {0} := mkSingleEvent_items_of_pos 0 (by norm_num) (by norm_num)
  have he1_items : e1.items = {1} := mkSingleEvent_items_of_pos 1 (by norm_num) (by norm_num)
  have hocc' : S.OccursIn α' := by
    rw [UncertainSeq.occursIn_iff_sublistForall₂]
    exact List.SublistForall₂.cons (by simp [he0_items])
      (List.SublistForall₂.cons (by simp [he1_items]) List.SublistForall₂.nil)
  have hwgt_α : wgtCap DB w α ≤ 1 / 5 := counterexample_wgtCap_one_le
  have hsw_α' : sWeight w α' = 3 / 5 := by
    rw [sWeight_eq]
    have hlen : α'.itemLength = 2 := by rw [Pattern.itemLength_eq]; simp [α']
    rw [hlen]
    simp [α', w]
    norm_num
  have hwgt_α' : 1 ≤ wgtCap DB w α' := by
    rw [wgtCap_eq]
    have h0mem : (0 : ℕ) ∈ α'.itemsFinset :=
      (Pattern.mem_itemsFinset_iff α' 0).mpr ⟨{0}, by simp [α'], by simp⟩
    have hw0 : w 0 = 1 := by simp [w]
    exact le_trans (hw0 ▸ weight_le_mxWSeq h0mem) (le_max_right _ _)
  exact ⟨DB, w, α, α', hw, by rw [Pattern.nonempty_iff]; simp [α],
    by rw [Pattern.nonempty_iff]; simp [α'], hsub, ⟨S, List.mem_cons_self, hocc'⟩,
    by linarith, by linarith⟩

/-- **Case-1 counterexample to literal Lemma 3 (`\label{lem:mw}`, `main.tex:282-287`) for a
non-occurring prefix extension**: on `DB = [⟨(0 : 1)⟩]` with weights `w(0) = 1/5`, `w(1) = 1`,
`α' = ⟨(0), (1)⟩` is a prefix extension of `α = ⟨(0)⟩` that does not occur in `DB`, and
`wgt^{cap}(α) = 1/5 < 3/5 = sWeight(α')`. -/
public theorem lemma_mw_literal_false_nonoccurring_prefix :
    ∃ (DB : UncertainDB ℕ) (w : ℕ → ℝ) (α α' : Pattern ℕ),
      (∀ i, 0 < w i ∧ w i ≤ 1) ∧
      α.Nonempty ∧ α'.Nonempty ∧
      α.IsPrefixExt α' ∧
      (∀ S ∈ DB, ¬ S.OccursIn α') ∧
      wgtCap DB w α < sWeight w α' := by
  let e0 : UncertainEvent ℕ := mkSingleEvent 0 1 (by norm_num) (by norm_num)
  let S : UncertainSeq ℕ := ⟨[e0]⟩
  let DB : UncertainDB ℕ := [S]
  let w : ℕ → ℝ := fun i ↦ if i = 0 then (1 / 5 : ℝ) else 1
  let α : Pattern ℕ := Pattern.singleton 0
  let α' : Pattern ℕ := α.extend ⟨.sExt, 1⟩
  have hw : ∀ i, 0 < w i ∧ w i ≤ 1 := fun i ↦ by
    by_cases h : i = 0 <;> simp only [w, h, ↓reduceIte] <;> constructor <;> norm_num
  have hpref : α.IsPrefixExt α' := Pattern.isPrefixExt_extend_sExt α 1
  have hnot_occ : ∀ S' ∈ DB, ¬ S'.OccursIn α' := by
    intro S' hS' hocc
    simp only [DB, List.mem_singleton] at hS'
    subst hS'
    obtain ⟨f, hf, _⟩ := (S.occursIn_iff_exists_strictMono α').mp hocc
    have hlen : α'.events.length = 2 := by simp [α', α]
    have h01 : (f ⟨0, by omega⟩).val < (f ⟨1, by omega⟩).val :=
      hf (show (⟨0, by omega⟩ : Fin α'.events.length) < ⟨1, by omega⟩ from Nat.zero_lt_one)
    have hlt1 : (f ⟨1, by omega⟩).val < 1 := (f ⟨1, by omega⟩).isLt
    omega
  have he0_items : e0.items = {0} := mkSingleEvent_items_of_pos 0 (by norm_num) (by norm_num)
  have hmxDB_le : mxWDB DB w α ≤ 1 / 5 := by
    apply mxWDB_singleton_le_of_all_le (by norm_num)
    · intro t ht i hi hgt
      have ht0 : t = 0 := by have : t < 1 := ht; omega
      subst ht0
      have h0 : i ∈ ({0} : Finset ℕ) := by simpa [S, he0_items] using hi
      simp at h0; omega
    · intro t ht e he
      have ht0 : t = 0 := by have : t < 1 := ht; omega
      subst ht0
      simp [S] at he
  have hwgt_α : wgtCap DB w α ≤ 1 / 5 := by
    rw [wgtCap_eq]
    exact max_le hmxDB_le (mxWSeq_singleton_le (by norm_num) (by simp [w]))
  have hsw_α' : sWeight w α' = 3 / 5 := by
    rw [sWeight_eq]
    have hlen : α'.itemLength = 2 := by rw [Pattern.itemLength_eq]; simp [α', α]
    rw [hlen]
    simp [α', α, w]
    norm_num
  exact ⟨DB, w, α, α', hw, by rw [Pattern.nonempty_iff]; simp [α],
    Pattern.extend_nonempty α _, hpref, hnot_occ, by linarith⟩

/-- **Case-1 counterexample to literal Lemma 4 (`\label{lem:wescap,lemma_pruning}`,
`main.tex:307-314`) for general supersequences**: on `DB = [⟨(0 : 1), (1 : 1)⟩]` with weights
`w(0) = 1`, `w(1) = 1/5` and threshold `minWES = 1/2`, `α = ⟨(1)⟩` is a subsequence of
`α' = ⟨(0), (1)⟩`, `wExpSup^{cap}(α) = 1/5 < 1/2`, yet `WES(α') = 3/5 ≥ 1/2`. -/
public theorem lemma_pruning_literal_false_superseq :
    ∃ (DB : UncertainDB ℕ) (w : ℕ → ℝ) (α α' : Pattern ℕ) (threshold : ℝ),
      (∀ i, 0 < w i ∧ w i ≤ 1) ∧
      0 < threshold ∧
      α.Nonempty ∧ α'.Nonempty ∧
      α.IsSubsequence α' ∧
      wExpSupCap DB w α < threshold ∧
      threshold ≤ WES DB w α' := by
  let e0 : UncertainEvent ℕ := mkSingleEvent 0 1 (by norm_num) (by norm_num)
  let e1 : UncertainEvent ℕ := mkSingleEvent 1 1 (by norm_num) (by norm_num)
  let S : UncertainSeq ℕ := ⟨[e0, e1]⟩
  let DB : UncertainDB ℕ := [S]
  let w : ℕ → ℝ := fun i ↦ if i = 0 then 1 else (1 / 5 : ℝ)
  let α : Pattern ℕ := Pattern.singleton 1
  let α' : Pattern ℕ := ⟨[{0}, {1}], by simp⟩
  have hw : ∀ i, 0 < w i ∧ w i ≤ 1 := fun i ↦ by
    by_cases h : i = 0 <;> simp only [w, h, ↓reduceIte] <;> constructor <;> norm_num
  have hsub : α.IsSubsequence α' := by
    rw [Pattern.isSubsequence_iff]
    simp only [α, α', Pattern.events_singleton]
    exact List.SublistForall₂.cons_right
      (List.SublistForall₂.cons Finset.Subset.rfl List.SublistForall₂.nil)
  have hwgt_α : wgtCap DB w α ≤ 1 / 5 := counterexample_wgtCap_one_le
  have hexpCap_le : expSupCap DB α ≤ 1 := by
    have hαne : α.Nonempty := by rw [Pattern.nonempty_iff]; simp [α]
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((Pattern.lastStep?_isSome_iff α).mpr hαne)
    rw [expSupCap_eq_of_lastStep hs]
    have hsum_le : (DB.map (fun S' ↦ maxProbInProjOpt S' α.init s)).sum ≤ 1 := by
      simp [DB, maxProbInProjOpt_le_one]
    calc
      maxPr DB α.init * (DB.map (fun S' ↦ maxProbInProjOpt S' α.init s)).sum
          ≤ 1 * 1 := mul_le_mul (maxPr_le_one DB α.init) hsum_le
            (List.sum_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨S', _, rfl⟩
              exact maxProbInProjOpt_nonneg S' α.init s)
            zero_le_one
      _ = 1 := mul_one 1
  have hwcap_α : wExpSupCap DB w α ≤ 1 / 5 := by
    rw [wExpSupCap_eq]
    calc
      expSupCap DB α * wgtCap DB w α
          ≤ 1 * (1 / 5) := mul_le_mul hexpCap_le hwgt_α (wgtCap_nonneg DB w α) zero_le_one
      _ = 1 / 5 := one_mul _
  have hexp_α' : 1 ≤ expSup DB α' := by
    rw [expSup_eq]
    simp only [DB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    let f : Fin α'.events.length → Fin S.events.length := id
    have hf : StrictMono f := fun a b hab ↦ hab
    have hemb : S.embProb α' f = 1 := by
      rw [S.embProb_eq]
      change ∏ k : Fin 2, (S.events[f k]).eventProb (α'.events[k]) = 1
      rw [Fin.prod_univ_two]
      change e0.eventProb {0} * e1.eventProb {1} = 1
      rw [UncertainEvent.eventProb_singleton, UncertainEvent.eventProb_singleton,
        mkSingleEvent_prob_self, mkSingleEvent_prob_self, mul_one]
    linarith [S.embProb_le_maxPrSeq α' hf]
  have hsw_α' : sWeight w α' = 3 / 5 := by
    rw [sWeight_eq]
    have hlen : α'.itemLength = 2 := by rw [Pattern.itemLength_eq]; simp [α']
    rw [hlen]; simp [α', w]; norm_num
  have hwes_α' : 3 / 5 ≤ WES DB w α' := by
    rw [wes_eq, hsw_α']; linarith
  exact ⟨DB, w, α, α', (1 / 2 : ℝ), hw, by norm_num,
    by rw [Pattern.nonempty_iff]; simp [α], by rw [Pattern.nonempty_iff]; simp [α'],
    hsub, by linarith, by linarith⟩

/-- **Non-anti-monotonicity of `WES`** (Section 3, `main.tex:266`): extending a sequence with a
higher-weight item can strictly increase `WES`, even for a prefix extension. -/
public theorem wes_not_antitone :
    ∃ (DB : UncertainDB ℕ) (w : ℕ → ℝ) (α α' : Pattern ℕ),
      (∀ i, 0 < w i ∧ w i ≤ 1) ∧
      α.Nonempty ∧ α'.Nonempty ∧
      α.IsPrefixExt α' ∧
      WES DB w α < WES DB w α' := by
  let e0 : UncertainEvent ℕ := mkSingleEvent 0 1 (by norm_num) (by norm_num)
  let e1 : UncertainEvent ℕ := mkSingleEvent 1 1 (by norm_num) (by norm_num)
  let S : UncertainSeq ℕ := ⟨[e0, e1]⟩
  let DB : UncertainDB ℕ := [S]
  let w : ℕ → ℝ := fun i ↦ if i = 0 then (1 / 5 : ℝ) else 1
  let α : Pattern ℕ := Pattern.singleton 0
  let α' : Pattern ℕ := α.extend ⟨.sExt, 1⟩
  have hw : ∀ i, 0 < w i ∧ w i ≤ 1 := fun i ↦ by
    by_cases h : i = 0 <;> simp only [w, h, ↓reduceIte] <;> constructor <;> norm_num
  have hpref : α.IsPrefixExt α' := Pattern.isPrefixExt_extend_sExt α 1
  have hexp_α : expSup DB α ≤ 1 := by
    rw [expSup_eq]
    simp only [DB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact S.maxPrSeq_le_one α
  have hsw_α : sWeight w α = 1 / 5 := by
    rw [sWeight_eq]; simp [α, w]
  have hwes_α : WES DB w α ≤ 1 / 5 := by
    rw [wes_eq, hsw_α]; linarith
  have hexp_α' : 1 ≤ expSup DB α' := by
    rw [expSup_eq]
    simp only [DB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hα'ev : α'.events = [{0}, {1}] := by simp [α', α]
    have hlen : α'.events.length = 2 := by rw [hα'ev]; rfl
    let f : Fin α'.events.length → Fin S.events.length :=
      fun k ↦ ⟨k.val, by have hk : k.val < 2 := hlen ▸ k.isLt; simpa [S] using hk⟩
    have hf : StrictMono f := fun a b hab ↦ hab
    have hemb : S.embProb α' f = 1 := by
      rw [S.embProb_eq]
      rw [← Equiv.prod_comp (finCongr hlen).symm, Fin.prod_univ_two]
      have h0 : (S.events[f ((finCongr hlen).symm 0)]).eventProb
          (α'.events[(finCongr hlen).symm 0]) = 1 := by
        have hv : α'.events[(finCongr hlen).symm 0] = {0} := by
          change α'.events[0]'(by omega) = {0}; simp [hα'ev]
        have hs0 : S.events[f ((finCongr hlen).symm 0)] = e0 := rfl
        rw [hv, hs0, UncertainEvent.eventProb_singleton, mkSingleEvent_prob_self]
      have h1 : (S.events[f ((finCongr hlen).symm 1)]).eventProb
          (α'.events[(finCongr hlen).symm 1]) = 1 := by
        have hv : α'.events[(finCongr hlen).symm 1] = {1} := by
          change α'.events[1]'(by omega) = {1}; simp [hα'ev]
        have hs1 : S.events[f ((finCongr hlen).symm 1)] = e1 := rfl
        rw [hv, hs1, UncertainEvent.eventProb_singleton, mkSingleEvent_prob_self]
      rw [h0, h1, mul_one]
    linarith [S.embProb_le_maxPrSeq α' hf]
  have hsw_α' : sWeight w α' = 3 / 5 := by
    rw [sWeight_eq]
    have hlen : α'.itemLength = 2 := by rw [Pattern.itemLength_eq]; simp [α', α]
    rw [hlen]; simp [α', α, w]; norm_num
  have hwes_α' : 3 / 5 ≤ WES DB w α' := by
    rw [wes_eq, hsw_α']; linarith
  exact ⟨DB, w, α, α', hw, by rw [Pattern.nonempty_iff]; simp [α],
    Pattern.extend_nonempty α _, hpref, by linarith⟩

/-- **Strict tightness of `expSup^{cap}` over `expSupport^{top}`** (Lemma 2, `main.tex:247`):
there exists a database and pattern with `expSup^{cap}(α) < expSupport^{top}_{proj}(α)`. -/
public theorem expSupCap_strictly_tighter_exists :
    ∃ (DB : UncertainDB ℕ) (α : Pattern ℕ),
      α.Nonempty ∧ expSupCap DB α < expSupportTopProj DB α := by
  let S1 : UncertainSeq ℕ := ⟨[mkSingleEvent 0 (4 / 5) (by norm_num) (by norm_num)]⟩
  let S2 : UncertainSeq ℕ := ⟨[mkSingleEvent 0 (1 / 5) (by norm_num) (by norm_num)]⟩
  let DB : UncertainDB ℕ := [S1, S2]
  let α : Pattern ℕ := Pattern.singleton 0
  have hsteps : α.toSteps = [⟨.sExt, 0⟩] := Pattern.toSteps_singleton 0
  have hlast : α.lastStep? = some ⟨.sExt, 0⟩ := by simp [Pattern.lastStep?_eq, hsteps]
  have hinit : α.init = Pattern.empty := by
    apply Pattern.toSteps_injective
    have := Pattern.toSteps_eq_init_append hlast
    rw [hsteps] at this
    simpa [Pattern.toSteps_empty] using (List.append_inj_left' this rfl).symm
  have hp1 : maxProbInProjOpt S1 Pattern.empty ⟨.sExt, 0⟩ = 4 / 5 := by
    rw [maxProbInProjOpt_of_some (projSeq_empty S1), maxProbInProj_sExt]
    simp only [S1, List.map_cons, List.map_nil, listMaxReal_cons, listMaxReal_nil,
      mkSingleEvent_prob_self]
    norm_num
  have hp2 : maxProbInProjOpt S2 Pattern.empty ⟨.sExt, 0⟩ = 1 / 5 := by
    rw [maxProbInProjOpt_of_some (projSeq_empty S2), maxProbInProj_sExt]
    simp only [S2, List.map_cons, List.map_nil, listMaxReal_cons, listMaxReal_nil,
      mkSingleEvent_prob_self]
    norm_num
  have hcap : expSupCap DB α = 1 := by
    rw [expSupCap_eq_of_lastStep hlast, hinit, maxPr_empty, one_mul]
    simp only [DB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hp1, hp2]
    norm_num
  have hphat : pHat DB Pattern.empty ⟨.sExt, 0⟩ = 4 / 5 := by
    rw [pHat_eq]
    simp only [DB, List.map_cons, List.map_nil, hp1, hp2, listMaxReal_cons, listMaxReal_nil]
    norm_num
  have hsup : projItemSupport DB Pattern.empty ⟨.sExt, 0⟩ = 2 := by
    rw [projItemSupport_eq]
    simp only [DB, List.filter_cons, List.filter_nil, hp1, hp2]
    norm_num
  have htop : expSupportTopProj DB α = 8 / 5 := by
    rw [expSupportTopProj_eq_of_lastStep hlast, hinit, maxPr_empty, one_mul, hphat, hsup]
    norm_num
  exact ⟨DB, α, by rw [Pattern.nonempty_iff]; simp [α], by linarith⟩

/-- **Existence of false-positive candidates under `wExpSup^{cap}`** (Section 3, `main.tex:320`):
there exists a pattern with `WES(α) < threshold ≤ wExpSup^{cap}(α)`, justifying the second-pass
`SupCalc` verification scan. -/
public theorem wExpSupCap_false_positive_exists :
    ∃ (DB : UncertainDB ℕ) (w : ℕ → ℝ) (α : Pattern ℕ) (threshold : ℝ),
      (∀ i, 0 < w i ∧ w i ≤ 1) ∧
      0 < threshold ∧
      α.Nonempty ∧
      WES DB w α < threshold ∧
      threshold ≤ wExpSupCap DB w α := by
  let e0 : UncertainEvent ℕ := mkSingleEvent 0 1 (by norm_num) (by norm_num)
  let e1 : UncertainEvent ℕ := mkSingleEvent 1 1 (by norm_num) (by norm_num)
  let S : UncertainSeq ℕ := ⟨[e0, e1]⟩
  let DB : UncertainDB ℕ := [S]
  let w : ℕ → ℝ := fun i ↦ if i = 0 then (1 / 5 : ℝ) else 1
  let α : Pattern ℕ := Pattern.singleton 0
  have hw : ∀ i, 0 < w i ∧ w i ≤ 1 := fun i ↦ by
    by_cases h : i = 0 <;> simp only [w, h, ↓reduceIte] <;> constructor <;> norm_num
  have hwes_α : WES DB w α ≤ 1 / 5 := by
    rw [wes_eq, sWeight_eq, expSup_eq]
    simp only [DB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, α,
      Pattern.events_singleton, Finset.sum_singleton, Pattern.itemLength_singleton, Nat.cast_one,
      div_one]
    have hw0 : w 0 = 1 / 5 := by simp [w]
    rw [hw0]
    linarith [S.maxPrSeq_le_one (Pattern.singleton 0)]
  have hsteps : α.toSteps = [⟨.sExt, 0⟩] := Pattern.toSteps_singleton 0
  have hlast : α.lastStep? = some ⟨.sExt, 0⟩ := by simp [Pattern.lastStep?_eq, hsteps]
  have hinit : α.init = Pattern.empty := by
    apply Pattern.toSteps_injective
    have := Pattern.toSteps_eq_init_append hlast
    rw [hsteps] at this
    simpa [Pattern.toSteps_empty] using (List.append_inj_left' this rfl).symm
  have hexpCap : 1 ≤ expSupCap DB α := by
    rw [expSupCap_eq_of_lastStep hlast, hinit, maxPr_empty, one_mul]
    simp only [DB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [maxProbInProjOpt_of_some (projSeq_empty S), maxProbInProj_sExt]
    have hmem : (1 : ℝ) ∈ S.events.map (fun e ↦ e.prob 0) :=
      List.mem_map.mpr ⟨e0, List.mem_cons_self, mkSingleEvent_prob_self 0 1 _ _⟩
    exact le_listMaxReal hmem
  have hwgt : 1 ≤ wgtCap DB w α := by
    have he0_items : e0.items = {0} := mkSingleEvent_items_of_pos 0 (by norm_num) (by norm_num)
    have he1_items : e1.items = {1} := mkSingleEvent_items_of_pos 1 (by norm_num) (by norm_num)
    have hocc : S.OccursIn α := by
      rw [UncertainSeq.occursIn_iff_sublistForall₂]
      simp only [α, Pattern.events_singleton, S]
      exact List.SublistForall₂.cons (by simp [he0_items]) List.SublistForall₂.nil
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp ((projSeq_isSome_iff S α).mpr hocc)
    have hαne : α.Nonempty := by rw [Pattern.nonempty_iff]; simp [α]
    obtain ⟨t, _, _, hsuf, hmin⟩ := projSeq_spec_nonempty hαne hps
    have ht0 : t = 0 := by
      let f : Fin α.events.length → Fin S.events.length := fun _ ↦ ⟨0, by simp [S]⟩
      have hlenα : α.events.length = 1 := by simp [α]
      have hf : StrictMono f := fun a b hab ↦ by
        have ha : a.val < 1 := by have := a.isLt; omega
        have hb : b.val < 1 := by have := b.isLt; omega
        have hlt : a.val < b.val := hab
        omega
      have hsubf : ∀ k, α.events[k] ⊆ (S.events[f k]).items := fun k ↦ by
        have hk0 : k.val = 0 := by have := k.isLt; omega
        have hk : k = ⟨0, by simp [α]⟩ := Fin.ext hk0
        subst hk
        simp [α, f, S, he0_items]
      have hle := hmin f hf hsubf
      have hf0 : (f ⟨α.events.length - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).val = 0 := rfl
      omega
    have h1_mem : (1 : ℕ) ∈ ps.itemsFinset := by
      rw [ProjectedSeq.mem_itemsFinset_iff]
      right
      rw [hsuf, ht0]
      exact ⟨e1, by simp [S], by simp [he1_items]⟩
    have h1_db : (1 : ℕ) ∈ projDBItems DB α :=
      (mem_projDBItems_iff DB α 1).mpr ⟨S, List.mem_cons_self, ps, hps, h1_mem⟩
    have hw1 : w 1 = 1 := by simp [w]
    rw [wgtCap_eq]
    exact le_trans (hw1 ▸ weight_le_mxWDB h1_db) (le_max_left _ _)
  have hwcap : 1 ≤ wExpSupCap DB w α := by
    rw [wExpSupCap_eq]
    calc
      (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ expSupCap DB α * wgtCap DB w α :=
            mul_le_mul hexpCap hwgt zero_le_one (expSupCap_nonneg DB α)
  exact ⟨DB, w, α, (1 / 2 : ℝ), hw, by norm_num, by rw [Pattern.nonempty_iff]; simp [α],
    by linarith, by linarith⟩

end Counterexamples

end Papers.arxiv_2404_01347
