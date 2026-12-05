module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert P. Streit, Vijay K. Garg, "The
   Polymatroid Representation of a Greedoid, and Associated Galois Connections",
   arXiv:2411.15363, https://arxiv.org/abs/2411.15363. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15363.CounterexampleBase
import Papers.arxiv_2411_15363.AlignmentOptimism
import Mathlib.Tactic.Linarith

/-!
# Appendix B Counterexample for Streit–Garg (arXiv:2411.15363)

This module formalizes Appendix B (`app:local-augmentation`) of
*The Polymatroid Representation of a Greedoid, and Associated Galois Connections*
(`arXiv:2411.15363`) under standard Lean axioms: the construction of a normal, optimistic local
poset greedoid on the 12-letter alphabet `CexLetter` (built on the 9-vertex, 12-edge graph of
Figure 7 in `CounterexampleBase`) that admits no aligned polymatroid representation.

## Main declarations

- `cexLang0`, `cexGreedoid0`, `cexLangA`, `cexWords`, `counterexampleGreedoid`: the greedoid `Λ`
  (Claim 1).
- `counterexampleGreedoid_isLocalPoset`: `Λ` is a local poset greedoid (Claim 2).
- `counterexampleGreedoid_greedoidRank`, `counterexampleGreedoid_isNormal`,
  `counterexampleGreedoid_isOptimistic`: `Λ` has rank 6, is normal, and is optimistic (Claim 3).
- `counterexampleGreedoid_not_isAlignedRep`, `exists_optimistic_localPoset_no_alignedRep`:
  `Λ` has no aligned polymatroid representation (Proposition).
-/

public section

namespace Papers.arxiv_2411_15363

open PaperLib.Greedoid PaperLib.Greedoid.LanguageGreedoid

/-! ### 1. Finite Alphabet Helpers -/

private theorem cexEdges_of_mem_setY {y : CexLetter} (hy : y ∈ setY) :
    cexEdges y = {.p, .q, .r} := by
  revert hy; cases y <;> decide

private theorem eq_of_mem_cexEdges_singleton {x z : CexLetter} {e : CexEdge}
    (hxY : x ∉ setY) (he : cexEdges x = {e}) (hez : e ∈ cexEdges z) : z = x := by
  revert hxY he hez; cases x <;> cases z <;> cases e <;> decide

private theorem notMem_setY_of_mem_setA {a : CexLetter} (ha : a ∈ setA) : a ∉ setY := by
  revert ha; cases a <;> decide

private theorem notMem_setY_of_mem_setB {b : CexLetter} (hb : b ∈ setB) : b ∉ setY := by
  revert hb; cases b <;> decide

private theorem notMem_setY_of_mem_setC {c : CexLetter} (hc : c ∈ setC) : c ∉ setY := by
  revert hc; cases c <;> decide

/-! ### 2. The Languages `Λ₀`, `Λ_A`, and `Λ` (Claim 1) -/

/-- The polymatroid language `Λ₀` represented by `f'`. -/
def cexLang0 (w : List CexLetter) : Prop :=
  w.Nodup ∧ ∀ i : Fin w.length, cexF' ((w.take (i.1 + 1)).toFinset) = (i.1 + 1 : ℝ)

/-- The polymatroid greedoid on `Λ₀`. -/
noncomputable def cexGreedoid0 : LanguageGreedoid CexLetter :=
  (integral_polymatroid_greedoid cexF'_isPolymatroidFn
    (fun X ↦ ⟨min (graphRank (X.biUnion cexEdges)) 6, cexF'_def X⟩)).choose

theorem cexGreedoid0_isPolymatroidRep : IsPolymatroidRep cexGreedoid0 cexF' :=
  (integral_polymatroid_greedoid cexF'_isPolymatroidFn
    (fun X ↦ ⟨min (graphRank (X.biUnion cexEdges)) 6, cexF'_def X⟩)).choose_spec

theorem mem_cexGreedoid0_iff (w : List CexLetter) : w ∈ cexGreedoid0.words ↔ cexLang0 w :=
  ((isPolymatroidRep_def _ _).mp cexGreedoid0_isPolymatroidRep).2 w

theorem cexLang0_length_le_six {w : List CexLetter} (hw : cexLang0 w) : w.length ≤ 6 := by
  have hval := cexGreedoid0_isPolymatroidRep.rho_toFinset ((mem_cexGreedoid0_iff w).mpr hw)
  have hle := cexF'_le_six w.toFinset
  have : (w.length : ℝ) ≤ 6 := by linarith
  exact_mod_cast this

/-- The language `Λ_A` of simple words of length `≤ 6` extending a word in `Λ₀` once `A` is
covered. -/
def cexLangA (w : List CexLetter) : Prop :=
  w.Nodup ∧ w.length ≤ 6 ∧
    ∃ (u : List CexLetter) (x : CexLetter) (v : List CexLetter),
      w = u ++ [x] ++ v ∧ cexLang0 u ∧ setA ⊆ insert x u.toFinset

/-- The combined language `Λ = Λ₀ ∪ Λ_A`. -/
def cexWords (w : List CexLetter) : Prop :=
  cexLang0 w ∨ cexLangA w

private theorem cexLangA_setA_subset {w : List CexLetter} (hw : cexLangA w) :
    setA ⊆ w.toFinset := by
  obtain ⟨_, _, u, x, v, rfl, _, hA⟩ := hw
  intro a ha
  have := hA ha
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton] at this ⊢
  tauto

private theorem cexLang0_of_disjoint_Y {w : List CexLetter} (hnd : w.Nodup)
    (hY : Disjoint w.toFinset setY) (hlen : w.length ≤ 6) : cexLang0 w := by
  refine ⟨hnd, fun ⟨i, hi⟩ ↦ ?_⟩
  have hsub : (w.take (i + 1)).toFinset ⊆ w.toFinset := by
    intro x hx; rw [List.mem_toFinset] at hx ⊢; exact List.mem_of_mem_take hx
  have hYi : Disjoint (w.take (i + 1)).toFinset setY := Finset.disjoint_of_subset_left hsub hY
  have hndi : (w.take (i + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
  have hcard : (w.take (i + 1)).toFinset.card = i + 1 := by
    rw [List.toFinset_card_of_nodup hndi, List.length_take]; omega
  rw [cexF'_eq_card_of_disjoint_Y hYi (by omega), hcard]
  push_cast; rfl

private theorem cexLangA_of_setA_subset {S : Finset CexLetter} (hA : setA ⊆ S)
    (hcard : S.card ≤ 6) : ∃ w : List CexLetter, cexLangA w ∧ w.toFinset = S := by
  let rest := (S \ setA).toList
  let w : List CexLetter := [.a1, .a2, .a3] ++ rest
  have hnd_r : rest.Nodup := Finset.nodup_toList _
  have hdisj : ∀ x ∈ ([.a1, .a2, .a3] : List CexLetter), ∀ y ∈ rest, x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    have hy' : x ∈ S \ setA := Finset.mem_toList.mp hy
    have hxA : x ∈ setA := by simp [setA_def] at hx ⊢; tauto
    exact (Finset.mem_sdiff.mp hy').2 hxA
  have hnd : w.Nodup := List.nodup_append.mpr ⟨by decide, hnd_r, hdisj⟩
  have hsupp : w.toFinset = S := by
    ext x
    simp only [w, rest, List.mem_toFinset, List.mem_append, Finset.mem_toList, Finset.mem_sdiff]
    constructor
    · rintro (hx | ⟨hx, _⟩)
      · exact hA (by simp [setA_def] at hx ⊢; tauto)
      · exact hx
    · intro hx
      by_cases hxA : x ∈ setA
      · left; simp [setA_def] at hxA ⊢; tauto
      · right; exact ⟨hx, hxA⟩
  have hlen : w.length ≤ 6 := by
    rw [← List.toFinset_card_of_nodup hnd, hsupp]; exact hcard
  have ha12 : cexLang0 [.a1, .a2] :=
    cexLang0_of_disjoint_Y (by decide) (by decide) (by decide)
  refine ⟨w, ⟨hnd, hlen, [.a1, .a2], .a3, rest, by simp [w], ha12, by decide⟩, hsupp⟩

private theorem cexLang0_subset_cexLangA {w : List CexLetter} (hw : cexLang0 w)
    (hA : setA ⊆ w.toFinset) : cexLangA w := by
  have hlen := cexLang0_length_le_six hw
  have hex : ∃ (i : ℕ) (hi : i < w.length),
      w[i] ∈ setA ∧ ∀ j (hj : j < w.length), i < j → w[j] ∉ setA := by
    have hne : (Finset.univ.filter (fun i : Fin w.length ↦ w[i.1] ∈ setA)).Nonempty := by
      have ha1 : CexLetter.a1 ∈ w := List.mem_toFinset.mp (hA (by decide))
      obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp ha1
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi.symm ▸ (by decide)⟩⟩
    let S := Finset.univ.filter (fun i : Fin w.length ↦ w[i.1] ∈ setA)
    let m := S.max' hne
    have hm : m ∈ S := Finset.max'_mem S hne
    refine ⟨m.1, m.2, (Finset.mem_filter.mp hm).2, fun j hj hlt hmem ↦ ?_⟩
    have hle : (⟨j, hj⟩ : Fin w.length) ≤ m :=
      Finset.le_max' S ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    exact Nat.not_lt.mpr hle hlt
  obtain ⟨i, hi, _, hlast⟩ := hex
  let u := w.take i
  let v := w.drop (i + 1)
  have hsplit : w = u ++ [w[i]] ++ v := by
    have h1 := List.take_append_drop (i + 1) w
    rw [List.take_succ_eq_append_getElem hi] at h1
    exact h1.symm
  have hu0 : cexLang0 u :=
    (mem_cexGreedoid0_iff u).mp
      (cexGreedoid0.mem_of_prefix (List.take_prefix i w) ((mem_cexGreedoid0_iff w).mpr hw))
  have hAsub : setA ⊆ insert w[i] u.toFinset := by
    intro a ha
    obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hA ha))
    by_cases hji : j = i
    · subst hji; rw [← hwj]; exact Finset.mem_insert_self _ _
    · have hjlt : j < i := by
        by_contra hge
        exact hlast j hj (by omega) (hwj.symm ▸ ha)
      refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr ?_)
      rw [← hwj]
      exact List.mem_iff_getElem.mpr ⟨j, by simp [u]; omega, by simp [u]⟩
  exact ⟨hw.1, hlen, u, w[i], v, hsplit, hu0, hAsub⟩

/-- **Claim 1 (`app:local-augmentation`)**: `Λ = Λ₀ ∪ Λ_A` is a language greedoid on
`CexLetter`. -/
noncomputable def counterexampleGreedoid : LanguageGreedoid CexLetter where
  words := {w | cexWords w}
  nodup := fun _ hw ↦ hw.elim (fun h ↦ h.1) (fun h ↦ h.1)
  nonempty := ⟨[], Or.inl ((mem_cexGreedoid0_iff []).mp cexGreedoid0.nil_mem)⟩
  prefix_closed := by
    intro a b hab
    rcases hab with h0 | hA
    · exact Or.inl ((mem_cexGreedoid0_iff a).mp
        (cexGreedoid0.prefix_closed ((mem_cexGreedoid0_iff (a ++ b)).mpr h0)))
    · obtain ⟨hnd, hlen, u, x, v, heq, hu0, hAsub⟩ := hA
      by_cases hale : a.length ≤ u.length
      · have hpref : a <+: u := by
          have h1 : (a ++ b).take a.length = a := by simp
          have h2 : (u ++ [x] ++ v).take a.length = u.take a.length := by
            rw [List.append_assoc, List.take_append_of_le_length hale]
          rw [heq] at h1
          rw [← h1, h2]
          exact List.take_prefix _ _
        exact Or.inl ((mem_cexGreedoid0_iff a).mp
          (cexGreedoid0.mem_of_prefix hpref ((mem_cexGreedoid0_iff u).mpr hu0)))
      · have haeq : a = u ++ [x] ++ (a.drop (u.length + 1)) := by
          have h1 : (a ++ b).take a.length = a := by simp
          have h2 : (u ++ [x] ++ v).take a.length =
              u ++ [x] ++ v.take (a.length - (u.length + 1)) := by
            rw [List.take_append]
            have htk : (u ++ [x]).take a.length = u ++ [x] :=
              List.take_of_length_le (by simp; omega)
            rw [htk]; simp
          rw [heq] at h1
          have h3 : a = u ++ [x] ++ v.take (a.length - (u.length + 1)) := h1.symm.trans h2
          have hdrop : a.drop (u.length + 1) = v.take (a.length - (u.length + 1)) := by
            conv_lhs => rw [h3]
            rw [List.drop_append_of_le_length (by simp)]
            simp
          rw [hdrop]; exact h3
        refine Or.inr ⟨(List.nodup_append.mp hnd).1, ?_, u, x, a.drop (u.length + 1), haeq,
          hu0, hAsub⟩
        simp only [List.length_append] at hlen; omega
  exchange := by
    intro β α hβ hα hlt
    rcases hα with hα0 | hαA
    · rcases hβ with hβ0 | hβA
      · obtain ⟨x, hx, hαx⟩ := cexGreedoid0.exchange
          ((mem_cexGreedoid0_iff β).mpr hβ0) ((mem_cexGreedoid0_iff α).mpr hα0) hlt
        exact ⟨x, hx, Or.inl ((mem_cexGreedoid0_iff _).mp hαx)⟩
      · by_cases hAsub : setA ⊆ α.toFinset
        · have hαA := cexLang0_subset_cexLangA hα0 hAsub
          have hcard : α.toFinset.card < β.toFinset.card := by
            rwa [List.toFinset_card_of_nodup hα0.1, List.toFinset_card_of_nodup hβA.1]
          obtain ⟨x, hxβ, hxα⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          obtain ⟨hnd, _, u, z, v, rfl, hu0, hAz⟩ := hαA
          refine ⟨x, List.mem_toFinset.mp hxβ,
            Or.inr ⟨?_, ?_, u, z, v ++ [x], by simp, hu0, hAz⟩⟩
          · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton x, fun a ha b hb ↦ by
              simp only [List.mem_singleton] at hb; subst hb
              exact fun h ↦ hxα (List.mem_toFinset.mpr (h ▸ ha))⟩
          · have := hβA.2.1
            simp only [List.length_append, List.length_singleton] at hlt ⊢; omega
        · obtain ⟨x, hxA, hxα⟩ := Finset.not_subset.mp hAsub
          have hxβ : x ∈ β := List.mem_toFinset.mp (cexLangA_setA_subset hβA hxA)
          by_cases h0 : cexLang0 (α ++ [x])
          · exact ⟨x, hxβ, Or.inl h0⟩
          · have hαlen : α.length ≤ 5 := by have := hβA.2.1; omega
            have hmr_ne : marginalReturn cexF' x α.toFinset ≠ 1 := fun hmr ↦
              h0 ((mem_cexGreedoid0_iff _).mp
                ((cexGreedoid0_isPolymatroidRep.append_singleton_mem_iff
                  ((mem_cexGreedoid0_iff α).mpr hα0) x).mpr hmr))
            have hvalα : cexF' α.toFinset = (α.length : ℝ) :=
              cexGreedoid0_isPolymatroidRep.rho_toFinset ((mem_cexGreedoid0_iff α).mpr hα0)
            have hgrα : graphRank (α.toFinset.biUnion cexEdges) = α.length := by
              rw [cexF'_def] at hvalα
              have hmin : min (graphRank (α.toFinset.biUnion cexEdges)) 6 = α.length := by
                exact_mod_cast hvalα
              omega
            have hxe : ∃ e : CexEdge, cexEdges x = {e} := by
              revert hxA; cases x <;> decide
            obtain ⟨e, he⟩ := hxe
            have hnot_in : e ∉ α.toFinset.biUnion cexEdges := by
              intro hm
              obtain ⟨z, hz, hez⟩ := Finset.mem_biUnion.mp hm
              have hzx := eq_of_mem_cexEdges_singleton (notMem_setY_of_mem_setA hxA) he hez
              exact hxα (hzx ▸ hz)
            have hreach : cexReach (α.toFinset.biUnion cexEdges) e.u e.v := by
              by_contra hnr
              have hins_bi : (insert x α.toFinset).biUnion cexEdges =
                  insert e (α.toFinset.biUnion cexEdges) := by
                rw [Finset.biUnion_insert, he, Finset.singleton_union]
              have hgr_ins :
                  graphRank ((insert x α.toFinset).biUnion cexEdges) = α.length + 1 := by
                rw [hins_bi, graphRank_insert_of_not_cexReach hnr, hgrα]
              have hval_ins : cexF' (insert x α.toFinset) = (α.length : ℝ) + 1 := by
                rw [cexF'_def, hgr_ins, Nat.min_eq_left (by omega)]
                push_cast; rfl
              apply hmr_ne
              rw [marginalReturn_def, hval_ins, hvalα]; ring
            have hA_ins : setA ⊆ insert x α.toFinset := by
              intro b hbA
              by_cases hbx : b = x
              · subst hbx; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem ?_
                have hbe : ∃ eb : CexEdge, cexEdges b = {eb} := by
                  revert hbA; cases b <;> decide
                obtain ⟨eb, heb⟩ := hbe
                have heb_mem : eb ∈ α.toFinset.biUnion cexEdges :=
                  other_A_edges_mem_of_cexReach hxA
                    (fun e' he' ↦ by
                      rw [he, Finset.mem_singleton] at he'; subst he'; exact hnot_in)
                    (fun e' he' ↦ by
                      rw [he, Finset.mem_singleton] at he'; subst he'; exact hreach)
                    b hbA hbx eb (by rw [heb]; exact Finset.mem_singleton_self _)
                obtain ⟨z, hz, hzb⟩ := Finset.mem_biUnion.mp heb_mem
                have hzb_eq :=
                  eq_of_mem_cexEdges_singleton (notMem_setY_of_mem_setA hbA) heb hzb
                exact hzb_eq ▸ hz
            refine ⟨x, hxβ, Or.inr ⟨?_, by simp; omega, α, x, [], by simp, hα0, hA_ins⟩⟩
            exact List.nodup_append.mpr ⟨hα0.1, List.nodup_singleton x, fun a ha b hb ↦ by
              simp only [List.mem_singleton] at hb; subst hb
              exact fun h ↦ hxα (List.mem_toFinset.mpr (h ▸ ha))⟩
    · have hβnd : β.Nodup := hβ.elim (fun h ↦ h.1) (fun h ↦ h.1)
      have hβlen : β.length ≤ 6 := hβ.elim cexLang0_length_le_six (fun h ↦ h.2.1)
      have hcard : α.toFinset.card < β.toFinset.card := by
        rwa [List.toFinset_card_of_nodup hαA.1, List.toFinset_card_of_nodup hβnd]
      obtain ⟨x, hxβ, hxα⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      obtain ⟨hnd, _, u, z, v, rfl, hu0, hAz⟩ := hαA
      refine ⟨x, List.mem_toFinset.mp hxβ,
        Or.inr ⟨?_, ?_, u, z, v ++ [x], by simp, hu0, hAz⟩⟩
      · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton x, fun a ha b hb ↦ by
          simp only [List.mem_singleton] at hb; subst hb
          exact fun h ↦ hxα (List.mem_toFinset.mpr (h ▸ ha))⟩
      · simp only [List.length_append, List.length_singleton] at hlt ⊢; omega

theorem mem_counterexampleGreedoid_iff (w : List CexLetter) :
    w ∈ counterexampleGreedoid.words ↔ cexWords w := by
  rfl

/-! ### 3. Local Poset Property (Claim 2), Normality, and Optimism (Claim 3) -/

/-- Any word in `Λ₀` of length `< 6` containing a letter from `Y` must contain `A`, `B`, or `C`. -/
private theorem y_in_lang0_contains_ABC {u : List CexLetter} (hu : cexLang0 u) (hlen : u.length ≤ 5)
    {y : CexLetter} (hy : y ∈ u) (hyY : y ∈ setY) :
    setA ⊆ u.toFinset ∨ setB ⊆ u.toFinset ∨ setC ⊆ u.toFinset := by
  have hne : (Finset.univ.filter (fun i : Fin u.length ↦ u[i.1] ∈ setY)).Nonempty := by
    obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp hy
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui.symm ▸ hyY⟩⟩
  let I := Finset.univ.filter (fun i : Fin u.length ↦ u[i.1] ∈ setY)
  let m := I.min' hne
  have hm : m ∈ I := Finset.min'_mem I hne
  have hmY : u[m.1] ∈ setY := (Finset.mem_filter.mp hm).2
  let p := u.take m.1
  have hpY : Disjoint p.toFinset setY := by
    rw [Finset.disjoint_left]
    intro z hz hzY
    obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    have hjm : j < m.1 := by simp [p] at hj; omega
    have hju : j < u.length := lt_trans hjm m.2
    have huj : u[j] = z := by simpa [p] using hzj
    have hle : m ≤ ⟨j, hju⟩ := Finset.min'_le I ⟨j, hju⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj.symm ▸ hzY⟩)
    exact Nat.not_lt.mpr hle hjm
  have hpm_take : u.take (m.1 + 1) = p ++ [u[m.1]] := List.take_succ_eq_append_getElem m.2
  have hval_p : cexF' p.toFinset = (m.1 : ℝ) := by
    have hndp : p.Nodup := hu.1.sublist (List.take_sublist _ _)
    have hcardp : p.toFinset.card = m.1 := by
      rw [List.toFinset_card_of_nodup hndp, List.length_take]; omega
    rw [cexF'_eq_card_of_disjoint_Y hpY (by omega), hcardp]
  have hval_pm : cexF' (insert u[m.1] p.toFinset) = (m.1 : ℝ) + 1 := by
    have hsupp : (u.take (m.1 + 1)).toFinset = insert u[m.1] p.toFinset := by
      ext z; simp [hpm_take, or_comm]
    simpa [hsupp] using hu.2 m
  have hgr_p : graphRank (p.toFinset.biUnion cexEdges) = m.1 := by
    rw [cexF'_def] at hval_p
    have : min (graphRank (p.toFinset.biUnion cexEdges)) 6 = m.1 := by exact_mod_cast hval_p
    omega
  have hgr_pm : graphRank ((insert u[m.1] p.toFinset).biUnion cexEdges) = m.1 + 1 := by
    rw [cexF'_def] at hval_pm
    have : min (graphRank ((insert u[m.1] p.toFinset).biUnion cexEdges)) 6 = m.1 + 1 := by
      exact_mod_cast hval_pm
    omega
  have hS_sub : p.toFinset.biUnion cexEdges ⊆ cycleEdges := letter_edge_subset_cycleEdges hpY
  have hy_edges : cexEdges u[m.1] = {.p, .q, .r} := cexEdges_of_mem_setY hmY
  have hbi_eq : (insert u[m.1] p.toFinset).biUnion cexEdges =
      p.toFinset.biUnion cexEdges ∪ {.p, .q, .r} := by
    rw [Finset.biUnion_insert, hy_edges, Finset.union_comm]
  by_contra hnone
  push Not at hnone
  obtain ⟨hnotA, hnotB, hnotC⟩ := hnone
  have hp_sub : p.toFinset ⊆ u.toFinset := fun z hz ↦
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  obtain ⟨a, haA, ha_not⟩ := Finset.not_subset.mp (fun h ↦ hnotA (h.trans hp_sub))
  obtain ⟨b, hbB, hb_not⟩ := Finset.not_subset.mp (fun h ↦ hnotB (h.trans hp_sub))
  obtain ⟨c, hcC, hc_not⟩ := Finset.not_subset.mp (fun h ↦ hnotC (h.trans hp_sub))
  have hexA : ∃ eA ∈ pathEdgeA, eA ∉ p.toFinset.biUnion cexEdges := by
    have : ∃ eA ∈ pathEdgeA, cexEdges a = {eA} := by revert haA; cases a <;> decide
    obtain ⟨eA, heA, haeq⟩ := this
    refine ⟨eA, heA, fun hm ↦ ?_⟩
    obtain ⟨z, hz, hze⟩ := Finset.mem_biUnion.mp hm
    have hza := eq_of_mem_cexEdges_singleton (notMem_setY_of_mem_setA haA) haeq hze
    exact ha_not (hza ▸ hz)
  have hexB : ∃ eB ∈ pathEdgeB, eB ∉ p.toFinset.biUnion cexEdges := by
    have : ∃ eB ∈ pathEdgeB, cexEdges b = {eB} := by revert hbB; cases b <;> decide
    obtain ⟨eB, heB, hbeq⟩ := this
    refine ⟨eB, heB, fun hm ↦ ?_⟩
    obtain ⟨z, hz, hze⟩ := Finset.mem_biUnion.mp hm
    have hzb := eq_of_mem_cexEdges_singleton (notMem_setY_of_mem_setB hbB) hbeq hze
    exact hb_not (hzb ▸ hz)
  have hexC : ∃ eC ∈ pathEdgeC, eC ∉ p.toFinset.biUnion cexEdges := by
    have : ∃ eC ∈ pathEdgeC, cexEdges c = {eC} := by revert hcC; cases c <;> decide
    obtain ⟨eC, heC, hceq⟩ := this
    refine ⟨eC, heC, fun hm ↦ ?_⟩
    obtain ⟨z, hz, hze⟩ := Finset.mem_biUnion.mp hm
    have hzc := eq_of_mem_cexEdges_singleton (notMem_setY_of_mem_setC hcC) hceq hze
    exact hc_not (hzc ▸ hz)
  obtain ⟨eA, hA, hAS⟩ := hexA
  obtain ⟨eB, hB, hBS⟩ := hexB
  obtain ⟨eC, hC, hCS⟩ := hexC
  have hge := graphRank_union_triangle_ge_add_two hS_sub hA hB hC hAS hBS hCS
  rw [← hbi_eq, hgr_p, hgr_pm] at hge
  omega

/-- **Claim 2 (`app:local-augmentation`)**: `counterexampleGreedoid` is a local poset greedoid. -/
theorem counterexampleGreedoid_isLocalPoset : counterexampleGreedoid.IsLocalPoset := by
  rw [LanguageGreedoid.isLocalPoset_def]
  intro u v w hu hv hw huv
  have hwlen : w.length ≤ 6 := hw.elim cexLang0_length_le_six (fun h ↦ h.2.1)
  have hucard : (u.toFinset ∪ v.toFinset).card ≤ 6 := by
    calc (u.toFinset ∪ v.toFinset).card ≤ w.toFinset.card := Finset.card_le_card huv
      _ = w.length := List.toFinset_card_of_nodup (counterexampleGreedoid.nodup hw)
      _ ≤ 6 := hwlen
  have hA_case : ∀ {x y : List CexLetter}, cexLang0 x → cexLangA y →
      (x.toFinset ∪ y.toFinset).card ≤ 6 → x.toFinset ⊆ w.toFinset →
      x.toFinset ∪ y.toFinset ∈ counterexampleGreedoid.feasibleSupports ∧
      x.toFinset ∩ y.toFinset ∈ counterexampleGreedoid.feasibleSupports := by
    intro x y hx0 hyA hxycard _
    constructor
    · obtain ⟨s, hsA, hssupp⟩ := cexLangA_of_setA_subset
        ((cexLangA_setA_subset hyA).trans Finset.subset_union_right) hxycard
      exact (counterexampleGreedoid.mem_feasibleSupports_iff).mpr ⟨s, Or.inr hsA, hssupp⟩
    · by_cases hdisj : Disjoint (x.toFinset ∩ y.toFinset) setY
      · let s := (x.toFinset ∩ y.toFinset).toList
        have hs_supp : s.toFinset = x.toFinset ∩ y.toFinset := by ext a; simp [s]
        have hs_len : s.length ≤ 6 := by
          rw [← List.toFinset_card_of_nodup (Finset.nodup_toList _), hs_supp]
          exact (Finset.card_le_card Finset.inter_subset_left).trans
            ((Finset.card_le_card Finset.subset_union_left).trans hxycard)
        exact (counterexampleGreedoid.mem_feasibleSupports_iff).mpr
          ⟨s, Or.inl (cexLang0_of_disjoint_Y (Finset.nodup_toList _) (hs_supp ▸ hdisj) hs_len),
            hs_supp⟩
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨z, hzxy, hzY⟩ := hdisj
        have hzx : z ∈ x := List.mem_toFinset.mp (Finset.mem_inter.mp hzxy).1
        have hxlen := cexLang0_length_le_six hx0
        by_cases hx6 : x.length = 6
        · have hxcard : x.toFinset.card = 6 := by
            rw [List.toFinset_card_of_nodup hx0.1, hx6]
          have hyx : y.toFinset ⊆ x.toFinset := by
            intro a ha
            have : a ∈ x.toFinset ∪ y.toFinset := Finset.mem_union_right _ ha
            have heq : x.toFinset = x.toFinset ∪ y.toFinset :=
              Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
            rw [heq]; exact this
          rw [Finset.inter_eq_right.mpr hyx]
          exact (counterexampleGreedoid.mem_feasibleSupports_iff).mpr ⟨y, Or.inr hyA, rfl⟩
        · have habc := y_in_lang0_contains_ABC hx0 (by omega) hzx hzY
          rcases habc with hAx | hBx | hCx
          · have hAinter : setA ⊆ x.toFinset ∩ y.toFinset :=
              Finset.subset_inter hAx (cexLangA_setA_subset hyA)
            have hicard : (x.toFinset ∩ y.toFinset).card ≤ 6 :=
              (Finset.card_le_card Finset.inter_subset_left).trans
                ((Finset.card_le_card Finset.subset_union_left).trans hxycard)
            obtain ⟨s, hsA, hssupp⟩ := cexLangA_of_setA_subset hAinter hicard
            exact (counterexampleGreedoid.mem_feasibleSupports_iff).mpr ⟨s, Or.inr hsA, hssupp⟩
          · exfalso
            have hsub : setA ∪ setB ∪ {z} ⊆ x.toFinset ∪ y.toFinset := by
              intro a ha
              simp only [Finset.mem_union, Finset.mem_singleton] at ha ⊢
              rcases ha with (haA | haB) | rfl
              · exact Or.inr (cexLangA_setA_subset hyA haA)
              · exact Or.inl (hBx haB)
              · exact Or.inl (List.mem_toFinset.mpr hzx)
            have hcard7 : (setA ∪ setB ∪ {z}).card = 7 := by
              revert hzY; cases z <;> decide
            have hle := Finset.card_le_card hsub
            omega
          · exfalso
            have hsub : setA ∪ setC ∪ {z} ⊆ x.toFinset ∪ y.toFinset := by
              intro a ha
              simp only [Finset.mem_union, Finset.mem_singleton] at ha ⊢
              rcases ha with (haA | haC) | rfl
              · exact Or.inr (cexLangA_setA_subset hyA haA)
              · exact Or.inl (hCx haC)
              · exact Or.inl (List.mem_toFinset.mpr hzx)
            have hcard7 : (setA ∪ setC ∪ {z}).card = 7 := by
              revert hzY; cases z <;> decide
            have hle := Finset.card_le_card hsub
            omega
  rcases hu with hu0 | huA <;> rcases hv with hv0 | hvA
  · have hLP0 : cexGreedoid0.IsLocalPoset :=
      isLocalPoset_of_isPolymatroidRep cexGreedoid0_isPolymatroidRep
    by_cases hw0 : cexLang0 w
    · have ⟨hU, hI⟩ := (LanguageGreedoid.isLocalPoset_def _).mp hLP0
        ((mem_cexGreedoid0_iff u).mpr hu0) ((mem_cexGreedoid0_iff v).mpr hv0)
        ((mem_cexGreedoid0_iff w).mpr hw0) huv
      obtain ⟨sU, hsU, hsU_eq⟩ := (cexGreedoid0.mem_feasibleSupports_iff).mp hU
      obtain ⟨sI, hsI, hsI_eq⟩ := (cexGreedoid0.mem_feasibleSupports_iff).mp hI
      exact ⟨(counterexampleGreedoid.mem_feasibleSupports_iff).mpr
               ⟨sU, Or.inl ((mem_cexGreedoid0_iff sU).mp hsU), hsU_eq⟩,
             (counterexampleGreedoid.mem_feasibleSupports_iff).mpr
               ⟨sI, Or.inl ((mem_cexGreedoid0_iff sI).mp hsI), hsI_eq⟩⟩
    · by_cases hAu : setA ⊆ u.toFinset
      · have huA' := cexLang0_subset_cexLangA hu0 hAu
        have ⟨hU, hI⟩ := hA_case hv0 huA' (by rw [Finset.union_comm]; exact hucard)
          (Finset.subset_union_right.trans huv)
        rw [Finset.union_comm, Finset.inter_comm]; exact ⟨hU, hI⟩
      · by_cases hAv : setA ⊆ v.toFinset
        · exact hA_case hu0 (cexLang0_subset_cexLangA hv0 hAv) hucard
            (Finset.subset_union_left.trans huv)
        · have hwA : cexLangA w := hw.resolve_left hw0
          have hAw : setA ⊆ w.toFinset := cexLangA_setA_subset hwA
          have hcard_w : w.toFinset.card ≤ 6 := by
            rw [List.toFinset_card_of_nodup hwA.1]; exact hwA.2.1
          have hdisj_t : ∀ {t : List CexLetter}, cexLang0 t → ¬ setA ⊆ t.toFinset →
              t.toFinset ⊆ w.toFinset → Disjoint t.toFinset setY := by
            intro t ht0 hnotAt htw
            rw [Finset.disjoint_left]
            intro z hzt hzY
            have htlen := cexLang0_length_le_six ht0
            by_cases ht6 : t.length = 6
            · have hcard_t : t.toFinset.card = 6 := by
                rw [List.toFinset_card_of_nodup ht0.1, ht6]
              have heq : t.toFinset = w.toFinset :=
                Finset.eq_of_subset_of_card_le htw (by omega)
              exact hnotAt (heq.symm ▸ hAw)
            · rcases y_in_lang0_contains_ABC ht0 (by omega)
                (List.mem_toFinset.mp hzt) hzY with hAt | hBt | hCt
              · exact hnotAt hAt
              · have hsub : setA ∪ setB ∪ {z} ⊆ w.toFinset := by
                  intro a ha; simp only [Finset.mem_union, Finset.mem_singleton] at ha ⊢
                  rcases ha with (h | h) | rfl
                  · exact hAw h
                  · exact htw (hBt h)
                  · exact htw hzt
                have h7 : (setA ∪ setB ∪ {z}).card = 7 := by revert hzY; cases z <;> decide
                have := Finset.card_le_card hsub; omega
              · have hsub : setA ∪ setC ∪ {z} ⊆ w.toFinset := by
                  intro a ha; simp only [Finset.mem_union, Finset.mem_singleton] at ha ⊢
                  rcases ha with (h | h) | rfl
                  · exact hAw h
                  · exact htw (hCt h)
                  · exact htw hzt
                have h7 : (setA ∪ setC ∪ {z}).card = 7 := by revert hzY; cases z <;> decide
                have := Finset.card_le_card hsub; omega
          have hdisjU : Disjoint (u.toFinset ∪ v.toFinset) setY :=
            Finset.disjoint_union_left.mpr
              ⟨hdisj_t hu0 hAu (Finset.subset_union_left.trans huv),
               hdisj_t hv0 hAv (Finset.subset_union_right.trans huv)⟩
          have hdisjI : Disjoint (u.toFinset ∩ v.toFinset) setY :=
            Finset.disjoint_of_subset_left
              (Finset.inter_subset_left.trans Finset.subset_union_left) hdisjU
          let sU := (u.toFinset ∪ v.toFinset).toList
          let sI := (u.toFinset ∩ v.toFinset).toList
          have hsU_supp : sU.toFinset = u.toFinset ∪ v.toFinset := by ext a; simp [sU]
          have hsI_supp : sI.toFinset = u.toFinset ∩ v.toFinset := by ext a; simp [sI]
          have hsU_len : sU.length ≤ 6 := by
            rw [← List.toFinset_card_of_nodup (Finset.nodup_toList _), hsU_supp]; exact hucard
          have hsI_len : sI.length ≤ 6 := by
            rw [← List.toFinset_card_of_nodup (Finset.nodup_toList _), hsI_supp]
            exact (Finset.card_le_card Finset.inter_subset_left).trans
              ((Finset.card_le_card Finset.subset_union_left).trans hucard)
          exact ⟨(counterexampleGreedoid.mem_feasibleSupports_iff).mpr
              ⟨sU, Or.inl (cexLang0_of_disjoint_Y (Finset.nodup_toList _)
                (hsU_supp ▸ hdisjU) hsU_len), hsU_supp⟩,
            (counterexampleGreedoid.mem_feasibleSupports_iff).mpr
              ⟨sI, Or.inl (cexLang0_of_disjoint_Y (Finset.nodup_toList _)
                (hsI_supp ▸ hdisjI) hsI_len), hsI_supp⟩⟩
  · exact hA_case hu0 hvA hucard (Finset.subset_union_left.trans huv)
  · have ⟨hU, hI⟩ := hA_case hv0 huA (by rw [Finset.union_comm]; exact hucard)
      (Finset.subset_union_right.trans huv)
    rw [Finset.union_comm, Finset.inter_comm]; exact ⟨hU, hI⟩
  · have hUcard : (u.toFinset ∪ v.toFinset).card ≤ 6 := hucard
    have hIcard : (u.toFinset ∩ v.toFinset).card ≤ 6 :=
      (Finset.card_le_card Finset.inter_subset_left).trans
        ((Finset.card_le_card Finset.subset_union_left).trans hucard)
    obtain ⟨sU, hsUA, hsU_eq⟩ := cexLangA_of_setA_subset
      ((cexLangA_setA_subset huA).trans Finset.subset_union_left) hUcard
    obtain ⟨sI, hsIA, hsI_eq⟩ := cexLangA_of_setA_subset
      (Finset.subset_inter (cexLangA_setA_subset huA) (cexLangA_setA_subset hvA)) hIcard
    exact ⟨(counterexampleGreedoid.mem_feasibleSupports_iff).mpr ⟨sU, Or.inr hsUA, hsU_eq⟩,
           (counterexampleGreedoid.mem_feasibleSupports_iff).mpr ⟨sI, Or.inr hsIA, hsI_eq⟩⟩

theorem counterexampleGreedoid_greedoidRank : counterexampleGreedoid.greedoidRank = 6 := by
  have hle : counterexampleGreedoid.greedoidRank ≤ 6 := by
    rw [LanguageGreedoid.greedoidRank_def, LanguageGreedoid.rank_le_iff]
    intro w hw _
    exact hw.elim cexLang0_length_le_six (fun h ↦ h.2.1)
  have h6 : [.a1, .a2, .a3, .y1, .y2, .y3] ∈ counterexampleGreedoid.words := by
    refine Or.inr ⟨by decide, by simp, [.a1, .a2], .a3, [.y1, .y2, .y3], by simp,
      cexLang0_of_disjoint_Y (by decide) (by decide) (by decide), by decide⟩
  have hge : 6 ≤ counterexampleGreedoid.greedoidRank := by
    have := counterexampleGreedoid.length_le_greedoidRank h6
    simpa using this
  omega

/-- `counterexampleGreedoid` is normal (has no loops). -/
theorem counterexampleGreedoid_isNormal : counterexampleGreedoid.IsNormal := by
  rw [LanguageGreedoid.isNormal_iff]
  intro x
  by_cases hxY : x ∈ setY
  · refine ⟨[.a1, .a2, .a3, x], Or.inr ⟨?_, by simp, [.a1, .a2], .a3, [x], by simp,
      cexLang0_of_disjoint_Y (by decide) (by decide) (by decide), by decide⟩, by simp⟩
    revert hxY; cases x <;> decide
  · refine ⟨[x], Or.inl (cexLang0_of_disjoint_Y (List.nodup_singleton x) ?_ (by simp)), by simp⟩
    simp [Finset.disjoint_singleton_left, hxY]

/-- **Claim 3 (`app:local-augmentation`)**: `counterexampleGreedoid` is optimistic. -/
theorem counterexampleGreedoid_isOptimistic : IsOptimistic counterexampleGreedoid := by
  rw [isOptimistic_def]
  intro x _ w hw
  have hwlen : w.length = 6 := by
    rw [hw.length_eq_greedoidRank, counterexampleGreedoid_greedoidRank]
  by_cases hxY : x ∈ setY
  · by_cases hxw : x ∈ w
    · obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hxw
      refine ⟨j, by omega, (counterexampleGreedoid.mem_cont_iff).mpr ?_⟩
      rw [← hwj, ← List.take_succ_eq_append_getElem hj]
      exact counterexampleGreedoid.mem_of_prefix (List.take_prefix _ w) hw.mem
    · by_cases hwY : Disjoint w.toFinset setY
      · refine ⟨5, by omega, (counterexampleGreedoid.mem_cont_iff).mpr ?_⟩
        let w' := w.take 5
        have hw'mem : w' ∈ counterexampleGreedoid.words :=
          counterexampleGreedoid.mem_of_prefix (List.take_prefix 5 w) hw.mem
        have hw'len : w'.length = 5 := by simp [w', hwlen]
        have hxw' : x ∉ w' := fun h ↦ hxw (List.mem_of_mem_take h)
        have hnd_x : (w' ++ [x]).Nodup := List.nodup_append.mpr
          ⟨counterexampleGreedoid.nodup hw'mem, List.nodup_singleton x, fun a ha b hb h ↦ by
            simp only [List.mem_singleton] at hb; subst hb; exact hxw' (h ▸ ha)⟩
        rcases hw'mem with hw'0 | hw'A
        · have hw'Y : Disjoint w'.toFinset setY :=
            Finset.disjoint_of_subset_left (fun z hz ↦
              List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))) hwY
          have hSsub : w'.toFinset.biUnion cexEdges ⊆ cycleEdges :=
            letter_edge_subset_cycleEdges hw'Y
          have hcard5 : w'.toFinset.card = 5 := by
            rw [List.toFinset_card_of_nodup hw'0.1, hw'len]
          have hgr5 : graphRank (w'.toFinset.biUnion cexEdges) = 5 := by
            rw [graphRank_eq_card_of_subset_cycleEdges hSsub
              (by rw [card_biUnion_eq_card_of_disjoint_Y hw'Y, hcard5]; omega),
              card_biUnion_eq_card_of_disjoint_Y hw'Y, hcard5]
          have hnotAB : ¬ (setA ⊆ w'.toFinset ∧ setB ⊆ w'.toFinset) := by
            rintro ⟨hA, hB⟩
            have h6 : (setA ∪ setB).card = 6 := by decide
            have hle := Finset.card_le_card (Finset.union_subset hA hB); omega
          have hnotAC : ¬ (setA ⊆ w'.toFinset ∧ setC ⊆ w'.toFinset) := by
            rintro ⟨hA, hC⟩
            have h6 : (setA ∪ setC).card = 6 := by decide
            have hle := Finset.card_le_card (Finset.union_subset hA hC); omega
          have hnotBC : ¬ (setB ⊆ w'.toFinset ∧ setC ⊆ w'.toFinset) := by
            rintro ⟨hB, hC⟩
            have h6 : (setB ∪ setC).card = 6 := by decide
            have hle := Finset.card_le_card (Finset.union_subset hB hC); omega
          have hmissA : ¬ setA ⊆ w'.toFinset →
              ∃ eA ∈ pathEdgeA, eA ∉ w'.toFinset.biUnion cexEdges := by
            intro h
            obtain ⟨a, haA, ha⟩ := Finset.not_subset.mp h
            have : ∃ eA ∈ pathEdgeA, cexEdges a = {eA} := by revert haA; cases a <;> decide
            obtain ⟨eA, heA, haeq⟩ := this
            refine ⟨eA, heA, fun hm ↦ ?_⟩
            obtain ⟨z, hz, hze⟩ := Finset.mem_biUnion.mp hm
            have hza := eq_of_mem_cexEdges_singleton (notMem_setY_of_mem_setA haA) haeq hze
            exact ha (hza ▸ hz)
          have hmissB : ¬ setB ⊆ w'.toFinset →
              ∃ eB ∈ pathEdgeB, eB ∉ w'.toFinset.biUnion cexEdges := by
            intro h
            obtain ⟨b, hbB, hb⟩ := Finset.not_subset.mp h
            have : ∃ eB ∈ pathEdgeB, cexEdges b = {eB} := by revert hbB; cases b <;> decide
            obtain ⟨eB, heB, hbeq⟩ := this
            refine ⟨eB, heB, fun hm ↦ ?_⟩
            obtain ⟨z, hz, hze⟩ := Finset.mem_biUnion.mp hm
            have hzb := eq_of_mem_cexEdges_singleton (notMem_setY_of_mem_setB hbB) hbeq hze
            exact hb (hzb ▸ hz)
          have hmissC : ¬ setC ⊆ w'.toFinset →
              ∃ eC ∈ pathEdgeC, eC ∉ w'.toFinset.biUnion cexEdges := by
            intro h
            obtain ⟨c, hcC, hc⟩ := Finset.not_subset.mp h
            have : ∃ eC ∈ pathEdgeC, cexEdges c = {eC} := by revert hcC; cases c <;> decide
            obtain ⟨eC, heC, hceq⟩ := this
            refine ⟨eC, heC, fun hm ↦ ?_⟩
            obtain ⟨z, hz, hze⟩ := Finset.mem_biUnion.mp hm
            have hzc := eq_of_mem_cexEdges_singleton (notMem_setY_of_mem_setC hcC) hceq hze
            exact hc (hzc ▸ hz)
          have hmiss : (∃ eA ∈ pathEdgeA, eA ∉ w'.toFinset.biUnion cexEdges) ∧
                (∃ eB ∈ pathEdgeB, eB ∉ w'.toFinset.biUnion cexEdges) ∨
              (∃ eA ∈ pathEdgeA, eA ∉ w'.toFinset.biUnion cexEdges) ∧
                (∃ eC ∈ pathEdgeC, eC ∉ w'.toFinset.biUnion cexEdges) ∨
              (∃ eB ∈ pathEdgeB, eB ∉ w'.toFinset.biUnion cexEdges) ∧
                (∃ eC ∈ pathEdgeC, eC ∉ w'.toFinset.biUnion cexEdges) := by
            by_cases hA : setA ⊆ w'.toFinset
            · exact Or.inr (Or.inr ⟨hmissB (fun hB ↦ hnotAB ⟨hA, hB⟩),
                hmissC (fun hC ↦ hnotAC ⟨hA, hC⟩)⟩)
            · by_cases hB : setB ⊆ w'.toFinset
              · exact Or.inr (Or.inl ⟨hmissA hA, hmissC (fun hC ↦ hnotBC ⟨hB, hC⟩)⟩)
              · exact Or.inl ⟨hmissA hA, hmissB hB⟩
          have hge6 := graphRank_union_triangle_ge_add_one hSsub hmiss
          rw [hgr5] at hge6
          have hxe : cexEdges x = {.p, .q, .r} := cexEdges_of_mem_setY hxY
          have hbi : (insert x w'.toFinset).biUnion cexEdges =
              w'.toFinset.biUnion cexEdges ∪ {.p, .q, .r} := by
            rw [Finset.biUnion_insert, hxe, Finset.union_comm]
          have hf6 : cexF' (insert x w'.toFinset) = 6 := by
            rw [cexF'_def, hbi, Nat.min_eq_right hge6]; norm_num
          have hmr : marginalReturn cexF' x w'.toFinset = 1 := by
            rw [marginalReturn_def, hf6,
              cexGreedoid0_isPolymatroidRep.rho_toFinset ((mem_cexGreedoid0_iff w').mpr hw'0),
              hw'len]
            norm_num
          exact Or.inl ((mem_cexGreedoid0_iff _).mp
            ((cexGreedoid0_isPolymatroidRep.append_singleton_mem_iff
              ((mem_cexGreedoid0_iff w').mpr hw'0) x).mpr hmr))
        · obtain ⟨_, _, u, z, v, heq, hu0, hAz⟩ := hw'A
          exact Or.inr ⟨hnd_x, by change (w' ++ [x]).length ≤ 6; simp [hw'len],
            u, z, v ++ [x], by change w' ++ [x] = _; rw [heq]; simp, hu0, hAz⟩
      · rw [Finset.not_disjoint_iff] at hwY
        obtain ⟨y', hy'w, hy'Y⟩ := hwY
        obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy'w)
        refine ⟨j, by omega, (counterexampleGreedoid.mem_cont_iff).mpr ?_⟩
        have hpref : w.take j ++ [w[j]] ∈ counterexampleGreedoid.words := by
          rw [← List.take_succ_eq_append_getElem hj]
          exact counterexampleGreedoid.mem_of_prefix (List.take_prefix _ w) hw.mem
        have hxwj : x ∉ w.take j := fun h ↦ hxw (List.mem_of_mem_take h)
        have hnd_x : (w.take j ++ [x]).Nodup := List.nodup_append.mpr
          ⟨(counterexampleGreedoid.nodup hpref |> List.nodup_append.mp).1,
           List.nodup_singleton x, fun a ha b hb h ↦ by
            simp only [List.mem_singleton] at hb; subst hb; exact hxwj (h ▸ ha)⟩
        rcases hpref with h0 | hA
        · have hpre0 := cexGreedoid0.prefix_closed ((mem_cexGreedoid0_iff _).mpr h0)
          have hm1 := (cexGreedoid0_isPolymatroidRep.append_singleton_mem_iff hpre0 w[j]).mp
            ((mem_cexGreedoid0_iff _).mpr h0)
          have heq_e : cexEdges x = cexEdges w[j] := by
            rw [hwj, cexEdges_of_mem_setY hxY, cexEdges_of_mem_setY hy'Y]
          have hbi_eq : (insert x (w.take j).toFinset).biUnion cexEdges =
              (insert w[j] (w.take j).toFinset).biUnion cexEdges := by
            rw [Finset.biUnion_insert, Finset.biUnion_insert, heq_e]
          have hm2 : marginalReturn cexF' x (w.take j).toFinset = 1 := by
            rw [marginalReturn_def, cexF'_def, hbi_eq, ← cexF'_def, ← marginalReturn_def]
            exact hm1
          exact Or.inl ((mem_cexGreedoid0_iff _).mp
            ((cexGreedoid0_isPolymatroidRep.append_singleton_mem_iff hpre0 x).mpr hm2))
        · obtain ⟨_, hlenA, u, z, v, heq, hu0, hAz⟩ := hA
          cases hv_nil : v using List.reverseRecOn with
          | nil =>
            subst hv_nil
            have heq' : w.take j ++ [w[j]] = u ++ [z] := by simpa using heq
            have hu_eq : w.take j = u := List.append_inj_left' heq' rfl
            have hz_eq : w[j] = z := by simpa using List.append_inj_right' heq' rfl
            have hz_notA : z ∉ setA := by
              rw [← hz_eq, hwj]; revert hy'Y; cases y' <;> decide
            have hA_u : setA ⊆ u.toFinset := by
              intro a ha
              rcases Finset.mem_insert.mp (hAz ha) with rfl | h
              · exact (hz_notA ha).elim
              · exact h
            exact Or.inr ⟨hnd_x, by simp; omega, u, x, [], by simp [hu_eq], hu0,
              hA_u.trans (Finset.subset_insert x _)⟩
          | append_singleton v' last =>
            have heq' : w.take j ++ [w[j]] = (u ++ [z] ++ v') ++ [last] := by
              simpa [hv_nil, List.append_assoc] using heq
            have hpref_eq : w.take j = u ++ [z] ++ v' := List.append_inj_left' heq' rfl
            exact Or.inr ⟨hnd_x, by simp; omega, u, z, v' ++ [x],
              by simp [hpref_eq, List.append_assoc], hu0, hAz⟩
  · refine ⟨0, Nat.zero_le _, (counterexampleGreedoid.mem_cont_iff).mpr ?_⟩
    exact Or.inl (cexLang0_of_disjoint_Y (List.nodup_singleton x)
      (by simp [Finset.disjoint_singleton_left, hxY]) (by simp))

/-! ### 4. Non-Existence of an Aligned Polymatroid Representation (Proposition) -/

private theorem path_append_y_mem {p : List CexLetter} (hp3 : p.length = 3) (hpnd : p.Nodup)
    (hpY : Disjoint p.toFinset setY)
    (hgr : graphRank (p.toFinset.biUnion cexEdges ∪ {.p, .q, .r}) = 4)
    {y : CexLetter} (hyY : y ∈ setY) : p ++ [y] ∈ counterexampleGreedoid.words := by
  have hp0 : cexLang0 p := cexLang0_of_disjoint_Y hpnd hpY (by omega)
  have hye : cexEdges y = {.p, .q, .r} := cexEdges_of_mem_setY hyY
  have hbi : (insert y p.toFinset).biUnion cexEdges =
      p.toFinset.biUnion cexEdges ∪ {.p, .q, .r} := by
    rw [Finset.biUnion_insert, hye, Finset.union_comm]
  have hf4 : cexF' (insert y p.toFinset) = 4 := by rw [cexF'_def, hbi, hgr]; norm_num
  have hm : marginalReturn cexF' y p.toFinset = 1 := by
    rw [marginalReturn_def, hf4,
      cexGreedoid0_isPolymatroidRep.rho_toFinset ((mem_cexGreedoid0_iff p).mpr hp0), hp3]
    norm_num
  exact Or.inl ((mem_cexGreedoid0_iff _).mp
    ((cexGreedoid0_isPolymatroidRep.append_singleton_mem_iff
      ((mem_cexGreedoid0_iff p).mpr hp0) y).mpr hm))

private theorem path_append_y_flatEquiv {p : List CexLetter} (hp3 : p.length = 3)
    (hpA : Disjoint p.toFinset setA) (hpY : Disjoint p.toFinset setY)
    {y₁ y₂ : CexLetter} (h1Y : y₁ ∈ setY) (h2Y : y₂ ∈ setY) :
    counterexampleGreedoid.FlatEquiv (p ++ [y₁]) (p ++ [y₂]) := by
  have hdir : ∀ {a b : CexLetter}, a ∈ setY → b ∈ setY →
      ∀ s : List CexLetter, (p ++ [a]) ++ s ∈ counterexampleGreedoid.words →
        (p ++ [b]) ++ s ∈ counterexampleGreedoid.words := by
    intro a b haY hbY s hs
    have hnotA : ¬ cexLangA ((p ++ [a]) ++ s) := by
      intro hA
      have hsub : setA ∪ p.toFinset ∪ {a} ⊆ ((p ++ [a]) ++ s).toFinset := by
        intro z hz; simp only [Finset.mem_union, Finset.mem_singleton] at hz
        rcases hz with (hzA | hzp) | rfl
        · exact cexLangA_setA_subset hA hzA
        · simp [List.mem_toFinset.mp hzp]
        · simp
      have ha_not : a ∉ setA ∪ p.toFinset := by
        intro hm
        rcases Finset.mem_union.mp hm with h | h
        · exact notMem_setY_of_mem_setA h haY
        · exact Finset.disjoint_left.mp hpY h haY
      have hcard7 : (setA ∪ p.toFinset ∪ {a}).card = 7 := by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem ha_not,
          Finset.card_union_of_disjoint hpA.symm]
        have hA3 : setA.card = 3 := by decide
        have hp_nd : p.Nodup := (List.nodup_append.mp (List.nodup_append.mp hA.1).1).1
        rw [hA3, List.toFinset_card_of_nodup hp_nd, hp3]
      have hle : (setA ∪ p.toFinset ∪ {a}).card ≤ ((p ++ [a]) ++ s).toFinset.card :=
        Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hA.1] at hle
      have := hA.2.1; omega
    have hs0 : cexLang0 ((p ++ [a]) ++ s) := hs.resolve_right hnotA
    have hsY : Disjoint s.toFinset setY := by
      rw [Finset.disjoint_left]
      intro z hz hzY
      obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
      let idx := (p ++ [a]).length + j
      have hidx : idx < ((p ++ [a]) ++ s).length := by simp [idx]; omega
      let hpre := ((p ++ [a]) ++ s).take idx
      have ha_pre : a ∈ hpre.toFinset := by
        rw [List.mem_toFinset]
        have : hpre = (p ++ [a]) ++ s.take j := by
          dsimp only [hpre]
          rw [List.take_append, List.take_of_length_le (by simp [idx])]
          simp [idx]
        rw [this]; simp
      have hze : cexEdges z = cexEdges a := by
        rw [cexEdges_of_mem_setY hzY, cexEdges_of_mem_setY haY]
      have hbi : (insert z hpre.toFinset).biUnion cexEdges = hpre.toFinset.biUnion cexEdges := by
        rw [Finset.biUnion_insert, hze]
        exact Finset.union_eq_right.mpr (Finset.subset_biUnion_of_mem cexEdges ha_pre)
      have hval1 : cexF' hpre.toFinset = (idx : ℝ) := by
        have hpm := cexGreedoid0.mem_of_prefix (List.take_prefix idx _)
          ((mem_cexGreedoid0_iff _).mpr hs0)
        have hv := cexGreedoid0_isPolymatroidRep.rho_toFinset hpm
        rw [List.length_take, Nat.min_eq_left (by omega)] at hv; exact hv
      have hget : ((p ++ [a]) ++ s)[idx] = z := by
        simp only [idx, List.getElem_append_right (Nat.le_add_right _ _), add_tsub_cancel_left]
        exact hzj
      have hval2 : cexF' (insert z hpre.toFinset) = (idx : ℝ) + 1 := by
        have htk := List.take_succ_eq_append_getElem hidx
        have hsupp : (((p ++ [a]) ++ s).take (idx + 1)).toFinset = insert z hpre.toFinset := by
          rw [htk, hget]
          ext q; simp [hpre]
        rw [← hsupp]
        exact hs0.2 ⟨idx, hidx⟩
      have hsame : cexF' (insert z hpre.toFinset) = cexF' hpre.toFinset := by
        simp only [cexF'_def, hbi]
      linarith
    have hnd_a := hs0.1
    have hbp : b ∉ p := fun h ↦ Finset.disjoint_left.mp hpY (List.mem_toFinset.mpr h) hbY
    have hbs : b ∉ s := fun h ↦ Finset.disjoint_left.mp hsY (List.mem_toFinset.mpr h) hbY
    have hnd_b : ((p ++ [b]) ++ s).Nodup := by
      rw [List.nodup_append] at hnd_a ⊢
      have hnd_p := (List.nodup_append.mp hnd_a.1).1
      refine ⟨List.nodup_append.mpr ⟨hnd_p, List.nodup_singleton b, fun x hx y hy h ↦ by
        simp only [List.mem_singleton] at hy; subst hy; exact hbp (h ▸ hx)⟩,
        hnd_a.2.1, fun x hx y hy h ↦ ?_⟩
      subst h
      rcases List.mem_append.mp hx with hxp | hxb
      · exact hnd_a.2.2 x (List.mem_append_left _ hxp) x hy rfl
      · simp only [List.mem_singleton] at hxb; subst hxb; exact hbs hy
    refine Or.inl ⟨hnd_b, fun ⟨i, hi⟩ ↦ ?_⟩
    have hi_a : i < ((p ++ [a]) ++ s).length := by simpa using hi
    have hval := hs0.2 ⟨i, hi_a⟩
    suffices hbi : (((p ++ [b]) ++ s).take (i + 1)).toFinset.biUnion cexEdges =
        (((p ++ [a]) ++ s).take (i + 1)).toFinset.biUnion cexEdges by
      rw [cexF'_def, hbi, ← cexF'_def]; exact hval
    by_cases hlt : i + 1 ≤ p.length
    · have h1 : ((p ++ [b]) ++ s).take (i + 1) = p.take (i + 1) := by
        rw [List.append_assoc, List.take_append_of_le_length hlt]
      have h2 : ((p ++ [a]) ++ s).take (i + 1) = p.take (i + 1) := by
        rw [List.append_assoc, List.take_append_of_le_length hlt]
      rw [h1, h2]
    · have h1 : ((p ++ [b]) ++ s).take (i + 1) =
          p ++ [b] ++ s.take (i + 1 - (p.length + 1)) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]; simp
      have h2 : ((p ++ [a]) ++ s).take (i + 1) =
          p ++ [a] ++ s.take (i + 1 - (p.length + 1)) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]; simp
      have hab_e : cexEdges b = cexEdges a := by
        rw [cexEdges_of_mem_setY hbY, cexEdges_of_mem_setY haY]
      rw [h1, h2]
      ext e
      simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨x, (hx | rfl) | hx, he⟩
        · exact ⟨x, Or.inl (Or.inl hx), he⟩
        · exact ⟨a, Or.inl (Or.inr rfl), hab_e ▸ he⟩
        · exact ⟨x, Or.inr hx, he⟩
      · rintro ⟨x, (hx | rfl) | hx, he⟩
        · exact ⟨x, Or.inl (Or.inl hx), he⟩
        · exact ⟨b, Or.inl (Or.inr rfl), hab_e.symm ▸ he⟩
        · exact ⟨x, Or.inr hx, he⟩
  rw [LanguageGreedoid.flatEquiv_def]
  intro s
  exact ⟨hdir h1Y h2Y s, hdir h2Y h1Y s⟩

/-- **Proposition (`app:local-augmentation`)**: `counterexampleGreedoid` admits no aligned
polymatroid representation. -/
theorem counterexampleGreedoid_not_isAlignedRep :
    ¬ ∃ ρ : Finset CexLetter → ℝ, IsAlignedRep counterexampleGreedoid ρ := by
  rintro ⟨ρ, haligned⟩
  obtain ⟨hrep, halign⟩ := (isAlignedRep_def _ _).mp haligned
  obtain ⟨φ, hφ⟩ := (isAligned_def _ _ _).mp halign
  let G := counterexampleGreedoid
  have hB_edges :
      ([.b1, .b2, .b3] : List CexLetter).toFinset.biUnion cexEdges ∪ {.p, .q, .r} =
        pathEdgeB ∪ {.p, .q, .r} := by decide
  have hgrB :
      graphRank (([.b1, .b2, .b3] : List CexLetter).toFinset.biUnion cexEdges ∪ {.p, .q, .r}) =
        4 := hB_edges ▸ graphRank_pathB_union_triangle
  have hB1 : [.b1, .b2, .b3, .y1] ∈ G.words :=
    path_append_y_mem (p := [.b1, .b2, .b3]) rfl (by decide) (by decide) hgrB (by decide)
  have hB2 : [.b1, .b2, .b3, .y2] ∈ G.words :=
    path_append_y_mem (p := [.b1, .b2, .b3]) rfl (by decide) (by decide) hgrB (by decide)
  have hB3 : [.b1, .b2, .b3, .y3] ∈ G.words :=
    path_append_y_mem (p := [.b1, .b2, .b3]) rfl (by decide) (by decide) hgrB (by decide)
  have hFB2 : G.toFlat [.b1, .b2, .b3, .y2] hB2 = G.toFlat [.b1, .b2, .b3, .y1] hB1 :=
    (G.toFlat_eq_iff hB2 hB1).mpr
      (path_append_y_flatEquiv (p := [.b1, .b2, .b3]) rfl (by decide) (by decide)
        (by decide) (by decide))
  have hFB3 : G.toFlat [.b1, .b2, .b3, .y3] hB3 = G.toFlat [.b1, .b2, .b3, .y1] hB1 :=
    (G.toFlat_eq_iff hB3 hB1).mpr
      (path_append_y_flatEquiv (p := [.b1, .b2, .b3]) rfl (by decide) (by decide)
        (by decide) (by decide))
  have hBY_sub : setB ∪ setY ⊆ G.flatKappa (G.toFlat [.b1, .b2, .b3, .y1] hB1) := by
    intro x hx
    rw [G.mem_flatKappa_iff]
    cases x <;> simp [setB_def, setY_def] at hx
    · exact ⟨[.b1, .b2, .b3, .y1], hB1, rfl, by simp⟩
    · exact ⟨[.b1, .b2, .b3, .y1], hB1, rfl, by simp⟩
    · exact ⟨[.b1, .b2, .b3, .y1], hB1, rfl, by simp⟩
    · exact ⟨[.b1, .b2, .b3, .y1], hB1, rfl, by simp⟩
    · exact ⟨[.b1, .b2, .b3, .y2], hB2, hFB2, by simp⟩
    · exact ⟨[.b1, .b2, .b3, .y3], hB3, hFB3, by simp⟩
  have hρBY : ρ (setB ∪ setY) ≤ 4 := by
    calc ρ (setB ∪ setY) ≤ ρ (G.flatKappa (G.toFlat [.b1, .b2, .b3, .y1] hB1)) :=
          hrep.isPolymatroidFn.monotone hBY_sub
      _ = (G.flatRank (G.toFlat [.b1, .b2, .b3, .y1] hB1) : ℝ) :=
          IsAlignedWith.rho_flatKappa hrep hφ _
      _ = 4 := by simp
  have hC_edges :
      ([.c1, .c2, .c3] : List CexLetter).toFinset.biUnion cexEdges ∪ {.p, .q, .r} =
        pathEdgeC ∪ {.p, .q, .r} := by decide
  have hgrC :
      graphRank (([.c1, .c2, .c3] : List CexLetter).toFinset.biUnion cexEdges ∪ {.p, .q, .r}) =
        4 := hC_edges ▸ graphRank_pathC_union_triangle
  have hC1 : [.c1, .c2, .c3, .y1] ∈ G.words :=
    path_append_y_mem (p := [.c1, .c2, .c3]) rfl (by decide) (by decide) hgrC (by decide)
  have hC2 : [.c1, .c2, .c3, .y2] ∈ G.words :=
    path_append_y_mem (p := [.c1, .c2, .c3]) rfl (by decide) (by decide) hgrC (by decide)
  have hC3 : [.c1, .c2, .c3, .y3] ∈ G.words :=
    path_append_y_mem (p := [.c1, .c2, .c3]) rfl (by decide) (by decide) hgrC (by decide)
  have hFC2 : G.toFlat [.c1, .c2, .c3, .y2] hC2 = G.toFlat [.c1, .c2, .c3, .y1] hC1 :=
    (G.toFlat_eq_iff hC2 hC1).mpr
      (path_append_y_flatEquiv (p := [.c1, .c2, .c3]) rfl (by decide) (by decide)
        (by decide) (by decide))
  have hFC3 : G.toFlat [.c1, .c2, .c3, .y3] hC3 = G.toFlat [.c1, .c2, .c3, .y1] hC1 :=
    (G.toFlat_eq_iff hC3 hC1).mpr
      (path_append_y_flatEquiv (p := [.c1, .c2, .c3]) rfl (by decide) (by decide)
        (by decide) (by decide))
  have hCY_sub : setC ∪ setY ⊆ G.flatKappa (G.toFlat [.c1, .c2, .c3, .y1] hC1) := by
    intro x hx
    rw [G.mem_flatKappa_iff]
    cases x <;> simp [setC_def, setY_def] at hx
    · exact ⟨[.c1, .c2, .c3, .y1], hC1, rfl, by simp⟩
    · exact ⟨[.c1, .c2, .c3, .y1], hC1, rfl, by simp⟩
    · exact ⟨[.c1, .c2, .c3, .y1], hC1, rfl, by simp⟩
    · exact ⟨[.c1, .c2, .c3, .y1], hC1, rfl, by simp⟩
    · exact ⟨[.c1, .c2, .c3, .y2], hC2, hFC2, by simp⟩
    · exact ⟨[.c1, .c2, .c3, .y3], hC3, hFC3, by simp⟩
  have hρCY : ρ (setC ∪ setY) ≤ 4 := by
    calc ρ (setC ∪ setY) ≤ ρ (G.flatKappa (G.toFlat [.c1, .c2, .c3, .y1] hC1)) :=
          hrep.isPolymatroidFn.monotone hCY_sub
      _ = (G.flatRank (G.toFlat [.c1, .c2, .c3, .y1] hC1) : ℝ) :=
          IsAlignedWith.rho_flatKappa hrep hφ _
      _ = 4 := by simp
  have hBC : [.b1, .b2, .b3, .c1, .c2, .c3] ∈ G.words :=
    Or.inl (cexLang0_of_disjoint_Y (by decide) (by decide) (by decide))
  have hρBCY : 6 ≤ ρ (setB ∪ setC ∪ setY) := by
    have hsub :
        ([.b1, .b2, .b3, .c1, .c2, .c3] : List CexLetter).toFinset ⊆ setB ∪ setC ∪ setY := by
      decide
    have hval := hrep.rho_toFinset hBC
    have hle := hrep.isPolymatroidFn.monotone hsub
    rw [hval] at hle
    simpa using hle
  have hsubm1 :=
    (TauCeti.isSubmodular_def ρ).mp hrep.isPolymatroidFn.submodular (setB ∪ setY) (setC ∪ setY)
  have hunion1 : (setB ∪ setY) ∪ (setC ∪ setY) = setB ∪ setC ∪ setY := by decide
  have hinter1 : (setB ∪ setY) ∩ (setC ∪ setY) = setY := by decide
  rw [hunion1, hinter1] at hsubm1
  have hA3 : [.a1, .a2, .a3] ∈ G.words :=
    Or.inl (cexLang0_of_disjoint_Y (by decide) (by decide) (by decide))
  have hAY6 : [.a1, .a2, .a3, .y1, .y2, .y3] ∈ G.words :=
    Or.inr ⟨by decide, by simp, [.a1, .a2], .a3, [.y1, .y2, .y3], by simp,
      cexLang0_of_disjoint_Y (by decide) (by decide) (by decide), by decide⟩
  have hρA : ρ setA = 3 := by
    have h := hrep.rho_toFinset hA3
    have hsupp : ([.a1, .a2, .a3] : List CexLetter).toFinset = setA := by decide
    simpa [hsupp] using h
  have hρAY : ρ (setA ∪ setY) = 6 := by
    have h := hrep.rho_toFinset hAY6
    have hsupp : ([.a1, .a2, .a3, .y1, .y2, .y3] : List CexLetter).toFinset = setA ∪ setY := by
      decide
    simpa [hsupp] using h
  have hsubm2 := (TauCeti.isSubmodular_def ρ).mp hrep.isPolymatroidFn.submodular setA setY
  have hinter2 : setA ∩ setY = ∅ := by decide
  rw [hinter2, hrep.isPolymatroidFn.map_empty, hρA, hρAY] at hsubm2
  linarith

/-- **Proposition (`app:local-augmentation`)**: There exists a normal, optimistic local poset
greedoid with no aligned polymatroid representation. -/
theorem exists_optimistic_localPoset_no_alignedRep :
    ∃ (α : Type) (_ : DecidableEq α) (_ : Fintype α) (G : LanguageGreedoid α),
      G.IsNormal ∧ G.IsLocalPoset ∧ IsOptimistic G ∧
        ¬ ∃ ρ : Finset α → ℝ, IsAlignedRep G ρ :=
  ⟨CexLetter, inferInstance, inferInstance, counterexampleGreedoid,
    counterexampleGreedoid_isNormal, counterexampleGreedoid_isLocalPoset,
    counterexampleGreedoid_isOptimistic, counterexampleGreedoid_not_isAlignedRep⟩

end Papers.arxiv_2411_15363
