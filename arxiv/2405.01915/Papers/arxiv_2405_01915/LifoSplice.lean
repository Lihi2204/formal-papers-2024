module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markó Horváth, Tamás Kis, Péter Györgyi, "A
   cost function approximation method for dynamic vehicle routing with docking and LIFO
   constraints", arXiv:2405.01915, https://arxiv.org/abs/2405.01915, DOI:
   https://doi.org/10.1016/j.multra.2025.100194. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01915.LifoCombinatorics
public import Papers.arxiv_2405_01915.SignedTrace
public import TauCeti.Combinatorics.PlanarMatching.DyckWord

/-!
# LIFO Balanced-Segment Splice Algebra, Planar Matchings, and Dyck Words

Builds on `Papers.arxiv_2405_01915.LifoCombinatorics` to establish the balanced-segment insertion
and block/bridge extraction theorems underlying LIFO-preserving variable neighborhood search moves,
together with the canonical bijection from balanced complete LIFO traces to `TauCeti.PlanarMatching`
and `DyckWord` (`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- **Balanced-segment insertion & extraction**:
  `Papers.arxiv_2405_01915.insert_balanced_isWellFormedSignedTrace`,
  `Papers.arxiv_2405_01915.insert_balanced_runLifoStack`,
  `Papers.arxiv_2405_01915.insert_balanced_isLifoPosition`,
  `Papers.arxiv_2405_01915.extract_block_isBalanced`,
  `Papers.arxiv_2405_01915.extract_block_isLifoPosition`,
  `Papers.arxiv_2405_01915.extract_bridge_isBalanced`.
- **Planar matchings, Dyck words & worked examples**:
  `Papers.arxiv_2405_01915.balancedSignedSeqPartner`,
  `Papers.arxiv_2405_01915.balancedSignedSeqPartner_isNoncrossingMatching`,
  `Papers.arxiv_2405_01915.balancedSignedSeqToPlanarMatching`,
  `Papers.arxiv_2405_01915.dyckStep_balancedSignedSeqToPlanarMatching`,
  `Papers.arxiv_2405_01915.toList_toDyckWord_balancedSignedSeqToPlanarMatching`,
  `Papers.arxiv_2405_01915.even_length_of_isBalancedSignedSeq`,
  `Papers.arxiv_2405_01915.figLoadingTrace_isBalanced`,
  `Papers.arxiv_2405_01915.figLoadingTrace_isLifoPosition`,
  `Papers.arxiv_2405_01915.crossingTrace_not_isLifoPosition`.

## Source correspondence

- Section 3 (`\label{fig:loading}`, lines 227–368): 4-order, 5-factory LIFO loading trace
  (`figLoadingTrace`, `figLoadingTrace_isBalanced`, `figLoadingTrace_isLifoPosition`) and
  crossing counterexample (`crossingTrace_not_isLifoPosition`).
- Section 4.2.2 (`\label{sec:vns}`, lines 1028–1120, 1283–1295): balanced insertion and
  matched-block / bridge extraction preserving the LIFO constraint.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section SpliceListHelpers

private lemma nodup_insert_iff {α : Type*} {l₁ mid l₂ : List α} :
    ((l₁ ++ mid) ++ l₂).Nodup ↔ (l₁ ++ l₂).Nodup ∧ mid.Nodup ∧ List.Disjoint mid (l₁ ++ l₂) := by
  constructor
  · intro h
    have h1 := List.nodup_append.mp h; have h2 := List.nodup_append.mp h1.1
    refine ⟨List.nodup_append.mpr ⟨h2.1, h1.2.1, fun a ha b hb heq ↦
      h1.2.2 a (List.mem_append_left _ ha) b hb heq⟩, h2.2.1, fun a ha hm ↦
      (List.mem_append.mp hm).elim (fun h ↦ h2.2.2 a h a ha rfl)
        (fun h ↦ h1.2.2 a (List.mem_append_right _ ha) a h rfl)⟩
  · rintro ⟨h12, hmid, hdisj⟩
    have h := List.nodup_append.mp h12
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h.1, hmid, fun a ha b hb heq ↦
      hdisj (heq ▸ hb) (List.mem_append_left _ ha)⟩, h.2.1, fun a ha b hb heq ↦
      (List.mem_append.mp ha).elim (fun h₁ ↦ h.2.2 a h₁ b hb heq)
        (fun hₘ ↦ hdisj hₘ (heq ▸ List.mem_append_right _ hb))⟩

variable {α : Type*} [DecidableEq α]

private lemma idxOf_insert_lt_iff {l₁ mid l₂ : List α} {x y : α}
    (hnodup : (l₁ ++ l₂).Nodup) (hx_mid : x ∉ mid) (hy_mid : y ∉ mid)
    (hx : x ∈ l₁ ++ l₂) (hy : y ∈ l₁ ++ l₂) :
    ((l₁ ++ mid) ++ l₂).idxOf x < ((l₁ ++ mid) ++ l₂).idxOf y ↔
      (l₁ ++ l₂).idxOf x < (l₁ ++ l₂).idxOf y := by
  have hdisj := (List.nodup_append.mp hnodup).2.2
  have hidx_not₁ : ∀ {z}, z ∈ l₂ → z ∉ l₁ := fun {z} hz h ↦ hdisj z h z hz rfl
  have hidx₁ : ∀ {z}, z ∈ l₁ → ((l₁ ++ mid) ++ l₂).idxOf z = l₁.idxOf z := fun hz ↦
    (List.idxOf_append_of_mem (List.mem_append_left _ hz)).trans (List.idxOf_append_of_mem hz)
  have hidx₂ : ∀ {z}, z ∉ mid → z ∈ l₂ →
      ((l₁ ++ mid) ++ l₂).idxOf z = l₁.length + mid.length + l₂.idxOf z := fun {z} hzm hz₂ ↦ by
    have hnot : z ∉ l₁ ++ mid := fun h ↦ (List.mem_append.mp h).elim (hidx_not₁ hz₂) hzm
    rw [List.idxOf_append_of_notMem hnot, List.length_append]
  rcases List.mem_append.mp hx with hx₁ | hx₂ <;> rcases List.mem_append.mp hy with hy₁ | hy₂
  · rw [hidx₁ hx₁, hidx₁ hy₁, List.idxOf_append_of_mem hx₁, List.idxOf_append_of_mem hy₁]
  · rw [hidx₁ hx₁, hidx₂ hy_mid hy₂, List.idxOf_append_of_mem hx₁,
      List.idxOf_append_of_notMem (hidx_not₁ hy₂)]
    have := List.idxOf_lt_length_of_mem hx₁; constructor <;> intro _ <;> omega
  · rw [hidx₂ hx_mid hx₂, hidx₁ hy₁, List.idxOf_append_of_notMem (hidx_not₁ hx₂),
      List.idxOf_append_of_mem hy₁]
    have := List.idxOf_lt_length_of_mem hy₁; constructor <;> intro _ <;> omega
  · rw [hidx₂ hx_mid hx₂, hidx₂ hy_mid hy₂, List.idxOf_append_of_notMem (hidx_not₁ hx₂),
      List.idxOf_append_of_notMem (hidx_not₁ hy₂)]; omega

end SpliceListHelpers

section BalancedSpliceAndExtraction

variable {O : Type*} [DecidableEq O]

/-- Inserting an order-disjoint balanced sequence `seg` between `e₁` and `e₂` preserves
well-formedness of `(carried, e₁ ++ e₂)`. -/
theorem insert_balanced_isWellFormedSignedTrace (carried : List O)
    (e₁ seg e₂ : List (SignedOrder O)) (hWF : IsWellFormedSignedTrace carried (e₁ ++ e₂))
    (hseg : IsBalancedSignedSeq seg)
    (hdisj : List.Disjoint (seg.map SignedOrder.orderOf) (fullUnsignedTrace carried (e₁ ++ e₂))) :
    IsWellFormedSignedTrace carried (e₁ ++ seg ++ e₂) := by
  let l₁ := carried.map SignedOrder.pickup ++ e₁
  have hT_eq : fullSignedTrace carried (e₁ ++ e₂) = l₁ ++ e₂ := by
    simp [fullSignedTrace_def, l₁, List.append_assoc]
  have hT'_eq : fullSignedTrace carried (e₁ ++ seg ++ e₂) = (l₁ ++ seg) ++ e₂ := by
    simp [fullSignedTrace_def, l₁, List.append_assoc]
  have hdisj_ev : List.Disjoint seg (l₁ ++ e₂) := fun ev hev hmem ↦
    hdisj (List.mem_map_of_mem hev)
      (by rw [fullUnsignedTrace_def, hT_eq]; exact List.mem_map_of_mem hmem)
  have hnodup_orig : (l₁ ++ e₂).Nodup := hT_eq ▸ hWF.nodup
  have lift_t : ∀ {z}, z ∈ l₁ ++ e₂ → z ∈ (l₁ ++ seg) ++ e₂ := fun hz ↦
    (List.mem_append.mp hz).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h))
      (List.mem_append_right _)
  have lift_ev : ∀ {z}, z ∈ e₁ ++ e₂ → z ∈ (e₁ ++ seg) ++ e₂ := fun hz ↦
    (List.mem_append.mp hz).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h))
      (List.mem_append_right _)
  rw [isWellFormedSignedTrace_iff, hT'_eq]
  refine ⟨nodup_insert_iff.mpr ⟨hnodup_orig, hseg.1.events_nodup, hdisj_ev⟩, fun ev hev ↦ ?_,
    fun o ho ↦ ?_⟩
  · rcases List.mem_append.mp hev with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | hseg_m
      · have hp := hWF.2.1 ev (hT_eq ▸ List.mem_append_left _ h1)
        exact ⟨lift_t (hT_eq ▸ hp.1), lift_ev hp.2⟩
      · have hp := hseg.1.2.1 ev (by simpa using hseg_m)
        simp only [fullSignedTrace_nil] at hp
        exact ⟨List.mem_append_left _ (List.mem_append_right _ hp.1),
          List.mem_append_left _ (List.mem_append_right _ hp.2)⟩
    · have hp := hWF.2.1 ev (hT_eq ▸ List.mem_append_right _ h3)
      exact ⟨lift_t (hT_eq ▸ hp.1), lift_ev hp.2⟩
  · by_cases ho_seg : SignedOrder.pickup o ∈ seg
    · have ho_not_l₁ : o ∉ l₁.map SignedOrder.orderOf := fun h ↦ by
        apply hdisj (List.mem_map_of_mem ho_seg)
        rw [fullUnsignedTrace_def, hT_eq, List.map_append]; exact List.mem_append_left _ h
      have hp_not : SignedOrder.pickup o ∉ l₁ := fun h ↦ ho_not_l₁ (List.mem_map_of_mem h)
      have hd_not : SignedOrder.delivery o ∉ l₁ := fun h ↦ ho_not_l₁ (List.mem_map_of_mem h)
      have hd_seg : SignedOrder.delivery o ∈ seg := by
        simpa using (hseg.1.pickup_mem_iff_delivery_mem o).mp (by simpa using ho_seg)
      have hord := hseg.1.pickup_lt_delivery (by simpa using ho_seg)
      simp only [fullSignedTrace_nil] at hord
      rw [List.idxOf_append_of_mem (List.mem_append_right _ ho_seg),
        List.idxOf_append_of_mem (List.mem_append_right _ hd_seg),
        List.idxOf_append_of_notMem hp_not, List.idxOf_append_of_notMem hd_not]; omega
    · have hp_orig : SignedOrder.pickup o ∈ l₁ ++ e₂ := (List.mem_append.mp ho).elim
        (fun h12 ↦ (List.mem_append.mp h12).elim (List.mem_append_left _)
          (fun hm ↦ absurd hm ho_seg)) (List.mem_append_right _)
      have hd_orig : SignedOrder.delivery o ∈ l₁ ++ e₂ := hT_eq ▸
        (delivery_mem_fullSignedTrace_iff carried (e₁ ++ e₂) o).mpr
          ((hWF.pickup_mem_iff_delivery_mem o).mp (hT_eq ▸ hp_orig))
      exact (idxOf_insert_lt_iff hnodup_orig ho_seg (fun hs ↦ hdisj_ev hs hd_orig)
        hp_orig hd_orig).mpr (hT_eq ▸ hWF.pickup_lt_delivery (hT_eq ▸ hp_orig))

/-- Inserting a balanced sequence `seg` into `e₁ ++ e₂` preserves stack acceptance. -/
theorem insert_balanced_runLifoStack (carried : List O) (e₁ seg e₂ : List (SignedOrder O))
    (hRun : runLifoStack carried.reverse (e₁ ++ e₂) = some [])
    (hseg : runLifoStack [] seg = some []) :
    runLifoStack carried.reverse (e₁ ++ seg ++ e₂) = some [] := by
  rw [runLifoStack_append] at hRun; rw [List.append_assoc, runLifoStack_append]
  cases h1 : runLifoStack carried.reverse e₁ with
  | none => rw [h1, Option.bind_none] at hRun; cases hRun
  | some s =>
    rw [h1, Option.bind_some] at hRun
    rw [Option.bind_some, runLifoStack_append, runLifoStack_of_empty_eq_empty hseg s,
      Option.bind_some, hRun]

/-- Inserting an order-disjoint balanced sequence `seg` into `e₁ ++ e₂` preserves LIFO position
feasibility. -/
theorem insert_balanced_isLifoPosition (carried : List O) (e₁ seg e₂ : List (SignedOrder O))
    (hWF : IsWellFormedSignedTrace carried (e₁ ++ e₂))
    (hlifo : IsLifoPosition (fullUnsignedTrace carried (e₁ ++ e₂))
      (fullUnsignedTrace carried (e₁ ++ e₂)).toFinset)
    (hseg : IsBalancedSignedSeq seg)
    (hdisj : List.Disjoint (seg.map SignedOrder.orderOf) (fullUnsignedTrace carried (e₁ ++ e₂))) :
    IsLifoPosition (fullUnsignedTrace carried (e₁ ++ seg ++ e₂))
      (fullUnsignedTrace carried (e₁ ++ seg ++ e₂)).toFinset := by
  have hWF' := insert_balanced_isWellFormedSignedTrace carried e₁ seg e₂ hWF hseg hdisj
  have hrun := (isLifoPosition_iff_runLifoStack carried (e₁ ++ e₂) hWF).mp hlifo
  exact (isLifoPosition_iff_runLifoStack carried (e₁ ++ seg ++ e₂) hWF').mpr
    (insert_balanced_runLifoStack carried e₁ seg e₂ hrun hseg.2)

/-- **Matched-pair extraction**: if `e₁ ++ (.pickup o :: mid ++ [.delivery o]) ++ e₂` is
well-formed and accepted by the LIFO stack machine from `carried.reverse`, then `mid` is balanced,
the full block `.pickup o :: mid ++ [.delivery o]` is balanced, and removing the block preserves
well-formedness and stack acceptance of `e₁ ++ e₂`. -/
theorem extract_block_isBalanced (carried : List O) (e₁ mid e₂ : List (SignedOrder O)) (o : O)
    (hWF : IsWellFormedSignedTrace carried (e₁ ++ (.pickup o :: mid ++ [.delivery o]) ++ e₂))
    (hRun : runLifoStack carried.reverse (e₁ ++ (.pickup o :: mid ++ [.delivery o]) ++ e₂) =
      some []) :
    IsBalancedSignedSeq mid ∧ IsBalancedSignedSeq (.pickup o :: mid ++ [.delivery o]) ∧
    IsWellFormedSignedTrace carried (e₁ ++ e₂) ∧
    runLifoStack carried.reverse (e₁ ++ e₂) = some [] := by
  have hblock_nodup : (SignedOrder.pickup o :: mid ++ [SignedOrder.delivery o]).Nodup :=
    (nodup_insert_iff.mp hWF.events_nodup).2.1
  have hcons_nodup := List.nodup_cons.mp
    (by rw [List.cons_append] at hblock_nodup; exact hblock_nodup)
  have hmid_app_nodup := List.nodup_append.mp hcons_nodup.2
  have hp_not_mid : SignedOrder.pickup o ∉ mid := fun h ↦ hcons_nodup.1 (List.mem_append_left _ h)
  have hd_not_mid : SignedOrder.delivery o ∉ mid := fun h ↦
    hmid_app_nodup.2.2 (.delivery o) h (.delivery o) List.mem_cons_self rfl
  have hRun_split : e₁ ++ (.pickup o :: mid ++ [.delivery o]) ++ e₂ =
      e₁ ++ (.pickup o :: (mid ++ (.delivery o :: e₂))) := by simp [List.append_assoc]
  rw [hRun_split, runLifoStack_append] at hRun
  cases hs₁ : runLifoStack carried.reverse e₁ with
  | none => rw [hs₁, Option.bind_none] at hRun; cases hRun
  | some s₁ =>
    rw [hs₁, Option.bind_some, runLifoStack_cons_pickup, runLifoStack_append] at hRun
    cases hs₂ : runLifoStack (o :: s₁) mid with
    | none => rw [hs₂, Option.bind_none] at hRun; cases hRun
    | some s₂ =>
      obtain ⟨above', habove', hs₂_eq⟩ :=
        runLifoStack_barrier (above := []) (below := s₁) hd_not_mid hs₂
      rw [hs₂, Option.bind_some, hs₂_eq] at hRun
      have habove'_nil : above' = [] := by
        cases above' with
        | nil => rfl
        | cons y ys =>
          simp only [List.cons_append] at hRun
          by_cases hyo : y = o
          · subst hyo
            rcases mem_of_runLifoStack_eq_some habove' List.mem_cons_self with hnil | hmem
            · cases hnil
            · exact absurd hmem hp_not_mid
          · rw [runLifoStack_cons_delivery_ne hyo] at hRun; cases hRun
      subst habove'_nil
      simp only [List.nil_append, List.cons_append, runLifoStack_cons_delivery_eq] at hRun
      have hmid_bal := isBalancedSignedSeq_of_nodup_of_runLifoStack hmid_app_nodup.1 habove'
      have hblock_run : runLifoStack [] (.pickup o :: mid ++ [.delivery o]) = some [] := by
        rw [List.cons_append, runLifoStack_cons_pickup, runLifoStack_append,
          runLifoStack_of_empty_eq_empty habove' [o], Option.bind_some,
          runLifoStack_cons_delivery_eq, runLifoStack_nil]
      have hblock_bal := isBalancedSignedSeq_of_nodup_of_runLifoStack hblock_nodup hblock_run
      exact ⟨hmid_bal, hblock_bal, extract_wellFormed_of_balanced_mid carried e₁
          (.pickup o :: mid ++ [.delivery o]) e₂ hWF hblock_bal,
        by rw [runLifoStack_append, hs₁, Option.bind_some, hRun]⟩

/-- Matched-pair extraction phrased via `IsLifoPosition`: removing a block
`.pickup o :: mid ++ [.delivery o]` preserves LIFO feasibility on `e₁ ++ e₂`. -/
theorem extract_block_isLifoPosition (carried : List O) (e₁ mid e₂ : List (SignedOrder O)) (o : O)
    (hWF : IsWellFormedSignedTrace carried (e₁ ++ (.pickup o :: mid ++ [.delivery o]) ++ e₂))
    (hlifo : IsLifoPosition
      (fullUnsignedTrace carried (e₁ ++ (.pickup o :: mid ++ [.delivery o]) ++ e₂))
      (fullUnsignedTrace carried (e₁ ++ (.pickup o :: mid ++ [.delivery o]) ++ e₂)).toFinset) :
    IsBalancedSignedSeq mid ∧ IsBalancedSignedSeq (.pickup o :: mid ++ [.delivery o]) ∧
    IsWellFormedSignedTrace carried (e₁ ++ e₂) ∧
    IsLifoPosition (fullUnsignedTrace carried (e₁ ++ e₂))
      (fullUnsignedTrace carried (e₁ ++ e₂)).toFinset := by
  obtain ⟨h1, h2, h3, h4⟩ := extract_block_isBalanced carried e₁ mid e₂ o hWF
    ((isLifoPosition_iff_runLifoStack carried _ hWF).mp hlifo)
  exact ⟨h1, h2, h3, (isLifoPosition_iff_runLifoStack carried (e₁ ++ e₂) h3).mpr h4⟩

/-- **Bridge extraction**: extracting a nonempty nested bridge
`ls.map .pickup ++ ls_mid ++ ls.reverse.map .delivery` (`ls ≠ []`) yields balancedness of
`ls_mid`, the wrapped bridge, and the collapsed bridge `ls.map .pickup ++ ls.reverse.map .delivery`,
while preserving well-formedness and stack acceptance on `e₁ ++ e₂`. -/
theorem extract_bridge_isBalanced (carried : List O) (e₁ ls_mid e₂ : List (SignedOrder O))
    (ls : List O) (hls : ls ≠ [])
    (hWF : IsWellFormedSignedTrace carried
      (e₁ ++ (ls.map SignedOrder.pickup ++ ls_mid ++ ls.reverse.map SignedOrder.delivery) ++ e₂))
    (hRun : runLifoStack carried.reverse
      (e₁ ++ (ls.map SignedOrder.pickup ++ ls_mid ++ ls.reverse.map SignedOrder.delivery) ++ e₂) =
        some []) :
    IsBalancedSignedSeq ls_mid ∧ IsBalancedSignedSeq
      (ls.map SignedOrder.pickup ++ ls_mid ++ ls.reverse.map SignedOrder.delivery) ∧
    IsBalancedSignedSeq (ls.map SignedOrder.pickup ++ ls.reverse.map SignedOrder.delivery) ∧
    IsWellFormedSignedTrace carried (e₁ ++ e₂) ∧
    runLifoStack carried.reverse (e₁ ++ e₂) = some [] := by
  cases ls with
  | nil => exact absurd rfl hls
  | cons o os =>
    have hbridge_eq : (o :: os).map SignedOrder.pickup ++ ls_mid ++
        (o :: os).reverse.map SignedOrder.delivery = .pickup o :: (os.map SignedOrder.pickup ++
          ls_mid ++ os.reverse.map SignedOrder.delivery) ++ [.delivery o] := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    rw [hbridge_eq] at hWF hRun
    obtain ⟨hinner_bal, hfull_bal, hWF_rem, hRun_rem⟩ := extract_block_isBalanced carried e₁
      (os.map SignedOrder.pickup ++ ls_mid ++ os.reverse.map SignedOrder.delivery) e₂ o hWF hRun
    have hpeel : ∀ (ks : List O) (m : List (SignedOrder O)),
        IsBalancedSignedSeq (ks.map SignedOrder.pickup ++ m ++
          ks.reverse.map SignedOrder.delivery) → IsBalancedSignedSeq m := by
      intro ks; induction ks with
      | nil => intro m hm; simpa using hm
      | cons x xs ih =>
        intro m hm
        have hm_eq : (x :: xs).map SignedOrder.pickup ++ m ++
            (x :: xs).reverse.map SignedOrder.delivery = [] ++ (.pickup x ::
              (xs.map SignedOrder.pickup ++ m ++ xs.reverse.map SignedOrder.delivery) ++
              [.delivery x]) ++ [] := by
          simp [List.reverse_cons, List.map_append, List.append_assoc]
        rw [hm_eq] at hm
        have hm_run := hm.2; rw [← List.reverse_nil] at hm_run
        exact ih m (extract_block_isBalanced [] [] _ [] x hm.1 hm_run).1
    have hfull_bal' : IsBalancedSignedSeq ((o :: os).map SignedOrder.pickup ++ ls_mid ++
        (o :: os).reverse.map SignedOrder.delivery) := by rwa [hbridge_eq]
    have hls_nodup : (o :: os).Nodup := List.Nodup.of_map SignedOrder.pickup
      (List.nodup_append.mp (List.nodup_append.mp hfull_bal'.1.events_nodup).1).1
    exact ⟨hpeel os ls_mid hinner_bal, hfull_bal',
      by simpa using isBalancedSignedSeq_bridge hls_nodup isBalancedSignedSeq_nil (by simp),
      hWF_rem, hRun_rem⟩

end BalancedSpliceAndExtraction

section PlanarAndExamples

variable {O : Type*} [DecidableEq O]

/-- The partner index of position `i` in a balanced signed sequence `events`: the unique index
of the opposite signed event (`pickup` vs `delivery`) for the same order `events[i].orderOf`. -/
def balancedSignedSeqPartner (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) (i : Fin events.length) : Fin events.length :=
  ⟨events.idxOf (events[i]).flip,
    List.idxOf_lt_length_of_mem (by simpa using hbal.1.flip_mem_fullSignedTrace (by simp))⟩

theorem balancedSignedSeqPartner_def (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) (i : Fin events.length) :
    (balancedSignedSeqPartner events hbal i).1 = events.idxOf (events[i]).flip := rfl

private lemma getElem_balancedSignedSeqPartner (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) (i : Fin events.length) :
    events[balancedSignedSeqPartner events hbal i] = (events[i]).flip :=
  List.getElem_idxOf (balancedSignedSeqPartner events hbal i).isLt

/-- The partner map on a balanced signed sequence is an involution. -/
theorem balancedSignedSeqPartner_involutive (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) :
    Function.Involutive (balancedSignedSeqPartner events hbal) := fun i ↦ by
  ext; rw [balancedSignedSeqPartner_def, getElem_balancedSignedSeqPartner, SignedOrder.flip_flip]
  exact hbal.1.events_nodup.idxOf_getElem i.1 i.isLt

/-- The partner map of a balanced signed sequence has no fixed points. -/
theorem balancedSignedSeqPartner_ne (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) (i : Fin events.length) :
    balancedSignedSeqPartner events hbal i ≠ i := fun heq ↦ by
  have h1 := getElem_balancedSignedSeqPartner events hbal i
  simp only [heq] at h1; exact (events[i]).flip_ne_self h1.symm

private lemma pickup_of_lt_partner {events : List (SignedOrder O)}
    (hbal : IsBalancedSignedSeq events) {a : Fin events.length}
    (hlt : a < balancedSignedSeqPartner events hbal a) : ∃ oa, events[a] = .pickup oa := by
  cases hev : events[a] with
  | pickup oa => exact ⟨oa, rfl⟩
  | delivery oa =>
    exfalso
    have hp_mem : SignedOrder.pickup oa ∈ events := by
      simpa using (hbal.1.pickup_mem_iff_delivery_mem oa).mpr (hev ▸ List.getElem_mem a.isLt)
    have hord := hbal.1.pickup_lt_delivery (by simpa using hp_mem)
    simp only [fullSignedTrace_nil] at hord
    have ha_idx : events.idxOf (.delivery oa) = a.1 :=
      hev ▸ hbal.1.events_nodup.idxOf_getElem a.1 a.isLt
    have hpa_idx : (balancedSignedSeqPartner events hbal a).1 = events.idxOf (.pickup oa) := by
      rw [balancedSignedSeqPartner_def, hev, SignedOrder.flip_delivery]
    rw [Fin.lt_def, hpa_idx] at hlt; omega

/-- The partner permutation induced by a balanced signed sequence is a noncrossing matching. -/
theorem balancedSignedSeqPartner_isNoncrossingMatching (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) :
    (TauCeti.PerfectMatching.ofInvolutive
      (balancedSignedSeqPartner_involutive events hbal)
      (balancedSignedSeqPartner_ne events hbal)).val.IsNoncrossingMatching := by
  rw [Equiv.Perm.isNoncrossingMatching_iff]; intro a b hab hba hlt
  simp only [TauCeti.PerfectMatching.ofInvolutive_apply] at hba hlt
  obtain ⟨oa, hoa⟩ := pickup_of_lt_partner hbal (lt_trans hab hba)
  obtain ⟨ob, hob⟩ := pickup_of_lt_partner hbal (lt_trans hba hlt)
  have hidx := (isLifoPosition_iff_idxOf hbal.1).mp
    ((isLifoPosition_iff_runLifoStack [] events hbal.1).mpr hbal.2)
  have hoa_mem : SignedOrder.pickup oa ∈ fullSignedTrace [] events := by
    rw [fullSignedTrace_nil, ← hoa]; exact List.getElem_mem a.isLt
  have hob_mem : SignedOrder.pickup ob ∈ fullSignedTrace [] events := by
    rw [fullSignedTrace_nil, ← hob]; exact List.getElem_mem b.isLt
  have ha_idx : events.idxOf (.pickup oa) = a.1 :=
    hoa ▸ hbal.1.events_nodup.idxOf_getElem a.1 a.isLt
  have hb_idx : events.idxOf (.pickup ob) = b.1 :=
    hob ▸ hbal.1.events_nodup.idxOf_getElem b.1 b.isLt
  have hpa_idx : (balancedSignedSeqPartner events hbal a).1 = events.idxOf (.delivery oa) := by
    rw [balancedSignedSeqPartner_def, hoa, SignedOrder.flip_pickup]
  have hpb_idx : (balancedSignedSeqPartner events hbal b).1 = events.idxOf (.delivery ob) := by
    rw [balancedSignedSeqPartner_def, hob, SignedOrder.flip_pickup]
  have hlt_p : (fullSignedTrace [] events).idxOf (.pickup oa) <
      (fullSignedTrace [] events).idxOf (.pickup ob) := by
    simpa [ha_idx, hb_idx] using Fin.lt_def.mp hab
  rcases hidx oa ob hoa_mem hob_mem hlt_p with h1 | h2
  · simp only [fullSignedTrace_nil] at h1
    rw [Fin.lt_def, ← hb_idx, hpa_idx] at hba; exact Nat.lt_asymm hba h1
  · simp only [fullSignedTrace_nil] at h2
    rw [Fin.lt_def, hpa_idx, hpb_idx] at hlt; exact Nat.lt_asymm hlt h2

/-- Constructs a `TauCeti.PlanarMatching` on `Fin events.length` from a balanced signed sequence
`events`, pairing each event with the opposite event of the same order. -/
def balancedSignedSeqToPlanarMatching (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) : TauCeti.PlanarMatching events.length :=
  ⟨TauCeti.PerfectMatching.ofInvolutive (balancedSignedSeqPartner_involutive events hbal)
    (balancedSignedSeqPartner_ne events hbal),
    balancedSignedSeqPartner_isNoncrossingMatching events hbal⟩

theorem balancedSignedSeqToPlanarMatching_def (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) (i : Fin events.length) :
    (balancedSignedSeqToPlanarMatching events hbal).1.val i =
      balancedSignedSeqPartner events hbal i :=
  TauCeti.PerfectMatching.ofInvolutive_apply
    (balancedSignedSeqPartner_involutive events hbal)
    (balancedSignedSeqPartner_ne events hbal) i

/-- The permutation underlying `balancedSignedSeqToPlanarMatching` is a noncrossing matching. -/
theorem balancedSignedSeqToPlanarMatching_isNoncrossingMatching (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) :
    (balancedSignedSeqToPlanarMatching events hbal).1.val.IsNoncrossingMatching :=
  (balancedSignedSeqToPlanarMatching events hbal).2

/-- `balancedSignedSeqToPlanarMatching` pairs `i` with `j` iff `j ≠ i` and `events[j]` has the
same order as `events[i]`. -/
theorem balancedSignedSeqToPlanarMatching_apply_eq_iff (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) (i j : Fin events.length) :
    (balancedSignedSeqToPlanarMatching events hbal).1.val i = j ↔
      j ≠ i ∧ events[j].orderOf = events[i].orderOf := by
  rw [balancedSignedSeqToPlanarMatching_def]
  refine ⟨fun h ↦ h ▸ ⟨balancedSignedSeqPartner_ne events hbal i, by
      rw [getElem_balancedSignedSeqPartner, SignedOrder.orderOf_flip]⟩, fun ⟨hne, heq⟩ ↦ ?_⟩
  have hflip : events[j] = (events[i]).flip := by
    refine SignedOrder.eq_flip_of_ne_of_orderOf_eq (fun hget ↦ hne <| Fin.ext ?_) heq
    have hi := hbal.1.events_nodup.idxOf_getElem i.1 i.isLt
    have hj := hbal.1.events_nodup.idxOf_getElem j.1 j.isLt
    change events.idxOf events[i] = i.1 at hi; change events.idxOf events[j] = j.1 at hj
    rw [hget] at hj; exact hj.symm.trans hi
  ext; rw [balancedSignedSeqPartner_def, ← hflip]
  exact hbal.1.events_nodup.idxOf_getElem j.1 j.isLt

/-- For a balanced signed sequence `events`, the Dyck step at index `i` is `U` iff `events[i]`
is a pickup, and `D` iff `events[i]` is a delivery. -/
theorem dyckStep_balancedSignedSeqToPlanarMatching (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) (i : Fin events.length) :
    (balancedSignedSeqToPlanarMatching events hbal).dyckStep i =
      if events[i].isPickup then DyckStep.U else DyckStep.D := by
  cases hev : events[i] with
  | pickup o =>
    simp only [SignedOrder.isPickup_pickup, ite_true]
    rw [TauCeti.PlanarMatching.dyckStep_eq_U_iff, balancedSignedSeqToPlanarMatching_def,
      Fin.lt_def, balancedSignedSeqPartner_def]
    have hi_idx : events.idxOf (.pickup o) = i.1 :=
      hev ▸ hbal.1.events_nodup.idxOf_getElem i.1 i.isLt
    rw [show events[i].flip = .delivery o by rw [hev]; rfl, ← hi_idx]
    have hp_mem : SignedOrder.pickup o ∈ fullSignedTrace [] events := by
      rw [fullSignedTrace_nil, ← hev]; exact List.getElem_mem i.isLt
    simpa using hbal.1.pickup_lt_delivery hp_mem
  | delivery o =>
    simp only [SignedOrder.isPickup_delivery, Bool.false_eq_true, ite_false]
    rw [TauCeti.PlanarMatching.dyckStep_eq_D_iff, balancedSignedSeqToPlanarMatching_def,
      Fin.lt_def, balancedSignedSeqPartner_def]
    have hi_idx : events.idxOf (.delivery o) = i.1 :=
      hev ▸ hbal.1.events_nodup.idxOf_getElem i.1 i.isLt
    rw [show events[i].flip = .pickup o by rw [hev]; rfl, ← hi_idx]
    have hp_mem : SignedOrder.pickup o ∈ events := by
      simpa using (hbal.1.pickup_mem_iff_delivery_mem o).mpr (hev ▸ List.getElem_mem i.isLt)
    simpa using hbal.1.pickup_lt_delivery (by simpa using hp_mem)

/-- At a pickup event, the induced planar matching opens an arc (`DyckStep.U`). -/
theorem dyckStep_balancedSignedSeqToPlanarMatching_of_pickup {events : List (SignedOrder O)}
    (hbal : IsBalancedSignedSeq events) {i : Fin events.length} {o : O}
    (hi : events[i] = .pickup o) :
    (balancedSignedSeqToPlanarMatching events hbal).dyckStep i = DyckStep.U := by
  rw [dyckStep_balancedSignedSeqToPlanarMatching, hi, SignedOrder.isPickup_pickup]; rfl

/-- At a delivery event, the induced planar matching closes an arc (`DyckStep.D`). -/
theorem dyckStep_balancedSignedSeqToPlanarMatching_of_delivery {events : List (SignedOrder O)}
    (hbal : IsBalancedSignedSeq events) {i : Fin events.length} {o : O}
    (hi : events[i] = .delivery o) :
    (balancedSignedSeqToPlanarMatching events hbal).dyckStep i = DyckStep.D := by
  rw [dyckStep_balancedSignedSeqToPlanarMatching, hi, SignedOrder.isPickup_delivery]; rfl

/-- The Dyck word induced by `balancedSignedSeqToPlanarMatching` maps every `.pickup _` to
`DyckStep.U` and every `.delivery _` to `DyckStep.D`. -/
theorem toList_toDyckWord_balancedSignedSeqToPlanarMatching (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) :
    (TauCeti.PlanarMatching.toDyckWord (balancedSignedSeqToPlanarMatching events hbal)).toList =
      events.map (fun ev ↦ if ev.isPickup then DyckStep.U else DyckStep.D) := by
  rw [TauCeti.PlanarMatching.toList_toDyckWord]
  refine List.ext_getElem (by simp) fun n hn₁ _ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_map]
  exact dyckStep_balancedSignedSeqToPlanarMatching events hbal ⟨n, by simpa using hn₁⟩

/-- Every balanced signed sequence has even length. -/
theorem even_length_of_isBalancedSignedSeq (events : List (SignedOrder O))
    (hbal : IsBalancedSignedSeq events) : Even events.length := by
  have h := (TauCeti.PlanarMatching.toDyckWord
    (balancedSignedSeqToPlanarMatching events hbal)).two_mul_semilength_eq_length
  rw [toList_toDyckWord_balancedSignedSeqToPlanarMatching, List.length_map] at h
  exact ⟨_, by rw [← h, two_mul]⟩

/-- The 4-order, 5-factory vehicle loading trace from Figure 1. -/
def figLoadingTrace : List (SignedOrder (Fin 4)) :=
  [.pickup 0, .pickup 1, .delivery 1, .delivery 0,
   .pickup 2, .pickup 3, .delivery 3, .delivery 2]

theorem figLoadingTrace_def : figLoadingTrace =
    [.pickup 0, .pickup 1, .delivery 1, .delivery 0,
     .pickup 2, .pickup 3, .delivery 3, .delivery 2] := rfl

/-- The Figure 1 loading trace is a balanced signed sequence. -/
theorem figLoadingTrace_isBalanced : IsBalancedSignedSeq figLoadingTrace :=
  isBalancedSignedSeq_of_nodup_of_runLifoStack (by decide) rfl

/-- The Figure 1 loading trace satisfies the position-based LIFO condition. -/
theorem figLoadingTrace_isLifoPosition : IsLifoPosition (fullUnsignedTrace [] figLoadingTrace)
    (fullUnsignedTrace [] figLoadingTrace).toFinset :=
  (isLifoPosition_iff_runLifoStack [] figLoadingTrace figLoadingTrace_isBalanced.1).mpr
    figLoadingTrace_isBalanced.2

/-- The interleaved crossing trace `[.pickup 0, .pickup 1, .delivery 0, .delivery 1]` is
well-formed. -/
theorem crossingTrace_isWellFormed : IsWellFormedSignedTrace []
    ([.pickup (0 : Fin 2), .pickup 1, .delivery 0, .delivery 1] : List (SignedOrder (Fin 2))) := by
  rw [isWellFormedSignedTrace_iff]; refine ⟨by decide, by decide, ?_⟩
  intro o _; fin_cases o <;> decide

/-- The interleaved crossing trace `[.pickup 0, .pickup 1, .delivery 0, .delivery 1]` fails the
deterministic LIFO stack check. -/
theorem crossingTrace_runLifoStack_eq_none : runLifoStack ([] : List (Fin 2))
    [.pickup (0 : Fin 2), .pickup 1, .delivery 0, .delivery 1] = none := by decide

/-- The interleaved crossing trace `[.pickup 0, .pickup 1, .delivery 0, .delivery 1]` violates the
position-based LIFO condition. -/
theorem crossingTrace_not_isLifoPosition : ¬ IsLifoPosition
    (fullUnsignedTrace [] [.pickup (0 : Fin 2), .pickup 1, .delivery 0, .delivery 1])
    (fullUnsignedTrace [] [.pickup (0 : Fin 2), .pickup 1, .delivery 0, .delivery 1]).toFinset := by
  rw [isLifoPosition_iff_runLifoStack [] _ crossingTrace_isWellFormed, List.reverse_nil,
    crossingTrace_runLifoStack_eq_none]; simp

end PlanarAndExamples

end Papers.arxiv_2405_01915
