module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schmid, Stephan Felber, Hugo
   Rincon-Galeana, "Topological Characterization of Stabilizing Consensus", arXiv:2411.07106
   (v1), https://arxiv.org/abs/2411.07106. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07106.MessageAdversaries

/-!
# Section 7.2.4 Delayed Lossy-Link Model Stabilizing Consensus Impossibility

Formalization of the impossibility of deterministic stabilizing consensus with weak validity in
the delayed lossy-link (`DLL`) synchronous message adversary (`§7.2.4`, Felber–Rincon-Galeana),
proved by inductively constructing an infinite `DLL` execution containing arbitrarily late
silent-padded conflicting prefixes (under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Set

section DLLImpossibility

private lemma isLLGraph_toRight : IsLLGraph LLStep.toRight.toGraph :=
  (isLLGraph_iff _).mpr (Or.inl rfl)
private lemma isLLGraph_both : IsLLGraph LLStep.both.toGraph :=
  (isLLGraph_iff _).mpr (Or.inr (Or.inl rfl))
private lemma isLLGraph_toLeft : IsLLGraph LLStep.toLeft.toGraph :=
  (isLLGraph_iff _).mpr (Or.inr (Or.inr rfl))
private lemma isSilentGraph_silent : IsSilentGraph LLStep.silent.toGraph :=
  (isSilentGraph_iff _).mpr rfl

private def patWith (σ : List LLStep) (tail : LLStep) : CommPattern TwoProc :=
  fun r ↦ if h : r < σ.length then σ[r].toGraph else tail.toGraph

private lemma patWith_isDLLPattern (σ : List LLStep) {tail : LLStep}
    (htail : IsLLGraph tail.toGraph) : patWith σ tail ∈ dllPatterns := by
  rw [mem_dllPatterns_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨max t σ.length, le_max_left t σ.length, ?_⟩⟩
  · dsimp only [patWith]
    split_ifs
    · cases σ[t] <;> [exact Or.inl isLLGraph_toRight; exact Or.inl isLLGraph_both;
        exact Or.inl isLLGraph_toLeft; exact Or.inr isSilentGraph_silent]
    · exact Or.inl htail
  · simp only [patWith, Nat.not_lt.mpr (le_max_right t σ.length), ↓reduceDIte]
    exact htail

private lemma patWith_nil (tail : LLStep) : patWith [] tail = fun _ ↦ tail.toGraph := by
  funext r; simp [patWith]

private lemma patWith_prefix_agree (σ τ : List LLStep) (tail₁ tail₂ : LLStep) :
    ∀ r < σ.length, ∀ q p, patWith (σ ++ τ) tail₁ r q p ↔ patWith σ tail₂ r q p := by
  intro r hr q p
  have hr' : r < (σ ++ τ).length := lt_of_lt_of_le hr (by simp)
  simp only [patWith, hr, hr', ↓reduceDIte, List.getElem_append_left hr]

private lemma patWith_append_toRight (σ : List LLStep) :
    patWith (σ ++ [.toRight]) .toRight = patWith σ .toRight := by
  funext r; simp only [patWith, List.length_append, List.length_singleton]
  by_cases hr : r < σ.length
  · simp [hr, Nat.lt_succ_of_lt hr, List.getElem_append_left hr]
  · by_cases hlt : r < σ.length + 1
    · have hreq : r = σ.length := by omega
      subst hreq; simp
    · simp [hr, hlt]

private lemma patWith_append_toLeft (σ : List LLStep) :
    patWith (σ ++ [.toLeft]) .toLeft = patWith σ .toLeft := by
  funext r; simp only [patWith, List.length_append, List.length_singleton]
  by_cases hr : r < σ.length
  · simp [hr, Nat.lt_succ_of_lt hr, List.getElem_append_left hr]
  · by_cases hlt : r < σ.length + 1
    · have hreq : r = σ.length := by omega
      subst hreq; simp
    · simp [hr, hlt]

private lemma syncLocalView_eq_of_ge_no_incoming {V : Type*} (I : TwoProc → V)
    {G₁ G₂ : CommPattern TwoProc} {p : TwoProc} {k : ℕ}
    (hk : syncLocalView I G₁ k p = syncLocalView I G₂ k p)
    (hno₁ : ∀ r ≥ k, ¬ G₁ r p.other p) (hno₂ : ∀ r ≥ k, ¬ G₂ r p.other p)
    {t : ℕ} (ht : k ≤ t) :
    syncLocalView I G₁ t p = syncLocalView I G₂ t p := by
  induction t, ht using Nat.le_induction with
  | base => exact hk
  | succ t ht ih =>
      simp only [syncLocalView_succ, SyncLocalView.step.injEq]
      funext q
      rcases TwoProc.eq_or_eq_other p q with rfl | rfl
      · simp [ih]
      · simp [TwoProc.other_ne p, hno₁ t ht, hno₂ t ht]

private lemma syncLocalView_silent_pad_left {V : Type*} (I : TwoProc → V) (σ : List LLStep)
    (r t : ℕ) :
    syncLocalView I (patWith (σ ++ List.replicate r .silent) .toRight) t .left =
      syncLocalView I (patWith σ .toRight) t .left := by
  by_cases ht : t ≤ σ.length
  · exact syncLocalView_eq_of_prefix rfl
      (fun s hs ↦ patWith_prefix_agree σ (List.replicate r .silent) .toRight .toRight s
        (lt_of_lt_of_le hs ht)) .left
  · have hle : σ.length ≤ t := Nat.le_of_not_ge ht
    refine syncLocalView_eq_of_ge_no_incoming I ?_ ?_ ?_ hle
    · exact syncLocalView_eq_of_prefix rfl
        (patWith_prefix_agree σ (List.replicate r .silent) .toRight .toRight) .left
    · intro s hs
      dsimp only [patWith]
      split_ifs with hslt
      · rw [List.getElem_append_right hs, List.getElem_replicate]
        simp
      · simp
    · intro s hs
      simp [patWith, Nat.not_lt.mpr hs]

private lemma syncLocalView_silent_pad_right {V : Type*} (I : TwoProc → V) (σ : List LLStep)
    (r t : ℕ) :
    syncLocalView I (patWith (σ ++ List.replicate r .silent) .toLeft) t .right =
      syncLocalView I (patWith σ .toLeft) t .right := by
  by_cases ht : t ≤ σ.length
  · exact syncLocalView_eq_of_prefix rfl
      (fun s hs ↦ patWith_prefix_agree σ (List.replicate r .silent) .toLeft .toLeft s
        (lt_of_lt_of_le hs ht)) .right
  · have hle : σ.length ≤ t := Nat.le_of_not_ge ht
    refine syncLocalView_eq_of_ge_no_incoming I ?_ ?_ ?_ hle
    · exact syncLocalView_eq_of_prefix rfl
        (patWith_prefix_agree σ (List.replicate r .silent) .toLeft .toLeft) .right
    · intro s hs
      dsimp only [patWith]
      split_ifs with hslt
      · rw [List.getElem_append_right hs, List.getElem_replicate]
        simp
      · simp
    · intro s hs
      simp [patWith, Nat.not_lt.mpr hs]

private lemma syncLocalView_toRight_both_toLeft_right {V : Type*} (I : TwoProc → V)
    (σ : List LLStep) (t : ℕ) :
    syncLocalView I (patWith (σ ++ [.toRight]) .toLeft) t .right =
      syncLocalView I (patWith (σ ++ [.both]) .toLeft) t .right := by
  by_cases ht : t ≤ σ.length
  · exact syncLocalView_eq_of_prefix rfl (fun s hs q p ↦
      (patWith_prefix_agree σ [.toRight] .toLeft .toLeft s (lt_of_lt_of_le hs ht) q p).trans
        (patWith_prefix_agree σ [.both] .toLeft .toLeft s (lt_of_lt_of_le hs ht) q p).symm)
      (.right : TwoProc)
  · have hle : σ.length + 1 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_not_ge ht)
    refine syncLocalView_eq_of_ge_no_incoming I ?_ ?_ ?_ hle
    · simp only [syncLocalView_succ, SyncLocalView.step.injEq]
      funext q
      have hsub : ∀ p' : TwoProc,
          syncLocalView I (patWith (σ ++ [.toRight]) .toLeft) σ.length p' =
            syncLocalView I (patWith (σ ++ [.both]) .toLeft) σ.length p' := fun p' ↦
        syncLocalView_eq_of_prefix rfl (fun s hs q' r' ↦
          (patWith_prefix_agree σ [.toRight] .toLeft .toLeft s hs q' r').trans
            ((patWith_prefix_agree σ [.both] .toLeft .toLeft s hs q' r').symm)) p'
      have hleft_in : (q = .right ∨ patWith (σ ++ [.toRight]) .toLeft σ.length q .right) ∧
          (q = .right ∨ patWith (σ ++ [.both]) .toLeft σ.length q .right) := by
        cases q <;> simp [patWith]
      simp only [hleft_in.1, hleft_in.2, ↓reduceIte, hsub q]
    · intro s hs
      have hge : ¬ s < (σ ++ [LLStep.toRight]).length := by simp; omega
      simp [patWith, show ¬ s < σ.length + 1 by simpa using hge]
    · intro s hs
      have hge : ¬ s < (σ ++ [LLStep.both]).length := by simp; omega
      simp [patWith, show ¬ s < σ.length + 1 by simpa using hge]

private lemma syncLocalView_both_toLeft_toRight_left {V : Type*} (I : TwoProc → V)
    (σ : List LLStep) (t : ℕ) :
    syncLocalView I (patWith (σ ++ [.both]) .toRight) t .left =
      syncLocalView I (patWith (σ ++ [.toLeft]) .toRight) t .left := by
  by_cases ht : t ≤ σ.length
  · exact syncLocalView_eq_of_prefix rfl (fun s hs q p ↦
      (patWith_prefix_agree σ [.both] .toRight .toRight s (lt_of_lt_of_le hs ht) q p).trans
        (patWith_prefix_agree σ [.toLeft] .toRight .toRight s (lt_of_lt_of_le hs ht) q p).symm)
      (.left : TwoProc)
  · have hle : σ.length + 1 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_not_ge ht)
    refine syncLocalView_eq_of_ge_no_incoming I ?_ ?_ ?_ hle
    · simp only [syncLocalView_succ, SyncLocalView.step.injEq]
      funext q
      have hsub : ∀ p' : TwoProc,
          syncLocalView I (patWith (σ ++ [.both]) .toRight) σ.length p' =
            syncLocalView I (patWith (σ ++ [.toLeft]) .toRight) σ.length p' := fun p' ↦
        syncLocalView_eq_of_prefix rfl (fun s hs q' r' ↦
          (patWith_prefix_agree σ [.both] .toRight .toRight s hs q' r').trans
            ((patWith_prefix_agree σ [.toLeft] .toRight .toRight s hs q' r').symm)) p'
      have hright_in : (q = .left ∨ patWith (σ ++ [.both]) .toRight σ.length q .left) ∧
          (q = .left ∨ patWith (σ ++ [.toLeft]) .toRight σ.length q .left) := by
        cases q <;> simp [patWith]
      simp only [hright_in.1, hright_in.2, ↓reduceIte, hsub q]
    · intro s hs
      have hge : ¬ s < (σ ++ [LLStep.both]).length := by simp; omega
      simp [patWith, show ¬ s < σ.length + 1 by simpa using hge]
    · intro s hs
      have hge : ¬ s < (σ ++ [LLStep.toLeft]).length := by simp; omega
      simp [patWith, show ¬ s < σ.length + 1 by simpa using hge]

/-- Delayed lossy-link stabilizing consensus impossibility (`§7.2.4`, Felber–Rincon-Galeana) for
any nontrivial value type `V`: no deterministic stabilizing consensus algorithm exists on
`dllModel V`. -/
theorem dllModel_not_solvesStabilizing_of_nontrivial (V : Type*) [Nontrivial V] :
    ¬ ∃ Δ : TwoProc → SyncConfig TwoProc V → V,
      (dllModel V).toSystemModel.SolvesStabilizing Δ := by
  classical
  rintro ⟨Δ, hΔ⟩
  rw [dllModel_toSystemModel] at hΔ
  let M := maSystemModel TwoProc V dllPatterns
  obtain ⟨v₀, v₁, hvne⟩ := exists_pair_ne V
  let I₀₁ : TwoProc → V := fun p ↦ match p with | .left => v₀ | .right => v₁
  let admPat : ∀ (I : TwoProc → V) (σ : List LLStep) (tail : LLStep),
      IsLLGraph tail.toGraph → syncExec I (patWith σ tail) ∈ M.admissible :=
    fun I σ tail htail ↦ (maSystemModel_admissible_iff).mpr
      ⟨I, patWith σ tail, patWith_isDLLPattern σ htail, rfl⟩
  let dec : List LLStep → LLStep → V := fun σ tail ↦
    if h : IsLLGraph tail.toGraph then
      M.stabGlobalDecision Δ hΔ ⟨syncExec I₀₁ (patWith σ tail), admPat I₀₁ σ tail h⟩
    else v₀
  have hdec_eq : ∀ σ (tail : LLStep) (ht : IsLLGraph tail.toGraph),
      dec σ tail = M.stabGlobalDecision Δ hΔ
        ⟨syncExec I₀₁ (patWith σ tail), admPat I₀₁ σ tail ht⟩ := fun σ tail ht ↦ by
    simp [dec, ht]
  have hdec_nil_R : dec [] .toRight = v₀ := by
    rw [hdec_eq [] .toRight isLLGraph_toRight]
    let γ₀ : M.admissible := ⟨syncExec (fun _ ↦ v₀) (patWith [] .toRight),
      admPat (fun _ ↦ v₀) [] .toRight isLLGraph_toRight⟩
    have hind : ∀ t, M.indist .left (syncExec I₀₁ (patWith [] .toRight) t) (γ₀.1 t) := by
      intro t
      rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
      refine syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ ?_
      have hql : q = .left := by
        induction t with
        | zero => simpa using hq
        | succ t ih =>
            obtain ⟨s, hs, hqs⟩ := (mem_syncHeard_succ_iff (patWith [] .toRight) t .left q).mp hq
            rcases hs with rfl | hs
            · exact ih hqs
            · rw [patWith_nil] at hs
              cases s
              · exact ih hqs
              · exact absurd hs LLStep.not_toRight_right_left
      subst hql; rfl
    have heq := M.stabGlobalDecision_eq_of_forall_indist hΔ
      (γ := ⟨syncExec I₀₁ (patWith [] .toRight), admPat I₀₁ [] .toRight isLLGraph_toRight⟩)
      (δ := γ₀) (by simp [M]) (by simp [M]) hind
    have hval : M.IsValent v₀ γ₀.1 := (M.isValent_iff).mpr ⟨γ₀.2, fun p ↦ by simp [M, γ₀]⟩
    exact heq.trans (M.stabGlobalDecision_eq_of_isValent hΔ hval)
  have hdec_nil_L : dec [] .toLeft = v₁ := by
    rw [hdec_eq [] .toLeft isLLGraph_toLeft]
    let γ₁ : M.admissible := ⟨syncExec (fun _ ↦ v₁) (patWith [] .toLeft),
      admPat (fun _ ↦ v₁) [] .toLeft isLLGraph_toLeft⟩
    have hind : ∀ t, M.indist .right (syncExec I₀₁ (patWith [] .toLeft) t) (γ₁.1 t) := by
      intro t
      rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
      refine syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ ?_
      have hqr : q = .right := by
        induction t with
        | zero => simpa using hq
        | succ t ih =>
            obtain ⟨s, hs, hqs⟩ := (mem_syncHeard_succ_iff (patWith [] .toLeft) t .right q).mp hq
            rcases hs with rfl | hs
            · exact ih hqs
            · rw [patWith_nil] at hs
              cases s
              · exact absurd hs LLStep.not_toLeft_left_right
              · exact ih hqs
      subst hqr; rfl
    have heq := M.stabGlobalDecision_eq_of_forall_indist hΔ
      (γ := ⟨syncExec I₀₁ (patWith [] .toLeft), admPat I₀₁ [] .toLeft isLLGraph_toLeft⟩)
      (δ := γ₁) (by simp [M]) (by simp [M]) hind
    have hval : M.IsValent v₁ γ₁.1 := (M.isValent_iff).mpr ⟨γ₁.2, fun p ↦ by simp [M, γ₁]⟩
    exact heq.trans (M.stabGlobalDecision_eq_of_isValent hΔ hval)
  have step : ∀ σ : List LLStep, dec σ .toRight ≠ dec σ .toLeft →
      Σ' (r : ℕ) (g : LLStep),
        1 ≤ r ∧ IsLLGraph g.toGraph ∧
        Δ .left (syncExec I₀₁ (patWith (σ ++ List.replicate r .silent ++ [g]) .toRight)
          (σ.length + r)) = dec σ .toRight ∧
        Δ .right (syncExec I₀₁ (patWith (σ ++ List.replicate r .silent ++ [g]) .toRight)
          (σ.length + r)) = dec σ .toLeft ∧
        dec (σ ++ List.replicate r .silent ++ [g]) .toRight ≠
          dec (σ ++ List.replicate r .silent ++ [g]) .toLeft := by
    intro σ hne
    have exL := M.stabGlobalDecision_spec Δ hΔ
      ⟨syncExec I₀₁ (patWith σ .toRight), admPat I₀₁ σ .toRight isLLGraph_toRight⟩
      .left (by simp [M])
    have exR := M.stabGlobalDecision_spec Δ hΔ
      ⟨syncExec I₀₁ (patWith σ .toLeft), admPat I₀₁ σ .toLeft isLLGraph_toLeft⟩
      .right (by simp [M])
    let T_l : ℕ := Classical.choose exL
    have hT_l : ∀ t ≥ T_l, Δ .left (syncExec I₀₁ (patWith σ .toRight) t) =
        M.stabGlobalDecision Δ hΔ
          ⟨syncExec I₀₁ (patWith σ .toRight), admPat I₀₁ σ .toRight isLLGraph_toRight⟩ :=
      Classical.choose_spec exL
    let T_r : ℕ := Classical.choose exR
    have hT_r : ∀ t ≥ T_r, Δ .right (syncExec I₀₁ (patWith σ .toLeft) t) =
        M.stabGlobalDecision Δ hΔ
          ⟨syncExec I₀₁ (patWith σ .toLeft), admPat I₀₁ σ .toLeft isLLGraph_toLeft⟩ :=
      Classical.choose_spec exR
    let r : ℕ := max T_l T_r + 1
    have hr1 : 1 ≤ r := by omega
    let σ' : List LLStep := σ ++ List.replicate r .silent
    have hT_l' : T_l ≤ σ.length + r := by omega
    have hT_r' : T_r ≤ σ.length + r := by omega
    have hdec_σ'_R : dec σ' .toRight = dec σ .toRight := by
      rw [hdec_eq σ' .toRight isLLGraph_toRight, hdec_eq σ .toRight isLLGraph_toRight]
      exact M.stabGlobalDecision_eq_of_forall_indist hΔ (p := .left)
        (by simp [M]) (by simp [M]) fun t ↦ by
          rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
          exact syncLocalView_silent_pad_left I₀₁ σ r t
    have hdec_σ'_L : dec σ' .toLeft = dec σ .toLeft := by
      rw [hdec_eq σ' .toLeft isLLGraph_toLeft, hdec_eq σ .toLeft isLLGraph_toLeft]
      exact M.stabGlobalDecision_eq_of_forall_indist hΔ (p := .right)
        (by simp [M]) (by simp [M]) fun t ↦ by
          rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
          exact syncLocalView_silent_pad_right I₀₁ σ r t
    have hleft_out : ∀ g : LLStep,
        Δ .left (syncExec I₀₁ (patWith (σ' ++ [g]) .toRight) (σ.length + r)) =
          dec σ .toRight := fun g ↦ by
      have hind1 : M.indist .left
          (syncExec I₀₁ (patWith (σ' ++ [g]) .toRight) (σ.length + r))
          (syncExec I₀₁ (patWith σ' .toRight) (σ.length + r)) := by
        rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
        exact syncLocalView_eq_of_prefix rfl (fun s hs ↦
          patWith_prefix_agree σ' [g] .toRight .toRight s (by simpa [σ'] using hs)) .left
      have hind2 : M.indist .left
          (syncExec I₀₁ (patWith σ' .toRight) (σ.length + r))
          (syncExec I₀₁ (patWith σ .toRight) (σ.length + r)) := by
        rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
        exact syncLocalView_silent_pad_left I₀₁ σ r (σ.length + r)
      rw [hΔ.isAlg.eq_of_indist hind1, hΔ.isAlg.eq_of_indist hind2]
      rw [hdec_eq σ .toRight isLLGraph_toRight]
      exact hT_l (σ.length + r) hT_l'
    have hright_out : ∀ g : LLStep,
        Δ .right (syncExec I₀₁ (patWith (σ' ++ [g]) .toRight) (σ.length + r)) =
          dec σ .toLeft := fun g ↦ by
      have hind1 : M.indist .right
          (syncExec I₀₁ (patWith (σ' ++ [g]) .toRight) (σ.length + r))
          (syncExec I₀₁ (patWith σ' .toLeft) (σ.length + r)) := by
        rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
        exact syncLocalView_eq_of_prefix rfl (fun s hs ↦
          patWith_prefix_agree σ' [g] .toRight .toLeft s (by simpa [σ'] using hs)) .right
      have hind2 : M.indist .right
          (syncExec I₀₁ (patWith σ' .toLeft) (σ.length + r))
          (syncExec I₀₁ (patWith σ .toLeft) (σ.length + r)) := by
        rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
        exact syncLocalView_silent_pad_right I₀₁ σ r (σ.length + r)
      rw [hΔ.isAlg.eq_of_indist hind1, hΔ.isAlg.eq_of_indist hind2]
      rw [hdec_eq σ .toLeft isLLGraph_toLeft]
      exact hT_r (σ.length + r) hT_r'
    have ha : dec (σ' ++ [.toRight]) .toRight = dec σ .toRight := by
      calc dec (σ' ++ [.toRight]) .toRight
        _ = M.stabGlobalDecision Δ hΔ
              ⟨syncExec I₀₁ (patWith (σ' ++ [.toRight]) .toRight),
                admPat I₀₁ (σ' ++ [.toRight]) .toRight isLLGraph_toRight⟩ :=
            hdec_eq (σ' ++ [.toRight]) .toRight isLLGraph_toRight
        _ = M.stabGlobalDecision Δ hΔ
              ⟨syncExec I₀₁ (patWith σ' .toRight), admPat I₀₁ σ' .toRight isLLGraph_toRight⟩ := by
            congr 1; exact Subtype.ext (congrArg (syncExec I₀₁) (patWith_append_toRight σ'))
        _ = dec σ' .toRight := (hdec_eq σ' .toRight isLLGraph_toRight).symm
        _ = dec σ .toRight := hdec_σ'_R
    have hf : dec (σ' ++ [.toLeft]) .toLeft = dec σ .toLeft := by
      calc dec (σ' ++ [.toLeft]) .toLeft
        _ = M.stabGlobalDecision Δ hΔ
              ⟨syncExec I₀₁ (patWith (σ' ++ [.toLeft]) .toLeft),
                admPat I₀₁ (σ' ++ [.toLeft]) .toLeft isLLGraph_toLeft⟩ :=
            hdec_eq (σ' ++ [.toLeft]) .toLeft isLLGraph_toLeft
        _ = M.stabGlobalDecision Δ hΔ
              ⟨syncExec I₀₁ (patWith σ' .toLeft), admPat I₀₁ σ' .toLeft isLLGraph_toLeft⟩ := by
            congr 1; exact Subtype.ext (congrArg (syncExec I₀₁) (patWith_append_toLeft σ'))
        _ = dec σ' .toLeft := (hdec_eq σ' .toLeft isLLGraph_toLeft).symm
        _ = dec σ .toLeft := hdec_σ'_L
    have hbc : dec (σ' ++ [.toRight]) .toLeft = dec (σ' ++ [.both]) .toLeft := by
      rw [hdec_eq (σ' ++ [LLStep.toRight]) .toLeft isLLGraph_toLeft,
        hdec_eq (σ' ++ [LLStep.both]) .toLeft isLLGraph_toLeft]
      exact M.stabGlobalDecision_eq_of_forall_indist hΔ (p := .right)
        (by simp [M]) (by simp [M]) fun t ↦ by
          rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
          exact syncLocalView_toRight_both_toLeft_right I₀₁ σ' t
    have hde : dec (σ' ++ [.both]) .toRight = dec (σ' ++ [.toLeft]) .toRight := by
      rw [hdec_eq (σ' ++ [LLStep.both]) .toRight isLLGraph_toRight,
        hdec_eq (σ' ++ [LLStep.toLeft]) .toRight isLLGraph_toRight]
      exact M.stabGlobalDecision_eq_of_forall_indist hΔ (p := .left)
        (by simp [M]) (by simp [M]) fun t ↦ by
          rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
          exact syncLocalView_both_toLeft_toRight_left I₀₁ σ' t
    by_cases h1 : dec (σ' ++ [.toRight]) .toRight ≠ dec (σ' ++ [.toRight]) .toLeft
    · exact ⟨r, .toRight, hr1, isLLGraph_toRight, hleft_out .toRight, hright_out .toRight, h1⟩
    · by_cases h2 : dec (σ' ++ [.both]) .toRight ≠ dec (σ' ++ [.both]) .toLeft
      · exact ⟨r, .both, hr1, isLLGraph_both, hleft_out .both, hright_out .both, h2⟩
      · have h3 : dec (σ' ++ [.toLeft]) .toRight ≠ dec (σ' ++ [.toLeft]) .toLeft := by
          push Not at h1 h2
          rw [← hde, h2, ← hbc, ← h1, ha, hf]
          exact hne
        exact ⟨r, .toLeft, hr1, isLLGraph_toLeft, hleft_out .toLeft, hright_out .toLeft, h3⟩
  let Chain := Σ' σ : List LLStep, dec σ .toRight ≠ dec σ .toLeft
  let chainStep : ℕ → Σ' (c : Chain), ℕ × LLStep := fun n ↦
    Nat.rec ⟨⟨[], by rw [hdec_nil_R, hdec_nil_L]; exact hvne⟩, (0, .toRight)⟩
      (fun _ ih ↦
        let ⟨r, g, _, _, _, _, hnext⟩ := step ih.1.1 ih.1.2
        ⟨⟨ih.1.1 ++ List.replicate r .silent ++ [g], hnext⟩, (r, g)⟩) n
  let pref : ℕ → List LLStep := fun n ↦ (chainStep n).1.1
  let blockInfo : ∀ n, Σ' (r : ℕ) (g : LLStep),
      1 ≤ r ∧ IsLLGraph g.toGraph ∧
      pref (n + 1) = pref n ++ List.replicate r .silent ++ [g] ∧
      Δ .left (syncExec I₀₁ (patWith (pref (n + 1)) .toRight) ((pref n).length + r)) =
        dec (pref n) .toRight ∧
      Δ .right (syncExec I₀₁ (patWith (pref (n + 1)) .toRight) ((pref n).length + r)) =
        dec (pref n) .toLeft := fun n ↦ by
    let s := step (chainStep n).1.1 (chainStep n).1.2
    refine ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, ?_, s.2.2.2.2.1, s.2.2.2.2.2.1⟩
    rfl
  have hlen_ge : ∀ n : ℕ, n ≤ (pref n).length := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
        obtain ⟨r, g, hr1, _, hpeq, _, _⟩ := blockInfo n
        rw [hpeq]
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
  have hpre_succ : ∀ a : ℕ, pref a <+: pref (a + 1) := fun a ↦ by
    obtain ⟨r, g, _, _, hpeq, _, _⟩ := blockInfo a
    exact ⟨List.replicate r .silent ++ [g], by rw [hpeq, List.append_assoc]⟩
  have hpre : ∀ {m n : ℕ}, m ≤ n → pref m <+: pref n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ _ _ ih => exact ih.trans (hpre_succ _)
  let G_lim : CommPattern TwoProc := fun t ↦
    if h : t < (pref (t + 1)).length then (pref (t + 1))[t].toGraph else LLStep.toRight.toGraph
  have hG_agree : ∀ n t (ht : t < (pref n).length),
      G_lim t = (pref n)[t].toGraph := by
    intro n t ht
    have ht1 : t < (pref (t + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self t) (hlen_ge (t + 1))
    simp only [G_lim, ht1, ↓reduceDIte]
    rcases le_or_gt (t + 1) n with hle | hlt
    · exact congrArg LLStep.toGraph ((hpre hle).getElem ht1)
    · exact congrArg LLStep.toGraph ((hpre hlt.le).getElem ht).symm
  have hG_dll : G_lim ∈ dllPatterns := by
    rw [mem_dllPatterns_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have ht1 : t < (pref (t + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self t) (hlen_ge (t + 1))
      rw [hG_agree (t + 1) t ht1]
      cases (pref (t + 1))[t] <;>
        [exact Or.inl isLLGraph_toRight; exact Or.inl isLLGraph_both;
          exact Or.inl isLLGraph_toLeft; exact Or.inr isSilentGraph_silent]
    · obtain ⟨r, g, hr1, hgLL, hpeq, _, _⟩ := blockInfo t
      let s := (pref t).length + r
      have hs_ge : t ≤ s := le_trans (hlen_ge t) (Nat.le_add_right _ _)
      have hs_lt : s < (pref (t + 1)).length := by
        rw [hpeq]; simp [s]
      refine ⟨s, hs_ge, ?_⟩
      rw [hG_agree (t + 1) s hs_lt]
      have hidx : (pref (t + 1))[s] = g := by
        revert hs_lt
        rw [hpeq]
        intro hs_lt
        simp only [s, List.append_assoc]
        rw [List.getElem_append_right (by simp)]
        simp
      simpa [hidx] using hgLL
  have hG_adm : syncExec I₀₁ G_lim ∈ M.admissible :=
    (maSystemModel_admissible_iff).mpr ⟨I₀₁, G_lim, hG_dll, rfl⟩
  obtain ⟨v, hv⟩ := hΔ.agreement (syncExec I₀₁ G_lim) hG_adm
  obtain ⟨T_l, hT_l⟩ := hv .left (by simp)
  obtain ⟨T_r, hT_r⟩ := hv .right (by simp)
  let n := max T_l T_r
  obtain ⟨r, g, hr1, _, hpeq, hL, hR⟩ := blockInfo n
  let k := (pref n).length + r
  have hk_ge : n ≤ k := le_trans (hlen_ge n) (Nat.le_add_right _ _)
  have hk_lt : k < (pref (n + 1)).length := by rw [hpeq]; simp [k]
  have hind : ∀ p, M.indist p (syncExec I₀₁ G_lim k)
      (syncExec I₀₁ (patWith (pref (n + 1)) .toRight) k) := fun p ↦ by
    rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
    refine syncLocalView_eq_of_prefix rfl (fun s hs q p' ↦ ?_) p
    have hslt : s < (pref (n + 1)).length := lt_trans hs hk_lt
    rw [hG_agree (n + 1) s hslt]
    simp [patWith, hslt]
  have hvl : Δ .left (syncExec I₀₁ G_lim k) = v := hT_l k (le_trans (le_max_left T_l T_r) hk_ge)
  have hvr : Δ .right (syncExec I₀₁ G_lim k) = v := hT_r k (le_trans (le_max_right T_l T_r) hk_ge)
  have hdec_eq' : dec (pref n) .toRight = dec (pref n) .toLeft := by
    rw [← hL, ← hR, ← hΔ.isAlg.eq_of_indist (hind .left), ← hΔ.isAlg.eq_of_indist (hind .right),
      hvl, hvr]
  exact (chainStep n).1.2 hdec_eq'

theorem dllModel_not_solvesStabilizing :
    ¬ ∃ Δ : TwoProc → SyncConfig TwoProc Bool → Bool,
      (dllModel Bool).toSystemModel.SolvesStabilizing Δ :=
  dllModel_not_solvesStabilizing_of_nontrivial Bool

end DLLImpossibility

end Papers.arxiv_2411_07106
