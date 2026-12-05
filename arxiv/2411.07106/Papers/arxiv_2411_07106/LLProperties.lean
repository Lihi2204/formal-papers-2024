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
public import Papers.arxiv_2411_07106.StabilizingChar
public import Papers.arxiv_2411_07106.TerminatingChar
public import Papers.arxiv_2411_07106.SeparationAndLimits

/-!
# Sections 7.2.1 & 7.2.3: Lossy-Link Models and Safe MinMax Topological Properties

Topological and global-decision properties for the lossy-link models (`LL^ω`, `♢LL`, `BDLL`,
and `LL \ {←^ω}` in `§7.2.1`) and for `safeMinMaxAlg` under bounded rootedness (`§7.2.3`):

1. `§7.2.1` (`diamondLLModel`, `llModel`): nonempty broadcasters, exact characterization of
   `stabGlobalDecision minMaxAlg` as `min_{b ∈ bc(γ)} I_b(γ)`, semi-openness and properness of
   decision sets in `nonunifTopology`, included-boundary characterizations (including the `Bool`
   distance-0 boundary equivalence), connectedness of `llModel` in `nonunifTopology`, terminating
   consensus impossibility, and `llNoAllLeftAlg` solving strong uniform terminating consensus on
   `LL \ {←^ω}`.
2. `§7.2.3` (`safeMinMaxAlg`): exact characterization of `stabGlobalDecision (safeMinMaxAlg θ)`
   under any `IsBoundedRooted` message adversary, semi-openness/properness on `diamondLLModel`
   and on `bdllModel` for `Subsingleton V`, together with the non-properness obstruction on
   `bdllModel` for `[Nontrivial V]` where `nonunifDist` fails the triangle inequality and every
   decision set has empty `nonunifTopology`-interior (under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Function Set TopologicalSpace
open scoped Topology

section Helpers

private lemma isLLGraph_toRight : IsLLGraph LLStep.toRight.toGraph :=
  (isLLGraph_iff _).mpr (Or.inl rfl)
private lemma isLLGraph_both : IsLLGraph LLStep.both.toGraph :=
  (isLLGraph_iff _).mpr (Or.inr (Or.inl rfl))
private lemma isLLGraph_toLeft : IsLLGraph LLStep.toLeft.toGraph :=
  (isLLGraph_iff _).mpr (Or.inr (Or.inr rfl))
private lemma isSilentGraph_silent : IsSilentGraph LLStep.silent.toGraph :=
  (isSilentGraph_iff _).mpr rfl

private lemma syncHeard_eq_singleton_of_never_twoProc {G : CommPattern TwoProc} {p : TwoProc}
    (hnever : ∀ t, ¬ G t p.other p) (t : ℕ) : syncHeard G t p = {p} := by
  induction t with
  | zero => simp
  | succ t ih =>
      ext x; simp only [mem_syncHeard_succ_iff, mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨p, Or.inl rfl, by rw [ih, hx]; exact mem_singleton p⟩⟩
      rintro ⟨q, hq, hxq⟩
      rcases TwoProc.eq_or_eq_other p q with rfl | rfl
      · rwa [ih, mem_singleton_iff] at hxq
      · exact False.elim (hq.elim (TwoProc.other_ne p) (hnever t))

private lemma mem_broadcasters_of_edge_ma {V : Type*} (MA : Set (CommPattern TwoProc))
    {I : TwoProc → V} {G : CommPattern TwoProc} {p q : TwoProc} (hpq : p ≠ q) {t : ℕ}
    (ht : G t p q) : p ∈ (maHOSystem TwoProc V MA).broadcasters (syncExec I G) := by
  rw [maHOSystem_broadcasters_iff]; intro r
  rcases TwoProc.eq_or_eq_other p r with hr | hr
  · exact ⟨0, hr ▸ self_mem_syncHeard G 0 p⟩
  · obtain rfl : r = q := by
      cases p <;> cases q <;> cases r <;> first | rfl | contradiction | simp at hr
    exact ⟨t + 1, (mem_syncHeard_succ_iff G t r p).mpr ⟨p, Or.inr ht, self_mem_syncHeard G t p⟩⟩

private lemma not_mem_broadcasters_of_never_ma {V : Type*} (MA : Set (CommPattern TwoProc))
    {I : TwoProc → V} {G : CommPattern TwoProc} {p q : TwoProc} (hpq : p ≠ q)
    (hnever : ∀ t, ¬ G t p q) : p ∉ (maHOSystem TwoProc V MA).broadcasters (syncExec I G) := by
  rw [maHOSystem_broadcasters_iff]; intro hall; obtain ⟨t, ht⟩ := hall q
  have hnev' : ∀ s, ¬ G s q.other q := fun s ↦
    (by cases p <;> cases q <;> first | exact absurd rfl hpq | simp : q.other = p) ▸ hnever s
  rw [syncHeard_eq_singleton_of_never_twoProc hnev' t, mem_singleton_iff] at ht; exact hpq ht

private lemma ma_nonempty_broadcasters_of_diamondLL {V : Type*} (MA : Set (CommPattern TwoProc))
    (I : TwoProc → V) {G : CommPattern TwoProc} (hG : G ∈ diamondLLPatterns) :
    ((maHOSystem TwoProc V MA).broadcasters (syncExec I G)).Nonempty := by
  obtain ⟨T, _, hsuf⟩ := (mem_diamondLLPatterns_iff).mp hG
  rcases (isLLGraph_iff _).mp (hsuf T le_rfl) with h | h | h
  · exact ⟨.left, mem_broadcasters_of_edge_ma MA (by decide) (by simp [h] : G T .left .right)⟩
  · exact ⟨.left, mem_broadcasters_of_edge_ma MA (by decide) (by simp [h] : G T .left .right)⟩
  · exact ⟨.right, mem_broadcasters_of_edge_ma MA (by decide) (by simp [h] : G T .right .left)⟩

private lemma exists_edge_of_localView_eq {V : Type*} {I₁ I₂ : TwoProc → V}
    {G₁ G₂ : CommPattern TwoProc} {t : ℕ} {a b : TwoProc} (hab : b ≠ a)
    (h : syncLocalView I₁ G₁ (t + 1) a = syncLocalView I₂ G₂ (t + 1) a)
    (he : G₁ t b a) : G₂ t b a := by
  simp only [syncLocalView_succ, SyncLocalView.step.injEq] at h
  have hfn := congrFun h b; simp only [Or.inr he, ↓reduceIte] at hfn
  by_contra hnot; have h2 : ¬ (b = a ∨ G₂ t b a) := fun h' ↦ h'.elim hab hnot; simp [h2] at hfn

private lemma mem_of_isOpen_nonunif_of_dist_zero {P C V : Type*} {M : SystemModel P C V}
    {U : Set M.admissible} (hU : @IsOpen M.admissible M.nonunifTopology U)
    {x y : M.admissible} (hx : x ∈ U) (h0 : M.nonunifDist x.1 y.1 = 0) : y ∈ U := by
  rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU x hx
  exact hball (QuasiUniformity.mem_forwardOpenBall.mpr (h0 ▸ hr))

private lemma nonunifDist_eq_zero_of_localView_eq {V : Type*}
    {MA : Set (CommPattern TwoProc)} {x y : ℕ → SyncConfig TwoProc V}
    (p : TwoProc) (hv : ∀ t, (x t).localView p = (y t).localView p) :
    (maSystemModel TwoProc V MA).nonunifDist x y = 0 := by
  let M := maSystemModel TwoProc V MA
  refine le_antisymm ((M.nonunifDist_le_viewDist (p := p) (by simp [M])).trans_eq ?_)
    (M.nonunifDist_nonneg x y)
  rw [M.viewDist_eq_zero_iff_obExec]
  exact ⟨fun t ↦ (maSystemModel_indist_iff).mpr (hv t), by simp [M], by simp [M]⟩

private lemma exists_nat_mem_of_isOpen_nonunif_sync {V : Type*}
    {MA : Set (CommPattern TwoProc)} {U : Set (maSystemModel TwoProc V MA).admissible}
    (hU : @IsOpen (maSystemModel TwoProc V MA).admissible
      (maSystemModel TwoProc V MA).nonunifTopology U)
    {γ : (maSystemModel TwoProc V MA).admissible} (hγ : γ ∈ U) :
    ∃ k : ℕ, ∀ p : TwoProc, ∀ δ : (maSystemModel TwoProc V MA).admissible,
      (∀ t ≤ k, (γ.1 t).localView p = (δ.1 t).localView p) → δ ∈ U := by
  let M := maSystemModel TwoProc V MA
  rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU γ hγ; obtain ⟨k, hk⟩ := exists_inv_two_pow_lt hr
  exact ⟨k, fun p δ hv ↦ hball (QuasiUniformity.mem_forwardOpenBall.mpr <|
    lt_of_le_of_lt (M.nonunifDist_le_viewDist (p := p) (by simp [M]))
      (lt_trans ((M.viewDist_lt_inv_two_pow_iff p γ.1 δ.1 k).mpr
        fun t ht ↦ ⟨(maSystemModel_indist_iff).mpr (hv t ht), by simp [M], by simp [M]⟩) hk))⟩

private lemma bdll_of_eventually_ll {G : CommPattern TwoProc}
    (hstep : ∀ t, IsLLGraph (G t) ∨ IsSilentGraph (G t)) {L : ℕ} (hLL : ∀ t ≥ L, IsLLGraph (G t)) :
    G ∈ bdllPatterns :=
  (mem_bdllPatterns_iff).mpr ⟨hstep, L, fun t ↦ if ht : t < L then
    ⟨L, ht.le, Nat.le_add_left L t, hLL L le_rfl⟩
    else ⟨t, le_rfl, Nat.le_add_right t L, hLL t (Nat.le_of_not_lt ht)⟩⟩

private lemma syncLocalView_eq_of_no_edge {V : Type*} {p q : TwoProc} (hpq : p ≠ q)
    (I : TwoProc → V) {G₁ G₂ : CommPattern TwoProc} {m K : ℕ}
    (hm : ∀ t ≤ m, syncLocalView I G₁ t p = syncLocalView I G₂ t p)
    (hno : ∀ t, m ≤ t → t < K → ¬ G₁ t q p ∧ ¬ G₂ t q p) :
    ∀ t ≤ K, syncLocalView I G₁ t p = syncLocalView I G₂ t p := by
  intro t ht; induction t with
  | zero => exact hm 0 (Nat.zero_le m)
  | succ r ih =>
      by_cases hrm : r + 1 ≤ m
      · exact hm (r + 1) hrm
      · have hrK : r < K := lt_of_lt_of_le (Nat.lt_succ_self r) ht
        obtain ⟨hn1, hn2⟩ := hno r (by omega) hrK; have hr := ih (le_of_lt hrK)
        rw [syncLocalView_succ, syncLocalView_succ, SyncLocalView.step.injEq]; funext x
        have hx : x = p ∨ x = q := by cases p <;> cases q <;> cases x <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hpq
        rcases hx with rfl | rfl <;> [simp [hr]; simp [hpq.symm, hn1, hn2]]

private lemma localView_syncExec_eq_of_prefix_no_edge {V : Type*} (I : TwoProc → V)
    {G₁ G₂ : CommPattern TwoProc} (p : TwoProc) (m K : ℕ) (hpre : ∀ s < m, G₁ s = G₂ s)
    (hno : ∀ t, m ≤ t → t < K → ¬ G₁ t p.other p ∧ ¬ G₂ t p.other p) :
    ∀ t ≤ K, (syncExec I G₁ t).localView p = (syncExec I G₂ t).localView p := fun t ht ↦ by
  simp only [localView_syncExec]
  exact syncLocalView_eq_of_no_edge (TwoProc.other_ne p).symm I (m := m) (fun r hr ↦
    syncLocalView_eq_of_prefix rfl
      (fun s hs _ _ ↦ by rw [hpre s (lt_of_lt_of_le hs hr)]) p) hno t ht

private lemma mem_of_no_edge_ball {V : Type*} {MA : Set (CommPattern TwoProc)}
    {U : Set (maSystemModel TwoProc V MA).admissible} {I : TwoProc → V} {G₁ : CommPattern TwoProc}
    {k : ℕ} (hk : ∀ p : TwoProc, ∀ δ : (maSystemModel TwoProc V MA).admissible,
      (∀ t ≤ k, (syncExec I G₁ t).localView p = (δ.1 t).localView p) → δ ∈ U)
    (p : TwoProc) {G₂ : CommPattern TwoProc} (hG₂ : G₂ ∈ MA) (m : ℕ)
    (hpre : ∀ s < m, G₁ s = G₂ s)
    (hno : ∀ r, m ≤ r → r < k → ¬ G₁ r p.other p ∧ ¬ G₂ r p.other p) :
    (⟨syncExec I G₂, (maSystemModel_admissible_iff).mpr ⟨I, G₂, hG₂, rfl⟩⟩ :
      (maSystemModel TwoProc V MA).admissible) ∈ U :=
  hk p _ (localView_syncExec_eq_of_prefix_no_edge I p m k hpre hno)

private lemma nonunifDist_syncExec_eq_zero_of_never_recv {V : Type*}
    (MA : Set (CommPattern TwoProc)) (I₁ I₂ : TwoProc → V) (G : CommPattern TwoProc)
    (p q : TwoProc) (hqp : q ≠ p) (hI : I₁ p = I₂ p) (hnever : ∀ t, ¬ G t q p) :
    (maSystemModel TwoProc V MA).nonunifDist (syncExec I₁ G) (syncExec I₂ G) = 0 :=
  nonunifDist_eq_zero_of_localView_eq (MA := MA) p fun t ↦ by
    have hnev' : ∀ t, ¬ G t p.other p := fun t ↦ by
      cases p <;> cases q <;> first | exact absurd rfl hqp | exact by simpa using hnever t
    rw [localView_syncExec, localView_syncExec]
    exact syncLocalView_eq_of_eq_on_syncHeard fun r hr ↦ by
      rw [syncHeard_eq_singleton_of_never_twoProc hnev' t, mem_singleton_iff] at hr; rw [hr, hI]

private lemma localView_eq_of_mem_forwardOpenBall {V : Type*}
    {MA : Set (CommPattern TwoProc)} {α β : (maSystemModel TwoProc V MA).admissible}
    {I J : TwoProc → V} {G₁ G₂ : CommPattern TwoProc} {T : ℕ}
    (hα : α.1 = syncExec I G₁) (hβ : β.1 = syncExec J G₂)
    (hball : β ∈ QuasiUniformity.forwardOpenBall
      (fun x y : (maSystemModel TwoProc V MA).admissible ↦
        (maSystemModel TwoProc V MA).nonunifDist x.1 y.1) α ((2 : ℝ) ^ (-(T : ℤ)))) :
    ∃ p, syncLocalView I G₁ T p = syncLocalView J G₂ T p := by
  let M := maSystemModel TwoProc V MA
  obtain ⟨p, _, hpdist⟩ := (M.nonunifDist_lt_iff ((zpow_le_zpow_right₀ (by norm_num)
    (by omega : -(T : ℤ) ≤ 0)).trans_eq (zpow_zero 2))).mp
    (QuasiUniformity.mem_forwardOpenBall.mp hball)
  exact ⟨p, by simpa [M, maSystemModel_indist_iff, hα, hβ] using
    ((M.viewDist_lt_inv_two_pow_iff p α.1 β.1 T).mp hpdist T le_rfl).1⟩

end Helpers

/-! ## Section 7.2.1: Broadcasters and Global Decisions of `minMaxAlg` -/

section LLBroadcastersAndDecision

/-- Every admissible execution in `diamondLLModel` has a nonempty broadcaster set. -/
theorem diamondLLModel_nonempty_broadcasters {V : Type*} {γ : ℕ → SyncConfig TwoProc V}
    (hγ : γ ∈ (diamondLLModel V).admissible) : ((diamondLLModel V).broadcasters γ).Nonempty := by
  rw [diamondLLModel_def, maHOSystem_toSystemModel, maSystemModel_admissible_iff] at hγ
  obtain ⟨I, G, hG, rfl⟩ := hγ
  exact diamondLLModel_def V ▸ ma_nonempty_broadcasters_of_diamondLL diamondLLPatterns I hG

/-- Every admissible execution in `llModel` has a nonempty broadcaster set. -/
theorem llModel_nonempty_broadcasters {V : Type*} {γ : ℕ → SyncConfig TwoProc V}
    (hγ : γ ∈ (llModel V).admissible) : ((llModel V).broadcasters γ).Nonempty := by
  rw [llModel_def, maHOSystem_toSystemModel, maSystemModel_admissible_iff] at hγ
  obtain ⟨I, G, hG, rfl⟩ := hγ
  exact llModel_def V ▸
    ma_nonempty_broadcasters_of_diamondLL llPatterns I (llPatterns_subset_diamondLLPatterns hG)

private lemma minMaxAlg_diamondLL_min_spec {V : Type*} [LinearOrder V]
    (MA : Set (CommPattern TwoProc)) (I : TwoProc → V) {G : CommPattern TwoProc}
    (hG : G ∈ diamondLLPatterns) :
    ∃ m : V,
      ((∃ b ∈ (maHOSystem TwoProc V MA).broadcasters (syncExec I G), I b = m) ∧
        ∀ b ∈ (maHOSystem TwoProc V MA).broadcasters (syncExec I G), m ≤ I b) ∧
      ∀ p : TwoProc, ∃ T : ℕ, ∀ t ≥ T, minMaxAlg p (syncExec I G t) = m := by
  classical
  have hmax : ∀ {r : ℕ} {p : TwoProc} {m : V} {q₀ : TwoProc},
      (q₀ = p ∨ G r q₀ p) → viewMinInit (I p) (syncLocalView I G r q₀) = m →
      (∀ q, (q = p ∨ G r q p) → viewMinInit (I p) (syncLocalView I G r q) ≤ m) →
      minMaxAlg p (syncExec I G (r + 1)) = m := by
    intro r p m q₀ hq₀ hvm hle_q
    rw [minMaxAlg_def, localView_syncExec, syncLocalView_succ, syncExec_init, minMaxView_step]
    dsimp only; split_ifs with hS
    · refine le_antisymm (Finset.max'_le _ _ _ fun u hu ↦ ?_) (Finset.le_max' _ _
        (Finset.mem_image.mpr ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hq₀]⟩,
          by simp [hq₀, hvm]⟩))
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      by_cases hqp : q = p ∨ G r q p <;> [simpa [hqp] using hle_q q hqp; simp [hqp] at hq]
    · exact False.elim (hS ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simp⟩⟩)
  suffices h : ∀ p₀ : TwoProc, I p₀ ≤ I p₀.other → _ from (le_total (I .left) (I .right)).elim
    (fun x ↦ h .left (by simpa using x)) (fun x ↦ h .right (by simpa using x))
  intro p₀ hle
  have hI_ge : ∀ s, I p₀ ≤ I s := fun s ↦
    (TwoProc.eq_or_eq_other p₀ s).elim (fun h ↦ h ▸ le_rfl) fun h ↦ h ▸ hle
  have hI_le : ∀ s, I s ≤ I p₀.other := fun s ↦
    (TwoProc.eq_or_eq_other p₀ s).elim (fun h ↦ h ▸ hle) fun h ↦ h ▸ le_rfl
  by_cases hmsg : ∃ t₁, G t₁ p₀ p₀.other
  · obtain ⟨t₁, ht₁⟩ := hmsg
    refine ⟨I p₀, ⟨⟨p₀, mem_broadcasters_of_edge_ma MA (I := I) (TwoProc.other_ne p₀).symm ht₁,
        rfl⟩, fun b _ ↦ hI_ge b⟩, fun p ↦ ⟨t₁ + 2, fun t ht ↦ ?_⟩⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
    have hval : ∀ q, viewMinInit (I p) (syncLocalView I G r q) = I p₀ := fun q ↦ le_antisymm
      (viewMinInit_syncLocalView_le (I p) I G r (syncHeard_mono G (by omega : t₁ + 1 ≤ r) q
        ((TwoProc.eq_or_eq_other p₀ q).elim (fun h ↦ h ▸ self_mem_syncHeard G (t₁ + 1) p₀) fun h ↦
          h ▸ (mem_syncHeard_succ_iff G t₁ p₀.other p₀).mpr
            ⟨p₀, Or.inr ht₁, self_mem_syncHeard G t₁ p₀⟩)))
      (let ⟨s, _, hs⟩ := exists_mem_syncHeard_eq_viewMinInit (I p) I G r q; hs ▸ hI_ge s)
    exact hmax (Or.inl rfl) (hval p) fun q _ ↦ (hval q).le
  · push Not at hmsg; obtain ⟨T₀, _, hsuf⟩ := (mem_diamondLLPatterns_iff).mp hG
    have hsend : ∀ t ≥ T₀, G t p₀.other p₀ := fun t ht ↦ by
      have ht' := hmsg t
      rcases (isLLGraph_iff _).mp (hsuf t ht) with h | h | h <;> cases p₀ <;> simp [h] at ht' ⊢
    refine ⟨I p₀.other, ⟨⟨p₀.other, mem_broadcasters_of_edge_ma MA (I := I)
        (TwoProc.other_ne p₀) (hsend T₀ le_rfl), rfl⟩, fun b hb ↦
      (TwoProc.eq_or_eq_other p₀ b).elim (fun h ↦ absurd (h ▸ hb)
        (not_mem_broadcasters_of_never_ma MA (I := I) (TwoProc.other_ne p₀).symm hmsg))
        fun h ↦ h ▸ le_rfl⟩, fun p ↦ ⟨T₀ + 1, fun t ht ↦ ?_⟩⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
    have hview_o : viewMinInit (I p) (syncLocalView I G r p₀.other) = I p₀.other := le_antisymm
      (viewMinInit_syncLocalView_le (I p) I G r (self_mem_syncHeard G r p₀.other))
      (let ⟨s, hs, hseq⟩ := exists_mem_syncHeard_eq_viewMinInit (I p) I G r p₀.other; by
        rw [syncHeard_eq_singleton_of_never_twoProc (fun s' ↦ by simpa using hmsg s') r,
          mem_singleton_iff] at hs; rw [← hseq, hs])
    exact hmax ((TwoProc.eq_or_eq_other p₀ p).elim (fun h ↦ Or.inr (h ▸ hsend r (by omega)))
      fun h ↦ Or.inl h.symm) hview_o fun q _ ↦
      let ⟨s, _, hs⟩ := exists_mem_syncHeard_eq_viewMinInit (I p) I G r q; hs ▸ hI_le s

private lemma stabGlobalDecision_minMaxAlg_ma_eq_iff {V : Type*} [LinearOrder V]
    (MA : Set (CommPattern TwoProc)) (hMA : MA ⊆ diamondLLPatterns)
    (hΔ : (maSystemModel TwoProc V MA).SolvesStabilizing minMaxAlg)
    (γ : (maSystemModel TwoProc V MA).admissible) (v : V) :
    (maSystemModel TwoProc V MA).stabGlobalDecision minMaxAlg hΔ γ = v ↔
      (∃ b ∈ (maHOSystem TwoProc V MA).broadcasters γ.1,
        (maSystemModel TwoProc V MA).execInitVal γ.1 b = v) ∧
      ∀ b ∈ (maHOSystem TwoProc V MA).broadcasters γ.1,
        v ≤ (maSystemModel TwoProc V MA).execInitVal γ.1 b := by
  obtain ⟨I, G, hG, hγeq⟩ := (maSystemModel_admissible_iff).mp γ.2
  obtain ⟨m, ⟨⟨b₀, hb₀, hb₀m⟩, hm_le⟩, hev⟩ := minMaxAlg_diamondLL_min_spec MA I (hMA hG)
  obtain ⟨p₀, hp₀⟩ := (maSystemModel TwoProc V MA).nonempty_obExec γ.2
  rw [(maSystemModel TwoProc V MA).stabGlobalDecision_eq_of_eventually_eq hΔ hp₀
    (by simpa [hγeq] using hev p₀)]
  have hI : ∀ b, (maSystemModel TwoProc V MA).execInitVal γ.1 b = I b := fun b ↦ by rw [hγeq]; simp
  exact ⟨fun h ↦ h ▸ ⟨⟨b₀, hγeq ▸ hb₀, by rw [hI b₀, hb₀m]⟩, fun b hb ↦ hI b ▸ hm_le b (hγeq ▸ hb)⟩,
    fun ⟨⟨b, hb, hbv⟩, hle⟩ ↦ le_antisymm (by rw [← hbv, hI b]; exact hm_le b (hγeq ▸ hb))
      (by rw [← hb₀m, ← hI b₀]; exact hle b₀ (hγeq ▸ hb₀))⟩

/-- Global decision characterization of `minMaxAlg` on `diamondLLModel` (`§7.2.1`): in every
admissible execution `γ`, `minMaxAlg` stabilizes to `min_{b ∈ bc(γ)} I_b(γ)`. -/
theorem stabGlobalDecision_minMaxAlg_diamondLL_eq_iff {V : Type*} [LinearOrder V]
    (γ : (diamondLLModel V).toSystemModel.admissible) (v : V) :
    (diamondLLModel V).toSystemModel.stabGlobalDecision minMaxAlg
        (minMaxAlg_solvesStabilizing_diamondLL V) γ = v ↔
      (∃ b ∈ (diamondLLModel V).broadcasters γ.1,
        (diamondLLModel V).toSystemModel.execInitVal γ.1 b = v) ∧
      ∀ b ∈ (diamondLLModel V).broadcasters γ.1,
        v ≤ (diamondLLModel V).toSystemModel.execInitVal γ.1 b := by
  generalize minMaxAlg_solvesStabilizing_diamondLL V = hΔ; revert hΔ γ
  rw [diamondLLModel_def, maHOSystem_toSystemModel]; intro γ hΔ
  exact stabGlobalDecision_minMaxAlg_ma_eq_iff diamondLLPatterns Subset.rfl hΔ γ v

/-- Global decision characterization of `minMaxAlg` on `llModel` (`§7.2.1`): in every admissible
execution `γ`, `minMaxAlg` stabilizes to `min_{b ∈ bc(γ)} I_b(γ)`. -/
theorem stabGlobalDecision_minMaxAlg_ll_eq_iff {V : Type*} [LinearOrder V]
    (γ : (llModel V).toSystemModel.admissible) (v : V) :
    (llModel V).toSystemModel.stabGlobalDecision minMaxAlg
        (minMaxAlg_solvesStabilizing_ll V) γ = v ↔
      (∃ b ∈ (llModel V).broadcasters γ.1,
        (llModel V).toSystemModel.execInitVal γ.1 b = v) ∧
      ∀ b ∈ (llModel V).broadcasters γ.1,
        v ≤ (llModel V).toSystemModel.execInitVal γ.1 b := by
  generalize minMaxAlg_solvesStabilizing_ll V = hΔ; revert hΔ γ
  rw [llModel_def, maHOSystem_toSystemModel]; intro γ hΔ
  exact stabGlobalDecision_minMaxAlg_ma_eq_iff llPatterns llPatterns_subset_diamondLLPatterns hΔ γ v

end LLBroadcastersAndDecision

/-! ## Section 7.2.1: Semi-Openness and Properness of `minMaxAlg` -/

section LLMinMaxSemiOpen

private lemma twoProc_other_inj {a b : TwoProc} (h : a.other = b.other) : a = b := by
  simpa using congrArg TwoProc.other h

private lemma exists_edge_of_mem_syncHeard {G : CommPattern TwoProc} {a b : TwoProc}
    (hab : a ≠ b) {t : ℕ} (ht : a ∈ syncHeard G t b) : ∃ s, G s a b := by
  induction t with
  | zero => simp only [syncHeard_zero, mem_singleton_iff] at ht; exact absurd ht hab
  | succ t ih =>
      obtain ⟨q, hq, hqa⟩ := (mem_syncHeard_succ_iff G t b a).mp ht
      rcases TwoProc.eq_or_eq_other a q with rfl | hqb
      · exact ⟨t, hq.resolve_left hab⟩
      · exact ih (((TwoProc.eq_or_eq_other b q).elim id
          fun h ↦ absurd (twoProc_other_inj (hqb.symm.trans h)) hab) ▸ hqa)

private lemma isOpen_diamondLLBothSet {V : Type*} (MA : Set (CommPattern TwoProc))
    (hMA : MA ⊆ diamondLLPatterns) (P_I : (TwoProc → V) → Prop) :
    @IsOpen (maSystemModel TwoProc V MA).admissible (maSystemModel TwoProc V MA).nonunifTopology
      {α | ∃ I G, G ∈ MA ∧ α.1 = syncExec I G ∧
        P_I I ∧ (∃ t₁, G t₁ .right .left) ∧ (∃ t₂, G t₂ .left .right)} := by
  rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]
  rintro α ⟨I, G, _, hαeq, hPI, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  let T := max t₁ t₂ + 2
  refine ⟨(2 : ℝ) ^ (-(T : ℤ)), zpow_pos (by norm_num) _, fun β hβ ↦ ?_⟩
  obtain ⟨J, G', hG', hβeq⟩ := (maSystemModel_admissible_iff).mp β.2
  obtain ⟨p, hview⟩ := localView_eq_of_mem_forwardOpenBall hαeq hβeq hβ
  have check_pair : ∀ (a b : TwoProc), a ≠ b → ∀ ta tb, G ta b a → G tb a b →
      syncLocalView I G (max ta tb + 2) a = syncLocalView J G' (max ta tb + 2) a →
      I = J ∧ (∃ s, G' s b a) ∧ (∃ s, G' s a b) := by
    intro a b hab ta tb hta htb hv
    have hba_eq : b = a.other := (TwoProc.eq_or_eq_other a b).resolve_left hab.symm; subst hba_eq
    have h_ba := exists_edge_of_localView_eq hab.symm
      (syncLocalView_eq_of_le hv (by omega : ta + 1 ≤ _)) hta
    have hI_eq : I = J := funext fun q ↦ mem_syncHeard_imp_init_eq
      ((TwoProc.eq_or_eq_other a q).elim (fun h ↦ h ▸ self_mem_syncHeard G (max ta tb + 2) a)
        fun h ↦ h ▸ syncHeard_mono G (by omega : ta + 1 ≤ max ta tb + 2) a
          ((mem_syncHeard_succ_iff G ta a a.other).mpr
            ⟨a.other, Or.inr hta, self_mem_syncHeard G ta a.other⟩)) hv
    have h_ab : ∃ s, G' s a a.other := by
      have extract_heard : ∀ tc, tb < tc → G tc a.other a → tc + 1 ≤ max ta tb + 2 →
          ∃ s, G' s a a.other := fun tc _ htc hle ↦ by
        have htc' := syncLocalView_eq_of_le hv hle
        have hG'tc := exists_edge_of_localView_eq hab.symm htc' htc
        rw [syncLocalView_succ, syncLocalView_succ] at htc'
        have hchild : syncLocalView I G tc a.other = syncLocalView J G' tc a.other := by
          simpa [Or.inr htc, Or.inr hG'tc] using congrFun (SyncLocalView.step.inj htc') a.other
        have ha_heard : a ∈ syncHeard G tc a.other := syncHeard_mono G (by omega : tb + 1 ≤ tc)
          a.other ((mem_syncHeard_succ_iff G tb a.other a).mpr
            ⟨a, Or.inr htb, self_mem_syncHeard G tb a⟩)
        rw [← viewHeard_syncLocalView I G tc a.other, hchild, viewHeard_syncLocalView] at ha_heard
        exact exists_edge_of_mem_syncHeard hab ha_heard
      rcases lt_or_ge tb ta with hlt | _
      · exact extract_heard ta hlt hta (by omega)
      · obtain ⟨T', hpre, hsuf⟩ := (mem_diamondLLPatterns_iff).mp (hMA hG')
        have hT'_le : T' ≤ ta := Nat.le_of_not_lt fun hlt' ↦ by
          have hsil := hpre ta hlt'; rw [isSilentGraph_iff] at hsil; simp [hsil, hab.symm] at h_ba
        by_cases hnext : G (tb + 1) a.other a
        · exact extract_heard (tb + 1) (Nat.lt_succ_self tb) hnext (by omega)
        · have hnG' : ¬ G' (tb + 1) a.other a := fun hG'ba ↦ by
            have hv2 := syncLocalView_eq_of_le hv (by omega : tb + 2 ≤ _)
            rw [syncLocalView_succ, syncLocalView_succ] at hv2
            have hfn := congrFun (SyncLocalView.step.inj hv2) a.other
            have h1 : ¬ (a.other = a ∨ G (tb + 1) a.other a) := fun h ↦ h.elim hab.symm hnext
            simp only [h1, Or.inr hG'ba, ↓reduceIte, reduceCtorEq] at hfn
          exact ⟨tb + 1, by rcases (isLLGraph_iff _).mp (hsuf (tb + 1) (by omega)) with
            h | h | h <;> cases a <;> simp [h] at hnG' ⊢⟩
    exact ⟨hI_eq, ⟨ta, h_ba⟩, h_ab⟩
  cases p
  · obtain ⟨hIJ, hl, hr⟩ := check_pair .left .right (by decide) t₁ t₂ ht₁ ht₂ hview
    exact ⟨J, G', hG', hβeq, hIJ ▸ hPI, hl, hr⟩
  · obtain ⟨hIJ, hr, hl⟩ := check_pair .right .left (by decide) t₂ t₁ ht₂ ht₁
      (by simpa [T, max_comm] using hview)
    exact ⟨J, G', hG', hβeq, hIJ ▸ hPI, hl, hr⟩

private lemma isSemiOpen_decisionSet_minMaxAlg_ma {V : Type*} [LinearOrder V]
    (MA : Set (CommPattern TwoProc)) (hMA : MA ⊆ diamondLLPatterns)
    (hLL_both : ∀ G ∈ MA, ∀ k : ℕ, (fun t ↦ if t < k then G t else LLStep.both.toGraph) ∈ MA)
    (hΔ : (maSystemModel TwoProc V MA).SolvesStabilizing minMaxAlg) (v : V) :
    @IsSemiOpen (maSystemModel TwoProc V MA).admissible
      (maSystemModel TwoProc V MA).nonunifTopology
      (((maSystemModel TwoProc V MA).stabGlobalDecision minMaxAlg hΔ) ⁻¹' {v}) := by
  let M := maSystemModel TwoProc V MA
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  rw [TopologicalSpace.isSemiOpen_iff]; intro γ hγmem; rw [mem_closure_iff]; intro U hUo hγU
  obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync hUo hγU
  obtain ⟨I, G, hG, hγeq⟩ := (maSystemModel_admissible_iff).mp γ.2
  obtain ⟨⟨b₀, hb₀, hb₀v⟩, hle⟩ := (stabGlobalDecision_minMaxAlg_ma_eq_iff MA hMA hΔ γ v).mp hγmem
  have hb₀v' : I b₀ = v := by simpa [hγeq] using hb₀v
  let O_v : Set M.admissible := {α | ∃ I' G', G' ∈ MA ∧ α.1 = syncExec I' G' ∧
    ((∀ q, v ≤ I' q) ∧ ∃ p₁, I' p₁ = v) ∧
    (∃ t₁, G' t₁ .right .left) ∧ (∃ t₂, G' t₂ .left .right)}
  have hO_sub : O_v ⊆ (M.stabGlobalDecision minMaxAlg hΔ) ⁻¹' {v} := by
    rintro α ⟨I', G', _, hαeq, ⟨hge, ⟨p₁, hp₁⟩⟩, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    refine (stabGlobalDecision_minMaxAlg_ma_eq_iff MA hMA hΔ α v).mpr ⟨⟨p₁, hαeq ▸ ?_, by
      simp [hαeq, hp₁]⟩, fun b _ ↦ by simp [hαeq, hge b]⟩
    cases p₁ <;> [exact mem_broadcasters_of_edge_ma MA (I := I') (by decide) ht₂;
      exact mem_broadcasters_of_edge_ma MA (I := I') (by decide) ht₁]
  have hO_open := isOpen_diamondLLBothSet MA hMA fun I' ↦ (∀ q, v ≤ I' q) ∧ ∃ p₁, I' p₁ = v
  let G' : CommPattern TwoProc := fun t ↦ if t < k then G t else LLStep.both.toGraph
  have hG' := hLL_both G hG k
  have mk_delta : ∀ {p : TwoProc} {J : TwoProc → V},
      (∀ t ≤ k, syncLocalView I G t p = syncLocalView J G' t p) → (∀ q, v ≤ J q) → J b₀ = v →
      ∃ δ ∈ U, δ ∈ interior ((M.stabGlobalDecision minMaxAlg hΔ) ⁻¹' {v}) :=
    fun {p J} hview hJge hJb₀ ↦
      let δ : M.admissible := ⟨syncExec J G', (maSystemModel_admissible_iff).mpr ⟨J, G', hG', rfl⟩⟩
      ⟨δ, hk p δ fun t ht ↦ by simpa [δ, M, hγeq, localView_syncExec] using hview t ht,
        interior_maximal hO_sub hO_open
          ⟨J, G', hG', rfl, ⟨hJge, b₀, hJb₀⟩, ⟨k, by simp [G']⟩, ⟨k, by simp [G']⟩⟩⟩
  by_cases hge_all : ∀ q : TwoProc, v ≤ I q
  · exact mk_delta (p := .left) (J := I) (fun t ht ↦ syncLocalView_eq_of_prefix rfl
      (fun s hs _ _ ↦ by simp [G', lt_of_lt_of_le hs ht]) TwoProc.left) hge_all hb₀v'
  · push Not at hge_all; obtain ⟨q₀, hq₀⟩ := hge_all
    have hq₀_not : q₀ ∉ (maHOSystem TwoProc V MA).broadcasters (syncExec I G) :=
      fun hbc ↦ (by simpa [hγeq] using hle q₀ (hγeq ▸ hbc) : v ≤ I q₀).not_gt hq₀
    have hb₀_ne : b₀ ≠ q₀ := fun heq ↦ hq₀_not (heq ▸ hγeq ▸ hb₀)
    have hq₀_eq : q₀ = b₀.other := (TwoProc.eq_or_eq_other b₀ q₀).resolve_left hb₀_ne.symm
    have hnever : ∀ t, ¬ G t q₀ b₀ := fun t hm ↦
      hq₀_not (mem_broadcasters_of_edge_ma MA (I := I) hb₀_ne.symm hm)
    exact mk_delta (p := b₀) (J := fun _ ↦ v) (fun t ht ↦
      (syncLocalView_eq_of_eq_on_syncHeard (J := fun _ ↦ v) fun q hq ↦ by
        rw [syncHeard_eq_singleton_of_never_twoProc (fun s ↦ by simpa [hq₀_eq] using hnever s) t,
          mem_singleton_iff] at hq; exact hq ▸ hb₀v').trans
        (syncLocalView_eq_of_prefix rfl (fun s hs _ _ ↦ by simp [G', lt_of_lt_of_le hs ht]) b₀))
      (fun _ ↦ le_rfl) rfl

/-- Every decision set of `minMaxAlg` in `diamondLLModel` is `nonunifTopology`-semi-open
(`§7.2.1`). -/
theorem isSemiOpen_decisionSet_minMaxAlg_diamondLL {V : Type*} [LinearOrder V] (v : V) :
    @IsSemiOpen (diamondLLModel V).toSystemModel.admissible
      (diamondLLModel V).toSystemModel.nonunifTopology
      (((diamondLLModel V).toSystemModel.stabGlobalDecision minMaxAlg
        (minMaxAlg_solvesStabilizing_diamondLL V)) ⁻¹' {v}) := by
  generalize minMaxAlg_solvesStabilizing_diamondLL V = hΔ; revert hΔ
  rw [diamondLLModel_def, maHOSystem_toSystemModel]; intro hΔ
  refine isSemiOpen_decisionSet_minMaxAlg_ma diamondLLPatterns Subset.rfl (fun G hG k ↦ ?_) hΔ v
  obtain ⟨T, hpre, hsuf⟩ := (mem_diamondLLPatterns_iff).mp hG
  refine (mem_diamondLLPatterns_iff).mpr ⟨min T k, fun t ht ↦ by
      simp [lt_of_lt_of_le ht (min_le_right _ _), hpre t (lt_of_lt_of_le ht (min_le_left _ _))],
    fun t ht ↦ by
      by_cases htk : t < k
      · simp [htk, hsuf t ((min_le_iff.mp ht).resolve_right (Nat.not_le.mpr htk))]
      · simp [htk, isLLGraph_both]⟩

/-- Every decision set of `minMaxAlg` in `llModel` is `nonunifTopology`-semi-open (`§7.2.1`). -/
theorem isSemiOpen_decisionSet_minMaxAlg_ll {V : Type*} [LinearOrder V] (v : V) :
    @IsSemiOpen (llModel V).toSystemModel.admissible
      (llModel V).toSystemModel.nonunifTopology
      (((llModel V).toSystemModel.stabGlobalDecision minMaxAlg
        (minMaxAlg_solvesStabilizing_ll V)) ⁻¹' {v}) := by
  generalize minMaxAlg_solvesStabilizing_ll V = hΔ; revert hΔ
  rw [llModel_def, maHOSystem_toSystemModel]; intro hΔ
  exact isSemiOpen_decisionSet_minMaxAlg_ma llPatterns llPatterns_subset_diamondLLPatterns
    (fun G hG k ↦ (mem_llPatterns_iff).mpr fun t ↦ by
      split_ifs <;> [exact (mem_llPatterns_iff).mp hG t; exact isLLGraph_both]) hΔ v

/-- Properness of the decision sets of `minMaxAlg` on `diamondLLModel` (`§7.2.1`). -/
theorem minMaxAlg_isProperDecisionSets_diamondLL {V : Type*} [LinearOrder V] :
    (diamondLLModel V).toSystemModel.IsProperDecisionSets
      (fun v ↦ ((diamondLLModel V).toSystemModel.stabGlobalDecision minMaxAlg
        (minMaxAlg_solvesStabilizing_diamondLL V)) ⁻¹' {v}) :=
  ((diamondLLModel V).toSystemModel.isProperDecisionSets_iff_forall_isSemiOpen _).mpr
    isSemiOpen_decisionSet_minMaxAlg_diamondLL

/-- Properness of the decision sets of `minMaxAlg` on `llModel` (`§7.2.1`). -/
theorem minMaxAlg_isProperDecisionSets_ll {V : Type*} [LinearOrder V] :
    (llModel V).toSystemModel.IsProperDecisionSets
      (fun v ↦ ((llModel V).toSystemModel.stabGlobalDecision minMaxAlg
        (minMaxAlg_solvesStabilizing_ll V)) ⁻¹' {v}) :=
  ((llModel V).toSystemModel.isProperDecisionSets_iff_forall_isSemiOpen _).mpr
    isSemiOpen_decisionSet_minMaxAlg_ll

/-- Full properness of `minMaxAlg` on `diamondLLModel` (`def:properSC`). -/
theorem minMaxAlg_isProperStabilizing_diamondLL {V : Type*} [LinearOrder V] :
    (diamondLLModel V).IsProperStabilizing minMaxAlg (minMaxAlg_solvesStabilizing_diamondLL V) := by
  rw [HOSystem.isProperStabilizing_iff, SystemModel.isProperStabilizing_def]
  exact ⟨diamondLLModel_isIIASystem V, minMaxAlg_isProperDecisionSets_diamondLL⟩

/-- Full properness of `minMaxAlg` on `llModel` (`def:properSC`). -/
theorem minMaxAlg_isProperStabilizing_ll {V : Type*} [LinearOrder V] :
    (llModel V).IsProperStabilizing minMaxAlg (minMaxAlg_solvesStabilizing_ll V) := by
  rw [HOSystem.isProperStabilizing_iff, SystemModel.isProperStabilizing_def]
  exact ⟨llModel_isIIASystem V, minMaxAlg_isProperDecisionSets_ll⟩

end LLMinMaxSemiOpen

/-! ## Section 7.2.1: Included Boundary of `minMaxAlg` on `llModel` -/

section LLIncludedBoundary

private lemma isOpen_stabGlobalDecision_minMaxAlg_ll_ma_false
    (hΔ : (maSystemModel TwoProc Bool llPatterns).SolvesStabilizing minMaxAlg) :
    @IsOpen (maSystemModel TwoProc Bool llPatterns).admissible
      (maSystemModel TwoProc Bool llPatterns).nonunifTopology
      (((maSystemModel TwoProc Bool llPatterns).stabGlobalDecision minMaxAlg hΔ) ⁻¹' {false}) := by
  let M := maSystemModel TwoProc Bool llPatterns
  rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]; intro α hα
  obtain ⟨I, G, _, hαeq⟩ := (maSystemModel_admissible_iff).mp α.2
  obtain ⟨⟨b₀, hb₀, hb₀f⟩, _⟩ := (stabGlobalDecision_minMaxAlg_ma_eq_iff llPatterns
    llPatterns_subset_diamondLLPatterns hΔ α false).mp hα
  have hb₀f' : I b₀ = false := by simpa [hαeq] using hb₀f
  obtain ⟨t₀, ht₀⟩ := (maHOSystem_broadcasters_iff.mp (hαeq ▸ hb₀)) b₀.other
  obtain ⟨s₀, hs₀⟩ := exists_edge_of_mem_syncHeard (TwoProc.other_ne b₀).symm ht₀
  let T := s₀ + 2
  refine ⟨(2 : ℝ) ^ (-(T : ℤ)), zpow_pos (by norm_num) _, fun β hβ ↦ ?_⟩
  obtain ⟨J, G', hG', hβeq⟩ := (maSystemModel_admissible_iff).mp β.2
  obtain ⟨p, hview⟩ := localView_eq_of_mem_forwardOpenBall hαeq hβeq hβ
  have mk_false : ∀ {r}, G' r b₀ b₀.other → J b₀ = false →
      M.stabGlobalDecision minMaxAlg hΔ β = false := fun hG'r hJb₀ ↦
    (stabGlobalDecision_minMaxAlg_ma_eq_iff llPatterns llPatterns_subset_diamondLLPatterns
      hΔ β false).mpr ⟨⟨b₀, hβeq ▸ mem_broadcasters_of_edge_ma llPatterns (I := J)
        (TwoProc.other_ne b₀).symm hG'r, by simp [hβeq, hJb₀]⟩, fun _ _ ↦ Bool.false_le _⟩
  have hfrom_edge : ∀ {r}, r + 1 ≤ T → syncLocalView I G (r + 1) b₀.other =
      syncLocalView J G' (r + 1) b₀.other → G r b₀ b₀.other →
      M.stabGlobalDecision minMaxAlg hΔ β = false := fun {r} _ hvo hGr ↦
    mk_false (exists_edge_of_localView_eq (TwoProc.other_ne b₀).symm hvo hGr) (by
      rw [← mem_syncHeard_imp_init_eq ((mem_syncHeard_succ_iff G r b₀.other b₀).mpr
        ⟨b₀, Or.inr hGr, self_mem_syncHeard G r b₀⟩) hvo, hb₀f'])
  rcases TwoProc.eq_or_eq_other b₀ p with hp | hp
  · have hv' : syncLocalView I G T b₀ = syncLocalView J G' T b₀ := hp ▸ hview
    by_cases hback : G (s₀ + 1) b₀.other b₀
    · have hT' := hv'; rw [syncLocalView_succ, syncLocalView_succ] at hT'
      refine hfrom_edge (r := s₀) (by omega) ?_ hs₀
      simpa [Or.inr hback, Or.inr (exists_edge_of_localView_eq (TwoProc.other_ne b₀) hv' hback)]
        using congrFun (SyncLocalView.step.inj hT') b₀.other
    · have hnb : ¬ G' (s₀ + 1) b₀.other b₀ := fun hG'b ↦ by
        have hT' := hv'; rw [syncLocalView_succ, syncLocalView_succ] at hT'
        have hfn := congrFun (SyncLocalView.step.inj hT') b₀.other
        simp [TwoProc.other_ne b₀, hback, hG'b] at hfn
      have hG'out : G' (s₀ + 1) b₀ b₀.other := by
        rcases (isLLGraph_iff _).mp ((mem_llPatterns_iff).mp hG' (s₀ + 1)) with h | h | h <;>
          cases b₀ <;> simp [h] at hnb ⊢
      exact mk_false hG'out
        (by rw [← mem_syncHeard_imp_init_eq (self_mem_syncHeard G T b₀) hv', hb₀f'])
  · exact hfrom_edge (r := s₀) (by omega)
      (syncLocalView_eq_of_le (hp ▸ hview) (by omega : s₀ + 1 ≤ T)) hs₀

private lemma not_mem_interior_ll_ma_of_never_recv {V : Type*} [LinearOrder V]
    (hΔ : (maSystemModel TwoProc V llPatterns).SolvesStabilizing minMaxAlg)
    {I J : TwoProc → V} {G : CommPattern TwoProc} (p₀ : TwoProc)
    (hG : G ∈ llPatterns) (hnever : ∀ t, ¬ G t p₀.other p₀)
    (hJI : J p₀ = I p₀) (hJp_lt : J p₀.other < I p₀) :
    let γ : (maSystemModel TwoProc V llPatterns).admissible :=
      ⟨syncExec I G, (maSystemModel_admissible_iff).mpr ⟨I, G, hG, rfl⟩⟩
    γ ∉ @interior (maSystemModel TwoProc V llPatterns).admissible
      (maSystemModel TwoProc V llPatterns).nonunifTopology
      (((maSystemModel TwoProc V llPatterns).stabGlobalDecision minMaxAlg hΔ) ⁻¹' {I p₀}) := by
  intro γ hint
  let _inst : TopologicalSpace (maSystemModel TwoProc V llPatterns).admissible :=
    (maSystemModel TwoProc V llPatterns).nonunifTopology
  obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync isOpen_interior hint
  let G' : CommPattern TwoProc := fun t ↦ if t < k then G t else LLStep.both.toGraph
  have hG' : G' ∈ llPatterns := (mem_llPatterns_iff).mpr fun t ↦ by
    dsimp only [G']; split_ifs <;> [exact (mem_llPatterns_iff).mp hG t; exact isLLGraph_both]
  let δ : (maSystemModel TwoProc V llPatterns).admissible :=
    ⟨syncExec J G', (maSystemModel_admissible_iff).mpr ⟨J, G', hG', rfl⟩⟩
  have hle := ((stabGlobalDecision_minMaxAlg_ma_eq_iff llPatterns
    llPatterns_subset_diamondLLPatterns hΔ δ (I p₀)).mp (interior_subset <| hk p₀ δ fun t ht ↦ by
      simp only [γ, δ, localView_syncExec]
      exact (syncLocalView_eq_of_eq_on_syncHeard (J := J) fun q hq ↦ by
        rw [syncHeard_eq_singleton_of_never_twoProc hnever t, mem_singleton_iff] at hq
        rw [hq, hJI]).trans
        (syncLocalView_eq_of_prefix rfl (fun s hs _ _ ↦ by simp [G', lt_of_lt_of_le hs ht]) p₀))).2
    p₀.other (mem_broadcasters_of_edge_ma llPatterns (I := J) (TwoProc.other_ne p₀) (t := k)
      (by simp [G']))
  exact hJp_lt.not_ge (by simpa [δ] using hle)

private lemma mem_includedBoundary_minMaxAlg_ll_ma_side {V : Type*} [LinearOrder V]
    (hΔ : (maSystemModel TwoProc V llPatterns).SolvesStabilizing minMaxAlg)
    {γ : (maSystemModel TwoProc V llPatterns).admissible} {v : V}
    {I J : TwoProc → V} {G : CommPattern TwoProc} {p₀ q₀ : TwoProc} (hpq : p₀ ≠ q₀)
    (hγ : γ.1 = syncExec I G) (hG : G ∈ llPatterns) (hnever : ∀ t, ¬ G t q₀ p₀)
    (hsend : G 0 p₀ q₀) (hp₀v : I p₀ = v) (hJI : J p₀ = I p₀) (hJp : J q₀ < I p₀) :
    γ ∈ @includedBoundary (maSystemModel TwoProc V llPatterns).admissible
      (maSystemModel TwoProc V llPatterns).nonunifTopology
      (((maSystemModel TwoProc V llPatterns).stabGlobalDecision minMaxAlg hΔ) ⁻¹' {v}) := by
  let _inst : TopologicalSpace (maSystemModel TwoProc V llPatterns).admissible :=
    (maSystemModel TwoProc V llPatterns).nonunifTopology
  have hq₀_eq : q₀ = p₀.other := (TwoProc.eq_or_eq_other p₀ q₀).resolve_left hpq.symm
  have hmem : γ ∈
      ((maSystemModel TwoProc V llPatterns).stabGlobalDecision minMaxAlg hΔ) ⁻¹' {v} := by
    refine (stabGlobalDecision_minMaxAlg_ma_eq_iff llPatterns llPatterns_subset_diamondLLPatterns
      hΔ γ v).mpr ⟨⟨p₀, hγ ▸ mem_broadcasters_of_edge_ma llPatterns (I := I) hpq hsend,
        by simpa [hγ] using hp₀v⟩, fun b hb ↦ ?_⟩
    by_cases hbp : b = p₀
    · subst hbp; simpa [hγ] using hp₀v.symm.le
    · have hbq : b = q₀ := by cases p₀ <;> cases q₀ <;> cases b <;> first | rfl | contradiction
      exact absurd (hbq ▸ hb) (hγ ▸ not_mem_broadcasters_of_never_ma llPatterns hpq.symm hnever)
  rw [TopologicalSpace.mem_includedBoundary, frontier]
  refine ⟨hmem, subset_closure hmem, fun hint ↦ ?_⟩
  rw [show γ = ⟨syncExec I G, (maSystemModel_admissible_iff).mpr ⟨I, G, hG, rfl⟩⟩ from
    Subtype.ext hγ, ← hp₀v] at hint
  exact not_mem_interior_ll_ma_of_never_recv hΔ p₀ hG (hq₀_eq ▸ hnever) hJI (hq₀_eq ▸ hJp) hint

/-- In `llModel`, strict disagreement with a trailing unilateral pattern lies in the included
boundary of `minMaxAlg`'s decision set (`§7.2.1`). -/
theorem mem_includedBoundary_minMaxAlg_ll_of_lt {V : Type*} [LinearOrder V]
    {γ : (llModel V).toSystemModel.admissible} {v : V} {I : TwoProc → V} {G : CommPattern TwoProc}
    (hγ : γ.1 = syncExec I G)
    (hcase : (I .left < I .right ∧ I .right = v ∧ G = fun _ ↦ LLStep.toLeft.toGraph) ∨
      (I .right < I .left ∧ I .left = v ∧ G = fun _ ↦ LLStep.toRight.toGraph)) :
    γ ∈ @includedBoundary (llModel V).toSystemModel.admissible
      (llModel V).toSystemModel.nonunifTopology
      (((llModel V).toSystemModel.stabGlobalDecision minMaxAlg
        (minMaxAlg_solvesStabilizing_ll V)) ⁻¹' {v}) := by
  generalize minMaxAlg_solvesStabilizing_ll V = hΔ; revert hΔ γ hγ
  rw [llModel_def, maHOSystem_toSystemModel]; intro γ hγ hΔ
  rcases hcase with ⟨hlt, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩
  · exact mem_includedBoundary_minMaxAlg_ll_ma_side hΔ (by decide : TwoProc.right ≠ .left) hγ
      ((mem_llPatterns_iff).mpr fun _ ↦ isLLGraph_toLeft) (fun _ ↦ by simp) (by simp) rfl rfl hlt
  · exact mem_includedBoundary_minMaxAlg_ll_ma_side hΔ (by decide : TwoProc.left ≠ .right) hγ
      ((mem_llPatterns_iff).mpr fun _ ↦ isLLGraph_toRight) (fun _ ↦ by simp) (by simp) rfl rfl hlt

/-- Exact characterization of the included boundary of `minMaxAlg` on `llModel Bool` (`§7.2.1`),
capturing the distance-0 boundary inclusion of the `true`-valent `→^ω` execution. -/
theorem mem_includedBoundary_minMaxAlg_ll_bool_iff
    {γ : (llModel Bool).toSystemModel.admissible} {v : Bool} :
    γ ∈ @includedBoundary (llModel Bool).toSystemModel.admissible
        (llModel Bool).toSystemModel.nonunifTopology
        (((llModel Bool).toSystemModel.stabGlobalDecision minMaxAlg
          (minMaxAlg_solvesStabilizing_ll Bool)) ⁻¹' {v}) ↔
      ∃ I G, γ.1 = syncExec I G ∧ v = true ∧
        ((I .left = true ∧ G = fun _ ↦ LLStep.toRight.toGraph) ∨
          (I .right = true ∧ G = fun _ ↦ LLStep.toLeft.toGraph)) := by
  generalize minMaxAlg_solvesStabilizing_ll Bool = hΔ; revert hΔ γ
  rw [llModel_def, maHOSystem_toSystemModel]; intro γ hΔ
  let M := maSystemModel TwoProc Bool llPatterns
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  constructor
  · intro hmem; rw [TopologicalSpace.mem_includedBoundary, frontier] at hmem
    obtain ⟨hS, _, hnot_int⟩ := hmem
    cases v
    · exact False.elim (hnot_int (((isOpen_stabGlobalDecision_minMaxAlg_ll_ma_false
        hΔ).interior_eq).symm ▸ hS))
    · obtain ⟨I, G, hG, hγeq⟩ := (maSystemModel_admissible_iff).mp γ.2
      refine ⟨I, G, hγeq, rfl, ?_⟩
      have hdec := (stabGlobalDecision_minMaxAlg_ma_eq_iff llPatterns
        llPatterns_subset_diamondLLPatterns hΔ γ true).mp hS
      have hboth_not : ¬ ((∃ t₁, G t₁ .right .left) ∧ (∃ t₂, G t₂ .left .right)) := by
        rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
        have hbc_t : ∀ {p q : TwoProc}, p ≠ q → (∃ t, G t p q) → I p = true := fun hpq ⟨t, ht⟩ ↦
          Bool.eq_true_of_true_le (by
            simpa [hγeq] using hdec.2 _ (hγeq ▸ mem_broadcasters_of_edge_ma llPatterns hpq ht))
        refine hnot_int (interior_maximal ?_ (isOpen_diamondLLBothSet llPatterns
            llPatterns_subset_diamondLLPatterns fun I' ↦ I' .left = true ∧ I' .right = true)
          ⟨I, G, hG, hγeq, ⟨hbc_t (by decide) ⟨t₂, ht₂⟩, hbc_t (by decide) ⟨t₁, ht₁⟩⟩,
            ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩)
        rintro α ⟨I', G', _, hαeq, ⟨hl, hr⟩, _, ⟨s₂, hs₂⟩⟩
        exact (stabGlobalDecision_minMaxAlg_ma_eq_iff llPatterns
          llPatterns_subset_diamondLLPatterns hΔ α true).mpr
          ⟨⟨.left, hαeq ▸ mem_broadcasters_of_edge_ma llPatterns (by decide) hs₂,
            by simp [hαeq, hl]⟩, fun b _ ↦ by cases b <;> simp [hαeq, hl, hr]⟩
      have mk_unilat : ∀ (p₀ q₀ : TwoProc) (hpq : p₀ ≠ q₀) (step : LLStep),
          (∀ g, IsLLGraph g → ¬ g q₀ p₀ → g = step.toGraph) → (∀ t, ¬ G t q₀ p₀) →
          I p₀ = true ∧ G = fun _ ↦ step.toGraph := fun p₀ q₀ hpq step himp hnever ↦ by
        obtain ⟨⟨b, hb, hbv⟩, _⟩ := hdec
        by_cases hbp : b = p₀
        · exact ⟨by simpa [hγeq, hbp] using hbv,
            funext fun t ↦ himp (G t) ((mem_llPatterns_iff).mp hG t) (hnever t)⟩
        · have hbq : b = q₀ := by cases p₀ <;> cases q₀ <;> cases b <;> first | rfl | contradiction
          exact absurd (hbq ▸ hb)
            (hγeq ▸ not_mem_broadcasters_of_never_ma llPatterns hpq.symm hnever)
      rw [not_and_or] at hboth_not
      rcases hboth_not with hno | hno <;> push Not at hno
      · exact Or.inl (mk_unilat .left .right (by decide) .toRight (fun g hg h ↦ by
          rcases (isLLGraph_iff _).mp hg with rfl | rfl | rfl <;>
            first | rfl | exact absurd (by simp) h) hno)
      · exact Or.inr (mk_unilat .right .left (by decide) .toLeft (fun g hg h ↦ by
          rcases (isLLGraph_iff _).mp hg with rfl | rfl | rfl <;>
            first | rfl | exact absurd (by simp) h) hno)
  · rintro ⟨I, G, hγeq, rfl, ⟨hl, rfl⟩ | ⟨hr, rfl⟩⟩
    · exact mem_includedBoundary_minMaxAlg_ll_ma_side hΔ (by decide : TwoProc.left ≠ .right) hγeq
        ((mem_llPatterns_iff).mpr fun _ ↦ isLLGraph_toRight) (fun _ ↦ by simp) (by simp) hl
        (J := fun q ↦ if q = .left then true else false) (by simp [hl]) (by simp [hl])
    · exact mem_includedBoundary_minMaxAlg_ll_ma_side hΔ (by decide : TwoProc.right ≠ .left) hγeq
        ((mem_llPatterns_iff).mpr fun _ ↦ isLLGraph_toLeft) (fun _ ↦ by simp) (by simp) hr
        (J := fun q ↦ if q = .right then true else false) (by simp [hr]) (by simp [hr])

/-- Even the `true`-valent `→^ω` execution belongs to the included boundary of `minMaxAlg`'s
`true`-decision set in `llModel Bool`, since its `nonunifDist` to `(true, false), →^ω` is `0`
(`§7.2.1`). -/
theorem valent_true_toRight_mem_includedBoundary_minMaxAlg_ll
    {γ : (llModel Bool).toSystemModel.admissible}
    (hγ : γ.1 = syncExec (fun _ ↦ true) (fun _ ↦ LLStep.toRight.toGraph)) :
    γ ∈ @includedBoundary (llModel Bool).toSystemModel.admissible
      (llModel Bool).toSystemModel.nonunifTopology
      (((llModel Bool).toSystemModel.stabGlobalDecision minMaxAlg
        (minMaxAlg_solvesStabilizing_ll Bool)) ⁻¹' {true}) :=
  mem_includedBoundary_minMaxAlg_ll_bool_iff.mpr
    ⟨fun _ ↦ true, fun _ ↦ LLStep.toRight.toGraph, hγ, rfl, Or.inl ⟨rfl, rfl⟩⟩

end LLIncludedBoundary

/-! ## Section 7.2.1: Connectedness of `llModel` and Terminating Impossibility -/

section LLConnectedAndImpossibility

private lemma llStep_of_isLLGraph {g : TwoProc → TwoProc → Prop} (h : IsLLGraph g) :
    ∃ s : LLStep, s ≠ .silent ∧ s.toGraph = g := by
  rcases (isLLGraph_iff _).mp h with rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩

private lemma isLLGraph_of_ne_silent {s : LLStep} (hs : s ≠ .silent) : IsLLGraph s.toGraph := by
  cases s <;> [exact isLLGraph_toRight; exact isLLGraph_both;
    exact isLLGraph_toLeft; exact absurd rfl hs]

private lemma isPreconnected_llFiber_ma {V : Type*} (I : TwoProc → V) :
    @IsPreconnected (maSystemModel TwoProc V llPatterns).admissible
      (maSystemModel TwoProc V llPatterns).nonunifTopology
      {γ | ∃ G ∈ llPatterns, γ.1 = syncExec I G} := by
  let M := maSystemModel TwoProc V llPatterns
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  let F : Set M.admissible := {γ | ∃ G ∈ llPatterns, γ.1 = syncExec I G}
  intro U W hUo hWo hcov ⟨γ₀, hγ₀F, hγ₀U⟩ ⟨γ₁, hγ₁F, hγ₁W⟩; by_contra hdisj
  have hnot : ∀ γ ∈ F, ¬ (γ ∈ U ∧ γ ∈ W) := fun γ hγ ⟨hU, hW⟩ ↦ hdisj ⟨γ, hγ, hU, hW⟩
  let mkA {G : CommPattern TwoProc} (hG : G ∈ llPatterns) : M.admissible :=
    ⟨syncExec I G, (maSystemModel_admissible_iff).mpr ⟨I, G, hG, rfl⟩⟩
  let Ex (f : ℕ → LLStep) (n : ℕ) (S : Set M.admissible) : Prop :=
    ∃ (G : CommPattern TwoProc) (hG : G ∈ llPatterns), (∀ t < n, G t = (f t).toGraph) ∧ mkA hG ∈ S
  let Both (f : ℕ → LLStep) (n : ℕ) : Prop := (∀ t < n, f t ≠ .silent) ∧ Ex f n U ∧ Ex f n W
  have hstep : ∀ (n : ℕ) (f : ℕ → LLStep), Both f n →
      ∃ s : LLStep, s ≠ .silent ∧ Both (fun t ↦ if t < n then f t else s) (n + 1) := by
    intro n f ⟨hne_pre, ⟨G_u, hG_u, hpre_u, hmk_u⟩, ⟨G_w, hG_w, hpre_w, hmk_w⟩⟩
    by_contra hno; push Not at hno
    let Pure (s : LLStep) (S : Set M.admissible) : Prop := ∀ {G : CommPattern TwoProc}
      (hG : G ∈ llPatterns), (∀ t < n, G t = (f t).toGraph) → G n = s.toGraph → mkA hG ∈ S
    have hpure : ∀ s : LLStep, s ≠ .silent → Pure s U ∨ Pure s W := fun s hs ↦ by
      have hpre_s : ∀ t < n + 1, (if t < n then f t else s) ≠ .silent := fun t _ ↦ by
        split_ifs with hlt <;> [exact hne_pre t hlt; exact hs]
      have ext : ∀ {G : CommPattern TwoProc}, (∀ t < n, G t = (f t).toGraph) → G n = s.toGraph →
          ∀ t < n + 1, G t = (if t < n then f t else s).toGraph := fun hpre hn t ht ↦
        (Nat.lt_succ_iff_lt_or_eq.mp ht).elim
          (fun h ↦ by simp [h, hpre t h]) (fun h ↦ by simp [h, hn])
      by_cases hUex : Ex (fun t ↦ if t < n then f t else s) (n + 1) U
      · exact Or.inl fun hG hGp hGn ↦ (hcov ⟨_, hG, rfl⟩).elim (fun h ↦ h) fun hW ↦
          False.elim (hno s hs ⟨hpre_s, hUex, _, hG, ext hGp hGn, hW⟩)
      · exact Or.inr fun hG hGp hGn ↦ (hcov ⟨_, hG, rfl⟩).elim
          (fun hU ↦ False.elim (hUex ⟨_, hG, ext hGp hGn, hU⟩)) fun h ↦ h
    have same_side : ∀ (s₁ s₂ tail : LLStep), s₁ ≠ .silent → s₂ ≠ .silent → tail ≠ .silent →
        ∀ (p : TwoProc), (p.other = p ∨ s₁.toGraph p.other p) →
        (p.other = p ∨ s₂.toGraph p.other p) → ¬ tail.toGraph p.other p →
        (Pure s₁ U ↔ Pure s₂ U) := by
      intro s₁ s₂ tail hs₁ hs₂ htail p hs1p hs2p htail_no
      let mkG (s : LLStep) : CommPattern TwoProc :=
        fun t ↦ if t < n then (f t).toGraph else if t = n then s.toGraph else tail.toGraph
      have mkLL : ∀ {s : LLStep}, s ≠ .silent → mkG s ∈ llPatterns := fun {s} hs ↦
        (mem_llPatterns_iff).mpr fun t ↦ by
          dsimp only [mkG]; split_ifs with h1 h2 <;> [exact isLLGraph_of_ne_silent (hne_pre t h1);
            exact isLLGraph_of_ne_silent hs; exact isLLGraph_of_ne_silent htail]
      have h0 : M.nonunifDist (mkA (mkLL hs₁)).1 (mkA (mkLL hs₂)).1 = 0 :=
        nonunifDist_eq_zero_of_localView_eq p fun t ↦ by
          simp only [mkA, localView_syncExec]
          refine syncLocalView_eq_of_no_edge (TwoProc.other_ne p).symm I (m := n + 1)
            (fun r hr ↦ ?_) (fun r hr _ ↦ by
              simp [mkG, show ¬ r < n by omega, show r ≠ n by omega, htail_no]) t le_rfl
          rcases Nat.lt_or_eq_of_le hr with hlt | rfl
          · exact syncLocalView_eq_of_prefix rfl
              (fun s hs _ _ ↦ by simp [mkG, lt_of_lt_of_le hs (Nat.lt_succ_iff.mp hlt)]) p
          · have hv : ∀ q, syncLocalView I (mkG s₁) n q = syncLocalView I (mkG s₂) n q :=
              fun q ↦ syncLocalView_eq_of_prefix rfl (fun s hs _ _ ↦ by simp [mkG, hs]) q
            simp only [syncLocalView_succ, SyncLocalView.step.injEq]; funext q
            rcases TwoProc.eq_or_eq_other p q with rfl | rfl <;> [simp [hv];
              simp only [show p.other = p ∨ mkG s₁ n p.other p by simpa [mkG] using hs1p,
                show p.other = p ∨ mkG s₂ n p.other p by simpa [mkG] using hs2p, ↓reduceIte, hv]]
      have transfer : ∀ {a b : LLStep} (ha : a ≠ .silent) (hb : b ≠ .silent),
          M.nonunifDist (mkA (mkLL ha)).1 (mkA (mkLL hb)).1 = 0 → Pure a U → Pure b U :=
        fun ha hb hd hPa ↦ (hpure _ hb).elim (fun h ↦ h) fun hPb ↦ False.elim (hnot (mkA (mkLL hb))
          ⟨mkG _, mkLL hb, rfl⟩ ⟨mem_of_isOpen_nonunif_of_dist_zero hUo (hPa (mkLL ha)
            (fun t ht ↦ by simp [mkG, ht]) (by simp [mkG])) hd,
            hPb (mkLL hb) (fun t ht ↦ by simp [mkG, ht]) (by simp [mkG])⟩)
      exact ⟨transfer hs₁ hs₂ h0, transfer hs₂ hs₁ (by rw [M.nonunifDist_symm, h0])⟩
    have hrb := same_side .toRight .both .toLeft (by decide) (by decide) (by decide) .right
      (Or.inr (by simp)) (Or.inr (by simp)) (by simp)
    have hbl := same_side .both .toLeft .toRight (by decide) (by decide) (by decide) .left
      (Or.inr (by simp)) (Or.inr (by simp)) (by simp)
    obtain ⟨su, hsu, hsu_eq⟩ := llStep_of_isLLGraph ((mem_llPatterns_iff).mp hG_u n)
    obtain ⟨sw, hsw, hsw_eq⟩ := llStep_of_isLLGraph ((mem_llPatterns_iff).mp hG_w n)
    have hsu_U : Pure su U := (hpure su hsu).elim (fun h ↦ h) fun h ↦
      False.elim (hnot (mkA hG_u) ⟨G_u, hG_u, rfl⟩ ⟨hmk_u, h hG_u hpre_u hsu_eq.symm⟩)
    have hsw_notU : ¬ Pure sw U := fun h ↦
      hnot (mkA hG_w) ⟨G_w, hG_w, rfl⟩ ⟨h hG_w hpre_w hsw_eq.symm, hmk_w⟩
    have all_eq : ∀ s : LLStep, s ≠ .silent → (Pure s U ↔ Pure .both U) := fun s hs ↦ by
      cases s <;> first | exact hrb | exact Iff.rfl | exact hbl.symm | exact absurd rfl hs
    exact hsw_notU ((all_eq sw hsw).mpr ((all_eq su hsu).mp hsu_U))
  obtain ⟨G₀, hG₀, hγ₀eq⟩ := hγ₀F; obtain ⟨G₁, hG₁, hγ₁eq⟩ := hγ₁F
  have hmk₀ : mkA hG₀ ∈ U := by rwa [show mkA hG₀ = γ₀ from Subtype.ext hγ₀eq.symm]
  have hmk₁ : mkA hG₁ ∈ W := by rwa [show mkA hG₁ = γ₁ from Subtype.ext hγ₁eq.symm]
  let seq : ∀ n : ℕ, Σ' f : ℕ → LLStep, Both f n :=
    Nat.rec ⟨fun _ ↦ .both, ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
      ⟨G₀, hG₀, fun _ h ↦ absurd h (Nat.not_lt_zero _), hmk₀⟩,
      ⟨G₁, hG₁, fun _ h ↦ absurd h (Nat.not_lt_zero _), hmk₁⟩⟩⟩ fun n ih ↦
      ⟨fun t ↦ if t < n then ih.1 t else Classical.choose (hstep n ih.1 ih.2),
        (Classical.choose_spec (hstep n ih.1 ih.2)).2⟩
  have hagree : ∀ m n t, t < m → m ≤ n → (seq n).1 t = (seq m).1 t := fun m n t htm hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => simp [seq, lt_of_lt_of_le htm hmn, ih]
  let G_inf : CommPattern TwoProc := fun t ↦ ((seq (t + 1)).1 t).toGraph
  have hG_inf : G_inf ∈ llPatterns := (mem_llPatterns_iff).mpr fun t ↦
    isLLGraph_of_ne_silent ((seq (t + 1)).2.1 t (Nat.lt_succ_self t))
  have match_view : ∀ {k : ℕ} {G' : CommPattern TwoProc}, (∀ r < k, G' r = ((seq k).1 r).toGraph) →
      ∀ t ≤ k, ((mkA hG_inf).1 t).localView .left = (syncExec I G' t).localView .left :=
    fun {k G'} hpre t ht ↦ by
      simp only [mkA, localView_syncExec]
      refine syncLocalView_eq_of_prefix rfl (fun r hr _ _ ↦ ?_) TwoProc.left
      dsimp only [G_inf]; rw [hpre r (lt_of_lt_of_le hr ht),
        hagree (r + 1) k r (Nat.lt_succ_self r) (lt_of_lt_of_le hr ht)]
  rcases hcov (a := mkA hG_inf) ⟨_, hG_inf, rfl⟩ with hU | hW
  · obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync hUo hU
    obtain ⟨G_w, hG_w, hpre_w, hmk_w⟩ := (seq k).2.2.2
    exact hnot (mkA hG_w) ⟨G_w, hG_w, rfl⟩ ⟨hk .left (mkA hG_w) (match_view hpre_w), hmk_w⟩
  · obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync hWo hW
    obtain ⟨G_u, hG_u, hpre_u, hmk_u⟩ := (seq k).2.2.1
    exact hnot (mkA hG_u) ⟨G_u, hG_u, rfl⟩ ⟨hmk_u, hk .left (mkA hG_u) (match_view hpre_u)⟩

/-- In `llModel V` (`[Nonempty V]`), the space of all admissible executions is connected with
respect to `nonunifTopology` (`§7.2.1`). -/
theorem isConnected_llModel_admissible (V : Type*) [Nonempty V] :
    @IsConnected (llModel V).toSystemModel.admissible (llModel V).toSystemModel.nonunifTopology
      Set.univ := by
  rw [llModel_def, maHOSystem_toSystemModel]
  let M := maSystemModel TwoProc V llPatterns
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  let v₀ : V := Classical.arbitrary V
  let Gr : CommPattern TwoProc := fun _ ↦ LLStep.toRight.toGraph
  let Gl : CommPattern TwoProc := fun _ ↦ LLStep.toLeft.toGraph
  have hGr : Gr ∈ llPatterns := (mem_llPatterns_iff).mpr fun _ ↦ isLLGraph_toRight
  have hGl : Gl ∈ llPatterns := (mem_llPatterns_iff).mpr fun _ ↦ isLLGraph_toLeft
  let mkA (I : TwoProc → V) {G : CommPattern TwoProc} (hG : G ∈ llPatterns) : M.admissible :=
    ⟨syncExec I G, (maSystemModel_admissible_iff).mpr ⟨I, G, hG, rfl⟩⟩
  refine ⟨⟨mkA (fun _ ↦ v₀) hGr, trivial⟩,
    fun U W hUo hWo hcov ⟨γ_u, _, hγu_U⟩ ⟨γ_w, _, hγw_W⟩ ↦ ?_⟩
  by_contra hdisj
  have hnot : ∀ γ : M.admissible, ¬ (γ ∈ U ∧ γ ∈ W) := fun γ ⟨hU, hW⟩ ↦ hdisj ⟨γ, trivial, hU, hW⟩
  let AllIn (I : TwoProc → V) (S : Set M.admissible) : Prop :=
    ∀ {G} (hG : G ∈ llPatterns), mkA I hG ∈ S
  have hfib : ∀ I, AllIn I U ∨ AllIn I W := fun I ↦ by
    by_cases hUex : ∃ (G : CommPattern TwoProc) (hG : G ∈ llPatterns), mkA I hG ∈ U
    · refine Or.inl fun {G} hG ↦ (hcov trivial).elim (fun h ↦ h) fun hγW ↦ ?_
      obtain ⟨G', hG', hU'⟩ := hUex
      obtain ⟨x, _, hxU, hxW⟩ := isPreconnected_llFiber_ma I U W hUo hWo (fun _ _ ↦ hcov trivial)
        ⟨mkA I hG', ⟨G', hG', rfl⟩, hU'⟩ ⟨mkA I hG, ⟨G, hG, rfl⟩, hγW⟩
      exact False.elim (hnot x ⟨hxU, hxW⟩)
    · exact Or.inr fun {G} hG ↦ (hcov trivial).elim (fun hU ↦ False.elim (hUex ⟨G, hG, hU⟩))
        fun h ↦ h
  have hsame_val : ∀ I : TwoProc → V, AllIn I U ↔ AllIn (fun _ ↦ v₀) U := fun I ↦ by
    let I' : TwoProc → V := fun p ↦ match p with | .left => I .left | .right => v₀
    have link : ∀ (J₁ J₂ : TwoProc → V) (p q : TwoProc) (hqp : q ≠ p) (G : CommPattern TwoProc)
        (hG : G ∈ llPatterns) (hJ : J₁ p = J₂ p) (hnever : ∀ t, ¬ G t q p),
        AllIn J₁ U ↔ AllIn J₂ U := fun J₁ J₂ p q hqp G hG hJ hnever ↦
      let h0 := nonunifDist_syncExec_eq_zero_of_never_recv llPatterns J₁ J₂ G p q hqp hJ hnever
      ⟨fun h₁ ↦ (hfib J₂).elim (fun h ↦ h) fun h₂ ↦ False.elim (hnot (mkA J₂ hG)
          ⟨mem_of_isOpen_nonunif_of_dist_zero hUo (h₁ hG) h0, h₂ hG⟩),
        fun h₂ ↦ (hfib J₁).elim (fun h ↦ h) fun h₁ ↦ False.elim (hnot (mkA J₁ hG)
          ⟨mem_of_isOpen_nonunif_of_dist_zero hUo (h₂ hG) (by rw [M.nonunifDist_symm, h0]), h₁ hG⟩)⟩
    exact (link I I' .left .right (by decide) Gr hGr rfl fun _ ↦ by simp [Gr]).trans
      (link I' (fun _ ↦ v₀) .right .left (by decide) Gl hGl rfl fun _ ↦ by simp [Gl])
  obtain ⟨Iu, Gu, hGu, hγu_eq⟩ := (maSystemModel_admissible_iff).mp γ_u.2
  obtain ⟨Iw, Gw, hGw, hγw_eq⟩ := (maSystemModel_admissible_iff).mp γ_w.2
  have hv₀ : AllIn (fun _ ↦ v₀) U := (hsame_val Iu).mp ((hfib Iu).elim (fun h ↦ h) fun h ↦
    False.elim (hnot _ ⟨by rwa [show mkA Iu hGu = γ_u from Subtype.ext hγu_eq.symm], h hGu⟩))
  exact hnot _ ⟨(hsame_val Iw).mpr hv₀ hGw,
    by rwa [show mkA Iw hGw = γ_w from Subtype.ext hγw_eq.symm]⟩

/-- Non-uniform terminating consensus is unsolvable in `llModel V` for any nontrivial value set
`V` (`§7.2.1`). -/
theorem llModel_not_solvesNonUnifTerminating (V : Type*) [Nontrivial V] :
    ¬ ∃ Δ : TwoProc → SyncConfig TwoProc V → Option V,
      (llModel V).toSystemModel.SolvesNonUnifTerminating Δ := by
  rintro ⟨Δ, hΔ⟩
  obtain ⟨part, hcl, _, _, hval⟩ :=
    ((llModel V).toSystemModel.solvesNonUnifTerminating_iff_partition_clopen).mp ⟨Δ, hΔ⟩
  obtain ⟨v₀, v₁, hvne⟩ := exists_pair_ne V; have : Nonempty V := ⟨v₀⟩
  let _inst : TopologicalSpace (llModel V).toSystemModel.admissible :=
    (llModel V).toSystemModel.nonunifTopology
  have hGr : (fun _ : ℕ ↦ LLStep.toRight.toGraph) ∈ llPatterns :=
    (mem_llPatterns_iff).mpr fun _ ↦ isLLGraph_toRight
  let mk (v : V) : (llModel V).toSystemModel.admissible := ⟨syncExec (fun _ ↦ v) _,
    (llModel_toSystemModel V ▸ maSystemModel_admissible_iff).mpr ⟨_, _, hGr, rfl⟩⟩
  have hmk_val : ∀ v, mk v ∈ part v := fun v ↦ hval v (mk v)
    ((SystemModel.isValent_iff _).mpr ⟨(mk v).2, fun p ↦ by simp [mk, llModel_toSystemModel]⟩)
  obtain ⟨x, _, hxU, hxW⟩ := (isConnected_llModel_admissible V).isPreconnected
    (part v₀) (part v₀)ᶜ (hcl v₀).2 (hcl v₀).1.isOpen_compl (fun x _ ↦ em _)
    ⟨mk v₀, trivial, hmk_val v₀⟩
    ⟨mk v₁, trivial, fun h ↦ Set.disjoint_left.mp (‹Pairwise (Disjoint on part)› hvne) h
      (hmk_val v₁)⟩
  exact hxW hxU

/-- Uniform terminating consensus is unsolvable in `llModel V` for any nontrivial value set `V`
(`§7.2.1`). -/
theorem llModel_not_solvesUnifTerminating (V : Type*) [Nontrivial V] :
    ¬ ∃ Δ : TwoProc → SyncConfig TwoProc V → Option V,
      (llModel V).toSystemModel.SolvesUnifTerminating Δ :=
  fun ⟨Δ, hΔ⟩ ↦ llModel_not_solvesNonUnifTerminating V ⟨Δ, hΔ.solvesNonUnifTerminating⟩

end LLConnectedAndImpossibility

/-! ## Section 7.2.1: Strong Uniform Terminating Consensus on `LL \ {←^ω}` -/

section LLNoAllLeft

/-- `LL \ {←^ω}` communication patterns (`§7.2.1`): lossy-link patterns excluding `←^ω`. -/
def llNoAllLeftPatterns : Set (CommPattern TwoProc) := llPatterns \ {fun _ ↦ LLStep.toLeft.toGraph}

theorem llNoAllLeftPatterns_def :
    llNoAllLeftPatterns = llPatterns \ {fun _ ↦ LLStep.toLeft.toGraph} := by rfl

@[simp] theorem mem_llNoAllLeftPatterns_iff {G : CommPattern TwoProc} :
    G ∈ llNoAllLeftPatterns ↔ G ∈ llPatterns ∧ G ≠ fun _ ↦ LLStep.toLeft.toGraph := by rfl

/-- `HOSystem` for `LL \ {←^ω}` (`§7.2.1`). -/
noncomputable def llNoAllLeftModel (V : Type*) : HOSystem TwoProc (SyncConfig TwoProc V) V :=
  maHOSystem TwoProc V llNoAllLeftPatterns

theorem llNoAllLeftModel_def (V : Type*) :
    llNoAllLeftModel V = maHOSystem TwoProc V llNoAllLeftPatterns := by rfl

@[simp] theorem llNoAllLeftModel_toSystemModel (V : Type*) :
    (llNoAllLeftModel V).toSystemModel = maSystemModel TwoProc V llNoAllLeftPatterns := by
  rw [llNoAllLeftModel_def, maHOSystem_toSystemModel]

/-- Extract the initial value of process `q` from process `p`'s `SyncLocalView`, if heard. -/
noncomputable def syncViewInitOf {V : Type*} (q p : TwoProc) (w : SyncLocalView TwoProc V) :
    Option V :=
  @SyncLocalView.rec TwoProc V (fun _ ↦ TwoProc → Option V) (fun _ ↦ TwoProc → Option V)
    (fun v r ↦ by classical exact if r = q then some v else none)
    (fun _ ih _ ↦ (ih .left .left).or (ih .right .right)) (fun _ ↦ none) (fun _ res r ↦ res r)
    w p

@[simp] theorem syncViewInitOf_init {V : Type*} (q p : TwoProc) (v : V) :
    syncViewInitOf q p (.init v : SyncLocalView TwoProc V) =
      by classical exact if p = q then some v else none := by rfl

@[simp] theorem syncViewInitOf_step {V : Type*} (q p : TwoProc)
    (f : TwoProc → Option (SyncLocalView TwoProc V)) :
    syncViewInitOf q p (.step f) =
      ((f .left).bind (syncViewInitOf q .left)).or
        ((f .right).bind (syncViewInitOf q .right)) := by
  cases hl : f .left <;> cases hr : f .right <;> simp [syncViewInitOf, hl, hr]

/-- `syncViewInitOf` recovers `some (I q)` iff `q` is causally heard in `syncHeard G t p`. -/
@[simp] theorem syncViewInitOf_syncLocalView {V : Type*} (I : TwoProc → V)
    (G : CommPattern TwoProc) (t : ℕ) (q p : TwoProc) :
    syncViewInitOf q p (syncLocalView I G t p) =
      by classical exact if q ∈ syncHeard G t p then some (I q) else none := by
  classical
  induction t generalizing p with
  | zero =>
      simp only [syncLocalView_zero, syncViewInitOf_init, syncHeard_zero, mem_singleton_iff]
      by_cases h : p = q <;> [subst h; skip] <;> simp [*, Ne.symm]
  | succ t ih =>
      have hex : ∀ (P : TwoProc → Prop), (∃ r, P r) ↔ P .left ∨ P .right := fun P ↦
        ⟨fun ⟨r, hr⟩ ↦ by cases r <;> [exact Or.inl hr; exact Or.inr hr],
         fun h ↦ h.elim (fun h ↦ ⟨.left, h⟩) (fun h ↦ ⟨.right, h⟩)⟩
      simp only [syncLocalView_succ, syncViewInitOf_step, mem_syncHeard_succ_iff, hex]
      by_cases hl : .left = p ∨ G t .left p <;> by_cases hr : .right = p ∨ G t .right p <;>
        by_cases hml : q ∈ syncHeard G t .left <;> by_cases hmr : q ∈ syncHeard G t .right <;>
        simp [hl, hr, hml, hmr, ih]

/-- Terminating consensus algorithm for `LL \ {←^ω}` (`§7.2.1`): `.left` decides `I .left`
immediately; `.right` waits for `.left` in its heard-of view and extracts `I .left`. -/
noncomputable def llNoAllLeftAlg {V : Type*} (p : TwoProc) (C : SyncConfig TwoProc V) : Option V :=
  match p with
  | .left => some (C.init .left)
  | .right => by
      classical
      exact if .left ∈ viewHeard .right (C.localView .right) then
        syncViewInitOf .left .right (C.localView .right) else none

theorem llNoAllLeftAlg_def {V : Type*} (p : TwoProc) (C : SyncConfig TwoProc V) :
    llNoAllLeftAlg p C = match p with
      | .left => some (C.init .left)
      | .right => by
          classical
          exact if .left ∈ viewHeard .right (C.localView .right) then
            syncViewInitOf .left .right (C.localView .right) else none := by rfl

/-- `llNoAllLeftAlg` solves strong uniform terminating consensus on `LL \ {←^ω}` (`§7.2.1`). -/
theorem llNoAllLeftAlg_solvesStrongUnifTerminating (V : Type*) :
    (llNoAllLeftModel V).toSystemModel.SolvesStrongUnifTerminating llNoAllLeftAlg := by
  classical
  rw [llNoAllLeftModel_toSystemModel]
  have heq_I : ∀ (I : TwoProc → V) (G : CommPattern TwoProc) p t v,
      llNoAllLeftAlg p (syncExec I G t) = some v → v = I .left := fun I G p t v hv ↦ by
    cases p
    · simp [llNoAllLeftAlg_def] at hv; exact hv.symm
    · simp only [llNoAllLeftAlg_def, localView_syncExec, viewHeard_syncLocalView,
        syncViewInitOf_syncLocalView] at hv
      split_ifs at hv; exact Option.some.inj hv.symm
  refine ⟨⟨fun p C₁ C₂ h ↦ ?_, fun γ hγ p t₁ t₂ ht v hv ↦ ?_⟩, fun γ hγ p _ ↦ ?_,
    fun γ hγ p q t₁ t₂ v₁ v₂ hv₁ hv₂ ↦ ?_, fun γ hγ p _ t v hv ↦ ?_⟩
  · have hind := maSystemModel_indist_iff.mp h
    cases p <;> simp [llNoAllLeftAlg_def, hind, SyncConfig.init_eq_of_localView_eq hind]
  · obtain ⟨I, G, _, rfl⟩ := (maSystemModel_admissible_iff).mp hγ
    cases p
    · simpa [llNoAllLeftAlg_def] using hv
    · simp only [llNoAllLeftAlg_def, localView_syncExec, viewHeard_syncLocalView,
        syncViewInitOf_syncLocalView] at hv ⊢
      split_ifs at hv with h1; simpa [syncHeard_mono G ht .right h1] using hv
  · obtain ⟨I, G, ⟨hG, hne⟩, rfl⟩ := (maSystemModel_admissible_iff).mp hγ
    cases p
    · exact ⟨0, I .left, by simp [llNoAllLeftAlg_def]⟩
    · have ⟨t₀, ht₀⟩ : ∃ t₀, G t₀ .left .right := by_contra fun hno ↦ hne <| funext fun t ↦ by
        rcases (isLLGraph_iff _).mp ((mem_llPatterns_iff).mp hG t) with h | h | h <;>
          first | exact h | exact absurd (⟨t, by simp [h]⟩ : ∃ t, G t .left .right) hno
      exact ⟨t₀ + 1, I .left, by simp only [llNoAllLeftAlg_def, localView_syncExec,
        viewHeard_syncLocalView, syncViewInitOf_syncLocalView, (mem_syncHeard_succ_iff G t₀ _ _).mpr
          ⟨.left, Or.inr ht₀, self_mem_syncHeard G t₀ .left⟩, ↓reduceIte]⟩
  · obtain ⟨I, G, _, rfl⟩ := (maSystemModel_admissible_iff).mp hγ
    exact (heq_I I G p t₁ v₁ hv₁).trans (heq_I I G q t₂ v₂ hv₂).symm
  · obtain ⟨I, G, _, rfl⟩ := (maSystemModel_admissible_iff).mp hγ
    exact ⟨.left, by simp [heq_I I G p t v hv]⟩

end LLNoAllLeft

/-! ## Section 7.2.3: Safe MinMax Global Decisions and `♢LL` Properness -/

section SafeMinMaxDiamondLL

/-- For any bounded-rooted message adversary and valid cut-off `θ`, `safeMinMaxAlg θ` stabilizes
to `min_{b ∈ bc(γ)} I_b(γ)` (`§7.2.3`). -/
theorem stabGlobalDecision_safeMinMaxAlg_eq_iff {P V : Type*} [Fintype P] [Nonempty P]
    [LinearOrder V] {MA : Set (CommPattern P)} (hBR : IsBoundedRooted MA)
    {θ : P → ℕ → ℕ} (hθ : IsCutOff θ)
    (hΔ : (maSystemModel P V MA).SolvesStabilizing (safeMinMaxAlg θ))
    (γ : (maSystemModel P V MA).admissible) (v : V) :
    (maSystemModel P V MA).stabGlobalDecision (safeMinMaxAlg θ) hΔ γ = v ↔
      (∃ b ∈ (maHOSystem P V MA).broadcasters γ.1,
        (maSystemModel P V MA).execInitVal γ.1 b = v) ∧
      ∀ b ∈ (maHOSystem P V MA).broadcasters γ.1,
        v ≤ (maSystemModel P V MA).execInitVal γ.1 b := by
  classical
  obtain ⟨I, G, hG, hγeq⟩ := (maSystemModel_admissible_iff).mp γ.2
  obtain ⟨T, hT⟩ := (isBoundedRootedPattern_iff G).mp ((isBoundedRooted_iff MA).mp hBR G hG)
  let bc : Set P := (maHOSystem P V MA).broadcasters (syncExec I G)
  obtain ⟨r₀, hr₀⟩ := hT 0
  obtain ⟨b₀, hb₀f, hm_le⟩ := (Finset.univ.filter fun x ↦ x ∈ bc).exists_min_image I
    ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, maHOSystem_broadcasters_iff.mpr fun q ↦
      ⟨T, (mem_syncHeard_iff_causalReachSteps G T r₀ q).mpr (hr₀ q)⟩⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₀f hm_le
  let p : P := Classical.arbitrary P
  let R : ℕ := (Finset.univ.image fun q : P ↦
    Classical.choose ((maHOSystem_broadcasters_iff.mp hb₀f) q)).max' (Finset.univ_nonempty.image _)
  have hR : ∀ q : P, b₀ ∈ syncHeard G R q := fun q ↦ syncHeard_mono G (Finset.le_max' _ _
    (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)) q
    (Classical.choose_spec ((maHOSystem_broadcasters_iff.mp hb₀f) q))
  obtain ⟨L₁, hL₁⟩ := tendsto_atTop_atTop.mp (hθ.tendsto_cutoff p) R
  obtain ⟨L₂, hL₂⟩ := tendsto_atTop_atTop.mp (hθ.tendsto_window p) (max T 1)
  have hp_ev : ∃ L : ℕ, ∀ t ≥ L, safeMinMaxAlg θ p (γ.1 t) = I b₀ := ⟨max L₁ L₂, fun t ht ↦ by
    have ht₁ := hL₁ t (le_trans (le_max_left _ _) ht)
    have ht₂ := hL₂ t (le_trans (le_max_right _ _) ht)
    let t₀ := θ p t; let k := t - t₀; have htk : t₀ + k = t := Nat.add_sub_of_le (by omega)
    obtain ⟨root, hroot⟩ := hT t₀
    have hroot_val : viewMinInit (I p) (syncLocalView I G t₀ root) = I b₀ := le_antisymm
      (viewMinInit_syncLocalView_le (I p) I G t₀ (syncHeard_mono G ht₁ root (hR root)))
      (let ⟨s, hs, hseq⟩ := exists_mem_syncHeard_eq_viewMinInit (I p) I G t₀ root
       hseq ▸ hm_le s (maHOSystem_broadcasters_iff.mpr fun q ↦
         ⟨t₀ + T, causalReachSteps_syncHeard_subset G (hroot q) hs⟩))
    have hroot_mem :
        (root, syncLocalView I G t₀ root) ∈ subViewsAtDepth k p (syncLocalView I G t p) := htk ▸
      (mem_subViewsAtDepth_syncLocalView_iff I G t₀ k p root _).mpr
        ⟨causalReachSteps_mono G (le_trans (le_max_left T 1) ht₂) (hroot p), rfl⟩
    rw [hγeq, safeMinMaxAlg_def, syncExec_round, syncExec_init, localView_syncExec]
    dsimp only; rw [show t - min (θ p t) t = k by simp [k, t₀, min_eq_left (by omega : θ p t ≤ t)]]
    set S := (subViewsAtDepth k p (syncLocalView I G t p)).toFinset
    have hS : S.Nonempty := ⟨_, List.mem_toFinset.mpr hroot_mem⟩
    split_ifs; refine le_antisymm (Finset.max'_le _ _ _ fun u hu ↦ ?_) (hroot_val ▸
      Finset.le_max' (S.image fun qw ↦ viewMinInit (I p) qw.2) _
        (Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr hroot_mem, rfl⟩))
    obtain ⟨qw, hqw, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_, hw⟩ := (mem_subViewsAtDepth_syncLocalView_iff I G t₀ k p qw.1 qw.2).mp
      (htk.symm ▸ List.mem_toFinset.mp hqw)
    rw [hw]; exact viewMinInit_syncLocalView_le (I p) I G t₀ (syncHeard_mono G ht₁ qw.1 (hR qw.1))⟩
  rw [(maSystemModel P V MA).stabGlobalDecision_eq_of_eventually_eq hΔ (by simp) hp_ev]
  have hbc_eq : (maHOSystem P V MA).broadcasters γ.1 = bc := by rw [hγeq]
  have hI : ∀ b, (maSystemModel P V MA).execInitVal γ.1 b = I b := fun b ↦ by rw [hγeq]; simp
  exact ⟨fun h ↦ h ▸ ⟨⟨b₀, hbc_eq ▸ hb₀f, hI b₀⟩, fun b hb ↦ hI b ▸ hm_le b (hbc_eq ▸ hb)⟩,
    fun ⟨⟨b, hb, hbv⟩, hle⟩ ↦ le_antisymm (by rw [← hbv, hI b]; exact hm_le b (hbc_eq ▸ hb))
      (by rw [← hI b₀]; exact hle b₀ (hbc_eq ▸ hb₀f))⟩

/-- Every `♢LL` pattern is boundedly rooted. -/
theorem diamondLLPatterns_isBoundedRooted : IsBoundedRooted diamondLLPatterns :=
  (isBoundedRooted_iff _).mpr fun G hG ↦ (isBoundedRooted_iff _).mp
    bdllPatterns_isBoundedRooted G (diamondLLPatterns_subset_bdllPatterns hG)

/-- `safeMinMaxAlg` solves strong stabilizing consensus on `diamondLLModel` (`§7.2.3`). -/
theorem safeMinMaxAlg_solvesStrongStabilizing_diamondLL (V : Type*) [LinearOrder V]
    {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ) :
    (diamondLLModel V).toSystemModel.SolvesStrongStabilizing (safeMinMaxAlg θ) := by
  rw [diamondLLModel_def, maHOSystem_toSystemModel]
  exact safeMinMaxAlg_solvesStrongStabilizing_of_boundedRooted diamondLLPatterns_isBoundedRooted hθ

/-- `safeMinMaxAlg` solves stabilizing consensus on `diamondLLModel` (`§7.2.3`). -/
theorem safeMinMaxAlg_solvesStabilizing_diamondLL (V : Type*) [LinearOrder V]
    {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ) :
    (diamondLLModel V).toSystemModel.SolvesStabilizing (safeMinMaxAlg θ) :=
  (safeMinMaxAlg_solvesStrongStabilizing_diamondLL V hθ).solvesStabilizing

/-- Global decision of `safeMinMaxAlg` on `diamondLLModel` (`§7.2.3`). -/
theorem stabGlobalDecision_safeMinMaxAlg_diamondLL_eq_iff {V : Type*} [LinearOrder V]
    {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ)
    (γ : (diamondLLModel V).toSystemModel.admissible) (v : V) :
    (diamondLLModel V).toSystemModel.stabGlobalDecision (safeMinMaxAlg θ)
        (safeMinMaxAlg_solvesStabilizing_diamondLL V hθ) γ = v ↔
      (∃ b ∈ (diamondLLModel V).broadcasters γ.1,
        (diamondLLModel V).toSystemModel.execInitVal γ.1 b = v) ∧
      ∀ b ∈ (diamondLLModel V).broadcasters γ.1,
        v ≤ (diamondLLModel V).toSystemModel.execInitVal γ.1 b := by
  generalize safeMinMaxAlg_solvesStabilizing_diamondLL V hθ = hΔ; revert hΔ γ
  rw [diamondLLModel_def, maHOSystem_toSystemModel]; intro γ hΔ
  exact stabGlobalDecision_safeMinMaxAlg_eq_iff diamondLLPatterns_isBoundedRooted hθ hΔ γ v

/-- Global decision of `safeMinMaxAlg` on `bdllModel` (`§7.2.3`). -/
theorem stabGlobalDecision_safeMinMaxAlg_bdll_eq_iff {V : Type*} [LinearOrder V]
    {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ)
    (γ : (bdllModel V).toSystemModel.admissible) (v : V) :
    (bdllModel V).toSystemModel.stabGlobalDecision (safeMinMaxAlg θ)
        (safeMinMaxAlg_solvesStabilizing_bdll V hθ) γ = v ↔
      (∃ b ∈ (bdllModel V).broadcasters γ.1,
        (bdllModel V).toSystemModel.execInitVal γ.1 b = v) ∧
      ∀ b ∈ (bdllModel V).broadcasters γ.1,
        v ≤ (bdllModel V).toSystemModel.execInitVal γ.1 b := by
  generalize safeMinMaxAlg_solvesStabilizing_bdll V hθ = hΔ; revert hΔ γ
  rw [bdllModel_def, maHOSystem_toSystemModel]; intro γ hΔ
  exact stabGlobalDecision_safeMinMaxAlg_eq_iff bdllPatterns_isBoundedRooted hθ hΔ γ v

/-- Every decision set of `safeMinMaxAlg` on `diamondLLModel` is `nonunifTopology`-semi-open
(`§7.2.3`). -/
theorem isSemiOpen_decisionSet_safeMinMaxAlg_diamondLL {V : Type*} [LinearOrder V]
    {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ) (v : V) :
    @IsSemiOpen (diamondLLModel V).toSystemModel.admissible
      (diamondLLModel V).toSystemModel.nonunifTopology
      (((diamondLLModel V).toSystemModel.stabGlobalDecision (safeMinMaxAlg θ)
        (safeMinMaxAlg_solvesStabilizing_diamondLL V hθ)) ⁻¹' {v}) := by
  rw [show (((diamondLLModel V).toSystemModel.stabGlobalDecision (safeMinMaxAlg θ)
        (safeMinMaxAlg_solvesStabilizing_diamondLL V hθ)) ⁻¹' {v}) =
      (((diamondLLModel V).toSystemModel.stabGlobalDecision minMaxAlg
        (minMaxAlg_solvesStabilizing_diamondLL V)) ⁻¹' {v}) from by
    ext γ; simp only [mem_preimage, mem_singleton_iff,
      stabGlobalDecision_safeMinMaxAlg_diamondLL_eq_iff hθ,
      stabGlobalDecision_minMaxAlg_diamondLL_eq_iff]]
  exact isSemiOpen_decisionSet_minMaxAlg_diamondLL v

/-- Properness of the decision sets of `safeMinMaxAlg` on `diamondLLModel` (`§7.2.3`). -/
theorem safeMinMaxAlg_isProperDecisionSets_diamondLL {V : Type*} [LinearOrder V]
    {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ) :
    (diamondLLModel V).toSystemModel.IsProperDecisionSets
      (fun v ↦ ((diamondLLModel V).toSystemModel.stabGlobalDecision (safeMinMaxAlg θ)
        (safeMinMaxAlg_solvesStabilizing_diamondLL V hθ)) ⁻¹' {v}) :=
  ((diamondLLModel V).toSystemModel.isProperDecisionSets_iff_forall_isSemiOpen _).mpr
    (isSemiOpen_decisionSet_safeMinMaxAlg_diamondLL hθ)

/-- Full properness of `safeMinMaxAlg` on `diamondLLModel` (`§7.2.3`). -/
theorem safeMinMaxAlg_isProperStabilizing_diamondLL {V : Type*} [LinearOrder V]
    {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ) :
    (diamondLLModel V).IsProperStabilizing (safeMinMaxAlg θ)
      (safeMinMaxAlg_solvesStabilizing_diamondLL V hθ) := by
  rw [HOSystem.isProperStabilizing_iff, SystemModel.isProperStabilizing_def]
  exact ⟨diamondLLModel_isIIASystem V, safeMinMaxAlg_isProperDecisionSets_diamondLL hθ⟩

end SafeMinMaxDiamondLL

/-! ## Section 7.2.3: Non-Properness and Metric Obstruction in `bdllModel` -/

section BDLLNonProperness

private lemma bdll_tail {G₁ : CommPattern TwoProc} (hG₁ : G₁ ∈ bdllPatterns) (a b : ℕ)
    {s : LLStep} (hs : IsLLGraph s.toGraph) :
    (fun t ↦ if t < a then G₁ t else if t < b then LLStep.silent.toGraph else s.toGraph) ∈
      bdllPatterns :=
  bdll_of_eventually_ll (fun t ↦ by
    split_ifs <;> [exact ((mem_bdllPatterns_iff).mp hG₁).1 t;
      exact Or.inr isSilentGraph_silent; exact Or.inl hs])
    (L := max a b) fun _ _ ↦ by split_ifs <;> [omega; omega; exact hs]

private lemma bdll_upd {G₁ : CommPattern TwoProc} (hG₁ : G₁ ∈ bdllPatterns) (m L : ℕ)
    {s : LLStep} (hs : IsLLGraph s.toGraph) (hR : ∀ t ≥ L, G₁ t = s.toGraph)
    {g : TwoProc → TwoProc → Prop} (hg : IsLLGraph g ∨ IsSilentGraph g) :
    (fun t ↦ if t = m then g else G₁ t) ∈ bdllPatterns :=
  bdll_of_eventually_ll (fun t ↦ by
    split_ifs <;> [exact hg; exact ((mem_bdllPatterns_iff).mp hG₁).1 t])
    (L := max L (m + 1)) fun t _ ↦ by split_ifs <;> [omega; exact hR t (by omega) ▸ hs]

/-- Every stabilizing consensus decision set in `bdllModel V` (`[Nontrivial V]`) has empty
`nonunifTopology`-interior (`§7.2.3`). -/
theorem interior_decisionSet_eq_empty_bdll {V : Type*} [Nontrivial V]
    (Δ : TwoProc → SyncConfig TwoProc V → V)
    (hΔ : (bdllModel V).toSystemModel.SolvesStabilizing Δ) (v : V) :
    @interior (bdllModel V).toSystemModel.admissible (bdllModel V).toSystemModel.nonunifTopology
      (((bdllModel V).toSystemModel.stabGlobalDecision Δ hΔ) ⁻¹' {v}) = ∅ := by
  revert hΔ; rw [bdllModel_toSystemModel]; intro hΔ
  let M := maSystemModel TwoProc V bdllPatterns
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  let W := @interior M.admissible M.nonunifTopology ((M.stabGlobalDecision Δ hΔ) ⁻¹' {v})
  refine eq_empty_iff_forall_notMem.mpr fun γ₀ hγ₀W ↦ ?_
  obtain ⟨I, G₀, hG₀, hγ₀eq⟩ := (maSystemModel_admissible_iff).mp γ₀.2
  obtain ⟨k₀, hk₀⟩ := exists_nat_mem_of_isOpen_nonunif_sync isOpen_interior hγ₀W
  let mkA (J : TwoProc → V) {G : CommPattern TwoProc} (hG : G ∈ bdllPatterns) : M.admissible :=
    ⟨syncExec J G, (maSystemModel_admissible_iff).mpr ⟨J, G, hG, rfl⟩⟩
  have upd_silent : ∀ {G₁ : CommPattern TwoProc} (hG₁ : G₁ ∈ bdllPatterns) {s : LLStep}
      (hs : IsLLGraph s.toGraph) {m L : ℕ} (hR : ∀ t ≥ L, G₁ t = s.toGraph) (p : TwoProc)
      (hno : ∀ r ≥ m, ¬ G₁ r p.other p) (hW : mkA I hG₁ ∈ W),
      ∃ hG' : (fun t ↦ if t = m then LLStep.silent.toGraph else G₁ t) ∈ bdllPatterns,
        mkA I hG' ∈ W := fun {G₁} hG₁ {s} hs {m L} hR p hno hW ↦
    let G' := fun t ↦ if t = m then LLStep.silent.toGraph else G₁ t
    have hG' : G' ∈ bdllPatterns := bdll_upd hG₁ m L hs hR (Or.inr isSilentGraph_silent)
    ⟨hG', mem_of_isOpen_nonunif_of_dist_zero isOpen_interior hW (y := mkA I hG')
      (nonunifDist_eq_zero_of_localView_eq p fun t ↦ localView_syncExec_eq_of_prefix_no_edge I p m t
        (fun s' hs' ↦ by simp [G', hs'.ne]) (fun r hr _ ↦ ⟨hno r hr, fun h ↦ by
          dsimp only [G'] at h; split_ifs at h <;> [simp at h; exact hno r hr h]⟩) t le_rfl)⟩
  have hpeel : ∀ d ≤ k₀, ∃ (L : ℕ) (G : CommPattern TwoProc) (hG : G ∈ bdllPatterns),
      (∀ t, k₀ - d ≤ t → t < L → G t = LLStep.silent.toGraph) ∧
      (∀ t ≥ L, G t = LLStep.toRight.toGraph) ∧ mkA I hG ∈ W := by
    intro d; induction d with
    | zero =>
        intro _
        let G₁ : CommPattern TwoProc := fun t ↦ if t < k₀ then G₀ t
          else if t < k₀ then LLStep.silent.toGraph else LLStep.toRight.toGraph
        have hG₁ : G₁ ∈ bdllPatterns := bdll_tail hG₀ k₀ k₀ isLLGraph_toRight
        refine ⟨k₀, G₁, hG₁, fun t h1 h2 ↦ absurd h1 (by omega), fun t ht ↦ by
            dsimp only [G₁]; split_ifs <;> first | omega | rfl,
          hk₀ .left (mkA I hG₁) fun t ht ↦ hγ₀eq ▸ localView_syncExec_eq_of_prefix_no_edge I .left
            k₀ k₀ (fun s hs ↦ by simp [G₁, hs]) (fun _ _ _ ↦ by omega) t ht⟩
    | succ d ih =>
        intro hd; obtain ⟨L, G, hG, hsil, hR, hγW⟩ := ih (Nat.le_of_succ_le hd)
        let m := k₀ - (d + 1)
        have from_toLeft : ∀ {G' : CommPattern TwoProc} (hG' : G' ∈ bdllPatterns),
            G' m = LLStep.toLeft.toGraph → (∀ t ≥ m + 1, ¬ G' t .right .left) → mkA I hG' ∈ W →
            ∃ (L' : ℕ) (Gf : CommPattern TwoProc) (hGf : Gf ∈ bdllPatterns),
              (∀ t, m ≤ t → t < L' → Gf t = LLStep.silent.toGraph) ∧
              (∀ t ≥ L', Gf t = LLStep.toRight.toGraph) ∧ mkA I hGf ∈ W := by
          intro G' hG' hmL hno' hW'
          obtain ⟨k₁, hk₁⟩ := exists_nat_mem_of_isOpen_nonunif_sync isOpen_interior hW'
          let K₁ := max (k₁ + 1) (m + 1)
          let G₂ : CommPattern TwoProc := fun t ↦ if t < m + 1 then G' t
            else if t < K₁ then LLStep.silent.toGraph else LLStep.toLeft.toGraph
          have hG₂ : G₂ ∈ bdllPatterns := bdll_tail hG' (m + 1) K₁ isLLGraph_toLeft
          have hW₂ : mkA I hG₂ ∈ W := mem_of_no_edge_ball hk₁ .left hG₂ (m + 1)
            (fun s hs ↦ by simp only [G₂, hs, ↓reduceIte]) fun r hr1 _ ↦ ⟨by simpa using hno' r hr1,
              by simp only [G₂, show ¬ r < m + 1 by omega, show r < K₁ by omega, ↓reduceIte]; simp⟩
          have hno2 : ∀ r ≥ m, ¬ G₂ r TwoProc.right.other .right := fun r hr ↦ by
            dsimp only [G₂]; split_ifs <;> [rw [show r = m by omega, hmL]; skip; skip] <;> simp
          let G₃ : CommPattern TwoProc := fun t ↦ if t = m then LLStep.silent.toGraph else G₂ t
          obtain ⟨(hG₃ : G₃ ∈ bdllPatterns), hW₃⟩ := upd_silent hG₂ isLLGraph_toLeft (m := m)
            (L := K₁) (fun t ht ↦ by simp only [G₂, show ¬ t < m + 1 by omega,
              show ¬ t < K₁ by omega, ↓reduceIte]) .right hno2 hW₂
          obtain ⟨k₃, hk₃⟩ := exists_nat_mem_of_isOpen_nonunif_sync isOpen_interior hW₃
          let L' := max K₁ (k₃ + 1); let G₄ : CommPattern TwoProc := fun t ↦
            if t < m then G₃ t else if t < L' then LLStep.silent.toGraph else LLStep.toRight.toGraph
          have hG₄ : G₄ ∈ bdllPatterns := bdll_tail hG₃ m L' isLLGraph_toRight
          refine ⟨L', G₄, hG₄, fun t ht1 ht2 ↦ by simp [G₄, show ¬ t < m by omega, ht2],
            fun t ht ↦ by simp [G₄, show ¬ t < m by omega, show ¬ t < L' by omega],
            mem_of_no_edge_ball hk₃ .right hG₄ m (fun s hs ↦ by simp [G₄, G₃, hs, hs.ne])
              fun r hr1 _ ↦ ⟨by split_ifs <;> [simp; exact hno2 r hr1],
              by simp [G₄, show ¬ r < m by omega, show r < L' by omega]⟩⟩
        have hno_l : ∀ r ≥ m + 1, ¬ G r .right .left := fun r hr ↦ by
          by_cases hL : r < L <;> [simp [hsil r (by omega) hL]; simp [hR r (Nat.le_of_not_lt hL)]]
        rcases ((mem_bdllPatterns_iff).mp hG).1 m with hLL | hsil_m
        · rcases (isLLGraph_iff _).mp hLL with hm | hm | hm
          · obtain ⟨hG', hW'⟩ := upd_silent hG isLLGraph_toRight (m := m) hR .left (fun r hr ↦
              (eq_or_lt_of_le hr).elim (fun h ↦ by simp [← h, hm])
                (fun h' ↦ by simpa using hno_l r h')) hγW
            refine ⟨max L (m + 1), _, hG', fun t ht1 ht2 ↦ ?_,
              fun t ht ↦ by simp [show t ≠ m by omega, hR t (by omega)], hW'⟩
            split_ifs
            · rfl
            · by_cases hL : t < L <;> [exact hsil t (by omega) hL; omega]
          · let G' : CommPattern TwoProc := fun t ↦ if t = m then LLStep.toLeft.toGraph else G t
            have hG' : G' ∈ bdllPatterns :=
              bdll_upd hG m L isLLGraph_toRight hR (Or.inl isLLGraph_toLeft)
            have h0 : M.nonunifDist (mkA I hG).1 (mkA I hG').1 = 0 :=
              nonunifDist_eq_zero_of_localView_eq .left fun t ↦ by
                simp only [mkA, localView_syncExec]
                refine syncLocalView_eq_of_no_edge (by decide : TwoProc.left ≠ .right) I
                  (m := m + 1) (fun r hr ↦ ?_) (fun r hr1 _ ↦ by
                    simpa [G', show r ≠ m by omega] using hno_l r hr1) t le_rfl
                rcases Nat.lt_or_eq_of_le hr with _ | rfl
                · exact syncLocalView_eq_of_prefix rfl
                    (fun s _ _ _ ↦ by simp [G', show s ≠ m by omega]) TwoProc.left
                · have hv : ∀ q, syncLocalView I G m q = syncLocalView I G' m q := fun q ↦
                    syncLocalView_eq_of_prefix rfl (fun s hs _ _ ↦ by simp [G', hs.ne]) q
                  simp only [syncLocalView_succ, SyncLocalView.step.injEq]; funext q
                  cases q <;> simp [hm, G', hv]
            exact from_toLeft hG' (by simp [G'])
              (fun t ht ↦ by simpa [G', show t ≠ m by omega] using hno_l t ht)
              (mem_of_isOpen_nonunif_of_dist_zero isOpen_interior hγW h0)
          · exact from_toLeft hG hm hno_l hγW
        · rw [isSilentGraph_iff] at hsil_m
          exact ⟨L, G, hG, fun t ht1 ht2 ↦ (eq_or_lt_of_le ht1).elim
            (fun htm ↦ htm ▸ hsil_m) (fun _ ↦ hsil t (by omega) ht2), hR, hγW⟩
  obtain ⟨L, G, hG, hsil, hR, hγW⟩ := hpeel k₀ le_rfl
  obtain ⟨w, hwne⟩ := exists_ne v
  let I₁ : TwoProc → V := fun p ↦ match p with | .left => I .left | .right => w
  have hnev_l : ∀ t, ¬ G t .right .left := fun t ↦ by
    by_cases hL : t < L <;> [simp [hsil t (by omega) hL]; simp [hR t (Nat.le_of_not_lt hL)]]
  obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync isOpen_interior
    (mem_of_isOpen_nonunif_of_dist_zero isOpen_interior hγW (y := mkA I₁ hG) (by
      exact nonunifDist_syncExec_eq_zero_of_never_recv bdllPatterns I I₁ G .left .right
        (by decide) rfl hnev_l))
  let G' : CommPattern TwoProc := fun t ↦
    if t < 0 then G t else if t < k then LLStep.silent.toGraph else LLStep.toLeft.toGraph
  have hG' : G' ∈ bdllPatterns := bdll_tail hG 0 k isLLGraph_toLeft
  have hW₂ : mkA I₁ hG' ∈ W := mem_of_no_edge_ball hk .left hG' 0 (fun _ h ↦ absurd h (by omega))
    fun r _ hr ↦ ⟨by simpa using hnev_l r, by dsimp only [G']; split_ifs <;> first | omega | simp⟩
  have hW₃ : mkA (fun _ ↦ w) hG' ∈ W := mem_of_isOpen_nonunif_of_dist_zero isOpen_interior hW₂
    (y := mkA (fun _ ↦ w) hG') (nonunifDist_syncExec_eq_zero_of_never_recv bdllPatterns I₁
      (fun _ ↦ w) G' .right .left (by decide) rfl fun t ↦ by
        dsimp only [G']; split_ifs <;> first | omega | simp)
  exact hwne ((M.stabGlobalDecision_eq_of_isValent hΔ ((SystemModel.isValent_iff _).mpr
    ⟨(mkA _ hG').2, fun p ↦ by simp [mkA, M]⟩)).symm.trans (interior_subset hW₃))

/-- No singleton `{γ}` is `nonunifTopology`-open in `bdllModel V` (`§7.2.3`). -/
theorem not_isOpen_singleton_bdll {V : Type*} (γ : (bdllModel V).toSystemModel.admissible) :
    ¬ @IsOpen (bdllModel V).toSystemModel.admissible (bdllModel V).toSystemModel.nonunifTopology
      ({γ} : Set _) := by
  revert γ; rw [bdllModel_toSystemModel]; intro γ hopen
  obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync hopen rfl
  obtain ⟨I, G, hG, hγeq⟩ := (maSystemModel_admissible_iff).mp γ.2
  have mk : ∀ {s : LLStep}, IsLLGraph s.toGraph → syncExec I (fun t ↦ if t < k then G t
      else if t < k then LLStep.silent.toGraph else s.toGraph) = γ.1 := fun hs ↦
    congrArg Subtype.val <| mem_of_no_edge_ball (fun p δ hv ↦ hk p δ fun t ht ↦ hγeq ▸ hv t ht)
      .left (bdll_tail hG k k hs) k (fun s' hs' ↦ by simp [hs']) fun _ h1 h2 ↦ by omega
  have heq := congrFun
    ((syncExec_injective ((mk isLLGraph_toRight).trans (mk isLLGraph_toLeft).symm)).2) k
  exact absurd (congrFun (congrFun heq .left) .right) (by simp)

/-- In `bdllModel V` (`[Nontrivial V]`), no stabilizing consensus decision set is
`nonunifTopology`-semi-open (`§7.2.3`). -/
theorem not_isSemiOpen_decisionSet_bdll {V : Type*} [Nontrivial V]
    (Δ : TwoProc → SyncConfig TwoProc V → V)
    (hΔ : (bdllModel V).toSystemModel.SolvesStabilizing Δ) (v : V) :
    ¬ @IsSemiOpen (bdllModel V).toSystemModel.admissible
      (bdllModel V).toSystemModel.nonunifTopology
      (((bdllModel V).toSystemModel.stabGlobalDecision Δ hΔ) ⁻¹' {v}) := by
  let _inst : TopologicalSpace (bdllModel V).toSystemModel.admissible :=
    (bdllModel V).toSystemModel.nonunifTopology
  intro hso; obtain ⟨γ, hγ⟩ := (bdllModel_isIIASystem V).exists_isValent v
  have hcl := TopologicalSpace.isSemiOpen_iff.mp hso
    ((bdllModel V).toSystemModel.stabGlobalDecision_eq_of_isValent hΔ (γ := ⟨γ, hγ.admissible⟩) hγ)
  rw [interior_decisionSet_eq_empty_bdll Δ hΔ v, closure_empty] at hcl; exact hcl

/-- In `bdllModel V` (`[Nontrivial V]`), no stabilizing consensus algorithm has proper decision
sets (`§7.2.3`). -/
theorem not_isProperDecisionSets_bdll {V : Type*} [Nontrivial V]
    (Δ : TwoProc → SyncConfig TwoProc V → V)
    (hΔ : (bdllModel V).toSystemModel.SolvesStabilizing Δ) :
    ¬ (bdllModel V).toSystemModel.IsProperDecisionSets
      (fun v ↦ ((bdllModel V).toSystemModel.stabGlobalDecision Δ hΔ) ⁻¹' {v}) := by
  rw [(bdllModel V).toSystemModel.isProperDecisionSets_iff_forall_isSemiOpen]
  exact fun h ↦ not_isSemiOpen_decisionSet_bdll Δ hΔ (Classical.arbitrary V) (h _)

/-- In `bdllModel V` (`[Nontrivial V]`), no stabilizing consensus algorithm is proper (`§7.2.3`). -/
theorem not_isProperStabilizing_bdll {V : Type*} [Nontrivial V]
    (Δ : TwoProc → SyncConfig TwoProc V → V)
    (hΔ : (bdllModel V).toSystemModel.SolvesStabilizing Δ) :
    ¬ (bdllModel V).IsProperStabilizing Δ hΔ := by
  rw [HOSystem.isProperStabilizing_iff, SystemModel.isProperStabilizing_def]
  exact fun ⟨_, h⟩ ↦ not_isProperDecisionSets_bdll Δ hΔ h

/-- When `V` is a `Subsingleton`, every decision set of `safeMinMaxAlg` on `bdllModel V` is
`nonunifTopology`-semi-open (`§7.2.3`). -/
theorem isSemiOpen_decisionSet_safeMinMaxAlg_bdll_of_subsingleton {V : Type*}
    [Subsingleton V] [LinearOrder V] {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ) (v : V) :
    @IsSemiOpen (bdllModel V).toSystemModel.admissible (bdllModel V).toSystemModel.nonunifTopology
      (((bdllModel V).toSystemModel.stabGlobalDecision (safeMinMaxAlg θ)
        (safeMinMaxAlg_solvesStabilizing_bdll V hθ)) ⁻¹' {v}) := by
  rw [show (((bdllModel V).toSystemModel.stabGlobalDecision (safeMinMaxAlg θ)
        (safeMinMaxAlg_solvesStabilizing_bdll V hθ)) ⁻¹' {v}) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun _ ↦ Subsingleton.elim _ _]
  exact @TopologicalSpace.isSemiOpen_univ _ (bdllModel V).toSystemModel.nonunifTopology

/-- When `V` is a `Subsingleton`, `safeMinMaxAlg` has proper decision sets on `bdllModel V`. -/
theorem safeMinMaxAlg_isProperDecisionSets_bdll_of_subsingleton {V : Type*}
    [Subsingleton V] [LinearOrder V] {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ) :
    (bdllModel V).toSystemModel.IsProperDecisionSets
      (fun v ↦ ((bdllModel V).toSystemModel.stabGlobalDecision (safeMinMaxAlg θ)
        (safeMinMaxAlg_solvesStabilizing_bdll V hθ)) ⁻¹' {v}) :=
  ((bdllModel V).toSystemModel.isProperDecisionSets_iff_forall_isSemiOpen _).mpr
    (isSemiOpen_decisionSet_safeMinMaxAlg_bdll_of_subsingleton hθ)

/-- The radius-`2⁻¹` forward open ball around a `v`-valent `↔^ω` execution in `bdllModel V`
is contained in `Σ_v` (though it is not `nonunifTopology`-open). -/
theorem forwardOpenBall_subset_decisionSet_bdll_both {V : Type*}
    (Δ : TwoProc → SyncConfig TwoProc V → V)
    (hΔ : (bdllModel V).toSystemModel.SolvesStabilizing Δ) (v : V) :
    let γ : (bdllModel V).toSystemModel.admissible := ⟨syncExec (fun _ ↦ v)
      (fun _ ↦ LLStep.both.toGraph), (bdllModel_toSystemModel V ▸
        maSystemModel_admissible_iff).mpr ⟨_, _, (mem_bdllPatterns_iff).mpr
        ⟨fun _ ↦ Or.inl ((isLLGraph_iff _).mpr (Or.inr (Or.inl rfl))),
          0, fun t ↦ ⟨t, le_rfl, le_rfl, (isLLGraph_iff _).mpr (Or.inr (Or.inl rfl))⟩⟩, rfl⟩⟩
    QuasiUniformity.forwardOpenBall (fun α β : (bdllModel V).toSystemModel.admissible ↦
      (bdllModel V).toSystemModel.nonunifDist α.1 β.1) γ (2⁻¹ : ℝ) ⊆
        ((bdllModel V).toSystemModel.stabGlobalDecision Δ hΔ) ⁻¹' {v} := by
  intro γ β hβ
  obtain ⟨p, _, hpdist⟩ := ((bdllModel V).toSystemModel.nonunifDist_lt_iff (by norm_num)).mp
    (by simpa [QuasiUniformity.mem_forwardOpenBall] using hβ :
      (bdllModel V).toSystemModel.nonunifDist γ.1 β.1 < (2 : ℝ) ^ (-(1 : ℤ)))
  obtain ⟨hind, _, _⟩ :=
    ((bdllModel V).toSystemModel.viewDist_lt_inv_two_pow_iff p γ.1 β.1 1).mp hpdist 1 le_rfl
  obtain ⟨J, G', _, hβeq⟩ := (bdllModel_toSystemModel V ▸ maSystemModel_admissible_iff).mp β.2
  have hv : syncLocalView (fun _ ↦ v) (fun _ ↦ LLStep.both.toGraph) 1 p =
      syncLocalView J G' 1 p := by
    simpa [γ, hβeq, bdllModel_toSystemModel] using hind
  have hJv : J = fun _ ↦ v := funext fun q ↦ (mem_syncHeard_imp_init_eq
    ((mem_syncHeard_succ_iff _ 0 p q).mpr ⟨q, Or.inr (by simp), self_mem_syncHeard _ 0 q⟩) hv).symm
  exact (bdllModel V).toSystemModel.stabGlobalDecision_eq_of_isValent hΔ
    ((SystemModel.isValent_iff _).mpr ⟨β.2, fun q ↦ by simp [hβeq, hJv, bdllModel_toSystemModel]⟩)

/-- `nonunifDist` violates the triangle inequality on `bdllModel V` (`[Nontrivial V]`), so
forward open balls need not be `nonunifTopology`-open (`§7.2.3`). -/
theorem nonunifDist_not_triangle_bdll (V : Type*) [Nontrivial V] :
    ∃ α β γ : (bdllModel V).toSystemModel.admissible,
      (bdllModel V).toSystemModel.nonunifDist α.1 β.1 +
        (bdllModel V).toSystemModel.nonunifDist β.1 γ.1 <
      (bdllModel V).toSystemModel.nonunifDist α.1 γ.1 := by
  rw [bdllModel_toSystemModel]; let M := maSystemModel TwoProc V bdllPatterns
  obtain ⟨v, w, hvw⟩ := exists_pair_ne V
  let Gα : CommPattern TwoProc := fun t ↦
    if t = 1 then LLStep.both.toGraph else LLStep.toRight.toGraph
  let Gβ : CommPattern TwoProc := fun _ ↦ LLStep.toRight.toGraph
  have hGα : Gα ∈ bdllPatterns := bdll_of_eventually_ll (fun t ↦ by
    dsimp only [Gα]; split_ifs <;> [exact Or.inl isLLGraph_both; exact Or.inl isLLGraph_toRight])
    (L := 2) fun t ht ↦ by simp [Gα, show t ≠ 1 by omega, isLLGraph_toRight]
  have hGβ : Gβ ∈ bdllPatterns :=
    bdll_of_eventually_ll (fun _ ↦ Or.inl isLLGraph_toRight) (L := 0) fun _ _ ↦ isLLGraph_toRight
  let mkA (J : TwoProc → V) {G : CommPattern TwoProc} (hG : G ∈ bdllPatterns) : M.admissible :=
    ⟨syncExec J G, (maSystemModel_admissible_iff).mpr ⟨J, G, hG, rfl⟩⟩
  let Iγ : TwoProc → V := fun p ↦ match p with | .left => v | .right => w
  let α := mkA (fun _ ↦ v) hGα; let β := mkA (fun _ ↦ v) hGβ; let γ := mkA Iγ hGβ
  have h1 : M.nonunifDist α.1 β.1 < (2 : ℝ) ^ (-(2 : ℤ)) :=
    (M.nonunifDist_lt_iff (by norm_num)).mpr ⟨.right, by simp [M],
      (M.viewDist_lt_inv_two_pow_iff .right α.1 β.1 2).mpr fun t ht ↦ ⟨by
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
        · simp [α, β, mkA, M]
        · simp [α, β, mkA, M, syncLocalView_succ, Gα, Gβ]
        · simp only [α, β, mkA, M, maSystemModel_indist_iff, localView_syncExec,
            syncLocalView_succ, SyncLocalView.step.injEq]
          exact funext fun q ↦ by dsimp only [Gα, Gβ]; cases q <;> simp,
        by simp [M], by simp [M]⟩⟩
  have h2 : M.nonunifDist β.1 γ.1 = 0 := nonunifDist_syncExec_eq_zero_of_never_recv bdllPatterns
    (fun _ ↦ v) Iγ Gβ .left .right (by decide) rfl fun _ ↦ by simp [Gβ]
  have h3 : (2 : ℝ) ^ (-(2 : ℤ)) ≤ M.nonunifDist α.1 γ.1 :=
    (M.le_nonunifDist_iff (by norm_num)).mpr fun p _ ↦ not_lt.mp fun hlt ↦ by
      have hv := (M.viewDist_lt_inv_two_pow_iff p α.1 γ.1 2).mp hlt
      cases p
      · have h2l := (hv 2 le_rfl).1; simp only [α, γ, mkA, M, maSystemModel_indist_iff,
          localView_syncExec, syncLocalView_succ, SyncLocalView.step.injEq] at h2l
        exact absurd (congrFun h2l .right) (by simp [Gα, Gβ])
      · have h0r := (hv 0 (Nat.zero_le 2)).1; simp only [α, γ, mkA, M, maSystemModel_indist_iff,
          localView_syncExec, syncLocalView_zero, SyncLocalView.init.injEq, Iγ] at h0r
        exact hvw h0r
  exact ⟨α, β, γ, by linarith⟩

end BDLLNonProperness

end Papers.arxiv_2411_07106
