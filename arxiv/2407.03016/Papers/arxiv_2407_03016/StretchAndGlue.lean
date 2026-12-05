module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.SkeletonsAndAntiNets

/-!
# Sequence Stretches, Skeleton Synchronization, and Station-Net Gluing

Monotone surjective sequence stretches, preservation of endpoints, difference dilations, nets,
anti-nets, stations, skeletons, and coordinate orderings, skeleton and station synchronization,
gluing $\mathbf{r} \oplus \mathbf{s}$ of a station and a net, and a genuine-carrier counterexample
to the unedited orthogonality formula under standard Lean axioms.

## Main declarations

* `IsStretchMap`, `IsStretch`, `IsStretchPair`, `IsStretchTriple`,
  `skelPrec_two_six_of_three_five_of_norm_sub_le`: sequence stretches $\vartriangleright_{\hat{m}}$,
  preservation laws, and coordinate-precedence perturbation under supremum norm $\gamma$.
* `exists_skeleton_stretches_sup_le`, `exists_pair_and_net_stretches`,
  `exists_triple_and_station_stretches`: skeleton and station synchronization stretches.
* `isNet_seqAdd_of_isStation_of_isNet`, `glued_net_and_antiNet_properties`,
  `exists_glued_net_and_antiNet`, `not_seqOrthogonal_seqInter_forwardDiff_seqAdd`,
  `erratum_glued_net_orthogonal_counterexample`: station-net gluing $\mathbf{r} \oplus \mathbf{s}$,
  combined offspring preparation, and genuine-carrier counterexample to the unedited orthogonality.

## Source correspondence

* `IsStretchMap`, `IsStretch`, `IsStretchPair`, `IsStretchTriple`, preservation laws,
  `skelPrec_two_six_of_three_five_of_norm_sub_le`: `main.tex`
  lines 1518–1552 (`\eqref{eq:complex3}`, `\eqref{eq:complex3.1}`, `\eqref{eq:complex3.2}`,
  `arXiv:2407.03016v1`).
* `exists_pair_and_net_stretches`, `exists_skeleton_stretches_sup_le`,
  `exists_triple_and_station_stretches`: ,
  ,  (lines 1559–1683).
* `isNet_seqAdd_of_isStation_of_isNet`, `glued_net_and_antiNet_properties`,
  `exists_glued_net_and_antiNet`: ,  (lines 1687–1773).

## Formalization Notes

* In  part A.3) (`main.tex` line 1741,
  `arXiv:2407.03016v1`), $(t_1 \otimes \Delta_1 \mathbf{t}^{\#}(t, t_1)) \perp ((t \setminus t_1)
  \otimes \mathbf{t}^{\#}(t, t_1))$ omits $\Delta_1$ on the second factor (cf.
  item 4) on line 1695 and Step III on line 1802). For $t_1 \ne \emptyset$, this fails at the
  first index with $\hat{\mathbf{t}}^\ast(k) \ne \emptyset$ since $(t \setminus t_1) \cap
  \mathbf{t}^{\#}(k) = \doublehat{\mathbf{t}}^+(k) \in \mathcal{F}_{\beta'}$ is nonempty; see
  `not_seqOrthogonal_seqInter_forwardDiff_seqAdd` and `erratum_glued_net_orthogonal_counterexample`.
  `glued_net_and_antiNet_properties` and `exists_glued_net_and_antiNet` prove the repaired relation.
-/

public section

namespace Papers.arxiv_2407_03016

private theorem pair_empty_mem_soulFamilyRhoSigma {T : Set Plane} {β' γ' : ℝ} (hγ' : 0 ≤ γ')
    {u : Set Plane} (hu : u ∈ rhoConvexFamily T β') :
    (u, ∅) ∈ soulFamilyRhoSigma T β' γ' :=
  mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
    ⟨isSoul_iff.mpr ⟨Set.empty_subset _, (mem_rhoConvexFamily_iff.mp hu).1,
      by simpa using (mem_rhoConvexFamily_iff.mp hu).1⟩, hu, by simpa using hu⟩, by simpa using hγ'⟩

private theorem sdiff_pair_mem_soulFamilyRhoSigma {T : Set Plane} {β' γ' : ℝ} {a b : Set Plane}
    (ha : a ∈ rhoConvexFamily T β') (hc : a \ (a \ b) ∈ rhoConvexFamily T β')
    (hd : Metric.diam (a \ b) ≤ γ') : (a, a \ b) ∈ soulFamilyRhoSigma T β' γ' :=
  mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
    ⟨isSoul_iff.mpr ⟨Set.sdiff_subset, (mem_rhoConvexFamily_iff.mp ha).1,
      (mem_rhoConvexFamily_iff.mp hc).1⟩, ha, hc⟩, hd⟩

/-! ### 1. Sequence stretches and skeleton synchronization -/

/-- A map $k : \mathrm{Fin}\,\hat{m} \to \mathrm{Fin}\,m$ is a stretch map if it is monotone
non-decreasing and surjective. -/
def IsStretchMap {m m_hat : ℕ} (k : Fin m_hat → Fin m) : Prop :=
  Monotone k ∧ Function.Surjective k

theorem isStretchMap_def {m m_hat : ℕ} (k : Fin m_hat → Fin m) :
    IsStretchMap k = (Monotone k ∧ Function.Surjective k) := by rfl
@[simp, grind =] theorem isStretchMap_iff {m m_hat : ℕ} {k : Fin m_hat → Fin m} :
    IsStretchMap k ↔ Monotone k ∧ Function.Surjective k := by rfl

/-- Composition of stretch maps is a stretch map. -/
theorem IsStretchMap.comp {m₀ m₁ m₂ : ℕ} {k₁ : Fin m₂ → Fin m₁} {k₂ : Fin m₁ → Fin m₀}
    (h₁ : IsStretchMap k₁) (h₂ : IsStretchMap k₂) : IsStretchMap (k₂ ∘ k₁) :=
  ⟨h₂.1.comp h₁.1, h₂.2.comp h₁.2⟩

private theorem IsStretchMap.pos {m m_hat : ℕ} {k : Fin m_hat → Fin m} (hk : IsStretchMap k)
    (hm : 0 < m) : 0 < m_hat := let ⟨l, _⟩ := hk.2 ⟨0, hm⟩; Nat.zero_lt_of_lt l.isLt
private theorem IsStretchMap.map_zero {m m_hat : ℕ} {k : Fin m_hat → Fin m} (hk : IsStretchMap k)
    (hm : 0 < m) : k ⟨0, hk.pos hm⟩ = ⟨0, hm⟩ :=
  let ⟨l, hl⟩ := hk.2 ⟨0, hm⟩
  le_antisymm (hl ▸ hk.1 (Fin.le_def.mpr (Nat.zero_le l.val))) (Fin.le_def.mpr (Nat.zero_le _))
private theorem IsStretchMap.map_last {m m_hat : ℕ} {k : Fin m_hat → Fin m} (hk : IsStretchMap k)
    (hm : 0 < m) : k ⟨m_hat - 1, Nat.sub_lt (hk.pos hm) zero_lt_one⟩ =
      ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
  let ⟨l, hl⟩ := hk.2 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  le_antisymm (Fin.le_def.mpr (Nat.le_sub_one_of_lt (k _).isLt))
    (hl ▸ hk.1 (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.isLt)))

private theorem IsStretchMap.step_eq_or_succ {m m_hat : ℕ} {k : Fin m_hat → Fin m}
    (hk : IsStretchMap k) (l : Fin m_hat) (hl : 0 < l.val) :
    k l = k ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ ∨
      (k l).val = (k ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩).val + 1 := by
  set l' : Fin m_hat := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
  have hle : (k l').val ≤ (k l).val := Fin.le_def.mp (hk.1 (Fin.le_def.mpr (Nat.sub_le l.val 1)))
  have hbound : (k l).val ≤ (k l').val + 1 := by
    by_contra hgt
    obtain ⟨j, hj⟩ := hk.2 ⟨(k l').val + 1, by have := (k l).isLt; omega⟩
    have hjv : (k j).val = (k l').val + 1 := congrArg Fin.val hj
    by_cases hjl : j.val ≤ l'.val
    · have := Fin.le_def.mp (hk.1 (Fin.le_def.mpr hjl)); omega
    · have hlj : l.val ≤ j.val := by dsimp only [l'] at hjl; omega
      have := Fin.le_def.mp (hk.1 (Fin.le_def.mpr hlj)); omega
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact Or.inl (Fin.ext heq.symm)
  · exact Or.inr (by omega)

/-- Stretch relation $\hat{\mathbf{a}} \vartriangleright_{\hat{m}} \mathbf{a}$ between sequences of
lengths $\hat{m}$ and $m$. -/
def IsStretch {α : Type*} {m m_hat : ℕ} (a_hat : Fin m_hat → α) (a : Fin m → α) : Prop :=
  ∃ k : Fin m_hat → Fin m, IsStretchMap k ∧ ∀ l, a_hat l = a (k l)

theorem isStretch_def {α : Type*} {m m_hat : ℕ} (a_hat : Fin m_hat → α) (a : Fin m → α) :
    IsStretch a_hat a =
      (∃ k : Fin m_hat → Fin m, IsStretchMap k ∧ ∀ l, a_hat l = a (k l)) := by rfl
@[simp, grind =] theorem isStretch_iff {α : Type*} {m m_hat : ℕ} {a_hat : Fin m_hat → α}
    {a : Fin m → α} :
    IsStretch a_hat a ↔ ∃ k : Fin m_hat → Fin m, IsStretchMap k ∧ ∀ l, a_hat l = a (k l) := by rfl

/-- Simultaneous stretch $(\hat{\mathbf{a}}, \hat{\mathbf{b}}) \vartriangleright_{\hat{m}}
(\mathbf{a}, \mathbf{b})$ along a common stretch map. -/
def IsStretchPair {α β : Type*} {m m_hat : ℕ} (a_hat : Fin m_hat → α) (b_hat : Fin m_hat → β)
    (a : Fin m → α) (b : Fin m → β) : Prop :=
  ∃ k : Fin m_hat → Fin m, IsStretchMap k ∧ (∀ l, a_hat l = a (k l)) ∧ (∀ l, b_hat l = b (k l))

theorem isStretchPair_def {α β : Type*} {m m_hat : ℕ} (a_hat : Fin m_hat → α)
    (b_hat : Fin m_hat → β) (a : Fin m → α) (b : Fin m → β) :
    IsStretchPair a_hat b_hat a b = (∃ k : Fin m_hat → Fin m, IsStretchMap k ∧
      (∀ l, a_hat l = a (k l)) ∧ (∀ l, b_hat l = b (k l))) := by rfl
@[simp, grind =] theorem isStretchPair_iff {α β : Type*} {m m_hat : ℕ} {a_hat : Fin m_hat → α}
    {b_hat : Fin m_hat → β} {a : Fin m → α} {b : Fin m → β} :
    IsStretchPair a_hat b_hat a b ↔ ∃ k : Fin m_hat → Fin m, IsStretchMap k ∧
      (∀ l, a_hat l = a (k l)) ∧ (∀ l, b_hat l = b (k l)) := by rfl

/-- Simultaneous stretch $(\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{c}})
\vartriangleright_{\hat{m}} (\mathbf{a}, \mathbf{b}, \mathbf{c})$ along a common stretch map. -/
def IsStretchTriple {α β γ : Type*} {m m_hat : ℕ} (a_hat : Fin m_hat → α) (b_hat : Fin m_hat → β)
    (c_hat : Fin m_hat → γ) (a : Fin m → α) (b : Fin m → β) (c : Fin m → γ) : Prop :=
  ∃ k : Fin m_hat → Fin m, IsStretchMap k ∧
    (∀ l, a_hat l = a (k l)) ∧ (∀ l, b_hat l = b (k l)) ∧ (∀ l, c_hat l = c (k l))

theorem isStretchTriple_def {α β γ : Type*} {m m_hat : ℕ} (a_hat : Fin m_hat → α)
    (b_hat : Fin m_hat → β) (c_hat : Fin m_hat → γ)
    (a : Fin m → α) (b : Fin m → β) (c : Fin m → γ) :
    IsStretchTriple a_hat b_hat c_hat a b c = (∃ k : Fin m_hat → Fin m, IsStretchMap k ∧
      (∀ l, a_hat l = a (k l)) ∧ (∀ l, b_hat l = b (k l)) ∧ (∀ l, c_hat l = c (k l))) := by rfl
@[simp, grind =] theorem isStretchTriple_iff {α β γ : Type*} {m m_hat : ℕ}
    {a_hat : Fin m_hat → α} {b_hat : Fin m_hat → β} {c_hat : Fin m_hat → γ}
    {a : Fin m → α} {b : Fin m → β} {c : Fin m → γ} :
    IsStretchTriple a_hat b_hat c_hat a b c ↔ ∃ k : Fin m_hat → Fin m, IsStretchMap k ∧
      (∀ l, a_hat l = a (k l)) ∧ (∀ l, b_hat l = b (k l)) ∧ (∀ l, c_hat l = c (k l)) := by rfl

theorem IsStretch.refl {α : Type*} {m : ℕ} (a : Fin m → α) : IsStretch a a :=
  ⟨id, ⟨monotone_id, Function.surjective_id⟩, fun _ ↦ rfl⟩
theorem IsStretch.trans {α : Type*} {m₀ m₁ m₂ : ℕ} {a₂ : Fin m₂ → α} {a₁ : Fin m₁ → α}
    {a₀ : Fin m₀ → α} (h₂₁ : IsStretch a₂ a₁) (h₁₀ : IsStretch a₁ a₀) : IsStretch a₂ a₀ :=
  let ⟨k₁, hk₁, ha₂⟩ := h₂₁; let ⟨k₂, hk₂, ha₁⟩ := h₁₀
  ⟨k₂ ∘ k₁, hk₁.comp hk₂, fun l ↦ (ha₂ l).trans (ha₁ (k₁ l))⟩
theorem IsStretchPair.trans {α β : Type*} {m₀ m₁ m₂ : ℕ} {a₂ : Fin m₂ → α} {b₂ : Fin m₂ → β}
    {a₁ : Fin m₁ → α} {b₁ : Fin m₁ → β} {a₀ : Fin m₀ → α} {b₀ : Fin m₀ → β}
    (h₂₁ : IsStretchPair a₂ b₂ a₁ b₁) (h₁₀ : IsStretchPair a₁ b₁ a₀ b₀) :
    IsStretchPair a₂ b₂ a₀ b₀ :=
  let ⟨k₁, hk₁, ha₂, hb₂⟩ := h₂₁; let ⟨k₂, hk₂, ha₁, hb₁⟩ := h₁₀
  ⟨k₂ ∘ k₁, hk₁.comp hk₂, fun l ↦ (ha₂ l).trans (ha₁ (k₁ l)),
    fun l ↦ (hb₂ l).trans (hb₁ (k₁ l))⟩
theorem IsStretchPair.fst {α β : Type*} {m m_hat : ℕ} {a_hat : Fin m_hat → α}
    {b_hat : Fin m_hat → β} {a : Fin m → α} {b : Fin m → β}
    (h : IsStretchPair a_hat b_hat a b) : IsStretch a_hat a := let ⟨k, hk, ha, _⟩ := h; ⟨k, hk, ha⟩
theorem IsStretchPair.snd {α β : Type*} {m m_hat : ℕ} {a_hat : Fin m_hat → α}
    {b_hat : Fin m_hat → β} {a : Fin m → α} {b : Fin m → β}
    (h : IsStretchPair a_hat b_hat a b) : IsStretch b_hat b := let ⟨k, hk, _, hb⟩ := h; ⟨k, hk, hb⟩
theorem IsStretchTriple.fst {α β γ : Type*} {m m_hat : ℕ} {a_hat : Fin m_hat → α}
    {b_hat : Fin m_hat → β} {c_hat : Fin m_hat → γ} {a : Fin m → α} {b : Fin m → β}
    {c : Fin m → γ} (h : IsStretchTriple a_hat b_hat c_hat a b c) : IsStretch a_hat a :=
  let ⟨k, hk, ha, _, _⟩ := h; ⟨k, hk, ha⟩
theorem IsStretchTriple.pair_snd_thd {α β γ : Type*} {m m_hat : ℕ} {a_hat : Fin m_hat → α}
    {b_hat : Fin m_hat → β} {c_hat : Fin m_hat → γ} {a : Fin m → α} {b : Fin m → β}
    {c : Fin m → γ} (h : IsStretchTriple a_hat b_hat c_hat a b c) :
    IsStretchPair b_hat c_hat b c := let ⟨k, hk, _, hb, hc⟩ := h; ⟨k, hk, hb, hc⟩
theorem IsStretchTriple.pair_fst_thd {α β γ : Type*} {m m_hat : ℕ} {a_hat : Fin m_hat → α}
    {b_hat : Fin m_hat → β} {c_hat : Fin m_hat → γ} {a : Fin m → α} {b : Fin m → β}
    {c : Fin m → γ} (h : IsStretchTriple a_hat b_hat c_hat a b c) :
    IsStretchPair a_hat c_hat a c := let ⟨k, hk, ha, _, hc⟩ := h; ⟨k, hk, ha, hc⟩

/-- Stretching preserves the first entry $\mathbf{J}\hat{\mathbf{s}} = \mathbf{J}\mathbf{s}$. -/
theorem IsStretch.firstEntry_eq {α : Type*} {m m_hat : ℕ} {s_hat : Fin m_hat → Set α}
    {s : Fin m → Set α} (h : IsStretch s_hat s) : firstEntry s_hat = firstEntry s := by
  obtain ⟨k, hk, hs⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hm_hat : m_hat = 0 := Nat.eq_zero_of_not_pos fun hp ↦ Fin.elim0 (k ⟨0, hp⟩)
    subst hm_hat; rw [firstEntry_zero, firstEntry_zero]
  · rw [firstEntry_of_pos (hk.pos hm), firstEntry_of_pos hm, hs, hk.map_zero hm]

/-- Stretching preserves the last entry $\mathbf{S}\hat{\mathbf{s}} = \mathbf{S}\mathbf{s}$. -/
theorem IsStretch.lastEntry_eq {α : Type*} {m m_hat : ℕ} {s_hat : Fin m_hat → Set α}
    {s : Fin m → Set α} (h : IsStretch s_hat s) : lastEntry s_hat = lastEntry s := by
  obtain ⟨k, hk, hs⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hm_hat : m_hat = 0 := Nat.eq_zero_of_not_pos fun hp ↦ Fin.elim0 (k ⟨0, hp⟩)
    subst hm_hat; rw [lastEntry_zero, lastEntry_zero]
  · rw [lastEntry_of_pos (hk.pos hm), lastEntry_of_pos hm, hs, hk.map_last hm]

/-- Forward differences of a stretched set sequence dilate the original forward differences:
$\Delta_1 \hat{\mathbf{s}} \ssucc \Delta_1 \mathbf{s}$. -/
theorem IsStretch.seqDilates_forwardDiff {m m_hat : ℕ} {s_hat : Fin m_hat → Set Plane}
    {s : Fin m → Set Plane} (h : IsStretch s_hat s) :
    SeqDilates (forwardDiff s_hat) (forwardDiff s) := by
  obtain ⟨k, hk, hs⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hm_hat : m_hat = 0 := Nat.eq_zero_of_not_pos fun hp ↦ Fin.elim0 (k ⟨0, hp⟩)
    subst hm_hat; have : s_hat = s := funext fun i ↦ Fin.elim0 i; rw [this]; exact SeqDilates.refl _
  · classical
    have hm_hat : 0 < m_hat := hk.pos hm
    let S : Fin m → Finset (Fin m_hat) := fun j ↦ Finset.univ.filter fun l ↦ j ≤ k l
    have hne : ∀ j : Fin m, (S j).Nonempty := fun j ↦ let ⟨l, hl⟩ := hk.2 j
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl.ge⟩⟩
    let idx : Fin m → Fin m_hat := fun j ↦ (S j).min' (hne j)
    have hk_idx : ∀ j : Fin m, k (idx j) = j := fun j ↦ by
      obtain ⟨l, hl⟩ := hk.2 j
      have hge : j ≤ k (idx j) := (Finset.mem_filter.mp ((S j).min'_mem (hne j))).2
      have hle : idx j ≤ l := (S j).min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl.ge⟩)
      exact le_antisymm ((hk.1 hle).trans_eq hl) hge
    have hidx_zero : idx ⟨0, hm⟩ = ⟨0, hm_hat⟩ :=
      le_antisymm ((S ⟨0, hm⟩).min'_le ⟨0, hm_hat⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.zero_le _)⟩))
        (Fin.le_def.mpr (Nat.zero_le _))
    have hmono : StrictMono idx := fun a b hab ↦
      lt_of_not_ge fun hge ↦ absurd (hk_idx b ▸ hk_idx a ▸ hk.1 hge) (not_le.mpr hab)
    refine seqDilates_iff.mpr ⟨idx, hmono, fun j ↦ ?_, fun l hl ↦ ?_⟩
    · by_cases hj : 0 < j.val
      · have hl_pos : 0 < (idx j).val := by
          have := hmono (Fin.lt_def.mpr hj : (⟨0, hm⟩ : Fin m) < j); rwa [hidx_zero] at this
        set l' : Fin m_hat :=
          ⟨(idx j).val - 1, lt_trans (Nat.sub_lt hl_pos zero_lt_one) (idx j).isLt⟩
        have hl'_lt : k l' < j := not_le.mp fun hge ↦
          absurd ((S j).min'_le l' (Finset.mem_filter.mpr ⟨Finset.mem_univ l', hge⟩))
            (not_le.mpr (Fin.lt_def.mpr (Nat.sub_lt hl_pos zero_lt_one)))
        have hk_l' : k l' = ⟨j.val - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.isLt⟩ := by
          have hst := hk.step_eq_or_succ (idx j) hl_pos
          change k (idx j) = k l' ∨ (k (idx j)).val = (k l').val + 1 at hst
          rcases hst with heq | hsucc
          · rw [hk_idx j] at heq; exact absurd heq.symm hl'_lt.ne
          · rw [hk_idx j] at hsucc; exact Fin.ext (by dsimp only; omega)
        rw [forwardDiff_of_pos s_hat hl_pos, forwardDiff_of_pos s hj, hs (idx j), hs l',
          hk_idx j, hk_l']
      · rw [(Fin.ext (by dsimp only; omega) : j = ⟨0, hm⟩), hidx_zero, forwardDiff_zero hm_hat,
          forwardDiff_zero hm]
    · by_cases hl0 : 0 < l.val
      · let j : Fin m := k l
        have hidx_lt : idx j < l := lt_of_le_of_ne
          ((S j).min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_rfl⟩))
          fun heq ↦ hl ⟨j, heq⟩
        let l' : Fin m_hat := ⟨l.val - 1, lt_trans (Nat.sub_lt hl0 zero_lt_one) l.isLt⟩
        have hkl'_ge : k l ≤ k l' := by
          have h2 : k (idx j) ≤ k l' :=
            hk.1 (Fin.le_def.mpr (by dsimp only [l']; have := Fin.lt_def.mp hidx_lt; omega))
          rwa [hk_idx j] at h2
        rw [forwardDiff_of_pos s_hat hl0, hs l, hs l',
          le_antisymm (hk.1 (Fin.le_def.mpr (Nat.sub_le l.val 1))) hkl'_ge, Set.sdiff_self]
      · exact False.elim (hl ⟨⟨0, hm⟩, hidx_zero.trans (Fin.ext (by dsimp only; omega))⟩)

/-- Backward differences of a stretched set sequence dilate the original backward differences:
$\Delta_{-1} \hat{\mathbf{s}} \ssucc \Delta_{-1} \mathbf{s}$. -/
theorem IsStretch.seqDilates_backwardDiff {m m_hat : ℕ} {s_hat : Fin m_hat → Set Plane}
    {s : Fin m → Set Plane} (h : IsStretch s_hat s) :
    SeqDilates (backwardDiff s_hat) (backwardDiff s) := by
  obtain ⟨k, hk, hs⟩ := h
  have hrev : IsStretch (seqRev s_hat) (seqRev s) :=
    ⟨fun l ↦ (k l.rev).rev, ⟨fun _ _ hab ↦ Fin.rev_le_rev.mpr (hk.1 (Fin.rev_le_rev.mpr hab)),
      fun j ↦ let ⟨l, hl⟩ := hk.2 j.rev; ⟨l.rev, by simp [hl]⟩⟩, fun l ↦ by simp [hs l.rev]⟩
  obtain ⟨idx, hmono, heq, hemp⟩ := seqDilates_iff.mp hrev.seqDilates_forwardDiff
  refine seqDilates_iff.mpr ⟨fun j ↦ (idx j.rev).rev,
    fun _ _ hab ↦ Fin.rev_lt_rev.mpr (hmono (Fin.rev_lt_rev.mpr hab)),
    fun j ↦ by
      have hj := heq j.rev; rw [forwardDiff_seqRev, forwardDiff_seqRev] at hj
      simpa only [seqRev_apply, Fin.rev_rev] using hj,
    fun l hl ↦ by
      have hl' := hemp l.rev fun ⟨j, hj⟩ ↦ hl ⟨j.rev, by simp [hj]⟩
      rw [forwardDiff_seqRev] at hl'; simpa only [seqRev_apply, Fin.rev_rev] using hl'⟩

/-- Stretching preserves nets in $\mathcal{N}_m^u$ when $u \in \mathcal{F}_{\beta'}$ and
$\gamma' \ge 0$. -/
theorem IsStretch.isNet {T : Set Plane} {β' γ' : ℝ} (hγ' : 0 ≤ γ') {m m_hat : ℕ} {u : Set Plane}
    (hu : u ∈ rhoConvexFamily T β') {s_hat : Fin m_hat → Set Plane} {s : Fin m → Set Plane}
    (hstr : IsStretch s_hat s) (hs : IsNet T β' γ' m u s) : IsNet T β' γ' m_hat u s_hat := by
  have hs_fam := mem_rhoConvexFamily_of_isNet hu hs
  obtain ⟨hm, hmono, hlast, hstep⟩ := isNet_iff.mp hs; obtain ⟨k, hk, heq⟩ := hstr
  refine isNet_iff.mpr ⟨hk.pos hm, fun i j hij ↦ by rw [heq i, heq j]; exact hmono _ _ (hk.1 hij),
    by rw [heq, hk.map_last hm, hlast], fun l hl ↦ ?_⟩
  set l' : Fin m_hat := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
  rw [heq l, heq l']; have hst := hk.step_eq_or_succ l hl
  change k l = k l' ∨ (k l).val = (k l').val + 1 at hst
  rcases hst with hsame | hsucc
  · rw [hsame, Set.sdiff_self]; exact pair_empty_mem_soulFamilyRhoSigma hγ' (hs_fam (k l'))
  · have hk_pos : 0 < (k l).val := by omega
    rw [(Fin.ext (by dsimp only; omega) :
      k l' = ⟨(k l).val - 1, lt_trans (Nat.sub_lt hk_pos zero_lt_one) (k l).isLt⟩)]
    exact hstep (k l) hk_pos

/-- Stretching preserves anti-nets in $\mathcal{A}_m^u$ when $u \in \mathcal{F}_{\beta'}$ and
$\gamma' \ge 0$. -/
theorem IsStretch.isAntiNet {T : Set Plane} {β' γ' : ℝ} (hγ' : 0 ≤ γ') {m m_hat : ℕ}
    {u : Set Plane} (hu : u ∈ rhoConvexFamily T β') {s_hat : Fin m_hat → Set Plane}
    {s : Fin m → Set Plane} (hstr : IsStretch s_hat s) (hs : IsAntiNet T β' γ' m u s) :
    IsAntiNet T β' γ' m_hat u s_hat := by
  have hs_fam := mem_rhoConvexFamily_of_isAntiNet hu hs
  obtain ⟨hm, hanti, hfirst, hstep⟩ := isAntiNet_iff.mp hs; obtain ⟨k, hk, heq⟩ := hstr
  refine isAntiNet_iff.mpr ⟨hk.pos hm,
    fun i j hij ↦ by rw [heq i, heq j]; exact hanti _ _ (hk.1 hij),
    by rw [heq, hk.map_zero hm, hfirst], fun l hl ↦ ?_⟩
  set l'' : Fin m_hat := ⟨l.val + 1, hl⟩
  have hstep_k := hk.step_eq_or_succ l'' (Nat.succ_pos l.val)
  rw [(Fin.ext (Nat.add_sub_cancel l.val 1) : (⟨l''.val - 1, _⟩ : Fin m_hat) = l)] at hstep_k
  rw [heq l, heq l'']
  rcases hstep_k with hsame | hsucc
  · rw [hsame, Set.sdiff_self]; exact pair_empty_mem_soulFamilyRhoSigma hγ' (hs_fam (k l))
  · have hk_lt : (k l).val + 1 < m := hsucc ▸ (k l'').isLt
    rw [(Fin.ext hsucc : k l'' = ⟨(k l).val + 1, hk_lt⟩)]; exact hstep (k l) hk_lt

/-- Stretching preserves stations in $\mathcal{S}_m^{t_1}$ when $\beta' > 0$ and $\gamma' \ge 0$. -/
theorem IsStretch.isStation {T : Set Plane} {β' γ' : ℝ} (hβ' : 0 < β') (hγ' : 0 ≤ γ')
    {m m_hat : ℕ} {t₁ : Set Plane} {s_hat : Fin m_hat → Set Plane} {s : Fin m → Set Plane}
    (hstr : IsStretch s_hat s) (hs : IsStation T β' γ' m t₁ s) :
    IsStation T β' γ' m_hat t₁ s_hat := by
  obtain ⟨hm, hs0, hsm, hmono, hnet⟩ := isStation_iff.mp hs; obtain ⟨k, hk, heq⟩ := hstr
  refine isStation_iff.mpr ⟨hk.pos hm, by rw [heq, hk.map_zero hm, hs0],
    by rw [heq, hk.map_last hm, hsm],
    fun i j hij ↦ by rw [heq i, heq j]; exact hmono _ _ (hk.1 hij), fun t ht ↦ ?_⟩
  have ht_fam :=
    (mem_soulFamilyRho_iff.mp (soulFamilyRho_mono (half_pos hβ') (half_le_self hβ'.le) ht)).2.1
  exact IsStretch.isNet hγ' ht_fam ⟨k, hk, fun l ↦ congrArg ((t \ t₁) ∪ ·) (heq l)⟩ (hnet t ht)

/-- Stretching preserves skeletons in $\mathcal{R}_m$ when $\gamma \ge 0$. -/
theorem IsStretch.isSkeleton {γ : ℝ} (hγ : 0 ≤ γ) {m m_hat : ℕ} {χ_hat : Fin m_hat → ℝ}
    {χ : Fin m → ℝ} (hstr : IsStretch χ_hat χ) (hχ : IsSkeleton γ χ) : IsSkeleton γ χ_hat := by
  obtain ⟨hχ_pos, hχ_step⟩ := isSkeleton_iff.mp hχ
  obtain ⟨k, hk, heq⟩ := hstr; refine isSkeleton_iff.mpr ⟨hk.pos hχ_pos, fun l hl ↦ ?_⟩
  set l' : Fin m_hat := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
  rw [heq l, heq l']; have hst := hk.step_eq_or_succ l hl
  change k l = k l' ∨ (k l).val = (k l').val + 1 at hst
  rcases hst with hsame | hsucc
  · rw [hsame, sub_self]; exact ⟨le_rfl, hγ⟩
  · have hk_pos : 0 < (k l).val := by omega
    rw [(Fin.ext (by dsimp only; omega) :
      k l' = ⟨(k l).val - 1, lt_trans (Nat.sub_lt hk_pos zero_lt_one) (k l).isLt⟩)]
    exact hχ_step (k l) hk_pos

/-- Stretching preserves skeletons for $t$ ($\mathcal{R}_m^t$) when $\gamma \ge 0$. -/
theorem IsStretch.isSkeletonFor {γ : ℝ} (hγ : 0 ≤ γ) {t : Set Plane} {m m_hat : ℕ}
    {χ_hat : Fin m_hat → ℝ} {χ : Fin m → ℝ} (hstr : IsStretch χ_hat χ)
    (hχ : IsSkeletonFor γ t χ) : IsSkeletonFor γ t χ_hat := by
  obtain ⟨hm, hskel, hproj⟩ := isSkeletonFor_iff.mp hχ; obtain ⟨k, hk, heq⟩ := hstr
  refine isSkeletonFor_iff.mpr ⟨hk.pos hm, IsStretch.isSkeleton hγ ⟨k, hk, heq⟩ hskel, ?_⟩
  rw [heq, heq, hk.map_zero hm, hk.map_last hm, hproj]

/-- Simultaneous stretching preserves $\boldsymbol{\chi} \prec_{i,j}^u \mathbf{s}$. -/
theorem IsStretchPair.skelPrec {γ : ℝ} {i j : ℤ} {u : Set Plane} {m m_hat : ℕ}
    {s_hat : Fin m_hat → Set Plane} {χ_hat : Fin m_hat → ℝ}
    {s : Fin m → Set Plane} {χ : Fin m → ℝ}
    (hstr : IsStretchPair s_hat χ_hat s χ) (hp : SkelPrec γ i j u χ s) :
    SkelPrec γ i j u χ_hat s_hat :=
  let ⟨k, _, hs, hχ⟩ := hstr
  skelPrec_iff.mpr fun l ↦ hs l ▸ hχ l ▸ skelPrec_iff.mp hp (k l)

/-- Simultaneous stretching preserves $\mathbf{s} \succ_{i,j}^u \boldsymbol{\chi}$. -/
theorem IsStretchPair.antiSkelSucc {γ : ℝ} {i j : ℤ} {u : Set Plane} {m m_hat : ℕ}
    {s_hat : Fin m_hat → Set Plane} {χ_hat : Fin m_hat → ℝ}
    {s : Fin m → Set Plane} {χ : Fin m → ℝ}
    (hstr : IsStretchPair s_hat χ_hat s χ) (hp : AntiSkelSucc γ i j u s χ) :
    AntiSkelSucc γ i j u s_hat χ_hat :=
  let ⟨k, _, hs, hχ⟩ := hstr
  antiSkelSucc_iff.mpr fun l ↦ hs l ▸ hχ l ▸ antiSkelSucc_iff.mp hp (k l)

/-- Perturbing $\boldsymbol{\chi}$ to $\boldsymbol{\psi}$ within supremum norm $\gamma$ weakens
$\boldsymbol{\chi} \prec_{3,5}^u \mathbf{s}$ to $\boldsymbol{\psi} \prec_{2,6}^u \mathbf{s}$. -/
theorem skelPrec_two_six_of_three_five_of_norm_sub_le {γ : ℝ} {u : Set Plane} {m : ℕ}
    {χ ψ : Fin m → ℝ} {s : Fin m → Set Plane}
    (hprec : SkelPrec γ 3 5 u χ s) (hnorm : ‖χ - ψ‖ ≤ γ) : SkelPrec γ 2 6 u ψ s := by
  rw [skelPrec_iff] at hprec ⊢
  intro l
  have hpt := abs_le.mp ((Real.norm_eq_abs (χ l - ψ l)).symm.trans_le
    ((norm_le_pi_norm (χ - ψ) l).trans hnorm))
  refine ⟨fun p ⟨hpu, hp0⟩ ↦ (hprec l).1 ⟨hpu, ?_⟩, fun p hps ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hp0 ⊢; push_cast at hp0 ⊢; linarith [hpt.1, hpt.2]
  · have hp0 := (hprec l).2 hps
    simp only [Set.mem_ofPred_eq] at hp0 ⊢; push_cast at hp0 ⊢; linarith [hpt.1, hpt.2]

private theorem exists_skeleton_stretchMaps_of_sum {γ : ℝ} :
    ∀ (total m n : ℕ), m + n = total → ∀ (χ : Fin m → ℝ) (ψ : Fin n → ℝ)
      (hχ : IsSkeleton γ χ) (hψ : IsSkeleton γ ψ),
      |χ ⟨0, hχ.pos⟩ - ψ ⟨0, hψ.pos⟩| ≤ γ →
      |χ ⟨m - 1, Nat.sub_lt hχ.pos zero_lt_one⟩ -
        ψ ⟨n - 1, Nat.sub_lt hψ.pos zero_lt_one⟩| ≤ γ →
      ∃ (k₁ : Fin (m + n) → Fin m) (k₂ : Fin (m + n) → Fin n),
        IsStretchMap k₁ ∧ IsStretchMap k₂ ∧ ∀ l : Fin (m + n), |χ (k₁ l) - ψ (k₂ l)| ≤ γ := by
  intro total; induction total using Nat.strong_induction_on with
  | ind total ih =>
    intro m n hsum χ ψ hχ hψ hfirst hlast
    have hwlog : ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (_ : a + b = total)
        (u : Fin a → ℝ) (v : Fin b → ℝ), IsSkeleton γ u → IsSkeleton γ v →
        |u ⟨0, ha⟩ - v ⟨0, hb⟩| ≤ γ →
        |u ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ - v ⟨b - 1, Nat.sub_lt hb zero_lt_one⟩| ≤ γ →
        v ⟨b - 1, Nat.sub_lt hb zero_lt_one⟩ ≤ u ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ →
        ∃ (f₁ : Fin (a + b) → Fin a) (f₂ : Fin (a + b) → Fin b),
          IsStretchMap f₁ ∧ IsStretchMap f₂ ∧ ∀ l, |u (f₁ l) - v (f₂ l)| ≤ γ := by
      intro a b ha hb hab_sum u v hu hv h0 h1 hv_le_u
      by_cases ha1 : a = 1
      · subst ha1
        let f₁ : Fin (1 + b) → Fin 1 := fun _ ↦ ⟨0, zero_lt_one⟩
        let f₂ : Fin (1 + b) → Fin b := fun l ↦ ⟨min l.val (b - 1), by omega⟩
        refine ⟨f₁, f₂, ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨⟨0, by omega⟩, Subsingleton.elim _ _⟩⟩,
          ⟨fun _ _ hxy ↦ Fin.le_def.mpr (min_le_min_right (b - 1) (Fin.le_def.mp hxy)),
            fun j ↦ ⟨⟨j.val, by have := j.isLt; omega⟩,
              Fin.ext (by dsimp only [f₂]; have := j.isLt; omega)⟩⟩,
          fun l ↦ ?_⟩
        have hv_lo : v ⟨0, hb⟩ ≤ v (f₂ l) := hv.monotone (Fin.le_def.mpr (Nat.zero_le (f₂ l).val))
        have hv_hi : v (f₂ l) ≤ v ⟨b - 1, Nat.sub_lt hb zero_lt_one⟩ :=
          hv.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt (f₂ l).isLt))
        have hu0 : u ⟨1 - 1, Nat.sub_lt ha zero_lt_one⟩ = u ⟨0, ha⟩ := congrArg u (Fin.ext rfl)
        change |u ⟨0, ha⟩ - v (f₂ l)| ≤ γ; rw [abs_le]
        exact ⟨by linarith [(abs_le.mp h0).1, (abs_le.mp h0).2, hv_le_u, hu0],
          by linarith [(abs_le.mp h0).2]⟩
      · have ha' : 0 < a - 1 := by omega
        let u' : Fin (a - 1) → ℝ := fun i ↦ u ⟨i.val, by omega⟩
        have hu_step := (isSkeleton_iff.mp hu).2
        have hstep := hu_step ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ (by dsimp only; omega)
        have hlast' : |u' ⟨(a - 1) - 1, Nat.sub_lt ha' zero_lt_one⟩ -
            v ⟨b - 1, Nat.sub_lt hb zero_lt_one⟩| ≤ γ := by
          change |u ⟨(a - 1) - 1, _⟩ - v _| ≤ γ; rw [abs_le]
          exact ⟨by linarith [hstep.2], by linarith [hstep.1, (abs_le.mp h1).2]⟩
        obtain ⟨g₁, g₂, hg₁, hg₂, hbound⟩ := ih ((a - 1) + b) (by omega) (a - 1) b rfl u' v
          (isSkeleton_iff.mpr ⟨ha', fun l hl ↦ hu_step ⟨l.val, by omega⟩ hl⟩) hv h0 hlast'
        let f₁ : Fin (a + b) → Fin a := fun l ↦
          if hl : l.val < (a - 1) + b then ⟨(g₁ ⟨l.val, hl⟩).val, by omega⟩
          else ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩
        let f₂ : Fin (a + b) → Fin b := fun l ↦
          if hl : l.val < (a - 1) + b then g₂ ⟨l.val, hl⟩ else ⟨b - 1, Nat.sub_lt hb zero_lt_one⟩
        refine ⟨f₁, f₂, ⟨fun x y hxy ↦ ?_, fun j ↦ ?_⟩, ⟨fun x y hxy ↦ ?_, fun j ↦ ?_⟩, fun l ↦ ?_⟩
        · dsimp only [f₁]; split_ifs with hx hy hy
          · exact Fin.le_def.mpr (Fin.le_def.mp (hg₁.1 (Fin.le_def.mpr (Fin.le_def.mp hxy))))
          · exact Fin.le_def.mpr (by dsimp only; have := (g₁ ⟨x.val, hx⟩).isLt; omega)
          · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hxy) hy) hx
          · exact le_rfl
        · by_cases hj : j.val < a - 1
          · obtain ⟨i, hi⟩ := hg₁.2 ⟨j.val, hj⟩
            refine ⟨⟨i.val, by have := i.isLt; omega⟩, Fin.ext ?_⟩
            dsimp only [f₁]; split_ifs with hlt
            · exact congrArg (@Fin.val (a - 1)) hi
            · exact absurd i.isLt hlt
          · refine ⟨⟨(a - 1) + b, by omega⟩, Fin.ext ?_⟩
            dsimp only [f₁]; split_ifs with hlt
            · omega
            · dsimp only; have := j.isLt; omega
        · dsimp only [f₂]; split_ifs with hx hy hy
          · exact hg₂.1 (Fin.le_def.mpr (Fin.le_def.mp hxy))
          · exact Fin.le_def.mpr (Nat.le_sub_one_of_lt (g₂ ⟨x.val, hx⟩).isLt)
          · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hxy) hy) hx
          · exact le_rfl
        · obtain ⟨i, hi⟩ := hg₂.2 j
          exact ⟨⟨i.val, by omega⟩, by simp only [f₂, i.isLt, dite_true]; exact hi⟩
        · dsimp only [f₁, f₂]; split_ifs with hl
          · exact hbound ⟨l.val, hl⟩
          · exact h1
    rcases le_total (ψ ⟨n - 1, Nat.sub_lt hψ.pos zero_lt_one⟩)
        (χ ⟨m - 1, Nat.sub_lt hχ.pos zero_lt_one⟩) with hle | hge
    · exact hwlog hχ.pos hψ.pos hsum χ ψ hχ hψ hfirst hlast hle
    · obtain ⟨f₂, f₁, hf₂, hf₁, hbound⟩ := hwlog hψ.pos hχ.pos (Nat.add_comm n m ▸ hsum) ψ χ hψ hχ
        (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) hge
      let c : Fin (m + n) → Fin (n + m) := Fin.cast (Nat.add_comm m n)
      have hc : IsStretchMap c :=
        ⟨fun _ _ h ↦ h, fun j ↦ ⟨Fin.cast (Nat.add_comm n m) j, by simp [c]⟩⟩
      exact ⟨f₁ ∘ c, f₂ ∘ c, hc.comp hf₁, hc.comp hf₂,
        fun l ↦ abs_sub_comm (ψ (f₂ (c l))) (χ (f₁ (c l))) ▸ hbound (c l)⟩

/-- Any two skeletons $\boldsymbol{\chi} \in \mathcal{R}_m$ and $\boldsymbol{\psi} \in
\mathcal{R}_n$ whose initial and terminal entries each differ by at most $\gamma$ admit stretches
of length $m + n$ within supremum distance $\gamma$. -/
theorem exists_skeleton_stretches_sup_le {γ : ℝ} {m n : ℕ} {χ : Fin m → ℝ} {ψ : Fin n → ℝ}
    (hχ : IsSkeleton γ χ) (hψ : IsSkeleton γ ψ)
    (hfirst : |χ ⟨0, hχ.pos⟩ - ψ ⟨0, hψ.pos⟩| ≤ γ)
    (hlast : |χ ⟨m - 1, Nat.sub_lt hχ.pos zero_lt_one⟩ -
      ψ ⟨n - 1, Nat.sub_lt hψ.pos zero_lt_one⟩| ≤ γ) :
    ∃ χ_hat ψ_hat : Fin (m + n) → ℝ,
      IsStretch χ_hat χ ∧ IsStretch ψ_hat ψ ∧ ‖χ_hat - ψ_hat‖ ≤ γ := by
  have hγ : 0 ≤ γ := (abs_nonneg _).trans hfirst
  obtain ⟨k₁, k₂, hk₁, hk₂, hbound⟩ :=
    exists_skeleton_stretchMaps_of_sum (m + n) m n rfl χ ψ hχ hψ hfirst hlast
  refine ⟨fun l ↦ χ (k₁ l), fun l ↦ ψ (k₂ l), ⟨k₁, hk₁, fun _ ↦ rfl⟩, ⟨k₂, hk₂, fun _ ↦ rfl⟩,
    (pi_norm_le_iff_of_nonneg hγ).mpr fun l ↦ ?_⟩
  rw [Pi.sub_apply, Real.norm_eq_abs]; exact hbound l

/-! ### 2. Synchronization of nets, anti-nets, and stations; gluing; erratum counterexample -/

private theorem exists_sdiff_coord_zero_dist_le {t t₁ : Set Plane} (hsoul : IsSoul (t, t₁))
    {p : Plane} (hp : p ∈ t) : ∃ z ∈ t \ t₁, |p 0 - z 0| ≤ Metric.diam t₁ := by
  rcases isSoul_iff.mp hsoul with ⟨ht₁_sub, ht_body, htt₁_body⟩
  by_cases hp' : p ∈ t \ t₁
  · exact ⟨p, hp', by simp [Metric.diam_nonneg]⟩
  · have hpt₁ : p ∈ t₁ := by_contra fun h ↦ hp' ⟨hp, h⟩
    obtain ⟨q, hq⟩ := nonempty_of_mem_compactConvexBodies htt₁_body
    let f : ℝ → Plane := fun u ↦ (1 - u) • p + u • q
    have hf_cont : Continuous f := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    let I : Set ℝ := Set.Icc 0 1 ∩ f ⁻¹' (t \ t₁)
    have hI_cl : IsClosed I :=
      isClosed_Icc.inter ((isClosed_of_mem_compactConvexBodies htt₁_body).preimage hf_cont)
    have hI_bdd : BddBelow I := ⟨0, fun _ hu ↦ hu.1.1⟩
    let u₀ : ℝ := sInf I
    have hu₀ : u₀ ∈ I := hI_cl.csInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [f] using hq⟩ hI_bdd
    have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1.1 fun h0 ↦ hp' (by simpa [f, ← h0] using hu₀.2)
    have hdist : dist p (f u₀) ≤ Metric.diam t₁ := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hf_cont u₀
        (dist p (f u₀) - Metric.diam t₁) (sub_pos.mpr hgt)
      let u : ℝ := max 0 (u₀ - δ / 2)
      have hu_lt : u < u₀ := max_lt hu₀_pos (by linarith)
      have hu_le1 : u ≤ 1 := hu_lt.le.trans hu₀.1.2
      have hfu_t : f u ∈ t := convex_of_mem_compactConvexBodies ht_body hp hq.1
        (sub_nonneg.mpr hu_le1) (le_max_left _ _) (sub_add_cancel 1 u)
      have hfu_t₁ : f u ∈ t₁ := by_contra fun h ↦
        (not_le.mpr hu_lt) (csInf_le hI_bdd ⟨⟨le_max_left _ _, hu_le1⟩, ⟨hfu_t, h⟩⟩)
      have hpw : dist p (f u) ≤ Metric.diam t₁ := Metric.dist_le_diam_of_mem
        ((isBounded_of_mem_compactConvexBodies ht_body).subset ht₁_sub) hpt₁ hfu_t₁
      have hwf := hball u (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (u₀ - δ / 2)], by linarith⟩)
      linarith [dist_triangle p (f u) (f u₀)]
    refine ⟨f u₀, hu₀.2, ?_⟩
    exact (by simpa [PiLp.sub_apply] using abs_coord_zero_le_norm (p - f u₀) :
      |p 0 - f u₀ 0| ≤ ‖p - f u₀‖).trans (dist_eq_norm p (f u₀) ▸ hdist)

/-- Given a soul $(t, t_1)$ with $d(t_1) \le \gamma$, skeletons for $t \setminus t_1$ and $t$ of
length $n_1$, and $\boldsymbol{\chi}^+ \prec_{3,5}^{t \setminus t_1} \mathbf{s}^+$, there exist
stretches of length $2 n_1$ satisfying $\hat{\boldsymbol{\chi}}^- \prec_{2,6}^{t \setminus t_1}
\hat{\mathbf{s}}^+$. -/
theorem exists_pair_and_net_stretches {γ : ℝ} {t t₁ : Set Plane} (hsoul : IsSoul (t, t₁))
    (hdiam : Metric.diam t₁ ≤ γ) {n₁ : ℕ} (s_plus s_minus : Fin n₁ → Set Plane)
    {χ_plus χ_minus : Fin n₁ → ℝ}
    (hχ_plus : IsSkeletonFor γ (t \ t₁) χ_plus) (hχ_minus : IsSkeletonFor γ t χ_minus)
    (hprec : SkelPrec γ 3 5 (t \ t₁) χ_plus s_plus) :
    ∃ (s_minus_hat : Fin (2 * n₁) → Set Plane) (χ_minus_hat : Fin (2 * n₁) → ℝ)
      (s_plus_hat : Fin (2 * n₁) → Set Plane),
      IsStretchPair s_minus_hat χ_minus_hat s_minus χ_minus ∧
      IsStretch s_plus_hat s_plus ∧
      SkelPrec γ 2 6 (t \ t₁) χ_minus_hat s_plus_hat := by
  obtain ⟨hn₁, hskel_plus, hproj_plus⟩ := isSkeletonFor_iff.mp hχ_plus
  obtain ⟨_, hskel_minus, hproj_minus⟩ := isSkeletonFor_iff.mp hχ_minus
  let i0 : Fin n₁ := ⟨0, hn₁⟩; let iL : Fin n₁ := ⟨n₁ - 1, Nat.sub_lt hn₁ zero_lt_one⟩
  have hsub_proj : Set.Icc (χ_plus i0) (χ_plus iL) ⊆ Set.Icc (χ_minus i0) (χ_minus iL) := by
    rw [← hproj_plus, ← hproj_minus, projX_def, projX_def]; exact Set.image_mono Set.sdiff_subset
  obtain ⟨q₀, hq₀⟩ := nonempty_of_mem_compactConvexBodies (isSoul_iff.mp hsoul).2.2
  have hle_plus : χ_plus i0 ≤ χ_plus iL :=
    let hq := hproj_plus ▸ mem_projX_iff.mpr ⟨q₀, hq₀, rfl⟩; hq.1.trans hq.2
  have ha_le : χ_minus i0 ≤ χ_plus i0 := (hsub_proj ⟨le_rfl, hle_plus⟩).1
  have hb_le : χ_plus iL ≤ χ_minus iL := (hsub_proj ⟨hle_plus, le_rfl⟩).2
  have hle_minus : χ_minus i0 ≤ χ_minus iL := ha_le.trans (hle_plus.trans hb_le)
  have hγ : 0 ≤ γ := Metric.diam_nonneg.trans hdiam
  have hfirst : |χ_plus i0 - χ_minus i0| ≤ γ := by
    obtain ⟨p, hpt, hp0⟩ := mem_projX_iff.mp
      (hproj_minus.symm ▸ ⟨le_rfl, hle_minus⟩ : χ_minus i0 ∈ projX t)
    obtain ⟨z, hz, hdist⟩ := exists_sdiff_coord_zero_dist_le hsoul hpt
    have hz_lo : χ_plus i0 ≤ z 0 := (hproj_plus ▸ mem_projX_iff.mpr ⟨z, hz, rfl⟩).1
    rw [abs_le]; exact ⟨by linarith, by linarith [(abs_le.mp (hdist.trans hdiam)).1]⟩
  have hlast : |χ_plus iL - χ_minus iL| ≤ γ := by
    obtain ⟨p, hpt, hp0⟩ := mem_projX_iff.mp
      (hproj_minus.symm ▸ ⟨hle_minus, le_rfl⟩ : χ_minus iL ∈ projX t)
    obtain ⟨z, hz, hdist⟩ := exists_sdiff_coord_zero_dist_le hsoul hpt
    have hz_hi : z 0 ≤ χ_plus iL := (hproj_plus ▸ mem_projX_iff.mpr ⟨z, hz, rfl⟩).2
    rw [abs_le]; exact ⟨by linarith [(abs_le.mp (hdist.trans hdiam)).2], by linarith⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, hbound⟩ := exists_skeleton_stretchMaps_of_sum (n₁ + n₁) n₁ n₁ rfl
    χ_plus χ_minus hskel_plus hskel_minus hfirst hlast
  let c : Fin (2 * n₁) → Fin (n₁ + n₁) := Fin.cast (two_mul n₁)
  have hc : IsStretchMap c :=
    ⟨fun _ _ h ↦ h, fun j ↦ ⟨Fin.cast (two_mul n₁).symm j, by simp [c]⟩⟩
  let k₁' := k₁ ∘ c; let k₂' := k₂ ∘ c
  have hprec_hat : SkelPrec γ 3 5 (t \ t₁) (fun l ↦ χ_plus (k₁' l)) (fun l ↦ s_plus (k₁' l)) :=
    IsStretchPair.skelPrec ⟨k₁', hc.comp hk₁, fun _ ↦ rfl, fun _ ↦ rfl⟩ hprec
  have hnorm : ‖(fun l ↦ χ_plus (k₁' l)) - (fun l ↦ χ_minus (k₂' l))‖ ≤ γ :=
    (pi_norm_le_iff_of_nonneg hγ).mpr fun l ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs]; exact hbound (c l)
  exact ⟨fun l ↦ s_minus (k₂' l), fun l ↦ χ_minus (k₂' l), fun l ↦ s_plus (k₁' l),
    ⟨k₂', hc.comp hk₂, fun _ ↦ rfl, fun _ ↦ rfl⟩, ⟨k₁', hc.comp hk₁, fun _ ↦ rfl⟩,
    skelPrec_two_six_of_three_five_of_norm_sub_le hprec_hat hnorm⟩

/-- Inserting a station $\mathbf{s}^\ast \in \mathcal{S}_{n^\ast}^{t_1}$ at the minimal index
$l_0$ where $t_1 \subseteq \{x \le \chi^-(l) + \gamma\}$ yields simultaneous stretches of length
$m + n^\ast$ with orthogonal forward differences and
$\doublehat{\boldsymbol{\chi}}^- \prec_{-1,1}^{t_1} \hat{\mathbf{s}}^\ast$. -/
theorem exists_triple_and_station_stretches {T : Set Plane} {β' γ γ' : ℝ} (hγ : 0 < γ)
    {t t₁ : Set Plane} (hsoul : IsSoul (t, t₁)) (hdiam : Metric.diam t₁ ≤ γ)
    {m n_star : ℕ} (s_plus s_minus : Fin m → Set Plane) {χ_minus : Fin m → ℝ}
    {s_star : Fin n_star → Set Plane}
    (hχ : IsSkeletonFor γ t χ_minus) (hstar : IsStation T β' γ' n_star t₁ s_star) :
    ∃ (s_plus_dhat s_minus_dhat : Fin (m + n_star) → Set Plane)
      (χ_minus_dhat : Fin (m + n_star) → ℝ) (s_star_hat : Fin (m + n_star) → Set Plane),
      IsStretchTriple s_plus_dhat s_minus_dhat χ_minus_dhat s_plus s_minus χ_minus ∧
      IsStretch s_star_hat s_star ∧
      SeqOrthogonal (forwardDiff s_plus_dhat) (forwardDiff s_star_hat) ∧
      SkelPrec γ (-1) 1 t₁ χ_minus_dhat s_star_hat := by
  classical
  rcases isSoul_iff.mp hsoul with ⟨ht₁_sub, ht_body, _⟩
  obtain ⟨hm, hskel, hproj⟩ := isSkeletonFor_iff.mp hχ
  obtain ⟨hn_star, hs_zero, hs_last, hs_mono, _⟩ := isStation_iff.mp hstar
  have hs_sub : ∀ j : Fin n_star, s_star j ⊆ t₁ := fun j ↦
    hs_last ▸ hs_mono j ⟨n_star - 1, Nat.sub_lt hn_star zero_lt_one⟩
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
  let S : Finset (Fin m) := Finset.univ.filter fun l ↦ t₁ ⊆ { p : Plane | p 0 ≤ χ_minus l + γ }
  have hlast_S : ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp ↦ by
      have hp_hi := (hproj ▸ mem_projX_iff.mpr ⟨p, ht₁_sub hp, rfl⟩).2
      simp only [Set.mem_ofPred_eq]; linarith⟩
  let l₀ : Fin m := S.min' ⟨_, hlast_S⟩
  have hl₀_hi : ∀ p ∈ t₁, p 0 ≤ χ_minus l₀ + γ :=
    (Finset.mem_filter.mp (S.min'_mem ⟨_, hlast_S⟩)).2
  have hl₀_lo : ∀ p ∈ t₁, χ_minus l₀ - γ < p 0 := fun p hp ↦ by
    by_cases h0 : l₀.val = 0
    · have hp_lo := (hproj ▸ mem_projX_iff.mpr ⟨p, ht₁_sub hp, rfl⟩).1
      rw [(Fin.ext h0 : l₀ = ⟨0, hm⟩)]; linarith
    · have hl₀_pos : 0 < l₀.val := Nat.pos_of_ne_zero h0
      let l' : Fin m := ⟨l₀.val - 1, lt_trans (Nat.sub_lt hl₀_pos zero_lt_one) l₀.isLt⟩
      obtain ⟨q, hq, hq_gt⟩ := Set.not_subset.mp fun hsub ↦
        absurd (S.min'_le l' (Finset.mem_filter.mpr ⟨Finset.mem_univ l', hsub⟩))
          (not_le.mpr (Fin.lt_def.mpr (Nat.sub_lt hl₀_pos zero_lt_one)))
      simp only [Set.mem_ofPred_eq, not_le] at hq_gt
      have hqp : q 0 - p 0 ≤ γ :=
        (by simpa [PiLp.sub_apply] using (le_abs_self _).trans (abs_coord_zero_le_norm (q - p)) :
          q 0 - p 0 ≤ ‖q - p‖).trans (dist_eq_norm q p ▸ (Metric.dist_le_diam_of_mem
            ((isBounded_of_mem_compactConvexBodies ht_body).subset ht₁_sub) hq hp).trans hdiam)
      linarith [((isSkeleton_iff.mp hskel).2 l₀ hl₀_pos).2]
  let k_seq : Fin (m + n_star) → Fin m := fun k ↦
    if h1 : k.val ≤ l₀.val then ⟨k.val, lt_of_le_of_lt h1 l₀.isLt⟩
    else if h2 : k.val ≤ l₀.val + n_star then l₀ else ⟨k.val - n_star, by omega⟩
  let k_star : Fin (m + n_star) → Fin n_star := fun k ↦
    if h1 : k.val ≤ l₀.val then ⟨0, hn_star⟩
    else if h2 : k.val ≤ l₀.val + n_star then ⟨k.val - (l₀.val + 1), by omega⟩
    else ⟨n_star - 1, Nat.sub_lt hn_star zero_lt_one⟩
  have hk_seq : IsStretchMap k_seq := ⟨fun a b hab ↦ by
      have hab' : a.val ≤ b.val := Fin.le_def.mp hab; dsimp only [k_seq]
      split_ifs <;> exact Fin.le_def.mpr (by dsimp -failIfUnchanged only; omega),
    fun j ↦ by
      by_cases hj : j.val ≤ l₀.val
      · exact ⟨⟨j.val, by omega⟩, by simp only [k_seq, hj, dite_true]⟩
      · refine ⟨⟨j.val + n_star, by omega⟩, ?_⟩
        have h1 : ¬ (j.val + n_star ≤ l₀.val) := by omega
        have h2 : ¬ (j.val + n_star ≤ l₀.val + n_star) := by omega
        simp only [k_seq, h1, h2, dite_false]; exact Fin.ext (by dsimp only; omega)⟩
  have hk_star : IsStretchMap k_star := ⟨fun a b hab ↦ by
      have hab' : a.val ≤ b.val := Fin.le_def.mp hab; dsimp only [k_star]
      split_ifs <;> exact Fin.le_def.mpr (by dsimp -failIfUnchanged only; omega),
    fun j ↦ by
      refine ⟨⟨l₀.val + 1 + j.val, by have := l₀.isLt; have := j.isLt; omega⟩, ?_⟩
      have h1 : ¬ (l₀.val + 1 + j.val ≤ l₀.val) := by omega
      have h2 : l₀.val + 1 + j.val ≤ l₀.val + n_star := by have := j.isLt; omega
      simp only [k_star, h1, h2, dite_false, dite_true]; exact Fin.ext (by dsimp only; omega)⟩
  let s_plus_dhat : Fin (m + n_star) → Set Plane := fun k ↦ s_plus (k_seq k)
  let s_minus_dhat : Fin (m + n_star) → Set Plane := fun k ↦ s_minus (k_seq k)
  let χ_minus_dhat : Fin (m + n_star) → ℝ := fun k ↦ χ_minus (k_seq k)
  let s_star_hat : Fin (m + n_star) → Set Plane := fun k ↦ s_star (k_star k)
  refine ⟨s_plus_dhat, s_minus_dhat, χ_minus_dhat, s_star_hat,
    ⟨k_seq, hk_seq, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩, ⟨k_star, hk_star, fun _ ↦ rfl⟩,
    seqOrthogonal_iff.mpr fun k ↦ ?_, skelPrec_iff.mpr fun k ↦ ⟨?_, ?_⟩⟩
  · by_cases hk0 : 0 < k.val
    · let k' : Fin (m + n_star) := ⟨k.val - 1, lt_trans (Nat.sub_lt hk0 zero_lt_one) k.isLt⟩
      rw [forwardDiff_of_pos s_plus_dhat hk0, forwardDiff_of_pos s_star_hat hk0]
      by_cases h1 : k.val ≤ l₀.val
      · right; have heq : k_star k = k_star k' := by
          have h1' : k'.val ≤ l₀.val := by dsimp only [k']; omega
          simp only [k_star, h1, h1', dite_true]
        change s_star (k_star k) \ s_star (k_star k') = ∅; rw [heq, Set.sdiff_self]
      · by_cases h2 : k.val ≤ l₀.val + n_star
        · left; have heq : k_seq k = k_seq k' := by
            simp only [k_seq, h1, h2, dite_false, dite_true]
            by_cases h1' : k'.val ≤ l₀.val
            · simp only [h1', dite_true]; exact Fin.ext (by simp only [k'] at h1' ⊢; omega)
            · have h2' : k'.val ≤ l₀.val + n_star := by dsimp only [k']; omega
              simp only [h1', h2', dite_false, dite_true]
          change s_plus (k_seq k) \ s_plus (k_seq k') = ∅; rw [heq, Set.sdiff_self]
        · right; have heq : k_star k = k_star k' := by
            have h1' : ¬ (k'.val ≤ l₀.val) := by dsimp only [k']; omega
            simp only [k_star, h1, h2, h1', dite_false]
            by_cases h2' : k'.val ≤ l₀.val + n_star
            · simp only [h2', dite_true]; exact Fin.ext (by simp only [k'] at h2' ⊢; omega)
            · simp only [h2', dite_false]
          change s_star (k_star k) \ s_star (k_star k') = ∅; rw [heq, Set.sdiff_self]
    · left; rw [(Fin.ext (by dsimp only; omega) : k = ⟨0, by omega⟩), forwardDiff_zero]
  · intro p ⟨hpt₁, hp0⟩; simp only [Set.mem_ofPred_eq] at hp0; push_cast at hp0
    by_cases h2 : k.val ≤ l₀.val + n_star
    · have hk_le : k_seq k ≤ l₀ := by
        dsimp only [k_seq]
        split_ifs <;> exact Fin.le_def.mpr (by dsimp -failIfUnchanged only; omega)
      linarith [hskel.monotone hk_le, hl₀_lo p hpt₁]
    · have h1 : ¬ (k.val ≤ l₀.val) := by omega
      have hk_last : k_star k = ⟨n_star - 1, Nat.sub_lt hn_star zero_lt_one⟩ := by
        simp only [k_star, h1, h2, dite_false]
      change p ∈ s_star (k_star k); rw [hk_last, hs_last]; exact hpt₁
  · intro p hp
    by_cases h1 : k.val ≤ l₀.val
    · have hk0 : k_star k = ⟨0, hn_star⟩ := by simp only [k_star, h1, dite_true]
      change p ∈ s_star (k_star k) at hp; rw [hk0, hs_zero] at hp; exact False.elim hp
    · have hk_ge : l₀ ≤ k_seq k := by
        dsimp only [k_seq]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h h1]
        split_ifs <;> exact Fin.le_def.mpr (by dsimp -failIfUnchanged only; omega)
      simp only [Set.mem_ofPred_eq]; push_cast
      linarith [hskel.monotone hk_ge, hl₀_hi p (hs_sub (k_star k) hp)]

private theorem seqInter_forwardDiff_seqAdd {n : ℕ} {t t₁ : Set Plane}
    {r s : Fin n → Set Plane} (hr : ∀ l, r l ⊆ t₁) (hs : ∀ l, s l ⊆ t \ t₁) :
    seqInter t₁ (forwardDiff (seqAdd r s)) = forwardDiff r ∧
      seqInter (t \ t₁) (forwardDiff (seqAdd r s)) = forwardDiff s := by
  constructor <;> funext l <;>
  · rw [seqInter_apply]
    by_cases hl : 0 < l.val
    · let l' : Fin n := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
      rw [forwardDiff_of_pos (seqAdd r s) hl, forwardDiff_of_pos _ hl, seqAdd_apply, seqAdd_apply]
      ext x; have hrl := @hr l x; have hrl' := @hr l' x; have hsl := @hs l x; have hsl' := @hs l' x
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union] at hrl hrl' hsl hsl' ⊢; tauto
    · rw [forwardDiff_def, forwardDiff_def]; simp [hl]

/-- Gluing a station $\mathbf{r} \in \mathcal{S}_{\hat{n}}^{t_1}$ and a net
$\mathbf{s} \in \mathcal{N}_{\hat{n}}^{t \setminus t_1}$ with compatible skeleton bounds and
orthogonal forward differences yields a net $\mathbf{r} \oplus \mathbf{s}$ in
$\mathcal{N}_{\hat{n}}^t$ with $\boldsymbol{\chi} \prec_{-1,6}^t (\mathbf{r} \oplus \mathbf{s})$
and strictly separated, orthogonal $t_1$- and $(t \setminus t_1)$-slices of
$\Delta_1(\mathbf{r} \oplus \mathbf{s})$. -/
theorem isNet_seqAdd_of_isStation_of_isNet {T : Set Plane} {β' γ γ' : ℝ}
    (hβ' : 0 < β') (hγ : 0 < γ) {t t₁ : Set Plane} (ht : (t, t₁) ∈ soulFamilyRho T (β' / 2))
    {n_hat : ℕ} {r s : Fin n_hat → Set Plane} {χ : Fin n_hat → ℝ}
    (hr : IsStation T β' γ' n_hat t₁ r) (hs : IsNet T β' γ' n_hat (t \ t₁) s)
    (hχ : IsSkeleton γ χ) (hprec_r : SkelPrec γ (-1) 1 t₁ χ r)
    (hprec_s : SkelPrec γ 2 6 (t \ t₁) χ s)
    (horth : SeqOrthogonal (forwardDiff r) (forwardDiff s)) :
    IsNet T β' γ' n_hat t (seqAdd r s) ∧ SkelPrec γ (-1) 6 t χ (seqAdd r s) ∧
      SeqStrictlySeparated (seqInter t₁ (forwardDiff (seqAdd r s)))
        (seqInter (t \ t₁) (forwardDiff (seqAdd r s))) ∧
      SeqOrthogonal (seqInter t₁ (forwardDiff (seqAdd r s)))
        (seqInter (t \ t₁) (forwardDiff (seqAdd r s))) := by
  rw [skelPrec_iff] at hprec_r hprec_s
  have ht_β' := soulFamilyRho_mono (half_pos hβ') (half_le_self hβ'.le) ht
  rcases mem_soulFamilyRho_iff.mp ht_β' with ⟨ht_soul, ht_fam, htt₁_fam⟩
  dsimp only at ht_fam htt₁_fam; have ht₁_sub : t₁ ⊆ t := (isSoul_iff.mp ht_soul).1
  obtain ⟨hn, _, hrlast, hrmono, hrnet⟩ := isStation_iff.mp hr
  obtain ⟨_, hsmono, hslast, hsstep⟩ := isNet_iff.mp hs
  have hr_sub : ∀ l, r l ⊆ t₁ := fun l ↦ hrlast ▸ hrmono l
    ⟨n_hat - 1, Nat.sub_lt hn zero_lt_one⟩ (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.isLt))
  have hs_sub : ∀ l, s l ⊆ t \ t₁ := fun l ↦ hslast ▸ hsmono l
    ⟨n_hat - 1, Nat.sub_lt hn zero_lt_one⟩ (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.isLt))
  have hnet_r := hrnet t ht; obtain ⟨_, _, _, hrstep⟩ := isNet_iff.mp hnet_r
  have hs_fam := mem_rhoConvexFamily_of_isNet htt₁_fam hs
  have hru_fam := mem_rhoConvexFamily_of_isNet ht_fam hnet_r
  have hadd_fam : ∀ l : Fin n_hat, seqAdd r s l ∈ rhoConvexFamily T β' := fun l ↦ by
    rw [seqAdd_apply]
    have hΔ₁ : (r l ∪ s l) \ s l = r l := by
      ext x; have h1 := @hr_sub l x; have h2 := @hs_sub l x
      simp only [Set.mem_sdiff, Set.mem_union] at h1 h2 ⊢; tauto
    have hΔ₂ : ((t \ t₁) ∪ r l) \ (r l ∪ s l) = (t \ t₁) \ s l := by
      ext x; have h1 := @hr_sub l x; have h2 := @hs_sub l x
      simp only [Set.mem_sdiff, Set.mem_union] at h1 h2 ⊢; tauto
    refine mem_rhoConvexFamily_of_subset_of_separated Set.subset_union_right
      (Set.union_subset Set.subset_union_right ((hs_sub l).trans Set.subset_union_left))
      (hs_fam l) (hru_fam l) ?_
    rw [hΔ₁, hΔ₂]
    refine areSeparated_of_coord_zero_sep (a := χ l + γ) (b := χ l + 2 * γ) (by linarith)
      (fun p hp ↦ by
        have h := (hprec_r l).2 hp; simp only [Set.mem_ofPred_eq] at h; push_cast at h; linarith)
      (fun q hq ↦ le_of_lt (not_le.mp fun hle ↦ hq.2 ((hprec_s l).1
        ⟨hq.1, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩)))
  obtain ⟨hinter_r, hinter_s⟩ := seqInter_forwardDiff_seqAdd hr_sub hs_sub
  refine ⟨isNet_iff.mpr ⟨hn, fun i j hij ↦
      (seqAdd_apply r s i).symm ▸ (seqAdd_apply r s j).symm ▸
        Set.union_subset_union (hrmono i j hij) (hsmono i j hij),
    by rw [seqAdd_apply, hrlast, hslast]; exact Set.union_sdiff_cancel ht₁_sub, fun l hl ↦ ?_⟩,
    skelPrec_iff.mpr fun l ↦ ⟨?_, ?_⟩, ?_, by rw [hinter_r, hinter_s]; exact horth⟩
  · let l' : Fin n_hat := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
    have hmono_l : seqAdd r s l' ⊆ seqAdd r s l := by
      rw [seqAdd_apply, seqAdd_apply]
      exact Set.union_subset_union (hrmono l' l (Fin.le_def.mpr (Nat.sub_le l.val 1)))
        (hsmono l' l (Fin.le_def.mpr (Nat.sub_le l.val 1)))
    have hcore_eq : seqAdd r s l \ (seqAdd r s l \ seqAdd r s l') = seqAdd r s l' := by
      rw [Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right hmono_l]
    have hdiff_split : seqAdd r s l \ seqAdd r s l' = (r l \ r l') ∪ (s l \ s l') := by
      ext x; have h1 := @hr_sub l x; have h2 := @hr_sub l' x
      have h3 := @hs_sub l x; have h4 := @hs_sub l' x
      simp only [seqAdd_apply, Set.mem_sdiff, Set.mem_union] at h1 h2 h3 h4 ⊢; tauto
    refine sdiff_pair_mem_soulFamilyRhoSigma (hadd_fam l) (hcore_eq.symm ▸ hadd_fam l') ?_
    rcases seqOrthogonal_iff.mp horth l with hr0_l | hs0_l
    · rw [forwardDiff_of_pos r hl] at hr0_l; rw [hdiff_split, hr0_l, Set.empty_union]
      exact (mem_soulFamilyRhoSigma_iff.mp (hsstep l hl)).2
    · rw [forwardDiff_of_pos s hl] at hs0_l
      have hr_eq : r l \ r l' = ((t \ t₁) ∪ r l) \ ((t \ t₁) ∪ r l') := by
        ext x; have h1 := @hr_sub l x; have h2 := @hr_sub l' x
        simp only [Set.mem_sdiff, Set.mem_union] at h1 h2 ⊢; tauto
      rw [hdiff_split, hs0_l, Set.union_empty, hr_eq]
      exact (mem_soulFamilyRhoSigma_iff.mp (hrstep l hl)).2
  · intro p ⟨hpt, hp0⟩
    rw [seqAdd_apply]; simp only [Set.mem_ofPred_eq] at hp0; push_cast at hp0
    by_cases hpt₁ : p ∈ t₁
    · exact Or.inl ((hprec_r l).1 ⟨hpt₁, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩)
    · exact Or.inr ((hprec_s l).1 ⟨⟨hpt, hpt₁⟩, by
        simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩)
  · intro p hp; rw [seqAdd_apply] at hp; rcases hp with hpr | hps
    · have h := (hprec_r l).2 hpr; simp only [Set.mem_ofPred_eq] at h ⊢; push_cast at h ⊢; linarith
    · exact (hprec_s l).2 hps
  · rw [hinter_r, hinter_s]; refine seqStrictlySeparated_iff.mpr fun k l hkl ↦ ?_
    have hl_pos : 0 < l.val := lt_of_le_of_lt (Nat.zero_le k.val) hkl
    let l' : Fin n_hat := ⟨l.val - 1, lt_trans (Nat.sub_lt hl_pos zero_lt_one) l.isLt⟩
    have hk_le : χ k ≤ χ l' := hχ.monotone
      (Fin.le_def.mpr (by dsimp only [l']; have := Fin.lt_def.mp hkl; omega))
    rw [forwardDiff_of_pos s hl_pos]
    refine areSeparated_of_coord_zero_sep (a := χ k + γ) (b := χ k + 2 * γ) (by linarith)
      (fun p hp ↦ by
        have h := (hprec_r k).2 (forwardDiff_subset r k hp)
        simp only [Set.mem_ofPred_eq] at h; push_cast at h; linarith)
      (fun q hq ↦ le_of_lt (not_le.mp fun hle ↦ hq.2 ((hprec_s l').1
        ⟨hs_sub l hq.1, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩)))

/-- Combined properties of the glued net $\mathbf{t}^{\#} = \hat{\mathbf{s}}^\ast \oplus
\doublehat{\mathbf{s}}^+$ and stretched anti-net $\doublehat{\mathbf{s}}^-$ (with the repaired
orthogonality relation on $\Delta_1 \mathbf{t}^{\#}$). -/
theorem glued_net_and_antiNet_properties {T : Set Plane} {β' γ γ' : ℝ}
    (hβ' : 0 < β') (hγ : 0 < γ) (hγ' : 0 ≤ γ')
    {t t₁ : Set Plane} (ht : (t, t₁) ∈ soulFamilyRho T (β' / 2))
    {n₁ n_star : ℕ} {s_star : Fin n_star → Set Plane} {s_plus s_minus : Fin n₁ → Set Plane}
    {χ_minus : Fin n₁ → ℝ} (hstar : IsStation T β' γ' n_star t₁ s_star)
    (hplus : IsNet T β' γ' n₁ (t \ t₁) s_plus) (hminus : IsAntiNet T β' γ' n₁ t s_minus)
    (hχ_minus : IsSkeletonFor γ t χ_minus) (hsucc : AntiSkelSucc γ (-3) (-5) t s_minus χ_minus)
    {s_minus_hat : Fin (2 * n₁) → Set Plane} {χ_minus_hat : Fin (2 * n₁) → ℝ}
    {s_plus_hat : Fin (2 * n₁) → Set Plane}
    (hstr1 : IsStretchPair s_minus_hat χ_minus_hat s_minus χ_minus)
    (hstr2 : IsStretch s_plus_hat s_plus)
    (hprec_hat : SkelPrec γ 2 6 (t \ t₁) χ_minus_hat s_plus_hat)
    {s_plus_dhat s_minus_dhat : Fin (2 * n₁ + n_star) → Set Plane}
    {χ_minus_dhat : Fin (2 * n₁ + n_star) → ℝ} {s_star_hat : Fin (2 * n₁ + n_star) → Set Plane}
    (hstr3 : IsStretchTriple s_plus_dhat s_minus_dhat χ_minus_dhat
      s_plus_hat s_minus_hat χ_minus_hat) (hstr4 : IsStretch s_star_hat s_star)
    (horth : SeqOrthogonal (forwardDiff s_plus_dhat) (forwardDiff s_star_hat))
    (hprec_star : SkelPrec γ (-1) 1 t₁ χ_minus_dhat s_star_hat) :
    let t_sharp := seqAdd s_star_hat s_plus_dhat
    IsNet T β' γ' (2 * n₁ + n_star) t t_sharp ∧ SkelPrec γ (-1) 6 t χ_minus_dhat t_sharp ∧
      SeqOrthogonal (seqInter t₁ (forwardDiff t_sharp))
        (seqInter (t \ t₁) (forwardDiff t_sharp)) ∧
      SeqStrictlySeparated (seqInter t₁ (forwardDiff t_sharp))
        (seqInter (t \ t₁) (forwardDiff t_sharp)) ∧
      firstEntry t_sharp = firstEntry s_plus ∧
      SeqDilates (seqInter t₁ (forwardDiff t_sharp)) (forwardDiff s_star) ∧
      SeqDilates (seqInter (t \ t₁) (forwardDiff t_sharp)) (forwardDiff s_plus) ∧
      IsAntiNet T β' γ' (2 * n₁ + n_star) t s_minus_dhat ∧
      AntiSkelSucc γ (-3) (-5) t s_minus_dhat χ_minus_dhat ∧
      lastEntry s_minus_dhat = lastEntry s_minus ∧
      SeqDilates (backwardDiff s_minus_dhat) (backwardDiff s_minus) ∧
      IsSkeletonFor γ t χ_minus_dhat := by
  intro t_sharp
  have ht_β' := soulFamilyRho_mono (half_pos hβ') (half_le_self hβ'.le) ht
  rcases mem_soulFamilyRho_iff.mp ht_β' with ⟨_, ht_fam, htt₁_fam⟩; dsimp only at ht_fam htt₁_fam
  have hstr_minus_pair := hstr3.pair_snd_thd.trans hstr1
  have hstr_plus_total := hstr3.fst.trans hstr2
  have hr_stat := hstr4.isStation hβ' hγ' hstar
  have hs_net := hstr_plus_total.isNet hγ' htt₁_fam hplus
  have hχ_dhat := hstr_minus_pair.snd.isSkeletonFor hγ.le hχ_minus
  obtain ⟨hn_hat, hskel_dhat, _⟩ := isSkeletonFor_iff.mp hχ_dhat
  obtain ⟨hnet_sharp, hprec_sharp, hsep_sharp, horth_sharp⟩ :=
    isNet_seqAdd_of_isStation_of_isNet hβ' hγ ht hr_stat hs_net hskel_dhat hprec_star
      (hstr3.pair_fst_thd.skelPrec hprec_hat) horth.symm
  obtain ⟨_, hr0, hrlast, hrmono, _⟩ := isStation_iff.mp hr_stat
  obtain ⟨_, hsmono, hslast, _⟩ := isNet_iff.mp hs_net
  have hr_sub : ∀ l, s_star_hat l ⊆ t₁ := fun l ↦
    hrlast ▸ hrmono l ⟨2 * n₁ + n_star - 1, Nat.sub_lt hn_hat zero_lt_one⟩
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.isLt))
  have hs_sub : ∀ l, s_plus_dhat l ⊆ t \ t₁ := fun l ↦
    hslast ▸ hsmono l ⟨2 * n₁ + n_star - 1, Nat.sub_lt hn_hat zero_lt_one⟩
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.isLt))
  obtain ⟨hinter_r, hinter_s⟩ := seqInter_forwardDiff_seqAdd hr_sub hs_sub
  refine ⟨hnet_sharp, hprec_sharp, horth_sharp, hsep_sharp, ?_,
    hinter_r ▸ hstr4.seqDilates_forwardDiff, hinter_s ▸ hstr_plus_total.seqDilates_forwardDiff,
    hstr_minus_pair.fst.isAntiNet hγ' ht_fam hminus, hstr_minus_pair.antiSkelSucc hsucc,
    hstr_minus_pair.fst.lastEntry_eq, hstr_minus_pair.fst.seqDilates_backwardDiff, hχ_dhat⟩
  dsimp only [t_sharp]
  rw [firstEntry_of_pos hn_hat, seqAdd_apply, hr0, Set.empty_union,
    ← hstr_plus_total.firstEntry_eq, firstEntry_of_pos hn_hat]

/-- Existence of glued net $\mathbf{t}^{\#}$, stretched anti-net $\doublehat{\mathbf{s}}^-$, and
skeleton $\doublehat{\boldsymbol{\chi}}^-$ of length $2 n_1 + n^\ast$ satisfying all conditions
for constructing offspring of souls. -/
theorem exists_glued_net_and_antiNet {T : Set Plane} {β' γ γ' : ℝ}
    (hβ' : 0 < β') (hγ : 0 < γ) (hγ' : 0 ≤ γ')
    {t t₁ : Set Plane} (ht : (t, t₁) ∈ soulFamilyRho T (β' / 2)) (hdiam : Metric.diam t₁ ≤ γ)
    {n₁ n_star : ℕ} {s_star : Fin n_star → Set Plane} {s_plus s_minus : Fin n₁ → Set Plane}
    {χ_plus χ_minus : Fin n₁ → ℝ} (hstar : IsStation T β' γ' n_star t₁ s_star)
    (hplus : IsNet T β' γ' n₁ (t \ t₁) s_plus) (hminus : IsAntiNet T β' γ' n₁ t s_minus)
    (hχ_plus : IsSkeletonFor γ (t \ t₁) χ_plus) (hχ_minus : IsSkeletonFor γ t χ_minus)
    (hprec : SkelPrec γ 3 5 (t \ t₁) χ_plus s_plus)
    (hsucc : AntiSkelSucc γ (-3) (-5) t s_minus χ_minus) :
    ∃ (t_sharp s_minus_dhat : Fin (2 * n₁ + n_star) → Set Plane)
      (χ_minus_dhat : Fin (2 * n₁ + n_star) → ℝ),
      IsNet T β' γ' (2 * n₁ + n_star) t t_sharp ∧ SkelPrec γ (-1) 6 t χ_minus_dhat t_sharp ∧
      SeqOrthogonal (seqInter t₁ (forwardDiff t_sharp))
        (seqInter (t \ t₁) (forwardDiff t_sharp)) ∧
      SeqStrictlySeparated (seqInter t₁ (forwardDiff t_sharp))
        (seqInter (t \ t₁) (forwardDiff t_sharp)) ∧
      firstEntry t_sharp = firstEntry s_plus ∧
      SeqDilates (seqInter t₁ (forwardDiff t_sharp)) (forwardDiff s_star) ∧
      SeqDilates (seqInter (t \ t₁) (forwardDiff t_sharp)) (forwardDiff s_plus) ∧
      IsAntiNet T β' γ' (2 * n₁ + n_star) t s_minus_dhat ∧
      AntiSkelSucc γ (-3) (-5) t s_minus_dhat χ_minus_dhat ∧
      lastEntry s_minus_dhat = lastEntry s_minus ∧
      SeqDilates (backwardDiff s_minus_dhat) (backwardDiff s_minus) ∧
      IsSkeletonFor γ t χ_minus_dhat := by
  have hsoul : IsSoul (t, t₁) := (mem_soulFamilyRho_iff.mp ht).1
  obtain ⟨s_minus_hat, χ_minus_hat, s_plus_hat, hstr1, hstr2, hprec_hat⟩ :=
    exists_pair_and_net_stretches hsoul hdiam s_plus s_minus hχ_plus hχ_minus hprec
  have hχ_hat : IsSkeletonFor γ t χ_minus_hat := hstr1.snd.isSkeletonFor hγ.le hχ_minus
  obtain ⟨s_plus_dhat, s_minus_dhat, χ_minus_dhat, s_star_hat, hstr3, hstr4, horth, hprec_star⟩ :=
    exists_triple_and_station_stretches hγ hsoul hdiam s_plus_hat s_minus_hat hχ_hat hstar
  exact ⟨seqAdd s_star_hat s_plus_dhat, s_minus_dhat, χ_minus_dhat,
    glued_net_and_antiNet_properties hβ' hγ hγ' ht hstar hplus hminus hχ_minus hsucc
      hstr1 hstr2 hprec_hat hstr3 hstr4 horth hprec_star⟩

/-- Obstruction to the unedited orthogonality formula: whenever $t_1 \ne \emptyset$, for any
station $\mathbf{r} \in \mathcal{S}_{\hat{n}}^{t_1}$ and net
$\mathbf{s} \in \mathcal{N}_{\hat{n}}^{t \setminus t_1}$, the sequences
$t_1 \otimes \Delta_1(\mathbf{r} \oplus \mathbf{s})$ and
$(t \setminus t_1) \otimes (\mathbf{r} \oplus \mathbf{s})$ fail to be orthogonal. -/
theorem not_seqOrthogonal_seqInter_forwardDiff_seqAdd {T : Set Plane} {β' γ' : ℝ}
    {t t₁ : Set Plane} (ht₁_ne : t₁.Nonempty) (htt₁_fam : t \ t₁ ∈ rhoConvexFamily T β')
    {n_hat : ℕ} {r s : Fin n_hat → Set Plane}
    (hr : IsStation T β' γ' n_hat t₁ r) (hs : IsNet T β' γ' n_hat (t \ t₁) s) :
    ¬ SeqOrthogonal (seqInter t₁ (forwardDiff (seqAdd r s)))
      (seqInter (t \ t₁) (seqAdd r s)) := by
  classical
  obtain ⟨hn, hr0, hrlast, hrmono, _⟩ := isStation_iff.mp hr
  obtain ⟨_, hsmono, hslast, _⟩ := isNet_iff.mp hs
  have hr_sub : ∀ l, r l ⊆ t₁ := fun l ↦
    hrlast ▸ hrmono l ⟨n_hat - 1, Nat.sub_lt hn zero_lt_one⟩
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.isLt))
  have hs_sub : ∀ l, s l ⊆ t \ t₁ := fun l ↦
    hslast ▸ hsmono l ⟨n_hat - 1, Nat.sub_lt hn zero_lt_one⟩
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.isLt))
  have hs_fam := mem_rhoConvexFamily_of_isNet htt₁_fam hs
  let S : Finset (Fin n_hat) := Finset.univ.filter fun k ↦ r k ≠ ∅
  have hlast_S : ⟨n_hat - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrlast.symm ▸ ht₁_ne.ne_empty⟩
  let k₀ : Fin n_hat := S.min' ⟨_, hlast_S⟩
  have hk₀_ne : r k₀ ≠ ∅ := (Finset.mem_filter.mp (S.min'_mem ⟨_, hlast_S⟩)).2
  have hk₀_pos : 0 < k₀.val := Nat.pos_of_ne_zero fun h0 ↦
    hk₀_ne ((Fin.ext h0 : k₀ = ⟨0, hn⟩) ▸ hr0)
  let k' : Fin n_hat := ⟨k₀.val - 1, lt_trans (Nat.sub_lt hk₀_pos zero_lt_one) k₀.isLt⟩
  have hk'_eq : r k' = ∅ := by_contra fun hne ↦
    absurd (S.min'_le k' (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hne⟩))
      (not_le.mpr (Fin.lt_def.mpr (Nat.sub_lt hk₀_pos zero_lt_one)))
  intro horth
  have hleft : seqInter t₁ (forwardDiff (seqAdd r s)) k₀ = r k₀ := by
    rw [congrFun (seqInter_forwardDiff_seqAdd hr_sub hs_sub).1 k₀,
      forwardDiff_of_pos r hk₀_pos, hk'_eq, Set.sdiff_empty]
  have hright : seqInter (t \ t₁) (seqAdd r s) k₀ = s k₀ := by
    rw [seqInter_apply, seqAdd_apply]; ext x
    have h1 := @hr_sub k₀ x; have h2 := @hs_sub k₀ x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff] at h1 h2 ⊢; tauto
  have hsk₀_ne : s k₀ ≠ ∅ :=
    (nonempty_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp (hs_fam k₀)).1).ne_empty
  rcases seqOrthogonal_iff.mp horth k₀ with hL | hR
  · exact hk₀_ne (hleft ▸ hL)
  · exact hsk₀_ne (hright ▸ hR)

private theorem closedBall_mem_rhoConvexFamily {T : Set Plane} {c : Plane} {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r ≤ ρ) (hsub : Metric.closedBall c r ⊆ T) :
    Metric.closedBall c r ∈ rhoConvexFamily T ρ :=
  mem_rhoConvexFamily_iff.mpr ⟨closedBall_mem_compactConvexBodies c hr, hsub, fun _ hx ↦
    (isRhoConvexAt_iff.mpr ⟨hx.1, Metric.closedBall c r, mem_discsOfRadius_iff.mpr ⟨c, rfl⟩,
      1, zero_lt_one, hx.1, Set.inter_subset_right⟩).mono hr hrρ⟩

/-- Genuine-carrier counterexample to the unedited orthogonality formula:
on $T = \overline{B}(0, 1/2) \in \mathcal{T}$ with $\beta = 1$, $\gamma = \gamma' = 1/5$,
$\beta' = \max(2\beta, \gamma + 1/\gamma)$, and the non-degenerate soul
$(t, t_1) = (\overline{B}(0, 1/12), \overline{B}(0, 1/12) \setminus \overline{B}(0, 1/24)) \in
\tau_{\beta\gamma}$, there exist a station $\mathbf{r} \in \mathcal{S}_2^{t_1}$, a net
$\mathbf{s} \in \mathcal{N}_2^{t \setminus t_1}$, and a skeleton $\boldsymbol{\chi} \in
\mathcal{R}_2^t$ satisfying all hypotheses of station-net gluing while
$\neg ((t_1 \otimes \Delta_1(\mathbf{r} \oplus \mathbf{s})) \perp ((t \setminus t_1) \otimes
(\mathbf{r} \oplus \mathbf{s})))$. -/
theorem erratum_glued_net_orthogonal_counterexample :
    let T : Set Plane := Metric.closedBall 0 (1 / 2)
    let β : ℝ := 1; let γ : ℝ := 1 / 5; let γ' : ℝ := 1 / 5
    let β' : ℝ := max (2 * β) (γ + 1 / γ)
    let t : Set Plane := Metric.closedBall 0 (1 / 12)
    let t₁ : Set Plane := Metric.closedBall 0 (1 / 12) \ Metric.closedBall 0 (1 / 24)
    T ∈ compactConvexBodies ∧ Metric.diam T ≤ 1 ∧
      (t, t₁) ∈ soulFamilyRhoSigma T β γ ∧ t₁.Nonempty ∧
      ∃ (r s : Fin 2 → Set Plane) (χ : Fin 2 → ℝ),
        IsStation T β' γ' 2 t₁ r ∧ IsNet T β' γ' 2 (t \ t₁) s ∧ IsSkeletonFor γ t χ ∧
        SkelPrec γ (-1) 1 t₁ χ r ∧ SkelPrec γ 2 6 (t \ t₁) χ s ∧
        SeqOrthogonal (forwardDiff r) (forwardDiff s) ∧
        ¬ SeqOrthogonal (seqInter t₁ (forwardDiff (seqAdd r s)))
          (seqInter (t \ t₁) (seqAdd r s)) := by
  intro T β γ γ' β' t t₁
  have hT_body : T ∈ compactConvexBodies := closedBall_mem_compactConvexBodies 0 (by norm_num)
  have hT_diam : Metric.diam T ≤ 1 := by
    linarith [Metric.diam_closedBall (x := (0 : Plane)) (r := (1 / 2 : ℝ)) (by norm_num)]
  have htt₁_eq : t \ t₁ = Metric.closedBall 0 (1 / 24) := by
    dsimp only [t, t₁]; rw [Set.sdiff_sdiff_right_self,
      Set.inter_eq_self_of_subset_right (Metric.closedBall_subset_closedBall (by norm_num))]
  have ht_fam : t ∈ rhoConvexFamily T β := closedBall_mem_rhoConvexFamily (by norm_num)
    (by norm_num) (Metric.closedBall_subset_closedBall (by norm_num))
  have htt₁_fam : t \ t₁ ∈ rhoConvexFamily T β := htt₁_eq ▸ closedBall_mem_rhoConvexFamily
    (by norm_num) (by norm_num) (Metric.closedBall_subset_closedBall (by norm_num))
  have ht₁_diam : Metric.diam t₁ ≤ γ := by
    have h1 := Metric.diam_mono (s := t₁) (t := t) Set.sdiff_subset Metric.isBounded_closedBall
    have h2 : Metric.diam t ≤ 2 * (1 / 12) := Metric.diam_closedBall (by norm_num)
    dsimp only [γ]; linarith
  have ht_soul : (t, t₁) ∈ soulFamilyRhoSigma T β γ :=
    mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
      ⟨isSoul_iff.mpr ⟨Set.sdiff_subset, (mem_rhoConvexFamily_iff.mp ht_fam).1,
        (mem_rhoConvexFamily_iff.mp htt₁_fam).1⟩, ht_fam, htt₁_fam⟩, ht₁_diam⟩
  have ht₁_ne : t₁.Nonempty := ⟨pt (1 / 12) 0,
    Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_pt]; norm_num)),
    fun h ↦ not_lt.mpr (Metric.mem_closedBall.mp h) (by
      rw [dist_zero_right]
      exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (by rw [norm_sq_pt]; norm_num))⟩
  have hβ'_pos : 0 < β' := by dsimp only [β, β', γ]; norm_num
  have htt₁_β' : t \ t₁ ∈ rhoConvexFamily T β' :=
    rhoConvexFamily_mono (by norm_num) (by dsimp only [β, β', γ]; norm_num) htt₁_fam
  let r : Fin 2 → Set Plane := fun k ↦ if k.val = 0 then ∅ else t₁
  let s : Fin 2 → Set Plane := fun _ ↦ t \ t₁
  let χ : Fin 2 → ℝ := fun k ↦ if k.val = 0 then -(1 / 12) else 1 / 12
  have hr_stat : IsStation T β' γ' 2 t₁ r := by
    refine isStation_iff.mpr ⟨by decide, rfl, rfl, fun i j hij ↦ ?_, fun u hu ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [r]
    · have hu_β' := soulFamilyRho_mono (half_pos hβ'_pos) (half_le_self hβ'_pos.le) hu
      have hu_sub : t₁ ⊆ u := (isSoul_iff.mp (mem_soulFamilyRho_iff.mp hu_β').1).1
      refine isNet_iff.mpr ⟨by decide, fun i j hij ↦ ?_,
        by simp [r, Set.sdiff_union_of_subset hu_sub], fun l hl ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all [r]
      · fin_cases l
        · exact absurd hl (by decide)
        · have hstep_eq : (u \ t₁) ∪ t₁ = u := Set.sdiff_union_of_subset hu_sub
          have hdiff_eq : u \ ((u \ t₁) ∪ ∅) = t₁ := by
            rw [Set.union_empty, Set.sdiff_sdiff_right_self,
              Set.inter_eq_self_of_subset_right hu_sub]
          have hmem : (u, t₁) ∈ soulFamilyRhoSigma T β' γ' :=
            mem_soulFamilyRhoSigma_iff.mpr ⟨hu_β', ht₁_diam⟩
          change ((u \ t₁) ∪ t₁, ((u \ t₁) ∪ t₁) \ ((u \ t₁) ∪ ∅)) ∈ soulFamilyRhoSigma T β' γ'
          rwa [hstep_eq, hdiff_eq]
  have hs_net : IsNet T β' γ' 2 (t \ t₁) s := isNet_iff.mpr ⟨by decide, fun _ _ _ ↦ Set.Subset.rfl,
    rfl, fun _ _ ↦ by simpa only [s, Set.sdiff_self] using
      pair_empty_mem_soulFamilyRhoSigma (by dsimp only [γ']; norm_num) htt₁_β'⟩
  have hχ_skel : IsSkeletonFor γ t χ := by
    refine isSkeletonFor_iff.mpr ⟨by decide, isSkeleton_iff.mpr ⟨by decide, fun l hl ↦ ?_⟩, ?_⟩
    · fin_cases l
      · exact absurd hl (by decide)
      · dsimp only [χ, γ]; norm_num
    · rw [show χ ⟨0, by decide⟩ = -(1 / 12) by dsimp only [χ]; norm_num,
        show χ ⟨2 - 1, _⟩ = 1 / 12 by dsimp only [χ]; norm_num]
      ext x; simp only [mem_projX_iff, Set.mem_Icc]; constructor
      · rintro ⟨p, hp, rfl⟩
        exact abs_le.mp ((abs_coord_zero_le_norm p).trans (mem_closedBall_zero_iff.mp hp))
      · rintro ⟨hlo, hhi⟩; refine ⟨pt x 0, ?_, pt_zero x 0⟩
        rw [mem_closedBall_zero_iff]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
          (by rw [norm_sq_pt]; nlinarith [sq_nonneg x])
  have hprec_r : SkelPrec γ (-1) 1 t₁ χ r := skelPrec_iff.mpr fun l ↦ by
    fin_cases l <;> refine ⟨fun p ⟨hp, hp0⟩ ↦ ?_, fun p hp ↦ ?_⟩
    · have h0 : -(1 / 12) ≤ p 0 := (abs_le.mp ((abs_coord_zero_le_norm p).trans
        (mem_closedBall_zero_iff.mp hp.1))).1
      simp only [Set.mem_ofPred_eq, χ, γ] at hp0; push_cast at hp0; linarith
    · exact False.elim hp
    · exact hp
    · have h0 : p 0 ≤ 1 / 12 := (abs_le.mp ((abs_coord_zero_le_norm p).trans
        (mem_closedBall_zero_iff.mp hp.1))).2
      simp only [Set.mem_ofPred_eq, χ, γ]; push_cast; linarith
  have hprec_s : SkelPrec γ 2 6 (t \ t₁) χ s := skelPrec_iff.mpr fun l ↦
    ⟨Set.inter_subset_left, fun p hp ↦ by
      have h0 : p 0 ≤ 1 / 12 := (abs_le.mp ((abs_coord_zero_le_norm p).trans
        (mem_closedBall_zero_iff.mp hp.1))).2
      fin_cases l <;> (simp only [Set.mem_ofPred_eq, χ, γ]; push_cast; linarith)⟩
  have horth_rs : SeqOrthogonal (forwardDiff r) (forwardDiff s) :=
    seqOrthogonal_iff.mpr fun k ↦ Or.inr <| by
      fin_cases k
      · exact forwardDiff_zero (by decide) s
      · rw [forwardDiff_of_pos s (by decide)]; exact Set.sdiff_self
  exact ⟨hT_body, hT_diam, ht_soul, ht₁_ne, r, s, χ, hr_stat, hs_net, hχ_skel, hprec_r, hprec_s,
    horth_rs, not_seqOrthogonal_seqInter_forwardDiff_seqAdd ht₁_ne htt₁_β' hr_stat hs_net⟩

end Papers.arxiv_2407_03016
