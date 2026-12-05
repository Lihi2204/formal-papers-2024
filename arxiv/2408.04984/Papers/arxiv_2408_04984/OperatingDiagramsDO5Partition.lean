module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_04984.OperatingDiagramsDO5

/-!
# Disjoint Partition and Tabulated `(S₂^{in}, S₁^{in})` Slice for `PropDO-Dfix`

Proves pairwise disjointness (`pairwise_disjoint_regionCondDO5`) and plane partition away from the
bifurcation curves (`partition_regionCondDO5`) for the 30 regions of Table 10
(`\label{TabRegionCondDO5}`, `HFH-24-08-09.tex`, lines 2660–2800), together with unconditional
disjoint-partition and `TabRegDOJi`-behavior verification at `r = 1/3`, `D = 17/100` on
`TabParamVal` (`propDO_Dfix_tabParamVal`, `partition_regionCondDO5_tabParamVal`).
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

private lemma dBoundsOfLtHalf {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m)) :
    op.D < op.r₁ * m₁ ∧ op.D < op.r₁ * μ₂ s₂m ∧
      op.D < op.r₂ * m₁ ∧ op.D < op.r₂ * μ₂ s₂m := by
  obtain ⟨h1m, h1s⟩ := lt_min_iff.mp hD
  have hr12 : op.r₁ < op.r₂ := by rw [op.r₁_def, op.r₂_def]; linarith
  exact ⟨h1m, h1s, h1m.trans (mul_lt_mul_of_pos_right hr12 h₁.m₁_pos),
    h1s.trans (mul_lt_mul_of_pos_right hr12 h₂.peak_pos)⟩

private lemma coeUntopDOfNeTop {x : WithTop ℝ} (hx : x ≠ ⊤) :
    ((x.untopD 0 : ℝ) : WithTop ℝ) = x := by
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hx; rw [WithTop.untopD_coe]

private lemma bandOfMemRegion {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (k : Fin 30) (hk : op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k) :
    (k.val < 8 ∧ Band1 op μ₂ s₂m) ∨
    (8 ≤ k.val ∧ k.val < 15 ∧ Band2 op μ₂ s₂m) ∨
    (15 ≤ k.val ∧ k.val < 21 ∧ Band3 op μ₂ s₂m) ∨
    (21 ≤ k.val ∧ k.val < 27 ∧ Band4 op μ₂ s₂m) ∨
    (27 ≤ k.val ∧ Band5 op μ₂ s₂m) := by
  rcases k with ⟨kv, hkv⟩
  interval_cases kv <;> first
    | exact Or.inl ⟨by dsimp; omega, hk.1⟩
    | exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, hk.1⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, hk.1⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, hk.1⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, hk.1⟩)))

private lemma bandDisjointDiff {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hr : op.r < 1 / 2) (h1s : op.D < op.r₁ * μ₂ s₂m) :
    (Band1 op μ₂ s₂m → Band2 op μ₂ s₂m → False) ∧
    (Band1 op μ₂ s₂m → Band3 op μ₂ s₂m → False) ∧
    (Band1 op μ₂ s₂m → Band4 op μ₂ s₂m → False) ∧
    (Band1 op μ₂ s₂m → Band5 op μ₂ s₂m → False) ∧
    (Band2 op μ₂ s₂m → Band3 op μ₂ s₂m → False) ∧
    (Band2 op μ₂ s₂m → Band4 op μ₂ s₂m → False) ∧
    (Band2 op μ₂ s₂m → Band5 op μ₂ s₂m → False) ∧
    (Band3 op μ₂ s₂m → Band4 op μ₂ s₂m → False) ∧
    (Band3 op μ₂ s₂m → Band5 op μ₂ s₂m → False) ∧
    (Band4 op μ₂ s₂m → Band5 op μ₂ s₂m → False) := by
  have hc := lambda2_chain_lt_half h₂ hr h1s
  exact ⟨fun h1 h2 ↦ h1.asymm h2.1, fun h1 h3 ↦ (h1.trans hc.1).asymm h3.1,
    fun h1 h4 ↦ (h1.trans (hc.1.trans hc.2.1)).asymm h4.1,
    fun h1 h5 ↦ (h1.trans (hc.1.trans (hc.2.1.trans hc.2.2))).asymm h5,
    fun h2 h3 ↦ h2.2.asymm h3.1, fun h2 h4 ↦ (h2.2.trans hc.2.1).asymm h4.1,
    fun h2 h5 ↦ (h2.2.trans (hc.2.1.trans hc.2.2)).asymm h5,
    fun h3 h4 ↦ h3.2.asymm h4.1, fun h3 h5 ↦ (h3.2.trans hc.2.2).asymm h5,
    fun h4 h5 ↦ h4.2.asymm h5⟩

private def slotMem {m : ℕ} (b : Fin m → WithTop ℝ) (x : WithTop ℝ) (j : Fin (m + 1)) : Prop :=
  (∀ h0 : 0 < j.val, b ⟨j.val - 1, by omega⟩ < x) ∧
    (∀ hm : j.val < m, x < b ⟨j.val, hm⟩)

private lemma slotMem_left {m : ℕ} {b : Fin m → WithTop ℝ} {x : WithTop ℝ} {j : Fin (m + 1)}
    (hj : slotMem b x j) (p : ℕ) (hpm : p < m) (hp0 : j.val = p + 1) : b ⟨p, hpm⟩ < x :=
  (Fin.ext (show j.val - 1 = p by omega) : (⟨j.val - 1, by omega⟩ : Fin m) = ⟨p, hpm⟩) ▸
    hj.1 (by omega)

private lemma slotMem_right {m : ℕ} {b : Fin m → WithTop ℝ} {x : WithTop ℝ} {j : Fin (m + 1)}
    (hj : slotMem b x j) (p : ℕ) (hpm : p < m) (hp : j.val = p) : x < b ⟨p, hpm⟩ :=
  (Fin.ext hp : (⟨j.val, by omega⟩ : Fin m) = ⟨p, hpm⟩) ▸ hj.2 (by omega)

private lemma slotMem_disjoint {m : ℕ} {b : Fin m → WithTop ℝ} (hb : Monotone b)
    {x : WithTop ℝ} {i j : Fin (m + 1)} (hi : slotMem b x i) (hj : slotMem b x j) :
    i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
  · have h1 := hi.2 (by omega)
    have h2 := hj.1 (by omega)
    have hle : b ⟨i.val, by omega⟩ ≤ b ⟨j.val - 1, by omega⟩ := hb (Fin.mk_le_mk.mpr (by omega))
    exact (h1.trans_le hle |>.trans h2).false
  · have h1 := hj.2 (by omega)
    have h2 := hi.1 (by omega)
    have hle : b ⟨j.val, by omega⟩ ≤ b ⟨i.val - 1, by omega⟩ := hb (Fin.mk_le_mk.mpr (by omega))
    exact (h1.trans_le hle |>.trans h2).false

private lemma exists_slotMem {m : ℕ} (b : Fin m → WithTop ℝ) (x : WithTop ℝ)
    (hne : ∀ p : Fin m, x ≠ b p) : ∃ j : Fin (m + 1), slotMem b x j := by
  classical
  by_cases hex : ∃ p : ℕ, ∃ hp : p < m, x < b ⟨p, hp⟩
  · let p := Nat.find hex
    obtain ⟨hp, hlt⟩ := Nat.find_spec hex
    refine ⟨⟨p, by omega⟩, fun h0 ↦ ?_, fun _ ↦ hlt⟩
    dsimp at h0 ⊢
    have hnot : ¬ ∃ h' : p - 1 < m, x < b ⟨p - 1, h'⟩ :=
      Nat.find_min hex (Nat.sub_lt h0 Nat.one_pos)
    push Not at hnot
    exact lt_of_le_of_ne (hnot (Nat.sub_lt_of_lt hp)) (hne ⟨p - 1, Nat.sub_lt_of_lt hp⟩).symm
  · push Not at hex
    refine ⟨⟨m, Nat.lt_succ_self m⟩, fun h0 ↦ ?_,
      fun hm ↦ (Nat.not_lt_of_le (le_refl m) hm).elim⟩
    dsimp at h0 ⊢
    have hm1 : m - 1 < m := Nat.sub_lt h0 Nat.one_pos
    exact lt_of_le_of_ne (hex (m - 1) hm1) (hne ⟨m - 1, hm1⟩).symm

private lemma monotone_of_le_succ {n : ℕ} {b : Fin n → WithTop ℝ}
    (hs : ∀ k (hk : k + 1 < n), b ⟨k, by omega⟩ ≤ b ⟨k + 1, hk⟩) : Monotone b := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change i ≤ j at hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact le_rfl
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hs j hj)

private def slotB1 (k : Fin 30) : Fin 7 := match k.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 5 | _ => 6
private def slotB2 (k : Fin 30) : Fin 6 := match k.val with
  | 8 => 0 | 9 => 1 | 10 => 2 | 11 => 3 | 12 => 4 | 13 => 4 | _ => 5
private def slotB3 (k : Fin 30) : Fin 5 := match k.val with
  | 15 => 0 | 16 => 1 | 17 => 2 | 18 => 3 | 19 => 3 | _ => 4
private def slotB4 (k : Fin 30) : Fin 4 := match k.val with
  | 26 => 0 | 25 => 1 | 22 => 2 | 23 => 2 | 24 => 2 | _ => 3
private def slotB5 (k : Fin 30) : Fin 3 := match k.val with
  | 27 => 0 | 28 => 1 | _ => 2

private lemma eq_of_slotB1 : ∀ (k₁ k₂ : Fin 30), k₁.val < 8 → k₂.val < 8 →
    slotB1 k₁ = slotB1 k₂ →
    k₁ = k₂ ∨ (k₁.val = 5 ∧ k₂.val = 6) ∨ (k₁.val = 6 ∧ k₂.val = 5) := by decide
private lemma eq_of_slotB2 : ∀ (k₁ k₂ : Fin 30), 8 ≤ k₁.val → k₁.val < 15 →
    8 ≤ k₂.val → k₂.val < 15 → slotB2 k₁ = slotB2 k₂ →
    k₁ = k₂ ∨ (k₁.val = 12 ∧ k₂.val = 13) ∨ (k₁.val = 13 ∧ k₂.val = 12) := by decide
private lemma eq_of_slotB3 : ∀ (k₁ k₂ : Fin 30), 15 ≤ k₁.val → k₁.val < 21 →
    15 ≤ k₂.val → k₂.val < 21 → slotB3 k₁ = slotB3 k₂ →
    k₁ = k₂ ∨ (k₁.val = 18 ∧ k₂.val = 19) ∨ (k₁.val = 19 ∧ k₂.val = 18) := by decide
private lemma eq_of_slotB4 : ∀ (k₁ k₂ : Fin 30), 21 ≤ k₁.val → k₁.val < 27 →
    21 ≤ k₂.val → k₂.val < 27 → slotB4 k₁ = slotB4 k₂ →
    k₁ = k₂ ∨ slotB4 k₁ = 2 := by decide
private lemma eq_of_slotB5 : ∀ (k₁ k₂ : Fin 30), 27 ≤ k₁.val → 27 ≤ k₂.val →
    slotB5 k₁ = slotB5 k₂ → k₁ = k₂ := by decide

private lemma bandDisjointSame {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    {k₁ k₂ : Fin 30} (h1 : op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k₁)
    (h2 : op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k₂) : k₁ = k₂ := by
  obtain ⟨h1m, h1s, h2m, h2s⟩ := dBoundsOfLtHalf h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s
  have h1c := propPosiCurvDfix_one (sc := sc) h₁ h₂ h1m h1s
  have h2c := propPosiCurvDfix_two (sc := sc) h₁ h₂ h2m h2s
  have hF21 := F21_le_lambda1One_of_intercept_le h₁ h₂ hr hD hF21_0
  have hF12 := F12_le_F22_of_intercept_le h₁ h₂ hr hD hF12_22
  have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  have hd := bandDisjointDiff h₂ hr h1s
  rcases bandOfMemRegion k₁ h1 with ⟨hk1, hb1⟩ | ⟨hk1l, hk1u, hb1⟩ | ⟨hk1l, hk1u, hb1⟩ |
      ⟨hk1l, hk1u, hb1⟩ | ⟨hk1, hb1⟩ <;>
    rcases bandOfMemRegion k₂ h2 with ⟨hk2, hb2⟩ | ⟨hk2l, hk2u, hb2⟩ | ⟨hk2l, hk2u, hb2⟩ |
      ⟨hk2l, hk2u, hb2⟩ | ⟨hk2, hb2⟩
  · -- Band 1
    let b : Fin 6 → WithTop ℝ :=
      ![lambda1Two op μ₁ m₁, F21 sc op μ₁ μ₂ m₁ s₂m, lambda1One op μ₁ m₁,
        F11 sc op μ₁ μ₂ m₁ s₂m, F12 sc op μ₁ μ₂ m₁ s₂m, F22 sc op μ₁ μ₂ m₁ s₂m]
    have hmono : Monotone b := monotone_of_le_succ fun j hj ↦ by
      have hp1 := h1c.2.2.1 (hb1.trans hc.1); have hp2 := h2c.2.2.1 hb1
      match j with
      | 0 => exact hp2.1.le | 1 => exact hF21 | 2 => exact hp1.1.le
      | 3 => exact hp1.2.le | 4 => exact hF12
    have hs : ∀ {k : Fin 30}, k.val < 8 → op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k →
        slotMem b (op.s1In : WithTop ℝ) (slotB1 k) := fun {k} hk hmem ↦ by
      rcases k with ⟨kv, hkv⟩; simp only at hk
      interval_cases kv <;> simp only [slotB1] <;> first
        | omega
        | exact ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ hmem.2⟩
        | exact ⟨fun _ ↦ hmem.2.1, fun _ ↦ hmem.2.2⟩
        | exact ⟨fun _ ↦ hmem.2.1, fun _ ↦ hmem.2.2.1⟩
        | exact ⟨fun _ ↦ hmem.2, fun hm ↦ absurd hm (by decide)⟩
    rcases eq_of_slotB1 k₁ k₂ hk1 hk2 (slotMem_disjoint hmono (hs hk1 h1) (hs hk2 h2)) with
      rfl | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rfl
    · have hk1_eq : k₁ = 5 := Fin.ext e1; have hk2_eq : k₂ = 6 := Fin.ext e2
      subst hk1_eq; subst hk2_eq; exact absurd h1.2.2.2 (not_lt.mpr h2.2.2.2.le)
    · have hk1_eq : k₁ = 6 := Fin.ext e1; have hk2_eq : k₂ = 5 := Fin.ext e2
      subst hk1_eq; subst hk2_eq; exact absurd h2.2.2.2 (not_lt.mpr h1.2.2.2.le)
  · exact (hd.1 hb1 hb2).elim
  · exact (hd.2.1 hb1 hb2).elim
  · exact (hd.2.2.1 hb1 hb2).elim
  · exact (hd.2.2.2.1 hb1 hb2).elim
  · exact (hd.1 hb2 hb1).elim
  · -- Band 2
    let b : Fin 5 → WithTop ℝ :=
      ![lambda1Two op μ₁ m₁, lambda1One op μ₁ m₁, F11 sc op μ₁ μ₂ m₁ s₂m,
        F12 sc op μ₁ μ₂ m₁ s₂m, F22 sc op μ₁ μ₂ m₁ s₂m]
    have hmono : Monotone b := monotone_of_le_succ fun j hj ↦ by
      have hp1 := h1c.2.2.1 hb1.2
      match j with
      | 0 => exact hl12.le | 1 => exact hp1.1.le | 2 => exact hp1.2.le | 3 => exact hF12
    have hs : ∀ {k : Fin 30}, 8 ≤ k.val → k.val < 15 → op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k →
        slotMem b (op.s1In : WithTop ℝ) (slotB2 k) := fun {k} hlo hhi hmem ↦ by
      rcases k with ⟨kv, hkv⟩; simp only at hlo hhi
      interval_cases kv <;> simp only [slotB2] <;> first
        | omega
        | exact ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ hmem.2⟩
        | exact ⟨fun _ ↦ hmem.2.1, fun _ ↦ hmem.2.2⟩
        | exact ⟨fun _ ↦ hmem.2.1, fun _ ↦ hmem.2.2.1⟩
        | exact ⟨fun _ ↦ hmem.2, fun hm ↦ absurd hm (by decide)⟩
    rcases eq_of_slotB2 k₁ k₂ hk1l hk1u hk2l hk2u
        (slotMem_disjoint hmono (hs hk1l hk1u h1) (hs hk2l hk2u h2)) with
      rfl | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rfl
    · have hk1_eq : k₁ = 12 := Fin.ext e1; have hk2_eq : k₂ = 13 := Fin.ext e2
      subst hk1_eq; subst hk2_eq; exact absurd h1.2.2.2 (not_lt.mpr h2.2.2.2.le)
    · have hk1_eq : k₁ = 13 := Fin.ext e1; have hk2_eq : k₂ = 12 := Fin.ext e2
      subst hk1_eq; subst hk2_eq; exact absurd h2.2.2.2 (not_lt.mpr h1.2.2.2.le)
  · exact (hd.2.2.2.2.1 hb1 hb2).elim
  · exact (hd.2.2.2.2.2.1 hb1 hb2).elim
  · exact (hd.2.2.2.2.2.2.1 hb1 hb2).elim
  · exact (hd.2.1 hb2 hb1).elim
  · exact (hd.2.2.2.2.1 hb2 hb1).elim
  · -- Band 3
    let b : Fin 4 → WithTop ℝ :=
      ![lambda1Two op μ₁ m₁, lambda1One op μ₁ m₁, F12 sc op μ₁ μ₂ m₁ s₂m, F22 sc op μ₁ μ₂ m₁ s₂m]
    have hmono : Monotone b := monotone_of_le_succ fun j hj ↦ by
      have hp1 := (h1c.2.2.2.1 hb1).2
      match j with
      | 0 => exact hl12.le | 1 => exact hp1.le | 2 => exact hF12
    have hs : ∀ {k : Fin 30}, 15 ≤ k.val → k.val < 21 → op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k →
        slotMem b (op.s1In : WithTop ℝ) (slotB3 k) := fun {k} hlo hhi hmem ↦ by
      rcases k with ⟨kv, hkv⟩; simp only at hlo hhi
      interval_cases kv <;> simp only [slotB3] <;> first
        | omega
        | exact ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ hmem.2⟩
        | exact ⟨fun _ ↦ hmem.2.1, fun _ ↦ hmem.2.2⟩
        | exact ⟨fun _ ↦ hmem.2.1, fun _ ↦ hmem.2.2.1⟩
        | exact ⟨fun _ ↦ hmem.2, fun hm ↦ absurd hm (by decide)⟩
    rcases eq_of_slotB3 k₁ k₂ hk1l hk1u hk2l hk2u
        (slotMem_disjoint hmono (hs hk1l hk1u h1) (hs hk2l hk2u h2)) with
      rfl | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rfl
    · have hk1_eq : k₁ = 18 := Fin.ext e1; have hk2_eq : k₂ = 19 := Fin.ext e2
      subst hk1_eq; subst hk2_eq; exact absurd h1.2.2.2 (not_lt.mpr h2.2.2.2.le)
    · have hk1_eq : k₁ = 19 := Fin.ext e1; have hk2_eq : k₂ = 18 := Fin.ext e2
      subst hk1_eq; subst hk2_eq; exact absurd h2.2.2.2 (not_lt.mpr h1.2.2.2.le)
  · exact (hd.2.2.2.2.2.2.2.1 hb1 hb2).elim
  · exact (hd.2.2.2.2.2.2.2.2.1 hb1 hb2).elim
  · exact (hd.2.2.1 hb2 hb1).elim
  · exact (hd.2.2.2.2.2.1 hb2 hb1).elim
  · exact (hd.2.2.2.2.2.2.2.1 hb2 hb1).elim
  · -- Band 4
    let b : Fin 3 → WithTop ℝ :=
      ![lambda1Two op μ₁ m₁, min (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m),
        max (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m)]
    have hmono : Monotone b := monotone_of_le_succ fun j hj ↦ by
      have hp2 := (h2c.2.2.2.1 ⟨(hc.1.trans hc.2.1).trans hb1.1, hb1.2⟩).2
      match j with
      | 0 => exact le_min hl12.le hp2.le | 1 => exact min_le_max
    have hs : ∀ {k : Fin 30}, 21 ≤ k.val → k.val < 27 → op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k →
        slotMem b (op.s1In : WithTop ℝ) (slotB4 k) := fun {k} hlo hhi hmem ↦ by
      rcases k with ⟨kv, hkv⟩; simp only at hlo hhi
      interval_cases kv <;> simp only [slotB4] <;> first
        | omega
        | exact ⟨fun _ ↦ hmem.2, fun hm ↦ absurd hm (by decide)⟩
        | exact ⟨fun _ ↦ min_lt_of_left_lt hmem.2.1, fun _ ↦ lt_max_of_lt_right hmem.2.2.1⟩
        | exact ⟨fun _ ↦ min_lt_of_right_lt hmem.2.1, fun _ ↦ lt_max_of_lt_left hmem.2.2⟩
        | exact ⟨fun _ ↦ hmem.2.1, fun _ ↦ hmem.2.2⟩
        | exact ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ hmem.2⟩
    have hslot := slotMem_disjoint hmono (hs hk1l hk1u h1) (hs hk2l hk2u h2)
    rcases eq_of_slotB4 k₁ k₂ hk1l hk1u hk2l hk2u hslot with rfl | hs1_eq
    · rfl
    · have hs2_eq : slotB4 k₂ = 2 := hslot.symm.trans hs1_eq
      by_cases heq : k₁ = k₂
      · exact heq
      · exfalso
        rcases k₁ with ⟨v1, hv1⟩; rcases k₂ with ⟨v2, hv2⟩
        simp only at hk1l hk1u hk2l hk2u
        interval_cases v1 <;> interval_cases v2 <;>
          simp only [slotB4] at hs1_eq hs2_eq <;> try contradiction
        · exact h1.2.2.2.not_gt h2.2.2.2
        · exact h1.2.1.not_gt h2.2.2
        · exact h2.2.2.2.not_gt h1.2.2.2
        · exact h1.2.1.not_gt h2.2.2
        · exact h2.2.2.1.not_gt h1.2.1
        · exact h2.2.2.1.not_gt h1.2.1
  · exact (hd.2.2.2.2.2.2.2.2.2 hb1 hb2).elim
  · exact (hd.2.2.2.1 hb2 hb1).elim
  · exact (hd.2.2.2.2.2.2.1 hb2 hb1).elim
  · exact (hd.2.2.2.2.2.2.2.2.1 hb2 hb1).elim
  · exact (hd.2.2.2.2.2.2.2.2.2 hb2 hb1).elim
  · -- Band 5
    let b : Fin 2 → WithTop ℝ := ![lambda1Two op μ₁ m₁, lambda1One op μ₁ m₁]
    have hmono : Monotone b := monotone_of_le_succ fun j hj ↦ by
      match j with
      | 0 => exact hl12.le
    have hs : ∀ {k : Fin 30}, 27 ≤ k.val → op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k →
        slotMem b (op.s1In : WithTop ℝ) (slotB5 k) := fun {k} hlo hmem ↦ by
      rcases k with ⟨kv, hkv⟩; simp only at hlo
      interval_cases kv <;> simp only [slotB5] <;> first
        | omega
        | exact ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ hmem.2⟩
        | exact ⟨fun _ ↦ hmem.2.1, fun _ ↦ hmem.2.2⟩
        | exact ⟨fun _ ↦ hmem.2, fun hm ↦ absurd hm (by decide)⟩
    exact eq_of_slotB5 k₁ k₂ hk1 hk2 (slotMem_disjoint hmono (hs hk1 h1) (hs hk2 h2))

/-- **Pairwise disjointness** of the 30 operating-diagram regions of `\label{TabRegionCondDO5}`. -/
theorem pairwise_disjoint_regionCondDO5 {sc : StoichCoeffs} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {k₁ k₂ : Fin 30} (hne : k₁ ≠ k₂) {op : SerialOpParams} (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (h1 : op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k₁)
    (h2 : op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k₂) : False :=
  hne (bandDisjointSame h₁ h₂ hr hD hF21_0 hF12_22 h1 h2)

/-- **Plane partition away from `\gamma_0,\dots,\gamma_{15}`**: every operating point
`op` with `r < 1 / 2`, `D < min(r₁ m₁, r₁ μ₂(S₂^m))`, satisfying the cross-reactor intercept
inequalities and lying off the horizontal/vertical boundary curves `\lambda_1^i`, `F_{ij}`,
`\lambda_2^{ij}`, and `\phi_2 = 0` lies in a unique region of `\label{TabRegionCondDO5}`. -/
theorem partition_regionCondDO5 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hs2_ne : (op.s2In : WithTop ℝ) ≠ lambda21Two op μ₂ s₂m ∧
      (op.s2In : WithTop ℝ) ≠ lambda21One op μ₂ s₂m ∧
      (op.s2In : WithTop ℝ) ≠ lambda22One op μ₂ s₂m ∧
      (op.s2In : WithTop ℝ) ≠ lambda22Two op μ₂ s₂m)
    (hs1_ne : (op.s1In : WithTop ℝ) ≠ lambda1Two op μ₁ m₁ ∧
      (op.s1In : WithTop ℝ) ≠ lambda1One op μ₁ m₁ ∧
      (op.s1In : WithTop ℝ) ≠ F11 sc op μ₁ μ₂ m₁ s₂m ∧
      (op.s1In : WithTop ℝ) ≠ F12 sc op μ₁ μ₂ m₁ s₂m ∧
      (op.s1In : WithTop ℝ) ≠ F21 sc op μ₁ μ₂ m₁ s₂m ∧
      (op.s1In : WithTop ℝ) ≠ F22 sc op μ₁ μ₂ m₁ s₂m)
    (hp2_ne : phi2 sc op μ₁ μ₂ m₁ s₂m ≠ (0 : WithBot ℝ)) :
    ∃! k : Fin 30, op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k := by
  have hex : ∃ k : Fin 30, op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k := by
    let bs2 : Fin 4 → WithTop ℝ :=
      ![lambda21Two op μ₂ s₂m, lambda21One op μ₂ s₂m, lambda22One op μ₂ s₂m, lambda22Two op μ₂ s₂m]
    have hbs2 : ∀ p : Fin 4, (op.s2In : WithTop ℝ) ≠ bs2 p := fun p ↦ by
      rcases p with ⟨pv, hpv⟩; interval_cases pv <;> simp [bs2, hs2_ne]
    obtain ⟨⟨j2v, hj2v⟩, hj2⟩ := exists_slotMem bs2 (op.s2In : WithTop ℝ) hbs2
    have hphi2 : phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) ∨
        (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m := lt_or_gt_of_ne hp2_ne
    interval_cases j2v
    · have hb1 : Band1 op μ₂ s₂m := by simpa [bs2] using slotMem_right hj2 0 (by decide) rfl
      let b : Fin 6 → WithTop ℝ :=
        ![lambda1Two op μ₁ m₁, F21 sc op μ₁ μ₂ m₁ s₂m, lambda1One op μ₁ m₁,
          F11 sc op μ₁ μ₂ m₁ s₂m, F12 sc op μ₁ μ₂ m₁ s₂m, F22 sc op μ₁ μ₂ m₁ s₂m]
      obtain ⟨⟨j1v, hj1v⟩, hj1⟩ := exists_slotMem b (op.s1In : WithTop ℝ) fun p ↦ by
        rcases p with ⟨pv, hpv⟩; interval_cases pv <;> simp [b, hs1_ne]
      interval_cases j1v
      · exact ⟨0, ⟨hb1, by simpa [b] using slotMem_right hj1 0 (by decide) rfl⟩⟩
      · exact ⟨1, ⟨hb1, by simpa [b] using slotMem_left hj1 0 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 1 (by decide) rfl⟩⟩
      · exact ⟨2, ⟨hb1, by simpa [b] using slotMem_left hj1 1 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 2 (by decide) rfl⟩⟩
      · exact ⟨3, ⟨hb1, by simpa [b] using slotMem_left hj1 2 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 3 (by decide) rfl⟩⟩
      · exact ⟨4, ⟨hb1, by simpa [b] using slotMem_left hj1 3 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 4 (by decide) rfl⟩⟩
      · rcases hphi2 with hp | hp
        · exact ⟨5, ⟨hb1, by simpa [b] using slotMem_left hj1 4 (by decide) rfl,
            by simpa [b] using slotMem_right hj1 5 (by decide) rfl, hp⟩⟩
        · exact ⟨6, ⟨hb1, by simpa [b] using slotMem_left hj1 4 (by decide) rfl,
            by simpa [b] using slotMem_right hj1 5 (by decide) rfl, hp⟩⟩
      · exact ⟨7, ⟨hb1, by simpa [b] using slotMem_left hj1 5 (by decide) rfl⟩⟩
    · have hb2 : Band2 op μ₂ s₂m :=
        ⟨by simpa [bs2] using slotMem_left hj2 0 (by decide) rfl,
         by simpa [bs2] using slotMem_right hj2 1 (by decide) rfl⟩
      let b : Fin 5 → WithTop ℝ :=
        ![lambda1Two op μ₁ m₁, lambda1One op μ₁ m₁, F11 sc op μ₁ μ₂ m₁ s₂m,
          F12 sc op μ₁ μ₂ m₁ s₂m, F22 sc op μ₁ μ₂ m₁ s₂m]
      obtain ⟨⟨j1v, hj1v⟩, hj1⟩ := exists_slotMem b (op.s1In : WithTop ℝ) fun p ↦ by
        rcases p with ⟨pv, hpv⟩; interval_cases pv <;> simp [b, hs1_ne]
      interval_cases j1v
      · exact ⟨8, ⟨hb2, by simpa [b] using slotMem_right hj1 0 (by decide) rfl⟩⟩
      · exact ⟨9, ⟨hb2, by simpa [b] using slotMem_left hj1 0 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 1 (by decide) rfl⟩⟩
      · exact ⟨10, ⟨hb2, by simpa [b] using slotMem_left hj1 1 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 2 (by decide) rfl⟩⟩
      · exact ⟨11, ⟨hb2, by simpa [b] using slotMem_left hj1 2 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 3 (by decide) rfl⟩⟩
      · rcases hphi2 with hp | hp
        · exact ⟨12, ⟨hb2, by simpa [b] using slotMem_left hj1 3 (by decide) rfl,
            by simpa [b] using slotMem_right hj1 4 (by decide) rfl, hp⟩⟩
        · exact ⟨13, ⟨hb2, by simpa [b] using slotMem_left hj1 3 (by decide) rfl,
            by simpa [b] using slotMem_right hj1 4 (by decide) rfl, hp⟩⟩
      · exact ⟨14, ⟨hb2, by simpa [b] using slotMem_left hj1 4 (by decide) rfl⟩⟩
    · have hb3 : Band3 op μ₂ s₂m :=
        ⟨by simpa [bs2] using slotMem_left hj2 1 (by decide) rfl,
         by simpa [bs2] using slotMem_right hj2 2 (by decide) rfl⟩
      let b : Fin 4 → WithTop ℝ :=
        ![lambda1Two op μ₁ m₁, lambda1One op μ₁ m₁, F12 sc op μ₁ μ₂ m₁ s₂m,
          F22 sc op μ₁ μ₂ m₁ s₂m]
      obtain ⟨⟨j1v, hj1v⟩, hj1⟩ := exists_slotMem b (op.s1In : WithTop ℝ) fun p ↦ by
        rcases p with ⟨pv, hpv⟩; interval_cases pv <;> simp [b, hs1_ne]
      interval_cases j1v
      · exact ⟨15, ⟨hb3, by simpa [b] using slotMem_right hj1 0 (by decide) rfl⟩⟩
      · exact ⟨16, ⟨hb3, by simpa [b] using slotMem_left hj1 0 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 1 (by decide) rfl⟩⟩
      · exact ⟨17, ⟨hb3, by simpa [b] using slotMem_left hj1 1 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 2 (by decide) rfl⟩⟩
      · rcases hphi2 with hp | hp
        · exact ⟨18, ⟨hb3, by simpa [b] using slotMem_left hj1 2 (by decide) rfl,
            by simpa [b] using slotMem_right hj1 3 (by decide) rfl, hp⟩⟩
        · exact ⟨19, ⟨hb3, by simpa [b] using slotMem_left hj1 2 (by decide) rfl,
            by simpa [b] using slotMem_right hj1 3 (by decide) rfl, hp⟩⟩
      · exact ⟨20, ⟨hb3, by simpa [b] using slotMem_left hj1 3 (by decide) rfl⟩⟩
    · have hb4 : Band4 op μ₂ s₂m :=
        ⟨by simpa [bs2] using slotMem_left hj2 2 (by decide) rfl,
         by simpa [bs2] using slotMem_right hj2 3 (by decide) rfl⟩
      let b : Fin 3 → WithTop ℝ :=
        ![lambda1Two op μ₁ m₁, min (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m),
          max (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m)]
      have hbs1 : ∀ p : Fin 3, (op.s1In : WithTop ℝ) ≠ b p := fun p ↦ by
        rcases p with ⟨pv, hpv⟩; interval_cases pv
        · exact hs1_ne.1
        · rcases min_choice (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) with h | h <;>
            simp [b, h, hs1_ne]
        · rcases max_choice (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) with h | h <;>
            simp [b, h, hs1_ne]
      obtain ⟨⟨j1v, hj1v⟩, hj1⟩ := exists_slotMem b (op.s1In : WithTop ℝ) hbs1
      interval_cases j1v
      · exact ⟨26, ⟨hb4, by simpa [b] using slotMem_right hj1 0 (by decide) rfl⟩⟩
      · have hmin : (op.s1In : WithTop ℝ) <
            min (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) := by
          simpa [b] using slotMem_right hj1 1 (by decide) rfl
        obtain ⟨hmin1, hmin2⟩ := lt_min_iff.mp hmin
        exact ⟨25, ⟨hb4, by simpa [b] using slotMem_left hj1 0 (by decide) rfl,
          lt_min hmin1 hmin2⟩⟩
      · have hlo : min (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) <
            (op.s1In : WithTop ℝ) := by
          simpa [b] using slotMem_left hj1 1 (by decide) rfl
        have hhi : (op.s1In : WithTop ℝ) <
            max (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) := by
          simpa [b] using slotMem_right hj1 2 (by decide) rfl
        rcases lt_or_gt_of_ne hs1_ne.2.1 with hs1_lt | hl1_lt
        · have hF22_lt : F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) := by
            by_contra hle
            exact hlo.not_ge (le_min hs1_lt.le (not_lt.mp hle))
          exact ⟨24, ⟨hb4, hF22_lt, hs1_lt⟩⟩
        · have hs1_F22 : (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m := by
            by_contra hle
            exact hhi.not_ge (max_le hl1_lt.le (not_lt.mp hle))
          rcases hphi2 with hp | hp
          · exact ⟨23, ⟨hb4, hl1_lt, hs1_F22, hp⟩⟩
          · exact ⟨22, ⟨hb4, hl1_lt, hs1_F22, hp⟩⟩
      · exact ⟨21, ⟨hb4, by simpa [b] using slotMem_left hj1 2 (by decide) rfl⟩⟩
    · have hb5 : Band5 op μ₂ s₂m := by simpa [bs2] using slotMem_left hj2 3 (by decide) rfl
      let b : Fin 2 → WithTop ℝ := ![lambda1Two op μ₁ m₁, lambda1One op μ₁ m₁]
      obtain ⟨⟨j1v, hj1v⟩, hj1⟩ := exists_slotMem b (op.s1In : WithTop ℝ) fun p ↦ by
        rcases p with ⟨pv, hpv⟩; interval_cases pv <;> simp [b, hs1_ne]
      interval_cases j1v
      · exact ⟨27, ⟨hb5, by simpa [b] using slotMem_right hj1 0 (by decide) rfl⟩⟩
      · exact ⟨28, ⟨hb5, by simpa [b] using slotMem_left hj1 0 (by decide) rfl,
          by simpa [b] using slotMem_right hj1 1 (by decide) rfl⟩⟩
      · exact ⟨29, ⟨hb5, by simpa [b] using slotMem_left hj1 1 (by decide) rfl⟩⟩
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, hk, fun _ hk' ↦ bandDisjointSame h₁ h₂ hr hD hF21_0 hF12_22 hk' hk⟩

/-! ## 2. Unconditional Slice Verification on `TabParamVal` (`r = 1/3`, `D = 17/100`) -/

private lemma tabHaldanePeak_bounds_do5 : 48 < tabHaldanePeak ∧ tabHaldanePeak < 49 := by
  have hp_pos : 0 < tabHaldanePeak := haldanePeak_pos (by norm_num) (by norm_num)
  have hp_sq : tabHaldanePeak ^ 2 = (928 / 100 : ℝ) * 256 :=
    haldanePeak_sq (by norm_num) (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma tabParamVal_DO5_hypotheses {op : SerialOpParams} (hr : op.r = 1 / 3)
    (hD : op.D = 17 / 100) :
    op.r < 1 / 2 ∧ op.D < min (op.r₁ * (6 / 10)) (op.r₁ * tabHaldane tabHaldanePeak) ∧
      ((lambda1Two op tabMonod06 (6 / 10)).untopD 0 +
        (tabStoich.k₁ / tabStoich.k₂) * (lambda21Two op tabHaldane tabHaldanePeak).untopD 0 ≤
          (lambda1One op tabMonod06 (6 / 10)).untopD 0) ∧
      ((lambda1One op tabMonod06 (6 / 10)).untopD 0 +
        (tabStoich.k₁ / tabStoich.k₂) * (lambda22One op tabHaldane tabHaldanePeak).untopD 0 ≤
          (tabStoich.k₁ / tabStoich.k₂) * (lambda22Two op tabHaldane tabHaldanePeak).untopD 0) := by
  have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hr1 : op.r₁ = 1 / 3 := by rw [op.r₁_def, hr]
  have hr2 : op.r₂ = 2 / 3 := by rw [op.r₂_def, hr]; norm_num
  have hD₁ : op.D₁ = 51 / 100 := by rw [op.D₁_def, hD, hr1]; norm_num
  have hD₂ : op.D₂ = 51 / 200 := by rw [op.D₂_def, hD, hr2]; norm_num
  have hpeak_gt : (535 / 1000 : ℝ) < tabHaldane tabHaldanePeak :=
    (by rw [tabHaldane_def, haldaneGrowth_def]; norm_num :
      (535 / 1000 : ℝ) < tabHaldane 49).trans_le (h₂.le_peak (by norm_num))
  have hDm : op.D < min (op.r₁ * (6 / 10)) (op.r₁ * tabHaldane tabHaldanePeak) := by
    refine lt_min ?_ ?_
    · rw [hD, hr1]; norm_num
    · rw [hD, hr1]; linarith
  have h2s : op.D < op.r₂ * tabHaldane tabHaldanePeak := by rw [hD, hr2]; linarith
  have hl11 : lambda1One op tabMonod06 (6 / 10) = ((1207 / 30 : ℝ) : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_coe_eq_iff h₁, hD₁, tabMonod06_def, monodGrowth_def]; norm_num
  have hl12 : lambda1Two op tabMonod06 (6 / 10) = ((1207 / 230 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h₁, hD₂, tabMonod06_def, monodGrowth_def]; norm_num
  have hl11_u : (lambda1One op tabMonod06 (6 / 10)).untopD 0 = 1207 / 30 := by
    rw [hl11, WithTop.untopD_coe]
  have hl12_u : (lambda1Two op tabMonod06 (6 / 10)).untopD 0 = 1207 / 230 := by
    rw [hl12, WithTop.untopD_coe]
  have hl21_2_lt : lambda21Two op tabHaldane tabHaldanePeak < ((5 : ℝ) : WithTop ℝ) := by
    have hap : op.D₂ < tabHaldane 5 := by
      rw [hD₂, tabHaldane_def, haldaneGrowth_def]; norm_num
    exact ((lt_apply_iff_btwn_lambda2 h₂ (by norm_num) op.D₂_pos).mp hap).1
  have hl21_2_u : (lambda21Two op tabHaldane tabHaldanePeak).untopD 0 < 5 := by
    rw [← WithTop.coe_lt_coe, coeUntopDOfNeTop (ne_top_of_lt hl21_2_lt)]; exact hl21_2_lt
  have hl22_1_lt : lambda22One op tabHaldane tabHaldanePeak < ((90 : ℝ) : WithTop ℝ) := by
    have hap : tabHaldane 90 < op.D₁ := by
      rw [hD₁, tabHaldane_def, haldaneGrowth_def]; norm_num
    refine ((apply_lt_iff_not_mem_lambda2 h₂ (by norm_num) op.D₁_pos).mp hap).resolve_left ?_
    refine not_lt_of_gt ((lambda21_lt_s2m h₂ op.D₁_pos (by rw [hD₁]; linarith)).trans ?_)
    exact WithTop.coe_lt_coe.mpr (tabHaldanePeak_bounds_do5.2.trans (by norm_num))
  have hl22_1_u : (lambda22One op tabHaldane tabHaldanePeak).untopD 0 < 90 := by
    rw [← WithTop.coe_lt_coe, coeUntopDOfNeTop (ne_top_of_lt hl22_1_lt)]; exact hl22_1_lt
  have h400_lt_l22_2 : ((400 : ℝ) : WithTop ℝ) < lambda22Two op tabHaldane tabHaldanePeak := by
    have hap : op.D₂ < tabHaldane 400 := by
      rw [hD₂, tabHaldane_def, haldaneGrowth_def]; norm_num
    exact ((lt_apply_iff_btwn_lambda2 h₂ (by norm_num) op.D₂_pos).mp hap).2
  have hl22_2_ne : lambda22Two op tabHaldane tabHaldanePeak ≠ ⊤ :=
    (lambda22Two_ne_top_iff op h₂).mpr h2s.le
  have hl22_2_u : 400 < (lambda22Two op tabHaldane tabHaldanePeak).untopD 0 := by
    rw [← WithTop.coe_lt_coe, coeUntopDOfNeTop hl22_2_ne]; exact h400_lt_l22_2
  have hk : tabStoich.k₁ / tabStoich.k₂ = (4214 / 100 : ℝ) / (1165 / 10) := rfl
  refine ⟨by rw [hr]; norm_num, hDm, ?_, ?_⟩
  · rw [hl12_u, hl11_u, hk]; nlinarith [hl21_2_u]
  · rw [hl11_u, hk]; nlinarith [hl22_1_u, hl22_2_u]

/-- **Unconditional `\label{PropDO-Dfix}` on `TabParamVal`**: for `r = 1/3` and `D = 17/100`,
all 30 regions of `\label{TabRegionCondDO5}` realize their exact `TabRegDOJi` behaviors
unconditionally without extra cross-reactor assumptions. -/
theorem propDO_Dfix_tabParamVal {op : SerialOpParams} (hr : op.r = 1 / 3) (hD : op.D = 17 / 100)
    (k : Fin 30)
    (hop : op ∈ regionCondDO5 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak k) :
    regionBehaviorJi tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
      (regionIndexDO5 k) := by
  obtain ⟨hr', hDm, hF21_0, hF12_0⟩ := tabParamVal_DO5_hypotheses hr hD
  exact propDO_Dfix tabMonod06_isMono tabHaldane_isInhibited hr' hDm hF21_0 hF12_0 k hop

/-- **Unconditional `TabParamVal` disjoint partition** at `r = 1/3`, `D = 17/100` away from
`\gamma_0,\dots,\gamma_{15}`. -/
theorem partition_regionCondDO5_tabParamVal {op : SerialOpParams} (hr : op.r = 1 / 3)
    (hD : op.D = 17 / 100)
    (hs2_ne : (op.s2In : WithTop ℝ) ≠ lambda21Two op tabHaldane tabHaldanePeak ∧
      (op.s2In : WithTop ℝ) ≠ lambda21One op tabHaldane tabHaldanePeak ∧
      (op.s2In : WithTop ℝ) ≠ lambda22One op tabHaldane tabHaldanePeak ∧
      (op.s2In : WithTop ℝ) ≠ lambda22Two op tabHaldane tabHaldanePeak)
    (hs1_ne : (op.s1In : WithTop ℝ) ≠ lambda1Two op tabMonod06 (6 / 10) ∧
      (op.s1In : WithTop ℝ) ≠ lambda1One op tabMonod06 (6 / 10) ∧
      (op.s1In : WithTop ℝ) ≠ F11 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      (op.s1In : WithTop ℝ) ≠ F12 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      (op.s1In : WithTop ℝ) ≠ F21 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      (op.s1In : WithTop ℝ) ≠ F22 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak)
    (hp2_ne : phi2 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ≠ (0 : WithBot ℝ)) :
    ∃! k : Fin 30,
      op ∈ regionCondDO5 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak k := by
  obtain ⟨hr', hDm, hF21_0, hF12_0⟩ := tabParamVal_DO5_hypotheses hr hD
  have hF12_22 := (F12_intercept_lt_of_F12_zero_le tabMonod06_isMono tabHaldane_isInhibited
    hr' hDm hF12_0).le
  exact partition_regionCondDO5 tabMonod06_isMono tabHaldane_isInhibited hr' hDm hF21_0 hF12_22
    hs2_ne hs1_ne hp2_ne

end Papers.arxiv_2408_04984
