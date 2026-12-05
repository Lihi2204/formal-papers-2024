module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, A. N. M Salman,
   Pritta Etriana Putri, "The Locating Rainbow Connection Number of the Edge Corona of a Graph
   with a Complete Graph", arXiv:2410.09304, https://arxiv.org/abs/2410.09304v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09304.Cycles

/-!
# Locating Rainbow Constructions for Edge Corona of Cycles (Regimes 1 and 2)

Master color-ball locating criterion, boundary cases for $n = 2$ ($4 \le m \le 8$), and
upper-bound constructions for Regimes 1 and 2 of Theorem 12 (Section 2.3) from
Ariestha Widyastuty Bustan, A. N. M. Salman, and Pritta Etriana Putri, *The Locating Rainbow
Connection Number of the Edge Corona of a Graph with a Complete Graph* (`arXiv:2410.09304v1`),
under standard Lean axioms.

## Main declarations

* `injective_rainbowCode_of_flareSets`: master upper-bound criterion for `rvcl (C_m ⋄ K_n)` via
  1-neighborhood flare color sets.
* `add_mod_cancel_left`: modular cancellation helper for bounded shifts.
* `rvcl_edgeCorona_cycleGraph_le_regime1`: upper bound `rvcl (C_m ⋄ K_n) ≤ n + 1` when
  `m ≤ n + 1`.
* `rvcl_cycleGraph_seven_two_le`, `rvcl_cycleGraph_eight_two_le`: boundary upper bounds
  `rvcl (C_7 ⋄ K_2) ≤ 4` and `rvcl (C_8 ⋄ K_2) ≤ 4`.
* `rvcl_edgeCorona_cycleGraph_le_regime2`: upper bound
  `rvcl (C_m ⋄ K_n) ≤ max ((m + 1) / 2 + 1) (n + 2)` when `(m + 1) / 2 - 1 ≤ n < m - 1`.

## Source correspondence

All references correspond to compiled `advance.tex`
(`arXiv:2410.09304v1`):
* Section 2.3, Theorem 12 Regimes 1--2 (lines 298--458):
  `rvcl_edgeCorona_cycleGraph_le_regime1`, `rvcl_edgeCorona_cycleGraph_le_regime2`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2410_09304

/-! ### 1. General Master Criterion and Cyclic Subset Lemmas -/

section MasterCriterion

/-- Master upper-bound criterion for `rvcl (C_m ⋄ K_n)` via 1-neighborhood color sets:
if each flare `cycleEdge hm i` receives `n` distinct colors forming `S i`, all `S i` are pairwise
distinct, every `S i` contains both endpoint colors `c (.inl i)` and `c (.inl (shiftFin i 1))`,
and core vertices of the same color have distinct adjacent flare unions `S (prevFin hm u) ∪ S u`,
then `rainbowCode` is injective on `C_m ⋄ K_n`. -/
lemma injective_rainbowCode_of_flareSets {m n K : ℕ} (hm : 3 ≤ m)
    {c : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) → Fin K}
    {S : Fin m → Finset (Fin K)}
    (hS_img : ∀ i : Fin m,
      Finset.univ.image (fun k : Fin n ↦ c (.inr (cycleEdge hm i, k))) = S i)
    (hS_card : ∀ i : Fin m, (S i).card = n)
    (hS_inj : Function.Injective S)
    (hsub : ∀ i : Fin m, c (.inl i) ∈ S i ∧ c (.inl (shiftFin i 1)) ∈ S i)
    (hcore_sep : ∀ u v : Fin m, u ≠ v → c (.inl u) = c (.inl v) →
      S (prevFin hm u) ∪ S u ≠ S (prevFin hm v) ∪ S v) :
    Function.Injective (rainbowCode (edgeCorona (cycleGraph m) (completeGraph (Fin n))) c) := by
  classical
  let G := edgeCorona (cycleGraph m) (completeGraph (Fin n))
  have hball_inr : ∀ (i : Fin m) (k : Fin n),
      ballOneColors G c (.inr (cycleEdge hm i, k)) = S i := fun i k ↦ by
    rw [ballOneColors_edgeCorona_cycleGraph_inr hm hS_img]
    refine Finset.union_eq_left.mpr ?_
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hα'
    · exact (hsub i).1
    · rw [Finset.mem_singleton] at hα'
      exact hα' ▸ (hsub i).2
  have hball_inl : ∀ u : Fin m,
      ballOneColors G c (.inl u) = S (prevFin hm u) ∪ S u :=
    ballOneColors_edgeCorona_cycleGraph_inl hm hS_img hsub
  have hcard_inl : ∀ u : Fin m, n + 1 ≤ (ballOneColors G c (.inl u)).card := fun u ↦ by
    rw [hball_inl u]
    have hne : S (prevFin hm u) ≠ S u := fun h ↦ prevFin_ne hm u (hS_inj h)
    have hss : S u ⊂ S (prevFin hm u) ∪ S u := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_right, fun heq ↦ hne ?_⟩
      have hsub' : S (prevFin hm u) ⊆ S u := heq ▸ Finset.subset_union_left
      exact Finset.eq_of_subset_of_card_le hsub' (by rw [hS_card, hS_card])
    have hlt := Finset.card_lt_card hss
    rw [hS_card] at hlt
    omega
  have hinj_flare : ∀ i : Fin m,
      Function.Injective (fun k : Fin n ↦ c (.inr (cycleEdge hm i, k))) := fun i ↦ by
    have hcard_eq : (Finset.univ.image (fun k : Fin n ↦ c (.inr (cycleEdge hm i, k)))).card =
        (Finset.univ : Finset (Fin n)).card := by
      rw [hS_img, hS_card, Finset.card_univ, Fintype.card_fin]
    exact fun a b hab ↦ Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ a)
      (Finset.mem_univ b) hab
  intro x y hcode
  have hcol : c x = c y := eq_color_of_rainbowCode_eq hcode
  have hball : ballOneColors G c x = ballOneColors G c y :=
    ballOneColors_eq_of_rainbowCode_eq hcode
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      by_contra huv
      have hu_ne_v : u ≠ v := fun h ↦ huv (congrArg Sum.inl h)
      rw [hball_inl u, hball_inl v] at hball
      exact hcore_sep u v hu_ne_v hcol hball
    | inr ew =>
      rcases ew with ⟨e, k⟩
      obtain ⟨i, rfl⟩ := cycleEdge_surjective hm e
      have hc1 := hcard_inl u
      rw [hball, hball_inr i k, hS_card i] at hc1
      omega
  | inr ew₁ =>
    cases y with
    | inl v =>
      rcases ew₁ with ⟨e, k⟩
      obtain ⟨i, rfl⟩ := cycleEdge_surjective hm e
      have hc1 := hcard_inl v
      rw [← hball, hball_inr i k, hS_card i] at hc1
      omega
    | inr ew₂ =>
      rcases ew₁ with ⟨e₁, k₁⟩; rcases ew₂ with ⟨e₂, k₂⟩
      obtain ⟨i₁, rfl⟩ := cycleEdge_surjective hm e₁
      obtain ⟨i₂, rfl⟩ := cycleEdge_surjective hm e₂
      rw [hball_inr i₁ k₁, hball_inr i₂ k₂] at hball
      have hi : i₁ = i₂ := hS_inj hball
      subst hi
      have hk : k₁ = k₂ := hinj_flare i₁ hcol
      subst hk; rfl

/-- Cancellation of `(a + s₁) % K = (a + s₂) % K` when `s₁ < K` and `s₂ < K`. -/
lemma add_mod_cancel_left {K : ℕ} (a : ℕ) {s₁ s₂ : ℕ} (hs₁ : s₁ < K) (hs₂ : s₂ < K)
    (h : (a + s₁) % K = (a + s₂) % K) : s₁ = s₂ := by
  have h1 := Nat.div_add_mod (a + s₁) K
  have h2 := Nat.div_add_mod (a + s₂) K
  rcases lt_trichotomy ((a + s₁) / K) ((a + s₂) / K) with hlt | heq | hgt
  · have : K * ((a + s₁) / K + 1) ≤ K * ((a + s₂) / K) := Nat.mul_le_mul_left K hlt
    nlinarith
  · rw [heq] at h1; omega
  · have : K * ((a + s₂) / K + 1) ≤ K * ((a + s₁) / K) := Nat.mul_le_mul_left K hgt
    nlinarith

private def skipTwoFin {n : ℕ} (a b : Fin (n + 2)) (hab : a < b) (w : Fin n) :
    Fin (n + 2) :=
  Fin.succAbove b (Fin.succAbove ⟨a.1, by omega⟩ w)

private lemma skipTwoFin_castSucc_eq {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    Fin.succAbove b ⟨a.1, by omega⟩ = a := by
  have hlt : (⟨a.1, by omega⟩ : Fin (n + 1)).castSucc < b := hab
  exact (Fin.succAbove_of_castSucc_lt b ⟨a.1, by omega⟩ hlt).trans (Fin.ext rfl)

private lemma skipTwoFin_ne_left {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (w : Fin n) :
    skipTwoFin a b hab w ≠ a := by
  have hne : Fin.succAbove ⟨a.1, by omega⟩ w ≠ ⟨a.1, by omega⟩ := Fin.succAbove_ne _ w
  intro h
  exact hne ((Fin.strictMono_succAbove b).injective (h.trans (skipTwoFin_castSucc_eq hab).symm))

private lemma skipTwoFin_ne_right {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (w : Fin n) :
    skipTwoFin a b hab w ≠ b :=
  Fin.succAbove_ne b _

private lemma image_skipTwoFin {n : ℕ} (a b : Fin (n + 2)) (hab : a < b) :
    Finset.univ.image (skipTwoFin a b hab) = Finset.univ \ {a, b} := by
  ext α
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨skipTwoFin_ne_left hab w, skipTwoFin_ne_right hab w⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hb
    have hya : y ≠ ⟨a.1, by omega⟩ := fun h ↦
      ha (hy.symm.trans (h ▸ skipTwoFin_castSucc_eq hab))
    obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq hya
    exact ⟨w, by simp [skipTwoFin, hw, hy]⟩

private lemma card_sdiff_pair {K : ℕ} {a b : Fin K} (hab : a ≠ b) :
    (Finset.univ \ ({a, b} : Finset (Fin K))).card = K - 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hab]

end MasterCriterion

/-! ### 2. Regime 1: `m = 3` or `4 ≤ m ∧ m - 1 ≤ n` (`rvcl = n + 1`) -/

section Regime1

/-- Upper bound `rvcl (C_m ⋄ K_n) ≤ n + 1` for `3 ≤ m`, `2 ≤ n`, and `m ≤ n + 1`. -/
lemma rvcl_edgeCorona_cycleGraph_le_regime1 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (hmn : m ≤ n + 1) :
    rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) ≤ n + 1 := by
  classical
  let K := n + 1
  have hK : 0 < K := by omega
  let G := edgeCorona (cycleGraph m) (completeGraph (Fin n))
  let c : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) → Fin K := fun x ↦ match x with
    | .inl i => ⟨i.1, by omega⟩
    | .inr (e, k) => ⟨((cycleEdgeEquiv hm).symm e + k.1) % K, Nat.mod_lt _ hK⟩
  have hinj_core : Function.Injective (c ∘ Sum.inl) := fun i j h ↦
    Fin.ext (congrArg (Fin.val : Fin K → ℕ) h)
  have hrvp : IsRainbowVertexColoring G c :=
    isRainbowVertexColoring_edgeCorona_of_injective_inl
      (cycleGraph_connected (by omega : 1 ≤ m)).preconnected hinj_core
  let S : Fin m → Finset (Fin K) := fun i ↦
    Finset.univ.image (fun k : Fin n ↦ (⟨(i.1 + k.1) % K, Nat.mod_lt _ hK⟩ : Fin K))
  have hS_img : ∀ i : Fin m,
      Finset.univ.image (fun k : Fin n ↦ c (.inr (cycleEdge hm i, k))) = S i := fun i ↦ by
    have hsymm : (cycleEdgeEquiv hm).symm (cycleEdge hm i) = i :=
      (cycleEdgeEquiv hm).symm_apply_apply i
    ext α
    simp only [S, c, hsymm, Finset.mem_image, Finset.mem_univ, true_and]
  have hS_card : ∀ i : Fin m, (S i).card = n := fun i ↦ by
    dsimp only [S]
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro k₁ k₂ hk
    exact Fin.ext (add_mod_cancel_left i.1 (by omega) (by omega) (congrArg Fin.val hk))
  have hS_compl : ∀ i : Fin m,
      S i = Finset.univ \ {⟨(i.1 + n) % K, Nat.mod_lt _ hK⟩} := fun i ↦ by
    refine Finset.eq_of_subset_of_card_le (fun α hα ↦ ?_) ?_
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hα
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, fun h_eq ↦ ?_⟩
      have hk := add_mod_cancel_left i.1 (by omega : k.1 < K) (by omega : n < K)
        (congrArg Fin.val h_eq)
      omega
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton, hS_card]
      omega
  have hS_inj : Function.Injective S := fun i₁ i₂ h12 ↦ by
    have h1 := congrArg (fun T ↦ Finset.univ \ T) h12
    rw [hS_compl i₁, hS_compl i₂, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _),
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), Finset.singleton_inj] at h1
    have hmod : (n + i₁.1) % K = (n + i₂.1) % K := by
      simpa [Nat.add_comm] using congrArg Fin.val h1
    exact Fin.ext (add_mod_cancel_left n (by omega) (by omega) hmod)
  have hsub : ∀ i : Fin m, c (.inl i) ∈ S i ∧ c (.inl (shiftFin i 1)) ∈ S i := fun i ↦ by
    refine ⟨Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩, ?_⟩
    · ext; simp [c, Nat.mod_eq_of_lt (by omega : i.1 < K)]
    · rw [hS_compl i, Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, fun h_eq ↦ ?_⟩
      have hv : (i.1 + 1) % m = (i.1 + n) % K := congrArg Fin.val h_eq
      have hi := i.2
      by_cases hlast : i.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlast] at hv
        have h1 : (i.1 + 1) % K = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hk := add_mod_cancel_left i.1 (by omega : 1 < K) (by omega : n < K) (h1.trans hv)
        omega
      · have him : i.1 + 1 = m := by omega
        rw [him, Nat.mod_self] at hv
        have hin_lt : m - 1 + n < 2 * K := by omega
        rw [show i.1 = m - 1 by omega, mod_lt_two_mul hin_lt] at hv
        split_ifs at hv <;> omega
  refine rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c, hrvp,
    injective_rainbowCode_of_flareSets hm hS_img hS_card hS_inj hsub fun u v huv hcol ↦ ?_⟩
  exact (huv (hinj_core hcol)).elim

end Regime1

/-! ### 3. Small Boundary Cases for `n = 2` (`m ∈ {4, 5, 6, 7, 8}`, `K = 4`) -/

section SmallCasesTwo

private def cycleCoronaFin (m n : ℕ) (hm : 3 ≤ m) :
    SimpleGraph (Fin m ⊕ (Fin m × Fin n)) where
  Adj
    | .inl u, .inl v => v = shiftFin u 1 ∨ u = shiftFin v 1
    | .inl u, .inr ik => u = ik.1 ∨ u = shiftFin ik.1 1
    | .inr ik, .inl u => u = ik.1 ∨ u = shiftFin ik.1 1
    | .inr ik₁, .inr ik₂ => ik₁.1 = ik₂.1 ∧ ik₁.2 ≠ ik₂.2
  symm.symm
    | .inl _, .inl _ => Or.symm
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩
  loopless.irrefl
    | .inl u => fun h ↦ by
      have hu := u.2
      rcases h with h | h <;> have hv := congrArg Fin.val h <;> rw [val_shiftFin] at hv <;>
        rw [mod_lt_two_mul (by omega)] at hv <;> split_ifs at hv <;> omega
    | .inr _ => fun ⟨_, h⟩ ↦ h rfl

private def cycleCoronaFinAdjBool (m n : ℕ) :
    (Fin m ⊕ (Fin m × Fin n)) → (Fin m ⊕ (Fin m × Fin n)) → Bool
  | .inl u, .inl v => decide (v = shiftFin u 1 ∨ u = shiftFin v 1)
  | .inl u, .inr ik => decide (u = ik.1 ∨ u = shiftFin ik.1 1)
  | .inr ik, .inl u => decide (u = ik.1 ∨ u = shiftFin ik.1 1)
  | .inr ik₁, .inr ik₂ => decide (ik₁.1 = ik₂.1 ∧ ik₁.2 ≠ ik₂.2)

private lemma cycleCoronaFinAdjBool_eq_true_iff {m n : ℕ} (hm : 3 ≤ m)
    (x y : Fin m ⊕ (Fin m × Fin n)) :
    cycleCoronaFinAdjBool m n x y = true ↔ (cycleCoronaFin m n hm).Adj x y := by
  cases x <;> cases y <;> simp [cycleCoronaFinAdjBool, cycleCoronaFin]

private noncomputable def cycleCoronaFinIso {m n : ℕ} (hm : 3 ≤ m) :
    cycleCoronaFin m n hm ≃g edgeCorona (cycleGraph m) (completeGraph (Fin n)) where
  toEquiv := (Equiv.refl (Fin m)).sumCongr ((cycleEdgeEquiv hm).prodCongr (Equiv.refl (Fin n)))
  map_rel_iff' {x y} := by
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        change (cycleGraph m).Adj u v ↔ v = shiftFin u 1 ∨ u = shiftFin v 1
        exact ⟨eq_shiftFin_one_or_eq_shiftFin_one hm,
          fun h ↦ h.elim (fun hv ↦ hv ▸ cycleGraph_adj_shiftFin_one hm u)
            (fun hu ↦ hu ▸ (cycleGraph_adj_shiftFin_one hm v).symm)⟩
      | inr ik =>
        change u ∈ (cycleEdgeEquiv hm ik.1).1 ↔ u = ik.1 ∨ u = shiftFin ik.1 1
        exact mem_cycleEdge_iff hm u ik.1
    | inr ik₁ =>
      cases y with
      | inl v =>
        change v ∈ (cycleEdgeEquiv hm ik₁.1).1 ↔ v = ik₁.1 ∨ v = shiftFin ik₁.1 1
        exact mem_cycleEdge_iff hm v ik₁.1
      | inr ik₂ =>
        change (cycleEdgeEquiv hm ik₁.1 = cycleEdgeEquiv hm ik₂.1 ∧ ik₁.2 ≠ ik₂.2) ↔
          ik₁.1 = ik₂.1 ∧ ik₁.2 ≠ ik₂.2
        rw [(cycleEdgeEquiv hm).injective.eq_iff]

private def allVertsList (m n : ℕ) : List (Fin m ⊕ (Fin m × Fin n)) :=
  (List.finRange m).map Sum.inl ++
    (List.finRange m).flatMap fun i ↦ (List.finRange n).map fun k ↦ Sum.inr (i, k)

private lemma mem_allVertsList {m n : ℕ} (x : Fin m ⊕ (Fin m × Fin n)) :
    x ∈ allVertsList m n := by
  cases x with
  | inl u =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
  | inr ik =>
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨ik.1, List.mem_finRange ik.1, ?_⟩)
    exact List.mem_map.mpr ⟨ik.2, List.mem_finRange ik.2, rfl⟩

private def ballOneCodeList {m n K : ℕ} (c : Fin m ⊕ (Fin m × Fin n) → Fin K)
    (x : Fin m ⊕ (Fin m × Fin n)) : Fin K × List Bool :=
  (c x, (List.finRange K).map fun α ↦
    decide (c x = α) || (allVertsList m n).any fun z ↦
      decide (c z = α) && cycleCoronaFinAdjBool m n x z)

private lemma injOn_of_nodup_map_list {α β : Type*} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: l, hnd, x, hx, y, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact (hnd.1 (List.mem_map.mpr ⟨y, hy, hxy.symm⟩)).elim
    · exact (hnd.1 (List.mem_map.mpr ⟨x, hx, hxy⟩)).elim
    · exact injOn_of_nodup_map_list hnd.2 x hx y hy hxy

private lemma ballOneCodeList_eq_of_rainbowCode_eq {m n K : ℕ} (hm : 3 ≤ m)
    {c : Fin m ⊕ (Fin m × Fin n) → Fin K} {x y : Fin m ⊕ (Fin m × Fin n)}
    (hcode : rainbowCode (cycleCoronaFin m n hm) c x =
      rainbowCode (cycleCoronaFin m n hm) c y) :
    ballOneCodeList c x = ballOneCodeList c y := by
  have hcol := eq_color_of_rainbowCode_eq hcode
  have hball := ballOneColors_eq_of_rainbowCode_eq hcode
  dsimp only [ballOneCodeList]
  refine Prod.ext hcol (List.map_congr_left fun α _ ↦ ?_)
  have hiff : α ∈ ballOneColors (cycleCoronaFin m n hm) c x ↔
      α ∈ ballOneColors (cycleCoronaFin m n hm) c y := by rw [hball]
  rw [mem_ballOneColors_iff, mem_ballOneColors_iff] at hiff
  have hb : ∀ w : Fin m ⊕ (Fin m × Fin n),
      (decide (c w = α) || (allVertsList m n).any fun z ↦
        decide (c z = α) && cycleCoronaFinAdjBool m n w z) = true ↔
      c w = α ∨ ∃ z, c z = α ∧ (cycleCoronaFin m n hm).Adj w z := fun w ↦ by
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      cycleCoronaFinAdjBool_eq_true_iff hm]
    exact ⟨fun h ↦ h.imp_right fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩,
      fun h ↦ h.imp_right fun ⟨z, hz⟩ ↦ ⟨z, mem_allVertsList z, hz⟩⟩
  exact Bool.eq_iff_iff.mpr ((hb x).trans (hiff.trans (hb y).symm))

private lemma isLocating_of_nodup_ballOneCodeList {m n K : ℕ} (hm : 3 ≤ m)
    {c : Fin m ⊕ (Fin m × Fin n) → Fin K}
    (hnd : ((allVertsList m n).map (ballOneCodeList c)).Nodup) :
    Function.Injective (rainbowCode (cycleCoronaFin m n hm) c) :=
  fun x y hcode ↦ injOn_of_nodup_map_list hnd x (mem_allVertsList x) y (mem_allVertsList y)
    (ballOneCodeList_eq_of_rainbowCode_eq hm hcode)

private lemma rvcl_le_of_cycleCoronaFin_mod {m n K : ℕ} (hm : 4 ≤ m) (hK : (m + 1) / 2 ≤ K)
    {c : Fin m ⊕ (Fin m × Fin n) → Fin K}
    (hc : ∀ i : Fin m,
      c (.inl i) = ⟨i.1 % ((m + 1) / 2), Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hK⟩)
    (hnd : ((allVertsList m n).map (ballOneCodeList c)).Nodup) :
    rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) ≤ K := by
  have hm3 : 3 ≤ m := by omega
  let e := cycleCoronaFinIso (n := n) hm3
  have hrvp' : IsRainbowVertexColoring (edgeCorona (cycleGraph m) (completeGraph (Fin n)))
      (c ∘ e.symm) :=
    isRainbowVertexColoring_edgeCorona_cycleGraph_of_mod hm hK _ fun i ↦ hc i
  have hrvp : IsRainbowVertexColoring (cycleCoronaFin m n hm3) c := by
    have hcomp : (c ∘ e.symm) ∘ e = c := by ext x; simp
    exact hcomp ▸ (Iso.isRainbowVertexColoring_comp_iff e).mpr hrvp'
  rw [← Iso.rvcl_eq e]
  exact rvcl_le_of_hasLocatingRainbowColoring
    ⟨by omega, c, hrvp, isLocating_of_nodup_ballOneCodeList hm3 hnd⟩

private def col42 : Fin 4 ⊕ (Fin 4 × Fin 2) → Fin 4
  | .inl i => i
  | .inr (0, 0) => 0 | .inr (0, 1) => 1
  | .inr (1, 0) => 0 | .inr (1, 1) => 2
  | .inr (2, 0) => 0 | .inr (2, 1) => 1
  | .inr (3, 0) => 0 | .inr (3, 1) => 3

private def col52 : Fin 5 ⊕ (Fin 5 × Fin 2) → Fin 4
  | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 0 | .inl 4 => 1
  | .inr (0, 0) => 0 | .inr (0, 1) => 1
  | .inr (1, 0) => 1 | .inr (1, 1) => 2
  | .inr (2, 0) => 0 | .inr (2, 1) => 2
  | .inr (3, 0) => 2 | .inr (3, 1) => 3
  | .inr (4, 0) => 1 | .inr (4, 1) => 3

private def col62 : Fin 6 ⊕ (Fin 6 × Fin 2) → Fin 4
  | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 0 | .inl 4 => 1 | .inl 5 => 3
  | .inr (0, 0) => 0 | .inr (0, 1) => 1
  | .inr (1, 0) => 0 | .inr (1, 1) => 2
  | .inr (2, 0) => 0 | .inr (2, 1) => 3
  | .inr (3, 0) => 1 | .inr (3, 1) => 3
  | .inr (4, 0) => 1 | .inr (4, 1) => 2
  | .inr (5, 0) => 0 | .inr (5, 1) => 3

private def col72 : Fin 7 ⊕ (Fin 7 × Fin 2) → Fin 4
  | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3
  | .inl 4 => 0 | .inl 5 => 1 | .inl 6 => 2
  | .inr (0, 0) => 0 | .inr (0, 1) => 1
  | .inr (1, 0) => 1 | .inr (1, 1) => 2
  | .inr (2, 0) => 1 | .inr (2, 1) => 3
  | .inr (3, 0) => 0 | .inr (3, 1) => 3
  | .inr (4, 0) => 1 | .inr (4, 1) => 3
  | .inr (5, 0) => 0 | .inr (5, 1) => 2
  | .inr (6, 0) => 0 | .inr (6, 1) => 3

private def col82 : Fin 8 ⊕ (Fin 8 × Fin 2) → Fin 4
  | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3
  | .inl 4 => 0 | .inl 5 => 1 | .inl 6 => 2 | .inl 7 => 3
  | .inr (0, 0) => 0 | .inr (0, 1) => 1
  | .inr (1, 0) => 0 | .inr (1, 1) => 2
  | .inr (2, 0) => 1 | .inr (2, 1) => 3
  | .inr (3, 0) => 0 | .inr (3, 1) => 2
  | .inr (4, 0) => 1 | .inr (4, 1) => 3
  | .inr (5, 0) => 1 | .inr (5, 1) => 2
  | .inr (6, 0) => 2 | .inr (6, 1) => 3
  | .inr (7, 0) => 0 | .inr (7, 1) => 3

private lemma rvcl_cycleGraph_four_two_le :
    rvcl (edgeCorona (cycleGraph 4) (completeGraph (Fin 2))) ≤ 4 := by
  let e := cycleCoronaFinIso (n := 2) (by decide : 3 ≤ 4)
  have hrvp' : IsRainbowVertexColoring (edgeCorona (cycleGraph 4) (completeGraph (Fin 2)))
      (col42 ∘ e.symm) :=
    isRainbowVertexColoring_edgeCorona_of_injective_inl
      (cycleGraph_connected (by decide)).preconnected fun i j h ↦ h
  have hrvp : IsRainbowVertexColoring (cycleCoronaFin 4 2 (by decide)) col42 := by
    have hcomp : (col42 ∘ e.symm) ∘ e = col42 := by ext x; simp
    exact hcomp ▸ (Iso.isRainbowVertexColoring_comp_iff e).mpr hrvp'
  rw [← Iso.rvcl_eq e]
  exact rvcl_le_of_hasLocatingRainbowColoring
    ⟨by decide, col42, hrvp, isLocating_of_nodup_ballOneCodeList (by decide) (by decide)⟩

private lemma rvcl_cycleGraph_five_two_le :
    rvcl (edgeCorona (cycleGraph 5) (completeGraph (Fin 2))) ≤ 4 :=
  rvcl_le_of_cycleCoronaFin_mod (by decide) (by decide) (c := col52)
    (fun i ↦ by fin_cases i <;> rfl) (by decide)

private def hasRvpBool62 : Bool :=
  (allVertsList 6 2).all fun x ↦ (allVertsList 6 2).all fun y ↦
    decide (x = y) || cycleCoronaFinAdjBool 6 2 x y ||
      ((allVertsList 6 2).any fun z ↦
        cycleCoronaFinAdjBool 6 2 x z && cycleCoronaFinAdjBool 6 2 z y) ||
      ((allVertsList 6 2).any fun a ↦ (allVertsList 6 2).any fun b ↦
        cycleCoronaFinAdjBool 6 2 x a && cycleCoronaFinAdjBool 6 2 a b &&
          cycleCoronaFinAdjBool 6 2 b y && decide (col62 a ≠ col62 b)) ||
      ((List.finRange 6).any fun i₁ ↦ (List.finRange 6).any fun i₂ ↦
        (List.finRange 6).any fun i₃ ↦
          cycleCoronaFinAdjBool 6 2 x (.inl i₁) &&
            cycleCoronaFinAdjBool 6 2 (.inl i₁) (.inl i₂) &&
            cycleCoronaFinAdjBool 6 2 (.inl i₂) (.inl i₃) &&
            cycleCoronaFinAdjBool 6 2 (.inl i₃) y &&
            decide (col62 (.inl i₁) ≠ col62 (.inl i₂) ∧
              col62 (.inl i₁) ≠ col62 (.inl i₃) ∧
              col62 (.inl i₂) ≠ col62 (.inl i₃)))

private lemma rvcl_cycleGraph_six_two_le :
    rvcl (edgeCorona (cycleGraph 6) (completeGraph (Fin 2))) ≤ 4 := by
  let G₆ := cycleCoronaFin 6 2 (by decide)
  let e := cycleCoronaFinIso (n := 2) (by decide : 3 ≤ 6)
  have hbool : hasRvpBool62 = true := by decide
  have hrvp : IsRainbowVertexColoring G₆ col62 := by
    rw [isRainbowVertexColoring_iff_exists_walk]
    intro x y
    have hxy := List.all_eq_true.mp (List.all_eq_true.mp hbool x (mem_allVertsList x))
      y (mem_allVertsList y)
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      cycleCoronaFinAdjBool_eq_true_iff (by decide : 3 ≤ 6)] at hxy
    rcases hxy with (((rfl | hadj) | ⟨z, _, hxz, hzy⟩) |
        ⟨a, _, b, _, ⟨⟨hxa, hab⟩, hby⟩, hcol⟩) |
        ⟨i₁, _, i₂, _, i₃, _, ⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, hc12, hc13, hc23⟩
    · exact ⟨Walk.nil, isRainbowVertexWalk_nil col62⟩
    · exact ⟨hadj.toWalk, isRainbowVertexWalk_toWalk hadj col62⟩
    · exact ⟨Walk.cons hxz (Walk.cons hzy Walk.nil),
        isRainbowVertexWalk_cons_cons_nil hxz hzy col62⟩
    · refine ⟨Walk.cons hxa (Walk.cons hab (Walk.cons hby Walk.nil)), ?_⟩
      rw [isRainbowVertexWalk_iff, Walk.internalVertices_def]
      simp [hcol]
    · refine ⟨Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil))), ?_⟩
      rw [isRainbowVertexWalk_iff, Walk.internalVertices_def]
      simp [hc12, hc13, hc23]
  rw [← Iso.rvcl_eq e]
  exact rvcl_le_of_hasLocatingRainbowColoring
    ⟨by decide, col62, hrvp, isLocating_of_nodup_ballOneCodeList (by decide) (by decide)⟩

/-- Boundary upper bound `rvcl (C_7 ⋄ K_2) ≤ 4`. -/
lemma rvcl_cycleGraph_seven_two_le :
    rvcl (edgeCorona (cycleGraph 7) (completeGraph (Fin 2))) ≤ 4 :=
  rvcl_le_of_cycleCoronaFin_mod (by decide) (by decide) (c := col72)
    (fun i ↦ by fin_cases i <;> rfl) (by decide)

/-- Boundary upper bound `rvcl (C_8 ⋄ K_2) ≤ 4`. -/
lemma rvcl_cycleGraph_eight_two_le :
    rvcl (edgeCorona (cycleGraph 8) (completeGraph (Fin 2))) ≤ 4 :=
  rvcl_le_of_cycleCoronaFin_mod (by decide) (by decide) (c := col82)
    (fun i ↦ by fin_cases i <;> rfl) (by decide)

end SmallCasesTwo

/-! ### 4. Regime 2: `4 ≤ m` and `(m + 1) / 2 - 1 ≤ n < m - 1` (`rvcl = n + 2`) -/

section Regime2

private def missPairR2 {m n : ℕ} (i : Fin m) : ℕ × ℕ :=
  let R := (m + 1) / 2
  let star := n + 1
  if R = 3 then
    if i.1 < m - R then ((i.1 + 2) % 3, star)
    else if i.1 < m - 1 then ((i.1 + 2) % 3, 3)
    else (3, star)
  else
    if i.1 < m - R then ((i.1 + 2) % R, star)
    else if i.1 < m - 1 then
      let a := (i.1 + 2) % R
      let b := (i.1 + 3) % R
      if a < b then (a, b) else (b, a)
    else if m % 2 = 0 then (1, 2)
    else (1, star)

private lemma missPairR2_spec {m n : ℕ} (hm : 5 ≤ m) (hn : 3 ≤ n)
    (hlo : (m + 1) / 2 - 1 ≤ n) (i : Fin m) :
    (missPairR2 (n := n) i).1 < (missPairR2 (n := n) i).2 ∧
      (missPairR2 (n := n) i).2 < n + 2 := by
  have hi := i.2
  dsimp only [missPairR2]
  split_ifs with hR3 h1 h2 h1' h2' hlt hm_even
  · exact ⟨by have := Nat.mod_lt (i.1 + 2) (by decide : 0 < 3); omega, by omega⟩
  · exact ⟨by have := Nat.mod_lt (i.1 + 2) (by decide : 0 < 3); omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · have hmod := Nat.mod_lt (i.1 + 2) (by omega : 0 < (m + 1) / 2)
    exact ⟨by omega, by omega⟩
  · have hmod := Nat.mod_lt (i.1 + 3) (by omega : 0 < (m + 1) / 2)
    exact ⟨hlt, by omega⟩
  · have hmod2 := Nat.mod_lt (i.1 + 2) (by omega : 0 < (m + 1) / 2)
    have hmod3 := Nat.mod_lt (i.1 + 3) (by omega : 0 < (m + 1) / 2)
    have hne : (i.1 + 2) % ((m + 1) / 2) ≠ (i.1 + 3) % ((m + 1) / 2) := fun heq ↦ by
      have h := add_mod_cancel_left (i.1 + 2) (by omega : 0 < (m + 1) / 2)
        (by omega : 1 < (m + 1) / 2) (by simpa [Nat.add_assoc] using heq)
      omega
    exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

private def missSetR2 {m n : ℕ} (hm : 5 ≤ m) (hn : 3 ≤ n)
    (hlo : (m + 1) / 2 - 1 ≤ n) (i : Fin m) : Finset (Fin (n + 2)) :=
  let sp := missPairR2_spec hm hn hlo i
  {⟨(missPairR2 (n := n) i).1, by omega⟩, ⟨(missPairR2 (n := n) i).2, sp.2⟩}

private lemma missSetR2_eq_val {m n : ℕ} (hm : 5 ≤ m) (hn : 3 ≤ n)
    (hlo : (m + 1) / 2 - 1 ≤ n) (i : Fin m) (α : Fin (n + 2)) :
    α ∈ missSetR2 hm hn hlo i ↔
      let R := (m + 1) / 2
      let star := n + 1
      if R = 3 then
        if i.1 < m - R then α.1 = (i.1 + 2) % 3 ∨ α.1 = star
        else if i.1 < m - 1 then α.1 = (i.1 + 2) % 3 ∨ α.1 = 3
        else α.1 = 3 ∨ α.1 = star
      else
        if i.1 < m - R then α.1 = (i.1 + 2) % R ∨ α.1 = star
        else if i.1 < m - 1 then α.1 = (i.1 + 2) % R ∨ α.1 = (i.1 + 3) % R
        else if m % 2 = 0 then α.1 = 1 ∨ α.1 = 2
        else α.1 = 1 ∨ α.1 = star := by
  simp only [missSetR2, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  dsimp only [missPairR2]
  split_ifs <;> dsimp only <;> tauto

private lemma adj_pair_mod_eq {R x y : ℕ} (hR : 4 ≤ R)
    (h : ∀ z : ℕ, z < R → (z = x % R ∨ z = (x + 1) % R ↔ z = y % R ∨ z = (y + 1) % R)) :
    x % R = y % R := by
  have hx := (h (x % R) (Nat.mod_lt _ (by omega))).mp (Or.inl rfl)
  have hx1 := (h ((x + 1) % R) (Nat.mod_lt _ (by omega))).mp (Or.inr rfl)
  rcases hx with hx_eq | hx_sh
  · exact hx_eq
  · rcases hx1 with hx1_eq | hx1_sh
    · exfalso
      have hstep : (y + 2) % R = y % R := by
        calc (y + 2) % R = ((y + 1) + 1) % R := by ring_nf
          _ = ((y + 1) % R + 1) % R := by rw [Nat.mod_add_mod]
          _ = (x % R + 1) % R := by rw [← hx_sh]
          _ = (x + 1) % R := by rw [Nat.mod_add_mod]
          _ = y % R := hx1_eq
      have hc := add_mod_cancel_left y (by omega : 2 < R) (by omega : 0 < R)
        (by simpa using hstep)
      omega
    · have h2 : (1 + x % R) % R = (1 + y % R) % R := by
        simpa [Nat.mod_add_mod, Nat.add_comm] using hx1_sh
      exact add_mod_cancel_left 1 (Nat.mod_lt x (by omega)) (Nat.mod_lt y (by omega)) h2

private lemma missSetR2_injective {m n : ℕ} (hm : 5 ≤ m) (hn : 3 ≤ n)
    (hlo : (m + 1) / 2 - 1 ≤ n) (hhi : n < m - 1) :
    Function.Injective (missSetR2 hm hn hlo) := by
  intro i j hij
  have hmem : ∀ (x : ℕ) (hx : x < n + 2),
      ((⟨x, hx⟩ : Fin (n + 2)) ∈ missSetR2 hm hn hlo i ↔
       (⟨x, hx⟩ : Fin (n + 2)) ∈ missSetR2 hm hn hlo j) :=
    fun _ _ ↦ by rw [hij]
  have hi := i.2; have hj := j.2
  by_cases hR3 : (m + 1) / 2 = 3
  · have hm56 : m = 5 ∨ m = 6 := by omega
    have htest : ∀ x : ℕ, x < n + 2 →
        ((if i.1 < m - 3 then x = (i.1 + 2) % 3 ∨ x = n + 1
          else if i.1 < m - 1 then x = (i.1 + 2) % 3 ∨ x = 3
          else x = 3 ∨ x = n + 1) ↔
         (if j.1 < m - 3 then x = (j.1 + 2) % 3 ∨ x = n + 1
          else if j.1 < m - 1 then x = (j.1 + 2) % 3 ∨ x = 3
          else x = 3 ∨ x = n + 1)) := by
      intro x hx
      have h := hmem x hx
      rw [missSetR2_eq_val, missSetR2_eq_val] at h
      simpa only [hR3, ↓reduceIte] using h
    have hstar := htest (n + 1) (by omega)
    have h3 := htest 3 (by omega)
    have hmod_i := htest ((i.1 + 2) % 3)
      (by have := Nat.mod_lt (i.1 + 2) (by decide : 0 < 3); omega)
    split_ifs at hstar h3 hmod_i <;> refine Fin.ext ?_ <;> omega
  · have hR4 : 4 ≤ (m + 1) / 2 := by omega
    have hR_le : (m + 1) / 2 ≤ n + 1 := by omega
    have htest : ∀ x : ℕ, x < n + 2 →
        ((if i.1 < m - (m + 1) / 2 then x = (i.1 + 2) % ((m + 1) / 2) ∨ x = n + 1
          else if i.1 < m - 1 then
            x = (i.1 + 2) % ((m + 1) / 2) ∨ x = (i.1 + 3) % ((m + 1) / 2)
          else if m % 2 = 0 then x = 1 ∨ x = 2
          else x = 1 ∨ x = n + 1) ↔
         (if j.1 < m - (m + 1) / 2 then x = (j.1 + 2) % ((m + 1) / 2) ∨ x = n + 1
          else if j.1 < m - 1 then
            x = (j.1 + 2) % ((m + 1) / 2) ∨ x = (j.1 + 3) % ((m + 1) / 2)
          else if m % 2 = 0 then x = 1 ∨ x = 2
          else x = 1 ∨ x = n + 1)) := by
      intro x hx
      have h := hmem x hx
      rw [missSetR2_eq_val, missSetR2_eq_val] at h
      simpa only [hR3, ↓reduceIte] using h
    have hstar := htest (n + 1) (by omega)
    have hstar_iff : ∀ k : Fin m,
        ((if k.1 < m - (m + 1) / 2 then
            n + 1 = (k.1 + 2) % ((m + 1) / 2) ∨ n + 1 = n + 1
          else if k.1 < m - 1 then
            n + 1 = (k.1 + 2) % ((m + 1) / 2) ∨ n + 1 = (k.1 + 3) % ((m + 1) / 2)
          else if m % 2 = 0 then n + 1 = 1 ∨ n + 1 = 2
          else n + 1 = 1 ∨ n + 1 = n + 1) ↔
          (k.1 < m - (m + 1) / 2 ∨ (k.1 = m - 1 ∧ m % 2 = 1))) := fun k ↦ by
      have hk := k.2
      have hm2 := Nat.mod_lt (k.1 + 2) (by omega : 0 < (m + 1) / 2)
      have hm3 := Nat.mod_lt (k.1 + 3) (by omega : 0 < (m + 1) / 2)
      split_ifs <;> omega
    have hsame_star : (i.1 < m - (m + 1) / 2 ∨ (i.1 = m - 1 ∧ m % 2 = 1)) ↔
        (j.1 < m - (m + 1) / 2 ∨ (j.1 = m - 1 ∧ m % 2 = 1)) :=
      (hstar_iff i).symm.trans (hstar.trans (hstar_iff j))
    by_cases hsi : i.1 < m - (m + 1) / 2 ∨ (i.1 = m - 1 ∧ m % 2 = 1)
    · have hsj := hsame_star.mp hsi
      have h1 := htest 1 (by omega)
      have hmi_lt : (i.1 + 2) % ((m + 1) / 2) < (m + 1) / 2 :=
        Nat.mod_lt (i.1 + 2) (by omega)
      have hmi := htest ((i.1 + 2) % ((m + 1) / 2)) (by omega)
      have hi2_ne1 : ∀ k : ℕ, k < m - (m + 1) / 2 → m % 2 = 1 →
          (k + 2) % ((m + 1) / 2) ≠ 1 := fun k hk hodd ↦ by
        have hk_lt : k + 2 ≤ (m + 1) / 2 := by omega
        rcases eq_or_lt_of_le hk_lt with heq | hlt
        · rw [heq, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt hlt]; omega
      rcases hsi with hi_lo | ⟨hi_end, hodd⟩ <;> rcases hsj with hj_lo | ⟨hj_end, hodd'⟩
      · simp only [hi_lo, hj_lo, ↓reduceIte] at hmi
        have hmi_l := hmi.mp (Or.inl trivial)
        have hm_eq : (i.1 + 2) % ((m + 1) / 2) = (j.1 + 2) % ((m + 1) / 2) := by omega
        have hc := add_mod_cancel_left 2 (by omega : i.1 < (m + 1) / 2)
          (by omega : j.1 < (m + 1) / 2) (by simpa [Nat.add_comm] using hm_eq)
        exact Fin.ext hc
      · exfalso
        have hnot1 := hi2_ne1 i.1 hi_lo hodd'
        simp only [hi_lo, show ¬ j.1 < m - (m + 1) / 2 by omega, show ¬ j.1 < m - 1 by omega,
          show ¬ m % 2 = 0 by omega, ↓reduceIte] at h1
        have h1r := h1.mpr (Or.inl trivial)
        exact hnot1 (by omega)
      · exfalso
        have hnot1 := hi2_ne1 j.1 hj_lo hodd
        simp only [hj_lo, show ¬ i.1 < m - (m + 1) / 2 by omega, show ¬ i.1 < m - 1 by omega,
          show ¬ m % 2 = 0 by omega, ↓reduceIte] at h1
        have h1l := h1.mp (Or.inl trivial)
        exact hnot1 (by omega)
      · exact Fin.ext (by omega)
    · have hsj : ¬ (j.1 < m - (m + 1) / 2 ∨ (j.1 = m - 1 ∧ m % 2 = 1)) :=
        fun h ↦ hsi (hsame_star.mpr h)
      have hpair_form : ∀ k : Fin m,
          ¬ (k.1 < m - (m + 1) / 2 ∨ (k.1 = m - 1 ∧ m % 2 = 1)) →
          m - (m + 1) / 2 ≤ k.1 ∧ ∀ z : ℕ, z < (m + 1) / 2 →
            ((if k.1 < m - (m + 1) / 2 then z = (k.1 + 2) % ((m + 1) / 2) ∨ z = n + 1
              else if k.1 < m - 1 then
                z = (k.1 + 2) % ((m + 1) / 2) ∨ z = (k.1 + 3) % ((m + 1) / 2)
              else if m % 2 = 0 then z = 1 ∨ z = 2
              else z = 1 ∨ z = n + 1) ↔
              (z = (k.1 + 2) % ((m + 1) / 2) ∨ z = (k.1 + 2 + 1) % ((m + 1) / 2))) :=
          fun k hk_not ↦ by
        have hk := k.2
        refine ⟨by omega, fun z _ ↦ ?_⟩
        by_cases hk_lt : k.1 < m - 1
        · simp only [show ¬ k.1 < m - (m + 1) / 2 by omega, hk_lt, ↓reduceIte, Nat.add_assoc]
        · have hk_end : k.1 = m - 1 := by omega
          have hm_ev : m % 2 = 0 := by omega
          have hm_2R : m = 2 * ((m + 1) / 2) := by omega
          have h1 : (k.1 + 2) % ((m + 1) / 2) = 1 := by
            rw [hk_end, show m - 1 + 2 = 1 + 2 * ((m + 1) / 2) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < (m + 1) / 2)]
          have h2 : (k.1 + 2 + 1) % ((m + 1) / 2) = 2 := by
            rw [hk_end, show m - 1 + 2 + 1 = 2 + 2 * ((m + 1) / 2) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 < (m + 1) / 2)]
          simp only [show ¬ k.1 < m - (m + 1) / 2 by omega, hk_lt, hm_ev, ↓reduceIte, h1, h2]
      obtain ⟨hi_ge, hi_form⟩ := hpair_form i hsi
      obtain ⟨hj_ge, hj_form⟩ := hpair_form j hsj
      have hmod_eq : (i.1 + 2) % ((m + 1) / 2) = (j.1 + 2) % ((m + 1) / 2) :=
        adj_pair_mod_eq hR4 fun z hz ↦
          (hi_form z hz).symm.trans ((htest z (by omega)).trans (hj_form z hz))
      have hd_i : i.1 - (m - (m + 1) / 2) < (m + 1) / 2 := by omega
      have hd_j : j.1 - (m - (m + 1) / 2) < (m + 1) / 2 := by omega
      have hsub_eq := add_mod_cancel_left (m - (m + 1) / 2 + 2) hd_i hd_j (by
        have h1 : m - (m + 1) / 2 + 2 + (i.1 - (m - (m + 1) / 2)) = i.1 + 2 := by omega
        have h2 : m - (m + 1) / 2 + 2 + (j.1 - (m - (m + 1) / 2)) = j.1 + 2 := by omega
        rw [h1, h2]; exact hmod_eq)
      exact Fin.ext (by omega)

private lemma missSetR2_notMem_endpoints {m n : ℕ} (hm : 5 ≤ m) (hn : 3 ≤ n)
    (hlo : (m + 1) / 2 - 1 ≤ n) (hhi : n < m - 1) (i : Fin m) :
    (⟨i.1 % ((m + 1) / 2),
        by have := Nat.mod_lt i.1 (by omega : 0 < (m + 1) / 2); omega⟩ : Fin (n + 2)) ∉
        missSetR2 hm hn hlo i ∧
      (⟨(shiftFin i 1).1 % ((m + 1) / 2),
        by have := Nat.mod_lt (shiftFin i 1).1 (by omega : 0 < (m + 1) / 2); omega⟩ :
          Fin (n + 2)) ∉ missSetR2 hm hn hlo i := by
  have hi := i.2
  have hR_le : (m + 1) / 2 ≤ n + 1 := by omega
  have hsh_val : (shiftFin i 1).1 = if i.1 + 1 < m then i.1 + 1 else 0 := by
    rw [val_shiftFin]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have him : i.1 + 1 = m := by omega
      rw [him, Nat.mod_self]
  rw [missSetR2_eq_val, missSetR2_eq_val]
  dsimp only
  by_cases hR3 : (m + 1) / 2 = 3
  · have hm56 : m = 5 ∨ m = 6 := by omega
    have hn34 : n = 3 ∨ n = 4 := by omega
    clear hi hsh_val
    rcases hm56 with rfl | rfl <;> rcases hn34 with rfl | rfl <;> first | omega | decide +revert
  · have hR4 : 4 ≤ (m + 1) / 2 := by omega
    simp only [hR3, ↓reduceIte]
    have hnot_12 : ∀ d : ℕ, d ∈ ({2, 3} : Set ℕ) →
        i.1 % ((m + 1) / 2) ≠ (i.1 + d) % ((m + 1) / 2) ∧
        (i.1 < m - 1 → (shiftFin i 1).1 % ((m + 1) / 2) ≠ (i.1 + d) % ((m + 1) / 2)) := by
      intro d hd
      rcases Set.mem_insert_iff.mp hd with rfl | hd'
      · refine ⟨fun h ↦ ?_, fun hlt h ↦ ?_⟩
        · have hc := add_mod_cancel_left i.1 (by omega : 0 < (m + 1) / 2)
            (by omega : 2 < (m + 1) / 2) (by simpa using h)
          omega
        · have hsh_eq : (shiftFin i 1).1 = i.1 + 1 := by
            rw [hsh_val, ite_eq_left_iff.mpr (fun hno ↦ (hno (by omega)).elim)]
          rw [hsh_eq] at h
          have hc := add_mod_cancel_left i.1 (by omega : 1 < (m + 1) / 2)
            (by omega : 2 < (m + 1) / 2) h
          omega
      · rw [Set.mem_singleton_iff] at hd'; subst hd'
        refine ⟨fun h ↦ ?_, fun hlt h ↦ ?_⟩
        · have hc := add_mod_cancel_left i.1 (by omega : 0 < (m + 1) / 2)
            (by omega : 3 < (m + 1) / 2) (by simpa using h)
          omega
        · have hsh_eq : (shiftFin i 1).1 = i.1 + 1 := by
            rw [hsh_val, ite_eq_left_iff.mpr (fun hno ↦ (hno (by omega)).elim)]
          rw [hsh_eq] at h
          have hc := add_mod_cancel_left i.1 (by omega : 1 < (m + 1) / 2)
            (by omega : 3 < (m + 1) / 2) h
          omega
    obtain ⟨hn2_l, hn2_r⟩ := hnot_12 2 (Set.mem_insert 2 _)
    obtain ⟨hn3_l, hn3_r⟩ := hnot_12 3 (Set.mem_insert_of_mem 2 rfl)
    have hlt_star_l : i.1 % ((m + 1) / 2) < n + 1 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < (m + 1) / 2)) hR_le
    have hlt_star_r : (shiftFin i 1).1 % ((m + 1) / 2) < n + 1 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < (m + 1) / 2)) hR_le
    split_ifs with h_lo h_mid hm_ev
    · exact ⟨fun h ↦ h.elim hn2_l (by omega),
        fun h ↦ h.elim (hn2_r (by omega)) (by omega)⟩
    · exact ⟨fun h ↦ h.elim hn2_l hn3_l,
        fun h ↦ h.elim (hn2_r h_mid) (hn3_r h_mid)⟩
    · have hi_end : i.1 = m - 1 := by omega
      have hl : i.1 % ((m + 1) / 2) = (m + 1) / 2 - 1 := by
        rw [hi_end, show m - 1 = ((m + 1) / 2 - 1) + (m + 1) / 2 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hr : (shiftFin i 1).1 % ((m + 1) / 2) = 0 := by
        rw [hsh_val, ite_eq_right_iff.mpr (fun hlt ↦ by omega), Nat.zero_mod]
      rw [hl, hr]; omega
    · have hi_end : i.1 = m - 1 := by omega
      have hl : i.1 % ((m + 1) / 2) = (m + 1) / 2 - 2 := by
        rw [hi_end, show m - 1 = ((m + 1) / 2 - 2) + (m + 1) / 2 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hr : (shiftFin i 1).1 % ((m + 1) / 2) = 0 := by
        rw [hsh_val, ite_eq_right_iff.mpr (fun hlt ↦ by omega), Nat.zero_mod]
      rw [hl, hr]; omega

private lemma missSetR2_core_sep {m n : ℕ} (hm : 5 ≤ m) (hn : 3 ≤ n)
    (hlo : (m + 1) / 2 - 1 ≤ n) (hhi : n < m - 1) :
    ∀ u v : Fin m, u ≠ v → u.1 % ((m + 1) / 2) = v.1 % ((m + 1) / 2) →
      (Finset.univ \ missSetR2 hm hn hlo (prevFin (by omega) u)) ∪
          (Finset.univ \ missSetR2 hm hn hlo u) ≠
        (Finset.univ \ missSetR2 hm hn hlo (prevFin (by omega) v)) ∪
          (Finset.univ \ missSetR2 hm hn hlo v) := by
  have hR3_ge : 3 ≤ (m + 1) / 2 := by omega
  have hR_le : (m + 1) / 2 ≤ n + 1 := by omega
  suffices hlt_sep : ∀ u v : Fin m, u.1 < v.1 → u.1 % ((m + 1) / 2) = v.1 % ((m + 1) / 2) →
      ∃ α : Fin (n + 2),
        (α ∈ missSetR2 hm hn hlo (prevFin (by omega) u) ∧
          α ∈ missSetR2 hm hn hlo u) ∧
        ¬ (α ∈ missSetR2 hm hn hlo (prevFin (by omega) v) ∧
          α ∈ missSetR2 hm hn hlo v) by
    intro u v huv hmod heq
    have hiff_both : ∀ α : Fin (n + 2),
        (α ∈ missSetR2 hm hn hlo (prevFin (by omega) u) ∧
          α ∈ missSetR2 hm hn hlo u) ↔
        (α ∈ missSetR2 hm hn hlo (prevFin (by omega) v) ∧
          α ∈ missSetR2 hm hn hlo v) := fun α ↦ by
      have h := Finset.ext_iff.mp heq α
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at h
      tauto
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · obtain ⟨α, h1, h2⟩ := hlt_sep u v hlt hmod
      exact h2 ((hiff_both α).mp h1)
    · obtain ⟨α, h1, h2⟩ := hlt_sep v u hgt hmod.symm
      exact h2 ((hiff_both α).mpr h1)
  intro u v hlt hmod
  have hu := u.2; have hv := v.2
  have hv_eq : v.1 = u.1 + (m + 1) / 2 := by
    have hu_lt : u.1 < (m + 1) / 2 := by
      by_contra hge
      have h1 : u.1 % ((m + 1) / 2) = u.1 - (m + 1) / 2 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : v.1 % ((m + 1) / 2) = v.1 - (m + 1) / 2 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Nat.mod_eq_of_lt hu_lt] at hmod
    by_cases hvR : v.1 < (m + 1) / 2
    · rw [Nat.mod_eq_of_lt hvR] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hu_lo : u.1 < m - (m + 1) / 2 := by omega
  have hprev_v : (prevFin (by omega : 3 ≤ m) v).1 = u.1 + (m + 1) / 2 - 1 := by
    rw [val_prevFin, hv_eq, show u.1 + (m + 1) / 2 + m - 1 = (u.1 + (m + 1) / 2 - 1) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let starFin : Fin (n + 2) := ⟨n + 1, by omega⟩
  have hstar_mem : ∀ k : Fin m,
      starFin ∈ missSetR2 hm hn hlo k ↔
        (k.1 < m - (m + 1) / 2 ∨ (k.1 = m - 1 ∧ ((m + 1) / 2 = 3 ∨ m % 2 = 1))) := fun k ↦ by
    have hk := k.2
    have hm2 := Nat.mod_lt (k.1 + 2) (by omega : 0 < (m + 1) / 2)
    have hm3 := Nat.mod_lt (k.1 + 3) (by omega : 0 < (m + 1) / 2)
    have hm3_3 := Nat.mod_lt (k.1 + 2) (by decide : 0 < 3)
    rw [missSetR2_eq_val]
    dsimp only [starFin]
    by_cases hR3 : (m + 1) / 2 = 3
    · have hm56 : m = 5 ∨ m = 6 := by omega
      have hne3 : n + 1 ≠ 3 := by omega
      rw [ite_eq_left_iff.mpr (fun hno ↦ (hno hR3).elim)]
      split_ifs with hk1 hk2
      · exact ⟨fun _ ↦ Or.inl hk1, fun _ ↦ Or.inr rfl⟩
      · exact ⟨fun h ↦ by rcases h with h | h <;> omega, fun h ↦ by omega⟩
      · exact ⟨fun _ ↦ Or.inr ⟨by omega, Or.inl hR3⟩, fun _ ↦ Or.inr rfl⟩
    · have hR4 : 4 ≤ (m + 1) / 2 := by omega
      rw [ite_eq_right_iff.mpr (fun hyes ↦ (hR3 hyes).elim)]
      split_ifs with hk1 hk2 hm_ev
      · exact ⟨fun _ ↦ Or.inl hk1, fun _ ↦ Or.inr rfl⟩
      · exact ⟨fun h ↦ by rcases h with h | h <;> omega, fun h ↦ by omega⟩
      · exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · exact ⟨fun _ ↦ Or.inr ⟨by omega, Or.inr (by omega)⟩, fun _ ↦ Or.inr rfl⟩
  by_cases hu0 : u.1 = 0
  · have hprev_u : (prevFin (by omega : 3 ≤ m) u).1 = m - 1 := by
      rw [val_prevFin, hu0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    by_cases hcase : (m + 1) / 2 = 3 ∨ m % 2 = 1
    · refine ⟨starFin, ⟨(hstar_mem _).mpr (Or.inr ⟨hprev_u, hcase⟩),
          (hstar_mem u).mpr (Or.inl hu_lo)⟩, fun ⟨_, hsv⟩ ↦ ?_⟩
      rcases (hstar_mem v).mp hsv with hv_lo | ⟨hv_end, _⟩ <;> omega
    · push Not at hcase
      obtain ⟨hR_ne3, hm_not_odd⟩ := hcase
      have hR4 : 4 ≤ (m + 1) / 2 := by omega
      have hm_ev : m % 2 = 0 := by omega
      refine ⟨⟨2, by omega⟩, ⟨?_, ?_⟩, fun ⟨h2_pv, _⟩ ↦ ?_⟩
      · rw [missSetR2_eq_val]; dsimp only
        simp [hR_ne3, hprev_u, hm_ev, show ¬ (m - 1 < m - (m + 1) / 2) by omega]
      · rw [missSetR2_eq_val]; dsimp only
        have hlt0 : 0 < m - (m + 1) / 2 := by omega
        simp [hR_ne3, hu0, hlt0, Nat.mod_eq_of_lt (by omega : 2 < (m + 1) / 2)]
      · rw [missSetR2_eq_val] at h2_pv; dsimp only at h2_pv
        have hpv_eq : (prevFin (by omega : 3 ≤ m) v).1 = (m + 1) / 2 - 1 := by omega
        have hpv_lt : (m + 1) / 2 - 1 < m - (m + 1) / 2 := by omega
        have hmod1 : ((m + 1) / 2 - 1 + 2) % ((m + 1) / 2) = 1 := by
          rw [show (m + 1) / 2 - 1 + 2 = 1 + (m + 1) / 2 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp only [hR_ne3, hpv_eq, hpv_lt, ↓reduceIte, hmod1] at h2_pv
        omega
  · have hprev_u : (prevFin (by omega : 3 ≤ m) u).1 = u.1 - 1 := by
      rw [val_prevFin, show u.1 + m - 1 = (u.1 - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨starFin, ⟨(hstar_mem _).mpr (Or.inl (by omega)), (hstar_mem u).mpr (Or.inl hu_lo)⟩,
      fun ⟨hspv, hsv⟩ ↦ ?_⟩
    rcases (hstar_mem v).mp hsv with hv_lo | ⟨hv_end, _⟩
    · omega
    · rcases (hstar_mem _).mp hspv with hpv_lo | ⟨hpv_end, _⟩ <;> omega

private lemma rvcl_edgeCorona_cycleGraph_le_regime2_ge3 {m n : ℕ} (hm : 5 ≤ m) (hn : 3 ≤ n)
    (hlo : (m + 1) / 2 - 1 ≤ n) (hhi : n < m - 1) :
    rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) ≤ n + 2 := by
  classical
  have hm3 : 3 ≤ m := by omega
  have hm4 : 4 ≤ m := by omega
  let R := (m + 1) / 2
  have hRK : R ≤ n + 2 := by dsimp only [R] at hlo ⊢; omega
  let a : Fin m → Fin (n + 2) := fun i ↦
    ⟨(missPairR2 (n := n) i).1,
      Nat.lt_trans (missPairR2_spec hm hn hlo i).1 (missPairR2_spec hm hn hlo i).2⟩
  let b : Fin m → Fin (n + 2) := fun i ↦
    ⟨(missPairR2 (n := n) i).2, (missPairR2_spec hm hn hlo i).2⟩
  have hab : ∀ i : Fin m, a i < b i := fun i ↦ (missPairR2_spec hm hn hlo i).1
  let c : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) → Fin (n + 2) := fun x ↦ match x with
    | .inl i => ⟨i.1 % R, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by dsimp only [R]; omega)) hRK⟩
    | .inr (e, w) =>
      let i := (cycleEdgeEquiv hm3).symm e
      skipTwoFin (a i) (b i) (hab i) w
  have hrvp : IsRainbowVertexColoring
      (edgeCorona (cycleGraph m) (completeGraph (Fin n))) c :=
    isRainbowVertexColoring_edgeCorona_cycleGraph_of_mod hm4 hRK _ fun _ ↦ rfl
  let S : Fin m → Finset (Fin (n + 2)) := fun i ↦
    Finset.univ \ missSetR2 hm hn hlo i
  have hS_img : ∀ i : Fin m,
      Finset.univ.image (fun k : Fin n ↦ c (.inr (cycleEdge hm3 i, k))) = S i := fun i ↦ by
    have hsymm : (cycleEdgeEquiv hm3).symm (cycleEdge hm3 i) = i :=
      (cycleEdgeEquiv hm3).symm_apply_apply i
    have heq_fn : (fun k : Fin n ↦ c (.inr (cycleEdge hm3 i, k))) =
        skipTwoFin (a i) (b i) (hab i) := by
      ext k; simp [c, hsymm]
    rw [heq_fn, image_skipTwoFin]
    rfl
  have hS_card : ∀ i : Fin m, (S i).card = n := fun i ↦ by
    dsimp only [S, missSetR2]
    exact card_sdiff_pair (hab i).ne
  have hS_inj : Function.Injective S := fun i j hij ↦ by
    have h := congrArg (fun T ↦ Finset.univ \ T) hij
    dsimp only [S] at h
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _),
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at h
    exact missSetR2_injective hm hn hlo hhi h
  have hsub : ∀ i : Fin m, c (.inl i) ∈ S i ∧ c (.inl (shiftFin i 1)) ∈ S i := fun i ↦ by
    obtain ⟨h1, h2⟩ := missSetR2_notMem_endpoints hm hn hlo hhi i
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩
  refine rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c, hrvp,
    injective_rainbowCode_of_flareSets hm3 hS_img hS_card hS_inj hsub fun u v huv hcol ↦ ?_⟩
  exact missSetR2_core_sep hm hn hlo hhi u v huv (congrArg Fin.val hcol)

/-- Upper bound `rvcl (C_m ⋄ K_n) ≤ max ((m + 1) / 2 + 1) (n + 2)` for `4 ≤ m`, `2 ≤ n`, and
`(m + 1) / 2 - 1 ≤ n < m - 1`. -/
lemma rvcl_edgeCorona_cycleGraph_le_regime2 {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n)
    (hlo : (m + 1) / 2 - 1 ≤ n) (hhi : n < m - 1) :
    rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) ≤
      max ((m + 1) / 2 + 1) (n + 2) := by
  have hmax : max ((m + 1) / 2 + 1) (n + 2) = n + 2 := Nat.max_eq_right (by omega)
  rw [hmax]
  by_cases hn2 : n = 2
  · subst hn2
    have hm_cases : m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · exact rvcl_cycleGraph_four_two_le
    · exact rvcl_cycleGraph_five_two_le
    · exact rvcl_cycleGraph_six_two_le
  · exact rvcl_edgeCorona_cycleGraph_le_regime2_ge3 (by omega) (by omega) hlo hhi

end Regime2

end Papers.arxiv_2410_09304
