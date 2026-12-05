module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard J. Nowakowski, Ethan J. Saunders,
   "Mis\`ere Cricket Pitch", arXiv:2411.17518, https://arxiv.org/abs/2411.17518. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17518.Defs

/-!
# One-Sided Cricket Pitch Positions, Odd Tails, and First-Pitch Outcomes

This module formalizes the outcome classification of one-sided Cricket Pitch positions, the
removability of nonempty-base odd tails, counterexamples showing the nonemptiness hypothesis is
essential, and the first-pitch classification for non-`(N, N)` pairs (`arXiv:2411.17518`), proved
under standard Lean axioms:

1. **All-odd traps and one-sided outcomes**: nonempty all-odd left (respectively right) lists force
   Left (respectively Right) to lose moving first regardless of the opposite side, and a nonempty
   one-sided board is `N` iff it contains an even bump.
2. **Removable odd tails and counterexamples**: appending an odd tail to a nonempty side preserves
   both `winsLeftFirst` and `winsRightFirst` and hence `outcome`, whereas appending `[1]` to an
   empty side changes `outcome` (even when the opposite side is nonempty).
3. **First-pitch classification and reduction of `(N, N)`**: outcomes for `(R, L)`, `(R, N)`, and
   `(N, L)` combinations, plus stripping odd tails to reduce nonempty `(N, N)` positions to
   nonempty reduced boards.
-/

public section

namespace Papers.arxiv_2411_17518

open SetTheory

/-! ### 1. Private list, parity, and prefix-rolling helpers -/

private theorem toPNat_val (n : ℕ) (h : 0 < n) : (Nat.toPNat n h).val = n := rfl

private theorem even_sub_one_of_odd {n : ℕ} (hodd : Odd n) : Even (n - 1) := by
  rw [Nat.odd_iff] at hodd
  rw [Nat.even_iff]
  omega

private theorem odd_sub_one_of_even {n : ℕ} (heven : Even n) (hpos : 0 < n) :
    Odd (n - 1) := by
  rw [Nat.even_iff] at heven
  rw [Nat.odd_iff]
  omega

private theorem cleanList_append_take_length (L R : List ℕ) :
    (cleanList L).length ≤ (cleanList (L ++ R)).length ∧
      (cleanList (L ++ R)).take (cleanList L).length = cleanList L := by
  induction L with
  | nil => simp
  | cons x t ih =>
    cases x with
    | zero => simp
    | succ n =>
      simp only [List.cons_append, cleanList_succ_cons, List.length_cons,
        List.take_succ_cons, Nat.succ_le_succ_iff, List.cons.injEq, true_and]
      exact ih

private theorem cleanList_append_of_cleanList_nil {L : List ℕ} (hLne : L ≠ [])
    (hclean : cleanList L = []) (R : List ℕ) : cleanList (L ++ R) = [] := by
  rcases cleanList_eq_nil_iff.mp hclean with rfl | ⟨t, rfl⟩
  · exact (hLne rfl).elim
  · simp

private theorem cleanList_append_eq_of_zero_mem {L : List ℕ} (h0 : 0 ∈ L) (R : List ℕ) :
    cleanList (L ++ R) = cleanList L := by
  induction L with
  | nil => simp at h0
  | cons x t ih =>
    cases x with
    | zero => simp
    | succ n =>
      rcases List.mem_cons.mp h0 with h | ht
      · exact absurd h.symm (Nat.succ_ne_zero n)
      · simp [ih ht]

private theorem cleanList_ne_nil_iff_of_forall_pos {L : List ℕ} (hpos : ∀ y ∈ L, 0 < y) :
    cleanList L ≠ [] ↔ L ≠ [] := by
  cases L with
  | nil => simp
  | cons x t =>
    rw [cleanList_pos_cons (hpos x List.mem_cons_self)]
    simp

private theorem sum_ones_eq_length {ones : List ℕ+} (h1 : ∀ u ∈ ones, u = 1) :
    (ones.map (·.val)).sum = ones.length := by
  induction ones with
  | nil => simp
  | cons a t ih =>
    have ha : a = 1 := h1 a List.mem_cons_self
    have h1val : (1 : ℕ+).val = 1 := rfl
    simp [ha, h1val, ih (fun u hu ↦ h1 u (List.mem_cons_of_mem a hu)), Nat.add_comm]

private theorem split_ones_of_exists_even {l : List ℕ+} (h : ∃ x ∈ l, Even x.val) :
    ∃ (ones : List ℕ+) (y : ℕ+) (rest : List ℕ+),
      l = ones ++ y :: rest ∧ (∀ u ∈ ones, u = 1) ∧ 2 ≤ y.val ∧
        (Even y.val ∨ ∃ w ∈ rest, Even w.val) := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a = 1
    · obtain ⟨x, hx, he⟩ := h
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact absurd he (by rw [ha]; decide)
      · obtain ⟨ones, y, rest, rfl, h1, hy2, hrest⟩ := ih ⟨x, hxt, he⟩
        exact ⟨a :: ones, y, rest, rfl,
          fun u hu ↦ (List.mem_cons.mp hu).elim (fun e ↦ e ▸ ha) (h1 u), hy2, hrest⟩
    · have ha2 : 2 ≤ a.val := by
        have := a.pos
        have : a.val ≠ 1 := fun e ↦ ha (Subtype.ext e)
        omega
      refine ⟨[], a, t, rfl, fun _ hu ↦ (List.not_mem_nil hu).elim, ha2, ?_⟩
      by_cases he : Even a.val
      · exact Or.inl he
      · obtain ⟨x, hx, hex⟩ := h
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact (he hex).elim
        · exact Or.inr ⟨x, hxt, hex⟩

private theorem take_ones_succ (ones : List ℕ+) (y : ℕ+) (rest : List ℕ+) :
    (ones ++ y :: rest).take (ones.length + 1) = ones ++ [y] := by
  rw [List.take_append]
  simp

private theorem rollLeft_ones_right {ones : List ℕ+} {y : ℕ+} {rest r : List ℕ+}
    (h1 : ∀ u ∈ ones, u = 1) (hy : 2 ≤ y.val) :
    ((⟨ones ++ y :: rest, r⟩ : CricketPitch).rollLeft (ones.length + 1)).right =
      if ones = [] then cleanList ((y.val - 1) :: r.map (·.val))
      else [Nat.toPNat (y.val - 1) (by omega)] := by
  rw [CricketPitch.rollLeft_right, take_ones_succ]
  cases ones using List.reverseRecOn with
  | nil =>
    simp only [List.nil_append, List.reverse_singleton, List.map_singleton, List.singleton_append,
      ↓reduceIte]
  | append_singleton p u =>
    have hu : u = 1 := h1 u (by simp)
    have hne : p ++ [u] ≠ [] := by simp
    have huval : u.val - 1 = 0 := by rw [hu]; rfl
    simp only [hne, ↓reduceIte]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, huval,
      List.cons_append, List.cons_append, cleanList_pos_cons (by omega : 0 < y.val - 1),
      cleanList_zero_cons]

private theorem rollRight_one_of_one (rest r : List ℕ+) :
    ((⟨rest, 1 :: r⟩ : CricketPitch).rollRight 1).left = [] := by
  rw [CricketPitch.rollRight_left]
  have h1val : (1 : ℕ+).val - 1 = 0 := rfl
  simp [h1val]

private theorem rollRight_one_of_gt_one (rest r : List ℕ+) {z : ℕ+} (hz : 2 ≤ z.val) :
    ((⟨rest, z :: r⟩ : CricketPitch).rollRight 1).left =
      Nat.toPNat (z.val - 1) (by omega) :: rest := by
  rw [CricketPitch.rollRight_left]
  simp only [List.take_succ_cons, List.take_zero, List.reverse_singleton, List.map_singleton,
    List.singleton_append]
  rw [cleanList_pos_cons (by omega : 0 < z.val - 1), cleanList_map_val]

private theorem exists_reduced_prefix_of_exists_even {l : List ℕ+}
    (h : ∃ x ∈ l, Even x.val) :
    ∃ p γ : List ℕ+, l = p ++ γ ∧ p ≠ [] ∧ SeqIsReduced p ∧ ∀ x ∈ γ, Odd x.val := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p a ih =>
    by_cases ha : Even a.val
    · refine ⟨p ++ [a], [], (List.append_nil _).symm, by simp, ?_, fun _ h ↦ by simp at h⟩
      refine seqIsReduced_iff.mpr fun _ ↦ ?_
      rw [List.getLast_append_singleton]
      exact ha
    · have haodd : Odd a.val := Nat.not_even_iff_odd.mp ha
      obtain ⟨x, hx, hex⟩ := h
      have hxp : x ∈ p := by
        rcases List.mem_append.mp hx with h1 | h2
        · exact h1
        · rw [List.mem_singleton] at h2
          exact absurd (h2 ▸ hex) ha
      obtain ⟨p', γ, rfl, hp', hred, hγ⟩ := ih ⟨x, hxp, hex⟩
      refine ⟨p', γ ++ [a], by rw [List.append_assoc], hp', hred, fun z hz ↦ ?_⟩
      rcases List.mem_append.mp hz with hz1 | hz2
      · exact hγ z hz1
      · rw [List.mem_singleton] at hz2
        exact hz2 ▸ haodd

private theorem odd_prefix_rollRight_aux {α : List ℕ+} {r : ℕ} (rest : List ℕ)
    (hodd : ∀ x ∈ α, Odd x.val) (hr1 : 1 ≤ r) (hr2 : r ≤ α.length)
    (hIH : ∀ G' : CricketPitch,
      G'.bumpSum < (⟨α.drop r,
        cleanList (((α.take r).reverse.map fun x ↦ x.val - 1) ++ rest)⟩ : CricketPitch).bumpSum →
      G'.left ≠ [] → (∀ z ∈ G'.left, Odd z.val) → G'.winsLeftFirst = false) :
    (⟨α.drop r,
      cleanList (((α.take r).reverse.map fun x ↦ x.val - 1) ++ rest)⟩ :
      CricketPitch).winsRightFirst = true := by
  set L : List ℕ := (α.take r).reverse.map fun x ↦ x.val - 1
  set G₁ : CricketPitch := ⟨α.drop r, cleanList (L ++ rest)⟩
  set pre : List ℕ+ := cleanList L
  by_cases hpre : pre = []
  · have hLne : L ≠ [] := by
      have hlen : 1 ≤ (α.take r).length := by rw [List.length_take]; omega
      have htake_ne : α.take r ≠ [] := List.ne_nil_of_length_pos hlen
      simpa [L] using htake_ne
    have hrnil : G₁.right = [] := cleanList_append_of_cleanList_nil hLne hpre rest
    exact (CricketPitch.winsRightFirst_eq_true_iff G₁).mpr (Or.inl hrnil)
  · have htake := cleanList_append_take_length L rest
    have hpre_pos : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre
    have hpre_le : pre.length ≤ G₁.right.length := htake.1
    set j : Fin G₁.right.length := ⟨pre.length - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt hpre_pos Nat.one_pos) hpre_le⟩
    have hj : j.1 + 1 = pre.length := Nat.sub_add_cancel hpre_pos
    refine (CricketPitch.winsRightFirst_eq_true_iff G₁).mpr (Or.inr ⟨j, ?_⟩)
    rw [hj]
    have hpre_even : ∀ y ∈ pre, Even y.val := by
      intro y hy
      have hyL : y.val ∈ L := mem_of_mem_cleanList hy
      rw [List.mem_map] at hyL
      obtain ⟨x, hx, hxy⟩ := hyL
      have hxα : x ∈ α := List.mem_of_mem_take (List.mem_reverse.mp hx)
      exact hxy ▸ even_sub_one_of_odd (hodd x hxα)
    have hpre_sub_pos : ∀ z ∈ pre.reverse.map (fun y ↦ y.val - 1), 0 < z := by
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hyev : Even y.val := hpre_even y (List.mem_reverse.mp hy)
      rw [Nat.even_iff] at hyev
      have hypos := y.pos
      omega
    have hG2_left :
        (G₁.rollRight pre.length).left =
          cleanList (pre.reverse.map fun y ↦ y.val - 1) ++ α.drop r := by
      rw [CricketPitch.rollRight_left]
      have htake_eq : G₁.right.take pre.length = pre := htake.2
      change cleanList (((G₁.right.take pre.length).reverse.map fun y ↦ y.val - 1) ++
          (α.drop r).map (·.val)) = _
      rw [htake_eq, cleanList_append_of_pos hpre_sub_pos, cleanList_map_val]
    have hG2_ne : (G₁.rollRight pre.length).left ≠ [] := by
      rw [hG2_left]
      intro hnil
      have h1 := (List.append_eq_nil_iff.mp hnil).1
      have h2 : pre.reverse.map (fun y : ℕ+ ↦ y.val - 1) ≠ [] := by simp [hpre]
      exact ((cleanList_ne_nil_iff_of_forall_pos hpre_sub_pos).mpr h2) h1
    have hG2_odd : ∀ z ∈ (G₁.rollRight pre.length).left, Odd z.val := by
      rw [hG2_left]
      intro z hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · have hzmap := mem_of_mem_cleanList hz1
        rw [List.mem_map] at hzmap
        obtain ⟨y, hy, hzy⟩ := hzmap
        have hyev : Even y.val := hpre_even y (List.mem_reverse.mp hy)
        exact hzy ▸ odd_sub_one_of_even hyev y.pos
      · exact hodd z (List.mem_of_mem_drop hz2)
    have hlt : (G₁.rollRight pre.length).bumpSum < G₁.bumpSum :=
      CricketPitch.bumpSum_rollRight_lt hpre_pos hpre_le
    exact hIH (G₁.rollRight pre.length) hlt hG2_ne hG2_odd

/-! ### 2. All-odd trap lemmas and one-sided Cricket Pitch classification -/

/-- If `α` is nonempty and all its bumps are odd, Left loses moving first on `⟨α, β⟩`
regardless of `β`. -/
theorem winsLeftFirst_eq_false_of_all_odd {α β : List ℕ+}
    (hα : α ≠ []) (hodd : ∀ x ∈ α, Odd x.val) :
    (⟨α, β⟩ : CricketPitch).winsLeftFirst = false := by
  have hmain : ∀ n (G : CricketPitch), G.bumpSum ≤ n →
      G.left ≠ [] → (∀ x ∈ G.left, Odd x.val) → G.winsLeftFirst = false := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G hn hne hGodd
      refine (CricketPitch.winsLeftFirst_eq_false_iff G).mpr ⟨hne, fun i ↦ ?_⟩
      have hlt : (G.rollLeft (i.1 + 1)).bumpSum < G.bumpSum :=
        CricketPitch.bumpSum_rollLeft_lt (Nat.succ_pos i.1) i.isLt
      have hroll : G.rollLeft (i.1 + 1) =
          ⟨G.left.drop (i.1 + 1),
            cleanList (((G.left.take (i.1 + 1)).reverse.map fun x ↦ x.val - 1) ++
              G.right.map (·.val))⟩ := by
        ext1
        · exact CricketPitch.rollLeft_left G (i.1 + 1)
        · exact CricketPitch.rollLeft_right G (i.1 + 1)
      rw [hroll]
      refine odd_prefix_rollRight_aux (G.right.map (·.val)) hGodd (Nat.succ_pos i.1) i.isLt
        (fun G' hG' hne' hodd' ↦ ?_)
      have hG'sum : G'.bumpSum < n := by
        rw [← hroll] at hG'
        omega
      exact ih G'.bumpSum hG'sum G' le_rfl hne' hodd'
  exact hmain _ ⟨α, β⟩ le_rfl hα hodd

/-- If `β` is nonempty and all its bumps are odd, Right loses moving first on `⟨α, β⟩`
regardless of `α`. -/
theorem winsRightFirst_eq_false_of_all_odd {α β : List ℕ+}
    (hβ : β ≠ []) (hodd : ∀ x ∈ β, Odd x.val) :
    (⟨α, β⟩ : CricketPitch).winsRightFirst = false := by
  rw [← CricketPitch.winsLeftFirst_swap, CricketPitch.swap_mk]
  exact winsLeftFirst_eq_false_of_all_odd hβ hodd

/-- Left wins moving first on `⟨α, []⟩` whenever `α` contains at least one even bump. -/
theorem winsLeftFirst_left_only_of_exists_even {α : List ℕ+}
    (h : ∃ x ∈ α, Even x.val) :
    (⟨α, []⟩ : CricketPitch).winsLeftFirst = true := by
  have hmain : ∀ n (l : List ℕ+), (l.map (·.val)).sum ≤ n →
      (∃ x ∈ l, Even x.val) → (⟨l, []⟩ : CricketPitch).winsLeftFirst = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hn hl
      obtain ⟨ones, y, rest, rfl, h1, hy2, hy_or⟩ := split_ones_of_exists_even hl
      set i : Fin (ones ++ y :: rest).length := ⟨ones.length, by simp⟩
      refine (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inr ⟨i, ?_⟩)
      change ((⟨ones ++ y :: rest, []⟩ : CricketPitch).rollLeft (ones.length + 1)).winsRightFirst =
        false
      set z : ℕ+ := Nat.toPNat (y.val - 1) (by omega)
      have hG1 :
          (⟨ones ++ y :: rest, []⟩ : CricketPitch).rollLeft (ones.length + 1) = ⟨rest, [z]⟩ := by
        ext1
        · simp
        · rw [rollLeft_ones_right h1 hy2]
          split_ifs
          · simp [z, cleanList_pos_cons (by omega : 0 < y.val - 1)]
          · rfl
      rw [hG1]
      refine (CricketPitch.winsRightFirst_eq_false_iff _).mpr ⟨by simp, fun j ↦ ?_⟩
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      change ((⟨rest, [z]⟩ : CricketPitch).rollRight 1).winsLeftFirst = true
      have hG2_right : ((⟨rest, [z]⟩ : CricketPitch).rollRight 1).right = [] := by simp
      by_cases hy_eq2 : y.val = 2
      · have hz1 : z = 1 := PNat.coe_eq_one_iff.mp (by
          dsimp only [z]
          rw [toPNat_val]
          omega)
        have hG2 : (⟨rest, [z]⟩ : CricketPitch).rollRight 1 = ⟨[], []⟩ := by
          ext1
          · rw [hz1]; exact rollRight_one_of_one rest []
          · exact hG2_right
        rw [hG2]
        exact (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inl rfl)
      · have hz2 : 2 ≤ z.val := by dsimp only [z]; rw [toPNat_val]; omega
        set w : ℕ+ := Nat.toPNat (z.val - 1) (by omega)
        have hG2 : (⟨rest, [z]⟩ : CricketPitch).rollRight 1 = ⟨w :: rest, []⟩ := by
          ext1
          · exact rollRight_one_of_gt_one rest [] hz2
          · exact hG2_right
        have hw_val : w.val = y.val - 2 := by
          dsimp only [w, z]
          rw [toPNat_val, toPNat_val]
          omega
        have heven2 : ∃ u ∈ w :: rest, Even u.val := by
          rcases hy_or with hyev | ⟨u, hu, huev⟩
          · refine ⟨w, List.mem_cons_self, ?_⟩
            rw [hw_val, Nat.even_iff]
            rw [Nat.even_iff] at hyev
            omega
          · exact ⟨u, List.mem_cons_of_mem w hu, huev⟩
        have hsum2 : ((w :: rest).map (·.val)).sum < n := by
          have hones := sum_ones_eq_length h1
          simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hones] at hn
          simp only [List.map_cons, List.sum_cons, hw_val]
          omega
        rw [hG2]
        exact ih _ hsum2 (w :: rest) le_rfl heven2
  exact hmain _ α le_rfl h

/-- On a nonempty left-only board `⟨α, []⟩`, the misère outcome is `N` iff `α` has an even bump. -/
theorem outcome_left_only_eq_N_iff {α : List ℕ+} (hα : α ≠ []) :
    (⟨α, []⟩ : CricketPitch).outcome = .N ↔ ∃ x ∈ α, Even x.val := by
  have hR : (⟨α, []⟩ : CricketPitch).winsRightFirst = true :=
    (CricketPitch.winsRightFirst_eq_true_iff _).mpr (Or.inl rfl)
  rw [CricketPitch.outcome_eq_N_iff]
  constructor
  · rintro ⟨hL, _⟩
    by_contra hno
    have hodd : ∀ x ∈ α, Odd x.val := fun x hx ↦
      Nat.not_even_iff_odd.mp fun hev ↦ hno ⟨x, hx, hev⟩
    have hf := winsLeftFirst_eq_false_of_all_odd (β := []) hα hodd
    simp [hf] at hL
  · intro hev
    exact ⟨winsLeftFirst_left_only_of_exists_even hev, hR⟩

/-- On a nonempty left-only board `⟨α, []⟩` with all odd bumps, the misère outcome is `R`. -/
theorem outcome_left_only_eq_R_of_all_odd {α : List ℕ+}
    (hα : α ≠ []) (hodd : ∀ x ∈ α, Odd x.val) :
    (⟨α, []⟩ : CricketPitch).outcome = .R :=
  CricketPitch.outcome_eq_R_iff.mpr
    ⟨winsLeftFirst_eq_false_of_all_odd hα hodd,
      (CricketPitch.winsRightFirst_eq_true_iff _).mpr (Or.inl rfl)⟩

/-- On a nonempty right-only board `⟨[], β⟩`, the misère outcome is `N` iff `β` has an even bump. -/
theorem outcome_right_only_eq_N_iff {β : List ℕ+} (hβ : β ≠ []) :
    (⟨[], β⟩ : CricketPitch).outcome = .N ↔ ∃ x ∈ β, Even x.val := by
  rw [← CricketPitch.swap_mk β [], CricketPitch.outcome_swap, ← PGame.MisereOutcome.swap_N,
    PGame.MisereOutcome.swap_inj]
  exact outcome_left_only_eq_N_iff hβ

/-- On a nonempty right-only board `⟨[], β⟩` with all odd bumps, the misère outcome is `L`. -/
theorem outcome_right_only_eq_L_of_all_odd {β : List ℕ+}
    (hβ : β ≠ []) (hodd : ∀ x ∈ β, Odd x.val) :
    (⟨[], β⟩ : CricketPitch).outcome = .L := by
  rw [← CricketPitch.swap_mk β [], CricketPitch.outcome_swap,
    outcome_left_only_eq_R_of_all_odd hβ hodd, PGame.MisereOutcome.swap_R]

/-! ### 3. Removing odd tails on nonempty sides and empty-base counterexamples -/

private theorem winsLeftFirst_singleton_odd_right {α : List ℕ+} {d : ℕ+} (hd : Odd d.val) :
    (⟨α, [d]⟩ : CricketPitch).winsLeftFirst = (⟨α, []⟩ : CricketPitch).winsLeftFirst := by
  by_cases hα : α = []
  · subst hα
    have h1 : (⟨[], [d]⟩ : CricketPitch).winsLeftFirst = true :=
      (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inl rfl)
    have h2 : (⟨[], []⟩ : CricketPitch).winsLeftFirst = true :=
      (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inl rfl)
    rw [h1, h2]
  · by_cases hev : ∃ x ∈ α, Even x.val
    · rw [winsLeftFirst_left_only_of_exists_even hev]
      have hmain : ∀ n (l : List ℕ+), (l.map (·.val)).sum ≤ n →
          (∃ x ∈ l, Even x.val) → (⟨l, [d]⟩ : CricketPitch).winsLeftFirst = true := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro l hn hl
          obtain ⟨ones, y, rest, rfl, h1, hy2, hy_or⟩ := split_ones_of_exists_even hl
          set i : Fin (ones ++ y :: rest).length := ⟨ones.length, by simp⟩
          refine (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inr ⟨i, ?_⟩)
          change ((⟨ones ++ y :: rest, [d]⟩ : CricketPitch).rollLeft
            (ones.length + 1)).winsRightFirst = false
          set z : ℕ+ := Nat.toPNat (y.val - 1) (by omega)
          have hG1_right := rollLeft_ones_right (rest := rest) (r := [d]) h1 hy2
          by_cases hone : ones = []
          · have hG1 :
                (⟨ones ++ y :: rest, [d]⟩ : CricketPitch).rollLeft (ones.length + 1) =
                  ⟨rest, [z, d]⟩ := by
              ext1
              · simp
              · rw [hG1_right]
                simp only [hone, ↓reduceIte, List.map_singleton]
                rw [cleanList_pos_cons (by omega : 0 < y.val - 1),
                  cleanList_pos_cons d.pos, cleanList_nil]
                rfl
            rw [hG1]
            refine (CricketPitch.winsRightFirst_eq_false_iff _).mpr
              ⟨by simp, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
            · change ((⟨rest, [z, d]⟩ : CricketPitch).rollRight 1).winsLeftFirst = true
              have hG2_right : ((⟨rest, [z, d]⟩ : CricketPitch).rollRight 1).right = [d] := by
                simp
              by_cases hy_eq2 : y.val = 2
              · have hz1 : z = 1 := PNat.coe_eq_one_iff.mp (by
                  dsimp only [z]
                  rw [toPNat_val]
                  omega)
                have hG2 : (⟨rest, [z, d]⟩ : CricketPitch).rollRight 1 = ⟨[], [d]⟩ := by
                  ext1
                  · rw [hz1]; exact rollRight_one_of_one rest [d]
                  · exact hG2_right
                rw [hG2]
                exact (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inl rfl)
              · have hz2 : 2 ≤ z.val := by dsimp only [z]; rw [toPNat_val]; omega
                set w : ℕ+ := Nat.toPNat (z.val - 1) (by omega)
                have hG2 : (⟨rest, [z, d]⟩ : CricketPitch).rollRight 1 = ⟨w :: rest, [d]⟩ := by
                  ext1
                  · exact rollRight_one_of_gt_one rest [d] hz2
                  · exact hG2_right
                have hw_val : w.val = y.val - 2 := by
                  dsimp only [w, z]
                  rw [toPNat_val, toPNat_val]
                  omega
                have hev2 : ∃ u ∈ w :: rest, Even u.val := by
                  rcases hy_or with hyev | ⟨u, hu, huev⟩
                  · refine ⟨w, List.mem_cons_self, ?_⟩
                    rw [hw_val, Nat.even_iff]
                    rw [Nat.even_iff] at hyev
                    omega
                  · exact ⟨u, List.mem_cons_of_mem w hu, huev⟩
                have hsum2 : ((w :: rest).map (·.val)).sum < n := by
                  simp only [hone, List.nil_append, List.map_cons, List.sum_cons] at hn
                  simp only [List.map_cons, List.sum_cons, hw_val]
                  omega
                rw [hG2]
                exact ih _ hsum2 (w :: rest) le_rfl hev2
            · change ((⟨rest, [z, d]⟩ : CricketPitch).rollRight 2).winsLeftFirst = true
              by_cases hd1 : d.val = 1
              · have hG2 : (⟨rest, [z, d]⟩ : CricketPitch).rollRight 2 = ⟨[], []⟩ := by
                  ext1
                  · simp [hd1]
                  · simp
                rw [hG2]
                exact (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inl rfl)
              · have hd3 : 3 ≤ d.val := by
                  rw [Nat.odd_iff] at hd
                  omega
                set e : ℕ+ := Nat.toPNat (d.val - 1) (by omega)
                have hG2_right : ((⟨rest, [z, d]⟩ : CricketPitch).rollRight 2).right = [] := by
                  simp
                have he_mem : e ∈ ((⟨rest, [z, d]⟩ : CricketPitch).rollRight 2).left := by
                  rw [CricketPitch.rollRight_left]
                  simp only [List.take_succ_cons, List.take_zero, List.reverse_cons,
                    List.reverse_nil, List.nil_append, List.map_cons, List.cons_append]
                  rw [cleanList_pos_cons (by omega : 0 < d.val - 1)]
                  exact List.mem_cons_self
                have he_ev : Even e.val := even_sub_one_of_odd hd
                have hG2_eq :
                    (⟨rest, [z, d]⟩ : CricketPitch).rollRight 2 =
                      ⟨((⟨rest, [z, d]⟩ : CricketPitch).rollRight 2).left, []⟩ := by
                  ext1
                  · rfl
                  · exact hG2_right
                rw [hG2_eq]
                exact winsLeftFirst_left_only_of_exists_even ⟨e, he_mem, he_ev⟩
          · have hG1 :
                (⟨ones ++ y :: rest, [d]⟩ : CricketPitch).rollLeft (ones.length + 1) =
                  ⟨rest, [z]⟩ := by
              ext1
              · simp
              · simp only [hG1_right, hone, ↓reduceIte]
                rfl
            rw [hG1]
            refine (CricketPitch.winsRightFirst_eq_false_iff _).mpr ⟨by simp, fun j ↦ ?_⟩
            have hj : j = 0 := Fin.eq_zero j
            subst hj
            change ((⟨rest, [z]⟩ : CricketPitch).rollRight 1).winsLeftFirst = true
            have hG2_right : ((⟨rest, [z]⟩ : CricketPitch).rollRight 1).right = [] := by simp
            by_cases hy_eq2 : y.val = 2
            · have hz1 : z = 1 := PNat.coe_eq_one_iff.mp (by
                dsimp only [z]
                rw [toPNat_val]
                omega)
              have hG2 : (⟨rest, [z]⟩ : CricketPitch).rollRight 1 = ⟨[], []⟩ := by
                ext1
                · rw [hz1]; exact rollRight_one_of_one rest []
                · exact hG2_right
              rw [hG2]
              exact (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inl rfl)
            · have hz2 : 2 ≤ z.val := by dsimp only [z]; rw [toPNat_val]; omega
              set w : ℕ+ := Nat.toPNat (z.val - 1) (by omega)
              have hG2 : (⟨rest, [z]⟩ : CricketPitch).rollRight 1 = ⟨w :: rest, []⟩ := by
                ext1
                · exact rollRight_one_of_gt_one rest [] hz2
                · exact hG2_right
              have hw_val : w.val = y.val - 2 := by
                dsimp only [w, z]
                rw [toPNat_val, toPNat_val]
                omega
              have hev2 : ∃ u ∈ w :: rest, Even u.val := by
                rcases hy_or with hyev | ⟨u, hu, huev⟩
                · refine ⟨w, List.mem_cons_self, ?_⟩
                  rw [hw_val, Nat.even_iff]
                  rw [Nat.even_iff] at hyev
                  omega
                · exact ⟨u, List.mem_cons_of_mem w hu, huev⟩
              rw [hG2]
              exact winsLeftFirst_left_only_of_exists_even hev2
      exact hmain _ α le_rfl hev
    · have hodd : ∀ x ∈ α, Odd x.val := fun x hx ↦
        Nat.not_even_iff_odd.mp fun hev' ↦ hev ⟨x, hx, hev'⟩
      rw [winsLeftFirst_eq_false_of_all_odd hα hodd, winsLeftFirst_eq_false_of_all_odd hα hodd]

private theorem wins_append_odd_right_both {d : ℕ+} (hd : Odd d.val) :
    ∀ n (α β : List ℕ+), (⟨α, β⟩ : CricketPitch).bumpSum ≤ n → β ≠ [] →
      (⟨α, β ++ [d]⟩ : CricketPitch).winsLeftFirst = (⟨α, β⟩ : CricketPitch).winsLeftFirst ∧
        (⟨α, β ++ [d]⟩ : CricketPitch).winsRightFirst =
          (⟨α, β⟩ : CricketPitch).winsRightFirst := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α β hsum hβ
    set G : CricketPitch := ⟨α, β⟩
    set G' : CricketPitch := ⟨α, β ++ [d]⟩
    have hL : G'.winsLeftFirst = G.winsLeftFirst := by
      rw [Bool.eq_iff_iff, CricketPitch.winsLeftFirst_eq_true_iff,
        CricketPitch.winsLeftFirst_eq_true_iff]
      refine or_congr Iff.rfl (exists_congr fun i ↦ ?_)
      change (G'.rollLeft (i.1 + 1)).winsRightFirst = false ↔
        (G.rollLeft (i.1 + 1)).winsRightFirst = false
      suffices h : (G'.rollLeft (i.1 + 1)).winsRightFirst =
          (G.rollLeft (i.1 + 1)).winsRightFirst by rw [h]
      set L : List ℕ := (α.take (i.1 + 1)).reverse.map fun x ↦ x.val - 1
      by_cases hpos : ∀ y ∈ L, 0 < y
      · have hGl : G.rollLeft (i.1 + 1) = ⟨α.drop (i.1 + 1), cleanList L ++ β⟩ := by
          ext1
          · simp [G]
          · dsimp only [G]
            rw [CricketPitch.rollLeft_right]
            exact (cleanList_append_of_pos hpos).trans (congrArg _ (cleanList_map_val β))
        have hG'l : G'.rollLeft (i.1 + 1) = ⟨α.drop (i.1 + 1), (cleanList L ++ β) ++ [d]⟩ := by
          ext1
          · simp [G']
          · dsimp only [G']
            rw [CricketPitch.rollLeft_right]
            change cleanList (L ++ (β ++ [d]).map (·.val)) = _
            rw [cleanList_append_of_pos hpos, cleanList_map_val, List.append_assoc]
        have hlt : (G.rollLeft (i.1 + 1)).bumpSum < G.bumpSum :=
          CricketPitch.bumpSum_rollLeft_lt (Nat.succ_pos i.1) i.isLt
        have hne : cleanList L ++ β ≠ [] := by simp [hβ]
        rw [hG'l, hGl]
        exact (ih (G.rollLeft (i.1 + 1)).bumpSum (by omega) (α.drop (i.1 + 1)) (cleanList L ++ β)
          (by rw [← hGl]) hne).2
      · push Not at hpos
        obtain ⟨y, hyL, hy0⟩ := hpos
        have hyzero : 0 ∈ L := (Nat.eq_zero_of_le_zero hy0) ▸ hyL
        have heq : G'.rollLeft (i.1 + 1) = G.rollLeft (i.1 + 1) := by
          ext1
          · simp [G, G']
          · simp only [G, G', CricketPitch.rollLeft_right, List.map_append]
            rw [cleanList_append_eq_of_zero_mem hyzero,
              cleanList_append_eq_of_zero_mem hyzero]
        rw [heq]
    have hR_lt : ∀ j : ℕ, j < β.length →
        (G'.rollRight (j + 1)).winsLeftFirst = (G.rollRight (j + 1)).winsLeftFirst := by
      intro j hj_b
      have heq_left : (G'.rollRight (j + 1)).left = (G.rollRight (j + 1)).left := by
        simp only [G', G, CricketPitch.rollRight_left]
        rw [List.take_append_of_le_length (by omega)]
      by_cases hdrop : β.drop (j + 1) = []
      · have hG'r : G'.rollRight (j + 1) = ⟨(G.rollRight (j + 1)).left, [d]⟩ := by
          ext1
          · exact heq_left
          · simp [G', CricketPitch.rollRight_right, List.drop_append_of_le_length
              (by omega : j + 1 ≤ β.length), hdrop]
        have hGr : G.rollRight (j + 1) = ⟨(G.rollRight (j + 1)).left, []⟩ := by
          ext1 <;> simp [G, hdrop]
        rw [hG'r, winsLeftFirst_singleton_odd_right hd, ← hGr]
      · have hG'r :
            G'.rollRight (j + 1) = ⟨(G.rollRight (j + 1)).left, β.drop (j + 1) ++ [d]⟩ := by
          ext1
          · exact heq_left
          · simp [G', CricketPitch.rollRight_right,
              List.drop_append_of_le_length (by omega : j + 1 ≤ β.length)]
        have hGr : G.rollRight (j + 1) = ⟨(G.rollRight (j + 1)).left, β.drop (j + 1)⟩ := by
          ext1 <;> simp [G]
        have hlt : (G.rollRight (j + 1)).bumpSum < G.bumpSum :=
          CricketPitch.bumpSum_rollRight_lt (Nat.succ_pos j) hj_b
        have hIH := (ih (G.rollRight (j + 1)).bumpSum (by omega) (G.rollRight (j + 1)).left
          (β.drop (j + 1)) (by rw [← hGr]) hdrop).1
        rw [hG'r, hIH, ← hGr]
    have hR : G'.winsRightFirst = G.winsRightFirst := by
      rw [Bool.eq_iff_iff, CricketPitch.winsRightFirst_eq_true_iff,
        CricketPitch.winsRightFirst_eq_true_iff]
      have hG'_ne : G'.right ≠ [] := by simp [G']
      have hG_ne : G.right ≠ [] := hβ
      simp only [hG'_ne, hG_ne, false_or]
      constructor
      · rintro ⟨j, hj⟩
        have hj_lt : j.1 < β.length + 1 := by simpa [G'] using j.isLt
        by_cases hj_last : j.1 = β.length
        · have hr_eq : (G'.rollRight (j.1 + 1)).right = [] := by simp [G', hj_last]
          have htake : (β ++ [d]).take (j.1 + 1) = β ++ [d] := by
            rw [hj_last]
            exact List.take_of_length_le (by simp)
          have hwin_true : (G'.rollRight (j.1 + 1)).winsLeftFirst = true := by
            by_cases hd1 : d.val = 1
            · have hl_eq : (G'.rollRight (j.1 + 1)).left = [] := by
                simp [G', CricketPitch.rollRight_left, htake, hd1]
              exact (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inl hl_eq)
            · have hd3 : 3 ≤ d.val := by
                rw [Nat.odd_iff] at hd
                omega
              set e : ℕ+ := Nat.toPNat (d.val - 1) (by omega)
              have he_mem : e ∈ (G'.rollRight (j.1 + 1)).left := by
                rw [CricketPitch.rollRight_left]
                simp only [G', htake, List.reverse_append, List.reverse_singleton,
                  List.map_cons, List.cons_append]
                rw [cleanList_pos_cons (by omega : 0 < d.val - 1)]
                exact List.mem_cons_self
              have hmk : G'.rollRight (j.1 + 1) = ⟨(G'.rollRight (j.1 + 1)).left, []⟩ := by
                ext1
                · rfl
                · exact hr_eq
              rw [hmk]
              exact winsLeftFirst_left_only_of_exists_even
                ⟨e, he_mem, even_sub_one_of_odd hd⟩
          exact absurd hj (by simp [hwin_true])
        · have hj_b : j.1 < β.length := by omega
          refine ⟨⟨j.1, hj_b⟩, ?_⟩
          change (G.rollRight (j.1 + 1)).winsLeftFirst = false
          rw [← hR_lt j.1 hj_b]
          exact hj
      · rintro ⟨j, hj⟩
        have hj_b : j.1 < β.length := by simp [G]
        refine ⟨⟨j.1, by simp [G']; omega⟩, ?_⟩
        change (G'.rollRight (j.1 + 1)).winsLeftFirst = false
        rw [hR_lt j.1 hj_b]
        exact hj
    exact ⟨hL, hR⟩

/-- Appending a single odd bump to a nonempty right side preserves `winsLeftFirst`. -/
theorem winsLeftFirst_append_odd_right {α β : List ℕ+} {d : ℕ+}
    (hβ : β ≠ []) (hd : Odd d.val) :
    (⟨α, β ++ [d]⟩ : CricketPitch).winsLeftFirst = (⟨α, β⟩ : CricketPitch).winsLeftFirst :=
  (wins_append_odd_right_both hd _ α β le_rfl hβ).1

/-- Appending a single odd bump to a nonempty right side preserves `winsRightFirst`. -/
theorem winsRightFirst_append_odd_right {α β : List ℕ+} {d : ℕ+}
    (hβ : β ≠ []) (hd : Odd d.val) :
    (⟨α, β ++ [d]⟩ : CricketPitch).winsRightFirst = (⟨α, β⟩ : CricketPitch).winsRightFirst :=
  (wins_append_odd_right_both hd _ α β le_rfl hβ).2

/-- Appending a single odd bump to a nonempty right side preserves the misère outcome. -/
theorem outcome_append_odd_right {α β : List ℕ+} {d : ℕ+}
    (hβ : β ≠ []) (hd : Odd d.val) :
    (⟨α, β ++ [d]⟩ : CricketPitch).outcome = (⟨α, β⟩ : CricketPitch).outcome := by
  simp only [CricketPitch.outcome_def, winsLeftFirst_append_odd_right hβ hd,
    winsRightFirst_append_odd_right hβ hd]

/-- Appending a single odd bump to a nonempty left side preserves the misère outcome. -/
theorem outcome_append_odd_left {α β : List ℕ+} {d : ℕ+}
    (hα : α ≠ []) (hd : Odd d.val) :
    (⟨α ++ [d], β⟩ : CricketPitch).outcome = (⟨α, β⟩ : CricketPitch).outcome := by
  apply PGame.MisereOutcome.swap_injective
  rw [← CricketPitch.outcome_swap, ← CricketPitch.outcome_swap,
    CricketPitch.swap_mk, CricketPitch.swap_mk]
  exact outcome_append_odd_right hα hd

private theorem winsRightFirst_append_all_odd_left {α β γ : List ℕ+}
    (hα : α ≠ []) (hγ : ∀ x ∈ γ, Odd x.val) :
    (⟨α ++ γ, β⟩ : CricketPitch).winsRightFirst = (⟨α, β⟩ : CricketPitch).winsRightFirst := by
  induction γ using List.reverseRecOn with
  | nil => simp
  | append_singleton γ' d ih =>
    have hd : Odd d.val := hγ d (by simp)
    have hγ' : ∀ x ∈ γ', Odd x.val := fun x hx ↦ hγ x (List.mem_append_left _ hx)
    have hne : α ++ γ' ≠ [] := List.append_ne_nil_of_left_ne_nil hα γ'
    rw [← List.append_assoc, ← CricketPitch.winsLeftFirst_swap, CricketPitch.swap_mk,
      winsLeftFirst_append_odd_right hne hd, ← CricketPitch.swap_mk,
      CricketPitch.winsLeftFirst_swap]
    exact ih hγ'

/-- Appending an all-odd tail to a nonempty right side preserves the misère outcome. -/
theorem outcome_append_all_odd_right {α β γ : List ℕ+}
    (hβ : β ≠ []) (hγ : ∀ x ∈ γ, Odd x.val) :
    (⟨α, β ++ γ⟩ : CricketPitch).outcome = (⟨α, β⟩ : CricketPitch).outcome := by
  induction γ using List.reverseRecOn with
  | nil => simp
  | append_singleton γ' d ih =>
    have hd : Odd d.val := hγ d (by simp)
    have hγ' : ∀ x ∈ γ', Odd x.val := fun x hx ↦ hγ x (List.mem_append_left _ hx)
    have hne : β ++ γ' ≠ [] := List.append_ne_nil_of_left_ne_nil hβ γ'
    rw [← List.append_assoc, outcome_append_odd_right hne hd, ih hγ']

/-- Appending an all-odd tail to a nonempty left side preserves the misère outcome. -/
theorem outcome_append_all_odd_left {α β γ : List ℕ+}
    (hα : α ≠ []) (hγ : ∀ x ∈ γ, Odd x.val) :
    (⟨α ++ γ, β⟩ : CricketPitch).outcome = (⟨α, β⟩ : CricketPitch).outcome := by
  apply PGame.MisereOutcome.swap_injective
  rw [← CricketPitch.outcome_swap, ← CricketPitch.outcome_swap,
    CricketPitch.swap_mk, CricketPitch.swap_mk]
  exact outcome_append_all_odd_right hα hγ

/-- Counterexample showing `β ≠ []` is necessary for removing odd tails:
`⊙ 1` has outcome `L` while `⊙` has outcome `N`. -/
theorem odd_tail_removable_empty_counterexample :
    (⟨[], [1]⟩ : CricketPitch).outcome = .L ∧
      (⟨[], []⟩ : CricketPitch).outcome = .N ∧
      (⟨[], [1]⟩ : CricketPitch).outcome ≠ (⟨[], []⟩ : CricketPitch).outcome := by
  have h1 : (⟨[], [1]⟩ : CricketPitch).outcome = .L := by
    rw [← rightBump_def, CricketPitch.outcome_rightBump_one]
  have h2 : (⟨[], []⟩ : CricketPitch).outcome = .N := by
    rw [← CricketPitch.zero_def, CricketPitch.outcome_zero]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  decide

/-- Counterexample with nonempty left side showing `β ≠ []` is still necessary for removing odd
right tails: `1 ⊙ 1` has outcome `P` while `1 ⊙` has outcome `R`. -/
theorem odd_tail_removable_empty_left_nonempty_counterexample :
    (⟨[1], [1]⟩ : CricketPitch).outcome = .P ∧
      (⟨[1], []⟩ : CricketPitch).outcome = .R ∧
      (⟨[1], [1]⟩ : CricketPitch).outcome ≠ (⟨[1], []⟩ : CricketPitch).outcome := by
  have hL : (⟨[1], [1]⟩ : CricketPitch).winsLeftFirst = false :=
    winsLeftFirst_eq_false_of_all_odd (by simp) (fun x hx ↦ by
      simp only [List.mem_singleton] at hx
      rw [hx]; decide)
  have hR : (⟨[1], [1]⟩ : CricketPitch).winsRightFirst = false :=
    winsRightFirst_eq_false_of_all_odd (by simp) (fun x hx ↦ by
      simp only [List.mem_singleton] at hx
      rw [hx]; decide)
  have h1 : (⟨[1], [1]⟩ : CricketPitch).outcome = .P :=
    CricketPitch.outcome_eq_P_iff.mpr ⟨hL, hR⟩
  have h2 : (⟨[1], []⟩ : CricketPitch).outcome = .R := by
    rw [← leftBump_def, CricketPitch.outcome_leftBump_one]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  decide

/-! ### 4. First-pitch classification and reduction of `(N, N)` positions -/

private theorem left_only_eq_R_iff {α : List ℕ+} :
    (⟨α, []⟩ : CricketPitch).outcome = .R ↔ α ≠ [] ∧ ∀ x ∈ α, Odd x.val := by
  constructor
  · intro h
    have hα : α ≠ [] := by
      rintro rfl
      rw [← CricketPitch.zero_def, CricketPitch.outcome_zero] at h
      cases h
    refine ⟨hα, fun x hx ↦ Nat.not_even_iff_odd.mp fun hev ↦ ?_⟩
    have hN := (outcome_left_only_eq_N_iff hα).mpr ⟨x, hx, hev⟩
    rw [h] at hN
    cases hN
  · rintro ⟨hα, hodd⟩
    exact outcome_left_only_eq_R_of_all_odd hα hodd

private theorem right_only_eq_L_iff {β : List ℕ+} :
    (⟨[], β⟩ : CricketPitch).outcome = .L ↔ β ≠ [] ∧ ∀ x ∈ β, Odd x.val := by
  rw [← CricketPitch.swap_mk β [], CricketPitch.outcome_swap, ← PGame.MisereOutcome.swap_R,
    PGame.MisereOutcome.swap_inj]
  exact left_only_eq_R_iff

private theorem winsRightFirst_all_odd_left_of_right_only {α β : List ℕ+}
    (hodd : ∀ x ∈ α, Odd x.val) (hR : (⟨[], β⟩ : CricketPitch).winsRightFirst = true) :
    (⟨α, β⟩ : CricketPitch).winsRightFirst = true := by
  have hmain : ∀ n (a b : List ℕ+), (⟨a, b⟩ : CricketPitch).bumpSum ≤ n →
      (∀ x ∈ a, Odd x.val) → (⟨[], b⟩ : CricketPitch).winsRightFirst = true →
      (⟨a, b⟩ : CricketPitch).winsRightFirst = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hsum ha hb
      by_cases hbnil : b = []
      · subst hbnil
        exact (CricketPitch.winsRightFirst_eq_true_iff _).mpr (Or.inl rfl)
      · set G : CricketPitch := ⟨a, b⟩
        set G' : CricketPitch := ⟨[], b⟩
        obtain ⟨j, hj⟩ := ((CricketPitch.winsRightFirst_eq_true_iff G').mp hb).resolve_left
          hbnil
        refine (CricketPitch.winsRightFirst_eq_true_iff G).mpr (Or.inr ⟨j, ?_⟩)
        change (G.rollRight (j.1 + 1)).winsLeftFirst = false
        set L : List ℕ := (b.take (j.1 + 1)).reverse.map fun x ↦ x.val - 1
        by_cases hpos : ∀ y ∈ L, 0 < y
        · have hG'1 : G'.rollRight (j.1 + 1) = ⟨cleanList L, b.drop (j.1 + 1)⟩ := by
            ext1
            · simp [G', L]
            · simp [G']
          have hG1 : G.rollRight (j.1 + 1) = ⟨cleanList L ++ a, b.drop (j.1 + 1)⟩ := by
            ext1
            · dsimp only [G]
              rw [CricketPitch.rollRight_left]
              exact (cleanList_append_of_pos hpos).trans (congrArg _ (cleanList_map_val a))
            · simp [G]
          have hG'1_false : (G'.rollRight (j.1 + 1)).winsLeftFirst = false := hj
          obtain ⟨hcl_ne, hcl_all⟩ :=
            (CricketPitch.winsLeftFirst_eq_false_iff (G'.rollRight (j.1 + 1))).mp hG'1_false
          rw [hG'1] at hcl_ne hcl_all
          rw [hG1]
          refine (CricketPitch.winsLeftFirst_eq_false_iff _).mpr
            ⟨List.append_ne_nil_of_left_ne_nil hcl_ne a, fun i ↦ ?_⟩
          set m : ℕ := i.1 + 1
          by_cases hm_le : m ≤ (cleanList L).length
          · set i' : Fin (cleanList L).length := ⟨i.1, Nat.lt_of_succ_le hm_le⟩
            have hG2_eq :
                (⟨cleanList L ++ a, b.drop (j.1 + 1)⟩ : CricketPitch).rollLeft m =
                  ⟨(cleanList L).drop m ++ a,
                    ((⟨cleanList L, b.drop (j.1 + 1)⟩ : CricketPitch).rollLeft m).right⟩ := by
              ext1
              · simp [List.drop_append_of_le_length hm_le]
              · simp [List.take_append_of_le_length hm_le]
            have hR2 :
                ((⟨cleanList L, b.drop (j.1 + 1)⟩ : CricketPitch).rollLeft m).winsRightFirst =
                  true := hcl_all i'
            rw [hG2_eq]
            by_cases hdrop : (cleanList L).drop m = []
            · rw [hdrop, List.nil_append]
              have hG2_sub :
                  (⟨cleanList L, b.drop (j.1 + 1)⟩ : CricketPitch).rollLeft m =
                    ⟨[], ((⟨cleanList L, b.drop (j.1 + 1)⟩ :
                      CricketPitch).rollLeft m).right⟩ := by
                ext1
                · simp [hdrop]
                · rfl
              rw [hG2_sub] at hR2
              have hlt1 : (G.rollRight (j.1 + 1)).bumpSum < G.bumpSum :=
                CricketPitch.bumpSum_rollRight_lt (Nat.succ_pos j.1) j.isLt
              have hi_len : i.1 < (G.rollRight (j.1 + 1)).left.length := by
                rw [hG1]
                exact i.isLt
              have hlt2 :
                  ((G.rollRight (j.1 + 1)).rollLeft m).bumpSum <
                    (G.rollRight (j.1 + 1)).bumpSum :=
                CricketPitch.bumpSum_rollLeft_lt (Nat.succ_pos i.1) hi_len
              have hlt_total :
                  (⟨a, ((⟨cleanList L, b.drop (j.1 + 1)⟩ :
                    CricketPitch).rollLeft m).right⟩ : CricketPitch).bumpSum < n := by
                have heq :
                    (⟨a, ((⟨cleanList L, b.drop (j.1 + 1)⟩ :
                      CricketPitch).rollLeft m).right⟩ : CricketPitch) =
                      (G.rollRight (j.1 + 1)).rollLeft m := by
                  rw [hG1, hG2_eq, hdrop, List.nil_append]
                rw [heq]
                omega
              exact ih _ hlt_total a _ le_rfl ha hR2
            · rw [winsRightFirst_append_all_odd_left hdrop ha]
              have hmk : ⟨(cleanList L).drop m,
                  ((⟨cleanList L, b.drop (j.1 + 1)⟩ : CricketPitch).rollLeft m).right⟩ =
                  (⟨cleanList L, b.drop (j.1 + 1)⟩ : CricketPitch).rollLeft m := by
                ext1 <;> simp
              rw [hmk]
              exact hR2
          · have hm_gt : (cleanList L).length < m := Nat.lt_of_not_ge hm_le
            have hi_lt : i.1 < (cleanList L).length + a.length := by
              simpa [List.length_append] using i.isLt
            set r : ℕ := m - (cleanList L).length
            have hr1 : 1 ≤ r := by omega
            have hr2 : r ≤ a.length := by omega
            have hroll_eq : (⟨cleanList L ++ a, b.drop (j.1 + 1)⟩ : CricketPitch).rollLeft m =
                ⟨a.drop r,
                  cleanList (((a.take r).reverse.map fun x ↦ x.val - 1) ++
                    (((cleanList L).reverse.map fun x ↦ x.val - 1) ++
                      (b.drop (j.1 + 1)).map (·.val)))⟩ := by
              ext1
              · simp [List.drop_append, hm_gt.le, r]
              · simp only [CricketPitch.rollLeft_right, List.take_append,
                  List.take_of_length_le hm_gt.le, r]
                rw [List.reverse_append, List.map_append, List.append_assoc]
            rw [hroll_eq]
            exact odd_prefix_rollRight_aux _ ha hr1 hr2
              (fun G'' _ hne'' hodd'' ↦ winsLeftFirst_eq_false_of_all_odd hne'' hodd'')
        · push Not at hpos
          obtain ⟨y, hyL, hy0⟩ := hpos
          have hyzero : 0 ∈ L := (Nat.eq_zero_of_le_zero hy0) ▸ hyL
          have heq : G.rollRight (j.1 + 1) = G'.rollRight (j.1 + 1) := by
            ext1
            · simp only [G, G', CricketPitch.rollRight_left, List.map_nil, List.append_nil]
              exact cleanList_append_eq_of_zero_mem hyzero (a.map (·.val))
            · simp [G, G']
          rw [heq]
          exact hj
  exact hmain _ α β le_rfl hodd hR

/-- First-pitch case `(R, L)`: the combined board has outcome `P`. -/
theorem first_pitch_RL (α β : List ℕ+)
    (hL : (⟨α, []⟩ : CricketPitch).outcome = .R)
    (hR : (⟨[], β⟩ : CricketPitch).outcome = .L) :
    (⟨α, β⟩ : CricketPitch).outcome = .P := by
  obtain ⟨hα, hαodd⟩ := left_only_eq_R_iff.mp hL
  obtain ⟨hβ, hβodd⟩ := right_only_eq_L_iff.mp hR
  exact CricketPitch.outcome_eq_P_iff.mpr
    ⟨winsLeftFirst_eq_false_of_all_odd hα hαodd,
      winsRightFirst_eq_false_of_all_odd hβ hβodd⟩

/-- First-pitch case `(R, N)`: the combined board has outcome `R`. -/
theorem first_pitch_RN (α β : List ℕ+)
    (hL : (⟨α, []⟩ : CricketPitch).outcome = .R)
    (hR : (⟨[], β⟩ : CricketPitch).outcome = .N) :
    (⟨α, β⟩ : CricketPitch).outcome = .R := by
  obtain ⟨hα, hαodd⟩ := left_only_eq_R_iff.mp hL
  have hβR : (⟨[], β⟩ : CricketPitch).winsRightFirst = true :=
    (CricketPitch.outcome_eq_N_iff.mp hR).2
  exact CricketPitch.outcome_eq_R_iff.mpr
    ⟨winsLeftFirst_eq_false_of_all_odd hα hαodd,
      winsRightFirst_all_odd_left_of_right_only hαodd hβR⟩

/-- First-pitch case `(N, L)`: the combined board has outcome `L`. -/
theorem first_pitch_NL (α β : List ℕ+)
    (hL : (⟨α, []⟩ : CricketPitch).outcome = .N)
    (hR : (⟨[], β⟩ : CricketPitch).outcome = .L) :
    (⟨α, β⟩ : CricketPitch).outcome = .L := by
  have hL' : (⟨β, []⟩ : CricketPitch).outcome = .R := by
    rw [← CricketPitch.swap_mk [] β, CricketPitch.outcome_swap, hR, PGame.MisereOutcome.swap_L]
  have hR' : (⟨[], α⟩ : CricketPitch).outcome = .N := by
    rw [← CricketPitch.swap_mk α [], CricketPitch.outcome_swap, hL, PGame.MisereOutcome.swap_N]
  rw [← CricketPitch.swap_mk β α, CricketPitch.outcome_swap,
    first_pitch_RN β α hL' hR', PGame.MisereOutcome.swap_R]

/-- Any `(N, N)` board either has an empty side or has the same outcome as a nonempty reduced
board obtained by removing all-odd tails. -/
theorem exists_reduced_of_NN {α β : List ℕ+}
    (hL : (⟨α, []⟩ : CricketPitch).outcome = .N)
    (hR : (⟨[], β⟩ : CricketPitch).outcome = .N) :
    α = [] ∨ β = [] ∨
      ∃ α' β' : List ℕ+, α' ≠ [] ∧ β' ≠ [] ∧ SeqIsReduced α' ∧ SeqIsReduced β' ∧
        (⟨α, β⟩ : CricketPitch).outcome = (⟨α', β'⟩ : CricketPitch).outcome := by
  by_cases hα : α = []
  · exact Or.inl hα
  · by_cases hβ : β = []
    · exact Or.inr (Or.inl hβ)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨α', γ₁, rfl, hα', hred1, hγ1⟩ :=
        exists_reduced_prefix_of_exists_even ((outcome_left_only_eq_N_iff hα).mp hL)
      obtain ⟨β', γ₂, rfl, hβ', hred2, hγ2⟩ :=
        exists_reduced_prefix_of_exists_even ((outcome_right_only_eq_N_iff hβ).mp hR)
      refine ⟨α', β', hα', hβ', hred1, hred2, ?_⟩
      rw [outcome_append_all_odd_left hα' hγ1, outcome_append_all_odd_right hβ' hγ2]

end Papers.arxiv_2411_17518
